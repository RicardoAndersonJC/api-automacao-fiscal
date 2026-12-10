"""Worker assíncrono de download de NFC-e via SVRS.

Integração no servidor FastAPI existente::

    from integrations.python.nfce_download_worker import router as nfce_router
    app.include_router(nfce_router)

O estado de execução é temporário. Jobs internos entregam cada XML ao Supabase
configurado no servidor usando token efêmero validado no banco.
"""

from __future__ import annotations

import base64
import csv
import hashlib
import html
import io
import ipaddress
import json
import logging
import os
import random
import re
import secrets
import sys
import shutil
import tempfile
import threading
import time
import unicodedata
import zipfile
from collections import deque
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
from contextlib import ExitStack
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from html.parser import HTMLParser
from pathlib import Path
from typing import Any
from urllib.parse import quote, urlparse
from uuid import UUID
from xml.etree import ElementTree as ET

import requests

_logger = logging.getLogger("nfce_download")
_logger.setLevel(logging.INFO)
if not _logger.handlers:
    _handler = logging.StreamHandler(sys.stdout)
    _handler.setFormatter(logging.Formatter("%(message)s"))
    _logger.addHandler(_handler)
_logger.propagate = False
from cryptography import x509
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.serialization import Encoding, NoEncryption, PrivateFormat, pkcs12
from cryptography.x509.oid import NameOID
from fastapi import APIRouter, File, Form, Header, HTTPException, UploadFile
from fastapi.responses import FileResponse

SVRS_CONSULTA_URL = "https://nfce.svrs.rs.gov.br/ws/NfeConsulta/NfeConsulta4.asmx"
SVRS_DOWNLOAD_GET_URL = "https://dfe-portal.svrs.rs.gov.br/NFCESSL/DownloadXMLDFe"
SVRS_DOWNLOAD_POST_URL = "https://dfe-portal.svrs.rs.gov.br/BpeSSL/DownloadXmlDfe"
SOAP_ACTION = "http://www.portalfiscal.inf.br/nfe/wsdl/NFeConsultaProtocolo4/nfeConsultaNF"
REQUEST_TIMEOUT = int(os.getenv("NFCE_REQUEST_TIMEOUT", "45"))
# Download no portal: a 1ª tentativa de cada nota chegou a 37–61 s em 18/11 e caía no limite de 45 s.
# A consulta SOAP continua em REQUEST_TIMEOUT.
DOWNLOAD_READ_TIMEOUT = int(os.getenv("NFCE_DOWNLOAD_READ_TIMEOUT", "90"))
# Conexão morta de proxy não pode segurar o lote até a Edge encerrar a empresa.
PORTAL_CONNECT_TIMEOUT = 15
PARALLEL_HEARTBEAT_SECONDS = 20
# Uma onda de 100 IPs termina antes dos 8 min em que a Edge declara o worker morto.
PARALLEL_WAVE_DEADLINE_SECONDS = 6 * 60
# Depois do prazo da onda, quem já está no HTTP termina (GET+POST) e o XML é aproveitado.
PARALLEL_IN_FLIGHT_GRACE_SECONDS = 2 * (PORTAL_CONNECT_TIMEOUT + DOWNLOAD_READ_TIMEOUT) + 10
# Tarefa interrompida antes de chamar a SVRS: não é falha, a chave continua na fila.
DEFERRED_KIND = "deferred"
JOB_TTL_SECONDS = int(os.getenv("NFCE_JOB_TTL_SECONDS", "21600"))
MAX_UPLOAD_BYTES = int(os.getenv("NFCE_MAX_UPLOAD_BYTES", str(2 * 1024 * 1024)))
MAX_NUMERACOES = int(os.getenv("NFCE_MAX_NUMERACOES", "10000"))
MAX_QUEUED_JOBS = int(os.getenv("NFCE_MAX_QUEUED_JOBS", "10"))
WORK_ROOT = Path(os.getenv("NFCE_WORK_ROOT", tempfile.gettempdir())) / "nexus_nfce_jobs"
WORK_ROOT.mkdir(parents=True, exist_ok=True)
ICP_BRASIL_CA_PATH = Path(__file__).with_name("icp-brasil-v10.pem")
ICP_BRASIL_CA_SHA256 = "6E0BFF069A26994C15DE2C4888CC54AF84882E5495B7FBF66BE9CCFFEC7489F6"

router = APIRouter(prefix="/nfce/download-jobs", tags=["NFC-e"])
_jobs_lock = threading.Lock()
_jobs: dict[str, "Job"] = {}
# Jobs de orgs diferentes coexistem; o limitador da SVRS continua compartilhado.
NFCE_WORKERS = max(1, int(os.getenv("NFCE_WORKERS", "2")))
_executor = ThreadPoolExecutor(max_workers=NFCE_WORKERS)
_job_futures: set[Future] = set()
_export_executor = ThreadPoolExecutor(max_workers=1, thread_name_prefix="nfce-export")
_export_slots = threading.BoundedSemaphore(MAX_QUEUED_JOBS + 1)
DOWNLOAD_CONCURRENCY = 1
# Compatibilidade com o health-check da API. Zero significa sem limite por lote.
MAX_PENDING_PER_RUN = 0


def _xml_budget_from_env() -> int:
    try:
        return max(0, int(os.getenv("NFCE_XML_BUDGET_PER_RUN", "0")))
    except ValueError:
        return 0


# Teto de XMLs por vez da empresa na fila. A SVRS barrou certificados depois de
# ~150-200 downloads seguidos (observado, não documentado). Desligado por padrão (0); ligue com NFCE_XML_BUDGET_PER_RUN.
XML_BUDGET_PER_RUN = _xml_budget_from_env()


def xml_budget_left(saved: int, budget: int | None = None) -> int | None:
    """Quantos XMLs ainda cabem nesta vez da empresa; None = sem teto."""
    budget = XML_BUDGET_PER_RUN if budget is None else budget
    if budget <= 0:
        return None
    return max(0, budget - saved)
# Piso de 1 min entre downloads. Limite não confirmado pela documentação oficial.
SVRS_INTERVAL_MIN_SECONDS = 60
SVRS_INTERVAL_MAX_SECONDS = 120
PORTAL_EMPTY_RETRY_SECONDS = 60
# Piso operacional configurado. Limite não confirmado pela documentação oficial.
SEFAZ_COOLDOWN_SECONDS = 60
SEFAZ_BACKOFF_BASE_SECONDS = 1.0
SEFAZ_BACKOFF_MAX_SECONDS = 30.0
SEFAZ_MAX_RETRIES_CAP = 3
CIRCUIT_FAILURE_THRESHOLD = 5
CANCELLED_QUEUE_ERROR = "[fora-da-fila] Fila cancelada"
def _env_int(name: str, default: int, low: int, high: int) -> int:
    try:
        value = int(os.getenv(name, str(default)))
    except (TypeError, ValueError):
        value = default
    return max(low, min(high, value))


# Página sem XML não repete a chave no mesmo job: cada tentativa gasta a cota diária do
# certificado na SVRS (bloqueios de ~24 h a partir de 18/11/2026). A pendência volta depois.
PORTAL_EMPTY_RETRY_LIMIT = _env_int("NFCE_NO_XML_RETRIES", 1, 1, 3)
WORKER_BUSY_DETAIL = (
    "O worker já está ocupado com outros downloads de NFC-e. "
    "Aguarde o lote atual; esta empresa volta sozinha para a fila."
)
_auth_cache: dict[str, tuple[float, str]] = {}


@dataclass
class Job:
    id: str
    owner_id: str
    directory: Path
    status: str = "queued"
    message: str = "Aguardando processamento"
    progress: int = 0
    consulted: int = 0
    found: int = 0
    downloaded: int = 0
    missing_attempted: int = 0
    missing_recovered: int = 0
    missing_not_located: int = 0
    current_number: int | None = None
    current_competence: str | None = None
    error: str | None = None
    created_at: float = field(default_factory=time.time)
    updated_at: float = field(default_factory=time.time)
    zip_path: Path | None = None
    callback_token: str | None = None
    external_run_id: str | None = None
    empresa_id: str = ""
    organizacao_id: str = ""

    def public(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "status": self.status,
            "message": self.message,
            "progress": self.progress,
            "consulted": self.consulted,
            "found": self.found,
            "downloaded": self.downloaded,
            "missing_attempted": self.missing_attempted,
            "missing_recovered": self.missing_recovered,
            "missing_not_located": self.missing_not_located,
            "current_number": self.current_number,
            "current_competence": self.current_competence,
            "error": self.error,
            "download_ready": self.status == "completed" and bool(self.zip_path),
            "created_at": datetime.fromtimestamp(self.created_at, timezone.utc).isoformat(),
            "updated_at": datetime.fromtimestamp(self.updated_at, timezone.utc).isoformat(),
        }


def _digits(value: str) -> str:
    return re.sub(r"\D", "", value or "")


def svrs_ca_bundle() -> str:
    try:
        certificate = x509.load_pem_x509_certificate(ICP_BRASIL_CA_PATH.read_bytes())
    except (OSError, ValueError) as exc:
        raise RuntimeError("Cadeia ICP-Brasil v10 ausente ou inválida.") from exc
    fingerprint = certificate.fingerprint(hashes.SHA256()).hex().upper()
    if fingerprint != ICP_BRASIL_CA_SHA256:
        raise RuntimeError("Fingerprint da cadeia ICP-Brasil v10 não confere.")
    # A consulta NFC-e usa ICP-Brasil, enquanto o portal de download usa
    # GlobalSign. O mesmo Session precisa confiar nas duas cadeias.
    bundle_path = WORK_ROOT / "svrs-ca-bundle.pem"
    if not bundle_path.exists():
        public_roots = Path(requests.certs.where()).read_bytes()
        separator = b"" if public_roots.endswith(b"\n") else b"\n"
        bundle_path.write_bytes(public_roots + separator + ICP_BRASIL_CA_PATH.read_bytes())
        bundle_path.chmod(0o600)
    return str(bundle_path)


def _local_name(element: ET.Element) -> str:
    return element.tag.split("}", 1)[-1]


def parse_seed_xml(xml_bytes: bytes) -> dict[str, Any]:
    if len(xml_bytes) > MAX_UPLOAD_BYTES:
        raise ValueError("XML semente excede o limite permitido.")
    try:
        root = ET.fromstring(xml_bytes)
    except ET.ParseError as exc:
        raise ValueError("XML semente inválido.") from exc

    inf_nfe = next((e for e in root.iter() if _local_name(e) == "infNFe"), None)
    emit = next((e for e in root.iter() if _local_name(e) == "emit"), None)
    if inf_nfe is None or emit is None:
        raise ValueError("O arquivo não contém uma NFC-e válida (infNFe/emit).")

    def value(parent: ET.Element, tag: str, required: bool = True) -> str:
        for elem in parent.iter():
            if _local_name(elem) == tag and (elem.text or "").strip():
                return (elem.text or "").strip()
        if required:
            raise ValueError(f"Tag obrigatória ausente: {tag}.")
        return ""

    model = value(inf_nfe, "mod")
    if model != "65":
        raise ValueError("O XML semente deve ser NFC-e modelo 65.")
    cnpj = _digits(value(emit, "CNPJ"))
    if len(cnpj) != 14:
        raise ValueError("CNPJ do emitente inválido no XML semente.")
    key = inf_nfe.attrib.get("Id", "")
    key = key[3:47] if key.startswith("NFe") else ""
    emission = value(inf_nfe, "dhEmi", False) or value(inf_nfe, "dEmi", False)
    if re.match(r"^\d{4}-(0[1-9]|1[0-2])-\d{2}(T|$)", emission):
        try:
            datetime.fromisoformat(emission[:10])
        except ValueError as exc:
            raise ValueError("Data de emissão inválida no XML.") from exc
        aamm = emission[2:4] + emission[5:7]
    else:
        raise ValueError("Não foi possível determinar a competência do XML.")
    return {
        "cnpj": cnpj,
        "company_name": value(emit, "xNome", False) or "EMPRESA",
        "cuf": value(inf_nfe, "cUF").zfill(2),
        "aamm": aamm,
        "model": model,
        "series": value(inf_nfe, "serie").zfill(3),
        "number": int(value(inf_nfe, "nNF")),
        "emission_type": value(inf_nfe, "tpEmis", False) or "1",
    }


def next_aamm(aamm: str) -> str:
    year, month = 2000 + int(aamm[:2]), int(aamm[2:4]) + 1
    if month == 13:
        year, month = year + 1, 1
    return f"{year % 100:02d}{month:02d}"


def aamm_order(aamm: str) -> int:
    return (2000 + int(aamm[:2])) * 100 + int(aamm[2:4])


def current_aamm() -> str:
    now = datetime.now()
    return f"{now.year % 100:02d}{now.month:02d}"


def access_key(cfg: dict[str, Any], number: int, aamm: str) -> str:
    base = (
        cfg["cuf"] + aamm + cfg["cnpj"] + cfg["model"].zfill(2)
        + cfg["series"].zfill(3) + f"{number:09d}"
        + cfg["emission_type"] + "00000001"
    )
    weights, total = (2, 3, 4, 5, 6, 7, 8, 9), 0
    for index, digit in enumerate(reversed(base)):
        total += int(digit) * weights[index % len(weights)]
    dv = 11 - total % 11
    return base + ("0" if dv >= 10 else str(dv))


def soap_request(key: str) -> str:
    return (
        '<?xml version="1.0" encoding="utf-8"?>'
        '<soap12:Envelope xmlns:soap12="http://www.w3.org/2003/05/soap-envelope">'
        '<soap12:Body><nfeDadosMsg xmlns="http://www.portalfiscal.inf.br/nfe/wsdl/NFeConsultaProtocolo4">'
        '<consSitNFe versao="4.00" xmlns="http://www.portalfiscal.inf.br/nfe">'
        f'<tpAmb>1</tpAmb><xServ>CONSULTAR</xServ><chNFe>{key}</chNFe>'
        '</consSitNFe></nfeDadosMsg></soap12:Body></soap12:Envelope>'
    )


def extract_status(text: str) -> tuple[str, str, str]:
    status_match = re.search(r"<cStat>(\d+)</cStat>", text)
    reason_match = re.search(r"<xMotivo>(.*?)</xMotivo>", text, re.S)
    keys = sorted(set(re.findall(r"(?<!\d)\d{44}(?!\d)", text or "")))
    return (
        status_match.group(1) if status_match else "",
        html.unescape(reason_match.group(1).strip()) if reason_match else "",
        keys[-1] if keys else "",
    )


def format_wait(seconds: int) -> str:
    minutes, rest = divmod(max(0, int(seconds)), 60)
    if minutes and rest:
        return f"{minutes} min {rest} s"
    if minutes:
        return f"{minutes} min"
    return f"{rest} s"


def clamp_download_interval(seconds: int) -> int:
    """Mantém o espaço entre downloads da SVRS entre 1 min e 2 min."""
    try:
        value = int(seconds)
    except (TypeError, ValueError):
        value = SVRS_INTERVAL_MIN_SECONDS
    return max(SVRS_INTERVAL_MIN_SECONDS, min(SVRS_INTERVAL_MAX_SECONDS, value))


def sefaz_cooldown_seconds() -> float:
    try:
        value = float(os.getenv("SEFAZ_COOLDOWN_SECONDS", str(SEFAZ_COOLDOWN_SECONDS)))
    except (TypeError, ValueError):
        value = float(SEFAZ_COOLDOWN_SECONDS)
    return max(1.0, value)


def sefaz_backoff_base() -> float:
    try:
        value = float(os.getenv("SEFAZ_BACKOFF_BASE", str(SEFAZ_BACKOFF_BASE_SECONDS)))
    except (TypeError, ValueError):
        value = SEFAZ_BACKOFF_BASE_SECONDS
    return max(0.1, value)


def sefaz_backoff_max() -> float:
    try:
        value = float(os.getenv("SEFAZ_BACKOFF_MAX", str(SEFAZ_BACKOFF_MAX_SECONDS)))
    except (TypeError, ValueError):
        value = SEFAZ_BACKOFF_MAX_SECONDS
    return max(sefaz_backoff_base(), value)


def sefaz_max_retries() -> int:
    """Teto 3. Não aumenta o máximo que já estava em produção."""
    try:
        value = int(os.getenv("SEFAZ_MAX_RETRIES", str(SEFAZ_MAX_RETRIES_CAP)))
    except (TypeError, ValueError):
        value = SEFAZ_MAX_RETRIES_CAP
    return max(1, min(SEFAZ_MAX_RETRIES_CAP, value))


def transient_backoff_seconds(attempt: int, jitter_seconds: float | None = None) -> float:
    """Backoff exponencial da tentativa transitória. attempt 0 é a primeira repetição."""
    if jitter_seconds is None:
        jitter_seconds = random.uniform(0, sefaz_backoff_base())
    raw = (sefaz_backoff_base() * (2 ** max(0, int(attempt)))) + max(0.0, float(jitter_seconds))
    return min(sefaz_backoff_max(), raw)


def failure_policy(kind: str) -> str:
    """cooldown, backoff, same_key ou permanent. Limite do portal não entra no retry."""
    if kind == "rate_limit":
        return "cooldown"
    if kind in {"timeout", "http", "proxy", "network", "access_denied"}:
        return "backoff"
    if kind == "no_xml":
        return "same_key"
    if kind in {"certificate", "cnpj", "unavailable", "circuit_open"}:
        return "permanent" if kind in {"certificate", "cnpj", "unavailable"} else "backoff"
    return "permanent"


def certificate_mismatch_stops(cert_cnpj: str, emit_cnpj: str) -> bool:
    if not cert_cnpj or cert_cnpj == emit_cnpj:
        return False
    return not (len(cert_cnpj) == len(emit_cnpj) == 14 and cert_cnpj[:8] == emit_cnpj[:8])


def client_error_is_permanent(kind: str) -> bool:
    return kind in {"certificate", "cnpj"}


def discovery_download_plan(
    *,
    found: bool,
    xml_already_saved: bool,
) -> str:
    """continue, skip_saved ou download; não limita a quantidade por execução."""
    if not found:
        return "continue"
    if xml_already_saved:
        return "skip_saved"
    return "download"


def should_request_xml(*, xml_already_saved: bool) -> bool:
    return not xml_already_saved


def parked_note_is_eligible(*, ultimo_erro: str | None, xml_exists: bool) -> bool:
    """Cancelamento do operador sem XML volta à fila. Falha permanente e XML salvo não voltam."""
    if xml_exists:
        return False
    text = str(ultimo_erro or "")
    if "após 3 tentativas" in text or "apos 3 tentativas" in text:
        return False
    return text == CANCELLED_QUEUE_ERROR


def handle_discovered_key(
    *,
    xml_already_saved: bool,
    download,
) -> str:
    """skip_saved, pause ou download. download() devolve ok, pause ou failed."""
    plan = discovery_download_plan(
        found=True,
        xml_already_saved=xml_already_saved,
    )
    if plan != "download":
        return plan
    status = download()
    if status == "pause":
        return "pause"
    return "download"


class _DownloadProbe:
    """Sonda half_open de um IP. Só ela libera ou devolve o IP ao cooldown."""

    __slots__ = ("lane",)

    def __init__(self, lane: str) -> None:
        self.lane = lane


class SvrsRateLimiter:
    """Relógio único do processo. SOAP e download não dividem o mesmo espaçamento.

    Cada IP (lane) do download tem available, cooldown e half_open próprios.
    Um "bloqueado" da SVRS num IP não congela os outros IPs do lote.
    O teste injeta clock e sleep. Produção usa time.monotonic e time.sleep.
    Vários processos Render exigiriam coordenação no banco. Hoje há um processo.
    """

    def __init__(
        self,
        soap_seconds: float = 0.1,
        download_seconds: float = 90,
        clock: Any = None,
        sleep: Any = None,
        cooldown_seconds: float | None = None,
    ) -> None:
        self.soap_seconds = max(0.0, float(soap_seconds))
        self.download_seconds = max(0.0, float(download_seconds))
        self.cooldown_seconds = (
            float(cooldown_seconds) if cooldown_seconds is not None else sefaz_cooldown_seconds()
        )
        self._clock = clock or time.monotonic
        self._sleep = sleep or time.sleep
        self._lock = threading.Lock()
        self._download_condition = threading.Condition(self._lock)
        self._lane_tickets: dict[str, deque] = {}
        self._next = {"soap": 0.0, "download": 0.0}
        self._lane_state: dict[str, str] = {}
        self._lane_cooldown_until: dict[str, float] = {}
        self._lane_probe: dict[str, _DownloadProbe] = {}

    def download_state(self, lane: str = "download") -> str:
        with self._lock:
            return self._roll_download_state_locked(lane, float(self._clock()))

    def download_admission(self, lane: str = "download") -> bool:
        """False enquanto o cooldown do IP não venceu ou a sonda half_open dele já saiu."""
        with self._lock:
            state = self._roll_download_state_locked(lane, float(self._clock()))
            if state == "cooldown":
                return False
            if state == "half_open" and lane in self._lane_probe:
                return False
            return True

    def _roll_download_state_locked(self, lane: str, now: float) -> str:
        state = self._lane_state.get(lane, "available")
        if state == "cooldown" and now >= self._lane_cooldown_until.get(lane, 0.0):
            state = "half_open"
            self._lane_state[lane] = state
        return state

    def _enter_cooldown_locked(self, lane: str, now: float) -> None:
        self._lane_state[lane] = "cooldown"
        self._lane_cooldown_until[lane] = now + self.cooldown_seconds
        self._lane_probe.pop(lane, None)
        self._download_condition.notify_all()

    def note_remote_limit(self, lane: str = "download") -> None:
        with self._lock:
            self._enter_cooldown_locked(lane, float(self._clock()))

    def finish_download_probe(self, probe: object | None, *, succeeded: bool) -> None:
        if not isinstance(probe, _DownloadProbe):
            return
        with self._lock:
            if self._lane_probe.get(probe.lane) is not probe:
                return
            if succeeded:
                self._lane_state[probe.lane] = "available"
                self._lane_probe.pop(probe.lane, None)
                self._download_condition.notify_all()
            else:
                self._enter_cooldown_locked(probe.lane, float(self._clock()))

    def release_download_probe(self, probe: object | None) -> None:
        """Sonda que não chegou à SVRS: o IP segue em half_open, sem novo cooldown."""
        if not isinstance(probe, _DownloadProbe):
            return
        with self._lock:
            if self._lane_probe.get(probe.lane) is probe:
                self._lane_probe.pop(probe.lane, None)
                self._download_condition.notify_all()

    @property
    def _download_tickets(self) -> list:
        return [ticket for queue in self._lane_tickets.values() for ticket in queue]

    def begin_download(
        self, notify_wait=None, lane: str = "download", stop_event=None,
    ) -> tuple[str, object | None]:
        """Cada IP espera só o próprio intervalo e o próprio cooldown.

        Depois de um limite naquele IP, só uma sonda sai por ele; a próxima chave
        do mesmo IP espera o resultado da sonda em vez de virar falha local.
        """
        ticket = object()
        last_notification = float(self._clock()) - 30.0
        with self._download_condition:
            self._lane_tickets.setdefault(lane, deque()).append(ticket)
        try:
            while True:
                if stop_event is not None and stop_event.is_set():
                    return "cancelled", None
                probe_pending = False
                with self._download_condition:
                    now = float(self._clock())
                    lane_queue = self._lane_tickets.get(lane) or deque()
                    is_head = bool(lane_queue) and lane_queue[0] is ticket
                    delay = 0.0
                    if is_head:
                        state = self._roll_download_state_locked(lane, now)
                        if state == "cooldown":
                            delay = max(0.0, self._lane_cooldown_until.get(lane, 0.0) - now)
                        elif lane in self._lane_probe:
                            probe_pending = True
                        else:
                            delay = max(0.0, self._next.get(lane, 0.0) - now)
                            if delay == 0:
                                self._next[lane] = now + self.download_seconds
                                probe = None
                                if state == "half_open":
                                    probe = _DownloadProbe(lane)
                                    self._lane_probe[lane] = probe
                                return "call", probe
                # Heartbeat e sono ficam fora do lock. Outro IP não entra nesta fila.
                if notify_wait and now - last_notification >= 30.0:
                    notify_wait()
                    last_notification = float(self._clock())
                if is_head and delay > 0:
                    if stop_event is not None:
                        stop_event.wait(min(delay, 30.0))
                    else:
                        self._sleep(min(delay, 30.0) if notify_wait else delay)
                else:
                    with self._download_condition:
                        lane_queue = self._lane_tickets.get(lane) or deque()
                        if probe_pending or not lane_queue or lane_queue[0] is not ticket:
                            self._download_condition.wait(timeout=1.0 if stop_event is not None else 30.0)
        finally:
            with self._download_condition:
                lane_queue = self._lane_tickets.get(lane)
                if lane_queue is not None and ticket in lane_queue:
                    lane_queue.remove(ticket)
                if lane_queue is not None and not lane_queue:
                    self._lane_tickets.pop(lane, None)
                self._download_condition.notify_all()

    def wait(self, channel: str) -> float:
        spacing = self.soap_seconds if channel == "soap" else self.download_seconds
        with self._lock:
            now = float(self._clock())
            earliest = self._next.get(channel, 0.0)
            if channel == "download":
                earliest = max(earliest, self._lane_cooldown_until.get(channel, 0.0))
            delay = max(0.0, earliest - now)
            self._next[channel] = now + delay + spacing
        if delay > 0:
            self._sleep(delay)
        return delay

    def arm_same_key_retry(self, seconds: float, lane: str = "download") -> None:
        """A próxima espera do download desta chave fica em `seconds`, sem furar o cooldown."""
        with self._lock:
            now = float(self._clock())
            target = now + max(0.0, float(seconds))
            if self._roll_download_state_locked(lane, now) == "cooldown":
                target = max(target, self._lane_cooldown_until.get(lane, 0.0))
            self._next[lane] = max(self._next.get(lane, 0.0), target)


def collect_parallel_downloads(
    futures: dict,
    *,
    on_done,
    on_timeout,
    on_heartbeat,
    stop_event=None,
    deadline_seconds: float = PARALLEL_WAVE_DEADLINE_SECONDS,
    heartbeat_seconds: float = PARALLEL_HEARTBEAT_SECONDS,
    grace_seconds: float = PARALLEL_IN_FLIGHT_GRACE_SECONDS,
    clock=None,
    wait_fn=None,
) -> None:
    """Cada IP devolve a sua nota.

    No prazo da onda, o stop_event impede novas chamadas (quem não saiu volta adiado)
    e quem já está no HTTP ganha `grace_seconds` para terminar; o XML que chegar é salvo.
    Só quem não volta nem na tolerância vira timeout.
    """
    clock = clock or time.monotonic
    wait_fn = wait_fn or wait
    pending = set(futures)
    started = clock()
    last_beat = started
    total = len(pending)
    deadline = deadline_seconds

    def report_if_due(completed: int) -> None:
        nonlocal last_beat
        if clock() - last_beat >= heartbeat_seconds:
            on_heartbeat(completed, total)
            last_beat = clock()

    while pending:
        ready = {future for future in pending if future.done()}
        for future in ready:
            pending.discard(future)
            on_done(future)
            report_if_due(total - len(pending))
        if not pending:
            return
        remaining = deadline - (clock() - started)
        if remaining <= 0 and deadline == deadline_seconds and stop_event is not None and grace_seconds > 0:
            stop_event.set()
            deadline = deadline_seconds + grace_seconds
            continue
        if remaining <= 0:
            if stop_event is not None:
                stop_event.set()
            for future in list(pending):
                pending.discard(future)
                on_timeout(future)
                report_if_due(total - len(pending))
            return
        report_if_due(total - len(pending))
        wait_fn(
            pending,
            timeout=min(heartbeat_seconds, remaining),
            return_when=FIRST_COMPLETED,
        )


def discovery_action(status: str, artificial: str, real_key: str) -> tuple[str, str]:
    """absent avança o cursor. found só avança depois do ack. hold não passa do número."""
    if status == "217":
        return "absent", ""
    if status == "100" and len(artificial) == 44:
        return "found", artificial
    if status == "613" and len(real_key) == 44 and real_key != artificial:
        return "found", real_key
    return "hold", ""


def apply_discovery_step(
    safe_aamm: str,
    safe_nnf: int,
    aamm: str,
    number: int,
    status: str,
    artificial: str,
    real_key: str,
    acked: bool,
) -> tuple[str, int, str, str]:
    """Cursor novo, ação e chave. Sem ack, o cursor fica no valor anterior."""
    action, key = discovery_action(status, artificial, real_key)
    if action == "hold" or not acked:
        return safe_aamm, safe_nnf, action, key
    return aamm, number, action, key


def budget_reached_message(saved: int) -> str:
    return (
        f"Pausa preventiva da SVRS · {saved} XML salvos nesta vez. "
        "A empresa cede a vez e o restante continua na fila."
    )


def discovery_scan_complete(reason: str, found_count: int = 0) -> bool:
    """Somente a sequencia de ausencias confirmadas encerra a varredura."""
    return reason == "gap"


def download_retries_immediately(kind: str, attempt: int) -> bool:
    """attempt começa em 0. Limite da SVRS e XML ausente não repetem na hora."""
    limit = 3 if kind in {"timeout", "http"} else 1
    return attempt + 1 < limit


def download_retries_same_key(kind: str, attempt: int) -> bool:
    """Página sem XML: a mesma chave volta depois de 60 s, até 3 vezes. Limite entra em cooldown."""
    if kind != "no_xml":
        return False
    return attempt + 1 < PORTAL_EMPTY_RETRY_LIMIT


_shared_limiter: SvrsRateLimiter | None = None
_shared_limiter_guard = threading.Lock()


def shared_rate_limiter(soap_seconds: float, download_seconds: float) -> SvrsRateLimiter:
    """Um relógio para o processo. O job seguinte não começa do zero."""
    global _shared_limiter
    with _shared_limiter_guard:
        if _shared_limiter is None:
            _shared_limiter = SvrsRateLimiter(
                soap_seconds=soap_seconds,
                download_seconds=download_seconds,
            )
        else:
            _shared_limiter.soap_seconds = max(_shared_limiter.soap_seconds, float(soap_seconds))
            _shared_limiter.download_seconds = max(
                _shared_limiter.download_seconds,
                float(download_seconds),
            )
        return _shared_limiter


def reset_shared_rate_limiter() -> None:
    global _shared_limiter
    with _shared_limiter_guard:
        _shared_limiter = None


class TransportCircuitBreaker:
    """Aberto só por falha de transporte. Limite do portal não abre o circuito."""

    def __init__(
        self,
        threshold: int = CIRCUIT_FAILURE_THRESHOLD,
        cooldown_seconds: float | None = None,
        clock: Any = None,
    ) -> None:
        self.threshold = max(1, int(threshold))
        self.cooldown_seconds = (
            float(cooldown_seconds) if cooldown_seconds is not None else sefaz_cooldown_seconds()
        )
        self._clock = clock or time.monotonic
        self._lock = threading.Lock()
        self.state = "closed"
        self.failures = 0
        self.open_until = 0.0
        self.probe_used = False

    def allow_call(self) -> bool:
        with self._lock:
            now = float(self._clock())
            if self.state == "open":
                if now < self.open_until:
                    return False
                self.state = "half_open"
                self.probe_used = False
            if self.state == "half_open":
                if self.probe_used:
                    return False
                self.probe_used = True
                return True
            return True

    def note_success(self) -> None:
        with self._lock:
            self.state = "closed"
            self.failures = 0
            self.probe_used = False

    def note_transport_failure(self) -> None:
        with self._lock:
            now = float(self._clock())
            if self.state == "half_open":
                self.state = "open"
                self.open_until = now + self.cooldown_seconds
                self.probe_used = False
                return
            self.failures += 1
            if self.failures >= self.threshold:
                self.state = "open"
                self.open_until = now + self.cooldown_seconds


_shared_circuit: TransportCircuitBreaker | None = None
_shared_circuit_guard = threading.Lock()


def shared_transport_circuit() -> TransportCircuitBreaker:
    global _shared_circuit
    with _shared_circuit_guard:
        if _shared_circuit is None:
            _shared_circuit = TransportCircuitBreaker()
        return _shared_circuit


def reset_shared_transport_circuit() -> None:
    global _shared_circuit
    with _shared_circuit_guard:
        _shared_circuit = None


def lane_uses_shared_circuit(lane: str, transport: OutboundTransportManager | None) -> bool:
    """Um IP preso a uma nota não representa a SVRS.

    A falha do túnel dele não pode abrir o circuito e impedir os outros IPs de tentar.
    """
    if transport is None or not transport.enabled:
        return True
    proxy_routes = [route for route in transport.routes if route.proxy_url]
    return not (len(proxy_routes) == 1 and str(lane).startswith("proxy-ip:"))


@dataclass
class OutboundRoute:
    outbound_id: str
    proxy_url: str | None = None
    username: str = ""
    password: str = ""
    health: str = "healthy"
    unhealthy_until: float = 0.0


class OutboundTransportManager:
    """Saída de rede. PROXY_ENABLED=false usa a conexão direta do processo.

    Falha de proxy pode trocar de saída. Resposta de limite da SVRS não troca.
    """

    def __init__(
        self,
        routes: list[OutboundRoute],
        enabled: bool = False,
        cooldown_seconds: float | None = None,
        clock: Any = None,
    ) -> None:
        self.routes = routes or [OutboundRoute("direct", None)]
        self.enabled = enabled and any(route.proxy_url for route in self.routes)
        self.cooldown_seconds = (
            float(cooldown_seconds) if cooldown_seconds is not None else sefaz_cooldown_seconds()
        )
        self._clock = clock or time.monotonic
        self._lock = threading.Lock()
        self.index = 0

    @classmethod
    def from_env(cls, environ: dict[str, str] | None = None) -> "OutboundTransportManager":
        env = environ if environ is not None else os.environ
        enabled = str(env.get("PROXY_ENABLED", "false")).strip().lower() in {"1", "true", "yes", "sim"}
        if not enabled:
            return cls([OutboundRoute("direct", None)], enabled=False)
        specs = [("outbound-1", "PROXY_URL", "PROXY_USERNAME", "PROXY_PASSWORD")]
        specs += [
            (f"outbound-{number}", f"PROXY_URL_{number}", f"PROXY_USERNAME_{number}", f"PROXY_PASSWORD_{number}")
            for number in (2, 3)
        ]
        routes: list[OutboundRoute] = []
        for outbound_id, url_key, user_key, password_key in specs:
            proxy_url = str(env.get(url_key) or "").strip()
            if not proxy_url:
                continue
            routes.append(
                OutboundRoute(
                    outbound_id,
                    proxy_url,
                    str(env.get(user_key) or ""),
                    str(env.get(password_key) or ""),
                )
            )
        if not routes:
            return cls([OutboundRoute("direct", None)], enabled=False)
        return cls(routes, enabled=True)

    def current(self) -> OutboundRoute:
        with self._lock:
            self._refresh_locked(float(self._clock()))
            return self.routes[self.index]

    def _refresh_locked(self, now: float) -> None:
        for route in self.routes:
            if route.health == "unhealthy" and now >= route.unhealthy_until:
                route.health = "healthy"
        if self.routes[self.index].health == "healthy":
            return
        for step in range(1, len(self.routes) + 1):
            candidate = (self.index + step) % len(self.routes)
            if self.routes[candidate].health == "healthy":
                self.index = candidate
                return

    def _proxy_auth_url(self, route: OutboundRoute) -> str:
        raw = str(route.proxy_url or "")
        if not route.username:
            return raw
        parsed = urlparse(raw)
        host = parsed.hostname or ""
        port = f":{parsed.port}" if parsed.port else ""
        scheme = parsed.scheme or "http"
        user = quote(route.username, safe="")
        password = quote(route.password, safe="")
        return f"{scheme}://{user}:{password}@{host}{port}"

    def requests_proxies(self) -> dict[str, str] | None:
        if not self.enabled:
            return None
        route = self.current()
        if not route.proxy_url:
            return None
        url = self._proxy_auth_url(route)
        return {"http": url, "https": url}

    def apply(self, session: requests.Session) -> None:
        """Define o proxy da sessão. Não altera session.verify."""
        session.proxies.clear()
        proxies = self.requests_proxies()
        if proxies:
            session.proxies.update(proxies)

    def note_infrastructure_failure(self) -> bool:
        with self._lock:
            now = float(self._clock())
            current = self.routes[self.index]
            current.health = "unhealthy"
            current.unhealthy_until = now + self.cooldown_seconds
            origin = self.index
            for step in range(1, len(self.routes) + 1):
                candidate = (origin + step) % len(self.routes)
                if candidate != origin and self.routes[candidate].health == "healthy":
                    self.index = candidate
                    return True
            return False

    def note_remote_limit(self) -> None:
        """Limite da SVRS não troca a saída."""
        return None

    def note_success(self) -> None:
        with self._lock:
            self.routes[self.index].health = "healthy"
            self.routes[self.index].unhealthy_until = 0.0

    def public_status(self) -> dict[str, Any]:
        """Estado operacional sem URL, usuario ou senha do proxy."""
        route = self.current()
        return {
            "enabled": self.enabled,
            "routes": len(self.routes) if self.enabled else 0,
            "outbound_id": route.outbound_id if self.enabled else "direct",
            "outbound_health": route.health,
        }


_shared_transport: OutboundTransportManager | None = None
_shared_transport_guard = threading.Lock()


# A API da Webshare chegou a levar ~5 s só para responder 401 (18/11); 5 s de leitura derrubava a lista.
WEBSHARE_READ_TIMEOUT = float(os.getenv("NFCE_WEBSHARE_READ_TIMEOUT", "20"))
# Última lista completa: usada quando a Webshare fica lenta, em vez de cair nos 2 proxies fixos.
WEBSHARE_CACHE_TTL_SECONDS = float(os.getenv("NFCE_WEBSHARE_CACHE_TTL_SECONDS", str(6 * 3600)))
_webshare_cache_lock = threading.Lock()
_webshare_cache: dict[str, tuple[float, list[OutboundRoute]]] = {}


def reset_webshare_routes_cache() -> None:
    with _webshare_cache_lock:
        _webshare_cache.clear()


# A API da Webshare oscila (0,6 s, 9,6 s, sem resposta em 30 s em 18/11): sem lista guardada,
# tenta de novo antes de cair nos proxies fixos.
WEBSHARE_LIST_ATTEMPTS = max(1, int(os.getenv("NFCE_WEBSHARE_LIST_ATTEMPTS", "3")))
WEBSHARE_RETRY_PAUSE_SECONDS = 2.0


def webshare_pilot_routes(
    api_key: str, plan_id: str, limit: int = 100, clock=None, sleep=None,
) -> list[OutboundRoute]:
    """Lista da Webshare; se a chamada falhar, reaproveita a última lista completa ainda válida.

    Sem lista válida guardada (processo recém-iniciado), tenta até WEBSHARE_LIST_ATTEMPTS vezes.
    """
    clock = clock or time.monotonic
    sleep = sleep or time.sleep
    cache_key = plan_id or "-"
    routes: list[OutboundRoute] = []
    for attempt in range(WEBSHARE_LIST_ATTEMPTS):
        now = float(clock())
        fetched, complete = _fetch_webshare_routes(api_key, plan_id, limit)
        if len(fetched) > len(routes):
            routes = fetched
        with _webshare_cache_lock:
            if complete and fetched:
                _webshare_cache[cache_key] = (now, list(fetched))
                return fetched
            cached = _webshare_cache.get(cache_key)
        if cached and now - cached[0] < WEBSHARE_CACHE_TTL_SECONDS:
            break
        if attempt + 1 < WEBSHARE_LIST_ATTEMPTS:
            sleep(WEBSHARE_RETRY_PAUSE_SECONDS)
    now = float(clock())
    if cached and now - cached[0] < WEBSHARE_CACHE_TTL_SECONDS and len(cached[1]) > len(routes):
        _logger.warning(json.dumps({
            "event": "nfce_webshare_list_cached",
            "routes_fetched": len(routes),
            "routes_cached": len(cached[1][:limit]),
            "cache_age_s": int(now - cached[0]),
        }))
        return list(cached[1][:limit])
    return routes


def _fetch_webshare_routes(api_key: str, plan_id: str, limit: int) -> tuple[list[OutboundRoute], bool]:
    routes: list[OutboundRoute] = []
    seen_addresses: set[str] = set()
    try:
        for page in range(1, 1 + (limit + 24) // 25 + 3):
            params = {"mode": "direct", "page": page, "page_size": 25, "valid": "true"}
            if plan_id:
                params["plan_id"] = plan_id
            response = requests.get(
                "https://proxy.webshare.io/api/v2/proxy/list/",
                params=params, headers={"Authorization": f"Token {api_key}"},
                timeout=(3, WEBSHARE_READ_TIMEOUT), allow_redirects=False,
            )
            if response.status_code != 200:
                _logger.warning(json.dumps({
                    "event": "nfce_webshare_list_failed",
                    "status": response.status_code,
                    "page": page,
                    "plan_set": bool(plan_id),
                }))
                return routes, False
            data = response.json()
            for proxy in data["results"]:
                try:
                    address = str(ipaddress.IPv4Address(proxy["proxy_address"]))
                    port = int(proxy["port"])
                except (ValueError, TypeError, KeyError):
                    continue
                if not proxy.get("valid") or address in seen_addresses or not 1 <= port <= 65535:
                    continue
                seen_addresses.add(address)
                routes.append(OutboundRoute(
                    f"outbound-{len(routes) + 1}", f"http://{address}:{port}",
                    str(proxy["username"]), str(proxy["password"]),
                ))
                if len(routes) == limit:
                    return routes, True
            if not data.get("next"):
                break
    except (requests.RequestException, ValueError, TypeError, KeyError) as exc:
        _logger.warning(json.dumps({
            "event": "nfce_webshare_list_error",
            "error": type(exc).__name__,
            "routes_so_far": len(routes),
        }))
        return routes, False
    return routes, True


def shared_outbound_transport() -> OutboundTransportManager:
    global _shared_transport
    with _shared_transport_guard:
        if _shared_transport is None:
            _shared_transport = OutboundTransportManager.from_env()
        return _shared_transport


def reset_shared_outbound_transport() -> None:
    global _shared_transport
    with _shared_transport_guard:
        _shared_transport = None



def callback_backoff_seconds(attempt: int, jitter_seconds: float = 0) -> float:
    return (0.5 * (2 ** attempt)) + max(0.0, jitter_seconds)


_LOG_SECRET = re.compile(
    r"senha|password|pfx|private|jwt|service_role|authorization|token|secret|apikey",
    re.I,
)


def _redact_log_value(value: Any) -> Any:
    if value is None or isinstance(value, (int, float, bool)):
        return value
    text = str(value)
    if "BEGIN " in text or text.startswith("eyJ") or "Bearer " in text:
        return ""
    if "://" in text and "@" in text:
        return "[redacted-url]"
    return value


def log_attempt(
    *,
    run_id: str = "",
    empresa_id: str = "",
    aamm: str = "",
    nnf: int | None = None,
    chave: str = "",
    etapa: str,
    tentativa: int,
    duracao_ms: int,
    http: int | None = None,
    categoria: str,
    retry: bool = False,
    proxima_tentativa: str = "",
    fase: str = "",
    resultado: str = "",
    backoff: str = "",
    cooldown: str = "",
    circuit_state: str = "",
    proxy_enabled: bool | None = None,
    outbound_id: str = "",
    outbound_health: str = "",
    failover: bool = False,
    cstat: str = "",
    detalhe: str = "",
) -> dict[str, Any]:
    """Registro da tentativa. Senha, PFX, JWT, token e URL com credencial não entram."""
    raw = {
        "event": "nfce_attempt",
        "timestamp": datetime.now(timezone.utc).isoformat(),
        "run_id": run_id,
        "empresa_id": empresa_id,
        "aamm": aamm,
        "nnf": nnf,
        "chave": chave,
        "etapa": etapa,
        "fase": fase or etapa,
        "tentativa": tentativa,
        "duracao_ms": duracao_ms,
        "http": http,
        "status_http": http,
        "cstat": cstat,
        "detalhe": detalhe,
        "categoria": categoria,
        "resultado": resultado or categoria,
        "retry": retry,
        "backoff": backoff,
        "cooldown": cooldown,
        "circuit_state": circuit_state,
        "proxima_tentativa": proxima_tentativa,
        "proxy_enabled": proxy_enabled,
        "outbound_id": outbound_id,
        "outbound_health": outbound_health,
        "failover": failover,
    }
    record: dict[str, Any] = {}
    for key, value in raw.items():
        if _LOG_SECRET.search(key):
            continue
        record[key] = _redact_log_value(value)
    _logger.info(json.dumps(record, ensure_ascii=False))
    return record


class _PortalDiagnostics(HTMLParser):
    def __init__(self):
        super().__init__()
        self.in_title = False
        self.title: list[str] = []
        self.forms: list[dict[str, str]] = []
        self.fields: set[str] = set()

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if tag == "title":
            self.in_title = True
        elif tag == "form":
            action = urlparse(values.get("action") or "")
            self.forms.append({"method": (values.get("method") or "get").lower(),
                               "action_path": action.path[:200]})
        elif tag in {"input", "select", "textarea"} and values.get("name"):
            self.fields.add(values["name"][:100])

    def handle_endtag(self, tag):
        if tag == "title":
            self.in_title = False

    def handle_data(self, data):
        if self.in_title:
            self.title.append(data)


def _block_excerpt(text: str, hints: list[str]) -> str:
    """Trecho curto e sem marcação do aviso de bloqueio; dígitos viram # (sem CNPJ/chave)."""
    if not hints:
        return ""
    plain = re.sub(r"(?is)<(script|style)\b.*?</\1\s*>", " ", text or "")
    plain = re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", plain)))
    index = plain.lower().find(hints[0])
    if index < 0:
        return ""
    excerpt = plain[max(0, index - 120):index + 120].strip()
    return re.sub(r"\d", "#", excerpt)


def _log_remote_response(response: requests.Response, phase: str, started: float,
                         context: dict[str, Any] | None = None) -> None:
    text = response.text
    sample = html.unescape(text or "")[:8000].lower()
    status, reason, _ = extract_status(text) if phase == "consulta_soap" else ("", "", "")
    endpoint = urlparse(response.url or "")
    page = _PortalDiagnostics()
    if phase.startswith("portal_"):
        page.feed(text)
    # Only allowlisted evidence is emitted; never log HTML forms, cookies or XML bodies.
    evidence = {
        "endpoint": f"{endpoint.hostname or ''}{endpoint.path}",
        "content_type": response.headers.get("Content-Type", "")[:120],
        "response_bytes": len(response.content),
        "redirect_statuses": [item.status_code for item in response.history],
        "block_signals": [hint for hint in _RATE_LIMIT_HINTS if hint in sample],
        "block_excerpt": _block_excerpt(text, [hint for hint in _RATE_LIMIT_HINTS if hint in sample]),
        "unavailable_signals": [hint for hint in _UNAVAILABLE_HINTS if hint in sample],
        "xMotivo": _redact_log_value(reason[:500]),
        "has_xml": bool(extract_downloaded_xml(text)) if phase == "portal_post" else False,
        "page_title": _redact_log_value(" ".join(page.title).strip()[:200]),
        "forms": page.forms[:10],
        "field_names": sorted(page.fields)[:50],
        "captcha_present": "captcha" in sample,
        "certificate_required": "exige certificado digital" in sample,
        "processing_error": "erro no processamento" in sample,
        "xml_markup_present": any(marker in text for marker in (
            "<nfeProc", "<NFe", "&lt;nfeProc", "&lt;NFe")),
    }
    log_attempt(
        **(context or {}), etapa=phase, duracao_ms=int((time.perf_counter() - started) * 1000),
        http=response.status_code, categoria=status or classify_portal_body(response.status_code, text),
        cstat=status, detalhe=json.dumps(evidence, ensure_ascii=False),
    )


_RATE_LIMIT_HINTS = (
    "muitas consultas",
    "muitas requisi",
    "excesso de requis",
    "too many",
    "bloqueio",
    "bloqueado",
    "tente novamente mais tarde",
    "limite de acesso",
    "acesso temporariamente",
)
_UNAVAILABLE_HINTS = (
    "cancelad",
    "inexistente",
    "não encontr",
    "nao encontr",
    "documento inválido",
    "documento invalido",
    "denegad",
    "chave de acesso inválida",
    "chave de acesso invalida",
)


_SVRS_TZ = timezone(timedelta(hours=-3))
_BLOCKED_UNTIL_RE = re.compile(
    r"bloquead[oa]\s+at[ée]\s+(\d{2})/(\d{2})/(\d{4})\s+(\d{2}):(\d{2})", re.IGNORECASE,
)
_BLOCKED_UNTIL_MESSAGE_RE = re.compile(r"Bloqueio da SVRS até (\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}[+-]\d{2}:\d{2})")


def svrs_blocked_until(text: str) -> datetime | None:
    """Horário de "Acesso ao Download do XML bloqueado até dd/mm/aaaa hh:mm" (Brasília), em UTC."""
    match = _BLOCKED_UNTIL_RE.search(html.unescape(text or ""))
    if not match:
        return None
    day, month, year, hour, minute = (int(part) for part in match.groups())
    try:
        local = datetime(year, month, day, hour, minute, tzinfo=_SVRS_TZ)
    except ValueError:
        return None
    return local.astimezone(timezone.utc)


def rate_limit_message(text: str, status_code: int = 0) -> str:
    """Mensagem de limite; quando a SVRS informa o fim do bloqueio, ele vai junto (ISO, -03:00)."""
    message = download_failure_message("rate_limit", status_code)
    until = svrs_blocked_until(text)
    if until is not None:
        message += f" Bloqueio da SVRS até {until.astimezone(_SVRS_TZ).isoformat(timespec='seconds')}."
    return message


def blocked_until_from_message(message: str | None) -> datetime | None:
    match = _BLOCKED_UNTIL_MESSAGE_RE.search(message or "")
    if not match:
        return None
    try:
        return datetime.fromisoformat(match.group(1)).astimezone(timezone.utc)
    except ValueError:
        return None


def classify_portal_body(status_code: int, text: str) -> str:
    """rate_limit no 429 ou no HTML de bloqueio. 503 sem esse texto é falha transitória."""
    sample = html.unescape(text or "")[:8000].lower()
    if status_code in {401, 403} or any(hint in sample for hint in (
        "/erro/forbidden", "acesso negado", "access denied",
    )):
        return "access_denied"
    if status_code == 429 or any(hint in sample for hint in _RATE_LIMIT_HINTS):
        return "rate_limit"
    if any(hint in sample for hint in _UNAVAILABLE_HINTS):
        return "unavailable"
    if status_code >= 500:
        return "http"
    return "no_xml"


def download_failure_message(kind: str, status_code: int = 0) -> str:
    if kind == "access_denied":
        return (
            "Acesso recusado pelo portal de download (Forbidden). "
            "Verifique o certificado e a permissao de acesso do emitente. "
            "A chave foi preservada; isto nao confirma ausencia de XML."
        )
    if kind == "rate_limit":
        return (
            "Limite da SVRS: muitas consultas em sequência. "
            "Esta NFC-e continua na fila. O lote pausa 1 min para não tomar bloqueio."
        )
    if kind == "unavailable":
        return (
            "NFC-e sem XML no portal da SVRS (cancelada ou indisponível). "
            "Não é falha de conexão."
        )
    if kind == DEFERRED_KIND:
        return (
            "Download adiado: o lote parou antes de chamar a SVRS. "
            "Esta NFC-e continua na fila, sem contar como falha."
        )
    if kind == "timeout":
        return (
            "A SVRS não respondeu a tempo. "
            "A chave continua na fila e será tentada de novo com intervalo de 1 min."
        )
    if kind == "http":
        code = f" HTTP {status_code}" if status_code else ""
        return (
            f"A SVRS retornou erro{code}. "
            "A chave continua na fila para o próximo lote."
        )
    if kind == "circuit_open":
        return (
            "Consulta à SVRS em pausa depois de falhas de rede seguidas. "
            "Esta NFC-e continua na fila."
        )
    if kind == "proxy":
        return (
            "A saída de rede configurada falhou antes de alcançar a SVRS. "
            "Esta NFC-e continua na fila."
        )
    return (
        "O portal da SVRS respondeu, mas não trouxe o XML desta chave. "
        "Nova tentativa no próximo lote."
    )


def extract_downloaded_xml(text: str) -> str | None:
    cleaned = text.replace(r'\"', '"').replace(r"\/", "/")
    # Validate before decoding: XML entities such as &amp; must stay intact.
    for _ in range(3):
        for opening, closing in (("<nfeProc", "</nfeProc>"), ("<NFe", "</NFe>")):
            start, end = cleaned.find(opening), cleaned.rfind(closing)
            if start >= 0 and end > start:
                candidate = cleaned[start : end + len(closing)].strip()
                try:
                    ET.fromstring(candidate)
                    return candidate
                except ET.ParseError:
                    continue
        decoded = html.unescape(cleaned)
        if decoded == cleaned:
            break
        cleaned = decoded
    return None


def _xml_emission_date(xml: str) -> str:
    match = re.search(r"<dhEmi>([^<]+)</dhEmi>", xml)
    return match.group(1).strip() if match else ""


def _anon_headers() -> dict[str, str]:
    anon_key = os.getenv(
        "SUPABASE_ANON_KEY",
        "eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9.eyJpc3MiOiJzdXBhYmFzZSIsInJlZiI6InZxaHRieWllY3N4eHByaWtwbnVzIiwicm9sZSI6ImFub24iLCJpYXQiOjE3NjYwNjU3OTUsImV4cCI6MjA4MTY0MTc5NX0.aOvciVxs4NjCpHEYZXQziJy-0PQpcy4h-E2CbMZWKJ8",
    )
    return {
        "Content-Type": "application/json",
        "apikey": anon_key,
        "Authorization": f"Bearer {anon_key}",
    }


def _callback(job: Job, event: str, **payload: Any) -> None:
    """Entrega somente ao Supabase configurado no servidor; nunca aceita URL do cliente."""
    if not job.callback_token or not job.external_run_id:
        return
    supabase_url = os.getenv("SUPABASE_URL", "https://vqhtbyiecsxxprikpnus.supabase.co").rstrip("/")
    parsed = urlparse(supabase_url)
    if parsed.scheme != "https" or parsed.hostname != "vqhtbyiecsxxprikpnus.supabase.co":
        raise RuntimeError("Destino persistente NFC-e não autorizado.")
    request_body = {
        "action": "callback", "event": event,
        "run_id": job.external_run_id, "token": job.callback_token, **payload,
    }
    last_error = ""
    timeout = 12 if event == "progress" else REQUEST_TIMEOUT
    attempts = 1 if event == "progress" else 3
    started = time.perf_counter()
    http_status: int | None = None
    categoria = "CALLBACK_ERROR"
    for attempt in range(attempts):
        try:

            response = requests.post(
                f"{supabase_url}/functions/v1/nfce-download",
                json=request_body,
                headers=_anon_headers(),
                timeout=timeout,
            )
            http_status = response.status_code
            if response.ok:
                categoria = "SUCCESS"
                log_attempt(
                    run_id=job.external_run_id or "",
                    empresa_id=job.empresa_id,
                    aamm=str(payload.get("aamm") or ""),
                    nnf=payload.get("number") if isinstance(payload.get("number"), int) else None,
                    chave=str(payload.get("key") or ""),
                    etapa="callback",
                    tentativa=attempt + 1,
                    duracao_ms=int((time.perf_counter() - started) * 1000),
                    http=http_status,
                    categoria=categoria,
                    retry=attempt > 0,
                )
                return
            try:
                body = response.json()
                detail = str(body.get("error") or body.get("message") or "")
            except (ValueError, AttributeError):
                detail = response.text.strip()
            detail = re.sub(r"\s+", " ", detail)[:500] or response.reason
            last_error = f"Callback NFC-e falhou ({response.status_code}): {detail}"
            if response.status_code < 500:
                break
        except requests.RequestException as exc:
            last_error = f"Callback NFC-e indisponível: {exc}"
        if attempt < attempts - 1:
            time.sleep(callback_backoff_seconds(attempt, secrets.randbelow(250) / 1000))
    log_attempt(
        run_id=job.external_run_id or "",
        empresa_id=job.empresa_id,
        aamm=str(payload.get("aamm") or ""),
        nnf=payload.get("number") if isinstance(payload.get("number"), int) else None,
        chave=str(payload.get("key") or ""),
        etapa="callback",
        tentativa=attempts,
        duracao_ms=int((time.perf_counter() - started) * 1000),
        http=http_status,
        categoria=categoria,
        retry=attempts > 1,
    )
    if event == "progress":
        return
    raise RuntimeError(last_error or "Callback NFC-e falhou sem resposta.")


def _client_certificate_chain(
    cert: x509.Certificate, chain: list[x509.Certificate] | None
) -> list[x509.Certificate]:
    # Packaged public intermediates cover PFX exports that omit the issuer chain.
    bundle = Path(__file__).with_name("nfce-client-ca-chain.pem")
    candidates = list(chain or [])
    if bundle.is_file():
        candidates.extend(x509.load_pem_x509_certificates(bundle.read_bytes()))
    result: list[x509.Certificate] = []
    current = cert
    seen = {cert.fingerprint(hashes.SHA256())}
    now = datetime.now(timezone.utc)
    while current.issuer != current.subject:
        matches = [item for item in candidates if item.subject == current.issuer]
        if not matches:
            break
        issuer = None
        for candidate in matches:
            try:
                current.verify_directly_issued_by(candidate)
                constraints = candidate.extensions.get_extension_for_class(
                    x509.BasicConstraints
                ).value
                if not constraints.ca:
                    continue
                try:
                    usage = candidate.extensions.get_extension_for_class(x509.KeyUsage).value
                    if not usage.key_cert_sign:
                        continue
                except x509.ExtensionNotFound:
                    pass
                if not candidate.not_valid_before_utc <= now <= candidate.not_valid_after_utc:
                    continue
                issuer = candidate
                break
            except (ValueError, TypeError, x509.ExtensionNotFound, InvalidSignature):
                continue
        if issuer is None:
            raise ValueError("Cadeia intermediaria do certificado invalida ou expirada.")
        fingerprint = issuer.fingerprint(hashes.SHA256())
        if fingerprint in seen:
            raise ValueError("Ciclo na cadeia intermediaria do certificado.")
        seen.add(fingerprint)
        if issuer.subject == issuer.issuer:
            issuer.verify_directly_issued_by(issuer)
            break
        result.append(issuer)
        current = issuer
        if len(result) > 10:
            raise ValueError("Cadeia intermediaria do certificado excede o limite.")
    return result


def _certificate_files(pfx_bytes: bytes, password: str, directory: Path) -> tuple[Path, Path, str]:
    if len(pfx_bytes) > MAX_UPLOAD_BYTES:
        raise ValueError("Certificado excede o limite permitido.")
    if not pfx_bytes or len(pfx_bytes) < 64:
        raise ValueError("Certificado PFX vazio ou incompleto.")
    if pfx_bytes[:1] != b"\x30" and not pfx_bytes.startswith(b"\x80"):
        head = pfx_bytes[:32].lstrip()
        if head.startswith((b"-----BEGIN", b"MII", b"{", b"<")):
            raise ValueError(
                "Certificado não está em formato PFX/P12 binário "
                "(recebido texto/PEM/base64)."
            )
    try:
        key, cert, chain = pkcs12.load_key_and_certificates(
            pfx_bytes, password.encode("utf-8") if password else None
        )
    except ValueError as exc:
        message = str(exc).lower()
        if "password" in message or "mac" in message or "invalid" in message:
            raise ValueError(
                "Senha do certificado inválida ou PFX corrompido."
            ) from exc
        raise ValueError(f"Certificado ou senha inválidos: {exc}") from exc
    except Exception as exc:
        raise ValueError(f"Certificado ou senha inválidos: {exc}") from exc
    if key is None or cert is None:
        raise ValueError("O PFX não contém certificado e chave privada.")
    cert_path, key_path = directory / "client-cert.pem", directory / "client-key.pem"
    cert_data = cert.public_bytes(Encoding.PEM)
    for item in _client_certificate_chain(cert, chain):
        cert_data += item.public_bytes(Encoding.PEM)
    cert_path.write_bytes(cert_data)
    key_path.write_bytes(key.private_bytes(Encoding.PEM, PrivateFormat.PKCS8, NoEncryption()))
    cert_path.chmod(0o600)
    key_path.chmod(0o600)
    subject = cert.subject.rfc4514_string()
    common_names = cert.subject.get_attributes_for_oid(NameOID.COMMON_NAME)
    identity = " ".join([subject] + [item.value for item in common_names])
    cnpjs = re.findall(r"(?<!\d)(\d{14})(?!\d)", identity)
    return cert_path, key_path, cnpjs[-1] if cnpjs else ""


def _update(job: Job, **values: Any) -> None:
    with _jobs_lock:
        for key, value in values.items():
            setattr(job, key, value)
        job.updated_at = time.time()


def _consult(session: requests.Session, cfg: dict[str, Any], number: int, aamm: str,
             log_context: dict[str, Any] | None = None) -> tuple[str, str, str]:
    artificial = access_key(cfg, number, aamm)
    started = time.perf_counter()
    response = session.post(
        SVRS_CONSULTA_URL,
        data=soap_request(artificial).encode("utf-8"),
        headers={"Content-Type": f'application/soap+xml; charset=utf-8; action="{SOAP_ACTION}"'},
        timeout=REQUEST_TIMEOUT,
    )
    _log_remote_response(response, "consulta_soap", started, log_context or {"tentativa": 1, "chave": artificial})
    response.raise_for_status()
    status, reason, _ = extract_status(response.text)
    real_key = next(
        (key for key in re.findall(r"(?<!\d)\d{44}(?!\d)", response.text) if key != artificial),
        "",
    )
    return status, reason, real_key


def _consult_logged(
    session: requests.Session,
    cfg: dict[str, Any],
    number: int,
    aamm: str,
    run_id: str,
    empresa_id: str,
    circuit: TransportCircuitBreaker | None = None,
    transport: OutboundTransportManager | None = None,
) -> tuple[str, str, str]:
    started = time.perf_counter()
    http_status: int | None = None
    categoria = "UNKNOWN"
    error_type = ""
    failover = False
    route = transport.current() if transport else None
    try:
        if circuit and not circuit.allow_call():
            categoria = "circuit_open"
            return "", "circuit_open", ""
        status, reason, real_key = _consult(session, cfg, number, aamm, {
            "run_id": run_id, "empresa_id": empresa_id, "aamm": aamm,
            "nnf": number, "chave": access_key(cfg, number, aamm), "tentativa": 1,
            "outbound_id": route.outbound_id if route else "direct",
        })
        categoria = status or "UNKNOWN"
        if circuit:
            circuit.note_success()
        if transport:
            transport.note_success()
        return status, reason, real_key
    except requests.exceptions.ProxyError as exc:
        error_type = type(exc).__name__
        categoria = "proxy"
        failover = bool(transport and transport.note_infrastructure_failure())
        if failover and transport:
            transport.apply(session)
            route = transport.current()
        if circuit:
            circuit.note_transport_failure()
        return "", "proxy", ""
    except requests.HTTPError as exc:
        error_type = type(exc).__name__
        http_status = exc.response.status_code if exc.response is not None else None
        categoria = "REMOTE_5XX" if http_status and http_status >= 500 else "HTTP"
        if http_status and (http_status >= 500 or http_status in {408, 429}):
            if circuit:
                circuit.note_transport_failure()
            return "", "http_temporarily_unavailable", ""
        raise
    except requests.Timeout as exc:
        error_type = type(exc).__name__
        categoria = "TIMEOUT"
        if circuit:
            circuit.note_transport_failure()
        return "", "timeout", ""
    except requests.exceptions.SSLError:
        raise
    except requests.RequestException as exc:
        error_type = type(exc).__name__
        categoria = "NETWORK_ERROR"
        if circuit:
            circuit.note_transport_failure()
        return "", "network", ""
    finally:
        log_attempt(
            run_id=run_id,
            empresa_id=empresa_id,
            aamm=aamm,
            nnf=number,
            chave=access_key(cfg, number, aamm),
            etapa="consulta",
            tentativa=1,
            duracao_ms=int((time.perf_counter() - started) * 1000),
            http=http_status,
            categoria=categoria,
            detalhe=error_type,
            retry=failover,
            cstat=categoria if categoria.isdigit() else "",
            circuit_state=circuit.state if circuit else "",
            proxy_enabled=bool(transport and transport.enabled),
            outbound_id=route.outbound_id if route else "direct",
            outbound_health=route.health if route else "healthy",
            failover=failover,
        )


def _new_svrs_session(
    cert_path: Path,
    key_path: Path,
    verify_path: str,
    transport: OutboundTransportManager | None = None,
) -> requests.Session:
    """Session com certificado cliente e verify no bundle. Proxy só se estiver ligado."""
    session = requests.Session()
    session.cert = (str(cert_path), str(key_path))
    session.verify = verify_path
    if transport is not None:
        transport.apply(session)
    return session


def _consult_one(cert_path: Path, key_path: Path, verify_path: str, cfg: dict[str, Any], number: int, aamm: str) -> tuple[int, str, str, str]:
    session = _new_svrs_session(cert_path, key_path, verify_path)
    try:
        status, reason, real_key = _consult(session, cfg, number, aamm)
        return number, status, reason, real_key
    finally:
        session.close()


def _portal_http_failure(response: requests.Response) -> tuple[str, str] | None:
    if "/erro/forbidden" in str(response.url or "").lower():
        return "access_denied", download_failure_message("access_denied")
    if classify_portal_body(response.status_code, response.text) == "access_denied":
        return "access_denied", download_failure_message("access_denied")
    if response.status_code < 400:
        return None
    kind = classify_portal_body(response.status_code, response.text)
    if kind == "rate_limit" or response.status_code == 429:
        return "rate_limit", rate_limit_message(response.text, response.status_code)
    if kind == "unavailable":
        return "unavailable", download_failure_message("unavailable")
    return "http", download_failure_message("http", response.status_code)


def _download_one(
    cert_path: Path,
    key_path: Path,
    verify_path: str,
    item: dict[str, Any],
    limiter: SvrsRateLimiter | None = None,
    run_id: str = "",
    empresa_id: str = "",
    notify=None,
    notify_wait=None,
    session: requests.Session | None = None,
    transport: OutboundTransportManager | None = None,
    circuit: TransportCircuitBreaker | None = None,
    lane: str = "download",
    stop_event: threading.Event | None = None,
) -> tuple[dict[str, Any], str | None, str, str]:
    """Até 3 tentativas. Limite do portal entra em cooldown. Página sem XML repete a chave.

    O limitador espaça cada par GET+POST. GET e POST da mesma chave não esperam.
    verify permanece no bundle passado em verify_path.
    """
    owns_session = session is None
    active_session = session or _new_svrs_session(cert_path, key_path, verify_path, transport)
    interval = clamp_download_interval(int(item.get("_download_interval_seconds", SVRS_INTERVAL_MIN_SECONDS)))
    active = limiter or SvrsRateLimiter(soap_seconds=0.1, download_seconds=interval)
    breaker = circuit if circuit is not None and lane_uses_shared_circuit(lane, transport) else None
    route = transport.current() if transport else None
    try:
        kind = "no_xml"
        message = download_failure_message("no_xml")
        for attempt in range(sefaz_max_retries()):
            if stop_event is not None and stop_event.is_set():
                return item, None, download_failure_message(DEFERRED_KIND), DEFERRED_KIND
            if breaker and not breaker.allow_call():
                kind = "circuit_open"
                message = download_failure_message("circuit_open")
                log_attempt(
                    run_id=run_id,
                    empresa_id=empresa_id,
                    aamm=str(item.get("AAMM") or ""),
                    nnf=int(item["nNF"]) if item.get("nNF") is not None else None,
                    chave=str(item.get("chave_real") or ""),
                    etapa="download",
                    tentativa=attempt + 1,
                    duracao_ms=0,
                    http=None,
                    categoria=kind,
                    retry=False,
                    circuit_state=breaker.state,
                    proxy_enabled=bool(transport and transport.enabled),
                    outbound_id=route.outbound_id if route else "direct",
                    outbound_health=route.health if route else "healthy",
                )
                return item, None, message, kind
            if attempt and kind == "no_xml":
                active.arm_same_key_retry(PORTAL_EMPTY_RETRY_SECONDS, lane=lane)
                if notify:
                    notify(attempt)
            elif attempt and failure_policy(kind) == "backoff":
                delay = transient_backoff_seconds(attempt - 1)
                active.arm_same_key_retry(delay, lane=lane)
                if notify:
                    notify(attempt)
            slot, probe = active.begin_download(notify_wait=notify_wait, lane=lane, stop_event=stop_event)
            if slot == "skip":
                return item, None, "Sonda do portal da SVRS em andamento. A chave continua na fila.", "circuit_open"
            started = time.perf_counter()
            http_status: int | None = None
            error_type = ""
            failover = False
            probe_succeeded = False
            if slot == "cancelled" or (stop_event is not None and stop_event.is_set()):
                active.release_download_probe(probe)
                return item, None, download_failure_message(DEFERRED_KIND), DEFERRED_KIND
            try:
                if notify and attempt == 0:
                    notify(attempt)
                xml, kind, message, http_status = _download(active_session, item["chave_real"], {
                    "run_id": run_id, "empresa_id": empresa_id,
                    "aamm": str(item.get("AAMM") or ""), "nnf": item.get("nNF"),
                    "chave": str(item["chave_real"]), "tentativa": attempt + 1,
                    "outbound_id": route.outbound_id if route else "direct",
                })
                if xml:
                    kind = "ok"
                    probe_succeeded = True
            except requests.Timeout as exc:
                error_type = type(exc).__name__
                xml, kind, message = None, "timeout", download_failure_message("timeout")
                if breaker:
                    breaker.note_transport_failure()
            except requests.exceptions.ProxyError as exc:
                error_type = type(exc).__name__
                xml, kind, message = None, "proxy", download_failure_message("proxy")
                failover = bool(transport and transport.note_infrastructure_failure())
                if failover and transport:
                    transport.apply(active_session)
                    route = transport.current()
                if breaker:
                    breaker.note_transport_failure()
            except requests.RequestException as exc:
                error_type = type(exc).__name__
                http_status = exc.response.status_code if exc.response is not None else None
                if http_status == 429:
                    xml, kind, message = None, "rate_limit", download_failure_message("rate_limit")
                else:
                    xml, kind, message = None, "http", download_failure_message("http")
                    if breaker and (http_status is None or http_status < 500):
                        breaker.note_transport_failure()
            finally:
                active.finish_download_probe(probe, succeeded=probe_succeeded)
            if kind == "ok":
                if breaker:
                    breaker.note_success()
                if transport:
                    transport.note_success()
            elif kind == "rate_limit":
                active.note_remote_limit(lane)
                if transport:
                    transport.note_remote_limit()
            elif kind == "http" and breaker and http_status is not None and http_status >= 500:
                breaker.note_transport_failure()
            proxima = ""
            if kind == "rate_limit":
                proxima = (datetime.now(timezone.utc) + timedelta(seconds=active.cooldown_seconds)).isoformat()
            log_attempt(
                run_id=run_id,
                empresa_id=empresa_id,
                aamm=str(item.get("AAMM") or ""),
                nnf=int(item["nNF"]) if item.get("nNF") is not None else None,
                chave=str(item.get("chave_real") or ""),
                etapa="download",
                tentativa=attempt + 1,
                duracao_ms=int((time.perf_counter() - started) * 1000),
                http=http_status,
                categoria=kind,
                detalhe=error_type,
                retry=(
                    download_retries_immediately(kind, attempt)
                    or download_retries_same_key(kind, attempt)
                    or (kind == "proxy" and failover)
                ),
                proxima_tentativa=proxima,
                backoff=str(transient_backoff_seconds(attempt, 0)) if failure_policy(kind) == "backoff" else "",
                cooldown=active.download_state(lane) if kind == "rate_limit" else "",
                circuit_state=breaker.state if breaker else "",
                proxy_enabled=bool(transport and transport.enabled),
                outbound_id=route.outbound_id if route else "direct",
                outbound_health=route.health if route else "healthy",
                failover=failover,
            )
            if xml:
                return item, xml, "", "ok"
            if kind == "rate_limit":
                return item, None, message, kind
            if kind == "proxy" and failover:
                continue
            if download_retries_immediately(kind, attempt) or download_retries_same_key(kind, attempt):
                continue
            return item, None, message, kind
        return item, None, message, kind
    finally:
        if owns_session:
            active_session.close()


def _download(session: requests.Session, key: str,
              log_context: dict[str, Any] | None = None) -> tuple[str | None, str, str, int | None]:
    context = log_context or {"chave": key, "tentativa": 1}
    started = time.perf_counter()
    get_response = session.get(
        SVRS_DOWNLOAD_GET_URL,
        params={"OrigemSite": "2", "Ambiente": "1", "ChaveAcessoDfe": key},
        headers={"User-Agent": "Mozilla/5.0", "Accept": "text/html,application/xml;q=0.9,*/*;q=0.8"},
        timeout=(PORTAL_CONNECT_TIMEOUT, DOWNLOAD_READ_TIMEOUT),
    )
    _log_remote_response(get_response, "portal_get", started, context)
    blocked = _portal_http_failure(get_response)
    if blocked:
        return None, blocked[0], blocked[1], get_response.status_code
    hidden: dict[str, str] = {}
    for tag in re.findall(r"<input\b[^>]*>", get_response.text, re.I):
        if not re.search(r'\btype=["\']?hidden["\']?', tag, re.I):
            continue
        name = re.search(r'\bname=["\']([^"\']+)["\']', tag, re.I)
        value = re.search(r'\bvalue=["\']([^"\']*)["\']', tag, re.I)
        if name:
            hidden[name.group(1)] = value.group(1) if value else ""
    hidden.update({"sistema": "Nfce", "OrigemSite": "SiteSefaz", "Ambiente": "1", "ChaveAcessoDfe": key})
    started = time.perf_counter()
    post_response = session.post(
        SVRS_DOWNLOAD_POST_URL,
        data=hidden,
        headers={
            "User-Agent": "Mozilla/5.0",
            "Accept": "text/html,application/xml;q=0.9,*/*;q=0.8",
            "Content-Type": "application/x-www-form-urlencoded",
            "Origin": "https://dfe-portal.svrs.rs.gov.br",
            "Referer": get_response.url,
        },
        timeout=(PORTAL_CONNECT_TIMEOUT, DOWNLOAD_READ_TIMEOUT),
    )
    _log_remote_response(post_response, "portal_post", started, context)
    blocked = _portal_http_failure(post_response)
    if blocked:
        return None, blocked[0], blocked[1], post_response.status_code
    xml = extract_downloaded_xml(post_response.text)
    if xml:
        return xml, "ok", "", post_response.status_code
    kind = classify_portal_body(post_response.status_code, post_response.text)
    if kind == "rate_limit":
        return None, kind, rate_limit_message(post_response.text, post_response.status_code), post_response.status_code
    return None, kind, download_failure_message(kind, post_response.status_code), post_response.status_code


def _live_jobs_locked() -> list[Job]:
    """Job sem atualização há 8 min não ocupa vaga. O download real avisa a cada XML."""
    now = time.time()
    live: list[Job] = []
    for item in _jobs.values():
        if item.status not in {"queued", "running"}:
            continue
        if now - float(item.updated_at) > 8 * 60:
            item.status = "failed"
            item.error = "Sem sinal do worker; a vaga foi liberada."
            item.message = "Vaga liberada"
            item.updated_at = now
            continue
        live.append(item)
    return live


def _submit_job_locked(job: Job, seed_bytes: bytes, pfx_bytes: bytes, password: str, options: dict[str, Any]) -> None:
    _job_futures.difference_update([future for future in _job_futures if future.done()])
    job.directory.mkdir(mode=0o700, exist_ok=True)
    _job_futures.add(_executor.submit(run_job, job, seed_bytes, pfx_bytes, password, options))
    _jobs[job.id] = job


def run_job(job: Job, seed_bytes: bytes, pfx_bytes: bytes, password: str, options: dict[str, Any]) -> None:
    if job.status == "failed":
        return
    cert_path: Path | None = None
    key_path: Path | None = None
    session: requests.Session | None = None
    try:
        _update(job, status="running", message="Validando XML e certificado", progress=1)
        _logger.info(json.dumps({
            "event": "nfce_job_started", "run_id": job.external_run_id,
            "empresa_id": job.empresa_id, "organizacao_id": job.organizacao_id,
            "workers": NFCE_WORKERS,
        }))
        cfg = parse_seed_xml(seed_bytes)
        if aamm_order(cfg["aamm"]) > aamm_order(current_aamm()):
            raise ValueError("A competência do XML semente está no futuro.")
        cert_path, key_path, cert_cnpj = _certificate_files(pfx_bytes, password, job.directory)
        if certificate_mismatch_stops(cert_cnpj, cfg["cnpj"]):
            raise ValueError("A raiz do CNPJ do certificado é diferente da raiz do emitente do XML.")

        verify_path = svrs_ca_bundle()
        pending_items = list(options.get("pending_items") or [])
        pending_only = bool(options.get("pending_only"))
        transport = shared_outbound_transport()
        circuit = shared_transport_circuit()
        session = _new_svrs_session(cert_path, key_path, verify_path, transport)
        pilot_company_id = os.getenv("NFCE_PROXY_PILOT_EMPRESA_ID", "").strip()
        all_companies_batch = os.getenv("NFCE_PROXY_BATCH_ALL_COMPANIES") == "true"
        try:
            batch_size = max(1, min(100, int(os.getenv("NFCE_PROXY_BATCH_SIZE", "10"))))
        except ValueError:
            batch_size = 10
        pilot_routes: list[OutboundRoute] = []
        if all_companies_batch or (pilot_company_id and job.empresa_id == pilot_company_id):
            webshare_key = os.getenv("NFCE_PROXY_PILOT_WEBSHARE_API_KEY", "").strip()
            if webshare_key:
                pilot_routes = webshare_pilot_routes(
                    webshare_key, os.getenv("NFCE_PROXY_PILOT_WEBSHARE_PLAN_ID", "").strip(), batch_size,
                )
            if not pilot_routes:
                seen_proxy_urls: set[str] = set()
                for slot in range(1, batch_size + 1):
                    suffix = "" if slot == 1 else f"_{slot}"
                    url = os.getenv(f"NFCE_PROXY_PILOT_URL{suffix}", "").strip()
                    if not url or url in seen_proxy_urls:
                        continue
                    seen_proxy_urls.add(url)
                    username = os.getenv(f"NFCE_PROXY_PILOT_USERNAME{suffix}") or os.getenv("NFCE_PROXY_PILOT_USERNAME", "")
                    password = os.getenv(f"NFCE_PROXY_PILOT_PASSWORD{suffix}") or os.getenv("NFCE_PROXY_PILOT_PASSWORD", "")
                    pilot_routes.append(OutboundRoute(f"outbound-{slot}", url, username, password))

        pilot_available = bool(pilot_routes)
        wants_proxy_batch = all_companies_batch or bool(
            pilot_company_id and job.empresa_id == pilot_company_id
        )
        # Qualquer download (pendência, lacuna ou descoberta) usa IPs em paralelo
        # quando o lote contratado estiver disponível.
        use_proxy_batch = wants_proxy_batch and len(pilot_routes) >= 2
        # Lacunas (missing_notes) NÃO podem desligar o lote: a Edge quase sempre
        # manda até 20 lacunas no mesmo job; isso forçava download 1 a 1.
        discovery_pilot = bool(
            use_proxy_batch
            and (all_companies_batch or os.getenv("NFCE_PROXY_PILOT_DISCOVERY_BATCH") == "true")
            and not pending_only
        )
        _logger.info(json.dumps({
            "event": "nfce_proxy_batch_status",
            "run_id": job.external_run_id,
            "empresa_id": job.empresa_id,
            "routes": len(pilot_routes),
            "batch_size": batch_size,
            "use_proxy_batch": use_proxy_batch,
            "discovery_pilot": discovery_pilot,
            "pending_only": pending_only,
            "missing_notes": len(options.get("missing_notes") or []),
            "all_companies_batch": all_companies_batch,
            "webshare_key_set": bool(os.getenv("NFCE_PROXY_PILOT_WEBSHARE_API_KEY", "").strip()),
        }))
        if wants_proxy_batch and len(pilot_routes) < 2:
            _logger.warning(json.dumps({
                "event": "nfce_proxy_batch_unavailable",
                "run_id": job.external_run_id,
                "empresa_id": job.empresa_id,
                "routes": len(pilot_routes),
                "batch_size": batch_size,
                "all_companies_batch": all_companies_batch,
                "webshare_key_set": bool(os.getenv("NFCE_PROXY_PILOT_WEBSHARE_API_KEY", "").strip()),
            }))
            _update(
                job,
                message=(
                    f"Lote de proxies indisponível ({len(pilot_routes)} rota(s)); "
                    "seguindo 1 a 1 com intervalo da SVRS"
                ),
            )

        def proxy_lane(route: OutboundTransportManager) -> str:
            address = urlparse(route.current().proxy_url or "").hostname
            return f"proxy-ip:{address}"

        def download_for_job(*args, **kwargs):
            nonlocal pilot_available
            if pilot_available:
                pilot_available = False
                kwargs["session"] = None
                kwargs["transport"] = OutboundTransportManager([pilot_routes[0]], enabled=True)
                kwargs["lane"] = proxy_lane(kwargs["transport"])
            return _download_one(*args, **kwargs)

        saved_keys = {str(key) for key in (options.get("saved_keys") or []) if str(key)}
        records: list[dict[str, Any]] = []
        interval_seconds = clamp_download_interval(
            int(options.get("download_interval_seconds", SVRS_INTERVAL_MIN_SECONDS))
        )
        paused_for_svrs = False
        budget_reached = False
        # Cota do certificado reservada pela Edge para esta vez (raiz do CNPJ, janela de 24 h).
        job_budget = options.get("xml_budget")
        # Antes de soltar uma onda em paralelo, 1 nota sozinha confirma que a SVRS não está
        # bloqueando o certificado (18/11: 85 pedidos simultâneos num certificado já bloqueado).
        download_probe_pending = os.getenv("NFCE_DOWNLOAD_PROBE", "true").strip().lower() != "false"
        blocked_until_seen: datetime | None = None

        def note_blocked_until(message: str | None) -> None:
            nonlocal blocked_until_seen
            until = blocked_until_from_message(message)
            if until is not None and (blocked_until_seen is None or until > blocked_until_seen):
                blocked_until_seen = until

        def blocked_until_iso() -> str:
            return blocked_until_seen.isoformat() if blocked_until_seen else ""
        limiter = shared_rate_limiter(
            float(options.get("query_interval_ms", 100)) / 1000,
            interval_seconds,
        )
        xml_dir = job.directory / "xml"
        xml_dir.mkdir(exist_ok=True)

        # Reprocessa primeiro a fila persistente enviada pela Edge Function.
        # Pendências NÃO contam como "encontradas" da varredura e NÃO avançam o cursor.
        # Processa todas as pendências prontas. Só uma resposta de contenção da
        # SVRS pausa a execução; não existe mais corte artificial em 6 notas.
        pending_saved = 0
        pending_failed = 0
        pending_deferred = 0
        if pending_items:
            pending_queue = list(pending_items)
            pending_total = len(pending_queue)
            _update(
                job,
                message=f"Recuperando {pending_total} pendência(s) até esgotar a fila",
                progress=2,
            )
            _callback(
                job,
                "progress",
                consulted=0,
                found=0,
                downloaded=0,
                pending_total=pending_total,
                mode="pending_recovery",
                message=f"Recuperando pendências: 0/{pending_total}",
            )

            def pending_download_item(pending):
                return {
                    "AAMM": str(pending["aamm"]),
                    "nNF": int(pending["nnf"]),
                    "cStat": "PENDENTE",
                    "xMotivo": "Reprocessamento de pendência",
                    "chave_real": str(pending["chave"]),
                    "_download_interval_seconds": interval_seconds,
                }

            def apply_pending_result(
                pending_index, item, xml, last_download_error, failure_kind, pause_on_limit=True,
            ):
                nonlocal pending_saved, pending_failed, pending_deferred, paused_for_svrs
                if xml:
                    full_xml = '<?xml version="1.0" encoding="UTF-8"?>\n' + xml
                    _callback(
                        job,
                        "file",
                        key=item["chave_real"],
                        aamm=item["AAMM"],
                        number=item["nNF"],
                        emitted_at=_xml_emission_date(xml),
                        advance_cursor=False,
                        consulted=0,
                        found=0,
                        item_index=pending_index,
                        mode="pending_recovery",
                        xml_base64=base64.b64encode(
                            full_xml.encode("utf-8")
                        ).decode("ascii"),
                    )
                    (xml_dir / f'{item["chave_real"]}-procNFe.xml').write_text(
                        full_xml, encoding="utf-8"
                    )
                    pending_saved += 1
                    saved_keys.add(str(item["chave_real"]))
                elif failure_kind == DEFERRED_KIND:
                    # Não chegou à SVRS: a pendência segue como está, sem falha nem callback.
                    pending_deferred += 1
                else:
                    failure_reason = last_download_error or download_failure_message(failure_kind)
                    if failure_kind == "rate_limit":
                        note_blocked_until(failure_reason)
                    pending_failed += 1
                    _callback(
                        job,
                        "download_failed",
                        key=item["chave_real"],
                        aamm=item["AAMM"],
                        number=item["nNF"],
                        error=failure_reason,
                        error_kind=failure_kind,
                        consulted=0,
                        found=0,
                        item_index=pending_index,
                        mode="pending_recovery",
                    )
                    # No lote por IP, o limite de um IP não pausa os outros; a onda decide.
                    if pause_on_limit and failure_kind in {"rate_limit", "circuit_open"}:
                        paused_for_svrs = True

                completed_count = pending_saved + pending_failed + pending_deferred
                message = (
                    f"Recuperando pendências: {completed_count}/{pending_total} · "
                    f"{pending_saved} salvas · {pending_failed} falhas"
                    + (f" · {pending_deferred} adiadas" if pending_deferred else "")
                )
                _update(
                    job,
                    downloaded=pending_saved,
                    message=message,
                    progress=min(60, 2 + int(completed_count / max(1, pending_total) * 58)),
                )
                _callback(
                    job,
                    "progress",
                    consulted=0,
                    found=0,
                    downloaded=pending_saved,
                    pending_total=pending_total,
                    pending_failed=pending_failed,
                    mode="pending_recovery",
                    message=message,
                )

            # Mesmo padrão da descoberta: até N IPs em paralelo; o intervalo de 1 min
            # só aparece ao reutilizar o lote (por lane) ou após contenção da SVRS.
            pending_batch = len(pilot_routes) if use_proxy_batch else 0
            pending_proxy_unavailable = False
            if pending_batch:
                routes = [OutboundTransportManager([route], enabled=True) for route in pilot_routes]
                processed = 0
                route_shift = 0
                while processed < pending_total and not paused_for_svrs:
                    room = xml_budget_left(pending_saved, job_budget)
                    if room == 0:
                        budget_reached = True
                        break
                    probe_wave = download_probe_pending
                    size = 1 if probe_wave else min(pending_batch, room or pending_batch)
                    chunk = pending_queue[processed:processed + size]
                    wave_routes = routes[route_shift:] + routes[:route_shift]
                    proxy_failures = 0
                    limited_in_wave = 0
                    blocked_in_wave = 0
                    lote_msg = (
                        f"Recuperando lote {processed + 1}-{processed + len(chunk)}/"
                        f"{pending_total} · {len(chunk)} proxy(s) em paralelo"
                    )
                    _update(job, message=lote_msg, downloaded=pending_saved)
                    _callback(
                        job,
                        "progress",
                        consulted=0,
                        found=0,
                        downloaded=pending_saved,
                        pending_total=pending_total,
                        pending_failed=pending_failed,
                        mode="pending_recovery",
                        message=lote_msg,
                    )

                    # Sem aviso por thread: com até 100 notas esperando o intervalo, cada uma
                    # mandava progresso a cada 30 s e disputava a CPU (0,15) com os downloads.
                    # O on_heartbeat da onda já mantém a Edge informada.
                    stop_wave = threading.Event()
                    pilot_pool = ThreadPoolExecutor(max_workers=len(chunk))
                    try:
                        futures = {
                            pilot_pool.submit(
                                _download_one,
                                cert_path,
                                key_path,
                                verify_path,
                                pending_download_item(pending),
                                limiter,
                                run_id=job.external_run_id or "",
                                empresa_id=job.empresa_id,
                                transport=route,
                                circuit=circuit,
                                lane=proxy_lane(route),
                                stop_event=stop_wave,
                            ): offset
                            for offset, (pending, route) in enumerate(zip(chunk, wave_routes))
                        }

                        def on_done(future, futures=futures, stop_wave=stop_wave):
                            nonlocal proxy_failures, limited_in_wave, blocked_in_wave
                            offset = futures[future]
                            try:
                                item, xml, last_download_error, failure_kind = future.result()
                            except Exception as exc:
                                pending = pending_queue[processed + offset]
                                item = pending_download_item(pending)
                                xml, last_download_error, failure_kind = None, str(exc), "timeout"
                            if not xml and failure_kind == "proxy":
                                proxy_failures += 1
                            if not xml and failure_kind in {"rate_limit", "circuit_open"}:
                                limited_in_wave += 1
                            if not xml and failure_kind == "rate_limit":
                                # O bloqueio é do certificado (como em 12/11): as chaves que
                                # ainda não saíram não vão, e o lote não abre outra onda.
                                blocked_in_wave += 1
                                stop_wave.set()
                            apply_pending_result(
                                processed + offset + 1,
                                item,
                                xml,
                                last_download_error,
                                failure_kind,
                                pause_on_limit=False,
                            )

                        def on_timeout(future, futures=futures):
                            offset = futures[future]
                            pending = pending_queue[processed + offset]
                            apply_pending_result(
                                processed + offset + 1,
                                pending_download_item(pending),
                                None,
                                download_failure_message("timeout"),
                                "timeout",
                                pause_on_limit=False,
                            )

                        def on_heartbeat(done_n, total):
                            message = f"Baixando {done_n}/{total} neste lote · um IP por nota · {pending_saved} salvas"
                            _update(job, message=message, downloaded=pending_saved)
                            _callback(
                                job,
                                "progress",
                                consulted=0,
                                found=0,
                                downloaded=pending_saved,
                                pending_total=pending_total,
                                pending_failed=pending_failed,
                                mode="pending_recovery",
                                message=message,
                            )

                        collect_parallel_downloads(
                            futures,
                            on_done=on_done,
                            on_timeout=on_timeout,
                            on_heartbeat=on_heartbeat,
                            stop_event=stop_wave,
                        )
                    finally:
                        stop_wave.set()
                        pilot_pool.shutdown(wait=True, cancel_futures=True)
                    processed += len(chunk)
                    # Depois da sonda, a onda começa no IP seguinte (o da sonda ainda espera o intervalo).
                    route_shift = 1 if probe_wave else 0
                    if probe_wave and not blocked_in_wave:
                        download_probe_pending = False
                    if proxy_failures == len(chunk) and not probe_wave:
                        pending_proxy_unavailable = True
                        break
                    # Primeiro "bloqueado" real da SVRS encerra a vez da empresa.
                    if blocked_in_wave or limited_in_wave == len(chunk):
                        paused_for_svrs = True
            else:
                for pending_index, pending in enumerate(pending_queue, 1):
                    if xml_budget_left(pending_saved, job_budget) == 0:
                        budget_reached = True
                        break
                    item = pending_download_item(pending)

                    def notify_attempt(attempt: int, index=pending_index) -> None:
                        espera = PORTAL_EMPTY_RETRY_SECONDS if attempt else interval_seconds
                        _callback(
                            job,
                            "progress",
                            consulted=0,
                            found=0,
                            downloaded=pending_saved,
                            pending_total=pending_total,
                            pending_failed=pending_failed,
                            mode="pending_recovery",
                            message=(
                                f"Aguardando {format_wait(espera)} · pendência "
                                f"{index}/{pending_total} · tentativa {attempt + 1}"
                            ),
                        )

                    def notify_pending_wait(index=pending_index, note=item["nNF"]) -> None:
                        message = f"Aguardando intervalo de download da SVRS · nota {note}"
                        _update(job, message=message, downloaded=pending_saved)
                        _callback(
                            job,
                            "progress",
                            message=message,
                            consulted=0,
                            found=0,
                            downloaded=pending_saved,
                            pending_total=pending_total,
                            pending_failed=pending_failed,
                            mode="pending_recovery",
                        )

                    item, xml, last_download_error, failure_kind = download_for_job(
                        cert_path,
                        key_path,
                        verify_path,
                        item,
                        limiter,
                        run_id=job.external_run_id or "",
                        empresa_id=job.empresa_id,
                        notify=notify_attempt,
                        notify_wait=notify_pending_wait,
                        session=session,
                        transport=transport,
                        circuit=circuit,
                    )
                    apply_pending_result(
                        pending_index, item, xml, last_download_error, failure_kind,
                    )
                    if paused_for_svrs:
                        break
                    if pending_index < pending_total and interval_seconds:
                        wait_message = (
                            f"Aguardando {format_wait(interval_seconds)} · pendência "
                            f"{pending_index}/{pending_total}"
                        )
                        _update(job, message=wait_message)
                        _callback(
                            job,
                            "progress",
                            consulted=0,
                            found=0,
                            downloaded=pending_saved,
                            pending_total=pending_total,
                            pending_failed=pending_failed,
                            mode="pending_recovery",
                            message=wait_message,
                        )

            _callback(
                job,
                "progress",
                consulted=0,
                found=0,
                downloaded=pending_saved,
                pending_total=pending_total,
                pending_failed=pending_failed,
                mode="pending_recovery",
                message=(
                    (
                        f"Pausa temporária na SVRS · {pending_saved} salvas · "
                        "o restante segue no próximo lote"
                    )
                    if paused_for_svrs
                    else (
                        f"Pendências processadas: {pending_saved} salvas · "
                        f"{pending_failed} sem XML"
                    )
                ),
            )

            if (
                (pending_only and not options.get("missing_notes"))
                or paused_for_svrs or budget_reached or pending_proxy_unavailable
            ):
                if pending_proxy_unavailable:
                    message = (
                        f"Recuperação interrompida: todas as saídas de rede do lote falharam. "
                        f"{pending_saved} XML salvos · {pending_failed} falhas. "
                        "As notas restantes continuam pendentes."
                    )
                    _update(job, status="failed", message=message, error=message, progress=100)
                    _callback(job, "failed", error=message)
                    return
                _update(
                    job,
                    status="completed",
                    message=(
                        "Pausa temporária na SVRS"
                        if paused_for_svrs
                        else "Pausa preventiva da SVRS"
                        if budget_reached
                        else "Todas as pendências prontas foram processadas"
                    ),
                    progress=100,
                    downloaded=pending_saved,
                )
                _callback(
                    job,
                    "completed",
                    consulted=0,
                    found=0,
                    downloaded=pending_saved,
                    pending_saved=pending_saved,
                    pending_failed=pending_failed,
                    pause_for_svrs=paused_for_svrs,
                    svrs_download_blocked=paused_for_svrs,
                    svrs_blocked_until=blocked_until_iso(),
                    budget_reached=budget_reached and not paused_for_svrs,
                    include_cursor=False,
                    message=(
                        (
                            f"Pausa temporária na SVRS · {pending_saved} salvas. "
                            "As demais NFC-e continuam na fila e seguem em 1 min."
                        )
                        if paused_for_svrs
                        else budget_reached_message(pending_saved)
                        if budget_reached
                        else (
                            f"Pendências processadas: {pending_saved} salvas · "
                            f"{pending_failed} sem XML"
                        )
                    ),
                )
                return

        if pending_only and not options.get("missing_notes"):
            _update(job, status="completed", message="Pendências aguardando a próxima tentativa", progress=100, downloaded=pending_saved)
            _callback(
                job,
                "completed",
                consulted=0,
                found=0,
                downloaded=pending_saved,
                pending_saved=pending_saved,
                pending_failed=pending_failed,
                pause_for_svrs=paused_for_svrs,
                include_cursor=False,
                message="Nenhuma pendência pronta neste momento. A fila segue quando a próxima tentativa chegar.",
            )
            return

        found: list[dict[str, Any]] = []
        current_month = str(options.get("start_aamm") or cfg["aamm"])
        start_number = int(options.get("start_number") if options.get("start_number") is not None else cfg["number"])
        number = start_number + 1
        consecutive_217, gap_start, last_probe = 0, None, number - 1
        probed_this_gap = False
        max_numbers = (
            min(options["max_numbers"], len(pilot_routes) or batch_size)
            if discovery_pilot and not all_companies_batch
            else options["max_numbers"]
        )
        last_progress_at = 0.0
        # Cursor já gravado. Só anda depois de ausência (217) ou de ack HTTP 200 da chave.
        safe_aamm = current_month
        safe_nnf = start_number

        def acknowledge(aamm: str, n_nf: int, status: str, real_key: str, consulted_cfg: dict[str, Any] | None = None) -> bool:
            """Grava a chave na fila antes de o chamador mover o cursor. hold/falha = False."""
            artificial = access_key(consulted_cfg or cfg, n_nf, aamm)
            action, found_key = discovery_action(status, artificial, real_key)
            if action == "absent":
                _callback(job, "absent", aamm=aamm, number=n_nf)
                return True
            if action != "found":
                return False
            _callback(
                job, "discovered",
                key=found_key, aamm=aamm, number=n_nf,
                consulted=len(records), found=len(found) + 1,
            )
            found.append({
                "AAMM": aamm, "nNF": n_nf, "cStat": status,
                "xMotivo": "", "chave_real": found_key, "download_status": "NA_FILA",
            })
            return True

        halt_reason: str | None = None

        def download_found(
            aamm: str, n_nf: int, found_key: str, *, result=None, pause_on_limit: bool = True,
        ) -> None:
            """Baixa toda chave encontrada; só pausa se a SVRS pedir contenção."""
            nonlocal halt_reason, pending_saved, pending_failed, paused_for_svrs

            def do_download() -> str:
                nonlocal pending_saved, pending_failed, paused_for_svrs
                item = {
                    "AAMM": aamm,
                    "nNF": n_nf,
                    "chave_real": found_key,
                    "_download_interval_seconds": interval_seconds,
                }
                def notify_download_wait() -> None:
                    message = f"Aguardando intervalo de download da SVRS · nota {n_nf}"
                    _update(job, message=message, consulted=len(records), found=len(found),
                            downloaded=pending_saved, current_number=number,
                            current_competence=current_month)
                    _callback(job, "progress", message=message, consulted=len(records),
                              found=len(found), downloaded=pending_saved,
                              current_number=number, current_competence=current_month,
                              mode="discovery")

                _item, xml, error, kind = result if result is not None else download_for_job(
                    cert_path,
                    key_path,
                    verify_path,
                    item,
                    limiter,
                    notify_wait=notify_download_wait,
                    run_id=job.external_run_id or "",
                    empresa_id=job.empresa_id,
                    session=session,
                    transport=transport,
                    circuit=circuit,
                )
                if xml:
                    full_xml = '<?xml version="1.0" encoding="UTF-8"?>\n' + xml
                    _callback(
                        job,
                        "file",
                        key=found_key,
                        aamm=aamm,
                        number=n_nf,
                        emitted_at=_xml_emission_date(xml),
                        advance_cursor=False,
                        consulted=len(records),
                        found=len(found),
                        mode="discovery",
                        xml_base64=base64.b64encode(full_xml.encode("utf-8")).decode("ascii"),
                    )
                    (xml_dir / f"{found_key}-procNFe.xml").write_text(full_xml, encoding="utf-8")
                    pending_saved += 1
                    saved_keys.add(found_key)
                    return "ok"
                if kind == DEFERRED_KIND:
                    # A chave já está na fila (evento discovered) e não chegou à SVRS.
                    return DEFERRED_KIND
                if kind == "rate_limit":
                    note_blocked_until(error)
                pending_failed += 1
                _callback(
                    job,
                    "download_failed",
                    key=found_key,
                    aamm=aamm,
                    number=n_nf,
                    error=error or download_failure_message(kind),
                    error_kind=kind,
                    consulted=len(records),
                    found=len(found),
                    mode="discovery",
                )
                if pause_on_limit and kind in {"rate_limit", "circuit_open"}:
                    paused_for_svrs = True
                    return "pause"
                return "failed"

            outcome = handle_discovered_key(
                xml_already_saved=found_key in saved_keys,
                download=do_download,
            )
            if outcome == "pause":
                halt_reason = "hold"
                paused_for_svrs = True

        discovery_queue: dict[str, dict[str, Any]] = {}

        def flush_discovered() -> None:
            nonlocal halt_reason, paused_for_svrs, budget_reached, download_probe_pending
            candidates = list(discovery_queue.values())
            discovery_queue.clear()
            if not candidates:
                return
            saved_before = pending_saved
            saw_transport_failure = False
            saw_other_failure = False
            limited_in_wave = 0
            blocked_in_wave = 0

            def note_batch_result(result: tuple) -> None:
                nonlocal saw_transport_failure, saw_other_failure, limited_in_wave, blocked_in_wave
                xml = result[1] if len(result) > 1 else None
                kind = result[3] if len(result) > 3 else "timeout"
                if xml or kind == DEFERRED_KIND:
                    return
                if kind in {"rate_limit", "circuit_open"}:
                    limited_in_wave += 1
                if kind == "rate_limit":
                    blocked_in_wave += 1
                if kind in {"proxy", "timeout"}:
                    saw_transport_failure = True
                else:
                    saw_other_failure = True

            routes = [OutboundTransportManager([route], enabled=True) for route in pilot_routes]
            offset = 0
            route_shift = 0
            while offset < len(candidates):
                room = xml_budget_left(pending_saved, job_budget)
                if room == 0:
                    # Chaves restantes já estão na fila (evento discovered).
                    budget_reached = True
                    halt_reason = halt_reason or "budget"
                    break
                probe_wave = download_probe_pending
                size = 1 if probe_wave else min(len(routes), room or len(routes))
                batch = candidates[offset:offset + size]
                wave_routes = routes[route_shift:] + routes[:route_shift]
                limited_in_wave = 0
                blocked_in_wave = 0
                stop_wave = threading.Event()
                pilot_pool = ThreadPoolExecutor(max_workers=len(batch))
                try:
                    futures = {
                        pilot_pool.submit(
                            _download_one, cert_path, key_path, verify_path,
                            {**item, "_download_interval_seconds": interval_seconds}, limiter,
                            run_id=job.external_run_id or "", empresa_id=job.empresa_id,
                            transport=route, circuit=circuit,
                            lane=proxy_lane(route),
                            stop_event=stop_wave,
                        ): item
                        for item, route in zip(batch, wave_routes)
                    }

                    def on_done(future, futures=futures, stop_wave=stop_wave):
                        item = futures[future]
                        try:
                            result = future.result()
                        except Exception as exc:
                            result = (item, None, str(exc), "timeout")
                        note_batch_result(result)
                        if not result[1] and len(result) > 3 and result[3] == "rate_limit":
                            # Bloqueio do certificado: as chaves que ainda não saíram ficam na fila.
                            stop_wave.set()
                        download_found(
                            item["AAMM"], item["nNF"], item["chave_real"],
                            result=result, pause_on_limit=False,
                        )

                    def on_timeout(future, futures=futures):
                        item = futures[future]
                        result = (item, None, download_failure_message("timeout"), "timeout")
                        note_batch_result(result)
                        download_found(
                            item["AAMM"], item["nNF"], item["chave_real"],
                            result=result, pause_on_limit=False,
                        )

                    def on_heartbeat(done_n, total):
                        message = f"Baixando {done_n}/{total} neste lote · um IP por nota"
                        _update(job, message=message, consulted=len(records), found=len(found), downloaded=pending_saved)
                        _callback(
                            job, "progress", message=message, consulted=len(records), found=len(found),
                            downloaded=pending_saved, mode="discovery",
                        )

                    collect_parallel_downloads(
                        futures, on_done=on_done, on_timeout=on_timeout, on_heartbeat=on_heartbeat,
                        stop_event=stop_wave,
                    )
                finally:
                    stop_wave.set()
                    pilot_pool.shutdown(wait=True, cancel_futures=True)
                offset += len(batch)
                route_shift = 1 if probe_wave else 0
                if probe_wave and not blocked_in_wave:
                    download_probe_pending = False
                # Primeiro "bloqueado" real da SVRS encerra a vez da empresa.
                if (blocked_in_wave or limited_in_wave == len(batch)) and not halt_reason:
                    paused_for_svrs = True
                    halt_reason = "hold"
                if (
                    not probe_wave
                    and pending_saved == saved_before
                    and saw_transport_failure
                    and not saw_other_failure
                    and not paused_for_svrs
                    and not halt_reason
                ):
                    halt_reason = "download_transport"
                if paused_for_svrs or halt_reason:
                    break

        def download_or_queue(aamm: str, n_nf: int, key: str) -> None:
            nonlocal halt_reason, budget_reached
            if xml_budget_left(pending_saved, job_budget) == 0:
                # A chave já foi gravada na fila; a empresa cede a vez.
                budget_reached = True
                halt_reason = halt_reason or "budget"
                return
            # Com lote contratado, nunca baixar 1 a 1: enfileira e dispara por IP.
            if not use_proxy_batch:
                download_found(aamm, n_nf, key)
                return
            if key in saved_keys:
                return
            discovery_queue[key] = {
                "AAMM": aamm, "nNF": n_nf, "chave_real": key,
            }
            if all_companies_batch and len(discovery_queue) >= batch_size:
                flush_discovered()

        def report_progress(message: str, force: bool = False) -> None:
            nonlocal last_progress_at
            now = time.time()
            if not force and now - last_progress_at < 8:
                return
            last_progress_at = now
            _update(
                job,
                message=message,
                consulted=len(records),
                found=len(found),
                current_number=number,
                current_competence=current_month,
                progress=min(65, 2 + int(len(records) / max(1, max_numbers) * 63)),
            )
            _callback(
                job, "progress",
                consulted=len(records), found=len(found), downloaded=job.downloaded,
                message=message, current_number=number, current_competence=current_month,
                mode="discovery",
            )

        # Lacunas têm identidade numérica. Consulte SOAP antes de enfileirar a chave
        # real; a recuperação nunca altera safe_aamm/safe_nnf nem number.
        missing_attempted = missing_recovered = missing_not_located = 0
        known_pending_saved, known_pending_failed = pending_saved, pending_failed
        saved_before_missing = pending_saved
        for missing in (options.get("missing_notes") or [])[:20]:
            missing_attempted += 1
            missing_aamm, missing_nnf = str(missing["aamm"]), int(missing["nnf"])
            probe_aamm = missing_aamm
            final_aamm = str(missing.get("aamm_final") or missing_aamm)
            month_count = (int(final_aamm[:2]) - int(missing_aamm[:2])) * 12 + int(final_aamm[2:]) - int(missing_aamm[2:]) + 1
            windows = (month_count + 11) // 12
            offset = (int(missing.get("tentativas") or 0) % windows) * 12
            for _ in range(offset):
                probe_aamm = next_aamm(probe_aamm)
            for _ in range(min(12, month_count - offset)):
                consulted_cfg = cfg
                limiter.wait("soap")
                status, reason, real_key = _consult_logged(
                    session, consulted_cfg, missing_nnf, probe_aamm,
                    job.external_run_id or "", job.empresa_id, circuit, transport,
                )
                # NFC-e can use normal emission (1) or offline contingency (9).
                # Try the alternate only after an explicit 217, respecting the
                # same SOAP limiter. Never retry an inconclusive transport error.
                if status == "217" and cfg["model"] == "65" and cfg["emission_type"] in {"1", "9"}:
                    consulted_cfg = {**cfg, "emission_type": "9" if cfg["emission_type"] == "1" else "1"}
                    limiter.wait("soap")
                    status, reason, real_key = _consult_logged(
                        session, consulted_cfg, missing_nnf, probe_aamm,
                        job.external_run_id or "", job.empresa_id, circuit, transport,
                    )
                action, recovered_key = discovery_action(
                    status, access_key(consulted_cfg, missing_nnf, probe_aamm), real_key,
                )
                if action != "absent" or aamm_order(probe_aamm) >= aamm_order(final_aamm):
                    break
                probe_aamm = next_aamm(probe_aamm)
            if action == "found":
                acknowledge(probe_aamm, missing_nnf, status, real_key, consulted_cfg)
                # Lacunas também entram no lote paralelo — não baixar serial aqui.
                download_or_queue(probe_aamm, missing_nnf, recovered_key)
            else:
                if action == "absent":
                    missing_not_located += 1
                _callback(job, "missing_attempt", aamm=missing_aamm, number=missing_nnf,
                          error=reason or ("Nota ainda não localizada (217)" if action == "absent" else "Consulta temporariamente indisponível"))
                if action == "hold":
                    halt_reason = "hold"
            missing_recovered = max(0, pending_saved - saved_before_missing)
            _update(job, missing_attempted=missing_attempted,
                    missing_recovered=missing_recovered, missing_not_located=missing_not_located)
            if halt_reason:
                break

        # Descarrega lacunas enfileiradas antes da varredura (ou no fim se pending_only).
        if use_proxy_batch and discovery_queue and not paused_for_svrs and not budget_reached:
            flush_discovered()
            missing_recovered = max(0, pending_saved - saved_before_missing)
            _update(job, missing_attempted=missing_attempted,
                    missing_recovered=missing_recovered, missing_not_located=missing_not_located)

        defer_discovery = options.get("defer_discovery", False)
        report_progress(
            "Notas faltantes primeiro · recuperação continua no próximo lote"
            if defer_discovery else f"Consultando {current_month} a partir da nNF {number}",
            force=True,
        )
        scan_reason = halt_reason or "cap"
        while not pending_only and not defer_discovery and not halt_reason and len(records) < max_numbers:
            _update(
                job,
                message=f"Consultando {current_month} nNF {number}",
                current_number=number,
                current_competence=current_month,
                progress=min(65, 2 + int(len(records) / max_numbers * 63)),
            )
            limiter.wait("soap")
            status, reason, real_key = _consult_logged(
                session, cfg, number, current_month,
                job.external_run_id or "", job.empresa_id,
                circuit, transport,
            )
            report_progress(f"Consultando {current_month} nNF {number}")
            record = {"AAMM": current_month, "nNF": number, "cStat": status, "xMotivo": reason, "chave_real": real_key}
            records.append(record)
            artificial = access_key(cfg, number, current_month)
            try:
                acked = acknowledge(current_month, number, status, real_key)
            except Exception:
                acked = False
            safe_aamm, safe_nnf, action, _found_key = apply_discovery_step(
                safe_aamm, safe_nnf, current_month, number, status,
                artificial, real_key, acked,
            )
            if action == "found" and _found_key:
                record["chave_real"] = _found_key
                download_or_queue(current_month, number, _found_key)
            if halt_reason:
                scan_reason = halt_reason
                break
            if action == "hold" or not acked:
                scan_reason = "hold" if action == "hold" else "ack"
                break
            if action != "absent":
                consecutive_217, gap_start, last_probe = 0, None, number
                probed_this_gap = False
                number += 1
                continue
            gap_start = number if gap_start is None else gap_start
            consecutive_217 += 1
            if consecutive_217 >= options["month_trigger"] and not probed_this_gap:
                probed_this_gap = True
                following = next_aamm(current_month)
                if aamm_order(following) <= aamm_order(current_aamm()):
                    probe_start = max(gap_start, last_probe + 1)
                    probe_end = probe_start + options["month_window"] - 1
                    switched = False
                    for probe in range(probe_start, probe_end + 1):
                        if len(records) >= max_numbers:
                            break
                        limiter.wait("soap")
                        status2, reason2, real2 = _consult_logged(
                            session, cfg, probe, following,
                            job.external_run_id or "", job.empresa_id,
                            circuit, transport,
                        )
                        probe_record = {"AAMM": following, "nNF": probe, "cStat": status2, "xMotivo": reason2, "chave_real": real2}
                        records.append(probe_record)
                        probe_key_artificial = access_key(cfg, probe, following)
                        action2, _ignored = discovery_action(status2, probe_key_artificial, real2)
                        if action2 == "absent":
                            try:
                                acknowledge(following, probe, status2, real2)
                            except Exception:
                                halt_reason = "ack"
                                break
                            continue
                        if action2 == "hold":
                            halt_reason = "hold"
                            break
                        try:
                            probe_acked = acknowledge(following, probe, status2, real2)
                        except Exception:
                            probe_acked = False
                        safe_aamm, safe_nnf, action2, _probe_key = apply_discovery_step(
                            safe_aamm, safe_nnf, following, probe, status2,
                            probe_key_artificial, real2, probe_acked,
                        )
                        if not probe_acked:
                            halt_reason = "ack"
                            break
                        if action2 == "found" and _probe_key:
                            download_or_queue(following, probe, _probe_key)
                        if halt_reason:
                            break
                        if action2 == "found":
                            current_month, number = following, probe + 1
                            consecutive_217, gap_start, last_probe, switched = 0, None, probe, True
                            probed_this_gap = False
                            break
                    last_probe = probe_end
                    if halt_reason:
                        scan_reason = halt_reason
                        break
                    if switched:
                        continue
            if consecutive_217 >= options["stop_gap"]:
                scan_reason = "gap"
                break
            number += 1

        # Sempre esgota a fila paralela remanescente (descoberta ou lacunas).
        if use_proxy_batch and discovery_queue and not paused_for_svrs and not budget_reached:
            flush_discovered()

        _update(
            job, consulted=len(records), found=len(found),
            message=(
                f"{pending_saved} XML salvos nesta execução · {len(found)} chave(s) encontradas"
                if pending_saved
                else f"{len(found)} chave(s) encontradas. As que ficaram sem vaga seguem na fila."
            ),
            progress=68,
        )
        _callback(
            job, "progress",
            consulted=len(records), found=len(found), downloaded=pending_saved,
            message=(
                f"{pending_saved} XML salvos nesta execução · {len(found)} chave(s) encontradas"
                if pending_saved
                else f"{len(found)} chave(s) encontradas. As que ficaram sem vaga seguem na fila."
            ),
            mode="discovery",
        )
        downloaded = pending_saved
        summary = io.StringIO()
        writer = csv.DictWriter(summary, fieldnames=["AAMM", "nNF", "cStat", "xMotivo", "chave_real", "download_status"], delimiter=";")
        writer.writeheader()
        for item in records:
            item.setdefault("download_status", "")
            writer.writerow(item)
        zip_path = job.directory / f'nfce_{cfg["cnpj"]}_{int(time.time())}.zip'
        with zipfile.ZipFile(zip_path, "w", zipfile.ZIP_DEFLATED) as archive:
            archive.writestr("resumo.csv", summary.getvalue().encode("utf-8-sig"))
            for xml_path in xml_dir.glob("*.xml"):
                archive.write(xml_path, arcname=f"XML/{xml_path.name}")
        # Até aqui, a pausa só vem de onda de download barrada pela SVRS. Hold/ack da
        # consulta (timeout, cStat inesperado) pausa, mas não é bloqueio do certificado.
        svrs_download_blocked = paused_for_svrs
        if scan_reason in {"hold", "ack"}:
            paused_for_svrs = True
        completion_message = "Processamento concluído"
        budget_reached = budget_reached and not paused_for_svrs
        if budget_reached:
            completion_message = budget_reached_message(downloaded)
        elif paused_for_svrs:
            completion_message = (
                f"Pausa temporária na SVRS · {downloaded} XML salvos. "
                "O restante continua na fila e segue em 1 min."
            )
        elif downloaded == 0 and len(found) > 0:
            completion_message = (
                f"{len(found)} chave(s) encontradas · 0 XML salvos. "
                "O download não gravou o XML. As notas continuam na fila."
            )
        elif known_pending_saved or known_pending_failed:
            completion_message = (
                f"Concluído · pendências de XML {known_pending_saved} salvas/"
                f"{known_pending_failed} falhas · varredura {len(found)} chave(s) encontradas"
            )
        if missing_attempted:
            missing_summary = (
                f"{missing_attempted} numerações verificadas · {missing_recovered} XML recuperados · "
                f"{missing_not_located} não localizadas nesta tentativa"
            )
            awaiting_xml = missing_attempted - missing_recovered - missing_not_located
            if awaiting_xml:
                missing_summary += f" · {awaiting_xml} ainda aguardando XML ou consulta"
            completion_message += " · " + missing_summary
        if defer_discovery and not paused_for_svrs:
            completion_message += " · Notas faltantes primeiro; novas serão buscadas após os próximos lotes de recuperação"
        _update(
            job,
            status="completed",
            message=completion_message,
            progress=100,
            consulted=len(records),
            found=len(found),
            downloaded=downloaded,
            zip_path=zip_path,
        )
        _callback(
            job, "completed", consulted=len(records), found=len(found), downloaded=downloaded,
            cursor_aamm=safe_aamm, cursor_nnf=safe_nnf, include_cursor=not pending_only,
            scan_complete=discovery_scan_complete(scan_reason, len(found)),
            pending_saved=pending_saved, pending_failed=pending_failed,
            missing_attempted=missing_attempted, missing_recovered=missing_recovered,
            missing_not_located=missing_not_located,
            missing_backlog=defer_discovery,
            pause_for_svrs=paused_for_svrs,
            svrs_download_blocked=svrs_download_blocked,
            svrs_blocked_until=blocked_until_iso(),
            budget_reached=budget_reached,
            message=completion_message,
        )
    except Exception as exc:
        _update(job, status="failed", message="Falha no processamento", error=str(exc), progress=100)
        try:
            _callback(job, "failed", error=str(exc))
        except Exception:
            pass
    finally:
        password = ""  # reduz o tempo de vida da referência ao segredo
        for path in (cert_path, key_path):
            if path:
                path.unlink(missing_ok=True)
        if session is not None:
            session.close()


def _cleanup_expired() -> None:
    cutoff = time.time() - JOB_TTL_SECONDS
    expired: list[Job] = []
    with _jobs_lock:
        for job_id, job in list(_jobs.items()):
            if job.updated_at < cutoff and job.status in {"completed", "failed"}:
                expired.append(_jobs.pop(job_id))
    for job in expired:
        shutil.rmtree(job.directory, ignore_errors=True)


def _bearer_token(authorization: str | None) -> str:
    if not authorization or not authorization.lower().startswith("bearer "):
        raise HTTPException(status_code=401, detail="Autenticação necessária.")
    return authorization.split(" ", 1)[1].strip()


def _authenticate(authorization: str | None) -> str:
    token = _bearer_token(authorization)
    digest = hashlib.sha256(token.encode()).hexdigest()
    cached = _auth_cache.get(digest)
    if cached and cached[0] > time.time():
        return cached[1]
    supabase_url = os.getenv("SUPABASE_URL", "https://vqhtbyiecsxxprikpnus.supabase.co").rstrip("/")
    # A chave anon é pública por definição e já está presente no cliente web.
    anon_key = os.getenv(
        "SUPABASE_ANON_KEY",
        "eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9.eyJpc3MiOiJzdXBhYmFzZSIsInJlZiI6InZxaHRieWllY3N4eHByaWtwbnVzIiwicm9sZSI6ImFub24iLCJpYXQiOjE3NjYwNjU3OTUsImV4cCI6MjA4MTY0MTc5NX0.aOvciVxs4NjCpHEYZXQziJy-0PQpcy4h-E2CbMZWKJ8",
    )
    if not supabase_url or not anon_key:
        if os.getenv("NFCE_ALLOW_UNAUTHENTICATED", "").lower() == "true":
            return digest
        raise HTTPException(status_code=503, detail="Autenticação do worker não configurada.")
    try:
        response = requests.get(
            f"{supabase_url}/auth/v1/user",
            headers={"Authorization": f"Bearer {token}", "apikey": anon_key},
            timeout=10,
        )
    except requests.RequestException as exc:
        raise HTTPException(status_code=503, detail="Não foi possível validar a sessão.") from exc
    if response.status_code != 200:
        raise HTTPException(status_code=401, detail="Sessão inválida ou expirada.")
    user_id = str(response.json().get("id") or "")
    if not user_id:
        raise HTTPException(status_code=401, detail="Sessão inválida.")
    try:
        permission_response = requests.post(
            f"{supabase_url}/rest/v1/rpc/user_has_module_access",
            headers={
                "Authorization": f"Bearer {token}",
                "apikey": anon_key,
                "Content-Type": "application/json",
            },
            json={"_module_name": "downloads_xml"},
            timeout=10,
        )
    except requests.RequestException as exc:
        raise HTTPException(status_code=503, detail="Não foi possível validar a permissão.") from exc
    if permission_response.status_code != 200:
        raise HTTPException(status_code=503, detail="Falha ao validar a permissão do módulo.")
    if permission_response.json() is not True:
        raise HTTPException(status_code=403, detail="Sem permissão para Downloads XML.")
    _auth_cache[digest] = (time.time() + 300, user_id)
    return user_id


def _validate_internal_run(run_id: str, token: str) -> None:
    supabase_url = os.getenv("SUPABASE_URL", "https://vqhtbyiecsxxprikpnus.supabase.co").rstrip("/")
    anon_key = os.getenv(
        "SUPABASE_ANON_KEY",
        "eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9.eyJpc3MiOiJzdXBhYmFzZSIsInJlZiI6InZxaHRieWllY3N4eHByaWtwbnVzIiwicm9sZSI6ImFub24iLCJpYXQiOjE3NjYwNjU3OTUsImV4cCI6MjA4MTY0MTc5NX0.aOvciVxs4NjCpHEYZXQziJy-0PQpcy4h-E2CbMZWKJ8",
    )
    try:
        response = requests.post(
            f"{supabase_url}/rest/v1/rpc/claim_nfce_download_run",
            headers={"apikey": anon_key, "Authorization": f"Bearer {anon_key}", "Content-Type": "application/json"},
            json={"p_run_id": run_id, "p_token": token}, timeout=10,
        )
    except requests.RequestException as exc:
        raise HTTPException(status_code=503, detail="Não foi possível validar o job persistente.") from exc
    if response.status_code != 200 or response.json() is not True:
        raise HTTPException(status_code=401, detail="Job persistente inválido ou já utilizado.")


def _owned_job(job_id: str, owner_id: str) -> Job:
    with _jobs_lock:
        job = _jobs.get(job_id)
    if not job or job.owner_id != owner_id:
        raise HTTPException(status_code=404, detail="Processamento não encontrado.")
    return job


def normalize_missing_notes(payload: str) -> list[dict[str, Any]]:
    """Valida lacunas separadamente da fila de chaves reais e limita o lote."""
    try:
        items = json.loads(payload or "[]")
    except (json.JSONDecodeError, TypeError) as exc:
        raise ValueError("lacunas_json inválido.") from exc
    if not isinstance(items, list) or len(items) > 20:
        raise ValueError("lacunas_json deve ser uma lista com até 20 itens.")
    result = []
    seen = set()
    for item in items:
        if not isinstance(item, dict):
            raise ValueError("Lacuna inválida.")
        aamm, nnf = str(item.get("aamm") or ""), item.get("nnf")
        if not re.fullmatch(r"[0-9]{2}(0[1-9]|1[0-2])", aamm) or isinstance(nnf, bool) or not isinstance(nnf, int) or not 1 <= nnf <= 999999999:
            raise ValueError("Metadados de lacuna inválidos.")
        final_aamm = str(item.get("aamm_final") or aamm)
        if not re.fullmatch(r"[0-9]{2}(0[1-9]|1[0-2])", final_aamm):
            raise ValueError("Competência final da lacuna inválida.")
        month_span = (int(final_aamm[:2]) - int(aamm[:2])) * 12 + int(final_aamm[2:]) - int(aamm[2:])
        if month_span < 0:
            raise ValueError("Intervalo de competências da lacuna inválido.")
        attempts = item.get("tentativas", 0)
        if isinstance(attempts, bool) or not isinstance(attempts, int) or attempts < 0:
            raise ValueError("Tentativas da lacuna inválidas.")
        if (aamm, nnf) not in seen:
            result.append({"id": str(item.get("id") or ""), "aamm": aamm, "aamm_final": final_aamm, "nnf": nnf, "tentativas": attempts})
            seen.add((aamm, nnf))
    return result


def _export_segment(value: str, fallback: str, *, keep_spaces: bool = False) -> str:
    normalized = unicodedata.normalize("NFKD", value)
    invalid = r"[^A-Za-z0-9 ._-]+" if keep_spaces else r"[^A-Za-z0-9._-]+"
    safe = re.sub(invalid, "_", normalized.encode("ascii", "ignore").decode())
    return safe[:80].strip("._ ") or fallback


def _export_update(
    session: requests.Session,
    url: str,
    job_id: str,
    status: str,
    changes: dict[str, Any],
) -> list[dict[str, Any]]:
    response = session.patch(
        f"{url}/rest/v1/execucoes",
        params={
            "id": f"eq.{job_id}",
            "tipo": "eq.NFCE_EXPORT",
            "status": f"eq.{status}",
            "parametros->>export_mode": "eq.server_zip",
        },
        headers={"Prefer": "return=representation"},
        json=changes,
        timeout=(5, 20),
    )
    response.raise_for_status()
    return response.json()


def _export_progress(
    session: requests.Session,
    url: str,
    execution: dict[str, Any],
    processed: int,
) -> bool:
    params = execution["parametros"]
    return bool(_export_update(
        session, url, execution["id"], "processando",
        {
            "progresso": min(99, round(100 * processed / max(1, params["total"]))),
            "parametros": {
                **params,
                "parts": [],
                "processed": processed,
                "heartbeat_at": datetime.now(timezone.utc).isoformat(),
            },
        },
    ))


# Um único ZIP por exportação. O teto de 400 GB fica abaixo do máximo de 500 GB do storage.
EXPORT_PART_LIMIT_BYTES = 400 * 1024 * 1024 * 1024


def _split_company_zip(folder: str, source: Path, directory: Path, limit: int) -> list[tuple[str, Path, int]]:
    pieces: list[tuple[str, Path, int]] = []
    with zipfile.ZipFile(source) as incoming:
        members: list[zipfile.ZipInfo] = []
        used = 0

        def flush() -> None:
            nonlocal members, used
            if not members:
                return
            piece = directory / f"{folder}-{len(pieces)}.zip"
            with zipfile.ZipFile(piece, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=1, allowZip64=True) as output:
                for info in members:
                    output.writestr(info, incoming.read(info))
            pieces.append((folder, piece, len(members)))
            members = []
            used = 0

        for info in incoming.infolist():
            size = max(info.compress_size, info.file_size, 1)
            if members and used + size > limit:
                flush()
            members.append(info)
            used += size
        flush()
    return pieces


def _pack_export_parts(
    companies: list[tuple[str, Path]],
    directory: Path,
    limit: int = EXPORT_PART_LIMIT_BYTES,
) -> list[tuple[str, Path, int]]:
    """Agrupa os ZIPs das empresas em arquivos que cabem no limite do storage."""
    pieces: list[tuple[str, Path, int]] = []
    for folder, path in companies:
        if path.stat().st_size > limit:
            pieces.extend(_split_company_zip(folder, path, directory, limit))
        else:
            with zipfile.ZipFile(path) as company_zip:
                pieces.append((folder, path, len(company_zip.namelist())))
    groups: list[list[tuple[str, Path, int]]] = []
    current: list[tuple[str, Path, int]] = []
    current_bytes = 0
    for piece in pieces:
        size = piece[1].stat().st_size
        if current and current_bytes + size > limit:
            groups.append(current)
            current = []
            current_bytes = 0
        current.append(piece)
        current_bytes += size
    if current:
        groups.append(current)
    parts: list[tuple[str, Path, int]] = []
    for index, group in enumerate(groups, start=1):
        name = "nfce-completo.zip" if len(groups) == 1 else f"nfce-parte-{index:03d}.zip"
        path = directory / name
        count = 0
        with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_STORED, allowZip64=True) as outer:
            for folder, company_zip, xml_count in group:
                outer.write(company_zip, f"{folder}/{folder}.zip", compress_type=zipfile.ZIP_STORED)
                count += xml_count
        parts.append((name, path, count))
    return parts


def _build_export_zip(
    session: requests.Session,
    url: str,
    execution: dict[str, Any],
    local_path: Path,
) -> tuple[int, list[tuple[str, Path, int]]] | None:
    params = execution["parametros"]
    filters = {
        "select": "id,nome,storage_path,empresa_id",
        "organizacao_id": f"eq.{execution['organizacao_id']}",
        "storage_path": "like.xml-nfce/*",
        "created_at": f"lte.{execution['iniciado_em']}",
        "order": "id.asc",
        "limit": "100",
    }
    if execution.get("empresa_id"):
        filters["empresa_id"] = f"eq.{execution['empresa_id']}"
    if params.get("competencia"):
        filters["metadata"] = f"cs.{json.dumps({'competencia': params['competencia']})}"

    company_names: dict[str, str] = {}
    company_archives: dict[str, tuple[str, Path]] = {}
    used_folders: set[str] = set()
    open_archives: dict[str, zipfile.ZipFile] = {}
    processed = 0
    missing_xmls: list[str] = []
    last_progress = time.monotonic()
    concurrency = 12

    def download_xml(client: requests.Session, storage_path: str, destination: Path) -> bool:
        object_path = quote(storage_path, safe="/")
        with client.get(
            f"{url}/storage/v1/object/fiscal-files/{object_path}",
            stream=True,
            timeout=(5, 45),
        ) as xml:
            if xml.status_code == 404:
                return False
            if xml.status_code == 400 and xml.json().get("statusCode") in (404, "404"):
                return False
            xml.raise_for_status()
            with destination.open("wb") as output:
                for chunk in xml.iter_content(chunk_size=64 * 1024):
                    output.write(chunk)
        return True

    with tempfile.TemporaryDirectory(dir=local_path.parent) as archive_dir, ExitStack() as resources:
        def close_company_archives() -> None:
            for company_zip in open_archives.values():
                company_zip.close()
            open_archives.clear()

        def company_archive(company_id: str, folder: str) -> zipfile.ZipFile:
            company_zip = open_archives.pop(company_id, None)
            if company_zip is None:
                if len(open_archives) >= 16:
                    open_archives.pop(next(iter(open_archives))).close()
                if company_id not in company_archives:
                    base = folder
                    suffix = 2
                    while folder.casefold() in used_folders:
                        folder = f"{base}-{suffix}"
                        suffix += 1
                    used_folders.add(folder.casefold())
                    company_archives[company_id] = (folder, Path(archive_dir) / f"{len(company_archives)}.zip")
                _, path = company_archives[company_id]
                company_zip = zipfile.ZipFile(path, "a", zipfile.ZIP_DEFLATED, compresslevel=1, allowZip64=True)
            open_archives[company_id] = company_zip
            return company_zip

        resources.callback(close_company_archives)
        clients = [resources.enter_context(requests.Session()) for _ in range(concurrency)]
        for client in clients:
            client.headers.update(session.headers)
        pool = resources.enter_context(ThreadPoolExecutor(max_workers=concurrency))
        while True:
            response = session.get(f"{url}/rest/v1/arquivos", params=filters, timeout=(5, 30))
            response.raise_for_status()
            rows = response.json()
            if not rows:
                break

            missing_companies = {row["empresa_id"] for row in rows if row["empresa_id"]} - company_names.keys()
            if missing_companies:
                response = session.get(
                    f"{url}/rest/v1/empresas",
                    params={
                        "select": "id,nome,apelido",
                        "organizacao_id": filters["organizacao_id"],
                        "id": f"in.({','.join(sorted(missing_companies))})",
                    },
                    timeout=(5, 30),
                )
                response.raise_for_status()
                for company in response.json():
                    name = company["nome"] or "Empresa"
                    code = re.match(r"^([0-9]+)(?:\s*[-–—]|$)", (company.get("apelido") or "").strip())
                    if code and not re.match(r"^[0-9]+\s*[-–—]", name.strip()):
                        name = f"{code.group(1)} - {name}"
                    company_names[company["id"]] = name

            entries = []
            for row in rows:
                company_id = row["empresa_id"]
                storage_path = row["storage_path"]
                # Member-writable arquivo records must never confer cross-org Storage access.
                if (
                    company_id not in company_names
                    or not storage_path.startswith(f"xml-nfce/{company_id}/")
                    or any(
                        segment in {".", ".."} or not re.fullmatch(r"[A-Za-z0-9_.-]+", segment)
                        for segment in storage_path.split("/")
                    )
                ):
                    raise ValueError("Referência de XML incompatível com a empresa")
                company = _export_segment(company_names[company_id], "Empresa", keep_spaces=True)
                name = _export_segment(row["nome"] or "", f"{row['id']}.xml")
                archive_name = f"{company}/{name}"
                entries.append((row["id"], storage_path, archive_name, company_id))

            for start in range(0, len(entries), concurrency):
                batch = entries[start:start + concurrency]
                downloads = []
                for slot, (row_id, storage_path, archive_name, company_id) in enumerate(batch):
                    destination = local_path.parent / f"xml-{slot}.tmp"
                    future = pool.submit(download_xml, clients[slot], storage_path, destination)
                    downloads.append((future, destination, row_id, archive_name, company_id))

                for future, destination, row_id, archive_name, company_id in downloads:
                    processed += 1
                    if not future.result():
                        missing_xmls.append(archive_name)
                        continue
                    company, name = archive_name.split("/", 1)
                    company_zip = company_archive(company_id, company)
                    if name in company_zip.NameToInfo:
                        name = f"duplicados/{row_id}/{name}"
                    company_zip.write(destination, name)
                    destination.unlink()

                if time.monotonic() - last_progress >= 5:
                    if not _export_progress(session, url, execution, processed):
                        return None
                    last_progress = time.monotonic()
            filters["id"] = f"gt.{rows[-1]['id']}"
            if not _export_progress(session, url, execution, processed):
                return None
            last_progress = time.monotonic()
        close_company_archives()
        parts = _pack_export_parts(list(company_archives.values()), local_path.parent)
        if missing_xmls:
            report = "\n".join([
                "Exportação parcial de XMLs NFC-e",
                f"XMLs incluídos: {processed - len(missing_xmls)}",
                f"XMLs ausentes no Storage: {len(missing_xmls)}",
                "",
                *missing_xmls,
            ]) + "\n"
            if not parts:
                notice = local_path.parent / "nfce-completo.zip"
                with zipfile.ZipFile(notice, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=1, allowZip64=True) as outer:
                    outer.writestr("AVISO-XMLS-AUSENTES.txt", report)
                parts = [("nfce-completo.zip", notice, 0)]
            else:
                with zipfile.ZipFile(parts[-1][1], "a", compression=zipfile.ZIP_DEFLATED, compresslevel=1, allowZip64=True) as outer:
                    outer.writestr("AVISO-XMLS-AUSENTES.txt", report)
        if len(parts) == 1 and parts[0][1] != local_path:
            parts[0][1].replace(local_path)
            parts = [(parts[0][0], local_path, parts[0][2])]
    if not processed:
        raise ValueError("Nenhum XML disponível na exportação")
    return processed - len(missing_xmls), parts


def _run_export_zip(url: str, key: str, execution: dict[str, Any]) -> None:
    job_id = execution["id"]
    params = execution["parametros"]
    try:
        if __package__:
            from .nfse_zip_worker import _upload_zip
        else:
            from nfse_zip_worker import _upload_zip

        with requests.Session() as session:
            session.headers.update({"apikey": key, "Authorization": f"Bearer {key}"})
            if not _export_progress(session, url, execution, 0):
                return
            with tempfile.TemporaryDirectory(prefix="nfce-export-", dir=WORK_ROOT) as work_dir:
                local_path = Path(work_dir) / "nfce-completo.zip"
                built = _build_export_zip(session, url, execution, local_path)
                if built is None:
                    return
                processed, parts = built
                if not _export_progress(session, url, execution, processed):
                    return
                stored = []
                for name, path, count in parts:
                    object_path = f"nfce-exports/{execution['organizacao_id']}/{job_id}/{name}"
                    _upload_zip(url, key, object_path, path, session, bucket="fiscal-files")
                    stored.append({"path": object_path, "name": name, "count": count})
                completed = _export_update(
                    session, url, job_id, "processando",
                    {
                        "status": "concluido",
                        "progresso": 100,
                        "finalizado_em": datetime.now(timezone.utc).isoformat(),
                        "parametros": {
                            **params,
                            "processed": processed,
                            "total": processed,
                            "parts": stored,
                        },
                    },
                )
                if not completed:
                    for item in stored:
                        response = session.delete(
                            f"{url}/storage/v1/object/fiscal-files/{item['path']}", timeout=(5, 20),
                        )
                        response.raise_for_status()
    except Exception as exc:
        # HTTP errors may contain private object names or upload URLs.
        _logger.warning("Falha na exportação NFC-e %s (%s)", job_id, type(exc).__name__)
        try:
            with requests.Session() as session:
                session.headers.update({"apikey": key, "Authorization": f"Bearer {key}"})
                _export_update(
                    session, url, job_id, "processando",
                    {"status": "erro", "finalizado_em": datetime.now(timezone.utc).isoformat()},
                )
        except requests.RequestException:
            _logger.warning("Falha ao registrar erro da exportação NFC-e %s", job_id)
    finally:
        _export_slots.release()


@router.post("/internal/export", status_code=202)
def create_internal_export(
    payload: dict[str, str],
    authorization: str | None = Header(None),
) -> dict[str, bool]:
    key = os.getenv("SUPABASE_SERVICE_ROLE_KEY", "").strip()
    url = os.getenv("SUPABASE_URL", "").rstrip("/")
    has_bearer = bool(authorization and authorization.lower().startswith("bearer "))
    if not key or not has_bearer or not secrets.compare_digest(_bearer_token(authorization).encode(), key.encode()):
        _logger.warning(
            "Autenticacao NFC-e export recusada: authorization_present=%s bearer_present=%s key_configured=%s",
            bool(authorization), has_bearer, bool(key.strip()),
        )
        raise HTTPException(status_code=401, detail="Acesso interno necessário")
    if not url:
        raise HTTPException(status_code=503, detail="Exportação NFC-e indisponível")
    try:
        job_id = str(UUID(payload.get("execucao_id", "")))
    except ValueError as exc:
        raise HTTPException(status_code=400, detail="Identificador inválido") from exc

    if not _export_slots.acquire(blocking=False):
        raise HTTPException(status_code=503, detail="Fila de exportação ocupada")
    submitted = False
    try:
        with requests.Session() as session:
            session.headers.update({"apikey": key, "Authorization": f"Bearer {key}"})
            claimed = _export_update(session, url, job_id, "pendente", {"status": "processando"})
        if claimed:
            _export_executor.submit(_run_export_zip, url, key, claimed[0])
            submitted = True
        return {"accepted": True}
    except requests.RequestException as exc:
        raise HTTPException(status_code=503, detail="Não foi possível iniciar a exportação") from exc
    finally:
        if not submitted:
            _export_slots.release()


@router.post("/internal", status_code=202)
async def create_internal_job(
    run_id: str = Form(...),
    run_token: str = Form(...),
    xml_semente: UploadFile = File(...),
    certificado: UploadFile = File(...),
    senha: str = Form(...),
    inicio_aamm: str = Form(...),
    inicio_nnf: int = Form(...),
    data_referencia: str = Form(...),
    pendentes_json: str = Form("[]"),
    lacunas_json: str = Form("[]"),
    intervalo_download_segundos: int = Form(60),
    somente_pendentes: str = Form("false"),
    adiar_busca_novas: str = Form("false"),
    empresa_id: str = Form(""),
    organizacao_id: str = Form(""),
    cota_xml: int = Form(0),
) -> dict[str, Any]:
    _cleanup_expired()
    _validate_internal_run(run_id, run_token)
    if not re.fullmatch(r"\d{4}", inicio_aamm) or inicio_nnf < 0:
        raise HTTPException(status_code=400, detail="Cursor NFC-e inválido.")
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", data_referencia):
        raise HTTPException(status_code=400, detail="Data de referência inválida.")
    try:
        pending_items = json.loads(pendentes_json or "[]")
    except json.JSONDecodeError as exc:
        raise HTTPException(status_code=400, detail="pendentes_json inválido.") from exc
    if not isinstance(pending_items, list):
        raise HTTPException(status_code=400, detail="pendentes_json deve ser uma lista.")
    try:
        normalized_missing = normalize_missing_notes(lacunas_json)
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc)) from exc
    normalized_pending: list[dict[str, Any]] = []
    seen_pending: set[str] = set()
    for raw in pending_items:
        if not isinstance(raw, dict):
            raise HTTPException(status_code=400, detail="Item pendente inválido.")
        key = _digits(str(raw.get("chave") or ""))
        aamm = str(raw.get("aamm") or "")
        try:
            nnf = int(raw.get("nnf"))
        except (TypeError, ValueError) as exc:
            raise HTTPException(status_code=400, detail="nNF pendente inválida.") from exc
        if len(key) != 44 or not key.isdigit() or not re.fullmatch(r"\d{4}", aamm) or nnf < 0:
            raise HTTPException(status_code=400, detail="Metadados de pendência inválidos.")
        if key in seen_pending:
            continue
        seen_pending.add(key)
        normalized_pending.append({"chave": key, "aamm": aamm, "nnf": nnf})
    with _jobs_lock:
        active_jobs = _live_jobs_locked()
        org = organizacao_id.strip()
        if org and not re.fullmatch(r"[0-9a-fA-F-]{36}", org):
            org = ""
        if org and any(item.organizacao_id == org for item in active_jobs):
            raise HTTPException(status_code=429, detail=WORKER_BUSY_DETAIL)
        if len(active_jobs) >= MAX_QUEUED_JOBS:
            raise HTTPException(status_code=429, detail=WORKER_BUSY_DETAIL)
    seed_bytes = await xml_semente.read(MAX_UPLOAD_BYTES + 1)
    pfx_bytes = await certificado.read(MAX_UPLOAD_BYTES + 1)
    try:
        parse_seed_xml(seed_bytes)
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc)) from exc
    if not pfx_bytes or len(pfx_bytes) > MAX_UPLOAD_BYTES:
        raise HTTPException(status_code=400, detail="Certificado ausente ou maior que o limite.")
    job_id = secrets.token_urlsafe(24)
    directory = WORK_ROOT / job_id
    empresa = empresa_id.strip()
    if empresa and not re.fullmatch(r"[0-9a-fA-F-]{36}", empresa):
        empresa = ""
    job = Job(
        id=job_id, owner_id=f"run:{run_id}", directory=directory,
        callback_token=run_token, external_run_id=run_id, empresa_id=empresa,
        organizacao_id=org,
    )
    if not (0 <= intervalo_download_segundos <= 300):
        raise HTTPException(status_code=400, detail="Intervalo de download inválido.")
    pending_only = str(somente_pendentes or "").strip().lower() in {"1", "true", "yes", "sim"}
    options: dict[str, Any] = {
        "month_trigger": 8, "month_window": 30, "stop_gap": 80,
        "max_numbers": min(1000, MAX_NUMERACOES),
        "query_interval_ms": int(os.getenv("NFCE_QUERY_INTERVAL_MS", "100")),
        "download_interval_seconds": clamp_download_interval(intervalo_download_segundos),
        "pending_only": pending_only,
        "defer_discovery": str(adiar_busca_novas).strip().lower() == "true",
        "start_aamm": inicio_aamm,
        "start_number": inicio_nnf, "reference_date": data_referencia,
        "pending_items": normalized_pending,
        "missing_notes": normalized_missing,
        # Sem cota (0) vale o teto do ambiente; a Edge só despacha com cota disponível.
        "xml_budget": cota_xml if cota_xml > 0 else None,
    }
    with _jobs_lock:
        active_now = _live_jobs_locked()
        occupied = sum(not future.done() for future in _job_futures)
        if (
            (org and any(item.organizacao_id == org for item in active_now))
            or len(active_now) >= MAX_QUEUED_JOBS
            or occupied >= NFCE_WORKERS
        ):
            raise HTTPException(status_code=429, detail=WORKER_BUSY_DETAIL)
        _submit_job_locked(job, seed_bytes, pfx_bytes, senha, options)
    return job.public()


@router.post("/internal/status")
async def internal_job_status(job_id: str = Form(""), run_id: str = Form("")) -> dict[str, Any]:
    with _jobs_lock:
        job = _jobs.get(job_id) if job_id else None
        if job is None and run_id:
            job = next((item for item in _jobs.values() if item.external_run_id == run_id), None)
    if job is None:
        return {"alive": False}
    return {"alive": True, **job.public()}


@router.post("", status_code=202)
async def create_job(
    xml_semente: UploadFile = File(...),
    certificado: UploadFile = File(...),
    senha: str = Form(...),
    gatilho_mes: int = Form(8),
    janela_mes: int = Form(30),
    lacuna_parada: int = Form(80),
    max_numeracoes: int = Form(1000),
    intervalo_consulta_ms: int = Form(100),
    intervalo_download_segundos: int = Form(60),
    authorization: str | None = Header(None),
) -> dict[str, Any]:
    _cleanup_expired()
    if os.getenv("NFCE_ENABLE_SVRS_DISCOVERY", "true").lower() != "true":
        raise HTTPException(
            status_code=503,
            detail="Busca NFC-e aguardando habilitação do piloto autorizado.",
        )
    owner_id = _authenticate(authorization)
    with _jobs_lock:
        active_jobs = _live_jobs_locked()
        if any(item.owner_id == owner_id for item in active_jobs):
            raise HTTPException(status_code=409, detail="Você já possui uma busca NFC-e em andamento.")
        if len(active_jobs) >= MAX_QUEUED_JOBS:
            raise HTTPException(status_code=429, detail=WORKER_BUSY_DETAIL)
    if not (2 <= gatilho_mes <= janela_mes < lacuna_parada <= 5000):
        raise HTTPException(status_code=400, detail="Parâmetros de lacuna inválidos.")
    if not (1 <= max_numeracoes <= MAX_NUMERACOES):
        raise HTTPException(status_code=400, detail=f"max_numeracoes deve estar entre 1 e {MAX_NUMERACOES}.")
    if not (0 <= intervalo_consulta_ms <= 10000 and 0 <= intervalo_download_segundos <= 300):
        raise HTTPException(status_code=400, detail="Intervalos fora dos limites permitidos.")
    seed_bytes, pfx_bytes = await xml_semente.read(MAX_UPLOAD_BYTES + 1), await certificado.read(MAX_UPLOAD_BYTES + 1)
    try:
        parse_seed_xml(seed_bytes)  # falha cedo, antes de ocupar a fila
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc)) from exc
    if not pfx_bytes or len(pfx_bytes) > MAX_UPLOAD_BYTES:
        raise HTTPException(status_code=400, detail="Certificado ausente ou maior que o limite.")
    job_id = secrets.token_urlsafe(24)
    directory = WORK_ROOT / job_id
    job = Job(id=job_id, owner_id=owner_id, directory=directory)
    options = {
        "month_trigger": gatilho_mes,
        "month_window": janela_mes,
        "stop_gap": lacuna_parada,
        "max_numbers": max_numeracoes,
        "query_interval_ms": intervalo_consulta_ms,
        "download_interval_seconds": clamp_download_interval(intervalo_download_segundos),
    }
    with _jobs_lock:
        _submit_job_locked(job, seed_bytes, pfx_bytes, senha, options)
    return job.public()


@router.get("/{job_id}")
def get_job(job_id: str, authorization: str | None = Header(None)) -> dict[str, Any]:
    _cleanup_expired()
    return _owned_job(job_id, _authenticate(authorization)).public()


@router.get("/{job_id}/download")
def download_job(job_id: str, authorization: str | None = Header(None)) -> FileResponse:
    job = _owned_job(job_id, _authenticate(authorization))
    if job.status != "completed" or not job.zip_path or not job.zip_path.exists():
        raise HTTPException(status_code=409, detail="Arquivo ainda não disponível.")
    return FileResponse(job.zip_path, media_type="application/zip", filename=job.zip_path.name)
