#!/usr/bin/env python3
"""Ivazildo MCP: música, lembretes falados + informações atuais.

Um único processo:
- conecta de saída (outbound) ao endpoint WebSocket MCP do agente Xiaozhi;
- expõe tools MCP por JSON-RPC (initialize/tools/list/tools/call/resources/read);
- mantém uma página HTTP simples em PORT para o Render reconhecer o web service.

Sem extração de YouTube/Spotify (modo Spotify só lê o que está
tocando na conta do João e mostra a letra; o áudio toca no celular).
Fontes de música:
Audius, Jamendo via Openverse (sem chave) e Internet Archive
(coleções abertas/licenciadas), arquivos próprios em ./music e, como fallback
explicitamente rotulado, preview oficial de 30s da Deezer.
Rádio pública é apenas complemento.
"""
from __future__ import annotations

import asyncio
import base64
import concurrent.futures
import hashlib
import html
import json
import logging
import math
import os
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import threading
import time
import unicodedata
import uuid
import urllib.error
import urllib.parse
import urllib.request
import wave
import xml.etree.ElementTree as ET
from dataclasses import asdict, dataclass, field
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any
from zoneinfo import ZoneInfo

try:
    import websockets
except ImportError:  # permite testes/import sem a dependência instalada
    websockets = None  # type: ignore

APP_NAME = "IvazildoMusicaMCP"
VERSION = "0.9.27"
# URL pública deste serviço; a placa baixa o áudio daqui (proxy), então o
# modelo só precisa copiar uma URL curta para a tool self.music.play_url.
PUBLIC_BASE_URL = os.getenv("PUBLIC_BASE_URL", "https://ivazildo-musica-mcp.onrender.com").rstrip("/")
USER_AGENT = f"{APP_NAME}/{VERSION} (personal Xiaozhi MCP; contact via GitHub repo)"
TZ = ZoneInfo(os.getenv("TIMEZONE", "America/Sao_Paulo"))
ROOT = Path(__file__).resolve().parent
MUSIC_DIR = Path(os.getenv("OWN_MUSIC_DIR", ROOT / "music"))
PAGE_SIZE = 102_400  # 100 KiB, página usada pelo protocolo de áudio do Xiaozhi
RADIO_MAX_SECONDS = int(os.getenv("RADIO_MAX_SECONDS", "1800"))
ALLOW_PREVIEW_DEFAULT = os.getenv("ALLOW_30S_PREVIEW", "true").lower() not in {"0", "false", "no"}
JAMENDO_CLIENT_ID = os.getenv("JAMENDO_CLIENT_ID", "").strip()
AUDIUS_APP_NAME = os.getenv("AUDIUS_APP_NAME", "IvazildoMusica")
# Lembretes: arquivo local (Render free tem disco efemero: sobrevive enquanto
# a instancia nao reiniciar/redeployar; o polling da placa mantem acordado).
REMINDERS_FILE = Path(os.getenv("REMINDERS_FILE", ROOT / "reminders.json"))
REMINDER_AUDIO_DIR = Path(os.getenv("REMINDER_AUDIO_DIR", Path(tempfile.gettempdir()) / "ivazildo-reminders"))

logging.basicConfig(level=os.getenv("LOG_LEVEL", "INFO"), format="%(asctime)s %(levelname)s %(message)s")
log = logging.getLogger(APP_NAME)
STATE: dict[str, Any] = {"connected": False, "last_connect": None, "last_error": None, "tools_calls": 0}


def now_local() -> datetime:
    return datetime.now(TZ)


def fmt_dt(dt: datetime | None = None) -> str:
    dt = dt or now_local()
    return dt.astimezone(TZ).strftime("%d/%m/%Y às %H:%M")


def norm(text: str) -> str:
    text = unicodedata.normalize("NFKD", text or "")
    text = "".join(c for c in text if not unicodedata.combining(c))
    text = text.lower().replace("'", "")
    # v0.7.9: contracoes casam com a forma longa ("There's a light"
    # == "There is a light") no ranking e na letra.
    for short, long_ in (("theres", "there is"), ("dont", "do not"),
                         ("cant", "can not"), ("wont", "will not"),
                         ("aint", "is not"), ("im", "i am")):
        text = re.sub(rf"\b{short}\b", long_, text)
    return re.sub(r"[^a-z0-9]+", " ", text).strip()


def clean_text(text: str, limit: int = 500) -> str:
    text = html.unescape(re.sub(r"<[^>]+>", " ", text or ""))
    text = re.sub(r"\s+", " ", text).strip()
    return text[:limit].rstrip() + ("…" if len(text) > limit else "")


def http_get(url: str, *, timeout: int = 15, headers: dict[str, str] | None = None) -> tuple[bytes, str, str]:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, **(headers or {})})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read(), resp.headers.get_content_type() or "", resp.url


def http_json(url: str, *, timeout: int = 15) -> Any:
    data, _, _ = http_get(url, timeout=timeout, headers={"Accept": "application/json"})
    return json.loads(data.decode("utf-8", "replace"))


def qs(base: str, params: dict[str, Any]) -> str:
    clean = {k: v for k, v in params.items() if v not in (None, "", [])}
    return base + ("&" if "?" in base else "?") + urllib.parse.urlencode(clean, doseq=True)


# --------------------------------------------------------------------------- música
@dataclass
class Track:
    title: str
    artist: str
    url: str
    source: str
    mime_type: str = "audio/mpeg"
    duration: int | None = None
    year: int | None = None
    genre: str = ""
    license: str = ""
    page_url: str = ""
    preview: bool = False
    score: float = 0.0
    extra: dict[str, Any] = field(default_factory=dict)

    @property
    def label(self) -> str:
        return f"{self.title} — {self.artist}" if self.artist else self.title

    def public(self) -> dict[str, Any]:
        d = asdict(self)
        d.pop("url", None)  # não despejar URL assinada/longas no contexto do modelo
        d["full_track"] = not self.preview
        return d


# v0.7.13 (Joao 16/12: "ta achando so musicas estranhas remix",
# apos Girassol do IVYSON e Mind Over Matter): remix/flip/dub/edit
# completo vencia a previa oficial do artista certo, e homonima de
# mesmo titulo (outra musica) idem. Ordem pedida: original completa
# > cover fiel completa > previa oficial do artista certo > remix
# estranho (so se nao houver nada, e anunciando que e remix).
STRANGE_MARKERS = (
    "remix", "flip", "dub", "bootleg", "mashup", "nightcore",
    "slowed", "sped up", "speed up", "phonk", "rework", "vip mix",
    "extended mix", "club mix", "dance mix", "radio edit", "edit",
    "mtg", "bass boosted", "8d audio", "reverb", "lofi remix",
    "trap remix", "funk remix", "megamix", "dj mix",
)
BAD_MARKERS = (
    "karaoke", "guia", "instrumental", "tribute", "backing",
    "playback", "minus one", "sem vocal",
)


def _has_marker(text: str, markers: tuple[str, ...]) -> bool:
    hay = f" {norm(text)} "
    return any(f" {m} " in hay for m in markers)


def is_strange_track(track: "Track", query: str = "") -> bool:
    """Remix/flip/dub/edit estranho (salvo se foi isso que pediram)."""
    if query and _has_marker(query, STRANGE_MARKERS):
        return False
    if _has_marker(track.title, STRANGE_MARKERS):
        return True
    # Titulo de upload de DJ ("... - 205 bpm") nao e a musica pedida.
    return bool(re.search(r"\b\d{2,3}\s*bpm\b", norm(track.title)))


def is_bad_track(track: "Track", query: str = "") -> bool:
    """Guia/karaoke/instrumental: nao e a musica, nem como versao."""
    if query and _has_marker(query, BAD_MARKERS):
        return False
    return _has_marker(track.title, BAD_MARKERS)


# Registro anti-SSRF: resources/read só lê URL que uma tool acabou de gerar.
REGISTRY: dict[str, dict[str, Any]] = {}
REGISTRY_LOCK = threading.Lock()


def register_track(track: Track) -> None:
    with REGISTRY_LOCK:
        REGISTRY[track.url] = {"track": track, "expires": time.time() + 1800}
        # limpeza oportunista
        for key in [k for k, v in REGISTRY.items() if v["expires"] < time.time()]:
            REGISTRY.pop(key, None)


def registered_track(url: str) -> Track | None:
    with REGISTRY_LOCK:
        item = REGISTRY.get(url)
        if not item or item["expires"] < time.time():
            return None
        item["expires"] = time.time() + 1800
        return item["track"]


# IDs curtos para a placa baixar o áudio via /play/<id> (proxy deste serviço).
# A nuvem oficial não busca ResourceLink; quem toca é o firmware customizado
# com a tool de dispositivo self.music.play_url.
PLAY_REGISTRY: dict[str, dict[str, Any]] = {}


def register_play(track: Track, fallbacks: list[Track] | None = None) -> str:
    play_id = hashlib.sha256(track.url.encode()).hexdigest()[:12]
    fallbacks = [t for t in (fallbacks or []) if t.url != track.url][:3]
    with REGISTRY_LOCK:
        PLAY_REGISTRY[play_id] = {"track": track, "fallbacks": fallbacks,
                                  "expires": time.time() + 3600}
        for key in [k for k, v in PLAY_REGISTRY.items() if v["expires"] < time.time()]:
            PLAY_REGISTRY.pop(key, None)
    # v0.7.10: aquece o download da escolhida E das reservas ja no
    # pedido -- se a escolhida falhar no /play, a reserva ja esta
    # baixando/baixada e o primeiro byte sai dentro do timeout da
    # placa, em vez de voltar pro relogio sem tocar.
    for candidate in [track, *fallbacks]:
        try:
            start_download(candidate)
        except Exception:  # noqa: BLE001 - nunca atrasar o anuncio
            log.exception("start_download falhou no register_play")
    return play_id


def play_fallbacks(play_id: str) -> list[Track]:
    with REGISTRY_LOCK:
        item = PLAY_REGISTRY.get(play_id)
        return list(item.get("fallbacks") or []) if item else []


def play_track(play_id: str) -> Track | None:
    with REGISTRY_LOCK:
        item = PLAY_REGISTRY.get(play_id)
        if not item or item["expires"] < time.time():
            return None
        item["expires"] = time.time() + 3600
        return item["track"]


# --------------------------------------------------------------------------- letra sincronizada
# LRCLIB (gratuito, sem chave): busca em thread separada para nao atrasar o
# anuncio; a placa baixa as linhas uma unica vez em /lyrics/<play_id> antes
# de comecar a tocar e o NotifyPlayer troca a linha pelo relogio do audio.
# Sem letra sincronizada, a placa mostra so titulo/artista, como antes.
LYRICS_REGISTRY: dict[str, dict[str, Any]] = {}
# Diagnostico visivel no endpoint raiz (sem pedir logs ao Joao):
# ultima busca de letra e ultimo comando entregue a placa.
LAST_LYRICS: dict[str, Any] = {"track": None, "lines": None, "error": None, "at": None,
                               "sync_scale": None, "lyrics_duration": None,
                               "track_duration": None}
LAST_COMMAND: dict[str, Any] = {"title": None, "lyrics_lines": None, "at": None,
                               "action": None, "last_poll_at": None,
                               "spotify_frames": 0}
LAST_PLAY: dict[str, Any] = {"title": None, "duration_expected": None,
                             "origin_bytes": None, "sent_bytes": None,
                             "end": None, "ffmpeg_rc": None, "at": None,
                             "mode": None, "first_byte_ms": None,
                             "downloaded_bytes": None}
_LYRICS_CACHE: dict[str, list[list[Any]]] = {}
_LRC_RE = re.compile(r"\[(\d{1,3}):(\d{2})(?:[.:](\d{1,3}))?\]\s*(.*)")


# 0.9.19 (Joao 17/12: "nenhum verso pode ser pulado, mas tambem nao pode
# passar antes do cantor"): verso que duraria menos de LYRIC_MIN_LINE_MS
# (ate o seguinte comecar) e JUNTADO ao seguinte no mesmo quadro, em vez
# de o firmware correr a fila ou pular. Assim todo texto aparece, cada
# tela dura >= o minimo, e o firmware nunca acumula atraso. O texto de
# um verso juntado pode aparecer ate LYRIC_MIN_LINE_MS antes do cantado.
try:
    LYRIC_MIN_LINE_MS = max(0, min(3000, int(os.getenv("LYRIC_MIN_LINE_MS", "900"))))
except ValueError:
    LYRIC_MIN_LINE_MS = 900
# 0.9.20 (Joao: "vai poluir a tela de palavras"): a juncao so acontece se o
# texto junto couber numa tela limpa (padrao 60 letras, ~2 linhas grandes).
# 0.9.23 (Joao: "as vezes passa muito rapido, quase nao da para ler;
# nao deixe tao devagar ou tao rapido"): juncao de versos curtos
# 700 -> 900ms e teto 56 -> 60 letras; lead continua 550. A v67
# segura cada verso ~700-900ms de leitura sem acumular atraso.
try:
    LYRIC_MERGE_MAX_CHARS = max(20, min(90, int(os.getenv("LYRIC_MERGE_MAX_CHARS", "60"))))
except ValueError:
    LYRIC_MERGE_MAX_CHARS = 60


def normalize_lyric_lines(lines: list[list[Any]],
                          limit: int = 240) -> list[list[Any]]:
    """Valida a linha do tempo sem descartar verso cantado.

    0.9.17 (video 17/12: um verso sumia e o seguinte entrava no
    tempo certo): LRC fora de ordem e ordenado de forma estavel;
    duplicata exata (mesmo tempo+texto) vira uma so; textos
    diferentes no MESMO timestamp sao juntados no mesmo verso
    quando cabem, em vez de o quadro escolher so o ultimo e
    pular o primeiro. Se nao couberem juntos, ficam os dois com
    o mesmo tempo e a fila do firmware mostra um depois do
    outro com tempo minimo. Tempos nunca voltam atras.
    """
    cleaned: list[tuple[int, int, str]] = []
    for order, item in enumerate(lines or []):
        try:
            ms = max(0, int(item[0]))
            text = clean_text(str(item[1]), 90)
        except Exception:  # noqa: BLE001 - linha invalida nao derruba a letra
            continue
        if text:
            cleaned.append((ms, order, text))
    cleaned.sort(key=lambda x: (x[0], x[1]))
    out: list[list[Any]] = []
    seen_exact: set[tuple[int, str]] = set()
    for ms, _order, text in cleaned:
        exact = (ms, norm(text))
        if exact in seen_exact:
            continue
        seen_exact.add(exact)
        if out and int(out[-1][0]) == ms:
            joined = clean_text(f"{out[-1][1]} {text}", 90)
            # clean_text trunca em 90: so junta se nada se perder.
            if len(str(out[-1][1])) + 1 + len(text) <= 90:
                out[-1][1] = joined
                continue
        out.append([ms, text])
        if len(out) >= limit:
            break
    if LYRIC_MIN_LINE_MS > 0:
        merged: list[list[Any]] = []
        for ms, text in out:
            if (merged and ms - int(merged[-1][0]) < LYRIC_MIN_LINE_MS
                    and len(str(merged[-1][1])) + 1 + len(text) <= LYRIC_MERGE_MAX_CHARS):
                merged[-1][1] = f"{merged[-1][1]} {text}"
                continue
            merged.append([ms, text])
        out = merged
    return out


def parse_lrc(synced: str, limit: int = 240) -> list[list[Any]]:
    lines: list[list[Any]] = []
    # v0.8.4: algumas letras LRCLIB trazem [offset:+/-ms] (positivo =
    # mostrar antes). Ignorar a etiqueta deixava a letra deslocada
    # pelo offset inteiro; aplica no tempo de cada linha.
    offset_ms = 0
    m_off = re.search(r"\[offset:\s*([+-]?\d+)\s*\]", synced or "", re.I)
    if m_off:
        offset_ms = max(-10000, min(10000, int(m_off.group(1))))
    for raw in (synced or "").splitlines():
        raw = raw.strip()
        # 0.9.17: uma linha pode trazer varios timestamps
        # ([00:10][01:10] verso repetido). O parser antigo lia so
        # o primeiro e a repeticao nunca aparecia.
        stamps: list[int] = []
        rest = raw
        while True:
            m = _LRC_RE.match(rest)
            if not m:
                break
            frac = (m.group(3) or "0").ljust(3, "0")[:3]
            stamps.append(max(0, (int(m.group(1)) * 60
                                  + int(m.group(2))) * 1000
                              + int(frac) - offset_ms))
            rest = m.group(4).strip()
            if not rest.startswith("["):
                break
        if not stamps:
            continue
        # LRC aprimorado traz <mm:ss.xx> por palavra: fora com eles.
        rest = re.sub(r"<\d{1,3}:\d{2}(?:[.:]\d{1,3})?>", "", rest)
        text = clean_text(rest, 90)
        if text:
            lines.extend([ms, text] for ms in stamps)
    return normalize_lyric_lines(lines, limit)


def _lyrics_clean_name(text: str) -> str:
    """Remove sufixos que quebram o casamento no LRCLIB."""
    t = clean_text(text, 100)
    t = re.sub(r"\((?:[^)]*(?:ao vivo|live|remaster|feat\.?|ft\.?|vers[aã]o|ac[uú]stic)[^)]*)\)", "", t, flags=re.I)
    t = re.sub(r"\[(?:[^\]]*)\]", "", t)
    t = re.sub(r"\s[-–—]\s*(ao vivo|live|remaster.*|vers[aã]o.*)$", "", t, flags=re.I)
    t = re.sub(r"\s+(?:feat\.?|ft\.?|com)\s+.*$", "", t, flags=re.I)
    return clean_text(t, 100)


def fetch_synced_lyrics(title: str, artist: str = "", duration: int = 0) -> list[list[Any]]:
    """Linhas [ms, texto] do LRCLIB; [] se nao houver (sem erro).

    v0.7.6 (Joao 16/12: "ta so o titulo, quero tipo lyrics"): a faixa
    tocada costuma ser cover/versao completa (ex.: "Tempo Perdido" por
    Essencia Brasileira) e o LRCLIB nao tem letra pelo artista da
    versao (get 404) -- a letra sincronizada e a do artista ORIGINAL.
    Por isso artist pode vir vazio (busca so pelo titulo, fuzzy) e a
    duracao da faixa tocada desempata entre candidatas homonimas.
    Pontuacao normalizada sem acento; titulo tem que casar.
    """
    title, artist = _lyrics_clean_name(title), _lyrics_clean_name(artist)
    if not title or norm(artist) in {"radio online ao vivo", "desconhecido"}:
        return []
    cache_key = f"{norm(artist)}|{norm(title)}|{int(duration or 0) // 30}"
    if cache_key in _LYRICS_CACHE:
        return [list(ln) for ln in _LYRICS_CACHE[cache_key]]
    candidates: list[dict[str, Any]] = []
    seen_ids: set[Any] = set()

    def add(data: Any) -> None:
        items = data if isinstance(data, list) else [data]
        for item in items:
            if isinstance(item, dict) and item.get("id") not in seen_ids:
                seen_ids.add(item.get("id"))
                candidates.append(item)

    def exact_synced() -> bool:
        # v0.8.4: titulo/artista exatos nao bastam se a duracao nao
        # casa -- o LRCLIB tem versoes da mesma musica com intro
        # deslocada (ex.: "Lana" 172s x 182s, linhas 10s depois).
        # Com duracao conhecida, so para de buscar quando houver
        # candidata exata E com duracao perto da faixa tocada.
        for c in candidates:
            if not (c.get("syncedLyrics")
                    and norm(str(c.get("trackName") or "")) == norm(title)
                    and (not artist
                         or norm(str(c.get("artistName") or "")) == norm(artist))):
                continue
            cand_duration = float(c.get("duration") or 0)
            if not duration or not cand_duration \
                    or abs(cand_duration - duration) <= 3:
                return True
        return False

    if artist:
        try:
            add(http_json(qs("https://lrclib.net/api/get",
                             {"artist_name": artist, "track_name": title}), timeout=8))
        except Exception as exc:
            LAST_LYRICS["error"] = f"lrclib get: {type(exc).__name__}: {exc}"[:160]
    searches = []
    if artist:
        searches += [{"track_name": title, "artist_name": artist},
                     {"q": f"{title} {artist}"}]
    searches += [{"track_name": title}, {"q": title}]
    for params in searches:
        if exact_synced():
            break
        try:
            add(http_json(qs("https://lrclib.net/api/search", params), timeout=8))
        except Exception as exc:
            LAST_LYRICS["error"] = f"lrclib search: {type(exc).__name__}: {exc}"[:160]
    best: list[list[Any]] = []
    best_score = -1.0
    best_duration = 0.0
    for cand in candidates[:30]:
        lines = parse_lrc(str(cand.get("syncedLyrics") or ""))
        if len(lines) < 3:
            continue
        ct, ca = norm(str(cand.get("trackName") or "")), norm(str(cand.get("artistName") or ""))
        if ct == norm(title):
            title_score = 3.0
        elif ct and (ct in norm(title) or norm(title) in ct):
            title_score = 1.5
        else:
            continue  # sem casamento de titulo, e letra de outra musica
        score = title_score
        if artist:
            if ca == norm(artist):
                score += 3
            elif ca and (ca in norm(artist) or norm(artist) in ca):
                score += 1.5
        cand_duration = float(cand.get("duration") or 0)
        if duration and cand_duration:
            diff = abs(cand_duration - duration)
            # v0.7.9: duracao pesa mais -- entre letras homonimas, a
            # de duracao igual a da faixa tocada e a que sincroniza.
            score += 3.0 if diff <= 3 else 2.0 if diff <= 8 else 1.0 if diff <= 20 else -2.0 if diff > 45 else 0.0
        if score > best_score:
            best, best_score, best_duration = lines, score, cand_duration
    result = best if best_score >= 1.5 else []
    if result and duration and best_duration and abs(best_duration - duration) >= 2:
        # v0.7.9 (Joao 16/12: "letra meio atrasada" no cover dos
        # Smiths): cover/versao costuma ter andamento/intro um pouco
        # diferente do original (Smiths: cover 240s x original 244s);
        # sem ajuste a letra atrasa progressivamente (~1,8s no meio,
        # ~3,5s no fim). Escala os tempos pela razao de duracoes.
        # Tempo Perdido (302x302) e Cry (257x257): razao ~1, sem
        # mudanca. Fora de 0.97-1.03 nao escala: diferenca grande
        # e estrutura/intro outra (ex.: Evidencias 302x280), e
        # escalar pioraria em vez de corrigir o andamento.
        scale = duration / best_duration
        if 0.97 <= scale <= 1.03:
            result = normalize_lyric_lines(
                [[max(0, int(round(ms * scale))), text] for ms, text in result])
            LAST_LYRICS.update({"sync_scale": round(scale, 4),
                                "lyrics_duration": best_duration,
                                "track_duration": duration})
            log.info("LETRA escalada x%.4f (faixa %ss x letra %ss)",
                     scale, duration, best_duration)
    if result:
        _LYRICS_CACHE[cache_key] = [list(ln) for ln in result]
        # Diagnostico da escolha (modo Spotify nao escalava e ficava
        # null): duracao da letra x da faixa mostra offset de versao.
        LAST_LYRICS.update({
            "lyrics_duration": best_duration or None,
            "track_duration": duration or None,
            "sync_scale": (round(duration / best_duration, 4)
                           if duration and best_duration
                           and 0.97 <= duration / best_duration <= 1.03
                           and abs(best_duration - duration) >= 2 else 1.0)})
    return result


def _lyrics_query_combos(query: str, track_title: str) -> list[tuple[str, str]]:
    """(titulo, artista) provaveis derivados do pedido livre.

    Producao: o modelo manda so query ("Tempo Perdido Legiao Urbana"),
    sem title/artist -- sem derivar, a busca de letra so tentava o
    artista do cover e voltava vazia. Cortes em separadores e em cada
    fronteira de palavra; o corte cujo titulo casa com o da faixa
    tocada vem primeiro.
    """
    combos: list[tuple[str, str]] = []
    q = clean_text(query, 120)
    if not q:
        return combos
    parts = re.split(r"\s+[-\u2013\u2014]\s+|\s+(?:de|do|da|by)\s+", q, flags=re.I)
    if len(parts) >= 2:
        combos.append((parts[0], " ".join(parts[1:])))
        combos.append((parts[-1], " ".join(parts[:-1])))
    words = q.split()
    splits = [(" ".join(words[:k]), " ".join(words[k:]))
              for k in range(1, len(words))]
    tt = norm(_lyrics_clean_name(track_title))
    splits.sort(key=lambda c: 0 if norm(c[0]) == tt else
                1 if tt and (norm(c[0]) in tt or tt in norm(c[0])) else 2)
    combos.extend(splits)
    return combos


def fetch_lyrics_for(track: Track, wanted_title: str = "", wanted_artist: str = "",
                     query: str = "") -> list[list[Any]]:
    """Letra sincronizada por varias combinacoes, melhor primeiro.

    Cover de musica famosa usa a letra do original: tenta
    titulo+artista do pedido, titulo+artista da faixa, cortes do
    pedido livre e so o titulo (fuzzy), com a duracao desempatando.
    """
    if is_strange_track(track, query):
        # Remix/flip/dub muda a estrutura: letra sincronizada do
        # original ficaria fora do tempo. Titulo + animacao apenas.
        LAST_LYRICS["error"] = "remix_sem_letra_sincronizada"
        return []
    if track.preview:
        # v0.7.4: a previa Deezer de 30s NAO comeca no inicio da faixa
        # e a API nao informa o ponto de corte ("Evidencias" comeca
        # ~2:14, "Tempo Perdido" ~0:47). Sem alinhamento confiavel,
        # previa toca so com titulo + animacao. Excecao: faixa
        # inteira <=35s, previa = faixa toda.
        full = int(track.extra.get("full_duration") or 0)
        if not full or full > 35:
            LAST_LYRICS["error"] = "preview_sem_alinhamento: letra omitida"
            return []
    duration = int(track.duration or track.extra.get("full_duration") or 0)
    combos: list[tuple[str, str]] = []
    if wanted_title or wanted_artist:
        combos.append((wanted_title or track.title, wanted_artist))
    combos.append((track.title, track.artist))
    combos.extend(_lyrics_query_combos(query, track.title))
    combos.append((wanted_title or track.title, ""))
    combos.append((track.title, ""))
    seen: set[tuple[str, str]] = set()
    for title, artist in combos:
        key = (norm(_lyrics_clean_name(title)), norm(_lyrics_clean_name(artist)))
        if not key[0] or key in seen:
            continue
        seen.add(key)
        lines = fetch_synced_lyrics(title, artist, duration)
        if lines:
            return lines
    return []



def start_lyrics_fetch(play_id: str, track: Track, wanted_title: str = "",
                       wanted_artist: str = "", query: str = "") -> list[list[Any]]:
    """Busca a letra AGORA (antes de entregar o comando a placa).

    v0.7.0 buscava em thread e a placa podia baixar /lyrics antes
    de ficar pronta (espera de 6s no servico x timeout de 9s na
    placa, LRCLIB lento no Render = letra vazia). Agora o comando
    so sai com a letra pronta e as linhas vao embutidas nele.
    """
    LAST_LYRICS.update({"sync_scale": None, "lyrics_duration": None,
                        "track_duration": int(track.duration or 0) or None})
    try:
        lines = fetch_lyrics_for(track, wanted_title, wanted_artist, query)
    except Exception as exc:  # nunca derrubar o servico por letra
        log.warning("letra falhou (%s): %s", track.label, exc)
        lines = []
    with REGISTRY_LOCK:
        LYRICS_REGISTRY[play_id] = {"lines": lines, "expires": time.time() + 3600}
        for key in [k for k, v in LYRICS_REGISTRY.items() if v["expires"] < time.time()]:
            LYRICS_REGISTRY.pop(key, None)
    log.info("LETRA %s: %s linhas sincronizadas", track.label, len(lines))
    LAST_LYRICS.update({"track": track.label, "lines": len(lines),
                        "at": fmt_dt(),
                        "error": LAST_LYRICS.get("error") if not lines else None})
    return lines


def lyrics_for(play_id: str, wait_seconds: float = 6.0) -> list[list[Any]]:
    """Espera a busca terminar (a placa chama 1x, antes de tocar)."""
    deadline = time.time() + wait_seconds
    while True:
        with REGISTRY_LOCK:
            item = LYRICS_REGISTRY.get(play_id)
            lines = None if not item else item.get("lines")
        if lines is not None or time.time() >= deadline:
            return lines or []
        time.sleep(0.2)


# Comando pendente para a placa buscar sozinha (polling em /device/next).
# Provado ao vivo (2026-12-15): o modelo anuncia a música mas nunca chama
# self.music.play_url, mesmo com ordem imperativa e revínculo do aparelho.
# Então o modelo sai do caminho: play_music só registra o comando aqui e
# anuncia; o firmware consulta /device/next quando está idle e toca.
PENDING_COMMAND: dict[str, Any] | None = None
# 600 s (era 120): em 2026-12-15 a placa ficou "escutando" apos o anuncio
# dos Smiths, os retries de polling nao entregaram o comando e o TTL de
# 120 s venceu antes de o BOOT voltar ao relogio -- nao tocou nada.
PENDING_TTL_SECONDS = 600


def set_pending_command(command: dict[str, Any]) -> None:
    global PENDING_COMMAND
    with REGISTRY_LOCK:
        PENDING_COMMAND = {**command, "expires": time.time() + PENDING_TTL_SECONDS}


def take_pending_command() -> dict[str, Any] | None:
    """Entrega o comando uma única vez (consome ao entregar)."""
    global PENDING_COMMAND
    with REGISTRY_LOCK:
        command, PENDING_COMMAND = PENDING_COMMAND, None
    if not command or command["expires"] < time.time():
        return None
    command.pop("expires", None)
    return command


# --------------------------------------------------------------------------- lembretes/alarmes
REMINDERS_LOCK = threading.Lock()
REMINDER_MAX_DAYS = 7
REMINDER_LATE_GRACE_SECONDS = 24 * 3600


def _load_reminders() -> list[dict[str, Any]]:
    try:
        data = json.loads(REMINDERS_FILE.read_text(encoding="utf-8"))
        return data if isinstance(data, list) else []
    except Exception:
        return []


def _save_reminders(reminders: list[dict[str, Any]]) -> None:
    try:
        REMINDERS_FILE.parent.mkdir(parents=True, exist_ok=True)
        tmp = REMINDERS_FILE.with_suffix(".tmp")
        tmp.write_text(json.dumps(reminders, ensure_ascii=False), encoding="utf-8")
        tmp.replace(REMINDERS_FILE)
    except Exception as exc:  # noqa: BLE001 - lembrete em memoria ainda vale nesta instancia
        log.warning("nao consegui salvar lembretes em %s: %s", REMINDERS_FILE, exc)


def _pending_reminders(reminders: list[dict[str, Any]]) -> list[dict[str, Any]]:
    return sorted((r for r in reminders if r.get("status") == "pending"),
                  key=lambda r: float(r.get("due_at") or 0))


def _fmt_reminder_when(due_at: float, now_ts: float | None = None) -> str:
    due = datetime.fromtimestamp(due_at, TZ)
    today = datetime.fromtimestamp(now_ts or time.time(), TZ).date()
    if due.date() == today:
        return f"hoje às {due.strftime('%H:%M')}"
    if due.date() == today + timedelta(days=1):
        return f"amanhã às {due.strftime('%H:%M')}"
    return due.strftime("%d/%m às %H:%M")


def _beep_wav(path: Path) -> Path:
    """Bipe triplo gerado localmente (fallback se o TTS falhar)."""
    path.parent.mkdir(parents=True, exist_ok=True)
    rate = 24000
    frames = bytearray()
    for beep in range(3):
        for i in range(int(rate * 0.35)):
            fade = min(1.0, i / 800, (rate * 0.35 - i) / 800)
            sample = int(12000 * fade * math.sin(2 * math.pi * 880 * i / rate))
            frames += struct.pack("<h", sample)
        frames += b"\x00\x00" * int(rate * 0.18)
    with wave.open(str(path), "wb") as wav:
        wav.setnchannels(1)
        wav.setsampwidth(2)
        wav.setframerate(rate)
        wav.writeframes(bytes(frames))
    return path


def synthesize_reminder_audio(reminder: dict[str, Any]) -> str:
    """Voz em portugues do lembrete; bipe se o TTS falhar.

    Endpoint publico do Google Tradutor (o mesmo que a lib gTTS usa), chamado
    direto com timeout curto: a lib gTTS faz retries longos em 429 e travaria
    a resposta da tool. Sem dependencia nova no requirements.
    """
    REMINDER_AUDIO_DIR.mkdir(parents=True, exist_ok=True)
    text = str(reminder.get("text") or "lembrete")
    spoken = f"Lembrete! {text}. Repito: {text}."
    mp3_path = REMINDER_AUDIO_DIR / f"reminder-{reminder['id']}.mp3"
    try:
        chunks, current = [], ""
        for word in spoken.split():
            if len(current) + len(word) + 1 > 160 and current:
                chunks.append(current)
                current = word
            else:
                current = f"{current} {word}".strip()
        if current:
            chunks.append(current)
        audio = b""
        for chunk in chunks:
            url = ("https://translate.google.com/translate_tts?ie=UTF-8&tl=pt-BR&client=tw-ob&q="
                   + urllib.parse.quote(chunk))
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=10) as resp:
                audio += resp.read()
        if len(audio) < 1000 or not audio.startswith(b"\xff"):
            raise RuntimeError("audio TTS invalido")
        mp3_path.write_bytes(audio)
        return str(mp3_path)
    except Exception as exc:  # noqa: BLE001
        log.warning("TTS do lembrete falhou (%s); usando bipe", exc)
        return str(_beep_wav(REMINDER_AUDIO_DIR / f"reminder-{reminder['id']}.wav"))

def parse_reminder_due(args: dict[str, Any], now_ts: float | None = None) -> float:
    now_ts = now_ts or time.time()
    minutes = args.get("minutes", args.get("in_minutes", args.get("delay_minutes")))
    if minutes not in (None, ""):
        try:
            value = float(str(minutes).replace(",", "."))
        except ValueError:
            raise ValueError("não entendi em quantos minutos")
        if value <= 0:
            raise ValueError("o lembrete precisa ser para daqui a pelo menos 1 minuto")
        if value > REMINDER_MAX_DAYS * 24 * 60:
            raise ValueError(f"só consigo guardar lembrete de até {REMINDER_MAX_DAYS} dias")
        return now_ts + value * 60
    raw_time = str(args.get("time") or args.get("at_time") or args.get("horario") or "").strip()
    match = re.fullmatch(r"(\d{1,2})[:h](\d{2})?", raw_time)
    if not match:
        raise ValueError("me diga daqui a quantos minutos ou o horário, por exemplo 18:30")
    hour, minute = int(match.group(1)), int(match.group(2) or 0)
    if hour > 23 or minute > 59:
        raise ValueError("horário inválido")
    now = datetime.fromtimestamp(now_ts, TZ)
    due = now.replace(hour=hour, minute=minute, second=0, microsecond=0)
    tomorrow = bool(args.get("tomorrow")) or norm(str(args.get("day") or "")) in {"amanha", "tomorrow"}
    if tomorrow:
        due += timedelta(days=1)
    elif due.timestamp() <= now_ts:
        due += timedelta(days=1)  # horario que ja passou hoje = amanha
    return due.timestamp()


def set_reminder(args: dict[str, Any], now_ts: float | None = None) -> dict[str, Any]:
    now_ts = now_ts or time.time()
    text = clean_text(str(args.get("text") or args.get("message") or ""), 200).strip(" .")
    if not text:
        return text_result("Me diga o que eu devo te lembrar.", error=True)
    try:
        due_at = parse_reminder_due(args, now_ts)
    except ValueError as exc:
        return text_result(f"Não consegui marcar: {exc}.", error=True)
    reminder = {"id": uuid.uuid4().hex[:8], "text": text, "due_at": due_at,
                "created_at": now_ts, "status": "pending", "audio_path": ""}
    reminder["audio_path"] = synthesize_reminder_audio(reminder)
    with REMINDERS_LOCK:
        reminders = [r for r in _load_reminders()
                     if r.get("status") == "pending" or float(r.get("due_at") or 0) > now_ts - 86400]
        reminders.append(reminder)
        _save_reminders(reminders)
    when = _fmt_reminder_when(due_at, now_ts)
    log.info("lembrete marcado id=%s para %s texto=%s", reminder["id"], when, text)
    return text_result(
        f"Pronto, vou te lembrar {when}: {text}. "
        "Se o serviço reiniciar antes, o lembrete pode se perder.",
        {"reminder": {k: reminder[k] for k in ("id", "text", "due_at")}})


def list_reminders(now_ts: float | None = None) -> dict[str, Any]:
    now_ts = now_ts or time.time()
    with REMINDERS_LOCK:
        pending = _pending_reminders(_load_reminders())
    if not pending:
        return text_result("Você não tem nenhum lembrete marcado.", {"reminders": []})
    lines = ["Seus lembretes:"]
    for r in pending:
        lines.append(f"- {_fmt_reminder_when(float(r['due_at']), now_ts)}: {r['text']} (código {r['id']})")
    return text_result("\n".join(lines),
                       {"reminders": [{k: r.get(k) for k in ("id", "text", "due_at")} for r in pending]})


def cancel_reminder(args: dict[str, Any], now_ts: float | None = None) -> dict[str, Any]:
    now_ts = now_ts or time.time()
    wanted_id = str(args.get("id") or "").strip()
    wanted_text = norm(str(args.get("text") or args.get("query") or ""))
    with REMINDERS_LOCK:
        reminders = _load_reminders()
        pending = _pending_reminders(reminders)
        if not pending:
            return text_result("Você não tem nenhum lembrete para cancelar.")
        if wanted_id:
            matches = [r for r in pending if r.get("id") == wanted_id]
        elif wanted_text:
            matches = [r for r in pending if wanted_text in norm(str(r.get("text") or ""))]
        else:
            matches = pending[:1]  # sem especificar: cancela o proximo
        if not matches:
            return text_result("Não achei esse lembrete. Peça para eu listar os lembretes.")
        if len(matches) > 1:
            options = "; ".join(f"{r['text']} ({_fmt_reminder_when(float(r['due_at']), now_ts)}, código {r['id']})"
                                 for r in matches)
            return text_result(f"Achei mais de um lembrete parecido: {options}. Qual deles eu cancelo?")
        target = matches[0]
        for r in reminders:
            if r.get("id") == target.get("id"):
                r["status"] = "cancelled"
        _save_reminders(reminders)
    log.info("lembrete cancelado id=%s texto=%s", target.get("id"), target.get("text"))
    return text_result(f"Cancelei o lembrete: {target.get('text')}.")


def take_due_reminder_command(now_ts: float | None = None) -> dict[str, Any] | None:
    """Lembrete vencido vira comando de audio falado para a placa (1x)."""
    now_ts = now_ts or time.time()
    with REMINDERS_LOCK:
        reminders = _load_reminders()
        due = [r for r in _pending_reminders(reminders) if float(r.get("due_at") or 0) <= now_ts]
        if not due:
            return None
        reminder = due[0]
        reminder["status"] = "delivered" if now_ts - float(reminder["due_at"]) <= REMINDER_LATE_GRACE_SECONDS else "expired"
        _save_reminders(reminders)
        if reminder["status"] == "expired":
            log.warning("lembrete expirado sem entrega id=%s texto=%s", reminder.get("id"), reminder.get("text"))
            return None
    audio_path = str(reminder.get("audio_path") or "")
    if not audio_path or not Path(audio_path).exists():
        audio_path = synthesize_reminder_audio(reminder)
    track = Track(title=f"Lembrete: {reminder.get('text')}", artist="", url=audio_path,
                  source="Lembrete falado", mime_type="audio/mpeg" if audio_path.endswith(".mp3") else "audio/wav")
    play_id = register_play(track, fallbacks)
    log.info("LEMBRETE VENCIDO entregue a placa id=%s texto=%s", reminder.get("id"), reminder.get("text"))
    return {"action": "play", "id": play_id, "url": f"{PUBLIC_BASE_URL}/play/{play_id}",
            "title": clean_text(track.title, 60), "format": "opus"}



def track_format(track: Track) -> str:
    # v0.5.0: o servico transcodifica tudo para Ogg-Opus mono 24 kHz e a
    # placa toca pelo NotifyPlayer oficial (mesmo caminho da voz/notificacao).
    # O decoder MP3 proprio (v3/v4) baixava a musica mas nao saia som.
    return "opus"


def ffmpeg_exe() -> str | None:
    """ffmpeg do sistema ou o binario embutido do imageio-ffmpeg (Render)."""
    found = shutil.which("ffmpeg")
    if found:
        return found
    try:
        import imageio_ffmpeg
        return imageio_ffmpeg.get_ffmpeg_exe()
    except Exception:  # noqa: BLE001
        return None


def score_track(track: Track, query: str, title: str = "", artist: str = "") -> float:
    q, t, a = norm(query), norm(track.title), norm(track.artist)
    wanted_title, wanted_artist = norm(title), norm(artist)
    score = 0.0
    if wanted_title and t == wanted_title:
        score += 80
    elif wanted_title and wanted_title in t:
        score += 45
    if wanted_artist and a == wanted_artist:
        score += 60
    elif wanted_artist and wanted_artist in a:
        score += 35
    if q:
        if q == f"{t} {a}" or q == f"{a} {t}":
            score += 100
        if t and t in q:
            score += 55
        if a and a in q:
            score += 40
        q_words = set(q.split())
        score += 8 * len(q_words & set(t.split()))
        score += 6 * len(q_words & set(a.split()))
    # v0.7.13: cover fiel e aceitavel (penalidade leve); remix
    # estranho e guia/karaoke sao fortemente penalizados.
    if is_strange_track(track, query):
        score -= 180
    if is_bad_track(track, query):
        score -= 200
    if _has_marker(track.title, ("cover",)) and not _has_marker(query, ("cover",)):
        score -= 20
    if not track.preview:
        score += 25
    if track.source == "Arquivos próprios":
        score += 15
    return score


def own_music(query: str = "") -> list[Track]:
    tracks: list[Track] = []
    if not MUSIC_DIR.exists():
        return tracks
    exts = {".mp3": "audio/mpeg", ".ogg": "audio/ogg", ".opus": "audio/opus", ".m4a": "audio/mp4", ".wav": "audio/wav"}
    for path in sorted(MUSIC_DIR.rglob("*")):
        if path.is_file() and path.suffix.lower() in exts:
            stem = path.stem.replace("_", " ").strip()
            artist, title = ("", stem)
            if " - " in stem:
                artist, title = [x.strip() for x in stem.split(" - ", 1)]
            rel = path.relative_to(MUSIC_DIR).as_posix()
            tracks.append(Track(title=title, artist=artist, url="own://" + urllib.parse.quote(rel),
                                source="Arquivos próprios", mime_type=exts[path.suffix.lower()],
                                license="arquivo do usuário"))
    if query:
        tracks = [t for t in tracks if score_track(t, query) > 25]
    return tracks


def audius_search(query: str, limit: int = 8) -> list[Track]:
    url = qs("https://api.audius.co/v1/tracks/search", {"query": query, "limit": limit, "app_name": AUDIUS_APP_NAME})
    data = http_json(url, timeout=7)
    out = []
    for item in data.get("data", []):
        tid = item.get("id")
        if not tid:
            continue
        year = None
        if item.get("release_date"):
            try:
                year = int(str(item["release_date"])[:4])
            except ValueError:
                pass
        out.append(Track(
            title=item.get("title") or "Sem título",
            artist=(item.get("user") or {}).get("name") or "",
            url=qs(f"https://api.audius.co/v1/tracks/{tid}/stream", {"app_name": AUDIUS_APP_NAME}),
            source="Audius", duration=item.get("duration"), year=year,
            genre=item.get("genre") or "", license="catálogo Audius (artista independente)",
            page_url="https://audius.co" + item.get("permalink", "") if item.get("permalink") else "",
        ))
    return out


def audius_trending(genre: str = "", limit: int = 25) -> list[Track]:
    params: dict[str, Any] = {"limit": limit, "app_name": AUDIUS_APP_NAME, "time": "week"}
    if genre:
        params["genre"] = genre
    data = http_json(qs("https://api.audius.co/v1/tracks/trending", params))
    out = []
    for item in data.get("data", []):
        if item.get("id"):
            out.append(Track(title=item.get("title") or "Sem título",
                             artist=(item.get("user") or {}).get("name") or "",
                             url=qs(f"https://api.audius.co/v1/tracks/{item['id']}/stream", {"app_name": AUDIUS_APP_NAME}),
                             source="Audius (em alta)", duration=item.get("duration"),
                             genre=item.get("genre") or "", license="catálogo Audius"))
    return out


def jamendo_search(query: str = "", tags: str = "", limit: int = 8, order: str = "relevance") -> list[Track]:
    if not JAMENDO_CLIENT_ID:
        return []
    params = {"client_id": JAMENDO_CLIENT_ID, "format": "json", "limit": limit,
              "audioformat": "mp31", "order": order, "include": "musicinfo"}
    if query:
        params["search"] = query
    if tags:
        params["tags"] = tags
    data = http_json(qs("https://api.jamendo.com/v3.0/tracks/", params))
    out = []
    for item in data.get("results", []):
        if not item.get("audio"):
            continue
        info = item.get("musicinfo") or {}
        out.append(Track(title=item.get("name") or "Sem título", artist=item.get("artist_name") or "",
                         url=item["audio"], source="Jamendo", duration=item.get("duration"),
                         year=int(str(item.get("releasedate", ""))[:4]) if str(item.get("releasedate", ""))[:4].isdigit() else None,
                         genre=", ".join((info.get("tags") or {}).get("genres", [])[:3]),
                         license=item.get("license_ccurl") or "licença Jamendo/CC da faixa",
                         page_url=item.get("shareurl") or ""))
    return out


IA_COLLECTIONS = "collection:(etree OR netlabels OR audio_music OR georgeblood OR 78rpm)"


def archive_search(query: str, limit: int = 5) -> list[Track]:
    # Busca restrita a coleções abertas/licenciadas; não é um atalho para uploads piratas quaisquer.
    safe = re.sub(r"[^\w\sÀ-ÿ'-]", " ", query).strip()
    if not safe:
        return []
    q = f'({safe}) AND mediatype:audio AND {IA_COLLECTIONS}'
    url = qs("https://archive.org/advancedsearch.php", {
        "q": q, "fl[]": ["identifier", "title", "creator", "date", "licenseurl", "collection"],
        "rows": limit, "page": 1, "output": "json", "sort[]": "downloads desc"})
    docs = http_json(url).get("response", {}).get("docs", [])
    out: list[Track] = []
    for doc in docs[:limit]:
        ident = doc.get("identifier")
        if not ident:
            continue
        try:
            meta = http_json(f"https://archive.org/metadata/{urllib.parse.quote(ident)}", timeout=5)
        except Exception:
            continue
        files = [f for f in meta.get("files", []) if str(f.get("name", "")).lower().endswith((".mp3", ".ogg"))]
        if not files:
            continue
        # prefere MP3 menor/compatível; evita arquivos gigantes quando há alternativa
        files.sort(key=lambda f: (0 if f["name"].lower().endswith(".mp3") else 1, int(f.get("size") or 10**12)))
        f = files[0]
        creator = doc.get("creator") or ""
        if isinstance(creator, list):
            creator = ", ".join(creator)
        year = int(str(doc.get("date", ""))[:4]) if str(doc.get("date", ""))[:4].isdigit() else None
        out.append(Track(
            title=clean_text(f.get("title") or doc.get("title") or ident, 120),
            artist=clean_text(str(creator), 100),
            url=f"https://archive.org/download/{urllib.parse.quote(ident)}/{urllib.parse.quote(f['name'])}",
            source="Internet Archive", mime_type="audio/mpeg" if f["name"].lower().endswith(".mp3") else "audio/ogg",
            duration=int(float(f["length"])) if str(f.get("length", "")).replace(".", "", 1).isdigit() else None,
            year=year, license=doc.get("licenseurl") or "coleção aberta do Internet Archive",
            page_url=f"https://archive.org/details/{ident}"))
    return out


def deezer_preview_search(query: str, limit: int = 5) -> list[Track]:
    data = http_json(qs("https://api.deezer.com/search", {"q": query, "limit": limit}))
    out = []
    for item in data.get("data", []):
        if not item.get("preview"):
            continue
        out.append(Track(title=item.get("title") or "Sem título",
                         artist=(item.get("artist") or {}).get("name") or "",
                         url=item["preview"], source="Deezer (preview oficial de 30s)",
                         duration=30, license="preview oficial; não é a música completa",
                         page_url=item.get("link") or "", preview=True,
                         extra={"full_duration": item.get("duration")}))
    return out


def deezer_chart(limit: int = 25) -> list[Track]:
    data = http_json(qs("https://api.deezer.com/chart/0/tracks", {"limit": limit}))
    out = []
    for item in data.get("data", []):
        if item.get("preview"):
            out.append(Track(title=item.get("title") or "Sem título",
                             artist=(item.get("artist") or {}).get("name") or "",
                             url=item["preview"], source="Deezer Chart (preview oficial de 30s)",
                             duration=30, license="preview oficial; não é a música completa",
                             page_url=item.get("link") or "", preview=True,
                             extra={"full_duration": item.get("duration")}))
    return out


def collect_jobs(jobs, timeout: int = 25) -> list[Track]:
    """Roda fontes em paralelo; fonte lenta/quebrada não derruba a busca."""
    out: list[Track] = []
    if not jobs:
        return out
    pool = concurrent.futures.ThreadPoolExecutor(max_workers=min(16, len(jobs)))
    futures = [pool.submit(j) for j in jobs]
    try:
        for fut in concurrent.futures.as_completed(futures, timeout=timeout):
            try:
                out.extend(fut.result())
            except Exception as exc:  # noqa: BLE001
                log.warning("fonte de musica falhou: %s", exc)
    except concurrent.futures.TimeoutError:
        log.warning("fonte de musica estourou %ss; usando o que chegou", timeout)
    finally:
        pool.shutdown(wait=False, cancel_futures=True)
    return out


def is_full_song(track: Track) -> bool:
    """Completa de verdade: sem preview e duração de música (não clipe/mix gigante)."""
    if track.preview:
        return False
    if track.duration is None:
        return True
    return 60 <= track.duration <= 900


def openverse_search(query: str, limit: int = 10) -> list[Track]:
    """Openverse (WordPress) sem chave: devolve faixas completas CC, muito Jamendo.

    É o caminho para Jamendo completo sem JAMENDO_CLIENT_ID. Filtra só
    música com duração de faixa (60s-15min), fora pronúncia/efeito sonoro.
    """
    if not query.strip():
        return []
    data = http_json(qs("https://api.openverse.org/v1/audio/", {
        "q": query, "page_size": limit, "categories": "music",
        "filter_dead": "false"}), timeout=8)
    out = []
    for item in data.get("results", []):
        url = item.get("url") or ""
        duration_ms = item.get("duration") or 0
        duration = int(duration_ms / 1000) if duration_ms else None
        if not url.startswith("https://") or not duration or not (60 <= duration <= 900):
            continue
        if item.get("source") not in {"jamendo", "soundcloud", "wikimedia_audio", "ccmixter"}:
            continue
        out.append(Track(title=item.get("title") or "Sem título",
                         artist=item.get("creator") or "", url=url,
                         source=f"Openverse/{item.get('source')}", duration=duration,
                         genre=", ".join(t.get("name", "") for t in (item.get("tags") or [])[:3]),
                         license=f"CC {item.get('license', '')} {item.get('license_version', '')}".strip(),
                         page_url=item.get("foreign_landing_url") or ""))
    return out


# v0.7.12 (Joao 16/12: Kamaitachi brasileiro nao achava e tocava
# cantor gringo): o pedido falado vem com descritor ("Chamas, do
# cantor brasileiro Kamaitachi"). As palavras "cantor brasileiro"
# derrubavam a cobertura do metadado canonico (<0.6), poluiam a
# busca nas fontes ("Cantor Pitanga" ganhava ponto) e, sem titulo/
# artista conhecidos, qualquer faixa completa sem relacao vencia a
# previa oficial do artista certo. Descritor sai da busca; titulo e
# artista explicitos sao extraidos do padrao falado.
_DESCRIPTOR_RE = re.compile(
    r"\b(?:do|da|de)?\s*(?:cantor|cantora|artista|banda|grupo|duo)\s+"
    r"(?:brasileiro|brasileira|brasileiros|brasileiras)\b"
    r"|\b(?:cantor|cantora|artista)\s+(?:brasileiro|brasileira)\b"
    r"|\b(?:brasileiro|brasileira)\b", re.I)


def strip_descriptors(query: str) -> str:
    cleaned = _DESCRIPTOR_RE.sub(" ", query or "")
    cleaned = re.sub(r"\s+", " ", cleaned).strip(" ,.-")
    return cleaned or (query or "").strip()


def parse_specific_query(query: str) -> tuple[str, str]:
    """(titulo, artista) do padrao falado; ('', artista) se so artista."""
    q = clean_text(query or "", 160).strip(" .")
    m = re.match(r"^(?:toca|tocar|poe|coloca|quero ouvir|quero)\s+(.+)$", q, re.I)
    if m:
        q = m.group(1).strip()
    # "uma musica do Kamaitachi" / "musica da Legiao Urbana"
    m = re.match(r"^(?:uma\s+)?(?:musica|música|cancao|canção)\s+"
                 r"(?:do|da|de|dos|das)\s+(?:cantor\s+|cantora\s+|artista\s+|banda\s+)?"
                 r"(?:brasileiro\s+|brasileira\s+)?(.+)$", q, re.I)
    if m:
        return "", strip_descriptors(m.group(1))
    # "Chamas do cantor brasileiro Kamaitachi" /
    # "Lucidez cantor brasileiro Kamaitachi"
    m = re.match(r"^(.+?)\s+(?:do|da|de)\s+(?:cantor|cantora|artista|banda)\s+"
                 r"(?:brasileiro\s+|brasileira\s+)?(.+)$", q, re.I)
    if not m:
        m = re.match(r"^(.+?)\s+(?:cantor|cantora|artista)\s+"
                     r"(?:brasileiro|brasileira)\s+(.+)$", q, re.I)
    if m:
        return strip_descriptors(m.group(1)), strip_descriptors(m.group(2))
    return "", ""


def _tokens(text: str) -> set[str]:
    return set(norm(text).split())


def _name_match(wanted: str, actual: str) -> bool:
    """Casa por palavras inteiras (subconjunto), nunca por pedaco:
    "Lucid" nao casa "Lucidez"; "Chamas" casa "Chamas Da Vida"."""
    w, a = _tokens(wanted), _tokens(actual)
    return bool(w and a and (w <= a or a <= w))


_CANONICAL_CACHE: dict[str, dict[str, Any]] = {}


def canonical_metadata(query: str) -> dict[str, Any]:
    """Titulo/artista/duracao da gravacao ORIGINAL (metadado iTunes).

    v0.7.9 (Joao 16/12: "so esta achando cover dos Smiths"): em
    producao o modelo manda so query, sem title/artist -- sem saber
    quem e o artista original, o ranking nao distinguia gravacao
    original de cover e o anuncio nem sempre avisava. So metadado
    (busca publica); o audio continua vindo das fontes legais.
    Valida que titulo+artista casam com as palavras do pedido.
    """
    query = strip_descriptors(query)
    key = norm(query)
    if not key:
        return {}
    if key in _CANONICAL_CACHE:
        return dict(_CANONICAL_CACHE[key])
    result: dict[str, Any] = {}
    try:
        data = http_json(qs("https://itunes.apple.com/search",
                            {"term": query, "media": "music", "limit": 8,
                             "country": "BR"}),
                         timeout=8)
        q_words = {w for w in key.split() if len(w) > 2}
        best, best_cov = None, 0.0
        for item in data.get("results", []):
            t, a = item.get("trackName") or "", item.get("artistName") or ""
            if not t or not a or "live" in norm(t) and "live" not in key:
                continue
            words = {w for w in norm(f"{t} {a}").split() if len(w) > 2}
            cov = len(q_words & words) / max(1, len(q_words))
            if cov > best_cov:
                best, best_cov = item, cov
        if best is not None and best_cov >= 0.6:
            result = {"title": best.get("trackName") or "",
                      "artist": best.get("artistName") or "",
                      "genre": best.get("primaryGenreName") or "",
                      "duration": int(round((best.get("trackTimeMillis") or 0) / 1000))}
    except Exception as exc:  # noqa: BLE001 - metadado e bonus, nao trava
        log.warning("canonical_metadata falhou: %s", exc)
    _CANONICAL_CACHE[key] = dict(result)
    return result


def search_all(query: str, title: str = "", artist: str = "", limit: int = 8,
               allow_preview: bool = True) -> list[Track]:
    # v0.7.4: varias variantes por fonte. Busca so "titulo artista"
    # perdia versoes completas que aparecem buscando so o titulo
    # (ex.: "Tempo Perdido" completa no Audius) ou so o artista.
    # v0.7.12: descritor fora da busca e titulo/artista do padrao
    # falado antes do metadado (artista explicito do Joao manda).
    parsed_title, parsed_artist = parse_specific_query(query)
    query = strip_descriptors(query)
    title = title or parsed_title
    artist = artist or parsed_artist
    canonical = canonical_metadata(query)
    # Titulo curto falado ("Chamas") vira o canonico completo
    # ("Chamas Da Vida") quando um contem o outro por palavras.
    if canonical.get("title") and (not title
                                   or _name_match(title, canonical["title"])) \
            and (not artist or not canonical.get("artist")
                 or _name_match(artist, canonical["artist"])):
        title = canonical["title"]
    if canonical.get("artist") and not artist:
        artist = canonical["artist"]
    # Pedido so pelo artista ("Kamaitachi"): o canonico devolve
    # a faixa mais famosa dele; isso nao vira titulo pedido,
    # senao cover homonimo de "Lana" passaria como a musica.
    if artist and norm(query) == norm(artist) and not parsed_title:
        title = ""
    variants = []
    for v in (query, title, f"{artist} {title}".strip(), f"{title} {artist}".strip()):
        v = clean_text(v, 120)
        if v and norm(v) not in {norm(x) for x in variants}:
            variants.append(v)
    # v0.7.5 (producao 16/12 00:25): o modelo muitas vezes manda SO
    # query ("Tempo Perdido Legiao Urbana"), sem title/artist. Audius
    # com titulo+artista retorna vazio; so o titulo acha a completa.
    # Deriva titulos provaveis removendo palavras finais (artista) e
    # cortando em separadores ("titulo - artista", "titulo de artista").
    if not title:
        base = re.split(r"\s+[-–—]\s+|\s+(?:de|do|da|by)\s+", query, flags=re.I)[0]
        words = base.split()
        derived = [base] + [" ".join(words[:k]) for k in range(len(words)-1, 0, -1)]
        for v in derived:
            v = clean_text(v, 120)
            if v and len(v) > 2 and norm(v) not in {norm(x) for x in variants}:
                variants.append(v)
    jobs = [lambda: own_music(query)]
    for v in variants[:6]:
        jobs.append(lambda v=v: audius_search(v, 10))
    for v in variants[:4]:
        jobs.append(lambda v=v: openverse_search(v, 10))
    jobs.append(lambda: jamendo_search(query, limit=10))
    if title:
        jobs.append(lambda: jamendo_search(title, limit=10))
    jobs.append(lambda: archive_search(query, 4))
    if title:
        jobs.append(lambda: archive_search(title, 4))
    if allow_preview:
        jobs.append(lambda: deezer_preview_search(query, 5))
        if title and artist:
            jobs.append(lambda: deezer_preview_search(f"{title} {artist}", 5))
        if artist and not title:
            jobs.append(lambda: deezer_preview_search(artist, 8))
    tracks = collect_jobs(jobs, timeout=18)
    seen: set[tuple[str, str, bool]] = set()
    ranked = []
    for track in tracks:
        track.score = score_track(track, query, title, artist)
        key = (norm(track.title), norm(track.artist), track.preview)
        if key in seen:
            continue
        seen.add(key)
        ranked.append(track)

    # v0.7.12 trava de relevancia: pedido especifico com titulo e/ou
    # artista conhecidos NUNCA cai em faixa sem relacao (Kamaitachi
    # virava "Run Lab Dub -- Alrucini" completa e vencia a previa
    # oficial do Kamaitachi). Passa quem e do artista pedido, quem
    # tem o titulo pedido (cover/versao) ou cita o artista no titulo.
    if title or artist:
        def relevant(t: Track) -> bool:
            artist_match = bool(artist and _name_match(artist, t.artist))
            title_match = bool(title and _name_match(title, t.title))
            # Citar o artista no titulo so conta junto de alguma
            # palavra do titulo pedido -- senao "Kamaitachi" do
            # Sepultura passaria num pedido de Chamas do Kamaitachi.
            cites_artist = bool(artist and _tokens(artist) <= _tokens(t.title)
                                and (_tokens(title) & _tokens(t.title)
                                     if title else "cover" in norm(t.title)))
            if title and artist:
                return artist_match or title_match or cites_artist
            return artist_match or cites_artist if artist else title_match
        gated = [t for t in ranked if relevant(t)]
        if len(gated) != len(ranked):
            log.info("trava de relevancia: %s/%s faixas de %r ficaram",
                     len(gated), len(ranked), query)
        ranked = gated

    # Ranking v0.7.13 (Joao: "so musicas estranhas remix"): ordem
    # 0 original completa, 1 cover FIEL completa, 2 previa oficial
    # do artista certo, 3 remix estranho/homonima completa (so se
    # nao houver nada acima), 4 outra completa, 5 guia/karaoke.
    # Cover fiel = titulo casa E (cita o artista original, se diz
    # cover, ou duracao perto da original). Homonima de mesmo titulo
    # com duracao longe e sem citacao e outra musica: cai p/ tier 3,
    # atras da previa oficial (Girassol do IVYSON virava upload
    # qualquer de mesmo nome).
    q, wanted_title, wanted_artist = norm(query), norm(title), norm(artist)
    # Referencia de duracao da faixa original (previa Deezer do
    # artista certo ou metadado canonico).
    ref_duration = next((int(t.extra.get("full_duration") or 0) for t in ranked
                         if t.preview and t.extra.get("full_duration")
                         and (not artist or _name_match(artist, t.artist))), 0) \
        or int(canonical.get("duration") or 0)
    def faithful_cover(t: Track) -> bool:
        tt = norm(t.title)
        if wanted_artist and wanted_artist in tt:
            return True
        if _has_marker(t.title, ("cover", "versao", "acoustic", "acustico")):
            return True
        if ref_duration and t.duration:
            # Titulo de uma palavra so ("Girassol") tem homonima
            # demais: sem citacao/rotulo cover, so duracao quase
            # identica prova que e a mesma musica.
            tol = 8 if len(wanted_title.split()) <= 1 else max(20, ref_duration * 0.10)
            return abs(t.duration - ref_duration) <= tol
        return len(wanted_title.split()) > 1  # sem referencia, idem
    def tier(t: Track) -> int:
        tt, aa = norm(t.title), norm(t.artist)
        title_exact = bool(wanted_title and (tt == wanted_title
                           or tt.startswith(wanted_title + " (")
                           or tt.startswith(wanted_title + " -")
                           or tt.endswith(" - " + wanted_title)
                           or (" - " + wanted_title + " (") in tt
                           or (tt.startswith(wanted_title + " ") and any(
                               w in tt for w in ("cover", "versao",
                                                  "remaster", "ao vivo", "live")))
                           or (wanted_title in tt and any(
                               w in tt for w in ("cover", "versao")))))
        title_match = title_exact or bool((wanted_title and wanted_title in tt)
                           or (tt and len(tt) > 3 and tt in q))
        artist_known = bool(wanted_artist or (aa and aa in q))
        artist_match = bool((wanted_artist and (aa == wanted_artist or wanted_artist in aa))
                            or (aa and aa in q))
        bad = is_bad_track(t, query)
        strange = is_strange_track(t, query)
        strong = title_match and (artist_match or not artist_known) and not bad
        if bad:
            return 5
        # Original completa (campo artista, nao citacao no titulo).
        if is_full_song(t) and title_match and artist_match and not strange:
            return 0
        if is_full_song(t) and strong and not wanted_artist and not strange:
            return 0
        # Cover fiel completa antes da previa oficial.
        if is_full_song(t) and title_match and not strange and faithful_cover(t):
            return 1
        # Previa oficial do artista certo antes de remix/homonima;
        # previa de remix fica atras ate da homonima completa.
        if t.preview and strange:
            return 4
        if t.preview and strong:
            return 2
        if t.preview and artist_match:
            return 2
        # Remix estranho ou homonima: so se nao houver nada acima.
        if is_full_song(t) and title_match:
            return 3
        if is_full_song(t):
            return 4
        return 5
    def version_bonus(t: Track) -> float:
        bonus = 0.0
        tt = norm(t.title)
        q_words = [w for w in q.split() if len(w) > 2]
        if q_words:
            bonus += 150.0 * sum(w in tt for w in q_words) / len(q_words)
        if is_bad_track(t, query):
            bonus -= 250.0
        if is_strange_track(t, query):
            bonus -= 250.0  # remix estranho so no fim da fila
        if wanted_artist and wanted_artist in tt:
            bonus += 60
        if wanted_artist and norm(t.artist) == wanted_artist:
            bonus += 120  # artista original
        if _has_marker(t.title, ("cover",)) and not (
                wanted_artist and norm(t.artist) == wanted_artist):
            bonus -= 15
        if ref_duration and t.duration and not t.preview:
            bonus -= min(80.0, abs(t.duration - ref_duration) / 3.0)
        return bonus
    ranked.sort(key=lambda t: (tier(t), -(t.score + version_bonus(t))))
    # v0.7.5: nunca aceitar previa sem uma segunda passada completa
    # usando titulo/artista canonicos da propria previa (Deezer).
    if allow_preview and ranked and ranked[0].preview:
        pv = ranked[0]
        log.info("topo foi previa (%s); segunda passada completa por titulo", pv.label)
        extra = search_all(f"{pv.title} {pv.artist}".strip(), pv.title, pv.artist,
                           limit=limit, allow_preview=False)
        # v0.7.12/13: so completa DO TITULO da previa assume o
        # lugar dela, e so se for original/cover fiel (cita o
        # artista, se diz cover, ou duracao perto da original;
        # titulo de uma palavra exige duracao quase identica).
        # Remix estranho/homonima nao rouba o lugar da previa
        # oficial do artista certo.
        pv_ref = int(pv.extra.get("full_duration") or 0) or ref_duration
        def assumes_preview(t: Track) -> bool:
            if not _name_match(pv.title, t.title):
                return False
            if is_strange_track(t, query) or is_bad_track(t, query):
                return False
            if _name_match(pv.artist, t.artist):
                return True
            if norm(pv.artist) and norm(pv.artist) in norm(t.title):
                return True
            if _has_marker(t.title, ("cover", "versao", "acoustic", "acustico")):
                return True
            if pv_ref and t.duration:
                tol = 8 if len(norm(pv.title).split()) <= 1 else max(20, pv_ref * 0.10)
                return abs(t.duration - pv_ref) <= tol
            return len(norm(pv.title).split()) > 1
        full = [t for t in extra if is_full_song(t) and assumes_preview(t)]
        if full:
            return (full + ranked)[:limit]
    # v0.7.12: nada relevante nas fontes completas/previa do titulo
    # (ex.: "Lucidez" do Kamaitachi nao existe no catalogo): cai
    # para a previa oficial de outra musica DO ARTISTA CERTO, com
    # anuncio honesto no call_tool -- nunca cantor sem relacao.
    if allow_preview and artist and (not ranked or (title and not any(
            _name_match(title, t.title) for t in ranked))):
        try:
            previews = [t for t in deezer_preview_search(artist, 8)
                        if _name_match(artist, t.artist)]
        except Exception as exc:  # noqa: BLE001
            log.warning("previa do artista falhou: %s", exc)
            previews = []
        if previews:
            log.info("fallback: previa oficial de %s (%s)",
                     artist, previews[0].label)
            return (previews + ranked)[:limit]
    return ranked[:limit]

GENRE_TERMS = {
    "sertanejo": "sertanejo", "modao": "sertanejo raiz modão", "forro": "forró",
    "funk": "funk brasileiro", "pagode": "pagode", "samba": "samba", "mpb": "MPB",
    "pop": "pop", "rock": "rock", "rock classico": "classic rock", "jazz": "jazz",
    "latina": "latin pop reggaeton", "eletronica": "electronic dance", "gospel": "gospel",
    "rap": "hip hop rap", "anos 80": "80s synthwave retro", "anos 90": "90s dance pop",
    "anos 2000": "2000s hits", "antiga": "oldies classic hits", "atual": "top hits 2026",
}
AUDIUS_GENRES = {"eletronica": "Electronic", "dance": "Dance", "rap": "Hip-Hop/Rap", "hip hop": "Hip-Hop/Rap",
                 "rock": "Rock", "pop": "Pop", "jazz": "Jazz", "latina": "Latin", "country": "Country"}


def random_track(genre: str = "", era: str = "", country: str = "", language: str = "",
                 mood: str = "", current_only: bool = False) -> Track | None:
    """Aleatória NUNCA é preview de 30s (v0.5.1).

    Causa do bug ao vivo (2026-12-15): as fontes Deezer (chart/busca,
    sempre preview) entravam no mesmo bolo e o filtro de relevância
    podia eliminar as completas (cujo gênero/título não continha as
    palavras do pedido), sobrando só preview para sortear. Agora Deezer
    saiu da aleatória, relevância/década filtram só dentro das
    completas e, se o filtro zerar, volta para todas as completas.
    """
    genre_n, era_n = norm(genre), norm(era)
    term = GENRE_TERMS.get(genre_n, genre)
    if era_n in {"atual", "nova", "novas", "2026", "deste ano"}:
        current_only = True
    if era_n and era_n not in {"atual", "nova", "novas", "2026", "deste ano"}:
        term = f"{term} {GENRE_TERMS.get(era_n, era)}".strip()
    if country:
        term = f"{term} {country}".strip()
    if language:
        term = f"{term} {language}".strip()
    if mood:
        term = f"{term} {mood}".strip()
    search_term = term or "music"

    jobs = []
    if current_only:
        jobs += [lambda: audius_trending(AUDIUS_GENRES.get(genre_n, ""), 25),
                 lambda: jamendo_search(tags=search_term, limit=20, order="popularity_week")]
    jobs += [lambda: audius_search(search_term, 20),
             lambda: jamendo_search(query=search_term, tags=search_term, limit=20, order="popularity_total"),
             lambda: openverse_search(search_term, 15),
             lambda: archive_search(search_term, 5),
             lambda: own_music()]
    candidates = [t for t in collect_jobs(jobs) if is_full_song(t)]
    if not candidates:
        # Último recurso completo: em alta no Audius, sem preview.
        try:
            candidates = [t for t in audius_trending(AUDIUS_GENRES.get(genre_n, ""), 25)
                          if is_full_song(t)]
        except Exception as exc:  # noqa: BLE001
            log.warning("audius trending fallback falhou: %s", exc)
    if not candidates:
        return None
    pool_tracks = candidates
    if current_only:
        # atual de verdade: em alta ou lancamento recente, nao arquivo antigo
        recent = [t for t in pool_tracks
                  if "em alta" in t.source or (t.year and t.year >= 2024)]
        if len(recent) >= 5:
            pool_tracks = recent
    # década pedida: ano na década ou desconhecido; upload recente com
    # "anos 80" no titulo nao e musica dos anos 80
    m = re.search(r"(19|20)\d0", era_n)
    if m:
        decade = int(m.group(0))
        in_decade = [t for t in pool_tracks if t.year and decade <= t.year < decade + 10]
        if len(in_decade) >= 3:
            pool_tracks = in_decade + [t for t in pool_tracks if not t.year]
        # sem faixa da decada nas fontes legais, fica o estilo da epoca
        # (ex.: synthwave anos 80) completa, em vez de preview do hit
    # relevância ao gênero/era, só entre completas e sem zerar o bolo
    words = {w for w in norm(term).split() if len(w) > 2 and not w.isdigit() and w not in {"anos", "hits", "music", "atual"}}
    if words:
        def relevance(t: Track) -> int:
            hay = norm(f"{t.title} {t.artist} {t.genre} {t.source}")
            return sum(1 for w in words if w in hay)
        best = max((relevance(t) for t in pool_tracks), default=0)
        if best:
            relevant = [t for t in pool_tracks if relevance(t) >= max(1, best - 1)]
            if relevant:
                pool_tracks = relevant
    # v0.7.13: aleatoria nao vira remix estranho/guia se houver
    # musica normal no bolo.
    normal = [t for t in pool_tracks
              if not is_strange_track(t) and not is_bad_track(t)]
    if normal:
        pool_tracks = normal
    # prefere duração típica de música quando houver escolha
    typical = [t for t in pool_tracks if t.duration and 90 <= t.duration <= 600]
    return random.choice(typical or pool_tracks)

# Rádios públicas verificadas em 15/12/2026 (complemento, programação ao vivo).
RADIOS = {
    "hits atuais": ("Top Hits (EUA)", "https://api.onlyhit.us/tophits"),
    "top charts": ("Top Hits (EUA)", "https://api.onlyhit.us/tophits"),
    "sertanejo atual": ("97 FM Natal", "https://azevedo.jmvstream.com/stream"),
    "forro": ("Webradio Forró Ceará", "https://radio.forroceara.com.br/listen/forroceara/radio.mp3"),
    "pop brasileiro": ("Rádio Disney Brasil", "https://playerservices.streamtheworld.com/api/livestream-redirect/DISNEY_BRA_SP.mp3"),
    "anos 80": ("Heart 80s (Reino Unido)", "https://media-ssl.musicradio.com/Heart80sMP3"),
    "anos 90": ("Heart 90s (Reino Unido)", "https://media-ssl.musicradio.com/Heart90sMP3"),
    "rock classico": ("RdMix Classic Rock", "https://cast1.torontocast.com:4610/stream"),
    "jazz": ("SomaFM Secret Agent", "https://ice6.somafm.com/secretagent-128-mp3"),
    "relaxante": ("SomaFM Groove Salad", "https://ice6.somafm.com/groovesalad-128-mp3"),
    "antigas": ("Gold (Reino Unido)", "https://media-ssl.musicradio.com/GoldMP3"),
}


def radio_browser_search(category: str) -> Track | None:
    term = GENRE_TERMS.get(norm(category), category)
    params = {"tag": term.split()[0], "hidebroken": "true", "order": "clickcount",
              "reverse": "true", "limit": 10, "codec": "MP3"}
    if norm(category) in {"sertanejo atual", "forro", "funk", "pop brasileiro"}:
        params["countrycode"] = "BR"
    data = http_json(qs("https://de1.api.radio-browser.info/json/stations/search", params))
    for station in data:
        url = station.get("url_resolved") or station.get("url")
        if url and url.startswith("https://"):
            return Track(title=station.get("name") or category, artist="Rádio online ao vivo",
                         url=url, source="Radio Browser", genre=station.get("tags", ""),
                         license="stream público da emissora; programação ao vivo")
    return None


def probe_track_alive(track: Track, timeout: float = 4.0) -> bool:
    """Confere se a URL da faixa responde audio de verdade.

    Catalogo as vezes lista faixa cujo stream morreu (404): anunciar e
    so descobrir no /play faz a placa voltar pro relogio sem tocar.
    GET com Range pequeno; arquivo local nao precisa de sonda.
    v0.7.10: alguns servidores recusam Range (403/405/416) mas servem
    o arquivo -- retenta sem Range antes de declarar morta, para nao
    descartar candidata boa nem escolher morta por falso negativo.
    """
    if not track.url.startswith(("http://", "https://")):
        return True
    for use_range in (True, False):
        headers = {"User-Agent": USER_AGENT, "Accept-Encoding": "identity"}
        if use_range:
            headers["Range"] = "bytes=0-2047"
        req = urllib.request.Request(track.url, headers=headers)
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                status = getattr(resp, "status", 200)
                ctype = (resp.headers.get_content_type() or "").lower()
                if status not in (200, 206):
                    continue
                if ctype.startswith(("application/json", "text/")):
                    return False
                return len(resp.read(2048)) > 0
        except Exception as exc:  # noqa: BLE001
            code = getattr(exc, "code", None)
            if use_range and code in (403, 405, 416):
                continue  # tenta sem Range
            log.warning("sonda: faixa morta %s (%s): %s", track.label, track.source, exc)
            return False
    return False


def alive_tracks(tracks: list[Track], max_probe: int = 8) -> list[Track]:
    """Candidatas com stream vivo, na ordem do ranking (v0.7.10).

    Sondas em paralelo. A primeira toca; as seguintes viram reservas
    no /play -- se a escolhida falhar antes do primeiro byte, a
    proxima viva assume sem a placa voltar pro relogio.
    """
    candidates = tracks[:max_probe]
    if not candidates:
        return []
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(candidates)) as pool:
        futures = [pool.submit(probe_track_alive, t) for t in candidates]
        alive = []
        for track, fut in zip(candidates, futures):
            try:
                if fut.result(timeout=7):
                    alive.append(track)
            except Exception:  # noqa: BLE001
                continue
    if alive and alive[0] is not tracks[0]:
        log.info("sonda: %s morta; usando %s", tracks[0].label, alive[0].label)
    return alive


def choose_alive_track(tracks: list[Track], max_probe: int = 8) -> Track | None:
    if not tracks:
        return None
    alive = alive_tracks(tracks, max_probe)
    if alive:
        return alive[0]
    log.warning("sonda: nenhuma candidata respondeu; usando a primeira")
    return tracks[0]


def play_result(track: Track, spoken: str, wanted_title: str = "",
                wanted_artist: str = "", query: str = "",
                fallbacks: list[Track] | None = None) -> dict[str, Any]:
    """Registra comando pendente; a placa busca e toca sozinha.

    A nuvem oficial não chama resources/read nem o modelo chama
    self.music.play_url (provado ao vivo em 2026-12-15). O firmware
    customizado faz polling em /device/next quando idle, recebe este
    comando uma única vez e baixa o áudio do proxy /play/<id>.
    O retorno para o modelo é só o anúncio curto.
    """
    register_track(track)
    play_id = register_play(track)
    lyrics_lines = start_lyrics_fetch(play_id, track, wanted_title, wanted_artist, query)
    set_pending_command({
        "action": "play",
        "id": play_id,
        "url": f"{PUBLIC_BASE_URL}/play/{play_id}",
        "lyrics_url": f"{PUBLIC_BASE_URL}/lyrics/{play_id}",
        "lyrics_lines": lyrics_lines[:80],
        "story_theme": story_theme_for(track.title, track.artist,
                                       [track.genre] if track.genre else [],
                                       lyrics_lines),
        "story_scene": story_theme_for(track.title, track.artist,
                                       [track.genre] if track.genre else [],
                                       lyrics_lines),
        "next_story_scene": story_theme_for(
            track.title, track.artist,
            [track.genre] if track.genre else [], lyrics_lines),
        "story_seed": story_seed_for(track.title, track.artist),
        "title": clean_text(track.label, 60),
        "format": track_format(track),
    })
    log.info("play_music registrou comando /play/%s (%s); aguardando a placa buscar em /device/next",
             play_id, track.source)
    return {"content": [{"type": "text", "text": clean_text(spoken, 160)}],
            "isError": False}


# --------------------------------------------------------------------------- fila continua
# v0.7.11 (Joao 2026-12-16: "tocar uma musica atras da outra sem
# parar"): ao terminar naturalmente, a placa (firmware v19) faz um
# poll ?finished=1 e recebe a proxima da fila -- mesmo artista/estilo
# ou aleatoria completa -- com letra propria, sem voltar pro relogio.
# BOOT/wake-word: poll ?stopped=1 limpa a fila. Voz "para": stop_music
# limpa a fila. Sem polling durante a musica (competia com o audio).
QUEUE_LOCK = threading.Lock()
PLAY_QUEUE: dict[str, Any] = {"tracks": [], "seed_title": "", "seed_artist": "",
                              "genre": "", "played": set()}


def _queue_build(seed_title: str, seed_artist: str, genre: str = "") -> None:
    """Monta a fila em segundo plano (nunca atrasa o anuncio)."""
    try:
        candidates: list[Track] = []
        if seed_artist:
            # Busca leve (search_all completo levava ~50s): Audius +
            # Openverse pelo artista. v0.7.13: so fica quem e do
            # artista ou cita o artista no titulo (cover) -- busca
            # pelo titulo trazia homonima estranha sem relacao.
            jobs = [lambda: audius_search(seed_artist, 12),
                    lambda: openverse_search(seed_artist, 10)]
            candidates += [t for t in collect_jobs(jobs, timeout=15)
                           if not t.preview and is_full_song(t)
                           and (_name_match(seed_artist, t.artist)
                                or norm(seed_artist) in norm(t.title))]
        # Completar so com o genero da semente (do metadado canonico
        # quando a faixa nao traz genero), nunca aleatoria qualquer.
        genre_eff = genre or canonical_metadata(
            f"{seed_title} {seed_artist}".strip()).get("genre", "")
        if genre_eff:
            for _ in range(3):
                rnd = random_track(genre=genre_eff)
                if rnd is not None:
                    candidates.append(rnd)
        if not candidates:
            rnd = random_track()
            if rnd is not None:
                candidates.append(rnd)
        # Mesmo artista primeiro; titulo parecido com o da semente
        # (outra versao da mesma musica) por ultimo. v0.7.12: vale o
        # campo ARTISTA, nao o rotulo -- "Kamaitachi" do Sepultura
        # (titulo = nome do artista pedido) nao entra na fila.
        if seed_artist:
            candidates = [t for t in candidates
                          if not (norm(t.title) == norm(seed_artist)
                                  and not _name_match(seed_artist, t.artist))]
        # v0.7.13: fila nao vira remix estranho/guia nem musica
        # estranha sem relacao -- mesmo artista/citacao/genero
        # primeiro, normal completa depois, estranha nunca (se
        # sobrar alguma normal).
        normal = [t for t in candidates
                  if not is_strange_track(t) and not is_bad_track(t)]
        if normal:
            candidates = normal
        def queue_score(t: Track) -> float:
            score = 50.0 if seed_artist and _name_match(seed_artist, t.artist) else 0.0
            if seed_artist and norm(seed_artist) in norm(t.title):
                score += 30.0  # cover que cita o artista da semente
            if genre_eff and t.genre and norm(genre_eff) in norm(t.genre):
                score += 20.0
            if _has_marker(t.title, ("cover",)):
                score -= 10.0
            if norm(seed_title) and norm(seed_title) in norm(t.title):
                score -= 20
            return score
        candidates.sort(key=queue_score, reverse=True)
        seen: set[str] = set()
        alive: list[Track] = []
        for track in alive_tracks(candidates, max_probe=8):
            key = norm(track.title)
            if not key or key in seen or key == norm(seed_title):
                continue
            seen.add(key)
            alive.append(track)
            if len(alive) >= 10:
                break
        with QUEUE_LOCK:
            played = PLAY_QUEUE["played"]
            PLAY_QUEUE["tracks"] = [t for t in alive if norm(t.title) not in played]
            PLAY_QUEUE.update({"seed_title": seed_title,
                               "seed_artist": seed_artist, "genre": genre})
        log.info("fila continua: %s musicas apos %s", len(PLAY_QUEUE["tracks"]), seed_title)
        for track in PLAY_QUEUE["tracks"][:3]:
            try:
                start_download(track)  # aquece as proximas
            except Exception:  # noqa: BLE001
                pass
    except Exception:  # noqa: BLE001
        log.exception("fila continua: falha ao montar")


def start_queue(seed_title: str, seed_artist: str, genre: str = "") -> None:
    with QUEUE_LOCK:
        PLAY_QUEUE["played"] = {norm(seed_title)}
        PLAY_QUEUE["tracks"] = []
    threading.Thread(target=_queue_build, args=(seed_title, seed_artist, genre),
                     name="queue-build", daemon=True).start()


def clear_queue() -> None:
    with QUEUE_LOCK:
        PLAY_QUEUE["tracks"] = []
        PLAY_QUEUE["played"] = set()


def next_queue_command() -> dict[str, Any] | None:
    """Proxima musica da fila como comando play (com letra)."""
    with QUEUE_LOCK:
        tracks = PLAY_QUEUE["tracks"]
        if not tracks:
            return None
        track = tracks.pop(0)
        fallbacks = [t for t in tracks if not t.preview][:3]
        PLAY_QUEUE["played"].add(norm(track.title))
        remaining = len(tracks)
        seed = (PLAY_QUEUE["seed_title"], PLAY_QUEUE["seed_artist"], PLAY_QUEUE["genre"])
    if remaining < 3:
        threading.Thread(target=_queue_build, args=seed,
                         name="queue-refill", daemon=True).start()
    register_track(track)
    play_id = register_play(track, fallbacks)
    lyrics_lines = start_lyrics_fetch(play_id, track, track.title, track.artist,
                                      f"{track.title} {track.artist}")
    log.info("fila continua: proxima %s (restam %s)", track.label, remaining)
    return {"action": "play", "id": play_id,
            "url": f"{PUBLIC_BASE_URL}/play/{play_id}",
            "lyrics_url": f"{PUBLIC_BASE_URL}/lyrics/{play_id}",
            "lyrics_lines": lyrics_lines[:80],
            "story_theme": story_theme_for(
                track.title, track.artist,
                [track.genre] if track.genre else [], lyrics_lines),
            "story_scene": story_theme_for(
                track.title, track.artist,
                [track.genre] if track.genre else [], lyrics_lines),
            "next_story_scene": story_theme_for(
                track.title, track.artist,
                [track.genre] if track.genre else [], lyrics_lines),
            "story_seed": story_seed_for(track.title, track.artist),
            "title": clean_text(track.label, 60),
            "format": track_format(track)}


def text_result(text: str, structured: dict[str, Any] | None = None, error: bool = False) -> dict[str, Any]:
    return {"content": [{"type": "text", "text": text}],
            "structuredContent": structured or {"text": text}, "isError": error}


# --------------------------------------------------------------------------- notícias/info
FEEDS = {
    "geral": [("BBC Brasil", "https://feeds.bbci.co.uk/portuguese/rss.xml"),
              ("CNN Brasil", "https://www.cnnbrasil.com.br/rss/"),
              ("Agência Brasil", "https://agenciabrasil.ebc.com.br/rss/ultimasnoticias/feed.xml")],
    "brasil": [("BBC Brasil", "https://feeds.bbci.co.uk/portuguese/brasil/rss.xml"),
               ("CNN Brasil", "https://www.cnnbrasil.com.br/rss/")],
    "mundo": [("BBC Brasil Internacional", "https://feeds.bbci.co.uk/portuguese/internacional/rss.xml")],
}
TOPIC_QUERIES = {
    "esporte": "esporte futebol Brasil", "futebol": "futebol Brasil", "corinthians": "Corinthians",
    "politica": "política Brasil", "economia": "economia Brasil dólar", "tecnologia": "tecnologia inteligência artificial",
    "entretenimento": "entretenimento música cinema Brasil", "saude": "saúde Brasil",
}


def parse_rss(data: bytes, source: str) -> list[dict[str, str]]:
    root = ET.fromstring(data)
    items = []
    for item in root.findall(".//item"):
        def txt(tag: str) -> str:
            el = item.find(tag)
            return clean_text(el.text or "", 600) if el is not None and el.text else ""
        published = txt("pubDate")
        when = ""
        if published:
            try:
                when = fmt_dt(parsedate_to_datetime(published))
            except Exception:
                when = published
        src_el = item.find("source")
        items.append({"title": txt("title"), "summary": txt("description"), "link": txt("link"),
                      "source": clean_text(src_el.text or "", 80) if src_el is not None and src_el.text else source,
                      "published": when})
    return [i for i in items if i["title"]]


def fetch_feed(source: str, url: str) -> list[dict[str, str]]:
    data, _, _ = http_get(url, timeout=15, headers={"Accept": "application/rss+xml, application/xml, text/xml"})
    return parse_rss(data, source)


def google_news(query: str) -> list[dict[str, str]]:
    url = qs("https://news.google.com/rss/search", {"q": query, "hl": "pt-BR", "gl": "BR", "ceid": "BR:pt-419"})
    return fetch_feed("Google Notícias", url)


def get_news(topic: str = "geral", query: str = "", scope: str = "", limit: int = 5) -> list[dict[str, str]]:
    topic_n = norm(topic or "geral")
    items: list[dict[str, str]] = []
    search_query = query.strip()
    if not search_query and topic_n in TOPIC_QUERIES:
        search_query = TOPIC_QUERIES[topic_n]
    jobs = []
    if search_query:
        jobs.append(lambda: google_news(search_query))
    feed_key = "mundo" if norm(scope) in {"mundo", "internacional", "global"} else ("brasil" if norm(scope) == "brasil" else "geral")
    if topic_n in FEEDS:
        feed_key = topic_n
    for source, url in FEEDS.get(feed_key, FEEDS["geral"]):
        jobs.append(lambda s=source, u=url: fetch_feed(s, u))
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        for fut in concurrent.futures.as_completed([pool.submit(j) for j in jobs], timeout=25):
            try:
                items.extend(fut.result())
            except Exception as exc:
                log.warning("feed falhou: %s", exc)
    # relevância simples + deduplicação por título
    terms = set(norm(search_query or topic).split()) - {"brasil", "de", "do", "da"}
    def rank(item: dict[str, str]) -> int:
        hay = norm(item["title"] + " " + item["summary"])
        return sum(3 if t in norm(item["title"]) else 1 for t in terms if t in hay)
    if terms:
        relevant = [i for i in items if rank(i) > 0]
        if relevant:
            items = relevant
        items.sort(key=rank, reverse=True)
    seen, out = set(), []
    for item in items:
        key = norm(item["title"])[:100]
        if key not in seen:
            seen.add(key)
            out.append(item)
        if len(out) >= max(1, min(limit, 8)):
            break
    return out


def format_news(items: list[dict[str, str]], heading: str) -> str:
    if not items:
        return f"Não consegui confirmar notícias atualizadas agora ({fmt_dt()}). Tente de novo em alguns minutos."
    lines = [f"{heading} — consultado em {fmt_dt()} (horário de Brasília):"]
    for i, item in enumerate(items, 1):
        when = f", {item['published']}" if item.get("published") else ""
        summary = f" {item['summary']}" if item.get("summary") and norm(item["summary"]) != norm(item["title"]) else ""
        lines.append(f"{i}. {item['title']}.{summary} Fonte: {item['source']}{when}.")
    return "\n".join(lines)


def exchange_rates(currencies: list[str] | None = None) -> str:
    wanted = [c.upper() for c in (currencies or ["USD", "EUR", "BTC"])]
    pairs = ",".join(f"{c}-BRL" for c in wanted)
    data = http_json(f"https://economia.awesomeapi.com.br/json/last/{pairs}")
    names = {"USD": "Dólar", "EUR": "Euro", "BTC": "Bitcoin", "GBP": "Libra"}
    lines = []
    for code in wanted:
        item = data.get(code + "BRL")
        if not item:
            continue
        bid = float(item["bid"])
        pct = float(item.get("pctChange") or 0)
        value = f"R$ {bid:,.2f}".replace(",", "X").replace(".", ",").replace("X", ".")
        lines.append(f"{names.get(code, code)}: {value} (variação de {pct:+.2f}%, cotação de {item.get('create_date','')}).")
    return (" ".join(lines) + f" Fonte: AwesomeAPI, consultado em {fmt_dt()} (horário de Brasília).") if lines else "Não consegui obter a cotação agora."


WMO = {0: "céu limpo", 1: "predomínio de sol", 2: "parcialmente nublado", 3: "nublado", 45: "neblina", 48: "neblina",
       51: "garoa fraca", 53: "garoa", 55: "garoa forte", 61: "chuva fraca", 63: "chuva", 65: "chuva forte",
       80: "pancadas de chuva", 81: "pancadas de chuva", 82: "pancadas fortes", 95: "trovoada", 96: "trovoada com granizo", 99: "trovoada com granizo"}


def weather(city: str) -> str:
    geo = http_json(qs("https://geocoding-api.open-meteo.com/v1/search",
                       {"name": city, "count": 1, "language": "pt", "format": "json"}))
    results = geo.get("results") or []
    if not results:
        return f"Não encontrei a cidade {city} para consultar o clima."
    place = results[0]
    data = http_json(qs("https://api.open-meteo.com/v1/forecast", {
        "latitude": place["latitude"], "longitude": place["longitude"],
        "current": "temperature_2m,apparent_temperature,relative_humidity_2m,weather_code,wind_speed_10m",
        "daily": "temperature_2m_max,temperature_2m_min,precipitation_probability_max",
        "timezone": "auto", "forecast_days": 1}))
    cur, daily = data.get("current", {}), data.get("daily", {})
    name = ", ".join(x for x in [place.get("name"), place.get("admin1"), place.get("country")] if x)
    return (f"Em {name}, agora faz {cur.get('temperature_2m')}°C, sensação de {cur.get('apparent_temperature')}°C, "
            f"{WMO.get(cur.get('weather_code'), 'tempo variável')}, umidade de {cur.get('relative_humidity_2m')}% e vento de "
            f"{cur.get('wind_speed_10m')} km/h. Hoje a máxima é {daily.get('temperature_2m_max', ['?'])[0]}°C, a mínima "
            f"{daily.get('temperature_2m_min', ['?'])[0]}°C e a chance máxima de chuva é "
            f"{daily.get('precipitation_probability_max', ['?'])[0]}%. Fonte: Open-Meteo, consultado em {fmt_dt()}.")


def current_info(query: str) -> str:
    items = get_news(query=query, limit=5)
    text = format_news(items, f"Informações atuais sobre {query}")
    # complemento enciclopédico quando existir, sem substituir notícia
    try:
        wiki = http_json(qs("https://pt.wikipedia.org/w/api.php", {
            "action": "query", "prop": "extracts", "exintro": 1, "explaintext": 1,
            "titles": query, "format": "json", "redirects": 1}), timeout=10)
        pages = (wiki.get("query") or {}).get("pages") or {}
        for page in pages.values():
            if page.get("extract"):
                text += "\nContexto (Wikipédia): " + clean_text(page["extract"], 350)
                break
    except Exception:
        pass
    return text


# --------------------------------------------------------------------------- tools MCP
def tool_defs() -> list[dict[str, Any]]:
    def obj(props: dict[str, Any], required: list[str] | None = None) -> dict[str, Any]:
        return {"type": "object", "properties": props, "required": required or [], "additionalProperties": False}
    s = {"type": "string"}
    return [
        {"name": "play_music", "description": "ÚNICA tool para TOCAR áudio: música específica se query/title/artist vierem; aleatória, atual ou antiga, do mundo todo, se não vierem (genre/era/country/language/mood/current_only); rádio online ao vivo se radio=true ou category vier (ex.: hits atuais, sertanejo, forró, anos 80, rock, jazz). Use sempre para tocar/colocar/ouvir música ou rádio, qualquer uma, surpresa, atual/deste ano ou antiga. current_only=true para atual. Aleatória sempre completa, nunca preview de 30s; preview só em pedido específico sem completa, e o anúncio avisa. A placa busca o comando sozinha e toca após a conversa; você só anuncia o retorno curto, sem chamar nenhuma outra ferramenta. Nunca diga que só há música chinesa sem chamar.",
         "inputSchema": obj({"query": {**s, "description": "Música e artista; vazio = aleatória"}, "title": s, "artist": s,
                             "genre": s, "era": {**s, "description": "atual, anos 80, anos 90, antiga etc."},
                             "country": s, "language": s, "mood": s,
                             "current_only": {"type": "boolean"},
                             "radio": {"type": "boolean", "description": "true para rádio ao vivo"},
                             "category": {**s, "description": "Categoria da rádio, ex.: sertanejo atual"},
                             "allow_preview": {"type": "boolean", "default": True}})},
        {"name": "search_song", "description": "Pesquisar uma música específica pelo nome/artista e listar o que foi encontrado (completa ou preview de 30s), sem tocar ainda.",
         "inputSchema": obj({"query": s, "limit": {"type": "integer", "minimum": 1, "maximum": 10}}, ["query"])},
        {"name": "stop_music", "description": "Parar a música que está tocando na placa. Use quando pedirem para parar/pausar; a placa recebe o comando sozinha, você só confirma curto.",
         "inputSchema": obj({})},
        {"name": "get_news", "description": "Buscar notícias atualizadas do Brasil e do mundo por tema ou assunto: geral, esporte, futebol, Corinthians, política, economia, tecnologia, entretenimento. Use sempre para 'notícias de hoje', 'o que aconteceu', placar/assunto atual. Responda com fonte e data/hora; nunca mande o usuário visitar um site.",
         "inputSchema": obj({"topic": s, "query": s, "scope": {**s, "description": "Brasil ou mundo"},
                             "limit": {"type": "integer", "minimum": 1, "maximum": 8}})},
        {"name": "search_current_info", "description": "Pesquisar informação atual que muda com o tempo (acontecimento, resultado, lançamento, preço, quem ganhou, situação de hoje). Retorna fontes recentes com data/hora.",
         "inputSchema": obj({"query": s}, ["query"])},
        {"name": "get_exchange_rates", "description": "Cotação atual do dólar, euro e Bitcoin em reais. Use sempre que perguntarem quanto está o dólar/euro/Bitcoin agora.",
         "inputSchema": obj({"currencies": {"type": "array", "items": s, "description": "Ex.: USD, EUR, BTC"}})},
        {"name": "get_weather", "description": "Clima atual e previsão de hoje para uma cidade. Use para perguntas de tempo/temperatura/chuva.",
         "inputSchema": obj({"city": s}, ["city"])},
        {"name": "set_reminder", "description": "Marcar lembrete/alarme falado na placa. Use sempre que pedirem 'me lembra', 'me avisa', 'despertador/alarme para'. Passe text = o que lembrar (curto, sem 'me lembra de'), e minutes = daqui a quantos minutos OU time = horário HH:MM (tomorrow=true se for amanhã). A placa fala o lembrete na hora; você só confirma curto o retorno, incluindo o aviso de que pode se perder se o serviço reiniciar.",
         "inputSchema": obj({"text": {**s, "description": "O que lembrar, ex.: tirar a roupa da máquina"},
                             "minutes": {"type": "number", "description": "Daqui a quantos minutos"},
                             "time": {**s, "description": "Horário HH:MM, ex.: 18:30"},
                             "tomorrow": {"type": "boolean", "description": "true se o horário é amanhã"}}, ["text"])},
        {"name": "list_reminders", "description": "Listar os lembretes/alarmes marcados e ainda pendentes. Use para 'quais lembretes eu tenho', 'o que você vai me lembrar'.",
         "inputSchema": obj({})},
        {"name": "cancel_reminder", "description": "Cancelar um lembrete marcado, pelo texto (ex.: roupa da máquina) ou pelo código. Sem texto/código, cancela o próximo. Use para 'cancela o lembrete', 'não precisa mais lembrar'.",
         "inputSchema": obj({"text": s, "id": s})},
        {"name": "adjust_lyrics_sync", "description": "Ajustar a sincronia da letra do Spotify na tela, só para a música atual (fica salvo). Use quando disserem que a letra está ATRASADA (direction=adiantar) ou ADIANTADA/à frente (direction=atrasar). ms é opcional (padrão 300; use 1000 se disserem 'muito'). reset=true zera o ajuste. Confirme curto.",
         "inputSchema": obj({"direction": s, "ms": {"type": "integer"}, "reset": {"type": "boolean"}})},
        {"name": "get_current_datetime", "description": "Data e hora atuais no Brasil. Use para hoje, agora, dia da semana e qualquer referência à data atual.",
         "inputSchema": obj({})},
    ]


def call_tool(name: str, args: dict[str, Any]) -> dict[str, Any]:
    STATE["tools_calls"] += 1
    if name == "play_music" and (args.get("radio") or args.get("category")
                                  or "radio" in norm(str(args.get("query") or ""))):
        category = str(args.get("category") or args.get("genre") or "").strip()
        if not category:
            category = norm(str(args.get("query") or "")).replace("radio", " ").strip() or "hits atuais"
        name, args = "play_radio", {**args, "category": category}
    if name in {"play_music", "play_song"}:
        query = str(args.get("query") or f"{args.get('title','')} {args.get('artist','')}").strip()
        # O modelo as vezes preenche query com o pedido generico
        # ("musica aleatoria atual"); isso e aleatoria, nao busca especifica
        # (busca especifica com essas palavras caia em preview da Deezer).
        qn = norm(query)
        generic = bool(qn) and not args.get("title") and not args.get("artist") and any(
            w in qn for w in ("aleatoria", "aleatorio", "qualquer", "surpresa", "tanto faz")) or qn in {
            "musica", "musica atual", "musica nova", "uma musica", "toca uma musica",
            "musica antiga", "hits atuais", "top hits"}
        if generic:
            args = {**args, "genre": args.get("genre") or next(
                        (g for g in GENRE_TERMS if g in qn), ""),
                    "era": args.get("era") or ("anos 80" if "anos 80" in qn else
                                               "anos 90" if "anos 90" in qn else
                                               "atual" if "atual" in qn or "nova" in qn else
                                               "antiga" if "antiga" in qn else ""),
                    "current_only": bool(args.get("current_only")) or "atual" in qn}
            query = ""
        if name == "play_music" and not query:
            track = random_track(genre=str(args.get("genre") or ""), era=str(args.get("era") or ""),
                                 country=str(args.get("country") or ""), language=str(args.get("language") or ""),
                                 mood=str(args.get("mood") or ""), current_only=bool(args.get("current_only")))
            if not track:
                return text_result("Não consegui achar uma música aleatória agora. Tente um gênero, por exemplo sertanejo ou rock clássico.", error=True)
            for _ in range(2):
                if probe_track_alive(track):
                    break
                retry = random_track(genre=str(args.get("genre") or ""), era=str(args.get("era") or ""),
                                     country=str(args.get("country") or ""), language=str(args.get("language") or ""),
                                     mood=str(args.get("mood") or ""), current_only=bool(args.get("current_only")))
                if not retry:
                    break
                track = retry
            start_queue(track.title, track.artist, track.genre)
            return play_result(track, f"Tocando {track.label}, música completa.")
        allow_preview = bool(args.get("allow_preview", ALLOW_PREVIEW_DEFAULT))
        wanted_title = str(args.get("title") or "")
        wanted_artist = str(args.get("artist") or "")
        # v0.7.12: padrao falado ("Chamas do cantor brasileiro
        # Kamaitachi") vira titulo/artista explicitos; descritor
        # nao entra na busca nem no anuncio.
        parsed_title, parsed_artist = parse_specific_query(query)
        query = strip_descriptors(query)
        wanted_title = wanted_title or parsed_title
        wanted_artist = wanted_artist or parsed_artist
        canonical = canonical_metadata(query)
        if canonical.get("title") and (not wanted_title
                                       or _name_match(wanted_title, canonical["title"])) \
                and (not wanted_artist or not canonical.get("artist")
                     or _name_match(wanted_artist, canonical["artist"])):
            wanted_title = canonical["title"]
        wanted_artist = wanted_artist or canonical.get("artist", "")
        if wanted_artist and norm(query) == norm(wanted_artist) \
                and not parsed_title:
            wanted_title = ""
        tracks = search_all(query, wanted_title, wanted_artist,
                            limit=8, allow_preview=allow_preview)
        if not tracks:
            return text_result(f"Não encontrei “{query}” nos catálogos legais que consigo tocar. Posso tocar uma música parecida, uma aleatória do mesmo estilo ou uma rádio do gênero.", error=True)
        alive = alive_tracks(tracks)
        track = alive[0] if alive else tracks[0]
        # Reservas completas vivas: se a escolhida falhar no /play,
        # a proxima assume (v0.7.10). Preview nao vira reserva de
        # completa (anuncio/letra nao bateriam).
        fallbacks = [t for t in alive[1:] if not t.preview][:3] \
            if not track.preview else []
        if wanted_title and not _name_match(wanted_title, track.title):
            # v0.7.12: nao achou a musica pedida; o que toca e a
            # mais proxima do artista certo, dito com todas as letras.
            kind = "a prévia oficial de 30 segundos" if track.preview \
                else "uma versão completa"
            spoken = (f"Não encontrei {wanted_title} de {wanted_artist} "
                      f"nos catálogos que consigo tocar. Tocando {kind} "
                      f"de {track.label}, do mesmo artista.")
        elif track.preview:
            spoken = (f"Só achei a prévia oficial de 30 segundos de {track.label}; "
                      "não é a música completa e vai sem letra, porque a prévia "
                      "começa no meio da música.")
        elif is_strange_track(track, query):
            spoken = (f"Só achei um remix completo de {track.title}, por "
                      f"{track.artist}; não é a gravação original.")
        elif (wanted_artist and norm(wanted_artist) not in norm(track.artist)
              and norm(track.artist) not in norm(wanted_artist)):
            spoken = (f"Tocando uma versão completa de {track.title}, por {track.artist}; "
                      "não é a gravação original, mas é a música inteira.")
        elif any(w in norm(track.title) for w in ("cover", "remix")):
            spoken = f"Tocando {track.label}, versão completa, música inteira."
        else:
            spoken = f"Tocando {track.label}, música completa."
        if not track.preview:
            start_queue(wanted_title or track.title,
                        wanted_artist or track.artist, track.genre)
        return play_result(track, spoken, wanted_title, wanted_artist, query,
                           fallbacks=fallbacks)
    if name == "search_song":
        query = str(args.get("query") or "")
        tracks = search_all(query, limit=int(args.get("limit") or 8))
        if not tracks:
            return text_result(f"Não encontrei “{query}” nos catálogos legais disponíveis.", {"tracks": []})
        lines = [f"Resultados para “{query}”:"]
        for i, t in enumerate(tracks, 1):
            kind = "preview de 30s" if t.preview else "música completa"
            lines.append(f"{i}. {t.label} — {kind}, fonte {t.source}" + (f", {t.year}" if t.year else "") + ".")
        return text_result("\n".join(lines), {"tracks": [t.public() for t in tracks]})
    if name == "play_random_song":
        track = random_track(genre=str(args.get("genre") or ""), era=str(args.get("era") or ""),
                             country=str(args.get("country") or ""), language=str(args.get("language") or ""),
                             mood=str(args.get("mood") or ""), current_only=bool(args.get("current_only")))
        if not track:
            return text_result("Não consegui achar uma música aleatória agora. Tente pedir um gênero, por exemplo sertanejo, rock clássico ou hits atuais.", error=True)
        for _ in range(2):
            if probe_track_alive(track):
                break
            retry = random_track(genre=str(args.get("genre") or ""), era=str(args.get("era") or ""),
                                 country=str(args.get("country") or ""), language=str(args.get("language") or ""),
                                 mood=str(args.get("mood") or ""), current_only=bool(args.get("current_only")))
            if not retry:
                break
            track = retry
        start_queue(track.title, track.artist, track.genre)
        return play_result(track, f"Tocando {track.label}, música completa.")
    if name == "play_radio":
        category = str(args.get("category") or "hits atuais")
        found = RADIOS.get(norm(category))
        track = None
        if found:
            track = Track(title=found[0], artist="Rádio online ao vivo", url=found[1], source="Rádio pública",
                          genre=category, license="stream público da emissora; programação ao vivo",
                          extra={"radio": True})
        else:
            track = radio_browser_search(category)
            if track:
                track.extra["radio"] = True
        if not track:
            return text_result(f"Não encontrei uma rádio pública de {category} agora.", error=True)
        return play_result(track, f"Tocando {track.title}, rádio ao vivo.")
    if name == "stop_music":
        clear_queue()
        set_pending_command({"action": "stop"})
        log.info("stop_music registrou comando de parada; aguardando a placa buscar em /device/next")
        return text_result("Parei a música.")
    if name == "adjust_lyrics_sync":
        if args.get("reset"):
            res = spotify_nudge(reset=True)
        else:
            ms = abs(int(args.get("ms") or 300))
            sign = -1 if "atras" in str(args.get("direction") or "").lower() else 1
            res = spotify_nudge(delta_ms=sign * ms)
        if not res.get("ok"):
            return text_result("Não tem música do Spotify tocando agora.", error=True)
        off = int(res["offset_ms"])
        return text_result("Zerei o ajuste da letra." if not off else
                           f"Ajustei a letra: agora {abs(off)/1000:.1f}s "
                           f"{'mais cedo' if off > 0 else 'mais tarde'} nesta música.")
    if name == "get_news":
        topic = str(args.get("topic") or "geral")
        items = get_news(topic=topic, query=str(args.get("query") or ""), scope=str(args.get("scope") or ""),
                         limit=int(args.get("limit") or 5))
        heading = "Notícias atualizadas" + (f" sobre {args.get('query')}" if args.get("query") else f" de {topic}")
        return text_result(format_news(items, heading), {"items": items, "consulted_at": fmt_dt()})
    if name == "search_current_info":
        query = str(args.get("query") or "")
        return text_result(current_info(query), {"query": query, "consulted_at": fmt_dt()})
    if name == "get_exchange_rates":
        currencies = args.get("currencies") or ["USD", "EUR", "BTC"]
        return text_result(exchange_rates([str(c) for c in currencies]))
    if name == "get_weather":
        return text_result(weather(str(args.get("city") or "")))
    if name == "set_reminder":
        return set_reminder(args)
    if name == "list_reminders":
        return list_reminders()
    if name == "cancel_reminder":
        return cancel_reminder(args)
    if name == "get_current_datetime":
        weekdays = ["segunda-feira", "terça-feira", "quarta-feira", "quinta-feira", "sexta-feira", "sábado", "domingo"]
        d = now_local()
        return text_result(f"Agora são {d.strftime('%H:%M')} de {weekdays[d.weekday()]}, {d.strftime('%d/%m/%Y')}, horário de Brasília.")
    raise ValueError(f"tool desconhecida: {name}")


# --------------------------------------------------------------------------- resources/read (áudio paginado)
RADIO_STREAMS: dict[str, dict[str, Any]] = {}


def read_audio_page(url: str, start: int, end: int) -> tuple[bytes, str, bool]:
    """Retorna (bytes, mime, acabou). Página padrão de 100 KiB.

    Protocolo observado no ecossistema Xiaozhi: a tool devolve ResourceLink
    uri=resource://read_from_http e description=<URL do áudio>; o cliente chama
    resources/read com arguments {url, start, end}; o servidor devolve blob
    base64 da página e, no fim, o marcador de texto [DONE].
    """
    track = registered_track(url)
    if track is None:
        raise PermissionError("URL de áudio não registrada por uma tool recente")
    size = max(1, min((end - start) if end > start else PAGE_SIZE, PAGE_SIZE))
    if url.startswith("own://"):
        rel = urllib.parse.unquote(url[len("own://"):])
        path = (MUSIC_DIR / rel).resolve()
        if MUSIC_DIR.resolve() not in path.parents and path != MUSIC_DIR.resolve():
            raise PermissionError("caminho inválido")
        data = path.read_bytes()[start:start + size]
        return data, track.mime_type, len(data) == 0
    if track.extra.get("radio"):
        # stream ao vivo não tem Range: mantém uma conexão sequencial por URL
        state = RADIO_STREAMS.get(url)
        if state is None or start == 0 or time.time() - state["started"] > RADIO_MAX_SECONDS:
            if state:
                try:
                    state["resp"].close()
                except Exception:
                    pass
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Icy-MetaData": "0"})
            resp = urllib.request.urlopen(req, timeout=20)
            state = {"resp": resp, "started": time.time(), "mime": resp.headers.get_content_type() or "audio/mpeg"}
            RADIO_STREAMS[url] = state
        if time.time() - state["started"] > RADIO_MAX_SECONDS:
            return b"", state["mime"], True
        data = state["resp"].read(size)
        return data, state["mime"], len(data) == 0
    headers = {"Range": f"bytes={start}-{start + size - 1}"}
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, **headers})
    try:
        with urllib.request.urlopen(req, timeout=25) as resp:
            mime = resp.headers.get_content_type() or track.mime_type
            if resp.status == 200 and start > 0:
                # servidor ignorou Range: lê e descarta até o offset (arquivos de música são pequenos)
                remaining = start
                while remaining > 0:
                    chunk = resp.read(min(65536, remaining))
                    if not chunk:
                        return b"", mime, True
                    remaining -= len(chunk)
            data = resp.read(size)
            return data, mime, len(data) == 0
    except urllib.error.HTTPError as exc:
        if exc.code == 416:  # Range além do fim = acabou
            return b"", track.mime_type, True
        raise


def handle_rpc(msg: dict[str, Any]) -> dict[str, Any] | None:
    method = msg.get("method", "")
    msg_id = msg.get("id")
    params = msg.get("params") or {}
    log.info("MCP %s%s", method, f" tool={params.get('name')}" if method == "tools/call" else "")
    if msg_id is None:  # notificação
        return None
    try:
        if method == "initialize":
            result = {
                "protocolVersion": params.get("protocolVersion") or "2024-11-05",
                "capabilities": {"tools": {"listChanged": False}, "resources": {"subscribe": False, "listChanged": False}},
                "serverInfo": {"name": APP_NAME, "version": VERSION},
                "instructions": "Música específica/aleatória legal, rádio pública, lembretes/alarmes falados, notícias atuais, cotações, clima e busca atual para o agente Ivazildo.",
            }
        elif method == "ping":
            result = {}
        elif method == "tools/list":
            result = {"tools": tool_defs()}
        elif method == "tools/call":
            result = call_tool(str(params.get("name") or ""), params.get("arguments") or {})
        elif method == "resources/list":
            result = {"resources": [{"uri": "resource://read_from_http", "name": "Áudio paginado do Ivazildo",
                                     "description": "Use com arguments {url,start,end}; páginas de 100 KiB em blob base64 e [DONE] no fim.",
                                     "mimeType": "audio/mpeg"}]}
        elif method == "resources/templates/list":
            result = {"resourceTemplates": []}
        elif method == "resources/read":
            uri = str(params.get("uri") or "")
            arguments = params.get("arguments") or {}
            url = str(arguments.get("url") or (uri if uri != "resource://read_from_http" else ""))
            start = int(arguments.get("start") or 0)
            end = int(arguments.get("end") or (start + PAGE_SIZE))
            if not url:
                raise ValueError("resources/read sem url do áudio")
            data, mime, done = read_audio_page(url, start, end)
            log.info("resources/read start=%s bytes=%s done=%s", start, len(data), done or not data)
            if done or not data:
                result = {"contents": [{"uri": uri or "resource://read_from_http",
                                        "mimeType": "text/plain", "text": "[DONE]"}]}
            else:
                result = {"contents": [{"uri": uri or "resource://read_from_http", "mimeType": mime,
                                        "blob": base64.b64encode(data).decode("ascii")}]}
        elif method == "prompts/list":
            result = {"prompts": []}
        else:
            return {"jsonrpc": "2.0", "id": msg_id,
                    "error": {"code": -32601, "message": f"método não suportado: {method}"}}
        return {"jsonrpc": "2.0", "id": msg_id, "result": result}
    except PermissionError as exc:
        return {"jsonrpc": "2.0", "id": msg_id, "error": {"code": -32602, "message": str(exc)}}
    except Exception as exc:
        log.exception("erro em %s", method)
        return {"jsonrpc": "2.0", "id": msg_id, "error": {"code": -32603, "message": f"{type(exc).__name__}: {exc}"}}


# --------------------------------------------------------------------------- download progressivo
# v0.7.7 (Joao 16/12: "Tocou so a metade da musica", Cry/ploccc): baixar
# a faixa inteira antes de transcodificar resolveu o corte no meio (a
# origem derrubava a conexao lenta do ffmpeg no ritmo da placa).
# v0.7.8 (Joao 16/12: "Ele quase foi na hora saiu e voltou para o
# relogio", The Smiths): esperar o download inteiro antes do primeiro
# byte estourou o timeout HTTP de 5s do NotifyPlayer da placa
# (kHttpTimeoutMs=5000) e ela desistia sem tocar nada.
# Correcao: download progressivo com retomada por Range em thread,
# comecando ja no register_play (anuncio + polling dao vantagem), e o
# ffmpeg alimentado por pipe a partir do arquivo que ainda esta
# baixando. A origem continua sendo lida rapido (sem o backpressure da
# placa, sem corte no meio) e o primeiro byte de opus sai em ~1-2s.
# Radio ao vivo (sem duracao) continua em streaming direto.
AUDIO_CACHE_DIR = Path(os.getenv("AUDIO_CACHE_DIR", Path(tempfile.gettempdir()) / "ivazildo-audio"))


class TrackDownload:
    """Download de faixa finita em segundo plano, com retomada."""

    def __init__(self, track: Track, key: str):
        self.track = track
        self.key = key
        self.part = AUDIO_CACHE_DIR / f"{key}.part"
        self.final = AUDIO_CACHE_DIR / f"{key}.audio"
        self.ok_file = AUDIO_CACHE_DIR / f"{key}.ok"
        self.total: int | None = None
        self.downloaded = 0
        self.consumed = 0
        self.failed = False
        self.done = threading.Event()
        self.thread: threading.Thread | None = None

    @property
    def complete(self) -> bool:
        return self.done.is_set() and not self.failed and self.final.exists()

    def wait_bytes(self, n: int, timeout: float) -> None:
        deadline = time.time() + timeout
        while time.time() < deadline:
            if self.downloaded >= n or self.done.is_set():
                return
            time.sleep(0.03)


_DOWNLOADS: dict[str, TrackDownload] = {}
_DOWNLOADS_GUARD = threading.Lock()


def start_download(track: Track) -> TrackDownload | None:
    """Inicia (ou reaproveita) o download progressivo da faixa.

    None = nao aplicavel (radio/local/duracao desconhecida): o chamador
    usa streaming direto. Nunca bloqueia quem chama.
    """
    if not track.url.startswith(("http://", "https://")):
        return None
    duration = int(track.duration or 0)
    if not duration or duration > 1200:
        return None  # radio ao vivo / duracao desconhecida: streaming
    key = hashlib.sha256(track.url.encode()).hexdigest()[:24]
    with _DOWNLOADS_GUARD:
        existing = _DOWNLOADS.get(key)
        if existing is not None and not (existing.done.is_set() and existing.failed):
            return existing
        dl = TrackDownload(track, key)
        _DOWNLOADS[key] = dl
        # Poda de registros antigos ja terminados.
        finished = [k for k, v in _DOWNLOADS.items() if v.done.is_set()]
        for old_key in finished[:-20]:
            _DOWNLOADS.pop(old_key, None)
    AUDIO_CACHE_DIR.mkdir(parents=True, exist_ok=True)
    try:
        if dl.final.exists() and dl.ok_file.exists():
            size = dl.final.stat().st_size
            if size == int(dl.ok_file.read_text().strip() or 0) and size >= 50_000:
                dl.total = dl.downloaded = size
                dl.done.set()
                return dl
    except Exception:  # noqa: BLE001
        pass
    if dl.part.exists():
        dl.downloaded = dl.part.stat().st_size  # prefixo valido p/ retomar
    dl.thread = threading.Thread(target=_download_worker, args=(dl,),
                                 name=f"download-{key[:8]}", daemon=True)
    dl.thread.start()
    return dl


def _download_worker(dl: TrackDownload) -> None:
    """Baixa a faixa inteira rapido, retomando por Range se cair."""
    track = dl.track
    deadline = time.time() + 240
    try:
        for attempt in range(1, 9):
            have = dl.part.stat().st_size if dl.part.exists() else 0
            dl.downloaded = have
            if dl.total and have >= dl.total:
                break
            headers = {"User-Agent": USER_AGENT, "Accept-Encoding": "identity"}
            if have:
                headers["Range"] = f"bytes={have}-"
            req = urllib.request.Request(track.url, headers=headers)
            try:
                with urllib.request.urlopen(req, timeout=20) as resp:
                    status = getattr(resp, "status", 200)
                    crange = resp.headers.get("Content-Range", "")
                    m = re.search(r"/(\d+)\s*$", crange)
                    if m:
                        dl.total = int(m.group(1))
                    elif resp.headers.get("Content-Length"):
                        dl.total = have + int(resp.headers["Content-Length"]) if status == 206 \
                            else int(resp.headers["Content-Length"])
                    # Servidor ignorou o Range: pula o prefixo ja baixado
                    # em vez de truncar (o ffmpeg pode ja ter consumido).
                    skip = have if (have and status != 206) else 0
                    with open(dl.part, "ab") as fh:
                        while time.time() < deadline:
                            try:
                                chunk = resp.read(262144)
                            except Exception as exc:  # noqa: BLE001 - IncompleteRead etc.
                                partial = getattr(exc, "partial", b"") or b""
                                if partial:
                                    if skip:
                                        partial = partial[skip:]
                                        skip = 0
                                    if partial:
                                        fh.write(partial)
                                        fh.flush()
                                        have += len(partial)
                                        dl.downloaded = have
                                raise
                            if not chunk:
                                break
                            if skip:
                                if len(chunk) <= skip:
                                    skip -= len(chunk)
                                    continue
                                chunk = chunk[skip:]
                                skip = 0
                            fh.write(chunk)
                            fh.flush()
                            have += len(chunk)
                            dl.downloaded = have
                            if have > 80 * 1024 * 1024:
                                raise ValueError("arquivo grande demais")
            except Exception as exc:  # noqa: BLE001
                code = getattr(exc, "code", None)
                log.warning("download tentativa %s falhou (%s): %s",
                            attempt, track.label, exc)
                if code is not None and 400 <= code < 500 and code not in (408, 429):
                    dl.failed = True  # permanente (ex.: 404): nao retentar
                    return
                if time.time() >= deadline:
                    break
                time.sleep(min(2 * attempt, 6))
                continue
            have = dl.part.stat().st_size if dl.part.exists() else 0
            dl.downloaded = have
            if dl.total is None or have >= dl.total:
                break
            log.warning("download incompleto %s/%s bytes (%s); retomando",
                        have, dl.total, track.label)
        have = dl.part.stat().st_size if dl.part.exists() else 0
        dl.downloaded = have
        if have < 50_000 or (dl.total and have < dl.total):
            dl.failed = True
            log.warning("download desistiu: %s/%s bytes (%s)", have, dl.total, track.label)
            return
        dl.total = have
        dl.part.replace(dl.final)
        dl.ok_file.write_text(str(have))
        log.info("download completo: %s bytes (%s)", have, track.label)
        # Poda simples do cache (arquivos com mais de 6h).
        cutoff = time.time() - 6 * 3600
        for old in AUDIO_CACHE_DIR.iterdir():
            try:
                if old.stat().st_mtime < cutoff:
                    old.unlink()
            except Exception:  # noqa: BLE001
                pass
    except Exception:  # noqa: BLE001
        dl.failed = True
        log.exception("download falhou (%s)", track.label)
    finally:
        dl.done.set()


def _feed_ffmpeg(dl: TrackDownload, stdin: Any) -> None:
    """Alimenta o ffmpeg com o arquivo que ainda esta baixando.

    Le apenas ate dl.downloaded (bytes ja gravados e com flush) e
    espera o download avancar; fecha o stdin no fim para o ffmpeg
    terminar a faixa. Se o download falhar incompleto, fecha mesmo
    assim (toca o que deu, ultimo recurso).
    """
    try:
        fh = None
        while fh is None:
            for path in (dl.part, dl.final):
                try:
                    fh = open(path, "rb")
                    break
                except OSError:
                    pass
            if fh is None:
                if dl.done.is_set():
                    return
                time.sleep(0.03)
        pos = 0
        with fh:
            while True:
                if pos < dl.downloaded:
                    data = fh.read(min(65536, dl.downloaded - pos))
                    if not data:
                        time.sleep(0.02)
                        continue
                    stdin.write(data)
                    stdin.flush()
                    pos += len(data)
                    dl.consumed = pos
                elif dl.done.is_set():
                    if pos >= dl.downloaded:
                        break
                else:
                    time.sleep(0.03)
    except (BrokenPipeError, OSError, ValueError):
        pass
    finally:
        try:
            stdin.close()
        except Exception:  # noqa: BLE001
            pass



# --------------------------------------------------------------------------- Spotify
# v0.8.0 (Joao 16/12, Spotify Premium): modo HomeLyrics -- a musica
# ORIGINAL toca no Spotify do celular e o Ivazildo mostra a letra
# sincronizada na tela (cenas/bonequinhos v19). O servico consulta a
# Web API (currently-playing + progresso), busca a letra no LRCLIB e
# entrega o quadro pronto (anterior/atual/proxima) em /device/next
# com action="spotify"; a placa so desenha, sem audio. Musica por voz
# tem prioridade: comando pendente/lembrete vencem o quadro Spotify.
# Credenciais SO em variaveis de ambiente no Render
# (SPOTIFY_CLIENT_ID / SPOTIFY_CLIENT_SECRET) e o refresh token fica
# no servidor (arquivo local ou SPOTIFY_REFRESH_TOKEN) -- nunca no
# chat nem no GitHub. Login: abrir /spotify/login no celular.
def _clean_credential(value: str) -> str:
    # Colar pelo celular pode trazer espaco/quebra de linha/aspas junto;
    # ID e segredo do Spotify nao tem espaco, entao remove tudo isso.
    return re.sub(r"\s+", "", value.strip().strip("\"'"))


SPOTIFY_CLIENT_ID = _clean_credential(os.getenv("SPOTIFY_CLIENT_ID", ""))
SPOTIFY_CLIENT_SECRET = _clean_credential(os.getenv("SPOTIFY_CLIENT_SECRET", ""))
SPOTIFY_REDIRECT_URI = os.getenv(
    "SPOTIFY_REDIRECT_URI", f"{PUBLIC_BASE_URL}/spotify/callback").strip()
SPOTIFY_TOKEN_FILE = Path(os.getenv(
    "SPOTIFY_TOKEN_FILE", ROOT / "spotify_token.json"))
# v0.8.3 (Joao 16/12: "ta funcionando mais ta meio atrasado a letra"):
# a placa busca quadro a cada 1,5s, entao uma troca de linha espera
# em media 750ms so pelo poll (ate 1,5s no pior caso), mais a entrega
# HTTP e o desenho. Os +400ms da 0.8.0-0.8.2 compensavam so parte.
# v0.8.4 (Joao 16/12 12:54, ja com +1100ms: "ai ta um pouco atrasado
# a letra"): sobra atraso do progress_ms que a Web API reporta
# (ele ja nasce um pouco velho) + TLS/entrega/desenho. +1600ms
# compensa esse resto sem adiantar demais; ajustavel pela variavel
# SPOTIFY_LYRICS_LEAD_MS no Render (0..3000) para o ajuste fino
# final sem trocar o app.py de novo.
# v0.8.5 (Joao 16/12 13:02, ja com +1600ms: "letra ainda um pouco
# atrasada"): +2100ms.
# v0.8.6 (Joao 16/12 15:53, ja com +2100ms: "quando comeca o outro
# verso ele demora 3 segundos para passar"): o progress_ms da Web
# API nasce velho e a placa so via a troca no poll seguinte.
# +3400ms e o quadro passa a levar next_in_ms: o firmware v24
# troca para o verso seguinte sozinho, na hora, sem esperar poll.
# Se adiantar demais, baixar pela variavel SPOTIFY_LYRICS_LEAD_MS
# no Render (ex.: 2800) sem trocar o app.py.
# v0.9.4 (Joao 16/12 19:36, ja com +4250ms da v40: "as vezes a
# letra atrasa"): +4400ms, meio do caminho entre 4250 (atrasa as
# vezes) e 4700 da v39 ("muito a frente"). Firmware v44 tambem
# anda os pedacos do verso um tico mais rapido e faz poll de
# 350ms. Ajuste fino final: variavel SPOTIFY_LYRICS_LEAD_MS.
# v0.9.5 (Joao 17/12 00:13, ja com +4400ms: "ainda ta meio
# atrasado a letra"): +4550ms, entre 4400 e os 4700 que foram
# muito a frente. Firmware v46: pedacos um tico mais rapidos
# (11/7/5/4/4 ticks) e poll de 300ms, sem adiantar o verso
# inteiro. Ajuste fino: variavel SPOTIFY_LYRICS_LEAD_MS.
# 0.9.8 (17/12, Joao: letra um pouco adiantada na v56):
# lead 4550 -> 3950 (-600ms, letra muito a frente). Firmware nao soma nada.
# 0.9.10 (17/12, Joao: 3950 adiantada, 3450 atrasada):
# lead 3700, meio-termo. Firmware nao soma nada.
# 0.9.11 (17/12, Joao: 3700 ainda muito a frente):
# lead 3550 (-150ms). Firmware nao soma nada.
# 0.9.12 (17/12, auditoria ponta a ponta, letra ainda a frente):
# DUPLA COMPENSACAO achada: (1) o servico ignorava o campo
# timestamp do Spotify e ancorava o progress_ms na chegada,
# como se ele fosse "de agora"; (2) o firmware somava RTT/2
# inteiro, mas o RTT inclui a consulta do servico ao Spotify
# ANTES de gerar o quadro, entao o progress ja nascia fresco
# no fim da requisicao e o RTT/2 adiantava de novo (variavel,
# por isso ora adiantava ora atrasava). Correcao: servico usa
# timestamp (idade real do progress, teto 3s), firmware v60
# limita a compensacao de entrega a 150ms, e o lead cai para
# 3200ms (so o atraso de reporte do aparelho/Bluetooth).
# 0.9.13 (17/12, Joao: v60/0.9.12 quase bom, um pouquinho
# adiantado ainda em algumas partes): lead 3200 -> 3000 (-200ms).
# 0.9.14 (17/12, Joao: pequeno atraso): lead 3000 -> 3100 (+100ms).
# 0.9.15 (17/12, Joao: um pouco a frente): lead 3100 -> 3050 (-50ms).
# 0.9.16 (17/12, Joao: ainda adiantando quase 2 segundos):
# lead 3050 -> 1550 (-1500ms). DESCARTADA sem uso: o video
# mostrou que nao era adiantamento geral -- um verso era
# PULADO e o seguinte entrava no tempo certo.
# 0.9.17: lead volta a 3050 e a correcao e fila de versos
# (servico manda os proximos; firmware v64 mostra todos em
# sequencia com tempo minimo, sem salto).
# 0.9.18: fila com anteriores p/ recuperar versos do meio.
# 0.9.19 (Joao na v65: letra rapida demais, passa antes do
# cantor): lead 3050 -> 2050.
# 0.9.20: base enviada pelo Joao (app__2__0_frjq.py) -- juncao
# de versos curtos no normalize (700ms, max 56 letras ~2
# linhas grandes) adotada como esta; lead do arquivo dele era
# 3050, mas mantido 2050 pelo veredito "rapida demais" acima.
# Firmware v66: um verso por vez grande, so no start_ms, nunca
# antes, texto exato max 2 linhas; atrasados em sequencia
# um/tela min 450ms ate a posicao real, nunca empilhar; salto
# >6s direto ao atual sem fila; nunca acumula atraso.
# 0.9.21 (Joao na v66/0.9.20: letra ainda a frente):
# lead 2050 -> 1050 (-1000ms); regras da letra preservadas.
# 0.9.22 (Joao na v66/0.9.21: letra um pouquinho rapida demais,
# nao casa com o cantor): lead 1050 -> 550 (-500ms); regras da
# 0.9.26 (Joao 18/12, letra ainda adiantada): lead 250 -> 0ms.
# 0.9.27 (Joao 18/12, video v82 lead 0: letra ainda antes da
# cantora, frases entram cedo): lead 0 -> -600ms (atrasa a
# letra). Faixa permitida -2000..6000. ATENCAO: se a variavel
# SPOTIFY_LYRICS_LEAD_MS estiver definida no Render, ela
# prevalece sobre este padrao - apagar/zerar a variavel ou
# definir -600 nela, senao o adiantamento continua.
# 0.9.25 (Joao 18/12, video v71 letra um pouco a frente):
# lead 550 -> 250 (-300ms); resto preservado.
# letra preservadas.
try:
    SPOTIFY_LYRICS_LEAD_MS = max(-2000, min(6000, int(
        os.getenv("SPOTIFY_LYRICS_LEAD_MS", "-600"))))
except ValueError:
    SPOTIFY_LYRICS_LEAD_MS = -600
# v0.8.7 (Joao 16/12 16:26: "ta cortando alguns pedacos das
# musicas"): +3400ms mostrava o verso bem antes de ser cantado e
# linhas curtas sumiam entre polls (pulo/corte). Com a troca local
# v24 + poll de 0,8s o lead volta a 2600ms e o firmware segura cada
# verso por ~1s com fila anti-pulo.
# Cache curto: com poll de 1,5s, cache de 2s fazia metade dos quadros
# sair de estado velho extrapolado; 0,9s garante consulta fresca a
# cada poll da placa (40/min, tranquilo no limite da Web API).
SPOTIFY_STATE_CACHE_S = 0.9
_SPOTIFY_LOCK = threading.Lock()
_SPOTIFY: dict[str, Any] = {
    "access_token": "", "access_expires": 0.0,
    "refresh_token": os.getenv("SPOTIFY_REFRESH_TOKEN", "").strip(),
    "oauth_state": "", "state_cache": None, "state_at": 0.0,
    "lyrics_track_id": "", "lyrics_lines": [],
    "last_error": None, "connected": False, "now": None,
    "last_oauth_error": None, "last_oauth_at": None,
}
if not _SPOTIFY["refresh_token"]:
    try:
        _SPOTIFY["refresh_token"] = str(
            json.loads(SPOTIFY_TOKEN_FILE.read_text()).get("refresh_token") or "")
    except Exception:  # noqa: BLE001
        pass


# v0.9.6 (Joao 17/12: "a letra ou adianta ou atrasa"): a constante unica
# SPOTIFY_LYRICS_LEAD_MS foi subindo na tentativa e erro (400 -> 4550) e
# nunca fecha, porque o erro NAO e constante:
#  1) cada consulta ao Spotify devolve um progress_ms com jitter proprio
#     (o quadro "pula" um pouco pra frente/tras a cada poll);
#  2) cada musica tem um offset diferente (a letra do LRCLIB e de outra
#     versao/masterizacao; intro, remaster, ao vivo).
# Correcao: (a) RELOGIO LOCAL suavizado: o servico guarda um ancora
# (progresso, instante) e anda com o relogio do servidor; cada consulta
# nova so empurra a ancora devagar (SPOTIFY_SLEW, max SPOTIFY_SLEW_MAX_MS
# por consulta). Salto > SPOTIFY_SEEK_JUMP_MS = seek/retomada: reancora.
# (b) AJUSTE POR MUSICA, salvo em arquivo: pagina /spotify/sync (botoes
# +/-), endpoint /spotify/nudge?ms=300 e tool de voz adjust_lyrics_sync.
# O LEAD global continua como base; o ajuste por musica soma em cima.
SPOTIFY_OFFSETS_FILE = Path(os.getenv(
    "SPOTIFY_OFFSETS_FILE", ROOT / "spotify_offsets.json"))
SPOTIFY_SEEK_JUMP_MS = 2500
SPOTIFY_SLEW = 0.15
SPOTIFY_SLEW_MAX_MS = 120
SPOTIFY_TRACK_OFFSET_LIMIT_MS = 6000
_TRACK_OFFSETS: dict[str, int] = {}
try:
    _TRACK_OFFSETS = {str(k): int(v) for k, v in
                      json.loads(SPOTIFY_OFFSETS_FILE.read_text()).items()}
except Exception:  # noqa: BLE001
    pass
_CLOCK: dict[str, Any] = {"track_id": "", "progress": 0.0, "at": 0.0,
                          "playing": False}
_JITTER: list[int] = []   # erro (ms) de cada consulta contra o relogio local


def _save_offsets() -> None:
    try:
        SPOTIFY_OFFSETS_FILE.write_text(json.dumps(_TRACK_OFFSETS))
    except Exception:  # noqa: BLE001
        log.warning("nao consegui guardar os ajustes de letra por musica")


def track_offset_ms(track_id: str) -> int:
    return int(_TRACK_OFFSETS.get(track_id, 0))


def spotify_nudge(delta_ms: int | None = None, set_ms: int | None = None,
                  reset: bool = False) -> dict[str, Any]:
    """Ajusta a sincronia da musica ATUAL. + = letra aparece mais cedo."""
    tid = str(_SPOTIFY.get("lyrics_track_id") or "")
    if not tid:
        return {"ok": False, "error": "nenhuma musica do Spotify ativa"}
    lim = SPOTIFY_TRACK_OFFSET_LIMIT_MS
    cur = track_offset_ms(tid)
    if reset:
        new = 0
    elif set_ms is not None:
        new = set_ms
    else:
        new = cur + int(delta_ms or 0)
    new = max(-lim, min(lim, int(new)))
    if new:
        _TRACK_OFFSETS[tid] = new
    else:
        _TRACK_OFFSETS.pop(tid, None)
    _save_offsets()
    log.info("LETRA ajuste por musica %s: %+dms (era %+dms)", tid, new, cur)
    return {"ok": True, "track_id": tid, "track": LAST_LYRICS.get("track"),
            "offset_ms": new, "previous_ms": cur,
            "lead_ms": SPOTIFY_LYRICS_LEAD_MS}


def _clock_update(state: dict[str, Any], t_arrival: float) -> None:
    """Atualiza o relogio local com uma consulta NOVA ao Spotify."""
    c = _CLOCK
    tid = str(state.get("track_id") or "")
    if not state.get("is_playing"):
        c["playing"] = False
        return
    p = float(state.get("progress_ms") or 0)
    if (not c["playing"]) or c["track_id"] != tid:
        c.update(track_id=tid, progress=p, at=t_arrival, playing=True)
        del _JITTER[:]
        return
    predicted = c["progress"] + (t_arrival - c["at"]) * 1000.0
    err = p - predicted
    _JITTER.append(int(err))
    del _JITTER[:-30]
    if abs(err) > SPOTIFY_SEEK_JUMP_MS:      # seek / retomada: reancora
        c.update(progress=p, at=t_arrival)
    else:                                    # jitter: empurra devagar
        corr = max(-SPOTIFY_SLEW_MAX_MS, min(SPOTIFY_SLEW_MAX_MS, err * SPOTIFY_SLEW))
        c["progress"] = predicted + corr
        c["at"] = t_arrival


def _clock_progress(track_id: str, now: float) -> int | None:
    c = _CLOCK
    if not c["playing"] or c["track_id"] != track_id:
        return None
    return int(c["progress"] + (now - c["at"]) * 1000.0)


def _spotify_save_refresh(token: str) -> None:
    _SPOTIFY["refresh_token"] = token
    try:
        SPOTIFY_TOKEN_FILE.write_text(json.dumps({"refresh_token": token}))
        SPOTIFY_TOKEN_FILE.chmod(0o600)
    except Exception:  # noqa: BLE001
        log.warning("nao consegui guardar o refresh token do Spotify em arquivo")


class SpotifyTokenError(Exception):
    """Erro seguro da troca de token: so codigo/descricao do Spotify,
    nunca segredo, codigo de autorizacao nem token."""

    def __init__(self, code: str, description: str = "",
                 http_status: int | None = None):
        self.code = re.sub(r"[^A-Za-z0-9_.-]", "", code or "erro")[:60]
        self.description = re.sub(r"[\r\n]+", " ", description or "")[:200]
        self.http_status = http_status
        super().__init__(self.code)

    def safe(self) -> str:
        http = f" HTTP {self.http_status}" if self.http_status else ""
        desc = f": {self.description}" if self.description else ""
        return f"{self.code}{http}{desc}"


def _spotify_token_request(form: dict[str, str]) -> dict[str, Any]:
    data = urllib.parse.urlencode(form).encode()
    basic = base64.b64encode(
        f"{SPOTIFY_CLIENT_ID}:{SPOTIFY_CLIENT_SECRET}".encode()).decode()
    req = urllib.request.Request(
        "https://accounts.spotify.com/api/token", data=data, method="POST",
        headers={"Authorization": f"Basic {basic}",
                 "Content-Type": "application/x-www-form-urlencoded",
                 "User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            return json.loads(resp.read().decode("utf-8", "replace"))
    except urllib.error.HTTPError as exc:
        # v0.8.1: antes o corpo do erro era jogado fora e a pagina so
        # dizia "confira o Redirect URI" (diagnostico errado). Agora o
        # codigo real (invalid_client/invalid_grant/...) aparece seguro.
        code, description = f"http_{exc.code}", ""
        try:
            payload = json.loads(exc.read().decode("utf-8", "replace"))
            if isinstance(payload, dict):
                code = str(payload.get("error") or code)
                description = str(payload.get("error_description") or "")
        except Exception:  # noqa: BLE001
            pass
        raise SpotifyTokenError(code, description, exc.code) from None
    except urllib.error.URLError as exc:
        raise SpotifyTokenError(
            "rede", type(exc.reason).__name__) from None


def _spotify_access_token() -> str:
    if not (SPOTIFY_CLIENT_ID and SPOTIFY_CLIENT_SECRET
            and _SPOTIFY["refresh_token"]):
        return ""
    with _SPOTIFY_LOCK:
        if _SPOTIFY["access_token"] and time.time() < _SPOTIFY["access_expires"] - 60:
            return str(_SPOTIFY["access_token"])
        try:
            tok = _spotify_token_request({
                "grant_type": "refresh_token",
                "refresh_token": str(_SPOTIFY["refresh_token"])})
        except SpotifyTokenError as exc:
            _SPOTIFY["last_error"] = f"refresh: {exc.safe()}"
            _SPOTIFY["connected"] = False
            log.warning("Spotify refresh falhou: %s", exc.safe())
            return ""
        except Exception as exc:  # noqa: BLE001
            _SPOTIFY["last_error"] = f"refresh: {type(exc).__name__}"
            _SPOTIFY["connected"] = False
            log.warning("Spotify refresh falhou: %s", type(exc).__name__)
            return ""
        _SPOTIFY["access_token"] = str(tok.get("access_token") or "")
        _SPOTIFY["access_expires"] = time.time() + float(tok.get("expires_in") or 3600)
        if tok.get("refresh_token"):
            _spotify_save_refresh(str(tok["refresh_token"]))
        _SPOTIFY["connected"] = bool(_SPOTIFY["access_token"])
        _SPOTIFY["last_error"] = None
        return str(_SPOTIFY["access_token"])


def spotify_now_playing() -> dict[str, Any] | None:
    """O que esta tocando na conta (cache curto, progresso extrapolado)."""
    token = _spotify_access_token()
    if not token:
        return None
    now = time.time()
    cached = _SPOTIFY["state_cache"]
    if cached is not None and now - float(_SPOTIFY["state_at"]) < SPOTIFY_STATE_CACHE_S:
        state = dict(cached)
    else:
        try:
            req = urllib.request.Request(
                "https://api.spotify.com/v1/me/player/currently-playing"
                "?additional_types=track",
                headers={"Authorization": f"Bearer {token}",
                         "User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=10) as resp:
                raw = resp.read()
            data = json.loads(raw.decode("utf-8", "replace")) if raw else {}
        except urllib.error.HTTPError as exc:
            if exc.code == 401:
                _SPOTIFY["access_token"] = ""
                _SPOTIFY["access_expires"] = 0.0
            _SPOTIFY["last_error"] = f"currently-playing HTTP {exc.code}"
            return None
        except Exception as exc:  # noqa: BLE001
            _SPOTIFY["last_error"] = f"currently-playing: {type(exc).__name__}"
            return None
        item = data.get("item") or {}
        if not item or item.get("type") not in (None, "track"):
            state = {"is_playing": False}
        else:
            artists = ", ".join(str(a.get("name") or "")
                                for a in item.get("artists") or [] if a.get("name"))
            artist_ids = [str(a.get("id") or "")
                          for a in item.get("artists") or [] if a.get("id")]
            # 0.9.12: progress_ms vale para o instante do campo
            # timestamp (epoch ms), nao para a chegada aqui.
            # Soma a idade real (teto 3s contra timestamp velho
            # de pausa/troca) para ancorar o relogio no ponto
            # certo; sem timestamp, idade 0 (comportamento antigo).
            _ts = int(data.get("timestamp") or 0)
            _age_ms = 0
            if _ts > 0 and data.get("is_playing"):
                _age_ms = max(0, min(3000,
                                     int(time.time() * 1000) - _ts))
            _SPOTIFY["progress_age_ms"] = _age_ms
            state = {
                "is_playing": bool(data.get("is_playing")),
                "track_id": str(item.get("id") or ""),
                "title": str(item.get("name") or ""),
                "artist": artists,
                "artist_id": artist_ids[0] if artist_ids else "",
                "duration_ms": int(item.get("duration_ms") or 0),
                "progress_ms": int(data.get("progress_ms") or 0) + _age_ms,
            }
        _SPOTIFY["state_cache"] = dict(state)
        # v0.8.3: ancora o progresso na CHEGADA da resposta, nao no
        # inicio da consulta (antes o quadro fresco saia atrasado pelo
        # tempo da chamada ao Spotify e o cache extrapolava de um
        # ponto errado, oscilando a sincronia).
        _SPOTIFY["state_at"] = time.time()
        _clock_update(state, float(_SPOTIFY["state_at"]))
        _SPOTIFY["connected"] = True
        _SPOTIFY["last_error"] = None
    if state.get("is_playing"):
        # Extrapola entre consultas: a placa recebe o progresso de
        # agora, nao o da ultima consulta (letra no tempo).
        smooth = _clock_progress(str(state.get("track_id") or ""), time.time())
        if smooth is not None:
            state["progress_ms"] = smooth
        else:
            elapsed_ms = max(0, int(
                (time.time() - float(_SPOTIFY["state_at"])) * 1000))
            state["progress_ms"] = int(state.get("progress_ms") or 0) + elapsed_ms
    _SPOTIFY["now"] = (f"{state.get('title')} — {state.get('artist')}"
                       if state.get("is_playing") else None)
    return state



# v0.8.7 (Joao 16/12 16:28: traducao da letra em ingles em texto
# pequeno): traducao PT da linha atual/proxima, em cache, buscada em
# segundo plano (nunca trava o quadro; sem traducao pronta o campo
# vai vazio e entra no poll seguinte). So quando a letra nao parece
# portugues. Endpoint publico do Google Tradutor, timeout curto,
# janela de versos numa requisicao so.
_TRANSLATION_CACHE: dict[str, str] = {}
_TRANSLATION_PENDING: set[str] = set()
_TRANSLATION_LOCK = threading.Lock()
_PT_WORDS = {"de", "que", "eu", "voce", "não", "nao", "para", "com", "uma",
             "meu", "minha", "seu", "sua", "amor", "coração", "coracao",
             "quando", "onde", "como", "mais", "muito", "estou", "está",
             "esta", "são", "sao", "foi", "ser", "ter", "dia", "noite"}
_EN_WORDS = {"the", "and", "you", "your", "love", "heart", "when", "where",
             "what", "with", "this", "that", "have", "will", "never",
             "always", "cause", "can't", "don't", "i'm", "it's", "me",
             "my", "we", "all", "day", "night", "time", "feel", "know"}


def _looks_portuguese(texts: list[str]) -> bool:
    joined = " ".join(texts).lower()
    words = re.findall(r"[a-zà-ÿ']+", joined)
    if not words:
        return True
    pt = sum(1 for w in words if w in _PT_WORDS)
    en = sum(1 for w in words if w in _EN_WORDS)
    pt += sum(2 for ch in joined if ch in "ãõç")
    return pt >= en


def _translate_window(texts: list[str]) -> None:
    try:
        query = "\n".join(texts)
        url = ("https://translate.googleapis.com/translate_a/single"
               "?client=gtx&sl=auto&tl=pt&dt=t&q=" + urllib.parse.quote(query))
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        try:
            with urllib.request.urlopen(req, timeout=6) as resp:
                data = json.loads(resp.read().decode("utf-8", "replace"))
        except Exception:
            time.sleep(1.5)  # 429 transitorio: uma segunda chance
            with urllib.request.urlopen(req, timeout=6) as resp:
                data = json.loads(resp.read().decode("utf-8", "replace"))
        translated = "".join(str(seg[0]) for seg in (data[0] or []) if seg)
        parts = [p.strip() for p in translated.split("\n")]
        with _TRANSLATION_LOCK:
            if len(parts) == len(texts):
                for src, dst in zip(texts, parts):
                    if dst and dst.lower() != src.strip().lower():
                        _TRANSLATION_CACHE[src] = dst[:120]
            elif len(texts) == 1 and translated.strip():
                dst = translated.strip()
                if dst.lower() != texts[0].strip().lower():
                    _TRANSLATION_CACHE[texts[0]] = dst[:120]
    except Exception as exc:  # noqa: BLE001 - traducao e opcional
        # v0.8.8: Google 429 deixava a traducao invisivel (foto Joao
        # 16:48). Fallback MyMemory linha a linha, tambem em background.
        log.warning("Traducao Google falhou (%s); tentando fallback",
                    type(exc).__name__)
        for src in texts:
            try:
                url = ("https://api.mymemory.translated.net/get?q="
                       + urllib.parse.quote(src)
                       + "&langpair=en|pt-BR")
                req = urllib.request.Request(
                    url, headers={"User-Agent": "Mozilla/5.0"})
                with urllib.request.urlopen(req, timeout=6) as resp:
                    data = json.loads(resp.read().decode("utf-8", "replace"))
                dst = str((data.get("responseData") or {})
                          .get("translatedText") or "").strip()
                if dst and dst.lower() != src.strip().lower():
                    with _TRANSLATION_LOCK:
                        _TRANSLATION_CACHE[src] = dst[:120]
            except Exception:  # noqa: BLE001
                pass
    finally:
        with _TRANSLATION_LOCK:
            for src in texts:
                _TRANSLATION_PENDING.discard(src)


def lyric_translations(lines: list, idx: int) -> tuple[str, str]:
    """(traducao atual, traducao proxima); dispara busca em background."""
    if idx < 0 or not lines:
        return "", ""
    window = [str(lines[i][1]).strip()
              for i in range(max(0, idx - 1), min(len(lines), idx + 6))]
    window = [t for t in window if t]
    if not window or _looks_portuguese(window):
        return "", ""
    current = str(lines[idx][1]).strip()
    nxt = str(lines[idx + 1][1]).strip() if idx + 1 < len(lines) else ""
    with _TRANSLATION_LOCK:
        missing = [t for t in window
                   if t not in _TRANSLATION_CACHE and t not in _TRANSLATION_PENDING]
        for t in missing:
            _TRANSLATION_PENDING.add(t)
        result = (_TRANSLATION_CACHE.get(current, ""),
                  _TRANSLATION_CACHE.get(nxt, ""))
    if missing:
        threading.Thread(target=_translate_window, args=(missing,),
                         daemon=True).start()
    return result


# v0.8.9 (Joao 16/12 16:59: "nao e para ser sempre a mesma
# historia, tem que variar de acordo com a musica"): o servico
# classifica o TEMA da historia pelo titulo/artista/genero do
# artista (Spotify) e pelas palavras da letra inteira, e a CENA
# de cada verso pelas palavras do verso atual/proximo. O quadro
# leva story_theme/story_scene/next_story_scene; o firmware v29
# desenha capitulos de silhueta diferentes por tema (amor,
# saudade, festa, estrada, mar, cidade, manha, chuva, sonho,
# palco) e gira capitulos relacionados do tema da musica.
STORY_THEMES = ("amor", "saudade", "festa", "estrada", "mar",
                "cidade", "manha", "chuva", "sonho", "palco")
_STORY_WORDS: dict[str, tuple[str, ...]] = {
    "amor": ("amor", "love", "coracao", "heart", "beij", "kiss",
             "apaixon", "namor", "abrac", "hug", "holding", "linda",
             "beautiful", "pretty", "querida", "darling", "amante",
             "romance", "in love", "te amo", "i love", "amar"),
    "saudade": ("saudade", "miss you", "missing", "adeus", "goodbye",
                "longe", "far away", "sozinh", "lonely", "chor",
                "cry", "tears", "lagrim", "partiu", "foi embora",
                "lembranc", "memory", "yesterday", "ontem", "relogio",
                "clock", "sem voce", "without you", "triste", "sad",
                "perdid", "lost", "tempo que passou"),
    "festa": ("festa", "party", "danc", "dance", "baile", "carnaval",
              "balada", "club", "pula", "jump", "celebr", "aniversario",
              "birthday", "confete", "confetti", "funk", "alegria",
              "happy", "feliz", "vamos", "tonight we", "dancing"),
    "estrada": ("estrada", "road", "highway", "viagem", "travel",
                "carro", "dirig", "drive", "driving", "caminho",
                "journey", "trem", "train", "aviao", "plane", "destino",
                "destination", "rodovia", "volante", "on the road",
                "partir", "leaving", "runaway", "fugir"),
    "mar": ("mare", "oceano", "ocean", "praia", "beach", "onda",
            "wave", "barco", "boat", "sail", "farol", "lighthouse",
            "areia", "sand", "mar ", "sea ", "ilha", "island",
            "naveg", "porto", "harbor", "cais", "sal do mar"),
    "cidade": ("cidade", "city", "rua", "street", "neon", "predio",
               "building", "downtown", "taxi", "metro", "avenida",
               "avenue", "calcada", "sidewalk", "luzes", "lights",
               "noite", "night", "midnight", "meia-noite", "urbano"),
    "manha": ("amanhec", "manha", "morning", "sunrise", "acord",
              "wake up", "waking", "cafe", "coffee", "nascer do sol",
              "dia novo", "new day", "sol nascendo", "madrugada",
              "girassol", "sunflower"),
    "chuva": ("chuva", "rain", "tempestade", "storm", "guarda-chuva",
              "umbrella", "molhad", "wet", "trovao", "thunder",
              "relampago", "lightning", "nublado", "cloudy", "gotas",
              "drops", "pingo", "encharc"),
    "sonho": ("sonho", "dream", "dorm", "sleep", "estrela", "star",
              "lua", "moon", "ceu", "sky", "nuvem", "cloud",
              "voando", "flying", "flutu", "float", "imagin",
              "fantasia", "magia", "magic", "universo", "universe",
              "neve ", "snow", "chale", "cabana", "alaska", "inverno", "winter", "frio", "cold",
              "natal", "christmas"),
    "palco": ("palco", "stage", "microfone", "microphone", "guitarra",
              "guitar", "violao", "cantando", "singing", "banda",
              "band", "aplauso", "crowd", "plateia", "holofote",
              "spotlight", "show", "rock", "musica", "music", "song",
              "cancao", "melodia", "melody"),
}
_STORY_GENRES: dict[str, tuple[str, ...]] = {
    "festa": ("funk", "dance", "edm", "house", "techno", "disco",
              "samba", "pagode", "axe", "forro", "piseiro"),
    "palco": ("rock", "metal", "punk", "indie", "grunge", "hardcore"),
    "cidade": ("jazz", "blues", "bossa", "mpb", "soul", "r&b", "rap",
               "hip hop", "trap"),
    "estrada": ("folk", "country", "americana", "bluegrass"),
    "mar": ("reggae", "surf", "dub"),
    "sonho": ("lo-fi", "lofi", "ambient", "chill", "piano",
              "classical", "classica", "instrumental"),
    "amor": ("romantico", "romantic", "bolero"),
    "saudade": ("fado", "chorinho", "sertanejo", "modao"),
}
_ARTIST_GENRES: dict[str, list[str]] = {}


def _story_hits(text: str, words: tuple[str, ...]) -> int:
    t = " " + norm(text) + " "
    return sum(1 for w in words if re.search(r"\b" + re.escape(w), t))


def story_theme_for(title: str, artist: str, genres: list[str],
                    lines: list) -> str:
    """Tema da historia da musica (titulo/genero/letra inteira)."""
    scores = {theme: 0 for theme in STORY_THEMES}
    genre_text = " ".join(genres)
    lyric_texts = [str(t) for _ms, t in (lines or [])]
    for theme, words in _STORY_WORDS.items():
        scores[theme] += 6 * _story_hits(title, words)
        scores[theme] += 1 * _story_hits(artist, words)
        # letra: conta versos com a palavra (teto pra refrão repetido
        # nao esmagar o resto), peso menor que o titulo.
        scores[theme] += min(12, sum(
            1 for lt in lyric_texts if _story_hits(lt, words)))
    for theme, words in _STORY_GENRES.items():
        if genre_text:
            scores[theme] += 2 * _story_hits(genre_text, words)
    best = max(STORY_THEMES, key=lambda th: scores[th])
    if scores[best] >= 2:
        return best
    # Sem pista forte: varia pela musica (hash estavel do titulo+
    # artista), pra duas musicas diferentes nao contarem a mesma
    # historia generica.
    seed = norm(f"{title} {artist}")
    return STORY_THEMES[sum(seed.encode()) % len(STORY_THEMES)]


def story_scene_for(current: str, nxt: str, theme: str) -> str:
    """Cena do verso (0.9.24, historia do Joao): a cena so muda
    com palavra FORTE do verso atual (2+ pistas, ou 1 pista +
    confirmacao no proximo); pista fraca mantem o tema da
    musica, pra cena nao piscar verso a verso. Valores sempre
    em STORY_THEMES: amor saudade festa estrada mar cidade
    manha chuva sonho palco."""
    if theme not in STORY_THEMES:
        theme = "palco"
    best, best_score = theme, 3
    for cand, words in _STORY_WORDS.items():
        score = 2 * _story_hits(current, words) + _story_hits(nxt, words)
        if score > best_score:
            best, best_score = cand, score
    return best


def story_seed_for(title: str, artist: str) -> int:
    """Semente estavel da musica (variacoes por tema no firmware
    sem repetir a mesma cara em musicas diferentes)."""
    seed = norm(f"{title} {artist}")
    return sum((i + 1) * b for i, b in enumerate(seed.encode())) % 100000


# v0.9.7 (Joao 17/12: "nao repetir a mesma animacao; diferente quando for
# outra musica", referencia love_me_not_oled_Animation.ino = tipografia
# cinetica baked para UMA musica): "DIRETOR" por musica. O servidor
# escolhe, por faixa, um ESTILO (fonte, inclinacao, efeitos-assinatura,
# motivos) com semente estavel (mesma musica = mesma animacao; musica
# diferente = outra) e, por verso, o EFEITO/MOTIVO. O quadro leva
# "kin"/"next_kin"; firmware antigo ignora (campos extras). Efeitos:
# stack, zoom, tilt_slide, stretch, scatter, glitch, flash, motif_side.
import hashlib as _kin_hashlib, random as _kin_random, unicodedata as _kin_ud

KIN_EFFECTS = ["stack", "zoom", "tilt_slide", "stretch", "scatter", "glitch", "flash", "motif_side"]
KIN_FONTS = ["slant", "upright", "wide"]
KIN_MOTIFS = ["heart", "heart_break", "moon", "clock", "sun", "star", "rain", "note", "couple"]

# palavra-chave (inicio da palavra, sem acento) -> motivo desenhado
KIN_MOTIF_WORDS = {
    "heart_break": ["quebr", "adeus", "leave", "goodbye", "partir", "deix", "break", "broke", "sorry", "perd"],
    "heart": ["amor", "love", "coracao", "heart", "beij", "kiss", "paix", "querid", "holding", "abrac"],
    "moon": ["noite", "night", "lua", "moon", "sonh", "dream", "sleep", "dorm", "escur", "dark"],
    "clock": ["tempo", "time", "hora", "hour", "espera", "wait", "relog", "clock", "minut", "agora", "now"],
    "sun": ["sol", "sun", "dia", "day", "manha", "morning", "luz", "light", "verao", "summer"],
    "star": ["estrela", "star", "ceu", "sky", "brilh", "shine", "magia", "magic"],
    "rain": ["chuva", "rain", "choro", "cry", "lagrim", "tear", "trist", "sad", "dor", "pain"],
    "note": ["cant", "sing", "song", "musica", "music", "danc", "dance", "voz", "voice", "melod"],
    "couple": ["nos", "we", "junto", "together", "contigo", "with", "casal", "us", "voce e eu"],
}


def _kin_norm(s):
    s = _kin_ud.normalize("NFD", s.lower())
    return "".join(c for c in s if _kin_ud.category(c) != "Mn")


def _kin_rng(*parts):
    h = _kin_hashlib.sha256("|".join(str(p) for p in parts).encode()).hexdigest()
    return _kin_random.Random(int(h[:16], 16))


def kin_motif_for(text):
    words = re.findall(r"[a-z0-9']+", _kin_norm(text))
    best, score = None, 0
    for m, stems in KIN_MOTIF_WORDS.items():
        s = sum(1 for w in words for st in stems if (w == st if len(st) <= 3 else w.startswith(st)))
        if s > score:
            best, score = m, s
    return best


def kin_style_pack(track_id, title="", artist="", theme="", lines=()):
    r = _kin_rng("pack", track_id or f"{title}|{artist}")
    sig = r.sample(KIN_EFFECTS, 4)                       # 4 efeitos "assinatura" da musica
    return {
        "seed": _kin_hashlib.sha256((track_id or title).encode()).hexdigest()[:8],
        "font": r.choice(KIN_FONTS),
        "tilt": r.choice([-14, -10, -7, 7, 10, 14]),
        "weights": {e: (3.0 if e in sig else 1.0) for e in KIN_EFFECTS},
        "signature": sig,
        "motifs": r.sample(KIN_MOTIFS, 4),
        "glitch_q": round(r.uniform(0.05, 0.3), 2),
        "tempo": round(r.uniform(0.9, 1.15), 2),
        "entry": r.choice(["pop", "slide", "drop"]),
        "align": r.choice(["left", "center"]),
        "theme": theme,
    }


def kin_direct(lines, pack):
    """lines = [(ms, texto)] -> lista de decisoes (uma por verso)."""
    plan, hist = [], []
    for i, (t0, text) in enumerate(lines):
        t1 = lines[i + 1][0] if i + 1 < len(lines) else t0 + 3000
        dur = max(300, t1 - t0)
        words = re.findall(r"[^\s]+", text)
        n = len(words)
        r = _kin_rng(pack["seed"], i)
        w = dict(pack["weights"])
        # regras de adequacao (do video de referencia)
        if n <= 2:
            w["zoom"] *= 3; w["flash"] *= 2.5; w["stack"] *= .3; w["tilt_slide"] *= .2
        elif n <= 5:
            w["stack"] *= 2; w["tilt_slide"] *= 1.5; w["scatter"] *= 1.3
        else:
            w["tilt_slide"] *= 3; w["stack"] *= .6; w["zoom"] *= .1; w["flash"] *= .2
        if "?" in text:
            w["glitch"] *= 4; w["stretch"] *= 2
        if "!" in text:
            w["flash"] *= 3
        if dur < 1200:
            w["zoom"] *= 2; w["flash"] *= 2; w["scatter"] *= .3
        motif = kin_motif_for(text)
        recent_motif = any(h.get("motif") for h in hist[-2:])
        if motif and not recent_motif and r.random() < .85:
            w["motif_side"] *= 6
        else:
            w["motif_side"] *= .05
            motif = None
        for h in hist[-1:]:                         # nunca o mesmo efeito 2x seguidas
            w[h["effect"]] *= .05
        for e in {h["effect"] for h in hist[-4:] if sum(1 for x in hist[-4:] if x["effect"] == h["effect"]) >= 2}:
            w[e] *= .3                              # nem mais de 2 nos ultimos 4
        if r.random() > pack["glitch_q"] * 2 and "glitch" in w and "?" not in text:
            w["glitch"] *= .2
        effects = list(w)
        eff = r.choices(effects, [w[e] for e in effects])[0]
        if eff == "motif_side" and not motif:
            motif = r.choice(pack["motifs"])
        d = {"i": i, "t": t0, "dur": dur, "effect": eff, "motif": motif if eff == "motif_side" else None,
             "tilt": pack["tilt"] + r.choice([-3, 0, 3]), "font": pack["font"],
             "align": pack["align"] if eff in ("stack", "motif_side") else "center",
             "entry": pack["entry"], "tempo": pack["tempo"],
             "big": [k for k, wd in enumerate(words) if len(re.sub(r"\W", "", wd)) <= 3 and k][:2]}
        plan.append(d); hist.append(d)
    return plan


def _spotify_artist_genres(artist_id: str) -> list[str]:
    """Generos do artista (cache; falha = lista vazia, sem travar)."""
    if not artist_id:
        return []
    if artist_id in _ARTIST_GENRES:
        return _ARTIST_GENRES[artist_id]
    genres: list[str] = []
    try:
        token = _spotify_access_token()
        if token:
            req = urllib.request.Request(
                f"https://api.spotify.com/v1/artists/{artist_id}",
                headers={"Authorization": f"Bearer {token}",
                         "User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=5) as resp:
                data = json.loads(resp.read().decode("utf-8", "replace"))
            genres = [str(g) for g in data.get("genres") or []]
    except Exception:  # noqa: BLE001 - genero e so um tempero do tema
        genres = []
    _ARTIST_GENRES[artist_id] = genres
    return genres


SYNC_PAGE = """<!doctype html><meta charset=utf-8>
<meta name=viewport content="width=device-width,initial-scale=1">
<title>Sincronia da letra</title>
<style>body{font:20px system-ui;margin:20px;text-align:center}
button{font-size:22px;margin:6px;padding:16px 20px;border-radius:12px;border:1px solid #888}
#o{font-size:34px;margin:14px}</style>
<h3>Sincronia da letra (so desta musica)</h3>
<div id=t>...</div><div id=o>0 ms</div>
<button onclick="n('ms=-1000')">-1s</button><button onclick="n('ms=-300')">-0,3s</button>
<button onclick="n('ms=300')">+0,3s</button><button onclick="n('ms=1000')">+1s</button><br>
<small>+ = letra aparece MAIS CEDO (use se estiver atrasada)<br>
- = letra aparece MAIS TARDE (use se estiver adiantada)</small><br><br>
<button onclick="n('reset=1')">zerar</button>
<script>
async function n(q){const r=await(await fetch('/spotify/nudge?'+q)).json();
document.getElementById('t').textContent=r.ok?(r.track||''):r.error;
document.getElementById('o').textContent=r.ok?((r.offset_ms>0?'+':'')+r.offset_ms+' ms'):'';}
n('ms=0')
</script>"""


def _kin_item(i: int, short: bool = False) -> dict[str, Any] | None:
    """Decisao de animacao do verso i (None se nao houver)."""
    plan = _SPOTIFY.get("kin_plan") or []
    pack = _SPOTIFY.get("kin_pack") or {}
    if i < 0 or i >= len(plan):
        return None
    d = plan[i]
    out = {"effect": d["effect"], "motif": d["motif"]}
    if not short:
        out.update({"tilt": d["tilt"], "font": d["font"], "align": d["align"],
                    "entry": d["entry"], "tempo": d["tempo"], "big": d["big"],
                    "dur_ms": d["dur"], "seed": pack.get("seed")})
    return out


def spotify_frame_command() -> dict[str, Any] | None:
    """Quadro de letra do Spotify para a placa, ou None se pausado."""
    state = spotify_now_playing()
    state_at = time.time()
    if not state or not state.get("is_playing") or not state.get("title"):
        return None
    track_id = str(state.get("track_id") or "")
    if track_id != _SPOTIFY["lyrics_track_id"]:
        lines = normalize_lyric_lines(fetch_synced_lyrics(
            str(state["title"]), str(state.get("artist") or ""),
            int(int(state.get("duration_ms") or 0) / 1000)))
        _SPOTIFY["lyrics_track_id"] = track_id
        _SPOTIFY["lyrics_lines"] = lines
        _SPOTIFY["story_theme"] = story_theme_for(
            str(state["title"]), str(state.get("artist") or ""),
            _spotify_artist_genres(str(state.get("artist_id") or "")),
            lines)
        try:
            _SPOTIFY["kin_pack"] = kin_style_pack(
                track_id, str(state["title"]), str(state.get("artist") or ""),
                str(_SPOTIFY.get("story_theme") or ""), lines)
            _SPOTIFY["kin_plan"] = kin_direct(lines, _SPOTIFY["kin_pack"])
        except Exception as exc:  # noqa: BLE001 - animacao nunca derruba o quadro
            log.warning("kin falhou: %s", exc)
            _SPOTIFY["kin_pack"], _SPOTIFY["kin_plan"] = None, []
        LAST_LYRICS.update({"track": f"{state['title']} — {state.get('artist')}",
                            "lines": len(lines), "at": fmt_dt()})
        log.info("SPOTIFY tocando: %s — %s (letra %s linhas)",
                 state["title"], state.get("artist"), len(lines))
        # v0.8.8: pre-traduz a faixa inteira em background (lotes),
        # pra traducao ja estar pronta quando cada verso chegar.
        if lines and not _looks_portuguese([str(t) for _m, t in lines[:12]]):
            all_texts = [str(t).strip() for _m, t in lines if str(t).strip()]
            def _pretranslate(texts=all_texts):
                for i in range(0, len(texts), 8):
                    _translate_window(texts[i:i + 8])
            threading.Thread(target=_pretranslate, daemon=True).start()
    lines = _SPOTIFY["lyrics_lines"]
    # Compensacao do poll de 1,5s + entrega/desenho (ver constante).
    # Soma tambem o tempo gasto buscando a letra numa troca de faixa,
    # senao o primeiro quadro da musica nova ja nasce atrasado.
    progress = (int(state.get("progress_ms") or 0)
                + SPOTIFY_LYRICS_LEAD_MS
                + track_offset_ms(track_id)
                + max(0, int((time.time() - state_at) * 1000)))
    idx = -1
    for i, (ms, _text) in enumerate(lines):
        if int(ms) <= progress:
            idx = i
        else:
            break
    previous = lines[idx - 1][1] if idx > 0 else ""
    current = lines[idx][1] if idx >= 0 else ""
    nxt = lines[idx + 1][1] if idx + 1 < len(lines) else ""
    # v0.8.6: ms ate o proximo verso (no relogio ja compensado).
    # O firmware conta esse tempo localmente e troca a linha na
    # hora certa, em vez de esperar o poll seguinte (era o atraso
    # de ~3s na troca de verso). 0 = sem proximo verso conhecido.
    next_in_ms = (max(0, int(lines[idx + 1][0]) - progress)
                  if idx + 1 < len(lines) else 0)
    translation, next_translation = lyric_translations(lines, idx)
    theme = str(_SPOTIFY.get("story_theme") or "") or story_theme_for(
        str(state["title"]), str(state.get("artist") or ""), [], lines)
    # 0.9.17: fila local anti-pulo. O quadro antigo levava so
    # current/next; se um verso era curto ou o poll atrasava, o
    # quadro seguinte ja trazia o verso DEPOIS dele e o do meio
    # nunca aparecia (video 17/12).
    # 0.9.18: a fila leva tambem os 6 anteriores ao atual. Se a
    # placa ficou atrasada (poll HTTP bloqueado) ou perdeu
    # quadros, os versos do meio voltam no quadro seguinte e o
    # firmware v65 mostra todos alcancando a posicao real, sem
    # tempo minimo fixo acumulando atraso. Lead inalterado
    # (3050): o atraso era da fila, nao do lead.
    queue = []
    q_lo = max(0, idx - 6)
    for qi in range(q_lo, min(len(lines), max(0, idx) + 9)):  # 6 anteriores + atual + 8 seguintes
        q_start = int(lines[qi][0])
        q_end = (int(lines[qi + 1][0]) if qi + 1 < len(lines)
                 else int(state.get("duration_ms") or 0))
        q_translation, _ = lyric_translations(lines, qi)
        queue.append({
            "index": qi, "start_ms": q_start, "end_ms": q_end,
            "text": str(lines[qi][1]),
            "previous": str(lines[qi - 1][1]) if qi > 0 else "",
            "next": str(lines[qi + 1][1]) if qi + 1 < len(lines) else "",
            "translation": q_translation,
            "story_theme": theme,
            "story_scene": story_scene_for(
                str(lines[qi][1]),
                str(lines[qi + 1][1]) if qi + 1 < len(lines) else "",
                theme),
            "next_story_scene": story_scene_for(
                str(lines[qi + 1][1]) if qi + 1 < len(lines) else "",
                "", theme),
            "story_seed": story_seed_for(
                str(state["title"]), str(state.get("artist") or "")),
            "kin": _kin_item(qi)})
    return {"action": "spotify", "id": track_id,
            "server_version": VERSION,
            "line_index": idx, "queue": queue,
            "story_theme": theme,
            "story_scene": story_scene_for(str(current), str(nxt), theme),
            "next_story_scene": story_scene_for(str(nxt), "", theme),
            "story_seed": story_seed_for(
                str(state["title"]), str(state.get("artist") or "")),
            "title": f"{state['title']} — {state.get('artist')}",
            "artist": str(state.get("artist") or ""),
            "song": str(state["title"]),
            "previous": previous, "current": current, "next": nxt,
            "translation": translation,
            "next_translation": next_translation,
            "progress_ms": progress,
            "duration_ms": int(state.get("duration_ms") or 0),
            "lyrics_count": len(lines),
            "next_in_ms": next_in_ms,
            "kin": _kin_item(idx), "next_kin": _kin_item(idx + 1, short=True)}


def spotify_status() -> dict[str, Any]:
    # Diagnostico SEM valores: tamanhos/formato bastam para saber se o
    # segredo foi colado errado/trocado, sem expor credencial nenhuma.
    hexish = lambda v: bool(v) and all(c in "0123456789abcdef" for c in v.lower())  # noqa: E731
    return {"configured": bool(SPOTIFY_CLIENT_ID and SPOTIFY_CLIENT_SECRET),
            "connected": bool(_SPOTIFY["refresh_token"]),
            "now_playing": _SPOTIFY["now"],
            "last_error": _SPOTIFY["last_error"],
            "last_oauth_error": _SPOTIFY["last_oauth_error"],
            "last_oauth_at": _SPOTIFY["last_oauth_at"],
            "redirect_uri": SPOTIFY_REDIRECT_URI,
            "client_id_len": len(SPOTIFY_CLIENT_ID),
            "client_secret_len": len(SPOTIFY_CLIENT_SECRET),
            "credentials_look_hex": bool(
                hexish(SPOTIFY_CLIENT_ID) and hexish(SPOTIFY_CLIENT_SECRET)),
            "id_equals_secret": bool(
                SPOTIFY_CLIENT_ID
                and SPOTIFY_CLIENT_ID == SPOTIFY_CLIENT_SECRET),
            "lyrics_lead_ms": SPOTIFY_LYRICS_LEAD_MS,
            "track_offset_ms": track_offset_ms(str(_SPOTIFY.get("lyrics_track_id") or "")),
            "tracks_with_offset": len(_TRACK_OFFSETS),
            "progress_jitter_ms": list(_JITTER[-12:]),
            "progress_age_ms": _SPOTIFY.get("progress_age_ms"),
            "story_theme": _SPOTIFY.get("story_theme"),
            "kin_signature": (_SPOTIFY.get("kin_pack") or {}).get("signature"),
            "login_url": f"{PUBLIC_BASE_URL}/spotify/login"}


# --------------------------------------------------------------------------- transporte
class HealthHandler(BaseHTTPRequestHandler):
    def do_GET(self):  # noqa: N802
        parsed = urllib.parse.urlparse(self.path)
        if parsed.path == "/device/next":
            self._device_next()
            return
        if parsed.path == "/spotify/login":
            self._spotify_login()
            return
        if parsed.path == "/spotify/callback":
            self._spotify_callback(parsed)
            return
        if parsed.path in ("/spotify/sync", "/spotify/nudge"):
            self._spotify_sync(parsed)
            return
        if parsed.path.startswith("/lyrics/"):
            self._lyrics(parsed.path[len("/lyrics/"):].strip("/"))
            return
        if parsed.path.startswith("/play/"):
            self._proxy_play(parsed.path[len("/play/"):].strip("/"))
            return
        body = json.dumps({"service": APP_NAME, "version": VERSION, "xiaozhi_connected": STATE["connected"],
                            "last_connect": STATE["last_connect"], "tools_calls": STATE["tools_calls"],
                           "reminders_pending": len(_pending_reminders(_load_reminders())),
                           "last_lyrics": LAST_LYRICS,
                           "last_command": LAST_COMMAND,
                           "last_play": LAST_PLAY,
                           "queue_next": [t.label for t in PLAY_QUEUE["tracks"][:3]],
                           "spotify": spotify_status(),
                           "time": fmt_dt()}, ensure_ascii=False).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _device_next(self) -> None:
        """Comando pendente para a placa (polling do firmware, consome 1x).

        ?finished=1 (fim natural, firmware v19): entrega a proxima da
        fila continua. ?stopped=1 (BOOT/wake-word): limpa a fila.
        """
        params = urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query)
        if params.get("err_ms"):
            # v66 E: err_ms (posicao-start) da ultima troca.
            try:
                LAST_COMMAND["last_err_ms"] = int(params["err_ms"][0])
            except (ValueError, IndexError):
                pass
        if params.get("stopped"):
            clear_queue()
            log.info("fila continua limpa (parada manual na placa)")
        command = take_pending_command()
        if not command and params.get("finished"):
            command = next_queue_command()
        if not command:
            command = take_due_reminder_command()
        if not command:
            # Modo Spotify (v0.8.0): quadro de letra do que toca no
            # celular. Voz/lembrete vencem; pausado = spotify_stop so
            # para quem ja esta no modo (?spotify=1), senao {}.
            command = spotify_frame_command()
            if not command and params.get("spotify"):
                command = {"action": "spotify_stop"}
        LAST_COMMAND["last_poll_at"] = fmt_dt()
        if command:
            # lyrics_lines e lista no play, mas o quadro Spotify nao
            # embute linhas (so previous/current/next). len() num int
            # derrubava a resposta inteira (bug 0.8.0/0.8.1: placa
            # pollava, servico buscava a letra e a conexao caia sem
            # entregar o quadro -- tela ficava no relogio).
            raw_lines = command.get("lyrics_lines")
            n_lines = (len(raw_lines) if isinstance(raw_lines, list)
                       else int(command.get("lyrics_count") or 0))
            if command.get("action") == "spotify":
                LAST_COMMAND["spotify_frames"] += 1
            LAST_COMMAND.update({
                "title": command.get("title"),
                "lyrics_lines": n_lines,
                "action": command.get("action"),
                "at": fmt_dt()})
            log.info("COMANDO ENTREGUE A PLACA acao=%s id=%s titulo=%s",
                     command.get("action"), command.get("id", "-"),
                     command.get("title", "-"))
        body = json.dumps(command or {}, ensure_ascii=False).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


    def _spotify_page(self, title: str, text: str, status: int = 200) -> None:
        body = (f"<!doctype html><html lang='pt-BR'><meta charset='utf-8'>"
                f"<meta name='viewport' content='width=device-width,initial-scale=1'>"
                f"<title>{html.escape(title)}</title>"
                f"<body style='font-family:sans-serif;background:#000;color:#fff;"
                f"text-align:center;padding:40px 20px'>"
                f"<h1>{html.escape(title)}</h1><p>{html.escape(text)}</p>"
                f"</body></html>").encode()
        self.send_response(status)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _spotify_sync(self, parsed) -> None:
        """/spotify/nudge?ms=300 (JSON) e /spotify/sync (pagina com botoes)."""
        q = urllib.parse.parse_qs(parsed.query)
        def _int(key):
            try:
                return int(str(q[key][0]).replace(" ", "+"))
            except (KeyError, ValueError, IndexError):
                return None
        if parsed.path == "/spotify/nudge":
            res = spotify_nudge(delta_ms=_int("ms"), set_ms=_int("set"),
                                reset=("reset" in q))
            body = json.dumps(res, ensure_ascii=False).encode()
            ctype = "application/json; charset=utf-8"
        else:
            body = SYNC_PAGE.encode()
            ctype = "text/html; charset=utf-8"
        self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _spotify_login(self) -> None:
        if not (SPOTIFY_CLIENT_ID and SPOTIFY_CLIENT_SECRET):
            self._spotify_page(
                "Falta configurar",
                "Cadastre SPOTIFY_CLIENT_ID e SPOTIFY_CLIENT_SECRET nas "
                "variaveis do Render e tente de novo.", 503)
            return
        state = uuid.uuid4().hex
        _SPOTIFY["oauth_state"] = state
        url = qs("https://accounts.spotify.com/authorize", {
            "client_id": SPOTIFY_CLIENT_ID, "response_type": "code",
            "redirect_uri": SPOTIFY_REDIRECT_URI, "state": state,
            "scope": "user-read-currently-playing user-read-playback-state",
            "show_dialog": "true"})
        self.send_response(302)
        self.send_header("Location", url)
        self.send_header("Cache-Control", "no-store")
        self.end_headers()

    def _spotify_callback(self, parsed) -> None:
        params = urllib.parse.parse_qs(parsed.query)
        code = (params.get("code") or [""])[0]
        state = (params.get("state") or [""])[0]
        oauth_error = (params.get("error") or [""])[0]
        if oauth_error:
            safe = re.sub(r"[^A-Za-z0-9_.-]", "", oauth_error)[:60]
            _SPOTIFY["last_oauth_error"] = f"authorize: {safe}"
            _SPOTIFY["last_oauth_at"] = fmt_dt()
            log.warning("Spotify authorize recusou: %s", safe)
            self._spotify_page(
                "Nao deu certo",
                f"O Spotify recusou na autorizacao ({safe}). Confira se "
                "o e-mail da conta esta em Gerenciamento de usuarios do "
                "app e abra /spotify/login de novo.", 400)
            return
        if not code or not state or state != _SPOTIFY.get("oauth_state"):
            _SPOTIFY["last_oauth_error"] = "state_invalido_ou_sem_code"
            _SPOTIFY["last_oauth_at"] = fmt_dt()
            self._spotify_page("Nao deu certo",
                               "Autorizacao cancelada ou expirada. "
                               "Abra /spotify/login de novo.", 400)
            return
        _SPOTIFY["oauth_state"] = ""
        try:
            tok = _spotify_token_request({
                "grant_type": "authorization_code", "code": code,
                "redirect_uri": SPOTIFY_REDIRECT_URI})
        except SpotifyTokenError as exc:
            _SPOTIFY["last_oauth_error"] = f"token: {exc.safe()}"
            _SPOTIFY["last_oauth_at"] = fmt_dt()
            _SPOTIFY["last_error"] = f"oauth: {exc.safe()}"
            log.warning("Spotify callback falhou: %s", exc.safe())
            hints = {
                "invalid_client": (
                    "O segredo do cliente no Render esta errado ou "
                    "trocado. Copie de novo em Exibir segredo do cliente "
                    "e cole em SPOTIFY_CLIENT_SECRET, sem trocar com o ID."),
                "invalid_grant": (
                    "Codigo expirado ou ja usado. Abra /spotify/login "
                    "uma vez so e nao atualize a pagina do callback."),
            }
            hint = hints.get(exc.code,
                             "Abra /spotify/login de novo uma vez.")
            self._spotify_page(
                "Nao deu certo",
                f"Erro do Spotify: {exc.safe()}. {hint}", 502)
            return
        except Exception as exc:  # noqa: BLE001
            _SPOTIFY["last_oauth_error"] = f"token: {type(exc).__name__}"
            _SPOTIFY["last_oauth_at"] = fmt_dt()
            log.warning("Spotify callback falhou: %s", type(exc).__name__)
            self._spotify_page("Nao deu certo",
                               "Falha inesperada ao falar com o Spotify. "
                               "Abra /spotify/login de novo.", 502)
            return
        if tok.get("refresh_token"):
            _spotify_save_refresh(str(tok["refresh_token"]))
        _SPOTIFY["access_token"] = str(tok.get("access_token") or "")
        _SPOTIFY["access_expires"] = time.time() + float(tok.get("expires_in") or 3600)
        _SPOTIFY["connected"] = True
        _SPOTIFY["last_oauth_error"] = None
        _SPOTIFY["last_error"] = None
        _SPOTIFY["state_cache"] = None
        log.info("SPOTIFY autorizado pelo Joao (refresh guardado no servidor)")
        self._spotify_page(
            "Pronto! Spotify ligado",
            "Agora toque uma musica no Spotify do celular: o Ivazildo "
            "mostra a letra sincronizada na tela sozinho.")

    def _lyrics(self, play_id: str) -> None:
        """Linhas sincronizadas [ms, texto]; [] quando nao ha letra."""
        lines = lyrics_for(play_id)
        log.info("PLACA PEDIU LETRA /lyrics/%s linhas=%s", play_id, len(lines))
        body = json.dumps({"lines": lines}, ensure_ascii=False).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _try_stream(self, exe: str, track: Track, budget: float):
        """Tenta comecar a transcodificar; devolve (proc, first, dl,
        mode, err_file) ou None se nao saiu audio dentro do orcamento.

        v0.7.10: orcamento curto por candidata -- a placa desiste em
        5s (kHttpTimeoutMs) e volta pro relogio; falhar rapido aqui
        permite tentar a proxima reserva viva ainda dentro do prazo.
        """
        deadline = time.time() + budget
        dl = start_download(track)
        if dl is not None and dl.done.is_set() and dl.failed and dl.downloaded < 50_000:
            log.warning("download ja falhou (%s); pulando candidata", track.label)
            return None
        cmd = [exe, "-hide_banner", "-loglevel", "error", "-nostdin"]
        feeder_dl: TrackDownload | None = None
        mode = "direto"
        if dl is not None:
            url_path = urllib.parse.urlparse(track.url).path.lower()
            if url_path.endswith((".m4a", ".mp4")) or "mp4" in (track.mime_type or ""):
                # Container que precisa de seek: espera baixar, mas
                # pouco -- o resto do orcamento e do primeiro byte.
                dl.done.wait(timeout=min(1.5, max(0.2, deadline - time.time() - 1.0)))
            elif not dl.complete:
                dl.wait_bytes(65536, timeout=min(1.0, max(0.2, deadline - time.time() - 1.0)))
            if dl.done.is_set() and dl.failed and dl.downloaded < 50_000:
                log.warning("download falhou (%s); pulando candidata", track.label)
                return None
            if dl.complete:
                cmd += ["-i", str(dl.final)]
                mode = "cache"
            else:
                cmd += ["-probesize", "65536", "-analyzeduration", "500000",
                        "-i", "pipe:0"]
                feeder_dl = dl
                mode = "progressivo"
        else:
            if track.url.startswith(("http://", "https://")):
                cmd += ["-user_agent", USER_AGENT,
                        "-reconnect", "1", "-reconnect_streamed", "1",
                        "-reconnect_delay_max", "5",
                        "-rw_timeout", "8000000"]
            cmd += ["-i", track.url]
        cmd += ["-vn", "-ac", "1", "-ar", "24000",
                "-c:a", "libopus", "-b:a", "40k", "-frame_duration", "60",
                "-application", "audio", "-f", "ogg", "pipe:1"]
        err_file = tempfile.TemporaryFile()
        try:
            proc = subprocess.Popen(
                cmd,
                stdin=subprocess.PIPE if feeder_dl is not None else subprocess.DEVNULL,
                stdout=subprocess.PIPE, stderr=err_file)
        except Exception as exc:  # noqa: BLE001
            log.warning("ffmpeg falhou (%s): %s", track.label, exc)
            err_file.close()
            return None
        if feeder_dl is not None:
            threading.Thread(target=_feed_ffmpeg, args=(feeder_dl, proc.stdin),
                             name=f"feed-{track.label[:20]}", daemon=True).start()
        assert proc.stdout is not None
        import select as _select
        first = b""
        while time.time() < deadline:
            ready, _, _ = _select.select([proc.stdout], [], [], 0.2)
            if ready:
                first = proc.stdout.read1(8192)
                break
            if proc.poll() is not None:
                break
            if dl is not None and dl.done.is_set() and dl.failed and dl.downloaded < 50_000:
                break
        if not first:
            err_file.seek(0)
            err = err_file.read().decode(errors="replace")[-300:]
            proc.kill()
            log.warning("candidata sem audio em %.1fs (%s): %s",
                        budget, track.label, err.strip())
            err_file.close()
            return None
        return proc, first, dl, mode, err_file

    def _proxy_play(self, play_id: str) -> None:
        """Entrega Ogg-Opus mono 24 kHz transcodificado em streaming.

        Formato do NotifyPlayer oficial do firmware (mesmo caminho da
        voz/notificacao). So IDs registrados por uma tool. Faixa finita:
        download progressivo com retomada alimentando o ffmpeg por pipe
        (primeiro byte em ~1-2s, dentro do timeout de 5s da placa, sem
        a conexao lenta com a origem que cortava no meio). Radio/local:
        streaming direto com reconnect.
        v0.7.10 (Joao 16/12: "as outras musicas as vezes ele fecha e
        volta para o relogio"): se a escolhida nao produzir audio
        rapido, tenta as reservas vivas (download ja aquecido) dentro
        do prazo da placa, em vez de devolver erro e ela voltar pro
        relogio sem tocar nada.
        """
        t_start = time.time()
        track = play_track(play_id)
        if not track:
            log.warning("PLACA PEDIU AUDIO /play/%s mas o id expirou/nao existe", play_id)
            self.send_response(404)
            self.end_headers()
            self.wfile.write(b"play id expirado; peca a musica de novo")
            return
        exe = ffmpeg_exe()
        if not exe:
            log.error("ffmpeg nao encontrado; instale imageio-ffmpeg")
            self.send_response(502)
            self.end_headers()
            return
        candidates = [track, *play_fallbacks(play_id)]
        log.info("PLACA PEDIU AUDIO /play/%s titulo=%s fonte=%s reservas=%s",
                 play_id, track.label, track.source, len(candidates) - 1)
        started = None
        used = track
        for idx, candidate in enumerate(candidates):
            # Orcamento total ~4,6s (placa desiste em 5s): escolhida
            # ganha mais tempo; reservas, ja aquecidas, menos.
            elapsed = time.time() - t_start
            if elapsed > 4.2:
                break
            budget = 3.0 if idx == 0 else min(1.6, 4.6 - elapsed)
            if budget < 0.5:
                break
            started = self._try_stream(exe, candidate, budget)
            if started is not None:
                used = candidate
                if idx:
                    log.info("reserva assumiu: %s (escolhida era %s)",
                             candidate.label, track.label)
                break
        if started is None:
            LAST_PLAY.update({"title": track.label, "end": "sem_audio",
                              "sent_bytes": 0, "at": fmt_dt(),
                              "first_byte_ms": int((time.time() - t_start) * 1000)})
            try:
                self.send_response(502)
                self.end_headers()
            except (BrokenPipeError, ConnectionResetError):
                pass
            return
        proc, first, dl, mode, err_file = started
        first_byte_ms = int((time.time() - t_start) * 1000)
        LAST_PLAY.update({"title": used.label,
                          "duration_expected": used.duration,
                          "origin_bytes": dl.total if dl else None,
                          "sent_bytes": 0, "end": "tocando",
                          "ffmpeg_rc": None, "at": fmt_dt(),
                          "mode": mode, "first_byte_ms": first_byte_ms,
                          "downloaded_bytes": dl.downloaded if dl else None})
        log.info("PLACA AUDIO /play/%s primeiro byte em %sms modo=%s baixado=%s/%s",
                 play_id, first_byte_ms, mode,
                 dl.downloaded if dl else "-", dl.total if dl else "-")
        self.send_response(200)
        self.send_header("Content-Type", "audio/ogg")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        sent = 0
        # v0.7.11: envio ritmado (~72 kbps = 1,8x o opus de 40k, com
        # rajada inicial de 128 KiB de buffer). Sem ritmo, o servico
        # despejava a faixa inteira nos buffers de rede em <1 min e a
        # placa parava no meio (Tempo Perdido 09:54: sent_bytes total,
        # placa parou ~metade). Ritmo mantem a conexao viva e o buffer
        # da placa cheio sem transbordar.
        pace_rate = 9000.0
        pace_burst = 131072
        try:
            self.wfile.write(first)
            self.wfile.flush()
            sent += len(first)
            while True:
                chunk = proc.stdout.read1(8192)
                if not chunk:
                    break
                self.wfile.write(chunk)
                self.wfile.flush()
                sent += len(chunk)
                if sent > pace_burst:
                    target = t_start + (sent - pace_burst) / pace_rate
                    delay = target - time.time()
                    if delay > 0:
                        time.sleep(min(delay, 2.0))
            proc.wait(timeout=10)
            log.info("PLACA RECEBEU AUDIO /play/%s bytes=%s fim=origem (opus)", play_id, sent)
            LAST_PLAY.update({"sent_bytes": sent, "end": "origem",
                              "ffmpeg_rc": proc.returncode, "at": fmt_dt(),
                              "origin_bytes": dl.total if dl else None,
                              "downloaded_bytes": dl.downloaded if dl else None})
        except (BrokenPipeError, ConnectionResetError):
            log.info("PLACA RECEBEU AUDIO /play/%s bytes=%s fim=desconectou (opus)", play_id, sent)
            LAST_PLAY.update({"sent_bytes": sent, "end": "desconectou",
                              "ffmpeg_rc": proc.poll(), "at": fmt_dt(),
                              "downloaded_bytes": dl.downloaded if dl else None})
            proc.kill()
        finally:
            if proc.poll() is None:
                proc.kill()
            err_file.close()

    def log_message(self, *args):  # silencia access log
        pass


def start_health_server() -> None:
    port = int(os.getenv("PORT", "10000"))
    server = ThreadingHTTPServer(("0.0.0.0", port), HealthHandler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    log.info("health HTTP em 0.0.0.0:%s", port)


async def run_websocket(endpoint: str) -> None:
    if websockets is None:
        raise RuntimeError("instale as dependências: pip install -r requirements.txt")
    backoff = 2
    while True:
        try:
            log.info("conectando ao endpoint MCP do Xiaozhi (token oculto)…")
            async with websockets.connect(endpoint, max_size=8 * 1024 * 1024,
                                          ping_interval=30, ping_timeout=30) as ws:
                STATE.update(connected=True, last_connect=fmt_dt(), last_error=None)
                connected_at = time.monotonic()
                log.info("conectado ao Xiaozhi; aguardando initialize/tools")
                send_lock = asyncio.Lock()

                async def process(raw: str) -> None:
                    try:
                        msg = json.loads(raw)
                    except json.JSONDecodeError:
                        return
                    # tools podem demorar (busca externa): não bloquear o ping/leitura
                    response = await asyncio.to_thread(handle_rpc, msg)
                    if response is not None:
                        async with send_lock:
                            await ws.send(json.dumps(response, ensure_ascii=False))

                tasks: set[asyncio.Task] = set()
                async for raw in ws:
                    task = asyncio.create_task(process(raw if isinstance(raw, str) else raw.decode("utf-8", "replace")))
                    tasks.add(task)
                    task.add_done_callback(tasks.discard)
        except Exception as exc:
            STATE.update(connected=False, last_error=f"{type(exc).__name__}: {exc}")
            log.warning("conexão caiu (%s); tentando de novo em %ss", exc, backoff)
            await asyncio.sleep(backoff)
            backoff = min(backoff * 2, 120)
        else:
            STATE.update(connected=False)
            # se o servidor fechar na hora, espera antes de reconectar (sem loop)
            await asyncio.sleep(backoff)
            backoff = min(backoff * 2, 120)


def run_stdio() -> None:
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        response = handle_rpc(json.loads(line))
        if response is not None:
            print(json.dumps(response, ensure_ascii=False), flush=True)


def main() -> None:
    if "--stdio" in sys.argv:
        run_stdio()
        return
    start_health_server()
    endpoint = os.getenv("MCP_ENDPOINT", "").strip()
    if not endpoint:
        log.error("Defina MCP_ENDPOINT com o endereço wss://api.xiaozhi.me/mcp/?token=... do agente Ivazildo "
                  "(Console > Configure > Extensions > Custom Services > MCP Endpoint). Nunca coloque esse token no código/GitHub.")
        # mantém o health de pé para o deploy não cair em loop enquanto configura
        threading.Event().wait()
        return
    if not endpoint.startswith(("wss://", "ws://")):
        log.error("MCP_ENDPOINT deve começar com wss://")
        threading.Event().wait()
        return
    asyncio.run(run_websocket(endpoint))


if __name__ == "__main__":
    main()
