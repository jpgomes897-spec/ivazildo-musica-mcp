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
VERSION = "0.9.79"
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
# 0.9.28 (Joao 18/12 noite, v91 lead -600: letra atrasada e
# faltando palavras): lead -600 -> -200 (+400ms, adianta).
# 0.9.27 (Joao 18/12, video v82 lead 0: letra ainda antes da
# cantora, frases entram cedo): lead 0 -> -600ms (atrasa a
# letra). Faixa permitida -2000..6000. ATENCAO: se a variavel
# SPOTIFY_LYRICS_LEAD_MS estiver definida no Render, ela
# prevalece sobre este padrao - apagar/zerar a variavel ou
# definir -600 nela, senao o adiantamento continua.
# 0.9.25 (Joao 18/12, video v71 letra um pouco a frente):
# lead 550 -> 250 (-300ms); resto preservado.
# letra preservadas.
# 0.9.29: lead FORCADO -200 (a variavel SPOTIFY_LYRICS_LEAD_MS=-600
# no Render vencia o padrao e a letra seguia atrasada na v91).
# 0.9.37 (Joao 19/12, video: letra um pouco a frente):
# lead -200 -> -400 (-200ms, atrasa um pouquinho). Design mantido.
# 0.9.40 (Joao 19/12 13:34, v101: letra adiantando, nao bate com o
# Spotify): diagnostico ao vivo -- progress_age_ms SATURADO no teto
# de 3000ms em todas as consultas e jitter positivo persistente
# (+1847 -> +151, decaindo no slew de 120ms/consulta). O timestamp
# do aparelho chega sempre >3s velho, entao somar a "idade" (teto
# 3s) ao progress_ms adiantava a ancora ~2-3s: dupla contagem, o
# progress ja e o de agora. Correcao: teto da idade 3000 -> 800ms
# (so transito) e lead -400 -> -800 (segurar mais 400ms). Total
# segurado vs 0.9.38: ~2,6s. Design/firmware intactos.
# 0.9.47 (Joao 19/12 19:39, letra um pouquinho atrasada):
# lead -800 -> -600 (+200ms, adianta a letra). Resto intacto.
# 0.9.78 (19/12 23:18, letra atrasada na 0.9.77): lead
# -400 -> -100 (+300ms, adianta a letra). Sinal: progress =
# progress_ms + lead, entao mais negativo atrasa MAIS
# (-800 -> -600 -> -400 foi adiantando); -700 atrasaria.
SPOTIFY_LYRICS_LEAD_MS = -100
SPOTIFY_PROGRESS_AGE_CAP_MS = 800
# v0.8.7 (Joao 16/12 16:26: "ta cortando alguns pedacos das
# musicas"): +3400ms mostrava o verso bem antes de ser cantado e
# linhas curtas sumiam entre polls (pulo/corte). Com a troca local
# v24 + poll de 0,8s o lead volta a 2600ms e o firmware segura cada
# verso por ~1s com fila anti-pulo.
# Cache curto: com poll de 1,5s, cache de 2s fazia metade dos quadros
# sair de estado velho extrapolado; 0,9s garante consulta fresca a
# cada poll da placa (40/min, tranquilo no limite da Web API).
SPOTIFY_STATE_CACHE_S = 2.5
_SPOTIFY_LOCK = threading.Lock()
_SPOTIFY: dict[str, Any] = {
    "access_token": "", "access_expires": 0.0,
    "refresh_token": os.getenv("SPOTIFY_REFRESH_TOKEN", "").strip(),
    "oauth_state": "", "state_cache": None, "state_at": 0.0,
    "lyrics_track_id": "", "lyrics_lines": [],
    "intro_key": "", "intro_until_ms": 0, "last_progress_ms": 0,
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
            _age_raw_ms = None
            if _ts > 0 and data.get("is_playing"):
                _age_raw_ms = int(time.time() * 1000) - _ts
                # 0.9.40: teto 800ms (era 3000 e saturava sempre,
                # adiantando a ancora ~2-3s; ver SPOTIFY_LYRICS_LEAD_MS).
                _age_ms = max(0, min(SPOTIFY_PROGRESS_AGE_CAP_MS,
                                     _age_raw_ms))
            _SPOTIFY["progress_age_ms"] = _age_ms
            _SPOTIFY["progress_age_raw_ms"] = _age_raw_ms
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


_KIN_FONTS = {'Anton-Regular.ttf': 'AAEAAAASAQAABAAgRFNJRwAAAAEAAps0AAAACEdERUYfjBocAAInDAAABKxHUE9TQ5DvGAACK7gAAFRIR1NVQlpmVmoAAoAAAAAbMk9TLzK/qIcbAAABqAAAAGBjbWFwgTmuTAAAF3wAAAtEY3Z0IDzzfKkAADGwAAAAvmZwZ21iLwWAAAAiwAAADgxnYXNwAAAAEAACJwQAAAAIZ2x5ZpXDG6EAAD0sAAGyzGhlYWQgbeqyAAABLAAAADZoaGVhEq4LBQAAAWQAAAAkaG10eFRaW6EAAAIIAAAVdGxvY2GRmP44AAAycAAACrxtYXhwBsIPJwAAAYgAAAAgbmFtZV/Gg5sAAe/4AAAD/nBvc3SzxcOUAAHz+AAAMwpwcmVwVcCysAAAMMwAAADhAAEAAAACHbJws4clXw889QAPCAAAAAAA2//SugAAAADcB6ys/ZX9ZQutCzoAAAAGAAIAAAAAAAAAAQAACWn9XgAAC9f9lfxyC60AAQAAAAAAAAAAAAAAAAAABV0AAQAABV0AWAAHAGAABQACADAAYACNAAAAlw4MAAQAAQAEA6oBkAAFAAAFMwTNAAAAmgUzBM0AAALNAGYDhAAAAAAAAAAAAAAAAKAAAP9AACB7AAAAAAAAAABuZXd0AMAAAPsCCWn9XgAACzwCoiAAAZMAAAAABdwG4AAAACAAAwP+AE4B4AAAAAAAAAHgAAAD4gAeBR//1AUf/9QFH//UA+IAHgPiAB4D4gAeA+IAHgPiAB4D4gAeA+IAHgPiAB4D4gAeA+IAHgPiAB4D4gAeA+IAHgPiAB4D4gAKA+IAHgPiAB4D4gAeA+IAHgPiAB4EsAAAA+IAHgPiAB4D4gAeBC0AQAPiAB4D4gAeA+IAHgPiAB4D4gAeA+IAHgPiAB4D1ABOA9QATgPUAE4D1ABOBTAABQPUAE4D1AAAA8sAQAPLAEADywAzA8sAQAPLAEADywAzA8sAQAP1ABsEHgBAA8sAQAPyAE4HOgBOBzoATgPyAAMD8gA7A/IATgPyADwD8gADA/IATgPyAE4ETwAeBU8ABQPyAE4HCABOBwgATgNLAE4DSwBOA0sANwNL//8DSwBOA0sAKgNL//8DSwAzA0v//QNL//YDSwAzA0sAMwNLADMDS//WA0sAEANLAE4DSwBOA0sATgNLAE4DSwBGA0sATgNLAE4DSwBOA+4ATgNLAE4D9AAnA0sAJgNEAD4DSwBOA/IAAwNLAB8DSwAdA/QAKwP0ACsD9AAzAzEATgMxAE4DMf/qA+EAQAPhAEADwQAXA+EAQAPhADID4QAyA+EAQAPhAEAD+wA6BB4AQAPwADAD4QBAA+EAQAP+AE4EEf/2A/4ATgP+AEID/gAmA/4AQgP+AE4D/gBOA/4ATgP+AE4FWwAFA/4ATgHQAD4FiwA+AdD/+gWL/+8B0P9jAdD/KwHQ/ysB0P8CAdD/PAHQ/0MB0AA1AdAANQHQ//oB0AAaAdD/cgHQ/6cB0P+3AdAAPgJoACECDgAFAdD/SwHQ/0sDuwAmA7sAJgPPACYDzwAmA8cATgPHAE4DxwBCA8cATgPHAE4DxwBOA8cATgPWAAADLgBOBukATgMuABADLv/cA+z/9gMuAE4DLv/0Ay4ATgOcAE4DLgBOAy7/twMu/9wFSABOAy4ATgOv/+IDVf/1BfgATgX4AE4F+ABOBfgATgYPAE4D/ABOB7cATgP8AE4D/ABOA/wAOgP8AE4D/ABOA/wATgP8AE4D/P/MBhYATgP8AE4D/ABOA/wATgPkAEAFMgAyA+QAQAPkAEAD5ABAA+QANgPkAEAD5AA2A+QAQAPkADUD5ABAA+QAQAPkAEAD5AANA+QAQAPkAEAD5ABAA+QAQAPkAEAD5ABAA+AALwPkAEAD5wBAA+cAQAPnAEAD5wBAA+cAQAPnAEAD5ABAA+QAQAPkAEAD5ABAA+QAQAPgAC8F7QBAA+QAQAPkAEADywAnA+QAQAPkAEAD5ABAA+QAQAPkAEAD5ABAA8cATgPHAE4DxwBOBSQABQPHAAAD8wA2BBkAQAPQAE4D0ABOA9AAIgPQAE4D0P/5A9AATgPQAE4D0ABOA9AATgPQAE4D0AAAA9AATgOxACoDsQAqA7EAKgHVADcDsQAXA7EAKgOxACoD6ABAA7EAFwOxACoDsQAqA7EAKgOxACoDRAA+A7EAKgMqABQHNQAUAyoAFAMq/9gDKgAUAyr/2AMqABQDKgAGAyoAFAMqABQD6P/7A7MAPgMqABQDKgAUA8oAOQL8ACwDygA5BBD/9gPKADkDygAoA8oAKAPKACgDyv//A8oAOQPKADkDygA5A8oAOQPKADkDygA5A8oAOQPKADkDygA5BDsAOQQ7ADkEOwA5BDsAOQQ7ADkEOwA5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AiUCUAKiAsYC7gMMAzQDPANJA3ADhgOqBAkEKQQ+BGIEnQTQBQ4FGAUpBS0FRAHKAcABzAG1AAMCnQIABJkCJAU5AeIEfgI2AiID+gLmA2oElwROA3ICNAQkBM4EvAGMA4AEDAQYAf0D9AP7AugD8wPxBLsELgAdAAgAEAAnABcAIwAFADIAWQBJAE4AVgCTAIkAjQCPAGUAywDfAM8A0wD0ANoDhQDyATgBKgEuATEBWwElAtQBoAFwAYABugGUAa8BmwH0AnACUgJbAmoDIAMOAxMDFwKUA6YDzgOsA7IEAAPAAjsD/ATmBNIE2ATdBS8EsAUzACEBpwAJAXIAIgGrADAB6wA0AfgANQH6ADEB8gA9AisAQAIvAFwCgABKAlQAVwJsAGACjQBLAlYAcwLOAHECygB1AtIAdALQAIAC9wB8AvEAmwMxAJYDJwCLAxAAlwMsAJEDHgCIAyYAngM3AKQDQANDAKsDSwCwA1MArgNQALEDVQC4A24AwAOIAMMDjwDBA4wDiwBfAosA6gPiANADrwDoA94AzQPJAQAEQAECBEYBAQREAQwEZQETBHIBEQRuAQ8EagEeBKMBHQShARwEnwFHBQkBQgT5ASwE1QFGBQcBQAT1AUQFAQFRBRwBXAUxAV0BZwVGAWoFSwFoBUgDawHjACwA8QA3AgIAPABEAGIBEgBhAG0CuAB3AHAAmACaAKYDRQNOA00AvQDHA6IA0gDiA9IA+wQhASQErwEnAToE6QFFAUwBYQU8AW0FXABoAGoCoQIQAhECDwISADsARwJOAKoAtQNkAL8AyAOgAA8BfgCMAxIA0QOxAS0E1wE2BOMBMgTfATQE4QE1BOICmQAYAZYAGwGaAAcBnwB6AuQAcgLMAKMDPwDvA/YA8AP4AGkCoAM2ADoARgJNAG8CyADGA5UAJAGxAAYBnQDzA/4AFgGSAB8BpABVAmgAWwJ9AI4DFQCVAyQA2QO+AOkD4AEDBEgBBwRbATAE2wFBBPcBFAR0ASAEpgB+AvUAygDOBAgAGQGXAEwCWADbA8IA9wQGANwDxADdA8UBYwU/ACYAOAIjAKwBIQB4AtoALgErAU4AZAKTAKADOwD+BCsBCQRfAWQFQQHFA/kCTAI1AwUC/gMvAy4AmQNpA08EUARPBMUE1AUGBRUFFwLXAtkEJQJIAiABrQRaBFkC2AIDAe4FFAKsBH0CwwUTA4IB0gJCBFUDywS9AwYC3gGOAgUEvwN2AdUCQwI5AwAEVwMHAe8FEQIpAe0B4AIeAhoCRQI3BFYCGwH+A8wFEgIEAdMB3wS+A3QDbATBBJsDcwLhA3oBkQAlAbMAKQHCACoBwwAtAckAMwH2AEECMQBCAjIARQI9AD4CLQA/Ai4AXgKEAF0CggBQAl8AZwKYAE0CWQBsAqgAeQLbAIIC+gCDAvsAgQL5AH8C9gB9AvMAnAMzAJADGQCiAz4ApQNCAKcDRwCyA1cAswNZALYDZgCvA1IAugN7ALsDfQC8A34AxAORAMUDkwDJA6MAwgOOAPUEAgD2BAQA7APmAOsD5AD5BAsA+gQSAQQESgEFBEsBBgRNAQgEXQEVBHYBFgR4AQ0EZwEQBGwBFwR6ASIEqwEjBKwBJgTCAR8EpQEzBOABSQUNAS8E2gFIBQsBQwT7AU0FFgFLBRABVQUiAVAFGgFSBR4BUwUgAVQFIQFZBSwBWAUrAV4FNQFpBUoBawVNAWwFWgAaAZgAHgGiABEBggATAYYAFAGIABUBigASAYQACgF0AAwBeAANAXoADgF8AAsBdgBYAm4AWgJyAGYClgBPAl0AUgJiAFMCZABUAmYAUQJgAJQDIgCSAxwA3gPHAOED0ADUA7QA1gO4ANcDugDYA7wA1QO2AOMD1ADlA9gA5gPaAOcD3ADkA9YBNwTkATkE6AE7BOsBPQTvAT4E8QE/BPMBPATtAWAFOgFfBTcBYgU9AWUFQgKrBCgErgLwBVkCqgKJAoYDAgQ3BDkEOwQzBDUEMgInAigB5AODBHwC6gLsAsICtgSTBIkCfAOfBVcD8gTNBLoCwQK1BJIEiAJ7A54CxQNhA4oEHwJAApoDRgQgAuUEYQNiA3wEYAP1BM8D8AS5ArQEhwNbBQMEUQJJAogDKQScA4EB5gRCA2AC4wHIBSUBxwUkA14EVAC0A1oAtwD8AQoBtwSoAVYFJgCEAv0AqANIAhQEigEOBGkAhgEZBJYAhQCtBP4AnwA2ACsBxADuA+gE/wUAAqkCt7AALCCwAFVYRVkgIEu4AA5RS7AGU1pYsDQbsChZYGYgilVYsAIlYbkIAAgAY2MjYhshIbAAWbAAQyNEsgABAENgQi2wASywIGBmLbACLCMhIyEtsAMsIGSzAxQVAEJDsBNDIGBgQrEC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BiNCIzixMAEUK7AGQy6wMCstsEkssAAVIEewACNCsgABARUUEy6wNiotsEossAAVIEewACNCsgABARUUEy6wNiotsEsssQABFBOwNyotsEwssDkqLbBNLLAAFkUjIC4gRoojYTixMAEUKy2wTiywCiNCsE0rLbBPLLIAAEYrLbBQLLIAAUYrLbBRLLIBAEYrLbBSLLIBAUYrLbBTLLIAAEcrLbBULLIAAUcrLbBVLLIBAEcrLbBWLLIBAUcrLbBXLLMAAABDKy2wWCyzAAEAQystsFksswEAAEMrLbBaLLMBAQBDKy2wWyyzAAABQystsFwsswABAUMrLbBdLLMBAAFDKy2wXiyzAQEBQystsF8ssgAARSstsGAssgABRSstsGEssgEARSstsGIssgEBRSstsGMssgAASCstsGQssgABSCstsGUssgEASCstsGYssgEBSCstsGcsswAAAEQrLbBoLLMAAQBEKy2waSyzAQAARCstsGosswEBAEQrLbBrLLMAAAFEKy2wbCyzAAEBRCstsG0sswEAAUQrLbBuLLMBAQFEKy2wbyyxADwrLrEwARQrLbBwLLEAPCuwQCstsHEssQA8K7BBKy2wciywABaxADwrsEIrLbBzLLEBPCuwQCstsHQssQE8K7BBKy2wdSywABaxATwrsEIrLbB2LLEAPSsusTABFCstsHcssQA9K7BAKy2weCyxAD0rsEErLbB5LLEAPSuwQistsHossQE9K7BAKy2weyyxAT0rsEErLbB8LLEBPSuwQistsH0ssQA+Ky6xMAEUKy2wfiyxAD4rsEArLbB/LLEAPiuwQSstsIAssQA+K7BCKy2wgSyxAT4rsEArLbCCLLEBPiuwQSstsIMssQE+K7BCKy2whCyxAD8rLrEwARQrLbCFLLEAPyuwQCstsIYssQA/K7BBKy2whyyxAD8rsEIrLbCILLEBPyuwQCstsIkssQE/K7BBKy2wiiyxAT8rsEIrLbCLLLILAANFUFiwBhuyBAIDRVgjIRshWVlCK7AIZbADJFB4sQUBFUVYMFktAEu4AMhSWLEBAY5ZsAG5CAAIAGNwsQAHQrddAEY2ACMGACqxAAdCQA5TB0sEOwgvBicEGwYGCiqxAAdCQA5aBU8CQwY1BCsCIQQGCiqxAA1CvxUAEwAPAAwACgAHAAAGAAsqsQATQr8AQABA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AbEAWgAIsQEBsFqwNSsAAP//ADz/8AOuB5kCJgJQAAAABwHVAgIAAP//ACcAAAM6B9UCJgJRAAABBwHWAbAAWgAIsQEBsFqwNSsAAP//ADz/8AO7B8oCJgJQAAAABwHvAf4AAP////MAAANtB+gCJgJRAAABBwHxAbD/7AAJsQEBuP/ssDUrAP//ADz9iQOuBewCJgJQAAAABwH+AvAAAP//ADz9iQOuB5kCJgJQAAAAJwH+AvEAAAAHAdUCAgAA//8AJ/2JAzoH1QImAlEAAAAnAf4CrwAAAQcB1gGwAFoACLECAbBasDUrAAD//wA8//ADuwfKAiYCUAAAAAcCBQH+AAD////zAAADbQfoAiYCUQAAAQcCBgGwAFoACLEBAbBasDUrAAD//wA8//AFDwhPAiYCUAAAAAcCBwH+AAD////zAAAEwQipAiYCUQAAAQcCBwGwAFoACLEBArBasDUrAAD//wAy/gADrgXsAiYCUAAAAAcCBAHvAAD//wA8/l8DuwfKAiYCUAAAACcCRQHvAAAABwIFAf4AAP////P+XwNtB+gCJgJRAAAAJwJFAboAAAEHAgYBsABaAAixAgGwWrA1KwAA//8APP/wBFsITwImAlAAAAAHAgkB/gAA////8wAABA0IqQImAlEAAAEHAgkBsABaAAixAQKwWrA1KwAA//8APP/wBHcJJwImAlAAAAAHAgsB/gAA//8AJQAABCkJgQImAlEAAAEHAgsBsABaAAixAQKwWrA1KwAA//8APP/wA7sI6AImAlAAAAAHAg0B/gAA////8wAAA20JQgImAlEAAAEHAg0BsABaAAixAQKwWrA1KwAA//8AGP/wA64ISwImAlAAAAAHAikB/gAA//8ABQAAAyUIuQImAlEAAAEHAikB6wBuAAixAQKwbrA1KwAA//8APP/wA64HaQImAlAAAAAHAjkB9wAA//8ACwAAA1UHwwImAlEAAAEHAjkBsABaAAixAQKwWrA1KwAA//8APP/wA64HYgImAlAAAAAHAkMB/gAA//8ATgAAAyUHvAImAlEAAAEHAkMBsABaAAixAQGwWrA1KwAA//8APP5fA64F7AImAlAAAAAHAkUB7wAA//8ATv5fAyUGGAImAlEAAAAHAkUBugAA//8APP/wA64HygImAlAAAAAHAt4B/gAA//8ATgAAAyUHxAIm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AFQAaABpAHMAIABsAGkAYwBlAG4AcwBlACAAaQBzACAAYQB2AGEAaQBsAGEAYgBsAGUAIAB3AGkAdABoACAAYQAgAEYAQQBRACAAYQB0ADoAIABoAHQAdABwAHMAOgAvAC8AcwBjAHIAaQBwAHQAcwAuAHMAaQBsAC4AbwByAGcALwBPAEYATABoAHQAdABwAHMAOgAvAC8AcwBjAHIAaQBwAHQAcwAuAHMAaQBsAC4AbwByAGcALwBPAEYATAAAAAIAAAAAAAD+zQBmAAAAAAAAAAAAAAAAAAAAAAAAAAAFXQAAAQIBAwEEACQAkAEFAQYAyQEHAQgBCQEKAQsBDAENAMcBDgEPARABEQESARMAYgEUARUBFgEXARgArQEZARoBGwEcAR0AYwEeAR8BIACuACUBIQEiASMBJAElASYAJgD9AP8AZAEnASgBKQEqASsBLAAnAS0BLgEvATABMQEyATMBNAE1ATYBNwE4ATkBOgAoAGUBOwE8AT0BPgDIAT8BQAFBAUIBQwFEAUUAygFGAUcAywFIAUkBSgFLAUwBTQFOAU8BUAFRAVIA6QFTAVQBVQFWAVcAKQFYAVkAKgFaAVsA+AFcAV0BXgFfAWABYQFiAWMBZAArAWUBZgFnAWgBaQFqAWsBbAFtAW4BbwAsAXAAzAFxAXIBcwDNAXQAzgF1APoBdgDPAXcBeAF5AXoBewF8AX0BfgF/AC0BgAGBAYIALgGDAYQBhQGGAYcBiAGJAC8BigGLAYwBjQGOAY8BkAGRAZIBkwGUAZUBlgGXAOIAMAGYAZkBmgGbADEBnAGdAZ4BnwGgAaEBogGjAaQBpQGmAacAZgAyALABqADQAakBqgGrANEBrAGtAa4BrwGwAbEAZwGyAbMBtAG1ANMBtgG3AbgBuQG6AbsBvAG9Ab4BvwHAAcEBwgHDAcQBxQHGAccAkQHIAK8ByQHKAcsAMwHMAc0BzgHPADQB0AA1AdEB0gHTAdQB1QHWAdcB2AHZAdoB2wA2AdwB3QHeAOQB3wD7AeAB4QHiAeMB5AHlAeYB5wA3AegB6QHqAesB7AHtAe4B7wHwAfEA7QHyAfMAOAH0ANQB9QH2AfcA1QH4AfkAaAH6AfsB/AH9Af4B/wDWAgACAQICAgMCBAIFAgYCBwIIAgkCCgILAgwCDQIOAg8CEAA5AhECEgITAhQAOgIVAhYCFwIYAhkCGgIbADsCHAIdADwA6wIeALsCHwIgAiECIgIjAiQCJQImAD0CJwDmAigCKQIqAisCLABEAi0AaQIuAi8CMAIxAjICMwI0AjUCNgI3AjgCOQI6AjsCPABrAj0CPgI/AkACQQJCAkMCRAJFAkYCRwCNAkgCSQJKAksCTAJNAk4AbAJPAlACUQJSAlMCVACgAlUCVgJXAlgAagJZAloCWwJcAl0CXgJfAmAACQJhAmICYwJkAKcAbgJlAmYCZwJoAEEAYQANAmkAIwJqAG0CawBFAmwAPwJtAF8CbgJvAnACcQJyAnMCdAJ1AnYAXgJ3AGACeAA+AnkAQAJ6ANsCewJ8An0CfgJ/AoACgQKCAoMChAKFAoYChwKIAokA6AKKAIcCiwKMAEYCjQKOAo8A/gKQApEA4QKSApMClAEAApUAbwKWApcCmAKZApoCmwKcAp0A3gKeAp8AhAKgAqEA2AKiAqMCpAKlAqYCpwKoAqkCqgKrAqwCrQKuAq8CsAAdArECsgAPArMCtAK1ArYCtwK4ArkCugK7ArwCvQCLAr4AvQBHAr8AggDCAsACwQLCAsMCxALFAQECxgLHAsgCyQCDAsoAjgLLAswCzQLOALgCzwLQAtEABwLSAtMA3ALUAtUC1gLXAtgC2QLaAtsC3ALdAt4C3wLgAEgC4QBwAuIC4wLkAuUC5gLnAugC6QByAuoC6wLsAu0C7gLvAvAC8QLyAvMC9AL1AvYC9wBzAvgC+QL6AvsC/ABxAv0C/gL/ABsDAAMBAwIDAwMEAwUDBgMHAwgDCQCrAwoDCwMMAw0DDgMPALMDEAMRALIDEgMTAxQDFQMWAxcAIAMYAxkDGgDqAxsDHAMdAx4DHwMgAAQDIQCjAyIDIwMkAyUASQMmAycDKAMpAyoDKwDAAywDLQMuABgDLwMwAzEDMgMzAzQDNQM2AzcAwQCmAzgAFwM5AzoDOwM8Az0DPgM/A0ADQQC8APcASgNCA0MDRAD5A0UDRgNHA0gDSQNKA0sDTANNAIkDTgNPA1ADUQNSA1MDVANVAEMDVgNXA1gDWQAhAJUDWgNbAKkDXACqA10AvgNeAL8DXwBLA2ADYQNiA2MDZANlA2YDZwNoA2kDagNrA2wDbQNuA28DcANxA3IDcwN0A3UDdgDfA3cDeAAQA3kDegBMA3sAdAN8A30DfgN/AHYDgAOBA4IAdwODA4QDhQOGA4cDiADXA4kAdQOKA4sDjAONA44DjwOQA5EDkgCSAJwDkwOUA5UDlgOXA5gDmQOaAE0DmwOcA50DngOfA6ADoQBOA6IDowOkA6UDpgOnA6gDqQOqA6sDrAOtAE8DrgOvA7ADsQOyA7MDtAO1A7YDtwO4A7kDugO7A7wDvQO+A78DwAPBA8IAHwCUA8MDxAPFA8YDxwPIA8kDygPLAKQDzAPNALkA4wPOAFADzwDaA9AD0QPSA9MD1APVA9YD1wPYA9kD2gPbA9wD3QDvA94D3wPgAPAAUQPhA+ID4wPkA+UD5gPnA+gD6QPqA+sD7APtA+4D7wPwABwD8QPyA/MD9AP1A/YD9wP4A/kD+gP7A/wD/QCPAHgD/gAGA/8AUgQAAHkEAQQCBAMEBAQFAHsEBgQHBAgECQQKBAsEDAQNBA4EDwQQBBEEEgB8BBMEFAQVBBYEFwQYBBkEGgCxBBsA4AQcBB0AegQeBB8EIAQhBCIEIwQkBCUEJgQnBCgEKQQqBCsELAQtBC4ELwQwBDEEMgQzBDQENQQ2BDcAFAQ4BDkEOgQ7BDwEPQQ+APQEPwD1BEAEQQRCBEMERARFAJ0AngChBEYERwRIAH0ESQRKBEsETARNBE4ETwRQAFMEUQRSAIgACwRTAAwEVACYBFUACAARBFYEVwRYAMMEWQRaBFsEXARdAMYEXgRfBGAAmwAOAJMEYQCaBGIEYwBUBGQEZQAiBGYAogRnAAUEaADFALQEaQC1BGoAtgRrALcEbADEAAoEbQBVBG4EbwRwAKUEcQRyBHMEdAR1BHYEdwR4BHkEegR7AIoEfAR9BH4EfwSABIEA3QSCBIMEhASFBIYEhwSIBIkEigSLBIwEjQBWBI4EjwSQBJEEkgSTBJQA5QSVBJYElwD8BJgEmQSaBJsEnASdBJ4EnwSgBKEEogSjBKQEpQSmAIYAHgAaBKcEqASpBKoEqwSsBK0ErgSvBLAAGQSxBLIEswS0BLUEtgS3BLgAEgS5BLoEuwADAIUEvAS9AJkAVwS+BL8EwATBBMIEwwTEBMUExgTHBMgEyQTKBMsEzATNBM4EzwDuBNAAFgTRBNIE0wTUBNUE1gTXBNgA9gTZANkE2gTbBNwE3QTeBN8AjATgABUE4QTiBOME5ATlBOYE5wToBOkAWATqAH4E6wTsBO0E7gTvAIAE8ATxBPIE8wCBBPQE9QT2BPcE+AT5BPoE+wB/BPwE/QT+BP8FAAUBBQIFAwUEBQUFBgUHBQgFCQUKBQsFDAUNBQ4FDwUQBREAQgUSBRMFFAUVBRYFFwUYBRkFGgUbBRwFHQUeBR8FIAUhAFkFIgUjBSQFJQUmBScFKAUpBSoAWgUrBSwFLQUuBS8FMAUxBTIFMwU0BTUFNgU3BTgFOQU6AFsFOwU8BT0AXAU+AOwFPwVABUEAugVCBUMFRAVFBUYAlgVHBUgFSQVKBUsFTAVNBU4FTwVQAF0FUQVSBVMA5wVUBVUFVgVXBVgFWQATBVoFWwVcBV0FXgVfBWAFYQViBWMFZAVlBWYCQ1IETlVMTAd1bmkwMEEwB0FFYWN1dGUHdW5pMDFFMgZBYnJldmUHdW5pMUVBRQd1bmkxRUI2B3VuaTFFQjAHdW5pMUVCMgd1bmkxRUI0B3VuaTAxQ0QHdW5pMUVBNAd1bmkxRUFDB3VuaTFFQTYHdW5pMUVBOAd1bmkxRUFBB3VuaTAyMDAHdW5pMDFERQd1bmkwMjI2B3VuaTFFQTAHdW5pMDFFMAhBZW1hY3Jvbgd1bmkxRUEyB3VuaTAyMDIHdW5pMkM2RAdBbWFjcm9uB0FvZ29uZWsKQXJpbmdhY3V0ZQd1bmkxRTAwB3VuaTAyM0EHdW5pMUUwMgd1bmkxRTA0B3VuaUE3QjQHdW5pMDE4MQd1bmkxRTA2B3VuaTAyNDMHdW5pMUUwOAtDY2lyY3VtZmxleApDZG90YWNjZW50B3VuaUE3QjMHdW5pMDE4Nwd1bmkwMjNCB3VuaTAxRjEHdW5pMDFDNAd1bmkwMTg5BkRjYXJvbgd1bmkxRTEwB3VuaTFFMTIGRGNyb2F0B3VuaTFFMEEHdW5pMUUwQwd1bmkwMzk0B3VuaTAxOEEHdW5pMUUwRQd1bmkwMUYyB3VuaTAxQzUGRWJyZXZlBkVjYXJvbgd1bmkwMjI4B3VuaTFFMUMHdW5pMUVCRQd1bmkxRTE4B3VuaTFFQzYHdW5pMUVDMAd1bmkxRUMyB3VuaTFFQzQHdW5pMDIwNApFZG90YWNjZW50B3VuaTFFQjgHdW5pMUVCQQd1bmkwMjA2B0VtYWNyb24HdW5pMUUxNgd1bmkxRTE0A0VuZwdFb2dvbmVrB3VuaTAxOTAHdW5pMDE4RQd1bmkwMUE5B3VuaTAyNDYHdW5pMUVCQwd1bmkxRTFBB3VuaTAxQjcHdW5pMDFFRQd1bmkwMUI4B3VuaTFFMUUHdW5pMDE5MQd1bmkwMUY0B3VuaTAxOTQGR2Nhcm9uC0djaXJjdW1mbGV4B3VuaTAxMjIKR2RvdGFjY2VudAd1bmkxRTlFB3VuaTAxOTMHdW5pMDI0MQd1bmkxRTIwB3VuaTAxRTQESGJhcgd1bmkxRTJBB3VuaTAyMUUHdW5pMUUyOAtIY2lyY3VtZmxleAd1bmkxRTI2B3VuaTFFMjIHdW5pMUUyNAd1bmlBNzI2B3VuaUE3QUEHdW5pQTc4RAJJShBJYWN1dGVfSi5sb2NsTkxEBklicmV2ZQd1bmkwMUNGB3VuaTAyMDgHdW5pMUUyRQd1bmkxRUNBB3VuaTFFQzgHdW5pMDIwQQdJbWFjcm9uB0lvZ29uZWsHdW5pMDE5Ngd1bmkwMjZBB3VuaTAxOTcGSXRpbGRlB3VuaTFFMkMLSmNpcmN1bWZsZXgHdW5pQTdCMgd1bmkwMjQ4B3VuaTFFMzAHdW5pMDFFOAd1bmkwMTM2B3VuaTFFMzIHdW5pMDE5OAd1bmkxRTM0B3VuaUE3NDAHdW5pMDFDNwZMYWN1dGUHdW5pMDIzRAd1bmlBN0FEBkxjYXJvbgd1bmkxRTNDB3VuaTAxM0IETGRvdAd1bmkxRTM2B3VuaTFFMzgHdW5pMkM2MAd1bmkwMUM4B3VuaTFFM0EHdW5pMkM2Mgd1bmkxRTNFB3VuaTFFNDAHdW5pMUU0Mgd1bmkwMTlDB3VuaTAxQ0EGTmFjdXRlBk5jYXJvbgd1bmkxRTRBB3VuaTAxNDUHdW5pMUU0NAd1bmkxRTQ2B3VuaTAxRjgHdW5pMDE5RAd1bmkwMUNCB3VuaTFFNDgHdW5pMDIyMAd1bmkwMjIyBk9icmV2ZQd1bmkwMUQxB3VuaTAxOUYHdW5pMUVEMAd1bmkxRUQ4B3VuaTFFRDIHdW5pMUVENAd1bmkxRUQ2B3VuaTAyMEMHdW5pMDIyQQd1bmkwMjJFB3VuaTAyMzAHdW5pMUVDQwd1bmkyMTI2B3VuaTFFQ0UFT2hvcm4HdW5pMUVEQQd1bmkxRUUyB3VuaTFFREMHdW5pMUVERQd1bmkxRUUwDU9odW5nYXJ1bWxhdXQHdW5pMDIwRQdPbWFjcm9uB3VuaTFFNTIHdW5pMUU1MAd1bmkwM0E5B3VuaUE3QjYHdW5pMDFFQQd1bmkwMUVDB3VuaTAxODYLT3NsYXNoYWN1dGUHdW5pMUU0Qwd1bmkxRTRFB3VuaTAyMkMHdW5pMUU1NAd1bmkxRTU2B3VuaTAxQTQHdW5pMkM2Mwd1bmkwMjRBBlJhY3V0ZQZSY2Fyb24HdW5pMDE1Ngd1bmkwMjEwB3VuaTFFNTgHdW5pMUU1QQd1bmkxRTVDB3VuaTAyMTIHdW5pMUU1RQd1bmkwMjRDB3VuaTJDNjQGU2FjdXRlB3VuaTFFNjQHdW5pQTc4Qgd1bmkxRTY2B3VuaTAxOEYLU2NpcmN1bWZsZXgHdW5pMDIxOAd1bmkxRTYwB3VuaTFFNjIHdW5pMUU2OAVTaWdtYQd1bmlBN0E4A1RfaARUYmFyBlRjYXJvbgd1bmkwMTYyB3VuaTFFNzAHdW5pMDIxQQd1bmkwMjNFB3VuaTFFNkEHdW5pMUU2Qwd1bmkwMUFDB3VuaTFFNkUHdW5pMDFBRQZVMUQ0NTMHdW5pMDI0NAZVYnJldmUHdW5pMDFEMwd1bmkxRTc2B3VuaTAyMTQHdW5pMDFENwd1bmkxRTcyB3VuaTAxRDkHdW5pMDFEQgd1bmkwMUQ1B3VuaTFFRTQHdW5pMUVFNgVVaG9ybgd1bmkxRUU4B3VuaTFFRjAHdW5pMUVFQQd1bmkxRUVDB3VuaTFFRUUNVWh1bmdhcnVtbGF1dAd1bmkwMjE2B1VtYWNyb24HdW5pMUU3QQdVb2dvbmVrB3VuaTAxQjEFVXJpbmcGVXRpbGRlB3VuaTFFNzgHdW5pMUU3NAd1bmkxRTdFB3VuaTAxQjIHdW5pMUU3Qwd1bmkwMjQ1BldhY3V0ZQtXY2lyY3VtZmxleAlXZGllcmVzaXMHdW5pMUU4Ngd1bmkxRTg4BldncmF2ZQd1bmkyQzcyB3VuaTFFOEMHdW5pMUU4QQtZY2lyY3VtZmxleAd1bmkxRThFB3VuaTFFRjQGWWdyYXZlB3VuaTAxQjMHdW5pMUVGNgd1bmkwMjMyB3VuaTAyNEUHdW5pMUVGOAZaYWN1dGUHdW5pMUU5MApaZG90YWNjZW50B3VuaTFFOTIHdW5pMUU5NAd1bmkwMUI1BGEuc2MJYWFjdXRlLnNjBmFicmV2ZQlhYnJldmUuc2MHdW5pMUVBRgp1bmkxRUFGLnNjB3VuaTFFQjcKdW5pMUVCNy5zYwd1bmkxRUIxCnVuaTFFQjEuc2MHdW5pMUVCMwp1bmkxRUIzLnNjB3VuaTFFQjUKdW5pMUVCNS5zYwd1bmkwMUNFCnVuaTAxQ0Uuc2MOYWNpcmN1bWZsZXguc2MHdW5pMUVBNQp1bmkxRUE1LnNjB3VuaTFFQUQKdW5pMUVBRC5zYwd1bmkxRUE3CnVuaTFFQTcuc2MHdW5pMUVBOQp1bmkxRUE5LnNjB3VuaTFFQUIKdW5pMUVBQi5zYwhhY3V0ZS5zYwlhY3V0ZWNvbWIOYWN1dGVjb21iLmNhc2ULdW5pMDMwMTAzMDQHdW5pMURDNwd1bmkwMjAxCnVuaTAyMDEuc2MMYWRpZXJlc2lzLnNjB3VuaTAxREYHdW5pMDIyNwd1bmkxRUExCnVuaTFFQTEuc2MHdW5pMDFFMQVhZS5zYwdhZWFjdXRlCmFlYWN1dGUuc2MHdW5pMDFFMwlhZ3JhdmUuc2MHdW5pMUVBMwp1bmkxRUEzLnNjB3VuaTAyMDMKdW5pMDIwMy5zYwd1bmkwMjUxB2FtYWNyb24KYW1hY3Jvbi5zYwxhbXBlcnNhbmQuc2MHYW9nb25lawphb2dvbmVrLnNjB3VuaTAyQkMIYXJpbmcuc2MKYXJpbmdhY3V0ZQ1hcmluZ2FjdXRlLnNjB3VuaTFFMDEHdW5pMkM2NQdhdC5jYXNlCWF0aWxkZS5zYwRiLnNjDmJhY2tzbGFzaC5jYXNlB2JhcmNvbXAHdW5pMUUwMwd1bmkxRTA1B3VuaUE3QjUHdW5pMDI1Mwd1bmkwMjk4B3VuaTI1QzYJZmlsbGVkYm94B3VuaTFFMDcOYnJhY2VsZWZ0LmNhc2UPYnJhY2VyaWdodC5jYXNlEGJyYWNrZXRsZWZ0LmNhc2URYnJhY2tldHJpZ2h0LmNhc2UHdW5pMDMyRQx1bmkwMzJFLmNhc2UHdW5pMDMwNgx1bmkwMzA2LmNhc2ULdW5pMDMwNjAzMDEQdW5pMDMwNjAzMDEuY2FzZQt1bmkwMzA2MDMwMBB1bmkwMzA2MDMwMC5jYXNlC3VuaTAzMDYwMzA5EHVuaTAzMDYwMzA5LmNhc2ULdW5pMDMwNjAzMDMQdW5pMDMwNjAzMDMuY2FzZQd1bmkwMzJGB3VuaTAzMTEMdW5pMDMxMS5jYXNlB3VuaTAxODALYnVsbGV0LmNhc2UHdW5pMjIxOQRjLnNjA2NfaANjX3QJY2FjdXRlLnNjB3VuaTAzMTAHdW5pMDMwQwt1bmkwMzBDLmFsdAx1bmkwMzBDLmNhc2UJY2Nhcm9uLnNjC2NjZWRpbGxhLnNjB3VuaTFFMDkKdW5pMUUwOS5zYwtjY2lyY3VtZmxleA5jY2lyY3VtZmxleC5zYwpjZG90YWNjZW50DWNkb3RhY2NlbnQuc2MHdW5pMjBCNQd1bmkwMzI3DHVuaTAzMjcuY2FzZQd1bmlBQjUzB3VuaTAxODgHdW5pMDMyRAd1bmkwMzAyDHVuaTAzMDIuY2FzZQt1bmkwMzAyMDMwMRB1bmkwMzAyMDMwMS5jYXNlC3VuaTAzMDIwMzAwEHVuaTAzMDIwMzAwLmNhc2ULdW5pMDMwMjAzMDkQdW5pMDMwMjAzMDkuY2FzZQt1bmkwMzAyMDMwMxB1bmkwMzAyMDMwMy5jYXNlB3VuaTAxQzIHdW5pMDFDMAd1bmkwMUMxB3VuaTAxQzMHdW5pQTc4OQ1jb2xvbm1vbmV0YXJ5CmNvbW1hLmRub20KY29tbWEubnVtcgpjb21tYS5zdXBzB3VuaTAzMTMHdW5pMDMyNgt1bmkwMzI2LmFsdAx1bmkwMzI2LmNhc2UHdW5pMDMxMgx1bmkwMzEyLmNhc2UHdW5pMDJCQgd1bmkyMDUyB3VuaTAyM0MEZC5zYwd1bmkwMzBGDHVuaTAzMEYuY2FzZQZkY2Fyb24JZGNhcm9uLnNjB3VuaTFFMTEHdW5pMUUxMwlkY3JvYXQuc2MHdW5pMUUwQgd1bmkxRTBECnVuaTFFMEQuc2MHdW5pMDI1Nwd1bmkwMzI0DHVuaTAzMjQuY2FzZQd1bmkwMzA4DHVuaTAzMDguY2FzZQd1bmkyMjE1B3VuaTFFMEYKdW5pMUUwRi5zYwRkb25nB3VuaTAzNTgHdW5pMDMwNwx1bmkwMzA3LmNhc2UMZG90YmVsb3djb21iEWRvdGJlbG93Y29tYi5jYXNlB3VuaTAyRUUHdW5pMDJCQQlhcnJvd2Rvd24HdHJpYWdkbgd1bmkyNUJEB3VuaTAyNTYHdW5pMDFGMwd1bmkwMUM2CnVuaTAxQzYuc2MEZS5zYwllYWN1dGUuc2MGZWJyZXZlCWVicmV2ZS5zYwZlY2Fyb24JZWNhcm9uLnNjB3VuaTAyMjkHdW5pMUUxRAp1bmkxRTFELnNjDmVjaXJjdW1mbGV4LnNjB3VuaTFFQkYKdW5pMUVCRi5zYwd1bmkxRTE5B3VuaTFFQzcKdW5pMUVDNy5zYwd1bmkxRUMxCnVuaTFFQzEuc2MHdW5pMUVDMwp1bmkxRUMzLnNjB3VuaTFFQzUKdW5pMUVDNS5zYwd1bmkwMjA1CnVuaTAyMDUuc2MMZWRpZXJlc2lzLnNjCmVkb3RhY2NlbnQNZWRvdGFjY2VudC5zYwd1bmkxRUI5CnVuaTFFQjkuc2MJZWdyYXZlLnNjB3VuaTFFQkIKdW5pMUVCQi5zYwplaWdodC5kbm9tCGVpZ2h0LmxmCmVpZ2h0Lm51bXIKZWlnaHQuc2luZgplaWdodC5zdWJzCmVpZ2h0LnN1cHMHdW5pMjA4OAd1bmkyMDc4B3VuaTAyMDcKdW5pMDIwNy5zYwdlbWFjcm9uCmVtYWNyb24uc2MHdW5pMUUxNwp1bmkxRTE3LnNjB3VuaTFFMTUKdW5pMUUxNS5zYwtlbWRhc2guY2FzZQhlbXB0eXNldAtlbmRhc2guY2FzZQNlbmcGZW5nLnNjB2VvZ29uZWsKZW9nb25lay5zYwd1bmkwMjVCB3VuaTAyODMJZXN0aW1hdGVkB3VuaTAyNDcGZXRoLnNjB3VuaTFFQkQKdW5pMUVCRC5zYwd1bmkxRTFCB3VuaTAxREQERXVybwlleGNsYW0uc2MNZXhjbGFtZG93bi5zYwd1bmkwMjkyB3VuaTAxRUYHdW5pMDFCOQRmLnNjA2ZfZgVmX2ZfaQVmX2ZfbANmX2oHdW5pMUUxRgpmaWd1cmVkYXNoB3VuaTIwMDcHdW5pMDJDOQlmaXZlLmRub20HZml2ZS5sZglmaXZlLm51bXIJZml2ZS5zaW5mCWZpdmUuc3VicwlmaXZlLnN1cHMLZml2ZWVpZ2h0aHMHdW5pMjA4NQd1bmkyMDc1C2ZvdW5kcnlpY29uCWZvdXIuZG5vbQdmb3VyLmxmCWZvdXIubnVtcglmb3VyLnNpbmYJZm91ci5zdWJzCWZvdXIuc3Vwcwd1bmkyMDg0B3VuaTIwNzQHdW5pMDJDQgRnLnNjB3VuaTAxRjUHdW5pMDI2MwlnYnJldmUuc2MGZ2Nhcm9uCWdjYXJvbi5zYwtnY2lyY3VtZmxleA5nY2lyY3VtZmxleC5zYwd1bmkwMTIzCnVuaTAxMjMuc2MKZ2RvdGFjY2VudA1nZG90YWNjZW50LnNjDWdlcm1hbmRibHMuc2MHdW5pMDI2MAd1bmkwMjk0B3VuaTAyQzAHdW5pMDI5NQd1bmkwMjQyB3VuaTFFMjEKdW5pMUUyMS5zYwlncmF2ZWNvbWIOZ3JhdmVjb21iLmNhc2ULdW5pMDMwMDAzMDQHdW5pMURDNQd1bmkwMUU1B3VuaTIwQjISZ3VpbGxlbW90bGVmdC5jYXNlE2d1aWxsZW1vdHJpZ2h0LmNhc2USZ3VpbHNpbmdsbGVmdC5jYXNlE2d1aWxzaW5nbHJpZ2h0LmNhc2UEaC5zYwd1bmkyMDBBBGhiYXIHaGJhci5zYwd1bmkxRTJCCnVuaTFFMkIuc2MHdW5pMDIxRgd1bmkxRTI5C2hjaXJjdW1mbGV4DmhjaXJjdW1mbGV4LnNjB3VuaTFFMjcHdW5pMUUyMwd1bmkxRTI1CnVuaTFFMjUuc2MHdW5pQTcyNwd1bmkwMjY2B3VuaTAyQjANaG9va2Fib3ZlY29tYhJob29rYWJvdmVjb21iLmNhc2UHdW5pMjAxNQd1bmkwMzFCDHVuaTAzMUIuY2FzZQd1bmkwMjY1B3VuaTAzMEIMdW5pMDMwQi5jYXNlC2h5cGhlbi5jYXNlB3VuaTIwMTAEaS5zYxBpYWN1dGVfai5sb2NsTkxEBmlicmV2ZQlpYnJldmUuc2MHdW5pMDFEMA5pY2lyY3VtZmxleC5zYwd1bmkwMjA5CnVuaTAyMDkuc2MMaWRpZXJlc2lzLnNjB3VuaTFFMkYKdW5pMUUyRi5zYwlpLmxvY2xUUksHdW5pMUVDQgp1bmkxRUNCLnNjC2RvdGxlc3NpLnNjCWlncmF2ZS5zYwd1bmkxRUM5CnVuaTFFQzkuc2MHdW5pMDIwQgp1bmkwMjBCLnNjAmlqB2ltYWNyb24KaW1hY3Jvbi5zYwd1bmkyMjA2B2lvZ29uZWsKaW9nb25lay5zYwd1bmkwMjY5B3VuaTAyNjgPdW5pMDI2OC5kb3RsZXNzBml0aWxkZQlpdGlsZGUuc2MHdW5pMUUyRARqLnNjB3VuaTAxRjALamNpcmN1bWZsZXgOamNpcmN1bWZsZXguc2MHdW5pMDI5RAd1bmkwMjM3B3VuaTAyNDkEay5zYwd1bmkxRTMxB3VuaTAxRTkHdW5pMDEzNwp1bmkwMTM3LnNjB3VuaTFFMzMMa2dyZWVubGFuZGljD2tncmVlbmxhbmRpYy5zYwd1bmkwMTk5B3VuaTIwQUQHdW5pMUUzNQd1bmlBNzQxBGwuc2MGbGFjdXRlCWxhY3V0ZS5zYwd1bmkwMTlCB3VuaTAxOUEHdW5pMDI2QwZsY2Fyb24JbGNhcm9uLnNjB3VuaTFFM0QHdW5pMDEzQwp1bmkwMTNDLnNjBGxkb3QHbGRvdC5zYwd1bmkxRTM3CnVuaTFFMzcuc2MHdW5pMUUzOQd1bmkyQzYxCWFycm93bGVmdAd1bmkyNUMwB3VuaTI1QzEHdW5pMjdFOARsaXJhB3VuaTIwQkEHdW5pMjExMwd1bmkwMUM5CnVuaTAxQzkuc2MHdW5pMUUzQgp1bmkxRTNCLnNjDmxsaW5lYmVsb3djb21iB3VuaTAyNkIFbG9uZ3MHdW5pMDMzMglsc2xhc2guc2MEbS5zYwd1bmkxREM0B3VuaTAzMzEMdW5pMDMzMS5jYXNlB3VuaTAzMDQMdW5pMDMwNC5jYXNlC3VuaTAzMDQwMzAxC3VuaTAzMDQwMzAwB3VuaTFEQzYHdW5pMUUzRgd1bmkyMEJDB3VuaTFFNDEHdW5pMUU0Mwp1bmkxRTQzLnNjB3VuaTAwQjUHdW5pMDJENwZtaW51dGUHdW5pMDI2RgRuLnNjBm5hY3V0ZQluYWN1dGUuc2MHdW5pMjBBNgtuYXBvc3Ryb3BoZQZuY2Fyb24JbmNhcm9uLnNjB3VuaTFFNEIHdW5pMDE0Ngp1bmkwMTQ2LnNjB3VuaTFFNDUKdW5pMUU0NS5zYwd1bmkxRTQ3CnVuaTFFNDcuc2MHdW5pMDFGOQd1bmkwMjcyCW5pbmUuZG5vbQduaW5lLmxmCW5pbmUubnVtcgluaW5lLnNpbmYJbmluZS5zdWJzCW5pbmUuc3Vwcwd1bmkyMDg5B3VuaTIwNzkHdW5pMDFDQwp1bmkwMUNDLnNjB3VuaTAxOUUHdW5pMUU0OQp1bmkxRTQ5LnNjCW50aWxkZS5zYwd1bmkyMTE2BG8uc2MJb2FjdXRlLnNjB3VuaTAyNzUGb2JyZXZlCW9icmV2ZS5zYwd1bmkwMUQyDm9jaXJjdW1mbGV4LnNjB3VuaTFFRDEKdW5pMUVEMS5zYwd1bmkxRUQ5CnVuaTFFRDkuc2MHdW5pMUVEMwp1bmkxRUQzLnNjB3VuaTFFRDUKdW5pMUVENS5zYwd1bmkxRUQ3CnVuaTFFRDcuc2MHdW5pMDIwRAp1bmkwMjBELnNjDG9kaWVyZXNpcy5zYwd1bmkwMjJCCnVuaTAyMkIuc2MHdW5pMDIyRgd1bmkwMjMxCnVuaTAyMzEuc2MHdW5pMUVDRAp1bmkxRUNELnNjBW9lLnNjB3VuaTAzMjgMdW5pMDMyOC5jYXNlCW9ncmF2ZS5zYwd1bmkxRUNGCnVuaTFFQ0Yuc2MFb2hvcm4Ib2hvcm4uc2MHdW5pMUVEQgp1bmkxRURCLnNjB3VuaTFFRTMKdW5pMUVFMy5zYwd1bmkxRURECnVuaTFFREQuc2MHdW5pMUVERgp1bmkxRURGLnNjB3VuaTFFRTEKdW5pMUVFMS5zYw1vaHVuZ2FydW1sYXV0EG9odW5nYXJ1bWxhdXQuc2MHdW5pMDIwRgp1bmkwMjBGLnNjB29tYWNyb24Kb21hY3Jvbi5zYwd1bmkxRTUzCnVuaTFFNTMuc2MHdW5pMUU1MQp1bmkxRTUxLnNjB3VuaUE3QjcIb25lLmRub20Gb25lLmxmCG9uZS5udW1yCG9uZS5zaW5mCG9uZS5zdWJzCG9uZS5zdXBzCW9uZWVpZ2h0aAd1bmkyMDgxB3VuaTAwQjkHdW5pMjE1Mwd1bmkwMUVCCnVuaTAxRUIuc2MHdW5pMDFFRAd1bmkwMjU0CW9zbGFzaC5zYwtvc2xhc2hhY3V0ZQ5vc2xhc2hhY3V0ZS5zYwlvdGlsZGUuc2MHdW5pMUU0RAp1bmkxRTRELnNjB3VuaTFFNEYKdW5pMUU0Ri5zYwd1bmkwMjJECnVuaTAyMkQuc2MHdW5pMDIyMwRwLnNjB3VuaTFFNTUOcGFyZW5sZWZ0LmNhc2UPcGFyZW5yaWdodC5jYXNlB3VuaTFFNTcLcGVyaW9kLmRub20LcGVyaW9kLm51bXILcGVyaW9kLnN1cHMTcGVyaW9kY2VudGVyZWQuY2FzZRZwZXJpb2RjZW50ZXJlZC5sb2NsQ0FUG3BlcmlvZGNlbnRlcmVkLmxvY2xDQVQuY2FzZRlwZXJpb2RjZW50ZXJlZC5sb2NsQ0FULnNjEXBlcmlvZGNlbnRlcmVkLnNjBnBlc2V0YQd1bmkyMEIxB3VuaTAxQTUHdW5pMDJCOQd1bmkxRDdEB3VuaTIwMDgEcS5zYwd1bmkwMjRCC3F1ZXN0aW9uLnNjD3F1ZXN0aW9uZG93bi5zYwtxdW90ZWRibC5zYw9xdW90ZWRibGxlZnQuc2MQcXVvdGVkYmxyaWdodC5zYwxxdW90ZWxlZnQuc2MNcXVvdGVyaWdodC5zYw5xdW90ZXNpbmdsZS5zYwRyLnNjBnJhY3V0ZQlyYWN1dGUuc2MHdW5pMURDQQZyY2Fyb24JcmNhcm9uLnNjB3VuaTAxNTcKdW5pMDE1Ny5zYwd1bmkwMjExCnVuaTAyMTEuc2MHdW5pMUU1OQd1bmkxRTVCCnVuaTFFNUIuc2MHdW5pMUU1RAd1bmkwMjdFB3VuaTAyN0QKYXJyb3dyaWdodAd1bmkyNUI2B3VuaTI1QjcHdW5pMjdFOQd1bmkwMzI1B3VuaTAzMEEMdW5pMDMwQS5jYXNlB3VuaTAyQkYHdW5pMDJCRQd1bmkwMjEzCnVuaTAyMTMuc2MHdW5pMUU1Rgp1bmkxRTVGLnNjB3VuaTAyNEQHdW5pMjBCRAd1bmkyMEI5BHMuc2MDc190BnNhY3V0ZQlzYWN1dGUuc2MHdW5pMUU2NQp1bmkxRTY1LnNjB3VuaUE3OEMJc2Nhcm9uLnNjB3VuaTFFNjcKdW5pMUU2Ny5zYwtzY2VkaWxsYS5zYwd1bmkwMjU5CnVuaTAyNTkuc2MLc2NpcmN1bWZsZXgOc2NpcmN1bWZsZXguc2MHdW5pMDIxOQp1bmkwMjE5LnNjB3VuaTFFNjEKdW5pMUU2MS5zYwd1bmkxRTYzCnVuaTFFNjMuc2MHdW5pMUU2OQp1bmkxRTY5LnNjBnNlY29uZAd1bmkwMkNBCnNldmVuLmRub20Ic2V2ZW4ubGYKc2V2ZW4ubnVtcgpzZXZlbi5zaW5mCnNldmVuLnN1YnMKc2V2ZW4uc3VwcwxzZXZlbmVpZ2h0aHMHdW5pMjA4Nwd1bmkyMDc3B3VuaUE3OEEIc2l4LmRub20Gc2l4LmxmCHNpeC5udW1yCHNpeC5zaW5mCHNpeC5zdWJzCHNpeC5zdXBzB3VuaTIwODYHdW5pMjA3NgpzbGFzaC5jYXNlB3VuaUE3QTkHdW5pMDBBRAx1bmkwMzM2LmNhc2UHdW5pMDMzNQR0LnNjBHRiYXIHdGJhci5zYwZ0Y2Fyb24JdGNhcm9uLnNjB3VuaTAxNjMKdW5pMDE2My5zYwd1bmkxRTcxB3VuaTAyMUIKdW5pMDIxQi5zYwd1bmkyQzY2B3VuaTFFOTcKdW5pMUU5Ny5zYwd1bmkxRTZCB3VuaTFFNkQKdW5pMUU2RC5zYwd1bmkyMDA5B3VuaTAxQUQIdGhvcm4uc2MKdGhyZWUuZG5vbQh0aHJlZS5sZgp0aHJlZS5udW1yCnRocmVlLnNpbmYKdGhyZWUuc3Vicwp0aHJlZS5zdXBzDHRocmVlZWlnaHRocwd1bmkyMDgzB3VuaTAwQjMHdW5pMDMzMAl0aWxkZWNvbWIOdGlsZGVjb21iLmNhc2UHdW5pMDMzNAd1bmkxRTZGCnVuaTFFNkYuc2MHdW5pMDI4OAh0d28uZG5vbQZ0d28ubGYIdHdvLm51bXIIdHdvLnNpbmYIdHdvLnN1YnMIdHdvLnN1cHMHdW5pMjA4Mgd1bmkwMEIyB3VuaTIxNTQEdS5zYwl1YWN1dGUuc2MHdW5pMDI4OQZ1YnJldmUJdWJyZXZlLnNjB3VuaTAxRDQOdWNpcmN1bWZsZXguc2MHdW5pMUU3Nwd1bmkwMjE1CnVuaTAyMTUuc2MMdWRpZXJlc2lzLnNjB3VuaTAxRDgHdW5pMUU3Mwd1bmkwMURBB3VuaTAxREMHdW5pMDFENgd1bmkxRUU1CnVuaTFFRTUuc2MJdWdyYXZlLnNjB3VuaTFFRTcFdWhvcm4IdWhvcm4uc2MHdW5pMUVFOQp1bmkxRUU5LnNjB3VuaTFFRjEKdW5pMUVGMS5zYwd1bmkxRUVCCnVuaTFFRUIuc2MHdW5pMUVFRAp1bmkxRUVELnNjB3VuaTFFRUYKdW5pMUVFRi5zYw11aHVuZ2FydW1sYXV0EHVodW5nYXJ1bWxhdXQuc2MHdW5pMDIxNwp1bmkwMjE3LnNjB3VtYWNyb24KdW1hY3Jvbi5zYwd1bmkxRTdCCnVuaTFFN0Iuc2MHdW5pQTdBRQd1bmlBN0I4B3VuaUE3QjkHdW9nb25lawp1b2dvbmVrLnNjB2Fycm93dXAHdHJpYWd1cAd1bmkyNUIzB3VuaTAyOEEFdXJpbmcIdXJpbmcuc2MGdXRpbGRlCXV0aWxkZS5zYwd1bmkxRTc5CnVuaTFFNzkuc2MHdW5pMUU3NQR2LnNjB3VuaTFFN0YHdW5pMDMwRAd1bmkwMzI5B3VuaTAyQ0MHdW5pMDJDOAd1bmkwMjhCB3VuaTFFN0QHdW5pMDI4QwR3LnNjBndhY3V0ZQl3YWN1dGUuc2MLd2NpcmN1bWZsZXgOd2NpcmN1bWZsZXguc2MJd2RpZXJlc2lzDHdkaWVyZXNpcy5zYwd1bmkxRTg3B3VuaTFFODkGd2dyYXZlCXdncmF2ZS5zYwd1bmkyNUM3B3VuaTI1QTEHdW5pMkM3Mwd1bmkwMkI3B3VuaTIwQTkEeC5zYwd1bmkxRThEB3VuaTFFOEIEeS5zYwl5YWN1dGUuc2MLeWNpcmN1bWZsZXgOeWNpcmN1bWZsZXguc2MMeWRpZXJlc2lzLnNjB3VuaTFFOEYKdW5pMUU4Ri5zYwd1bmkxRUY1CnVuaTFFRjUuc2MGeWdyYXZlCXlncmF2ZS5zYwd1bmkwMUI0B3VuaTFFRjcKdW5pMUVGNy5zYwd1bmkwMjMzCnVuaTAyMzMuc2MHdW5pMDI0Rgd1bmkxRUY5CnVuaTFFRjkuc2MEei5zYwZ6YWN1dGUJemFjdXRlLnNjCXpjYXJvbi5zYwd1bmkxRTkxCnpkb3RhY2NlbnQNemRvdGFjY2VudC5zYwd1bmkxRTkzCnVuaTFFOTMuc2MJemVyby5kbm9tB3plcm8ubGYJemVyby5udW1yCXplcm8uc2luZgl6ZXJvLnN1YnMJemVyby5zdXBzCXplcm8uemVybwd1bmkyMDgwB3VuaTIwNzAHdW5pMjAwQgd1bmkxRTk1B3VuaTFEQkIHdW5pMDFCNgAAAAEAAf//AA8AAQACAA4AAAAAAAADugACAJwABAAbAAEAHQAfAAEAIQAqAAEALQA1AAEANwA7AAEAPQA/AAEAQQBCAAEARQBeAAEAYABgAAEAZABkAAEAZgBpAAEAawBvAAEAcQB1AAEAdwB3AAEAeQB7AAEAfQCDAAEAhwCYAAEAmgCeAAEAoACsAAEArgC8AAEAvgDGAAEAyADJAAEAywDMAAEAzwDfAAEA4QDsAAEA7wDwAAEA8gD6AAEA/AD8AAEA/wEJAAEBCwENAAEBDwERAAEBEwEXAAEBGQEaAAEBGwEbAAIBHQEjAAEBJgEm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AAAAABsgAAAbJgAAAAAAABsgAAAbJgAAAAAAABsgAAAbJgAAAAAAABsgAAAbJgAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAAAAAAAAAGywAAAAAGzIAAAAAAAAAAAAAGzIAAAAAAAAAAAAAGzIAAAAAAAAAAAAAGzIAAAAAAAAAAAAAGzIAAAAAAAAAAAAAGzIAAAAAAAAAAAAAGzIAAAAAAAAAAAAAGzIAAAAAAAAAAAAAGzIAAAAAAAAAAAAAGzIAAAAAAAAAAAAAAAAAAAAAAAAbOAAAAAAAAAAAAAAbOAAAAAAAAAAAAAAbOAAAAAAAAAAAAAAbOAAAAAAAAAAAAAAbOAAAAAAAAAAAAAAbOAAAAAAAAAAAAAAbOAAAAAAAAAAAAAAbOAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AAAAAAAAAAAAAPUoAAAAAAAAAAAAAGz4AAAAAAAAAAAAAGz4AABtQAAAAABtWAAAAABtQAAAAABtWAAAAABtQAAAAABtWAAAAABtQAAAAABtWAAAAABtQAAAAABtWAAAAABtQAAAAABtWAAAAABtQAAAAABtWAAAAABtQAAAAABtWAAAAABtQAAAAABtWAAAAABtQAAAAABtWAAAAABtQAAAAABtWAAAAABtQAAAAABtWAAAAABtQAAAAABtWAAAAABtEAAAAABtKAAAAABtQAAAAABtWAAAAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAAAAG1wAAAAAAAAAAD9uAAAAAAAAAAAAAD9uAAAAAAAAAAAAAD9uAAAAAAAAAAAAAD9uAAAAAAAAAAAAAD9uAAAAAAAAAAAAAD9uAAAAAAAAAAAAAD9uAAAAAAAAAAAAAD9uAAAAAAAAAAAAAD9uAAAAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAG2IAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHDQAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAHEYAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAAAAAAAAAHEYAAAAAAAAAAAAAHEYAAAAAAAAAAAAAHEYAAAAAAAAAAAAAG2gAAAAAO9YAAAAAAAAAAAAAO9YAAAAAAAAAAAAAO9YAAAAAAAAAAAAAO9YAAAAAAAAAAAAAO9YAAAAAAAAAAAAAO9YAAAAAAAAAAAAAO9YAAAAAAAAAAAAAO9YAAAAAAAAAABwEAAAAABwKAAAcEAAAAAAAAAAAAAAbbhwEAAAAABwKAAAcEAAAAAAAAAAAAAAbbhwEAAAAABwKAAAcEBwEAAAAABwKAAAcEBwEAAAAABwKAAAcEAAAAAAAAAAAAAAbbhwEAAAAABwKAAAcEBwEAAAAABwKAAAcEAAAAAAAAAAAAAAbbhwEAAAAABwKAAAcEAAAAAAAAAAAAAAbbhwEAAAAABwKAAAcEBwEAAAAABwKAAAcEAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAAAAAAAAbbgAAAAAAAAAAPFoAAAAAAAAAAAAAG3QAAAAAAAAAAAAAPFoAAAAAAAAAABuAAAAbhgAAAAAAAAAAAAAbjAAAAAAAABuAAAAbhgAAAAAAAAAAAAAbegAAAAAAABuAAAAbhgAAAAAAAAAAAAAbjAAAAAAAABuAAAAbhgAAAAAAABuAAAAbhgAAAAAAABuAAAAbhgAAAAAAAAAAAAAbjAAAAAAAABuAAAAbhgAAAAAAABuAAAAbhgAAAAAAABuAAAAbhgAAAAAAAAAAAAAbjAAAAAAAAAAAG6QAAAAAAAAAAAAAG54AAAAAAAAAAAAAG5gAAAAAAAAAAAAAG5gAAAAAAAAAAAAAG5gAAAAAAAAAAAAAG54AAAAAAAAAAAAAG5gAAAAAAAAAAAAAG5gAAAAAAAAAAAAAG54AAAAAAAAAAAAAG5gAAAAAAAAAAAAAG54AAAAAAAAAAAAAG5gAAAAAAAAAAAAAG54AAAAAAAAAAAAAG5gAAAAAAAAAAAAAG54AAAAAAAAAAAAAG5gAAAAAAAAAAAAAG5gAAAAAAAAAAAAAG54AAAAAAAAAAAAAG5gAAAAAAAAAAAAAG54AAAAAAAAAAAAAG5gAAAAAAAAAAAAAG54AAAAAAAAAAAAAG5gAAAAAAAAAAAAAG54AAAAAAAAAAAAAG5gAAAAAAAAAAAAAG54AAAAAAAAAAAAAG6QAAAAAAAAAAAAAG5gAAAAAAAAAAAAAG54AAAAAAAAAAAAAG6QAAAAAAAAAAAAAG54AAAAAAAAAAAAAG5IAAAAAAAAAAAAAG6QAAAAAAAAAAAAAG5gAAAAAAAAAAAAAG54AAAAAAAAAAAAAG6QAABvIAAAAABvOAAAAAAAAAAAAAAAAAAAbwhvIAAAAABvOAAAAAAAAAAAAAAAAAAAbwhuqAAAAABuwAAAAABvIAAAAABvOAAAAAAAAAAAAAAAAAAAbwhvIAAAAABvOAAAAABvIAAAAABvOAAAAAAAAAAAAAAAAAAAbwhvIAAAAABvOAAAAAAAAAAAAAAAAAAAbwhvIAAAAABvOAAAAAAAAAAAAAAAAAAAbwhvIAAAAABvOAAAAABu2AAAAABu8AAAAABvIAAAAABvOAAAAABvIAAAAABvOAAAAAAAAAAAAAAAAAAAbwhvIAAAAABvOAAAAAAAAAAAAAAAAAAAbwhvIAAAAABvOAAAAABvUAAAAABvaAAAAAAAAAAAAAAAAAAAb4AAAG+YAAAAAAAAAAAAAG+YAAAAAAAAAAAAAG+YAAAAAAAAAAAAAG+YAAAAAAAAAAAAAG+YAAAAAAAAAAAAAG+YAAAAAAAAAAAAAG+YAAAAAAAAAAAAAG+YAAAAAAAAAAAAAG+YAAAAAAAAAAAAAG+YAAAAAAAAAAAAAG+YAAAAAAAAAAAAAG+YAAAAAAAAAAAAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAAAAAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAb7AAAG/IAAAAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/gAAAAAb7AAAG/IAAAAAAAAAAAAAG/gb/hwEAAAAABwKAAAcEBwEAAAAABwKAAAcEAAAPHgAAAAAAAAAAAAAPHgAAAAAAAAAAAAAPHgAAAAAAAAAAAAAPHgAAAAAAAAAAAAAPHgAAAAAAAAAAAAAPHgAAAAAAAAAAAAAPHgAAAAAAAAAAAAAPHgAAAAAAAAAAAAAPHgAAAAAAAAAAAAAPHgAAAAAAAAAAAAAPHgAAAAAAAAAAAAAPHgAAAAAAAAAABwWAAAAABwcAAAAAAAAAAAAAAAAAAAcIhwWAAAAABwcAAAAAAAAAAAAAAAAAAAcIhwWAAAAABwcAAAAAAAAAAAAAAAAAAAcIhwWAAAAABwcAAAAAAAAAAAAAAAAAAAcIhwWAAAAABwcAAAAABwWAAAAABwcAAAAAAAAAAAAAAAAAAAcIhwWAAAAABwcAAAAAAAAAAAAAAAAAAAcIhwWAAAAABwcAAAAABwWAAAAABwcAAAAAAAAAAAAAAAAAAAcIhwWAAAAABwcAAAAAAAAAAAAAAAAAAAcIgAAAAAcQAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAcQAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAcKAAAHC4AAAAAAAAcQAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAcQAAAHEYAAAAAAAAcQAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAcQAAAHEYAAAAAAAAcQAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAcQAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAcQAAAHEYAAAAAAAAcQAAAHEYAAAAAAAAcQAAAHEYAAAAAAAAcQAAAHEYAAAAAAAAcQAAAHEYAAAAAAAAcQAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAcQAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAcQAAAHEYAAAAAAAAAAAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAAAAAAHEYAAAAAAAAAAAAAHEYAAAAAAAAAAAAAHEYAAAAAAAAAAAAAHEYAAAAAAAAAAAAAHEYAAAAAAAAcQAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAcQAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAcQAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAcQAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAAAAAAHDQAAAAAAAAcQAAAHEYAAAAAAAAcQAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAcQAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAcQAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAcQAAAHEYAAAAAAAAAAAAAHDoAAAAAAAAcQAAAHEYAAAAAAAAAAAAAAAAcTAAAAAAAAAAAAAAcTAAAAAAAAAAAAAAcTAAAAAAAAAAAAAAcTAAAAAAAAAAAAAAcTAABAekAAAABAQ8DmwABAfkDcAABAd0AAAABAfgAAAABAf8DcAABASIAAAABAUIF3AABA00DowABAMEF3AABAswDowABAqUAUAABAh4AAAABAxYAAAABAfkDKgABAgYACgABAgkC7gABAPoGQwABAgYD6AABAf8C7gABAVMAAAABAQQAAAABAPwAAAABAVQAAAABAQIF3AABAuID3AABAPwF3AABAtwD3AABAZcDXAABAMAF3AABAqAD3AABAVUF3AABAzUD3AABAaIDXAABAgUAAAABAfwE5wABAtsAZAABAqQAUAABAfIDMgABAsYF3AABAv8GXQABAf4C7gABANoHCAABATsDCAABAZUC7gABAukE1wABAyMAAAABAfsAAAABAj8AFAABArkE1wABAvMAAAABAbgDPgAEAAAAAQAIAAEnYgAMAAEnwAL+AAIAfQAEAAQAAAAIABsAAQAdAB8AFQAhACcAGABIAF4AHwBgAGAANgBkAGQANwBmAGcAOACHAJgAOgCaAJwATADMAMwATwDPAN8AUADhAOwAYQDvAPAAbQDyAPcAbwEoASgAdQEqAUQAdgFGAUkAkQFaAWAAlQFiAWUAnAFuAYsAoAGNAY0AvgGSAZoAvwGcAZwAyAGeAZ4AyQGgAaUAygGnAagA0AGrAawA0gGvAbMA1AG3AbcA2QG6AbsA2gHoAegA3AHsAewA3QHzAfMA3gH1AfUA3wH3AfcA4AH5AfkA4QH7AfsA4gImAiYA4wIsAiwA5AIwAjAA5QIzAjMA5gI+Aj4A5wJQAnMA6AJ9An4BDAKAAoUBDgKNAo4BFAKTApMBFgKVApgBFwLHAscBGwLLAssBHALNAs0BHQLPAs8BHgLRAtEBHwLTAtMBIALcAtwBIQM1AzUBIgM4AzgBIwNlA2UBJAOhA6EBJQOqA8gBJgPOA9MBRQPeA+cBSwP2A/gBVQP8BAcBWAQ/BD8BZARBBEEBZQRFBEUBZgRHBEcBZwRJBEkBaARMBEwBaQRcBFwBagReBF4BawRjBGMBbARmBGYBbQRoBGgBbgRrBGsBbwRtBG0BcARvBG8BcQRzBHMBcgR1BHUBcwR3BHcBdAR5BHkBdQR7BHsBdgSeBJ4BdwSgBKABeASiBKIBeQSkBKQBegSnBKcBewSqBKoBfAStBK0BfQTDBMMBfgTRBNEBfwTTBNMBgATWBNYBgQTZBNkBggTcBNwBgwTeBN4BhATlBOUBhQTnBOcBhgTqBOoBhwT2BPYBiAT4BPgBiQT6BPoBigT8BPwBiwT/BP8BjAUCBQIBjQUIBQgBjgUKBQoBjwUMBQwBkAUuBS4BkQUwBTABkgUyBTIBkwU0BTQBlAU2BTYBlQU4BTgBlgU7BTsBlwU+BT4BmAVABUABmQVDBUMBmgVFBUUBmwVHBUcBnAVJBUkBnQVMBUwBngVOBU4BnwGgDxIPEg8SDxIDQg8SDxIPEg8SDxIPEgNIDxIPEg8SDxIPEgNODxIPEgNUDxIDWg8SDxIPEg8SA2APEg8SDxIDfgN+A34DfgN+A34DfgN+A34DZgN+A34DfgN+A34DfgN+A34DbAN+A34DcgN4A34DfgN+A34DlgOWA5YDlgOWA5YDlgOWA5YDhAOWA5YDlgOKA5YDlgOWA5YDkAOWA5YD3gPeA94D3gPeA94D3gOcA94D3gPeA94D3gOiA94DqAPeA94DrgO6A7QDugPAA8YDzAPeA94D3gPSA9gD3gPeA94D3gPeA+QD6gPwEcoRyg7iEcoRyhHKEcoRyhHKA/YRygP8BAIECBHKEcoEGhHKBA4RygQUBBoRyhHKEcoRygQgEcoRyhHKBCYRygQ4BDgEOAQ4BCwEOAQ4BDIEOAQ4BDgEhgTmBIYEPgSGBNoERATmBIYE2gSGBOYEhgTmBIYE5gSGBOYEhgRKBIYE5gSGBEoEhgTmBIYE5gSGBOYlgASGBOYEhgTmD64EhgSGBOYEUARWBFwEhgRiBGgEbgSGBOYEhgTmBIYE5gSGBHQEegSABIYEhgSGBIwEkgSYBJIEkgSYBJ4EpATOBM4EzgTOBM4P3gTID94Eqg/eBLAP3gTID94P3gSwD94Etg/eBMgP3g/eBLYP3gTID94EyA/eBMgP3gTID94EyA/eBMgP3gTID94EvA/eBMIP3gTID94EyA/eBMgP3gTID94EyA/eBM4P3gTUD94E5gTaBOYE4ATmBOYE5gTsBPIE+AT+BUYFQAVGBQQFRgVGBQoFRgVGBRAFRgVABUYFEAVGBUAFRgVABUYFQAVGBUAFRgVABRYFHAVGBSIFKAVGBUAFRgUuBUYFNAVGBToFRgVABUYFQAVGBUAFRgVABUYFQAVGBUAFRgVGBUAFRgVABUYFZAVMBVIFWAVeBWQFagV2BXAFdgV2BXYFdgV2BXYFlAV8BYIFlAWIBZQFjgWUBZQFlAWUBZoFmgWaBZoFmgWaBZoFmgXEBaAFpgWsBcQFsgXEBbgFxAXEBcQFxAW+EcoFxAXKBdAF1gX0BdwF4gX0BfQF9AXoBe4F9AX6BgYGAAYGBgYGBgABAfEIfgABAfAIuAABAfAIbQABAfAIWwABAiYJkgABAfALIQABAbMIuAABAekJkgABAbkJNAABAbkJKgABAbMG4AABAOgJ4gABAR4JkgABAQcG4AABAOgG4AABAfIIuAABAfIIbQABAfIIWwABAigJkgABAfQI3AABAfQHZwABAfMI8QABAioJ5wABAfQJHAABAfIJMQABAfIJKAABAfIG4AABAfIJ7AABAfIKBAABAfIIdwABAeUJ4gABAeUIawABAeQJ2QABAeUIbQABAeUIVQABAeQITAABAhsJkgABAeUJewABAeUJ7AABAcgIWwABAf4JkgABAcgG4AABAfEHqwABAfgI7wABAfEH1QABAfcHVwABAtYGNgABAtYHqwABAfAHogABAi0IjgABAicI6AABAfEJAgABAfcKHQABAfEKdwABAfcF3AABAfEHzQABAfAGNgABAfAHqwABAfAIDgABAfAHsQABAbAHqwABAbEH1AABAbAIDgABAa8HogABAeYI6AABAbAGNgABAfkGNgABAbAHzQABAfIH1AABAfEIDgABAfEGNgABAs8GNgABAs8IDgABBf0GNgABBssGNgABAfIHqwABAfMH1AABAfIIDgABAfwHaQABAfIHwwABAfwHVwABAfIHsQABAfEHogABAigI6AABAfIHCAABAfIGNgABAfwF3AABAfwJHAABAfIJQgABAfwJKwABAfIJWgABAfwHcwABAfIHzQABAegHqwABAegGNgABAcwHqwABAcwJJgABAcwJHQABAcwIDgABAcwGNgABAZUGNgABAeUHqwABAeYH1AABAeUIDgABAeUHwwABAeQHogABAeUIqgABAeUGNgABAeUJAgABAeUHzQABAeUJQgABAckHqwABAckIDgABAcgHogABAf8I6AABAckGNgABAckHzQABAa4HqwABAa4GNgAEAAAAAQAIAAEb5AAMAAEcggQgAAECCAAFAAYABwAoACkAKgAtAC4ALwAwADEAMgAzADQANQA3ADgAOQA9AD4APwBBAEIARQBoAGkAawBsAG0AbgBvAHEAcgBzAHQAdQB3AHkAegB7AH0AfgB/AIAAgQCCAIMAiACKAJ0AngCgAKEAogCjAKQApQCmAKcAqACpAKsArACuAK8AsACxALIAswC0ALUAtgC3ALgAuQC6ALsAvAC+AMAAwQDCAMMAxADFAMYAyADJAMsA8gDzAPgA+QD6APwA/wEAAQEBAgEDAQQBBQEGAQcBCAEJAQsBDAENAQ8BEAERARMBFAEVARYBFwEZARoBHQEeAR8BIAEhASIBIwEmASgBKgErASwBLQEuAS8BMAExATIBMwE0ATUBNgE3ATgBOQFAAUEBQgFDAUQBRgFHAUgBSQFKAUsBTQFPAVABUQFSAVMBVAFVAVcBWAFZAWYBZwFoAWkBagFrAWwBbQFuAXABcgF0AXYBeAF6AXwBfgGAAYIBhAGGAYgBigGSAZQBlgGXAZgBmgGbAZ0BnwGgAaIBpAGnAasBrwGxAbMBtwG6AbwBwgHDAckB4wHnAesB8gH0AfYB+AH6AiMCJQIrAi0CLgIvAjECMgI9AlACUgJUAlYCWAJZAlsCXQJfAmACYgJkAmYCaAJqAmwCbgJwAnICfQKAAoIChAKNApMClgKYAp8CoAKiAqgCxgLIAsoCzALOAtAC0gLbAuQC7gLvAvEC8gLzAvQC9QL2AvcC+AL5AvoC+wL8Aw0DDgMQAxEDEgMTAxQDFQMWAxcDGAMZAxoDGwMcAx0DHgMfAyADIQMiAyMDJAMlAycDKAMtAy8DMAMxAzIDNgM3AzoDPAM9Az4DPwNAA0EDQgNHA0gDSQNKA0sDTANOA1ADUQNSA1MDVANVA1YDVwNYA1kDWgNjA2QDZQNmA2cDaANpA28DcANxA3sDfQN+A38DhgOHA4gDiQOLA4wDjQOOA48DkAORA5IDkwOUA5UDoAOhA6MDpAOmA6cDqgOsA64DrwOxA7IDtAO2A7gDugO8A74DwAPCA8QDxQPHA84D0APSA94D4APiA+QD5gP2A/gD/AP+BAAEAQQCBAQEBgQpBCsEPgRABEQERgRIBEoESwRNBFsEXQRfBGIEZQRnBGoEbARuBHIEdAR2BHgEegSWBJ0EnwShBKMEpQSmBKkEqwSsBMIE0ATSBNQE1QTXBNgE2gTbBN0E3wTgBOEE4gTjBOQE5gToBOkE6gTrBO0E7wTxBPME9QT3BPkE+wT/BQAFAQUHBQkFCwUNBQ4FEAUWBRgFGQUaBRsFHAUdBR4FHwUgBSEFIgUjBSYFKQUrBSwFLQUvBTEFMwU1BTcFOgU8BT0FPwVBBUIFRAVGBUgFSgVLBU0FWgVcAggEEgQSBBgEHgQeBB4EHgQeBN4E3gTeBN4E3gTeBN4E3gTeBCQEJAQkBCQEJAQkBCQEWgRaBCoEKgQqBDYENgQ2BDYENgQ2BDYENgQwBDYEVARUBFQEVARUBDwEQgRUBEgESAROBE4ETgRUBFQEVARUBFQEVARUBFoGagZqBmoGagZqBmoGagZqBGAGagZqBmoEZgZqBGwEbARsBGwEeAR4BHgEeAR4BHIEeAR4BHgEeAR4BH4EfgSEBIQEhASEBJwEnAScBJwEnASKBJwEkASWBJwEnASoBKgEqASoBKgEqASoBKgEqASoBKIEqBSyFLIUshSyFLIUshSyFLIUsgeWB5YErgeWB5YHlgeWB5YHlgeWB5YHlgeWBLQHlgeWB5YHlgS6B5YEwAeWB5YHlgeWB5YExgTGBMwE2ATYBNgE2ATSBNgE2ATeBOQE6gTwBPAE8ATwBPAE8ATwBPAFSgVKBUoFSgT2BPwFAgUIBUoFSgVKBUoFSgVKBQgFSgUOBRQFGgVKBSAFJgUmBSwFMgVKBTgFPgVKBUQFSgVKBUoFUAXmBVYF5gXmBeYU0BTQFNAU0BTQFNAFXBTQBWgFaAVoBWgFaAViBWgFaAWqBaoFbgWqBaoFbgWqBaoFqgWqBaoFqgV0BaoFegWABaoFhgWqBYwFkgWYBZ4FqgWqBaQFqgWwBbAU/AW2Bc4FzgW8Bc4FzgXOBcIFyAXOBeYF7AXmBdQF5gXsBeYF5gXmBewF2gXgBeYF7AY6BhAF8gY6BhAGEAY6BhAGOgX4Bf4GEAY6BhAGBAY6BhAGOgYKBjoGEAY6BhYGOgYcBiIGOgYoBi4GNAY6BkAGQAZABkwGRgZMBkwGTAZGBkwGTAZMBmoGZAZqBmQGUgZqBmQGagZqBmQGagZkBmoGZAZYBl4GagZqBmQGagZkBmoGcAZ2BoIGiAaCBnwGggaIBqAGrAagBqwGoAagBqwGoAagBqwGjgaUBqAGrAaaBqAGrAagBqwGpgasBwAHAAcABrIHAAcABwAHAAcABwAGuAcABr4GxAbKBtAHAAbWBwAG3AbiBugG7gb6BvQHAAb6BwAHAAcGBwAHBgcGBwwHqAeoByQHJAckByQHJAcSByQHGAceByQHKhUOFQ4VDhUOFQ4VDhUOFQ4HMBUOBzAVDgdCB0IHQgdCB0IHQgc2BzwHQgdCB6gHqAdIB04HqAeoB6gHqAdUB6gHqAeoB6gHWgeoB2AHqAdyB2YHcgdyB2wHcgd4B34HhAeKB5AHlgeoB6gHnAeiB6IHqAeuB64HtAfYB9IH2AfSB9gH0ge6B8AHxgfYB8wH0gfYB94H5AfqCAgICAgIB/AH9ggIB/wICAgICAIICAgOCBoIGggaCBoIFAgaCBoIGgABAxwG4AABAxwH8AABAcMG4AABAfgG4AABAcQG4AABAe8H8AABAe8G4AABAfgIbQABAf8IZgABBKEG4AABAtEG4AABAf8G4AABAg4G4AABAPwH8AABAX8ETAABAvoG4AABAhMIZgABAhMG4AABAe4HaQABAeMG4AABAd8IZgABAd8H8AABAd4IrAABAd8G4AABAdQIZgABAdQG4AABAggG4AABAeUJQQABAeQIrAABAeUH7AABAeEG4AABAeEIkwABAucIZgABAucG4AABAfAG4AABAekIbQABAfAIZgABAbcG4AABAfwHqQABAfYJCgABAfYJmwABAfcI6AABAfAHeQABAfcIPQABAfcHcgABAfcIKwABAuwF3AABAuwG7AABAfYH2gABAfYHuAABAfMG/AABAfcI4AABAfcF7AABAfcHnwABAtUHfQABAgMHYgABAT8HfQABAwEG4AABAgMHmQABAf4I6AABAfcHaQABAf4HYgABAf0HygABAfYHtQABAf4G7AABAf4GsAABAf0IngABAf4HjwABAf4F3AABAgkF3AABAUEIZgABAgIHmQABAf0HYgABAf0G7AABAf0F3AABAgkGNgABAPkIbQABAvUHfQABAQAG4AABAf8GNgABAPYHmQABAOoHaQABAOEHwwABAPEHYgABAPAHygABAPEF3AABAPAHqAABAPEG7AABAOgHQgABAUAHYgABAUEF3AABAPEHjwABAOgGNgABASkF3AABAeQGNgABAPkG4AABAUAG4AABAP0HuAABAToG4AABAP4GNgABAP4G4AABAZMETAABAQkGNgABAwsHYgABAwsF3AABAvoGNgABAgEHYgABAhAHvAABAgAHygABAgEF3AABAgEHjwABAhAGNgABAgEHqQABAfwI6AABAfUHeQABAfwIPQABAfwHcgABAfwIKwABAfsH2gABAfwGMgABAmYIbwABAfsHuAABAfwG/AABAfsIngABAfwGsAABAfwF7AABAfwHnwABAfwIRwABAYQHYgABAYQG7AABAYMHqAABAYQF3AABAbYF3AABAekHYgABATQIbQABATsIZgABATsG4AABAjAF3AABAgUHmQABAfkHaQABAfkIPQABAf8HygABAeUGSgABAf8H6AABAgAF+gABAgAHrQABAlAIXwABAf8HqAABAgAG7AABAfkIeQABAeUG4AABAgAI0AABAgAHjwABAgAF3AABAdgF3AABAdgHjwABAsIHaQABAtIHwwABAskHYgABAsgHygABAtkGNgABAskF3AABAggF3AABAgEHaQABAggHYgABAdAHaQABAdcHYgABAdYHygABAdcG7AABAdcF3AABAdcHjwABAbQHYgABAbQF3AAEAAAAAQAIAAEN+AAMAAEOTAMoAAIAhAAEAAQAAAAIABsAAQAdAB8AFQAhACoAGAAtAC4AIgA5ADkAJAA9AD8AJQBBAEIAKABFAEUAKgBIAF4AKwBgAGAAQgBkAGQAQwBmAGkARAB7AHsASAB9AIMASQCHAJgAUACaAJwAYgChAKwAZQCuALwAcQC+AMYAgADIAMkAiQDLAMwAiwDPAN8AjQDhAOwAngDvAPAAqgDyAPcArAD/AQkAsgELAQ0AvQEPAREAwAETARcAwwEZARoAyAEdASMAygEmASYA0QEoASgA0gEqAUQA0wFGAUsA7gFNAU0A9AFPAVUA9QFXAWAA/AFiAYsBBgGSAZoBMAGcAZwBOQGeAZ4BOgGgAaUBOwGnAagBQQGrAawBQwGvAbMBRQG3AbcBSgG6AbwBSwHCAcMBTgHJAckBUAHjAeMBUQHoAegBUgHsAewBUwHzAfMBVAH1AfUBVQH3AfcBVgH5AfkBVwH7AfsBWAIlAiYBWQIrAjMBWwI9Aj4BZAJQAnMBZgJ9An4BigKAAoUBjAKNAo4BkgKTApMBlAKVApgBlQKfAqABmQLHAscBmwLLAssBnALNAs0BnQLPAs8BngLRAtEBnwLTAtMBoALcAtwBoQLuAu8BogLxAvwBpAMMAygBsAMsAy0BzQMvAzMBzwM1AzUB1AM4AzgB1QM8A0IB1gNHA0wB3QNOA04B4wNQA1oB5ANjA2QB7wNmA2kB8QNvA3EB9QN7A3sB+AN9A38B+QOGA4kB/AOLA5UCAAOgA6ACCwOjA6QCDAOmA6cCDgOqA8gCEAPOA9MCLwPeA+cCNQP2A/gCPwP8BAcCQgQpBCkCTgQrBCsCTwQ+BEECUAREBE0CVARbBF8CXgRiBGMCYwRlBGgCZQRqBG8CaQRyBHsCbwSWBJYCeQSdBKcCegSpBK0ChQTCBMMCigTQBOsCjATtBO0CqATvBO8CqQTxBPECqgTzBPMCqwT1BPwCrAT/BQICtAUHBQ4CuAUQBRACwAUWBRYCwQUYBSMCwgUmBSYCzgUpBSkCzwUrBTgC0AU6BU4C3gVaBVoC8wVcBVwC9AL1BfIF8gXyBfIF8gXyBfIF8gXyBfIF8gXyBfIF8gXyBfIF8gXyBfIF8gXyBfIF8gXyBfIF8gXyBfIF7AXyBfIF/gX+Bf4F+AX+B0IHQgYEBgoHQgdCByQHTgdOB04HTgdOBhAHTgdOBhYHTgdOB04HTgdOB04HTgdOB04HTgdOB04HTgdOB04HTgdOBhwGIgYiCCwHcggsBigILAgsCCwILAeQB5AHkAeQB5AHkAeQB5AHkAeQB5AHkAeQB5AHkAeQB5AHkAYuB5AGNAZABkAGQAY6BkAGQAZGBkwGagZqBmoGagZqBlIGWAZqBmoGagZqBmoGXgZkBmoICAgICAgICAaCBoIGggaCBnAGdgaCBoIGggaCBnwGggg+CD4IPgg+CD4IPgg+CD4IPgg+CD4IPgg+CD4IPgg+CD4IPgg+CD4IPgg+CD4IPgg+CD4IPgg+CD4IPgg+CD4IPgg+CD4IPgg+CD4GlAaUBpQGiAaUBpQGlAaUBpQGjgaUBqAGoAagBqAGoAagBqAGmgagBqAGoAagCowKjAqMBqYGrAqMCowKjAayCOAI4Aa4COAI4AjgBr4I4AjgCOAGxAjgCOAI4AjgCOAI4AjgCOAI4AjgCOAI4AjgCOAI4AjgCOAI4AjgCOAGygbQBtAG0AjyCPII8gjyCPII8gjyBtYG1gbWCQoJCgkKCQoJCgkKCQoJCgkKCQoJCgkQCRAJEAkQCRAJEAbcCRAG7gdgBu4HYAbuB2AG7gdgBu4HYAbuB2AG7gdgBu4HYAbuB2AG7gdgBu4HYAbuB2AG7gdgBu4HYAbuB2AG7gdgBu4HYAbuBu4G7gdgBu4G4gbiBu4HYAbuB2AG7gdgBu4HYAbuB2AG7gdgBu4HYAboBu4G7gdgBvoG+gb6BvQG+gquCq4KrgcABwYKrgquBxgHQgcYB0IHDAcSBxgHQgcYBxgHQgceByQHSAdOB0gHTgdIB04HSAdOByoHMAc2B0gHTgdIB04HPAdIB04HSAdOB0gHTgdIB04HSAdOB0gHTgdIB04HSAdOB0gHTgdIB04HSAdOB0gHTgdIB04HSAdOB0gHTgdIB0IHSAdOB1QIjAiMB2AHYAdgB2AHWgdgB2AHfggsB34HZgdsB3IHfgd4B34ILAd+B34HfggsB4QHkAeKB4oHigeQB4oHigeQB4oHkAeKB5AHigeQB4oHigeQB4oHkAeKB5AHigeQB4oHkAeEB4oHkAeEB5AHwAhuB4oHkAeWB5wHnAe6B6IHuge6B6gHrge6B7QHugfkB9gH5AfYB8AH5AfYB8YHzAfSB+QH2AfkB9gH5AfeB+QH5AfwB+oH8Af2B/wIAggICAIIAggCCAgILAgyCCwIMggsCCwIMggOCBQIGggsCDIILAgyCCwILAggCCYILAgyCDgIPgg4CD4IOAg4CD4IOAg4CD4IOAg+CDgIPgg4CD4IOAg+CDgIPgg4CD4IOAg+CDgIPgg4CDgIPgg4CD4IOAg+CDgIPgg4CD4IOAg+CDgIPgg4CD4IOAg+CDgIPgg4CD4IOAg4CD4IOAg+CDgIOAg4CD4IOAg+CDgIPghECEQIVghcCFYIXAhWCFwISghQCFYIXAhWCFYIXAhWCFYIXAhiCGgIbgquCIwKrgiMCq4IjAquCIwKrgiMCHQIegquCIwIgAiGCq4IjAquCIwKrgiMCq4IsAi2CLAItgiwCLYIkgiYCJ4IpAiqCLAItgiwCLAItgi8CMII2gjgCNoI4AjICNoI4AjaCNoI4AjOCNoI4AjaCOAI2gjUCNoI2gjaCNoI4AjaCOAI2gjaCOAI2gjaCNoI2gjaCNoI4AjaCOAI2gjgCNoI4AjgCNoI2gjgCNoI4AjaCOAI2gjgCOYI7AjsCOwI+AjyCPgI8gj4CPII+AjyCPgI+Aj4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Az0DQQNKA2UDTANRA1QDVgNYA2UDZwNvA3EDfwOHA6EDiQONA5ADkgOUA6EDpAOnA8oDrQOwA7MDtQO3A7kDuwO9A78DwQPDA8YDyAPPA9ED0wPVA9cD2QPbA90D3wPhA+MD5QPnA/cD/QP/BAEEAwQFBAcECgQqBD8EQQRFBEcESQRMBFwEXgRjBGYEaARrBG0EcQRzBHUEdwR5BHsEngSgBKIEpwStBLEEwwTRBNME1gTZBNwE3gTlBOcE6gTsBO4E8ATyBPQE9gT4BPoE/AUCBQgFCgUMBQ8FGQUbBR0FHwUjBSoFLgUwBTIFNAU2BTgFOwU+BUAFQwVFBUcFSQVMBU4BcQFzAXUBdwF5AXsBfQF/AYEBgwGFAYcBiQGLAY0BjwGTAZUBmQGcAZ4BoQGjAaUBqAGqAawBsAGyAbkBuwG9Ab8BywHNAc8B0QHUAdYB2AHaAdwB3gHhAeUB6AHsAfEB8wH1AfcB+QH7Af8CBgIIAgoCDAIOAh0CHwImAioCLAIwAjMCOAI6Aj4CRAJGAk8CUQJTAlUCVwJaAlwCXgJhAmMCZQJnAmkCawJtAm8CcQJzAnUCfgKBAoMChQKHAooCjAKOApUClwKcAp4CowKuArsCxwLLAs0CzwLRAtMC1QLcAt8C5wLpAusC7QLvAvIC9AL4AvwDAQMEAwgDCgMRAxQDFgMYAxoDHQMfAyEDIwMlAygDLQMyAzUDOAM9A0EDRANKA0wDUQNUA1YDWANlA2cDbwNxA3UDdwN/A4cDiQONA5ADkgOUA5gDoQOkA6cDrQOwA7MDtQO3A7kDuwO9A78DwQPDA8YDyAPKA80DzwPRA9MD1QPXA9kD2wPdA98D4QPjA+UD5wPqA/cD/QP/BAEEAwQFBAcECgQOBBAEHAQqBC0ELwQxBDQENgQ4BDoEPQQ/BEEERQRHBEkETARYBFwEXgRjBGYEaARrBG0EcQRzBHUEdwR5BHsEgQSMBJ4EoASiBKcEqgStBLEEswTABMMExwTRBNME1gTZBNwE3gTlBOcE6gTsBO4E8ATyBPQE9gT4BPoE/AUCBQgFCgUMBQ8FGQUbBR0FHwUjBSoFLgUwBTIFNAU2BTgFOwU+BUAFQwVFBUcFSQVMBU4FUAABAgkABQAGAAgACQAKAAsADAANAA4ADwAQABEAEgATABQAFQAWABcAGgAdAB4AHwAhACIAIwAkACcAKAAvADAAMQAyADMANAA1ADkAOwA9AEAAQgBFAEcASABJAEoASwBNAE4ATwBRAFIAUwBUAFUAVgBXAFgAWQBaAFsAXABdAF4AXwBgAGUAZgBrAG4AcQByAHMAdAB1AHYAeQB7AHwAfQCAAIMAhwCLAI0AjgCPAJAAkgCTAJQAlQCWAJcAmwCdAJ4AoQCkAKkAqgCrAK4AsACxALIAtQC2ALgAuQC8AL4AvwDAAMEAwwDEAMUAyADJAMsAzQDPANAA0wDUANUA1gDXANgA2QDaANsA3QDeAN8A4QDiAOMA5ADlAOYA5wDoAOkA6gDrAOwA7wDyAPMA9AD1APYA9wD4AP0A/wEAAQEBAgEDAQUBBwEIAQsBDAENAQ8BEAESARMBFAEVARYBFwEaARwBHQEgASMBJQEmASgBKgEsAS4BMAExATcBOAE6ATsBPAE9AT4BPwFAAUEBQgFDAUQBRgFHAUgBSgFPAVABUQFSAVUBVwFaAVsBXAFdAV4BXwFgAWIBYwFlAWYBZwFoAWoBawFwAXIBdAF2AXgBegF8AX4BgAGCAYQBhgGIAYoBjAGOAZIBlAGYAZsBnQGgAaIBpAGnAakBqwGvAbEBuAG6AbwBvgHKAcwBzgHQAdMB1QHXAdkB2wHdAeAB5AHnAesB7wHyAfQB9gH4AfoB/gIFAgcCCQILAg0CGwIeAiUCKQIrAi8CMgI3AjkCPQJDAkUCTgJQAlICVAJWAlkCWwJdAmACYgJkAmYCaAJqAmwCbgJwAnICdwJ9AoACggKEAoYCiQKLAo0ClAKWApsCnQKiArACvQLGAsoCzALOAtAC0gLUAtsC3gLmAugC6gLsAu4C8QLzAvcC+wMAAwMDBwMJAxADEwMVAxcDGQMcAx4DIAMiAyQDJwMsAzEDNAM3AzwDQANDA0kDSwNQA1MDVQNXA2QDZgNuA3ADdAN2A34DhgOIA4wDjwORA5MDmgOgA6MDpgOsA68DsgO0A7YDuAO6A7wDvgPAA8IDxQPHA8kDzAPOA9AD0gPUA9YD2APaA9wD3gPgA+ID5APmA+wD9gP8A/4EAAQCBAQEBgQJBA0EDwQbBCkELAQuBDAEMwQ1BDcEOQQ8BD4EQAREBEYESARLBFcEWwRdBGIEZQRnBGoEbARwBHIEdAR2BHgEegSDBI4EnQSfBKEEpgSpBKwEsAS1BL8EwgTJBNAE0gTVBNgE2wTdBOQE5gTpBOsE7QTvBPEE8wT1BPcE+QT7BQEFBwUJBQsFDgUYBRoFHAUeBSIFKQUtBS8FMQUzBTUFNwU6BT0FPwVCBUQFRgVIBUsFTQVSAAMAAAABAAgAAQDsABgAQgB+ADYAPABCAEgAUABaAGQAbgB0AH4AhACOAJYAoACmAKwAtgDAAMYAzADWAOAAAgEUBG8AAgEgBKQAAgFvA/oAAwIXAhgCGQAEAnUCdwJ7AnwABAKuArACtQK2AAQCuwK9AsECwgACAw0DGwAEA5gDmgOeA58AAgOrA/sABAPqA+wD8gP0AAMEFQQWBBcABAQZBBoEGwQdAAIEGwQcAAIEbwR0AAQEgQSDBIgEiQAEBIwEjgSSBJMAAgLEBJUAAgSkBKYABASzBLUEugS8AAQExwTJBM0EzgAFBVAFUgVWBVcFWAABABgABADMAREBHgFuAhYCdAKtAroDDAOXA6oD6QQUBBgEGgRuBIAEiwSUBKMEsgTGBU8ABgAAAAQADgAgAIgAmgADAAAAAQAmAAEAUgABAAAAAwADAAAAAQAUAAIAHABAAAEAAAAEAAEAAgMMAzQAAQAQAdMB3wH+AgQCNwJBAkUDAwNsA3QDzARWBJsEvgTBBRIAAQASAY4B1QHgAe0B7wIFAhoCHgIpAjkCQwLeAwADBwN2BFcEvwURAAMAAQGeAAEBngAAAAEAAAADAAMAAQASAAEBjAAAAAEAAAAEAAIABgAEABsAAAAdAJgAGACaAN8AlADhARoA2gEcASgBFAEqAW0BIQABAAAAAQAIAAIASAAhAY8B1AHWAdgB2gHcAd4B4QHxAf8CBgIIAgoCDAIOAh0CHwIqAjgCOgJEAkYC3wMBAwQDCAMeAzoDdQN3A80EWATAAAEAIQGOAdMB1QHXAdkB2wHdAeAB7wH+AgUCBwIJAgsCDQIbAh4CKQI3AjkCQwJFAt4DAAMDAwcDDAM0A3QDdgPMBFcEvwAGAAAAAgAKABwAAwAAAAEAsgABACQAAQAAAAYAAwABABIAAQCgAAAAAQAAAAcAAQAfAY8B1AHWAdgB2gHcAd4B4QHxAf8CBgIIAgoCDAIOAh0CHwIqAjgCOgJEAkYC3wMBAwQDCAN1A3cDzQRYBMAAAQAAAAEACAACAEQAHwGPAdQB1gHYAdoB3AHeAeEB8QH/AgYCCAIKAgwCDgIdAh8CKgI4AjoCRAJGAt8DAQMEAwgDdQN3A80EWATAAAEAHwGOAdMB1QHXAdkB2wHdAeAB7wH+AgUCBwIJAgsCDQIbAh4CKQI3AjkCQwJFAt4DAAMDAwcDdAN2A8wEVwS/AAQAAAABAAgAAQAyAAMADAAWACAAAQAEAZAAAgN2AAEABALgAAIDdgACAAYADAN4AAIBjgN5AAIC3gABAAMBjgLeA3YAAgAAAAEACAABAAoAAgASABgAAQACAy8DMwACAwwEmwACAwwEvgAEAAAAAQAIAAEAlgAEAA4AMABSAHQABAAKABAAFgAcAdcAAgGOAdkAAgLeAdsAAgMAAd0AAgS/AAQACgAQABYAHAHYAAIBjwHaAAIC3wHcAAIDAQHeAAIEwAAEAAoAEAAWABwCBwACAY4CCQACAt4CCwACAwACDQACBL8ABAAKABAAFgAcAggAAgGPAgoAAgLfAgwAAgMBAg4AAgTAAAEABAHVAdYCBQIGAAEAAAABAAgAAQAGAA8AAQABAwwAAQAAAAEACAACAA4ABAEUASAEdASmAAEABAERAR4EbgSjAAQAAAABAAgAAQAeAAIACgAUAAEABACKAAIAnQABAAQDDwACAzQAAQACAIkDDgAGAAAAAQAIAAEASgABAAgAAgAGABYAAQNJAAEAAQNJAAEAAAAPAAEAqQABAAEAqQABAAAAEAABAAAAAQAIAAEAFAACAAEAAAABAAgAAQAGAAMAAQABBBgAAQAAAAEACAACAsAADAIZAnwCtgLCA58D9AQXBIkEkwS8BM4FWAABAAAAAQAIAAEABv4wAAEAAQSUAAEAAAABAAgAAQI6AAMABgAAAAIACgAiAAMAAQASAAEAUAAAAAEAAAAVAAEAAQLEAAMAAQASAAEAOAAAAAEAAAAWAAEACgJ1Aq4CuwOYA+oEgQSMBLMExwVQAAEAAAABAAgAAQAG//4AAQAKAncCsAK9A5oD7ASDBI4EtQTJBVIABgAAAAIACgAkAAMAAQG4AAEAEgAAAAEAAAAYAAEAAgAEAW4AAwABAZ4AAQASAAAAAQAAABgAAQACAMwDqgABAAAAAQAIAAIADgAEA/oD+wP6A/sAAQAEAAQAzAFuA6oABAAAAAEACAABABQAAQAIAAEABAOpAAMDqgQUAAEAAQC+AAEAAAABAAgAAgBqADIBjwG5Ab8BywHNAc8B0QHUAdYB2AHaAdwB3gHhAeUB8QH/AgYCCAIKAgwCDgIdAh8CKgI4AjoCRAJGAocCigLfAucC6QLrAu0DAQMEAwgDCgN1A3cDzQQOBBAEGQQbBFgElQTAAAEAMgGOAbgBvgHKAcwBzgHQAdMB1QHXAdkB2wHdAeAB5AHvAf4CBQIHAgkCCwINAhsCHgIpAjcCOQJDAkUChgKJAt4C5gLoAuoC7AMAAwMDBwMJA3QDdgPMBA0EDwQYBBoEVwSUBL8ABAAIAAEACAABADYAAQAIAAUADAAUABwAIgAoAqUAAwKiAwwCpgADAqIDSQKkAAICogKpAAIDDAK3AAIDSQABAAECogABAAAAAQAIAAIAGgAKAnsCtQLBA54D8gSIBJIEugTNBVcAAQAKAnQCrQK6A5cD6QSABIsEsgTGBU8AAQAAAAEACAACACwADAIYAncCsAK9A5oD7AQWBIMEjgS1BMkFUgABAAAAAQAIAAEABgABAAEADAIWAnQCrQK6A5cD6QQUBIAEiwSyBMYFTwABAAAAAQAIAAIB7gD0AW8BnAGeAXEBcwF1AXcBeQF7AX0BfwGBAYMBhQGHAYkBiwGTAZUBmQGhAaMBpQGoAawBsAGyAbsBvQHoAewB8wH1AfcB+QH7AiYCTwIsAjACMwI+Ak8CUQJTAlUCVwJaAlwCXgJhAmMCZQJnAmkCawJtAm8CcQJzAn4CgQKDAoUCjAKOApUClwKjAscCywLNAs8C0QLTAtUC3ALvAvIC9AL4AvwDDQMRAxQDFgMYAxoDHQMhAyMDJQMoAy0DMgM1AzgDPQNBA0oDZQNMA1EDVANWA1gDZQNnA28DcQN/A4cDoQOJA40DkAOSA5QDoQOkA6cDqwPKA60DsAOzA7UDtwO5A7sDvQO/A8EDwwPGA8gDzwPRA9MD1QPXA9kD2wPdA98D4QPjA+UD5wP3A/0D/wQBBAMEBQQHBAoEKgQ/BEEERQRHBEkETARcBF4EYwRmBGgEawRtBG8EcQRzBHUEdwR5BHsEngSgBKIEpASnBK0EsQTDBNEE0wTWBNkE3ATeBOUE5wTqBOwE7gTwBPIE9AT2BPgE+gT8BQIFCAUKBQwFDwUZBRsFHQUfBSMFKgUuBTAFMgU0BTYFOAU7BT4FQAVDBUUFRwVJBUwFTgGNAaoCnAKeBB0EHAQtBC8EMQQ0BDYEOAQ6BD0AAQD0AAQABQAGAAgACQAKAAsADAANAA4ADwAQABEAEgATABQAFQAWABcAGgAdAB4AHwAhACIAIwAkACcAKAAvADAAMQAyADMANAA1ADkAOwA9AEAAQgBFAEcASABJAEoASwBNAE4ATwBRAFIAUwBUAFUAVgBXAFgAWQBaAFsAXABdAF4AXwBgAGUAZgBrAG4AcQByAHMAdAB1AHYAeQB7AHwAfQCAAIMAhwCLAI0AjgCPAJAAkgCTAJQAlQCWAJcAmwCdAJ4AoQCkAKkAqgCrAK4AsACxALIAtQC2ALgAuQC8AL4AvwDAAMEAwwDEAMUAyADJAMsAzADNAM8A0ADTANQA1QDWANcA2ADZANoA2wDdAN4A3wDhAOIA4wDkAOUA5gDnAOgA6QDqAOsA7ADvAPIA8wD0APUA9gD3APgA/QD/AQABAQECAQMBBQEHAQgBCwEMAQ0BDwEQAREBEgETARQBFQEWARcBGgEcAR0BHgEgASMBJQEmASgBKgEsAS4BMAExATcBOAE6ATsBPAE9AT4BPwFAAUEBQgFDAUQBRgFHAUgBSgFPAVABUQFSAVUBVwFaAVsBXAFdAV4BXwFgAWIBYwFlAWYBZwFoAWoBawGMAakCmwKdBBgEGwQsBC4EMAQzBDUENwQ5BDwAAQAAAAEACAACAe4A9AFvAXEBcwF1AXcBeQF7AX0BfwGBAYMBhQGHAYkBiwGNAZMBlQGZAZwBngGhAaMBpQGoAaoBrAGwAbIBuwG9AegB7AHzAfUB9wH5AfsCJgIsAjACMwI+Ak8CUQJTAlUCVwJaAlwCXgJhAmMCZQJnAmkCawJtAm8CcQJzAn4CgQKDAoUCjAKOApUClwKcAp4CowLHAssCzQLPAtEC0wLVAtwC7wLyAvQC+AL8Aw0DEQMUAxYDGAMaAx0DHwMhAyMDJQMoAy0DMgM1AzgDPQNBA0QDSgNMA1EDVANWA1gDZQNnA28DcQN/A4cDiQONA5ADkgOUA6EDpAOnA6sDrQOwA7MDtQO3A7kDuwO9A78DwQPDA8YDyAPKA88D0QPTA9UD1wPZA9sD3QPfA+ED4wPlA+cD9wP9A/8EAQQDBAUEBwQKBB0EHAQqBC0ELwQxBDQENgQ4BDoEPQQ/BEEERQRHBEkETARcBF4EYwRmBGgEawRtBG8EcQRzBHUEdwR5BHsEngSgBKIEpASnBKoErQSxBMME0QTTBNYE2QTcBN4E5QTnBOoE7ATuBPAE8gT0BPYE+AT6BPwFAgUIBQoFDAUPBRkFGwUdBR8FIwUqBS4FMAUyBTQFNgU4BTsFPgVABUMFRQVHBUkFTAVOAAEA9AFuAXABcgF0AXYBeAF6AXwBfgGAAYIBhAGGAYgBigGMAZIBlAGYAZsBnQGgAaIBpAGnAakBqwGvAbEBugG8AecB6wHyAfQB9gH4AfoCJQIrAi8CMgI9Ak4CUAJSAlQCVgJZAlsCXQJgAmICZAJmAmgCagJsAm4CcAJyAn0CgAKCAoQCiwKNApQClgKbAp0CogLGAsoCzALOAtAC0gLUAtsC7gLxAvMC9wL7AwwDEAMTAxUDFwMZAxwDHgMgAyIDJAMnAywDMQM0AzcDPANAA0MDSQNLA1ADUwNVA1cDZANmA24DcAN+A4YDiAOMA48DkQOTA6ADowOmA6oDrAOvA7IDtAO2A7gDugO8A74DwAPCA8UDxwPJA84D0APSA9QD1gPYA9oD3APeA+AD4gPkA+YD9gP8A/4EAAQCBAQEBgQJBBgEGgQpBCwELgQwBDMENQQ3BDkEPAQ+BEAERARGBEgESwRbBF0EYgRlBGcEagRsBG4EcARyBHQEdgR4BHoEnQSfBKEEowSmBKkErASwBMIE0ATSBNUE2ATbBN0E5ATmBOkE6wTtBO8E8QTzBPUE9wT5BPsFAQUHBQkFCwUOBRgFGgUcBR4FIgUpBS0FLwUxBTMFNQU3BToFPQU/BUIFRAVGBUgFSwVNAAQACAABAAgAAQA+AAQADgAYACoANAABAAQBGwACAu4AAgAGAAwB6QACAu4B6gACBJ0AAQAEAqcAAgM0AAEABARkAAIEnQABAAQBGgHnAqIEYgABAAAAAQAIAAEABgAHAAEAAQVPAAAAAAABAAAAAA==', 'ArchivoBlack-Regular.ttf': 'AAEAAAASAQAABAAgRFNJRwAAAAEAAWNkAAAACEdERUYMLwwzAAFVcAAAAI5HUE9T9cbxvAABVgAAAAkSR1NVQqgqqSoAAV8UAAAETk9TLzJ3mYm1AAABqAAAAGBjbWFwyMKXPQAACJgAAAbiY3Z0IDLSAdYAAB2QAAAAgGZwZ209HI58AAAPfAAADW1nYXNwAAAAEAABVWgAAAAIZ2x5ZqGL54wAACFoAAEkTmhlYWQJStjJAAABLAAAADZoaGVhCTEGpAAAAWQAAAAkaG10eCb/Pt0AAAIIAAAGjmxvY2FCGfiSAAAeEAAAA1ZtYXhwAw4OPwAAAYgAAAAgbmFtZV+zwRYAAUW4AAAGAHBvc3QWe79rAAFLuAAACa1wcmVwz5RlaQAAHOwAAACjAAEAAAABAYlo0d5lXw889QAHA+gAAAAAzsROdwAAAADVq0Uz/xj+9QaoA70AAAAHAAIAAAAAAAAAAQAAA27/LgAABrr/GP8eBqgAAQAAAAAAAAAAAAAAAAAAAZ0AAQAAAaoAYQAHADIAAwACACoAPACLAAAAoQ1tAAMAAQADAowBkAAFAAACigJYAAAASwKKAlgAAAFeADIBPAAAAgsKAwICAgILBAAAAAcAAAAAAAAAAAAAAABVS1dOAEAAAPsCA27/LgAABAsBOCAAAJMAAAAAAhACsAAAACAAAwLuAAAAAAAAAU0AAAFNAAADCgAKAwoACgMKAAoDCgAKAwoACgMKAAoDCgAKAwoACgMKAAoDCgAKAwoACgPo//ED6P/xAwoASgMKAC0DCgAtAwoALQMKAC0DCgAtAwoALQMKAEoDCgABAwoASgMKAAEC0gBKAtIASgLSAEoC0gBKAtIASgLSAEoC0gBKAtIASgLSAEoC0gBKApsASgNBAC0DQQAtA0EALQNBAC0DQQAtA0EASgNBAAEDQQBKAYUAVAQEAFQBhQBUAYUACgGF//gBhQAJAYUAVAGFAAQBhQAlAYUAVAGF/+UCmwAXApsAFwNBAEoDQQBKApsASgKbAEoCmwBKApsASgKbAEoCmwAAA7AAPANBAEoDQQBKA0EASgNBAEoDLgBKA0EASgNBAC0DQQAtA0EALQNBAC0DQQAtA0EALQNBAC0DQQAtA0EALQNBAC0DQQAtA+gAIwLSAEoC0gBKA0EALQMKAEoDCgBKAwoASgMKAEoC0gArAtIAKwLSACsC0gArAtIAKwLSACsC0gAXAtIAFwLSABcC0gAXAtIAFwNBAEoDQQBKA0EASgNBAEoDQQBKA0EASgNBAEoDQQBKA0EASgNBAEoDQQBKAwoAEQPoAAUD6AAFA+gABQPoAAUD6AAFAwoABAMKAAcDCgAHAwoABwMKAAcDCgAHAtIAGALSABgC0gAYAtIAGAKbAB4CmwAeApsAHgKbAB4CmwAeApsAHgKbAB4CmwAeApsAHgKbAB4CmwAeA+gAHgPoAB4CmwA9ApsAJAKbACQCmwAkApsAJAKbACQCmwAkApsAJAKbACQDTAAkApsAJAKbACQCmwAkApsAJAKbACQCmwAkApsAJAKbACQCmwAkApsAJAKbACQBhQAIApsABQKbAAUCmwAFApsABQKbAAUCmwA8Apv//gKb/9UBTQBDAU0AQwFNAEMBTf/uAU3/2wFN/+wBTf/oApwAQwFNAAgBTQBDAU3/yAFN/9cBTf/XApsAPAKbADwCmwA8AU0AQwFNAEMB9ABDAU0AQwIWAEMBTf/xA+gAPAKbADwCmwA8A1oAUQKbADwCmwA8AqkAQwKbADwCmwAkApsAJAKbACQCmwAkApsAJAKbACQCmwAkApsAJAKbACQCmwAkApsAJAPoAB0CmwA9ApsAPQKbACQBvAA8AbwANQG8ABMBvAA8AmMAIAJjACACYwAgAmMAIAJjACACYwAgApsAQwGGAAgBvAAbAbwAGwJxABsBvAAbAbwAGwKbADoCmwA6ApsAOgKbADoCmwA6ApsAOgKbADoCmwA6ApsAOgKbADoCmwA6AmMAAAOwAAADsAAAA7AAAAOwAAADsAAAApsABAJjAAACYwAAAmMAAAJjAAACYwAAAiwAFAIsABQCLAAUAiwAFAKbAAgCmwAIAZAADAGQAAwBtAArAwoAGgNWAB8CmwA6AsMAFgKbACkCmwBpApsAMQKbACoCmwAXApsAJwKbACkCmwAtApsAKQKbACQBkAAeAZAAEAGQAA8Ap/9OA+gAJgPoACYD6AAcA+gAJgPoACAD6AAmA+gAOQIsAF8BFv/+AU0ARwH0AFgBTQA9AU0APAPoAD0BTQAvAlwALwFNAC8ClAAUAU0APQJjACUCYwAuAfQAOwEWADkBTQA8ARb//gH0AAAB9AAAAfQAAQGFAB4BhQAoAYUAQgGFAEIBhQA3AYUAIgLuAAAD6AAAAfQAAAFNACcBTQAnApsAPAKbAD0BTQALAU0ADAH0ACwB9AApAfQALAEWACwBFgAsARYAMAEWACwBTQAAApsAJAKUAEUCmwBFApsAFwKbACQDQQBKApsAHwa6ADwCmwAfApsAAgFNAEcAbv9WAlgAPgJYAKUCWADZApQAQgKUAEIClABEApQAQgKUAEIClABCApQARAKUAEMClABCApQAQgKUAEIClAAnApQAJwKUADICRwAJAs8ARQEP//8DVgAfAwoAGgM3ABUCyQAdAiX/3wKbADoB9AAJA9MAsQPoAC4D6AAAApQAOAH0AC4D6AAqAfQALgPoACoD6AAqAfQALgH0AC4DCgCCAuQAFAN5AEsDUgBtApsANgMgACwDIAAsA7YAEgPoAC4BkAAyARYATQEWAE4CSgA1ApsARQKbAEUCWAAsBUEASgKUADcCWABLATAAOwIMADsDeQBDAAD/GAH0AAABTQAe/+7/3QAv/93/7ABbABf/8wAJAEgAOv/IAAAAAAAAAAMAAAADAAAAHAABAAAAAATqAAMAAQAAABwABATOAAAAeABAAAUAOAAAAA0ALwA5AH4BfwGSAf8CGwLHAskC3QMmA5QDqQO8A8AehR7zIBUgHiAiICYgMCAzIDogPCA+IEQgfyCkIKcgrCEFIRMhFiEiISYhLiFeIZUhqCICIgYiDyISIhUiGiIfIikiKyJIImEiZSMCIxAjISXK+wL//wAAAAAADQAgADAAOgCgAZIB+gIYAsYCyQLYAyYDlAOpA7wDwB6AHvIgEyAXICAgJiAwIDIgOSA8ID4gRCB/IKMgpyCsIQUhEyEWISIhJiEuIVshkCGoIgIiBiIPIhEiFSIZIh4iKSIrIkgiYCJkIwIjECMgJcr7Af//AAH/9QAAAOEAAAAA/8QAAAAAAAD+0gAA/nT9ef1l/VP9UAAAAAAAAAAAAADhBuFL4WXhD+Dy4Pzg2uCN4LTgsuCp4IfgfeB+4GngTOBl38cAAN/b33bfbd9lAADfSAAAAADfR99G3yQAAAAA3pTebAAA27oGBwABAAAAAAB0AAAAkAEYAAAC1ALeAuQAAALkAAAAAAAAAAAAAALkAu4C8AL0AwIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAC4gAAAAAAAAAAAuQAAALkAuYAAAAAAAAC4gLkAAAAAALiAAAAAAAAAAMBLQE0ATABVAF6AYYBNQE/AUABJgFhASsBRAExATcBKgE2AWgBZQFnATIBhQAEABEAEgAYABwAJgAnACwALwA6ADwAPgBEAEUASwBXAFkAWgBeAGQAaQB0AHUAegB7AIABPQEnAT4BlQE4AaMAhACRAJIAmACcAKYApwCsAK8AugC8AL8AxQDGAM0A2QDbANwA4ADoAO0A+AD5AP4A/wEEATsBjgE8AW0BUQEvAVIBWgFTAVsBjwGIAaEBiQEKAUYBbgFFAYoBpQGNAWsBHAEdAZwBdwGHASgBnwEbAQsBRwEgAR8BIQEzAAkABQAHAA4ACAAMAA8AFQAjAB0AIAAhADYAMQAzADQAGQBKAFAATABOAFUATwFjAFMAbgBqAGwAbQB8AFgA5gCJAIUAhwCOAIgAjACPAJUAowCdAKAAoQC1ALEAswC0AJkAzADSAM4A0ADXANEBZADVAPIA7gDwAPEBAADaAQIACgCKAAYAhgALAIsAEwCTABYAlgAXAJcAFACUABoAmgAbAJsAJACkAB4AngAiAKIAJQClAB8AnwApAKkAKACoACsAqwAqAKoALgCuAC0ArQA5ALkANwC3ADIAsgA4ALgANQCwADAAtgA7ALsAPQC9AL4APwDAAEEAwgBAAMEAQgDDAEMAxABGAMcASADKAEcAyQDIAEkAywBSANQATQDPAFEA0wBWANgAWwDdAF0A3wBcAN4AXwDhAGIA5ABhAOMAYADiAGcA6wBmAOoAZQDpAHMA9wBwAPQAawDvAHIA9gBvAPMAcQD1AHcA+wB9AQEAfgCBAQUAgwEHAIIBBgDnAA0AjQAQAJAAVADWAGMA5QBoAOwBoAGeAZ0BogGnAaYBqAGkAHkA/QB2APoAeAD8AH8BAwFDAUIBQQE5AU0BTwFQAU4BSwFMAUoBkQGSASkBgAF9AX4BfwGBAYIBdQFiAVwBdgFvAXkBZgFeAWoBaQFgAV8ABgH4AAAACQD3AAMAAAAAAAAAAwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADAS0BNAEwAVQBegGGATUBPwFAASYBYQErAUQBMQE3AREBEgETARQBFQEWARcBGAEZARoBKgE2AWgBZQFnATIBhQAEABEAEgAYABwAJgAnACwALwA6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AFMAbwBmAHQAdwBhAHIAZQAgAGkAcwAgAGwAaQBjAGUAbgBzAGUAZAAgAHUAbgBkAGUAcgAgAHQAaABlACAAUwBJAEwAIABPAHAAZQBuACAARgBvAG4AdAAgAEwAaQBjAGUAbgBzAGUALAAgAFYAZQByAHMAaQBvAG4AIAAxAC4AMQAuACAAVABoAGkAcwAgAGwAaQBjAGUAbgBzAGUAIABpAHMAIABhAHYAYQBpAGwAYQBiAGwAZQAgAHcAaQB0AGgAIABhACAARgBBAFEAIABhAHQAOgAgAGgAdAB0AHAAOgAvAC8AcwBjAHIAaQBwAHQAcwAuAHMAaQBsAC4AbwByAGcALwBPAEYATABoAHQAdABwADoALwAvAHMAYwByAGkAcAB0AHMALgBzAGkAbAAuAG8AcgBnAC8ATwBGAEwAAgAAAAAAAP+1ADIAAAAAAAAAAAAAAAAAAAAAAAAAAAGqAAABAgACAAMAJADJAQMAxwBiAK0BBAEFAGMBBgCuAJABBwAlACYA/QD/AGQBCAEJACcA6QEKAQsAKABlAQwBDQDIAMoBDgDLAQ8BEAApACoA+AERARIBEwArARQBFQAsARYAzAEXAM0AzgD6AM8BGAEZARoALQEbAC4BHAAvAR0BHgEfASAA4gAwADEBIQEiASMBJABmADIA0AElANEAZwDTASYBJwCRASgArwCwADMA7QA0ADUBKQEqASsANgEsAOQA+wEtAS4ANwEvATABMQEyADgA1AEzANUAaADWATQBNQE2ATcBOAA5ADoBOQE6ATsBPAA7ADwA6wE9ALsBPgA9AT8A5gFAAEQAaQFBAGsAbABqAUIBQwBuAUQAbQCgAUUARQBGAP4BAABvAUYBRwBHAOoBSAEBAEgAcAFJAUoAcgBzAUsAcQFMAU0ASQBKAPkBTgFPAVAASwFRAVIATADXAHQBUwB2AHcAdQFUAVUBVgFXAE0BWABOAVkBWgBPAVsBXAFdAV4A4wBQAFEBXwFgAWEBYgFjAHgAUgB5AWQAewB8AHoBZQFmAKEBZwB9ALEAUwDuAFQAVQFoAWkBagBWAWsA5QD8AWwBbQCJAW4AVwFvAXABcQFyAFgAfgFzAIAAgQB/AXQBdQF2AXcBeABZAFoBeQF6AXsBfABbAFwA7AF9ALoBfgBdAX8A5wGAAMAAwQCdAJ4BgQGCAYMBhACbABMAFAAVABYAFwAYABkAGgAbABwBhQGGAYcAvAD0APUA9gGIAYkBigGLAA0APwDDAIcAHQAPAKsABAGMAKMABgARACIAogAFAAoAHgASAEIBjQGOAF4AYAA+AEAACwAMAY8AswCyABABkACpAKoAvgC/AMUAtAC1ALYBkQC3AMQBkgCEAL0ABwGTAKYA9wGUAZUAhQCWAZYBlwGYAZkBmgAOAO8A8AC4ACAAjwAhAB8AlQCUAJMApwBhAKQAkgGbAJwBnAGdAJoAmQClAZ4AmAGfAAgAxgGgAaEBogGjAaQBpQGmAacAuQAjAAkAiACGAIsAigCMAagAgwBfAOgBqQCCAMIBqgGrAEEBrAGtAa4BrwGwAbEAjQDbAOEA3gDYAI4A3ABDAN8A2gDgAN0A2QGyBE5VTEwGQWJyZXZlB0FtYWNyb24HQW9nb25lawpBcmluZ2FjdXRlB0FFYWN1dGULQ2NpcmN1bWZsZXgKQ2RvdGFjY2VudAZEY2Fyb24GRGNyb2F0BkVicmV2ZQZFY2Fyb24KRWRvdGFjY2VudAdFbWFjcm9uB0VvZ29uZWsLR2NpcmN1bWZsZXgMR2NvbW1hYWNjZW50Ckdkb3RhY2NlbnQESGJhcgtIY2lyY3VtZmxleAJJSgZJYnJldmUHSW1hY3JvbgdJb2dvbmVrBkl0aWxkZQtKY2lyY3VtZmxleAxLY29tbWFhY2NlbnQGTGFjdXRlBkxjYXJvbgxMY29tbWFhY2NlbnQETGRvdAZOYWN1dGUGTmNhcm9uDE5jb21tYWFjY2VudANFbmcGT2JyZXZlDU9odW5nYXJ1bWxhdXQHT21hY3JvbgtPc2xhc2hhY3V0ZQZSYWN1dGUGUmNhcm9uDFJjb21tYWFjY2VudAZTYWN1dGULU2NpcmN1bWZsZXgMU2NvbW1hYWNjZW50BFRiYXIGVGNhcm9uB3VuaTAxNjIHdW5pMDIxQQZVYnJldmUNVWh1bmdhcnVtbGF1dAdVbWFjcm9uB1VvZ29uZWsFVXJpbmcGVXRpbGRlBldhY3V0ZQtXY2lyY3VtZmxleAlXZGllcmVzaXMGV2dyYXZlC1ljaXJjdW1mbGV4BllncmF2ZQZaYWN1dGUKWmRvdGFjY2VudAZhYnJldmUHYW1hY3Jvbgdhb2dvbmVrCmFyaW5nYWN1dGUHYWVhY3V0ZQtjY2lyY3VtZmxleApjZG90YWNjZW50BmRjYXJvbgZlYnJldmUGZWNhcm9uCmVkb3RhY2NlbnQHZW1hY3Jvbgdlb2dvbmVrC2djaXJjdW1mbGV4DGdjb21tYWFjY2VudApnZG90YWNjZW50BGhiYXILaGNpcmN1bWZsZXgGaWJyZXZlAmlqB2ltYWNyb24HaW9nb25lawZpdGlsZGULamNpcmN1bWZsZXgMa2NvbW1hYWNjZW50DGtncmVlbmxhbmRpYwZsYWN1dGUGbGNhcm9uDGxjb21tYWFjY2VudARsZG90Bm5hY3V0ZQtuYXBvc3Ryb3BoZQZuY2Fyb24MbmNvbW1hYWNjZW50A2VuZwZvYnJldmUNb2h1bmdhcnVtbGF1dAdvbWFjcm9uC29zbGFzaGFjdXRlBnJhY3V0ZQZyY2Fyb24McmNvbW1hYWNjZW50BnNhY3V0ZQtzY2lyY3VtZmxleAxzY29tbWFhY2NlbnQFbG9uZ3MEdGJhcgZ0Y2Fyb24HdW5pMDE2Mwd1bmkwMjFCBnVicmV2ZQ11aHVuZ2FydW1sYXV0B3VtYWNyb24HdW9nb25lawV1cmluZwZ1dGlsZGUGd2FjdXRlC3djaXJjdW1mbGV4CXdkaWVyZXNpcwZ3Z3JhdmULeWNpcmN1bWZsZXgGeWdyYXZlBnphY3V0ZQp6ZG90YWNjZW50B3VuaTIwN0YHdW5pMDM5NAd1bmkwM0E5B3VuaTAzQkMHdW5pMDBCOQd1bmkwMEIyB3VuaTAwQjMJb25lZWlnaHRoDHRocmVlZWlnaHRocwtmaXZlZWlnaHRocwxzZXZlbmVpZ2h0aHMJZXhjbGFtZGJsDXVuZGVyc2NvcmVkYmwHdW5pMjAzRQd1bmkyMDE1B3VuaTAwQUQNcXVvdGVyZXZlcnNlZAd1bmkwMEEwBEV1cm8EbGlyYQZwZXNldGEHdW5pMjIxOQd1bmkyMjE1C2VxdWl2YWxlbmNlCmludGVncmFsYnQKaW50ZWdyYWx0cAxpbnRlcnNlY3Rpb24HdW5pMjEyNgd1bmkyMjA2B3VuaTAwQjUKb3J0aG9nb25hbA1yZXZsb2dpY2Fsbm90B2Fycm93dXAKYXJyb3dyaWdodAlhcnJvd2Rvd24JYXJyb3dsZWZ0CWFycm93Ym90aAlhcnJvd3VwZG4MYXJyb3d1cGRuYnNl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', 'DejaVuSans-Bold.ttf': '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A1QeA1MUA1JRGQVS+gNRAREFURkDUE8ZBVD6A09OEQVPGQNOEQNNHgNMSxQFTBUDS0oRBUsUA0pJDgVKEQNJDgNI+gNHRhQFRxUDRhQDRfoDREMOBUQPA0MOA0JBJQVC+gNBAREFQSUDQD8PBUD+Az8+DgU/DwM+DgM9PA0FPRYDPA0DO2QDOv4DORQDOP4DNxMDNjUaBTYlAzU0FAU1GgM1wAQ0Cg0FNBQDNIAEMzIMBTMUAzNABDIMAzEwpgUx/gMwAREFMKYDLwwDLhMDLSw6BS36AywVJQUsOgMrZAMqZAMp/gMoFQMnFxEFJx4DJiADJR4DJCMRBUArJB4DIxEDIgANBSL6AyEPAyFABCAUAx8KAx4eAx0cGQUdJQMcDxMFHBkDHLgBAECRBBsNAxoZSwUafQMZAREFGUsDGP4DFxEDFhUlBRb6AxUBEQUVJQMUZAMTEQMS/gMRAREFEf4DEGQDDw4QBQ8TAw/ABA4QAw6ABA0BEQUN+gMMMgMLCg0FCxYDC4AECg0DCkAECf4DCP4DB/4DBgUKBQb+AwUKAwVABAT6AwNkAwIBEQUC/gMBAA0FAREDAA0DAbgBZIWNASsrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysAKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrKysrHQABZgEzAWYAvADpAAABPQCiAPoDHwACAAIAZgFmAAIAAgCsAVQA7AC8AGIBZgGBBIUBVAFmAW0EpAACAWYAfwTNAAAAAgEzAGIAcQAAACUEpAG8ALoA5QBmAYEBjQVIBVoBZgFtAAAAAAACAAIA9gXDAfAFOQI5AFgEbQQ9BLIEgQSyAWYBdQRmBIEAsARmBDkC0QScBHsEzwR7AFgBMwFmAUwBZgFMAAIArACaAUoBIwCaApoBRAEZAUQCzQDBAAABZgE/AZoBOwXLBcsA1QDVAVAArACsAHcCCgHHAfIBLwFYAbIBIwD2APYBHwEvATUCNQHuAecBMwCYANEDWAUKAJoAjwESAJgAvADNAOUA5QDyAHMEAAFmAI8F1QIrBdUAwwDhANcA5QAAAGoBAgAAAB0DLQXVBdUF8ACoAGoA7ADhAQIF1QYUByEEZgL4AOwBgwKmAvgBIwECAQIBEgEfAx8AXgPNBGAExwSJAOwBvAC6AQIDMwMfA0IDMwNcARIBHwXVAZoAmgDhBmYBeQRgBGAEYAR7AAAA7ALDArgCzQC+AN0A1QAAAGoCXAJ7ApoA3QGuAboBEgAAAIUBrgRgB2IEGwCaBpoEWADuAJoCmgDRAs0BmgFQBcsFywCLAIsGMQD2BAYA8ANMAWAEqADBAAAAJQXBAQABIQdKBhIAlgFKB4MAqAAAAzcAewAUAAAAyQEABcEFwQXBBcEBAAEIBh0AlgQnA54A7AECAn0BMwCYANEDWAF5AM0COQNiAJwAnACcAJMBuACTALgAcwAAFAADJgAAAAAAAAApAEwArgE4AbcCoQK5AuYDEQNaA4QDogO5A88D5wQpBFYExwUqBWoFugYUBkoGuAcRBzQHXweEB6UHyAgkCNAJbQnMChcKWwqNCrkLEwtMC3ALqQwGDCIMqAz/DUgNhQ3rDmAO8w8gD1wPsxCMESURiBHREfMSDBIuElASZBKbEyQTcRO6FAcUXBSmFQwVTxV4FbQWFhYzFqIW5RcqF3gXxxgDGK8ZCBlQGc8arxuLHEYcoh0DHRkdex29Hb0d6B5THqAfMB+5H9wgbyCvIUIh0CILIiciPiLmIxYjVSOMI+QkSiR0JMgk9iUNJUkleiXFJgImEiYiJjImkCacJqgmuCbNJuon4yhdKGkodSiBKI0onyiwKMEo1CjuKW8peymHKZMpnym0KdMqDCrKKtYq4iryKw8rIyuRLA8sGywnLDMsRCxQLGYtKy03LUMtTy1bLW0tfy2QLaMtvS5/Losuly6jLrMuxC7VLwkvri+/L8sv3i/vL/swSjBWMHMwoDDoMXsxkjGpMcgx5zIGMhgySzJ+Mq4y0TLtM0szpjPsNF00wzTkNQ81pTXQNgUAAgEfAAAChwXVAAUACQAfQA8DjAaLAI0IBAMHAQIGAAoQ1DzsMjk5MQAv5PzsMAEhEQMhAxEhESEBHwFoM/7+MwFo/pgF1f3D/l4Bov3M/pwAAAIAwwOqA2gF1QADAAcAHkAPBQGOBACNCAAEAgQEBgMIEPz83OwxABD0POwyMAERIxEjESMRA2jty+0F1f3VAiv91QIrAAACAIsAAAYpBb4AGwAfAEtAMRkFAZIcFwcTDwuSHhUJAwCPEQ0fHh0cGxoYFxYTEhEQDw4NDAoJCAUEAwIBABoGFCAQ1MwXOTEALzzkMtQ8POwyMtQ8POwyMjABAyETMwMhFSEDIRUhAyMTIQMjEyE1IRMhNSETASEDIQOPYAEIYd1hARX+tkUBHP6wYN1g/vhg32D+6QFIRv7lAVJgAVD++EYBCAW+/n8Bgf5/1f7u1/6BAX/+gQF/1wES1QGB/ar+7gAAAwCg/tMFBgYUACMAKgAxAHNAPxwKBiUbGBEXFCQLHSsEGAYJLCMCBZYGlSwXlhiVG5MSFCyTAAILKAEdLwAFDgYoJBEJAwEHKxsTAwAvBhcgMhDUxPzUFzz8FzzU/MQREjkREjkxAC/E7NTE/PTsEPXuETkRORESFzkREjkREjkSOTkwASMDJiYnERYWFxEnJiY1NDY3NzMVFhYXFSYmJxEXFhYVFAYHAxEGBhUUFhMRNjY1NCYDG6IBfepvc+t5Ie/J9eMBomTIZWTIZSD+zfT3okdVTvBXV1D+0wEtBS4pAQY7PwQBNwYqtKmzyQnn4wgiG/4qLwX+4QYou7e4xQ4DQgEFBEU1O0P+sf7qAUJCREMABQBC/+MHwwXwAAsAFwAbACcAMwBjQDUbCxoaGRkLGBgbJQCdDC6dIpkonRoGnQyZGBKYHBqcNBkxKxsJAwgVCQkIDzEIHwkrCA8lNBDcxOz07BDu9u4RORESOTEAEOQy9Dzk7BDu9u4Q7jBLU1gHEAXtBxAF7VkiASIGFRQWMzI2NTQmJzIWFRQGIyImNTQ2ASMBMyEyFhUUBiMiJjU0NhciBhUUFjMyNjU0JgYzR05NSEhMTUe61ta6utfX/SXdA6Xe+4261dW6utXVukhOTkhITU4CaHtyc3t7c3J7qNi9vdvbvbzZ/NMGDdm9vdravb3ZqHxyc319c3J8AAACAHv/4wakBfAAJgAwATZAWQwBDQsPCQgKDwgJCCwtLi8EKzAPAQEAKAEpJw8AAQAlMCcIAQQECy0JFAAEHpEdLaEOIZ8dnhqcDpgECScqACQBHQgFBAswJB0UKiQNHRcEAQUJFyoNEQwxEPzsxNTU7BDG7hI5ERI5ORESORI5ETkSOTEAL8bk9ubuEO4Q7hE5ORESOREXOTBLU1gHEA7tERc5BxAO7REXOQcQBe0HBe0RFzlZIrIIJwEAXUCEBgAPAw8ECQkPCg4LCScLMBYAHwMfBBkJHQodCxwwJQAvCi8LJSY/Cj8LQAdLCksLSy9LMFoBWgJVB1oKWgtVKFwuXDBYMl8yZABpAmcHYAdpCmkLZCaAMiwJCwonGQsaJyoLOQs1HDAdMB41H0ACSgtJJ0koVwFXAlwLWydnAmcHbAsVXQFdAQE2NjchBgIHASEnBgYjIAA1NDY3JiY1NDYzMhYXESYmIyIGFRQWAwYGFRQWMzI2NwMfAZk1NwUBNw9vYwEl/lhiaeiC/vn+u4+iKij+01vFa16oUE1VMZdBQqp3Q3QyA9/+Pkaubrb+5Gv+vm1GRAEV25LhajVqOqPEHR3+6jAuOzYiV/7TL3dHc6IpKQABAMMDqgGwBdUAAwAVQAoBjgCNBAAEAgMEEPzsMQAQ9OwwAREjEQGw7QXV/dUCKwABALD+8gMEBhIADQAfQA8ApAejDgcBBAgACxEEEA4Q/PzEMhI5OTEAEPzsMAEhJgI1NBI3IQYCFRQSAwT+15mSk5gBKYCAf/7y9wG929sBwfXt/jvd3f46AAABAKT+8gL4BhIADQAcQA0ApAajDg0HChEGAAMOENTEMuw5OTEAEPzsMBM2EjU0AichFhIVFAIHpICAgIABKZiTkpn+8u4Bxt3dAcXt9f4/29v+Q/cAAAEAKQI5BAYF8AARAEZAKBANCwoJBwQCAQAKDAgDBaURDA6cEggMCgMJBhEDAQMCAA8ECwkNBhIQ1DzEMtw8xDIXORESFzkxABD0xDL0xDIRFzkwAQUFByURIxEFJyUlNwURMxElBAb+tgFKTP6zqv6yTAFO/rJMAU6qAU0Ewa2ujbj+qAFYuI2urY22AVj+qLYAAQDZAAAF2wUEAAsAIkAQAAcDpwkBpgUIBAASAgoGDBDUPMT8PMQxAC/0PPw8xDABESEVIREjESE1IRED0QIK/fbu/fYCCgUE/fTs/fQCDOwCDAAAAQBt/t0COQGDAAUAGUAMA6kAqAYDBAECABMGEPzs1MwxABD87DATIREDIxPRAWj31WQBg/7P/osBdQAAAQBvAbwC4wLfAAMAErcCqwCqBAEABBDUxDEAEPTsMBMhESFvAnT9jALf/t0AAAEA0QAAAjkBgwADABG3AKgCAQIAEwQQ/OwxAC/sMBMhESHRAWj+mAGD/n0AAQAA/0IC7AXVAAMAE7cCAI0EAgABAy/EOTkxABD0zDABMwEjAg7e/fHdBdX5bQAAAgBi/+MFLwXwAAsAFwAjQBMJrA8DrBWcD5gYABYMFwYWEhQYEPzs/OwxABDk9OwQ7jABECYjIgYREBYzMjYBEAAhIAAREAAhIAADrml8fGpqfHtqAYH+wP7a/tn+wAFAAScBJgFAAuwBGOXl/uj+5ejoARj+jf5tAZMBcwF0AZP+bQAAAQDnAAAFBAXVAAoAKEAVA64EAq4FjQcArgkIGAYaAwAYBQELENTE7MT87DEAL+wy9OzU7DATIREFESUhESERIfABVP6jAVsBbgFU++wBCgPFSAEGSPs1/vYAAQCiAAAE3wXwABgAi0ApAB0EBQQXARYYHQUFBCUFGAAOkA8LrBKcBACvAhgVBQAOCBYVARsOAxkQ3EuwDVRYuQAD/8A4WcT81OwROTkROTEAL+wy9OzU7BE5OTBLU1gHEA7tERc5BxAF7VkiAUAmAhcqFioXAwMADhcFGBcXFxgiACIXIhg1ADUXNRhCAEoFRhdGGA9dAF0BIREhEQE2NjU0JiMiBgcRNjYzIAQVFAYHAk4CkfvDAiFJRo11WtZ6gv56AQwBKX7KARv+5QEbAeFCfkRpgE1MAUgrLezTetOxAAEAif/jBO4F8AAoAExAKwAVrBMJlgqxDawGIJYfsRysE7AjnAaYKRYTGRQAEBkWJhAWAx8UHyAJHikQ/OTE/OzU7BI5ERI5OTEAEOT05Pz07BD+9e4Q7jkwARYWFRQEISImJxEWFjMyNjU0JiMjNTMyNjU0JiMiBgcRNjYzIAQVFAYDuped/qz+unPncWzVZ5mjp6OaopGOin5dvl5y4GwBIwEhigMlJ8GV3uclJQEpNjdqY2Zp+FtdVl4qKQEaICC/wIOnAAIAXAAABTMF1QACAA0AQ0AgASENAw0AIQMDDSUAAwsHrgUBA40JAQwKABoGCAQMFA4Q/NQ8xOwyETkxAC/k1DzsMhI5MEtTWAcQBO0HEAXtWSIBASEDIREzESMRIREhEQLy/loBpkABrNXV/pT9agSY/Y8DrvxS/un+8AEQAUoAAQCe/+MFAgXVAB0APUAiBAcdlRqsBxCWEZUUrAeyDQKvAI0NmB4DIgABFxYKHwAQHhDcxPzsxBDuMQAQ5PTsEOb+9e4Q/uQSOTATIREhFTY2MyAAFRQAISImJxEWFjMyNjU0JiMiBgfZA739dixZMAERATD+tf7af/l7etthjKGhjFO8bAXV/uXnDA3+7/Ty/u4xMgEvRkaJdXaIKy0AAAIAf//jBSMF7gALACQAN0AfEwCsFgasHAyWDZUQrCKcHJglDAkaGQMlExoZFx8kJRD87PzkEO7EMQAQ5PT89OwQ7tbuOTABIgYVFBYzMjY1NCYBESYmIyIGBzY2MzIAFRQAISAAERAAITIWAuVlZWVlZmVlAXZfqFCswBBCmlvlARn+xv74/t3+wQF1AUVnwgLhg4ODg4ODg4MCzf7sLSu/vDEx/vTZ8P7fAYkBaQFyAacgAAEAiQAABO4F1QAGAEVAFwUZAgMCBBkDAwIlBa8AjQMFBAMDAQAHENzMFzkxAC/07DBLU1gHEAXtBxAF7VkisgcDAQFdQAsHAxoFJgM1A0YDBV0TIRUBIQEhiQRl/br+iQIn/TEF1dn7BAS6AAMAff/jBRIF8AALACMALwBHQCgYDCesAAasHgCwLawSnB6YMBgVCQwDJBoPKhoVJgkaGycDGg8mISQwEPzk7Pzs9OwQ7hI5ERI5MQAQ5PTs5BDuEO45OTABIgYVFBYzMjY1NCYlJiY1NCQhIAQVFAYHFhYVFAQhICQ1NDYTFBYzMjY1NCYjIgYCyWx0dGxrcnL+fIiKARoBEQEPARqLiJib/tn+3v7d/teb8mNcWmJiWlxjApx2bm51dW5vdX8pqn+9xsW+f6opKr2Q3uPj3pC9AVVZYGBZWV9gAAACAGr/4wUOBe4AGAAkADdAHwcZrAoAlgGVBKwWCh+sEJwWmCUcJQcaExcAIhoNJCUQ/OzE/PzkMQAQ5PTsxBD+9e4Q7jkwNxEWFjMyNjcGBiMiADU0ACEgABEQACEiJgEyNjU0JiMiBhUUFs1cqFKswBFEmlrl/ucBOQEHASQBQP6K/rppwAF/ZWZmZWVmZiEBFCsrv7wyMgEL2vEBIv52/pj+jv5ZHwLug4OChISCg4MAAgDlAAACTgRgAAMABwAcQA4CqACzBKgGBQECBAATCBD8POwyMQAv7PTsMBMhESERIREh5QFp/pcBaf6XBGD+ff6m/n0AAAIAgf7dAk4EYAAFAAkAJUATCKgGA6kAqAazCgMEBwECBgATChD8POwy1MQxABDk/OwQ7jATIREDIxMRIREh5QFp+NVkAWn+lwGD/s/+iwF1BA7+fQAAAQDZAD0F2wTHAAYAH0AQBQQCAQAFA7UGtAcBAgAEBxDUxDI5MQAQ9OwXOTAJAhUBNQEF2/w8A8T6/gUCA83+tP62+gHP7AHPAAACANkBJwXbA9sAAwAHABxADQCnArYGpwQIBQEEAAgQ1DzEMjEAENTs/OwwEyEVIRUhFSHZBQL6/gUC+v4D2+vc7QABANkAPQXbBMcABgAfQBAGBQMCAAUEtQG0BwYCBAAHENQ8xDkxABD07Bc5MBM1ARUBNQHZBQL6/gPFA836/jHs/jH6AUoAAgCNAAAEHwXwAB0AIQBIQCcdGgUCBAYZDwCMHhCRD5UMoRONHosgBgUJARoZAAkCFg8fAAIeASIQ1DzsMtTU7BI5ORESOTkxAC/s9Pz07BDtETk5FzkwASE1NDY3NzY2NTQmIyIGBxE2NjMyBBUUBgcHBgYVBSERIQLF/pdCakA5NWBWUbxmechd9AEATl5ARCr+lwFp/pcB+DFSf2I6NFwuRk9DQgE6KijHv2KbWTk+Sy3B/pwAAAIAh/6cB28FoAALAE0AbEA6DA8DNDBMTTMPGBkJGwO4DzMwCbgZFTC4D7c3JLgVt0OPTjM0TBoGGAwqGgAqEh4pGihJEigqKTQ9ThDUxOzs1OzsEO4Q/jzGEjkROTEAEPTs7NTs7BDE7hDEEO4yERI5ERI5ORE5ERI5MAEUFjMyNjU0JiMiBgEGBiMiJjU0NjMyFhc1MxE2NjU0JicmJCMiBgcGAhUUEhcWBDMyNjcXBgQjIiQnJgI1NBI3NiQzMgQXFhYVEAAhIwM/aVpZamtaWGkBmh6FWazX2KtZhR7RfI46O1/+46Z01FqUpWtlZAEDk378WWt9/tmYuf64gICGiH5+AU+04AFue0tN/rr+1ycCG3uOj3p5jY3+WkdP+cjI+lBHg/1LE8mdZK9JeoQ9O2L+ybWV/vtkYmdeUKJhZ4N9fQFJvbYBSn18iKuhYuV+/vH+1AAAAgAKAAAGJwXVAAcACgD+QEAAHQYFBx0GBgUKHQgKBQYFCR0GBgUCHQQDAR0EAwgdAwQDCh0JCgQEAyUKBACuCASNBgIKCQgHBQQCAQAJBgMLENSyHwMBXcQXOTEALzzk1OwSOTBLU1gHEAjtBxAF7QcF7QcF7QcQBe0HEAjtBxAF7QcF7VkiAUCAGAovClYKZgp/AH8Bfwh/CXQKigqfCr8KvwrPCs8K3woQEggcCR8MJQgqCSAMSQRGBUcISAlYA1kEVgVXBmgDaQRmBWcGYAx0AHsBegR1BXsIdAmJBIYFhgiJCZkElgWVCJoJtgi5CcsAxQHFAssHwgjNCdkA1gHWAtkH1QjaCS9dAF0BIQMhASEBIQEhAwRG/aZf/n0CKQHLAin+ff2oAZnMARD+8AXV+isCJQJSAAADALwAAAWJBdUACAARACAAUEAlEgC5D74GuRqNCbkYBgAHAxIeDA8JGBsEBwMWHgwWFRAHFhkDIRD87DLU7NTsERc5ERI5ERI5OTEAL+z07PTsOTBACQAiECIvIlAiBAFdATI2NTQmIyMREzI2NTQmIyMRARYWFRQEISERISAEFRQGAxJbXl5b1eJ0dXR14gJIfIj+3P7W/YECQgE3ARdmA5NQTk1R/sT9c2JjYWH+eQIZJMKN2NQF1bzPbZkAAQBm/+MFXAXwABkAO0AaDBAJABYDDRAZFq4DEK4JnAOYGhMtDAAGKxoQ/MQy7DEAEOT07BD+xBDFERI5ERI5MLQvG18bAgFdJQYGIyAAERAAITIWFxEmJiMiAhUUEjMyNjcFXGrmff6L/kwBtAF1feZqa9BzzuzsznPQa1I3OAGhAWUBZgGhODf+y0lE/vjo5/74REkAAgC8AAAGOQXVAAgAFwAuQBUAwAmNAcAWCAIWCgAFLRAuABYJAxgQ/Oz87BE5OTk5MQAv7PTsMLJQGQEBXQERMzI2NTQmIwEhIAQXFhIVFAIHBgQhIQI9iuz5+O399QGWAVQBTXdpZmZpeP6w/rD+agSy/HHq397oASNhdGX++Kep/vdldGEAAAEAvAAABOEF1QALADBAFATABr4CwACNCMAKAQUJBwMWAAMMEPzsMtTExDEAL+z07PTsMLYQDVANcA0DAV0TIREhESERIREhESG8BA/9cgJn/ZkCpPvbBdX+3f7q/t3+qv7dAAABALwAAATLBdUACQArQBEEwAa+AsAAjQgFAQcDFgADChD87DLUxDEAL/Ts9OwwthALUAtwCwMBXRMhESERIREhESG8BA/9cgJn/Zn+fwXV/t3+6v7d/YcAAQBm/+MF+gXwAB0AS0AlGRoWDBAJABYDDRAauRwWrgMQrgmcA5gcHhsZMQwzAC8TLQYrHhD87PTk/MQxABDE5PTsEO4Q7hDFERI5ERI5ERI5MLJfHwEBXSUGBCMgABEQACEyBBcRJiYjIgIVFBIzMjY3ESMRIQX6kP7Kpf6L/kwBvAGClQEReX33fOb58N08ZynrAlhvRkYBoQFlAWkBnjg3/stHRv7/7+3+/g8QASIBAgAAAQC8AAAF9gXVAAsAPkATAsAIvgQAjQoGBwMWBQkBFgADDBD87DLU7DIxAC889Dz07DBAFQ8DDwQPBQ8GDwcPCFANYA1wDZ8NCgFdEyERIREhESERIREhvAGBAjgBgf5//cj+fwXV/ccCOforAnn9hwAAAQC8AAACPQXVAAMALLcAwQIBFgADBBD8S7APVEuwEFRbWLkAAABAOFnsMQAv7DABthAFQAVQBQNdEyERIbwBgf5/BdX6KwAAAf+N/mYCPQXVAAsAQUATCwIAB8AFwgCNDAUIBgEWBgADDBD8S7APVEuwEFRbWLkAAABAOFnE7BI5OTEAEOT87BE5OTABthANQA1QDQNdEyEREAAhIxEzMjY1vAGB/tH+zU48eHsF1fq8/un+7AEjhoIAAQC8AAAGcQXVAAoAgUATCAUCAwMAwQkGBQEEBggBFgADCxD87DLUxBE5MQAvPOwyFzkwQFYWBRYGEAw8AzsHTANLB1sDWAVdB28DZwVnBmAGaAdgDH8DeAd/B3AMhQSGBqoHFycCMgI7CEICSwhUAlkFWAhfCGACZgVtCHACeAV7CH8IigWNCKsIE10BXRMhEQEhAQEhAREhvAGBAisBv/0xAxn+Hv2u/n8F1f3fAiH9PfzuAkz9tAAAAQC8AAAE4QXVAAUAF0ALAsAAjQQBFgMAAwYQ/MTsMQAv5OwwEyERIREhvAGBAqT72wXV+07+3QABALwAAAc5BdUADADOQDMDNgcIBwI2AQIICAcCNgMCCQoJATYKCgklCgcCAwAIAwDBCwUJCAMCAQUKBjEECjEAAw0Q/OzU7BEXOTEALzzsMsQRFzkwS1NYBxAF7QcQCO0HEAjtBxAF7Vkisg8DAQFdQGYJAg8IDwkfAhUHHwgfCRUKKwI/AkgCTwJMB0wKVwJZB1kKaAJvB28KlQKQCJAJqQKwB7AKGgQBBAMADhYBGQMQDioBJQM6ATUDTwFAA0cIVghZCVAOaAFnA2UIaglgDoUIigmXCBhdAF0TIQEBIREhEQEjAREhvAHqAVQBVgHp/pT+qPT+qP6TBdX84QMf+isERPzbAyX7vAAAAQC8AAAF9gXVAAkAfEAdBzYBAgECNgYHBiUHAgMAwQgFBgEHAjEEBzEAAwoQ/OzU7BE5OTEALzzsMjk5MEtTWAcQBO0HEATtWSKyDwcBAF1ANAoGAAsZBjgBRwFKBlYBWQZQC2cBaAZgC7oBtgYOGQIaBz4CMwdJAk8CQAdVAloHZgJpBwtdAV0TIQERIREhAREhvAGuAh8Bbf5S/eH+kwXV/AAEAPorBAD8AAAAAgBm/+MGZgXwAAsAFwAyQBMGrhIArgycEpgYCS0PNwMtFSsYEPzs/OwxABDk9OwQ7jBACwAZFxMQGS8ZPxkFAV0BIgIVFBIzMhI1NAIDIAAREAAhIAAREAADZrDCwrCxwsKxAWgBmP5o/pj+mf5nAZkE2f787Ov+/AEE6+wBBAEX/mT+lf6W/mQBnAFqAWsBnAACALwAAAWJBdUACgATADFAFgyuBwuuAI0JEw0HAQgQLQQLCBYAAxQQ/Owy1OwROTk5OTEAL/Ts1OwwsgAVAQFdEyEgBBUUBCEjESEBETMyNjU0JiO8An8BHQEx/s/+4/7+fwGB1XB6enAF1f3q6/39+gS+/l9tZGRsAAIAZv7VBmYF8AAPABsAYkAaDRauABCuB5wAmA4cDgoBDRMZLQo3Ey0EKxwQ/Oz87BE5ORE5MQAQxOT07BDuOTBALAgMAB0ZDBAdJwAvHVYMUw1mDGANdwx3DXANDQcMWQtZDVkUWBhqC2kNeAwIXQFdBSMgABEQACEgABEUAgcBIQEiAhUUFjMyEjU0AgOPHv6P/mYBmQFnAWsBldfKAS3+kf7jsMK+tLHCwhsBmAFsAWsBnP5o/pH8/pRc/rAGBP787PD/AQTr7AEEAAIAvAAABgAF1QAIABwAh0AyGxoCHBkdFhcWGB0XFxYlGRYKEwCuCQauDI0XChYTGAMQHBkGAAQNBwMWFxAJBxYLAx0Q/Owy1MTsETkXOREXOTEALzz07NTsORI5OTBLU1gHEAXtBxAF7REXOVkishgcAQFdQB8bGBsZGhobGxocNhU2FkUVRRZWFVYWUB5lFWUWYB4PXQEyNjU0JiMjGQIhESEgBBUUBgcWFhcTIQMmJiMC33lpaXmi/n8CTAEnAROPkE99QNH+ZrY3cV4DP1pnZlj+gf72/csF1cbWlL4tEn+B/lgBc3BSAAEAk//jBS0F8AAnAKdAKgAlBBQYEQoLHh8EFQHDBBXDGK4RBK4lnBGYKB4KCx8bBwAbGQ4UBxkiKBDc7MTU7MQREjk5OTkxABDk9OwQ/uUQ5REXORESORESOTBAVHApATkdOR45HzkgSh5KH0ogWApdHVweXh9eIFohahxvHW8ebx9oIG8gbiF0C3QMdA18H3wgfCGWC5cMmx6aH5wgmiGmC6YMpg2qHaoeqh+qIKohKF0BXQERJiYjIgYVFBYXFxYWFRQEISIkJxEWBDMyNjU0JicnJiY1NCQhMgQEy3vqaIqEWXWk+dL+2/7Tjv7ij48BC3x+hluIleDPASABDnsBBAWm/sQ3OExQPEMYITLMvPfxNjUBRUxNVE5GTB4hMNKy3/AlAAEACgAABWoF1QAHADNADgYCwACNBAE4AxYAOAUIENRLsApUS7AOVFtYuQAFAEA4Wez87DEAL/TsMjABskAJAV0TIREhESERIQoFYP4R/n/+EAXV/t37TgSyAAEAvP/jBcMF1QARADNAFxELCAIEAAXADpgJAI0SCBYKOQEWAAMSEPzs/OwxABDkMvTsERc5MLZAE3ATnxMDAV0TIREUFjMyNjURIREQACEgABG8AYF5iYp5AYH+wv66/rv+wgXV/IG5n5+5A3/8gf7D/soBNgE9AAEACgAABicF1QAGAINAJwMdBAUEAh0BAgUFBAIdAAIGAAYBHQAABiUCAwDBBQYFAwIBBQQABxDUtI8AHwACXcQXOTEAL+wyOTBLU1gHEAXtBxAI7QcQCO0HEAXtWSIBQCwAAhACIAKwAgQHAQgDFwEYAxgEFwUfCCAIRwBHAUgDSARFBUoGVwFYA48IEV0AXRMhAQEhASEKAYMBjAGLAYP91/41BdX7sgRO+isAAAEAPQAACJMF1QAMAW1ASgYdBwgHBR0EBQgIBwo2CwoEBQQJNgUFBAs2AgMCCjYJCgMDAgIdAwIMAAwBHQAADCUKBQIDBgMAwQsIDAsKCQgGBQQDAgELBwANENRLsAlUS7AKVFtLsAtUW0uwDFRbWLkAAABAOFnMFzkxAC887DIyFzkwS1NYBxAF7QcQCO0HEAjtBxAF7QcQBe0HEAjtBxAI7QcQBe1ZIgFAzAMKFQIQAhQFEAUQCiUKIAogCjoCPwI6BT8FMwowCjAKQApACkAKXgJeBWEKuAKxCrAKsAoaBQIKBQkICQkFCwYMFgIYAxcEGQUVCBQJGgsaDCcCKAMnBCgFJQgqDC8ONgI2AzIEMgUwBjAHMAgyCTQKNgs/DkkDRgRIBUUJSgtdAF0BWgJaA1UEVQVSBlIHUghaCVULXQxvAG8BbwJuA2gEaAdlCGgJawpuC2kMbwx3A3cIeAl2C3gMiAeFCIkMtwK6A7YEuAWxCL4MS10AXRMhAQEhAQEhASEBASE9AXEBAgEAAXMBAAECAW7+oP5E/vH+9P5EBdX7wwQ9+8MEPforBG/7kQAAAQAnAAAGAgXVAAsA8EBFBB0FBgUDHQIDBgYFCh0LAAsJHQgJAAALCR0KCQYHBggdBwcGAx0EAwABAAIdAQAlCQYDAAQKB8EEAQkGAwAEBwsBBwUMENRLsApUS7APVFtLsBFUW1i5AAUAQDhZxNzEERc5MQAvPOwyFzkwS1NYBwXtBxAI7QcQBe0HEAjtBxAI7QcQBe0HEAjtBxAF7VkiAUBYCAMPAwYJAAkfAxAJLwMmCSAJPAMzCV8DUAmPA4AJvwOwCREJAgYEBggJChsCFAQUCBsKKwArAiUEJAYlCCsKOgI1BDUIOgpQDWUAagZvDbkCtQS1CLoKGl0AXQEBIQEBIQEBIQEBIQP8Agb+b/6j/qb+bQIG/g4BkgFHAUYBlAL6/QYB/v4CAvoC2/4fAeEAAf/sAAAF3wXVAAgAlUAoAx0EBQQCHQECBQUEAh0DAggACAEdAAAIJQIDAMEGAgcEOgUWADoHCRDUS7AJVEuwDVRbS7APVFtYuQAHAEA4Wez87BI5MQAv7DI5MEtTWAcQBe0HEAjtBxAI7QcQBe1ZIgFALAACEAIgAiUFJQgwAkACUAJgArACCgoABQQVARoDJQEqAzUBOgMwCk8KbwoLXQBdAyEBASEBESERFAGlAVQBVAGm/cf+fwXV/ewCFPyg/YsCdQAAAQBcAAAFcQXVAAkAYkAaAx0HCAcIHQIDAiUIwACNA8AFCAMAAQQABgoQ1LQfBg8GAl3E3MQROTkxAC/s9OwwS1NYBxAF7QcQBe1ZIgFAHwUDCwgVAxoIJQMpCDYDOQg/C0YDSAhPC1YDXwtvCw9dEyEVASERITUBIXME5/zfAzj66wMh/PYF1en8N/7d6QPJAAABALD+8gMdBhQABwAfQBAExAakAsQAowgFAQMRABAIEPz8zDIxABD87PzsMBMhFSERIRUhsAJt/ucBGf2TBhTh+qDhAAEAAP9CAuwF1QADABO3AAGNBAIAAwEvxDk5MQAQ9MwwBQEzAQIO/fLdAg++BpP5bQAAAQCL/vIC+AYUAAcAHkAPAsQApATEBqMIABEFAQMIENTMMuwxABD87PzsMAEhNSERITUhAvj9kwEZ/ucCbf7y4QVg4QABAM8DqAXlBdUABgAYQAoDBAEAjQcDAQUHENTMOTEAEPTMMjkwAQEjAQEjAQPVAhDx/mb+Z/ICEAXV/dMBLf7TAi0AAAEAAP4dBAD+2wADAA60AAEEAAIvxDEAENTMMAEVITUEAPwA/tu+vgABAF4E7gKTBmYAAwBOtwHGAMUEAQMEENTMMQAQ9OwwAEuwCVRLsA5UW1i9AAT/wAABAAQABABAOBE3OFkBS7AJVFi9AAT/wAABAAQABABAOBE3OFm0GgIaAwJdAQEjAQF5ARrE/o8GZv6IAXgAAAIAWP/jBMUEewAKACUAnUAqCQYAGR8LANIXzwafDtARIMwfyxyfI8oRmAwAIxcDGA0JDQs9HwMNFDsmEPzsxPTsMjIROTk5MQAv5PT89OwQ5u727jkSORESOTBATC8nPSA9IT8nTSBNIV0gXSFuIG4hfiB+IXAnjCCMIZ0gnSGtIK0hvSC9IRUyHjAfQx5AH1MeUB9jHmAfhR6AH5MekB+iHqAfsh6wHxBdAV0BIgYVFBYzMjY1NSURITUGBiMiJjU0JCEzNTQmIyIGBxE2NjMgBAKicHFbUWWKAWn+l0i0ga7ZAQ8BItOGjnPGVXPodAEvAQ0B+ExKRE2RbSmH/YGmZl3LosW4HFVPLi4BERwd7wACAKz/4wVeBhQACwAcADhAGwahDNAPAKEVmA/KG6MY0BkDQhJAGAwJDRoQHRD87DIy9OwxAC/k7OT07BDm7jC0Tx5gHgIBXSUyNjU0JiMiBhUUFgM2NjMyABEQACMiJicVIREhAwBzeXlzc3t7e0q0dc8BCv72z3W0Sv6aAWbnqKCgqKmfn6kC1WJd/rf+/f79/rddYqIGFAAAAQBY/+MENQR7ABkAN0AaAMwB1AQOzA3UCqERBKEXyhGYGgdCDQAUOxoQ/MQy7DEAEOT07BD+9O4Q9e4wtF8bfxsCAV0BESYmIyIGFRQWMzI2NxEGBiMgABEQACEyFgQ1SZNPlqenllSXQFStV/7R/qoBVgEvWKsEPf7cMjCvnZ2vMjH+2x8fATcBFQEVATcfAAACAFz/4wUOBhQAEAAcADhAGxehANAOEaEF0AiYDsoBowMUBAANAkAaQgs7HRD87PTsMjIxAC/s5PTk7BDk7jC0Tx5gHgIBXQERIREhNQYGIyIAERAAMzIWAzI2NTQmIyIGFRQWA6YBaP6YSrJ1z/72AQrPdLOic3l5c3J5eQO8Alj57KJjXAFJAQMBAwFJXfzJqKCgqKigoKgAAgBY/+MFCgR7ABQAGwBDQCEAFdgBCcwI1AWfDAHXGJ8SygyYHBsVAggVDQBEAg0POxwQ/Oz07MQREjkxABDk9OzkEP707hDuOTC0Lx0/HQIBXQEVIRYWMzI2NxEGBiMgABEQACEgAAU0JiMiBgcFCvy7DZyMce19f/5//tD+rwFLASIBCAE9/pB3YGiCEAIzZn5+Q0T+7DAxATUBFwESATr+wpNmfXVuAAABACcAAAONBhQAEwBRQBwQBQEMCKEGAZ8Aow4GswoCEwcABwkFDQ1FDwsUENxLsA1US7AOVFtYuQALAEA4WTzs/DzExBI5OTEAL+Qy/OwQ7jISOTkwAUAFgAeACAJdARUjIgYVFSERIREhESMRMzU0NjMDjcZMPAEy/s7+mrKyzNYGFOs3RE7/APygA2ABAE63rwAAAgBc/kYFDgR5ABwAKABLQCYcDwMAFcwW1BmfEh2hDNAJyg2zI6ES2gDQAyYMAA0OQBUgQgY7KRD87MT07DIyMQAv5OTs5PTk7BD+9e4REjk5MLRPKmAqAgFdJQYGIyIANTQAMzIWFzUhERAAISImJxEWFjMyNjUDIgYVFBYzMjY1NCYDpkqydc3+9AEMzXWySgFo/qv+vGnEY160W7Ck7G98eHNwfHy+YlwBQ/r7AUFcY6b8Ef7y/uMgIQEXNjWapAMGpJaan6SVlqQAAQCsAAAFEgYUABcANUAYDQQAAQrbEtAVyhCjDgECDQBHEQ0NDxAYEPzsMvTsMQAvPOz05OwROTk5MLRgGYAZAgFdAREhNRE0JicmJiMiBhURIREhETY2MzIWBRL+mA0QFUgucID+mgFmUbZuwskCqv1WbwGZk24aIyetmf3ZBhT9qGJd7gACAKwAAAISBhQAAwAHAClADgbdALMEowIFAQ0EABAIEPw87DIxAC/s9OwwQAlQCWAJcAmACQQBXRMhESERIREhrAFm/poBZv6aBGD7oAYU/twAAv+8/kYCEgYUAAsADwA9QBkLAgAHnwUO3QCzBdoMoxAFCAYNAQ0MABAQEPw87DLEOTkxABDs5PTsEO4ROTkwQAlQEWARcBGAEQQBXRMhERQGIyM1MzI2NREhESGsAWbYzbE+ZkwBZv6aBGD7tOHt61yHBgD+3AAAAQCsAAAFeQYUAAoAjEAUCAUCAwOzAKMJBgUBBAYIAQ0AEAsQ/Owy1MQROTEALzzs5Bc5MEBgGQMZBBkFGQY7B0kDSQdaA10GWAdfB28DZwV/A3YEdgZ7B4gDhQSHBYsHnwOVBZYGmwe5AxoWAhYFOghEAkcFSghWAl0IZwJgAmUFdwJwAnYFfAiHAogFiwiSApcFmwgVXQFdEyERASEBASEBESGsAWYBnAGg/d0CTv5O/kv+mgYU/LEBm/3+/aIB0/4tAAEArAAAAhIGFAADAB63AKMCAQ0AEAQQ/OwxAC/sMEAJUAVgBXAFgAUEAV0TIREhrAFm/poGFPnsAAABAKoAAAe0BHsAJQBpQCkbFRIJBAcAIAYHGA/bINAjA8oesxwTBwAUEgwIDQZIFA0SSB8bDR0QJhD8S7APVFi5AB0AQDhZ/Dz87PzsORESOTEALzw85PQ85OwyETkROREXOTABQA8fJzAnUCdwJ4AnkCevJwddATY2MzIWFREhETY2NTQmIyIGBxEhETQmIyIGFREhESEVNjYzMhYEukS7cMHK/pgBAUZOZm8C/phAUmdw/pgBaEKrZ3SyA6Zobe7j/VYCSA0cGndrqJ/92gJIumupnf3ZBGCkX2BwAAABAKwAAAUSBHsAFwA1QBgNBAABCtsS0BXKELMOAQINAEcRDQ0PEBgQ/Owy9OwxAC885PTk7BE5OTkwtGAZgBkCAV0BESE1ETQmJyYmIyIGFREhESEVNjYzMhYFEv6YDRAVSC5wgP6aAWZRtm7CyQKq/VZvAZuRbhojJ62Z/dkEYKRiXe4AAAIAWP/jBScEewALABcALUATBqESAKEMyhKYGAlCD0wDQhU7GBD87PzsMQAQ5PTsEO4wtjcTPxlHEwMBXQEiBhUUFjMyNjU0JgMgABEQACEgABEQAALBd319d3V8fHUBIQFF/rv+3/7e/rkBRwN7q6Ghq6uhoasBAP7I/uz+7P7IATgBFAEUATgAAAIArP5WBV4EewAQABwAO0AdF6EA0A4RoQXQCMoOmAHeA7MdGkILQBQEAA0CEB0Q/OwyMvTsMQAQ5OTk9OTsEOTuMLRPHmAeAgFdJREhESEVNjYzMgAREAAjIiYTIgYVFBYzMjY1NCYCEv6aAWZKtHXPAQr+9s91tKRze3tzc3l5ov20BgqkYl3+t/79/v3+t10DN6mfn6mooKCoAAIAXP5WBQ4EeQALABwAO0AdBqEM0A8AoRjQFcoZsxveD5gdGAwJDRpAA0ISOx0Q/Oz07DIyMQAQ5OTk9OTsEObuMLRPHmAeAgFdASIGFRQWMzI2NTQmEwYGIyIAERAAMzIWFzUhESECunJ5eXJzeXl5SrJ1z/72AQrPdbJKAWj+mAN3qKCgqKigoKj9K2NcAUkBAwEDAUdcY6b59gAAAQCsAAAD7AR7ABEAN0AWEQ4JBgcAA8ALlA7KCbMHCgYNAAgQEhD8S7ATVFi5AAj/wDhZxOwyMQAv5PTk/MQRORESOTABJiYjIgYVESERIRU2NjMyFhcD7C9dL4qV/poBZkWzfRIqKAMvFhWxpf38BGC4bmUDBQAAAQBq/+MEYgR7ACcA3EBADQwCDgs2Hh8eBQYHCAkFBAo2Hx8eJQoLHh8EFQDMAdQEFMwV1BifEQSfJcoRmCgeCgsfGwcAUxtSDhQHUCJNKBD87MTU7OQREjk5OTkxABDk9OwQ/vXuEPXuEhc5MEtTWAcQDu0RFzkHEA7tERc5WSKyCAsBAV1AXgkJCQoJCwsMCw0JDwUjGgwaDRoOGA8sCC4JLgouCy4MLg0pIDkIOwk7CjsLOgw6DUsJSgpKC0oMSA13DHcNugi6CboKugu6DLoNJQ4GDgcOCA4JDgoNCzcNPylfKQldAF0BESYmIyIGFRQWFxcEFhUUBCEiJicRFhYzMjY1NCYnJyYmNTQ2MzIWBBdz1l9mY0thPwETvv74/vpv7X1r4XRpakltP+/A9Pxj2gQ9/vAwMDM1Ky4LCSOgq7O0IyMBEDQ0OjkwLw0IHqKlsqweAAABABsAAAOkBZ4AEwBtQBoOBQgPA6ERAbMIoQAKCAsJAgkEAA0QEg5UFBD8S7APVEuwEFRbS7ARVFtLsBJUW1i5AA4AQDhZPMT8PMTEEjk5MQAvxOz0POwyETk5MAFAGD8APxMCAAIAAw8QDxFQAlADUBVgAmADCV0AXQERIREhERQWMzMRISImNREjETMRAjMBcf6PPly4/s3UsbKyBZ7+wv8A/iVON/8AsdQB2wEAAT4AAQCg/+MFBgRgABkAO0AbDwMAAQzbFNAXmBABsxIGAgATDw0RRwINABAaEPzs9OwyERI5MQAv5DL05OwROTk5MLRgG4AbAgFdExEhFRQCFRQWFxYWMzI2NREhESE1BgYjIiagAWgCDhEWRy5wgAFm/ppRtW3CywG0AqxwW/7tLod3GyMmrJkCKfugomJd7gAAAQAfAAAFGQRgAAYA00AnAx0EBQQCHQECBQUEAh0DAgYABgEdAAAGJQIDAN8FBgUDAgEFBAAHENS0nwAfAAJdxBc5MQAv7DI5MEtTWAcQBe0HEAjtBxAI7QcQBe1ZIgFAfAACAAIQAhACIAIwAkACVgJmAoACkAKgArACsAKwArACwALAAtAC0ALgAuAC4ALwAvACGQUAAgENAwoEFQATARwDGgQmACQBKwMpBDYANAE5AzkEMAhGAEYBSQNJBGAIeAaHAYgDhwWIBpYAlgGZA5kElQWaBqgDtgG5AyRdAF0TIQEBIQEhHwFmARcBFgFn/kf+dwRg/PoDBvugAAABAEgAAAcdBGAADAGCQEoGHQcIBwUdBAUICAcKNAsKBAUECTQFBQQLNAIDAgo0CQoDAwICHQMCDAAMAR0AAAwlCgUCAwYDAN8LCAwLCgkIBgUEAwIBCwcADRDUS7AKVEuwC1RbS7AMVFtYuQAAAEA4WcwXOTEALzzsMjIXOTBLU1gHEAXtBxAI7QcQCO0HEAXtBxAF7QcQCO0HEAjtBxAF7VkiAUDmFQogCjUCNQUwCkcKQApACl8KbAp/CrACsAKwBbAFsArAAsAF0QrQCuAC4AXvChcWAhQDFAQSBRAGEAcQCBIJFAoWCyYBJAIrBSkGKggrCSQLJQwvDjUANQE0AjsFOgY6BzcIOAw/DkcCSQNGBEgFRwhIDFkDVgRWCFsJVAtZDF8OZgJgBGIFYAZgB2AIZApgC3UCcARzBXAGcAdwCHQKcAuHAYgGhAiJCYYLiwyPDpQImwyQDqYCqQOmBKkFpQipCaYLqgy2AbkGtgi5DMYBxAPKBMkG1QLZA9cE2gXlCOkJ5gvqDFtdAF0TIRMTIRMTIQEhAwMhSAFcvL0BK7y9AVz+2f55vbz+eQRg/PwDBP0EAvz7oAMC/P4AAQAfAAAFCgRgAAsBeUBGCh0LAAsJHQgJAAALCR0KCQYHBggdBwcGBB0FBgUDHQIDBgYFAx0EAwABAAIdAQEAJQkGAwAEBAHfCgcJBgMABAEFBwELDBDUS7AKVEuwD1RbS7ASVFtLsBRUW1i5AAsAQDhZxNTEERc5MQAvPOwyFzkwS1NYBxAF7QcQCO0HEAjtBxAF7QcQBe0HEAjtBxAI7QcQBe1ZIgFA2gADDwkQAx8JIAMvCTMDPAlDA0wJUgNcCWIDbAlzA3oJgQOAA40JjwmXAJADkAOXBpwJnwmgA68JsAOwA7ADvwm/Cb8JwAPAA88JzwnQA9AD3wnfCeAD4APvCe8J9wDwA/cG/wkyAwIMBAwIAwoTAhwEHAgTCh8NJAIrBCsIJAo0AjsEOwg0CjANRAJLBEsIRApvDYYAgAKPBIkGjwiACpcAlQKaBJkGmgiWCqcGsAK/BL8IsArAAs8EzwjACtcA0ALfBNgG3wjQCucA4ALvBOgG7wjgCvkA9gY6XQBdAQEhExMhAQEhAwMhAcf+bAF75egBe/5sAaj+hfz5/oUCPQIj/rQBTP3f/cEBYv6eAAABABn+RgUSBGAADwE2QEMPHQAPBQQLDA0DDh0FBQQDHQQFBAIdAQIFBQQCHQMCDwAPAR0AAA8lDgoCEAUACp8I2gMAsxAPDgsJCAUDAgEJBAAQENRLsApUS7ASVFtLsBRUW1i5AAAAQDhZxBc5MQAQ5DL07BE5EjkROTBLU1gHEAXtBxAI7QcQCO0HEAXtBxAF7Rc5BwjtWSIBQKQAAgACEAIQAiACQAJQAmUCdAKGAoAClAKQAqACtAKwArACsALAAsAC1ALQAuAC4AIYBAEJAwUFBQYFBwUIFgEVBRUGFQckBSQGJAc1ADUBOAM2BjYHOQ45D0UARQFKA0oERQVFBmcCZQaGAoYFhgaIDYgOlwKWBZYGmQ2ZDqgCqgOqBKkOqQ+1AbwDuASwCbAKvwu5DbkOyALLDcsOyQ/WAuUCOV0AXRMhAQEhAQYGIyM1MzI2NzcZAWYBLQEAAWb+KUe9m89wW1MXCgRg/QgC+Ps2u5XrOksfAAEAXAAABEYEYAAJAIlAGggdAgMCAx0HCAclCKEAswOhBQgDAAQBAAYKENS0HwYPBgJdxMwyETk5MQAv7PTsMEtTWAcQBe0HEAXtWSIBQERZAlYHaQJmB3kCdgeEB5MHCAADDwgQARACEAMQBBAFEAsmAykILws5CD8LSghfC44IngixA70IwAPPCNAD3wjjA+wIGV0AXRMhFQEhESE1ASF1A9H9sgJO/BYCTv3LBGD6/Zr/APoCZgABAQD+sgSyBhQAJABeQDEZDxULBiUJGhAVHQsFICEDAAnEC+EAxAHgFcQToyUdGQwJCgUkFhMCFAAgGREKDwUlENQ8zPw8xDI5OTk5ERI5ORI5MQAQ/Oz07PTsERc5ETkSOTkREjkREjk5MAUVIyImNTU0JiMjNTMyNjU1NDYzMxUjIgYVFRQGBxYWFRUUFjMEstnayGyOPT2ObMja2UWNVVpub1lVjW3hsMHAlnXfdJbNwa/hV46mnY4ZG46cpo9XAAEBBP4dAecGHQADABG2AQAEAAQCBBDU7DEAENTMMAERIxEB5+MGHfgACAAAAQEA/rIEsgYUACQAYEAyHyUbFgwPCBsLFRkPBAUgAwAbxBnhAMQj4A/EEaMlHBkaCBUPASMSBAAaHxUREAALBCUQ1DzMMvw8zBESOTk5ORE5Ejk5MQAQ/Oz07PTsERc5ERI5ORE5ETk5ERI5MAUzMjY1NTQ2NyYmNTU0JiMjNTMyFhUVFBYzMxUjIgYVFRQGIyMBAEaMVVpvb1pVjEbZ2shsjj09jmzI2tltV4+mnI4bGY6dpo5X4a/BzZZ033WWwMGwAAEA2QGyBdsDUgAdACNAEAEQGwwAEwSnGwynEx4ADx4Q1MQxABDU7NzsEMAREjk5MAEVBgYjIicmJyYnJiMiBgc1NjYzMhcWFxYXFjMyNgXbarNga48OCAcPm15YrGJrsmBrjw8HBw+bXlapA1L0UEU6BgMDBj1NU/RQRToGAwMGPUsAAAIBH/6LAocEYAAFAAkAIkARAowGiwCNB7MKAwIIBAIGAAoQ3DzsMjk5MQAQ9OT87DABERMhExEBESERAR8zAQIz/pgBaP6LAj0Bov5e/cMEcQFk/pwAAgCu/scEiQWYAAYAIwBXQC4YFBEGEA0ACwfMCNQLEcwQ1A2hFB8LoSEeyhSYFiQUCwcgFQwHEAceFwADQhskENT81Dw8xDLsMjIROTkxABDE5PQ87MQQ/vTuEPXuEjkREjkREjkwAQYGFRQWFwERJiYjIxE2NjcRBgYjIxEjESQAETQAJREzExYWAr5OTU1OActKj0EPWZc5U5I6CqL++v72AQ4BAqIBR5MDWiyTbG2UKgM5/twwMv1pATIv/tseIP7kASAoAS4BAvQBIyMBH/7hAx0AAAEAfQAABOcF8AAbAEBAIRYHCACWAZUEEgqfCASsGZwQDKwUCA4ADQkLBxoPExURHBDUPMTE/DzE1MQxAC/EMuwy9OwQ7jIQ9e4SOTkwAREmJiMiBhUVIRUhESERIREzESM1MzUQNiEyFgTbRpRNdnEBdf6LAhr7luPCwv4BE1y1Bbr+4icmfYOq7/66/vYBCgFG76oBD/gbAAACAEoAPQTPBMUAIwAvAI1AGBQSDAoEFQ8eABwCBCEJGxUDHSEBEwskA0EKARkAAQEYACEBGgAqABUBGQALARhAJg8wHBQTHRsVBBgSAjAKHgwSCwkDAQQGACcSfRR8GH4tAH0KfAYwENzs7DL87OwyERIXORI5ORESORESFzkROTEAENTs7DL87OwyEMAREjkREjk5Ehc5ERIXOTABByc3JiY1NDY3JzcXNjYzMhYXNxcHFhYVFAYHFwcnBgYjIiY3MjY1NCYjIgYVFBYBss+ZzxwcHh7Rmc8wbD02bDnPmM8dHB0ez5rPLmo/OmymW4B/XFuAfgEMz5rPMWs/P2wuzZrPHh0bHM+azzduNj9pL8+Zzh4dG7Z/XFx/f1xdfgABABkAAAV5BdUAGAC0QEIQHRESEQ8dAA8SEhEPHRAPDA0MDh0NDQwlDw0LBAD3FwYUCfcSCxANjQIJDAUPAxUSABFuEwBtFgEaDW4KBW0HAxkQ1DzsMuz8POwy7BI5ORI5ETk5MQAv5DLUPPw81DzsMhESOTBLU1gHEAXtBxAI7QcQCO0HEAXtWSKyAA8BAF1ALAUOChAUDhsQJA4rEDYOOhBGDkkQChAPEA8gDyAPMA9AD4APgA+QD7APsA8LXQFdASERIREhNSE1JyE1IQEhAQEhASEVIQcVIQVO/jn+g/46AcYx/msBJP6xAY8BIQEgAZD+sAEl/moxAccBoP5gAaDCQlbAAhv+MwHN/eXAVkIAAgEE/qIB5wWYAAMABwAcQAwBAAUEAAgEAAQGAggQ1DzsMjEAEMTUxBDGMAERIxETESMRAefj4+MFmP0KAvb8AP0KAvYAAAIADv89A/gF8AAzAD8Aa0A4GkAXADEEOjQLESUrBBsBBBse6BcE6DGcF0ALPSErGiU3NDohBxE9AAdcLiFcFD1bAA4uN1saKEAQ3MTsxNTE7NTsEO4REjkREjk5EjkRORESOTEAEMT07BD+xRDFERc5OTkREjkREjkwARUmJiMiBhUUFxYXFhYVFAYHFhYVFAYjIiYnNRYWMzI2NTQnJicmJjU0NjcmJjU0NjMyFgEGBhUUFhc2NjU0JgN1Y545S0y8Gg3Sn3F1TUvy1VW1ZnO2OUFOtCQTy6BvcUtB5clUtP6aREN7tkFGigW24ycnMS9DTwsFWa19dZ8wKXFJkacdHe0pKzIoRkoOCFezgmiaMzNvS5CiHf2FHEwyQ2JCF080Q2oAAAIAxQU7AzsGMQADAAcAXEAOBgLxBADwCAUSBAESAAgQ1PzU7DEAEPQ87DIwAEuwClRLsAtUW0uwD1RbS7ATVFtYvQAIAEAAAQAIAAj/wDgRNzhZAUuwDFRYvQAI/8AAAQAIAAgAQDgRNzhZEzMVIyUzFSPF6+sBi+vrBjH29vYAAwEbAAAG5QXNABkAMQBJAEhAKA4RCgAXBA0K7xEBBO8X6xrmMu0m5hHrPgdmFCxYDQBjOGUgWBRoREoQ1Ozs/Owy7BDuMQAv7O7+7vz+xRD+xBESORESOTABFSYmIyIGFRQWMzI2NxUGBiMiJjU0NjMyFiciBgcGBhUUFhcWFjMyNjc2NjU0JicmJicyBBcWEhUUAgcGBCMiJCcmAjU0Ejc2JAUrOW85cX9+ckBzLkGDPtP+/tNFgO550FdXV1dXVtF5e85XV1dXV1jPeZgBB21tbGxtbf75mJj++W1tbGxtbQEHBGbXJSOAcnN+JCPVFhfqwsPpFbdXV1fPennPV1ZWVVdXz3l6z1dYVppubW3++pqY/vttbW5ubW0BBZiaAQZtbW4AAwCeAXUD6QXwAAMADgApAJ9AECQnIA0KBB0jGxIQCg8bBAK4AQiyAAQbQQ4BBwAQAQYACgECAAABBQAVACMBAwAgAQIAFQEEQBcnnCoAIxgBDw0EGx0cAwcRcw8jB3MYKhDU7MTU7BEXOTk5ETkREjkxABD05PzkEO3u5PbOEO4REjkREjkREjkREjkREjkwQB0/BD8FOwY7BzsIPw0/DjsXOxg7GT8aPxs/HDsdDl0TIRUhASIGFRQWMzI2NTUlESM1BgYjIiY1NDYzMzU0JiMiBgc1NjYzMhawAy380wHThWhCOllyAQz1N4xekaTS4olZVVemT1ypS+DYAj3IAsQ0PjM6clcWVP5Af0xIhnSNhBQ4OyMjtBwcrwACAJ4AiQRqBCcABgANADWzCQILBLsBEwAHAAABEkAPDgIMBQkACgd5DAMAeQUOENT8PNTsMhE5ERI5MQAQ9DzsMjk5MAEVBQUVATUBFQUFFQE1Aov+2wEl/hMDzP7cAST+EwQn8t3d8gFxugFz8t3d8gFxugAAAQDZAR8F2wONAAUAF0AKBKcCAAYDEgEABhDU1OwxABDUxOwwEyERIxEh2QUC6/vpA439kgGBAAABAG8BvALjAt8AAwAStwKrAKoEAQAEENTEMQAQ9OwwEyERIW8CdP2MAt/+3QAABAEbAAAG5QXNABcAIAA0AEwAYkA4LSorJxruMBjuIesA5jXtDOYyK+tBJyosAyQwLRgbBB4ZKyQSIR4xGWczHmYkYxJYO2UGWDNjR00Q1Ozs/Oz87BDuMhE5ERI5ERIXOREXOTEAL+wy7v7u/O7W7jkSOTkwASIGBwYGFRQWFxYWMzI2NzY2NTQmJyYmAyMVMzI2NTQmJzIWFRQGBxYWFxcjJyYmIyMRIxEBMgQXFhIVFAIHBgQjIiQnJgI1NBI3NiQEAHnQV1dXV1dW0Xl7zldXV1dXWM+yIyNOT00rsK5pYClHHW/layY6HQzVATGYAQdtbWxsbW3++ZiY/vltbWxsbW0BBwUzV1dXz3p5z1dWVlVXV895es9XWFb+2c81NDQyind5VnARFlA63dVOQf6cA0QBN25tbf76mpj++21tbm5tbQEFmJoBBm1tbgAAAQDFBVgDOwYUAAMARbUCAAQBAAQQ1MQxABDUzDAAS7AKVEuwDlRbWL0ABABAAAEABAAE/8A4ETc4WQFLsA5UWL0ABP/AAAEABAAEAEA4ETc4WRMhFSHFAnb9igYUvAAAAgCyA2QDTAX+AAsAHQAfQBAG5hjnAOYMHglYElkDWBseENTs/OwxABDU7PzsMAEiBhUUFjMyNjU0JicyFhcWFhUUBgcGBiMiJjU0NgIASGRjSUhkZUdCejAvMTEtMHxEjb/BBVxkSEhiY0dIZKIzLzB4REN5LTAzv42NwQAAAgDZAAAF2wUEAAsADwAuQBgF9QcDpwD1CQEMpw4NAmwEABIMCGwKBhAQ1DzsMvw87DIxAC/s1Dzs/DzsMAERIRUhESMRITUhEQEhFSED0QIK/fbu/fYCCv32BQL6/gUE/p7s/p4BYuwBYvvq7gABAG0CnAMOBfAAGABdQBIABQQXARYYBQUEJQ8SCwUYDgC4ASCyAg4LugEiAAIBHkAPEpwZGBUFAA4IiBUBDgMZENzE1NTsETk5ETkxABD07PzEEO4ROTkREjkwS1NYBxAFyREXOQcFyVkiASEVITUBNjY1NCYjIgYHNTY2MzIWFRQGBwGcAXL9XwE5PTRJOz6OVFejS560R2UDRKiZAQo1UCgyPi0vuhsbgW9IeVYAAAEAWgKNAxIF8AAoAFdACyAjHAkNBgAVEwoNuAEisgYfHLwBIgATASMABgEeQBMjnCkWExkUABAZiCYQiAMUHwkpENzExNTs1OwSORESOTkxABD07Oz8xBD+xRDOORESORESOTABFhYVFAYjIiYnNRYWMzI2NTQmIyM1MzI2NTQmIyIGBzU2NjMyFhUUBgJQXGbGyVGUREKAPF9oa3JKVGJaTlA0e0ZBl1ensVoEYBJuUYGBFxauJCVAO0A9iS8zLS0aG6YREnBpRWAAAAEBbQTuA6IGZgADADe3AsYAxQQBAwQQ1MwxABD07DAAS7AJVEuwDlRbWL0ABP/AAAEABAAEAEA4ETc4WbQVARUCAgFdASEBIwKHARv+j8QGZv6IAAEArv5UBaIEYAAgAEJAIRIPDAkDBQETGR8DBtscFpgKAbMA3iEZCQ0SCx8CDQAQIRD87DLcxOw5MQAQ5OQy9DzsFzkRFzkwtIAiHyICAV0TESERFBYzMjY1ESERFBYzMjY3FQYGIyImJwYGIyImJxGuAWlkZmdkAWghJxIhEzVdLVlxIy+HWUpoHv5UBgz9dXRxcXQCi/0TRzgKDPoXFktTT08vMP4SAAEAgf87BGQF1QANACZAEgQIAI0GAg4ABQsHAV4DB14FDhDU7NTsEMQSOTEAEMQy9MTMMAEhESMRIxEjESYmNTQkAlwCCL69vszeAQQF1flmBgf5+QNOGduyvugAAQDRAgYCOQOJAAMAErcCAAQBAgATBBD87DEAENTMMBMhESHRAWj+mAOJ/n0AAAEBBv5vAssAAAATADVADAoJDQYAEwkAEAMJFBDU1Mw5ETkxAC/UzNTMMAFLsApUWL0AFP/AAAEAFAAUAEA4ETc4WSEWFhUUBiMiJicnFhYzMjY1NCYnAlo6N3t/MGY0ATJTITpBKy0+ai9fWw0NmBAPLigaUjwAAAEAewKcAw4F3wAKADe0AgQDBwC+ASAACQADAR8ABAAJAR5ADAWaCwiFBoYDAIUBCxDU5MT85DEAEPTs1OwQ7jIREjkwEzMRBzU3MxEzFSGNz+Hl4sz9fwM5Agk0oDH9Wp0AAwB1AXUEDgXwAAsADwAbADlBCgAOAQgADAEFABYBAgAGAQQAEAECQA4AnBwMEwkNGXUDE3UJHBDU7NTsORESOTEAEPTs9Oz87DABMhYVFAYjIiY1NDYDIRUhASIGFRQWMzI2NTQmAkLV9/bW1vf3xgM3/MkBnFRbW1RTW1sF8N6+vtzcvr7e/E3IA9F+dHR8fHR0fgAAAgDBAIkEjQQnAAYADQA1swwFCgO7ARMABwAAARJADw4FCAEMBwF5AwAIeQoHDhDUPPzUPOwSORESOTEAEPQ87DI5OTABARUBNS0CARUBNSUlAqAB7f4TASX+2/4hAev+FQEk/twEJ/6Nuv6P8t3d8v6Nuv6P8t3dAP//AGT/4weoBfAQJwDOBHr9ZBAnAM0DlgAAEAYAeekA//8AZP/jB+UF8BAnAM0DlgAAECcAcgTX/WQQBgB56QD//wBo/+MHqAXwECcAzgR6/WQQJwDNA5YAABAGAHMOAAACAI3+bgQfBGAAHQAhAE1AKh0aBQIEBhkAEJEPlQwAjB6LIAyhE9ogsyIGBQkBGhkWHwACHgEPCQIWIhDc7NTUPOwyETk5ERI5OTEAEOT07BD+7RD07hI5ORc5MAEhFRQGBwcGBhUUFjMyNjcRBgYjIiQ1NDY3NzY2NSUhESEB5wFpQW1AODRgVlG9ZXfLXPT/AE5eQEQqAWn+lwFpAmYxUX5kOjNcL0ZQREL+xioox75jm1g6PUwtwwFk//8ACgAABicHaxImACIAABAHANcFAAF1//8ACgAABicHaxImACIAABAHANUFAAF1//8ACgAABicHaxImACIAABEHANgFGAF1AAaxDwoQPDH//wAKAAAGJwdzEiYAIgAAEQcA1gUYAXsAELQGJhUDBytABTAVPyYCXTH//wAKAAAGJwdrEiYAIgAAEQcA1AUSAXUAILQGEQ4DBytAFZAOnxFwDn8RQA5PESAOLxEQDh8RCl0xAAMACgAABicHbQASAB4AIQF7QFMDHQEAAh0BAQAhHR8hAAEAIB0BAQAFHQcGBB0HBh8dBgcGIR0gIQcHBiUhBwAWA64fHOINFo8fBQEhEyAAGRAfBxMFBAoGAwIBGVUQARNVCgEGIhDUxNTsENTuEjk5ERI5ORE5ORESOTkROTEALzzG5tbuEO4SOTk5MEtTWAcQCO0HEAXtBwXtBwXtBxAF7QcQCO0HEAXtBwXtWSIBS7AKVFi9ACL/wAABACIAIgBAOBE3OFlAwAAVABYAFy8hLyE6IW8hfwN/BH8ffyC2CbYRuhO3FLAVsBawF7cYuhm6Gr8bvxy/HboevyG/IRsGAQkGFwEZBh8jIAkgCiALLw8vEC8RIBMgFC8YLxkvGiAeIh8rICAjRQBLB1UAWgdgCWAKYAtvD28QbxFgE2AUbxhvGW8aYB5mH2kgYCN0AHUDeQR6B3sfdCCFAIoHhR+KIJUAmgewCbAKsAuwDL8Ovw+/EL8RsBOwFL8Yvxm/GrcdsB6zH7wgRF0AXQEBIQMhAyEBJiY1NDYzMhYVFAYlFBYzMjY1NCYjIgYDIQMECAIf/n1e/aZf/n0CHxcWp3Z0qBb+d002Nk1ONTZNSgGZzAW4+kgBEP7wBbgiSyt1qKh1L0x7Nk1NNjZNTfufAlIAAAIAAAAACBkF1QADABMAoUA3AR0EEwAdBAQTEh0EExEdEwQTJQAGBAjAChCuAQbACr4EjQzAARIOEhEEAQAFEwsHFg8CBQkNEy/UxMTUPOwyEhc5MQAvPMTs9OTsEO4Q7hESOTBLU1gHEAXtBwXtBxAF7QcF7VkiAUuwCVRLsApUW1i9ABT/wAABABQAFABAOBE3OFlAGQMAFgAVARkEJgFXAYYAhgGzALMBtRG1EgxdAQEhEQEhESERIREhESERIREhAyEDe/8AAXn+fQWR/XMCZv2aAqT72/4Sk/6NBNX9ngJiAQD+3f7q/t3+qv7dAV7+ov//AGb+bwVcBfASJgAkAAAQBwB4AXMAAP//ALwAAAThB2sSJgAmAAAQBwDXBLQBdf//ALwAAAThB2sSJgAmAAAQBwDVBLQBdf//ALwAAAThB2sSJgAmAAAQBwDYBLQBdf//ALwAAAThB2sSJgAmAAARBwDUBLQBdQAJQAVAD0ATAl0xAP//ABYAAAI9B2sSJgAqAAARBwDXA2QBdQAHQANABAFdMQD//wC8AAACsgdrEiYAKgAAEQcA1QNkAXUAB0ADQAQBXTEA//8AAwAAAvUHaxImACoAABEHANgDfAF1AAu0CCABAAAQSWM6MQD//wBBAAACtwdrEiYAKgAAEQcA1AN8AXUAGbQBCwYABytLsBBRWLsACwBAAAb/wDg4WTEAAAIAIQAABkwF1QAMAB8AlUAfHgG5HAMAwA2NBcAaDAYaDgQCAAktFC4dBAAWGw2EIBD8POwyxPzsEMQXOTEAL+727tY87jIwQFgAIVAhYCEDLwEvAi8DLwQvHC8dLx4vH08BTwJPA08ETxxPHU8eTx9fAV8CXwNfBF8cXx1fHl8fnwGfAp8DnwSfHJ8dnx6fH78BvwK/A78Evxy/Hb8evx8oXQFdAREzESMRMzI2NTQmIwEhIAQXFhIVFAIHBgQhIREjETMCUOvriez5+O399gGVAVUBTHhoZ2doef6w/rD+a66uBLL+v/78/rbq397oASNhdGX++Kep/vdldGECbQEE//8AvAAABfYHbRImAC8AABAHANYFNQF1//8AZv/jBmYHaxImADAAABAHANcFTgF1//8AZv/jBmYHaxImADAAABAHANUFTgF1//8AZv/jBmYHaxImADAAABAHANgFTgF1//8AZv/jBmYHbRImADAAABEHANYFZwF1ABC0DzMiFQcrQAVAIk8zAl0x//8AZv/jBmYHaxImADAAABEHANQFZgF1ACS0Dx4bFQcrQBmgG68egBuPHnAbfx5QG18eIBsvHgAbDx4MXTEAAQEAACkFtATbAAsAL0AcCggHBgQCAQAIBQMLCQwLCgkHBQQDAQgCAAgGDBDUPMwyFzkxABDUPMwyFzkwCQIHAQEnAQE3AQEFtP5OAbKo/k7+TqgBsv5OqAGyAbIEM/5O/lCoAbD+UKgBsAGyqP5OAbIAAwAt/7YGlgYfAAkAEwArAOhAPh0fGg0rLBMKCQAEAyAaDSkUAyomHhoDriYNrhqcJpgsKywqFBcQIB4jEwoJAAQGKRcQHQYfBi0jNxAtFyssEPzs/OzAEjkREjkSFzkROTkREjk5ETkxABDk9OwQ7hDAEMASOTkREjkSFzkRORESOTkwQHAALRcAGQoQLSoVJx0mIS8tORU3HTYhOSk/LUcdWRVWHFQhWShZKWoVZRlnHGUhaiVqKBkYGBckJx0pKTYdOClLFEYdRSBJKVoUXhVTHFYdViBUIVYiWyhqCWUTahRsFWEcZiBjIWsoeAmZCZgKqgkeXQFdARYWMzISNTQmJycmJiMiAhUUFhcBJiY1EAAhMhYXNxcHFhYVEAAhIiYnBycCXDSDU7HCDxBNM4JSsMIODv7qSkoBmQFnmvhmx3HJTUz+aP6Ymf9mynEBcz47AQTrRHUxkzo5/vzsQHEu/upk+pcBawGcS03Hc8dj/5r+lv5kT0/Lcf//ALz/4wXDB2sSJgA2AAAQBwDXBScBdf//ALz/4wXDB2sSJgA2AAAQBwDVBScBdf//ALz/4wXDB2sSJgA2AAARBwDYBUABdQAGsRYFEDwx//8AvP/jBcMHaxImADYAABEHANQFQAF1ACC0CRgVAQcrQBWgFa8YkBWfGHAVfxhgFW8YMBU/GApdMf///+wAAAXfB2sSJgA6AAARBwDVBM0BdQANQAlwCW8JXwkPCQRdMQAAAgC8AAAFiQXVAAwAFQCMQBgOrgANrgUDjQEVDwwGABItCQ0EABYCAxYQ/OwyMtTsETk5OTkxAC/k1OzU7DAAS7AJVEuwDFRbS7AOVFtLsBNUW0uwFFRbWL0AFv/AAAEAFgAWAEA4ETc4WUAsABcBAAEAAgADAAQwATACMAMwBFABUAJQA1AEoAGgAqADoASwAbACsAOwBBRdAV0BESERIREzIAQVFAQhAxEzMjY1NCYjAj3+fwGB/gEdATH+z/7j/tVwenpwAQL+/gXV/vz96+r9Arr+XW1jZW4AAAEArP/jBWgGFAAwAGpANC4oIg0HBQ4hBgAEKxefGBufFCufA6MUmC8iFyEYAyglDQ4eBgphJS4oYQZfHg0RLg0AEDEQ/OzU7PTsEN3uERI5ORESFzk5MQAv5P7uEP7V7hIXORc5MEANABcAGC8yTzJwMp8yBgFdEzQkISAEFRUGBhUUFhcXFhYVFAYjIiYnNRYWMzI2NTQmJycmJjU0NjcmJiMiBhURIawBDgERAQYBDJeQMV1FdGvl50GKSjhzNkhYN2JGWFSLkQFgW2Vm/poEWt7c4NpHCk5KJTk0JUCpdb28GRj0GxxIOS9ENycxh1p0njJVWW5t+7QA//8AWP/jBMUGZhImAEIAABAHAEEAugAA//8AWP/jBMUGZhImAEIAABAHAHQAugAA//8AWP/jBMUGZhImAEIAABAHAMEAugAA//8AWP/jBMUGORImAEIAABEHAMMAugAAAAi0Cz8wHwcrMf//AFj/4wTFBjESJgBCAAAQBwBoALoAAP//AFj/4wTFBxsSJgBCAAARBwDCALoAAAARQA2AJoAyTyZPMj8mPzIGXTEAAAMAWP/jCAAEewAGABEAPgDMQEI4PjYQHx4AB9I2ANgfJ8wm1CMNnzbPLSoSzD7LOwOfH9cYGxXKMCqYPwcQCgYALRggNhAKJgANHjcQDSAKDRIzOz8Q/MTs1Pw81OzEERI5ETk5EjkREjkxABDkMvQ8xOT8PPTsEMTm/jz07hDuEO4RORE5ERI5MEBOPhI+Ez9ATRJNE09AXhJeE19AbhJuE29Af0CNEo0TnRKdE5BArRKtE70SvRMWMj0wPkI9QD5SPVA+Yj1gPoM9gD6SPZA+pD2gPrI9sD4QXQFdATQmIyIGBwUiBhUUFjMyNjU1ATY2MzIWFzY2MyAAERUhFhYzMjY3EQYGIyIkJwYGIyImNTQkITM1NCYjIgYHBo93YGeAEP3hcHFbUWWK/V5332GW2UdNzHoBCQE9/LoOm41x7X1//36z/vdIZd+LwuIBDwEi04aOc8ZVAqpmfXVuskxKRE2RbSkCShwdTU9NT/7C/vZmfn5DRP7sMDFrZGtkxajFuBxVTy4uAP//AFj+bwQ1BHsSJgBEAAAQBwB4ALgAAP//AFj/4wUKBmYSJgBGAAAQBwBBANkAAP//AFj/4wUKBmYSJgBGAAAQBwB0ANkAAP//AFj/4wUKBmYSJgBGAAAQBwDBANkAAP//AFj/4wUKBjESJgBGAAARBwBoANkAAAAJQAVwHHAgAl0xAP///9UAAAISBmYSJgDAAAARBwBB/3cAAAAJQAVwBEAEAl0xAP//AKwAAAMZBmYSJgDAAAARBwB0/3cAAAAHQANwBAFdMQD////lAAAC1wZmEiYAwAAAEQcAwf9eAAAAC7QIIAEAABBJYzoxAP//ACMAAAKZBjESJgDAAAARBwBo/14AAAAZtAELBgAHK0uwEFFYuwALAEAABv/AODhZMQAAAgBY/+MFJwYUAA4AKAD1QFkmJygnJSQlKCgnIiMiHyAfISAgHyIhIAMfNSgPKBwdAh41Dw8oJSgnJiUiISAfCCMeAw8jA6EbCaEVmBsjoykPJyYDEgwgISMDGCglIh8EHgYMQhIGQhg7KRD87NTsETkXORIXORESFzkxABDsxPTsEO4SORI5Ehc5MEtTWAcQBe0XOQcQBe0XMgcQDskHEAjJBxAIyQcQDslZIgFLsA9US7AQVFtYvQApAEAAAQApACn/wDgRNzhZQDZmIQEvKjcfNiI/Kk8qbwRvBW8GbwdvCG8WbxdvGG8Zbxp/BH8FfwZ/B38IfxZ/F38Yfxl/GhldAF0BJiYjIgYVFBYzMjY1NCYTFhIVEAAhIAARNAAhMhYXJwUnJSchFyUXBQOYN2w0dX+CcnV8DaN1av67/t/+3v65AS0BCC5OJL7+iyUBM7wBYG8BeCP+xQLnGxuFeZSoq6EtXAGUiP7/lP7s/sgBOAEU5wEJDQ7bd4FhynRygWAA//8ArAAABRIGORImAE8AABAHAMMA8gAA//8AWP/jBScGZhImAFAAABAHAEEA1wAA//8AWP/jBScGZhImAFAAABAHAHQA1wAA//8AWP/jBScGZhImAFAAABEHAMEAvwAAAAaxHAwQPDH//wBY/+MFJwY5EiYAUAAAEQcAwwC+AAAACLQJMSIDBysx//8AWP/jBScGMRImAFAAABEHAGgAvgAAAAi0CR4bAwcrMQADANkAVgXbBK4AAwAHAAsAMLwABAEXAAYAAgEXQBEACqcGCKYMCXoFAXsIegQADBDUPOz8POwxABD0xPzU7BDuMAEhESERIREhBSEVIQLBATP+zQEz/s3+GAUC+v4Bi/7LBFj+y4HsAAMATv+iBSkEwQAJABMAKwC4QD4fHRoTCgkABAMUKSsNIBoDKiYeGg2hJgOhGsommCsrLBceICMQKhQXEwoJAAQGHSMQKRcGHxBCI0wGQhc7LBD87PzswBESORESORIXORE5ORESOTkREjkxAC/k9OwQ7hDAEMAREjkREjk5Ehc5ETk5MEBAOgA1CjsVNx01ITgpPy1JAEYKSxVHHUQhSClbFVYdVCFVKGkAaxVmHWUhZSgWNR06KUUdSilVHV4oaQplHW0oCV0BXQEmJiMiBhUUFhcXFhYzMjY1NCYnASYmNRAAITIWFzcXBxYWFRAAISImJwcnA1gdSy93fQcHSB9PMHV8Bwf9O0NEAUcBImqzS5NtjUZF/rv+32y2TZRwA0QcG6uhKUEbix4eq6ErQx395E7IewEUATgsLJ5llVDKfv7s/sgtLZte//8AoP/jBQYGZhImAFYAABEHAEEA8gAAAAdAA0AaAV0xAP//AKD/4wUGBmYSJgBWAAAQBwB0APIAAP//AKD/4wUGBmYSJgBWAAARBwDBANQAAAALtB4gEQEBEEljOjEA//8AoP/jBQYGMRImAFYAABEHAGgA1AAAAAi0ECAdAgcrMf//ABn+RgUSBmYSJgBaAAAQBwB0AJwAAAACAKz+VgVeBhQAEAAcADtAHRGhBdAIF6EA0A6YCMoB3gOjHRpCC0AUBAANAhAdEPzsMjL07DEAEOzk5PTk7BDm7jC0Tx5gHgIBXSURIREhETY2MzIAERAAIyImEyIGFRQWMzI2NTQmAhL+mgFmSrR1zwEK/vbPdbSkc3t7c3N5eaL9tAe+/ahiXf63/v3+/f63XQM3qZ+fqaigoKgA//8AGf5GBRIGMRImAFoAABAHAGgAnAAAAAEArAAAAhIEYAADAB63AN8CAQ0AEAQQ/OwxAC/sMEAJUAVgBXAFgAUEAV0TIREhrAFm/poEYPugAAABAIcE7gN5BmYABgA2QAsEBQLGAMUHBAIGBxDUzDkxABD07DI5MABLsAlUS7AOVFtYvQAH/8AAAQAHAAcAQDgRNzhZATMBIycHIwGH8gEAssfHsgZm/ojh4QACAOME4QMdBxsACwAXAEO9AAMBGAAVAR0ACQEYQAoPGAaDEjoAgwwYENTs/OwxABDU7PzsMABLsAlUS7AOVFtYvQAY/8AAAQAYABgAQDgRNzhZARQWMzI2NTQmIyIGBzQ2MzIWFRQGIyImAX1NNjdMTTY3TJqndnanp3Z2pwX+N0xNNjZNTTZ2p6d2dqenAAABAKQFGwNcBjkAHgDJQBQXERADFA0IAQADHAUZGBQNCgkFFLwBHAAcARsABQEcQA8NxR8RARAACBeAGQiACh8Q1OzU7BE5OTk5MQAQ9Oz87BI5ORESOTkREhc5ERIXOTAAS7AJVEuwDlRbWL0AH//AAAEAHwAfAEA4ETc4WUBUCQAJAQkCCQMMDAwNDA4MDwwQDBEMEgwTDBQMFQ8WDxcPGA8ZDxoJHhoAGgEaAhoDGgwaDRoOGw8bEBsRGxIbExsUGxUfFh8XHxgfGR8aGh4oFQsBXQFdAScmJyYjIgYVFSM0NjMyFhcXFhYzMjY1NTMUBiMiJgICNwQGLxkkJotnXSRJKT0WJQ8kKItnXSRDBVQlAgQfPjsIiJQbHisPEEA5CIiUGAABAG4BsAOSArIAAwATuQACARW0AKoEAQAvxjEAEPTsMBMhESFuAyT83AKy/v4AAQBuAbAHkgKyAAMAE7kAAgEVtACqBAEAL8wxABD07DATIREhbgck+NwCsv7+AAEA0wNYAosF1QAFABu5AAABFkAJA40GAwQAEQEGENz81MwxABD07DABIRETMwMCJ/6s49VkA1gBHQFg/qAAAQCBA1gCOQXVAAUAG7kAAwEWQAkAjQYDBAERAAYQ3OzUzDEAEPTsMBMhEQMjE+UBVOPVZAXV/uP+oAFgAAABAJP/BgJMAYMABQAbuQADARZACQCoBgMEAREABhDc7NTMMQAQ/OwwEyERAyMT+AFU5tNlAYP+4/6gAWAAAAEAgQNYAjkF1QAFAAABERMjAxEB1WTV4wXV/uP+oAFgAR0AAAIA0wNYBIUF1QAFAAsAK7oABgAAARZAEAkDjQwDBAARAQkKAQYRBwwQ3PzM1MwQ/tTOMQAQ9DzsMjABIRETMwMBIRETMwMEIf6s49Vk/gb+rOPVZANYARsBYv6e/uUBHQFg/qAAAAIAvANYBG8F1QAFAAsAK7oACQADARZAEAYAjQwJCgcRBgEDBAERAAwQ3OzUzBDc7tTOMQAQ9DzsMjABIREDIxMBIREDIxMBIQFU5NVlAfoBVOTVZQXV/uP+oAFgAR3+4f6iAV4AAAMAogAAB14BgwADAAcACwAjQBEIBACoCgYCAQIACQIIBQIEDBDc/NT81OwxAC88POwyMjABIREhASERIQEhESEF9gFo/pj6rAFo/pgCqgFo/pgBg/59AYP+fQGD/n0AAAH+aP/jAu4F8AADACtAEwA1AQIBAjUDAAMlAJgCnAQDAQQQ1MwxABDk5DBLU1gHEAXtBxAF7VkiByMBM7jgA6bgHQYNAAACADgCnAMuBd8AAwAPAAABMAMzAzAzETMVIxUjNSE1Ab/v7xL4iYnm/nkFHP69Agb9+puioqgAAAEAJwAABo0GFAAnAEZAEwAbCQ0WDikYFH8cBg0hRR8jVCgQ/Dzs7DL0PMzMzPw8zDEAQBEYHCChIRACnw0noxUHIbMaHi885DIy9DzsMhDsMjIwARUjIgcGFRUhNTQ3NjMhFSMiBwYVFSERIREhESERIREjETM1NDc2MwONxkweHgGaZmbWARLGTB4eATL+zv6a/mb+mrKyZmbWBhTrGxxETk63V1jrGxxETv8A/KADYPygA2ABAE63V1gAAgArAAAFQgYUAAMAGQBeQBMGGQkEDQANCwF/DwkNE0UVEVQaEPw87Owy9Dz8PMwROTkxAEATFgkCEg6hAt0KBZ8EAKMUCrMQDC885DL8POwQ7e4yEjk5MEAR8BvAG7AbgBuAG3AbYBtAGwgBXQEhESEDFSMiBhUVIREhESERIREjETM1NDYzA9kBaf6XSsZLOgL+/pf+a/6XsLDM1gYU/twBJOs3RE77oANg/KADYAEATrevAAABACcAAAVCBhQAFQBAQBEFAAgKAw0BfwwIDRBFEg5UFhD8POzsMvT8zBE5OTEAQBATCAQPC6EJBJ8AoxEJsw0CLzzkMvzsEO4yEjk5MAEhESERISIGFRUhESERIREjETM1NDYCewLH/pf+7kw8ARn+5/6asrLMBhT57AUpN0RO/wD8oANgAQBOt68AAAIAJwAACEAGFAAqAC4AVkAZDhkrDTAQFix/AB4JDRoUfx8GDSRFIiZULxD8POzsMvQ8/DzM9Dzs/DzMMQBAFRofI6Eu3SQQAp8rDSqjFQcksxgdIS88POQyMvQ8POwyEOzsMjIwARUjIgcGFRUhNTQ3NjMhFSMiBwYVFSERIREhESMhESERIREjETM1NDc2MyEhESEDjcZMHh4BmmZm1gESxksdHQL+/pf+awP+mv5m/pqysmZm1gRcAWn+lwYU6xscRE5Ot1dY6xscRE77oANg/KADYPygA2ABAE63V1j+3AABACcAAAhCBhQAKQBNQBcYEQ0rEA5/AB0JDRoWfx4GDSNFISVUKhD8POzsMvQ8/DzM9Oz8zDEAQBIaHiKhIxICnw0poxcHI7MQHCAvPDzkMjL0POwyEOwyMjABFSMiBwYVFSE1NDc2MyERIREhIgcGFRUhESERIREhESERIxEzNTQ3NjMDjcZMHh4BmmZm1gLH/pf+7kweHgEZ/uf+mv5m/pqysmZm1gYU6xscRE5Ot1dY+ewFKRscRE7/APygA2D8oANgAQBOt1dYAAAC/MUFAP87BfYAAwAHABxADQQA8QYCCAUSBAESAAgQ1PzU7DEAENQ87DIwATMVIyUzFSP8xevrAYvr6wX29vb2AAAB/W0E7v9OBfYAAwA4tQACBAEDBBDUxDEAENTEMABLsAxUWL0ABP/AAAEABAAEAEA4ETc4WUANDwAPAR8AHwEvAC8BBl0BIQEj/jMBG/7jxAX2/vgAAAH8pATu/1wF+AAjAMNACxQTFxAIAQADCRoQuwEcAAUAFwEcQBMhCSQUARMAGg0KCBsagB4IgAokENTs1OzAERI5Ejk5OTkxABDUPOzU7DISFzkREjk5MABLsAxUWL0AJP/AAAEAJAAkAEA4ETc4WUBcCQAJAQkCCQMLDwsQCxELEgsTCRQLFgwXDBgPGQ8aDxsPHA8dDx4PHwkjGgAaARoCGgMbDxsQGxEbEhsTGxQbFRsWGxcbGB8ZHxofGx8cHx0fHh8fGiMrBg4WDgJdAV0BJyYnJiMiBhUVIzQ2NTQ2MzIWFxcWFjMyNjUzFAYVFAYjIib+AjgDBy0cICiLAmtXJUonOxUnECUniwJrVyZGBR8jAgQaPDIGBRQFaoIZGCcODzw5BhQFaoEWAAH8sgTu/pMF9gADADi1AAEEAQMEENTEMQAQ1MQwAEuwDFRYvQAE/8AAAQAEAAQAQDgRNzhZQA0PAA8DHwAfAy8ALwMGXQETIwH9zcbE/uMF9v74AQgAAfyHBO7/eQX2AAYARUAJBAAFAgcEAgYHENTEOTEAENQ8xDkwAEuwDFRYvQAH/8AAAQAHAAcAQDgRNzhZQBMPAA8BDwQfAB8BHwQvAC8BLwQJXQEhEyMnByP9ZgE037LHx7IF9v74oaEAAAAAAAAHAFoAAwABBAkAAAEwAAAAAwABBAkAAQAWATAAAwABBAkAAgAIAUYAAwABBAkAAwAgAU4AAwABBAkABAAgAU4AAwABBAkABQAYAW4AAwABBAkABgAeAYYAQwBvAHAAeQByAGkAZwBoAHQAIAAoAGMAKQAgADIAMAAwADMAIABiAHkAIABCAGkAdABzAHQAcgBlAGEAbQAsACAASQBuAGMALgAgAEEAbABsACAAUgBpAGcAaAB0AHMAIABSAGUAcwBlAHIAdgBlAGQALgAKAEMAbwBwAHkAcgBpAGcAaAB0ACAAKABjACkAIAAyADAAMAA2ACAAYgB5ACAAVABhAHYAbQBqAG8AbgBnACAAQgBhAGgALgAgAEEAbABsACAAUgBpAGcAaAB0AHMAIABSAGUAcwBlAHIAdgBlAGQALgAKAEQAZQBqAGEAVgB1ACAAYwBoAGEAbgBnAGUAcwAgAGEAcgBlACAAaQBuACAAcAB1AGIAbABpAGMAIABkAG8AbQBhAGkAbgAKAEQAZQBqAGEAVgB1ACAAUwBhAG4AcwBCAG8AbABkAEQAZQBqAGEAVgB1ACAAUwBhAG4AcwAgAEIAbwBsAGQAVgBlAHIAcwBpAG8AbgAgADIALgAzADcARABlAGoAYQBWAHUAUwBhAG4AcwAtAEIAbwBsAGQAAAADAAAAAAAA/9gAWgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAgAIAAL//wADAAEAAAAMAAAAAAAAAAIAAwABAL8AAQDEAMwAAQDPANMAAgAAAAEAAAAKAC4APAACREZMVAAObGF0bgAYAAQAAAAA//8AAAAEAAAAAP//AAEAAAABa2VybgAIAAAAAQAAAAEABAACAAAAAQAIAAIJ0AAEAAAKSAtCACAAJwAAAAAAAAAAAAAAAAAAAAAAAAAA/tMAAP9r/6T/Wf7TAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACYAAAAmACYAAAAAAAAAAAAA/2H/wf91/6QAAP88AAAAAAAAAAAAAAAAAAAAAAAA/7cAAP+3AAAAAAAAAAAAAAAAAAAAAP9EAHL/RAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP+t/5AAAP+QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAALwAAAAAAAAAAAAAAAAAmAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABLAAAASwAAAAAAJgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP9rAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/9wAAAAA/rf/wf7T/5D/FQAAAAAAAAAAAAAAAAAAAAAAAAAA/4gAAP+tAAAAAP+t/30AAP+aAAAAAP+QAAAAAP+I/4j/rf+t/63/mgAm/q0AAAAAAAAAAAAAAAAAAAAAAAAAAAAA/9wAAAAAAAAAAP/TAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD/TgAAAAAAAP+kAAD/pAAAAAD/3AAAAAAAAAAAAAAAAP/cAAAAAP/cAAAAAP/cAAAAAP99AAD/yQAAAAD/3P/c/9z/3AAAACYAAAAAAAAAAAAAAAAAAAAAAAD/twAA/q3/t/7m/2EAAP7BAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP91AAD/twAAAAAAAAAAAAAAAP4pAAD+FQAA/9MAJv/TAAD/yQAAAAAAAAAAAAAAAP/JAAD/t/+3AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/oj/3P6IAAD/RAAAAAAAAAAAAAAAAAAAAAAAAAAA/8kAAAAAAAAAAAAAAAD/3AAAAAAAAAAmAAAAAP/J/8kAAAAAAAAAAAA5/mEAJgAAAAAAJgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACYAAAAmAAAAAAAAAAAAAAAA/6QAAAAAAAAAAP+QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP+kAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP+kAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/tz+0/7J/5D/YQAAAAAAAAAAAC8AAAAAAAAAAAAA/vj+8P7wAAAAAP7w/x/+8P8fAAD/H/8NAAAAAP9c/zz/LP9A/2H/PQAA/vgAAAAAAAAAAAAAAAD/wQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/vj/a/74/6T/dQAAAAD/3AAAAAAAAAAAAAAAAAAA/5AAAP+Q/9wAAP+QAAAAAP+3AAAAAAAAAAD/3P+Q/5D/kP+Q/5D/twAA/x8AAAAA/1n/pP9Z/8H/pAAAAAAAAAAAAAAAAAAAAAAAAAAA/7cAAP+3AAAAAP+3/9wAAAAAAAAAAAAAAAAAAP+3/7f/t/+3/7cAAAAAAAAAAAAAAAD/WQAAAAAAAP+3AAD/twAAAAAAAAAAAAAAAAAAAAAAAP/JAAAAAAAAAAAAAAAAAAAAAAAAAAD/twAAAAD/yQAAAAAAAAAAACYAAAAA/q3+0/6t/07/PP+3AAD/twAAAAAAAAAAAAAAAAAA/0QAAP9EAAAAAP9EAAAAAP9rAAAAAAAAAAD/3P9E/0T/RP9E/0T/awAA/ogAAAAAAAD/3AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP/BAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/5D/3P+QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACNAAAAVgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP/JAAAAAP/JAAAAAAAAAAAAAAAAAAAAAAAAAAD/yf/J/9MAAAAAAAAAAAAA/tMAAP7cAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABWAAAAJgAA/1kAAP9ZAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/30AAP99AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/2EAAP9EAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/9MAJv/TAAD/3AAAAAAAAAAAAAAAAP/cAAD/t//cAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD/FQAA/6QAAAAAAAAAAAAmAAAAAABLAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/vgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/mEAAP7m/ykAAP6aAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD++AAA/6QAAAAAAAAAAAAAAAAAAAAmAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/tMAAAAAAAAAAAAAAAAAAAAAAAAAAAABADoADgAiACMAJAAlACcAKAAsAC0AMAAxADIAMwA0ADUANgA3ADgAOQA6ADsAQgBHAEwAUwBXAFgAWgCAAIEAggCDAIQAhgCHAJAAkgCTAJQAlQCWAJgAmQCaAJsAnACdAKAAoQCiAKMApAClAL0AvwDGAMgAygACACkAIgAiAAEAIwAjAAIAJAAkAAMAJQAlAAQAJwAnAAUAKAAoAAYALAAsAAcALQAtAAgAMAAwAAkAMQAxAAoAMgAyAAsAMwAzAAwANAA0AA0ANQA1AA4ANgA2AA8ANwA3ABAAOAA4ABEAOQA5ABIAOgA6ABMAOwA7ABQAQgBCABUARwBHABYATABMABcAUwBTABgAVwBXABkAWABYABoAWgBaABsAgACEAAEAhgCGABQAhwCHAAMAkACQAAQAkgCWAAkAmACYABwAmQCcAA8AnQCdABMAoAClABUAvQC9ABsAvwC/ABsAxgDGAB0AyADIAB4AygDKAB8AAgA2AA0ADQABAA4ADgACAA8ADwADABsAHAAEACIAIgAFACQAJAAGACsAKwAHADAAMAAIADQANAAJADUANQAKADYANgALADcANwAMADgAOAANADkAOQAOADoAOgAPAEIAQgAQAEQARAARAEYARgASAEoASgATAE0ATQAUAFAAUAAVAFMAUwAWAFQAVAAXAFYAVgAYAFcAVwAZAFgAWAAaAFoAWgAbAIAAhAAFAIYAhgAcAIcAhwAGAJIAlgAIAJgAmAAdAJkAnAALAJ0AnQAPAKAAoAAeAKEAoQAQAKIApQAeAKYApgAfAKcApwARAKgAqAAgAKkAqQASAKoAqwAgALIAsgAhALMAswAVALQAtgAhALgAuAAiALkAuQAjALoAugAYALsAvAAjAL0AvQAbAL8AvwAbAMcAxwAkAMgAyAAlAMsAywAmAAAAAQAAAAoAngCsABRERkxUAHphcmFiAJBhcm1uAJBicmFpAJBjYW5zAJBjaGVyAJBjeXJsAJBnZW9yAJBncmVrAJBoYW5pAJBoZWJyAJBrYW5hAJBsYW8gAJBsYXRuAIRtYXRoAJBua28gAJBvZ2FtAJBydW5yAJB0Zm5nAJB0aGFpAJAABAAAAAD//wAAAAQAAAAA//8AAQAAAAAAAAABbGlnYQAIAAAAAQAAAAEABAAEAAAAAQAIAAEANgABAAgABQAMABQAHAAiACgA0wADAEcATQDSAAMARwBKANEAAgBNANAAAgBKAM8AAgBHAAEAAQBH'}
_KIN_SRC_B64 = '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'

# ---- 0.9.46: poster brutalista Anton 4x padrao de TODAS as musicas
# ---- 0.9.45: _anim_ahead 5 versos a frente, 3 workers, foco estavel
# ---- 0.9.44: kin_render poster brutalista + icones solidos (Anton 4x, sem shear)
# ---- 0.9.41: kin_render do kin-pack ESTENDIDO (REGRA ZERO: a fonte ----
# embutida kinetic-clean da 0.9.37-0.9.40 estava errada e saiu). Perfil
# As It Was auto (titulo/artista), intro indice -1 (casal, coracao racha,
# afastam), motivos telefone/sentado no chao/gravidade/mao/carrossel-
# globo/sino/casal afastando/relogio/lua hachurada/predios, paleta por
# musica (As It Was ciano/preto). Servidor desenha KIN1 160x120, placa
# amplia 2x e toca. Codigo e fontes (OFL) embutidos p/ continuar um
# app.py so no Render. Requer pillow+numpy; sem eles, _KIN=None e o
# quadro volta ao comportamento antigo (sem anim, paleta padrao).
# Sync/lead intocados: lead -800, teto de idade 800ms (0.9.40).
_KIN = None
try:
    import importlib.util as _ilu
    _kin_dir = Path(tempfile.gettempdir()) / "ivazildo_kin"
    (_kin_dir / "fonts").mkdir(parents=True, exist_ok=True)
    for _fn, _fb in _KIN_FONTS.items():
        _fp = _kin_dir / "fonts" / _fn
        if not _fp.exists():
            _fp.write_bytes(base64.b64decode(_fb))
    _kin_src = _kin_dir / "kin_render.py"
    _kin_src.write_bytes(__import__("zlib").decompress(base64.b64decode(_KIN_SRC_B64)))
    _spec = _ilu.spec_from_file_location("kin_render", _kin_src)
    _KIN = _ilu.module_from_spec(_spec); _spec.loader.exec_module(_KIN)
    log.info("kin_render 0.9.79 carregado (fluidez: 14/8fps, pacote teto 46KB, congela 1,5s; lead -100 mantido)")
except Exception as _exc:  # noqa: BLE001
    log.warning("kin_render indisponivel (fallback sem anim): %s", _exc)
    _KIN = None

_ANIM_CACHE: dict[str, dict[str, Any]] = {}
_ANIM_LOCK = threading.Lock()

def _anim_setup(track_id: str, lines: list, title: str = '', artist: str = '') -> None:
    # 0.9.46: toda faixa gera KIN1 ja no setup; sem letra sincronizada
    # ainda sai a intro poster (indice -1) em vez de 404/fallback.
    if _KIN is None or not track_id:
        return
    lines = lines or []
    with _ANIM_LOCK:
        cur = _ANIM_CACHE.get(track_id)
        if cur and cur.get("lines") is lines and cur.get("title") == title \
                and cur.get("artist") == artist:
            return
        try:
            pack = _KIN.style_pack(track_id, title, artist)
            plan = _KIN.direct([(int(m), str(t)) for m, t in lines], pack)
        except Exception as exc:  # noqa: BLE001
            log.warning("kin direct falhou: %s", exc); return
        _ANIM_CACHE.clear()
        _ANIM_CACHE[track_id] = {"lines": lines, "pack": pack, "plan": plan,
                                 "bins": {}, "rendering": set(),
                                 "title": title, "artist": artist}
    _anim_ahead(track_id, -1)  # intro (-1) renderiza ja, antes do 1o verso

def _anim_render(track_id: str, i: int) -> bytes | None:
    with _ANIM_LOCK:
        entry = _ANIM_CACHE.get(track_id)
        if not entry or i < -1 or i >= len(entry["lines"]):
            return None
        if i in entry["bins"]:
            return entry["bins"][i]
        if i in entry["rendering"]:
            return None
        entry["rendering"].add(i)
        lines, pack, plan = entry["lines"], entry["pack"], entry["plan"]
        title, artist = entry.get("title", ""), entry.get("artist", "")
    try:
        tup = [(int(m), str(t)) for m, t in lines]
        frames = (_KIN.intro_frames(title, artist, pack, tup) if i == -1
                  else _KIN.verse_frames(tup, i, plan, pack))
        data = _KIN.encode_verse(frames, fps=_KIN.fps_for_index(tup, i, plan))
    except Exception as exc:  # noqa: BLE001
        log.warning("kin render verso %s falhou: %s", i, exc); data = None
    with _ANIM_LOCK:
        entry = _ANIM_CACHE.get(track_id)
        if entry:
            entry["rendering"].discard(i)
            if data:
                entry["bins"][i] = data
    return data

# 0.9.45: janela prioritaria = verso atual + 5 seguintes sempre prontos
# antes de o verso chegar (sem .bin pronto a placa recebe 404 e cai no
# fallback). Bonus atual+6..+8 cobre a fila ja enviada a placa, mas so
# depois da janela de 5. /anim nunca renderiza inline (era o travamento:
# handler renderizava por segundos e a placa desistia).
_ANIM_AHEAD_VERSES = 5
_ANIM_AHEAD_EXTRA = 3
_ANIM_AHEAD_WORKERS = 3
_ANIM_AHEAD_STATE: dict[str, Any] = {
    "focus": None, "pending": set(), "urgent": set(), "inflight": set(),
    "workers": 0}


def _anim_ahead_rank(item: tuple[str, int]) -> tuple:
    """Prioridade do pendente; chamar com _ANIM_LOCK adquirido."""
    tid, i = item
    focus = _ANIM_AHEAD_STATE["focus"]
    if not focus or tid != focus[0]:
        return (9, 0.0, i)
    f = focus[1]
    if i == f:
        return (0, 0.0, i)
    if i == f + 1:
        return (0, 0.5, i)  # 0.9.77: proximo verso logo apos o atual
    if i == -1:
        return (0, 0.0, i)  # intro sempre primeiro
    if i > f:
        d = i - f
        if d <= _ANIM_AHEAD_VERSES:
            return (1, float(d), i)
        if item in _ANIM_AHEAD_STATE["urgent"]:
            return (2, float(d), i)
        return (3, float(d), i)
    if item in _ANIM_AHEAD_STATE["urgent"]:
        return (1, 0.5 + (f - i) / 100.0, i)  # placa alcancando atraso
    return (7, float(f - i), i)


def _anim_ahead_prune() -> None:
    """Descarta pendente inutil; chamar com _ANIM_LOCK adquirido."""
    focus = _ANIM_AHEAD_STATE["focus"]
    keep = set()
    for tid, i in _ANIM_AHEAD_STATE["pending"]:
        entry = _ANIM_CACHE.get(tid)
        if not entry or i < -1 or i >= len(entry["lines"]):
            continue
        if i in entry["bins"] or i in entry["rendering"]:
            continue
        if (tid, i) in _ANIM_AHEAD_STATE["inflight"]:
            continue
        if focus and tid == focus[0] and (tid, i) not in _ANIM_AHEAD_STATE["urgent"]:
            if i < focus[1] and i != -1:
                continue  # verso ja passou (intro nunca poda)
            if i > focus[1] + _ANIM_AHEAD_VERSES + _ANIM_AHEAD_EXTRA:
                continue
        keep.add((tid, i))
    _ANIM_AHEAD_STATE["pending"] = keep
    _ANIM_AHEAD_STATE["urgent"] &= keep


def _anim_ahead_worker() -> None:
    while True:
        with _ANIM_LOCK:
            _anim_ahead_prune()
            if not _ANIM_AHEAD_STATE["pending"]:
                _ANIM_AHEAD_STATE["workers"] -= 1
                return
            item = min(_ANIM_AHEAD_STATE["pending"], key=_anim_ahead_rank)
            _ANIM_AHEAD_STATE["pending"].discard(item)
            _ANIM_AHEAD_STATE["urgent"].discard(item)
            _ANIM_AHEAD_STATE["inflight"].add(item)
        try:
            _anim_render(item[0], item[1])
        finally:
            with _ANIM_LOCK:
                _ANIM_AHEAD_STATE["inflight"].discard(item)


def _anim_ahead(track_id: str, idx: int | None = None,
                urgent: int | None = None) -> None:
    """Pre-renderiza atual + 5 versos (bonus +6..+8) em 3 workers.

    idx (quadro do Spotify/setup) move o foco; urgent (pedido da placa em
    /anim que deu 404) so marca aquele verso, sem deslocar o foco -- era
    esse deslocamento que fazia os versos proximos ficarem sem .bin.
    """
    if _KIN is None or not track_id:
        return
    if idx is not None and idx < -1:
        return
    spawn = 0
    with _ANIM_LOCK:
        entry = _ANIM_CACHE.get(track_id)
        if not entry:
            return
        if idx is not None:
            _ANIM_AHEAD_STATE["focus"] = (track_id, idx)
        elif not _ANIM_AHEAD_STATE["focus"] or \
                _ANIM_AHEAD_STATE["focus"][0] != track_id:
            if urgent is None:
                return
            _ANIM_AHEAD_STATE["focus"] = (track_id, urgent)
        focus = _ANIM_AHEAD_STATE["focus"]
        n = len(entry["lines"])
        if focus[0] == track_id:
            f = focus[1]
            window = [-1] + list(range(
                f, f + _ANIM_AHEAD_VERSES + _ANIM_AHEAD_EXTRA + 1))
            for j in window:
                if (j == -1 or 0 <= j < n) and j not in entry["bins"] \
                        and j not in entry["rendering"] \
                        and (track_id, j) not in _ANIM_AHEAD_STATE["inflight"]:
                    _ANIM_AHEAD_STATE["pending"].add((track_id, j))
        if urgent is not None and (urgent == -1 or 0 <= urgent < n) \
                and urgent not in entry["bins"] \
                and urgent not in entry["rendering"] \
                and (track_id, urgent) not in _ANIM_AHEAD_STATE["inflight"]:
            _ANIM_AHEAD_STATE["pending"].add((track_id, urgent))
            _ANIM_AHEAD_STATE["urgent"].add((track_id, urgent))
        _anim_ahead_prune()
        want_workers = min(_ANIM_AHEAD_WORKERS,
                           len(_ANIM_AHEAD_STATE["pending"]))
        spawn = max(0, want_workers - _ANIM_AHEAD_STATE["workers"])
        _ANIM_AHEAD_STATE["workers"] += spawn
    for k in range(spawn):
        threading.Thread(target=_anim_ahead_worker, daemon=True,
                         name=f"kin-render-{k}").start()


def _anim_ahead_status() -> dict[str, Any]:
    """Diagnostico p/ status: janela atual+5 pronta sem olhar log."""
    with _ANIM_LOCK:
        focus = _ANIM_AHEAD_STATE["focus"]
        pending = sorted(i for _tid, i in _ANIM_AHEAD_STATE["pending"])
        workers = _ANIM_AHEAD_STATE["workers"]
        ready = window = 0
        if focus:
            entry = _ANIM_CACHE.get(focus[0])
            if entry:
                n = len(entry["lines"])
                idxs = [j for j in range(focus[1],
                                         focus[1] + _ANIM_AHEAD_VERSES + 1)
                        if j == -1 or 0 <= j < n]
                window = len(idxs)
                ready = sum(1 for j in idxs if j in entry["bins"])
        return {"verses": _ANIM_AHEAD_VERSES, "focus": focus[1] if focus else None,
                "ready": ready, "window": window,
                "pending": pending, "workers": workers}

def _anim_cached(track_id: str, i: int) -> bytes | None:
    with _ANIM_LOCK:
        entry = _ANIM_CACHE.get(track_id)
        return entry["bins"].get(i) if entry else None

def _anim_field(track_id: str, lines: list, i: int) -> dict[str, Any] | None:
    """anim/next_anim/intro_anim e queue[].anim: index (-1=intro), start_ms
    na base de progress_ms/queue, frames do .bin e fps. None sem pillow."""
    if _KIN is None or i < -1 or i >= len(lines):
        return None
    with _ANIM_LOCK:
        entry = _ANIM_CACHE.get(track_id)
        plan = entry["plan"] if entry and entry.get("lines") is lines else None
    try:
        if i == -1 or (plan is not None and i < len(plan)):
            frames = _KIN.frame_count([(int(m), str(t)) for m, t in lines], i, plan or [])
        else:  # plano ainda nao montado: estima pela duracao do verso
            end = int(lines[i + 1][0]) if i + 1 < len(lines) else int(lines[i][0]) + 3000
            span = max(500, min(end - int(lines[i][0]), _KIN.MAX_ANIM_MS))
            frames = len(range(0, span, int(1000 / _KIN.FPS)))
    except Exception:  # noqa: BLE001 - animacao nunca derruba o quadro
        return None
    return {"url": f"/anim/{urllib.parse.quote(track_id, safe='')}/{i}.bin",
            "index": i, "start_ms": 0 if i == -1 else int(lines[i][0]),
            "frames": int(frames),
            "fps": _KIN.fps_for_index(lines, i, plan or [])}


def _anim_palette(track_id: str, title: str = "", artist: str = "") -> dict[str, str]:
    """0.9.77: paleta OLED azul (fundo preto, nunca azul) p/ TODAS as musicas (preto + ciano)."""
    return {"bg": "#000000", "ink": "#00E5EE"}

INTRO_HOLD_MS = 2000  # 0.9.77: titulo/artista passa por ~2s


def _intro_until_ms(intro_key: str, progress: int,
                    first_start_ms: int) -> int:
    """Janela da intro (titulo/artista) desta faixa.

    Troca de faixa (ou replay p/ o comeco) arma a intro ate
    max(1o verso, agora+2s): mesmo se o 1o verso comeca em 0s
    ou a placa detecta a faixa ja tocando, o nome da musica e
    do cantor passa antes da letra. Seek p/ frente nao arma."""
    last = int(_SPOTIFY.get("last_progress_ms") or 0)
    replay = progress <= 6000 and last - progress > 10000
    if intro_key != _SPOTIFY.get("intro_key") or replay:
        _SPOTIFY["intro_key"] = intro_key
        _SPOTIFY["intro_until_ms"] = max(
            int(first_start_ms or 0), int(progress) + INTRO_HOLD_MS)
    _SPOTIFY["last_progress_ms"] = int(progress)
    return int(_SPOTIFY.get("intro_until_ms") or 0)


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
        _anim_setup(track_id, lines, str(state.get('title') or ''), str(state.get('artist') or ''))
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
    # 0.9.77: intro garantida. Sem isto, 1o verso cedo (ou faixa
    # detectada ja tocando) fazia titulo/artista nunca passar:
    # a fila ja trazia verso vencido e a placa mostrava a letra.
    intro_key = track_id or f"{state['title']}|{state.get('artist')}"
    first_start = int(lines[0][0]) if lines else 0
    intro_until = _intro_until_ms(intro_key, progress, first_start)
    forced_intro = progress < intro_until and idx >= 0
    real_idx = idx
    if forced_intro:
        idx = -1
    previous = lines[idx - 1][1] if idx > 0 else ""
    current = lines[idx][1] if idx >= 0 else ""
    nxt = lines[idx + 1][1] if idx + 1 < len(lines) else ""
    # v0.8.6: ms ate o proximo verso (no relogio ja compensado).
    # O firmware conta esse tempo localmente e troca a linha na
    # hora certa, em vez de esperar o poll seguinte (era o atraso
    # de ~3s na troca de verso). 0 = sem proximo verso conhecido.
    next_in_ms = (max(0, int(lines[idx + 1][0]) - progress)
                  if idx + 1 < len(lines) else 0)
    if forced_intro:
        next_in_ms = max(0, intro_until - progress)
    _anim_ahead(track_id, idx)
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
    q_lo = max(0, idx - 6) if not forced_intro else len(lines)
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
            "kin": _kin_item(qi),
            "anim": _anim_field(track_id, lines, qi)})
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
            "kin": _kin_item(idx),
            "next_kin": _kin_item(real_idx if forced_intro else idx + 1,
                                  short=True),
            "anim": _anim_field(track_id, lines, idx),
            "next_anim": (None if forced_intro else
                          _anim_field(track_id, lines, idx + 1)),
            "intro_anim": _anim_field(track_id, lines, -1),
            "palette": _anim_palette(track_id, str(state["title"]),
                                     str(state.get("artist") or ""))}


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
            "progress_age_raw_ms": _SPOTIFY.get("progress_age_raw_ms"),
            "story_theme": _SPOTIFY.get("story_theme"),
            "kin_signature": (_SPOTIFY.get("kin_pack") or {}).get("signature"),
            "kin_render": _KIN is not None,
            "anim_profile": next((e["pack"].get("profile")
                                  for e in _ANIM_CACHE.values()), None),
            "anim_palette": next((e["pack"].get("palette")
                                  for e in _ANIM_CACHE.values()), None),
            "anim_cached": sum(len(e["bins"]) for e in _ANIM_CACHE.values()),
            "anim_ahead": _anim_ahead_status(),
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
        if parsed.path.startswith("/anim/"):
            self._anim(parsed.path[len("/anim/"):])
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



    def _anim(self, rest: str) -> None:
        # 0.9.45: quadros kin_render do servidor (KIN1 160x120, placa amplia
        # 2x), so cache; i=-1 e a intro (/anim/<track>/-1.bin).
        try:
            track_q, file_q = rest.rsplit("/", 1)
            track_id = urllib.parse.unquote(track_q)
            i = int(file_q.removesuffix(".bin"))
        except Exception:  # noqa: BLE001
            self.send_response(404); self.send_header("Content-Length","0"); self.send_header("Connection","keep-alive"); self.end_headers(); return
        data = _anim_cached(track_id, i)
        if not data:
            # 0.9.77: espera o worker (ate 900ms) e, se ninguem
            # estiver renderizando, renderiza aqui mesmo -- 404
            # fazia a placa segurar a letra passada congelada.
            _anim_ahead(track_id, urgent=i)
            deadline = time.time() + 0.9
            while not data and time.time() < deadline:
                time.sleep(0.05)
                data = _anim_cached(track_id, i)
            if not data:
                data = _anim_render(track_id, i)
        if not data:
            self.send_response(404)
            self.send_header("Content-Length", "0")
            self.send_header("Connection", "keep-alive")
            self.send_header("Retry-After", "1")
            self.end_headers(); return
        self.send_response(200)
        self.send_header("Content-Type", "application/octet-stream")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "public, max-age=3600")
        self.send_header("Connection", "keep-alive")
        self.end_headers()
        self.wfile.write(data)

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
