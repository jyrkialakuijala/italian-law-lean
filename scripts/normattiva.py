"""Reading Normattiva's bulk JSON: acts, articles in force, plain text. Used by the other scripts."""
import base64
import json
import re
import zipfile
from pathlib import Path
from typing import Iterator, NamedTuple

ROOT = Path(__file__).resolve().parent.parent
BULK = ROOT / ".cache" / "bulk"
OPEN_END = "99999999"


class Article(NamedTuple):
    label: str      # as Normattiva numbers it: "1284", "2-bis", "CODICE CIVILE-art. 1284"
    heading: str
    text: str
    start: str      # start of this version, YYYY-MM-DD, or ""
    end: str        # last day of this version, "" while open


def decode(raw: bytes) -> dict:
    """Some members of the archives are base64 of the JSON, and some are padded with zero bytes to 1 MiB."""
    raw = raw.rstrip(b"\0")
    try:
        return json.loads(raw)
    except ValueError:
        return json.loads(base64.b64decode(raw))


def clean(text: str) -> str:
    """One line, single spaces. The «((…))» that mark the latest amendment are kept as in the source."""
    return re.sub(r"\s+", " ", text or "").strip()


def day(value: str | None) -> str:
    if not value or value == OPEN_END:
        return ""
    v = value.replace("-", "")
    return f"{v[:4]}-{v[4:6]}-{v[6:8]}"


def articles(act: dict) -> list[Article]:
    out: list[Article] = []

    def walk(node: dict) -> None:
        if node.get("nomeNir"):
            versions = node.get("dataVigoreVersione") or [{}]
            v = versions[-1]
            out.append(Article(clean(node.get("numNir")), clean(node.get("rubricaNir")),
                               clean(node.get("testo")), day(v.get("inizioVigore")), day(v.get("fineVigore"))))
        for child in node.get("elementi") or []:
            walk(child)

    for part in ("articolato", "annessi"):
        for node in (act.get(part) or {}).get("elementi") or []:
            walk(node)
    return out


def members() -> Iterator[tuple[Path, str]]:
    for path in sorted(BULK.glob("*.zip")):
        with zipfile.ZipFile(path) as z:
            for name in z.namelist():
                if name.endswith(".json"):
                    yield path, name


def code_of(name: str) -> str:
    """Codice redazionale, the key of an act within Normattiva, from an archive member's name:
    'LEGGE_19900807_241/1990-08-18_090G0294_VIGENZA_2026-01-01_V0.json' -> '090G0294'."""
    return name.rsplit("/", 1)[-1].split("_")[1]
