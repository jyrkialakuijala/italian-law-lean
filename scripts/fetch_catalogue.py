#!/usr/bin/env python3
"""Fetch the metadata of every act in Normattiva, one request per year and class.

Uses the documented open-data search endpoint (ricerca/avanzata). Writes the raw answers to
.cache/catalogue/YEAR_CLASS.json and checks each against the count the server states, so that a
truncated answer cannot pass for a complete one. Resumable: finished files are kept unless --force.
"""
import argparse
import json
import sys
import time
import urllib.request
from pathlib import Path

URL = "https://api.normattiva.it/t/normattiva.api/bff-opendata/v1/api/v1/ricerca/avanzata"
# A generic client name on purpose: requests carry no detail of this project.
HEADERS = {"User-Agent": "statute-fetcher/1.0", "Content-Type": "application/json"}
ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / ".cache" / "catalogue"
PAGE = 5000


def query(body: dict) -> dict:
    data = json.dumps(body).encode()
    for attempt in range(5):
        try:
            req = urllib.request.Request(URL, data=data, headers=HEADERS)
            with urllib.request.urlopen(req, timeout=120) as resp:
                answer = json.load(resp)
            if "listaAtti" not in answer:
                raise ValueError(str(answer)[:200])
            return answer
        except Exception as e:  # noqa: BLE001 - retried, then raised
            if attempt == 4:
                raise
            print(f"  retry {attempt + 1}: {e}", file=sys.stderr, flush=True)
            time.sleep(5 * 2**attempt)
    raise AssertionError


def fetch(year: int, cls: str) -> list[dict]:
    acts, page = [], 1
    while True:
        answer = query({"orderType": "vecchio", "annoProvvedimento": year, "classeProvvedimento": cls,
                        "paginazione": {"paginaCorrente": page, "numeroElementiPerPagina": PAGE}})
        acts += answer["listaAtti"]
        total = answer["numeroAttiTrovati"]
        if len(acts) >= total or not answer["listaAtti"]:
            break
        page += 1
        time.sleep(0.5)
    if len(acts) != total:
        raise ValueError(f"{year}/{cls}: got {len(acts)} of {total}")
    return acts


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--force", action="store_true")
    args = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    first = query({"orderType": "vecchio", "paginazione": {"paginaCorrente": 1, "numeroElementiPerPagina": 1}})
    years = sorted(int(f["codice"]) for f in first["facetMap"]["anno_provvedimento"])
    stated = first["numeroAttiTrovati"]
    print(f"{stated} acts in {len(years)} years", flush=True)
    jobs = [(y, c) for y in years for c in ("1", "2", "3")]
    start = last = time.time()
    total = 0
    for i, (year, cls) in enumerate(jobs, 1):
        path = OUT / f"{year}_{cls}.json"
        if path.exists() and not args.force:
            total += len(json.loads(path.read_text()))
            continue
        acts = fetch(year, cls)
        tmp = path.with_suffix(".tmp")
        tmp.write_text(json.dumps(acts, ensure_ascii=False))
        tmp.rename(path)
        total += len(acts)
        time.sleep(0.5)
        if time.time() - last > 60 or i == len(jobs):
            last = time.time()
            spent = last - start
            print(f"{i}/{len(jobs)} requests, {total} acts, {spent:.0f} s, about "
                  f"{spent / i * (len(jobs) - i):.0f} s left", flush=True)
    print(f"done: {total} acts of {stated}" + ("" if total == stated else "  MISMATCH"), flush=True)
    sys.exit(0 if total == stated else 1)


if __name__ == "__main__":
    main()
