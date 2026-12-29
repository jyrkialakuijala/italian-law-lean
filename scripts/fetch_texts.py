#!/usr/bin/env python3
"""Fetch the consolidated texts of Normattiva in bulk (JSON, "vigente") into .cache/bulk/.

Two documented ways, both without an account or an e-mail address:
  * ready-made collections (collection-preconfezionata), one zip each;
  * asynchronous exports (nuova-ricerca, conferma-ricerca, check-status) for the act types that no
    collection covers, such as the ordinary laws, by type and range of years.
Resumable: a zip that exists and opens is kept.
"""
import argparse
import http.client
import json
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from pathlib import Path

API = "https://api.normattiva.it/t/normattiva.api/bff-opendata/v1/api/v1"
UA = {"User-Agent": "statute-fetcher/1.0"}
ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / ".cache" / "bulk"
COLLECTIONS = [
    "Codici", "Leggi costituzionali", "Testi Unici", "Decreti Legislativi",
    "Leggi finanziarie e di bilancio", "DL e leggi di conversione", "Regolamenti governativi",
    "Regolamenti ministeriali", "DPCM", "Regi decreti legislativi",
    "Decreti legislativi luogotenenziali", "Leggi di ratifica", "DPR", "Regi decreti",
]


def request(path: str, body: dict | None = None, method: str = "GET"):
    data = json.dumps(body).encode() if body is not None else None
    headers = dict(UA)
    if data:
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(path if path.startswith("http") else API + path, data=data,
                                 headers=headers, method=method)
    return urllib.request.urlopen(req, timeout=600)


def good(path: Path) -> bool:
    return path.exists() and zipfile.is_zipfile(path)


def save(url: str, path: Path) -> int:
    tmp = path.with_suffix(".part")
    with request(url) as r, tmp.open("wb") as f:
        while block := r.read(1 << 20):
            f.write(block)
    if not zipfile.is_zipfile(tmp):
        raise ValueError(f"not a zip: {tmp.read_bytes()[:200]!r}")
    tmp.rename(path)
    return path.stat().st_size


def collections() -> None:
    for i, name in enumerate(COLLECTIONS, 1):
        path = OUT / (name.replace(" ", "_") + ".zip")
        if good(path):
            continue
        q = urllib.parse.urlencode({"nome": name, "formato": "JSON", "formatoRichiesta": "V"})
        t = time.time()
        size = save(f"{API}/collections/download/collection-preconfezionata?{q}", path)
        print(f"collection {i}/{len(COLLECTIONS)} {name}: {size / 1e6:.1f} MB, {time.time() - t:.0f} s", flush=True)
        time.sleep(1)


def export(kind: str, start: int, end: int) -> str:
    """Submit one export and confirm it; returns its token."""
    params = {"filtriMap": {"codice_tipo_provvedimento": kind}, "titoloContainsType": "ALL_WORDS",
              "testoContainsType": "ALL_WORDS", "limitaAnniVigenza": False}
    if end:  # 0:0 asks for all years, also for acts without a date (the Constitution)
        params |= {"dataInizioEmanazione": f"{start}-01-01", "dataFineEmanazione": f"{end}-12-31"}
    # richiestaExport is missing from the PDF specification but sent by the portal itself: without it the
    # export holds the texts as first published, not the ones in force.
    body = {"formato": "JSON", "richiestaExport": "V", "tipoRicerca": "A", "modalita": "C",
            "dataVigenza": time.strftime("%Y-%m-%d"), "parametriRicerca": params}
    with request("/ricerca-asincrona/nuova-ricerca", body, "POST") as r:
        token = r.read().decode().strip().strip('"')
    time.sleep(1)
    request("/ricerca-asincrona/conferma-ricerca", {"token": token}, "PUT").read()
    return token


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a):  # the finished export answers 303; we read its header ourselves
        return None


def status(token: str) -> tuple[dict, str | None]:
    opener = urllib.request.build_opener(NoRedirect)
    req = urllib.request.Request(f"{API}/ricerca-asincrona/check-status/{token}", headers=UA)
    try:
        r = opener.open(req, timeout=60)
    except urllib.error.HTTPError as e:
        if e.code != 303:
            raise
        r = e
    text = r.read().decode() or "{}"
    try:
        state = json.loads(text)
    except ValueError:
        state = {}
    return state, r.headers.get("x-ipzs-location") or r.headers.get("location")


def expected(kind: str, start: int, end: int) -> int:
    """Acts of this type and these years in the catalogue (scripts/fetch_catalogue.py)."""
    names = {"PLE": "LEGGE", "PRL": "REGIO DECRETO-LEGGE", "PLU": "DECRETO LUOGOTENENZIALE",
             "PDL": "DECRETO-LEGGE", "COS": "COSTITUZIONE",
             "DCS": "DECRETO LEGISLATIVO DEL CAPO PROVVISORIO DELLO STATO",
             "DLL": "DECRETO-LEGGE LUOGOTENENZIALE", "PCS": "DECRETO DEL CAPO PROVVISORIO DELLO STATO",
             "PDM": "DECRETO MINISTERIALE", "PZP": "DECRETO LEGISLATIVO PRESIDENZIALE", "POR": "ORDINANZA"}
    n = 0
    for path in (ROOT / ".cache" / "catalogue").glob("*.json"):
        if not end or start <= int(path.stem.split("_")[0]) <= end:
            n += sum(a["denominazioneAtto"] == names[kind] for a in json.loads(path.read_text()))
    return n


TRIES = 20  # failed requests or downloads of one export before it is given up


def exports(spec: list[tuple[str, int, int]], parallel: int = 3) -> None:
    todo = [(k, a, b) for k, a, b in spec if not good(OUT / f"export_{k}_{a}_{b}.zip")]
    n, running, start, last = len(todo), {}, time.time(), 0.0
    failed, done, tries = [], 0, {}
    while todo or running:
        while todo and len(running) < parallel:
            job = todo.pop(0)
            try:
                running[job] = export(*job)
            except urllib.error.HTTPError as e:
                print(f"REFUSED {job}: {e.code} {e.read()[:300]!r}", flush=True)
                failed.append("export_{}_{}_{}".format(*job))
        time.sleep(15)
        for job, token in list(running.items()):
            name = "export_{}_{}_{}".format(*job)
            try:
                state, url = status(token)
                if url:
                    size = save(url, OUT / f"{name}.zip")
                    del running[job]
                    done += 1
                    with zipfile.ZipFile(OUT / f"{name}.zip") as z:
                        acts = sum(m.endswith(".json") for m in z.namelist())
                        original = sum("_ORIGINALE_" in m for m in z.namelist())
                    want = expected(*job)
                    if acts != want:
                        print(f"  {name}: {acts} acts, the catalogue has {want}", flush=True)
                        failed.append(name)
                    print(f"{done}/{n} {name}: {acts} acts, {original} never amended, {size / 1e6:.1f} MB, {time.time() - start:.0f} s in all", flush=True)
                elif state.get("descrizioneErrore"):
                    print(f"FAILED {name}: {state}", flush=True)
                    failed.append(name)
                    del running[job]
            except (OSError, ValueError, http.client.HTTPException) as e:  # the job stays in `running`
                tries[job] = tries.get(job, 0) + 1
                print(f"  {name}: {e}, try {tries[job]} of {TRIES}", file=sys.stderr, flush=True)
                if tries[job] == TRIES:
                    running.pop(job, None)
                    failed.append(name)
        if time.time() - last > 60:
            last = time.time()
            print(f"  waiting for {['{}_{}_{}'.format(*j) for j in running]}, {len(todo)} to submit", flush=True)
    if failed:
        sys.exit(f"failed: {failed}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("what", choices=["collections", "exports"])
    ap.add_argument("spec", nargs="*", help="TYPE:FIRST:LAST, for exports")
    args = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    if args.what == "collections":
        collections()
    else:
        exports([(k, int(a), int(b)) for k, a, b in (s.split(":") for s in args.spec)])


if __name__ == "__main__":
    main()
