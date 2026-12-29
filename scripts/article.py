#!/usr/bin/env python3
"""Print articles of an act as in force, from the bulk cache.

  article.py ACT [ARTICLE ...]     ACT is KIND:YEAR:NUMBER, e.g. RD:1942:262, L:1990:241, DPR:1986:917
  article.py ACT --list            labels and headings only
  article.py ACT --grep REGEX      labels of the articles whose text matches

ARTICLE is the number as printed («1284», «2-bis»). For a code annexed to its approving act the label
contains the annex, so every article whose label ends with that number is shown.
"""
import argparse
import json
import re
import sys
import zipfile

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from normattiva import ROOT, articles, code_of, decode, members

INDEX = ROOT / ".cache" / "index.json"
KINDS = {"L": "LEGGE", "LC": "LEGGE COSTITUZIONALE", "RD": "REGIO DECRETO", "RDL": "REGIO DECRETO-LEGGE",
         "DL": "DECRETO-LEGGE", "DLGS": "DECRETO LEGISLATIVO", "DM": "DECRETO",
         "DPR": "DECRETO DEL PRESIDENTE DELLA REPUBBLICA", "COST": "COSTITUZIONE"}


def index(rebuild: bool = False) -> dict:
    """'KIND FULL NAME_YYYYMMDD_NUMBER' -> list of [zip name, member]; rebuilt when the archives change."""
    zips = sorted((ROOT / ".cache" / "bulk").glob("*.zip"))
    # The archives the index was made from; a copied archive may be older than the index.
    state = [[z.name, z.stat().st_size, z.stat().st_mtime_ns] for z in zips]
    if not rebuild and INDEX.exists():
        stored = json.loads(INDEX.read_text())
        if stored.get("archives") == state:
            return stored["acts"]
    out: dict = {}
    for path, name in members():
        out.setdefault(name.split("/")[0], []).append([path.name, name])
    tmp = INDEX.with_suffix(".tmp")
    tmp.write_text(json.dumps({"archives": state, "acts": out}, ensure_ascii=False))
    tmp.rename(INDEX)
    return out


def find(ref: str) -> tuple[str, str]:
    kind, year, number = ref.upper().split(":")
    pattern = re.compile(rf"{re.escape(KINDS.get(kind, kind))}_{year}\d*_{re.escape(number)}", re.I)
    hits = {code_of(m[1]): m for key, ms in index().items() if pattern.fullmatch(key) for m in ms}
    if not hits:
        sys.exit(f"{ref}: not in the cache")
    if len(hits) > 1:
        print(f"{ref}: several acts, the first is used: {sorted(hits)}", file=sys.stderr)
    return tuple(hits[sorted(hits)[0]])


def load(ref: str) -> dict:
    archive, member = find(ref)
    with zipfile.ZipFile(ROOT / ".cache" / "bulk" / archive) as z:
        try:
            return decode(z.read(member))
        except ValueError:
            sys.exit(f"{ref}: damaged in the archive (only its last part was exported)")


def matches(label: str, wanted: str) -> bool:
    """Budget laws keep a long article in parts, «1 (commi 401-500)», here written 1/401-500."""
    label = re.sub(r"\s*\(commi (\d+)-(\d+)\)$", r"/\1-\2", label)
    tail = re.sub(r"^.*art\.?\s*", "", label, flags=re.I)
    return tail.lower().replace(" ", "-").rstrip(".") == wanted.lower()


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("act")
    ap.add_argument("article", nargs="*")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--grep")
    args = ap.parse_args()
    act = load(args.act)
    meta = act["metadati"]
    arts = articles(act)
    print(f"# {meta['urn']} | {' '.join((meta['titoloDoc'] or '').split())} | {len(arts)} articles"
          f"{' | ABROGATO' if meta['abrogato'] == 'si' else ''}")
    for a in arts:
        if args.list:
            print(f"{a.label} | {a.heading}")
        elif args.grep:
            if re.search(args.grep, a.text, re.I):
                print(f"{a.label} | {a.heading}")
        elif not args.article or any(matches(a.label, w) for w in args.article):
            print(f"\n## {a.label} | {a.heading} | in force {a.start}..{a.end}\n{a.text}")


if __name__ == "__main__":
    main()
