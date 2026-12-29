#!/usr/bin/env python3
"""Citations between acts: extract from one archive of consolidated texts and test against the catalogue.

  citations.py ARCHIVE.zip OUT.jsonl

For every act not repealed as a whole, each full citation («legge 7 agosto 1990, n. 241», also with the
abbreviations the texts use) in its articles in force is looked up by kind, date and number. The
editorial notes («AGGIORNAMENTO») are left out: they are Normattiva's words, not the legislator's. One
line per act: the acts it cites, and the citations that match no act:

  wrong_kind    an act with that date and number exists, but is of another kind
  wrong_date    the kind, year and number exist, with another day
  wrong_number  the kind and date exist, the number does not
  missing       neither exists
Only kinds that Normattiva holds completely are tested (no ministerial decrees), and only citations from
1946 on, since older acts are not complete.
"""
import json
import re
import sys
import zipfile
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from normattiva import ROOT, articles, code_of, decode  # noqa: E402

MONTHS = {m: i for i, m in enumerate(
    "gennaio febbraio marzo aprile maggio giugno luglio agosto settembre ottobre novembre dicembre".split(), 1)}
KINDS = [  # longest first
    (r"decret[oi]\s*[-=]?\s*legge", "DECRETO-LEGGE"),
    (r"decreto legislativo(?! del capo| luogot| presid)", "DECRETO LEGISLATIVO"),
    (r"legge costituzionale", "LEGGE COSTITUZIONALE"),
    (r"decreto del presidente della repubblica", "DECRETO DEL PRESIDENTE DELLA REPUBBLICA"),
    ("".join(f"(?<!{w}{j})" for w in ("decreto", "decreti") for j in ("-", " ", "- ", " -", "=")) + "legge", "LEGGE"),
]
CITE = re.compile(r"\b(?:" + "|".join(f"(?P<k{i}>{k})" for i, (k, _) in enumerate(KINDS)) +
                  r")\s+(?P<d>\d{1,2})[°ºo]?\s+(?P<m>" + "|".join(MONTHS) +
                  r")\s+(?P<y>1[89]\d\d|20\d\d)\s*,?\s*n\.?\s*(?P<n>\d+)\b(?![\s.]\d)", re.I)


# Long names that the texts shorten: a citation by the short name is right.
SHORTENED = {"DECRETO LEGISLATIVO": ["DECRETO LEGISLATIVO DEL CAPO PROVVISORIO DELLO STATO",
                                     "DECRETO LEGISLATIVO PRESIDENZIALE", "DECRETO LEGISLATIVO LUOGOTENENZIALE"],
             "LEGGE": ["LEGGE COSTITUZIONALE"]}


def catalogue():
    exact, by_year, by_date = {}, defaultdict(list), defaultdict(list)
    for path in (ROOT / ".cache" / "catalogue").glob("*.json"):
        cls = int(path.stem.split("_")[1])
        for a in json.loads(path.read_text()):
            if not a["dataEmanazione"]:
                continue
            kind, date, n = a["denominazioneAtto"], a["dataEmanazione"][:10], int(a["numeroProvvedimento"])
            exact[kind, date, n] = (a["codiceRedazionale"], a["dataGU"], cls)
            by_year[kind, date[:4], n].append(date)
            by_date[kind, date].append(n)
    return exact, by_year, by_date


def main() -> None:
    archive, out = sys.argv[1:3]
    exact, by_year, by_date = catalogue()
    any_kind = defaultdict(list)
    for kind, date, n in exact:
        any_kind[date, n].append(kind)
    status = {(v[0], v[1]): v[2] for v in exact.values()}
    acts = cites = bad = 0
    damaged = []
    with zipfile.ZipFile(archive) as z, open(out, "w", encoding="utf-8") as f:
        for name in z.namelist():
            if not name.endswith(".json"):
                continue
            key = (code_of(name), name.rsplit("/", 1)[-1].split("_")[0])
            if status.get(key) == 3:
                continue
            try:
                act = decode(z.read(name))
            except ValueError:  # Normattiva kept only the last block of some very large acts
                damaged.append(name)
                continue
            targets, faults = set(), []
            arts = articles(act)
            for a in arts:
                if a.end:
                    continue
                text = re.split(r"-{5,}\s*AGGIORNAMENTO", a.text)[0]
                for m in CITE.finditer(text):
                    kind = next(KINDS[i][1] for i in range(len(KINDS)) if m[f"k{i}"])
                    date = f"{m['y']}-{MONTHS[m['m'].lower()]:02}-{int(m['d']):02}"
                    n = int(m["n"])
                    cites += 1
                    hit = next((exact[k, date, n] for k in [kind, *SHORTENED.get(kind, [])] if (k, date, n) in exact), None)
                    if hit:
                        targets.add("|".join(map(str, hit)))
                    elif date >= "1946-07-01":
                        near = by_year.get((kind, date[:4], n), [])
                        fault = "wrong_kind" if (date, n) in any_kind else "wrong_date" if near else "wrong_number" if by_date.get((kind, date)) else "missing"
                        s = m.start()
                        faults.append({"article": a.label, "fault": fault, "kind": kind, "date": date, "number": n,
                                       "near": any_kind.get((date, n)) or near or by_date.get((kind, date), [])[:5],
                                       "context": text[max(0, s - 80):m.end() + 60]})
            acts += 1
            bad += len(faults)
            f.write(json.dumps({"code": key[0], "published": key[1], "urn": act["metadati"]["urn"],
                                "articles": sum(not a.end for a in arts), "cites": sorted(targets),
                                "faults": faults}, ensure_ascii=False) + "\n")
    if damaged:
        Path(out).with_suffix(".damaged").write_text("\n".join(damaged) + "\n", encoding="utf-8")
    print(f"@batchli acts={acts} citations={cites} faults={bad} damaged={len(damaged)}", file=sys.stderr)


if __name__ == "__main__":
    main()
