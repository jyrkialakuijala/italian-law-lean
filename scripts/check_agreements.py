"""Score the model against the fictional agreements in tests/agreements: four tests of 100 each.

agreements.jsonl holds the text, the label (legal, illegal) with its basis, and the verdicts. Every verdict other than
not_covered names theorems in Part1.lean ... Part4.lean, which Lean checks. The verdicts are data written down when the
agreements were matched: the check shows that their theorems still hold, not that a new match would end the same.

First test (tests/agreements): `first_verdict` is the blind run, `verdict` the state after corrections.
Second test (tests/agreements/second), blind, not changed since: `strict_verdict` counts as not covered where the
matcher went beyond what the rules say; `assessed_by_matcher` names a point that the law leaves to a court or the text
leaves open, and that the matcher decided.
Third test (tests/agreements/third), blind, on 25 other topics for which no rules had been prepared: `strict_verdict`
counts as not covered where a rule that matters was missing and the matcher bridged the gap.
Fourth test (tests/agreements/fourth), blind: `rules_prepared` tells the 50 agreements on the topics of the third test, for
which rules had been written since, from the 50 on 25 further topics without; the two halves are scored apart.
Procedures (tests/procedures), blind: internal procedures of investment banks on dealing with their clients, a field without
prepared rules; the same fields, one procedure in place of an agreement.
The same 100 again after the rules on investment clients were written (tests/procedures/repeat): blind, but the choice of the acts
followed the first run. Sixty new ones (tests/procedures/second), sealed before the rules were finished: the fairer test.
Diverse test (tests/diverse), blind: 100 agreements and procedures from every field of the law, whose faults need two rules together, a
calculation or a chain of dates; no rules prepared. `label_doubted_by_author` marks labels the authors were less than sure of.
"""
import collections
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FIRST = ROOT / "tests" / "agreements"
SECOND = FIRST / "second"
THIRD = FIRST / "third"
FOURTH = FIRST / "fourth"
PROCEDURES = ROOT / "tests" / "procedures"
REPEAT = PROCEDURES / "repeat"
NEW = PROCEDURES / "second"
DIVERSE = ROOT / "tests" / "diverse"


def score(rows: list[dict], field: str) -> str:
    n = collections.Counter("not covered" if r[field] == "not_covered" else "right" if r[field] == r["label"] else "wrong"
                            for r in rows)
    return ", ".join(f"{n[k]} {k}" for k in ("right", "wrong", "not covered"))


def check(folder: Path) -> tuple[list[dict], int]:
    """The agreements of a test, and the number of verdicts and files that fail."""
    rows = [json.loads(line) for line in (folder / "agreements.jsonl").read_text().splitlines()]
    parts = sorted(folder.glob("Part*.lean"))
    lean = "".join(p.read_text() for p in parts)
    errors = 0
    for r in rows:
        if r["verdict"] != "not_covered" and not r["theorems"]:
            print(f"{r['id']}: a verdict without a theorem")
            errors += 1
        for name in r["theorems"]:
            if f"theorem {name}" not in lean:
                print(f"{r['id']}: no theorem {name}")
                errors += 1
    with ThreadPoolExecutor(2) as pool:
        for path, run in zip(parts, pool.map(lambda p: subprocess.run(
                ["lake", "env", "lean", str(p)], cwd=ROOT, capture_output=True, text=True), parts)):
            if run.returncode or "sorry" in run.stdout:
                print(f"{path.relative_to(ROOT)}:\n{run.stdout[-2000:]}{run.stderr[-500:]}")
                errors += 1
    return rows, errors


def main() -> None:
    with ThreadPoolExecutor() as pool:
        (first, e1), (second, e2), (third, e3), (fourth, e4), (procedures, e5), (repeat, e6), (new, e7), (diverse, e8) = pool.map(
            check, (FIRST, SECOND, THIRD, FOURTH, PROCEDURES, REPEAT, NEW, DIVERSE))
    print(f"first test, blind:                   {score(first, 'first_verdict')}")
    print(f"first test, corrected:               {score(first, 'verdict')}")
    for name, rows in (("second", second), ("third", third),
                       ("fourth, prepared", [r for r in fourth if r["rules_prepared"]]),
                       ("fourth, unprepared", [r for r in fourth if not r["rules_prepared"]]),
                       ("investment procedures", procedures), ("the same, rules written", repeat),
                       ("60 new procedures", new), ("diverse and complex", diverse)):
        print(f"{name + ' test, blind:':42} {score(rows, 'verdict')}")
        print(f"{name + ' test, strict:':42} {score(rows, 'strict_verdict')}")
        if rows in (procedures, repeat, new, diverse):
            for label in ("illegal", "legal"):
                print(f"{'    of the ' + label + ' ones:':42} {score([r for r in rows if r['label'] == label], 'verdict')}")
    sys.exit(1 if e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 else 0)


if __name__ == "__main__":
    main()
