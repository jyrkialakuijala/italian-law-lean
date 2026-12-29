# Conventions

**What a module is.** One field of one act or code: executable definitions of its rules, and theorems
about them. `ItalianLaw/Constitution/Majorities.lean` and `Parliament.lean` are the model to follow.

**The text decides, not memory.** Italian law changes monthly. Read every article before formalizing it:

    python3 -I scripts/article.py RD:1942:262 1284 2946      # Civil Code; ACT is KIND:YEAR:NUMBER
    python3 -I scripts/article.py DLGS:2019:14 --list        # labels and headings
    python3 -I scripts/article.py DPR:1986:917 --grep 'aliquot'

Kinds: L, LC, DL, DLGS, RD, RDL, DPR, DM; the Constitution is `COST:0:0`. The text is the one in force
today; an article that shows an end of validity (`in force A..B`) is not cited. The notes after
`---- AGGIORNAMENTO` say when changes apply: read them, they often postpone or limit a rule.

**Quotations are checked.** The doc comment of each definition cites its article and quotes the words it
formalizes: `[RD:1942:262 art. 1284] «…»`. A tag governs the quotations after it up to the next tag;
several articles are written `art. 1, 2-bis`. `[…]` stands for words left out. Copy the words exactly,
with the source's apostrophes (`e'`, `puo'`); the `((…))` marks and note numbers `(12)` are left out. Use
«…» for nothing else, and no quotation without a tag. Check with

    python3 -I scripts/check_quotes.py --update && python3 -I scripts/check_quotes.py --only MyModule

**Names** are plain English, Italian terms of art stay in *italics* in comments. Comments are plain
English, short, and say what the code cannot.

**Modelling.**
- A rule is a `def` returning a `Prop` with a `Decidable` instance, a `Bool`, or a value.
- What a court must assess (good faith, gravity, *giusta causa*) is an input, never computed. Use
  `Core.Finding` where "not yet assessed" must not be read as "no".
- State readings and simplifications: "Reading adopted: …", "Not modelled: …". Do not invent a rule to
  fill a gap in the text.
- Money is whole cents (`Nat`), rates are basis points (`Core/Money.lean`); dates and time limits come
  from `Core/Time.lean` and `Core/Terms.lean`. Nothing is computed in floating point.
- No default value may decide a legal question silently.

**Theorems** say something about the law: conservation (shares add up to the estate), monotonicity,
hierarchy, that two rules agree or collide, what happens at a threshold. A `decide` on one example is
welcome as a worked case, never as the only theorem of a module. Defects found in the statute (a dead
reference, an unreachable case, a cliff, a contradiction) are the most valuable result: prove them and
mark the doc comment with `FINDING:`. Then run `python3 -I scripts/module_table.py`, which rewrites
`FINDINGS.md` and the table in `README.md`; the audit fails while they are out of date.

**Proof hygiene.** No `sorry`, `admit`, `native_decide`, no new `axiom`, no Mathlib. `scripts/audit.py`
checks this.
