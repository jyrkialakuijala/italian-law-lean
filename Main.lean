import ItalianLaw
import ItalianLaw.Catalogue.All

/-!
# Command line

`lake exe italian-law` prints the counts of the catalogue; `find YEAR NUMBER` and `search WORD…` look
acts up in it; `examples` evaluates some of the formalized rules.
-/

open ItalianLaw ItalianLaw.Core

namespace ItalianLaw.CommandLine

def two (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

def isoDay (n : Nat) : String := s!"{n / 10000}-{two (n / 100 % 100)}-{two (n % 100)}"

def statusName : Catalogue.Status → String
  | .unamended => "never amended"
  | .amended => "amended"
  | .repealed => "repealed"

def describe (year e : Nat) (line : String) : String :=
  let (code, title) := match line.splitOn "\t" with
    | c :: rest => (c, "\t".intercalate rest)
    | [] => ("", "")
  let kind := (ItalianLaw.Catalogue.kindNames[Catalogue.kind e]?).getD "?"
  s!"{kind} {isoDay (Catalogue.issued year e)}, n. {Catalogue.number e} [{statusName (Catalogue.status e)}; "
    ++ s!"G.U. {isoDay (Catalogue.published e)}; {code}]\n    {title}"

def report (wanted : Nat → Nat → String → Bool) (years : List (Nat × List Nat × String)) : IO Nat := do
  let mut n := 0
  for (year, acts, titles) in years do
    for (e, line) in acts.zip (titles.splitOn "\n") do
      if wanted year e line then
        n := n + 1
        if n ≤ 50 then IO.println (describe year e line)
  if n > 50 then IO.println s!"… and {n - 50} more"
  return n

def showCounts : IO Unit := do
  let c := ItalianLaw.Catalogue.yearCounts.foldl Catalogue.Counts.add ⟨0, 0, 0, 0, 0⟩
  IO.println s!"Acts in the catalogue: {c.total + 1} (with the Constitution, which is not in the next line)"
  IO.println s!"  never amended {c.unamended}, amended {c.amended}, repealed {c.repealed}"
  IO.println s!"  publication date before the date of issue in the source: {c.tooEarly}"

def showExamples : IO Unit := do
  let d : Date := ⟨2026, 1, 31⟩
  IO.println s!"One month from {d.formatIT}: civil limit {(civilExpiry d (.months 1)).formatIT}, \
    procedural limit {(proceduralExpiry d (.months 1)).formatIT}"
  let law := Constitution.LawMaking.entryIntoForce ⟨2026, 12, 21⟩ none
  IO.println s!"A law published on 21/12/2026 is in force from {law.formatIT}"
  let dl : Constitution.LawMaking.DecreeLaw := ⟨⟨2026, 12, 21⟩, none⟩
  IO.println s!"A decree-law of that day must be converted by {dl.lastDay.formatIT}"
  let cents (n : Nat) := s!"{n / 100}.{two (n % 100)} euro"
  if let some i := Civil.Interest.legalInterest Civil.Interest.decrees 1000000 ⟨2022, 6, 30⟩ ⟨2024, 6, 30⟩ then
    IO.println s!"Legal interest on 10000 euro from 30/06/2022 to 30/06/2024: {cents i}"
  for x in [1500000, 1500100, 3000000] do
    IO.println s!"Income tax of an employee with {cents x} a year, without other credits: \
      {cents (Tax.PersonalIncomeTax.employeeTax x / 10000)}"
  let hearing : Date := ⟨2027, 9, 20⟩
  IO.println s!"Civil hearing on {hearing.formatIT}: the defence is due by \
    {(Public.CivilProcedure.defenceDue true hearing).formatIT}"

end ItalianLaw.CommandLine

open ItalianLaw.CommandLine in
def main (args : List String) : IO UInt32 := do
  let years := ItalianLaw.Catalogue.years
  match args with
  | [] => showCounts; return 0
  | ["examples"] => showExamples; return 0
  | ["find", y, n] =>
    match y.toNat?, n.toNat? with
    | some y, some n =>
      let hits ← report (fun _ e _ => Catalogue.number e == n) (years.filter (·.1 == y))
      return if hits == 0 then 1 else 0
    | _, _ => IO.eprintln "find YEAR NUMBER"; return 2
  | "search" :: w :: ws =>
    let words := (w :: ws).map String.toLower
    let hits ← report (fun _ _ line => let l := line.toLower; words.all fun w => (l.splitOn w).length > 1) years
    return if hits == 0 then 1 else 0
  | _ => IO.eprintln "usage: italian-law [find YEAR NUMBER | search WORD… | examples]"; return 2
