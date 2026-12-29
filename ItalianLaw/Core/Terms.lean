import ItalianLaw.Core.Time

/-!
# Computation of time limits

[RD:1942:262 art. 2963], [RD:1940:1443 art. 155]
-/

namespace ItalianLaw.Core

/-- First day from `d` on that satisfies `ok`, looking at most `fuel` days ahead. -/
def rollForward (ok : Date → Bool) : Nat → Date → Date
  | 0, d => d
  | fuel + 1, d => if ok d then d else rollForward ok fuel (d.addDays 1)

/-- [RD:1942:262 art. 2963] «Se il termine scade in giorno festivo, e' prorogato di diritto al giorno
    seguente non festivo.» Three holidays in a row are possible (Christmas on a Saturday is followed by
    a Sunday that is also 26 December); ten days of search are more than enough. -/
def nextWorkingDay (d : Date) : Date := rollForward (fun x => !x.isHolidayIT) 10 d

/-- [RD:1940:1443 art. 155] «La proroga prevista dal quarto comma si applica altresi' ai termini per il
    compimento degli atti processuali svolti fuori dell'udienza che scadono nella giornata del
    sabato.» -/
def nextProceduralDay (d : Date) : Date :=
  rollForward (fun x => !x.isHolidayIT && x.dayOfWeek != .saturday) 10 d

/-- Length of a time limit. -/
inductive Span where
  | days (n : Nat)
  | months (n : Nat)
  | years (n : Nat)
  deriving DecidableEq, Repr

/-- Last day of a time limit, before any extension. [RD:1942:262 art. 2963] «Non si computa il giorno
    nel corso del quale cade il momento iniziale del termine» and «Se nel mese di scadenza manca tale
    giorno, il termine si compie con l'ultimo giorno dello stesso mese.» -/
def Span.lastDay (s : Span) (start : Date) : Date :=
  match s with
  | .days n => start.addDays n
  | .months n => start.addMonths n
  | .years n => start.addYears n

/-- Expiry of a term of limitation, moved past a holiday.
    [RD:1942:262 art. 2963] «I termini di prescrizione contemplati dal presente codice e dalle altre leggi si
    computano secondo il calendario comune.» «Se il termine scade in giorno festivo, e' prorogato di diritto al
    giorno seguente non festivo.»
    The same holds for the performance of obligations: [RD:1942:262 art. 1187] «Il termine fissato per
    l'adempimento delle obbligazioni e' computato secondo le disposizioni dell'art. 2963», «se non vi sono usi
    diversi. E' salva in ogni caso una diversa pattuizione.» For other terms see `plainExpiry`.
    For days from 2001 on, like the list of holidays (`Date.isHolidayIT`). -/
def civilExpiry (start : Date) (s : Span) : Date := nextWorkingDay (s.lastDay start)

/-- Last day of any other civil term (notice, challenge, pre-emption, registration): the calendar only. Artt.
    2963 and 1187 move the end past a holiday for limitation and for performance; for the other terms they say
    nothing, so whether a last day that is a holiday is extended is left open. -/
def plainExpiry (start : Date) (s : Span) : Date := s.lastDay start

/-- Expiry of a time limit for a procedural act out of hearing (art. 155 c.p.c.). For days from
    2001 on, like the list of holidays. -/
def proceduralExpiry (start : Date) (s : Span) : Date := nextProceduralDay (s.lastDay start)

/-- A day that already qualifies is not moved. -/
theorem rollForward_of_ok (ok : Date → Bool) (fuel : Nat) (d : Date) (h : ok d = true) :
    rollForward ok fuel d = d := by
  cases fuel with
  | zero => rfl
  | succ n => simp [rollForward, h]

theorem civilExpiry_of_workday (start : Date) (s : Span) (h : (s.lastDay start).isHolidayIT = false) :
    civilExpiry start s = s.lastDay start :=
  rollForward_of_ok _ _ _ (by simp [h])

/-- The two kinds of term differ only when the last day is a holiday. -/
theorem plainExpiry_eq_of_workday (start : Date) (s : Span) (h : (s.lastDay start).isHolidayIT = false) :
    civilExpiry start s = plainExpiry start s := civilExpiry_of_workday start s h

/-- A month from 31 January 2026 ends on Saturday 28 February: a Saturday is no holiday, so the civil
    limit ends there, while the procedural one moves to Monday 2 March. -/
theorem january_31_example :
    civilExpiry ⟨2026, 1, 31⟩ (.months 1) = ⟨2026, 2, 28⟩ ∧
    proceduralExpiry ⟨2026, 1, 31⟩ (.months 1) = ⟨2026, 3, 2⟩ := by
  decide

/-- 25 December 2027 is a Saturday, 26 December a Sunday: the civil limit ends on Monday the 27th. -/
theorem christmas_2027_example : civilExpiry ⟨2027, 11, 25⟩ (.months 1) = ⟨2027, 12, 27⟩ := by
  decide

end ItalianLaw.Core
