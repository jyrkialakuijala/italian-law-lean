import ItalianLaw.Core.Money
import ItalianLaw.Tax.Codes

/-!
# Personal income tax (IRPEF)

D.Lgs. 117/2026, artt. 11, 12, 13, 14, 18, which apply from 1 January 2027. For 2026 the old
artt. 11, 12, 13, 15, 16-ter D.P.R. 917/1986 have the same brackets, amounts and thresholds (compared with
the official text; the second bracket is at 33 % since 1 January 2026), and the further credit for
employees stood in L. 207/2024, art. 1, comma 6. So one computation serves both years.

Incomes are in cents. Taxes and credits are in *units* of a ten-thousandth of a cent, in which every
figure below is exact: the statute rounds only the ratios, to four decimals.

The *trattamento integrativo* of D.L. 3/2020 is used for the step at 15,000 euro only (`supplement`); the
other net incomes are without it.
Not modelled are regional and municipal surcharges and social contributions, which raise the rates shown.
The total income is taken without the main home (art. 12, comma 6; art. 13, comma 9; art. 18, comma 7).

LEFT OUT DLGS:2026:117 376: par. 2 on references to the old acts, see `Codes.resolve`
LEFT OUT DLGS:2026:117 12: division of the credit for children between the parents, relatives abroad (comma 3), months (comma 4)
LEFT OUT DLGS:2026:117 14: the single expenses with their own limits, payment by traceable means (commi 2 and 3), expenses for relatives (comma 6)
LEFT OUT DLGS:2026:117 18: the limits of each single benefit, which stay as they are and must be applied before
-/

namespace ItalianLaw.Tax.PersonalIncomeTax

open ItalianLaw.Core

/-- Units in one euro. -/
def euro : Nat := 1000000

/-! ## Gross tax -/

/-- [DLGS:2026:117 art. 11] «a) fino a euro 28.000, 23 per cento; b) oltre euro 28.000 e fino a euro 50.000, 33 per cento; c) oltre euro 50.000, 43 per cento.» -/
def brackets : ProgressiveSchedule := ⟨2300, [⟨2800000, 644000, 3300⟩, ⟨5000000, 1370000, 4300⟩]⟩

/-- Gross tax in units on a taxable income in cents. -/
def gross (x : Nat) : Nat := brackets.evalScaled x

theorem brackets_exact : brackets.IsExact 4300 := by
  unfold ProgressiveSchedule.IsExact brackets; simp [BracketsExact]

/-- The brackets alone have no cliff: more income, more left after gross tax. All the anomalies below
    come from the credits. -/
theorem brackets_have_no_cliff {x y : Nat} (h : x ≤ y) : x - brackets.eval x ≤ y - brackets.eval y :=
  brackets.no_tax_cliff 4300 brackets_exact (by decide) h

theorem gross_eq (x : Nat) : gross x =
    if x ≤ 2800000 then x * 2300
    else if x ≤ 5000000 then 6440000000 + (x - 2800000) * 3300
    else 13700000000 + (x - 5000000) * 4300 := by
  show (if x ≤ 2800000 then 0 + (x - 0) * 2300
    else if x ≤ 5000000 then 644000 * 10000 + (x - 2800000) * 3300
    else 1370000 * 10000 + (x - 5000000) * 4300) = _
  split
  · omega
  · split <;> omega

/-- [DLGS:2026:117 art. 11] «redditi di pensione non superiori a euro 7.500, goduti per l'intero anno, redditi di terreni per un importo non superiore a euro 185,92 e il reddito dell'unita' immobiliare adibita ad abitazione principale»
    and «soltanto redditi fondiari di cui all'articolo 27 di importo complessivo non superiore a euro 500, l'imposta non e' dovuta» -/
def exemptPensioner (pension land other : Nat) (wholeYear : Bool) : Prop :=
  pension ≤ 750000 ∧ land ≤ 18592 ∧ other = 0 ∧ wholeYear = true

def exemptLandowner (land other : Nat) : Prop := land ≤ 50000 ∧ other = 0

instance (a b c : Nat) (w : Bool) : Decidable (exemptPensioner a b c w) := by
  unfold exemptPensioner; infer_instance
instance (a b : Nat) : Decidable (exemptLandowner a b) := by unfold exemptLandowner; infer_instance

/-! ## Credits for work, pensions and self-employment -/

/-- A ratio in ten-thousandths. [DLGS:2026:117 art. 13] «Se il risultato dei rapporti indicati nei commi 1, 3 e 5 e' maggiore di zero, lo stesso si assume nelle prime quattro cifre decimali.» -/
def ratio (num den : Nat) : Nat := num * 10000 / den

/-- Credit for a whole year of employment.
    [DLGS:2026:117 art. 13] «a) euro 1.955, se il reddito complessivo non supera euro 15.000.»
    «b) euro 1.910, aumentata del prodotto tra euro 1.190 e l'importo corrispondente al rapporto tra euro 28.000, diminuito del reddito complessivo, ed euro 13.000, se l'ammontare del reddito complessivo e' superiore a euro 15.000 ma non a euro 28.000»
    «c) euro 1.910, se il reddito complessivo e' superiore a euro 28.000 ma non a euro 50.000; la detrazione spetta per la parte corrispondente al rapporto tra l'importo di euro 50.000, diminuito del reddito complessivo, e l'importo di euro 22.000.» -/
def workCredit (x : Nat) : Nat :=
  if x ≤ 1500000 then 1955 * euro
  else if x ≤ 2800000 then 1910 * euro + 119000 * ratio (2800000 - x) 1300000
  else if x ≤ 5000000 then 191000 * ratio (5000000 - x) 2200000
  else 0

/-- [DLGS:2026:117 art. 13] «La detrazione spettante ai sensi del comma 1 e' aumentata di un importo pari a euro 65, se il reddito complessivo e' superiore a euro 25.000 ma non a euro 35.000.» -/
def workBonus (x : Nat) : Nat := if 2500000 < x ∧ x ≤ 3500000 then 65 * euro else 0

/-- Further credit of employees.
    [DLGS:2026:117 art. 13] «a) a euro 1.000, se l'ammontare del reddito complessivo e' superiore a euro 20.000 ma non a euro 32.000; b) al prodotto tra euro 1.000 e l'importo corrispondente al rapporto tra euro 40.000, diminuito del reddito complessivo, ed euro 8.000, se l'ammontare del reddito complessivo e' superiore a euro 32.000 ma non a euro 40.000.»

    FINDING: comma 8 cuts the ratios «nei commi 1, 3 e 5» to four decimals and does not name comma 10,
    into which this credit was moved from the budget law. Its ratio is therefore left exact here. -/
def furtherCredit (x : Nat) : Nat :=
  if x ≤ 2000000 then 0
  else if x ≤ 3200000 then 1000 * euro
  else if x ≤ 4000000 then (4000000 - x) * 1250
  else 0

/-- What hangs on that gap: with four decimals the credit would be lower, by less than 10 cents. -/
theorem rounding_gap_of_comma_10 (x : Nat) (h : 3200000 < x) (h' : x ≤ 4000000) :
    100000 * ratio (4000000 - x) 800000 ≤ furtherCredit x ∧
    furtherCredit x < 100000 * ratio (4000000 - x) 800000 + 100000 := by
  unfold furtherCredit ratio
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h']; omega

/-- Credit for a whole year of pension.
    [DLGS:2026:117 art. 13] «a) euro 1.955, se il reddito complessivo non supera euro 8.500.»
    «b) euro 700, aumentata del prodotto fra euro 1.255 e l'importo corrispondente al rapporto fra euro 28.000, diminuito del reddito complessivo, ed euro 19.500, se l'ammontare del reddito complessivo e' superiore a euro 8.500 ma non a euro 28.000; c) euro 700, se il reddito complessivo e' superiore a euro 28.000 ma non a euro 50.000. La detrazione spetta per la parte corrispondente al rapporto tra l'importo di euro 50.000, diminuito del reddito complessivo, e l'importo di euro 22.000.»
    «La detrazione spettante ai sensi del comma 3 e' aumentata di un importo pari a euro 50, se il reddito complessivo e' superiore a euro 25.000 ma non a euro 29.000.» -/
def pensionCredit (x : Nat) : Nat :=
  (if x ≤ 850000 then 1955 * euro
   else if x ≤ 2800000 then 700 * euro + 125500 * ratio (2800000 - x) 1950000
   else if x ≤ 5000000 then 70000 * ratio (5000000 - x) 2200000
   else 0) + (if 2500000 < x ∧ x ≤ 2900000 then 50 * euro else 0)

/-- Credit for self-employment and the other incomes of comma 5.
    [DLGS:2026:117 art. 13] «a) euro 1.265, se il reddito complessivo non supera euro 5.500; b) euro 500, aumentata del prodotto fra euro 765 e l'importo corrispondente al rapporto fra euro 28.000, diminuito del reddito complessivo, ed euro 22.500, se l'ammontare del reddito complessivo e' superiore a euro 5.500 ma non a euro 28.000; c) euro 500, se il reddito complessivo e' superiore a euro 28.000 ma non a euro 50.000.»
    «La detrazione spettante ai sensi del comma 5 e' aumentata di un importo pari a euro 50, se il reddito complessivo e' superiore a euro 11.000 ma non a euro 17.000.» -/
def selfEmployedCredit (x : Nat) : Nat :=
  (if x ≤ 550000 then 1265 * euro
   else if x ≤ 2800000 then 500 * euro + 76500 * ratio (2800000 - x) 2250000
   else if x ≤ 5000000 then 50000 * ratio (5000000 - x) 2200000
   else 0) + (if 1100000 < x ∧ x ≤ 1700000 then 50 * euro else 0)

/-! ## Net tax of a person whose only income is `x`, for the whole year

The truncated subtraction is the rule of [DLGS:2026:117 art. 11] «L'imposta netta e' determinata operando sull'imposta lorda, fino alla concorrenza del suo ammontare, le detrazioni». -/

def employeeTax (x : Nat) : Nat := gross x - (workCredit x + workBonus x + furtherCredit x)
def pensionerTax (x : Nat) : Nat := gross x - pensionCredit x
def selfEmployedTax (x : Nat) : Nat := gross x - selfEmployedCredit x

/-- What is left after tax, in units. -/
def left (tax : Nat → Nat) (x : Nat) : Int := (x * 10000 : Nat) - (tax x : Nat)

/-! The tax of an employee, band by band. -/

section bands
variable {x : Nat}

private theorem band1 (h : x ≤ 850000) : employeeTax x = 0 := by
  simp only [employeeTax, workCredit, workBonus, furtherCredit, ratio, euro, gross_eq]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]; omega

private theorem band2 (h : 850000 < x) (h' : x ≤ 1500000) : employeeTax x = x * 2300 - 1955000000 := by
  simp only [employeeTax, workCredit, workBonus, furtherCredit, ratio, euro, gross_eq]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem band3 (h : 1500000 < x) (h' : x ≤ 2000000) : employeeTax x =
    x * 2300 - (1910000000 + 119000 * ((2800000 - x) * 10000 / 1300000)) := by
  simp only [employeeTax, workCredit, workBonus, furtherCredit, ratio, euro, gross_eq]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega

private theorem band4 (h : 2000000 < x) (h' : x ≤ 2500000) : employeeTax x =
    x * 2300 - (2910000000 + 119000 * ((2800000 - x) * 10000 / 1300000)) := by
  simp only [employeeTax, workCredit, workBonus, furtherCredit, ratio, euro, gross_eq]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]; omega

private theorem band5 (h : 2500000 < x) (h' : x ≤ 2800000) : employeeTax x =
    x * 2300 - (2975000000 + 119000 * ((2800000 - x) * 10000 / 1300000)) := by
  simp only [employeeTax, workCredit, workBonus, furtherCredit, ratio, euro, gross_eq]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]; omega

private theorem band6 (h : 2800000 < x) (h' : x ≤ 3200000) : employeeTax x =
    6440000000 + (x - 2800000) * 3300 - (1065000000 + 191000 * ((5000000 - x) * 10000 / 2200000)) := by
  simp only [employeeTax, workCredit, workBonus, furtherCredit, ratio, euro, gross_eq]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega

private theorem band7 (h : 3200000 < x) (h' : x ≤ 3500000) : employeeTax x =
    6440000000 + (x - 2800000) * 3300 -
      (65000000 + (4000000 - x) * 1250 + 191000 * ((5000000 - x) * 10000 / 2200000)) := by
  simp only [employeeTax, workCredit, workBonus, furtherCredit, ratio, euro, gross_eq]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega

private theorem band8 (h : 3500000 < x) (h' : x ≤ 4000000) : employeeTax x =
    6440000000 + (x - 2800000) * 3300 -
      ((4000000 - x) * 1250 + 191000 * ((5000000 - x) * 10000 / 2200000)) := by
  simp only [employeeTax, workCredit, workBonus, furtherCredit, ratio, euro, gross_eq]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega

private theorem band9 (h : 4000000 < x) (h' : x ≤ 5000000) : employeeTax x =
    6440000000 + (x - 2800000) * 3300 - 191000 * ((5000000 - x) * 10000 / 2200000) := by
  simp only [employeeTax, workCredit, workBonus, furtherCredit, ratio, euro, gross_eq]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega

private theorem band10 (h : 5000000 < x) : employeeTax x = 13700000000 + (x - 5000000) * 4300 := by
  simp only [employeeTax, workCredit, workBonus, furtherCredit, ratio, euro, gross_eq]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega

end bands

/-- The bands as one disjunction, for case analysis. -/
private theorem band_cases (x : Nat) : x ≤ 850000 ∨ (850000 < x ∧ x ≤ 1500000) ∨
    (1500000 < x ∧ x ≤ 2000000) ∨ (2000000 < x ∧ x ≤ 2500000) ∨ (2500000 < x ∧ x ≤ 2800000) ∨
    (2800000 < x ∧ x ≤ 3200000) ∨ (3200000 < x ∧ x ≤ 3500000) ∨ (3500000 < x ∧ x ≤ 4000000) ∨
    (4000000 < x ∧ x ≤ 5000000) ∨ 5000000 < x := by omega

/-- The no-tax area: employees and pensioners owe nothing exactly up to 8,500 euro, the self-employed up
    to 5,500. The credits are fitted to the first rate: 23 % of 8,500 is 1,955, of 5,500 is 1,265. -/
theorem no_tax_area (x : Nat) :
    (employeeTax x = 0 ↔ x ≤ 850000) ∧ (pensionerTax x = 0 ↔ x ≤ 850000) ∧
    (selfEmployedTax x = 0 ↔ x ≤ 550000) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases band_cases x with h | h | h | h | h | h | h | h | h | h
    · simp [band1 h, h]
    · rw [band2 h.1 h.2]; omega
    · rw [band3 h.1 h.2]; omega
    · rw [band4 h.1 h.2]; omega
    · rw [band5 h.1 h.2]; omega
    · rw [band6 h.1 h.2]; omega
    · rw [band7 h.1 h.2]; omega
    · rw [band8 h.1 h.2]; omega
    · rw [band9 h.1 h.2]; omega
    · rw [band10 h]; omega
  · unfold pensionerTax pensionCredit ratio euro; rw [gross_eq]; repeat' split
    all_goals omega
  · unfold selfEmployedTax selfEmployedCredit ratio euro; rw [gross_eq]; repeat' split
    all_goals omega

/-- FINDING: the tax of an employee is not monotone. One euro more than 15,000 lowers it by about
    1,144.65 euro, because the credit jumps from 1,955 to almost 3,100 euro (art. 13, comma 1, a and b).
    What the measures outside the code make of this step is shown in `loss_at_15000_iff`. -/
theorem tax_falls_at_15000 :
    employeeTax 1500000 = 1495000000 ∧ employeeTax 1500100 = 350349000 ∧
    employeeTax 1500100 < employeeTax 1500000 := by decide

/-- The tax falls again, by about 999.77 euro, just above 20,000 euro, where the further credit starts. -/
theorem tax_falls_at_20000 : employeeTax 2000100 < employeeTax 2000000 := by decide

private theorem euro_step (a : Nat) (h : a ≠ 35000) :
    left employeeTax (100 * a) ≤ left employeeTax (100 * (a + 1)) := by
  rw [show 100 * (a + 1) = 100 * a + 100 by omega]
  obtain ⟨x, hx⟩ : ∃ x, x = 100 * a := ⟨_, rfl⟩
  rw [← hx]
  unfold left
  rcases band_cases x with h | h | h | h | h | h | h | h | h | h
  · by_cases k : x + 100 ≤ 850000
    · rw [band1 h, band1 (x := x + 100) (by omega)]; omega
    · rw [band1 h, band2 (x := x + 100) (by omega) (by omega)]; omega
  · by_cases k : x + 100 ≤ 1500000
    · rw [band2 h.1 h.2, band2 (x := x + 100) (by omega) (by omega)]; omega
    · rw [band2 h.1 h.2, band3 (x := x + 100) (by omega) (by omega)]; omega
  · by_cases k : x + 100 ≤ 2000000
    · rw [band3 h.1 h.2, band3 (x := x + 100) (by omega) (by omega)]; omega
    · rw [band3 h.1 h.2, band4 (x := x + 100) (by omega) (by omega)]; omega
  · by_cases k : x + 100 ≤ 2500000
    · rw [band4 h.1 h.2, band4 (x := x + 100) (by omega) (by omega)]; omega
    · rw [band4 h.1 h.2, band5 (x := x + 100) (by omega) (by omega)]; omega
  · by_cases k : x + 100 ≤ 2800000
    · rw [band5 h.1 h.2, band5 (x := x + 100) (by omega) (by omega)]; omega
    · rw [band5 h.1 h.2, band6 (x := x + 100) (by omega) (by omega)]; omega
  · by_cases k : x + 100 ≤ 3200000
    · rw [band6 h.1 h.2, band6 (x := x + 100) (by omega) (by omega)]; omega
    · rw [band6 h.1 h.2, band7 (x := x + 100) (by omega) (by omega)]; omega
  · by_cases k : x + 100 ≤ 3500000
    · rw [band7 h.1 h.2, band7 (x := x + 100) (by omega) (by omega)]; omega
    · rw [band7 h.1 h.2, band8 (x := x + 100) (by omega) (by omega)]; omega
  · by_cases k : x + 100 ≤ 4000000
    · rw [band8 h.1 h.2, band8 (x := x + 100) (by omega) (by omega)]; omega
    · rw [band8 h.1 h.2, band9 (x := x + 100) (by omega) (by omega)]; omega
  · by_cases k : x + 100 ≤ 5000000
    · rw [band9 h.1 h.2, band9 (x := x + 100) (by omega) (by omega)]; omega
    · rw [band9 h.1 h.2, band10 (x := x + 100) (by omega)]; omega
  · rw [band10 h, band10 (x := x + 100) (by omega)]; omega

private theorem mono_of_step (f : Nat → Int) (lo hi : Nat)
    (h : ∀ a, lo ≤ a → a < hi → f a ≤ f (a + 1)) : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → f a ≤ f b := by
  intro a b hl hab hb
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact Int.le_refl _
  | succ n ih =>
      rcases Nat.lt_or_ge n a with k | k
      · have : a = n + 1 := by omega
        subst this; exact Int.le_refl _
      · exact Int.le_trans (ih k (by omega)) (h n (by omega) (by omega))

/-- For whole-euro incomes on the same side of 35,000 euro, an employee who earns more keeps more. -/
theorem employee_monotone (a b : Nat) (h : a ≤ b) (side : b ≤ 35000 ∨ 35000 < a) :
    left employeeTax (100 * a) ≤ left employeeTax (100 * b) := by
  rcases side with k | k
  · exact mono_of_step (fun n => left employeeTax (100 * n)) 0 35000
      (fun n _ hn => euro_step n (by omega)) a b (by omega) h k
  · exact mono_of_step (fun n => left employeeTax (100 * n)) 35001 b
      (fun n hn _ => euro_step n (by omega)) a b k h (Nat.le_refl b)

/-- FINDING: under the code alone, and in whole euros, the only cliff of an employee is at 35,000 euro.
    There the 65 euro of art. 13, comma 2, end at
    once; the next 142 euro of income leave him worse off, and only from 35,143 euro does he have again what
    he had at 35,000. -/
theorem cliff_at_35000 :
    (∀ a, 35000 < a → a ≤ 35142 → left employeeTax (100 * a) < left employeeTax 3500000) ∧
    (∀ a, 35143 ≤ a → left employeeTax 3500000 < left employeeTax (100 * a)) := by
  constructor
  · intro a h1 h2
    exact Int.lt_of_le_of_lt (employee_monotone a 35142 h2 (Or.inr h1)) (by decide)
  · intro a h
    exact Int.lt_of_lt_of_le (by decide : left employeeTax 3500000 < left employeeTax (100 * 35143))
      (employee_monotone 35143 a h (Or.inr (by decide)))

/-- FINDING: at the scale of a cent the truncation of the ratios makes thousands of small cliffs. Between
    28,000 and 50,000 euro the credit falls by 19.1 cents at one go every 2.20 euro, so one more cent of
    income can cost more than 18 cents. The loss is never above 18.555 cents, save at 35,000 euro. -/
theorem one_cent_can_cost_18 :
    left employeeTax 3200181 + 185550 = left employeeTax 3200180 ∧
    ∀ x, x ≠ 3500000 → left employeeTax x ≤ left employeeTax (x + 1) + 185550 := by
  refine ⟨by decide, ?_⟩
  intro x hx
  unfold left
  rcases band_cases x with h | h | h | h | h | h | h | h | h | h
  · by_cases k : x + 1 ≤ 850000
    · rw [band1 h, band1 (x := x + 1) (by omega)]; omega
    · rw [band1 h, band2 (x := x + 1) (by omega) (by omega)]; omega
  · by_cases k : x + 1 ≤ 1500000
    · rw [band2 h.1 h.2, band2 (x := x + 1) (by omega) (by omega)]; omega
    · rw [band2 h.1 h.2, band3 (x := x + 1) (by omega) (by omega)]; omega
  · by_cases k : x + 1 ≤ 2000000
    · rw [band3 h.1 h.2, band3 (x := x + 1) (by omega) (by omega)]; omega
    · rw [band3 h.1 h.2, band4 (x := x + 1) (by omega) (by omega)]; omega
  · by_cases k : x + 1 ≤ 2500000
    · rw [band4 h.1 h.2, band4 (x := x + 1) (by omega) (by omega)]; omega
    · rw [band4 h.1 h.2, band5 (x := x + 1) (by omega) (by omega)]; omega
  · by_cases k : x + 1 ≤ 2800000
    · rw [band5 h.1 h.2, band5 (x := x + 1) (by omega) (by omega)]; omega
    · rw [band5 h.1 h.2, band6 (x := x + 1) (by omega) (by omega)]; omega
  · by_cases k : x + 1 ≤ 3200000
    · rw [band6 h.1 h.2, band6 (x := x + 1) (by omega) (by omega)]; omega
    · rw [band6 h.1 h.2, band7 (x := x + 1) (by omega) (by omega)]; omega
  · by_cases k : x + 1 ≤ 3500000
    · rw [band7 h.1 h.2, band7 (x := x + 1) (by omega) (by omega)]; omega
    · rw [band7 h.1 h.2, band8 (x := x + 1) (by omega) (by omega)]; omega
  · by_cases k : x + 1 ≤ 4000000
    · rw [band8 h.1 h.2, band8 (x := x + 1) (by omega) (by omega)]; omega
    · rw [band8 h.1 h.2, band9 (x := x + 1) (by omega) (by omega)]; omega
  · by_cases k : x + 1 ≤ 5000000
    · rw [band9 h.1 h.2, band9 (x := x + 1) (by omega) (by omega)]; omega
    · rw [band9 h.1 h.2, band10 (x := x + 1) (by omega)]; omega
  · rw [band10 h, band10 (x := x + 1) (by omega)]; omega

/-! ## Effective marginal rates of employees

Along steps in which the truncated ratio moves by whole units the tax is exactly linear. -/

/-- From 28,000 to 32,000 euro, 220 cents more of income cost 91.70 cents of tax: 41.68 %, not 33 %. -/
theorem marginal_28_32 (x k : Nat) (h : 2800000 < x) (h' : x + 220 * k ≤ 3200000) :
    employeeTax (x + 220 * k) = employeeTax x + 917000 * k := by
  rw [band6 (x := x) (by omega) (by omega), band6 (x := x + 220 * k) (by omega) (by omega)]
  omega

/-- FINDING: from 35,000 to 40,000 euro two credits are withdrawn at once and the next 220 cents cost
    119.20 cents: an effective marginal rate of 54.18 % under a nominal one of 33 %. (The same holds from
    32,000 to 35,000.) -/
theorem marginal_35_40 (x k : Nat) (h : 3500000 < x) (h' : x + 220 * k ≤ 4000000) :
    employeeTax (x + 220 * k) = employeeTax x + 1192000 * k := by
  rw [band8 (x := x) (by omega) (by omega), band8 (x := x + 220 * k) (by omega) (by omega)]
  omega

theorem marginal_32_35 (x k : Nat) (h : 3200000 < x) (h' : x + 220 * k ≤ 3500000) :
    employeeTax (x + 220 * k) = employeeTax x + 1192000 * k := by
  rw [band7 (x := x) (by omega) (by omega), band7 (x := x + 220 * k) (by omega) (by omega)]
  omega

/-- Above 50,000 euro the marginal rate is the nominal one, 43 %. -/
theorem marginal_above_50 (x k : Nat) (h : 5000000 < x) :
    employeeTax (x + 220 * k) = employeeTax x + 946000 * k := by
  rw [band10 h, band10 (x := x + 220 * k) (by omega)]
  omega

/-- FINDING: the progression is upside down. An employee between 35,000 and 40,000 euro pays more on a
    further 220 cents than one above 50,000, however rich. -/
theorem middle_income_pays_higher_marginal_rate (x y : Nat) (hx : 3500000 < x) (hx' : x + 220 ≤ 4000000)
    (hy : 5000000 < y) :
    employeeTax (y + 220) - employeeTax y < employeeTax (x + 220) - employeeTax x := by
  have a := marginal_35_40 x 1 hx (by omega)
  have b := marginal_above_50 y 1 hy
  simp only [Nat.mul_one] at a b
  omega

/-! ## Work for part of the year -/

/-- Comma 1 for `days` days of work, with a floor that only letter a) has.
    [DLGS:2026:117 art. 13] «una detrazione dall'imposta lorda, rapportata al periodo di lavoro nell'anno»
    «L'ammontare della detrazione effettivamente spettante non puo' essere inferiore a euro 690. Per i rapporti di lavoro a tempo determinato, l'ammontare della detrazione effettivamente spettante non puo' essere inferiore a euro 1.380»

    Reading adopted: the period is counted in days over 365, and the increase of comma 2 is not
    proportioned, since that comma does not say so. -/
def workCreditFor (days : Nat) (fixedTerm : Bool) (x : Nat) : Nat :=
  let c := workCredit x * days / 365
  if x ≤ 1500000 then max c ((if fixedTerm then 1380 else 690) * euro) else c

theorem workCreditFor_whole_year (fixedTerm : Bool) (x : Nat) : workCreditFor 365 fixedTerm x = workCredit x := by
  unfold workCreditFor
  have : workCredit x * 365 / 365 = workCredit x := Nat.mul_div_cancel _ (by decide)
  rw [this]
  split
  · next h => cases fixedTerm <;> simp [workCredit, h, euro]
  · rfl

/-- FINDING: the floor of letter a) disappears at 15,000 euro of *total* income. With 30 days of
    fixed-term work in the year and other income besides, one more euro cuts the credit from 1,380 to
    about 255 euro: a cliff of more than 1,125 euro. -/
theorem fixed_term_cliff_at_15000 :
    workCreditFor 30 true 1500000 = 1380 * euro ∧ workCreditFor 30 true 1500100 < 255 * euro := by decide

/-- For a whole year the step at 15,000 goes the other way; it turns into a loss for short periods. The
    permanent worker loses from it up to 81 days of work, the fixed-term worker up to 162. -/
theorem who_loses_at_15000 (days : Nat) (h : days ≤ 365) :
    (workCreditFor days false 1500100 < workCreditFor days false 1500000 ↔ days ≤ 81) ∧
    (workCreditFor days true 1500100 < workCreditFor days true 1500000 ↔ days ≤ 162) := by
  have e : workCredit 1500100 = 3099881000 := by decide
  have e' : workCredit 1500000 = 1955000000 := by decide
  simp only [workCreditFor, e, e', euro, Nat.max_def]
  constructor <;> simp <;> split <;> omega

/-! ## The untaxed sum for employees up to 20,000 euro (L. 207/2024, art. 1, commi 4 and 5)

Read in the wording in force until 31 December 2026 and therefore not quoted: 7.1 % of the income from
employment if it is at most 8,500 euro, 5.3 % up to 15,000, 4.8 % above, for a total income of at most
20,000; for the choice of the percentage the income is projected on the whole year. The new code took
over comma 6 of that law and not comma 4: [DLGS:2026:117 art. 376] «articolo 1, commi 6, 14, 15, 16, 17, 24, 98, 169, terzo periodo, 354, 390, 399 e 400, della legge 30 dicembre 2024, n. 207». -/

/-- The sum, in units; `yearly` is the income from work projected on the year, `x` the total income. -/
def untaxedSum (work yearly x : Nat) : Nat :=
  if 2000000 < x then 0
  else work * (if yearly ≤ 850000 then 710 else if yearly ≤ 1500000 then 530 else 480)

/-- What an employee of the whole year without other income keeps, with the sum. -/
def leftWithSum (x : Nat) : Int := left employeeTax x + untaxedSum x x x

/-- FINDING: the percentages apply to the whole income, not to slices, so each threshold is a cliff. At
    8,500 euro, exactly where the tax begins, 153 euro of the sum are lost at once, and an employee needs
    186 euro more to be back where he was. -/
theorem cliff_at_8500 :
    (∀ a, 8500 < a → a ≤ 8685 → leftWithSum (100 * a) < leftWithSum 850000) ∧
    leftWithSum 850000 < leftWithSum 868600 := by
  constructor
  · intro a h h'
    have e : leftWithSum 850000 = 9103500000 := by decide
    rw [e]
    unfold leftWithSum left untaxedSum employeeTax workCredit workBonus furtherCredit ratio euro
    rw [gross_eq]
    repeat' split
    all_goals omega
  · decide

/-- What the measures outside the code do to the step at 15,000 euro. L. 234/2021, art. 1, comma 3, lowered
    the ceiling of the *trattamento integrativo* to 15,000 euro of income; up to 28,000 it is paid only as far
    as the credits exceed the gross tax, which the credit for work alone never does. So an employee
    without other credits loses the whole of it there. Let `basic` be its amount, in units. The step is a
    loss exactly if it is more than 1,070.70 euro (rounded up): then the fall of the tax does not make up
    for it and for the lower percentage of the sum. -/
theorem loss_at_15000_iff (basic : Nat) :
    leftWithSum 1500100 < leftWithSum 1500000 + basic ↔ 1070699000 < basic := by
  have a : leftWithSum 1500000 = 14300000000 := by decide
  have b : leftWithSum 1500100 = 15370699000 := by decide
  rw [a, b]; omega

/-- The yearly *trattamento integrativo* up to 15,000 euro of income, for a whole year of work.
    [DL:2020:3 art. 1] «di importo pari a 600 euro per l'anno 2020 e a 1.200 euro a decorrere dall'anno 2021,
    se il reddito complessivo non e' superiore a 15.000 euro» -/
def supplement : Nat := 1200 * euro

/-- FINDING: it is more than the threshold of `loss_at_15000_iff`. An employee without other credits who
    earns 15,001 euro instead of 15,000 has over 129 euro less, although the income tax itself falls. -/
theorem one_euro_more_costs_129 :
    leftWithSum 1500100 + 129 * euro < leftWithSum 1500000 + supplement := by decide

/-- At 20,000 euro the sum gives way to the further credit. For a whole year of work this never hurts: the
    sum is at most 960 euro, the credit 1,000. -/
theorem sum_below_credit (work yearly x : Nat) (h : work ≤ x) (hy : work ≤ yearly) :
    untaxedSum work yearly x ≤ 960 * euro ∧ furtherCredit 2000100 = 1000 * euro := by
  refine ⟨?_, by decide⟩
  unfold untaxedSum euro
  repeat' split
  all_goals omega

/-- FINDING: for part of the year it does hurt. The credit is proportioned to the period of work, the sum is
    not. Who earns 20,000 euro in 180 days gets 960 euro; one euro more, and the credit is about 493. -/
theorem part_year_cliff_at_20000 :
    untaxedSum 2000000 4055555 2000000 = 960 * euro ∧
    furtherCredit 2000100 * 180 / 365 < 494 * euro := by decide

/-! ## Credits for dependants -/

/-- [DLGS:2026:117 art. 12] «non superiore a euro 2.840,51, al lordo degli oneri deducibili. Per i figli di eta' non superiore a ventiquattro anni il limite di reddito complessivo di cui al primo periodo e' elevato a euro 4.000.» -/
def isDependant (ownIncome : Nat) (childUpTo24 : Bool) : Prop :=
  ownIncome ≤ if childUpTo24 then 400000 else 284051

instance (i : Nat) (c : Bool) : Decidable (isDependant i c) := by unfold isDependant; infer_instance

/-- Credit for the spouse, whole year.
    [DLGS:2026:117 art. 12] «euro 800, diminuiti del prodotto tra euro 110 e l'importo corrispondente al rapporto fra reddito complessivo e euro 15.000, se il reddito complessivo non supera euro 15.000»
    «La detrazione spetta per la parte corrispondente al rapporto tra l'importo di euro 80.000, diminuito del reddito complessivo, ed euro 40.000»
    «Se i rapporti di cui al comma 1, lettera a), numeri 1) e 3), sono uguali a zero, la detrazione non compete.»

    FINDING: read to the letter, the last rule denies the credit to a taxpayer without any income, since
    the ratio of number 1) is then zero, while with one cent he would have 800 euro of it. (The other ratios are
    cut to four decimals; whether a ratio is zero is taken before the cut.) It has no
    effect on his own tax, which is zero anyway. -/
def spouseCredit (x : Nat) : Nat :=
  let r1 := ratio x 1500000
  let r3 := ratio (8000000 - x) 4000000
  if x ≤ 1500000 then (if x = 0 then 0 else 800 * euro - 11000 * r1)
  else if x ≤ 4000000 then 690 * euro
  else if x ≤ 8000000 then 69000 * r3
  else 0

/-- [DLGS:2026:117 art. 12] «1) euro 10, se il reddito complessivo e' superiore a euro 29.000 ma non a euro 29.200; 2) euro 20, se il reddito complessivo e' superiore a euro 29.200 ma non a euro 34.700; 3) euro 30, se il reddito complessivo e' superiore a euro 34.700 ma non a euro 35.000; 4) euro 20, se il reddito complessivo e' superiore a euro 35.000 ma non a euro 35.100; 5) euro 10, se il reddito complessivo e' superiore a euro 35.100 ma non a euro 35.200» -/
def spouseBonus (x : Nat) : Nat :=
  (if x ≤ 2900000 then 0 else if x ≤ 2920000 then 10 else if x ≤ 3470000 then 20
   else if x ≤ 3500000 then 30 else if x ≤ 3510000 then 20 else if x ≤ 3520000 then 10 else 0) * euro

theorem no_income_no_spouse_credit : spouseCredit 0 = 0 ∧ spouseCredit 1 = 800 * euro := by decide

/-- The spouse credit joins without a jump at 15,000 and 40,000 euro and runs out at 80,000. -/
theorem spouseCredit_joins :
    spouseCredit 1500000 = 690 * euro ∧ spouseCredit 1500001 = 690 * euro ∧
    spouseCredit 4000000 = 690 * euro ∧ spouseCredit 4000001 = 689931000 ∧
    spouseCredit 8000000 = 0 := by decide

/-- At 35,000 euro an employee with a dependent spouse loses 75 euro at one go: 65 for work, 10 for the
    spouse. -/
theorem spouse_deepens_the_cliff :
    (workBonus 3500000 + spouseBonus 3500000) - (workBonus 3500100 + spouseBonus 3500100) = 75 * euro := by
  decide

/-- Credit for each of `n + 1` children with a right to it, before the division between the parents.
    [DLGS:2026:117 art. 12] «euro 950 per ciascun figlio»
    «La detrazione spetta per la parte corrispondente al rapporto tra l'importo di euro 95.000, diminuito del reddito complessivo, ed euro 95.000. In presenza di piu' figli che danno diritto alla detrazione, l'importo di euro 95.000 e' aumentato per tutti di euro 15.000 per ogni figlio successivo al primo.»
    «Se i rapporti di cui al comma 1, lettere c) e d), sono pari a zero, minori di zero o uguali a uno, le detrazioni non competono.»
    Only children from 21 to 29 years, or older ones with a disability, count; the article names no younger ones. -/
def childLimit (n : Nat) : Nat := 9500000 + 1500000 * n

def childCredit (n x : Nat) : Nat :=
  let r := ratio (childLimit n - x) (childLimit n)
  if r = 10000 then 0 else 95000 * r

/-- [DLGS:2026:117 art. 12] «euro 750, da ripartire pro quota tra coloro che hanno diritto alla detrazione, per ciascun ascendente che conviva con il contribuente. La detrazione spetta per la parte corrispondente al rapporto tra l'importo di euro 80.000, diminuito del reddito complessivo, ed euro 80.000.» -/
def ascendantCredit (x : Nat) : Nat :=
  let r := ratio (8000000 - x) 8000000
  if r = 10000 then 0 else 75000 * r

/-- A further child never lowers the credit for the others (for a taxpayer with some income). -/
theorem childCredit_mono (n x : Nat) (hx : 0 < x) : childCredit n x ≤ childCredit (n + 1) x := by
  have hlt : ∀ L, 0 < L → ratio (L - x) L < 10000 := by
    intro L hp
    unfold ratio
    rw [Nat.div_lt_iff_lt_mul hp]
    omega
  have hp : ∀ m, 0 < childLimit m := by intro m; unfold childLimit; omega
  have hd : childLimit (n + 1) = childLimit n + 1500000 := by unfold childLimit; omega
  have hmono : ratio (childLimit n - x) (childLimit n) ≤
      ratio (childLimit (n + 1) - x) (childLimit (n + 1)) := by
    have hq := hlt _ (hp n)
    have hL := hp n
    rw [hd]
    generalize childLimit n = L at *
    have hm := Nat.div_mul_le_self ((L - x) * 10000) L
    unfold ratio at *
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_add]
    generalize (L - x) * 10000 / L = q at *
    have hq' : q * 1500000 ≤ 10000 * 1500000 := Nat.mul_le_mul_right _ (Nat.le_of_lt hq)
    rcases Nat.lt_or_ge L x with k | k
    · have z : L - x = 0 := by omega
      rw [z] at hm
      have : q = 0 := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · exact h0
        · have := Nat.mul_pos h0 hL
          omega
      subst this
      simp
    · have g : (L + 1500000 - x) * 10000 = (L - x) * 10000 + 10000 * 1500000 := by
        rw [show L + 1500000 - x = (L - x) + 1500000 by omega, Nat.add_mul]
      rw [g]
      exact Nat.add_le_add hm hq'
  have e : ∀ m, childCredit m x = 95000 * ratio (childLimit m - x) (childLimit m) := by
    intro m
    unfold childCredit
    exact ite_eq_right (Nat.ne_of_lt (hlt _ (hp m)))
  rw [e, e]
  exact Nat.mul_le_mul_left _ hmono

/-! ## The ceiling on deductible expenses of high incomes -/

/-- Children of the household who are dependants, for the coefficient. -/
structure Household where
  children : Nat
  disabledChild : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2026:117 art. 18] «a) 0,50, se nel nucleo familiare non sono presenti figli» […] «b) 0,70, se nel nucleo familiare e' presente un figlio» […] «c) 0,85, se nel nucleo familiare sono presenti due figli» […] «d) 1, se nel nucleo familiare sono presenti piu' di due figli che si trovano nelle condizioni previste dall'articolo 12, comma 2, o almeno un figlio con disabilita' accertata» In hundredths. -/
def Household.coefficient (h : Household) : Nat :=
  if h.disabledChild then 100
  else match h.children with
    | 0 => 50
    | 1 => 70
    | 2 => 85
    | _ => 100

/-- Largest amount of expenses that count, in cents; `none` up to 75,000 euro.
    [DLGS:2026:117 art. 18] «se il reddito complessivo del contribuente e' superiore a euro 75.000 e non superiore a euro 100.000; b) 8.000 euro, se il reddito complessivo del contribuente e' superiore a euro 100.000.» -/
def expenseCeiling (h : Household) (x : Nat) : Option Nat :=
  if x ≤ 7500000 then none
  else some ((if x ≤ 10000000 then 14000 else 8000) * h.coefficient)

/-- Credit for expenses `e` that fall under the ceiling and are credited at 19 per cent, in units.
    [DLGS:2026:117 art. 14] «Dall'imposta lorda si detrae un importo pari al 19 per cento dei seguenti oneri»
    [DLGS:2026:117 art. 18] «Per i contribuenti titolari di un reddito complessivo superiore a euro 200.000 e' diminuito di un importo pari a euro 440 l'ammontare della detrazione dall'imposta lorda»
    The two parts are joined by art. 14, comma 8, which lets the credit run out between 120,000 and 240,000 euro:
    [DLGS:2026:117 art. 14] «b) per la parte corrispondente al rapporto tra l'importo di euro 240.000, diminuito del reddito complessivo, ed euro 120.000, qualora il reddito complessivo sia superiore a euro 120.000»
    No rounding of this ratio is laid down.
    Not modelled: the expenses of art. 14, comma 10, which keep the whole credit (interest on some loans, nursery
    fees, medical expenses), the other expenses outside the ceiling (art. 18, commi 4 and 5), and other rates. -/
def expenseCredit (h : Household) (x e : Nat) : Nat :=
  let counted := match expenseCeiling h x with
    | none => e
    | some c => min e c
  (if x ≤ 12000000 then counted * 1900 else counted * 1900 * (24000000 - x) / 12000000) -
    if 20000000 < x then 440 * euro else 0

/-- From 240,000 euro nothing is left of the credit, whatever the expenses and the household. -/
theorem expenseCredit_runs_out (h : Household) (x e : Nat) (hx : 24000000 ≤ x) : expenseCredit h x e = 0 := by
  have a : ¬ x ≤ 12000000 := by omega
  have b : 24000000 - x = 0 := by omega
  simp [expenseCredit, a, b]

/-- FINDING: the cut of 440 euro meets a credit that is already small. Above 200,000 euro a taxpayer without
    children has at most 4,000 euro of such expenses that count and a third of the credit of 760 euro, which is
    less than 440: he has nothing left. Even with three children at most 67 euro are left. -/
theorem nothing_left_above_200000 (x e : Nat) (hx : 20000000 < x) :
    expenseCredit ⟨0, false⟩ x e = 0 ∧ expenseCredit ⟨3, false⟩ x e ≤ 67 * euro := by
  have a : ¬ x ≤ 7500000 := by omega
  have b : ¬ x ≤ 10000000 := by omega
  have c : ¬ x ≤ 12000000 := by omega
  have key : ∀ k m : Nat, m ≤ k → m * 1900 * (24000000 - x) / 12000000 ≤ k * 1900 * 4000000 / 12000000 := by
    intro k m h
    exact Nat.div_le_div_right (Nat.mul_le_mul (Nat.mul_le_mul_right _ h) (by omega))
  have k1 := key 400000 (min e (8000 * 50)) (Nat.min_le_right _ _)
  have k2 := key 800000 (min e (8000 * 100)) (Nat.min_le_right _ _)
  constructor
  · simp only [expenseCredit, expenseCeiling, Household.coefficient, a, b, c, hx, euro, ↓reduceIte,
      Bool.false_eq_true]
    omega
  · simp only [expenseCredit, expenseCeiling, Household.coefficient, a, b, c, hx, euro, ↓reduceIte,
      Bool.false_eq_true]
    omega

/-- Net tax on a high income with such expenses; above 50,000 euro no work credit is left. -/
def highIncomeTax (h : Household) (x e : Nat) : Nat := gross x - expenseCredit h x e

/-- FINDING: the ceiling falls in steps, not slices. For a taxpayer without children who has 7,000 euro of
    such expenses, going over 100,000 euro costs 570 euro of tax, and at 43 % the next 1,000 euro of
    income only pay for that; with three children and 14,000 euro of expenses it is 2,000 euro. -/
theorem cliff_at_100000 :
    left (fun x => highIncomeTax ⟨0, false⟩ x 700000) 10000000 =
      left (fun x => highIncomeTax ⟨0, false⟩ x 700000) 10100000 ∧
    left (fun x => highIncomeTax ⟨3, false⟩ x 1400000) 10000000 =
      left (fun x => highIncomeTax ⟨3, false⟩ x 1400000) 10200000 := by decide

/-- In between he is always worse off than at 100,000. -/
theorem cliff_at_100000_interval (x : Nat) (h : 10000000 < x) (h' : x < 10100000) :
    left (fun x => highIncomeTax ⟨0, false⟩ x 700000) x <
      left (fun x => highIncomeTax ⟨0, false⟩ x 700000) 10000000 := by
  have h4 : x ≤ 12000000 := by omega
  have e : left (fun x => highIncomeTax ⟨0, false⟩ x 700000) 10000000 = 66130000000 := by
    decide
  have c : expenseCredit ⟨0, false⟩ x 700000 = 760000000 := by
    have h1 : ¬ x ≤ 7500000 := by omega
    have h2 : ¬ x ≤ 10000000 := by omega
    have h3 : ¬ 20000000 < x := by omega
    simp [expenseCredit, expenseCeiling, Household.coefficient, h1, h2, h3, h4]
  rw [e]
  show ((x * 10000 : Nat) : Int) - ((gross x - expenseCredit ⟨0, false⟩ x 700000 : Nat) : Int) < _
  rw [c, gross_eq, ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

/-- At 75,000 euro the loss has no bound of its own: it is 19 per cent of all that exceeds the ceiling. -/
theorem loss_at_75000 (h : Household) (e : Nat) (he : 14000 * h.coefficient ≤ e) :
    expenseCredit h 7500000 e = expenseCredit h 7500001 e + (e - 14000 * h.coefficient) * 1900 := by
  have a : expenseCredit h 7500000 e = e * 1900 := by simp [expenseCredit, expenseCeiling]
  have b : expenseCredit h 7500001 e = 14000 * h.coefficient * 1900 := by
    simp [expenseCredit, expenseCeiling, Nat.min_eq_right he]
  rw [a, b]; omega

end ItalianLaw.Tax.PersonalIncomeTax
