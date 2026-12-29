import ItalianLaw.Core.Terms

/-!
# Day arithmetic: adding days and reading the calendar agree

`Core.Date.addDays` goes through the epoch day and back. The lemmas here show that nothing is lost on
the way for dates after year 0, so that the order of two time limits can be proved for every starting
day and not only computed for examples.
-/

namespace ItalianLaw.Public

open ItalianLaw.Core

private theorem yearOfEra_bounds (doe e f g yoe k h : Int) (h0 : 0 ≤ doe) (h1 : doe ≤ 146096)
    (he : e = doe / 1460) (hf : f = doe / 36524) (hg : g = doe / 146096)
    (hy : yoe = (doe - e + f - g) / 365) (hk : k = yoe / 4) (hh : h = yoe / 100) :
    0 ≤ yoe ∧ yoe ≤ 399 ∧ 0 ≤ doe - (365 * yoe + k - h) ∧ doe - (365 * yoe + k - h) ≤ 366 := by
  have a : 0 ≤ yoe := by omega
  have b : yoe ≤ 399 := by omega
  have c : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 := by omega
  have d : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  refine ⟨a, b, ?_, ?_⟩ <;>
  rcases c with c | c | c | c | c <;> rcases d with d | d | d | d <;> omega

/-- The calendar date of an epoch day has that epoch day. The bound is 1 March of year 0. -/
theorem toEpochDays_ofEpochDays (z : Int) (hz : -719468 ≤ z) :
    (Date.ofEpochDays z).toEpochDays = z := by
  obtain ⟨w, hw⟩ : ∃ w, w = z + 719468 := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by omega
  obtain ⟨era, hera⟩ : ∃ era, era = w / 146097 := ⟨_, rfl⟩
  obtain ⟨doe, hdoe⟩ : ∃ doe, doe = w - era * 146097 := ⟨_, rfl⟩
  have h0 : 0 ≤ doe := by omega
  have h1 : doe ≤ 146096 := by omega
  obtain ⟨yoe, hyoe⟩ : ∃ y, y = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 := ⟨_, rfl⟩
  obtain ⟨b1, b2, b3, b4⟩ := yearOfEra_bounds doe _ _ _ yoe _ _ h0 h1 rfl rfl rfl hyoe rfl rfl
  obtain ⟨doy, hdoy⟩ : ∃ x, x = doe - (365 * yoe + yoe / 4 - yoe / 100) := ⟨_, rfl⟩
  rw [← hdoy] at b3 b4
  obtain ⟨mp, hmp⟩ : ∃ x, x = (5 * doy + 2) / 153 := ⟨_, rfl⟩
  have m0 : 0 ≤ mp := by omega
  have m1 : mp ≤ 11 := by omega
  have hd : 0 ≤ doy - (153 * mp + 2) / 5 + 1 := by omega
  have hera0 : 0 ≤ era := by omega
  have hY : 0 ≤ yoe + era * 400 := by omega
  have hE : (yoe + era * 400) / 400 = era := by omega
  have hR : yoe + era * 400 - era * 400 = yoe := by omega
  unfold Date.ofEpochDays Date.toEpochDays
  simp only [← hw, ← hera, ← hdoe, ← hyoe, ← hdoy, ← hmp,
    Int.ofNat_eq_natCast, Int.toNat_of_nonneg hd]
  by_cases hm : mp < 10
  · have c1 : ¬ (mp + 3).toNat ≤ 2 := by omega
    have c2 : (mp + 3).toNat > 2 := by omega
    have c3 : ¬ mp + 3 ≤ 2 := by omega
    have c4 : 0 ≤ mp + 3 := by omega
    have c5 : mp + 3 + -3 = mp := by omega
    simp only [hm, ite_true, c1, c2, c3, ite_false, Int.toNat_of_nonneg c4, c5, Int.add_zero, hE,
      hR]
    omega
  · have c1 : (mp + -9).toNat ≤ 2 := by omega
    have c2 : ¬ (mp + -9).toNat > 2 := by omega
    have c3 : mp + -9 ≤ 2 := by omega
    have c4 : 0 ≤ mp + -9 := by omega
    have c5 : mp + -9 + 9 = mp := by omega
    have c6 : yoe + era * 400 + 1 - 1 = yoe + era * 400 := by omega
    simp only [hm, ite_true, c1, c2, c3, ite_false, Int.toNat_of_nonneg c4, c5, c6, hE, hR]
    omega

/-- Adding `n` days moves the epoch day by `n`. -/
theorem toEpochDays_addDays (d : Date) (n : Int) (h : -719468 ≤ d.toEpochDays + n) :
    (d.addDays n).toEpochDays = d.toEpochDays + n :=
  toEpochDays_ofEpochDays _ h

/-- Dates from the year 1600 on are far enough from the bound of the lemmas above for every time limit
    of the statutes. -/
def Modern (d : Date) : Prop := -135140 ≤ d.toEpochDays

instance (d : Date) : Decidable (Modern d) := inferInstanceAs (Decidable (_ ≤ _))

theorem modern_since_1600 : Modern ⟨1600, 1, 1⟩ := by decide

/-- For modern dates and limits shorter than 1500 years the order of dates is the order of the numbers
    of days. -/
theorem addDays_le_addDays (d : Date) (m n : Int) (hd : Modern d) (hm : -500000 ≤ m) (h : m ≤ n) :
    d.addDays m ≤ d.addDays n := by
  unfold Modern at hd
  show (d.addDays m).toEpochDays ≤ (d.addDays n).toEpochDays
  rw [toEpochDays_addDays d m (by omega), toEpochDays_addDays d n (by omega)]
  omega

theorem addDays_lt_addDays (d : Date) (m n : Int) (hd : Modern d) (hm : -500000 ≤ m) (h : m < n) :
    d.addDays m < d.addDays n := by
  unfold Modern at hd
  show (d.addDays m).toEpochDays < (d.addDays n).toEpochDays
  rw [toEpochDays_addDays d m (by omega), toEpochDays_addDays d n (by omega)]
  omega

/-- A time limit that rolls forward to a day that qualifies ends no earlier than its last day and at
    most `fuel` days later. -/
theorem rollForward_bounds (ok : Date → Bool) (fuel : Nat) (d : Date) (hd : Modern d) :
    d.toEpochDays ≤ (rollForward ok fuel d).toEpochDays ∧
    (rollForward ok fuel d).toEpochDays ≤ d.toEpochDays + fuel := by
  induction fuel generalizing d with
  | zero => simp [rollForward]
  | succ k ih =>
    unfold rollForward
    split
    · omega
    · unfold Modern at *
      have e := toEpochDays_addDays d 1 (by omega)
      have := ih (d.addDays 1) (by omega)
      omega

/-- Backward limits: the last day on or before `d` that satisfies `ok`. -/
def rollBackward (ok : Date → Bool) : Nat → Date → Date
  | 0, d => d
  | fuel + 1, d => if ok d then d else rollBackward ok fuel (d.addDays (-1))

theorem rollBackward_bounds (ok : Date → Bool) (fuel : Nat) (d : Date) (hf : (fuel : Int) ≤ 1000)
    (hd : -300000 ≤ d.toEpochDays - fuel) :
    (rollBackward ok fuel d).toEpochDays ≤ d.toEpochDays ∧
    d.toEpochDays - fuel ≤ (rollBackward ok fuel d).toEpochDays := by
  induction fuel generalizing d with
  | zero => simp [rollBackward]
  | succ k ih =>
    unfold rollBackward
    split
    · omega
    · have e := toEpochDays_addDays d (-1) (by omega)
      have := ih (d.addDays (-1)) (by omega) (by omega)
      omega

/-! ## Procedural limits and the suspension in August -/

/-- Last day of a procedural limit with the suspension in August, before holidays are considered.
    [L:1969:742 art. 1] «Il decorso dei termini processuali relativi alle giurisdizioni ordinarie ed a
    quelle amministrative e' sospeso di diritto dal 1º al 31 agosto di ciascun anno, e riprende a decorrere
    dalla fine del periodo di sospensione. Ove il decorso abbia inizio durante il periodo di sospensione,
    l'inizio stesso e' differito alla fine di detto periodo.»

    A limit that reaches 1 August ends 31 days later. Reading adopted: this holds for limits in months too, for
    which the article does not say how the suspended days are added.
    Meant for limits shorter than eleven months, which meet one August at most. Whether the suspension applies
    at all is an argument of the functions below: [L:1969:742 art. 3] «In materia civile, l'articolo 1 non si
    applica» to some cases, and [L:1969:742 art. 5] «In materia amministrativa, l'articolo 1 non si
    applica nel procedimento per la sospensione della esecuzione del provvedimento impugnato.» -/
def suspendedLastDay (start : Date) (s : Span) : Date :=
  let from' : Date := if start.month = 8 then ⟨start.year, 8, 31⟩ else start
  let august : Date := ⟨if from'.month < 8 then from'.year else from'.year + 1, 8, 1⟩
  let last := s.lastDay from'
  if august ≤ last then last.addDays 31 else last

/-- Expiry of a limit for a procedural act: with or without the suspension, and moved from Saturdays and
    holidays to the next working day. -/
def judicialExpiry (suspended : Bool) (start : Date) (s : Span) : Date :=
  nextProceduralDay (if suspended then suspendedLastDay start s else s.lastDay start)

/-- The `n`-th day before `day`, as an epoch day. With the suspension the days of August are not counted:
    the count starts before August if `day` lies in it, and passes over its 31 days if it reaches it.
    [L:1969:742 art. 1] «Il decorso dei termini processuali relativi alle giurisdizioni ordinarie ed a quelle
    amministrative e' sospeso di diritto dal 1º al 31 agosto di ciascun anno». Reading adopted: the rule holds for
    limits that run backwards too, since it makes no difference. For limits of up to eleven months. -/
def countedBack (suspended : Bool) (n : Nat) (day : Date) : Int :=
  let from' : Int := day.toEpochDays - (if suspended && day.month == 8 then (day.day - 1 : Nat) else 0)
  let augustEnd : Int := (⟨if day.month ≤ 8 then day.year - 1 else day.year, 8, 31⟩ : Date).toEpochDays
  if suspended && decide (from' - n ≤ augustEnd) then from' - n - 31 else from' - n

theorem countedBack_bounds (suspended : Bool) (n : Nat) (day : Date) (hd : day.day ≤ 31) :
    countedBack suspended n day ≤ day.toEpochDays - n ∧
    day.toEpochDays - n - 61 ≤ countedBack suspended n day := by
  unfold countedBack
  simp only
  split <;> split <;> omega

/-- A longer limit counts back at least as many more days. -/
theorem countedBack_apart (suspended : Bool) (m k : Nat) (day : Date) :
    countedBack suspended (m + k) day + k ≤ countedBack suspended m day := by
  unfold countedBack
  generalize (day.toEpochDays - _ : Int) = a
  generalize Date.toEpochDays _ = b
  cases suspended with
  | false => simp; omega
  | true =>
      simp only [Bool.true_and, decide_eq_true_eq]
      split <;> split <;> omega

/-- Day before 1 September is 31 July; a hearing in August counts from 1 August. -/
theorem countedBack_over_august :
    Date.ofEpochDays (countedBack true 1 ⟨2027, 9, 1⟩) = ⟨2027, 7, 31⟩ ∧
    Date.ofEpochDays (countedBack true 1 ⟨2027, 9, 2⟩) = ⟨2027, 9, 1⟩ ∧
    Date.ofEpochDays (countedBack true 1 ⟨2027, 8, 20⟩) = ⟨2027, 7, 31⟩ ∧
    Date.ofEpochDays (countedBack false 1 ⟨2027, 9, 1⟩) = ⟨2027, 8, 31⟩ := by decide +kernel

/-- Last useful day of a limit counted back from `day`, brought forward to a day that satisfies `ok`. -/
def backwardExpiry (ok : Date → Bool) (suspended : Bool) (n : Nat) (day : Date) : Date :=
  rollBackward ok 10 (Date.ofEpochDays (countedBack suspended n day))

theorem backwardExpiry_bounds (ok : Date → Bool) (suspended : Bool) (n : Nat) (day : Date)
    (h : Modern day) (hd : day.day ≤ 31) (hn : n ≤ 1000) :
    (backwardExpiry ok suspended n day).toEpochDays ≤ countedBack suspended n day ∧
    countedBack suspended n day - 10 ≤ (backwardExpiry ok suspended n day).toEpochDays := by
  unfold Modern at h
  have b := countedBack_bounds suspended n day hd
  have e := toEpochDays_ofEpochDays (countedBack suspended n day) (by omega)
  have r := rollBackward_bounds ok 10 (Date.ofEpochDays (countedBack suspended n day)) (by decide) (by omega)
  unfold backwardExpiry
  omega

/-- A limit in days is never shorter than its number of days: suspension and holidays only add. -/
theorem judicialExpiry_covers (suspended : Bool) (start : Date) (n : Nat) (h : Modern start) (hd : start.day ≤ 31) :
    start.toEpochDays + n ≤ (judicialExpiry suspended start (.days n)).toEpochDays := by
  unfold Modern at h
  have key : ∀ d : Date, start.toEpochDays + n ≤ d.toEpochDays →
      start.toEpochDays + n ≤ (nextProceduralDay d).toEpochDays := fun d hd' => by
    have := (rollForward_bounds (fun x => !x.isHolidayIT && x.dayOfWeek != .saturday) 10 d
      (by unfold Modern; omega)).1
    unfold nextProceduralDay; omega
  unfold judicialExpiry
  apply key
  cases suspended with
  | false =>
    show _ ≤ (start.addDays n).toEpochDays
    rw [toEpochDays_addDays _ _ (by omega)]; omega
  | true =>
    show _ ≤ (suspendedLastDay start (.days n)).toEpochDays
    obtain ⟨f, hf⟩ : ∃ f : Date, f = if start.month = 8 then ⟨start.year, 8, 31⟩ else start := ⟨_, rfl⟩
    have hs : start.toEpochDays ≤ f.toEpochDays := by
      subst hf; split
      · next m => unfold Date.toEpochDays; simp [m]; omega
      · omega
    have e := toEpochDays_addDays f n (by omega)
    have g := toEpochDays_addDays (f.addDays n) 31 (by omega)
    unfold suspendedLastDay
    simp only [← hf, Span.lastDay]
    generalize (⟨if f.month < 8 then f.year else f.year + 1, 8, 1⟩ : Date) = august
    by_cases c : august ≤ f.addDays n
    · simp only [c, ite_true]; omega
    · simp only [c, ite_false]; omega

end ItalianLaw.Public
