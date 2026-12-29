import ItalianLaw

/-! Blind matching of agreements C001–C025 with the model. Only decided parts are encoded. -/

open ItalianLaw ItalianLaw.Core

/-! ## C003: overtime, 40 + at most 8 hours, at most 200 hours in the year, no collective agreement -/

open Labour.WorkingTime in
/-- 200 hours agreed with the worker: every distribution within the agreement is lawful. -/
theorem C003_overtime (weeks : List Nat) (h : yearlyOvertime weeks ≤ 200) :
    overtimeLawful true weeks := Or.inr ⟨rfl, by omega⟩

open Labour.WorkingTime in
/-- No week above 48 hours: the average holds for any number of weeks at the limit. -/
theorem C003_average (n : Nat) : Period.averageLawful ⟨7 * n, 0, 48 * 60 * n, 0⟩ := by
  unfold Period.averageLawful; simp only [Nat.sub_zero]; omega

open Labour.WorkingTime in
/-- Eleven hours of rest within the 24 and a break of 30 minutes make a lawful shift. -/
theorem C003_shift (s : Shift) (rest : 660 ≤ s.gapAfter) (day : s.length + 660 ≤ 1440)
    (pause : 360 < s.worked → 30 ≤ s.breaks) : s.lawful :=
  ⟨⟨rest, day⟩, fun h => by have := pause h; omega⟩

open Labour.WorkingTime in
/-- A week of 48 hours on six days with a free Sunday. -/
theorem C003_week : let l := List.replicate 5 ⟨510, 30, 930⟩ ++ [⟨510, 30, 930 + 1440⟩]
    Roster 1 l ∧ totalWorked l = 48 * 60 := by decide

/-! ## C005: 850 euros a month asked, 600 in the registered contract -/

/-- The 250 euros above the registered rent can be claimed back, up to six months after the return. -/
theorem C005_rent_above_registered (returned action : Date)
    (h : action ≤ plainExpiry returned (.months 6)) :
    Civil.Leases.claimBack (euros 850) (euros 600) returned action = euros 250 := by
  simp only [Civil.Leases.claimBack, h, ite_true]; decide

/-! ## C006: shop, five years, no compensation for goodwill -/

theorem C006_term_stands : Civil.Leases.freeTerms .business (euros 300000) false = true ∧
    Civil.Leases.duration true .business (some 5) = 5 := by decide

theorem C006_goodwill_waived : ∀ arises, Civil.Leases.goodwillDue arises true .business false (some 0) = 0 := by decide

/-! ## C008: confirmatory deposit of 3000 euros -/

/-- The seller keeps 3000; the buyer gets 6000, of which 3000 is his own money. -/
theorem C008_deposit :
    Civil.Contract.confirmatoryBalance (euros 3000) .giver = -(euros 3000 : Int) ∧
    Civil.Contract.confirmatoryBalance (euros 3000) .receiver = (euros 6000 : Int) - euros 3000 := by
  decide

/-- Clause 6: claiming under the general rules, the innocent party is not limited to the deposit. -/
theorem C008_general_rules (damage : NatCents) :
    damage ≤ Civil.Contract.bestWithDeposit (euros 3000) damage := Nat.le_max_right _ _

/-! ## C012: dismissal at will against two months of pay (four half-months) -/

open Labour.Dismissal in
theorem C012_regime : Hiring.covered ⟨false, ⟨2026, 3, 16⟩, false, false⟩ ∧
    Workforce.size ⟨false, 11, 11, 11⟩ = .small := by
  refine ⟨⟨rfl, Or.inl ?_⟩, ?_⟩ <;> decide

open Labour.Dismissal in
/-- Two months in settlement of everything are below the least award for a dismissal without a
    justified reason (three months). -/
theorem C012_sum_below_least : ¬ (remedy .small .unjustified).admits 4 := by
  simp [remedy, Remedy.admits]

/-! ## C014: eighteen months to replace an absent colleague -/

open Labour.Contracts in
theorem C014_ground (agreementProvides : Bool) :
    Ground.valid agreementProvides ⟨2026, 3, 30⟩ .replacement = true := by
  cases agreementProvides <;> decide

open Labour.Contracts in
theorem C014_duration : (Span.months 18).lastDay ⟨2026, 3, 31⟩ = ⟨2027, 9, 30⟩ ∧
    history [.contract 0 18 true] .start = some ⟨18, 18, 18, 0⟩ ∧
    history [.contract 0 18 false] .start = none := by decide

open Labour.Contracts in
theorem C014_quota : temporaryStaffLawful 90 95 6 0 := by decide

/-! ## C015: partial results only (deposit and withdrawal by the tenant are not in the model) -/

theorem C015_partial_term : Civil.Leases.duration false .dwelling (some 4) = 4 ∧
    Civil.Leases.landlordCanEnd .dwelling 1 true 6 = true ∧
    Civil.Leases.landlordCanEnd .dwelling 1 false 6 = false := by decide

/-! ## C016: partial results only (waiver of the final guarantee, form and traceability are missing) -/

open Public.Procurement in
theorem C016_partial :
    award (printedThreshold .subCentral .suppliesServices) .suppliesServices (euros 38000) = .direct ∧
    penaltyRateAllowed 10 ∧ (∀ v, revision .suppliesServices v = 80 * (v - 500)) ∧
    (⟨2026, 9, 16⟩ : Date) ≤ signingDue true ⟨2026, 9, 7⟩ := by
  refine ⟨by decide, ⟨by decide, by decide⟩, fun _ => rfl, by decide⟩

/-! ## C018: used car between private persons, warranty excluded -/

/-- Clutch and air conditioning were declared: the buyer knew of them. -/
theorem C018_declared_defects (serious recognisable free pact : Bool) :
    Civil.Sale.Defect.warranted ⟨serious, true, recognisable, free, pact, false⟩ = false := by
  cases serious <;> cases recognisable <;> cases free <;> cases pact <;> decide

/-- The seller knows of no other defect, so he is not silent in bad faith and the pact holds. -/
theorem C018_exclusion_holds (serious known recognisable free : Bool) :
    Civil.Sale.Defect.warranted ⟨serious, known, recognisable, free, true, false⟩ = false := by
  cases serious <;> cases known <;> cases recognisable <;> cases free <;> decide

/-! ## C019: pre-emption of the two co-heirs, notified on 16 March 2026, sale on 28 May 2026 -/

theorem C019_preemption_over :
    Civil.Sale.preemptionEnds [some ⟨2026, 3, 16⟩, some ⟨2026, 3, 16⟩] = some ⟨2026, 5, 16⟩ ∧
    (⟨2026, 5, 16⟩ : Date) < ⟨2026, 5, 28⟩ := by decide

/-! ## C020: five weeks of leave, the fifth may be paid -/

open Labour.WorkingTime in
theorem C020_leave_taken : leaveTaken 14 14 := by unfold leaveTaken; omega

open Labour.WorkingTime in
/-- With the four weeks taken, the seven days of the fifth may be paid during the relation; at its end
    everything not taken is paid. -/
theorem C020_fifth_week_payable : payableLeaveDays 35 28 false = 7 ∧
    ∀ taken, payableLeaveDays 35 taken true = 35 - taken := by
  exact ⟨by decide, fun _ => rfl⟩

/-! ## C024: ten per cent of the price kept when the consumer withdraws (letter e of art. 33(2)) -/

open Business.Consumers in
/-- Standard term on a website: negotiation not proved, imbalance not disproved. -/
theorem C024_retention_void : Term.void ⟨some .e, .unassessed, .unassessed, false, false, false⟩ = some true := by decide

/-! C002: fixed term to replace workers on strike -/
theorem C002_strikers :
    (Labour.Contracts.Setting.mk true false false false true).fixedTermForbidden = true := by decide
