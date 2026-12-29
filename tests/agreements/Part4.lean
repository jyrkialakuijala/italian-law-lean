import ItalianLaw

open ItalianLaw ItalianLaw.Core

/-! ## C076: sale by instalments, reserved title, one missed instalment of 1/4 of the price -/
theorem C076_shelter_of_1525_does_not_apply :
    Civil.Sale.terminationForMissed (euros 3200) [euros 800] ≠ some false := by decide
theorem C076_express_clause_works : Civil.Breach.expressClauseTerminates true true = true := by decide
theorem C076_risk_on_buyer_title_with_seller :
    (Civil.Sale.ReservedTitle.mk true false).buyerBearsRisk = true ∧
    (Civil.Sale.ReservedTitle.mk true false).buyerOwns = false ∧
    (Civil.Sale.ReservedTitle.mk true true).buyerOwns = true := by decide

/-! ## C077: language course, consumer; no term is on the list of art. 33, no imbalance established -/
theorem C077_terms_stand :
    (Business.Consumers.Term.mk none .unassessed .denied false false false).void = some false := by decide
theorem C077_legal_interest (l : BasisPoints) :
    Civil.Interest.conventionalRate l none true = l := rfl

/-! ## C079: exclusive venue in Milan, consumer resident in Bergamo (letter u) -/
theorem C079_venue_void :
    (Business.Consumers.Term.mk (some .u) .unassessed .denied false false false).void = some true := by decide

/-! ## C081: penalty for delay between enterprises, 0.5 % a day up to 10 %, further damage agreed -/
theorem C081_penalty_stands (damage : NatCents) :
    let p : Civil.Contract.Penalty := ⟨applyBpsFloor (euros 120000) 1000, true, true⟩
    p.amount = euros 12000 ∧ p.due damage = max (euros 12000) damage ∧
    p.togetherWithPerformance = true ∧ p.reduced false false 0 = euros 12000 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  show max (applyBpsFloor (euros 120000) 1000) damage = _
  rw [show applyBpsFloor (euros 120000) 1000 = euros 12000 by decide]
theorem C081_penalty_limits_no_liability (f : Fault) (damage : NatCents) :
    Civil.Contract.Penalty.limitsLiabilityVoidly
      ⟨applyBpsFloor (euros 120000) 1000, true, true⟩ f damage = false := by
  cases h : Civil.Contract.Penalty.limitsLiabilityVoidly
      ⟨applyBpsFloor (euros 120000) 1000, true, true⟩ f damage with
  | false => rfl
  | true => simp [Civil.Contract.penalty_collides_with_1229] at h

/-! ## C085: limitation of all rights shortened to two years -/
theorem C085_limitation_pact_void (d : Bool) (f : Finding) :
    Civil.Limitation.pactValid .limitation d f = some false := rfl

/-! ## C088: loan at 4 % a month (48 % a year); not decided, since the usury threshold is an input -/
theorem C088_void_iff_above_threshold (t : BasisPoints) :
    Business.Finance.rateDue (400 * 12) (400 * 12) t .denied = some 0 ↔ t < 400 * 12 := by
  simp only [Business.Finance.rateDue, BasisPoints, Finding.decide] at *; split <;> simp <;> omega

/-! ## C089: consumer loses the deposit, professional gives back only the single sum (letter e) -/
theorem C089_deposit_clause_void :
    (Business.Consumers.Term.mk (some .e) .unassessed .denied false false false).void = some true := by decide
theorem C089_double_would_be_due :
    Civil.Contract.penitentialBalance (euros 1500) .receiver = (euros 1500 : Nat) := by decide

/-! ## C091: all works passed on to the subcontractor (420 000 euros of contract, whatever the price paid) -/
theorem C091_integral_subcontract_void (main mainSub : Nat) :
    Public.Procurement.subcontractVoid false (euros 420000) (euros 420000) main mainSub :=
  Or.inl (Nat.le_refl _)
theorem C091_main_category_void (main : Nat) (h : 0 < main) :
    Public.Procurement.subcontractVoid false (euros 420000) (euros 389000) main main :=
  Or.inr (by omega)

/-! ## C093: swimming pool, consumer; no term is on the list of art. 33, no imbalance established -/
theorem C093_terms_stand :
    (Business.Consumers.Term.mk none .unassessed .denied false false false).void = some false := by decide

/-! ## C096: the fourth week of leave paid instead of taken -/
theorem C096_fourth_week_not_payable :
    Labour.WorkingTime.payableLeaveDays 28 21 false = 0 ∧ ¬ Labour.WorkingTime.leaveTaken 21 0 := by
  refine ⟨by decide, ?_⟩
  simp [Labour.WorkingTime.leaveTaken]

/-! ## C097: sixty days between enterprises, ECB rate + 8 points, 40 euros. Gross unfairness: denied, as
    nothing in the text points to it; left unassessed the model gives `none`. -/
theorem C097_sixty_days_stand (sme all : Bool) :
    (Civil.Interest.TermClause.mk 60 true false false false sme all .denied).validByDecree = some true ∧
    (Civil.Interest.TermClause.mk 60 true false false false sme all .unassessed).presumedUnfair = false ∧
    (Civil.Interest.TermClause.mk 60 true false false false sme all .unassessed).validByDecree = none := by
  cases sme <;> cases all <;> decide
theorem C097_rate_and_costs (r : BasisPoints) :
    Civil.Interest.latePaymentRate r = r + 800 ∧ Civil.Interest.recoveryCosts 0 = euros 40 :=
  ⟨rfl, by decide⟩

/-! ## C100: electrical works, 15 % of the contract, nothing of the main category -/
theorem C100_subcontract_valid (main : Nat) :
    ¬ Public.Procurement.subcontractVoid false (euros 1400000) (euros 210000) main 0 := by
  simp [Public.Procurement.subcontractVoid, euros]
theorem C100_small_enterprise_share :
    Public.Procurement.smallEnterpriseShareMet (euros 210000) (euros 210000) := by
  simp [Public.Procurement.smallEnterpriseShareMet, euros]
