import ItalianLaw

open ItalianLaw.Core
open ItalianLaw

/-! ## C052: office lease of four years; the least term is six -/
theorem C052_four_years_below_least_term :
    (4 : Nat) < Civil.Leases.leastTerm .selfEmployment ∧
    Civil.Leases.duration false .selfEmployment (some 4) = 6 ∧
    Civil.Leases.duration false .selfEmployment (some 4) ≠ 4 := by decide

/-! ## C053: consent to online processing given by a boy of thirteen alone -/
theorem C053_consent_belongs_to_parents :
    completedAgeYears ⟨2012, 11, 20⟩ ⟨2026, 10, 5⟩ = 13 ∧
    Public.DataAndTransparency.consentBy ⟨2012, 11, 20⟩ ⟨2026, 10, 5⟩ = .parents := by decide

/-! ## C059: dwelling, refusal of renewal at the first expiry with six months of notice and no ground -/
theorem C059_no_refusal_without_ground :
    Civil.Leases.landlordCanEnd .dwelling 1 false 6 = false ∧
    Civil.Leases.landlordCanEnd .dwelling 1 true 6 = true := by decide

/-! ## C061: new washing machine sold to a consumer, seller's liability cut to twelve months -/
theorem C061_liability_is_two_years :
    Business.Consumers.Sale.liabilityMonths ⟨⟨2026, 1, 21⟩, ⟨2026, 1, 28⟩, false, 0, none⟩ = 24 ∧
    (12 : Nat) < Business.Consumers.Sale.liabilityMonths
      ⟨⟨2026, 1, 21⟩, ⟨2026, 1, 28⟩, false, 0, none⟩ := by decide

/-! ## C067: fourteen months, no reason of art. 19 stated, no collective agreement on the matter -/
theorem C067_converts_to_indefinite_term :
    Labour.Contracts.Ground.valid false ⟨2026, 2, 27⟩ .none = false ∧
    (⟨2026, 3, 2⟩ : Date).addMonths 13 < ⟨2027, 4, 30⟩ ∧
    Labour.Contracts.history
      [.contract 0 14 (Labour.Contracts.Ground.valid false ⟨2026, 2, 27⟩ .none)] .start = none := by
  decide

/-! ## C072: penalty for delay as the only remedy, intent and gross fault included. Cap: 6 % of 90 000 euros -/
theorem C072_limit_void_for_intent_and_gross_fault :
    Civil.Breach.exclusionVoid .debtor .intent false = true ∧
    Civil.Breach.exclusionVoid .debtor .gross false = true := by decide

theorem C072_penalty_cap_void_beyond_it (damage : NatCents) (h : 540000 < damage) :
    applyBpsFloor (euros 90000) 600 = 540000 ∧
    Civil.Contract.Penalty.limitsLiabilityVoidly ⟨540000, false, true⟩ .intent damage = true ∧
    Civil.Contract.Penalty.limitsLiabilityVoidly ⟨540000, false, true⟩ .gross damage = true :=
  ⟨by decide, (Civil.Contract.penalty_collides_with_1229 _ _ _).2 ⟨rfl, by decide, h⟩,
    (Civil.Contract.penalty_collides_with_1229 _ _ _).2 ⟨rfl, by decide, h⟩⟩

/-!
# Partial results

The statements below settle some clauses of agreements whose verdict is `not_covered`: another clause
that matters has no rule in the model.
-/

/-! ## C051: each compensation equals a quarter of 600 000 euros, the reserved share of wife and of each child -/
theorem C051_partial_compensations_match_reserve :
    (Family.ForcedHeirship.reserve true 2 false).spouse * 600000 = 150000 ∧
    (Family.ForcedHeirship.reserve true 2 false).children / 2 * 600000 = 150000 := by decide +kernel

/-! ## C056: written interest above the legal rate stands; usury depends on a threshold the model lacks -/
theorem C056_partial_written_rates_stand :
    Civil.Interest.legalRate Civil.Interest.decrees 2026 = some 160 ∧
    Civil.Interest.conventionalRate 160 (some 400) true = 400 ∧
    Civil.Interest.conventionalRate 160 (some 500) true = 500 := by decide

theorem C056_partial_usury_depends_on_threshold (threshold : BasisPoints) :
    Business.Finance.rateDue 500 500 threshold .denied = some 500 ↔ 500 ≤ threshold := by
  simp only [Business.Finance.rateDue, BasisPoints, Finding.decide] at *
  split <;> simp <;> omega

/-! ## C062: four agency workers with 70 permanent employees, six months -/
theorem C062_partial_quota_and_duration :
    Labour.Contracts.temporaryStaffLawful 70 70 0 4 ∧
    (Labour.Contracts.history [.contract 0 6 false] .start).isSome = true := by decide

/-! ## C064: six years, refusal at the first expiry only on a ground, twelve months of notice -/
theorem C064_partial_duration_and_refusal :
    Civil.Leases.duration false .business (some 6) = 6 ∧ Civil.Leases.noticeMonths .business = 12 ∧
    Civil.Leases.landlordCanEnd .business 1 false 12 = false ∧
    Civil.Leases.landlordCanEnd .business 1 true 12 = true := by decide

/-! ## C069: thirty days to withdraw, refund in fourteen, liability of two years -/
theorem C069_partial_withdrawal_refund_liability :
    (∀ s : Date, Business.Consumers.Contract.days ⟨false, s, some s⟩ ≤ 30) ∧
    (∀ w : Date, Business.Consumers.refundDue w none = w.addDays 14) ∧
    (∀ c d : Date, Business.Consumers.Sale.liabilityMonths ⟨c, d, false, 0, none⟩ = 24) := by
  refine ⟨fun _ => ?_, fun _ => rfl, fun _ _ => ?_⟩
  · simp [Business.Consumers.Contract.days]
  · simp [Business.Consumers.Sale.liabilityMonths]

/-! ## C071: dwelling for five years, renewed for four, refusal only on a ground of art. 3 -/
theorem C071_partial_duration_and_renewal :
    Civil.Leases.duration false .dwelling (some 5) = 5 ∧ Civil.Leases.duration false .dwelling (some 4) = 4 ∧
    Civil.Leases.landlordCanEnd .dwelling 1 false 6 = false := by decide

/-! ## C073: with 36 000 and 25 000 euros of income the father's proportional part is 36/61, about 59 % -/
theorem C073_partial_father_share :
    Family.Marriage.contribution 100 36000 25000 = 3600 / 61 ∧
    (59 : Rat) < Family.Marriage.contribution 100 36000 25000 ∧
    Family.Marriage.contribution 100 36000 25000 < 60 := by decide +kernel

/-! ## C075: payment in thirty days, liability limited for slight fault only -/
theorem C075_partial_limit_and_payment :
    Civil.Breach.exclusionVoid .debtor .slight false = false ∧
    (∀ e p d j s a f, Civil.Interest.TermClause.validByDecree ⟨30, e, p, d, j, s, a, f⟩ = some true) := by
  refine ⟨by decide, ?_⟩
  intro e p d j s a f; cases d <;> simp [Civil.Interest.TermClause.validByDecree, Civil.Interest.TermClause.statutoryDays]
