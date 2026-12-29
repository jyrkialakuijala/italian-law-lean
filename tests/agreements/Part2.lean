import ItalianLaw

/-! Agreements C026–C050 matched with the model. Undecided agreements have no section, except C039, C045
and C049, where some points are decided and the rest is not covered. -/

open ItalianLaw.Core

/-! ## C030: climbing gym, exclusion of liability for injuries (clause 5) -/
section C030
open ItalianLaw.Business.Consumers

/-- Clause 5 excludes liability for harm to the person (letter a): void whatever is found on imbalance or
    negotiation. -/
theorem C030_injury_clause_void (imbalance negotiated : Finding) :
    Term.void ⟨some .a, imbalance, negotiated, false, false, false⟩ = some true := by
  cases imbalance <;> cases negotiated <;> decide

end C030

/-! ## C035: health authority, payment after sixty days -/
section C035
open ItalianLaw.Civil.Interest

/-- Sixty days, express, public debtor, no objective justification stated. -/
theorem C035_term_stands (creditorSme allSme : Bool) (f : Finding) :
    TermClause.validByDecree ⟨60, true, true, true, false, creditorSme, allSme, f⟩ = some true := by
  cases creditorSme <;> cases allSme <;> cases f <;> decide

end C035

/-! ## C036: bar, rest between the evening and the morning shift -/
section C036
open ItalianLaw.Labour.WorkingTime

/-- Tuesday (or Thursday): eight hours and a break of thirty minutes, end 23:30, next start 9:30. -/
theorem C036_ten_hours_of_rest : ¬ Shift.dailyRest ⟨510, 30, 600⟩ ∧ ¬ Shift.lawful ⟨510, 30, 600⟩ := by
  decide

end C036

/-! ## C039: shop lease (partly decided) -/
section C039
open ItalianLaw.Civil.Leases

theorem C039_duration_and_notice :
    duration false .business (some 6) = 6 ∧ noticeMonths .business = 12 ∧
    landlordCanEnd .business 1 false 12 = false ∧ landlordCanEnd .business 1 true 12 = true := by decide

end C039

/-! ## C040: fourth extension, twelve months in all -/
section C040
open ItalianLaw.Labour.Contracts

/-- September–December 2025, then four extensions of two months without a stated reason. -/
theorem C040_history :
    history [.contract 0 4 false, .extension 2 false, .extension 2 false, .extension 2 false,
      .extension 2 false] .start = some ⟨12, 4, 12, 4⟩ := by decide

theorem C040_quota : temporaryStaffLawful 60 64 4 0 := by decide

end C040

/-! ## C041: second-hand motorcycle sold to a consumer -/
section C041
open ItalianLaw.Business.Consumers

/-- The limit of twelve months agreed for used goods stands. -/
theorem C041_twelve_months :
    Sale.liabilityMonths ⟨⟨2026, 3, 17⟩, ⟨2026, 3, 24⟩, false, 0, some 12⟩ = 12 := by decide

/-- Delivery on the agreed day, and the remedies of clause 4: termination when repair and replacement fail. -/
theorem C041_delivery_and_remedies :
    deliveryDue ⟨2026, 3, 17⟩ (some ⟨2026, 3, 24⟩) = ⟨2026, 3, 24⟩ ∧
    mayTerminateSale true .unassessed = true := by decide

/-- The court of the consumer's residence is no listed term, and no imbalance against him appears. -/
theorem C041_forum_not_void (n : Finding) : Term.void ⟨none, .denied, n, false, false, false⟩ = some false := by
  cases n <;> decide

end C041

/-! ## C042: municipality, payment after ninety days -/
section C042
open ItalianLaw.Civil.Interest

/-- Void whether or not the reason given is an objective justification. -/
theorem C042_ninety_days (justified creditorSme allSme : Bool) (f : Finding) :
    TermClause.validByDecree ⟨90, true, true, false, justified, creditorSme, allSme, f⟩ = some false := by
  cases justified <;> cases creditorSme <;> cases allSme <;> cases f <;> decide

end C042

/-! ## C043: private loan without interest -/
section C043
open ItalianLaw.Civil.Interest ItalianLaw.Civil.Breach

/-- Clause 1: a rate of zero agreed in writing. -/
theorem C043_no_interest : conventionalRate 160 (some 0) true = 0 := by decide

/-- Clause 4: overdue instalments bear interest, at the legal rate (1.6 per cent in 2026). -/
theorem C043_overdue_at_legal_rate :
    legalRate decrees 2026 = some 160 ∧ bearsInterest .ordinary true true true = true ∧
    defaultRate (some 0) 160 160 = 160 := by decide

/-- Clause 3: an express clause works on the lender's declaration, not by itself. -/
theorem C043_express_clause :
    expressClauseTerminates true true = true ∧ expressClauseTerminates true false = false := by decide

end C043

/-! ## C045: separation, father who pays nothing for the child (partly decided) -/
section C045
open ItalianLaw.Family.Marriage

/-- With 68 000 against 21 000 euros of income the father owes 68/89 of the need (here 89 euros);
    the clause says zero. That an agreement to the contrary is void the model does not say. -/
theorem C045_father_owes_a_share :
    contribution 8900 68000 21000 = 6800 ∧ contribution 8900 68000 21000 ≠ 0 := by decide +kernel

end C045

/-! ## C046: twelve instalments, termination for a single missed one -/
section C046
open ItalianLaw.Civil.Sale

theorem C046_one_missed_does_not_terminate :
    terminationForMissed (euros 4800) [euros 400] = some false := by decide

end C046

/-! ## C048: interest on interest agreed in advance -/
section C048
open ItalianLaw.Civil.Interest

/-- First half-yearly interest: agreed on 20 April 2026, due on 20 October 2026. The clause never lets it
    bear interest, on whatever day. -/
theorem C048_no_compounding (d : Date) :
    ¬ Compounding.allowedOn ⟨false, ⟨2026, 10, 20⟩, ⟨2026, 4, 20⟩, ⟨2026, 10, 20⟩, none,
      some ⟨2026, 4, 20⟩⟩ d :=
  no_compounding_in_advance _ ⟨2026, 4, 20⟩ d rfl rfl rfl (by decide)

end C048

/-! ## C049: s.r.l. with a capital of 5 000 euros (partly decided) -/
section C049
open ItalianLaw.Business.Companies

theorem C049_capital_paid_and_reserve :
    Company.capitalAllowed .srl (euros 5000) ∧
    paidEnough .srl ⟨euros 5000, 0, 0, false⟩ (euros 5000) 0 0 ∧
    allocation .srl (euros 5000) 0 (euros 1000) = euros 200 := by
  refine ⟨by decide, ?_, by decide⟩
  simp [paidEnough, euros]

end C049
