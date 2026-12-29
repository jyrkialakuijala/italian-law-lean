import ItalianLaw

open ItalianLaw.Core

/-! ## V061: arbitration clause voted by 64 per cent of the capital (step 4) -/
section V061
open ItalianLaw.Public.SpecialArbitration

/-- 64 000 of 100 000 euros in favour: below two thirds. -/
theorem V061_majority_missing : ¬ clauseChangeApproved (euros 64000) (euros 100000) := by decide
/-- The clause itself would stand. -/
theorem V061_clause_content : StatutoryClause.stands ⟨false, true, true⟩ = some true := by decide
end V061

/-! ## V065: only the steps that the model decides (verdict not_covered) -/
section V065
open ItalianLaw.Public.ThirdSector

theorem V065_new_members_no_vote : mayVote none ⟨2026, 9, 1⟩ ⟨2026, 11, 14⟩ = false := by decide
theorem V065_three_votes : votesClauseStands false true true 3 = some true := by decide
theorem V065_five_proxies : proxyClauseStands false 500 5 = some true := by decide
theorem V065_remote_vote : remoteVote false true = true := by decide
theorem V065_exclusion_to_board (p : Finding) :
    mayLeaveMeeting false 500 p true .exclusionOfMembers = some true := by cases p <;> decide
/-- The rules on the internal regulations depend on the principles of art. 25(2). -/
theorem V065_regulation_to_board :
    mayLeaveMeeting false 500 .established true .rulesOfMeeting = some true ∧
    mayLeaveMeeting false 500 .unassessed true .rulesOfMeeting = none := by decide
end V065

/-! ## V068: only the steps that the model decides (verdict not_covered) -/
section V068
open ItalianLaw.Family.Marriage

theorem V068_first_cousins : ¬ (Bond.kin ⟨2, 2⟩).barred := by decide
theorem V068_waiting_time : mayRemarry ⟨2026, 3, 9⟩ ⟨2026, 5, 16⟩ true := Or.inr rfl
theorem V068_without_exemption : ¬ mayRemarry ⟨2026, 3, 9⟩ ⟨2026, 5, 16⟩ false := by
  unfold mayRemarry; decide
theorem V068_banns : bannsCover false ⟨2026, 5, 12⟩ ⟨2026, 5, 16⟩ ∧ registrarMayProceed ⟨2026, 5, 12⟩ ⟨2026, 5, 16⟩ := by
  unfold bannsCover registrarMayProceed; decide
end V068

/-! ## V071 and V072: delivery while the pre-emption is pending (step 5 of both) -/
section CulturalGoods
open ItalianLaw.Public.CulturalGoods

theorem V071_notice_regular : mustNotify false true false = true ∧ (⟨2026, 3, 9⟩ : Date) ≤ notifyBy ⟨2026, 2, 25⟩ ∧
    stateUntil (.regular ⟨2026, 3, 9⟩) = some ⟨2026, 5, 8⟩ := by decide
theorem V071_delivery_forbidden : deliveryForbidden (.regular ⟨2026, 3, 9⟩) ⟨2026, 5, 4⟩ = some true ∧
    voidFor .deliveryWithinSixtyDays = some true := by decide

theorem V072_notice_regular : Notice.counts ⟨true, true, true, true, true, true⟩ = true ∧
    (⟨2026, 3, 30⟩ : Date) ≤ notifyBy ⟨2026, 3, 2⟩ ∧
    stateUntil (.regular ⟨2026, 3, 30⟩) = some ⟨2026, 5, 29⟩ := by decide
theorem V072_delivery_forbidden : deliveryForbidden (.regular ⟨2026, 3, 30⟩) ⟨2026, 5, 4⟩ = some true ∧
    voidFor .deliveryWithinSixtyDays = some true := by decide
end CulturalGoods

/-! ## V075: crop sharing for three farm years (steps 2 and 4) -/
section V075
open ItalianLaw.Civil.FarmLeases

/-- Not seasonal: three whole years with rotation. Read as *mezzadria* or *colonia* the result is the same. -/
theorem V075_crop_sharing_forbidden : (Agreement.cropSharing false).allowed = false ∧
    Agreement.sharecropping.allowed = false := by decide
end V075

/-! ## V076: only the steps that the model decides (verdict not_covered) -/
section V076
open ItalianLaw.Business.Copyright

theorem V076_thirty_years : (Edition.forTerm 30 (some 300)).verdict .dramaticoMusicalOrSymphonic = .stands ∧
    (Edition.forTerm 30 (some 300)).verdict .otherMusic = .beyondLimit := by decide
theorem V076_first_edition : termClauseStands false 18 = true := by decide
theorem V076_transfer_only_with_consent :
    publisherMayTransfer false false .unassessed = some false := by decide
end V076

/-! ## V077: only the steps that the model decides (verdict not_covered) -/
section V077
open ItalianLaw.Public.ThirdSectorConduct

theorem V077_workers : workersLawful .volunteerOrganisation 22 44 0 = some true ∧
    workersLawful .volunteerOrganisation 23 44 0 = some false := by decide
theorem V077_insurance : mustInsure 44 = true := by decide
theorem V077_no_worker_as_volunteer : workAndVolunteering false false = some false := by decide
theorem V077_self_declared :
    Reimbursement.lawful ⟨false, true, false, true, some (euros 10, euros 150), true, false⟩ = true := by decide
theorem V077_documented : Reimbursement.lawful ⟨false, true, true, true, none, true, false⟩ = true := by decide
end V077

/-! ## V080: guarantee of 100 000 euros, 128 000 due before the transfer (step 4) -/
section V080
open ItalianLaw.Civil.RealEstate

/-- 40 000 collected; 60 000 and the garage worth 28 000 due before the transfer; the loan is paid at the transfer. -/
def V080_payments : Payments := ⟨euros 40000, euros 60000 + euros 28000, 0, 0⟩

theorem V080_guarantee_due : V080_payments.guaranteeDue = euros 128000 := by decide

/-- Whatever day of 2025 the permit was requested. -/
theorem V080_void_for_guarantee (t : Date) (h : (⟨2025, 1, 1⟩ : Date) ≤ t) :
    OffPlanContract.voidForGuarantee ⟨true, true, toBeBuilt true false, true, t⟩ V080_payments
      (some (euros 100000)) = true := by
  have a : (⟨2005, 7, 21⟩ : Date) < t :=
    Int.lt_of_lt_of_le (by decide : (⟨2005, 7, 21⟩ : Date).toEpochDays < (⟨2025, 1, 1⟩ : Date).toEpochDays) h
  have b : ¬ V080_payments.guaranteeDue ≤ euros 100000 := by decide
  simp [OffPlanContract.voidForGuarantee, OffPlanContract.isProtected, toBeBuilt, a, b]
end V080
