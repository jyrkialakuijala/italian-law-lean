import ItalianLaw

open ItalianLaw.Core
open ItalianLaw.Business

/-! ## R044: research paid jointly, value assessed every three years (step 5) -/
section
open InvestmentServices
theorem R044_rules_apply : researchRulesApply ⟨2026, 10, 5⟩ = true := by decide
/-- All that steps 1 to 3 state is in order; only the yearly assessment is missing. -/
theorem R044_step5_no_yearly_assessment :
    ThirdPartyResearch.complies ⟨true, true, true, false, .jointly, true, true⟩ = false := by decide
/-- The breach does not depend on any other fact. -/
theorem R044_step5_whatever_else (a c p e g : Bool) (pay : ResearchPayment) :
    ThirdPartyResearch.complies ⟨a, c, p, false, pay, e, g⟩ = false := by simp [ThirdPartyResearch.complies]
end

/-! ## R046: securities of a deceased client, no duty of declaration -/
section
open ItalianLaw.Tax.InvestmentIncome
/-- Step 4: with the written statement securities are entered and the balance is paid. -/
theorem R046_step4 (r : Request) : mayCarryOut ⟨2026, 1, 26⟩ r ⟨false, false, false, true⟩ none = some true := by
  cases r <;> decide
/-- Steps 1, 4 and 6: without any proof nothing may be carried out, so the block is right. -/
theorem R046_block (r : Request) : mayCarryOut ⟨2026, 1, 26⟩ r ⟨false, false, false, false⟩ none = some false := by
  cases r <;> decide
/-- Step 5: twelve days are within the term (receipt on the day of issue as an example). -/
theorem R046_step5 : plainExpiry ⟨2026, 1, 26⟩ (.days 12) ≤ sendStatementBy ⟨2026, 1, 26⟩ := by decide
/-- Step 6: the declaration that names the securities releases them; one that does not name them does not. -/
theorem R046_step6 : mayCarryOut ⟨2026, 1, 26⟩ .securities ⟨true, true, false, false⟩ none = some true ∧
    mayCarryOut ⟨2026, 1, 26⟩ .securities ⟨true, false, false, false⟩ none = some false := by decide
end

/-! ## R047: advertisements before the prospectus (step 3) -/
section
open SecuritiesOffers
theorem R047_step3 : advertisingTimeAllowed .other none ⟨2026, 10, 26⟩ = some false := by decide
/-- The same for any day before the publication. -/
theorem R047_step3_before (day published : Date) (h : ¬ published ≤ day) :
    advertisingTimeAllowed .other (some published) day = some false := by simp [advertisingTimeAllowed, h]
end

/-! ## R048: withdrawal from an individual pension scheme joined at a distance (steps 4 and 5) -/
section
open DistanceFinancialServices
theorem R048_rules_apply : rulesApply ⟨2026, 9, 28⟩ = some true := by decide
/-- Contract of 28 September 2026, information received five days before: the time ends after thirty days, not fourteen. -/
theorem R048_step4_thirty_days :
    Consumers.financialWithdrawalEnd ⟨2026, 9, 28⟩ (some ⟨2026, 9, 23⟩) true true = some (Date.addDays ⟨2026, 9, 28⟩ 30) ∧
    Date.addDays ⟨2026, 9, 28⟩ 14 < Date.addDays ⟨2026, 9, 28⟩ 30 := by decide
/-- A withdrawal sent on the fifteenth day, which step 5 rejects, is in time. -/
theorem R048_step5_fifteenth_day_in_time :
    withdrawalInTime (Date.addDays ⟨2026, 9, 28⟩ 15)
      (Consumers.financialWithdrawalEnd ⟨2026, 9, 28⟩ (some ⟨2026, 9, 23⟩) true true) = true := by decide
end

/-! ## R050: charge for paper (step 5) -/
section
open InvestmentServices
theorem R050_step5_charge : Delivery.complies ⟨true, true, .paper, 250, true⟩ = false := by decide
theorem R050_free_would_comply : Delivery.complies ⟨true, true, .paper, 0, true⟩ = true := by decide
end

/-! ## R051: money market instruments of a bank, nine months -/
section
open SecuritiesOffers
/-- Steps 1 to 5: no prospectus, and the chapter with art. 101 on advertising does not apply. Whatever the number of addressees and the amount. -/
theorem R051_outside_chapter (n : Nat) (a : NatCents) :
    Offer.regime ⟨⟨2026, 10, 12⟩, .other, false, .denied, false, false, false, n, none, a, none, true, 9, .denied⟩ =
      some .outside := by simp [Offer.regime, Offer.listedExemption]
/-- Step 7: from twelve months on this exemption is gone; with no other exemption the prospectus is due. -/
theorem R051_step7_twelve_months :
    Offer.regime ⟨⟨2026, 10, 12⟩, .other, false, .denied, false, false, false, 2, some 1, 2, some 1, true, 12, .denied⟩ =
      some .full := by decide
/-- Steps 4 to 6: advertising that is correct and clear and a sheet for the client, as the general rule of conduct wants. -/
theorem R051_conduct : InvestmentServices.Conduct.complies
    ⟨.established, .established, .established, .established, .established, .established⟩ = some true := by decide
end

/-! ## R053: suspicious operation carried out all the same, weekly reports (steps 2 and 3) -/
section
open SuspiciousTransactions
theorem R053_step2_operation_first (told : Bool) :
    reportComplies .established false false .none (.operationFirst told) = some false := by cases told <;> decide
theorem R053_step3_weekly : transmissionComplies (.competentFunction true) .uif false true = false := by decide
end

/-! ## R054: collateral by transfer of title from a retail client (step 3) -/
theorem R054_step3 : InvestmentContracts.collateralVoid true true true = some true := by decide

/-! ## R055: advances from an open pension fund -/
section
open PensionFunds
/-- Step 2: health, for himself, the spouse or a child, in any year, up to 75 %, within the limit of step 5. -/
theorem R055_step2 (w : ForWhom) (y : Nat) (p a e q : NatCents) (hw : w ≠ .another) (h : 4 * a ≤ 3 * p)
    (h5 : 4 * (e + a) ≤ 3 * q) : advanceAllowed (.health true) w y p a e q = some true := by
  cases w <;> simp_all [advanceAllowed]
/-- Step 3: first home for himself or a child by notarial deed, after eight years, up to 75 %. -/
theorem R055_step3 (w : ForWhom) (y : Nat) (p a e q : NatCents) (hw : w = .self ∨ w = .child) (hy : 8 ≤ y)
    (h : 4 * a ≤ 3 * p) (h5 : 4 * (e + a) ≤ 3 * q) : advanceAllowed (.firstHome true) w y p a e q = some true := by
  rcases hw with rfl | rfl <;> simp_all [advanceAllowed]
/-- Step 4: other needs of the member after eight years, up to 30 %; tax of 23 %. -/
theorem R055_step4 (y : Nat) (p a e q : NatCents) (hy : 8 ≤ y) (h : 10 * a ≤ 3 * p) (h5 : 4 * (e + a) ≤ 3 * q) :
    advanceAllowed .otherNeeds .self y p a e q = some true ∧ fullRate = 2300 := by
  simp_all [advanceAllowed, fullRate]
/-- Step 5: above 75 % of all payments with their gains every advance is refused. -/
theorem R055_step5 (r : Reason) (w : ForWhom) (y : Nat) (p a e q : NatCents) (h : ¬ 4 * (e + a) ≤ 3 * q) :
    advanceAllowed r w y p a e q = some false := by
  cases r <;> simp [advanceAllowed, h]
end

/-! ## R056: ninety days instead of 180 (step 3) -/
section
open DormantAccounts
theorem R056_step3_term : Invitation.complies ⟨.registeredLetterWithReceipt, true, 90, true, true, true⟩ = false := by decide
/-- Step 5: on the day after the ninety days the relationship is not extinguished (letter received on 2 March 2026 as an example). -/
theorem R056_step5_too_early : extinguished (some ⟨2026, 3, 2⟩) [] false (Date.addDays ⟨2026, 3, 2⟩ 91) = some false := by decide
end

/-! ## R057: exactly 5 000 euros in cash (step 2) -/
theorem R057_step2 : ItalianLaw.Civil.CashPayments.Transfer.forbidden
    ⟨.ordinary, .privateParties, ⟨2026, 2, 17⟩, [euros 5000], true, .denied⟩ = some true := by decide

/-! ## R058: politically exposed person, approval after the opening (steps 3 and 4) -/
section
open EnhancedDueDiligence
theorem R058_step4_no_prior_approval :
    missing (enhancedMeasures .exposedPerson false) (fun m => m != .priorApproval) = [.priorApproval] := by decide
end

/-! ## R059: holding of 14 % in the insurer not told (step 4) -/
section
open InsuranceDistribution
theorem R059_step4_must_be_told : holdingToTell 1400 = true := by decide
theorem R059_step4 (rest : Finding) :
    Ties.told ⟨1400, 0, false, false, true, false, false, true, rest⟩ false = some false := by cases rest <;> decide
end

/-! ## R060: safe-deposit box opened after the death without official or notary (step 5) -/
section
open ItalianLaw.Tax.InvestmentIncome
theorem R060_step5 : Opening.lawful ⟨false, false, false, true, false, true, true⟩ = false := by decide
/-- Whatever else is done. -/
theorem R060_step5_whatever_else (a b c i t : Bool) : Opening.lawful ⟨a, b, c, true, false, i, t⟩ = false := by
  simp [Opening.lawful]
end

/-! ## Statements for procedures that remain `not_covered` -/

/-- R041, steps 1 to 3 only: the clause of appropriation stands between the bank and a company. -/
theorem R041_steps2_3 : ItalianLaw.Civil.Security.FinancialPledge.forfeitureStands
    ⟨.notNatural, .institution, true, true, false, false, true, true⟩ = some true := by decide

/-- R052: a report already governed by the acts of part II of the annex is outside D.Lgs. 24/2023, so `mayRevealReporter` cannot decide. -/
theorem R052_outside_decree : ItalianLaw.Labour.Whistleblowing.Report.excluded ⟨false, true, false, false⟩ = true := by decide
