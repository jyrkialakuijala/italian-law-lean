import ItalianLaw

open ItalianLaw ItalianLaw.Core

/-! ## V042: family pact (not covered as a whole: the imputation in step 5 has no rule; the rest is decided) -/
section V042
open Family Family.SuccessionAgreements

theorem V042_pact_stands : FamilyPact.stands ⟨true, true, .established, true⟩ = some true := by decide
/-- 0 the wife, 1-3 the children. -/
theorem V042_everybody_present : everybodyTakesPart [0, 1, 2, 3] [0, 1, 2, 3] = true := by decide
theorem V042_wife_waives :
    participantPayment 1200000 (ForcedHeirship.reserve true 3 false).spouse 0 = 300000 ∧
    participantPayment 1200000 (ForcedHeirship.reserve true 3 false).spouse 300000 = 0 := by decide +kernel
theorem V042_waiver_not_void : Pact.renouncesExpectedRights.isVoid false true = false := by decide
/-- Paolo 200 000 in money; Sara 120 000 in money and 80 000 in kind. -/
theorem V042_children_paid :
    participantPayment 1200000 ((ForcedHeirship.reserve true 3 false).children / 3) 0 = 200000 ∧
    participantPayment 1200000 ((ForcedHeirship.reserve true 3 false).children / 3) 0 = 120000 + 80000 := by decide +kernel
theorem V042_no_collation : subjectToReductionOrCollation true = some false := by decide
theorem V042_withdrawal : (Exit.withdrawal true true).effective = true := by decide
theorem V042_conciliation_first : courtOpen false = false ∧ courtOpen true = true := by decide
theorem V042_form : Business.BusinessTransfer.Deed.defects ⟨true, true, true, true⟩ = [] := by decide
end V042

/-! ## V045: lease of a villa of category A/8 -/
section V045
open Civil.Leases

theorem V045_reform_out : reformApplies .listedOrLuxury false = false := by decide
theorem V045_written : writingRequired true 1 = true := by decide
theorem V045_ends_without_notice : renewedInSilence false false false = false := by decide
theorem V045_ordinary_administration : beyondOrdinaryAdministration 18 1 = false := by decide
theorem V045_deposit : depositAllowed false (euros 3200) (euros 9600) = true := by decide
theorem V045_repairs : tenantBears .smallFromUse true = true ∧ tenantBears .other true = false := by decide
end V045

/-! ## V047: supply of fresh vegetables to a restaurant -/
section V047
open Business.SupplyChains

theorem V047_decree_applies : FoodSale.isSupplyContract ⟨true, true, false, false, false⟩ = true := by decide
theorem V047_form : (FoodForm.writtenContract true).valid ⟨true, true, true, true, true, true⟩ = some true := by decide
theorem V047_four_months : foodDuration .restaurantBuyer (some 4) = some 4 := by decide
theorem V047_thirty_days : (Product.loose false).paidAsPerishable = true ∧
    paymentClauseStands (.loose false) (.periodic false) false 30 = true := by decide
/-- Each calendar month counts as it is, and the days run from its end. -/
theorem V047_months :
    periodicStart ⟨2026, 5, 1⟩ ⟨2026, 5, 31⟩ ⟨2026, 5, 31⟩ = ⟨2026, 5, 31⟩ ∧
    periodicStart ⟨2026, 6, 1⟩ ⟨2026, 6, 30⟩ ⟨2026, 6, 30⟩ = ⟨2026, 6, 30⟩ ∧
    periodicStart ⟨2026, 7, 1⟩ ⟨2026, 7, 31⟩ ⟨2026, 7, 31⟩ = ⟨2026, 7, 31⟩ ∧
    periodicStart ⟨2026, 8, 1⟩ ⟨2026, 8, 31⟩ ⟨2026, 8, 31⟩ = ⟨2026, 8, 31⟩ := by decide +kernel
/-- Supplied: thirty days are not too short here (`.denied`). With `.unassessed` the answer is `none`. -/
theorem V047_cancellation : (AlwaysForbidden.cancelledOrder 30 .denied none).forbidden = some false ∧
    (AlwaysForbidden.cancelledOrder 30 .unassessed none).forbidden = none := by decide
theorem V047_loss : (AlwaysForbidden.lossAfterDelivery true).forbidden = some false := by decide
theorem V047_invoice : (OtherPractice.invoiceDelayed true).forbidden = some false := by decide
end V047

/-! ## V050: package travel, cancellation for want of participants -/
section V050
open Business.PackageTravel

/-- Departure on 12 September at hour `s` of the morning, return on 18 September at hour `e` of the evening; the notice is given
    on 1 September at any hour `h`. Whatever term the contract names, the organizer does not owe the refund only. -/
theorem V050_not_refund_only (s e h agreed : Nat) (hs : s ≤ 12) (he : 13 ≤ e) :
    refundOnly true (6 * 24 + e - s) agreed (11 * 24 + s - h) false = false := by
  have j : 6 * 24 < 6 * 24 + e - s := by omega
  simp only [refundOnly, leastNoticeHours, j, ite_true, Bool.true_and, Bool.or_false, decide_eq_false_iff_not]
  omega
theorem V050_days : Date.daysBetween ⟨2026, 9, 12⟩ ⟨2026, 9, 18⟩ = 6 ∧
    Date.daysBetween ⟨2026, 9, 1⟩ ⟨2026, 9, 12⟩ = 11 := by decide
/-- So the clause that no compensation is paid does not bind the traveller. -/
theorem V050_clause_void : clauseBinds true (refundOnly true (6 * 24 + 20 - 8) (11 * 24) (11 * 24) false) = some false := by
  decide
theorem V050_rise_step_fine : riseAllowed ⟨true, true, true⟩ .fuel true ⟨2026, 8, 21⟩ ⟨2026, 9, 12⟩ = true ∧
    mayLeaveForRise (euros 1250) (euros 75) = false := by decide
/-- Further breach, in step 4: the law gives until 5 September, the procedure only until 4 September. -/
theorem V050_transfer_shortened : mayTransfer ⟨2026, 9, 5⟩ ⟨2026, 9, 12⟩ true true = true := by decide
end V050

/-! ## V054: strike in the collection of refuse -/
section V054
open Labour.UnionRights

/-- The call reaches the second addressee, the office for the order, only on 9 June. -/
theorem V054_irregular :
    Date.daysBetween ⟨2026, 6, 9⟩ ⟨2026, 6, 15⟩ = 6 ∧
    (StrikeCall.mk (Date.daysBetween ⟨2026, 6, 9⟩ ⟨2026, 6, 15⟩).toNat none true true true true true true true false).regular
      = false := by decide
/-- Counted from 3 June, when only the firm had it, it was not yet sent to both. -/
theorem V054_first_sending_not_enough :
    (StrikeCall.mk (Date.daysBetween ⟨2026, 6, 3⟩ ⟨2026, 6, 15⟩).toNat none true false true true true true true false).regular
      = false := by decide
theorem V054_users_told : (⟨2026, 6, 9⟩ : Date) ≤ usersToldBy ⟨2026, 6, 15⟩ := by decide
end V054

/-! ## V055: payments of a health authority -/
section V055
open Civil.Interest

theorem V055_covered : Payment.covered ⟨true, true, false, false⟩ = true := by decide
theorem V055_check_time : verificationTimeStands 30 false .unassessed = some true ∧
    Date.daysBetween ⟨2026, 3, 2⟩ ⟨2026, 4, 1⟩ = 30 := by decide
theorem V055_invoice_first (i g c : Int) (h : i ≤ c) : Supply.termStart ⟨some i, g, some c⟩ = c := by
  simp [Supply.termStart, h]
theorem V055_invoice_after (i g c : Int) (h : c < i) (k : g ≤ c) : Supply.termStart ⟨some i, g, some c⟩ = i := by
  simp only [Supply.termStart]; split
  · omega
  · split <;> omega
theorem V055_sixty_days (s a : Bool) (f : Finding) :
    (TermClause.mk 60 true true true false s a f).valid false = some true := by
  cases s <;> cases a <;> cases f <;> decide
theorem V055_example :
    Supply.termStart ⟨some (Date.toEpochDays ⟨2026, 3, 5⟩), Date.toEpochDays ⟨2026, 3, 2⟩,
      some (Date.toEpochDays ⟨2026, 4, 1⟩)⟩ + 60 = Date.toEpochDays ⟨2026, 5, 31⟩ ∧
    Date.daysBetween ⟨2026, 3, 2⟩ ⟨2026, 5, 31⟩ = 90 := by decide
theorem V055_interest_next_day (t : Int) : lateInterestRuns ⟨true, true, false, false⟩ t (t + 1) false = true := by
  have : t < t + 1 := by omega
  simp [lateInterestRuns, Payment.covered, this]
theorem V055_recovery (d : NatCents) : euros 40 ≤ recoveryCosts d ∧ d ≤ recoveryCosts d :=
  ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
end V055

/-! ## V057: lawyer's fee as a percentage of the value -/
section V057
open Civil.Professions Public

theorem V057_not_fair_pay_law : ¬ Civil.FairPay.Engagement.covered ⟨.other, true, true, ⟨2026, 6, 9⟩⟩ := by decide
theorem V057_fee_stands : LawyerFee.percentOfValue.stands true false = some true := by decide
theorem V057_amount : euros 240000 * 8 / 100 = euros 19200 := by decide
theorem V057_estimate : estimateGiven true true = true := by decide
theorem V057_advance : clientAdvancesExpenses none = true := by decide
theorem V057_lump_expenses (fee actual charges lump m : NatCents) (h : lump ≤ m) :
    lawyersTotal fee actual charges lump m = fee + actual + charges + lump := by
  simp [lawyersTotal, Nat.min_eq_left h]
theorem V057_mediation_needed : Mediation.required (.subject .division) .ordinary = true := by decide
/-- Supplied: the information was clear. -/
theorem V057_information : Mediation.LawyerInformation.annullable ⟨true, true, true, .established, true⟩ = some false := by
  decide
end V057
