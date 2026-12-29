import ItalianLaw

open ItalianLaw ItalianLaw.Core

/-! ## P027: prepaid traffic that lapses after 180 days, no promotion -/
theorem P027_credit_expiry_void :
    (Business.Utilities.PrepaidClause.creditExpires false).stands = false := by decide

/-! ## P029: loan for use of a valued piano -/
theorem P029_is_loan_for_use : Civil.LoanForUse.nature true true false = .loanForUse := by decide
/-- Clause 4: loss for a cause not imputable, thing valued in the contract. -/
theorem P029_valued_loss_on_borrower :
    (Civil.Loan.Loss.mk true true false false false).onBorrower = true := by decide
/-- Clause 2: no use by third persons without consent. -/
theorem P029_no_third_person : (Civil.LoanForUse.Use.byThirdPerson false).allowed = false := by decide
/-- Clause 5: running costs are not refunded, extraordinary, necessary and urgent ones are. -/
theorem P029_expenses (u e : NatCents) : Civil.Loan.refund u e true = e := rfl
/-- Clause 6: return at once for an urgent and unforeseen need. -/
theorem P029_urgent_need : Civil.LoanForUse.earlyReturn (.need .established) = some true := by decide
/-- Clause 7: wear by the agreed use is not on the borrower. -/
theorem P029_wear : Civil.Loan.wearOnLender true false = true := by decide

/-! ## P030: half the cost of decay after acceptance put on the supplier -/
theorem P030_decree_applies :
    (Business.SupplyChains.FoodSale.mk true true false false false).isSupplyContract = true := by decide
theorem P030_loss_after_delivery_forbidden :
    (Business.SupplyChains.AlwaysForbidden.lossAfterDelivery false).forbidden = some true ∧
    (Business.SupplyChains.outcomeOf true).clauseStands = false := by decide

/-! ## P031: credit line of 60 000 euros -/
theorem P031_form : Business.BankContracts.contractValid true false false = true := by decide
/-- Clauses 3 and 4: 0.5 per cent a quarter, all-inclusive, 300 euros on 60 000. -/
theorem P031_commission_stands :
    Business.BankContracts.creditCommissionStands true true 50 = true ∧
    applyBpsFloor (euros 60000) 50 = euros 300 := by decide
/-- Clause 5. -/
theorem P031_interest :
    Business.BankContracts.debitInterestPayable 2026 none = ⟨2027, 3, 1⟩ ∧
    Business.BankContracts.interestOnInterest false true false = false ∧
    Business.BankContracts.interestOnInterest true true false = true := by decide
/-- Clause 6: fifteen days of notice, agreed; no charge; fifteen more days to pay back are the least term. -/
theorem P031_withdrawal :
    Business.BankOperations.creditLineNotice (some 15) none = 15 ∧
    Business.BankContracts.exitChargeStands true false = some false ∧
    Business.BankOperations.payBackBy ⟨2026, 9, 1⟩ 15 = Business.BankOperations.payBackBy ⟨2026, 9, 1⟩ 0 := by
  decide +kernel

/-! ## P032: hotel limits its liability for things in its custody to 1 000 euros -/
theorem P032_limit_void : Civil.Deposit.hotelClauseVoid true true false = true := by decide
/-- A loss of 6 500 euros of things handed over is owed in full. -/
theorem P032_unlimited (daily : Option NatCents) :
    (Civil.Deposit.HotelLoss.mk .inHotel false false false true false .denied (euros 6500) daily).answer =
      some (.owes (euros 6500)) := by
  simp [Civil.Deposit.HotelLoss.answer, Civil.Deposit.Brought.counts, Civil.Deposit.HotelLoss.unlimited]

/-! ## P033: each side names an arbitrator in the deed of a company -/
theorem P033_arbitration_clause_void :
    (Public.SpecialArbitration.StatutoryClause.mk false false true).stands = some false := by decide

/-! ## P035: governess, six hours a day, trial of one month -/
theorem P035_regime :
    (Labour.DomesticWork.Service.mk true true true 360).regime = some .act1958 := by decide
/-- Clause 2: a month that counts the first day of work, 4 May to 3 June 2026. -/
theorem P035_trial_within_act :
    Labour.DomesticWork.trialWithinAct .clerical (.until ⟨2026, 5, 4⟩ ⟨2026, 6, 3⟩) = some true := by decide
theorem P035_no_notice_in_trial :
    Labour.DomesticWork.noticeDue .act1958 .clerical .conceptual ⟨2026, 5, 4⟩ ⟨2026, 5, 20⟩ true .denied =
      some (.days 0) := by decide
/-- Clauses 3 and 4. -/
theorem P035_pay_and_rest :
    Labour.DomesticWork.payIntervalStands 1 = true ∧
    Labour.DomesticWork.WeeklyRest.wholeDay.stands = some true := by decide
/-- Clause 5: 26 working days, even in weeks of six working days, are at least the 28 days of the calendar. -/
theorem P035_leave :
    Labour.DomesticWork.leaveDays .act1958 .clerical false = 28 ∧ 28 * 6 ≤ 26 * 7 := by decide

/-! ## P037: agent to sell, specifically authorised to buy for himself -/
theorem P037_self_dealing_stands (f : Finding) :
    (Civil.Representation.SelfDealing.mk true f).voidable = some false := by
  simp [Civil.Representation.SelfDealing.voidable]
theorem P037_agent_not_barred : Civil.Sale.barredPurchase .agentToSell true true = none := by decide

/-! ## P040: fire policy for four years -/
/-- Clause 4: on no day does the law give a right to leave a contract for four years. -/
theorem P040_no_exit (notice : Date) :
    Civil.Insurance.mayLeaveMultiYear false ⟨2026, 3, 2⟩ 4 notice = some false := by
  have h : ¬ ((⟨2026, 3, 2⟩ : Date) ≤ ⟨2009, 8, 15⟩) := by decide
  simp [Civil.Insurance.mayLeaveMultiYear, h]
/-- Clause 5: one tacit extension of two years. -/
theorem P040_extension : Civil.Insurance.tacitExtension false 2 = 2 := by decide
/-- Clause 6. -/
theorem P040_notice_of_loss :
    Civil.Insurance.noticeOfLossBy false ⟨2026, 6, 10⟩ = some ⟨2026, 6, 13⟩ := by decide
/-- Clause 7: fifteen days of grace, as in the law. -/
theorem P040_grace : Civil.Insurance.graceDays (some 15) = 15 := by decide

/-! ## P041: covenant not to compete after the end of a sports contract -/
theorem P041_is_sports_worker : Labour.SportsWork.isSportsWorker .listed true true false = true := by decide
theorem P041_non_competition_forbidden : Labour.SportsWork.nonCompetitionAllowed false = some false := by decide

/-! ## P043: journey of eight days cancelled ten days before for want of participants -/
theorem P043_is_package_travel : Business.PackageTravel.chapterApplies 168 true false false = true := by decide
/-- Ten days are not enough to owe the refund only. The journey lasts at least 7 times 24 hours. -/
theorem P043_ten_days_too_short (journey : Nat) (h : 168 ≤ journey) :
    Business.PackageTravel.refundOnly true journey 240 240 false = false := by
  have h' : 144 < journey := by omega
  simp [Business.PackageTravel.refundOnly, Business.PackageTravel.leastNoticeHours, h']
theorem P043_waiver_does_not_bind : Business.PackageTravel.clauseBinds true false = some false := by decide

/-! ## P046: member of a recognised association bound until 31 December 2028 -/
theorem P046_bound_for_a_time : Civil.Associations.freeWithdrawal true = false := by decide
theorem P046_exclusion :
    Civil.Associations.exclusionHolds true .established = some true ∧
    Civil.Associations.challengeExclusionBy ⟨2027, 3, 10⟩ = ⟨2027, 9, 10⟩ := by decide
theorem P046_leaver_has_no_claim : Civil.Associations.leaverHasClaim .recognised true false = some false := by decide
theorem P046_not_transferable : Civil.Associations.membershipTransferable false = false := by decide

/-! ## P049: clinic excludes its liability for a surgeon who is not its employee -/
theorem P049_exclusion_void :
    Public.HealthConsent.liabilityClauseStands true = false ∧
    Public.HealthConsent.Debtor.institution.basis = .contract := by decide
