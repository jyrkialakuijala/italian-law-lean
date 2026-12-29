import ItalianLaw

open ItalianLaw ItalianLaw.Core ItalianLaw.Business

/-! ## R021 -/
/-- Step 4: carried out on the last day that the procedure allows, nine months after the request. -/
theorem R021_step4 : PensionFunds.carriedOutInTime ⟨2026, 4, 20⟩ (plainExpiry ⟨2026, 4, 20⟩ (.months 9)) = false := by
  decide +kernel

/-! ## R022 -/
/-- Portfolio management not yet started: the consumer has the right to withdraw. -/
theorem R022_right : Consumers.financialWithdrawalExcluded true true false false = false := by decide
theorem R022_inForce : DistanceFinancialServices.rulesApply ⟨2026, 7, 20⟩ = some true := by decide
/-- Step 4: no function in the app, whatever else holds. -/
theorem R022_step4 (a b c d e g : Bool) :
    DistanceFinancialServices.WithdrawalFunction.ok ⟨false, a, b, c, d, e, g⟩ true
      (!Consumers.financialWithdrawalExcluded true true false false) = false := by
  simp [DistanceFinancialServices.WithdrawalFunction.ok, Consumers.financialWithdrawalExcluded]

/-! ## R023 -/
theorem R023_steps1to4 : InvestmentContracts.AdviceNotice.complies ⟨true, true, true, true, .established⟩ = some true := by
  decide
theorem R023_step3_tied : InvestmentContracts.closeLinks 0 0 true false = true := by decide
theorem R023_step6 :
    InvestmentContracts.ServiceContract.complies ⟨false, false, .writing, true, false, true, .established⟩ = some true := by decide
theorem R023_step7 : InvestmentServices.Offer.complies ⟨.established, true, true, .established⟩ true = some true := by decide

/-! ## R025 -/
section
open SecuritiesAccounts
theorem R025_step2 (isOpen : Date → Bool) (d : Date) : recordDate isOpen .traded d = openDayBefore isOpen 60 7 d := rfl
theorem R025_step3 (isOpen : Date → Bool) (d : Date) :
    communicationDeadline isOpen .traded d none none = openDayBefore isOpen 60 3 d := rfl
theorem R025_step4 : admittedToVote false true = true := by decide
theorem R025_step5 (later : Nat) :
    votingUnits 100 later = 100 ∧ mustCorrect .traded false true = false ∧
    meetingCommunicationComplies .traded true true true false = true := by simp [votingUnits]; decide
theorem R025_steps1and6 :
    (Occasion.meeting true false).complies true = true ∧ (Occasion.meeting false true).complies true = true := by decide
end

/-! ## R026 -/
/-- Step 3: management and disposal of frozen funds. -/
theorem R026_step3 :
    AssetFreezes.forbidden .funds .management .none = some true ∧
    AssetFreezes.forbidden .funds .transferOrDisposal .none = some true ∧
    AssetFreezes.Breach.void .actOnFrozenAsset = some true := by decide

/-! ## R027 -/
section
open DistanceFinancialServices
/-- Steps 1, 3, 4, 6: short form accepted, whatever points are relevant. -/
theorem R027_shortForm (r : List Info) :
    Call.ok ⟨true, true, true, true, true, true, true⟩ (infoDue r) core = true := by
  have h : (missing (core.filter fun i => decide (i ∈ infoDue r)) core) = [] := by
    simp [missing, List.filter_eq_nil_iff]
    exact fun a h1 h2 => absurd h1 h2
  simp [Call.ok, h]
/-- Step 2: no acceptance, everything given before. -/
theorem R027_fullForm (r : List Info) :
    Call.ok ⟨true, true, true, true, false, false, false⟩ (infoDue r) allInfo = true := by
  have h : missing (infoDue r) allInfo = [] := by
    simp only [missing, infoDue, List.filter_eq_nil_iff]
    intro a _; cases a <;> decide
  simp [Call.ok, h]
/-- Step 7, for a contract of 15 July 2026. -/
theorem R027_step7 :
    rulesApply ⟨2026, 7, 15⟩ = some true ∧
    reminderOk true true ⟨2026, 7, 15⟩ (some ⟨2026, 7, 18⟩) true = some true := by decide +kernel
theorem R027_step5 : BankContracts.contractValid true false false = true ∧ boundByTelephone true true = true := by decide
theorem R027_step3_right : Consumers.financialWithdrawalExcluded false false false false = false ∧
    Consumers.financialWithdrawalEnd ⟨2026, 7, 15⟩ (some ⟨2026, 7, 15⟩) false true = some ⟨2026, 7, 29⟩ := by decide +kernel
end

/-! ## R028 -/
section
open Civil.CashPayments
/-- Step 1: the bank is a party; no limit, whatever the amount. -/
theorem R028_step1 (l : List NatCents) :
    Transfer.forbidden ⟨.ordinary, .intermediary, ⟨2026, 2, 10⟩, l, true, .denied⟩ = some false := by
  simp [Transfer.forbidden]
/-- Step 5: less than 5 000 euros in all is allowed, 5 000 is not. -/
theorem R028_step5 :
    Transfer.forbidden ⟨.ordinary, .privateParties, ⟨2026, 2, 10⟩, [499999], true, .denied⟩ = some false ∧
    Transfer.forbidden ⟨.ordinary, .privateParties, ⟨2026, 2, 10⟩, [500000], true, .denied⟩ = some true := by decide
theorem R028_step3 :
    SuspiciousTransactions.cashIsElement false false true = true ∧
    SuspiciousTransactions.transmissionComplies .branchHead .competentFunctionOfTheFirm true false = true ∧
    SuspiciousTransactions.reportComplies .established false false .none (.reportFirst true) = some true := by decide
theorem R028_step6 : FinancialAdvisers.tiedAdviserCustodyAllowed .denied = some true := by decide
end

/-! ## R029 -/
/-- Steps 3 and 4: the tied adviser holds the clients' cash. -/
theorem R029_step3 : FinancialAdvisers.tiedAdviserCustodyAllowed .established = some false := by decide

/-! ## R031 -/
section
open Tax.InvestmentIncome
theorem R031_step1 : mayCarryOut ⟨2026, 3, 16⟩ .securities ⟨false, false, false, false⟩ none = some false ∧
    mayCarryOut ⟨2026, 3, 16⟩ .securities ⟨true, true, false, false⟩ none = some true := by decide
/-- Steps 2 to 4: sole heir up to the twenty-sixth birthday, land in the estate, up to the taxes. -/
theorem R031_steps2to4 :
    mayCarryOut ⟨2026, 3, 16⟩ .securities ⟨false, false, false, false⟩
      (some ⟨true, 25, false, true, euros 3000, euros 3000, ⟨2025, 6, 1⟩⟩) = some true ∧
    mayCarryOut ⟨2026, 3, 16⟩ .securities ⟨false, false, false, false⟩
      (some ⟨true, 26, true, true, euros 3000, euros 3000, ⟨2025, 6, 1⟩⟩) = some true := by decide
/-- Step 4: beyond the taxes nothing is released. -/
theorem R031_step4_more :
    mayCarryOut ⟨2026, 3, 16⟩ .securities ⟨false, false, false, false⟩
      (some ⟨true, 25, false, true, euros 3001, euros 3000, ⟨2025, 6, 1⟩⟩) = some false := by decide
end

/-! ## R032 -/
section
open Public.PersonalData
/-- Steps 1 to 6: e-mail without consent under the exception for clients. -/
theorem R032_email : Message.allowed ⟨.email, .noConsent, false, false, .unassessed,
    ⟨true, true, true, true, true, false⟩, false, true, true⟩ = some true := by decide
/-- Step 2: after an objection the exception would fall; the procedure then sends nothing. -/
theorem R032_step2 : ClientException.holds ⟨true, true, true, true, true, true⟩ = false := by decide
/-- Step 7: SMS and automated calls with express consent. -/
theorem R032_step7 (e : ClientException) :
    Message.allowed ⟨.otherElectronic, .general, false, false, .unassessed, e, false, true, true⟩ = some true ∧
    Message.allowed ⟨.automatedCall, .general, false, false, .unassessed, e, false, true, true⟩ = some true := by
  constructor <;> rfl
end

/-! ## R033 -/
/-- Step 3: a commission by reference to usage is void, nothing is owed. -/
theorem R033_step3 (charged : NatCents) : InvestmentContracts.priceOwed true true charged = 0 := by
  simp [InvestmentContracts.priceOwed]
theorem R033_only_banking_act_excluded : InvestmentContracts.bankingTitleApplies true false = some false := by decide

/-! ## R034 -/
section
open ShareholderProxies
/-- Steps 2 and 4: the bank is controlled by the company, tells it in writing, and has instructions for each item. -/
theorem R034_conflict : Tie.conflict .control = some true ∧ proxyAllowed (Tie.conflict .control) true true = some true := by decide
theorem R034_step3 : ProxyForm.valid .paper = some true ∧ ProxyForm.valid .electronicSigned = some true ∧
    spanAllowed false .otherGrant .oneMeeting = true ∧ proxyClauseStands false false = true ∧
    Appointment.numberAllowed ⟨1, 1, false, false, false⟩ = true := by decide
theorem R034_step1 : Request.solicit ⟨0, 0, false, false⟩ = some false := by decide
/-- A listed company that is no cooperative: the bar for controlled companies does not apply. -/
theorem R034_mayRepresent (w : Bool) (c : NatCents) : Relation.mayRepresent .controlledCompany ⟨true, w, false, c⟩ = true := by
  simp [Relation.mayRepresent, GeneralCompany.strictRules]
theorem R034_step5 : bodyMaySend true = true := by decide
/-- Step 7, for a meeting that ended on 30 April 2026. -/
theorem R034_step7 : keptLongEnough ⟨2026, 4, 30⟩ ⟨2028, 4, 30⟩ ⟨2028, 4, 30⟩ true = true := by decide +kernel
end

/-! ## R036 -/
section
open InsuranceDistribution
/-- Steps 4 to 6. -/
theorem R036_statement : suitabilityStatementOk true true false true true true true = true := by decide
/-- Step 1. -/
theorem R036_step1 : advisedSaleOk ⟨true, true, true⟩ .established false .unassessed true false = some true := by decide
/-- Step 3. -/
theorem R036_step3 : telephoneDocumentsOk true false ⟨2026, 10, 22⟩ ⟨2026, 10, 20⟩ .unassessed = some true ∧
    Delivery.ok ⟨.durable, .established, true, true, true, true, false, false, false, false, false, false⟩ = some true := by
  decide +kernel
/-- Step 8, for a client told of the conclusion on 22 October 2026. -/
theorem R036_step8 : InsuranceContracts.leaveLifeBy true 120 ⟨2026, 10, 22⟩ = some ⟨2026, 11, 21⟩ := by decide +kernel
end

/-! ## R037 -/
/-- Steps 1 to 3: use in the bank's own interest with written consent; without it the use is forbidden. -/
theorem R037_steps1to3 :
    InvestmentServices.forbiddenUse .italianBank .instruments true true = some false ∧
    InvestmentServices.forbiddenUse .italianBank .instruments true false = some true := by decide
/-- Step 6. -/
theorem R037_step6 : InvestmentServices.separateAssets .italianBank .instruments = some true ∧
    SecuritiesAccounts.ClientBooks.comply ⟨true, true, true, true⟩ = true := by decide

/-! ## R038 -/
section
open InvestmentServices
/-- Steps 1 to 4: only eligible counterparties; no target market and no assessment of compatibility needed. -/
theorem R038_steps1to4 (makeWhole other : Bool) (m : Manufacture) (o : Offer) :
    productRulesApply makeWhole other true = false ∧
    m.complies (productRulesApply makeWhole other true) = some true ∧
    o.complies (productRulesApply makeWhole other true) = some true := by
  simp [productRulesApply, Manufacture.complies, Offer.complies]
theorem R038_step5 :
    Conduct.complies ⟨.established, .established, .established, .established, .established, .established⟩ = some true := by decide
/-- Step 6: safeguards not sufficient, conflict disclosed before the operation. -/
theorem R038_step6 : ConflictHandling.complies ⟨.established, .established, .denied, true, true, true, true⟩ = some true := by decide
end

/-! ## R039 -/
/-- Step 3: only instruments of a wholly owned subsidiary and of the parent. -/
theorem R039_step3 (f : Finding) :
    InvestmentContracts.closeLinks 10000 10000 true false = true ∧
    InvestmentContracts.independentRangeSuffices f true = some false := by
  simp [InvestmentContracts.closeLinks, InvestmentContracts.independentRangeSuffices]

/-! ## R040 -/
/-- Step 4: the constant control cannot be left to another bank; steps 1 to 3 can. -/
theorem R040_step4 (highRiskSeat byAuthority : Bool) :
    EnhancedDueDiligence.ThirdParty.may .intermediaryInUnion .monitoring highRiskSeat byAuthority = false := by
  cases highRiskSeat <;> cases byAuthority <;> decide
theorem R040_step1 : EnhancedDueDiligence.ThirdParty.may .intermediaryInUnion .identification false false = true := by decide
