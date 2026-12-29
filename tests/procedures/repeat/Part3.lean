import ItalianLaw

open ItalianLaw ItalianLaw.Core ItalianLaw.Business

/-! ## Q051: independent advice, half of the commission of a third party is kept (step 4) -/

theorem Q051_half_commission_kept (minor improves : Finding) (told : Bool) :
    (InvestmentContracts.Benefit.mk true true minor improves told).mayBeKept .independentAdvice = some false :=
  (InvestmentContracts.money_never_kept ⟨true, true, minor, improves, told⟩ rfl rfl).2

/-! ## Q052: loans to employees for shares of the bank -/

theorem Q052_loan_without_meeting (amount used free : NatCents) (h : used + amount ≤ free) :
    (ShareholderAgreements.Assistance.mk true false false amount used).lawful free := ⟨h, .inl rfl⟩

/-- Step 7, securities service and loan: written, copy handed over. -/
theorem Q052_contracts :
    (InvestmentContracts.ServiceContract.mk false false .writing true false true .established).complies = some true ∧
    BankContracts.contractValid true false false = true := by decide

/-! ## Q053: listed company; the client who sells after the record date loses the vote, the buyer gets it (step 4) -/

theorem Q053_seller_keeps_vote :
    SecuritiesAccounts.votingUnits 100 0 = 100 ∧ SecuritiesAccounts.votingUnits 0 100 = 0 ∧
    SecuritiesAccounts.mustCorrect .traded false true = false ∧
    (SecuritiesAccounts.Occasion.meeting true false).complies false = false := by decide

theorem Q053_communication_for_buyer (books second : Bool) :
    SecuritiesAccounts.meetingCommunicationComplies .traded books false false second = false := by
  cases books <;> cases second <;> decide

/-! ## Q054: advice company, independent advice paid by the client alone -/

theorem Q054_notice_and_range :
    (InvestmentContracts.AdviceNotice.mk true true true true .established).complies = some true ∧
    InvestmentContracts.independentRangeSuffices .established false = some true := by decide

theorem Q054_benefits_refused (monetary told : Bool) (m i : Finding) :
    (InvestmentContracts.Benefit.mk false monetary m i told).mayBeKept .independentAdvice = some true := rfl

theorem Q054_advice_allowed :
    FinancialAdvisers.adviceAllowed ⟨.limitedLiability, true, .established, .advice, .transferableSecurities, false⟩ = some true ∧
    FinancialAdvisers.adviceAllowed ⟨.limitedLiability, true, .established, .advice, .fundUnits, false⟩ = some true := by decide

/-! ## Q055: e-mail to own clients on similar own services -/

theorem Q055_email_without_consent :
    (Public.PersonalData.Message.mk .email .noConsent false false .unassessed
      ⟨true, true, true, true, true, false⟩ false true true).allowed = some true := by decide

/-- Step 5: after a refusal the exception is gone, so no message may follow. -/
theorem Q055_after_refusal :
    (Public.PersonalData.Message.mk .email .noConsent false false .unassessed
      ⟨true, true, true, true, true, true⟩ false true true).allowed = some false := by decide

/-- Step 6: text messages and automated calls need consent, and with it are allowed. -/
theorem Q055_sms_and_calls (e : Public.PersonalData.ClientException) :
    (Public.PersonalData.Message.mk .otherElectronic .noConsent false false .unassessed e false true true).allowed = some false ∧
    (Public.PersonalData.Message.mk .automatedCall .noConsent false false .unassessed e false true true).allowed = some false ∧
    (Public.PersonalData.Message.mk .automatedCall .general false false .unassessed e false true true).allowed = some true := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## Q056: transfer of a pension position -/

theorem Q056_two_years :
    PensionFunds.transferAllowed ⟨2024, 5, 4⟩ ⟨2026, 5, 4⟩ false = false ∧
    PensionFunds.transferAllowed ⟨2024, 5, 4⟩ ⟨2026, 5, 5⟩ false = true := by decide

theorem Q056_lost_requirements (joined day : Date) : PensionFunds.transferAllowed joined day true = true := rfl

/-- Five months from the request; no exit cost; no tax. -/
theorem Q056_term_cost_tax :
    PensionFunds.carriedOutInTime ⟨2026, 5, 5⟩ (plainExpiry ⟨2026, 5, 5⟩ (.months 5)) = true ∧
    (PensionFunds.Clause.cost .denied).allowed = some true ∧ PensionFunds.transferTaxFree true = true := by decide

/-! ## Q057: the client learns only with the first report that the advice is not independent (step 5) -/

theorem Q057_notice_too_late (a b c : Bool) (t : Finding) :
    (InvestmentContracts.AdviceNotice.mk a b c false t).complies = some false := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## Q058: numeric code on letters, account in the real name -/

theorem Q058_account_not_anonymous : Civil.CashPayments.accountAllowed false false false = true := by decide

theorem Q058_identified_before :
    (CustomerDueDiligence.Identification.inPresence true true true).complies = true ∧
    ∀ d, CustomerDueDiligence.checkInTime .relationship ⟨2026, 4, 1⟩ .before d = some true := ⟨rfl, fun _ => rfl⟩

/-! ## Q059: autonomous adviser outside every system for the settlement of disputes (step 5) -/

theorem Q059_must_join :
    InvestmentContracts.mustJoinSettlement false true false = true ∧
    InvestmentContracts.settlementOpenTo ⟨2026, 4, 7⟩ .retail = some true ∧
    InvestmentServices.fined .independentAdviser .joiningSettlement = some true := by decide

/-! ## Q060: framework contract in writing, copy handed over -/

theorem Q060_contract :
    let c : InvestmentContracts.ServiceContract := ⟨false, false, .writing, true, false, true, .established⟩
    c.complies = some true ∧ c.void = some false := by decide

/-! ## Q061: storage of files against money laundering -/

theorem Q061_storage : SuspiciousTransactions.storageMissing false true (fun _ => true) = [] := by decide

theorem Q061_terms :
    plainExpiry ⟨2026, 9, 21⟩ (.days 25) ≤ SuspiciousTransactions.acquireBy ⟨2026, 9, 21⟩ ∧
    SuspiciousTransactions.keepUntil ⟨2026, 9, 21⟩ = plainExpiry ⟨2026, 9, 21⟩ (.years 10) := by decide

/-- Step 6: a copy with probative force stands for the original. -/
theorem Q061_records : SuspiciousTransactions.recordsMissing false false (fun _ => true) = [] := by decide

/-! ## Q062: of three members with 45, 30 and 25 per cent only the first is recorded as beneficial owner (step 2) -/

theorem Q062_second_owner_ignored :
    CustomerDueDiligence.ownershipIndicated 3000 0 = some true ∧
    CustomerDueDiligence.ownerRule .otherEntity true true false = .ownership ∧
    CustomerDueDiligence.missing (CustomerDueDiligence.measuresDue .relationship .ordinary false true)
      (fun m => m != .beneficialOwner) = [.beneficialOwner] := by decide

/-! ## Q063: unit-linked policies sold by telephone with advice -/

theorem Q063_statement_after :
    InsuranceDistribution.suitabilityStatementOk true true false true true true true = true := by decide

theorem Q063_advice :
    InsuranceDistribution.advisedSaleOk ⟨true, true, true⟩ .established false .unassessed true false = some true ∧
    InsuranceDistribution.Person.mayDistribute (.registered .bank) = true ∧
    (InsuranceDistribution.Pay.mk false true false).told false true false false false = some true := by decide

/-! ## Q064: only the claim of the precetto is blocked, 20 000 euros of 45 000 (steps 2 and 3) -/

theorem Q064_blocks_too_little :
    Public.AttachmentOfClaims.blockLimit (euros 20000) = euros 30000 ∧
    Public.AttachmentOfClaims.mustBlock (euros 20000) 0 ⟨0, 0, [], euros 45000⟩ = euros 30000 ∧
    Public.AttachmentOfClaims.paymentAllowed (euros 45000) (euros 25000) (euros 30000) false = false := by decide

/-! ## Q065: portfolio management sold at a distance -/

theorem Q065_information :
    DistanceFinancialServices.rulesApply ⟨2026, 9, 1⟩ = some true ∧
    (DistanceFinancialServices.Presentation.mk .established .established true [] true true false false).ok
      (DistanceFinancialServices.infoDue DistanceFinancialServices.allInfo) DistanceFinancialServices.allInfo = some true ∧
    DistanceFinancialServices.explanationsOk false true true true true true = some true := by decide

theorem Q065_withdrawal :
    Consumers.financialWithdrawalExcluded true true false false = false ∧
    Consumers.financialWithdrawalEnd ⟨2026, 9, 1⟩ (some ⟨2026, 8, 28⟩) false true = some ⟨2026, 9, 15⟩ ∧
    DistanceFinancialServices.withdrawalTermsOk false false = true ∧
    (DistanceFinancialServices.WithdrawalFunction.mk true true true true true true true).ok true true = true := by decide

/-- No effect up to the fourteenth day, effect from the fifteenth after the contract; refund within ten days. -/
theorem Q065_effect_and_refund :
    DistanceFinancialServices.investmentContractEffective true (some ⟨2026, 9, 1⟩) (some ⟨2026, 9, 15⟩) ⟨2026, 9, 15⟩ = some false ∧
    DistanceFinancialServices.investmentContractEffective true (some ⟨2026, 9, 1⟩) (some ⟨2026, 9, 15⟩) ⟨2026, 9, 16⟩ = some true ∧
    DistanceFinancialServices.refundInTime ⟨2026, 9, 10⟩ ⟨2026, 9, 20⟩ .established = some true := by decide

theorem Q065_contract :
    (InvestmentContracts.ServiceContract.mk false false .writing true false true .established).complies = some true := by decide

/-! ## Q066: electronic form, paper for retail clients only -/

theorem Q066_retail :
    (InvestmentServices.Delivery.mk true false .durableElectronic 0 true).complies = true ∧
    (InvestmentServices.Delivery.mk true true .paper 0 true).complies = true := by decide

/-- Step 5: a professional client who asks for paper gets the electronic form. -/
theorem Q066_professional (told : Bool) :
    (InvestmentServices.Delivery.mk false true .durableElectronic 0 told).complies = true ∧
    (InvestmentServices.Delivery.mk false true .paper 0 told).complies = false := by cases told <;> decide

/-! ## Q067: second-tier unsecured bonds of 150 000 euros -/

theorem Q067_denomination :
    (InvestmentContracts.BondContract.mk true true .secondTierUnsecured (euros 150000) ⟨2026, 6, 3⟩).void = false := by decide

theorem Q067_offer_and_contract :
    (InvestmentServices.Offer.mk .established true true .established).complies true = some true ∧
    (InvestmentContracts.ServiceContract.mk false false .writing true false true .established).complies = some true := by decide

/-! ## Q068: target market found only after the offer (step 4) -/

theorem Q068_no_target_market (a b c : Finding) :
    (InvestmentServices.Manufacture.mk false a b c).complies (InvestmentServices.productRulesApply false true false) = some false := by
  cases a <;> cases b <;> cases c <;> decide

/-! ## Q069: attachment, claim raised by half -/

theorem Q069_blocked :
    Public.AttachmentOfClaims.blockLimit (euros 40000) = euros 60000 ∧
    Public.AttachmentOfClaims.mustBlock (euros 40000) 0 ⟨0, 0, [], euros 100000⟩ = euros 60000 ∧
    Public.AttachmentOfClaims.mustBlock (euros 40000) 0 ⟨0, 0, [], euros 50000⟩ = euros 50000 ∧
    Public.AttachmentOfClaims.paymentAllowed (euros 100000) (euros 40000) (euros 60000) false = true := by decide

theorem Q069_declaration :
    (Public.AttachmentOfClaims.Declaration.mk .certifiedMail true .specialAgent true true true true true).compliant = true := by decide

/-- The open point: earlier attachments, on which step 4 is silent, would have to be named. -/
theorem Q069_declaration_if_attachments_left_out :
    (Public.AttachmentOfClaims.Declaration.mk .certifiedMail true .specialAgent true true true true false).compliant = false := by decide

theorem Q069_payment (order data : Date) :
    Public.AttachmentOfClaims.paymentDutyFrom (some order) (some data) = some (Date.max order data) := rfl

/-! ## Q070: portfolio management, commissions passed on in full -/

theorem Q070_passed_on (m i : Finding) (told : Bool) :
    (InvestmentContracts.Benefit.mk false true m i told).mayBeKept .portfolioManagement = some true := rfl

/-! ## Q071: the client is told of the inquiry into money laundering (step 3) -/

theorem Q071_client_told : SuspiciousTransactions.Disclosure.clientOrThird.allowed = false := by decide

/-! ## Q072: conflict of interest told only after the order was carried out (steps 4 and 5) -/

theorem Q072_told_after (a b : Finding) (clear nature measures : Bool) :
    InvestmentServices.Firm.boundOnConflicts .italianBank = true ∧
    (InvestmentServices.ConflictHandling.mk a b .denied clear false nature measures).complies = some false := by
  cases a <;> cases b <;> cases clear <;> cases nature <;> cases measures <;> decide

/-! ## Q074: tied advisers -/

theorem Q074_activities :
    FinancialAdvisers.tiedActivityAllowed 1 true .placesServices = some true ∧
    FinancialAdvisers.tiedActivityAllowed 1 true .transmitsOrders = some true ∧
    FinancialAdvisers.tiedActivityAllowed 1 true .placesLoansOrPaymentServices = some true ∧
    FinancialAdvisers.contactAllowed ⟨2026, 6, 3⟩ .italianBank .registeredTiedAdviser = some true := by decide

theorem Q074_custody_and_liability :
    FinancialAdvisers.tiedAdviserCustodyAllowed .denied = some true ∧ FinancialAdvisers.firmAnswers true true false = true := by decide

/-! ## Q075: settlement that cannot be put off, report at once afterwards -/

theorem Q075_order :
    SuspiciousTransactions.reportComplies .established false false .none (.reportFirst true) = some true ∧
    SuspiciousTransactions.reportComplies .established false false .cannotBePutOff (.operationFirst true) = some true := by decide

theorem Q075_transmission :
    SuspiciousTransactions.transmissionComplies .branchHead .competentFunctionOfTheFirm true false = true ∧
    SuspiciousTransactions.transmissionComplies (.competentFunction true) .uif true true = true ∧
    SuspiciousTransactions.reportItemsMissing (fun _ => true) = [] := by decide
