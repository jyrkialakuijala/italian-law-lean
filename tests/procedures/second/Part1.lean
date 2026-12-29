import ItalianLaw

open ItalianLaw.Core ItalianLaw.Business ItalianLaw.Public ItalianLaw.Tax ItalianLaw.Civil

namespace Matches

/-! ## R001: late orders at the known value, for the largest participants of an open fund that is not reserved -/

theorem R001_preference (f : Finding) : InvestmentFunds.treatmentComplies true false f = some false := rfl

/-! ## R002: copies within 120 days instead of 90 -/

/-- Request of 9 February 2026 on an operation of 2 March 2020, copies on the 120th day. -/
theorem R002_copies_late :
    BankContracts.copiesBy ⟨2020, 3, 2⟩ ⟨2026, 2, 9⟩ = some ⟨2026, 5, 11⟩ ∧
    (⟨2026, 5, 11⟩ : Date) < (⟨2026, 2, 9⟩ : Date).addDays 120 := by decide

/-! ## R003: portfolio management signed at home, right to withdraw not in the form -/

def r003 : FinancialAdvisers.OffPremisesContract :=
  ⟨true, .portfolioManagement, ⟨2026, 6, 8⟩, false, false, .rightOmitted⟩

theorem R003_form_silent : r003.formsComply = some false ∧ r003.void = some true := by decide

/-! ## R004: check of the identity put off at low risk -/

theorem R004_deferral :
    CustomerDueDiligence.checkInTime .relationship ⟨2026, 2, 23⟩ (.after ((⟨2026, 2, 23⟩ : Date).addDays 25))
      ⟨.low, true, true, .established⟩ = some true ∧
    CustomerDueDiligence.checkInTime .relationship ⟨2026, 2, 23⟩ .before ⟨.ordinary, false, true, .established⟩ = some true ∧
    CustomerDueDiligence.checkInTime .relationship ⟨2026, 2, 23⟩ .before ⟨.high, false, true, .established⟩ = some true := by decide

theorem R004_identification : (CustomerDueDiligence.Identification.inPresence true true true).complies = true := rfl

theorem R004_impossible :
    (SuspiciousTransactions.Obstacle.mk true false false false).conduct = .abstainAndConsiderReport := by decide

/-! ## R005: public offer for sale of listed voting shares, off the premises -/

def r005 : FinancialAdvisers.OffPremisesContract :=
  ⟨true, .placement, ⟨2026, 6, 1⟩, true, true, .rightOmitted⟩

theorem R005_no_seven_days : r005.sevenDays = false ∧ r005.void = some false ∧ r005.suspendedOn ⟨2026, 6, 1⟩ = false := by decide

theorem R005_offer :
    FinancialAdvisers.mayOffer ⟨2026, 6, 1⟩ true .unassessed .italianBank .instruments = some true ∧
    FinancialAdvisers.contactAllowed ⟨2026, 6, 1⟩ .italianBank .registeredTiedAdviser = some true ∧
    FinancialAdvisers.tiedActivityAllowed 1 true .placesFinancialProducts = some true ∧
    FinancialAdvisers.tiedActivityAllowed 1 true .transmitsOrders = some true ∧
    FinancialAdvisers.tiedAdviserCustodyAllowed .denied = some true ∧
    SecuritiesOffers.securitiesOfferAllowed .full true true .established = some true := by decide

/-! ## R006: a Sim uses the money of its clients, with their written consent -/

theorem R006_money : InvestmentServices.forbiddenUse .sim .money true true = some true := by decide

/-! ## R007: frozen funds -/

theorem R007_ban :
    AssetFreezes.forbidden .funds .transferOrDisposal .none = some true ∧
    AssetFreezes.forbidden .funds (.use true) .none = some true ∧
    AssetFreezes.forbidden .funds .management .none = some true ∧
    AssetFreezes.mayBeMadeAvailable true false = some false := by decide

theorem R007_communication :
    (⟨2026, 1, 12⟩ : Date).addDays 20 ≤ AssetFreezes.communicateBy ⟨2026, 1, 12⟩ ⟨2025, 1, 1⟩ ∧
    (⟨2026, 3, 2⟩ : Date).addDays 20 ≤ AssetFreezes.communicateBy ⟨2026, 1, 12⟩ ⟨2026, 3, 2⟩ ∧
    AssetFreezes.communicationMissing .funds (fun i => i != .toCurrencyPolice) = [] ∧
    AssetFreezes.communicationMissing .economicResource (fun _ => true) = [] ∧
    AssetFreezes.otherDataComplies true false false .established = some true := by decide

/-! ## R008: operation that cannot be put off, UIF told at once -/

theorem R008_report :
    SuspiciousTransactions.reportComplies .established false false .none (.reportFirst true) = some true ∧
    SuspiciousTransactions.reportComplies .established false false .cannotBePutOff (.operationFirst true) = some true := by decide

theorem R008_transmission :
    SuspiciousTransactions.reportItemsMissing (fun _ => true) = [] ∧
    SuspiciousTransactions.transmissionComplies .branchHead .competentFunctionOfTheFirm true false = true ∧
    SuspiciousTransactions.transmissionComplies (.competentFunction true) .uif true true = true ∧
    SuspiciousTransactions.Disclosure.clientOrThird.allowed = false := by decide

/-! ## R009: request for all meetings refused -/

theorem R009_standing_request :
    (SecuritiesAccounts.Occasion.meeting false true).duty = some true ∧
    (SecuritiesAccounts.Occasion.meeting false true).complies false = false := by decide

/-! ## R010: report told within the group -/

theorem R010_group :
    SuspiciousTransactions.Disclosure.sameGroup.allowed = true ∧
    SuspiciousTransactions.Disclosure.clientOrThird.allowed = false ∧
    SuspiciousTransactions.sharedInformationUseAllowed false = true := by decide

/-! ## R012: losses under the option for the custodian -/

theorem R012_option (d : Bool) :
    InvestmentIncome.optionGood true d false .atOpening = true ∧
    InvestmentIncome.optionGood true d false .beforeTaxPeriod = true := by cases d <;> decide

theorem R012_losses :
    InvestmentIncome.lossUsable 2026 2026 true true false true = some true ∧
    InvestmentIncome.lossUsable 2026 2030 true true false true = some true ∧
    InvestmentIncome.lossUsable 2026 2031 true true false true = some false ∧
    InvestmentIncome.lossUsable 2026 2028 true false true true = some true ∧
    InvestmentIncome.lossUsable 2026 2028 true false true false = some false := by decide

theorem R012_data_and_certificate :
    (InvestmentIncome.MissingData.mk true false false false false).compliant = true ∧
    InvestmentIncome.closingCompliant true true false false = true ∧
    InvestmentIncome.costOfSold [(100, 1000), (300, 1400)] 100 = (100 * (100 * 1000 + 300 * 1400), 400) := by decide

/-! ## R013: surrender value of a life policy and creditors of the client -/

theorem R013_policy :
    LifeInsurance.withinReachOfCreditors false .sums = false ∧
    LifeInsurance.withinReachOfCreditors true .sums = false ∧
    LifeInsurance.withinReachOfCreditors true .premiumsPaid = true := by decide

theorem R013_account (claim allowance : NatCents) (c : AttachmentOfClaims.Credited) :
    AttachmentOfClaims.mustBlock claim allowance c ≤ AttachmentOfClaims.blockLimit claim :=
  AttachmentOfClaims.never_above_limit claim allowance c

/-! ## R014: what a tied adviser may do -/

theorem R014_activities :
    FinancialAdvisers.tiedActivityAllowed 1 true .placesServices = some true ∧
    FinancialAdvisers.tiedActivityAllowed 1 true .placesLoansOrPaymentServices = some true ∧
    FinancialAdvisers.tiedActivityAllowed 1 false .placesLoansOrPaymentServices = some false ∧
    FinancialAdvisers.tiedActivityAllowed 1 false .placesFinancialProducts = some false ∧
    FinancialAdvisers.tiedAdviserCustodyAllowed .denied = some true := by decide

/-- The fourth duty, on business outside the directive, is supplied: see `assessed`. -/
theorem R014_duties :
    FinancialAdvisers.missingDuties (fun _ => true) = [] ∧
    FinancialAdvisers.missingDuties (fun d => d != .otherBusinessContained) = [.otherBusinessContained] := by decide

/-! ## R015: attachment for 2 000 euros -/

theorem R015_block :
    AttachmentOfClaims.blockLimit (euros 2000) = euros 3600 ∧
    AttachmentOfClaims.paymentAllowed (euros 5000) (euros 1400) (euros 3600) false = true ∧
    AttachmentOfClaims.paymentAllowed (euros 5000) (euros 1401) (euros 3600) false = false ∧
    AttachmentOfClaims.declareBy ⟨2026, 2, 24⟩ = (⟨2026, 2, 24⟩ : Date).addDays 10 := by decide

/-- That the time of payment and earlier attachments are stated is supplied: see `assessed`. -/
theorem R015_declaration :
    (AttachmentOfClaims.Declaration.mk .certifiedMail true .thirdParty true true true true true).compliant = true := by decide

/-! ## R016: payments of product companies passed on in full -/

theorem R016_passed_on :
    (InvestmentContracts.Benefit.mk false true .denied .unassessed true).mayBeKept .portfolioManagement = some true := by decide

theorem R016_fee (b : Bool) (x : NatCents) : InvestmentContracts.priceOwed false b x = x := rfl

/-! ## R017: advice contract of an autonomous adviser at the client's home -/

def r017 : FinancialAdvisers.AdviceContract := ⟨true, true, ⟨2026, 3, 2⟩, .rightStated⟩

theorem R017_contract :
    r017.void = some false ∧ r017.suspendedOn ⟨2026, 3, 9⟩ = some true ∧ r017.suspendedOn ⟨2026, 3, 10⟩ = some false ∧
    r017.withdrawalHandled ⟨2026, 3, 9⟩ 0 = some true ∧ FinancialAdvisers.adviceAwayAllowed false true false = true := by decide

theorem R017_activity :
    FinancialAdvisers.adviceAllowed ⟨.naturalPerson, true, .established, .advice, .transferableSecurities, false⟩ = some true ∧
    FinancialAdvisers.adviceAllowed ⟨.naturalPerson, true, .established, .advice, .fundUnits, false⟩ = some true := by decide

/-! ## R018: commission of third parties kept by the manager -/

theorem R018_kept (m i : Finding) :
    (InvestmentContracts.Benefit.mk true true m i true).mayBeKept .portfolioManagement = some false ∧
    InvestmentContracts.forbiddenBenefitClauseVoid .portfolioManagement = some true :=
  ⟨(InvestmentContracts.money_never_kept _ rfl rfl).1, rfl⟩

/-! ## R019: portfolio management concluded at a distance -/

theorem R019_withdrawal :
    DistanceFinancialServices.rulesApply ⟨2026, 9, 10⟩ = some true ∧
    Consumers.financialWithdrawalExcluded true true false false = false ∧
    Consumers.financialWithdrawalEnd ⟨2026, 9, 10⟩ (some ⟨2026, 9, 7⟩) false true = some ⟨2026, 9, 24⟩ ∧
    DistanceFinancialServices.withdrawalTermsOk false false = true ∧
    DistanceFinancialServices.withdrawalInTime ⟨2026, 9, 24⟩ (some ⟨2026, 9, 24⟩) = true := by decide

theorem R019_suspended :
    DistanceFinancialServices.investmentContractEffective true (some ⟨2026, 9, 10⟩) (some ⟨2026, 9, 24⟩) ⟨2026, 9, 24⟩ = some false ∧
    DistanceFinancialServices.investmentContractEffective true (some ⟨2026, 9, 10⟩) (some ⟨2026, 9, 24⟩) ⟨2026, 9, 25⟩ = some true := by
  decide

theorem R019_information :
    (DistanceFinancialServices.Presentation.mk .established .established true [] true true false false).ok
      (DistanceFinancialServices.infoDue DistanceFinancialServices.allInfo) DistanceFinancialServices.allInfo = some true ∧
    DistanceFinancialServices.reminderOk false true ⟨2026, 9, 10⟩ none false = some true := by decide

/-! ## R020: solicited proxy for later meetings -/

theorem R020_solicitation : (ShareholderProxies.Request.mk 201 0 true false).solicit = some true := by decide

theorem R020_span :
    (∀ g, ShareholderProxies.spanAllowed true g .severalMeetings = false) ∧
    (ShareholderProxies.SolicitedProxy.mk true true false false true true true).complies = false :=
  ⟨ShareholderProxies.solicited_only_single.2, rfl⟩

end Matches
