import ItalianLaw
open ItalianLaw.Core ItalianLaw.Business
namespace Matches

/-! ## Q076 (partial: the steps that the model decides; the value on the day of transfer, step 3, is not modelled) -/
theorem Q076_step2_sale : ItalianLaw.Tax.InvestmentIncome.transferIsSale .otherHolders false = some true := by decide
theorem Q076_step4_hold : ItalianLaw.Tax.InvestmentIncome.mayHoldBack .otherHolders false false = some true := by decide
theorem Q076_step5_certificate : ItalianLaw.Tax.InvestmentIncome.closingCompliant false false true true = true := by decide
theorem Q076_step6_gift : ItalianLaw.Tax.InvestmentIncome.transferIsSale .otherHolders true = some false := by decide

/-! ## Q078 -/
theorem Q078_step1_deposit_allowed (own : Bool) :
    ItalianLaw.Civil.CashPayments.Transfer.forbidden
      ⟨.ordinary, .intermediary, ⟨2026, 4, 27⟩, [euros 12000], own, .denied⟩ = some false := by
  cases own <;> decide
theorem Q078_step2_origin :
    CustomerDueDiligence.contentMissing .relationship .ordinary true (fun _ => true) = [] := by decide
theorem Q078_step3_incoherent_is_element : SuspiciousTransactions.cashIsElement false false true = true := by decide
theorem Q078_step3_branch_transmits :
    SuspiciousTransactions.transmissionComplies .branchHead .competentFunctionOfTheFirm true false = true := by decide
theorem Q078_step3_report_first (s : Finding) :
    SuspiciousTransactions.reportComplies s false false .none (.reportFirst true) = some true := by cases s <;> decide

/-! ## Q079 -/
theorem Q079_step1_2_prospectus :
    SecuritiesOffers.ProspectusProcedure.complies
      ⟨true, .approved ⟨2026, 9, 17⟩, some ⟨2026, 9, 18⟩, ⟨2026, 9, 21⟩, true, .established⟩ = some true := by decide
theorem Q079_step3_supplement : SecuritiesOffers.supplementStep true true .denied = some true := by decide
theorem Q079_step4_5_term (d : Date) : SecuritiesOffers.supplementStatesTerm d (some 3) = true := by
  simp only [SecuritiesOffers.supplementStatesTerm, SecuritiesOffers.supplementWorkingDays]; split <;> decide
theorem Q079_step4_revocable : SecuritiesOffers.revocableAfterSupplement true ⟨2026, 9, 28⟩ ⟨2026, 9, 25⟩ ⟨2026, 10, 30⟩
    none 0 3 = some true := by decide
theorem Q079_step7_late : SecuritiesOffers.revocableAfterSupplement true ⟨2026, 9, 28⟩ ⟨2026, 9, 25⟩ ⟨2026, 10, 30⟩
    none 0 4 = some false := by decide

/-! ## Q080 -/
theorem Q080_step2_priority (l : Nat) : ItalianLaw.Civil.Security.pledgePriority .movable .creditor
    ⟨true, true, true, false, false, false⟩ l = some true := by
  simp [ItalianLaw.Civil.Security.pledgePriority, ItalianLaw.Civil.Security.PledgeProof.sufficient]
theorem Q080_step2_3_no_title_transfer : InvestmentContracts.collateralVoid true false true = some false := by decide
theorem Q080_step3_not_used : InvestmentServices.forbiddenUse .italianBank .instruments false false = some false := by decide
theorem Q080_step3_coupons (c k f : NatCents) : ItalianLaw.Civil.Security.afterFruits true c k f = (c, k) := by
  simp [ItalianLaw.Civil.Security.afterFruits]
theorem Q080_step4_supplement : BankOperations.supplementDue 110 130 = true := by decide
theorem Q080_step5_sale : ItalianLaw.Civil.Security.maySell (some 6) none .none = true := by decide
theorem Q080_step5_form : ItalianLaw.Civil.Security.DefaultClause.stands .otherFormOfSale = some true := by decide
theorem Q080_step7_return : ItalianLaw.Civil.Security.returnDue 0 false = true := by decide

/-! ## Q081 -/
theorem Q081_step3_4_operation_before_report :
    SuspiciousTransactions.reportComplies .established false false .none (.operationFirst false) = some false := by decide

/-! ## Q082 -/
theorem Q082_step4_usage_clause_void (charged : NatCents) : InvestmentContracts.priceOwed true true charged = 0 := by
  simp [InvestmentContracts.priceOwed]

/-! ## Q083 -/
theorem Q083_new_rules_apply : DistanceFinancialServices.rulesApply ⟨2026, 8, 4⟩ = some true := by decide
theorem Q083_step6_refund_after_45_days (f : Finding) :
    DistanceFinancialServices.refundInTime ⟨2026, 9, 1⟩ ((⟨2026, 9, 1⟩ : Date).addDays 45) f = some false := by
  cases f <;> decide +kernel

/-! ## Q084 -/
theorem Q084_step1_premarketing : InvestmentFunds.isPreMarketing true false false = true := by decide
theorem Q084_step2_3_4_draft :
    InvestmentFunds.PreMarketing.complies ⟨true, false, false, false, true, false, true, true, false⟩ = true := by decide
theorem Q084_step5_report : InvestmentFunds.preMarketingReportComplies true true true false false = true := by decide
theorem Q084_step6_later : InvestmentFunds.laterSubscriptionComplies true true = true ∧
    InvestmentFunds.mayMarketReserved false true true = some true ∧
    InvestmentFunds.reservedOfferComplies true false .professional = some true := by decide

/-! ## Q086 -/
theorem Q086_step1_2_3_separate : InvestmentServices.separateAssets .sim .money = some true := by decide
theorem Q086_step4_7_use : InvestmentServices.forbiddenUse .sim .money false false = some false := by decide
theorem Q086_step5_no_set_off : InvestmentServices.setOffOperates true = some false := by decide

/-! ## Q087 -/
theorem Q087_step3_4_rules_do_not_apply : InvestmentServices.productRulesApply false false true = false := by decide
theorem Q087_step4_no_target_market : InvestmentServices.Manufacture.complies
    ⟨false, .unassessed, .unassessed, .unassessed⟩ (InvestmentServices.productRulesApply false false true) = some true := by decide

/-! ## Q088 -/
theorem Q088_step4_no_withdrawal_clause_void :
    InvestmentContracts.PortfolioClause.void .noWithdrawalBeforeADay = some true := by decide
theorem Q088_step4_notice_rejected : InvestmentContracts.PortfolioStep.complies .ignoresWithdrawal = false := by decide

/-! ## Q089 -/
theorem Q089_step4_own_use_forbidden_despite_consent :
    InvestmentServices.forbiddenUse .sim .money true true = some true := by decide

/-! ## Q090 -/
theorem Q090_enhanced_due (r : EnhancedDueDiligence.Risk) :
    EnhancedDueDiligence.Case.enhancedDue ⟨r, false, false, false, false, true, false⟩ = some true := by
  cases r <;> decide
theorem Q090_step4_approval_not_prior :
    EnhancedDueDiligence.missing (EnhancedDueDiligence.enhancedMeasures .exposedPerson false) (fun m => m != .priorApproval)
      = [.priorApproval] := by decide

/-! ## Q091 -/
theorem Q091_issuer_may_ask : SecuritiesAccounts.IssuerKind.mayAsk .italianListed = true := by decide
theorem Q091_step4_costs_on_issuer : SecuritiesAccounts.costsOnIssuer false = some true := by decide

/-! ## Q092 -/
def q092 : FinancialAdvisers.OffPremisesContract := ⟨true, .placement, ⟨2026, 7, 6⟩, true, true, .rightOmitted⟩
theorem Q092_step4_no_seven_days : q092.sevenDays = false ∧ q092.void = some false ∧ q092.suspendedOn ⟨2026, 7, 6⟩ = false := by
  decide
theorem Q092_step2_contact :
    FinancialAdvisers.contactAllowed ⟨2026, 7, 6⟩ .italianBank .registeredTiedAdviser = some true := by decide
theorem Q092_step5_activity : FinancialAdvisers.tiedActivityAllowed 1 true .transmitsOrders = some true := by decide
theorem Q092_step7_custody : FinancialAdvisers.tiedAdviserCustodyAllowed .denied = some true := by decide
theorem Q092_placement_if_authorised :
    FinancialAdvisers.mayOffer ⟨2026, 7, 6⟩ true .unassessed .italianBank .instruments = some true := by decide
theorem Q092_step1_prospectus : SecuritiesOffers.securitiesOfferAllowed .full true true .established = some true := by decide

/-! ## Q093 -/
def q093 (suspicion : Bool) : EnhancedDueDiligence.Case := ⟨.low, suspicion, false, false, false, false, false⟩
theorem Q093_step2_4_simplified : (q093 false).simplifiedAllowed = true ∧
    EnhancedDueDiligence.Simplification.stands (q093 false).simplifiedAllowed .lessExtent = true ∧
    EnhancedDueDiligence.Simplification.stands (q093 false).simplifiedAllowed .lessFrequent = true := by decide
theorem Q093_step3_before (d : CustomerDueDiligence.Deferral) (s : Date) :
    CustomerDueDiligence.checkInTime .relationship s .before d = some true := rfl
theorem Q093_step5_suspicion_ends_it : (q093 true).simplifiedAllowed = false := by decide

/-! ## Q095 -/
theorem Q095_step1_tasks : EnhancedDueDiligence.ThirdParty.may .intermediaryInUnion .identification false false = true ∧
    EnhancedDueDiligence.ThirdParty.may .intermediaryInUnion .verification false false = true ∧
    EnhancedDueDiligence.ThirdParty.may .intermediaryInUnion .purpose false false = true := by decide
theorem Q095_step2_3_4_reliance (doubts : Bool) :
    EnhancedDueDiligence.relianceMissing doubts true (fun _ => true) = [] := by cases doubts <;> decide
theorem Q095_step5_monitoring_stays :
    EnhancedDueDiligence.ThirdParty.may .intermediaryInUnion .monitoring false false = false := by decide

/-! ## Q096 (partial: step 6, liquidation of the company, and the duties of steps 4 and 5 are not modelled) -/
theorem Q096_step2_3_appropriation : ItalianLaw.Civil.Security.FinancialPledge.forfeitureStands
    ⟨.notNatural, .institution, true, true, false, false, true, true⟩ = some true := by decide
theorem Q096_step1_booked : SecuritiesAccounts.encumbranceExists true true = true := by decide

/-! ## Q097 -/
theorem Q097_step3_advertising_before_prospectus :
    SecuritiesOffers.advertisingTimeAllowed .other (some ⟨2026, 11, 16⟩) ⟨2026, 11, 2⟩ = some false := by decide
theorem Q097_step3_not_yet_published (d : Date) :
    SecuritiesOffers.advertisingTimeAllowed .other none d = some false := rfl

/-! ## Q098 -/
theorem Q098_is_solicitation : ShareholderProxies.Request.solicit ⟨900, 0, true, false⟩ = some true ∧
    ShareholderProxies.solicitationRulesApply false .listedShares = true := by decide
theorem Q098_step4_several_meetings : ShareholderProxies.spanAllowed true .otherGrant .severalMeetings = false ∧
    ShareholderProxies.SolicitedProxy.complies ⟨true, true, false, false, true, true, true⟩ = false := by decide

/-! ## Q099 -/
theorem Q099_step2_group : SuspiciousTransactions.Disclosure.allowed .sameGroup = true := by decide
theorem Q099_step4_use : SuspiciousTransactions.sharedInformationUseAllowed false = true := by decide
theorem Q099_step5_client_not_told : SuspiciousTransactions.Disclosure.allowed .clientOrThird = false := by decide
theorem Q099_step6_authority : SuspiciousTransactions.Disclosure.allowed .authority = true := by decide

end Matches
