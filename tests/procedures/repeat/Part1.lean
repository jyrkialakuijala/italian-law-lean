import ItalianLaw

open ItalianLaw.Core

namespace Matches

/-! ## Q001 — step 2: 90 days in place of 180 -/
section
open ItalianLaw.Business.DormantAccounts
theorem Q001_invitation_90_days :
    (Invitation.mk .registeredLetterWithReceipt true 90 true true true).complies = false := by decide
/-- Step 3: extinguished at day 91 from receipt, still inside the term. -/
theorem Q001_extinction_too_early :
    extinguished (some ⟨2026, 4, 1⟩) [] false (Date.addDays ⟨2026, 4, 1⟩ 91) = some false := by decide
end

/-! ## Q002 — step 6: statement of suitability after a contract signed at the branch -/
section
open ItalianLaw.Business.InsuranceDistribution
theorem Q002_statement_after_signature (complete rightAfter accepted couldDelay : Bool) :
    suitabilityStatementOk complete true false rightAfter false accepted couldDelay = false :=
  no_late_statement_at_desk complete true rightAfter accepted couldDelay
end

/-! ## Q003 — steps 2 and 4: label "issuer-sponsored" without the Union code of conduct -/
section
open ItalianLaw.Business.InvestmentServices
theorem Q003_rules_apply : researchRulesApply ⟨2026, 10, 12⟩ = true := by decide
theorem Q003_label_without_code (labelled : Bool) (cond : Finding) :
    (Research.mk .established labelled cond true .denied).complies = some false := by
  cases labelled <;> cases cond <;> decide

/-! ## Q004 — step 4: silence in place of written consent -/
theorem Q004_use_without_written_consent :
    forbiddenUse .italianBank .instruments true false = some true := by decide
end

/-! ## Q005 — former holders of public office -/
section
open ItalianLaw.Business.EnhancedDueDiligence
theorem Q005_step1_procedure : exposureProcedureComplies true true .established = some true := by decide
/-- Step 2: office ended eleven months before; enhanced measures due. -/
theorem Q005_step2_within_a_year : politicallyExposed (some ⟨2025, 7, 22⟩) ⟨2026, 6, 22⟩ = true ∧
    (Case.mk .ordinary false false false false true false).enhancedDue = some true := by decide
/-- Steps 3 and 4: fourteen months, risk not high. -/
theorem Q005_step4_ordinary_measures : politicallyExposed (some ⟨2025, 4, 22⟩) ⟨2026, 6, 22⟩ = false ∧
    (Case.mk .ordinary false false false false false false).enhancedDue = some false ∧
    (Case.mk .low false false false false false false).enhancedDue = some false := by decide
/-- Step 5: high risk, enhanced measures although more than a year has passed. -/
theorem Q005_step5_high_risk :
    (Case.mk .high false false false false false false).enhancedDue = some true := by decide
end

/-! ## Q006 — inside information -/
section
open ItalianLaw.Business.InsideInformation
theorem Q006_step2_disclosure :
    insiderCrime .admittedOrAsked .noExemption .positionOrWork (.tells .established false) = some false := by decide
theorem Q006_steps3_4_no_trade_no_tip :
    insiderCrime .admittedOrAsked .noExemption .positionOrWork .nothing = some false := by decide
/-- Step 5: advisers without the information recommend on public information only. -/
theorem Q006_step5_public_information :
    insiderCrime .admittedOrAsked .noExemption .positionOrWork (.recommends false) = some false := by decide
/-- Step 6: who got the data by mistake neither trades nor tips. -/
theorem Q006_step6_by_mistake :
    insiderCrime .admittedOrAsked .noExemption (.otherWay true) .nothing = some false := by decide
end

/-! ## Q007 — notice before advice, contract -/
section
open ItalianLaw.Business.InvestmentContracts
theorem Q007_notice : (AdviceNotice.mk true true true true .established).complies = some true := by decide
theorem Q007_step6_contract :
    (ServiceContract.mk false false .writing true false true .established).complies = some true := by decide
end

/-! ## Q008 — young sole heir -/
section
open ItalianLaw.Tax.InvestmentIncome
theorem Q008_step1_blocked :
    mayCarryOut ⟨2026, 6, 3⟩ .securities ⟨false, false, false, false⟩ none = some false := by decide
theorem Q008_steps2_3_release :
    mayCarryOut ⟨2026, 6, 3⟩ .securities ⟨false, false, false, false⟩
      (some ⟨true, 25, false, true, euros 7300, euros 7300, ⟨2026, 5, 4⟩⟩) = some true := by decide
theorem Q008_step5_no_more_than_the_taxes :
    mayCarryOut ⟨2026, 6, 3⟩ .securities ⟨false, false, false, false⟩
      (some ⟨true, 25, false, true, euros 7300 + 1, euros 7300, ⟨2026, 5, 4⟩⟩) = some false := by decide
end

/-! ## Q009 — step 4: burden of proof on the client -/
section
open ItalianLaw.Business
theorem Q009_burden_is_on_the_firm : InvestmentContracts.firmProvesDiligence true true = some true := by decide
theorem Q009_clause_void :
    (Consumers.Term.mk (some .t) .unassessed .denied false false false).void = some true := by decide
end

/-! ## Q010 — step 4: loans for own shares without the extraordinary meeting -/
section
open ItalianLaw.Business.ShareholderAgreements
theorem Q010_no_meeting (report : Bool) (amount used free : NatCents) :
    ¬ (Assistance.mk false false report amount used).lawful free := by
  simp [Assistance.lawful]
end

/-! ## Q011 — step 5: charge on withdrawal -/
section
open ItalianLaw.Business.FinancialAdvisers
theorem Q011_charge : withdrawalHandled
    ⟨true, .portfolioManagement, ⟨2026, 7, 13⟩, false, false, .rightStated⟩ ⟨2026, 7, 17⟩ (euros 35) true
      = some false := by decide
end

/-! ## Q012 — step 3: pledge without entry in the proper account -/
section
open ItalianLaw.Business.SecuritiesAccounts
theorem Q012_no_pledge (ground : Bool) : encumbranceExists ground false = false := by cases ground <;> decide
theorem Q012_books (a b d : Bool) : (ClientBooks.mk a b false d).comply = false := by
  cases a <;> cases b <;> cases d <;> decide
end

/-! ## Q013 — step 3: transfer of title as collateral by a retail client -/
theorem Q013_collateral_void :
    ItalianLaw.Business.InvestmentContracts.collateralVoid true true true = some true := by decide

/-! ## Q014 — step 4: sale and purchase with frozen funds -/
section
open ItalianLaw.Business.AssetFreezes
theorem Q014_sale_of_frozen_securities : forbidden .funds .transferOrDisposal .none = some true ∧
    forbidden .funds .management .none = some true ∧ Breach.void .actOnFrozenAsset = some true := by decide
end

/-! ## Q015 — step 4: check completed up to 45 days after the opening -/
section
open ItalianLaw.Business.CustomerDueDiligence
theorem Q015_day_45 (d : Deferral) :
    checkInTime .relationship ⟨2026, 3, 16⟩ (.after (Date.addDays ⟨2026, 3, 16⟩ 45)) d = some false := by
  have h : ¬ (Date.addDays ⟨2026, 3, 16⟩ 45 ≤ lastDayOfCheck ⟨2026, 3, 16⟩) := by decide
  simp [checkInTime, h]

/-! ## Q016 — check completed within 28 days at low risk -/
theorem Q016_step1_identification : (Identification.inPresence true true true).complies = true := by decide
theorem Q016_steps2_to_4_day_28 :
    checkInTime .relationship ⟨2026, 2, 9⟩ (.after (Date.addDays ⟨2026, 2, 9⟩ 28)) ⟨.low, true, true, .established⟩
      = some true := by decide
theorem Q016_step5_abstain : ItalianLaw.Business.SuspiciousTransactions.Obstacle.conduct ⟨true, false, false, false⟩
    = .abstainAndConsiderReport := by decide
theorem Q016_step6_before (d : Deferral) : checkInTime .relationship ⟨2026, 2, 9⟩ .before d = some true := rfl
end

/-! ## Q017 — step 3: commission of the fund managers kept in portfolio management -/
section
open ItalianLaw.Business.InvestmentContracts
theorem Q017_commission_kept (minor improves : Finding) (told : Bool) :
    (Benefit.mk true true minor improves told).mayBeKept .portfolioManagement = some false :=
  (money_never_kept _ rfl rfl).1

/-! ## Q020 — step 4: no copy to the client -/
theorem Q020_no_copy (acts : Finding) :
    (ServiceContract.mk false false .writing true false false acts).complies = some false := by
  cases acts <;> decide

/-! ## Q022 — subordinated bonds of 150 000 euros sold to retail clients -/
theorem Q022_contract_void :
    (BondContract.mk true true .subordinated (euros 150000) ⟨2026, 1, 1⟩).void = true ∧
    (BondContract.mk true true .subordinated (euros 150000) ⟨2026, 5, 31⟩).void = true := by decide
end

/-! ## Q018 and Q021 — internal reports -/
section
open ItalianLaw.Labour.Whistleblowing ItalianLaw.Labour.WhistleblowerProtection
theorem Q018_applies : applies ⟨false, 420, true, false⟩ .internal .unionAct = some true := by decide
theorem Q018_step1_channel :
    formsCompliant ⟨true, true, true, true, true, ⟨false, true, true, true, false⟩, false, false⟩ = some true ∧
    Setup.compliant ⟨false, 420, true, false⟩ false false
      ⟨true, true, true, true, true, ⟨false, true, true, true, false⟩, false, false⟩ = some true := by decide
theorem Q018_step2_minutes : documented .meeting .minutes true true = true := by decide
theorem Q018_step3_times :
    acknowledgedInTime ⟨2026, 3, 2⟩ (some ⟨2026, 3, 7⟩) = true ∧
    answeredInTime ⟨2026, 3, 2⟩ (some ⟨2026, 3, 7⟩) (some ⟨2026, 6, 7⟩) = true := by decide
theorem Q018_step4_identity : mayRevealReporter false false false = false ∧
    mayRevealReporter false false true = true := by decide
theorem Q018_step5_storage : mayStore ⟨2026, 6, 7⟩ ⟨2030, 6, 7⟩ true = true := by decide
theorem Q018_step6_retaliation : isRetaliation .changeOfDutiesPlacePayOrHours true true true = true ∧
    actVoid .reporter .established = some true := by decide

theorem Q021_applies : applies ⟨false, 310, true, false⟩ .internal .unionAct = some true := by decide
/-- Step 4: acknowledged on 16 November 2026, answered six months later. -/
theorem Q021_answer_after_six_months :
    answeredInTime ⟨2026, 11, 9⟩ (some ⟨2026, 11, 16⟩) (some ⟨2027, 5, 16⟩) = false := by decide
end

/-! ## Q019 and Q024 — substitute tax -/
section
open ItalianLaw.Tax.InvestmentIncome
theorem Q019_steps1_to_3 : (MissingData.mk true true false false true).compliant = true ∧
    (MissingData.mk true false true false true).compliant = true := by decide
theorem Q019_step4_suspended : (MissingData.mk true false false false false).compliant = true ∧
    (MissingData.mk true false false false true).compliant = false := by decide
theorem Q019_step5_tax_taken : custodianTaxes true false false false = true := by decide
theorem Q019_step6_average : costOfSold [(100, 1000), (300, 1400)] 100 = (100 * 520000, 400) := by decide

theorem Q024_option_during_the_year : optionGood true false false .duringPeriod = false := by decide
end

/-! ## Q023 — step 2: tied adviser of two firms -/
section
open ItalianLaw.Business.FinancialAdvisers
theorem Q023_two_principals (forPrincipal : Bool) (a : Activity) :
    tiedActivityAllowed 2 forPrincipal a = some false := two_principals_never 2 forPrincipal a (by decide)
end

/-! ## Q025 — step 3: promotional SMS without consent -/
section
open ItalianLaw.Public.PersonalData
theorem Q025_sms_without_consent (m : Message) (h : m.means = .otherElectronic) (c : m.consent = .noConsent) :
    m.allowed = some false := no_client_exception_for_sms m h c
end

end Matches
