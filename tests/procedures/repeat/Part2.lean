import ItalianLaw

open ItalianLaw.Core ItalianLaw.Business

/-! ## Q026 (legal) -/
theorem Q026_leaves_without_notice (s : ShareholderAgreements.Subject) (hs : s ≠ .other) (st c w : Bool) (n : Option Nat) :
    (⟨s, true, true, st, c, w, n⟩ : ShareholderAgreements.Pact).leavesForOffer true true = true ∧
    (⟨s, true, true, st, c, w, n⟩ : ShareholderAgreements.Pact).leavesForOffer true false = false := by
  cases s <;> simp_all [ShareholderAgreements.Pact.leavesForOffer, ShareholderAgreements.Pact.limits]

/-! ## Q027 (illegal, step 3) -/
theorem Q027_step3_recommends_on_inside_information :
    InsideInformation.insiderCrime .admittedOrAsked .noExemption .positionOrWork (.recommends true) = some true := by decide

/-! ## Q028 (legal) -/
theorem Q028_step1_scope_and_dormancy :
    DormantAccounts.inScope .securitiesDeposit (euros 100 + 1) = true ∧
    DormantAccounts.inScope .securitiesDeposit (euros 100) = false ∧
    DormantAccounts.countsAsMovement (.intermediary false) = false ∧
    DormantAccounts.dormant ⟨2016, 1, 10⟩ [] ⟨2026, 1, 28⟩ = some true := by decide
theorem Q028_step2_invitation :
    (⟨.registeredLetterWithReceipt, true, 180, true, true, true⟩ : DormantAccounts.Invitation).complies = true := by decide
theorem Q028_step3_movement_saves (r m : Date) (h : m ≤ DormantAccounts.instructionsBy r) (t : Date) :
    DormantAccounts.extinguished (some r) [m] false t = some false :=
  DormantAccounts.movement_saves r m [m] false t (by simp) h
theorem Q028_step4_5_dates :
    DormantAccounts.ministryReportBy 2026 = ⟨2027, 3, 31⟩ ∧ DormantAccounts.transferBy 2026 = ⟨2027, 5, 31⟩ := by decide

/-! ## Q029 (illegal, step 4) -/
theorem Q029_step4_transfer_before_proof :
    ItalianLaw.Tax.InvestmentIncome.mayCarryOut ⟨2026, 9, 16⟩ .securities ⟨false, false, false, false⟩ none = some false := by
  decide

/-! ## Q030 (legal) -/
theorem Q030_use_with_written_consent :
    InvestmentServices.forbiddenUse .italianBank .instruments true true = some false ∧
    InvestmentServices.forbiddenUse .italianBank .instruments true false = some true := by decide

/-! ## Q031 (illegal, step 5) -/
theorem Q031_step5_charge_for_paper :
    (⟨true, true, .paper, 250, true⟩ : InvestmentServices.Delivery).complies = false := by decide

/-! ## Q032 (legal) -/
theorem Q032_steps1_2_standing_request :
    (SecuritiesAccounts.Occasion.meeting false true).duty = some true ∧
    (SecuritiesAccounts.Occasion.meeting false true).complies true = true := by decide
theorem Q032_step3_record_date (isOpen : Date → Bool) (d : Date) :
    SecuritiesAccounts.recordDate isOpen .traded d = SecuritiesAccounts.openDayBefore isOpen 60 7 d := rfl
theorem Q032_step3_communication :
    SecuritiesAccounts.meetingCommunicationComplies .traded true true true false = true := by decide
theorem Q032_step4_later_entries (a b : Nat) : SecuritiesAccounts.votingUnits a b = a := rfl
/-- Fifth open day before, against the last day (third open day before), for a meeting on 20 October 2026. -/
theorem Q032_step5_in_time :
    SecuritiesAccounts.openDayBefore SecuritiesAccounts.weekdays 60 5 ⟨2026, 10, 20⟩ = some ⟨2026, 10, 13⟩ ∧
    SecuritiesAccounts.communicationDeadline SecuritiesAccounts.weekdays .traded ⟨2026, 10, 20⟩ none none
      = some ⟨2026, 10, 15⟩ := by decide
theorem Q032_step6_sale_free :
    SecuritiesAccounts.blockingClauseAllowed .traded 2 = false ∧
    SecuritiesAccounts.mustCorrect .traded false true = false := by decide

/-! ## Q033 (legal) -/
theorem Q033_rules_in_force : InvestmentServices.researchRulesApply ⟨2026, 9, 14⟩ = true := by decide
theorem Q033_steps1_5_joint_payment :
    (⟨true, true, true, true, .jointly, true, true⟩ : InvestmentServices.ThirdPartyResearch).complies = true := by decide
/-- The conditions of delegated regulation 2017/565 are supplied as met; the text does not state them. -/
theorem Q033_step6_label :
    (⟨.established, true, .established, false, .unassessed⟩ : InvestmentServices.Research).complies = some true := by decide

/-! ## Q034 (legal) -/
/-- Issue with code C: separation is not sufficient, but the client is told. -/
theorem Q034_steps1_5_disclosed_conflict :
    (⟨.established, .established, .denied, true, true, true, true⟩ : InvestmentServices.ConflictHandling).complies
      = some true := by decide
/-- Issue without code C: the arrangements suffice. -/
theorem Q034_step3_no_code :
    (⟨.established, .established, .established, false, false, false, false⟩ :
      InvestmentServices.ConflictHandling).complies = some true := by decide

/-! ## Q035 (illegal, step 4) -/
theorem Q035_step4_deleted_after_five_years :
    SuspiciousTransactions.mayDelete (some ⟨2026, 1, 26⟩) ⟨2031, 1, 27⟩ = false ∧
    SuspiciousTransactions.keepUntil ⟨2026, 1, 26⟩ = ⟨2036, 1, 26⟩ := by decide

/-! ## Q036 (legal) -/
theorem Q036_step1_no_solicitation : (⟨0, 0, false, false⟩ : ShareholderProxies.Request).solicit = some false := by decide
theorem Q036_steps2_4_conflict :
    ShareholderProxies.Tie.control.conflict = some true ∧
    ShareholderProxies.proxyAllowed ShareholderProxies.Tie.control.conflict true true = some true := by decide
theorem Q036_step3_form :
    ShareholderProxies.ProxyForm.paper.valid = some true ∧
    ShareholderProxies.spanAllowed false .otherGrant .oneMeeting = true ∧
    ShareholderProxies.proxyClauseStands false false = true ∧
    (⟨1, 1, false, false, false⟩ : ShareholderProxies.Appointment).numberAllowed = true := by decide
/-- Eighteen months after a meeting that ended on 30 April 2026. -/
theorem Q036_step6_kept :
    ShareholderProxies.keptLongEnough ⟨2026, 4, 30⟩ ⟨2027, 10, 30⟩ ⟨2027, 10, 30⟩ true = true := by decide

/-! ## Q037 (illegal, step 3) -/
theorem Q037_step3_high_risk_seat (like supervised byAuthority : Bool) (m : EnhancedDueDiligence.Task) :
    (EnhancedDueDiligence.ThirdParty.intermediaryOutside like supervised).may m true byAuthority = false :=
  EnhancedDueDiligence.not_from_high_risk_country _ _ _ (by simp)

/-! ## Q038 (illegal, step 2) -/
theorem Q038_step2_five_thousand_in_cash :
    (⟨.ordinary, .privateParties, ⟨2026, 5, 4⟩, [euros 5000], true, .denied⟩ :
      ItalianLaw.Civil.CashPayments.Transfer).forbidden = some true := by decide

/-! ## Q039 (illegal, step 3) -/
theorem Q039_step3_draft_form (p : InvestmentFunds.PreMarketing) (h : p.subscriptionForms = true) : p.complies = false :=
  InvestmentFunds.forms_never_in_premarketing p h
theorem Q039_step3_as_stated :
    (⟨true, false, true, false, true, false, true, true, false⟩ : InvestmentFunds.PreMarketing).complies = false := by decide

/-! ## Q042 (legal) -/
theorem Q042_steps1_2_4_price (c : NatCents) : InvestmentContracts.priceOwed false true c = c := rfl
/-- Conformity with the delegated acts of directive 2014/65/EU is supplied; the text does not state it. -/
theorem Q042_step3_form :
    (⟨false, false, .writing, true, false, true, .established⟩ : InvestmentContracts.ServiceContract).complies = some true ∧
    (⟨false, false, .writing, true, false, true, .established⟩ : InvestmentContracts.ServiceContract).void = some false := by
  decide

/-! ## Q043 (legal) -/
theorem Q043_step1_prospectus :
    (⟨true, .approved ⟨2026, 7, 1⟩, some ⟨2026, 7, 2⟩, ⟨2026, 7, 6⟩, true, .established⟩ :
      SecuritiesOffers.ProspectusProcedure).complies = some true := by decide
theorem Q043_step2_supplement : SecuritiesOffers.supplementStep true true .denied = some true := by decide
theorem Q043_steps3_4_term :
    SecuritiesOffers.supplementWorkingDays ⟨2026, 7, 13⟩ = 3 ∧
    SecuritiesOffers.supplementStatesTerm ⟨2026, 7, 13⟩ (some 5) = true := by decide
theorem Q043_steps4_6_revocation :
    SecuritiesOffers.revocableAfterSupplement true ⟨2026, 7, 13⟩ ⟨2026, 7, 10⟩ ⟨2026, 9, 30⟩ none 5 5 = some true ∧
    SecuritiesOffers.revocableAfterSupplement true ⟨2026, 7, 13⟩ ⟨2026, 7, 10⟩ ⟨2026, 9, 30⟩ none 5 6 = some false := by decide

/-! ## Q044 (legal) -/
theorem Q044_steps3_6_burden_of_proof : InvestmentContracts.firmProvesDiligence true true = some true := by decide

/-! ## Q045 (legal) -/
theorem Q045_step1_right_at_any_time :
    InvestmentContracts.PortfolioClause.noWithdrawalBeforeADay.void = some true ∧
    InvestmentContracts.PortfolioStep.ignoresWithdrawal.complies = false := by decide
/-- Ninety days are taken as adequate notice. -/
theorem Q045_step5_firm_withdraws (cause : Finding) : Agency.renunciationDamages true true cause = some false := by
  cases cause <;> decide

/-! ## Q046 (legal) -/
theorem Q046_steps3_5_no_custody : FinancialAdvisers.tiedAdviserCustodyAllowed .denied = some true := by decide
theorem Q046_step2_activity : FinancialAdvisers.tiedActivityAllowed 1 true .placesServices = some true := by decide
/-- Only the duty on the adviser's other business is not mentioned. -/
theorem Q046_steps1_6_7_duties :
    FinancialAdvisers.missingDuties (fun d => d != .otherBusinessContained) = [.otherBusinessContained] := by decide

/-! ## Q047 (illegal, step 3) -/
theorem Q047_step3_survivor_alone :
    BankOperations.mayOpenAlone false true = false ∧
    ∀ a b c d e, (ItalianLaw.Tax.InvestmentIncome.Opening.mk a b c true false d e).lawful = false :=
  ⟨rfl, ItalianLaw.Tax.InvestmentIncome.survivor_cannot_open_alone⟩

/-! ## Q048 (illegal, step 2) -/
theorem Q048_step2_three_years :
    PensionFunds.Clause.limitsTransfer.allowed = some false ∧
    PensionFunds.transferAllowed ⟨2024, 3, 1⟩ ⟨2026, 5, 5⟩ false = true := by decide

/-! ## Q049 (legal) -/
theorem Q049_steps2_3_nothing_moves (act : AssetFreezes.Act) :
    AssetFreezes.forbidden .funds act .none = some true ∧ AssetFreezes.mayBeMadeAvailable true false = some false :=
  ⟨rfl, rfl⟩
theorem Q049_step4_twenty_days (measure held : Date) (h : ¬ measure < held) :
    AssetFreezes.communicateBy measure held = measure.addDays 30 := by
  simp [AssetFreezes.communicateBy, h, plainExpiry, Span.lastDay]
theorem Q049_step4_example :
    (⟨2026, 7, 10⟩ : Date).addDays 20 ≤ AssetFreezes.communicateBy ⟨2026, 7, 10⟩ ⟨2026, 1, 1⟩ ∧
    AssetFreezes.communicationMissing .funds (fun i => i != .toCurrencyPolice) = [] := by decide
theorem Q049_step5_other_data : AssetFreezes.otherDataComplies true false false .established = some true := by decide
theorem Q049_step6_seizure : AssetFreezes.freezeStopsSeizure = false := rfl

/-! ## Q050 (illegal, step 3) -/
theorem Q050_step3_adviser_holds_cash : FinancialAdvisers.tiedAdviserCustodyAllowed .established = some false := by decide
