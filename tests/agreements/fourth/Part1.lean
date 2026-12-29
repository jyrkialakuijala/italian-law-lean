import ItalianLaw

open ItalianLaw ItalianLaw.Core

/-! ## P001: regulation of a condominium that lets the administrator hold proxies -/

/-- 26 owners; a written proxy to the administrator, for one owner of 38 thousandths, does not stand. -/
theorem P001_proxy_to_administrator_void :
    Civil.Condominium.proxyStands true true 26 1000 1 38 = false := by decide

/-- A clause of the regulation that departs from art. 67 of the implementing provisions does not stand. -/
theorem P001_clause_departs_from_art_67 :
    (Civil.Condominium.Clause.departsFromImplementing 67).stands = some false := by decide

/-- The sanction of 100 euro is within the limit: only the clause on proxies fails. -/
theorem P001_sanction_stands : (Civil.Condominium.Clause.sanction (euros 100) false).stands = some true := by decide

/-! ## P003: home loan with a charge of 450 euro for the transfer to another bank -/

theorem P003_charge_on_transfer_void :
    Business.BankContracts.burdenOnTransferVoid true false = some true ∧
    Civil.Claims.barToMovingVoid ⟨true, true, false⟩ = some true := by decide

/-! ## P004: mandate to a registered estate agent -/

theorem P004_commission_and_expenses :
    Business.Agency.isMediator true false = true ∧
    Civil.Brokerage.commissionDue .estateAgent true true .firm = some true ∧
    Civil.Brokerage.expensesDue .estateAgent true false = some true ∧
    Civil.Brokerage.mustDisclose true true true = true := by decide

theorem P004_agreed_fee_governs (b : Bool) (says : Business.Agency.Source → Bool) (h : says .parties = true) :
    Civil.Brokerage.feeBy .estateAgent b says = some (.general .parties) :=
  (Civil.Brokerage.agreed_commission_wins .estateAgent b says rfl h).1

/-! ## P005: package travel, compensation limited to three times the price -/

/-- The clause exempts injury to persons and damage by intent or negligence, so only other damage is under the limit. -/
theorem P005_limit_stands (a : NatCents) :
    Business.PackageTravel.limitStands (euros 2340) (euros 780) ⟨a, false, .denied⟩ = some true := by
  simp [Business.PackageTravel.limitStands, euros, Finding.decide]

theorem P005_transfer_and_copy :
    Business.PackageTravel.mayTransfer ⟨2026, 6, 27⟩ ⟨2026, 7, 4⟩ true true = true ∧
    Business.PackageTravel.copyGiven false true true .paper = true := by decide

/-! ## P007: easement in favour of a house still to be built -/

/-- No effect until the house is built, and from that day on it has effect: exactly what clause 2 says. -/
theorem P007_effect_from_building (built : Date) :
    Civil.Servitudes.effectiveFrom ⟨2026, 5, 12⟩ (some none) = none ∧
    Civil.Servitudes.effectiveFrom ⟨2026, 5, 12⟩ (some (some built)) = some built := ⟨rfl, rfl⟩

theorem P007_arises_in_due_form :
    Civil.Servitudes.isServitude true true true = true ∧ Civil.Servitudes.Origin.contract.possible true = true ∧
    Civil.ContractForm.voidForForm .easementUseHabitation .publicDeed = some false ∧
    (Civil.RealEstate.LandDeed.mk ⟨2026, 5, 12⟩ .easement true .none none .nothing).void = false := by decide

/-! ## P009: lease for tourism -/

/-- The act on dwellings does not impose its terms and rents; writing is required; the lease ends without notice; the
    deposit is one month of rent. -/
theorem P009_tourist_lease :
    Civil.Leases.reformApplies .tourist false = false ∧ Civil.Leases.writingRequired true 0 = true ∧
    Civil.Leases.renewedInSilence false false false = false ∧
    Civil.Leases.depositAllowed false (euros 1500) (euros 1500) = true := by decide

/-! ## P012: sale of a business with two contracts left to the seller -/

theorem P012_contracts_excluded_by_pact :
    Business.NonCompetition.contractPasses true false = false ∧
    Business.NonCompetition.contractPasses false false = true := by decide

theorem P012_competition_form_and_debts :
    Business.NonCompetition.SellerPact.outcome ⟨.denied, some 60⟩ = .binds 60 ∧
    Business.BusinessTransfer.Deed.defects ⟨true, true, true, true⟩ = [] ∧
    Business.NonCompetition.debtors false false true true = (true, some true) ∧
    Business.BusinessTransfer.unionNoticeDue 0 = false := by decide

/-! ## P013: pact to stay in co-ownership for ten years -/

theorem P013_ten_years_stand :
    (⟨2026, 4, 7⟩ : Date).addYears 10 = ⟨2036, 4, 7⟩ ∧ Family.SuccessionAgreements.undividedYears 10 = 10 ∧
    Civil.CoOwnership.mayAskDissolution true false false = false := by decide

/-! ## P016: agile work -/

theorem P016_agile_agreement :
    Labour.IndependentWork.isAgile true true true false = true ∧
    Labour.IndependentWork.agileNoticeStands false .employer 30 = true ∧
    Labour.IndependentWork.agileNoticeStands false .worker 30 = true ∧
    Labour.IndependentWork.treatmentStands .established = some true ∧
    Labour.WorkingTime.Shift.dailyRest ⟨720, 0, 720⟩ := by decide

/-! ## P017: domestic worker, three of the four weeks of leave paid instead of taken -/

theorem P017_leave_cannot_be_paid :
    (Labour.DomesticWork.Service.mk true true true 420).regime = some .act1958 ∧
    Labour.DomesticWork.leaveDays .act1958 .manual false = 28 ∧
    Labour.WorkingTime.payableLeaveDays 28 7 false = 0 ∧ ¬ Labour.WorkingTime.leaveTaken 7 0 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  unfold Labour.WorkingTime.leaveTaken; omega

/-! ## P018: cooperative with a ban on transfers -/

/-- With the ban the member may leave after two years with ninety days of notice, as clause 4 says. -/
theorem P018_withdrawal_despite_ban :
    Business.Cooperatives.withdrawalForBanFrom ⟨2026, 4, 15⟩ = ⟨2028, 4, 15⟩ ∧
    Business.Cooperatives.outAfterBan ⟨2028, 4, 16⟩ = (⟨2028, 4, 16⟩ : Date).addDays 90 ∧
    Business.Cooperatives.mayWithdraw true true false = true := by decide

theorem P018_rest_of_the_deed :
    Business.Cooperatives.formMet .publicDeed = true ∧ Business.Cooperatives.enoughMembers 11 true false = true ∧
    Business.Cooperatives.votesStand false false 1 1 11 = true ∧ Business.Cooperatives.boardLawful 3 3 0 = true ∧
    Business.Cooperatives.rebateRuleStands true = true ∧
    Business.Cooperatives.holdingLimit false false 11 (euros 5500) = some (euros 100000) := by decide

/-! ## P019: payment account, 35 euro for closing -/

/-- The chapter cannot be excluded towards a consumer, and a departure from it to the harm of the client does not stand.
    The rule departed from is art. 126-septies(1), quoted at `providerMayWithdraw`: withdrawal «senza spese di chiusura». -/
theorem P019_closing_charge_does_not_stand :
    Business.BankContracts.chapterExcludable true false = false ∧
    Business.BankContracts.departureStands false = false := by decide

/-! ## P021: bulk sale of future claims for thirty-six months -/

theorem P021_future_claims_beyond_24_months :
    (Civil.Claims.FactoringSale.mk true true true true true).governed = true ∧
    (Civil.Claims.Sold.futureInBulk (some 36) true).admitted = some false := by decide

/-! ## P022: usufruct of a company for thirty-five years -/

theorem P022_usufruct_cut_to_thirty_years :
    Civil.RealRights.usufructEnd ⟨2026, 6, 8⟩ .legalPerson (some ⟨2061, 6, 7⟩) = some ⟨2056, 6, 8⟩ := by decide

/-! ## P023: insurance on the death of an employee who does not consent -/

theorem P023_no_consent_not_valid :
    (Civil.Insurance.Foundations.mk true false false true false).valid = false := by decide

/-! ## P024: family enterprise with wife, son and brother-in-law -/

/-- All three are family (the brother of the wife is an in-law of the second degree), work there, and have no other
    relation. -/
theorem P024_all_three_take_part :
    Family.PropertyRegime.takesPart .spouse true false = true ∧
    Family.PropertyRegime.takesPart (.blood 1) true false = true ∧
    Family.PropertyRegime.takesPart (.affinity 2) true false = true := by decide
