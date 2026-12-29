import ItalianLaw

open ItalianLaw ItalianLaw.Core

/-! ## P076: mandate to give a painting to a donee whom the agent chooses freely -/
/-- The circle «those he deems deserving» is no category set by the donor: `anyDonee`. -/
theorem P076_mandate_void : Family.Gifts.LeftToAnother.stands .anyDonee = false := by decide

/-! ## P077: arbitration with the effects of a contract, in a separate written act -/
def P077_dispute : Public.Arbitration.Dispute := ⟨true, false, false, false⟩
def P077_agreement : Public.Arbitration.Agreement := ⟨.clause, .writing, true⟩
theorem P077_agreement_valid : P077_agreement.valid P077_dispute = true := by decide
theorem P077_three_arbitrators : Public.Arbitration.arbitrators (some 3) = 3 := by decide
theorem P077_contractual_award : Public.Arbitration.awardKind true = .contract := by decide

/-! ## P078: road haulage paid ninety days from the invoice, without a sector accord -/
theorem P078_ninety_days_void (sme allSme : Bool) (f : Finding) :
    Business.RoadHaulage.paymentTermStands 90 false
      (Civil.Interest.TermClause.mk 90 true false false false sme allSme f).validByDecree = some false := by
  simp [Business.RoadHaulage.paymentTermStands]

/-! ## P080: sports employment of eight years -/
theorem P080_term_stands :
    Labour.SportsWork.termStands ⟨2026, 8, 31⟩ ⟨2026, 9, 1⟩ ⟨2034, 8, 31⟩ = some true := by decide
theorem P080_assignment : Labour.SportsWork.assignmentAllowed true true true = true := by decide
theorem P080_arbitration_clause :
    Labour.SportsWork.arbitrationClauseComplete false true true = true ∧
    Public.Arbitration.Dispute.arbitrable ⟨true, false, true, true⟩ = true := by decide
theorem P080_hours : Labour.WorkingTime.overtime 40 = 0 := by decide

/-! ## P082: publishing contract that also cedes the rights of later laws -/
theorem P082_later_rights_not_ceded :
    Business.Copyright.Scope.included (some true) .rightsOfLaterLaws = false := by decide
/-- The rest of the contract stands. -/
theorem P082_rest_stands :
    (Business.Copyright.Edition.byEdition (some 2) (some 3000)).verdict .other = .stands ∧
    Business.Copyright.termClauseStands false 10 = true := by decide

/-! ## P084: gift to the former guardian before the account is approved -/
theorem P084_gift_void : Family.Gifts.voidForGuardianship .formerGuardian false false = true := by decide

/-! ## P085: used car, liability limited to twelve months -/
theorem P085_limit_stands : Business.Consumers.usedLimitStands true 12 = true := by decide
theorem P085_liability :
    Business.Consumers.Sale.liabilityMonths ⟨⟨2026, 11, 12⟩, ⟨2026, 11, 16⟩, false, 0, some 12⟩ = 12 := by decide
theorem P085_no_void_waiver : Business.Consumers.conformityWaiverVoid true true true = false := by decide

/-! ## P086: house tied for ninety years to housing of disabled persons -/
theorem P086_registrable :
    Civil.RealEstate.purposeRegistrable .publicDeed (.years 90) .established = some true := by decide
theorem P086_creditors :
    Civil.RealEstate.seizable true false = true ∧ Civil.RealEstate.seizable false false = false ∧
    Civil.RealEstate.seizable false true = true := by decide

/-! ## P089: the inventor cedes the right to be named as such -/
theorem P089_moral_right_not_ceded :
    Business.IndustrialProperty.InventionRight.transferable .toBeNamedInventor = false := by decide

/-! ## P093: gratuitous deposit, liability for slight fault excluded -/
theorem P093_exclusion_stands :
    Civil.Breach.exclusionVoid .debtor .slight false = false ∧ Civil.Breach.exclusionVoid .debtor .gross false = true := by decide
theorem P093_custody :
    Civil.Deposit.isDeposit true true true true = true ∧
    Civil.Deposit.mayDo false .usesIt = false ∧ Civil.Deposit.mayDo false .subDeposit = false ∧
    Civil.Deposit.mustGiveBack true (some ⟨false, true⟩) = true := by decide
theorem P093_costs (conservation returnCosts : NatCents) :
    Civil.Deposit.depositorOwes conservation 0 0 returnCosts = conservation + returnCosts := by
  simp [Civil.Deposit.depositorOwes]

/-! ## P094: sale of grass for eight months on land under rotation -/
theorem P094_less_than_a_year : (⟨2026, 10, 31⟩ : Date) < plainExpiry ⟨2026, 3, 1⟩ (.years 1) := by decide
/-- Allowed, and outside the rules on farm leases (least length, extension, pre-emption, assistance). -/
theorem P094_free_of_lease_rules :
    Civil.FarmLeases.Agreement.allowed .betweenCropsOrGrass = true ∧
    Civil.FarmLeases.Agreement.governedAsLease .betweenCropsOrGrass true = false := by decide

/-! ## P095: promotion contract with a pact not to promote rival sun creams, one year and three more -/
theorem P095_pact_binds :
    Business.NonCompetition.TraderPact.outcome ⟨true, true, some 48⟩ = .binds 48 ∧
    Business.NonCompetition.TraderPact.provable true = true := by decide
theorem P095_payment : (Labour.IndependentWork.Clause.paymentTerm 30).struck = some false := by decide

/-! ## P096: oral lease of a holiday dwelling -/
theorem P096_writing_missing :
    Civil.Leases.writingRequired true 0 = true ∧
    Civil.ContractForm.FormRule.satisfiedBy .writing .oral = false := by decide

/-! ## P097: the client may change the terms alone -/
theorem P097_clause_struck : Labour.IndependentWork.Clause.struck .unilateralChange = some true := by decide
theorem P097_worker_protected : Labour.IndependentWork.selfEmployedProtected true false = true := by decide
