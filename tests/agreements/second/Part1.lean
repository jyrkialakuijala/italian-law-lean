import ItalianLaw

open ItalianLaw ItalianLaw.Core

/-! ## D001: negotiated cap on damages for personal injury of a consumer (letter a) -/
theorem D001_injury_cap_void :
    Business.Consumers.Term.void ⟨some .a, .unassessed, .established, false, false, false⟩ = some true := by decide

/-! ## D003: interest of each quarter added to the capital by a clause agreed in advance.
The quarter 1 April - 30 June 2026 falls due on 30 June; the only agreement is of 26 March 2026. -/
theorem D003_no_compounding :
    ¬ Civil.Interest.Compounding.allowedOn
      ⟨false, ⟨2026, 6, 30⟩, ⟨2026, 3, 31⟩, ⟨2026, 6, 30⟩, none, some ⟨2026, 3, 26⟩⟩ ⟨2026, 7, 1⟩ :=
  Civil.Interest.no_compounding_in_advance _ ⟨2026, 3, 26⟩ _ rfl rfl rfl (by decide)

/-! ## D004: waiver of the reduction of a gift while the donor is alive -/
theorem D004_waiver_of_reduction :
    Family.SuccessionAgreements.mayWaiveReduction true = false ∧
    Family.SuccessionAgreements.Pact.renouncesExpectedRights.isVoid false false = true := by decide

/-! ## D006: stake of 100 euros on a bicycle race between the riders (sport, skill, stake not excessive for
persons with a regular income) -/
theorem D006_winner_may_sue :
    Criminal.ForbiddenAgreements.recoverable .sport 100 .denied 0 = some 100 := by decide
theorem D006_no_game_of_chance :
    Criminal.ForbiddenAgreements.gameOfChance true false = false ∧
    Criminal.ForbiddenAgreements.gamingOffence false true false true true = false := by decide

/-! ## D007: ordinary dwelling (A/2), clause that the lease ends if the flat is sold -/
theorem D007_release_on_sale_void :
    Civil.Leases.reformApplies .ordinary false = true ∧
    Civil.Leases.releaseOnSaleStands true (Civil.Leases.freeTerms .dwelling (euros 8520) false) = false := by decide

/-! ## D008: the mortgaged flat passes to the lender if the loan is not repaid -/
theorem D008_forfeiture_pact_void : Civil.Security.forfeitureStands .mortgaged false = some false := by decide

/-! ## D010: a bidder is paid to stay away from the public auction of a municipality -/
theorem D010_collusion :
    Criminal.ForbiddenAgreements.collusionCrime .publicTender true true false = true ∧
    Criminal.ForbiddenAgreements.contractVoid .established false = some true := by decide

/-! ## D011: goods for the profession of one spouse brought into the agreed community, by public deed -/
theorem D011_professional_goods_excluded :
    (Family.PropertyRegime.Clause.bringsIn .professional).standing true false = some .forbidden := by decide

/-! ## D013: sale of cut hair: no permanent diminution, nothing in the text against law, public order or morals -/
theorem D013_hair_may_be_sold :
    Public.ThePerson.disposalOfBody false false .denied = some .stands := by decide

/-! ## D014: unsolicited visit at home; goods delivered by 15 May 2026, clause ends the withdrawal after 14 days -/
theorem D014_fourteen_days_too_short :
    Business.Consumers.rulesApply true none true (euros 1480) = true ∧
    Business.Consumers.longPeriod true false false false = some true ∧
    Business.Consumers.Contract.withdrawalEnd ⟨true, ⟨2026, 5, 15⟩, some ⟨2026, 4, 22⟩⟩ = ⟨2026, 6, 14⟩ ∧
    (⟨2026, 5, 15⟩ : Date).addDays 14 < ⟨2026, 6, 14⟩ ∧
    Business.Consumers.rightsClauseBinds true = false := by decide +kernel

/-! ## D015: contract of six months ended on 31 July, new fixed term from 7 August 2026 -/
theorem D015_converts :
    Date.daysBetween ⟨2026, 7, 31⟩ ⟨2026, 8, 7⟩ = 7 ∧ Labour.Contracts.convertsByRehiring 6 7 ∧
    Labour.Contracts.history [.contract 0 6 false, .contract 7 5 false] .start = none := by
  refine ⟨by decide +kernel, ?_, by decide⟩
  unfold Labour.Contracts.convertsByRehiring; decide

/-! ## D016: sale of a flat with a right to buy back within five years at the same price -/
theorem D016_buy_back_within_limits :
    Civil.Sale.buyBackMonths true (some 60) = some 60 ∧
    Civil.Sale.buyBackPrice (euros 142000) (euros 142000) = euros 142000 := by decide
theorem D016_permit_stated (began : Date) :
    (Civil.RealEstate.BuildingDeed.mk .realRight true false false began false .permit none).void = some false :=
  Civil.RealEstate.permit_stated_is_safe _ rfl rfl
theorem D016_cadastral_statements :
    (Civil.RealEstate.CadastralDeed.mk ⟨2026, 4, 16⟩ .publicDeed .realRight true true true true true false).void
      = false := by decide

/-! ## D017: pact of an agent for Veneto that also covers Friuli-Venezia Giulia and Brescia.
The duration is in order and with the same zone the pact would bind; with the wider zone it breaks the article. -/
theorem D017_zone_too_wide :
    Business.NonCompetition.AgentPact.outcome ⟨true, false, true, true, some 18⟩ = .undecided ∧
    Business.NonCompetition.AgentPact.outcome ⟨true, true, true, true, some 18⟩ = .binds 18 := by decide

/-! ## D018: the surety of future debts gives up in advance the release of art. 1956 -/
theorem D018_advance_waiver_void :
    Civil.Security.advanceWaiverStands .releaseByCredit = some false := by decide

/-! ## D019: shift 15.45-23.45, next one from 8.45: nine hours of rest -/
theorem D019_rest_too_short : ¬ Labour.WorkingTime.Shift.lawful ⟨480, 20, 540⟩ := by decide

/-! ## D020: 18 000 euros to the donor of a kidney -/
theorem D020_reward_void :
    Public.ThePerson.GiftClause.reward.standing = some .void ∧
    (∀ g : Public.ThePerson.LivingGift, g.free = false → g.permitted = false) := by
  refine ⟨by decide, fun g h => ?_⟩
  simp [Public.ThePerson.LivingGift.permitted, h]

/-! ## D021: villa of category A/8 let for two years without renewal, under the Civil Code -/
theorem D021_civil_code_governs :
    Civil.Leases.reformApplies .listedOrLuxury false = false ∧
    Civil.Leases.renewedInSilence false false false = false ∧
    Civil.Leases.beyondOrdinaryAdministration 24 1 = false := by decide
theorem D021_deposit_and_sublease :
    Civil.Leases.depositAllowed false (euros 2900) (euros 5800) = true ∧
    Civil.Leases.transferAllowedByCode .wholeSublease false false true false = false := by decide

/-! ## D022: spouses with separate goods; free, revocable mandate to manage, with yearly account -/
theorem D022_separation_chosen_at_wedding :
    Family.PropertyRegime.Clause.separateGoods.standing false true = some .stands := by decide
theorem D022_mandate_with_account :
    Family.PropertyRegime.fruitsDue .withAccount 0 0 = none ∧
    Business.Agency.revocationEnds ⟨false, false, false, false, false⟩ true .unassessed = some true ∧
    Business.Agency.revocationDamages ⟨false, false, false, false, false⟩ false false .unassessed = some false := by
  decide

/-! ## D024: family pact: business to a daughter, son paid in full, wife paid in part and waiving the rest -/
theorem D024_pact_stands :
    Family.SuccessionAgreements.FamilyPact.stands ⟨true, true, .established, true⟩ = some true ∧
    Family.SuccessionAgreements.everybodyTakesPart [1, 2, 3] [0, 1, 2, 3] = true ∧
    Family.SuccessionAgreements.Pact.renouncesExpectedRights.isVoid false true = false ∧
    Family.SuccessionAgreements.subjectToReductionOrCollation true = some false := by decide
theorem D024_payments :
    Family.SuccessionAgreements.participantPayment 800000
      ((Family.ForcedHeirship.reserve true 2 false).children / 2) 0 = 200000 ∧
    Family.SuccessionAgreements.participantPayment 800000
      (Family.ForcedHeirship.reserve true 2 false).spouse 150000 = 50000 := by decide +kernel

/-! ## D025: franchise for thirty months -/
theorem D025_term_too_short : ¬ Business.Agency.franchiseTermLawful (some 30) 24 := by decide
