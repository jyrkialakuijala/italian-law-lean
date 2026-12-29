import ItalianLaw

open ItalianLaw.Core
open ItalianLaw

/-! ## D076: fixed term of 8 months, 242 days; trial of 30 days of work where 16 are allowed -/
theorem D076_duration : Date.daysBetween ⟨2026, 9, 1⟩ ⟨2027, 4, 30⟩ + 1 = 242 := by decide
theorem D076_trial_too_long : Labour.Trial.longestFixedTermTrial 242 8 none = 16 ∧
    ∀ m, Labour.Trial.trialLengthLawful false (some (242, 8)) none none m 30 = some false := by
  refine ⟨by decide, fun m => ?_⟩
  simp [Labour.Trial.trialLengthLawful, Labour.Trial.longestTrialMonths, Labour.Trial.longestFixedTermTrial]
  exact fun _ => by decide

/-! ## D079: antichresis of twelve years, reduced to ten -/
theorem D079_reduced : Civil.Security.antichresisYears (some 12) = 10 ∧
    Civil.Security.antichresisYears (some 12) ≠ 12 := by decide

/-! ## D080: office of an architect, 6 + 6 -/
theorem D080_duration : Civil.Leases.duration false .selfEmployment (some 6) = 6 := by decide
theorem D080_index : Civil.Leases.indexClauseStands false .selfEmployment 6 75 = true := by decide
theorem D080_goodwill (c : Civil.Leases.EndCause) (contact : Bool) :
    Civil.Leases.goodwillOwed false .selfEmployment ⟨contact, true, false, false⟩ c false (some 0) = 0 := by
  cases c <;> cases contact <;> decide
theorem D080_withdrawal : Civil.Leases.Withdrawal.ends ⟨false, true, .unassessed, 6, true⟩ = some true := by decide
theorem D080_deposit : Civil.Leases.depositAllowed false (euros 800) (euros 2400) = true := by decide
theorem D080_form : Civil.Leases.writingRequired false 6 = false := by decide

/-! ## D081: renunciation, and acceptance, for a part only -/
theorem D081_void : Family.SuccessionAgreements.Renunciation.outcome
    ⟨true, true, false, .allWhoWouldTake, true, false⟩ = some .void := by decide
theorem D081_partial_acceptance :
    (Family.SuccessionAgreements.Act.declaresInWriting true).accepts = false := by decide

/-! ## D082: gift of a flat with usufruct for the donor and then for his wife -/
theorem D082_usufruct : Family.Gifts.usufructPermitted [[1]] = true := by decide
theorem D082_form : (Family.Gifts.Deed.mk .immovable true 2 false false .unassessed).formHolds = some true := by decide
theorem D082_return : Family.Gifts.comesBack .doneeAndDescendantsDieFirst true true true = true := by decide
theorem D082_eviction : Family.Gifts.evictionCover true false 0 0 = some .full := by decide
theorem D082_permit (began : Date) :
    (Civil.RealEstate.BuildingDeed.mk .realRight true false false began false .permit none).void = some false :=
  Civil.RealEstate.permit_stated_is_safe _ rfl rfl
theorem D082_cadastre : (Civil.RealEstate.CadastralDeed.mk ⟨2026, 6, 25⟩ .publicDeed .realRight true true true true
    true false).void = false := by decide

/-! ## D083: fixed term of exactly twelve months without a reason -/
theorem D083_history : Labour.Contracts.history [.contract 0 12 false] .start = some ⟨12, 12, 12, 0⟩ := by decide
theorem D083_twelve_months : (Date.addMonths ⟨2026, 9, 1⟩ 12).addDays (-1) = ⟨2027, 8, 31⟩ := by decide
theorem D083_quota : Labour.Contracts.fixedTermLawful none 40 42 3 0 := by decide
theorem D083_no_ban : Labour.Contracts.Setting.fixedTermForbidden ⟨false, false, false, false, true⟩ = false := by decide
theorem D083_week : Labour.WorkingTime.overtime 40 = 0 := by decide

/-! ## D084: dwelling on local terms, rent of 565 above the local maximum of 520 -/
theorem D084_rent : Civil.Leases.dwellingRent (euros 565) (some (euros 565)) (some (euros 520)) = some (euros 520) ∧
    euros 520 < euros 565 := by decide

/-! ## D086: consent of a child of thirteen to an online service -/
theorem D086_parents (birth today : Date) (h : completedAgeYears birth today = 13) :
    Public.DataAndTransparency.consentBy birth today = .parents := by
  simp [Public.DataAndTransparency.consentBy, h]

/-! ## D087: sale of a building begun in 1994 without the details of the permit -/
theorem D087_void (began : Date) (h : (⟨1985, 3, 17⟩ : Date) < began) :
    (Civil.RealEstate.BuildingDeed.mk .realRight true false false began false .nothing none).void = some true := by
  simp [Civil.RealEstate.BuildingDeed.void, Civil.RealEstate.BuildingDeed.void46,
    Civil.RealEstate.BuildingDeed.under46, Civil.RealEstate.PermitPaper.good46, h]
theorem D087_begun_1994 : (⟨1985, 3, 17⟩ : Date) < ⟨1994, 1, 1⟩ := by decide

/-! ## D088: assignment of a claim for support -/
theorem D088_assignment :
    (Family.SeparationAgreements.SupportClause.assignment .support).standing = some .forbidden := by decide

/-! ## D089: s.r.l. of 10 000 euros, a quarter paid, special right on profits -/
theorem D089_capital : Business.Companies.Company.srl.capitalAllowed (euros 10000) := by decide
theorem D089_paid : Business.Companies.paidEnough .srl ⟨euros 10000, 0, 0, false⟩ (euros 2500) 0 0 ∧
    euros 7000 ≤ 4 * euros 1750 ∧ euros 3000 ≤ 4 * euros 750 := by
  simp [Business.Companies.paidEnough, euros]
theorem D089_special_right (sme : Bool) :
    Business.ShareholderAgreements.SpecialRight.allowed sme .memberOnManagementOrProfits = some true := rfl
theorem D089_withdrawal : Business.ShareholderAgreements.noticeDays (some 180) = some 180 := by decide

/-! ## D090: sale by eight instalments with reserved title -/
theorem D090_one_missed : Civil.Sale.terminationForMissed (euros 6400) [euros 800] = some false := by decide
theorem D090_two_missed_general_rule : Civil.Sale.terminationForMissed (euros 6400) [euros 800, euros 800] = none ∧
    Civil.Breach.expressClauseTerminates true true = true := by decide
theorem D090_risk : (Civil.Sale.ReservedTitle.mk true false).buyerBearsRisk = true ∧
    (Civil.Sale.ReservedTitle.mk true false).buyerOwns = false := by decide
theorem D090_kept (received fairUse damages : NatCents) :
    Civil.Sale.keptAfterTermination .saleByInstalments received false none fairUse damages = fairUse + damages := rfl

/-! ## D091: portrait used with consent; uses that harm honour or decorum are excluded by clause 4 -/
theorem D091_portrait : (Public.ThePerson.PortraitUse.mk true none true .denied).lawful = some true := by decide

/-! ## D092: penalty of at most 6 per cent of 85 000 euros for mere delay, further damage agreed -/
theorem D092_with_performance : (Civil.Contract.Penalty.mk (euros 5100) true true).togetherWithPerformance = true := by
  decide
theorem D092_further_damage (damage : NatCents) (f : Fault) :
    (Civil.Contract.Penalty.mk (euros 5100) true true).due damage = max (euros 5100) damage ∧
    (Civil.Contract.Penalty.mk (euros 5100) true true).limitsLiabilityVoidly f damage = false := by
  refine ⟨rfl, ?_⟩
  have : ¬ max (euros 5100) damage < damage := Nat.not_lt.2 (Nat.le_max_right _ _)
  simp [Civil.Contract.Penalty.limitsLiabilityVoidly, Civil.Contract.Penalty.due, this]
theorem D092_payment_term (s a : Bool) (f : Finding) :
    (Civil.Interest.TermClause.mk 30 true false false false s a f).validByDecree = some true := by
  cases s <;> cases a <;> cases f <;> decide

/-! ## D093: interest on interest, agreed after both yearly sums fell due -/
theorem D093_interest_2024 : Civil.Interest.Compounding.allowedOn
    ⟨false, ⟨2024, 12, 31⟩, ⟨2024, 1, 10⟩, ⟨2024, 12, 31⟩, none, some ⟨2026, 10, 12⟩⟩ ⟨2026, 10, 12⟩ := by
  unfold Civil.Interest.Compounding.allowedOn; decide
theorem D093_interest_2025 : Civil.Interest.Compounding.allowedOn
    ⟨false, ⟨2025, 12, 31⟩, ⟨2024, 12, 31⟩, ⟨2025, 12, 31⟩, none, some ⟨2026, 10, 12⟩⟩ ⟨2026, 10, 12⟩ := by
  unfold Civil.Interest.Compounding.allowedOn; decide
theorem D093_rate (legal : BasisPoints) : Civil.Interest.conventionalRate legal (some 300) true = 300 := by
  simp [Civil.Interest.conventionalRate]

/-! ## D094: language course, form prepared by the school -/
/- Withdrawal open to both parties: not among the terms of art. 33 (letter g is on a right of the trader alone), and not
   "in favour of" the school alone for art. 1341. -/
theorem D094_withdrawal_consumer :
    (Business.Consumers.Term.mk none .unassessed .unassessed false false false).void = some false := by decide
theorem D094_withdrawal_form :
    (Civil.ContractForm.Term.mk true true (some .withdrawal) false true false).effective = true := by decide
/- Change of the timetable only for reasons stated in the contract, with a right to leave: not letter m. -/
theorem D094_change :
    (Business.Consumers.Term.mk none .unassessed .unassessed false false false).void = some false := by decide
theorem D094_court : Business.Consumers.courtClauseStands true true = some true := by decide

/-! ## D095: building to be built, 120 000 euros before the transfer, guarantee of 80 000 -/
theorem D095_guarantee_too_low (requested : Date) (h : (⟨2005, 7, 21⟩ : Date) < requested) :
    (Civil.RealEstate.OffPlanContract.mk true true (Civil.RealEstate.toBeBuilt true false) true requested).voidForGuarantee
      ⟨euros 60000, euros 60000, 0, 0⟩ (some (euros 80000)) = true := by
  simp [Civil.RealEstate.OffPlanContract.voidForGuarantee, Civil.RealEstate.OffPlanContract.isProtected,
    Civil.RealEstate.toBeBuilt, Civil.RealEstate.Payments.guaranteeDue, euros, h]
theorem D095_requested_2025 : (⟨2005, 7, 21⟩ : Date) < ⟨2025, 1, 1⟩ := by decide

/-! ## D096: non-competition of an executive for five years -/
theorem D096_binds : Business.NonCompetition.WorkerPact.outcome ⟨true, true, true, true, true, some 60, false⟩ = .binds 60 := by
  decide

/-! ## D097: separation of goods by public deed with two witnesses -/
theorem D097_separation : Family.PropertyRegime.Clause.separateGoods.standing true false = some .stands := by decide
theorem D097_community_ends : (Family.PropertyRegime.EndOfCommunity.changeOfRegime true).has = true := by decide
theorem D097_annotation : Family.PropertyRegime.countsAgainstThirdPersons ⟨true, true, true, false⟩ = true := by decide

/-! ## D098: a tenth of the disputed land as the lawyer's fee -/
theorem D098_share : Civil.Professions.LawyerFee.permitted .shareOfThingOrClaim = some false ∧
    Civil.Professions.LawyerFee.stands .shareOfThingOrClaim true false = some false := by decide

/-! ## D099: shop for six years with the whole ISTAT change -/
theorem D099_index : Civil.Leases.freeTerms .business (euros 13200) false = false ∧
    Civil.Leases.indexClauseStands false .business 6 100 = false := by decide

/-! ## Not decided: D085. The second instalment, 60 days, waits for an assessment of gross unfairness. -/
theorem D085_second_instalment_open :
    (Civil.Interest.TermClause.mk 60 true false false false true false .unassessed).validByDecree = none := by decide
theorem D085_interest (reference : BasisPoints) (f : Finding) :
    (Civil.Interest.InterestClause.rate (reference + 800)).stands true reference f = some true := by
  simp [Civil.Interest.InterestClause.stands, Civil.Interest.latePaymentRate]
