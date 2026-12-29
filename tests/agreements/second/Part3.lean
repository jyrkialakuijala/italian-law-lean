import ItalianLaw

open ItalianLaw ItalianLaw.Core

/-! ## D052 legal: made to measure, no withdrawal; delivery, risk, conformity, court -/

/-- Exception c (made to measure) shuts out the withdrawal on every day. -/
theorem D052_no_withdrawal (possession : Date) (told : Option Date) (today : Date) :
    ¬ Business.Consumers.mayWithdraw ⟨false, possession, told⟩ [.c] today := by
  intro h
  have hc := h.1 .c (by simp)
  simp [Business.Consumers.Exception.applies] at hc

theorem D052_rules_apply :
    Business.Consumers.rulesApply true none false (euros 2350) = true := by decide

theorem D052_other_clauses :
    Business.Consumers.deliveryDue ⟨2026, 5, 12⟩ (some ⟨2026, 6, 26⟩) = ⟨2026, 6, 26⟩ ∧
    Business.Consumers.surchargeLimit true false 0 = some 0 ∧
    Business.Consumers.riskOnConsumer false true false false = false ∧
    Business.Consumers.riskOnConsumer true false false false = true ∧
    Business.Consumers.Sale.liabilityMonths ⟨⟨2026, 5, 12⟩, ⟨2026, 6, 26⟩, false, 0, none⟩ = 24 ∧
    Business.Consumers.courtClauseStands true true = some true := by decide

/-! ## D053 legal: five years exactly, company not listed and closed -/

def D053_vote : Business.ShareholderAgreements.Pact := ⟨.vote, true, false, true, false, false, some 60⟩
def D053_transfer : Business.ShareholderAgreements.Pact := ⟨.transferLimits, true, false, true, false, false, some 60⟩

theorem D053_term_is_sixty_months : (⟨2026, 6, 1⟩ : Date).addMonths 60 = (⟨2031, 5, 31⟩ : Date).addDays 1 := by
  decide

theorem D053_duration_stands :
    D053_vote.limits = some ⟨60, .days 180⟩ ∧ D053_vote.duration = some 60 ∧
    D053_transfer.duration = some 60 := by decide

theorem D053_no_publicity_needed (d : Business.ShareholderAgreements.Disclosure) :
    Business.ShareholderAgreements.mayVote .closed d = true ∧
    Business.ShareholderAgreements.voidForSilence .closed d = false := by
  constructor <;> rfl

theorem D053_penalty (damage : NatCents) :
    Civil.Contract.Penalty.due ⟨euros 50000, false, false⟩ damage = euros 50000 := rfl

/-! ## D054 illegal: clause 4 shortens the limitation -/

theorem D054_limitation_clause_void (canDispose : Bool) (f : Finding) :
    Civil.Settlement.Clause.stands canDispose .changesRules = false ∧
    Civil.Limitation.pactValid .limitation canDispose f = some false := ⟨rfl, rfl⟩

/-! ## D055 illegal: the return goes to the donor's brother -/

theorem D055_return_to_brother_not_written (doneeDead descendantsDead : Bool) :
    Family.Gifts.comesBack .doneeAndDescendantsDieFirst false doneeDead descendantsDead = false := rfl

/-! ## D056 legal: suretyship for future debts with a maximum -/

def D056 : Civil.Security.Suretyship := ⟨true, .future, some (euros 80000), true, false⟩

theorem D056_conditions_met : D056.meetsConditions = true := by decide

theorem D056_clauses :
    Civil.Security.debtorFirst true true true false = true ∧
    Civil.Security.releasedByCredit .future true false .established = some true ∧
    Civil.Security.releasedByCredit .future true true .established = some false ∧
    Civil.Security.suretyMayRaise true false = true ∧
    D056.owes (euros 100000) none = euros 80000 := by decide

/-! ## D058 legal: seller of a business, five years, other work left free -/

theorem D058_five_years :
    Business.NonCompetition.sellerBanUntil ⟨2026, 7, 1⟩ = ⟨2031, 7, 1⟩ ∧
    (⟨2031, 6, 30⟩ : Date) ≤ Business.NonCompetition.sellerBanUntil ⟨2026, 7, 1⟩ := by decide

theorem D058_pact_binds :
    Business.NonCompetition.SellerPact.outcome ⟨.denied, some 60⟩ = .binds 60 := by decide

theorem D058_penalty_and_successor :
    Civil.Contract.Penalty.togetherWithPerformance ⟨euros 200, false, true⟩ = true ∧
    Business.NonCompetition.contractPasses false false = true := by decide

/-! ## D059 legal: variations up to exactly one sixth -/

theorem D059_variations : Civil.Works.clientMayOrder (euros 96000) (euros 16000) .denied = some true := by decide

theorem D059_other_clauses :
    Civil.Works.extraWorkPaid .orderedByClient true false = some true ∧
    Civil.Works.subcontractPermitted true = true ∧
    Civil.Works.noticeDays .works = 60 ∧ Civil.Works.actionYears .works = 2 := by decide

theorem D059_withdrawal (e w p : NatCents) : Civil.Works.withdrawalSum e w p = e + w + p := rfl

theorem D059_payment_term (sme allSme : Bool) (f : Finding) :
    Civil.Interest.TermClause.validByDecree ⟨30, true, false, false, false, sme, allSme, f⟩ = some true := rfl

/-! ## D060 legal: unmarried parents, a lawyer each, effect only with the authorization -/

def D060_children : Family.SeparationAgreements.Children := ⟨true, false, false⟩

theorem D060_route_open :
    Family.SeparationAgreements.routeOpen .lawyers .childrenOutsideMarriage D060_children false = some true := by
  decide

theorem D060_effect_with_authorization :
    Family.SeparationAgreements.LawyersAgreement.hasEffect ⟨1, 1, D060_children, .authorized⟩ = true ∧
    Family.SeparationAgreements.LawyersAgreement.hasEffect ⟨1, 1, D060_children, .nothing⟩ = false := by decide

/-- `established`: the authorization, on which the text makes the effect depend, is given for the children's interest. -/
theorem D060_clauses :
    Family.SeparationAgreements.ParentsClause.accepted .custodyAndTimes .established = some true ∧
    Family.SeparationAgreements.ParentsClause.accepted .otherShares .established = some true ∧
    Family.SeparationAgreements.decider .shared true false = some .bothParents := by decide

/-! ## D061 legal: six months of trial, two of them a least time -/

theorem D061_trial :
    Labour.Trial.TrialClause.admitted ⟨true, false, false⟩ = true ∧
    Labour.Trial.trialLengthLawful false none none none 6 0 = some true := by decide

theorem D061_leaving :
    Labour.Trial.leaving (.trial true) false .denied = some .notAllowed ∧
    Labour.Trial.leaving (.trial true) false .established = some .free ∧
    Labour.Trial.leaving (.trial false) false .denied = some .free ∧
    Labour.Trial.leaving .indefinite true .denied = some .free ∧
    Labour.Trial.leaving .indefinite false .denied = some .withIndemnity := by decide

/-! ## D062 not covered: the tenant's withdrawal with three months' notice stays open -/

theorem D062_withdrawal_open (f : Finding) (letter : Bool) :
    Civil.Leases.Withdrawal.ends ⟨true, true, f, 3, letter⟩ = none := rfl

theorem D062_decided_clauses :
    Civil.Leases.duration false .dwelling (some 4) = 4 ∧
    Civil.Leases.firstExtension .freeRent = some 4 ∧
    Civil.Leases.noticeMonths .dwelling = 6 ∧
    Civil.Leases.depositAllowed false (euros 640) (euros 1920) = true ∧
    Civil.Leases.tenantBears .smallFromUse true = true := by decide

/-! ## D063 legal: private sale without warranty, known defects told -/

theorem D063_no_consumer_rules :
    Business.Consumers.conformityRulesApply false false false false = false := by decide

/-- The exclusion works for whatever defect the seller did not hide in bad faith. -/
theorem D063_exclusion_works (serious known recognisable declaredFree : Bool) :
    Civil.Sale.Defect.warranted ⟨serious, known, recognisable, declaredFree, true, false⟩ = false := by
  cases serious <;> cases known <;> cases recognisable <;> cases declaredFree <;> decide

theorem D063_title_and_costs :
    Civil.Sale.EvictionPact.duty ⟨false, false⟩ false = some .full ∧
    Civil.Sale.saleCostsOn (some .buyer) = .buyer := by decide

/-! ## D064 legal: waiver of a limitation already complete -/

/-- 31 March 2024 was Easter Sunday, so the model ends the period on 2 April 2024, still long before the waiver. -/
theorem D064_limitation_complete :
    Civil.Settlement.lastDay .ordinary ⟨2014, 3, 31⟩ = ⟨2024, 4, 2⟩ ∧
    (⟨2024, 4, 2⟩ : Date) < ⟨2026, 2, 10⟩ := by decide +kernel

theorem D064_waiver_stands :
    Civil.Settlement.Clause.stands true (.waiver true) = true ∧
    Civil.Settlement.Pleader.mayPlead .debtor true = false := by decide

theorem D064_no_interest (legal : BasisPoints) :
    Civil.Loan.interestDue legal true none true (some false) = some 0 := rfl

/-! ## D065 illegal: two per mille a day -/

theorem D065_penalty_rate_forbidden : ¬ Public.Procurement.penaltyRateAllowed 20 := by
  unfold Public.Procurement.penaltyRateAllowed; omega

/-! ## D066 legal: twelve days of trial in 182 days -/

theorem D066_calendar_days : (⟨2026, 10, 1⟩ : Date).addDays 182 = (⟨2027, 3, 31⟩ : Date).addDays 1 := by decide

theorem D066_trial :
    Labour.Trial.TrialClause.admitted ⟨true, false, false⟩ = true ∧
    Labour.Trial.longestFixedTermTrial 182 6 none = 12 ∧
    Labour.Trial.trialLengthLawful false (some (182, 6)) none none 0 12 = some true := by decide

theorem D066_trial_leaving_and_absence (e a : Nat) :
    Labour.Trial.leaving (.trial false) false .denied = some .free ∧ Labour.Trial.trialEnd e a = e + a := ⟨rfl, rfl⟩

theorem D066_fixed_term :
    Labour.Contracts.history [.contract 0 6 false] .start = some ⟨6, 6, 6, 0⟩ ∧
    Labour.Contracts.fixedTermLawful none 50 54 4 0 ∧ Labour.WorkingTime.overtime 40 = 0 := by decide

/-! ## D067 illegal: forty-two months for a worker who is no executive -/

theorem D067_reduced :
    Business.NonCompetition.WorkerPact.outcome ⟨false, true, true, true, true, some 42, false⟩ = .binds 36 := by decide

/-! ## D068 legal: used car, one year for liability and action -/

def D068 : Business.Consumers.Sale := ⟨⟨2026, 3, 17⟩, ⟨2026, 3, 27⟩, false, 0, some 12⟩

theorem D068_one_year_stands :
    Business.Consumers.usedLimitStands true 12 = true ∧ D068.liabilityMonths = 12 ∧ D068.actionMonths = 12 ∧
    Business.Consumers.conformityWaiverVoid true true true = false := by decide

theorem D068_court : Business.Consumers.courtClauseStands true true = some true := by decide

/-! ## D069 illegal: dismissal at any time without reasons -/

/-- After the trial of two months (day 61) a clerk is protected against dismissal. -/
theorem D069_protected : Labour.Trial.protectedFromDismissal .clerk (some 60) 180 61 = some true := by decide

theorem D069_covered : Labour.Dismissal.Hiring.covered ⟨false, ⟨2026, 4, 1⟩, false, false⟩ :=
  ⟨rfl, Or.inl (by decide)⟩

/-- The dismissal that clause 4 permits, without stated reasons or without any, is flawed and has to be paid for. -/
theorem D069_dismissal_without_reasons_sanctioned :
    Labour.Dismissal.Workforce.size ⟨false, 28, 28, 28⟩ = .large ∧
    ¬ (Labour.Dismissal.remedy .large .formal).admits 0 ∧
    ¬ (Labour.Dismissal.remedy .large .unjustified).admits 0 := by
  refine ⟨by decide, ?_, ?_⟩ <;> intro h <;> exact absurd h.1 (by decide)

/-! ## D071 not covered: hours decided, the supplement in pay not -/

theorem D071_hours : Labour.Contracts.supplementaryLawful (4 * 20) (4 * 5) := by
  unfold Labour.Contracts.supplementaryLawful; omega

/-! ## D072 illegal: a hotel let for six years -/

theorem D072_six_years_too_short :
    Civil.Leases.freeTerms .hotel (euros 96000) false = false ∧
    Civil.Leases.duration false .hotel (some 6) = 9 := by decide

/-! ## D074 legal: pledge with another form of sale -/

theorem D074_pledge :
    Civil.Security.PledgeObject.allowed .movable = true ∧ Civil.Security.Holder.constitutes .creditor = true ∧
    Civil.Security.creditorMayUse false false = false := by decide

/-- Preferred whatever the sum, which the article states in lire. -/
theorem D074_priority (lire : Nat) :
    Civil.Security.pledgePriority .movable .creditor ⟨true, true, true, false, false, false⟩ lire = some true := by
  simp [Civil.Security.pledgePriority, Civil.Security.PledgeProof.sufficient]

theorem D074_sale :
    Civil.Security.DefaultClause.stands .otherFormOfSale = some true ∧
    Civil.Security.maySell (some 5) none .none = false ∧ Civil.Security.maySell (some 6) none .none = true ∧
    Civil.Security.returnDue 0 false = true := by decide

/-! ## D075 legal: penitential deposit -/

theorem D075_withdrawal_works : Civil.ContractForm.Withdrawal.works ⟨true, false, false, false, none⟩ = true := by
  decide

theorem D075_deposit :
    Civil.Contract.penitentialBalance (euros 600) .giver = -60000 ∧
    Civil.Contract.penitentialBalance (euros 600) .receiver = 120000 - 60000 := by decide
