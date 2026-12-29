import ItalianLaw
open ItalianLaw ItalianLaw.Core

/-! ## V002: subcontract; delivery on the 8th, invoice on the last day of the month, payment 45 days after it -/
section V002
open Business.SupplyChains
theorem V002_is_subcontract : isSubcontract .processing true = some true := by decide
theorem V002_no_agreement_sixty_days : subMaxDays none = 60 := by decide
/-- In every month of the contract the agreed day lies more than sixty days after the delivery. -/
theorem V002_term_too_long : ∀ ym ∈ ([(2026,7),(2026,8),(2026,9),(2026,10),(2026,11),(2026,12),(2027,1),(2027,2),(2027,3),
    (2027,4),(2027,5),(2027,6),(2027,7),(2027,8),(2027,9),(2027,10),(2027,11),(2027,12),(2028,1),(2028,2),(2028,3),(2028,4),
    (2028,5),(2028,6)] : List (Int × Nat)),
    (subMaxDays none : Int) < Date.daysBetween ⟨ym.1, ym.2, 8⟩ ((⟨ym.1, ym.2, daysInMonth ym.1 ym.2⟩ : Date).addDays 45) := by
  decide +kernel
theorem V002_july_2026 : subPayBy ⟨2026,7,8⟩ none (some 68) < (⟨2026,7,31⟩ : Date).addDays 45 := by decide +kernel
end V002

/-! ## V003: dormant deposits -/
section V003
open Business.DormantAccounts
theorem V003_s1_movements : countsAsMovement .holder = true ∧ countsAsMovement .delegate = true ∧
    countsAsMovement (.intermediary false) = false := by decide
theorem V003_s1_dormant (a : Date) (h : ¬ (⟨2026,2,2⟩ : Date) ≤ tenYearsFrom a) : dormant a [] ⟨2026,2,2⟩ = some true :=
  dormant_without_movement a _ h
theorem V003_s2_scope (v : NatCents) : inScope .moneyDeposit v = false ↔ v ≤ euros 100 := by
  simp [inScope]
theorem V003_s3_invitation : Invitation.complies ⟨.registeredLetterWithReceipt, true, 180, true, true, true⟩ = true := by decide
theorem V003_s4_one_operation (r m : Date) (t : Date) (h : m ≤ instructionsBy r) :
    extinguished (some r) [m] false t = some false := movement_saves r m [m] false t (by simp) h
theorem V003_s5_extinct (r t : Date) (h : ¬ t ≤ instructionsBy r) : extinguished (some r) [] false t = some true := by
  simp [extinguished, h]
theorem V003_s6_report_list : ministryReportBy 2026 = ⟨2027,3,31⟩ ∧
    PublicList.complies ⟨⟨2027,3,31⟩, true, true, true, true, true⟩ 2026 = true ∧ publicationCostOnHolder = true := by decide
theorem V003_s7_transfer : transferBy 2026 = ⟨2027,5,31⟩ := by decide
theorem V003_s8_life_check : mustCheckLife .bank .holderOfDepositOrSecurities = true ∧
    LifeCheck.complies ⟨2026, some ⟨2026,12,31⟩, true, true⟩ = true ∧
    deathStepComplies .bank ⟨false, false, false, true, true⟩ = true := by decide
end V003

/-! ## V006: agency, notice of the agent longer than that of the principal -/
section V006
open Business.Agency
theorem V006_year1 : ¬ noticeClauseLawful 1 1 3 := by decide
theorem V006_year2 : ¬ noticeClauseLawful 2 2 3 := by decide
theorem V006_year3 : noticeClauseLawful 3 3 3 := by decide
end V006

/-! ## V007: subcontract, sixty days from the end of the month of delivery -/
section V007
open Business.SupplyChains
theorem V007_is_subcontract : isSubcontract .processing true = some true := by decide
/-- First Tuesday after the contract: 6 October 2026. -/
theorem V007_term_too_long : (⟨2026,10,6⟩ : Date).dayOfWeek = .tuesday ∧ subMaxDays none = 60 ∧
    (subMaxDays none : Int) < Date.daysBetween ⟨2026,10,6⟩ ((⟨2026,10,31⟩ : Date).addDays 60) ∧
    subPayBy ⟨2026,10,6⟩ none (some 85) < (⟨2026,10,31⟩ : Date).addDays 60 := by decide +kernel
end V007

/-! ## V012: five dismissals in one province within 120 days, seventeen employees with the executive -/
section V012
open Labour.Dismissal
theorem V012_window : (⟨2026,6,30⟩ : Date) ≤ (⟨2026,3,10⟩ : Date).addDays 120 ∧
    Date.daysBetween ⟨2026,3,10⟩ ⟨2026,6,30⟩ = 112 := by decide +kernel
theorem V012_collective : isCollective (16 + 1) (3 + 2) := by unfold isCollective; decide
theorem V012_consultation_due : consultationHalfDays 5 = (45, 30) := by decide
theorem V012_procedure_flaw : CollectiveFlaw.procedure.flaw = .unjustified := rfl
end V012

/-! ## V014: civic access, documents handed over from the dispatch and not from the receipt -/
section V014
open Public.DataAndTransparency
/-- Whatever the day of dispatch `s`, a letter received at least one day later is anticipated. -/
theorem V014_too_early (s r : Date) (hs : 0 ≤ s.toEpochDays) (h : s < r) :
    s.addDays 15 < handedOverFrom r true false := by
  have h' : s.toEpochDays < r.toEpochDays := h
  have e : handedOverFrom r true false = r.addDays 15 := by simp [handedOverFrom]
  rw [e]
  show (s.addDays 15).toEpochDays < (r.addDays 15).toEpochDays
  rw [Public.toEpochDays_addDays s 15 (by omega), Public.toEpochDays_addDays r 15 (by omega)]
  omega
theorem V014_example : (⟨2026,3,2⟩ : Date).addDays 15 = ⟨2026,3,17⟩ ∧
    handedOverFrom ⟨2026,3,9⟩ true false = ⟨2026,3,24⟩ := by decide +kernel
end V014

/-! ## V015: apprentices, nine persons employed, four qualified -/
section V015
open Labour.Contracts
theorem V015_too_many : maxApprentices 4 9 = 4 ∧ ¬ 2 + 3 ≤ maxApprentices 4 9 := by decide
end V015

/-! ## Partial results on documents that stay `not_covered` -/
theorem V008_valid_and_appropriation :
    (Civil.Security.NonPossessoryPledge.mk true true true true true true true).appropriation = true := by decide
theorem V009_attachments_alone :
    Public.CivilProcedure.wageAttachable (euros 1800) = euros 360 ∧
    Public.CivilProcedure.wageAttachableTogether (euros 1800) (euros 400) false true = euros 760 := by decide
theorem V016_certificate :
    (Civil.RealEstate.LandDeed.mk ⟨2026,10,14⟩ .realRight true .none none (.certificate ⟨2026,6,22⟩ false true)).void = false := by
  decide +kernel
theorem V017_limits :
    Civil.CashPayments.limit .ordinary ⟨2026,4,13⟩ = some (euros 5000) ∧
    Civil.CashPayments.touristLimit ⟨true, true, true⟩ ⟨2026,4,13⟩ = some (euros 15000) ∧
    Civil.CashPayments.forbiddenAt (euros 15000) [euros 14999] .denied = some false := by decide +kernel
theorem V019_no_payment_without_statement :
    Tax.InvestmentIncome.mayCarryOut ⟨2026,5,18⟩ .debtOrGoods ⟨false, false, false, true⟩ none = some true ∧
    Tax.InvestmentIncome.mayCarryOut ⟨2026,5,18⟩ .securities ⟨false, false, false, true⟩ none = some true := by decide +kernel
theorem V019_estate : Tax.InheritanceAndGift.taxedEstate (euros 94000) (euros 6000) (some (euros 6000)) = euros 100000 := by decide
section
open Family.IntestateSuccession
theorem V019_shares : division ⟨true, [.person 1 true [], .person 2 false [.person 3 true []]], none, none, [], [], [], [], []⟩
    = [(.spouse, 1/3), (.person 1, 1/3), (.person 3, 1/3)] := by decide +kernel
end
