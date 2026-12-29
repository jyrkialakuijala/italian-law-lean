import ItalianLaw

open ItalianLaw ItalianLaw.Core

/-! D026: large lease of business premises, yearly rent 264 000 euros, no historic interest -/
section
open Civil.Leases
theorem D026_free : freeTerms .business (euros 264000) false = true := by decide
theorem D026_duration : businessDuration (freeTerms .business (euros 264000) false) false .business (some 5) = 5 := by decide
theorem D026_index : indexClauseStands (freeTerms .business (euros 264000) false) .business 5 100 = true := by decide
theorem D026_goodwill : goodwillOwed (freeTerms .business (euros 264000) false) .business ⟨true, false, false, false⟩
    .other false (some 0) = 0 := by decide
theorem D026_deposit : depositAllowed (freeTerms .business (euros 264000) false) (euros 22000) (3 * euros 22000) = true := by
  decide
theorem D026_withdrawal : Withdrawal.ends ⟨false, true, .unassessed, 12, true⟩ = some true := by decide
end

/-! D027: maintenance, liability limited for slight fault only; payment within thirty days -/
section
open Civil.Breach Civil.ContractForm Civil.Interest
theorem D027_limit : exclusionVoid .debtor .slight false = false := by decide
theorem D027_limit_auxiliary : exclusionVoid .auxiliary .slight false = false := by decide
theorem D027_negotiated : (Term.mk false false (some .limitOfLiability) true true false).effective = true := by decide
theorem D027_payment (j s a : Bool) (f : Finding) : (TermClause.mk 30 true false false j s a f).validByDecree = some true := by
  simp [TermClause.validByDecree, TermClause.statutoryDays]
end

/-! D028: separation with a minor child, one lawyer for both spouses -/
section
open Family.SeparationAgreements
theorem D028_shared_lawyer (c : Clearance) : (LawyersAgreement.mk 1 0 ⟨true, false, false⟩ c).hasEffect = false := by
  cases c <;> decide
end

/-! D029: sale of a share of an open inheritance between the only two co-heirs, in writing -/
section
open Family.SuccessionAgreements Civil.Sale
theorem D029_open_succession : Pact.expectedRights.isVoid true false = false := by decide
theorem D029_writing : inheritanceSaleVoid true = false := by decide
theorem D029_no_preemption (t : Date) : (ShareSale.mk false none).othersMayStepIn true t = false := rfl
theorem D029_warranty : inheritanceObjectsWarranted false = some false := by decide
theorem D029_debts : buyerAnswersForDebts false = true := by decide
end

/-! D030: lawyer's fee as a percentage of the value of the matter, in writing -/
section
open Civil.Professions
theorem D030_fee : LawyerFee.percentOfValue.stands true false = some true := by decide
theorem D030_estimate : estimateGiven true true = true := by decide
theorem D030_helpers : helpersAllowed true false true = true := by decide
theorem D030_withdrawal : mayWithdraw .client .unassessed = some true ∧
    mayWithdraw .professional .established = some true := by decide
end

/-! D031: separation before the registrar, only child adult and self-sufficient, no transfer -/
section
open Family.SeparationAgreements
theorem D031_route : routeOpen .registrar .separation ⟨false, false, false⟩ false = some true := by decide
theorem D031_confirmed : registrarAgreementStands .separation ⟨2026, 3, 9⟩ (some ⟨2026, 4, 14⟩) = true := by decide
end

/-! D032: gift of a guitar worth 350 euros, handed over, value modest for the donor -/
section
open Family.Gifts
theorem D032_form : (Deed.mk .movable false 0 true true .established).formHolds = some true := by decide
theorem D032_goods : Goods.present.stands = true := by decide
theorem D032_defects : liableForDefects false false = false := by decide
end

/-! D033: separation before the registrar with a transfer of half a garage -/
section
open Family.SeparationAgreements
theorem D033_transfer : transferPact .registrar true = some .excluded := by decide
end

/-! D034: fixed term of five months, collective dismissal of the same duties on 12 May 2026 -/
section
open Labour.Contracts
theorem D034_within_six_months : (⟨2026, 9, 10⟩ : Date) ≤ (⟨2026, 5, 12⟩ : Date).addMonths 6 ∧
    (⟨2026, 9, 14⟩ : Date) ≤ (⟨2026, 5, 12⟩ : Date).addMonths 6 := by decide
theorem D034_longer_than_three_months : (⟨2026, 9, 14⟩ : Date).addMonths 3 < (⟨2027, 2, 13⟩ : Date) := by decide
theorem D034_forbidden : (Setting.mk false true false false true).fixedTermForbidden = true := by decide
end

/-! D035: the fourth week of the minimum leave is paid instead of taken -/
section
open Labour.WorkingTime
theorem D035_not_payable : payableLeaveDays 28 21 false = 0 := by decide
theorem D035_minimum_not_taken : ¬ leaveTaken 21 0 := by unfold leaveTaken; decide
end

/-! D036: preliminary sale of a flat by private writing, with a confirmatory deposit -/
section
theorem D036_form : Civil.ContractForm.preliminaryVoid .writing .privateWriting = false := by decide
theorem D036_deposit : Civil.Contract.confirmatoryBalance (euros 12000) .giver = -(euros 12000 : Int) ∧
    Civil.Contract.confirmatoryBalance (euros 12000) .receiver = (euros 24000 : Int) - (euros 12000 : Int) := by decide
theorem D036_not_off_plan : Civil.RealEstate.toBeBuilt true true = false := by decide
theorem D036_permit_paper : (Civil.RealEstate.BuildingDeed.mk .other true false false ⟨1996, 1, 1⟩ false .permit none).void
    = some false := by decide
end

/-! D038: distance sale to a consumer, refund after withdrawal only as a voucher -/
section
open Business.Consumers
theorem D038_rules_apply : rulesApply true none false (euros 389) = true := by decide
theorem D038_voucher : rightsClauseBinds true = false := by decide
theorem D038_refund_in_full : refundDespiteClause (refundAmount (euros 389) 0 0 false) (euros 389) = euros 389 := by decide
end

/-! D039: agency with a general guarantee for customers who do not pay -/
section
open Business.Agency
theorem D039_struck_out : Clause.generalGuarantee.struckOut = true := by decide
theorem D039_guarantee (a c : NatCents) : ¬ (Guarantee.mk false false a c true).allowed := by simp [Guarantee.allowed]
end

/-! D040: consumer accepts general conditions that were not shown -/
section
theorem D040_unknown_terms (i n : Finding) (o : Bool) : (Business.Consumers.Term.mk (some .l) i n false o false).void = some true := by
  cases i <;> cases n <;> cases o <;> decide
theorem D040_not_effective : (Civil.ContractForm.Term.mk true false none false false false).effective = false := by decide
end

/-! D041: loan of 15 000 euros at 3.5 per cent in writing. Below the limit whatever the published average is. -/
section
open Civil.Loan
theorem D041_below_limit (average : BasisPoints) (d : Finding) :
    ¬ (Credit.mk ⟨350, 0, 0, 0, 0⟩ .of2011 average d .denied).aboveLimit := by
  simp only [Credit.aboveLimit, limitTimes4, Cost.rate, BasisPoints] at *; omega
theorem D041_not_usurious (average : BasisPoints) (h : Finding) :
    (Credit.mk ⟨350, 0, 0, 0, 0⟩ .of2011 average .denied h).usurious = some false := by
  have k : ¬ (Credit.mk ⟨350, 0, 0, 0, 0⟩ .of2011 average .denied h).aboveLimit := by
    simp only [Credit.aboveLimit, limitTimes4, Cost.rate, BasisPoints] at *; omega
  simp [Credit.usurious, k]
theorem D041_interest : interestDue 160 false (some 350) true (some false) = some 350 := by decide
theorem D041_acceleration : wholeDue 1 .established = some true := by decide
end

/-! D042: gift of a vineyard and of a meadow that still belongs to another -/
section
open Family.Gifts
theorem D042_future_meadow : Goods.future.stands = false := by decide
theorem D042_only_vineyard : validPart [.present, .future] = [.present] := by decide
end

/-! D043: patrimonial fund by private writing with authenticated signatures -/
section
open Family.PropertyRegime
theorem D043_no_public_deed : fundConstituted .spouses false true = some false := by decide
end

/-! D044: only the trader may withdraw, individually negotiated and separately approved -/
section
theorem D044_negotiated (i : Finding) : (Business.Consumers.Term.mk (some .g) i .established false false false).void = some false := by
  cases i <;> decide
theorem D044_approved : (Civil.ContractForm.Term.mk false false (some .withdrawal) true true true).effective = true := by decide
end

/-! D045: s.r.l. with a capital of 8 000 euros of which 2 000 are paid -/
section
open Business.Companies
theorem D045_underpaid : ¬ paidEnough .srl ⟨euros 8000, 0, 0, false⟩ (euros 2000) 0 0 := by
  simp [paidEnough, euros]
end

/-! D046: the whole of a public contract passed on to a third person -/
section
open Public.Procurement
theorem D046_whole_contract (l : Bool) : subcontractVoid l (euros 118000) (euros 118000) (euros 118000) (euros 118000) :=
  Or.inl (Nat.le_refl _)
end

/-! D047: franchising, three years, copy delivered on 5 March and signature on 8 April 2026 -/
section
open Business.Agency
theorem D047_written : franchiseVoid true = false := by decide
theorem D047_term : franchiseTermLawful (some 36) 36 := by decide
theorem D047_copy : readyToSign true ⟨2026, 3, 5⟩ ⟨2026, 4, 8⟩ true := by decide
theorem D047_items : missingItems (fun _ => true) (fun _ => true) = [] := by decide
end

/-! D049: agency for an indefinite time -/
section
open Business.Agency
theorem D049_notice (year : Nat) : noticeClauseLawful year (min 6 (max 1 year)) (min 6 (max 1 year)) :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩
theorem D049_statement : statementBy 2026 3 = ⟨2026, 4, 30⟩ := by decide
theorem D049_exclusive : exclusivityKept true true false false = true := by decide
theorem D049_indemnity (x : NatCents) : indemnityPayable x none = x := by simp [indemnityPayable]
theorem D049_commission (p c : Date) : commissionDay p c none ≤ c := commission_not_later p c none
end

/-! D050: overtime by individual agreement, at most 240 hours, no collective agreement -/
section
open Labour.WorkingTime
theorem D050_yearly (weeks : List Nat) (h : yearlyOvertime weeks ≤ 240) : overtimeLawful true weeks :=
  Or.inr ⟨rfl, by omega⟩
theorem D050_average (days worked : Nat) (h : 7 * worked ≤ 46 * 60 * days) :
    Period.averageLawful ⟨days, 0, worked, 0⟩ ∧ Agreement.none.referenceMonths = 4 := by
  refine ⟨?_, rfl⟩
  unfold Period.averageLawful; simp only [Nat.sub_zero]; omega
theorem D050_shift : Shift.lawful ⟨660, 60, 780⟩ := by decide
theorem D050_pay (ordinary : NatCents) (h : 0 < ordinary) :
    Labour.Trial.extraHourPayLawful (100 * ordinary) (125 * ordinary) := by
  simp only [Labour.Trial.extraHourPayLawful, NatCents] at *; omega
end
