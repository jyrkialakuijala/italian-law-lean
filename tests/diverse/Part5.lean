import ItalianLaw

open ItalianLaw ItalianLaw.Core

namespace P5

/-! ## V085: door-to-door sale of mattresses (illegal, step 3) -/

open Business.Consumers in
/-- The visits are at home and not requested: the period is the long one. -/
theorem V085_visit : longPeriod true false false false = some true := by decide

open Business.Consumers in
/-- Exception c), goods made to measure, does not apply after an unsolicited visit; the last conjunct is the contrast. -/
theorem V085_exception_c_fails : Exception.applies .c true = false ∧ Exception.applies .c false = true := by decide

open Business.Consumers in
/-- A client told on 12 February 2026, who has the mattress on 2 March, may withdraw on the thirtieth day although it was made
    to measure. The two days are examples. -/
theorem V085_made_to_measure_withdrawal :
    mayWithdraw ⟨true, ⟨2026, 3, 2⟩, some ⟨2026, 2, 12⟩⟩ [.c] ⟨2026, 4, 1⟩ := by
  unfold mayWithdraw; decide +kernel

open Business.Consumers in
/-- The rules apply: consumer, no excluded contract, price above 400 euros. -/
theorem V085_scope (p : NatCents) (h : euros 400 < p) : rulesApply true none true p = true := by
  have : ¬ p ≤ euros 50 := by simp only [euros, NatCents] at *; omega
  simp [rulesApply, this]

/-! ## V088: internet service and separate installation contract (legal) -/

open Business.Utilities in
/-- Steps 1 and 2: 24 months without a promotion with goods; monthly bills. -/
theorem V088_service_term :
    Commitment.allowed ⟨.consumer, .internetAccess, 24, false, false⟩ = true ∧ Cadence.allowed (.months 1) false = true := by
  decide

/-- Step 2: the modem is handed over free, to be given back. -/
theorem V088_modem : Civil.Loan.isLoanForUse true true false = true := by decide

open Business.Utilities in
/-- Step 3: notice of thirty days, on line, no charge. -/
theorem V088_leaving :
    noticeClauseStands 30 = true ∧ leavingFormAccepted false true = true ∧
    leavingCharge 0 0 true = some 0 ∧ freeExitOwed false 0 0 = 0 := by decide

open Business.Utilities in
/-- Step 4: end of the 24 months on 12 February 2028, told two months before; notice of a month afterwards. -/
theorem V088_extension :
    extensionNoticeInTime ⟨2027, 12, 12⟩ ((⟨2026, 2, 12⟩ : Date).addMonths 24) = true ∧
    noticeAfterExtension .internetAccess 1 = some 1 := by decide

open Business.Utilities in
/-- Steps 5 to 7: 48 instalments in a separate contract on the physical connection only are allowed; in the service contract
    they would not be. -/
theorem V088_instalments :
    48 * euros 30 = euros 1440 ∧ Commitment.allowed ⟨.consumer, .internetAccess, 48, false, true⟩ = true ∧
    Commitment.allowed ⟨.consumer, .internetAccess, 48, false, false⟩ = false := by decide

/-! ## V089: cohabitation contract (illegal, step 6) -/

open Family.CohabitationContracts in
/-- Twelve weeks are 84 days, fewer than ninety: Elena's withdrawal in the form agreed does not end the contract. -/
theorem V089_twelve_weeks :
    timeToLeaveGiven true (some (12 * 7)) = false ∧
    (Event.withdrawal (.authenticated .lawyer true) true (some (12 * 7))).endsContract = some false := by decide

open Family.CohabitationContracts in
/-- Step 5 is fine: Davide does not have the home at his disposal, no term is due to Elena. -/
theorem V089_davide_withdraws : timeToLeaveGiven false none = true := by decide

/-! ## V091: franchising (illegal, step 8) -/

open Business.Agency in
/-- The franchisor may leave after 18 months with 12 of notice: only 30 months are guaranteed. The 48 named in step 6 would
    be enough. -/
theorem V091_guaranteed_term :
    ¬ franchiseTermLawful (some (18 + 12)) 24 ∧ franchiseTermLawful (some 48) 24 := by decide

/-- The same in dates: the earliest end comes before three years from the signature. -/
theorem V091_dates :
    (((⟨2026, 4, 10⟩ : Date).addMonths 18).addMonths 12) < (⟨2026, 4, 10⟩ : Date).addYears 3 := by decide

open Business.Agency in
/-- Step 1 is fine: copy delivered thirty-nine days before. -/
theorem V091_copy : readyToSign true ⟨2026, 3, 2⟩ ⟨2026, 4, 10⟩ true := by decide

/-! ## V093: loan to a micro-enterprise (illegal, step 4) -/

open Business.BankContracts in
/-- Whatever reason, notice and dates: with a fixed term, a micro-enterprise and a clause on the rate, the power is not valid,
    even if the clause is approved and the events are fixed beforehand. -/
theorem V093_power_invalid (reason : Finding) (noticed effective : Date) :
    let c : Change := ⟨false, true, true, reason, true, true, true, noticed, effective, true⟩
    c.powerValid = false ∧ c.binds = some false := by
  simp [Change.powerValid, Change.binds]

/-! ## V095: sub-subcontracting of haulage (illegal, step 4) -/

open Business.RoadHaulage in
/-- Every consignment weighs 52 quintals or more, so it is no groupage in the sense of the act. -/
theorem V095_too_heavy (kg : Nat) (h : 5200 ≤ kg) : groupageWeights [kg] = false := by
  simp [groupageWeights]; omega

open Business.RoadHaulage in
/-- A subcarrier who passes on carriage that is not groupage makes a void contract. -/
theorem V095_handover_void : handoverEffect .bySubcarrier (groupageWeights [5200, 6400]) = some .void := by decide

/-! ## Partial results for documents that stay not covered (they carry no verdict) -/

open Family Family.SeparationAgreements in
/-- V086: six months from the certified separation end before the agreement; route, effect, transfer, payment at once. -/
theorem V086_partial :
    Marriage.divorceFrom ⟨2026, 1, 9⟩ true = ⟨2026, 7, 9⟩ ∧ Marriage.divorceFrom ⟨2026, 1, 9⟩ true ≤ (⟨2026, 7, 20⟩ : Date) ∧
    routeOpen .lawyers .divorce ⟨true, false, false⟩ true = some true ∧
    LawyersAgreement.hasEffect ⟨1, 1, ⟨true, false, false⟩, .authorized⟩ = true ∧
    transferPact .lawyers true = some .obligationOnly ∧
    paymentAtOnceIsFinal .lawyers .divorce .established = some true ∧
    ParentsClause.custodyAndTimes.accepted .unassessed = none := by decide

/-- V090: persons 1, 2 great-grandparents of the candidate (6) and grandparents of the professor (7): fifth degree; first cousins
    (Pellis's wife 13 and the rector 14): fourth, so he is an affine of the fourth degree. -/
def tree : Family.Kinship.Pedigree := ⟨fun
  | 3 => [1, 2] | 4 => [1, 2] | 5 => [3] | 7 => [4] | 6 => [5]
  | 11 => [10] | 12 => [10] | 13 => [11] | 14 => [12] | _ => []⟩

theorem V090_partial : tree.degree 6 7 = some 5 ∧ tree.affinity 13 14 = some 4 := by decide

open Civil.LoanForUse in
/-- V096: both guns are for hunting, so the ban of art. 22 L. 110/1975 does not reach lease and loan. -/
theorem V096_partial :
    weaponLoanAllowed ⟨.smoothBoreGun, none, .established, false, false⟩ = some true := by decide

open Public.PublicContractForm in
/-- V100: with the renewal the amount is 142,500 euros, above the limit of a direct award; without it the award is allowed. That
    the renewal counts is not in the model. -/
theorem V100_partial :
    directAwardAllowed (euros 215000) .suppliesServices (euros 118000) false true = true ∧
    directAwardAllowed (euros 215000) .suppliesServices (euros 118000 + euros 24500) false true = false := by decide

open Public.ThirdSectorConduct in
/-- V097: after 1 October there are 23 working and 24 volunteer members; the general rule on social enterprises is not kept. -/
theorem V097_partial : workersLawful .socialEnterprise (24 + 1 - 2) (22 + 2) (46 + 3 - 2) = some false := by decide

open Public.ThePerson in
/-- V082: the gift by an outsider is allowed if the state of necessity is there; without it, it is not. -/
theorem V082_partial :
    LivingGift.permitted ⟨.kidney, .outsider false, true, true, true, true, true, true, true, true, true, true⟩ = true ∧
    LivingGift.permitted ⟨.kidney, .outsider false, true, true, true, true, true, true, true, true, true, false⟩ = false ∧
    GiftClause.refundOfCosts.standing = none ∧ mayRevoke false = true := by decide

end P5
