import ItalianLaw

open ItalianLaw.Core ItalianLaw.Business ItalianLaw.Civil ItalianLaw.Public

/-! ## Q083: advice contract made at a distance with a consumer; refund up to 45 days after the notice of withdrawal -/

/-- The right of withdrawal exists: fixed fee, no execution at the client's written request. -/
theorem Q083_right_exists : Consumers.financialWithdrawalExcluded false false false false = false := by decide

/-- Whatever the day of the notice, the last day that step 6 allows is after the last day of the law. -/
theorem Q083_refund_too_late (notice : Date) (h : Modern notice) :
    Consumers.financialRefundDue notice < notice.addDays 45 :=
  addDays_lt_addDays notice 30 45 h (by decide) (by decide)

/-- Example: notice received on 1 October 2026. -/
theorem Q083_example : Consumers.financialRefundDue ⟨2026, 10, 1⟩ = ⟨2026, 10, 31⟩ ∧
    Consumers.financialRefundDue ⟨2026, 10, 1⟩ < (⟨2026, 10, 1⟩ : Date).addDays 45 := by decide

/-! ## Q080: pledge of government bonds deposited with the bank, sale on default -/

/-- Steps 1, 2: movables may be pledged; delivered to the creditor, in a writing of certain date that indicates claim and
    things, the pledge is constituted and gives preference, whatever the sum. -/
theorem Q080_pledge_with_priority (lire : Nat) :
    Security.PledgeObject.movable.allowed = true ∧ Security.Holder.creditor.constitutes = true ∧
    Security.pledgePriority .movable .creditor ⟨true, true, true, false, false, false⟩ lire = some true := by
  simp [Security.PledgeObject.allowed, Security.Holder.constitutes, Security.pledgePriority, Security.PledgeProof.sufficient]

/-- Step 3: the coupons may by agreement stay with the client; the debt is then unchanged. -/
theorem Q080_coupons (costs capital coupons : NatCents) :
    Security.afterFruits true costs capital coupons = (costs, capital) := rfl

/-- Step 5: sale once five days have passed since the formal notice without opposition, in the agreed form; not earlier. -/
theorem Q080_sale : Security.maySell (some 6) none .none = true ∧ Security.maySell (some 5) none .none = false ∧
    Security.DefaultClause.otherFormOfSale.stands = some true := by decide

/-- Step 6: the bank keeps only what covers its claim. Step 7: once nothing is owed the pledge is given back. -/
theorem Q080_surplus_and_return (value secured : NatCents) :
    BankOperations.givenBack value secured = value - secured ∧ Security.returnDue 0 false = true := ⟨rfl, by decide⟩

/-- Step 4: a fall from 130 to 110 per cent of the exposure is more than the tenth from which more security can be asked for. -/
theorem Q080_supplement : BankOperations.supplementDue 110 130 = true := by decide
