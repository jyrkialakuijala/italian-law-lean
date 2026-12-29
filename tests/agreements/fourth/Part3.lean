import ItalianLaw

open ItalianLaw ItalianLaw.Core

/-! ## P053: sale of cherries, seasonal, 25 May to 10 July 2026 -/
section P053
open ItalianLaw.Business.SupplyChains

/-- Farmer and wholesaler in Italy, no consumer, no cash and carry, no delivery to an own cooperative. -/
theorem P053_governed : FoodSale.isSupplyContract ⟨true, true, false, false, false⟩ = true := by decide
/-- Written before the first delivery, with duration, quantity, quality, price, delivery and payment. -/
theorem P053_form : FoodForm.valid ⟨true, true, true, true, true, true⟩ (.writtenContract true) = some true := by decide
/-- The short term (two months at most) stands because of the reasoned exception for a seasonal product. -/
theorem P053_duration : foodDuration .reasonedException (some 2) = some 2 := by decide
/-- Loose fresh fruit: thirty days from the end of each week of delivery. -/
theorem P053_payment : paymentClauseStands (.loose false) (.periodic false) false 30 = true := by decide
/-- The weekly period of delivery ends within a month, so that the days may run from its end. -/
theorem P053_period : periodicStart ⟨2026, 5, 25⟩ ⟨2026, 5, 31⟩ ⟨2026, 5, 31⟩ = ⟨2026, 5, 31⟩ := by decide
end P053

/-! ## P055: non-exclusive licence of a mark -/
section P055
open ItalianLaw.Business.IndustrialProperty

theorem P055_licence : licenceMeetsConditions ⟨false, true, .denied⟩ = some true := by decide
end P055

/-! ## P057: part in a family enterprise given to a first cousin of the owner -/
section P057
open ItalianLaw.Family

/-- Rocco, up to his grandparent (2), down to the aunt and to Nicola (2): the fourth degree. -/
theorem P057_degree : Kinship.Path.degree ⟨2, 2⟩ = 4 := by decide
theorem P057_transfer_forbidden :
    PropertyRegime.transferOfPart (.blood (Kinship.Path.degree ⟨2, 2⟩)) true = .forbidden := by decide
end P057

/-! ## P058: land credit (clauses 3, 5 and 6 only; the limit by value is not in the model) -/
section P058
open ItalianLaw.Business.BankContracts

theorem P058_exit_charge : landCreditExitCharge false true true = true := by decide
theorem P058_seven_delays : endedForLatePayments [30, 30, 30, 30, 30, 30, 30] = true := by decide
theorem P058_reduction : reductionsDue (euros 84000) (euros 420000) = 1 := by decide
end P058

/-! ## P059: assignment of a claim with a guarantee of solvency -/
section P059
open ItalianLaw.Civil.Claims

theorem P059_assignable : Assignment.stands ⟨.denied, false, false, .denied⟩ = some true := by decide
/-- The promise, 14 200 euros, is not cut: it is what the assignor received. -/
theorem P059_solvency : SolvencyPromise.owed ⟨some (euros 14200), euros 14200, .denied⟩ = some (euros 14200) := by decide
/-- Clause 5: the guarantee ends if the assignee was negligent. -/
theorem P059_negligence : SolvencyPromise.owed ⟨some (euros 14200), euros 14200, .established⟩ = some 0 := by decide
theorem P059_existence : existenceWarranty false false .forValue = .full := by decide
end P059

/-! ## P060: fixed monthly refund to a volunteer -/
section P060
open ItalianLaw.Public.ThirdSectorConduct

/-- Fixed, neither documented nor declared, whatever the other facts. -/
theorem P060_flat_refund_unlawful (spent ownRules resolution : Bool) :
    Reimbursement.lawful ⟨true, spent, false, ownRules, none, resolution, false⟩ = false := by
  simp [Reimbursement.lawful]
end P060

/-! ## P061: electricity, household, fixed term and price -/
section P061
open ItalianLaw.Business.Utilities

/-- The fee of clause 4 is owed up to the proved loss and never beyond 50 euros. -/
theorem P061_exit_fee (loss : NatCents) :
    ExitFee.owed ⟨euros 50, true, true, true, true, loss, .established⟩ .household = some (min (euros 50) loss) := by
  simp only [ExitFee.owed, Bool.and_self, Bool.true_and, ↓reduceIte, decide_eq_true_eq]
  split
  · rfl
  · next h => exact congrArg some (Nat.eq_zero_of_not_pos h).symm
theorem P061_contract_stands : supplyContractStands true true true = true := by decide
end P061

/-! ## P063: consortium whose members may ask for the division of the fund -/
section P063
open ItalianLaw.Business.Consortia

theorem P063_consortium : isConsortium 3 true true = true := by decide
/-- Clause 4 allows it while the consortium lasts; the law does not. -/
theorem P063_no_division : fundOpenTo true = false := by decide
end P063

/-! ## P068: publishing contract for a term -/
section P068
open ItalianLaw.Business.Copyright

theorem P068_term_and_copies : Edition.verdict .other (.forTerm 20 (some 1500)) = .stands := by decide
theorem P068_publication : termClauseStands false 12 = true := by decide
theorem P068_written : transferProvable true = true := by decide
end P068

/-! ## P069: entry money on a farm lease -/
section P069
open ItalianLaw.Civil.FarmLeases

theorem P069_entry_money : departureStands .assisted true false = false := by decide
end P069

/-! ## P072: change of the rate in a lease with a micro-enterprise -/
section P072
open ItalianLaw.Business.BankContracts

/-- Fixed term, micro-enterprise, clause approved, justified reason, notice of two months: no power over the rate. -/
theorem P072_no_power : Change.powerValid
    ⟨false, true, true, .established, true, false, true, ⟨2027, 1, 4⟩, ⟨2027, 3, 4⟩, true⟩ = false := by decide
theorem P072_change_does_not_bind : Change.binds
    ⟨false, true, true, .established, true, false, true, ⟨2027, 1, 4⟩, ⟨2027, 3, 4⟩, true⟩ = some false := by decide
end P072

/-! ## P073: seller of a business barred from every professional activity -/
section P073
open ItalianLaw.Business.NonCompetition

theorem P073_pact_void : SellerPact.outcome ⟨.established, some 48⟩ = .void := by decide
end P073

/-! ## P074: advance directives handed over at the municipality of residence -/
section P074
open ItalianLaw.Public.HealthConsent

theorem P074_directives : Directives.complete ⟨true, true, true, .civilStatusOffice true true⟩ = true := by decide
theorem P074_trustee : trusteeInOffice true true true false false = true := by decide
theorem P074_departure_only_on_ground : directivesOutcome false (some true) = some .followed := by decide
end P074

/-! ## P075: goods by cableway -/
section P075
open ItalianLaw.Civil

theorem P075_chance_clause : Carriage.chanceClauseStands .established = some true := by decide
/-- Thirty days from the invoice. -/
theorem P075_payment : Interest.TermClause.valid false ⟨30, true, false, false, false, false, false, .unassessed⟩ = some true := by
  decide
end P075
