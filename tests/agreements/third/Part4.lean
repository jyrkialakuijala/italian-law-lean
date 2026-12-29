import ItalianLaw

open ItalianLaw ItalianLaw.Core

/-! ## K078: licence of know-how; clause 5, seven years without competition after the licence, in two provinces -/

/-- Limited to a zone and to an activity, agreed for 84 months: it binds for 60 only. -/
theorem K078_cut_to_five_years :
    Business.NonCompetition.TraderPact.outcome ⟨true, true, some (7 * 12)⟩ = .binds 60 := by decide

/-! ## K087: mandate to sell, with leave to buy for oneself at a fixed price -/

/-- Clause 2: the purchase by the mandatary, specifically authorised at a fixed price, has no defect. -/
theorem K087_self_dealing_stands : Civil.Sale.barredPurchase .agentToSell true true = none := by decide

/-- Clause 5: revocation before the term ends the mandate; damages are due without just cause and not with it. -/
theorem K087_revocation_clause :
    let m : Business.Agency.Mandate := ⟨false, false, false, true, true⟩
    Business.Agency.revocationEnds m true .denied = some true ∧
    Business.Agency.revocationDamages m true false .denied = some true ∧
    Business.Agency.revocationDamages m true false .established = some false := by decide

/-- The authenticated writing suffices for an act about an immovable. -/
theorem K087_form : Civil.ContractForm.voidForForm .transferOfLand .authenticated = some false := by decide

/-- Clause 3: the fee is the agreed one. -/
theorem K087_fee : Business.Agency.feeFrom .mandate (· == .parties) = some .parties := by decide

/-! ## K089: bathing establishment; clause 3, at most 200 euro whatever the fault -/

/-- The cap holds also for the gross fault and the intent of the company itself, so it is void to that extent. -/
theorem K089_cap_void :
    Civil.Breach.exclusionVoid .debtor .gross false = true ∧
    Civil.Breach.exclusionVoid .debtor .intent false = true := by decide

/-! ## K090: mandate to give a flat to one of three named nephews and nieces -/

/-- Clause 1: the choice among persons named by the donor may be left to another. -/
theorem K090_choice_within_circle : Family.Gifts.LeftToAnother.stands .doneeWithinCircle = true := by decide

/-- Clause 2: the donor may reserve the usufruct for herself. -/
theorem K090_usufruct : Family.Gifts.usufructPermitted [] = true := by decide

/-- The public deed with two witnesses has the form of a gift of an immovable. -/
theorem K090_form : (Family.Gifts.Deed.mk .immovable true 2 false false .unassessed).formHolds = some true := by decide

/-- Clause 5: the mandate without fee can be revoked at no cost. -/
theorem K090_revocation :
    let m : Business.Agency.Mandate := ⟨false, false, false, false, true⟩
    Business.Agency.revocationEnds m true .denied = some true ∧
    Business.Agency.revocationDamages m true false .denied = some false := by decide

/-! ## K092: custody of paintings; clause 5, the pledged paintings pass to the creditor if the debt is not paid -/

theorem K092_forfeiture_void : Civil.Security.forfeitureStands .pledged false = some false := by decide
