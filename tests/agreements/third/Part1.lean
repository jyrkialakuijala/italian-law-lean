import ItalianLaw

open ItalianLaw ItalianLaw.Core

/-! ## K002: mandate to give away a collection to a person whom the mandatary chooses freely -/

theorem K002_free_choice_of_donee_void :
    Family.Gifts.LeftToAnother.stands .anyDonee = false := by decide

/-! ## K006: compensation for lack of conformity limited to twice the price of the package

Letter b of art. 33(2) of the consumer code. The result holds whatever is found on imbalance and negotiation. -/

theorem K006_limit_of_compensation_void (imbalance negotiated : Finding) (clearObjectOrPrice : Bool) :
    Business.Consumers.Term.void ⟨some .b, imbalance, negotiated, false, clearObjectOrPrice, false⟩ = some true := by
  cases imbalance <;> cases negotiated <;> cases clearObjectOrPrice <;> decide

/-! ## K009: lease of a business for 48 months with assignment of the lease of the shop -/

/-- Clause 2: notified by registered letter, no consent of the landlord, no opposition so far. -/
theorem K009_lease_assigned_without_consent :
    Civil.Leases.transferWithBusiness true none = some true := by decide

/-- Clause 2: an opposition in time counts only for grave reasons, as the clause says. -/
theorem K009_opposition_only_for_grave_reasons :
    Civil.Leases.transferWithBusiness true (some (30, .denied)) = some true ∧
    Civil.Leases.transferWithBusiness true (some (30, .established)) = some false := by decide

/-- Clause 5: the ban agreed for the 48 months of the lease is the one of the law. -/
theorem K009_ban_for_the_lease : Business.NonCompetition.lessorBanMonths 48 = 48 := by decide

/-- Clause 6: the old employer is not released and the new one is bound too; the clause takes nothing away. -/
theorem K009_employee_keeps_credits : Labour.Trial.oweOldCredits false false = (true, some true) := by decide

/-! ## K020: release in advance from rendering accounts, also for intent and gross fault -/

theorem K020_release_from_accounts_without_effect :
    Business.Agency.accountWaiverStands .intent = false ∧
    Business.Agency.accountWaiverStands .gross = false := by decide
