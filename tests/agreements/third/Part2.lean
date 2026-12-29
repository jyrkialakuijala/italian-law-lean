import ItalianLaw

open ItalianLaw ItalianLaw.Core

/-! ## K026: clause 4, liability for injury of the passenger limited to 30 000 euros in a contract of a trader with a consumer.
Letter a of the list; it is void also if explained, negotiated and approved separately. -/

theorem K026_injury_cap_void (imbalance negotiated : Finding) :
    (Business.Consumers.Term.mk (some .a) imbalance negotiated false false false).void = some true := by
  cases imbalance <;> cases negotiated <;> decide

/-! ## K030: clause 4, twelve years without division: reduced to ten. -/

theorem K030_twelve_years_reduced :
    Family.SuccessionAgreements.undividedYears 12 = 10 ∧ Family.SuccessionAgreements.undividedYears 12 ≠ 12 := by decide

/-! ## K036: clause 4, release of the seller of the business signed at the office of the labour consultant. -/

theorem K036_seller_still_owes : Labour.Trial.oweOldCredits false false = (true, some true) := by decide

theorem K036_waiver_invalid : (Labour.Trial.Waiver.mk true true false).invalid = true := by decide

/-! ## K038: clause 3 (fee only when the suspensive condition is met), clause 4 (expenses without a deal, a capped refund being a
pact that the article admits), and the test of unfair terms for clauses negotiated one by one. -/

theorem K038_fee_waits_for_condition :
    Business.Agency.mediatorFee .codeAlone true (.suspended false) = some false ∧
    Business.Agency.mediatorFee .codeAlone true (.suspended true) = some true ∧
    Business.Agency.mediatorFee .codeAlone true .firm = some true := by decide

theorem K038_expenses_without_deal : Business.Agency.expensesOwed false = true := by decide

theorem K038_negotiated_terms_stand (imbalance : Finding) :
    (Business.Consumers.Term.mk none imbalance .established false false false).void = some false := by
  cases imbalance <;> decide

/-! ## K044: clause 3, 6 150 euros in cash, in one payment, on 31 August 2026. -/

theorem K044_cash_forbidden :
    (Civil.CashPayments.Transfer.mk .ordinary .privateParties ⟨2026, 8, 31⟩ [euros 6150] true .denied).forbidden
      = some true := by decide

/-! ## K050: supply of electricity after an unsolicited call of 3 November 2026 to a person who was not a customer; the number was
the trader's own. The article is in force in this wording since 19 April 2026 (sources/acts/DLGS_2005_206.txt), the ban sixty days
later. -/

theorem K050_contract_after_call_void :
    Business.Consumers.energyCallContractVoid
      (decide ((⟨2026, 4, 19⟩ : Date).addDays 60 < ⟨2026, 11, 3⟩)) false false true = true := by decide +kernel
