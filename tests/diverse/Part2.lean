import ItalianLaw
open ItalianLaw.Core

/-! ## V021: step 3, SMS advertising to clients without consent -/
section V021
open ItalianLaw.Public.PersonalData
theorem V021_sms_forbidden (e : ClientException) (r d : Bool) (g : Finding) :
    (Message.mk .otherElectronic .noConsent r d g e false true true).allowed = some false :=
  no_client_exception_for_sms _ rfl rfl
/-- Step 2: the same offer by e-mail is allowed. -/
theorem V021_email_allowed :
    (Message.mk .email .noConsent false false .unassessed ⟨true, true, true, true, true, false⟩ false true true).allowed
      = some true := by decide
end V021

/-! ## V026: step 6, waiver of goodwill with a yearly rent of exactly 250 000 euros -/
section V026
open ItalianLaw.Civil.Leases
theorem V026_not_a_large_lease : freeTerms .business (4 * euros 62500) false = false := by decide
theorem V026_waiver_without_effect :
    goodwillOwed (freeTerms .business (4 * euros 62500) false) .business ⟨true, false, false, false⟩ .other false (some 0)
      = 18 := by decide
end V026

/-! ## V033: step 3, 231 model without an internal channel -/
section V033
open ItalianLaw.Labour.Whistleblowing
theorem V033_bound_with_38_employees : (Organisation.mk false 38 false true).bound = true := by decide
theorem V033_model_not_compliant : modelCompliant false true true = false := by decide
end V033

/-! ## V035: step 5, six proxies in a condominium of 26 owners -/
section V035
open ItalianLaw.Civil.Condominium
theorem V035_proxies_too_many : proxyStands true false 26 1000 6 236 = false := by decide
/-- Step 4: six proxies are too many whatever their value. -/
theorem V035_six_never (v : Nat) : proxyStands true false 26 1000 6 v = false := by simp [proxyStands]
end V035

/-! ## V037: parental leave of the father -/
section V037
open ItalianLaw.Labour.ParentsAndLeave
theorem V037_age : parentalAge ⟨2013, 5, 12⟩ ⟨2026, 10, 1⟩ ∧ parentalAge ⟨2013, 5, 12⟩ ⟨2026, 10, 31⟩ := by
  unfold parentalAge; decide
theorem V037_length : Parental.lawful ⟨months 6, months 5⟩ := by decide
/-- Step 6: nine months were already paid; the new one is paid only below the income limit. -/
theorem V037_pay :
    Parental.paid ⟨months 6, months 4⟩ = months 9 ∧ Parental.paid ⟨months 6, months 5⟩ = months 9 ∧
    Parental.pay ⟨months 6, months 5⟩ 0 0 false = Parental.pay ⟨months 6, months 4⟩ 0 0 false ∧
    Parental.pay ⟨months 6, months 4⟩ 0 0 true < Parental.pay ⟨months 6, months 5⟩ 0 0 true := by decide
/-- Step 8: nothing is left for the couple. -/
theorem V037_exhausted (p : Parental) (h : p.lawful) : p.mother + p.father ≤ months 6 + months 5 :=
  (eleven_months_need_the_father p h).1
/-- Step 9: the substitute. -/
theorem V037_substitute :
    ItalianLaw.Labour.Contracts.Ground.replacement.valid false ⟨2026, 10, 1⟩ = true ∧
    (ItalianLaw.Labour.Contracts.history [.contract 0 1 true] .start).isSome = true := by decide
end V037

/-! ## V039: contract of a professional athlete -/
section V039
open ItalianLaw.Labour.SportsWork
theorem V039_term : termStands ⟨2026, 7, 3⟩ ⟨2026, 7, 6⟩ ⟨2034, 7, 5⟩ = some true := by decide
theorem V039_no_reason_and_succession :
    GeneralRule.fixedTerm.applies .unassessed = some false ∧ anotherTermAllowed = true := by decide
theorem V039_clauses :
    technicalInstructionsClauseRequired = true ∧ assignmentAllowed true true true = true ∧
    arbitrationClauseComplete false true true = true := by decide
/-- Step 7: a limit after the end would be forbidden; the contract has none. -/
theorem V039_free_after_end : nonCompetitionAllowed false = some false := by decide
theorem V039_deposit_and_approval :
    depositBy ⟨2026, 7, 3⟩ = ⟨2026, 7, 10⟩ ∧ professionalContract true true = .effective ∧
    professionalContract true false = .ineffective := by decide
end V039

/-! ## Partial results for documents that stay not_covered -/

/-! V030: only step 4 -/
theorem V030_partial_declaration :
    ItalianLaw.Public.Immigration.byDeclaration ⟨2006, 3, 14⟩ ⟨2026, 6, 11⟩ true false = true ∧
    ItalianLaw.Public.Immigration.byDeclaration ⟨2006, 3, 14⟩ ⟨2026, 6, 11⟩ true true = false := by decide

/-! V032: steps 1, 2, 4, 7, 8; not step 5 -/
section V032
open ItalianLaw.Family.Gifts ItalianLaw.Civil.RealEstate
theorem V032_partial_no_certificate_needed :
    (LandDeed.mk ⟨2026, 3, 24⟩ .realRight true .familyDonation none .nothing).void = false := by decide
theorem V032_partial_usufruct : usufructPermitted [[1]] = true := by decide
theorem V032_partial_form :
    (Deed.mk .immovable true 2 true false .unassessed).formHolds = some true ∧
    perfectFrom ⟨2026, 3, 24⟩ false .inTheDeed = some ⟨2026, 3, 24⟩ := by decide
theorem V032_partial_costs :
    ItalianLaw.Civil.RealRights.Cost.ordinaryUpkeep.bearer = .usufructuary ∧
    ItalianLaw.Civil.RealRights.Cost.yearlyCharge.bearer = .usufructuary := by decide
end V032

/-! V036: steps 3 to 7; the fee depends on an open finding -/
section V036
open ItalianLaw.Business.Utilities
theorem V036_partial :
    supplyContractStands true true true = true ∧ supplierMayWorsen true = some false ∧
    (Customer.business 12 (euros 1300000) 0).small = true := by decide
theorem V036_partial_fee_open :
    (ExitFee.mk (euros 60) true true true true (euros 50) .unassessed).owed (.business 12 (euros 1300000) 0) = none ∧
    (ExitFee.mk (euros 60) true true true true (euros 50) .established).owed (.business 12 (euros 1300000) 0)
      = some (euros 50) ∧
    (ExitFee.mk (euros 60) true true true true 0 .unassessed).owed (.business 12 (euros 1300000) 0) = some 0 := by decide
end V036

/-! V040: the second witness (husband of 4) is an affine of the donee (1) in the third degree; no rule on witnesses -/
theorem V040_partial_affinity :
    (ItalianLaw.Family.Kinship.Pedigree.mk fun | 1 => [2] | 2 => [3] | 4 => [3] | _ => []).affinity 4 1 = some 3 := by
  decide
