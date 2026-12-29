import ItalianLaw

open ItalianLaw ItalianLaw.Core

/-! ## Q026: withdrawal from a shareholders' agreement to tender in a mandatory total bid (artt. 106, 123 TUF) -/
section Q026
open ItalianLaw.Business.ShareholderAgreements

/-- An agreement on listed shares, of any kind named in art. 122, with or without a term. -/
def Q026_pact (s : Subject) (stab coll whole : Bool) (agreed : Option Nat) : Pact :=
  ⟨s, true, true, stab, coll, whole, agreed⟩

/-- Steps 2 and 3: the client may leave without notice, whether the agreement has a term or not. -/
theorem Q026_leaves_without_notice (s : Subject) (hs : s ≠ .other) (stab coll whole : Bool) (agreed : Option Nat) :
    (Q026_pact s stab coll whole agreed).leavesForOffer true true = true := by
  cases s <;> simp_all [Q026_pact, Pact.leavesForOffer, Pact.limits]

/-- Step 4: without completed transfer the declaration has no effect. -/
theorem Q026_no_effect_without_transfer (s : Subject) (stab coll whole : Bool) (agreed : Option Nat) :
    (Q026_pact s stab coll whole agreed).leavesForOffer true false = false := by
  simp [Pact.leavesForOffer]
end Q026

/-! ## Q038: a SIM accepts cash up to 5 000 euros included, without a bank (art. 49 D.Lgs. 231/2007) -/
section Q038
open ItalianLaw.Civil.CashPayments

/-- Step 2: the greatest payment that the cash desk accepts, on the day of issue, is forbidden. -/
theorem Q038_five_thousand_forbidden :
    Transfer.forbidden ⟨.ordinary, .privateParties, ⟨2026, 5, 4⟩, [euros 5000], true, .denied⟩ = some true := by decide
end Q038

/-! ## Q047: safe-deposit box opened by the survivor alone after notice of the death (art. 1840 c.c.) -/
section Q047
open ItalianLaw.Business.BankOperations

/-- Step 3: once the bank knows of the death, one holder may not open alone, whatever was agreed. -/
theorem Q047_survivor_may_not_open_alone (joint : Bool) : mayOpenAlone joint true = false := by
  cases joint <;> decide

/-- Step 1: before that, each holder may, unless joint opening was agreed. -/
theorem Q047_each_alone_before : mayOpenAlone false false = true ∧ mayOpenAlone true false = false := by decide
end Q047
