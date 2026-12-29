import ItalianLaw

open ItalianLaw ItalianLaw.Core

/-! ## Q004: silence of the client taken as consent to the lending of deposited securities

No acceptance reaches the bank, so no contract on the programme is concluded (art. 1326 c.c.), and without
consent the depositary may not use the things deposited (art. 1770 c.c.). -/

theorem Q004_silence_concludes_nothing (deadline : Nat) (firm : Option Nat) (conforming late : Bool)
    (r₁ r₂ : Option Civil.Contract.Declaration) (rd : Civil.Contract.RevocationReading) :
    Civil.Contract.Exchange.concluded
      { deadline := deadline, firmUntil := firm, acceptance := none, conforming := conforming,
        lateAdmitted := late, proposalRevoked := r₁, acceptanceRevoked := r₂ } rd = none := rfl

theorem Q004_use_without_consent :
    Civil.Deposit.mayDo false .usesIt = false := by decide

/-! ## Q009: standard term that puts the proof of the bank's lack of diligence on the consumer

Letter t of art. 33(2) of the consumer code, not negotiated; void also after the derogations for financial
services. By the general rule the proof is on the debtor of the service (art. 1218 c.c.). -/

/-- Article 11 of the form CG-9. -/
def Q009_article11 (imbalance : Finding) : Business.Consumers.Term :=
  { listed := some .t, imbalance := imbalance, negotiated := .denied, statutory := false,
    clearObjectOrPrice := false, permittedBySpecialLaw := false }

theorem Q009_general_rule : Civil.Breach.liable false .unassessed = true := by decide

theorem Q009_clause_void (o : Business.Consumers.SpecialObject) (g : Business.Consumers.Safeguards) :
    ((Q009_article11 .unassessed).afterDerogation o g).void = some true ∧
    ((Q009_article11 .established).afterDerogation o g).void = some true := by
  cases o <;> exact ⟨rfl, rfl⟩

/-! ## Q010: loans for the subscription of the bank's own new shares without the shareholders' meeting

Unlawful whatever the amount, the free funds and the report of the managers (art. 2358 c.c.). -/

theorem Q010_loans_unlawful (report : Bool) (amount used free : NatCents) :
    ¬ ({ forEmployees := false, authorisedByExtraordinaryMeeting := false, managersReport := report,
         amount := amount, alreadyUsed := used } :
        Business.ShareholderAgreements.Assistance).lawful free := by
  simp [Business.ShareholderAgreements.Assistance.lawful]
