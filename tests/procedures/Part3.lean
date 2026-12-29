import ItalianLaw

open ItalianLaw.Core

/-! ## Q052: loans to employees for the purchase of the bank's own shares (art. 2358 c.c.) -/

/-- Points 1, 3 and 4: borrowers are employees, no authorisation by the extraordinary meeting and no managers' report; the total of
    the loans, with whatever is already used, stays within the free funds. -/
theorem Q052_loans_without_meeting_lawful (total alreadyUsed freeFunds : NatCents) (h : alreadyUsed + total ≤ freeFunds) :
    ({ forEmployees := true, authorisedByExtraordinaryMeeting := false, managersReport := false, amount := total,
       alreadyUsed := alreadyUsed } : ItalianLaw.Business.ShareholderAgreements.Assistance).lawful freeFunds :=
  ⟨h, .inl rfl⟩

/-- The exception for employees decides the case: the same loans to others would be unlawful. -/
theorem Q052_employees_are_decisive (total alreadyUsed freeFunds : NatCents) :
    ¬ ({ forEmployees := false, authorisedByExtraordinaryMeeting := false, managersReport := false, amount := total,
         alreadyUsed := alreadyUsed } : ItalianLaw.Business.ShareholderAgreements.Assistance).lawful freeFunds := by
  simp [ItalianLaw.Business.ShareholderAgreements.Assistance.lawful]

/-! ## Q058: account in the real name, numeric code only on correspondence (art. 50 D.Lgs. 231/2007) -/

/-- Points 3 to 5: not to bearer, not anonymous, no fictitious name. -/
theorem Q058_account_in_real_name_allowed :
    ItalianLaw.Civil.CashPayments.accountAllowed (bearer := false) (anonymous := false) (fictitiousName := false) = true := by
  decide
