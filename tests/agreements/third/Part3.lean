import ItalianLaw

/-! Agreements K051-K075: the ones that the model decides. -/

open ItalianLaw ItalianLaw.Core

/-! ## K061: hospital contract. Clause 4 frees the clinic from answering for harm to the patient, a consumer, caused by
the surgeon who operates in it. -/
section K061
open ItalianLaw.Business.Consumers

/-- Clause 4. Void whatever the court finds on imbalance or negotiation. -/
theorem K061_clause4_void (imbalance negotiated : Finding) :
    (Term.mk (some .a) imbalance negotiated false false false).void = some true := by
  cases imbalance <;> cases negotiated <;> decide

end K061

/-! ## K062: a third company takes over a trade debt; the creditor joins and expressly frees the first debtor. -/
section K062
open ItalianLaw.Tax.TaxPacts

/-- Clause 2: no tax debt, the creditor joins and declares the first debtor free; without the declaration he would stay bound. -/
theorem K062_clause2 : firstDebtorFreed false true false true = true ∧ firstDebtorFreed false true false false = false := by
  decide

end K062

/-! ## K069: loan for use of a flat, father to son, twelve years, private writing. -/
section K069
open ItalianLaw.Civil.Loan ItalianLaw.Civil

/-- Clauses 1 to 3: delivered, to be given back, no price. -/
theorem K069_is_loan_for_use : isLoanForUse true true false = true := by decide

/-- A loan for use is not on the list of art. 1350, whatever its duration; a private writing is more than enough. -/
theorem K069_form : ContractForm.voidForForm .other .privateWriting = some false := by decide

/-- Clause 4: use expenses are not refunded (here 100 euros), necessary and urgent extraordinary ones are (500 euros). -/
theorem K069_clause4 : refund (euros 100) (euros 500) true = euros 500 := by decide

/-- Clause 5: letting a third person use the flat without consent lets the father ask for it back. -/
theorem K069_clause5 :
    (UseLoan.mk (.untilDate ⟨2038, 3, 31⟩) true .denied false true).returnDue ⟨2030, 1, 1⟩ = some true := by decide

/-- Clause 6: urgent and unforeseen need before the term; without it the term holds. -/
theorem K069_clause6 :
    (UseLoan.mk (.untilDate ⟨2038, 3, 31⟩) true .established false false).returnDue ⟨2030, 1, 1⟩ = some true ∧
    (UseLoan.mk (.untilDate ⟨2038, 3, 31⟩) true .denied false false).returnDue ⟨2030, 1, 1⟩ = some false := by decide

/-- Clause 7: death of the borrower before the term. -/
theorem K069_clause7 :
    (UseLoan.mk (.untilDate ⟨2038, 3, 31⟩) true .denied true false).returnDue ⟨2030, 1, 1⟩ = some true := by decide

end K069

/-! ## K072: free trial of a bicycle lent by a trader to a consumer. Clause 6 excludes liability for personal injury. -/
section K072
open ItalianLaw.Business.Consumers

/-- Clause 6, discussed one by one and approved with a separate signature: void all the same. -/
theorem K072_clause6_void (imbalance : Finding) :
    (Term.mk (some .a) imbalance .established false false false).void = some true := by
  cases imbalance <;> decide

end K072

/-! ## K073: sale of a business with a wider pact of non-competition of five years. -/
section K073
open ItalianLaw.Business.NonCompetition

/-- Clause 5: wider than the ban of the law, but every other activity stays free: it binds for the whole five years. -/
theorem K073_clause5 : SellerPact.outcome ⟨.denied, some 60⟩ = .binds 60 := by decide

/-- Clause 4: the supply contracts pass, the hire of the sign is excluded by agreement. -/
theorem K073_clause4 : contractPasses false false = true ∧ contractPasses true false = false := by decide

/-- Clause 6: the seller stays bound, and the buyer answers to the creditors for the debts in the books, as the clause says. -/
theorem K073_clause6 : debtors false false true true = (true, some true) := by decide

end K073
