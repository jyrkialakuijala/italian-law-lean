import ItalianLaw.Core.Money
import ItalianLaw.Core.Time
import ItalianLaw.Tax.Codes

/-!
# Tax on inheritances and gifts

D.Lgs. 123/2025, artt. 90, 93, 94, 95, 110, 116, 120, 121, 133, 134. The old artt. 7, 56, 57 D.Lgs. 346/1990 have the
same rates and allowances for 2026.

Values are cents and taxes units of a ten-thousandth of a cent, so every rate is exact.
Not modelled: the valuation of the goods, exempt transfers (art. 89: public bodies, family businesses kept
for five years), the other reductions of art. 110 (cultural goods, farms, mountain areas), the cadastral
and mortgage taxes on land.

LEFT OUT DLGS:2025:123 133: par. 3 valuation, par. 4 the reductions of art. 110 also for gifts, par. 5 foreign taxes and treaties
-/

namespace ItalianLaw.Tax.InheritanceAndGift

open ItalianLaw.Core

/-! ## Rates and allowances -/

/-- Relation of the beneficiary to the deceased or donor. Degrees are counted as in the civil code. -/
inductive Relation where
  | spouse
  | directLine
  | sibling
  /-- Another collateral relative (*parente*). -/
  | relative (degree : Nat)
  | affineDirectLine
  | affineCollateral (degree : Nat)
  | other
  deriving DecidableEq, Repr

/-- Rate in basis points.
    [DLGS:2025:123 art. 93] «a) a favore del coniuge e dei parenti in linea retta sul valore complessivo netto eccedente, per ciascun beneficiario, 1.000.000 di euro: 4 per cento; b) a favore dei fratelli e delle sorelle sul valore complessivo netto eccedente, per ciascun beneficiario, 100.000 euro: 6 per cento; c) a favore degli altri parenti fino al quarto grado e degli affini in linea retta, nonche' degli affini in linea collaterale fino al terzo grado: 6 per cento; d) a favore di altri soggetti: 8 per cento.»
    [DLGS:2025:123 art. 133] «a) a favore del coniuge e dei parenti in linea retta sul valore complessivo netto eccedente, per ciascun beneficiario, 1.000.000 di euro: 4 per cento; b) a favore dei fratelli e delle sorelle sul valore complessivo netto eccedente, per ciascun beneficiario, 100.000 euro: 6 per cento; c) a favore degli altri parenti fino al quarto grado e degli affini in linea retta, nonche' degli affini in linea collaterale fino al terzo grado: 6 per cento; d) a favore di altri soggetti: 8 per cento.» -/
def Relation.rate : Relation → BasisPoints
  | .spouse | .directLine => 400
  | .sibling | .affineDirectLine => 600
  | .relative d => if d ≤ 4 then 600 else 800
  | .affineCollateral d => if d ≤ 3 then 600 else 800
  | .other => 800

structure Beneficiary where
  relation : Relation
  /-- Severe disability under art. 3, comma 3, L. 104/1992. -/
  severeDisability : Bool := false
  deriving DecidableEq, Repr

/-- Allowance. [DLGS:2025:123 art. 93] «l'imposta si applica esclusivamente sulla parte del valore della quota o del legato che supera l'ammontare di 1.500.000 euro» -/
def Beneficiary.allowance (b : Beneficiary) : Nat :=
  if b.severeDisability then euros 1500000
  else match b.relation with
    | .spouse | .directLine => euros 1000000
    | .sibling => euros 100000
    | _ => 0

/-- Every rate lies between 4 and 8 per cent. -/
theorem rate_bounds (r : Relation) : 400 ≤ r.rate ∧ r.rate ≤ 800 := by
  cases r <;> simp only [Relation.rate] <;> (try split) <;> decide

/-- Tax on an inherited share or legacy of net value `v`. -/
def inheritanceTax (b : Beneficiary) (v : Nat) : Nat := (v - b.allowance) * b.relation.rate

/-- The allowance is deducted and not a threshold, so there is no cliff: who inherits more keeps more. -/
theorem no_cliff (b : Beneficiary) {v w : Nat} (h : v ≤ w) :
    v * 10000 - inheritanceTax b v ≤ w * 10000 - inheritanceTax b w := by
  have hr := (rate_bounds b.relation).2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : inheritanceTax b (v + d) ≤ inheritanceTax b v + d * 800 := by
    unfold inheritanceTax
    calc (v + d - b.allowance) * b.relation.rate
        ≤ ((v - b.allowance) + d) * b.relation.rate := Nat.mul_le_mul_right _ (by omega)
      _ = (v - b.allowance) * b.relation.rate + d * b.relation.rate := Nat.add_mul ..
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _
  omega

/-- Allowances are counted for each beneficiary, so one that is not used up is lost: two shares together
    never pay less than if the same sum had been divided so as to use both. -/
theorem unused_allowance_is_lost (b : Beneficiary) (v w : Nat) :
    (v + w - 2 * b.allowance) * b.relation.rate ≤ inheritanceTax b v + inheritanceTax b w := by
  unfold inheritanceTax
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-! ## Gifts and earlier gifts -/

/-- Tax on a gift of net value `v` when the same donor has given `earlier` before to the same person,
    at the value of today.
    [DLGS:2025:123 art. 134] «e' maggiorato, ai soli fini delle franchigie di cui all'articolo 133, di un importo pari al valore delle donazioni a lui anteriormente fatte dal donante»
    «Per valore delle donazioni anteriori si intende il valore attuale dei beni e dei diritti donati» -/
def giftTax (b : Beneficiary) (earlier v : Nat) : Nat :=
  (v - (b.allowance - earlier)) * b.relation.rate

/-- Total tax on successive gifts whose values do not change. -/
def giftsTax (b : Beneficiary) : Nat → List Nat → Nat
  | _, [] => 0
  | earlier, v :: rest => giftTax b earlier v + giftsTax b (earlier + v) rest

private theorem giftsTax_from (b : Beneficiary) (earlier : Nat) (gifts : List Nat) :
    giftsTax b earlier gifts = (gifts.sum - (b.allowance - earlier)) * b.relation.rate := by
  induction gifts generalizing earlier with
  | nil => simp [giftsTax]
  | cons v rest ih =>
      simp only [giftsTax, giftTax, ih, List.sum_cons]
      rw [← Nat.add_mul]
      congr 1; omega

/-- Splitting is useless: at constant values, gifts in any number and order are taxed exactly as one gift of
    their sum. -/
theorem splitting_gifts_is_neutral (b : Beneficiary) (gifts : List Nat) :
    giftsTax b 0 gifts = giftTax b 0 gifts.sum := by
  rw [giftsTax_from]; rfl

/-- FINDING: the earlier gift counts at its value of today, so an increase in the hands of the donee uses up
    the allowance for later gifts. A flat worth 500,000 euro when given and 900,000 today leaves a child
    100,000 of allowance and not 500,000: the next 500,000 cost 16,000 euro instead of nothing. -/
theorem growth_eats_allowance :
    giftTax ⟨.directLine, false⟩ (euros 500000) (euros 500000) = 0 ∧
    giftTax ⟨.directLine, false⟩ (euros 900000) (euros 500000) = 10000 * euros 16000 := by decide

theorem growth_never_helps (b : Beneficiary) {e e' : Nat} (v : Nat) (h : e ≤ e') :
    giftTax b e v ≤ giftTax b e' v := Nat.mul_le_mul_right _ (by omega)

/-- FINDING: the allowance can be used twice. Art. 134 adds earlier gifts to later gifts, and no article adds
    them to the inheritance: artt. 93 and 94 speak only of the value devolved by death. So a parent who
    gives a share up to the allowance and leaves the same by death transfers it all free of tax, while
    both by gift, or both by death, are taxed.
    Reading adopted: silence means no addition. -/
theorem allowance_twice (b : Beneficiary) (v : Nat) (h : v ≤ b.allowance) :
    giftTax b 0 v + inheritanceTax b v = 0 ∧
    giftTax b 0 (2 * v) = (2 * v - b.allowance) * b.relation.rate ∧
    inheritanceTax b (2 * v) = (2 * v - b.allowance) * b.relation.rate := by
  refine ⟨?_, rfl, rfl⟩
  have e : v - b.allowance = 0 := by omega
  simp [giftTax, inheritanceTax, e]

/-- For a child the saving is up to 40,000 euro. -/
theorem allowance_twice_saves :
    inheritanceTax ⟨.directLine, false⟩ (euros 2000000) = 10000 * euros 40000 := by decide

/-! ## The estate -/

/-- Net estate taxed, with the presumption of cash, jewels and furniture. `declared` is the part of the net
    value `net` that is of these kinds; `inventory` their value in an analytical inventory.
    [DLGS:2025:123 art. 95] «Si considerano compresi nell'attivo ereditario denaro, gioielli e mobilia per un importo pari al 10 per cento del valore netto imponibile dell'asse ereditario anche se non dichiarati o dichiarati per un importo minore, salvo che da inventario analitico» […] «non ne risulti l'esistenza per un importo diverso»
    Reading adopted: the ten per cent are of the net value without these goods. -/
def taxedEstate (withoutThem declared : Nat) (inventory : Option Nat) : Nat :=
  withoutThem + match inventory with
    | some i => i
    | none => max declared (withoutThem / 10)

/-- Without an inventory a small household is taxed on goods it may never have had; the inventory pays off
    exactly if they are worth less than a tenth of the rest, or than declared. -/
theorem inventory_pays_off_iff (w d i : Nat) :
    taxedEstate w d (some i) < taxedEstate w d none ↔ i < d ∨ i < w / 10 := by
  simp only [taxedEstate]; omega

/-! ## Two successions in a short time -/

/-- Tenths of the tax taken off when the same goods pass again; `begun` is the number of years begun since
    the first transfer, 1 for the first twelve months.
    [DLGS:2025:123 art. 110] «Se la successione e' aperta entro cinque anni da altra successione o da una donazione avente per oggetto gli stessi beni e diritti, l'imposta e' ridotta di un importo inversamente proporzionale al tempo trascorso, in ragione di un decimo per ogni anno o frazione di anno»

    FINDING: the two halves of the rule clash. "One tenth for each year or part of a year" of the time
    *elapsed* gives more the longer one waits; "inversely" wants the contrary.
    Reading adopted: a tenth for each year or part of a year still *missing* to the five, which keeps
    "inversely"; `literalTenths` is the other one. -/
def reductionTenths (begun : Nat) : Nat := if begun = 0 then 0 else 6 - begun

def literalTenths (begun : Nat) : Nat := if begun ≤ 5 then begun else 0

/-- The two readings agree in the third year only (within the five years). -/
theorem reduction_readings (n : Nat) (h : 1 ≤ n) (h' : n ≤ 5) :
    (reductionTenths n = literalTenths n ↔ n = 3) ∧ reductionTenths n ≤ 5 := by
  unfold reductionTenths literalTenths
  rw [ite_eq_right (by omega), ite_eq_left h']; omega

/-- A second passage is thus never free: at least half of the tax stays, even a day after the first. -/
theorem half_always_due (n t : Nat) : t ≤ 2 * (t - t * reductionTenths n / 10) := by
  have : reductionTenths n ≤ 5 := by unfold reductionTenths; split <;> omega
  have := Nat.mul_le_mul_left t this
  omega

/-! ## Trusts -/

/-- Tax if the settlor chooses to pay when the goods go into the trust. `category` is unknown when the
    beneficiaries cannot be placed yet.
    [DLGS:2025:123 art. 90] «l'imposta si calcola sulla base dell'aliquota piu' elevata, senza l'applicazione delle franchigie di cui agli articoli 93 e 133»
    «Non si da' luogo al rimborso dell'imposta assolta dal disponente o dal trustee.» -/
def trustEntryTax (category : Option Beneficiary) (v : Nat) : Nat :=
  match category with
  | some b => giftTax b 0 v
  | none => v * 800

/-- Paying in advance without known beneficiaries is never cheaper than the tax on any beneficiary for the
    same value; it only pays if the value grows. With a million for a future child it costs 80,000 euro
    instead of nothing, and is not refunded. -/
theorem unknown_category_is_dearest (b : Beneficiary) (v : Nat) :
    trustEntryTax (some b) v ≤ trustEntryTax none v :=
  Nat.mul_le_mul (Nat.sub_le _ _) (rate_bounds b.relation).2

theorem unknown_category_example :
    trustEntryTax none (euros 1000000) = 10000 * euros 80000 ∧
    trustEntryTax (some ⟨.directLine, false⟩) (euros 1000000) = 0 := by decide

/-! ## Return and payment -/

/-- [DLGS:2025:123 art. 116] «La dichiarazione deve essere presentata entro dodici mesi dalla data di apertura della successione.»
    By par. 2 the term runs from a later day for representatives and executors, in case of insolvency, absence or
    renunciation, and from the end of the term for the inventory; `opened` is then that day. No holiday rule. -/
def returnDue (opened : Date) : Date := opened.addMonths 12

/-- [DLGS:2025:123 art. 120] «entro novanta giorni dal termine di presentazione della dichiarazione» -/
def paymentDue (opened : Date) : Date := (returnDue opened).addDays 90

/-- A death on 28 December 2026: return by 28 December 2027, payment by 27 March 2028. -/
example : returnDue ⟨2026, 12, 28⟩ = ⟨2027, 12, 28⟩ ∧ paymentDue ⟨2026, 12, 28⟩ = ⟨2028, 3, 27⟩ := by decide

/-- What is really collected, in cents. [DLGS:2025:123 art. 120] «Non devono essere pagate le somme di importo, comprensivo di interessi e sanzioni amministrative, non superiore a euro 10.» -/
def collected (due : Nat) : Nat := if due ≤ euros 10 then 0 else due

/-- A cliff, unlike the allowances: one more cent due makes 10.01 euro payable. -/
theorem collected_cliff (due : Nat) :
    (collected due = 0 ↔ due ≤ euros 10) ∧ collected 1000 = 0 ∧ collected 1001 = 1001 := by
  refine ⟨?_, by decide, by decide⟩
  unfold collected euros; split <;> omega

/-- Largest number of quarterly instalments after the first fifth; `none` if none are allowed.
    [DLGS:2025:123 art. 121] «nella misura non inferiore al 20 per cento» «in un numero di otto rate trimestrali ovvero, per importi superiori a 20.000 euro, in un numero massimo di dodici rate trimestrali» «La dilazione non e' ammessa per importi inferiori a 1.000 euro.»
    Reading adopted: the amounts are those of the whole tax, not of the remainder. -/
def maxInstalments (tax : Nat) : Option Nat :=
  if tax < euros 1000 then none else if tax ≤ euros 20000 then some 8 else some 12

/-- Least first payment, rounded up to the cent. -/
def firstPayment (tax : Nat) : Nat := (tax + 4) / 5

/-- FINDING: the longer plan eases the quarterly burden so much that a larger tax is lighter by the quarter:
    at 20,000 euro a quarter costs 2,000, just above it 1,333.33. The quarterly burden of 20,000 euro
    comes back only at a tax of 30,000. -/
theorem larger_tax_smaller_quarter (tax : Nat) (h : euros 20000 < tax) :
    maxInstalments (euros 20000) = some 8 ∧ maxInstalments tax = some 12 ∧
    (tax * 4 / 5 / 12 < euros 20000 * 4 / 5 / 8 ↔ tax < euros 30000) := by
  have h0 : 2000000 < tax := h
  have h2 : ¬ tax < euros 1000 := show ¬ tax < 100000 by omega
  have h3 : ¬ tax ≤ euros 20000 := show ¬ tax ≤ 2000000 by omega
  refine ⟨by decide, by simp [maxInstalments, h2, h3], ?_⟩
  show tax * 4 / 5 / 12 < 200000 ↔ tax < 3000000
  omega

end ItalianLaw.Tax.InheritanceAndGift
