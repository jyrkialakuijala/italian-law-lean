import ItalianLaw.Core.Money
import ItalianLaw.Tax.Codes

/-!
# Value added tax (IVA)

D.Lgs. 10/2026, artt. 27, 29, 34, 56, 57, 59, 72, 109, and the flat-rate scheme of small businesses in
D.Lgs. 117/2026, artt. 232, 235, 238, to which art. 157 of the VAT code refers. The old artt. 13, 15, 16, 19,
19-bis, 19-bis2, 27 D.P.R. 633/1972 and L. 190/2014 have the same figures for 2026.

Amounts are cents, rates basis points. Not modelled: which goods are in which part of the table, the
exemptions one by one, the special schemes, cross-border supplies.

LEFT OUT DLGS:2026:10 27: par. 2, consideration in special cases (barter, self-supply, agents); par. 3, normal value between companies of a group with limited deduction, and for vehicles and telephones of employees
LEFT OUT DLGS:2026:10 29: letter b, goods given as a discount or premium are not taxed, save those with a higher rate; letter d, packaging to be returned
LEFT OUT DLGS:2026:10 34: agricultural producers of art. 133
LEFT OUT DLGS:2026:10 56: comma 3, exports and like supplies that keep the deduction; comma 4, goods partly for other uses; comma 6, gold
LEFT OUT DLGS:2026:10 57: comma 2, supplies that do not enter the ratio (sales of capital goods, incidental exempt supplies), which the inputs of `proRata` must leave out
LEFT OUT DLGS:2026:10 59: comma 1, goods that are no capital goods and services; comma 7, ten years for buildings
LEFT OUT DLGS:2026:10 72: who may issue the invoice and by when
-/

namespace ItalianLaw.Tax.ValueAddedTax

open ItalianLaw.Core

/-! ## Rates -/

inductive Rate where
  | four | five | ten | ordinary
  deriving DecidableEq, Repr

/-- [DLGS:2026:10 art. 34] «L'aliquota dell'imposta e' stabilita nella misura del 22 per cento della base imponibile dell'operazione.» «L'aliquota e' ridotta al 4, al 5 e al 10 per cento per le operazioni» -/
def Rate.bps : Rate → BasisPoints
  | .four => 400
  | .five => 500
  | .ten => 1000
  | .ordinary => 2200

/-- Parts of table A, under the old and the new numbering together. -/
inductive TablePart where
  | two | twoBis | three | four
  deriving DecidableEq, Repr

/-- The text of 1972 or the code that applies from 2027. -/
inductive Numbering where
  | old | new
  deriving DecidableEq, Repr

/-- Rate of a part of table A.
    [DLGS:2026:10 art. 34] «elencati, rispettivamente, nella parte II, nella parte III e nella parte IV della tabella A»
    Before 2027 art. 16 D.P.R. 633/1972 put 4 per cent in part II, 5 in part II-bis, 10 in part III. -/
def tableRate : Numbering → TablePart → Option Rate
  | .old, .two => some .four
  | .old, .twoBis => some .five
  | .old, .three => some .ten
  | .old, .four => none
  | .new, .two => some .four
  | .new, .twoBis => none
  | .new, .three => some .five
  | .new, .four => some .ten

/-- FINDING: "part III of table A" changes its meaning on 1 January 2027, from 10 to 5 per cent. Laws and
    measures that name the old part are referred to the matching new one:
    [DLGS:2026:10 art. 170] «quando leggi, regolamenti, decreti, o altre norme o provvedimenti, fanno riferimento a disposizioni espressamente abrogate dal comma 1, il riferimento si intende alle corrispondenti disposizioni del presente testo unico, come riportate da ciascun articolo»
    «Salvo che sia diversamente previsto dal presente testo unico»
    The rule does not name contracts and price lists; if they name the part and not the rate, the reader of 2027 can
    find half the tax. Part II alone keeps
    its meaning; the part numbers II-bis and IV exist in one text only, so they cannot mislead. -/
theorem part_three_changes_meaning (p : TablePart) (a b : Rate)
    (ho : tableRate .old p = some a) (hn : tableRate .new p = some b) :
    (a ≠ b ↔ p = .three) := by
  cases p <;> simp only [tableRate, Option.some.injEq, reduceCtorEq] at ho hn
  · subst ho; subst hn; decide
  · subst ho; subst hn; decide

/-! ## Taxable amount -/

structure Supply where
  /-- Consideration due under the contract, with charges and debts taken over by the customer. -/
  consideration : Nat
  /-- Supplements of third parties directly connected with the price. -/
  supplements : Nat := 0
  /-- Interest for late payment and penalties owed by the customer. -/
  customerPenalties : Nat := 0
  /-- Documented advances made in the name and on behalf of the customer. -/
  advances : Nat := 0
  /-- Penalties charged to the supplier. -/
  supplierPenalties : Nat := 0

/-- [DLGS:2026:10 art. 27] «dall'ammontare complessivo dei corrispettivi dovuti al cedente o prestatore secondo le condizioni contrattuali, compresi gli oneri e le spese inerenti all'esecuzione e i debiti o altri oneri verso terzi accollati al cessionario o al committente, aumentato delle integrazioni direttamente connesse con i corrispettivi dovuti da altri soggetti» -/
def Supply.taxable (s : Supply) : Nat := s.consideration + s.supplements

/-- What the customer pays, without the tax. -/
def Supply.paid (s : Supply) : Int :=
  s.consideration + s.customerPenalties + s.advances - s.supplierPenalties

/-- Penalties do not work alike on both sides. The customer's are not taxed, and the supplier's do not
    lower the tax: a supplier who gives money back for delay should agree on a lower price, not a penalty.
    [DLGS:2026:10 art. 29] «le somme dovute a titolo di interessi moratori o di penalita' per ritardi o altre irregolarita' nell'adempimento degli obblighi del cessionario o del committente»
    «Non si tiene conto, in diminuzione dell'ammontare imponibile, delle somme addebitate al cedente o prestatore a titolo di penalita'» -/
theorem penalties_leave_tax_alone (s : Supply) (a b : Nat) :
    ({ s with customerPenalties := a, supplierPenalties := b } : Supply).taxable = s.taxable := rfl

/-- Tax shown on an invoice.
    [DLGS:2026:10 art. 72] «aliquota, ammontare dell'imposta e dell'imponibile con arrotondamento al centesimo di euro»
    Reading adopted: half a cent goes up; the code does not say. -/
def invoiceTax (r : Rate) (base : Nat) : Nat := applyBpsHalfUp base r.bps

/-- Taxable amount inside a price with the tax included.
    [DLGS:2026:10 art. 109] «dividendo i corrispettivi stessi per centoquattro quando l'imposta e' del 4 per cento, per centocinque quando l'imposta e' del 5 per cento, per centodieci quando l'imposta e' del 10 per cento, per centoventidue quando l'imposta e' del 22 per cento, moltiplicando il quoziente per cento ed arrotondando il prodotto, per difetto o per eccesso, al centesimo di euro» -/
def netOfGross (r : Rate) (g : Nat) : Nat := (2 * g * 10000 + (10000 + r.bps)) / (2 * (10000 + r.bps))

/-- The two roundings fit together: the split of a retail price that was made from a net amount gives back
    exactly this net amount, at every rate. -/
theorem split_recovers_net (r : Rate) (net : Nat) : netOfGross r (net + invoiceTax r net) = net := by
  cases r <;> simp only [netOfGross, invoiceTax, applyBpsHalfUp, Rate.bps] <;> omega

/-- The other way round it fails: not every price with tax comes from a net amount in whole cents. No
    net amount at 22 per cent gives a price of 1.03 euro. -/
theorem some_prices_have_no_net : ∀ net, net + invoiceTax .ordinary net ≠ 103 := by
  intro net; simp only [invoiceTax, applyBpsHalfUp, Rate.bps]; omega

/-! ## Neutrality of the chain -/

/-- Net sales prices of the successive traders of a chain. Each one is charged tax on the price before his
    and charges tax on his own; `rate` in basis points, tax in units of a ten-thousandth of a cent. -/
def collected (rate : Nat) : Nat → List Nat → Int
  | _, [] => 0
  | bought, sold :: rest => ((sold * rate : Nat) : Int) - (bought * rate : Nat) + collected rate sold rest

/-- The tax collected along a chain with full deduction is the tax on the last price: it depends neither
    on the number of traders nor on their margins, even if somebody sells at a loss. -/
theorem chain_is_neutral (rate bought : Nat) (prices : List Nat) (last : Nat) :
    collected rate bought (prices ++ [last]) = ((last * rate : Nat) : Int) - (bought * rate : Nat) := by
  induction prices generalizing bought with
  | nil => simp [collected]
  | cons p rest ih => simp only [List.cons_append, collected, ih]; omega

/-- An exempt trader breaks it. He cannot deduct (exports and the other supplies of comma 3 apart), so the tax on his purchases stays in the chain.
    [DLGS:2026:10 art. 56] «Non e' detraibile l'imposta relativa all'acquisto o all'importazione di beni e servizi afferenti operazioni esenti o comunque non soggette all'imposta» -/
def collectedWithExempt (rate toExempt last : Nat) : Int :=
  collected rate 0 [toExempt] + collected rate 0 [last]

theorem exemption_in_the_middle_costs (rate toExempt last : Nat) (h : 0 < rate) (h' : 0 < toExempt) :
    collected rate 0 [toExempt, last] < collectedWithExempt rate toExempt last := by
  have := Nat.mul_pos h' h
  simp only [collectedWithExempt, collected]; omega

/-! ## Deduction -/

/-- Last year whose return may still exercise a deduction that arose in `year`.
    [DLGS:2026:10 art. 56] «al piu' tardi con la dichiarazione relativa al secondo anno successivo a quello in cui il diritto alla detrazione e' sorto» -/
def lastReturnFor (year : Nat) : Nat := year + 2

/-- Pro rata percentage; `none` for a business without any supply in the year, for which the ratio has no
    value.
    [DLGS:2026:10 art. 57] «in base al rapporto tra l'ammontare delle operazioni che danno diritto a detrazione, effettuate nell'anno, e lo stesso ammontare aumentato delle operazioni esenti effettuate nell'anno medesimo. La percentuale di detrazione e' arrotondata all'unita' superiore o inferiore a seconda che la parte decimale superi o meno i cinque decimi.»
    So exactly one half goes down, unlike in ordinary rounding. -/
def proRata (deductible exempt : Nat) : Option Nat :=
  let t := deductible + exempt
  if t = 0 then none else some ((200 * deductible + t - 1) / (2 * t))

/-- The percentage is the nearest integer, with one half rounded down. -/
theorem proRata_nearest {d e p : Nat} (h : proRata d e = some p) :
    200 * d ≤ (2 * p + 1) * (d + e) ∧ (2 * p) * (d + e) < 200 * d + (d + e) := by
  unfold proRata at h
  simp only at h
  split at h
  · cases h
  · next ht =>
    injection h with h
    have hp : 0 < 2 * (d + e) := by omega
    have h1 := Nat.div_mul_le_self (200 * d + (d + e) - 1) (2 * (d + e))
    have h2 := Nat.lt_div_mul_add (a := 200 * d + (d + e) - 1) hp
    rw [h] at h1 h2
    have e1 : p * (2 * (d + e)) = 2 * p * (d + e) := by
      rw [← Nat.mul_assoc, Nat.mul_comm p 2]
    have e2 : (2 * p + 1) * (d + e) = 2 * p * (d + e) + (d + e) := by rw [Nat.add_mul, Nat.one_mul]
    rw [e1] at h1 h2
    rw [e2]
    constructor <;> omega

/-- It never exceeds 100, and is 100 exactly if the exempt supplies are less than half a per cent of the
    total: such a business deducts everything. -/
theorem proRata_full_iff (d e : Nat) (h : 0 < d + e) :
    proRata d e = some 100 ↔ 200 * e < d + e := by
  unfold proRata
  have ht : d + e ≠ 0 := by omega
  simp only [ht, ↓reduceIte, Option.some.injEq]
  have hp : 0 < 2 * (d + e) := by omega
  constructor
  · intro q
    have := (Nat.le_div_iff_mul_le hp).1 (Nat.le_of_eq q.symm)
    omega
  · intro q
    apply Nat.le_antisymm
    · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hp).2 (by omega))
    · exact (Nat.le_div_iff_mul_le hp).2 (by omega)

/-- During the year the percentage of the year before is used, and corrected at the end.
    [DLGS:2026:10 art. 56] «Nel corso dell'anno la detrazione e' provvisoriamente operata con l'applicazione della percentuale di detrazione dell'anno precedente, salvo conguaglio alla fine dell'anno.» -/
def yearEndCorrection (tax before final : Nat) : Int := ((tax * final : Nat) : Int) - (tax * before : Nat)

/-- So last year's percentage moves cash in time and not the amount in the end. -/
theorem provisional_is_neutral (tax before final : Nat) :
    ((tax * before : Nat) : Int) + yearEndCorrection tax before final = (tax * final : Nat) := by
  unfold yearEndCorrection; omega

/-! ## Adjustment for capital goods -/

/-- Yearly adjustment for a capital good, in units of 1/500 of a cent of its tax `t`: a fifth of the
    difference of the deductions, positive when more can be deducted.
    [DLGS:2026:10 art. 59] «in ciascuno dei quattro anni successivi a quello della loro entrata in funzione, in caso di variazione della percentuale di detrazione superiore a dieci punti»
    «in ragione di un quinto della differenza tra l'ammontare della detrazione operata e quello corrispondente alla percentuale di detrazione dell'anno di competenza»
    `always`: the taxable person has chosen to adjust also for smaller changes, for at least five years; or it is
    the first adjustment of a good that came into use in another year than it was bought. Buildings have ten
    years instead of five and are not covered. -/
def adjustment (always : Bool) (t initial now : Nat) : Int :=
  if always ∨ initial + 10 < now ∨ now + 10 < initial then (t : Int) * ((now : Int) - initial) else 0

/-- FINDING: ten points are a threshold and not a deductible. A change of ten points is never adjusted, one
    of eleven is adjusted in full. -/
theorem adjustment_jumps (t initial : Nat) :
    adjustment false t initial (initial + 10) = 0 ∧
    adjustment false t initial (initial + 11) = (t : Int) * 11 := by
  unfold adjustment
  constructor
  · exact ite_eq_right (by simp only [Bool.false_eq_true, false_or]; omega)
  · rw [ite_eq_left (by omega)]; congr 1; omega

/-- What the option is worth: a business whose percentage rises by a steady `k ≤ 10` points gets nothing
    without it, and with it `4 k / 500` of the tax over the four years, up to 8 per cent. -/
theorem value_of_option (t initial k : Nat) (h : k ≤ 10) :
    adjustment false t initial (initial + k) = 0 ∧
    4 * adjustment true t initial (initial + k) = (4 * (t * k) : Nat) := by
  unfold adjustment
  constructor
  · exact ite_eq_right (by simp only [Bool.false_eq_true, false_or]; omega)
  · rw [ite_eq_left (Or.inl rfl), show ((initial + k : Nat) : Int) - (initial : Int) = (k : Int) by omega]
    simp only [Int.natCast_mul]; rfl

/-- Adjustment on a taxed sale (not of a building) during the period, for the `missing` years, same units.
    [DLGS:2026:10 art. 59] «considerando a tal fine la percentuale di detrazione pari al cento per cento se la cessione e' soggetta ad imposta, ma l'ammontare dell'imposta detraibile non puo' eccedere quello dell'imposta relativa alla cessione del bene»
    Reading adopted: the ceiling is on the amount recovered by the adjustment. -/
def adjustmentOnSale (t initial missing taxOnSale : Nat) : Nat :=
  min (t * (100 - initial) * missing) (500 * taxOnSale)

/-- An exempt business (percentage 0) that sells the good at once with tax recovers at most the tax it paid. -/
theorem sale_never_overcompensates (t initial missing taxOnSale : Nat) (h : missing ≤ 5) :
    adjustmentOnSale t initial missing taxOnSale ≤ 500 * t := by
  refine Nat.le_trans (Nat.min_le_left _ _) ?_
  have h1 : t * (100 - initial) ≤ t * 100 := Nat.mul_le_mul_left _ (by omega)
  have h2 := Nat.mul_le_mul h1 h
  omega

/-! ## Small businesses: the flat-rate scheme

[DLGS:2026:10 art. 157] «I contribuenti persone fisiche esercenti attivita' d'impresa, arti o professioni applicano, ai fini dell'imposta sul valore aggiunto, il regime» -/

/-- Facts of one calendar year. `days` counts the days of activity, 365 for a whole year. -/
structure BusinessYear where
  received : Nat
  days : Nat
  staffCosts : Nat

/-- Conditions looked up in the year before.
    [DLGS:2026:117 art. 232] «hanno conseguito ricavi ovvero hanno percepito compensi, ragguagliati ad anno, non superiori a euro 85.000»
    «spese per un ammontare complessivamente non superiore a euro 20.000 lordi»
    Reading adopted: "projected on the year" is by days. For the first year the newcomer declares that he expects
    to meet the conditions (art. 232, comma 3). The exclusions of art. 233 are not modelled. -/
def BusinessYear.admits (y : BusinessYear) : Prop :=
  y.received * 365 ≤ euros 85000 * y.days ∧ y.staffCosts ≤ euros 20000

instance (y : BusinessYear) : Decidable y.admits := by unfold BusinessYear.admits; infer_instance

/-- [DLGS:2026:117 art. 238] «Il regime forfetario cessa di avere applicazione dall'anno stesso in cui i ricavi o i compensi percepiti sono superiori a euro 100.000.» -/
def BusinessYear.leavesAtOnce (y : BusinessYear) : Prop := euros 100000 < y.received

instance (y : BusinessYear) : Decidable y.leavesAtOnce := by unfold BusinessYear.leavesAtOnce; infer_instance

/-- Is the scheme lost for the current year, for the next, or not at all? -/
inductive Exit where
  | none | nextYear | thisYear
  deriving DecidableEq, Repr

def BusinessYear.exit (y : BusinessYear) : Exit :=
  if y.leavesAtOnce then .thisYear else if y.admits then .none else .nextYear

/-- For a whole year of activity (and little staff) there are three clean zones. -/
theorem exit_zones (y : BusinessYear) (h : y.days = 365) (s : y.staffCosts ≤ euros 20000) :
    (y.exit = .none ↔ y.received ≤ euros 85000) ∧
    (y.exit = .nextYear ↔ euros 85000 < y.received ∧ y.received ≤ euros 100000) ∧
    (y.exit = .thisYear ↔ euros 100000 < y.received) := by
  have a : y.leavesAtOnce ↔ 10000000 < y.received := Iff.rfl
  have b : y.admits ↔ y.received ≤ 8500000 := by
    unfold BusinessYear.admits; rw [h]; unfold euros at *; omega
  change (y.exit = .none ↔ y.received ≤ (8500000 : Nat)) ∧
    (y.exit = .nextYear ↔ (8500000 : Nat) < y.received ∧ y.received ≤ (10000000 : Nat)) ∧
    (y.exit = .thisYear ↔ (10000000 : Nat) < y.received)
  unfold BusinessYear.exit
  by_cases c1 : y.leavesAtOnce
  · have c1' := a.1 c1
    simp only [c1, ↓reduceIte, reduceCtorEq, true_iff, false_iff]; omega
  · have c1' : ¬ 10000000 < y.received := fun q => c1 (a.2 q)
    by_cases c2 : y.admits
    · have c2' := b.1 c2
      simp only [c1, c2, ↓reduceIte, reduceCtorEq, true_iff, false_iff]; omega
    · have c2' : ¬ y.received ≤ 8500000 := fun q => c2 (b.2 q)
      simp only [c1, c2, ↓reduceIte, reduceCtorEq, true_iff, false_iff]; omega

/-- FINDING: the 85,000 euro are projected on the year, the 100,000 are not. Who starts on 1 October and
    receives 99,999 euro in 92 days, a yearly pace of almost 400,000, keeps the scheme to the end of the
    year, while a business of the whole year with 100,001 loses it at once. -/
theorem newcomer_is_favoured :
    (⟨euros 99999, 92, 0⟩ : BusinessYear).exit = .nextYear ∧
    (⟨euros 100001, 365, 0⟩ : BusinessYear).exit = .thisYear := by decide

/-- Which of the successive receipts of a year bear tax.
    [DLGS:2026:117 art. 238] «In tale ultimo caso e' dovuta l'imposta sul valore aggiunto a partire dalle operazioni effettuate che comportano il superamento del predetto limite.»
    Reading adopted: the operation that crosses the limit is taxed whole, and its value counts without tax. -/
def taxedReceipts : Nat → List Nat → List Bool
  | _, [] => []
  | before, x :: rest => decide (euros 100000 < before + x) :: taxedReceipts (before + x) rest

/-- Once taxed, all that follows is taxed. -/
theorem taxed_from_then_on (before : Nat) (h : euros 100000 < before) (l : List Nat) :
    ∀ b ∈ taxedReceipts before l, b = true := by
  induction l generalizing before with
  | nil => simp [taxedReceipts]
  | cons x rest ih =>
      intro b hb
      simp only [taxedReceipts, List.mem_cons] at hb
      rcases hb with hb | hb
      · rw [hb]; exact decide_eq_true (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
      · exact ih _ (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)) b hb

/-- FINDING: a cliff inside one invoice. After 99,000 euro of receipts, an invoice of 1,000 euro bears no tax
    and one of 1,001 euro bears tax on its whole amount, 220.22 euro at the ordinary rate. -/
theorem cliff_in_one_invoice :
    taxedReceipts (euros 99000) [euros 1000] = [false] ∧
    taxedReceipts (euros 99000) [euros 1001] = [true] ∧
    invoiceTax .ordinary (euros 1001) = 22022 := by decide

/-- Substitute tax of the scheme, in units of 10^-8 of a cent; `coefficient` in basis points is that of the
    activity in annex D of the code, an input here.
    [DLGS:2026:117 art. 235] «pari al 15 per cento» «per il periodo d'imposta in cui l'attivita' e' iniziata e per i quattro successivi, l'aliquota di cui al comma 1 e' stabilita nella misura del 5 per cento»
    `period` is 0 in the year of the start; `newActivity`: the conditions of comma 2 are met.
    Costs do not count, save social contributions, not modelled. -/
def substituteTax (receipts coefficient period : Nat) (newActivity : Bool) : Nat :=
  receipts * coefficient * (if newActivity ∧ period ≤ 4 then 500 else 1500)

/-- In the sixth period the tax trebles on the same receipts. -/
theorem sixth_period_trebles (r c : Nat) : substituteTax r c 5 true = 3 * substituteTax r c 4 true := by
  simp [substituteTax]; omega

end ItalianLaw.Tax.ValueAddedTax
