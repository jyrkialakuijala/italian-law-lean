import ItalianLaw.Core.Money
import ItalianLaw.Core.Time
import ItalianLaw.Tax.Codes

/-!
# Tax penalties and tax offences

D.Lgs. 173/2024, artt. 2, 7, 13, 14, 27, 38, 47 and 74 to 84. The old acts, D.Lgs. 471 and 472/1997 and 74/2000,
which govern to the end of 2026 (see `Codes`), have the same figures for violations from 1 September 2024.

Amounts are cents. Shares of a tax are exact, in units of 1/302,400 of it, the least in which every step
of the late-payment scale is whole.
Not modelled: persons liable and guilt, uncertainty of the law, penalties on invoices and records, and the
legal interest, whose yearly rate a decree sets; for the offences the evaluations that do not count (art. 76,
commi 2 and 3), the uncertainty on credits (art. 84, comma 3) and the payment of the debt before the trial or
before the first control, which can exclude punishment (art. 89).

LEFT OUT DLGS:2024:173 2: comma 2, a fact that a later law no longer punishes (a `later` penalty of 0), unless the law provides otherwise
LEFT OUT DLGS:2024:173 7: comma 3, increase for a repeated violation; comma 4, reduction or increase for special circumstances
LEFT OUT DLGS:2024:173 14: for the taxes of the revenue and customs agencies a control alone does not shut out the correction (comma 2); some invoice violations are outside letter f; the divisors 6, 5 and 4 after an act of the office
LEFT OUT DLGS:2024:173 27: commi 5, 8, 9, 9-bis, 10 and 10-bis: fraud, transfer prices, hybrid mismatches, rents, invoices for no supply; comma 6 only in `reducedFalseReturn`
LEFT OUT DLGS:2024:173 38: commi 4 to 9, undue and non-existent credits; comma 10, payment in time to the wrong office
-/

namespace ItalianLaw.Tax.Penalties

open ItalianLaw.Core

/-! ## Which law -/

/-- [DLGS:2024:173 art. 2] «Se la legge in vigore al momento in cui e' stata commessa la violazione e le leggi posteriori stabiliscono sanzioni di entita' diversa, si applica la legge piu' favorevole, salvo che il provvedimento di irrogazione sia divenuto definitivo.» -/
def milderLaw (atViolation later : Nat) (final : Bool) : Nat :=
  if final then atViolation else min atViolation later

/-- Penalty under the reform of 2024, with its own rule in time.
    [DLGS:2024:87 art. 5] «si applicano alle violazioni commesse a partire dal 1° settembre 2024» -/
def reformLaw (violation : Date) (before after : Nat) : Nat :=
  if violation < ⟨2024, 9, 1⟩ then before else after

/-- FINDING: the reform sets aside the principle of the milder law that stands in the same body of rules.
    For a violation of 31 August 2024 or before, not final yet, the two give different penalties exactly
    if the reform lowered the penalty. -/
theorem reform_departs_from_milder_law (violation : Date) (before after : Nat)
    (h : violation < ⟨2024, 9, 1⟩) :
    reformLaw violation before after ≠ milderLaw before after false ↔ after < before := by
  simp only [reformLaw, h, milderLaw, ↓reduceIte, Bool.false_eq_true]; omega

/-! ## Late payment -/

/-- The whole of the tax, in the units of the penalties. -/
def whole : Nat := 302400

/-- Penalty for a payment `days` days late.
    [DLGS:2024:173 art. 38] «sanzione amministrativa pari al 25 per cento di ogni importo non versato» «Per i versamenti effettuati con un ritardo non superiore a novanta giorni, la sanzione di cui al primo periodo e' ridotta alla meta'.»
    «per i versamenti effettuati con un ritardo non superiore a quindici giorni, la sanzione di cui al secondo periodo e' ulteriormente ridotta a un importo pari a un quindicesimo per ciascun giorno di ritardo» -/
def lateShare (days : Nat) : Nat :=
  if days ≤ 15 then days * (whole / 8 / 15)
  else if days ≤ 90 then whole / 8
  else whole / 4

/-- Divisor of voluntary correction (*ravvedimento*) of a late payment, before any act of the office.
    `returnDays`: days from the violation to the time limit of the return for the year of the violation.
    Where no periodic return is due, one year takes the place of `returnDays`.
    [DLGS:2024:173 art. 14] «a) a un decimo del minimo, nei casi di mancato pagamento del tributo o di un acconto, se esso viene eseguito nel termine di trenta giorni dalla data della sua commissione; b) a un nono del minimo»
    «c) a un ottavo del minimo» «d) a un settimo del minimo» -/
def correctionDivisor (returnDays days : Nat) : Nat :=
  if days ≤ 30 then 10 else if days ≤ 90 then 9 else if days ≤ returnDays then 8 else 7

def correctedShare (returnDays days : Nat) : Nat := lateShare days / correctionDivisor returnDays days

/-- The scale as it is in fact: 1/1,200 of the tax for each of the first 15 days (0.083 %), 1.25 % to day
    30, 1.39 % to day 90, 3.125 % to the return, 3.57 % after. Each step is exact in these units. -/
theorem corrected_scale (r d : Nat) :
    (d ≤ 15 → correctedShare r d = 252 * d) ∧ (15 < d → d ≤ 30 → correctedShare r d = 3780) ∧
    (30 < d → d ≤ 90 → correctedShare r d = 4200) ∧
    (90 < d → d ≤ r → correctedShare r d = 9450) ∧
    (90 < d → r < d → correctedShare r d = 10800) := by
  unfold correctedShare lateShare correctionDivisor whole
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> repeat' split
  all_goals omega

/-- Waiting never pays: the penalty never falls with the delay, with or without correction. -/
theorem waiting_never_pays (r : Nat) {d e : Nat} (h : d ≤ e) :
    lateShare d ≤ lateShare e ∧ correctedShare r d ≤ correctedShare r e := by
  constructor
  · unfold lateShare whole; repeat' split
    all_goals omega
  · unfold correctedShare lateShare correctionDivisor whole; repeat' split
    all_goals omega

/-- FINDING: day 91 is by far the dearest day: it more than doubles the penalty, because the base doubles
    and the divisor falls on the same day. No other single day adds more than 0.45 per cent of the tax. -/
theorem day_91_is_the_dearest (r d : Nat) (hr : 91 ≤ r) :
    correctedShare r 91 = correctedShare r 90 + 5250 ∧
    (d ≠ 90 → correctedShare r (d + 1) ≤ correctedShare r d + 1350) := by
  constructor
  · have a := (corrected_scale r 90).2.2.1 (by decide) (by decide)
    have b := (corrected_scale r 91).2.2.2.1 (by decide) hr
    omega
  · intro h
    unfold correctedShare lateShare correctionDivisor whole; repeat' split
    all_goals omega

/-- Voluntary correction leaves at most a seventh of the penalty. -/
theorem correction_saves (r d : Nat) : 7 * correctedShare r d ≤ lateShare d := by
  unfold correctedShare correctionDivisor
  repeat' split
  all_goals omega

/-! ## Returns -/

/-- Least penalty for a return never filed; `t` is the tax due.
    [DLGS:2024:173 art. 27] «la sanzione amministrativa del 120 per cento dell'ammontare delle imposte dovute, con un minimo di euro 250. Se non sono dovute imposte, si applica la sanzione da euro 250 a euro 1.000.» -/
def omittedReturn (t : Nat) : Nat := max (t * 120 / 100) (euros 250)

/-- Least penalty for a return filed more than 90 days late, before any control and within the time limit of
    the office for its assessment. Here and in `correctedReturn` the penalty of art. 38, comma 1, is taken to be
    the 25 per cent of its first sentence.
    [DLGS:2024:173 art. 27] «si applica sull'ammontare delle imposte dovute la sanzione prevista dall'articolo 38, comma 1, aumentata al triplo. Se non sono dovute imposte, si applica il comma 1, secondo e terzo periodo.» -/
def veryLateReturn (t : Nat) : Nat := if t = 0 then euros 250 else t * 75 / 100

/-- [DLGS:2024:173 art. 27] «si applica la sanzione amministrativa del 70 per cento della maggior imposta dovuta o della differenza del credito utilizzato, con un minimo di euro 150» -/
def falseReturn (t : Nat) : Nat := max (t * 70 / 100) (euros 150)

/-- False return corrected by the taxpayer before any control.
    [DLGS:2024:173 art. 27] «aumentata al doppio. Se non sono dovute imposte si applica la misura minima di cui al comma 3, primo periodo.» -/
def correctedReturn (t : Nat) : Nat := if t = 0 then euros 150 else t * 50 / 100

/-- FINDING: in commi 2 and 4 who owes nothing pays more than who owes a little, because the minimum was
    written only for the case without tax. A very late return costs at least 250 euro if no tax is due, and less
    than that exactly for a tax below 333.34 euro; a corrected one 150 euro, and less for a tax below 300. -/
theorem owing_nothing_costs_more (t : Nat) (h : 0 < t) :
    (veryLateReturn t < veryLateReturn 0 ↔ t < 33334) ∧
    (correctedReturn t < correctedReturn 0 ↔ t < euros 300) := by
  have h0 : t ≠ 0 := by omega
  have a : veryLateReturn 0 = (25000 : Nat) := rfl
  have b : correctedReturn 0 = (15000 : Nat) := rfl
  have c : veryLateReturn t = t * 75 / 100 := ite_eq_right h0
  have d : correctedReturn t = t * 50 / 100 := ite_eq_right h0
  rw [a, b, c, d]
  change (t * 75 / 100 < 25000 ↔ t < 33334) ∧ (t * 50 / 100 < 15000 ↔ t < (30000 : Nat))
  constructor <;> omega

/-- The two main penalties, commi 1 and 3, have their minimum for every tax and are monotone. -/
theorem main_penalties_monotone {s t : Nat} (h : s ≤ t) :
    omittedReturn s ≤ omittedReturn t ∧ falseReturn s ≤ falseReturn t := by
  unfold omittedReturn falseReturn; constructor <;> omega

/-- Coming forward pays: filing late or correcting never costs more than being found out, as long as the
    penalty of comma 3 is not reduced (see `reduced_penalty_below_correction`). -/
theorem coming_forward_pays (t : Nat) :
    veryLateReturn t ≤ omittedReturn t ∧ correctedReturn t ≤ falseReturn t := by
  unfold veryLateReturn omittedReturn correctedReturn falseReturn
  generalize euros 250 = m
  generalize euros 150 = n
  constructor <;> split <;> omega

/-- The penalty of comma 3 for a small or merely untimely error, before the case without any damage (250 euro).
    [DLGS:2024:173 art. 27] «la sanzione di cui al comma 3 e' ridotta di un terzo quando la maggiore imposta o il minore credito accertati sono complessivamente inferiori al tre per cento dell'imposta e del credito dichiarati e comunque complessivamente inferiori a euro 30.000» -/
def reducedFalseReturn (t : Nat) : Nat := falseReturn t * 2 / 3

/-- FINDING: comma 6 reduces the penalty of comma 3 and does not name that of comma 4. So for a small error who is
    found out owes 46.67 per cent and who corrects the return himself 50, before the reduction of art. 14, which
    he must use to come out better. For 10,000 euro of tax: 4,666.66 against 5,000. -/
theorem reduced_penalty_below_correction :
    reducedFalseReturn (euros 10000) = 466666 ∧ correctedReturn (euros 10000) = euros 5000 := by decide

/-- FINDING: a return of the ninety-first day is the steepest step of the system. To day 90 the
    penalty for the omission is cut to a tenth of the minimum, and the tax is paid with 1.39 per cent. The day
    after, three times 25 per cent are due and voluntary correction is closed. The penalty on the tax is 54
    times higher overnight. Supposed is that the tax fell due with the return and is paid with it.
    Reading adopted: "the minimum" is the sum of 250 euro and not the 120 per cent; if it were these, a tenth, 12
    per cent, would be due to day 90 and the step would be from 13.39 to 75 per cent.
    [DLGS:2024:173 art. 14] «h) a un decimo del minimo, di quella prevista per l'omissione della presentazione della dichiarazione, se questa viene presentata con ritardo non superiore a novanta giorni»
    «La riduzione della sanzione e', in ogni caso, esclusa nel caso di presentazione della dichiarazione con un ritardo superiore a novanta giorni.» -/
def lateReturnShare (r days : Nat) : Nat := if days ≤ 90 then correctedShare r days else 3 * (whole / 4)

theorem day_91_of_a_return (r : Nat) : lateReturnShare r 91 = 54 * lateReturnShare r 90 := by
  have := (corrected_scale r 90).2.2.1 (by decide) (by decide)
  have a : lateReturnShare r 91 = 226800 := rfl
  have b : lateReturnShare r 90 = correctedShare r 90 := rfl
  omega

/-- FINDING: an inheritance return a few days late is punished harder than under the general rule. That rule cuts
    the penalty to a third within thirty days, which of 120 per cent would be 40, but yields to special laws,
    and the special rule says 45.
    [DLGS:2024:173 art. 7] «Salvo quanto diversamente disposto da singole leggi di riferimento, in caso di presentazione di una dichiarazione o di una denuncia entro trenta giorni dalla scadenza del relativo termine, la sanzione e' ridotta a un terzo.»
    [DLGS:2024:173 art. 47] «Se la dichiarazione e' presentata con un ritardo non superiore a trenta giorni, si applica la sanzione amministrativa del 45 per cento dell'ammontare dell'imposta liquidata o riliquidata dall'ufficio.» -/
theorem inheritance_return_worse_than_general_rule (t : Nat) (h : 0 < t) : t * 120 / 3 < t * 45 := by omega

/-! ## Several violations -/

/-- What the violations of a series have in common. -/
structure Series where
  severalTaxes : Bool
  severalPeriods : Bool

def gravest (penalties : List Nat) : Nat := penalties.foldr max 0

/-- Least single penalty for a series, in fortieths of a cent.
    [DLGS:2024:173 art. 13] «E' punito con la sanzione che dovrebbe infliggersi per la violazione piu' grave, aumentata da un quarto al doppio» «sulla sanzione piu' grave incrementata di un quinto» «sulla sanzione piu' grave incrementata dalla meta' al triplo»
    «non puo' essere comunque superiore a quella risultante dal cumulo delle sanzioni previste per le singole violazioni»
    Reading adopted: "from a quarter to double" means a factor from 1.25 to 2, "from half to triple" one
    from 1.5 to 3. Payments and undue offsets are outside the rule and simply add up. The tax of the State, the
    customs duties and the taxes of each other body are taken apart (comma 9); so are the single taxes and
    periods if the case ends by agreement, conciliation or voluntary correction:
    [DLGS:2024:173 art. 13] «Nei casi di accertamento con adesione, di conciliazione giudiziale o di ravvedimento, in deroga ai commi 3 e 4, le disposizioni sulla determinazione di una sanzione unica si applicano separatamente per ciascun tributo, per ciascun periodo d'imposta» -/
def leastSingle (s : Series) (penalties : List Nat) : Nat :=
  min (gravest penalties * (if s.severalTaxes then 6 else 5) * (if s.severalPeriods then 3 else 2) * 5)
    (40 * penalties.sum)

theorem never_above_the_sum (s : Series) (l : List Nat) : leastSingle s l ≤ 40 * l.sum := Nat.min_le_right _ _

/-- FINDING: with two violations that differ in tax and in period the single penalty is empty. Its least
    factor is 1.2 · 1.5 · 1.25 = 2.25, more than two penalties can ever add up to, so the cap always
    decides and the penalties are just summed. -/
theorem two_violations_gain_nothing (a b : Nat) : leastSingle ⟨true, true⟩ [a, b] = 40 * (a + b) := by
  simp only [leastSingle, gravest, List.foldr, List.sum_cons, List.sum_nil, ↓reduceIte]; omega

/-- From three equal violations on the rule helps, and every further one is free (at the least measure). -/
theorem from_three_on (p n : Nat) (h : 0 < p) :
    leastSingle ⟨true, true⟩ (List.replicate n p) < 40 * (List.replicate n p).sum ↔ 3 ≤ n := by
  have hs : (List.replicate n p).sum = n * p := by simp
  have hg : ∀ m, gravest (List.replicate (m + 1) p) = p := by
    intro m
    induction m with
    | zero => simp [gravest]
    | succ m ih => rw [List.replicate_succ]; unfold gravest at *; rw [List.foldr_cons, ih]; exact Nat.max_self p
  rcases n with _ | _ | _ | n
  · simp [leastSingle]
  · have := hg 0; simp only [leastSingle, this, hs, ↓reduceIte]; omega
  · have := hg 1; simp only [leastSingle, this, hs, ↓reduceIte]; omega
  · have := hg (n + 2)
    have e : (n + 1 + 1 + 1) * p = n * p + 3 * p := by rw [show n + 1 + 1 + 1 = n + 3 by omega, Nat.add_mul]
    simp only [leastSingle, this, hs, ↓reduceIte, e]; omega

/-! ## Offences -/

/-- Facts of an income tax or VAT return, for one of the taxes. -/
structure ReturnFacts where
  evaded : Nat
  /-- Income and receipts left out, with false costs. -/
  hidden : Nat
  declared : Nat

/-- False return without fraud; intent is presupposed.
    [DLGS:2024:173 art. 76] «a) l'imposta evasa e' superiore, con riferimento a taluna delle singole imposte, a euro 100.000; b) l'ammontare complessivo degli elementi attivi sottratti all'imposizione, anche mediante indicazione di elementi passivi inesistenti, e' superiore al 10 per cento dell'ammontare complessivo degli elementi attivi indicati in dichiarazione, o, comunque, e' superiore a euro 2 milioni» -/
def ReturnFacts.falseReturnOffence (f : ReturnFacts) : Prop :=
  euros 100000 < f.evaded ∧ (f.declared < 10 * f.hidden ∨ euros 2000000 < f.hidden)

/-- [DLGS:2024:173 art. 77] «quando l'imposta evasa e' superiore, con riferimento a taluna delle singole imposte, ad euro 50.000»
    «non si considera omessa la dichiarazione presentata entro novanta giorni dalla scadenza del termine» -/
def omittedReturnOffence (evaded : Nat) (daysLate : Option Nat) : Prop :=
  euros 50000 < evaded ∧ match daysLate with
    | some d => 90 < d
    | none => True

/-- FINDING: between 50,000 and 100,000 euro of evaded tax who files nothing to evade commits an offence and
    who files a false return without fraud does not. The omission is treated as graver than the lie. -/
theorem silence_worse_than_lie (f : ReturnFacts) (h : euros 50000 < f.evaded)
    (h' : f.evaded ≤ euros 100000) :
    omittedReturnOffence f.evaded none ∧ ¬ f.falseReturnOffence :=
  ⟨⟨h, trivial⟩, fun k => Nat.not_lt.2 h' k.1⟩

/-- The clause of two million matters only to those who have declared at least twenty. -/
theorem two_million_only_for_the_large (f : ReturnFacts) (h : f.falseReturnOffence)
    (small : 10 * f.hidden ≤ f.declared) : euros 20000000 < f.declared := by
  rcases h.2 with k | k
  · omega
  · have k' : (200000000 : Nat) < f.hidden := k
    show (2000000000 : Nat) < f.declared
    omega

/-- Yearly debts from a return that was filed, as they stand on 31 December of the year after the return.
    `runningPlan`: the debt is being paid by instalments; `lapsedPlan`: the benefit of instalments was lost.
    [DLGS:2024:173 art. 83] «per un ammontare superiore a euro 250.000 per ciascun periodo d'imposta, se il debito tributario non e' in corso di estinzione mediante rateazione»
    «In caso di decadenza dal beneficio della rateazione ai sensi dell'articolo 96 del testo unico in materia di versamenti e di riscossione, di cui al decreto legislativo 24 marzo 2025, n. 33, il colpevole e' punito se l'ammontare del debito residuo e' superiore a 75.000 euro.» -/
structure UnpaidVat where
  declaredDebt : Nat
  paid : Nat
  runningPlan : Bool
  lapsedPlan : Bool

/-- Two readings of the last sentence. After the lapse of a plan only the remaining debt counts, or, since the
    article speaks of the "guilty" person (*il colpevole*), the first threshold must have been passed too (`firstToo`). The text does not
    decide. -/
def UnpaidVat.offence (v : UnpaidVat) (firstToo : Bool) : Prop :=
  if v.lapsedPlan then euros 75000 < v.declaredDebt - v.paid ∧ (firstToo = true → euros 250000 < v.declaredDebt)
  else v.runningPlan = false ∧ euros 250000 < v.declaredDebt - v.paid

instance (v : UnpaidVat) (f : Bool) : Decidable (v.offence f) := by unfold UnpaidVat.offence; infer_instance

/-- FINDING: if only the remaining debt counts, trying to pay can create the offence. Who owes 250,000 euro and
    pays nothing, without asking for instalments, is not punished; who asks for them, pays 170,000 and then
    fails is. In the other reading neither is. -/
theorem trying_to_pay_can_be_punished :
    ¬ (⟨euros 250000, 0, false, false⟩ : UnpaidVat).offence false ∧
    (⟨euros 250000, euros 170000, false, true⟩ : UnpaidVat).offence false ∧
    ¬ (⟨euros 250000, euros 170000, false, true⟩ : UnpaidVat).offence true := by decide

/-- For every debt between the two thresholds the plan makes the difference in the first reading, and none in
    the second. -/
theorem plan_makes_the_difference (debt : Nat) (h : euros 75000 < debt) (h' : debt ≤ euros 250000) :
    ¬ (⟨debt, 0, false, false⟩ : UnpaidVat).offence false ∧ (⟨debt, 0, false, true⟩ : UnpaidVat).offence false ∧
    ¬ (⟨debt, 0, false, true⟩ : UnpaidVat).offence true :=
  ⟨by simpa [UnpaidVat.offence] using h', by simpa [UnpaidVat.offence] using h,
   by simp [UnpaidVat.offence]; intro _; exact h'⟩

/-- While the instalments are being paid there is no offence. -/
theorem running_plan_is_safe (debt paid : Nat) (f : Bool) :
    ¬ (⟨debt, paid, true, false⟩ : UnpaidVat).offence f := by simp [UnpaidVat.offence]

/-- Offsets with credits not due (first) and non-existent (second) in one year.
    [DLGS:2024:173 art. 84] «crediti non spettanti, per un importo annuo superiore a 50.000 euro» «crediti inesistenti per un importo annuo superiore ai 50.000 euro» -/
def undueOffsetOffence (notDue nonExistent : Nat) : Prop :=
  euros 50000 < notDue ∨ euros 50000 < nonExistent

/-- FINDING: the two kinds of credit have separate thresholds that are not added up. 50,000 euro of each,
    100,000 in all, are no offence, while 50,000.01 of the lighter kind alone are.
    Reading adopted: each paragraph is a threshold of its own. -/
theorem thresholds_not_added :
    ¬ undueOffsetOffence (euros 50000) (euros 50000) ∧ undueOffsetOffence (euros 50000 + 1) 0 :=
  ⟨fun k => k.elim (Nat.lt_irrefl _) (Nat.lt_irrefl _), Or.inl (Nat.lt_succ_self _)⟩

/-- Least and greatest prison term in months for a return that uses invoices for operations that did not take place.
    [DLGS:2024:173 art. 74] «E' punito con la reclusione da quattro a otto anni» «Se l'ammontare degli elementi passivi fittizi e' inferiore a euro 100.000, si applica la reclusione da un anno e sei mesi a sei anni.»
    There is no threshold below which false invoices are free. -/
def falseInvoiceMonths (fictitiousCosts : Nat) : Nat × Nat :=
  if fictitiousCosts < euros 100000 then (18, 72) else (48, 96)

theorem falseInvoiceMonths_mono {a b : Nat} (h : a ≤ b) :
    (falseInvoiceMonths a).1 ≤ (falseInvoiceMonths b).1 ∧
    (falseInvoiceMonths a).2 ≤ (falseInvoiceMonths b).2 := by
  unfold falseInvoiceMonths
  by_cases ha : a < euros 100000 <;> by_cases hb : b < euros 100000 <;> simp [ha, hb]
  exact absurd (Nat.lt_of_le_of_lt h hb) ha

end ItalianLaw.Tax.Penalties
