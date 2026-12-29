import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Tax.Codes

/-!
# Corporate income tax (IRES)

D.Lgs. 117/2026, artt. 86, 93, 96, 98, 105, 302. The old artt. 77, 84, 87, 89, 96 D.P.R. 917/1986 have the
same figures for periods under the old code. The threshold of participation that L. 199/2025 had put on
the exemption of dividends and gains (art. 1, commi 51 to 55) was repealed by D.L. 38/2026 with effect from
1 January 2026, so it shows in neither code.

Amounts are cents; percentages are rounded down to the cent.
Not modelled: group taxation, transparency, dividends and gains from privileged regimes, losses of companies
with exempt income (art. 93, comma 1).

LEFT OUT DLGS:2026:117 105: commi 8 to 11, no limit for interest on loans for long-term public infrastructure projects; comma 12, intermediaries and insurers, is `intermediaryShare` and `insurerShare`
-/

namespace ItalianLaw.Tax.CorporateTax

open ItalianLaw.Core

/-! ## Rate -/

inductive Company where
  | ordinary
  /-- *Intermediario finanziario*, other than fund managers and investment firms; the Bank of Italy. -/
  | financial
  /-- Shell company (*società di comodo*). -/
  | shell
  deriving DecidableEq, Repr

/-- Rate in basis points.
    [DLGS:2026:117 art. 86] «L'imposta e' commisurata al reddito complessivo netto con l'aliquota del 24 per cento.»
    «addizionale di 3,5 punti percentuali»
    [DLGS:2026:117 art. 302] «maggiorazione di 10,5 punti percentuali» -/
def Company.rate : Company → BasisPoints
  | .ordinary => 2400
  | .financial => 2400 + 350
  | .shell => 2400 + 1050

def tax (c : Company) (taxable : Nat) : Nat := applyBpsFloor taxable c.rate

/-- The tax is flat, so a company never loses by earning more. -/
theorem no_cliff (c : Company) {x y : Nat} (h : x ≤ y) : x - tax c x ≤ y - tax c y := by
  cases c <;> simp only [tax, Company.rate, applyBpsFloor] <;> omega

/-! ## Losses carried forward -/

/-- How much of the losses is set off against the taxable income of one period.
    [DLGS:2026:117 art. 93] «puo' essere computata in diminuzione del reddito dei periodi d'imposta successivi in misura non superiore all'80 per cento del reddito imponibile di ciascuno di essi e per l'intero importo che trova capienza in tale ammontare» -/
def ordinaryUsed (income losses : Nat) : Nat := min losses (applyBpsFloor income 8000)

/-- Losses of the first three periods of a new activity.
    [DLGS:2026:117 art. 93] «entro il limite del reddito imponibile di ciascuno di essi e per l'intero importo che trova capienza nel reddito imponibile di ciascuno di essi a condizione che si riferiscano a una nuova attivita' produttiva»
    Reading adopted: ordinary losses are used first, up to 80 per cent, then the early ones up to the whole
    income. This order is the best for the taxpayer; the article is silent on it. -/
def earlyUsed (income ordinary early : Nat) : Nat := min early (income - ordinaryUsed income ordinary)

/-- What remains of the ordinary losses after the incomes of successive periods. -/
def lossesAfter : List Nat → Nat → Nat
  | [], losses => losses
  | income :: rest, losses => lossesAfter rest (losses - ordinaryUsed income losses)

/-- Total set off over successive periods. -/
def totalUsed : List Nat → Nat → Nat
  | [], _ => 0
  | income :: rest, losses =>
      ordinaryUsed income losses + totalUsed rest (losses - ordinaryUsed income losses)

/-- Conservation: every cent of loss is either used or still there. There is no time limit, so a loss is
    never lost by waiting. -/
theorem losses_conserved (incomes : List Nat) (losses : Nat) :
    totalUsed incomes losses + lossesAfter incomes losses = losses := by
  induction incomes generalizing losses with
  | nil => simp [totalUsed, lossesAfter]
  | cons i rest ih =>
      have := ih (losses - ordinaryUsed i losses)
      have h : ordinaryUsed i losses ≤ losses := Nat.min_le_left _ _
      simp only [totalUsed, lossesAfter]; omega

/-- However large the losses, at least a fifth of the income of an ordinary period is taxed. -/
theorem fifth_always_taxed (income losses : Nat) : income ≤ 5 * (income - ordinaryUsed income losses) := by
  have : ordinaryUsed income losses ≤ applyBpsFloor income 8000 := Nat.min_le_right _ _
  unfold applyBpsFloor at this; omega

/-- So the limit on losses is a minimum tax in disguise: 4.8 per cent of the income (here in tens of euro). -/
theorem minimum_tax (k losses : Nat) :
    48 * k ≤ tax .ordinary (1000 * k - ordinaryUsed (1000 * k) losses) := by
  have := fifth_always_taxed (1000 * k) losses
  simp only [tax, Company.rate, applyBpsFloor]; omega

/-- Early losses can wipe out the income altogether. -/
theorem early_losses_can_cancel (income ordinary early : Nat) (h : income ≤ early) :
    ordinaryUsed income ordinary + earlyUsed income ordinary early = income := by
  have : ordinaryUsed income ordinary ≤ applyBpsFloor income 8000 := Nat.min_le_right _ _
  have h2 := applyBpsFloor_le_self income (bps := 8000) (by decide)
  unfold earlyUsed; omega

/-- The same two results in another order are taxed otherwise. After a loss a profit of the same size is
    taxed on a fifth; if the profit comes first it is taxed in full, for losses are not carried back. -/
theorem order_matters (k : Nat) :
    5000 * k - ordinaryUsed (5000 * k) (5000 * k) = 1000 * k ∧
    5000 * k - ordinaryUsed (5000 * k) 0 = 5000 * k := by
  unfold ordinaryUsed applyBpsFloor; omega

/-- Facts on a sale of the company with losses.
    The change counts in the period of the transfer, the two before and the two after; the `losses` are those at
    the end of the period before the transfer, or of the same period if the transfer falls in its second half.
    [DLGS:2026:117 art. 93] «Le disposizioni del comma 1 non si applicano se le partecipazioni complessivamente rappresentanti la maggioranza dei diritti di voto nell'assemblea ordinaria del soggetto che riporta le perdite vengono trasferite o comunque acquisite da terzi, anche a titolo temporaneo, e, inoltre, viene modificata l'attivita' principale»
    `cap` is the limit of comma 5: the sworn value of the net worth less twice the contributions of the last 24
    months, or without a sworn report the book value without these contributions. -/
structure ControlChange where
  majorityTransferred : Bool
  activityChanged : Finding
  revenue : Nat
  labourCost : Nat
  averageRevenue : Nat
  averageLabourCost : Nat
  cap : Nat

/-- The vitality test, for revenue and for labour cost.
    [DLGS:2026:117 art. 93] «Le disposizioni di cui al comma 3 non si applicano qualora dal conto economico»
    «superiore al 40 per cento di quello risultante dalla media degli ultimi due esercizi anteriori» -/
def ControlChange.vital (c : ControlChange) : Bool :=
  decide (40 * c.averageRevenue < 100 * c.revenue) && decide (40 * c.averageLabourCost < 100 * c.labourCost)

/-- Losses that survive; `none` while the change of activity is not assessed. -/
def ControlChange.surviving (c : ControlChange) (losses : Nat) : Option Nat :=
  if c.majorityTransferred then
    match c.activityChanged with
    | .established => some (if c.vital then min losses c.cap else 0)
    | .denied => some losses
    | .unassessed => none
  else some losses

/-- A sale alone never touches the losses; it takes a change of activity too. -/
theorem sale_alone_keeps_losses (c : ControlChange) (losses : Nat) (h : c.activityChanged = .denied) :
    c.surviving losses = some losses := by
  unfold ControlChange.surviving; split <;> simp [h]

/-- FINDING: comma 3 switches off the provisions of comma 1 only. The losses of the first three periods are
    set off under comma 2, which borrows from comma 1 nothing but the manner of use. By the letter they
    outlive the sale of a company that has changed its activity. `alsoEarly` is the other reading; for it speaks
    that comma 3 goes on to limit "the losses" at the end of the period without a distinction. -/
def ControlChange.survivingEarly (c : ControlChange) (alsoEarly : Bool) (early : Nat) : Option Nat :=
  if alsoEarly then c.surviving early else some early

theorem readings_on_early_losses_differ (c : ControlChange) (early : Nat) (h : 0 < early)
    (s : c.majorityTransferred = true) (a : c.activityChanged = .established) (v : c.vital = false) :
    c.survivingEarly false early = some early ∧ c.survivingEarly true early = some 0 ∧
    c.survivingEarly false early ≠ c.survivingEarly true early := by
  simp [ControlChange.survivingEarly, ControlChange.surviving, s, a, v]; omega

/-! ## Dividends and exempt gains -/

/-- Part of a dividend that is taxable in the hands of a company.
    [DLGS:2026:117 art. 98] «esclusi dalla formazione del reddito della societa' o dell'ente ricevente per il 95 per cento del loro ammontare»
    `heldForTrading`: comma 3, by a company with international accounting standards.
    [DLGS:2026:117 art. 98] «In deroga al comma 2, per i soggetti che redigono il bilancio in base ai principi contabili internazionali»
    «detenuti per la negoziazione concorrono per il loro intero ammontare alla formazione del reddito» -/
def taxableDividend (d : Nat) (heldForTrading : Bool) : Nat :=
  if heldForTrading then d else d - applyBpsFloor d 9500

/-- Conditions of the participation exemption. The finding on the regime covers the time since the first
    period of possession, or the last five periods if the shares were held longer and go to an outsider; the one
    on the business the time since the start of the third period before the sale (comma 3). For a holding
    company both look at the companies below it (comma 6).
    [DLGS:2026:117 art. 96] «ininterrotto possesso dal primo giorno del dodicesimo mese precedente quello dell'avvenuta cessione»
    «classificazione nella categoria delle immobilizzazioni finanziarie nel primo bilancio chiuso durante il periodo di possesso»
    Comma 5 excuses listed companies, and public offers for sale, from the condition of a commercial business. -/
structure Participation where
  /-- Of the shares sold; those acquired last count as sold first. -/
  acquired : Date
  sold : Date
  classifiedAsFixedAsset : Bool
  notPrivilegedRegime : Finding
  commercialBusiness : Finding
  /-- Shares traded on a regulated market, or sold by a public offer. -/
  listed : Bool

/-- First day of the twelfth month before that of the sale. -/
def holdingMustStartBy (sold : Date) : Date := ⟨sold.year - 1, sold.month, 1⟩

def Participation.exempt (p : Participation) : Bool :=
  decide (p.acquired ≤ holdingMustStartBy p.sold) && p.classifiedAsFixedAsset &&
    p.notPrivilegedRegime == .established && (p.listed || p.commercialBusiness == .established)

/-- [DLGS:2026:117 art. 96] «in quanto esenti nella misura del 95 per cento» -/
def taxableGain (p : Participation) (gain : Nat) : Nat :=
  if p.exempt then gain - applyBpsFloor gain 9500 else gain

/-- The holding period is counted in whole months: bought on 1 March 2026 the shares can be sold on 1 March
    2027, bought a day later only from 1 April 2027. -/
theorem holding_period_in_whole_months :
    let p (acquired sold : Date) : Participation := ⟨acquired, sold, true, .established, .established, false⟩
    (p ⟨2026, 3, 1⟩ ⟨2027, 3, 1⟩).exempt = true ∧ (p ⟨2026, 3, 2⟩ ⟨2027, 3, 31⟩).exempt = false ∧
    (p ⟨2026, 3, 2⟩ ⟨2027, 4, 1⟩).exempt = true := by decide

/-- An open question about the business is never read as fulfilled. -/
theorem unassessed_is_not_exempt (p : Participation) (h : p.commercialBusiness = .unassessed)
    (l : p.listed = false) : p.exempt = false := by simp [Participation.exempt, h, l]

/-- A company with an exempt participation is taxed alike if it takes the profits as a dividend or sells
    the shares for the same amount. -/
theorem dividend_or_gain (p : Participation) (x : Nat) (h : p.exempt = true) :
    taxableDividend x false = taxableGain p x := by simp [taxableDividend, taxableGain, h]

/-- The effective rate on a dividend is 1.2 per cent (amounts in tens of euro). -/
theorem dividend_rate (k : Nat) : tax .ordinary (taxableDividend (1000 * k) false) = 12 * k := by
  simp only [tax, Company.rate, taxableDividend, applyBpsFloor, Bool.false_eq_true, ↓reduceIte]; omega

/-- A chain of holding companies, each passing on all that it keeps after tax. -/
def throughChain : Nat → Nat → Nat
  | 0, d => d
  | n + 1, d => throughChain n (d - tax .ordinary (taxableDividend d false))

private theorem throughChain_mono (n : Nat) : ∀ {a b : Nat}, a ≤ b → throughChain n a ≤ throughChain n b := by
  induction n with
  | zero => intro a b h; exact h
  | succ n ih =>
      intro a b h
      refine ih ?_
      simp only [tax, Company.rate, taxableDividend, applyBpsFloor, Bool.false_eq_true, ↓reduceIte]; omega

/-- The exclusion is of 95 and not of 100 per cent, so every layer of a group costs something. -/
theorem each_layer_costs (n d : Nat) : throughChain (n + 1) d ≤ throughChain n d :=
  throughChain_mono n (Nat.sub_le _ _)

/-! ## Interest -/

/-- One tax period of a company that is no financial intermediary or insurer. `margin` is the *risultato
    operativo lordo* of the core business. -/
structure InterestYear where
  payable : Nat
  receivable : Nat
  margin : Nat

/-- What is carried into a period. `quotas` are the unused 30 per cent shares of the margins of earlier
    periods, the oldest first. -/
structure Carry where
  interest : Nat := 0
  receivable : Nat := 0
  quotas : List Nat := []
  deriving DecidableEq, Repr

/-- [DLGS:2026:117 art. 105] «il 30 per cento del risultato operativo lordo della gestione caratteristica del periodo d'imposta» -/
def quota (y : InterestYear) : Nat := applyBpsFloor y.margin 3000

/-- Interest of the period deductible under commi 1 and 2.
    [DLGS:2026:117 art. 105] «a) degli interessi attivi e proventi finanziari assimilati di competenza del periodo d'imposta; b) degli interessi attivi e proventi finanziari assimilati riportati da periodi d'imposta precedenti»
    «e' deducibile nel limite dell'ammontare risultante dalla somma tra il 30 per cento del risultato operativo lordo della gestione caratteristica del periodo d'imposta e il 30 per cento del risultato operativo lordo della gestione caratteristica riportato da periodi d'imposta precedenti» -/
def deductible (c : Carry) (y : InterestYear) : Nat :=
  min y.payable (y.receivable + c.receivable + (quota y + c.quotas.sum))

/-- Interest of earlier periods deducted now, under comma 5.
    [DLGS:2026:117 art. 105] «sono dedotti dal reddito dei successivi periodi d'imposta, per un ammontare pari all'eventuale differenza positiva tra: a) la somma degli interessi attivi e dei proventi finanziari assimilati di competenza del periodo d'imposta e del 30 per cento del risultato operativo lordo della gestione caratteristica; b) gli interessi passivi e gli oneri finanziari assimilati di competenza del periodo d'imposta» -/
def recovered (c : Carry) (y : InterestYear) : Nat :=
  min c.interest (y.receivable + quota y - y.payable)

/-- [DLGS:2026:117 art. 105] «sia superiore alla somma tra gli interessi passivi e gli oneri finanziari assimilati di competenza e gli interessi passivi e gli oneri finanziari assimilati riportati da periodi d'imposta precedenti» -/
def newReceivable (c : Carry) (y : InterestYear) : Nat := y.receivable - (y.payable + c.interest)

/-- [DLGS:2026:117 art. 105] «sia superiore alla somma tra l'eccedenza di cui al comma 2 e l'importo degli interessi passivi e degli oneri finanziari assimilati riportati da periodi d'imposta precedenti» -/
def newQuota (c : Carry) (y : InterestYear) : Nat :=
  quota y - ((y.payable - (y.receivable + c.receivable)) + c.interest)

/-- Quotas left after use. [DLGS:2026:117 art. 105] «a partire da quello relativo al periodo d'imposta meno recente» -/
def consume : List Nat → Nat → List Nat
  | [], _ => []
  | q :: rest, need => (q - need) :: consume rest (need - q)

/-- What goes into the next period. Interest is kept without limit of time, quotas for five periods.
    [DLGS:2026:117 art. 105] «puo' essere portata a incremento del risultato operativo lordo dei successivi cinque periodi d'imposta» -/
def next (c : Carry) (y : InterestYear) : Carry where
  interest := c.interest - recovered c y + (y.payable - deductible c y)
  receivable := c.receivable - (y.payable - y.receivable) + newReceivable c y
  quotas :=
    let all := consume c.quotas (y.payable - (y.receivable + c.receivable) - quota y) ++ [newQuota c y]
    all.drop (all.length - 5)

/-- No interest is lost: it is deducted now, or carried forward. -/
theorem interest_conserved (c : Carry) (y : InterestYear) :
    deductible c y + recovered c y + (next c y).interest = y.payable + c.interest := by
  have h1 : deductible c y ≤ y.payable := Nat.min_le_left _ _
  have h2 : recovered c y ≤ c.interest := Nat.min_le_left _ _
  simp only [next]; omega

theorem consume_sum (l : List Nat) (need : Nat) : (consume l need).sum = l.sum - need := by
  induction l generalizing need with
  | nil => simp [consume]
  | cons q rest ih => simp only [consume, List.sum_cons, ih]; omega

private theorem sum_drop_le (l : List Nat) (n : Nat) : (l.drop n).sum ≤ l.sum := by
  induction l generalizing n with
  | nil => simp
  | cons q rest ih =>
      cases n with
      | zero => simp
      | succ n => have := ih n; simp only [List.drop_succ_cons, List.sum_cons]; omega

/-- Old interest and old capacity do not coexist. -/
def Carry.Consistent (c : Carry) : Prop := 0 < c.interest → c.receivable = 0 ∧ c.quotas.sum = 0

/-- Comma 5 measures the room for old interest without the receivable interest and the quotas carried
    forward, which comma 2 does count for new interest. This looks like a gap and is none: starting from
    nothing, no sequence of periods leads to old interest together with old capacity. -/
theorem next_consistent (c : Carry) (y : InterestYear) (h : c.Consistent) : (next c y).Consistent := by
  intro hp
  have hd := sum_drop_le (consume c.quotas (y.payable - (y.receivable + c.receivable) - quota y) ++
    [newQuota c y]) ((consume c.quotas (y.payable - (y.receivable + c.receivable) - quota y) ++
    [newQuota c y]).length - 5)
  simp only [List.sum_append, consume_sum, List.sum_cons, List.sum_nil] at hd
  simp only [next, recovered, deductible, newReceivable, newQuota] at *
  unfold Carry.Consistent at h
  generalize quota y = q at *
  generalize c.quotas.sum = s at *
  rcases Nat.eq_zero_or_pos c.interest with z | z
  · constructor <;> omega
  · have ⟨h1, h2⟩ := h z
    constructor <;> omega

theorem always_consistent (years : List InterestYear) : (years.foldl next {}).Consistent := by
  have : ∀ c : Carry, c.Consistent → (years.foldl next c).Consistent := by
    induction years with
    | nil => intro c h; exact h
    | cons y rest ih => intro c h; exact ih _ (next_consistent c y h)
  exact this _ (by intro h; exact absurd h (by decide))

/-- Quotas live five periods at most, while interest and losses live for ever. -/
theorem at_most_five_quotas (c : Carry) (y : InterestYear) : (next c y).quotas.length ≤ 5 := by
  simp only [next, List.length_drop]; omega

/-- Deductible share of the interest of a financial intermediary, by the year of a calendar-year period.
    [DLGS:2026:117 art. 105] «a) del 96 per cento del loro ammontare per il periodo d'imposta successivo a quello in corso al 31 dicembre 2025; b) del 97 per cento del loro ammontare per il periodo d'imposta successivo a quello in corso al 31 dicembre 2026; c) del 98 per cento del loro ammontare per il periodo d'imposta successivo a quello in corso al 31 dicembre 2027; d) del 99 per cento del loro ammontare per il periodo d'imposta successivo a quello in corso al 31 dicembre 2028»
    `none` before 2026, which this scale does not cover. Reading adopted: from 2030, for which it names no
    limit, all is deductible. -/
def intermediaryShare (year : Nat) : Option BasisPoints :=
  if year < 2026 then none
  else some (min 10000 (9600 + 100 * (year - 2026)))

/-- [DLGS:2026:117 art. 105] «sono deducibili nei limiti del 96 per cento del loro ammontare» -/
def insurerShare : BasisPoints := 9600

/-- Banks and insurers are level in 2026 only; from then on insurers and fund managers stay behind. -/
theorem insurers_stay_behind (year s : Nat) (h : intermediaryShare year = some s) :
    insurerShare ≤ s ∧ (insurerShare = s ↔ year = 2026) := by
  unfold intermediaryShare at h
  split at h
  · cases h
  · injection h with h
    have h' : (min 10000 (9600 + 100 * (year - 2026)) : Nat) = s := h
    show (9600 : Nat) ≤ s ∧ ((9600 : Nat) = s ↔ year = 2026)
    omega

end ItalianLaw.Tax.CorporateTax
