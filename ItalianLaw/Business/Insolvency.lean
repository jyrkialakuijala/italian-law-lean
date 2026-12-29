import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Business.Months

/-!
# Crisis and insolvency of enterprises

Who is subject to judicial liquidation, the alerts of public creditors, the suspect periods of the
clawback actions, the order of distribution, the vote and the confirmation of a composition with
creditors, and the discharge of the debtor. *Codice della crisi d'impresa e dell'insolvenza*
(D.Lgs. 14/2019), artt. 2, 25-novies, 49, 84, 109, 112, 121, 163–170, 221–222, 278–282.

LEFT OUT DLGS:2019:14 2: cited only for the minor enterprise; the decree that may update its limits, groups and the other definitions are missing
LEFT OUT DLGS:2019:14 25-novies: the alert of INAIL, the times for sending the alerts and the debts to which they apply are missing
LEFT OUT DLGS:2019:14 49: cited only for the least amount of overdue debts, which may be updated by decree
LEFT OUT DLGS:2019:14 163: the gifts excepted are an input (`exempt`)
LEFT OUT DLGS:2019:14 166: the exemptions of paragraph 3, and those of paragraph 4 for credit on pledge, land credit and special laws, are an input (`exempt`)
LEFT OUT DLGS:2019:14 222: how preferential debts are ascertained and paid early; the costs charged to the goods sold (art. 223) are taken as already deducted
LEFT OUT DLGS:2019:14 84: cited only for the outside contribution; the level of a judicial liquidation as least satisfaction, external resources free of the order of priority, and wages are missing
LEFT OUT DLGS:2019:14 109: competing proposals, creditors excluded from the vote and secured creditors are missing
LEFT OUT DLGS:2019:14 112: the other checks of the court, the request of the debtor, wages (art. 84, paragraph 7) and the objection of a single creditor are missing
LEFT OUT DLGS:2019:14 278: debts excluded from the discharge, members of companies, and the unaffected rights against co-debtors and sureties are missing
LEFT OUT DLGS:2019:14 279: the further conditions of art. 282, paragraph 2, for a controlled liquidation are missing
LEFT OUT DLGS:2019:14 280: the crimes and the rehabilitation are part of the input `convicted`
-/

namespace ItalianLaw.Business.Insolvency

open ItalianLaw.Core

/-! ## Who can be liquidated -/

/-- Figures of an enterprise; `assets` and `revenue` of the last three years, or of all years if it is
    younger. -/
structure Figures where
  assets : List NatCents
  revenue : List NatCents
  debts : NatCents

/-- [DLGS:2019:14 art. 2] «un attivo patrimoniale di ammontare complessivo annuo non superiore ad euro
    trecentomila nei tre esercizi antecedenti», «ricavi, in qualunque modo essi risultino, per un
    ammontare complessivo annuo non superiore ad euro duecentomila nei tre esercizi antecedenti», «un
    ammontare di debiti anche non scaduti non superiore ad euro cinquecentomila». Reading adopted: the
    limit holds in each of the years, not on average. -/
def Figures.minor (f : Figures) : Prop :=
  (∀ a ∈ f.assets, a ≤ euros 300000) ∧ (∀ r ∈ f.revenue, r ≤ euros 200000) ∧ f.debts ≤ euros 500000

instance (f : Figures) : Decidable f.minor := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

structure Debtor where
  /-- A commercial entrepreneur. Innovative start-ups, which art. 2 counts among the debtors in over-indebtedness, are
      not modelled. -/
  commercial : Bool
  figures : Figures
  /-- The debtor has proved the figures to the court. -/
  figuresProved : Bool
  insolvent : Finding
  overdue : NatCents

/-- [DLGS:2019:14 art. 121] «si applicano agli imprenditori commerciali che non dimostrino il possesso
    congiunto dei requisiti di cui all'articolo 2, comma 1, lettera d), e che siano in stato di
    insolvenza»
    [DLGS:2019:14 art. 49] «Non si fa luogo all'apertura della liquidazione giudiziale se l'ammontare dei
    debiti scaduti e non pagati risultanti dagli atti dell'istruttoria e' complessivamente inferiore a
    euro trentamila.» -/
def Debtor.liquidationOpens (d : Debtor) : Prop :=
  d.commercial = true ∧ ¬ (d.figures.minor ∧ d.figuresProved = true) ∧
    d.insolvent = .established ∧ euros 30000 ≤ d.overdue

/-- The burden is on the debtor: an enterprise that is in fact minor, but does not prove it, is
    liquidated like any other. -/
theorem silence_costs_exemption (d : Debtor) (hc : d.commercial = true) (hi : d.insolvent = .established)
    (ho : euros 30000 ≤ d.overdue) (hp : d.figuresProved = false) : d.liquidationOpens :=
  ⟨hc, by simp [hp], hi, ho⟩

/-- One figure above its limit in one year is enough to lose the status, and a year added to the record
    or a higher debt never gives it back. -/
theorem minor_antitone (f : Figures) (assets revenue : List NatCents) (more : NatCents)
    (h : Figures.minor ⟨assets ++ f.assets, revenue ++ f.revenue, f.debts + more⟩) : f.minor := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun a m => h1 a (List.mem_append_right _ m), fun a m => h2 a (List.mem_append_right _ m),
    Nat.le_trans (Nat.le_add_right _ _) h3⟩

/-! ## Alerts of the public creditors -/

/-- [DLGS:2019:14 art. 25-novies] «il ritardo di oltre novanta giorni nel versamento di contributi
    previdenziali di ammontare superiore: 1) per le imprese con lavoratori subordinati e parasubordinati,
    al 30 per cento di quelli dovuti nell'anno precedente e all'importo di euro 15.000; 2) per le imprese
    senza lavoratori subordinati e parasubordinati, all'importo di euro 5.000». -/
def alertINPS (withWorkers : Bool) (delayDays : Nat) (unpaid duePreviousYear : NatCents) : Prop :=
  90 < delayDays ∧
    if withWorkers then 3 * duePreviousYear < 10 * unpaid ∧ euros 15000 < unpaid else euros 5000 < unpaid

/-- [DLGS:2019:14 art. 25-novies] «di importo superiore a euro 5.000 e, comunque, non inferiore al 10 per
    cento dell'ammontare del volume d'affari risultante dalla dichiarazione relativa all'anno d'imposta
    precedente; la segnalazione e' in ogni caso inviata se il debito e' superiore all'importo di euro
    20.000» -/
def alertVAT (unpaid turnover : NatCents) : Prop :=
  (euros 5000 < unpaid ∧ turnover ≤ 10 * unpaid) ∨ euros 20000 < unpaid

inductive Form where
  | individual | partnership | otherCompany
  deriving DecidableEq, Repr

/-- [DLGS:2019:14 art. 25-novies] «superiori, per le imprese individuali, all'importo di euro 100.000, per
    le societa' di persone, all'importo di euro 200.000 e, per le altre societa', all'importo di euro
    500.000» -/
def Form.collectionThreshold : Form → NatCents
  | .individual => euros 100000
  | .partnership => euros 200000
  | .otherCompany => euros 500000

def alertCollector (f : Form) (overdueDays : Nat) (credits : NatCents) : Prop :=
  90 < overdueDays ∧ f.collectionThreshold < credits

instance (w : Bool) (d : Nat) (u p : NatCents) : Decidable (alertINPS w d u p) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (u t : NatCents) : Decidable (alertVAT u t) := inferInstanceAs (Decidable (_ ∨ _))

/-- A larger unpaid debt never silences an alert. -/
theorem alerts_monotone (w : Bool) (d : Nat) (u u' p t : NatCents) (h : u ≤ u') :
    (alertINPS w d u p → alertINPS w d u' p) ∧ (alertVAT u t → alertVAT u' t) := by
  simp only [alertINPS, alertVAT, NatCents] at *
  cases w <;> simp <;> omega

/-- Above a turnover of 200 000 euros the relative test for VAT is idle: only the fixed limit of
    20 000 euros counts. -/
theorem vat_relative_test_idle (u t : NatCents) (h : euros 200000 < t) :
    alertVAT u t ↔ euros 20000 < u := by
  simp only [alertVAT, euros, NatCents] at *; omega

/-- Between 5 000 and 15 000 euros of unpaid contributions the alert reaches only those who have no
    workers: hiring one worker ends it. -/
theorem first_worker_ends_alert (delay : Nat) (u p : NatCents) (hd : 90 < delay)
    (h1 : euros 5000 < u) (h2 : u ≤ euros 15000) : alertINPS false delay u p ∧ ¬ alertINPS true delay u p := by
  simp only [alertINPS, euros, NatCents] at *; simp; omega

/-! ## Suspect periods -/

inductive Act where
  | gratuitous               -- art. 163
  | paymentNotYetDue         -- art. 164, paragraph 1
  | shareholderLoanRepaid    -- art. 164, paragraph 2
  | unbalanced               -- art. 166, paragraph 1, letter a
  | abnormalPayment          -- letter b
  | securityForDebtNotDue    -- letter c
  | securityForOverdueDebt   -- letter d
  | ordinary                 -- art. 166, paragraph 2: payments of due debts, other acts for value
  deriving DecidableEq, Repr

/-- [DLGS:2019:14 art. 163] «o nei due anni anteriori»
    [DLGS:2019:14 art. 164] «o nei due anni anteriori», «o nell'anno anteriore»
    [DLGS:2019:14 art. 166] «o nell'anno anteriore», «o nei sei mesi anteriori per debiti scaduti», «o nei
    sei mesi anteriori» -/
def Act.suspectMonths : Act → Nat
  | .gratuitous | .paymentNotYetDue => 24
  | .shareholderLoanRepaid | .unbalanced | .abnormalPayment | .securityForDebtNotDue => 12
  | .securityForOverdueDebt | .ordinary => 6

/-- [DLGS:2019:14 art. 166] «le prestazioni eseguite o le obbligazioni assunte dal debitore sorpassano di
    oltre un quarto cio' che a lui e' stato dato o promesso» -/
def isUnbalanced (byDebtor toDebtor : NatCents) : Prop := 5 * toDebtor < 4 * byDebtor

/-- What the knowledge of the insolvency matters, and who must prove it.
    [DLGS:2019:14 art. 163] «Sono privi di effetto rispetto ai creditori»
    [DLGS:2019:14 art. 166] «Sono revocati, salvo che l'altra parte provi che non conosceva lo stato
    d'insolvenza del debitore» and «Sono altresi' revocati, se il curatore prova che l'altra parte
    conosceva lo stato d'insolvenza del debitore» -/
inductive Knowledge where
  | irrelevant | presumed | toBeProved
  deriving DecidableEq, Repr

def Act.knowledge : Act → Knowledge
  | .gratuitous | .paymentNotYetDue | .shareholderLoanRepaid => .irrelevant
  | .ordinary => .toBeProved
  | _ => .presumed

/-- `knew`: whether the other party knew of the insolvency, as proved in court. -/
def Knowledge.satisfied (k : Knowledge) (knew : Finding) : Prop :=
  match k with
  | .irrelevant => True
  | .presumed => knew ≠ .denied
  | .toBeProved => knew = .established

/-- The act lies in the period before `reference`, the filing of the application that led to the
    liquidation, or after it. [DLGS:2019:14 art. 170] «Quando alla domanda di accesso a uno strumento di
    regolazione della crisi e dell'insolvenza […] segue l'apertura della liquidazione giudiziale, i
    termini […] decorrono dalla data di pubblicazione della predetta domanda di accesso.» Then
    `reference` is that date. -/
def inSuspectPeriod (a : Act) (done reference : Date) : Prop := reference ≤ done.addMonths a.suspectMonths

instance (a : Act) (d r : Date) : Decidable (inSuspectPeriod a d r) := inferInstanceAs (Decidable (_ ≤ _))

/-- `exempt` is an input. For the acts of art. 166 it stands for the cases of its paragraphs 3 and 4 and of art. 168; for a
    gift, for those of [DLGS:2019:14 art. 163] «esclusi i regali d'uso e gli atti compiuti in adempimento di un dovere
    morale o a scopo di pubblica utilita', in quanto la liberalita' sia proporzionata al patrimonio del donante». Art. 164
    has no exemption. Not modelled: acts between spouses, civil partners and cohabitants (art. 169), which have no fixed
    period, and separate estates (art. 167). -/
def ineffective (a : Act) (done reference : Date) (knew : Finding) (exempt : Bool) : Prop :=
  inSuspectPeriod a done reference ∧ a.knowledge.satisfied knew ∧
    (exempt = true → a = .paymentNotYetDue ∨ a = .shareholderLoanRepaid)

/-- An act caught by a shorter period is caught by every longer one, for every date. -/
theorem longer_period_catches_more (a b : Act) (done r : Date) (hd : Real done)
    (h : a.suspectMonths ≤ b.suspectMonths) (k : inSuspectPeriod a done r) : inSuspectPeriod b done r :=
  Date.le_trans k (addMonths_mono done hd h)

/-- The graver the act, the longer the period and the lighter the proof: if knowledge need not be
    proved, the period is at least as long as that of ordinary acts, and any ordinary act that can be
    revoked could be revoked under each of the other headings on the same facts. -/
theorem ordinary_is_the_mildest (a : Act) (done r : Date) (knew : Finding) (hd : Real done)
    (h : ineffective .ordinary done r knew false) : ineffective a done r knew false := by
  obtain ⟨h1, h2, _⟩ := h
  refine ⟨longer_period_catches_more .ordinary a done r hd (by cases a <;> decide) h1, ?_, by simp⟩
  have e : knew = .established := h2
  subst e
  cases a <;> simp [Act.knowledge, Knowledge.satisfied]

/-- Consecution of procedures: an earlier reference date never saves an act. -/
theorem consecution_catches_more (a : Act) (done r r' : Date) (h : r' ≤ r)
    (k : inSuspectPeriod a done r) : inSuspectPeriod a done r' := Date.le_trans h k

/-- [DLGS:2019:14 art. 170] «non possono essere promosse dal curatore decorsi tre anni dall'apertura della
    liquidazione giudiziale e comunque si prescrivono decorsi cinque anni dal compimento dell'atto»
    Only the second term is a limitation and moves past a holiday (`Core.civilExpiry`). Its interruption is not
    modelled. -/
def actionOpen (done opened today : Date) : Prop :=
  opened ≤ today ∧ today ≤ opened.addYears 3 ∧ today ≤ civilExpiry done (.years 5)

/-- For every act of the two years before the opening the limit of five years is idle: three years from
    the opening always end first, or on the same day. -/
theorem five_years_idle_near_opening (done opened today : Date) (hd : Real done) (ho : Real opened)
    (hm : Public.Modern (done.addYears 5)) (h : opened ≤ done.addMonths 24) : actionOpen done opened today ↔
      opened ≤ today ∧ today ≤ opened.addYears 3 := by
  refine ⟨fun k => ⟨k.1, k.2.1⟩, fun k => ⟨k.1, k.2, ?_⟩⟩
  refine Date.le_trans k.2 (Date.le_trans
    (addMonths_mono_start opened (done.addMonths 24) ho (real_addMonths done hd 24) h 36) ?_)
  have a : done.addYears 5 ≤ civilExpiry done (.years 5) :=
    (Public.rollForward_bounds (fun x => !x.isHolidayIT) 10 (done.addYears 5) hm).1
  exact Date.le_trans (addMonths_add_le done hd 24 36) a

/-- FINDING: art. 170 moves the suspect period back to the application for a composition, but the five
    years still run from the act. If the composition fails after a long time, an act stays inside the
    suspect period while the action against it is barred before the liquidator is appointed: a gift of
    January 2020, an application of December 2021, a liquidation opened in February 2025. -/
theorem suspect_but_barred :
    (∀ done opened today : Date, civilExpiry done (.years 5) < opened → ¬ actionOpen done opened today) ∧
    inSuspectPeriod .gratuitous ⟨2020, 1, 15⟩ ⟨2021, 12, 1⟩ ∧
    civilExpiry ⟨2020, 1, 15⟩ (.years 5) < ⟨2025, 2, 3⟩ := by
  refine ⟨?_, by decide, by decide⟩
  rintro d o t h ⟨h1, _, h3⟩
  have a : (civilExpiry d (.years 5)).toEpochDays < o.toEpochDays := h
  have b : o.toEpochDays ≤ t.toEpochDays := h1
  have c : t.toEpochDays ≤ (civilExpiry d (.years 5)).toEpochDays := h3
  omega

/-! ## Order of distribution -/

/-- Pays claims rank by rank out of `sum`. [DLGS:2019:14 art. 221] «Le somme ricavate dalla liquidazione
    dell'attivo sono erogate nel seguente ordine: a) per il pagamento dei crediti prededucibili; b) per il
    pagamento dei crediti ammessi con prelazione sulle cose vendute secondo l'ordine assegnato dalla
    legge; c) per il pagamento dei creditori chirografari» «d) per il pagamento dei crediti
    postergati». -/
def waterfall : Nat → List Nat → List Nat
  | _, [] => []
  | sum, c :: cs => min sum c :: waterfall (sum - c) cs

/-- Conservation: the ranks together receive the whole sum, or are paid in full. -/
theorem waterfall_sum (sum : Nat) (cs : List Nat) : (waterfall sum cs).sum = min sum cs.sum := by
  induction cs generalizing sum with
  | nil => simp [waterfall]
  | cons c cs ih => simp only [waterfall, List.sum_cons, ih]; omega

private theorem waterfall_zero (cs : List Nat) : ∀ x ∈ waterfall 0 cs, x = 0 := by
  induction cs with
  | nil => simp [waterfall]
  | cons c cs ih => 
    intro x hx
    simp only [waterfall, Nat.zero_min, Nat.zero_sub, List.mem_cons] at hx
    rcases hx with e | hx
    · exact e
    · exact ih x hx

/-- Absolute priority: if any junior rank receives a cent, the rank before it is paid in full. Together
    with the recursion this holds at every step. -/
theorem waterfall_priority (sum c : Nat) (cs : List Nat) (x : Nat) (hx : x ∈ waterfall (sum - c) cs)
    (h : 0 < x) : min sum c = c := by
  rcases Nat.lt_or_ge sum c with lt | ge
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt)] at hx
    have := waterfall_zero cs x hx; omega
  · omega

/-- Compares two payments rank by rank. -/
def eachAtMost : List Nat → List Nat → Prop
  | [], [] => True
  | x :: xs, y :: ys => x ≤ y ∧ eachAtMost xs ys
  | _, _ => False

/-- More assets harm no rank; -/
theorem waterfall_mono (s s' : Nat) (h : s ≤ s') (cs : List Nat) :
    eachAtMost (waterfall s cs) (waterfall s' cs) := by
  induction cs generalizing s s' with
  | nil => trivial
  | cons c cs ih => exact ⟨by omega, ih _ _ (by omega)⟩

/-- and a new claim with priority over all others helps none of them. -/
theorem new_senior_claim (s c : Nat) (cs : List Nat) :
    eachAtMost (waterfall (s - c) cs) (waterfall s cs) := waterfall_mono _ _ (by omega) cs

structure Claims where
  prededucible : Nat
  secured : Nat
  unsecured : Nat
  subordinated : Nat

/-- What each rank receives; `deficiency` is what secured creditors get among the unsecured. -/
structure Distribution where
  prededucible : Nat
  secured : Nat
  deficiency : Nat
  unsecured : Nat
  subordinated : Nat
  debtor : Nat
  deriving DecidableEq, Repr

/-- `pledged` is the net proceeds of the things under pledge or mortgage, `free` everything else.
    [DLGS:2019:14 art. 222] «con esclusione di quanto ricavato dalla liquidazione dei beni oggetto di
    pegno ed ipoteca per la parte destinata ai creditori garantiti»
    [DLGS:2019:14 art. 221] «in proporzione dell'ammontare del credito per cui ciascuno di essi sia stato
    ammesso, compresi i creditori indicati alla lettera b), qualora non sia stata ancora realizzata la
    garanzia, ovvero per la parte per cui essi siamo rimasti non soddisfatti dal relativo realizzo». The
    share of the secured creditors is rounded down in the pro rata. General privileges are to be entered
    as a further rank with `waterfall`. -/
def distribute (pledged free : Nat) (c : Claims) : Distribution :=
  let s := min pledged c.secured
  let pot := pledged - s + free
  let p := min pot c.prededucible
  let short := c.secured - s
  let u := min (pot - p) (c.unsecured + short)
  let d := u * short / (c.unsecured + short)
  let sub := min (pot - p - u) c.subordinated
  ⟨p, s, d, u - d, sub, pot - p - u - sub⟩

/-- Every cent of the estate goes to somebody, and nobody gets more than the claim. -/
theorem distribute_conserves (pledged free : Nat) (c : Claims) :
    let r := distribute pledged free c
    r.prededucible + r.secured + r.deficiency + r.unsecured + r.subordinated + r.debtor
      = pledged + free := by
  have h : ∀ u s t : Nat, u * s / (t + s) ≤ u := fun u s t => by
    rcases Nat.eq_zero_or_pos (t + s) with z | z
    · simp [z]
    · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (t + s)]; exact Nat.mul_le_mul_left u (by omega))
  have := h (min (pledged - min pledged c.secured + free
      - min (pledged - min pledged c.secured + free) c.prededucible)
      (c.unsecured + (c.secured - min pledged c.secured))) (c.secured - min pledged c.secured) c.unsecured
  simp only [distribute]
  omega

/-- The secured creditors come before the preferential debts on the net proceeds of their own collateral, while the
    subordinated get something only when everybody else has been paid. -/
theorem collateral_first_subordinated_last (pledged free : Nat) (c : Claims) :
    let r := distribute pledged free c
    r.secured = min pledged c.secured ∧
    (0 < r.subordinated → r.prededucible = c.prededucible ∧
      r.secured + r.deficiency + r.unsecured = c.secured + c.unsecured) := by
  have h : ∀ u s t : Nat, u * s / (t + s) ≤ u := fun u s t => by
    rcases Nat.eq_zero_or_pos (t + s) with z | z
    · simp [z]
    · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (t + s)]; exact Nat.mul_le_mul_left u (by omega))
  have := h (min (pledged - min pledged c.secured + free
      - min (pledged - min pledged c.secured + free) c.prededucible)
      (c.unsecured + (c.secured - min pledged c.secured))) (c.secured - min pledged c.secured) c.unsecured
  simp only [distribute]
  refine ⟨trivial, fun k => ?_⟩
  omega

/-- Pro rata among equals, rounded down. -/
def proRata (pot : Nat) (claims : List Nat) : List Nat := claims.map fun c => pot * c / claims.sum

private theorem proRata_bound (pot total : Nat) (ht : 0 < total) (cs : List Nat) :
    (cs.map fun c => pot * c / total).sum * total ≤ pot * cs.sum ∧
    pot * cs.sum ≤ ((cs.map fun c => pot * c / total).sum + cs.length) * total := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨lo, hi⟩ := ih
    have h1 := Nat.div_mul_le_self (pot * c) total
    have h2 := Nat.lt_div_mul_add (a := pot * c) ht
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.mul_add,
      Nat.one_mul] at *
    omega

/-- The pro rata never hands out more than there is, and rounding leaves at most one cent for each
    creditor. -/
theorem proRata_well_defined (pot : Nat) (cs : List Nat) (h : 0 < cs.sum) :
    (proRata pot cs).sum ≤ pot ∧ pot ≤ (proRata pot cs).sum + cs.length :=
  let ⟨lo, hi⟩ := proRata_bound pot cs.sum h cs
  ⟨Nat.le_of_mul_le_mul_right lo h, Nat.le_of_mul_le_mul_right hi h⟩

/-! ## Vote on a composition -/

/-- Votes of a class, by amount of the credits admitted. Meant for `inFavour ≤ voted ≤ admitted` and
    `0 < admitted`; the rules below do not check it. -/
structure ClassVote where
  admitted : Nat
  voted : Nat
  inFavour : Nat
  deriving DecidableEq, Repr

/-- [DLGS:2019:14 art. 109] «In ciascuna classe la proposta e' approvata se e' raggiunta la maggioranza dei
    crediti ammessi al voto oppure, in mancanza, se hanno votato favorevolmente i due terzi dei crediti
    dei creditori votanti, purche' abbiano votato i creditori titolari di almeno la meta' del totale dei
    crediti della medesima classe.» -/
def ClassVote.approves (v : ClassVote) : Prop :=
  v.admitted < 2 * v.inFavour ∨ (2 * v.voted ≤ 3 * v.inFavour ∧ v.admitted ≤ 2 * v.voted)

instance (v : ClassVote) : Decidable v.approves := inferInstanceAs (Decidable (_ ∨ _))

/-- One third of the credits of a class can bind it, and less than one third never can. -/
theorem class_bound_by_a_third (v : ClassVote) (h : v.approves) : v.admitted ≤ 3 * v.inFavour := by
  unfold ClassVote.approves at h; omega

theorem class_bound_by_a_third_attained : ClassVote.approves ⟨300, 150, 100⟩ := by decide

/-- FINDING: a vote against can carry the plan. In a class of 100 where 40 vote in favour and nobody else
    votes, the plan fails; when 15 more vote against, half of the class has voted, two thirds of those in
    favour, and it is approved. A creditor who wants to stop the plan does better by staying silent. -/
theorem votes_against_can_approve :
    ¬ ClassVote.approves ⟨100, 40, 40⟩ ∧ ClassVote.approves ⟨100, 55, 40⟩ := by decide

/-- [DLGS:2019:14 art. 109] «il concordato e' approvato dai creditori che rappresentano la maggioranza dei
    crediti ammessi al voto. Nel caso in cui un unico creditore sia titolare di crediti in misura
    superiore alla maggioranza dei crediti ammessi al voto, il concordato e' approvato se, oltre alla
    maggioranza di cui al primo periodo, abbia riportato la maggioranza per teste dei voti espressi» and
    «se la maggioranza dei crediti ammessi al voto e' raggiunta inoltre nel maggior numero di classi».
    Any composition other than one in continuity; `classes` is empty if none were formed. Reading adopted: the greater
    number of classes is more than half of them. -/
def liquidationPlanApproved (total : ClassVote) (largestCredit headsVoting headsInFavour : Nat)
    (classes : List ClassVote) : Prop :=
  total.admitted < 2 * total.inFavour ∧
  (total.admitted < 2 * largestCredit → headsVoting < 2 * headsInFavour) ∧
  (classes ≠ [] → classes.length < 2 * (classes.filter fun v => v.admitted < 2 * v.inFavour).length)

/-- A creditor with more than half of the credits never decides alone once another one votes against. -/
theorem dominant_creditor_not_alone (total : ClassVote) (largest voting : Nat) (classes : List ClassVote)
    (h : total.admitted < 2 * largest) (hv : 2 ≤ voting) :
    ¬ liquidationPlanApproved total largest voting 1 classes := by
  rintro ⟨_, h2, _⟩
  have := h2 h; omega

/-- [DLGS:2019:14 art. 84] «un apporto di risorse esterne che incrementi di almeno il 10 per cento l'attivo
    disponibile al momento della presentazione della domanda e assicuri il soddisfacimento dei creditori
    chirografari e dei creditori privilegiati degradati per incapienza in misura non inferiore al 20 per
    cento del loro ammontare complessivo» -/
def liquidationPlanAdmissible (assets external paidUnsecured unsecured : NatCents) : Prop :=
  assets ≤ 10 * external ∧ unsecured ≤ 5 * paidUnsecured

/-- FINDING: art. 109, paragraph 5, says when secured creditors do not vote: its fourth sentence (paid in
    money, in full, within 180 days) and its fifth (30 days for wages). The sixth sentence then refers to
    [DLGS:2019:14 art. 109] «le condizioni di cui al terzo e quarto periodo». The third sentence only
    sends to art. 112 and states no condition; the fifth is left out. -/
inductive Sentence where
  | unanimity | classMajority | referenceToConfirmation | securedPaidInFull | shorterTermForWages
  | securedVote
  deriving DecidableEq, Repr

def paragraph5 : List Sentence :=
  [.unanimity, .classMajority, .referenceToConfirmation, .securedPaidInFull, .shorterTermForWages,
   .securedVote]

def Sentence.statesCondition : Sentence → Bool
  | .securedPaidInFull | .shorterTermForWages => true
  | _ => false

theorem wrong_sentences_cited :
    ([3, 4].map fun n => paragraph5[n - 1]?.map Sentence.statesCondition) = [some false, some true] ∧
    ([4, 5].map fun n => paragraph5[n - 1]?.map Sentence.statesCondition) = [some true, some true] := by
  decide

/-! ## Confirmation against dissenting classes -/

/-- What a plan in continuity gives to a class. Smaller `rank` is more senior. -/
structure ClassShare where
  rank : Nat
  claim : Nat
  fromLiquidationValue : Nat
  fromSurplus : Nat
  secured : Bool
  approves : Bool
  deriving DecidableEq, Repr

def ClassShare.total (c : ClassShare) : Nat := c.fromLiquidationValue + c.fromSurplus

/-- [DLGS:2019:14 art. 112] «il valore di liquidazione, come definito dall'articolo 87, comma 1, lettera
    c), e' distribuito nel rispetto della graduazione delle cause legittime di prelazione»: absolute
    priority, a junior class gets some of it only if every senior class is covered. The claim of a secured class is the
    part covered by its security: [DLGS:2019:14 art. 84] «La quota residua del credito e' trattata come credito
    chirografario.» External resources, which art. 84, paragraph 6, frees from both rules, are not modelled. -/
def absolutePriority (cs : List ClassShare) : Prop :=
  ∀ a ∈ cs, ∀ b ∈ cs, a.rank < b.rank → 0 < b.fromLiquidationValue → a.fromLiquidationValue = a.claim

/-- Percentage paid to `a` against that paid to `b`, cross-multiplied. -/
def betterThan (a b : ClassShare) : Prop := b.total * a.claim < a.total * b.claim
def atLeastAs (a b : ClassShare) : Prop := b.total * a.claim ≤ a.total * b.claim

/-- [DLGS:2019:14 art. 112] «il valore eccedente quello di liquidazione e' distribuito in modo tale che i
    crediti inclusi nelle classi dissenzienti ricevano complessivamente un trattamento almeno pari a
    quello delle classi dello stesso grado e piu' favorevole rispetto a quello delle classi di grado
    inferiore»: relative priority. Reading adopted: the treatment is the percentage of the claim paid in
    all. The special rule for wages is not modelled. -/
def relativePriority (cs : List ClassShare) : Prop :=
  ∀ d ∈ cs, d.approves = false → ∀ o ∈ cs,
    (o.rank = d.rank → atLeastAs d o) ∧ (d.rank < o.rank → betterThan d o)

/-- [DLGS:2019:14 art. 112] «nessun creditore riceve piu' dell'importo del proprio credito» -/
def nobodyOverpaid (cs : List ClassShare) : Prop := ∀ c ∈ cs, c.total ≤ c.claim

/-- The classes that support the plan. [DLGS:2019:14 art. 112] «la proposta e' approvata dalla maggioranza
    delle classi, purche' almeno una sia formata da creditori titolari di diritti di prelazione, oppure, in
    mancanza dell'approvazione a maggioranza delle classi, la proposta e' approvata da almeno una classe
    di creditori: 1) ai quali e' offerto un importo non integrale del credito; 2) che sarebbero
    soddisfatti in tutto o in parte qualora si applicasse l'ordine delle cause legittime di prelazione
    anche sul valore eccedente quello di liquidazione». `inTheMoney` answers point 2 for a class.
    Reading adopted, by the letter: the second way is open only if there is no majority of classes; one could also open it
    to a majority that lacks a class with priority. -/
def enoughSupport (cs : List ClassShare) (inTheMoney : ClassShare → Bool) : Prop :=
  let yes := cs.filter (·.approves)
  (cs.length < 2 * yes.length ∧ ∃ c ∈ yes, c.secured = true) ∨
  (¬ cs.length < 2 * yes.length ∧ ∃ c ∈ yes, c.total < c.claim ∧ inTheMoney c = true)

def crossClassConfirmable (cs : List ClassShare) (inTheMoney : ClassShare → Bool) : Prop :=
  absolutePriority cs ∧ relativePriority cs ∧ nobodyOverpaid cs ∧ enoughSupport cs inTheMoney

instance (cs : List ClassShare) : Decidable (absolutePriority cs) := by
  unfold absolutePriority; infer_instance
instance (cs : List ClassShare) : Decidable (relativePriority cs) := by
  unfold relativePriority atLeastAs betterThan; infer_instance
instance (cs : List ClassShare) : Decidable (nobodyOverpaid cs) := by
  unfold nobodyOverpaid; infer_instance
instance (cs : List ClassShare) (m : ClassShare → Bool) : Decidable (enoughSupport cs m) :=
  inferInstanceAs (Decidable (_ ∨ _))
instance (cs : List ClassShare) (m : ClassShare → Bool) : Decidable (crossClassConfirmable cs m) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- What a dissenting class can count on: no junior class is paid in full. If the class itself is short
    by some part, every junior class is short by a larger part. -/
theorem junior_never_full (cs : List ClassShare) (hr : relativePriority cs) (hn : nobodyOverpaid cs)
    (d o : ClassShare) (hd : d ∈ cs) (ho : o ∈ cs) (hv : d.approves = false) (h : d.rank < o.rank) :
    o.total < o.claim := by
  have b := (hr d hd hv o ho).2 h
  have c := hn d hd
  unfold betterThan at b
  rcases Nat.lt_or_ge o.total o.claim with lt | ge
  · exact lt
  · have e := Nat.mul_le_mul c ge
    rw [Nat.mul_comm d.claim] at e
    omega

/-- Two dissenting classes of the same rank are paid the same percentage. -/
theorem equal_rank_equal_treatment (cs : List ClassShare) (hr : relativePriority cs) (d e : ClassShare)
    (hd : d ∈ cs) (he : e ∈ cs) (vd : d.approves = false) (ve : e.approves = false)
    (h : d.rank = e.rank) : d.total * e.claim = e.total * d.claim := by
  have a := (hr d hd vd e he).1 h.symm
  have b := (hr e he ve d hd).1 h
  unfold atLeastAs at a b; omega

/-- A class that agrees gives up its priority, but not over the liquidation value: there absolute
    priority holds for all. -/
theorem liquidation_value_is_safe (cs : List ClassShare) (h : absolutePriority cs) (a b : ClassShare)
    (ha : a ∈ cs) (hb : b ∈ cs) (hr : a.rank < b.rank) (short : a.fromLiquidationValue < a.claim) :
    b.fromLiquidationValue = 0 := by
  rcases Nat.eq_zero_or_pos b.fromLiquidationValue with z | p
  · exact z
  · have := h a ha b hb hr p; omega

/-- Relative priority is weaker than absolute priority: the plan may pay 10 % to the last class although
    the dissenting class before it gets 50 %. One class out of three supports it, and that is enough. -/
theorem senior_dissent_overridden :
    crossClassConfirmable
      [⟨1, 100, 90, 0, true, true⟩, ⟨2, 100, 0, 50, false, false⟩, ⟨3, 100, 0, 10, false, false⟩]
      (fun c => c.rank == 1) := by decide

/-- FINDING: the words [DLGS:2019:14 art. 112] «piu' favorevole» have no exception for full payment. If the treatment is the
    percentage paid (the reading of `relativePriority`), a dissenting class paid in full blocks a plan that also pays a
    junior class in full, although nobody is harmed. -/
theorem strict_comparison_blocks_harmless_plans (d o : ClassShare) (cs : List ClassShare)
    (hd : d ∈ cs) (ho : o ∈ cs) (hv : d.approves = false) (h : d.rank < o.rank)
    (same : d.total = d.claim ∧ o.total = o.claim) :
    ¬ relativePriority cs := by
  intro hr
  have b := (hr d hd hv o ho).2 h
  unfold betterThan at b
  rw [same.1, same.2, Nat.mul_comm] at b; omega

/-! ## Discharge -/

/-- [DLGS:2019:14 art. 279] «il debitore ha diritto a conseguire l'esdebitazione decorsi tre anni
    dall'apertura della procedura di liquidazione o al momento della chiusura della procedura, se
    antecedente» -/
def dischargeDate (opened : Date) (closed : Option Date) : Date :=
  match closed with
  | none => opened.addYears 3
  | some c => Date.min (opened.addYears 3) c

/-- However long the liquidation takes, the time to wait is three years at most; the conditions of art. 280 may still
    postpone the decision. -/
theorem discharge_within_three_years (opened : Date) (closed : Option Date) :
    dischargeDate opened closed ≤ opened.addYears 3 := by
  cases closed with
  | none => exact Date.le_refl _
  | some c => exact Date.min_le_left _ _

structure Conduct where
  /-- Final conviction for fraudulent bankruptcy or the other crimes named, without rehabilitation. -/
  convicted : Bool
  /-- Criminal proceedings for one of them, or a preventive measure. -/
  pending : Bool
  /-- Diversion of assets, false liabilities, aggravation of the collapse, abuse of credit. -/
  fraud : Finding
  obstructed : Finding
  /-- Earlier discharges. -/
  earlier : List Date

inductive Outcome where
  | granted | refused
  /-- By the court, until the end of the pending proceedings. -/
  | postponed
  /-- Not an outcome in the law: a standard on which it depends has not been assessed. -/
  | undecided
  deriving DecidableEq, Repr

/-- [DLGS:2019:14 art. 280] «Se e' in corso il procedimento penale per uno di tali reati […] il tribunale
    rinvia la decisione sull'esdebitazione fino all'esito del relativo procedimento», «non abbia
    beneficiato di altra esdebitazione nei cinque anni precedenti la scadenza del termine per
    l'esdebitazione», «non abbia gia' beneficiato dell'esdebitazione per due volte». By the letter the decision waits for
    the pending proceedings even if another obstacle is already certain. -/
def discharge (c : Conduct) (due : Date) : Outcome :=
  if c.pending then .postponed
  else if c.convicted || c.fraud == .established || c.obstructed == .established
      || decide (2 ≤ c.earlier.length) || c.earlier.any (fun d => decide (due ≤ d.addYears 5)) then .refused
  else if c.fraud == .unassessed || c.obstructed == .unassessed then .undecided
  else .granted

/-- There is never a third discharge. -/
theorem no_third_discharge (c : Conduct) (due : Date) (h : 2 ≤ c.earlier.length) :
    discharge c due ≠ .granted ∧ (c.pending = false → discharge c due = .refused) := by
  cases hp : c.pending <;> simp [discharge, h, hp]

/-- Creditors who stayed out of the procedure. [DLGS:2019:14 art. 278] «l'esdebitazione opera per la sola
    parte eccedente la percentuale attribuita nel concorso ai creditori di pari grado»: they may still
    claim the dividend `paid / admitted` of their rank, rounded down. -/
def stillOwedToOutsider (claim paid admitted : Nat) : Nat := claim * paid / admitted

/-- Staying out of the procedure is never better than taking part: the outsider can claim at most the
    whole credit, and exactly what an equal creditor received inside. -/
theorem outsider_no_better (claim paid admitted : Nat) (h : paid ≤ admitted) (ha : 0 < admitted) :
    stillOwedToOutsider claim paid admitted ≤ claim ∧ stillOwedToOutsider admitted paid admitted = paid := by
  constructor
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm admitted]; exact Nat.mul_le_mul_left claim h)
  · exact Nat.mul_div_cancel_left paid ha

end ItalianLaw.Business.Insolvency
