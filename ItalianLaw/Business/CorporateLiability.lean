import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Business.Months

/-!
# Liability of entities for crimes

D.Lgs. 231/2001: who commits the crime and who must prove what (artt. 5–8), the fine in quotas and its
reductions (artt. 10–12, 21), fines on turnover (art. 25-octies.2), interdictory sanctions
(artt. 13, 17, 25), limitation (art. 22). Not modelled: the entities outside the decree (art. 1), later milder
laws (art. 3), crimes abroad (art. 4), definitive bans (art. 16), attempts (art. 26), the increase of the
turnover fines for repeated offences and the other increases, the list of crimes (artt. 24–25-duodevicies). For
the quotas the decree still speaks in lire, and so does this module there; the conversion is at the end of that
section.

LEFT OUT DLGS:2001:231 17: paragraph 1-bis, plants of national strategic interest
-/

namespace ItalianLaw.Business.CorporateLiability

open ItalianLaw.Core

/-! ## When the entity answers -/

/-- [DLGS:2001:231 art. 5] «da persone che rivestono funzioni di rappresentanza, di amministrazione o di
    direzione dell'ente» and «da persone sottoposte alla direzione o alla vigilanza di uno dei soggetti di
    cui alla lettera a)» -/
inductive Author where
  | top | subordinate
  deriving DecidableEq, Repr

/-- The four things the entity must prove if a top person committed the crime.
    [DLGS:2001:231 art. 6] «l'ente non risponde se prova che: a) l'organo dirigente ha adottato ed
    efficacemente attuato, prima della commissione del fatto, modelli di organizzazione e di gestione
    idonei a prevenire reati della specie di quello verificatosi; b) il compito di vigilare […] e' stato
    affidato a un organismo dell'ente dotato di autonomi poteri di iniziativa e di controllo; c) le persone
    hanno commesso il reato eludendo fraudolentemente i modelli di organizzazione e di gestione; d) non vi
    e' stata omessa o insufficiente vigilanza». In small entities the managing body itself may do the task of
    letter b (paragraph 4). -/
structure Defence where
  model : Finding
  supervisoryBody : Finding
  fraudulentElusion : Finding
  noLackOfSupervision : Finding

def Defence.complete (d : Defence) : Prop :=
  d.model = .established ∧ d.supervisoryBody = .established ∧
    d.fraudulentElusion = .established ∧ d.noLackOfSupervision = .established

structure Case where
  author : Author
  /-- The crime was committed in the interest or to the advantage of the entity. -/
  interestOrAdvantage : Bool
  /-- The persons acted only in their own interest or that of others. -/
  exclusivelyOthers : Bool
  defence : Defence
  /-- The crime was made possible by a breach of the duties of direction or supervision. -/
  breachOfSupervision : Finding
  /-- An amnesty was granted for the crime, whether or not the accused renounced it. -/
  amnesty : Bool
  entityRenouncesAmnesty : Bool

/-- [DLGS:2001:231 art. 5] «L'ente e' responsabile per i reati commessi nel suo interesse o a suo
    vantaggio» and «L'ente non risponde se le persone indicate nel comma 1 hanno agito nell'interesse
    esclusivo proprio o di terzi.»
    [DLGS:2001:231 art. 7] «l'ente e' responsabile se la commissione del reato e' stata resa possibile
    dall'inosservanza degli obblighi di direzione o vigilanza» and «In ogni caso, e' esclusa l'inosservanza
    degli obblighi di direzione o vigilanza se l'ente, prima della commissione del reato, ha adottato ed
    efficacemente attuato un modello»
    [DLGS:2001:231 art. 8] «non si procede nei confronti dell'ente quando e' concessa amnistia per un reato
    in relazione al quale e' prevista la sua responsabilita' e l'imputato ha rinunciato alla sua
    applicazione» and «L'ente puo' rinunciare all'amnistia.» That is the case of the accused who renounced; for the
    one who did not, liability survives only when [DLGS:2001:231 art. 8] «il reato si estingue per una causa
    diversa dall'amnistia». So the entity is free in both, unless it renounces. Not modelled:
    [DLGS:2001:231 art. 8] «Salvo che la legge disponga diversamente». -/
def Case.liable (c : Case) : Prop :=
  c.interestOrAdvantage = true ∧ c.exclusivelyOthers = false ∧
  (c.amnesty = true → c.entityRenouncesAmnesty = true) ∧
  match c.author with
  | .top => ¬ c.defence.complete
  | .subordinate => c.breachOfSupervision = .established ∧ c.defence.model ≠ .established

instance (d : Defence) : Decidable d.complete := inferInstanceAs (Decidable (_ ∧ _))
instance (c : Case) : Decidable c.liable := by
  unfold Case.liable; cases c.author <;> infer_instance

/-- Doubt weighs on the entity for its leaders, who must prove the defence, and in its favour for everybody else: with nothing
    proved about organization the entity answers for the first and not for the second.
    [DLGS:2001:231 art. 66] «Allo stesso modo procede quando manca, e' insufficiente o e' contraddittoria la prova
    dell'illecito amministrativo.» -/
theorem doubt_shifts_with_author (d : Defence) (h : d.model = .unassessed) :
    Case.liable ⟨.top, true, false, d, .unassessed, false, false⟩ ∧
    ¬ Case.liable ⟨.subordinate, true, false, d, .unassessed, false, false⟩ := by
  simp [Case.liable, Defence.complete, h]

/-- Whenever the entity answers for a subordinate, it would answer for a leader on the same facts. -/
theorem top_is_stricter (c : Case) (h : c.liable) (hs : c.author = .subordinate) :
    Case.liable { c with author := .top } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [hs] at h4
  exact ⟨h1, h2, h3, fun k => h4.2 k.1⟩

/-- A model of organization alone clears the entity for subordinates, never for leaders. -/
theorem model_alone (c : Case) (hm : c.defence.model = .established)
    (hf : c.defence.fraudulentElusion ≠ .established) (h1 : c.interestOrAdvantage = true)
    (h2 : c.exclusivelyOthers = false) (h3 : c.amnesty = false) :
    ¬ Case.liable { c with author := .subordinate } ∧ Case.liable { c with author := .top } := by
  simp [Case.liable, Defence.complete, hm, hf, h1, h2, h3]

/-- FINDING: [DLGS:2001:231 art. 8] «La responsabilita' dell'ente sussiste anche quando: a) l'autore del
    reato non e' stato identificato». But whether art. 6 or art. 7 applies depends on the position of the
    author, and the decree does not say which rule holds when it is unknown. The choice can decide the
    case. -/
theorem unidentified_author_undetermined :
    ∃ c : Case, Case.liable { c with author := .top } ∧ ¬ Case.liable { c with author := .subordinate } :=
  ⟨⟨.top, true, false, ⟨.unassessed, .unassessed, .unassessed, .unassessed⟩, .unassessed, false, false⟩,
    by decide, by decide⟩

/-- [DLGS:2001:231 art. 6] «E' comunque disposta la confisca del profitto che l'ente ha tratto dal reato»,
    also when the defence of that article succeeds. -/
def confiscatedUnderArt6 (profit : NatCents) (_ : Case) : NatCents := profit

/-! ## The fine in quotas (amounts in lire) -/

/-- [DLGS:2001:231 art. 10] «La sanzione pecuniaria viene applicata per quote in un numero non inferiore a
    cento ne' superiore a mille.» and «Salvo quanto previsto dal comma 3-bis, l'importo di una quota va da un
    minimo di lire cinquecentomila ad un massimo di lire tre milioni»; paragraph 3-bis is about the fines on
    turnover below. -/
structure Quotas where
  number : Nat
  value : Nat
  number_ge : 100 ≤ number
  number_le : number ≤ 1000
  value_ge : 500000 ≤ value
  value_le : value ≤ 3000000

def Quotas.fine (q : Quotas) : Nat := q.number * q.value

private theorem number_mul_bounds (n v a b c d : Nat) (h1 : a ≤ n) (h2 : n ≤ b) (h3 : c ≤ v) (h4 : v ≤ d) :
    a * c ≤ n * v ∧ n * v ≤ b * d := ⟨Nat.mul_le_mul h1 h3, Nat.mul_le_mul h2 h4⟩

/-- Before reductions and increases every fine in quotas lies between 50 million and 3 thousand million lire. -/
theorem fine_bounds (q : Quotas) : 50000000 ≤ q.fine ∧ q.fine ≤ 3000000000 :=
  number_mul_bounds q.number q.value 100 1000 500000 3000000 q.number_ge q.number_le q.value_ge q.value_le

/-- [DLGS:2001:231 art. 12] «In ogni caso, la sanzione pecuniaria non puo' essere inferiore a lire venti
    milioni.» -/
def floor : Nat := 20000000

/-- The mild cases (hardly any advantage, or very small damage).
    [DLGS:2001:231 art. 12] «La sanzione pecuniaria e' ridotta della meta' e non puo' comunque essere
    superiore a lire duecento milioni»
    [DLGS:2001:231 art. 11] «l'importo della quota e' sempre di lire duecentomila» -/
def mildFine (number : Nat) : Nat := max floor (min 200000000 (number * 200000 / 2))

/-- FINDING: the ceiling of 200 million lire in art. 12 can never bind for one crime fined in quotas, special
    increases apart. The quota is fixed at 200 000 lire and there are at most 1000 of them, so half of the fine is
    at most 100 million. The ceiling equals the largest product before the halving. It can bind only for the
    fines on turnover of art. 10, paragraph 3-bis. -/
theorem mild_ceiling_is_dead (number : Nat) (h : number ≤ 1000) :
    mildFine number ≤ 100000000 ∧ mildFine number = max floor (number * 200000 / 2) := by
  unfold mildFine floor; omega

/-- The floor does bind: with less than 200 quotas the number of quotas no longer matters. -/
theorem mild_floor (number : Nat) : number ≤ 200 → mildFine number = floor := by
  unfold mildFine floor; omega

/-- The mild rule never gives more than two fifths of the lowest ordinary fine for the same number of
    quotas. -/
theorem mild_is_mild (q : Quotas) : 5 * mildFine q.number ≤ 2 * q.fine := by
  have h1 := q.number_ge
  have h2 : q.number * 500000 ≤ q.fine := Nat.mul_le_mul_left _ q.value_ge
  unfold mildFine floor; omega

/-- A reduction by `num / den`. -/
structure Cut where
  num : Nat
  den : Nat
  den_pos : 0 < den
  le : num ≤ den

/-- What was done before the trial opened: `repaired` for full compensation and removal of the
    consequences, `modelAdopted` for an organizational model put into operation.
    [DLGS:2001:231 art. 12] «La sanzione e' ridotta da un terzo alla meta'» for one of the two, and «Nel
    caso in cui concorrono entrambe le condizioni previste dalle lettere del precedente comma, la sanzione
    e' ridotta dalla meta' ai due terzi.» -/
def Cut.allowed (c : Cut) (repaired modelAdopted : Bool) : Prop :=
  if repaired && modelAdopted then c.den ≤ 2 * c.num ∧ 3 * c.num ≤ 2 * c.den
  else if repaired || modelAdopted then c.den ≤ 3 * c.num ∧ 2 * c.num ≤ c.den
  else c.num = 0

/-- The fine after the reduction, rounded in favour of the entity. -/
def reduced (fine : Nat) (c : Cut) : Nat := max floor (fine * (c.den - c.num) / c.den)

/-- With one condition fulfilled at least half of the fine remains, so the floor never binds: no judge
    needs it. -/
theorem one_condition_above_floor (q : Quotas) (c : Cut) (h : 2 * c.num ≤ c.den) :
    floor < q.fine * (c.den - c.num) / c.den := by
  have b := (fine_bounds q).1
  have p := c.den_pos
  have : 25000000 ≤ q.fine * (c.den - c.num) / c.den := by
    rw [Nat.le_div_iff_mul_le p]
    calc 25000000 * c.den ≤ 25000000 * (2 * (c.den - c.num)) := Nat.mul_le_mul_left _ (by omega)
      _ = 50000000 * (c.den - c.num) := by omega
      _ ≤ q.fine * (c.den - c.num) := Nat.mul_le_mul_right _ b
  unfold floor; omega

/-- With both it may bind: two thirds off the lowest fine would leave 16.7 million lire. -/
theorem both_conditions_may_reach_floor :
    (50000000 * (3 - 2) / 3 : Nat) < floor ∧ reduced 50000000 ⟨2, 3, by decide, by decide⟩ = floor := by
  decide

/-- Doing more never costs more: every reduction allowed for both conditions is at least as large as
    every reduction allowed for one. -/
theorem more_remedies_never_worse (fine : Nat) (c d : Cut) (hc : c.allowed true false)
    (hd : d.allowed true true) : reduced fine d ≤ reduced fine c := by
  simp [Cut.allowed] at hc hd
  have pc := c.den_pos; have pd := d.den_pos; have lc := c.le; have ld := d.le
  have a : fine * (d.den - d.num) / d.den ≤ fine / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    apply Nat.le_of_mul_le_mul_right _ pd
    calc fine * (d.den - d.num) / d.den * 2 * d.den
        = fine * (d.den - d.num) / d.den * d.den * 2 := by ac_rfl
      _ ≤ fine * (d.den - d.num) * 2 := Nat.mul_le_mul_right 2 (Nat.div_mul_le_self _ _)
      _ = fine * ((d.den - d.num) * 2) := by ac_rfl
      _ ≤ fine * d.den := Nat.mul_le_mul_left _ (by omega)
  have b : fine / 2 ≤ fine * (c.den - c.num) / c.den := by
    rw [Nat.le_div_iff_mul_le pc]
    calc fine / 2 * c.den ≤ fine / 2 * (2 * (c.den - c.num)) := Nat.mul_le_mul_left _ (by omega)
      _ = fine / 2 * 2 * (c.den - c.num) := by ac_rfl
      _ ≤ fine * (c.den - c.num) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  unfold reduced
  omega

/-- Conversion of a sanction to whole euros. [DLGS:1998:213 art. 51] «Se l'operazione di conversione
    prevista dal comma 2 produce un risultato espresso anche con decimali, la cifra e' arrotondata
    eliminando i decimali.» One euro is 1936.27 lire (the irrevocable rate, to which the decree only refers). -/
def toEuros (l : Nat) : Nat := l * 100 / 193627

/-- FINDING: artt. 10–12 never got amounts in euros, and art. 51 of D.Lgs. 213/1998 does not say whether the
    quota or the fine is converted and rounded. For amounts that are not themselves to be paid, art. 4 of the
    same decree keeps decimals ([DLGS:1998:213 art. 4] «due cifre decimali per gli importi originariamente espressi
    in migliaia di lire»), but does not say either whether a quota is one of them. If the quota is rounded, the
    lowest quota is 258 euros and the highest 1549. A hundred lowest
    quotas make 25 800 euros one way and 25 822 the other; for a thousand of the highest the difference is
    370 euros. -/
theorem conversion_order_matters :
    (toEuros 500000, toEuros 3000000) = (258, 1549) ∧
    100 * toEuros 500000 = 25800 ∧ toEuros (100 * 500000) = 25822 ∧
    1000 * toEuros 3000000 = 1549000 ∧ toEuros (1000 * 3000000) = 1549370 := by decide

/-- Converting the quota first is never worse for the entity. -/
theorem quota_first_is_milder (n : Nat) (v : Nat) : n * toEuros v ≤ toEuros (n * v) := by
  unfold toEuros
  rw [Nat.le_div_iff_mul_le (by decide)]
  calc n * (v * 100 / 193627) * 193627 = n * (v * 100 / 193627 * 193627) := by ac_rfl
    _ ≤ n * (v * 100) := Nat.mul_le_mul_left n (Nat.div_mul_le_self _ _)
    _ = n * v * 100 := by ac_rfl

/-! ## Several crimes -/

/-- Highest fine for several crimes of one action or activity. [DLGS:2001:231 art. 21] «si applica la
    sanzione pecuniaria prevista per l'illecito piu' grave aumentata fino al triplo. Per effetto di detto
    aumento, l'ammontare della sanzione pecuniaria non puo' comunque essere superiore alla somma delle
    sanzioni applicabili per ciascun illecito.» -/
def cumulativeMaximum (gravest : Nat) (others : List Nat) : Nat :=
  min (3 * gravest) (gravest + others.sum)

private theorem sum_le_length_mul (g : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x ≤ g) :
    xs.sum ≤ xs.length * g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (List.mem_cons_self ..)
    have b := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- The triple is out of reach with two crimes, and the sum is then the only limit; the factor of three
    gives relief only from the fourth crime on. -/
theorem triple_idle_up_to_three (gravest : Nat) (others : List Nat) (h : ∀ x ∈ others, x ≤ gravest)
    (hl : others.length ≤ 2) : cumulativeMaximum gravest others = gravest + others.sum := by
  have a := sum_le_length_mul gravest others h
  have b : others.length * gravest ≤ 2 * gravest := Nat.mul_le_mul_right _ hl
  unfold cumulativeMaximum; omega

theorem four_equal_crimes : cumulativeMaximum 100 [100, 100, 100] = 300 := by decide

/-! ## Fines on turnover -/

/-- Crimes against the restrictive measures of the Union. `grave` for those of art. 25-octies.2,
    paragraph 1, letter a. Lowest and highest fine in cents of euro.
    [DLGS:2001:231 art. 25-octies.2] «la sanzione pecuniaria della percentuale dall'1 per cento al 5 per
    cento del fatturato globale dell'ente nell'esercizio finanziario precedente quello in cui e' stato
    commesso il reato o, se inferiore, nell'esercizio finanziario precedente l'applicazione della sanzione
    pecuniaria», «dallo 0,5 per cento all'1 per cento del fatturato globale», «la sanzione pecuniaria da
    euro 3 milioni a euro 40 milioni» and «la sanzione pecuniaria da euro 1 milione sino a euro 8 milioni»
    when the turnover cannot be established. Percentages are rounded down to the cent. -/
def turnoverFine (grave : Bool) (turnover : Option (NatCents × NatCents)) : NatCents × NatCents :=
  match turnover, grave with
  | some (beforeCrime, beforeSanction), true =>
    let t := min beforeCrime beforeSanction
    (applyBpsFloor t 100, applyBpsFloor t 500)
  | some (beforeCrime, beforeSanction), false =>
    let t := min beforeCrime beforeSanction
    (applyBpsFloor t 50, applyBpsFloor t 100)
  | none, true => (euros 3000000, euros 40000000)
  | none, false => (euros 1000000, euros 8000000)

/-- FINDING: the lower of two turnovers counts, and the second is that of the year before the sanction. An
    entity that has stopped trading by then is fined a percentage of nothing, however large it was when it
    committed the crime; what is left is the floor of twenty million lire that art. 12 sets for every case. -/
theorem dormant_entity_pays_nothing (grave : Bool) (atCrime : NatCents) :
    turnoverFine grave (some (atCrime, 0)) = (0, 0) := by
  cases grave <;> simp [turnoverFine, applyBpsFloor]

/-- FINDING: hidden accounts change the scale. If the turnover is not known the lowest fine is 3 million
    euros; whoever shows a turnover below 60 million cannot be fined that much at all (the increase by a third for
    repeated offences apart). -/
theorem unknown_turnover_is_worse (a b : NatCents) (h : min a b < euros 60000000) :
    (turnoverFine true (some (a, b))).2 < (turnoverFine true none).1 := by
  simp only [turnoverFine, applyBpsFloor, euros, NatCents] at *; omega

/-! ## Interdictory sanctions -/

/-- Lowest and highest duration in months.
    [DLGS:2001:231 art. 13] «le sanzioni interdittive hanno una durata non inferiore a tre mesi e non
    superiore a due anni»
    [DLGS:2001:231 art. 25] «per una durata non inferiore a quattro anni e non superiore a sette anni, se il
    reato e' stato commesso da uno dei soggetti di cui all'articolo 5, comma 1, lettera a), e per una durata
    non inferiore a due anni e non superiore a quattro»
    [DLGS:2001:231 art. 25-octies.2] «non inferiore a due anni e non superiore a sei anni» and «non inferiore
    a un anno e non superiore a tre anni»
    `corruption`: the crimes of art. 25, paragraphs 2 and 3. For an entity that before the judgment of first
    instance worked against further consequences, for the evidence and the seizure, and mended its organization,
    use `general`: [DLGS:2001:231 art. 25] «le sanzioni interdittive hanno la durata stabilita dall'articolo 13,
    comma 2». The general rule holds [DLGS:2001:231 art. 13] «Fermo restando quanto previsto dagli articoli 25,
    comma 5 e 25-octies.2, comma 3». -/
inductive Regime where
  | general | corruption | restrictiveMeasures
  deriving DecidableEq, Repr

def Regime.duration : Regime → Author → Nat × Nat
  | .general, _ => (3, 24)
  | .corruption, .top => (48, 84)
  | .corruption, .subordinate => (24, 48)
  | .restrictiveMeasures, .top => (24, 72)
  | .restrictiveMeasures, .subordinate => (12, 36)

/-- The two special regimes are never milder than the general one, and never milder for leaders. -/
theorem durations_ordered (r : Regime) (a : Author) :
    (Regime.general.duration a).1 ≤ (r.duration a).1 ∧ (Regime.general.duration a).2 ≤ (r.duration a).2 ∧
    (r.duration .subordinate).1 ≤ (r.duration .top).1 ∧ (r.duration .subordinate).2 ≤ (r.duration .top).2 := by
  cases r <;> cases a <;> decide

/-- [DLGS:2001:231 art. 13] «quando ricorre almeno una delle seguenti condizioni: a) l'ente ha tratto dal
    reato un profitto di rilevante entita' e il reato e' stato commesso da soggetti in posizione apicale
    ovvero da soggetti sottoposti all'altrui direzione quando, in questo caso, la commissione del reato e'
    stata determinata o agevolata da gravi carenze organizzative; b) in caso di reiterazione degli
    illeciti» and «Le sanzioni interdittive non si applicano nei casi previsti dall'articolo 12, comma 1.»
    [DLGS:2001:231 art. 17] «le sanzioni interdittive non si applicano quando, prima della dichiarazione di
    apertura del dibattimento di primo grado, concorrono le seguenti condizioni»: compensation and removal of the
    consequences (or an effective effort for them), a model, and the profit made available. Not for an entity used
    steadily to commit crimes, whose ban is definitive: [DLGS:2001:231 art. 16] «non si applicano le disposizioni
    previste dall'articolo 17». -/
def mayInterdict (provided bigProfit : Bool) (author : Author) (graveDeficiencies repeated mild : Bool)
    (compensated modelAdopted profitOffered : Bool) : Bool :=
  provided && ((bigProfit && (author == .top || graveDeficiencies)) || repeated) && !mild &&
    !(compensated && modelAdopted && profitOffered)

/-- Full repair before the trial excludes interdiction even for a repeat offender (but not in the case of art. 16,
    paragraph 3); the fine stays, but is then in the range of the larger reduction. -/
theorem repair_excludes_interdiction (p b : Bool) (a : Author) (g r m : Bool) :
    mayInterdict p b a g r m true true true = false := by simp [mayInterdict]

/-! ## Limitation -/

/-- Expiry after the interrupting acts, in order of time. [DLGS:2001:231 art. 22] «Le sanzioni
    amministrative si prescrivono nel termine di cinque anni dalla data di consumazione del reato.» and «Per
    effetto della interruzione inizia un nuovo periodo di prescrizione.» An act after the expiry has no
    effect. A last day that is a holiday is not looked at. -/
def expiryAfter (expiry : Date) : List Date → Date
  | [] => expiry
  | i :: is => if i ≤ expiry then expiryAfter (i.addYears 5) is else expiry

/-- Last day; `none` while time stands still. [DLGS:2001:231 art. 22] «Se l'interruzione e' avvenuta mediante
    la contestazione dell'illecito amministrativo dipendente da reato, la prescrizione non corre fino al
    momento in cui passa in giudicato la sentenza che definisce il giudizio.» `charge` is the day of the
    charge with that of the final judgment, if there is one; the charge must not be barred by art. 60, below. -/
def limitation (consummated : Date) (interruptions : List Date) (charge : Option (Date × Option Date)) :
    Option Date :=
  let expiry := expiryAfter (consummated.addYears 5) interruptions
  match charge with
  | none => some expiry
  | some (day, final) => if day ≤ expiry then final.map (·.addYears 5) else some expiry

/-- An interruption never shortens the period. -/
theorem interruption_never_shortens (start i : Date) (hs : Real start) (hi : Real i) (h : start ≤ i) :
    start.addYears 5 ≤ expiryAfter (start.addYears 5) [i] := by
  simp only [expiryAfter]
  split
  · exact addMonths_mono_start start i hs hi h 60
  · exact Date.le_refl _

/-- FINDING: art. 22 has no outer limit for the interruptions it names. [DLGS:2001:231 art. 22] «Interrompono la prescrizione la richiesta di
    applicazione di misure cautelari interdittive e la contestazione dell'illecito amministrativo». The
    decree neither counts the requests nor caps their effect: for every number of days some series of
    timely interruptions, five years each time, keeps the claim alive longer. A charge in time stops the
    clock altogether until the final judgment. The limit is elsewhere, and for the charge only: it depends on the
    limitation of the crime. [DLGS:2001:231 art. 60] «Non puo' procedersi alla contestazione di cui all'articolo 59
    quando il reato da cui dipende l'illecito amministrativo dell'ente e' estinto per prescrizione.» -/
theorem no_outer_limit (expiry : Date) (he : Real expiry) (n : Nat) :
    ∃ is : List Date, expiry.toEpochDays + n ≤ (expiryAfter expiry is).toEpochDays := by
  induction n generalizing expiry with
  | zero => exact ⟨[], by simp [expiryAfter]⟩
  | succ n ih =>
    obtain ⟨is, h⟩ := ih (expiry.addYears 5) (real_addMonths expiry he 60)
    refine ⟨expiry :: is, ?_⟩
    have g : expiry.toEpochDays + 28 * (60 : Nat) ≤ (expiry.addYears 5).toEpochDays :=
      addMonths_ge expiry he 60
    have e : expiryAfter expiry (expiry :: is) = expiryAfter (expiry.addYears 5) is := by
      simp [expiryAfter, Date.le_refl]
    rw [e]; omega

theorem charge_stops_the_clock (c day : Date) (is : List Date)
    (h : day ≤ expiryAfter (c.addYears 5) is) : limitation c is (some (day, none)) = none := by
  simp [limitation, h]

/-- [DLGS:2001:231 art. 20] «ne commette un altro nei cinque anni successivi alla condanna definitiva» -/
def repeatOffence (finalConviction next : Date) : Prop :=
  finalConviction < next ∧ next ≤ finalConviction.addYears 5

end ItalianLaw.Business.CorporateLiability
