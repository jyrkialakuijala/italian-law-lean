import ItalianLaw.Core.Money
import ItalianLaw.Core.Terms

/-!
# Contracts of employment

D.Lgs. 81/2015 (fixed term, part time, on call, agency work, apprenticeship), the trial period of
D.Lgs. 104/2022 and the Civil Code on the trial, duties, waivers, notice and severance pay (*trattamento
di fine rapporto*, TFR).

Not modelled: public employers, except for the time to challenge a fixed term, and the sectors excluded by art. 29 of D.Lgs. 81/2015
(for both see `Labour.PartTime`). Where the law yields to
collective agreements, the functions give the rule of the law itself, unless they take the agreement as an argument.
A company-level or territorial agreement under art. 8 of D.L. 138/2011 may set aside, within its limits, the rules stated here on types of contract
and duties: see
`Labour.UnionRights`, `CompanyAgreement.bindsAll`.

Not for sports employment: artt. 19 to 29 of D.Lgs. 81/2015 on the fixed term and art. 2103 of the Code on duties do not apply there
(D.Lgs. 36/2021, art. 26), so that every answer on fixed terms and on higher duties below is wrong for it: see `Labour.SportsWork`,
`GeneralRule.applies` and `termStands`.

LEFT OUT DLGS:2015:81 19: another total duration set by collective agreements, seasonal activities, contracts of public bodies, private universities and research bodies (para. 5-bis)
LEFT OUT DLGS:2015:81 21: seasonal activities and the cases of collective agreements, exempt from the reasons and from the interval; innovative start-ups for four years
LEFT OUT DLGS:2015:81 23: research institutes and universities; what collective agreements set is an argument of `fixedTermLawful`
LEFT OUT DLGS:2015:81 31: collective agreements and exempt workers are in Labour/LabourSupply
LEFT OUT DLGS:2015:81 6: elastic clauses, their notice and compensation
LEFT OUT DLGS:2015:81 13: the allowance for a worker on call who promised to answer
LEFT OUT DLGS:2015:81 42: least duration, contents left to collective agreements, craft firms (own numbers in L. 443/1985), other shares of confirmed apprentices in collective agreements
LEFT OUT DLGS:2015:81 43: the school-based type of apprenticeship, its length, training and pay; only its wording on the age is used
LEFT OUT L:1966:604 6: the sixty days for the action after a conciliation or arbitration was refused or failed, new documents after the action
LEFT OUT DL:2018:87 1: the other changes of 2018, written into the articles used here; only the time to challenge and the contracts they do not reach are used
LEFT OUT DLGS:2022:104 7: the general limit of six months and shorter or better terms of collective agreements are in Labour/Trial
LEFT OUT RD:1942:262 2103: pacts against the article are in Labour/Trial
LEFT OUT RD:1942:262 2113: settlements reached in the conciliation procedures, which stand, are in Labour/Trial
LEFT OUT RD:1942:262 2120: another definition of yearly pay in collective agreements, and pay during suspensions; the pay is an input
LEFT OUT L:1982:297 3: pensions; only the contribution taken out of the severance pay is used
-/

namespace ItalianLaw.Labour.Contracts

open ItalianLaw.Core

/-! ## Fixed term: reasons and duration -/

/-- [DLGS:2015:81 art. 19] «a) nei casi previsti dai contratti collettivi di cui all'articolo 51; b) in
    assenza delle previsioni di cui alla lettera a), nei contratti collettivi applicati in azienda, e
    comunque entro il 31 dicembre 2026, per esigenze di natura tecnica, organizzativa o produttiva
    individuate dalle parti; b-bis) in sostituzione di altri lavoratori.» -/
inductive Ground where
  | none | collectiveAgreement | identifiedByParties | replacement
  deriving DecidableEq, Repr

/-- Whether the reason is good on the day that counts, given whether a collective agreement provides
    cases. The bans of art. 20 come first (`Setting.fixedTermForbidden`). The text does not say what must happen by the end
    of 2026, the conclusion of the contract or the end of its term: `on` is the day that the caller takes to count.
    [DLGS:2015:81 art. 19] «entro il 31 dicembre 2026» -/
def Ground.valid (agreementProvides : Bool) (on : Date) : Ground → Bool
  | .none => false
  | .collectiveAgreement => agreementProvides
  | .identifiedByParties => !agreementProvides && decide (on ≤ ⟨2026, 12, 31⟩)
  | .replacement => true

/-- Facts on which art. 20 forbids a fixed term, whatever the reason given for it. -/
structure Setting where
  replacesStrikers : Bool
  /-- Collective dismissals in the unit in the last six months, of workers with the same duties. -/
  recentCollectiveDismissal : Bool
  /-- One of the exceptions: replacement of absent workers, a worker from the mobility lists, or an initial
      duration of no more than three months. -/
  dismissalException : Bool
  /-- Suspension or shorter hours under the wage guarantee fund for workers with these duties. -/
  wageFund : Bool
  risksAssessed : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2015:81 art. 20] «L'apposizione di un termine alla durata di un contratto di lavoro subordinato non e'
    ammessa: a) per la sostituzione di lavoratori che esercitano il diritto di sciopero; b) presso unita'
    produttive nelle quali si e' proceduto, entro i sei mesi precedenti, a licenziamenti collettivi», «salvo che
    il contratto sia concluso per provvedere alla sostituzione di lavoratori assenti, per assumere lavoratori
    iscritti nelle liste di mobilita', o abbia una durata iniziale non superiore a tre mesi», «d) da parte di
    datori di lavoro che non hanno effettuato la valutazione dei rischi». «In caso di violazione dei divieti di
    cui al comma 1, il contratto si trasforma in contratto a tempo indeterminato.» -/
def Setting.fixedTermForbidden (s : Setting) : Bool :=
  s.replacesStrikers || (s.recentCollectiveDismissal && !s.dismissalException) || s.wageFund || !s.risksAssessed

/-- `replacement` is always a good reason by art. 19, yet strikers can never be replaced, not even for a day. -/
theorem strikers_never_replaced (s : Setting) (a : Bool) (on : Date) (h : s.replacesStrikers = true) :
    Ground.replacement.valid a on = true ∧ s.fixedTermForbidden = true := by
  simp [Ground.valid, Setting.fixedTermForbidden, h]

/-- FINDING: from 1 January 2027 the law itself leaves one reason, replacement. Where no collective
    agreement has provided cases, a business need of the employer can no longer carry a contract beyond
    twelve months; the parties' own power to name it ends with the year 2026. Seasonal activities and public bodies need
    no reason at all. -/
theorem only_replacement_from_2027 (on : Date) (h : (⟨2026, 12, 31⟩ : Date) < on) (g : Ground) :
    g.valid false on = true ↔ g = .replacement := by
  have : ¬ on ≤ (⟨2026, 12, 31⟩ : Date) := fun k => absurd (Date.lt_of_lt_of_le h k) (Int.lt_irrefl _)
  cases g <;> simp [Ground.valid, this]

/-- Steps in the relations between one employer and one worker for duties of the same level. Durations in
    whole months, the interval since the last expiry in days. `good` says that a valid reason of
    art. 19(1) is stated. -/
inductive Step where
  | contract (daysSinceExpiry months : Nat) (good : Bool)
  | extension (months : Nat) (good : Bool)
  deriving DecidableEq, Repr

/-- Where the relations stand while they are still for a fixed term. -/
structure Chain where
  total : Nat
  /-- Duration agreed at the beginning of the current contract, and with its extensions. -/
  initial : Nat
  current : Nat
  extensions : Nat
  deriving DecidableEq, Repr

/-- [DLGS:2015:81 art. 21] «Qualora il lavoratore sia riassunto a tempo determinato entro dieci giorni dalla
    data di scadenza di un contratto di durata fino a sei mesi, ovvero venti giorni dalla data di
    scadenza di un contratto di durata superiore a sei mesi, il secondo contratto si trasforma in
    contratto a tempo indeterminato.» -/
def coolingOffDays (months : Nat) : Nat := if months ≤ 6 then 10 else 20

/-- One more step; `none` when the relation becomes one for an indefinite term.
    [DLGS:2015:81 art. 19] «Al contratto di lavoro subordinato puo' essere apposto un termine di durata non
    superiore a dodici mesi. Il contratto puo' avere una durata superiore, ma comunque non eccedente i
    ventiquattro mesi, solo in presenza di almeno una delle seguenti condizioni» and «per effetto di una
    successione di contratti […] non puo' superare i ventiquattro mesi».
    [DLGS:2015:81 art. 21] «Il contratto puo' essere prorogato e rinnovato liberamente nei primi dodici mesi
    e, successivamente, solo in presenza delle condizioni di cui all'articolo 19, comma 1.» «solo quando
    la durata iniziale del contratto sia inferiore a ventiquattro mesi, e, comunque, per un massimo di
    quattro volte nell'arco di ventiquattro mesi a prescindere dal numero dei contratti». Reading adopted:
    the first twelve months are counted over all the relations together, and the duration that decides the interval
    includes the extensions. The total of twenty-four months is that of the law, [DLGS:2015:81 art. 19] «Fatte salve le diverse disposizioni
    dei contratti collettivi»; seasonal activities are outside it. Fixed-term missions through an agency for the same
    duties count towards it. Not for sports employment (`SportsWork.termStands`). -/
def Chain.next (c : Chain) : Step → Option Chain
  | .contract gap m good =>
      if (c.total = 0 ∨ coolingOffDays c.current < gap) ∧ (c.total + m ≤ 12 ∨ good = true) ∧
          c.total + m ≤ 24 then
        some ⟨c.total + m, m, m, c.extensions⟩
      else none
  | .extension m good =>
      if c.initial < 24 ∧ c.extensions < 4 ∧ (c.total + m ≤ 12 ∨ good = true) ∧ c.total + m ≤ 24 then
        some ⟨c.total + m, c.initial, c.current + m, c.extensions + 1⟩
      else none

def Chain.start : Chain := ⟨0, 0, 0, 0⟩

/-- The whole history; `none` as soon as one step converts the relation. -/
def history : List Step → Chain → Option Chain
  | [], c => some c
  | s :: l, c => (c.next s).bind (history l)

private theorem next_bounds (c d : Chain) (s : Step) (h : c.next s = some d) :
    d.total ≤ 24 ∧ (c.extensions ≤ 4 → d.extensions ≤ 4) := by
  cases s <;> simp only [Chain.next] at h <;> split at h <;>
    simp_all only [Option.some.injEq, reduceCtorEq] <;> subst h <;> simp only <;> omega

/-- **However the parties divide it**, a history that never converted lasts at most twenty-four months and
    has at most four extensions. -/
theorem fixed_term_bounds (l : List Step) (c d : Chain) (h : history l c = some d) (ht : c.total ≤ 24)
    (he : c.extensions ≤ 4) : d.total ≤ 24 ∧ d.extensions ≤ 4 := by
  induction l generalizing c with
  | nil => simp only [history, Option.some.injEq] at h; subst h; exact ⟨ht, he⟩
  | cons s l ih =>
      simp only [history, Option.bind_eq_some_iff] at h
      obtain ⟨e, h1, h2⟩ := h
      have := next_bounds c e s h1
      exact ih e h2 this.1 (this.2 he)

def Step.good : Step → Bool
  | .contract _ _ g | .extension _ g => g

/-- Without a reason the limit is twelve months, also over several contracts. -/
theorem twelve_months_without_reason (l : List Step) (c d : Chain) (h : history l c = some d)
    (ht : c.total ≤ 12) (hg : ∀ s ∈ l, s.good = false) : d.total ≤ 12 := by
  induction l generalizing c with
  | nil => simp only [history, Option.some.injEq] at h; subst h; exact ht
  | cons s l ih =>
      simp only [history, Option.bind_eq_some_iff] at h
      obtain ⟨e, h1, h2⟩ := h
      refine ih e h2 ?_ fun x hx => hg x (List.mem_cons_of_mem _ hx)
      have g := hg s List.mem_cons_self
      cases s <;> simp only [Step.good] at g <;> subst g <;> simp only [Chain.next] at h1 <;>
        split at h1 <;> simp_all <;> subst h1 <;> simp only <;> omega

/-- The full two years with four extensions and one renewal, and what a fifth extension does. -/
theorem full_history :
    let l := [.contract 0 6 false, .extension 3 false, .extension 3 false, .contract 21 4 true,
      .extension 4 true, .extension 2 true]
    history l .start = some ⟨22, 4, 10, 4⟩ ∧
    history (l ++ [.extension 2 true]) .start = none ∧
    history (l ++ [.contract 21 2 true]) .start = some ⟨24, 2, 2, 4⟩ := by decide

/-- Months the same person may work at the same place without a contract for an indefinite term with that
    firm: under art. 19(2), with the further contract of art. 19(3), and as a worker whom an agency
    employs permanently and sends there. [DLGS:2015:81 art. 19] «un ulteriore contratto a tempo determinato
    fra gli stessi soggetti, della durata massima di dodici mesi, puo' essere stipulato presso la
    direzione territoriale del lavoro» and «puo' svolgere periodi di missione a termine presso un
    medesimo utilizzatore […] per una durata complessiva, anche non continuativa e ulteriore rispetto a
    quella prevista dal comma 2, non superiore a trentasei mesi». `fixedTerm` takes in the fixed-term missions through an
    agency. These are the limits of the law itself: the first yields to «le diverse disposizioni dei contratti
    collettivi», the last holds «salvo che il contratto collettivo applicato dall'utilizzatore preveda un diverso limite
    temporale» (see `Labour.LabourSupply`), and seasonal activities are outside the first. -/
structure Presence where
  fixedTerm : Nat
  beforeLabourOffice : Nat
  agencyPermanent : Nat
  deriving DecidableEq, Repr

def Presence.lawful (p : Presence) : Prop :=
  p.fixedTerm ≤ 24 ∧ p.beforeLabourOffice ≤ 12 ∧ p.agencyPermanent ≤ 36

/-- FINDING: the limit of twenty-four months, meant to hold however long the interruptions,
    is one of three that add up. Where no collective agreement says otherwise, one firm may have the same person in the
    same duties for seventy-two months, three times the general limit, without ever employing them permanently itself. In
    the last thirty-six it is the agency that must employ them for an indefinite term.
    [DLGS:2015:81 art. 19] «indipendentemente dai periodi di interruzione tra un contratto e l'altro» -/
theorem seventy_two_months (p : Presence) (h : p.lawful) :
    p.fixedTerm + p.beforeLabourOffice + p.agencyPermanent ≤ 72 ∧ Presence.lawful ⟨24, 12, 36⟩ := by
  unfold Presence.lawful at *; simp only; omega

/-! ## Going on after the term, or starting again -/

/-- [DLGS:2015:81 art. 22] «Qualora il rapporto di lavoro continui oltre il trentesimo giorno in caso di
    contratto di durata inferiore a sei mesi, ovvero oltre il cinquantesimo giorno negli altri casi, il
    contratto si trasforma in contratto a tempo indeterminato dalla scadenza dei predetti termini.» -/
def toleratedDays (months : Nat) : Nat := if months < 6 then 30 else 50

def convertsByContinuing (months days : Nat) : Prop := toleratedDays months < days
def convertsByRehiring (months daysSinceExpiry : Nat) : Prop := daysSinceExpiry ≤ coolingOffDays months

/-- [DLGS:2015:81 art. 22] «una maggiorazione della retribuzione per ogni giorno di continuazione del
    rapporto pari al 20 per cento fino al decimo giorno successivo e al 40 per cento per ciascun giorno
    ulteriore». In basis points of a daily wage. -/
def continuationSupplement (days : Nat) : Nat := 2000 * min days 10 + 4000 * (days - 10)

/-- The whole tolerated time costs ten daily wages on a short contract, eighteen on a longer one. -/
theorem continuation_cost (months : Nat) :
    continuationSupplement (toleratedDays months) = if months < 6 then 10 * 10000 else 18 * 10000 := by
  unfold toleratedDays; split <;> decide

/-- FINDING: the law treats an employer who signs a new contract after the term worse than one who signs
    nothing. At every distance from the expiry up to the end of the cooling-off, a new written contract
    makes the relation permanent, while letting the worker simply go on for as many days does not; that only costs the
    supplement (`continuationSupplement`). Seasonal activities and the cases of collective agreements are free of the
    interval, and going on is tolerated only within the longest duration: [DLGS:2015:81 art. 22] «Fermi i limiti di durata
    massima di cui all'articolo 19» -/
theorem silence_beats_new_contract (months days : Nat) (h : days ≤ coolingOffDays months) :
    convertsByRehiring months days ∧ ¬ convertsByContinuing months days := by
  refine ⟨h, ?_⟩
  unfold convertsByContinuing toleratedDays; unfold coolingOffDays at h
  split <;> split at h <;> omega

/-- FINDING: a contract of exactly six months is short for art. 21 and long for art. 22, and so gets the more lenient rule of both.
    [DLGS:2015:81 art. 21, 22] «fino a sei mesi» «inferiore a sei mesi» -/
theorem six_months_is_short_and_long :
    (coolingOffDays 6 = coolingOffDays 5 ∧ coolingOffDays 6 < coolingOffDays 7) ∧
    (toleratedDays 6 = toleratedDays 7 ∧ toleratedDays 5 < toleratedDays 6) := by decide

/-- Whether the term is challenged in time: first in any writing (`challenged`), then by the action or the request for conciliation or arbitration
    sent to the other side (`filed`). Reading adopted, as in `Dismissal.challengedInTime`: the second limit runs from the challenge.
    `earlierRules`: the contract is one to which the changes of 2018 do not apply, so that the first limit is still 120 days: those of public
    administrations, of private universities, and of the research bodies and for the tasks of teaching and research that the note to art. 28 lists, as well as
    contracts concluded before that decree entered into force and neither extended nor renewed after 31 October 2018.
    [DLGS:2015:81 art. 28] «entro centottanta giorni dalla cessazione del singolo contratto. Trova altresi' applicazione il secondo comma del
    suddetto articolo 6.»
    [L:1966:604 art. 6] «L'impugnazione e' inefficace se non e' seguita, entro il successivo termine di centottanta giorni, dal deposito del ricorso
    nella cancelleria del tribunale in funzione di giudice del lavoro o dalla comunicazione alla controparte della richiesta di tentativo di
    conciliazione o arbitrato»
    [DL:2018:87 art. 1] for «centoventi giorni» now «centottanta giorni»; the changes «si applicano ai contratti di lavoro a
    tempo determinato stipulati successivamente alla data di entrata in vigore del presente decreto, nonche' ai rinnovi e alle proroghe
    contrattuali successivi al 31 ottobre 2018» and «non si applicano ai contratti stipulati dalle pubbliche amministrazioni» -/
def challengeInTime (earlierRules : Bool) (ended challenged filed : Date) : Prop :=
  challenged ≤ (Span.days (if earlierRules then 120 else 180)).lastDay ended ∧ filed ≤ (Span.days 180).lastDay challenged

instance (e : Bool) (a b c : Date) : Decidable (challengeInTime e a b c) := inferInstanceAs (Decidable (_ ∧ _))

/-- A challenge in time is lost if no action follows within the second limit. -/
theorem challenge_needs_action (e : Bool) (ended challenged filed : Date) (h : (Span.days 180).lastDay challenged < filed) :
    ¬ challengeInTime e ended challenged filed := by
  intro k
  exact absurd (Date.lt_of_lt_of_le h k.2) (Int.lt_irrefl _)

/-- [DLGS:2015:81 art. 28] «un'indennita' onnicomprensiva nella misura compresa tra un minimo di 2,5 e un
    massimo di 12 mensilita' dell'ultima retribuzione di riferimento per il calcolo del trattamento di
    fine rapporto» and «Resta ferma la possibilita' per il giudice di stabilire l'indennita' in misura
    superiore se il lavoratore dimostra di aver subito un maggior danno.» Tenths of a monthly pay;
    `awarded` and the proof of a greater loss are the court's. -/
def conversionIndemnityLawful (greaterLossProved : Bool) (tenthsOfMonth : Nat) : Prop :=
  25 ≤ tenthsOfMonth ∧ (tenthsOfMonth ≤ 120 ∨ greaterLossProved = true)

/-! ## Quotas -/

/-- `percent` of `permanent`, rounded to the unit. [DLGS:2015:81 art. 23, 31] «con un arrotondamento del
    decimale all'unita' superiore qualora esso sia eguale o superiore a 0,5» -/
def quota (percent permanent : Nat) : Nat := (permanent * percent + 50) / 100

/-- [DLGS:2015:81 art. 23] «non possono essere assunti lavoratori a tempo determinato in misura superiore al
    20 per cento del numero dei lavoratori a tempo indeterminato in forza al 1° gennaio dell'anno di
    assunzione» and «Per i datori di lavoro che occupano fino a cinque dipendenti e' sempre possibile
    stipulare un contratto di lavoro a tempo determinato.» -/
def fixedTermQuota (permanent employees : Nat) : Nat :=
  if employees ≤ 5 then max 1 (quota 20 permanent) else quota 20 permanent

/-- Whether the number of fixed-term workers is lawful. `agreement` is the number that a collective agreement allows, if one
    sets a limit of its own; `exempt` counts the workers hired in the cases that the article leaves out of the limit (new
    activities, start-ups, seasonal work, shows, replacement, workers over fifty, and others).
    [DLGS:2015:81 art. 23] «Salvo diversa disposizione dei contratti collettivi» -/
def fixedTermLawful (agreement : Option Nat) (permanent employees fixedTerm exempt : Nat) : Prop :=
  fixedTerm - exempt ≤
    match agreement with
    | none => fixedTermQuota permanent employees
    | some n => if employees ≤ 5 then max 1 n else n

instance (a : Option Nat) (p e f x : Nat) : Decidable (fixedTermLawful a p e f x) := by
  unfold fixedTermLawful; infer_instance

/-- The two limits for a firm that also uses agency workers for a fixed term; one that uses none is no *utilizzatore*,
    and only the first concerns it. These are the numbers of the law itself, which yields to the collective agreements that
    the user applies, and the exempt workers are not to be counted; agreements and exemptions are in
    `Labour.LabourSupply`. [DLGS:2015:81 art. 31] «Salva diversa previsione dei contratti collettivi applicati
    dall'utilizzatore» «fermo restando il limite disposto dall'articolo 23, il numero dei lavoratori
    assunti con contratto a tempo determinato ovvero con contratto di somministrazione a tempo determinato
    non puo' eccedere complessivamente il 30 per cento del numero dei lavoratori a tempo indeterminato in
    forza presso l'utilizzatore» -/
def temporaryStaffLawful (permanent employees fixedTerm agency : Nat) : Prop :=
  fixedTerm ≤ fixedTermQuota permanent employees ∧ (agency = 0 ∨ fixedTerm + agency ≤ quota 30 permanent)

instance (p e f a : Nat) : Decidable (temporaryStaffLawful p e f a) := by
  unfold temporaryStaffLawful; infer_instance

/-- The two limits leave agency workers at least a tenth of the permanent staff, less a rounding. -/
theorem agency_room (permanent employees : Nat) (h : 5 < employees) :
    permanent ≤ 10 * (quota 30 permanent - fixedTermQuota permanent employees) + 9 := by
  have : ¬ employees ≤ 5 := by omega
  simp only [fixedTermQuota, quota, this, ↓reduceIte]; omega

/-- An employer of up to five who uses no agency workers may always have one worker for a fixed term, whatever the number of
    permanent employees and whatever a collective agreement says. -/
theorem smallest_employer_may_hire (permanent employees : Nat) (a : Option Nat) (h : employees ≤ 5) :
    temporaryStaffLawful permanent employees 1 0 ∧ fixedTermLawful a permanent employees 1 0 := by
  cases a <;> simp [temporaryStaffLawful, fixedTermLawful, fixedTermQuota, h] <;> omega

/-- [DLGS:2015:81 art. 23] «al 20 per cento della retribuzione, per ciascun mese o frazione di mese superiore
    a quindici giorni di durata del rapporto di lavoro, se il numero dei lavoratori assunti in violazione
    del limite percentuale non e' superiore a uno» and «al 50 per cento della retribuzione […] se il
    numero dei lavoratori assunti in violazione del limite percentuale e' superiore a uno». The penalty
    for equal monthly pay and duration of all the workers in excess. -/
def quotaPenalty (excess monthlyPay months : Nat) : Nat :=
  excess * months * applyBpsFloor monthlyPay (if excess ≤ 1 then 2000 else 5000)

/-- The second worker in excess multiplies the penalty by five, not by two. -/
theorem second_worker_costs_fivefold (euro months : Nat) :
    quotaPenalty 2 (euro * 100) months = 5 * quotaPenalty 1 (euro * 100) months := by
  have h2 : applyBpsFloor (euro * 100) 5000 = euro * 50 := by unfold applyBpsFloor; omega
  have h1 : applyBpsFloor (euro * 100) 2000 = euro * 20 := by unfold applyBpsFloor; omega
  simp only [quotaPenalty, show ¬ (2 ≤ 1) by decide, Nat.le_refl, ↓reduceIte, h1, h2, Nat.one_mul]
  grind

/-! ## Part time and work on call -/

/-- Whether a private employer may ask for the supplementary hours when the collective agreement says nothing on them and sets no
    normal week shorter than the forty hours of the law (D.Lgs. 66/2003, art. 3). For the other cases, collective rules, a shorter
    week and public administrations, use `PartTime.Extra.lawful`.
    [DLGS:2015:81 art. 6] «entro i limiti dell'orario normale di lavoro» and, where the collective agreement
    is silent, «in misura non superiore al 25 per cento delle ore di lavoro settimanali concordate».
    Quarters of an hour. The worker may refuse for proven reasons of work, health, family or training. -/
def supplementaryLawful (agreedQuarters extraQuarters : Nat) : Prop :=
  agreedQuarters + extraQuarters ≤ 160 ∧ 4 * extraQuarters ≤ agreedQuarters

/-- Up to 32 agreed hours the quarter binds, from there on the normal week of 40 hours. -/
theorem supplementary_limit (h extra : Nat) (hh : h ≤ 40) :
    supplementaryLawful (4 * h) extra ↔ extra ≤ if h ≤ 32 then h else 160 - 4 * h := by
  unfold supplementaryLawful; split <;> omega

/-- [DLGS:2015:81 art. 13] «con soggetti con meno di 24 anni di eta', purche' le prestazioni lavorative siano
    svolte entro il venticinquesimo anno, e con piu' di 55 anni». Reading adopted: completed years, and
    «entro il venticinquesimo anno» until the twenty-fifth birthday. The upper limit is read as
    fifty-five years completed. -/
def onCallByAge (ageAtContract ageAtWork : Int) : Prop :=
  (ageAtContract < 24 ∧ ageAtWork < 25) ∨ 55 ≤ ageAtContract

/-- [DLGS:2015:81 art. 13] «per un periodo complessivamente non superiore a quattrocento giornate di
    effettivo lavoro nell'arco di tre anni solari», «con l'eccezione dei settori del turismo, dei pubblici esercizi e dello
    spettacolo» (`exemptSector`). -/
def onCallWithinDays (exemptSector : Bool) (daysInThreeYears : Nat) : Prop :=
  exemptSector = true ∨ daysInThreeYears ≤ 400

/-- The contract by age is no lasting relation for the young: work stops at twenty-five. -/
theorem young_on_call_ends (atContract atWork : Int) (h : atContract < 55) (w : 25 ≤ atWork) :
    ¬ onCallByAge atContract atWork := by unfold onCallByAge; omega

/-! ## Apprenticeship -/

/-- [DLGS:2015:81 art. 42] «non puo' superare il rapporto di 3 a 2 rispetto alle maestranze specializzate e
    qualificate», «Tale rapporto non puo' superare il 100 per cento per i datori di lavoro che occupano un
    numero di lavoratori inferiore a dieci unita'» and «o che comunque ne abbia in numero inferiore a tre,
    puo' assumere apprendisti in numero non superiore a tre». Craft firms have numbers of their own: «non si applicano alle
    imprese artigiane» -/
def maxApprentices (qualified employees : Nat) : Nat :=
  if qualified < 3 then 3 else if employees < 10 then qualified else 3 * qualified / 2

/-- One more qualified worker never reduces the number of apprentices allowed. -/
theorem apprentices_monotone (q q' e : Nat) (h : q ≤ q') : maxApprentices q e ≤ maxApprentices q' e := by
  unfold maxApprentices; (repeat' split) <;> omega

/-- [DLGS:2015:81 art. 44] «i soggetti di eta' compresa tra i 18 e i 29 anni», with a vocational
    qualification «a partire dal diciassettesimo anno di eta'». Reading adopted: until the thirtieth
    birthday, since for another type the birthday is named: [DLGS:2015:81 art. 43] «fino al
    compimento dei 25». The seventeenth year begins on
    the sixteenth birthday, but the words are also used for the age of seventeen; the text does not decide, and
    `yearBegun` chooses the first reading. -/
def professionalApprenticeAge (age : Int) (qualification yearBegun : Bool) : Prop :=
  (if qualification then (if yearBegun then 16 else 17) else 18) ≤ age ∧ age ≤ 29

/-- [DLGS:2015:81 art. 42] «di almeno il 20 per cento degli apprendisti dipendenti dallo stesso datore di
    lavoro» for employers «che occupano almeno cinquanta dipendenti», and «e' in ogni caso consentita
    l'assunzione di un apprendista». Only for the professionalising type, over the last thirty-six months. The relations that ended
    during the trial, by resignation or for just cause are not to be counted in `ended`; national collective agreements may set
    other limits. -/
def mayHireApprentices (employees ended confirmed hiring : Nat) : Prop :=
  employees < 50 ∨ ended ≤ 5 * confirmed ∨ hiring ≤ 1

/-! ## Trial period -/

/-- Days of trial in a contract for a fixed term, where no collective agreement is more favourable. [DLGS:2022:104 art. 7] «la durata del periodo di prova e'
    stabilita in un giorno di effettiva prestazione per ogni quindici giorni di calendario a partire dalla
    data di inizio del rapporto di lavoro. In ogni caso la durata del periodo di prova non puo' essere
    inferiore a due giorni ne' superiore a quindici giorni, per i rapporti di lavoro aventi durata non
    superiore a sei mesi, e a trenta giorni, per quelli aventi durata superiore a sei mesi e inferiore a
    dodici mesi». Reading adopted: only full periods of fifteen days count. From twelve months on there is no maximum in days, but
    the general one of six months holds, which is not applied here since it is counted in months (see
    `Trial.longestTrialMonths`): «questo non puo' essere superiore a sei mesi, salva la durata inferiore prevista dalle
    disposizioni dei contratti collettivi» -/
def trialDays (calendarDays months : Nat) : Nat :=
  let byRatio := max 2 (calendarDays / 15)
  if months ≤ 6 then min 15 byRatio else if months < 12 then min 30 byRatio else byRatio

/-- FINDING: both maxima are dead letters. No contract of six months reaches fifteen days of trial by the
    ratio of one to fifteen, nor any contract under twelve months thirty; the most are twelve and
    twenty-four. (A month has at most 31 days.) -/
theorem trial_caps_never_bind (days months : Nat) (h : days ≤ 31 * months) (hm : months < 12) :
    trialDays days months = max 2 (days / 15) ∧ trialDays days months ≤ 24 ∧
      (months ≤ 6 → trialDays days months ≤ 12) := by
  simp only [trialDays]; split <;> (try split) <;> omega

/-- Two years, the longest fixed term of the law, give forty-eight days of work, well under the six months of art. 7(1); a
    contract under twelve months always gives fewer than thirty. -/
theorem long_fixed_term_trial :
    trialDays 730 24 = 48 ∧ ∀ days months, months < 12 → days ≤ 31 * months → trialDays days months < 30 := by
  refine ⟨by decide, fun d m hm h => ?_⟩
  have := (trial_caps_never_bind d m h hm).2.1
  omega

/-! ## Duties and waivers -/

/-- [RD:1942:262 art. 2103] «l'assegnazione diviene definitiva, salvo diversa volonta' del lavoratore, ove la
    medesima non abbia avuto luogo per ragioni sostitutive di altro lavoratore in servizio, dopo il
    periodo fissato dai contratti collettivi o, in mancanza, dopo sei mesi continuativi» -/
def higherDutiesPermanent (agreementMonths : Option Nat) (continuousMonths : Nat)
    (replacesColleague workerRefuses : Bool) : Prop :=
  agreementMonths.getD 6 ≤ continuousMonths ∧ replacesColleague = false ∧ workerRefuses = false

/-- [RD:1942:262 art. 2113] «entro sei mesi dalla data di cessazione del rapporto o dalla data della rinunzia
    o della transazione, se queste sono intervenute dopo la cessazione medesima». Reading adopted: a
    waiver on the last day counts from that day all the same. -/
def waiverChallengeUntil (relationEnded waiver : Date) : Date :=
  (Span.months 6).lastDay (Date.max relationEnded waiver)

/-- A waiver signed during the relation is open to challenge until six months after its end, whenever it
    was signed: time does not run against the worker who still depends on the employer. -/
theorem waiver_time_does_not_run (ended waiver : Date) (h : waiver < ended) :
    waiverChallengeUntil ended waiver = (Span.months 6).lastDay ended := by
  have : ¬ ended ≤ waiver := fun k => absurd (Date.lt_of_lt_of_le h k) (Int.lt_irrefl _)
  simp [waiverChallengeUntil, Date.max, this]

/-! ## Severance pay (TFR) -/

/-- [RD:1942:262 art. 2118] «un'indennita' equivalente all'importo della retribuzione che sarebbe spettata
    per il periodo di preavviso», for `days` of notice out of `daysPerMonth`. The length of notice comes from collective
    agreements, usages or equity and is an input; the text gives neither the days of a month nor a rounding, so that
    both are the caller's. -/
def noticeIndemnity (monthlyPay days daysPerMonth : Nat) (mode : RoundingMode) : Nat :=
  divRound (monthlyPay * days) daysPerMonth mode

/-- [RD:1942:262 art. 2120] «computandosi come mese intero le frazioni di mese uguali o superiori a 15
    giorni» -/
def serviceMonths (months extraDays : Nat) : Nat := if 15 ≤ extraDays then months + 1 else months

/-- One year of service: the pay in cents and the increase in the consumer price index from December to
    December, in basis points. A fall of the index is no increase and is entered as zero.
    [RD:1942:262 art. 2120] «dal 75 per cento dell'aumento dell'indice dei prezzi al consumo per le famiglie
    di operai ed impiegati, accertato dall'ISTAT, rispetto al mese di dicembre dell'anno precedente» -/
structure Year where
  pay : Nat
  inflation : BasisPoints
  deriving DecidableEq, Repr

/-- Numerator of the revaluation over 40000. [RD:1942:262 art. 2120] «un tasso costituito dall'1,5 per cento
    in misura fissa e dal 75 per cento dell'aumento dell'indice dei prezzi al consumo» -/
def revaluation (inflation : BasisPoints) : Nat := 40600 + 3 * inflation

/-- The numerator is the rate of the Code: `1 + 0.015 + 0.75 i`, with everything over 40000. -/
theorem revaluation_is_the_rate (i : Nat) : revaluation i * 10000 = 40000 * (10000 + 150) + 40000 * (75 * i) / 100 := by
  unfold revaluation; omega

/-- The fund after the given years, the earliest first, as an exact numerator over `27 · 40000ⁿ`.
    [RD:1942:262 art. 2120] «sommando per ciascun anno di servizio una quota pari e comunque non superiore
    all'importo della retribuzione dovuta per l'anno stesso divisa per 13,5» and «con esclusione della
    quota maturata nell'anno, e' incrementato, su base composta, al 31 dicembre di ogni anno». The years
    are whole; `fractionQuota` gives the quota of a shorter one. -/
def fund : List Year → Nat × Nat
  | l => l.foldl (fun (num, scale) y => (num * revaluation y.inflation + 2 * y.pay * (scale * 40000),
      scale * 40000)) (0, 1)

/-- Payable amount in cents, rounded once at the end. The Code states no rounding: the mode is the
    caller's choice. -/
def severancePay (l : List Year) (mode : RoundingMode) : Nat :=
  let (num, scale) := fund l
  divRound num (27 * scale) mode

/-- [RD:1942:262 art. 2120] «La quota e' proporzionalmente ridotta per le frazioni di anno». -/
def fractionQuota (yearlyPay months : Nat) (mode : RoundingMode) : Nat :=
  divRound (2 * yearlyPay * months) (27 * 12) mode

/-- One year's quota after the contribution of the employer has been taken out of it, over 5400.
    [L:1982:297 art. 3] «nella misura dello 0,30 per cento della retribuzione imponibile», «nella misura
    ulteriore dello 0,20 per cento della retribuzione imponibile» and «I datori di lavoro detraggono per
    ciascun lavoratore l'importo della contribuzione aggiuntiva di cui al comma precedente dall'ammontare
    della quota del trattamento di fine rapporto». Simplification: the pay on which contributions are due is
    the pay that counts for the TFR. The functions below give the amount before this deduction; for the
    amount after it, use it on the pay of each year. -/
def netQuotaTimes5400 (yearlyPay : Nat) : Nat := 373 * yearlyPay

/-- The quota that really accrues is 6.91 per cent of the pay, not the 7.41 of the Code: the deduction takes
    more than a twentieth of it, and art. 2120 says nothing of that. -/
theorem net_quota (pay : Nat) :
    netQuotaTimes5400 pay + 27 * pay = 400 * pay ∧ 400 * (27 * pay) = 5400 * (2 * pay) ∧
    (0 < pay → 400 * pay < 20 * (27 * pay)) := by
  unfold netQuotaTimes5400; omega

/-- The quota of the year is not revalued in that year: inflation in the year of entry changes nothing. -/
theorem first_year_not_revalued (pay i : Nat) (mode : RoundingMode) :
    severancePay [⟨pay, i⟩] mode = divRound (2 * pay * 40000) (27 * 40000) mode := by
  simp [severancePay, fund]

/-- The fund is worth at least the plain sum of the yearly quotas (pay divided by 13.5). -/
theorem fund_at_least_quotas (l : List Year) :
    2 * (l.map Year.pay).sum * (fund l).2 ≤ (fund l).1 := by
  suffices h : ∀ l : List Year, ∀ n s t : Nat, 2 * t * s ≤ n →
      let r := l.foldl (fun (p : Nat × Nat) (y : Year) =>
        (p.1 * revaluation y.inflation + 2 * y.pay * (p.2 * 40000), p.2 * 40000)) (n, s)
      2 * (t + (l.map Year.pay).sum) * r.2 ≤ r.1 by
    have := h l 0 1 0 (by omega)
    simpa [fund] using this
  intro l
  induction l with
  | nil => intro n s t h; simpa using h
  | cons y l ih =>
      intro n s t h
      have step : 2 * (t + y.pay) * (s * 40000) ≤
          n * revaluation y.inflation + 2 * y.pay * (s * 40000) := by
        have e1 : 2 * (t + y.pay) * (s * 40000) = 2 * t * s * 40000 + 2 * y.pay * (s * 40000) := by
          rw [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc (2 * t)]
        have e2 : 2 * t * s * 40000 ≤ n * revaluation y.inflation :=
          Nat.mul_le_mul h (by unfold revaluation; omega)
        omega
      have := ih _ _ _ step
      simpa [Nat.add_assoc] using this

/-- **When severance pay keeps its value.** A year of inflation `i` multiplies prices by `1 + i`; the fund
    keeps up exactly when inflation is at most 6 per cent. Above that the worker loses real value, below
    it he gains. -/
theorem keeps_real_value_iff (fundBefore i : Nat) (h : 0 < fundBefore) :
    fundBefore * (40000 + 4 * i) ≤ fundBefore * revaluation i ↔ i ≤ 600 := by
  rw [Nat.mul_le_mul_left_iff h]; unfold revaluation; omega

/-- [RD:1942:262 art. 2120] «Il prestatore di lavoro, con almeno otto anni di servizio presso lo stesso datore
    di lavoro, puo' chiedere, in costanza di rapporto di lavoro, una anticipazione non superiore al 70 per
    cento» and «L'anticipazione puo' essere ottenuta una sola volta nel corso del rapporto di lavoro». The
    purposes (extraordinary health care, first home) are a separate condition. Agreements may be better: «Condizioni di
    miglior favore possono essere previste dai contratti collettivi o da patti individuali.» -/
def advanceLimit (accrued serviceYears : Nat) (alreadyObtained admittedPurpose : Bool) : Nat :=
  if 8 ≤ serviceYears ∧ alreadyObtained = false ∧ admittedPurpose = true then applyBpsFloor accrued 7000 else 0

theorem advance_leaves_thirty_percent (accrued years : Nat) (o p : Bool) :
    3 * accrued ≤ 10 * (accrued - advanceLimit accrued years o p) := by
  unfold advanceLimit applyBpsFloor; split <;> omega

/-- [RD:1942:262 art. 2120] «Le richieste sono soddisfatte annualmente entro i limiti del 10 per cento degli
    aventi titolo, di cui al precedente comma, e comunque del 4 per cento del numero totale dei
    dipendenti.» Reading adopted: a fraction of a request is no request. -/
def advancesPerYear (entitled employees : Nat) : Nat := min (entitled * 10 / 100) (employees * 4 / 100)

/-- FINDING: if a fraction of a request is no request, then in a firm of fewer than twenty-five employees, or with fewer than
    ten entitled, no request ever has to be met: the limits of art. 2120 come to less than one, and the right to an
    advance exists only in larger firms unless a more favourable agreement grants it. -/
theorem no_advance_in_small_firms (entitled employees : Nat) :
    advancesPerYear entitled employees = 0 ↔ entitled < 10 ∨ employees < 25 := by
  unfold advancesPerYear; omega

end ItalianLaw.Labour.Contracts
