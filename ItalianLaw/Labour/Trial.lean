import ItalianLaw.Labour.Contracts
import ItalianLaw.Labour.Dismissal

/-!
# Clauses of a contract of employment

Trial period, leaving with and without notice, waivers and settlements, pacts on duties, second jobs, unpredictable work.
Text: Civil Code, artt. 2094–2119; D.Lgs. 27 June 2022, n. 104, artt. 7–10; L. 15 July 1966, n. 604, art. 10.

COVERS RD:1942:262 2094-2119
COVERS DLGS:2022:104 7-10
COVERS L:1966:604 10
LEFT OUT L:1990:428 47: only the cases in which it takes back art. 2112 are marked (`special`); notice to the unions, collective contracts, individual agreements and precedence in hiring are in Business/BusinessTransfer
LEFT OUT RD:1942:262 2094: notion of employee, whose signs (subordination, direction) are for the court
LEFT OUT RD:1942:262 2101, 2102: piecework rates and share in profits; how pay is computed, not whether the agreement stands
LEFT OUT RD:1942:262 2104, 2105, 2106: diligence, loyalty and discipline; art. 2105 is in Business/NonCompetition
LEFT OUT RD:1942:262 2107: refers to special laws for the hours; see Labour/WorkingTime
LEFT OUT RD:1942:262 2111: military service; the contract ends by law, not by agreement
LEFT OUT RD:1942:262 2114, 2116, 2117: social insurance and its funds; benefits towards the institutions, not clauses of the contract

Several articles of the Code refer to *norme corporative*. What takes their place today these articles do not say: where they
count, whether there is such a rule is an input. The length of trial in a contract for a fixed term, the higher duties, the
notice indemnity and the last day to challenge a waiver are defined in `Labour.Contracts`.
-/

namespace ItalianLaw.Labour.Trial

open ItalianLaw.Core

/-! ## The trial period -/

/-- The trial agreed in a contract with a private employer. -/
structure TrialClause where
  written : Bool
  /-- A rule of the category that dispenses with writing. -/
  writingDispensed : Bool
  /-- The contract renews an earlier one for the same duties. -/
  renewalSameDuties : Bool
  deriving DecidableEq, Repr

/-- Whether there may be a trial at all. What an oral trial is worth the text does not say.
    [RD:1942:262 art. 2096] «Salvo diversa disposizione delle norme corporative, l'assunzione del prestatore di lavoro per un
    periodo di prova deve risultare da atto scritto.»
    [DLGS:2022:104 art. 7] «In caso di rinnovo di un contratto di lavoro per lo svolgimento delle stesse mansioni, il rapporto
    di lavoro non puo' essere soggetto ad un nuovo periodo di prova.» -/
def TrialClause.admitted (c : TrialClause) : Bool := (c.written || c.writingDispensed) && !c.renewalSameDuties

/-- Longest trial in months; `agreement`: the shorter limit of a collective agreement. `none` for domestic service under
    L. 339/1958, whose own shorter limits are in `DomesticWork.trialWithinAct`.
    [DLGS:2022:104 art. 7] «questo non puo' essere superiore a sei mesi, salva la durata inferiore prevista dalle
    disposizioni dei contratti collettivi». Public employers follow another act: «Per le pubbliche amministrazioni continua ad
    applicarsi l'articolo 17 del d.P.R. 9 maggio 1994, n. 487.» -/
def longestTrialMonths (domestic : Bool) (agreement : Option Nat) : Option Nat :=
  if domestic then none else some (min 6 (agreement.getD 6))

/-- Longest trial of a contract for a fixed term, in days of work. [DLGS:2022:104 art. 7] «Fatte salve le disposizioni piu'
    favorevoli della contrattazione collettiva, la durata del periodo di prova e' stabilita in un giorno di effettiva
    prestazione per ogni quindici giorni di calendario a partire dalla data di inizio del rapporto di lavoro.» Reading adopted:
    a shorter trial is the more favourable one. The six months of `longestTrialMonths` hold for these contracts too. -/
def longestFixedTermTrial (calendarDays months : Nat) (agreementDays : Option Nat) : Nat :=
  let byLaw := Contracts.trialDays calendarDays months
  min byLaw (agreementDays.getD byLaw)

/-- Whether an agreed trial keeps within the limits; `fixedTerm` gives the calendar days and months of the contract. What
    becomes of a longer trial the text does not say. `none` for domestic service, as in `longestTrialMonths`. -/
def trialLengthLawful (domestic : Bool) (fixedTerm : Option (Nat × Nat)) (agreementMonths agreementDays : Option Nat)
    (agreedMonths agreedWorkDays : Nat) : Option Bool :=
  (longestTrialMonths domestic agreementMonths).map fun most =>
    decide (agreedMonths ≤ most) && match fixedTerm with
      | none => true
      | some (days, months) => decide (agreedWorkDays ≤ longestFixedTermTrial days months agreementDays)

/-- A collective agreement can shorten the trial, never lengthen it. -/
theorem agreement_only_shortens (a : Option Nat) (d m : Nat) :
    (∃ n, longestTrialMonths false a = some n ∧ n ≤ 6) ∧ longestFixedTermTrial d m a ≤ Contracts.trialDays d m :=
  ⟨⟨_, rfl, Nat.min_le_left _ _⟩, Nat.min_le_left _ _⟩

/-- A contract for one year has a trial of at most 24 days of work, one for an indefinite time of six months. -/
theorem one_year_trial :
    longestFixedTermTrial 365 12 none = 24 ∧ trialLengthLawful false none none none 6 0 = some true ∧
    trialLengthLawful false (some (365, 12)) none none 2 40 = some false := by decide

/-- End of the trial, in days from the start. [DLGS:2022:104 art. 7] «In caso di sopravvenienza di eventi, quali malattia,
    infortunio, congedo di maternita' o paternita' obbligatori, il periodo di prova e' prolungato in misura corrispondente alla
    durata dell'assenza.» -/
def trialEnd (agreedEnd absence : Nat) : Nat := agreedEnd + absence

/-! ## Leaving -/

/-- Category of the worker. [RD:1942:262 art. 2095] «I prestatori di lavoro subordinato si distinguono in dirigenti, quadri,
    impiegati e operai» -/
inductive Category where
  | executive | middleManager | clerk | manualWorker
  deriving DecidableEq, Repr

/-- Whether L. 604/1966 protects against dismissal on day `day` of the relation; `sixMonths` is the day on which six months
    are over. [L:1966:604 art. 10] «Le norme della presente legge si applicano nei confronti dei prestatori di lavoro che
    rivestano la qualifica di impiegato e di operaio, ai sensi dell'articolo 2095 del Codice civile e, per quelli assunti in
    prova, si applicano dal momento in cui l'assunzione diviene definitiva e, in ogni caso, quando sono decorsi sei mesi
    dall'inizio del rapporto di lavoro.» By judgments 14/1970, 169/1973, 96/1987 and 41/1991, printed in its notes, apprentices
    and crews of ships and aircraft are protected too. The article does not name the *quadri*, but another act gives them the rules on
    clerks: [L:1985:190 art. 2] «Salvo diversa espressa disposizione, ai lavoratori di cui al comma 1 si applicano le norme riguardanti la
    categoria degli impiegati.» Only category and trial are looked at here, for a relation of indefinite duration; domestic service, workers
    with a pension and stability assured elsewhere are in `Dismissal.Relation.needs`. -/
def protectedFromDismissal (c : Category) (trialUntil : Option Nat) (sixMonths day : Nat) : Option Bool :=
  match c with
  | .executive => some false
  | .middleManager | .clerk | .manualWorker =>
      some (match trialUntil with
        | none => true
        | some e => decide (e ≤ day) || decide (sixMonths ≤ day))

/-- FINDING: a trial prolonged for absence can outlast the freedom that it is meant to give. From the end of the sixth month
    the act on dismissals applies in every case, though the trial still runs and art. 2096 lets each party leave freely.
    [L:1966:604 art. 10] «in ogni caso» -/
theorem prolonged_trial_is_protected (six absence day : Nat) (h : six ≤ day) (hd : day < trialEnd six absence) :
    day < trialEnd six absence ∧ protectedFromDismissal .clerk (some (trialEnd six absence)) six day = some true := by
  refine ⟨hd, ?_⟩
  simp [protectedFromDismissal, h]

/-- The answer is the same as that of `Dismissal.Relation.inCategory` for a worker whose trial is over: all but executives. -/
theorem all_but_executives_protected (c : Category) (six day : Nat) :
    protectedFromDismissal c none six day = some true ↔ c ≠ .executive := by
  cases c <;> simp [protectedFromDismissal]

/-- Where the relation stands. -/
inductive Phase where
  /-- `leastTimeRuns`: a least time was agreed for the trial and is not over. -/
  | trial (leastTimeRuns : Bool)
  | fixedTerm
  | indefinite
  deriving DecidableEq, Repr

inductive Exit where
  | free
  /-- Free, but whoever leaves owes the other party the pay of the notice period. -/
  | withIndemnity
  | notAllowed
  deriving DecidableEq, Repr

/-- What it takes for either party to leave. For the indemnity that the employer owes to a worker who leaves for just cause see
    `Dismissal.owesNotice`; for the employer the protection against dismissal comes on top.
    [RD:1942:262 art. 2096] «Durante il periodo di prova ciascuna delle parti puo' recedere dal contratto, senza obbligo di
    preavviso o d'indennita'. Se pero' la prova e' stabilita per un tempo minimo necessario, la facolta' di recesso non puo'
    esercitarsi prima della scadenza del termine.» By judgment 189/1980 the worker keeps the severance pay.
    [RD:1942:262 art. 2118] «Ciascuno dei contraenti puo' recedere dal contratto di lavoro a tempo indeterminato, dando il
    preavviso nel termine e nei modi stabiliti dalle norme corporative, dagli usi o secondo equita'.»
    [RD:1942:262 art. 2119] «Ciascuno dei contraenti puo' recedere dal contratto prima della scadenza del termine, se il
    contratto e' a tempo determinato, o senza preavviso, se il contratto e' a tempo indeterminato, qualora si verifichi una
    causa che non consenta la prosecuzione, anche provvisoria, del rapporto.» The liquidation of the business is no such cause.
    Reading adopted: just cause frees also during the least time of a trial. -/
def leaving (p : Phase) (noticeGiven : Bool) (cause : Finding) : Option Exit :=
  match p with
  | .trial false => some .free
  | .trial true | .fixedTerm => cause.decide .free .notAllowed
  | .indefinite => if noticeGiven then some .free else cause.decide .free .withIndemnity

/-- Only a contract for an indefinite time can be left with money alone; notice does not open the door of a fixed term. -/
theorem fixed_term_binds (n : Bool) :
    leaving .fixedTerm n .denied = some .notAllowed ∧ leaving .indefinite n .denied ≠ some .notAllowed := by
  cases n <;> decide

/-- Whether notice may be made to run during annual leave. [RD:1942:262 art. 2109] «Non puo' essere computato nelle ferie il
    periodo di preavviso indicato nell'art. 2118.» -/
def noticeRuns (onAnnualLeave : Bool) : Bool := !onAnnualLeave

/-- Whether the employer may end the contract for absence through accident, illness, pregnancy or childbirth, after `absent`
    days; the length of the protected time comes from laws, usages or fairness and is an input.
    [RD:1942:262 art. 2110] «l'imprenditore ha diritto di recedere dal contratto a norma dell'art. 2118, decorso il periodo
    stabilito dalla legge, dalle norme corporative, dagli usi o secondo equita'» -/
def mayEndForAbsence (protectedDays absent : Nat) : Prop := protectedDays ≤ absent

/-! ## Waivers and settlements -/

structure Waiver where
  /-- The rights given up come from rules of law or collective agreements that the parties cannot set aside. -/
  mandatoryRights : Bool
  /-- Relation of art. 409 of the Code of Civil Procedure: employment, but also agency and other continuous personal work. -/
  labourRelation : Bool
  /-- Made in one of the conciliations that the article names. -/
  conciliation : Bool
  deriving DecidableEq, Repr

/-- The worker's challenge: when, and whether in writing. -/
structure Challenge where
  day : Date
  written : Bool
  deriving DecidableEq, Repr

/-- Whether the article makes the waiver invalid.
    [RD:1942:262 art. 2113] «Le rinunzie e le transazioni, che hanno per oggetto diritti del prestatore di lavoro derivanti da
    disposizioni inderogabili della legge e dei contratti o accordi collettivi concernenti i rapporti di cui all'articolo 409 del
    codice di procedura civile, non sono valide.» «Le disposizioni del presente articolo non si applicano alla conciliazione
    intervenuta ai sensi degli articoli 185, 410, 411, 412-ter e 412-quater del codice di procedura civile.»
    [RD:1940:1443 art. 409] «rapporti di agenzia, di rappresentanza commerciale ed altri rapporti di collaborazione che si
    concretino in una prestazione di opera continuativa e coordinata, prevalentemente personale»; and farm contracts, «salva la
    competenza delle sezioni specializzate agrarie» -/
def Waiver.invalid (w : Waiver) : Bool := w.mandatoryRights && w.labourRelation && !w.conciliation

/-- Whether the waiver stands in the end. [RD:1942:262 art. 2113] «L'impugnazione deve essere proposta, a pena di decadenza,
    entro sei mesi» and «con qualsiasi atto scritto, anche stragiudiziale, del lavoratore idoneo a renderne nota la volonta'» -/
def Waiver.stands (w : Waiver) (relationEnded waived : Date) (challenge : Option Challenge) : Bool :=
  !w.invalid || match challenge with
    | none => true
    | some c => !(c.written && decide (c.day ≤ Contracts.waiverChallengeUntil relationEnded waived))

/-- Without a written challenge in time even an invalid waiver stands. -/
theorem unchallenged_waiver_stands (w : Waiver) (e d : Date) : w.stands e d none = true := by
  simp [Waiver.stands]

/-- A waiver falls exactly when it is invalid and challenged in writing and in time. -/
theorem waiver_falls_iff (w : Waiver) (e d : Date) (c : Challenge) :
    w.stands e d (some c) = false ↔
      w.invalid = true ∧ c.written = true ∧ c.day ≤ Contracts.waiverChallengeUntil e d := by
  simp [Waiver.stands]

/-! ## Pacts on duties, pay and contributions -/

/-- A move to duties of a lower level. -/
structure LowerDuties where
  /-- A change of the organisation touches the post, or a collective agreement provides the case. -/
  admittedCase : Bool
  sameLegalCategory : Bool
  writtenNotice : Bool
  levelAndPayKept : Bool
  deriving DecidableEq, Repr

/-- Whether the employer may impose it. [RD:1942:262 art. 2103] «In caso di modifica degli assetti organizzativi aziendali che
    incide sulla posizione del lavoratore, lo stesso puo' essere assegnato a mansioni appartenenti al livello di inquadramento
    inferiore purche' rientranti nella medesima categoria legale.» «il mutamento di mansioni e' comunicato per iscritto, a pena
    di nullita', e il lavoratore ha diritto alla conservazione del livello di inquadramento e del trattamento retributivo in
    godimento, fatta eccezione per gli elementi retributivi collegati a particolari modalita' di svolgimento della precedente
    prestazione lavorativa» -/
def LowerDuties.imposable (d : LowerDuties) : Bool :=
  d.admittedCase && d.sameLegalCategory && d.writtenNotice && d.levelAndPayKept

/-- Whether an individual agreement that lowers duties, category, level or pay stands; `interest` of the worker in keeping the
    job, learning another trade or better conditions of life. [RD:1942:262 art. 2103] «Nelle sedi di cui all'articolo 2113,
    quarto comma, o avanti alle commissioni di certificazione, possono essere stipulati accordi individuali di modifica delle
    mansioni, della categoria legale e del livello di inquadramento e della relativa retribuzione, nell'interesse del
    lavoratore» and «Salvo che ricorrano le condizioni di cui al secondo e al quarto comma e fermo quanto disposto al sesto
    comma, ogni patto contrario e' nullo.» For higher duties, which become permanent «salvo diversa volonta' del lavoratore», see
    `Contracts.higherDutiesPermanent`. -/
def loweringPactStands (protectedVenue : Bool) (interest : Finding) : Option Bool :=
  if protectedVenue then interest.decide true false else some false

/-- An agreement signed at the office is void even if it is in the interest of the worker. -/
theorem venue_is_decisive (f : Finding) : loweringPactStands false f = some false := rfl

/-- Whether a transfer to another unit is allowed; a clause that frees the employer from the reasons is void.
    [RD:1942:262 art. 2103] «Il lavoratore non puo' essere trasferito da un'unita' produttiva ad un'altra se non per comprovate
    ragioni tecniche, organizzative e produttive.» -/
def transferAllowed (provenReasons : Finding) : Option Bool := provenReasons.decide true false

/-- Whether the court fixes the pay. [RD:1942:262 art. 2099] «In mancanza di norme corporative o di accordo tra le parti, la
    retribuzione e' determinata dal giudice» -/
def courtFixesPay (ruleExists agreed : Bool) : Bool := !ruleExists && !agreed

/-- Whether pay must be by the piece. [RD:1942:262 art. 2100] «quando, in conseguenza dell'organizzazione del lavoro, e'
    vincolato all'osservanza di un determinato ritmo produttivo, o quando la valutazione della sua prestazione e' fatta in base
    al risultato delle misurazioni dei tempi di lavorazione» -/
def pieceworkRequired (boundToPace assessedByTiming : Bool) : Bool := boundToPace || assessedByTiming

/-- Whether a clause on the pay of an hour of overtime, or of night work outside regular shifts, respects the Code, which asks
    for more than the ordinary pay but not how much. [RD:1942:262 art. 2108] «il prestatore di lavoro deve essere compensato per
    le ore straordinarie con un aumento di retribuzione rispetto a quella dovuta per il lavoro ordinario» -/
def extraHourPayLawful (ordinary extra : NatCents) : Prop := ordinary < extra

/-- [RD:1942:262 art. 2115] «E' nullo qualsiasi patto diretto ad eludere gli obblighi relativi alla previdenza o
    all'assistenza.» The shares of the two parties may differ: «Salvo diverse disposizioni della legge o delle norme corporative,
    l'imprenditore e il prestatore di lavoro contribuiscono in parti eguali» and the employer pays both, «salvo il diritto di
    rivalsa secondo le leggi speciali». -/
def contributionPactVoid (meantToEludeContributions : Bool) : Bool := meantToEludeContributions

/-- Whether a contract made against the rules on job placement can still be annulled. Only the public prosecutor may ask.
    [RD:1942:262 art. 2098] «puo' essere annullato, salva l'applicazione delle sanzioni penali. La domanda di annullamento e'
    proposta dal pubblico ministero, su denunzia dell'ufficio di collocamento, entro un anno dalla data dell'assunzione» -/
def placementAnnulmentInTime (byProsecutor : Bool) (hired asked : Date) : Prop :=
  byProsecutor = true ∧ asked ≤ (Span.years 1).lastDay hired

/-! ## When the business changes hands

For a business in insolvency proceedings art. 47 of L. 428/1990 takes back parts of art. 2112. `special` marks these cases below;
their rules are in Business/BusinessTransfer (`Proceedings`). -/

/-- Who owes the worker what he had already earned when the business passed: the old employer and the new one. `special`: the
    business is in liquidation without going on (paragraph 5), or in special administration (paragraph 5-ter); then `none` for the
    new employer: see `BusinessTransfer.Proceedings.buyerJointlyOwesOldPay`.
    [L:1990:428 art. 47] «Nelle ipotesi previste dal comma 5, non si applica l'articolo 2112, comma 2, del codice civile»
    [RD:1942:262 art. 2112] «il rapporto di lavoro continua con il cessionario ed il lavoratore conserva tutti i diritti che ne
    derivano. Il cedente ed il cessionario sono obbligati, in solido, per tutti i crediti che il lavoratore aveva al tempo del
    trasferimento. Con le procedure di cui agli articoli 410 e 411 del codice di procedura civile il lavoratore puo' consentire
    la liberazione del cedente» -/
def oweOldCredits (special releasedInConciliation : Bool) : Bool × Option Bool :=
  (!releasedInConciliation, if special then none else some true)

/-- Outside the special cases the release of the old employer does not free the new one; without a release in conciliation the old
    one stays bound too. -/
theorem new_employer_always_owes (r : Bool) :
    (oweOldCredits false r).2 = some true ∧ (oweOldCredits false false).1 = true := ⟨rfl, rfl⟩

/-- Which collective agreement the new employer must apply: the old one until it expires, unless one of his own of the same level
    takes its place. `special`: a union agreement under art. 47 of L. 428/1990 departs from this for a business in crisis, or the
    business is in special administration; then `none`: see `BusinessTransfer.Proceedings.unionMayDepart`.
    [L:1990:428 art. 47] «in deroga all'articolo 2112, commi 1, 3 e 4, del codice civile»
    [RD:1942:262 art. 2112] «fino alla loro scadenza, salvo che siano sostituiti da altri contratti collettivi
    applicabili all'impresa del cessionario. L'effetto di sostituzione si produce esclusivamente fra contratti collettivi del
    medesimo livello.» -/
def oldAgreementApplies (special expired newOneOfSameLevel : Bool) : Option Bool :=
  if special then none else some (!expired && !newOneOfSameLevel)

/-- Whether the worker may leave as for just cause because of the transfer. The transfer itself is no ground for dismissal.
    `special`: as in `oldAgreementApplies`; then `none`.
    [RD:1942:262 art. 2112] «Ferma restando la facolta' di esercitare il recesso ai sensi della normativa in materia di
    licenziamenti, il trasferimento d'azienda non costituisce di per se' motivo di licenziamento. Il lavoratore, le cui
    condizioni di lavoro subiscono una sostanziale modifica nei tre mesi successivi al trasferimento d'azienda, puo' rassegnare
    le proprie dimissioni con gli effetti di cui all'articolo 2119, primo comma.» -/
def mayLeaveAfterTransfer (special : Bool) (transferred changed : Date) (substantialChange : Finding) : Option Bool :=
  if special then none
  else if transferred ≤ changed ∧ changed ≤ (Span.months 3).lastDay transferred then substantialChange.decide true false
  else some false

/-! ## A second job, and work that cannot be foreseen -/

/-- The other work that the worker wants to do. -/
structure SecondJob where
  /-- Outside the hours agreed for the first. -/
  outsideHours : Bool
  /-- It breaks the duty of loyalty of art. 2105. -/
  disloyal : Bool
  harmsHealthOrSafety : Bool
  endangersPublicService : Bool
  conflictOfInterest : Bool
  deriving DecidableEq, Repr

/-- Whether the employer, or a principal of continuous personal work, may forbid it; `none` for seamen and fishery, to whom the
    article does not apply. [DLGS:2022:104 art. 8] «Fatto salvo l'obbligo previsto dall'articolo 2105 del codice civile, il datore
    di lavoro non puo' vietare al lavoratore lo svolgimento di altra attivita' lavorativa in orario al di fuori della
    programmazione dell'attivita' lavorativa concordata, ne' per tale motivo riservargli un trattamento meno favorevole.»
    «a) un pregiudizio per la salute e la sicurezza, ivi compreso il rispetto della normativa in materia di durata dei riposi;
    b) la necessita' di garantire l'integrita' del servizio pubblico; c) il caso in cui la diversa e ulteriore attivita'
    lavorativa sia in conflitto d'interessi con la principale» «Resta ferma la disciplina di cui all'articolo 53 del decreto
    legislativo 30 marzo 2001, n. 165.» «Le disposizioni del presente articolo non si applicano ai lavoratori marittimi e ai
    lavoratori del settore della pesca.» Within the agreed hours this article does not stop the employer from forbidding. -/
def mayForbid (seaOrFishery : Bool) (j : SecondJob) : Option Bool :=
  if seaOrFishery then none
  else some (!j.outsideHours || j.disloyal || j.harmsHealthOrSafety || j.endangersPublicService || j.conflictOfInterest)

/-- Whether a clause that asks the worker for all his working time stands for every job he might take: it does not, since an
    innocent job outside the agreed hours cannot be forbidden. -/
theorem no_general_exclusivity : ¬ ∀ j, mayForbid false j = some true := by
  intro h; exact absurd (h ⟨true, false, false, false, false⟩) (by decide)

/-- Whether the worker with unpredictable hours must take the job; otherwise he may refuse without harm.
    [DLGS:2022:104 art. 9] «il datore di lavoro non puo' imporre al lavoratore di svolgere l'attivita' lavorativa, salvo che
    ricorrano entrambe le seguenti condizioni: a) il lavoro si svolga entro ore e giorni di riferimento predeterminati», «b) il
    lavoratore sia informato dal suo datore di lavoro sull'incarico o la prestazione da eseguire, con il ragionevole periodo di
    preavviso». This and the next rule are not for seamen and fishery: «Le disposizioni del presente articolo non si applicano ai
    lavoratori marittimi e ai lavoratori del settore della pesca.» -/
def mustTakeJob (withinReferenceTime reasonableNotice : Bool) : Bool := withinReferenceTime && reasonableNotice

/-- Least pay for a job called off, given the pay first foreseen for it; `collective`: the pay set by a collective agreement.
    [DLGS:2022:104 art. 9] «Qualora, nell'ambito dei rapporti di lavoro di cui al comma 1, il datore di lavoro revochi un incarico
    o una prestazione di lavoro precedentemente programmati, senza un ragionevole periodo di preavviso, e' tenuto a riconoscere al
    lavoratore la retribuzione inizialmente prevista per la prestazione pattuita dal contratto collettivo, ove applicabile o, in
    mancanza, una somma», «la cui misura non puo' essere in ogni caso inferiore al 50 per cento del compenso inizialmente
    pattuito per la prestazione annullata» -/
def leastPayForRevokedJob (reasonableNotice : Bool) (collective : Option NatCents) (agreed : NatCents) : NatCents :=
  if reasonableNotice then 0 else collective.getD ((agreed + 1) / 2)

/-- A clause that pays less than half for a job called off without notice falls short of the article. -/
theorem half_is_the_floor (agreed : Nat) : agreed ≤ 2 * leastPayForRevokedJob false none agreed := by
  show agreed ≤ 2 * ((agreed + 1) / 2)
  omega

/-- Whether the worker may ask for more stable work now. Not for public, sea, fishery and domestic workers.
    [DLGS:2022:104 art. 10] «Ferme restando le disposizioni piu' favorevoli gia' previste dalla legislazione vigente, il
    lavoratore che abbia maturato un'anzianita' di lavoro di almeno sei mesi presso lo stesso datore di lavoro o committente e che
    abbia completato l'eventuale periodo di prova, puo' chiedere», «puo' presentare una nuova richiesta dopo che siano trascorsi
    almeno sei mesi dalla precedente», «manifesti per iscritto la propria volonta'», «non si applicano ai
    lavoratori alle dipendenze delle pubbliche amministrazioni, ai lavoratori marittimi e del settore della pesca ed ai lavoratori
    domestici» -/
def mayAskStableWork (hired : Date) (trialOver written excludedSector : Bool) (lastRefused : Option Date) (day : Date) : Bool :=
  !excludedSector && trialOver && written && decide ((Span.months 6).lastDay hired ≤ day) &&
    match lastRefused with
    | none => true
    | some r => decide ((Span.months 6).lastDay r ≤ day)

/-- Last day for the written answer with its reasons. [DLGS:2022:104 art. 10] «Entro un mese dalla richiesta del lavoratore il
    datore di lavoro o il committente forniscono risposta scritta motivata.» -/
def answerBy (asked : Date) : Date := (Span.months 1).lastDay asked

/-- Whether an oral answer is enough. [DLGS:2022:104 art. 10] «In caso di richiesta reiterata da parte del lavoratore di analogo
    contenuto, le persone fisiche in qualita' di datori di lavoro o le imprese che occupano fino a cinquanta dipendenti possono
    rispondere in forma orale qualora la motivazione della risposta rimanga invariata rispetto alla precedente.» -/
def oralAnswerEnough (repeated sameReasons naturalPerson : Bool) (employees : Nat) : Bool :=
  repeated && sameReasons && (naturalPerson || decide (employees ≤ 50))

end ItalianLaw.Labour.Trial
