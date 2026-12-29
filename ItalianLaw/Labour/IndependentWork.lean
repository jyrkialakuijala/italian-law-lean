import ItalianLaw.Civil.Interest
import ItalianLaw.Core.OpenTexture

/-!
# Self-employed workers, agile work, coordinated work and platforms

Text: L. 22 May 2017, n. 81; Code of Civil Procedure, art. 409, n. 3; D.Lgs. 81/2015, artt. 2 and 47-bis to 47-octies;
D.L. 62/2026, art. 12; D.Lgs. 208/2026; L. 106/2025, art. 1, para. 3.

COVERS L:2017:81 1-26
COVERS DLGS:2015:81 2
COVERS DLGS:2015:81 47-47
LEFT OUT L:2017:81 5, 6, 11, 16: delegations to the Government and how it uses them
LEFT OUT L:2017:81 7, 8, 13: unemployment, sickness, parental and maternity benefits and income tax, owed by or to the State and not between the parties
LEFT OUT L:2017:81 9: amends the income tax act (deductible training costs)
LEFT OUT L:2017:81 10, 12, 17: services, public tenders, networks and a round table
LEFT OUT L:2017:81 15: amends art. 409 of the Code of Civil Procedure, used here, and art. 634
LEFT OUT L:2017:81 24, 25, 26: contributions in Bolzano, funding, entry into force
LEFT OUT L:2017:81 2: which more favourable rules prevail; the act on late payment is in Civil/Interest
LEFT OUT L:2017:81 18: the special directives for public offices, incentives, the certification of gender equality
LEFT OUT DLGS:2015:81 47-sexies, 47-octies: data protection and an observatory
LEFT OUT DLGS:2015:81 47-septies: accident insurance and its premium
LEFT OUT DLGS:2015:81 47: final rules on apprenticeship
LEFT OUT DLGS:2015:81 47-quinquies: refers to D.Lgs. 208/2026, used here
LEFT OUT DL:2026:62 14: information, explanation and review without terms; D.Lgs. 208/2026, used here, gives the terms
LEFT OUT DLGS:2026:208 5: how the correct type is ascertained or certified
LEFT OUT DLGS:2026:208 9, 10: the written reasons due by the day on which a decision takes effect, damages, the analysis of the systems, the persons charged with it and the fines, doubled in some cases
LEFT OUT DLGS:2026:208 18: criminal proceedings, where the burden of proof does not shift
LEFT OUT DLGS:2003:276 19: fines for other breaches
LEFT OUT L:2025:106 1: leave of employees with serious illnesses
LEFT OUT RD:1940:1443 409: farm contracts and public employees

Contracts for work and for services: `Civil.Works`, `Civil.Professions`. Abuse of economic dependence, whose act art. 3,
para. 4, applies where compatible: `Business.SupplyChains`. Hours and rest: `Labour.WorkingTime`.
-/

namespace ItalianLaw.Labour.IndependentWork

open ItalianLaw.Core

/-! ## Contracts of the self-employed -/

/-- Whether chapter I of the act protects the worker. [L:2017:81 art. 1] «ai rapporti di lavoro autonomo di cui al titolo III
    del libro quinto del codice civile, ivi inclusi i rapporti di lavoro autonomo che hanno una disciplina particolare», «Sono
    esclusi dall'ambito di applicazione del presente capo gli imprenditori, ivi compresi i piccoli imprenditori» -/
def selfEmployedProtected (selfEmployedWork entrepreneur : Bool) : Bool := selfEmployedWork && !entrepreneur

/-- Clauses that art. 3 names. -/
inductive Clause where
  /-- The client may change the terms alone. -/
  | unilateralChange
  /-- The client may leave; `continuous`: the contract is for a continuous service; the finding is that the notice agreed is
      congruous, which the text does not measure. -/
  | clientLeaves (continuous : Bool) (congruousNotice : Finding)
  /-- Days to pay from the receipt of the invoice or of the request for payment. -/
  | paymentTerm (days : Nat)
  deriving DecidableEq, Repr

/-- Whether art. 3 takes the effect from the clause; `none` while the notice has to be assessed. `some false` means only that
    this article leaves the clause alone. What takes the place of the clause the article does not say.
    [L:2017:81 art. 3] «Si considerano abusive e prive di effetto le clausole che attribuiscono al committente la facolta' di
    modificare unilateralmente le condizioni del contratto o, nel caso di contratto avente ad oggetto una prestazione
    continuativa, di recedere da esso senza congruo preavviso nonche' le clausole mediante le quali le parti concordano termini
    di pagamento superiori a sessanta giorni dalla data del ricevimento da parte del committente della fattura o della
    richiesta di pagamento.» -/
def Clause.struck : Clause → Option Bool
  | .unilateralChange => some true
  | .clientLeaves false _ => some false
  | .clientLeaves true congruous => congruous.decide false true
  | .paymentTerm days => some (decide (60 < days))

/-- Sixty days stand, sixty-one do not. -/
theorem sixty_days : (Clause.paymentTerm 60).struck = some false ∧ (Clause.paymentTerm 61).struck = some true := by decide

/-- FINDING: a term of sixty-one days that two firms may agree on in writing and without unfairness has no effect if the one
    who waits for the money is a protected self-employed worker. A term up to sixty days must still pass
    `Interest.TermClause.validByDecree`: [L:2017:81 art. 2] «Le disposizioni del decreto legislativo 9 ottobre 2002, n. 231, si
    applicano, in quanto compatibili, anche alle transazioni commerciali tra lavoratori autonomi e imprese». -/
theorem stricter_than_between_firms :
    (Civil.Interest.TermClause.mk 61 true false false false true true .denied).validByDecree = some true ∧
    (Clause.paymentTerm 61).struck = some true := by decide

/-- Conduct for which the worker may claim damages; the amount is for the court.
    [L:2017:81 art. 3] «Si considera abusivo il rifiuto del committente di stipulare il contratto in forma scritta.» «Nelle
    ipotesi di cui ai commi 1 e 2 il lavoratore autonomo ha diritto al risarcimento dei danni» -/
def damagesClaim (clauses : List Clause) (clientRefusedWriting : Bool) : Option Bool :=
  if clientRefusedWriting || clauses.any (fun c => c.struck == some true) then some true
  else if clauses.any (fun c => c.struck == none) then none
  else some false

/-- An oral contract is not void by this act: only the refusal to write it is abusive, and only if the client is the one who
    refuses. -/
theorem refusal_alone_suffices (l : List Clause) : damagesClaim l true = some true := by simp [damagesClaim]

/-- Owner of the economic rights in original contributions and inventions made while performing the contract. -/
inductive RightsOwner where
  | worker
  /-- The exception applies: the article itself does not say that the rights are the client's; see the contract and the acts
      on copyright and on patents. -/
  | notByThisRule
  deriving DecidableEq, Repr

/-- [L:2017:81 art. 4] «Salvo il caso in cui l'attivita' inventiva sia prevista come oggetto del contratto di lavoro e a tale
    scopo compensata, i diritti di utilizzazione economica relativi ad apporti originali e a invenzioni realizzati
    nell'esecuzione del contratto stesso spettano al lavoratore autonomo» -/
def rightsIn (inventionIsObject paidForIt : Bool) : RightsOwner :=
  if inventionIsObject && paidForIt then .notByThisRule else .worker

/-- Both conditions are needed: without separate pay the worker keeps the rights. -/
theorem unpaid_invention (o : Bool) : rightsIn o false = .worker := by cases o <;> rfl

/-! ## Pregnancy, illness, accident -/

/-- Longest suspension in a calendar year. [L:2017:81 art. 14] «per un periodo non superiore a centocinquanta giorni per anno
    solare». For the illnesses of para. 1 of the later act: [L:2025:106 art. 1] «malattie oncologiche, ovvero da malattie
    invalidanti o croniche, anche rare, che comportino un grado di invalidita' pari o superiore al 74 per cento», «si applica
    per un periodo non superiore a trecento giorni per anno solare».
    Reading adopted: the 74 % belong to the invalidating and chronic illnesses, not to the oncological ones; the other reading
    is that they qualify all of them. -/
def longestSuspension (oncological invalidatingOrChronic : Bool) (invalidityPercent : Nat) : Nat :=
  if oncological || (invalidatingOrChronic && decide (74 ≤ invalidityPercent)) then 300 else 150

theorem invalidity_threshold : longestSuspension false true 74 = 300 ∧ longestSuspension false true 73 = 150 := by decide

/-- Whether the relation goes on, suspended and unpaid, for `days` of the calendar year. `none` while the client's loss of
    interest has to be assessed, or if the worker did not ask: the relation does not end for the event, but the article does
    not say what the absence then is. For a contract that is not continuous the article gives nothing.
    [L:2017:81 art. 14] «dei lavoratori autonomi che prestano la loro attivita' in via continuativa per il committente non
    comportano l'estinzione del rapporto di lavoro, la cui esecuzione, su richiesta del lavoratore, rimane sospesa, senza
    diritto al corrispettivo», «fatto salvo il venir meno dell'interesse del committente» -/
def suspended (continuous requested : Bool) (limit days : Nat) (interestLost : Finding) : Option Bool :=
  if !continuous || decide (limit < days) then some false
  else if !requested then none
  else interestLost.decide false true

theorem suspension_limit :
    suspended true true 150 150 .denied = some true ∧ suspended true true 150 151 .denied = some false := by decide

/-- Whether a substitute may do the work in case of maternity. [L:2017:81 art. 14] «previo consenso del committente, e'
    prevista la possibilita' di sostituzione delle lavoratrici autonome», «da parte di altri lavoratori autonomi di fiducia delle
    lavoratrici stesse, in possesso dei necessari requisiti professionali, nonche' dei soci» -/
def substituteAdmitted (clientConsents trustedAndQualified partner : Bool) : Bool :=
  clientConsents && (trustedAndQualified || partner)

/-- Months for which contributions are suspended and number of monthly instalments. [L:2017:81 art. 14] «per oltre sessanta
    giorni», «fino ad un massimo di due anni», «in un numero di rate mensili pari a tre volte i mesi di sospensione» -/
def contributionsSuspended (incapacityDays incapacityMonths : Nat) : Nat × Nat :=
  if 60 < incapacityDays then (min 24 incapacityMonths, 3 * min 24 incapacityMonths) else (0, 0)

theorem at_most_seventy_two_instalments (d m : Nat) : (contributionsSuspended d m).2 ≤ 72 := by
  unfold contributionsSuspended; split <;> simp; omega

/-! ## Agile work -/

/-- Whether an arrangement is agile work as the act defines it. Work always at home, or always from one fixed place outside, is
    not in the definition; what it is instead the act does not say.
    [L:2017:81 art. 18] «stabilita mediante accordo tra le parti», «La prestazione lavorativa viene eseguita, in parte
    all'interno di locali aziendali e in parte all'esterno senza una postazione fissa, entro i soli limiti di durata massima
    dell'orario di lavoro giornaliero e settimanale» -/
def isAgile (agreed partlyInside partlyOutside fixedStationOutside : Bool) : Bool :=
  agreed && partlyInside && partlyOutside && !fixedStationOutside

/-- What the agreement must contain. [L:2017:81 art. 19] «disciplina l'esecuzione della prestazione lavorativa svolta
    all'esterno dei locali aziendali, anche con riguardo alle forme di esercizio del potere direttivo del datore di lavoro ed
    agli strumenti utilizzati dal lavoratore. L'accordo individua altresi' i tempi di riposo del lavoratore nonche' le misure
    tecniche e organizzative necessarie per assicurare la disconnessione»
    [L:2017:81 art. 21] «disciplina l'esercizio del potere di controllo», «individua le condotte, connesse all'esecuzione della
    prestazione lavorativa all'esterno dei locali aziendali, che danno luogo all'applicazione di sanzioni disciplinari» -/
structure AgileAgreement where
  written : Bool
  workOutside : Bool
  directionAndTools : Bool
  restTimes : Bool
  disconnection : Bool
  control : Bool
  sanctionedConduct : Bool
  deriving DecidableEq, Repr

/-- Everything the act asks for is there. The act gives no consequence for a missing part. -/
def AgileAgreement.complete (a : AgileAgreement) : Bool :=
  a.written && a.workOutside && a.directionAndTools && a.restTimes && a.disconnection && a.control && a.sanctionedConduct

/-- What writing is for. [L:2017:81 art. 19] «e' stipulato per iscritto ai fini della regolarita' amministrativa e della
    prova» -/
inductive WritingFor where
  | validity | proof
  deriving DecidableEq, Repr

def agileWriting : WritingFor := .proof

/-- Who ends the agreement on agile work. -/
inductive Leaver where
  | employer | worker
  deriving DecidableEq, Repr

/-- Least notice in days to end the agreement, not the employment; `none`: an agreement with a term cannot be left before it.
    `justified`: there is a justified reason, for a court to assess. The outer `Option` is empty while it is not assessed.
    [L:2017:81 art. 19] «puo' essere a termine o a tempo indeterminato; in tale ultimo caso, il recesso puo' avvenire con un
    preavviso non inferiore a trenta giorni. Nel caso di lavoratori disabili ai sensi dell'articolo 1 della legge 12 marzo 1999,
    n. 68, il termine di preavviso del recesso da parte del datore di lavoro non puo' essere inferiore a novanta giorni», «In
    presenza di un giustificato motivo, ciascuno dei contraenti puo' recedere prima della scadenza del termine nel caso di
    accordo a tempo determinato, o senza preavviso nel caso di accordo a tempo indeterminato.» -/
def agileNotice (withTerm disabled : Bool) (by_ : Leaver) (justified : Finding) : Option (Option Nat) :=
  justified.decide (some 0)
    (if withTerm then none else if disabled && by_ == .employer then some 90 else some 30)

/-- The longer notice protects the disabled worker only against the employer. -/
theorem disabled_worker_notice :
    agileNotice false true .employer .denied = some (some 90) ∧ agileNotice false true .worker .denied = some (some 30) := by
  decide

/-- Whether an agreed notice stands. -/
def agileNoticeStands (disabled : Bool) (by_ : Leaver) (days : Nat) : Bool :=
  decide ((if disabled && by_ == .employer then 90 else 30) ≤ days)

/-- Who comes first when several workers ask. The duty falls on [L:2017:81 art. 18] «I datori di lavoro pubblici e privati che
    stipulano accordi»: it gives no right to an agreement where the employer makes none. -/
structure Applicant where
  youngestChildAge : Option Int
  /-- A child with a serious disability, of any age. -/
  disabledChild : Bool
  seriousDisability : Bool
  caregiver : Bool
  /-- Back from the leave for a serious illness of L. 106/2025, if the work allows it. -/
  afterIllnessLeave : Bool
  deriving DecidableEq, Repr

/-- `none`: the only ground is a child who is twelve and has not turned thirteen; the words for the age do not say whether the
    twelfth birthday ends the priority. [L:2017:81 art. 18] «con figli fino a dodici anni di eta' o senza alcun limite di eta'
    nel caso di figli in condizioni di disabilita'», «lavoratori con disabilita' in situazione di gravita' accertata», «o che
    siano caregivers»
    [L:2025:106 art. 1] «ha diritto ad accedere prioritariamente, ove la prestazione lavorativa lo consenta, alla modalita' di
    lavoro agile» -/
def Applicant.priority (a : Applicant) : Option Bool :=
  if a.disabledChild || a.seriousDisability || a.caregiver || a.afterIllnessLeave then some true
  else match a.youngestChildAge with
    | none => some false
    | some age => if age < 12 then some true else if age = 12 then none else some false

/-- A measure taken because the worker asked for agile work is void. [L:2017:81 art. 18] «non puo' essere sanzionato,
    demansionato, licenziato, trasferito o sottoposto ad altra misura organizzativa avente effetti negativi, diretti o
    indiretti, sulle condizioni di lavoro. Qualunque misura adottata in violazione del precedente periodo e' da considerarsi
    ritorsiva o discriminatoria e, pertanto, nulla» -/
def measureStands (harmful : Bool) (becauseOfRequest : Finding) : Option Bool :=
  if harmful then becauseOfRequest.decide false true else some true

/-- Whether pay and conditions stand against those of colleagues inside; compared as a whole.
    [L:2017:81 art. 20] «un trattamento economico e normativo non inferiore a quello complessivamente applicato», «nei confronti
    dei lavoratori che svolgono le medesime mansioni esclusivamente all'interno dell'azienda» -/
def treatmentStands (notWorseOverall : Finding) : Option Bool := notWorseOverall.decide true false

/-- Whether the written information on risks is still fresh. [L:2017:81 art. 22] «con cadenza almeno annuale, un'informativa
    scritta» -/
def riskNoticeFresh (delivered today : Date) : Bool := decide (today ≤ plainExpiry delivered (.years 1))

/-- Last day to notify the start, a change of length or the end. [L:2017:81 art. 23] «entro cinque giorni dalla data di avvio
    del periodo oppure entro i cinque giorni successivi alla data in cui si verifica l'evento modificativo della durata o della
    cessazione» -/
def notifyBy (event : Date) : Date := plainExpiry event (.days 5)

/-- Whether a fine for `workers` not notified is within the range, in cents.
    [DLGS:2003:276 art. 19] «sanzione amministrativa pecuniaria da 100 a 500 euro per ogni lavoratore interessato» -/
def fineWithinRange (workers fine : Nat) : Prop := euros 100 * workers ≤ fine ∧ fine ≤ euros 500 * workers

instance (w f : Nat) : Decidable (fineWithinRange w f) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## Coordinated work and work organized by the client -/

/-- Cases in which para. 1 of art. 2 does not apply. -/
inductive Exception where
  /-- [DLGS:2015:81 art. 2] «gli accordi collettivi nazionali stipulati da associazioni sindacali comparativamente piu'
      rappresentative sul piano nazionale prevedono discipline specifiche riguardanti il trattamento economico e normativo» -/
  | nationalAgreement
  /-- [DLGS:2015:81 art. 2] «professioni intellettuali per le quali e' necessaria l'iscrizione in appositi albi
      professionali» -/
  | registeredProfession
  /-- [DLGS:2015:81 art. 2] «dai componenti degli organi di amministrazione e controllo delle societa' e dai partecipanti a
      collegi e commissioni» -/
  | companyOrgan
  /-- [DLGS:2015:81 art. 2] «rese a fini istituzionali in favore delle associazioni e societa' sportive dilettantistiche» -/
  | amateurSport
  /-- [DLGS:2015:81 art. 2] «spettacoli da parte delle fondazioni di cui al decreto legislativo 29 giugno 1996, n. 367» -/
  | operaFoundation
  /-- [DLGS:2015:81 art. 2] «operatori che prestano le attivita' di cui alla legge 21 marzo 2001, n. 74» -/
  | mountainRescue
  /-- [DLGS:2015:81 art. 2] «non trova applicazione nei confronti delle pubbliche amministrazioni» -/
  | publicAdministration
  deriving DecidableEq, Repr

/-- A collaboration that the parties do not call employment. -/
structure Collaboration where
  mainlyPersonal : Bool
  continuous : Bool
  /-- The client organizes how the work is done, also by a platform. -/
  organizedByClient : Finding
  /-- The worker organizes the work alone, within ways of coordination that both agreed on. -/
  coordinatedByAgreement : Finding
  exception : Option Exception
  deriving DecidableEq, Repr

/-- Whether the rules on employees apply. `some false` does not say that the work is truly independent: with the signs of
    subordination of art. 2094 of the Code it is employment whatever is written here.
    [DLGS:2015:81 art. 2] «si applica la disciplina del rapporto di lavoro subordinato anche ai rapporti di collaborazione che si
    concretano in prestazioni di lavoro prevalentemente personali, continuative e le cui modalita' di esecuzione sono
    organizzate dal committente», «anche qualora le modalita' di esecuzione della prestazione siano organizzate mediante
    piattaforme anche digitali», «La disposizione di cui al comma 1 non trova applicazione con riferimento» -/
def Collaboration.employeeRules (c : Collaboration) : Option Bool :=
  if c.exception.isSome || !c.mainlyPersonal || !c.continuous then some false
  else c.organizedByClient.decide true false

/-- Whether disputes go by the procedure for labour disputes as coordinated work.
    [RD:1940:1443 art. 409] «altri rapporti di collaborazione che si concretino in una prestazione di opera continuativa e
    coordinata, prevalentemente personale, anche se non a carattere subordinato», «La collaborazione si intende coordinata
    quando, nel rispetto delle modalita' di coordinamento stabilite di comune accordo dalle parti, il collaboratore organizza
    autonomamente l'attivita' lavorativa» -/
def Collaboration.labourProcedure (c : Collaboration) : Option Bool :=
  if !c.mainlyPersonal || !c.continuous then some false else c.coordinatedByAgreement.decide true false

/-- An exception takes away the rules on employees, not the labour procedure. -/
theorem exception_keeps_procedure (e : Exception) :
    (Collaboration.mk true true .established .established (some e)).employeeRules = some false ∧
    (Collaboration.mk true true .established .established (some e)).labourProcedure = some true := by
  cases e <;> decide

/-- Certification that the signs of art. 2 are missing can be asked for by both parties; it is not needed for the contract.
    [DLGS:2015:81 art. 2] «Le parti possono richiedere alle commissioni di cui all'articolo 76 del decreto legislativo 10
    settembre 2003, n. 276, la certificazione dell'assenza dei requisiti di cui al comma 1.» -/
def certificationNeeded : Bool := false

/-! ## Platforms -/

/-- Work through a platform, for the presumption of employment. -/
structure PlatformWork where
  /-- Delivery of goods as in art. 47-bis. -/
  rider : Bool
  /-- Work of a registered profession, done as such through the platform. -/
  ownRegisteredProfession : Bool
  /-- Facts that point to powers of direction and control. -/
  factsOfControl : Finding
  /-- The platform proves the contrary. -/
  contraryProved : Finding
  deriving DecidableEq, Repr

/-- Whether a presumption of employment can be used for work done on `day`. Reading adopted for riders: from the day on which
    the wording quoted is in force; the text of the decree-law before its conversion is not at hand.
    [DL:2026:62 art. 12] «Quando emergono fatti che indicano l'esistenza di poteri di direzione e controllo, anche per il tramite
    di sistemi di monitoraggio automatizzati o di sistemi decisionali automatizzati, il rapporto di lavoro si presume di natura
    subordinata, salva prova contraria»
    [DLGS:2026:208 art. 5] «Per i rapporti contrattuali instaurati prima del 2 dicembre 2026 e ancora in corso a tale data, la
    presunzione legale di cui al comma 1 si applica solo al periodo che decorre da tale data. La disposizione di cui al primo
    periodo non si applica alla presunzione di subordinazione di cui all'articolo 12 del decreto-legge n. 62 del 2026.», «la
    presunzione di cui al comma 1 non si applica alle collaborazioni prestate nell'esercizio di professioni intellettuali» and
    «non opera nei confronti dei soggetti che, pur iscritti in albi, svolgono, mediante la piattaforma, attivita' diverse da
    quelle proprie della professione» -/
def PlatformWork.presumptionReaches (w : PlatformWork) (day : Date) : Bool :=
  (w.rider && decide ((⟨2026, 6, 28⟩ : Date) ≤ day)) ||
    (!w.ownRegisteredProfession && decide ((⟨2026, 12, 2⟩ : Date) ≤ day))

/-- Whether the work counts as employment by the presumption; `none`: it gives no answer, and the general rules decide.
    [DLGS:2026:208 art. 5] «si presume di natura subordinata, salvo prova contraria» -/
def PlatformWork.presumedEmployee (w : PlatformWork) (day : Date) : Option Bool :=
  if w.presumptionReaches day && w.factsOfControl.isEstablished then
    if w.contraryProved.isEstablished then some false else some true
  else none

/-- The burden is on the platform: what is not proved goes against it. -/
theorem doubt_against_platform (w : PlatformWork) (day : Date) (h : w.presumptionReaches day = true)
    (hf : w.factsOfControl = .established) (hc : w.contraryProved = .unassessed) : w.presumedEmployee day = some true := by
  simp [PlatformWork.presumedEmployee, h, hf, hc, Finding.isEstablished]

/-- In the autumn of 2026 the presumption reached riders only. -/
theorem riders_first (f c : Finding) :
    (PlatformWork.mk true false f c).presumptionReaches ⟨2026, 10, 1⟩ = true ∧
    (PlatformWork.mk false false f c).presumptionReaches ⟨2026, 10, 1⟩ = false := by cases f <;> cases c <;> decide

/-- What the parties call the relation has no part in the answer. [DL:2026:62 art. 12] «rilevano le concrete modalita' di
    svolgimento della prestazione, indipendentemente dalla qualificazione formale attribuita dalle parti» -/
def labelDecides : Bool := false

/-- What was done to a worker's account or contract by a platform. -/
structure AccountMeasure where
  decidedByHuman : Bool
  /-- Only a suspension of the account, for so many hours; `none` for any other measure. -/
  suspensionHours : Option Nat
  /-- To prevent fraud and unauthorized access or for safety. -/
  againstFraudOrForSafety : Bool
  deriving DecidableEq, Repr

/-- Whether the measure is saved from nullity, for measures taken from 2 December 2026; also for the self-employed.
    [DLGS:2026:208 art. 9] «Ogni decisione che comporti la limitazione, sospensione, risoluzione o cessazione del rapporto
    contrattuale, la chiusura dell'account o altra misura che arrechi un pregiudizio equivalente nei confronti di una persona che
    svolge un lavoro tramite piattaforma digitale e' adottata esclusivamente da un essere umano. In caso di violazione della
    disposizione di cui al primo periodo, la decisione adottata e' nulla. E' fatta salva la sola sospensione dell'account, di
    durata non superiore a settantadue ore, al fine di prevenire frodi e accessi non autorizzati, nonche' per tutelare la
    sicurezza.» -/
def AccountMeasure.notVoid (m : AccountMeasure) : Bool :=
  m.decidedByHuman || (m.againstFraudOrForSafety && match m.suspensionHours with
    | some h => decide (h ≤ 72)
    | none => false)

theorem automatic_closure_void (f : Bool) : (AccountMeasure.mk false none f).notVoid = false := by cases f <;> rfl

theorem seventy_two_hours :
    (AccountMeasure.mk false (some 72) true).notVoid = true ∧ (AccountMeasure.mk false (some 73) true).notVoid = false := by
  decide

/-- What a worker may ask of a platform. -/
inductive Request where
  | explanation | review | reasonsForEnding
  deriving DecidableEq, Repr

/-- Last day for the written answer; `none`: no such right. Explanation and review are not for workers who are business users of
    the platform. [DLGS:2026:208 art. 10] «entro quindici giorni dalla richiesta», «entro quattordici giorni dal ricevimento
    della richiesta», «non si applicano alle persone che svolgono un lavoro mediante piattaforme digitali che rivestono anche la
    qualifica di utenti commerciali»
    [DLGS:2026:208 art. 18] «entro dieci giorni dall'istanza» -/
def answerBy (r : Request) (businessUser : Bool) (received : Date) : Option Date :=
  match r, businessUser with
  | .reasonsForEnding, _ => some (plainExpiry received (.days 10))
  | _, true => none
  | .explanation, false => some (plainExpiry received (.days 15))
  | .review, false => some (plainExpiry received (.days 14))

/-- Last day to correct a decision that violates rights, counted from the decision and not from the complaint.
    [DLGS:2026:208 art. 10] «rettificare tale decisione senza ritardo e, comunque, entro quattordici giorni dall'adozione della
    stessa» -/
def correctBy (decision : Date) : Date := plainExpiry decision (.days 14)

/-- FINDING: a worker who asks for review after the day of the decision can receive the answer in time and still after the last
    day to correct it, since one term runs from the request and the other from the decision. -/
theorem review_can_come_after_correction :
    answerBy .review false ⟨2027, 1, 20⟩ = some ⟨2027, 2, 3⟩ ∧ correctBy ⟨2027, 1, 11⟩ = ⟨2027, 1, 25⟩ := by decide

/-! ## Riders -/

/-- Whether the chapter on riders protects the worker; it is a floor, which gives way where the rules on employees apply.
    [DLGS:2015:81 art. 47-bis] «i lavoratori autonomi che svolgono attivita' di consegna di beni per conto altrui, in ambito
    urbano e con l'ausilio di velocipedi o veicoli a motore», «attraverso piattaforme anche digitali», «Fatto salvo quanto
    previsto dall'articolo 2, comma 1» -/
def isRider (selfEmployed delivers urban cycleOrMotor throughPlatform : Bool) : Bool :=
  selfEmployed && delivers && urban && cycleOrMotor && throughPlatform

/-- How a rider is paid, in cents. -/
inductive RiderPay where
  | perDelivery (cents : Nat)
  | hourly (cents : Nat)
  | mixed (hourlyCents perDeliveryCents : Nat)
  deriving DecidableEq, Repr

/-- Whether the pay stands. `agreement`: a collective agreement of para. 1 has criteria for the pay, and then only its own terms
    decide: `none`. `floor`: the hourly minimum taken from national agreements of similar sectors. Mixed pay without an
    agreement is open: the text bans pay by deliveries and does not speak of a premium above the hourly minimum.
    [DLGS:2015:81 art. 47-quater] «In difetto della stipula dei contratti di cui al comma 1, i lavoratori di cui all'articolo
    47-bis non possono essere retribuiti in base alle consegne effettuate e ai medesimi lavoratori deve essere garantito un
    compenso minimo orario parametrato ai minimi tabellari stabiliti da contratti collettivi nazionali di settori affini o
    equivalenti» -/
def RiderPay.stands (agreement : Bool) (floor : Nat) (p : RiderPay) : Option Bool :=
  if agreement then none
  else match p with
    | .perDelivery _ => some false
    | .hourly c => some (decide (floor ≤ c))
    | .mixed h _ => if h < floor then some false else none

/-- No price for a delivery, however high, stands without a collective agreement. -/
theorem no_piece_rate (floor c : Nat) : (RiderPay.perDelivery c).stands false floor = some false := rfl

/-- Whether the supplement for night, holidays or bad weather is enough. Collective agreements or a ministerial decree set it.
    What it is ten per cent of the text does not say; reading adopted: of the pay for that work.
    [DLGS:2015:81 art. 47-quater] «un'indennita' integrativa non inferiore al 10 per cento per il lavoro svolto di notte, durante
    le festivita' o in condizioni meteorologiche sfavorevoli» -/
def supplementStands (pay supplement : Nat) : Prop := pay ≤ 10 * supplement

instance (p s : Nat) : Decidable (supplementStands p s) := inferInstanceAs (Decidable (_ ≤ _))

/-- A rider's contract is proved in writing; it is not void without it. The information is due by the first day.
    [DLGS:2015:81 art. 47-ter] «sono provati per iscritto e i lavoratori devono ricevere entro la data di instaurazione del
    rapporto di lavoro le informazioni» -/
def riderFormObserved (provedInWriting : Bool) (starts : Date) (informed : Option Date) : Bool :=
  provedInWriting && match informed with
    | some d => decide (d ≤ starts)
    | none => false

/-- Whether an indemnity set by the court for that breach is within the limit. [DLGS:2015:81 art. 47-ter] «un'indennita'
    risarcitoria di entita' non superiore ai compensi percepiti nell'ultimo anno, determinata equitativamente» -/
def riderIndemnityWithinLimit (lastYearPay indemnity : Nat) : Prop := indemnity ≤ lastYearPay

instance (a b : Nat) : Decidable (riderIndemnityWithinLimit a b) := inferInstanceAs (Decidable (_ ≤ _))

/-- FINDING: a rider who was paid nothing in the last year can get nothing by this indemnity, however grave the breach. -/
theorem no_pay_no_indemnity (i : Nat) (h : riderIndemnityWithinLimit 0 i) : i = 0 := Nat.le_zero.mp h

/-- Whether a platform may exclude a rider or offer fewer jobs; for a refusal of jobs it may not. Other reasons are not decided
    by this article. [DLGS:2015:81 art. 47-quinquies] «L'esclusione dalla piattaforma e le riduzioni delle occasioni di lavoro
    ascrivibili alla mancata accettazione della prestazione sono vietate.» -/
def fewerJobsAllowed (becauseOfRefusal : Bool) : Option Bool := if becauseOfRefusal then some false else none

/-- Breaches by the holder of an account and by the platform. -/
inductive AccountBreach where
  | transferredOrUsedByAnother
  | secondAccountOrOverlappingJobs
  | untrainedRiderUsedThreeMonths
  deriving DecidableEq, Repr

/-- Range of the fine in euros. [DLGS:2015:81 art. 47-bis] «La cessione del proprio account o l'uso di account da parte di persona
    diversa dal titolare comportano l'applicazione della sanzione amministrativa pecuniaria da euro 800 a euro 1.200.», «da
    euro 1.000 a euro 1.500»
    [DLGS:2015:81 art. 47-septies] «Al committente che si avvale delle prestazioni di un lavoratore oggetto di segnalazione di cui
    al presente comma per tre mesi si applica la sanzione amministrativa pecuniaria da euro 800 a euro 2.400.» -/
def AccountBreach.fine : AccountBreach → Nat × Nat
  | .transferredOrUsedByAnother => (800, 1200)
  | .secondAccountOrOverlappingJobs => (1000, 1500)
  | .untrainedRiderUsedThreeMonths => (800, 2400)

end ItalianLaw.Labour.IndependentWork
