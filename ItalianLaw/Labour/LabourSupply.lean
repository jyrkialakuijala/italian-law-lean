import ItalianLaw.Labour.Contracts
import ItalianLaw.Labour.Dismissal

/-!
# Supply of labour, contracting out and secondment

Who may lend workers, how many, in what form, and what follows when a rule is broken; how a contract for works or services
(*appalto*) differs from a loan of workers; secondment (*distacco*). Text: D.Lgs. 15 June 2015, n. 81, artt. 30–40; D.Lgs. 10 September 2003, n. 276,
artt. 4, 18, 29 and 30.

COVERS DLGS:2015:81 30-40
COVERS DLGS:2003:276 4, 11, 18, 29, 30
LEFT OUT DLGS:2015:81 36: union rights and yearly information to the unions; nothing on the contract
LEFT OUT DLGS:2015:81 37: social insurance contributions and premiums of the agency
LEFT OUT DLGS:2003:276 18: only the penalties for unlicensed supply, sham contracting out, evasion and fees taken from workers are modelled, not those of the other sections of the register, of art. 10 and the special ban on extinguishing them
LEFT OUT DL:2009:5 3: form, contents and organs of the network contract; only the day from which it has effect is used
LEFT OUT L:2010:183 32: the other cases to which the limits of a dismissal extend; only the claim against another employer is used
LEFT OUT DL:1993:148 8: collective dismissals; only the sentence on union agreements about secondment is used
LEFT OUT DL:2013:76 9: an amending act; only its sentence on art. 29 of D.Lgs. 276/2003 is used

Not modelled: the exemptions of 2018 for private universities and research bodies (note 11 to artt. 31 and 34), the emergency
rules of 2020, and art. 36 of D.Lgs. 165/2001 for public users. The quota for all temporary staff is also in
`Labour.Contracts`, without the exempt workers and without collective agreements, which are added here.
A company-level or territorial agreement under art. 8 of D.L. 138/2011 may set aside, within its limits, the rules stated here on agency work and
the liability of clients: see
`Labour.UnionRights`, `CompanyAgreement.bindsAll`.
-/

namespace ItalianLaw.Labour.LabourSupply

open ItalianLaw.Core

/-! ## Who may supply workers -/

/-- Sections of the register. [DLGS:2003:276 art. 4] «a) agenzie di somministrazione di lavoro abilitate allo svolgimento di tutte
    le attivita' di cui all'articolo 20; b) agenzie di somministrazione di lavoro a tempo indeterminato abilitate a svolgere
    esclusivamente una delle attivita' specifiche di cui all'articolo 20, comma 3, lettere da a) a h); c) agenzie di
    intermediazione; d) agenzie di ricerca e selezione del personale; e) agenzie di supporto alla ricollocazione professionale».
    (Art. 20, to which a) and b) refer, was repealed in 2015.) -/
inductive Section where
  | supply | permanentSupplyOfOneKind | placement | recruitment | outplacement
  deriving DecidableEq, Repr

/-- Whether enrolment in `s` counts as enrolment in `t`. [DLGS:2003:276 art. 4] «L'iscrizione alla sezione dell'albo di cui alla
    lettera a), comma 1, comporta automaticamente l'iscrizione della agenzia alle sezioni di cui alle lettere c), d) ed e) del
    predetto albo. L'iscrizione alla sezione dell'albo di cui al comma 1, lettera c), comporta automaticamente l'iscrizione della
    agenzia alle sezioni di cui alle lettere d) ed e) del predetto albo.» -/
def Section.gives (s t : Section) : Bool :=
  s == t || match s, t with
    | .supply, .placement | .supply, .recruitment | .supply, .outplacement => true
    | .placement, .recruitment | .placement, .outplacement => true
    | _, _ => false

/-- No other section leads to the supply of workers in general. -/
theorem supply_only_from_supply (s : Section) : s.gives .supply = true ↔ s = .supply := by cases s <;> decide

/-- An application for a licence. -/
inductive Application where
  | provisional | permanent
  deriving DecidableEq, Repr

/-- Whether the licence is there on day `day` when the Ministry has not answered an application made on `asked`.
    [DLGS:2003:276 art. 4] «rilascia entro sessanta giorni dalla richiesta», «rilascia l'autorizzazione a tempo indeterminato entro
    novanta giorni dalla richiesta» and «decorsi inutilmente i termini previsti, la domanda di autorizzazione provvisoria o a
    tempo indeterminato si intende accettata» -/
def acceptedBySilence (a : Application) (asked day : Date) : Prop :=
  (Span.days (match a with | .provisional => 60 | .permanent => 90)).lastDay asked < day

instance (a : Application) (d e : Date) : Decidable (acceptedBySilence a d e) := by
  unfold acceptedBySilence; infer_instance

/-- Whether the permanent licence is asked for in time. [DLGS:2003:276 art. 4] «Decorsi due anni, entro i novanta giorni
    successivi, i soggetti autorizzati possono richiedere l'autorizzazione a tempo indeterminato.» -/
def permanentAskedInTime (provisional asked : Date) : Prop :=
  let twoYears := (Span.years 2).lastDay provisional
  twoYears < asked ∧ asked ≤ (Span.days 90).lastDay twoYears

/-- Whether an agreement may have the licence as its object. [DLGS:2003:276 art. 4] «L'autorizzazione di cui al presente articolo
    non puo' essere oggetto di transazione commerciale.» -/
def licenceTradable : Bool := false

/-! ## The contract between agency and user -/

/-- Whether an agreement is a supply of labour. [DLGS:2015:81 art. 30] «un'agenzia di somministrazione autorizzata, ai sensi del
    decreto legislativo n. 276 del 2003, mette a disposizione di un utilizzatore uno o piu' lavoratori suoi dipendenti, i quali, per
    tutta la durata della missione, svolgono la propria attivita' nell'interesse e sotto la direzione e il controllo
    dell'utilizzatore» -/
def isSupply (licensedAgency ownEmployees userDirects : Bool) : Bool := licensedAgency && ownEmployees && userDirects

/-- Longest time in months that a worker may be sent, for fixed times, to the same user for duties of the same level and category;
    `agreement`: another limit in the collective agreement. The twenty-four months of a worker whom the agency employs for a fixed
    term include those of contracts made directly with the user; the thirty-six of one employed permanently come on top of them.
    [DLGS:2015:81 art. 19] «Fatte salve le diverse disposizioni dei contratti collettivi, e con l'eccezione delle attivita'
    stagionali di cui all'articolo 21, comma 2», «non puo' superare i ventiquattro mesi. Ai fini del computo di tale periodo si tiene
    altresi' conto dei periodi di missione di lavoratori assunti dal somministratore con contratto di lavoro a tempo determinato»
    [DLGS:2015:81 art. 19] «Il lavoratore assunto dal somministratore con contratto di lavoro a tempo indeterminato puo' svolgere
    periodi di missione a termine presso un medesimo utilizzatore», «per una durata complessiva, anche non continuativa e ulteriore
    rispetto a quella prevista dal comma 2, non superiore a trentasei mesi, salvo che il contratto collettivo applicato
    dall'utilizzatore preveda un diverso limite temporale». What follows when the thirty-six months are exceeded is not said. By
    note 58 they run from the entry into force of the act of 2026 that introduced them; earlier assignments do not count. -/
def longestAssignment (permanentAtAgency : Bool) (agreement : Option Nat) : Nat :=
  agreement.getD (if permanentAtAgency then 36 else 24)

/-- The bans. [DLGS:2015:81 art. 32] -/
structure Workplace where
  replacesStrikers : Bool
  /-- Collective dismissals in the unit in the last six months, of workers with the same duties. -/
  recentCollectiveDismissal : Bool
  /-- The contract replaces absent workers or lasts at first no more than three months. -/
  replacementOrThreeMonths : Bool
  /-- Suspension or shorter hours under the wage guarantee fund for workers with the same duties. -/
  wageFund : Bool
  risksAssessed : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2015:81 art. 32] «Il contratto di somministrazione di lavoro e' vietato: a) per la sostituzione di lavoratori che
    esercitano il diritto di sciopero; b) presso unita' produttive nelle quali si e' proceduto, entro i sei mesi precedenti, a
    licenziamenti collettivi», «salvo che il contratto sia concluso per provvedere alla sostituzione di lavoratori assenti o abbia
    una durata iniziale non superiore a tre mesi; c) presso unita' produttive nelle quali sono operanti una sospensione del lavoro o
    una riduzione dell'orario in regime di cassa integrazione guadagni», «d) da parte di datori di lavoro che non abbiano effettuato
    la valutazione dei rischi» -/
def Workplace.supplyForbidden (w : Workplace) : Bool :=
  w.replacesStrikers || (w.recentCollectiveDismissal && !w.replacementOrThreeMonths) || w.wageFund || !w.risksAssessed

/-- What a written contract states. [DLGS:2015:81 art. 33] «a) gli estremi dell'autorizzazione rilasciata al somministratore; b) il
    numero dei lavoratori da somministrare; c) l'indicazione di eventuali rischi per la salute e la sicurezza del lavoratore e le
    misure di prevenzione adottate; d) la data di inizio e la durata prevista della somministrazione di lavoro; e) le mansioni alle
    quali saranno adibiti i lavoratori e l'inquadramento dei medesimi; f) il luogo, l'orario di lavoro e il trattamento economico e
    normativo dei lavoratori» -/
structure Contents where
  licence : Bool
  number : Bool
  risks : Bool
  startAndDuration : Bool
  duties : Bool
  placeHoursAndPay : Bool
  deriving DecidableEq, Repr

/-- The items whose absence opens the way to art. 38(2): a) to d). -/
def Contents.essentials (c : Contents) : Bool := c.licence && c.number && c.risks && c.startAndDuration

def Contents.complete (c : Contents) : Bool := c.essentials && c.duties && c.placeHoursAndPay

/-! ## Quotas -/

/-- Share of the permanent staff on 1 January, or on the day of the contract for a business begun in the year.
    [DLGS:2015:81 art. 31] «non puo' eccedere il 20 per cento del numero dei lavoratori a tempo indeterminato in forza presso
    l'utilizzatore al 1° gennaio dell'anno di stipula del predetto contratto» and «non puo' eccedere complessivamente il 30 per cento
    del numero dei lavoratori a tempo indeterminato in forza presso l'utilizzatore» -/
def lawQuota (permanentSupply : Bool) (permanentStaff : Nat) : Nat :=
  Contracts.quota (if permanentSupply then 20 else 30) permanentStaff

/-- Whether the workers supplied for an indefinite time are within the quota; `agreement`: the number that the collective agreement
    of the user allows. Apprentices and exempt workers do not count, and a public user may not use this contract at all. Only workers
    whom the agency has hired for an indefinite time may be supplied in this way.
    [DLGS:2015:81 art. 31] «Salvo diversa previsione dei contratti collettivi applicati dall'utilizzatore, il numero dei lavoratori
    somministrati con contratto di somministrazione di lavoro a tempo indeterminato, esclusi i lavoratori somministrati assunti con
    contratto di lavoro in apprendistato», «Possono essere somministrati a tempo indeterminato esclusivamente i lavoratori assunti dal
    somministratore a tempo indeterminato.» «la disciplina della somministrazione a tempo indeterminato non trova applicazione nei
    confronti delle pubbliche amministrazioni» -/
def permanentSupplyLawful (publicUser allHiredPermanently : Bool) (staff : Nat) (agreement : Option Nat)
    (supplied exemptOrApprentices : Nat) : Prop :=
  publicUser = false ∧ allHiredPermanently = true ∧
    supplied - exemptOrApprentices ≤ agreement.getD (lawQuota true staff)

instance (p h : Bool) (s : Nat) (a : Option Nat) (n e : Nat) : Decidable (permanentSupplyLawful p h s a n e) := by
  unfold permanentSupplyLawful; infer_instance

/-- Whether the supply for a fixed time is within the quota, which it shares with the user's own fixed-term workers. Exempt are
    workers in one of the cases of art. 23(2), those whom the agency employs permanently, the long-term unemployed on benefit and the
    disadvantaged. The user's own fixed-term workers have besides the limit of art. 23 (`Contracts.fixedTermQuota`).
    [DLGS:2015:81 art. 31] «Salva diversa previsione dei contratti collettivi applicati dall'utilizzatore e fermo restando il limite
    disposto dall'articolo 23, il numero dei lavoratori assunti con contratto a tempo determinato ovvero con contratto di
    somministrazione a tempo determinato» and «E' in ogni caso esente da limiti quantitativi la somministrazione a tempo determinato di
    lavoratori ai sensi dell'articolo 23, comma 2, del presente decreto, nonche' di lavoratori di cui all'articolo 8, comma 2, della
    legge 23 luglio 1991, n. 223, di soggetti assunti dal somministratore con contratto di lavoro a tempo indeterminato» -/
def temporarySupplyLawful (staff : Nat) (agreement : Option Nat) (ownFixedTerm supplied exempt : Nat) : Prop :=
  supplied ≤ exempt ∨ ownFixedTerm + (supplied - exempt) ≤ agreement.getD (lawQuota false staff)

instance (s : Nat) (a : Option Nat) (o n e : Nat) : Decidable (temporarySupplyLawful s a o n e) := by
  unfold temporarySupplyLawful; infer_instance

/-- FINDING: the quota does not limit how many lent workers a firm may have. Workers whom the agency employs permanently are exempt when
    sent for a fixed time, so that any number of them is lawful, even beside no permanent staff at all. -/
theorem no_limit_for_permanent_agency_staff (staff own n : Nat) (a : Option Nat) :
    temporarySupplyLawful staff a own n n := Or.inl (Nat.le_refl n)

/-- Without exemptions and collective agreements the rule is the one in `Contracts`, if any worker is supplied. -/
theorem agrees_with_contracts (staff employees own n : Nat) (h : 0 < n)
    (ho : own ≤ Contracts.fixedTermQuota staff employees) :
    temporarySupplyLawful staff none own n 0 ↔ Contracts.temporaryStaffLawful staff employees own n := by
  have : n ≠ 0 := by omega
  simp [temporarySupplyLawful, Contracts.temporaryStaffLawful, lawQuota, ho, this]

/-! ## What follows from a breach -/

/-- A contract of supply as concluded. -/
structure Supply where
  written : Bool
  contents : Contents
  withinQuota : Bool
  workplace : Workplace
  publicUser : Bool
  deriving DecidableEq, Repr

inductive Consequence where
  | regular
  /-- The contract stands; only the administrative fine. -/
  | fineOnly
  /-- The worker may ask to be employed by the user, from the beginning of the supply. -/
  | workerMayChooseUser
  /-- The contract is void and the workers count as employed by the user. -/
  | voidEmployedByUser
  deriving DecidableEq, Repr

/-- [DLGS:2015:81 art. 38] «In mancanza di forma scritta il contratto di somministrazione di lavoro e' nullo e i lavoratori sono
    considerati a tutti gli effetti alle dipendenze dell'utilizzatore.» «Quando la somministrazione di lavoro avvenga al di fuori dei
    limiti e delle condizioni di cui agli articoli 31, commi 1 e 2, 32 e 33, comma 1, lettere a), b), c) e d), il lavoratore puo'
    chiedere, anche soltanto nei confronti dell'utilizzatore, la costituzione di un rapporto di lavoro alle dipendenze di
    quest'ultimo, con effetto dall'inizio della somministrazione.» «La disposizione di cui al comma 2 non trova applicazione nei
    confronti delle pubbliche amministrazioni.» For a public user the article takes away only the second rule, not the first.
    [DLGS:2015:81 art. 40] «La violazione degli obblighi e dei divieti di cui agli articoli 33, comma 1, nonche', per il solo
    utilizzatore, di cui agli articoli 31 e 32» -/
def Supply.consequence (s : Supply) : Consequence :=
  if !s.written then .voidEmployedByUser
  else if !(s.withinQuota && !s.workplace.supplyForbidden && s.contents.essentials) then
    if s.publicUser then .fineOnly else .workerMayChooseUser
  else if !s.contents.complete then .fineOnly
  else .regular

/-- A contract silent on duties, place, hours or pay is fined but gives the worker no claim against the user. -/
theorem silence_on_duties_only_fined (s : Supply) (hw : s.written = true) (hq : s.withinQuota = true)
    (hf : s.workplace.supplyForbidden = false) (he : s.contents.essentials = true) (hc : s.contents.complete = false) :
    s.consequence = .fineOnly := by
  simp [Supply.consequence, hw, hq, hf, he, hc]

/-- A supply is regular exactly when every requirement is met. -/
theorem regular_iff (s : Supply) :
    s.consequence = .regular ↔
      s.written = true ∧ s.withinQuota = true ∧ s.workplace.supplyForbidden = false ∧ s.contents.complete = true := by
  unfold Supply.consequence Contents.complete
  cases s.written <;> cases s.withinQuota <;> cases s.workplace.supplyForbidden <;> cases s.contents.essentials <;>
    cases s.publicUser <;> cases s.contents.duties <;> cases s.contents.placeHoursAndPay <;> simp

/-- Range of the administrative fine, in cents. [DLGS:2015:81 art. 40] «sanzione amministrativa pecuniaria da euro 250 a euro 1.250» -/
def administrativeFine : NatCents × NatCents := (euros 250, euros 1250)

/-- Whether the worker claims in time: the limits of a dismissal, but counted from the last day at the user.
    [DLGS:2015:81 art. 39] «trovano applicazione le disposizioni dell'articolo 6 della legge n. 604 del 1966, e il termine di cui al
    primo comma del predetto articolo decorre dalla data in cui il lavoratore ha cessato di svolgere la propria attivita' presso
    l'utilizzatore» -/
def claimInTime (lastDayAtUser challenged filed : Date) : Prop :=
  Dismissal.challengedInTime lastDayAtUser challenged filed

/-- Indemnity besides the employment, in tenths of a monthly pay. [DLGS:2015:81 art. 39] «un'indennita' onnicomprensiva nella misura
    compresa tra un minimo di 2,5 e un massimo di 12 mensilita'», which «ristora per intero il pregiudizio subito dal lavoratore» -/
def indemnityLawful (tenthsOfMonth : Nat) : Prop := 25 ≤ tenthsOfMonth ∧ tenthsOfMonth ≤ 120

/-- For a fixed term the court may go beyond twelve months of pay if a greater loss is proved; here it may not. -/
theorem no_greater_loss (t : Nat) :
    (indemnityLawful t ↔ Contracts.conversionIndemnityLawful false t) ∧
    Contracts.conversionIndemnityLawful true 121 ∧ ¬ indemnityLawful 121 := by
  unfold indemnityLawful Contracts.conversionIndemnityLawful
  refine ⟨by simp, by decide, by decide⟩

/-! ## The worker and the agency -/

/-- Rules on a fixed term that do not hold between agency and worker.
    [DLGS:2015:81 art. 34] «soggetto alla disciplina di cui al capo III, con esclusione delle disposizioni di cui agli articoli 21,
    comma 2, 23 e 24» -/
inductive FixedTermRule where
  /-- The days that must pass before a new contract, art. 21(2). -/
  | coolingOff
  /-- The quota of art. 23. -/
  | quota
  /-- The right of precedence of art. 24. -/
  | precedence
  | otherOfChapter
  deriving DecidableEq, Repr

def FixedTermRule.bindsAgency : FixedTermRule → Bool
  | .otherOfChapter => true
  | _ => false

/-- Whether a fixed term needs one of the reasons of art. 19(1), after `months` in all. `favoured`: unemployed on benefit for at least
    six months, or disadvantaged by the European rules. [DLGS:2015:81 art. 34] «Le condizioni di cui all'articolo 19, comma 1, non
    operano in caso di impiego di soggetti disoccupati che godono da almeno sei mesi di trattamenti di disoccupazione non agricola o
    di ammortizzatori sociali e di lavoratori svantaggiati o molto svantaggiati»
    [DLGS:2015:81 art. 19] «solo in presenza di almeno una delle seguenti condizioni», which «non si applicano ai contratti stipulati
    dalle pubbliche amministrazioni». -/
def reasonNeeded (months : Nat) (favoured : Bool) : Bool := decide (12 < months) && !favoured

/-- Whether an assignment for a fixed time can be extended; `cases` says that the collective agreement of the agency provides for the
    case and the duration. [DLGS:2015:81 art. 34] «Il termine inizialmente posto al contratto di lavoro puo' in ogni caso essere
    prorogato, con il consenso del lavoratore e per atto scritto, nei casi e per la durata previsti dal contratto collettivo applicato
    dal somministratore.» -/
def extensionAllowed (consent written cases : Bool) : Bool := consent && written && cases

/-- Monthly allowance between two assignments of a worker employed permanently: the agreed amount cannot go below either limit.
    [DLGS:2015:81 art. 34] «nella misura prevista dal contratto collettivo applicabile al somministratore e comunque non inferiore
    all'importo fissato con decreto del Ministro del lavoro e delle politiche sociali» -/
def allowanceLawful (collective decree agreed : NatCents) : Prop := max collective decree ≤ agreed

/-- Whether a lent worker counts in the staff of the user. [DLGS:2015:81 art. 34] «Il lavoratore somministrato non e' computato
    nell'organico dell'utilizzatore ai fini dell'applicazione di normative di legge o di contratto collettivo, fatta eccezione per
    quelle relative alla tutela della salute e della sicurezza sul lavoro. In caso di somministrazione di lavoratori disabili per
    missioni di durata non inferiore a dodici mesi, il lavoratore somministrato e' computato nella quota di riserva» -/
def countsAtUser (forSafety forDisabledQuota disabled : Bool) (months : Nat) : Bool :=
  forSafety || (forDisabledQuota && disabled && decide (12 ≤ months))

/-- Whether the conditions of the lent worker, as a whole, are good enough. The comparison of what is not money is for the court; for
    pay alone: [DLGS:2015:81 art. 35] «a parita' di mansioni svolte, a condizioni economiche e normative complessivamente non inferiori
    a quelle dei dipendenti di pari livello dell'utilizzatore» -/
def payLawful (lent colleague : NatCents) : Prop := colleague ≤ lent

/-- Clauses between agency, user and worker that art. 35 deals with. -/
inductive Clause where
  /-- The user is not to answer for pay and contributions. -/
  | userNotLiable
  /-- The user is to train the worker in safety instead of the agency. -/
  | userTrains
  /-- The user is not to hire the worker after the assignment, or is hindered in it. -/
  | noHiring (adequateIndemnityToWorker : Bool)
  deriving DecidableEq, Repr

/-- Whether the clause has effect against the worker.
    [DLGS:2015:81 art. 35] «L'utilizzatore e' obbligato in solido con il somministratore a corrispondere ai lavoratori i trattamenti
    retributivi e a versare i relativi contributi previdenziali, salvo il diritto di rivalsa verso il somministratore.» «Il contratto
    di somministrazione puo' prevedere che tale obbligo sia adempiuto dall'utilizzatore.» «E' nulla ogni clausola diretta a limitare,
    anche indirettamente, la facolta' dell'utilizzatore di assumere il lavoratore al termine della sua missione, fatta salva l'ipotesi
    in cui al lavoratore sia corrisposta una adeguata indennita', secondo quanto stabilito dal contratto collettivo applicabile al
    somministratore.»
    Reading adopted: joint liability is imposed for the workers and cannot be excluded towards them by the two firms. -/
def Clause.stands : Clause → Bool
  | .userNotLiable => false
  | .userTrains => true
  | .noHiring indemnity => indemnity

/-! ## Contracting out, or a loan in disguise -/

/-- What distinguishes a contract for works or services. -/
structure Contracting where
  /-- The contractor organises the means, which may consist in directing the workers. -/
  ownOrganisation : Finding
  ownRisk : Finding
  deriving DecidableEq, Repr

/-- [DLGS:2003:276 art. 29] «si distingue dalla somministrazione di lavoro per la organizzazione dei mezzi necessari da parte
    dell'appaltatore, che puo' anche risultare, in relazione alle esigenze dell'opera o del servizio dedotti in contratto,
    dall'esercizio del potere organizzativo e direttivo nei confronti dei lavoratori utilizzati nell'appalto, nonche' per la
    assunzione, da parte del medesimo appaltatore, del rischio d'impresa» -/
def Contracting.genuine (c : Contracting) : Option Bool :=
  match c.ownOrganisation, c.ownRisk with
  | .denied, _ | _, .denied => some false
  | .established, .established => some true
  | _, _ => none

/-- Whether the worker may ask to be employed by whoever used his work. The act adds that art. 27(2) applies, which was repealed in 2015.
    [DLGS:2003:276 art. 29] «Quando il contratto di appalto sia stipulato in violazione di quanto disposto dal comma 1, il lavoratore
    interessato puo' chiedere», «la costituzione di un rapporto di lavoro alle dipendenze di quest'ultimo» -/
def workerMayClaimUser (c : Contracting) : Option Bool := c.genuine.map (!·)

/-- One missing element is enough. -/
theorem no_risk_no_contracting (o : Finding) : workerMayClaimUser ⟨o, .denied⟩ = some true := by cases o <;> rfl

/-- Who gives the work out. -/
inductive Client where
  | businessOrEmployer
  /-- A natural person who carries on neither a business nor a profession. -/
  | privatePerson
  | publicAdministration
  deriving DecidableEq, Repr

/-- Whether the client still answers, with the contractor and subcontractors, for pay, severance quota, contributions and premiums of the
    time of the contract. A clause between client and contractor does not appear among the exceptions.
    [DLGS:2003:276 art. 29] «il committente imprenditore o datore di lavoro e' obbligato in solido con l'appaltatore, nonche' con
    ciascuno degli eventuali subappaltatori entro il limite di due anni dalla cessazione dell'appalto», «Fermo restando quando previsto
    dagli articoli 18 e 19, le disposizioni di cui al comma 2 non trovano applicazione qualora il committente sia una persona fisica che
    non esercita attivita' di impresa o professionale.»
    [DL:2013:76 art. 9] «Le medesime disposizioni non trovano applicazione in relazione ai contratti di appalto stipulati dalle
    pubbliche amministrazioni» -/
def clientLiable (c : Client) (ended claimed : Date) : Prop :=
  c = .businessOrEmployer ∧ claimed ≤ (Span.years 2).lastDay ended

instance (c : Client) (e d : Date) : Decidable (clientLiable c e d) := by unfold clientLiable; infer_instance

/-- Whether the client answers for the civil penalties on unpaid contributions. [DLGS:2003:276 art. 29] «restando escluso qualsiasi obbligo
    per le sanzioni civili di cui risponde solo il responsabile dell'inadempimento» -/
def clientOwesCivilPenalties (clientInBreach : Bool) : Bool := clientInBreach

/-- Whether the pay in the contract is enough. [DLGS:2003:276 art. 29] «Al personale impiegato nell'appalto di opere o servizi e nel
    subappalto spetta un trattamento economico e normativo complessivamente non inferiore a quello previsto dal contratto collettivo
    nazionale e territoriale stipulato dalle associazioni sindacali dei lavoratori e dei datori di lavoro comparativamente piu'
    rappresentative sul piano nazionale» -/
def contractingPayLawful (sectorAgreement paid : NatCents) : Prop := sectorAgreement ≤ paid

/-- Whether taking over the staff of the former contractor is kept out of the rules on the transfer of a business.
    [DLGS:2003:276 art. 29] «a seguito di subentro di nuovo appaltatore dotato di propria struttura organizzativa e operativa», «ove siano
    presenti elementi di discontinuita' che determinano una specifica identita' di impresa, non costituisce trasferimento d'azienda» -/
def takeoverIsNoTransfer (ownStructure discontinuity : Bool) : Bool := ownStructure && discontinuity

/-! ## The criminal penalties -/

/-- Offences fined by worker and day; arrest is the alternative. -/
inductive Offence where
  /-- Supply without a licence, also for the user; and sham contracting out or secondment, for both sides. -/
  | unlicensedOrSham
  /-- Supply meant to evade mandatory rules on the worker. -/
  | evasion
  deriving DecidableEq, Repr

/-- Euros for each worker and each day. [DLGS:2003:276 art. 18] «ammenda di euro 60 per ogni lavoratore occupato e per ogni giornata di
    lavoro», «euro 60 per ogni lavoratore occupato e per ogni giornata di occupazione» and «ammenda di euro 100 per ciascun lavoratore
    coinvolto e per ciascun giorno di somministrazione» -/
def Offence.dailyEuros : Offence → Nat
  | .unlicensedOrSham => 60
  | .evasion => 100

/-- The fine in cents for a number of days of work, counted over all workers; `repeated`: criminal penalties for the same offences in
    the three years before. [DLGS:2003:276 art. 18] «Gli importi delle sanzioni previste dal presente articolo sono aumentati del venti per
    cento ove, nei tre anni precedenti, il datore di lavoro sia stato destinatario di sanzioni penali per i medesimi illeciti.»
    «L'importo delle pene pecuniarie proporzionali previste dal presente articolo, anche senza la determinazione dei limiti minimi o
    massimi, non puo', in ogni caso, essere inferiore a euro 5.000 ne' superiore a euro 60.000.» Not modelled: the increase up to six
    times where minors are exploited, which is for the court, and the increase of a fifth in the note of 2018, of which the text does not
    say whether it still counts on the present amounts. -/
def fine (o : Offence) (workerDays : Nat) (repeated : Bool) : Nat :=
  min (60000 * 100) (max (5000 * 100) (o.dailyEuros * workerDays * (if repeated then 120 else 100)))

theorem fine_bounds (o : Offence) (n : Nat) (r : Bool) : 5000 * 100 ≤ fine o n r ∧ fine o n r ≤ 60000 * 100 := by
  unfold fine; omega

/-- FINDING: the fine stops growing where the offence is largest. From a thousand days of work on, for instance ten workers for a hundred
    days, unlicensed supply costs no more however long it goes on. -/
theorem fine_flat_from_thousand_days (n : Nat) (h : 1000 ≤ n) (r : Bool) :
    fine .unlicensedOrSham n r = 60000 * 100 := by
  cases r <;> simp only [fine, Offence.dailyEuros, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- One worker for one day already costs five thousand euros, as much as eighty-three days of work. -/
theorem fine_floor (n : Nat) (h : n ≤ 83) : fine .unlicensedOrSham n false = 5000 * 100 := by
  simp only [fine, Offence.dailyEuros, Bool.false_eq_true, ↓reduceIte]; omega

/-- Whether taking money from the worker is an offence, for sending him on assignments or for a job with the user. The agency is also struck
    off. [DLGS:2003:276 art. 18] «Fatte salve le ipotesi di cui all'articolo 11, comma 2, chi esiga o comunque percepisca compensi da parte
    del lavoratore per avviarlo a prestazioni di lavoro oggetto di somministrazione e' punito», «chi esige o comunque percepisce compensi da
    parte del lavoratore in cambio di un'assunzione presso un utilizzatore»
    [DLGS:2003:276 art. 11] «possono stabilire che la disposizione di cui al comma 1 non trova applicazione per specifiche categorie di
    lavoratori altamente professionalizzati o per specifici servizi offerti» -/
def feeFromWorkerPunished (exemptByCollectiveAgreement : Bool) : Bool := !exemptByCollectiveAgreement

/-- Whether an agency may take a fee from the worker, for finding a job with any employer too. `authorised`: the agency has the
    authorization or accreditation of the decree; for others the article says nothing (`none`), and whether they may do this work at
    all is another question. What becomes of the clause the article does not say.
    [DLGS:2003:276 art. 11] «E' fatto divieto ai soggetti autorizzati o accreditati di esigere o comunque di percepire, direttamente o
    indirettamente, compensi dal lavoratore.» The exception is for [DLGS:2003:276 art. 11] «I contratti collettivi stipulati da
    associazioni dei datori di lavoro e dei prestatori di lavoro comparativamente piu' rappresentative a livello nazionale o
    territoriale». -/
def feeFromWorkerAllowed (authorised exemptByCollectiveAgreement : Bool) : Option Bool :=
  if authorised then some exemptByCollectiveAgreement else none

/-! ## Secondment -/

/-- A secondment as agreed between the employer and the firm that receives the worker. -/
structure Secondment where
  /-- The employer has an interest of his own in it. -/
  ownInterest : Finding
  /-- For a time only. The article sets no longest duration. -/
  temporary : Finding
  /-- For a determined piece of work. -/
  determinedWork : Finding
  /-- Both firms have signed a network contract (*contratto di rete*) that is valid under D.L. 5/2009. -/
  sameNetwork : Bool
  deriving DecidableEq, Repr

/-- Whether the network contract already has effect. Art. 30 asks for a contract that is valid; whether it must also have effect already
    is not said, and is left to the caller of `sameNetwork`. [DL:2009:5 art. 3] «l'efficacia del contratto inizia a
    decorrere da quando e' stata eseguita l'ultima delle iscrizioni prescritte a carico di tutti coloro che ne sono stati sottoscrittori
    originari» -/
def networkHasEffect (lastRegistration : Option Date) (day : Date) : Bool :=
  match lastRegistration with
  | none => false
  | some r => decide (r ≤ day)

/-- The interest of the employer, which a network gives by itself. [DLGS:2003:276 art. 30] «Qualora il distacco di personale avvenga tra
    aziende che abbiano sottoscritto un contratto di rete di impresa che abbia validita'», «l'interesse della parte distaccante sorge
    automaticamente in forza dell'operare della rete, fatte salve le norme in materia di mobilita' dei lavoratori previste dall'articolo
    2103 del codice civile» -/
def Secondment.interest (s : Secondment) : Finding := if s.sameNetwork then .established else s.ownInterest

/-- Whether the agreement is a secondment; `none` while something that matters is unassessed.
    [DLGS:2003:276 art. 30] «quando un datore di lavoro, per soddisfare un proprio interesse, pone temporaneamente uno o piu' lavoratori a
    disposizione di altro soggetto per l'esecuzione di una determinata attivita' lavorativa» -/
def Secondment.genuine (s : Secondment) : Option Bool :=
  if s.interest = .denied ∨ s.temporary = .denied ∨ s.determinedWork = .denied then some false
  else if s.interest = .established ∧ s.temporary = .established ∧ s.determinedWork = .established then some true
  else none

/-- A network supplies the interest and nothing else: a secondment without end is none, inside a network too. -/
theorem network_does_not_cure_permanence (i w : Finding) (n : Bool) :
    Secondment.genuine ⟨i, .denied, w, n⟩ = some false := by
  simp [Secondment.genuine]

/-- What the network changes: without it a missing interest is fatal, with it the question is not asked. -/
theorem network_replaces_interest (i : Finding) :
    Secondment.genuine ⟨.denied, .established, .established, false⟩ = some false ∧
    Secondment.genuine ⟨i, .established, .established, true⟩ = some true := by
  constructor
  · rfl
  · simp [Secondment.genuine, Secondment.interest]

/-- What the secondment changes for the worker. -/
structure WorkerSide where
  dutiesChange : Bool
  consents : Bool
  /-- Distance in metres from the unit where he works, if he is transferred to another one. -/
  transferMetres : Nat
  /-- Proven technical, organisational, productive or replacement reasons. -/
  reasons : Finding
  deriving DecidableEq, Repr

/-- Whether the secondment respects the worker's position; what follows if it does not, the article does not say. A clause of the
    contract of employment that agrees in advance is not mentioned: whether it is the consent required is for the court.
    [DLGS:2003:276 art. 30] «Il distacco che comporti un mutamento di mansioni deve avvenire con il consenso del lavoratore interessato.
    Quando comporti un trasferimento a una unita' produttiva sita a piu' di 50 km da quella in cui il lavoratore e' adibito, il distacco
    puo' avvenire soltanto per comprovate ragioni tecniche, organizzative, produttive o sostitutive.» -/
def WorkerSide.respected (w : WorkerSide) : Option Bool :=
  if w.dutiesChange && !w.consents then some false
  else if 50000 < w.transferMetres then w.reasons.decide true false
  else some true

/-- Up to fifty kilometres and with the same duties the article asks for neither consent nor reasons. -/
theorem near_secondment_needs_no_consent (m : Nat) (h : m ≤ 50000) (c : Bool) (f : Finding) :
    WorkerSide.respected ⟨false, c, m, f⟩ = some true := by
  have : ¬ 50000 < m := by omega
  simp [WorkerSide.respected, this]

/-- Consent does not take the place of the reasons beyond fifty kilometres. -/
theorem consent_is_no_reason (d : Bool) (m : Nat) (h : 50000 < m) : WorkerSide.respected ⟨d, true, m, .denied⟩ = some false := by
  simp [WorkerSide.respected, h, Finding.decide]

inductive SecondmentOutcome where
  | regular
  /-- The worker may ask the court to be employed by the firm that used his work. -/
  | workerMayClaimHost
  /-- The rule on duties or distance is broken; the article states no consequence. -/
  | breachWithoutStatedConsequence
  deriving DecidableEq, Repr

/-- [DLGS:2003:276 art. 30] «Quando il distacco avvenga in violazione di quanto disposto dal comma 1, il lavoratore interessato puo' chiedere,
    mediante ricorso giudiziale a norma dell'articolo 414 del codice di procedura civile, notificato anche soltanto al soggetto che ne
    ha utilizzato la prestazione, la costituzione di un rapporto di lavoro alle dipendenze di quest'ultimo.» The article adds that art.
    27(2) applies, which was repealed in 2015. In the same case both firms commit the offence `Offence.unlicensedOrSham`, for which see
    `fine`: [DLGS:2003:276 art. 18] «di distacco privo dei requisiti di cui all'articolo 30, comma 1» -/
def Secondment.outcome (s : Secondment) (w : WorkerSide) : Option SecondmentOutcome :=
  match s.genuine, w.respected with
  | some false, _ => some .workerMayClaimHost
  | some true, some false => some .breachWithoutStatedConsequence
  | some true, some true => some .regular
  | _, _ => none

/-- FINDING: the remedy of the worker depends on the interest of the employer, not on his own. A secondment far away, or to other duties,
    without consent or reasons gives him no claim against the host under this article as long as the employer has an interest. -/
theorem no_claim_for_breach_against_worker (s : Secondment) (w : WorkerSide) (h : s.genuine = some true)
    (hw : w.respected = some false) : s.outcome w = some .breachWithoutStatedConsequence := by
  simp [Secondment.outcome, h, hw]

/-- Whether the claim against the host is in time. That the limits of a dismissal apply is said by another act, which does not say from
    which day they run here: `start` is the day that the caller takes to count.
    [L:2010:183 art. 32] «Le disposizioni di cui all'articolo 6 della legge 15 luglio 1966, n. 604, come modificato dal comma 1 del presente
    articolo, si applicano anche:» «in ogni altro caso in cui, compresa l'ipotesi prevista dall'articolo 27 del decreto legislativo 10
    settembre 2003, n. 276, si chieda la costituzione o l'accertamento di un rapporto di lavoro in capo a un soggetto diverso dal titolare
    del contratto» -/
def hostClaimInTime (start challenged filed : Date) : Prop := Dismissal.challengedInTime start challenged filed

/-- Whether the employer still answers to the worker for pay and conditions during the secondment. That the host reimburses or pays is an
    agreement between the two firms; the article names no exception, and does not say that the host answers too.
    [DLGS:2003:276 art. 30] «In caso di distacco il datore di lavoro rimane responsabile del trattamento economico e normativo a favore del
    lavoratore.» -/
def employerStillLiable (_hostHasAgreedToPay : Bool) : Bool := true

/-- Whether several firms may be employers of the same workers under the network contract. [DLGS:2003:276 art. 30] «Inoltre per le stesse
    imprese e' ammessa la codatorialita' dei dipendenti ingaggiati con regole stabilite attraverso il contratto di rete stesso» -/
def jointEmploymentAdmitted (sameNetwork rulesInNetworkContract : Bool) : Bool := sameNetwork && rulesInNetworkContract

/-- Whether an agreement with the unions may regulate a secondment to avoid staff cuts; it is not said whether the interest of the employer
    is then dispensed with. [DLGS:2003:276 art. 30] «Resta ferma la disciplina prevista dall'articolo 8, comma 3, del decreto-legge 20 maggio
    1993, n. 148»
    [DL:1993:148 art. 8] «Gli accordi sindacali, al fine di evitare le riduzioni di personale, possono regolare il comando o il distacco di uno
    o piu' lavoratori dall'impresa ad altra per una durata temporanea.» -/
def unionAgreementMayRegulate (toAvoidStaffCuts temporary : Bool) : Bool := toAvoidStaffCuts && temporary

end ItalianLaw.Labour.LabourSupply
