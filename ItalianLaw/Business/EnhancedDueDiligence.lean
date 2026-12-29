import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Customer due diligence: less care, more care, third parties, the client's part

When simplified measures are allowed and enhanced ones due, what enhanced measures consist of, correspondent accounts, and
what may be left to third parties; use of the register of beneficial owners and duties of the client. D.Lgs. 21 November
2007, n. 231, artt. 21-ter to 30. When due diligence is required at all, and the ordinary measures:
`CustomerDueDiligence.lean`. The fines: `AntiLaunderingPenalties.lean`.

A definition here tells whether a step of a procedure does what the articles order; that a contract made against them is void
is nowhere said in these articles.

    COVERS DLGS:2007:231 21-ter, 22-30
    LEFT OUT DLGS:2007:231 1: only the definitions of politically exposed person and of shell bank are used; the list of offices is not repeated
    LEFT OUT DLGS:2007:231 18: only its paragraph 3 is quoted; the ordinary measures are in CustomerDueDiligence
    LEFT OUT DLGS:2007:231 21-ter: how the chamber of commerce handles accreditation, delegates and refusals of access
    LEFT OUT DLGS:2007:231 22: how directors and founders collect the data and what a trust must know; access of the authorities to the data is in SuspiciousTransactions (Storage)
    LEFT OUT DLGS:2007:231 23, 24: most of the signs of low and high risk; they are to be weighed, none of them decides
    LEFT OUT DLGS:2007:231 25: paragraphs 4-ter and 4-quater, further measures that the authorities may order
    LEFT OUT DLGS:2007:231 27: paragraph 5-bis, rules on groups that the authorities may adopt

The other articles from 21 to 21-septies (register of beneficial owners, access of authorities and of others) are not treated.
Which countries are at high risk is decided by the European Commission or the Ministry: an input here.
The text used is the one in force since 23 July 2026; the duties of art. 21-ter have stood in this wording only since that day.
-/

namespace ItalianLaw.Business.EnhancedDueDiligence

open ItalianLaw.Core

/-- What a procedure leaves out: the items that are due and not done. A step complies when the list is empty. -/
def missing {α : Type} (due : List α) (done : α → Bool) : List α := due.filter fun a => !done a

theorem missing_nil_iff {α : Type} (due : List α) (done : α → Bool) :
    missing due done = [] ↔ ∀ a ∈ due, done a = true := by
  simp [missing, List.filter_eq_nil_iff]

/-- Risk found for the client or the operation. -/
inductive Risk where
  | low
  | ordinary
  | high
  deriving DecidableEq, Repr

/-! ## Register of beneficial owners -/

/-- What an entity that consults the register of beneficial owners has to do. -/
inductive RegisterDuty where
  /-- [DLGS:2007:231 art. 21-ter] «esclusivamente a supporto degli adempimenti concernenti l'adeguata verifica della clientela» -/
  | onlyForDueDiligence
  /-- [DLGS:2007:231 art. 21-ter] «previo accreditamento e dietro pagamento dei diritti di segreteria» -/
  | accredited
  /-- [DLGS:2007:231 art. 21-ter] «segnalano tempestivamente alla Camera di commercio territorialmente competente le eventuali
      incongruenze» -/
  | reportsDiscrepancies
  /-- [DLGS:2007:231 art. 21-ter] «acquisiscono e conservano prova dell'iscrizione del titolare effettivo nelle predette sezioni del
      Registro delle imprese ovvero conservano un estratto idoneo a documentare tale iscrizione» -/
  | keepsProof
  /-- [DLGS:2007:231 art. 21-ter] «non esonera i soggetti obbligati dal valutare il rischio» -/
  | ownRiskAssessment
  deriving DecidableEq, Repr

def registerDutiesMissing (discrepancyFound : Bool) (done : RegisterDuty → Bool) : List RegisterDuty :=
  missing ([.onlyForDueDiligence, .accredited, .keepsProof, .ownRiskAssessment] ++
    (if discrepancyFound then [.reportsDiscrepancies] else [])) done

/-- Whether an accreditation still gives access.
    [DLGS:2007:231 art. 21-ter] «consente l'accesso per due anni, decorrenti dalla data del primo accreditamento o dalla data del
    rinnovo espresso dello stesso» -/
def accreditationRuns (from_ today : Date) : Bool := decide (from_ ≤ today ∧ today ≤ plainExpiry from_ (.years 2))

/-- Last day to tell the chamber that the status has changed or ended.
    [DLGS:2007:231 art. 21-ter] «comunica le eventuali modifiche dello status di soggetto obbligato o la sua cessazione entro dieci
    giorni» -/
def statusNoticeDue (change : Date) : Date := plainExpiry change (.days 10)

/-! ## Duties of the client -/

/-- Whether the client has done his part.
    [DLGS:2007:231 art. 22] «I clienti forniscono per iscritto, sotto la propria responsabilita', tutte le informazioni necessarie e
    aggiornate»
    [DLGS:2007:231 art. 22] «dichiarano il proprio stato ai soggetti obbligati» (trustees). -/
def clientStepComplies (inWriting completeAndCurrent isTrustee trusteeDeclared : Bool) : Bool :=
  inWriting && completeAndCurrent && (!isTrustee || trusteeDeclared)

/-- Last day until which information on the own beneficial owner must at least be kept: for a trustee five years from the end of
    the office. For companies and private legal persons art. 22(2) gives five years without a starting day.
    [DLGS:2007:231 art. 22] «ottengono e conservano, per un periodo non inferiore a cinque anni, informazioni adeguate, accurate e
    aggiornate sulla propria titolarita' effettiva»
    [DLGS:2007:231 art. 22] «conservano tali informazioni per un periodo non inferiore a cinque anni dalla cessazione del loro stato
    di fiduciari» -/
def trusteeKeepsUntil (endOfOffice : Date) : Date := plainExpiry endOfOffice (.years 5)

/-- What a shareholder's silence does. -/
structure ShareholderSilence where
  /-- Inertia or refusal without justification, or plainly fraudulent information, on a request of the directors. -/
  unjustified : Bool
  /-- The resolution would not have passed without the vote. -/
  voteDecisive : Bool
  deriving DecidableEq, Repr

/-- The vote cannot be exercised; the resolution can be challenged if the vote was decisive. The text does not say void.
    [DLGS:2007:231 art. 22] «rendono inesercitabile il relativo diritto di voto e comportano l'impugnabilita', a norma dell'articolo
    2377 del codice civile, delle deliberazioni eventualmente assunte con il suo voto determinante» -/
def ShareholderSilence.mayVote (s : ShareholderSilence) : Bool := !s.unjustified

def ShareholderSilence.resolutionChallengeable (s : ShareholderSilence) : Bool := s.unjustified && s.voteDecisive

/-! ## Less or more care -/

/-- Whether a person counts as politically exposed on `day` for an office held; the same holds for family and for those known to
    have close ties. `left`: the day the office ended. Later on enhanced measures are due at high risk, as for everybody.
    [DLGS:2007:231 art. 24] «in presenza di un elevato rischio», «abbiano cessato di rivestire le relative cariche pubbliche da piu'
    di un anno»
    [DLGS:2007:231 art. 1] «le persone fisiche che occupano o hanno cessato di occupare da meno di un anno importanti cariche
    pubbliche, nonche' i loro familiari e coloro che con i predetti soggetti intrattengono notoriamente stretti legami» -/
def politicallyExposed (left : Option Date) (day : Date) : Bool :=
  match left with
  | none => true
  | some d => decide (day < d.addYears 1)

structure Case where
  risk : Risk
  suspicion : Bool
  /-- A third country at high risk is involved. -/
  highRiskCountry : Bool
  /-- The client is a branch or subsidiary there, controlled by a bound entity of the Union, that follows the group's policies. -/
  groupUnitThere : Bool
  /-- Cross-border correspondent relationship with payments, or services for crypto-assets, with an institution of a third
      country. -/
  correspondent : Bool
  /-- Client or beneficial owner is politically exposed. -/
  exposed : Bool
  /-- The exposed person acts as an organ of a public administration. -/
  asPublicOrgan : Bool
  deriving DecidableEq, Repr

/-- Whether enhanced measures are due; `none`: the entity decides by the risk.
    [DLGS:2007:231 art. 24] «in presenza di un elevato rischio di riciclaggio o di finanziamento del terrorismo applicano misure
    rafforzate di adeguata verifica della clientela»
    [DLGS:2007:231 art. 24] «I soggetti obbligati applicano sempre misure di adeguata verifica rafforzata della clientela in caso
    di: a) rapporti continuativi, prestazioni professionali ed operazioni che coinvolgono paesi terzi ad alto rischio; b) rapporti
    di corrispondenza transfrontalieri»
    [DLGS:2007:231 art. 24] «con clienti e relativi titolari effettivi che siano persone politicamente esposte, salve le ipotesi in
    cui le predette persone politicamente esposte agiscono in veste di organi delle pubbliche amministrazioni. In dette ipotesi, i
    soggetti obbligati adottano misure di adeguata verifica della clientela commisurate al rischio in concreto rilevato»
    [DLGS:2007:231 art. 24] «I soggetti obbligati valutano, in base al rischio, se applicare misure rafforzate di adeguata verifica
    nei confronti di succursali o filiazioni, aventi sede in paesi terzi ad alto rischio»
    Reading adopted: the last sentence is an exception to the first letter; by the other reading that letter («sempre») would leave
    it nothing to decide. -/
def Case.enhancedDue (c : Case) : Option Bool :=
  if c.risk = .high ∨ c.correspondent = true ∨ (c.exposed = true ∧ c.asPublicOrgan = false) then some true
  else if c.highRiskCountry then (if c.groupUnitThere then none else some true)
  else some false

/-- Whether simplified measures are allowed.
    [DLGS:2007:231 art. 23] «In presenza di un basso rischio di riciclaggio o di finanziamento del terrorismo, i soggetti obbligati
    possono applicare misure di adeguata verifica della clientela semplificate sotto il profilo dell'estensione e della frequenza
    degli adempimenti prescritti dall'articolo 18»
    [DLGS:2007:231 art. 23] «fermo l'obbligo di commisurarne l'estensione al rischio in concreto rilevato»
    [DLGS:2007:231 art. 23] «L'applicazione di obblighi semplificati di adeguata verifica della clientela e' comunque esclusa quando
    vi e' sospetto di riciclaggio o di finanziamento del terrorismo» -/
def Case.simplifiedAllowed (c : Case) : Bool :=
  decide (c.risk = .low) && !c.suspicion && decide (c.enhancedDue ≠ some true)

/-- The same case never allows less and asks more. -/
theorem never_both (c : Case) (h : c.simplifiedAllowed = true) : c.enhancedDue ≠ some true := by
  simp [Case.simplifiedAllowed] at h; exact h.2

/-- A politically exposed client is never treated with simplified measures, except as an organ of a public administration. -/
theorem exposed_not_simplified (c : Case) (h : c.exposed = true) (k : c.asPublicOrgan = false) :
    c.simplifiedAllowed = false := by
  simp [Case.simplifiedAllowed, Case.enhancedDue, h, k]

/-- What a procedure does in the name of simplification. -/
inductive Simplification where
  | lessExtent
  | lessFrequent
  /-- One of the measures of art. 18, as identification or constant control, is not taken at all. -/
  | leavesOutAMeasure
  deriving DecidableEq, Repr

/-- Whether it stands.
    Reading adopted: to leave a measure out is not a simplification. The leave concerns two features of the duties only, and at the
    same low risk art. 18 lets the check of the identity be put off, never dropped. By the other reading an extent could be nil.
    [DLGS:2007:231 art. 23] «semplificate sotto il profilo dell'estensione e della frequenza degli adempimenti prescritti
    dall'articolo 18»
    [DLGS:2007:231 art. 18] «In presenza di un basso rischio», «completano le procedure di verifica dell'identita'» -/
def Simplification.stands (allowed : Bool) (s : Simplification) : Bool := allowed && s != .leavesOutAMeasure

/-- Whether a life insurance is a sign of low risk by its premium; one sign among others, not a permission.
    [DLGS:2007:231 art. 23] «nel caso in cui il premio annuale non ecceda i 1.000 euro o il cui premio unico non sia di importo
    superiore a 2.500 euro» -/
def smallLifePremium (yearly : Bool) (premium : NatCents) : Bool :=
  decide (premium ≤ if yearly then euros 1000 else euros 2500)

/-- A product of electronic money for which the authorities may allow banks and institutions of electronic money simplified
    measures. -/
structure ElectronicMoney where
  rechargeable : Bool
  /-- Greatest use in a month, if there is a limit, and whether it can be spent only in Italy. -/
  monthlyLimit : Option NatCents
  onlyInItaly : Bool
  mostStored : NatCents
  onlyGoodsOrServices : Bool
  fedAnonymously : Bool
  /-- In a way fit to show anomalous or suspicious operations. -/
  issuerMonitors : Bool
  refundableInCash : Bool
  /-- Greatest amount of a remote payment; `none`: not usable at a distance. -/
  mostRemote : Option NatCents
  deriving DecidableEq, Repr

/-- Whether all the conditions are met. They only open the way to a measure of the authorities; without it nothing is allowed.
    [DLGS:2007:231 art. 23] «possono individuare la tipologia delle misure di adeguata verifica semplificata che le banche e gli
    istituti di moneta elettronica sono autorizzati ad applicare in relazione a prodotti di moneta elettronica, ricorrendo,
    cumulativamente, le seguenti condizioni: a) lo strumento di pagamento non e' ricaricabile ovvero e' previsto un limite mensile
    massimo di utilizzo di 150 euro che puo' essere speso solo nel territorio della Repubblica; b) l'importo massimo memorizzato
    sul dispositivo non supera i 150 euro; c) lo strumento di pagamento e' utilizzato esclusivamente per l'acquisto di beni o
    servizi; d) lo strumento di pagamento non e' alimentato con moneta elettronica anonima; e) l'emittente effettua un controllo
    sulle operazioni effettuate»
    [DLGS:2007:231 art. 23] «qualora l'importo memorizzato sul dispositivo sia superiore a 50 euro, tale importo non sia rimborsato o
    ritirato in contanti»
    [DLGS:2007:231 art. 23] «non e' utilizzato per operazioni di pagamento a distanza», «qualora l'importo dell'operazione e'
    superiore a 50 euro» -/
def ElectronicMoney.conditionsMet (e : ElectronicMoney) : Bool :=
  (!e.rechargeable || (e.monthlyLimit.any (· ≤ euros 150) && e.onlyInItaly)) &&
  decide (e.mostStored ≤ euros 150) && e.onlyGoodsOrServices && !e.fedAnonymously && e.issuerMonitors &&
  (decide (e.mostStored ≤ euros 50) || !e.refundableInCash) && e.mostRemote.all (· ≤ euros 50)

/-! ## Content of enhanced due diligence -/

inductive Enhanced where
  /-- [DLGS:2007:231 art. 25] «acquisendo informazioni aggiuntive sul cliente e sul titolare effettivo, approfondendo gli elementi
      posti a fondamento delle valutazioni sullo scopo e sulla natura del rapporto e intensificando la frequenza» -/
  | moreInformation | deeperPurpose | moreFrequentControl
  /-- Before starting, continuing or carrying out, not after.
      [DLGS:2007:231 art. 25] «ottengono l'autorizzazione dei soggetti titolari di poteri di amministrazione o direzione ovvero di
      loro delegati o, comunque, di soggetti che svolgono una funzione equivalente, prima di avviare o proseguire o intrattenere
      un rapporto continuativo, una prestazione professionale o effettuare un'operazione occasionale con tali clienti» -/
  | priorApproval
  /-- [DLGS:2007:231 art. 25] «applicano misure adeguate per stabilire l'origine del patrimonio e dei fondi impiegati» -/
  | originOfWealthAndFunds
  /-- [DLGS:2007:231 art. 25] «assicurano un controllo costante e rafforzato»; for high-risk countries also
      «individuando schemi operativi da sottoporre ad approfondimento» -/
  | constantEnhancedControl
  /-- [DLGS:2007:231 art. 25] «acquisiscono informazioni aggiuntive in merito allo scopo e alla natura» -/
  | purposeAndNature
  /-- [DLGS:2007:231 art. 25] «acquisiscono informazioni sull'origine dei fondi e sulla situazione economico-patrimoniale del cliente
      e del titolare effettivo» -/
  | fundsAndEconomicSituation
  /-- [DLGS:2007:231 art. 25] «acquisiscono informazioni sulle motivazioni delle operazioni previste o eseguite» -/
  | reasonsOfOperations
  deriving DecidableEq, Repr

/-- Whether the procedure can tell who is politically exposed; it is due for every client.
    [DLGS:2007:231 art. 25] «definiscono adeguate procedure, basate sul rischio, per determinare se il cliente sia una persona
    politicamente esposta» -/
def exposureProcedureComplies (defined basedOnRisk : Bool) (adequate : Finding) : Option Bool :=
  if defined && basedOnRisk then adequate.decide true false else some false

inductive Ground where
  | highRisk
  /-- A politically exposed person, not acting as an organ of a public administration. -/
  | exposedPerson
  | highRiskCountry
  deriving DecidableEq, Repr

/-- Measures due besides the ordinary ones. `occasional`: an occasional operation outside a relationship or a professional service;
    then the measures that the article ties to these fall away: more frequent or constant control, and additional information on
    their purpose and nature.
    [DLGS:2007:231 art. 25] «nel corso del rapporto continuativo o della prestazione professionale»
    [DLGS:2007:231 art. 25] «assicurano un controllo costante e rafforzato del rapporto continuativo o della prestazione
    professionale»
    [DLGS:2007:231 art. 25] «in merito allo scopo e alla natura del rapporto continuativo o della prestazione professionale»
    Reading adopted: an exposed person who acts as an organ of a public administration is outside art. 25(4) too, because art. 24
    takes these cases out of enhanced measures; art. 25(4) itself does not repeat the exception.
    [DLGS:2007:231 art. 25] «oltre alle ordinarie misure di adeguata verifica della clientela, adottano le seguenti ulteriori misure»
    [DLGS:2007:231 art. 25] «Nei casi di rapporti continuativi, prestazioni professionali e operazioni che coinvolgono paesi terzi ad
    alto rischio, i soggetti obbligati, in aggiunta a quanto previsto dal comma 1» -/
def enhancedMeasures (g : Ground) (occasional : Bool) : List Enhanced :=
  match g with
  | .highRisk => [.moreInformation, .deeperPurpose] ++ if occasional then [] else [.moreFrequentControl]
  | .exposedPerson => [.priorApproval, .originOfWealthAndFunds] ++ if occasional then [] else [.constantEnhancedControl]
  | .highRiskCountry => [.moreInformation, .deeperPurpose, .fundsAndEconomicSituation, .reasonsOfOperations, .priorApproval] ++
      if occasional then [] else [.moreFrequentControl, .purposeAndNature, .constantEnhancedControl]

/-- The approval of the management is asked by law for exposed persons and high-risk countries, not for high risk alone. -/
theorem approval_not_for_risk_alone (g : Ground) (o : Bool) :
    Enhanced.priorApproval ∈ enhancedMeasures g o ↔ g ≠ .highRisk := by
  cases g <;> cases o <;> decide

/-- Whether an unusual operation was treated as ordered.
    [DLGS:2007:231 art. 24] «esaminano contesto e finalita' di operazioni caratterizzate da importi insolitamente elevati ovvero
    rispetto alle quali sussistono dubbi circa la finalita' cui le medesime sono, in concreto, preordinate e, in ogni caso,
    rafforzano il grado e la natura delle verifiche» -/
def unusualOperationComplies (unusuallyLarge purposeInDoubt contextExamined checksStrengthened : Bool) : Bool :=
  !(unusuallyLarge || purposeInDoubt) || (contextExamined && checksStrengthened)

/-- Further measures at the start of a cross-border correspondent relationship with an institution of a third country. -/
inductive Correspondent where
  /-- [DLGS:2007:231 art. 25] «raccolgono sull'ente creditizio o istituto finanziario corrispondente informazioni sufficienti» -/
  | informationAndSupervision
  /-- [DLGS:2007:231 art. 25] «valutano la qualita' dei controlli in materia di prevenzione del riciclaggio» -/
  | qualityOfControls
  /-- [DLGS:2007:231 art. 25] «prima di aprire nuovi conti di corrispondenza» -/
  | approvalBeforeOpening
  /-- [DLGS:2007:231 art. 25] «definiscono in forma scritta i termini dell'accordo con l'ente creditizio o istituto finanziario
      corrispondente e i rispettivi obblighi» -/
  | writtenAgreement
  /-- [DLGS:2007:231 art. 25] «abbia sottoposto ad adeguata verifica i clienti che hanno un accesso diretto ai conti di passaggio» -/
  | clientsWithDirectAccess
  /-- Payments only. [DLGS:2007:231 art. 25] «assicurano un monitoraggio costante del rapporto» -/
  | constantMonitoring
  /-- Crypto-assets only.
      [DLGS:2007:231 art. 25-bis] «determinano se l'intermediario corrispondente e' autorizzato o registrato» -/
  | authorizedOrRegistered
  /-- Crypto-assets only. [DLGS:2007:231 art. 25-bis] «aggiornano le informazioni sull'adeguata verifica per il rapporto di
      corrispondenza periodicamente o qualora emergano nuovi rischi» -/
  | informationUpdated
  deriving DecidableEq, Repr

/-- Measures due, by what the relationship carries out: payments, services for crypto-assets (other than advice), or both.
    [DLGS:2007:231 art. 25] «Nel caso di rapporti di corrispondenza transfrontalieri», «che comportano l'esecuzione di pagamenti»
    [DLGS:2007:231 art. 25-bis] «Nel caso di rapporti di corrispondenza transfrontalieri che comportano l'esecuzione di servizi per
    le cripto-attivita'», «con l'eccezione della lettera h) di tale punto» -/
def correspondentMeasures (payments cryptoServices : Bool) : List Correspondent :=
  (if payments || cryptoServices then
    [.informationAndSupervision, .qualityOfControls, .approvalBeforeOpening, .writtenAgreement, .clientsWithDirectAccess] else []) ++
    (if payments then [.constantMonitoring] else []) ++
    (if cryptoServices then [.authorizedOrRegistered, .informationUpdated] else [])

/-- An agreement with a correspondent of a third country by word of mouth is always a breach. -/
theorem correspondent_agreement_in_writing (payments crypto : Bool) (k : (payments || crypto) = true)
    (done : Correspondent → Bool) (h : done .writtenAgreement = false) :
    missing (correspondentMeasures payments crypto) done ≠ [] := by
  rw [Ne, missing_nil_iff]
  intro all
  have := all .writtenAgreement (by cases payments <;> cases crypto <;> simp_all [correspondentMeasures])
  simp [h] at this

/-- Whether a provider of crypto services ended a correspondent relationship as ordered.
    [DLGS:2007:231 art. 25-bis] «che decidono di porre fine ai rapporti di corrispondenza per motivi connessi al riciclaggio e al
    finanziamento del terrorismo documentano tale decisione» -/
def endOfCorrespondenceComplies (forLaunderingReasons documented : Bool) : Bool := !forLaunderingReasons || documented

/-- Whether a banking or financial intermediary may open or keep the account, also indirectly.
    [DLGS:2007:231 art. 25] «E' fatto divieto agli intermediari bancari e finanziari di aprire o mantenere, anche indirettamente,
    conti di corrispondenza con banche di comodo.»
    A shell bank is one [DLGS:2007:231 art. 1] «che non ha una struttura organica e gestionale significativa nel paese in cui e'
    stato costituito e autorizzato all'esercizio dell'attivita' ne' e' parte di un gruppo finanziario soggetto a un'efficace
    vigilanza su base consolidata» -/
def correspondentAccountAllowed (realStructure inSupervisedGroup : Bool) : Bool := realStructure || inSupervisedGroup

/-- Whether an insurance benefit to an exposed beneficiary, or one with an exposed owner, was paid (or the contract assigned) as
    ordered. [DLGS:2007:231 art. 25] «informare l'alta dirigenza prima del pagamento dei proventi della polizza; b) eseguire
    controlli piu' approfonditi sull'intero rapporto con il contraente» -/
def exposedBeneficiaryComplies (managementToldBefore deeperControls : Bool) : Bool := managementToldBefore && deeperControls

/-! ## Third parties -/

/-- Tasks of due diligence: identification and check of the identity (art. 18(1)(a) and (b)), purpose and nature (c), constant
    control (d). -/
inductive Task where
  | identification
  | verification
  | purpose
  | monitoring
  deriving DecidableEq, Repr

inductive ThirdParty where
  /-- Banking or financial intermediary of art. 3(2), or one with its seat in another Member State. -/
  | intermediaryInUnion
  /-- One with its seat in a third country. -/
  | intermediaryOutside (likeMeasures supervised : Bool)
  /-- A professional, for another professional or for somebody else. -/
  | professional (forProfessional : Bool)
  /-- Supplier or agent who by contract is like an employee, or stably part of the organization. -/
  | insideOrganization
  /-- Credit mediator or agent in financial activity through whom the client was met. -/
  | creditMediatorOrAgent (forIntermediary : Bool)
  /-- External collaborator under a convention that states the duties and how they are met, for consumer credit, leasing or other
      business named by the Bank of Italy. -/
  | collaboratorUnderConvention (forIntermediary namedBusiness dutiesStated : Bool)
  | other
  deriving DecidableEq, Repr

/-- Whether the task may be left to the third party. The bound entity answers for it all the same.
    [DLGS:2007:231 art. 26] «Ferma la responsabilita' dei soggetti obbligati in ordine agli adempimenti di cui al presente Titolo»
    [DLGS:2007:231 art. 30] «Resta in ogni caso ferma la responsabilita' dei soggetti obbligati»
    Through credit mediators, agents and collaborators only the identification is allowed; the check of the identity is not named.
    `highRiskSeat`: the third party has its seat in a third country at high risk. `byAuthority`: the authority has set
    organizational safeguards under art. 30(1-bis), and they are in place; the ban of art. 29 is taken to hold also then.
    [DLGS:2007:231 art. 26] «e' consentito ai medesimi di ricorrere a terzi per l'assolvimento degli obblighi di adeguata verifica di
    cui all'articolo 18, comma 1, lettere a), b) e c)»
    [DLGS:2007:231 art. 26] «sono tenuti ad applicare misure di adeguata verifica della clientela e di conservazione dei documenti di
    livello analogo a quelle previste dalla direttiva; 2) sono sottoposti a controlli di vigilanza in linea con quelli previsti dal
    diritto dell'Unione europea; e) i professionisti nei confronti di altri professionisti»
    [DLGS:2007:231 art. 27] «l'intermediario puo' procedere all'identificazione acquisendo da tali soggetti obbligati le informazioni
    necessarie, anche senza la presenza contestuale del cliente»
    [DLGS:2007:231 art. 27] «l'identificazione puo' essere effettuata da collaboratori esterni legati all'intermediario da apposita
    convenzione, nella quale siano specificati gli obblighi previsti dal presente decreto e ne siano conformemente regolate le
    modalita' di adempimento»
    [DLGS:2007:231 art. 29] «E' fatto divieto ai soggetti obbligati di avvalersi di terzi aventi sede in Paesi terzi ad alto rischio.»
    [DLGS:2007:231 art. 30] «Le disposizioni della presente sezione non si applicano ai rapporti di esternalizzazione o di agenzia nei
    casi in cui», «il fornitore del servizio esternalizzato o l'agente siano equiparabili ai dipendenti»
    [DLGS:2007:231 art. 30] «l'assolvimento degli obblighi di adeguata verifica di cui all'articolo 18, comma 1, lettere a) e b) puo'
    essere esternalizzato a terzi diversi da quelli di cui all'articolo 26, comma 2» -/
def ThirdParty.may (t : ThirdParty) (m : Task) (highRiskSeat byAuthority : Bool) : Bool :=
  let delegable := m != .monitoring
  let identity := m == .identification || m == .verification
  match t with
  | .insideOrganization => true
  | t => !highRiskSeat && ((byAuthority && identity) || match t with
      | .intermediaryInUnion => delegable
      | .intermediaryOutside like supervised => delegable && like && supervised
      | .professional forProfessional => delegable && forProfessional
      | .creditMediatorOrAgent intermediary => m == .identification && intermediary
      | .collaboratorUnderConvention intermediary named stated => m == .identification && intermediary && named && stated
      | _ => false)

/-- The constant control of the relationship is never left to somebody outside the organization. -/
theorem monitoring_stays (t : ThirdParty) (r a : Bool) (h : t.may .monitoring r a = true) : t = .insideOrganization := by
  cases t <;> simp_all [ThirdParty.may]

/-- Nobody outside the organization with a seat in a high-risk country may be used. -/
theorem not_from_high_risk_country (t : ThirdParty) (a : Bool) (m : Task) (h : t ≠ .insideOrganization) :
    t.may m true a = false := by
  cases t <;> simp_all [ThirdParty.may]

/-- What is needed when a third party has done the work. -/
inductive Reliance where
  /-- [DLGS:2007:231 art. 27] «previo rilascio di idonea attestazione da parte del terzo che abbia provveduto ad adempiervi
      direttamente» -/
  | attestation
  /-- [DLGS:2007:231 art. 27] «deve essere univocamente riconducibile al terzo e deve essere trasmessa dal terzo medesimo al soggetto
      obbligato che se ne avvale» -/
  | sentByThirdParty
  /-- [DLGS:2007:231 art. 27] «il corretto adempimento degli obblighi da parte dell'attestante in relazione alle attivita' di verifica
      effettuate nonche' la coincidenza tra il cliente verificato dal terzo e il soggetto a cui l'attestazione si riferisce» -/
  | confirmsDutiesAndIdentity
  /-- [DLGS:2007:231 art. 27] «mettono a disposizione dei soggetti obbligati le informazioni richieste» -/
  | informationAvailable
  /-- [DLGS:2007:231 art. 28] «valutano se gli elementi raccolti e le verifiche effettuate dai terzi siano idonei e sufficienti»,
      «verificano, nei limiti della diligenza professionale, la veridicita' dei documenti ricevuti» -/
  | ownEvaluation
  /-- Only with doubts on the identity: identification and due diligence done again by the entity itself.
      [DLGS:2007:231 art. 28] «i soggetti obbligati provvedono, in proprio a compierne l'identificazione e ad adempiere, in via
      diretta, agli obblighi di adeguata verifica» -/
  | doneByOneself
  /-- Only on request. [DLGS:2007:231 art. 27] «sono trasmesse, senza ritardo, dai terzi medesimi ai soggetti obbligati che ne
      facciano richiesta» -/
  | copiesWithoutDelay
  deriving DecidableEq, Repr

/-- What is missing when a third party of art. 26(2) has done the work. For credit mediators, agents and collaborators (art. 27(4)
    and (5)) no attestation is named: they hand over the data, and the entity identifies the client. -/
def relianceMissing (doubtsOnIdentity copiesRequested : Bool) (done : Reliance → Bool) : List Reliance :=
  missing ([.attestation, .sentByThirdParty, .confirmsDutiesAndIdentity, .informationAvailable, .ownEvaluation] ++
    (if doubtsOnIdentity then [.doneByOneself] else []) ++ (if copiesRequested then [.copiesWithoutDelay] else [])) done

end ItalianLaw.Business.EnhancedDueDiligence
