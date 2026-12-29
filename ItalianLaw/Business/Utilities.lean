import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Contracts for telephone, internet and television, and for electricity

What an operator or supplier may write into the contract of a user: greatest duration, notice and cost of leaving, renewal, change of
the conditions, billing, limitation of bills, change of operator with the same number, void clauses. D.L. 7/2007, art. 1; code of
electronic communications (D.Lgs. 259/2003), art. 98 and the numbered articles after it; D.Lgs. 210/2021, artt. 5-11.

    COVERS DL:2007:7 1
    COVERS DLGS:2003:259 98-98
    COVERS DLGS:2021:210 5-11
    LEFT OUT DL:2007:7 1: presentation of the offers, powers of the authority and fines, adaptation of contracts running in 2007
    LEFT OUT DLGS:2003:259 98: only services bundled with the universal service; the cost control tools are in an annex
    LEFT OUT DLGS:2003:259 98-bis, 98-ter, 98-quater, 98-quinquies: cost, funding and extent of the universal service
    LEFT OUT DLGS:2003:259 98-sexies, 98-septies, 98-octies, 98-novies, 98-decies: numbering resources and access to numbers
    LEFT OUT DLGS:2003:259 98-terdecies: fundamental rights as a limit of public measures
    LEFT OUT DLGS:2003:259 98-quaterdecies: contents of the information and of the summary (annex 8), tools to watch consumption, fines
    LEFT OUT DLGS:2003:259 98-quindecies, 98-sex-decies: comparison tools and published information on quality
    LEFT OUT DLGS:2003:259 98-duodevicies: tasks of the operators and of the authority in a change, indemnities set by the authority
    LEFT OUT DLGS:2003:259 98-vicies, 98-vicies-semel, 98-vicies-bis, 98-vicies-ter: availability, emergency calls and public alarms
    LEFT OUT DLGS:2003:259 98-vicies-quater, 98-vicies-quinquies, 98-vicies-sexies, 98-vicies-septies: disability, directories, receivers
    LEFT OUT DLGS:2003:259 98-duodetricies, 98-tricies: extra facilities that the authority may impose, notices to the Commission
    LEFT OUT DLGS:2003:259 98-undetricies: how users are identified, lists for the Ministry of the Interior
    LEFT OUT DLGS:2021:210 5: complaints, standard of service, tasks of the regulator
    LEFT OUT DLGS:2021:210 6: contents of the bills
    LEFT OUT DLGS:2021:210 7: collective changes of supplier and measures against customers in arrears
    LEFT OUT DLGS:2021:210 8: data, risks and monitoring of contracts at a dynamic price
    LEFT OUT DLGS:2021:210 9: technical standards of meters; only the term to install one is used
    LEFT OUT DLGS:2021:210 10: the public portal that compares offers
    LEFT OUT DLGS:2021:210 11: how the service for vulnerable customers is assigned, small islands, observatory

These are special rules beside the *codice del consumo*, which applies too: contracts by telephone, the void contract after a forbidden
call for electricity or gas, withdrawal in the first days, unfair terms, renewal: `Business.Consumers` (`boundByTelephone`,
`energyCallContractVoid`, `Contract.withdrawalEnd`, `Listed`, `mayLeaveRenewed`). D.Lgs. 210/2021 speaks of electricity only; for gas
the acts read here have the ban on calls and nothing on the contents of the contract.

Not modelled: the limitation of the price of electricity, gas and water in art. 1, paragraphs 4 to 10, of L. 205/2017. The article is
kept in parts whose printed version ends on 31 December 2026, so that it cannot be quoted here: a reader with such bills must look
there and not at the general periods. Decisions of the authorities (AGCOM, ARERA), to which many of these articles refer, are not in
the sources, nor are the regulations of the European Union on internet access.

The code and D.Lgs. 210/2021 carry out directives of the European Union, which are not in the sources either: [DLGS:2003:259 art. 98-septies-decies] «ex art. 105
eecc», [DLGS:2021:210 art. 5] «ferme e impregiudicate le norme di diritto nazionale e di diritto dell'Unione europea a tutela dei
consumatori». Every answer here is that of the national text, and may give way to an act of the Union.
-/

namespace ItalianLaw.Business.Utilities

open ItalianLaw.Core

/-! ## Electronic communications: who and what -/

inductive User where
  | consumer
  /-- Micro or small business, or non-profit organization. `waived`: it expressly agreed not to have the rules applied. -/
  | small (waived : Bool)
  | business
  deriving DecidableEq, Repr

/-- Whether the user has the rules on duration.
    [DLGS:2003:259 art. 98-septies-decies] «Le disposizioni di cui al comma 1 si applicano anche agli utenti finali che sono microimprese,
    piccole imprese o organizzazioni senza scopo di lucro, a meno che non abbiano espressamente acconsentito a non applicare tali
    disposizioni.» -/
def User.asConsumer : User → Bool
  | .consumer => true
  | .small waived => !waived
  | .business => false

inductive Service where
  | internetAccess
  /-- Telephone and messages with a number, and other services open to the public. -/
  | telephone
  /-- Interpersonal communication that does not use numbers. -/
  | numberIndependent
  /-- Transmission between machines. -/
  | machineToMachine
  deriving DecidableEq, Repr

/-- Whether the rules on duration and renewal reach the service. In a bundle offered to a consumer (or a small user who did not waive this) with
    internet access or a telephone service they reach every element: [DLGS:2003:259 art. 98-undevicies] «a tutti gli elementi del pacchetto,
    compresi, se del caso quelli non altrimenti contemplati da tali disposizioni».
    [DLGS:2003:259 art. 98-septies-decies] «diversi dai servizi di comunicazione interpersonale indipendenti dal numero e dai servizi di
    trasmissione utilizzati per la fornitura di servizi da macchina a macchina»
    [DLGS:2003:259 art. 98-undecies] «A eccezione degli articoli 98-duodecies e 98-ter decies, il presente titolo non si applica alle
    microimprese che forniscono servizi di comunicazione interpersonale indipendenti dal numero, a meno che queste forniscano altri
    servizi di comunicazione elettronica.» -/
def Service.durationRules : Service → Bool
  | .internetAccess | .telephone => true
  | .numberIndependent | .machineToMachine => false

/-! ### Duration -/

structure Commitment where
  user : User
  service : Service
  /-- Months for which the user is bound. -/
  months : Nat
  /-- The offer is a promotion that comprises both services and goods. -/
  promotionWithGoods : Bool
  /-- A separate contract that only spreads the price of installing a physical connection, without modem or router. -/
  separateInstalments : Bool
  deriving DecidableEq, Repr

/-- Whether a commitment of this length is allowed.
    [DLGS:2003:259 art. 98-septies-decies] «non impongano un periodo di impegno superiore a 24 mesi con l'obbligo di prevedere che tra le
    offerte commerciali almeno una abbia una durata massima iniziale di 12 mesi»
    [DLGS:2003:259 art. 98-septies-decies] «Le disposizioni del comma 1 non si applicano alla durata di un contratto a rate se il consumatore
    ha convenuto in un contratto separato di rateizzare i pagamenti esclusivamente per l'installazione di una connessione fisica», «non
    include l'apparecchiatura terminale, a esempio router o modem»
    [DL:2007:7 art. 1] «ove comprenda offerte promozionali aventi ad oggetto la fornitura sia di servizi che di beni, non puo' avere durata
    superiore a ventiquattro mesi»
    The exception for instalments is one to paragraph 1 of the code only; the rule on promotions has none.
    Neither article says what a longer duration becomes (void, or reduced to 24 months); the first one is addressed to the authority. -/
def Commitment.allowed (c : Commitment) : Bool :=
  let codeRule := c.user.asConsumer && c.service.durationRules && !c.separateInstalments
  !(c.promotionWithGoods || codeRule) || decide (c.months ≤ 24)

theorem consumer_at_most_two_years (m : Nat) (p : Bool) :
    Commitment.allowed ⟨.consumer, .internetAccess, m, p, false⟩ = true ↔ m ≤ 24 := by
  simp [Commitment.allowed, User.asConsumer, Service.durationRules]

/-- With a telephone in the offer the limit holds for a large business too. -/
theorem promotion_with_goods_binds_all (u : User) (s : Service) (m : Nat) (i : Bool) (h : 24 < m) :
    Commitment.allowed ⟨u, s, m, true, i⟩ = false := by
  simp [Commitment.allowed]; omega

/-- Whether more equipment or services bought later from the provider of internet access or of a telephone service prolong the first contract.
    [DLGS:2003:259 art. 98-undevicies] «non prolunga la durata originaria del contratto a cui tali servizi o apparecchiature terminali sono
    aggiunti, salvo qualora il consumatore convenga diversamente, in maniera espressa, al momento della sottoscrizione relativa a servizi
    o apparecchiature terminali supplementari»
    [DLGS:2003:259 art. 98-undevicies] «si applicano anche agli utenti finali che sono microimprese, piccole imprese o organizzazioni senza
    scopo di lucro, a meno che non abbiano espressamente acconsentito» -/
def additionProlongs (u : User) (expresslyAgreedThen : Bool) : Option Bool :=
  if u.asConsumer then some expresslyAgreedThen else none

/-! ### Leaving -/

/-- Whether a clause on the notice of the user stands, in a contract on the operator's standard terms.
    [DL:2007:7 art. 1] «devono prevedere la facolta' del contraente di recedere dal contratto o di trasferire le utenze presso altro
    operatore senza vincoli temporali o ritardi non giustificati e senza spese non giustificate da costi dell'operatore e non possono
    imporre un obbligo di preavviso superiore a trenta giorni. Le clausole difformi sono nulle, fatta salva la facolta' degli operatori di
    adeguare»
    What notice is due when the clause is void the article does not say. -/
def noticeClauseStands (days : Nat) : Bool := decide (days ≤ 30)

/-- Greatest charge for leaving a contract on standard terms before its end; `none`: the user was not told of the charge when the offer was
    advertised and at the signature, for which the article names no consequence. `operatorCost`: real costs of the withdrawal, or of closing
    the line or moving the service, as shown.
    [DL:2007:7 art. 1] «le spese relative al recesso o al trasferimento dell'utenza ad altro operatore sono commisurate al valore del
    contratto e ai costi reali sopportati dall'azienda, ovvero ai costi sostenuti per dismettere la linea telefonica o trasferire il
    servizio, e comunque rese note al consumatore al momento della pubblicizzazione dell'offerta e in fase di sottoscrizione del
    contratto»
    Not modelled: how the charge is measured by the value of the contract; and for a promotion the further limit «equi e proporzionati al
    valore del contratto e alla durata residua della promozione offerta». -/
def leavingCharge (asked operatorCost : NatCents) (toldInOfferAndContract : Bool) : Option NatCents :=
  if toldInOfferAndContract then some (min asked operatorCost) else none

theorem leaving_charge_at_most_cost (a c x : NatCents) (h : leavingCharge a c true = some x) : x ≤ c := by
  simp only [leavingCharge, ite_true, Option.some.injEq] at h
  rw [← h]; exact Nat.min_le_right a c

/-- Whether the user may leave in the way he chose.
    [DL:2007:7 art. 1] «devono seguire le medesime forme utilizzabili al momento dell'attivazione o dell'adesione al contratto. In ogni caso,
    gli operatori di telefonia, di reti televisive e di comunicazioni elettroniche devono consentire la possibilita' per consumatori e
    utenti di comunicare il recesso o il cambio di gestore con modalita' telematiche.» -/
def leavingFormAccepted (sameAsConclusion online : Bool) : Bool := sameAsConclusion || online

/-- Reasons for which the code lets the user leave before the end and at no cost. -/
inductive FreeExit where
  /-- After the automatic extension of a contract for a fixed time. -/
  | afterExtension
  /-- The operator communicates new conditions. -/
  | newConditions
  /-- The service differs from the contract in a significant and lasting or frequent way. -/
  | poorPerformance
  deriving DecidableEq, Repr

/-- What the user owes then, apart from the service received during a notice: only something for equipment supplied with the contract that he
    chooses to keep. `equipmentValue`: its value in proportion to the time, as agreed at the conclusion; `remainingFee`: what remained to be
    paid for the service until the end.
    [DLGS:2003:259 art. 98-septies-decies] «non e' dovuto alcun corrispettivo, a qualsiasi titolo, a eccezione di quanto previsto per le
    apparecchiature terminali abbinate al contratto al momento della stipula e fornite dall'operatore che l'utente sceglie di mantenere.
    In tale ipotesi gli importi eventualmente dovuti non superano il loro valore in proporzione al tempo, concordato al momento della
    conclusione del contratto o la quota rimanente della tariffa per i servizi prestati fino alla fine del contratto, a seconda di quale
    sia inferiore.» -/
def freeExitOwed (keepsEquipment : Bool) (equipmentValue remainingFee : NatCents) : NatCents :=
  if keepsEquipment then min equipmentValue remainingFee else 0

/-- Who gives the equipment back owes nothing. -/
theorem returned_equipment_costs_nothing (v r : NatCents) : freeExitOwed false v r = 0 := rfl

/-- FINDING: two rules on the cost of leaving stand side by side. D.L. 7/2007 gives every user on standard terms the right to leave at any
    time and lets the operator charge no more than its real costs; the code, which is later, says that a user who has the right to leave before
    the end owes nothing but the equipment he keeps. The code repeals nothing here: it keeps the other act in force, and does not say which rule
    prevails or whether its own covers that right too. For a line whose closure costs 30 euros the answers are up to 30 euros, and nothing.
    (Not in question for services without numbers, nor for a large business with a service between machines, which the code's rule leaves out.)
    [DLGS:2003:259 art. 98-septies-decies] «Ove un utente finale abbia il diritto di recedere da un contratto», «prima della scadenza
    contrattuale concordata», «Restano ferme le disposizioni di cui all'art. 1 del decreto legge 31 gennaio 2007 n. 7» -/
theorem two_rules_on_leaving : leavingCharge (euros 50) (euros 30) true = some (euros 30) ∧ freeExitOwed false 0 0 = 0 := by decide

/-- Longest notice, in months, for leaving a contract that was extended automatically; `none`: the rule does not reach the service.
    [DLGS:2003:259 art. 98-septies-decies] «dopo la proroga l'utente finale ha il diritto di recedere dal contratto in qualsiasi momento con un
    preavviso di massimo un mese e senza incorrere in alcuna penale ne' costi di disattivazione, eccetto quelli addebitati per la ricezione
    del servizio durante il periodo di preavviso» This paragraph is for every end user, also a large business. -/
def noticeAfterExtension (s : Service) (agreedMonths : Nat) : Option Nat :=
  if s.durationRules then some (min agreedMonths 1) else none

/-- Whether the operator told the user in time of the end of the commitment, of how to leave and of better tariffs. What follows from
    silence the paragraph does not say; for a consumer see `Business.Consumers.mayLeaveRenewed`.
    [DLGS:2003:259 art. 98-septies-decies] «Con almeno due mesi di anticipo rispetto alla proroga automatica del contratto» -/
def extensionNoticeInTime (told extension : Date) : Bool := decide (told.addMonths 2 ≤ extension)

/-- Nature of a change of the conditions. -/
structure Change where
  onlyToTheUsersAdvantage : Bool
  /-- Purely administrative and without any negative effect on the user. -/
  administrativeAndHarmless : Bool
  /-- Imposed directly by the law of the Union or by national law. -/
  imposedByLaw : Bool
  deriving DecidableEq, Repr

/-- Whether new conditions let the user leave without cost.
    [DLGS:2003:259 art. 98-septies-decies] «Gli utenti finali hanno il diritto di recedere dal contratto ovvero di cambiare operatore, senza
    incorrere in alcuna penale ne' costi di disattivazione, al momento dell'avvenuta comunicazione di modifiche delle condizioni
    contrattuali proposte dal fornitore di servizi di comunicazione elettronica accessibili al pubblico diversi dai servizi di comunicazione
    interpersonale indipendenti dal numero, tranne nel caso in cui le modifiche proposte siano esclusivamente a vantaggio dell'utente finale,
    siano di carattere puramente amministrativo e non abbiano alcun effetto negativo sull'utente finale o siano imposte direttamente dal
    diritto dell'Unione o nazionale.»
    Reading adopted: three separate exceptions; the other reading is that the first two must be met together.
    Between machines only consumers and small users have the right: [DLGS:2003:259 art. 98-septies-decies] «beneficiano solo gli utenti finali
    che sono consumatori, microimprese, piccole imprese o organizzazioni senza scopo di lucro». -/
def Change.opensExit (c : Change) (u : User) (s : Service) : Bool :=
  let reached := match s with
    | .numberIndependent => false
    | .machineToMachine => u != .business
    | .internetAccess | .telephone => true
  reached && !(c.onlyToTheUsersAdvantage || c.administrativeAndHarmless || c.imposedByLaw)

/-- First day on which announced conditions may apply, and last day for leaving because of them.
    [DLGS:2003:259 art. 98-septies-decies] «con preavviso non inferiore a trenta giorni»
    [DLGS:2003:259 art. 98-septies-decies] «Il diritto di recedere dal contratto puo' essere esercitato entro sessanta giorni dall'avvenuta
    comunicazione di modifica delle condizioni contrattuali.» -/
def changeWindow (told : Date) : Date × Date := (told.addDays 30, plainExpiry told (.days 60))

/-- The new price may already apply for a month when the right to leave ends. -/
theorem exit_outlasts_the_start : changeWindow ⟨2026, 3, 2⟩ = (⟨2026, 4, 1⟩, ⟨2026, 5, 1⟩) := by decide

/-- Whether new conditions bind a user who stays silent. `inCommitment`: the greatest period of commitment (24 months) is not over;
    `partOfTheInformation`: the change is of something that the operator had to state before the contract (price, duration, …). `none`: the
    articles do not settle it. For a consumer, or a small user who did not waive this; not for services between machines.
    [DLGS:2003:259 art. 98-quaterdecies] «Le informazioni di cui ai commi 1 e 4 diventano parte integrante del contratto e non sono modificate
    prima della scadenza del termine di cui all'articolo 98-septies decies comma 1, se non con l'accordo esplicito delle parti
    contrattuali.»
    Art. 98-septies decies, paragraph 5, on the other hand, gives the user who does not accept new conditions the right to leave, and says
    nothing of one who is silent. -/
def silentUserBound (inCommitment partOfTheInformation : Bool) : Option Bool :=
  if inCommitment && partOfTheInformation then some false else none

/-- Whether poor performance lets a consumer end the contract at no cost; `none`: for internet access and services without numbers this
    paragraph does not apply, and the text at hand has no other. `gap`: significant, and continuous or frequently recurring.
    [DLGS:2003:259 art. 98-septies-decies] «In caso di discrepanza significativa, continuativa o frequentemente ricorrente tra la prestazione
    effettiva di un servizio di comunicazione elettronica, diverso da un servizio di accesso a internet o da un servizio di comunicazione
    interpersonale indipendente dal numero, e la prestazione indicata nel contratto il consumatore ha il diritto di risolvere il contratto
    senza incorrere in alcun costo, fatto salvo il diritto agli indennizzi» -/
def endsForPoorPerformance (s : Service) (u : User) (gap : Finding) : Option Bool :=
  match s, u with
  | .internetAccess, _ | .numberIndependent, _ => none
  | _, .consumer => gap.decide true false
  | _, _ => none

/-- In a bundle with internet access or a telephone service, the right of a consumer to end one element for lack of conformity or of supply is a
    right to end all. Small users do not have it: paragraph 4 extends only paragraphs 1 and 3 to them.
    [DLGS:2003:259 art. 98-undevicies] «Se il consumatore ha il diritto di risolvere qualsiasi elemento del pacchetto di cui al comma 1 prima
    della scadenza contrattuale concordata per ragioni di mancata conformita' al contratto o di mancata fornitura, ha il diritto di risolvere
    il contratto in relazione a tutti gli elementi del pacchetto.» -/
def mayEndWholeBundle (withInternetOrTelephone mayEndOneElement : Bool) : Option Bool :=
  if withInternetOrTelephone then some mayEndOneElement else none

/-! ### Conclusion, prepaid credit, bills -/

/-- Whether the consumer is bound, as far as the summary of the contract goes; `none`: it was neither given before nor was it impossible to
    do so, for which the article names no consequence.
    [DLGS:2003:259 art. 98-quaterdecies] «la sintesi contrattuale gratuitamente ai consumatori, prima della stipula del contratto, anche nel
    caso di contratti a distanza. Qualora sia impossibile in quel momento, per ragioni tecniche oggettive, fornire la sintesi contrattuale,
    essa e' fornita in seguito senza indebito ritardo; il contratto diventa effettivo quando il consumatore ha confermato il proprio accordo
    in seguito alla ricezione della sintesi contrattuale.» -/
def boundAfterSummary (givenBefore impossibleBefore confirmedAfterReceipt : Bool) : Option Bool :=
  if givenBefore then some true else if impossibleBefore then some confirmedAfterReceipt else none

inductive PrepaidClause where
  /-- A fixed cost or contribution for topping up, beyond the price of the traffic. -/
  | topUpCharge
  /-- A last day for using the traffic or service bought. `favourablePromotion`: the time limit of a promotion at better prices. -/
  | creditExpires (favourablePromotion : Bool)
  deriving DecidableEq, Repr

/-- Whether the clause stands; the rest of the contract does in any case.
    [DL:2007:7 art. 1] «l'applicazione di costi fissi e di contributi per la ricarica di carte prepagate, anche via bancomat o in forma
    telematica, aggiuntivi rispetto al costo del traffico telefonico o del servizio richiesto. E' altresi' vietata la previsione di termini
    temporali massimi di utilizzo del traffico o del servizio acquistato. Ogni eventuale clausola difforme e' nulla e non comporta la nullita'
    del contratto, fatti salvi i vincoli di durata di eventuali offerte promozionali comportanti prezzi piu' favorevoli per il
    consumatore.» -/
def PrepaidClause.stands : PrepaidClause → Bool
  | .topUpCharge => false
  | .creditExpires favourablePromotion => favourablePromotion

/-- How often offers are renewed and services billed. -/
inductive Cadence where
  | months (n : Nat)
  | otherDays (n : Nat)
  deriving DecidableEq, Repr

/-- Whether the cadence is allowed. `shortPromotion`: a temporary promotion of less than a month that cannot be renewed.
    [DL:2007:7 art. 1] «prevedono la cadenza di rinnovo delle offerte e della fatturazione dei servizi, ad esclusione di quelli promozionali a
    carattere temporaneo di durata inferiore a un mese e non rinnovabile, su base mensile o di multipli del mese» -/
def Cadence.allowed (c : Cadence) (shortPromotion : Bool) : Bool :=
  shortPromotion || match c with
    | .months n => decide (0 < n)
    | .otherDays _ => false

/-- Bills every 28 days, thirteen in a year, are not allowed. -/
theorem four_weeks_not_allowed : Cadence.allowed (.otherDays 28) false = false ∧ Cadence.allowed (.months 2) false = true := by decide

/-- Indemnity of a user billed at another cadence. `daysLate`: days after the end of the term set by the authority.
    [DL:2007:7 art. 1] «si applica un indennizzo forfetario pari ad euro 50, in favore di ciascun utente interessato dalla illegittima
    fatturazione, maggiorato di euro 1 per ogni giorno successivo alla scadenza del termine assegnato dall'Autorita'» -/
def cadenceIndemnity (daysLate : Nat) : NatCents := euros (50 + daysLate)

/-- Last day before the price of an electronic communication service is barred by limitation. `due`: the day from which the period runs, which
    the article does not name.
    [DL:2007:7 art. 1] «Nei contratti di cui al comma 1-bis, il diritto al corrispettivo si prescrive in due anni.» -/
def billBarredAfter (due : Date) : Date := civilExpiry due (.years 2)

/-- Whether a consumer may hold back payment of an adjustment bill for more than two years.
    [DL:2007:7 art. 1] «qualora l'Autorita' garante della concorrenza e del mercato abbia aperto un procedimento», «l'utente che ha presentato un
    reclamo riguardante il conguaglio», «ha diritto alla sospensione del pagamento finche' non sia stata verificata la legittimita' della
    condotta dell'operatore» -/
def paymentSuspended (periodOverTwoYears proceedingOpen complaintFiled verified : Bool) : Bool :=
  periodOverTwoYears && proceedingOpen && complaintFiled && !verified

/-- Whether a subscription service, of the operator or of others, may be activated and charged.
    [DL:2007:7 art. 1] «e' fatto divieto agli operatori di telefonia e di comunicazioni elettroniche di attivare, senza il previo consenso
    espresso e documentato del consumatore o dell'utente, servizi in abbonamento da parte degli stessi operatori o di terzi»
    For what a consumer owes for a supply never asked for see `Business.Consumers.owedForSupply`. -/
def subscriptionAllowed (priorExpressConsent documented : Bool) : Bool := priorExpressConsent && documented

/-- Whether different general conditions for users are allowed.
    [DLGS:2003:259 art. 98-duodecies] «differenti per ragioni connesse alla cittadinanza, al luogo di residenza o al luogo di stabilimento
    dell'utente finale, a meno che tale differenza di trattamento sia oggettivamente giustificata»
    [DLGS:2003:259 art. 98-duodecies] «che risultino differenti in ragione del fornitore di rete o servizio di comunicazione elettronica di
    provenienza»: the second kind is forbidden for offers built on the data of number portability; no justification is named. -/
def differentConditionsAllowed (byCitizenshipOrPlace byFormerOperatorFromPortabilityData : Bool) (justified : Finding) : Option Bool :=
  if byFormerOperatorFromPortabilityData then some false
  else if byCitizenshipOrPlace then justified.decide true false else some true

/-! ### Changing operator and keeping the number -/

/-- Longest interruption, in working days, and last day to ask for the number after the end of the contract.
    [DLGS:2003:259 art. 98-duodevicies] «l'interruzione del servizio durante le operazioni di passaggio di fornitore e trasferimento dei numeri
    non puo' superare un giorno lavorativo»
    [DLGS:2003:259 art. 98-duodevicies] «per almeno un mese dalla data della risoluzione, a meno che non rinunci a tale diritto»
    Direct charges for the number: «non siano applicati oneri diretti agli utenti finali». -/
def interruptionLimit : Nat := 1
def numberKeptUntil (ended : Date) (renounced : Bool) : Option Date := if renounced then none else some (plainExpiry ended (.months 1))

/-- Whether the old contract still runs: not after the transfer is complete, without any notice.
    [DLGS:2003:259 art. 98-duodevicies] «I contratti degli utenti finali con il fornitore cedente sono risolti automaticamente al termine delle
    operazioni di trasferimento.»
    A transfer needs the user: «senza il consenso esplicito di questi ultimi» none may take place. -/
def oldContractRuns (transferComplete : Bool) : Bool := !transferComplete

/-- Credit paid back, at his request, to a consumer with a prepaid service who leaves.
    [DLGS:2003:259 art. 98-duodevicies] «Il rimborso puo' essere soggetto a una trattenuta solo se indicato nel contratto. L'eventuale
    trattenuta e' proporzionata e commisurata ai costi effettivi sostenuti dal fornitore cedente nell'erogazione del rimborso.» -/
def creditRefund (credit deduction cost : NatCents) (deductionInContract : Bool) : NatCents :=
  if deductionInContract then credit - min deduction cost else credit

theorem refund_at_least_credit_minus_cost (credit d c : NatCents) (b : Bool) : credit - c ≤ creditRefund credit d c b := by
  unfold creditRefund
  dsimp only [NatCents] at *
  split <;> omega

/-- Months for which a person convicted of impersonation, committed to sign a mobile contract, cannot contract with operators: from and to.
    [DLGS:2003:259 art. 98-undetricies] «La condanna per il delitto di cui all'articolo 494 del codice penale», «comporta l'incapacita' di
    contrattare con gli operatori per un periodo da sei mesi a due anni» -/
def contractBanMonths : Nat × Nat := (6, 24)

/-! ## Electricity -/

inductive Customer where
  /-- *Cliente civile*, a household. -/
  | household
  /-- A business: employees, turnover and balance sheet total of the year. -/
  | business (employees : Nat) (turnover balance : NatCents)
  deriving DecidableEq, Repr

/-- Whether the supply contract is valid although the customer pleads the breach of the rule on the summary; the supplier can never plead it.
    [DLGS:2021:210 art. 5] «Il cliente finale ha diritto a ricevere, prima della conclusione o della proroga del contratto, un documento
    informativo recante una sintesi»
    [DLGS:2021:210 art. 5] «Le eventuali condizioni che importano limitazioni dei diritti del cliente finale, fatta eccezione per i diritti di
    cui al comma 3, sono debitamente evidenziate all'interno del documento informativo. La violazione del presente comma, ad opera del
    fornitore, e' causa di nullita' del contratto di fornitura. La nullita' opera soltanto in favore del cliente finale e puo' essere rilevata
    anche d'ufficio dal giudice.» -/
def supplyContractStands (summaryBefore limitsHighlighted forTheCustomer : Bool) : Bool :=
  !forTheCustomer || (summaryBefore && limitsHighlighted)

/-- Whether the supplier may change the conditions of the contract by itself, or end it before its term, to the customer's disadvantage;
    `none`: outside contracts for a fixed time at a fixed price the article only gives the customer notice and the right to leave.
    [DLGS:2021:210 art. 5] «I clienti finali controparti di contratti di fornitura di energia elettrica a tempo determinato e a prezzo fisso
    hanno diritto:», «a che i fornitori non modifichino unilateralmente in maniera sfavorevole per i clienti le condizioni contrattuali
    economiche e di durata ne' risolvano i contratti prima della scadenza» -/
def supplierMayWorsen (fixedTermFixedPrice : Bool) : Option Bool := if fixedTermFixedPrice then some false else none

/-- First day on which a new price may apply. `automatic`: it follows from an index or automatic adjustment that the supplier does not
    determine; then no notice is due.
    [DLGS:2021:210 art. 5] «con un preavviso di almeno due settimane ovvero di almeno un mese, qualora si tratti di clienti civili, rispetto alla
    data di applicazione del medesimo adeguamento. Sono escluse dall'obbligo di comunicazione di cui al presente comma, le variazioni dei
    corrispettivi che derivano da indicizzazione o adeguamento automatico degli stessi non determinati dal fornitore.» -/
def newPriceFrom (c : Customer) (told : Date) (automatic : Bool) : Date :=
  if automatic then told else match c with
    | .household => told.addMonths 1
    | .business .. => told.addDays 14

theorem household_told_earlier :
    newPriceFrom .household ⟨2026, 3, 2⟩ false = ⟨2026, 4, 2⟩ ∧
    newPriceFrom (.business 3 0 0) ⟨2026, 3, 2⟩ false = ⟨2026, 3, 16⟩ := by decide

/-- Whether the term that the supplier leaves the customer for withdrawing after such a notice is long enough. Which days are working days
    the article does not say.
    [DLGS:2021:210 art. 5] «entro il termine indicato dal fornitore, comunque non inferiore a dieci giorni lavorativi, decorrente dal
    ricevimento della comunicazione»
    Registered letter or e-mail is enough: «mediante posta elettronica, anche ordinaria». -/
def withdrawalTermLongEnough (workingDays : Nat) : Bool := decide (10 ≤ workingDays)

/-- Whether the customer leaves without any charge as a small one.
    [DLGS:2021:210 art. 7] «l'esercizio del diritto di recesso da parte dei clienti civili e delle imprese che occupano meno di cinquanta
    dipendenti, a tempo indeterminato e a termine, e che realizzano un fatturato ovvero un totale di bilancio non superiore a dieci milioni
    di euro non e' soggetto ad alcun onere»
    Reading adopted: one of the two amounts within the limit is enough. -/
def Customer.small : Customer → Bool
  | .household => true
  | .business employees turnover balance =>
    decide (employees < 50) && (decide (turnover ≤ euros 10000000) || decide (balance ≤ euros 10000000))

/-- A charge agreed for leaving early. -/
structure ExitFee where
  amount : NatCents
  fixedTermFixedPrice : Bool
  /-- Stated expressly, clearly and understandably in the summary before the contract. -/
  inSummary : Bool
  /-- Stated in the same way in the contract. -/
  inContract : Bool
  /-- Specifically approved and signed by the customer. -/
  approved : Bool
  /-- Direct economic loss that the supplier proves. -/
  provedLoss : NatCents
  /-- The sum is proportionate, as a court assesses. -/
  proportionate : Finding
  deriving DecidableEq, Repr

/-- What the customer pays for leaving; `none`: whether the sum is proportionate is open, or it is not and the article does not
    say what is owed instead; also a larger customer in another kind of contract, on whom the article is silent.
    [DLGS:2021:210 art. 7] «Fatta eccezione per l'ipotesi prevista dal comma 5»
    [DLGS:2021:210 art. 7] «in caso di recesso anticipato da un contratto di fornitura a tempo determinato e a prezzo fisso, a condizione che tale
    onere sia stato indicato, in maniera espressa, chiara e agevolmente comprensibile, tanto nel documento informativo comunicato prima della
    stipula del contratto quanto nel contratto stesso e sia stato specificamente approvato e sottoscritto dal cliente. La somma richiesta deve
    in ogni caso essere proporzionata e non puo' eccedere la perdita economica direttamente subita dal fornitore»
    [DLGS:2021:210 art. 7] «L'onere di provare l'esistenza e l'entita' di tale perdita economica diretta grava sul fornitore.» -/
def ExitFee.owed (f : ExitFee) (c : Customer) : Option NatCents :=
  if f.fixedTermFixedPrice then
    if f.inSummary && f.inContract && f.approved && decide (0 < min f.amount f.provedLoss) then
      if f.proportionate = .established then some (min f.amount f.provedLoss) else none
    else some 0
  else if c.small then some 0 else none

/-- Without proof of a loss nothing is owed, whatever was signed. -/
theorem no_proof_no_fee (f : ExitFee) (c : Customer) (hf : f.fixedTermFixedPrice = true) (h : f.provedLoss = 0) :
    f.owed c = some 0 := by
  simp [ExitFee.owed, hf, h]

/-- A household leaves a contract at a variable price for nothing, whatever fee it signed. -/
theorem variable_price_no_fee (f : ExitFee) (h : f.fixedTermFixedPrice = false) : f.owed .household = some 0 := by
  simp [ExitFee.owed, h, Customer.small]

/-- Last day for the change of supplier, and for the final bill after it.
    [DLGS:2021:210 art. 7] «entro un termine massimo di tre settimane dalla data di ricevimento della richiesta»
    [DLGS:2021:210 art. 5] «entro sei settimane dall'effettuato cambio di fornitore»
    The regulator had to bring the change down to 24 hours by 2026: [DLGS:2021:210 art. 7] «entro il 2026»;
    its acts are not in the sources. -/
def supplierChangedBy (asked : Date) : Date := plainExpiry asked (.days 21)
def finalBillBy (changed : Date) : Date := plainExpiry changed (.days 42)

/-- First day on which a supplier of last resort may stop: the customer has the time he needs to choose another, and at least six months.
    [DLGS:2021:210 art. 5-bis] «garantiscono loro la continuita' del servizio medesimo per il periodo necessario alla scelta di un nuovo
    fornitore e per almeno sei mesi»; such a customer has the rights of any other. -/
def lastResortUntil (begun : Date) : Date := begun.addMonths 6

/-- Greatest difference of price for a means of payment. [DLGS:2021:210 art. 5] «non possono superare i costi diretti a carico del beneficiario
    legati all'uso di un determinato metodo di pagamento» -/
def paymentSurcharge (asked directCost : NatCents) : NatCents := min asked directCost

/-- First day on which a household may be cut off, as far as the information on the alternatives goes.
    [DLGS:2021:210 art. 5] «con sufficiente anticipo rispetto alla data prevista per l'interruzione della fornitura, comunque non inferiore a un
    mese» The article does not say what follows if the information was not given. Vulnerable customers and those in energy poverty have a
    protection of their own, left to the regulator: [DLGS:2021:210 art. 5] «L'ARERA assicura la tutela dal rischio di interruzione della
    fornitura». -/
def disconnectionFrom (informed : Date) : Date := informed.addMonths 1

/-- Contracts that a customer may demand from a supplier: for at least a year at a fixed price, or at a dynamic price.
    [DLGS:2021:210 art. 5] «un contratto di fornitura di energia elettrica a tempo determinato e a prezzo fisso della durata di almeno un anno
    con almeno un fornitore e con qualsiasi fornitore che abbia piu' di 200.000 clienti finali»
    [DLGS:2021:210 art. 5] «Fermo restando quanto previsto all'articolo 1, commi 62 e 63, della legge 4 agosto 2017, n. 124»
    [DLGS:2021:210 art. 8] «I clienti finali che dispongono di un contatore intelligente hanno diritto a concludere, su loro espressa richiesta,
    un contratto con prezzo dinamico dell'energia elettrica con ciascun fornitore che abbia piu' di 200.000 clienti finali.» -/
def mustOffer (customersOfSupplier : Nat) (dynamicPrice smartMeter : Bool) : Bool :=
  decide (200000 < customersOfSupplier) && (!dynamicPrice || smartMeter)

/-- Whether a contract may be turned into one at a dynamic price.
    [DLGS:2021:210 art. 8] «Il cliente finale deve esprimere il proprio consenso espresso e specifico alla conversione del proprio contratto di
    fornitura con prezzo dinamico.» -/
def conversionToDynamicPrice (expressSpecificConsent : Bool) : Bool := expressSpecificConsent

/-- Longest time for a smart meter asked for and paid by the customer. [DLGS:2021:210 art. 9] «entro un termine ragionevole dalla richiesta,
    comunque non superiore a quattro mesi» -/
def smartMeterBy (asked : Date) : Date := plainExpiry asked (.months 4)

/-- Bills cost nothing. [DLGS:2021:210 art. 6] «I clienti finali ricevono le bollette e le informazioni di cui al comma 1 in maniera
    gratuita.» -/
def billCharge (_asked : NatCents) : NatCents := 0

/-- Facts that make a household a vulnerable customer. -/
structure Household where
  /-- Age of the customer in whole years. -/
  age : Nat
  poor : Bool
  /-- Somebody there needs electric medical equipment to stay alive. -/
  lifeSupport : Bool
  /-- The customer is a person with a disability under art. 3 of L. 104/1992. -/
  disability : Bool
  minorIslandNotConnected : Bool
  emergencyHousing : Bool
  deriving DecidableEq, Repr

/-- Whether the household is a vulnerable customer. Such customers have a right to a service of their own, at a price that reflects the wholesale
    cost, from the day on which the regulator lets it begin. On islands that are not connected and have a small electricity company of their own,
    that company supplies them instead, once the Commission of the Union has authorized it: [DLGS:2021:210 art. 11] «sono forniti dalle stesse
    imprese alle specifiche condizioni tariffarie stabilite dall'ARERA».
    Reading adopted: older than 75 is from the 76th birthday; the other reading is from the day after the 75th.
    [DLGS:2021:210 art. 11] «che si trovano in condizioni economicamente svantaggiate o che versano in gravi condizioni di salute», «le cui utenze
    sono ubicate nelle isole minori non interconnesse», «le cui utenze sono ubicate in strutture abitative di emergenza a seguito di eventi
    calamitosi», «di eta' superiore ai 75 anni»
    [DLGS:2021:210 art. 11] «hanno diritto a essere riforniti di energia elettrica, nell'ambito del servizio di vulnerabilita'» -/
def Household.vulnerable (h : Household) : Bool :=
  decide (75 < h.age) || h.poor || h.lifeSupport || h.disability || h.minorIslandNotConnected || h.emergencyHousing

/-- At 75 age alone is not enough. -/
theorem age_threshold (a : Nat) : Household.vulnerable ⟨a, false, false, false, false, false⟩ = true ↔ 75 < a := by
  simp [Household.vulnerable]

end ItalianLaw.Business.Utilities
