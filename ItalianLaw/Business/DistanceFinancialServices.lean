import ItalianLaw.Business.Consumers

/-!
# Financial services sold to consumers at a distance

Conduct of banks, investment firms, insurers and pension providers who conclude contracts with consumers by website, app, letter or
telephone: information, telephone calls, reminder, explanations, design of online interfaces, function for withdrawal, refunds, penalties
and nullity. *Codice del consumo* (D.Lgs. 206/2005), artt. 54-bis and 59-bis–59-terdecies.

    COVERS DLGS:2005:206 54-bis, 59-bis, 59-ter, 59-quater, 59-quinquies, 59-sexies, 59-septies, 59-octies, 59-novies, 59-decies
    COVERS DLGS:2005:206 59-undecies, 59-duodecies, 59-terdecies
    LEFT OUT DLGS:2005:206 59-ter: definition of online interface by reference to a regulation of the Union
    LEFT OUT DLGS:2005:206 59-octies: services without withdrawal and last day are in Consumers.lean; here suspension, accessory contracts
    LEFT OUT DLGS:2005:206 59-novies: the greatest sum the consumer owes is in Consumers.lean; here refunds and demands for payment
    LEFT OUT DLGS:2005:206 59-duodecies: orders of the authorities to stop a practice; only the higher fine for disobeying is modelled
    LEFT OUT DLGS:2005:206 59-bis: artt. 46, 49-bis, 62, 64, 65, 66-ter, 66-quater, 66-quinquies, 67, also in force here; see Consumers.lean
    LEFT OUT DLGS:2025:209 1: it inserted the articles modelled here; only the repeal of the old section is quoted
    LEFT OUT DLGS:1993:385 126-quater: only paragraph 2, on the information that is not due for payment services
    LEFT OUT DLGS:2005:206 51: only the first two sentences of paragraph 6, which alone apply to financial services

Contracts made before 19 June 2026. The old rules, section IV-bis (artt. 67-bis to 67-viciesbis) of the same code, are repealed from that day:
[DLGS:2025:209 art. 1] «e' abrogata la sezione IV-bis», «a decorrere dal 19 giugno 2026», and the new ones hold for contracts made after it
(`rulesApply`). The old wording is not among the texts used here and no module holds it. For an earlier contract, or a procedure dated
before, use the text of artt. 67-bis to 67-viciesbis in force on that day, and no definition of this module, nor `financialWithdrawalEnd`,
`financialWithdrawalExcluded`, `owedForFinancialService` or `financialRefundDue` of `Consumers`. `CommercialPractices` does not depend on
that day.

For consumer credit the banking act has its own right of withdrawal (`ConsumerCredit`, art. 125-ter). For insurance see also
`InsuranceDistribution` (art. 121 of the insurance
code) and `InsuranceContracts.distanceWithdrawal`.
-/

namespace ItalianLaw.Business.DistanceFinancialServices

open ItalianLaw.Core

/-- What is due and was not given. -/
def missing {α : Type} [DecidableEq α] (due told : List α) : List α := due.filter fun x => decide (x ∉ told)

theorem missing_nil_iff {α : Type} [DecidableEq α] (due told : List α) :
    missing due told = [] ↔ ∀ x ∈ due, x ∈ told := by simp [missing]

/-- Several duties at once: one breach is enough, and otherwise one open question leaves the whole open. -/
def allMet (xs : List (Option Bool)) : Option Bool :=
  if some false ∈ xs then some false else if none ∈ xs then none else some true

/-- An assessment as an answer; `none` while nobody has made it. -/
def met (f : Finding) : Option Bool := f.decide true false

/-! ## From when, and to which operations -/

/-- Whether these rules govern a contract made on that day. For the day itself the two halves of the sentence do not agree: `none`.
    [DLGS:2005:206 art. 59-bis] «Le modifiche apportate dal presente decreto si applicano a decorrere dal 19 giugno 2026 e ai contratti
    conclusi successivamente a tale data» -/
def rulesApply (concluded : Date) : Option Bool :=
  if concluded = (⟨2026, 6, 19⟩ : Date) then none else some (decide ((⟨2026, 6, 19⟩ : Date) < concluded))

/-- Place of an operation in the dealings between the same parties. -/
inductive Operation where
  /-- First agreement on a service, such as the opening of an account; also a contract that stands alone. -/
  | initialAgreement
  /-- Operation carried out under such an agreement. -/
  | underAgreement
  /-- Without such an agreement: first operation of a kind. -/
  | firstOfSeries
  /-- Without such an agreement: a later one of the same kind; days of the one before and of this one. -/
  | laterInSeries (previous current : Date)
  deriving DecidableEq, Repr

inductive Rule where
  /-- Artt. 59-quater, 59-quinquies, 59-septies and 59-decies. -/
  | informationAndExplanations
  /-- Price of calls to the trader, art. 64. -/
  | callCharges
  /-- The rest, withdrawal included. -/
  | others
  deriving DecidableEq, Repr

/-- Whether the rule has to be followed for that operation.
    [DLGS:2005:206 art. 59-bis] «Fatto salvo l'articolo 64», «le disposizioni di cui al comma 1 si applicano esclusivamente all'accordo
    iniziale», «Se non vi e' accordo iniziale di servizio, ma le operazioni successive o distinte della stessa natura scaglionate nel tempo
    sono eseguite tra le stesse parti contrattuali, gli articoli 59-quater, 59-quinquies, 59-septies e 59-decies si applicano unicamente
    alla prima operazione», «se nessuna operazione della stessa natura e' eseguita per piu' di un anno, l'operazione successiva e'
    considerata come la prima di una nuova serie di operazioni» -/
def Rule.due (r : Rule) (o : Operation) : Bool :=
  match r, o with
  | .callCharges, _ => true
  | _, .initialAgreement | _, .firstOfSeries => true
  | _, .underAgreement => false
  | .informationAndExplanations, .laterInSeries previous current => decide (previous.addYears 1 < current)
  | .others, .laterInSeries _ _ => true

/-- A second transfer after exactly a year needs no new information, one day later it does; the right to withdraw is the same for both. -/
theorem year_between_operations :
    Rule.due .informationAndExplanations (.laterInSeries ⟨2026, 7, 1⟩ ⟨2027, 7, 1⟩) = false ∧
    Rule.due .informationAndExplanations (.laterInSeries ⟨2026, 7, 1⟩ ⟨2027, 7, 2⟩) = true ∧
    Rule.due .others (.laterInSeries ⟨2026, 7, 1⟩ ⟨2027, 7, 1⟩) = true := by decide

/-- Whether a clause that chooses a foreign law takes away the protection of these rules. The special rules on banks, finance, insurance,
    payments and pensions stay beside them: [DLGS:2005:206 art. 59-bis] «Ferme restando le disposizioni che stabiliscono regimi di
    autorizzazione», «sono fatte salve le disposizioni in materia bancaria, finanziaria, assicurativa»
    [DLGS:2005:206 art. 59-bis] «Ove le parti abbiano scelto di applicare al contratto una legislazione diversa da quella italiana, al
    consumatore devono comunque essere riconosciute le condizioni di tutela previste dalla presente sezione.» -/
def foreignLawRemovesProtection (_foreignLawChosen : Bool) : Bool := false

/-! ## Information before the contract -/

/-- The information of art. 59-quater(1), in its order: letters a) to z), aa), bb). -/
inductive Info where
  | identity | address | complaints | register | supervisor | mainFeatures | totalPrice | latePayment | personalisedPrice | riskWarning
  | otherTaxesAndCosts | validityOfInformation | paymentAndPerformance | communicationCosts | environmentalAims | withdrawalRight
  | leastDuration | earlyTermination | howToWithdraw | lawAndCourt | languages | outOfCourt | guaranteeFunds
  deriving DecidableEq, Repr

def allInfo : List Info :=
  [.identity, .address, .complaints, .register, .supervisor, .mainFeatures, .totalPrice, .latePayment, .personalisedPrice, .riskWarning,
   .otherTaxesAndCosts, .validityOfInformation, .paymentAndPerformance, .communicationCosts, .environmentalAims, .withdrawalRight,
   .leastDuration, .earlyTermination, .howToWithdraw, .lawAndCourt, .languages, .outOfCourt, .guaranteeFunds]

/-- Points on which there is something to tell only in some cases.
    [DLGS:2005:206 art. 59-quater] «d) se il professionista e' iscritto in un registro commerciale», «e) se l'attivita' del professionista
    e' soggetta ad autorizzazione», «h) se applicabile, le informazioni sulle conseguenze dei ritardi nei pagamenti o dei mancati
    pagamenti; i) se applicabile, il fatto che il prezzo e' stato personalizzato sulla base di un processo decisionale automatizzato; l) se
    applicabile, un avviso», «n) qualsiasi limite del periodo durante il quale sono valide le informazioni», «se addebitato», «q) se
    fattori ambientali o sociali sono integrati nella strategia di investimento», «in caso di prestazione permanente o periodica di servizi
    finanziari», «t) eventuali diritti delle parti», «u) istruzioni pratiche e procedure per l'esercizio del diritto di recesso», «v)
    qualsiasi clausola contrattuale che stabilisce la legislazione applicabile», «aa) se applicabile», «bb) l'esistenza di fondi di
    garanzia» -/
def Info.onlyIfRelevant : Info → Bool
  | .register | .supervisor | .latePayment | .personalisedPrice | .riskWarning | .validityOfInformation | .communicationCosts
  | .environmentalAims | .leastDuration | .earlyTermination | .howToWithdraw | .lawAndCourt | .outOfCourt | .guaranteeFunds => true
  | _ => false

/-- Information due in a case; `relevant`: the points of `onlyIfRelevant` on which there is something to tell. Always due are, among
    others, the right to withdraw or its absence and whether other taxes or costs exist.
    [DLGS:2005:206 art. 59-quater] «in tempo utile prima che il consumatore sia vincolato da un contratto a distanza o da una
    corrispondente offerta, il professionista fornisce al consumatore le seguenti informazioni, in maniera chiara e comprensibile», «a)
    l'identita' e l'attivita' principale del professionista», «f) una descrizione delle principali caratteristiche del servizio
    finanziario; g) il prezzo totale», «o, se non e' possibile indicare il prezzo esatto, la base di calcolo del prezzo», «m) l'indicazione
    dell'eventuale esistenza di altre imposte e/o di costi», «r) l'esistenza o la mancanza del diritto di recesso» -/
def infoDue (relevant : List Info) : List Info := allInfo.filter fun i => !i.onlyIfRelevant || decide (i ∈ relevant)

/-- Information of this list due for a payment service; what the Bank of Italy asks for instead is not modelled.
    [DLGS:1993:385 art. 126-quater] «Non si applica l'articolo 59-quater, comma 1, lettere a), b), d), e), f), g), s), t), v), z) e aa), del
    codice del consumo» -/
def infoDueForPayments (relevant : List Info) : List Info :=
  (infoDue relevant).filter fun i => decide (i ∉ ([.identity, .address, .register, .supervisor, .mainFeatures, .totalPrice, .leastDuration,
    .earlyTermination, .lawAndCourt, .languages, .outOfCourt] : List Info))

/-- Of the points due in every contract those on complaints, other costs, payment and withdrawal remain for a payment service. -/
theorem payments_always_due :
    infoDueForPayments [] = [.complaints, .otherTaxesAndCosts, .paymentAndPerformance, .withdrawalRight] := by decide

/-- Points that may be neither pushed to a lower layer of the screen nor put off in a telephone call.
    [DLGS:2005:206 art. 59-quater] «Fatta eccezione per le informazioni di cui al comma 1, lettere a), f), g), m) e r), il professionista
    puo' stratificare le informazioni fornite per via elettronica.» -/
def core : List Info := [.identity, .mainFeatures, .totalPrice, .otherTaxesAndCosts, .withdrawalRight]

/-- The core points are due in every contract. -/
theorem core_always_due (relevant : List Info) : ∀ i ∈ core, i ∈ infoDue relevant := by
  intro i hi
  have : i ∈ allInfo ∧ i.onlyIfRelevant = false := by revert hi; revert i; decide
  simp [infoDue, this.1, this.2]

/-- What this code asks for when an act of the Union on that service has rules on information of its own. `actOnWithdrawal`: those rules
    cover the right of withdrawal; `otherwise`: that act says that the code applies all the same. Stricter rules of the sector are always
    added; they are not modelled.
    [DLGS:2005:206 art. 59-septies] «sono applicabili le disposizioni piu' rigorose previste dalla normativa di settore», «si applicano
    soltanto le norme di tale atto dell'Unione europea, indipendentemente dal livello di dettaglio di tali norme, salvo che sia
    diversamente disposto in tale atto dell'Unione europea. Se tale atto dell'Unione europea diverso dalla citata direttiva non contiene
    norme sulle informazioni relative al diritto di recesso, il professionista informa il consumatore dell'esistenza o della mancanza di
    tale diritto» -/
def infoDueBesideUnionAct (relevant : List Info) (actHasRules actOnWithdrawal otherwise : Bool) : List Info :=
  if !actHasRules || otherwise then infoDue relevant else if actOnWithdrawal then [] else [.withdrawalRight]

/-- How the information was given, except in a telephone call. The trader must prove all of it:
    [DLGS:2005:206 art. 59-sexies] «incombe sul professionista»; an input that he cannot prove is `false`. -/
structure Presentation where
  /-- In good time before the consumer is bound. -/
  inGoodTime : Finding
  clearAndLegible : Finding
  durableMedium : Bool
  /-- Points put on a lower layer. -/
  lowerLayer : List Info
  /-- All of it can be seen, saved and printed as one document. -/
  oneDocument : Bool
  /-- All of it was shown before the contract. -/
  allShown : Bool
  /-- A consumer with a disability asked for an accessible format; and got it. -/
  accessibleAsked : Bool
  accessibleGiven : Bool

/-- [DLGS:2005:206 art. 59-quater] «su un supporto durevole e sono di facile lettura. Su richiesta, le informazioni di cui al comma 1 sono
    fornite ai consumatori con disabilita', compresi quelli con disabilita' visive, in un formato adeguato e accessibile», «e' sempre
    possibile visualizzare, salvare e stampare le informazioni di cui al comma 1 come un unico documento», «siano presentate tutte le
    informazioni precontrattuali di cui al comma 1 prima della conclusione del contratto a distanza» -/
def Presentation.ok (p : Presentation) (due told : List Info) : Option Bool :=
  allMet [met p.inGoodTime, met p.clearAndLegible,
    some ((missing due told).isEmpty && p.durableMedium && (!p.accessibleAsked || p.accessibleGiven)),
    some (p.lowerLayer.isEmpty || (p.lowerLayer.all (fun i => decide (i ∉ core)) && p.oneDocument && p.allShown))]

/-- A price that is only shown after a click on a lower layer is a breach, whatever else is done. -/
theorem price_not_in_lower_layer (p : Presentation) (due told : List Info) (h : .totalPrice ∈ p.lowerLayer) :
    p.ok due told = some false := by
  have hb : (p.lowerLayer.isEmpty || (p.lowerLayer.all (fun i => decide (i ∉ core)) && p.oneDocument && p.allShown)) = false := by
    have h1 : p.lowerLayer.isEmpty = false := by cases hl : p.lowerLayer <;> simp_all
    have h2 : p.lowerLayer.all (fun i => decide (i ∉ core)) = false := by
      rw [List.all_eq_false]; exact ⟨_, h, by decide⟩
    rw [h1, h2]; rfl
  simp only [Presentation.ok, hb]
  exact ite_eq_left (by simp)

/-- Whether the reminder of the right to withdraw was sent as ordered. `lessThanOneDay`: the information came less than a day before the
    consumer was bound. Both the first and the seventh day after the contract count. `rightExists`: he may withdraw at all; if not, there
    is no such possibility to remind him of, but the paragraph does not free the trader in words: `none`.
    [DLGS:2005:206 art. 59-quater] «Se le informazioni di cui al comma 1 sono fornite meno di un giorno prima che il consumatore sia
    vincolato dal contratto a distanza, il professionista invia al consumatore un promemoria sulla possibilita' di recedere dal contratto a
    distanza e sulla procedura da seguire per il recesso», «su un supporto durevole, tra uno e sette giorni dopo la conclusione del
    contratto a distanza» -/
def reminderOk (lessThanOneDay rightExists : Bool) (concluded : Date) (reminder : Option Date) (durable : Bool) : Option Bool :=
  if !lessThanOneDay then some true
  else if !rightExists then none
  else match reminder with
    | none => some false
    | some d => some (durable && decide (concluded.addDays 1 ≤ d) && decide (d ≤ concluded.addDays 7))

/-- A reminder in the confirmation of the same day is too early, one after eight days too late. -/
theorem reminder_window :
    reminderOk true true ⟨2026, 7, 1⟩ (some ⟨2026, 7, 1⟩) true = some false ∧
    reminderOk true true ⟨2026, 7, 1⟩ (some ⟨2026, 7, 2⟩) true = some true ∧
    reminderOk true true ⟨2026, 7, 1⟩ (some ⟨2026, 7, 8⟩) true = some true ∧
    reminderOk true true ⟨2026, 7, 1⟩ (some ⟨2026, 7, 9⟩) true = some false := by decide

/-! ## Telephone -/

/-- A sale by voice telephone. -/
structure Call where
  /-- The trader made the call. -/
  byTrader : Bool
  /-- Identity and commercial purpose said unmistakably at the start. -/
  openedClearly : Bool
  /-- The call is or may be recorded; and the consumer was told. -/
  recorded : Bool
  recordingTold : Bool
  /-- The consumer explicitly accepted to hear the core points only. -/
  acceptedShortForm : Bool
  /-- He was told what the other information is and that he can have it. -/
  restAnnounced : Bool
  /-- The rest came on a durable medium immediately after the contract. -/
  restSentAtOnce : Bool

/-- Whether the call follows art. 59-quinquies. `toldBefore`: points given before he was bound. Without the explicit acceptance everything
    is due before (then on a durable medium, see `Presentation.ok`). Of the core points only those due are asked for (`infoDueForPayments`).
    Reading adopted: identity and purpose are declared at the start of calls that the trader makes, and recording is announced in every
    call; the words on any telephone call could also ask for the first in calls by the consumer, or limit the second to calls by
    the trader.
    [DLGS:2005:206 art. 59-quinquies] «l'identita' del professionista e lo scopo commerciale della chiamata avviata dallo stesso
    professionista sono dichiarati in modo inequivocabile all'inizio di qualsiasi chiamata telefonica con il consumatore. Se tale chiamata
    telefonica e' o puo' essere registrata, il professionista ne informa il consumatore.», «In deroga all'articolo 59-quater, comma 1», «se
    il consumatore accetta esplicitamente, il professionista puo' fornire solo le informazioni di cui all'articolo 59-quater, comma 1,
    lettere a), f), g), m) e r)», «informa il consumatore della natura e della disponibilita' delle altre informazioni», «su un supporto
    durevole immediatamente dopo la conclusione del contratto a distanza» -/
def Call.ok (c : Call) (due toldBefore : List Info) : Bool :=
  (!c.byTrader || c.openedClearly) && (!c.recorded || c.recordingTold) &&
    ((missing due toldBefore).isEmpty ||
      (c.acceptedShortForm && (missing (core.filter fun i => decide (i ∈ due)) toldBefore).isEmpty && c.restAnnounced && c.restSentAtOnce))

/-- The short form without the consumer's explicit acceptance is a breach as soon as one point due was left for later. -/
theorem short_form_needs_consent (c : Call) (due told : List Info) (h : c.acceptedShortForm = false) (hm : missing due told ≠ []) :
    c.ok due told = false := by simp [Call.ok, h, hm]

/-- Whether a consumer is bound by an offer made on the telephone. Of art. 51(6) only the first two sentences are taken over, not the
    third, on the receipt of a document with all the terms: `Consumers.boundByTelephone` must not be used for financial services.
    [DLGS:2005:206 art. 59-bis] «51, comma 6, primo e secondo periodo»
    [DLGS:2005:206 art. 51] «il professionista deve confermare l'offerta al consumatore, il quale e' vincolato solo dopo aver firmato
    l'offerta o dopo averla accettata per iscritto», «Dette conferme possono essere effettuate, se il consumatore acconsente, anche su un
    supporto durevole.» -/
def boundByTelephone (offerConfirmed signedOrAcceptedInWriting : Bool) : Bool := offerConfirmed && signedOrAcceptedInWriting

/-- The general rule asks for one step more than the one for financial services. -/
theorem telephone_weaker_than_general :
    boundByTelephone true true = true ∧ Consumers.boundByTelephone true false = false := by decide

/-! ## Explanations and online interfaces -/

/-- Whether explanations were offered as ordered. `unionActDecides`: an act of the Union on that service has its own rules on them; then
    `none`, here and for the human being below. `onEffects`: with the consequences of late or missing payment, if any. How far the
    explanations go is set by the rules of the sector. The trader has to prove all of it.
    [DLGS:2005:206 art. 59-decies] «Prima della conclusione del contratto, i professionisti offrono al consumatore chiarimenti adeguati»,
    «gratuitamente e hanno ad oggetto almeno: a) le informazioni precontrattuali obbligatorie; b) le caratteristiche essenziali del
    contratto proposto, compresi gli eventuali servizi accessori; c) gli effetti specifici che il contratto proposto puo' avere sul
    consumatore», «L'onere della prova relativo all'adempimento degli obblighi relativi ai chiarimenti adeguati», «si applicano soltanto
    le norme di tale atto dell'Unione europea, salvo che sia diversamente disposto in tale atto
    dell'Unione europea» -/
def explanationsOk (unionActDecides offeredBefore free onInformation onFeatures onEffects : Bool) : Option Bool :=
  if unionActDecides then none else some (offeredBefore && free && onInformation && onFeatures && onEffects)

/-- Whether a request for a human being instead of an online tool must be met; after the contract only in justified cases (renewal, serious
    difficulties, need of further explanation of the terms, and the like).
    [DLGS:2005:206 art. 59-decies] «Se il professionista utilizza strumenti online, il consumatore ha il diritto di chiedere e ottenere
    l'intervento umano nella stessa lingua utilizzata per le informazioni precontrattuali», «nella fase precontrattuale e, in casi
    giustificati, dopo la conclusione del contratto a distanza. Per casi giustificati si intendono, a titolo esemplificativo, il rinnovo di
    un contratto, gravi difficolta' per il consumatore o la necessita' di ulteriori spiegazioni» -/
def humanDue (onlineTools beforeContract : Bool) (justified : Finding) : Option Bool :=
  if !onlineTools then some false else if beforeContract then some true else met justified

/-- Whether a request was met: a human being, in the language of the information. -/
def humanRequestOk (onlineTools beforeContract : Bool) (justified : Finding) (humanAnswered sameLanguage : Bool) : Option Bool :=
  if humanAnswered && sameLanguage then some true else (humanDue onlineTools beforeContract justified).map (!·)

/-- A chatbot as the only contact before the contract is a breach once a human being is asked for. -/
theorem chatbot_only (j : Finding) (l : Bool) : humanRequestOk true true j false l = some false := by simp [humanRequestOk, humanDue]

/-- Design of an online interface. -/
structure Interface where
  /-- Internal procedures against misleading or manipulating design exist. -/
  procedures : Bool
  /-- One choice is given more weight than another when the consumer is asked to decide. -/
  favoursChoice : Bool
  /-- He is asked again and again for a choice he already made. -/
  asksAgain : Bool
  /-- Leaving the service is harder than joining it. -/
  leavingHarder : Bool
  /-- It otherwise misleads, manipulates or hampers free and informed decisions. -/
  distorts : Finding

/-- [DLGS:2005:206 art. 59-undecies] «Fatte salve le disposizioni di cui agli articoli da 18 a 27-quater», «il professionista adotta
    procedure interne volte a evitare che la struttura e le funzionalita' delle interfacce online usate per la conclusione di contratti di
    servizi finanziari a distanza siano progettate, organizzate e gestite in modo da indurre in errore o manipolare i consumatori», «non
    attribuiscono maggiore rilevanza a talune scelte nel chiedere ai consumatori che sono destinatari del loro servizio di prendere una
    decisione; b) non chiedono ripetutamente», «specialmente presentando pop-up», «c) non rendono la procedura di recesso da un servizio
    piu' difficile della procedura di sottoscrizione dello stesso» -/
def Interface.ok (i : Interface) : Option Bool :=
  allMet [some (i.procedures && !i.favoursChoice && !i.asksAgain && !i.leavingHarder), i.distorts.decide false true]

/-! ## Withdrawal -/

/-- The function for withdrawal of an online interface. It is due for every distance contract with a consumer made online, financial or
    not. -/
structure WithdrawalFunction where
  present : Bool
  /-- Labelled in Italian with the words for "withdraw from the contract here", or with equally clear words. -/
  labelled : Bool
  /-- There during the whole time for withdrawal. -/
  wholePeriod : Bool
  prominentAndEasy : Bool
  /-- One can give or confirm name, contract and electronic address for the confirmation. -/
  asksThreeData : Bool
  /-- A second function, clearly labelled, to confirm. -/
  confirmFunction : Bool
  /-- Receipt on a durable medium with content, date and hour, without undue delay. -/
  receipt : Bool

/-- Whether the function is as ordered. Without a right to withdraw there is no time during which it must be there. It is one way more:
    other forms of withdrawal stay open.
    [DLGS:2005:206 art. 54-bis] «consente al consumatore di recedere dal contratto anche utilizzando una funzione di recesso», «a) il suo
    nome; b) le informazioni che identificano il contratto dal quale intende recedere; c) le informazioni relative al mezzo elettronico
    tramite il quale la conferma del recesso sara' inviata al consumatore», «con le parole: "recedere dal contratto qui" o con un'altra
    formulazione equivalente altrettanto inequivocabile», «in maniera continuativa per tutto il periodo in cui puo' essere esercitato il
    diritto di recesso, figura in modo ben visibile sull'interfaccia online ed e' facilmente accessibile al consumatore», «"conferma
    recesso" o con un'altra formulazione altrettanto inequivocabile», «senza indebito ritardo, un avviso di ricevimento del recesso su un
    supporto durevole, comprensivo del suo contenuto e della data e dell'ora della sua trasmissione» -/
def WithdrawalFunction.ok (f : WithdrawalFunction) (madeOnline rightExists : Bool) : Bool :=
  !madeOnline || !rightExists ||
    (f.present && f.labelled && f.wholePeriod && f.prominentAndEasy && f.asksThreeData && f.confirmFunction && f.receipt)

/-- Whether a withdrawal is in time: the day of sending counts, not that of arrival. `lastDay`: `Consumers.financialWithdrawalEnd`; `none`:
    no end.
    [DLGS:2005:206 art. 59-octies] «se la dichiarazione di recesso e' trasmessa dallo stesso consumatore prima della scadenza del termine
    di recesso»
    [DLGS:2005:206 art. 54-bis] «se la dichiarazione di recesso online e' trasmessa dallo stesso consumatore prima della scadenza del
    termine» -/
def withdrawalInTime (sent : Date) (lastDay : Option Date) : Bool :=
  match lastDay with
  | none => true
  | some d => decide (sent ≤ d)

/-- Whether the trader may make withdrawal depend on this. [DLGS:2005:206 art. 59-octies] «per recedere dal contratto senza penali e senza
    dover indicare il motivo» -/
def withdrawalTermsOk (penaltyAsked reasonAsked : Bool) : Bool := !penaltyAsked && !reasonAsked

/-- Whether a contract on an investment service has effect on that day; a procedure that treats it as effective before is contrary to the
    text. `right`: the consumer may withdraw at all (`Consumers.financialWithdrawalExcluded`); without the right no time runs; art. 59-octies(5)
    gives none for services whose price depends on the market, except a portfolio management not yet started. `runsFrom`: the day of the contract or, if later, that on which the terms and the
    information arrived; `none`: they have not arrived. `lastDay`: `Consumers.financialWithdrawalEnd`. Before the time has begun to run the
    answer is `none`: the words on the running of the time can mean only the days counted, or the whole time in which he can still
    withdraw. Other rules that delay performance stay:
    [DLGS:2005:206 art. 59-octies] «Rimangono impregiudicate».
    [DLGS:2005:206 art. 59-octies] «L'efficacia dei contratti relativi ai servizi di investimento e' sospesa durante la decorrenza del
    termine previsto per l'esercizio del diritto di recesso.», «Rimangono impregiudicate le disposizioni nazionali che stabiliscono il
    periodo di tempo durante il quale l'esecuzione del contratto non puo' avere inizio.», «decorre, alternativamente», «dalla data in cui il
    consumatore riceve le condizioni contrattuali e le informazioni» -/
def investmentContractEffective (right : Bool) (runsFrom lastDay : Option Date) (today : Date) : Option Bool :=
  if !right || lastDay.any (fun d => decide (d < today)) then some true
  else if runsFrom.any (fun d => decide (d ≤ today)) then some false else none

/-- Whether a contract on which the consumer was never informed has effect stays open, on every day: his right has no end, but the time for
    it has not begun to run either. -/
theorem untold_investment_contract_open (concluded today : Date) (p : Bool) :
    investmentContractEffective true none (Consumers.financialWithdrawalEnd concluded none p false) today = none := rfl

/-- The trader can end that state: information given on 1 March 2027 for a contract of 1 July 2026 starts the fourteen days, and from 16
    March the contract has effect. -/
theorem late_information_starts_time :
    let lastDay := Consumers.financialWithdrawalEnd ⟨2026, 7, 1⟩ (some ⟨2027, 3, 1⟩) false false
    investmentContractEffective true (some ⟨2027, 3, 1⟩) lastDay ⟨2027, 3, 15⟩ = some false ∧
    investmentContractEffective true (some ⟨2027, 3, 1⟩) lastDay ⟨2027, 3, 16⟩ = some true := by decide

/-- Whether a contract accessory to the one withdrawn from still binds the consumer. `linked`: the accessory service comes from the trader,
    or from a third person by agreement with him. For other distance contracts see `Consumers.accessoryEnds`.
    [DLGS:2005:206 art. 59-octies] «il consumatore non e' vincolato dal contratto accessorio se esercita il suo diritto di recesso», «non
    gli e' addebitato alcun costo» -/
def accessoryStillBinds (withdrew linked : Bool) : Bool := !(withdrew && linked)

/-- Whether the consumer may be charged for leaving the accessory contract. [DLGS:2005:206 art. 59-octies] «Se il consumatore sceglie di
    risolvere il contratto accessorio, ovvero di recedere dal contratto accessorio, non gli e' addebitato alcun costo.» -/
def accessoryExitCharge (_agreed : NatCents) : NatCents := 0

/-- Whether the trader may ask to be paid for what he did before the withdrawal; how much, in `Consumers.owedForFinancialService`.
    [DLGS:2005:206 art. 59-novies] «Il consumatore non e' tenuto a pagare alcun importo se recede da un contratto di assicurazione.», «se
    non e' in grado di provare che il consumatore e' stato debitamente informato dell'importo dovuto», «Egli non puo', comunque, esigere
    tale pagamento se ha dato inizio all'esecuzione del contratto prima della scadenza del termine», «senza che vi fosse una preventiva
    richiesta del consumatore» -/
def mayAskPayment (insurance provesInformed startedWithinPeriod priorRequest : Bool) : Bool :=
  !insurance && provesInformed && (!startedWithinPeriod || priorRequest)

/-- A trader who may not ask for payment is owed nothing under the existing definition either. -/
theorem no_demand_no_debt (i v r : Bool) (p s t : Nat) (h : mayAskPayment i v true r = false) :
    Consumers.owedForFinancialService i v r p s t = 0 := by
  cases i <;> cases v <;> cases r <;>
    simp_all [mayAskPayment, Consumers.owedForFinancialService, Consumers.owedForService]

/-- Whether the refund was paid in time. The thirty days are an outer limit, it must come as soon as possible. If the last day is a
    holiday, art. 1187 of the Civil Code would move it, while the text counts calendar days: `none` for the days between.
    [DLGS:2005:206 art. 59-novies] «quanto prima e non oltre trenta giorni di calendario dalla data in cui il professionista riceve la
    comunicazione di recesso, tutti gli importi da questo versatigli», «ad eccezione dell'importo di cui al comma 1» -/
def refundInTime (noticeReceived paid : Date) (asSoonAsPossible : Finding) : Option Bool :=
  if paid ≤ Consumers.financialRefundDue noticeReceived then met asSoonAsPossible
  else if paid ≤ civilExpiry noticeReceived (.days 30) then none else some false

/-- Last day for the consumer to give back what he received, counted from his own withdrawal; for a holiday see `refundInTime`.
    [DLGS:2005:206 art. 59-novies] «quanto prima e non oltre trenta giorni di calendario dalla data in cui recede dal contratto, qualsiasi
    importo abbia ricevuto dal professionista» -/
def consumerReturnsBy (withdrew : Date) : Date := withdrew.addDays 30

/-! ## Penalties and nullity -/

/-- Least and greatest fine for each breach of the rules of the section (artt. 59-bis to 59-terdecies). Whether it also reaches the articles
    outside it that art. 59-bis(1) makes applicable, such as art. 54-bis, the words do not say. `doubled`: particular gravity, repetition,
    or breach of art. 59-duodecies(1),
    that is of an order of the authority of the sector.
    [DLGS:2005:206 art. 59-terdecies] «Salvo che il fatto costituisca reato», «per ciascuna violazione, da euro 7.500 a euro 75.000», «Nei
    casi di particolare gravita' o di recidiva, nonche' nell'ipotesi della violazione dell'articolo 59-duodecies, comma 1, i limiti minimo
    e massimo della sanzione indicata al comma l sono raddoppiati.»; the same amounts in cases across borders: «applicano le sanzioni di
    cui ai commi 1 e 2»;
    [DLGS:2005:206 art. 59-terdecies] «salvo che le disposizioni speciali della normativa di settore», «prevedano diversamente», «Sono
    fatte salve le sanzioni previste dal codice in materia di protezione dei dati personali»
    [DLGS:2005:206 art. 59-duodecies] «ordinano ai soggetti vigilati la cessazione o vietano l'inizio di pratiche non conformi», «Restano
    ferme le competenze dell'Autorita' garante della concorrenza e del mercato» -/
def fine (doubled : Bool) : NatCents × NatCents := if doubled then (euros 15000, euros 150000) else (euros 7500, euros 75000)

/-- Whether the contract is void. `informationBreach`: the duties of information were breached; `altersPicture`: in a way that
    significantly alters the representation of the features of the service. For any other breach this article names the fine only.
    [DLGS:2005:206 art. 59-terdecies] «Il contratto e' nullo, nel caso in cui il professionista ostacola l'esercizio del diritto di recesso
    da parte del contraente ovvero non rimborsa le somme da questi eventualmente pagate, ovvero viola gli obblighi di informativa
    precontrattuale in modo da alterare in modo significativo la rappresentazione delle caratteristiche del servizio finanziario offerto.»
    -/
def contractVoid (hindersWithdrawal refundWithheld informationBreach : Bool) (altersPicture : Finding) : Option Bool :=
  if hindersWithdrawal || refundWithheld then some true
  else if informationBreach then met altersPicture else some false

/-- A missing point of information is not enough by itself: nullity turns on the assessment alone. -/
theorem information_nullity (f : Finding) : contractVoid false false true f = some true ↔ f = .established := by
  cases f <;> decide

/-- Whether nullity can be raised: by the consumer or by the court of its own motion, not by the trader.
    [DLGS:2005:206 art. 59-terdecies] «La nullita' puo' essere fatta valere dal consumatore o rilevata d'ufficio dal giudice» -/
def nullityRaised (byConsumer byCourt _byTrader : Bool) : Bool := byConsumer || byCourt

/-- What each side gives back when the contract is void, in cents: trader, consumer. `insurance`: the insurer returns the premiums and
    cannot reclaim what it paid out; it must besides perform its obligations for the time in which the contract was carried out. Damages
    stay open.
    [DLGS:2005:206 art. 59-terdecies] «obbliga le parti alla restituzione di quanto ricevuto. Nei contratti di assicurazione l'impresa e'
    tenuta alla restituzione dei premi pagati e deve adempiere alle obbligazioni concernenti il periodo in cui il contratto ha avuto
    esecuzione. Non sono ripetibili gli indennizzi e le somme eventualmente corrisposte dall'impresa agli assicurati», «E' fatto salvo il
    diritto del consumatore ad agire per il risarcimento dei danni.» -/
def restitution (insurance : Bool) (paidByConsumer paidByTrader : NatCents) : NatCents × NatCents :=
  (paidByConsumer, if insurance then 0 else paidByTrader)

/-- Nullity never leaves an insured consumer worse off in money than a void contract of another kind would. -/
theorem insured_better_off (paid got : NatCents) : (restitution true paid got).2 ≤ (restitution false paid got).2 := Nat.zero_le _

end ItalianLaw.Business.DistanceFinancialServices
