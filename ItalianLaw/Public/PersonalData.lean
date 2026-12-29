import ItalianLaw.Core.OpenTexture
import ItalianLaw.Public.DataAndTransparency

/-!
# Personal data of clients: consent, crimes, limits of rights, advertising, traffic data

*Codice in materia di protezione dei dati personali* (D.Lgs. 196/2003), artt. 2-quinquies, 2-octies, 2-decies to 2-terdecies, 122,
129, 130 and 132, with artt. 1 and 2 of L. 11 January 2018, n. 5 on the register of oppositions, which decides what a consent is
worth after registration, and on calls. Calls and messages to consumers that offer electricity or gas are forbidden in more cases,
consent or not: art. 51(8-bis) of the consumer code, `Business.Consumers.energyCallContractVoid`.
Regulation (EU) 2016/679 is outside the sources: what depends on its articles alone is an input, so none of these answers says that
a processing satisfies the Regulation. The age of consent, the time of storage of traffic data and the urgent acquisition are in
Public/DataAndTransparency.lean (`consentBy`, `storedUntil`, `urgentAcquisitionUsable`).

    COVERS DLGS:2003:196 122, 129, 130, 132
    COVERS DLGS:2003:196 2-quinquies, 2-octies, 2-decies, 2-undecies, 2-duodecies, 2-terdecies
    LEFT OUT DLGS:2003:196 2-duodecies: rights in processing by courts and the ministry of justice, who are no private bodies
    LEFT OUT DLGS:2003:196 129: the measure of the Garante on directories, which settles how consent is given; only what it must contain is used
    LEFT OUT DLGS:2003:196 130: how the register is set up, run and paid for; filters that the Garante may order after repeated breaches
    LEFT OUT DLGS:2003:196 132: storage times and urgent acquisition are in Public/DataAndTransparency.lean
    LEFT OUT DLGS:2003:196 132: which officers may order storage, the measures that the Garante prescribes, and the rights of the persons concerned, which follow art. 2-undecies(3)
    LEFT OUT DLGS:2003:196 167: the crime of those who break artt. 2-octies, 129 or 130 for profit or to do harm, and do harm
    LEFT OUT DLGS:2003:196 166: only the lists of articles that lead to a fine are used
    LEFT OUT L:2018:5 1: tariffs, and suspension or withdrawal of the authorisation after repeated breaches
    LEFT OUT L:2018:5 2: how the prefixes are assigned, and the fines of the authority for communications
-/

namespace ItalianLaw.Public.PersonalData

open ItalianLaw.Core

/-! ## Minors -/

/-- Whether consent to an online service offered directly to a minor was given by the right person.
    [DLGS:2003:196 art. 2-quinquies] «il minore che ha compiuto i quattordici anni puo' esprimere il consenso al trattamento dei propri
    dati personali», below that age «e' lecito a condizione che sia prestato da chi esercita la responsabilita' genitoriale».
    `none`: whether the parents may consent for a minor of fourteen or more is not said. Only for processing based on consent and only
    for online services; not for opening an account at a desk. -/
def minorConsentGood (birth today : Date) (byParents : Bool) : Option Bool :=
  match DataAndTransparency.consentBy birth today, byParents with
  | .person, false => some true
  | .person, true => none
  | .parents, p => some p

/-- Information for minors. [DLGS:2003:196 art. 2-quinquies] «redige con linguaggio particolarmente chiaro e semplice, conciso ed
    esaustivo, facilmente accessibile e comprensibile dal minore, al fine di rendere significativo il consenso prestato da
    quest'ultimo, le informazioni e le comunicazioni relative al trattamento che lo riguardi» -/
def minorInformationGood (clearAndSimple concise exhaustive accessible understandable : Bool) : Bool :=
  clearAndSimple && concise && exhaustive && accessible && understandable

/-! ## Data on convictions and crimes -/

/-- Fields that art. 2-octies names. [DLGS:2003:196 art. 2-octies] «l'adempimento di obblighi e l'esercizio di diritti da parte del
    titolare o dell'interessato in materia di diritto del lavoro o comunque nell'ambito dei rapporti di lavoro», «mediazione finalizzata
    alla conciliazione delle controversie civili e commerciali», «la verifica o l'accertamento dei requisiti di onorabilita', requisiti
    soggettivi e presupposti interdittivi nei casi previsti dalle leggi o dai regolamenti», «l'accertamento di responsabilita' in
    relazione a sinistri o eventi attinenti alla vita umana, nonche' la prevenzione, l'accertamento e il contrasto
    di frodi o situazioni di concreto rischio per il corretto esercizio dell'attivita' assicurativa», «l'accertamento, l'esercizio o la
    difesa di un diritto in sede giudiziaria», «l'esercizio del diritto di accesso ai dati e ai documenti amministrativi», «l'esecuzione
    di investigazioni», «comunicazioni e informazioni antimafia», «l'accertamento del requisito di idoneita' morale di coloro che
    intendono partecipare a gare d'appalto», «rating di legalita' delle imprese», «prevenzione dell'uso del sistema finanziario a scopo di
    riciclaggio dei proventi di attivita' criminose e di finanziamento del terrorismo» -/
inductive CrimeDataPurpose where
  | labour | mediation | integrityRequirements
  /-- Liability for accidents, and frauds on insurers. -/
  | insuranceFraud
  | courtClaim | accessToDocuments | investigations | antimafia
  | tenders | legalityRating | moneyLaundering
  /-- Any other purpose: [DLGS:2003:196 art. 2-octies] «riguardanti, in particolare», so the list is open. -/
  | another
  deriving DecidableEq, Repr

/-- Whether a private body may process data on convictions, crimes and security measures of a client or an employee.
    [DLGS:2003:196 art. 2-octies] «Fatto salvo quanto previsto dal decreto legislativo 18 maggio 2018, n. 51, il trattamento di dati
    personali relativi a condanne penali e a reati o a connesse misure di sicurezza sulla base dell'articolo 6, paragrafo 1, del
    Regolamento, che non avviene sotto il controllo dell'autorita' pubblica, e' consentito, ai sensi dell'articolo 10 del medesimo
    regolamento, solo se autorizzato da una norma di legge o, nei casi previsti dalla legge, di regolamento, che prevedano garanzie
    appropriate per i diritti e le liberta' degli interessati.»
    `ruleAuthorises`: a provision of a law, or of a regulation in the cases set by law; `guarantees`: it has the guarantees.
    The purpose alone never suffices and the consent of the person is not named. Under the control of a public authority art. 2-sexies
    applies, which is not modelled (`none`). `some true` is for this article alone: a ground of art. 6 of the Regulation is needed too. -/
def crimeDataLawful (underPublicControl ruleAuthorises guarantees _consent : Bool) (_p : CrimeDataPurpose) : Option Bool :=
  if underPublicControl then none else some (ruleAuthorises && guarantees)

/-- Asking every client for a criminal record on the ground of his consent alone is a breach, for whatever purpose. -/
theorem consent_does_not_open_criminal_records (g : Bool) (p : CrimeDataPurpose) :
    crimeDataLawful false false g true p = some false := rfl

/-! ## Data processed in breach -/

/-- Whether data may be used after they were processed in breach.
    [DLGS:2003:196 art. 2-decies] «I dati personali trattati in violazione della disciplina rilevante in materia di trattamento dei dati
    personali non possono essere utilizzati, salvo quanto previsto dall'articolo 160-bis.»
    [DLGS:2003:196 art. 160-bis] «restano disciplinate dalle pertinenti disposizioni processuali» for use in court: `none`. -/
def usable (processedInBreach inCourt : Bool) : Option Bool :=
  if !processedInBreach then some true else if inCourt then none else some false

/-! ## Limits of the rights of the person concerned -/

/-- Interests that may limit the rights of artt. 15 to 22 of the Regulation (access, rectification, erasure and others).
    [DLGS:2003:196 art. 2-undecies] «agli interessi tutelati in base alle disposizioni in materia di riciclaggio», «sostegno alle vittime
    di richieste estorsive», «all'attivita' di Commissioni parlamentari d'inchiesta», «alle attivita' svolte da un soggetto pubblico,
    diverso dagli enti pubblici economici, in base ad espressa disposizione di legge, per esclusive finalita' inerenti alla politica
    monetaria e valutaria, al sistema dei pagamenti, al controllo degli intermediari e dei mercati creditizi e finanziari», «allo
    svolgimento delle investigazioni difensive o all'esercizio di un diritto in sede giudiziaria», «alla riservatezza dell'identita' della
    persona che segnala violazioni», «agli interessi tutelati in materia tributaria e allo svolgimento delle attivita' di prevenzione e
    contrasto all'evasione fiscale» -/
inductive Interest where
  | moneyLaundering | extortionVictims | parliamentaryInquiry
  /-- Only for a public body that acts by an express provision of law, not for a bank or another intermediary. -/
  | publicSupervision
  | defenceOrCourt | whistleblower | taxes
  /-- Any other interest of the controller, such as cost or a business secret. -/
  | another
  deriving DecidableEq, Repr

/-- How the controller answers a request that he delays, limits or refuses. -/
structure Refusal where
  interest : Interest
  /-- The exercise could cause a prejudice to that interest that is real and concrete. -/
  concretePrejudice : Bool
  /-- Necessary and proportionate, for the time and within the limits needed. -/
  proportionate : Finding
  /-- The person got a reasoned communication without delay. -/
  reasonedAtOnce : Bool
  /-- That communication could defeat the purpose of the limit. -/
  communicationDefeatsPurpose : Bool
  /-- He was told that he may act through the Garante and go to court. -/
  toldOfGarante : Bool
  deriving DecidableEq, Repr

/-- Whether a refusal, limit or delay on the ground of art. 2-undecies follows the article.
    [DLGS:2003:196 art. 2-undecies] «qualora dall'esercizio di tali diritti possa derivare un pregiudizio effettivo e concreto», «puo', in
    ogni caso, essere ritardato, limitato o escluso con comunicazione motivata e resa senza ritardo all'interessato, a meno che la
    comunicazione possa compromettere la finalita' della limitazione, per il tempo e nei limiti in cui cio' costituisca una misura
    necessaria e proporzionata», «In tali casi, i diritti dell'interessato possono essere esercitati anche tramite il Garante», «al fine di
    salvaguardare gli interessi di cui al comma 1», «Il titolare del trattamento informa l'interessato delle facolta' di cui al presente comma.»
    Not modelled: the rules of the sector, by which the rights are exercised in the first place, «sono esercitati conformemente alle
    disposizioni di legge o di regolamento che regolano il settore».
    For an inquiry of Parliament paragraph 2 refers to its own rules (`none`). `some false` for another interest means only that this
    article does not carry the refusal; the Regulation may have other grounds. The article has no exception for the last duty where the
    communication itself may be left out; Reading adopted: then the information on the Garante may be left out as well, because it would
    reveal the limit; the other reading asks for it in every case. -/
def Refusal.compliant (r : Refusal) : Option Bool :=
  match r.interest with
  | .another => some false
  | .parliamentaryInquiry => none
  | _ =>
    if r.concretePrejudice && (r.communicationDefeatsPurpose || (r.reasonedAtOnce && r.toldOfGarante)) then
      r.proportionate.decide true false
    else some false

/-- A flat refusal of access to all clients under review for money laundering, without prejudice in the single case, is a breach. -/
theorem no_blanket_refusal (r : Refusal) (h : r.concretePrejudice = false) (hi : r.interest ≠ .parliamentaryInquiry) :
    r.compliant = some false := by
  obtain ⟨i, c, p, a, d, t⟩ := r
  simp only at h hi; subst h
  cases i <;> simp_all [Refusal.compliant]

/-! ## Deceased clients -/

/-- Who asks for the data of a deceased person. [DLGS:2003:196 art. 2-terdecies] «possono essere esercitati da chi ha un interesse
    proprio, o agisce a tutela dell'interessato, in qualita' di suo mandatario, o per ragioni familiari meritevoli di protezione» -/
inductive Applicant where
  | ownInterest | agentOfDeceased | familyReasonsWorthProtection | nobodyOfThese
  deriving DecidableEq, Repr

/-- A prohibition left by the deceased. [DLGS:2003:196 art. 2-terdecies] «limitatamente all'offerta diretta di servizi della societa'
    dell'informazione, l'interessato lo ha espressamente vietato con dichiarazione scritta presentata al titolare del trattamento o a
    quest'ultimo comunicata», «deve risultare in modo non equivoco e deve essere specifica, libera e informata; il divieto puo' riguardare
    l'esercizio soltanto di alcuni dei diritti», «ha in ogni momento il diritto di revocare o modificare il divieto» -/
structure Prohibition where
  onlineService : Bool
  writtenToController : Bool
  unequivocalSpecificFreeInformed : Bool
  coversThisRight : Bool
  revoked : Bool
  deriving DecidableEq, Repr

def Prohibition.effective (p : Prohibition) : Bool :=
  p.onlineService && p.writtenToController && p.unequivocalSpecificFreeInformed && p.coversThisRight && !p.revoked

/-- Whether the holder of the data has to admit the request. `propertyOrDefence`: the request serves property rights that arise from the
    death, or the defence of the applicant's own interests in court. `barredByLaw`: a law excludes the exercise.
    [DLGS:2003:196 art. 2-terdecies] «non e' ammesso nei casi previsti dalla legge», «In ogni caso, il divieto non puo' produrre effetti
    pregiudizievoli per l'esercizio da parte dei terzi dei diritti patrimoniali che derivano dalla morte dell'interessato nonche' del
    diritto di difendere in giudizio i propri interessi.» -/
def deceasedDataRequest (a : Applicant) (barredByLaw : Bool) (p : Option Prohibition) (propertyOrDefence : Bool) : Bool :=
  a != .nobodyOfThese && !barredByLaw && (propertyOrDefence || !(p.any Prohibition.effective))

/-- An heir who needs the statements for the inheritance is never stopped by what the deceased declared. -/
theorem heir_not_stopped (p : Option Prohibition) : deceasedDataRequest .ownInterest false p true = true := by
  simp [deceasedDataRequest]

/-- For a contract that is not an online service a prohibition has no effect under this article. -/
theorem prohibition_needs_online_service (p : Prohibition) (h : p.onlineService = false) (o : Bool) :
    deceasedDataRequest .familyReasonsWorthProtection false (some p) o = true := by
  simp [deceasedDataRequest, Prohibition.effective, h]

/-! ## Cookies and similar storage on the device of a client -/

/-- Purpose of storing or reading information on the terminal of a contracting party or user. -/
inductive DevicePurpose where
  /-- Only to carry out the transmission of a communication. -/
  | transmissionOnly
  /-- Strictly necessary for a service that the user has explicitly asked for. -/
  | strictlyNecessaryForRequestedService
  /-- Any other purpose, whatever its name. -/
  | another
  deriving DecidableEq, Repr

/-- [DLGS:2003:196 art. 122] «sono consentiti unicamente a condizione che il contraente o l'utente abbia espresso il proprio consenso dopo
    essere stato informato», «Cio' non vieta l'eventuale archiviazione tecnica o l'accesso alle informazioni gia'
    archiviate se finalizzati unicamente ad effettuare la trasmissione di una comunicazione su una rete di comunicazione elettronica, o
    nella misura strettamente necessaria al fornitore di un servizio della societa' dell'informazione esplicitamente richiesto dal
    contraente o dall'utente a erogare tale servizio.»
    [DLGS:2003:196 art. 122] «Salvo quanto previsto dal comma 1, e' vietato l'uso di una rete di comunicazione elettronica per accedere a
    informazioni archiviate nell'apparecchio terminale di un contraente o di un utente, per archiviare informazioni o per monitorare le
    operazioni dell'utente.» The rule is on information, whether personal or not. The consent may be given by settings:
    [DLGS:2003:196 art. 122] «possono essere utilizzate specifiche configurazioni di programmi informatici o di dispositivi che siano di
    facile e chiara utilizzabilita'». -/
def deviceStorageAllowed (p : DevicePurpose) (informedFirst consented : Bool) : Bool :=
  p != .another || (informedFirst && consented)

/-- Consent asked before the information, or information without consent, is not enough. -/
theorem device_needs_both (i c : Bool) : deviceStorageAllowed .another i c = true ↔ i = true ∧ c = true := by
  simp [deviceStorageAllowed]

/-! ## Advertising -/

/-- Means of a message for advertising, direct sale, market research or commercial communication. -/
inductive Means where
  /-- Calling system without an operator. -/
  | automatedCall
  | email
  /-- Fax, SMS, MMS and other electronic messages, sent to a telephone number or not. -/
  | otherElectronic
  | callByOperator
  | paperMail
  deriving DecidableEq, Repr

/-- Consent of the person to messages of this kind, and its place in time if he has entered the register of oppositions. -/
inductive Consent where
  /-- Never given, or withdrawn. -/
  | noConsent
  /-- Given before the registration (or by a person who never registered), outside a contract. -/
  | general
  /-- Given within a contract for goods or services: in being (`none`) or ended this many days ago. -/
  | inContract (daysSinceEnd : Option Nat)
  /-- Given to this controller after the registration. -/
  | afterRegistration
  deriving DecidableEq, Repr

/-- Whether a consent to telephone calls still stands.
    [L:2018:5 art. 1] «Con l'iscrizione al registro di cui al comma 2 si intendono revocati tutti i consensi precedentemente espressi, con
    qualsiasi forma o mezzo e a qualsiasi soggetto, che autorizzano il trattamento delle proprie numerazioni telefoniche fisse o mobili»,
    «Sono fatti salvi i consensi prestati nell'ambito di specifici rapporti contrattuali in essere, ovvero cessati da non piu' di trenta
    giorni, aventi ad oggetto la fornitura di beni o servizi», «E' valido il consenso al trattamento dei dati personali prestato
    dall'interessato, ai titolari da questo indicati, successivamente all'iscrizione nel registro». Numbers got from others on
    the strength of a revoked consent are of no use either: «e' altresi' precluso, per le medesime finalita', l'uso delle numerazioni
    telefoniche cedute a terzi dal titolare del trattamento sulla base dei consensi precedentemente rilasciati». -/
def Consent.stands (c : Consent) (registered : Bool) : Bool :=
  match c with
  | .noConsent => false
  | .general => !registered
  | .inContract d => !registered || d.all fun n => decide (n ≤ 30)
  | .afterRegistration => true

/-- Conditions of the exception for clients. [DLGS:2003:196 art. 130] «se il titolare del trattamento utilizza, a fini di vendita diretta di
    propri prodotti o servizi, le coordinate di posta elettronica fornite dall'interessato nel contesto della vendita di un prodotto o di un
    servizio, puo' non richiedere il consenso dell'interessato, sempre che si tratti di servizi analoghi a quelli oggetto della vendita e
    l'interessato, adeguatamente informato, non rifiuti tale uso, inizialmente o in occasione di successive comunicazioni. L'interessato, al
    momento della raccolta e in occasione dell'invio di ogni comunicazione effettuata per le finalita' di cui al presente comma, e' informato
    della possibilita' di opporsi in ogni momento al trattamento, in maniera agevole e gratuitamente.» -/
structure ClientException where
  /-- Own products or services of the sender, not those of a partner. -/
  ownOffers : Bool
  addressGivenAtSale : Bool
  similarToWhatWasBought : Bool
  informedAtCollection : Bool
  informedInEachMessage : Bool
  refused : Bool
  deriving DecidableEq, Repr

def ClientException.holds (e : ClientException) : Bool :=
  e.ownOffers && e.addressGivenAtSale && e.similarToWhatWasBought && e.informedAtCollection && e.informedInEachMessage && !e.refused

structure Message where
  means : Means
  consent : Consent
  /-- The telephone number used (for paper mail, the address) is in the public register of oppositions, and the person has not withdrawn
      his opposition towards this sender: [L:2018:5 art. 1] «possono revocare, anche per periodi di tempo definiti, la propria
      opposizione nei confronti di uno o piu' soggetti». `false` for a message that uses no telephone number. The withdrawal does
      not revive the consents that the registration revoked: enter `noConsent`. -/
  registered : Bool
  /-- The number or address comes from a directory available to the public. -/
  fromDirectory : Bool
  /-- Another ground of artt. 6 and 7 of the Regulation. -/
  otherGround : Finding
  exception : ClientException
  senderHidden : Bool
  /-- There is a fit address at which the rights may be used. -/
  addressForRights : Bool
  /-- It has the information that art. 8 of D.Lgs. 70/2003 wants, and leads to no site that breaks that article. `true` where that
      article does not apply: it is for messages that are, or belong to, a service of the information society. -/
  asArt8Wants : Bool
  deriving DecidableEq, Repr

/-- Whether the message may be sent.
    [DLGS:2003:196 art. 130] «Fermo restando quanto stabilito dagli articoli 8 e 21 del decreto legislativo 9 aprile 2003, n. 70, l'uso di
    sistemi automatizzati di chiamata o di comunicazione di chiamata senza l'intervento di un operatore per l'invio di materiale pubblicitario
    o di vendita diretta o per il compimento di ricerche di mercato o di comunicazione commerciale e' consentito con il consenso del
    contraente o utente.», «si applica anche alle comunicazioni elettroniche, effettuate per le finalita' ivi indicate, mediante posta
    elettronica, telefax, messaggi del tipo Mms (Multimedia Messaging Service) o Sms (Short Message Service) o di altro tipo»,
    «sono consentite ai sensi degli articoli 6 e 7 del Regolamento nonche' ai sensi di quanto previsto dal comma 3-bis», «In deroga a quanto
    previsto dall'articolo 129, il trattamento dei dati di cui al comma 1 del predetto articolo, mediante l'impiego del telefono e della posta
    cartacea […] e' consentito nei confronti di chi non abbia esercitato il diritto di opposizione».
    [DLGS:2003:196 art. 130] «E' vietato in ogni caso l'invio di comunicazioni per le finalita' di cui al comma 1 o, comunque, a scopo
    promozionale, effettuato camuffando o celando l'identita' del mittente o in violazione dell'articolo 8 del decreto legislativo 9 aprile
    2003, n. 70, o senza fornire un idoneo recapito presso il quale l'interessato possa esercitare i diritti […] oppure esortando i destinatari
    a visitare siti web che violino il predetto articolo 8»
    Those in the register oppose calls by an operator: [L:2018:5 art. 1] «tutti gli interessati che vogliano opporsi al trattamento delle
    proprie numerazioni telefoniche effettuato mediante operatore con l'impiego del telefono».
    Reading adopted: whoever is in the register may not be called on another ground of the Regulation either, because the opposition is
    to the use of the numbers as such; the other reading relies on a criterion for the decree on the register,
    [DLGS:2003:196 art. 130] «l'iscrizione nel registro non precluda i trattamenti dei dati altrimenti acquisiti e trattati nel
    rispetto degli articoli 6 e 7 del Regolamento». Data from a directory of a person in the register are outside the derogation from
    art. 129, so without consent they serve neither calls nor paper mail.
    `none`: it depends on the Regulation and has not been assessed; or a fax, SMS or MMS goes to a number in the register on the
    strength of an earlier consent: by [L:2018:5 art. 1] «tutti i consensi precedentemente espressi» on the use of the
    numbers for advertising are revoked (paragraph 5), but the opposition itself is to calls, with or without an operator (paragraph 2).
    The exception for clients is for e-mail only. -/
def Message.allowed (m : Message) : Option Bool :=
  if m.senderHidden || !m.addressForRights || !m.asArt8Wants then some false
  else match m.means with
    | .automatedCall => some (m.consent.stands m.registered)
    | .email => some (m.consent != .noConsent || m.exception.holds)
    | .otherElectronic =>
      if m.consent.stands m.registered then some true else if m.consent == .noConsent then some false else none
    | .callByOperator =>
      if m.consent.stands m.registered then some true
      else if m.registered then some false
      else if m.fromDirectory then some true
      else m.otherGround.decide true false
    | .paperMail =>
      if m.consent != .noConsent then some true
      else if m.fromDirectory then some !m.registered
      else m.otherGround.decide true false

/-- The exception for clients never covers an SMS or a message in an application, however similar the offer. -/
theorem no_client_exception_for_sms (m : Message) (h : m.means = .otherElectronic) (c : m.consent = .noConsent) :
    m.allowed = some false := by
  unfold Message.allowed; split <;> simp_all [Consent.stands]

/-- A person in the register who never consented, or whose general consent the registration revoked, may not be called, by an operator
    or by a machine, whatever other ground the caller invokes. -/
theorem registered_not_called (m : Message) (hr : m.registered = true) (hc : m.consent.stands true = false)
    (hm : m.means = .callByOperator ∨ m.means = .automatedCall) : m.allowed = some false := by
  unfold Message.allowed; split
  · rfl
  · rcases hm with h | h <;> simp [h, hr, hc]

/-- A hidden sender makes any promotional message unlawful, consent or not. -/
theorem hidden_sender_never (m : Message) (h : m.senderHidden = true) : m.allowed = some false := by
  simp [Message.allowed, h]

/-- Clients who enter the register after giving a general consent may no longer be called; those who consented in a contract may be until
    thirty days after its end. -/
theorem register_revokes :
    Consent.general.stands true = false ∧ (Consent.inContract none).stands true = true ∧
    (Consent.inContract (some 30)).stands true = true ∧ (Consent.inContract (some 31)).stands true = false := by decide

/-- Machines that look for numbers by themselves. [L:2018:5 art. 1] «E' vietato l'utilizzo di compositori telefonici per la ricerca
    automatica di numeri anche non inseriti negli elenchi di abbonati»; [DLGS:2003:196 art. 130] «Resta in ogni caso fermo quanto previsto
    dall'articolo 1, comma 14, della legge 11 gennaio 2018, n. 5.» No consent lifts the ban. -/
def diallerAllowed (searchesNumbersAutomatically : Bool) : Bool := !searchesNumbersAutomatically

/-- The line from which a call centre calls numbers in Italy, with or without an operator.
    [L:2018:5 art. 2] «devono garantire la piena attuazione dell'obbligo di presentazione dell'identificazione della linea chiamante»,
    «provvedono ad adeguare tutte le numerazioni telefoniche utilizzate per i servizi di call center, anche delocalizzati, facendo
    richiesta di assegnazione delle relative numerazioni», «oppure presentano l'identita' della linea a cui possono essere contattati».
    `prefixed`: a number with the prefix for calls of this kind. -/
def callingLineCompliant (lineShown prefixed showsLineForContact : Bool) : Bool := lineShown && (prefixed || showsLineForContact)

/-- Consultation of the register by those who advertise or sell by telephone, with or without an operator.
    [L:2018:5 art. 1] «hanno l'obbligo di consultare mensilmente, e comunque precedentemente all'inizio di ogni campagna promozionale, il
    registro pubblico delle opposizioni e di provvedere all'aggiornamento delle proprie liste» -/
def registerConsulted (monthly beforeEachCampaign listsUpdated : Bool) : Bool := monthly && beforeEachCampaign && listsUpdated

/-- Passing data to third parties for advertising. [L:2018:5 art. 1] «sono vietati, con qualsiasi forma o mezzo, la comunicazione a terzi, il
    trasferimento e la diffusione di dati personali degli interessati iscritti al registro di cui al comma 2, da parte del titolare del
    trattamento, per fini di pubblicita' o di vendita ovvero per il compimento di ricerche di mercato o di comunicazione commerciale non
    riferibili alle attivita', ai prodotti o ai servizi offerti dal titolare del trattamento», «In caso di cessione a terzi di dati relativi
    alle numerazioni telefoniche, il titolare del trattamento e' tenuto a comunicare agli interessati gli estremi identificativi del soggetto a
    cui i medesimi dati sono trasferiti.» `some false`: a breach; `none`: these paragraphs do not object, the Regulation is not modelled. -/
def transferForAdvertising (registered ownOffers telephoneNumbers toldWho : Bool) : Option Bool :=
  if (registered && !ownOffers) || (telephoneNumbers && !toldWho) then some false else none

/-- The controller answers for the call centre. [L:2018:5 art. 1] «e' responsabile in solido delle violazioni delle disposizioni della presente
    legge anche nel caso di affidamento a terzi di attivita' di call center» -/
def controllerLiable (_outsourced breachOfLaw5 : Bool) : Bool := breachOfLaw5

/-- Use of data from public directories for advertising needs a consent of its own.
    [DLGS:2003:196 art. 129] «del consenso specifico ed espresso qualora il trattamento esuli da tali fini», the aim being «mera ricerca del
    contraente per comunicazioni interpersonali»; telephone and paper mail follow art. 130(3-bis), see `Message.allowed`. -/
def directoryUse (onlyToFindThePerson specificExpressConsent : Bool) : Bool := onlyToFindThePerson || specificExpressConsent

/-! ## Traffic data: orders and requests to a provider -/

/-- Acquisition for a criminal case, by order of the judge.
    [DLGS:2003:196 art. 132] «se sussistono sufficienti indizi di reati per i quali la legge stabilisce la pena dell'ergastolo o della reclusione
    non inferiore nel massimo a tre anni», «e di reati di minaccia e di molestia o disturbo alle persone col mezzo del telefono, quando la
    minaccia, la molestia e il disturbo sono gravi, ove rilevanti per l'accertamento dei fatti ovvero per le ricerche di un latitante, i dati
    sono acquisiti previa autorizzazione rilasciata dal giudice con decreto motivato, su richiesta del pubblico ministero o su istanza del
    difensore dell'imputato, della persona sottoposta a indagini, della persona offesa e delle altre parti private» -/
structure Acquisition where
  /-- Within the time for which the data must be stored. -/
  withinStorage : Bool
  sufficientEvidence : Bool
  /-- Greatest term of imprisonment for the crime, in years; a life sentence counts as more. -/
  maximumYears : Nat
  graveThreatOrNuisanceByPhone : Bool
  relevant : Bool
  reasonedOrderOfJudge : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2003:196 art. 132] «I dati acquisiti in violazione delle disposizioni dei commi 3 e 3-bis non possono essere utilizzati.» For the
    urgent order of the prosecutor see `DataAndTransparency.urgentAcquisitionUsable`. -/
def Acquisition.usable (a : Acquisition) : Bool :=
  a.withinStorage && a.sufficientEvidence && (decide (3 ≤ a.maximumYears) || a.graveThreatOrNuisanceByPhone) && a.relevant &&
    a.reasonedOrderOfJudge

/-- By the ordinary way, without a judge the provider's data on a customer's calls are of no use. -/
theorem judge_needed (a : Acquisition) (h : a.reasonedOrderOfJudge = false) : a.usable = false := by simp [Acquisition.usable, h]

/-- Who asks the provider for data in a criminal case. -/
inductive Asker where
  | prosecutor | judicialPolice | another
  deriving DecidableEq, Repr

/-- Whether the provider may be asked, without a judge, for data on the subscriber himself: name, address, payment, number, kind and
    length of the service, but no passwords. [DLGS:2003:196 art. 132] «Le disposizioni di cui ai commi 3 e 3-bis non si applicano
    all'acquisizione dei dati relativi agli abbonati.», «All'acquisizione dei dati relativi agli abbonati provvede il pubblico ministero
    ovvero la polizia giudiziaria, di propria iniziativa o a seguito di delega del pubblico ministero», «ad esclusione di password o altri
    mezzi di autenticazione usati al posto di una password» -/
def subscriberDataByThisWay (a : Asker) (passwords : Bool) : Bool := a != .another && !passwords

/-- Whether an order of paragraph 4-ter, by the minister, the police or the bodies of art. 226, was told to the prosecutor in time, in
    hours from its notification to the provider. [DLGS:2003:196 art. 132] «sono comunicati per iscritto, senza ritardo e comunque entro
    quarantotto ore dalla notifica al destinatario, al pubblico ministero del luogo di esecuzione» -/
def orderToldToProsecutor (inWriting withoutDelay : Bool) (hours : Nat) : Bool := inWriting && withoutDelay && decide (hours ≤ 48)

/-- Whether such an order still binds the provider once the prosecutor has decided (`validated`: `denied` if he did not confirm it).
    [DLGS:2003:196 art. 132] «In caso di mancata convalida, i provvedimenti assunti perdono efficacia.» Before his decision it binds; what a
    late communication does to it is not said. -/
def orderBinds (validated : Finding) : Bool := validated != .denied

/-- Days for which an order to keep and protect data may bind. [DLGS:2003:196 art. 132] «per un periodo non superiore a novanta giorni», «Il
    provvedimento, prorogabile, per motivate esigenze, per una durata complessiva non superiore a sei mesi» -/
def preservationLawful (start firstEnd lastEnd : Date) (reasonsForExtension : Bool) : Bool :=
  decide (firstEnd ≤ start.addDays 90) && decide (firstEnd ≤ lastEnd) &&
    (firstEnd == lastEnd || (reasonsForExtension && decide (lastEnd ≤ start.addMonths 6)))

/-- What the provider does with such an order of paragraph 4-ter. [DLGS:2003:196 art. 132] «deve ottemperarvi senza ritardo, fornendo
    immediatamente all'autorita' richiedente l'assicurazione dell'adempimento», «e' tenuto a mantenere il segreto relativamente all'ordine
    ricevuto e alle attivita' conseguentemente svolte per il periodo indicato dall'autorita'», «si applicano, salvo che il fatto costituisca
    piu' grave reato, le disposizioni dell'articolo 326 del codice penale» -/
def preservationObeyed (withoutDelay assuranceAtOnce customerToldDuringSecrecy : Bool) : Bool :=
  withoutDelay && assuranceAtOnce && !customerToldDuringSecrecy

/-- Telling the customer of the order during the period of secrecy is a breach; the paragraph has no exception. -/
theorem telling_the_customer_is_breach (a b : Bool) : preservationObeyed a b true = false := by simp [preservationObeyed]

/-! ## Fines -/

/-- Provisions of this module whose breach is fined. -/
inductive Provision where
  | minorConsent | minorInformation | crimeData | unusableData | limitsOfRights | deceased (paragraph : Nat) | deviceStorage
  | directoriesConsent | advertising (paragraph : Nat) | trafficData
  /-- Art. 1(7) of L. 5/2018: data of persons in the register passed to others. -/
  | transferOfRegistered
  /-- Art. 1(10) of L. 5/2018: the opposition was not respected. -/
  | oppositionIgnored
  deriving DecidableEq, Repr

/-- Paragraph of art. 83 of the Regulation that sets the fine; `none`: art. 166 does not name the provision.
    [DLGS:2003:196 art. 166] «Sono soggette alla sanzione amministrativa di cui all'articolo 83, paragrafo 4, del Regolamento le violazioni delle
    disposizioni di cui agli articoli 2-quinquies, comma 2,», «92, comma 1, 93, comma 1, 123, comma 4, 128, 129, comma 2, e 132-ter», «Sono soggette
    alla sanzione amministrativa di cui all'articolo 83, paragrafo 5, del Regolamento le violazioni delle disposizioni di cui agli articoli 2-ter,
    2-quinquies, comma 1, 2-sexies, 2-septies, comma 8, 2-octies, 2-terdecies, commi 1, 2, 3 e 4», «122», «130, commi da 1 a 5, 131, 132».
    [L:2018:5 art. 1] «in caso di violazione di uno dei divieti di cui al comma 7, si applica la sanzione amministrativa di cui all'articolo
    166, comma 2, del medesimo codice», «in caso di violazione del diritto di opposizione nelle forme previste dalla presente legge, si
    applica la sanzione amministrativa di cui all'articolo 166, comma 2».
    `none` does not mean that no fine is possible: what the Regulation itself fines is not modelled. -/
def fineParagraph : Provision → Option Nat
  | .minorInformation | .directoriesConsent => some 4
  | .minorConsent | .crimeData | .deviceStorage | .trafficData | .transferOfRegistered | .oppositionIgnored => some 5
  | .deceased n => if 1 ≤ n ∧ n ≤ 4 then some 5 else none
  | .advertising n => if 1 ≤ n ∧ n ≤ 5 then some 5 else none
  | .unusableData | .limitsOfRights => none

end ItalianLaw.Public.PersonalData
