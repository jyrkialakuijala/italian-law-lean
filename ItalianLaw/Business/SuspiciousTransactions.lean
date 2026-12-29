import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Records, reports of suspicious operations, silence and abstention

How long and how data are kept; when an operation is reported, by whom, to whom, and whether it may be carried out; to whom the
report may be told; when the business must be refused; duties of agents of payment institutions, of control bodies, and
internal reports. D.Lgs. 21 November 2007, n. 231, title II, chapters II to VII.

Due diligence itself: `CustomerDueDiligence.lean`, `EnhancedDueDiligence.lean`. Crimes and fines: `AntiLaunderingPenalties.lean`.
These articles do not say that an operation carried out against them is void.

    COVERS DLGS:2007:231 31-48
    LEFT OUT DLGS:2007:231 3: who is bound is in CustomerDueDiligence; only paragraph 8 on market operators is used
    LEFT OUT DLGS:2007:231 33: which aggregate data and how often; the UIF decides
    LEFT OUT DLGS:2007:231 34: use of the data for taxes, and rules on archives that the authorities may adopt
    LEFT OUT DLGS:2007:231 34-bis: the notaries' data base; what notaries must put into it, and by when, is left to a decree; paragraph 12 is in AntiLaunderingPenalties
    LEFT OUT DLGS:2007:231 38: paragraphs 3, 4, 5 and 6, precautions of courts, police and authorities; the crime of paragraph 3-bis is in AntiLaunderingPenalties
    LEFT OUT DLGS:2007:231 40: how the UIF works on the reports; it and the police may ask the reporter for more
    LEFT OUT DLGS:2007:231 41: what authorities tell each other and the reporter; only the ban of paragraph 3 is used
    LEFT OUT DLGS:2007:231 43: rules of the Bank of Italy on the contact point
    LEFT OUT DLGS:2007:231 45: content and technique of the register, access to its reserved section
    LEFT OUT DLGS:2007:231 47: which operations, data and dates, left to instructions of the UIF

The UIF is the financial intelligence unit at the Bank of Italy, the OAM the body that keeps the lists of agents.
The text used is the one in force since 23 July 2026; the rules on the notaries' body (artt. 34-bis, 37) have stood only since then.
Not modelled: the UIF may suspend a suspicious operation for up to five working days ([DLGS:2007:231 art. 6] «puo' sospendere, per un
massimo di cinque giorni lavorativi, operazioni sospette»); to report first does not allow what it has suspended. The fine is in
`AntiLaunderingPenalties.OtherBreach.suspensionIgnored`.
-/

namespace ItalianLaw.Business.SuspiciousTransactions

open ItalianLaw.Core

/-- What a procedure leaves out: the items that are due and not done. A step complies when the list is empty. -/
def missing {α : Type} (due : List α) (done : α → Bool) : List α := due.filter fun a => !done a

theorem missing_nil_iff {α : Type} (due : List α) (done : α → Bool) :
    missing due done = [] ↔ ∀ a ∈ due, done a = true := by
  simp [missing, List.filter_eq_nil_iff]

inductive Duty where
  | dueDiligence
  | records
  | report
  | objectiveData
  deriving DecidableEq, Repr

/-- Whether the duty binds those who manage markets, trading venues, central deposit, settlement or clearing of financial
    instruments. All other bound persons have all four duties, with the exceptions given below and in `CustomerDueDiligence.lean`.
    [DLGS:2007:231 art. 3] «si applicano le disposizioni del presente decreto in materia di segnalazione di operazioni sospette e
    comunicazioni oggettive» -/
def Duty.bindsMarketOperators (d : Duty) : Bool := d == .report || d == .objectiveData

/-! ## Records -/

/-- Last day on which documents, data and information must still be there; `ended`: the day on which the relationship or the
    professional service ended, or the occasional operation was carried out. What has to happen to them afterwards is not said
    here. [DLGS:2007:231 art. 31] «sono conservati per un periodo di 10 anni dalla cessazione del rapporto continuativo, della
    prestazione professionale o dall'esecuzione dell'operazione occasionale» -/
def keepUntil (ended : Date) : Date := plainExpiry ended (.years 10)

/-- Whether deleting on `day` respects the period; a relationship that still runs has no end yet. -/
def mayDelete (ended : Option Date) (day : Date) : Bool :=
  match ended with
  | none => false
  | some e => decide (keepUntil e < day)

/-- A procedure that counts from the single operation of a running account deletes too early, however old the operation is. -/
theorem running_relationship_keeps_all (day : Date) : mayDelete none day = false := rfl

theorem keep_example :
    mayDelete (some ⟨2026, 3, 31⟩) ⟨2036, 3, 31⟩ = false ∧ mayDelete (some ⟨2026, 3, 31⟩) ⟨2036, 4, 1⟩ = true := by decide

/-- What must be kept, and what the records must allow to reconstruct. -/
inductive Record where
  /-- [DLGS:2007:231 art. 31] «copia dei documenti acquisiti in occasione dell'adeguata verifica della clientela» -/
  | dueDiligenceCopies
  /-- [DLGS:2007:231 art. 31] «l'originale ovvero copia avente efficacia probatoria ai sensi della normativa vigente, delle
      scritture e registrazioni inerenti le operazioni» -/
  | operationsWithProof
  /-- For relationships and engagements.
      [DLGS:2007:231 art. 31] «la data di instaurazione del rapporto continuativo o del conferimento dell'incarico» -/
  | startDate
  /-- [DLGS:2007:231 art. 31] «del cliente, del titolare effettivo e dell'esecutore e le informazioni sullo scopo e la natura del
      rapporto o della prestazione» -/
  | identityAndPurpose
  /-- [DLGS:2007:231 art. 31] «la data, l'importo e la causale dell'operazione; d) i mezzi di pagamento utilizzati» -/
  | dateAmountReason | meansOfPayment
  /-- [DLGS:2007:231 art. 31] «la consultazione, ove effettuata, dei registri di cui all'articolo 21» -/
  | registerConsultation
  deriving DecidableEq, Repr

def recordsMissing (occasional registerConsulted : Bool) (done : Record → Bool) : List Record :=
  missing ([.dueDiligenceCopies, .operationsWithProof, .identityAndPurpose, .dateAmountReason, .meansOfPayment] ++
    (if occasional then [] else [.startDate]) ++ (if registerConsulted then [.registerConsultation] else [])) done

/-- What the system of storage must ensure. -/
inductive Storage where
  /-- [DLGS:2007:231 art. 32] «esclusivamente per le finalita' di cui al presente decreto» -/
  | personalDataAndPurpose
  /-- [DLGS:2007:231 art. 32] «prevenire qualsiasi perdita dei dati e delle informazioni ed essere idonee a garantire la
      ricostruzione dell'operativita' o attivita' del cliente» -/
  | noLoss | reconstruction
  /-- [DLGS:2007:231 art. 32] «l'indicazione esplicita dei soggetti legittimati ad alimentare il sistema di conservazione e accedere
      ai dati» -/
  | namedUsers
  /-- [DLGS:2007:231 art. 32] «l'accessibilita' completa e tempestiva ai dati e alle informazioni» -/
  | accessOfAuthorities
  /-- [DLGS:2007:231 art. 32] «l'integrita' dei dati e delle informazioni e la non alterabilita' dei medesimi successivamente alla
      loro acquisizione» -/
  | unalterable
  /-- [DLGS:2007:231 art. 32] «la trasparenza, la completezza e la chiarezza dei dati e delle informazioni nonche' il mantenimento
      della storicita' dei medesimi» -/
  | clearAndHistorical
  /-- Only if storage is left to a separate service centre; the bound entity stays responsible.
      [DLGS:2007:231 art. 32] «ferma restando la responsabilita' del soggetto obbligato e purche' sia assicurato a quest'ultimo
      l'accesso diretto e immediato al sistema di conservazione» -/
  | directAccessToServiceCentre
  deriving DecidableEq, Repr

/-- `notaryCustody`: custody of the documents at a notary, with his registers and the description of the means of payment: suitable by
    law. A client file is suitable only if it conforms to artt. 31 and 32, so for it the list holds.
    [DLGS:2007:231 art. 34] «Il fascicolo del cliente, conforme a quanto prescritto dagli articoli 31 e 32, e la custodia dei
    documenti, delle attestazioni e degli atti presso il notaio nonche' la tenuta dei repertori notarili», «costituiscono idonea
    modalita' di conservazione dei dati e delle informazioni» -/
def storageMissing (notaryCustody serviceCentre : Bool) (done : Storage → Bool) : List Storage :=
  if notaryCustody then [] else
    missing ([.personalDataAndPurpose, .noLoss, .reconstruction, .namedUsers, .accessOfAuthorities, .unalterable,
      .clearAndHistorical] ++ if serviceCentre then [.directAccessToServiceCentre] else []) done

/-- Last day to acquire the data, from the start, change or end of the relationship or service, or from the operation.
    [DLGS:2007:231 art. 32] «E' considerata tempestiva l'acquisizione conclusa entro trenta giorni dall'instaurazione del rapporto
    continuativo o dal conferimento dell'incarico per lo svolgimento della prestazione professionale, dall'esecuzione
    dell'operazione o della prestazione professionale, dalla variazione e dalla chiusura del rapporto continuativo o della
    prestazione professionale» -/
def acquireBy (event : Date) : Date := plainExpiry event (.days 30)

/-- Kinds of intermediary that art. 33 tells apart. -/
inductive Intermediary where
  | stockBroker | insuranceIntermediary | microcredit | creditGuaranteeBody | financialAdviser
  /-- Banks, institutions of payment, investment firms, managers, insurers and all others of art. 3(2). -/
  | otherIntermediary
  /-- Trust company outside the list of art. 106 of the banking act. -/
  | trustCompany
  /-- Any other bound person. -/
  | notIntermediary
  deriving DecidableEq, Repr

/-- Whether aggregate data go to the UIF.
    [DLGS:2007:231 art. 33] «ad esclusione di quelli di cui all'articolo 3, comma 2», «lettere i), o), p), q) e v)», «nonche' le
    societa' fiduciarie di cui all'articolo 3, comma 3, lettera a), trasmettono alla UIF dati aggregati concernenti la propria
    operativita'» -/
def Intermediary.sendsAggregateData (i : Intermediary) : Bool := i == .otherIntermediary || i == .trustCompany

/-! ## The report -/

/-- Whether the use of cash is an element of suspicion, also below the limit on cash; an element, not yet the suspicion.
    [DLGS:2007:231 art. 35] «Il ricorso frequente o ingiustificato ad operazioni in contante, anche se non eccedenti la soglia di cui
    all'articolo 49 e, in particolare, il prelievo o il versamento in contante di importi non coerenti con il profilo di rischio
    del cliente, costituisce elemento di sospetto.» -/
def cashIsElement (frequent unjustified againstProfile : Bool) : Bool := frequent || unjustified || againstProfile

/-- Why an operation may come before the report. -/
inductive Urgency where
  | none
  | legalDutyToReceive
  | cannotBePutOff
  | delayHampersInquiry
  deriving DecidableEq, Repr

inductive Order where
  /-- Reported first, or reported and never carried out. -/
  | reportFirst (withoutDelay : Bool)
  | operationFirst (uifToldAtOnce : Bool)
  | neverReported
  deriving DecidableEq, Repr

/-- Whether the handling of an operation complies. `suspicion`: they know, suspect, or have reasonable grounds to suspect, that
    laundering or financing of terrorism is going on, was done or attempted, or that the funds come from crime. `privileged`: a
    professional had the information from the client, or about him, while examining his legal position or defending or
    representing him in or about proceedings.
    [DLGS:2007:231 art. 35] «prima di compiere l'operazione, inviano senza ritardo alla UIF, una segnalazione di operazione sospetta
    quando sanno, sospettano o hanno motivi ragionevoli per sospettare che siano in corso o che siano state compiute o tentate
    operazioni di riciclaggio o di finanziamento del terrorismo o che comunque i fondi, indipendentemente dalla loro entita',
    provengano da attivita' criminosa»
    [DLGS:2007:231 art. 35] «non compiono l'operazione fino al momento in cui non hanno provveduto ad effettuare la segnalazione di
    operazione sospetta. Sono fatti salvi i casi in cui l'operazione debba essere eseguita in quanto sussiste un obbligo di legge
    di ricevere l'atto ovvero nei casi in cui l'esecuzione dell'operazione non possa essere rinviata tenuto conto della normale
    operativita' ovvero nei casi in cui il differimento dell'operazione possa ostacolare le indagini. In dette ipotesi, i soggetti
    obbligati, dopo aver ricevuto l'atto o eseguito l'operazione, ne informano immediatamente la UIF.»
    [DLGS:2007:231 art. 35] «L'obbligo di segnalazione delle operazioni sospette non si applica ai professionisti per le informazioni
    che essi ricevono da un loro cliente o ottengono riguardo allo stesso nel corso dell'esame della posizione giuridica o
    dell'espletamento dei compiti di difesa o di rappresentanza»
    `replaced`: an objective communication was sent, and the UIF has said expressly that in this case it excludes the report.
    [DLGS:2007:231 art. 47] «individua espressamente le ipotesi in cui l'invio di una comunicazione oggettiva esclude l'obbligo di
    segnalazione di operazione sospetta» -/
def reportComplies (suspicion : Finding) (privileged replaced : Bool) (urgency : Urgency) (o : Order) : Option Bool :=
  if privileged || replaced || (match o with
    | .reportFirst withoutDelay => withoutDelay
    | .operationFirst told => urgency != .none && told
    | .neverReported => false) then some true
  else suspicion.decide false true

/-- No amount is too small and no urgency excuses silence: with a suspicion somebody has to tell the UIF. -/
theorem urgency_is_no_excuse_for_silence (u : Urgency) :
    reportComplies .established false false u .neverReported = some false ∧
    reportComplies .established false false u (.operationFirst false) = some false := by
  cases u <;> decide

/-- A practice of carrying out first and reporting afterwards is a breach unless one of the three cases is there. -/
theorem operation_first_needs_a_case (told : Bool) (u : Urgency)
    (h : reportComplies .established false false u (.operationFirst told) = some true) : u ≠ .none ∧ told = true := by
  cases u <;> cases told <;> revert h <;> decide

/-- [DLGS:2007:231 art. 35] «contenente i dati, le informazioni, la descrizione delle operazioni ed i motivi del sospetto, e
    collaborano con la UIF, rispondendo tempestivamente alla richiesta di ulteriori informazioni» -/
inductive ReportItem where
  | data | description | reasons | promptAnswers
  deriving DecidableEq, Repr

def reportItemsMissing (done : ReportItem → Bool) : List ReportItem :=
  missing [.data, .description, .reasons, .promptAnswers] done

/-- Whether a clause or rule of secrecy can be held against a report made in good faith, or liability follow from it. `none`: in
    bad faith the article says nothing.
    [DLGS:2007:231 art. 35] «effettuate in buona fede dai soggetti obbligati, dai loro dipendenti o amministratori ai fini della
    segnalazione di operazioni sospette, non costituiscono violazione di eventuali restrizioni alla comunicazione di informazioni
    imposte in sede contrattuale o da disposizioni legislative, regolamentari o amministrative. Le medesime comunicazioni non
    comportano responsabilita' di alcun tipo» -/
def reporterLiable (goodFaith : Bool) : Option Bool := if goodFaith then some false else none

/-! ## Who reports to whom -/

inductive Reporter where
  /-- Head of a branch, office or other unit that deals with the clients of an intermediary or other financial operator. -/
  | branchHead
  /-- The holder of the competent function, the legal representative or the delegate, after examining what came in. -/
  | competentFunction (founded : Bool)
  /-- Insurance intermediary of art. 3(2)(o). -/
  | insuranceIntermediary (broker referenceIntermediaryKnown : Bool)
  /-- Agent in financial activity of art. 3(3)(c). -/
  | agentInFinancialActivity
  | creditMediator
  /-- Agent or affiliate of art. 1(2)(nn). `foreignWithoutBranch`: works here for an institution of another Member State. -/
  | paymentAgent (foreignWithoutBranch : Bool)
  | professional
  /-- Partner responsible for an audit. -/
  | auditPartner
  deriving DecidableEq, Repr

inductive Addressee where
  | competentFunctionOfTheFirm
  | functionOfThePrincipal
  | referenceIntermediary
  | centralContactPoint
  | uif
  /-- Directly the UIF, or the professional body, which passes the report on. -/
  | uifOrProfessionalBody
  /-- The report is not found well-founded and stays inside. -/
  | nobody
  deriving DecidableEq, Repr

/-- To whom the report or the information goes.
    [DLGS:2007:231 art. 36] «ha l'obbligo di comunicare, senza ritardo, le operazioni di cui all'articolo 35 al titolare della
    competente funzione o al legale rappresentante o ad altro soggetto all'uopo delegato»
    [DLGS:2007:231 art. 36] «adempiono all'obbligo di segnalazione trasmettendo la segnalazione al titolare della competente
    funzione, al legale rappresentate o ad altro soggetto all'uopo delegato dell'intermediario mandante o di riferimento»
    [DLGS:2007:231 art. 36] «qualora non sia individuabile un intermediario di riferimento e i mediatori creditizi di cui all'articolo
    128-sexies TUB, inviano la segnalazione direttamente alla UIF»
    [DLGS:2007:231 art. 36] «al punto di contatto centrale ogni circostanza e informazione rilevante»
    [DLGS:2007:231 art. 36] «qualora le ritenga fondate alla luce dell'insieme degli elementi a propria disposizione e delle evidenze
    desumibili dai dati e dalle informazioni conservati, le trasmette alla UIF, prive del nominativo del segnalante»
    [DLGS:2007:231 art. 37] «direttamente alla UIF ovvero, ai sensi dell'articolo 11, comma 4, agli organismi di autoregolamentazione»
    [DLGS:2007:231 art. 37] «ha l'obbligo di trasmettere senza ritardo la segnalazione di operazione sospetta al titolare della
    competente funzione, al legale rappresentante o a un suo delegato»
    Notaries use a body of their own for the evaluation, but answer themselves.
    [DLGS:2007:231 art. 37] «Fermo restando quanto previsto ai commi 1 e 2 del presente articolo, i notai»
    [DLGS:2007:231 art. 37] «Resta ferma in ogni caso la responsabilita' del notaio per l'inadempimento dell'obbligo di segnalazione»
    [DLGS:2007:231 art. 34-bis] «I notai restano in ogni caso pienamente responsabili dell'adempimento diretto degli obblighi» -/
def Reporter.addressee : Reporter → Addressee
  | .branchHead | .auditPartner => .competentFunctionOfTheFirm
  | .competentFunction founded => if founded then .uif else .nobody
  | .insuranceIntermediary broker known => if broker && !known then .uif else .functionOfThePrincipal
  | .agentInFinancialActivity => .functionOfThePrincipal
  | .creditMediator => .uif
  | .paymentAgent foreign => if foreign then .centralContactPoint else .referenceIntermediary
  | .professional => .uifOrProfessionalBody

/-- Whether a transmission complies: right addressee, without delay, and without the reporter's name where it goes on from the
    competent function or the professional body to the UIF.
    [DLGS:2007:231 art. 37] «provvedono senza ritardo a trasmetterla integralmente alla UIF, priva del nominativo del segnalante»
    [DLGS:2007:231 art. 38] «adottano tutte le misure idonee ad assicurare la riservatezza dell'identita' delle persone che
    effettuano la segnalazione» -/
def transmissionComplies (r : Reporter) (to : Addressee) (withoutDelay nameRemoved : Bool) : Bool :=
  to == r.addressee && withoutDelay && (match r with | .competentFunction true => nameRemoved | _ => true)

/-- An employee's name in the report to the UIF is a breach. -/
theorem name_never_forwarded (to : Addressee) (d : Bool) :
    transmissionComplies (.competentFunction true) to d false = false := by
  simp [transmissionComplies]

/-- Whether intermediaries and other financial operators have procedures to examine operations that use the data kept.
    [DLGS:2007:231 art. 36] «si avvalgono, anche mediante l'ausilio di strumenti informatici e telematici, di procedure di esame delle
    operazioni che tengano conto, tra le altre, delle evidenze evincibili dall'analisi dei dati e dalle informazioni conservati» -/
def examinationProcedureComplies (exists_ usesStoredData : Bool) : Bool := exists_ && usesStoredData

/-! ## Silence -/

inductive Disclosure where
  /-- To the client concerned or to a third person: also that more information was asked, or that inquiries exist or are likely. -/
  | clientOrThird
  /-- Provided for by the decree itself, such as the ways of artt. 36 and 37. -/
  | providedByTheDecree
  /-- To the supervisory authority or the Guardia di finanza in their controls, or for investigation. -/
  | authority
  /-- Between banking and financial intermediaries of the same group. -/
  | sameGroup
  /-- Between such an intermediary and its branch or majority-controlled subsidiary in a third country. -/
  | unitInThirdCountry (followsAdequateGroupPolicy : Bool)
  /-- Between professionals who work in associated form, as employees or collaborators, also in third countries. -/
  | samePractice (equivalentMeasures : Bool)
  /-- About the same client or operation, between two of those involved. `sameKind`: both intermediaries, or both professionals;
      `equivalentCountry`: each belongs to a Member State or to a third country with equivalent duties. -/
  | sameClientOrOperation (sameKind equivalentCountry dataRulesKept : Bool)
  /-- A professional tries to dissuade the client from an illegal activity. -/
  | professionalDissuades
  deriving DecidableEq, Repr

/-- Whether the disclosure is allowed. The ban binds whoever knows of the report, and covers also what the authorities tell back.
    [DLGS:2007:231 art. 39] «Fuori dai casi previsti dal presente decreto, e' fatto divieto ai soggetti tenuti alla segnalazione di
    un'operazione sospetta e a chiunque ne sia comunque a conoscenza, di dare comunicazione al cliente interessato o a terzi
    dell'avvenuta segnalazione, dell'invio di ulteriori informazioni richieste dalla UIF o dell'esistenza ovvero della probabilita'
    di indagini o approfondimenti in materia di riciclaggio o di finanziamento del terrorismo.»
    [DLGS:2007:231 art. 39] «non si estende alla comunicazione effettuata alle autorita' di vigilanza di settore»
    [DLGS:2007:231 art. 39] «a condizione che appartengano allo stesso gruppo, ovvero tra tali intermediari e le loro succursali e
    filiazioni controllate a maggioranza e situate in Paesi terzi, a condizione che le medesime succursali e filiazioni si
    conformino a politiche e procedure di gruppo»
    [DLGS:2007:231 art. 39] «a condizione che questi applichino misure equivalenti»
    [DLGS:2007:231 art. 39] «il divieto di cui al comma 1 non impedisce la comunicazione tra gli intermediari o tra i professionisti in
    questione, a condizione che appartengano ad uno Stato membro o siano situati in un Paese terzo che impone obblighi equivalenti a
    quelli previsti dal presente decreto legislativo, fermo restando quanto stabilito dagli articoli 42, 43 e 44 del Codice in
    materia di protezione dei dati personali»
    [DLGS:2007:231 art. 39] «Il tentativo del professionista di dissuadere il cliente dal porre in atto un'attivita' illegale non
    costituisce violazione del divieto»
    [DLGS:2007:231 art. 41] «Il flusso di ritorno delle informazioni e' sottoposto allo stesso divieto di comunicazione ai clienti o ai
    terzi previsto dall'articolo 39.» -/
def Disclosure.allowed : Disclosure → Bool
  | .clientOrThird => false
  | .providedByTheDecree | .authority | .sameGroup | .professionalDissuades => true
  | .unitInThirdCountry policy => policy
  | .samePractice measures => measures
  | .sameClientOrOperation sameKind country data => sameKind && country && data

/-- A bank and the client's accountant may not tell each other of a report, even about the same operation. -/
theorem bank_and_accountant_stay_silent (c d : Bool) : (Disclosure.sameClientOrOperation false c d).allowed = false := by
  cases c <;> cases d <;> rfl

/-- For what information shared about the same client or operation may be used.
    [DLGS:2007:231 art. 39] «possono essere utilizzate esclusivamente ai fini di prevenzione del riciclaggio o del finanziamento del
    terrorismo» -/
def sharedInformationUseAllowed (otherPurposeToo : Bool) : Bool := !otherPurposeToo

/-! ## Abstention -/

structure Obstacle where
  /-- Identity of client or owner, or purpose and nature, objectively cannot be ascertained. -/
  dueDiligenceImpossible : Bool
  /-- A party, directly or not, is a trust company, a trust, an anonymous company or one controlled through bearer shares, seated
      in a third country at high risk; or another legal entity there whose beneficial owner cannot be identified and checked. -/
  opaqueEntityInHighRiskCountry : Bool
  /-- A professional examines the legal position of the client, or defends or represents him in or about proceedings. -/
  legalPositionOrDefence : Bool
  /-- The law obliges to receive the deed. -/
  legalDutyToReceive : Bool
  deriving DecidableEq, Repr

inductive Conduct where
  | mayProceed
  /-- Neither start nor carry out nor go on; consider a report. -/
  | abstainAndConsiderReport
  /-- Neither start nor carry out, and end what already runs; see also `mustConsiderReport`. -/
  | abstainAndEnd
  /-- Receive the deed and tell the UIF at once. -/
  | receiveAndInform
  deriving DecidableEq, Repr

/-- What the bound entity must do.
    [DLGS:2007:231 art. 42] «si astengono dall'instaurare, eseguire ovvero proseguire il rapporto, la prestazione professionale e le
    operazioni e valutano se effettuare una segnalazione di operazione sospetta alla UIF»
    [DLGS:2007:231 art. 42] «pongono fine al rapporto continuativo o alla prestazione professionale gia' in essere di cui siano,
    direttamente o indirettamente, parte societa' fiduciarie, trust, societa' anonime o controllate attraverso azioni al portatore
    aventi sede in Paesi terzi ad alto rischio»
    [DLGS:2007:231 art. 42] «I professionisti sono esonerati dall'obbligo di cui al comma 1, limitatamente ai casi in cui esaminano la
    posizione giuridica del loro cliente»
    [DLGS:2007:231 art. 42] «E' fatta in ogni caso salva l'applicazione dell'articolo 35, comma 2, nei casi in cui l'operazione debba
    essere eseguita in quanto sussiste un obbligo di legge di ricevere l'atto.»
    [DLGS:2007:231 art. 35] «dopo aver ricevuto l'atto o eseguito l'operazione, ne informano immediatamente la UIF» -/
def Obstacle.conduct (o : Obstacle) : Conduct :=
  if (o.dueDiligenceImpossible && !o.legalPositionOrDefence) || o.opaqueEntityInHighRiskCountry then
    if o.legalDutyToReceive then .receiveAndInform
    else if o.opaqueEntityInHighRiskCountry then .abstainAndEnd
    else .abstainAndConsiderReport
  else .mayProceed

/-- Whether the entity must keep away from the business. -/
def mustAbstain (o : Obstacle) : Bool := o.conduct == .abstainAndConsiderReport || o.conduct == .abstainAndEnd

/-- Whether the entity must consider a report of suspicion, whatever else it does: when due diligence is impossible, also where the
    client is an opaque entity too.
    [DLGS:2007:231 art. 42] «e valutano se effettuare una segnalazione di operazione sospetta alla UIF» -/
def mustConsiderReport (o : Obstacle) : Bool := o.dueDiligenceImpossible && !o.legalPositionOrDefence

/-- Every client whose due diligence fails outside the exemption is either refused, or received by legal duty and told to the UIF. -/
theorem failed_check_never_proceeds (o : Obstacle) (h : mustConsiderReport o = true) : o.conduct ≠ .mayProceed := by
  have h' : (o.dueDiligenceImpossible && !o.legalPositionOrDefence) = true := h
  simp only [Obstacle.conduct, h', Bool.true_or, ite_true]
  split
  · decide
  · split <;> decide

/-- The defence of a client lifts the duty to abstain for a missing identity, not the one about opaque entities. -/
theorem defence_does_not_cover_opaque_entities (i : Bool) :
    mustAbstain ⟨i, false, true, false⟩ = false ∧ mustAbstain ⟨i, true, true, false⟩ = true := by
  cases i <;> decide

/-! ## Agents and affiliates of payment and electronic money institutions -/

/-- What the institution's procedures for its agents and affiliates of art. 1(2)(nn) must have. -/
inductive AgentControl where
  /-- [DLGS:2007:231 art. 43] «l'individuazione, la messa a disposizione e l'aggiornamento di standard e pratiche di riferimento» -/
  | standards
  /-- [DLGS:2007:231 art. 43] «l'adozione di specifici programmi di formazione» -/
  | training
  /-- [DLGS:2007:231 art. 43] «l'individuazione, la verifica del possesso e il controllo sulla permanenza», «di requisiti
      reputazionali» -/
  | reputation
  /-- [DLGS:2007:231 art. 43] «la verifica e il controllo dei comportamenti» -/
  | checksOnConduct
  /-- [DLGS:2007:231 art. 43] «meccanismi di immediata estinzione del rapporto di convenzionamento o del mandato a fronte del venir
      meno dei requisiti di cui alla lettera c) ovvero di gravi o ripetute infrazioni» -/
  | immediateTermination
  /-- Only for an institution of another Member State without a branch here that uses agents or affiliates.
      [DLGS:2007:231 art. 43] «designano un punto di contatto centrale in Italia attraverso cui assolvono agli obblighi» -/
  | centralContactPoint
  deriving DecidableEq, Repr

def agentControlsMissing (foreignWithoutBranch : Bool) (done : AgentControl → Bool) : List AgentControl :=
  missing ([.standards, .training, .reputation, .checksOnConduct, .immediateTermination] ++
    if foreignWithoutBranch then [.centralContactPoint] else []) done

/-- Whether a provider of crypto services of another Member State, without a branch here and working through other authorized
    providers or infrastructure such as automatic counters, needs a contact point.
    [DLGS:2007:231 art. 45-bis] «si applica a partire dalla adozione delle norme tecniche di regolamentazione da parte della
    Commissione europea»; whether they are adopted is an input. -/
def cryptoContactPointDue (foreignWithoutBranch usesOthersHere standardsAdopted : Bool) : Bool :=
  foreignWithoutBranch && usesOthersHere && standardsAdopted

/-- What the agent is asked to do. -/
inductive AgentPayment where
  | ordinary
  /-- Occasional operation of money remittance. -/
  | remittance
  /-- Taxes or fines for public administrations, or the price of goods and services of public utility. -/
  | taxOrUtility (printedDataAndNoManualChange : Bool)
  /-- Payment slips, under an outsourcing contract, through persons who may not promote or conclude contracts on payment
      services. `printedDataAndNoManualChange`: the slip bears the data in print, and the terminal allows no manual change. -/
  | paymentSlip (printedDataAndNoManualChange : Bool)
  deriving DecidableEq, Repr

/-- Whether the duties of the agent under art. 44(1) apply.
    [DLGS:2007:231 art. 44] «non si applicano al pagamento di tributi o sanzioni in favore di pubbliche amministrazioni o al pagamento
    del corrispettivo per la fruizione di beni e servizi di pubblica utilita' nonche' al servizio di pagamento di bollettini, erogato
    dai prestatori di servizi di pagamento, sulla base di un contratto di esternalizzazione, tramite soggetti non abilitati alla
    promozione e alla conclusione di contratti aventi a oggetto servizi di pagamento, purche' risultino soddisfatte le seguenti
    condizioni»
    [DLGS:2007:231 art. 44] «il terminale dell'operatore incaricato non consenta in alcun modo di effettuare interventi manuali»
    `none` for taxes and utilities without the conditions: these can be read with the whole list or with the slips alone. For the
    slips alone speaks the first condition, on what is printed on the slip; for the whole list, that they stand at its end after a
    comma, as conditions of all that precedes. A procedure that relies on the exemption without them is not covered by clear words. -/
def agentDutiesApply : AgentPayment → Option Bool
  | .ordinary | .remittance => some true
  | .taxOrUtility conditions => if conditions then some false else none
  | .paymentSlip conditions => some !conditions

/-- What the agent must do where art. 44(1) applies; the time for sending is in `dataSentInTime`. -/
inductive AgentStep where
  /-- [DLGS:2007:231 art. 44] «acquisiscono i dati identificativi del cliente, dell'esecutore e del titolare effettivo e trasmettono
      una comunicazione contenente i dati acquisiti» -/
  | dataAcquired | dataSent
  /-- [DLGS:2007:231 art. 44] «conservano, per un periodo di 12 mesi, i dati acquisiti» -/
  | dataKept
  /-- If there are any. [DLGS:2007:231 art. 44] «ogni circostanza e informazione rilevante, ai fini della valutazione, da parte di
      questi ultimi, in ordine all'inoltro di una segnalazione di operazione sospetta» -/
  | circumstancesTold
  deriving DecidableEq, Repr

def agentStepsMissing (relevantCircumstances : Bool) (done : AgentStep → Bool) : List AgentStep :=
  missing ([.dataAcquired, .dataSent, .dataKept] ++ if relevantCircumstances then [.circumstancesTold] else []) done

inductive Sent where
  | beforeExecution
  | after (day : Date)
  deriving DecidableEq, Repr

/-- Whether the data of client, executor and owner went in time to the institution (or to the contact point).
    [DLGS:2007:231 art. 44] «entro 20 giorni dall'effettuazione dell'operazione»
    [DLGS:2007:231 art. 44] «in caso di operazioni occasionali attinenti al servizio di rimessa di denaro»
    [DLGS:2007:231 art. 44] «la comunicazione e' inviata prima della relativa esecuzione, quale che sia l'importo dell'operazione» -/
def dataSentInTime (remittance : Bool) (operation : Date) : Sent → Bool
  | .beforeExecution => true
  | .after day => !remittance && decide (day ≤ plainExpiry operation (.days 20))

/-- For a remittance no later day is good, whatever the amount. -/
theorem remittance_only_before (operation day : Date) : dataSentInTime true operation (.after day) = false := rfl

/-- Months for which the agent keeps the data; the institution keeps them for ten years (`keepUntil`). From which day the twelve
    months run is not said. [DLGS:2007:231 art. 44] «conservano, per un periodo di 12 mesi, i dati acquisiti» -/
def agentKeepsMonths : Nat := 12

/-- What the contract with the agent or affiliate must state expressly. What follows from an omission for the contract itself is not
    said. -/
inductive AgentClause where
  /-- [DLGS:2007:231 art. 44] «gli adempimenti cui i soggetti convenzionati e gli agenti sono tenuti in occasione dell'identificazione
      di cui al comma 1, lettera a), e le modalita' di adempimento dei medesimi, l'indicazione dei tempi entro cui le informazioni
      sono trasmesse» -/
  | identificationDuties | timesOfTransmission
  /-- [DLGS:2007:231 art. 44] «la responsabilita' ascrivibile al soggetto convenzionato o all'agente per l'inosservanza dei termini» -/
  | liability
  /-- [DLGS:2007:231 art. 44] «le modalita' di conservazione dei dati acquisiti idonee a garantire» -/
  | storage
  /-- [DLGS:2007:231 art. 44] «le modalita' e tempi di invio della comunicazione di cui al comma 1, lettera c)» -/
  | reportsOfCircumstances
  deriving DecidableEq, Repr

def agentClausesMissing (written : AgentClause → Bool) : List AgentClause :=
  missing [.identificationDuties, .timesOfTransmission, .liability, .storage, .reportsOfCircumstances] written

/-- Months between two communications of the list of agents to the OAM.
    [DLGS:2007:231 art. 45] «con cadenza semestrale, per l'annotazione in apposito registro pubblico informatizzato» -/
def agentListEveryMonths : Nat := 6

/-- Last day to tell the OAM that an agent was dismissed for the reasons of art. 43(2)(e).
    [DLGS:2007:231 art. 45] «l'intervenuta cessazione del rapporto di convenzionamento o del mandato, per motivi non commerciali, entro
    trenta giorni dall'estinzione del rapporto» -/
def dismissalNoticeDue (ended : Date) : Date := plainExpiry ended (.days 30)

/-! ## Control bodies, periodic data, internal reports -/

/-- What a member of the board of auditors or of a like body comes across. -/
inductive Discovery where
  | potentiallySuspiciousOperation
  /-- Facts that may be grave, repeated, systematic or multiple violations. -/
  | seriousViolations
  deriving DecidableEq, Repr

inductive Recipient where
  | legalRepresentative
  | authorities
  deriving DecidableEq, Repr

/-- To whom he must tell it, without delay.
    [DLGS:2007:231 art. 46] «comunicare, senza ritardo, al legale rappresentante o a un suo delegato le operazioni potenzialmente
    sospette»
    [DLGS:2007:231 art. 46] «comunicare, senza ritardo, alle autorita' di vigilanza di settore e alle amministrazioni e organismi
    interessati, in ragione delle rispettive attribuzioni, i fatti che possono integrare violazioni gravi o ripetute o sistematiche o
    plurime» -/
def Discovery.recipient : Discovery → Recipient
  | .potentiallySuspiciousOperation => .legalRepresentative
  | .seriousViolations => .authorities

/-- Whether a member of a control body did so. He must also watch over the observance of the decree; how is not said.
    [DLGS:2007:231 art. 46] «vigilano sull'osservanza delle norme di cui al presente decreto»
    He has no duties of due diligence, records and reports of his own.
    [DLGS:2007:231 art. 46] «sono esonerati dagli obblighi di cui al Titolo II, capi I, II e III» -/
def controlBodyComplies (d : Discovery) (to : Recipient) (withoutDelay : Bool) : Bool := to == d.recipient && withoutDelay

/-- Whether periodic data on operations at risk, as named by the UIF, are sent. They do not take the place of a report, except where
    the UIF says so (`reportComplies`).
    [DLGS:2007:231 art. 47] «Fermi gli obblighi di cui al Titolo II, Capo III, i soggetti obbligati trasmettono alla UIF, con cadenza
    periodica, dati e informazioni individuati in base a criteri oggettivi» -/
def objectiveDataComplies (namedByUif sent : Bool) : Bool := !namedByUif || sent

/-- What the procedure for internal reports of violations must guarantee. -/
inductive InternalReport where
  /-- [DLGS:2007:231 art. 48] «la tutela della riservatezza dell'identita' del segnalante e del presunto responsabile delle violazioni,
      ferme restando le regole che disciplinano le indagini» -/
  | confidentiality
  /-- [DLGS:2007:231 art. 48] «contro condotte ritorsive, discriminatorie o comunque sleali» -/
  | noRetaliation
  /-- [DLGS:2007:231 art. 48] «uno specifico canale di segnalazione, anonimo e indipendente, proporzionato alla natura e alle dimensioni
      del soggetto obbligato» -/
  | anonymousChannel
  deriving DecidableEq, Repr

def internalReportsMissing (done : InternalReport → Bool) : List InternalReport :=
  missing [.confidentiality, .noRetaliation, .anonymousChannel] done

/-- Whether the name of who reported inside may be revealed.
    [DLGS:2007:231 art. 48] «puo' essere rivelata solo con il suo consenso o quando la conoscenza sia indispensabile per la difesa del
    segnalato» -/
def internalReporterMayBeNamed (consent indispensableForDefence : Bool) : Bool := consent || indispensableForDefence

/-- Whether the internal report by itself breaks the contract with the bound entity.
    [DLGS:2007:231 art. 48] «non costituisce, di per se', violazione degli obblighi derivanti dal rapporto contrattuale» -/
def internalReportBreaksContract : Bool := false

end ItalianLaw.Business.SuspiciousTransactions
