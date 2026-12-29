import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Mediation in civil and commercial disputes

D.Lgs. 4 March 2010, n. 28, artt. 1 to 14, with the changes of D.Lgs. 149/2022 and D.Lgs. 216/2024: when mediation must be tried before or
during a case, what a mediation clause in a contract does, before which body, how long it lasts, who must be there, what stays secret, the
proposal of the mediator, what the mediator himself may not do, how the agreement is made and enforced, and what it costs to stay away or to refuse.

Other procedures that count in place of mediation are only named (`Alternative`). For insurance disputes see
`Business.InsuranceDistribution.mediationStillNeeded`, for the system for investors `Business.InvestmentContracts.settlementOpenTo`, for that
of banks Business/LendingFunds.lean. Arbitration is in Public/Arbitration.lean, the settlement contract in Civil/Settlement.lean. A
broker (*mediatore*) of business deals is something else: Business/Agency.lean.

    COVERS DLGS:2010:28 1-14
    LEFT OUT DLGS:2010:28 1: definitions, used where needed
    LEFT OUT DLGS:2010:28 5: which urgent measures and entries in the land register remain possible is only stated, not modelled
    LEFT OUT DLGS:2010:28 2: voluntary negotiations and the complaint procedures of service charters stay possible
    LEFT OUT DLGS:2010:28 5-quinquies: training and assessment of judges, statistics
    LEFT OUT DLGS:2010:28 7: the time of mediation does not count for the reasonable length of the trial
    LEFT OUT DLGS:2010:28 8-bis: how digital documents are signed, sent and kept
    LEFT OUT DLGS:2010:28 11-bis: liability of officials of public bodies who sign, by reference to L. 20/1994
    LEFT OUT DLGS:2010:28 14: who replaces a mediator at the request of a party
    LEFT OUT DLGS:2010:28 16, 17: cited only for the register, the tax and the fee of the first meeting; amounts of the fees are in a decree

The terms are not terms for acts of the trial: `plainExpiry`. None of them moves past a holiday by a word of the decree.
-/

namespace ItalianLaw.Public.Mediation

open ItalianLaw.Core

/-- What may be brought to mediation. [DLGS:2010:28 art. 2] «per la conciliazione di una controversia civile e commerciale vertente su diritti
    disponibili» -/
def mediable (civilOrCommercial disposableRights : Bool) : Bool := civilOrCommercial && disposableRights

/-- Whether the rules of procedure of the body, chosen by the parties, contain what they must. Otherwise the procedure is free of form.
    [DLGS:2010:28 art. 3] «Il regolamento deve in ogni caso garantire la riservatezza del procedimento ai sensi dell'articolo 9, nonche' modalita' di
    nomina del mediatore che ne assicurano l'imparzialita', l'indipendenza e l'idoneita'», «Gli atti del procedimento di mediazione non sono
    soggetti a formalita'.» -/
def rulesOfBodyFit (confidentiality impartialAppointment : Bool) : Bool := confidentiality && impartialAppointment

/-! ## When mediation must be tried -/

/-- Subject of the dispute, in the order of [DLGS:2010:28 art. 5] «condominio, diritti reali, divisione, successioni ereditarie, patti di famiglia,
    locazione, comodato, affitto di aziende, risarcimento del danno derivante da responsabilita' medica e sanitaria e da diffamazione con il
    mezzo della stampa o con altro mezzo di pubblicita', contratti assicurativi, bancari e finanziari, associazione in partecipazione,
    consorzio, franchising, opera, rete, somministrazione, societa' di persone e subfornitura». -/
inductive Subject where
  | condominium | realRights | division | succession | familyPact | lease | loanForUse | businessLease
  | medicalLiability | defamationInMedia | insuranceContract | bankingContract | financialContract
  | jointVentureShare  -- *associazione in partecipazione*
  | consortium | franchising | workContract | networkContract | supply | partnership | subcontractedSupply
  /-- Sale, employment, companies with shares and whatever else is not in the list. -/
  | other
  deriving DecidableEq, Repr

def Subject.listed (s : Subject) : Bool := s != .other

/-- Kind and stage of the proceedings. -/
inductive Proceedings where
  | ordinary
  /-- Payment order, its opposition included; `ruled`: the court has ruled on provisional enforcement. -/
  | paymentOrder (ruled : Bool)
  /-- Summary eviction; `converted`: changed into ordinary proceedings. -/
  | eviction (converted : Bool)
  | preventiveExpertise
  /-- Protection of possession; `interimRuled`: the interim measures have been decided. -/
  | possessory (interimRuled : Bool)
  | enforcementOpposition
  | inChambers
  | civilClaimInCriminalTrial
  /-- Actions for an injunction under artt. 37 and 140-octies of the consumer code. -/
  | consumerInjunction
  deriving DecidableEq, Repr

/-- Proceedings to which neither art. 5(1) nor art. 5-quater, nor a clause, applies.
    [DLGS:2010:28 art. 5] «Il comma 1 e l'articolo 5-quater non si applicano: a) nei procedimenti per ingiunzione, inclusa l'opposizione, fino alla
    pronuncia sulle istanze di concessione e sospensione della provvisoria esecuzione, secondo quanto previsto dall'articolo 5-bis; b) nei
    procedimenti per convalida di licenza o sfratto, fino al mutamento del rito», «c) nei procedimenti di consulenza tecnica preventiva»,
    «d) nei procedimenti possessori, fino alla pronuncia dei provvedimenti», «e) nei procedimenti di opposizione o incidentali di cognizione
    relativi all'esecuzione forzata; f) nei procedimenti in camera di consiglio; g) nell'azione civile esercitata nel processo penale; h)
    nell'azione inibitoria»
    Urgent and protective measures are never shut out: [DLGS:2010:28 art. 5] «Lo svolgimento della mediazione non preclude in ogni caso la
    concessione dei provvedimenti urgenti e cautelari, ne' la trascrizione della domanda giudiziale.» -/
def Proceedings.exempt : Proceedings → Bool
  | .ordinary => false
  | .paymentOrder done | .eviction done | .possessory done => !done
  | _ => true

/-- Why mediation is a condition of the action. -/
inductive Ground where
  | subject (s : Subject)
  /-- Order of the court, in appeal too. -/
  | courtOrder
  /-- Clause in the contract, or in the articles or the deed of foundation of a public or private body. -/
  | clause
  deriving DecidableEq, Repr

/-- Whether mediation must be tried for the claim to go on.
    [DLGS:2010:28 art. 5] «e' tenuto preliminarmente a esperire il procedimento di mediazione», «e' condizione di procedibilita' della domanda introduttiva
    del giudizio» By these words of 2025 the condition by subject is one of the claim that opens the case; of a counterclaim they do not speak.
    [DLGS:2010:28 art. 5-quater] «La mediazione demandata dal giudice e' condizione di procedibilita' della domanda giudiziale. Si applica l'articolo 5,
    commi 4, 5 e 6.»
    [DLGS:2010:28 art. 5-sexies] «Quando il contratto, lo statuto o l'atto costitutivo dell'ente pubblico o privato prevedono una clausola di
    mediazione, l'esperimento della mediazione e' condizione di procedibilita' della domanda giudiziale.», «Si applica l'articolo 5, commi 4, 5
    e 6.»
    Reading adopted: by the last words the exempt proceedings are exempt under a clause too, although paragraph 6 itself names only paragraph 1
    and art. 5-quater. -/
def required (g : Ground) (p : Proceedings) : Bool :=
  !p.exempt && match g with
    | .subject s => s.listed
    | .courtOrder | .clause => true

/-- A clause makes mediation a condition in a dispute for which the law does not ask for it, such as one on a sale. -/
theorem clause_extends : required (.subject .other) .ordinary = false ∧ required .clause .ordinary = true := by decide

/-- Whether the court can still order mediation. [DLGS:2010:28 art. 5-quater] «anche in sede di giudizio di appello, fino al momento in cui fissa
    l'udienza di rimessione della causa in decisione», «con ordinanza motivata» -/
def courtMayOrder (finalHearingFixed reasoned : Bool) : Bool := !finalHearingFixed && reasoned

/-- Procedures that may be used instead, in their own field.
    [DLGS:2010:28 art. 5] «le parti possono anche esperire, per le materie e nei limiti ivi regolamentati, le procedure previste: a) dall'articolo
    128-bis del decreto legislativo 1° settembre 1993, n. 385; b) dall'articolo 32-ter del decreto legislativo 24 febbraio 1998, n. 58; c)
    dall'articolo 187.1 del decreto legislativo 7 settembre 2005, n. 209; d) dall'articolo 2, comma 24, lettera b), della legge 14 novembre 1995,
    n. 481; d-bis) dall'articolo 1, comma 11, della legge 31 luglio 1997, n. 249.» -/
inductive Alternative where
  | bankClients | investors | insurance | energyAndUtilities | telecommunications
  deriving DecidableEq, Repr

/-- What has been tried. -/
inductive Tried where
  | nothing
  /-- Request filed, first meeting not yet held or not yet over. -/
  | pending
  /-- The first meeting before the mediator ended without agreement. -/
  | firstMeetingWithoutAgreement
  /-- One of the other procedures has been carried through. `inItsField`: the dispute is within the matters and limits of that procedure. -/
  | alternative (a : Alternative) (inItsField : Bool)
  deriving DecidableEq, Repr

/-- Whether the condition is met. Paragraph 3 stands beside paragraph 1; for mediation ordered by the court and for a clause only paragraphs 4, 5
    and 6 are taken over, so whether another procedure is enough there is not said (`none`).
    [DLGS:2010:28 art. 5] «la condizione si considera avverata se il primo incontro dinanzi al mediatore si conclude senza l'accordo di
    conciliazione» -/
def conditionMet (g : Ground) : Tried → Option Bool
  | .nothing | .pending => some false
  | .firstMeetingWithoutAgreement => some true
  | .alternative _ inItsField => match g with
      | .subject _ => some inItsField
      | .courtOrder | .clause => none

/-- One meeting is enough, whatever the ground: no one must negotiate to the end of the six months. -/
theorem one_meeting_is_enough (g : Ground) : conditionMet g .firstMeetingWithoutAgreement = some true := rfl

/-- Who points out that mediation was not tried. -/
inductive RaisedBy where
  | defendant | courtItself | nobody
  deriving DecidableEq, Repr

/-- Whether the point can still be taken. `byFirstHearing`: not later than the first hearing.
    [DLGS:2010:28 art. 5] «L'improcedibilita' e' eccepita dal convenuto, a pena di decadenza, o rilevata d'ufficio dal giudice non oltre la prima
    udienza.»
    [DLGS:2010:28 art. 5-sexies] «Se il tentativo di conciliazione non risulta esperito, il giudice o l'arbitro, su eccezione di parte entro la prima
    udienza, provvede ai sensi dell'articolo 5, comma 2.» So a clause works only if a party relies on it. For mediation ordered by the court no
    one has to raise it: the court looks at the hearing that it fixed itself. -/
def raisedInTime (g : Ground) (by_ : RaisedBy) (byFirstHearing : Bool) : Bool :=
  match g, by_ with
  | .courtOrder, _ => true
  | .subject _, .defendant | .subject _, .courtItself | .clause, .defendant => byFirstHearing
  | _, _ => false

inductive Outcome where
  | goesOn
  /-- New hearing after the end of the term of art. 6. -/
  | adjourned
  | claimBarred  -- *improcedibile*
  deriving DecidableEq, Repr

/-- What the court does at the first hearing and at the one after the term. `none`: not decided (`conditionMet`).
    [DLGS:2010:28 art. 5] «Il giudice, quando rileva che la mediazione non e' stata esperita o e' gia' iniziata, ma non si e' conclusa, fissa la
    successiva udienza dopo la scadenza del termine di cui all'articolo 6. A tale udienza, il giudice accerta se la condizione di
    procedibilita' e' stata soddisfatta e, in mancanza, dichiara l'improcedibilita' della domanda giudiziale.»
    [DLGS:2010:28 art. 5-quater] «quando la mediazione non risulta esperita, il giudice dichiara l'improcedibilita' della domanda giudiziale» -/
def atHearing (inTime afterTheTerm : Bool) (met : Option Bool) : Option Outcome :=
  if !inTime then some .goesOn
  else met.map fun m => if m then .goesOn else if afterTheTerm then .claimBarred else .adjourned

/-- Nobody loses the claim at the first hearing for want of mediation: there is always one more chance. -/
theorem second_chance (t : Bool) (m : Option Bool) : atHearing t false m ≠ some .claimBarred := by
  cases t <;> rcases m with _ | _ | _ <;> decide

/-- Who has to file for mediation after a payment order has been opposed, and what follows if nobody does.
    [DLGS:2010:28 art. 5-bis] «nel procedimento di opposizione l'onere di presentare la domanda di mediazione grava sulla parte che ha proposto ricorso
    per decreto ingiuntivo», «se la mediazione non e' stata esperita, dichiara l'improcedibilita' della domanda giudiziale proposta con il ricorso
    per decreto ingiuntivo, revoca il decreto opposto e provvede sulle spese» -/
inductive Party where
  | creditorWithOrder | opposingDebtor
  deriving DecidableEq, Repr

def burdenAfterOpposition : Party := .creditorWithOrder

/-- Whether the order survives the second hearing as far as mediation goes; whether it stands on the merits is another matter. The article is about
    actions with a subject of the list only. -/
def orderStands (listedSubject mediationTried : Bool) : Bool := !listedSubject || mediationTried

/-! ## The mediation clause and the body -/

/-- Before which body the request is filed. -/
inductive Body where
  /-- One in the place of the court that has territorial jurisdiction over the dispute. -/
  | inPlaceOfCourt
  | namedInClause
  /-- On which all parties agreed. -/
  | agreed
  deriving DecidableEq, Repr

/-- [DLGS:2010:28 art. 4] «presso un organismo nel luogo del giudice territorialmente competente per la controversia», «La competenza dell'organismo e'
    derogabile su accordo delle parti.»
    [DLGS:2010:28 art. 5-sexies] «La domanda di mediazione e' presentata all'organismo indicato dalla clausola se iscritto nel registro ovvero, in
    mancanza, all'organismo individuato ai sensi dell'articolo 4, comma 1.» `clauseNames`: `none` if there is no clause or it names no body,
    else whether the named body is in the register. -/
def rightBody (clauseNames : Option Bool) (partiesAgreeNow : Bool) : Body :=
  if partiesAgreeNow then .agreed else if clauseNames = some true then .namedInClause else .inPlaceOfCourt

/-- A clause that names a body outside the register stays a mediation clause; only the choice of the body falls. -/
theorem unregistered_body : rightBody (some false) false = .inPlaceOfCourt ∧ required .clause .ordinary = true := by decide

/-- Of several requests on the same dispute the first filed counts, before a body with jurisdiction. `filed`: the days of filing.
    Two requests filed on the same day: the article does not say which is the first, and the answer is `false` for either.
    [DLGS:2010:28 art. 4] «la mediazione si svolge davanti all'organismo territorialmente competente presso il quale e' stata presentata la prima
    domanda», «Per determinare il tempo della domanda si ha riguardo alla data del deposito.» -/
def firstPrevails (mine other : Date) : Bool := decide (mine < other)

/-- [DLGS:2010:28 art. 4] «La domanda di mediazione deve indicare l'organismo, le parti, l'oggetto e le ragioni della pretesa.» -/
def requestComplete (body parties object reasons : Bool) : Bool := body && parties && object && reasons

/-! ## What the lawyer must tell the client -/

structure LawyerInformation where
  /-- When the mandate is given. -/
  atMandate : Bool
  /-- That mediation can be used, and the tax relief of artt. 17 and 20. -/
  possibilityAndTaxRelief : Bool
  /-- When mediation is a condition of the action. -/
  casesOfCondition : Bool
  clear : Finding
  inWriting : Bool
  deriving DecidableEq, Repr

/-- Whether the contract between lawyer and client can be annulled for want of information.
    [DLGS:2010:28 art. 4] «All'atto del conferimento dell'incarico, l'avvocato e' tenuto a informare l'assistito della possibilita' di avvalersi del
    procedimento di mediazione disciplinato dal presente decreto e delle agevolazioni fiscali di cui agli articoli 17 e 20.», «L'informazione deve
    essere fornita chiaramente e per iscritto. In caso di violazione degli obblighi di informazione, il contratto tra l'avvocato e l'assistito
    e' annullabile.»
    The document is signed by the client and attached to the first act of a case; if it is missing there the court only tells the party of
    mediation: [DLGS:2010:28 art. 4] «Il giudice che verifica la mancata allegazione del documento, se non provvede ai sensi dell'articolo 5, comma 2,
    informa la parte della facolta' di chiedere la mediazione.» That signature is not counted here among the duties to inform. -/
def LawyerInformation.annullable (i : LawyerInformation) : Option Bool :=
  if i.atMandate && i.possibilityAndTaxRelief && i.casesOfCondition && i.inWriting then i.clear.decide false true else some true

/-- Information by word of mouth, however good, leaves the mandate open to annulment. -/
theorem oral_information (i : LawyerInformation) (h : i.inWriting = false) : i.annullable = some true := by
  simp [LawyerInformation.annullable, h]

/-! ## Length -/

/-- An extension agreed by the parties. -/
structure Extension where
  months : Nat
  agreedOn : Date
  /-- Written agreement, annexed to the minutes or shown by them. -/
  written : Bool
  deriving DecidableEq, Repr

/-- Last day of the mediation; `none`: an extension is not as the article wants it, and what then holds is not said.
    [DLGS:2010:28 art. 6] «Il procedimento di mediazione ha una durata di sei mesi, prorogabile dopo la sua instaurazione e prima della sua scadenza,
    fermo restando quanto previsto dal comma 2, per periodi di volta in volta non superiori a tre mesi.», «per una sola volta, di ulteriori
    tre mesi», «La proroga ai sensi dei commi 1 e 2 risulta da accordo scritto delle parti allegato al verbale di mediazione o risultante da
    esso.»
    [DLGS:2010:28 art. 6] «Il termine di durata del procedimento di mediazione non e' soggetto a sospensione feriale. Il predetto termine nel caso di
    cui al comma 1 decorre dalla data di deposito della domanda di mediazione e, nel caso di cui al comma 2, decorre dalla data di deposito
    dell'ordinanza»
    `start`: that day. `underCourt`: the court acts under art. 5(2) or 5-quater(1). An extension agreed on the last day itself is taken to be
    before the expiry. Under paragraph 2 an extension shorter than three months is taken to be allowed too. For mediations whose final minutes
    were filed before 25 January 2025 the earlier art. 6 holds, not modelled. In a case the parties also tell the court: [DLGS:2010:28 art. 6] «le parti
    comunicano al giudice la proroga del termine mediante produzione in giudizio dell'accordo scritto o del verbale da cui esso risulta.» What follows
    if they do not is not said. -/
def lastDay (underCourt : Bool) (start : Date) (xs : List Extension) : Option Date :=
  if underCourt && decide (1 < xs.length) then none
  else xs.foldl (init := some (plainExpiry start (.months 6))) fun end_ x =>
    end_.bind fun e =>
      if x.written && decide (x.months ≤ 3) && decide (start ≤ x.agreedOn) && decide (x.agreedOn ≤ e) then
        some (plainExpiry e (.months x.months))
      else none

/-- Under the court there is one extension, never two; outside it the number is free. -/
theorem second_extension_under_court (start : Date) (a b : Extension) (xs : List Extension) :
    lastDay true start (a :: b :: xs) = none := by
  simp [lastDay]

/-- Filed on 10 January 2027: to 10 July; a written extension of 1 July by three months, to 10 October; one agreed on 11 July is too late. -/
theorem length_example :
    lastDay false ⟨2027, 1, 10⟩ [] = some ⟨2027, 7, 10⟩ ∧
    lastDay false ⟨2027, 1, 10⟩ [⟨3, ⟨2027, 7, 1⟩, true⟩] = some ⟨2027, 10, 10⟩ ∧
    lastDay false ⟨2027, 1, 10⟩ [⟨3, ⟨2027, 7, 11⟩, true⟩] = none ∧
    lastDay false ⟨2027, 1, 10⟩ [⟨3, ⟨2027, 7, 1⟩, true⟩, ⟨3, ⟨2027, 10, 1⟩, true⟩] = some ⟨2028, 1, 10⟩ := by decide +kernel

/-- Whether the day of the first meeting fits. [DLGS:2010:28 art. 8] «che deve tenersi non prima di venti e non oltre quaranta giorni dal deposito della
    domanda, salvo diversa concorde indicazione delle parti» -/
def firstMeetingFits (filed meeting : Date) (partiesAgree : Bool) : Bool :=
  partiesAgree || (decide (filed.addDays 20 ≤ meeting) && decide (meeting ≤ filed.addDays 40))

/-! ## Limitation and forfeiture -/

/-- From when the request works on limitation and stops a forfeiture: when the notice of it comes to the knowledge of the parties. Filing alone does
    nothing. The party may send the request himself. [DLGS:2010:28 art. 8] «Dal momento in cui la comunicazione di cui al comma 1 perviene a conoscenza
    delle parti, la domanda di mediazione produce sulla prescrizione gli effetti della domanda giudiziale e impedisce la decadenza per una sola
    volta. La parte puo' a tal fine comunicare all'altra parte la domanda di mediazione gia' presentata all'organismo di mediazione» -/
def stopsForfeiture (forfeitureOn : Date) (known : Option Date) (stoppedBefore : Bool) : Bool :=
  !stoppedBefore && known.any fun k => decide (k ≤ forfeitureOn)

/-- Filed in time but known too late: the forfeiture is not stopped. -/
theorem filing_is_not_enough (forfeitureOn known : Date) (h : ¬ known ≤ forfeitureOn) :
    stopsForfeiture forfeitureOn (some known) false = false := by simp [stopsForfeiture, h]

/-- Last day to bring the action after a mediation without agreement: the same term of forfeiture again, whole.
    [DLGS:2010:28 art. 11] «Quando la mediazione si conclude senza la conciliazione, la domanda giudiziale deve essere proposta entro il medesimo termine
    di decadenza di cui all'articolo 8, comma 2, decorrente dal deposito del verbale conclusivo della mediazione presso la segreteria
    dell'organismo.» Which kind of term it is, and whether a holiday moves it, depends on the rule that sets it. -/
def actionBy (minutesFiled : Date) (term : Span) : Date := plainExpiry minutesFiled term

/-! ## Who takes part -/

structure Attendance where
  naturalPerson : Bool
  inPerson : Bool
  justifiedReasons : Finding
  /-- The representative knows the facts and has the powers to settle. -/
  representativeInformedAndEmpowered : Bool
  /-- Act signed by the principal, with the data of his identity document, handed in with a copy of the delegate's own; the signature need not be
      authenticated. [DLGS:2010:28 art. 8] «Il delegato a partecipare all'incontro di mediazione cura la presentazione e la consegna della delega
      conferita in conformita' al presente comma, unitamente a copia non autenticata del proprio documento di identita'» -/
  delegationSigned : Bool
  deriving DecidableEq, Repr

/-- Whether a party takes part as it must.
    [DLGS:2010:28 art. 8] «Le parti partecipano personalmente alla procedura di mediazione. In presenza di giustificati motivi, possono delegare un
    rappresentante a conoscenza dei fatti e munito dei poteri necessari per la composizione della controversia. I soggetti diversi dalle
    persone fisiche partecipano alla procedura di mediazione avvalendosi di rappresentanti o delegati a conoscenza dei fatti e muniti dei
    poteri necessari», «e' conferita con atto sottoscritto con firma non autenticata e contiene gli estremi del documento di identita' del
    delegante»
    For a company the form of the delegation is asked of a delegate; one who already represents it by his office needs none: enter `true`. -/
def Attendance.valid (a : Attendance) : Option Bool :=
  if a.naturalPerson && a.inPerson then some true
  else if !a.representativeInformedAndEmpowered || !a.delegationSigned then some false
  else if a.naturalPerson then a.justifiedReasons.decide true false
  else some true

/-- A bank that sends someone without power to settle does not take part as the article wants. -/
theorem powerless_delegate (a : Attendance) (h : a.naturalPerson = false) (hp : a.representativeInformedAndEmpowered = false) :
    a.valid = some false := by simp [Attendance.valid, h, hp]

/-- Whether a lawyer must be there. [DLGS:2010:28 art. 8] «Nei casi previsti dall'articolo 5, comma 1, e quando la mediazione e' demandata dal giudice, le
    parti sono assistite dai rispettivi avvocati.» A mediation under a clause alone, or a free one, is not named. -/
def lawyerNeeded : Ground → Bool
  | .subject s => s.listed
  | .courtOrder => true
  | .clause => false

/-- Whether a party may join by video. [DLGS:2010:28 art. 8-ter] «Ciascuna parte puo' sempre chiedere al responsabile dell'organismo di mediazione di
    partecipare agli incontri con collegamento audiovisivo da remoto.» The whole procedure by digital means needs the consent of the parties:
    [DLGS:2010:28 art. 8-bis] «Quando la mediazione, con il consenso delle parti, si svolge in modalita' telematica» -/
def modeAllowed (wholeProcedureDigital consentOfAll : Bool) : Bool := !wholeProcedureDigital || consentOfAll

/-- Whether the connection is good enough: everyone connected hears and sees everyone else, at the same time. A telephone call is not.
    [DLGS:2010:28 art. 8-ter] «assicurano la contestuale, effettiva e reciproca udibilita' e visibilita' delle persone collegate» -/
def connectionFits (mutualHearing mutualSight : Bool) : Bool := mutualHearing && mutualSight

/-- How the acts of a meeting with someone connected from afar are signed: digitally only if all parties consent.
    [DLGS:2010:28 art. 8-ter] «Al di fuori dei casi disciplinati dall'articolo 8-bis», «con il consenso di tutte le parti, le firme sono apposte nel
    rispetto delle disposizioni del codice dell'amministrazione digitale», «salvo quanto previsto dal comma 4», «Se non vi e' il consenso
    previsto dal comma 3, le firme di tutti i partecipanti sono apposte in modalita' analogica avanti al mediatore.» -/
def signedDigitally (allConsent : Bool) : Bool := allConsent

/-- What an administrator of a condominium may do alone, and when his settlement is concluded. `approved`: by the assembly, with the majorities of
    art. 1136 of the Civil Code, within the time set in the agreement or the proposal.
    [DLGS:2010:28 art. 5-ter] «e' legittimato ad attivare un procedimento di mediazione, ad aderirvi e a parteciparvi», «delibera entro il termine
    fissato nell'accordo o nella proposta con le maggioranze previste dall'articolo 1136 del codice civile. In caso di mancata approvazione
    entro tale termine la conciliazione si intende non conclusa.» -/
def condominiumBound (administratorSigned approvedInTime : Bool) : Bool := administratorSigned && approvedInTime

/-! ## Secrecy -/

/-- To whom something said or learnt in mediation goes. -/
inductive Disclosure where
  /-- To someone outside the mediation. -/
  | outside
  /-- By the mediator to the other party, of what he heard in a separate session. -/
  | separateSessionToOtherParty
  /-- Use in a trial on the same matter, or a part of it, after the mediation failed. -/
  | useInTrial
  /-- Testimony or decisive oath on it. -/
  | testimonyOrOath
  deriving DecidableEq, Repr

/-- Whether it is allowed; `consent`: of the party who made the statement or gave the information.
    [DLGS:2010:28 art. 9] «Chiunque presta la propria opera o il proprio servizio nell'organismo o partecipa al procedimento di mediazione e' tenuto
    all'obbligo di riservatezza», «nel corso delle sessioni separate e salvo consenso della parte dichiarante o dalla quale provengono le
    informazioni, il mediatore e' altresi' tenuto alla riservatezza nei confronti delle altre parti»
    [DLGS:2010:28 art. 10] «non possono essere utilizzate nel giudizio avente il medesimo oggetto anche parziale, iniziato, riassunto o proseguito dopo
    l'insuccesso della mediazione, salvo consenso della parte dichiarante o dalla quale provengono le informazioni. Sul contenuto delle stesse
    dichiarazioni e informazioni non e' ammessa prova testimoniale e non puo' essere deferito giuramento decisorio.»
    `none`: towards outsiders art. 9 has no exception for consent, and does not say that consent is of no use.
    The mediator cannot be made to testify at all: [DLGS:2010:28 art. 10] «Il mediatore non puo' essere tenuto a deporre sul contenuto delle
    dichiarazioni rese e delle informazioni acquisite nel procedimento di mediazione, ne' davanti all'autorita' giudiziaria ne' davanti ad altra
    autorita'.»
    An expert's report may be used in court if the parties agreed so when he was appointed: [DLGS:2010:28 art. 8] «le parti possono convenire la
    producibilita' in giudizio della sua relazione, anche in deroga all'articolo 9». -/
def Disclosure.allowed (consent : Bool) : Disclosure → Option Bool
  | .outside => if consent then none else some false
  | .separateSessionToOtherParty | .useInTrial => some consent
  | .testimonyOrOath => some false

/-- Even with consent to the use in court, what was said is not proved by witnesses or oath. -/
theorem no_witnesses (c : Bool) : Disclosure.allowed c .testimonyOrOath = some false := rfl

/-! ## The proposal of the mediator -/

/-- What the mediator may or must do about a proposal when there is no agreement. [DLGS:2010:28 art. 11] «puo' formulare una proposta di conciliazione da
    allegare al verbale. In ogni caso, il mediatore formula una proposta di conciliazione se le parti gliene fanno concorde richiesta in qualunque
    momento del procedimento. Prima della formulazione della proposta, il mediatore informa le parti delle possibili conseguenze di cui
    all'articolo 13.» -/
def proposalDue (allPartiesAsk : Bool) : Bool := allPartiesAsk

structure Proposal where
  written : Bool
  /-- The parties were told beforehand what art. 13 may cost them. -/
  consequencesExplained : Bool
  /-- It refers to what was said or learnt in the mediation. -/
  refersToStatements : Bool
  partiesAllowReference : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2010:28 art. 11] «La proposta di conciliazione e' formulata e comunicata alle parti per iscritto.», «Salvo diverso accordo delle parti, la
    proposta non puo' contenere alcun riferimento alle dichiarazioni rese o alle informazioni acquisite nel corso del procedimento.» -/
def Proposal.regular (p : Proposal) : Bool :=
  p.written && p.consequencesExplained && (!p.refersToStatements || p.partiesAllowReference)

inductive Answer where
  | accepted | refused
  deriving DecidableEq, Repr

/-- What a party's answer amounts to. `longer`: a longer time given by the mediator, in days.
    [DLGS:2010:28 art. 11] «Le parti fanno pervenire al mediatore, per iscritto ed entro sette giorni dalla comunicazione o nel maggior termine indicato
    dal mediatore, l'accettazione o il rifiuto della proposta. In mancanza di risposta nel termine, la proposta si ha per rifiutata.»
    A shorter time than seven days has no effect: the greater counts. An answer not in writing is taken as none. -/
def answer (communicated : Date) (longer : Option Nat) (written : Option (Date × Answer)) : Answer :=
  match written with
  | some (d, a) => if d ≤ plainExpiry communicated (.days (max 7 (longer.getD 7))) then a else .refused
  | none => .refused

/-- Silence is refusal, and so is an acceptance that comes late. -/
theorem silence_refuses (c : Date) (l : Option Nat) (d : Date) (h : ¬ d ≤ plainExpiry c (.days (max 7 (l.getD 7)))) :
    answer c l none = .refused ∧ answer c l (some (d, .accepted)) = .refused := by simp [answer, h]

/-! ## Duties of the mediator -/

/-- What the mediator and his helpers do; the bans are on both, the duties on the mediator. -/
structure MediatorConduct where
  /-- Takes rights or duties connected, even indirectly, with the matter, beyond those of his own service. -/
  ownInterestInMatter : Bool
  /-- Is paid by the parties directly, not through the body. -/
  paidByParties : Bool
  /-- For this very matter he signed a declaration of independence and impartiality. -/
  declarationSigned : Bool
  /-- Something that can bear on his independence or impartiality came up in the procedure. -/
  circumstanceArose : Bool
  /-- He told the head of the body and the parties of it at once. -/
  toldAtOnce : Bool
  /-- His proposals keep to public policy and mandatory rules; `true` if he made none. -/
  proposalsLawful : Bool
  /-- Requests of the head of the body on the organization are met at once. -/
  answersBody : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2010:28 art. 14] «Al mediatore e ai suoi ausiliari e' fatto divieto di assumere diritti o obblighi connessi, direttamente o indirettamente, con
    gli affari trattati, fatta eccezione per quelli strettamente inerenti alla prestazione dell'opera o del servizio; e' fatto loro divieto di percepire
    compensi direttamente dalle parti.», «sottoscrivere, per ciascun affare per il quale e' designato, una dichiarazione di indipendenza e di
    imparzialita'», «comunicare immediatamente al responsabile dell'organismo e alle parti tutte le circostanze, emerse durante la procedura, idonee ad
    incidere sulla sua indipendenza e imparzialita'», «formulare le proposte di conciliazione nel rispetto del limite dell'ordine pubblico e delle norme
    imperative», «corrispondere immediatamente a ogni richiesta organizzativa» What becomes of an agreement reached before a mediator in breach the
    article does not say. -/
def MediatorConduct.complies (m : MediatorConduct) : Bool :=
  !m.ownInterestInMatter && !m.paidByParties && m.declarationSigned && (!m.circumstanceArose || m.toldAtOnce) && m.proposalsLawful &&
    m.answersBody

/-- One declaration for all matters, or a fee paid by the parties into the mediator's hand, is a breach, whatever else he does. -/
theorem mediator_breaches (m : MediatorConduct) (h : m.declarationSigned = false ∨ m.paidByParties = true) : m.complies = false := by
  rcases h with h | h <;> simp [MediatorConduct.complies, h]

/-! ## The agreement -/

structure Agreement where
  /-- Annexed to the minutes, which parties, lawyers, others present and the mediator sign. -/
  annexedToSignedMinutes : Bool
  valueStated : Bool
  /-- All parties to the mediation had lawyers. -/
  allHadLawyers : Bool
  signedByPartiesAndLawyers : Bool
  /-- The lawyers attest and certify that it conforms to mandatory rules and public policy. -/
  lawyersCertify : Bool
  /-- Decree of the president of the *tribunale* of the seat of the body, at the request of a party. -/
  confirmedByCourt : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2010:28 art. 11] «il mediatore forma processo verbale al quale e' allegato il testo dell'accordo medesimo», «L'accordo di conciliazione contiene
    l'indicazione del relativo valore.», «fermo restando quanto previsto dall'articolo 8-bis, certifica l'autografia della sottoscrizione delle parti
    o la loro impossibilita' di sottoscrivere», «Salvo quanto previsto dall'articolo 8-bis, il verbale in formato analogico e l'eventuale accordo a
    esso allegato sono redatti in tanti originali quante sono le parti che partecipano alla mediazione, oltre a un originale per il deposito presso
    l'organismo.» What follows if the value is missing the article does not say. -/
def Agreement.formKept (a : Agreement) : Bool := a.annexedToSignedMinutes && a.valueStated

/-- Whether the agreement can be enforced as it is.
    [DLGS:2010:28 art. 12] «Ove tutte le parti aderenti alla mediazione siano assistite dagli avvocati, l'accordo che sia stato sottoscritto dalle parti e
    dagli stessi avvocati, anche con le modalita' di cui all'articolo 8-bis, costituisce titolo esecutivo per l'espropriazione forzata, l'esecuzione
    per consegna e rilascio, l'esecuzione degli obblighi di fare e non fare, nonche' per l'iscrizione di ipoteca giudiziale. Gli avvocati attestano e
    certificano la conformita' dell'accordo alle norme imperative e all'ordine pubblico.», «Quando le parti aderenti alla mediazione non sono tutte
    assistite dagli avvocati, l'accordo allegato al verbale e' omologato, su istanza di parte, con decreto del presidente del tribunale», «Con
    l'omologazione l'accordo costituisce titolo esecutivo»
    `none`: all had lawyers and signed, but the certificate is missing: the article orders it and does not say that without it there is no title.
    `none` too where all had lawyers, a signature is missing and the court confirmed: the confirmation is given for the other case, and for
    cross-border disputes. -/
def Agreement.enforceable (a : Agreement) : Option Bool :=
  if a.allHadLawyers then
    if a.signedByPartiesAndLawyers then (if a.lawyersCertify || a.confirmedByCourt then some true else none)
    else if a.confirmedByCourt then none else some false
  else some a.confirmedByCourt

/-- Without a lawyer on one side the agreement is no title until the court confirms it. -/
theorem one_side_without_lawyer (a : Agreement) (h : a.allHadLawyers = false) : a.enforceable = some a.confirmedByCourt := by
  simp [Agreement.enforceable, h]

/-- Whether the agreement can be entered in the land register. `landRegisterAct`: one of the contracts or acts of art. 2643 of the Civil Code.
    [DLGS:2010:28 art. 11] «per procedere alla trascrizione dello stesso la sottoscrizione dell'accordo di conciliazione deve essere autenticata da un
    pubblico ufficiale a cio' autorizzato» -/
def transcribable (landRegisterAct signaturesAuthenticated : Bool) : Bool := landRegisterAct && signaturesAuthenticated

/-- A sum for each breach or delay may be agreed. [DLGS:2010:28 art. 11] «puo' prevedere il pagamento di una somma di denaro per ogni violazione o
    inosservanza degli obblighi stabiliti ovvero per il ritardo nel loro adempimento» -/
def penaltyClauseAllowed : Bool := true

/-- How long the body keeps the acts. [DLGS:2010:28 art. 11] «conservare copia degli atti dei procedimenti trattati per almeno un triennio dalla data della
    loro conclusione» -/
def keptLongEnough (concluded destroyed : Date) : Bool := decide (plainExpiry concluded (.years 3) < destroyed)

/-- Part of the value on which registration tax is due. [DLGS:2010:28 art. 17] «sono esenti dall'imposta di registro entro il limite di valore di
    centomila euro, altrimenti l'imposta e' dovuta per la parte eccedente» -/
def taxedValue (value : NatCents) : NatCents := value - euros 100000

/-- Whether the body may ask for more than the sum paid at the start when the mediation ends at the first meeting without agreement.
    [DLGS:2010:28 art. 17] «Quando la mediazione si conclude senza l'accordo al primo incontro, le parti non sono tenute a corrispondere importi
    ulteriori.» `none`: the rules of the body say what further meetings or an agreement cost. -/
def furtherFeeDue (endedAtFirstMeetingWithoutAgreement : Bool) : Option Bool :=
  if endedAtFirstMeetingWithoutAgreement then some false else none

/-! ## Staying away and refusing -/

/-- What a party that did not take part in the first meeting must pay to the State. `fee`: the unified court fee (*contributo unificato*) due for the
    trial. [DLGS:2010:28 art. 12-bis] «Quando la mediazione costituisce condizione di procedibilita', il giudice condanna la parte costituita che non ha
    partecipato al primo incontro senza giustificato motivo al versamento all'entrata del bilancio dello Stato di una somma di importo
    corrispondente al doppio del contributo unificato dovuto per il giudizio.»
    A party that does not appear in the trial is not named. The court may also draw arguments of proof, in every mediation, and, if asked, award the
    winner up to the costs of the trial that arose after the mediation: `awardToWinnerMax`. -/
def dueForAbsence (condition appearedInTrial absent : Bool) (justified : Finding) (fee : NatCents) : Option NatCents :=
  if condition && appearedInTrial && absent then justified.decide 0 (2 * fee) else some 0

/-- Greatest sum the court may award to the other side against a losing party that stayed away.
    [DLGS:2010:28 art. 12-bis] «puo' altresi' condannare la parte soccombente che non ha partecipato al primo incontro di mediazione al pagamento in favore
    della controparte di una somma equitativamente determinata in misura non superiore nel massimo alle spese del giudizio maturate dopo la
    conclusione del procedimento di mediazione» It is for the cases of the paragraph before: `dueForAbsence` with a sum above zero. -/
def awardToWinnerMax (caseOfDueForAbsence asked lost : Bool) (costsAfterMediation : NatCents) : NatCents :=
  if caseOfDueForAbsence && asked && lost then costsAfterMediation else 0

/-- Costs that arose after the proposal, for a winner who had refused it. -/
structure CostOrder where
  /-- What the winner can recover of his own costs of that time. -/
  recovers : NatCents
  /-- What he pays to the loser for the same time. -/
  paysLoser : NatCents
  paysState : NatCents
  deriving DecidableEq, Repr

/-- When the judgment is the same as the proposal in full. For arbitration the rule holds only if the parties agreed so.
    [DLGS:2010:28 art. 13] «Quando il provvedimento che definisce il giudizio corrisponde interamente al contenuto della proposta, il giudice esclude la
    ripetizione delle spese sostenute dalla parte vincitrice che ha rifiutato la proposta, riferibili al periodo successivo alla formulazione
    della stessa, e la condanna al rimborso delle spese sostenute dalla parte soccombente relative allo stesso periodo, nonche' al versamento
    all'entrata del bilancio dello Stato di un'ulteriore somma di importo corrispondente al contributo unificato dovuto.», «Salvo diverso accordo, le
    disposizioni dei commi 1 e 2 non si applicano ai procedimenti davanti agli arbitri.»
    `none`: the rule does not decide. If the judgment differs from the proposal in anything, the court may for grave and exceptional reasons still
    refuse the winner the mediator's fee and the pay of the expert, no more. (For the expert art. 13 names paragraph 4 of art. 8; the expert is now
    in its paragraph 7.) -/
def costsOfRefusal (sameInFull winnerRefused beforeArbitrators agreedForArbitrators : Bool) (losersCosts fee : NatCents) :
    Option CostOrder :=
  if sameInFull && winnerRefused && (!beforeArbitrators || agreedForArbitrators) then
    some ⟨0, losersCosts, fee⟩
  else none

/-- Winning exactly what was offered costs the winner all costs of both sides since the proposal, and the court fee once more. -/
theorem price_of_refusal (l fee : NatCents) :
    costsOfRefusal true true false false l fee = some ⟨0, l, fee⟩ := by simp [costsOfRefusal]

end ItalianLaw.Public.Mediation
