import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Reports of breaches by persons at work (whistleblowing)

D.Lgs. 10 March 2023, n. 24: who must have an internal channel, how a report is received, acknowledged, answered,
documented, kept and hidden from others, and when a report may go to the authority (ANAC) or to the public. What follows from
retaliation, waivers and breaches (artt. 16 to 22) is in Labour/WhistleblowerProtection.lean.

The definitions say whether a step follows the decree; fines are in the other module. The decree does not apply where the
acts of part II of its annex already regulate reports in a binding way (`Report.excluded`). Among those acts are the decrees on
investment services, insurance distribution and money laundering. What the acts on banks and investment firms say about reports is in
Business/InternalReports.lean.

    COVERS DLGS:2023:24 1-15, 24
    LEFT OUT DLGS:2023:24 1: secrets, rules of the judiciary and of public security, and union rights, which stay as they are
    LEFT OUT DLGS:2023:24 7: channel and forms of ANAC, and its confidentiality; only the passing on of a misdirected report is used
    LEFT OUT DLGS:2023:24 8: how ANAC acknowledges, investigates, passes on, ranks and files reports; only the time for its answer is used
    LEFT OUT DLGS:2023:24 9, 10: what ANAC publishes on its site and its guidelines
    LEFT OUT DLGS:2023:24 11: staff and spending of ANAC
    LEFT OUT DLGS:2023:24 12: secrecy in criminal cases follows art. 329 of the code of criminal procedure
    LEFT OUT DLGS:2023:24 24: reports made until 14 July 2023, to which the earlier rules still apply
    LEFT OUT DLGS:2023:24 15: professional secrecy of journalists on their sources

Expiry of a term that ends on a holiday is not regulated by the decree: `plainExpiry`.
-/

namespace ItalianLaw.Labour.Whistleblowing

open ItalianLaw.Core

/-! ## Who is bound and which breaches count -/

/-- Kinds of breach, by the numbers of [DLGS:2023:24 art. 2] «illeciti amministrativi, contabili, civili o penali che non
    rientrano nei numeri 3), 4), 5) e 6)», «condotte illecite rilevanti ai sensi del decreto legislativo 8 giugno 2001, n. 231,
    o violazioni dei modelli di organizzazione e gestione ivi previsti», «illeciti che rientrano nell'ambito di applicazione
    degli atti dell'Unione europea o nazionali indicati nell'allegato al presente decreto», «atti od omissioni che ledono gli
    interessi finanziari dell'Unione», «atti od omissioni riguardanti il mercato interno», «atti o comportamenti che vanificano
    l'oggetto o la finalita' delle disposizioni» of the Union in those fields.
    Outside that list, since 24 January 2026: [DLGS:2023:24 art. 1] «violazioni delle misure restrittive dell'Unione europea di cui al
    capo I-bis, del titolo I, del libro II del codice penale, nonche' dell'articolo 12, comma 1-bis, del decreto legislativo 25 luglio
    1998, n. 286» (`restrictiveMeasures`). Where such a breach is a crime for which an organisation answers under
    D.Lgs. 231/2001, art. 25-octies.2, it is of the kind `model231` too. -/
inductive Kind where
  | otherOffence
  | model231
  | unionAct
  | unionFinances
  | internalMarket
  | defeatsUnionRules
  | restrictiveMeasures
  deriving DecidableEq, Repr

/-- Numbers 3 to 6 of the list. -/
def Kind.unionLaw : Kind → Bool
  | .otherOffence | .model231 | .restrictiveMeasures => false
  | _ => true

/-- An organisation. `average` is the average number of employees of the last year with contracts for a fixed or an
    indefinite term; an average between 49 and 50 is entered as 49, one between 249 and 250 as 250. -/
structure Organisation where
  /-- Not only public administrations: [DLGS:2023:24 art. 2] «le autorita' amministrative indipendenti di garanzia, vigilanza o
      regolazione, gli enti pubblici economici, gli organismi di diritto pubblico», «i concessionari di pubblico servizio, le
      societa' a controllo pubblico e le societa' in house», «anche se quotate». -/
  isPublic : Bool
  average : Nat
  /-- Within the acts of parts I.B and II of the annex (I.B: financial services, products and markets, and money laundering). -/
  underAnnexActs : Bool
  /-- Within D.Lgs. 231/2001 and with a model of organisation adopted under it. -/
  has231Model : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2023:24 art. 2] «hanno impiegato, nell'ultimo anno, la media di almeno cinquanta lavoratori subordinati con contratti
    di lavoro a tempo indeterminato o determinato» -/
def Organisation.fifty (o : Organisation) : Bool := decide (50 ≤ o.average)

/-- Whether an organisation is one of those to which the decree is addressed, and so must have a channel of its own.
    [DLGS:2023:24 art. 2] «rientrano nell'ambito di applicazione degli atti dell'Unione di cui alle parti I.B e II dell'allegato,
    anche se nell'ultimo anno non hanno raggiunto la media di lavoratori subordinati di cui al numero 1)», «sono diversi dai
    soggetti di cui al numero 2), rientrano nell'ambito di applicazione del decreto legislativo 8 giugno 2001, n. 231, e
    adottano modelli di organizzazione e gestione ivi previsti, anche se nell'ultimo anno non hanno raggiunto la media»
    [DLGS:2023:24 art. 4] «I soggetti del settore pubblico e i soggetti del settore privato, sentite le rappresentanze o le
    organizzazioni sindacali di cui all'articolo 51 del decreto legislativo n. 81 del 2015, attivano, ai sensi del presente
    articolo, propri canali di segnalazione» -/
def Organisation.bound (o : Organisation) : Bool :=
  o.isPublic || o.fifty || o.underAnnexActs || o.has231Model

/-- Number 3) of art. 2(1)(q): not within the acts of the annex, with a model. -/
def Organisation.onlyModel (o : Organisation) : Bool := !o.isPublic && !o.underAnnexActs && o.has231Model

/-- Below fifty employees a firm in financial services is bound all the same. -/
theorem size_does_not_free_financial_firms (o : Organisation) (h : o.underAnnexActs = true) : o.bound = true := by
  simp [Organisation.bound, h]

inductive Channel where
  | internal
  | external
  | publicDisclosure
  /-- Complaint to the judicial authority or the Court of Auditors. -/
  | complaint
  deriving DecidableEq, Repr

/-- Whether the decree applies to a report of a breach of kind `k` by the channel `c`.
    [DLGS:2023:24 art. 3] «Per i soggetti del settore pubblico, le disposizioni del presente decreto si applicano alle persone
    di cui ai commi 3 o 4 che effettuano segnalazioni interne o esterne, divulgazioni pubbliche o denunce all'autorita'
    giudiziaria o contabile delle informazioni sulle violazioni di cui all'articolo 2, comma 1, lettera a)».
    Private organisations of numbers 1) and 2): «delle informazioni sulle violazioni di cui all'articolo 2, comma 1, lettera a),
    numeri 3), 4), 5) e 6)». Of number 3): «segnalazioni interne delle informazioni sulle violazioni di cui all'articolo 2,
    comma 1, lettera a), numero 2, ovvero, se nell'ultimo anno hanno raggiunto la media di almeno cinquanta lavoratori subordinati
    […] segnalazioni interne o esterne o divulgazioni pubbliche o denunce all'autorita' giudiziaria o contabile anche delle
    informazioni delle violazioni di cui all'articolo 2, comma 1, lettera a), numeri 3), 4), 5) e 6)».
    `none`: with a model and fifty employees, «anche» may add the kinds 3 to 6 to the internal reports only, or open the outer
    channels to the breaches of the model as well. `none` also for breaches of restrictive measures in a private organisation:
    [DLGS:2023:24 art. 1] «Il presente decreto disciplina altresi' la protezione delle persone che segnalano violazioni delle misure
    restrittive», but art. 3(2) still names the numbers of art. 2 alone. -/
def applies (o : Organisation) (c : Channel) (k : Kind) : Option Bool :=
  if o.isPublic then some true
  else if k == .restrictiveMeasures then if o.bound then none else some false
  else if k.unionLaw then some (o.fifty || o.underAnnexActs)
  else if k == .model231 && o.onlyModel then
    if c == .internal then some true else if o.fifty then none else some false
  else some false

/-- A small firm with a model has the internal channel only, and for breaches of number 2 only. -/
theorem small_firm_with_model (o : Organisation) (hm : o.onlyModel = true) (hs : o.average < 50) (c : Channel) (k : Kind) :
    applies o c k = some true ↔ c = .internal ∧ k = .model231 := by
  obtain ⟨p, a, u, m⟩ := o
  simp only [Organisation.onlyModel, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
  have h : ¬ 50 ≤ a := by simp only at hs; omega
  cases c <;> cases k <;> simp [applies, Kind.unionLaw, Organisation.onlyModel, Organisation.fifty, h]

/-- FINDING: number 3) of art. 2(1)(q) is only for those who, [DLGS:2023:24 art. 2] «sono diversi dai soggetti di cui al
    numero 2)». So by the letter of art. 3(2) the report of a breach of the 231 model
    that is no breach of Union law is covered in a firm outside the acts of the annex and not in a firm within them, such as one
    in financial services, although art. 4 wants the channel in the models of both. -/
theorem financial_firm_model_breach_not_covered (o : Organisation) (hp : o.isPublic = false)
    (ha : o.underAnnexActs = true) (c : Channel) : applies o c .model231 = some false := by
  simp [applies, hp, ha, Kind.unionLaw, Organisation.onlyModel]

/-- FINDING: the sentence that extended the decree to breaches of restrictive measures of the Union was added to art. 1 alone. Art. 3(2)
    still limits private organisations to [DLGS:2023:24 art. 3] «numeri 3), 4), 5) e 6)», or to number 2, of a list in which
    these breaches do not stand. So for every private organisation that must have a channel the text leaves open whether the report
    of such a breach, as such, is covered; in the public sector it is. -/
theorem restrictive_measures_private_open (o : Organisation) (hp : o.isPublic = false) (hb : o.bound = true) (c : Channel) :
    applies o c .restrictiveMeasures = none := by
  simp [applies, hp, hb]

/-- Reports outside the decree. [DLGS:2023:24 art. 1] «alle contestazioni, rivendicazioni o richieste legate ad un interesse di
    carattere personale della persona segnalante […] che attengono esclusivamente ai propri rapporti individuali di lavoro o di
    impiego pubblico, ovvero inerenti ai propri rapporti di lavoro o di impiego pubblico con le figure gerarchicamente
    sovraordinate», «alle segnalazioni di violazioni laddove gia' disciplinate in via obbligatoria dagli atti dell'Unione europea
    o nazionali indicati nella parte II dell'allegato al presente decreto ovvero da quelli nazionali che costituiscono attuazione
    degli atti dell'Unione europea indicati nella parte II dell'allegato alla direttiva (UE) 2019/1937, seppur non indicati»,
    «alle segnalazioni di violazioni in materia di sicurezza nazionale, nonche' di appalti relativi ad aspetti di difesa o di sicurezza nazionale, a meno che tali aspetti
    rientrino nel diritto derivato pertinente dell'Unione europea». -/
structure Report where
  /-- A personal interest, about his own employment only or about his own relations at work with his superiors. -/
  onlyOwnEmployment : Bool
  regulatedByAnnexPartII : Bool
  nationalSecurity : Bool
  securityUnderUnionLaw : Bool
  deriving DecidableEq, Repr

def Report.excluded (r : Report) : Bool :=
  r.onlyOwnEmployment || r.regulatedByAnnexPartII || (r.nationalSecurity && !r.securityUnderUnionLaw)

/-- Who is protected as a reporter. [DLGS:2023:24 art. 3] «i dipendenti delle amministrazioni pubbliche», «i dipendenti degli enti
    pubblici economici», «i lavoratori subordinati di soggetti del settore privato», «i lavoratori autonomi», «i lavoratori o i
    collaboratori», «i liberi professionisti e i consulenti», «i volontari e i tirocinanti, retribuiti e non retribuiti», «gli
    azionisti e le persone con funzioni di amministrazione, direzione, controllo, vigilanza o rappresentanza, anche qualora tali
    funzioni siano esercitate in via di mero fatto». «Salvo quanto previsto nei commi 1 e 2»: see `applies`. -/
inductive Person where
  | employee | selfEmployed | collaborator | professionalOrConsultant | volunteerOrTrainee | shareholder | officer
  /-- Anyone else, a client for example. -/
  | other
  deriving DecidableEq, Repr

/-- When the information was learnt. [DLGS:2023:24 art. 3] «quando il rapporto giuridico di cui al comma 3 non e' ancora iniziato,
    se le informazioni sulle violazioni sono state acquisite durante il processo di selezione o in altre fasi precontrattuali»,
    «durante il periodo di prova», «successivamente allo scioglimento del rapporto giuridico se le informazioni sulle violazioni
    sono state acquisite nel corso del rapporto stesso»
    In every case [DLGS:2023:24 art. 3] «nell'ambito del proprio contesto lavorativo»: `outsideWork` is all that was learnt
    otherwise. -/
inductive Learnt where
  | selectionOrPrecontract | trial | duringRelation | afterItsEnd | outsideWork
  deriving DecidableEq, Repr

def reporterCovered (p : Person) (l : Learnt) : Bool := p != .other && l != .afterItsEnd && l != .outsideWork

/-- A procedure that admits reports of employees only leaves out persons whom the decree covers. -/
theorem not_only_employees : ∃ p, p ≠ Person.employee ∧ reporterCovered p .duringRelation = true :=
  ⟨.professionalOrConsultant, by decide, by decide⟩

/-! ## The internal channel -/

/-- Who runs the channel. [DLGS:2023:24 art. 4] «La gestione del canale di segnalazione e' affidata a una persona o a un ufficio
    interno autonomo dedicato e con personale specificamente formato per la gestione del canale di segnalazione, ovvero e' affidata a
    un soggetto esterno, anch'esso autonomo e con personale specificamente formato.» The word «dedicato» stands only
    for the inner manager. Reading adopted: «autonomo dedicato e con personale specificamente formato» holds for the inner person as
    for the inner office; the other reading joins the words to the office alone. -/
structure Manager where
  outside : Bool
  autonomous : Bool
  dedicated : Bool
  trainedStaff : Bool
  /-- He is the officer for the prevention of corruption and for transparency. -/
  anticorruptionOfficer : Bool
  deriving DecidableEq, Repr

/-- `officerRequired`: a public body that must have such an officer.
    [DLGS:2023:24 art. 4] «affidano a quest'ultimo, anche nelle ipotesi di condivisione di cui al comma 4, la gestione del canale di
    segnalazione interna»
    `none`: the officer lacks autonomy or trained staff; paragraph 5 names him without these conditions, and does not say that
    those of paragraph 2 fall away. -/
def Manager.compliant (officerRequired : Bool) (m : Manager) : Option Bool :=
  if officerRequired then
    if !m.anticorruptionOfficer then some false else if m.autonomous && m.trainedStaff then some true else none
  else some (m.autonomous && m.trainedStaff && (m.outside || m.dedicated))

/-- Whether a channel may be shared with other organisations. [DLGS:2023:24 art. 4] «I comuni diversi dai capoluoghi di provincia
    possono condividere il canale di segnalazione interna e la relativa gestione. I soggetti del settore privato che hanno
    impiegato, nell'ultimo anno, una media di lavoratori subordinati, con contratti di lavoro a tempo indeterminato o determinato,
    non superiore a duecentoquarantanove, possono condividere il canale». The article gives the faculty to nobody else;
    it does not deal with groups of companies. -/
def mayShareChannel (o : Organisation) (smallMunicipality : Bool) : Bool :=
  if o.isPublic then smallMunicipality else decide (o.average ≤ 249)

theorem sharing_limit (o : Organisation) (h : o.isPublic = false) :
    mayShareChannel o false = true ↔ o.average ≤ 249 := by simp [mayShareChannel, h]

/-- What a procedure provides about the channel. -/
structure Setup where
  unionsHeard : Bool
  /-- Identity of the reporter, of the person concerned and of anyone named, content and documents are kept confidential. -/
  confidential : Bool
  written : Bool
  /-- Telephone lines or voice messages. -/
  oralLines : Bool
  /-- A meeting in person when the reporter asks, within a reasonable time. -/
  meetingOnRequest : Bool
  manager : Manager
  shared : Bool
  /-- For an organisation with a 231 model: the model provides for the channel. -/
  inModel : Bool
  deriving DecidableEq, Repr

/-- Whether the forms of a report are those of the article. [DLGS:2023:24 art. 4] «Le segnalazioni sono effettuate in forma
    scritta, anche con modalita' informatiche, oppure in forma orale. Le segnalazioni interne in forma orale sono effettuate
    attraverso linee telefoniche o sistemi di messaggistica vocale ovvero, su richiesta della persona segnalante, mediante un
    incontro diretto fissato entro un termine ragionevole.»
    `none`: only the written form, or no lines beside the meeting; «oppure» may leave the choice of the form to the reporter or to
    the organisation. Reading adopted: where oral reports are taken, the meeting depends on the request of the reporter alone, so a
    procedure with lines and no meeting is a breach; the other reading takes «ovvero» as a choice of the organisation. -/
def formsCompliant (s : Setup) : Option Bool :=
  if s.written && s.oralLines && s.meetingOnRequest then some true
  else if s.oralLines && !s.meetingOnRequest then some false
  else if s.written || s.oralLines || s.meetingOnRequest then none
  else some false

/-- Whether the channel, apart from the forms, is as art. 4 wants it.
    [DLGS:2023:24 art. 4] «che garantiscano, anche tramite il ricorso a strumenti di crittografia, la riservatezza dell'identita'
    della persona segnalante, della persona coinvolta e della persona comunque menzionata nella segnalazione, nonche' del contenuto
    della segnalazione e della relativa documentazione. I modelli di organizzazione e di gestione, di cui all'articolo 6, comma 1,
    lettera a), del decreto legislativo n. 231 del 2001, prevedono i canali di segnalazione interna di cui al presente
    decreto.» Encryption is named as a means, so its absence alone is not a breach here. -/
def Setup.compliant (o : Organisation) (officerRequired smallMunicipality : Bool) (s : Setup) : Option Bool :=
  if s.unionsHeard && s.confidential && (!s.shared || mayShareChannel o smallMunicipality) && (!o.has231Model || s.inModel) then
    s.manager.compliant officerRequired
  else some false

/-- A procedure under which the direct superior, not a dedicated and trained office, receives the reports is a breach. -/
theorem undedicated_manager_is_breach (o : Organisation) (s : Setup) (m : Bool)
    (h : s.manager.outside = false) (h' : s.manager.dedicated = false) : s.compliant o false m = some false := by
  simp [Setup.compliant, Manager.compliant, h, h']

/-- What a model of organisation under D.Lgs. 231/2001 must contain on reports, whatever the size of the organisation.
    [DLGS:2023:24 art. 24] «I modelli di cui al comma 1, lettera a), prevedono, ai sensi del decreto legislativo attuativo della
    direttiva (UE) 2019/1937 del Parlamento europeo e del Consiglio del 23 ottobre 2019, i canali di segnalazione interna, il divieto
    di ritorsione e il sistema disciplinare» -/
def modelCompliant (internalChannels retaliationForbidden disciplinarySystem : Bool) : Bool :=
  internalChannels && retaliationForbidden && disciplinarySystem

/-! ## Time limits -/

/-- A report that reached the wrong person. [DLGS:2023:24 art. 4] «La segnalazione interna presentata ad un soggetto diverso da
    quello indicato nei commi 2, 4 e 5 e' trasmessa, entro sette giorni dal suo ricevimento, al soggetto competente, dando
    contestuale notizia della trasmissione alla persona segnalante.»
    The same for ANAC: [DLGS:2023:24 art. 7] «La segnalazione esterna presentata ad un soggetto diverso dall'ANAC e' trasmessa a
    quest'ultima, entro sette giorni dalla data del suo ricevimento, dando contestuale notizia». -/
def forwardedInTime (received forwarded : Date) (reporterTold : Bool) : Bool :=
  decide (forwarded ≤ plainExpiry received (.days 7)) && reporterTold

/-- Last day for the acknowledgement. [DLGS:2023:24 art. 5] «rilasciano alla persona segnalante avviso di ricevimento della
    segnalazione entro sette giorni dalla data di ricezione» -/
def acknowledgeBy (received : Date) : Date := plainExpiry received (.days 7)

def acknowledgedInTime (received : Date) (acknowledged : Option Date) : Bool :=
  acknowledged.any fun d => decide (d ≤ acknowledgeBy received)

/-- Last day for the answer to the reporter. [DLGS:2023:24 art. 5] «forniscono riscontro alla segnalazione entro tre mesi dalla
    data dell'avviso di ricevimento o, in mancanza di tale avviso, entro tre mesi dalla scadenza del termine di sette giorni dalla
    presentazione della segnalazione». A late acknowledgement is itself a breach, but the words count the three months from it. -/
def answerBy (submitted : Date) (acknowledged : Option Date) : Date :=
  plainExpiry (acknowledged.getD (submitted.addDays 7)) (.months 3)

/-- Whether a communication to the reporter is the answer that is due. [DLGS:2023:24 art. 2] «comunicazione alla persona segnalante di
    informazioni relative al seguito che viene dato o che si intende dare alla segnalazione». The inquiry need not be over, but
    a message that only repeats that the report was received is no answer. -/
def isAnswer (tellsFollowUpGiven tellsFollowUpIntended : Bool) : Bool := tellsFollowUpGiven || tellsFollowUpIntended

/-- `answered`: the day of a communication that is an answer (`isAnswer`). -/
def answeredInTime (submitted : Date) (acknowledged answered : Option Date) : Bool :=
  answered.any fun d => decide (d ≤ answerBy submitted acknowledged)

/-- No answer at all is never in time; the article has no exception for reports found groundless. -/
theorem silence_is_breach (s : Date) (a : Option Date) : answeredInTime s a none = false := rfl

/-- Acknowledged on 5 March, answer by 5 June 2027; never acknowledged, by 8 June. -/
theorem answer_example :
    answerBy ⟨2027, 3, 1⟩ (some ⟨2027, 3, 5⟩) = ⟨2027, 6, 5⟩ ∧ answerBy ⟨2027, 3, 1⟩ none = ⟨2027, 6, 8⟩ ∧
    acknowledgedInTime ⟨2027, 3, 1⟩ (some ⟨2027, 3, 8⟩) = true ∧
    acknowledgedInTime ⟨2027, 3, 1⟩ (some ⟨2027, 3, 9⟩) = false := by decide

/-- What the manager of the channel does with a report, and what the organisation tells. -/
structure Handling where
  /-- He stays in contact with the reporter. -/
  contact : Bool
  diligentFollowUp : Finding
  /-- Clear information on channel, procedures and conditions of internal and of external reports. -/
  information : Bool
  /-- It is displayed at the workplaces and easy to see. -/
  displayed : Bool
  /-- It is accessible to those covered who do not go to the workplaces. -/
  accessibleToOutsiders : Bool
  hasSite : Bool
  onSite : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2023:24 art. 5] «mantengono le interlocuzioni con la persona segnalante e possono richiedere a quest'ultima, se
    necessario, integrazioni», «danno diligente seguito alle segnalazioni ricevute», «mettono a disposizione informazioni chiare
    sul canale, sulle procedure e sui presupposti per effettuare le segnalazioni interne, nonche' sul canale, sulle procedure e sui
    presupposti per effettuare le segnalazione esterne. Le suddette informazioni sono esposte e rese facilmente visibili nei luoghi
    di lavoro, nonche' accessibili alle persone che pur non frequentando i luoghi di lavoro intrattengono un rapporto giuridico»,
    «Se dotati di un proprio sito internet, i soggetti del settore pubblico e del settore privato pubblicano le informazioni di cui
    alla presente lettera anche in una sezione dedicata del suddetto sito.» -/
def Handling.compliant (h : Handling) : Option Bool :=
  if h.contact && h.information && h.displayed && h.accessibleToOutsiders && (!h.hasSite || h.onSite) then
    h.diligentFollowUp.decide true false
  else some false

/-! ## Report to ANAC and to the public -/

/-- Conditions for a report to ANAC, at the time when it is made.
    [DLGS:2023:24 art. 6] «non e' prevista, nell'ambito del suo contesto lavorativo, l'attivazione obbligatoria del canale di
    segnalazione interna ovvero questo, anche se obbligatorio, non e' attivo o, anche se attivato, non e' conforme a quanto
    previsto dall'articolo 4», «la persona segnalante ha gia' effettuato una segnalazione interna ai sensi dell'articolo 4 e la
    stessa non ha avuto seguito», «la persona segnalante ha fondati motivi di ritenere che, se effettuasse una segnalazione
    interna, alla stessa non sarebbe dato efficace seguito ovvero che la stessa segnalazione possa determinare il rischio di
    ritorsione», «la persona segnalante ha fondato motivo di ritenere che la violazione possa costituire un pericolo imminente o
    palese per il pubblico interesse». The breach must also be one for which `applies` opens the external channel. -/
structure ExternalGrounds where
  /-- There is an internal channel that must exist, is active and is as art. 4 wants it. -/
  goodInternalChannel : Bool
  internalWithoutFollowUp : Bool
  fearsNoFollowUpOrRetaliation : Bool
  publicDanger : Bool
  deriving DecidableEq, Repr

def externalAllowed (g : ExternalGrounds) : Bool :=
  !g.goodInternalChannel || g.internalWithoutFollowUp || g.fearsNoFollowUpOrRetaliation || g.publicDanger

/-- A procedure that lets the reporter go to ANAC only after an internal report forbids what art. 6 allows. -/
theorem internal_first_is_not_absolute :
    ∃ g : ExternalGrounds, g.internalWithoutFollowUp = false ∧ g.goodInternalChannel = true ∧ externalAllowed g = true :=
  ⟨⟨true, false, true, false⟩, rfl, rfl, rfl⟩

/-- Last day for the answer of ANAC. [DLGS:2023:24 art. 8] «dare riscontro alla persona segnalante entro tre mesi o, se ricorrono
    giustificate e motivate ragioni, sei mesi dalla data di avviso di ricevimento della segnalazione esterna o, in mancanza di detto
    avviso, dalla scadenza dei sette giorni dal ricevimento» -/
def anacAnswerBy (received : Date) (acknowledged : Option Date) (justifiedReasons : Bool) : Date :=
  plainExpiry (acknowledged.getD (received.addDays 7)) (.months (if justifiedReasons then 6 else 3))

/-- When a disclosure to the public is protected.
    [DLGS:2023:24 art. 15] «la persona segnalante ha previamente effettuato una segnalazione interna ed esterna ovvero ha effettuato
    direttamente una segnalazione esterna, alle condizioni e con le modalita' previste dagli articoli 4 e 7 e non e' stato dato
    riscontro nei termini previsti dagli articoli 5 e 8», «ha fondato motivo di ritenere che la violazione possa costituire un
    pericolo imminente o palese per il pubblico interesse», «ha fondato motivo di ritenere che la segnalazione esterna possa
    comportare il rischio di ritorsioni o possa non avere efficace seguito in ragione delle specifiche circostanze del caso
    concreto». `externalMade`: a report to ANAC
    under those conditions, with or without an internal one before. An internal report alone, even unanswered, is not among the
    grounds. `answeredInTime`: on the measures planned or taken; whether it is enough, after both reports, that one of the two was
    not answered in time, is not said. -/
def disclosureProtected (externalMade answeredInTime publicDanger fearsExternal : Bool) : Bool :=
  (externalMade && !answeredInTime) || publicDanger || fearsExternal

/-! ## Confidentiality -/

/-- Whether the identity of the reporter, or what leads to it, may be revealed to someone.
    [DLGS:2023:24 art. 12] «L'identita' della persona segnalante e qualsiasi altra informazione da cui puo' evincersi, direttamente o
    indirettamente, tale identita' non possono essere rivelate, senza il consenso espresso della stessa persona segnalante, a
    persone diverse da quelle competenti a ricevere o a dare seguito alle segnalazioni, espressamente autorizzate a trattare tali
    dati». Criminal cases and cases before the Court of Auditors: `courtOfAuditors` and the note there. -/
def mayRevealReporter (competent expresslyAuthorised expressConsent : Bool) : Bool :=
  (competent && expresslyAuthorised) || expressConsent

/-- The line manager, the board or the person accused, if not in charge of reports, may not be told without consent. -/
theorem outsider_needs_consent (a c : Bool) : mayRevealReporter false a c = c := by cases c <;> rfl

/-- [DLGS:2023:24 art. 12] «Nell'ambito del procedimento dinanzi alla Corte dei conti, l'identita' della persona segnalante non puo'
    essere rivelata fino alla chiusura della fase istruttoria.» In criminal cases «l'identita' della persona segnalante e' coperta
    dal segreto nei modi e nei limiti previsti dall'articolo 329 del codice di procedura penale», which is not modelled.
    `none`: after the end of the investigation the paragraph is silent. -/
def courtOfAuditors (investigationClosed : Bool) : Option Bool := if investigationClosed then none else some false

/-- What a disciplinary charge rests on. -/
inductive ChargeBasis where
  /-- Findings separate from the report and beyond it, even if they followed from it. -/
  | separateFindings
  /-- The report, wholly or in part. -/
  | theReport
  deriving DecidableEq, Repr

/-- Whether the report may be used in the disciplinary case.
    [DLGS:2023:24 art. 12] «Qualora la contestazione sia fondata, in tutto o in parte, sulla segnalazione e la conoscenza
    dell'identita' della persona segnalante sia indispensabile per la difesa dell'incolpato, la segnalazione sara' utilizzabile ai
    fini del procedimento disciplinare solo in presenza del consenso espresso della persona segnalante alla rivelazione della
    propria identita'.» `none`: the paragraph sets no condition for the use in the other cases. -/
def reportUsable (b : ChargeBasis) (identityIndispensable consent : Bool) : Option Bool :=
  if b == .theReport && identityIndispensable then some consent else none

/-- Whether the identity may be revealed in the disciplinary case.
    [DLGS:2023:24 art. 12] «l'identita' della persona segnalante non puo' essere rivelata, ove la contestazione dell'addebito
    disciplinare sia fondata su accertamenti distinti e ulteriori rispetto alla segnalazione, anche se conseguenti alla stessa».
    `none`: for this case the sentence has no exception for consent, while paragraph 2 has one. -/
def mayRevealInDisciplinary (b : ChargeBasis) (consent : Bool) : Option Bool :=
  match b, consent with
  | _, false => some false
  | .theReport, true => some true
  | .separateFindings, true => none

/-- Without consent the accused is never told who reported him, not even when he cannot defend himself otherwise: then the
    report falls as evidence. -/
theorem no_consent_no_identity (b : ChargeBasis) :
    mayRevealInDisciplinary b false = some false ∧ reportUsable .theReport true false = some false := by
  cases b <;> decide

/-- Whether the reporter must be told in writing why his data are revealed. In the disciplinary case (paragraph 5, second sentence: a
    charge that rests on the report) as in the other procedures, the paragraph orders it where the revelation is indispensable for
    the defence; if it is not, it says nothing (`false`: no duty under this paragraph).
    [DLGS:2023:24 art. 12] «E' dato avviso alla persona segnalante mediante comunicazione scritta delle ragioni della rivelazione dei
    dati riservati, nella ipotesi di cui al comma 5, secondo periodo, nonche' nelle procedure di segnalazione interna ed esterna di
    cui al presente capo quando la rivelazione della identita' della persona segnalante e delle informazioni di cui al comma 2 e'
    indispensabile anche ai fini della difesa della persona coinvolta.» -/
def writtenNoticeDue (_disciplinaryOnTheReport indispensableForDefence : Bool) : Bool := indispensableForDefence

/-- Whether the identity was revealed as artt. 12(5) and (6) want it, in a disciplinary case that rests on the report: with express
    consent, and with the written reasons where they are due. -/
def revealedLawfully (consent indispensableForDefence writtenReasons : Bool) : Bool :=
  consent && (!writtenNoticeDue true indispensableForDefence || writtenReasons)

/-- Other steps with a report.
    [DLGS:2023:24 art. 12] «Le segnalazioni non possono essere utilizzate oltre quanto necessario per dare adeguato seguito alle
    stesse.», «tutelano l'identita' delle persone coinvolte e delle persone menzionate nella segnalazione fino alla conclusione dei
    procedimenti avviati in ragione della segnalazione nel rispetto delle medesime garanzie previste in favore della persona
    segnalante», «La segnalazione e' sottratta all'accesso previsto dagli articoli 22 e seguenti della legge 7 agosto 1990, n. 241,
    nonche' dagli articoli 5 e seguenti del decreto legislativo 14 marzo 2013, n. 33.», «la persona coinvolta puo' essere sentita,
    ovvero, su sua richiesta, e' sentita, anche mediante procedimento cartolare» -/
inductive Step where
  | useBeyondFollowUp
  /-- Without consent, to persons not in charge. -/
  | nameAccusedToOthers (proceedingsOver : Bool)
  | grantAccessToDocuments
  | refuseToHearAccused (heAsked : Bool)
  deriving DecidableEq, Repr

/-- `none`: once the proceedings are over, the paragraph no longer speaks. -/
def Step.allowed : Step → Option Bool
  | .useBeyondFollowUp | .grantAccessToDocuments => some false
  | .nameAccusedToOthers over => if over then none else some false
  | .refuseToHearAccused asked => some (!asked)

/-! ## Data, records and storage -/

/-- [DLGS:2023:24 art. 13] «I dati personali che manifestamente non sono utili al trattamento di una specifica segnalazione non sono
    raccolti o, se raccolti accidentalmente, sono cancellati immediatamente.» -/
def uselessDataHandled (collected byAccident erasedAtOnce : Bool) : Bool := !collected || (byAccident && erasedAtOnce)

/-- How the processing is organised. The rights of the persons concerned may be refused or delayed within art. 2-undecies of
    D.Lgs. 196/2003: `Public.PersonalData.Refusal`. [DLGS:2023:24 art. 13] «fornendo idonee informazioni alle persone segnalanti e alle persone
    coinvolte», «determinano in modo trasparente, mediante un accordo interno, le rispettive responsabilita' in merito
    all'osservanza degli obblighi in materia di protezione dei dati personali», «definiscono il proprio modello di ricevimento e
    gestione delle segnalazioni interne, individuando misure tecniche e organizzative idonee a garantire un livello di sicurezza
    adeguato agli specifici rischi derivanti dai trattamenti effettuati, sulla base di una valutazione d'impatto sulla protezione
    dei dati, e disciplinando il rapporto con eventuali fornitori esterni che trattano dati personali per loro conto».
    `measures`: the fit technical and organisational measures, chosen on the ground of the impact assessment; `agreement`: between
    those who share a channel; `supplierContract`: with outside suppliers who process data. -/
def dataOrganised (informed impactAssessment measures shared agreement outsideSupplier supplierContract : Bool) : Bool :=
  informed && impactAssessment && measures && (!shared || agreement) && (!outsideSupplier || supplierContract)

/-- Last day of storage when it is still needed. [DLGS:2023:24 art. 14] «sono conservate per il tempo necessario al trattamento della
    segnalazione e comunque non oltre cinque anni a decorrere dalla data della comunicazione dell'esito finale della procedura di
    segnalazione» -/
def storageEnds (outcomeCommunicated : Date) : Date := plainExpiry outcomeCommunicated (.years 5)

/-- `stillNeeded`: for the handling of the report. Five years are the most, not a fixed length. -/
def mayStore (outcomeCommunicated today : Date) (stillNeeded : Bool) : Bool :=
  stillNeeded && decide (today ≤ storageEnds outcomeCommunicated)

theorem storage_example :
    mayStore ⟨2027, 2, 10⟩ ⟨2032, 2, 10⟩ true = true ∧ mayStore ⟨2027, 2, 10⟩ ⟨2032, 2, 11⟩ true = false ∧
    mayStore ⟨2027, 2, 10⟩ ⟨2028, 2, 10⟩ false = false := by decide

inductive Oral where
  | recordedLine | unrecordedLine | meeting
  deriving DecidableEq, Repr

inductive Record where
  | recording | fullTranscript | detailedAccount | minutes
  deriving DecidableEq, Repr

/-- Whether an oral report is documented as it must be, by the staff in charge; a recording is on a device fit to keep it and to listen
    to it. `toReporter`: the reporter may check, correct and confirm the text by
    his signature.
    [DLGS:2023:24 art. 14] «Se per la segnalazione si utilizza una linea telefonica registrata o un altro sistema di messaggistica
    vocale registrato, la segnalazione, previo consenso della persona segnalante, e' documentata a cura del personale addetto
    mediante registrazione su un dispositivo idoneo alla conservazione e all'ascolto oppure mediante trascrizione integrale. In
    caso di trascrizione, la persona segnalante puo' verificare, rettificare o confermare il contenuto della trascrizione mediante
    la propria sottoscrizione.»
    [DLGS:2023:24 art. 14] «la segnalazione e' documentata per iscritto mediante resoconto dettagliato della conversazione a cura del
    personale addetto. La persona segnalante puo' verificare, rettificare e confermare»
    [DLGS:2023:24 art. 14] «la segnalazione e' effettuata oralmente nel corso di un incontro con il personale addetto, essa, previo
    consenso della persona segnalante, e' documentata a cura del personale addetto mediante registrazione su un dispositivo idoneo
    alla conservazione e all'ascolto oppure mediante verbale». How a report is documented when the consent is refused is not said. -/
def documented (o : Oral) (r : Record) (consent toReporter : Bool) : Bool :=
  match o, r with
  | .recordedLine, .recording | .meeting, .recording => consent
  | .recordedLine, .fullTranscript | .meeting, .minutes => consent && toReporter
  | .unrecordedLine, .detailedAccount => toReporter
  | _, _ => false

/-- Nothing is recorded without consent. -/
theorem no_secret_recording (o : Oral) (t : Bool) : documented o .recording false t = false := by cases o <;> rfl

/-! ## Dates -/

/-- First day on which the duty to set up the channel applies to an organisation that has it (`Organisation.bound`).
    [DLGS:2023:24 art. 24] «Le disposizioni di cui al presente decreto hanno effetto a decorrere dal 15 luglio 2023.», «Per i soggetti del
    settore privato che hanno impiegato, nell'ultimo anno, una media di lavoratori subordinati, con contratti di lavoro a tempo
    indeterminato o determinato, fino a duecentoquarantanove, l'obbligo di istituzione del canale di segnalazione interna ai sensi del
    presente decreto ha effetto a decorrere dal 17 dicembre 2023» -/
def channelDutyFrom (o : Organisation) : Date :=
  if !o.isPublic && decide (o.average ≤ 249) then ⟨2023, 12, 17⟩ else ⟨2023, 7, 15⟩

theorem duty_applies_to_all_today (o : Organisation) : channelDutyFrom o ≤ ⟨2026, 12, 29⟩ := by
  unfold channelDutyFrom; split <;> decide

end ItalianLaw.Labour.Whistleblowing
