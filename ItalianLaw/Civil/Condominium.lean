import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Condominium

Majorities, calls and challenges of the meeting, clauses of a condominium regulation, sharing of costs, debts of buyer and
seller, building on top, the administrator. Simple co-ownership (artt. 1100-1116) is in `Civil/CoOwnership.lean`; its rules on
waiver, refund, buyer and challenge stand here, beside those of the condominium that differ from them.
Of the special laws that change the majorities or limits of the Civil Code four are used here: L. 13/1989 (barriers),
L. 10/1991 (energy), L. 457/1978 (recovery zones) and D.L. 34/2020 (art. 119). Others may exist.

    COVERS RD:1942:262 1117-1139
    COVERS RD:1942:318 61-72
    LEFT OUT RD:1942:262 1117-bis: the rules hold, as far as compatible, for several buildings with parts in common
    LEFT OUT RD:1942:262 1117: the list of parts is not modelled; the reservation concerns public networks
    LEFT OUT RD:1942:262 1122-bis: how aerials and solar panels are placed; only the majority is used
    LEFT OUT RD:1942:262 1130, 1130-bis, 1131, 1133: tasks, accounts and representation by the administrator
    LEFT OUT RD:1942:318 64, 65: court that removes the administrator, and special representative in a suit
    LEFT OUT RD:1942:318 71: register kept by an association of owners
    LEFT OUT RD:1942:318 71-quater: which disputes are condominium disputes for mediation
    LEFT OUT L:1978:457 30: only the majority is used; how far its departure from artt. 1120 and 1121 goes is not decided
    LEFT OUT L:1991:10 26: only the two majorities, in its paragraphs 2 and 5, are used
    LEFT OUT DL:2020:34 119: only the majority of paragraph 9-bis; to charge the whole cost to some owners they must agree too
    LEFT OUT DL:2019:32 10: majority for the recovery of buildings in the municipalities hit by the earthquakes it names
-/

namespace ItalianLaw.Civil.Condominium

open ItalianLaw.Core

/-! ## Majorities -/

/-- A vote. Values are in the same unit, for instance thousandths of the building
    ([RD:1942:318 art. 68] «e' espresso in millesimi in apposita tabella allegata al regolamento di condominio»). -/
structure Vote where
  owners : Nat
  value : Nat
  present : Nat
  presentValue : Nat
  inFavour : Nat
  favourValue : Nat
  deriving Repr

inductive Majority where
  /-- Second paragraph of art. 1136. -/
  | half
  /-- Third paragraph of art. 1136. -/
  | third
  /-- Fifth paragraph of art. 1136. -/
  | twoThirds
  /-- Art. 1117-ter. -/
  | fourFifths
  /-- Majority of all owners, who hold half the value. -/
  | allOwnersHalf
  /-- Majority of all owners by head. -/
  | byHead
  /-- Co-ownership: majority by value of the shares. -/
  | byValue
  /-- Co-ownership: majority of all participants, who hold two thirds of the value. -/
  | allOwnersTwoThirds
  | everybody
  deriving DecidableEq, Repr

/-- Whether the vote reaches it.
    [RD:1942:262 art. 1136] «Sono valide le deliberazioni approvate con un numero di voti che rappresenti la maggioranza
    degli intervenuti e almeno la meta' del valore dell'edificio.»
    [RD:1942:262 art. 1136] «La deliberazione e' valida se approvata dalla maggioranza degli intervenuti con un numero
    di voti che rappresenti almeno un terzo del valore dell'edificio.»
    [RD:1942:262 art. 1136] «la maggioranza degli intervenuti ed almeno i due terzi del valore dell'edificio»
    [RD:1942:262 art. 1117-ter] «i quattro quinti dei partecipanti al condominio e i quattro quinti del valore
    dell'edificio»
    [RD:1942:262 art. 1105] «le deliberazioni della maggioranza dei partecipanti, calcolata secondo il valore delle loro
    quote»
    [RD:1942:262 art. 1108] «maggioranza dei partecipanti che rappresenti almeno due terzi del valore complessivo della
    cosa comune» -/
def Majority.reached (m : Majority) (v : Vote) : Bool :=
  match m with
  | .half => decide (v.present < 2 * v.inFavour) && decide (v.value ≤ 2 * v.favourValue)
  | .third => decide (v.present < 2 * v.inFavour) && decide (v.value ≤ 3 * v.favourValue)
  | .twoThirds => decide (v.present < 2 * v.inFavour) && decide (2 * v.value ≤ 3 * v.favourValue)
  | .fourFifths => decide (4 * v.owners ≤ 5 * v.inFavour) && decide (4 * v.value ≤ 5 * v.favourValue)
  | .allOwnersHalf => decide (v.owners < 2 * v.inFavour) && decide (v.value ≤ 2 * v.favourValue)
  | .byHead => decide (v.owners < 2 * v.inFavour)
  | .byValue => decide (v.value < 2 * v.favourValue)
  | .allOwnersTwoThirds => decide (v.owners < 2 * v.inFavour) && decide (2 * v.value ≤ 3 * v.favourValue)
  | .everybody => decide (v.owners ≤ v.inFavour)

/-- What a condominium meeting decides on. -/
inductive Topic where
  /-- Budget, accounts, ordinary upkeep and all else for which no other majority is set. -/
  | ordinary
  /-- For the removal the regulation may provide another way ([RD:1942:262 art. 1129] «oppure con le modalita' previste
      dal regolamento di condominio»), which is not modelled. -/
  | appointOrRemoveAdministrator
  | auditor
  /-- Suits on matters beyond the powers of the administrator. -/
  | suitsBeyondHisPowers
  | reconstructionOrNotableRepairs
  | stopHarmfulUse
  /-- Second paragraph of art. 1120: safety, barriers, energy, parking, central aerials. -/
  | favouredInnovation
  /-- Any other innovation: first paragraph of art. 1120. -/
  | otherInnovation
  /-- Conditions for private solar plants and aerials. -/
  | conditionsForPrivatePlants
  | videoSurveillance
  | territorialProjects
  | regulation
  | sanction
  | website
  /-- Thousandths wrong from the start, or changed by more than a fifth for one owner. -/
  | correctTable
  | changeTableOtherwise
  | changeOfUse
  /-- Splitting a condominium; `works`: the state of things has to be changed. -/
  | split (works : Bool)
  /-- Representative in the meeting of several condominiums with more than sixty participants. -/
  | delegateToJointMeeting
  /-- Consent to hold the meeting by video, asked beforehand: `Topic.needs` gives how many must agree; it is no resolution,
      so `carried` does not fit it. -/
  | meetingByVideo
  /-- Energy saving found by a certificate or a diagnosis. -/
  | energySaving
  | heatMetering
  /-- Works of art. 119 of D.L. 34/2020 and their financing. -/
  | subsidisedWorks
  /-- Recovery of a building inside a recovery zone of the municipality. -/
  | recoveryZone
  /-- Sale, real rights or a lease of more than nine years over common parts. -/
  | disposeOfCommonPart
  | divideCommonPart
  deriving DecidableEq, Repr

/-- Majority needed; `second`: the meeting is held on second call.
    [RD:1942:262 art. 1136] «Le deliberazioni che concernono la nomina e la revoca dell'amministratore o le liti attive
    e passive relative a materie che esorbitano dalle attribuzioni dell'amministratore medesimo, le deliberazioni che
    concernono la ricostruzione dell'edificio o riparazioni straordinarie di notevole entita' e le deliberazioni di cui
    agli articoli 1117-quater, 1120, secondo comma, 1122-ter nonche' 1135, terzo comma, devono essere sempre approvate
    con la maggioranza stabilita dal secondo comma del presente articolo.»
    [RD:1942:262 art. 1136] «Le deliberazioni di cui all'articolo 1120, primo comma, e all'articolo 1122-bis, terzo
    comma, devono essere approvate dall'assemblea con un numero di voti che rappresenti la maggioranza degli intervenuti
    ed almeno i due terzi»
    [RD:1942:262 art. 1130-bis] «con la maggioranza prevista per la nomina dell'amministratore»
    [RD:1942:262 art. 1138] «con la maggioranza stabilita dal secondo comma dell'articolo 1136»
    [RD:1942:318 art. 61] «con la maggioranza prescritta dal secondo comma dell'art. 1136 del codice»
    [RD:1942:318 art. 62] «occorrano opere per la sistemazione diversa dei locali o delle dipendenze tra i condomini, lo
    scioglimento del condominio deve essere deliberato dall'assemblea con la maggioranza prescritta dal quinto comma»
    [RD:1942:318 art. 66] «previo consenso della maggioranza dei condomini, la partecipazione all'assemblea puo'
    avvenire in modalita' di videoconferenza»
    [RD:1942:318 art. 67] «con la maggioranza di cui all'articolo 1136, quinto comma, del codice, il proprio
    rappresentante»
    [RD:1942:318 art. 69] «possono essere rettificati o modificati all'unanimita'. Tali valori possono essere
    rettificati o modificati, anche nell'interesse di un solo condomino, con la maggioranza prevista dall'articolo 1136,
    secondo comma, del codice, nei seguenti casi: 1) quando risulta che sono conseguenza di un errore; 2) quando», «e'
    alterato per piu' di un quinto il valore proporzionale dell'unita' immobiliare anche di un solo condomino»
    [RD:1942:318 art. 70] «con le maggioranze di cui al secondo comma dell'articolo 1136»
    [RD:1942:262 art. 1117-quater] «L'assemblea delibera in merito alla cessazione di tali attivita' con la maggioranza
    prevista dal secondo comma dell'articolo 1136»
    [RD:1942:262 art. 1122-ter] «sono approvate dall'assemblea con la maggioranza di cui al secondo comma dell'articolo
    1136»
    [RD:1942:318 art. 71-ter] «con la maggioranza di cui al secondo comma dell'articolo 1136»
    [L:1991:10 art. 26] «sono valide se adottate con la maggioranza degli intervenuti, con un numero di voti che
    rappresenti almeno un terzo del valore dell'edificio», «con le maggioranze previste dal secondo comma dell'articolo
    1120»
    [DL:2020:34 art. 119] «sono valide se approvate con un numero di voti che rappresenti la maggioranza degli
    intervenuti e almeno un terzo del valore dell'edificio»
    [L:1978:457 art. 30] «In deroga agli articoli 1120, 1121 e 1136, quinto comma, del codice civile gli interventi di
    recupero relativi ad un unico immo- bile composto da piu' unita' immobiliari possono essere disposti dalla
    maggioranza dei condomini che comunque rappresenti almeno la meta' del valore dell'edificio»
    [RD:1942:262 art. 1139] «Per quanto non e' espressamente previsto da questo capo si osservano le norme sulla
    comunione in generale.» [RD:1942:262 art. 1108] «E' necessario il consenso di tutti i partecipanti per gli atti di
    alienazione o di costituzione di diritti reali sul fondo comune e per le locazioni di durata superiore a nove anni.»
    [RD:1942:262 art. 1119] «Le parti comuni dell'edificio non sono soggette a divisione, a meno che la divisione possa
    farsi senza rendere piu' incomodo l'uso della cosa a ciascun condomino e con il consenso di tutti i partecipanti al
    condominio.» Reading adopted: the unanimity of art. 69 is that of all owners, not only of those at the meeting; the
    word alone allows both. In [RD:1942:318 art. 66] «della maggioranza dei condomini» and [L:1978:457 art. 30] «dalla
    maggioranza dei condomini» the majority is read as one of all owners by head, because art. 1136 says
    [RD:1942:262 art. 1136] «degli intervenuti» where it means those present. -/
def Topic.needs (t : Topic) (second : Bool) : Majority :=
  match t with
  | .ordinary => if second then .third else .half
  | .energySaving | .subsidisedWorks => .third
  | .otherInnovation | .conditionsForPrivatePlants | .split true | .delegateToJointMeeting => .twoThirds
  | .changeOfUse => .fourFifths
  | .meetingByVideo => .byHead
  | .recoveryZone => .allOwnersHalf
  | .changeTableOtherwise | .disposeOfCommonPart | .divideCommonPart => .everybody
  | _ => .half

/-- Whether enough owners are present.
    [RD:1942:262 art. 1136] «L'assemblea in prima convocazione e' regolarmente costituita con l'intervento di tanti
    condomini che rappresentino i due terzi del valore dell'intero edificio e la maggioranza dei partecipanti al
    condominio.»
    [RD:1942:262 art. 1136] «L'assemblea in seconda convocazione e' regolarmente costituita con l'intervento di tanti
    condomini che rappresentino almeno un terzo del valore dell'intero edificio e un terzo dei partecipanti al
    condominio.» -/
def quorum (second : Bool) (v : Vote) : Bool :=
  if second then decide (v.value ≤ 3 * v.presentValue) && decide (v.owners ≤ 3 * v.present)
  else decide (2 * v.value ≤ 3 * v.presentValue) && decide (v.owners < 2 * v.present)

/-- Whether a meeting to which everybody was called carried the proposal.
    [RD:1942:262 art. 1136] «L'assemblea non puo' deliberare, se non consta che tutti gli aventi diritto sono stati
    regolarmente convocati.» -/
def carried (t : Topic) (second everybodyCalled : Bool) (v : Vote) : Bool :=
  everybodyCalled && quorum second v && (t.needs second).reached v

/-- The three majorities of art. 1136 are ordered. -/
theorem majorities_ordered (v : Vote) :
    (Majority.twoThirds.reached v = true → Majority.half.reached v = true) ∧
    (Majority.half.reached v = true → Majority.third.reached v = true) := by
  simp only [Majority.reached, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Whatever the value of his part, one owner decides nothing under art. 1136 where at least two are present. -/
theorem one_owner_decides_nothing (v : Vote) (h : v.inFavour ≤ 1) (h2 : 2 ≤ v.present) :
    Majority.half.reached v = false ∧ Majority.third.reached v = false ∧ Majority.twoThirds.reached v = false := by
  have : ¬ v.present < 2 * v.inFavour := by omega
  simp [Majority.reached, this]

/-- FINDING: with four owners or fewer, four fifths of the owners are all of them: the use of common parts can then be
    changed only by everybody, although art. 1117-ter asks for four fifths only. From five owners on one can be outvoted. -/
theorem four_fifths_of_four (v : Vote) (h : v.owners ≤ 4) (hr : Majority.fourFifths.reached v = true) :
    v.owners ≤ v.inFavour := by
  simp only [Majority.reached, Bool.and_eq_true, decide_eq_true_eq] at hr
  omega

/-- FINDING: on second call a meeting can be validly held and yet have to be unanimous by value: when just a third of
    the value is present, no ordinary proposal passes against anybody who holds value. -/
theorem thin_second_call (v : Vote) (h : 3 * v.presentValue = v.value) (hf : v.favourValue ≤ v.presentValue)
    (hr : carried .ordinary true true v = true) : v.favourValue = v.presentValue := by
  simp only [carried, Topic.needs, Majority.reached, Bool.and_eq_true, decide_eq_true_eq, ite_true] at hr
  omega

/-! ## Calling the meeting -/

inductive Medium where
  | registeredLetter
  | certifiedEmail
  | fax
  | byHand
  | other
  deriving DecidableEq, Repr

/-- Call sent to one owner.
    [RD:1942:318 art. 66] «L'avviso di convocazione, contenente specifica indicazione dell'ordine del giorno, deve
    essere comunicato almeno cinque giorni prima della data fissata per l'adunanza in prima convocazione, a mezzo di
    posta raccomandata, posta elettronica certificata, fax o tramite consegna a mano, e deve contenere l'indicazione del
    luogo e dell'ora della riunione o, se prevista in modalita' di videoconferenza, della piattaforma elettronica» -/
structure Call where
  communicated : Date
  medium : Medium
  agenda : Bool
  /-- Place and hour, or platform and hour. -/
  whereAndWhen : Bool

def Call.regular (c : Call) (firstCall : Date) : Bool :=
  decide (c.communicated.addDays 5 ≤ firstCall) && c.medium != .other && c.agenda && c.whereAndWhen

/-- Whether this owner can have the resolution annulled for the call. A resolution taken without calling somebody is not
    void.
    [RD:1942:318 art. 66] «In caso di omessa, tardiva o incompleta convocazione degli aventi diritto, la deliberazione
    assembleare e' annullabile ai sensi dell'articolo 1137 del codice su istanza dei dissenzienti o assenti perche' non
    ritualmente convocati.» -/
def annullableForCall (call : Option Call) (firstCall : Date) (absentOrDissenting : Bool) : Bool :=
  absentOrDissenting && !(call.any (·.regular firstCall))

/-- [RD:1942:262 art. 1136] «l'assemblea in seconda convocazione delibera in un giorno successivo a quello della prima
    e, in ogni caso, non oltre dieci giorni dalla medesima»
    [RD:1942:318 art. 66] «L'assemblea in seconda convocazione non puo' tenersi nel medesimo giorno solare della prima.»
    -/
def secondCallInTime (first second : Date) : Bool := decide (first < second) && decide (second ≤ first.addDays 10)

/-- Whether owners who asked in vain can call the meeting themselves.
    [RD:1942:318 art. 66] «quando ne e' fatta richiesta da almeno due condomini che rappresentino un sesto del valore
    dell'edificio. Decorsi inutilmente dieci giorni dalla richiesta, i detti condomini possono provvedere direttamente
    alla convocazione. In mancanza dell'amministratore, l'assemblea tanto ordinaria quanto straordinaria puo' essere
    convocata a iniziativa di ciascun condomino.» -/
def mayCallThemselves (administrator : Bool) (asking askingValue value : Nat) (asked today : Date) : Bool :=
  !administrator || (decide (2 ≤ asking) && decide (value ≤ 6 * askingValue) && decide (asked.addDays 10 < today))

/-- Whether a proxy may vote for these owners.
    [RD:1942:318 art. 67] «Ogni condomino puo' intervenire all'assemblea anche a mezzo di rappresentante, munito di
    delega scritta. Se i condomini sono piu' di venti, il delegato non puo' rappresentare piu' di un quinto dei
    condomini e del valore proporzionale.»
    [RD:1942:318 art. 67] «All'amministratore non possono essere conferite deleghe per la partecipazione a qualunque
    assemblea.» Reading adopted: neither fifth may be exceeded; the words could also mean that both must be exceeded for
    the ban. -/
def proxyStands (written toAdministrator : Bool) (owners value represented representedValue : Nat) : Bool :=
  written && !toAdministrator &&
    (decide (owners ≤ 20) || (decide (5 * represented ≤ owners) && decide (5 * representedValue ≤ value)))

/-- Whether the usufructuary votes, not the bare owner. `usesOwnRights`: art. 1006, or works under artt. 985 and 986.
    [RD:1942:318 art. 67] «L'usufruttuario di un piano o porzione di piano dell'edificio esercita il diritto di voto
    negli affari che attengono all'ordinaria amministrazione e al semplice godimento delle cose e dei servizi comuni.
    Nelle altre deliberazioni, il diritto di voto spetta ai proprietari, salvi i casi in cui l'usufruttuario intenda
    avvalersi del diritto di cui all'articolo 1006 del codice ovvero si tratti di lavori od opere ai sensi degli
    articoli 985 e 986 del codice.» Both answer for the contributions: [RD:1942:318 art. 67] «Il nudo proprietario e
    l'usufruttuario rispondono solidalmente per il pagamento dei contributi». -/
def usufructuaryVotes (ordinaryOrEnjoyment usesOwnRights : Bool) : Bool := ordinaryOrEnjoyment || usesOwnRights

/-- Resolution that changes the use of common parts. -/
structure ChangeOfUse where
  /-- Days in a row for which the call was posted. -/
  posted : Nat
  /-- Days between its arrival by registered letter or equivalent electronic means and the meeting. -/
  arrivedBefore : Nat
  callNamesPartsAndNewUse : Bool
  resolutionDeclaresSteps : Bool
  harmsStabilityOrSafety : Bool
  altersAppearance : Bool

/-- [RD:1942:262 art. 1117-ter] «La convocazione dell'assemblea deve essere affissa per non meno di trenta giorni
    consecutivi», «in modo da pervenire almeno venti giorni prima della data di convocazione», «La deliberazione deve
    contenere la dichiarazione espressa che sono stati effettuati gli adempimenti di cui ai precedenti commi. Sono
    vietate le modificazioni delle destinazioni d'uso che possono recare pregiudizio alla stabilita' o alla sicurezza
    del fabbricato o che ne alterano il decoro architettonico.» -/
def ChangeOfUse.lawful (c : ChangeOfUse) : Bool :=
  decide (30 ≤ c.posted) && decide (20 ≤ c.arrivedBefore) && c.callNamesPartsAndNewUse && c.resolutionDeclaresSteps &&
    !c.harmsStabilityOrSafety && !c.altersAppearance

/-- The one defect for which the article itself says void.
    [RD:1942:262 art. 1117-ter] «La convocazione dell'assemblea, a pena di nullita', deve indicare le parti comuni
    oggetto della modificazione e la nuova destinazione d'uso.» -/
def ChangeOfUse.callVoid (c : ChangeOfUse) : Bool := !c.callNamesPartsAndNewUse

/-! ## Challenging a resolution -/

inductive Stance where
  | inFavour
  | against
  | abstained
  /-- `told`: day on which the resolution was communicated. -/
  | absent (told : Option Date)
  deriving DecidableEq, Repr

inductive Challenge where
  | notOpen
  | openUntil (lastDay : Date)
  /-- The time has not begun to run. -/
  | noTimeRunning
  /-- The article does not name this person. -/
  | notSaid
  deriving DecidableEq, Repr

private def fromTold : Option Date → Challenge
  | some d => .openUntil (plainExpiry d (.days 30))
  | none => .noTimeRunning

/-- Against a resolution contrary to the law or the regulation.
    [RD:1942:262 art. 1137] «ogni condomino assente, dissenziente o astenuto puo' adire l'autorita' giudiziaria
    chiedendone l'annullamento nel termine perentorio di trenta giorni, che decorre dalla data della deliberazione per i
    dissenzienti o astenuti e dalla data di comunicazione della deliberazione per gli assenti. L'azione di annullamento
    non sospende l'esecuzione della deliberazione, salvo che la sospensione sia ordinata dall'autorita' giudiziaria.»
    Resolutions that are void, and not only annullable, are not mentioned in the article. -/
def challenge (resolved : Date) : Stance → Challenge
  | .inFavour => .notOpen
  | .against | .abstained => .openUntil (plainExpiry resolved (.days 30))
  | .absent told => fromTold told

/-- Against the regulation of a condominium or of a co-ownership.
    [RD:1942:262 art. 1138] «Esso puo' essere impugnato a norma dell'articolo 1107.»
    [RD:1942:262 art. 1107] «Ciascuno dei partecipanti dissenzienti puo' impugnare davanti all'autorita' giudiziaria il
    regolamento della comunione entro trenta giorni dalla deliberazione che lo ha approvato. Per gli assenti il termine
    decorre dal giorno in cui e' stata loro comunicata la deliberazione.» -/
def challengeRegulation (approved : Date) : Stance → Challenge
  | .inFavour => .notOpen
  | .against => .openUntil (plainExpiry approved (.days 30))
  | .abstained => .notSaid
  | .absent told => fromTold told

/-- FINDING: art. 1137 lets who abstained challenge resolutions contrary to the law or the regulation, but art. 1107, to
    which art. 1138 sends the regulation, names only those against and those absent. Whether art. 1137 stays open beside it
    for the resolution that approves the regulation, the text does not say. Art. 66 of the implementing provisions, on
    defects of the call, does not name who abstained either (`annullableForCall`). -/
theorem abstention_and_the_regulation (d : Date) :
    challenge d .abstained = challenge d .against ∧ challengeRegulation d .abstained = .notSaid := ⟨rfl, rfl⟩

/-- Last day for an owner who dissented to keep his own liability apart from a suit that the meeting resolved on.
    [RD:1942:262 art. 1132] «L'atto deve essere notificato entro trenta giorni da quello in cui il condomino ha avuto
    notizia della deliberazione.» -/
def separateFromSuitBy (learned : Date) : Date := plainExpiry learned (.days 30)

/-! ## Clauses of the regulation -/

/-- [RD:1942:262 art. 1138] «Quando in un edificio il numero dei condomini e' superiore a dieci, deve essere formato un
    regolamento» -/
def regulationNeeded (owners : Nat) : Bool := decide (10 < owners)

/-- [RD:1942:262 art. 1129] «Quando i condomini sono piu' di otto, se l'assemblea non vi provvede, la nomina di un
    amministratore e' fatta dall'autorita' giudiziaria» -/
def administratorNeeded (owners : Nat) : Bool := decide (8 < owners)

inductive Clause where
  /-- Departs from a paragraph of an article of the Civil Code. -/
  | departsFromCode (article paragraph : Nat)
  /-- Departs from an article of the implementing provisions. -/
  | departsFromImplementing (article : Nat)
  /-- Takes away from rights that an owner has by deed of purchase or agreement. -/
  | cutsRightsByTitle
  | forbidsPets
  /-- Payment for breaking the regulation; `again`: for a repeated breach. -/
  | sanction (sum : NatCents) (again : Bool)
  deriving DecidableEq, Repr

/-- Whether a clause of the regulation stands. `none`: these articles do not strike it down, which does not mean that it
    stands.
    [RD:1942:262 art. 1138] «Le norme del regolamento non possono in alcun modo menomare i diritti di ciascun condomino,
    quali risultano dagli atti di acquisto e dalle convenzioni, e in nessun caso possono derogare alle disposizioni
    degli articoli 1118, secondo comma, 1119, 1120, 1129, 1131, 1132, 1136 e 1137. Le norme del regolamento non possono
    vietare di possedere o detenere animali domestici.»
    [RD:1942:318 art. 72] «I regolamenti di condominio non possono derogare alle disposizioni dei precedenti articoli
    63, 66, 67 e 69.»
    [RD:1942:318 art. 70] «Per le infrazioni al regolamento di condominio puo' essere stabilito, a titolo di sanzione,
    il pagamento di una somma fino ad euro 200 e, in caso di recidiva, fino ad euro 800.»
    A promise about pets in a deed of purchase or in a contract between two owners is no clause of a regulation: not
    decided. -/
def Clause.stands : Clause → Option Bool
  | .departsFromCode a p =>
      if (a, p) = (1118, 2) ∨ a ∈ [1119, 1120, 1129, 1131, 1132, 1136, 1137] then some false else none
  | .departsFromImplementing a => if a ∈ [63, 66, 67, 69] then some false else none
  | .cutsRightsByTitle | .forbidsPets => some false
  | .sanction s again => some (decide (s ≤ if again then euros 800 else euros 200))

/-- FINDING: of art. 1118 only the ban on renouncing common parts is protected against the regulation. The right to
    leave the central heating, in its fourth paragraph, and the costs of art. 1123 are not on the list. -/
theorem heating_not_on_the_list :
    (Clause.departsFromCode 1118 2).stands = some false ∧ (Clause.departsFromCode 1118 4).stands = none ∧
    (Clause.departsFromCode 1123 1).stands = none := by decide

theorem sanction_limits (s : NatCents) :
    (Clause.stands (.sanction s false) = some true ↔ s ≤ 20000) ∧
    (Clause.stands (.sanction s true) = some true ↔ s ≤ 80000) := by
  simp [Clause.stands, euros]

/-! ## Costs -/

/-- Parts of the owners in a cost shared by value. An agreement goes first.
    [RD:1942:262 art. 1123] «Le spese necessarie per la conservazione e per il godimento delle parti comuni
    dell'edificio, per la prestazione dei servizi nell'interesse comune e per le innovazioni deliberate dalla
    maggioranza sono sostenute dai condomini in misura proporzionale al valore della proprieta' di ciascuno, salvo
    diversa convenzione. Se si tratta di cose destinate a servire i condomini in misura diversa, le spese sono ripartite
    in proporzione dell'uso che ciascuno puo' farne.» In the second case the
    weights are the possible use. The article does not say who must be party to the agreement.
    [RD:1942:262 art. 1118] «Il diritto di ciascun condomino sulle parti comuni, salvo che il titolo non disponga
    altrimenti, e' proporzionale al valore dell'unita' immobiliare che gli appartiene.»
    Only those served pay for stairs, yards, roofs and plants that serve a part of the building: [RD:1942:262 art. 1123]
    «sono a carico del gruppo di condomini che ne trae utilita'». -/
def shares (cost : Rat) (weights : List Rat) : List Rat := weights.map (cost / weights.sum * ·)

theorem sum_scaled (k : Rat) (l : List Rat) : (l.map (k * ·)).sum = k * l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

/-- The parts add up to the cost. -/
theorem shares_add_up (cost : Rat) (w : List Rat) (h : w.sum ≠ 0) : (shares cost w).sum = cost := by
  rw [shares, sum_scaled, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ h, Rat.mul_one]

/-- Stairs and lifts, among the owners whom they serve: half by value, half by the height of the floor above the ground.
    [RD:1942:262 art. 1124] «La spesa relativa e' ripartita tra essi, per meta' in ragione del valore delle singole
    unita' immobiliari e per l'altra meta' esclusivamente in misura proporzionale all'altezza di ciascun piano dal
    suolo.» Which cellars, lofts and roofs count as floors for the half by value (last paragraph) is not modelled. -/
def stairsPart (cost value totalValue height totalHeight : Rat) : Rat :=
  cost / 2 * (value / totalValue) + cost / 2 * (height / totalHeight)

/-- At ground level only the half by value is paid. -/
theorem stairs_at_ground_level (c v tv th : Rat) : stairsPart c v tv 0 th = c / 2 * (v / tv) := by
  simp only [stairsPart, Rat.div_def, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]

/-- Roof terrace used by some only: what they pay for that use, and what is shared by value among all whom it covers.
    [RD:1942:262 art. 1126] «quelli che ne hanno l'uso esclusivo sono tenuti a contribuire per un terzo nella spesa
    delle riparazioni o ricostruzioni del lastrico: gli altri due terzi sono a carico di tutti i condomini dell'edificio
    o della parte di questo a cui il lastrico solare serve, in proporzione del valore del piano o della porzione di
    piano di ciascuno» -/
def terrace (cost : Rat) : Rat × Rat := (cost / 3, 2 * cost / 3)

/-- Floor between two storeys: what the owner above and the owner below pay.
    [RD:1942:262 art. 1125] «sono sostenute in parti eguali dai proprietari dei due piani l'uno all'altro sovrastanti,
    restando a carico del proprietario del piano superiore la copertura del pavimento e a carico del proprietario del
    piano inferiore l'intonaco, la tinta e la decorazione del soffitto» -/
def betweenStoreys (structural flooring ceilingFinish : Rat) : Rat × Rat :=
  (structural / 2 + flooring, structural / 2 + ceilingFinish)

theorem nothing_left_unpaid (c s f p : Rat) :
    (terrace c).1 + (terrace c).2 = c ∧ (betweenStoreys s f p).1 + (betweenStoreys s f p).2 = s + f + p := by
  simp only [terrace, betweenStoreys]
  constructor <;> grind

/-- Whether giving up one's right on the common things ends the duty to pay for them.
    [RD:1942:262 art. 1104] «salva la facolta' di liberarsene con la rinunzia al suo diritto. La rinunzia non giova al
    partecipante che abbia anche tacitamente approvato la spesa.»
    [RD:1942:262 art. 1118] «Il condomino non puo' rinunziare al suo diritto sulle parti comuni. Il condomino non puo'
    sottrarsi all'obbligo di contribuire alle spese per la conservazione delle parti comuni, neanche modificando la
    destinazione d'uso della propria unita' immobiliare, salvo quanto disposto da leggi speciali.» -/
def freedByWaiver (condominium approvedTheCost : Bool) : Bool := !condominium && !approvedTheCost

/-- Whether an owner may leave the central heating or cooling; the article does not ask for the consent of the meeting.
    [RD:1942:262 art. 1118] «se dal suo distacco non derivano notevoli squilibri di funzionamento o aggravi di spesa per
    gli altri condomini. In tal caso il rinunziante resta tenuto a concorrere al pagamento delle sole spese per la
    manutenzione straordinaria dell'impianto e per la sua conservazione e messa a norma.» -/
def mayLeaveHeating (imbalanceOrExtraCost : Finding) : Option Bool := imbalanceOrExtraCost.decide false true

/-- Whether an owner is refunded what he spent on common parts on his own initiative. `none`: authorised spending in a
    condominium, and in a co-ownership what was not necessary or not neglected by the others; these articles do not
    speak of it.
    [RD:1942:262 art. 1134] «Il condomino che ha assunto la gestione delle parti comuni senza autorizzazione
    dell'amministratore o dell'assemblea non ha diritto al rimborso, salvo che si tratti di spesa urgente.»
    [RD:1942:262 art. 1110] «in caso di trascuranza degli altri partecipanti o dell'amministratore, ha sostenuto spese
    necessarie per la conservazione della cosa comune, ha diritto al rimborso» -/
def refunded (condominium authorised urgent necessaryAndNeglected : Bool) : Option Bool :=
  if condominium then (if urgent then some true else if authorised then none else some false)
  else if necessaryAndNeglected then some true else none

/-- Neglect by the others is enough in a co-ownership, not in a condominium. -/
theorem neglect_is_not_urgency :
    refunded false false false true = some true ∧ refunded true false false true = some false := ⟨rfl, rfl⟩

/-- Special fund to set up before extraordinary works. `payments`: sums due by progress, if the contract so provides.
    [RD:1942:262 art. 1135] «costituendo obbligatoriamente un fondo speciale di importo pari all'ammontare dei lavori»,
    «se i lavori devono essere eseguiti in base a un contratto che ne prevede il pagamento graduale in funzione del loro
    progressivo stato di avanzamento, il fondo puo' essere costituito in relazione ai singoli pagamenti dovuti»
    The administrator cannot order such works, [RD:1942:262 art. 1135] «salvo che rivestano carattere urgente». -/
def specialFund (works : NatCents) (nextPayment : Option NatCents) : NatCents := nextPayment.getD works

/-! ## Arrears, buyer and seller -/

/-- Whether the buyer answers, with the seller, for the contributions of `year`; `saleYear`: the year in course. Whether
    calendar years or years of account are meant the article does not say.
    [RD:1942:318 art. 63] «Chi subentra nei diritti di un condomino e' obbligato solidalmente con questo al pagamento
    dei contributi relativi all'anno in corso e a quello precedente.»
    In a simple co-ownership there is no limit of years: [RD:1942:262 art. 1104] «Il cessionario del partecipante e'
    tenuto in solido con il cedente a pagare i contributi da questo dovuti e non versati.» -/
def buyerAnswers (condominium : Bool) (year saleYear : Nat) : Bool :=
  decide (year ≤ saleYear) && (!condominium || decide (saleYear ≤ year + 1))

/-- Whether the seller still answers, with the buyer, for a contribution that accrued on `accrued`. `copySent`: day on
    which the administrator was sent an authentic copy of the deed.
    [RD:1942:318 art. 63] «Chi cede diritti su unita' immobiliari resta obbligato solidalmente con l'avente causa per i
    contributi maturati fino al momento in cui e' trasmessa all'amministratore copia autentica del titolo che determina
    il trasferimento del diritto.» -/
def sellerAnswers (accrued : Date) (copySent : Option Date) : Bool := copySent.all fun d => decide (accrued ≤ d)

/-- Whether an owner in arrears can be cut off from a common service.
    [RD:1942:318 art. 63] «In caso di mora nel pagamento dei contributi che si sia protratta per un semestre,
    l'amministratore puo' sospendere il condomino moroso dalla fruizione dei servizi comuni suscettibili di godimento
    separato.» -/
def maySuspendService (inArrearsSince today : Date) (separateEnjoyment : Bool) : Bool :=
  separateEnjoyment && decide (inArrearsSince.addMonths 6 ≤ today)

/-- [RD:1942:318 art. 63] «I creditori non possono agire nei confronti degli obbligati in regola con i pagamenti, se non
    dopo l'escussione degli altri condomini.» -/
def creditorMayAct (paidUp othersExhausted : Bool) : Bool := !paidUp || othersExhausted

/-! ## Innovations, works, building on top -/

structure Innovation where
  removesBarriers : Bool
  harmsStabilityOrSafety : Bool
  altersAppearance : Bool
  /-- Makes a common part useless even to one owner only. -/
  makesPartUseless : Bool

/-- Whether an innovation is forbidden whatever the majority.
    [RD:1942:262 art. 1120] «Sono vietate le innovazioni che possano recare pregiudizio alla stabilita' o alla sicurezza
    del fabbricato, che ne alterino il decoro architettonico o che rendano talune parti comuni dell'edificio inservibili
    all'uso o al godimento anche di un solo condomino.»
    [L:1989:13 art. 2] «Per la loro realizzazione resta fermo unicamente il divieto di innovazioni che possano recare
    pregiudizio alla stabilita' o alla sicurezza del fabbricato»
    [L:1989:13 art. 2] «Resta fermo quanto disposto dagli articoli 1120, secondo comma, e 1121, terzo comma, del codice
    civile.» -/
def Innovation.forbidden (i : Innovation) : Bool :=
  i.harmsStabilityOrSafety || (!i.removesBarriers && (i.altersAppearance || i.makesPartUseless))

inductive BurdenRule where
  /-- Shared by all. -/
  | allPay
  /-- Those who do not want it pay nothing, and may join later by paying their part. -/
  | unwillingExempt
  /-- Allowed only if the majority bears the whole cost. -/
  | onlyIfMajorityPays
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1121] «Qualora l'innovazione importi una spesa molto gravosa o abbia carattere voluttuario
    rispetto alle particolari condizioni e all'importanza dell'edificio, e consista in opere, impianti o manufatti
    suscettibili di utilizzazione separata, i condomini che non intendono trarne vantaggio sono esonerati da qualsiasi
    contributo nella spesa. Se l'utilizzazione separata non e' possibile, l'innovazione non e' consentita, salvo che la
    maggioranza dei condomini che l'ha deliberata o accettata intenda sopportarne
    integralmente la spesa.» Works against barriers count as luxury in no case:
    [L:1989:13 art. 2] «non sono considerate in alcun caso di carattere voluttuario». -/
def burdenRule (veryCostly luxury removesBarriers separable : Bool) : BurdenRule :=
  if !(veryCostly || (luxury && !removesBarriers)) then .allPay
  else if separable then .unwillingExempt else .onlyIfMajorityPays

/-- Whether an owner may do works in his own unit. He must tell the administrator first in every case.
    [RD:1942:262 art. 1122] «il condomino non puo' eseguire opere che rechino danno alle parti comuni ovvero determinino
    pregiudizio alla stabilita', alla sicurezza o al decoro architettonico dell'edificio. In ogni caso e' data
    preventiva notizia all'amministratore» -/
def ownWorksAllowed (harmCommonParts harmStabilitySafetyOrAppearance : Bool) : Bool :=
  !harmCommonParts && !harmStabilitySafetyOrAppearance

/-- Whether the owner of the top floor, or the exclusive owner of the roof terrace, may build on top. `othersOppose`:
    the other owners object because the look of the building suffers or air or light of the floors below is notably
    less.
    [RD:1942:262 art. 1127] «puo' elevare nuovi piani o nuove fabbriche, salvo che risulti altrimenti dal titolo.», «La
    sopraelevazione non e' ammessa se le condizioni statiche dell'edificio non la consentono. I condomini possono
    altresi' opporsi alla sopraelevazione, se questa pregiudica l'aspetto architettonico dell'edificio ovvero diminuisce
    notevolmente l'aria o la luce dei piani sottostanti.» -/
def mayBuildOnTop (titleForbids structureAllows othersOppose : Bool) : Bool :=
  !titleForbids && structureAllows && !othersOppose

/-- Compensation to the other owners. `floors`: with the new one; `ownPart`: what falls to the builder.
    [RD:1942:262 art. 1127] «un'indennita' pari al valore attuale dell'area da occuparsi con la nuova fabbrica, diviso
    per il numero dei piani, ivi compreso quello da edificare, e detratto l'importo della quota a lui spettante» -/
def topCompensation (areaValue : Rat) (floors : Nat) (ownPart : Rat) : Rat := areaValue / floors - ownPart

/-- Whether each owner can ask for the auction of ground and materials after a ruin. Otherwise the meeting decides on
    rebuilding, and who does not want to take part must sell to the others.
    [RD:1942:262 art. 1128] «Se l'edificio perisce interamente o per una parte che rappresenti i tre quarti del suo
    valore, ciascuno dei condomini puo' richiedere la vendita all'asta del suolo e dei materiali, salvo che sia stato
    diversamente convenuto.»
    [RD:1942:262 art. 1128] «Il condomino che non intende partecipare alla ricostruzione dell'edificio e' tenuto a
    cedere agli altri condomini i suoi diritti, anche sulle parti di sua esclusiva proprieta', secondo la stima che ne
    sara' fatta, salvo che non preferisca cedere i diritti stessi ad alcuni soltanto dei condomini.» -/
def mayAskAuction (lostValue value : Nat) (agreedOtherwise : Bool) : Bool :=
  decide (3 * value ≤ 4 * lostValue) && !agreedOtherwise

/-! ## The administrator -/

/-- Whether the appointment stands: the fee must be itemised when he accepts, also at each renewal; and a person removed
    by the court cannot be appointed again by the meeting.
    [RD:1942:262 art. 1129] «L'amministratore, all'atto dell'accettazione della nomina e del suo rinnovo, deve
    specificare analiticamente, a pena di nullita' della nomina stessa, l'importo dovuto a titolo di compenso per
    l'attivita' svolta.»
    [RD:1942:262 art. 1129] «In caso di revoca da parte dell'autorita' giudiziaria, l'assemblea non puo' nominare
    nuovamente l'amministratore revocato.» What follows from the second breach the article does not say. -/
def appointmentAllowed (feeItemised removedByCourt : Bool) : Bool := feeItemised && !removedByCourt

/-- Whether an administrator appointed on `start`, not removed or replaced and still eligible (`Candidate`), is in office
    on `today`.
    [RD:1942:262 art. 1129] «L'incarico di amministratore ha durata di un anno e si intende rinnovato per eguale
    durata.» «La revoca dell'amministratore puo' essere deliberata in ogni tempo dall'assemblea»
    `none` after the second year: the words can mean one renewal, or a renewal each year. A regulation cannot fix
    another length (`Clause.stands`, art. 1129). -/
def inOffice (start today : Date) : Option Bool :=
  if today < start then some false else if today ≤ plainExpiry start (.years 2) then some true else none

/-- Last day for the administrator to go to court for unpaid contributions.
    [RD:1942:262 art. 1129] «Salvo che sia stato espressamente dispensato dall'assemblea, l'amministratore e' tenuto ad
    agire per la riscossione forzosa delle somme dovute dagli obbligati entro sei mesi dalla chiusura dell'esercizio nel
    quale il credito esigibile e' compreso» -/
def collectBy (yearClosed : Date) (exempted : Bool) : Option Date :=
  if exempted then none else some (plainExpiry yearClosed (.months 6))

structure Candidate where
  civilRights : Bool
  /-- Convicted of one of the crimes that the article lists. -/
  convicted : Bool
  /-- Under a final preventive measure and not rehabilitated. -/
  preventiveMeasure : Bool
  underGuardianship : Bool
  protestedBills : Bool
  schoolDiploma : Bool
  trained : Bool
  /-- One of the owners of the building. -/
  isOwner : Bool
  /-- Administered condominiums for a year within the three years before 18 June 2013. -/
  earlierPractice : Bool

/-- [RD:1942:318 art. 71-bis] «a) che hanno il godimento dei diritti civili; b) che non sono stati condannati per
    delitti contro la pubblica amministrazione», «salvo che non sia intervenuta la riabilitazione; d) che non sono
    interdetti o inabilitati; e) il cui nome non risulta annotato nell'elenco dei protesti cambiari; f) che hanno
    conseguito il diploma di scuola secondaria di secondo grado; g) che hanno frequentato un corso di formazione
    iniziale», «I requisiti di cui alle lettere f) e g) del primo comma non sono necessari qualora
    l'amministratore sia nominato tra i condomini dello stabile.» «e' consentito lo svolgimento dell'attivita' di
    amministratore anche in mancanza dei requisiti di cui alle lettere f) e g) del primo comma. Resta salvo l'obbligo di
    formazione periodica.» Not modelled: companies as administrators, and the periodic training. -/
def Candidate.eligible (c : Candidate) : Bool :=
  c.civilRights && !c.convicted && !c.preventiveMeasure && !c.underGuardianship && !c.protestedBills &&
    ((c.schoolDiploma && c.trained) || c.isOwner || c.earlierPractice)

end ItalianLaw.Civil.Condominium
