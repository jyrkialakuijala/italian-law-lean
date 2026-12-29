import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Money
import ItalianLaw.Core.Terms

/-!
# Agreements on separation, divorce, children and support

By which route spouses and parents reach a binding agreement and what it may contain; what parents may settle about
their children; support (*alimenti*): how much, from when, and what can be agreed about the claim.
Text: D.L. 12 September 2014, n. 132, artt. 6 and 12; Civil Code, artt. 147, 148, 158, 315–316-bis, 337–337-octies,
433–448-bis. The order of those who owe support is in `Family/Parenthood.lean`, the proportional contribution of the
parents and the family home in `Family/Marriage.lean`.

    COVERS DL:2014:132 6, 12
    COVERS RD:1942:262 147, 148, 158, 315-316, 337, 433-448
    LEFT OUT RD:1942:262 315: equal status of all children; no rule on agreements
    LEFT OUT RD:1942:262 337: supervision by the guardianship judge; no rule on agreements
    LEFT OUT RD:1942:262 433, 434, 436, 448-bis: who owes support and in which order is modelled in Family/Parenthood.lean
    LEFT OUT RD:1942:262 442, 446: orders of the court when several claim support or until the amount is settled
    LEFT OUT L:2016:76 1: only paragraph 25 is used, which carries artt. 6 and 12 over to civil unions
-/

namespace ItalianLaw.Family.SeparationAgreements

open ItalianLaw.Core

/-! ## The routes -/

inductive Route where
  /-- Joint claim to the court. -/
  | court
  /-- Negotiation assisted by lawyers. -/
  | lawyers
  /-- Agreement before the mayor as civil registrar. -/
  | registrar
  /-- A writing between the parties and nothing else. -/
  | privateWriting
  deriving DecidableEq, Repr

inductive Subject where
  | separation
  | divorce
  /-- Change of the conditions of separation or divorce. -/
  | changeOfConditions
  /-- Custody and upkeep of children born outside marriage. -/
  | childrenOutsideMarriage
  /-- Allowance asked by an adult child who is not self-sufficient. -/
  | adultChildAllowance
  /-- *Alimenti* of art. 433. -/
  | support
  deriving DecidableEq, Repr

/-- Children whose presence changes the route. The text does not say whether children of only one of the spouses
    count. -/
structure Children where
  minor : Bool
  /-- Adult, incapable or severely disabled. -/
  adultIncapable : Bool
  adultNotSelfSufficient : Bool
  deriving DecidableEq, Repr

def Children.toProtect (c : Children) : Bool := c.minor || c.adultIncapable || c.adultNotSelfSufficient

/-- Whether an agreement on the subject can be made by the route. `separatedLongEnough`: the case of art. 3, first
    paragraph, number 2), letter b) of L. 898/1970, with its months (`Marriage.separationMonths`).
    [DL:2014:132 art. 6] «La convenzione di negoziazione assistita da almeno un avvocato per parte puo' essere
    conclusa tra coniugi al fine di raggiungere una soluzione consensuale di separazione personale, di cessazione
    degli effetti civili del matrimonio, di scioglimento del matrimonio nei casi di cui all'articolo 3, primo comma,
    numero 2), lettera b), della legge 1º dicembre 1970, n. 898, e successive modificazioni, di modifica delle
    condizioni di separazione o di divorzio.» «tra i genitori al fine di raggiungere una soluzione consensuale per la
    disciplina delle modalita' di affidamento e mantenimento dei figli minori nati fuori del matrimonio» «per la
    determinazione dell'assegno di mantenimento richiesto ai genitori dal figlio maggiorenne economicamente non
    autosufficiente e per la determinazione degli alimenti, ai sensi dell'articolo 433 del codice civile, e per la
    modifica di tali determinazioni.»
    [DL:2014:132 art. 12] «I coniugi possono concludere, innanzi al sindaco, quale ufficiale dello stato civile» «un
    accordo di separazione personale ovvero, nei casi di cui all'articolo 3, primo comma, numero 2), lettera b)» «Le
    disposizioni di cui al presente articolo non si applicano in presenza di figli minori, di figli maggiorenni
    incapaci o portatori di handicap grave ai sensi dell'articolo 3, comma 3, della legge 5 febbraio 1992, n. 104,
    ovvero economicamente non autosufficienti.»
    [RD:1940:1443 art. 473-bis.47] «Per le domande di separazione personale dei coniugi, scioglimento o cessazione
    degli effetti civili del matrimonio, scioglimento dell'unione civile e regolamentazione dell'esercizio della
    responsabilita' genitoriale nei confronti dei figli nati fuori dal matrimonio, nonche' per quelle di modifica
    delle relative condizioni».
    A private writing neither separates (art. 158, below) nor divorces: [RD:1942:262 art. 149] «Il matrimonio si
    scioglie con la morte di uno dei coniugi e negli altri casi previsti dalla legge.»
    Civil unions: [L:2016:76 art. 1] «agli articoli 6 e 12 del decreto-legge 12 settembre 2014, n. 132».
    `none`: not decided by these articles (other grounds of divorce; subjects that the rule on joint claims does not
    name; a private settlement of what does not concern the status of the spouses). -/
def routeOpen (r : Route) (s : Subject) (c : Children) (separatedLongEnough : Bool) : Option Bool :=
  match r, s with
  | .lawyers, .divorce => some separatedLongEnough
  | .lawyers, _ => some true
  | .registrar, .separation | .registrar, .changeOfConditions => some (!c.toProtect)
  | .registrar, .divorce => some (!c.toProtect && separatedLongEnough)
  | .registrar, _ => some false
  | .court, .separation | .court, .changeOfConditions | .court, .childrenOutsideMarriage => some true
  | .court, .divorce => if separatedLongEnough then some true else none
  | .court, .adultChildAllowance | .court, .support => none
  | .privateWriting, .separation | .privateWriting, .divorce => some false
  | .privateWriting, _ => none

/-- One child to protect closes the registry office, for a change of conditions as well. -/
theorem registrar_closed_by_children (s : Subject) (c : Children) (l : Bool) (h : c.toProtect = true) :
    routeOpen .registrar s c l = some false := by
  cases s <;> simp [routeOpen, h]

/-- Whatever can be agreed before the registrar can be agreed through lawyers. -/
theorem lawyers_wider_than_registrar (s : Subject) (c : Children) (l : Bool)
    (h : routeOpen .registrar s c l = some true) : routeOpen .lawyers s c l = some true := by
  cases s <;> simp_all [routeOpen]

/-- A separation that the spouses only agreed among themselves.
    [RD:1942:262 art. 158] «La separazione per il solo consenso dei coniugi non ha effetto senza l'omologazione del
    giudice.» The two routes without a court take the place of the measures of the court; see
    `LawyersAgreement.hasEffect` and `registrarAgreementStands`. -/
def consensualSeparationHasEffect (approvedByCourt : Bool) : Bool := approvedByCourt

/-- The way back needs nobody. [RD:1942:262 art. 157] «I coniugi possono di comune accordo far cessare gli effetti
    della sentenza di separazione, senza che sia necessario l'intervento del giudice, con una espressa dichiarazione
    o con un comportamento non equivoco che sia incompatibile con lo stato di separazione.» -/
def separationUndone (bothAgree expressDeclaration unequivocalConduct : Bool) : Bool :=
  bothAgree && (expressDeclaration || unequivocalConduct)

/-! ## Agreement through lawyers -/

inductive Clearance where
  | nothing
  /-- *Nullaosta*: the prosecutor sees no irregularity. -/
  | noObjection
  /-- Authorized as answering the interest of the children, by the prosecutor or after the hearing of the president.
  -/
  | authorized
  deriving DecidableEq, Repr

structure LawyersAgreement where
  lawyersOfFirst : Nat
  lawyersOfSecond : Nat
  children : Children
  clearance : Clearance
  deriving DecidableEq, Repr

/-- Whether the agreement takes the place of the decision of the court.
    [DL:2014:132 art. 6] «assistita da almeno un avvocato per parte» «In mancanza di figli minori, di figli
    maggiorenni incapaci o portatori di handicap grave ai sensi dell'articolo 3, comma 3, della legge 5 febbraio
    1992, n. 104, ovvero economicamente non autosufficienti, l'accordo raggiunto a seguito di convenzione di
    negoziazione assistita e' trasmesso al procuratore della Repubblica presso il tribunale competente il quale,
    quando non ravvisa irregolarita', comunica agli avvocati di tutte le parti il nullaosta» «il quale, quando
    ritiene che l'accordo risponde all'interesse dei figli, lo autorizza» «L'accordo raggiunto a seguito della
    convenzione produce gli effetti e tiene luogo dei provvedimenti giudiziali». -/
def LawyersAgreement.hasEffect (a : LawyersAgreement) : Bool :=
  decide (1 ≤ a.lawyersOfFirst) && decide (1 ≤ a.lawyersOfSecond) &&
    (a.clearance == .authorized || (a.clearance == .noObjection && !a.children.toProtect))

/-- One lawyer for both is not enough, whatever the prosecutor says. -/
theorem shared_lawyer_not_enough (a : LawyersAgreement) (h : a.lawyersOfSecond = 0) : a.hasEffect = false := by
  simp [LawyersAgreement.hasEffect, h]

/-- With children to protect, the absence of irregularities is not enough. -/
theorem children_need_authorization (a : LawyersAgreement) (h : a.children.toProtect = true)
    (k : a.hasEffect = true) : a.clearance = .authorized := by
  simp [LawyersAgreement.hasEffect, h] at k; exact k.2

/-- Last day to send the agreement to the prosecutor when there are children to protect, and for the lawyers to send
    a copy to the civil registrar. [DL:2014:132 art. 6] «deve essere trasmesso entro il termine di dieci giorni al
    procuratore della Repubblica» «L'avvocato della parte e' obbligato a trasmettere, entro il termine di dieci
    giorni, all'ufficiale dello stato civile». The text does not say from which day either limit runs: `start` is an
    input. No effect on the agreement is stated for a delay. -/
def sendBy (start : Date) : Date := plainExpiry start (.days 10)

/-- FINDING: the fine, lowest and highest, in cents, has lost its object. It is set for [DL:2014:132 art. 6] «All'avvocato
    che viola l'obbligo di cui al comma 3, terzo periodo, e' applicata la sanzione amministrativa pecuniaria da euro
    2.000 ad euro 10.000.» In the text in force the third sentence of paragraph 3 begins with [DL:2014:132 art. 6]
    «Nell'accordo si da' atto»; the duty to send the copy to the registrar, for which the fine is imposed by the
    municipality that makes the entry, is the fourth. By the letter a lawyer who does not send it is not fined. -/
def lateLawyerFine : Nat × Nat := (euros 2000, euros 10000)

/-! ## Agreement before the registrar -/

/-- [DL:2014:132 art. 12] «Nei soli casi di separazione personale, ovvero di cessazione degli effetti civili del
    matrimonio o di scioglimento del matrimonio secondo condizioni concordate, l'ufficiale dello stato civile, quando
    riceve le dichiarazioni dei coniugi, li invita a comparire di fronte a se' non prima di trenta giorni dalla
    ricezione per la conferma dell'accordo» «La mancata comparizione equivale a mancata conferma dell'accordo». A
    lawyer is optional: «con l'assistenza facoltativa di un avvocato». -/
def registrarAgreementStands (s : Subject) (declared : Date) (confirmed : Option Date) : Bool :=
  match s, confirmed with
  | .changeOfConditions, _ => true
  | .separation, some d | .divorce, some d => decide (declared.addDays 30 ≤ d)
  | _, _ => false

/-- A spouse who does not come back prevents a separation, but not a change of its conditions. -/
theorem absence_undoes_only_status (declared : Date) :
    registrarAgreementStands .separation declared none = false ∧
    registrarAgreementStands .divorce declared none = false ∧
    registrarAgreementStands .changeOfConditions declared none = true := ⟨rfl, rfl, rfl⟩

/-! ## Transfers of property and payment at once -/

inductive TransferPact where
  /-- The agreement cannot contain it. -/
  | excluded
  /-- It binds to transfer, but does not itself transfer. -/
  | obligationOnly
  /-- The parties may settle it in the claim; the article does not describe the effect. -/
  | allowed
  deriving DecidableEq, Repr

/-- A clause that transfers land or other property, by route.
    [DL:2014:132 art. 12] «L'accordo non puo' contenere patti di trasferimento patrimoniale.»
    [DL:2014:132 art. 6] «Gli eventuali patti di trasferimento immobiliari contenuti nell'accordo hanno effetti
    obbligatori.»
    [RD:1940:1443 art. 473-bis.51] «Con il ricorso le parti possono anche regolamentare, in tutto o in parte, i loro
    rapporti patrimoniali.»
    Of movables in an agreement through lawyers the text does not speak, nor does it say whether a periodic allowance
    is a transfer in the sense of art. 12, nor what follows if the agreement contains an excluded clause. -/
def transferPact (r : Route) (immovable : Bool) : Option TransferPact :=
  match r with
  | .registrar => some .excluded
  | .lawyers => if immovable then some .obligationOnly else none
  | .court => some .allowed
  | .privateWriting => none

/-- Whether an allowance after divorce may be paid at once, so that nothing more can be asked.
    [L:1970:898 art. 5] «Su accordo delle parti la corresponsione puo' avvenire in unica soluzione ove questa sia
    ritenuta equa dal tribunale. In tal caso non puo' essere proposta alcuna successiva domanda di contenuto
    economico.»
    [DL:2014:132 art. 6] «Quando la negoziazione assistita ha ad oggetto lo scioglimento o la cessazione degli
    effetti civili del matrimonio o lo scioglimento dell'unione civile, le parti possono stabilire, nell'accordo, la
    corresponsione di un assegno in unica soluzione. In tal caso la valutazione di equita' e' effettuata dagli
    avvocati, mediante certificazione di tale pattuizione».
    `fair`: found by the court, or certified by the lawyers. `none`: the registrar has nobody to judge fairness, and
    these articles do not say whether such a payment is a transfer that art. 12 excludes; before divorce they provide
    nothing. -/
def paymentAtOnceIsFinal (r : Route) (s : Subject) (fair : Finding) : Option Bool :=
  match r, s with
  | .court, .divorce | .lawyers, .divorce => fair.decide true false
  | _, _ => none

/-! ## What parents may settle about their children

    The rights are the child's: [RD:1942:262 art. 315-bis] «Il figlio ha diritto di essere mantenuto, educato,
    istruito e assistito moralmente dai genitori», [RD:1942:262 art. 147] «Il matrimonio impone ad ambedue i coniugi
    l'obbligo di mantenere, istruire, educare e assistere moralmente i figli», to be performed [RD:1942:262 art. 148]
    «secondo quanto previsto dall'articolo 316-bis». The rules hold for children of married and unmarried parents:
    [RD:1942:262 art. 337-bis] «In caso di separazione, scioglimento, cessazione degli effetti civili, annullamento,
    nullita' del matrimonio e nei procedimenti relativi ai figli nati fuori del matrimonio si applicano le
    disposizioni del presente capo.» -/

inductive ParentsClause where
  /-- Shares in the upkeep that are not proportional to income. -/
  | otherShares
  /-- Custody, times, manner of the contribution. -/
  | custodyAndTimes
  /-- One parent is to owe nothing at all, or the claim of the child is given up. -/
  | freesOneParent
  /-- The terms may never be reviewed. -/
  | noReview
  deriving DecidableEq, Repr

/-- Whether the court takes the clause as it is. `fitsChildren`: the court finds it not contrary to the interest of
    the children.
    [RD:1942:262 art. 337-ter] «Prende atto, se non contrari all'interesse dei figli, degli accordi intervenuti tra i
    genitori» «Salvo accordi diversi liberamente sottoscritti dalle parti, ciascuno dei genitori provvede al
    mantenimento dei figli in misura proporzionale al proprio reddito».
    [RD:1942:262 art. 316-bis] «I genitori devono adempiere i loro obblighi nei confronti dei figli in proporzione
    alle rispettive sostanze e secondo la loro capacita' di lavoro professionale o casalingo.»
    [RD:1942:262 art. 337-quinquies] «I genitori hanno diritto di chiedere in ogni tempo la revisione delle
    disposizioni concernenti l'affidamento dei figli, l'attribuzione dell'esercizio della responsabilita' genitoriale
    su di essi e delle eventuali disposizioni relative alla misura e alla modalita' del contributo.»
    Against the interest of the children nothing stands. `none` otherwise for the last two clauses: the text lets the
    parents choose another measure than the proportion, and does not say whether one may be freed altogether; it
    gives the right to a review at any time, and does not say whether it can be given up. -/
def ParentsClause.accepted (c : ParentsClause) (fitsChildren : Finding) : Option Bool :=
  match c with
  | .otherShares | .custodyAndTimes => fitsChildren.decide true false
  | .freesOneParent | .noReview => if fitsChildren = .denied then some false else none

/-- No agreement of the parents passes against the interest of the children, and none before it has been weighed. -/
theorem interest_of_children_decides (c : ParentsClause) :
    c.accepted .denied = some false ∧ c.accepted .unassessed = none := by cases c <;> decide

/-- Yearly adjustment of the allowance for a child, in basis points.
    [RD:1942:262 art. 337-ter] «L'assegno e' automaticamente adeguato agli indici ISTAT in difetto di altro parametro
    indicato dalle parti o dal giudice.» A clause that excludes every adjustment is not described by the text. -/
def adjustment (otherParameter : Option BasisPoints) (istat : BasisPoints) : BasisPoints := otherParameter.getD istat

/-- An agreement that says nothing on adjustment does not freeze the allowance. -/
theorem silence_does_not_freeze (istat : BasisPoints) : adjustment none istat = istat := rfl

inductive Payee where
  | child
  /-- Whoever the court names. -/
  | asCourtSays
  deriving DecidableEq, Repr

/-- To whom the allowance for an adult child who is not independent is paid.
    [RD:1942:262 art. 337-septies] «Il giudice, valutate le circostanze, puo' disporre in favore dei figli
    maggiorenni non indipendenti economicamente il pagamento di un assegno periodico. Tale assegno, salvo diversa
    determinazione del giudice, e' versato direttamente all'avente diritto. Ai figli maggiorenni portatori di
    handicap grave si applicano integralmente le disposizioni previste in favore dei figli minori.» An agreement of
    the parents on the payee is not among the exceptions. -/
def adultAllowancePayee (courtSaysOtherwise : Bool) : Payee := if courtSaysOtherwise then .asCourtSays else .child

inductive Custody where
  | shared
  | sole
  deriving DecidableEq, Repr

inductive Decider where
  /-- Both, by agreement; the court if they disagree. -/
  | bothParents
  | eachAlone
  | custodian
  deriving DecidableEq, Repr

/-- Who takes a decision for the child. `major`: of greater interest, on instruction, education, health, habitual
    residence.
    [RD:1942:262 art. 316] «I genitori di comune accordo stabiliscono la residenza abituale del minore e adottano le
    scelte relative alla sua istruzione ed educazione.»
    [RD:1942:262 art. 337-ter] «sono assunte di comune accordo tenendo conto delle capacita', dell'inclinazione
    naturale e delle aspirazioni dei figli. In caso di disaccordo la decisione e' rimessa al giudice. Limitatamente
    alle decisioni su questioni di ordinaria amministrazione, il giudice puo' stabilire che i genitori esercitino la
    responsabilita' genitoriale separatamente.»
    [RD:1942:262 art. 337-quater] «Il genitore cui sono affidati i figli in via esclusiva, salva diversa disposizione
    del giudice, ha l'esercizio esclusivo della responsabilita' genitoriale su di essi» «Salvo che non sia
    diversamente stabilito, le decisioni di maggiore interesse per i figli sono adottate da entrambi i genitori.»
    Sole custody is granted «facendo salvi, per quanto possibile, i diritti del minore previsti dal primo comma
    dell'articolo 337-ter». `otherwise`: the court has laid down something else; under sole custody its order then
    says who decides (`none`). -/
def decider (c : Custody) (major otherwise : Bool) : Option Decider :=
  match c, major with
  | .shared, true => some .bothParents
  | .shared, false => some (if otherwise then .eachAlone else .bothParents)
  | .sole, true => if otherwise then none else some .bothParents
  | .sole, false => if otherwise then none else some .custodian

/-- Sole custody alone does not take the major decisions away from the other parent. -/
theorem major_decisions_stay_joint (c : Custody) : decider c true false = some .bothParents := by cases c <;> rfl

/-- Last day to tell the other parent of a change of residence, while there are minor children.
    [RD:1942:262 art. 337-sexies] «ciascuno dei genitori e' obbligato a comunicare all'altro, entro il termine
    perentorio di trenta giorni, l'avvenuto cambiamento di residenza o di domicilio. La mancata comunicazione obbliga
    al risarcimento del danno». -/
def tellOfMoveBy (moved : Date) : Date := plainExpiry moved (.days 30)

/-- When the grandparents and other ascendants step in, the nearest first.
    [RD:1942:262 art. 316-bis] «Quando i genitori non hanno mezzi sufficienti, gli altri ascendenti, in ordine di
    prossimita', sono tenuti a fornire ai genitori stessi i mezzi necessari affinche' possano adempiere i loro doveri
    nei confronti dei figli.» The amount in cents that they supply, towards what the children need. -/
def ascendantsSupply (need meansOfParents : Nat) : Nat := need - meansOfParents

/-- Last day to oppose the order to pay part of the income directly.
    [RD:1942:262 art. 316-bis] «le parti ed il terzo debitore possono proporre opposizione nel termine di venti
    giorni dalla notifica.» -/
def opposeBy (served : Date) : Date := proceduralExpiry served (.days 20)

/-! ## Support: how much and from when -/

/-- Who pays, as far as it changes the measure. -/
inductive Payer where
  /-- `left`: what is still there of the gift, in cents. -/
  | donee (left : Nat)
  | sibling
  | other
  deriving DecidableEq, Repr

/-- Upper limit of support, in cents. `need`: what the life of the claimant requires, with regard to the social
    position; `strictNeed`: the strictly necessary, for a minor with education.
    [RD:1942:262 art. 438] «Non devono tuttavia superare quanto sia necessario per la vita dell'alimentando, avuto
    pero' riguardo alla sua posizione sociale. Il donatario non e' tenuto oltre il valore della donazione tuttora
    esistente nel suo patrimonio.»
    [RD:1942:262 art. 439] «Tra fratelli e sorelle gli alimenti sono dovuti nella misura dello stretto necessario.
    Possono comprendere anche le spese per l'educazione e l'istruzione se si tratta di minore».
    Within the limit the amount follows [RD:1942:262 art. 438] «in proporzione del bisogno di chi li domanda e delle
    condizioni economiche di chi deve somministrarli», which the court weighs. -/
def supportLimit (p : Payer) (need strictNeed : Nat) : Nat :=
  match p with
  | .donee left => min need left
  | .sibling => strictNeed
  | .other => need

/-- Nobody owes more than the need. -/
theorem limit_within_need (p : Payer) (need strictNeed : Nat) (h : strictNeed ≤ need) :
    supportLimit p need strictNeed ≤ need := by
  cases p <;> simp only [supportLimit] <;> omega

/-- [RD:1942:262 art. 438] «Gli alimenti possono essere chiesti solo da chi versa in istato di bisogno e non e' in
    grado di provvedere al proprio mantenimento.» -/
def mayClaimSupport (inNeed canProvide : Finding) : Option Bool :=
  match inNeed, canProvide with
  | .denied, _ | _, .established => some false
  | .established, .denied => some true
  | _, _ => none

/-- [RD:1942:262 art. 437] «Il donatario e' tenuto, con precedenza su ogni altro obbligato, a prestare gli alimenti
    al donante, a meno che si tratti di donazione fatta in riguardo di un matrimonio o di una donazione
    rimuneratoria.» -/
def doneeOwes (inViewOfMarriage remuneratory : Bool) : Bool := !inViewOfMarriage && !remuneratory

/-- First day for which support is due. `demand`: the day on which the debtor was put in default.
    [RD:1942:262 art. 445] «Gli alimenti sono dovuti dal giorno della domanda giudiziale o dal giorno della
    costituzione in mora dell'obbligato, quando questa costituzione sia entro sei mesi seguita dalla domanda
    giudiziale.» -/
def supportFrom (claim : Date) (demand : Option Date) : Date :=
  match demand with
  | none => claim
  | some d => if d ≤ claim ∧ claim ≤ plainExpiry d (.months 6) then d else claim

/-- A demand can only bring the start forward, and one that is followed by the claim too late brings nothing. -/
theorem demand_only_helps (claim d : Date) :
    supportFrom claim (some d) ≤ claim ∧ (plainExpiry d (.months 6) < claim → supportFrom claim (some d) = claim) := by
  constructor
  · unfold supportFrom
    dsimp only
    split
    · next h => exact h.1
    · exact Date.le_refl _
  · intro h
    have : ¬ claim ≤ plainExpiry d (.months 6) := fun k => Int.not_le.2 h k
    simp [supportFrom, this]

/-- Whether support is still due on a day. [RD:1942:262 art. 448] «L'obbligo degli alimenti cessa con la morte
    dell'obbligato, anche se questi li ha somministrati in esecuzione di sentenza.» -/
def supportRunsOn (day : Date) (death : Option Date) : Bool :=
  match death with
  | none => true
  | some d => decide (day ≤ d)

/-- How support is given: the debtor chooses, unless the court has laid down the manner.
    [RD:1942:262 art. 443] «ha la scelta di adempiere questa obbligazione o mediante un assegno alimentare
    corrisposto in periodi anticipati, o accogliendo e mantenendo nella propria casa colui che vi ha diritto.
    L'autorita' giudiziaria puo' pero', secondo le circostanze, determinare il modo di somministrazione.» In urgent
    need the court may charge one debtor alone, «salvo il regresso verso gli altri». -/
inductive Manner where
  | allowanceInAdvance
  | inTheHome
  deriving DecidableEq, Repr

def manner (chosen : Manner) (setByCourt : Option Manner) : Manner := setByCourt.getD chosen

/-- [RD:1942:262 art. 444] «L'assegno alimentare prestato secondo le modalita' stabilite non puo' essere nuovamente
    richiesto, qualunque uso l'alimentando ne abbia fatto.» -/
def mayAskAgain (paidAsLaidDown : Bool) : Bool := !paidAsLaidDown

/-- Whether the court can free a debtor of a later degree when one of an earlier degree turns out to be able to pay.
    [RD:1942:262 art. 440] «l'autorita' giudiziaria non puo' liberare l'obbligato di grado posteriore se non quando
    abbia imposto all'obbligato di grado anteriore di somministrare gli alimenti.» -/
def mayFreeLaterDebtor (earlierCanPay earlierOrdered : Bool) : Bool := earlierCanPay && earlierOrdered

/-! ## Support: what can be agreed about the claim -/

inductive Claim where
  /-- *Alimenti* of artt. 433 and following. -/
  | support
  /-- Maintenance or allowance of a separated or divorced spouse. -/
  | spouseMaintenance
  | childMaintenance
  deriving DecidableEq, Repr

inductive SupportClause where
  | assignment (c : Claim)
  /-- The debtor sets off what the other owes; for arrears or for what is to come. -/
  | setOff (c : Claim) (arrears : Bool)
  /-- The claim is given up in advance. -/
  | waiver (c : Claim)
  /-- Dispute settled by mutual concessions. `withdrawn`: the right is by nature, or by an express rule, not at the
      disposal of the parties. -/
  | settlement (withdrawn : Finding)
  /-- Those concerned agree on amount, distribution or manner. -/
  | terms
  deriving DecidableEq, Repr

inductive Standing where
  | stands
  /-- The text excludes it without naming the consequence. -/
  | forbidden
  | void
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 447] «Il credito alimentare non puo' essere ceduto. L'obbligato agli alimenti non puo' opporre
    all'altra parte la compensazione, neppure quando si tratta di prestazioni arretrate.»
    [RD:1942:262 art. 1966] «La transazione e' nulla se tali diritti, per loro natura o per espressa disposizione di
    legge, sono sottratti alla disponibilita' delle parti.»
    [RD:1942:262 art. 441] «Se gli obbligati non sono concordi sulla misura, sulla distribuzione e sul modo di
    somministrazione degli alimenti, provvede l'autorita' giudiziaria secondo le circostanze.» So they may agree; a
    later change of means is still for the court: [RD:1942:262 art. 440] «per la cessazione, la riduzione o
    l'aumento, secondo le circostanze.»

    `none`, the text does not decide:
    - giving up support in advance: artt. 433–448-bis have no rule on it. They forbid assignment and set-off only.
      Between spouses during the marriage see art. 160 in `PropertyRegime.Clause.contents`; after separation
      [RD:1942:262 art. 156] «Resta fermo l'obbligo di prestare gli alimenti di cui agli articoli 433 e seguenti.»;
    - assignment and set-off of maintenance: art. 447 speaks of support, and does not say whether maintenance counts
    as such;
    - a settlement, until it is established whether the right is at the disposal of the parties. -/
def SupportClause.standing : SupportClause → Option Standing
  | .assignment .support | .setOff .support _ => some .forbidden
  | .assignment _ | .setOff _ _ | .waiver _ => none
  | .settlement withdrawn => withdrawn.decide .void .stands
  | .terms => some .stands

/-- Arrears are treated like support still to come: neither can be set off. -/
theorem arrears_no_exception (a b : Bool) :
    (SupportClause.setOff .support a).standing = (SupportClause.setOff .support b).standing := rfl

/-- The model keeps the two apart: the chapter on support excludes the assignment, and has no rule on a waiver. For a
    settlement art. 1966 may give the answer. -/
theorem waiver_not_regulated (c : Claim) :
    (SupportClause.waiver c).standing = none ∧
    (SupportClause.assignment .support).standing = some .forbidden := ⟨rfl, rfl⟩

end ItalianLaw.Family.SeparationAgreements
