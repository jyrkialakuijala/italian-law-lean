import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Transfer of cultural goods

Code of cultural goods (D.Lgs. 22 January 2004, n. 42), artt. 53–64 and 164: which goods cannot be sold, which need an
authorization, the notice to the Ministry, the pre-emption of the State and its times, delivery before the end of the
time, and nullity. Money is cents.

    COVERS DLGS:2004:42 53-64, 164
    LEFT OUT DLGS:2004:42 10: only its paragraphs 3 and 5, on goods of private owners and on recent works, are used
    LEFT OUT DLGS:2004:42 12: only the effect of the verification on the sale is used; its procedure is left out
    LEFT OUT DLGS:2004:42 55: opinions of the superintendent and the region, content agreed with the Ministry, later works
    LEFT OUT DLGS:2004:42 60: how the third person who fixes the value is named, who advances the cost, and the challenge of the value for error or manifest unfairness
    LEFT OUT DLGS:2004:42 63: registers and inspections of dealers; only paragraph 4 on documents is used
    LEFT OUT DLGS:2004:42 64-bis: aims of the control on international circulation; exports are not in this module
-/

namespace ItalianLaw.Public.CulturalGoods

open ItalianLaw.Core

/-! ## Is it a cultural good at all -/

/-- Whether a movable or immovable thing of a private owner is under the rules on transfer. `declared`: its interest was
    declared under art. 13; `procedureNotified`: the owner received the notice that the procedure is open and its time has
    not run out.
    [DLGS:2004:42 art. 10] «Sono altresi' beni culturali, quando sia intervenuta la dichiarazione prevista
    dall'articolo 13»
    [DLGS:2004:42 art. 14] «La comunicazione comporta l'applicazione, in via cautelare, delle disposizioni previste dal
    Capo II, dalla sezione I del Capo III e dalla sezione I del Capo IV del presente Titolo. 5. Gli effetti indicati al
    comma 4 cessano alla scadenza del termine del procedimento di dichiarazione»
    During the procedure only section I of chapter IV applies, not the whole chapter. The text at hand shows no headings of
    sections, so it is not decided here whether the pre-emption (artt. 60–62) is among the rules that apply before the
    declaration. -/
def privateGoodCovered (declared procedureNotified : Bool) : Bool := declared || procedureNotified

/-- Whether a work of art, history or archaeology is too recent for these rules. `exceptionalForNation`: declared for its
    exceptional interest for the heritage of the Nation (art. 10, paragraph 3, letter d-bis).
    [DLGS:2004:42 art. 10] «Salvo quanto disposto dagli articoli 64 e 178, non sono soggette alla disciplina del presente
    titolo le cose indicate al comma 1 e al comma 3, lettere a) ed e), che siano opera di autore vivente o la cui
    esecuzione non risalga ad oltre settanta anni, nonche' le cose indicate al comma 3, lettera d-bis), che siano opera di
    autore vivente o la cui esecuzione non risalga ad oltre cinquanta anni.»
    Not for archives, documents and libraries of private owners, nor for things tied to history (letters b, c and d), nor
    for public collections, archives and libraries (paragraph 2): the sentence does not name them. -/
def tooRecent (authorAlive : Bool) (ageYears : Nat) (exceptionalForNation : Bool) : Bool :=
  authorAlive || decide (ageYears ≤ if exceptionalForNation then 50 else 70)

/-- Of the works that the sentence names, at 51 to 70 years only those of exceptional interest for the Nation are under the
    rules. -/
theorem between_fifty_and_seventy (n : Nat) :
    (tooRecent false n false = true ∧ tooRecent false n true = false) ↔ 50 < n ∧ n ≤ 70 := by
  simp only [tooRecent, Bool.false_or, decide_eq_true_eq, decide_eq_false_iff_not, ite_true, Bool.false_eq_true, ite_false]
  omega

/-! ## Can it be sold -/

inductive Owner where
  /-- The State. -/
  | state
  /-- Region or other *ente pubblico territoriale*. -/
  | regionOrLocal
  | otherPublicBody
  /-- Private legal person without profit, civilly recognised ecclesiastical bodies included. -/
  | nonProfit
  /-- Any other private owner. Not for one that was a public body or a body without profit and changed its legal nature,
      which is not modelled: [DLGS:2004:42 art. 12] «anche qualora i soggetti cui esse appartengono mutino in qualunque modo
      la loro natura giuridica» -/
  | otherPrivate
  deriving DecidableEq, Repr

def Owner.territorial : Owner → Bool
  | .state | .regionOrLocal => true
  | _ => false

inductive Good where
  /-- Immovable or area of archaeological interest. -/
  | archaeological
  /-- Immovable declared a national monument under the rules of its time. -/
  | nationalMonument
  /-- Immovable declared particularly important for its tie with history (art. 10, paragraph 3, letter d). -/
  | historicallyImportantImmovable
  | otherImmovable
  /-- Collection of a museum, gallery or library. -/
  | collection
  | archive
  | singleDocument
  /-- Movable by a living author or at most seventy years old, in a collection of the State, a region or another
      territorial body. -/
  | recentMovableInPublicCollection
  | otherMovable
  deriving DecidableEq, Repr

/-- Verification of the cultural interest under art. 12. It concerns things by an author no longer alive and more than
    seventy years old, of every owner except `otherPrivate`. -/
inductive Verification where
  /-- Ended with a positive result, or not needed because the thing is a cultural good without it (art. 10, paragraphs 2
      and 3). -/
  | notNeededOrPositive
  | notConcluded
  /-- Negative. `released`: the thing was no State property (*demanio*), or was released from it. -/
  | negative (released : Bool)
  deriving DecidableEq, Repr

inductive Regime where
  | inalienable
  /-- The Ministry must authorise the transfer. -/
  | authorisation
  /-- No authorization. The notice of art. 59 is due all the same if the thing is a cultural good. -/
  | free
  deriving DecidableEq, Repr

/-- Whether the thing is a cultural good, or cannot be sold, without any verification, so that a negative one cannot free it.
    [DLGS:2004:42 art. 10] «gli archivi e i singoli documenti dello Stato, delle regioni, degli altri enti pubblici
    territoriali, nonche' di ogni altro ente ed istituto pubblico»
    [DLGS:2004:42 art. 13] «La dichiarazione non e' richiesta per i beni di cui all'articolo 10, comma 2.» -/
def Good.outsideVerification (o : Owner) : Good → Bool
  | .collection | .archive | .singleDocument => o.territorial || o == .otherPublicBody
  | .recentMovableInPublicCollection => true
  | _ => false

/-- Rule for the transfer of a cultural good, or of a thing whose verification is pending or was negative; a thing that is
    `tooRecent` is under none of these rules, except in a public collection. `none`: the articles do not decide.
    [DLGS:2004:42 art. 54] «Sono inalienabili i beni del demanio culturale di seguito indicati: a) gli immobili e le aree di
    interesse archeologico; b) gli immobili dichiarati monumenti nazionali a termini della normativa all'epoca vigente;
    c) le raccolte di musei, pinacoteche, gallerie e biblioteche; d) gli archivi. d-bis) gli immobili dichiarati di
    interesse particolarmente importante ai sensi dell'articolo 10, comma 3, lettera d); d-ter) le cose mobili che siano
    opera di autore vivente o la cui esecuzione non risalga ad oltre settanta anni, se incluse in raccolte appartenenti ai
    soggetti di cui all'articolo 53.»
    «fino alla conclusione del procedimento di verifica previsto dall'articolo 12. Se il procedimento si conclude con esito
    negativo, le cose medesime sono liberamente alienabili, ai fini del presente codice»
    «c) i singoli documenti appartenenti ai soggetti di cui all'articolo 53, nonche' gli archivi e i singoli documenti di
    enti ed istituti pubblici diversi da quelli indicati al medesimo articolo 53»
    [DLGS:2004:42 art. 12] «Le cose di cui al comma 4 e quelle di cui al comma 5 per le quali si sia proceduto alla
    sdemanializzazione sono liberamente alienabili, ai fini del presente codice.»
    [DLGS:2004:42 art. 55] «I beni culturali immobili appartenenti al demanio culturale e non rientranti tra quelli elencati
    nell'articolo 54, comma 1, non possono essere alienati senza l'autorizzazione del Ministero.»
    [DLGS:2004:42 art. 56] «a) l'alienazione dei beni culturali appartenenti allo Stato, alle regioni e agli altri enti
    pubblici territoriali, e diversi da quelli indicati negli articoli 54, commi 1 e 2, e 55, comma 1. b) l'alienazione dei
    beni culturali appartenenti a soggetti pubblici diversi da quelli indicati alla lettera a) o a persone giuridiche
    private senza fine di lucro, ivi compresi gli enti ecclesiastici civilmente riconosciuti»
    [DLGS:2004:42 art. 56] «Rimane ferma l'inalienabilita' disposta dall'articolo 54, comma 1, lettera d-ter).»
    `none`: a negative verification while the thing is still State property, or of a thing that is not subject to one
    (`Good.outsideVerification`); and a recent movable of an owner whose collections letter d-ter does not name. -/
def regime (o : Owner) (g : Good) (v : Verification) : Option Regime :=
  if o = .otherPrivate then some .free
  else match v with
    | .negative released => if released && !g.outsideVerification o then some .free else none
    | .notConcluded => some .inalienable
    | .notNeededOrPositive =>
      if o.territorial then
        match g with
        | .otherImmovable | .otherMovable => some .authorisation
        | _ => some .inalienable
      else match g with
        | .archive | .singleDocument => if o = .otherPublicBody then some .inalienable else some .authorisation
        | .recentMovableInPublicCollection => none
        | _ => some .authorisation

/-- Until the verification has ended, nothing old of a public or non-profit owner can be sold, a painting of an
    ecclesiastical body included. -/
theorem unverified_inalienable (o : Owner) (g : Good) (h : o ≠ .otherPrivate) :
    regime o g .notConcluded = some .inalienable := by simp [regime, h]

/-- A private owner that is no body without profit never needs an authorization. -/
theorem private_owner_free (g : Good) (v : Verification) : regime .otherPrivate g v = some .free := rfl

/-- The same archive cannot be sold by a public body, can be by a private body without profit with an
    authorization, and by another private owner without. -/
theorem archive_by_owner :
    regime .otherPublicBody .archive .notNeededOrPositive = some .inalienable ∧
    regime .nonProfit .archive .notNeededOrPositive = some .authorisation ∧
    regime .otherPrivate .archive .notNeededOrPositive = some .free := by decide

/-- Whether the transfer is allowed. `toldOrInCare`: the Ministry was told before, or has the thing in its care; it counts
    only between public bodies.
    [DLGS:2004:42 art. 54] «I beni e le cose di cui ai commi 1 e 2 possono essere oggetto di trasferimento tra lo Stato, le
    regioni e gli altri enti pubblici territoriali. Qualora si tratti di beni o cose non in consegna al Ministero, del
    trasferimento e' data preventiva comunicazione al Ministero medesimo»
    [DLGS:2004:42 art. 57] «Gli atti che comportano alienazione di beni culturali a favore dello Stato, ivi comprese le
    cessioni in pagamento di obbligazioni tributarie, non sono soggetti ad autorizzazione.»
    [DLGS:2004:42 art. 53] «non possono essere alienati, ne' formare oggetto di diritti a favore di terzi, se non nei limiti e
    con le modalita previsti dal presente codice»
    Art. 57 lifts the authorization, not the ban of art. 54, whose exception names the State, regions and territorial bodies
    only. -/
def transferAllowed (seller buyer : Owner) (g : Good) (v : Verification) (authorised toldOrInCare : Bool) : Option Bool :=
  (regime seller g v).map fun
    | .inalienable => seller.territorial && buyer.territorial && toldOrInCare
    | .authorisation => authorised || buyer == .state
    | .free => true

/-- An authorization does not help where the thing cannot be sold. -/
theorem authorisation_useless (o b : Owner) (g : Good) (v : Verification) (a t : Bool)
    (h : regime o g v = some .inalienable) (hb : b.territorial = false) : transferAllowed o b g v a t = some false := by
  simp [transferAllowed, h, hb]

/-- What the parties do. -/
inductive Act where
  /-- Sale, gift or another act that transfers the thing. -/
  | transfer
  | mortgageOrPledge
  /-- A contract that may lead to the transfer. -/
  | mayLeadToTransfer
  deriving DecidableEq, Repr

/-- Whether an act needs the authorization of art. 56 that a transfer of the same thing needs. `article55`: the thing is an
    immovable of the cultural State property under art. 55; the extension names only the goods of art. 56, so `none`.
    [DLGS:2004:42 art. 56] «La disciplina dettata ai commi precedenti si applica anche alle costituzioni di ipoteca e di
    pegno ed ai negozi giuridici che possono comportare l'alienazione dei beni culturali ivi indicati.»
    [DLGS:2004:42 art. 56] «Non e' soggetta ad autorizzazione l'alienazione delle cose indicate all'articolo 54, comma 2,
    lettera a), secondo periodo.» (`Verification.negative`) -/
def Act.sameRuleAsTransfer (a : Act) (article55 : Bool) : Option Bool :=
  match a with
  | .transfer => some true
  | .mortgageOrPledge | .mayLeadToTransfer => if article55 then none else some true

/-- Whether the Ministry may authorise a transfer under art. 56. `territorial`: the seller is the State, a region or a
    territorial body.
    [DLGS:2004:42 art. 56] «l'autorizzazione puo' essere rilasciata a condizione che i beni medesimi non abbiano interesse
    per le raccolte pubbliche e dall'alienazione non derivi danno alla loro conservazione e non ne sia menomata la pubblica
    fruizione» «l'autorizzazione puo' essere rilasciata a condizione che dalla alienazione non derivi danno alla
    conservazione e alla pubblica fruizione dei beni medesimi»
    `harm`: to the preservation or the public use. -/
def mayAuthorise56 (territorial : Bool) (interestForPublicCollections harm : Finding) : Option Bool :=
  if harm = .established ∨ (territorial = true ∧ interestForPublicCollections = .established) then some false
  else if harm = .unassessed ∨ (territorial = true ∧ interestForPublicCollections = .unassessed) then none
  else some true

/-- Whether an authorization under art. 55 is excluded for the use that the buyer intends.
    [DLGS:2004:42 art. 55] «L'autorizzazione non puo' essere rilasciata qualora la destinazione d'uso proposta sia
    suscettibile di arrecare pregiudizio alla conservazione e fruizione pubblica del bene o comunque risulti non compatibile
    con il carattere storico e artistico del bene medesimo.» -/
def useExcludesAuthorisation (mayHarm incompatible : Finding) : Option Bool :=
  if mayHarm = .established ∨ incompatible = .established then some true
  else if mayHarm = .unassessed ∨ incompatible = .unassessed then none
  else some false

/-- Whether an exchange may be authorised instead. `article55or56`: a good that may be sold with an authorization;
    `pieceOfPublicCollection`: a single piece of a public collection, which cannot be sold.
    [DLGS:2004:42 art. 58] «Il Ministero puo' autorizzare la permuta dei beni indicati agli articoli 55 e 56 nonche' di
    singoli beni appartenenti alle pubbliche raccolte con altri appartenenti ad enti, istituti e privati, anche stranieri,
    qualora dalla permuta stessa derivi un incremento del patrimonio culturale nazionale ovvero l'arricchimento delle
    pubbliche raccolte.» -/
def exchangeMayBeAuthorised (article55or56 pieceOfPublicCollection : Bool) (gain : Finding) : Option Bool :=
  if article55or56 || pieceOfPublicCollection then gain.decide true false else some false

/-! ## What the deed must say -/

/-- What a request of authorization has to contain (art. 55, paragraph 2). -/
inductive Item where
  | presentUse | programmeOfPreservation | aimsOfEnhancement | intendedUse | publicUse
  deriving DecidableEq, Repr

/-- Items needed. `dwellingOrShop`: the immovable is used as a dwelling or for trade.
    [DLGS:2004:42 art. 55] «a) dalla indicazione della destinazione d'uso in atto; b) dal programma delle misure necessarie
    ad assicurare la conservazione del bene; c) dall'indicazione degli obiettivi di valorizzazione»
    «d) dall'indicazione della destinazione d'uso prevista» «e) dalle modalita' di fruizione pubblica del bene»
    «Qualora l'alienazione riguardi immobili utilizzati a scopo abitativo o commerciale, la richiesta di autorizzazione e'
    corredata dai soli elementi di cui al comma 2, lettere a), b) ed e)»
    [DLGS:2004:42 art. 56] «La richiesta di autorizzazione e' corredata dagli elementi di cui all'articolo 55, comma 2, lettere
    a), b) ed e)» -/
def itemsNeeded (article55 dwellingOrShop : Bool) : List Item :=
  if article55 && !dwellingOrShop then
    [.presentUse, .programmeOfPreservation, .aimsOfEnhancement, .intendedUse, .publicUse]
  else [.presentUse, .programmeOfPreservation, .publicUse]

/-- Deed of transfer after an authorization. -/
structure Deed where
  /-- The orders and conditions of the authorization are reproduced. -/
  conditionsReproduced : Bool
  /-- It has a clause that the contract ends if they are not kept. -/
  expressTerminationClause : Bool

/-- Whether the deed has the content that the code prescribes.
    [DLGS:2004:42 art. 55-bis] «Le prescrizioni e condizioni contenute nell'autorizzazione di cui all'articolo 55 sono
    riportate nell'atto di alienazione, del quale costituiscono obbligazione ai sensi dell'articolo 1456 del codice civile
    ed oggetto di apposita clausola risolutiva espressa.»
    [DLGS:2004:42 art. 56] «Le prescrizioni e condizioni contenute nell'autorizzazione sono riportate nell'atto di
    alienazione e sono trascritte, su richiesta del soprintendente, nei registri immobiliari.» -/
def Deed.complete (d : Deed) (article55 : Bool) : Bool :=
  d.conditionsReproduced && (!article55 || d.expressTerminationClause)

/-- Whether a concession or a lease of a public immovable of cultural interest ends without compensation.
    [DLGS:2004:42 art. 55-bis] «fermo restando l'esercizio dei poteri di tutela, da' comunicazione delle accertate
    inadempienze alle amministrazioni alienanti ai fini della risoluzione di diritto dell'atto di alienazione» (the like for a
    sale)
    [DLGS:2004:42 art. 57-bis] «L'inosservanza, da parte del concessionario o del locatario, delle prescrizioni e condizioni
    medesime, comunicata dal soprintendente alle amministrazioni cui i beni pertengono, da' luogo, su richiesta delle stesse
    amministrazioni, alla revoca della concessione o alla risoluzione del contratto, senza indennizzo.» -/
def leaseEnded (conditionsBroken reportedBySuperintendent requestedByOwner : Bool) : Bool :=
  conditionsBroken && reportedBySuperintendent && requestedByOwner

/-! ## Notice to the Ministry -/

/-- Whether an act has to be notified. Gifts, sales of a part and inheritance count too.
    [DLGS:2004:42 art. 59] «Gli atti che trasferiscono, in tutto o in parte, a qualsiasi titolo, la proprieta' o […]
    limitatamente ai beni mobili, la detenzione di beni culturali sono denunciati al Ministero.» -/
def mustNotify (movable transfersOwnership transfersDetention : Bool) : Bool :=
  transfersOwnership || (movable && transfersDetention)

/-- The loan or lease of a painting has to be notified, the lease of a palace has not. -/
theorem lease_of_painting_and_palace : mustNotify true false true = true ∧ mustNotify false false true = false := by decide

/-- How the thing passes. -/
inductive Passage where
  /-- Contract, for money or free, or transfer of the detention. -/
  | contract
  /-- Forced sale, sale in insolvency, or a judgment in place of a contract. -/
  | forcedSaleOrJudgment
  | inheritance
  | legacy
  deriving DecidableEq, Repr

inductive Notifier where
  | transferor | buyer | heir | legatee
  deriving DecidableEq, Repr

/-- [DLGS:2004:42 art. 59] «a) dall'alienante o dal cedente la detenzione, in caso di alienazione a titolo oneroso o gratuito o
    di trasferimento della detenzione; b) dall'acquirente, in caso di trasferimento avvenuto nell'ambito di procedure di
    vendita forzata o fallimentare ovvero in forza di sentenza che produca gli effetti di un contratto di alienazione non
    concluso; c) dall'erede o dal legatario, in caso di successione a causa di morte.» -/
def Passage.notifier : Passage → Notifier
  | .contract => .transferor
  | .forcedSaleOrJudgment => .buyer
  | .inheritance => .heir
  | .legacy => .legatee

/-- Last day of the notice, from the day `start`: for an heir the acceptance or the tax return, for a legatee the
    communication of the notary. For the other cases the article names no starting day; the day of the act is the reading
    adopted.
    [DLGS:2004:42 art. 59] «La denuncia e' effettuata entro trenta giorni»
    «Per l'erede, il termine decorre dall'accettazione dell'eredita' o dalla presentazione della dichiarazione ai competenti
    uffici tributari; per il legatario, il termine decorre dalla comunicazione notarile prevista dall'articolo 623 del codice
    civile, salva rinuncia ai sensi delle disposizioni del codice civile.» -/
def notifyBy (start : Date) : Date := plainExpiry start (.days 30)

structure Notice where
  partiesIdentified : Bool
  signedByParties : Bool
  goodsIdentified : Bool
  placeOfGoods : Bool
  natureAndConditions : Bool
  domicileInItaly : Bool

/-- Whether the notice counts. One missing or imprecise item and it is as if there were none.
    [DLGS:2004:42 art. 59] «a) i dati identificativi delle parti e la sottoscrizione delle medesime o dei loro rappresentanti
    legali; b) i dati identificativi dei beni; c) l'indicazione del luogo ove si trovano i beni; d) l'indicazione della natura
    e delle condizioni dell'atto di trasferimento; e) l'indicazione del domicilio in Italia delle parti ai fini delle eventuali
    comunicazioni previste dal presente Titolo. 5. Si considera non avvenuta la denuncia priva delle indicazioni previste dal
    comma 4 o con indicazioni incomplete o imprecise.» -/
def Notice.counts (n : Notice) : Bool :=
  n.partiesIdentified && n.signedByParties && n.goodsIdentified && n.placeOfGoods && n.natureAndConditions && n.domicileInItaly

/-! ## Pre-emption -/

inductive Contract where
  | sale | contributionToCompany | givenInPayment | exchange
  /-- Sold with other things for one price. -/
  | saleWithOthers
  | gift
  /-- Lease, loan or another transfer of the detention only. -/
  | detentionOnly
  deriving DecidableEq, Repr

/-- Whether the State may take the thing in the place of the buyer.
    [DLGS:2004:42 art. 60] «hanno facolta' di acquistare in via di prelazione i beni culturali alienati a titolo oneroso o
    conferiti in societa'» «La prelazione puo' essere esercitata anche quando il bene sia a qualunque titolo dato in
    pagamento.» -/
def Contract.preemption : Contract → Bool
  | .gift | .detentionOnly => false
  | _ => true

/-- Price that the State pays; `none`: not yet fixed. `official`: value set by the authority that takes the thing;
    `accepted`: by the seller; `byThird`: value set by the third person named by both or by the court.
    [DLGS:2004:42 art. 60] «al medesimo prezzo stabilito nell'atto di alienazione o al medesimo valore attribuito nell'atto di
    conferimento»
    «Qualora il bene sia alienato con altri per un unico corrispettivo o sia ceduto senza previsione di un corrispettivo in
    denaro ovvero sia dato in permuta, il valore economico e' determinato d'ufficio dal soggetto che procede alla
    prelazione»
    «Ove l'alienante non ritenga di accettare la determinazione effettuata ai sensi del comma 2, il valore economico della cosa
    e' stabilito da un terzo»
    No other clause of the sale counts against the State: [DLGS:2004:42 art. 61] «Le clausole del contratto di alienazione non
    vincolano lo Stato.» -/
def preemptionPrice (priceOfThisThing : Option NatCents) (official : NatCents) (accepted : Bool)
    (byThird : Option NatCents) : Option NatCents :=
  match priceOfThisThing with
  | some p => some p
  | none => if accepted then some official else byThird

/-- A price agreed in money for this thing alone binds the State too; its own valuation counts for nothing. -/
theorem agreed_price_holds (p : NatCents) (o : NatCents) (a : Bool) (t : Option NatCents) :
    preemptionPrice (some p) o a t = some p := rfl

/-- State of the notice from which the times run. -/
inductive NoticeState where
  /-- In time and complete, received on this day. -/
  | regular (received : Date)
  /-- Omitted, late or incomplete. `known`: the day on which the Ministry received the late notice or had all its elements;
      `none`: not yet. -/
  | defective (known : Option Date)
  deriving DecidableEq, Repr

/-- Day from which the times run and their length in days: first number for a regular notice, second for another. -/
def NoticeState.ends (regularDays defectiveDays : Nat) : NoticeState → Option Date
  | .regular d => some (plainExpiry d (.days regularDays))
  | .defective known => known.map (fun d => plainExpiry d (.days defectiveDays))

/-- Last day on which the State may exercise the pre-emption and serve the measure; `none`: the time does not yet run.
    [DLGS:2004:42 art. 61] «La prelazione e' esercitata nel termine di sessanta giorni dalla data di ricezione della denuncia
    prevista dall'articolo 59. 2. Nel caso in cui la denuncia sia stata omessa o presentata tardivamente oppure risulti
    incompleta, la prelazione e' esercitata nel termine di centottanta giorni dal momento in cui il Ministero ha ricevuto la
    denuncia tardiva o ha comunque acquisito tutti gli elementi costitutivi della stessa»
    «Entro i termini indicati dai commi 1 e 2 il provvedimento di prelazione e' notificato all'alienante ed all'acquirente.» -/
def stateUntil : NoticeState → Option Date := NoticeState.ends 60 180

/-- Last day for the region or local body to propose that it takes the thing.
    [DLGS:2004:42 art. 62] «La regione e gli altri enti pubblici territoriali, nel termine di venti giorni dalla denuncia,
    formulano al Ministero una proposta di prelazione»
    «Nei casi in cui la denuncia sia stata omessa o presentata tardivamente oppure risulti incompleta, il termine indicato al
    comma 2 e' di novanta giorni» -/
def proposalUntil : NoticeState → Option Date := NoticeState.ends 20 90

/-- Last day for the Ministry to leave the pre-emption to that body.
    [DLGS:2004:42 art. 62] «Il Ministero puo' rinunciare all'esercizio della prelazione, trasferendone la facolta' all'ente
    interessato entro venti giorni dalla ricezione della denuncia.»
    «ed i termini stabiliti al comma 3, primo e secondo periodo, sono, rispettivamente, di centoventi e centottanta giorni» -/
def renunciationUntil : NoticeState → Option Date := NoticeState.ends 20 120

/-- Last day for that body to serve its measure.
    [DLGS:2004:42 art. 62] «adotta il provvedimento di prelazione e lo notifica all'alienante ed all'acquirente entro e non
    oltre sessanta giorni dalla denuncia medesima» (180 days in the cases of paragraph 4, as for `renunciationUntil`). -/
def localBodyUntil : NoticeState → Option Date := NoticeState.ends 60 180

/-- The buyer waits no longer when a region steps in: its last day is that of the State. -/
theorem region_does_not_prolong (n : NoticeState) : localBodyUntil n = stateUntil n := rfl

/-- FINDING: with a regular notice the time of the region to propose and the time of the Ministry to leave it the
    pre-emption end on the same day, so a proposal made on its last day can only be answered that day. With a defective notice
    the Ministry has thirty days more. (Reading adopted: the days from the notice and from its receipt start alike.) -/
theorem no_time_to_answer (d : Date) :
    proposalUntil (.regular d) = renunciationUntil (.regular d) ∧
    proposalUntil (.defective (some d)) = some (d.addDays 90) ∧
    renunciationUntil (.defective (some d)) = some (d.addDays 120) := ⟨rfl, rfl, rfl⟩

/-- Without a notice, and as long as the Ministry does not know all its elements, the time never starts. -/
theorem no_notice_no_end : stateUntil (.defective none) = none := rfl

/-- Day on which the thing becomes property of the State, if the measure was served in time on both.
    [DLGS:2004:42 art. 61] «La proprieta' passa allo Stato dalla data dell'ultima notifica.» -/
def ownershipPasses (n : NoticeState) (servedOnSeller servedOnBuyer : Date) : Option Date :=
  (stateUntil n).bind fun last =>
    let served := Date.max servedOnSeller servedOnBuyer
    if served ≤ last then some served else none

/-- One day late to either of them and the State does not get the thing. -/
theorem sixty_first_day : ownershipPasses (.regular ⟨2027, 3, 1⟩) ⟨2027, 3, 20⟩ ⟨2027, 4, 30⟩ = some ⟨2027, 4, 30⟩ ∧
    ownershipPasses (.regular ⟨2027, 3, 1⟩) ⟨2027, 3, 20⟩ ⟨2027, 5, 1⟩ = none := by decide

/-- Whether the seller is forbidden to deliver, and the sale suspended, on day `today`, for a contract with pre-emption;
    `none`: the text does not decide.
    [DLGS:2004:42 art. 61] «In pendenza del termine prescritto dal comma 1 l'atto di alienazione rimane condizionato
    sospensivamente all'esercizio della prelazione e all'alienante e' vietato effettuare la consegna della cosa.»
    The sentence names only the sixty days of paragraph 1. Before the notice is received that time does not yet run: it is not
    said whether it counts as pending. For a defective notice see `defective_notice_not_decided`. -/
def deliveryForbidden (n : NoticeState) (today : Date) : Option Bool :=
  match n with
  | .regular received => if today < received then none else some (decide (today ≤ plainExpiry received (.days 60)))
  | .defective _ => none

/-- FINDING: paragraph 4 ties the ban on delivery and the suspension to the time of paragraph 1 alone. If the notice was
    omitted, late or incomplete, the State can still take the thing for the 180 days of paragraph 2, and the article does not
    say whether the ban and the suspension hold during that time. (Whether the contract is void is another question:
    `voidFor`.) -/
theorem defective_notice_not_decided (known today : Date) :
    deliveryForbidden (.defective (some known)) today = none ∧
    stateUntil (.defective (some known)) = some (known.addDays 180) := ⟨rfl, rfl⟩

/-- Whether the buyer may withdraw. [DLGS:2004:42 art. 61] «Nel caso in cui il Ministero eserciti la prelazione su parte
    delle cose alienate, l'acquirente ha facolta' di recedere dal contratto.» -/
def buyerMayWithdraw (thingsSold thingsTaken : Nat) : Bool := decide (0 < thingsTaken) && decide (thingsTaken < thingsSold)

/-! ## Clauses and nullity -/

inductive Defect where
  /-- The thing cannot be sold (`transferAllowed` is false for want of any exception). -/
  | inalienableThing
  /-- The authorization is missing. -/
  | noAuthorisation
  /-- The deed lacks what art. 55-bis or art. 56 prescribes (`Deed.complete`). -/
  | conditionsNotReproduced
  /-- A clause or agreement that binds the seller to deliver while delivery is forbidden. -/
  | deliveryWithinSixtyDays
  /-- An agreement not to notify the act to the Ministry. -/
  | agreementNotToNotify
  /-- The act was not notified, or was late or incompletely. -/
  | noticeMissing
  deriving DecidableEq, Repr

/-- Whether the act or clause with this fault is void; `none`: the text does not decide.
    [DLGS:2004:42 art. 164] «Le alienazioni, le convenzioni e gli atti giuridici in genere, compiuti contro i divieti stabiliti
    dalle disposizioni del Titolo I della Parte seconda, o senza l'osservanza delle condizioni e modalita' da esse prescritte,
    sono nulli. 2. Resta salva la facolta' del Ministero di esercitare la prelazione ai sensi dell'articolo 61, comma 2.»
    For the two agreements, only they are void by these words; whether the rest of the sale falls is not said here.
    `agreementNotToNotify`: the notice is a duty and not one of the bans. Reading adopted: art. 59 is mandatory, since the
    times of the pre-emption depend on it, and an agreement against it is void also by the general rule:
    [RD:1942:262 art. 1418] «Il contratto e' nullo quando e' contrario a norme imperative, salvo che la legge disponga
    diversamente.»
    `noticeMissing`: two readings. The notice is one of the prescribed ways, and paragraph 2 keeps the pre-emption of exactly
    this case, so the sale is void; or the notice follows a sale already made, which therefore was not made without it. -/
def voidFor : Defect → Option Bool
  | .noticeMissing => none
  | _ => some true

/-! ## Dealers and documents -/

/-- Last day for the private owner, possessor or holder of an archive to tell the superintendent of historical documents
    acquired. For dealers, auction houses and officials in charge of sales the paragraph names no time.
    [DLGS:2004:42 art. 63] «hanno l'obbligo di comunicare al soprintendente l'elenco dei documenti di interesse storico posti in
    vendita. Allo stesso obbligo sono soggetti i privati proprietari, possessori o detentori a qualsiasi titolo di archivi
    che acquisiscano documenti aventi il medesimo interesse, entro novanta giorni dall'acquisizione.» -/
def documentsReportedBy (acquired : Date) : Date := plainExpiry acquired (.days 90)

/-- Last day for the superintendent to open the procedure of declaration after such a communication.
    [DLGS:2004:42 art. 63] «Entro novanta giorni dalle comunicazioni di cui al presente comma dalla comunicazione il
    soprintendente puo' avviare il procedimento di cui all'articolo 13.» -/
def declarationOpenedBy (reported : Date) : Date := plainExpiry reported (.days 90)

/-- Papers that a seller of works of art or antiques has to give to the buyer. Recent works are included: art. 10 leaves this
    duty in force for them (`tooRecent`). -/
inductive Papers where
  /-- Documents on authenticity, or at least the probable attribution, and on the provenance. -/
  | documentation
  /-- A declaration with all the information available. `documentationExists`: the seller has the documents. -/
  | declaration (documentationExists : Bool)
  | nothing
  deriving DecidableEq, Repr

/-- Whether a professional or habitual seller has done this duty. The article does not say what follows for the sale if not.
    [DLGS:2004:42 art. 64] «Chiunque esercita l'attivita' di vendita al pubblico, di esposizione a fini di commercio o di
    intermediazione finalizzata alla vendita di opere di pittura, di scultura, di grafica ovvero di oggetti d' antichita' o di
    interesse storico od archeologico, o comunque abitualmente vende le opere o gli oggetti medesimi, ha l'obbligo di consegnare
    all'acquirente la documentazione»
    «ovvero, in mancanza, di rilasciare, con le modalita' previste dalle disposizioni legislative e regolamentari in materia di
    documentazione amministrativa, una dichiarazione recante tutte le informazioni disponibili sull'autenticita' o la probabile
    attribuzione e la provenienza» -/
def Papers.sufficient : Papers → Bool
  | .documentation => true
  | .declaration documentationExists => !documentationExists
  | .nothing => false

end ItalianLaw.Public.CulturalGoods
