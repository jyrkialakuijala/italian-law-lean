import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Contract for works and contract with a self-employed worker

The *appalto* (a contractor with an organisation at his own risk) and the *contratto d'opera* (a person who works
mainly by himself): price, variations, revision, acceptance, defects with their time limits, withdrawal, loss.
Text: Civil Code, artt. 1655–1677-bis and 2222–2228. Public works contracts are not modelled.

COVERS RD:1942:262 1655-1677
COVERS RD:1942:262 2222-2228
LEFT OUT RD:1942:262 1663: duty of the contractor to report defects of the client's materials; no term or consequence stated
LEFT OUT RD:1942:262 1677: reference to the rules on supply for continuing services, as far as compatible
-/

namespace ItalianLaw.Civil.Works

open ItalianLaw.Core

/-- The two contracts. -/
inductive Kind where
  /-- *Appalto.* -/
  | works
  /-- *Contratto d'opera.* -/
  | ownLabour
  deriving DecidableEq, Repr

/-- What the parties promised. -/
structure Engagement where
  /-- With an organisation of the necessary means, managed at his own risk. -/
  organisedAtOwnRisk : Bool
  mainlyOwnLabour : Bool
  subordinate : Bool
  /-- The relation has rules of its own in Book IV of the code. -/
  specialRulesInBookIV : Bool
  deriving DecidableEq, Repr

/-- Which contract it is; `none`: neither definition fits, or both do.
    [RD:1942:262 art. 1655] «con organizzazione dei mezzi necessari e con gestione a proprio rischio, il compimento di
    un'opera o di un servizio verso un corrispettivo in danaro»
    [RD:1942:262 art. 2222] «con lavoro prevalentemente proprio e senza vincolo di subordinazione nei confronti del
    committente, si applicano le norme di questo capo, salvo che il rapporto abbia una disciplina particolare nel
    libro IV» -/
def Engagement.kind (e : Engagement) : Option Kind :=
  let own := e.mainlyOwnLabour && !e.subordinate && !e.specialRulesInBookIV
  match e.organisedAtOwnRisk, own with
  | true, false => some .works
  | false, true => some .ownLabour
  | _, _ => none

/-- Whether the rules on sale take the place of those on the worker's contract.
    [RD:1942:262 art. 2223] «anche se la materia e' fornita dal prestatore d'opera, purche' le parti non abbiano avuto
    prevalentemente in considerazione la materia, nel qual caso si applicano le norme sulla vendita» -/
def saleRulesInstead (workerSuppliesMaterial materialMainlyInView : Bool) : Bool :=
  workerSuppliesMaterial && materialMainlyInView

/-- Who supplies the material of the works; `true`: the contractor.
    [RD:1942:262 art. 1658] «deve essere fornita dall'appaltatore, se non e' diversamente stabilito dalla convenzione o
    dagli usi» -/
def contractorSuppliesMaterial (agreementOrUsage : Option Bool) : Bool := agreementOrUsage.getD true

/-- Whether a subcontract is permitted. The article does not state the consequence of one that is not.
    [RD:1942:262 art. 1656] «L'appaltatore non puo' dare in subappalto l'esecuzione dell'opera o del servizio, se non e'
    stato autorizzato dal committente.» -/
def subcontractPermitted (authorisedByClient : Bool) : Bool := authorisedByClient

/-- Whether a part of a contract for logistic services follows the rules on carriage, "in any case". In force
    from 24 October 2026.
    [RD:1942:262 art. 1677-bis] «servizi di logistica relativi alle attivita' di ricezione, trasformazione, deposito,
    custodia, spedizione, trasferimento e distribuzione di beni di un altro soggetto, alle attivita' di trasferimento di
    cose da un luogo a un altro si applicano in ogni caso le norme relative al contratto di trasporto» -/
def carriageRulesApply (logisticServicesForAnother movesThings : Bool) : Bool :=
  logisticServicesForAnother && movesThings

/-! ## Price -/

inductive PriceSource where
  | agreement | tariffOrUsage | judge
  deriving DecidableEq, Repr

/-- A contract silent on the price is not void for that: the price is found elsewhere, in the same order for both
    contracts.
    [RD:1942:262 art. 1657] «Se le parti non hanno determinato la misura del corrispettivo ne' hanno stabilito il modo di
    determinarla, essa e' calcolata con riferimento alle tariffe esistenti o agli usi; in mancanza, e' determinata dal
    giudice.»
    [RD:1942:262 art. 2225] «Il corrispettivo, se non e' convenuto dalle parti e non puo' essere determinato secondo le
    tariffe professionali o gli usi, e' stabilito dal giudice in relazione al risultato ottenuto e al lavoro
    normalmente necessario per ottenerlo.» -/
def priceSource (agreed tariffOrUsage : Bool) : PriceSource :=
  if agreed then .agreement else if tariffOrUsage then .tariffOrUsage else .judge

/-- The judge comes last: he sets the price only when there is nothing else. -/
theorem judge_sets_price_iff (a t : Bool) : priceSource a t = .judge ↔ a = false ∧ t = false := by
  cases a <;> cases t <;> decide

/-! ## Variations of the project -/

/-- The amount of the variations is above one sixth of the whole price agreed. -/
def aboveSixth (price variations : NatCents) : Prop := price < 6 * variations

instance (p v : NatCents) : Decidable (aboveSixth p v) := inferInstanceAs (Decidable (_ < _))

/-- Whether the client may order variations. `notableChange`: they bring notable changes in the nature of the work or
    in the quantities of the single categories of work.
    [RD:1942:262 art. 1661] «Il committente puo' apportare variazioni al progetto, purche' il loro ammontare non superi il
    sesto del prezzo complessivo convenuto.», «non si applica quando le variazioni, pur essendo contenute nei limiti
    suddetti, importano notevoli modificazioni della natura dell'opera o dei quantitativi nelle singole categorie di
    lavori previste nel contratto»
    Reading adopted: what then does not apply is the power to order the variations; by the letter the words could also
    reach the right to be paid for them. -/
def clientMayOrder (price variations : NatCents) (notableChange : Finding) : Option Bool :=
  if aboveSixth price variations then some false else notableChange.decide false true

/-- Who thought of the change. -/
inductive VariationOrigin where
  /-- The contractor's change; `authorisationInWriting`: the client allowed it, and this is proved in writing. -/
  | proposedByContractor (authorisationInWriting : Bool)
  /-- An order that the client was entitled to give (`clientMayOrder`). -/
  | orderedByClient
  deriving DecidableEq, Repr

/-- Whether the contractor is paid for additional work; `none`: the articles do not say.
    [RD:1942:262 art. 1659] «L'appaltatore non puo' apportare variazioni alle modalita' convenute dell'opera se il
    committente non le ha autorizzate. L'autorizzazione si deve provare per iscritto. Anche quando le modificazioni sono
    state autorizzate, l'appaltatore, se il prezzo dell'intera opera e' stato determinato globalmente, non ha diritto a
    compenso per le variazioni o per le aggiunte, salvo diversa pattuizione.»
    [RD:1942:262 art. 1661] «L'appaltatore ha diritto al compenso per i maggiori lavori eseguiti, anche se il prezzo
    dell'opera era stato determinato globalmente.» -/
def extraWorkPaid (o : VariationOrigin) (lumpSum payAgreed : Bool) : Option Bool :=
  match o with
  | .orderedByClient => some true
  | .proposedByContractor false => none
  | .proposedByContractor true => if payAgreed then some true else if lumpSum then some false else none

/-- Under a lump sum the same extra work is paid if the client ordered it and unpaid if he only allowed it. -/
theorem order_or_leave :
    extraWorkPaid .orderedByClient true false = some true ∧
    extraWorkPaid (.proposedByContractor true) true false = some false := ⟨rfl, rfl⟩

/-- Withdrawal of the contractor when variations are necessary for work *a regola d'arte*. The judge settles them, and
    the price, if the parties do not agree.
    [RD:1942:262 art. 1660] «Se l'importo delle variazioni supera il sesto del prezzo complessivo convenuto, l'appaltatore
    puo' recedere dal contratto e puo' ottenere, secondo le circostanze, un'equa indennita'.» -/
def contractorMayWithdraw (price necessaryVariations : NatCents) : Prop := aboveSixth price necessaryVariations

instance (p v : NatCents) : Decidable (contractorMayWithdraw p v) := inferInstanceAs (Decidable (aboveSixth _ _))

/-- Withdrawal of the client in the same case, for which no fraction is given.
    [RD:1942:262 art. 1660] «Se le variazioni sono di notevole entita', il committente puo' recedere dal contratto ed e'
    tenuto a corrispondere un equo indennizzo.» -/
def clientMayWithdrawForVariations (notable : Finding) : Option Bool := notable.decide true false

/-- One sixth divides what the client may impose from what sets the contractor free; exactly a sixth still binds him. -/
theorem sixth_divides (p v : NatCents) :
    (contractorMayWithdraw p v → ∀ n, clientMayOrder p v n = some false) ∧
    (¬ contractorMayWithdraw p v → clientMayOrder p v .denied = some true) := by
  constructor
  · intro h n
    have h' : aboveSixth p v := h
    simp [clientMayOrder, h']
  · intro h
    have h' : ¬ aboveSixth p v := h
    simp [clientMayOrder, h', Finding.decide]

/-! ## Revision of the price -/

/-- Greatest revision, in cents, for a change of cost of `change` cents up or down; rounded down.
    [RD:1942:262 art. 1664] «Qualora per effetto di circostanze imprevedibili si siano verificati aumenti o diminuzioni nel
    costo dei materiali o della mano d'opera, tali da determinare un aumento o una diminuzione superiori al decimo del
    prezzo complessivo convenuto, l'appaltatore o il committente possono chiedere una revisione del prezzo medesimo. La
    revisione puo' esser accordata solo per quella differenza che eccede il decimo.»
    The article does not say whether the parties may exclude the revision. -/
def revision (price change : NatCents) (unforeseeable : Bool) : NatCents :=
  if unforeseeable then (10 * change - price) / 10 else 0

/-- Up to one tenth nothing is due, and there is no cliff: each party always bears the first tenth himself. -/
theorem first_tenth_is_borne (p c : NatCents) :
    (10 * c ≤ p → revision p c true = 0) ∧ (p ≤ 10 * c → 10 * revision p c true + p ≤ 10 * c) := by
  simp only [revision, ite_true]
  dsimp only [NatCents] at *
  omega

/-- On a price of 100 000 euros a rise of cost by 15 000 allows a revision of 5 000. -/
theorem revision_example : revision (euros 100000) (euros 15000) true = euros 5000 := by decide

/-- [RD:1942:262 art. 1664] «difficolta' di esecuzione derivanti da cause geologiche, idriche e simili, non previste dalle
    parti, che rendano notevolmente piu' onerosa la prestazione dell'appaltatore, questi ha diritto a un equo compenso» -/
def difficultyCompensated (naturalCause foreseenByParties : Bool) (notablyMoreOnerous : Finding) : Option Bool :=
  if naturalCause && !foreseenByParties then notablyMoreOnerous.decide true false else some false

/-! ## Progress, verification, acceptance -/

/-- What follows when the client set a fair term to work properly and the term passed in vain.
    [RD:1942:262 art. 1662] «trascorso inutilmente il termine stabilito, il contratto e' risoluto, salvo il diritto del
    committente al risarcimento del danno»
    [RD:1942:262 art. 2224] «Trascorso inutilmente il termine fissato, il committente puo' recedere dal contratto, salvo
    il diritto al risarcimento dei danni.» -/
inductive AfterTerm where
  | contractEnded | clientMayWithdraw
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1662] «il committente puo' fissare un congruo termine entro il quale l'appaltatore si deve conformare
    a tali condizioni»
    [RD:1942:262 art. 2224] «il committente puo' fissare un congruo termine, entro il quale il prestatore d'opera deve
    conformarsi a tali condizioni» `none`: no fair term was set, or it was kept. -/
def afterTerm (k : Kind) (fairTermSet keptTerm : Bool) : Option AfterTerm :=
  if fairTermSet && !keptTerm then
    some (match k with | .works => .contractEnded | .ownLabour => .clientMayWithdraw)
  else none

/-- How the finished work was received. -/
structure Reception where
  /-- The client declared that he accepts. -/
  declared : Bool
  /-- Invited to verify, he left it undone without good reason. -/
  skippedWithoutReason : Bool
  /-- He did not communicate the result within a short term. -/
  resultWithheld : Bool
  /-- He took delivery without reservation. -/
  takenWithoutReserve : Bool
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1665] «Se, nonostante l'invito fattogli dall'appaltatore, il committente tralascia di procedere alla
    verifica senza giusti motivi, ovvero non ne comunica il risultato entro un breve termine, l'opera si considera
    accettata. Se il committente riceve senza riserve la consegna dell'opera, questa si considera accettata ancorche' non
    si sia proceduto alla verifica.» -/
def Reception.accepted (r : Reception) : Bool :=
  r.declared || r.skippedWithoutReason || r.resultWithheld || r.takenWithoutReserve

/-- Whether the price is due. `otherwise`: what a pact or a contrary usage says for the present moment.
    [RD:1942:262 art. 1665] «Salvo diversa pattuizione o uso contrario, l'appaltatore ha diritto al pagamento del
    corrispettivo quando l'opera e' accettata dal committente.» -/
def Reception.priceDue (r : Reception) (otherwise : Option Bool) : Bool := otherwise.getD r.accepted

/-- Whether payment for a part makes its acceptance presumed, in works to be done by parts.
    [RD:1942:262 art. 1666] «Il pagamento fa presumere l'accettazione della parte di opera pagata; non produce questo effetto
    il versamento di semplici acconti.» -/
def paymentPresumesAcceptance (paid merelyOnAccount : Bool) : Bool := paid && !merelyOnAccount

/-! ## Defects of the work -/

/-- Facts on a difference from the contract or a defect. -/
structure WorkDefect where
  accepted : Bool
  known : Bool
  /-- For a contract for works: recognisable; for the worker's contract: easily so. -/
  recognisable : Bool
  /-- Kept silent in bad faith by the contractor, or hidden with intent by the worker. -/
  concealed : Bool
  deriving DecidableEq, Repr

/-- Whether the warranty is due, in either contract.
    [RD:1942:262 art. 1667] «La garanzia non e' dovuta se il committente ha accettato l'opera e le difformita' o i vizi
    erano da lui conosciuti o erano riconoscibili, purche', in questo caso, non siano stati in mala fede taciuti
    dall'appaltatore.»
    [RD:1942:262 art. 2226] «L'accettazione espressa o tacita dell'opera libera il prestatore d'opera dalla responsabilita'
    per difformita' o per vizi della medesima, se all'atto dell'accettazione questi erano noti al committente o
    facilmente riconoscibili, purche' in questo caso non siano stati dolosamente occultati.»
    Reading adopted: "in this case" is that of the recognisable defect, not of the known one. The articles say nothing on
    a clause that excludes the warranty. -/
def WorkDefect.warranted (d : WorkDefect) : Bool :=
  !(d.accepted && (d.known || (d.recognisable && !d.concealed)))

/-- Before acceptance nothing is lost, not even for a defect in plain sight. -/
theorem no_loss_before_acceptance (d : WorkDefect) (h : d.accepted = false) : d.warranted = true := by
  simp [WorkDefect.warranted, h]

/-- Days for the notice of a defect.
    [RD:1942:262 art. 1667] «entro sessanta giorni dalla scoperta»
    [RD:1942:262 art. 2226] «entro otto giorni dalla scoperta» -/
def noticeDays : Kind → Nat
  | .works => 60
  | .ownLabour => 8

/-- Years for the action, from delivery.
    [RD:1942:262 art. 1667] «L'azione contro l'appaltatore si prescrive in due anni dal giorno della consegna dell'opera.»
    [RD:1942:262 art. 2226] «L'azione si prescrive entro un anno dalla consegna.» -/
def actionYears : Kind → Nat
  | .works => 2
  | .ownLabour => 1

/-- Course of a claim for defects. Whether acceptance has freed the contractor or the worker is in
    `WorkDefect.warranted`. -/
structure WorkClaim where
  kind : Kind
  delivery : Date
  discovery : Date
  notice : Option Date
  /-- The contractor acknowledged the defect or concealed it. -/
  acknowledgedOrConcealed : Bool
  /-- The defect was hidden. -/
  hidden : Bool
  deriving DecidableEq, Repr

/-- The term is one of forfeiture (*decadenza*), so the calendar alone counts (`Core.plainExpiry`). -/
def WorkClaim.noticeInTime (c : WorkClaim) : Bool :=
  c.notice.any fun n => decide (n ≤ plainExpiry c.discovery (.days (noticeDays c.kind)))

/-- A limitation, moved past a holiday. -/
def WorkClaim.actionEnds (c : WorkClaim) : Date := civilExpiry c.delivery (.years (actionYears c.kind))

/-- When notice is not needed: each article has a case of its own.
    [RD:1942:262 art. 1667] «La denunzia non e' necessaria se l'appaltatore ha riconosciuto le difformita' o i vizi o se li
    ha occultati.»
    [RD:1942:262 art. 2226] «Il committente deve, a pena di decadenza, denunziare le difformita' e i vizi occulti al
    prestatore d'opera entro otto giorni dalla scoperta.»
    Reading adopted: «occulti» goes with both nouns, so that a departure from the contract in plain sight needs no notice
    either. -/
def WorkClaim.noticeExcused (c : WorkClaim) : Bool :=
  match c.kind with
  | .works => c.acknowledgedOrConcealed
  | .ownLabour => !c.hidden

/-- The client may sue on day `on`. Interruption and suspension are in `Limitation.lean`. -/
def WorkClaim.maySue (c : WorkClaim) (on : Date) : Bool :=
  (c.noticeInTime || c.noticeExcused) && decide (c.discovery ≤ on) && decide (on ≤ c.actionEnds)

/-- The client, sued for payment, may plead the warranty at any later time; `none`: the articles do not decide. So for
    the worker's contract, on which nothing is said, and for a contractor who acknowledged or concealed the defect: notice
    is then not necessary (`WorkClaim.noticeExcused`), but this sentence asks for it without repeating the exception.
    [RD:1942:262 art. 1667] «Il committente convenuto per il pagamento puo' sempre far valere la garanzia, purche' le
    difformita' o i vizi siano stati denunziati entro sessanta giorni dalla scoperta e prima che siano decorsi i due anni
    dalla consegna.» -/
def WorkClaim.mayPlead (c : WorkClaim) : Option Bool :=
  match c.kind with
  | .works =>
      if c.noticeInTime && c.notice.any fun n => decide (n ≤ plainExpiry c.delivery (.years 2)) then some true
      else if c.acknowledgedOrConcealed then none else some false
  | .ownLabour => none

/-- FINDING: the letter of art. 2226 does not repeat the exemption from notice of art. 1667. A client who gave no notice
    of a hidden defect loses the action against a self-employed worker even if the worker acknowledged or concealed the
    defect, while against a contractor he keeps it. -/
theorem no_exemption_against_the_worker (c : WorkClaim) (on : Date) (hn : c.notice = none) :
    (c.kind = .ownLabour → c.hidden = true → c.maySue on = false) ∧
    (c.kind = .works → c.acknowledgedOrConcealed = true → c.discovery ≤ on → on ≤ c.actionEnds →
      c.maySue on = true) := by
  constructor
  · intro h hh
    simp [WorkClaim.maySue, WorkClaim.noticeInTime, WorkClaim.noticeExcused, hn, h, hh]
  · intro h a d e
    simp [WorkClaim.maySue, WorkClaim.noticeInTime, WorkClaim.noticeExcused, hn, h, a, d, e]

inductive WorkRemedy where
  /-- Removal of the defect at the contractor's expense. -/
  | removal
  | priceReduction
  | termination
  deriving DecidableEq, Repr

/-- Remedies of the client, in both contracts. Damages are added in case of fault (`damagesFor`).
    [RD:1942:262 art. 1668] «Il committente puo' chiedere che le difformita' o i vizi siano eliminati a spese
    dell'appaltatore, oppure che il prezzo sia proporzionalmente diminuito», «Se pero' le difformita' o i vizi dell'opera
    sono tali da renderla del tutto inadatta alla sua destinazione, il committente puo' chiedere la risoluzione del
    contratto.»
    [RD:1942:262 art. 2226] «I diritti del committente nel caso di difformita' o di vizi dell'opera sono regolati dall'art.
    1668.» -/
def workRemedyOpen (whollyUnfit : Finding) : WorkRemedy → Option Bool
  | .termination => whollyUnfit.decide true false
  | _ => some true

/-- [RD:1942:262 art. 1668] «salvo il risarcimento del danno nel caso di colpa dell'appaltatore» -/
def damagesFor (fault : Fault) : Bool := fault != .none

/-! ## Ruin and serious defects of buildings -/

/-- A building or another immovable thing meant by its nature to last long, that fell in ruin in whole or part, is in
    evident danger of ruin or shows serious defects. -/
structure Ruin where
  /-- By a defect of the ground or of the construction. -/
  groundOrConstruction : Bool
  completion : Date
  /-- The day on which the ruin, the danger or the serious defect showed itself. -/
  occurred : Date
  discovery : Date
  notice : Date
  deriving DecidableEq, Repr

/-- The contractor answers on day `on` to the client and those who have the right from him.
    [RD:1942:262 art. 1669] «Quando si tratta di edifici o di altre cose immobili destinate per loro natura a lunga durata,
    se, nel corso di dieci anni dal compimento, l'opera, per vizio del suolo o per difetto della costruzione, rovina in
    tutto o in parte, ovvero presenta evidente pericolo di rovina o gravi difetti, l'appaltatore e' responsabile nei
    confronti del committente e dei suoi aventi causa, purche' sia fatta la denunzia entro un anno dalla scoperta. Il
    diritto del committente si prescrive in un anno dalla denunzia.»
    Only the last of the three terms is a limitation and moves past a holiday. -/
def Ruin.claimOpen (r : Ruin) (on : Date) : Bool :=
  r.groundOrConstruction && decide (r.occurred ≤ (Span.years 10).lastDay r.completion) &&
    decide (r.notice ≤ plainExpiry r.discovery (.years 1)) && decide (on ≤ civilExpiry r.notice (.years 1))

/-- A serious defect of a house, found eight years after delivery: the ordinary action has ended, this one is open. -/
theorem serious_defect_outlives_the_ordinary_action :
    (WorkClaim.mk .works ⟨2018, 3, 1⟩ ⟨2026, 3, 2⟩ (some ⟨2026, 3, 10⟩) true true).maySue ⟨2026, 6, 1⟩ = false ∧
    (Ruin.mk true ⟨2018, 3, 1⟩ ⟨2026, 3, 2⟩ ⟨2026, 3, 2⟩ ⟨2026, 3, 10⟩).claimOpen ⟨2026, 6, 1⟩ = true := by decide

/-- What shows itself after ten years is never covered. -/
theorem nothing_after_ten_years (r : Ruin) (h : ¬ r.occurred ≤ (Span.years 10).lastDay r.completion) (on : Date) :
    r.claimOpen on = false := by simp [Ruin.claimOpen, h]

/-- [RD:1942:262 art. 1670] «deve, sotto pena di decadenza, comunicare ad essi la denunzia entro sessanta giorni dal
    ricevimento» -/
def recourseAgainstSubcontractor (noticeReceived passedOn : Date) : Bool :=
  decide (passedOn ≤ plainExpiry noticeReceived (.days 60))

/-! ## Withdrawal, impossibility, loss -/

/-- What the client pays to withdraw at will, also after the work has begun, in both contracts.
    [RD:1942:262 art. 1671] «Il committente puo' recedere dal contratto, anche se e' stata iniziata l'esecuzione dell'opera o
    la prestazione del servizio, purche' tenga indenne l'appaltatore delle spese sostenute, dei lavori eseguiti e del
    mancato guadagno.»
    [RD:1942:262 art. 2227] «ancorche' sia iniziata l'esecuzione dell'opera, tenendo indenne il prestatore d'opera delle
    spese, del lavoro eseguito e del mancato guadagno» -/
def withdrawalSum (expenses workDone lostProfit : NatCents) : NatCents := expenses + workDone + lostProfit

/-- Payment when the work became impossible through nobody's fault, in a contract for works; quantities in the same
    unit, rounded down. `useful` is the part of use to the client.
    [RD:1942:262 art. 1672] «il committente deve pagare la parte dell'opera gia' compiuta, nei limiti in cui e' per lui
    utile, in proporzione del prezzo pattuito per l'opera intera»
    For the worker's contract no such measure is given:
    [RD:1942:262 art. 2228] «ha diritto ad un compenso per il lavoro prestato in relazione all'utilita' della parte
    dell'opera compiuta» -/
def impossibilityPay (k : Kind) (price : NatCents) (done useful whole : Nat) : Option NatCents :=
  match k with
  | .works => some (price * min done useful / whole)
  | .ownLabour => none

/-- What is of no use to the client is not paid, and the whole price is never exceeded. -/
theorem impossibility_bounds (price : NatCents) (done useful whole : Nat) (h : done ≤ whole) :
    impossibilityPay .works price done 0 whole = some 0 ∧
    ∀ x, impossibilityPay .works price done useful whole = some x → x ≤ price := by
  constructor
  · simp [impossibilityPay]
  · intro x hx
    simp only [impossibilityPay, Option.some.injEq] at hx
    subst hx
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm whole]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.min_le_left _ _) h)

/-- Value lost when the work perishes or deteriorates through nobody's fault. -/
structure Loss where
  clientsMaterial : NatCents
  contractorsMaterialAndWork : NatCents
  deriving DecidableEq, Repr

/-- Loss of the contractor and of the client, in this order; `none`: the work had been accepted, or the client was in
    default in verifying it, and the article does not go on.
    [RD:1942:262 art. 1673] «prima che sia accettata dal committente o prima che il committente sia in mora a verificarla, il
    perimento o il deterioramento e' a carico dell'appaltatore, qualora questi abbia fornito la materia. Se la materia e'
    stata fornita in tutto o in parte dal committente, il perimento o il deterioramento dell'opera e' a suo carico per
    quanto riguarda la materia da lui fornita, e per il resto e' a carico dell'appaltatore.» -/
def Loss.split (l : Loss) (acceptedOrClientInDefault : Bool) : Option (NatCents × NatCents) :=
  if acceptedOrClientInDefault then none else some (l.contractorsMaterialAndWork, l.clientsMaterial)

/-- Before acceptance the contractor always bears his own work, even on the client's material. -/
theorem contractor_bears_his_work (l : Loss) :
    (l.split false).map (·.1) = some l.contractorsMaterialAndWork := rfl

/-! ## Death of the contractor, and those who work for him -/

/-- Whether the contract ends by the contractor's death.
    [RD:1942:262 art. 1674] «non si scioglie per la morte dell'appaltatore, salvo che la considerazione della sua persona sia
    stata motivo determinante del contratto» -/
def endsByDeath (personDecisive : Finding) : Option Bool := personDecisive.decide true false

/-- [RD:1942:262 art. 1674] «Il committente puo' sempre recedere dal contratto, se gli eredi dell'appaltatore non danno
    affidamento per la buona esecuzione dell'opera o del servizio.» -/
def mayLeaveHeirs (heirsReliable : Finding) : Option Bool := heirsReliable.decide false true

/-- What the client owes the heirs when the contract ended by the death.
    [RD:1942:262 art. 1675] «e' tenuto a pagare agli eredi il valore delle opere eseguite, in ragione del prezzo pattuito, e a
    rimborsare le spese sostenute per l'esecuzione del rimanente, ma solo nei limiti in cui le opere eseguite e le spese
    sostenute gli sono utili»
    Not modelled: the client's right to the materials and plans, for a fair indemnity:
    [RD:1942:262 art. 1675] «salve le norme che proteggono le opere dell'ingegno». -/
def dueToHeirs (works usefulWorks expenses usefulExpenses : NatCents) : NatCents :=
  min works usefulWorks + min expenses usefulExpenses

/-- What the contractor's dependents can together claim directly from the client.
    [RD:1942:262 art. 1676] «possono proporre azione diretta contro il committente per conseguire quanto e' loro dovuto, fino
    alla concorrenza del debito che il committente ha verso l'appaltatore nel tempo in cui essi propongono la domanda» -/
def directAction (owedToWorkers clientsDebtAtClaim : NatCents) : NatCents := min owedToWorkers clientsDebtAtClaim

/-- A client who has already paid the contractor owes the dependents nothing under this article. -/
theorem paid_client_is_safe (w : NatCents) : directAction w 0 = 0 := Nat.min_zero w

end ItalianLaw.Civil.Works
