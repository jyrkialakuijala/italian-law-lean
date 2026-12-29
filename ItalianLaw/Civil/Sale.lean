import ItalianLaw.Core.Money
import ItalianLaw.Core.Terms
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Civil.Contract

/-!
# Sale

Who may not buy, price and costs, another's thing, warranty against eviction and for defects with its time
limits, sale by measure and by body, sale with the right to buy back, sale by instalments, damages at the
current price, sale of an inheritance, pre-emption between co-heirs.
Text: Civil Code, artt. 732, 1470–1547.
Consumer sales (D.Lgs. 206/2005) are not modelled.

COVERS RD:1942:262 732
COVERS RD:1942:262 1470-1547
LEFT OUT RD:1942:262 1470, 1476: definition of sale and list of the seller's duties, which the later articles regulate
LEFT OUT RD:1942:262 1496: animals go by special laws, then local usages, and only then by the rules on defects
LEFT OUT RD:1942:262 1513, 1514: judicial inspection and deposit of the thing; procedure
LEFT OUT RD:1942:262 1521: sale on trial, only a presumption that it is made under a condition precedent
LEFT OUT RD:1942:262 1527, 1530: how documents replace delivery and how a bank pays against them
LEFT OUT RD:1942:262 1531, 1532, 1536: dividends, votes and options on securities sold at term, and references
-/

namespace ItalianLaw.Civil.Sale

open ItalianLaw.Core

/-! ## Warranty for defects -/

structure Defect where
  /-- Makes the thing unfit for its use or lowers its value appreciably. -/
  serious : Bool
  knownToBuyer : Bool
  easilyRecognisable : Bool
  sellerDeclaredFree : Bool
  warrantyExcludedByPact : Bool
  /-- The seller kept silent about the defect in bad faith. -/
  silentInBadFaith : Bool
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1490] «immune da vizi che la rendano inidonea all'uso a cui e' destinata o ne
    diminuiscano in modo apprezzabile il valore. Il patto con cui si esclude o si limita la garanzia non
    ha effetto, se il venditore ha in mala fede taciuto al compratore i vizi della cosa.»
    [RD:1942:262 art. 1491] «Non e' dovuta la garanzia se al momento del contratto il compratore conosceva
    i vizi della cosa; parimenti non e' dovuta, se i vizi erano facilmente riconoscibili, salvo, in questo
    caso, che il venditore abbia dichiarato che la cosa era esente da vizi.» -/
def Defect.warranted (d : Defect) : Bool :=
  d.serious && !d.knownToBuyer && (!d.easilyRecognisable || d.sellerDeclaredFree) &&
    (!d.warrantyExcludedByPact || d.silentInBadFaith)

/-- The seller's bad faith undoes a pact, not the buyer's own knowledge nor what he could easily see:
    against those only the declaration that the thing is free of defects helps, and only against the
    second. -/
theorem bad_faith_undoes_only_the_pact (d : Defect) :
    (d.knownToBuyer = true → d.warranted = false) ∧
    (d.easilyRecognisable = true → d.sellerDeclaredFree = false → d.warranted = false) ∧
    (d.silentInBadFaith = true →
      d.warranted = { d with warrantyExcludedByPact := false }.warranted) := by
  refine ⟨fun h => by simp [Defect.warranted, h], fun h k => by simp [Defect.warranted, h, k],
    fun h => by simp [Defect.warranted, h]⟩

/-- Facts for the time limits of the warranty. -/
structure Course where
  delivery : Date
  discovery : Date
  notice : Option Date
  /-- The seller acknowledged the defect or concealed it. -/
  acknowledgedOrConcealed : Bool
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1495] «Il compratore decade dal diritto alla garanzia, se non denunzia i vizi al
    venditore entro otto giorni dalla scoperta, salvo il diverso termine stabilito dalle parti o dalla
    legge.» `days` is eight unless another term holds. For apparent defects of goods to be carried the
    discovery is the day of receipt:
    [RD:1942:262 art. 1511] «il termine per la denunzia dei vizi e dei difetti di qualita' apparenti
    decorre dal giorno del ricevimento». -/
def Course.noticeInTime (c : Course) (days : Nat) : Bool :=
  c.notice.any fun n => decide (n ≤ plainExpiry c.discovery (.days days))

/-- Last day of the action. [RD:1942:262 art. 1495] «L'azione si prescrive, in ogni caso, in un anno dalla
    consegna» -/
def Course.actionEnds (c : Course) : Date := civilExpiry c.delivery (.years 1)

/-- The buyer may sue on day `on`. [RD:1942:262 art. 1495] «La denunzia non e' necessaria se il venditore
    ha riconosciuto l'esistenza del vizio o l'ha occultato.» Interruption and suspension of the year are
    in `Limitation.lean`. -/
def Course.maySue (c : Course) (days : Nat) (on : Date) : Bool :=
  (c.noticeInTime days || c.acknowledgedOrConcealed) && decide (c.discovery ≤ on) &&
    decide (on ≤ c.actionEnds)

/-- The buyer, sued for performance, may plead the warranty at any time. [RD:1942:262 art. 1495] «puo'
    sempre far valere la garanzia, purche' il vizio della cosa sia stato denunziato entro otto giorni
    dalla scoperta e prima del decorso dell'anno dalla consegna»
    Reading adopted: the notice is asked for even when the seller acknowledged or concealed the defect, and within eight
    days whatever the parties agreed, because this sentence sets its own condition; the other reading is that the second
    paragraph («La denunzia non e' necessaria») and the agreed term hold for the plea too. -/
def Course.mayPlead (c : Course) : Bool :=
  c.noticeInTime 8 && c.notice.any fun n => decide (n ≤ (Span.years 1).lastDay c.delivery)

/-- FINDING: a hidden defect found after the year from delivery gives the buyer no action: it has ended
    before he could know of the defect, even if the seller concealed it. The general rule lets limitation
    run only from the day the right can be used (art. 2935); here the words *in ogni caso*, quoted at
    `Course.actionEnds`, set it aside. Only a suspension for fraud (art. 2941, number 8) can help. -/
theorem action_ends_before_discovery (c : Course) (days : Nat) (h : c.actionEnds < c.discovery) :
    ∀ on, c.maySue days on = false := by
  intro on
  by_cases h1 : c.discovery ≤ on
  · have h2 : ¬ on ≤ c.actionEnds := by
      intro h3
      have a : c.actionEnds.toEpochDays < c.discovery.toEpochDays := h
      have b : c.discovery.toEpochDays ≤ on.toEpochDays := h1
      have d : on.toEpochDays ≤ c.actionEnds.toEpochDays := h3
      omega
    simp [Course.maySue, h2]
  · simp [Course.maySue, h1]

/-- FINDING: the second paragraph of art. 1495 frees the buyer from giving notice when the seller
    concealed the defect, but the third grants the plea only if notice was given, and does not repeat the
    exception. By the letter of the third, which is the reading of `Course.mayPlead`, the buyer who relied on the
    exemption keeps his action for the year and never has the plea; the article does not say which goes first. -/
theorem concealment_does_not_save_the_plea (c : Course) (h : c.notice = none) : c.mayPlead = false := by
  simp [Course.mayPlead, h]

/-- The exemption does save the action: a case with both answers, in the same reading. -/
theorem concealment_example :
    let c : Course := ⟨⟨2025, 3, 3⟩, ⟨2025, 9, 1⟩, none, true⟩
    c.maySue 8 ⟨2026, 2, 2⟩ = true ∧ c.mayPlead = false := by decide

/-- Near the end of the year the eight days shrink for the plea: notice within them can come too late. -/
theorem plea_window_shrinks :
    let c : Course := ⟨⟨2025, 3, 3⟩, ⟨2026, 3, 2⟩, some ⟨2026, 3, 6⟩, false⟩
    c.noticeInTime 8 = true ∧ c.mayPlead = false := by decide

/-- *Garanzia di buon funzionamento.* [RD:1942:262 art. 1512] «deve denunziare al venditore il difetto di
    funzionamento entro trenta giorni dalla scoperta, sotto pena di decadenza. L'azione si prescrive in
    sei mesi dalla scoperta.» The thirty days hold unless otherwise agreed (`functioningNoticeEnds`). Here the time
    runs from discovery, so the defect above cannot arise. -/
def functioningGuaranteeEnds (discovery : Date) : Date × Date :=
  (plainExpiry discovery (.days 30), civilExpiry discovery (.months 6))

/-- What became of the thing before the claim. -/
inductive Fate where
  | intact
  | perishedFromDefect
  | perishedByChanceOrBuyersFault
  | alienatedOrTransformed
  deriving DecidableEq, Repr

inductive Remedy where
  | termination | priceReduction
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1492] «il compratore puo' domandare a sua scelta la risoluzione del contratto ovvero
    la riduzione del prezzo, salvo che, per determinati vizi, gli usi escludano la risoluzione», «Se la
    cosa consegnata e' perita in conseguenza dei vizi, il compratore ha diritto alla risoluzione del
    contratto; se invece e' perita per caso fortuito o per colpa del compratore, o se questi l'ha alienata
    o trasformata, egli non puo' domandare che la riduzione del prezzo.»
    How the reduction is measured the code does not say, and it is not modelled.
    Readings adopted: a thing destroyed by its defect gives termination even where usage excludes it, because the text
    grants it there without reserve, and leaves the buyer the choice of a reduction. -/
def remedyOpen (fate : Fate) (usageExcludesTermination : Bool) : Remedy → Bool
  | .termination =>
      match fate with
      | .intact => !usageExcludesTermination
      | .perishedFromDefect => true
      | _ => false
  | .priceReduction => true

/-- Reduction of the price is always open. Termination is closed when the buyer can no longer give the
    thing back for a reason of his own or by chance, and by usage while the thing is intact; a thing
    destroyed by its own defect opens it even against usage. -/
theorem termination_closed_iff (f : Fate) (u : Bool) :
    remedyOpen f u .priceReduction = true ∧
    (remedyOpen f u .termination = false ↔
      f = .perishedByChanceOrBuyersFault ∨ f = .alienatedOrTransformed ∨ (f = .intact ∧ u = true)) := by
  cases f <;> cases u <;> decide

/-! ## Land and buildings sold with an indication of their measure -/

/-- How the price was set: so much for each unit, or for the property as a whole. -/
inductive Mode where
  | byMeasure | byBody
  deriving DecidableEq, Repr

/-- The measure stated in the contract and the real one, in the same whole units. `declared` must be
    positive: these rules apply only when a measure is stated. -/
structure Measure where
  declared : Nat
  actual : Nat
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1538] «non si fa luogo a diminuzione o a supplemento di prezzo, salvo che la misura
    reale sia inferiore o superiore di un ventesimo rispetto a quella indicata nel contratto»
    Reading adopted: by one twentieth or more. -/
def Measure.offByTwentieth (m : Measure) : Prop :=
  m.declared ≤ 20 * (m.declared - m.actual) ∨ m.declared ≤ 20 * (m.actual - m.declared)

instance (m : Measure) : Decidable m.offByTwentieth := inferInstanceAs (Decidable (_ ∨ _))

/-- Price owed after measuring. `price` is the price for the declared measure, rounded down after the
    proportion. [RD:1942:262 art. 1537] «per un prezzo stabilito in ragione di un tanto per ogni unita' di
    misura, il compratore ha diritto a una riduzione, se la misura effettiva dell'immobile e' inferiore a
    quella indicata nel contratto. Se la misura risulta superiore a quella indicata nel contratto, il
    compratore deve corrispondere il supplemento del prezzo»
    Reading adopted for art. 1538: once the twentieth is reached the price follows the whole difference,
    not only the part beyond it; the article does not say. -/
def adjustedPrice (mode : Mode) (price : NatCents) (m : Measure) : NatCents :=
  match mode with
  | .byMeasure => price * m.actual / m.declared
  | .byBody => if m.offByTwentieth then price * m.actual / m.declared else price

/-- [RD:1942:262 art. 1537] «ma ha facolta' di recedere dal contratto qualora l'eccedenza oltrepassi la
    ventesima parte della misura dichiarata»
    [RD:1942:262 art. 1538] «Nel caso in cui dovrebbe pagarsi un supplemento di prezzo, il compratore ha la
    scelta di recedere dal contratto o di corrispondere il supplemento.» -/
def buyerMayWithdraw (mode : Mode) (m : Measure) : Prop :=
  match mode with
  | .byMeasure => m.declared < 20 * (m.actual - m.declared)
  | .byBody => m.declared < m.actual ∧ m.declared ≤ 20 * (m.actual - m.declared)

instance (mode : Mode) (m : Measure) : Decidable (buyerMayWithdraw mode m) := by
  cases mode <;> unfold buyerMayWithdraw <;> infer_instance

/-- FINDING: these articles let the buyer withdraw when he gets too much land, never when he gets too
    little, however much is missing: then they give him at most the reduction of the price. -/
theorem no_withdrawal_for_short_measure (mode : Mode) (m : Measure) (h : m.actual ≤ m.declared)
    (hd : 0 < m.declared) : ¬ buyerMayWithdraw mode m := by
  cases mode <;> simp only [buyerMayWithdraw] <;> omega

/-- FINDING: the two articles word the line of one twentieth differently:
    [RD:1942:262 art. 1537] «oltrepassi la ventesima parte» and [RD:1942:262 art. 1538] «superiore di un ventesimo».
    In the reading of `Measure.offByTwentieth`, with an excess of exactly one
    twentieth the buyer by body may withdraw, the buyer by measure may not; elsewhere they agree. -/
theorem thresholds_part_at_exactly_a_twentieth (m : Measure) (hd : 0 < m.declared) :
    (buyerMayWithdraw .byBody m ∧ ¬ buyerMayWithdraw .byMeasure m) ↔
      20 * (m.actual - m.declared) = m.declared := by
  simp only [buyerMayWithdraw]; omega

/-- Below the threshold a sale by body keeps its price; at the threshold the price falls at once by at
    least one twentieth. -/
theorem twentieth_is_a_cliff (price : NatCents) (m : Measure) (hd : 0 < m.declared) :
    (¬ m.offByTwentieth → adjustedPrice .byBody price m = price) ∧
    (m.declared ≤ 20 * (m.declared - m.actual) →
      20 * adjustedPrice .byBody price m ≤ 19 * price) := by
  constructor
  · intro h; simp [adjustedPrice, h]
  · intro h
    have ho : m.offByTwentieth := Or.inl h
    simp only [adjustedPrice, ho, ite_true]
    have h1 : price * m.actual / m.declared * m.declared ≤ price * m.actual := Nat.div_mul_le_self _ _
    have h2 : price * (20 * m.actual) ≤ price * (19 * m.declared) :=
      Nat.mul_le_mul_left _ (by omega)
    apply Nat.le_of_mul_le_mul_right _ hd
    calc 20 * (price * m.actual / m.declared) * m.declared
        = 20 * (price * m.actual / m.declared * m.declared) := Nat.mul_assoc _ _ _
      _ ≤ 20 * (price * m.actual) := Nat.mul_le_mul_left _ h1
      _ = price * (20 * m.actual) := Nat.mul_left_comm _ _ _
      _ ≤ price * (19 * m.declared) := h2
      _ = 19 * price * m.declared := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]

/-- A flat of 100 square metres (in square decimetres) for 200 000 euros: at 95 the buyer saves 10 000
    euros, one square decimetre above that he saves nothing. -/
theorem twentieth_example :
    adjustedPrice .byBody 20000000 ⟨10000, 9500⟩ = 19000000 ∧
    adjustedPrice .byBody 20000000 ⟨10000, 9501⟩ = 20000000 ∧
    adjustedPrice .byMeasure 20000000 ⟨10000, 9501⟩ = 19002000 := by decide

/-- [RD:1942:262 art. 1540] «si trova che la quantita' e' minore nell'uno e maggiore nell'altro, se ne fa la
    compensazione fino alla debita concorrenza»
    Reading adopted: the measures are added up, although the units may differ in value. -/
def cumulative (lots : List Measure) : Measure :=
  ⟨(lots.map (·.declared)).sum, (lots.map (·.actual)).sum⟩

def Measure.error (m : Measure) : Nat := ((m.actual : Int) - m.declared).natAbs

/-- Compensation never increases the error to be paid for; the errors of the lots can cancel out. -/
theorem compensation_only_reduces (lots : List Measure) :
    (cumulative lots).error ≤ (lots.map Measure.error).sum := by
  induction lots with
  | nil => decide
  | cons m ms ih =>
      simp only [cumulative, Measure.error, List.map_cons, List.sum_cons] at *
      omega

theorem compensation_example :
    Measure.offByTwentieth ⟨100, 90⟩ ∧ Measure.offByTwentieth ⟨100, 110⟩ ∧
    ¬ (cumulative [⟨100, 90⟩, ⟨100, 110⟩]).offByTwentieth := by decide

/-- [RD:1942:262 art. 1541] «si prescrivono in un anno dalla consegna dell'immobile» -/
def measureClaimEnds (delivery : Date) : Date := civilExpiry delivery (.years 1)

/-! ## Right to buy back -/

/-- Term of the *riscatto* in months. [RD:1942:262 art. 1501] «non puo' essere maggiore di due anni nella
    vendita di beni mobili e di cinque anni in quella di beni immobili. Se le parti stabiliscono un termine
    maggiore, esso si riduce a quello legale.» If the parties agreed on no term the article does not say which one
    holds: `none`. -/
def buyBackMonths (immovable : Bool) (agreed : Option Nat) : Option Nat :=
  agreed.map (min (if immovable then 60 else 24))

/-- [RD:1942:262 art. 1500] «Il patto di restituire un prezzo superiore a quello stipulato per la vendita e'
    nullo per l'eccedenza.» -/
def buyBackPrice (salePrice agreedReturn : NatCents) : NatCents := min salePrice agreedReturn

/-- An excessive clause is cut down, not struck out: the right survives within the limits, and the buyer
    can never draw a profit from the price of return. -/
theorem buy_back_is_capped (im : Bool) (agreed : Nat) (p r : NatCents) :
    (∃ m, buyBackMonths im (some agreed) = some m ∧ m ≤ (if im then 60 else 24)) ∧ buyBackPrice p r ≤ p :=
  ⟨⟨_, rfl, Nat.min_le_left _ _⟩, Nat.min_le_left _ _⟩

/-! ## Sale by instalments with reserved title -/

/-- [RD:1942:262 art. 1523] «il compratore acquista la proprieta' della cosa col pagamento dell'ultima rata
    di prezzo, ma assume i rischi dal momento della consegna» -/
structure ReservedTitle where
  delivered : Bool
  allPaid : Bool
  deriving DecidableEq, Repr

def ReservedTitle.buyerOwns (r : ReservedTitle) : Bool := r.allPaid
def ReservedTitle.buyerBearsRisk (r : ReservedTitle) : Bool := r.delivered

/-- Risk and property part company in one ordinary state, delivered and not yet paid: the thing is then
    lost to the buyer although it is still the seller's, so he goes on paying for it. (In a plain sale of a
    specific thing the risk follows the property, art. 1465.) -/
theorem risk_without_title (r : ReservedTitle) :
    (r.buyerBearsRisk = true ∧ r.buyerOwns = false) ↔ r = ⟨true, false⟩ := by
  cases r; simp [ReservedTitle.buyerBearsRisk, ReservedTitle.buyerOwns]

/-- [RD:1942:262 art. 1525] «Nonostante patto contrario, il mancato pagamento di una sola rata, che non
    superi l'ottava parte del prezzo, non da' luogo alla risoluzione del contratto» Two or more unpaid
    instalments are left to the general rules (`none`), and so is a single larger one. -/
def terminationForMissed (price : NatCents) (missed : List NatCents) : Option Bool :=
  match missed with
  | [] => some false
  | [r] => if 8 * r ≤ price then some false else none
  | _ => none

/-- With equal instalments the protection depends on their number alone: from eight on, one missed
    instalment never ends the contract; with seven or fewer the article gives no shelter. -/
theorem eight_instalments (n r : Nat) (hr : 0 < r) :
    terminationForMissed (n * r) [r] = some false ↔ 8 ≤ n := by
  simp only [terminationForMissed]
  constructor
  · intro h
    split at h
    · next k => exact Nat.le_of_mul_le_mul_right k hr
    · simp at h
  · intro h
    have : 8 * r ≤ n * r := Nat.mul_le_mul_right r h
    simp [this]

/-! ## Damages at the current price -/

inductive Party where
  | seller | buyer
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1518] «il risarcimento e' costituito dalla differenza tra il prezzo convenuto e quello
    corrente nel luogo e nel giorno in cui si doveva fare la consegna, salva la prova di un maggior danno»
    Only for a thing with a current price, when the contract is ended for breach.
    Reading adopted: only the difference that harms the party not in breach counts. -/
def currentPriceDamages (agreed current : NatCents) (inBreach : Party) : NatCents :=
  match inBreach with
  | .seller => current - agreed
  | .buyer => agreed - current

/-- For any movement of the price only one of the two parties can have damages of this kind, and they are
    the whole difference. -/
theorem damages_on_one_side (a c : NatCents) :
    min (currentPriceDamages a c .seller) (currentPriceDamages a c .buyer) = 0 ∧
    currentPriceDamages a c .seller + currentPriceDamages a c .buyer = ((a : Int) - c).natAbs := by
  simp only [currentPriceDamages]
  dsimp only [NatCents] at *
  omega

/-! ## Who may not buy, and what may be sold -/

/-- Those whom the law forbids to buy, with respect to the goods in their care. -/
inductive BarredBuyer where
  /-- Administrators of the goods of the State, municipalities, provinces and other public bodies. -/
  | publicAdministrator
  /-- Public officers, for goods sold through their ministry. -/
  | sellingOfficer
  /-- Those who administer the goods of others by law or by act of the public authority. -/
  | administratorOfOthers
  /-- Agents (*mandatari*), for the goods they were charged to sell. -/
  | agentToSell
  deriving DecidableEq, Repr

/-- Defect of a purchase by a barred buyer; `none`: this article raises no objection.
    [RD:1942:262 art. 1471] «Non possono essere compratori nemmeno all'asta pubblica, ne' direttamente ne'
    per interposta persona», «Nei primi due casi l'acquisto e' nullo; negli altri e' annullabile.»
    `selfDealingAllowed` is the exception made for agents alone:
    [RD:1942:262 art. 1471] «salvo il disposto dell'art. 1395»
    [RD:1942:262 art. 1395] «a meno che il rappresentato lo abbia autorizzato specificatamente ovvero il
    contenuto del contratto sia determinato in modo da escludere la possibilita' di conflitto
    d'interessi» -/
def barredPurchase (b : BarredBuyer) (goodsInHisCare selfDealingAllowed : Bool) : Option Contract.Defect :=
  if goodsInHisCare then
    match b with
    | .publicAdministrator | .sellingOfficer => some .nullity
    | .administratorOfOthers => some .annulment
    | .agentToSell => if selfDealingAllowed then none else some .annulment
  else none

/-- Leave from the owner helps the agent only; no leave makes the other purchases good. -/
theorem leave_helps_only_the_agent (b : BarredBuyer) :
    barredPurchase b true true = none ↔ b = .agentToSell := by cases b <;> decide

/-- A sale of a thing that does not exist yet is void. `aleatory`: the parties meant to take the chance.
    `cameIntoBeing` is `none` while it is not known whether the thing will exist. Not modelled: the moment when the
    property passes.
    [RD:1942:262 art. 1472] «Qualora le parti non abbiano voluto concludere un contratto aleatorio, la
    vendita e' nulla, se la cosa non viene ad esistenza.» -/
def futureSaleVoid (aleatory : Bool) (cameIntoBeing : Option Bool) : Option Bool :=
  if aleatory then some false else cameIntoBeing.map (!·)

/-- [RD:1942:262 art. 1543] «La vendita di un'eredita' deve farsi per atto scritto, sotto pena di nullita'.»
    [RD:1942:262 art. 1547] «Le disposizioni precedenti si applicano alle altre forme di alienazione di
    un'eredita' a titolo oneroso.» -/
def inheritanceSaleVoid (inWriting : Bool) : Bool := !inWriting

/-! ## Price, costs, place -/

inductive PriceSource where
  | agreement
  | publicAuthority
  /-- Lists of the exchange or market of the place of delivery, or of the nearest one. -/
  | marketLists
  | sellersUsualPrice
  /-- A third person, named if need be by the president of the *tribunale*. -/
  | thirdPerson
  deriving DecidableEq, Repr

/-- What is known of a sale besides the price. -/
structure PriceFacts where
  setByAuthority : Bool
  exchangeOrMarketPrice : Bool
  /-- The seller sells such things habitually. -/
  habituallySold : Bool
  /-- The parties meant to refer to the *giusto prezzo*. -/
  justPriceMeant : Bool
  deriving DecidableEq, Repr

/-- Where the price comes from; `none`: the articles give no price. `determined`: the parties set the price or
    agreed on a way to set it, for instance by a third person (art. 1473).
    [RD:1942:262 art. 1473] «Le parti possono affidare la determinazione del prezzo a un terzo, eletto nel
    contratto o da eleggere posteriormente.»
    [RD:1942:262 art. 1474] «cose che il venditore vende abitualmente», «si presume che le parti abbiano voluto
    riferirsi al prezzo normalmente praticato dal venditore. Se si tratta di cose aventi un prezzo di borsa o
    di mercato, il prezzo si desume dai listini o dalle mercuriali», «Qualora le parti abbiano inteso riferirsi
    al giusto prezzo, si applicano le disposizioni dei commi precedenti; e, quando non ricorrono i casi da essi
    previsti, il prezzo, in mancanza di accordo, e' determinato da un terzo»
    Reading adopted: a thing that has both a market price and a usual price of the seller goes by the market;
    the words could also be read to prefer the presumption. -/
def priceSource (determined : Bool) (f : PriceFacts) : Option PriceSource :=
  if determined then some .agreement
  else if f.setByAuthority then some .publicAuthority
  else if f.exchangeOrMarketPrice then some .marketLists
  else if f.habituallySold then some .sellersUsualPrice
  else if f.justPriceMeant then some .thirdPerson
  else none

/-- A sale silent on the price is left without one only when all four aids fail. The article does not state
    the consequence. -/
theorem no_price_iff (d : Bool) (f : PriceFacts) :
    priceSource d f = none ↔ d = false ∧ f = ⟨false, false, false, false⟩ := by
  rcases f with ⟨a, b, c, e⟩
  cases d <;> cases a <;> cases b <;> cases c <;> cases e <;> decide

/-- [RD:1942:262 art. 1473] «Se il terzo non vuole o non puo' accettare l'incarico, ovvero le parti non si
    accordano per la sua nomina o per la sua sostituzione, la nomina, su richiesta di una delle parti, e'
    fatta dal presidente del tribunale» -/
def courtNamesThirdPerson (thirdDeclines partiesDisagree requested : Bool) : Bool :=
  requested && (thirdDeclines || partiesDisagree)

/-- [RD:1942:262 art. 1475] «Le spese del contratto di vendita e le altre accessorie sono a carico del
    compratore, se non e' stato pattuito diversamente.» -/
def saleCostsOn (agreed : Option Party) : Party := agreed.getD .buyer

/-- [RD:1942:262 art. 1477] «Salvo diversa volonta' delle parti, la cosa deve essere consegnata insieme con gli
    accessori, le pertinenze e i frutti dal giorno della vendita.» -/
def accessoriesIncluded (agreed : Option Bool) : Bool := agreed.getD true

/-- [RD:1942:262 art. 1510] «In mancanza di patto o di uso contrario, la consegna della cosa deve avvenire nel
    luogo dove questa si trovava al tempo della vendita, se le parti ne erano a conoscenza, ovvero nel luogo
    dove il venditore aveva il suo domicilio o la sede dell'impresa.» -/
def deliveryPlace {α : Type} (agreed usage : Option α) (whereThingWas : α) (knownToParties : Bool)
    (sellersSeat : α) : α :=
  (agreed <|> usage).getD (if knownToParties then whereThingWas else sellersSeat)

/-- For a thing to be carried from one place to another. [RD:1942:262 art. 1510] «Salvo patto o uso contrario, se
    la cosa venduta deve essere trasportata da un luogo all'altro, il venditore si libera dall'obbligo della
    consegna rimettendo la cosa al vettore o allo spedizioniere; le spese del trasporto sono a carico del
    compratore.» -/
def carriageCostsOn (contraryPactOrUsage : Option Party) : Party := contraryPactOrUsage.getD .buyer

/-- Place of payment. [RD:1942:262 art. 1498] «In mancanza di pattuizione e salvi gli usi diversi, il pagamento
    deve avvenire al momento della consegna e nel luogo dove questa si esegue. Se il prezzo non si deve pagare
    al momento della consegna, il pagamento si fa al domicilio del venditore.»
    In a sale on documents: [RD:1942:262 art. 1528] «Salvo patto o usi contrari, il pagamento del prezzo e degli
    accessori deve eseguirsi nel momento e nel luogo in cui avviene la consegna dei documenti» -/
def paymentPlace {α : Type} (agreed usage : Option α) (dueAtDelivery : Bool)
    (placeOfDelivery sellersDomicile : α) : α :=
  (agreed <|> usage).getD (if dueAtDelivery then placeOfDelivery else sellersDomicile)

/-- What the parties agreed on the place comes before everything else. -/
theorem agreed_place_wins {α : Type} (p a b : α) (u : Option α) (k : Bool) :
    deliveryPlace (some p) u a k b = p ∧ paymentPlace (some p) u k a b = p := ⟨rfl, rfl⟩

/-- Whether interest runs on the price even before the price is due.
    [RD:1942:262 art. 1499] «Salvo diversa pattuizione, qualora la cosa venduta e consegnata al compratore
    produca frutti o altri proventi, decorrono gli interessi sul prezzo, anche se questo non e' ancora
    esigibile.» -/
def interestOnPrice (agreed : Option Bool) (delivered yieldsFruits : Bool) : Bool :=
  agreed.getD (delivered && yieldsFruits)

/-! ## Sale of another's thing -/

/-- The seller remains bound to get the thing for the buyer:
    [RD:1942:262 art. 1478] «questi e' obbligato a procurarne l'acquisto al compratore.»
    The buyer may end the contract:
    [RD:1942:262 art. 1479] «Il compratore puo' chiedere la risoluzione del contratto, se, quando l'ha concluso,
    ignorava che la cosa non era di proprieta' del venditore, e se frattanto il venditore non gliene ha fatto
    acquistare la proprieta'.» -/
def mayTerminateForTitle (buyerKnew acquiredMeanwhile : Bool) : Bool := !buyerKnew && !acquiredMeanwhile

/-- Sums in play when the buyer does not get, or loses, the property. -/
structure TitleLoss where
  price : NatCents
  /-- Costs and payments lawfully made for the contract. -/
  contractCosts : NatCents
  /-- What the buyer gained by a loss of value or a deterioration due to his own act. -/
  gainFromOwnAct : NatCents
  necessaryAndUseful : NatCents
  /-- *Spese voluttuarie.* -/
  luxury : NatCents
  sellerInBadFaith : Bool
  deriving DecidableEq, Repr

/-- What the seller gives back, besides damages under art. 1223.
    [RD:1942:262 art. 1479] «Salvo il disposto dell'art. 1223, il venditore e' tenuto a restituire all'acquirente
    il prezzo pagato, anche se la cosa e' diminuita di valore o e' deteriorata; deve inoltre rimborsargli le
    spese e i pagamenti legittimamente fatti per il contratto. Se la diminuzione di valore o il deterioramento
    derivano da un fatto del compratore, dall'ammontare suddetto si deve detrarre l'utile che il compratore ne
    ha ricavato.», «le spese necessarie e utili fatte per la cosa, e, se era in mala fede, anche quelle
    voluttuarie» -/
def TitleLoss.refund (t : TitleLoss) : NatCents :=
  (t.price + t.contractCosts - t.gainFromOwnAct) + t.necessaryAndUseful +
    (if t.sellerInBadFaith then t.luxury else 0)

/-- Only a gain the buyer drew by his own act can bring the refund below price and costs. -/
theorem refund_at_least_price (t : TitleLoss) (h : t.gainFromOwnAct = 0) :
    t.price + t.contractCosts ≤ t.refund := by
  simp only [TitleLoss.refund, h]
  dsimp only [NatCents] at *
  omega

/-- Remedies when only a part belongs to others. Damages are due in both cases.
    [RD:1942:262 art. 1480] «puo' chiedere la risoluzione del contratto e il risarcimento del danno a norma
    dell'articolo precedente, quando deve ritenersi, secondo le circostanze, che non avrebbe acquistato la cosa
    senza quella parte di cui non e' divenuto proprietario; altrimenti puo' solo ottenere una riduzione del
    prezzo, oltre al risarcimento del danno»
    `none`: not yet assessed, or, for a reduction where termination is open, not said.
    The same for a partial eviction:
    [RD:1942:262 art. 1484] «In caso di evizione parziale della cosa, si osservano le disposizioni dell'art. 1480» -/
def partialLossRemedy (wouldNotHaveBought : Finding) : Remedy → Option Bool
  | .termination => wouldNotHaveBought.decide true false
  | .priceReduction =>
      match wouldNotHaveBought with
      | .denied => some true
      | _ => none

/-- Whether the buyer may hold back the price for fear of a claim by third persons.
    [RD:1942:262 art. 1481] «quando ha ragione di temere che la cosa o una parte di essa possa essere rivendicata
    da terzi, salvo che il venditore presti idonea garanzia. Il pagamento non puo' essere sospeso se il pericolo
    era noto al compratore al tempo della vendita.» -/
def maySuspendForClaim (reasonToFear securityGiven dangerKnownAtSale : Bool) : Bool :=
  reasonToFear && !securityGiven && !dangerKnownAtSale

/-- Mortgages, pledges, seizures and attachments on the thing. -/
structure Encumbrance where
  declaredBySeller : Bool
  knownToBuyer : Bool
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1482] «Il compratore puo' altresi' sospendere il pagamento del prezzo, se la cosa venduta
    risulta gravata da garanzie reali o da vincoli derivanti da pignoramento o da sequestro, non dichiarati dal
    venditore e dal compratore stesso ignorati.» -/
def Encumbrance.maySuspend (e : Encumbrance) : Bool := !e.declaredBySeller && !e.knownToBuyer

/-- [RD:1942:262 art. 1482] «Egli puo' inoltre far fissare dal giudice un termine, alla scadenza del quale, se la
    cosa non e' liberata, il contratto e' risoluto», «Se l'esistenza delle garanzie reali o dei vincoli sopra
    indicati era nota al compratore, questi non puo' chiedere la risoluzione del contratto, e il venditore e'
    tenuto verso di lui solo per il caso di evizione.» -/
def Encumbrance.terminates (e : Encumbrance) (courtTermExpired freed : Bool) : Bool :=
  e.maySuspend && courtTermExpired && !freed

/-- What the buyer knew closes the remedies of artt. 1479, 1481 and 1482 alike. -/
theorem knowledge_closes (fear sec acq dec exp fr : Bool) :
    mayTerminateForTitle true acq = false ∧ maySuspendForClaim fear sec true = false ∧
    (Encumbrance.mk dec true).maySuspend = false ∧ (Encumbrance.mk dec true).terminates exp fr = false := by
  simp [mayTerminateForTitle, maySuspendForClaim, Encumbrance.maySuspend, Encumbrance.terminates]

/-- Whether the buyer has the remedies for burdens and rights of third persons over the thing: termination or
    reduction, as in `partialLossRemedy`.
    [RD:1942:262 art. 1489] «gravata da oneri o da diritti reali o personali non apparenti che ne diminuiscono il
    libero godimento e non sono stati dichiarati nel contratto, il compratore che non ne abbia avuto conoscenza
    puo' domandare la risoluzione del contratto oppure una riduzione del prezzo secondo la disposizione dell'art.
    1480.» A pact on the warranty and the rules on the claim follow artt. 1481 and 1485-1488. -/
def burdenGivesRemedy (apparent declaredInContract knownToBuyer reducesEnjoyment : Bool) : Bool :=
  reducesEnjoyment && !apparent && !declaredInContract && !knownToBuyer

/-! ## Warranty against eviction -/

/-- What the contract says about the warranty against eviction. -/
structure EvictionPact where
  excluded : Bool
  /-- Agreed *a rischio e pericolo del compratore*. -/
  atBuyersRisk : Bool
  deriving DecidableEq, Repr

inductive EvictionDuty where
  /-- Damages under art. 1479 and the further sums of art. 1483. -/
  | full
  | priceAndCosts
  | nothing
  deriving DecidableEq, Repr

/-- What the seller owes in a total eviction, where the warranty was not merely increased or reduced.
    [RD:1942:262 art. 1487] «I contraenti possono aumentare o diminuire gli effetti della garanzia e possono altresi'
    pattuire che il venditore non sia soggetto a garanzia alcuna. Quantunque sia pattuita l'esclusione della
    garanzia, il venditore e' sempre tenuto per l'evizione derivante da un fatto suo proprio. E' nullo ogni patto
    contrario.»
    [RD:1942:262 art. 1488] «Quando e' esclusa la garanzia, non si applicano le disposizioni degli articoli 1479 e
    1480; se si verifica l'evizione, il compratore puo' pretendere dal venditore soltanto la restituzione del prezzo pagato e
    il rimborso delle spese. Il venditore e' esente anche da quest'obbligo quando la vendita e' stata convenuta a
    rischio e pericolo del compratore.»
    Reading adopted: the seller's own act keeps the full warranty also in a sale at the buyer's risk, because
    he is held always and every contrary pact is void (art. 1487); art. 1488 taken alone could be read the other way.
    `none`: a sale at the buyer's risk that does not exclude the warranty; art. 1488 speaks of exclusion. -/
def EvictionPact.duty (p : EvictionPact) (bySellersOwnAct : Bool) : Option EvictionDuty :=
  if bySellersOwnAct then some .full
  else if p.excluded then some (if p.atBuyersRisk then .nothing else .priceAndCosts)
  else if p.atBuyersRisk then none
  else some .full

/-- No clause frees the seller from an eviction he caused himself. -/
theorem own_act_defeats_every_pact (p : EvictionPact) : p.duty true = some .full := rfl

/-- To keep the price after an eviction the seller needs both clauses and an eviction not of his doing. -/
theorem seller_keeps_price_iff (p : EvictionPact) (own : Bool) :
    p.duty own = some .nothing ↔ own = false ∧ p = ⟨true, true⟩ := by
  rcases p with ⟨a, b⟩; cases own <;> cases a <;> cases b <;> decide

/-- Further sums of a total eviction, on top of `TitleLoss.refund`.
    [RD:1942:262 art. 1483] «Egli deve inoltre corrispondere al compratore il valore dei frutti che questi sia tenuto a
    restituire a colui dal quale e' evitto, le spese che egli abbia fatte per la denunzia della lite e quelle che
    abbia dovuto rimborsare all'attore.» -/
def TitleLoss.evictionSum (t : TitleLoss) (d : EvictionDuty) (fruits noticeOfSuit plaintiffsCosts : NatCents) :
    NatCents :=
  match d with
  | .full => t.refund + fruits + noticeOfSuit + plaintiffsCosts
  | .priceAndCosts => t.price + t.contractCosts
  | .nothing => 0

/-- Excluding the warranty never raises what the seller pays, unless the buyer drew a gain from spoiling the
    thing: arts. 1479 and 1480, with their deduction, do not apply once the warranty is excluded. -/
theorem exclusion_lowers_the_sum (t : TitleLoss) (f n c : NatCents) (h : t.gainFromOwnAct = 0) :
    t.evictionSum .priceAndCosts f n c ≤ t.evictionSum .full f n c := by
  have := refund_at_least_price t h
  simp only [TitleLoss.evictionSum]
  dsimp only [NatCents] at *
  omega

/-- How the buyer met the third person's claim. -/
inductive Conduct where
  | calledSeller
  /-- Sued, he did not call the seller and lost by a final judgment. -/
  | condemnedAlone (sellerProvesGoodDefence : Bool)
  /-- He acknowledged the third person's right of his own accord. -/
  | yielded (buyerProvesNoDefence : Bool)
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1485] «perde il diritto alla garanzia, se il venditore prova che esistevano ragioni sufficienti
    per far respingere la domanda. Il compratore che ha spontaneamente riconosciuto il diritto del terzo perde il
    diritto alla garanzia, se non prova che non esistevano ragioni sufficienti per impedire l'evizione.» -/
def Conduct.losesWarranty : Conduct → Bool
  | .calledSeller => false
  | .condemnedAlone p => p
  | .yielded p => !p

/-- The burden of proof is turned round: if nobody proves anything, the buyer condemned alone keeps the
    warranty and the buyer who yielded has lost it. -/
theorem without_proof :
    (Conduct.condemnedAlone false).losesWarranty = false ∧ (Conduct.yielded false).losesWarranty = true :=
  ⟨rfl, rfl⟩

/-- What frees the seller when the buyer paid the third person off.
    [RD:1942:262 art. 1486] «il venditore puo' liberarsi da tutte le conseguenze della garanzia col rimborso della somma
    pagata, degli interessi e di tutte le spese» -/
def buyOffRefund (paid interest costs : NatCents) : NatCents := paid + interest + costs

/-! ## More on defects: damages, qualities, samples -/

/-- Damages for a defect. `provesBlameless`: the seller proves that he did not know of it without fault.
    [RD:1942:262 art. 1494] «In ogni caso il venditore e' tenuto verso il compratore al risarcimento del danno, se non
    prova di avere ignorato senza colpa i vizi della cosa.»
    Not modelled: the second paragraph, which makes the seller liable for the damage that the defects caused and
    does not say whether the same proof frees him. -/
def defectDamagesDue (provesBlameless : Bool) : Bool := !provesBlameless

/-- What the seller gives back after termination for a defect.
    [RD:1942:262 art. 1493] «il venditore deve restituire il prezzo e rimborsare al compratore le spese e i pagamenti
    legittimamente fatti per la vendita. Il compratore deve restituire la cosa, se questa non e' perita in
    conseguenza dei vizi.»
    After withdrawal for the measure: [RD:1942:262 art. 1539] «il venditore e' tenuto a restituire il prezzo e a
    rimborsare le spese del contratto» -/
def givenBack (price costs : NatCents) : NatCents := price + costs

/-- The buyer may terminate for lack of quality on day `on`; `days` is eight unless another term holds. The
    general rules on breach apply besides.
    [RD:1942:262 art. 1497] «non ha le qualita' promesse ovvero quelle essenziali per l'uso a cui e' destinata»,
    «purche' il difetto di qualita' ecceda i limiti di tolleranza stabiliti dagli usi. Tuttavia il diritto di
    ottenere la risoluzione e' soggetto alla decadenza e alla prescrizione stabilite dall'art. 1495.» -/
def qualityTermination (lacksPromised lacksEssential beyondTolerance : Bool) (c : Course) (days : Nat)
    (on : Date) : Bool :=
  (lacksPromised || lacksEssential) && beyondTolerance && c.maySue days on

/-- Whether a difference from the sample gives termination.
    [RD:1942:262 art. 1522] «questo deve servire come esclusivo paragone per la qualita' della merce, e in tal caso
    qualsiasi difformita' attribuisce al compratore il diritto alla risoluzioni del contratto. Qualora, pero', dalla
    convenzione o dagli usi risulti che il campione deve servire unicamente a indicare in modo approssimativo la
    qualita', si puo' domandare la risoluzione soltanto se la difformita' dal campione sia notevole. In ogni caso
    l'azione e' soggetta alla decadenza alla prescrizione stabilite dall'art. 1495.» -/
def sampleTermination (onlyApproximate differs notably : Bool) (c : Course) (days : Nat) (on : Date) : Bool :=
  differs && (!onlyApproximate || notably) && c.maySue days on

/-- Neither promise nor sample outlives the year from delivery. -/
theorem quality_claims_end_with_the_year (a b t : Bool) (c : Course) (days : Nat) (on : Date)
    (h : ¬ on ≤ c.actionEnds) :
    qualityTermination a b t c days on = false ∧ sampleTermination a b t c days on = false := by
  simp [qualityTermination, sampleTermination, Course.maySue, h]

/-- Last day to report a fault under a guarantee of good functioning, with `agreed` days if the parties chose
    another term. [RD:1942:262 art. 1512] «salvo patto contrario, deve denunziare al venditore il difetto di
    funzionamento entro trenta giorni dalla scoperta» Such a guarantee can also rest on usage alone:
    [RD:1942:262 art. 1512] «Sono salvi gli usi i quali stabiliscono che la garanzia di buon funzionamento e' dovuta
    anche in mancanza di patto espresso.» The judge may give time for repair or replacement:
    [RD:1942:262 art. 1512] «salvo il risarcimento dei danni». -/
def functioningNoticeEnds (discovery : Date) (agreed : Option Nat) : Date :=
  plainExpiry discovery (.days (agreed.getD 30))

/-- Without another agreement this is the first date of `functioningGuaranteeEnds`. -/
theorem functioning_notice_default (d : Date) :
    functioningNoticeEnds d none = (functioningGuaranteeEnds d).1 := by
  simp only [functioningNoticeEnds, functioningGuaranteeEnds, Option.getD_none]

/-! ## Exercise and effects of the right to buy back -/

/-- Exercise of the *riscatto*, against a term that ends on a given day. The code does not say from which day
    the term runs, so its end is an input. -/
structure BuyBack where
  immovable : Bool
  declared : Option Date
  inWriting : Bool
  /-- Payment of the liquid sums due for price, costs and other payments lawfully made for the sale. -/
  sumsPaid : Option Date
  /-- The buyer refused to receive the payment. -/
  paymentRefused : Bool
  /-- *Offerta reale* after the refusal. -/
  formalOffer : Option Date
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1503] «Il venditore decade dal diritto di riscatto, se entro il termine fissato non comunica al
    compratore la dichiarazione di riscatto e non gli corrisponde le somme liquide dovute», «Se il compratore
    rifiuta di ricevere il pagamento di tali rimborsi, il venditore decade dal diritto di riscatto, qualora non ne
    faccia offerta reale entro otto giorni dalla scadenza del termine. Nella vendita di beni immobili la
    dichiarazione di riscatto deve essere fatta per iscritto, sotto pena di nullita'.» The term itself cannot be
    lengthened: [RD:1942:262 art. 1501] «Il termine stabilito dalla legge e' perentorio e non si puo' prorogare.»
    Reading adopted: declaration and payment are both needed in time. -/
def BuyBack.effective (b : BuyBack) (termEnds : Date) : Bool :=
  b.declared.any (fun d => decide (d ≤ termEnds)) && (!b.immovable || b.inWriting) &&
    (if b.paymentRefused then b.formalOffer.any (fun d => decide (d ≤ plainExpiry termEnds (.days 8)))
     else b.sumsPaid.any (fun d => decide (d ≤ termEnds)))

/-- A refusal by the buyer prolongs the time to offer the money, not the time to declare. -/
theorem no_late_declaration (b : BuyBack) (termEnds d : Date) (hd : b.declared = some d)
    (h : ¬ d ≤ termEnds) : b.effective termEnds = false := by
  simp [BuyBack.effective, hd, h]

/-- Without writing land cannot be bought back, whatever was paid. -/
theorem oral_declaration_for_land (b : BuyBack) (termEnds : Date) (hi : b.immovable = true)
    (hw : b.inWriting = false) : b.effective termEnds = false := by
  simp [BuyBack.effective, hi, hw]

/-- All that the seller who buys back must refund in the end.
    [RD:1942:262 art. 1502] «e' tenuto a rimborsare al compratore il prezzo, le spese e ogni altro pagamento
    legittimamente fatto per la vendita, le spese per le riparazioni necessarie e, nei limiti dell'aumento, quelle
    che hanno aumentato il valore della cosa» -/
def buyBackTotal (price saleCosts necessaryRepairs improvements increaseInValue : NatCents) : NatCents :=
  price + saleCosts + necessaryRepairs + min improvements increaseInValue

/-- [RD:1942:262 art. 1502] «Fino al rimborso delle spese necessarie e utili, il compratore ha diritto di ritenere la
    cosa. Il giudice tuttavia, per il rimborso delle spese utili, puo' accordare una dilazione» -/
def buyerMayRetain (necessaryRefunded usefulRefunded usefulDeferredByCourt : Bool) : Bool :=
  !necessaryRefunded || (!usefulRefunded && !usefulDeferredByCourt)

/-- [RD:1942:262 art. 1504] «puo' ottenere il rilascio della cosa anche dai successivi acquirenti, purche' il patto sia
    ad essi opponibile. Se l'alienazione e' stata notificata al venditore, il riscatto deve essere esercitato in
    confronto del terzo acquirente.» `exercisedAgainstThird` matters only after such a notice. -/
def buyBackReachesThird (pactOpposable resaleNotified exercisedAgainstThird : Bool) : Bool :=
  pactOpposable && (!resaleNotified || exercisedAgainstThird)

/-- Leases granted by the buyer that the seller must respect; charges and mortgages fall.
    [RD:1942:262 art. 1505] «riprende la cosa esente dai pesi e dalle ipoteche da cui sia stata gravata; ma e' tenuto a
    mantenere le locazioni fatte senza frode, purche' abbiano data certa e siano state convenute per un tempo non
    superiore ai tre anni» -/
def leaseSurvivesBuyBack (fraud certainDate : Bool) (agreedMonths : Nat) : Bool :=
  !fraud && certainDate && decide (agreedMonths ≤ 36)

/-- A longer lease is not cut down to three years: by the letter it is not among those to be respected. -/
theorem long_lease_falls (f c : Bool) (m : Nat) (h : 36 < m) : leaseSurvivesBuyBack f c m = false := by
  have : ¬ m ≤ 36 := by omega
  simp [leaseSurvivesBuyBack, this]

/-- [RD:1942:262 art. 1506] «Se la cosa non e' comodamente divisibile e si fa luogo all'incanto, il venditore che non ha
    esercitato il riscatto anteriormente all'aggiudicazione decade da tale diritto, anche se aggiudicatario sia lo
    stesso compratore.» -/
def lostAtAuction (auctioned exercisedBeforeAward : Bool) : Bool := auctioned && !exercisedBeforeAward

inductive Extent where
  | ownShare | whole | nothing
  deriving DecidableEq, Repr

/-- What one of several sellers of an undivided thing can buy back. `together`: they sold it by one contract, or a
    single seller left several heirs.
    [RD:1942:262 art. 1507] «ciascuna puo' esercitare il diritto di riscatto solo sopra la quota che le spettava.»,
    «Il compratore, nei casi sopra espressi, puo' esigere che tutti i venditori o tutti i coeredi esercitino
    congiuntamente il diritto di riscatto dell'intera cosa; se essi non si accordano, il riscatto puo' esercitarsi
    soltanto da parte di colui o di coloro che offrono di riscattare la cosa per intero.»
    [RD:1942:262 art. 1508] «il compratore non puo' valersi della facolta' prevista dall'ultimo comma dell'articolo
    precedente» -/
def buyBackExtent (together buyerDemandsWhole allAgree offersWhole : Bool) : Extent :=
  if together && buyerDemandsWhole then (if allAgree || offersWhole then .whole else .nothing) else .ownShare

/-- One who sold his share by a contract of his own can never be forced out of it by the buyer's demand. -/
theorem separate_sellers_are_safe (d a o : Bool) : buyBackExtent false d a o = .ownShare := rfl

/-- [RD:1942:262 art. 1509] «si puo' esercitare contro ciascuno di essi solo per la parte che gli spetta, anche quando la
    cosa venduta e' tuttora indivisa. Se l'eredita' e' stata divisa e la cosa venduta e' stata assegnata a uno degli
    eredi, il diritto di riscatto non puo' esercitarsi contro di lui che per la totalita'.» -/
def buyBackAgainstHeir (dividedAndAssignedToHim : Bool) : Extent :=
  if dividedAndAssignedToHim then .whole else .ownShare

/-! ## Movables: breach, trial of the thing, retaking -/

/-- Loss covered after a sale or purchase on behalf of the party in breach; a greater damage can be added.
    The purchase is for fungible things with a current price.
    [RD:1942:262 art. 1515] «Il venditore ha diritto alla differenza tra il prezzo convenuto e il ricavo netto della
    vendita, oltre al risarcimento del maggior danno.»
    [RD:1942:262 art. 1516] «Il compratore ha diritto alla differenza tra l'ammontare della spesa occorsa per l'acquisto
    e il prezzo convenuto, oltre al risarcimento del maggior danno.» -/
def substituteDifference (agreed obtainedOrSpent : NatCents) (inBreach : Party) : NatCents :=
  match inBreach with
  | .buyer => agreed - obtainedOrSpent
  | .seller => obtainedOrSpent - agreed

/-- The party who was let down ends at the agreed price: what the substitute sale brought and the difference make
    it up; what the substitute purchase cost less the difference is never above it. -/
theorem substitute_restores_the_bargain (a x : NatCents) :
    a ≤ x + substituteDifference a x .buyer ∧ x - substituteDifference a x .seller ≤ a := by
  simp only [substituteDifference]
  dsimp only [NatCents] at *
  omega

/-- When a sale of movables ends by itself. -/
inductive LetDown where
  /-- A party offered delivery or price before the term; did the other perform? -/
  | offeredBeforeTerm (otherPerformed : Bool)
  /-- The price was not yet due; did the buyer come and accept the thing offered beforehand? -/
  | offeredForCollection (collected : Bool)
  deriving DecidableEq, Repr

/-- Termination by operation of law; if `false`, the general rules on breach remain.
    [RD:1942:262 art. 1517] «prima della scadenza del termine stabilito, abbia offerto all'altro, nelle forme di uso, la
    consegna della cosa o il pagamento del prezzo, se l'altra parte non adempie la propria obbligazione», «il
    compratore, la cui obbligazione di pagare il prezzo non sia scaduta, non si presenta per ricevere la cosa
    preventivamente offerta, ovvero non l'accetta», «deve darne comunicazione all'altra parte entro otto giorni dalla
    scadenza del termine» -/
def terminatedByLaw (l : LetDown) (termEnds : Date) (notice : Option Date) : Bool :=
  (match l with | .offeredBeforeTerm p => !p | .offeredForCollection c => !c) &&
    notice.any fun n => decide (n ≤ plainExpiry termEnds (.days 8))

/-- An unpaid seller who claims the things back. -/
structure Retaking where
  creditGranted : Bool
  paid : Bool
  stillWithBuyer : Bool
  sameState : Bool
  delivery : Date
  claim : Date
  /-- `none`: no creditor of the buyer stands in the way, neither the landlord with a *privilegio* nor one who had
      the things attached. Otherwise whether he is proved to have known that the price was still due. -/
  creditorKnew : Option Bool
  deriving DecidableEq, Repr

/-- The seller may take back unpaid things, also against the creditor if there is one.
    [RD:1942:262 art. 1519] «Se la vendita e' stata fatta senza dilazione per il pagamento del prezzo, il venditore, in
    mancanza di pagamento, puo' riprendere il possesso delle cose vendute, finche' queste si trovano presso il
    compratore, purche' la domanda sia proposta entro quindici giorni dalla consegna e le cose si trovino nello stato
    in cui erano al tempo della consegna stessa.», «salvo che si provi che il creditore», «conosceva che il prezzo era
    ancora dovuto», «a meno che si provi che essi, al momento del sequestro o del pignoramento, conoscevano che il
    prezzo era ancora dovuto»
    Reading adopted: a creditor who did not know bars the retaking altogether, because the right
    «non si puo' esercitare in pregiudizio dei privilegi»; the other reading is that the seller may take the things back but the creditor keeps his
    preference on them. -/
def Retaking.allowed (r : Retaking) : Bool :=
  !r.creditGranted && !r.paid && r.stillWithBuyer && r.sameState &&
    decide (r.claim ≤ plainExpiry r.delivery (.days 15)) && r.creditorKnew.getD true

/-- A seller who gave credit has no such right, however soon he acts. -/
theorem credit_bars_retaking (r : Retaking) (h : r.creditGranted = true) : r.allowed = false := by
  simp [Retaking.allowed, h]

inductive ApprovalState where
  | perfected | sellerFreed | notPerfected
  deriving DecidableEq, Repr

/-- Sale subject to the buyer's approval. `approved`: the seller was told before the term ran out. `buyerActed`: within the term he examined the thing at the seller's, or
    said something about the thing in his hands.
    [RD:1942:262 art. 1520] «la vendita non si perfeziona fino a che il gradimento non sia comunicato al venditore. Se
    l'esame della cosa deve farsi presso il venditore, questi e' liberato, qualora il compratore non vi proceda nel
    termine stabilito dal contratto o dagli usi, o, in mancanza, in un termine congruo fissato dal venditore. Se la
    cosa si trova presso il compratore e questi non si pronunzia nel termine sopra indicato, la cosa si considera di
    suo gradimento.» -/
def approvalSale (approved thingWithBuyer termExpired buyerActed : Bool) : ApprovalState :=
  if approved then .perfected
  else if termExpired && !buyerActed then (if thingWithBuyer then .perfected else .sellerFreed)
  else .notPerfected

/-- The same silence binds the buyer who has the thing and frees the seller who kept it. -/
theorem silence_depends_on_who_holds_the_thing :
    approvalSale false true true false = .perfected ∧ approvalSale false false true false = .sellerFreed :=
  ⟨rfl, rfl⟩

/-! ## Reserved title against third persons, and termination -/

/-- [RD:1942:262 art. 1524] «La riserva della proprieta' e' opponibile ai creditori del compratore, solo se risulta da
    atto scritto avente data certa anteriore al pignoramento.» -/
def reserveBindsCreditors (inWriting : Bool) (certainDate : Option Date) (attachment : Date) : Bool :=
  inWriting && certainDate.any fun d => decide (d < attachment)

/-- Against one who bought the thing from the buyer; `none`: the article does not decide. The amount is still
    printed in lire, and no conversion is attempted.
    [RD:1942:262 art. 1524] «Se la vendita ha per oggetto macchine e il prezzo e' superiore alle lire trentamila, la
    riserva della proprieta' e' opponibile anche al terzo acquirente, purche' il patto di riservato dominio sia
    trascritto in apposito registro tenuto nella cancelleria del tribunale nella giurisdizione del quale e' collocata
    la macchina, e questa, quando e' acquistata dal terzo, si trovi ancora nel luogo dove la trascrizione e' stata
    eseguita. Sono salve le disposizioni relative ai beni mobili iscritti in pubblici registri.» -/
def reserveBindsLaterBuyer (machineAbove30000Lire publiclyRegistered transcribed stillInPlace : Bool) :
    Option Bool :=
  if publiclyRegistered || !machineAbove30000Lire then none else some (transcribed && stillInPlace)

/-- Contracts to which the rule on the instalments received applies. -/
inductive Reserved where
  | saleByInstalments
  /-- In the form of a lease, the property to pass at the end by payment of the agreed rents. -/
  | leaseEndingInProperty
  deriving DecidableEq, Repr

/-- What the seller keeps after termination for the buyer's breach. `agreedForfeit`: a clause leaves him the
    instalments paid as indemnity; `reducedTo`: the sum to which the judge cut that indemnity, if he did. The
    contract `_c` makes no difference:
    [RD:1942:262 art. 1526] «La stessa disposizione si applica nel caso in cui il contratto sia configurato come
    locazione, e sia convenuto che, al termine di esso, la proprieta' della cosa sia acquisita al conduttore per
    effetto del pagamento dei canoni pattuiti.»
    [RD:1942:262 art. 1526] «il venditore deve restituire le rate riscosse, salvo il diritto a un equo compenso per l'uso
    della cosa, oltre al risarcimento del danno. Qualora si sia convenuto che le rate pagate restino acquisite al
    venditore a titolo d'indennita', il giudice, secondo le circostanze, puo' ridurre l'indennita' convenuta.» -/
def keptAfterTermination (_c : Reserved) (received : NatCents) (agreedForfeit : Bool)
    (reducedTo : Option NatCents) (fairUse damages : NatCents) : NatCents :=
  if agreedForfeit then min received (reducedTo.getD received) else fairUse + damages

/-- The forfeit clause stands until a judge reduces it, and can never bring more than was paid. -/
theorem forfeit_clause (c : Reserved) (r u d : NatCents) (x : Option NatCents) :
    keptAfterTermination c r true none u d = r ∧ keptAfterTermination c r true x u d ≤ r :=
  ⟨by simp [keptAfterTermination], by simp only [keptAfterTermination, ite_true]; exact Nat.min_le_left _ _⟩

/-! ## Documents, goods in transit, securities at term -/

/-- [RD:1942:262 art. 1528] «Quando i documenti sono regolari, il compratore non puo' rifiutare il pagamento del prezzo
    adducendo eccezioni relative alla qualita' e allo stato delle cose, a meno che queste risultino gia'
    dimostrate.» Only for exceptions about quality and state; `none`: the documents are not regular. -/
def mayRefuseForQuality (documentsRegular alreadyProved : Bool) : Option Bool :=
  if documentsRegular then some alreadyProved else none

/-- Whether this article puts the risks of the journey on the buyer from the handing over to the carrier.
    [RD:1942:262 art. 1529] «Se la vendita ha per oggetto cose in viaggio, e tra i documenti consegnati al compratore e'
    compresa la polizza di assicurazione per i rischi del trasporto», «Questa disposizione non si applica se il
    venditore al tempo del contratto era a conoscenza della perdita o dell'avaria della merce, e le ha in mala fede
    taciute al compratore.» -/
def transitRiskOnBuyer (inTransit insurancePolicyHandedOver sellerHidLoss : Bool) : Bool :=
  inTransit && insurancePolicyHandedOver && !sellerHidLoss

/-- An act done at least `n` whole days before an event. For securities sold at term, the list before a drawing:
    [RD:1942:262 art. 1533] «almeno un giorno prima dell'inizio dell'estrazione»
    and the sums for calls on shares: [RD:1942:262 art. 1534] «almeno due giorni prima della scadenza» -/
def atLeastDaysBefore (n : Nat) (act event : Date) : Bool := decide (act.addDays n ≤ event)

/-- Sum due when a sale of securities at term is prolonged; the article does not say by whom.
    [RD:1942:262 art. 1535] «e' dovuta la differenza tra il prezzo originario e quello corrente nel giorno della scadenza,
    salva l'osservanza degli usi diversi» -/
def prolongationDifference (original current : NatCents) : Nat := ((original : Int) - current).natAbs

/-! ## Sale of an inheritance -/

/-- Whether the seller warrants the single objects; `none`: they were specified, and the article does not go on.
    [RD:1942:262 art. 1542] «Chi vende un'eredita' senza specificarne gli oggetti non e' tenuto a garantire che la propria
    qualita' di erede.» For a gift the warranty follows another article:
    [RD:1942:262 art. 1547] «Nelle alienazioni a titolo gratuito la garanzia e' regolata dall'art. 797.» -/
def inheritanceObjectsWarranted (objectsSpecified : Bool) : Option Bool :=
  if objectsSpecified then none else some false

/-- [RD:1942:262 art. 1544] «Se il venditore ha percepito i frutti di qualche bene o riscosso qualche credito ereditario,
    ovvero ha venduto qualche bene dell'eredita', e' tenuto a rimborsarne il compratore, salvo patto contrario.» -/
def heirRefunds (agreed : Option NatCents) (fruits credits soldGoods : NatCents) : NatCents :=
  agreed.getD (fruits + credits + soldGoods)

/-- [RD:1942:262 art. 1545] «Il compratore deve rimborsare il venditore di quanto questi ha pagato per debiti e pesi
    dell'eredita', e deve corrispondergli quanto gli sarebbe dovuto dall'eredita' medesima, salvo che sia convenuto
    diversamente.» -/
def inheritanceBuyerRefunds (agreed : Option NatCents) (debtsAndBurdensPaid owedToSeller : NatCents) : NatCents :=
  agreed.getD (debtsAndBurdensPaid + owedToSeller)

/-- Whether the buyer answers for the debts, jointly with the seller. The article does not say whether a contrary
    pact can be held against the creditors.
    [RD:1942:262 art. 1546] «Il compratore, se non vi e' patto contrario, e' obbligato in solido col venditore a pagare i
    debiti ereditari.» -/
def buyerAnswersForDebts (contraryPact : Bool) : Bool := !contraryPact

/-- Where nothing else was agreed the buyer stands as if he had been heir from the start: benefits the seller drew
    and burdens he bore balance out, whatever they were. `estate` is what is left after them. -/
theorem buyer_stands_as_heir (estate fruits credits sold debts : NatCents) :
    ((estate : Int) - fruits - credits - sold + debts) + heirRefunds none fruits credits sold
      - inheritanceBuyerRefunds none debts 0 = estate := by
  simp only [heirRefunds, inheritanceBuyerRefunds, Option.getD_none]
  dsimp only [NatCents] at *
  omega

/-! ## Pre-emption between co-heirs -/

/-- Last of the notices, if every co-heir got one. -/
def lastNotice : List (Option Date) → Option Date
  | [] => none
  | [n] => n
  | n :: ns => n.bind fun d => (lastNotice ns).map (Date.max d)

/-- End of the time for pre-emption; `none` while it has not begun to run.
    [RD:1942:262 art. 732] «Questo diritto deve essere esercitato nel termine di due mesi dall'ultima delle
    notificazioni. In mancanza della notificazione, i coeredi hanno diritto di riscattare la quota
    dall'acquirente e da ogni successivo avente causa, finche' dura lo stato di comunione ereditaria.»
    Reading adopted: the last notice is the last of those due to all the co-heirs, so that nothing runs until each has
    been told; the other reading is the last of those that were made. -/
def preemptionEnds (notices : List (Option Date)) : Option Date :=
  (lastNotice notices).map fun d => plainExpiry d (.months 2)

/-- In that reading one forgotten co-heir keeps the term from running for all of them. -/
theorem one_missing_notice_stops_the_term (ns : List (Option Date)) (h : none ∈ ns) :
    preemptionEnds ns = none := by
  have : lastNotice ns = none := by
    induction ns with
    | nil => rfl
    | cons n ns ih =>
        cases ns with
        | nil => simp at h; simp [lastNotice, h]
        | cons m ms =>
            cases n with
            | none => rfl
            | some d =>
                have hm : none ∈ m :: ms := by simpa using h
                simp [lastNotice, ih hm]
  simp [preemptionEnds, this]

/-- When all have been told, the term counts from a day not earlier than any of the notices. -/
theorem term_not_before_any_notice (ns : List (Option Date)) (l : Date) (h : lastNotice ns = some l) :
    ∀ d, some d ∈ ns → d ≤ l := by
  induction ns generalizing l with
  | nil => simp [lastNotice] at h
  | cons n ns ih =>
      cases ns with
      | nil =>
          intro d hd
          simp only [List.mem_singleton] at hd
          simp only [lastNotice] at h
          rw [h] at hd; cases hd; exact Date.le_refl _
      | cons m ms =>
          cases n with
          | none => simp [lastNotice] at h
          | some e =>
              simp only [lastNotice, Option.bind_some, Option.map_eq_some_iff] at h
              obtain ⟨k, hk, rfl⟩ := h
              intro d hd
              rcases List.mem_cons.1 hd with hd | hd
              · cases hd; exact Date.le_max_left _ _
              · exact Date.le_trans (ih k hk d hd) (Date.le_max_right _ _)

end ItalianLaw.Civil.Sale
