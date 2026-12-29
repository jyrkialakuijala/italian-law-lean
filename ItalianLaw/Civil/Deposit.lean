import ItalianLaw.Civil.Breach
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Deposit: the general contract, things brought to a hotel, general warehouses

COVERS RD:1942:262 1766-1797
LEFT OUT RD:1942:262 1775: the depositary gives back the fruits he took; no limit, amount or time
LEFT OUT RD:1942:262 1777: calling the depositor into a suit over the thing, and deposit by order of the court
LEFT OUT RD:1942:262 1788: right to inspect the goods and take samples of use
LEFT OUT RD:1942:262 1789: the way of the sale (art. 1515); only when the warehouse may sell, and what it owes, is here
LEFT OUT RD:1942:262 1791: one register with counterfoil for the two titles; their common contents are here
LEFT OUT RD:1942:262 1792: in whose name the titles are made out, and their transfer by endorsement

Three layers. Hotels and the businesses of art. 1786 have special rules on liability (artt. 1783-1785-quinquies): a
clause that excludes or limits it is judged by `hotelClauseVoid`, not by the general `Breach.exclusionVoid`. General
warehouses have those of artt. 1787-1797, and the ordering decree RDL:1926:2290, of which only artt. 13 and 15 are used
(its art. 10 also speaks of the liability of the warehouse; here the later art. 1787 of the Code is followed). Money
deposited with a bank has rules of its own (art. 1834), not modelled; the irregular deposit refers to the loan
(`Civil/Loan.lean`).
-/

namespace ItalianLaw.Civil.Deposit

open ItalianLaw.Core ItalianLaw.Civil

/-! ## The contract -/

/-- [RD:1942:262 art. 1766] «Il deposito e' il contratto col quale una parte riceve dall'altra una cosa mobile con
    l'obbligo di custodirla e di restituirla in natura.» No form is named. -/
def isDeposit (received movable mustKeep mustReturnInKind : Bool) : Bool :=
  received && movable && mustKeep && mustReturnInKind

/-- Whether the deposit is presumed to be gratuitous. `contraryWill`: from the profession of the depositary or from
    other circumstances one must gather that the parties wanted otherwise. [RD:1942:262 art. 1767] «Il deposito si
    presume gratuito, salvo che dalla qualita' professionale del depositario o da altre circostanze si debba desumere
    una diversa volonta' delle parti.» -/
def presumedGratuitous (contraryWill : Finding) : Option Bool := contraryWill.decide false true

/-- What the depositor owes. [RD:1942:262 art. 1781] «Il depositante e' obbligato a rimborsare il depositario delle
    spese fatte per conservare la cosa, a tenerlo indenne delle perdite cagionate dal deposito e a pagargli il compenso
    pattuito.» The costs of giving the thing back are added: [RD:1942:262 art. 1774] «Le spese per la restituzione sono
    a carico del depositante.» -/
def depositorOwes (conservation losses agreedFee returnCosts : NatCents) : NatCents :=
  conservation + losses + agreedFee + returnCosts

/-- A gratuitous deposit is not without cost for the depositor. -/
theorem gratuitous_is_not_free (c l r : NatCents) : depositorOwes c l 0 r = c + l + r := by
  simp [depositorOwes]

/-- How the fault of the depositary is judged. [RD:1942:262 art. 1768] «Il depositario deve usare nella custodia la
    diligenza del buon padre di famiglia. Se il deposito e' gratuito, la responsabilita' per colpa e' valutata con minor
    rigore.» How much less, is not said. -/
inductive Care where
  | ordinary | ordinaryJudgedLessStrictly
  deriving DecidableEq, Repr

def care (gratuitous : Bool) : Care := if gratuitous then .ordinaryJudgedLessStrictly else .ordinary

/-- What the depositor gets from a depositary without capacity, beside liability for conservation within the limits of
    tort. [RD:1942:262 art. 1769] «In ogni caso il depositante ha diritto di conseguire la restituzione della cosa
    finche' questa si trova presso il depositario; altrimenti puo' pretendere il rimborso di cio' che sia stato rivolto
    a vantaggio di quest'ultimo.» -/
inductive FromIncapable where
  | theThing
  | benefit (cents : NatCents)
  deriving DecidableEq, Repr

def fromIncapable (stillThere : Bool) (turnedToHisBenefit : NatCents) : FromIncapable :=
  if stillThere then .theThing else .benefit turnedToHisBenefit

/-- What the depositary does with the thing or with its custody. -/
inductive Conduct where
  | usesIt
  /-- Gives it in deposit to another. -/
  | subDeposit
  /-- Keeps it in another way than agreed. -/
  | keepsOtherwise (urgent noticeAsSoonAsPossible : Bool)
  deriving DecidableEq, Repr

/-- Whether he may. [RD:1942:262 art. 1770] «Il depositario non puo' servirsi della cosa depositata ne' darla in
    deposito ad altri, senza il consenso del depositante. Se circostanze urgenti lo richiedono, il depositario puo'
    esercitare la custodia in modo diverso da quello convenuto, dandone avviso al depositante appena e' possibile.» -/
def mayDo (consent : Bool) : Conduct → Bool
  | .usesIt | .subDeposit => consent
  | .keepsOtherwise urgent notice => consent || (urgent && notice)

/-- Urgency allows another way of keeping the thing, never its use or its deposit with another. -/
theorem urgency_never_allows_use :
    mayDo false .usesIt = false ∧ mayDo false .subDeposit = false ∧
    mayDo false (.keepsOtherwise true true) = true := by decide

/-- Whether the deposit is irregular. [RD:1942:262 art. 1782] «Se il deposito ha per oggetto una quantita' di danaro o
    di altre cose fungibili, con facolta' per il depositario di servirsene, questi ne acquista la proprieta' ed e'
    tenuto a restituirne altrettante della stessa specie e qualita'. In tal caso si osservano, in quanto applicabili, le
    norme relative al mutuo.» Which of the rules on the loan are «applicabili», for example on interest, the article
    does not say. -/
def irregular (moneyOrFungible mayUseIt : Bool) : Bool := moneyOrFungible && mayUseIt

/-! ## Giving the thing back -/

/-- An agreed term that is still running, and for whom it was agreed. Both may be true. -/
structure RunningTerm where
  forDepositary : Bool
  forDepositor : Bool
  deriving DecidableEq, Repr

/-- Whether the depositary must give the thing back now. [RD:1942:262 art. 1771] «Il depositario deve restituire la cosa
    appena il depositante la richiede, salvo che sia convenuto un termine nell'interesse del depositario.» -/
def mustGiveBack (requested : Bool) (term : Option RunningTerm) : Bool :=
  requested && !(term.any (·.forDepositary))

/-- Whether the depositor must take the thing back now. [RD:1942:262 art. 1771] «Il depositario puo' richiedere in
    qualunque tempo che il depositante riprenda la cosa, salvo che sia convenuto un termine nell'interesse del
    depositante. Anche se non e' stato convenuto un termine, il giudice puo' concedere al depositante un termine congruo
    per ricevere la cosa.» -/
def mustTakeBack (requested : Bool) (term : Option RunningTerm) (courtTermRunning : Bool) : Bool :=
  requested && !(term.any (·.forDepositor)) && !courtTermRunning

/-- An agreed term binds only the party against whom it was agreed; without one both can end the deposit at any time. -/
theorem term_binds_one_side :
    mustGiveBack true none = true ∧ mustTakeBack true none false = true ∧
    mustGiveBack true (some ⟨false, true⟩) = true ∧ mustTakeBack true (some ⟨false, true⟩) false = false := by decide

/-- Whether the court settles how the thing is given back. [RD:1942:262 art. 1772] «Se piu' sono i depositanti di una
    cosa ed essi non si accordano circa la restituzione, questa deve farsi secondo le modalita' stabilite dall'autorita'
    giudiziaria. La stessa norma si applica quando a un solo depositante succedono piu' eredi, se la cosa non e'
    divisibile.» Of several depositaries, the depositor may ask the one who holds the thing, who must tell the others.
    -/
def courtSettlesReturn (depositors heirsOfTheOnlyOne : Nat) (agree divisible : Bool) : Bool :=
  !agree && (decide (1 < depositors) || (decide (1 < heirsOfTheOnlyOne) && !divisible))

/-- Place of the return. [RD:1942:262 art. 1774] «Salvo diversa convenzione, la restituzione della cosa deve farsi nel
    luogo in cui doveva essere custodita.» -/
def placeOfReturn {Place : Type} (agreed : Option Place) (custody : Place) : Place := agreed.getD custody

/-- Stolen thing: the depositary found out that it comes from a crime and knows the person from whom it was taken. -/
structure CrimeNotice where
  /-- Day on which he told that person of the deposit, if he did. -/
  notified : Option Date
  oppositionServed : Bool
  returned : Date
  deriving DecidableEq, Repr

/-- A return of the thing. -/
structure Return where
  /-- To the depositor or to the person indicated to receive it. -/
  toEntitled : Bool
  /-- The deposit was also in the interest of a third person, who told both parties that he adheres. -/
  thirdAdhered : Bool
  thirdConsents : Bool
  crime : Option CrimeNotice
  deriving DecidableEq, Repr

/-- Whether the return frees the depositary. [RD:1942:262 art. 1777] «Il depositario deve restituire la cosa al
    depositante o alla persona indicata per riceverla, e non puo' esigere che il depositante provi di esserne
    proprietario.» [RD:1942:262 art. 1773] «Se la cosa e' stata depositata anche nell'interesse di un terzo e questi ha
    comunicato al depositante e al depositario la sua adesione, il depositario non puo' liberarsi restituendo la cosa al
    depositante senza il consenso del terzo.» [RD:1942:262 art. 1778] «Il depositario e' liberato se restituisce la cosa
    al depositante decorsi dieci giorni dalla denunzia senza che gli sia stata notificata opposizione.» The day after
    the tenth is the first on which the ten days have passed. `none`: a stolen thing returned without telling the
    victim, too early, or against his opposition: the article imposes the notice, and does not say whether the
    depositary is freed all the same. For one depositor; for several who do not agree see `courtSettlesReturn`. -/
def Return.frees (r : Return) : Option Bool :=
  if !r.toEntitled || (r.thirdAdhered && !r.thirdConsents) then some false
  else match r.crime with
    | none => some true
    | some c =>
      let inTime := c.notified.any fun n => decide (plainExpiry n (.days 10) < c.returned)
      if !c.oppositionServed && inTime then some true else none

/-- On the tenth day after the notice the depositary is not yet safe, on the eleventh he is. -/
theorem ten_days_after_notice :
    Return.frees ⟨true, false, false, some ⟨some ⟨2026, 3, 2⟩, false, ⟨2026, 3, 12⟩⟩⟩ = none ∧
    Return.frees ⟨true, false, false, some ⟨some ⟨2026, 3, 2⟩, false, ⟨2026, 3, 13⟩⟩⟩ = some true := by decide

/-- Once a third person has adhered, the depositor alone can no longer free the depositary, whatever else is in order.
    -/
theorem adhesion_ties_the_depositor (r : Return) (h : r.thirdAdhered = true) (hc : r.thirdConsents = false) :
    r.frees = some false := by simp [Return.frees, h, hc]

/-- Whether the depositary is free of every obligation. [RD:1942:262 art. 1779] «Il depositario e' liberato da ogni
    obbligazione, se risulta che la cosa gli appartiene e che il depositante non ha su di essa alcun diritto.» -/
def freeAsOwner (hisOwn depositorHasSomeRight : Bool) : Bool := hisOwn && !depositorHasSomeRight

/-- What remains when the thing was taken from the depositary by a fact not imputable to him. -/
structure AfterLoss where
  mustReturnThing : Bool
  /-- For not telling the depositor at once. -/
  owesDamages : Bool
  /-- What he got in consequence of the fact goes to the depositor. -/
  handsOver : NatCents
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1780] «Se la detenzione della cosa e' tolta al depositario in conseguenza di un fatto a lui non
    imputabile, egli e' liberato dall'obbligazione di restituire la cosa, ma deve, sotto pena di risarcimento del danno,
    denunziare immediatamente al depositante il fatto per cui ha perduto la detenzione. Il depositante ha diritto di
    ricevere cio' che, in conseguenza del fatto stesso, il depositario abbia conseguito, e subentra nei diritti
    spettanti a quest'ultimo.» -/
def afterBlamelessLoss (toldAtOnce : Bool) (got : NatCents) : AfterLoss := ⟨false, !toldAtOnce, got⟩

/-- What the heir of the depositary owes who sold the thing in good faith, not knowing of the deposit.
    [RD:1942:262 art. 1776] «e' obbligato soltanto a restituire il corrispettivo ricevuto. Se questo non e' stato ancora
    pagato, il depositante subentra nel diritto dell'alienante.» -/
inductive FromHeir where
  | price (cents : NatCents)
  /-- The depositor takes the claim against the buyer. -/
  | claimOnBuyer
  deriving DecidableEq, Repr

def fromHeir (pricePaid : Option NatCents) : FromHeir := pricePaid.elim .claimOnBuyer .price

/-! ## Things brought to a hotel -/

inductive Business where
  | hotel
  | careHome | publicShows | bathing | boardingHouse | restaurant | sleepingCar
  /-- `similar`: whether it is like those named. -/
  | other (similar : Finding)
  deriving DecidableEq, Repr

/-- Whether the rules on hotels apply. [RD:1942:262 art. 1786] «Le norme di questa sezione si applicano anche agli
    imprenditori di case di cura, stabilimenti di pubblici spettacoli, stabilimenti balneari, pensioni, trattorie,
    carrozze letto e simili.» -/
def Business.hotelRules : Business → Option Bool
  | .other similar => similar.decide true false
  | _ => some true

/-- Where the thing was. -/
inductive Brought where
  /-- In the hotel while the client had the lodging. -/
  | inHotel
  /-- In custody of the hotel keeper, his family or his helpers outside the hotel, in that time. -/
  | custodyOutside
  /-- In their custody before or after that time; `reasonable`: within a reasonable period. -/
  | custodyBeforeOrAfter (reasonable : Finding)
  | elsewhere
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1783] «Sono considerate cose portate in albergo: 1) le cose che vi si trovano durante il tempo nel
    quale il cliente dispone dell'alloggio; 2) le cose di cui l'albergatore, un membro della sua famiglia o un suo
    ausiliario assumono la custodia, fuori dell'albergo, durante il periodo di tempo in cui il cliente dispone
    dell'alloggio; 3) le cose di cui l'albergatore, un membro della sua famiglia o un suo ausiliario assumono la
    custodia sia nell'albergo, sia fuori dell'albergo, durante un periodo di tempo ragionevole, precedente o successivo
    a quello in cui il cliente dispone dell'alloggio.» -/
def Brought.counts : Brought → Option Bool
  | .inHotel | .custodyOutside => some true
  | .custodyBeforeOrAfter r => r.decide true false
  | .elsewhere => some false

/-- Whether the hotel keeper must take the thing in custody when asked. [RD:1942:262 art. 1784] «L'albergatore ha
    l'obbligo di accettare le carte-valori, il danaro contante e gli oggetti di valore; egli puo' rifiutarsi di
    riceverli soltanto se si tratti di oggetti pericolosi o che, tenuto conto della importanza e delle condizioni di
    gestione dell'albergo, abbiano valore eccessivo o natura ingombrante.» He may ask that it be «contenuta in un
    involucro chiuso o sigillato»; what follows if the client declines, is not said. For other things the article names
    no duty. -/
def mustAccept (securitiesCashOrValuable dangerous : Bool) (excessiveOrBulky : Finding) : Option Bool :=
  if !securitiesCashOrValuable || dangerous then some false else excessiveOrBulky.decide false true

/-- Damage, destruction or theft of a thing of the client. -/
structure HotelLoss where
  brought : Brought
  /-- A vehicle, a thing left in one, or a living animal. -/
  vehicleOrAnimal : Bool
  /-- Due to the client, his companions, servants or visitors, to *force majeure*, or to the nature of the thing. -/
  excludedCause : Bool
  /-- Due to fault of the hotel keeper, his family or his helpers. -/
  hotelFault : Bool
  handedOver : Bool
  wronglyRefused : Bool
  /-- The client reported it with unjustified delay after he noticed it. -/
  reportedTooLate : Finding
  loss : NatCents
  /-- Price of the lodging for a day; `none` where there is no lodging. -/
  dailyPrice : Option NatCents
  deriving DecidableEq, Repr

inductive HotelAnswer where
  /-- These rules do not help the client; whether others do is not decided here. -/
  | notByTheseRules
  | owes (cents : NatCents)
  deriving DecidableEq, Repr

/-- Whether the liability has no limit. [RD:1942:262 art. 1784] «La responsabilita' dell'albergatore e' illimitata: 1)
    quando le cose gli sono state consegnate in custodia; 2) quando ha rifiutato di ricevere in custodia cose che aveva
    l'obbligo di accettare.» [RD:1942:262 art. 1785-bis] «L'albergatore e' responsabile, senza che egli possa invocare
    il limite previsto dall'ultimo comma dell'articolo 1783, quando il deterioramento, la distruzione o la sottrazione
    delle cose portate dal cliente in albergo sono dovuti a colpa sua, dei membri della sua famiglia o dei suoi
    ausiliari.» -/
def HotelLoss.unlimited (l : HotelLoss) : Bool := l.hotelFault || l.handedOver || l.wronglyRefused

/-- What the hotel keeper owes. [RD:1942:262 art. 1783] «Gli albergatori sono responsabili di ogni deterioramento,
    distruzione o sottrazione delle cose portate dal cliente in albergo.», «La responsabilita' di cui al presente
    articolo e' limitata al valore di quanto sia deteriorato, distrutto o sottratto, sino all'equivalente di cento volte
    il prezzo di locazione dell'alloggio per giornata.» [RD:1942:262 art. 1785] «L'albergatore non e' responsabile
    quando il deterioramento, la distruzione o la sottrazione sono dovuti: 1) al cliente, alle persone che
    l'accompagnano, che sono al suo servizio o che gli rendono visita; 2) a forza maggiore; 3) alla natura della cosa.»
    [RD:1942:262 art. 1785-ter] «Fuori del caso previsto dall'articolo 1785-bis, il cliente non potra' valersi delle
    precedenti disposizioni se, dopo aver constatato il deterioramento, la distruzione o la sottrazione, denunci il
    fatto all'albergatore con ritardo ingiustificato.» [RD:1942:262 art. 1785-quinquies] «Le disposizioni della presente
    sezione non si applicano ai veicoli, alle cose lasciate negli stessi, ne' agli animali vivi.» `none`: a cause of
    art. 1785 and a fault of the hotel together; a period or a delay not yet assessed; a thing handed over or wrongly
    refused that is not among those brought to the hotel, since art. 1784 does not repeat that word; no price of a
    lodging by which to measure the limit. -/
def HotelLoss.answer (l : HotelLoss) : Option HotelAnswer :=
  if l.vehicleOrAnimal then some .notByTheseRules
  else match l.brought.counts with
    | none => none
    | some false => if l.handedOver || l.wronglyRefused then none else some .notByTheseRules
    | some true =>
      if l.excludedCause then (if l.hotelFault then none else some (.owes 0))
      else if l.hotelFault then some (.owes l.loss)
      else match l.reportedTooLate with
        | .established => some .notByTheseRules
        | .unassessed => none
        | .denied => if l.unlimited then some (.owes l.loss) else l.dailyPrice.map fun p => .owes (min l.loss (100 * p))

/-- A clause or a notice on the wall. [RD:1942:262 art. 1785-quater] «Sono nulli i patti o le dichiarazioni tendenti ad
    escludere o a limitare preventivamente la responsabilita' dell'albergatore.» Not for vehicles, things left in them
    and living animals, to which the section does not apply (art. 1785-quinquies, quoted above): a clause on them is
    judged by the general rule, `Breach.exclusionVoid`. -/
def hotelClauseVoid (excludesOrLimits inAdvance onVehicleOrAnimal : Bool) : Bool :=
  excludesOrLimits && inAdvance && !onVehicleOrAnimal

/-- Without fault and without custody the hotel never owes more than a hundred days' price. -/
theorem capped (l : HotelLoss) (p c : NatCents) (hu : l.unlimited = false) (hp : l.dailyPrice = some p)
    (h : l.answer = some (.owes c)) : c ≤ 100 * p := by
  have hf : l.hotelFault = false := by
    cases hh : l.hotelFault
    · rfl
    · simp [HotelLoss.unlimited, hh] at hu
  unfold HotelLoss.answer at h
  rw [hu, hp, hf] at h
  dsimp only [NatCents] at *
  repeat' split at h
  all_goals simp at h
  all_goals first | contradiction | (rw [← h]; exact Nat.min_le_right _ _) | (rw [← h]; exact Nat.zero_le _)

/-- For a loss by its own fault the late report of the client does not help the hotel. -/
theorem late_report_no_shield_for_fault (l : HotelLoss) (hb : l.brought = .inHotel) (hv : l.vehicleOrAnimal = false)
    (hc : l.excludedCause = false) (hf : l.hotelFault = true) : l.answer = some (.owes l.loss) := by
  simp [HotelLoss.answer, hb, hv, hc, hf, Brought.counts]

/-- The general rule lets the parties limit in advance the liability for slight fault, the rule for hotels does not,
    except for vehicles and animals. -/
theorem hotel_clause_stricter_than_general :
    Breach.exclusionVoid .debtor .slight false = false ∧ hotelClauseVoid true true false = true ∧
    hotelClauseVoid true true true = false := by decide

/-- FINDING: art. 1786 extends these rules to places that let no lodging, such as restaurants, baths and theatres, but
    the limit of art. 1783 is measured only by the price of the lodging for a day, and the time in which a thing counts
    as brought by the time in which the client has the lodging. For a thing taken as brought there, lost without fault
    and without custody, the section makes the keeper liable and does not say up to what amount. -/
theorem no_limit_without_lodging (loss : NatCents) :
    Business.restaurant.hotelRules = some true ∧
    HotelLoss.answer ⟨.inHotel, false, false, false, false, false, .denied, loss, none⟩ = none ∧
    HotelLoss.answer ⟨.inHotel, false, false, false, true, false, .denied, loss, none⟩ = some (.owes loss) :=
  ⟨rfl, rfl, rfl⟩

/-! ## General warehouses -/

/-- What is proved to have caused a loss of the goods. -/
inductive ProvedCause where
  | chance | natureOfGoods | defectOfGoodsOrPacking
  /-- Something else, or nothing. -/
  | notProved
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1787] «I magazzini generali sono responsabili della conservazione delle merci depositate, a meno
    che si provi che la perdita, il calo o l'avaria e' derivata da caso fortuito, dalla natura delle merci ovvero da
    vizi di esse o dell'imballaggio.» Doubt goes against the warehouse. -/
def warehouseLiable (c : ProvedCause) : Bool := c == .notProved

/-- Goods lying in a general warehouse. -/
structure Stored where
  deposited : Date
  /-- Last day agreed; `none`: for an indefinite time. -/
  until_ : Option Date
  withdrawn : Bool
  renewed : Bool
  threatenedByDecay : Bool
  /-- The depositor was told beforehand. -/
  noticeGiven : Bool
  deriving DecidableEq, Repr

/-- Whether the warehouse may sell the goods. [RD:1942:262 art. 1789] «I magazzini generali, previo avviso al
    depositante, possono procedere alla vendita delle merci, quando, al termine del contratto, le merci non sono
    ritirate o non e' rinnovato il deposito, ovvero, trattandosi di deposito a tempo indeterminato, quando e' decorso un
    anno dalla data del deposito, e in ogni caso quando le merci sono minacciate di deperimento.» Reading adopted: the
    goods must be neither withdrawn nor covered by a renewal; by the letters of the first case («o») either would do,
    and goods whose deposit was renewed could be sold. -/
def Stored.maySell (s : Stored) (today : Date) : Bool :=
  s.noticeGiven && !s.withdrawn &&
    (s.threatenedByDecay ||
      match s.until_ with
      | some d => !s.renewed && decide (d < today)
      | none => decide (plainExpiry s.deposited (.years 1) < today))

/-- Not even decay allows a sale without a word to the depositor. -/
theorem no_sale_without_notice (s : Stored) (today : Date) (h : s.noticeGiven = false) : s.maySell today = false := by
  simp [Stored.maySell, h]

/-- What is kept for those entitled after the sale. [RD:1942:262 art. 1789] «Il ricavato della vendita, dedotte le spese
    e quanto altro spetta ai magazzini generali, deve essere tenuto a disposizione degli aventi diritto.» -/
def proceedsForEntitled (proceeds costs due : NatCents) : NatCents := proceeds - (costs + due)

/-- What the receipt must state. -/
inductive ReceiptItem where
  | depositor | place | goods | customsAndInsurance
  /-- Whether the warehouse had the goods valued. -/
  | valuation
  deriving DecidableEq, Repr

/-- The items missing from a receipt, and from the pledge note joined to it. The consequence is not said.
    [RD:1942:262 art. 1790] «La fede di deposito deve indicare: 1) il cognome e il nome o la ditta e il domicilio del
    depositante; 2) il luogo del deposito; 3) la natura e la quantita' delle cose depositate e gli altri estremi atti a
    individuarle; 4) se per la merce sono stati pagati i diritti doganali e se essa e' stata assicurata.»
    [RD:1942:262 art. 1791] «Alla fede di deposito e' unita la nota di pegno, sulla quale sono ripetute le indicazioni
    richieste dall'articolo precedente.» [RDL:1926:2290 art. 13] «tanto sulla fede di deposito, quanto sulla nota di
    pegno, dovra' chiaramente risultare se la merce sia stata periziata a cura dei Magazzini generali» -/
def missingFromReceipt (stated : ReceiptItem → Bool) : List ReceiptItem :=
  [.depositor, .place, .goods, .customsAndInsurance, .valuation].filter (!stated ·)

/-- Whether the titles are issued. [RD:1942:262 art. 1790] «I magazzini generali, a richiesta del depositante, devono
    rilasciare una fede di deposito delle merci depositate.» [RDL:1926:2290 art. 15] Of goods in the rooms let as
    private warehouses: «sulle merci in essi accolte non saranno emesse fedi di deposito e note di pegno». -/
def receiptIssued (requested inPrivateRooms : Bool) : Bool := requested && !inPrivateRooms

/-- Titles in the hands of a person. -/
inductive Holder where
  | both | pledgeNoteOnly | receiptOnly
  deriving DecidableEq, Repr

/-- Amount of the debt that the holder of the receipt alone must deposit to have the goods, or `none` if he has no right
    to them. [RD:1942:262 art. 1793] «Il possessore della fede di deposito unita alla nota di pegno ha diritto alla
    riconsegna delle cose depositate», «Il possessore della sola nota di pegno ha diritto di pegno sulle cose
    depositate. Il possessore della sola fede di deposito non ha diritto alla riconsegna delle cose depositate, se non
    osserva le condizioni indicate dall'art. 1795». [RD:1942:262 art. 1795] «depositando presso i magazzini generali la
    somma dovuta alla scadenza al creditore pignoratizio» -/
def priceOfRelease (h : Holder) (dueAtMaturity : NatCents) : Option NatCents :=
  match h with
  | .both => some 0
  | .receiptOnly => some dueAtMaturity
  | .pledgeNoteOnly => none

/-- Whether a sum is enough to withdraw a part of the goods, by the receipt alone. [RD:1942:262 art. 1795] «quando si
    tratta di merci fungibili, il possessore della sola fede di deposito puo' ritirare anche parte delle merci,
    depositando presso i magazzini generali una somma proporzionale all'ammontare del debito garantito dalla nota di
    pegno e alla quantita' delle merci ritirate.» Quantities in one unit; written without a division, since no rounding
    is named. -/
def partReleased (fungible : Bool) (sum debt withdrawn total : Nat) : Prop :=
  fungible = true ∧ withdrawn ≤ total ∧ debt * withdrawn ≤ sum * total

instance (f : Bool) (s d w t : Nat) : Decidable (partReleased f s d w t) := by unfold partReleased; infer_instance

/-- To withdraw everything by this way costs the whole debt. -/
theorem whole_costs_the_debt (sum debt total : Nat) (h : 0 < total) :
    partReleased true sum debt total total ↔ debt ≤ sum := by
  simp only [partReleased, Nat.le_refl, true_and]
  exact Nat.mul_le_mul_right_iff h

/-- Sums enough for two parts are together enough for both: to withdraw in steps never costs more. -/
theorem parts_add_up (s₁ s₂ d w₁ w₂ t : Nat) (h₁ : partReleased true s₁ d w₁ t) (h₂ : partReleased true s₂ d w₂ t)
    (h : w₁ + w₂ ≤ t) :
    partReleased true (s₁ + s₂) d (w₁ + w₂) t := by
  refine ⟨rfl, h, ?_⟩
  rw [Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add h₁.2.2 h₂.2.2

/-- For how much the goods are bound to the holder of the pledge note. `stated`: credit and interest written in the
    first endorsement. [RD:1942:262 art. 1794] «La prima girata della sola nota di pegno deve indicare l'ammontare del
    credito e degli interessi nonche' la scadenza.», «La girata della nota di pegno che non indica l'ammontare del
    credito vincola, a favore del possessore di buona fede, tutto il valore delle cose depositate.» The
    endorsement must also be copied on the receipt and countersigned; what follows if it is not, is not said. Whoever
    paid what he did not owe has recourse against his direct party and the holder in bad faith: «Rimane tuttavia salva
    al titolare o al terzo possessore della fede di deposito, che abbia pagato una somma non dovuta, l'azione di
    rivalsa». `none`: an amount not stated, and a holder in bad faith. -/
def boundFor (stated : Option NatCents) (goodsValue : NatCents) (goodFaith : Bool) : Option NatCents :=
  match stated with
  | some a => some (min a goodsValue)
  | none => if goodFaith then some goodsValue else none

/-- To leave the amount out never helps the owner of the goods against a holder in good faith. -/
theorem silence_binds_more (a v : NatCents) :
    ∃ x y, boundFor (some a) v true = some x ∧ boundFor none v true = some y ∧ x ≤ y :=
  ⟨_, _, rfl, rfl, Nat.min_le_right a v⟩

/-- A pledge note that was not paid. -/
structure Unpaid where
  maturity : Date
  /-- Day of the protest; `none`: the time for it under the law on bills of exchange went by without one. -/
  protest : Option Date
  /-- Day on which the holder asked for the sale. -/
  saleRequested : Option Date
  /-- The goods were sold. -/
  sold : Bool
  deriving DecidableEq, Repr

/-- Whether the holder may have the goods sold on a day. [RD:1942:262 art. 1796] «Il possessore della nota di pegno, che
    non sia stato soddisfatto alla scadenza e che abbia levato il protesto a norma della legge cambiaria, puo' far
    vendere le cose depositate in conformita' dell'art. 1515, decorsi otto giorni da quello della scadenza.» The
    endorser who paid him of his own will has the same right after the same days: «puo' procedere alla vendita delle
    cose depositate decorsi otto giorni dalla scadenza». -/
def Unpaid.maySell (u : Unpaid) (today : Date) : Bool :=
  u.protest.isSome && decide (plainExpiry u.maturity (.days 8) < today)

/-- Whether the holder has lost the recourse against the endorsers of the note. [RD:1942:262 art. 1797] «decade
    dall'azione di regresso contro i giranti, se alla scadenza non leva il protesto o se, entro quindici giorni dal
    protesto, non fa istanza per la vendita delle cose depositate» -/
def Unpaid.recourseLost (u : Unpaid) (today : Date) : Bool :=
  match u.protest with
  | none => true
  | some p => match u.saleRequested with
    | some r => decide (plainExpiry p (.days 15) < r)
    | none => decide (plainExpiry p (.days 15) < today)

/-- Whether he can sue the endorsers now, apart from the time limits of the law on bills of exchange, which run from the
    day of the sale. [RD:1942:262 art. 1797] «Il possessore della nota di pegno non puo' agire contro il girante, se
    prima non ha proceduto alla vendita del pegno.» -/
def Unpaid.maySueEndorsers (u : Unpaid) (today : Date) : Bool := u.sold && !u.recourseLost today

/-- Last day for the action that he keeps in every case, against the endorsers of the receipt and the debtor. From which
    day it runs is not said: an input. [RD:1942:262 art. 1797] «Egli conserva tuttavia l'azione contro i giranti della
    fede di deposito e contro il debitore. Quest'azione si prescrive in tre anni.» -/
def lastDayAgainstDebtor (runsFrom : Date) : Date := civilExpiry runsFrom (.years 3)

/-- Without a protest nothing is left against the endorsers of the note, not even after a sale. -/
theorem no_protest_no_recourse (u : Unpaid) (today : Date) (h : u.protest = none) :
    u.maySueEndorsers today = false ∧ u.maySell today = false := by
  simp [Unpaid.maySueEndorsers, Unpaid.recourseLost, Unpaid.maySell, h]

/-- The days for a note due on 2 March 2026 and protested on the 4th: the sale from the 11th, its request until the
    19th. -/
theorem days_of_a_note :
    Unpaid.maySell ⟨⟨2026, 3, 2⟩, some ⟨2026, 3, 4⟩, none, false⟩ ⟨2026, 3, 10⟩ = false ∧
    Unpaid.maySell ⟨⟨2026, 3, 2⟩, some ⟨2026, 3, 4⟩, none, false⟩ ⟨2026, 3, 11⟩ = true ∧
    Unpaid.recourseLost ⟨⟨2026, 3, 2⟩, some ⟨2026, 3, 4⟩, none, false⟩ ⟨2026, 3, 19⟩ = false ∧
    Unpaid.recourseLost ⟨⟨2026, 3, 2⟩, some ⟨2026, 3, 4⟩, none, false⟩ ⟨2026, 3, 20⟩ = true := by decide

end ItalianLaw.Civil.Deposit
