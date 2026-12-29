import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Civil.Limitation

/-!
# Carriage of persons and goods

Clauses in contracts of carriage, liability for passengers and for goods with its limit by weight, countermand,
delivery, reservations and complaint, several carriers, and the start of limitation. Text: Civil Code, artt. 1678–1702.

These are the general rules. Carriage by water, air, rail and post follows them only where no special law says
otherwise (art. 1680). The carriage of goods by road for others has special rules on form, price, waiting, payment and
subcontracting: see Business/RoadHaulage.lean. The parts of a logistics contract that move goods fall under these rules
too, see `Works.carriageRulesApply`. The articles ask for no form: the waybill is issued on request (`Request`).

    COVERS RD:1942:262 1678-1702
    LEFT OUT RD:1942:262 1678: definition of the contract
    LEFT OUT RD:1942:262 1679: the order of performance: that of the requests, and of simultaneous ones the longer way first
    LEFT OUT RD:1942:262 1683: what the sender must tell the carrier; he bears the damage if he does not
    LEFT OUT RD:1942:262 1687, 1690: how the carrier redelivers, asks for instructions, deposits or sells the goods
    LEFT OUT RD:1942:262 1691: endorsement of documents to order
    LEFT OUT RD:1942:262 1697: only the costs are used; how the state of the goods is ascertained is procedure
    LEFT OUT RD:1942:262 1700: recourse of the carrier who answered for an act that is not his
    LEFT OUT RD:1942:262 1702: the last carrier collects for the earlier ones
-/

namespace ItalianLaw.Civil.Carriage

open ItalianLaw.Core

/-! ## Public line services -/

/-- The clause that holds in a contract with a concessionaire of a public line service. `concessionAdmitted`: the
    clause is one of the special concessions that the general conditions admit.
    [RD:1942:262 art. 1679] «Salve le speciali concessioni ammesse dalle condizioni generali, qualunque deroga alle
    medesime e' nulla, e alla clausola difforme e' sostituita la norma delle condizioni generali.» -/
def lineClause {α : Type} (concessionAdmitted : Bool) (general agreed : α) : α :=
  if concessionAdmitted then agreed else general

/-- The rule is not one-sided: a clause that is better for the customer gives way as well. -/
theorem better_price_gives_way (general agreed : NatCents) (_ : agreed < general) :
    lineClause false general agreed = general := rfl

/-- Whether the concessionaire must accept a request for carriage.
    [RD:1942:262 art. 1679] «sono obbligati ad accettare le richieste di trasporto che siano compatibili con i mezzi
    ordinari dell'impresa, secondo le condizioni generali» -/
def mustAccept (lineUnderConcession withinOrdinaryMeans onGeneralConditions : Bool) : Bool :=
  lineUnderConcession && withinOrdinaryMeans && onGeneralConditions

/-- Whether a concession granted to one customer is due to another.
    [RD:1942:262 art. 1679] «Se le condizioni generali ammettono speciali concessioni, il vettore e' obbligato ad
    applicarle a parita' di condizioni a chiunque ne faccia richiesta.» -/
def concessionDue (admittedByGeneralConditions sameConditions requested : Bool) : Bool :=
  admittedByGeneralConditions && sameConditions && requested

/-! ## Passengers -/

/-- What a clause limits. -/
inductive PassengerLimit where
  | accidentToPerson
  | thingsCarriedAlong
  | delayOrNonPerformance
  deriving DecidableEq, Repr

/-- Whether a clause that limits the liability of the carrier stands; `none`: the article does not say.
    [RD:1942:262 art. 1681] «Sono nulle le clausole che limitano la responsabilita' del vettore per i sinistri che
    colpiscono il viaggiatore.»
    The sentence names neither the things that the passenger carries along nor delay. Clauses in standard conditions need
    approval besides, `ContractForm.Term.effective`. -/
def passengerLimitStands : PassengerLimit → Option Bool
  | .accidentToPerson => some false
  | .thingsCarriedAlong | .delayOrNonPerformance => none

/-- Whether the carrier answers for an accident to the passenger during the journey, or for loss of or damage to what the
    passenger carries along. `free`: carriage without a price.
    [RD:1942:262 art. 1681] «Salva la responsabilita' per il ritardo e per l'inadempimento nell'esecuzione del
    trasporto, il vettore risponde dei sinistri che colpiscono la persona del viaggiatore durante il viaggio e della
    perdita o dell'avaria delle cose che il viaggiatore porta con se', se non prova di avere adottato tutte le misure
    idonee a evitare il danno.» «Le norme di questo articolo si osservano anche nei contratti di trasporto gratuito.» -/
def liableToPassenger (_free duringJourney provedAllMeasures : Bool) : Bool :=
  duringJourney && !provedAllMeasures

/-- A free ride makes no difference, and without the proof the carrier answers. -/
theorem free_ride_same_liability (a b d : Bool) :
    liableToPassenger a d false = liableToPassenger b d false ∧ liableToPassenger a true false = true := ⟨rfl, rfl⟩

/-! ## Documents -/

inductive Request where
  | byCarrier
  /-- `waybillIssued`: the sender has given the carrier a waybill. -/
  | bySender (waybillIssued : Bool)
  deriving DecidableEq, Repr

inductive Document where
  /-- *Lettera di vettura*, signed by the sender. -/
  | waybill
  /-- Duplicate of the waybill, signed by the carrier. -/
  | duplicate
  /-- *Ricevuta di carico*. -/
  | receipt
  deriving DecidableEq, Repr

/-- The document that must be issued on request. Without a request none is due, and the article attaches no effect on the
    contract to its absence.
    [RD:1942:262 art. 1684] «Su richiesta del vettore, il mittente deve rilasciare una lettera di vettura con la propria
    sottoscrizione», «Su richiesta del mittente, il vettore deve rilasciare un duplicato della lettera di vettura con la
    propria sottoscrizione o, se non gli e' stata rilasciata lettera di vettura, una ricevuta di carico»
    [RD:1942:262 art. 1684] «Salvo contrarie disposizioni di legge, il duplicato della lettera di vettura e la ricevuta di
    carico possono essere rilasciate con la clausola» to order -/
def documentDue : Request → Document
  | .byCarrier => .waybill
  | .bySender true => .duplicate
  | .bySender false => .receipt

/-! ## Who disposes of the goods -/

/-- Facts on the goods under way. -/
structure Shipment where
  /-- The carrier has issued a duplicate of the waybill or a receipt to the sender. -/
  documentIssued : Bool
  /-- The sender shows it so that the new instructions can be noted on it. -/
  documentShown : Bool
  /-- The goods have passed to the disposal of the consignee. -/
  atConsigneesDisposal : Bool
  /-- They have arrived, or the time in which they should have arrived is over. -/
  arrivedOrOverdue : Bool
  /-- The consignee has asked the carrier for them. -/
  consigneeAsked : Bool
  deriving DecidableEq, Repr

/-- Whether the sender can stop the carriage, take the goods back or change the consignee.
    [RD:1942:262 art. 1685] «Qualora dal vettore sia stato rilasciato al mittente un duplicato della lettera di vettura
    o una ricevuta di carico, il mittente non puo' disporre delle cose consegnate per il trasporto, se non esibisce al
    vettore il duplicato o la ricevuta», «Il mittente non puo' disporre delle cose trasportate dal momento in cui esse
    sono passate a disposizione del destinatario.»
    He does so at his cost: [RD:1942:262 art. 1685] «salvo l'obbligo di rimborsare le spese e di risarcire i danni
    derivanti dal contrordine». -/
def Shipment.senderDisposes (s : Shipment) : Bool :=
  !s.atConsigneesDisposal && (!s.documentIssued || s.documentShown)

/-- Whether the rights against the carrier belong to the consignee.
    [RD:1942:262 art. 1689] «spettano al destinatario dal momento in cui, arrivate le cose a destinazione o scaduto il
    termine in cui sarebbero dovute arrivare, il destinatario ne richiede la riconsegna al vettore» -/
def Shipment.consigneeHoldsRights (s : Shipment) : Bool := s.arrivedOrOverdue && s.consigneeAsked

/-- The two articles use different events. If the goods are late and the consignee asks for them, he holds the rights
    from the contract while the words of art. 1685 still let the sender dispose of the goods. The text does not say who
    goes first. -/
theorem overlap_when_late (s : Shipment) (hl : s.arrivedOrOverdue = true) (ha : s.consigneeAsked = true)
    (hd : s.atConsigneesDisposal = false) (hi : s.documentIssued = false) :
    s.senderDisposes = true ∧ s.consigneeHoldsRights = true := by
  simp [Shipment.senderDisposes, Shipment.consigneeHoldsRights, hl, ha, hd, hi]

/-- What the consignee must have done before he can use his rights: pay what is not disputed, and deposit the rest.
    [RD:1942:262 art. 1689] «se non verso pagamento al vettore dei crediti derivanti dal trasporto e degli assegni da cui
    le cose trasportate sono gravate. Nel caso in cui l'ammontare delle somme dovute sia controverso, il destinatario deve
    depositare la differenza contestata presso un istituto di credito.» -/
def consigneeMayAct (claimed admitted paid deposited : NatCents) : Bool :=
  decide (min claimed admitted ≤ paid) && decide (claimed ≤ paid + deposited)

/-- Paying only what he admits is not enough while the rest is disputed. -/
theorem admitted_part_is_not_enough (claimed admitted : NatCents) (h : admitted < claimed) :
    consigneeMayAct claimed admitted admitted 0 = false ∧
    consigneeMayAct claimed admitted admitted (claimed - admitted) = true := by
  simp only [consigneeMayAct, Bool.and_eq_false_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not]
  dsimp only [NatCents] at *
  omega

/-- What the sender can be asked for after redelivery, if the carrier did not collect his charges, nor the sums to be
    collected for the sender, nor the deposit: what the carrier owes the sender, and whether he still has his own claim
    against him.
    [RD:1942:262 art. 1692] «senza riscuotere i propri crediti o gli assegni da cui e' gravata la cosa, o senza esigere il
    deposito della somma controversa, e' responsabile verso il mittente dell'importo degli assegni dovuti al medesimo e non
    puo' rivolgersi a quest'ultimo per il pagamento dei propri crediti, salva l'azione verso il destinatario» -/
def afterUnpaidRedelivery (collected : Bool) (sumsForSender charges : NatCents) : NatCents × NatCents :=
  if collected then (0, charges) else (sumsForSender, 0)

/-! ## Time and price -/

/-- Time for delivery when several partial terms are given.
    [RD:1942:262 art. 1688] «Il termine di resa, quando sono indicati piu' termini parziali, e' determinato dalla somma di
    questi.» -/
def deliveryTerm (partialTerms : List Nat) : Nat := partialTerms.sum

/-- So a delay on one stretch that is made up on the next is no delay. -/
theorem delay_made_up (a b late : Nat) (h : late ≤ b) : (a + late) + (b - late) = deliveryTerm [a, b] := by
  simp [deliveryTerm]; omega

/-- Price due for a carriage that was begun and then hindered or delayed beyond measure by a cause that is not the
    carrier's; the costs are refunded besides.
    [RD:1942:262 art. 1686] «per causa non imputabile al vettore», «Il vettore ha diritto al rimborso delle spese. Se il
    trasporto e' stato iniziato, egli ha diritto anche al pagamento del prezzo in proporzione del percorso compiuto, salvo
    che l'interruzione del trasporto sia dovuta alla perdita totale delle cose derivante da caso fortuito.»
    Rounded down to the cent. -/
def priceAfterInterruption (price travelled route : Nat) (totalLossByChance : Bool) : NatCents :=
  if totalLossByChance then 0 else price * travelled / route

theorem interrupted_price_bound (price travelled route : Nat) (b : Bool) (h : travelled ≤ route) :
    priceAfterInterruption price travelled route b ≤ price := by
  unfold priceAfterInterruption
  split
  · exact Nat.zero_le _
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm route]; exact Nat.mul_le_mul_left _ h)

/-! ## Loss of and damage to goods -/

/-- What caused the loss or the damage. -/
inductive Cause where
  | chance
  | natureOrDefectOfGoods
  | defectOfPackaging
  | actOfSender
  | actOfConsignee
  | other
  | unknown
  deriving DecidableEq, Repr

/-- Whether the carrier answers for goods lost or damaged between receipt and redelivery; `proved`: he proves the cause.
    [RD:1942:262 art. 1693] «dal momento in cui le riceve a quello in cui le riconsegna al destinatario, se non prova che
    la perdita o l'avaria e' derivata da caso fortuito, dalla natura o dai vizi delle cose stesse o del loro imballaggio,
    o dal fatto del mittente o da quello del destinatario»
    If he took the goods without reservations: [RD:1942:262 art. 1693] «si presume che le cose stesse non presentino vizi
    apparenti d'imballaggio». -/
def liableForGoods (cause : Cause) (proved : Bool) : Bool :=
  match cause with
  | .other | .unknown => true
  | _ => !proved

/-- The risk of an unknown cause is the carrier's. -/
theorem unknown_cause (proved : Bool) : liableForGoods .unknown proved = true := rfl

/-- Whether a clause that presumes chance for certain events is valid. `normallyByChance`: in view of the means and the
    conditions of the carriage such events normally depend on chance. For other events the article says nothing.
    [RD:1942:262 art. 1694] «Sono valide le clausole che stabiliscono presunzioni di caso fortuito per eventi che
    normalmente, in relazione ai mezzi e alle condizioni del trasporto, dipendono da caso fortuito.» -/
def chanceClauseStands (normallyByChance : Finding) : Option Bool :=
  if normallyByChance.isEstablished then some true else none

/-- One package: weight or measure lost, and the natural loss for goods of this kind. -/
structure Package where
  loss : Nat
  natural : Nat
  deriving DecidableEq, Repr

/-- Loss for which the carrier answers. `rebutted`: the sender or the consignee proves that the loss does not come from
    the nature of the goods or could not reach that measure in the circumstances.
    [RD:1942:262 art. 1695] «il vettore risponde solo delle diminuzioni che oltrepassano il calo naturale, a meno che il
    mittente o il destinatario provi che la diminuzione non e' avvenuta in conseguenza della natura delle cose o che per le
    circostanze del caso non poteva giungere alla misura accertata. Si deve tener conto del calo separatamente per ogni
    collo.» -/
def countedLoss (rebutted : Bool) (ps : List Package) : Nat :=
  (ps.map fun p => if rebutted then p.loss else p.loss - p.natural).sum

/-- Counting each package apart is never worse for the customer than setting the whole natural loss off against the
    whole loss: a package that lost little does not lend its margin to another. -/
theorem separate_count_helps_customer (ps : List Package) :
    (ps.map (·.loss)).sum - (ps.map (·.natural)).sum ≤ countedLoss false ps := by
  induction ps with
  | nil => simp [countedLoss]
  | cons p ps ih =>
      simp only [countedLoss, List.map_cons, List.sum_cons, Bool.false_eq_true, ite_false] at *
      omega

/-! ## The limit by weight -/

/-- What decides the limit. The amounts of the conventions and special laws are not in the article: they are inputs in
    cents for each kilogram. -/
inductive Route where
  | nationalLand
  /-- Art. 23(3) of the convention of Geneva of 19 May 1956 (CMR). -/
  | internationalLand (conventionPerKg : NatCents)
  /-- By air, sea, river or rail. -/
  | otherMeans (applicablePerKg : NatCents)
  /-- By means of different kinds, and it cannot be told in which stage the damage happened. -/
  | mixedUnlocated (international : Bool)
  deriving DecidableEq, Repr

/-- Greatest compensation in cents for each kilogram of gross weight lost or damaged.
    [RD:1942:262 art. 1696] «non puo' essere superiore a 1 euro per ogni chilogrammo di peso lordo della merce perduta o
    avariata nei trasporti nazionali terrestri e all'importo di cui all'articolo 23, paragrafo 3, della Convenzione»,
    «ovvero ai limiti previsti dalle convenzioni internazionali o dalle leggi nazionali applicabili per i trasporti aerei,
    marittimi, fluviali e ferroviari»
    [RD:1942:262 art. 1696] «per il tramite di piu' mezzi vettoriali di natura diversa e non sia possibile distinguere in
    quale fase del trasporto si sia verificato il danno», «superiore a 1 euro per ogni chilogrammo di peso lordo della merce
    perduta o avariata nei trasporti nazionali e a 3 euro per ogni chilogrammo di peso lordo della merce perduta o avariata
    nei trasporti internazionali»
    Assumed: the limit of the other means is one for each kilogram too, and the conditions for it are met:
    [RD:1942:262 art. 1696] «sempre che ricorrano i presupposti ivi previsti per il sorgere della responsabilita' del
    vettore». -/
def Route.perKg : Route → NatCents
  | .nationalLand => euros 1
  | .internationalLand c => c
  | .otherMeans c => c
  | .mixedUnlocated international => if international then euros 3 else euros 1

/-- The limit that holds when the contract names one. `specialLawAllows`: a special law or a convention admits the
    departure in favour of the carrier, and its manner was followed.
    [RD:1942:262 art. 1696] «Le disposizioni dei commi primo, secondo e terzo non sono derogabili a favore del vettore se
    non nei casi e con le modalita' previsti dalle leggi speciali e dalle convenzioni internazionali applicabili.»
    A higher limit is a departure in favour of the customer, which these words do not bar. -/
def Route.limitUnder (r : Route) (specialLawAllows : Bool) (agreedPerKg : Option NatCents) : NatCents :=
  match agreedPerKg with
  | none => r.perKg
  | some a => if specialLawAllows then a else max r.perKg a

/-- Compensation for goods lost or damaged. `damage` is measured by the current price; `fault`: the greatest degree of
    fault that is proved of the carrier, his staff or anyone he used for the carriage in the exercise of their functions.
    [RD:1942:262 art. 1696] «si calcola secondo il prezzo corrente delle cose trasportate nel luogo e nel tempo della
    riconsegna», «Il vettore non puo' avvalersi della limitazione della responsabilita' prevista a suo favore dal presente
    articolo ove sia fornita la prova che la perdita o l'avaria della merce sono stati determinati da dolo o colpa grave del
    vettore o dei suoi dipendenti e preposti, ovvero di ogni altro soggetto di cui egli si sia avvalso»
    Whole kilograms: the article does not say how a fraction counts. -/
def compensation (r : Route) (specialLawAllows : Bool) (agreedPerKg : Option NatCents) (fault : Fault)
    (damage : NatCents) (grossKg : Nat) : NatCents :=
  if fault.atLeastGross then damage else min damage (r.limitUnder specialLawAllows agreedPerKg * grossKg)

/-- A clause that lowers the limit does nothing, unless a special law lets it. -/
theorem lower_limit_has_no_effect (r : Route) (a : NatCents) (f : Fault) (d : NatCents) (kg : Nat) (h : a ≤ r.perKg) :
    compensation r false (some a) f d kg = compensation r false none f d kg := by
  simp only [compensation, Route.limitUnder, Bool.false_eq_true, ite_false, Nat.max_eq_left h]

/-- By land within the country the limit bites exactly when the goods are worth more than one euro for each kilogram. -/
theorem limit_bites_iff (d : NatCents) (kg : Nat) (f : Fault) (hf : f.atLeastGross = false) :
    compensation .nationalLand false none f d kg < d ↔ 100 * kg < d := by
  simp only [compensation, hf, Route.limitUnder, Route.perKg, euros, Bool.false_eq_true, ite_false]
  dsimp only [NatCents] at *
  omega

/-- Ten kilograms worth 5000 euros: ten euros if the fault is slight, all of it if it is gross. -/
theorem electronics_example :
    compensation .nationalLand false none .slight (euros 5000) 10 = euros 10 ∧
    compensation .nationalLand false none .gross (euros 5000) 10 = euros 5000 := by decide

/-- Who pays for an inspection of the goods before redelivery: true for the carrier.
    [RD:1942:262 art. 1697] «Il destinatario ha diritto di fare accertare a sue spese, prima della riconsegna, l'identita'
    e lo stato delle cose trasportate. Se la perdita o l'avaria esiste, il vettore deve rimborsargli le spese.» -/
def carrierBearsInspection (lossOrDamageFound : Bool) : Bool := lossOrDamageFound

/-! ## Taking the goods without reservations -/

/-- What was not recognizable at redelivery. -/
inductive Hidden where
  | nothing
  | partialLoss
  | damage
  deriving DecidableEq, Repr

structure Receipt where
  received : Date
  reservations : Bool
  /-- What was due to the carrier was paid. -/
  paid : Bool
  fault : Fault
  hidden : Hidden
  /-- Day of the complaint, and whether it was made as soon as the damage was known. -/
  complaint : Option Date
  promptly : Bool
  deriving DecidableEq, Repr

/-- Last day for the complaint of damage that could not be recognized.
    [RD:1942:262 art. 1698] «non oltre otto giorni dopo il ricevimento» -/
def complaintBy (received : Date) : Date := plainExpiry received (.days 8)

def Receipt.complainedInTime (r : Receipt) : Bool :=
  match r.complaint with
  | some d => r.promptly && decide (d ≤ complaintBy r.received)
  | none => false

/-- Whether the claims from the contract survive the receipt of the goods; `none` if the text does not decide.
    [RD:1942:262 art. 1698] «Il ricevimento senza riserve delle cose trasportate col pagamento di quanto e' dovuto al
    vettore estingue le azioni derivanti dal contratto, tranne il caso di dolo o colpa grave del vettore. Sono salve le
    azioni per perdita parziale o per avaria non riconoscibili al momento della riconsegna, purche' in quest'ultimo caso il
    danno sia denunziato appena conosciuto e non oltre otto giorni dopo il ricevimento.»
    "The last case" can be the damage alone, or both cases that could not be recognized: for a partial loss without timely
    complaint the answer is `none`. -/
def Receipt.claimsSurvive (r : Receipt) : Option Bool :=
  if r.reservations || !r.paid || r.fault.atLeastGross then some true
  else match r.hidden with
    | .nothing => some false
    | .damage => some r.complainedInTime
    | .partialLoss => if r.complainedInTime then some true else none

/-- Receipt alone does not end the claims: it takes payment too. -/
theorem unpaid_keeps_claims (r : Receipt) (h : r.paid = false) : r.claimsSurvive = some true := by
  simp [Receipt.claimsSurvive, h]

/-- The eighth day is in time, the ninth is not, and from gross fault on there is no time limit. -/
theorem eight_days_example (d : Fault) (hd : d.atLeastGross = true) :
    (Receipt.mk ⟨2026, 3, 2⟩ false true .slight .damage (some ⟨2026, 3, 10⟩) true).claimsSurvive = some true ∧
    (Receipt.mk ⟨2026, 3, 2⟩ false true .slight .damage (some ⟨2026, 3, 11⟩) true).claimsSurvive = some false ∧
    (Receipt.mk ⟨2026, 3, 2⟩ false true d .damage none false).claimsSurvive = some true := by
  refine ⟨by decide, by decide, ?_⟩
  simp [Receipt.claimsSurvive, hd]

/-! ## Several carriers -/

/-- Whether a carrier who undertakes to send the goods on beyond his own lines is presumed to be only a forwarding agent
    there.
    [RD:1942:262 art. 1699] «per mezzo di vettori successivi, senza farsi rilasciare dal mittente una lettera di vettura
    diretta fino al luogo di destinazione, si presume che egli assuma, per il trasporto oltre le proprie linee, gli obblighi
    di uno spedizioniere» -/
def presumedForwarderBeyondOwnLines (throughWaybill : Bool) : Bool := !throughWaybill

/-- What several successive carriers under one contract undertook to carry. -/
inductive Load where
  | persons
  | goods
  deriving DecidableEq, Repr

/-- Whether a carrier can be sued for a harmful event on the stretch of another.
    [RD:1942:262 art. 1682] «Nei trasporti cumulativi ciascun vettore risponde nell'ambito del proprio percorso.»
    [RD:1942:262 art. 1700] «i vettori rispondono in solido per l'esecuzione del contratto dal luogo originario di
    partenza fino al luogo di destinazione»
    Art. 1682 stands among the rules on persons and art. 1700 among those on things. For persons the damage by delay or
    interruption is measured on more than the stretch: [RD:1942:262 art. 1682] «si determina in ragione dell'intero
    percorso». -/
def answersForOthersStretch : Load → Bool
  | .persons => false
  | .goods => true

/-- Share of `damage` that a carrier of goods bears in the end. `located`: whether the event happened on his stretch, if
    that is known. `counted`: length of the stretches of all carriers who did not prove that the damage did not happen on
    theirs; rounded down to the cent.
    [RD:1942:262 art. 1700] «Se risulta che il fatto dannoso e' avvenuto nel percorso di uno dei vettori, questi e' tenuto
    al risarcimento integrale; in caso contrario, al risarcimento sono tenuti tutti i vettori in parti proporzionali ai
    percorsi, esclusi quei vettori che provino che il danno non e' avvenuto nel proprio percorso.» -/
def finalShare (damage : NatCents) (located : Option Bool) (provedElsewhere : Bool) (own counted : Nat) : NatCents :=
  match located with
  | some here => if here then damage else 0
  | none => if provedElsewhere then 0 else damage * own / counted

/-- Each carrier's proof makes the share of the others larger or leaves it. -/
theorem proof_of_one_burdens_others (damage own c₁ c₂ : Nat) (h : c₂ ≤ c₁) (hp : 0 < c₂) :
    finalShare damage none false own c₁ ≤ finalShare damage none false own c₂ := by
  simp only [finalShare, Bool.false_eq_true, ite_false]
  exact Nat.div_le_div_left h hp

/-- State in which a successive carrier is presumed to have received the goods: true for good and as in the waybill.
    [RD:1942:262 art. 1701] «In mancanza di dichiarazione, si presume che le abbiano ricevute in buono stato e conformi
    alla lettera di vettura.» -/
def presumedReceivedSound (stateDeclared : Bool) : Bool := !stateDeclared

/-! ## Limitation -/

/-- What the time runs from. -/
inductive Start where
  | arrivalOfPerson (d : Date)
  | accident (d : Date)
  /-- Day on which the goods were or should have been redelivered. -/
  | redelivery (d : Date)
  /-- Rights against a concessionaire of a public line service: day of the request for carriage. -/
  | lineServiceRequest (d : Date)
  deriving DecidableEq, Repr

/-- Last day of the limitation, for rights from the contract; `outsideEurope`: the carriage starts or ends there.
    [RD:1942:262 art. 2951] «Il termine decorre dall'arrivo a destinazione della persona o, in caso di sinistro, dal giorno
    di questo, ovvero dal giorno in cui e' avvenuta o sarebbe dovuta avvenire la riconsegna della cosa al luogo di
    destinazione. Si prescrivono parimenti in un anno dalla richiesta del trasporto i diritti verso gli esercenti pubblici
    servizi di linea indicati dall'art. 1679.»
    For the line services the sentence gives one year and does not repeat the eighteen months. The periods are those of
    `Limitation.Right.months`. -/
def claimBarredAfter (s : Start) (outsideEurope : Bool) : Date :=
  match s with
  | .arrivalOfPerson d | .accident d | .redelivery d => (Limitation.Right.carriage outsideEurope).expiry d
  | .lineServiceRequest d => (Limitation.Right.carriage false).expiry d

/-- Goods due in Milan on 10 March 2026: from Turin the claim ends on 10 March 2027, from New York on 10 September. -/
theorem limitation_example :
    claimBarredAfter (.redelivery ⟨2026, 3, 10⟩) false = ⟨2027, 3, 10⟩ ∧
    claimBarredAfter (.redelivery ⟨2026, 3, 10⟩) true = ⟨2027, 9, 10⟩ := by decide

/-! ## Reach -/

/-- Whether these rules apply to a carriage by water, air, rail or post. The Code of Navigation and the special laws are
    not modelled.
    [RD:1942:262 art. 1680] «in quanto non siano derogate dal codice della navigazione e dalle leggi speciali» -/
def generalRulesApply (specialRuleDeparts : Bool) : Bool := !specialRuleDeparts

end ItalianLaw.Civil.Carriage
