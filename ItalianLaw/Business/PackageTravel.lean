import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Package travel

What a package is; the information that binds the organizer; transfer to another traveller; rise and fall of the price;
changes; withdrawal of either party and its cost; remedies for services not performed as agreed; the clause that limits
compensation; time limits; clauses against the traveller. *Codice del turismo* (annex 1 to D.Lgs. 79/2011), artt. 32–53.

Special law for contracts that `Consumers.lean` treats by its general rules. `Consumers.Excluded.packageTravel` takes them
out of the rules on distance and off-premises contracts. For unfair terms the order is [DLGS:2011:79 art. 32] «Per quanto non
previsto dal presente Capo, si applicano le disposizioni del codice del consumo»: a limit of compensation is judged by
`limitStands` below and not by letters a and b of `Consumers.Listed` (there `Term.permittedBySpecialLaw`, with no answer).

    COVERS DLGS:2011:79 32-53
    LEFT OUT DLGS:2011:79 33: definitions other than that of package, and of service linked to another
    LEFT OUT DLGS:2011:79 34, 37: list of the information and burden of its proof; its effects on the contract are in art. 35
    LEFT OUT DLGS:2011:79 36: contents of the contract and documents before departure; only the copy is modelled
    LEFT OUT DLGS:2011:79 41: the notes on journeys prevented by the epidemic of 2020, which had refunds of their own
    LEFT OUT DLGS:2011:79 47, 48: insurance and guarantees against insolvency, which others than the parties give
    LEFT OUT DLGS:2011:79 51-quinquies: recourse of organizer and seller against those who caused the damage
    LEFT OUT DLGS:2011:79 51-septies, 51-octies, 51-novies: fines, and the authorities that impose them
    LEFT OUT DLGS:2011:79 52: rewrites art. 27 of L. 392/1978, which is in Civil/Leases.lean
    LEFT OUT DLGS:2011:79 53: sends lets for tourism only to the rules of the Civil Code on leases, in Civil/Leases.lean
-/

namespace ItalianLaw.Business.PackageTravel

open ItalianLaw.Core

/-! ## What the rules apply to -/

/-- Services bought for the same journey or holiday. -/
structure Combination where
  transport : Bool
  /-- Lodging that is not part of the transport, not for residence nor for long language courses. -/
  lodging : Bool
  vehicleHire : Bool
  /-- Any other tourist service that is not part of the first three, and is not financial or insurance. -/
  other : Bool
  /-- One trader combined them before a single contract for all was made. -/
  singleContract : Bool
  /-- Separate contracts, but in one of the ways of number 2: one point of sale before the traveller agrees to pay; a flat or
      total price; the name package; a choice after the contract; linked online booking within 24 hours. -/
  linkedContracts : Bool
  /-- Share of the other services in the value of the whole. -/
  otherShare : BasisPoints
  /-- The other services are advertised as, or are otherwise, an essential element. -/
  otherEssential : Bool
  /-- The other services were chosen and bought only after the first three had begun. -/
  otherAfterStart : Bool

def Combination.mainKinds (c : Combination) : Nat := c.transport.toNat + c.lodging.toNat + c.vehicleHire.toNat

/-- Whether other services added to one of the main ones are too little to make a package.
    [DLGS:2011:79 art. 33] «Non e' un pacchetto turistico una combinazione di servizi turistici in cui sono presenti uno dei
    tipi di servizi turistici di cui al comma 1, lettera a), numeri 1), 2) o 3), combinati con uno o piu' dei servizi turistici
    di cui al comma 1, lettera a), numero 4), se tali ultimi servizi non rappresentano una parte pari o superiore al 25 per
    cento del valore della combinazione e non sono pubblicizzati, ne' rappresentano altrimenti un elemento essenziale della
    combinazione, oppure sono selezionati e acquistati solo dopo l'inizio dell'esecuzione di un servizio turistico» -/
def Combination.accessoryOnly (c : Combination) : Bool :=
  c.mainKinds == 1 && c.other && ((decide (c.otherShare < 2500) && !c.otherEssential) || c.otherAfterStart)

/-- Whether the combination is a package.
    [DLGS:2011:79 art. 33] «la combinazione di almeno due tipi diversi di servizi turistici ai fini dello stesso viaggio o della
    stessa vacanza, se si verifica almeno una delle seguenti condizioni»: combined by one trader «prima che sia concluso un
    contratto unico per tutti i servizi», or, «anche se conclusi con contratti distinti con singoli fornitori», in one of the
    ways of number 2, among them «offerti, venduti o fatturati a un prezzo forfettario o globale». Reading adopted: all services
    of number 4) are one type; the other reading is that two different ones among them suffice. -/
def Combination.isPackage (c : Combination) : Bool :=
  decide (2 ≤ c.mainKinds + c.other.toNat) && (c.singleContract || c.linkedContracts) && !c.accessoryOnly

/-- A quarter of the value is enough: a hotel with a tour worth 25 % of the whole is a package, with one worth less it is not
    unless the tour is essential. -/
theorem quarter_of_the_value (share : BasisPoints) :
    Combination.isPackage ⟨false, true, false, true, true, false, share, false, false⟩ = true ↔ 2500 ≤ share := by
  simp [Combination.isPackage, Combination.accessoryOnly, Combination.mainKinds]

/-- Two of the main services make a package whatever else is added and whatever it is worth. -/
theorem two_main_services (c : Combination) (h : 2 ≤ c.mainKinds) (k : c.singleContract = true) : c.isPackage = true := by
  have : (c.mainKinds == 1) = false := by simp; omega
  simp only [Combination.isPackage, Combination.accessoryOnly, this, k]
  simp; omega

/-- Whether the chapter applies to a package or to linked services.
    [DLGS:2011:79 art. 32] «Le disposizioni del presente Capo non si applicano a: a) pacchetti e servizi turistici collegati la
    cui durata sia inferiore alle 24 ore, salvo che sia incluso un pernottamento», those of associations «laddove agiscano
    occasionalmente, comunque non piu' di due volte l'anno, senza fini di lucro e soltanto a un gruppo limitato di viaggiatori,
    senza offerta al pubblico», and those bought «nell'ambito di un accordo generale per l'organizzazione di viaggi di natura
    professionale» are left out. -/
def chapterApplies (hours : Nat) (overnight occasionalNonProfit businessTravelAgreement : Bool) : Bool :=
  (decide (24 ≤ hours) || overnight) && !occasionalNonProfit && !businessTravelAgreement

/-- Whether artt. 38 and 41 and the rules on performance (section IV) hold for services that are only linked, not a package.
    [DLGS:2011:79 art. 49] «Qualora il professionista che agevola servizi turistici collegati non abbia rispettato gli obblighi
    di cui ai commi 1 e 2, si applicano i diritti e gli obblighi previsti dagli articoli 38 e 41 e dalla sezione IV»: the duties
    are the protection against insolvency and the statement that the rights for packages are missing. -/
def packageRightsForLinked (protectedAgainstInsolvency toldNoPackageRights : Bool) : Bool :=
  !(protectedAgainstInsolvency && toldNoPackageRights)

/-! ## Conclusion and contents -/

inductive Medium where
  | paper
  | otherDurable
  | none
  deriving DecidableEq, Repr

/-- Whether the traveller got the copy or confirmation that is due. The article prescribes no written form and names no effect
    of a missing copy on the validity of the contract.
    [DLGS:2011:79 art. 36] «I contratti di pacchetto turistico sono formulati in un linguaggio semplice e chiaro e, ove in forma
    scritta, leggibile.» «una copia o una conferma del contratto su un supporto durevole» «Il viaggiatore ha diritto a una copia
    cartacea qualora il contratto di pacchetto turistico sia stato stipulato alla contemporanea presenza fisica delle parti.»
    For contracts negotiated off premises it is given «su carta o, se il viaggiatore acconsente, su un altro supporto durevole».
    Reading adopted: a contract off premises made in the presence of both parties follows the special paragraph. -/
def copyGiven (offPremises bothPresent travellerAgrees : Bool) : Medium → Bool
  | .paper => true
  | .otherDurable => if offPremises then travellerAgrees else !bothPresent
  | .none => false

/-- Whether a departure from the information given before the contract binds the traveller.
    [DLGS:2011:79 art. 35] «Le informazioni fornite al viaggiatore ai sensi dell'articolo 34, comma 1, lettere a), c), d), e) e
    g), formano parte integrante del contratto di pacchetto turistico e non possono essere modificate salvo accordo esplicito
    delle parti contraenti.» The letters: main features, total price, payment, least number of persons, right to withdraw. -/
def departureBinds (amongTheseLetters expressAgreement : Bool) : Bool := !amongTheseLetters || expressAgreement

/-- Taxes, duties and other extra costs that the traveller owes.
    [DLGS:2011:79 art. 35] «Se l'organizzatore e il venditore non hanno ottemperato agli obblighi in materia di informazione
    sulle imposte, sui diritti o su altri costi aggiuntivi di cui all'articolo 34, comma 1, lettera c), prima della conclusione
    del contratto di pacchetto turistico, il viaggiatore non e' tenuto al pagamento di tali costi» -/
def extraCostsOwed (toldBefore : Bool) (costs : NatCents) : NatCents := if toldBefore then costs else 0

/-- Whether the seller is treated as the organizer; `none` if only one of the form and the details of the organizer is missing:
    the text joins the two by *e* and does not say whether one omission is enough.
    [DLGS:2011:79 art. 51-bis] «Il venditore e' considerato come organizzatore se, in relazione ad un contratto di pacchetto
    turistico, omette di fornire al viaggiatore, a norma dell'articolo 34, il pertinente modulo informativo standard», «e le
    informazioni relative alla denominazione commerciale», «ovvero omette di informare il viaggiatore che egli agisce in
    qualita' di venditore.» -/
def sellerCountsAsOrganizer (gaveForm gaveDetails saidHeIsSeller : Bool) : Option Bool :=
  if !saidHeIsSeller || (!gaveForm && !gaveDetails) then some true
  else if gaveForm && gaveDetails then some false else none

/-- Whether the seller has the duties of the organizer on performance and insolvency.
    [DLGS:2011:79 art. 51-ter] «Se l'organizzatore e' stabilito al di fuori dello Spazio economico europeo, il venditore
    stabilito in uno Stato membro e' soggetto agli obblighi previsti per gli organizzatori alle Sezioni IV e V, salvo che
    fornisca la prova che l'organizzatore si conforma alle norme contenute in tali Sezioni.» -/
def sellerBearsOrganizerDuties (organizerOutsideArea sellerInUnion provesCompliance : Bool) : Bool :=
  organizerOutsideArea && sellerInUnion && !provesCompliance

/-! ## Transfer to another traveller -/

/-- Whether the traveller may hand the contract on.
    [DLGS:2011:79 art. 38] «previo preavviso dato all'organizzatore su un supporto durevole entro e non oltre sette giorni prima
    dell'inizio del pacchetto, puo' cedere il contratto di pacchetto turistico a una persona che soddisfa tutte le condizioni
    per la fruizione del servizio» -/
def mayTransfer (notice start : Date) (durableMedium qualified : Bool) : Bool :=
  decide (notice.addDays 7 ≤ start) && durableMedium && qualified

/-- Cost of the transfer that can be asked, unless a court finds it unreasonable. Both travellers answer for it and for the rest of the price: [DLGS:2011:79 art. 38]
    «sono solidalmente responsabili per il pagamento del saldo del prezzo». The costs [DLGS:2011:79 art. 38] «non possono essere
    irragionevoli e non eccedono le spese realmente sostenute dall'organizzatore in conseguenza della cessione» -/
def transferCost (asked reallySpent : NatCents) : NatCents := min asked reallySpent

/-! ## Rise and fall of the price -/

/-- What the contract says about a revision of the price. -/
structure RevisionClause where
  allowsRise : Bool
  statesRightToReduction : Bool
  statesMethod : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2011:79 art. 39] «i prezzi possono essere aumentati soltanto se il contratto lo prevede espressamente e precisa che il
    viaggiatore ha diritto a una riduzione del prezzo, nonche' le modalita' di calcolo della revisione del prezzo» -/
def RevisionClause.complete (c : RevisionClause) : Bool := c.allowsRise && c.statesRightToReduction && c.statesMethod

inductive RiseCause where
  /-- Transport, by the cost of fuel or other energy. -/
  | fuel
  /-- Taxes or duties set by third persons not directly involved in the performance. -/
  | taxes
  | exchangeRate
  | anythingElse
  deriving DecidableEq, Repr

/-- Whether the organizer may raise the price. `explained`: a clear notice on a durable medium with the reason and the
    calculation.
    [DLGS:2011:79 art. 39] «Gli aumenti di prezzo sono possibili esclusivamente in conseguenza di modifiche riguardanti: a) il
    prezzo del trasporto di passeggeri in funzione del costo del carburante o di altre fonti di energia; b) il livello di tasse
    o diritti», «c) i tassi di cambio pertinenti al pacchetto»
    [DLGS:2011:79 art. 39] «Un aumento di prezzo, indipendentemente dalla sua entita', e' possibile solo previa comunicazione
    chiara e precisa su supporto durevole», «unitamente alla giustificazione di tale aumento e alle modalita' di calcolo, almeno
    venti giorni prima dell'inizio del pacchetto» -/
def riseAllowed (c : RevisionClause) (cause : RiseCause) (explained : Bool) (notice start : Date) : Bool :=
  c.complete && cause != .anythingElse && explained && decide (notice.addDays 20 ≤ start)

/-- A clause that keeps the falls for the organizer cannot carry a rise either. -/
theorem one_sided_clause_useless (method : Bool) (cause : RiseCause) (e : Bool) (n s : Date) :
    riseAllowed ⟨true, false, method⟩ cause e n s = false := by simp [riseAllowed, RevisionClause.complete]

/-- Whether the traveller may refuse an allowed rise and withdraw at no cost.
    [DLGS:2011:79 art. 39] «Se l'aumento di prezzo di cui al presente articolo eccede l'8 per cento del prezzo complessivo del
    pacchetto, si applica l'articolo 40, commi 2, 3, 4 e 5.»
    [DLGS:2011:79 art. 40] «oppure propone di aumentare il prezzo del pacchetto di oltre l'8 per cento ai sensi dell'articolo
    39, comma 3, il viaggiatore, entro un periodo ragionevole specificato dall'organizzatore, puo' accettare la modifica
    proposta oppure recedere dal contratto senza corrispondere spese di recesso» -/
def mayLeaveForRise (price rise : NatCents) : Bool := decide (8 * price < 100 * rise)

/-- At exactly eight per cent the traveller still has to pay or to bear the cost of withdrawal. -/
theorem eight_per_cent (hundreds : Nat) :
    mayLeaveForRise (100 * hundreds) (8 * hundreds) = false ∧ mayLeaveForRise (100 * hundreds) (8 * hundreds + 1) = true := by
  simp only [mayLeaveForRise, NatCents, decide_eq_false_iff_not, decide_eq_true_eq]; omega

/-- Reduction owed when the same costs fall between contract and departure. `adminCosts`: real ones, proved if the traveller
    asks. `none`: the contract allows rises but its clause is incomplete; the words do not say whether the right to a reduction
    then exists. Without any clause this article gives no reduction.
    [DLGS:2011:79 art. 39] «In tal caso, il viaggiatore ha diritto ad una riduzione del prezzo corrispondente alla diminuzione
    dei costi di cui al comma 2, lettere a), b) e c), che si verifichi dopo la conclusione del contratto e prima dell'inizio del
    pacchetto.»
    [DLGS:2011:79 art. 39] «l'organizzatore ha diritto a detrarre le spese amministrative e di gestione delle pratiche effettive
    dal rimborso dovuto al viaggiatore» -/
def reductionForFall (c : RevisionClause) (fall adminCosts : NatCents) : Option NatCents :=
  if c.complete then some (fall - adminCosts) else if c.allowsRise then none else some 0

/-! ## Other changes before departure -/

/-- Whether the organizer alone may change a term other than the price; `none` while the weight of the change is not assessed,
    and for a minor change of which the traveller was not told: the article orders the notice without saying, as art. 39 does for
    the price, that the change is possible only after it.
    [DLGS:2011:79 art. 40] «l'organizzatore non puo' unilateralmente modificare le condizioni del contratto diverse dal prezzo
    ai sensi dell'articolo 39, salvo che si sia riservato tale diritto nel contratto e la modifica sia di scarsa importanza.»
    [DLGS:2011:79 art. 40] «L'organizzatore comunica la modifica al viaggiatore in modo chiaro e preciso su un supporto
    durevole.» -/
def changeAllowed (rightReserved communicated : Bool) (minor : Finding) : Option Bool :=
  if !rightReserved then some false
  else match minor with
    | .denied => some false
    | .established => if communicated then some true else none
    | .unassessed => none

/-- Whether the traveller may withdraw at no cost because of a change. A silence of the traveller has the effects that the
    organizer must have announced; the article does not say which.
    [DLGS:2011:79 art. 40] «e' costretto a modificare in modo significativo una o piu' caratteristiche principali dei servizi
    turistici di cui all'articolo 34, comma 1, lettera a), o non puo' soddisfare le richieste specifiche di cui all'articolo 36,
    comma 5, lettera a)» If the changed or the substitute package is of lower quality or cost: [DLGS:2011:79 art. 40] «il
    viaggiatore ha diritto a un'adeguata riduzione del prezzo». Who leaves and accepts no substitute gets his payments back
    (`refundBy`), and the rules on damages hold too: [DLGS:2011:79 art. 40] «si applicano le disposizioni di cui all'articolo 43,
    commi 2, 3, 4, 5, 6, 7, 8». -/
def mayLeaveForChange (mainFeature acceptedRequestFails : Bool) (significant : Finding) : Option Bool :=
  if acceptedRequestFails then some true else if mainFeature then significant.decide true false else some false

/-! ## Withdrawal before departure -/

/-- Last day of the withdrawal without cost and reasons from a contract negotiated off premises; `none`: the offer had a much
    reduced price and the exclusion was not shown, a case for which the text names no consequence. `some none`: excluded.
    [DLGS:2011:79 art. 41] «entro un periodo di cinque giorni dalla data della conclusione del contratto o dalla data in cui
    riceve le condizioni contrattuali e le informazioni preliminari se successiva, senza penali e senza fornire alcuna
    motivazione. Nei casi di offerte con tariffe sensibilmente diminuite rispetto alle offerte correnti, il diritto di recesso
    e' escluso. In tale ultimo caso, l'organizzatore documenta la variazione di prezzo evidenziando adeguatamente l'esclusione
    del diritto di recesso.»
 -/
def freeWithdrawalEnd (concluded received : Date) (muchReducedPrice exclusionShown : Bool) : Option (Option Date) :=
  if !muchReducedPrice then some (some (plainExpiry (Date.max concluded received) (.days 5)))
  else if exclusionShown then some none else none

/-- A traveller who gives the contract up before departure. -/
structure Cancellation where
  price : NatCents
  /-- Costs that the organizer saves. -/
  savings : NatCents
  /-- Income from giving the services to others. -/
  resold : NatCents
  /-- Standard fee named in the contract for this moment. -/
  standardFee : Option NatCents
  feeReasonable : Finding
  /-- Unavoidable and extraordinary circumstances at or near the destination, with a substantial effect. -/
  extraordinary : Bool
  /-- Within the free period of a contract off premises (`freeWithdrawalEnd`). -/
  withinFreePeriod : Bool

/-- What withdrawal costs the traveller; `none`: a standard fee not found reasonable, as the text does not say what takes its
    place.
    [DLGS:2011:79 art. 41] «Il viaggiatore puo' recedere dal contratto di pacchetto turistico in ogni momento prima dell'inizio
    del pacchetto, dietro rimborso all'organizzatore delle spese sostenute, adeguate e giustificabili»
    [DLGS:2011:79 art. 41] «Il contratto di pacchetto turistico puo' prevedere spese standard per il recesso ragionevoli,
    calcolate in base al momento di recesso dal contratto e ai risparmi di costo attesi e agli introiti previsti»
    [DLGS:2011:79 art. 41] «In assenza di specificazione delle spese standard di recesso, l'importo delle spese di recesso
    corrisponde al prezzo del pacchetto diminuito dei risparmi di costo e degli introiti che derivano dalla riallocazione dei
    servizi turistici.»
    [DLGS:2011:79 art. 41] «senza corrispondere spese di recesso, ed al rimborso integrale dei pagamenti effettuati per il
    pacchetto, ma non ha diritto a un indennizzo supplementare» -/
def Cancellation.cost (c : Cancellation) : Option NatCents :=
  if c.extraordinary || c.withinFreePeriod then some 0
  else match c.standardFee with
    | some fee => match c.feeReasonable with
      | .established => some fee
      | _ => none
    | none => some (c.price - c.savings - c.resold)

/-- Without a standard fee the traveller never pays more than the price, and nothing if all was sold again. -/
theorem cost_without_fee (c : Cancellation) (h : c.standardFee = none) :
    ∃ x, c.cost = some x ∧ x ≤ c.price ∧ (c.price ≤ c.savings + c.resold → x = 0) := by
  unfold Cancellation.cost
  split
  · exact ⟨0, rfl, Nat.zero_le _, fun _ => rfl⟩
  · simp only [h]
    exact ⟨_, rfl, Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _), fun k => by
      rw [Nat.sub_sub]; exact Nat.sub_eq_zero_of_le k⟩

/-- Day by which the money must be back, after withdrawal of either party: a term for performance (art. 1187 of the Civil Code),
    and an outer limit, since the refund is due without undue delay.
    [DLGS:2011:79 art. 41] «senza ingiustificato ritardo e in ogni caso entro quattordici giorni dal recesso»
    [DLGS:2011:79 art. 40] «in ogni caso entro quattordici giorni dal recesso dal contratto» -/
def refundBy (withdrawn : Date) : Date := civilExpiry withdrawn (.days 14)

/-- Least notice in hours, before departure, of a cancellation for want of participants, by the length of the journey in hours.
    Reading adopted: a day is 24 hours, for the journey and for the notice; the other reading is that days of the calendar are
    counted.
    [DLGS:2011:79 art. 41] «in ogni caso non piu' tardi di venti giorni prima dell'inizio del pacchetto in caso di viaggi che
    durano piu' di sei giorni, di sette giorni prima dell'inizio del pacchetto in caso di viaggi che durano tra due e sei
    giorni, di quarantotto ore prima dell'inizio del pacchetto nel caso di viaggi che durano meno di due giorni» -/
def leastNoticeHours (journeyHours : Nat) : Nat :=
  if 6 * 24 < journeyHours then 20 * 24 else if 2 * 24 ≤ journeyHours then 7 * 24 else 48

/-- Whether the organizer who cancels owes the refund only. `agreedHours`: the term in the contract. If the result is false the
    text does not take compensation away.
    [DLGS:2011:79 art. 41] «ma non e' tenuto a versare un indennizzo supplementare se: a) il numero di persone iscritte al
    pacchetto e' inferiore al minimo previsto dal contratto e l'organizzatore comunica il recesso dal contratto al viaggiatore
    entro il termine fissato nel contratto», «b) l'organizzatore non e' in grado di eseguire il contratto a causa di circostanze
    inevitabili e straordinarie e comunica il recesso dal medesimo al viaggiatore senza ingiustificato ritardo prima
    dell'inizio»
    [DLGS:2011:79 art. 41] «Nei casi di cui ai commi 4 e 5, si determina la risoluzione dei contratti funzionalmente collegati
    stipulati con terzi.» -/
def refundOnly (belowMinimum : Bool) (journeyHours agreedHours noticeHours : Nat)
    (extraordinaryAndPrompt : Bool) : Bool :=
  (belowMinimum && decide (max agreedHours (leastNoticeHours journeyHours) ≤ noticeHours)) || extraordinaryAndPrompt

/-- The contract can lengthen the notice but not shorten it. -/
theorem notice_not_shortened (j a n : Nat) (h : refundOnly true j a n false = true) : leastNoticeHours j ≤ n := by
  simp only [refundOnly, Bool.true_and, Bool.or_false, decide_eq_true_eq] at h; omega

/-! ## Services not performed as agreed -/

/-- Whether the traveller may put the defect right and claim the expense.
    [DLGS:2011:79 art. 42] «l'organizzatore pone rimedio al difetto di conformita', a meno che cio' risulti impossibile oppure
    risulti eccessivamente oneroso»
    [DLGS:2011:79 art. 42] «Fatte salve le eccezioni di cui al comma 3, se l'organizzatore non pone rimedio al difetto di
    conformita' entro un periodo ragionevole fissato dal viaggiatore», «il viaggiatore puo' ovviare personalmente al difetto e
    chiedere il rimborso delle spese necessarie, ragionevoli e documentate; se l'organizzatore rifiuta di porre rimedio al
    difetto di conformita' o se e' necessario ovviarvi immediatamente non occorre che il viaggiatore specifichi un termine» -/
def mayRemedyHimself (impossibleOrTooCostly periodPassed refused urgent : Bool) : Bool :=
  !impossibleOrTooCostly && (periodPassed || refused || urgent)

/-- Whether the traveller may end the contract at once and at no cost.
    [DLGS:2011:79 art. 42] «ai sensi dell'articolo 1455 del codice civile, costituisce un inadempimento di non scarsa importanza
    dei servizi turistici inclusi in un pacchetto e l'organizzatore non vi ha posto rimedio entro un periodo ragionevole
    stabilito dal viaggiatore», «il viaggiatore puo', senza spese, risolvere di diritto e con effetto immediato il contratto di
    pacchetto turistico o, se del caso, chiedere, ai sensi dell'articolo 43, una riduzione del prezzo, salvo comunque
    l'eventuale risarcimento dei danni». Here, unlike for the remedy by himself, a refusal or urgency is not said to make the
    period needless. The same paragraph holds when a substantial part has become impossible without fault of the organizer and he
    offers no alternative: [DLGS:2011:79 art. 42] «In caso di inadempimento dell'obbligo di offerta di cui al comma 8 si applica
    il comma 5.» -/
def mayEndForDefect (notSlight : Finding) (reasonablePeriodPassed : Bool) : Option Bool :=
  if reasonablePeriodPassed then notSlight.decide true false else some false

/-- Nights of lodging that the organizer pays when the return is impossible. `unionLonger`: longer period of the law of the
    Union on passengers, 0 if none. `protectedPerson`: of reduced mobility with companions, pregnant, unaccompanied minor or in
    need of medical care, and the organizer knew it 48 hours before departure.
    [DLGS:2011:79 art. 42] «per un periodo non superiore a tre notti per viaggiatore o per il periodo piu' lungo eventualmente
    previsto dalla normativa dell'Unione europea»
    [DLGS:2011:79 art. 42] «La limitazione dei costi di cui al comma 6 non si applica alle persone a mobilita' ridotta»,
    «purche' l'organizzatore abbia ricevuto comunicazione delle loro particolari esigenze almeno quarantotto ore prima
    dell'inizio del pacchetto» -/
def nightsPaid (needed unionLonger : Nat) (protectedPerson : Bool) : Nat :=
  if protectedPerson then needed else min needed (max 3 unionLonger)

/-- Whether the traveller may reject the alternatives offered when a substantial part has become impossible.
    [DLGS:2011:79 art. 42] «Il viaggiatore puo' respingere le soluzioni alternative proposte solo se non sono comparabili a
    quanto convenuto nel contratto di pacchetto turistico o se la riduzione del prezzo concessa e' inadeguata.» -/
def mayRejectAlternative (comparable reductionAdequate : Bool) : Bool := !comparable || !reductionAdequate

/-- To whom or what the organizer proves that the defect is due. -/
inductive Cause where
  | organizerOrSuppliers
  | traveller (unforeseeableOrUnavoidable : Bool)
  /-- A third person foreign to the supply of the services. -/
  | thirdPerson (unforeseeableOrUnavoidable : Bool)
  | extraordinaryCircumstances
  deriving DecidableEq, Repr

/-- [DLGS:2011:79 art. 43] «Il viaggiatore ha diritto a un'adeguata riduzione del prezzo per il periodo durante il quale vi sia
    stato difetto di conformita', a meno che l'organizzatore dimostri che tale difetto e' imputabile al viaggiatore.» -/
def priceReductionDue : Cause → Bool
  | .traveller _ => false
  | _ => true

/-- Whether damages are due for a defect; `none` for a defect due to the traveller that was neither unforeseeable nor
    unavoidable: the words can be read so that this condition holds for the third person only, or for the traveller too.
    [DLGS:2011:79 art. 43] «Al viaggiatore non e' riconosciuto il risarcimento dei danni se l'organizzatore dimostra che il
    difetto di conformita' e' imputabile al viaggiatore o a un terzo estraneo alla fornitura dei servizi turistici inclusi nel
    contratto di pacchetto turistico ed e' imprevedibile o inevitabile oppure e' dovuto a circostanze inevitabili e
    straordinarie.» For his own suppliers the organizer answers: [DLGS:2011:79 art. 42] «dai terzi della cui opera si avvale o
    da altri fornitori di servizi turistici». -/
def damagesDue : Cause → Option Bool
  | .organizerOrSuppliers => some true
  | .traveller u => if u then some false else none
  | .thirdPerson u => some (!u)
  | .extraordinaryCircumstances => some false

/-- Whoever gets damages gets the reduction as well, but not the other way round: a storm takes away the damages and leaves the
    reduction. -/
theorem reduction_wider_than_damages :
    (∀ c, damagesDue c = some true → priceReductionDue c = true) ∧
    priceReductionDue .extraordinaryCircumstances = true ∧ damagesDue .extraordinaryCircumstances = some false := by
  refine ⟨fun c h => ?_, rfl, rfl⟩
  cases c <;> simp_all [damagesDue, priceReductionDue]

/-- What is still owed under this chapter after a payment for the same event under the rules of the Union on passengers or an
    international convention, and the reverse.
    [DLGS:2011:79 art. 43] «fermo restando che il risarcimento o la riduzione del prezzo concessi ai sensi del presente Capo e
    il risarcimento o la riduzione del prezzo concessi ai sensi di detti regolamenti e convenzioni internazionali sono detratti
    gli uni dagli altri» -/
def stillOwed (due alreadyPaid : NatCents) : NatCents := due - alreadyPaid

/-! ## The clause that limits compensation -/

/-- Damage for which compensation is claimed. -/
structure Damage where
  amount : NatCents
  toPerson : Bool
  /-- Caused by intent or by negligence. -/
  intentOrNegligence : Finding

/-- Whether a clause that limits the compensation of the organizer to `limit` stands; `none` while intent or negligence is open.
    [DLGS:2011:79 art. 43] «Il contratto di pacchetto turistico puo' prevedere la limitazione del risarcimento dovuto
    dall'organizzatore, salvo che per i danni alla persona o quelli causati intenzionalmente o per colpa, purche' tale
    limitazione non sia inferiore al triplo del prezzo totale del pacchetto.» Not modelled: limits by international conventions,
    which apply without a clause: [DLGS:2011:79 art. 43] «All'organizzatore si applicano le limitazioni previste dalle
    convenzioni internazionali in vigore». -/
def limitStands (limit price : NatCents) (d : Damage) : Option Bool :=
  if d.toPerson || decide (limit < 3 * price) then some false else d.intentOrNegligence.decide false true

/-- Compensation owed under such a clause. A clause that does not stand is not reduced to the permitted one, it does not bind:
    [DLGS:2011:79 art. 51-sexies] «Fatto salvo quanto diversamente stabilito da specifiche disposizioni di legge, eventuali
    clausole contrattuali o dichiarazioni del viaggiatore che escludano o limitino, direttamente o indirettamente, i diritti
    derivanti dal presente Capo», «non vincolano il viaggiatore» -/
def compensation (limit price : NatCents) (d : Damage) : Option NatCents :=
  (limitStands limit price d).map fun stands => if stands then min d.amount limit else d.amount

/-- Whatever the clause says and whatever is found on fault, the traveller gets the whole damage up to three times the price. -/
theorem three_times_the_price_safe (limit price : NatCents) (d : Damage) (x : NatCents)
    (h : compensation limit price d = some x) : min d.amount (3 * price) ≤ x := by
  simp only [compensation, limitStands] at h
  split at h
  · simp only [Option.map_some, Option.some.injEq] at h
    simp at h; subst h; exact Nat.min_le_left _ _
  · rename_i k
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, NatCents] at k
    cases hf : d.intentOrNegligence <;> simp only [hf, Finding.decide, Option.map_some, Option.map_none, reduceCtorEq,
      Option.some.injEq] at h
    · simp at h; subst h; exact Nat.min_le_left _ _
    · simp only [ite_true] at h
      subst h
      exact Nat.le_min.2 ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) (Nat.le_of_not_lt k.2)⟩

/-- One cent decides: at three times the price the limit holds, one cent below the clause is lost altogether. -/
theorem limit_cliff : compensation (euros 3000) (euros 1000) ⟨euros 9000, false, .denied⟩ = some (euros 3000) ∧
    compensation (euros 3000 - 1) (euros 1000) ⟨euros 9000, false, .denied⟩ = some (euros 9000) := by decide

/-- Whether any other clause or statement against the traveller binds him; `none`: it does not touch rights of this chapter.
    [DLGS:2011:79 art. 51-sexies] «I viaggiatori non possono rinunciare ai diritti conferiti loro dalle disposizioni di cui al
    presente Capo.» «il cui scopo sia eludere l'applicazione delle disposizioni di cui al presente Capo». Nor does a statement
    that the trader is only an intermediary or that the contract is no package free him: «non esonera gli organizzatori o i
    professionisti dagli obblighi imposti loro dal presente Capo». -/
def clauseBinds (touchesRightsOfChapter allowedByLaw : Bool) : Option Bool :=
  if touchesRightsOfChapter then some allowedByLaw else none

/-! ## Assistance, ruined holiday, errors in booking -/

/-- What the organizer may charge for assistance.
    [DLGS:2011:79 art. 45] «L'organizzatore puo' pretendere il pagamento di un costo ragionevole per tale assistenza qualora il
    problema sia causato intenzionalmente dal viaggiatore o per sua colpa, nei limiti delle spese effettivamente sostenute» -/
def assistanceCharge (travellersFault : Bool) (asked spent : NatCents) : NatCents := if travellersFault then min asked spent else 0

/-- Whether compensation for the ruined holiday can be claimed, beside any termination.
    [DLGS:2011:79 art. 46] «Nel caso in cui l'inadempimento delle prestazioni che formano oggetto del pacchetto non e' di scarsa
    importanza ai sensi dell'articolo 1455 del codice civile, il viaggiatore puo' chiedere all'organizzatore o al venditore»,
    «oltre ed indipendentemente dalla risoluzione del contratto, un risarcimento del danno correlato al tempo di vacanza
    inutilmente trascorso ed all'irripetibilita' dell'occasione perduta» -/
def ruinedHoliday (notSlight : Finding) : Option Bool := notSlight.decide true false

/-- Whether the trader answers for an error in booking. `technicalDefect`: of the booking system, and imputable to him;
    `accepted`: he agreed to arrange the booking.
    [DLGS:2011:79 art. 51] «Il professionista e' responsabile degli errori dovuti a difetti tecnici nel sistema di prenotazione
    che gli siano imputabili e, qualora abbia accettato di organizzare la prenotazione», «degli errori commessi durante il
    processo di prenotazione», «non e' responsabile degli errori di prenotazione imputabili al viaggiatore o dovuti a
    circostanze inevitabili e straordinarie». For the rest the seller answers as an agent: [DLGS:2011:79 art. 50] «Il venditore
    e' responsabile dell'esecuzione del mandato conferitogli dal viaggiatore con il contratto di intermediazione di viaggio». -/
def liableForBookingError (technicalDefect accepted travellersOrExtraordinary : Bool) : Bool :=
  !travellersOrExtraordinary && (technicalDefect || accepted)

/-! ## Time limits -/

inductive Claim where
  | priceReduction
  | damages
  | injury
  | ruinedHoliday
  /-- Other damages under the section to which art. 51-quater belongs. -/
  | otherOfSection
  deriving DecidableEq, Repr

/-- Years of limitation, counted from the return. `longer`: longer period of the rules on a service in the package for injury to
    the person, 0 if none.
    [DLGS:2011:79 art. 43] «Il diritto alla riduzione del prezzo o al risarcimento dei danni previsti dal presente articolo si
    prescrive in due anni, a decorrere dalla data del rientro del viaggiatore nel luogo di partenza, fatto salvo quanto previsto
    al comma 8.»
    [DLGS:2011:79 art. 43] «Il diritto al risarcimento dei danni alla persona si prescrive in tre anni», «o nel piu' lungo
    periodo previsto per il risarcimento del danno alla persona dalle disposizioni che regolano i servizi compresi nel
    pacchetto»
    [DLGS:2011:79 art. 46] «Il diritto al risarcimento si prescrive in tre anni, ovvero nel piu' lungo periodo per il
    risarcimento del danno alla persona»
    [DLGS:2011:79 art. 51-quater] «Fatto salvo quanto stabilito dall'articolo 46 e gli effetti degli articoli 51-bis e 51-ter»,
    «si prescrive in due anni» -/
def Claim.years (c : Claim) (longer : Nat) : Nat :=
  match c with
  | .priceReduction | .damages | .otherOfSection => 2
  | .injury | .ruinedHoliday => max 3 longer

def Claim.expiry (c : Claim) (longer : Nat) (returned : Date) : Date := civilExpiry returned (.years (c.years longer))

/-- FINDING: one failed service, if the failure is not slight, gives claims that expire at different times. After two years the reduction of the price and the ordinary damages are lost, while the damages
    for the holiday ruined by the same failure can be claimed for one more year at least. This is no oversight: art. 51-quater,
    which sets two years, reserves art. 46 in words. -/
theorem ruined_holiday_outlives_reduction (longer : Nat) :
    Claim.years .priceReduction longer < Claim.years .ruinedHoliday longer ∧
    Claim.years .damages longer < Claim.years .ruinedHoliday longer := by
  simp only [Claim.years]; omega

/-- Day on which a message counts as received by the organizer.
    [DLGS:2011:79 art. 44] «Ai fini del rispetto dei termini o dei periodi di prescrizione, la data in cui il venditore riceve
    messaggi, richieste o reclami di cui al comma 1 e' considerata la data di ricezione anche per l'organizzatore» -/
def organizerReceives (bySeller _forwarded : Date) : Date := bySeller

end ItalianLaw.Business.PackageTravel
