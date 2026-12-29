import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms
import ItalianLaw.Business.Months

/-!
# Contracts between consumers and professionals

Unfair terms; scope, conclusion and right of withdrawal for distance and off-premises contracts, financial services
included; delivery, risk, extra payments and automatic renewal; conformity of goods and agreements about it; and the
sanctions of the competition authority. *Codice del consumo* (D.Lgs. 206/2005), artt. 27, 33–38, 45–67, 128–135-septies.

    COVERS DLGS:2005:206 33-38, 45-67, 128-134, 135, 135-bis, 135-ter, 135-quater, 135-quinquies, 135-sexies, 135-septies
    LEFT OUT DLGS:2005:206 27: only the amounts of the fines are used; for unfair practices see CommercialPractices.lean
    LEFT OUT DLGS:2005:206 37, 37-bis: injunctions of associations and powers of the authority against unfair terms
    LEFT OUT DLGS:2005:206 38, 67, 135-septies: reference to the civil code for what is not provided here
    LEFT OUT DLGS:2005:206 45, 59-ter: definitions; whether a contract is at a distance or off premises is an input
    LEFT OUT DLGS:2005:206 46: the case in which the consumer pays with personal data, and conflicts with other acts
    LEFT OUT DLGS:2005:206 48, 49-bis: information before other contracts and on marketplaces; no effect on the contract named
    LEFT OUT DLGS:2005:206 49: the list of the information; of its effects only extra costs and proof are modelled
    LEFT OUT DLGS:2005:206 50: copy on paper for off-premises contracts; no consequence for their validity is named
    LEFT OUT DLGS:2005:206 51: duties of clarity and confirmation other than those that decide whether the consumer is bound
    LEFT OUT DLGS:2005:206 54, 54-bis, 55: how withdrawal is declared and its effect; for 54-bis see DistanceFinancialServices.lean
    LEFT OUT DLGS:2005:206 56: only paragraphs 3-bis to 3-sexies, on data and content that the consumer has created
    LEFT OUT DLGS:2005:206 59-bis, 59-quater, 59-quinquies, 59-sexies, 59-septies: financial services, see DistanceFinancialServices.lean
    LEFT OUT DLGS:2005:206 59-decies, 59-undecies, 59-duodecies, 59-terdecies: see DistanceFinancialServices.lean
    LEFT OUT DLGS:2005:206 65-ter, 66, 66-quater: harmonized label, powers of the authority, settlement out of court
    LEFT OUT DLGS:2005:206 60: artt. 61 and 63 are for sales only, not for water, gas, power or digital content
    LEFT OUT DLGS:2010:11 3: only the ban on surcharges is quoted here; the rest is in PaymentServices.lean
    LEFT OUT DLGS:2005:206 132: rights of third persons in the goods open the same remedies
-/

namespace ItalianLaw.Business.Consumers

open ItalianLaw.Core

/-! ## Right of withdrawal -/

/-- A distance or off-premises contract. -/
structure Contract where
  /-- Concluded during an unsolicited visit at home or an excursion organized to sell. -/
  unsolicitedVisit : Bool
  /-- Day of the contract for services, water, gas, power and digital content without a medium; day of possession for
      goods (of the last item or lot; of the first one for periodic deliveries). -/
  start : Date
  /-- Day on which the consumer was told of the right of withdrawal, if ever. -/
  informed : Option Date

/-- [DLGS:2005:206 art. 52] «Fatte salve le eccezioni di cui all'articolo 59, il consumatore dispone di un periodo di quattordici giorni per recedere da un
    contratto a distanza o negoziato fuori dei locali commerciali» and «Il periodo di recesso di
    quattordici giorni di cui al comma 1 e' prolungato a trenta giorni, per i contratti conclusi nel
    contesto di visite non richieste». Which visits count is in `longPeriod`; to which contracts the right belongs in
    `rulesApply`; «Fatto salvo l'articolo 53» in `withdrawalEnd`. -/
def Contract.days (c : Contract) : Nat := if c.unsolicitedVisit then 30 else 14

def Contract.initialEnd (c : Contract) : Date := c.start.addDays c.days

/-- Last day of the period of withdrawal. [DLGS:2005:206 art. 53] «il periodo di recesso termina dodici mesi
    dopo la fine del periodo di recesso iniziale» and «Se il professionista fornisce al consumatore le
    informazioni di cui al comma 1 del presente articolo entro dodici mesi dalla data di cui all'articolo
    52, comma 2, il periodo di recesso termina quattordici giorni dopo il giorno in cui il consumatore
    riceve le informazioni», or thirty after an unsolicited visit. Reading adopted: information received
    by the starting day is in time, also when it comes after the contract but before the goods. -/
def Contract.withdrawalEnd (c : Contract) : Date :=
  match c.informed with
  | none => c.initialEnd.addMonths 12
  | some i =>
    if i ≤ c.start then c.initialEnd
    else if i ≤ c.start.addMonths 12 then i.addDays c.days
    else c.initialEnd.addMonths 12

private theorem modern_of_le {d e : Date} (hd : Public.Modern d) (h : d ≤ e) : Public.Modern e := by
  have h' : d.toEpochDays ≤ e.toEpochDays := h
  unfold Public.Modern at *; omega

/-- Late or missing information never shortens the period, for any dates. -/
theorem withdrawal_never_shorter (c : Contract) (hm : Public.Modern c.start) :
    c.initialEnd ≤ c.withdrawalEnd := by
  have g : c.initialEnd ≤ c.initialEnd.addMonths 12 := by
    have := addMonths_ge c.initialEnd (real_addDays c.start c.days hm (by omega)) 12
    show c.initialEnd.toEpochDays ≤ _
    omega
  unfold Contract.withdrawalEnd
  split
  · exact g
  · rename_i i _
    split
    · exact Date.le_refl _
    · rename_i h
      have h' : ¬ i.toEpochDays ≤ c.start.toEpochDays := h
      split
      · unfold Contract.initialEnd
        unfold Public.Modern at hm
        show (c.start.addDays c.days).toEpochDays ≤ (i.addDays c.days).toEpochDays
        rw [Public.toEpochDays_addDays _ _ (by omega), Public.toEpochDays_addDays _ _ (by omega)]
        omega
      · exact g

/-- A consumer visited at home without asking is never worse off than another one, whatever the
    professional told and when. -/
theorem unsolicited_never_shorter (s : Date) (i : Option Date) (hm : Public.Modern s) :
    Contract.withdrawalEnd ⟨false, s, i⟩ ≤ Contract.withdrawalEnd ⟨true, s, i⟩ := by
  have a : s.addDays (14 : Nat) ≤ s.addDays (30 : Nat) :=
    Public.addDays_le_addDays s _ _ hm (by decide) (by decide)
  have b := addMonths_mono_start _ _ (real_addDays s (14 : Nat) hm (by decide))
    (real_addDays s (30 : Nat) hm (by decide)) a 12
  cases i with
  | none => exact b
  | some i =>
    simp only [Contract.withdrawalEnd, Contract.initialEnd, Contract.days]
    split
    · exact a
    · rename_i h
      split
      · have h' : ¬ i.toEpochDays ≤ s.toEpochDays := h
        exact Public.addDays_le_addDays i (14 : Nat) (30 : Nat)
          (by unfold Public.Modern at *; omega) (by decide) (by decide)
      · exact b

/-- FINDING: the two ways of counting do not meet. Twelve months from the start and then fourteen days may
    end one day later than fourteen days and then twelve months, when 29 February lies between them. A
    professional who informs the consumer on the last useful day then has a longer period to bear than one
    who never says anything. -/
theorem late_information_worse_than_silence :
    Contract.withdrawalEnd ⟨false, ⟨2028, 2, 20⟩, none⟩ = ⟨2029, 3, 5⟩ ∧
    Contract.withdrawalEnd ⟨false, ⟨2028, 2, 20⟩, some ⟨2029, 2, 20⟩⟩ = ⟨2029, 3, 6⟩ := by decide +kernel

/-- [DLGS:2005:206 art. 52] «effetti cambiari che abbiano una scadenza inferiore a quindici giorni» and
    «una scadenza inferiore a trentuno giorni»: the earliest maturity of a bill given in payment under a contract made
    off premises. -/
def Contract.earliestBill (c : Contract) : Date := c.start.addDays (if c.unsolicitedVisit then 31 else 15)

/-- No bill falls due while the initial period is still running. -/
theorem bill_after_initial_period (c : Contract) (hm : Public.Modern c.start) :
    c.initialEnd < c.earliestBill := by
  cases h : c.unsolicitedVisit <;>
    simp only [Contract.initialEnd, Contract.earliestBill, Contract.days, h] <;>
    exact Public.addDays_lt_addDays c.start _ _ hm (by decide) (by decide)

/-- Exceptions of art. 59, by letter. Two of them have an exception of their own: [DLGS:2005:206 art. 59] «la fornitura di giornali,
    periodici e riviste ad eccezione dei contratti di abbonamento per la fornitura di tali pubblicazioni» (l), and for urgent
    repairs asked for by the consumer (h) «il diritto di recesso si applica a tali servizi o beni supplementari». Among the
    others: services wholly performed (a), «la fornitura di beni confezionati su misura o chiaramente personalizzati» (c),
    «i contratti conclusi in occasione di un'asta pubblica» (m). `repairDone` is paragraph 1-ter: «quando il consumatore abbia
    specificamente richiesto una visita da parte del professionista ai fini dell'effettuazione di lavori di riparazione, il
    consumatore perde il diritto di recesso dopo che il servizio e' stato interamente prestato». -/
inductive Exception where
  | a | b | c | d | e | f | g | h | i | l | m | n | o | repairDone
  deriving DecidableEq, Repr

/-- [DLGS:2005:206 art. 59] «Le eccezioni al diritto di recesso di cui al comma 1, lettere a), b), c) ed e),
    non si applicano ai contratti conclusi nel contesto di visite non richieste». Whether the facts of an
    exception are there is an input. -/
def Exception.applies (x : Exception) (unsolicitedVisit : Bool) : Bool :=
  match x with
  | .a | .b | .c | .e => !unsolicitedVisit
  | _ => true

def mayWithdraw (c : Contract) (exceptions : List Exception) (today : Date) : Prop :=
  (∀ x ∈ exceptions, x.applies c.unsolicitedVisit = false) ∧ today ≤ c.withdrawalEnd

/-- An unsolicited visit never takes the right away: who may withdraw without one may also withdraw
    after one. -/
theorem visit_keeps_right (s : Date) (i : Option Date) (xs : List Exception) (today : Date)
    (hm : Public.Modern s) (h : mayWithdraw ⟨false, s, i⟩ xs today) : mayWithdraw ⟨true, s, i⟩ xs today := by
  refine ⟨fun x hx => ?_, Date.le_trans h.2 (unsolicited_never_shorter s i hm)⟩
  have := h.1 x hx
  cases x <;> simp_all [Exception.applies]

/-- When the money must be back. [DLGS:2005:206 art. 56] «entro quattordici giorni dal giorno in cui e'
    informato della decisione del consumatore di recedere dal contratto» and «Salvo che il professionista abbia offerto di
    ritirare egli stesso i beni, con riguardo ai contratti di vendita, il professionista puo'
    trattenere il rimborso finche' non abbia ricevuto i beni oppure finche' il consumatore non abbia
    dimostrato di aver rispedito i beni, a seconda di quale situazione si verifichi per prima». `none` in
    `returned` for a contract without goods, or if the professional collects them. -/
def refundDue (informedOfWithdrawal : Date) (returned : Option (Date × Date)) : Date :=
  match returned with
  | none => informedOfWithdrawal.addDays 14
  | some (received, proved) => Date.max (informedOfWithdrawal.addDays 14) (Date.min received proved)

/-- Proof of dispatch within the fourteen days leaves the professional no reason to wait for the
    parcel. -/
theorem proof_of_dispatch_suffices (w received proved : Date) (h : proved ≤ w.addDays 14) :
    refundDue w (some (received, proved)) ≤ w.addDays 14 :=
  Date.max_le (Date.le_refl _) (Date.le_trans (Date.min_le_right _ _) h)

/-! ## Scope, conclusion and effects of distance and off-premises contracts -/

/-- Contracts to which artt. 45–67 do not apply, by letter of art. 47. -/
inductive Excluded where
  | social | health | gambling | otherFinancial | immovableRights
  /-- New buildings, substantial conversion, and leases of homes. -/
  | buildingOrHomeLease
  | packageTravel | timeshare | publicOfficer | regularRounds
  /-- Except for art. 51(2) and artt. 62, 64 and 65. -/
  | passengerTransport
  | vendingMachine | singleConnection | judicialSale
  deriving DecidableEq, Repr

/-- Whether artt. 45–59 and 60–67 apply. For financial services at a distance only some of them do (art. 59-bis), with a
    right of withdrawal of their own, `financialWithdrawalEnd`. `price`: for off-premises contracts, all that is paid under the contracts made together by the same parties.
    [DLGS:2005:206 art. 46] «a qualsiasi contratto concluso tra un professionista e un consumatore di cui quest'ultimo paga o si
    impegna a pagare il prezzo»
    [DLGS:2005:206 art. 47] «Le disposizioni delle Sezioni da I a IV del presente Capo non si applicano ai contratti»,
    «di attivita' di azzardo che implicano una posta di valore pecuniario in giochi di fortuna», «aventi ad oggetto la
    creazione di beni immobili o la costituzione o il trasferimento di diritti su beni immobili», «per la locazione di alloggi
    a scopo residenziale», «di servizi di trasporto passeggeri, fatti salvi l'articolo 51, comma 2, e gli articoli 62, 64 e
    65» and the other letters
    [DLGS:2005:206 art. 47] «Le disposizioni delle Sezioni da I a IV del presente Capo non si applicano ai contratti negoziati
    fuori dei locali commerciali in base ai quali il corrispettivo che il consumatore deve pagare non e' superiore a 50
    euro.» -/
def rulesApply (betweenTraderAndConsumer : Bool) (excluded : Option Excluded) (offPremises : Bool) (price : NatCents) :
    Bool :=
  betweenTraderAndConsumer && excluded.isNone && !(offPremises && decide (price ≤ euros 50))

/-- At a distance there is no lowest price; off premises the right begins with the first cent above fifty euros. -/
theorem fifty_euro_threshold (p : NatCents) :
    rulesApply true none false p = true ∧ (rulesApply true none true p = true ↔ euros 50 < p) := by
  simp [rulesApply]

/-- Whether the period is thirty days instead of fourteen (`Contract.unsolicitedVisit`); `none` for a visit requested by the
    consumer but organized collectively (the text does not say clearly by which of the two), which the exception leaves out without saying that it counts as
    not requested.
    [DLGS:2005:206 art. 52] «per i contratti conclusi nel contesto di visite non richieste di un professionista presso
    l'abitazione di un consumatore oppure di escursioni organizzate da un professionista», «La disposizione di cui al presente
    comma non si applica ai contratti conclusi nel contesto di visite domiciliari da parte di un professionista, richieste da
    un consumatore e non organizzate dal medesimo in forma collettiva». -/
def longPeriod (homeVisit requested collective excursion : Bool) : Option Bool :=
  if excursion then some true
  else if !homeVisit then some false
  else if !requested then some true
  else if collective then none else some false

/-- An order placed by electronic means. [DLGS:2005:206 art. 51] «Il professionista garantisce che, al momento di inoltrare
    l'ordine, il consumatore riconosca espressamente che l'ordine implica l'obbligo di pagare», «riportano in modo facilmente
    leggibile soltanto le parole "ordine con obbligo di pagare" o una formulazione corrispondente inequivocabile», «Se il
    professionista non osserva il presente comma, il consumatore non e' vincolato dal contratto o dall'ordine.» -/
def boundByElectronicOrder (payable informationShownBefore buttonClear : Bool) : Bool :=
  !payable || (informationShownBefore && buttonClear)

/-- A contract by telephone. Not for financial services, which have their own rule: `DistanceFinancialServices.boundByTelephone`.
    [DLGS:2005:206 art. 51] «il professionista deve confermare l'offerta al consumatore, il quale e'
    vincolato solo dopo aver firmato l'offerta o dopo averla accettata per iscritto», «In ogni caso il consenso non e' valido
    se il consumatore non ha preliminarmente confermato la ricezione del documento contenente tutte le condizioni
    contrattuali». -/
def boundByTelephone (signedOrAcceptedInWriting receiptConfirmed : Bool) : Bool :=
  signedOrAcceptedInWriting && receiptConfirmed

/-- A contract for the supply of electricity or gas that follows a call or a message by the trader. `inForce`: sixty days have
    passed since the ban came into force.
    [DLGS:2005:206 art. 51] «e' vietato effettuare sollecitazioni commerciali per telefono, anche mediante l'invio di messaggi a
    consumatori, finalizzate alla proposta o alla conclusione di contratti di fornitura di energia elettrica e gas», unless
    there was «una richiesta effettuata direttamente al professionista stesso attraverso interfacce informatiche di
    quest'ultimo» or towards «propri clienti di energia elettrica e gas che abbiano espresso specifico consenso a ricevere
    proposte commerciali»; «da un numero che lo identifica univocamente. I contratti stipulati a seguito di contatto
    effettuato in violazione di quanto previsto dal comma 8-bis e dal presente comma sono nulli.» -/
def energyCallContractVoid (inForce requestedOnline ownCustomerConsented numberIdentifiesTrader : Bool) : Bool :=
  inForce && (!(requestedOnline || ownCustomerConsented) || !numberIdentifiesTrader)

/-- Extra costs, and costs of returning the goods, of which the consumer was not told are not owed.
    [DLGS:2005:206 art. 49] «il consumatore non deve sostenere tali spese o costi aggiuntivi»; and «L'onere della prova relativo
    all'adempimento degli obblighi di informazione di cui alla presente sezione incombe sul professionista»: `informed` is
    what the trader has proved. -/
def extraCostsOwed (informed : Bool) (costs : NatCents) : NatCents := if informed then costs else 0

/-- What the trader pays back: the price and the delivery, but not the excess of a dearer delivery chosen by the consumer.
    [DLGS:2005:206 art. 56] «rimborsa tutti i pagamenti ricevuti dal consumatore, eventualmente comprensivi delle spese di
    consegna»
    [DLGS:2005:206 art. 56] «Fatto salvo il comma 1, il professionista non e' tenuto a rimborsare i costi supplementari, qualora
    il consumatore abbia scelto espressamente un tipo di consegna diversa dal tipo meno costoso di consegna offerto dal
    professionista.»
    The same means of payment is used, «salvo che il consumatore abbia espressamente convenuto altrimenti». -/
def refundAmount (price delivery cheapestDelivery : NatCents) (dearerChosen : Bool) : NatCents :=
  price + if dearerChosen then min delivery cheapestDelivery else delivery

/-- Refund after a clause that would keep back `kept`.
    [DLGS:2005:206 art. 56] «E' nulla qualsiasi clausola che preveda limitazioni al rimborso nei confronti del consumatore delle
    somme versate in conseguenza dell'esercizio del diritto di recesso.» The amount that the clause names has no effect. -/
def refundDespiteClause (due _kept : NatCents) : NatCents := due

/-- Last day to send the goods back.
    [DLGS:2005:206 art. 57] «entro quattordici giorni dalla data in cui ha comunicato al professionista la sua decisione di
    recedere dal contratto», «Il termine e' rispettato se il consumatore rispedisce i beni prima della scadenza del periodo di
    quattordici giorni.» Not needed if the trader collects: «A meno che il professionista abbia offerto di ritirare egli stesso
    i beni». -/
def returnBy (withdrew : Date) : Date := withdrew.addDays 14

/-- What withdrawal may cost the consumer: the direct cost of the return and the loss of value by handling beyond what is needed
    to examine the goods.
    [DLGS:2005:206 art. 57] «Il consumatore sostiene solo il costo diretto della restituzione dei beni, purche' il professionista
    non abbia concordato di sostenerlo o abbia omesso di informare il consumatore che tale costo e' a carico del consumatore.»
    `traderBearsReturn`: the trader agreed to, or must: «Nel caso di contratti negoziati fuori dei locali commerciali in cui i
    beni sono stati consegnati al domicilio del consumatore al momento della conclusione del contratto, il professionista
    ritira i beni a sue spese qualora i beni, per loro natura, non possano essere normalmente restituiti a mezzo posta.»
    [DLGS:2005:206 art. 57] «Il consumatore non e' in alcun caso responsabile per la diminuzione del valore dei beni se il
    professionista ha omesso di informare il consumatore del suo diritto di recesso», «Fatto salvo quanto previsto nell'articolo
    56, comma 2, e nel presente articolo, l'esercizio del diritto di recesso non comporta alcuna responsabilita' per il
    consumatore.» -/
def withdrawalCost (traderBearsReturn toldOfReturnCost toldOfRight : Bool) (returnCost lossByMisuse : NatCents) : NatCents :=
  (if !traderBearsReturn && toldOfReturnCost then returnCost else 0) + (if toldOfRight then lossByMisuse else 0)

/-- An uninformed consumer withdraws at no cost, however the goods come back. -/
theorem uninformed_pays_nothing (t : Bool) (r l : NatCents) : withdrawalCost t false false r l = 0 := by
  cases t <;> simp [withdrawalCost]

/-- What is owed for a service begun within the period, out of `total` units.
    [DLGS:2005:206 art. 57] «il consumatore versa al professionista un importo proporzionale a quanto e' stato fornito», «calcolato
    sulla base del prezzo totale concordato nel contratto. Se detto prezzo totale e' eccessivo, l'importo proporzionale e'
    calcolato sulla base del valore di mercato di quanto e' stato fornito»; nothing if «il professionista ha omesso di fornire
    informazioni in conformita' all'articolo 49, comma 1, lettere h) ed l)» or if «il consumatore non ha espressamente chiesto
    che la prestazione iniziasse durante il periodo di recesso». `price` is the agreed one, or the market value if that is
    excessive. Not modelled: digital content without a medium, for which paragraph 4(b) has conditions of its own. -/
def owedForService (expresslyRequested informed : Bool) (price supplied total : Nat) : NatCents :=
  if expresslyRequested && informed then price * min supplied total / total else 0

theorem owedForService_le_price (e i : Bool) (p s t : Nat) : owedForService e i p s t ≤ p := by
  unfold owedForService
  split
  · rcases Nat.eq_zero_or_pos t with z | z
    · simp [z]
    · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm t]; exact Nat.mul_le_mul_left p (Nat.min_le_right s t))
  · exact Nat.zero_le _

/-- Whether a contract accessory to the one withdrawn from ends with it. `underBankingAct`: a consumer credit that the banking act
    governs. Not for financial services, which have their own rule: `DistanceFinancialServices.accessoryStillBinds`.
    [DLGS:2005:206 art. 58] «Fatto salvo quanto previsto dal decreto legislativo 1° settembre 1993, n. 385», «eventuali contratti
    accessori sono risolti di diritto, senza costi per il consumatore, ad eccezione di quelli previsti dall'articolo 56, comma
    2, e dall'articolo 57» -/
def accessoryEnds (underBankingAct : Bool) : Option Bool := if underBankingAct then none else some true

/-! ## Withdrawal from financial services sold at a distance -/

/-- Last day of withdrawal, for contracts made after 19 June 2026; `none`: it does not end.
    That investment contracts have no effect while the period runs is in `DistanceFinancialServices.investmentContractEffective`.
    [DLGS:2005:206 art. 59-octies] «Il consumatore dispone di un termine di quattordici giorni di calendario per recedere dal
    contratto senza penali e senza dover indicare il motivo. Il predetto termine e' esteso a trenta giorni di calendario per i
    contratti a distanza aventi per oggetto le forme pensionistiche complementari individuali», «incluse le assicurazioni
    sulla vita», «dalla data in cui il consumatore riceve le condizioni contrattuali e le informazioni», «se tale giorno e'
    successivo a quello di conclusione del contratto», «il termine di recesso scade in ogni caso dopo dodici mesi e quattordici
    giorni dalla conclusione del contratto a distanza. Questa disposizione non si applica se il consumatore non e' stato
    informato del suo diritto di recesso»
    `received`: day on which terms and information, that on withdrawal included, arrived; `toldOfRight`: the consumer was
    told of the right even though the rest is missing. What arrives after the twelve months and fourteen days does not open
    an expired right again.
    For insurance contracts a day within this period is not enough: see `financialWithdrawalExcluded`. -/
def financialWithdrawalEnd (concluded : Date) (received : Option Date) (pensionOrLife toldOfRight : Bool) : Option Date :=
  match received with
  | some r =>
      if toldOfRight && decide ((concluded.addMonths 12).addDays 14 < r) then some ((concluded.addMonths 12).addDays 14)
      else some ((Date.max concluded r).addDays (if pensionOrLife then 30 else 14))
  | none => if toldOfRight then some ((concluded.addMonths 12).addDays 14) else none

/-- Services without this right.
    [DLGS:2005:206 art. 59-octies] «Il diritto di recesso non si applica: a) ai servizi finanziari ai consumatori»
    «il cui prezzo dipende da fluttuazioni del mercato finanziario che il professionista non e' in
    grado di controllare», but not the management of a portfolio «se gli investimenti non sono stati gia' avviati»; «alle
    polizze di assicurazione viaggio e bagagli o alle analoghe polizze assicurative a breve termine di durata inferiore a un
    mese»; «ai contratti interamente eseguiti da entrambe le parti su esplicita richiesta scritta del consumatore prima che
    quest'ultimo eserciti il suo diritto di recesso». An act of the Union with rules of its own on withdrawal goes first,
    «a detti specifici servizi finanziari si applicano soltanto le norme sul diritto di recesso di tale atto dell'Unione
    europea, salvo che sia diversamente disposto in tale atto dell'Unione europea»; so too for a period of reflection in its
    place, «solo le corrispondenti norme di tale atto dell'Unione europea si applicano a tali servizi finanziari specifici, salvo che
    sia diversamente disposto in tale atto dell'Unione europea».
    Not counted here: the further bars for insurance contracts, [DLGS:2005:209 art. 167-bis] «Il diritto di recesso dai contratti
    di assicurazione conclusi a distanza non puo' essere esercitato se», when payment was asked for within the period, or under a
    compulsory policy the loss happened in it. For insurance use `InsuranceContracts.distanceWithdrawal`. -/
def financialWithdrawalExcluded (marketPriced portfolioNotStarted shortTravelPolicy executedAtWrittenRequest : Bool) : Bool :=
  (marketPriced && !portfolioNotStarted) || shortTravelPolicy || executedAtWrittenRequest

/-- FINDING: art. 59-octies treats the consumer who was never told of the right unlike art. 53. Withdrawal from a distance
    sale then ends twelve months after the first period; for a financial service the text takes the last limit away and
    names no other end. -/
theorem financial_right_without_end (concluded : Date) (p : Bool) :
    financialWithdrawalEnd concluded none p false = none ∧
    Contract.withdrawalEnd ⟨false, concluded, none⟩ = (concluded.addDays 14).addMonths 12 := ⟨rfl, rfl⟩

/-- Greatest sum owed after withdrawal from a financial service.
    [DLGS:2005:206 art. 59-novies] «eccedere un importo proporzionale all'importanza del servizio gia' prestato in rapporto a tutte le
    prestazioni previste dal contratto a distanza», «Il consumatore non e' tenuto a pagare alcun importo se recede da un
    contratto di assicurazione», nothing either without proof that the consumer was «debitamente informato dell'importo dovuto»
    or if the service began «senza che vi fosse una preventiva richiesta del consumatore». -/
def owedForFinancialService (insurance informed requested : Bool) (price supplied total : Nat) : NatCents :=
  if insurance then 0 else owedForService requested informed price supplied total

/-- Refund by the trader within thirty days from the notice. The consumer has thirty days too, for what the trader paid,
    but from the day of the withdrawal.
    [DLGS:2005:206 art. 59-novies] «non oltre trenta giorni di calendario dalla data in cui il professionista riceve la
    comunicazione di recesso, tutti gli importi da questo versatigli in conformita' del contratto a distanza, ad eccezione
    dell'importo di cui al comma 1» -/
def financialRefundDue (noticeReceived : Date) : Date := noticeReceived.addDays 30

/-! ## Unfair terms -/

/-- The 22 terms presumed unfair, by letter of art. 33, paragraph 2. Two have an exception inside:
    [DLGS:2005:206 art. 33] «senza un ragionevole preavviso, tranne nel caso di giusta causa» (h), and «E' fatto salvo il disposto
    dell'articolo 1355 del codice civile» (v). -/
inductive Listed where
  /-- No or limited liability for death or injury of the consumer. -/
  | a
  /-- No or limited rights if the trader does not perform. -/
  | b
  /-- No set-off. -/
  | c
  /-- The consumer is bound, the trader only if he likes. -/
  | d
  /-- Deposit kept if the consumer withdraws, without the double if the trader does. -/
  | e
  /-- Manifestly excessive penalty. -/
  | f
  /-- Only the trader may withdraw, or keeps money for what was not performed. -/
  | g
  /-- The trader ends an open-ended contract without reasonable notice. -/
  | h
  /-- Notice against automatic renewal due too early. -/
  | i
  /-- Terms that the consumer could not know. -/
  | l
  /-- Change by the trader alone without a reason stated in the contract. -/
  | m
  /-- Price fixed on delivery. -/
  | n
  /-- Rise of the price without a right to withdraw if it is too high. -/
  | o
  /-- The trader alone judges conformity or interprets the contract. -/
  | p
  /-- Limited liability for promises of agents. -/
  | q
  /-- No refusal to perform while the trader does not. -/
  | r
  /-- Replacement of the trader by another, with less protection. -/
  | s
  /-- Forfeitures, limits on defences and proof, other courts, limits on contracts with third persons. -/
  | t
  /-- Court elsewhere than at the home of the consumer. -/
  | u
  /-- Condition that depends on the mere will of the trader. -/
  | v
  /-- Only one kind of body for settlement out of court. -/
  | v_bis
  /-- Settlement out of court made too difficult. -/
  | v_ter
  deriving DecidableEq, Repr

/-- [DLGS:2005:206 art. 36] «Sono nulle le clausole che, quantunque oggetto di trattativa, abbiano per
    oggetto o per effetto di: a) escludere o limitare la responsabilita' del professionista in caso di
    morte o danno alla persona del consumatore»; the three cases are letters a, b and l of the list.
    Reading adopted: letter b of art. 36, which speaks of the actions of the consumer only, covers all of letter b of
    art. 33, which speaks also of the rights; the other reading is that a negotiated limit of a right stands. -/
def Listed.alwaysVoid : Listed → Bool
  | .a | .b | .l => true
  | _ => false

structure Term where
  listed : Option Listed
  /-- Significant imbalance against the consumer, as assessed by the court. -/
  imbalance : Finding
  /-- Individually negotiated, as proved. -/
  negotiated : Finding
  /-- Repeats a provision of law or of an international convention. -/
  statutory : Bool
  /-- Defines the object or the price, in clear words. -/
  clearObjectOrPrice : Bool
  /-- A special law lets the contract contain this term, without itself laying down its content (so `statutory` is false). The
      case known here: a limit of the compensation for package travel, code of tourism, art. 43, paragraph 5. -/
  permittedBySpecialLaw : Bool

/-- The test of artt. 33 and 34, for a term on which no special law has a rule; from outside use `Term.unfair`.

    [DLGS:2005:206 art. 33] «si considerano vessatorie le clausole che, malgrado la buona fede, determinano
    a carico del consumatore un significativo squilibrio» and «Si presumono vessatorie fino a prova
    contraria le clausole che hanno per oggetto, o per effetto, di»
    [DLGS:2005:206 art. 34] «Non sono vessatorie le clausole che riproducono disposizioni di legge», «Non
    sono vessatorie le clausole o gli elementi di clausola che siano stati oggetto di trattativa
    individuale» and «incombe sul professionista l'onere di provare che le clausole […] siano stati oggetto
    di specifica trattativa con il consumatore». An unproved negotiation is therefore no negotiation. That burden is laid down
    for contracts on standard forms; Reading adopted: the same for the others, on which the article is silent. The
    derogations of art. 33, paragraphs 3–6, are applied before, by `Term.afterDerogation`. -/
private def Term.meetsTest (t : Term) : Prop :=
  t.statutory = false ∧ t.clearObjectOrPrice = false ∧ t.negotiated ≠ .established ∧
    if t.listed.isSome then t.imbalance ≠ .denied else t.imbalance = .established

private instance (t : Term) : Decidable t.meetsTest := by unfold Term.meetsTest; infer_instance

/-- Whether the term is unfair under artt. 33 and 34; `none` for a term that a special law permits, which is judged under that
    law (see `Term.void`). -/
def Term.unfair (t : Term) : Option Bool := if t.permittedBySpecialLaw then none else some (decide t.meetsTest)

/-- [DLGS:2005:206 art. 36] «Le clausole considerate vessatorie ai sensi degli articoli 33 e 34 sono nulle
    mentre il contratto rimane valido per il resto.»

    The three terms of `Listed.alwaysVoid` are void even if negotiated: [DLGS:2005:206 art. 36] «Sono nulle le clausole che,
    quantunque oggetto di trattativa». These words set aside the exception for negotiated terms; they do not mention the one for
    terms that repeat the law: [DLGS:2005:206 art. 34] «Non sono vessatorie le clausole che riproducono disposizioni di legge».
    Reading adopted: a limit of liability that repeats a provision of law (`statutory`) stands; the other reading is that art. 36,
    paragraph 2, voids it like any other.
    `none`: a special law permits the term. That is no repetition of the law, and the present articles do not say whether the
    permission prevails over them: the term is judged under the special law. For package travel that law answers itself:
    the code of tourism, art. 43, paragraph 5, lets the contract limit compensation (`PackageTravel.limitStands`), and its art.
    32 leaves to the present code only what it does not itself provide for. -/
def Term.void (t : Term) : Option Bool :=
  if t.permittedBySpecialLaw then none
  else some (t.listed.any Listed.alwaysVoid && !t.statutory || decide t.meetsTest)

/-- Contracts for which the list is relaxed. -/
inductive SpecialObject where
  /-- Financial services without a fixed term. -/
  | openEndedFinancial
  | financial
  /-- Securities, products priced by a stock index or a market rate, foreign currency and the like. -/
  | marketPriced
  /-- A clause that ties the price to an index. -/
  | indexClause
  deriving DecidableEq, Repr

/-- What the trader grants or observes. -/
structure Safeguards where
  justifiedReason : Bool
  /-- Immediate communication of the withdrawal or of the change. -/
  immediateNotice : Bool
  /-- Notice within a suitable time beforehand. -/
  noticeBefore : Bool
  consumerMayWithdraw : Bool
  /-- The index is allowed by law and the way in which the price varies is expressly described. -/
  lawfulAndDescribed : Bool

/-- Whether the law takes the term off the list. For a change without notice in a financial service letters n and o are
    lifted only for the rate of interest and other charges of the service.
    [DLGS:2005:206 art. 33] «puo', in deroga alle lettere h) e m) del comma 2: a) recedere, qualora vi sia un giustificato motivo,
    senza preavviso, dandone immediata comunicazione al consumatore; b) modificare, qualora sussista un giustificato motivo, le
    condizioni del contratto, preavvisando entro un congruo termine il consumatore, che ha diritto di recedere dal contratto»
    [DLGS:2005:206 art. 33] «puo' modificare, senza preavviso, sempreche' vi sia un giustificato motivo in deroga alle lettere n) e
    o) del comma 2, il tasso di interesse o l'importo di qualunque altro onere relativo alla prestazione finanziaria
    originariamente convenuti, dandone immediata comunicazione al consumatore che ha diritto di recedere dal contratto»
    [DLGS:2005:206 art. 33] «Le lettere h), m), n) e o) del comma 2 non si applicano ai contratti aventi ad oggetto valori mobiliari,
    strumenti finanziari ed altri prodotti o servizi il cui prezzo e' collegato alle fluttuazioni di un corso e di un indice di
    borsa o di un tasso di mercato finanziario non controllato dal professionista», «Le lettere n) e o) del comma 2 non si
    applicano alle clausole di indicizzazione dei prezzi, ove consentite dalla legge, a condizione che le modalita' di
    variazione siano espressamente descritte.» -/
def Listed.lifted (x : Listed) (o : SpecialObject) (g : Safeguards) : Bool :=
  match o, x with
  | .openEndedFinancial, .h => g.justifiedReason && g.immediateNotice
  | .openEndedFinancial, .m => g.justifiedReason && g.noticeBefore && g.consumerMayWithdraw
  | .openEndedFinancial, .n | .openEndedFinancial, .o | .financial, .n | .financial, .o =>
      g.justifiedReason && g.immediateNotice && g.consumerMayWithdraw
  | .marketPriced, .h | .marketPriced, .m | .marketPriced, .n | .marketPriced, .o => true
  | .indexClause, .n | .indexClause, .o => g.lawfulAndDescribed
  | _, _ => false

/-- The term as it is judged after the derogations: without the presumption, not without the general test.
    Reading adopted: a lifted letter only takes the presumption away; the other reading, for paragraphs 3 and 4, where the text
    says that the trader may do so, is that the term is fair. -/
def Term.afterDerogation (t : Term) (o : SpecialObject) (g : Safeguards) : Term :=
  { t with listed := t.listed.bind fun x => if x.lifted o g then none else some x }

/-- No derogation reaches the three terms that are always void. -/
theorem always_void_never_lifted (x : Listed) (h : x.alwaysVoid = true) (o : SpecialObject) (g : Safeguards) :
    x.lifted o g = false := by
  cases x <;> simp [Listed.alwaysVoid] at h <;> cases o <;> rfl

/-- A choice of the law of a country outside the Union.
    [DLGS:2005:206 art. 36] «E' nulla ogni clausola contrattuale che, prevedendo l'applicabilita' al contratto di una legislazione di un
    Paese extracomunitario, abbia l'effetto di privare il consumatore della protezione assicurata dal presente titolo, laddove
    il contratto presenti un collegamento piu' stretto con il territorio di uno Stato membro dell'Unione europea.»
    [DLGS:2005:206 art. 135-sexies] «una legislazione di uno Stato non appartenente all'Unione europea», «uno stretto collegamento con il
    territorio di uno Stato membro dell'Unione europea»: here a close link is enough, there it must be closer. -/
def foreignLawClauseVoid (outsideUnion deprivesOfProtection linkWithUnion : Bool) : Bool :=
  outsideUnion && deprivesOfProtection && linkWithUnion

/-- The list only helps the consumer: a term void without being listed is void when listed. -/
theorem list_never_hurts (t : Term) (x : Listed) (hn : t.listed = none) (h : t.void = some true) :
    Term.void { t with listed := some x } = some true := by
  unfold Term.void at *
  split at h
  · simp at h
  · rename_i hp
    simp only [hn, Option.any_none, Bool.false_and, Bool.false_or, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp [hn] at h4
    simp [hp, Term.meetsTest, h1, h2, h3, h4]

/-- Negotiation saves a listed term, except for the three that are void even if negotiated and do not repeat the law. -/
theorem negotiation_saves_iff (x : Listed) (i : Finding) (s o : Bool) :
    Term.void ⟨some x, i, .established, s, o, false⟩ = some true ↔ x.alwaysVoid = true ∧ s = false := by
  simp [Term.void, Term.meetsTest]

/-- A term that repeats a provision of law is never void as an unfair one, not even a limit of liability. -/
theorem statutory_never_void (t : Term) (h : t.statutory = true) : t.void ≠ some true := by
  simp [Term.void, Term.meetsTest, h]

/-- What a term is worth to the consumer, in cents, negative if it costs money; `none` if `Term.void` does not answer.
    [DLGS:2005:206 art. 36] «La nullita' opera soltanto a vantaggio del consumatore». -/
def worth (t : Term) (value : Int) : Option Int := t.void.map fun v => if v then max value 0 else value

/-- Nullity never harms the consumer, and the professional cannot use it to escape a term that favours
    the consumer. -/
theorem nullity_one_sided (t : Term) (v w : Int) (h : worth t v = some w) : v ≤ w ∧ (0 ≤ v → w = v) := by
  unfold worth at h
  cases hv : t.void with
  | none => simp [hv] at h
  | some b =>
    simp only [hv, Option.map_some, Option.some.injEq] at h
    subst h
    cases b
    · exact ⟨Int.le_refl _, fun _ => rfl⟩
    · exact ⟨Int.le_max_left _ _, fun k => Int.max_eq_left k⟩

/-- [DLGS:2005:206 art. 35] «In caso di dubbio sul senso di una clausola, prevale l'interpretazione piu'
    favorevole al consumatore.» Not in the action for an injunction: «La disposizione di cui al comma 2 non si applica nei casi
    di cui all'articolo 37.» The value of the first reading and of the others. -/
def interpreted (reading : Int) (others : List Int) : Int := others.foldl max reading

theorem interpreted_ge (r : Int) (rs : List Int) : ∀ x ∈ r :: rs, x ≤ interpreted r rs := by
  induction rs generalizing r with
  | nil => intro x hx; simp at hx; simp [interpreted, hx]
  | cons s rs ih =>
    intro x hx
    have m := ih (max r s) (max r s) (List.mem_cons_self ..)
    have e : interpreted r (s :: rs) = interpreted (max r s) rs := rfl
    rw [e]
    rcases List.mem_cons.1 hx with h | h
    · omega
    · rcases List.mem_cons.1 h with h | h
      · omega
      · exact ih (max r s) x (List.mem_cons_of_mem _ h)

/-! ## Delivery -/

/-- [DLGS:2005:206 art. 61] «Salva diversa pattuizione delle parti del contratto di vendita», «al piu' tardi entro trenta giorni
    dalla data di conclusione del contratto». Not modelled: art. 1187 of the Civil Code, on a last day that is a holiday. -/
def deliveryDue (concluded : Date) (agreed : Option Date) : Date := agreed.getD (concluded.addDays 30)

/-- [DLGS:2005:206 art. 61] «Se il termine supplementare cosi' concesso scade senza che i beni gli siano
    stati consegnati, il consumatore e' legittimato a risolvere il contratto, salvo il diritto al risarcimento dei
    danni» and «se non riceve in
    consegna il bene entro il termine pattuito con il professionista ovvero entro il termine di cui al comma
    1, il consumatore e' legittimato a risolvere immediatamente il contratto, salvo il diritto al
    risarcimento dei danni» if the professional refused, or
    the date was essential; so the term must have passed in these cases too. `extra` is the end of the supplementary period granted, if any. -/
def mayTerminateForDelay (due today : Date) (extra : Option Date) (refusedOrEssential : Bool) : Prop :=
  due < today ∧ (refusedOrEssential = true ∨ ∃ e, extra = some e ∧ e < today)

/-- Without a refusal or an essential date the consumer who grants no further period can never
    terminate under this article, however long the delay. The general rules stay open:
    [DLGS:2005:206 art. 61] «E' fatta salva la possibilita' per il consumatore di far valere i diritti di cui al Capo XIV del Titolo
    II del Libro IV del codice civile.» -/
theorem no_termination_without_notice (due today : Date) :
    ¬ mayTerminateForDelay due today none false := by simp [mayTerminateForDelay]

/-! ## Other rights under contracts with consumers -/

/-- Greatest surcharge for a means of payment. `bannedForPayments`: the payment falls under art. 3, paragraph 4, of D.Lgs.
    11/2010 (`PaymentServices.surchargeForbidden`), whose ban names no exception:
    [DLGS:2010:11 art. 3] «Il beneficiario non puo' applicare a carico del pagatore spese relative all'utilizzo di strumenti di
    pagamento.»
    `caseExpresslyProvided`: a law expressly allows a charge in this case. The article below, which refers to that ban, knows such
    cases but names none.
    [DLGS:2005:206 art. 62] «Ai sensi dell'articolo 3, comma 4, del decreto legislativo 27 gennaio 2010, n. 11, i professionisti
    non possono imporre ai consumatori, in relazione all'uso di determinati strumenti di pagamento, spese per l'uso di detti
    strumenti, ovvero nei casi espressamente stabiliti, tariffe che superino quelle sostenute dal professionista»
    `none`: such a case for a payment under the ban; the two articles then say different things and neither gives way in words.
    Reading adopted: art. 62 forbids the charge also where art. 3 does not reach (one of the two providers outside the Union,
    cheques); the other reading is that by its first words it reaches only as far as art. 3. -/
def surchargeLimit (bannedForPayments caseExpresslyProvided : Bool) (traderCost : NatCents) : Option NatCents :=
  if !caseExpresslyProvided then some 0 else if bannedForPayments then none else some traderCost

/-- Without a law that expressly allows it no surcharge is lawful, whatever the payment costs the trader. -/
theorem no_surcharge_without_law (banned : Bool) (cost : NatCents) : surchargeLimit banned false cost = some 0 := rfl

/-- Whether the consumer bears a loss of goods that the trader has to send, without fault of the seller.
    [DLGS:2005:206 art. 63] «si trasferisce al consumatore soltanto nel momento in cui quest'ultimo, o un terzo da lui designato e
    diverso dal vettore, entra materialmente in possesso dei beni», «qualora quest'ultimo sia stato scelto dal consumatore e tale
    scelta non sia stata proposta dal professionista, fatti salvi i diritti del consumatore nei confronti del vettore». -/
def riskOnConsumer (inPossession handedToCarrier carrierChosenByConsumer proposedByTrader : Bool) : Bool :=
  inPossession || (handedToCarrier && carrierChosenByConsumer && !proposedByTrader)

/-- [DLGS:2005:206 art. 64] «il consumatore non e' tenuto a pagare piu' della tariffa di base quando contatta il professionista,
    fermo restando il diritto dei fornitori dei servizi di comunicazione elettronica di applicare una tariffa per dette
    telefonate» -/
def callChargeOwed (asked basicTariff : NatCents) : NatCents := min asked basicTariff

/-- Whether an additional payment can be claimed back; `none` if consent is missing for another reason than a box already ticked,
    a case for which the article names no consequence.
    [DLGS:2005:206 art. 65] «chiede il consenso espresso del consumatore per qualsiasi pagamento supplementare oltre alla remunerazione
    concordata per l'obbligo contrattuale principale», «l'ha dedotto utilizzando opzioni prestabilite che il consumatore deve
    rifiutare per evitare il pagamento supplementare, il consumatore ha diritto al rimborso di tale pagamento» -/
def supplementRefundable (expressConsent presetOption : Bool) : Option Bool :=
  if expressConsent then some false else if presetOption then some true else none

/-- Whether the consumer may leave a service that was renewed automatically, at any time and at no cost, until the next expiry.
    [DLGS:2005:206 art. 65-bis] «Nei contratti di servizi stipulati a tempo determinato con clausola di rinnovo automatico, il
    professionista, trenta giorni prima della scadenza del contratto, e' tenuto ad avvisare il consumatore della data entro cui
    puo' inviare formale disdetta», «inviata per iscritto, tramite sms o altra modalita' telematica indicata dal consumatore, e la
    sua mancanza consente al consumatore, sino alla successiva scadenza del contratto, di recedere in qualsiasi momento senza
    spese».
    Reading adopted: a notice sent less than thirty days before the expiry counts as missing; the other reading is that only
    its complete absence does. -/
def mayLeaveRenewed (expiry : Date) (warned : Option Date) : Bool :=
  match warned with
  | none => true
  | some d => !decide (d.addDays 30 ≤ expiry)

/-- Whether a clause on the court stands in disputes under artt. 45–67: only the court of the consumer's home, if in Italy.
    [DLGS:2005:206 art. 66-bis] «la competenza territoriale inderogabile e' del giudice del luogo di residenza o di domicilio del
    consumatore, se ubicati nel territorio dello Stato» -/
def courtClauseStands (consumerHomeInItaly namesConsumersCourt : Bool) : Option Bool :=
  if namesConsumersCourt then some true else if consumerHomeInItaly then some false else none

/-- Whether a clause that takes away or limits the rights of artt. 45–67 binds the consumer: never.
    [DLGS:2005:206 art. 66-ter] «Eventuali clausole contrattuali che escludano o limitino, direttamente o indirettamente, i diritti
    derivanti dalle disposizioni delle Sezioni da I a IV del presente Capo, non vincolano il consumatore.»
    [DLGS:2005:206 art. 46] «non impediscono ai professionisti di offrire ai consumatori condizioni contrattuali piu' favorevoli» -/
def rightsClauseBinds (limitsRights : Bool) : Bool := !limitsRights

/-- What is owed for goods or services never asked for. [DLGS:2005:206 art. 66-quinquies] «Il consumatore e' esonerato dall'obbligo di
    fornire qualsiasi prestazione corrispettiva in caso di fornitura non richiesta», «l'assenza di una risposta da parte del
    consumatore in seguito a tale fornitura non richiesta non costituisce consenso» -/
def owedForSupply (requested : Bool) (price : NatCents) : NatCents := if requested then price else 0

/-- Performance by something else than what was agreed. [DLGS:2005:206 art. 66-quinquies] «Salvo consenso del consumatore, da esprimersi
    prima o al momento della conclusione del contratto, il professionista non puo' adempiere eseguendo una fornitura diversa da
    quella pattuita, anche se di valore e qualita' equivalenti o superiori.» -/
def substituteDischarges (consentByConclusion : Bool) : Bool := consentByConclusion

/-! ## Conformity of goods -/

structure Sale where
  concluded : Date
  delivered : Date
  /-- The goods were repaired as a remedy for a lack of conformity. -/
  repaired : Bool
  /-- Months of continuous supply of digital content or service under the contract; 0 if none. -/
  digitalMonths : Nat
  /-- For second-hand goods, the months to which the parties limited both the liability and the limitation of the action.
      A limit on only one of the two is not modelled. -/
  usedLimit : Option Nat

/-- Months from delivery in which a defect must show itself.
    [DLGS:2005:206 art. 133] «che si manifesta entro due anni da tale momento», «Se, ai sensi dell'articolo
    135-bis, comma 2, si effettua una riparazione come rimedio per rendere conformi i beni, il periodo di
    responsabilita' e' esteso una volta di dodici mesi», «Se il contratto prevede una fornitura continuativa
    per piu' di due anni, il venditore risponde di qualsiasi difetto di conformita' del contenuto digitale o
    del servizio digitale che si verifica o si manifesta nel periodo di tempo durante il quale il contenuto
    digitale o il servizio digitale deve essere fornito», «Nel caso di beni usati le parti possono limitare
    la durata della responsabilita' […] ad un periodo di tempo non inferiore ad un anno».

    By D.Lgs. 176/2026, art. 3, the extension holds for contracts made from 31 July 2026 on. Readings
    adopted: an agreement on used goods below one year is void and the full period applies; the extension
    is added also to the agreed period. For digital goods this is the period of the digital element. -/
def Sale.liabilityMonths (s : Sale) : Nat :=
  let full := max 24 s.digitalMonths
  let base := match s.usedLimit with
    | some m => if 12 ≤ m then min m full else full
    | none => full
  if s.repaired ∧ (⟨2026, 7, 31⟩ : Date) ≤ s.concluded then base + 12 else base

/-- Months from delivery in which the consumer may sue. [DLGS:2005:206 art. 133] «si prescrive, in ogni
    caso, nel termine di ventisei mesi dalla consegna del bene; il consumatore, che sia convenuto per
    l'esecuzione del contratto, puo' tuttavia far valere sempre i diritti di cui all'articolo 135-bis».
    Defects hidden with intent are not covered by the limit. An agreed limit below one year is void, as in
    `Sale.liabilityMonths`. -/
def Sale.actionMonths (s : Sale) : Nat :=
  match s.usedLimit with
  | some m => if 12 ≤ m then min m 26 else 26
  | none => 26

/-- No agreement brings the liability below one year, and a repair only lengthens it. -/
theorem liability_floor (s : Sale) :
    12 ≤ s.liabilityMonths ∧ Sale.liabilityMonths { s with repaired := false } ≤ s.liabilityMonths := by
  simp only [Sale.liabilityMonths]
  cases s.usedLimit <;> simp <;> (repeat' split) <;> omega

/-- FINDING: the liability has outgrown the action. Whenever the period of liability is longer than the
    limitation period, there are days on which the seller answers for a new defect but the consumer can no
    longer sue, unless the seller hid the defect with intent. -/
theorem liability_without_action (s : Sale) (hr : Real s.delivered)
    (h : s.actionMonths < s.liabilityMonths) :
    ∃ day, s.delivered.addMonths s.actionMonths < day ∧ day ≤ s.delivered.addMonths s.liabilityMonths :=
  ⟨_, addMonths_strict s.delivered hr h, Date.le_refl _⟩

/-- The two cases. After a repair the new extension takes the liability to 36 months, and nothing was done
    to the limitation of 26 months; with a digital service of five years a defect of the
    fourth year is covered for a consumer who is sued for the price, but not for one who sues.
    [DLGS:2005:206 art. 133] «si prescrive, in ogni caso, nel termine di ventisei mesi» -/
theorem liability_without_action_cases :
    (let s : Sale := ⟨⟨2026, 9, 1⟩, ⟨2026, 9, 10⟩, true, 0, none⟩
     s.liabilityMonths = 36 ∧ s.actionMonths = 26) ∧
    (let s : Sale := ⟨⟨2026, 9, 1⟩, ⟨2026, 9, 10⟩, false, 60, none⟩
     s.liabilityMonths = 60 ∧ s.actionMonths = 26) := by decide

/-- For an ordinary sale without repair the consumer has two months left after the last covered day. -/
theorem ordinary_sale_margin (c d : Date) (hr : Real d) :
    d.addMonths (Sale.liabilityMonths ⟨c, d, false, 0, none⟩) <
      d.addMonths (Sale.actionMonths ⟨c, d, false, 0, none⟩) :=
  addMonths_strict d hr (by simp [Sale.liabilityMonths, Sale.actionMonths])

/-- Who must prove whether the defect was there at delivery. [DLGS:2005:206 art. 135] «Salvo prova contraria, si presume che
    qualsiasi difetto di conformita' che si manifesta entro un anno dal momento in cui il bene e' stato
    consegnato esistesse gia' a tale data, a meno che tale ipotesi sia incompatibile con la natura del bene
    o con la natura del difetto di conformita'»; for continuous digital supply «l'onere della prova […]
    spetta al venditore per qualsiasi difetto di conformita' che si manifesta entro il termine indicato da
    tale articolo». -/
def sellerHasBurden (s : Sale) (digitalElement incompatible : Bool) (shown : Date) : Prop :=
  if digitalElement = true ∧ 0 < s.digitalMonths then
    shown ≤ s.delivered.addMonths (max 24 s.digitalMonths)
  else incompatible = false ∧ shown ≤ s.delivered.addMonths 12

/-- The presumption is never idle: a defect that profits from it falls within the period of liability of
    every sale, second-hand goods included. -/
theorem presumption_within_liability (s : Sale) (hr : Real s.delivered) (x : Bool) (shown : Date)
    (h : sellerHasBurden s false x shown) : shown ≤ s.delivered.addMonths s.liabilityMonths := by
  simp [sellerHasBurden] at h
  exact Date.le_trans h.2 (addMonths_mono s.delivered hr (liability_floor s).1)

/-- [DLGS:2005:206 art. 135-quater] «La riduzione del prezzo e' proporzionale alla diminuzione di valore del
    bene ricevuto dal consumatore rispetto al valore che avrebbe avuto se fosse stato conforme.» The price
    after the reduction, rounded down. -/
def reducedPrice (price actualValue conformingValue : NatCents) : NatCents :=
  price * min actualValue conformingValue / conformingValue

/-- The reduced price is never above the price, and worthless goods cost nothing. -/
theorem reducedPrice_bounds (p a c : NatCents) :
    reducedPrice p a c ≤ p ∧ reducedPrice p 0 c = 0 := by
  constructor
  · unfold reducedPrice
    rcases Nat.eq_zero_or_pos c with z | z
    · simp [z]
    · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm c]; exact Nat.mul_le_mul_left p (Nat.min_le_right a c))
  · simp [reducedPrice]

/-- [DLGS:2005:206 art. 135-bis] «Il consumatore non ha il diritto di risolvere il contratto se il difetto
    di conformita' e' solo di lieve entita'. L'onere della prova della lieve entita' del difetto e' a carico
    del venditore.» `secondary` says that one of the cases of paragraph 4 is there (no repair, a new
    defect, a grave defect, a refusal). -/
def mayTerminateSale (secondary : Bool) (minor : Finding) : Bool := secondary && minor != .established

/-- A price reduction needs only `secondary`; doubt about the gravity of the defect does not bar
    termination. -/
theorem doubt_favours_consumer : mayTerminateSale true .unassessed = true := by decide

/-! ## Agreements about conformity -/

/-- Whether a sale is under artt. 128–135-septies. `usedAtAuctionWithWarning`: second-hand goods sold at a public auction with clear
    and complete information that these rules do not apply. Second-hand goods are covered only for defects that do not come
    from normal use, [DLGS:2005:206 art. 128] «tenuto conto del tempo del pregresso utilizzo»; not modelled.
    [DLGS:2005:206 art. 128] «sono equiparati i contratti di permuta e di somministrazione nonche' quelli di appalto, d'opera e tutti
    gli altri contratti comunque finalizzati alla fornitura di beni da fabbricare o produrre»
    [DLGS:2005:206 art. 128] «Le disposizioni del presente capo non si applicano ai contratti di fornitura di un contenuto digitale o
    di un servizio digitale», «Le disposizioni del presente capo non si applicano inoltre: a) al supporto materiale che funge
    esclusivamente da vettore del contenuto digitale; b) ai beni oggetto di vendita forzata», «anche nel caso in cui siano venduti
    in aste pubbliche qualora non siano state messe a disposizione dei consumatori informazioni chiare e complete circa
    l'inapplicabilita' delle disposizioni del presente capo» -/
def conformityRulesApply (goodsFromTraderToConsumer digitalOnly forcedSale usedAtAuctionWithWarning : Bool) : Bool :=
  goodsFromTraderToConsumer && !digitalOnly && !forcedSale && !usedAtAuctionWithWarning

/-- Whether a feature below the objective standard of art. 129(3) is a lack of conformity.
    [DLGS:2005:206 art. 129] «Il venditore fornisce al consumatore beni che soddisfano i requisiti di cui ai commi 2 e 3, nonche' le
    previsioni degli articoli 130 e 131 in quanto compatibili, fatto salvo quanto previsto dall'articolo 132.»
    [DLGS:2005:206 art. 129] «essere idoneo agli scopi per i quali si impiegano di norma beni dello stesso tipo»
    [DLGS:2005:206 art. 130] «il consumatore era stato specificamente informato del fatto che una caratteristica particolare del bene si
    discostava dai requisiti oggettivi di conformita' previsti da tali norme e il consumatore ha espressamente e separatamente
    accettato tale scostamento al momento della conclusione del contratto di vendita». A clause like "sold as seen" among the
    general terms is therefore not enough. -/
def deviationCounts (belowStandard specificallyInformed separatelyAccepted : Bool) : Bool :=
  belowStandard && !(specificallyInformed && separatelyAccepted)

/-- [DLGS:2005:206 art. 131] «e' stata eseguita dal venditore o sotto la sua responsabilita'», «l'errata installazione dipende da
    carenze nelle istruzioni di installazione fornite dal venditore»: a wrong installation as a defect of the goods. -/
def wrongInstallationCounts (partOfSaleDoneBySeller doneByConsumer badInstructions : Bool) : Bool :=
  partOfSaleDoneBySeller || (doneByConsumer && badInstructions)

/-- Repair or replacement as the consumer chooses; the text sets two limits.
    [DLGS:2005:206 art. 135-bis] «il consumatore puo' scegliere tra riparazione e sostituzione, purche' il rimedio prescelto non sia
    impossibile o, rispetto al rimedio alternativo, non imponga al venditore costi sproporzionati»
    [DLGS:2005:206 art. 135-ter] «a titolo gratuito» -/
def chosenRemedyDue (impossible disproportionate : Bool) : Bool := !impossible && !disproportionate

/-- An agreement that takes away or limits, to the harm of the consumer, the rights in conformity. `allowed`: one that these articles
    themselves allow, as art. 133(4) (`usedLimitStands`) and art. 130(4).
    [DLGS:2005:206 art. 135-sexies] «Salvo quanto altrimenti disposto dal presente capo, e' nullo ogni patto, anteriore alla
    comunicazione al venditore del difetto di conformita', volto ad escludere o limitare a danno del consumatore, anche in modo
    indiretto, i diritti riconosciuti dal presente capo. La nullita' puo' essere fatta valere solo dal consumatore e puo'
    essere rilevata d'ufficio dal giudice.» -/
def conformityWaiverVoid (beforeNoticeOfDefect harmsConsumer allowed : Bool) : Bool :=
  beforeNoticeOfDefect && harmsConsumer && !allowed

/-- A settlement after the defect was notified is free; the same words in the contract of sale are void. -/
theorem waiver_only_after_notice :
    conformityWaiverVoid false true false = false ∧ conformityWaiverVoid true true false = true := ⟨rfl, rfl⟩

/-- Whether a limit of `months` to the liability of the seller stands: only for second-hand goods, and not below one year.
    For goods without a continuous digital supply of more than two years: there the full period is longer than 24 months.
    [DLGS:2005:206 art. 133] «Nel caso di beni usati le parti possono limitare la durata della responsabilita' di cui ai commi 1 e 2 e
    il termine di prescrizione di cui al comma 3 ad un periodo di tempo non inferiore ad un anno.» -/
def usedLimitStands (secondHand : Bool) (months : Nat) : Bool := decide (24 ≤ months) || (secondHand && decide (12 ≤ months))

/-- A limit that stands is what `Sale.liabilityMonths` applies to a sale without repair. -/
theorem used_limit_applied (c d : Date) (g m : Nat) (h : usedLimitStands true m = true) :
    Sale.liabilityMonths ⟨c, d, false, g, some m⟩ = min m (max 24 g) := by
  have : 12 ≤ m := by simp [usedLimitStands] at h; omega
  simp [Sale.liabilityMonths, this]

/-- Months of a guarantee offered beyond the law: the advertisement binds if it is better, unless corrected in time.
    [DLGS:2005:206 art. 135-quinquies] «Se le condizioni stabilite nella dichiarazione di garanzia convenzionale sono meno vantaggiose per il
    consumatore rispetto alle condizioni stabilite nella relativa pubblicita', la garanzia convenzionale vincola secondo le
    condizioni stabilite nella pubblicita' relativa alla garanzia convenzionale, a meno che la pubblicita' associata sia stata
    corretta prima della conclusione del contratto», «fatte salve eventuali altre disposizioni applicabili del diritto
    dell'Unione o nazionale», and a declaration without the required contents still binds: «non pregiudica l'efficacia vincolante
    della garanzia convenzionale per il garante». -/
def guaranteeMonths (declared : Nat) (advertised : Option Nat) (corrected : Bool) : Nat :=
  if corrected then declared else max declared (advertised.getD 0)

/-- Last day on which the final seller can turn to the one responsible in the chain.
    [DLGS:2005:206 art. 134] «puo' agire in regresso, entro un anno dall'esecuzione della prestazione, nei confronti del soggetto o dei
    soggetti responsabili» -/
def recourseBy (performed : Date) : Date := plainExpiry performed (.years 1)

/-! ## Sanctions of the competition authority -/

/-- Lowest and highest fine for an unfair commercial practice, and through art. 66 for a breach of the
    rules on withdrawal. For the practices of art. 21(3) and (4) the least fine is 50 000 euros: `CommercialPractices.leastFine`.
    [DLGS:2005:206 art. 27] «una sanzione amministrativa pecuniaria da 5.000 euro a
    10.000.000 euro» -/
def ordinaryFine : NatCents × NatCents := (euros 5000, euros 10000000)

/-- [DLGS:2005:206 art. 27] «l'importo massimo della sanzione irrogata dall'Autorita' e' pari al 4 per cento
    del fatturato annuo del professionista realizzato in Italia ovvero negli Stati membri dell'Unione
    europea interessati» and «Qualora le informazioni sul fatturato annuo non siano disponibili, l'importo
    massimo della sanzione irrogata dall'Autorita' e' pari a 2.000.000 di euro»: infringements across
    several Member States under Regulation (EU) 2017/2394, art. 21. -/
def crossBorderMaximum : Option NatCents → NatCents
  | some turnover => applyBpsFloor turnover 400
  | none => euros 2000000

/-- FINDING: the coordinated cases across Member States have a lower maximum than the others for every professional
    with a turnover below 250 million euros, or whose turnover is not known. Below 125 000 euros of
    turnover the maximum is even less than the ordinary minimum of 5 000 euros; which of the two then holds is not said. -/
theorem cross_border_is_milder (turnover : NatCents) :
    (crossBorderMaximum (some turnover) < ordinaryFine.2 ↔ turnover < euros 250000000) ∧
    crossBorderMaximum none < ordinaryFine.2 ∧
    (crossBorderMaximum (some turnover) < ordinaryFine.1 ↔ turnover < euros 125000) := by
  simp only [crossBorderMaximum, ordinaryFine, applyBpsFloor, euros, NatCents] at *; omega

end ItalianLaw.Business.Consumers
