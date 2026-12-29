import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Contracts with banks

Form, prices and their replacement, commissions on credit lines, change by the bank alone, statements, interest, withdrawal,
transfer of a loan to another lender; land credit; framework contracts for payment services and payment accounts; clauses that
depart from the law. *Testo unico bancario* (D.Lgs. 385/1993), title VI.

Beside this module: the bank contracts of the Civil Code are in `BankOperations.lean`; the rate that replaces a missing or void
one is `Finance.BillRates.onLoan` and `onDeposit`; growth of a debt with and without authorized capitalization is in
`Finance.simpleInterest` and `compoundDebt`; the ban on charges for early repayment of home loans is
`Loan.earlyRepaymentChargeStands`; the term to divide a building loan is `RealEstate.loanDivisionBy`.
`Finance.rateAfterChange` takes as an input what `Change.binds` decides here. Credit to consumers has rules of its own in
`ConsumerCredit.lean`: [DLGS:1993:385 art. 115] «Le disposizioni del presente capo, a meno che siano espressamente richiamate, non
si applicano ai contratti di credito disciplinati dai capi I-bis e II e ai servizi di pagamento disciplinati dal capo II-bis.»

    COVERS DLGS:1993:385 38, 39, 40, 40-bis, 41, 115, 116, 117, 117-bis, 118, 118-bis, 119, 120, 120-bis, 120-ter, 120-quater
    COVERS DLGS:1993:385 126-bis, 126-quater, 126-quinquies, 126-sexies, 126-septies, 126-octies, 126-novies, 126-decies
    COVERS DLGS:1993:385 126-undecies, 126-duodecies, 126-terdecies, 126-quaterdecies, 126-quinquiesdecies, 126-sexiesdecies
    COVERS DLGS:1993:385 126-septiesdecies, 126-octiesdecies, 126-noviesdecies, 126-vicies, 126-viciessemel, 126-viciesbis
    COVERS DLGS:1993:385 126-viciester, 126-viciesquater, 126-viciesquinquies, 126-viciessexies, 127, 127-bis, 127-ter
    COVERS DLGS:1993:385 128, 128-bis, 128-ter
    LEFT OUT DLGS:1993:385 38: definition of land credit; the greatest loan by value is set by the Bank of Italy
    LEFT OUT DLGS:1993:385 39: entries in the land register, order of preference and division of a loan (see Civil/RealEstate)
    LEFT OUT DLGS:1993:385 40-bis: how the mortgage is cancelled from the register; only its end is modelled
    LEFT OUT DLGS:1993:385 41: enforcement on land under a land credit
    LEFT OUT DLGS:1993:385 116: publicity; that prices are advertised is an input
    LEFT OUT DLGS:1993:385 120: cheques drawn abroad and terms shorter than those of the law, set by the authorities
    LEFT OUT DLGS:1993:385 120-ter: already in Civil/Loan.lean
    LEFT OUT DLGS:1993:385 120-quater: registration, tax reliefs and the recourse of one lender against the other
    LEFT OUT DLGS:1993:385 126-quater, 126-undecies, 126-duodecies, 126-terdecies, 126-quaterdecies: information and comparison
    LEFT OUT DLGS:1993:385 126-octies: currency of payment as agreed, and information on conversion
    LEFT OUT DLGS:1993:385 126-decies: scope and definitions of the chapter on payment accounts
    LEFT OUT DLGS:1993:385 126-quinquiesdecies: steps of the transfer of an account; only its term is modelled here, the steps are in `Business.CustodyOfSecurities`
    LEFT OUT DLGS:1993:385 126-octiesdecies: help in opening an account in another member state
    LEFT OUT DLGS:1993:385 126-viciessemel, 126-viciesbis, 126-viciesquater: operations and fee of the basic account, set by decree
    LEFT OUT DLGS:1993:385 126-viciesquinquies, 126-viciessexies: information and financial education
    LEFT OUT DLGS:1993:385 127-ter: refers to art. 124-bis on automated assessment of the client
    LEFT OUT DLGS:1993:385 128, 128-bis, 128-ter: controls, settlement out of court and orders of the Bank of Italy
-/

namespace ItalianLaw.Business.BankContracts

open ItalianLaw.Core

/-! ## Form and price -/

/-- Whether the form of the contract is observed. Nullity helps only the client (`nullityInvokedBy`).
    [DLGS:1993:385 art. 117] «I contratti sono redatti per iscritto e un esemplare e' consegnato ai clienti. 2. Il CICR puo'
    prevedere che, per motivate ragioni tecniche, particolari contratti possano essere stipulati in altra forma. 3. Nel caso di
    inosservanza della forma prescritta il contratto e' nullo.»
    [DLGS:1993:385 art. 117] «La Banca d'Italia puo' prescrivere che determinati contratti, individuati attraverso una
    particolare denominazione o sulla base di specifici criteri qualificativi, abbiano un contenuto tipico determinato. I
    contratti difformi sono nulli.» Reading adopted: the delivery of a copy is a duty and no part of the form; the other reading
    is that a written contract of which the client got no copy is void too. The same rules hold for the framework contract on
    payment services:
    [DLGS:1993:385 art. 126-quinquies] «Ai contratti quadro si applica l'articolo 117, commi 1, 2, 3, 4, 6 e 7». -/
def contractValid (written otherFormAdmitted departsFromPrescribedContent : Bool) : Bool :=
  (written || otherFormAdmitted) && !departsFromPrescribedContent

/-- Whether a clause on a rate, a price or a condition is void. `worseThanAdvertised`: less favourable to the client.
    [DLGS:1993:385 art. 117] «Sono nulle e si considerano non apposte le clausole contrattuali di rinvio agli usi per la
    determinazione dei tassi di interesse e di ogni altro prezzo e condizione praticati nonche' quelle che prevedono tassi,
    prezzi e condizioni piu' sfavorevoli per i clienti di quelli pubblicizzati.» -/
def priceClauseVoid (refersToUsage worseThanAdvertised : Bool) : Bool := refersToUsage || worseThanAdvertised

/-- A price, other than a rate of interest, that the bank asks for an operation. -/
structure Price where
  /-- As written in the contract; `none`: not stated, or only by reference to usage. -/
  agreed : Option NatCents
  /-- As advertised for the class of operations, when the contract was made and when the service is rendered. -/
  advertisedAtContract : Option NatCents
  advertisedAtOperation : Option NatCents

/-- Price that replaces a missing or void one.
    [DLGS:1993:385 art. 117] «gli altri prezzi e condizioni pubblicizzati per le corrispondenti categorie di operazioni e
    servizi al momento della conclusione del contratto o, se piu' favorevoli per il cliente, al momento in cui l'operazione e'
    effettuata o il servizio viene reso; in mancanza di pubblicita' nulla e' dovuto» -/
def Price.replacement (p : Price) : NatCents :=
  match p.advertisedAtContract, p.advertisedAtOperation with
  | some a, some b => min a b
  | some a, none => a
  | none, some b => b
  | none, none => 0

/-- Price owed. [DLGS:1993:385 art. 117] «I contratti indicano il tasso d'interesse e ogni altro prezzo e condizione praticati,
    inclusi, per i contratti di credito, gli eventuali maggiori oneri in caso di mora.» [DLGS:1993:385 art. 117] «In caso di
    inosservanza del comma 4 e nelle ipotesi di nullita'» the replacement applies. The agreed price is compared with the one
    advertised when the contract was made; the paragraph on void clauses names no date. -/
def Price.owed (p : Price) : NatCents :=
  match p.agreed with
  | none => p.replacement
  | some x => match p.advertisedAtContract with
    | some a => if a < x then p.replacement else x
    | none => x

/-- The client never pays more than was advertised at the time of the contract. -/
theorem owed_le_advertised (p : Price) (a : NatCents) (h : p.advertisedAtContract = some a) : p.owed ≤ a := by
  have r : p.replacement ≤ a := by
    unfold Price.replacement; rw [h]
    cases p.advertisedAtOperation with
    | none => exact Nat.le_refl _
    | some b => exact Nat.min_le_left _ _
  unfold Price.owed
  split
  · exact r
  · rw [h]; dsimp only
    split
    · exact r
    · rename_i k; exact Nat.le_of_not_lt k

/-- A price that is neither in the contract nor advertised is not owed. -/
theorem silent_price_nothing : Price.owed ⟨none, none, none⟩ = 0 := rfl

/-! ## Commissions on credit lines and on overdrafts -/

/-- Whether the clause on the commission for a credit line stands. The article voids a clause beyond the limit; it does not say
    that the commission is reduced to it. `allInclusive`: the only charge beside the interest on the sums drawn.
    [DLGS:1993:385 art. 117-bis] «I contratti di apertura di credito possono prevedere, quali unici oneri a carico del cliente,
    una commissione onnicomprensiva, calcolata in maniera proporzionale rispetto alla somma messa a disposizione del cliente e
    alla durata dell'affidamento, e un tasso di interesse debitore sulle somme prelevate.»
    [DLGS:1993:385 art. 117-bis] «non puo' superare lo 0,5 per cento, per trimestre, della somma messa a disposizione del
    cliente»
    [DLGS:1993:385 art. 117-bis] «Le clausole che prevedono oneri diversi o non conformi rispetto a quanto stabilito nei commi 1
    e 2 sono nulle. La nullita' della clausola non comporta la nullita' del contratto.» -/
def creditCommissionStands (allInclusive proportional : Bool) (perQuarter : BasisPoints) : Bool :=
  allInclusive && proportional && decide (perQuarter ≤ 50)

/-- Whether the clause on an overdraft stands: only a commission for a quick inquiry and interest on the overdraft.
    [DLGS:1993:385 art. 117-bis] «una commissione di istruttoria veloce determinata in misura fissa, espressa in valore
    assoluto, commisurata ai costi e un tasso di interesse debitore sull'ammontare dello sconfinamento» -/
def overdraftCommissionStands (onlyCharge fixedSum commensurateToCosts : Bool) : Bool :=
  onlyCharge && fixedSum && commensurateToCosts

/-- Whether a household is free from that commission for this overdraft. `alreadyUsed`: it was free once in this quarter.
    [DLGS:1993:385 art. 117-bis] «non si applica alle famiglie consumatrici titolari di conto corrente, nel caso di
    sconfinamenti pari o inferiori a 500 euro in assenza di affidamento ovvero oltre il limite di fido, per un solo periodo, per
    ciascun trimestre bancario, non superiore alla durata di sette giorni consecutivi» More cases may be laid down by the
    authorities. -/
def householdFree (overdraft : NatCents) (consecutiveDays : Nat) (alreadyUsed : Bool) : Bool :=
  decide (overdraft ≤ euros 500) && decide (consecutiveDays ≤ 7) && !alreadyUsed

/-! ## Change of the conditions by the bank alone -/

/-- A change of a contract for a duration, made by the bank. -/
structure Change where
  openEnded : Bool
  /-- The client is a consumer or a micro-enterprise. -/
  protectedClient : Bool
  /-- The clause that allows changes was specifically approved by the client. -/
  clauseApproved : Bool
  justifiedReason : Finding
  /-- The clause changed is on the rate of interest. -/
  onInterest : Bool
  /-- The rate changes on specific events and conditions fixed beforehand in the contract, by a clause expressly approved, and
      the contract was not already running when D.L. 70/2011, which allowed this, came into force. -/
  onEventsFixedBefore : Bool
  /-- Sent in writing, or on another durable medium that the client had accepted, with the prescribed heading. -/
  noticeInForm : Bool
  noticed : Date
  effective : Date
  unfavourable : Bool

/-- Whether the contract may give the bank this power, the justified reason apart.
    [DLGS:1993:385 art. 118] «Nei contratti a tempo indeterminato puo' essere convenuta, con clausola approvata specificamente
    dal cliente, la facolta' di modificare unilateralmente i tassi, i prezzi e le altre condizioni previste dal contratto
    qualora sussista un giustificato motivo. Negli altri contratti di durata la facolta' di modifica unilaterale puo' essere
    convenuta esclusivamente per le clausole non aventi ad oggetto i tassi di interesse, sempre che sussista un giustificato
    motivo.»
    [DLGS:1993:385 art. 118] «Se il cliente non e' un consumatore ne' una micro-impresa», «nei contratti di durata diversi da
    quelli a tempo indeterminato di cui al comma 1 del presente articolo possono essere inserite clausole, espressamente
    approvate dal cliente, che prevedano la possibilita' di modificare i tassi di interesse al verificarsi di specifici eventi e
    condizioni, predeterminati nel contratto»
    [DLGS:1993:385 art. 118] «non si applicano ai contratti in corso alla data di entrata in vigore del presente decreto. Le modifiche
    introdotte ai contratti in corso alla predetta data sono inefficaci» -/
def Change.powerValid (c : Change) : Bool :=
  c.clauseApproved && (c.openEnded || !c.onInterest || (!c.protectedClient && c.onEventsFixedBefore))

/-- Whether the change binds the client who does not withdraw; `none` while the reason is not assessed. A favourable change
    binds the bank in any case. Reading adopted: a justified reason is needed also for a change of the rate on events fixed
    beforehand; the other reading is that these events take its place.
    [DLGS:1993:385 art. 118] «"Proposta di modifica unilaterale del contratto", con preavviso minimo di due mesi, in forma
    scritta o mediante altro supporto durevole preventivamente accettato dal cliente»
    [DLGS:1993:385 art. 118] «Le variazioni contrattuali per le quali non siano state osservate le prescrizioni del presente
    articolo sono inefficaci, se sfavorevoli per il cliente.» Not modelled, as no consequence is named: after decisions of
    monetary policy the rates owed by the client and those owed to him change together,
    [DLGS:1993:385 art. 118] «con modalita' tali da non recare pregiudizio al cliente». -/
def Change.binds (c : Change) : Option Bool :=
  if !c.unfavourable then some true
  else if c.powerValid && c.noticeInForm && decide (plainExpiry c.noticed (.months 2) ≤ c.effective)
    then c.justifiedReason.decide true false
  else some false

/-- Whether a client who withdraws on `today` leaves without expense and with the old conditions.
    [DLGS:1993:385 art. 118] «La modifica si intende approvata ove il cliente non receda, senza spese, dal contratto entro la
    data prevista per la sua applicazione. In tale caso, in sede di liquidazione del rapporto, il cliente ha diritto
    all'applicazione delle condizioni precedentemente praticate.» -/
def Change.mayLeaveFree (c : Change) (today : Date) : Bool := decide (today ≤ c.effective)

/-- In a loan for a fixed term the rate cannot be raised against a consumer, whatever he signed and whatever the reason. -/
theorem fixed_term_rate_safe (c : Change) (h1 : c.openEnded = false) (h2 : c.protectedClient = true) (h3 : c.onInterest = true)
    (h4 : c.unfavourable = true) : c.binds = some false := by
  simp [Change.binds, Change.powerValid, h1, h2, h3, h4]

/-- What becomes of the rate when the reference index changes materially or ends. -/
inductive IndexOutcome where
  /-- The new index named in the contract or in the published plan. -/
  | newIndex
  | conditionsAsBefore
  /-- Index defined under Regulation (EU) 2016/1011, or, if there is none, the replacement rate of art. 117(7). -/
  | legalSubstitute
  deriving DecidableEq, Repr

/-- `told`: day on which the client was told in the prescribed form, `received` the same day at the client. Art. 118 does not
    apply: no justified reason and no two months of notice beforehand.
    [DLGS:1993:385 art. 118-bis] «Le clausole contrattuali aventi a oggetto i tassi di interesse consentono di individuare,
    anche per rinvio ai piani di cui al comma 1, le modifiche all'indice di riferimento o l'indice sostitutivo»
    [DLGS:1993:385 art. 118-bis] «sono comunicati al cliente entro trenta giorni», «La modifica si intende approvata ove il
    cliente non receda, senza spese, dal contratto entro due mesi dalla ricezione della comunicazione.»
    [DLGS:1993:385 art. 118-bis] «Le modifiche o la sostituzione dell'indice di riferimento per le quali non siano state
    osservate le prescrizioni del presente articolo sono inefficaci. In caso di inefficacia, si applica l'indice sostitutivo
    definito ai sensi del regolamento (UE) 2016/1011. Ove non sia definito tale indice, si applica il tasso previsto
    dall'articolo 117, comma 7, lettera a)», «Non si applica l'articolo 118.» -/
def afterIndexChange (clauseNamesSubstitute : Bool) (event : Date) (told : Option Date) (withdrew : Option Date) : IndexOutcome :=
  match told with
  | none => .legalSubstitute
  | some t =>
    if clauseNamesSubstitute && decide (t ≤ plainExpiry event (.days 30)) then
      match withdrew with
      | some w => if w ≤ plainExpiry t (.months 2) then .conditionsAsBefore else .newIndex
      | none => .newIndex
    else .legalSubstitute

/-! ## Statements, documents, interest -/

/-- Whether a statement counts as approved on `today`.
    [DLGS:1993:385 art. 119] «In mancanza di opposizione scritta da parte del cliente, gli estratti conto e le altre
    comunicazioni periodiche alla clientela si intendono approvati trascorsi sessanta giorni dal ricevimento.» It is sent once a
    year or, if the client chooses, more often. -/
def statementApproved (received today : Date) (objectedInWriting : Option Date) : Bool :=
  decide (plainExpiry received (.days 60) < today) &&
    match objectedInWriting with
    | some o => decide (plainExpiry received (.days 60) < o)
    | none => true

/-- Last day for the copies of documents on single operations; `none`: the operation is more than ten years old.
    [DLGS:1993:385 art. 119] «hanno diritto di ottenere, a proprie spese, entro un congruo termine e comunque non oltre novanta
    giorni, copia della documentazione inerente a singole operazioni poste in essere negli ultimi dieci anni. Al cliente possono
    essere addebitati solo i costi di produzione di tale documentazione.» Reading adopted: the ten years are counted back from
    the request. -/
def copiesBy (operation requested : Date) : Option Date :=
  if requested ≤ plainExpiry operation (.years 10) then some (civilExpiry requested (.days 90)) else none

inductive Cheque where
  | bankersSameBank
  | personalSameBank
  | bankers
  | personal
  deriving DecidableEq, Repr

/-- Working days after the payment into the account from which a cheque bears interest. The sum is available within four.
    [DLGS:1993:385 art. 120] «dal giorno in cui e' effettuato il versamento, per gli assegni circolari emessi dalla stessa banca
    e per gli assegni bancari tratti sulla stessa banca», «dal giorno lavorativo successivo al versamento, se si tratta di
    assegni circolari emessi da una banca insediata in Italia, e dal terzo giorno lavorativo successivo al versamento, se si
    tratta di assegni bancari tratti su una banca insediata in Italia»
    [DLGS:1993:385 art. 120] «entro i quattro giorni lavorativi successivi al versamento» -/
def Cheque.valueDays : Cheque → Nat
  | .bankersSameBank | .personalSameBank => 0
  | .bankers => 1
  | .personal => 3

/-- Every cheque bears interest before its sum has to be available. -/
theorem interest_before_availability (c : Cheque) : c.valueDays < 4 := by cases c <;> decide

/-- Day on which interest owed on a credit line or overdraft that accrued in `year` can be claimed. `closed`: end of the
    relation in that year.
    [DLGS:1993:385 art. 120] «gli interessi debitori sono conteggiati al 31 dicembre e divengono esigibili il 1º marzo dell'anno
    successivo a quello in cui sono maturati; nel caso di chiusura definitiva del rapporto, gli interessi sono immediatamente
    esigibili» -/
def debitInterestPayable (year : Int) (closed : Option Date) : Date := closed.getD ⟨year + 1, 3, 1⟩

/-- Whether debit interest itself bears interest. `charged`: added to the capital with an authorization of the client not
    revoked before; possible only for credit lines and overdrafts on an account.
    [DLGS:1993:385 art. 120] «non possono produrre interessi ulteriori, salvo quelli di mora, e sono calcolati esclusivamente
    sulla sorte capitale»
    [DLGS:1993:385 art. 120] «in questo caso la somma addebitata e' considerata sorte capitale; l'autorizzazione e' revocabile
    in ogni momento, purche' prima che l'addebito abbia avuto luogo» -/
def interestOnInterest (defaultInterest onAccount charged : Bool) : Bool := defaultInterest || (onAccount && charged)

/-- Whether a clause on how often interest is counted on an account is lawful, in months.
    [DLGS:1993:385 art. 120] «la stessa periodicita' nel conteggio degli interessi sia debitori sia creditori, comunque non
    inferiore ad un anno» -/
def countingPeriodLawful (debitMonths creditMonths : Nat) : Bool := debitMonths == creditMonths && decide (12 ≤ debitMonths)

/-! ## End of the contract, and transfer of the loan -/

/-- Whether a charge for the withdrawal of the client stands; `none`: another kind of contract, on which the article is silent.
    `serviceAskedFor`: refund of the cost of an additional service that the client asked for on this occasion, in the cases laid
    down by the authorities.
    [DLGS:1993:385 art. 120-bis] «Il cliente ha diritto di recedere in ogni momento da un contratto a tempo indeterminato senza
    penalita' e senza spese.» «un rimborso delle spese sostenute in relazione a servizi aggiuntivi da questo richiesti in
    occasione del recesso» -/
def exitChargeStands (openEnded serviceAskedFor : Bool) : Option Bool := if openEnded then some serviceAskedFor else none

/-- Whether an agreement that hinders or burdens the transfer of a loan to another lender (*surrogazione*) is void; `none`: the
    article does not apply.
    [DLGS:1993:385 art. 120-quater] «E' nullo ogni patto, anche posteriore alla stipulazione del contratto, con il quale si
    impedisca o si renda oneroso per il debitore l'esercizio della facolta' di surrogazione di cui al comma 1. La nullita' del
    patto non comporta la nullita' del contratto.»
    [DLGS:1993:385 art. 120-quater] «si applicano ai soli contratti di finanziamento conclusi da intermediari bancari e
    finanziari con persone fisiche o micro-imprese», «non si applicano ai contratti di locazione finanziaria» Nor may expenses
    be asked for the new loan: [DLGS:1993:385 art. 120-quater] «Non possono essere imposte al cliente spese o commissioni per la
    concessione del nuovo finanziamento, per l'istruttoria e per gli accertamenti catastali». -/
def burdenOnTransferVoid (personOrMicro financialLease : Bool) : Option Bool :=
  if personOrMicro && !financialLease then some true else none

/-- Compensation by the first lender when the transfer is late through causes on its side. `monthsBegun`: months of delay after
    thirty working days, a part counted as a whole one.
    [DLGS:1993:385 art. 120-quater] «deve perfezionarsi entro il termine di trenta giorni lavorativi dalla data in cui il
    cliente chiede al mutuante surrogato di acquisire dal finanziatore originario l'esatto importo del proprio debito residuo»
    [DLGS:1993:385 art. 120-quater] «e' comunque tenuto a risarcire il cliente in misura pari all'1 per cento del valore del
    finanziamento per ciascun mese o frazione di mese di ritardo» -/
def transferDelayCompensation (value : NatCents) (monthsBegun : Nat) : NatCents := applyBpsFloor value (100 * monthsBegun)

/-- One day late already costs one per cent. -/
theorem first_day_costs_one_per_cent (hundreds : Nat) :
    transferDelayCompensation (100 * hundreds) 1 = hundreds := by
  simp only [transferDelayCompensation, applyBpsFloor, NatCents]; omega

/-! ## Land credit -/

/-- Whether the bank can end a land credit because instalments were paid late. `daysLate`: for each payment, days after it fell
    due.
    [DLGS:1993:385 art. 40] «La banca puo' invocare come causa di risoluzione del contratto il ritardato pagamento quando lo
    stesso si sia verificato almeno sette volte, anche non consecutive. A tal fine costituisce ritardato pagamento quello
    effettuato tra il trentesimo e il centoottantesimo giorno dalla scadenza della rata.» A payment after the 180th day, or none
    at all, is not a late payment in this sense: the article does not say what the bank may do then. -/
def endedForLatePayments (daysLate : List Nat) : Bool :=
  decide (7 ≤ (daysLate.filter fun d => decide (30 ≤ d) && decide (d ≤ 180)).length)

/-- Payments less than thirty days late never cost the loan, however many. -/
theorem short_delays_harmless (l : List Nat) (h : ∀ d ∈ l, d < 30) : endedForLatePayments l = false := by
  have : (l.filter fun d => decide (30 ≤ d) && decide (d ≤ 180)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro d hd
    have := h d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp [endedForLatePayments, this]

/-- Six late payments are borne, the seventh is not. -/
theorem seventh_late_payment :
    endedForLatePayments [30, 180, 45, 60, 90, 31] = false ∧ endedForLatePayments [30, 180, 45, 60, 90, 31, 30] = true := by decide

/-- Whether a clause on a charge for early repayment of a land credit stands. `homeLoan`: a loan of art. 120-ter
    (`Loan.earlyRepaymentChargeStands`).
    [DLGS:1993:385 art. 40] «I debitori hanno facolta' di estinguere anticipatamente, in tutto o in parte, il proprio debito,
    corrispondendo alla banca esclusivamente un compenso onnicomprensivo per l'estinzione contrattualmente stabilito.»
    [DLGS:1993:385 art. 120-ter] «E' nullo qualunque patto o clausola, anche posteriore alla conclusione del contratto, con il
    quale si convenga che il mutuatario sia tenuto al pagamento di un compenso o penale» -/
def landCreditExitCharge (homeLoan inContract onlyCharge : Bool) : Bool := !homeLoan && inContract && onlyCharge

/-- How many times the debtor can have the registered sum reduced in proportion.
    [DLGS:1993:385 art. 39] «I debitori, ogni volta che abbiano estinto la quinta parte del debito originario, hanno diritto a
    una riduzione proporzionale della somma iscritta.» -/
def reductionsDue (repaid original : NatCents) : Nat := if original = 0 then 0 else 5 * repaid / original

/-- Whether the mortgage for a loan has ended by itself on `today`. `keptByCreditor`: the creditor declared within thirty days,
    for a justified reason, that it remains.
    [DLGS:1993:385 art. 40-bis] «si estingue automaticamente alla data di estinzione dell'obbligazione garantita»
    [DLGS:1993:385 art. 40-bis] «entro trenta giorni dalla stessa data, senza alcun onere per il debitore»
    [DLGS:1993:385 art. 40-bis] «L'estinzione non si verifica se il creditore, ricorrendo un giustificato motivo ostativo,
    comunica» -/
def mortgageEnded (debtEnded today : Date) (keptByCreditor : Bool) : Bool := decide (debtEnded ≤ today) && !keptByCreditor

/-! ## Framework contracts on payment services, electronic money, accounts -/

/-- Whether the parties may agree to leave out this chapter.
    [DLGS:1993:385 art. 126-bis] «In deroga all'articolo 127, comma 1, le parti possono accordarsi nel senso che le previsioni
    del presente capo non si applicano, interamente o parzialmente, se l'utilizzatore di servizi di pagamento non e' un
    consumatore, ne' una micro-impresa.» -/
def chapterExcludable (consumer microEnterprise : Bool) : Bool := !consumer && !microEnterprise

/-- A change of the framework contract proposed by the provider. -/
structure FrameworkChange where
  consumer : Bool
  justifiedReason : Finding
  proposed : Date
  effective : Date
  /-- The contract says that silence is acceptance, and the proposal says so and mentions the right to withdraw. -/
  silenceClause : Bool
  expresslyAccepted : Bool
  refusedBefore : Bool

/-- Whether the change binds the user; `none` while the reason is not assessed.
    [DLGS:1993:385 art. 126-sexies] «con almeno due mesi di anticipo rispetto alla data di applicazione indicata nella proposta»
    [DLGS:1993:385 art. 126-sexies] «Il contratto quadro puo' prevedere che la modifica delle condizioni contrattuali si ritiene
    accettata dall'utilizzatore a meno che questi non comunichi al prestatore dei servizi di pagamento, prima della data
    indicata nella proposta per l'applicazione della modifica, che non intende accettarla.» «specifica che in assenza di
    espresso rifiuto la proposta si intende accettata e che l'utilizzatore ha diritto di recedere senza spese»
    [DLGS:1993:385 art. 126-sexies] «Se il cliente e' un consumatore, il contratto quadro o le condizioni e informazioni a esso
    relative fornite all'utilizzatore ai sensi dell'articolo 126-quater, comma 1, lettera a), possono essere modificate se
    sussiste un giustificato motivo.» -/
def FrameworkChange.binds (c : FrameworkChange) : Option Bool :=
  if !decide (plainExpiry c.proposed (.months 2) ≤ c.effective) || c.refusedBefore || !(c.silenceClause || c.expresslyAccepted)
    then some false
  else if c.consumer then c.justifiedReason.decide true false else some true

/-- Silence binds nobody unless the contract says so. -/
theorem silence_needs_clause (c : FrameworkChange) (h1 : c.silenceClause = false) (h2 : c.expresslyAccepted = false) :
    c.binds = some false := by simp [FrameworkChange.binds, h1, h2]

/-- Whether a change of an interest or exchange rate may apply at once and without notice.
    [DLGS:1993:385 art. 126-sexies] «Le modifiche dei tassi di interesse o di cambio possono essere applicate con effetto
    immediato e senza preavviso; tuttavia, se sono sfavorevoli per l'utilizzatore, e' necessario che cio' sia previsto nel
    contratto quadro e che la modifica sia la conseguenza della variazione dei tassi di interesse o di cambio di riferimento
    convenuti nel contratto.» -/
def rateChangeAtOnce (unfavourable inContract followsReference : Bool) : Bool := !unfavourable || (inContract && followsReference)

/-- Whether the provider can withdraw from the framework contract. The user can do so at any time.
    [DLGS:1993:385 art. 126-septies] «L'utilizzatore di servizi di pagamento ha sempre la facolta' di recedere dal contratto
    quadro senza penalita' e senza spese di chiusura. 2. Il prestatore di servizi di pagamento puo' recedere da un contratto
    quadro a tempo indeterminato se cio' e' previsto dal contratto e con un preavviso di almeno due mesi» -/
def providerMayWithdraw (openEnded inContract : Bool) (noticed ends : Date) : Bool :=
  openEnded && inContract && decide (plainExpiry noticed (.months 2) ≤ ends)

/-- What a user of payment services owes for leaving the framework contract, whatever was agreed. `exitChargeStands` is not for this
    case, since art. 115 keeps its article away from payment services. The periodic charges until then are in `periodicChargeOwed`.
    [DLGS:1993:385 art. 126-septies] «ha sempre la facolta' di recedere dal contratto quadro senza penalita' e senza spese di
    chiusura» -/
def userExitCharge (_agreed : NatCents) : NatCents := 0

/-- Part of a periodic charge owed when the contract ends before the period does; the rest is paid back.
    [DLGS:1993:385 art. 126-septies] «sono dovute dall'utilizzatore solo in misura proporzionale per il periodo precedente al
    recesso; se pagate anticipatamente, esse sono rimborsate in maniera proporzionale» -/
def periodicChargeOwed (charge : NatCents) (daysElapsed daysOfPeriod : Nat) : NatCents :=
  charge * min daysElapsed daysOfPeriod / daysOfPeriod

/-- When electronic money is redeemed. -/
inductive Redemption where
  /-- Asked for before the contract ends, or on withdrawal before its end. -/
  | beforeEnd
  | withinYearAfterEnd
  | moreThanYearAfterEnd
  deriving DecidableEq, Repr

/-- Greatest commission for the redemption. `agreed`: named in the contract. `holderNotConsumer`: someone other than a consumer
    who accepts electronic money in payment and has agreed conditions of his own.
    [DLGS:1993:385 art. 126-novies] «una commissione adeguata e conforme ai costi effettivamente sostenuti dall'emittente, solo
    se previsto dal contratto e in uno dei seguenti casi: a) il rimborso e' chiesto prima della scadenza del contratto; b) il
    detentore di moneta elettronica recede dal contratto prima della sua scadenza; c) il rimborso e' chiesto piu' di un anno
    dopo la data di scadenza del contratto»
    [DLGS:1993:385 art. 126-novies] «I soggetti, diversi da un consumatore, che accettino in pagamento moneta elettronica
    possono regolare in via contrattuale con l'emittente di moneta elettronica le condizioni del rimborso loro spettante nei
    suoi confronti, anche in deroga al comma 1.» -/
def redemptionCommission (agreed : Option NatCents) (cost : NatCents) (holderNotConsumer : Bool) (r : Redemption) : NatCents :=
  if holderNotConsumer then agreed.getD 0
  else if r = .withinYearAfterEnd then 0 else min (agreed.getD 0) cost

/-- Penalty for a late transfer of a payment account, in cents, before further damages. `yearlyLimit`: highest limit of usury in
    the period, in basis points; the year is counted as 365 days.
    [DLGS:1993:385 art. 126-quinquiesdecies] «entro dodici giorni lavorativi dalla ricezione da parte del prestatore di servizi
    di pagamento ricevente dell'autorizzazione del consumatore completa di tutte le informazioni necessarie»
    [DLGS:1993:385 art. 126-septiesdecies] «Salvo il diritto al risarcimento del danno ulteriore, anche non patrimoniale», «una
    somma di denaro, a titolo di penale, pari a quaranta euro. Tale somma e' maggiorata inoltre per ciascun giorno di ritardo di
    un ulteriore importo determinato applicando alla disponibilita' esistente sul conto di pagamento al momento della richiesta
    di trasferimento un tasso annuo pari al valore piu' elevato del limite stabilito» Neither provider may charge the service:
    [DLGS:1993:385 art. 126-sexiesdecies] «Fermo restando quanto previsto dai commi 1 e 4, il prestatore di servizi di pagamento
    trasferente e il prestatore di servizi di pagamento ricevente non addebitano spese al consumatore per il servizio di
    trasferimento». -/
def accountTransferPenalty (balance : NatCents) (yearlyLimit : BasisPoints) (daysLate : Nat) : NatCents :=
  euros 40 + balance * yearlyLimit * daysLate / (10000 * 365)

/-- Whether the provider may refuse to open a basic account.
    [DLGS:1993:385 art. 126-noviesdecies] «Tutti i consumatori soggiornanti legalmente nell'Unione europea, senza
    discriminazioni e a prescindere dal luogo di residenza, hanno diritto all'apertura di un conto di base»
    [DLGS:1993:385 art. 126-vicies] «Fermo restando l'obbligo di osservare le disposizioni in materia di contrasto del
    riciclaggio», «solo in mancanza dei requisiti previsti dall'articolo 126-noviesdecies o se il consumatore e' gia' titolare
    in Italia di un conto di pagamento che gli consente di utilizzare i servizi indicati dall'allegato A salvo il caso di
    trasferimento del conto o salvo che il consumatore dichiari di aver ricevuto comunicazione dal proprio prestatore di servizi
    di pagamento che il conto verra' chiuso»
    [DLGS:1993:385 art. 126-vicies] «non puo' essere condizionata all'acquisto di servizi accessori o di azioni del prestatore
    di servizi di pagamento, salvo che questa condizione si applichi in modo uniforme a tutta la clientela» -/
def mayRefuseBasicAccount (consumerLegallyInUnion hasAccount transferOrClosing againstMoneyLaunderingRules : Bool) : Bool :=
  !consumerLegallyInUnion || (hasAccount && !transferOrClosing) || againstMoneyLaunderingRules

/-- Grounds on which the provider may end a contract on a basic account. -/
inductive BasicAccountGround where
  | unlawfulUse
  /-- Empty on 31 December and not moved by the consumer for more than 24 months, and not filled again within the notice. -/
  | emptyAndUnused
  | wrongInformation
  | noLongerLegallyInUnion
  | anotherAccount
  | anotherReason
  deriving DecidableEq, Repr

/-- Day from which the withdrawal has effect; `none`: not allowed.
    [DLGS:1993:385 art. 126-viciester] «puo' recedere dal contratto relativo al conto di base solo se ricorre una o piu' delle
    seguenti condizioni», «non movimentato per oltre 24 mesi consecutivi su ordine o su iniziativa del consumatore, salvo che il
    consumatore provveda al ripristino dei fondi entro il termine di preavviso»
    [DLGS:1993:385 art. 126-viciester] «con un preavviso di almeno due mesi per iscritto e senza spese. Nei casi di cui al comma
    2, lettere a) e c), il recesso ha effetto immediato.» [DLGS:1993:385 art. 126-viciester] «Fermo restando il divieto di
    concedere aperture di credito o sconfinamenti sul conto di base» the services may be suspended while the account is empty. -/
def basicAccountEnds (notified : Date) : BasicAccountGround → Option Date
  | .unlawfulUse | .wrongInformation => some notified
  | .emptyAndUnused | .noLongerLegallyInUnion | .anotherAccount => some (plainExpiry notified (.months 2))
  | .anotherReason => none

/-! ## Clauses that depart from the law -/

/-- Whether a clause that departs from title VI stands. For companies and payment services see `chapterExcludable`.
    [DLGS:1993:385 art. 127] «Le disposizioni del presente titolo sono derogabili solo in senso piu' favorevole al cliente.» -/
def departureStands (moreFavourableToClient : Bool) : Bool := moreFavourableToClient

inductive Invoker where
  | client
  | bank
  | court
  deriving DecidableEq, Repr

/-- Who can rely on a nullity of title VI. `favoursClient`: the nullity would be to his advantage.
    [DLGS:1993:385 art. 127] «Le nullita' previste dal presente titolo operano soltanto a vantaggio del cliente e possono essere
    rilevate d'ufficio dal giudice.» -/
def nullityInvokedBy (favoursClient : Bool) : Invoker → Bool
  | .bank => false
  | .client | .court => favoursClient

/-- What the bank may charge for information that the law prescribes. -/
inductive Communication where
  | online
  | paper
  /-- On payment services, by whatever means. -/
  | paymentServices
  /-- Before the contract, or on a change under artt. 118 and 118-bis. -/
  | beforeContractOrOnChange
  /-- Asked for beyond or more often than the law provides, or by other means than agreed. -/
  | extra
  deriving DecidableEq, Repr

/-- Greatest charge; `agreed`: named in the contract. Not for the notice that a payment order was refused, which may cost
    something (`PaymentServices.Charge.refusal`): [DLGS:1993:385 art. 127-bis] «Resta fermo quanto previsto dall'articolo 119,
    comma 4 e, per i servizi di pagamento, dall'articolo 16, comma 4, del decreto legislativo 27 gennaio 2010, n. 11.» For copies of documents see `copiesBy`; for loans the delivery of
    personalized documents can depend on the payment of the costs of inquiry: [DLGS:1993:385 art. 127-bis] «In deroga al comma
    1, nei contratti di finanziamento».
    [DLGS:1993:385 art. 127-bis] «Non possono essere addebitate al cliente spese, comunque denominate, inerenti alle
    informazioni e alle comunicazioni previste ai sensi di legge se trasmesse al cliente con strumenti di comunicazione
    telematica»
    [DLGS:1993:385 art. 127-bis] «sono sempre gratuite qualunque sia lo strumento di comunicazione»
    [DLGS:1993:385 art. 127-bis] «queste sono ragionevoli e proporzionate ai costi effettivamente sostenuti» -/
def communicationCharge (agreed : Option NatCents) (cost : NatCents) : Communication → NatCents
  | .online | .paymentServices | .beforeContractOrOnChange => 0
  | .paper | .extra => min (agreed.getD 0) cost

end ItalianLaw.Business.BankContracts
