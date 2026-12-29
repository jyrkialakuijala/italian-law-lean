import ItalianLaw.Business.BankContracts
import ItalianLaw.Business.BankOperations
import ItalianLaw.Civil.Security

/-!
# Securities in administration, their transfer to another bank, and the rest of the bank contracts

What a bank that keeps securities for a client must do with them, what it may charge, what happens when the client gives no
instructions (art. 1838 of the Civil Code); the transfer of securities from one account to another at the request of a
consumer (D.L. 3/2015, art. 2(15)) and the steps by which a payment account is moved; and the rules of artt. 1834–1851 that `BankOperations.lean` leaves out.

    COVERS RD:1942:262 1834-1851
    COVERS DL:2015:3 2
    LEFT OUT RD:1942:262 1834: when the deposit is given back is in Business/BankOperations.lean
    LEFT OUT RD:1942:262 1839, 1840, 1844, 1845, 1846, 1849, 1851: in Business/BankOperations.lean
    LEFT OUT RD:1942:262 1842: definition of the credit line
    LEFT OUT RD:1942:262 1532: cited only for who else may sell option rights
    LEFT OUT RD:1942:262 2797: cited only for how the pledge is sold; see Civil/Security.lean
    LEFT OUT DLGS:1993:385 126-quinquiesdecies: continuity of service when relations are assigned to another provider, which paragraph 10 leaves to the Bank of Italy
    LEFT OUT DLGS:1993:385 126-sexiesdecies: that the service itself is free is in Business/BankContracts.lean
    LEFT OUT DLGS:2007:231 49: cited only for the end of savings books payable to bearer
    LEFT OUT DLGS:1993:385 126-decies: cited only for what the transfer service is
    LEFT OUT DLGS:2017:37 2: cited only for the repeal of the other paragraphs of art. 2 of D.L. 3/2015

Beside this module: the written form of bank contracts is in `BankContracts.contractValid`, the separation of the client's securities
from the property of the bank and the ban on using them in `InvestmentServices.separateAssets` and `forbiddenUse`, dematerialised
securities and their accounts in `SecuritiesAccounts.lean`. Art. 1837 is repealed. A definition that returns `Option Bool` for a
step says `some true` when it complies, `some false` when it breaks the article, `none` when the text leaves it open.
-/

namespace ItalianLaw.Business.CustodyOfSecurities

open ItalianLaw.Core

/-! ## Deposit of securities in administration -/

/-- What the bank must do of its own accord.
    [RD:1942:262 art. 1838] «La banca che assume il deposito di titoli in amministrazione deve custodire i titoli, esigerne gli
    interessi o i dividendi, verificare i sorteggi per l'attribuzione di premi o per il rimborso di capitale, curare le riscossioni per
    conto del depositante, e in generale provvedere alla tutela dei diritti inerenti ai titoli. Le somme riscosse devono essere
    accreditate al depositante.» -/
inductive Duty where
  | keepSecurities
  | collectInterestAndDividends
  /-- Check the draws by which prizes are given or capital is repaid. -/
  | checkDraws
  | lookAfterCollections
  | protectRights
  | creditSumsCollected
  deriving DecidableEq, Repr

def duties : List Duty :=
  [.keepSecurities, .collectInterestAndDividends, .checkDraws, .lookAfterCollections, .protectRights, .creditSumsCollected]

/-- Duties that a procedure of the bank passes over; it complies with this sentence when the list is empty. -/
def passedOver (does : Duty → Bool) : List Duty := duties.filter fun d => !does d

/-- One duty left out is a breach, whichever it is. -/
theorem passedOver_nil_iff (does : Duty → Bool) : passedOver does = [] ↔ ∀ d, does d = true := by
  constructor
  · intro h d
    have := List.filter_eq_nil_iff.mp h d (by cases d <;> decide)
    simpa using this
  · intro h
    exact List.filter_eq_nil_iff.mpr fun d _ => by simp [h d]

/-- Part of the sums collected that is still to be credited to the depositor. Whether the bank may keep back its fee the article does
    not say. -/
def stillToCredit (collected credited : NatCents) : NatCents := collected - credited

/-- What needs a decision of the depositor. -/
inductive Decision where
  /-- Payment of the part of the price of shares still due (*decimi*). -/
  | capitalCall
  /-- Exercise of an option right (*diritto di opzione*). -/
  | option
  deriving DecidableEq, Repr

/-- What the bank does in the end. -/
inductive Outcome where
  | instructionCarriedOut
  /-- `byStockbroker`: through an *agente di cambio*, as the article says. -/
  | soldForDepositor (byStockbroker : Bool)
  | nothing
  deriving DecidableEq, Repr

structure DecisionStep where
  decision : Decision
  /-- The bank asked for instructions early enough. -/
  askedInTime : Finding
  /-- Money needed for the instruction received; `none`: no instruction came. -/
  instruction : Option NatCents
  fundsReceived : NatCents
  outcome : Outcome
  deriving DecidableEq, Repr

/-- Whether the outcome is right, once the bank has asked. An instruction to sell the rights that is followed is `instructionCarriedOut`.
    `none` in these cases on which the article is silent: a capital call without instructions; an instruction to exercise an option
    without the funds for it (the bank need not follow it, but must still look after the rights, and whether it then sells them or lets them
    lapse is not said); a sale that is not made by an *agente di cambio*. For the last: the article on that profession, art. 201 of D.Lgs.
    58/1998, is repealed from 7 August 2026, art. 1838 has not been changed, and nothing says who has taken his place. That art. 1838 names
    him alone, while for a forward sale [RD:1942:262 art. 1532] «a mezzo di un agente di cambio o di un istituto di credito» is enough,
    speaks against a sale by the bank itself.
    [RD:1942:262 art. 1838] «deve eseguirle, qualora abbia ricevuto i fondi all'uopo occorrenti. In mancanza d'istruzioni, i diritti di
    opzione devono essere venduti per conto del depositante a mezzo di un agente di cambio.» -/
def DecisionStep.outcomeRight (s : DecisionStep) : Option Bool :=
  match s.instruction, s.outcome with
  | some _, .instructionCarriedOut => some true
  | some needed, .nothing =>
      if needed ≤ s.fundsReceived then some false else match s.decision with
        | .capitalCall => some true
        | .option => none
  | some needed, .soldForDepositor _ => if needed ≤ s.fundsReceived then some false else none
  | none, o => match s.decision, o with
    | .capitalCall, _ => none
    | .option, .soldForDepositor true => some true
    | .option, .soldForDepositor false => none
    | .option, _ => some false

/-- Whether the whole step complies.
    [RD:1942:262 art. 1838] «Se per i titoli depositati si deve provvedere al versamento di decimi o si deve esercitare un diritto di
    opzione, la banca deve chiedere in tempo utile istruzioni al depositante» -/
def DecisionStep.complies (s : DecisionStep) : Option Bool :=
  if s.askedInTime = .denied || s.outcomeRight = some false then some false
  else if s.askedInTime = .established then s.outcomeRight else none

/-- Silence of the client is no reason to let the option rights lapse. -/
theorem rights_may_not_lapse (f : Finding) (funds : NatCents) :
    DecisionStep.complies ⟨.option, f, none, funds, .nothing⟩ = some false := by cases f <;> rfl

/-- Selling the rights does not cure a failure to ask. -/
theorem must_ask_first (s : DecisionStep) (h : s.askedInTime = .denied) : s.complies = some false := by
  simp [DecisionStep.complies, h]

/-- What the bank can ask: the fee agreed or, without agreement, the usual one, and its necessary expenses. `none`: neither agreement
    nor usage gives a measure.
    [RD:1942:262 art. 1838] «Alla banca spetta un compenso nella misura stabilita dalla convenzione o dagli usi, nonche' il rimborso delle
    spese necessarie da essa fatte.» -/
def custodyFee (agreed usage : Option NatCents) (necessaryExpenses : NatCents) : Option NatCents :=
  (agreed <|> usage).map (· + necessaryExpenses)

theorem agreed_fee_first (a : NatCents) (u : Option NatCents) (e : NatCents) : custodyFee (some a) u e = some (a + e) := rfl

/-- Whether a clause on the care of the bank is void (`BankOperations.VoidDepositClause.noOrdinaryDiligenceForSecurities`); `some
    false`: not by this sentence. `freesFromOrdinaryDiligence`: assessed on the words of the clause.
    [RD:1942:262 art. 1838] «E' nullo il patto col quale si esonera la banca dall'osservare, nell'amministrazione dei titoli, l'ordinaria
    diligenza.» -/
def careClauseVoid (freesFromOrdinaryDiligence : Finding) : Option Bool := freesFromOrdinaryDiligence.decide true false

/-! ## Transfer of securities to another account -/

/-- Transfer of financial instruments from one securities account to another at the request of the client. That the old account is
    closed or stays open makes no difference. -/
structure SecuritiesTransfer where
  /-- The client is a consumer. The paragraph does not define the word. -/
  consumer : Bool
  /-- The securities are kept at a foreign central depository or are not dematerialised. -/
  foreignOrPaper : Bool
  /-- The rules of the Minister of the Economy admit the exception. Whether they do is not in the article. -/
  ministryAdmitsExpenses : Finding
  /-- Expenses that follow directly from the necessary work of a third party. -/
  thirdPartyExpenses : NatCents
  /-- All that the client is charged for the transfer, by the old and by the new intermediary. -/
  charged : NatCents
  deriving DecidableEq, Repr

/-- Whether the charge is lawful; `none`: the client is no consumer, of whom the paragraph does not speak, or the rules of the Minister are
    not known. For any client who ends an open-ended contract with the bank, art. 120-bis of the banking act forbids a charge for the
    withdrawal (`BankContracts.exitChargeStands`); whether the cost of moving the securities is one is not said there.
    [DL:2015:3 art. 2] «Il trasferimento, su richiesta del consumatore, di strumenti finanziari da un conto di deposito titoli ad un altro,
    con o senza la chiusura del conto di deposito titoli di origine, e' effettuato senza oneri e spese per il consumatore.»
    [DL:2015:3 art. 2] «in deroga a quanto stabilito nel periodo precedente, puo' stabilire che, per il trasferimento dei titoli depositati
    presso un depositario centrale estero o non assoggettati al regime di dematerializzazione, al consumatore possano essere addebitate
    le spese sostenute in diretta conseguenza del necessario intervento di un soggetto terzo» -/
def SecuritiesTransfer.chargeLawful (t : SecuritiesTransfer) : Option Bool :=
  if !t.consumer then none
  else if t.charged = 0 then some true
  else if t.foreignOrPaper && decide (t.charged ≤ t.thirdPartyExpenses) then t.ministryAdmitsExpenses.decide true false
  else some false

/-- For dematerialised securities at an Italian depository the consumer pays nothing, not even what a third party asked of the bank. -/
theorem free_for_consumers (t : SecuritiesTransfer) (c : t.consumer = true) (f : t.foreignOrPaper = false) :
    t.chargeLawful = some true ↔ t.charged = 0 := by
  unfold SecuritiesTransfer.chargeLawful
  by_cases h : t.charged = 0 <;> simp [c, f, h]

/-- No bank earns on the transfer for a consumer: a lawful charge stays within the expenses of the third party. -/
theorem no_profit_on_transfer (t : SecuritiesTransfer) (h : t.chargeLawful = some true) : t.charged ≤ t.thirdPartyExpenses := by
  unfold SecuritiesTransfer.chargeLawful at h
  split at h
  · cases h
  · split at h
    · rename_i z; rw [z]; exact Nat.zero_le _
    · split at h
      · rename_i z; simp only [Bool.and_eq_true, decide_eq_true_eq] at z; exact z.2
      · cases h

/-- What a consumer moves to another bank. -/
inductive Moved where
  /-- Standing orders, direct debits, incoming transfers and balance of a payment account. -/
  | paymentAccount
  | securities
  deriving DecidableEq, Repr

/-- Working days within which the transfer must be done; `none`: these articles set no time. The term is that of the transfer service of
    payment accounts, which does not include securities; the other paragraphs of D.L. 3/2015 are repealed. Whether a transfer of
    securities took too long is then a matter of the contract and of the general rules on delay.
    [DLGS:1993:385 art. 126-quinquiesdecies] «Il servizio di trasferimento e' eseguito entro dodici giorni lavorativi dalla ricezione da
    parte del prestatore di servizi di pagamento ricevente dell'autorizzazione del consumatore completa di tutte le informazioni
    necessarie»
    [DLGS:1993:385 art. 126-decies] «delle informazioni su tutti o su alcuni ordini permanenti di bonifico, addebiti diretti ricorrenti e
    bonifici in entrata ricorrenti eseguiti sul conto di pagamento, o il trasferimento dell'eventuale saldo positivo»
    [DLGS:2017:37 art. 2] «sono abrogati l'articolo 2, ad eccezione dei commi 15 e 19, e l'articolo 2-bis del decreto-legge 24 gennaio 2015,
    n. 3» -/
def Moved.workingDays : Moved → Option Nat
  | .paymentAccount => some 12
  | .securities => none

/-- Fixed sum due to a consumer for delay, before further damages; `none`: these articles fix none.
    [DLGS:1993:385 art. 126-septiesdecies] «Salvo il diritto al risarcimento del danno ulteriore, anche non patrimoniale, in caso di mancato
    rispetto degli obblighi e dei termini per il trasferimento dei servizi di
    pagamento» -/
def Moved.fixedPenalty (balance : NatCents) (yearlyLimit : BasisPoints) (daysLate : Nat) : Moved → Option NatCents
  | .paymentAccount => some (BankContracts.accountTransferPenalty balance yearlyLimit daysLate)
  | .securities => none

/-- A term and a fixed penalty go together: where these articles set no time they fix no sum either. -/
theorem no_term_no_penalty (m : Moved) (b : NatCents) (r : BasisPoints) (d : Nat) :
    m.workingDays = none ↔ m.fixedPenalty b r d = none := by cases m <;> simp [Moved.workingDays, Moved.fixedPenalty]

/-! ### Steps of the transfer of a payment account

The new provider is the one that receives (*ricevente*), the old one the one that transfers (*trasferente*). The charges for the service
and the penalty are in `BankContracts.lean`. -/

/-- Whether the new provider must offer the service.
    [DLGS:1993:385 art. 126-quinquiesdecies] «forniscono il servizio di trasferimento tra i conti di pagamento detenuti nella stessa valuta a
    tutti i consumatori che intendono aprire o che sono titolari di un conto di pagamento presso un prestatore di servizi di pagamento
    stabilito nel territorio della Repubblica» -/
def switchServiceOwed (consumer opensOrHoldsAccountInItaly sameCurrency : Bool) : Bool :=
  consumer && opensOrHoldsAccountInItaly && sameCurrency

/-- Whether the authorization is in order. `otherFormAdmitted`: the credit committee (CICR) admits another form for this kind of contract.
    That one without it is void, art. 117 says in its third paragraph, to which this article does not refer.
    [DLGS:1993:385 art. 126-quinquiesdecies] «Quando i conti hanno due o piu' titolari, l'autorizzazione all'esecuzione del servizio di
    trasferimento e' fornita da ciascuno di essi. Con riguardo alla forma dell'autorizzazione si applica l'articolo 117, commi 1 e 2.»
    [DLGS:1993:385 art. 117] «I contratti sono redatti per iscritto e un esemplare e' consegnato ai clienti. 2. Il CICR puo' prevedere che, per
    motivate ragioni tecniche, particolari contratti possano essere stipulati in altra forma.» -/
def switchAuthorizationInOrder (everyHolder writtenWithCopy otherFormAdmitted : Bool) : Bool :=
  everyHolder && (writtenWithCopy || otherFormAdmitted)

/-- Whether the consumer can fix this day for the orders to run on the new account, counted in working days from the day on which the new
    provider receives the documents of the old one.
    [DLGS:1993:385 art. 126-quinquiesdecies] «Tale data e' fissata ad almeno sei giorni lavorativi a decorrere dal giorno in cui il prestatore di
    servizi di pagamento ricevente riceve i documenti trasmessi dal prestatore di servizi di pagamento trasferente» -/
def switchDateAllowed (workingDaysAfterDocuments : Nat) : Bool := decide (6 ≤ workingDaysAfterDocuments)

/-- Whether the transfer is done in time, in working days from the complete authorization. That the old provider asks for a copy of the
    authorization does not matter.
    [DLGS:1993:385 art. 126-quinquiesdecies] «la richiesta non interrompe ne' sospende il termine per l'esecuzione del servizio di
    trasferimento» -/
def switchInTime (workingDaysUsed : Nat) (_copyAskedFor : Bool) : Bool := decide (workingDaysUsed ≤ 12)

/-- What the providers must do or not do in a transfer. -/
inductive SwitchDuty where
  /-- The new provider starts and manages the procedure for the consumer. -/
  | manage
  /-- The old one hands over the list of standing orders and the information on direct debits and recurring incoming transfers of the last
      13 months, without charge to the consumer or to the new provider. -/
  | handOverInformation
  /-- The old one redirects incoming transfers for 12 months, free of charge. -/
  | redirectTwelveMonths
  /-- The old one tells payer or payee promptly why it refuses a payment. -/
  | explainRefusal
  /-- The old one serves the consumer up to the day before the one fixed by him. -/
  | serveUntilDate
  /-- It does not block cards and other instruments before that day. -/
  | noEarlyBlock
  /-- The new one serves him from that day. -/
  | serveFromDate
  /-- The old one tells the consumer at once of pending obligations that prevent the closing of the account. -/
  | tellPendingObligations
  /-- It does all the rest in time nevertheless. -/
  | completeTheRest
  /-- The transfer does not depend on the return of cards, cheques or other instruments. -/
  | noConditionOfReturn
  /-- Both give free access, for six months from the authorization, to the consumer's data on standing orders and direct debits. -/
  | freeAccessSixMonths
  /-- Both keep free information on the service at the disposal of consumers. -/
  | informationOnService
  deriving DecidableEq, Repr

def switchDuties : List SwitchDuty :=
  [.manage, .handOverInformation, .redirectTwelveMonths, .explainRefusal, .serveUntilDate, .noEarlyBlock, .serveFromDate,
    .tellPendingObligations, .completeTheRest, .noConditionOfReturn, .freeAccessSixMonths, .informationOnService]

inductive Provider where
  | old
  | new
  deriving DecidableEq, Repr

def SwitchDuty.binds : SwitchDuty → Provider → Bool
  | .manage, p | .serveFromDate, p => p == .new
  | .freeAccessSixMonths, _ | .informationOnService, _ | .noConditionOfReturn, _ => true
  | _, p => p == .old

structure SwitchCase where
  /-- The consumer asked for the automatic redirection. -/
  redirectionAsked : Bool
  /-- The old provider no longer accepts incoming transfers, since the 12 months are over or redirection was not asked for. -/
  refusesIncoming : Bool
  /-- Obligations of the consumer prevent the closing of the old account. -/
  pendingObligations : Bool
  /-- An instrument is blocked for a justified reason of security, fraud or credit risk under art. 6(2) of D.Lgs. 11/2010. Reading adopted:
      paragraph 8, which saves that article at its beginning, saves it for the ban on blocking too. -/
  blockedForSecurity : Bool
  deriving DecidableEq, Repr

/-- Whether the duty arises in this case.
    [DLGS:1993:385 art. 126-quinquiesdecies] «assicura gratuitamente il reindirizzamento automatico dei bonifici ricevuti sul conto di pagamento di
    origine verso il conto di pagamento di destinazione detenuto presso il prestatore di servizi di pagamento ricevente, per un periodo di 12
    mesi»
    [DLGS:1993:385 art. 126-quinquiesdecies] «se cessa di accettare i bonifici in entrata alla scadenza dei 12 mesi o in mancanza di richiesta da
    parte del consumatore del servizio di reindirizzamento, e' tenuto a informare tempestivamente il pagatore o il beneficiario delle ragioni
    del rifiuto dell'operazione di pagamento»
    [DLGS:1993:385 art. 126-quinquiesdecies] «Fermo restando quanto previsto dall'articolo 6, comma 2, del decreto legislativo 27 gennaio 2010, n.
    11, il prestatore di servizi di pagamento trasferente assicura al consumatore la fruizione dei servizi di pagamento fino al giorno
    precedente la data indicata dal consumatore nell'autorizzazione. Il prestatore di servizi di pagamento ricevente assicura la fruizione dei
    servizi di pagamento a partire da tale data. Il prestatore di servizi di pagamento trasferente non blocca gli strumenti di pagamento
    collegati al conto di origine prima della data indicata dal consumatore nell'autorizzazione.»
    [DLGS:1993:385 art. 126-quinquiesdecies] «ne informa immediatamente il consumatore. In tal caso, resta fermo l'obbligo del prestatore di
    servizi di pagamento trasferente di effettuare tutte le operazioni necessarie all'esecuzione del servizio di trasferimento entro i termini
    previsti, ad eccezione della chiusura del conto di pagamento di origine. L'esecuzione del servizio di trasferimento non puo' essere
    condizionata alla restituzione da parte del consumatore di carte, assegni o altri strumenti di pagamento collegati al conto di origine.» -/
def SwitchDuty.arises (c : SwitchCase) : SwitchDuty → Bool
  | .redirectTwelveMonths => c.redirectionAsked
  | .explainRefusal => c.refusesIncoming
  | .noEarlyBlock => !c.blockedForSecurity
  | .tellPendingObligations | .completeTheRest => c.pendingObligations
  | _ => true

/-- Duties of this provider that the procedure passes over; it complies when the list is empty.
    [DLGS:1993:385 art. 126-quinquiesdecies] «Il prestatore di servizi di pagamento ricevente e' responsabile dell'avvio e della gestione della
    procedura per conto del consumatore.»
    [DLGS:1993:385 art. 126-quinquiesdecies] «ivi compresi l'elenco degli ordini permanenti in essere relativi a bonifici e le informazioni
    disponibili sugli ordini di addebito diretto che vengono trasferiti, nonche' le informazioni disponibili sui bonifici ricorrenti in entrata
    e sugli addebiti diretti ordinati dal creditore eseguiti sul conto di pagamento del consumatore nei precedenti 13 mesi»
    [DLGS:1993:385 art. 126-sexiesdecies] «senza addebito di spese a carico del consumatore o del prestatore di servizi di pagamento ricevente»
    [DLGS:1993:385 art. 126-sexiesdecies] «Per il periodo di sei mesi dal rilascio dell'autorizzazione da parte del consumatore, il prestatore di
    servizi di pagamento trasferente e il prestatore di servizi di pagamento ricevente consentono gratuitamente al consumatore l'accesso»
    [DLGS:1993:385 art. 126-septiesdecies] «mettono a disposizione dei consumatori a titolo gratuito informazioni riguardanti il servizio di
    trasferimento» -/
def switchPassedOver (c : SwitchCase) (p : Provider) (does : SwitchDuty → Bool) : List SwitchDuty :=
  switchDuties.filter fun d => d.binds p && d.arises c && !does d

/-- A debt of the consumer that keeps the old account open does not excuse the old provider from the rest of the transfer. -/
theorem debt_does_not_stop_the_transfer (c : SwitchCase) (h : c.pendingObligations = true) (does : SwitchDuty → Bool)
    (n : does .completeTheRest = false) : .completeTheRest ∈ switchPassedOver c .old does := by
  simp [switchPassedOver, switchDuties, SwitchDuty.binds, SwitchDuty.arises, h, n]

/-! ## Deposits of money and savings books -/

/-- Whether a deposit of money is given back rightly as to currency and place. `placeAgreed`: another place was agreed.
    [RD:1942:262 art. 1834] «obbligata a restituirla nella stessa specie monetaria»
    [RD:1942:262 art. 1834] «Salvo patto contrario, i versamenti e i prelevamenti si eseguono alla sede della banca presso la quale si e'
    costituito il rapporto.» The same place holds for a credit line:
    [RD:1942:262 art. 1843] «Salvo patto contrario, i prelevamenti e i versamenti si eseguono presso la sede della banca dove e' costituito il
    rapporto.» -/
def paidRightly (sameCurrency atSeatOfRelation placeAgreed : Bool) : Bool := sameCurrency && (atSeatOfRelation || placeAgreed)

/-- Whether the savings book is kept as ordered: every payment in or out is entered. The quotation is at `entryIsFullProof`. -/
def savingsBookKept (bookIssued everyMovementEntered : Bool) : Bool := !bookIssued || everyMovementEntered

/-- Whether an entry in a savings book is full proof between bank and depositor; `none`: an entry without such a signature, on which the
    article is silent. No agreement can change this (`BankOperations.VoidDepositClause`).
    [RD:1942:262 art. 1835] «i versamenti e i prelevamenti si devono annotare sul libretto. Le annotazioni sul libretto, firmate
    dall'impiegato della banca che appare addetto al servizio, fanno piena prova nei rapporti tra banca e depositante.» -/
def entryIsFullProof (signedByApparentClerk : Bool) : Option Bool := if signedByApparentClerk then some true else none

/-- Whether the bank is free once it has paid the holder of a savings book payable to bearer, even one with a name on it. Such books can no
    longer be issued (`CashPayments.accountAllowed`), and those left had to be closed long ago:
    [DLGS:2007:231 art. 49] «ove esistenti, sono estinti dal portatore entro il 31 dicembre 2018». What holds for one presented later is a matter
    of that special law.
    [RD:1942:262 art. 1836] «la banca che senza dolo o colpa grave adempie la prestazione nei confronti del possessore e' liberata, anche se
    questi non e' il depositante. La stessa disposizione si applica nel caso in cui il libretto di deposito pagabile al portatore sia
    intestato al nome di una determinata persona o in altro modo contrassegnato. Sono salve le disposizioni delle leggi speciali.» -/
def freeAfterPayingBearer (f : Fault) : Bool := !f.atLeastGross

/-! ## Forced opening of a safe-deposit box -/

/-- How the bank opens the box of a client after the end of the contract. The first day is `BankOperations.forcedOpeningFrom`. -/
structure ForcedOpening where
  contractEnded : Bool
  formalNotice : Date
  requested : Date
  authorizedByJudge : Bool
  notaryPresent : Bool
  /-- What the judge ordered for the opening and for the things found is observed. -/
  ordersObserved : Bool
  /-- Value of the things sold on order of the judge, and what the bank is owed for rent and expenses. -/
  sold : NatCents
  owed : NatCents
  deriving DecidableEq, Repr

/-- Whether the opening follows the article. Things are sold only as far as needed; since they may not be divisible, a sale above what is
    owed is `none`.
    [RD:1942:262 art. 1841] «L'intimazione puo' farsi anche mediante raccomandata con avviso di ricevimento.»
    [RD:1942:262 art. 1841] «L'apertura si esegue con l'assistenza di un notaio all'uopo designato e con le cautele»
    [RD:1942:262 art. 1841] «puo' ordinare la vendita di quella parte di essi che occorra al soddisfacimento di quanto e' dovuto alla banca per
    canoni e spese» -/
def ForcedOpening.complies (o : ForcedOpening) : Option Bool :=
  if o.contractEnded && decide (BankOperations.forcedOpeningFrom o.formalNotice ≤ o.requested) && o.authorizedByJudge &&
      o.notaryPresent && o.ordersObserved then
    if o.owed = 0 && o.sold != 0 then some false else if o.sold ≤ o.owed then some true else none
  else some false

/-! ## Credit line and advance on a pledge -/

/-- Credit still open to the client. `singleUse`: it was agreed that the credit is drawn once only; `notRestored`: it was agreed that payments
    of the client do not restore it. Each can be agreed without the other.
    [RD:1942:262 art. 1843] «Se non e' convenuto altrimenti, l'accreditato puo' utilizzare in piu' volte il credito, secondo le forme di uso, e
    puo' con successivi versamenti ripristinare la sua disponibilita'.» -/
def creditOpen (singleUse notRestored : Bool) (limit drawn paidIn : NatCents) : NatCents :=
  if singleUse && drawn != 0 then 0 else limit - (drawn - if notRestored then 0 else paidIn)

theorem creditOpen_le (s n : Bool) (l d p : NatCents) : creditOpen s n l d p ≤ l := by
  unfold creditOpen
  split
  · exact Nat.zero_le _
  · exact Nat.sub_le _ _

/-- Whether the bank must insure pledged goods for the client.
    [RD:1942:262 art. 1847] «se, per la natura, il valore o l'ubicazione di esse, l'assicurazione risponde alle cautele d'uso» -/
def mustInsure (usualPrecaution : Finding) : Option Bool := usualPrecaution.decide true false

/-- Expenses for the custody of pledged goods and securities that the bank can claim beside its price.
    [RD:1942:262 art. 1848] «La banca, oltre al corrispettivo dovutole, ha diritto al rimborso delle spese occorse per la custodia delle merci e
    dei titoli, salvo che ne abbia acquistato la disponibilita'.» -/
def custodyExpenses (spent : NatCents) (bankMayDispose : Bool) : NatCents := if bankMayDispose then 0 else spent

/-- Whether the bank may sell the pledge of an advance because its value has fallen. `warned`: more security was asked for within the usual
    time, with the warning that the pledge will be sold. The second paragraph of art. 2797 also gives the debtor five days to oppose the sale
    (`Security.maySell`, where `otherTerm` is explained). Reading adopted: they run from the request with the warning, because art. 1850 does
    not refer to the first paragraph, on the demand served by a court officer; one could also ask for that demand.
    [RD:1942:262 art. 1850] «con la diffida che, in mancanza, si procedera' alla vendita dei titoli o delle merci dati in pegno. Se il debitore
    non ottempera alla richiesta, la banca puo' procedere alla vendita a norma del secondo e quarto comma dell'art. 2797.»
    [RD:1942:262 art. 2797] «Se entro cinque giorni dall'intimazione non e' proposta opposizione, o se questa e' rigettata» -/
def maySellPledge (valueNow atContract : NatCents) (warned supplied : Bool) (daysSinceRequest otherTerm : Option Nat)
    (o : Civil.Security.Opposition) : Bool :=
  BankOperations.supplementDue valueNow atContract && warned && !supplied && Civil.Security.maySell daysSinceRequest otherTerm o

/-- How the pledge is sold. -/
inductive PledgeSale where
  | publicAuction
  /-- At the current price; `authorized`: through a person authorized for such acts. -/
  | currentPrice (hasMarketPrice authorized : Bool)
  /-- In another form; `agreed`: agreed by the parties. -/
  | otherForm (agreed : Bool)
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2797] «puo' far vendere la cosa al pubblico incanto, o, se la cosa ha un prezzo di mercato, anche a prezzo corrente, a
    mezzo di persona autorizzata a tali atti»
    [RD:1942:262 art. 2797] «Per la vendita della cosa data in pegno le parti possono convenire forme diverse.» -/
def PledgeSale.allowed : PledgeSale → Bool
  | .publicAuction => true
  | .currentPrice market authorized => market && authorized
  | .otherForm agreed => agreed

/-- A fall of less than a tenth never allows the sale by this article. -/
theorem no_sale_below_a_tenth (v c : NatCents) (w s : Bool) (d t : Option Nat) (o : Civil.Security.Opposition) (h : 9 * c < 10 * v) :
    maySellPledge v c w s d t o = false := by
  have : ¬ 10 * v ≤ 9 * c := Nat.not_le.mpr h
  simp [maySellPledge, BankOperations.supplementDue, this]

/-- What the client owes at once after the sale.
    [RD:1942:262 art. 1850] «La banca ha diritto al rimborso immediato del residuo non soddisfatto col ricavato della vendita.» -/
def dueAtOnce (secured proceeds : NatCents) : NatCents := secured - proceeds

end ItalianLaw.Business.CustodyOfSecurities
