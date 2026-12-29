import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Public.Days

/-!
# Payment services: rights and duties of user and provider

From which rules a framework contract may depart, and with whom; charges; notice and refund of payments that were not
authorized; the loss that the payer bears; refunds of authorized payments; receipt, revocation and time of execution;
wrong identifiers and payments not or badly executed. D.Lgs. 27 January 2010, n. 11, title II.

Information, form, change and end of the framework contract are in the banking act: see `BankContracts.lean`. For a surcharge
on a means of payment art. 3 here has no exception, while art. 62 of the code of consumers knows expressly provided cases:
`Consumers.surchargeLimit` takes `surchargeForbidden` as an input.

    COVERS DLGS:2010:11 1-32
    LEFT OUT DLGS:2010:11 1: definitions; the kind of user, order and instrument are inputs
    LEFT OUT DLGS:2010:11 2: list of the operations outside the decree (cash, cheques, limited networks, telephone bills and others)
    LEFT OUT DLGS:2010:11 5-bis, 5-ter, 5-quater, 6-bis: relations with third providers that initiate, inform or ask for funds
    LEFT OUT DLGS:2010:11 6-ter: statistics on fraud
    LEFT OUT DLGS:2010:11 7: duties of the user; how badly he broke them is the input `Misuse.breach`
    LEFT OUT DLGS:2010:11 8: duties on credentials, except their effect on the loss and the cost of a notice
    LEFT OUT DLGS:2010:11 10-bis: when strong authentication is required, for which it refers to rules of the Union
    LEFT OUT DLGS:2010:11 11, 25-bis: what the account provider and an initiating provider owe each other
    LEFT OUT DLGS:2010:11 26: other damages follow the rules of the contract
    LEFT OUT DLGS:2010:11 27: recourse between providers
    LEFT OUT DLGS:2010:11 29: personal data
    LEFT OUT DLGS:2010:11 30, 30-bis: access of providers to payment systems
    LEFT OUT DLGS:2010:11 32, 32-bis, 32-ter, 32-quater, 32-quinquies: fines and controls
-/

namespace ItalianLaw.Business.PaymentServices

open ItalianLaw.Core

/-! ## From which rules the contract may depart -/

/-- Rules of title II, by article. -/
inductive Rule where
  | chargesForDuties       -- 3(1)
  | eachPaysHisProvider    -- 3(2)
  | noSurcharge            -- 3(4)
  | consentRevocable       -- 5(4)
  | proof                  -- 10(1) and (2)
  | refundUnauthorized     -- 11
  | payersLoss             -- 12
  | blockedFunds           -- 12-bis
  | refundAuthorized       -- 13 and 14
  | irrevocability         -- 17, except (3)
  | directDebitRevocation  -- 17(3)
  | fullAmount             -- 18
  | executionTime          -- 20(1)
  | cashAndNoAccount       -- 21 and 22
  | valueDate              -- 23
  | badExecution           -- 25
  | recourse               -- 27
  deriving DecidableEq, Repr

inductive User where
  | consumer
  | microEnterprise
  | other
  deriving DecidableEq, Repr

/-- Whether the parties may agree under art. 2 that the rule does not apply, wholly or in part. Other articles allow more: art. 4
    for instruments of low value (below), art. 19 on the times of execution of payments not in euros (`mostDays`).
    [DLGS:2010:11 art. 2] «se l'utente dei servizi di pagamento non e' un consumatore, le parti possono convenire che gli
    articoli 3, comma 1, 5, comma 4, 10, commi 1 e 2, 12, 12-bis, 13, 14, 17 e 25 non siano in tutto o in parte applicati»
    [DLGS:2010:11 art. 2] «le microimprese sono equiparate ai consumatori; tuttavia, le parti possono convenire che gli articoli
    13, 14 e 17, comma 3 non siano in tutto o in parte applicati» -/
def Rule.mayBeExcluded (r : Rule) : User → Bool
  | .consumer => false
  | .microEnterprise => r == .refundAuthorized || r == .directDebitRevocation
  | .other => r == .chargesForDuties || r == .consentRevocable || r == .proof || r == .payersLoss || r == .blockedFunds ||
      r == .refundAuthorized || r == .irrevocability || r == .directDebitRevocation || r == .badExecution

/-- What can be excluded with a small enterprise can be excluded with a large one. -/
theorem micro_less_than_other (r : Rule) (h : r.mayBeExcluded .microEnterprise = true) : r.mayBeExcluded .other = true := by
  cases r <;> simp_all [Rule.mayBeExcluded]

/-- Under art. 2 the parties cannot exclude the refund of a payment that was not authorized, whoever the user is (for
    instruments of low value see `Instrument.refundExcludable`). With a company they can exclude the rule on who bears the loss
    and the one on proof, which decide how much this refund is worth. -/
theorem refund_cannot_be_excluded (u : User) :
    Rule.mayBeExcluded .refundUnauthorized u = false ∧ Rule.mayBeExcluded .payersLoss .other = true ∧
    Rule.mayBeExcluded .proof .other = true := by
  cases u <;> decide

/-- Payments by currency and place of the providers. -/
inductive Zone where
  /-- Currency of a member state, all providers in the Union. -/
  | unionCurrency
  /-- Another currency, all providers in the Union. -/
  | otherCurrency
  /-- Only one provider in the Union, any currency. -/
  | oneProviderOutside
  deriving DecidableEq, Repr

/-- Whether the rule applies, for the part of the payment made in the Union.
    [DLGS:2010:11 art. 2] «Il titolo II del presente decreto legislativo, salvo gli articoli da 18 a 22»
    [DLGS:2010:11 art. 2] «Il titolo II, salvo l'articolo 3, commi 2 e 4, gli articoli 13, 14 e 18, l'articolo 20, comma 1, e
    gli articoli 25 e 27», «laddove soltanto uno dei prestatori di servizi di pagamento sia insediato nell'Unione europea» -/
def Rule.appliesIn (r : Rule) : Zone → Bool
  | .unionCurrency => true
  | .otherCurrency => !(r == .fullAmount || r == .executionTime || r == .cashAndNoAccount)
  | .oneProviderOutside => !(r == .eachPaysHisProvider || r == .noSurcharge || r == .refundAuthorized || r == .fullAmount ||
      r == .executionTime || r == .badExecution || r == .recourse)

/-- The rules on payments that were not authorized follow the payment everywhere. -/
theorem unauthorized_everywhere (z : Zone) :
    Rule.appliesIn .refundUnauthorized z = true ∧ Rule.appliesIn .payersLoss z = true ∧ Rule.appliesIn .proof z = true := by
  cases z <;> decide

/-! ## Instruments of low value -/

/-- Limits of the contract on an instrument, in cents; `none`: no such limit. -/
structure Instrument where
  perPayment : Option NatCents
  spending : Option NatCents
  stored : Option NatCents
  prepaid : Bool
  /-- Both providers are in Italy. -/
  domestic : Bool
  cannotBeBlocked : Bool
  /-- Used anonymously, or the provider cannot for technical reasons prove the authorization. -/
  anonymousOrUnprovable : Bool

private def within (limit : Option NatCents) (most : NatCents) : Bool :=
  match limit with
  | some x => decide (x ≤ most)
  | none => false

/-- Whether the instrument is one of low value; `none` for a prepaid one with a limit between 150 and 500 euros that is not
    domestic: the words on 500 euros stand in the sentence on domestic payments, and it is not clear whether they depend on it.
    [DLGS:2010:11 art. 4] «singole operazioni di pagamento di importo non superiore a 30 euro o che presentano un limite di
    spesa complessivo di 150 euro o che sono avvalorati per un importo che in nessun momento supera i 150 euro»
    [DLGS:2010:11 art. 4] «Gli importi di cui al comma 1 sono raddoppiati quando i prestatori di servizi di pagamento del
    pagatore e del beneficiario sono insediati in Italia; per gli strumenti di pagamento prepagati il limite di 150 euro e'
    elevato a 500 euro.» The Bank of Italy may set other amounts. -/
def Instrument.lowValue (i : Instrument) : Option Bool :=
  let k := if i.domestic then 2 else 1
  if within i.perPayment (k * euros 30) || within i.spending (k * euros 150) || within i.stored (k * euros 150) then some true
  else if i.prepaid && (within i.spending (euros 500) || within i.stored (euros 500)) then
    if i.domestic then some true else none
  else some false

/-- Whether for an instrument of low value the framework contract may exclude, also towards a consumer, the rules on the loss of
    the payer after notice (12(1) and (2)).
    [DLGS:2010:11 art. 4] «non si applicano se lo strumento di pagamento non puo' essere bloccato o non puo' esserne impedito
    l'ulteriore utilizzo» -/
def Instrument.lossAfterNoticeExcludable (i : Instrument) : Option Bool :=
  if i.cannotBeBlocked then i.lowValue else some false

/-- The same for proof (10), refund (11) and the other rules on the loss of the payer (12(3) and (4)).
    [DLGS:2010:11 art. 4] «gli articoli 10, 11 e 12, commi 3 e 4, non si applicano se lo strumento di pagamento e' utilizzabile
    in forma anonima o se, a causa delle caratteristiche dello strumento, il prestatore di servizi di pagamento non e' in grado
    di dimostrare che l'operazione di pagamento e' stata autorizzata» The contract may also exclude the notice of an evident
    refusal, «in deroga all'articolo 16, comma 2»; revocation, «in deroga all'articolo 17»; and set other times of execution,
    «in deroga agli articoli 20 e 21». -/
def Instrument.refundExcludable (i : Instrument) : Option Bool :=
  if i.anonymousOrUnprovable then i.lowValue else some false

/-- The limits themselves are still low: 30 euros a payment abroad, 60 at home. -/
theorem low_value_thresholds (x : NatCents) :
    (Instrument.lowValue ⟨some x, none, none, false, false, true, true⟩ = some true ↔ x ≤ euros 30) ∧
    (Instrument.lowValue ⟨some x, none, none, false, true, true, true⟩ = some true ↔ x ≤ euros 60) := by
  constructor <;> simp [Instrument.lowValue, within, euros]

/-- Electronic money to which artt. 11 and 12 do not apply, without any agreement.
    [DLGS:2010:11 art. 4] «Gli articoli 11 e 12 non si applicano alla moneta elettronica quando le modalita' di funzionamento
    del relativo circuito non consentono al prestatore di servizi di pagamento di congelare il conto su cui e' caricata la
    moneta elettronica o di bloccare lo strumento di pagamento e lo strumento prevede limiti di avvaloramento non superiori a
    euro 500.» -/
def electronicMoneyWithoutRefund (cannotBeFrozenOrBlocked : Bool) (greatestStored : NatCents) : Bool :=
  cannotBeFrozenOrBlocked && decide (greatestStored ≤ euros 500)

/-! ## Charges -/

inductive Charge where
  | information
  | correctiveMeasure
  /-- Notice that an order is refused. -/
  | refusal (objectivelyJustified : Bool)
  /-- Revocation after the time in which it is free to the user. -/
  | lateRevocation
  /-- Recovery of funds sent to a wrong identifier. -/
  | recovery
  /-- Notice of loss, theft or misuse of the instrument. -/
  | lossNotice
  | replacementOfInstrument
  deriving DecidableEq, Repr

/-- Whether the provider may ask the charge. `agreed`: the contract provides for it. How high it may be is not a number:
    [DLGS:2010:11 art. 3] «in modo da risultare adeguate e coerenti con i costi effettivamente sostenuti»
    [DLGS:2010:11 art. 3] «non puo' addebitare all'utente dei servizi di pagamento le spese sostenute per l'adempimento dei
    propri obblighi di informazione o per l'adozione di misure correttive e preventive ai sensi del presente Titolo, salvo
    quanto previsto negli articoli 16, comma 4, 17, comma 5, e 24, comma 2»
    [DLGS:2010:11 art. 16] «Ove il rifiuto di un ordine di pagamento sia obiettivamente giustificato, il prestatore di servizi
    di pagamento puo' addebitare spese ragionevoli per la comunicazione all'utente, ove cio' sia stato concordato tra le parti.»
    [DLGS:2010:11 art. 17] «puo' addebitare le spese della revoca solo qualora cio' sia previsto nel contratto quadro»
    [DLGS:2010:11 art. 24] «Ove previsto nel contratto quadro, il prestatore di servizi di pagamento addebita all'utente le
    spese sostenute per il recupero dei fondi.»
    [DLGS:2010:11 art. 8] «a titolo gratuito, addebitandogli eventualmente solo i costi di sostituzione dello strumento di
    pagamento» -/
def Charge.allowed (c : Charge) (agreed : Bool) : Bool :=
  match c with
  | .information | .correctiveMeasure | .lossNotice => false
  | .refusal justified => justified && agreed
  | .lateRevocation | .recovery | .replacementOfInstrument => agreed

/-- Whether the payee may charge the payer for paying with a payment instrument. The ban has no exception for costs really
    borne.
    [DLGS:2010:11 art. 3] «Il beneficiario non puo' applicare a carico del pagatore spese relative all'utilizzo di strumenti di
    pagamento.» -/
def surchargeForbidden (z : Zone) : Bool := Rule.appliesIn .noSurcharge z

/-- Part of the payment that reaches the payee. `ownFee`: fee of his own provider that he agreed to have kept back.
    [DLGS:2010:11 art. 18] «trasferiscono la totalita' dell'importo dell'operazione e non trattengono spese sull'importo
    trasferito»
    [DLGS:2010:11 art. 18] «In deroga al comma 1, il beneficiario e il prestatore di servizi di pagamento di cui si avvale
    possono concordare che quest'ultimo trattenga le proprie spese sull'importo trasferito prima di accreditarlo» -/
def reachesPayee (amount : NatCents) (ownFee : Option NatCents) : NatCents := amount - ownFee.getD 0

/-! ## Instruments: block and refusal -/

/-- Ground on which the provider blocks an instrument. -/
inductive BlockGround where
  | security
  | suspectedFraud
  /-- Instrument with a line of credit: significantly higher risk that the payer cannot pay. -/
  | creditRisk
  | anotherReason
  deriving DecidableEq, Repr

/-- [DLGS:2010:11 art. 6] «Il contratto quadro puo' prevedere il diritto del prestatore di servizi di pagamento di bloccare
    l'utilizzo di uno strumento di pagamento al ricorrere di giustificati motivi connessi con uno o piu' dei seguenti elementi»,
    then the three. The payer is told «in anticipo rispetto al blocco dello strumento di pagamento o al piu' tardi
    immediatamente dopo, salvo che tale informazione non debba essere fornita in quanto in contrasto con obiettivi di ordine
    pubblico o di pubblica sicurezza». -/
def blockAllowed (inContract instrumentWithCredit : Bool) : BlockGround → Bool
  | .security | .suspectedFraud => inContract
  | .creditRisk => inContract && instrumentWithCredit
  | .anotherReason => false

/-- Whether the provider of the payer's account may refuse an authorized order.
    [DLGS:2010:11 art. 16] «Quando tutte le condizioni previste dal contratto quadro sono soddisfatte, il prestatore di servizi
    di pagamento di radicamento del conto del pagatore non puo' rifiutare di eseguire un ordine di pagamento autorizzato»,
    «salvo che cio' risulti contrario a disposizioni di diritto dell'Unione europea o nazionale». The refusal is notified,
    «salvo che tale informazione non debba essere fornita in quanto in contrasto con obiettivi di ordine pubblico». -/
def mayRefuseOrder (conditionsOfContractMet againstLaw : Bool) : Bool := !conditionsOfContractMet || againstLaw

/-- Whether funds may be blocked for a card payment of unknown amount started by the payee.
    [DLGS:2010:11 art. 12-bis] «puo' bloccare i fondi sul conto di pagamento del pagatore solo se quest'ultimo ha acconsentito a
    che sia bloccato un importo predeterminato» -/
def mayBlockFunds (block : NatCents) (consentedTo : Option NatCents) : Bool :=
  match consentedTo with
  | some x => decide (block ≤ x)
  | none => false

/-! ## Payments that were not authorized -/

/-- Whether the payment counts as authorized.
    [DLGS:2010:11 art. 5] «In assenza del consenso, un'operazione di pagamento non puo' considerarsi autorizzata.» «nella forma
    e secondo la procedura concordata nel contratto quadro o nel contratto relativo a singole operazioni di pagamento» «Le
    operazioni di pagamento eseguite dopo la revoca non sono considerate autorizzate.» The revocation counts «purche' cio'
    avvenga prima che l'ordine di pagamento diventi irrevocabile ai sensi dell'articolo 17» (`mayRevoke`). -/
def authorized (consentInAgreedForm revokedInTime : Bool) : Bool := consentInAgreedForm && !revokedInTime

/-- What the provider can prove when the user denies the authorization: whether the payment is lost for the provider at once
    (`some false`) or is left to the assessment of the evidence (`none`).
    [DLGS:2010:11 art. 10] «e' onere del prestatore di servizi di pagamento provare che l'operazione di pagamento e' stata
    autenticata, correttamente registrata e contabilizzata e che non ha subito le conseguenze del malfunzionamento delle
    procedure necessarie per la sua esecuzione o di altri inconvenienti»
    [DLGS:2010:11 art. 10] «non e' di per se' necessariamente sufficiente a dimostrare che l'operazione sia stata autorizzata
    dall'utente medesimo, ne' che questi abbia agito in modo fraudolento o non abbia adempiuto con dolo o colpa grave a uno o
    piu' degli obblighi di cui all'articolo 7» -/
def providerProof (authenticated recorded noMalfunction : Bool) : Option Bool :=
  if authenticated && recorded && noMalfunction then none else some false

/-- Whether the notice of a wrong debit (or credit) keeps the right to have it put right; `none` while the lack of delay is not
    assessed. `agreed`: another period, which only users other than consumers and micro-enterprises can agree.
    [DLGS:2010:11 art. 9] «ha il diritto di ottenerne la rettifica solo se comunica senza indugio tale circostanza al proprio
    prestatore di servizi di pagamento», «La comunicazione deve essere in ogni caso effettuata entro 13 mesi dalla data di
    addebito, nel caso del pagatore, o di accredito, nel caso del beneficiario.»
    [DLGS:2010:11 art. 9] «Il termine di 13 mesi non opera se il prestatore di servizi di pagamento ha omesso di fornire o
    mettere a disposizione le informazioni relative all'operazione di pagamento». For a third provider: [DLGS:2010:11 art. 9]
    «fatti salvi gli articoli 11, comma 2-bis, e 25-bis, comma 1».
    [DLGS:2010:11 art. 2] «Le parti possono altresi' concordare un periodo di tempo diverso per effettuare la comunicazione di
    operazioni non autorizzate o effettuate in modo inesatto di cui all'articolo 9» Reading adopted: missing information sets
    aside an agreed period too; the words name only the thirteen months. -/
def noticeInTime (u : User) (agreed : Option Span) (booked notice : Date) (informed : Bool) (withoutDelay : Finding) : Option Bool :=
  let period : Span := match u with
    | .other => agreed.getD (.months 13)
    | _ => .months 13
  if informed && !decide (notice ≤ plainExpiry booked period) then some false else withoutDelay.decide true false

/-- A clause that shortens the period has no effect for a consumer. -/
theorem consumer_keeps_thirteen_months (a : Option Span) (b n : Date) (i : Bool) (f : Finding) :
    noticeInTime .consumer a b n i f = noticeInTime .consumer none b n i f := rfl

/-- First operating day after `d`; `operating` says on which days the provider works. Looks thirty days ahead. -/
def nextOperating (operating : Date → Bool) (d : Date) : Date := rollForward operating 30 (d.addDays 1)

theorem nextOperating_after (op : Date → Bool) (d : Date) (h : Public.Modern d) : d < nextOperating op d := by
  have e := Public.toEpochDays_addDays d 1 (by unfold Public.Modern at h; omega)
  have b := (Public.rollForward_bounds op 30 (d.addDays 1) (by unfold Public.Modern at *; omega)).1
  show d.toEpochDays < (rollForward op 30 (d.addDays 1)).toEpochDays
  omega

/-- Last day of the refund, from the day on which the provider learns of the payment. A well-founded suspicion of fraud,
    notified to the Bank of Italy, suspends it. The liability falls away in the cases of art. 28, quoted at
    `BadExecution.payersProviderRefunds`.
    [DLGS:2010:11 art. 11] «Fatto salvo l'articolo 9, nel caso in cui sia stata eseguita un'operazione di pagamento non
    autorizzata, il prestatore di servizi di pagamento rimborsa al pagatore l'importo dell'operazione medesima immediatamente e
    in ogni caso al piu' tardi entro la fine della giornata operativa successiva a quella in cui prende atto dell'operazione o
    riceve una comunicazione in merito.»
    [DLGS:2010:11 art. 11] «In caso di motivato sospetto di frode, il prestatore di servizi di pagamento puo' sospendere il
    rimborso» A refund is not final: [DLGS:2010:11 art. 11] «Il rimborso di cui ai commi precedenti non preclude la possibilita'
    per il prestatore di servizi di pagamento di dimostrare, anche in un momento successivo, che l'operazione di pagamento era
    stata autorizzata.» -/
def refundBy (operating : Date → Bool) (learned : Date) (suspendedForFraud : Bool) : Option Date :=
  if suspendedForFraud then none else some (nextOperating operating learned)

/-- Payments made with an instrument without authorization. -/
structure Misuse where
  /-- Lost before and after the notice of loss, theft or misuse. -/
  beforeNotice : NatCents
  afterNotice : NatCents
  /-- Fraud of the payer, as proved by the provider. -/
  fraud : Bool
  /-- Fault with which the payer broke the duties of art. 7, as proved by the provider. -/
  breach : Fault
  /-- Theft, loss or misappropriation of the instrument. -/
  instrumentTaken : Bool
  /-- The provider offered no adequate means to give the notice at any time. -/
  noMeansOfNotice : Bool
  strongAuthentication : Bool
  /-- The payer could not notice the theft or loss before a payment. -/
  notNoticeable : Bool
  /-- Acts of staff, agents or branches of the provider or of those to whom it has outsourced. -/
  causedByProvider : Bool
  /-- Lost on the way when the provider sent instrument or credentials. -/
  lostInDispatch : Bool

def Misuse.total (m : Misuse) : NatCents := m.beforeNotice + m.afterNotice

/-- The provider bears the whole loss unless the payer acted with fraud. -/
def Misuse.protected (m : Misuse) : Bool :=
  m.noMeansOfNotice || !m.strongAuthentication || m.notNoticeable || m.causedByProvider || m.lostInDispatch

/-- The most that the payer can be made to bear, where the contract does not depart from art. 12 (`Rule.mayBeExcluded`,
    `Instrument.refundExcludable`).
    [DLGS:2010:11 art. 12] «Salvo il caso in cui abbia agito in modo fraudolento, l'utente non sopporta alcuna perdita derivante
    dall'utilizzo di uno strumento di pagamento smarrito, sottratto o utilizzato indebitamente intervenuto dopo la
    comunicazione»
    [DLGS:2010:11 art. 12] «Salvo il caso in cui abbia agito in modo fraudolento, l'utente non e' responsabile delle perdite»,
    «quando il prestatore di servizi di pagamento non ha adempiuto all'obbligo di cui all'articolo 8, comma 1, lettera c).
    2-bis. Salvo il caso in cui abbia agito in modo fraudolento, il pagatore non sopporta alcuna perdita se il prestatore di
    servizi di pagamento non esige un'autenticazione forte del cliente», «non potevano essere notati dallo stesso prima di un
    pagamento, salvo il caso in cui abbia agito in modo fraudolento, o se la perdita e' stata causata da atti o omissioni di
    dipendenti, agenti o succursali»
    [DLGS:2010:11 art. 8] «I rischi derivanti dalla spedizione di uno strumento di pagamento o delle relative credenziali di
    sicurezza personalizzate sono a carico del prestatore di servizi di pagamento.»
    [DLGS:2010:11 art. 12] «Negli altri casi, salvo se abbia agito in modo fraudolento o non abbia adempiuto a uno o piu' degli
    obblighi di cui all'articolo 7, con dolo o colpa grave, il pagatore puo' sopportare, per un importo comunque non superiore a
    euro 50, la perdita relativa a operazioni di pagamento non autorizzate derivanti dall'utilizzo indebito dello strumento di
    pagamento conseguente al suo furto, smarrimento o appropriazione indebita.»
    [DLGS:2010:11 art. 12] «Qualora abbia agito in modo fraudolento o non abbia adempiuto ad uno o piu' obblighi di cui
    all'articolo 7, con dolo o colpa grave, l'utente sopporta tutte le perdite derivanti da operazioni di pagamento non
    autorizzate e non si applica il limite di 50 euro di cui al comma 3»

    Reading adopted: a payer who was grossly negligent, or broke his duties on purpose, but was not fraudulent keeps the
    protection of paragraphs 1 to 2-ter. For it: each of them excepts fraud only, while paragraph 3 excepts fraud and gross
    negligence; paragraph 3 begins with the other cases, and paragraph 4 lifts the limit of paragraph 3 and mentions no other
    protection. The other reading: paragraph 4 says all losses, so it takes the protection from him too, and he bears
    everything also without strong authentication or after the notice. `lossIfParagraphFourPrevails` gives that amount.
    Reading adopted: a fraudulent payer bears all, also if staff of the provider took part or the instrument was lost in
    dispatch, because paragraph 4 says so; the other reading is that these two cases, whose own words have no exception for
    fraud, protect him. Without theft, loss or misappropriation nothing puts a loss on a payer who was not grossly negligent. -/
def Misuse.mostBorne (m : Misuse) : NatCents :=
  if m.fraud then m.total
  else if m.protected then 0
  else if m.breach.atLeastGross then m.beforeNotice
  else if m.instrumentTaken then min m.beforeNotice (euros 50) else 0

/-- What the payer bears if paragraph 4 of art. 12 prevails over paragraphs 1 to 2-ter, the reading not adopted in
    `Misuse.mostBorne`. -/
def Misuse.lossIfParagraphFourPrevails (m : Misuse) : NatCents :=
  if m.fraud || m.breach.atLeastGross then m.total else m.mostBorne

/-- The two readings differ only for a payer who was at least grossly negligent and not fraudulent, and for him only if a
    paragraph protects him or something was lost after the notice. -/
theorem readings_agree (m : Misuse)
    (h : m.fraud = true ∨ m.breach.atLeastGross = false ∨ (m.protected = false ∧ m.afterNotice = 0)) :
    m.lossIfParagraphFourPrevails = m.mostBorne := by
  unfold Misuse.lossIfParagraphFourPrevails Misuse.mostBorne Misuse.total
  rcases h with h | h | ⟨h, k⟩
  · simp [h]
  · cases hf : m.fraud <;> simp [h]
  · cases hf : m.fraud <;> cases hb : m.breach.atLeastGross <;> simp [h, k]

/-- Least refund: what remains of the loss, if the notice was in time (`noticeInTime`). -/
def Misuse.leastRefund (m : Misuse) : NatCents := m.total - m.mostBorne

theorem Misuse.mostBorne_le_total (m : Misuse) : m.mostBorne ≤ m.total := by
  unfold Misuse.mostBorne Misuse.total
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.zero_le _
    · split
      · exact Nat.le_add_right _ _
      · split
        · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _)
        · exact Nat.zero_le _

/-- Nobody who is at most slightly negligent loses more than fifty euros. -/
theorem fifty_euros_at_most (m : Misuse) (hf : m.fraud = false) (hb : m.breach.atLeastGross = false) :
    m.mostBorne ≤ euros 50 := by
  simp only [Misuse.mostBorne, hf, hb]
  simp only [Bool.false_eq_true, ite_false]
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.min_le_right _ _
    · exact Nat.zero_le _

/-- A provider that asks for no strong authentication can recover from the payer in one case only. -/
theorem without_strong_authentication (m : Misuse) (h : m.strongAuthentication = false) (hf : m.fraud = false) :
    m.mostBorne = 0 := by
  simp [Misuse.mostBorne, Misuse.protected, h, hf]

/-- What is paid after the notice is never borne by an honest payer: two losses that differ only after the notice cost him the
    same. -/
theorem after_notice_nothing (m : Misuse) (x : NatCents) (hf : m.fraud = false) :
    Misuse.mostBorne { m with afterNotice := x } = m.mostBorne := by
  simp [Misuse.mostBorne, Misuse.protected, hf]

/-- From slight to gross negligence the share of the payer goes from fifty euros to everything. -/
theorem gross_negligence_cliff :
    Misuse.mostBorne ⟨euros 5000, 0, false, .slight, true, false, true, false, false, false⟩ = euros 50 ∧
    Misuse.mostBorne ⟨euros 5000, 0, false, .gross, true, false, true, false, false, false⟩ = euros 5000 := by decide

/-! ## Refund of authorized payments started by the payee -/

structure AuthorizedPayment where
  /-- The authorization did not state the amount. -/
  amountOpen : Bool
  /-- The amount is above what the payer could reasonably expect; not a matter of the agreed reference exchange rate. -/
  aboveExpectation : Finding
  /-- Direct debit under art. 1 of Regulation (EU) 260/2012. -/
  unionDirectDebit : Bool
  /-- For another direct debit the framework contract grants the refund without conditions. -/
  grantedByContract : Bool
  /-- The framework contract excludes the refund. -/
  excludedByContract : Bool
  /-- The payer gave the authorization directly to his own provider. -/
  authorizedDirectly : Bool
  /-- Told of the payment four weeks before in the agreed way, or this was not possible, or the authorization was given only
      after the payment. -/
  toldFourWeeksBefore : Bool

/-- [DLGS:2010:11 art. 13] «Il contratto quadro tra il pagatore e il prestatore di servizi di pagamento puo' escludere il
    diritto al rimborso se ricorrono entrambe le seguenti condizioni: a) il pagatore ha dato l'autorizzazione direttamente al
    proprio prestatore di servizi di pagamento; b) ove possibile, le informazioni sulla futura operazione di pagamento», «almeno
    quattro settimane prima della sua esecuzione» -/
def AuthorizedPayment.exclusionStands (p : AuthorizedPayment) : Bool :=
  p.excludedByContract && p.authorizedDirectly && p.toldFourWeeksBefore

/-- Whether the payer can have the whole amount back; `none` while the expectation is not assessed. With a user other than a
    consumer the contract can also leave out the whole article (`Rule.mayBeExcluded`).
    [DLGS:2010:11 art. 13] «al momento del rilascio, l'autorizzazione non specificava l'importo dell'operazione di pagamento»,
    «l'importo dell'operazione supera quello che il pagatore avrebbe potuto ragionevolmente aspettarsi», «Il rimborso
    corrisponde all'intero importo»
    [DLGS:2010:11 art. 13] «possono convenire nel contratto quadro che il pagatore ha diritto al rimborso anche a prescindere
    dalla sussistenza delle condizioni di cui al comma 1»
    [DLGS:2010:11 art. 13] «Fatto salvo quanto disposto dal comma 4, in aggiunta a quanto disposto dal comma 1, nel caso di
    addebiti diretti di cui all'articolo 1 del Regolamento (UE) n. 260/2012, il pagatore ha un diritto incondizionato al
    rimborso nei termini di cui all'articolo 14.» -/
def AuthorizedPayment.refundable (p : AuthorizedPayment) : Option Bool :=
  if p.exclusionStands then some false
  else if p.unionDirectDebit || p.grantedByContract then some true
  else if p.amountOpen then p.aboveExpectation.decide true false else some false

/-- FINDING: the unconditional right to the refund of a direct debit has a condition. The paragraph that grants it reserves the
    one that lets the framework contract exclude the refund, so a payer who authorized the debit with his own bank and was told
    four weeks before can be left without it. Art. 14 does not repeat the reservation: [DLGS:2010:11 art. 14] «Il diritto del
    prestatore di servizi di pagamento di rifiutare il rimborso di cui al comma 2 non si applica nel caso di cui all'articolo
    13, comma 3-bis.» Reading adopted: this forbids a refusal where the right exists, and does not give back a right that the
    contract has excluded, since only art. 13 says when it exists. -/
theorem unconditional_refund_excludable (p : AuthorizedPayment) (h : p.unionDirectDebit = true) :
    p.refundable = some false ↔ p.exclusionStands = true := by
  unfold AuthorizedPayment.refundable
  split <;> simp_all

/-- Last day of the request, from the debit. [DLGS:2010:11 art. 14] «entro otto settimane dalla data in cui i fondi sono stati
    addebitati» The provider pays or gives its reasons [DLGS:2010:11 art. 14] «entro dieci giornate operative dalla ricezione
    della richiesta»; reasons for a refusal are not admitted for the direct debits of the Union: [DLGS:2010:11 art. 14] «non si
    applica nel caso di cui all'articolo 13, comma 3-bis». -/
def requestBy (debited : Date) : Date := plainExpiry debited (.days 56)

/-! ## Receipt, revocation, execution -/

/-- Day on which an order counts as received. `afterCutOff`: after the hour, close to the end of the day, set by the provider.
    [DLGS:2010:11 art. 15] «Se il momento della ricezione non ricorre in una giornata operativa per il prestatore di servizi di
    pagamento di cui si avvale il pagatore, l'ordine di pagamento si intende ricevuto la giornata operativa successiva.» «oltre
    il quale gli ordini di pagamento ricevuti si considerano ricevuti la giornata operativa successiva» For an order to be
    executed on an agreed day `arrived` is that day: [DLGS:2010:11 art. 15] «il momento della ricezione coincide con il giorno
    convenuto. Ove il giorno convenuto non sia una giornata operativa per il prestatore di servizi di pagamento, l'ordine si
    intende ricevuto la giornata operativa successiva.» -/
def receivedOn (operating : Date → Bool) (arrived : Date) (afterCutOff : Bool) : Date :=
  if operating arrived && !afterCutOff then arrived else nextOperating operating arrived

/-- An order still under the control of the payer or not. -/
inductive Order where
  /-- Given by the payer to his provider. -/
  | direct (received : Bool)
  /-- Started by the payee or by a provider that initiates payments. -/
  | throughAnother (consentGiven : Bool)
  | directDebit (day : Date)
  | onAgreedDay (day : Date)
  deriving DecidableEq, Repr

/-- Last operating day before `day`. Looks thirty days back. -/
def previousOperating (operating : Date → Bool) (day : Date) : Date := Public.rollBackward operating 30 (day.addDays (-1))

/-- Whether the user alone can still revoke the order today. Afterwards an agreement with the providers is needed, and for a
    payment started by the payee his consent as well: [DLGS:2010:11 art. 17] «l'ordine di pagamento puo' essere revocato solo se
    e' stato concordato tra l'utente e i prestatori di servizi di pagamento interessati».
    [DLGS:2010:11 art. 17] «Fatte salve le disposizioni di cui al presente articolo, una volta ricevuto dal prestatore di
    servizi di pagamento del pagatore, l'ordine di pagamento non puo' essere revocato dall'utente.»
    [DLGS:2010:11 art. 17] «Fatto salvo quanto previsto all'articolo 5, comma 4, se l'operazione di pagamento e' disposta da un
    prestatore di servizi di disposizione di ordine di pagamento o su iniziativa del beneficiario o per il suo tramite, il
    pagatore non puo' revocare l'ordine di pagamento dopo aver prestato il proprio consenso»
    [DLGS:2010:11 art. 17] «Nel caso di addebito diretto e fatti salvi i diritti di rimborso, il pagatore puo' revocare l'ordine
    di pagamento non oltre la fine della giornata operativa precedente il giorno concordato per l'addebito dei fondi.»
    [DLGS:2010:11 art. 17] «Nel caso di cui all'articolo 15, comma 2, l'utente puo' revocare un ordine di pagamento non oltre la
    fine della giornata operativa precedente il giorno concordato.» -/
def mayRevoke (operating : Date → Bool) (today : Date) : Order → Bool
  | .direct received => !received
  | .throughAnother consentGiven => !consentGiven
  | .directDebit day | .onAgreedDay day => decide (today ≤ previousOperating operating day)

/-- Most operating days for which the parties can agree, from the receipt of the order; `none`: this law sets no limit. `euro`:
    payment in euros, or cross-border with a single conversion between the euro and the currency of a member state. Art. 20,
    paragraph 1, holds only where `Rule.appliesIn` says so. Reading adopted: the limit of four days is for payments not in euros,
    of which its paragraph speaks; for those in euros the term of art. 20 can only be lengthened as that article says.
    [DLGS:2010:11 art. 20] «entro la fine della giornata operativa successiva. Se convenuto tra le parti, per le operazioni di
    pagamento disposte su supporto cartaceo, tale termine massimo puo' essere prorogato di una ulteriore giornata operativa.»
    [DLGS:2010:11 art. 19] «La presente sezione e' applicabile anche ad operazioni di pagamento diverse da quelle di cui al
    comma 1, a meno che non sia diversamente convenuto dall'utente e dal prestatore di servizi di pagamento. Resta comunque
    ferma l'applicazione dell'articolo 23, che non puo' essere oggetto di deroga contrattuale. Per le operazioni di pagamento
    effettuate nel territorio dell'Unione europea», «tale termine non puo' essere superiore a quattro giornate operative dal
    momento della ricezione dell'ordine di pagamento» -/
def mostDays (z : Zone) (euro paper : Bool) : Option Nat :=
  if Rule.appliesIn .executionTime z then some (if !euro then 4 else if paper then 2 else 1) else none

def operatingDaysAfter (operating : Date → Bool) : Nat → Date → Date
  | 0, d => d
  | n + 1, d => operatingDaysAfter operating n (nextOperating operating d)

/-- Day by which the amount is on the account of the payee's provider. `agreed`: operating days agreed, if any; without an
    agreement it is one, where art. 20 applies. `none`: a longer time was agreed than the law allows, and the articles do not say
    what takes its place; or art. 20 does not apply (another currency than those of the member states, or a provider outside the
    Union) and nothing was agreed. -/
def executedBy (operating : Date → Bool) (received : Date) (z : Zone) (euro paper : Bool) (agreed : Option Nat) : Option Date :=
  match mostDays z euro paper, agreed with
  | some _, none => some (operatingDaysAfter operating 1 received)
  | some most, some days => if days ≤ most then some (operatingDaysAfter operating days received) else none
  | none, _ => agreed.map fun days => operatingDaysAfter operating days received

/-- An order given on Friday 5 June 2026 after the cut-off to a bank closed on Saturdays and holidays counts as received on
    Monday and is executed by Tuesday. -/
theorem weekend_example :
    let op : Date → Bool := fun d => !d.isHolidayIT && d.dayOfWeek != .saturday
    receivedOn op ⟨2026, 6, 5⟩ true = ⟨2026, 6, 8⟩ ∧
    executedBy op ⟨2026, 6, 8⟩ .unionCurrency true false none = some ⟨2026, 6, 9⟩ ∧
    executedBy op ⟨2026, 6, 8⟩ .unionCurrency true false (some 2) = none := by decide +kernel

/-- When cash paid into an account becomes available and bears its value date.
    [DLGS:2010:11 art. 22] «Quando un consumatore versa contanti su un conto di pagamento nella valuta in cui il conto e'
    denominato, il prestatore di servizi di pagamento applica la data di ricezione dei fondi quale data valuta», «Se l'utente
    non e' un consumatore, l'importo e' reso disponibile e la valuta datata al piu' tardi la giornata operativa successiva alla
    ricezione dei fondi.» For micro-enterprises:
    [DLGS:2010:11 art. 2] «le microimprese sono equiparate ai consumatori» -/
def cashAvailable (operating : Date → Bool) (paidIn : Date) : User → Date
  | .consumer | .microEnterprise => paidIn
  | .other => nextOperating operating paidIn

/-- Whether the value date of a credit is lawful. No contract can depart from this rule (art. 19).
    [DLGS:2010:11 art. 23] «La data valuta dell'accredito sul conto di pagamento del beneficiario non puo' essere successiva
    alla giornata operativa in cui l'importo dell'operazione di pagamento viene accreditato sul conto del prestatore di servizi
    di pagamento del beneficiario.» The money itself is at the disposal of the payee at once, unless there is a conversion with a
    currency outside the Union: [DLGS:2010:11 art. 23] «non appena tale importo e' accreditato sul conto del prestatore medesimo»;
    also without an account at the provider: [DLGS:2010:11 art. 21] «quest'ultimo mette i fondi ricevuti a disposizione del
    beneficiario». -/
def creditValueDateLawful (valueDate creditedToProvider : Date) : Bool := decide (valueDate ≤ creditedToProvider)

/-- [DLGS:2010:11 art. 23] «La data valuta dell'addebito sul conto di pagamento del pagatore non puo' precedere la giornata
    operativa in cui l'importo dell'operazione di pagamento e' addebitato sul medesimo conto di pagamento.» -/
def debitValueDateLawful (valueDate debited : Date) : Bool := decide (debited ≤ valueDate)

/-! ## Payments not or badly executed -/

/-- What the provider of the payer can prove about the arrival of the amount at the provider of the payee. -/
inductive Arrival where
  /-- Within the time of art. 20, paragraph 1. -/
  | inTime
  | late
  | notProved
  deriving DecidableEq, Repr

/-- An order given by the payer that went wrong. -/
structure BadExecution where
  /-- The unique identifier that the payer gave was wrong. -/
  wrongIdentifier : Bool
  arrival : Arrival
  /-- Notice under art. 9 was in time (`noticeInTime`). -/
  noticeInTime : Bool
  /-- Fortuitous event, force majeure, or conduct imposed by another law. -/
  forceMajeure : Bool

/-- Whether the provider of the payer refunds the amount. If the other provider got the money, that one answers to the payee.
    `none`: the amount arrived late. Paragraph 1 then leaves the provider of the payer liable, but paragraph 2 orders the refund
    only of a payment not executed or executed wrongly, and does not name the late one:
    [DLGS:2010:11 art. 25] «rimborsa senza indugio al pagatore l'importo dell'operazione di pagamento non eseguita o eseguita in
    modo inesatto»
    [DLGS:2010:11 art. 25] «Fatti salvi gli articoli 9, 24, commi 2 e 3, e 28, quando l'operazione di pagamento e' disposta dal
    pagatore, il prestatore di servizi di pagamento del pagatore e' responsabile nei confronti di quest'ultimo della corretta
    esecuzione dell'ordine di pagamento ricevuto, a meno che non sia in grado di provare», «quest'ultimo ha ricevuto l'importo
    dell'operazione conformemente all'articolo 20, comma 1»
    Not modelled: payments started by the payee, for which [DLGS:2010:11 art. 25] «Fatti salvi gli articoli 9, 24, commi 2 e 3,
    e 28, quando l'operazione di pagamento e' disposta su iniziativa del beneficiario», and the last case of a refund by the
    provider of the payer, when the other one is not liable; that duty [DLGS:2010:11 art. 25] «non si
    applica se il prestatore di servizi di pagamento del pagatore dimostra che il prestatore di servizi di pagamento del
    beneficiario ha ricevuto l'importo dell'operazione, anche se con lieve ritardo».
    [DLGS:2010:11 art. 24] «Se un ordine di pagamento e' eseguito conformemente all'identificativo unico, esso si ritiene
    eseguito correttamente per quanto concerne il beneficiario e/o il conto indicato dall'identificativo unico.» «anche qualora
    quest'ultimo abbia fornito al suo prestatore di servizi di pagamento informazioni ulteriori rispetto all'identificativo
    unico»
    [DLGS:2010:11 art. 28] «Le responsabilita' di cui agli articoli da 5 a 27 non si applicano in caso di caso fortuito o forza
    maggiore e nei casi in cui il prestatore di servizi di pagamento abbia agito in conformita' con i vincoli derivanti da altri
    obblighi di legge.» Reserved: [DLGS:2010:11 art. 2] «Resta fermo quanto stabilito dal regolamento (UE) 2024/886», which is
    not in the texts used here: what it adds, also for a wrong identifier, is left out. -/
def BadExecution.payersProviderRefunds (b : BadExecution) : Option Bool :=
  if b.wrongIdentifier || !b.noticeInTime || b.forceMajeure then some false
  else match b.arrival with
    | .inTime => some false
    | .late => none
    | .notProved => some true

/-- Under this decree a wrong identifier leaves the payer with a claim to reasonable efforts of recovery only, whatever else went
    wrong. -/
theorem wrong_identifier_no_refund (b : BadExecution) (h : b.wrongIdentifier = true) : b.payersProviderRefunds = some false := by
  simp [BadExecution.payersProviderRefunds, h]

end ItalianLaw.Business.PaymentServices
