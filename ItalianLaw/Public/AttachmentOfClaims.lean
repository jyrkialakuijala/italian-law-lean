import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Public.CivilProcedure

/-!
# Attachment in the hands of a third party

Codice di procedura civile, artt. 543 to 554: what a bank, an employer or another third party does when claims of its client or
goods it holds for him are attached: how much it must block, what must stay free, what it declares and in what form, when it may let go,
when it pays. The general shares of wages and pensions are in Public/CivilProcedure.lean (`wageAttachable`, `wageAttachableTogether`,
`pensionAttachable`, `creditedAttachable`) and are used here.

Attachment by the collection agent for taxes follows special rules: D.Lgs. 33/2025, artt. 170 and 171 (until 31 December 2026
artt. 72-bis and 72-ter D.P.R. 602/1973), with an order to pay directly and other shares of wages. Nothing here answers for it.

    COVERS RD:1940:1443 543-554
    LEFT OUT RD:1940:1443 543: contents of the deed, residence and address of the creditor, duties of the bailiff and the clerk, request for assignment or sale
    LEFT OUT RD:1940:1443 545: limits of special laws; which judge gives leave for maintenance claims
    LEFT OUT RD:1940:1443 546: how the debtor asks the judge to reduce several attachments (order within twenty days)
    LEFT OUT RD:1940:1443 549: how the judge settles a disputed declaration
    LEFT OUT RD:1940:1443 551: joining of other creditors is governed by artt. 525 and following
    LEFT OUT RD:1940:1443 552: sale and assignment of the goods that the third party holds

The duties of a keeper (*custode*), to which art. 546 refers, are not in these articles. The halt of terms in August is not modelled.
-/

namespace ItalianLaw.Public.AttachmentOfClaims

open ItalianLaw.Core

/-! ## How much is blocked -/

/-- Greatest sum the third party must keep back, in cents. `claim`: the claim stated in the *precetto*.
    [RD:1940:1443 art. 546] «Dal giorno in cui gli e' notificato l'atto previsto nell'articolo 543, il terzo e' soggetto agli obblighi che la legge
    impone al custode relativamente alle cose e alle somme da lui dovute, nei limiti dell'importo del credito precettato aumentato di
    1.000,00 euro per i crediti fino a 1.100,00 euro, di 1.600,00 euro per i crediti da 1.100,01 euro fino a 3.200,00 euro e della meta' per i
    crediti superiori a 3.200,00 euro.» Half a cent is dropped. -/
def blockLimit (claim : NatCents) : NatCents :=
  if claim ≤ 110000 then claim + 100000
  else if claim ≤ 320000 then claim + 160000
  else claim + claim / 2

/-- A larger claim never blocks less. -/
theorem blockLimit_mono {a b : NatCents} (h : a ≤ b) : blockLimit a ≤ blockLimit b := by
  unfold blockLimit; dsimp only [NatCents] at *; split <;> split <;> (try split) <;> (try split) <;> omega

/-- FINDING: one cent more of claim, from 1,100.00 to 1,100.01 euro, blocks 600.01 euro more; at 3,200.00 the next step is smooth. -/
theorem jump_at_1100 : blockLimit 110001 = blockLimit 110000 + 60001 ∧ blockLimit 320001 = blockLimit 320000 + 1 := by decide

/-- Wages, pensions and the like that were paid into the client's account at the bank. -/
structure Credited where
  /-- What is left on the account of sums credited before the day of the attachment. -/
  before : NatCents
  /-- Wages (and sums for dismissal) credited on that day or later. -/
  wagesAfter : NatCents
  /-- Pensions credited on that day or later, by the single payment. -/
  pensionsAfter : List NatCents
  /-- Other money, of no protected kind. -/
  other : NatCents
  deriving DecidableEq, Repr

/-- What the bank may hold of the money on the account, for ordinary creditors.
    [RD:1940:1443 art. 546] «gli obblighi del terzo pignorato non operano, quando l'accredito ha luogo in data anteriore al pignoramento, per un
    importo pari al triplo dell'assegno sociale; quando l'accredito ha luogo alla data del pignoramento o successivamente, gli obblighi del
    terzo pignorato operano nei limiti previsti dall'articolo 545 e dalle speciali disposizioni di legge»
    [RD:1940:1443 art. 545] «quando l'accredito ha luogo alla data del pignoramento o successivamente, le predette somme possono essere pignorate nei
    limiti previsti dal terzo, quarto, quinto e settimo comma»
    `allowance`: monthly social allowance; the article does not say "monthly" for this exemption. Which part of a mixed account
    is wages is an input. -/
def attachableOnAccount (allowance : NatCents) (c : Credited) : NatCents :=
  CivilProcedure.creditedAttachable allowance c.before + CivilProcedure.wageAttachable c.wagesAfter +
    (c.pensionsAfter.map (CivilProcedure.pensionAttachable allowance)).sum + c.other

/-- What the bank must block. -/
def mustBlock (claim allowance : NatCents) (c : Credited) : NatCents := min (blockLimit claim) (attachableOnAccount allowance c)

/-- To block the whole balance of a client who lives on wages of up to three allowances is a breach: nothing of it may be held. -/
theorem small_wage_account_stays_free (claim allowance before : NatCents) (h : before ≤ 3 * allowance) :
    mustBlock claim allowance ⟨before, 0, [], 0⟩ = 0 := by
  have : before - 3 * allowance = 0 := Nat.sub_eq_zero_of_le h
  simp [mustBlock, attachableOnAccount, CivilProcedure.creditedAttachable, CivilProcedure.wageAttachable, this]

/-- Nor may the bank ever hold more than the limit of art. 546, whatever lies on the account. -/
theorem never_above_limit (claim a : NatCents) (c : Credited) : mustBlock claim a c ≤ blockLimit claim := Nat.min_le_left _ _

/-- Whether a payment to the client or by his order is allowed after the service of the deed.
    [RD:1940:1443 art. 543] «l'intimazione al terzo di non disporne senza ordine di giudice» -/
def paymentAllowed (balance payment blocked : NatCents) (orderOfJudge : Bool) : Bool := orderOfJudge || decide (payment + blocked ≤ balance)

/-- Security for an attached claim. [RD:1940:1443 art. 544] «Se il credito pignorato e' garantito da pegno, s'intima a chi detiene la cosa data in pegno di
    non eseguirne la riconsegna senza ordine di giudice. Se il credito pignorato e' garantito da ipoteca, l'atto di pignoramento deve essere annotato nei
    libri fondiari.» -/
def pledgeMayBeReturned (heldBackByNotice orderOfJudge : Bool) : Bool := !heldBackByNotice || orderOfJudge

/-! ## What may not be attached -/

inductive Claim where
  /-- Claims for maintenance. -/
  | maintenance
  /-- Subsidies of grace or subsistence to listed poor persons; subsidies for maternity, illness or funerals from insurance funds, welfare bodies or
      charities. -/
  | subsidy
  /-- Wages and other sums of the employment relation, owed by a private employer. -/
  | wages
  /-- Pensions and sums in their place, by whomever owed. -/
  | pension
  /-- Any other claim; not wages owed by a public employer, for which this article only keeps the limits of special laws. -/
  | anyOther
  deriving DecidableEq, Repr

/-- Why the creditor attaches. -/
inductive Cause where | maintenance | taxes | another
  deriving DecidableEq, Repr

/-- Whether the claim can be attached at all; how much is another matter. `leave`: authorised by the judge.
    [RD:1940:1443 art. 545] «Non possono essere pignorati i crediti alimentari, tranne che per cause di alimenti, e sempre con l'autorizzazione del presidente del
    tribunale o di un giudice da lui delegato e per la parte dal medesimo determinata mediante decreto.», «Non possono essere pignorati crediti aventi per
    oggetto sussidi di grazia o di sostentamento a persone comprese nell'elenco dei poveri, oppure sussidi dovuti per maternita', malattie o funerali da
    casse di assicurazione, da enti di assistenza o da istituti di beneficenza.», «possono essere pignorate per crediti alimentari nella misura
    autorizzata dal presidente del tribunale»; for the part of a pension above the free amount: «e' pignorabile nei limiti previsti dal terzo, dal
    quarto e dal quinto comma», of which the third is the one on maintenance. -/
def attachable (c : Claim) (why : Cause) (leave : Bool) : Bool :=
  match c with
  | .maintenance => why == .maintenance && leave
  | .subsidy => false
  | .wages | .pension => why != .maintenance || leave
  | .anyOther => true

/-- For maintenance neither wages nor a pension can be attached without leave; for taxes and other debts no leave is asked. -/
theorem maintenance_needs_leave : attachable .pension .maintenance false = false ∧ attachable .wages .maintenance false = false ∧
    attachable .pension .another false = true := by decide

/-- What stands of an attachment that went too far.
    [RD:1940:1443 art. 545] «Il pignoramento eseguito sulle somme di cui al presente articolo in violazione dei divieti e oltre i limiti previsti dallo stesso e
    dalle speciali disposizioni di legge e' parzialmente inefficace. L'inefficacia e' rilevata dal giudice anche d'ufficio.» -/
def effectivePart (attached permitted : NatCents) : NatCents := min attached permitted

/-! ## The declaration of the third party -/

inductive SentBy where | registeredLetter | certifiedMail | ordinaryMail | telephone
  deriving DecidableEq, Repr

inductive Signatory where
  | thirdParty
  /-- An agent with a special power of attorney. -/
  | specialAgent
  /-- A lawyer; `specialPower`: he has a special power. -/
  | lawyer (specialPower : Bool)
  | anyoneElse
  deriving DecidableEq, Repr

structure Declaration where
  sentBy : SentBy
  toCreditor : Bool
  signatory : Signatory
  /-- Which goods or sums he owes or holds. -/
  goodsOrSums : Bool
  /-- When he has to pay or deliver. -/
  whenDue : Bool
  /-- Earlier seizures (*sequestri*) made in his hands, or that there are none. -/
  earlierSeizures : Bool
  /-- Assignments of the claim notified to him or accepted by him. -/
  assignments : Bool
  /-- Attachments made in his hands, or a reference to the earlier declaration that lists them. -/
  attachments : Bool
  deriving DecidableEq, Repr

/-- The declaration sent to the creditor; one made at the new hearing is in `Default`.
    [RD:1940:1443 art. 547] «Con dichiarazione a mezzo raccomandata inviata al creditore procedente o trasmessa a mezzo di posta elettronica certificata, il terzo,
    personalmente o a mezzo di procuratore speciale o del difensore munito di procura speciale, deve specificare di quali cose o di quali somme e'
    debitore o si trova in possesso e quando ne deve eseguire il pagamento o la consegna.», «Deve altresi' specificare i sequestri precedentemente eseguiti
    presso di lui e le cessioni che gli sono state notificate o che ha accettato.»
    [RD:1940:1443 art. 550] «Il terzo deve indicare i pignoramenti che sono stati eseguiti presso di lui. Se altri pignoramenti sono eseguiti dopo che il terzo
    abbia fatto la sua dichiarazione, egli puo' limitarsi a richiamare la dichiarazione precedente e i pignoramenti ai quali si riferiva.» -/
def Declaration.compliant (d : Declaration) : Bool :=
  (d.sentBy == .registeredLetter || d.sentBy == .certifiedMail) && d.toCreditor &&
    (match d.signatory with | .thirdParty | .specialAgent => true | .lawyer p => p | .anyoneElse => false) &&
    d.goodsOrSums && d.whenDue && d.earlierSeizures && d.assignments && d.attachments

/-- A declaration that names the balance and is silent on an earlier assignment or attachment is a breach. -/
theorem silence_on_assignment_is_breach (d : Declaration) (h : d.assignments = false) : d.compliant = false := by simp [Declaration.compliant, h]

/-- Last day for it. [RD:1940:1443 art. 543] «con l'invito al terzo a comunicare la dichiarazione di cui all'articolo 547 al creditore procedente entro dieci giorni a mezzo
    raccomandata ovvero a mezzo di posta elettronica certificata». Reading adopted: the ten days run from the service of the deed on the third party; the
    article does not name the day from which they run. -/
def declareBy (served : Date) : Date := plainExpiry served (.days 10)

/-- What happened after the creditor told the judge at the hearing that he had received nothing. -/
structure Default where
  /-- Days between the service of the order for the new hearing and that hearing. -/
  daysOfNotice : Nat
  /-- The third party came to the new hearing and made the declaration. -/
  declaredThere : Bool
  /-- What the creditor stated allows the claim or the goods to be identified. -/
  identifiable : Bool
  deriving DecidableEq, Repr

/-- Whether the claim counts as not disputed, for this case and for the execution that rests on the order of assignment.
    [RD:1940:1443 art. 548] «Quando all'udienza il creditore dichiara di non aver ricevuto la dichiarazione, il giudice, con ordinanza, fissa un'udienza successiva.
    L'ordinanza e' notificata al terzo almeno dieci giorni prima della nuova udienza. Se questi non compare alla nuova udienza o, comparendo, rifiuta di fare
    la dichiarazione, il credito pignorato o il possesso del bene di appartenenza del debitore, nei termini indicati dal creditore, si considera non
    contestato ai fini del procedimento in corso e dell'esecuzione fondata sul provvedimento di assegnazione se l'allegazione del creditore consente
    l'identificazione del credito o dei beni di appartenenza del debitore in possesso del terzo»
    `none`: the notice was too short; the article does not say what then follows. -/
def silenceCountsAsYes (d : Default) : Option Bool :=
  if d.declaredThere then some false
  else if !d.identifiable then some false
  else if 10 ≤ d.daysOfNotice then some true
  else none

/-- A late declaration is not lost: made at the second hearing it still prevents the consequence. -/
theorem second_chance (n : Nat) (i : Bool) : silenceCountsAsYes ⟨n, true, i⟩ = some false := rfl

/-- Where the claim cannot be identified, a judge finds out: [RD:1940:1443 art. 549] «se a seguito della mancata dichiarazione del terzo non e' possibile l'esatta
    identificazione del credito o dei beni del debitore in possesso del terzo, il giudice dell'esecuzione, su istanza di parte, provvede con ordinanza,
    compiuti i necessari accertamenti».
    Whether the third party may attack the order of assignment made on his silence: [RD:1940:1443 art. 548] «se prova di non averne avuto tempestiva conoscenza per
    irregolarita' della notificazione o per caso fortuito o forza maggiore». -/
def silentThirdMayObject (provesNoTimelyKnowledge byDefectOfServiceOrForceMajeure : Bool) : Bool :=
  provesNoTimelyKnowledge && byDefectOfServiceOrForceMajeure

/-! ## Until when the third party is bound -/

/-- Steps of the creditor after the service of the deed. -/
structure Steps where
  /-- The bailiff gave him back the original on this day. -/
  handedOver : Date
  enrolled : Option Date
  /-- Hearing named in the deed. -/
  hearing : Date
  /-- Notice of the enrolment, with its number, served on this third party. -/
  noticeServed : Option Date
  noticeFiled : Option Date
  /-- The creditor was paid before the end of the time for the enrolment, and his notice of it reached the third party on this day. -/
  toldOfPayment : Option Date
  deriving DecidableEq, Repr

/-- Last day for the enrolment. [RD:1940:1443 art. 543] «Il creditore iscrive a ruolo il processo presso il tribunale competente per l'esecuzione depositando copie conformi
    dell'atto di citazione, del titolo esecutivo e del precetto entro trenta giorni dalla consegna, a pena di inefficacia del pignoramento.» A deposit with the
    court is an act out of hearing: `proceduralExpiry`. -/
def enrolBy (handedOver : Date) : Date := proceduralExpiry handedOver (.days 30)

def inTime (d : Option Date) (last : Date) : Bool := d.any fun x => decide (x ≤ last)

/-- Whether the attachment has kept its effect towards this third party.
    [RD:1940:1443 art. 543] «Il creditore, entro la data dell'udienza di comparizione indicata nell'atto di pignoramento, notifica», «al terzo l'avviso di avvenuta
    iscrizione a ruolo con indicazione del numero di ruolo della procedura e deposita l'avviso notificato nel fascicolo dell'esecuzione. La mancata notifica
    dell'avviso o il suo mancato deposito nel fascicolo dell'esecuzione determina l'inefficacia del pignoramento. Qualora il pignoramento sia eseguito nei
    confronti di piu' terzi, l'inefficacia si produce solo nei confronti dei terzi rispetto ai quali non e' notificato o depositato l'avviso.»
    Reading adopted: a notice after the hearing counts as none; the other reading punishes the missing notice only. -/
def Steps.effective (s : Steps) : Bool :=
  inTime s.enrolled (enrolBy s.handedOver) && inTime s.noticeServed s.hearing && inTime s.noticeFiled s.hearing

/-- First day from which the third party may let go by art. 543, without waiting for a judge; `none`: he stays bound.
    [RD:1940:1443 art. 543] «In ogni caso, ove la notifica dell'avviso di cui al presente comma non sia effettuata, gli obblighi del terzo cessano alla data
    dell'udienza indicata nell'atto di pignoramento.», «Se il creditore riceve il pagamento prima della scadenza del termine per il deposito della nota di
    iscrizione a ruolo, lo comunica immediatamente al debitore e al terzo. In tal caso, l'obbligo del terzo cessa alla data di ricezione della
    comunicazione.» That he is free also where the notice was served and only not filed, these sentences do not say. -/
def Steps.freeFrom (s : Steps) : Option Date :=
  match s.toldOfPayment with
  | some d => some (if inTime s.noticeServed s.hearing then d else Date.min d s.hearing)
  | none => if inTime s.noticeServed s.hearing then none else some s.hearing

/-- To keep the money blocked for years when no notice of enrolment came is a breach of the client's right: the duty ended with the day of the
    hearing. -/
theorem no_notice_no_block (h e : Date) (n f : Option Date) :
    (Steps.mk h n e none f none).freeFrom = some e := by simp [Steps.freeFrom, inTime]

/-- Entry into force of art. 551-bis: the transitional rules of D.L. 19/2024, art. 25, repeated in the notes to artt. 551-bis and 553, count from it. -/
def rulesOf2024 : Date := ⟨2024, 3, 2⟩

/-- End of the ten years. `lastNotice`: service on the third party of the deed or of the last good declaration of interest.
    [RD:1940:1443 art. 551-bis] «Salvo che sia gia' stata pronunciata l'ordinanza di assegnazione delle somme o sia gia' intervenuta l'estinzione o la chiusura anticipata
    del processo esecutivo, il pignoramento di crediti del debitore verso terzi perde efficacia decorsi dieci anni dalla notifica al terzo del pignoramento
    o della dichiarazione di interesse» -/
def tenYearsEnd (lastNotice : Date) : Date := plainExpiry lastNotice (.years 10)

/-- Whether the attachment was at least eight years old when the rule came. Reading adopted: it is pending from its service on the third party. -/
def oldAttachment (lastNotice : Date) : Bool := decide (plainExpiry lastNotice (.years 8) ≤ rulesOf2024)

/-- Last day on which the attachment has effect if no declaration of interest came. For the old ones two years from the rule:
    [RD:1940:1443 art. 551-bis] «Il pignoramento di crediti presso terzi pendente da almeno otto anni alla data di entrata in vigore del presente decreto perde
    efficacia se il creditore procedente o il creditore intervenuto non procedono alla notifica della dichiarazione di interesse al mantenimento del vincolo
    pignoratizio entro il termine di due anni a decorrere dall'entrata in vigore del presente decreto.» -/
def effectEnds (lastNotice : Date) : Date := if oldAttachment lastNotice then plainExpiry rulesOf2024 (.years 2) else tenYearsEnd lastNotice

/-- An attachment of 2010 ended on 2 March 2026 and not in 2020; one of 2017 lasts its ten years. -/
theorem old_attachments : effectEnds ⟨2010, 5, 3⟩ = ⟨2026, 3, 2⟩ ∧ effectEnds ⟨2016, 3, 2⟩ = ⟨2026, 3, 2⟩ ∧ effectEnds ⟨2017, 5, 3⟩ = ⟨2027, 5, 3⟩ := by
  decide

/-- Whether a declaration of interest prolongs the attachment. [RD:1940:1443 art. 551-bis] «nei due anni antecedenti alla scadenza del termine decennale di cui al primo
    comma il creditore pignorante o il creditore intervenuto a norma dell'articolo 525 puo' notificare a tutte le parti e al terzo una dichiarazione di
    interesse al mantenimento del vincolo pignoratizio», «e' depositata nel fascicolo dell'esecuzione, a pena di inefficacia della stessa, entro dieci giorni
    dall'ultima notifica»
    `complete`: it states the day of service of the attachment, the court, the parties, the title, the number of the case, that the claim still
    exists and, if it comes from a creditor who joined, the day on which he did. For old attachments the two years are those of `effectEnds`. -/
def interestGood (lastNotice declared lastService filed : Date) (toAllAndThird complete : Bool) : Bool :=
  toAllAndThird && complete && decide ((if oldAttachment lastNotice then rulesOf2024 else plainExpiry lastNotice (.years 8)) ≤ declared) &&
    decide (declared ≤ effectEnds lastNotice) && decide (filed ≤ proceduralExpiry lastService (.days 10))

/-- Last day on which the third party is bound if no declaration of interest came. [RD:1940:1443 art. 551-bis] «In mancanza della notifica della dichiarazione di interesse
    di cui al secondo comma, il terzo e' liberato dagli obblighi previsti dall'articolo 546 decorsi sei mesi dalla scadenza del termine di efficacia del
    pignoramento previsto dal primo comma.», «Le disposizioni di cui al presente articolo si applicano anche se l'esecuzione e' sospesa.»
    `none`: old attachments, whose effect ends by the transitional rule and not by the first paragraph. -/
def boundUntil (lastNotice : Date) : Option Date :=
  if oldAttachment lastNotice then none else some (plainExpiry (tenYearsEnd lastNotice) (.months 6))

/-- FINDING: for six months the third party is bound by an attachment that has lost its effect. Served on 1 March 2027 and followed neither by an
    assignment nor by a declaration of interest, it ends with 1 March 2037, but this article frees the bank only after 1 September 2037. -/
theorem bound_without_attachment :
    effectEnds ⟨2027, 3, 1⟩ = ⟨2037, 3, 1⟩ ∧ boundUntil ⟨2027, 3, 1⟩ = some ⟨2037, 9, 1⟩ := by decide

/-! ## Assignment and payment -/

inductive Outcome where
  /-- Assigned in payment to the creditors, subject to collection. -/
  | assigned
  | sold
  deriving DecidableEq, Repr

/-- What the judge does with a sum the third party owes. `days`: until it can be demanded.
    [RD:1940:1443 art. 553] «Se il terzo si dichiara o e' dichiarato debitore di somme esigibili immediatamente o in termine non maggiore di novanta giorni, il giudice
    dell'esecuzione le assegna in pagamento, salvo esazione, ai creditori concorrenti.», «Se le somme dovute dal terzo sono esigibili in termine maggiore, o si
    tratta di censi o di rendite perpetue o temporanee, e i creditori non ne chiedono d'accordo l'assegnazione, si applicano le regole richiamate
    nell'articolo precedente per la vendita di cose mobili.» -/
def outcome (days : Nat) (annuity creditorsAgree : Bool) : Outcome :=
  if (days ≤ 90 ∧ annuity = false) ∨ creditorsAgree = true then .assigned else .sold

/-- Value of a perpetual annuity or *censo* assigned to the creditors. [RD:1940:1443 art. 553] «in ragione di cento lire di capitale per cinque lire di rendita» -/
def annuityValue (yearly : NatCents) : NatCents := 20 * yearly

/-- First day on which the third party must pay the creditor. `order`: service of the order of assignment; `data`: service of the declaration of the
    creditor with what is needed for the payment.
    [RD:1940:1443 art. 553] «La notifica dell'ordinanza di assegnazione e' accompagnata da una dichiarazione nella quale il creditore indica al terzo i dati necessari per
    provvedere al pagamento», «L'obbligo di pagamento decorre, per il terzo, dalla notifica dell'ordinanza di assegnazione e della dichiarazione di cui al
    secondo periodo.» The notice of the order by the clerk's office does not start it: «Fermo quanto previsto dal primo comma, terzo periodo, l'ordinanza di
    assegnazione e' comunicata dalla cancelleria ai terzi pignorati». -/
def paymentDutyFrom (order data : Option Date) : Option Date :=
  match order, data with
  | some o, some d => some (Date.max o d)
  | _, _ => none

theorem no_payment_without_data (o : Option Date) : paymentDutyFrom o none = none := by cases o <;> rfl

/-- Whether interest runs on a day against debtor and third party. `known`: day of the pronouncement or notice of the order.
    [RD:1940:1443 art. 553] «I crediti assegnati cessano di produrre interessi nei confronti del debitore e del terzo se l'ordinanza di assegnazione non e' notificata al terzo
    entro novanta giorni dalla sua pronuncia o dalla sua comunicazione, unitamente alla dichiarazione di cui al primo comma, secondo periodo. Gli interessi
    riprendono a decorrere dalla data della notifica dell'ordinanza e della dichiarazione.» Reading adopted: they stop when the ninety days are over; the
    other reading takes them away from the start. For claims assigned before 2 March 2024 the ninety days run from that day:
    [RD:1940:1443 art. 553] «non e' notificata al terzo entro novanta giorni dalla data medesima» -/
def interestRuns (known : Date) (served : Option Date) (day : Date) : Bool :=
  let last := plainExpiry (Date.max known rulesOf2024) (.days 90)
  decide (day ≤ last) || served.any fun s => decide (s ≤ day) || decide (s ≤ last)

/-- Last day to serve an order of assignment pronounced within the ten years. [RD:1940:1443 art. 553] «diventa inefficace se non e' notificata al terzo entro i sei mesi
    successivi alla scadenza del medesimo termine di cui all'articolo 551-bis, primo comma» -/
def serveAssignmentBy (lastNotice : Date) : Date := plainExpiry (tenYearsEnd lastNotice) (.months 6)

/-- The two terms meet: the third party is free on the day after the order can no longer be served. -/
theorem free_when_order_lapses (d : Date) (h : oldAttachment d = false) : boundUntil d = some (serveAssignmentBy d) := by
  simp [boundUntil, h, serveAssignmentBy]

/-- Pledge for a claim assigned or sold. [RD:1940:1443 art. 554] «Se il credito assegnato o venduto e' garantito da pegno, il giudice dell'esecuzione dispone che la cosa data in
    pegno sia affidata all'assegnatario o aggiudicatario del credito oppure ad un terzo che designa, sentite le parti.», «Se il credito assegnato o venduto e'
    garantito da ipoteca, il provvedimento di assegnazione o l'atto di vendita va annotato nei libri fondiari.»
    Goods he holds: [RD:1940:1443 art. 552] «sentite le parti, provvede per l'assegnazione o la vendita delle cose mobili».
    Other creditors may join until [RD:1940:1443 art. 551] «la prima udienza di comparizione delle parti». -/
def pledgeHandedOver (byOrderOfJudge toNamedPerson : Bool) : Bool := byOrderOfJudge && toNamedPerson

end ItalianLaw.Public.AttachmentOfClaims
