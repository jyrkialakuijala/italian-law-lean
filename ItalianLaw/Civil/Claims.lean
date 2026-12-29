import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms
import ItalianLaw.Tax.TaxPacts

/-!
# Claims and debts that change hands

A claim given instead of payment, subrogation, assignment of claims with its limits and guarantees, delegation, taking over of
debts, and the assignment of the claims of a business to a bank or financial company (factoring, L. 52/1991).

COVERS RD:1942:262 1198-1206
COVERS RD:1942:262 1260-1276
COVERS L:1991:52 1-7
COVERS DLGS:1993:385 120-quater
LEFT OUT RD:1942:262 1200: duty of the paid creditor to release the securities; no condition, amount or time
LEFT OUT DLGS:1993:385 120-quater: tax advantages, registration, changes of the old loan agreed without costs, recourse against the new lender, and the older rules on mortgages that paragraph 10 keeps

Special laws. For claims of a business sold for a price to a bank or factor use the part on L. 52/1991: there the
solvency of the debtor is guaranteed unless waived, against art. 1267 (`solvencyGuarantee`). For a tax debt taken over by
another use `Tax.TaxPacts.firstDebtorFreed`. For the claims that pass with a business see
`Business.NonCompetition.creditsPassedAgainstThirds`.
Not modelled: assignments for securitisation (L. 130/1999, art. 4) and of relations in bulk to a bank (art. 58 of D.Lgs.
385/1993), which take effect by publication instead of notice; claims against public bodies, for which other laws ask for more
formalities (art. 120(12) of D.Lgs. 36/2023 and its annex for public contracts).
Form: these articles prescribe none for the assignment itself. Writing matters for the certain date (artt. 1202, 1265).
-/

namespace ItalianLaw.Civil.Claims

open ItalianLaw.Core

/-! ## A claim given instead of payment -/

/-- Whether the old debt is extinguished when a claim is assigned in place of payment. `none` if the claim was not collected because
    the creditor neglected it: the article keeps the paragraph on negligence of art. 1267, without saying what becomes of the
    old debt.
    [RD:1942:262 art. 1198] «Quando in luogo dell'adempimento e' ceduto un credito, l'obbligazione si estingue con la
    riscossione del credito, se non risulta una diversa volonta' delle parti. E' salvo quanto e' disposto dal secondo comma
    dell'art. 1267.» -/
def oldDebtExtinguished (agreedAtOnce collected lostByNegligence : Bool) : Option Bool :=
  if agreedAtOnce || collected then some true else if lostByNegligence then none else some false

/-- What a receipt for the capital makes presumed. The creditor owes it on request, at the cost of the debtor.
    [RD:1942:262 art. 1199] «deve, a richiesta e a spese del debitore, rilasciare quietanza» «Il rilascio di una quietanza per
    il capitale fa presumere il pagamento degli interessi.» -/
def interestPresumedPaid (receiptForCapital : Bool) : Bool := receiptForCapital

/-- Whether the creditor is in delay. How payment is to be offered is in the articles that follow, outside this module.
    [RD:1942:262 art. 1206] «Il creditore e' in mora quando, senza motivo legittimo, non riceve il pagamento offertogli nei modi
    indicati dagli articoli seguenti o non compie quanto e' necessario affinche' il debitore possa adempiere l'obbligazione.» -/
def creditorInDelay (refusesProperOffer omitsWhatIsNeeded : Bool) (legitimateReason : Finding) : Option Bool :=
  if refusesProperOffer || omitsWhatIsNeeded then legitimateReason.decide false true else some false

/-! ## Subrogation -/

/-- A loan taken to pay an older debt, by which the debtor puts the lender in the place of the creditor. -/
structure RefinancingLoan where
  /-- Loan and receipt are in acts of certain date. -/
  certainDate : Bool
  purposeInLoan : Bool
  /-- The receipt mentions the statement of the debtor on where the money comes from. -/
  originInReceipt : Bool
  deriving DecidableEq, Repr

/-- Whether the lender takes the place of the creditor. The consent of the creditor is not among the conditions.
    [RD:1942:262 art. 1202] «puo' surrogare il mutuante nei diritti del creditore, anche senza il consenso di questo. La
    surrogazione ha effetto quando concorrono le seguenti condizioni: 1) che il mutuo e la quietanza risultino da atto avente
    data certa; 2) che nell'atto di mutuo sia indicata espressamente la specifica destinazione della somma mutuata; 3) che
    nella quietanza si menzioni la dichiarazione del debitore circa la provenienza della somma impiegata nel pagamento. Sulla
    richiesta del debitore, il creditore non puo' rifiutarsi di inserire nella quietanza tale dichiarazione.» -/
def RefinancingLoan.subrogates (l : RefinancingLoan) : Bool := l.certainDate && l.purposeInLoan && l.originInReceipt

/-- Whether a creditor paid by a third person has put him in his place.
    [RD:1942:262 art. 1201] «La surrogazione deve essere fatta in modo espresso e contemporaneamente al pagamento.» -/
def creditorSubrogates (express atPayment : Bool) : Bool := express && atPayment

/-- Payments with which the law itself subrogates. -/
inductive LegalSubrogation where
  | preferredCreditorPaid
  | mortgageePaidByBuyer
  | codebtorOrGuarantor
  | heirWithInventory
  | otherCaseOfTheLaw
  | noneOfThese
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1203] «La surrogazione ha luogo di diritto nei seguenti casi: 1) a vantaggio di chi, essendo creditore,
    ancorche' chirografario, paga un altro creditore che ha diritto di essergli preferito in ragione dei suoi privilegi, del suo
    pegno o delle sue ipoteche; 2) a vantaggio dell'acquirente di un immobile che, fino alla concorrenza del prezzo di acquisto,
    paga uno o piu' creditori a favore dei quali l'immobile e' ipotecato; 3) a vantaggio di colui che, essendo tenuto con altri
    o per altri al pagamento del debito, aveva interesse di soddisfarlo; 4) a vantaggio dell'erede con beneficio d'inventario,
    che paga con danaro proprio i debiti ereditari; 5) negli altri casi stabiliti dalla legge.» -/
def LegalSubrogation.byLaw : LegalSubrogation → Bool
  | .noneOfThese => false
  | _ => true

/-- Whether whoever is subrogated has also the guarantees given by third persons; the possession of a pledge follows only as in
    `Accessory.passes`. [RD:1942:262 art. 1204] «La surrogazione contemplata nei precedenti articoli ha effetto anche contro i
    terzi che hanno prestato garanzia per il debitore. Se il credito e' garantito da pegno, si osserva la disposizione del
    secondo comma dell'art. 1263.» -/
def reachesGuarantors (subrogated : Bool) : Bool := subrogated

/-- Whether a division of what the debtor pays, `toThird` and `toCreditor`, is right after a payment in part, when `dueThird` and
    `dueCreditor` are still owed to them. [RD:1942:262 art. 1205] «Se il pagamento e' parziale, il terzo surrogato e il
    creditore concorrono nei confronti del debitore in proporzione di quanto e' loro dovuto, salvo patto contrario.» -/
def divisionRight (otherPact : Bool) (toThird toCreditor dueThird dueCreditor : NatCents) : Prop :=
  otherPact = true ∨ toThird * dueCreditor = toCreditor * dueThird

/-- The old creditor has no preference for what is left: with the same sum due to both, each gets half. -/
theorem no_preference_of_the_old_creditor (a b due : NatCents) (h : 0 < due) :
    divisionRight false a b due due ↔ a = b := by
  simp only [divisionRight, Bool.false_eq_true, false_or]
  exact ⟨Nat.eq_of_mul_eq_mul_right h, fun e => by rw [e]⟩

/-! ### Moving a loan to another bank -/

/-- A financing contract, for the special rules on subrogation. -/
structure Financing where
  /-- Concluded by a bank or financial intermediary. (Loans of compulsory social security bodies to their members are included
      too, in the cases and conditions of the article.) -/
  byIntermediary : Bool
  /-- With a natural person or a micro-enterprise. -/
  toPersonOrMicroEnterprise : Bool
  financialLeasing : Bool
  deriving DecidableEq, Repr

/-- [DLGS:1993:385 art. 120-quater] «si applicano ai soli contratti di finanziamento conclusi da intermediari bancari e finanziari
    con persone fisiche o micro-imprese», «non si applicano ai contratti di locazione finanziaria» -/
def Financing.portable (f : Financing) : Bool := f.byIntermediary && f.toPersonOrMicroEnterprise && !f.financialLeasing

/-- Whether a clause that prevents the debtor from moving the loan, or makes it onerous, is void. The contract itself stands. For
    other loans the article says nothing: `none`. The move itself must cost the customer nothing:
    [DLGS:1993:385 art. 120-quater] «Non possono essere imposte al cliente spese o commissioni per la concessione del nuovo
    finanziamento, per l'istruttoria e per gli accertamenti catastali»
    [DLGS:1993:385 art. 120-quater] «E' nullo ogni patto, anche posteriore alla stipulazione del contratto, con il quale si
    impedisca o si renda oneroso per il debitore l'esercizio della facolta' di surrogazione di cui al comma 1. La nullita' del
    patto non comporta la nullita' del contratto.»
    [DLGS:1993:385 art. 120-quater] «non e' precluso dalla non esigibilita' del credito o dalla pattuizione di un termine a favore
    del creditore» -/
def barToMovingVoid (f : Financing) : Option Bool := if f.portable then some true else none

/-- What the first lender owes the customer if the subrogation is not complete within thirty working days for causes on his side.
    `months`: months of delay, each one begun counted as whole. Only for a loan that is `Financing.portable`.
    [DLGS:1993:385 art. 120-quater] «Nel caso in cui la surrogazione non si perfezioni entro il termine di trenta giorni
    lavorativi , per cause dovute al finanziatore originario, quest'ultimo e' comunque tenuto a risarcire il cliente in misura
    pari all'1 per cento del valore del finanziamento per ciascun mese o frazione di mese di ritardo.» The article speaks of the
    value of the financing, not of what is left to pay, and not of rounding: `rounding` is an input. -/
def delayIndemnity (rounding : RoundingMode) (financed : NatCents) (months : Nat) : NatCents :=
  divRound (financed * months) 100 rounding

/-! ## Which claims can be assigned -/

/-- An assignment of a claim. -/
structure Assignment where
  strictlyPersonal : Finding
  forbiddenByLaw : Bool
  /-- The contract from which the claim comes excludes its assignment. -/
  excludedByPact : Bool
  /-- It is proved that the assignee knew that pact at the time of the assignment. -/
  assigneeKnew : Finding
  deriving DecidableEq, Repr

/-- Whether the assignment holds against the debtor's objection that the claim could not be assigned. The consent of the debtor is
    not needed. [RD:1942:262 art. 1260] «Il creditore puo' trasferire a titolo oneroso o gratuito il suo credito, anche senza il
    consenso del debitore, purche' il credito non abbia carattere strettamente personale o il trasferimento non sia vietato dalla
    legge. Le parti possono escludere la cedibilita' del credito; ma il patto non e' opponibile al cessionario, se non si prova
    che egli lo conosceva al tempo della cessione.» -/
def Assignment.stands (a : Assignment) : Option Bool :=
  if a.forbiddenByLaw || a.strictlyPersonal == .established then some false
  else if a.excludedByPact && a.assigneeKnew == .established then some false
  else if a.strictlyPersonal == .unassessed || (a.excludedByPact && a.assigneeKnew == .unassessed) then none
  else some true

/-- A clause against assignment does not hold an assignee of whom knowledge is not proved. -/
theorem pact_binds_only_who_knew (a : Assignment) (hp : a.strictlyPersonal = .denied) (hl : a.forbiddenByLaw = false)
    (hk : a.assigneeKnew = .denied) : a.stands = some true := by
  obtain ⟨p, l, e, k⟩ := a
  simp only at hp hl hk
  subst hp hl hk
  cases e <;> rfl

/-- A purchase of a disputed right by a person of the law. -/
structure PurchaseByOfficial where
  /-- Judge, officer of a court registry, bailiff, lawyer, or notary, also through another person. -/
  personOfTheLaw : Bool
  /-- The right is contested before the authority to which he belongs or in whose district he works. -/
  contestedBeforeHisCourt : Bool
  /-- Actions of an estate, between co-heirs. -/
  betweenCoheirs : Bool
  inPaymentOfDebts : Bool
  toDefendGoodsPossessed : Bool
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1261] «non possono, neppure per interposta persona, rendersi cessionari di diritti sui quali e' sorta
    contestazione davanti l'autorita' giudiziaria di cui fanno parte o nella cui giurisdizione esercitano le loro funzioni,
    sotto pena di nullita' e dei danni. La disposizione del comma precedente non si applica alle cessioni di azioni ereditarie
    tra coeredi, ne' a quelle fatte in pagamento di debiti o per difesa di beni posseduti dal cessionario.» -/
def PurchaseByOfficial.void (p : PurchaseByOfficial) : Bool :=
  p.personOfTheLaw && p.contestedBeforeHisCourt &&
    !(p.betweenCoheirs || p.inPaymentOfDebts || p.toDefendGoodsPossessed)

/-! ## What passes with the claim -/

inductive Accessory where
  | privilege
  | guarantee
  | possessionOfPledge (pledgorConsents : Bool)
  /-- Interest and other fruits already due at the assignment. -/
  | accruedFruits (agreed : Bool)
  | other
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1263] «il credito e' trasferito al cessionario con i privilegi, con le garanzie personali e reali e con gli
    altri accessori. Il cedente non puo' trasferire al cessionario, senza il consenso del costituente, il possesso della cosa
    ricevuta in pegno; in caso di dissenso, il cedente rimane custode del pegno. Salvo patto contrario, la cessione non comprende
    i frutti scaduti.» -/
def Accessory.passes : Accessory → Bool
  | .privilege | .guarantee | .other => true
  | .possessionOfPledge consents => consents
  | .accruedFruits agreed => agreed

inductive Papers where
  | originals | authenticCopy
  deriving DecidableEq, Repr

/-- What the assignor hands over to prove the claim. [RD:1942:262 art. 1262] «Il cedente deve consegnare al cessionario i
    documenti probatori del credito che sono in suo possesso. Se e' stata ceduta solo una parte del credito, il cedente e' tenuto
    a dare al cessionario una copia autentica dei documenti.» -/
def papersDue (partOnly : Bool) : Papers := if partOnly then .authenticCopy else .originals

/-! ## Effect against the debtor and against others -/

/-- Whether a debtor who pays the old creditor is freed. `noticeFirst`: before the payment the assignment was notified to him or he
    accepted it; `knew`: the assignee proves that he knew of it.
    [RD:1942:262 art. 1264] «La cessione ha effetto nei confronti del debitore ceduto quando questi l'ha accettata o quando gli e'
    stata notificata. Tuttavia, anche prima della notificazione, il debitore che paga al cedente non e' liberato, se il
    cessionario prova che il debitore medesimo era a conoscenza dell'avvenuta cessione.» -/
def freedByPayingAssignor (noticeFirst : Bool) (knew : Finding) : Option Bool :=
  if noticeFirst then some false else knew.decide false true

/-- What an assignee did to make his title good. -/
structure Perfection where
  notified : Option Date
  /-- Acceptance by the debtor in an act of certain date. -/
  acceptedCertain : Option Date
  deriving DecidableEq, Repr

def Perfection.day (p : Perfection) : Option Date :=
  match p.notified, p.acceptedCertain with
  | some a, some b => some (Date.min a b)
  | some a, none => some a
  | none, b => b

/-- Whether the first of two assignees of the same claim prevails. The days of the two contracts are not asked for. `none` if neither
    did anything, or both on the same day: the article does not decide. A factor who paid can win without notice (`goodByPayment`), and
    the claims of a business that passes follow the register (`NonCompetition.creditsPassedAgainstThirds`).
    [RD:1942:262 art. 1265] «prevale la cessione notificata per prima al debitore, o quella che e' stata prima accettata dal
    debitore con atto di data certa, ancorche' essa sia di data posteriore. La stessa norma si osserva quando il credito ha
    formato oggetto di costituzione di usufrutto o di pegno.» -/
def firstPrevails (a b : Perfection) : Option Bool :=
  match a.day, b.day with
  | some x, some y => if x < y then some true else if y < x then some false else none
  | some _, none => some true
  | none, some _ => some false
  | none, none => none

/-- An assignee who neither notified nor had the debtor accept loses against anyone who did. -/
theorem idle_assignee_loses (b : Perfection) (d : Date) (h : b.day = some d) : firstPrevails ⟨none, none⟩ b = some false := by
  have : (Perfection.mk none none).day = none := rfl
  simp [firstPrevails, this, h]

/-! ## Guarantees of the assignor -/

/-- Title of the assignment. -/
inductive Consideration where
  | forValue
  /-- For nothing. `ownDeed`: the loss comes from the intent or personal act of the assignor; `burdens`: value of the burdens put on
      the donee or of the services rewarded, 0 if the gift is neither with burdens nor for services. -/
  | gift (promised ownDeed : Bool) (burdens : NatCents)
  deriving DecidableEq, Repr

inductive Warranty where
  | none | upTo (limit : NatCents) | full
  deriving DecidableEq, Repr

/-- Whether the assignor guarantees that the claim exists. `ownFact`: it is missing because of his own act; `waived`: the guarantee
    is excluded by pact.
    [RD:1942:262 art. 1266] «Quando la cessione e' a titolo oneroso, il cedente e' tenuto a garantire l'esistenza del credito al
    tempo della cessione. La garanzia puo' essere esclusa per patto, ma il cedente resta sempre obbligato per il fatto proprio.
    Se la cessione e' a titolo gratuito, la garanzia e' dovuta solo nei casi e nei limiti in cui la legge pone a carico del
    donante la garanzia per l'evizione.»
    [RD:1942:262 art. 797] «1) se ha espressamente promesso la garanzia; 2) se l'evizione dipende dal dolo o dal fatto personale
    di lui; 3) se si tratta di donazione che impone oneri al donatario, o di donazione rimuneratoria, nei quali casi la garanzia
    e' dovuta fino alla concorrenza dell'ammontare degli oneri o dell'entita' delle prestazioni ricevute dal donante» -/
def existenceWarranty (waived ownFact : Bool) : Consideration → Warranty
  | .forValue => if ownFact || !waived then .full else .none
  | .gift promised ownDeed burdens =>
      if promised || ownDeed then .full else if burdens = 0 then .none else .upTo burdens

/-- No clause frees a seller of claims from his own act. -/
theorem own_fact_always (waived : Bool) : existenceWarranty waived true .forValue = .full := by cases waived <;> rfl

/-- The solvency of the debtor under the Civil Code. -/
structure SolvencyPromise where
  /-- Amount up to which the assignor guaranteed the solvency; `none` if he promised nothing. -/
  promised : Option NatCents
  /-- What he received for the claim. -/
  received : NatCents
  /-- The claim was lost to insolvency because the assignee was negligent in beginning or continuing the actions. -/
  assigneeNegligent : Finding
  deriving DecidableEq, Repr

/-- Sum for which the assignor answers, besides interest, the costs of the assignment and of pursuing the debtor, and damages.
    [RD:1942:262 art. 1267] «Il cedente non risponde della solvenza del debitore, salvo che ne abbia assunto la garanzia. In
    questo caso egli risponde nei limiti di quanto ha ricevuto; deve inoltre corrispondere gli interessi, rimborsare le spese
    della cessione e quelle che il cessionario abbia sopportate per escutere il debitore, e risarcire il danno. Ogni patto
    diretto ad aggravare la responsabilita' del cedente e' senza effetto. Quando il cedente ha garantito la solvenza del
    debitore, la garanzia cessa, se la mancata realizzazione del credito per insolvenza del debitore e' dipesa da negligenza del
    cessionario nell'iniziare o nel proseguire le istanze contro il debitore stesso.» -/
def SolvencyPromise.owed (s : SolvencyPromise) : Option NatCents :=
  match s.promised with
  | none => some 0
  | some p => s.assigneeNegligent.decide 0 (min p s.received)

/-- A claim of 100 000 euros sold for 80 000 with a guarantee of its whole face value: the guarantee stops at 80 000. -/
theorem guarantee_of_face_value_is_cut :
    SolvencyPromise.owed ⟨some (euros 100000), euros 80000, .denied⟩ = some (euros 80000) := by decide

/-- **No promise of solvency reaches beyond the price received**, apart from interest, costs and damages. -/
theorem never_more_than_received (s : SolvencyPromise) (n : NatCents) (h : s.owed = some n) : n ≤ s.received := by
  obtain ⟨p, r, k⟩ := s
  cases p with
  | none => simp only [SolvencyPromise.owed, Option.some.injEq] at h; subst h; exact Nat.zero_le _
  | some p =>
    cases k <;> simp only [SolvencyPromise.owed, Finding.decide, Option.some.injEq] at h
    · subst h; exact Nat.zero_le _
    · subst h; exact Nat.min_le_right ..
    · cases h

/-! ## Claims of a business sold to a bank or factor (L. 52/1991) -/

/-- What decides whether L. 52/1991 governs an assignment. -/
structure FactoringSale where
  moneyClaims : Bool
  forConsideration : Bool
  assignorEntrepreneur : Bool
  /-- From contracts that the assignor concludes in the exercise of his business. -/
  fromHisBusiness : Bool
  /-- A bank, a financial intermediary whose object includes buying the claims of businesses, or a company with share
      capital that buys the claims of or against the companies of its group. -/
  qualifiedAssignee : Bool
  deriving DecidableEq, Repr

/-- [L:1991:52 art. 1] «La cessione di crediti pecuniari verso corrispettivo e' disciplinata dalla presente legge, quando concorrono
    le seguenti condizioni: a) il cedente e' un imprenditore; b) i crediti ceduti sorgono da contratti stipulati dal cedente
    nell'esercizio dell'impresa; c) il cessionario e' una banca o un intermediario finanziario»
    [L:1991:52 art. 1] «Resta salva l'applicazione delle norme del codice civile per le cessioni di credito prive dei requisiti di
    cui al comma 1.»
    [L:1991:52 art. 1] «ferme restando le riserve di attivita' previste ai sensi del citato testo unico» -/
def FactoringSale.governed (f : FactoringSale) : Bool :=
  f.moneyClaims && f.forConsideration && f.assignorEntrepreneur && f.fromHisBusiness && f.qualifiedAssignee

/-- What is sold to the factor. -/
inductive Sold where
  /-- One by one. Sold in bulk they too have a determinate object if the debtor is named (paragraph 4). -/
  | existing
  /-- Claims from contracts still to be made, one by one. -/
  | future
  /-- In bulk; `lastContract`: months from now within which the contracts are to be made, `none` without a limit;
      `debtorNamed`: the debtor is indicated. -/
  | futureInBulk (lastContract : Option Nat) (debtorNamed : Bool)
  deriving DecidableEq, Repr

/-- Whether such claims can be sold. `none`: the debtor is not named, and the text says only that naming him makes the object
    determinate. [L:1991:52 art. 3] «I crediti possono essere ceduti anche prima che siano stipulati i contratti dai quali sorgeranno.
    2. I crediti esistenti o futuri possono essere ceduti anche in massa. 3. La cessione in massa dei crediti futuri puo' avere ad
    oggetto solo crediti che sorgeranno da contratti da stipulare in un periodo di tempo non superiore a ventiquattro mesi. 4. La
    cessione dei crediti in massa si considera con oggetto determinato, anche con riferimento a crediti futuri, se e' indicato il
    debitore ceduto, salvo quanto prescritto nel comma 3.» What becomes of a sale for a longer time, whether it falls or is cut to
    24 months, is not said: `some false` means only that the article does not admit it as agreed. -/
def Sold.admitted : Sold → Option Bool
  | .existing | .future => some true
  | .futureInBulk (some m) named => if m ≤ 24 then (if named then some true else none) else some false
  | .futureInBulk none _ => some false

/-- FINDING: naming the debtor does not save a sale in bulk of future claims beyond 24 months, and the limit does not touch the same
    claims sold one by one, for which the article sets no time. -/
theorem bulk_limit : Sold.admitted (.futureInBulk (some 24) true) = some true ∧
    Sold.admitted (.futureInBulk (some 25) true) = some false ∧ Sold.admitted .future = some true := by decide

/-- Sum up to which the assignor of claims to a factor guarantees the solvency of the debtor: the agreed price, or the part of it
    that a waiver leaves (`kept`; `none` without a waiver).
    [L:1991:52 art. 4] «Il cedente garantisce, nei limiti del corrispettivo pattuito, la solvenza del debitore, salvo che il
    cessionario rinunci, in tutto o in parte, alla garanzia.» -/
def solvencyGuarantee (price : NatCents) (kept : Option NatCents) : NatCents := min price (kept.getD price)

/-- FINDING: silence in the contract has opposite effects. By the Civil Code the seller of claims does not answer for the solvency of
    the debtor; if the buyer is a factor under L. 52/1991 he answers up to the whole price. -/
theorem silence_on_solvency (price : NatCents) :
    SolvencyPromise.owed ⟨none, price, .denied⟩ = some 0 ∧ solvencyGuarantee price none = price :=
  ⟨rfl, Nat.min_self _⟩

/-- Who contests the title of the factor. -/
inductive Rival where
  /-- Someone else who acquired from the assignor; `perfected`: day on which his title became good against third persons. -/
  | otherAcquirer (perfected : Option Date)
  | attachingCreditor (attached : Date)
  /-- Judicial liquidation (once *fallimento*) of the assignor, opened on that day. -/
  | liquidation (opened : Date)
  deriving DecidableEq, Repr

/-- Whether the assignment counts against the rival by the payment alone; `paid`: day of certain date on which the factor paid the
    price, in whole or in part. If not, the factor can still rely on notice or acceptance as in the Civil Code.
    [L:1991:52 art. 5] «Qualora il cessionario abbia pagato in tutto o in parte il corrispettivo della cessione ed il pagamento
    abbia data certa, la cessione e' opponibile: a) agli altri aventi causa del cedente, il cui titolo di acquisto non sia stato
    reso efficace verso i terzi anteriormente alla data del pagamento; b) al creditore del cedente, che abbia pignorato il credito
    dopo la data del pagamento; c) al fallimento del cedente dichiarato dopo la data del pagamento, salvo quanto disposto
    dall'articolo 7, comma 1.» «2. E' fatta salva per il cessionario la facolta' di rendere la cessione opponibile ai terzi nei
    modi previsti dal codice civile. 3. E' fatta salva l'efficacia liberatoria secondo le norme del codice civile dei pagamenti
    eseguiti dal debitore a terzi.»
    The word *fallimento* now stands for judicial liquidation: [DLGS:2019:14 art. 349] «con salvezza della continuita' delle
    fattispecie». Against a liquidation see also `liquidatorPrevails`. -/
def goodByPayment (paid : Option Date) : Rival → Bool
  | .otherAcquirer perfected => match paid, perfected with
    | none, _ => false
    | some _, none => true
    | some p, some q => decide (p ≤ q)
  | .attachingCreditor day | .liquidation day => match paid with
    | none => false
    | some p => decide (p < day)

/-- A payment on the very day of a rival title wins against another acquirer, but not against an attachment of that day. -/
theorem same_day (d : Date) :
    goodByPayment (some d) (.otherAcquirer (some d)) = true ∧ goodByPayment (some d) (.attachingCreditor d) = false := by
  have h : ¬ d < d := fun h => absurd h (Int.lt_irrefl _)
  exact ⟨decide_eq_true (Date.le_refl d), decide_eq_false h⟩

/-- Whether the liquidator can disregard the payment. `knew`: he proves that the factor knew of the insolvency when he paid.
    [L:1991:52 art. 7] «L'efficacia della cessione verso i terzi prevista dall'articolo 5, comma 1, non e' opponibile al fallimento
    del cedente, se il curatore prova che il cessionario conosceva lo stato di insolvenza del cedente quando ha eseguito il
    pagamento e sempre che il pagamento del cessionario al cedente sia stato eseguito nell'anno anteriore alla sentenza
    dichiarativa di fallimento e prima della scadenza del credito ceduto.» -/
def liquidatorPrevails (knew : Finding) (paid opened claimDue : Date) : Option Bool :=
  if opened ≤ (Span.years 1).lastDay paid ∧ paid < claimDue then knew.decide true false else some false

/-- What the liquidator gives back if he withdraws from the sales, which he can do only for claims that had not yet arisen on the day
    of the judgment: the price that was paid for them. [L:1991:52 art. 7] «Il curatore del fallimento del cedente puo' recedere
    dalle cessioni stipulate dal cedente, limitatamente ai crediti non ancora sorti alla data della sentenza dichiarativa. 3. In caso
    di recesso il curatore deve restituire al cessionario il corrispettivo pagato» -/
def liquidatorWithdraws (arisenBefore : Bool) (pricePaid : NatCents) : Option NatCents :=
  if arisenBefore then none else some pricePaid

/-- Against whom a payment of the insolvent debtor to the factor can be clawed back by the action of the insolvency law that the article
    names (art. 67 of R.D. 267/1942): not the factor; the assignor only if it is proved
    that he knew of the insolvency of the debtor on the day of the payment.
    [L:1991:52 art. 6] «Il pagamento compiuto dal debitore ceduto al cessionario non e' soggetto alla revocatoria»
    [L:1991:52 art. 6] «Tuttavia tale azione puo' essere proposta nei confronti del cedente qualora il curatore provi che egli
    conosceva lo stato di insolvenza del debitore ceduto alla data del pagamento al cessionario. 2. E' fatta salva la rivalsa del
    cedente verso il cessionario che abbia rinunciato alla garanzia prevista dall'articolo 4.» -/
def clawback (assignorKnew : Finding) : Bool × Option Bool := (false, assignorKnew.decide true false)

/-! ## A new debtor -/

/-- How another person comes to owe the debt. -/
inductive NewDebtor where
  /-- *Delegazione*: the debtor assigns a new debtor to the creditor. -/
  | delegation
  /-- *Espromissione*: a third person takes on the debt towards the creditor, without delegation. -/
  | unasked
  /-- *Accollo*: debtor and third person agree that he takes it on. -/
  | agreement
  deriving DecidableEq, Repr

/-- What was said about the old debtor. -/
structure Release where
  /-- The creditor declared expressly that he frees him. -/
  declared : Bool
  /-- For an *accollo*: the creditor joined the agreement. -/
  joined : Bool
  /-- For an *accollo*: the release is an express condition of the agreement. -/
  condition : Bool
  deriving DecidableEq, Repr

/-- Whether the old debtor is freed. Reading adopted for the *accollo*: the declaration counts together with the joining of the creditor,
    of which the sentence speaks.
    [RD:1942:262 art. 1268] «il debitore originario non e' liberato dalla sua obbligazione, salva che il creditore dichiari
    espressamente di liberarlo»
    [RD:1942:262 art. 1272] «e' obbligato in solido col debitore originario, se il creditore non dichiara espressamente di liberare
    quest'ultimo»
    [RD:1942:262 art. 1273] «L'adesione del creditore importa liberazione del debitore originario solo se cio' costituisce condizione
    espressa della stipulazione o se il creditore dichiara espressamente di liberarlo. Se non vi e' liberazione del debitore,
    questi rimane obbligato in solido col terzo.» -/
def oldDebtorFreed (n : NewDebtor) (r : Release) : Bool :=
  match n with
  | .delegation | .unasked => r.declared
  | .agreement => r.joined && (r.condition || r.declared)

/-- For a debt that is not a tax this is the rule already used for tax debts. -/
theorem agrees_with_tax_module (r : Release) :
    oldDebtorFreed .agreement r = Tax.TaxPacts.firstDebtorFreed false r.joined r.condition r.declared := by
  simp [oldDebtorFreed, Tax.TaxPacts.firstDebtorFreed]

/-- Whatever debtor and new debtor write between themselves, the old debtor stays bound while the creditor keeps silent. -/
theorem silence_of_the_creditor_frees_nobody (n : NewDebtor) (c : Bool) : oldDebtorFreed n ⟨false, false, c⟩ = false := by
  cases n <;> rfl

/-- Whether the creditor may turn to an old debtor who was not freed. After a delegation he must have asked the new one first; in the other
    cases the two are bound jointly.
    [RD:1942:262 art. 1268] «Tuttavia il creditore che ha accettato l'obbligazione del terzo non puo' rivolgersi al delegante, se prima
    non ha richiesto al delegato l'adempimento.» -/
def mayTurnToOldDebtor (n : NewDebtor) (askedNewOne : Bool) : Bool :=
  match n with
  | .delegation => askedNewOne
  | .unasked | .agreement => true

/-- Whether the third person who is asked to pay must accept, although he owes the debtor. He may bind himself to the creditor unless the
    debtor forbade it. [RD:1942:262 art. 1269] «questi puo' obbligarsi verso il creditore, salvo che il debitore l'abbia vietato. Il terzo
    delegato per eseguire il pagamento non e' tenuto ad accettare l'incarico, ancorche' sia debitore del delegante. Sono salvi gli usi
    diversi.» -/
def delegateMustAccept (usageSaysSo : Bool) : Bool := usageSaysSo

/-- Whether the debtor can still revoke. The death or incapacity of the debtor does not stop the delegate.
    [RD:1942:262 art. 1270] «Il delegante puo' revocare la delegazione, fino a quando il delegato non abbia assunto l'obbligazione in
    confronto del delegatario o non abbia eseguito il pagamento a favore di questo.» -/
def delegationRevocable (delegateBound paid : Bool) : Bool := !delegateBound && !paid

/-- A defence that the new debtor raises against the creditor. -/
inductive Defence where
  /-- From his own dealings with the creditor. -/
  | ownDealings
  /-- From his relation with the old debtor; for an *accollo*, founded on the contract by which he took on the debt. -/
  | withOldDebtor
  /-- From the relation of old debtor and creditor. `personal`: personal to the old debtor; `later`: from facts after the new debt. -/
  | ofOldDebtor (personal later : Bool)
  /-- Set-off that the old debtor could have raised. -/
  | setOffOfOldDebtor
  deriving DecidableEq, Repr

/-- What the parties agreed, and the state of the relation of old debtor and creditor. -/
structure Terms where
  /-- The new debtor and the creditor agreed that defences from the relation with the old debtor can be raised. -/
  defencesKept : Bool
  /-- The relation between old debtor and creditor is void. -/
  underlyingVoid : Bool
  /-- They referred expressly to that relation. -/
  underlyingReferredTo : Bool
  deriving DecidableEq, Repr

/-- Whether the defence can be raised; `none` where the articles on that way of becoming a debtor do not speak of it.
    [RD:1942:262 art. 1271] «Il delegato puo' opporre al delegatario le eccezioni relative ai suoi rapporti con questo. Se le parti non
    hanno diversamente pattuito, il delegato non puo' opporre al delegatario, benche' questi ne fosse stato a conoscenza, le eccezioni
    che avrebbe potuto opporre al delegante, salvo che sia nullo il rapporto tra delegante e delegatario. Il delegato non puo' neppure
    opporre le eccezioni relative al rapporto tra il delegante e il delegatario, se ad esso le parti non hanno fatto espresso
    riferimento.»
    [RD:1942:262 art. 1272] «Se non si e' convenuto diversamente, il terzo non puo' opporre al creditore le eccezioni relative ai suoi
    rapporti col debitore originario. Puo' opporgli invece le eccezioni che al creditore avrebbe potuto opporre il debitore originario,
    se non sono personali a quest'ultimo e non derivano da fatti successivi all'espromissione. Non puo' opporgli la compensazione che
    avrebbe potuto opporre il debitore originario, quantunque si sia verificata prima dell'espromissione.»
    [RD:1942:262 art. 1273] «puo' opporre al creditore le eccezioni fondate sul contratto in base al quale l'assunzione e' avvenuta» -/
def Defence.available (n : NewDebtor) (t : Terms) : Defence → Option Bool
  | .ownDealings => match n with
    | .delegation => some true
    | .unasked | .agreement => none
  | .withOldDebtor => match n with
    | .delegation => some (t.defencesKept || t.underlyingVoid)
    | .unasked => some t.defencesKept
    | .agreement => some true
  | .ofOldDebtor personal later => match n with
    | .delegation => some t.underlyingReferredTo
    | .unasked => some (!personal && !later)
    | .agreement => none
  | .setOffOfOldDebtor => match n with
    | .unasked => some false
    | .delegation | .agreement => none

/-- FINDING: the way in which a third person takes on the debt decides which defences he has if the contract is silent. In an *accollo* he can
    raise the defences founded on his contract with the old debtor, and in the two other ways he cannot (a delegate can if the relation of debtor and creditor
    is void). Who took on the debt unasked can instead raise the defences of the old debtor, except set-off and those that are personal or arose later; a
    delegate cannot raise them without an express reference. -/
theorem defences_in_silence :
    Defence.available .agreement ⟨false, false, false⟩ .withOldDebtor = some true ∧
    Defence.available .delegation ⟨false, false, false⟩ .withOldDebtor = some false ∧
    Defence.available .unasked ⟨false, false, false⟩ .withOldDebtor = some false ∧
    Defence.available .unasked ⟨false, false, false⟩ (.ofOldDebtor false false) = some true ∧
    Defence.available .delegation ⟨false, false, false⟩ (.ofOldDebtor false false) = some false := by decide

/-- Whether the creditor can go back to an old debtor whom he had freed, when the new one is insolvent. The rule holds for the delegation and
    for the *accollo* that has the release as express condition; for a release declared in other cases the text does not decide.
    `reserved`: he expressly reserved it; `insolventThen`: the new debtor was insolvent when he took on the debt.
    [RD:1942:262 art. 1274] «Il creditore che, in seguito a delegazione, ha liberato il debitore originario, non ha azione contro di lui se il
    delegato diviene insolvente, salvo che ne abbia fatto espressa riserva. Tuttavia, se il delegato era insolvente al tempo in cui assunse
    il debito in confronto del creditore, il debitore originario non e' liberato. Le medesime disposizioni si osservano quando il creditore
    ha aderito all'accollo stipulato a suo favore e la liberazione del debitore originario era condizione espressa della stipulazione.» -/
def oldDebtorAnswersAgain (n : NewDebtor) (releaseWasCondition reserved insolventThen : Bool) : Option Bool :=
  match n with
  | .delegation => some (reserved || insolventThen)
  | .agreement => if releaseWasCondition then some (reserved || insolventThen) else none
  | .unasked => none

/-- Whether a guarantee survives the release of the old debtor. [RD:1942:262 art. 1275] «si estinguono le garanzie annesse al credito, se colui
    che le ha prestate non consente espressamente a mantenerle» -/
def guaranteeSurvives (oldDebtorReleased guarantorConsents : Bool) : Bool := !oldDebtorReleased || guarantorConsents

/-- What the creditor has when the new debt is declared void or annulled, after he had freed the old debtor: the claim on him revives, the
    guarantees of third persons do not. [RD:1942:262 art. 1276] «l'obbligazione di questo rivive, ma il creditore non puo' valersi delle
    garanzie prestate da terzi» -/
def afterInvalidity (newDebtInvalid : Bool) : (Bool × Bool) := (newDebtInvalid, false)

/-- A creditor who frees the old debtor risks more than the new one's solvency: without the consent of the guarantors he loses their
    guarantee at once, and it does not come back with the old debt. -/
theorem release_costs_the_guarantee : guaranteeSurvives true false = false ∧ afterInvalidity true = (true, false) := ⟨rfl, rfl⟩

end ItalianLaw.Civil.Claims
