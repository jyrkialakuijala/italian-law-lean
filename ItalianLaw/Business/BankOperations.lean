import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Bank contracts of the Civil Code

Deposits of money and securities, safe-deposit boxes, credit line, advance on a pledge, operations on a current account. Artt.
1834–1860 of the Civil Code. What the banking act adds on form, prices, changes and withdrawal is in `BankContracts.lean`.

    COVERS RD:1942:262 1834-1860
    LEFT OUT RD:1942:262 1836: whom the bank may pay on a bearer savings book; in Business/CustodyOfSecurities.lean
    LEFT OUT RD:1942:262 1842, 1843: definition of the credit line; use of it in several parts is in Business/CustodyOfSecurities.lean
    LEFT OUT RD:1942:262 1847, 1848: insurance and storage of pledged goods; in Business/CustodyOfSecurities.lean
    LEFT OUT RD:1942:262 1856, 1857: reference to the rules on mandate and on the current account
    LEFT OUT RD:1942:262 1858, 1859, 1860: definition of discount and rights of the bank on the bill and the goods
-/

namespace ItalianLaw.Business.BankOperations

open ItalianLaw.Core

/-! ## Deposits, securities, safe-deposit boxes -/

/-- Agreements in bank deposits that the code voids.
    [RD:1942:262 art. 1835] «Le annotazioni sul libretto, firmate dall'impiegato della banca che appare addetto al servizio,
    fanno piena prova nei rapporti tra banca e depositante. E' nullo ogni patto contrario.»
    [RD:1942:262 art. 1838] «E' nullo il patto col quale si esonera la banca dall'osservare, nell'amministrazione dei titoli,
    l'ordinaria diligenza.» -/
inductive VoidDepositClause where
  | againstProofBySavingsBook
  | noOrdinaryDiligenceForSecurities
  deriving DecidableEq, Repr

/-- When the bank gives back a deposit of money. `agreedEnd`: fixed term; `notice`: agreed or, without agreement, by usage.
    [RD:1942:262 art. 1834] «alla scadenza del termine convenuto ovvero a richiesta del depositante, con l'osservanza del
    periodo di preavviso stabilito dalle parti o dagli usi. Salvo patto contrario, i versamenti e i prelevamenti si eseguono
    alla sede della banca» -/
def depositDue (agreedEnd : Option Date) (asked : Date) (noticeDays : Nat) : Date :=
  match agreedEnd with
  | some d => nextWorkingDay d
  | none => civilExpiry asked (.days noticeDays)

/-- Whether the bank answers for the premises and the integrity of a safe-deposit box. On clauses that limit this the article is
    silent.
    [RD:1942:262 art. 1839] «la banca risponde verso l'utente per l'idoneita' e la custodia dei locali e per l'integrita' della
    cassetta, salvo il caso fortuito» -/
def liableForBox (fortuitousEvent : Bool) : Bool := !fortuitousEvent

/-- Whether one holder of a box may open it alone. `noticeOfDeath`: the bank was told that a holder has died; then the agreement
    of all entitled is needed, or an order of the court.
    [RD:1942:262 art. 1840] «l'apertura di essa e' consentita singolarmente a ciascuno degli intestatari, salvo diversa
    pattuizione» «non puo' consentire l'apertura della cassetta se non con l'accordo di tutti gli aventi diritto o secondo le
    modalita' stabilite dall'autorita' giudiziaria» -/
def mayOpenAlone (jointOpeningAgreed noticeOfDeath : Bool) : Bool := !jointOpeningAgreed && !noticeOfDeath

/-- First day on which the bank can ask the court to open the box after the contract has ended. The article already names the
    justice of the peace, but the act that put him there has been postponed again and again, last by
    [RD:1942:262 art. 1841] «Le disposizioni dell'articolo 27 entrano in vigore il 31 ottobre 2027».
    [RD:1942:262 art. 1841] «Quando il contratto e' scaduto, la banca, previa intimazione all'intestatario e decorsi sei mesi
    dalla data della medesima, puo' chiedere» -/
def forcedOpeningFrom (formalNotice : Date) : Date := (plainExpiry formalNotice (.months 6)).addDays 1

/-! ## Credit line, advance on a pledge, current account -/

/-- Whether the bank can end a credit line for a fixed term before its end; `none` while the just cause is not assessed.
    [RD:1942:262 art. 1845] «Salvo patto contrario, la banca non puo' recedere dal contratto prima della scadenza del termine,
    se non per giusta causa.» -/
def endsFixedCreditLine (agreedOtherwise : Bool) (justCause : Finding) : Option Bool :=
  if agreedOtherwise then some true else justCause.decide true false

/-- Day by which the client pays back after such a withdrawal: never less than fifteen days, whatever the bank grants. The use
    of the credit ends at once.
    [RD:1942:262 art. 1845] «Il recesso sospende immediatamente l'utilizzazione del credito, ma la banca deve concedere un
    termine di almeno quindici giorni per la restituzione delle somme utilizzate e dei relativi accessori.» -/
def payBackBy (withdrawn : Date) (granted : Nat) : Date := civilExpiry withdrawn (.days (max 15 granted))

/-- Days of notice to end a credit line without a term, for either party. A client may be freer: see `BankContracts.exitChargeStands`.
    [RD:1942:262 art. 1845] «mediante preavviso nel termine stabilito dal contratto, dagli usi o, in mancanza, in quello di
    quindici giorni» -/
def creditLineNotice (agreed usage : Option Nat) : Nat := agreed.getD (usage.getD 15)

/-- Days of notice to end another open-ended operation on a current account; `none`: a period was agreed, which this article,
    unlike art. 1845, does not name.
    [RD:1942:262 art. 1855] «dandone preavviso nel termine stabilito dagli usi o, in mancanza, entro quindici giorni» -/
def accountNotice (agreed usage : Option Nat) : Option Nat := if agreed.isSome then none else some (usage.getD 15)

/-- What the bank may do when the security for a credit line has become insufficient and the client does not add to it.
    [RD:1942:262 art. 1844] «questa non si estingue prima della fine del rapporto per il solo fatto che l'accreditato cessa di
    essere debitore della banca. Se la garanzia diviene insufficiente, la banca puo' chiedere un supplemento di garanzia o la
    sostituzione del garante. Se l'accreditato non ottempera alla richiesta, la banca puo' ridurre il credito proporzionalmente
    al diminuito valore della garanzia o recedere dal contratto.» The reduced credit: -/
def reducedCredit (credit : NatCents) (valueNow valueBefore : NatCents) : NatCents :=
  if valueBefore = 0 then credit else credit * min valueNow valueBefore / valueBefore

theorem reducedCredit_le (c a b : NatCents) : reducedCredit c a b ≤ c := by
  unfold reducedCredit
  split
  · exact Nat.le_refl _
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm b]; exact Nat.mul_le_mul_left c (Nat.min_le_right a b))

/-- Whether the bank can ask for more security for an advance on pledged securities or goods, with the warning that they will be
    sold.
    [RD:1942:262 art. 1850] «Se il valore della garanzia diminuisce almeno di un decimo rispetto a quello che era al tempo del
    contratto, la banca puo' chiedere al debitore un supplemento di garanzia» -/
def supplementDue (valueNow atContract : NatCents) : Bool := decide (10 * valueNow ≤ 9 * atContract) && decide (0 < atContract)

/-- Whether the bank may dispose of the things pledged. If they are individualized in a document, only by an agreement proved in
    writing.
    [RD:1942:262 art. 1846] «la banca non puo' disporre delle cose ricevute in pegno, se ha rilasciato un documento nel quale le
    cose stesse sono individuate. Il patto contrario deve essere provato per iscritto.» -/
def bankMayDispose (individualizedInDocument agreementProvedInWriting : Bool) : Bool :=
  !individualizedInDocument || agreementProvedInWriting

/-- What the bank gives back of things not individualized, or of which it may dispose, by value when the claims fall due.
    [RD:1942:262 art. 1851] «la banca deve restituire solo la somma o la parte delle merci o dei titoli che eccedono l'ammontare
    dei crediti garantiti. L'eccedenza e' determinata in relazione al valore delle merci o dei titoli al tempo della scadenza
    dei crediti.» -/
def givenBack (valueWhenDue secured : NatCents) : NatCents := valueWhenDue - secured

/-- Part of the pledged things, by value, that the client can take back for a partial repayment; `none`: the credit left would
    not be sufficiently secured. If nothing is owed any more, all of them.
    [RD:1942:262 art. 1849] «previo rimborso proporzionale delle somme anticipate e delle altre somme spettanti alla banca
    secondo la disposizione dell'articolo precedente, salvo che il credito residuo risulti insufficientemente garantito» -/
def partTakenBack (pledged repaid owed : NatCents) (restSufficientlySecured : Bool) : Option NatCents :=
  if owed = 0 then some pledged
  else if restSufficientlySecured then some (pledged * min repaid owed / owed) else none

/-- Balance between bank and client over all accounts, also in different currencies (here in one). `none`: excluded by
    agreement, each balance stands alone.
    [RD:1942:262 art. 1853] «i saldi attivi e passivi si compensano reciprocamente, salvo patto contrario» -/
def netBalance (excluded : Bool) (balances : List EuroCents) : Option EuroCents :=
  if excluded then none else some balances.sum

/-- What the bank can claim from one of several holders of an account with a debit balance `debt`; `none`: the holders cannot
    act separately, a case that the article does not cover.
    [RD:1942:262 art. 1854] «Nel caso in cui il conto sia intestato a piu' persone, con facolta' per le medesime di compiere
    operazioni anche separatamente, gli intestatari sono considerati creditori o debitori in solido dei saldi del conto.» -/
def claimOnOneHolder (separateOperations : Bool) (debt : NatCents) : Option NatCents := if separateOperations then some debt else none

/-- When the client can dispose of a credit balance.
    [RD:1942:262 art. 1852] «il correntista puo' disporre in qualsiasi momento delle somme risultanti a suo credito, salva
    l'osservanza del termine di preavviso eventualmente pattuito» -/
def balanceAvailable (asked : Date) (agreedNotice : Option Nat) : Date := plainExpiry asked (.days (agreedNotice.getD 0))

end ItalianLaw.Business.BankOperations
