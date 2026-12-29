import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Investment funds that lend

What a manager has to do and not to do when an alternative investment fund (*FIA*, here AIF) grants or buys loans: to whom
the fund may not lend, what becomes of the income, which costs the investors are told, the ban on lending only to sell on,
the part of sold loans that stays in the fund, the notice to the Bank of Italy for funds of other States of the Union, and
the rules on banking transparency that the manager keeps. Artt. 46-bis, 46-ter and 46-quater of the finance act, D.Lgs. 24
February 1998, n. 58.

    COVERS DLGS:1998:58 46-bis, 46-ter, 46-quater
    LEFT OUT DLGS:1998:58 46-bis: the open form of a credit fund (par. 1-quinquies) is `InvestmentFunds.openCreditFundComplies`; the implementing rules of the Bank of Italy (par. 1-sexies)
    LEFT OUT DLGS:1998:58 46-ter: how the Bank of Italy has funds take part in its credit register (par. 3), which it may arrange and has to settle itself; par. 4 only keeps the other Italian rules, for marketing see `InvestmentFunds.lean`
    LEFT OUT DLGS:1998:58 190: only the paragraphs of artt. 46-bis and 46-ter whose breach it fines; persons, other articles and special cases are in `InvestmentServices.lean` and `FinancialAdvisers.lean`
    LEFT OUT DLGS:2026:39 1: only the changes to artt. 46-bis, 46-ter and 46-quater and its paragraph 2
    LEFT OUT DLGS:2026:39 3: only the day from which that decree applies
    LEFT OUT DLGS:1993:385 128-bis: only that lenders join a scheme for disputes with clients; see `BankContracts.lean`

**From when.** Nearly all of this applies from 16 April 2026 (`lendingTextDay`). Definitions with a date answer for both sides
of it where the amending decree shows the earlier words. The others describe the wording since that day; read them through
`sinceLendingTextDay`, which answers `none` for an earlier step. The text has no transitional rule for loans granted before.

What the manager owes to the borrower under title VI of the banking act is in `BankContracts.lean` (chapters I and III) and
`ConsumerCredit.lean` (chapters I-bis and II); here only whether these chapters apply.
-/

namespace ItalianLaw.Business.LendingFunds

open ItalianLaw.Core

/-! ## The first day -/

/-- [DLGS:2026:39 art. 3] «Le disposizioni del presente decreto si applicano a decorrere dal 16 aprile 2026.» -/
def lendingTextDay : Date := ⟨2026, 4, 16⟩

/-- Answer of a definition in the present wording for a step taken on `d`. Before 16 April 2026 the paragraphs 1-bis to 1-sexies of
    art. 46-bis did not exist ([DLGS:2026:39 art. 1] «dopo il comma 1 sono aggiunti i seguenti»); whether other rules asked for the
    same is not decided here: `none`. -/
def sinceLendingTextDay {α : Type} (d : Date) (answer : α) : Option α := if d < lendingTextDay then none else some answer

theorem first_day {α : Type} (a : α) :
    sinceLendingTextDay ⟨2026, 4, 15⟩ a = none ∧ sinceLendingTextDay ⟨2026, 4, 16⟩ a = some a := by
  constructor <;> rfl

/-! ## What counts as lending, and which funds -/

/-- How money reaches the borrower. -/
inductive Route where
  /-- By the fund, or by the manager for the fund and out of its assets; buying loans included. -/
  | direct
  /-- Through a third party or a vehicle that lends for the fund or for its manager. -/
  | throughOther (fundOrManagerShapesLoanBeforeExposure : Bool)
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 46-bis] «l'attivita' di concessione di finanziamenti sotto qualsiasi forma, incluso l'acquisto di crediti,
    svolta direttamente da parte di un FIA, o di un GEFIA per conto del FIA gestito e a valere sul patrimonio del FIA, oppure
    indirettamente attraverso un terzo o una societa' veicolo» «quando il GEFIA o il FIA partecipa alla strutturazione del
    prestito, o all'accordo preliminare delle sue caratteristiche o alla loro definizione, prima di assumere esposizioni sul
    finanziamento» -/
def isLending : Route → Bool
  | .direct => true
  | .throughOther shapes => shapes

/-- A fund, as far as loans go. Amounts in cents. -/
structure Fund where
  /-- Its strategy consists mainly in investing in loans. -/
  strategyMainlyLoans : Bool
  /-- Nominal value of the loans it holds. -/
  loansNominal : NatCents
  netAssetValue : NatCents
  /-- It invests in at least one loan. -/
  anyLoan : Bool
  deriving DecidableEq, Repr

/-- *FIA di credito*. [DLGS:1998:58 art. 46-bis] «presenta alternativamente uno dei seguenti requisiti: 1) ha una strategia di
    investimento che consiste principalmente nell'investire in crediti; 2) detiene in portafoglio crediti aventi un valore
    nozionale che rappresenta almeno il 50 per cento del suo valore patrimoniale netto» -/
def Fund.isCreditFund (f : Fund) : Bool :=
  f.strategyMainlyLoans || (decide (0 < f.loansNominal) && decide (f.netAssetValue * 50 ≤ f.loansNominal * 100))

/-- [DLGS:1998:58 art. 46-bis] «i FIA, diversi dai FIA di credito, che investono in almeno un credito» -/
def Fund.alsoLends (f : Fund) : Bool := !f.isCreditFund && f.anyLoan

/-- Whether parr. 1-bis, 1-ter and 1-quater reach the fund: both kinds. -/
def Fund.boundByLendingRules (f : Fund) : Bool := f.isCreditFund || f.alsoLends

/-- Exactly half of the net asset value makes a credit fund, one cent less does not. -/
theorem half_threshold :
    Fund.isCreditFund ⟨false, 5000, 10000, true⟩ = true ∧ Fund.isCreditFund ⟨false, 4999, 10000, true⟩ = false := by decide

/-- One loan is enough to come under the rules, however small its share of the fund. -/
theorem one_loan_is_enough (f : Fund) (h : f.anyLoan = true) : f.boundByLendingRules = true := by
  simp [Fund.boundByLendingRules, Fund.alsoLends, h]

/-- *Prestito di azionista*, by `stake` in hundredths of a per cent of capital or of votes, whichever is greater. The three articles
    use the notion for nothing else; other articles of the act refer to it.
    [DLGS:1998:58 art. 46-bis] «un finanziamento concesso da un FIA a un'impresa nella quale il FIA detiene, direttamente o
    indirettamente, almeno il 5 per cento del capitale o dei diritti di voto e che non puo' essere venduto a terzi
    indipendentemente dagli strumenti di capitale detenuti dal FIA nella stessa impresa» -/
def isShareholderLoan (stake : BasisPoints) (sellableWithoutTheShares : Bool) : Bool :=
  decide (500 ≤ stake) && !sellableWithoutTheShares

/-- A fund that uses leverage. [DLGS:1998:58 art. 46-bis] «un FIA le cui esposizioni sono aumentate dal GEFIA che lo gestisce, sia
    tramite finanziamenti in contante o in titoli oppure tramite il ricorso alla leva finanziaria attraverso l'assunzione di
    posizioni in strumenti derivati o mediante qualsiasi altro mezzo» -/
def usesLeverage (borrowsCashOrSecurities derivatives otherMeans : Bool) : Bool :=
  borrowsCashOrSecurities || derivatives || otherMeans

/-- Capital of the fund. [DLGS:1998:58 art. 46-bis] «i conferimenti di capitale aggregati e gli impegni non ancora richiamati per un
    FIA, calcolati sulla base degli importi investibili previa deduzione di tutte le commissioni, di tutti i costi e di tutte
    le spese sostenuti direttamente o indirettamente dagli investitori» -/
def fundCapital (contributed uncalledCommitments feesAndCosts : NatCents) : NatCents :=
  contributed + uncalledCommitments - feesAndCosts

/-! ## To whom an Italian fund may lend (art. 46-bis parr. 1 and 1-bis) -/

inductive Borrower where
  | manager
  | staffOfManager
  /-- Third party to which the manager has delegated functions, or its staff. -/
  | delegateOfManager
  | staffOfDelegate
  /-- Depositary of this fund. -/
  | depositary
  /-- Third party to which the depositary has delegated functions in relation to this fund. -/
  | delegateOfDepositary
  /-- In the group of the manager. `financesListed`: it finances a person of letters a), b) or c). -/
  | groupOfManager (financialUndertaking financesListed : Bool)
  | unrelated
  deriving DecidableEq, Repr

/-- Whether an Italian fund that lends may invest in a loan granted to this borrower. The ban also covers loans that somebody else
    granted and the fund buys.
    [DLGS:1998:58 art. 46-bis] «I FIA di credito e i FIA che investono anche in credito italiani non investono in crediti erogati ai
    seguenti soggetti: a) il GEFIA che li gestisce e il relativo personale; b) le terze parti ai quali il GEFIA ha delegato
    funzioni e il relativo personale; c) il depositario dei FIA stessi e le terze parti ai quali il depositario ha delegato
    funzioni in relazione a tali FIA; d) i soggetti appartenenti al gruppo del GEFIA, salvo il caso in cui essi siano imprese
    finanziarie che non finanziano i soggetti di cui al presente comma, lettere a), b), e c)»
    A person in two of the groups must be allowed under each (`allBorrowersAllowed`). The staff of the depositary is not named. -/
def borrowerAllowed : Borrower → Bool
  | .manager | .staffOfManager | .delegateOfManager | .staffOfDelegate | .depositary | .delegateOfDepositary => false
  | .groupOfManager financial financesListed => financial && !financesListed
  | .unrelated => true

/-- For a borrower to whom several descriptions apply. -/
def allBorrowersAllowed (descriptions : List Borrower) : Bool := descriptions.all borrowerAllowed

/-- A financial company of the group that is also a delegate of the manager gets no loan. -/
theorem delegate_in_group_barred (l : List Borrower) (h : Borrower.delegateOfManager ∈ l) : allBorrowersAllowed l = false := by
  simp only [allBorrowersAllowed, List.all_eq_false]
  exact ⟨_, h, by simp [borrowerAllowed]⟩

/-- Whether an Italian fund may lend to a consumer on `d`. Since 16 April 2026 the article no longer shuts consumers out:
    [DLGS:1998:58 art. 46-bis] «I FIA italiani possono investire in crediti, a valere sul proprio patrimonio nel rispetto delle norme
    del presente decreto e delle relative disposizioni attuative»
    Until then the paragraph had the words that were taken out: [DLGS:2026:39 art. 1] «a favore di soggetti diversi da consumatori» -/
def consumerLoanAllowed (d : Date) : Bool := decide (lendingTextDay ≤ d)

/-- Whether an Italian fund that lends may invest on `d` in a loan, granted or bought; for the banned persons before 16 April 2026
    `none`. -/
def loanComplies (d : Date) (consumer : Bool) (descriptions : List Borrower) : Option Bool :=
  if consumer && !consumerLoanAllowed d then some false
  else if allBorrowersAllowed descriptions then some true
  else sinceLendingTextDay d false

theorem loan_examples :
    loanComplies ⟨2026, 4, 15⟩ true [.unrelated] = some false ∧ loanComplies ⟨2026, 4, 16⟩ true [.unrelated] = some true ∧
    loanComplies ⟨2026, 5, 4⟩ false [.staffOfManager] = some false ∧
    loanComplies ⟨2026, 3, 2⟩ false [.staffOfManager] = none := by decide

/-- To be a consumer lifts no ban: staff of the manager who borrow as consumers stay barred. -/
theorem consumer_staff_barred (d : Date) (h : lendingTextDay ≤ d) (l : List Borrower) (hl : allBorrowersAllowed l = false) :
    loanComplies d true l = some false := by
  have h' : ¬ d < lendingTextDay := Int.not_lt.mpr h
  simp [loanComplies, consumerLoanAllowed, h, hl, sinceLendingTextDay, h']

/-! ## Income and costs (par. 1-ter) -/

/-- Whether the fund gets what is due: the whole income of the loans less the expenses of administering them. The
    sentence names no other deduction; what counts as such an expense it does not define.
    [DLGS:1998:58 art. 46-bis] «I proventi dei crediti in cui investono i FIA di credito e i FIA che investono anche in crediti sono
    attribuiti integralmente ai FIA stessi, dedotte le spese di amministrazione.» -/
def incomeComplies (income administrationExpenses creditedToFund : NatCents) : Bool :=
  decide (income ≤ creditedToFund + administrationExpenses)

/-- Every cent kept beyond the expenses is a breach. -/
theorem nothing_kept (income expenses kept : Nat) (h : expenses + kept ≤ income) (hk : 0 < kept) :
    incomeComplies income expenses (income - expenses - kept) = false := by
  refine decide_eq_false ?_
  show ¬ (income ≤ income - expenses - kept + expenses)
  omega

/-- What investors are told. The article names no form, no day and no intervals.
    [DLGS:1998:58 art. 46-bis] «informano gli investitori di tutti i costi e spese relativi all'amministrazione e alla gestione dei
    crediti oggetto di investimento da parte del FIA» -/
def costInformationComplies (allAdministrationCosts allManagementCosts : Bool) : Bool :=
  allAdministrationCosts && allManagementCosts

/-! ## Lending to sell on (par. 1-quater) -/

/-- Whether a fund with such a strategy may be set up. `partOnlyToTransfer`: the strategy consists, wholly or in part, in investing
    in loans with the sole aim to assign or transfer them.
    [DLGS:1998:58 art. 46-bis] «E' vietata la costituzione di FIA di cui al comma 01, lettere b) e f), la cui strategia di investimento
    consista in tutto o in parte nell'investire in crediti con la sola finalita' di cederli o trasferirli a terzi.» -/
def strategyAllowed (partOnlyToTransfer : Bool) : Bool := !partOnlyToTransfer

/-- What stays in the fund when part of its loans is assigned: at least five per cent of the nominal value of what was assigned.
    The sentence has no exceptions, does not say for how long the part is kept, nor whether it is measured loan by loan; the
    definition compares the two amounts it is given.
    [DLGS:1998:58 art. 46-bis] «Nel caso in cui una parte dei crediti in cui investono tali FIA sia ceduta o trasferita a terzi, il FIA
    mantiene il 5 per cento del valore nozionale dei crediti ceduti o trasferiti nel proprio portafoglio.» -/
def retentionComplies (transferredNominal keptNominal : NatCents) : Bool :=
  decide (transferredNominal * 5 ≤ keptNominal * 100)

/-- Five per cent exactly are enough, one cent less is not. -/
theorem retention_threshold :
    retentionComplies (euros 1000000) (euros 50000) = true ∧ retentionComplies (euros 1000000) (euros 50000 - 1) = false := by
  decide

/-- The more is assigned, the more must stay. -/
theorem retention_monotone (t t' k : Nat) (h : t ≤ t') (hk : retentionComplies t' k = true) : retentionComplies t k = true := by
  have hk' : t' * 5 ≤ k * 100 := of_decide_eq_true hk
  refine decide_eq_true ?_
  show t * 5 ≤ k * 100
  omega

/-! ## Funds of other States of the Union that lend in Italy (art. 46-ter) -/

/-- [DLGS:1998:58 art. 46-ter] «I gestori che gestiscono FIA UE che intendono investire in crediti a valere sul proprio patrimonio in
    Italia informano la Banca d'Italia all'avvio di tale operativita'.» No number of days is given; to tell it later than the start
    is not what the words ask. A notice is asked for, no authorisation. In this wording since 16 April 2026. -/
def startNoticeComplies (startsLendingInItaly bankOfItalyToldAtStart : Bool) : Bool :=
  !startsLendingInItaly || bankOfItalyToldAtStart

/-- Answer to a request of the Bank of Italy or of the Consob; they set manner and term, and may ask the staff too.
    [DLGS:1998:58 art. 46-ter] «possono chiedere, nell'ambito delle rispettive competenze, ai gestori, la comunicazione di dati e
    notizie e la trasmissione di atti e documenti con le modalita' e nei termini dalle stesse stabiliti» -/
def requestAnswerComplies (requested answeredInMannerAndTermSet : Bool) : Bool := !requested || answeredInMannerAndTermSet

/-! ## Banking transparency (art. 46-quater) -/

/-- Chapters of title VI of the banking act. -/
inductive Chapter where
  | one          -- I
  | oneBis       -- I-bis, consumer credit on residential property
  | two          -- II, credit to consumers
  | twoBis       -- II-bis, payment services
  | twoTer       -- II-ter, payment accounts
  | three        -- III
  deriving DecidableEq, Repr

/-- Whether art. 46-quater reaches the loan. `false`: it does not; other articles are not decided here. It speaks of loans that a fund
    grants, not of loans it buys.
    [DLGS:1998:58 art. 46-quater] «Ai crediti erogati in Italia da parte di FIA italiani e FIA UE, a valere sul proprio patrimonio» -/
def transparencyReaches (grantedByFund inItaly fundItalianOrOfUnion : Bool) : Bool :=
  grantedByFund && inItaly && fundItalianOrOfUnion

/-- Whether a chapter applies to such a loan on `d`. Each chapter keeps its own scope: that of credit to consumers needs a consumer.
    [DLGS:1998:58 art. 46-quater] «si applicano le disposizioni sulla trasparenza delle condizioni contrattuali e dei rapporti con i
    clienti di cui al Titolo VI, Capi I, I-bis, II e III»; and also the administrative fines of title VIII, chapters V and VI.
    Until 15 April 2026: [DLGS:2026:39 art. 1] «Capi I e III, con esclusione dell'articolo 128-bis»
    Not modelled: [DLGS:1998:58 art. 46-quater] «fermo restando quanto previsto dall'articolo 23, comma 4», which keeps title VI away
    from investment services and the placing of financial products, but not from credit under chapters I-bis and II. -/
def chapterApplies (d : Date) : Chapter → Bool
  | .one | .three => true
  | .oneBis | .two => decide (lendingTextDay ≤ d)
  | .twoBis | .twoTer => false

/-- Whether the manager has to belong to a scheme for the settlement of disputes with clients out of court.
    [DLGS:1993:385 art. 128-bis] «aderiscono a sistemi di risoluzione stragiudiziale delle controversie con la clientela»
    Until 15 April 2026 the article was left out; since then [DLGS:2026:39 art. 1] «si applicano le disposizioni contenute nella
    deliberazione del CICR del 29 luglio 2008, n. 275» to the managers of these funds. -/
def disputeSchemeRequired (d : Date) : Bool := decide (lendingTextDay ≤ d)

/-- The two dates of the article agree: consumers may borrow from the day on which the chapters that protect them apply. -/
theorem consumers_enter_with_their_rules (d : Date) :
    consumerLoanAllowed d = chapterApplies d .two ∧ consumerLoanAllowed d = disputeSchemeRequired d := ⟨rfl, rfl⟩

inductive Bound where
  | managerOfFund
  | depositary
  | servicerOfLoans
  deriving DecidableEq, Repr

/-- Whom this sentence binds: the manager, also when somebody else deals with the borrowers. Duties that others have under the banking
    act itself are not decided here.
    [DLGS:1998:58 art. 46-quater] «Al rispetto degli obblighi previsti dalle disposizioni indicate al comma 1 e' tenuto il gestore del
    FIA.» -/
def boundByTransparency : Bound → Bool
  | .managerOfFund => true
  | .depositary | .servicerOfLoans => false

/-! ## Fines -/

/-- Duties of the three articles, by paragraph. -/
inductive Duty where
  | generalLimits         -- 46-bis, 1
  | barredBorrowers       -- 46-bis, 1-bis
  | incomeAndCosts        -- 46-bis, 1-ter
  | noLendingToSell       -- 46-bis, 1-quater, first sentence
  | retention             -- 46-bis, 1-quater, second sentence
  | openForm              -- 46-bis, 1-quinquies
  | startNotice           -- 46-ter, 2
  | answerToAuthorities   -- 46-ter, 3
  | transparency          -- 46-quater
  deriving DecidableEq, Repr

/-- Whether art. 190 names the paragraph among those whose breach it fines. `false` is no statement that the breach stays without
    consequence: the duties of art. 46-quater have the fines of the banking act, and those of par. 1 may rest on other articles
    that are named. Neither these articles nor art. 190 say that the loan is void.
    [DLGS:1998:58 art. 190] «la sanzione amministrativa pecuniaria da euro trentamila fino a euro cinque milioni, ovvero fino al dieci per
    cento del fatturato, quando tale importo e' superiore a euro cinque milioni»
    [DLGS:1998:58 art. 190] «46-bis, commi 1-bis, 1-ter, 1-quater, 1-quinquies e 1-sexies, primo periodo; 46-ter, commi 2 e 3»
    These paragraphs were added by D.Lgs. 39/2026, so from 16 April 2026. -/
def namedInArticle190 : Duty → Bool
  | .generalLimits | .transparency => false
  | .barredBorrowers | .incomeAndCosts | .noLendingToSell | .retention | .openForm | .startNotice | .answerToAuthorities => true

end ItalianLaw.Business.LendingFunds
