import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Contracts for investment services

Form and nullity of the contract, price left to usage, collateral by transfer of title, burden of proof; portfolio management;
investment advice; benefits from third parties; products of banks and insurers; bonds of low denomination; markets; settlement of
disputes and compensation scheme. *Testo unico della finanza* (D.Lgs. 58/1998). Conduct, clients' assets, crimes and fines are in
`InvestmentServices.lean`.

A special law beside general ones. For investment services the answers of `BankContracts.lean` (title VI of the banking act: form,
price that replaces a void one, change by the bank alone, withdrawal) do not hold: see `bankingTitleApplies`. The mandate of the Civil
Code is in `Agency.lean`, the general rule on nullity in `Civil/Contract.lean`, the bet without action in `ForbiddenAgreements.lean`.

`none` means that the article does not decide or that a standard is not yet assessed. Regulations of the Consob, the Bank of Italy
and the Union are not used.

    COVERS DLGS:1998:58 23, 24, 24-bis, 25, 25-bis, 25-ter, 25-quater, 29, 32-bis, 32-ter, 32-ter.1, 59
    LEFT OUT DLGS:1998:58 1: only the definitions needed here are used
    LEFT OUT DLGS:1998:58 6: powers to make regulations; used only for the paragraph on professional clients that was repealed
    LEFT OUT DLGS:1998:58 25-bis: powers of the Consob over these products
    LEFT OUT DLGS:1998:58 25-ter: powers of the Consob, the IVASS and the body for advisers, and how they work together
    LEFT OUT DLGS:1998:58 29: how the Bank of Italy informs other authorities, and services in states outside the Union
    LEFT OUT DLGS:1998:58 32-ter: how the settlement body is composed and paid; its sanctions are in InvestmentServices.lean
    LEFT OUT DLGS:1998:58 32-ter.1: how the fund gets its money and may spend what is left over
    LEFT OUT DLGS:1998:58 30: used only for a reference that the decree of 2026 adapted
    LEFT OUT DLGS:2026:47 11: used only for the day of application
    LEFT OUT DLGS:1998:58 59: regulations on the schemes, attestation of the claims in insolvency, and the competent court
    LEFT OUT DLGS:2026:47 2: used only for the references that it adapted
    LEFT OUT RD:1942:262 2372: only the derogation from its second paragraph is used
-/

namespace ItalianLaw.Business.InvestmentContracts

open ItalianLaw.Core

/-! ## Form of the contract -/

/-- Form asked for: writing, unless a regulation of the Consob admits or orders another one for a type of contract.
    [DLGS:1998:58 art. 23] «La Consob, sentita la Banca d'Italia, puo' prevedere con regolamento che, per motivate ragioni o in
    relazione alla natura professionale dei contraenti, particolari tipi di contratto possano o debbano essere stipulati in altra
    forma» -/
inductive FormRule where
  | writing
  | otherAdmitted
  | otherOrdered
  deriving DecidableEq, Repr

structure ServiceContract where
  /-- For an accessory service only, not for an investment service. -/
  accessoryOnly : Bool
  /-- For accessory services: a contract is provided for. -/
  accessoryContractProvidedFor : Bool
  formRule : FormRule
  inWriting : Bool
  /-- The other form that the regulation describes was used. -/
  inOtherForm : Bool
  copyDelivered : Bool
  /-- In line with the delegated acts of directive 2014/65/EU. -/
  conformsToDelegatedActs : Finding
  deriving DecidableEq, Repr

/-- Whether paragraph 1 asks for a form at all. [DLGS:1998:58 art. 23] «I contratti relativi alla prestazione dei servizi di investimento, e,
    se previsto, i contratti relativi alla prestazione dei servizi accessori» -/
def ServiceContract.inScope (c : ServiceContract) : Bool := !c.accessoryOnly || c.accessoryContractProvidedFor

def ServiceContract.formObserved (c : ServiceContract) : Bool :=
  match c.formRule with
  | .writing => c.inWriting
  | .otherAdmitted => c.inWriting || c.inOtherForm
  | .otherOrdered => c.inOtherForm

/-- Whether the firm has done what paragraph 1 orders. For a contract in another form the article does not say whether a copy is due; the
    regulation that admits it would, which is part of `inOtherForm`.
    [DLGS:1998:58 art. 23] «sono redatti per iscritto, in conformita' a quanto previsto dagli atti delegati della direttiva
    2014/65/UE, e un esemplare e' consegnato ai clienti» -/
def ServiceContract.complies (c : ServiceContract) : Option Bool :=
  if !c.inScope then some true
  else if !c.formObserved || (c.formRule != .otherOrdered && c.inWriting && !c.copyDelivered) then some false
  else c.conformsToDelegatedActs.decide true false

/-- Whether the contract is void for its form; who may say so is in `mayInvoke`. `none`: written, but no copy delivered or not in line
    with the delegated acts. The text does not say whether these belong to the prescribed form. The next sentence of the paragraph, on
    contracts [DLGS:1998:58 art. 23] «stipulati in altra forma», uses the word for the way in which a contract is made, which speaks
    against counting the delivery; but the nullity follows on the whole paragraph. (`BankContracts.contractValid` adopts, on the parallel
    words of the banking act, the reading that the delivery of a copy is no part of the form.)
    [DLGS:1998:58 art. 23] «Nei casi di inosservanza della forma prescritta, il contratto e' nullo.» -/
def ServiceContract.void (c : ServiceContract) : Option Bool :=
  if !c.inScope then some false
  else if !c.formObserved then some true
  else if c.complies = some true then some false else none

/-- An unlawful step is not the same as a void contract: every void one breaks the rule, but one without delivery of a copy breaks it while
    the text leaves its validity open. -/
theorem void_is_a_breach (c : ServiceContract) (h : c.void = some true) : c.complies = some false := by
  unfold ServiceContract.void at h
  unfold ServiceContract.complies
  split at h
  · cases h
  · split at h
    · simp_all
    · split at h <;> cases h

theorem no_copy_open (c : ServiceContract) (r : c.formRule = .writing) (s : c.accessoryOnly = false) (w : c.inWriting = true)
    (d : c.copyDelivered = false) : c.complies = some false ∧ c.void = none := by
  simp [ServiceContract.complies, ServiceContract.void, ServiceContract.inScope, ServiceContract.formObserved, r, s, w, d]

/-! ## Price, proof, collateral -/

/-- What the client owes under a price clause or a clause on another charge. `clientInvokes`: he relies on the nullity, which only he can.
    No other price takes the place of the void one, unlike in `BankContracts.Price.owed`.
    [DLGS:1998:58 art. 23] «E' nulla ogni pattuizione di rinvio agli usi per la determinazione del corrispettivo dovuto dal cliente e
    di ogni altro onere a suo carico. In tal casi nulla e' dovuto.» -/
def priceOwed (refersToUsage clientInvokes : Bool) (charged : NatCents) : NatCents :=
  if refersToUsage && clientInvokes then 0 else charged

/-- Whether title VI of the banking act governs an operation; `none`: the paragraph names it on neither side.
    `investmentSide`: an investment service or activity, the placement of financial products, or an operation or service that is a component of
    products under artt. 25-bis and 25-ter or under part IV, title II, chapter I. `creditOrPayment`: a credit operation, or a payment
    service or account under chapters I-bis, II, II-bis and II-ter of that title; this goes first.
    Whether a structured deposit is on the investment side is open, since the paragraph speaks of financial products and
    [DLGS:1998:58 art. 1] «non costituiscono prodotti finanziari i depositi bancari o postali non rappresentati da strumenti finanziari».
    [DLGS:1998:58 art. 23] «Le disposizioni del titolo VI, del T.U. bancario non si applicano: a) ai servizi e attivita' di
    investimento; b) al collocamento di prodotti finanziari; c) alle operazioni e ai servizi che siano componenti di prodotti
    finanziari assoggettati alla disciplina degli articoli 25-bis e 25-ter»
    [DLGS:1998:58 art. 23] «In ogni caso, alle operazioni di credito nonche' ai servizi e conti di pagamento disciplinati dai capi
    I-bis, II, II-bis e II-ter del T.U. bancario si applicano le pertinenti disposizioni del titolo VI del T.U. bancario.» -/
def bankingTitleApplies (investmentSide creditOrPayment : Bool) : Option Bool :=
  if creditOrPayment then some true else if investmentSide then some false else none

/-- A credit sold together with an investment stays under the banking act. -/
theorem credit_keeps_its_rules (investmentSide : Bool) : bankingTitleApplies investmentSide true = some true := rfl

/-- Whether collateral by transfer of title, given in the course of an investment or accessory service, is void.
    `forClientsObligations`: it secures or covers present or future, actual, contingent or
    prospective obligations of the client. For professional clients and eligible counterparties the paragraph leaves the matter to the
    Consob: `none`.
    [DLGS:1998:58 art. 23] «non vengono conclusi contratti di garanzia finanziaria con trasferimento del titolo di proprieta' con
    clienti al dettaglio al fine di assicurare o coprire obbligazioni presenti o future, effettive o condizionate o potenziali dei
    clienti. Sono nulli i contratti conclusi in violazione della presente disposizione.» -/
def collateralVoid (retail titleTransfer forClientsObligations : Bool) : Option Bool :=
  if titleTransfer && forClientsObligations then (if retail then some true else none) else some false

/-- Whether the rule that a bet gives no action can be raised against a contract; `none`: outside this paragraph.
    [DLGS:1998:58 art. 23] «Nell'ambito della prestazione dei servizi e attivita' di investimento, agli strumenti finanziari derivati
    nonche' a quelli analoghi individuati ai sensi dell'articolo 18, comma 5, lettera a), non si applica l'articolo 1933 del codice
    civile.» -/
def betDefenceOpen (derivativeOrAnalogous withinInvestmentService : Bool) : Option Bool :=
  if derivativeOrAnalogous && withinInvestmentService then some false else none

/-- Whether the firm must prove that it acted with the specific diligence required; `none`: another kind of case.
    [DLGS:1998:58 art. 23] «Nei giudizi di risarcimento dei danni cagionati al cliente nello svolgimento dei servizi di investimento e
    di quelli accessori, spetta ai soggetti abilitati l'onere della prova di aver agito con la specifica diligenza richiesta.»
    The same holds for bonds of low denomination: [DLGS:1998:58 art. 25-quater] «Si applica il comma 6 dell'articolo 23.» -/
def firmProvesDiligence (damagesClaim fromInvestmentOrAccessoryService : Bool) : Option Bool :=
  if damagesClaim && fromInvestmentOrAccessoryService then some true else none

/-! ## Portfolio management -/

/-- Clauses of a contract for portfolio management. -/
inductive PortfolioClause where
  | instructionsNotBinding
  | noWithdrawalBeforeADay
  /-- Notice before the client's withdrawal takes effect. -/
  | noticeByClient
  | chargeOnWithdrawal
  | votingByWrittenProxyForSeveralMeetings
  | votingByUnwrittenProxy
  /-- The manager keeps commissions or benefits of third parties beyond what `Benefit.mayBeKept` allows. -/
  | keepsThirdPartyBenefits
  deriving DecidableEq, Repr

/-- Whether a clause is void as contrary to art. 24; only the client may say so (`mayInvoke`). `none`: the article gives the right to
    withdraw at any time but does not speak of notice or of a charge.
    [DLGS:1998:58 art. 24] «a) il cliente puo' impartire istruzioni vincolanti in ordine alle operazioni da compiere; b) il cliente
    puo' recedere in ogni momento dal contratto, fermo restando il diritto di recesso del prestatore del servizio ai sensi
    dell'articolo 1727 del codice civile» (for the damages of the manager who withdraws see `Agency.renunciationDamages`)
    [DLGS:1998:58 art. 24] «puo' essere conferita al prestatore del servizio con procura da rilasciarsi per iscritto e per piu'
    assemblee, in deroga all'articolo 2372, secondo comma, del codice civile»; the rule left aside is
    [RD:1942:262 art. 2372] «la rappresentanza puo' essere conferita solo per singole assemblee».
    [DLGS:1998:58 art. 24] «Sono nulli i patti contrari alle disposizioni del presente articolo; la nullita' puo' essere fatta valere
    solo dal cliente.» -/
def PortfolioClause.void : PortfolioClause → Option Bool
  | .instructionsNotBinding | .noWithdrawalBeforeADay | .votingByUnwrittenProxy | .keepsThirdPartyBenefits => some true
  | .votingByWrittenProxyForSeveralMeetings => some false
  | .noticeByClient | .chargeOnWithdrawal => none

/-- What a manager does with the portfolio of a client. -/
inductive PortfolioStep where
  /-- Does not carry out an instruction on an operation, or carries out another one. -/
  | departsFromInstruction
  /-- Goes on as if the contract still bound a client who has withdrawn. -/
  | ignoresWithdrawal
  | votesWithoutWrittenProxy
  | votesOnWrittenProxy
  deriving DecidableEq, Repr

/-- Whether the step keeps to paragraph 1 of art. 24, quoted at `PortfolioClause.void`: the client's instructions bind, he may withdraw
    at any time, and the proxy for the votes is in writing. Whether an instruction may be refused for a reason outside the article (an
    unlawful operation, for instance) the article does not say. -/
def PortfolioStep.complies : PortfolioStep → Bool
  | .votesOnWrittenProxy => true
  | .departsFromInstruction | .ignoresWithdrawal | .votesWithoutWrittenProxy => false

/-! ## Benefits from third parties -/

inductive Service where
  | portfolioManagement
  | independentAdvice
  | otherAdvice
  | other
  deriving DecidableEq, Repr

/-- Fee, commission or other benefit paid or given by a third party or by somebody who acts for one. -/
structure Benefit where
  /-- The firm keeps it and does not pass it on. -/
  kept : Bool
  monetary : Bool
  /-- Of minimal size, and such that it cannot be thought to impair the duty to act in the client's best interest. -/
  minorAndHarmless : Finding
  canImproveService : Finding
  toldClearly : Bool
  deriving DecidableEq, Repr

/-- Whether the exception for minor benefits covers it. -/
def Benefit.excepted (b : Benefit) : Option Bool :=
  if b.monetary || !b.toldClearly || b.minorAndHarmless = .denied || b.canImproveService = .denied then some false
  else if b.minorAndHarmless = .unassessed || b.canImproveService = .unassessed then none else some true

/-- Whether the firm may deal with the benefit in this way. For other services and for advice that is not independent, artt. 24 and 24-bis
    have no such ban: `none`; art. 21 on conflicts of interest remains (`InvestmentServices.ConflictHandling`).
    Reading adopted: the ban is on accepting and keeping, so that a benefit passed on to the client is allowed; the other reading is that
    accepting is forbidden by itself.
    [DLGS:1998:58 art. 24] «non devono essere accettati e trattenuti onorari, commissioni o altri benefici monetari o non monetari
    pagati o forniti da terzi o da una persona che agisce per conto di terzi, ad eccezione dei benefici non monetari di entita' minima
    che possono migliorare la qualita' del servizio offerto ai clienti e che, per la loro portata e natura, non possono essere
    considerati tali da pregiudicare il rispetto del dovere di agire nel migliore interesse dei clienti. Tali benefici non monetari
    di entita' minima devono essere chiaramente comunicati ai clienti.»
    [DLGS:1998:58 art. 24-bis] «non sono accettati e trattenuti onorari, commissioni o altri benefici monetari o non monetari pagati o
    forniti da terzi o da una persona che agisce per conto di terzi, ad eccezione dei benefici non monetari di entita' minima»
    [DLGS:1998:58 art. 24-bis] «Tali benefici non monetari di entita' minima sono chiaramente comunicati ai clienti.» -/
def Benefit.mayBeKept (b : Benefit) : Service → Option Bool
  | .portfolioManagement | .independentAdvice => if b.kept then b.excepted else some true
  | .otherAdvice | .other => none

/-- No size and no disclosure makes a kept payment in money lawful in these two services. -/
theorem money_never_kept (b : Benefit) (k : b.kept = true) (m : b.monetary = true) :
    b.mayBeKept .portfolioManagement = some false ∧ b.mayBeKept .independentAdvice = some false := by
  simp [Benefit.mayBeKept, Benefit.excepted, k, m]

/-- Whether an agreement with the client that lets the firm keep a forbidden benefit is void. Art. 24 voids agreements against its rules;
    art. 24-bis forbids the same and does not say what becomes of an agreement: `none` (for contracts against mandatory rules in general see
    `Civil/Contract.lean`). -/
def forbiddenBenefitClauseVoid : Service → Option Bool
  | .portfolioManagement => PortfolioClause.keepsThirdPartyBenefits.void
  | _ => none

/-! ## Investment advice -/

/-- What the client is told before advice is given.
    [DLGS:1998:58 art. 24-bis] «il cliente e' informato, in tempo utile prima della prestazione del servizio, anche di quanto segue: a) se
    la consulenza e' fornita su base indipendente o meno; b) se la consulenza e' basata su un'analisi del mercato ampia o piu' ristretta
    delle varie tipologie di strumenti finanziari, e in particolare se la gamma e' limitata agli strumenti finanziari emessi o forniti
    da entita' che hanno con il prestatore del servizio stretti legami»
    [DLGS:1998:58 art. 24-bis] «c) se verra' fornita ai clienti la valutazione periodica dell'adeguatezza degli strumenti finanziari
    raccomandati» -/
structure AdviceNotice where
  whetherIndependent : Bool
  /-- Broad or narrow analysis, and whether the range is limited to issuers tied to the firm. -/
  breadthOfAnalysis : Bool
  /-- Also when no periodic assessment will be given. -/
  whetherPeriodicAssessment : Bool
  beforeTheService : Bool
  /-- *In tempo utile*: the article gives no number of days. -/
  inGoodTime : Finding
  deriving DecidableEq, Repr

def AdviceNotice.complies (n : AdviceNotice) : Option Bool :=
  if n.whetherIndependent && n.breadthOfAnalysis && n.whetherPeriodicAssessment && n.beforeTheService then
    n.inGoodTime.decide true false
  else some false

/-- The duty to inform does not depend on what the advice is: a firm that gives no periodic assessment must say that too. -/
theorem silence_on_assessment_is_a_breach (n : AdviceNotice) (h : n.whetherPeriodicAssessment = false) :
    n.complies = some false := by
  simp [AdviceNotice.complies, h]

/-- *Stretti legami*, by a holding of votes or capital in basis points, by control, or by a lasting tie of all to one controller.
    [DLGS:1998:58 art. 1] «il 20 per cento o piu' dei diritti di voto o del capitale di un'impresa»
    [DLGS:1998:58 art. 1] «da un legame duraturo tra due o tutte le suddette persone e uno stesso soggetto che sia una relazione di
    controllo» -/
def closeLinks (votes capital : BasisPoints) (control lastingTieToOneController : Bool) : Bool :=
  decide (2000 ≤ votes) || decide (2000 ≤ capital) || control || lastingTieToOneController

/-- Whether the range behind advice that is called independent is wide enough. `limitedToTiedIssuers`: it holds only instruments of the
    adviser, of entities with close links to it, or of others so closely tied by law or business that independence is at risk.
    [DLGS:1998:58 art. 24-bis] «e' valutata una congrua gamma di strumenti finanziari disponibili sul mercato, che siano
    sufficientemente diversificati in termini di tipologia ed emittenti o fornitori di prodotti in modo da garantire che gli obiettivi
    di investimento del cliente siano opportunamente soddisfatti e non siano limitati agli strumenti finanziari emessi o forniti: i)
    dal prestatore del servizio o da entita' che hanno con esso stretti legami» -/
def independentRangeSuffices (adequateAndDiversified : Finding) (limitedToTiedIssuers : Bool) : Option Bool :=
  if limitedToTiedIssuers then some false else adequateAndDiversified.decide true false

/-! ## Products of banks and insurers -/

inductive Product where
  | financialInstrument
  | structuredDeposit
  /-- Financial product issued by a bank that is no financial instrument. -/
  | otherBankProduct
  | insuranceInvestmentProduct
  deriving DecidableEq, Repr

inductive Rule where
  | art21
  | art23
  | art24
  | art24bis
  deriving DecidableEq, Repr

/-- Whether an article of this act governs the offer of a product and advice on it. For a structured deposit the information on the
    deposit guarantee is due as well. For financial instruments the answer supposes that the service is the one the article is about.
    [DLGS:1998:58 art. 25-bis] «Gli articoli 21, 23 e 24-bis si applicano all'offerta e alla consulenza aventi ad oggetto depositi
    strutturati e prodotti finanziari, diversi dagli strumenti finanziari, emessi da banche. Rimane fermo quanto stabilito ai sensi
    dell'articolo 3 del decreto legislativo 15 febbraio 2016, n. 30.»
    [DLGS:1998:58 art. 25-ter] «La distribuzione dei prodotti d'investimento assicurativi e' disciplinata dalle disposizioni di cui al
    Titolo IX del decreto legislativo 7 settembre 2005, n. 209, e dalla normativa europea direttamente applicabile.»
    Reading adopted: these rules take the place of artt. 21 to 24-bis, which art. 25-ter does not recall as art. 25-bis does for banks; the
    other reading is that they stand beside them, since the article does not say that the others are excluded. -/
def Rule.governs (r : Rule) : Product → Bool
  | .financialInstrument => true
  | .structuredDeposit | .otherBankProduct => r != .art24
  | .insuranceInvestmentProduct => false

/-- Written form, the ban on prices by usage and the duties before advice reach the products of banks, but not those of insurers; the
    nullities and the ban on benefits of art. 24 reach neither. -/
theorem bank_and_insurance_products (r : Rule) : (r.governs .structuredDeposit = true ↔ r ≠ .art24) ∧
    r.governs .insuranceInvestmentProduct = false := by
  cases r <;> decide

/-! ## Bonds of low denomination -/

/-- Bonds for which the banking act sets a least denomination. -/
inductive Bond where
  | subordinated
  /-- *Strumenti di debito chirografario di secondo livello* (art. 12-bis of the banking act). -/
  | secondTierUnsecured
  deriving DecidableEq, Repr

/-- [DLGS:1993:385 art. 12-ter] «Il valore nominale unitario delle obbligazioni subordinate e degli altri titoli di debito subordinato
    emessi da una banca e' pari ad almeno euro 200.000. 2. Il valore nominale unitario degli strumenti di debito chirografario di
    secondo livello di cui all'articolo 12-bis emessi da una banca e' pari ad almeno euro 150.000.» -/
def Bond.leastDenomination : Bond → NatCents
  | .subordinated => euros 200000
  | .secondTierUnsecured => euros 150000

structure BondContract where
  /-- Signed by a retail client and about an investment service on the bond. -/
  retailClient : Bool
  /-- One of the issuers of paragraphs 1 and 2: Italian banks and their groups, certain *Sim*, banks and investment firms of the Union and
      companies of their groups, and issuers of third countries that would be such in Italy. -/
  issuerNamed : Bool
  bond : Bond
  denomination : NatCents
  issued : Date
  deriving DecidableEq, Repr

/-- Whether art. 25-quater voids the contract.
    [DLGS:1998:58 art. 25-quater] «Sono nulli i contratti sottoscritti dai clienti al dettaglio relativi alla prestazione dei servizi di
    investimento che hanno per oggetto strumenti di cui all'articolo 12-ter del Testo Unico bancario»
    [DLGS:1998:58 art. 25-quater] «quando gli strumenti hanno un valore nominale unitario inferiore a quello stabilito dal medesimo
    articolo 12-ter del Testo Unico bancario e sono stati emessi dopo la data di entrata in vigore di quest'ultimo»
    [DLGS:1998:58 art. 25-quater] «si applica anche con riguardo ai contratti sottoscritti dai clienti al dettaglio» «emessi da soggetti
    aventi sede legale in un Paese terzo»
    Art. 12-ter is in force since 1 December 2021: [DLGS:1993:385 art. 12-ter] «si applica solo alle obbligazioni e agli strumenti di debito
    emessi dopo la data di entrata in vigore». -/
def BondContract.void (c : BondContract) : Bool :=
  c.retailClient && c.issuerNamed && decide (c.denomination < c.bond.leastDenomination) && decide ((⟨2021, 12, 1⟩ : Date) < c.issued)

/-- A higher denomination never makes a contract void, and the least one itself is enough. -/
theorem denomination_monotone (c : BondContract) (d : NatCents) (h : c.denomination ≤ d) (v : c.void = false) :
    ({ c with denomination := d }).void = false ∧ ({ c with denomination := c.bond.leastDenomination }).void = false := by
  refine ⟨?_, by simp [BondContract.void]⟩
  cases hn : ({ c with denomination := d } : BondContract).void with
  | false => rfl
  | true =>
    simp only [BondContract.void, Bool.and_eq_true, decide_eq_true_eq] at hn
    have : c.void = true := by
      simp only [BondContract.void, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hn.1.1, Nat.lt_of_le_of_lt h hn.1.2⟩, hn.2⟩
    rw [v] at this
    cases this

/-! ## Who may invoke a nullity -/

inductive Ground where
  | formOrPriceByUsage            -- art. 23(1, 2)
  | titleTransferCollateral       -- art. 23(4-bis)
  | contraryToPortfolioRules      -- art. 24(2)
  | lowDenominationBond           -- art. 25-quater
  deriving DecidableEq, Repr

inductive Invoker where
  | client
  | firm
  /-- Somebody else with an interest. -/
  | thirdPerson
  | court
  deriving DecidableEq, Repr

/-- Who may rely on the nullity; a third person or the firm only with an interest in it.
    `none`: artt. 23 and 24 reserve it to the client and do not say whether the court may raise it, which
    art. 25-quater says expressly.
    [DLGS:1998:58 art. 23] «Nei casi previsti dai commi 1 e 2 la nullita' puo' essere fatta valere solo dal cliente.»
    [DLGS:1998:58 art. 25-quater] «La nullita' prevista dal presente articolo puo' essere fatta valere solo dal cliente e puo' essere
    rilevata d'ufficio dal giudice.»
    Paragraph 4-bis of art. 23 is in none of these reservations. Reading adopted: the general rule then holds,
    [RD:1942:262 art. 1421] «Salvo diverse disposizioni di legge, la nullita' puo' essere fatta valere da chiunque vi ha interesse e puo'
    essere rilevata d'ufficio dal giudice.»
    The other reading is that this nullity too is for the client alone, because the paragraph forbids such collateral with retail clients
    only. The words favour the first: the general rule yields to a different provision of law, and paragraph 4-bis has none. -/
def mayInvoke : Ground → Invoker → Option Bool
  | .titleTransferCollateral, _ => some true
  | _, .client => some true
  | _, .firm | _, .thirdPerson => some false
  | .lowDenominationBond, .court => some true
  | _, .court => none

/-- FINDING: of these four nullities, the one on collateral by transfer of title, which exists for retail clients only, is the only one that
    no provision reserves to the client: paragraph 3 of art. 23 refers to paragraphs 1 and 2 alone. In the reading adopted for `mayInvoke`
    the firm itself may then invoke it. -/
theorem firm_may_invoke_iff (g : Ground) : mayInvoke g .firm = some true ↔ g = .titleTransferCollateral := by
  cases g <;> decide

/-! ## Where a firm may trade, and banks in other member states -/

inductive Market where
  /-- Regulated market, multilateral or organized trading facility in Italy or another member state. -/
  | unionVenue
  | recognizedThirdCountryMarket
  | otherThirdCountryMarket
  deriving DecidableEq, Repr

/-- Whether a firm may operate on a market; `none`: it is no *Sim* or Italian bank authorized to deal on own account or to execute orders,
    and the article does not speak of it. Reading adopted: a market outside the Union that the Consob has not recognized is outside the
    permission, hence not allowed. The other reading is that the article only permits and leaves such a market open, as it spells out no
    ban; but art. 190 fines those who do not observe art. 25, which supposes that it can be broken.
    [DLGS:1998:58 art. 25] «possono operare nelle sedi di negoziazione italiane o di un altro Stato membro dell'Unione europea e nei
    mercati extra-UE riconosciuti dalla Consob ai sensi dell'articolo 70» -/
def mayTradeOn (simOrItalianBank dealingOrExecutionAuthorized : Bool) (m : Market) : Option Bool :=
  if simOrItalianBank && dealingOrExecutionAuthorized then some (m != .otherThirdCountryMarket) else none

inductive Presence where
  | none
  | branch
  | tiedAgentsInHostState
  | tiedAgentsInItaly
  deriving DecidableEq, Repr

/-- Whether an Italian bank may serve clients in another member state in this way. `established`: under the right of establishment, else
    under the freedom to provide services. `agentsForbidden`: the Bank of Italy has forbidden the use of tied agents. That the procedure
    set by the Bank of Italy under paragraph 4 has been followed is presupposed.
    [DLGS:1998:58 art. 29] «nell'esercizio del diritto di stabilimento, mediante succursali o agenti collegati stabiliti nel territorio
    dello Stato membro ospitante»
    [DLGS:1998:58 art. 29] «La Banca d'Italia puo' vietare, sentita la Consob, l'impiego di agenti collegati per motivi attinenti
    all'adeguatezza delle strutture organizzative o della situazione finanziaria, economica o patrimoniale della banca.»
    [DLGS:1998:58 art. 29] «in regime di libera prestazione di servizi, anche mediante l'impiego di agenti collegati stabiliti nel
    territorio della Repubblica»
    `none`: agents in Italy after such a ban. The ban speaks of tied agents without distinction, which would reach them; but it stands in
    paragraph 1, on establishment through agents in the host state, and paragraph 2 on the agents in Italy does not repeat it. -/
def bankMayServeAbroad (established agentsForbidden : Bool) : Presence → Option Bool
  | .branch => some established
  | .tiedAgentsInHostState => some (established && !agentsForbidden)
  | .none => some (!established)
  | .tiedAgentsInItaly => if established then some false else if agentsForbidden then Option.none else some true

/-- The text leaves only one case open: services from Italy through agents in Italy after the use of agents was forbidden. -/
theorem open_only_for_agents_in_italy (e f : Bool) (p : Presence) :
    bankMayServeAbroad e f p = none ↔ e = false ∧ f = true ∧ p = .tiedAgentsInItaly := by
  cases e <;> cases f <;> cases p <;> decide

/-! ## Protection outside the contract -/

/-- Whether a consumers' association may act for the collective interests of investors.
    [DLGS:1998:58 art. 32-bis] «Le associazioni dei consumatori inserite nell'elenco di cui all'articolo 137 del decreto legislativo 6
    settembre 2005, n. 206, sono legittimate ad agire» «nelle forme previste dagli articoli 139 e 140 del predetto decreto
    legislativo». Those two articles are repealed, so that the article names forms that the code no longer has:
    [L:2019:31 art. 5] «Gli articoli 139, 140 e 140-bis del codice del consumo, di cui al decreto legislativo 6 settembre 2005, n. 206,
    sono abrogati.» What takes their place art. 32-bis does not say. For older conduct they remain:
    [L:2019:31 art. 7] «Alle condotte illecite poste in essere precedentemente continuano ad applicarsi le disposizioni vigenti prima». -/
def associationMayAct (onTheList : Bool) : Bool := onTheList

inductive Investor where
  | retail
  | privateProfessional
  | publicProfessional
  deriving DecidableEq, Repr

/-- Whether the settlement of disputes out of court must be open to an investor on a day (from 24 January 2020 on, when the wording of
    art. 32-ter used here came into force).
    [DLGS:1998:58 art. 32-ter] «aderiscono a sistemi di risoluzione stragiudiziale delle controversie con gli investitori diversi dai
    clienti professionali di cui all'articolo 6, commi 2-quinquies e 2-sexies»
    Paragraph 2-sexies is about public clients: [DLGS:1998:58 art. 6] «i clienti professionali pubblici». Paragraph 2-quinquies is repealed,
    [DLGS:1998:58 art. 6] «COMMA ABROGATO DAL D.LGS. 27 MARZO 2026, N. 47», and private professional clients are now in paragraph 2-quater,
    letter d-bis, which art. 32-ter does not name: `none` from 29 April 2026, when the repeal came into force.
    Until 28 April 2026: `some false`. The words of the paragraph are no longer in the text at hand, but three texts tell whom it was about. Art. 32-ter
    itself says that they are professional clients. Paragraph 2-sexies, named beside it, has the public ones. And the decree that repealed it put the
    letter on the private ones in its place in the same phrase of arts. 28, 29-ter and 30: there the words «2-quinquies» became those of the letter,
    [DLGS:2026:47 art. 2] «il comma 2-quinquies e' abrogato», «d-bis) i clienti professionali privati», «dd) all'articolo 30: 1) al comma 2: 1.1) alla
    lettera a), le parole: […] sono sostituite dalle seguenti: […] 2-quater, lettera d-bis)», so that art. 30 now reads
    [DLGS:1998:58 art. 30] «clienti professionali, come individuati ai sensi dell'articolo 6, commi 2-quater, lettera d-bis) e 2-sexies».
    Art. 32-ter was not adapted.
    The decree puts off the changes to titles II and III of part II, and to the definitions that go with them, by nine months: [DLGS:2026:47 art. 11] «si
    applicano a partire da nove mesi successivi all'entrata in vigore del presente decreto». Art. 6 is in title I. If its paragraph 2-quinquies were counted
    among those definitions, the old answer would go on until then; `none` leaves that open too. -/
def settlementOpenTo (day : Date) : Investor → Option Bool
  | .retail => some true
  | .publicProfessional => some false
  | .privateProfessional => if day < ⟨2026, 4, 29⟩ then some false else none

/-- FINDING: since the repeal, art. 32-ter excludes private professional clients by a reference to a paragraph without content; they are the
    only investors for whom the text gives no answer. -/
theorem dead_reference_leaves_one_open (day : Date) (i : Investor) :
    settlementOpenTo day i = none ↔ i = .privateProfessional ∧ ¬ day < ⟨2026, 4, 29⟩ := by
  cases i <;> simp [settlementOpenTo]

/-- The last day on which the reference had a content, and the first without. -/
theorem private_professionals_before_and_after :
    settlementOpenTo ⟨2026, 4, 28⟩ .privateProfessional = some false ∧
    settlementOpenTo ⟨2026, 4, 29⟩ .privateProfessional = none := by decide

/-- Whether a firm must have joined such a system. `namedByConsob`: it is under the supervision of the Consob and its regulation names it.
    [DLGS:1998:58 art. 32-ter] «I soggetti nei cui confronti la Consob esercita la propria attivita' di vigilanza, da individuarsi con il
    regolamento di cui al comma 2, nonche' i consulenti finanziari autonomi e le societa' di consulenza finanziaria» -/
def mustJoinSettlement (namedByConsob independentAdviser adviceCompany : Bool) : Bool :=
  namedByConsob || independentAdviser || adviceCompany

/-- Whether an investor is spared the administrative fee for starting the procedure on a day. `fundSuffices`: the fund still has money.
    The fund is for the same investors, by the same dead reference (`settlementOpenTo`); without money in it the users bear the cost.
    [DLGS:1998:58 art. 32-ter.1] «diversi dai clienti professionali di cui all'articolo 6, commi 2-quinquies e 2-sexies», «nei limiti delle disponibilita' del Fondo medesimo, la gratuita' dell'accesso alla procedura di
    risoluzione stragiudiziale delle controversie di cui all'articolo 32-ter del presente decreto, mediante esonero dal versamento
    della relativa quota concernente le spese amministrative per l'avvio della procedura» -/
def feeWaived (day : Date) (i : Investor) (fundSuffices : Bool) : Option Bool :=
  if fundSuffices then settlementOpenTo day i else some false

/-- Whether an authorization for investment services may be issued, as far as the compensation scheme goes. Branches of foreign firms are
    not meant: for them see art. 60, [DLGS:1998:58 art. 60] «Salvo che aderiscano a un sistema di indennizzo estero equivalente».
    [DLGS:1998:58 art. 59] «e' subordinato all'adesione a un sistema di indennizzo a tutela degli investitori riconosciuto dal Ministro
    dell'economia e delle finanze» -/
def schemeAllowsAuthorization (joined schemeRecognized : Bool) : Bool := joined && schemeRecognized

/-- Claim that stays with the investor, and claim that passes to the scheme that paid.
    [DLGS:1998:58 art. 59] «I sistemi di indennizzo sono surrogati nei diritti degli investitori fino alla concorrenza dei pagamenti
    effettuati a loro favore.» -/
def afterCompensation (claim paid : NatCents) : NatCents × NatCents := (claim - paid, min claim paid)

theorem compensation_conserves (claim paid : NatCents) :
    (afterCompensation claim paid).1 + (afterCompensation claim paid).2 = claim := by
  simp only [afterCompensation, NatCents] at *
  omega

end ItalianLaw.Business.InvestmentContracts
