import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Civil.Security

/-!
# Financial collateral

Pledge, transfer of ownership as security, repurchase agreements over cash, financial instruments and bank loans: when the special decree
applies, towards whom the security has effect, how the creditor enforces it, uses the assets and gives back the surplus, netting on
default, review of the valuation, effects of insolvency, governing law. Legislative decree 21 May 2004, n. 170.

    COVERS DLGS:2004:170 1-11
    LEFT OUT DLGS:2004:170 1: the lists of the directives that say who is a bank, a firm or a fund, and the definitions of letters n, s and t; the kind of party is an input
    LEFT OUT DLGS:2004:170 11: amendments of other acts; only the time from which art. 3 applies is used
    LEFT OUT DL:2008:155 3: the state guarantee of paragraph 2 is missing
    LEFT OUT DLGS:2015:180 65: contracts of other companies of the group (paragraph 2), the letters b and c of paragraph 3, and measures of other States
    LEFT OUT DLGS:2019:14 294: cited only for its reading of references to the old law; the rest is on administrative liquidation
    LEFT OUT DLGS:2019:14 389: articles in force earlier than the code, and guarantees for buyers of buildings
    LEFT OUT DLGS:2019:14 166: the clawback itself is in Business/Insolvency.lean

For the clause by which the creditor keeps the pledged assets, `Security.FinancialPledge.forfeitureStands` gives the answer for a pledge
between parties of the usual kinds; `appropriate_like_security` below shows that the two modules agree. Outside the decree the
general rules of `Civil/Security.lean` hold, with the ban of art. 2744. The bank's advance on a pledge of securities (artt. 1846–1851 of
the Civil Code) is in `Business/BankOperations.lean`: for a client who is a natural person those rules apply, not these.

A transfer of ownership as security with a retail client in an investment or accessory service is void (art. 23(4-bis) of D.Lgs. 58/1998,
`InvestmentContracts.collateralVoid`), also where this decree would admit the parties. While a bank is in resolution the Bank of Italy can for
a short time suspend payments, enforcement and termination (artt. 66 to 68 of D.Lgs. 180/2015); this is not modelled.

The decree still names the bankruptcy law of 1942 (R.D. 267/1942); `Business/Insolvency.lean` has the code that came after it, and
`insolvencyLaw` says which of the two governs a procedure. The word *fallimento* now stands for judicial liquidation (art. 349 of the code).
Which article of the code takes the place of artt. 66, 67 and 76 of the old law no provision of the code says in general: its art. 294(2)
turns such references into references to the code only in special laws on administrative liquidation. The amendments that D.Lgs. 48/2011
made to this decree apply from 30 June 2011.
A definition that returns `Option Bool` for a step says `some true` when it complies, `some false` when it breaks the article, `none`
when the text leaves it open.
-/

namespace ItalianLaw.Civil.FinancialCollateral

open ItalianLaw.Core

/-! ## When the decree applies -/

/-- Kinds of party of art. 1(1)(d). -/
inductive Party where
  /-- 1) Public authorities, except firms with a public guarantee. -/
  | publicAuthority
  /-- 2) Central banks, the European Central Bank, the Bank for International Settlements, multilateral development banks, the
      International Monetary Fund, the European Investment Bank. -/
  | centralBank
  /-- 3) Banks, investment firms, financial institutions, insurers, funds and their managers under prudential supervision. -/
  | supervised
  /-- 4) Central counterparties, settlement agents, clearing houses. -/
  | clearing
  /-- 5) Persons other than natural persons, firms and associations without legal personality included. -/
  | notNatural
  | naturalPerson
  deriving DecidableEq, Repr

def Party.isInstitution : Party → Bool
  | .publicAuthority | .centralBank | .supervised | .clearing => true
  | _ => false

/-- Whether the decree is open to these two parties.
    [DLGS:2004:170 art. 1] «allorche' le parti contraenti rientrino in una delle seguenti categorie»
    [DLGS:2004:170 art. 1] «persone diverse dalle persone fisiche, incluse imprese e associazioni prive di personalita' giuridica, purche' la
    controparte sia un ente definito ai numeri da 1) a 4)» -/
def partiesAdmitted (a b : Party) : Bool :=
  (a.isInstitution && b != .naturalPerson) || (b.isInstitution && a != .naturalPerson)

/-- No agreement with a natural person is financial collateral, whoever the other party is. -/
theorem never_with_natural_person (p : Party) :
    partiesAdmitted p .naturalPerson = false ∧ partiesAdmitted .naturalPerson p = false := by cases p <;> decide

/-- Two companies outside the financial sector cannot use the decree between themselves. -/
theorem not_between_companies : partiesAdmitted .notNatural .notNatural = false := by decide

/-- What is given as security. -/
inductive Asset where
  /-- Money credited to an account, or similar claims to repayment. -/
  | cash
  | instruments
  /-- Money claim from a loan granted by a bank; `consumerDebtor`: the borrower is a consumer. -/
  | bankLoan (consumerDebtor : Bool)
  /-- Other asset; `centralBankOperation`: accepted for operations of the European System of Central Banks or of designated settlement
      systems. -/
  | other (centralBankOperation : Bool)
  deriving DecidableEq, Repr

/-- Whether the asset can be financial collateral. The exclusion of loans to consumers does not hold when a central bank or a like body
    gives or takes the security.
    [DLGS:2004:170 art. 1] «il contante, gli strumenti finanziari, i crediti e con riferimento alle operazioni connesse con le funzioni del
    sistema delle banche centrali europee e dei sistemi di cui all'articolo 1, comma 1, lettera r), del decreto legislativo 12 aprile 2001, n.
    210, le altre attivita' accettate a garanzia di tali operazioni»
    [DLGS:2004:170 art. 1] «denaro accreditato su un conto od analoghi crediti alla restituzione di denaro»
    [DLGS:2004:170 art. 2] «non si applicano ai crediti per i quali il debitore e' un consumatore», «salvo i casi in cui il beneficiario della
    garanzia o il datore della garanzia di tali crediti sia uno degli enti di cui all'articolo 1, comma 1, lettera d), numero 2)» -/
def Asset.admitted (giver taker : Party) : Asset → Bool
  | .cash | .instruments => true
  | .bankLoan consumer => !consumer || giver == .centralBank || taker == .centralBank
  | .other op => op

/-- How the security is made. Repurchase agreements are transfers of ownership. -/
inductive Kind where
  | pledge
  | assignmentOfClaim
  | transferOfOwnership
  /-- Any other contract that gives security on the assets themselves:
      [DLGS:2004:170 art. 1] «qualsiasi altro contratto di garanzia reale avente ad oggetto attivita' finanziarie» -/
  | otherRealSecurity
  deriving DecidableEq, Repr

/-- Evidence of a contract or of the giving of the security.
    [DLGS:2004:170 art. 2] «l'espressione: "per iscritto" si intende riferita anche alla forma elettronica e a qualsiasi altro supporto
    durevole» -/
inductive Evidence where
  | paper
  | electronicOrDurable
  | witnessesOnly
  | none
  deriving DecidableEq, Repr

def Evidence.inWriting : Evidence → Bool
  | .paper | .electronicOrDurable => true
  | _ => false

/-- An agreement on financial collateral. -/
structure Agreement where
  kind : Kind
  giver : Party
  taker : Party
  asset : Asset
  /-- It secures obligations to pay money or to deliver financial instruments, also conditional or future, or of another debtor. -/
  financialObligation : Bool
  contractEvidence : Evidence
  /-- The assets are in the possession or under the control of the creditor or of somebody for him (art. 1(1)(q)); for bank loans a written
      act that identifies the loan has been handed to him. -/
  delivered : Bool
  deliveryEvidence : Evidence
  /-- The evidence lets the date and the assets be identified. -/
  dateAndAssetsIdentified : Bool
  deriving DecidableEq, Repr

/-- Whether the decree applies. For securities an entry on the accounts of the intermediary, for cash a note on the account concerned, for
    loans the written act handed over are enough as evidence of the giving.
    [DLGS:2004:170 art. 1] «volto a garantire l'adempimento di obbligazioni finanziarie»
    [DLGS:2004:170 art. 1] «le obbligazioni, anche condizionali ovvero future, al pagamento di una somma di denaro ovvero alla consegna di
    strumenti finanziari, anche qualora il debitore sia persona diversa dal datore della garanzia»
    [DLGS:2004:170 art. 1] «le attivita' finanziarie stesse risultino nel possesso o sotto il controllo del beneficiario della garanzia o di
    persona che agisce per conto di quest'ultimo»
    [DLGS:2004:170 art. 2] «a condizione che: a) il contratto di garanzia finanziaria sia provato per iscritto; b) la garanzia finanziaria sia
    stata prestata e tale prestazione sia provata per iscritto. La prova deve consentire l'individuazione della data di costituzione e delle
    attivita' finanziarie costituite in garanzia. A tale fine e' sufficiente la registrazione degli strumenti finanziari sui conti degli
    intermediari»
    [DLGS:2004:170 art. 2] «Per i crediti, la consegna per iscritto di un atto al beneficiario della garanzia contenente l'individuazione del
    credito e' sufficiente a provare la fornitura del credito» -/
def Agreement.covered (a : Agreement) : Bool :=
  partiesAdmitted a.giver a.taker && a.asset.admitted a.giver a.taker && a.financialObligation && a.contractEvidence.inWriting &&
    a.delivered && a.deliveryEvidence.inWriting && a.dateAndAssetsIdentified

/-- A pledge that is promised but not yet given is outside the decree, however well it is written. -/
theorem promise_is_not_enough (a : Agreement) (h : a.delivered = false) : a.covered = false := by simp [Agreement.covered, h]

/-- What the debtor of a loan can give up in advance for the use of the loan as security.
    [DLGS:2004:170 art. 2] «Fatto salvo il divieto di clausole abusive nei contratti stipulati con i consumatori previsto dalla direttiva
    93/13/CEE, e dal decreto legislativo 6 settembre 2005, n. 206, i debitori dei crediti possono rinunciare per iscritto: a) ai diritti di
    compensazione nei confronti dei creditori del credito»
    [DLGS:2004:170 art. 2] «b) ai diritti derivanti da norme sul segreto bancario che impedirebbero o limiterebbero la capacita' del creditore
    del credito di fornire informazioni sul credito o sul debitore ai fini dell'utilizzo del credito come garanzia»
    `none`: the debtor is a consumer and the clause has to be examined as an unfair one (`Business/Consumers.lean`), or the evidence is
    not in writing: that the waiver is then void the paragraph does not say. -/
def waiverStands (e : Evidence) (consumer : Bool) (unfair : Finding) : Option Bool :=
  if !e.inWriting then none else if consumer then unfair.decide false true else some true

/-! ## Effect towards the parties and others -/

/-- Towards whom the creditor relies on the security. -/
inductive Towards where
  | parties
  | thirdParties
  /-- Debtor of a loan pledged or assigned. -/
  | loanDebtor
  deriving DecidableEq, Repr

/-- Whether a security under the decree has effect. No further condition counts, even if another law sets it, except for loans: towards
    third parties and the debtor of the loan, the debtor must have been notified or have accepted. Reading adopted: this exception, which speaks
    of the claim (*credito*), is meant for loans only, as art. 1 defines that word, and not for cash on an account, which art. 1 names apart.
    Another asset admitted for operations of central banks can be a claim or not: without notice, `none` towards others. If the Bank of Italy finances against
    the security, the giving is enough towards third parties, but not towards the debtor.
    [DLGS:2004:170 art. 3] «non richiedono requisiti ulteriori rispetto a quelli indicati nell'articolo 2, anche se previsti da vigenti
    disposizioni di legge»
    [DLGS:2004:170 art. 3] «e' efficace fra le parti del contratto di garanzia finanziaria.Salvo quanto previsto dal comma seguente, ai fini
    dell'opponibilita' ai terzi e al debitore ceduto o debitore del credito dato in pegno restano fermi i requisiti di notificazione al
    debitore o di accettazione da parte del debitore previsti dal codice civile.»
    [DLGS:2004:170 art. 3] «Qualora, al fine di soddisfare anche in modo indiretto esigenze di liquidita', la Banca d'Italia effettui
    operazioni di finanziamento o di altra natura che siano garantite mediante pegno o cessione di credito, la garanzia ha effetto nei
    confronti dei terzi dal momento della sua prestazione, ai sensi degli articoli 1, comma 1 lettera q), e 2, comma 1, lettera b), e in deroga
    agli articoli 1265, 2800 e 2914 n. 2), del codice civile.»
    [DLGS:2004:170 art. 3] «Agli altri effetti di legge, ai fini dell'opponibilita' della garanzia al debitore ceduto o al debitore del credito
    dato in pegno restano fermi i requisiti di notificazione o di accettazione previsti dal codice civile.»
    `none`: the decree does not apply, or the security was made before it was in force:
    [DLGS:2004:170 art. 11] «Le disposizioni di cui all'articolo 3 si applicano solo alle garanzie costituite successivamente alla data di
    entrata in vigore del presente decreto legislativo.» Contracts with the Bank of Italy up to the end of 2011: `oldBankOfItalyRule`. -/
def Agreement.effective (a : Agreement) (madeUnderDecree bankOfItalyLiquidity notifiedOrAccepted : Bool) (t : Towards) :
    Option Bool :=
  if !a.covered || !madeUnderDecree then none
  else match a.asset, t with
    | .bankLoan _, .thirdParties => some (bankOfItalyLiquidity || notifiedOrAccepted)
    | .bankLoan _, .loanDebtor => some notifiedOrAccepted
    | .other _, .thirdParties => if bankOfItalyLiquidity || notifiedOrAccepted then some true else none
    | .other _, .loanDebtor => if notifiedOrAccepted then some true else none
    | _, _ => some true

/-- For securities and cash nothing more than the giving is needed, towards anybody. -/
theorem nothing_more_for_securities (a : Agreement) (c : a.covered = true) (i : a.asset = .instruments ∨ a.asset = .cash)
    (b n : Bool) (t : Towards) : a.effective true b n t = some true := by
  rcases i with i | i <;> cases t <;> simp [Agreement.effective, c, i]

/-- Whether contracts with the Bank of Italy fell under the wider rule of 2008, by which the signature was enough also towards the debtor.
    [DL:2008:155 art. 3] «la garanzia si intende prestata, con effetto nei confronti del debitore e dei terzi aventi causa, all'atto della
    sottoscrizione del contratto di garanzia finanziaria, in deroga agli articoli 1264, 1265 e 2800 del codice civile»
    [DL:2008:155 art. 3] «si applica ai contratti di garanzia finanziaria a favore della Banca d'Italia stipulati entro la data del 31 dicembre
    2011»
    [DL:2008:155 art. 6] «entra in vigore il giorno stesso della sua pubblicazione», which was 9 October 2008. Whether older contracts are
    covered the paragraph does not say: `none`. -/
def oldBankOfItalyRule (signed : Date) : Option Bool :=
  if ⟨2011, 12, 31⟩ < signed then some false else if signed < ⟨2008, 10, 9⟩ then none else some true

/-- Whether the debtor of the loan can set off his own claims against the giver of the security, when the Bank of Italy is the creditor of
    paragraph 1-ter; for others the general rules on set-off hold: `none`.
    [DLGS:2004:170 art. 3] «In deroga agli articoli 1248 e 2805 del codice civile, il debitore ceduto o il debitore del credito dato in pegno
    non possono opporre in compensazione alla Banca d'Italia eventuali crediti vantati nei confronti del soggetto rispettivamente cedente o
    datore di pegno, indipendentemente dal fatto che tali crediti siano sorti, acquisiti o divenuti esigibili prima della prestazione» -/
def debtorSetsOff (bankOfItalyLiquidity : Bool) : Option Bool := if bankOfItalyLiquidity then some false else none

/-- Whether loans secured by a mortgage need a note in the land registry; `none`: not decided here.
    [DLGS:2004:170 art. 3] «Quando le garanzie indicate nel comma 1-ter sono costituite da crediti ipotecari, non e' richiesta l'annotazione
    prevista dall'articolo 2843 del codice civile.» -/
def registryNoteNeeded (bankOfItalyLiquidity : Bool) : Option Bool := if bankOfItalyLiquidity then some false else none

/-! ## Enforcement of the pledge -/

/-- Whether an event gives the right to enforce the security or to set close-out netting in motion. `onlyCrisisMeasure`: all that has happened
    is a measure of crisis prevention or management against the bank or investment firm that is party to the contract, or an event directly
    connected with it; then it does not count, whatever the contract says, unless obligations are gravely unperformed (`breach`). A suspension
    ordered by the Bank of Italy is no breach.
    [DLGS:2015:180 art. 65] «non costituisce, relativamente ai contratti stipulati dall'ente sottoposto alle misure, un evento determinante
    l'escussione della garanzia ai fini del decreto legislativo 21 maggio 2004, n. 170», «se gli obblighi previsti dal contratto, compresi
    quelli di pagamento, di consegna nonche' di prestazione della garanzia, non sono stati oggetto di inadempimento ai sensi dell'articolo 1455
    del codice civile»
    [DLGS:2015:180 art. 65] «Fintantoche' gli obblighi previsti dal contratto, compresi quelli di pagamento e di consegna, nonche' di prestazione
    della garanzia, non sono stati oggetto di inadempimento», «non da' di per se' titolo a: a) esercitare un diritto di recesso, sospensione,
    modifica, compensazione o attivare una clausola di close-out»
    [DLGS:2015:180 art. 65] «non costituiscono inadempimento di un obbligo contrattuale ne' stato di insolvenza» -/
def isEnforcementEvent (agreedOrByLaw onlyCrisisMeasure : Bool) (breach : Finding) : Option Bool :=
  if !agreedOrByLaw then some false else if onlyCrisisMeasure then breach.decide true false else some true

/-- A clause that makes the resolution of a bank a case of default gives no right to its pledge as long as the bank performs. -/
theorem resolution_alone_is_no_default : isEnforcementEvent true true .denied = some false := rfl

/-- How the creditor satisfies himself. -/
inductive Way where
  | sale
  | appropriation
  /-- Use of cash to extinguish the debt. -/
  | useOfCash
  deriving DecidableEq, Repr

structure Enforcement where
  way : Way
  /-- Default, or a like event agreed by the parties, that by contract or law gives the right to enforce (`isEnforcementEvent`). -/
  enforcementEvent : Bool
  /-- The formalities set by the contract are observed. -/
  contractFormalities : Bool
  /-- The contract provides for the appropriation, and for the criteria of valuation. -/
  appropriationAgreed : Bool
  valuationCriteria : Bool
  deriving DecidableEq, Repr

/-- Whether the creditor may proceed in this way. That a procedure of insolvency or recovery has been opened is no obstacle.
    [DLGS:2004:170 art. 1] «l'inadempimento o qualsiasi altro evento analogo convenuto fra le parti il cui verificarsi da' diritto al
    beneficiario della garanzia, in base al contratto o per effetto di legge, di procedere all'escussione della garanzia finanziaria»
    [DLGS:2004:170 art. 4] «Al verificarsi di un evento determinante l'escussione della garanzia, il creditore pignoratizio ha facolta', anche in
    caso di apertura di una procedura di risanamento o di liquidazione, di procedere osservando le formalita' previste nel contratto: a) alla
    vendita delle attivita' finanziarie oggetto del pegno, trattenendo il corrispettivo a soddisfacimento del proprio credito, fino a
    concorrenza del valore dell'obbligazione finanziaria garantita; b) all'appropriazione delle attivita' finanziarie oggetto del pegno,
    diverse dal contante, fino a concorrenza del valore dell'obbligazione finanziaria garantita, a condizione che tale facolta' sia prevista
    nel contratto di garanzia finanziaria e che lo stesso ne preveda i criteri di valutazione; c) all'utilizzo del contante oggetto della
    garanzia per estinguere l'obbligazione finanziaria garantita.» -/
def Enforcement.allowed (a : Agreement) (e : Enforcement) : Option Bool :=
  if !a.covered || a.kind != .pledge then none
  else some (e.enforcementEvent && e.contractFormalities && match e.way with
    | .sale => true
    | .appropriation => a.asset != .cash && e.appropriationAgreed && e.valuationCriteria
    | .useOfCash => a.asset == .cash)

/-- The kinds of party of `Security.FinancialPledge`. -/
def Party.toSecurity : Party → Security.CollateralParty
  | .naturalPerson => .naturalPerson
  | .notNatural => .notNatural
  | _ => .institution

/-- The two modules admit the same parties. -/
theorem partiesAdmitted_like_security (g t : Party) :
    partiesAdmitted g t = (Security.FinancialPledge.covered ⟨g.toSecurity, t.toSecurity, true, true, false, false, true, true⟩) := by
  cases g <;> cases t <;> decide

/-- For a pledge of securities under the decree, once the event has come and the formalities are observed, the creditor may keep them exactly
    when `Security.FinancialPledge.forfeitureStands` says so. -/
theorem appropriate_like_security (a : Agreement) (c : a.covered = true) (k : a.kind = .pledge) (i : a.asset = .instruments)
    (agreed criteria : Bool) :
    Enforcement.allowed a ⟨.appropriation, true, true, agreed, criteria⟩ =
      Security.FinancialPledge.forfeitureStands
        ⟨a.giver.toSecurity, a.taker.toSecurity, true, true, false, false, agreed, criteria⟩ := by
  have p : partiesAdmitted a.giver a.taker = true := by
    simp only [Agreement.covered, Bool.and_eq_true] at c
    exact c.1.1.1.1.1.1
  have h := partiesAdmitted_like_security a.giver a.taker
  rw [p] at h
  have q : Security.FinancialPledge.covered ⟨a.giver.toSecurity, a.taker.toSecurity, true, true, false, false, agreed, criteria⟩ = true :=
    h.symm
  simp [Enforcement.allowed, Security.FinancialPledge.forfeitureStands, c, k, i, q, show (Asset.instruments != Asset.cash) = true from rfl]

/-- What goes back to the giver of the pledge.
    [DLGS:2004:170 art. 4] «restituisce contestualmente l'eccedenza» -/
def surplus (realized secured : NatCents) : NatCents := realized - secured

/-- What the creditor does after enforcement. -/
structure AfterEnforcement where
  /-- Told at once, in writing (also electronic), to the giver or to the organs of the procedure. -/
  toldAtOnce : Bool
  form : Evidence
  statesWayAndAmount : Bool
  realized : NatCents
  secured : NatCents
  /-- Given back together with the notice. -/
  givenBackWithNotice : NatCents
  deriving DecidableEq, Repr

/-- [DLGS:2004:170 art. 4] «il creditore pignoratizio informa immediatamente per iscritto il datore della garanzia stessa o, se del caso, gli
    organi della procedura di risanamento o di liquidazione in merito alle modalita' di escussione adottate e all'importo ricavato» -/
def AfterEnforcement.complies (s : AfterEnforcement) : Bool :=
  s.toldAtOnce && s.form.inWriting && s.statesWayAndAmount && decide (surplus s.realized s.secured ≤ s.givenBackWithNotice)

/-- The creditor ends with no more than the debt. -/
theorem creditor_keeps_at_most_the_debt (s : AfterEnforcement) (h : s.complies = true) :
    s.realized - s.givenBackWithNotice ≤ s.secured := by
  simp only [AfterEnforcement.complies, surplus, Bool.and_eq_true] at h
  have h := of_decide_eq_true h.2
  dsimp only [NatCents] at *
  omega

/-! ## Use of the assets by the creditor -/

/-- Whether the creditor may dispose of the pledged assets as his own, also by selling them, without an event of enforcement; `none`: outside the decree.
    [DLGS:2004:170 art. 5] «puo' disporre, anche mediante alienazione, delle attivita' finanziarie oggetto del pegno, se previsto nel contratto di
    garanzia finanziaria e conformemente alle pattuizioni in esso contenute»
    [DLGS:2004:170 art. 5] «Il presente articolo non si applica ai crediti.» For loans the decree gives no such power; whether another rule does is
    not decided here: `none`. -/
def mayUseAssets (a : Agreement) (agreed asAgreed : Bool) : Option Bool :=
  if !a.covered || a.kind != .pledge then none
  else match a.asset with
    | .bankLoan _ => none
    | _ => some (agreed && asAgreed)

/-- What the creditor puts in the place of the assets that he used. -/
inductive Replacement where
  | cash (sameAmount sameCurrency : Bool)
  | instruments (sameIssuer sameIssueOrClass sameNominal sameCurrency sameDescription : Bool)
  /-- Assets that the contract puts in the place of the securities after an event that concerns them. -/
  | assetsByContract (eventHappened : Bool)
  deriving DecidableEq, Repr

/-- Whether the replacement is equivalent.
    [DLGS:2004:170 art. 1] «quando la garanzia ha ad oggetto il contante, un ammontare dello stesso importo e nella stessa valuta; quando la
    garanzia ha ad oggetto strumenti finanziari, strumenti finanziari del medesimo emittente o debitore, appartenenti alla medesima emissione
    o classe e con stesso importo nominale, stessa valuta e stessa descrizione o, quando il contratto di garanzia finanziaria prevede il
    trasferimento di altre attivita' al verificarsi di un evento che riguardi o influenzi strumenti finanziari forniti come garanzia
    finanziaria, queste altre attivita'» -/
def Replacement.equivalent (original : Asset) : Replacement → Bool
  | .cash amount currency => original == .cash && amount && currency
  | .instruments issuer issue nominal currency description =>
      original == .instruments && issuer && issue && nominal && currency && description
  | .assetsByContract event => original == .instruments && event

/-- Whether the creditor who used the assets has put the security back in time. `none`: loans, to which art. 5 does not apply
    (`mayUseAssets`), and other assets, for which the decree does not say what is equivalent. The same duty binds the creditor to whom ownership was
    transferred or a claim assigned as security (art. 6(3)).
    [DLGS:2004:170 art. 5] «ha l'obbligo di ricostituire la garanzia equivalente in sostituzione della garanzia originaria entro la data di scadenza
    dell'obbligazione finanziaria garantita»
    [DLGS:2004:170 art. 6] «Ai contratti di cessione del credito o di trasferimento della proprieta' con funzione di garanzia si applica quanto
    previsto dall'articolo 5, commi da 2 a 4.» -/
def putBackInTime (original : Asset) (r : Replacement) (replaced debtDue : Date) : Option Bool :=
  match original with
  | .cash | .instruments => some (r.equivalent original && decide (replaced ≤ debtDue))
  | .bankLoan _ | .other _ => none

/-- Day from which the security counts when it was replaced after use, or under a clause of substitution: the first one.
    [DLGS:2004:170 art. 5] «non comporta costituzione di una nuova garanzia e si considera effettuata alla data di prestazione della garanzia
    originaria»
    [DLGS:2004:170 art. 9] «la prestazione della garanzia in conformita' ad una clausola di sostituzione non comporta costituzione di una nuova
    garanzia e si considera effettuata alla data della prestazione della garanzia originaria» -/
def dateOfReplacement (original _replaced : Date) : Date := original

/-- Whether a clause of substitution is one in the sense of the decree: it stays within the value first given.
    [DLGS:2004:170 art. 1] «la possibilita' di sostituire in tutto o in parte l'oggetto, nei limiti di valore dei beni originariamente costituiti in
    garanzia» -/
def withinSubstitution (valueGivenFirst valueNew : NatCents) : Bool := decide (valueNew ≤ valueGivenFirst)

/-- What follows if the event of enforcement comes before the assets are put back.
    [DLGS:2004:170 art. 5] «tale obbligo puo' essere oggetto della clausola di «close-out netting». In mancanza di tale clausola, il creditore
    pignoratizio procede all'escussione della garanzia equivalente in conformita' a quanto previsto nell'articolo 4.» -/
inductive BeforeReplacement where
  | netting
  | enforceEquivalentSecurity
  deriving DecidableEq, Repr

def beforeReplacement (nettingClause : Bool) : BeforeReplacement := if nettingClause then .netting else .enforceEquivalentSecurity

/-! ## Transfer of ownership as security, and netting -/

/-- Whether the ban on forfeiture of art. 2744 of the Civil Code strikes an agreement that transfers ownership as security; `none`: outside the
    decree, where `Security.forfeitureStands` speaks, or another kind, which this paragraph does not name. The agreement can be void for
    another reason (`InvestmentContracts.collateralVoid`).
    [DLGS:2004:170 art. 6] «hanno effetto in conformita' ai termini in essi stabiliti, indipendentemente dalla loro qualificazione»
    [DLGS:2004:170 art. 6] «Ai contratti di garanzia finanziaria che prevedono il trasferimento della proprieta' con funzione di garanzia, compresi i
    contratti di pronti contro termine, non si applica l'articolo 2744 del codice civile.» -/
def forfeitureBanApplies (a : Agreement) : Option Bool :=
  if a.covered && a.kind == .transferOfOwnership then some false else none

/-- Whether a clause of close-out netting stands, also when a procedure of recovery or liquidation is opened against a party (`insolvency`).
    Whether it can be set in motion against a bank under a crisis measure: `isEnforcementEvent`.
    [DLGS:2004:170 art. 7] «La clausola di «close-out netting» e' valida ed ha effetto in conformita' di quanto dalla stessa previsto, anche in caso di
    apertura di una procedura di risanamento o di liquidazione nei confronti di una delle parti.» -/
def nettingStands (a : Agreement) (_insolvency : Bool) : Option Bool := if a.covered then some true else none

theorem netting_survives_insolvency (a : Agreement) (i j : Bool) : nettingStands a i = nettingStands a j := rfl

/-- Single balance after netting: `owedToFirst` and `owedToSecond` are the present values of what each party owes the other. A positive sum goes
    to the first party.
    [DLGS:2004:170 art. 1] «viene calcolato il debito di ciascuna parte nei confronti dell'altra con riguardo alle singole obbligazioni e viene
    determinata la somma netta globale risultante dal saldo e dovuta dalla parte il cui debito e' piu' elevato» -/
def netSum (owedToFirst owedToSecond : List NatCents) : EuroCents := (owedToFirst.sum : Int) - (owedToSecond.sum : Int)

/-- The party with the higher debt pays; seen from the other side the sum changes its sign only. -/
theorem netSum_symm (a b : List NatCents) : netSum a b = -netSum b a := by
  unfold netSum
  exact (Int.neg_sub _ _).symm

/-! ## Commercial reasonableness and its review -/

/-- Whether the conditions of sale and the criteria of valuation are lawful. `conformsToModel`: they follow the contract models chosen by the Bank
    of Italy with the Consob; then they are presumed reasonable until the contrary is found.
    [DLGS:2004:170 art. 8] «Le condizioni di realizzo delle attivita' finanziarie ed i criteri di valutazione delle stesse e delle obbligazioni
    finanziarie garantite devono essere ragionevoli sotto il profilo commerciale. Detta ragionevolezza si presume» -/
def reasonable (assessed : Finding) (conformsToModel : Bool) : Option Bool :=
  match assessed with
  | .unassessed => if conformsToModel then some true else none
  | f => f.decide true false

/-- Whether an action about unreasonable conditions of sale can still be brought. `agreedBefore`: the conditions were agreed beforehand; then this
    action is excluded. `told`: day of the notice of art. 4(2); `none`: not given, so that the three months have not begun.
    [DLGS:2004:170 art. 8] «puo' essere fatta valere in giudizio entro tre mesi dalla comunicazione indicata nell'articolo 4, comma 2, qualora non
    siano state previamente concordate tra le parti, ai fini della rideterminazione di quanto dovuto» -/
def reviewOpen (agreedBefore : Bool) (told : Option Date) (sued : Date) : Bool :=
  !agreedBefore && told.all fun d => decide (sued ≤ plainExpiry d (.months 3))

/-- Whether the organs of a procedure of liquidation can attack conditions or criteria agreed between the parties. The six months run from the
    opening, the year is counted back from it.
    [DLGS:2004:170 art. 8] «entro sei mesi dal momento di apertura della procedura stessa, possono far valere, agli stessi fini indicati nel comma 2,
    anche la violazione della ragionevolezza sotto il profilo commerciale nella determinazione tra le parti delle condizioni di realizzo delle
    attivita' finanziarie, nonche' dei criteri di valutazione delle stesse e delle obbligazioni finanziarie garantite, qualora la
    determinazione sia intervenuta entro l'anno che precede l'apertura» -/
def liquidatorsMayAttack (agreed opened today : Date) : Bool :=
  decide (agreed ≤ opened) && decide (opened ≤ plainExpiry agreed (.years 1)) && decide (today ≤ plainExpiry opened (.months 6))

/-- Conditions agreed more than a year before the opening are safe from both actions. -/
theorem old_agreement_is_safe (agreed opened today : Date) (told : Option Date) (h : ¬ opened ≤ plainExpiry agreed (.years 1)) :
    reviewOpen true told today = false ∧ liquidatorsMayAttack agreed opened today = false := by
  simp [reviewOpen, liquidatorsMayAttack, h]

/-! ## Insolvency -/

/-- Law that governs a procedure of insolvency, and so what the references of this decree meet. -/
inductive InsolvencyLaw where
  | bankruptcyLaw1942
  | crisisCode
  deriving DecidableEq, Repr

/-- `filed`: day on which the application was filed that led to the procedure.
    [DLGS:2019:14 art. 389] «Il presente decreto entra in vigore il 15 luglio 2022»
    [DLGS:2019:14 art. 390] «depositati prima dell'entrata in vigore del presente decreto sono definiti secondo le disposizioni del regio decreto
    16 marzo 1942, n. 267» -/
def insolvencyLaw (filed : Date) : InsolvencyLaw := if filed < ⟨2022, 7, 15⟩ then .bankruptcyLaw1942 else .crisisCode

/-- Whether a reference of this decree can be read for a procedure under the new code. -/
inductive OldReference where
  /-- The word *fallimento* among the procedures of liquidation, art. 1(1)(r). -/
  | theWord
  /-- Artt. 66 and 67 on clawback, in art. 9(2). -/
  | clawback
  /-- Art. 76, in art. 9(3). -/
  | forwardContracts
  deriving DecidableEq, Repr

/-- `some true`: the text itself carries the reference over to the code. For the articles no provision does so in terms: `none`. The code has
    rules on the same subjects in artt. 165, 166 and 181, and its rule on clawback leaves the special laws, such as this decree, untouched.
    [DLGS:2019:14 art. 349] «Nelle disposizioni normative vigenti i termini», *fallimento* among them, «nonche' le espressioni dagli stessi
    termini derivate devono intendersi sostituite, rispettivamente, con le espressioni», *liquidazione giudiziale* and the like, «con salvezza
    della continuita' delle fattispecie»
    [DLGS:2019:14 art. 294] «I rinvii al regio decreto 16 marzo 1942, n. 267 contenuti in leggi speciali in materia di liquidazione coatta
    amministrativa si intendono fatti alle disposizioni del presente codice della crisi e dell'insolvenza»
    [DLGS:2019:14 art. 166] «sono salve le disposizioni delle leggi speciali»
    [DLGS:2019:14 art. 181] «Il contratto di borsa a termine, se il termine scade dopo l'apertura della liquidazione giudiziale del patrimonio di
    uno dei contraenti, si scioglie alla data dell'apertura della procedura.» -/
def OldReference.carriedOver : OldReference → Option Bool
  | .theWord => some true
  | .clawback | .forwardContracts => none

/-- Whether security given to the Bank of Italy for its liquidity operations is free from clawback in insolvency; `none`: another creditor, for
    whom the general rules hold (`Insolvency.ineffective`). In a procedure under the code the exemption of the issuing bank follows from the
    code itself.
    [DLGS:2004:170 art. 3] «Alle operazioni della Banca d'Italia indicate al comma 1-ter si applica l'articolo 67, comma 4, del regio decreto 16
    marzo 1942, n. 267.»
    [DLGS:2019:14 art. 166] «Le disposizioni di questo articolo non si applicano all'istituto di emissione» -/
def freeFromClawback (bankOfItalyLiquidity : Bool) : Option Bool := if bankOfItalyLiquidity then some true else none

/-- When the security was given, or the secured debt arose, in relation to the opening of the procedure. -/
inductive Moment where
  | beforeTheDay
  | sameDayBeforeOpening
  /-- `ignorance`: the creditor proves that he did not know, nor could know, of the opening. -/
  | sameDayAfterOpening (ignorance : Finding)
  | laterDay
  deriving DecidableEq, Repr

/-- Whether the security is protected against being declared without effect only because of that moment. `none`: a moment of which the paragraph does
    not speak, so that the general rules on insolvency decide; the same for `some false`, where only this protection is missing.
    [DLGS:2004:170 art. 9] «non possono essere dichiarati inefficaci nei confronti dei creditori soltanto in base al fatto che la prestazione della
    garanzia finanziaria o il sorgere dell'obbligazione finanziaria garantita siano avvenuti: a) il giorno di apertura della procedura medesima e
    prima del momento di apertura di detta procedura; b) il giorno di apertura della procedura medesima e dopo il momento di apertura di detta
    procedura, qualora il beneficiario della garanzia possa dimostrare di non essere stato, ne' di aver potuto essere, a conoscenza dell'apertura
    della procedura» -/
def Moment.protected : Moment → Option Bool
  | .sameDayBeforeOpening => some true
  | .sameDayAfterOpening f => f.decide true false
  | _ => none

/-- Why more security is given under a clause of integration (*clausola di integrazione*). -/
inductive TopUp where
  /-- The secured sum changed because market values changed, or the value of the security did. -/
  | marketValues
  | otherCause
  deriving DecidableEq, Repr

/-- Day on which additional security counts as given, for the clawback in insolvency. `original`: day of the first security, `none` if there was none.
    [DLGS:2004:170 art. 1] «in caso di variazione dell'importo dell'obbligazione finanziaria garantita, a seguito di variazione dei valori di mercato
    correnti, o del valore della garanzia originariamente prestata»
    [DLGS:2004:170 art. 9] «la prestazione della garanzia in conformita' ad una clausola di integrazione si considera effettuata contestualmente al
    debito garantito e, nel caso indicato nell'articolo 1, lettera e), numero 1), al momento della prestazione della garanzia originaria o, in
    assenza di garanzia originaria, al momento della stipula del contratto di garanzia finanziaria; nel caso indicato nell'articolo 1, lettera e),
    numero 2), nel momento in cui la garanzia integrativa e' stata prestata» -/
def TopUp.countsFrom (original : Option Date) (contractMade givenOn : Date) : TopUp → Date
  | .marketValues => original.getD contractMade
  | .otherCause => givenOn

/-- Whether the additional security counts as given together with the secured debt, and not for a debt that was there before. It does under either
    kind of clause; for clawback it is then a security for a debt made at the same time (art. 166(2) of the code, `Insolvency.Act.ordinary`),
    not one for an earlier debt (art. 166(1)(c) and (d)).
    [DLGS:2004:170 art. 9] «si considera effettuata contestualmente al debito garantito» -/
def TopUp.togetherWithDebt : TopUp → Bool := fun _ => true

/-- A margin call after a fall of the market is as old as the first security, one for a larger credit is new. -/
theorem margin_call_keeps_the_date (o c g : Date) :
    TopUp.marketValues.countsFrom (some o) c g = o ∧ TopUp.otherCause.countsFrom (some o) c g = g := ⟨rfl, rfl⟩

/-- How a security counts for the clawback of artt. 66 and 67 of the bankruptcy law. Of other real security the paragraph does not speak: it
    stays what it is.
    [DLGS:2004:170 art. 9] «il contratto di cessione del credito o di trasferimento della proprieta' con funzione di garanzia e la prestazione della
    medesima sono equiparati al pegno» -/
def Kind.forClawback : Kind → Kind
  | .otherRealSecurity => .otherRealSecurity
  | _ => .pledge

/-- Whether art. 203 of D.Lgs. 58/1998 and art. 76 of the bankruptcy law stay out.
    [DLGS:2004:170 art. 9] «Salvi gli effetti degli accordi tra le parti, ai contratti di garanzia finanziaria e alle garanzie finanziarie prestate in
    conformita' al presente decreto legislativo non si applicano l'articolo 203 del testo unico della finanza, ne' l'articolo 76 della legge
    fallimentare.» `none`: the parties agreed something on it, whose effect has to be read in the agreement. Whether art. 181 of the code, on
    the same subject as art. 76, stays out too: `OldReference.carriedOver`. -/
def termRulesExcluded (a : Agreement) (agreedOtherwise : Bool) : Option Bool :=
  if !a.covered || agreedOtherwise then none else some true

/-! ## Governing law of securities on accounts -/

/-- Law that governs how rights on securities in book-entry form are transferred and how security on them is made and enforced: that of the State in
    which the account is kept on which the entry is made directly for the holder. A choice of another law is void, and no reference onward to
    a third law counts; `chosen` and `onward` are therefore not used.
    [DLGS:2004:170 art. 10] «sono disciplinati esclusivamente dalla legge dell'ordinamento dello Stato in cui e' situato il libro contabile, il conto o il
    sistema di gestione o di deposito accentrato in cui vengono effettuate le registrazioni o annotazioni direttamente a favore del titolare del
    diritto, con esclusione del rinvio alla legge di un altro Stato. 2. Gli eventuali patti in deroga al comma 1 sono nulli.» -/
def governingLaw {State : Type} (accountIn : State) (_chosen _onward : Option State) : State := accountIn

/-- Whether the clause that chooses a law for these questions stands. One that names the State of the account anyway does not depart from the rule. -/
def choiceStands {State : Type} [DecidableEq State] (accountIn chosen : State) : Bool := decide (chosen = accountIn)

theorem choice_changes_nothing {State : Type} (a : State) (c c' o o' : Option State) : governingLaw a c o = governingLaw a c' o' := rfl

/-- Whether the rules of D.Lgs. 58/1998 govern: the account is in Italy and the securities are not in an Italian system of dematerialised
    securities; `none`: another case, on which paragraph 3 is silent. See `Business/SecuritiesAccounts.lean`.
    [DLGS:2004:170 art. 10] «Qualora il libro contabile, il conto o il sistema di gestione o deposito accentrato sia situato in Italia e gli strumenti
    finanziari non siano immessi in un sistema italiano in regime di dematerializzazione ai sensi del decreto legislativo 24 giugno 1998, n. 213»,
    «sono regolate dalle disposizioni del decreto legislativo 24 febbraio 1998, n. 58» -/
def financeCodeGoverns (accountInItaly inItalianDematerialisedSystem : Bool) : Option Bool :=
  if accountInItaly && !inItalianDematerialisedSystem then some true else none

end ItalianLaw.Civil.FinancialCollateral
