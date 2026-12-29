import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Investment funds: managers, fund rules, marketing, depositary

What a manager of collective investments (*Sgr*, *Sicav*, *Sicaf*) may do, how it treats the investors, what the rules
of a fund contain, what a fund may hold, for how long it runs, when units are subscribed and redeemed, which reports are
due, when marketing may start, and what the depositary does and answers for. Parts of the finance act, D.Lgs. 24
February 1998, n. 58.

    COVERS DLGS:1998:58 33, 35-decies, 35-undecies, 35-duodecies, 36, 37, 39, 39-bis, 39-quater, 39-quinquies, 39-sexies, 39-septies, 39-octies, 39-novies, 39-decies, 39-undecies, 42, 42-bis, 43, 44, 47, 48, 49
    LEFT OUT DLGS:1998:58 35-undecies: the printed wording ends on 29 January 2027 and cannot be quoted; the rules on simple investment companies and the size below which the authorities may exempt a manager are given without quotation (`simpleCompanyComplies`, `mayBeExempted`)
    LEFT OUT DLGS:1998:58 39: only what a ministerial regulation has to settle; the printed wording ends on 29 January 2027
    LEFT OUT DLGS:1998:58 33: funds that the partnerships and the registered small managers run under artt. 35-novies.1 and 35-quaterdecies (parr. 3-bis, 3-ter)
    LEFT OUT DLGS:1998:58 42: content of the information, publication of prices and tasks and language of the investor facilities are in Consob rules; powers of the authorities (parr. 3, 4, 4-ter, 4-quater)
    LEFT OUT DLGS:1998:58 43: what the authorities send each other (parr. 5, 7-quater, 8-ter, 8-quater), and the agreement of art. 41-ter for managers of other States
    LEFT OUT DLGS:1998:58 44: public offer and admission to trading of the same units, which follow the prospectus rules (parr. 7, 8), and powers of the authorities (par. 9)
    LEFT OUT DLGS:1998:58 46-bis: only its exception for open credit funds is used here; all other duties of funds that lend are in `LendingFunds.lean`
    LEFT OUT DLGS:1998:58 47: withdrawal of the authorisation and cooperation between authorities (parr. 3-bis, 4-quater to 4-sexies)
    LEFT OUT DLGS:2026:39 1: only the earlier words of art. 33 par. 2 letter g) are used
    LEFT OUT DLGS:2026:47 3: only the earlier words of art. 33 par. 2 letter d) and the repeal of art. 35-undecies are used
    LEFT OUT DLGS:2026:47 12: only that managers under art. 35-undecies go on for a time; how they apply for authorisation or registration, and what they may start until then, is missing
    LEFT OUT DLGS:2026:39 3: only the first day of the wording it brought into artt. 33, 44, 46-bis and 47 is used
    LEFT OUT DLGS:2026:47 11: only the dates for the articles of this module are used, not those for other parts of the finance act

What a UCITS may hold (art. 39-ter) is not in this module.

**From when.** D.Lgs. 27 March 2026, n. 47 rewrote much of this. Most of its changes apply only from nine months after its
entry into force (`newTextApplies`). Artt. 39-bis to 39-undecies are wholly in the new wording, and so are the parts
marked "New text" below. For an earlier day they are not the answer: the wording that applies until then is not in the
text at hand. Read those definitions through `underNewText`, which answers `none` for such a day.
D.Lgs. 13 March 2026, n. 39 changed some other parts from 16 April 2026 (`creditFundTextDay`): in art. 33 the activities
from the reception of orders on and the rule on distributors, art. 44 par. 6-bis, art. 46-bis, art. 47 parr. 4-bis and
4-ter. For the activities of a manager on a given day use `sgrMayCarryOnAt`.

*Reserved* fund: a *FIA italiano riservato*, open only to professional investors and to the classes of investors that the
ministerial regulation of art. 39 names. *UCITS*: *OICVM*. *AIF*: *FIA*.
-/

namespace ItalianLaw.Business.InvestmentFunds

open ItalianLaw.Core

/-! ## The date from which the new wording applies -/

/-- [DLGS:2026:47 art. 11] «Le disposizioni modificative della parte II, titoli II e III, del testo unico di cui al
    decreto legislativo n. 58 del 1998, e le disposizioni modificative delle relative definizioni, si applicano a
    partire da nove mesi successivi all'entrata in vigore del presente decreto»
    [DLGS:2026:47 art. 11] «Il presente decreto entra in vigore quindici giorni dopo la sua pubblicazione nella Gazzetta
    Ufficiale»: 29 April 2026, by the date the official text gives. -/
def newTextDay : Date := plainExpiry ⟨2026, 4, 29⟩ (.months 9)

/-- Whether the new wording applies on `d`; `none` on the very day nine months later, which the words do not place.
    Not for the changes to artt. 36 par. 2, 42 parr. 1, 3 and 4-bis, 42-bis par. 8, 44 par. 4, 47 par. 3, 48 par. 4 and
    49 par. 3:
    [DLGS:2026:47 art. 11] «In deroga a quanto previsto dal comma 3» these «si applicano a decorrere dalla data di
    entrata in vigore del presente decreto», 29 April 2026, except in administrative procedures begun before. Most of
    them only name who
    issues a regulation; that of art. 47 par. 3 also says who authorises a depositary (`authorisedBy`). -/
def newTextApplies (d : Date) : Option Bool :=
  if d < newTextDay then some false else if newTextDay < d then some true else none

/-- Answer of a definition in the new wording for a step taken on `d`. -/
def underNewText {α : Type} (d : Date) (answer : α) : Option α :=
  if newTextApplies d = some true then some answer else none

/-- First day of the wording brought by D.Lgs. 39/2026. [DLGS:2026:39 art. 3] «Le disposizioni del presente decreto si
    applicano a decorrere dal 16 aprile 2026» -/
def creditFundTextDay : Date := ⟨2026, 4, 16⟩

theorem new_text_day : newTextDay = ⟨2027, 1, 29⟩ := by decide

/-- Nothing in the new wording decides a step taken before 29 January 2027. -/
theorem no_answer_before {α : Type} (d : Date) (a : α) (h : d < newTextDay) : underNewText d a = none := by
  simp [underNewText, newTextApplies, h]

/-! ## What a manager may do (art. 33) -/

/-- For what the ancillary service of art. 33 par. 2 letter d) is given. -/
inductive AncillaryUnits where
  | unitsOfOwnFunds
  /-- Shares of a *Sicav* or *Sicaf* that it manages. -/
  | sharesOfOwnFunds
  | unitsOrSharesOfOthersFunds
  | otherInstruments
  deriving DecidableEq, Repr

/-- Activities of an authorised *Sgr*. -/
inductive Activity where
  /-- [DLGS:1998:58 art. 33] «gestiscono il patrimonio e i rischi degli Oicr nonche' amministrano e commercializzano gli
      Oicr gestiti» -/
  | collectiveManagement
  /-- [DLGS:1998:58 art. 33] «prestare il servizio di gestione di portafogli» -/
  | portfolioManagement
  /-- [DLGS:1998:58 art. 33] «istituire e gestire fondi pensione» -/
  | pensionFunds
  /-- New text. [DLGS:1998:58 art. 33] «inclusi i prodotti pensionistici individuali paneuropei (PEPP) in conformita'
  con quanto previsto nel regolamento (UE) 2019/1238» -/
  | paneuropeanPension (byItsRegulation : Bool)
  /-- [DLGS:1998:58 art. 33] «svolgere le attivita' connesse o strumentali» -/
  | connected
  /-- [DLGS:1998:58 art. 33] «i servizi accessori di cui all'Allegato I, Sezione B, numero (1), limitatamente alle quote o
      azioni di Oicr». The limit is new text. -/
  | ancillaryService1 (unitsOf : AncillaryUnits)
  /-- [DLGS:1998:58 art. 33] «prestare il servizio di consulenza in materia di investimenti» -/
  | investmentAdvice
  /-- [DLGS:1998:58 art. 33] «commercializzare quote o azioni di Oicr gestiti da terzi, in conformita' alle regole di
      condotta stabilite dalla Consob» -/
  | marketingOthersFunds (byConsobRules : Bool)
  /-- [DLGS:1998:58 art. 33] «prestare il servizio di ricezione e trasmissione di ordini» -/
  | ordersReception (authorisedForAifs : Bool)
  /-- [DLGS:1998:58 art. 33] «amministrare indici di riferimento, fatta eccezione per gli indici di riferimento utilizzati
      dagli Oicr gestiti, nel rispetto delle disposizioni previste nel regolamento (UE) 2016/1011» -/
  | benchmark (usedByOwnFunds byItsRegulation : Bool)
  /-- [DLGS:1998:58 art. 33] «qualora autorizzate a prestare il servizio di gestione di FIA, svolgere attivita' di
  gestione di crediti nei confronti dei FIA gestiti» -/
  | creditServicing (authorisedForAifs : Bool)
  /-- [DLGS:1998:58 art. 33] «prestare il servizio di gestione di crediti in sofferenza nei confronti di acquirenti di
  crediti in sofferenza in conformita' alle disposizioni nazionali di attuazione della direttiva (UE) 2021/2167». New
  text: these managers follow [DLGS:1998:58 art. 33] «le disposizioni sull'acquisto e gestione di crediti in sofferenza
  di cui al titolo
      V, capo II, laddove compatibili, nonche' gli articoli 128 e 144 del T.U. bancario». -/
  | badLoanServicing (authorisedForAifs byNationalRules : Bool)
  /-- [DLGS:1998:58 art. 33] «svolgere attivita' di concessione di finanziamenti per conto dei FIA gestiti, ai sensi
  degli articoli 46-bis, 46-ter, 46-quater»: the input tells whether these are kept. -/
  | lendingForOwnAifs (byArt46bisAndFollowing : Bool)
  /-- [DLGS:1998:58 art. 33] «svolgere, con riferimento ai FIA gestiti, servizi per le societa' veicolo per la
      cartolarizzazione» «in conformita' con l'articolo 7 della medesima legge n. 130 del 1999» -/
  | securitisationServices (forOwnAifs byArt7 : Bool)
  /-- [DLGS:1998:58 art. 33] «prestare a terze parti qualsiasi altra funzione o attivita' gia' svolta dalla Sgr» «a
      condizione che potenziali conflitti di interesse» «siano gestiti in modo adeguato» -/
  | ownFunctionsForOthers (alreadyPerformedForItsFundsOrClients conflictsManaged : Bool)
  | unlisted
  deriving DecidableEq, Repr

/-- Whether art. 33, in the wording printed now, lets an authorised *Sgr* carry on the activity. `false`: this article
    gives no leave for it. For a day before the wording applies see `sgrMayCarryOnAt`. -/
def sgrMayCarryOn : Activity → Bool
  | .ancillaryService1 u => u != .otherInstruments
  | .marketingOthersFunds rules => rules
  | .paneuropeanPension rules => rules
  | .benchmark own rules => !own && rules
  | .creditServicing aifs => aifs
  | .badLoanServicing aifs rules => aifs && rules
  | .lendingForOwnAifs rules => rules
  | .securitisationServices own rules => own && rules
  | .ownFunctionsForOthers already managed => already && managed
  | .unlisted => false
  | .collectiveManagement | .portfolioManagement | .pensionFunds | .connected | .investmentAdvice | .ordersReception _ => true

/-- The same for a step taken on `d`. The amending decrees show the earlier words of two letters:
    letter d) until the new text, [DLGS:2026:47 art. 3] «limitatamente alle quote di Oicr gestiti»;
    letter g) until 15 April 2026, only [DLGS:2026:39 art. 1] «qualora autorizzate a prestare il servizio di gestione di FIA».
    `none`: letters g-bis) to g-sexies) and the pension product did not stand in the article yet, and whether another letter or
    article gave leave is not decided here; nor whether "units" also meant shares. -/
def sgrMayCarryOnAt (d : Date) (a : Activity) : Option Bool :=
  match a with
  | .ancillaryService1 u =>
    match newTextApplies d, u with
    | some true, _ => some (sgrMayCarryOn a)
    | _, .otherInstruments => some false
    | _, .unitsOfOwnFunds => some true
    | some false, .unitsOrSharesOfOthersFunds => some false
    | _, _ => none
  | .paneuropeanPension _ => underNewText d (sgrMayCarryOn a)
  | .ordersReception aifs => some (aifs || decide (creditFundTextDay ≤ d))
  | .benchmark _ _ | .creditServicing _ | .badLoanServicing _ _ | .lendingForOwnAifs _
  | .securitisationServices _ _ | .ownFunctionsForOthers _ _ =>
    if d < creditFundTextDay then none else some (sgrMayCarryOn a)
  | _ => some (sgrMayCarryOn a)

/-- In 2026 the ancillary service reaches only units of the funds the company manages, from 2027 those of others too. -/
theorem ancillary_service_dates :
    sgrMayCarryOnAt ⟨2026, 12, 1⟩ (.ancillaryService1 .unitsOrSharesOfOthersFunds) = some false ∧
    sgrMayCarryOnAt ⟨2026, 12, 1⟩ (.ancillaryService1 .unitsOfOwnFunds) = some true ∧
    sgrMayCarryOnAt ⟨2027, 3, 1⟩ (.ancillaryService1 .unitsOrSharesOfOthersFunds) = some true := by decide

/-- A manager of UCITS only may receive orders since 16 April 2026. -/
theorem orders_dates : sgrMayCarryOnAt ⟨2026, 4, 15⟩ (.ordersReception false) = some false ∧
    sgrMayCarryOnAt ⟨2026, 4, 16⟩ (.ordersReception false) = some true := by decide

/-- From the day after the nine months the dated answer is the one of the printed wording. -/
theorem dated_answer_agrees (d : Date) (a : Activity) (h : newTextApplies d = some true) (h' : creditFundTextDay ≤ d) :
    sgrMayCarryOnAt d a = some (sgrMayCarryOn a) := by
  have h'' : ¬ d < creditFundTextDay := Int.not_lt.mpr h'
  cases a <;> simp [sgrMayCarryOnAt, underNewText, h, h', h'', sgrMayCarryOn]

/-- New text: collective management may not be dropped. [DLGS:1998:58 art. 33] «Le Sgr autorizzate non possono prestare in
    via esclusiva le attivita' e i servizi di cui al comma 2.» -/
def sgrProgrammeComplies (as : List Activity) : Bool :=
  as.contains .collectiveManagement && as.all sgrMayCarryOn

/-- A manager that only advises and manages portfolios breaks the article. -/
theorem advice_alone_breaches : sgrProgrammeComplies [.portfolioManagement, .investmentAdvice] = false := by decide

/-- An internally managed *Sicav* or *Sicaf* works for its own assets only.
    [DLGS:1998:58 art. 33] «prestano il servizio di gestione collettiva del risparmio e le attivita' previste dal comma
    1 in relazione al patrimonio raccolto mediante l'offerta di azioni proprie» «esse possono altresi' svolgere le
    attivita' connesse e strumentali»
    New text: for a *Sicaf* its own assets include what it raised by [DLGS:1998:58 art. 33] «strumenti finanziari
    partecipativi ove previsti dallo statuto». -/
def internalCompanyMayCarryOn (a : Activity) (ownAssets : Bool) : Bool :=
  match a with
  | .collectiveManagement => ownAssets
  | .connected => true
  | _ => false

/-- Delegation of functions to others. -/
structure Delegation where
  /-- Named functions, not the management as a whole. -/
  specificFunctions : Bool
  /-- The company keeps real activity of its own. -/
  managerNotEmptied : Bool
  /-- The rules on outsourcing under art. 6 are kept. -/
  outsourcingRulesKept : Bool
  /-- A clause frees the manager towards the investors. -/
  managerFreedTowardsInvestors : Bool
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 33] «possono delegare a soggetti terzi specifiche funzioni inerenti alla prestazione dei servizi di
    cui al presente capo. La delega e' effettuata con modalita' tali da evitare lo svuotamento di attivita' della societa'
    stessa ed e' esercitata nel rispetto delle disposizioni in materia di esternalizzazione di funzioni» «ferma restando
    la responsabilita' del gestore autorizzato nei confronti degli investitori per l'operato dei soggetti delegati» -/
def Delegation.complies (d : Delegation) : Bool :=
  d.specificFunctions && d.managerNotEmptied && d.outsourcingRulesKept && !d.managerFreedTowardsInvestors

/-- Distributors are no delegates when they market under the rules that implement the directives on markets in financial
    instruments or on insurance distribution.
    [DLGS:1998:58 art. 33] «La commercializzazione delle quote o azioni degli Oicr gestiti svolta da uno o piu'
    distributori non e' considerata delega» «a prescindere da eventuali accordi di distribuzione tra il gestore
    autorizzato e il distributore» -/
def distributionIsNoDelegation (underMarketsRules underInsuranceDistributionRules : Bool) : Bool :=
  underMarketsRules || underInsuranceDistributionRules

/-! ## Conduct (artt. 35-decies, 35-duodecies) -/

/-- [DLGS:1998:58 art. 35-decies] «assicurano la parita' di trattamento nei confronti di tutti i partecipanti a uno stesso
    Oicr gestito» «In relazione ai FIA riservati, trattamenti preferenziali nei confronti di uno o piu' investitori o
    categorie di investitori sono consentiti nel rispetto della direttiva 2011/61/UE e delle relative disposizioni
    attuative»
    `directiveKept`: whether the preference respects the directive, which this act does not spell out. -/
def treatmentComplies (preference reserved : Bool) (directiveKept : Finding) : Option Bool :=
  if !preference then some true
  else if !reserved then some false
  else directiveKept.decide true false

/-- In a fund open to the public no preference is lawful, whatever the directive says. -/
theorem no_preference_for_the_public (f : Finding) : treatmentComplies true false f = some false := rfl

/-- Facts on the conduct of a manager; what is a matter of degree is a finding made elsewhere. -/
structure Conduct where
  diligentFairTransparent : Bool
  conflictsMinimised : Bool
  /-- In a conflict the funds are still treated fairly. -/
  fairInConflict : Bool
  rightsSafeguarded : Bool
  resourcesAndProceduresAdequate : Bool
  /-- It votes the securities of the funds in the interest of the participants, … -/
  votesForParticipants : Bool
  /-- … unless a law provides otherwise. -/
  otherLawOnVoting : Bool
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 35-decies] «operano con diligenza, correttezza e trasparenza nel miglior interesse degli Oicr
    gestiti, dei relativi partecipanti e dell'integrita' del mercato», «si organizzano in modo tale da ridurre al minimo
    il rischio di conflitti di interesse anche tra i patrimoni gestiti e, in situazioni di conflitto, agiscono in modo
    da assicurare comunque un equo trattamento degli Oicr gestiti», «adottano misure idonee a salvaguardare i diritti
    dei partecipanti agli Oicr gestiti e dispongono di adeguate risorse e procedure», «provvedono, nell'interesse dei
    partecipanti, all'esercizio dei diritti di voto inerenti agli strumenti finanziari di pertinenza degli Oicr gestiti,
    salvo diversa disposizione di legge» -/
def Conduct.complies (c : Conduct) : Bool :=
  c.diligentFairTransparent && c.conflictsMinimised && c.fairInConflict && c.rightsSafeguarded &&
    c.resourcesAndProceduresAdequate && (c.votesForParticipants || c.otherLawOnVoting)

/-- New text. [DLGS:1998:58 art. 35-decies] «collaborano con i liquidatori in caso di liquidazione dell'Oicr gestito
    fornendo, in particolare, le informazioni e la documentazione utili» -/
def liquidationStepComplies (inLiquidation givesInformationAndDocuments : Bool) : Bool :=
  !inLiquidation || givesInformationAndDocuments

/-- [DLGS:1998:58 art. 35-duodecies] «adottano sistemi e procedure che non prevedono l'affidamento esclusivo o meccanico
    alle valutazioni emesse da agenzie di rating del credito». Ratings may be used, not alone nor automatically. -/
def ratingUseComplies (onlyAgencyRatings mechanical : Bool) : Bool := !onlyAgencyRatings && !mechanical

/-- Simple investment companies (*SiS*), art. 35-undecies, without quotation and only as long as the printed wording lasts
    (to 29 January 2027; then [DLGS:2026:47 art. 3] «l'articolo 35-undecies e' abrogato»). Managers that relied
    on it on 29 April 2026 keep the earlier rules for a time: [DLGS:2026:47 art. 12] «continuano ad applicarsi le
    disposizioni del testo unico» «nella formulazione anteriore alle modifiche introdotte dal presente decreto».
    The rules: all the companies set up by the same controlling group or the same directors stay within
    50 000 000 euros together, each has a system of governance and control fit for sound and prudent management,
    professional liability insurance fit for its risks and a name that says it is a simple investment company with fixed
    capital, its holders of relevant stakes meet the requirements of honour of art. 14, and it follows the Consob rules
    on the marketing of funds. -/
def simpleCompanyComplies (allTogether : NatCents)
    (adequateGovernance adequateInsurance nameSaysSo holdersHonourable consobMarketingRules : Bool) : Bool :=
  decide (allTogether ≤ euros 50000000) && adequateGovernance && adequateInsurance && nameSaysSo && holdersHonourable &&
    consobMarketingRules

/-- Whether the authorities may exempt a manager from the rules that implement art. 6 parr. 1, 2 and 2-bis (art.
    35-undecies par. 1, same limits): it manages reserved Italian funds of at most 100 000 000 euros in all, or 500 000
    000 if the funds
    use no leverage and give no right of redemption for five years after the first investment. They may, they need not. -/
def mayBeExempted (onlyReservedFunds noLeverage noRedemptionForFiveYears : Bool) (allAssets : NatCents) : Bool :=
  onlyReservedFunds &&
    (decide (allAssets ≤ euros 100000000) ||
      (noLeverage && noRedemptionForFiveYears && decide (allAssets ≤ euros 500000000)))

/-! ## The fund as separate assets (art. 36) -/

/-- [DLGS:1998:58 art. 36] «Il fondo comune di investimento e' gestito dalla societa' di gestione del risparmio che lo ha
    istituito o dalla societa' di gestione subentrata nella gestione, in conformita' alla legge e al regolamento.»
    Towards the participants it has [DLGS:1998:58 art. 36] «gli obblighi e le responsabilita' del mandatario». -/
def managementStepComplies (byFounderOrSuccessor followsLaw followsFundRules independentAndForParticipants : Bool) :
    Bool :=
  byFounderOrSuccessor && followsLaw && followsFundRules && independentAndForParticipants

/-- Form of the units. [DLGS:1998:58 art. 36] «sono nominative o al portatore, secondo quanto previsto nel regolamento
    del fondo» -/
def unitFormComplies (registeredOrBearer asFundRulesSay : Bool) : Bool := registeredOrBearer && asFundRulesSay

inductive Creditor where
  /-- For obligations from the management of this fund or compartment, taxes included. -/
  | ofFund
  | ofOtherCompartment
  | ofManager
  | ofDepositary
  | ofInvestor
  deriving DecidableEq, Repr

inductive Target where
  | fundAssets
  | unitsOfThatInvestor
  | managerOwnAssets
  deriving DecidableEq, Repr

/-- New text. Whether the creditor may proceed against the assets; `none`: art. 36 does not speak of it.
    [DLGS:1998:58 art. 36] «delle obbligazioni relative alla gestione del fondo o del singolo comparto, ivi incluse
    quelle di natura tributaria, la Sgr risponde esclusivamente con il patrimonio del fondo o del singolo comparto»
    [DLGS:1998:58 art. 36] «non sono ammesse azioni dei creditori degli altri comparti o nell'interesse degli stessi, ne'
    azioni dei creditori della societa' di gestione del risparmio o nell'interesse della stessa, ne' azioni dei creditori
    del depositario o del sub depositario»
    [DLGS:1998:58 art. 36] «Le azioni dei creditori dei singoli investitori sono ammesse soltanto sulle quote di
    partecipazione dei medesimi.» -/
def mayProceed : Creditor → Target → Option Bool
  | .ofFund, .fundAssets => some true
  | .ofFund, .managerOwnAssets => some false
  | _, .fundAssets => some false
  | .ofInvestor, .unitsOfThatInvestor => some true
  | _, _ => none

/-- Only the creditors of the fund itself reach its assets. -/
theorem only_fund_creditors (c : Creditor) : mayProceed c .fundAssets = some true ↔ c = .ofFund := by
  cases c <;> simp [mayProceed]

inductive Benefit where
  | fund
  | manager
  | thirdParty
  deriving DecidableEq, Repr

/-- New text. [DLGS:1998:58 art. 36] «non puo' in alcun caso utilizzare, nell'interesse proprio o di terzi, i beni di
    pertinenza dei fondi gestiti e dei relativi comparti». Consent of the participants is no exception in these words. -/
def assetUseComplies (usedFor : Benefit) : Bool := usedFor == .fund

/-! ## The rules of the fund (artt. 37, 39-quinquies) -/

/-- What the rules of a fund settle, in the order of art. 37. -/
inductive RuleItem where
  | managerAndDepositary | divisionOfTasks | relationsWithParticipants
  | nameAndDuration | participationIssueRedemptionLiquidation | bodiesAndInvestmentCriteria | permittedAssets
  | incomeAndDistribution | costs | feesAndCharges | publicationOfUnitValue
  | whetherFeeder | cooperationWithLiquidators
  /-- New text, art. 39-quinquies: whether the units are to be traded, and by when admission is asked for. -/
  | trading
  /-- For closed funds that are not reserved: the meeting of the participants on the replacement of the manager. -/
  | meetingOnManager
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 37] «indica il gestore e il depositario, definisce la ripartizione dei compiti tra tali soggetti,
    regola i rapporti intercorrenti tra tali soggetti e i partecipanti al fondo»
    [DLGS:1998:58 art. 37] «la denominazione e la durata del fondo», «le modalita' di partecipazione al fondo, i termini
    e le modalita' dell'emissione ed estinzione dei certificati e della sottoscrizione e del rimborso delle quote
    nonche' le modalita' di liquidazione del fondo», «gli organi competenti per la scelta degli investimenti e i criteri
    di ripartizione
    degli investimenti medesimi», «il tipo di beni, di
    strumenti finanziari e di altri valori in cui e' possibile investire», «i criteri relativi alla determinazione dei
    proventi e dei risultati della gestione», «le spese a carico del fondo», «la misura o i criteri di determinazione
    delle provvigioni», «oneri a carico dei partecipanti», «le modalita' di pubblicita' del valore
    delle quote di partecipazione», «se il fondo e' un fondo feeder»
    [DLGS:1998:58 art. 37] «Il regolamento dei fondi chiusi diversi dai FIA riservati prevede che i partecipanti possono
    riunirsi in assemblea»
    New text: [DLGS:1998:58 art. 37] «in caso di gestore estero, la disciplina dell'obbligo di collaborazione del gestore
    medesimo con i liquidatori del fondo»
    [DLGS:1998:58 art. 39-quinquies] «specifica se per le quote del fondo o per le azioni e' prevista la negoziazione in
    un mercato regolamentato o in un sistema multilaterale di negoziazione e, in caso positivo, indica il termine entro
    il quale deve essere effettuata la richiesta» -/
def requiredItems (newText foreignManager closedNotReserved : Bool) : List RuleItem :=
  [.managerAndDepositary, .divisionOfTasks, .relationsWithParticipants, .nameAndDuration,
    .participationIssueRedemptionLiquidation, .bodiesAndInvestmentCriteria, .permittedAssets, .incomeAndDistribution,
    .costs, .feesAndCharges, .publicationOfUnitValue, .whetherFeeder] ++
    (if closedNotReserved then [.meetingOnManager] else []) ++
    (if newText then .trading :: (if foreignManager then [.cooperationWithLiquidators] else []) else [])

/-- Items that a draft of the rules leaves out. The article does not say that the rules are void without them. -/
def missingItems (newText foreignManager closedNotReserved : Bool) (draft : List RuleItem) : List RuleItem :=
  (requiredItems newText foreignManager closedNotReserved).filter fun i => !draft.contains i

/-- Rules complete under the new wording were complete under the wording before it as far as art. 37 is concerned. -/
theorem complete_new_complete_old (foreign closed : Bool) (draft : List RuleItem)
    (h : missingItems true foreign closed draft = []) : missingItems false foreign closed draft = [] := by
  simp only [missingItems, requiredItems, List.filter_eq_nil_iff, List.mem_append] at *
  intro i hi
  exact h i (hi.elim .inl (by simp))

/-- What the meeting of the participants of a closed fund that is not reserved may decide.
    [DLGS:1998:58 art. 37] «i partecipanti possono riunirsi in assemblea esclusivamente per deliberare sulla
    sostituzione del gestore» -/
def meetingMayDecide (replacesManager : Bool) : Bool := replacesManager

/-- Whether the participants who ask for the meeting are enough, by value of units.
    [DLGS:1998:58 art. 37] «anche su richiesta dei partecipanti che rappresentano almeno il 5 per cento del valore delle
    quote in circolazione» -/
def meetingRequestEnough (asking allUnits : Nat) : Bool := decide (allUnits * 5 ≤ asking * 100)

/-- Once enough participants ask, the board of the manager calls the meeting. The article sets no number of days.
    [DLGS:1998:58 art. 37] «L'assemblea e' convocata dal consiglio di amministrazione» -/
def meetingCallComplies (requestEnough calledByBoard : Bool) : Bool := !requestEnough || calledByBoard

/-- All three numbers by value of units.
    [DLGS:1998:58 art. 37] «le deliberazioni sono approvate con il voto favorevole della maggioranza assoluta delle quote
    degli intervenuti all'assemblea. Il quorum deliberativo non puo' in ogni caso essere inferiore al 10 per cento del
    valore di tutte le quote in circolazione.» -/
def resolutionPasses (inFavour present allUnits : Nat) : Bool :=
  decide (present < 2 * inFavour) && decide (allUnits * 10 ≤ inFavour * 100)

/-- With at least a fifth of the units present the floor of ten per cent adds nothing to the majority. -/
theorem floor_idle_from_twenty (f p n : Nat) (h : n * 20 ≤ p * 100) :
    resolutionPasses f p n = true ↔ p < 2 * f := by
  simp only [resolutionPasses, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Below ten per cent of the units present nothing can be decided, not even by all. -/
theorem no_resolution_below_ten (f p n : Nat) (hf : f ≤ p) (h : p * 100 < n * 10) : resolutionPasses f p n = false := by
  simp only [resolutionPasses, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- Whether the rules of a fund, or a change of them, are approved.
    [DLGS:1998:58 art. 37] «La Banca d'Italia approva il regolamento dei fondi diversi dai FIA riservati e le relative
    modificazioni»
    [DLGS:1998:58 art. 37] «il regolamento e le sue modificazioni si intendono approvati in via generale. Negli altri
    casi il regolamento si intende approvato quando la Banca d'Italia non adotta un provvedimento di diniego nel
    termine» -/
def rulesMayBeUsed (reserved approvedInGeneral expresslyApproved refused termOver : Bool) : Bool :=
  reserved || approvedInGeneral || expresslyApproved || (termOver && !refused)

/-! ## Assets, open or closed form, duration (artt. 39-bis, 39-quater, 39-sexies). New text -/

/-- Assets by class, in one unit of value.
    [DLGS:1998:58 art. 39-bis] «strumenti finanziari negoziati in un mercato regolamentato», «strumenti finanziari non
    negoziati in un mercato regolamentato», «depositi bancari di denaro», «beni immobili, diritti reali immobiliari»,
    «crediti e titoli rappresentativi di crediti» -/
structure Portfolio where
  listed : Nat
  /-- Units of open funds that are not listed. -/
  unlistedOpenFunds : Nat
  unlistedOther : Nat
  deposits : Nat
  /-- Land, rights in land, holdings in property companies and in other property funds. -/
  property : Nat
  credits : Nat
  otherGoods : Nat
  deriving DecidableEq, Repr

def Portfolio.total (p : Portfolio) : Nat :=
  p.listed + p.unlistedOpenFunds + p.unlistedOther + p.deposits + p.property + p.credits + p.otherGoods

/-- Whether goods outside the named classes may be held.
    [DLGS:1998:58 art. 39-bis] «altri beni per i quali esiste un mercato e che abbiano un valore determinabile con
    certezza con una periodicita' almeno semestrale» -/
def otherGoodsAllowed (marketExists valueCertain : Bool) (monthsBetweenValues : Nat) : Bool :=
  marketExists && valueCertain && decide (monthsBetweenValues ≤ 6)

/-- Whether an Italian AIF with these assets may be open.
    [DLGS:1998:58 art. 39-quater] «possono essere istituiti in forma aperta se il relativo patrimonio e' investito» «nei
    beni previsti dall'articolo 39-bis, comma 1, lettere a) e c)» «nei beni indicati dall'articolo 39-bis, comma 1,
    lettera b), in
    misura non superiore al 20 per cento»
    [DLGS:1998:58 art. 39-quater] «L'investimento del patrimonio dei FIA in quote o azioni di Oicr aperti non quotati non
    viene computato nel calcolo del limite del 20 per cento»
    [DLGS:1998:58 art. 39-quater] «Fatto salvo quanto previsto in atti dell'Unione europea direttamente applicabili e
    all'articolo 46-bis del presente decreto»; there [DLGS:1998:58 art. 46-bis] «Un FIA di credito italiano puo' essere
    istituito in forma aperta, a condizione che il gestore del fondo sia in grado di dimostrare alla Banca d'Italia che il
    sistema di gestione del rischio di liquidita' del FIA di credito e' compatibile»: input `byException`, see
    `openCreditFundComplies`.
    Reading adopted: the 20 per cent are of the whole fund, since the article speaks of the assets invested; units of
    unlisted open funds are left out only of what is measured against the limit. The other reading, that they are left
    out of the whole as well, is stricter.
    Not modelled: the further limits of the Bank of Italy ([DLGS:1998:58 art. 39-quater] «nel rispetto dei limiti e dei
    criteri stabiliti dalla Banca d'Italia»). -/
def aifMayBeOpen (p : Portfolio) (byException : Bool) : Bool :=
  byException ||
    (p.property == 0 && p.credits == 0 && p.otherGoods == 0 && decide (p.unlistedOther * 100 ≤ p.total * 20))

/-- Whether an Italian credit fund may be set up in open form; from 16 April 2026 (`creditFundTextDay`).
    [DLGS:1998:58 art. 46-bis] «a condizione che il gestore del fondo sia in grado di dimostrare alla Banca d'Italia che
    il sistema di gestione del rischio di liquidita' del FIA di credito e' compatibile con la strategia di investimento
    e la politica di
    rimborso»
    [DLGS:1998:58 art. 46-bis] «La Banca d'Italia vieta, sentita la Consob, l'istituzione del FIA di credito in forma
    aperta quando ritenga che non ricorrono le condizioni» -/
def openCreditFundComplies (creditFund liquidityCanBeShown prohibited : Bool) : Bool :=
  creditFund && liquidityCanBeShown && !prohibited

/-- [DLGS:1998:58 art. 39-quater] «sono istituiti in forma chiusa i FIA italiani il cui patrimonio e' investito» «nei beni
    previsti dall'articolo 39-bis, comma 1, lettere d), e), e f), ovvero nei beni indicati al medesimo articolo 39-bis,
    comma 1, lettera b) diversi dalle quote o dalle azioni di Oicr aperti, in misura superiore al 20 per cento»
    Reading adopted: "above 20 per cent" limits the unlisted instruments only, since paragraph 1 lets an open fund hold
    none of the classes d), e), f). The other reading, 20 per cent for all, would leave a fund with a little land
    neither open nor closed. -/
def aifMustBeClosed (p : Portfolio) (byException : Bool) : Bool :=
  !byException &&
    (decide (0 < p.property + p.credits + p.otherGoods) || decide (p.total * 20 < p.unlistedOther * 100))

/-- Every Italian AIF is on one side: it may be open exactly when it need not be closed. -/
theorem open_or_closed (p : Portfolio) (e : Bool) : aifMayBeOpen p e = !aifMustBeClosed p e := by
  cases e
  · simp only [aifMayBeOpen, aifMustBeClosed, Bool.false_or, Bool.not_false, Bool.true_and]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    omega
  · rfl

/-- Exactly 20 per cent of unlisted shares: still open; units of unlisted open funds do not count towards the limit. -/
theorem twenty_per_cent_examples :
    aifMayBeOpen ⟨80, 0, 20, 0, 0, 0, 0⟩ false = true ∧ aifMayBeOpen ⟨79, 0, 21, 0, 0, 0, 0⟩ false = false ∧
    aifMayBeOpen ⟨30, 50, 20, 0, 0, 0, 0⟩ false = true := by decide

/-- Longest duration of a closed fund in years, `none` without limit in this article.
    [DLGS:1998:58 art. 39-sexies] «Fermo restando quanto previsto al comma 1, la durata degli Oicr
    chiusi non puo' essere superiore a cinquanta anni, escluso il periodo
    di proroga»
    [DLGS:1998:58 art. 39-sexies] «Il comma 2 non si applica agli ELTIF» -/
def longestYears (closed eltif : Bool) : Option Nat := if closed && !eltif then some 50 else none

/-- Whether the agreed duration complies, part of a year counted as a whole one.
    `endsWithinManager`: for a *fondo* the term does not go past that of its manager.
    [DLGS:1998:58 art. 39-sexies] «fissa il termine di durata dell'Oicr in coerenza con la natura degli investimenti e le
    categorie di investitori ammessi. Nel caso di un fondo il termine non puo' in ogni caso essere superiore al termine di
    durata del gestore.» -/
def durationComplies (closed eltif isFund endsWithinManager coherent : Bool) (years : Nat) : Bool :=
  coherent && (!isFund || endsWithinManager) && (match longestYears closed eltif with
    | some n => decide (years ≤ n)
    | none => true)

/-- Extension of the duration of a closed fund, part of a year counted as a whole one.
    [DLGS:1998:58 art. 39-novies] «puo' prevedere i casi in cui e' possibile una proroga del termine di durata del FIA non
    superiore a tre anni per il completamento della liquidazione degli investimenti»
    [DLGS:1998:58 art. 39-novies] «ne da' tempestiva comunicazione alla Banca d'Italia e alla Consob, specificando le
    motivazioni» -/
def extensionComplies (caseInRules toCompleteLiquidation bothAuthoritiesToldWithReasons : Bool) (years : Nat) : Bool :=
  caseInRules && toCompleteLiquidation && bothAuthoritiesToldWithReasons && decide (years ≤ 3)

/-- With the extension a closed fund lasts at most fifty-three years, unless it is an ELTIF. -/
theorem at_most_53 (f m c a b k : Bool) (y e : Nat) (h : durationComplies true false f m c y = true)
    (h' : extensionComplies a b k e = true) : y + e ≤ 53 := by
  simp [durationComplies, longestYears, extensionComplies] at h h'
  omega

/-! ## Open funds: subscription and redemption (art. 39-septies). New text -/

inductive Kind where
  | ucits
  | aif
  deriving DecidableEq, Repr

/-- How units of an open fund are paid.
    [DLGS:1998:58 art. 39-septies] «ha luogo o mediante versamento di un importo corrispondente al valore delle quote di
    partecipazione o delle azioni o, nel caso in cui il regolamento o lo statuto dell'Oicr lo preveda, mediante
    conferimento di strumenti finanziari negoziati in un mercato regolamentato e per i quali i volumi di negoziazione
    siano rilevanti» -/
def openSubscriptionComplies (inMoney foreseenByRules listedAndLiquid : Bool) : Bool :=
  inMoney || (foreseenByRules && listedAndLiquid)

/-- Whether the frequency of redemption in the rules is enough: at least every fifteen days for UCITS, every year for
    AIFs. [DLGS:1998:58 art. 39-septies] «avvenga con periodicita' almeno ogni quindici giorni per gli OICVM e almeno ogni
    anno per i FIA italiani aperti» -/
def redemptionFrequencyComplies : Kind → Span → Bool
  | .ucits, .days n => decide (n ≤ 15)
  | .ucits, _ => false
  | .aif, .days n => decide (n ≤ 365)
  | .aif, .months n => decide (n ≤ 12)
  | .aif, .years n => decide (n ≤ 1)

/-- Monthly redemption is enough for an open AIF, not for a UCITS. -/
theorem monthly_redemption :
    redemptionFrequencyComplies .ucits (.months 1) = false ∧ redemptionFrequencyComplies .aif (.months 1) = true := by
  decide

/-- [DLGS:1998:58 art. 39-septies] «Il calcolo del valore delle quote o delle azioni ha luogo con la medesima frequenza
    ed e' comunque effettuato in occasione dell'emissione di nuove quote o azioni.» -/
def valuationComplies (asOftenAsRedemption atEveryIssue : Bool) : Bool := asOftenAsRedemption && atEveryIssue

/-- Last day to pay a redemption.
    [DLGS:1998:58 art. 39-septies] «Il rimborso deve essere eseguito entro quindici giorni dalla ricezione della
    richiesta da parte del gestore.» Performance of an obligation, so moved past a holiday (`civilExpiry`). -/
def redemptionDue (received : Date) : Date := civilExpiry received (.days 15)

/-- Whether a payment on `paid` is in time. How a lawful suspension moves the fifteen days the text does not say: `none`
    for a later payment then. -/
def redemptionInTime (received paid : Date) (lawfullySuspended : Bool) : Option Bool :=
  if paid ≤ redemptionDue received then some true else if lawfullySuspended then none else some false

/-- A rule of the manager to pay "within twenty days" is a breach even when nothing else is wrong. -/
theorem twenty_days_too_late : redemptionInTime ⟨2027, 3, 1⟩ ⟨2027, 3, 21⟩ false = some false := by decide

/-- Suspension of redemptions. -/
structure Suspension where
  /-- An exceptional case that the rules or the statutes describe. -/
  exceptionalCaseInRules : Bool
  start : Date
  finish : Date
  bankOfItalyTold : Bool
  consobTold : Bool
  /-- A UCITS that also markets the units in other States of the Union, … -/
  ucitsMarketedAbroad : Bool
  /-- … informs the authorities of those States too. -/
  foreignAuthoritiesTold : Bool
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 39-septies] «Nei casi eccezionali precisati dal regolamento o dallo statuto, il diritto al rimborso
    puo' essere sospeso dal gestore per un periodo non superiore ad un mese. Della sospensione il gestore informa
    tempestivamente la Banca d'Italia e la Consob.»
    [DLGS:1998:58 art. 39-septies] «il gestore informa della sospensione anche le autorita' di vigilanza di tali Stati» -/
def Suspension.complies (s : Suspension) : Bool :=
  s.exceptionalCaseInRules && decide (s.start ≤ s.finish) && decide (s.finish ≤ plainExpiry s.start (.months 1)) &&
    s.bankOfItalyTold && s.consobTold && (!s.ucitsMarketedAbroad || s.foreignAuthoritiesTold)

/-! ## Closed funds: subscription and redemption (artt. 39-octies, 39-novies). New text -/

/-- Issue of units of a closed fund.
    [DLGS:1998:58 art. 39-octies] «mediante una o piu' emissioni di quote o azioni di eguale valore unitario. Il
    regolamento o lo statuto del FIA disciplina le modalita' concernenti le emissioni successive alla prima.» -/
def closedIssueComplies (equalUnitValue laterIssue rulesOnLaterIssues : Bool) : Bool :=
  equalUnitValue && (!laterIssue || rulesOnLaterIssues)

/-- Last day to subscribe that the article allows. `start`: the positive end of the marketing procedure of artt. 43 and
    44, or the publication of the prospectus for a public offer.
    [DLGS:1998:58 art. 39-octies] «sono sottoscritte entro il termine massimo di ventiquattro mesi dalla conclusione
    positiva della procedura di commercializzazione» «In caso di offerta al pubblico, il termine decorre dalla
    pubblicazione del prospetto»
    [DLGS:1998:58 art. 39-octies] «una proroga del termine di sottoscrizione di cui al comma 2 non superiore a dodici
    mesi al fine di completare la raccolta del patrimonio»: `extension` in months counts only if the rules foresee the
    case. -/
def subscriptionBy (start : Date) (caseInRules : Bool) (extension : Nat) : Date :=
  plainExpiry start (.months (24 + if caseInRules then min 12 extension else 0))

theorem subscription_example :
    subscriptionBy ⟨2027, 3, 15⟩ false 12 = ⟨2029, 3, 15⟩ ∧ subscriptionBy ⟨2027, 3, 15⟩ true 18 = ⟨2030, 3, 15⟩ := by
  decide

/-- Whether the manager may change the size once subscription, with its extension, is over; `false`: the article gives
    no such power.
    [DLGS:1998:58 art. 39-octies] «Una volta terminato il periodo di sottoscrizione, comprensivo dell'eventuale proroga»
    [DLGS:1998:58 art. 39-octies] «sottoscritto in misura non inferiore all'ammontare minimo indicato nel regolamento o
    nello statuto, il gestore puo' decidere di ridimensionare il FIA italiano chiuso, in conformita' alle previsioni del
    regolamento»
    [DLGS:1998:58 art. 39-octies] «sottoscritto in misura superiore all'offerta, il gestore puo' decidere di aumentarne il
    patrimonio» «Tali decisioni sono tempestivamente comunicate dal gestore autorizzato alla Banca d'Italia.» -/
def resizingComplies (subscriptionOver increase : Bool) (subscribed least offered : Nat)
    (asRulesProvide bankOfItalyTold : Bool) : Bool :=
  subscriptionOver && asRulesProvide && bankOfItalyTold &&
    if increase then decide (offered < subscribed) else decide (least ≤ subscribed)

inductive Payment where
  | money
  /-- A claim against the fund itself. -/
  | claimOnFund (certainLiquidAndDue : Bool)
  | inKind
  | otherClaims
  deriving DecidableEq, Repr

/-- How units of a closed AIF may be paid. `forbiddenElsewhere`: another provision of the act rules it out.
    [DLGS:1998:58 art. 39-octies] «tale importo puo' essere costituito da crediti certi, liquidi ed esigibili detenuti nei
    confronti del fondo»
    [DLGS:1998:58 art. 39-octies] «mediante conferimento di beni in natura o di crediti, ove non diversamente
    specificato dal presente decreto» -/
def closedPaymentComplies (reserved forbiddenElsewhere : Bool) : Payment → Bool
  | .money => true
  | .claimOnFund ok => ok || (reserved && !forbiddenElsewhere)
  | .inKind | .otherClaims => reserved && !forbiddenElsewhere

/-- Payment in instalments on call. [DLGS:1998:58 art. 39-octies] «Nel caso di FIA riservati, i versamenti possono essere
    effettuati in piu' soluzioni, a seguito di impegno del sottoscrittore a effettuare il versamento a richiesta del
    gestore» -/
def instalmentsComply (reserved subscriberCommitted : Bool) : Bool := reserved && subscriberCommitted

/-- [DLGS:1998:58 art. 39-octies] «devono essere effettuati entro il termine stabilito nel regolamento o nello statuto
    del FIA» -/
def subscriptionPaymentInTime (paid termInRules : Date) : Bool := decide (paid ≤ termInRules)

/-- Redemption at the end of the fund.
    [DLGS:1998:58 art. 39-novies] «sono rimborsate ai partecipanti secondo le modalita' indicate nel regolamento o nello
    statuto alla scadenza del termine di durata del FIA» -/
def finalRedemptionComplies (atEndOfDuration asRulesSay : Bool) : Bool := atEndOfDuration && asRulesSay

/-- Early redemption at the request of single participants: whether `amount`, all requests
    together, may be paid. The rules must provide for it.
    [DLGS:1998:58 art. 39-novies] «per un ammontare non superiore alle somme acquisite attraverso nuove emissioni e, per
    i FIA per cui non sia prevista la quotazione in un mercato regolamentato o in un sistema multilaterale di
    negoziazione, per un ammontare non superiore ai prestiti contratti dal fondo, purche' non eccedenti il 10 per cento
    del valore del FIA»
    Reading adopted: new issues and loans add up, since the text goes on [DLGS:1998:58 art. 39-novies] «eccedano quelle
    acquisite attraverso le nuove emissioni e i prestiti consentiti». Where the loans are above ten per cent it does not
    say whether they still count up to that limit or not at all: `none` for an amount on which that turns. -/
def earlyRedemptionOnRequest (inRules listingForeseen : Bool) (amount newIssues loans fundValue : Nat) : Option Bool :=
  if !inRules then some false
  else if amount ≤ newIssues then some true
  else if listingForeseen then some false
  else if loans * 100 ≤ fundValue * 10 then some (decide (amount ≤ newIssues + loans))
  else if newIssues * 10 + fundValue < amount * 10 then some false
  else none

/-- A fund that is to be listed cannot redeem early out of loans. -/
theorem listed_not_from_loans (amount issues loans value : Nat) (h : issues < amount) :
    earlyRedemptionOnRequest true true amount issues loans value = some false := by
  simp [earlyRedemptionOnRequest, Nat.not_le.mpr h]

/-- Early redemption by the manager, all participants in proportion.
    [DLGS:1998:58 art. 39-novies] «su iniziativa del gestore, a tutti i partecipanti, proporzionalmente alle quote o alle
    azioni da ciascuno possedute» -/
def earlyRedemptionByManager (inRules toAll proportional : Bool) : Bool := inRules && toAll && proportional

/-- How redemptions on request are carried out. `newIssues`: the fund makes new issues; `requestsExceedMeans`: more is
    asked for than new issues and allowed loans bring in.
    [DLGS:1998:58 art. 39-novies] «Nel caso in cui il fondo effettui nuove emissioni, i rimborsi anticipati hanno luogo
    con la medesima frequenza e in coincidenza con le emissioni stesse e alla stessa data e' prevista la determinazione
    periodica del valore»
    [DLGS:1998:58 art. 39-novies] «i rimborsi anticipati avvengono proporzionalmente secondo i criteri stabiliti nel
    regolamento o nello statuto» -/
def requestedRedemptionsCarriedOut (newIssues withTheIssues valuedSameDay requestsExceedMeans proportionalAsRulesSay : Bool) :
    Bool :=
  (!newIssues || (withTheIssues && valuedSameDay)) && (!requestsExceedMeans || proportionalAsRulesSay)

/-- Early redemption of a reserved closed fund outside proportion. -/
structure ReservedRedemption where
  reserved : Bool
  inRules : Bool
  investorsProtectedAndPoliciesCoherent : Bool
  /-- a) -/ proceduresClearInRules : Bool
  /-- b) -/ valuationCoherentWithRedemption : Bool
  /-- c) -/ offeredToAllAndNotifiedToEach : Bool
  /-- d) -/ amountLimitedToShareOfLiquidAssets : Bool
  /-- d) The amount fits the assets and harms neither strategy and liquidity nor the investors who stay. -/
  amountHarmsNobody : Bool
  /-- d), if the cash comes from new loans: within the limit of par. 3 b). -/ loansWithinLimit : Bool
  /-- e), coherent with the way liquidity risk is managed -/ noticePeriod : Bool
  /-- f), equal treatment, and in proportion above the amount set -/ excessShared : Bool
  /-- g) First period in which nothing is redeemed, in months. -/ holdingMonths : Nat
  /-- The manager can show all this to the Bank of Italy and to the Consob. -/
  canBeShownToAuthorities : Bool
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 39-novies] «puo' prevedere ulteriori modalita' di rimborso anticipato delle quote o azioni su
    iniziativa del gestore, in deroga al principio di proporzionalita'» «purche' siano assicurate la tutela di tutti gli
    investitori del FIA e la coerenza tra le politiche di investimento e di rimborso del FIA medesimo»
    [DLGS:1998:58 art. 39-novies] «i gestori autorizzati sono in grado di dimostrare alla Banca d'Italia e alla Consob»
    [DLGS:1998:58 art. 39-novies] «indicano chiaramente le procedure e le condizioni di rimborso anticipato», «la
    finestra di rimborso e' offerta a tutti gli investitori», «l'importo complessivo dei rimborsi e' limitato a una
    percentuale delle attivita' liquide», «non comprometterne la strategia di investimento e il profilo di liquidita' e
    non recare pregiudizio agli
    investitori che permangono nel fondo», «i rimborsi sono preceduti da un periodo minimo di preavviso», «gli
    investitori sono trattati equamente», «un periodo di detenzione minimo iniziale, pari ad almeno trentasei mesi,
    durante il quale il gestore non puo' rimborsare»
    Registered small managers have further rules: [DLGS:1998:58 art. 39-novies] «resta fermo il rispetto delle
    disposizioni di cui alla parte II, titolo III, capo I-ter». -/
def ReservedRedemption.complies (r : ReservedRedemption) : Bool :=
  r.reserved && r.inRules && r.investorsProtectedAndPoliciesCoherent && r.proceduresClearInRules &&
    r.valuationCoherentWithRedemption && r.offeredToAllAndNotifiedToEach && r.amountLimitedToShareOfLiquidAssets &&
    r.amountHarmsNobody && r.canBeShownToAuthorities && r.loansWithinLimit && r.noticePeriod && r.excessShared && decide
    (36 ≤ r.holdingMonths)

/-- A lock-up of two years is too short, whatever else the rules say. -/
theorem two_years_too_short (r : ReservedRedemption) (h : r.holdingMonths = 24) : r.complies = false := by
  simp [ReservedRedemption.complies, h]

/-! ## Reports (artt. 39-decies, 39-undecies). New text -/

inductive Report where
  | annual
  | halfYearly
  deriving DecidableEq, Repr

/-- Last day for a report on a period that ended on `periodEnd` (the end of the year, or of the shorter period for which
    income is distributed; for the half-yearly one, of the first six months).
    [DLGS:1998:58 art. 39-decies] «la relazione annuale, da pubblicare entro quattro mesi dalla chiusura
    dell'esercizio», «la relazione semestrale relativa ai primi sei mesi di ogni esercizio, da pubblicare entro due
    mesi»
    [DLGS:1998:58 art. 39-undecies] «la relazione annuale da mettere a disposizione degli investitori entro sei mesi», «la
    relazione semestrale relativa ai primi sei mesi di ogni esercizio, da mettere a disposizione degli investitori entro
    due mesi» -/
def reportBy (k : Kind) (r : Report) (periodEnd : Date) : Date :=
  plainExpiry periodEnd (.months (match k, r with
    | .ucits, .annual => 4
    | .aif, .annual => 6
    | _, .halfYearly => 2))

theorem report_example :
    reportBy .ucits .annual ⟨2027, 12, 31⟩ = ⟨2028, 4, 30⟩ ∧ reportBy .aif .annual ⟨2027, 12, 31⟩ = ⟨2028, 6, 30⟩ ∧
    reportBy .aif .halfYearly ⟨2027, 6, 30⟩ = ⟨2027, 8, 30⟩ := by decide

/-- How the records and reports of a fund are kept and given out. Art. 39-undecies speaks of an Italian AIF
    [DLGS:1998:58 art. 39-undecies] «gestito o commercializzato nell'Unione europea». -/
structure Records where
  dailyJournal : Bool
  /-- A statement of the value of a unit and of the fund, as often as units are issued or redeemed. -/
  valueStatementAtIssueAndRedemption : Bool
  freeOnRequest : Bool
  onWebsiteAndAtSeat : Bool
  publishedAsRulesSay : Bool
  lastReportsAtDepositary : Bool
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 39-decies] «il libro giornale nel quale devono essere annotate, giorno per giorno, le operazioni»,
    «con periodicita' almeno pari all'emissione o rimborso delle quote», «sono pubblicati nelle forme indicate nel
    regolamento del fondo o nello statuto della Sicav e sono forniti gratuitamente agli investitori che ne fanno
    richiesta. Tali documenti devono essere tenuti a disposizione del pubblico nel sito internet e nella sede della
    societa'.», «tenute a disposizione del pubblico nella sede del depositario e nelle succursali»
    [DLGS:1998:58 art. 39-undecies] «sono forniti gratuitamente agli investitori che ne fanno richiesta»
    An AIF under art. 154-ter gives on request only the additional information
    ([DLGS:1998:58 art. 39-undecies] «solo le informazioni supplementari»). -/
def Records.comply (r : Records) (k : Kind) : Bool :=
  r.dailyJournal && r.valueStatementAtIssueAndRedemption && r.freeOnRequest &&
    (k == .aif || (r.onWebsiteAndAtSeat && r.publishedAsRulesSay && r.lastReportsAtDepositary))

/-! ## Marketing (artt. 42, 42-bis, 43, 44) -/

/-- UCITS of another State of the Union, start and end of marketing in Italy.
    [DLGS:1998:58 art. 42] «e' preceduta da una notifica alla Consob da parte dell'autorita' dello Stato di origine
    dell'OICVM»
    [DLGS:1998:58 art. 42] «La cessazione della commercializzazione in Italia di quote o di azioni di OICVM UE e'
    preceduta da una notifica alla Consob» -/
def foreignUcitsStepComplies (homeAuthorityNotifiedConsobBefore : Bool) : Bool := homeAuthorityNotifiedConsobBefore

/-- Such a UCITS offers facilities for investors in Italy; by the rules of the Consob a third party may do the work.
    [DLGS:1998:58 art. 42] «le strutture per gli investitori che gli OICVM UE devono mettere a disposizione in Italia» -/
def foreignUcitsFacilitiesComply (availableInItaly : Bool) : Bool := availableInItaly

/-- Whether information to possible professional investors is still pre-marketing; `false`: it is not, and the rules on
    marketing have to be looked at. `notificationStarted`: under art. 43, in the State where those investors live or
    have their seat.
    [DLGS:1998:58 art. 42-bis] «non ancora istituiti o istituiti ma per i quali non e' stata ancora avviata la procedura
    di notifica prevista dall'articolo 43» -/
def isPreMarketing (toProfessionals fundSetUp notificationStarted : Bool) : Bool :=
  toProfessionals && (!fundSetUp || !notificationStarted)

/-- Information given to possible investors before a reserved fund is marketed. The limits bind an authorised *Sgr*, and
    by par. 10 internally managed *Sicav*, *Sicaf* and partnerships; for managers of other States of the Union the
    article states none. -/
structure PreMarketing where
  toProfessionalsOnly : Bool
  enoughToCommitToSubscribe : Bool
  subscriptionForms : Bool
  /-- Final deed, prospectus or offer documents of a fund not yet set up. -/
  finalDocuments : Bool
  draftProspectusOrOffer : Bool
  draftEnoughToDecide : Bool
  /-- The draft says clearly that it is no offer nor invitation to subscribe, … -/
  saysNoOffer : Bool
  /-- … and that it is incomplete, may change and should not be relied on. -/
  saysIncomplete : Bool
  subscriptionsTaken : Bool
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 42-bis] «ai potenziali investitori professionali»
    [DLGS:1998:58 art. 42-bis] «non possono svolgere in Italia e negli altri Stati dell'Unione europea la
    pre-commercializzazione nei casi in cui le informazioni fornite ai potenziali investitori» «sono sufficienti a
    consentire agli investitori di impegnarsi a sottoscrivere quote o azioni di un particolare FIA», «equivalgono a
    moduli di sottoscrizione o a documenti analoghi, sia in forma di bozza che nella versione definitiva», «equivalgono
    alla versione
    finale degli atti costituitivi, del prospetto o di altri documenti di offerta relativi a un FIA non ancora istituito»
    [DLGS:1998:58 art. 42-bis] «non contengono informazioni sufficienti a consentire agli investitori di prendere una
    decisione di investimento e indicano chiaramente che» «non costituiscono un'offerta o un invito a sottoscrivere
    quote o azioni di
    un FIA», «le informazioni in esse contenute non sono complete e potrebbero essere soggette a modifiche»
    [DLGS:1998:58 art. 42-bis] «assicura che gli investitori non sottoscrivano quote o azioni di un FIA attraverso la
    pre-commercializzazione» -/
def PreMarketing.complies (p : PreMarketing) : Bool :=
  p.toProfessionalsOnly && !p.enoughToCommitToSubscribe && !p.subscriptionForms && !p.finalDocuments &&
    (!p.draftProspectusOrOffer || (!p.draftEnoughToDecide && p.saysNoOffer && p.saysIncomplete)) && !p.subscriptionsTaken

/-- A draft subscription form is as unlawful as the final one: the answer does not depend on any warning in the text. -/
theorem forms_never_in_premarketing (p : PreMarketing) (h : p.subscriptionForms = true) : p.complies = false := by
  simp [PreMarketing.complies, h]

/-- An investor contacted in pre-marketing of a fund may subscribe to it only under art. 43.
    [DLGS:1998:58 art. 42-bis] «possano sottoscrivere quote o azioni di tale FIA soltanto nell'ambito della
    commercializzazione prevista dall'articolo 43» -/
def laterSubscriptionComplies (contactedInPreMarketing underArt43 : Bool) : Bool := !contactedInPreMarketing || underArt43

/-- Communication to the Consob about pre-marketing; term and manner are in its regulation.
    [DLGS:1998:58 art. 42-bis] «un elenco degli Stati membri», «i periodi di tempo in cui si svolge o si e' svolta la
    pre-commercializzazione», «una breve descrizione dell'attivita' svolta», «ove rilevante, un elenco dei FIA o dei
    comparti» -/
def preMarketingReportComplies (states periods description fundsRelevant funds : Bool) : Bool :=
  states && periods && description && (!fundsRelevant || funds)

/-- Pre-marketing by a third party for the manager: only by those the Consob names.
    [DLGS:1998:58 art. 42-bis] «individua i soggetti terzi che possono svolgere tali attivita'. Ad essi si applicano le
    disposizioni del presente articolo.» -/
def thirdPartyPreMarketingComplies (namedByConsob : Bool) (p : PreMarketing) : Bool := namedByConsob && p.complies

/-- What accompanies the notification for a reserved fund. -/
structure ReservedNotice where
  letterWithProgramme : Bool
  fundRules : Bool
  depositaryIdentity : Bool
  descriptionAndInvestorInformation : Bool
  isFeeder : Bool
  masterHomeState : Bool
  marketedInOtherState : Bool
  thatStateNamed : Bool
  /-- Details for invoicing the charges of the foreign authority. -/
  invoicingDetails : Bool
  measuresAgainstRetailSales : Bool
  /-- The fund rules and the documents for investors say that the units may be marketed to professional investors only. -/
  rulesSayProfessionalsOnly : Bool
  investorFacilities : Bool
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 43] «la lettera di notifica, corredata del programma di attivita'», «il regolamento o lo statuto
    del FIA», «l'identita' del depositario del FIA», «la descrizione del FIA e le altre informazioni messe a
    disposizione degli
    investitori», «l'indicazione dello Stato d'origine dell'OICR master se l'OICR oggetto di commercializzazione e' un
    OICR feeder», «se rilevante, l'indicazione dello Stato dell'UE diverso dall'Italia», «le informazioni sulle
    modalita' stabilite
    per impedire la commercializzazione delle quote o azioni del FIA nei confronti di investitori al dettaglio», «il
    regolamento o lo statuto e la documentazione messa a disposizione degli investitori prevedono che le quote o le
    azioni dei FIA possono
    essere commercializzate solo nei confronti di investitori professionali», «per la
    fatturazione o la comunicazione di eventuali spese ed oneri regolamentari», «informazioni sulle strutture per gli
    investitori previste dall'articolo 44» -/
def ReservedNotice.complete (n : ReservedNotice) : Bool :=
  n.letterWithProgramme && n.fundRules && n.depositaryIdentity && n.descriptionAndInvestorInformation &&
    (!n.isFeeder || n.masterHomeState) && (!n.marketedInOtherState || (n.thatStateNamed && n.invoicingDetails)) &&
    n.measuresAgainstRetailSales && n.rulesSayProfessionalsOnly && n.investorFacilities

/-- Which part of the investors a fund is offered to. -/
inductive Investor where
  | professional
  /-- In a class of investors named by the ministerial regulation of art. 39. -/
  | admittedByRegulation
  | otherRetail
  deriving DecidableEq, Repr

/-- To whom a reserved fund may be offered.
    [DLGS:1998:58 art. 43] «La commercializzazione in Italia, a investitori professionali e alle categorie di investitori
    individuate dal regolamento di cui all'articolo 39» (funds of managers from other States of the Union);
    [DLGS:1998:58 art. 43] «la commercializzazione in uno Stato dell'UE diverso dall'Italia, nei confronti di investitori
    professionali» (abroad). For sales in Italy by an Italian manager the notification has rules by which the units go
    ([DLGS:1998:58 art. 43] «solo nei confronti di investitori professionali»), while the same act defines a reserved
    Italian fund as open to the admitted classes too, and art. 44 speaks of [DLGS:1998:58 art. 44] «categorie di
    investitori cui possono
    essere commercializzati i FIA italiani riservati»: `none` for these. -/
def reservedOfferComplies (inItaly byForeignManager : Bool) : Investor → Option Bool
  | .professional => some true
  | .otherRetail => some false
  | .admittedByRegulation => if !inItaly then some false else if byForeignManager then some true else none

/-- Whether an authorised manager may start to market a reserved fund.
    [DLGS:1998:58 art. 43] «sono precedute da una notifica alla Consob»
    [DLGS:1998:58 art. 43] «entro 20 giorni lavorativi dal ricevimento della notifica» «non puo' avviare la
    commercializzazione prima della ricezione di tale comunicazione»
    The sentence of the ban stands under letter b), marketing in another State; for Italy letter a) says
    ([DLGS:1998:58 art. 43] «comunica» «che puo' avviare la commercializzazione in Italia»). Reading adopted: in both
    cases the manager waits; the other reading would leave the communication for Italy without effect. That the twenty
    days have passed in silence is not enough: no article here says so.
    `nonEuropean`: the fund or the manager is from outside the Union. These parts begin with a delegated act whose date
    the text does not give ([DLGS:1998:58 art. 43] «dalla data prevista nell'atto delegato adottato dalla Commissione
    europea»): `none`. -/
def mayMarketReserved (nonEuropean notified communicationReceived : Bool) : Option Bool :=
  if nonEuropean then none else some (notified && communicationReceived)

/-- Whether a manager from another State of the Union may start to market a reserved fund in Italy, and whether it may
    stop: the authority of its home State notifies the Consob first, for each fund. `nonEuropean` as in
    `mayMarketReserved`.
    [DLGS:1998:58 art. 43] «e' preceduta da una notifica alla Consob da parte dell'autorita' dello Stato membro di
    origine per ciascun FIA oggetto di commercializzazione»
    [DLGS:1998:58 art. 43] «La cessazione della commercializzazione in Italia di quote o di azioni di FIA gestiti da un
    GEFIA UE e' preceduta da una notifica alla Consob» -/
def foreignManagerStepComplies (nonEuropean homeAuthorityNotifiedThisFundBefore : Bool) : Option Bool :=
  if nonEuropean then none else some homeAuthorityNotifiedThisFundBefore

/-- Material change of what was notified. `plannable`: the change could be planned.
    [DLGS:1998:58 art. 43] «comunica tali modifiche alla Consob almeno trenta giorni prima della relativa vigenza o, nel
    caso di modifiche che non e' possibile pianificare, non appena esse intervengono»
    [DLGS:1998:58 art. 43] «possono disporre il divieto della modifica» -/
def changeStepComplies (plannable : Bool) (toldOn effectiveOn : Date) (toldAtOnce prohibited : Bool) : Bool :=
  !prohibited && if plannable then decide (plainExpiry toldOn (.days 30) ≤ effectiveOn) else toldAtOnce

/-- A planned change told on 1 March 2027 may take effect on the 31st, not on the 30th. -/
theorem change_example :
    changeStepComplies true ⟨2027, 3, 1⟩ ⟨2027, 3, 31⟩ false false = true ∧
    changeStepComplies true ⟨2027, 3, 1⟩ ⟨2027, 3, 30⟩ false false = false := by decide

/-- Leaving the market of another State. [DLGS:1998:58 art. 43] «inviano una notifica alla Consob con la quale ritirano la
    precedente notifica» -/
def exitStepComplies (withdrawalNotifiedToConsob : Bool) : Bool := withdrawalNotifiedToConsob

/-- Whether a manager may start to offer an Italian fund that is not reserved to retail investors.
    [DLGS:1998:58 art. 44] «e' preceduta da una notifica inoltrata dal gestore autorizzato alla Consob per ciascun FIA
    oggetto di commercializzazione»
    [DLGS:1998:58 art. 44] «il prospetto destinato alla pubblicazione», «il regolamento o lo statuto del FIA oggetto di
    commercializzazione», «da cui risulta l'assenza di trattamenti preferenziali»
    [DLGS:1998:58 art. 44] «entro 10 giorni lavorativi dal ricevimento della medesima» «Il gestore non puo' avviare la
    commercializzazione agli investitori al dettaglio non rientranti nelle categorie» «prima della ricezione della
    comunicazione» -/
def mayMarketToRetail (notifiedForThisFund prospectus fundRules informationWithoutPreferences communicationReceived :
    Bool) : Bool :=
  notifiedForThisFund && prospectus && fundRules && informationWithoutPreferences && communicationReceived

/-- Facilities in Italy for these retail investors; tasks and language are in Consob rules.
    [DLGS:1998:58 art. 44] «le strutture per gli investitori al dettaglio, non rientranti nelle categorie di investitori
    cui possono essere commercializzati i FIA italiani riservati, che i gestori devono mettere a disposizione in Italia»
    -/
def retailFacilitiesComply (availableInItaly : Bool) : Bool := availableInItaly

/-- Conditions for retail sales in Italy of a fund from abroad. -/
structure ForeignRetailConditions where
  soldToRetailAtHome : Bool
  proceduresOfArt43Done : Bool
  schemeAndRiskRulesCompatible : Bool
  depositaryRulesEquivalent : Bool
  noPreferentialTreatment : Bool
  facilitiesInItaly : Bool
  informationCompleteCoherentClear : Bool
  authorisedByConsob : Bool
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 44] «presentano istanza di autorizzazione alla Consob» «autorizza la commercializzazione se sono
    rispettate le seguenti condizioni» «i gestori hanno completato le procedure previste dall'articolo 43», «sono
    compatibili con quelli previsti per i FIA italiani», «e' equivalente a quella applicabile ai FIA italiani non
    riservati», «non consente
    trattamenti preferenziali», «i gestori mettono a disposizione in Italia le strutture per gli investitori al
    dettaglio», «risultano complete, coerenti e comprensibili»
    `employeeScheme`: a fund of the Union that invests mostly in the shares of one company, offered to the employees of
    that company or its affiliates in a savings or participation scheme:
    [DLGS:1998:58 art. 44] «non sono imposti obblighi aggiuntivi rispetto a quelli applicabili nello Stato membro di
    origine del FIA», from 16 April 2026 (`creditFundTextDay`). Reading adopted: the authorisation of this paragraph is
    such an additional
    duty; the other reading would keep the authorisation and drop only what the State of origin does not ask. The duties
    of the State of origin remain and are not checked here.
    `nonEuropean`: the fund or the manager is from outside the Union; as for art. 43 the start depends on a delegated
    act whose date the text does not give: `none`. -/
def mayMarketForeignToRetail (nonEuropean employeeScheme : Bool) (c : ForeignRetailConditions) : Option Bool :=
  if nonEuropean then none else some <| employeeScheme || (c.soldToRetailAtHome && c.proceduresOfArt43Done &&
  c.schemeAndRiskRulesCompatible &&
    c.depositaryRulesEquivalent && c.noPreferentialTreatment && c.facilitiesInItaly &&
    c.informationCompleteCoherentClear && c.authorisedByConsob)

/-! ## The depositary (artt. 47, 48, 49) -/

inductive Entity where
  | italianBank
  /-- Italian branch of a bank of the Union or of a third country. -/
  | bankBranch
  /-- *Sim*, and Italian branch of a foreign investment firm. -/
  | investmentFirm
  | foreignWithoutBranch
  | other
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 47] «Per ciascun Oicr il gestore conferisce l'incarico di depositario a un unico soggetto»
    [DLGS:1998:58 art. 47] «puo' essere assunto da banche italiane, succursali italiane di banche UE e di banche di
    paesi terzi, Sim e succursali italiane di imprese di investimento UE e di imprese di paesi terzi diverse dalle
    banche»
    [DLGS:1998:58 art. 47] «rilascia l'autorizzazione all'esercizio delle funzioni di depositario» -/
def appointmentComplies (depositariesOfThisFund : Nat) (e : Entity) (authorised : Bool) : Bool :=
  depositariesOfThisFund == 1 && authorised && (e == .italianBank || e == .bankBranch || e == .investmentFirm)

inductive Authority where
  | europeanCentralBank
  | bankOfItaly
  deriving DecidableEq, Repr

/-- Who authorises a depositary, since 29 April 2026; a procedure begun before follows the wording before.
    [DLGS:1998:58 art. 47] «La Banca Centrale Europea, su proposta della Banca d'Italia, rilascia l'autorizzazione
    all'esercizio delle funzioni di depositario delle banche italiane; la Banca d'Italia rilascia l'autorizzazione
    all'esercizio delle funzioni di
    depositario delle succursali italiane di banche UE e di banche di paesi terzi, delle Sim» -/
def authorisedBy : Entity → Option Authority
  | .italianBank => some .europeanCentralBank
  | .bankBranch | .investmentFirm => some .bankOfItaly
  | .foreignWithoutBranch | .other => none

/-- An authorised depositary for a fund of another State of the Union in which it is not established; from 16 April 2026
    (`creditFundTextDay`).
    [DLGS:1998:58 art. 47] «se previsto dalle disposizioni di attuazione della direttiva 2011/61/UE» «di tale Stato
    membro, previa comunicazione alla Banca d'Italia» -/
def crossBorderAppointmentComplies (authorised homeStateAllows bankOfItalyToldBefore : Bool) : Bool :=
  authorised && homeStateAllows && bankOfItalyToldBefore

/-- Such a depositary answers the authorities.
    [DLGS:1998:58 art. 47] «il depositario fornisce, su richiesta, alla Banca d'Italia, alla Consob, alle autorita'
    competenti del FIA UE e, se diverse, alle autorita' competenti del GEFIA che gestisce il FIA, le informazioni» -/
def crossBorderInformationComplies (requested informationGiven : Bool) : Bool := !requested || informationGiven

/-- What the directors and the members of the control body of the depositary do.
    [DLGS:1998:58 art. 47] «riferiscono senza ritardo alla Banca d'Italia e alla Consob, ciascuna per le proprie
    competenze, sulle irregolarita' riscontrate» «e forniscono, su richiesta della Banca d'Italia e della Consob,
    informazioni» -/
def irregularityStepComplies (found reportedWithoutDelay requested informationGiven : Bool) : Bool :=
  (!found || reportedWithoutDelay) && (!requested || informationGiven)

/-- [DLGS:1998:58 art. 48] «esegue le istruzioni del gestore se non sono contrarie alla legge, al regolamento o alle
    prescrizioni degli organi di vigilanza»: whether an instruction is carried out. -/
def mustExecute (againstLaw againstFundRules againstSupervisor : Bool) : Bool :=
  !(againstLaw || againstFundRules || againstSupervisor)

/-- What the depositary does with an instruction. Reading adopted: to carry out a contrary one is a breach, since the
    depositary carries out instructions "if they are not contrary"; the other reading, that the words only free it from
    the duty, would
    leave the check without effect. -/
def instructionStepComplies (executed againstLaw againstFundRules againstSupervisor : Bool) : Bool :=
  executed == mustExecute againstLaw againstFundRules againstSupervisor

/-- Checks and custody of the depositary. -/
structure DepositaryWork where
  independentForParticipants : Bool
  conflictsPrevented : Bool
  instrumentsInCustody : Bool
  ownershipVerifiedAndRecorded : Bool
  issuesAndRedemptionsChecked : Bool
  incomeUseChecked : Bool
  unitValueChecked : Bool
  counterpartPaidInUsualTime : Bool
  /-- Otherwise the depositary holds it itself: [DLGS:1998:58 art. 48] «Se non sono affidate a soggetti diversi, detiene
  altresi' le disponibilita' liquide degli Oicr.» -/
  cashHeldByOthers : Bool
  cashFlowsMonitored : Bool
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 48] «agisce in modo indipendente e nell'interesse dei partecipanti all'Oicr. Esso adotta ogni
    misura idonea a prevenire potenziali conflitti di interesse»
    [DLGS:1998:58 art. 48] «adempie agli obblighi di custodia degli strumenti finanziari ad esso affidati e alla
    verifica della proprieta' nonche' alla tenuta delle registrazioni degli altri beni»
    [DLGS:1998:58 art. 48] «accerta la legittimita' delle operazioni di vendita, emissione, riacquisto, rimborso e
    annullamento delle quote del fondo, nonche' la destinazione dei redditi dell'Oicr», «accerta la correttezza del
    calcolo del valore delle
    parti dell'Oicr», «la controprestazione sia rimessa nei termini d'uso», «monitora i flussi di liquidita' dell'Oicr,
    nel caso in cui la liquidita' non sia affidata al medesimo» -/
def DepositaryWork.complies (w : DepositaryWork) : Bool :=
  w.independentForParticipants && w.conflictsPrevented && w.instrumentsInCustody && w.ownershipVerifiedAndRecorded &&
    w.issuesAndRedemptionsChecked && w.incomeUseChecked && w.unitValueChecked && w.counterpartPaidInUsualTime &&
    (!w.cashHeldByOthers || w.cashFlowsMonitored)

/-- Other work of the depositary for the manager, such as computing the value of the units.
    [DLGS:1998:58 art. 48] «ferma restando l'applicazione della disciplina in materia di esternalizzazione» «a
    condizione che separi, sotto il profilo gerarchico e funzionale, l'espletamento delle funzioni di depositario dagli
    altri suoi compiti
    potenzialmente confliggenti e che i potenziali conflitti di interesse siano identificati, gestiti, monitorati e
    comunicati agli investitori dell'Oicr» -/
def otherWorkComplies (outsourcingRulesKept separated conflictsManaged investorsTold : Bool) : Bool :=
  outsourcingRulesKept && separated && conflictsManaged && investorsTold

inductive Holder where
  | depositary
  | delegate
  deriving DecidableEq, Repr

/-- Agreement that puts the liability on the third party alone. -/
structure LiabilityAgreement where
  written : Bool
  /-- Manager, depositary and third party are all parties to it. -/
  allThreeParties : Bool
  /-- In a case and with the least content that the Bank of Italy lays down. -/
  allowedByBankOfItaly : Bool
  deriving DecidableEq, Repr

/-- Who gives back lost financial instruments; `none` as holder: nobody, because of chance or *forza maggiore*, which
    the liable party has to prove.
    [DLGS:1998:58 art. 49] «se non prova che l'inadempimento e' stato determinato da caso fortuito o forza maggiore, e'
    tenuto a restituire senza indebito ritardo strumenti finanziari della stessa specie o una somma di importo
    corrispondente, salva la
    responsabilita' per ogni altra perdita»
    [DLGS:1998:58 art. 49] «resta impregiudicata la responsabilita' del depositario, fatta salva l'eventuale stipula di
    accordi scritti tra il gestore, il depositario e il terzo al quale e' stata delegata la custodia, volti a
    determinare l'assunzione in via esclusiva della responsabilita' da parte del terzo»
    [DLGS:1998:58 art. 49] «individua i casi in cui tali accordi sono consentiti e il loro contenuto minimo»
    [DLGS:1998:58 art. 49] «esso risponde ai sensi del comma 2» -/
def liableForLoss (lostBy : Holder) (agreement : Option LiabilityAgreement) (chanceProved : Bool) : Option Holder :=
  if chanceProved then none
  else match lostBy, agreement with
    | .delegate, some a =>
      if a.written && a.allThreeParties && a.allowedByBankOfItaly then some .delegate else some .depositary
    | _, _ => some .depositary

/-- What the liable party gives back.
    [DLGS:1998:58 art. 49] «restituire senza indebito ritardo strumenti finanziari della stessa specie o una somma di
    importo corrispondente» -/
def restitutionComplies (sameKind correspondingSum withoutUndueDelay : Bool) : Bool :=
  (sameKind || correspondingSum) && withoutUndueDelay

/-- To hand custody to somebody else does not by itself free the depositary. -/
theorem delegation_does_not_free (h : Holder) : liableForLoss h none false = some .depositary := by cases h <;> rfl

/-- An oral agreement leaves the depositary liable. -/
theorem oral_agreement_useless (a : LiabilityAgreement) (h : a.written = false) :
    liableForLoss .delegate (some a) false = some .depositary := by simp [liableForLoss, h]

/-- A third party that holds the liability alone and passes custody on to a further one stays liable, unless a like
    agreement moves the liability (who has to be party to that one the text does not spell out; the parties of par. 3
    are asked for here).
    `true`: the third party is liable for what the further one loses.
    [DLGS:1998:58 art. 49] «Resta impregiudicata la responsabilita' del terzo, qualora deleghi a sua volta la custodia
    degli strumenti finanziari a un altro soggetto, fatta salva la possibilita' di accordi secondo quanto previsto dal
    comma 3.» -/
def thirdPartyStaysLiable (furtherAgreement : Option LiabilityAgreement) : Bool :=
  match furtherAgreement with
  | none => true
  | some a => !(a.written && a.allThreeParties && a.allowedByBankOfItaly)

/-- Any other damage: the depositary answers for it to the manager and to the participants.
    [DLGS:1998:58 art. 49] «responsabile nei confronti del gestore e dei partecipanti all'Oicr di ogni pregiudizio da
    essi subito in conseguenza dell'inadempimento dei propri obblighi» -/
def answersForDamage (dutyBroken damageCausedByIt : Bool) : Bool := dutyBroken && damageCausedByIt

end ItalianLaw.Business.InvestmentFunds
