import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Business.CorporateLiability

/-!
# Investment services: conduct, clients' assets, sanctions

What banks, investment firms and managers must do when they serve clients: conduct, conflicts of interest, information,
products and their target market, research, separate assets; and what a breach costs. *Testo unico della finanza* (D.Lgs.
58/1998). Contracts, portfolio management, advice, products of banks and insurers, who may invoke a nullity, markets, settlement of
disputes and the compensation scheme are in `InvestmentContracts.lean`.

A definition that answers `Option Bool` says `none` where the article does not decide or a standard is not yet assessed.
Much of the detail is in regulations of the Consob and the Bank of Italy, which are not used here: a step that passes these
definitions may still break them.

    COVERS DLGS:1998:58 21, 21-bis, 22, 167, 168, 190
    LEFT OUT DLGS:1998:58 1: only the definitions needed here are used
    LEFT OUT DLGS:1998:58 21-bis: powers of the Consob (paragraphs 4 and 7), records included, which its regulation sets
    LEFT OUT DLGS:1998:58 187-quinquiesdecies: only its amounts for persons and for a large advantage are used
    LEFT OUT DLGS:1998:58 190: breaches of other articles and of Union regulations, crowdfunding, officers under paragraph 3-bis, depositaries, holdings and those to whom functions are outsourced, and the exemption of small registered managers of alternative funds
    LEFT OUT DLGS:1998:58 194-bis.1, 195.1: orders and public statements beside or instead of a fine, and one fine for several breaches
    LEFT OUT DLGS:1998:58 190-bis: fines and bans for officers and staff; a fine of the entity does not exclude them
    LEFT OUT DLGS:1998:58 32-ter: used only for its sanctions; the rest is in InvestmentContracts.lean
    LEFT OUT DLGS:2026:47 1, 2, 11: only the new names of the managers and the date from which they apply are used
    LEFT OUT L:2005:262 39: only the doubling of penalties is used
    LEFT OUT DLGS:2015:72 6: only the paragraph on the fivefold fines is used
-/

namespace ItalianLaw.Business.InvestmentServices

open ItalianLaw.Core

/-- Several standards at once: one that is denied decides, else one that is not assessed leaves the answer open. -/
def allHold (l : List Finding) : Option Bool :=
  if .denied ∈ l then some false else if .unassessed ∈ l then none else some true

theorem allHold_false_iff (l : List Finding) : allHold l = some false ↔ .denied ∈ l := by
  unfold allHold
  split
  · simp [*]
  · split <;> simp [*]

/-- A fact that needs no assessment. -/
def fact (b : Bool) : Finding := if b then .established else .denied

/-! ## Who is bound -/

inductive Firm where
  /-- *Sim*: Italian investment firm. -/
  | sim
  | unionInvestmentFirm
  | thirdCountryFirm
  /-- A firm of a third country that is a bank: art. 22 treats it as one. -/
  | thirdCountryBank
  /-- *Sgr autorizzata*: Italian manager of collective savings. -/
  | authorizedSgr
  /-- *Societa' di gestione UE*. -/
  | unionManagementCompany
  /-- *GEFIA UE* and *GEFIA non UE*: managers of alternative funds. -/
  | unionFundManager
  | nonUnionFundManager
  /-- Entered in the register of art. 106 of the banking act. -/
  | financialIntermediary
  | italianBank
  | unionBank
  /-- Investment companies and partnerships under their own management, managers of venture, social, long-term and money funds. -/
  | otherManager
  | nobodyNamed
  deriving DecidableEq, Repr

/-- Whether a firm is a *soggetto abilitato*, the addressee of art. 21, paragraphs 1, 1-quater, 2-bis and 2-ter.
    `qualified`: it has the authorization, or for a firm of another member state the branch in Italy, that the definition asks for.
    [DLGS:1998:58 art. 1] «"soggetti abilitati": le Sim, le imprese di investimento UE con succursale in Italia, le imprese di
    paesi terzi autorizzate in Italia, le Sgr autorizzate, le societa' di gestione UE con succursale in Italia»
    [DLGS:1998:58 art. 1] «i GEFIA UE con succursale in Italia, i GEFIA non UE autorizzati in Italia, i GEFIA non UE autorizzati
    in uno Stato dell'UE diverso dall'Italia con succursale in Italia, nonche' gli intermediari finanziari iscritti nell'albo
    previsto dall'articolo 106 del T.U. bancario, le banche italiane e le banche UE con succursale in Italia autorizzate
    all'esercizio dei servizi o delle attivita' di investimento»
    Until `newNamesApplyFrom` the definition names the *Sgr*, *Sicav* and *Sicaf* without further words, and of the kinds of
    `otherManager` no others: `qualified` is then false for partnerships and for managers of venture, social, long-term and money funds.
    [DLGS:2026:47 art. 1] «le societa' di partenariato in gestione interna autorizzate, i gestori di ELTIF, i gestori di FCM, nonche' i
    gestori di fondi EuVECA» (words added to letter r) -/
def Firm.isAuthorizedEntity (qualified : Bool) : Firm → Bool
  | .sim | .authorizedSgr => true
  | .nobodyNamed => false
  | _ => qualified

/-- Whether paragraphs 1-bis and 1-ter of art. 21 (conflicts of interest, sound management) bind a firm. The list is shorter than that
    of the *soggetti abilitati*: it does not name firms and banks of other member states. That a third-country firm or a manager from
    outside the Union is authorized in Italy is presupposed.
    [DLGS:1998:58 art. 21] «le Sim, le imprese di paesi terzi autorizzate in Italia, le Sgr autorizzate, i GEFIA non UE
    autorizzati in Italia, gli intermediari finanziari iscritti nell'albo previsto dall'articolo 106 del Testo Unico bancario e le
    banche italiane»
    [DLGS:1998:58 art. 1] «la cui attivita' e' corrispondente a quella di un'impresa di investimento UE o di una banca UE» -/
def Firm.boundOnConflicts : Firm → Bool
  | .sim | .thirdCountryFirm | .thirdCountryBank | .authorizedSgr | .nonUnionFundManager | .financialIntermediary
  | .italianBank => true
  | _ => false

/-- A branch of a bank of another member state is an authorized entity, but paragraph 1-bis does not name it; the general duties
    of paragraph 1 remain. -/
theorem union_branch_outside_conflict_list :
    Firm.isAuthorizedEntity true .unionBank = true ∧ Firm.boundOnConflicts .unionBank = false := ⟨rfl, rfl⟩

/-- From when artt. 1(1)(r), 21(1-bis, 1-ter) and 22 name the *Sgr autorizzate*. A decree of 2026 added the second word; until this day the
    articles name the *Sgr* without it.
    [DLGS:2026:47 art. 2] «all'articolo 21, commi 1-bis e 1-ter, dopo la parola» «all'articolo 22, commi 1 e 3, dopo la parola»
    [DLGS:2026:47 art. 11] «Le disposizioni modificative della parte II, titoli II e III, del testo unico di cui al decreto
    legislativo n. 58 del 1998, e le disposizioni modificative delle relative definizioni, si applicano a partire da nove mesi
    successivi all'entrata in vigore del presente decreto»; that decree is in force since 29 April 2026, so the day is 29 January 2027. -/
def newNamesApplyFrom : Date := plainExpiry ⟨2026, 4, 29⟩ (.months 9)

/-! ## General conduct -/

/-- How a service is provided. Each is a standard to be assessed.
    [DLGS:1998:58 art. 21] «Nella prestazione dei servizi e delle attivita' di investimento e accessori i soggetti abilitati
    devono: a) comportarsi con diligenza, correttezza e trasparenza, per servire al meglio l'interesse dei clienti e per
    l'integrita' dei mercati; b) acquisire le informazioni necessarie dai clienti e operare in modo che essi siano sempre
    adeguatamente informati; c) utilizzare comunicazioni pubblicitarie e promozionali corrette, chiare e non fuorvianti; d)
    disporre di risorse e procedure, anche di controllo interno, idonee ad assicurare l'efficiente svolgimento dei servizi e delle
    attivita'.» -/
structure Conduct where
  diligentFairTransparent : Finding
  /-- The interest of the clients and the integrity of the markets: conduct that harms either is `denied`. -/
  servesClientsBest : Finding
  informationTakenFromClient : Finding
  clientAlwaysInformed : Finding
  advertisingFairAndClear : Finding
  resourcesAndProcedures : Finding
  deriving DecidableEq, Repr

def Conduct.complies (c : Conduct) : Option Bool :=
  allHold [c.diligentFairTransparent, c.servesClientsBest, c.informationTakenFromClient, c.clientAlwaysInformed,
    c.advertisingFairAndClear, c.resourcesAndProcedures]

/-! ## Conflicts of interest -/

/-- How a firm bound by paragraph 1-bis deals with a conflict between itself, its managers, employees, tied agents or connected
    persons and a client, or between two clients.
    [DLGS:1998:58 art. 21] «adottano ogni misura idonea ad identificare e prevenire o gestire i conflitti di interesse che
    potrebbero insorgere tra tali soggetti, inclusi i dirigenti, i dipendenti e gli agenti collegati o le persone direttamente o
    indirettamente connesse e i loro clienti o tra due clienti»
    [DLGS:1998:58 art. 21] «mantengono e applicano disposizioni organizzative e amministrative efficaci al fine di adottare tutte le
    misure ragionevoli volte ad evitare che i conflitti di interesse incidano negativamente sugli interessi dei loro clienti»
    [DLGS:1998:58 art. 21] «quando le disposizioni organizzative e amministrative adottate a norma della lettera b) non sono
    sufficienti ad assicurare, con ragionevole certezza, che il rischio di nuocere agli interessi dei clienti sia evitato,
    informano chiaramente i clienti, prima di agire per loro conto, della natura generale e/o delle fonti dei conflitti di
    interesse nonche' delle misure adottate per mitigare i rischi connessi»
    The same three duties hold for conflicts from payments by third parties and from the firm's own pay:
    [DLGS:1998:58 art. 21] «si applicano anche ai conflitti di interesse determinati dalla percezione» «di incentivi corrisposti da
    soggetti terzi o determinati dalle politiche di remunerazione e dalle strutture di incentivazione da loro adottate». -/
structure ConflictHandling where
  measuresToIdentifyAndPrevent : Finding
  arrangementsEffective : Finding
  /-- The arrangements ensure with reasonable certainty that no client is harmed. -/
  arrangementsSufficient : Finding
  toldClearly : Bool
  toldBeforeActing : Bool
  toldNatureOrSources : Bool
  toldMitigatingMeasures : Bool
  deriving DecidableEq, Repr

def ConflictHandling.disclosed (c : ConflictHandling) : Bool :=
  c.toldClearly && c.toldBeforeActing && c.toldNatureOrSources && c.toldMitigatingMeasures

def ConflictHandling.complies (c : ConflictHandling) : Option Bool :=
  allHold [c.measuresToIdentifyAndPrevent, c.arrangementsEffective,
    if c.disclosed then .established else c.arrangementsSufficient]

/-- Telling the client does not replace the organization: without effective arrangements the firm is in breach whatever it
    discloses. -/
theorem disclosure_is_no_substitute (c : ConflictHandling) (h : c.arrangementsEffective = .denied) :
    c.complies = some false := by
  rw [ConflictHandling.complies, allHold_false_iff, h]
  simp

/-- [DLGS:1998:58 art. 21] «svolgono una gestione indipendente, sana e prudente e adottano misure idonee a salvaguardare i diritti
    dei clienti sui beni affidati» -/
def soundManagement (independentSoundPrudent clientsRightsSafeguarded : Finding) : Option Bool :=
  allHold [independentSoundPrudent, clientsRightsSafeguarded]

/-! ## Information and consent -/

/-- [DLGS:1998:58 art. 1] «Per "formato elettronico" si intende qualsiasi supporto durevole diverso dalla carta.»
    [DLGS:1998:58 art. 1] «Per "supporto durevole" si intende qualsiasi strumento che: a) permetta al cliente di memorizzare
    informazioni a lui personalmente dirette, in modo che possano essere agevolmente recuperate per un periodo di tempo adeguato ai
    fini cui sono destinate le informazioni stesse; e b) che consenta la riproduzione inalterata delle informazioni memorizzate.» -/
inductive Medium where
  | paper
  | durableElectronic
  /-- Neither: for instance a page that the client can only look at. -/
  | notDurable
  deriving DecidableEq, Repr

/-- How prescribed information reaches a client or potential client. -/
structure Delivery where
  retail : Bool
  askedForPaper : Bool
  medium : Medium
  chargeForPaper : NatCents
  /-- The client was told that he can have the information on paper. -/
  toldOfPaper : Bool
  deriving DecidableEq, Repr

/-- Whether the information is given as prescribed. On a charge for the electronic form the paragraph is silent.
    [DLGS:1998:58 art. 21] «in formato elettronico, tranne nel caso in cui il cliente o potenziale cliente sia un investitore al
    dettaglio che ha chiesto di ricevere le informazioni su supporto cartaceo. In tale ultimo caso, le informazioni sono fornite su
    carta a titolo gratuito. I soggetti abilitati informano i clienti o potenziali clienti al dettaglio che questi ultimi hanno la
    possibilita' di ricevere le informazioni su supporto cartaceo.» -/
def Delivery.complies (d : Delivery) : Bool :=
  (if d.retail && d.askedForPaper then d.medium == .paper && d.chargeForPaper == 0 else d.medium == .durableElectronic) &&
  (!d.retail || d.toldOfPaper)

/-- Paper is lawful only for a retail client who asked for it, and only free of charge. -/
theorem paper_only_on_request (d : Delivery) (p : d.medium = .paper) (h : d.complies = true) :
    d.retail = true ∧ d.askedForPaper = true ∧ d.chargeForPaper = 0 := by
  obtain ⟨r, a, m, c, t⟩ := d
  cases r <;> cases a <;> simp_all [Delivery.complies]

/-- Whether the firm may act in its own name and for the client's account.
    [DLGS:1998:58 art. 21] «e' possibile agire in nome proprio e per conto del cliente previo consenso scritto di quest'ultimo» -/
def mayActInOwnName (consentInWriting consentBefore : Bool) : Bool := consentInWriting && consentBefore

/-! ## Products and their target market -/

/-- Whether paragraphs 2-bis and 2-ter apply; the other paragraphs of the article are not taken away.
    [DLGS:1998:58 art. 21] «non si applicano quando il servizio di investimento prestato riguarda obbligazioni con clausola make-whole
    che non hanno altri derivati incorporati o quando gli strumenti finanziari sono commercializzati o distribuiti esclusivamente
    a controparti qualificate» -/
def productRulesApply (makeWholeBond otherEmbeddedDerivative onlyEligibleCounterparties : Bool) : Bool :=
  !((makeWholeBond && !otherEmbeddedDerivative) || onlyEligibleCounterparties)

/-- What a firm does that makes instruments for sale to clients.
    [DLGS:1998:58 art. 21] «fanno si' che tali prodotti siano concepiti per soddisfare le esigenze di un determinato mercato di
    riferimento di clienti finali individuato all'interno della pertinente categoria di clienti e che la strategia di
    distribuzione degli strumenti finanziari sia compatibile con i clienti target.»
    [DLGS:1998:58 art. 21] «adottano inoltre misure ragionevoli per assicurare che lo strumento finanziario sia distribuito ai
    clienti all'interno del mercato target» -/
structure Manufacture where
  targetMarketIdentified : Bool
  designedForItsNeeds : Finding
  distributionStrategyCompatible : Finding
  reasonableMeasuresToStayInside : Finding
  deriving DecidableEq, Repr

def Manufacture.complies (m : Manufacture) (rulesApply : Bool) : Option Bool :=
  if rulesApply then allHold [fact m.targetMarketIdentified, m.designedForItsNeeds, m.distributionStrategyCompatible,
    m.reasonableMeasuresToStayInside]
  else some true

/-- What a firm does that offers or recommends an instrument, also when another one made it.
    [DLGS:1998:58 art. 21] «Il soggetto abilitato deve conoscere gli strumenti finanziari offerti o raccomandati, valutarne la
    compatibilita' con le esigenze della clientela cui fornisce servizi di investimento tenendo conto del mercato di riferimento di
    clienti finali di cui al comma 2-bis, e fare in modo che gli strumenti finanziari siano offerti o raccomandati solo quando cio'
    sia nell'interesse del cliente.» -/
structure Offer where
  knowsInstrument : Finding
  compatibilityAssessed : Bool
  targetMarketConsidered : Bool
  inClientsInterest : Finding
  deriving DecidableEq, Repr

def Offer.complies (o : Offer) (rulesApply : Bool) : Option Bool :=
  if rulesApply then allHold [o.knowsInstrument, fact o.compatibilityAssessed, fact o.targetMarketConsidered, o.inClientsInterest]
  else some true

/-- A bond with a make-whole clause leaves the product rules, but not the duty to serve the client's interest: an offer that passes
    paragraph 2-ter by the exemption can still break paragraph 1. -/
theorem exemption_leaves_general_conduct (o : Offer) (c : Conduct) (h : c.servesClientsBest = .denied) :
    o.complies (productRulesApply true false false) = some true ∧ c.complies = some false := by
  refine ⟨rfl, ?_⟩
  rw [Conduct.complies, allHold_false_iff, h]
  simp

/-! ## Research -/

/-- Whether the rules below (`Research`, `ThirdPartyResearch`) and the fine for breaking them apply. For an earlier day the printed text
    does not show what held: paragraphs 2-quinquies and 2-sexies of art. 21 were repealed by the same decree.
    [DLGS:1998:58 art. 21-bis] «il presente articolo si applica a decorrere dal 6 giugno 2026» -/
def researchRulesApply (day : Date) : Bool := decide ((⟨2026, 6, 6⟩ : Date) ≤ day)

inductive Material where
  | onInstrumentsOrIssuers
  /-- So closely tied to a sector or market that it gives a basis to value the instruments or issuers in it. -/
  | onSectorOrMarket
  /-- Recommends a strategy with a reasoned opinion on value or price, or draws original conclusions that can shape one. -/
  | onStrategy
  | tradingCommentary
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 21-bis] «La ricerca e' intesa come i servizi o i materiali di ricerca riguardanti uno o piu' strumenti finanziari
    o altri attivi, ovvero gli emittenti o i potenziali emittenti di strumenti finanziari»
    [DLGS:1998:58 art. 21-bis] «Le osservazioni sulla negoziazione e altri servizi di consulenza sulla negoziazione su misura
    intrinsecamente connessi all'esecuzione di un'operazione su strumenti finanziari non sono considerati ricerca.» -/
def Material.isResearch : Material → Bool
  | .tradingCommentary => false
  | _ => true

/-- Research used by a firm or passed on to clients. -/
structure Research where
  fairClearNotMisleading : Finding
  labelledAsResearch : Bool
  /-- All conditions of delegated regulation (EU) 2017/565. -/
  delegatedConditionsMet : Finding
  /-- Paid by the issuer, wholly or in part, and labelled as sponsored by it. -/
  labelledIssuerSponsored : Bool
  /-- Produced in line with the Union code of conduct for issuer-sponsored research. -/
  codeOfConductFollowed : Finding
  deriving DecidableEq, Repr

/-- Whether research may be used or passed on as it is. The text says that research is identifiable as such provided that the conditions
    are met; whether it must be labelled when they are met it leaves open, and the answer is then `none`. For research paid by the
    issuer it limits the label and does not say that the label must be used.
    [DLGS:1998:58 art. 21-bis] «deve essere corretta, chiara e non fuorviante. La ricerca e' chiaramente identificabile come tale o in
    termini analoghi, purche' siano soddisfatte tutte le condizioni»
    [DLGS:1998:58 art. 21-bis] «pagata, in tutto o in parte, dall'emittente e' qualificata come "ricerca sponsorizzata dall'emittente"
    solo se e' prodotta nel rispetto del codice di condotta dell'Unione europea» -/
def Research.complies (r : Research) : Option Bool :=
  allHold [r.fairClearNotMisleading,
    if r.labelledAsResearch then r.delegatedConditionsMet
    else if r.delegatedConditionsMet = .denied then .established else .unassessed,
    if r.labelledIssuerSponsored then r.codeOfConductFollowed else .established]

/-- How a firm pays third parties for execution and research. -/
inductive ResearchPayment where
  | jointly
  | separatelyFromOwnResources
  /-- From a separate research payment account that the firm controls. -/
  | separatelyFromResearchAccount
  | separatelyOtherwise
  deriving DecidableEq, Repr

/-- Research that a third party supplies to a firm. -/
structure ThirdPartyResearch where
  /-- With the way in which the total cost of research counts in the charges for investment services. -/
  agreementOnRemunerationMethod : Bool
  /-- Clients know whether execution and research are paid jointly or separately. -/
  clientsToldOfChoice : Bool
  /-- The policy on these payments is at their disposal, with the information types and, for joint payment, the handling of conflicts. -/
  policyAvailable : Bool
  /-- Quality, usability, value and contribution to better decisions; the text says on a yearly basis, not from which day. -/
  assessedYearly : Bool
  payment : ResearchPayment
  providerInExecution : Bool
  providerGroupInExecution : Bool
  deriving DecidableEq, Repr

/-- Whether the supply satisfies the duties of art. 21(1).
    [DLGS:1998:58 art. 21-bis] «soddisfa gli obblighi di cui all'articolo 21, comma 1, qualora: a) i soggetti abilitati e il
    prestatore terzo dei servizi di esecuzione e di ricerca hanno concluso un accordo per definire una metodologia di
    remunerazione»
    [DLGS:1998:58 art. 21-bis] «i soggetti abilitati informano i propri clienti della loro scelta di pagare congiuntamente o
    separatamente i servizi di esecuzione e di ricerca e mettono a loro disposizione la relativa politica»
    [DLGS:1998:58 art. 21-bis] «valutano su base annuale la qualita', l'utilizzabilita' e il valore della ricerca utilizzata»
    [DLGS:1998:58 art. 21-bis] «1) pagamenti diretti da parte del soggetto abilitato sulla base delle proprie risorse; 2) pagamenti
    effettuati da un conto di pagamento per la ricerca separato controllato dal soggetto abilitato»
    A provider outside execution, alone and with its group, needs only the yearly assessment:
    [DLGS:1998:58 art. 21-bis] «da un prestatore di servizi di ricerca che non e' coinvolto in servizi di esecuzione e non fa parte di
    un gruppo di servizi finanziari in cui sia compreso un soggetto abilitato che offre servizi di esecuzione o di
    intermediazione» «In tali casi, il soggetto abilitato deve soddisfare il requisito di cui al comma 2, lettera c)».
    Reading adopted: without the conditions the duties are not satisfied; the sentence just quoted calls the condition of letter c) a
    requirement that must be met. The other reading, which the word «qualora» allows for the rest of paragraph 2, is that the conditions
    are one way to satisfy the duties, and that a supply without them is judged by art. 21(1) alone. -/
def ThirdPartyResearch.complies (r : ThirdPartyResearch) : Bool :=
  r.assessedYearly && ((!r.providerInExecution && !r.providerGroupInExecution) ||
    (r.agreementOnRemunerationMethod && r.clientsToldOfChoice && r.policyAvailable && r.payment != .separatelyOtherwise))

/-- No kind of provider and no way of payment saves the yearly assessment. -/
theorem yearly_assessment_always (r : ThirdPartyResearch) (h : r.complies = true) : r.assessedYearly = true := by
  simp only [ThirdPartyResearch.complies, Bool.and_eq_true] at h
  exact h.1

/-! ## Assets of the clients -/

inductive Asset where
  | instruments
  | money
  deriving DecidableEq, Repr

/-- Whether art. 22 names a firm other than a bank, and whether it treats it as a bank.
    [DLGS:1998:58 art. 22] «dalla Sim, dall'impresa di investimento UE, dall'impresa di paesi terzi diversa dalla banca, dalla Sgr
    autorizzata, dalla societa' di gestione UE, dai GEFIA UE o dagli intermediari finanziari iscritti nell'albo previsto
    dall'articolo 106 del T.U. bancario»
    [DLGS:1998:58 art. 1] «"banca dell'Unione europea" o "banca UE": la banca avente sede legale e amministrazione centrale in un
    medesimo Stato dell'Unione europea diverso dall'Italia» -/
def Firm.holdsAsNonBank : Firm → Bool
  | .sim | .unionInvestmentFirm | .thirdCountryFirm | .authorizedSgr | .unionManagementCompany | .unionFundManager
  | .financialIntermediary => true
  | _ => false

def Firm.isBank : Firm → Bool
  | .italianBank | .unionBank | .thirdCountryBank => true
  | _ => false

/-- Whether what the firm holds for a client is separate from its own assets and from those of the other clients. `none`: the article
    does not name the case; for a bank it names the instruments and not the money.
    [DLGS:1998:58 art. 22] «gli strumenti finanziari e le somme di denaro dei singoli clienti, a qualunque titolo detenuti»
    [DLGS:1998:58 art. 22] «nonche' gli strumenti finanziari dei singoli clienti a qualsiasi titolo detenuti dalla banca,
    costituiscono patrimonio distinto a tutti gli effetti da quello dell'intermediario e da quello degli altri clienti» -/
def separateAssets (f : Firm) (a : Asset) : Option Bool :=
  if f.holdsAsNonBank || (f.isBank && a == .instruments) then some true else none

inductive CreditorOf where
  | firm
  | depositaryOrSubDepositary
  | otherClient
  /-- The client himself, who owns part of what is held. -/
  | thisClient
  deriving DecidableEq, Repr

/-- What a creditor can take of separate assets, of which `owned` belong to the client.
    [DLGS:1998:58 art. 22] «Su tale patrimonio non sono ammesse azioni dei creditori dell'intermediario o nell'interesse degli stessi,
    ne' quelle dei creditori dell'eventuale depositario o sub-depositario o nell'interesse degli stessi. Le azioni dei creditori
    dei singoli clienti sono ammesse nei limiti del patrimonio di proprieta' di questi ultimi.» -/
def withinReach (owned claim : NatCents) : CreditorOf → NatCents
  | .thisClient => min owned claim
  | _ => 0

/-- Whether a depositary or sub-depositary can set off its claims against the firm (or the depositary) on accounts of clients'
    instruments or money; `clientsAccount`: it is such an account. `none`: another account. That an agreement is void the paragraph
    does not say, only that it cannot be made.
    [DLGS:1998:58 art. 22] «non operano le compensazioni legale e giudiziale e non puo' essere pattuita la compensazione
    convenzionale rispetto ai crediti vantati dal depositario o dal sub-depositario nei confronti dell'intermediario o del
    depositario» -/
def setOffOperates (clientsAccount : Bool) : Option Bool := if clientsAccount then some false else none

/-- Whether the firm breaks art. 22 by using what it holds for a client. `inOwnOrThirdInterest`: the use serves the firm or third
    persons. `none`: a bank that uses money, of which the paragraph does not speak, or a firm that it does not name.
    [DLGS:1998:58 art. 22] «Salvo consenso scritto dei clienti, la Sim, l'impresa di investimento UE, l'impresa di paesi terzi
    diversa dalla banca, la Sgr autorizzata, la societa' di gestione UE, il GEFIA UE, l'intermediario finanziario iscritto
    nell'albo previsto dall'articolo 106 del T.U. bancario e la banca non possono utilizzare, nell'interesse proprio o di terzi, gli
    strumenti finanziari di pertinenza dei clienti»
    [DLGS:1998:58 art. 22] «non possono utilizzare, nell'interesse proprio o di terzi, le disponibilita' liquide degli investitori,
    da esse detenute a qualsiasi titolo» -/
def forbiddenUse (f : Firm) (a : Asset) (inOwnOrThirdInterest writtenConsent : Bool) : Option Bool :=
  match a with
  | .instruments => if f.holdsAsNonBank || f.isBank then some (inOwnOrThirdInterest && !writtenConsent) else none
  | .money => if f.holdsAsNonBank then some inOwnOrThirdInterest else none

/-- FINDING: for a firm that is no bank, the written consent of the client makes the use of his securities lawful, but art. 22 has no such
    exception for the use of his money: it stands in the sentence on instruments only. -/
theorem consent_does_not_free_money (f : Firm) (h : f.holdsAsNonBank = true) :
    forbiddenUse f .instruments true true = some false ∧ forbiddenUse f .money true true = some true := by
  simp [forbiddenUse, h]

/-! ## Crimes -/

inductive Service where
  | portfolioManagement
  | collectiveManagement
  /-- Custody of the instruments and money of a fund. -/
  | custodyOfFund
  | otherInvestmentService
  deriving DecidableEq, Repr

/-- What the two crimes have in common. Both step back before a graver crime. -/
structure HarmfulAct where
  service : Service
  breaksConflictRules : Bool
  breaksSeparationOfAssets : Bool
  harmsInvestors : Bool
  aimsAtUnjustProfit : Bool
  graverCrime : Bool
  deriving DecidableEq, Repr

def HarmfulAct.common (a : HarmfulAct) : Bool := a.harmsInvestors && a.aimsAtUnjustProfit && !a.graverCrime

/-- *Gestione infedele*.
    [DLGS:1998:58 art. 167] «Salvo che il fatto costituisca reato piu' grave, chi, nella prestazione del servizio di gestione di
    portafogli […] o del servizio di gestione collettiva del risparmio, in violazione delle disposizioni regolanti i conflitti di
    interesse, pone in essere operazioni che arrecano danno agli investitori, al fine di procurare a se' o ad altri un ingiusto
    profitto» -/
def HarmfulAct.unfaithfulManagement (a : HarmfulAct) : Bool :=
  a.common && a.breaksConflictRules && (a.service == .portfolioManagement || a.service == .collectiveManagement)

/-- *Confusione di patrimoni*.
    [DLGS:1998:58 art. 168] «Salvo che il fatto costituisca reato piu' grave, chi, nell'esercizio di servizi o attivita' di investimento
    o di gestione collettiva del risparmio, ovvero nella custodia degli strumenti finanziari e delle disponibilita' liquide di un
    OICR, al fine di procurare a se' o ad altri un ingiusto profitto, viola le disposizioni concernenti la separazione patrimoniale
    arrecando danno agli investitori» -/
def HarmfulAct.confusionOfAssets (a : HarmfulAct) : Bool := a.common && a.breaksSeparationOfAssets

/-- A breach of the rules on conflicts that harms nobody, or outside the two management services, is no crime of art. 167. The
    administrative fine of art. 190 does not name harm among its conditions (see `fined` for breaches that are not relevant). -/
theorem conflict_without_harm_no_crime (a : HarmfulAct)
    (h : a.harmsInvestors = false ∨ a.service = .otherInvestmentService) : a.unfaithfulManagement = false := by
  rcases h with h | h <;> simp [HarmfulAct.unfaithfulManagement, HarmfulAct.common, h]

/-- Penalty raised to the double, but not above the limit of the code for its kind; a penalty that is above it already stays. -/
def doubledWithin (limit penalty : Nat) : Nat := max penalty (min (2 * penalty) limit)

/-- Least and greatest arrest in months, for either crime.
    [DLGS:1998:58 art. 167] «e' punito con l'arresto da sei mesi a tre anni e con l'ammenda da lire dieci milioni a lire duecento
    milioni»
    [DLGS:1998:58 art. 168] «e' punito con l'arresto da sei mesi a tre anni e con l'ammenda da lire dieci milioni a lire duecento
    milioni»
    [L:2005:262 art. 39] «Le pene previste» «dal testo unico di cui al decreto legislativo 24 febbraio 1998, n. 58» «sono raddoppiate entro
    i limiti posti per ciascun tipo di pena dal libro I, titolo II, capo II, del codice penale»
    [RD:1930:1398 art. 25] «La pena dell'arresto si estende da cinque giorni a tre anni» -/
def arrestMonths : Nat × Nat := (doubledWithin 36 6, doubledWithin 36 36)

/-- Least and greatest fine (*ammenda*) in whole euros, beside the arrest.
    [RD:1930:1398 art. 26] «non inferiore a euro 20 ne' superiore a euro 10.000»
    Two readings adopted. The greatest fine, above that limit before any doubling, stays as art. 167 prints it; the other reading is that
    the limit cuts it to 10 000 euros. And the limit is the one of today, although art. 26 has these words only since 8 August 2009, after
    the law of 2005; the other reading takes the limit of 2005, which the printed text does not show, and the least fine may then be
    another. Lire are converted as in `CorporateLiability.toEuros`. -/
def fineEuros : Nat × Nat :=
  (doubledWithin 10000 (CorporateLiability.toEuros 10000000), doubledWithin 10000 (CorporateLiability.toEuros 200000000))

/-- FINDING: the penalties printed in artt. 167 and 168 are not those that apply. The law of 2005 doubles them, but in the
    readings adopted for `fineEuros` only the lower ends move: arrest from one year instead of six months, still up to three years. -/
theorem doubling_moves_only_the_floor : arrestMonths = (12, 36) ∧ fineEuros = (10000, 103291) := by decide

/-! ## Administrative fines -/

/-- Provisions treated here and in `InvestmentContracts.lean`. -/
inductive Provision where
  | conduct                    -- art. 21
  | research                   -- art. 21-bis
  | separateAssets             -- art. 22
  | writtenContract            -- art. 23(1)
  | priceByUsage               -- art. 23(2)
  | titleTransferCollateral    -- art. 23(4-bis)
  | portfolioRules             -- art. 24(1)
  | portfolioInducements       -- art. 24(1-bis)
  | advice                     -- art. 24-bis
  | tradingMarkets             -- art. 25
  | bankProducts               -- art. 25-bis
  | insuranceProducts          -- art. 25-ter
  | lowDenominationBonds       -- art. 25-quater
  | banksAbroad                -- art. 29
  | joiningSettlement          -- art. 32-ter
  deriving DecidableEq, Repr

inductive Offender where
  | authorizedEntity
  | bankWithoutInvestmentAuthorization
  | insuranceDistributor
  /-- A company or body that had to join the settlement of disputes, advice companies included. -/
  | otherEntity
  /-- An independent adviser who is a natural person. -/
  | independentAdviser
  deriving DecidableEq, Repr

/-- Greatest fine when the gain from the breach is above it: twice the gain. A gain equal to it changes nothing. See `entityFine`. -/
def raised (greatest : NatCents) (advantage : Option NatCents) : NatCents :=
  if greatest < advantage.getD 0 then 2 * advantage.getD 0 else greatest

/-- Least and greatest fine for an entity. `turnover`: `none` if it cannot be determined. `advantage`: gain from the breach, `none` if it
    cannot be determined.
    [DLGS:1998:58 art. 190] «la sanzione amministrativa pecuniaria da euro trentamila fino a euro cinque milioni, ovvero fino al dieci per
    cento del fatturato, quando tale importo e' superiore a euro cinque milioni e il fatturato e' determinabile»
    [DLGS:1998:58 art. 190] «Si applica l'articolo 187-quinquiesdecies, comma 1-quater.»
    [DLGS:1998:58 art. 187-quinquiesdecies] «superiore ai limiti massimi indicati nel presente articolo, la sanzione amministrativa
    pecuniaria e' elevata fino al doppio dell'ammontare del vantaggio ottenuto, purche' tale ammontare sia determinabile»
    Reading adopted: the limits meant are those of art. 190 where that article refers to the rule.
    The amounts are not raised to the fivefold: [DLGS:2015:72 art. 6] «Alle sanzioni amministrative previste dal decreto
    legislativo 24 febbraio 1998, n. 58, non si applica l'articolo 39, comma 3, della legge 28 dicembre 2005, n. 262.» -/
def entityFine (turnover advantage : Option NatCents) : NatCents × NatCents :=
  (euros 30000, raised (max (euros 5000000) (applyBpsFloor (turnover.getD 0) 1000)) advantage)

/-- Fine for a natural person who has not joined the settlement of disputes.
    [DLGS:1998:58 art. 32-ter] «alle persone fisiche di cui all'articolo 18-bis si applicano le sanzioni di cui all'articolo
    187-quinquiesdecies, comma 1-bis»
    [DLGS:1998:58 art. 187-quinquiesdecies] «da euro diecimila fino a euro cinque milioni»
    Reading adopted, for entities too (`fineRange`): the increase for a large advantage is not applied, since art. 32-ter refers to
    paragraph 1-bis and to art. 190(1), not to paragraph 1-quater or art. 190(3). The other reading is that it comes with the amounts it raises. -/
def adviserFine : NatCents × NatCents := (euros 10000, euros 5000000)

/-- Whether the breach of a provision by this offender is fined under artt. 32-ter and 190; `none`: these articles do not say. A clause on
    prices by usage is meant in a contract for investment services: in one on products of banks art. 23 applies through art. 25-bis, which
    art. 190 names whole, so that it is a case of `bankProducts`. That the act is no crime of unauthorized business is presupposed:
    [DLGS:1998:58 art. 190] «Salvo che il fatto costituisca reato ai sensi
    dell'articolo 166».
    [DLGS:1998:58 art. 190] «per la mancata osservanza degli articoli 6» «21; 21-bis; 22; 23, commi 1 e 4-bis; 24, commi 1 e 1-bis; 24-bis;
    25; 25-bis» «29;» «ovvero delle disposizioni generali o particolari emanate in base ai medesimi articoli»
    [DLGS:1998:58 art. 190] «a) alle banche non autorizzate alla prestazione di servizi o di attivita' di investimento, nel caso in cui non
    osservino le disposizioni dell'articolo 25-bis» «b) ai soggetti abilitati alla distribuzione assicurativa, nel caso in cui non
    osservino le disposizioni previste dall'articolo 25-ter, commi 1 e 2»
    [DLGS:1998:58 art. 190] «La Consob applica nei confronti dei soggetti abilitati la sanzione prevista dal comma 1 per l'inosservanza
    dell'articolo 25-quater.»
    [DLGS:1998:58 art. 32-ter] «In caso di mancata adesione, alle societa' e agli enti si applicano le sanzioni di cui all'articolo 190,
    comma 1»
    Not yet applied in 2026: [DLGS:1998:58 art. 194.1] «Le sanzioni amministrative previste dal presente decreto si applicano quando le
    violazioni rivestono carattere rilevante secondo quanto stabilito con regolamento»; relevant in any case is only a breach with a fine
    «superiore nel minimo a trentamila euro», which the least fine of art. 190 is not. This applies «a partire dal nono mese successivo
    dalla data di entrata in vigore del presente decreto», 7 August 2026, to proceedings begun after that, also on earlier breaches. -/
def fined : Offender → Provision → Option Bool
  | _, .joiningSettlement => some true
  | .authorizedEntity, .priceByUsage => some false
  | .authorizedEntity, .insuranceProducts => none
  | .authorizedEntity, _ => some true
  | .bankWithoutInvestmentAuthorization, .bankProducts => some true
  | .insuranceDistributor, .insuranceProducts => some true
  | _, _ => none

/-- Range of the fine; `none`: no fine, or none that these articles name. -/
def fineRange (o : Offender) (p : Provision) (turnover advantage : Option NatCents) : Option (NatCents × NatCents) :=
  if fined o p = some true then
    some (if o = .independentAdviser then adviserFine
      else entityFine turnover (if p = .joiningSettlement then none else advantage))
  else none

/-- FINDING: in a contract for investment services a clause that leaves the price to usage is void and nothing is due under it, but art. 190
    has no fine for it: it names paragraphs 1 and 4-bis of art. 23 and passes over paragraph 2. In a contract on a structured deposit or
    another product of a bank the same clause is fined, because art. 190 names art. 25-bis whole, which makes art. 23 apply. -/
theorem price_by_usage_not_fined (p : Provision) : fined .authorizedEntity p = some false ↔ p = .priceByUsage := by
  cases p <;> decide

/-- The share of turnover counts only above 50 million euros; a turnover that cannot be determined is treated like a small one. -/
theorem turnover_threshold (t : NatCents) :
    (t ≤ euros 50000000 → entityFine (some t) none = entityFine none none) ∧
    (entityFine none none).2 ≤ (entityFine (some t) none).2 := by
  simp only [entityFine, raised, applyBpsFloor, euros, NatCents, Option.getD_some, Option.getD_none, Nat.not_lt_zero, ite_false,
    Prod.mk.injEq, true_and] at *
  omega

end ItalianLaw.Business.InvestmentServices
