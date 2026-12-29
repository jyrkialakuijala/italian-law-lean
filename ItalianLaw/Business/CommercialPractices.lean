import ItalianLaw.Business.Consumers

/-!
# Unfair commercial practices

What a trader may not do when he promotes, sells or supplies a product, financial services and insurance included: the general ban,
misleading actions and omissions, aggressive practices, the two lists of practices unfair in any case, penalties and remedies.
*Codice del consumo* (D.Lgs. 206/2005), artt. 18–27-quater.

    COVERS DLGS:2005:206 18-27
    LEFT OUT DLGS:2005:206 18: definitions other than consumer, micro-enterprise, material distortion and environmental claims
    LEFT OUT DLGS:2005:206 27: investigation, urgent measures, commitments, media, orders to network providers, appeal; fine in Consumers.lean
    LEFT OUT DLGS:2005:206 27-bis: how codes of conduct are written and kept; only the duty to inform consumers is modelled
    LEFT OUT DLGS:2005:206 27-ter, 27-quater: agreed recourse to the body of a code of conduct, and reports to the ministry
    LEFT OUT DLGS:2005:209 120-quinquies: only its paragraph 7, which saves this code; the rest is in InsuranceDistribution.lean

An unfair practice is forbidden and fined; these articles do not say that the contract is void (`contractRules`). For advertising of
insurance see `InsuranceDistribution.communicationOk`, for online interfaces of financial services `DistanceFinancialServices.Interface`.
-/

namespace ItalianLaw.Business.CommercialPractices

open ItalianLaw.Core

/-- Requirements that must all be met: one that fails is enough to deny. -/
def allMet (xs : List (Option Bool)) : Option Bool :=
  if some false ∈ xs then some false else if none ∈ xs then none else some true

/-- An assessment as an answer; `none` while nobody has made it. -/
def met (f : Finding) : Option Bool := f.decide true false

/-! ## Scope -/

/-- Whom the practice addresses. -/
inductive Addressee where
  | consumer
  /-- Any other business, by number of persons, yearly turnover and balance sheet total. -/
  | business (persons : Nat) (turnover balance : NatCents)
  deriving DecidableEq, Repr

/-- [DLGS:2005:206 art. 18] «occupando meno di dieci persone e realizzando un fatturato annuo oppure un totale di bilancio annuo non
    superiori a due milioni di euro» -/
def Addressee.isMicro : Addressee → Bool
  | .consumer => false
  | .business persons turnover balance =>
      decide (persons < 10) && (decide (turnover ≤ euros 2000000) || decide (balance ≤ euros 2000000))

/-- Whether these rules protect the addressee. `advertising`: the complaint is about misleading or unlawful comparative advertising.
    [DLGS:2005:206 art. 19] «poste in essere prima, durante e dopo un'operazione commerciale relativa a un prodotto», «nonche' alle pratiche
    commerciali scorrette tra professionisti e microimprese. Per le microimprese la tutela in materia di pubblicita' ingannevole e di
    pubblicita' comparativa illecita e' assicurata in via esclusiva dal decreto legislativo 2 agosto 2007, n.145.» -/
def Addressee.protected (a : Addressee) (advertising : Bool) : Bool :=
  a == .consumer || (a.isMicro && !advertising)

/-- Nine persons and two million euros are still a micro-enterprise; a tenth person ends the protection. -/
theorem micro_limits :
    (Addressee.business 9 (euros 2000000) (euros 5000000)).protected false = true ∧
    (Addressee.business 10 (euros 2000000) (euros 2000000)).protected false = false ∧
    (Addressee.business 9 (euros 2000000) (euros 2000000)).protected true = false := by decide

/-- Whether this title decides the point. `specialRuleConflicts`: a rule of the Union, or the Italian one that carries it out, governs that
    aspect of unfair practices and conflicts with this title.
    [DLGS:2005:206 art. 19] «In caso di contrasto, le disposizioni contenute in direttive o in altre disposizioni comunitarie e nelle
    relative norme nazionali di recepimento che disciplinano aspetti specifici delle pratiche commerciali scorrette prevalgono sulle
    disposizioni del presente titolo», «non e' applicabile in materia di certificazione e di indicazioni concernenti il titolo degli
    articoli in metalli preziosi» -/
def titleDecides (specialRuleConflicts finenessOfPreciousMetals : Bool) : Bool := !specialRuleConflicts && !finenessOfPreciousMetals

/-- What an unfair practice does to the contract under this title. -/
inductive ContractEffect where
  /-- Left to the general rules on formation, validity and effects of contracts. -/
  | leftToContractLaw
  deriving DecidableEq, Repr

/-- [DLGS:2005:206 art. 19] «Il presente titolo non pregiudica: a) l'applicazione delle disposizioni normative in materia contrattuale, in
    particolare delle norme sulla formazione, validita' od efficacia del contratto» -/
def contractRules (_unfair : Bool) : ContractEffect := .leftToContractLaw

/-! ## The general ban -/

/-- Whose average member is the measure of a practice. -/
inductive Measure where
  | averageConsumer | averageOfTargetGroup | averageOfVulnerableGroup
  deriving DecidableEq, Repr

/-- `aimedAtGroup`: directed at a certain group. `onlyVulnerableAffected`: apt to distort only the behaviour of a clearly identifiable
    group that is vulnerable through infirmity, age or credulity; `foreseeable`: the trader could reasonably foresee it, and it is for him
    to prove that he could not.
    [DLGS:2005:206 art. 20] «del consumatore medio che essa raggiunge o al quale e' diretta o del membro medio di un gruppo qualora la
    pratica commerciale sia diretta a un determinato gruppo di consumatori», «solo di un gruppo di consumatori chiaramente individuabile,
    particolarmente vulnerabili alla pratica o al prodotto cui essa si riferisce a motivo della loro infermita' mentale o fisica, della
    loro eta' o ingenuita', in un modo che il professionista poteva ragionevolmente prevedere, sono valutate nell'ottica del membro medio
    di tale gruppo»
    [DLGS:2005:206 art. 27] «Incombe, in ogni caso, al professionista l'onere di provare, con allegazioni fattuali, che egli non poteva
    ragionevolmente prevedere l'impatto della pratica commerciale sui consumatori» -/
def measure (aimedAtGroup onlyVulnerableAffected foreseeable : Bool) : Measure :=
  if onlyVulnerableAffected && foreseeable then .averageOfVulnerableGroup
  else if aimedAtGroup then .averageOfTargetGroup else .averageConsumer

/-- Whether a practice is unfair under the general clause. All three are assessments, the last made from the point of view given by
    `measure`. `commonExaggeration`: common and lawful advertising that exaggerates or is not meant to be taken literally. A practice that
    is untrue but cannot appreciably distort the behaviour of consumers: `none`, since the word *falsa* can be
    read as "untrue", which would then be enough, or as "distorts", which would not.
    [DLGS:2005:206 art. 20] «Le pratiche commerciali scorrette sono vietate. 2. Una pratica commerciale e' scorretta se e' contraria alla
    diligenza professionale, ed e' falsa o idonea a falsare in misura apprezzabile il comportamento economico»; a common exaggeration in
    advertising is not caught: [DLGS:2005:206 art. 20] «E' fatta salva la pratica pubblicitaria comune e legittima consistente in
    dichiarazioni esagerate o in dichiarazioni che non sono destinate ad essere prese alla lettera.» -/
def unfairInGeneral (commonExaggeration : Bool) (againstDiligence untrue distorts : Finding) : Option Bool :=
  if commonExaggeration then some false
  else allMet [met againstDiligence, if distorts == .denied && untrue != .denied then none else met distorts]

/-- Under the general clause, not under the lists, a practice in keeping with professional diligence is not unfair, whatever its effect. -/
theorem diligent_not_unfair (e : Bool) (u d : Finding) : unfairInGeneral e .denied u d = some false := by
  cases e <;> cases u <;> cases d <;> decide

/-! ## Misleading actions -/

/-- Whether a rule marked with the change of 2026 holds on that day.
    [DLGS:2005:206 art. 21] «Le disposizioni del presente decreto si applicano a decorrere dal 27 settembre 2026» -/
def greenRulesApply (day : Date) : Bool := decide ((⟨2026, 9, 27⟩ : Date) ≤ day)

/-- Whether a statement or presentation is a misleading action. `listedPoint`: it concerns one of the points of letters a) to g):
    existence, features, risks, commitments, price, need of repair, qualities of the trader, rights of the consumer. `affectsDecision`: it
    leads or can lead the average consumer to a decision that he would not have taken; this is needed also when the statement is untrue.
    An untrue statement on another point is `none`: the list can be read with both halves of the sentence, or with the second alone.
    `some false` means only that paragraph 1 does not apply.
    [DLGS:2005:206 art. 21] «che contiene informazioni non rispondenti al vero o, seppure di fatto corretta, in qualsiasi modo, anche nella
    sua presentazione complessiva, induce o e' idonea ad indurre in errore il consumatore medio riguardo ad uno o piu' dei seguenti
    elementi e, in ogni caso, lo induce o e' idonea a indurlo ad assumere una decisione di natura commerciale che non avrebbe altrimenti
    preso», «i vantaggi, i rischi», «d) il prezzo o il modo in cui questo e' calcolato o l'esistenza di uno specifico vantaggio quanto al
    prezzo», «g) i diritti del consumatore» -/
def misleadingStatement (untrue : Bool) (deceives : Finding) (listedPoint : Bool) (affectsDecision : Finding) : Option Bool :=
  allMet [
    if untrue then (if listedPoint then some true else none) else if listedPoint then met deceives else some false,
    met affectsDecision]

/-- True statements are not safe: what counts is the whole presentation. -/
theorem true_but_misleading : misleadingStatement false .established true .established = some true := by decide

/-- Practices that mislead if, in the case at hand, they can change the consumer's decision. -/
inductive Contextual where
  /-- Confusion with a competitor's products or signs, unlawful comparative advertising included. -/
  | confusion
  /-- Breach of a firm and verifiable commitment of a code of conduct by which the trader says he is bound. -/
  | codeBroken
  /-- A good marketed as identical to that sold in other Member States, though significantly different without legitimate and objective
  reasons. -/
  | dualQuality
  /-- Claim on future environmental performance without a public, verifiable plan checked by an independent third person. -/
  | futureEnvironmentalClaim
  /-- Irrelevant elements that do not come from the product or the business, advertised as advantages. -/
  | irrelevantAdvantage
  deriving DecidableEq, Repr

/-- `none` for the last two before 27 September 2026: not yet on this list, though the general rules may still catch them.
    [DLGS:2005:206 art. 21] «a) una qualsivoglia attivita' di commercializzazione del prodotto che ingenera confusione», «ove si tratti di
    un impegno fermo e verificabile», «salvo laddove cio' sia giustificato da fattori legittimi e oggettivi», «senza includere impegni
    chiari, oggettivi, pubblicamente disponibili e verificabili», «di elementi irrilevanti che non derivano dalle caratteristiche del
    prodotto o dell'impresa» -/
def Contextual.misleading (c : Contextual) (day : Date) (affectsDecision : Finding) : Option Bool :=
  if (c == .futureEnvironmentalClaim || c == .irrelevantAdvantage) && !greenRulesApply day then none else met affectsDecision

/-- Whether a lender who asks for a policy or an account when it grants a *mutuo* is caught by art. 21(3-bis): only if the client is
    obliged, and to a policy issued by that same lender or an account with it. `false` is not a licence: the other rules of this title
    still apply. The insurance code leaves this rule untouched ([DLGS:2005:209 art. 120-quinquies] «Sono fatte salve le previsioni del
    Codice del Consumo»).
    [DLGS:2005:206 art. 21] «E' considerata scorretta la pratica commerciale di una banca, di un istituto di credito o di un intermediario
    finanziario che, ai fini della stipula di un contratto di mutuo, obbliga il cliente alla sottoscrizione di una polizza assicurativa
    erogata dalla medesima banca, istituto o intermediario ovvero all'apertura di un conto corrente presso la medesima banca, istituto o
    intermediario.» -/
def mortgageTying (obliged ownPolicy accountWithLender : Bool) : Bool := obliged && (ownPolicy || accountWithLender)

/-- Practices that art. 21 calls unfair without asking what they do to the consumer's decision. -/
inductive Direct where
  /-- Products that can endanger health and safety, without saying so in a way that makes consumers neglect ordinary prudence. -/
  | dangerNotTold
  /-- `mortgageTying`. -/
  | mortgageTying
  /-- It can reach children and adolescents and may threaten their safety, even indirectly. -/
  | minorsAtRisk
  /-- Extra charge for completing an electronic transaction with a supplier of goods or services. -/
  | electronicSurcharge
  deriving DecidableEq, Repr

/-- Least fine by practice; the greatest is `Consumers.ordinaryFine`. The higher minimum names paragraphs 3 and 4, not 3-bis and 4-bis.
    [DLGS:2005:206 art. 21] «omette di darne notizia in modo da indurre i consumatori a trascurare le normali regole di prudenza e
    vigilanza», «in quanto suscettibile di raggiungere bambini ed adolescenti, puo', anche indirettamente, minacciare la loro sicurezza»,
    «che richieda un sovrapprezzo dei costi per il completamento di una transazione elettronica»
    [DLGS:2005:206 art. 27] «Nel caso di pratiche commerciali scorrette ai sensi dell'articolo 21, commi 3 e 4, la sanzione non puo' essere
    inferiore a 50.000 euro.» -/
def leastFine : Option Direct → NatCents
  | some .dangerNotTold | some .minorsAtRisk => euros 50000
  | _ => Consumers.ordinaryFine.1

/-- A tied mortgage has the ordinary minimum, a tenth of that for dangers not told. -/
theorem least_fines : leastFine (some .mortgageTying) = euros 5000 ∧ leastFine (some .dangerNotTold) = 10 * leastFine none := by decide

/-! ## Misleading omissions -/

/-- How relevant information is missing. -/
inductive Lack where
  | omitted
  /-- Hidden, or given in an obscure, incomprehensible, ambiguous or untimely way. -/
  | obscureOrLate
  /-- The commercial intent is not shown and is not evident from the context. -/
  | intentHidden
  | nothing
  deriving DecidableEq, Repr

/-- Whether an omission misleads. `relevant`: the average consumer needs the information for an informed decision; for some points the law
    says so itself (`invitationInfoDue`, `alwaysRelevant`). Limits of space or time and what the trader offered by other means enter that
    assessment.
    [DLGS:2005:206 art. 22] «omette informazioni rilevanti di cui il consumatore medio ha bisogno in tale contesto per prendere una
    decisione consapevole di natura commerciale e induce o e' idonea ad indurre in tal modo il consumatore medio ad assumere una
    decisione», «occulta o presenta in modo oscuro, incomprensibile, ambiguo o intempestivo le informazioni rilevanti», «o non indica
    l'intento commerciale della pratica stessa qualora questi non risultino gia' evidente dal contesto», «si tiene conto di dette
    restrizioni e di qualunque misura adottata dal professionista» -/
def omissionMisleads (l : Lack) (relevant affectsDecision : Finding) : Option Bool :=
  match l with
  | .nothing => some false
  | .intentHidden => met affectsDecision
  | _ => allMet [met relevant, met affectsDecision]

/-- Fine print that arrives after the signature is judged like silence. -/
theorem late_is_like_omitted (r a : Finding) : omissionMisleads .obscureOrLate r a = omissionMisleads .omitted r a := rfl

/-- Points of an invitation to purchase: a communication with features and price from which the consumer can buy. -/
inductive Point where
  | mainFeatures | traderAndAddress | priceWithTaxesAndExtras
  /-- Payment, delivery and performance, if they differ from what professional diligence asks. -/
  | unusualTerms
  /-- Right of withdrawal or termination, where there is one. -/
  | withdrawalRight
  /-- On an online marketplace: whether the third person who offers is a trader. -/
  | sellerIsTrader
  deriving DecidableEq, Repr

/-- Points relevant by law in an invitation to purchase, unless evident from the context.
    [DLGS:2005:206 art. 22] «qualora non risultino gia' evidenti dal contesto: a) le caratteristiche principali del prodotto», «b)
    l'indirizzo geografico e l'identita' del professionista», «c) il prezzo comprensivo delle imposte o, se la natura del prodotto comporta
    l'impossibilita' di calcolare ragionevolmente il prezzo in anticipo, le modalita' di calcolo del prezzo e, se del caso, tutte le spese
    aggiuntive», «d) le modalita' di pagamento, consegna ed esecuzione qualora esse siano difformi dagli obblighi imposti dalla diligenza
    professionale; e) l'esistenza di un diritto di recesso», «e-bis) per i prodotti offerti su mercati online» -/
def invitationInfoDue (evident : List Point) (unusual withdrawal marketplace : Bool) : List Point :=
  ([Point.mainFeatures, .traderAndAddress, .priceWithTaxesAndExtras] ++ (if unusual then [Point.unusualTerms] else []) ++
    (if withdrawal then [Point.withdrawalRight] else []) ++ (if marketplace then [Point.sellerIsTrader] else [])).filter
      fun p => decide (p ∉ evident)

/-- Services on which certain information is relevant by law. -/
inductive Service where
  /-- Search among products of different sellers: main parameters of the ranking and their weight. Not for online search engines. -/
  | searchResults (searchEngine : Bool)
  /-- Access to reviews: whether and how it is made sure that they come from real buyers or users. -/
  | reviews
  /-- Comparison of products with information on environment, durability and the like: method, products, suppliers, updating. -/
  | environmentalComparison
  /-- Duties of information on commercial communications that the law of the Union provides for. -/
  | unionInformationDuty
  deriving DecidableEq, Repr

/-- [DLGS:2005:206 art. 22] «in merito ai parametri principali che determinano la classificazione dei prodotti», «Il presente comma non si
    applica ai fornitori di motori di ricerca online», «gli obblighi di informazione, previsti dal diritto comunitario, connessi alle
    comunicazioni commerciali», «se e in che modo il professionista garantisce che le recensioni pubblicate provengano da consumatori che
    hanno effettivamente acquistato o utilizzato il prodotto», «le informazioni sul metodo di raffronto, sui prodotti raffrontati e sui
    fornitori» -/
def Service.alwaysRelevant (s : Service) (day : Date) : Bool :=
  match s with
  | .searchResults searchEngine => !searchEngine
  | .reviews | .unionInformationDuty => true
  | .environmentalComparison => greenRulesApply day

/-- Whether the advertised fare of a shipping company is lawful: one price that includes everything.
    [DLGS:2005:206 art. 22-bis] «dovendo la compagnia marittima pubblicizzare un unico prezzo che includa tutte queste voci» -/
def shippingFareOk (onePriceWithAllCharges : Bool) : Bool := onePriceWithAllCharges

/-! ## Practices misleading in any case -/

/-- The list of art. 23, in its order. That a claim is untrue is part of each case that the article words so. -/
inductive Misleading where
  /-- a) untrue claim to have signed a code of conduct -/
  | falseCodeSignatory
  /-- b) mark of trust or quality without authorisation -/
  | unauthorisedMark
  /-- b-bis) sustainability label without certification scheme or public authority -/
  | uncertifiedLabel
  /-- c) untrue claim that a code is approved by a body -/
  | falseCodeApproval
  /-- d) untrue claim that trader, practices or product are authorised or approved, or that the conditions of it are met -/
  | falseAuthorisation
  /-- d-bis) generic environmental claim without proof of recognised excellent performance -/
  | genericGreenClaim
  /-- d-ter) environmental claim on the whole product or business that concerns only a part of it -/
  | partialGreenClaim
  /-- d-quater) claim that a product has neutral, reduced or positive impact by offsetting of emissions -/
  | offsetClaim
  /-- e) offer at a price without revealing reasons to think that one cannot supply -/
  | baitAdvertising
  /-- f) offer at a price, then refusal to show, to take orders or to deliver in reasonable time, or a faulty sample, in order to sell
  something else -/
  | baitAndSwitch
  /-- g) untrue claim that product or terms last only a very limited time, to obtain a decision at once -/
  | falseTimeLimit
  /-- h) after-sales service promised to consumers dealt with in a language that is not the official one of the trader's State, then offered
  only in another language, not made clear before -/
  | serviceInOtherLanguage
  /-- i) untrue statement or impression that the sale is lawful -/
  | falseLawfulness
  /-- l) rights given by law presented as a feature of the offer -/
  | legalRightsAsFeature
  /-- l-bis) requirements imposed by law on a whole category presented as distinctive -/
  | legalRequirementsAsFeature
  /-- m) paid editorial content not clearly shown as such -/
  | hiddenAdvertorial
  /-- m-bis) search results without clear mark of advertisements or paid ranking -/
  | hiddenPaidRanking
  /-- n) inexact statement on the risks for personal safety without the product -/
  | fearForSafety
  /-- o) deliberate confusion with the product of another maker -/
  | copycatProduct
  /-- p) pyramid scheme -/
  | pyramidScheme
  /-- q) untrue claim of closing or moving -/
  | falseClosingDown
  /-- r) product said to help winning in games of chance -/
  | winsGames
  /-- s) untrue claim to cure illness -/
  | falseCure
  /-- t) inexact information on the market to sell at terms worse than normal -/
  | falseMarketInformation
  /-- u) prize contest without award of the prizes described or a reasonable equivalent -/
  | prizesNotAwarded
  /-- v) said to be free, though something beyond the necessary cost of answering, collecting or delivery is to be paid -/
  | falseFree
  /-- z) invoice in promotional material that suggests an order already made -/
  | fakeInvoice
  /-- aa) trader who poses as a consumer or hides that he is a trader -/
  | posesAsConsumer
  /-- bb) untrue suggestion of after-sales service in another Member State -/
  | falseServiceAbroad
  /-- bb-bis) resale of tickets bought with automated tools around the limits -/
  | botTickets
  /-- bb-ter) reviews said to be of real users without reasonable steps to check -/
  | uncheckedReviews
  /-- bb-quater) false reviews or endorsements, sent or commissioned -/
  | falseReviews
  /-- bb-quinquies) silence on an update that impairs goods or services -/
  | harmfulUpdateNotTold
  /-- bb-sexies) update of mere functions presented as necessary -/
  | updateSaidNecessary
  /-- bb-septies) advertising a good with a feature introduced to limit its durability, of which the trader has the information -/
  | builtInLimit
  /-- bb-octies) false claim on durability -/
  | falseDurability
  /-- bb-novies) good said to be repairable when it is not -/
  | falseRepairability
  /-- bb-decies) consumables replaced earlier than needed -/
  | earlyConsumables
  /-- bb-undecies) silence or falsehood on the effect of parts of other makers -/
  | otherMakersParts
  deriving DecidableEq, Repr

/-- Cases that count only from 27 September 2026.
    [DLGS:2005:206 art. 23] «b-bis) esibire una etichetta di sostenibilita'», «d-bis) formulare un'asserzione ambientale generica», «d-ter)
    formulare un'asserzione ambientale concernente il prodotto nel suo complesso», «d-quater) asserire, sulla base della compensazione
    delle emissioni», «l-bis) presentare requisiti imposti per legge», «bb-quinquies) non informare il consumatore», «bb-sexies) presentare
    come necessario un aggiornamento», «bb-septies) qualsiasi comunicazione commerciale», «bb-octies) asserire falsamente», «bb-novies)
    presentare il bene come riparabile», «bb-decies) indurre il consumatore a sostituire», «bb-undecies) non informare che la funzionalita'
    di un bene»
    [DLGS:2005:206 art. 23] «si applicano a decorrere dal 27 settembre 2026» -/
def Misleading.newIn2026 : Misleading → Bool
  | .uncertifiedLabel | .genericGreenClaim | .partialGreenClaim | .offsetClaim | .legalRequirementsAsFeature | .harmfulUpdateNotTold
  | .updateSaidNecessary | .builtInLimit | .falseDurability | .falseRepairability | .earlyConsumables | .otherMakersParts => true
  | _ => false

/-- Whether the listed practice is unfair without any further test. `none`: too early for the list; the general rules may still catch it.
    Saved are rules on audiovisual media for letter m).
    [DLGS:2005:206 art. 23] «Sono considerate in ogni caso ingannevoli le seguenti pratiche commerciali», «salvo quanto previsto dal
    decreto legislativo 31 luglio 2005, n. 177», «g) dichiarare, contrariamente al vero, che il prodotto sara' disponibile solo per un
    periodo molto limitato», «l) presentare i diritti conferiti ai consumatori dalla legge come una caratteristica propria dell'offerta»,
    «v) descrivere un prodotto come gratuito o senza alcun onere», «bb-quater) inviare, o incaricare un'altra persona giuridica o fisica di
    inviare, recensioni di consumatori false»
    [DLGS:2005:206 art. 20] «considerate in ogni caso scorrette» -/
def Misleading.unfairOn (m : Misleading) (day : Date) : Option Bool :=
  if m.newIn2026 && !greenRulesApply day then none else some true

/-! ## Aggressive practices -/

/-- Whether pressure on the consumer is aggressive. `pressure`: harassment, coercion or undue influence, weighed with the elements of art.
    25; `freedomLimited`: considerably limits, or can limit, the freedom of choice or conduct of the average consumer.
    [DLGS:2005:206 art. 24] «mediante molestie, coercizione, compreso il ricorso alla forza fisica o indebito condizionamento, limita o e'
    idonea a limitare considerevolmente la liberta' di scelta o di comportamento del consumatore medio in relazione al prodotto e,
    pertanto, lo induce o e' idonea ad indurlo ad assumere una decisione di natura commerciale che non avrebbe altrimenti preso» -/
def aggressive (pressure freedomLimited affectsDecision : Finding) : Option Bool :=
  allMet [met pressure, met freedomLimited, met affectsDecision]

/-- Elements to weigh when pressure is assessed; none of them decides alone. -/
inductive PressureSign where
  | timePlaceNatureOrPersistence | threat | misfortuneExploited
  /-- Burdensome or disproportionate obstacle, not of the contract, to leaving it, changing product or trader. -/
  | obstacleToRights
  /-- Threat of a lawsuit that is plainly reckless or unfounded. -/
  | unfoundedLawsuit
  deriving DecidableEq, Repr

/-- Whether the fact must be taken into account in the assessment.
    [DLGS:2005:206 art. 25] «sono presi in considerazione i seguenti elementi: a) i tempi, il luogo, la natura o la persistenza; b) il
    ricorso alla minaccia fisica o verbale; c) lo sfruttamento da parte del professionista di qualsivoglia evento tragico», «d) qualsiasi
    ostacolo non contrattuale, oneroso o sproporzionato, imposto dal professionista qualora un consumatore intenda esercitare diritti
    contrattuali, compresi il diritto di risolvere un contratto o quello di cambiare prodotto o rivolgersi ad un altro professionista; e)
    qualsiasi minaccia di promuovere un'azione legale ove tale azione sia manifestamente temeraria o infondata» -/
def mustBeWeighed (signs : List PressureSign) : Bool := !signs.isEmpty

/-- The list of art. 26. -/
inductive Aggressive where
  /-- Impression that one cannot leave the premises before the contract. -/
  | cannotLeave
  /-- Visits at home against a request to leave or not to return. `lawful`: justified by law to enforce a contractual obligation. -/
  | visitsAgainstWill (lawful : Bool)
  /-- Unwanted commercial calls, faxes, e-mails or the like. -/
  | solicitations (repeated lawful : Bool)
  /-- Claim under a policy: papers asked that cannot reasonably be relevant, or letters systematically left unanswered. `toDissuade`: in
  order to keep the consumer from using his rights. -/
  | insuranceClaim (irrelevantPapers systematicSilence toDissuade : Bool)
  /-- Direct appeal to children to buy or to talk adults into buying. -/
  | appealToChildren
  /-- Payment, return or safekeeping asked for products not ordered. `excepted`: the case of art. 66-sexies(2). -/
  | unorderedGoods (excepted : Bool)
  /-- Told that otherwise the trader's job or livelihood is at risk. -/
  | livelihood
  /-- Untrue impression of a prize, or a prize only against money or costs. -/
  | falsePrize
  deriving DecidableEq, Repr

/-- Whether it is aggressive in any case; `false`: not under this list, though `aggressive` may still catch it.
    [DLGS:2005:206 art. 26] «a) creare l'impressione che il consumatore non possa lasciare i locali commerciali», «b) effettuare visite
    presso l'abitazione», «c) effettuare ripetute e non richieste sollecitazioni commerciali per telefono, via fax, per posta elettronica o
    mediante altro mezzo di comunicazione a distanza, fuorche' nelle circostanze e nella misura in cui siano giustificate dalla legge
    nazionale ai fini dell'esecuzione di un'obbligazione contrattuale, fatti salvi l'articolo 58 e l'articolo 130 del decreto legislativo
    30 giugno 2003, n. 196», «d) imporre al consumatore che intenda presentare una richiesta di risarcimento del danno in virtu' di una
    polizza di assicurazione di esibire documenti che non possono ragionevolmente essere considerati pertinenti per stabilire la fondatezza
    della richiesta, o omettere sistematicamente di rispondere alla relativa corrispondenza, al fine di dissuadere un consumatore
    dall'esercizio dei suoi diritti contrattuali», «e) salvo quanto previsto dal decreto legislativo 31 luglio 2005, n. 177», «f) esigere
    il pagamento immediato o differito», «salvo quanto previsto dall'articolo 66-sexies, comma 2», «g) informare esplicitamente il
    consumatore che», «h) lasciare intendere, contrariamente al vero» -/
def Aggressive.inAnyCase : Aggressive → Bool
  | .cannotLeave | .appealToChildren | .livelihood | .falsePrize => true
  | .visitsAgainstWill lawful => !lawful
  | .solicitations repeated lawful => repeated && !lawful
  | .insuranceClaim papers silence dissuade => (papers || silence) && dissuade
  | .unorderedGoods excepted => !excepted

/-- A single unwanted call is not on the list, repeated ones are; separate rules on unwanted calls are saved and not examined here. -/
theorem second_call (l : Bool) : (Aggressive.solicitations false l).inAnyCase = false ∧
    (Aggressive.solicitations true false).inAnyCase = true := by cases l <;> decide

/-! ## Codes of conduct, penalties and remedies -/

/-- A trader who has joined a code tells consumers beforehand that it exists, what it says and that he has joined.
    [DLGS:2005:206 art. 27-bis] «Dell'esistenza del codice di condotta, dei suoi contenuti e dell'adesione il professionista deve
    preventivamente informare i consumatori.» -/
def codeTold (joined existence contents adhesion : Bool) : Bool := !joined || (existence && contents && adhesion)

/-- What the trader did after a measure of the competition authority. -/
inductive Disobedience where
  /-- Request for information or documents not met without good reason. -/
  | informationRefused
  /-- Untrue information or documents. -/
  | informationUntrue
  /-- Orders to stop or remove effects not followed, or commitments not kept. -/
  | orderIgnored
  deriving DecidableEq, Repr

/-- Least and greatest fine; repeated disobedience to orders can besides bring a suspension of the business of up to thirty days.
    [DLGS:2005:206 art. 27] «una sanzione amministrativa pecuniaria da 2.000,00 euro a 20.000,00 euro», «Qualora le informazioni o la
    documentazione fornite non siano veritiere, l'Autorita' applica una sanzione amministrativa pecuniaria da 4.000,00 euro a 40.000,00
    euro», «In caso di inottemperanza ai provvedimenti d'urgenza e a quelli inibitori o di rimozione degli effetti», «ed in caso di mancato
    rispetto degli impegni assunti», «da 10.000 a 10.000.000 euro», «per un periodo non superiore a trenta giorni» -/
def Disobedience.fine : Disobedience → NatCents × NatCents
  | .informationRefused => (euros 2000, euros 20000)
  | .informationUntrue => (euros 4000, euros 40000)
  | .orderIgnored => (euros 10000, euros 10000000)

/-- Last day to pay a fine of the authority. Reading adopted: a debt, so a last day that is a holiday moves (art. 1187 of the Civil Code);
    by the calendar alone it would not.
    [DLGS:2005:206 art. 27] «entro trenta giorni dalla notifica del provvedimento dell'Autorita'» -/
def finePaidBy (served : Date) : Date := civilExpiry served (.days 30)

/-- Whether facts stated in a practice are taken to be inexact: the authority may ask the trader to prove them.
    [DLGS:2005:206 art. 27] «Se tale prova e' omessa o viene ritenuta insufficiente, i dati di fatto sono considerati inesatti.» -/
def factsTakenAsInexact (proofOrdered proofSufficient : Bool) : Bool := proofOrdered && !proofSufficient

/-- What a harmed consumer can ask of the ordinary court. Which of them, and how much, the court decides.
    [DLGS:2005:206 art. 27] «possono altresi' adire il giudice ordinario al fine di ottenere rimedi proporzionati ed effettivi, compresi il
    risarcimento del danno subito e, ove applicabile, la riduzione del prezzo o la risoluzione del contratto», «Sono fatti salvi ulteriori
    rimedi a disposizione dei consumatori.» -/
inductive Remedy where
  | damages | priceReduction | termination
  deriving DecidableEq, Repr

/-- Whether the remedy is open; `none`: only where applicable, which the article leaves open. -/
def Remedy.isOpen (r : Remedy) (unfair harmed : Bool) : Option Bool :=
  if !(unfair && harmed) then some false else if r = .damages then some true else none

end ItalianLaw.Business.CommercialPractices
