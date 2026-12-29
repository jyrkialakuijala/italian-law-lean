import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Distribution of insurance: who may sell, and how

Conduct of insurers and intermediaries towards those who take out insurance: who may distribute, clients' money, advice, information
before the contract, tied sales, sales at a distance, insurance-based investment products, information documents, advertising.
*Codice delle assicurazioni private* (D.Lgs. 209/2005), artt. 106–109-bis, 117–121-septies, 182, 183, 185–185-ter, 187.1.

    COVERS DLGS:2005:209 106-109, 117-121, 182, 183, 185, 185-bis, 185-ter, 187.1
    LEFT OUT DLGS:2005:209 107: territorial scope, supervision of banks by IVASS and monitoring of the market
    LEFT OUT DLGS:2005:209 108-bis: the body that keeps the register; nothing on conduct towards clients
    LEFT OUT DLGS:2005:209 109: how one is entered in the register, notices to the authority and terms of its procedure
    LEFT OUT DLGS:2005:209 109-bis: professional requirements of accessory intermediaries; only paragraphs 1, 3 and 5 are used
    LEFT OUT DLGS:2005:209 1: only definitions quoted here are used; large risks are an input
    LEFT OUT DLGS:2005:209 111: only honour, skills and training of staff; how they are proved and certified is not modelled
    LEFT OUT DLGS:2005:209 121-quater: division of supervision between IVASS and CONSOB
    LEFT OUT DLGS:2005:209 121-octies: protocol between IVASS and CONSOB on their coordination
    LEFT OUT DLGS:2005:209 305, 308, 310, 324: only the penalties named below; not procedure, criteria or other breaches
    LEFT OUT DLGS:2005:209 30-decies: approval of products by those who make them; only what art. 121-bis asks of distributors

The breach of a duty is not said to make the contract void in any article above; for consumers and sales at a distance see
`DistanceFinancialServices.contractVoid`. A policy with an unauthorised insurer, wording, premium paid to an intermediary, and
withdrawal are in `InsuranceContracts` (artt. 118, 165–181). Many articles leave details to regulations of IVASS: not modelled.
For contracts at a distance made before 19 June 2026 see the note at `distanceInfoDue`.
-/

namespace ItalianLaw.Business.InsuranceDistribution

open ItalianLaw.Core

/-- What is due and was not given. -/
def missing {α : Type} [DecidableEq α] (due told : List α) : List α := due.filter fun x => decide (x ∉ told)

theorem missing_nil_iff {α : Type} [DecidableEq α] (due told : List α) :
    missing due told = [] ↔ ∀ x ∈ due, x ∈ told := by simp [missing]

/-- Several duties at once: one breach is enough, and otherwise one open question leaves the whole open. -/
def allMet (xs : List (Option Bool)) : Option Bool :=
  if some false ∈ xs then some false else if none ∈ xs then none else some true

theorem allMet_breach (xs : List (Option Bool)) (h : some false ∈ xs) : allMet xs = some false := by simp [allMet, h]

/-- An assessment as an answer; `none` while nobody has made it. -/
def met (f : Finding) : Option Bool := f.decide true false

/-! ## What is distribution, and who may do it -/

/-- What somebody does about insurance. `further`: he takes further steps to assist in concluding (or, for `incidental`, performing) a
    contract. -/
inductive Activity where
  | advice | proposal | preparatoryAct | conclusion
  /-- Help with managing and performing contracts, notably after a loss, for the client. -/
  | assistance
  /-- Information or a ranking on criteria that the client chooses on a website, comparison of prices, discount. -/
  | comparison (clientCanConclude : Bool)
  /-- Information given beside another professional activity. -/
  | incidental (further aimIsToAssist : Bool)
  | claimsForInsurerOrLossAdjusting
  /-- Data on possible clients handed to insurers or intermediaries. -/
  | leads (further : Bool)
  /-- Information on products, insurers or intermediaries handed to possible clients. -/
  | productInformation (further : Bool)
  deriving DecidableEq, Repr

/-- Whether it is distribution of insurance. `none`: an exclusion is lost, or a comparison does not lead to a contract; then ask whether
    what is done is one of the other activities.
    [DLGS:2005:209 art. 106] «nel fornire consulenza», «proporre contratti di assicurazione o compiere altri atti
    preparatori relativi alla loro conclusione, concludere tali contratti ovvero collaborare, segnatamente in caso di sinistri, alla
    loro gestione ed esecuzione», «sulla base di criteri scelti dal cliente tramite un sito internet», «se il cliente e' in grado di
    stipulare direttamente o indirettamente un contratto di assicurazione tramite un sito internet o altri mezzi»
    [DLGS:2005:209 art. 107] «Non configurano attivita' di distribuzione assicurativa o riassicurativa», «a) la fornitura di informazioni
    a titolo accessorio ad un cliente nel contesto di un'altra attivita' professionale, sempre che il fornitore non intraprenda
    ulteriori iniziative di assistenza», «b) la gestione di sinistri per un'impresa di assicurazione o riassicurazione su base
    professionale o le attivita' di liquidazione sinistri e di consulenza in materia di sinistri», «c) la mera fornitura di dati e
    informazioni su potenziali assicurati», «d) la mera fornitura a potenziali assicurati di informazioni su prodotti assicurativi» -/
def Activity.isDistribution : Activity → Option Bool
  | .advice | .proposal | .preparatoryAct | .conclusion | .assistance | .comparison true => some true
  | .comparison false => none
  | .incidental further aim => if further || aim then none else some false
  | .claimsForInsurerOrLossAdjusting => some false
  | .leads further | .productInformation further => if further then none else some false

/-- Sections of the register. [DLGS:2005:209 art. 109] «a) gli agenti di assicurazione», «b) i mediatori di assicurazione o di
    riassicurazione, altresi' denominati broker», «c) i produttori diretti», «d) le banche autorizzate», «e) i soggetti addetti
    all'intermediazione, quali i dipendenti, i collaboratori, i produttori e gli altri incaricati degli intermediari», «f) gli
    intermediari assicurativi a titolo accessorio» -/
inductive Section where
  | agent | broker | directProducer
  /-- Banks, financial intermediaries, investment firms, Poste Italiane. -/
  | bank
  | staff | accessory
  deriving DecidableEq, Repr

inductive Person where
  | insurer | employeeOfInsurer
  | registered (s : Section)
  /-- Intermediary of another Member State. -/
  | fromMemberState (enabledHere : Bool)
  /-- Accessory intermediary that needs no registration (`accessoryExempt`). -/
  | exemptAccessory
  | nobodyRegistered
  deriving DecidableEq, Repr

/-- [DLGS:2005:209 art. 108] «e' riservata alle imprese di cui all'articolo 107-bis, comma 1, lettera a), ai relativi dipendenti, nonche'
    agli intermediari assicurativi, anche a titolo accessorio, e riassicurativi, iscritti nel registro», «Fatta salva l'ipotesi in
    cui l'attivita' di distribuzione assicurativa e riassicurativa sia esercitata, ai sensi del comma 1, direttamente da imprese e
    relativi dipendenti, tale attivita' non puo' essere esercitata da chi non e' iscritto nel registro»
    [DLGS:2005:209 art. 107-bis] «abilitati all'esercizio dell'attivita' di intermediazione in regime di libera prestazione dei servizi
    o di stabilimento»
    [DLGS:2005:209 art. 107] «E' esclusa dalla disciplina del presente Titolo l'attivita' di distribuzione assicurativa esercitata da
    intermediari assicurativi a titolo accessorio, laddove siano soddisfatte congiuntamente le seguenti condizioni» -/
def Person.mayDistribute : Person → Bool
  | .insurer | .employeeOfInsurer | .registered _ | .exemptAccessory => true
  | .fromMemberState enabled => enabled
  | .nobodyRegistered => false

/-- What a registered person may sell: direct producers only life, accident and sickness, and for one insurer; an accessory intermediary
    only products that complement a good or service, and life or liability cover only if it integrates what he supplies. He must besides
    have another main activity and be none of the bodies of letter d) (`mainlyOtherBusiness`). For the other sections these words set no
    limit; for banks see `sellableThrough`.
    [DLGS:2005:209 art. 109] «nei rami vita e nei rami infortuni e malattia per conto e sotto la piena responsabilita' di un'impresa di
    assicurazione», «esclusivamente per l'impresa medesima»
    [DLGS:2005:209 art. 1] «diversa da uno dei soggetti di cui alla lettera d), comma 2, dell'articolo 109», «l'attivita' professionale
    principale di tale persona fisica o giuridica e' diversa dalla distribuzione assicurativa», «distribuisce soltanto determinati
    prodotti assicurativi, complementari rispetto ad un bene o servizio», «non
    coprono il ramo vita o la responsabilita' civile, a meno che tale copertura non integri il bene o il servizio che l'intermediario
    fornisce nell'ambito della sua attivita' professionale principale» -/
def withinSection (s : Section)
    (lifeAccidentSickness oneInsurer complementary lifeOrLiability integrates mainlyOtherBusiness : Bool) : Bool :=
  match s with
  | .directProducer => lifeAccidentSickness && oneInsurer
  | .accessory => mainlyOtherBusiness && complementary && (!lifeOrLiability || integrates)
  | _ => true

/-- Whether a registered person acts in the capacity of his section: agents and direct producers for an insurer, a broker charged by the
    client and without power to represent an insurer. The other sections are not described in this way here.
    [DLGS:2005:209 art. 109] «in qualita' di intermediari che agiscono in nome o per conto di una o piu' imprese», «in qualita' di
    intermediari che agiscono su incarico del cliente e senza poteri di rappresentanza di imprese» -/
def capacityOk (s : Section) (forInsurer chargedByClient representsInsurer : Bool) : Bool :=
  match s with
  | .agent | .directProducer => forInsurer
  | .broker => chargedByClient && !representsInsurer
  | _ => true

/-- Whether an accessory intermediary is outside these rules. `yearlyPremium`: brought to a year. `shortService`: the insurance
    complements a service that lasts three months or less. `coversListedRisk`: loss, damage or non-use of what is supplied, or luggage and
    other risks of a journey booked there.
    [DLGS:2005:209 art. 107] «calcolato proporzionalmente su base annua, non e' superiore a 600 euro», «in deroga alla lettera b)
    , qualora l'assicurazione sia complementare rispetto a un servizio di cui alla lettera a) e la durata di tale servizio sia pari o
    inferiore a tre mesi, l'importo del premio versato per persona non e' superiore a 200 euro» -/
def accessoryExempt (coversListedRisk shortService : Bool) (yearlyPremium premiumPerPerson : NatCents) : Bool :=
  coversListedRisk &&
    if shortService then decide (premiumPerPerson ≤ euros 200) else decide (yearlyPremium ≤ euros 600)

/-- The two limits do not nest. 250 euros for three months of travel need registration; 250 euros for a year of cover of a telephone do not.
    A cover of 100 euros for a week's journey needs none either, though it is far above 600 euros when brought to a year. -/
theorem accessory_limits :
    accessoryExempt true true (euros 1000) (euros 250) = false ∧ accessoryExempt true false (euros 250) (euros 250) = true ∧
    accessoryExempt true true (euros 5200) (euros 100) = true := by decide

/-- What an insurer or intermediary must see to when an exempt accessory intermediary sells for it.
    `basics`: name, address, status, procedures for complaints and disputes. `contractsSecureConduct`: the agreements secure
    artt. 119-bis and 120-quinquies.
    [DLGS:2005:209 art. 107] «prima della conclusione del contratto, il contraente riceva informazioni», «siano predisposti rapporti
    contrattuali adeguati e proporzionati», «tenere conto delle richieste ed esigenze del contraente prima di proporre il
    contratto», «prima della conclusione del contratto, sia fornita al contraente la documentazione informativa relativa al prodotto
    assicurativo di cui all'articolo 185»
    [DLGS:2005:209 art. 121-ter] «stabilisce le modalita' di accertamento dell'appartenenza dell'assicurato al mercato di riferimento»,
    «adotta procedure idonee a garantire l'acquisizione delle informazioni relative alle ipotesi in cui il prodotto non risponda piu' agli
    interessi, agli obiettivi e alle caratteristiche del mercato di riferimento» -/
def exemptChannelOk (basics contractsSecureConduct needsConsidered documentsBefore targetMarketChecked feedbackCollected : Bool) : Bool :=
  basics && contractsSecureConduct && needsConsidered && documentsBefore && targetMarketChecked && feedbackCollected

/-- Bodies and persons that may not be intermediaries. -/
inductive PublicTie where
  | none | publicBody | controlledByPublicBody
  /-- Public employee, by hours of work in a week and hours of full time. -/
  | publicEmployee (hours fullTime : Nat)
  deriving DecidableEq, Repr

/-- [DLGS:2005:209 art. 108] «e' vietato agli enti pubblici, agli enti o societa' da essi controllati ed ai pubblici dipendenti con rapporto
    lavorativo a tempo pieno ovvero a tempo parziale, quando superi la meta' dell'orario lavorativo a tempo pieno» -/
def PublicTie.barred : PublicTie → Bool
  | .none => false
  | .publicBody | .controlledByPublicBody => true
  | .publicEmployee hours fullTime => decide (fullTime < 2 * hours)

/-- Exactly half of full time is still allowed. -/
theorem half_time_allowed (h : Nat) : (PublicTie.publicEmployee h (2 * h)).barred = false := by simp [PublicTie.barred]

/-- [DLGS:2005:209 art. 109] «Non e' consentita la contemporanea iscrizione dello stesso intermediario in piu' sezioni del registro.» -/
def registrationAllowed (sections : List Section) : Bool := decide (sections.length ≤ 1)

/-- Whether the owner of a domain through which insurance is distributed may run it. `mayActUnregistered`: an insurer, or an intermediary of
    another Member State enabled here, who distributes without this registration (artt. 107-bis, 108); this sentence makes no exception
    for them: `none`.
    [DLGS:2005:209 art. 109] «Per i siti internet mediante i quali e' possibile l'esercizio dell'attivita' di distribuzione assicurativa, ai
    sensi dell'articolo 106, e' necessaria l'iscrizione al registro del titolare del dominio.» -/
def domainOwnerOk (registered mayActUnregistered : Bool) : Option Bool :=
  if registered then some true else if mayActUnregistered then none else some false

/-- Whether someone who sells for an intermediary (`principal`) may do so. Outside its premises he must be in section e;
    agents, brokers and banks enter him. Inside the premises the same skills are asked, but no registration is named: `none`
    if he is not registered. `trained`: honourable, with sufficient skills, certified. An accessory intermediary who works for an agent,
    broker or bank follows the rules for section e: [DLGS:2005:209 art. 109-bis] «sono soggetti alle norme applicabili agli addetti
    all'attivita' di intermediazione iscritti alla sezione del registro di cui al comma 2, lettera e)»
    [DLGS:2005:209 art. 109] «per l'attivita' di intermediazione svolta al di fuori dei locali dove l'intermediario opera», «provvede, per
    conto dei medesimi, all'iscrizione nella sezione del registro di cui alla lettera e)»
    [DLGS:2005:209 art. 111] «si applicano altresi' ai soggetti direttamente coinvolti nell'attivita' di distribuzione, inclusa
    quella svolta nei locali dove l'intermediario» -/
def staffMaySell (outsidePremises inSectionE trained : Bool) : Option Bool :=
  if !trained then some false else if inSectionE then some true else if outsidePremises then some false else none

/-- Whether an agent who has staff entered in section e told his insurer at the same time.
    [DLGS:2005:209 art. 109] «e' tenuto a dare all'impresa preponente contestuale notizia della richiesta di iscrizione dei soggetti che
    operano per suo conto fermo restando quanto previsto nel contratto di agenzia» -/
def agentToldInsurer (asksForEntry toldAtSameTime : Bool) : Bool := !asksForEntry || toldAtSameTime

/-- Whether an insurer may let an employee distribute, or a direct producer act for it. `honourable`: found so by the insurer. `trained`:
    training and updating fit for the products and the work.
    [DLGS:2005:209 art. 111] «e' richiesto anche per i dipendenti dell'impresa, direttamente coinvolti nell'attivita' di distribuzione, per
    i produttori diretti ed e' accertato dall'impresa», «provvedono ad impartire una formazione e un aggiornamento professionale adeguati»
    -/
def insurerStaffMaySell (honourable trained : Bool) : Bool := honourable && trained

/-- Whether an insurer that distributes has a manager in charge of it. `fit`: with the skills and honour that IVASS asks for.
    [DLGS:2005:209 art. 109] «individua la persona fisica, nell'ambito della dirigenza, responsabile della distribuzione assicurativa o
    riassicurativa e ne comunica il nominativo all'IVASS» -/
def headOfDistributionOk (namedAmongManagers toldToIvass fit : Bool) : Bool := namedAmongManagers && toldToIvass && fit

/-- Penalties for intermediation without registration: months of imprisonment and *multa*, least and greatest.
    [DLGS:2005:209 art. 305] «Chiunque esercita l'attivita' di intermediazione assicurativa o riassicurativa in difetto di iscrizione al
    registro di cui all'articolo 109 e' punito con la reclusione da sei mesi a due anni e con la multa da euro diecimila a euro
    centomila.» Calling oneself an intermediary without being registered is an administrative offence: [DLGS:2005:209 art. 308] «e'
    vietato a soggetti diversi da quelli iscritti nel registro» -/
def unregisteredPenalty : (Nat × Nat) × (NatCents × NatCents) := ((6, 24), (euros 10000, euros 100000))

/-! ## Money of clients and insurers -/

/-- Whether a bank guarantee frees an intermediary from the separate account. `updatedMinimum`: the least sum as raised by rules of the
    Union, if it was. Of which period the `premiums` are the article does not say.
    [DLGS:2005:209 art. 117] «Sono esenti dagli obblighi previsti dal comma 1 gli intermediari di cui all'articolo 109, comma 2, lettere a),
    b) e d), che possano documentare in modo permanente con fideiussione bancaria una capacita' finanziaria pari al 4 per cento dei
    premi incassati, con un minimo di euro 18.750. Il limite minimo e' aggiornato mediante disposizioni dell'Unione europea» -/
def guaranteeSuffices (s : Section) (permanent : Bool) (guarantee premiums : NatCents) (updatedMinimum : Option NatCents) : Bool :=
  (s == .agent || s == .broker || s == .bank) && permanent && decide (premiums * 400 ≤ guarantee * 10000) &&
    decide (updatedMinimum.getD (euros 18750) ≤ guarantee)

/-- Whether money that passes through the intermediary is kept as ordered: premiums, and sums that insurers owe to clients.
    `holderNamedAsSuch`: the holder is somebody else, or the intermediary expressly in that capacity.
    [DLGS:2005:209 art. 117] «sono versati in un conto separato, del quale puo' essere titolare anche l'intermediario espressamente in tale
    qualita', e che costituiscono un patrimonio autonomo rispetto a quello dell'intermediario medesimo»
    Accessory intermediaries follow the same rule: [DLGS:2005:209 art. 109-bis] «si dota di presidi di separazione patrimoniale conformi
    all'articolo 117» -/
def moneyKeptApart (separateAccount holderNamedAsSuch freedByGuarantee : Bool) : Bool :=
  (separateAccount && holderNamedAsSuch) || freedByGuarantee

/-- At the printed minimum the four per cent begin to count above 468 750 euros of premiums. -/
theorem guarantee_threshold (g p : NatCents) (h : p ≤ euros 468750) :
    guaranteeSuffices .agent true g p none = decide (euros 18750 ≤ g) := by
  have e : guaranteeSuffices .agent true g p none =
      (decide (p * 400 ≤ g * 10000) && decide (euros 18750 ≤ g)) := by simp [guaranteeSuffices]
  rw [e]
  by_cases hg : euros 18750 ≤ g
  · have : p * 400 ≤ g * 10000 := by simp only [euros, NatCents] at *; omega
    simp [hg, this]
  · simp [hg]

/-- The guarantee is not open to direct producers, staff and accessory intermediaries, whatever its amount. -/
theorem guarantee_only_for_three (s : Section) (h : s = .directProducer ∨ s = .staff ∨ s = .accessory) (b : Bool)
    (g p : NatCents) (m : Option NatCents) : guaranteeSuffices s b g p m = false := by
  rcases h with rfl | rfl | rfl <;> simp [guaranteeSuffices]

inductive Creditor where
  | insuredOrInsurer
  /-- Creditor of an insured or an insurer to whom part of the account is due. -/
  | ofInsuredOrInsurer
  | other
  deriving DecidableEq, Repr

/-- Greatest sum that a creditor can seize on the separate account; `share`: what is due to the insured or insurer who is his debtor.
    For insured persons and insurers themselves the article sets no limit of its own.
    [DLGS:2005:209 art. 117] «non sono ammesse azioni, sequestri o pignoramenti da parte di creditori diversi dagli assicurati e dalle
    imprese di assicurazione. Sono ammesse le azioni da parte dei loro creditori ma nei limiti della somma rispettivamente spettante al
    singolo assicurato o alla singola impresa di assicurazione» -/
def seizable (c : Creditor) (claim share : NatCents) : NatCents :=
  match c with
  | .insuredOrInsurer => claim
  | .ofInsuredOrInsurer => min claim share
  | .other => 0

/-- Whether the bank where the account is kept may set off its own claims against the intermediary; `agreed`: a clause says so.
    [DLGS:2005:209 art. 117] «non operano le compensazioni legale e giudiziale e non puo' essere pattuita la compensazione convenzionale
    rispetto ai crediti vantati dal depositario nei confronti dell'intermediario» -/
def setOffAllowed (_agreed : Bool) : Bool := false

/-- Whether a broker who collects premiums or hands out sums for the insurer may say that payment to him counts. For the effect of the
    payment itself see `InsuranceContracts.premiumCountsAsPaid`; under co-insurance it holds against every co-insurer if the
    agreement with the leading insurer provides for it.
    [DLGS:2005:209 art. 118] «l'intermediario e' tenuto a darne specifica comunicazione al cliente nell'ambito dell'informazione
    precontrattuale di cui all'articolo 120»
    [DLGS:2005:209 art. 118] «ha effetto nei confronti di ogni impresa coassicuratrice se le attivita' previste dal comma 1 sono
    incluse nell'accordo sottoscritto con l'impresa delegataria» -/
def brokerCollectsProperly (inAgreementWithInsurer clientTold : Bool) : Bool := inAgreementWithInsurer && clientTold

/-- Whether a sum owed to the insured that went through an intermediary counts as received by him. For a broker this rule holds only if his
    agreement with the insurer provides for it.
    [DLGS:2005:209 art. 118] «esclusivamente se tali attivita' sono espressamente previste dall'accordo», «Salvo prova contraria a carico
    dell'impresa o dell'intermediario, le somme dovute agli assicurati ed agli
    altri aventi diritto a prestazioni assicurative si considerano effettivamente percepite dall'avente diritto solo col rilascio di
    quietanza scritta.» -/
def payoutCountsAsReceived (writtenReceipt contraryProof : Bool) : Bool := writtenReceipt || contraryProof

/-- Whether a premium may be collected in this way. `ruleApplies`: the regulation of IVASS asks for traceable means for this sum and kind of
    contract; `none` if not known.
    [DLGS:2005:209 art. 119-bis] «possono incassare i premi esclusivamente con mezzi di pagamento che assicurano la tracciabilita'
    dell'operazione secondo soglie e per tipologie di contratti individuati dall'IVASS con regolamento» -/
def collectionOk (traceable : Bool) (ruleApplies : Option Bool) : Option Bool :=
  if traceable then some true else ruleApplies.map (!·)

/-! ## Who answers for whom -/

inductive Principal where
  | insurer
  | intermediary (s : Section)
  deriving DecidableEq, Repr

/-- Who caused the damage, seen from the principal. -/
inductive Agent where
  /-- Direct producer who acts for that insurer. -/
  | directProducer
  /-- Bank or the like that the principal has charged with the distribution, or its registered staff. -/
  | chargedBank | staffOfChargedBank
  /-- Person in section e who works for that intermediary. -/
  | ownStaff
  deriving DecidableEq, Repr

/-- Whether art. 119 makes the principal answer, jointly for the first three. `false`: not under this article; other laws are not examined.
    For the first three a finding of criminal liability changes nothing; for `ownStaff` of an intermediary the article does not say.
    [DLGS:2005:209 art. 119] «L'impresa di assicurazione per conto della quale agiscono i produttori diretti risponde in solido dei danni
    arrecati dall'operato dei medesimi, anche se tali danni siano conseguenti a responsabilita' accertata in sede penale.»
    [DLGS:2005:209 art. 119] «L'impresa di assicurazione, o un intermediario iscritto alla sezione del registro di cui all'articolo 109,
    comma 2, lettera a) o b), risponde in solido dei danni», «cui abbia dato incarico, compresi quelli provocati dai soggetti iscritti
    alla sezione del registro di cui all'articolo 109, comma 2, lettera e)»
    [DLGS:2005:209 art. 119] «lettere a), b) o d), e' responsabile dell'attivita' di intermediazione assicurativa svolta dai soggetti
    iscritti nella sezione del registro di cui all'articolo 109, comma 2, lettera e)»
    [DLGS:2005:209 art. 109-bis] «Si applica altresi' la previsione di cui al comma 3 dell'articolo 119.» -/
def answersFor : Principal → Agent → Bool
  | .insurer, .directProducer => true
  | .insurer, .chargedBank | .insurer, .staffOfChargedBank => true
  | .intermediary .agent, .chargedBank | .intermediary .agent, .staffOfChargedBank => true
  | .intermediary .broker, .chargedBank | .intermediary .broker, .staffOfChargedBank => true
  | .intermediary .agent, .ownStaff | .intermediary .broker, .ownStaff => true
  | .intermediary .bank, .ownStaff | .intermediary .accessory, .ownStaff => true
  | _, _ => false

/-- Whether a product may be sold through an intermediary with these registrations; whether he may distribute at all is for
    `Person.mayDistribute`. A body of letter d) that is entered in another section instead is not limited. `standard`: the guarantees and
    clauses are fixed, the
    insured is free to choose them and the seller cannot change them.
    [DLGS:2005:209 art. 119] «Possono essere distribuiti attraverso gli intermediari di cui all'articolo 109, comma 2, lettera d), salvo
    iscrizione ad altra sezione del registro, esclusivamente i prodotti assicurativi ai quali accedono garanzie o clausole
    predeterminate che vengano rimesse alla libera scelta dell'assicurato e non siano modificabili dal soggetto incaricato
    della distribuzione.» -/
def sellableThrough (sections : List Section) (standard : Bool) : Bool :=
  decide (.bank ∉ sections) || sections.any (· != .bank) || standard

/-- Since art. 109(2) allows one section only, whoever is entered in section d never sells products that are not standard. The words on
    another section keep a use if a bank or another body of letter d) is entered in another section in place of d
    (`other_section_instead`); art. 109 bans two entries at once, not that. -/
theorem bank_in_section_d_only_standard (sections : List Section) (hb : .bank ∈ sections) (ha : registrationAllowed sections = true) :
    sellableThrough sections false = false := by
  match sections, hb, ha with
  | [s], hb, _ =>
    have : s = .bank := (List.mem_singleton.mp hb).symm
    subst this; decide
  | _ :: _ :: _, _, ha => simp [registrationAllowed] at ha

theorem other_section_instead : registrationAllowed [.agent] = true ∧ sellableThrough [.agent] false = true := by decide

/-! ## Conduct, pay and conflicts of interest -/

/-- The general duty of every distributor, accessory ones included; an assessment.
    [DLGS:2005:209 art. 119-bis] «operano con equita', onesta', professionalita', correttezza e trasparenza nel miglior interesse dei
    contraenti» -/
def loyal (fairHonestInBestInterest : Finding) : Option Bool := met fairHonestInBestInterest

/-- Whether a rule on pay, on sales targets or the like stands. `contrary`: its criteria run against the duty to act in the best interest
    of the clients. `couldPush`: it could lead the distributor or his staff to recommend a certain product; `betterAvailable`: he could
    offer another one that answers the needs better.
    [DLGS:2005:209 art. 119-bis] «operano con equita', onesta', professionalita', correttezza e trasparenza nel miglior interesse dei
    contraenti»
    [DLGS:2005:209 art. 119-bis] «non ricevono un compenso e non offrono un compenso ai loro dipendenti sulla base di criteri che siano
    contrari al loro dovere di agire nel migliore interesse dei contraenti», «non adotta disposizioni in materia di compenso, obiettivi di
    vendita o di altro tipo che potrebbero incentivare se stesso o i propri dipendenti a raccomandare ai contraenti un particolare
    prodotto assicurativo, ogniqualvolta tale distributore possa offrire un prodotto assicurativo differente che risponda meglio alle
    esigenze del contraente» -/
def payRuleOk (contrary : Finding) (couldPush betterAvailable : Bool) : Option Bool :=
  allMet [contrary.decide false true, some !(couldPush && betterAvailable)]

/-- Whether an information or an advertisement for clients may go out. `consistent`: it agrees with the information documents and the terms
    of the contract; the same holds for advertising that an intermediary makes by himself.
    [DLGS:2005:209 art. 119-bis] «sono corrette, chiare e non fuorvianti, imparziali e complete. Le comunicazioni pubblicitarie sono sempre
    chiaramente identificabili come tali. Si applicano le disposizioni di cui all'articolo 182»
    [DLGS:2005:209 art. 182] «avendo riguardo alla correttezza dell'informazione ed alla conformita' rispetto al contenuto della
    documentazione informativa e delle condizioni di contratto», «I medesimi principi sono rispettati anche quando la pubblicita' sia
    autonomamente effettuata dagli intermediari.» -/
def communicationOk (correctClearComplete : Finding) (advertising recognisable consistent : Bool) : Option Bool :=
  allMet [met correctClearComplete, some (!advertising || (recognisable && consistent))]

/-- Last day of the precautionary suspension of an advertisement by IVASS. After a proven breach it is forbidden without such a limit; if
    either order is not obeyed, the sale of the products is forbidden.
    [DLGS:2005:209 art. 182] «vieta la commercializzazione dei prodotti in caso di mancata ottemperanza ai provvedimenti», «per un periodo
    non superiore a novanta giorni, la diffusione della pubblicita' in caso di fondato sospetto» -/
def suspensionEndsBy (start : Date) : Date := plainExpiry start (.days 90)

/-- Handling of conflicts of interest by a distributor. `sufficient`: the measures avoid the risk of harm with reasonable certainty.
    `toldBefore`: nature or source of the conflict told clearly before the contract.
    [DLGS:2005:209 art. 119-bis] «mantengono e applicano presidi organizzativi e amministrativi efficaci», «adottano misure idonee ad
    identificare i conflitti di interesse», «Quando i presidi adottati ai sensi del comma 6, lettera a), non sono sufficienti per
    assicurare, con ragionevole certezza, che sia evitato il rischio di nuocere agli interessi del contraente, il distributore informa
    chiaramente il contraente stesso, prima della conclusione di un contratto di assicurazione, della natura o della fonte di tale
    conflitto di interesse»; «Fermo restando quanto disposto dal comma 1» the duties of loyalty go on.
    `investment`: insurance-based investment product; the notice is then on a durable medium and detailed enough for an informed decision:
    [DLGS:2005:209 art. 121-quinquies] «In deroga all'articolo 120-quater, comma 1», «a) fornite su un supporto durevole; b)
    sufficientemente dettagliate» -/
def conflictOk (measuresKept identified : Bool) (sufficient : Finding) (toldBefore investment durableAndDetailed : Bool) : Option Bool :=
  allMet [some (measuresKept && identified),
    if toldBefore && (!investment || durableAndDetailed) then some true else met sufficient]

/-- Telling the client does not replace the measures. -/
theorem disclosure_is_not_enough (i : Bool) (s : Finding) : conflictOk false i s true false false = some false :=
  allMet_breach _ (by simp)

/-- Conduct of insurers in offering and performing contracts; the client must not be harmed by a conflict even when it is disclosed.
    [DLGS:2005:209 art. 183] «a) comportarsi con diligenza, correttezza e trasparenza nei confronti dei contraenti e degli assicurati», «c)
    organizzarsi in modo tale da identificare ed evitare conflitti di interesse ove cio' sia ragionevolmente possibile e, in
    situazioni di conflitto, agire in modo da consentire agli assicurati la necessaria trasparenza sui possibili effetti sfavorevoli e
    comunque gestire i conflitti di interesse in modo da escludere che rechino loro pregiudizio; d) realizzare una gestione finanziaria
    indipendente, sana e prudente e adottare misure idonee a salvaguardare i diritti dei contraenti e degli assicurati» -/
def insurerConductOk (diligent organised : Finding) (conflict disclosed harmExcluded : Bool) (prudent : Finding) : Option Bool :=
  allMet [met diligent, met organised, some (!conflict || (disclosed && harmExcluded)), met prudent]

/-! ## Needs, advice and information before the contract -/

/-- Steps before an insurance contract is made. -/
structure Sale where
  needsAsked : Bool
  /-- Objective information on the product in a form that can be understood. -/
  productExplained : Bool
  /-- The contract agrees with the requests and needs of the client. -/
  coherent : Finding
  advice : Bool
  /-- A personal recommendation with the reasons why this contract suits best. -/
  reasonedRecommendation : Bool
  /-- An intermediary who bases his advice on an impartial and personal analysis. -/
  impartialAdvice : Bool
  /-- He analysed a sufficient number of contracts on the market. -/
  enoughContracts : Finding

/-- Whether the sale follows art. 119-ter; the same steps are due without advice, except the recommendation. `exempt`: large risks, or a
    reinsurance intermediary. They are free of the duties of information; whether that reaches coherence and analysis the words
    leave open. Impartial advice is advice, so it needs the recommendation too.
    [DLGS:2005:209 art. 119-ter] «acquisisce dal contraente ogni informazione utile a identificare le richieste ed esigenze», «fornisce allo
    stesso informazioni oggettive sul prodotto assicurativo in una forma comprensibile», «Qualsiasi contratto proposto deve essere
    coerente con le richieste e le esigenze assicurative del contraente», «una raccomandazione personalizzata contenente i motivi per
    cui un particolare contratto e' ritenuto piu' indicato», «sull'analisi di un numero sufficiente di contratti di assicurazione
    disponibili sul mercato»
    [DLGS:2005:209 art. 120] «Sono esclusi dagli obblighi informativi di cui al presente articolo e agli articoli 119-ter, 120-bis e
    120-ter i distributori di prodotti assicurativi che operano nei grandi rischi e gli intermediari riassicurativi.» -/
def Sale.follows (s : Sale) (exempt : Bool) : Option Bool :=
  let substance := allMet [met s.coherent, if s.impartialAdvice then met s.enoughContracts else some true]
  if exempt then (if substance = some true then some true else none)
  else allMet [some (s.needsAsked && s.productExplained && (!(s.advice || s.impartialAdvice) || s.reasonedRecommendation)), substance]

/-- A sale without advice still needs the questions about the needs. -/
theorem needs_always_asked (s : Sale) (h : s.needsAsked = false) : s.follows false = some false := by
  simp [Sale.follows, allMet, h]

inductive Seller where
  | insurer | intermediary | accessory
  deriving DecidableEq, Repr

inductive Info where
  | identityAddressStatus
  /-- Whether advice is given on the products offered. -/
  | whetherAdvice
  | complaintProcedure
  /-- Settlement of disputes out of court. -/
  | outOfCourt
  | registerSection
  /-- Whether one acts for the client or for insurers. -/
  | forWhom
  deriving DecidableEq, Repr

/-- Information due before the contract, and again at each relevant change and renewal.
    [DLGS:2005:209 art. 120] «prima della conclusione del contratto e in caso di successive modifiche di rilievo o di rinnovo, forniscono al
    contraente le seguenti informazioni: a) nome, cognome o denominazione sociale, indirizzo della sede dell'attivita' e lo status di
    intermediario assicurativo; b) se fornisce sui prodotti assicurativi offerti la consulenza», «d) la sezione del registro in cui
    e' iscritto e i mezzi esperibili per verificare che sia effettivamente registrato; e) se l'intermediario agisce su incarico del
    cliente o se agisce in nome e per conto di una o piu' imprese di assicurazione», «a) denominazione sociale, indirizzo della sede
    legale e lo status di impresa di assicurazione», «Agli intermediari a titolo accessorio si applicano le disposizioni di cui al comma 1,
    lettere a), c) e d).» -/
def infoDue : Seller → List Info
  | .insurer => [.identityAddressStatus, .whetherAdvice, .complaintProcedure, .outOfCourt]
  | .intermediary => [.identityAddressStatus, .whetherAdvice, .complaintProcedure, .outOfCourt, .registerSection, .forWhom]
  | .accessory => [.identityAddressStatus, .complaintProcedure, .outOfCourt, .registerSection]

/-- Occasions on which art. 120 asks for information. -/
inductive Occasion where
  | beforeContract | relevantChange | renewal | other
  deriving DecidableEq, Repr

/-- Whether the information and documents given suffice. The settlement of disputes is due by reference to art. 187-ter, which was repealed;
    art. 187.1 has the same heading. If only that point is missing, `none`. `documents`: those of art. 185 (`documentsDue`).
    [DLGS:2005:209 art. 120] «nonche' le procedure di risoluzione stragiudiziale delle controversie di cui all'articolo 187-ter», «Il
    distributore consegna al contraente, prima della conclusione del contratto e in caso di successive modifiche di rilievo o di
    rinnovo, la documentazione di cui all'articolo 185.» -/
def informed (who : Seller) (when_ : Occasion) (exempt documents : Bool) (told : List Info) : Option Bool :=
  if exempt || when_ == .other then some true
  else if !documents then some false
  else match missing (infoDue who) told with
    | [] => some true
    | [.outOfCourt] => none
    | _ => some false

/-- A renewal needs the same information as a first contract. -/
theorem renewal_like_contract (w : Seller) (x d : Bool) (g : List Info) :
    informed w .renewal x d g = informed w .beforeContract x d g := by cases x <;> simp [informed]

/-! ### Pay of the seller, holdings and ties -/

/-- Pay for a contract, seen from the client. -/
structure Pay where
  /-- Fee that the client pays himself. -/
  fee : Bool
  /-- Commission within the premium. -/
  commission : Bool
  /-- Other benefits of any kind, offered or received. -/
  otherBenefits : Bool

/-- Whether an intermediary, accessory ones included, has told enough about his pay before the contract, and for each later payment other
    than the current premiums and those the contract already provides for. `method`: how the sum is worked out, enough where it cannot be
    told. `exempt` as in `Sale.follows`. A fee beside other pay: the duty to tell the amount is written for letter a) alone; `none` if it
    is not told. For motor liability [DLGS:2005:209 art. 120-bis] «Fatto salvo quanto disposto dall'articolo 131»: more is due there, not
    modelled.
    [DLGS:2005:209 art. 120-bis] «prima della conclusione del contratto, la natura del compenso ricevuto», «a) un onorario corrisposto
    direttamente dal cliente; b) una commissione inclusa nel premio assicurativo; c) altri tipi di compensi», «Nel caso di cui al
    precedente comma 1, lettera a)», «comunicano al contraente anche l'importo del compenso. Qualora cio' non sia possibile,
    forniscono al contraente informazioni relative al metodo per calcolare il compenso stesso», «per ciascuno di tali pagamenti» -/
def Pay.told (p : Pay) (exempt natureTold amountTold amountCanBeTold methodTold : Bool) : Option Bool :=
  if exempt then some true
  else if !natureTold then some false
  else if !p.fee || amountTold || (!amountCanBeTold && methodTold) then some true
  else if p.commission || p.otherBenefits then none else some false

/-- An insurer tells what kind of pay its employees who sell receive, and tells it again for a payment beyond the current premiums and those
    provided for in the contract. [DLGS:2005:209 art. 120-bis] «l'impresa di assicurazione informa il
    contraente in merito alla natura del compenso percepito dai propri dipendenti direttamente coinvolti nella distribuzione», «l'impresa
    di assicurazione comunica al contraente anche le informazioni di cui al comma 4 per ciascuno di tali pagamenti» -/
def insurerPayTold (exempt toldBeforeContract extraPayment toldForExtraPayment : Bool) : Bool :=
  exempt || (toldBeforeContract && (!extraPayment || toldForExtraPayment))

/-- A holding between intermediary and insurer that must be told, in basis points of capital or votes, direct or indirect, either way.
    [DLGS:2005:209 art. 120-ter] «pari o superiore al 10 per cento del capitale sociale o dei diritti di voto di una determinata impresa di
    assicurazione», «pari o superiore al 10 per cento del capitale sociale o dei diritti di voto dell'intermediario assicurativo» -/
def holdingToTell (bps : BasisPoints) : Bool := decide (1000 ≤ bps)

/-- The register asks for the names of those who hold more than ten per cent.
    [DLGS:2005:209 art. 109] «una partecipazione superiore al 10 per cento nell'intermediario» -/
def holdingToRegister (bps : BasisPoints) : Bool := decide (1000 < bps)

/-- Exactly ten per cent is told to the client and not to the register; no other holding is treated differently. -/
theorem ten_per_cent (b : BasisPoints) : (holdingToTell b ≠ holdingToRegister b) ↔ b = 1000 := by
  by_cases h : b = 1000
  · subst h; decide
  · have : (1000 ≤ b) ↔ (1000 < b) := by simp only [BasisPoints] at *; omega
    simp [holdingToTell, holdingToRegister, this, h]

/-- What an intermediary has told about ties before the contract. The article does not name accessory intermediaries, which art. 1 keeps
    apart. -/
structure Ties where
  /-- Largest holdings: his in an insurer, and of an insurer or its parent in him. -/
  holds : BasisPoints
  heldBy : BasisPoints
  /-- He said whether there are such holdings of ten per cent or more. -/
  holdingsTold : Bool
  impartialAdvice : Bool
  saidWhetherImpartial : Bool
  /-- Bound by contract to sell only for certain insurers. -/
  exclusive : Bool
  /-- Exclusive tie told, with the names of those insurers. -/
  exclusiveTold : Bool
  /-- Names of the insurers with which he has or might have business. -/
  businessNamesTold : Bool
  /-- Other information needed for the transparency that art. 119-bis(5) asks for. -/
  restTold : Finding

/-- Without a holding of that size, silence on it is `none`: the words can mean that he says whether he has one, or that he tells it if he
    has.
    [DLGS:2005:209 art. 120-ter] «a) se detiene una partecipazione diretta o indiretta», «c) se fornisce consulenze fondate su una analisi
    imparziale e personale», «lo vincoli in modo esclusivo
    con una o piu' imprese di assicurazione; in tal caso l'intermediario comunica al contraente la denominazione di tali imprese», «in
    assenza di obblighi contrattuali con imprese di assicurazione di cui alla lettera d) e non fornisce una consulenza basata su una
    analisi imparziale e personale; in tal caso comunica la denominazione delle imprese di assicurazione con le quali ha o potrebbe
    avere rapporti d'affari; f) ogni altra informazione utile»; «fermo quanto previsto dal decreto-legge 31 gennaio 2007 n. 7» -/
def Ties.told (t : Ties) (exempt : Bool) : Option Bool :=
  if exempt then some true else allMet [
    if t.holdingsTold then some true else if holdingToTell t.holds || holdingToTell t.heldBy then some false else none,
    some t.saidWhetherImpartial,
    some (if t.exclusive then t.exclusiveTold else t.impartialAdvice || t.businessNamesTold), met t.restTold]

/-! ### Form of the information -/

inductive Medium where
  | paper
  /-- A durable medium that is not paper. -/
  | durable
  | website
  deriving DecidableEq, Repr

/-- How the information of artt. 119-ter to 120-ter, 121-sexies and 185 to 185-ter reaches the client. -/
structure Delivery where
  medium : Medium
  correctCompleteClear : Finding
  /-- In Italian or another language the parties agreed on. -/
  language : Bool
  free : Bool
  /-- The client gave an e-mail address for the distribution of the product. -/
  gaveEmail : Bool
  /-- The client could choose paper and chose the other medium. -/
  chose : Bool
  /-- The website: addressed to him personally. -/
  personal : Bool
  consentedToWebsite : Bool
  /-- Told electronically of the address and the place on the website. -/
  toldWhere : Bool
  /-- It stays accessible for the whole duration of the contract. -/
  staysAccessible : Bool
  /-- He asked for a copy on paper; and got it free of charge. -/
  paperAsked : Bool
  paperGiven : Bool

/-- Whether the medium is allowed. With an e-mail address given for the distribution it counts as appropriate; whether it can be so without
    one the words do not say: `none`.
    [DLGS:2005:209 art. 120-quater] «In deroga a quanto previsto dal comma 1, lettera a)», «l'utilizzo di un supporto durevole e'
    appropriato rispetto alle modalita' di distribuzione del prodotto assicurativo; e b) il contraente, potendo scegliere tra le
    informazioni in formato cartaceo e su supporto durevole, ha scelto quest'ultimo», «se sono indirizzate direttamente al
    contraente o se sussistono i seguenti requisiti», «b) il contraente ha acconsentito alla fornitura delle informazioni tramite sito
    Internet; c) il contraente e' stato informato mediante comunicazione telematica dell'indirizzo del sito Internet», «rimangano
    accessibili sul sito Internet per tutta la durata del contratto», «ossia nel caso in cui fornisca un indirizzo di posta elettronica» -/
def Delivery.mediumOk (d : Delivery) : Option Bool :=
  let appropriate : Option Bool := if d.gaveEmail then some true else none
  match d.medium with
  | .paper => some true
  | .durable => allMet [appropriate, some d.chose]
  | .website => if d.personal then some true else allMet [appropriate, some (d.consentedToWebsite && d.toldWhere && d.staysAccessible)]

/-- [DLGS:2005:209 art. 120-quater] «a) su supporto cartaceo; b) in modo corretto, esauriente e facilmente comprensibile; c) in lingua
    italiana o in altra lingua concordata dalle parti; d) a titolo gratuito», «al cliente viene gratuitamente fornita, su richiesta, una
    copia in formato cartaceo» -/
def Delivery.ok (d : Delivery) : Option Bool :=
  allMet [d.mediumOk, some (d.language && d.free && (d.medium == .paper || !d.paperAsked || d.paperGiven)), met d.correctCompleteClear]

/-- A PDF sent to a client who was never offered paper is a breach, however clear it is. -/
theorem no_choice_no_pdf (d : Delivery) (hm : d.medium = .durable) (hc : d.chose = false) : d.ok = some false := by
  have h : d.mediumOk = some false := by simp [Delivery.mediumOk, allMet, hm, hc]
  exact allMet_breach _ (by simp [h])

/-! ## Tied sales -/

/-- What an insurance is accessory to. -/
inductive MainItem where
  | goodOrOtherService | investmentService
  /-- Credit of art. 120-quinquies of the banking act. -/
  | mortgageCredit
  /-- Consumer credit of art. 121 of the banking act; whether the change of 2025 already holds for the lender. -/
  | consumerCredit (changeApplies : Bool)
  | paymentAccount
  deriving DecidableEq, Repr

/-- Whether the thing must also be offered without the insurance that is accessory to it. The exception for consumer credit came with a
    decree to which lenders and credit intermediaries adapt by a day that depends on rules of the Bank of Italy; before it, `none`.
    [DLGS:2005:209 art. 120-quinquies] «Se un prodotto assicurativo e' accessorio rispetto a un bene o servizio diverso da una
    assicurazione, come parte di un pacchetto o dello stesso accordo, il distributore di prodotti assicurativi offre al contraente la
    possibilita' di acquistare il bene o servizio separatamente. Il presente comma non si applica se un prodotto assicurativo e' accessorio
    rispetto a un servizio o attivita' di investimento», «a un contratto di credito quale definito all'articolo 120- quinquies», «a un
    contratto di credito al consumo», «o a un conto di pagamento»
    [DLGS:2005:209 art. 120-quinquies] «entro il 20 novembre 2026 ovvero, se successivo, entro il termine di novanta giorni dalla data di
    entrata in vigore delle disposizioni di attuazione» -/
def separateOfferDue (m : MainItem) (coversSeveralRisks : Bool) : Option Bool :=
  if coversSeveralRisks then some false
  else match m with
    | .goodOrOtherService => some true
    | .consumerCredit applies => if applies then some false else none
    | _ => some false

/-- An insurance sold together with an accessory product that is not insurance. -/
structure Bundle where
  toldWhetherSeparate : Bool
  componentsDescribed : Bool
  costsApart : Bool
  /-- Risk or cover of the whole differs from that of the parts taken alone. -/
  riskChanges : Bool
  interactionDescribed : Bool
  /-- Why the insurance in the package suits the client. -/
  reasonsGiven : Bool

/-- [DLGS:2005:209 art. 120-quinquies] «informa il contraente dell'eventuale possibilita' di acquistare separatamente le due componenti e
    fornisce una descrizione adeguata delle diverse componenti dell'accordo o del pacchetto e i giustificativi separati dei costi e degli
    oneri di ciascuna componente», «del modo in cui la loro interazione modifica i rischi o la copertura assicurativa», «specifica al
    contraente i motivi per cui il prodotto assicurativo che e' parte del pacchetto complessivo o dello stesso accordo e' ritenuto
    indicato», «non si applicano alla distribuzione di prodotti assicurativi che offrono copertura per diversi tipi di rischio»; the
    consumer code stays: «Sono fatte salve le previsioni del Codice del Consumo» (see `CommercialPractices.mortgageTying`).
    Not modelled: an order of IVASS, «vietare la vendita, come parte di un pacchetto o dello stesso accordo», where the practice harms
    consumers. -/
def Bundle.ok (b : Bundle) (coversSeveralRisks : Bool) : Bool :=
  coversSeveralRisks || (b.toldWhetherSeparate && b.componentsDescribed && b.costsApart &&
    (!b.riskChanges || b.interactionDescribed) && b.reasonsGiven)

/-- Selling insurance that is accessory to something else: the separate offer where due, and always the reasons. -/
def accessoryInsuranceOk (m : MainItem) (coversSeveralRisks offeredApart reasonsGiven : Bool) : Option Bool :=
  if coversSeveralRisks then some true
  else allMet [if offeredApart then some true else (separateOfferDue m false).map (!·), some reasonsGiven]

/-- A mortgage may be offered only with the insurance as far as this article goes, but not without the reasons. -/
theorem mortgage_reasons (o : Bool) : accessoryInsuranceOk .mortgageCredit false o true = some true ∧
    accessoryInsuranceOk .mortgageCredit false o false = some false := by cases o <;> decide

/-! ## Sales at a distance and target market -/

inductive DistanceInfo where
  | sellerAndPurpose | personAndRole | mainFeatures | totalPriceWithTaxes | pay
  /-- What artt. 59-quater, 59-quinquies and 59-septies of the consumer code ask for (`DistanceFinancialServices`). -/
  | consumerCode
  deriving DecidableEq, Repr

/-- [DLGS:2005:209 art. 121] «Fatto salvo quanto previsto dagli articoli 185, 185-bis e 185-ter», «a) l'identita' del distributore e il
    fine della chiamata; b) l'identita' della persona in contatto con il contraente ed il suo rapporto con il distributore assicurativo; c)
    una descrizione delle principali caratteristiche del servizio o prodotto offerto; d) il prezzo totale, comprese le imposte», «e)
    l'informativa relativa al compenso ricevuto», «f) le ulteriori informazioni». Letter f) with its present references holds from 19 June
    2026: «si applicano a decorrere dal 19 giugno 2026 e ai contratti conclusi successivamente a tale data». For contracts made before, it
    named the old rules of the consumer code, which are not modelled: [DLGS:2025:209 art. 3] «67-quater e seguenti»; letters a) to e) did
    not change then. -/
def distanceInfoDue : List DistanceInfo :=
  [.sellerAndPurpose, .personAndRole, .mainFeatures, .totalPriceWithTaxes, .pay, .consumerCode]

/-- Whether the information came in time and whether speech alone was allowed. The five days below concern the documents, not this.
    [DLGS:2005:209 art. 121] «In ogni caso l'informazione e' fornita al contraente prima della conclusione del contratto di assicurazione.
    La stessa puo' essere fornita verbalmente solo a su espressa richiesta del contraente o qualora sia necessaria una copertura immediata
    del rischio.» -/
def distanceInformed (told : List DistanceInfo) (beforeContract oralOnly askedOral immediateCover : Bool) : Bool :=
  (missing distanceInfoDue told).isEmpty && beforeContract && (!oralOnly || askedOral || immediateCover)

/-- Whether the documents of a sale by telephone were sent in time. `sentBefore`: before the contract. `asked`: the client expressly asked
    for the sale to go first. Five days are the outer limit; within them it must still be at once.
    [DLGS:2005:209 art. 121] «se il contraente lo richiede espressamente, gli obblighi di trasmissione della documentazione sono adempiuti,
    subito dopo la conclusione del contratto a distanza e comunque non oltre i cinque giorni successivi; in mancanza della predetta
    richiesta gli obblighi di trasmissione della documentazione sono adempiuti prima della conclusione del contratto» -/
def telephoneDocumentsOk (sentBefore asked : Bool) (concluded sent : Date) (atOnce : Finding) : Option Bool :=
  if sentBefore then some true
  else if !asked || decide (concluded.addDays 5 < sent) then some false
  else met atOnce

/-- Without the client's request, documents sent the same day after the call are late. -/
theorem no_request_no_delay (c s : Date) (f : Finding) : telephoneDocumentsOk false false c s f = some false := by
  simp [telephoneDocumentsOk]

/-- Whether the information was given again right after a contract at a distance. The words name the client who had earlier chosen a
    durable medium (even if he has chosen it); for others without it, `none`.
    [DLGS:2005:209 art. 121] «Anche se il contraente ha scelto di ottenere precedentemente le informazioni tramite un supporto durevole non
    cartaceo», «l'informazione e' fornita al contraente dal distributore di prodotti assicurativi a norma dell'articolo 120-quater, commi 1
    e 2, subito dopo la conclusione del contratto di assicurazione» -/
def informedAfterwards (givenRightAfter choseDurableBefore : Bool) : Option Bool :=
  if givenRightAfter then some true else if choseDurableBefore then some false else none

/-- Whether a client may be sold a product at all: not if the maker's approval puts him in a class to which it may not be distributed. For
    large risks these rules do not hold (art. 121-ter).
    [DLGS:2005:209 art. 30-decies] «le categorie di clienti ai quali il prodotto non puo' essere distribuito» -/
def clientAdmitted (largeRisk clientExcluded : Bool) : Bool := largeRisk || !clientExcluded

/-- Whether a distributor of products that others make has arranged to know them and their target market. Not for large risks. The words
    point to paragraph 5 of art. 30-decies for the information, but it is paragraph 6 that has the maker pass it on:
    [DLGS:2005:209 art. 30-decies] «trasmettono ai distributori di prodotti assicurativi tutte le informazioni rilevanti»
    [DLGS:2005:209 art. 121-bis] «Fermi restando gli obblighi di cui al presente Titolo», «i distributori di prodotti assicurativi non
    realizzati in proprio adottano opportune disposizioni per ottenere», «per comprendere le caratteristiche e il mercato di
    riferimento individuato per ciascun prodotto assicurativo»
    [DLGS:2005:209 art. 121-ter] «non si applicano ai prodotti assicurativi che consistono nell'assicurazione dei grandi rischi», «Fatta
    salva l'applicazione alle imprese di assicurazione e agli intermediari che realizzano prodotti» -/
def knowsProduct (ownProduct largeRisk informationArranged marketUnderstood : Bool) : Bool :=
  ownProduct || largeRisk || (informationArranged && marketUnderstood)

/-! ## Insurance-based investment products -/

inductive InvestmentInfo where
  /-- Whether suitability will be reviewed periodically; only where advice is given. -/
  | periodicReview
  | risks | allCostsAndPayments
  /-- Costs added up, with their effect on the return. -/
  | totalCostAndEffect
  /-- Costs one by one; only on request. -/
  | itemisedCosts
  deriving DecidableEq, Repr

/-- Information due before the contract. [DLGS:2005:209 art. 121-sexies] «Fatti salvi gli articoli 120, commi 1 e 2, e 120-bis, commi 1 e
    2», «a) in caso di prestazione di consulenza, la comunicazione se», «fornira' al contraente una valutazione periodica
    dell'adeguatezza», «b)» «opportune indicazioni e avvertenze sui rischi», «c)» «il costo del prodotto di investimento assicurativo
    consigliato o offerto al contraente e le modalita' di pagamento», «sono comunicate in forma aggregata per permettere al contraente di
    conoscere il costo totale e il suo effetto complessivo sul rendimento dell'investimento. Su richiesta del contraente, i costi e gli
    oneri sono comunicati in forma analitica.» -/
def investmentInfoDue (advice itemsAsked : Bool) : List InvestmentInfo :=
  [.risks, .allCostsAndPayments, .totalCostAndEffect] ++ (if advice then [.periodicReview] else []) ++
    (if itemsAsked then [.itemisedCosts] else [])

/-- Last day of the next statement of costs, where statements are needed; none are due otherwise.
    [DLGS:2005:209 art. 121-sexies] «Se necessario, tali informazioni sono fornite al contraente con periodicita' regolare, e comunque
    almeno annuale, per tutto il periodo dell'investimento.» -/
def nextCostStatement (last : Date) (needed : Bool) : Option Date := if needed then some (plainExpiry last (.years 1)) else none

/-- Whether a fee, commission or other benefit paid to or by someone other than the client is allowed. `conforms`: to the rules of the
    Union and the regulation of IVASS, which are not modelled.
    [DLGS:2005:209 art. 121-sexies] «Fatto salvo l'articolo 120-bis, commi 1 e 3», «quando pagano o percepiscono un onorario o una
    commissione o forniscono o ricevono benefici non monetari», «da un qualsiasi soggetto diverso dal contraente o da una persona che
    agisce per conto del contraente medesimo, solo se operano in conformita' alle disposizioni dell'Unione europea direttamente applicabili
    e alle disposizioni stabilite dall'IVASS» -/
def inducementOk (withThirdParty : Bool) (conforms : Option Bool) : Option Bool := if withThirdParty then conforms else some true

/-- What is known of the client. -/
structure Profile where
  knowledgeAndExperience : Bool
  /-- Financial situation, ability to bear losses included. -/
  finances : Bool
  /-- Aims, tolerance of risk included. -/
  aims : Bool

/-- A sale with advice. Client's data first, then a suitable product, and with a package the package as a whole. The needs of art. 119-ter
    come first in any case (`Sale.follows`). When advice must be given is left to IVASS. `clientExcluded` as in `unadvisedSaleOk`. The duty
    to tell which clients are excluded stands in the paragraph on sales without advice; if that was not done here, `none`.
    [DLGS:2005:209 art. 121-septies] «Fatto salvo l'articolo 119-ter, commi 1 e 2», «acquisiscono anche le informazioni necessarie in merito
    alle conoscenze ed esperienze del contraente in relazione al tipo di investimento, alla sua situazione finanziaria, tra cui la sua
    capacita' di sostenere perdite, e ai suoi obiettivi di investimento, inclusa la sua tolleranza al rischio», «di raccomandare al
    contraente i prodotti di investimento assicurativi che siano a lui adeguati», «l'intero pacchetto raccomandato deve rispondere ai
    requisiti di adeguatezza» -/
def advisedSaleOk (p : Profile) (productSuitable : Finding) (package : Bool) (packageSuitable : Finding)
    (excludedGroupTold clientExcluded : Bool) : Option Bool :=
  allMet [some (p.knowledgeAndExperience && p.finances && p.aims), met productSuitable,
    if package then met packageSuitable else some true, some !clientExcluded, if excludedGroupTold then some true else none]

/-- Whether the client may be charged for advice on such a product. `true` only means that this sentence does not forbid it.
    [DLGS:2005:209 art. 121-septies] «quando e' obbligatoria o quando e' svolta su iniziativa del distributore, non deve gravare
    economicamente sui clienti» -/
def adviceMayBeCharged (compulsory onSellersInitiative : Bool) : Bool := !(compulsory || onSellersInitiative)

/-- Outcome of the questions about knowledge and experience in a sale without advice. -/
inductive Appropriateness where
  | appropriate | notAppropriate
  /-- The client gave no or not enough information. -/
  | cannotTell
  deriving DecidableEq, Repr

/-- A sale without advice. The product may be sold after the warning: the article asks to inform, and does not forbid the sale.
    `excludedGroupTold`: the client was told to which clients the product may not be distributed; `clientExcluded`: he is one of them,
    [DLGS:2005:209 art. 30-decies] «le categorie di clienti ai quali il prodotto non puo' essere distribuito». With a package the check is
    on the whole.
    [DLGS:2005:209 art. 121-septies] «Fatto salvo l'articolo 119-ter, commi 1, 2 e 3», «chiede al contraente di fornire informazioni in
    merito alle sue conoscenze ed esperienze in materia di investimenti», «accerta che l'intero pacchetto sia appropriato nel suo insieme»,
    «informa il contraente se ritiene, sulla base delle informazioni ottenute a norma del comma 4, che il prodotto non sia appropriato»,
    «della fascia di clientela alla quale il prodotto non puo' essere distribuito», «Se il contraente non fornisce le informazioni di cui
    al comma 4 o fornisce informazioni insufficienti», «lo informa che tale circostanza pregiudica la capacita'» -/
def unadvisedSaleOk (asked : Bool) (outcome : Appropriateness)
    (package packageChecked warned excludedGroupTold clientExcluded : Bool) : Bool :=
  asked && (!package || packageChecked) && (outcome == .appropriate || warned) && excludedGroupTold && !clientExcluded

/-- Whether the statement of suitability came as ordered, on a durable medium. `complete`: it says that advice was given and how it answers
    the preferences, aims and other features of the client. `prevented`: the contract was made by a means of distance
    communication that does not let it be handed over before.
    [DLGS:2005:209 art. 121-septies] «su un supporto durevole, prima della conclusione del contratto, una dichiarazione di adeguatezza in
    cui sia indicata la fornitura della consulenza e in che modo essa risponda alle preferenze, agli obiettivi e ad altre caratteristiche
    del contraente», «puo' fornire la dichiarazione di adeguatezza su un supporto durevole subito dopo la sottoscrizione del contratto, a
    condizione che: a) il contraente abbia accettato di ricevere la dichiarazione di adeguatezza subito dopo la conclusione del
    contratto; b)» «abbia dato al contraente la possibilita' di ritardare la conclusione del contratto» -/
def suitabilityStatementOk (complete durable before rightAfter prevented accepted couldDelay : Bool) : Bool :=
  complete && durable && (before || (rightAfter && prevented && accepted && couldDelay))

/-- After the contract is allowed only at a distance: across a desk the client's consent does not help. -/
theorem no_late_statement_at_desk (w d r a c : Bool) : suitabilityStatementOk w d false r false a c = false := by
  simp [suitabilityStatementOk]

/-- What follows the contract: file, reports on a durable medium with periodic notices, and an updated statement of suitability in the
    periodic report if a periodic review was announced. For how long the file is kept the article does not say.
    [DLGS:2005:209 art. 121-septies] «mantiene evidenza dei documenti in cui sono precisati i diritti e gli obblighi delle parti», «su un
    supporto durevole, adeguate relazioni sui servizi prestati, che includono comunicazioni periodiche», «la relazione periodica contiene
    una dichiarazione aggiornata che spieghi in che modo il prodotto di investimento assicurativo corrisponde alle preferenze» -/
def afterSaleOk (fileKept durableReports reviewAnnounced updatedStatement : Bool) : Bool :=
  fileKept && durableReports && (!reviewAnnounced || updatedStatement)

/-! ## Information documents -/

inductive ProductKind where
  | damage
  /-- Life insurance that is not an investment product. -/
  | life
  | investment
  deriving DecidableEq, Repr

inductive Document where
  | dip | dipLife | kid | additional
  deriving DecidableEq, Repr

/-- [DLGS:2005:209 art. 185] «a) il documento informativo precontrattuale per i prodotti assicurativi danni di cui all'articolo 185-bis»,
    «b) il documento informativo precontrattuale per i prodotti assicurativi vita di cui all'articolo 185-ter, diversi da quelli indicati
    alla lettera c)», «c) il documento informativo per i prodotti di investimento redatto in conformita' a quanto stabilito dal regolamento
    (UE) n. 1286/2014», «redigono altresi' il documento informativo precontrattuale aggiuntivo» -/
def documentsDue : ProductKind → List Document
  | .damage => [.dip, .additional]
  | .life => [.dipLife, .additional]
  | .investment => [.kid, .additional]

/-- The additional document. `noAdvertising`: only what completes the other one, nothing promotional.
    [DLGS:2005:209 art. 185] «Fatto salvo quanto previsto dal testo unico dell'intermediazione finanziaria», «le informazioni, diverse da
    quelle pubblicitarie o promozionali, integrative e complementari», «contiene il riferimento alla relazione sulla solvibilita' e sulla
    condizione finanziaria dell'impresa», «indica la procedura da seguire in caso di reclamo, l'organismo o l'autorita' eventualmente
    competente e la legge applicabile» -/
def additionalDocumentOk (completes : Finding) (noAdvertising solvencyReport complaints applicableLaw : Bool) : Option Bool :=
  allMet [met completes, some (noAdvertising && solvencyReport && complaints && applicableLaw)]

/-- Contents and features of the standard documents for damage and life insurance. -/
inductive Item where
  | conciseAndAutonomous | legibleLayout | accurate | readableInBlackAndWhite | agreedLanguage | titleOnTop | refersToOtherDocuments
  | kindOfInsurance | coverSumAndExcludedRisks | premiumPayment | exclusions | dutiesAtStart | dutiesDuring
  /-- Duties when a claim is made. -/
  | dutiesOnClaim
  /-- Papers to hand in after a loss. -/
  | papersOnLoss
  | termsWithDates | termination
  deriving DecidableEq, Repr

/-- [DLGS:2005:209 art. 185-bis] «a) e' un documento sintetico e autonomo; b) e' presentato e strutturato in modo tale da essere chiaro e
    di facile lettura e ha caratteri di dimensione leggibile», «e) e' preciso e non fuorviante», «g) contiene la dichiarazione in base alla
    quale le informazioni precontrattuali e contrattuali complete sono fornite in altri documenti», «d) le principali esclusioni per le
    quali non e' possibile presentare una richiesta di risarcimento; e) gli obblighi all'inizio del contratto; f) gli obblighi nel corso
    della durata del contratto; g) gli obblighi in caso di presentazione di una richiesta di risarcimento; h) le condizioni del contratto,
    inclusa la data di inizio e di fine del periodo di copertura; i) le modalita' di risoluzione del contratto»
    [DLGS:2005:209 art. 185-ter] «informazioni accurate, corrette, chiare, non fuorvianti e coerenti con la documentazione del prodotto»,
    «c) non e' meno comprensibile nel caso in cui, prodotto originariamente a colori, sia stampato o fotocopiato in bianco e nero», «g) la
    documentazione da presentare nel caso di sinistro», «secondo il formato standardizzato come definito dall'IVASS con regolamento».
    For investment products the regulation of the Union decides: `none`. -/
def itemsDue : ProductKind → Option (List Item)
  | .damage => some [.conciseAndAutonomous, .legibleLayout, .accurate, .readableInBlackAndWhite, .agreedLanguage, .titleOnTop,
      .refersToOtherDocuments, .kindOfInsurance, .coverSumAndExcludedRisks, .premiumPayment, .exclusions, .dutiesAtStart, .dutiesDuring,
      .dutiesOnClaim, .termsWithDates, .termination]
  | .life => some [.conciseAndAutonomous, .accurate, .readableInBlackAndWhite, .agreedLanguage, .titleOnTop, .refersToOtherDocuments,
      .kindOfInsurance, .coverSumAndExcludedRisks, .premiumPayment, .exclusions, .dutiesAtStart, .dutiesDuring, .papersOnLoss,
      .termsWithDates, .termination]
  | .investment => none

/-! ## Disputes and penalties -/

/-- Whether an insurer or intermediary, accessory ones included, has joined the systems for disputes with clients as ordered.
    [DLGS:2005:209 art. 187.1] «Fermo restando quanto previsto dall'articolo 32-ter del decreto legislativo 24 febbraio 1998, n. 58»,
    «aderiscono ai sistemi di risoluzione stragiudiziale delle controversie con la clientela relative alle prestazioni e ai servizi
    assicurativi derivanti da tutti i contratti di assicurazione, senza alcuna esclusione» -/
def joinedDisputeSystem (joined someContractsExcluded : Bool) : Bool := joined && !someContractsExcluded

/-- Whether a client who has used the system must still go through mediation or assisted negotiation. `coveredByDecree`: a dispute of the
    kind the ministerial decree lists; outside it the article does not say. He keeps every other remedy.
    [DLGS:2005:209 art. 187.1] «e' alternativo all'esperimento delle procedure di mediazione e di negoziazione assistita», «non pregiudica
    il ricorso ad ogni altro strumento di tutela previsto dall'ordinamento» -/
def mediationStillNeeded (usedSystem coveredByDecree : Bool) : Option Bool := if usedSystem && coveredByDecree then some false else none

/-- Least and greatest fine of an intermediary for a breach of the articles that art. 324 lists; reprimand, censure and removal from the
    register are the other penalties. `turnover`: of a company; `none`: a natural person. Not modelled, for insurance-based investment
    products: the greatest fine can be twice the profit made or the loss avoided, and for breaches of artt. 119-bis to 121 and 121-quinquies
    to 121-septies IVASS fines only agents, brokers, their staff and direct producers, not banks.
    [DLGS:2005:209 art. 324] «fino al doppio dell'ammontare dei profitti ricavati o delle perdite evitate», «nei soli confronti degli
    intermediari di cui all'articolo 109, comma 2, lettere a) e b), e relativi collaboratori»
    [DLGS:2005:209 art. 324] «da cinquemila euro a cinque milioni di euro oppure, se superiore, pari al cinque per cento del fatturato
    complessivo annuo», «per le persone fisiche, da mille euro a settecentomila euro» -/
def intermediaryFine : Option NatCents → NatCents × NatCents
  | some turnover => (euros 5000, max (euros 5000000) (applyBpsFloor turnover 500))
  | none => (euros 1000, euros 700000)

/-- The share of the turnover raises the greatest fine only of companies that turn over more than 100 million euros. -/
theorem fine_above_hundred_million (t : NatCents) (h : t ≤ euros 100000000) : (intermediaryFine (some t)).2 = euros 5000000 := by
  simp only [intermediaryFine, applyBpsFloor, euros, NatCents] at *; omega

end ItalianLaw.Business.InsuranceDistribution
