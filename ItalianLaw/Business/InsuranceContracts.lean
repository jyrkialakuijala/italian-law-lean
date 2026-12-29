import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Business.Consumers

/-!
# Insurance contracts: the insurance code

Contracts with insurers without authorisation, forbidden objects, wording, tied sales, compulsory cover of vehicles and
boats with its least sums and its duration, sale of the vehicle, withdrawal (distance sales, tariff changes, transfer and
winding-up of the insurer, life insurance), legal protection, capitalisation and the law that applies. Text: D.Lgs.
7 September 2005, n. 209, artt. 165–181, with the articles on void contracts, payment and compulsory cover that belong
to them.

Special law. [DLGS:2005:209 art. 165] «Fermo restando quanto diversamente disposto dal presente codice, i contratti di
assicurazione, coassicurazione e riassicurazione rimangono disciplinati dalle norme del codice civile»: for all else see
Civil/Insurance.lean. The rules here go before its `tacitExtension` (motor insurance), `proposalFirmUntil` (life
proposals) and, against the injured person, before every defence from the policy.

    COVERS DLGS:2005:209 165-181
    LEFT OUT DLGS:2005:209 1: only the definition of a vehicle is used
    LEFT OUT DLGS:2005:209 12: the ban on companies that insure only abroad
    LEFT OUT DLGS:2005:209 122: fines, and cover in other Member States
    LEFT OUT DLGS:2005:209 122-bis: the guarantee fund, historic vehicles and what decrees may add
    LEFT OUT DLGS:2005:209 127: the certificate, and that the insurer is bound to the injured for the time it states
    LEFT OUT DLGS:2005:209 132: tariffs, insurers authorised for fleets only, access to registers, complaints
    LEFT OUT DLGS:2005:209 168: against whom the injured person acts during a transfer
    LEFT OUT DLGS:2005:209 174: what the insurer must point out in a conflict, and independent lawyers if he insures both parties
    LEFT OUT DLGS:2005:209 175: definition of insurance of assistance
    LEFT OUT DLGS:2005:209 178: burden of proof of diligence in court, on the insurer for classes III and V
    LEFT OUT DLGS:2005:206 59-octies: modelled in Business/Consumers.lean
-/

namespace ItalianLaw.Business.InsuranceContracts

open ItalianLaw.Core

/-! ## Void contracts -/

inductive Defect where
  /-- The insurer is not authorised. -/
  | unauthorised
  /-- The insurer is forbidden to take on new business. -/
  | newBusinessForbidden
  /-- Tontine, or association to share out losses. -/
  | tontine
  /-- The risk of having to pay administrative penalties. -/
  | administrativePenalties
  /-- The price of ransom in a kidnapping. -/
  | ransom
  deriving DecidableEq, Repr

/-- Whether someone can have the contract declared void for one of these defects.
    [DLGS:2005:209 art. 167] «E' nullo il contratto di assicurazione stipulato con un'impresa non autorizzata o con un'impresa
    alla quale sia fatto divieto di assumere nuovi affari. 2. La nullita' puo' essere fatta valere solo dal contraente o
    dall'assicurato.»
    [DLGS:2005:209 art. 12] «Sono vietate le associazioni tontinarie o di ripartizione, le assicurazioni che hanno per oggetto
    il trasferimento del rischio di pagamento delle sanzioni amministrative e quelle che riguardano il prezzo del riscatto in
    caso di sequestro di persona. In caso di violazione del divieto il contratto e' nullo e si applica l'articolo 167, comma
    2.» -/
def mayInvokeNullity (_ : Defect) (policyholderOrInsured : Bool) : Bool := policyholderOrInsured

/-- What the insurer must give back after the judgment, and what he can claim back of the indemnities he paid.
    [DLGS:2005:209 art. 167] «La pronuncia di nullita' obbliga alla restituzione dei premi pagati. In ogni caso non sono
    ripetibili gli indennizzi e le somme eventualmente corrisposte o dovute dall'impresa agli assicurati ed agli altri aventi
    diritto a prestazioni assicurative.» -/
def afterNullity (premiums _indemnitiesPaid : NatCents) : NatCents × NatCents := (premiums, 0)

/-- The insurer never gains by the nullity: he cannot invoke it, returns all premiums and recovers nothing. -/
theorem insurer_never_gains (d : Defect) (p i : NatCents) :
    mayInvokeNullity d false = false ∧ afterNullity p i = (p, 0) := ⟨rfl, rfl⟩

/-! ## Wording and payment -/

inductive ClauseKind where
  | forfeiture
  | nullity
  | limitOfCover
  | burdenOnInsured
  | other
  deriving DecidableEq, Repr

/-- Whether a clause is worded as the code asks. The article does not say what follows if it is not.
    [DLGS:2005:209 art. 166] «Il contratto e ogni altro documento consegnato dall'impresa al contraente va redatto in modo
    chiaro ed esauriente. 2. Le clausole che indicano decadenze, nullita' o limitazione delle garanzie ovvero oneri a carico del
    contraente o dell'assicurato sono riportate mediante caratteri di particolare evidenza.» -/
def wordedAsRequired (k : ClauseKind) (clear standsOut : Bool) : Bool :=
  clear && (k == .other || standsOut)

/-- Whether a premium handed to an intermediary counts as paid to the insurer. `broker`: entered in section b of the register;
    then the agreement with the insurer must provide for it.
    [DLGS:2005:209 art. 118] «Il pagamento del premio eseguito in buona fede all'intermediario o ai suoi collaboratori si
    considera effettuato direttamente all'impresa di assicurazione. Salvo prova contraria a carico dell'impresa o
    dell'intermediario, le somme dovute agli assicurati ed agli altri aventi diritto a prestazioni assicurative si considerano
    effettivamente percepite dall'avente diritto solo col rilascio di quietanza scritta.»
    [DLGS:2005:209 art. 118] «esclusivamente se tali attivita' sono espressamente previste dall'accordo sottoscritto con
    l'impresa» -/
def premiumCountsAsPaid (goodFaith broker providedInAgreement : Bool) : Bool :=
  goodFaith && (!broker || providedInAgreement)

/-! ## Compulsory cover -/

/-- A thing that moves on the ground. Speeds in kilometres an hour and weights in kilograms, as in the text. -/
structure Machine where
  mechanicalForceOnly : Bool
  onRails : Bool
  designSpeed : Nat
  netWeight : Nat
  /-- A trailer meant for such a vehicle, coupled or not. -/
  trailer : Bool
  /-- A light electric vehicle named in the ministerial decree. -/
  lightElectricByDecree : Bool
  wheelchair : Bool
  deriving DecidableEq, Repr

/-- Whether it is a vehicle for the insurance duty; `none` for a wheelchair fast or heavy enough for number 1: the exception for
    wheelchairs begins by saving numbers 1 and 2, so it is unclear whether it reaches them.
    [DLGS:2005:209 art. 1] «qualsiasi veicolo a motore azionato esclusivamente da una forza meccanica che circola sul suolo ma non
    su rotaia, con: 1.1) una velocita' di progetto massima superiore a 25 km/h; o 1.2) un peso netto massimo superiore a 25 kg e una
    velocita' di progetto massima superiore a 14 km/h; 2) qualsiasi rimorchio destinato ad essere utilizzato con un veicolo di cui
    al numero 1)», «i veicoli elettrici leggeri individuati con apposito decreto»
    [DLGS:2005:209 art. 1] «Fatti salvi i numeri 1) e 2) della lettera rrr) del comma 1, le sedie a rotelle destinate esclusivamente ad
    essere utilizzate da persone con disabilita' fisiche non sono considerate veicoli» -/
def Machine.isVehicle (m : Machine) : Option Bool :=
  let numbers1And2 := m.trailer || (m.mechanicalForceOnly && !m.onRails && (decide (25 < m.designSpeed) ||
    (decide (25 < m.netWeight) && decide (14 < m.designSpeed))))
  if m.wheelchair then (if numbers1And2 then none else some false) else some (numbers1And2 || m.lightElectricByDecree)

/-- Reasons for which a vehicle need not be insured. -/
structure Release where
  /-- Formally withdrawn from circulation, or its use forbidden by an authority. -/
  withdrawnOrForbidden : Bool
  /-- Lasting unfitness for use as a means of transport. -/
  unfit : Bool
  /-- Use suspended at the request of the owner, by formal notice to the insurer, and registered. -/
  suspended : Bool
  /-- Unregistered forklift within a firm, vehicle used only in closed areas of railways, ports and airports, or unregistered
      farm machine used only on closed land, each covered by another liability policy. -/
  closedAreaWithOtherPolicy : Bool
  deriving DecidableEq, Repr

/-- Whether the vehicle must be insured for liability to third persons. Standing still or being used on private land does not free
    from it.
    [DLGS:2005:209 art. 122] «qualora utilizzati conformemente alla funzione del veicolo in quanto mezzo di trasporto al momento
    dell'incidente», «a prescindere dalle caratteristiche del veicolo, dal terreno su cui e' utilizzato e dal fatto che sia fermo
    o in movimento», «riguarda anche i veicoli utilizzati esclusivamente in zone il cui accesso e' soggetto a restrizioni»
    [DLGS:2005:209 art. 122-bis] «In deroga a quanto disposto dall'articolo 122, comma 1,», «i veicoli formalmente ritirati dalla
    circolazione nonche' quelli il cui uso e' vietato, in via temporanea o permanente», «coperti da polizza assicurativa per la
    responsabilita' civile verso terzi diversa dall'assicurazione obbligatoria», «quando il veicolo non e' idoneo all'uso come mezzo
    di trasporto», «quando l'utilizzo del veicolo e' stato volontariamente sospeso» -/
def mustInsure (m : Machine) (r : Release) : Option Bool :=
  if r.withdrawnOrForbidden || r.unfit || r.suspended || r.closedAreaWithOtherPolicy then some false else m.isVehicle

/-- Months in a year for which the use can be suspended. `historic`: vehicle of art. 60 of the road code.
    [DLGS:2005:209 art. 122-bis] «non puo' avere una durata superiore a dieci mesi, rispetto all'annualita'»
    [DLGS:2005:209 art. 122-bis] «non puo' avere una durata superiore a undici mesi, rispetto all'annualita'» -/
def suspensionAllowed (historic : Bool) (months : Nat) : Bool := decide (months ≤ if historic then 11 else 10)

/-- Whether a boat must be insured; pleasure craft for injury to persons only.
    [DLGS:2005:209 art. 123] «Le unita' da diporto, con esclusione delle unita' non dotate di
    motore, non possono essere poste in navigazione in acque ad uso pubblico o su aree a queste equiparate se non siano coperte
    dall'assicurazione della responsabilita' civile verso terzi»
    [DLGS:2005:209 art. 123] «di stazza lorda non superiore a venticinque tonnellate che siano muniti di motore inamovibile di
    potenza superiore a tre cavalli fiscali e adibiti ad uso privato, diverso dal diporto, o al servizio pubblico di trasporto di
    persone»
    The rules on motor vehicles hold for them as far as they fit. Kinds that the regulation leaves out are not modelled, nor
    removable engines, which carry the duty with them: [DLGS:2005:209 art. 123] «indipendentemente dall'unita' alla quale vengono
    applicati». -/
def boatMustBeInsured (pleasure engine publicWaters privateOrPassengerService : Bool) (grossTons fiscalHorsepower : Nat) :
    Bool :=
  (pleasure && engine && publicWaters) ||
    (!pleasure && engine && privateOrPassengerService && decide (grossTons ≤ 25) && decide (3 < fiscalHorsepower))

/-- Least sums for each accident: persons, things. -/
structure Sums where
  persons : NatCents
  things : NatCents
  deriving DecidableEq, Repr

/-- The least sums. `indexed`: new amounts for letters a and b, if any: they change every five years from 22 December 2021 by acts
    that are not in the text, so from 22 December 2026 the printed figures may be out of date. `bus`: categories M2 and M3, whose
    amounts are not indexed.
    [DLGS:2005:209 art. 128] «a) nel caso di danni alle persone un importo di euro 6.450.000 per sinistro, indipendentemente dal
    numero delle vittime; b) nel caso di danno alle cose, euro 1.300.000 per sinistro»
    [DLGS:2005:209 art. 128] «pari a euro 30.000.000 per sinistro per i danni alle persone, indipendentemente dal numero delle
    vittime, e a euro 2.000.000 per sinistro per i danni alle cose»
    [DLGS:2005:209 art. 128] «Ogni cinque anni dalla data del 22 dicembre 2021, gli importi di cui al comma 1, lettere a) e b), sono
    indicizzati automaticamente» -/
def leastSums (bus : Bool) (indexed : Option Sums) : Sums :=
  if bus then ⟨euros 30000000, euros 2000000⟩ else indexed.getD ⟨euros 6450000, euros 1300000⟩

/-- [DLGS:2005:209 art. 128] «il contratto e' stipulato per somme non inferiori ai seguenti importi» -/
def sumsSuffice (bus : Bool) (indexed : Option Sums) (agreed : Sums) : Bool :=
  decide ((leastSums bus indexed).persons ≤ agreed.persons) && decide ((leastSums bus indexed).things ≤ agreed.things)

/-- One part cannot make up for the other: a policy of eight millions for persons and one for things is not enough. -/
theorem parts_do_not_compensate :
    sumsSuffice false none ⟨euros 6450000, euros 1300000⟩ = true ∧
    sumsSuffice false none ⟨euros 8000000, euros 1000000⟩ = false := by decide

/-- Who suffers the damage. -/
inductive Victim where
  | driverAtFault
  /-- Spouse not separated, partner, ascendants, descendants, and other relatives to the third degree who live with the driver or
      owner or are kept by them; the owner and those answerable with the driver; partners with unlimited liability. -/
  | closeToInsured
  | anyoneElse
  deriving DecidableEq, Repr

/-- Whether compulsory insurance serves the victim; passengers have it for injury whatever the title of the ride.
    [DLGS:2005:209 art. 129] «Non e' considerato terzo e non ha diritto ai benefici derivanti dal contratto di assicurazione
    obbligatoria il solo conducente del veicolo responsabile del sinistro. 2. Ferme restando la disposizione di cui all'articolo
    122, comma 2, e quella di cui al comma 1 del presente articolo, non sono inoltre considerati terzi e non hanno diritto ai
    benefici derivanti dai contratti di assicurazione obbligatoria, limitatamente ai danni alle cose»
    [DLGS:2005:209 art. 122] «L'assicurazione comprende la responsabilita' per i danni alla persona causati ai trasportati, qualunque
    sia il titolo in base al quale e' effettuato il trasporto.» -/
def servesVictim (v : Victim) (injury : Bool) : Bool :=
  match v with
  | .driverAtFault => false
  | .closeToInsured => injury
  | .anyoneElse => true

/-- What the insurer pays the injured person, and what he then has against the insured. `sum`: sum insured; `couldRefuse`: part of the
    payment that he could have refused or cut under the contract (a deductible, or a breach by the insured).
    [DLGS:2005:209 art. 144] «entro i limiti delle somme per le quali e' stata stipulata l'assicurazione. 2. Per l'intero massimale di
    polizza l'impresa di assicurazione non puo' opporre al danneggiato eccezioni derivanti dal contratto, ne' clausole che prevedano
    l'eventuale contributo dell'assicurato al risarcimento del danno. L'impresa di assicurazione ha tuttavia diritto di rivalsa verso
    l'assicurato nella misura in cui avrebbe avuto contrattualmente diritto di rifiutare o ridurre la propria prestazione.» -/
def directAction (damage sum couldRefuse : Nat) : NatCents × NatCents :=
  let paid := min damage sum
  (paid, min paid couldRefuse)

/-- A deductible is a matter between insurer and insured: it changes nothing for the injured person. -/
theorem deductible_not_opposable (damage sum c₁ c₂ : Nat) :
    (directAction damage sum c₁).1 = (directAction damage sum c₂).1 := rfl

/-- Last day of cover after the vehicle was put on the road against the will of the owner: the insurance has no effect from the day
    after the report to the police. The premium for the rest is refunded, net of tax and contribution, against the rule of art. 1896
    of the Civil Code.
    [DLGS:2005:209 art. 122] «L'assicurazione non ha effetto nel caso di circolazione avvenuta contro la volonta' del proprietario,
    dell'usufruttuario, dell'acquirente con patto di riservato dominio o del locatario in caso di locazione finanziaria, fermo quanto
    disposto dall'articolo 283, comma 1, lettera d), a partire dal giorno successivo alla denuncia presentata all'autorita' di
    pubblica sicurezza. In deroga all'articolo 1896, primo comma, secondo periodo, del codice civile l'assicurato ha diritto al
    rimborso del rateo di premio» -/
def lastCoverAfterTheft (reported : Date) : Date := reported

/-- Whether the insurer must accept a proposal for compulsory insurance on his published terms.
    [DLGS:2005:209 art. 132] «sono tenute ad accettare le proposte che sono loro presentate secondo le condizioni e le tariffe di cui
    al comma 1, fatta salva la necessaria verifica della correttezza dei dati»
    [DLGS:2005:209 art. 132] «risulti che le informazioni fornite dal contraente non siano corrette o veritiere, le imprese di
    assicurazione non sono tenute ad accettare le proposte loro presentate» -/
def mustAcceptMotorProposal (onPublishedTerms informationCorrect : Bool) : Bool := onPublishedTerms && informationCorrect

/-! ## Duration of compulsory insurance -/

/-- Whether the duration in months agreed for compulsory insurance of a vehicle or boat is one that the code allows; `byDecree`: a
    scheme for seasonal use, sale, demolition or export that a decree provides. The article does not say what replaces another.
    [DLGS:2005:209 art. 170-bis] «ha durata annuale o, su richiesta dell'assicurato, di anno piu' frazione»
    [DLGS:2005:209 art. 122-bis] «la cui durata puo' essere inferiore al termine di cui all'articolo 170-bis»
    Reading adopted: "year and a fraction" is less than two years. -/
def motorDurationAllowed (months : Nat) (insuredAsked byDecree : Bool) : Bool :=
  months == 12 || (insuredAsked && decide (12 < months ∧ months < 24)) || (byDecree && decide (0 < months ∧ months < 12))

/-- What is insured. -/
inductive Cover where
  | motorLiability
  /-- Theft, fire and the like, in the same contract as the liability or in one made at the same time that covers both. -/
  | accessoryWithMotor
  | anotherRisk
  deriving DecidableEq, Repr

/-- Whether a clause of tacit renewal stands; `none`: this code does not decide, see `Insurance.tacitExtension`.
    [DLGS:2005:209 art. 170-bis] «si risolve automaticamente alla sua scadenza naturale e non puo' essere tacitamente rinnovato, in
    deroga all'articolo 1899, primo e secondo comma, del codice civile»
    [DLGS:2005:209 art. 170-bis] «si applica anche alle assicurazioni dei rischi accessori al rischio principale della responsabilita'
    civile derivante dalla circolazione dei veicoli, qualora lo stesso contratto, ovvero un altro contratto stipulato
    contestualmente, garantisca simultaneamente sia il rischio principale sia i rischi accessori» -/
def tacitRenewalStands : Cover → Option Bool
  | .motorLiability | .accessoryWithMotor => some false
  | .anotherRisk => none

/-- Last day on which the old motor policy still covers; `newPolicyFrom`: first day of effect of the new one. The insurer must also
    warn at least thirty days before the expiry.
    [DLGS:2005:209 art. 170-bis] «con preavviso di almeno trenta giorni e a mantenere operante, non oltre il quindicesimo giorno
    successivo alla scadenza del contratto, la garanzia prestata con il precedente contratto assicurativo fino all'effetto della nuova
    polizza»
    (For expiries between 21 February and 31 July 2020 fifteen days more.) -/
def motorCoverUntil (expiry : Date) (newPolicyFrom : Option Date) : Date :=
  let fifteenth := expiry.addDays 15
  match newPolicyFrom with
  | some d => if d ≤ fifteenth then d.max expiry else fifteenth
  | none => fifteenth

theorem cover_after_expiry_example :
    motorCoverUntil ⟨2026, 3, 31⟩ none = ⟨2026, 4, 15⟩ ∧
    motorCoverUntil ⟨2026, 3, 31⟩ (some ⟨2026, 4, 4⟩) = ⟨2026, 4, 4⟩ ∧
    motorCoverUntil ⟨2026, 3, 31⟩ (some ⟨2026, 5, 4⟩) = ⟨2026, 4, 15⟩ := by decide

/-! ## Tied sales -/

inductive Tie where
  /-- No compulsory motor policy without another insurance, bank or financial contract. -/
  | required
  /-- A package, next to an offer of the policy alone, within the rules on banking and finance. -/
  | offeredBesideOthers
  /-- Security for the recovery of the deductible: without extra cost, and with a lower premium. -/
  | securityForDeductible (extraCost lowerPremium : Bool)
  deriving DecidableEq, Repr

/-- Whether the insurer may do so. The article does not say that the tied contract is void.
    [DLGS:2005:209 art. 170] «le imprese non possono subordinare la conclusione di un contratto per l'assicurazione obbligatoria della
    responsabilita' civile alla conclusione di ulteriori contratti assicurativi, bancari o finanziari. 2. In deroga al comma 1, al
    fine di garantire il recupero della franchigia eventualmente prevista a carico del contraente, le imprese possono pattuire idonee
    forme di garanzia, se le stesse non determinano spese aggiuntive e se il premio risulta inferiore»
    [DLGS:2005:209 art. 170] «In deroga al comma 1, le imprese possono proporre polizze», «a condizione che tali proposte non
    costituiscano l'unica offerta dell'impresa» -/
def Tie.permitted : Tie → Bool
  | .required => false
  | .offeredBesideOthers => true
  | .securityForDeductible extraCost lowerPremium => !extraCost && lowerPremium

/-! ## Sale of the vehicle -/

/-- What the seller chooses, once and for all, for the policy of a vehicle or boat that he sells. -/
inductive OnSale where
  | dissolve
  | assignToBuyer
  | moveToOtherVehicle
  deriving DecidableEq, Repr

/-- Premium returned to the seller; `none` if the policy moves to another vehicle: then the premium may be adjusted, and the text
    does not say how. `net`: premium without tax and obligatory contribution, for `total` days,
    of which `left` remain.
    [DLGS:2005:209 art. 171] «a scelta irrevocabile dell'alienante, uno dei seguenti effetti: a) la risoluzione del contratto a far
    data dal perfezionamento del trasferimento di proprieta', con diritto al rimborso del rateo di premio relativo al residuo periodo
    di assicurazione al netto dell'imposta pagata e del contributo obbligatorio di cui all'articolo 334; b) la cessione del contratto di
    assicurazione all'acquirente; c) la sostituzione del contratto per l'assicurazione di altro veicolo», «previo l'eventuale conguaglio
    del premio»
    For other things that are insured the policy passes to the buyer, see `Insurance.buyerDeclinesBy`. Counted by days; rounded
    down. -/
def refundOnSale (choice : OnSale) (net left total : Nat) : Option NatCents :=
  match choice with
  | .dissolve => some (net * left / total)
  | .assignToBuyer => some 0
  | .moveToOtherVehicle => none

/-! ## Withdrawal -/

/-- Whether the policyholder may leave because the tariff rose; `rise` and `inflation` in basis points, `rise` without the changes
    from the rules of the tariff on the driver's record. The notice goes by registered letter with receipt, by hand or by fax, by the
    day of expiry.
    [DLGS:2005:209 art. 172] «In caso di variazioni tariffarie, escluse quelle connesse all'applicazione di regole evolutive nelle varie
    formule tariffarie, superiori al tasso programmato di inflazione, il contraente puo' recedere dall'assicurazione», «entro il giorno
    di scadenza del contratto. In tal caso non si applica a favore del contraente il termine di tolleranza previsto dall'articolo 1901,
    secondo comma, del codice civile.»
    Contracts tied to a motor policy can be ended with it: [DLGS:2005:209 art. 170] «compresi quelli bancari e finanziari, possono
    essere contestualmente risolti dal contraente nel caso previsto dall'articolo 172». -/
def leaveForTariff (rise inflation : BasisPoints) (notice expiry : Date) : Bool :=
  decide (inflation < rise) && decide (notice ≤ expiry)

/-- Days before the expiry by which the policyholder must give notice when the policy asks for `agreed` days.
    [DLGS:2005:209 art. 172] «Fatto salvo quanto previsto dal comma 1, la disdetta del contratto e' inviata a mezzo telefax o
    raccomandata almeno quindici giorni prima della data di scadenza indicata nella polizza. 3. Le disposizioni del presente articolo
    sono derogabili esclusivamente in senso piu' favorevole al contraente.»
    The article does not say to which insurance it applies: it names no class. A compulsory motor policy ends by itself
    (`tacitRenewalStands`). -/
def noticeOfTermination (agreed : Option Nat) : Nat := min 15 (agreed.getD 15)

/-- A policy that asks for sixty days gets fifteen; one that is content with five keeps five. -/
theorem long_notice_is_cut (n : Nat) :
    noticeOfTermination (some n) ≤ 15 ∧ (noticeOfTermination (some n) = n ↔ n ≤ 15) := by
  simp only [noticeOfTermination, Option.getD_some]; omega

/-- Last day on which a policyholder with domicile or seat in Italy can leave after a transfer of the insurer's contracts, also by merger
    or division; `none`: no such right. `abroad`: to an insurer with seat abroad or to a branch abroad; `fromOtherMemberState`: the
    transferring insurer is of another Member State.
    [DLGS:2005:209 art. 168] «non e' causa di risoluzione dei contratti, ma i contraenti che hanno il domicilio o, se persone giuridiche,
    la sede legale nel territorio della Repubblica possono recedere entro il termine di sessanta giorni dalla pubblicazione del
    provvedimento di autorizzazione, se il trasferimento avviene a favore di un'impresa di assicurazione che ha la sede legale
    all'estero oppure a favore di una sede secondaria all'estero»
    [DLGS:2005:209 art. 168] «possono recedere dai rispettivi contratti entro il termine di sessanta giorni dalla pubblicazione
    dell'avviso» -/
def leaveAfterTransferBy (inItaly abroad fromOtherMemberState : Bool) (published : Date) : Option Date :=
  if inItaly && (abroad || fromOtherMemberState) then some (plainExpiry published (.days 60)) else none

/-- Last day of cover once the winding-up of the insurer is published. `motor`: compulsory insurance, which covers within the least sums
    until the end of the contract or of the time paid for, `paidUntil`.
    [DLGS:2005:209 art. 169] «continuano a coprire i rischi fino al sessantesimo giorno successivo»
    [DLGS:2005:209 art. 169] «In deroga al comma 1, i contratti di assicurazione obbligatoria», «continuano, nei limiti delle somme minime
    per cui e' obbligatoria l'assicurazione, a coprire i rischi fino alla scadenza del contratto o del periodo di tempo per il quale e'
    stato pagato il premio»
    The insured can leave earlier: [DLGS:2005:209 art. 169] «Il recesso ha effetto dal giorno successivo a quello di ricevimento della
    comunicazione da parte della liquidazione.» For another contract that ends before the sixty days, its own end holds. -/
def coverInWindingUp (motor : Bool) (published paidUntil : Date) : Date :=
  if motor then paidUntil else (published.addDays 60).min paidUntil

/-! ## Distance sales -/

/-- Whether a consumer may still withdraw from an insurance contract made at a distance; `none` for contracts made before 19 June 2026.
    `lastDay`: `Consumers.financialWithdrawalEnd`, itself `none` when the time does not end; `excluded`:
    `Consumers.financialWithdrawalExcluded`.
    [DLGS:2005:209 art. 167-bis] «non puo' essere esercitato se: a) il contraente richiede all'impresa di assicurazione o
    all'intermediario assicurativo», «la liquidazione dell'indennizzo o delle somme assicurate, entro il termine previsto dall'articolo
    59-octies, comma 1, del codice del consumo», «b) il sinistro si verifica entro il termine previsto dall'articolo 59-octies, comma 1,
    del codice del consumo di cui al decreto legislativo n. 206 del 2005, in caso di polizza obbligatoria»
    [DLGS:2005:209 art. 167-bis] «si applicano a decorrere dal 19 giugno 2026 e ai contratti conclusi successivamente a tale data»:
    whether a contract of that very day is among them the words leave open.
    `performanceAsked`: he explicitly asked for performance within that time. Paragraph 2 has the insurer tell him that he then cannot
    withdraw, but paragraph 1 does not list the case and art. 59-octies(5) asks for full performance by both: `none`.
    [DLGS:2005:209 art. 167-bis] «informa il contraente che non puo' esercitare il diritto di recesso se richiede esplicitamente
    l'esecuzione del contratto» -/
def distanceWithdrawal (concluded notice : Date) (lastDay : Option Date) (excluded : Bool)
    (paymentAskedInTime compulsory lossInTime performanceAsked : Bool) : Option Bool :=
  if concluded ≤ (⟨2026, 6, 19⟩ : Date) then none
  else
    let stillOpen := !excluded && !paymentAskedInTime && !(compulsory && lossInTime) &&
      match lastDay with
      | some d => decide (notice ≤ d)
      | none => true
    if stillOpen && performanceAsked then none else some stillOpen

/-- A loss alone bars withdrawal only from a compulsory policy; asking for the money bars it from every policy. -/
theorem loss_and_claim (c n : Date) (l : Option Date) (h : ¬ c ≤ (⟨2026, 6, 19⟩ : Date)) (o p : Bool) :
    distanceWithdrawal c n l false false false true p = distanceWithdrawal c n l false false false false p ∧
    distanceWithdrawal c n l false false true true p = some false ∧
    distanceWithdrawal c n l false true o false p = some false := by
  simp [distanceWithdrawal, h]

/-- Fourteen days for a policy against damage made on 1 July 2026 whose terms came the same day. -/
theorem distance_example :
    distanceWithdrawal ⟨2026, 7, 1⟩ ⟨2026, 7, 15⟩
      (Consumers.financialWithdrawalEnd ⟨2026, 7, 1⟩ (some ⟨2026, 7, 1⟩) false true) false false false false false = some true ∧
    distanceWithdrawal ⟨2026, 7, 1⟩ ⟨2026, 7, 16⟩
      (Consumers.financialWithdrawalEnd ⟨2026, 7, 1⟩ (some ⟨2026, 7, 1⟩) false true) false false false false false = some false := by
  decide

/-! ## Life insurance and capitalisation -/

/-- Whether the proposal for an individual life policy can be revoked; `listedClass`: classes I, II, III and V. It then does not bind the
    proposer for the days of art. 1887 of the Civil Code (`Insurance.proposalFirmUntil`).
    [DLGS:2005:209 art. 176] «La proposta relativa ad un contratto individuale di assicurazione sulla vita di cui ai rami I, II, III e V
    dell'articolo 2, comma 1, e' revocabile.» «non si applicano ai contratti di durata pari od inferiore a sei mesi» -/
def proposalRevocable (individual listedClass : Bool) (months : Nat) : Bool :=
  individual && listedClass && decide (6 < months)

/-- Last day to give back what was paid with a revoked proposal.
    [DLGS:2005:209 art. 176] «devono essere restituite dall'impresa di assicurazione entro trenta giorni dal momento in cui ha ricevuto
    comunicazione della revoca». A term for performance: a last day that is a holiday is put off (art. 1187 of the Civil Code). -/
def refundAfterRevocationBy (received : Date) : Date := civilExpiry received (.days 30)

/-- Last day to withdraw from an individual life policy, for any policyholder and however it was sold; `none`: no such right. From
    capitalisation contracts one withdraws in the same way: [DLGS:2005:209 art. 179] «nei termini e con le modalita' di cui all'articolo
    177».
    [DLGS:2005:209 art. 177] «Il contraente puo' recedere da un contratto individuale di assicurazione sulla vita entro trenta giorni dal
    momento in cui ha ricevuto comunicazione che il contratto e' concluso.»
    [DLGS:2005:209 art. 177] «non si applicano ai contratti di durata pari od inferiore a sei mesi» -/
def leaveLifeBy (individual : Bool) (months : Nat) (toldConcluded : Date) : Option Date :=
  if individual && decide (6 < months) then some (plainExpiry toldConcluded (.days 30)) else none

/-- What the insurer returns, within thirty days from the notice. `usedUp`: part of the premium for the time in which the contract had
    effect; `expenses`: actual costs of issue; `quantified`: they are named and quantified in the proposal and in the contract.
    [DLGS:2005:209 art. 177] «rimborsa al contraente il premio eventualmente corrisposto, al netto della parte relativa al periodo per il
    quale il contratto ha avuto effetto. L'impresa di assicurazione ha diritto al rimborso delle spese effettivamente sostenute per
    l'emissione del contratto, a condizione che siano individuate e quantificate nella proposta e nel contratto.» -/
def lifeRefund (premium usedUp expenses : NatCents) (quantified : Bool) : NatCents :=
  premium - usedUp - (if quantified then expenses else 0)

/-- Costs that were not announced are the insurer's. -/
theorem unannounced_costs (p u e : NatCents) : lifeRefund p u e false = p - u := rfl

/-- A capitalisation contract. -/
structure Capitalisation where
  years : Nat
  /-- Contracts drawn in a year for early payment, and contracts issued; no draws: 0. -/
  drawnInYear : Nat
  issued : Nat
  /-- Months between two draws, if there are any. -/
  monthsBetweenDraws : Option Nat
  deriving DecidableEq, Repr

/-- Whether the duration and the draws are within the limits. The article does not say what follows if they are not.
    [DLGS:2005:209 art. 179] «non superiore, nell'anno, a cinque per ogni cento contratti emessi. I sorteggi devono essere effettuati ad
    intervalli non inferiori al semestre. 3. I contratti di capitalizzazione non possono avere durata inferiore a cinque anni.»
    Not modelled: each draw must take as many contracts as the one before, or more. -/
def Capitalisation.withinLimits (c : Capitalisation) : Bool :=
  decide (5 ≤ c.years) && decide (100 * c.drawnInYear ≤ 5 * c.issued) && decide (6 ≤ c.monthsBetweenDraws.getD 6)

/-- Whether surrender is allowed; `year`: year of the contract, from 1.
    [DLGS:2005:209 art. 179] «Il riscatto e' consentito a partire dal secondo anno ed a condizione che il contraente abbia corrisposto il
    premio per un'intera annualita'.» -/
def surrenderAllowed (year : Nat) (fullYearPaid : Bool) : Bool := decide (2 ≤ year) && fullYearPaid

/-! ## Legal protection -/

structure LegalProtection where
  /-- In one contract with other insurance. -/
  combined : Bool
  /-- Its content, conditions and premium are in a section of their own. -/
  ownSection : Bool
  /-- The contract expressly gives the insured the choice of the professional. -/
  choiceStated : Bool
  /-- Only for disputes from the use of road vehicles in Italy. -/
  onlyRoadVehiclesInItaly : Bool
  /-- Linked to an insurance of assistance after accident or breakdown of the same vehicle. -/
  linkedToAssistance : Bool
  /-- One of the two insurers also does liability insurance. -/
  insurerDoesLiability : Bool
  deriving DecidableEq, Repr

/-- Whether the contract has what the code asks. It does not say what follows if not; the right to choose stays even where the contract
    need not state it.
    [DLGS:2005:209 art. 173] «Qualora l'assicurazione di tutela legale sia prestata cumulativamente con altre assicurazioni, con un unico
    contratto, il suo contenuto, le condizioni contrattuali ad essa applicabili ed il relativo premio debbono essere indicati in
    un'apposita distinta sezione del contratto.»
    [DLGS:2005:209 art. 174] «deve espressamente prevedere in funzione di tutela dell'assicurato», «abbia la facolta' di scelta del
    professionista»
    [DLGS:2005:209 art. 174] «Fermo restando il diritto dell'assicurato di avvalersi della facolta' di cui al comma 1, non e' necessario che
    le condizioni di contratto prevedano espressamente la medesima facolta' quando sono cumulativamente soddisfatte le seguenti
    condizioni» -/
def LegalProtection.complete (l : LegalProtection) : Bool :=
  (!l.combined || l.ownSection) &&
  (l.choiceStated || (l.onlyRoadVehiclesInItaly && l.linkedToAssistance && !l.insurerDoesLiability))

/-- Whether a dispute on the handling of a claim can go to an arbitrator in equity instead of the court.
    [DLGS:2005:209 art. 174] «Tale seconda facolta' deve essere esplicitamente prevista nel contratto.» -/
def arbitratorAvailable (statedInContract : Bool) : Bool := statedInContract

/-! ## The law that applies -/

/-- Where the risk lies (damage) or the State of the commitment (life). -/
inductive Place where
  | italy
  | otherMemberState
  | thirdState
  deriving DecidableEq, Repr

inductive Governing where
  | italian
  /-- The law that the parties chose, within the limits of mandatory rules. -/
  | chosen
  | ofThatState
  /-- As the convention of Rome of 19 June 1980 says. -/
  | romeConvention
  deriving DecidableEq, Repr

/-- Law of an insurance contract under this code alone, subject to private international law; `none`: the text does not say whether the
    parties can choose when the risk is in another Member State.
    [DLGS:2005:209 art. 180] «sono regolati dalla legge italiana, ferme le norme di diritto internazionale privato, quando lo Stato membro di
    ubicazione del rischio e' la Repubblica italiana. 2. Le parti possono convenire di assoggettare il contratto alla legislazione di un
    altro Stato, salvo i limiti derivanti dall'applicazione di norme imperative.»
    [DLGS:2005:209 art. 180] «sono regolati dalla legislazione del medesimo Stato. 5. Qualora il rischio sia ubicato in uno Stato terzo, si
    applicano le disposizioni della Convenzione di Roma del 19 giugno 1980»
    [DLGS:2005:209 art. 181] «sono regolati dalla legge italiana, ferme le norme di diritto internazionale privato, quando lo Stato membro
    dell'obbligazione e' la Repubblica italiana. 2. Le parti possono tuttavia convenire di assoggettare il contratto alla legislazione di
    un altro Stato, salvo i limiti derivanti dall'applicazione di norme imperative.»
    The special rules of a State on a compulsory insurance prevail in any case: [DLGS:2005:209 art. 180] «prevalgono su quelle della legge
    applicabile al contratto». -/
def governingLaw (p : Place) (otherLawChosen : Bool) : Option Governing :=
  match p with
  | .italy => some (if otherLawChosen then .chosen else .italian)
  | .otherMemberState => if otherLawChosen then none else some .ofThatState
  | .thirdState => some .romeConvention

end ItalianLaw.Business.InsuranceContracts
