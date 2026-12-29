import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Suretyship, pledge, mortgage, antichresis and the forfeiture pact

COVERS RD:1942:262 1936-1957
COVERS RD:1942:262 1960-1964
COVERS RD:1942:262 2740-2744
COVERS RD:1942:262 2784-2899
LEFT OUT RD:1942:262 1949, 1951, 1954: against whom the surety who paid can turn; no condition or limit of the agreement
LEFT OUT RD:1942:262 2789, 2790, 2793, 2795, 2801-2805: custody, protection and collection of the thing or claim pledged while the pledge lasts
LEFT OUT RD:1942:262 2812-2816: conflicts of the mortgage with usufruct, surface right, emphyteusis, and leases
LEFT OUT RD:1942:262 2818-2820, 2828-2830: which judgments allow a mortgage, and on which goods; no agreement is involved
LEFT OUT RD:1942:262 2827, 2831, 2836, 2837, 2839, 2840, 2842-2845: work of the land registry and service of documents
LEFT OUT RD:1942:262 2850, 2851, 2853: formalities of the renewal and of simultaneous requests
LEFT OUT RD:1942:262 2856, 2857, 2870, 2871: subrogation and recourse among creditors and grantors
LEFT OUT RD:1942:262 2858-2867: position of the third purchaser in the enforcement, except for the clearing of artt. 2889-2893
LEFT OUT RD:1942:262 2877: costs of the reduction
LEFT OUT RD:1942:262 2883-2888: capacity and registry formalities for the cancellation
LEFT OUT RD:1942:262 2894-2898: conduct of the sale after a request by a creditor
LEFT OUT DLGS:1993:385 48-bis: cited only for when the conditional transfer may be agreed and when default is reached; estimate, notices and enforcement are missing
LEFT OUT DLGS:1993:385 120-quinquiesdecies: cited only for the clause of paragraphs 3 and 4
LEFT OUT RD:1942:262 1957: that the claim against the debtor also interrupts the limitation towards the surety
LEFT OUT RD:1942:262 2742: cited only for the release of the insurer; the use of the money for repairs is missing
LEFT OUT DLGS:2004:170 1, 2, 4: cited only for whom the decree reaches and for the appropriation clause of a pledge; the rest is in Civil/FinancialCollateral.lean
LEFT OUT DL:2016:59 1: cited only for the form of the non-possessory pledge and its appropriation clause; enforcement and ranking are missing

Three special laws are read besides the range. Two of them (artt. 48-bis and 1) let the creditor acquire the thing on
default; the third (art. 120-quinquiesdecies) leaves art. 2744 as it is. Other special laws
on securities (financial collateral, land credit) are not modelled.
Time limits are computed by the calendar without the extension for holidays: art. 2963 speaks of terms of
limitation only, and the articles read here give no extension of their own.
-/

namespace ItalianLaw.Civil.Security

open ItalianLaw.Core

/-! ## Suretyship: when it may be given -/

inductive DebtKind where
  | present
  | conditional
  | future
  deriving DecidableEq, Repr

structure Suretyship where
  willExpressed : Bool
  debt : DebtKind
  /-- The greatest amount guaranteed, if the agreement states one. -/
  maximum : Option NatCents
  principalValid : Bool
  /-- The principal obligation was taken on by a person without capacity. -/
  assumedByIncapable : Bool
  deriving DecidableEq, Repr

inductive Flaw where
  | willNotExpressed
  | noMaximum
  | principalInvalid
  deriving DecidableEq, Repr

/-- What is missing for a suretyship.
    [RD:1942:262 art. 1937] «La volonta' di prestare fideiussione deve essere espressa.»
    [RD:1942:262 art. 1938] «La fideiussione puo' essere prestata anche per un'obbligazione condizionale o
    futura con la previsione, in questo ultimo caso, dell'importo massimo garantito»
    [RD:1942:262 art. 1939] «La fideiussione non e' valida se non e' valida l'obbligazione principale, salvo che
    sia prestata per un'obbligazione assunta da un incapace.»
    The knowledge of the debtor is not needed: [RD:1942:262 art. 1936] «La fideiussione e' efficace anche se
    il debitore non ne ha conoscenza.» -/
def Suretyship.flaws (s : Suretyship) : List Flaw :=
  (if s.willExpressed then [] else [.willNotExpressed]) ++
  (if s.debt = .future ∧ s.maximum = none then [.noMaximum] else []) ++
  (if s.principalValid || s.assumedByIncapable then [] else [.principalInvalid])

/-- Whether the article itself says that the suretyship is not valid. Artt. 1937 and 1938 state what is
    needed, and not what follows if it is missing. -/
def Flaw.invalidityStated : Flaw → Bool
  | .principalInvalid => true
  | .willNotExpressed | .noMaximum => false

/-- The conditions of the three articles are met. -/
def Suretyship.meetsConditions (s : Suretyship) : Bool := s.flaws.isEmpty

/-- Only for future debts is a maximum needed: a surety for a conditional or present debt needs none. -/
theorem meetsConditions_iff (s : Suretyship) :
    s.meetsConditions = true ↔ s.willExpressed = true ∧ (s.debt = .future → s.maximum.isSome = true) ∧
      (s.principalValid = true ∨ s.assumedByIncapable = true) := by
  obtain ⟨w, d, m, v, i⟩ := s
  cases w <;> cases d <;> cases m <;> cases v <;> cases i <;>
    simp [Suretyship.meetsConditions, Suretyship.flaws]

/-- [RD:1942:262 art. 1940] «La fideiussione puo' essere prestata cosi' per il debitore principale, come per il
    suo fideiussore.» When the surety of a surety owes something.
    [RD:1942:262 art. 1948] «Il fideiussore del fideiussore non e' obbligato verso il creditore, se non nel caso
    in cui il debitore principale e tutti i fideiussori di questo siano insolventi, o siano liberati perche'
    incapaci.» One flag for the debtor and for each surety: insolvent, or released for incapacity. -/
def suretyOfSuretyBound (debtorFails : Bool) (suretiesFail : List Bool) : Bool :=
  debtorFails && suretiesFail.all id

/-- Whom a debtor bound to give a surety has to present.
    [RD:1942:262 art. 1943] «deve presentare persona capace, che possieda beni sufficienti a garantire
    l'obbligazione e che abbia o elegga domicilio nella giurisdizione della corte di appello in cui la
    fideiussione si deve prestare» -/
def acceptableSurety (capable sufficientGoods domicileInDistrict : Bool) : Bool :=
  capable && sufficientGoods && domicileInDistrict

/-- [RD:1942:262 art. 1943] «Quando il fideiussore e' divenuto insolvente, deve esserne dato un altro, tranne che
    la fideiussione sia stata prestata dalla persona voluta dal creditore.» -/
def replacementDue (insolvent chosenByCreditor : Bool) : Bool := insolvent && !chosenByCreditor

/-! ## Suretyship: how much and in what order -/

/-- What the suretyship extends to. `contraryPact`: the parties excluded all accessories and costs.
    [RD:1942:262 art. 1942] «Salvo patto contrario, la fideiussione si estende a tutti gli accessori del debito
    principale, nonche' alle spese per la denunzia al fideiussore della causa promossa contro il debitore
    principale e alle spese successive.» -/
def extent (capital accessoriesAndCosts : NatCents) (contraryPact : Bool) : NatCents :=
  if contraryPact then capital else capital + accessoriesAndCosts

/-- What the surety owes when the debtor owes `owed` (see `extent`) and `agreed` was promised (`none`: the
    whole debt).
    [RD:1942:262 art. 1941] «La fideiussione non puo' eccedere cio' che e' dovuto dal debitore, ne' puo' essere
    prestata a condizioni piu' onerose. Puo' prestarsi per una parte soltanto del debito o a condizioni meno
    onerose. La fideiussione eccedente il debito o contratta a condizioni piu' onerose e' valida nei limiti
    dell'obbligazione principale.»

    Reading adopted: the maximum of art. 1938, as the greatest amount guaranteed, also limits accessories
    and costs. The other reading adds them on top of it by art. 1942. -/
def Suretyship.owes (s : Suretyship) (owed : NatCents) (agreed : Option NatCents) : NatCents :=
  min owed (min (agreed.getD owed) (s.maximum.getD owed))

/-- A burden (an interest rate, a penalty) that is heavier when the number is higher: the surety bears it
    only up to that of the debtor. [RD:1942:262 art. 1941] «valida nei limiti dell'obbligazione principale» -/
def burdenOnSurety (onDebtor promised : Nat) : Nat := min onDebtor promised

/-- Whatever is promised, the surety never owes more than the debtor, nor more than the maximum; and a
    promise of too much is reduced, not lost. -/
theorem owes_bounds (s : Suretyship) (owed : NatCents) (agreed : Option NatCents) :
    s.owes owed agreed ≤ owed ∧ (∀ m, s.maximum = some m → s.owes owed agreed ≤ m) ∧
    (s.maximum = none → ∀ a, owed ≤ a → s.owes owed (some a) = owed) := by
  simp only [Suretyship.owes, NatCents] at *
  refine ⟨Nat.min_le_left _ _, fun m h => ?_, fun h a ha => ?_⟩
  · simp only [h, Option.getD_some]; omega
  · simp only [h, Option.getD_some, Option.getD_none]; omega

/-- Whether the surety who is sued can send the creditor to the goods of the debtor first.
    [RD:1942:262 art. 1944] «Il fideiussore e' obbligato in solido col debitore principale al pagamento del
    debito. Le parti pero' possono convenire che il fideiussore non sia tenuto a pagare prima dell'escussione
    del debitore principale. In tal caso, il fideiussore, che sia convenuto dal creditore e intenda valersi del
    beneficio dell'escussione, deve indicare i beni del debitore principale da sottoporre ad esecuzione. Salvo
    patto contrario, il fideiussore e' tenuto ad anticipare le spese necessarie.» -/
def debtorFirst (benefitAgreed goodsIndicated costsAdvanced costsPact : Bool) : Bool :=
  benefitAgreed && goodsIndicated && (costsAdvanced || costsPact)

/-- A third person who mortgaged goods for the debt of another has the benefit on the same condition.
    [RD:1942:262 art. 2868] «Chi ha costituito un'ipoteca a garanzia del debito altrui non puo' invocare il
    beneficio della preventiva escussione del debitore, se il beneficio non e' stato convenuto.» -/
def grantorDebtorFirst (benefitAgreed : Bool) : Bool := benefitAgreed

/-- Without an agreement the creditor may start from the surety or from the grantor. -/
theorem no_benefit_without_agreement (g c p : Bool) :
    debtorFirst false g c p = false ∧ grantorDebtorFirst false = false := ⟨rfl, rfl⟩

/-- Defences of the debtor that the surety can raise.
    [RD:1942:262 art. 1945] «Il fideiussore puo' opporre contro il creditore tutte le eccezioni che spettano al
    debitore principale, salva quella derivante dall'incapacita'.» -/
def suretyMayRaise (availableToDebtor fromIncapacity : Bool) : Bool := availableToDebtor && !fromIncapacity

/-- What one of several sureties for the same debt can be made to pay, times `solvent`.
    `own` is this surety's share; `solvent` the sum of the shares of the sureties solvent when the benefit is
    raised, this one included; `insolvent` the sum of the other shares.
    [RD:1942:262 art. 1946] «ciascuna di esse e' obbligata per l'intero debito, salvo che sia stato pattuito il
    beneficio della divisione»
    [RD:1942:262 art. 1947] «puo' esigere che il creditore riduca l'azione alla parte da lui dovuta. Se alcuno
    dei fideiussori era insolvente al tempo in cui un altro ha fatto valere il beneficio della divisione, questi
    e' obbligato per tale insolvenza in proporzione della sua quota, ma non risponde delle insolvenze
    sopravvenute.»

    Reading adopted: the proportion is that between the solvent sureties, so that the creditor loses nothing by
    an earlier insolvency. By the other reading the proportion is that to the whole debt, and a part of the
    insolvent share is lost (`other_reading_loses`). -/
def coSuretyOwesScaled (divisionAgreed : Bool) (own solvent insolvent : NatCents) : Nat :=
  if divisionAgreed then own * (solvent + insolvent) else (solvent + insolvent) * solvent

private theorem sum_map_mul (k : Nat) (xs : List Nat) : (xs.map (· * k)).sum = xs.sum * k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul]

/-- With the benefit of division the solvent sureties together pay the whole debt, and no more. -/
theorem division_covers_debt (shares : List NatCents) (insolvent : NatCents) :
    (shares.map fun s => coSuretyOwesScaled true s shares.sum insolvent).sum
      = (shares.sum + insolvent) * shares.sum := by
  simp only [coSuretyOwesScaled, ite_true]
  rw [sum_map_mul, Nat.mul_comm]

/-- By the other reading each of two solvent sureties for a third of 90 pays 30 + 30/3 = 40, and 10 of the 90
    are lost; by the one adopted each pays 45. -/
theorem other_reading_loses :
    coSuretyOwesScaled true 30 60 30 = 45 * 60 ∧ 2 * (30 * 90 + 30 * 30) = 80 * 90 := by decide

/-! ## Suretyship: payment and recourse -/

/-- A payment by the surety. Legal interest from the day of payment, or the higher one of the principal debt,
    comes in addition and is not counted here. -/
structure SuretyPayment where
  capital : NatCents
  interest : NatCents
  /-- Costs made after the surety gave the debtor notice of the claims. -/
  costsAfterNotice : NatCents
  /-- For a debtor without capacity: what was turned to the debtor's advantage. -/
  incapableAdvantage : Option NatCents
  debtorToldOfPayment : Bool
  debtorPaidToo : Bool

/-- What the surety can claim from the debtor.
    [RD:1942:262 art. 1950] «Il regresso comprende il capitale, gli interessi e le spese che il fideiussore ha
    fatte dopo che ha denunziato al debitore principale le istanze proposte contro di lui.»
    [RD:1942:262 art. 1950] «Se il debitore e' incapace, il regresso del fideiussore e' ammesso solo nei limiti di
    cio' che sia stato rivolto a suo vantaggio.»
    [RD:1942:262 art. 1952] «Il fideiussore non ha regresso contro il debitore principale se, per avere omesso di
    denunziargli il pagamento fatto, il debitore ha pagato ugualmente il debito.»
    [RD:1942:262 art. 1952] «In entrambi i casi e' fatta salva al fideiussore l'azione per la ripetizione contro il
    creditore.» That claim, and the defences of a debtor not told of the payment, are not modelled. -/
def SuretyPayment.recourse (p : SuretyPayment) : NatCents :=
  if !p.debtorToldOfPayment && p.debtorPaidToo then 0
  else
    let full := p.capital + p.interest + p.costsAfterNotice
    min full (p.incapableAdvantage.getD full)

/-- When the surety can ask the debtor for release or security before paying.
    [RD:1942:262 art. 1953] «1) quando e' convenuto in giudizio per il pagamento; 2) quando il debitore e' divenuto
    insolvente; 3) quando il debitore si e' obbligato di liberarlo dalla fideiussione entro un tempo determinato;
    4) quando il debito e' divenuto esigibile per la scadenza del termine; 5) quando sono decorsi cinque anni, e
    l'obbligazione principale non ha un termine, purche' essa non sia di tal natura da non potersi estinguere
    prima di un tempo determinato»

    Reading adopted: ground 3 is given by the promise alone, as printed, and not only once its time is over. -/
def reliefDue (sued insolvent releasePromised matured noTerm fixedByNature : Bool) (yearsPassed : Nat) : Bool :=
  sued || insolvent || releasePromised || matured || (noTerm && !fixedByNature && decide (5 ≤ yearsPassed))

/-! ## Suretyship: release -/

/-- Release of the surety for a future debt by later credit. That the creditor knew of a remarkable worsening
    has to be assessed.
    [RD:1942:262 art. 1956] «Il fideiussore per un'obbligazione futura e' liberato se il creditore, senza speciale
    autorizzazione del fideiussore, ha fatto credito al terzo, pur conoscendo che le condizioni patrimoniali di
    questo erano divenute tali da rendere notevolmente piu' difficile il soddisfacimento del credito.» -/
def releasedByCredit (d : DebtKind) (creditGiven authorized : Bool) (knewOfWorsening : Finding) : Option Bool :=
  if d = .future ∧ creditGiven = true ∧ authorized = false then knewOfWorsening.decide true false else some false

/-- Rules that protect the surety and that a clause may try to set aside in advance. -/
inductive Protection where
  /-- Art. 1956. -/
  | releaseByCredit
  /-- Art. 1955. -/
  | releaseByLostSubrogation
  /-- Art. 1957. -/
  | creditorTimeLimit
  deriving DecidableEq, Repr

/-- Whether an advance waiver stands. [RD:1942:262 art. 1956] «Non e' valida la preventiva rinuncia del
    fideiussore ad avvalersi della liberazione» Artt. 1955 and 1957 say nothing on a waiver: `none`. -/
def advanceWaiverStands : Protection → Option Bool
  | .releaseByCredit => some false
  | .releaseByLostSubrogation | .creditorTimeLimit => none

/-- Release because the creditor's conduct defeats the subrogation; for a surety and for a third person who
    granted a mortgage.
    [RD:1942:262 art. 1955] «La fideiussione si estingue quando, per fatto del creditore, non puo' avere effetto
    la surrogazione del fideiussore nei diritti, nel pegno, nelle ipoteche e nei privilegi del creditore.»
    [RD:1942:262 art. 2869] «L'ipoteca costituita dal terzo si estingue se, per fatto del creditore, non puo' avere
    effetto la surrogazione del terzo nei diritti, nel pegno, nelle ipoteche e nei privilegi del creditore.» -/
def releasedByLostSubrogation (subrogationImpossible byCreditorConduct : Bool) : Bool :=
  subrogationImpossible && byCreditorConduct

/-- The principal debt has fallen due. -/
structure Matured where
  due : Date
  /-- The suretyship was expressly limited to the term of the principal obligation. -/
  limitedToTerm : Bool
  /-- When the creditor brought the claim against the debtor. -/
  claim : Option Date
  /-- The claim was pursued with diligence. -/
  pursued : Bool

/-- Last day for the claim against the debtor.
    [RD:1942:262 art. 1957] «entro sei mesi»
    [RD:1942:262 art. 1957] «La disposizione si applica anche al caso in cui il fideiussore ha espressamente
    limitato la sua fideiussione allo stesso termine dell'obbligazione principale. In questo caso pero' l'istanza
    contro il debitore deve essere proposta entro due mesi.» -/
def Matured.lastDay (m : Matured) : Date :=
  Span.lastDay (.months (if m.limitedToTerm then 2 else 6)) m.due

/-- Whether the surety is still bound on a day after the maturity. Until the last day the creditor can still
    act, so the surety is bound.
    [RD:1942:262 art. 1957] «Il fideiussore rimane obbligato anche dopo la scadenza dell'obbligazione principale,
    purche' il creditore entro sei mesi abbia proposto le sue istanze contro il debitore e le abbia con diligenza
    continuate.» -/
def Matured.boundOn (m : Matured) (today : Date) : Bool :=
  decide (today ≤ m.lastDay) || (m.pursued && m.claim.any fun c => decide (c ≤ m.lastDay))

/-- Asking only the surety does not help the creditor: without a claim against the debtor the surety is
    free after the last day, whatever the agreement says on the term. -/
theorem silent_creditor_loses_surety (due today : Date) (l p : Bool)
    (h : ¬ today ≤ (Matured.mk due l none p).lastDay) : (Matured.mk due l none p).boundOn today = false := by
  simp [Matured.boundOn, h]

/-- A suretyship until the maturity of the debt does not end on that day; the creditor has two months. The
    same claim, three months after maturity, keeps an unlimited surety bound and comes too late for a limited
    one. -/
theorem limited_surety_example :
    (Matured.mk ⟨2026, 1, 31⟩ true none true).lastDay = ⟨2026, 3, 31⟩ ∧
    (Matured.mk ⟨2026, 1, 31⟩ false (some ⟨2026, 4, 30⟩) true).boundOn ⟨2027, 1, 1⟩ = true ∧
    (Matured.mk ⟨2026, 1, 31⟩ true (some ⟨2026, 4, 30⟩) true).boundOn ⟨2027, 1, 1⟩ = false := by decide

/-! ## Liability with all goods, and the reasons for being preferred -/

/-- Whether a clause that limits the goods with which the debtor answers is admitted.
    [RD:1942:262 art. 2740] «Il debitore risponde dell'adempimento delle obbligazioni con tutti i suoi beni
    presenti e futuri. Le limitazioni della responsabilita' non sono ammesse se non nei casi stabiliti dalla
    legge.» -/
def limitationAdmitted (caseSetByLaw : Bool) : Bool := caseSetByLaw

inductive Preference where
  | statutoryPrivilege
  | pledge
  | mortgage
  /-- Any other promise that one creditor will be paid before the others. -/
  | otherPromise
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2741] «I creditori hanno eguale diritto di essere soddisfatti sui beni del debitore, salve
    le cause legittime di prelazione. Sono cause legittime di prelazione i privilegi, il pegno e le ipoteche.» -/
def Preference.lawful : Preference → Bool
  | .statutoryPrivilege | .pledge | .mortgage => true
  | .otherPromise => false

/-- Whether an insurer who paid the owner is free towards the creditors with a security on the lost thing.
    `days` run from the loss, or, if the goods are immovables with registered mortgages, from the notice to
    those creditors.
    [RD:1942:262 art. 2742] «Gli assicuratori sono liberati qualora paghino dopo trenta giorni dalla perdita o dal
    deterioramento, senza che sia stata fatta opposizione. Quando pero' si tratta di immobili su cui gravano
    iscrizioni, gli assicuratori non sono liberati se non dopo che e' decorso senza opposizione il termine di
    trenta giorni dalla notificazione ai creditori iscritti» -/
def insurerFree (days : Nat) (opposition : Bool) : Bool := decide (30 < days) && !opposition

/-- What the creditor can ask when the thing perishes or deteriorates, even by accident, and no longer
    suffices. [RD:1942:262 art. 2743] «questi puo' chiedere che gli sia prestata idonea garanzia su altri beni e,
    in mancanza, puo' chiedere l'immediato pagamento del suo credito» -/
def immediatePaymentDue (insufficient otherSecurityGiven : Bool) : Bool := insufficient && !otherSecurityGiven

/-! ## The forfeiture pact and its exceptions in special laws -/

/-- How the thing serves as a security. -/
inductive Collateral where
  | mortgaged
  | pledged
  | antichresis
  /-- Pledge of cash, financial instruments or bank loans: whether the decree on financial collateral reaches it has to be asked
      first, see `FinancialPledge.forfeitureStands`. -/
  | pledgedFinancial
  /-- The thing is neither mortgaged nor pledged nor given in antichresis, such as a sale made to secure a
      debt. -/
  | none
  deriving DecidableEq, Repr

/-- Whether a pact stands by which the creditor becomes owner if the debt is not paid in time. `special` is
    one of the two cases below that let the creditor acquire the thing (`BusinessTransfer.allowed`,
    `NonPossessoryPledge.appropriation`); the consumer clause is not one, see `ConsumerClause.allowed`.
    [RD:1942:262 art. 2744] «E' nullo il patto col quale si conviene che, in mancanza del pagamento del credito nel
    termine fissato, la proprieta' della cosa ipotecata o data in pegno passi al creditore. Il patto e' nullo
    anche se posteriore alla costituzione dell'ipoteca o del pegno.»
    [RD:1942:262 art. 1963] «E' nullo qualunque patto, anche posteriore alla conclusione del contratto, con cui si
    conviene che la proprieta' dell'immobile passi al creditore nel caso di mancato pagamento del debito.»

    The words make no exception for a pact that obliges the creditor to pay back the surplus value. They speak
    only of things mortgaged, pledged or (art. 1963) given in antichresis: for other things the result is
    `none`, and so it is for a pledge of financial assets, on which a special decree comes first. -/
def forfeitureStands (c : Collateral) (special : Bool) : Option Bool :=
  if special then some true
  else match c with
    | .mortgaged | .pledged | .antichresis => some false
    | .pledgedFinancial | .none => Option.none

/-- A party to a pledge of financial assets, as art. 1 of the decree on financial collateral sorts them. -/
inductive CollateralParty where
  /-- Public authority, central bank, bank, investment firm, insurer, fund, manager, clearing house (numbers 1 to 4). -/
  | institution
  /-- A company, association or other party that is no natural person (number 5). -/
  | notNatural
  | naturalPerson
  deriving DecidableEq, Repr

/-- Pledge of cash, financial instruments or bank loans. -/
structure FinancialPledge where
  giver : CollateralParty
  taker : CollateralParty
  /-- It secures financial obligations. -/
  financialObligation : Bool
  /-- The contract and the giving of the security are proved in writing. -/
  provedInWriting : Bool
  /-- A loan owed by a consumer is what is pledged; the case saved for central banks is not modelled. -/
  consumerLoan : Bool
  /-- The thing pledged is cash. -/
  cash : Bool
  /-- The contract provides for the appropriation and for the criteria of valuation. -/
  appropriationAgreed : Bool
  valuationCriteria : Bool
  deriving DecidableEq, Repr

/-- Whether the decree on financial collateral reaches the pledge.
    [DLGS:2004:170 art. 1] «allorche' le parti contraenti rientrino in una delle seguenti categorie», «persone diverse dalle persone
    fisiche, incluse imprese e associazioni prive di personalita' giuridica, purche' la controparte sia un ente definito ai
    numeri da 1) a 4)»
    [DLGS:2004:170 art. 2] «sia provato per iscritto», «sia stata prestata e tale prestazione sia provata per iscritto»,
    «non si applicano ai crediti per i quali il debitore e' un consumatore» -/
def FinancialPledge.covered (p : FinancialPledge) : Bool :=
  p.financialObligation && p.provedInWriting && !p.consumerLoan &&
    match p.giver, p.taker with
    | .naturalPerson, _ | _, .naturalPerson | .notNatural, .notNatural => false
    | _, _ => true

/-- Whether the creditor may keep the pledged assets for the debt, up to its amount. Outside the decree the ban of art. 2744 holds.
    Reading adopted: a power that the decree gives is no void pact, though its article on pledges does not name art. 2744 (that on
    transfers of ownership does). `none` for cash, which the creditor uses to extinguish the debt under another letter.
    [DLGS:2004:170 art. 4] «all'appropriazione delle attivita' finanziarie oggetto del pegno, diverse dal contante, fino a
    concorrenza del valore dell'obbligazione finanziaria garantita, a condizione che tale facolta' sia prevista nel contratto di
    garanzia finanziaria e che lo stesso ne preveda i criteri di valutazione» -/
def FinancialPledge.forfeitureStands (p : FinancialPledge) : Option Bool :=
  if !p.covered then some false
  else if p.cash then Option.none
  else some (p.appropriationAgreed && p.valuationCriteria)

/-- The same clause of a bank is good against a company and void against a private client. -/
theorem forfeiture_depends_on_client :
    FinancialPledge.forfeitureStands ⟨.notNatural, .institution, true, true, false, false, true, true⟩ = some true ∧
    FinancialPledge.forfeitureStands ⟨.naturalPerson, .institution, true, true, false, false, true, true⟩ = some false := by decide

/-- Loan to a business secured by a conditional transfer of an immovable. -/
structure BusinessTransfer where
  borrowerIsEntrepreneur : Bool
  /-- A bank, or another subject authorized to lend to the public under art. 106 of the same act. -/
  authorizedLender : Bool
  /-- The transfer goes to the creditor or to a controlled or connected company authorized to hold immovables. -/
  properTransferee : Bool
  /-- Main dwelling of the owner, of the spouse or of relatives and relatives by marriage within the third
      degree. -/
  mainDwelling : Bool
  atConclusionOfLoan : Bool
  /-- Agreed later by notarial deed, when the terms of the loan were changed. -/
  notarialDeed : Bool

/-- [DLGS:1993:385 art. 48-bis] «Il contratto di finanziamento concluso tra un imprenditore e una banca o altro
    soggetto autorizzato a concedere finanziamenti nei confronti del pubblico ai sensi dell'articolo 106 puo'
    essere garantito dal trasferimento, in favore del creditore o di una societa' dallo stesso controllata o al
    medesimo collegata»
    [DLGS:1993:385 art. 48-bis] «Il trasferimento non puo' essere convenuto in relazione a immobili adibiti ad
    abitazione principale del proprietario, del coniuge o di suoi parenti e affini entro il terzo grado.»
    [DLGS:1993:385 art. 48-bis] «puo' essere stipulato al momento della conclusione del contratto di finanziamento
    o, anche per i contratti in corso alla data di entrata in vigore della presente disposizione, per atto
    notarile, in sede di successiva modificazione delle condizioni contrattuali»
    The creditor may use the pact [DLGS:1993:385 art. 48-bis] «purche' al proprietario sia corrisposta l'eventuale
    differenza tra il valore di stima del diritto e l'ammontare del debito inadempiuto e delle spese di
    trasferimento». -/
def BusinessTransfer.allowed (t : BusinessTransfer) : Bool :=
  t.borrowerIsEntrepreneur && t.authorizedLender && t.properTransferee && !t.mainDwelling &&
    (t.atConclusionOfLoan || t.notarialDeed)

/-- Surplus due to the owner under art. 48-bis. -/
def surplusToOwner (estimate unpaidDebt transferCosts : NatCents) : NatCents :=
  estimate - (unpaidDebt + transferCosts)

/-- Months of delay that must be exceeded.
    [DLGS:1993:385 art. 48-bis] «Qualora alla data di scadenza della prima delle rate, anche non mensili, non pagate
    di cui al primo periodo il debitore abbia gia' rimborsato il finanziamento ricevuto in misura almeno pari
    all'85 per cento della quota capitale, il periodo di inadempimento di cui al medesimo primo periodo e' elevato
    da nove a dodici mesi.» -/
def monthsOfDelay (capital repaid : NatCents) : Nat := if 85 * capital ≤ 100 * repaid then 12 else 9

/-- Whether the default of art. 48-bis is reached; `late` is the number of instalments (or the single repayment)
    unpaid for more than `monthsOfDelay`.
    [DLGS:1993:385 art. 48-bis] «quando il mancato pagamento si protrae per oltre nove mesi dalla scadenza di almeno
    tre rate, anche non consecutive, nel caso di obbligo di rimborso a rate mensili; o per oltre nove mesi dalla
    scadenza anche di una sola rata, quando il debitore e' tenuto al rimborso rateale secondo termini di scadenza
    superiori al periodo mensile; ovvero, per oltre nove mesi, quando non e' prevista la restituzione mediante
    pagamenti da effettuarsi in via rateale, dalla scadenza del rimborso previsto nel contratto di finanziamento» -/
def transferDefault (monthlyInstalments : Bool) (late : Nat) : Bool :=
  decide ((if monthlyInstalments then 3 else 1) ≤ late)

/-- Clause of a consumer credit contract by which giving the mortgaged immovable extinguishes the whole debt. -/
structure ConsumerClause where
  express : Bool
  atConclusion : Bool
  /-- The lender made the contract depend on the clause. -/
  imposed : Bool
  adviserFree : Bool
  /-- Subrogation of art. 120-quater, or renegotiation of a contract made before the decree of 2016. -/
  subrogationOrOldLoan : Bool
  /-- The implementing rules are in force since sixty days. -/
  implementingRules : Bool

/-- Whether the clause was agreed as the article prescribes. It concerns the extinction of the debt and, by its first
    words, is no exception to art. 2744. What becomes of a clause that was imposed, or signed without an adviser, the
    article does not say.
    [DLGS:1993:385 art. 120-quinquiesdecies] «Fermo quanto previsto dall'articolo 2744 del codice civile, le parti
    possono convenire, con clausola espressa, al momento della conclusione del contratto di credito, che in caso
    di inadempimento del consumatore la restituzione o il trasferimento del bene immobile oggetto di garanzia
    reale o dei proventi della vendita del medesimo bene comporta l'estinzione dell'intero debito»
    [DLGS:1993:385 art. 120-quinquiesdecies] «La clausola non puo' essere pattuita in caso di surrogazione»
    [DLGS:1993:385 art. 120-quinquiesdecies] «il finanziatore non puo' condizionare la conclusione del contratto di
    credito alla sottoscrizione della clausola; b. se il contratto di credito contiene la clausola, il consumatore
    e' assistito, a titolo gratuito, da un consulente»
    [DLGS:1993:385 art. 120-quinquiesdecies] «si applicano decorsi 60 giorni dall'entrata in vigore delle
    disposizioni di attuazione previste dal comma 5» -/
def ConsumerClause.allowed (c : ConsumerClause) : Bool :=
  c.express && c.atConclusion && !c.imposed && c.adviserFree && !c.subrogationOrOldLoan && c.implementingRules

/-- [DLGS:1993:385 art. 120-quinquiesdecies] «costituisce inadempimento il mancato pagamento di un ammontare
    equivalente a diciotto rate mensili; non costituiscono inadempimento i ritardati pagamenti che consentono la
    risoluzione del contratto ai sensi dell'articolo 40, comma 2» -/
def consumerDefault (unpaid monthlyInstalment : NatCents) : Bool := decide (18 * monthlyInstalment ≤ unpaid)

/-- What the consumer still owes, and what is due back to the consumer.
    [DLGS:1993:385 art. 120-quinquiesdecies] «e' superiore al debito residuo, il consumatore ha diritto
    all'eccedenza» -/
def consumerAfterTransfer (value residualDebt : NatCents) : NatCents × NatCents := (0, value - residualDebt)

/-- Pledge without delivery, for businesses. -/
structure NonPossessoryPledge where
  /-- The pledgor is an entrepreneur in the register of enterprises. -/
  registeredEntrepreneur : Bool
  /-- The debt is inherent in the business. -/
  businessDebt : Bool
  /-- Movables, also immaterial, or claims of the business, but not registered movables. -/
  suitableGoods : Bool
  /-- In writing, with creditor, debtor and any third grantor, the thing, the debt and the maximum amount. -/
  writtenWithContents : Bool
  /-- The contract provides for appropriation. -/
  appropriationAgreed : Bool
  /-- That provision is entered in the register. -/
  appropriationRegistered : Bool
  /-- The contract sets in advance how thing and debt are valued. -/
  valuationCriteria : Bool

/-- [DL:2016:59 art. 1] «Gli imprenditori iscritti nel registro delle imprese possono costituire un pegno non
    possessorio per garantire i crediti concessi a loro o a terzi, presenti o futuri, se determinati o
    determinabili e con la previsione dell'importo massimo garantito, inerenti all'esercizio dell'impresa.»
    [DL:2016:59 art. 1] «a esclusione dei beni mobili […] registrati»
    [DL:2016:59 art. 1] «Il contratto costitutivo, a pena di nullita', deve risultare da atto scritto con indicazione
    del creditore, del debitore e dell'eventuale terzo concedente il pegno, la descrizione del bene dato in
    garanzia, del credito garantito e l'indicazione dell'importo massimo garantito.» -/
def NonPossessoryPledge.valid (p : NonPossessoryPledge) : Bool :=
  p.registeredEntrepreneur && p.businessDebt && p.suitableGoods && p.writtenWithContents

/-- [DL:2016:59 art. 1] «all'appropriazione dei beni oggetto del pegno fino a concorrenza della somma garantita, a
    condizione che il contratto preveda anticipatamente i criteri e le modalita' di valutazione del valore del
    bene oggetto di pegno e dell'obbligazione garantita» -/
def NonPossessoryPledge.appropriation (p : NonPossessoryPledge) : Bool :=
  p.valid && p.appropriationAgreed && p.appropriationRegistered && p.valuationCriteria

/-- Art. 48-bis saves the pact neither for a lender without authorization nor on the main dwelling. -/
theorem business_transfer_limits (c : Collateral) (t : BusinessTransfer) (hc : c ≠ .none) (hf : c ≠ .pledgedFinancial)
    (h : t.mainDwelling = true ∨ t.authorizedLender = false) : forfeitureStands c t.allowed = some false := by
  have ht : t.allowed = false := by rcases h with h | h <;> simp [BusinessTransfer.allowed, h]
  cases c <;> simp_all [forfeitureStands]

/-! ## Pledge -/

inductive PledgeObject where
  /-- A movable or a collection of movables. -/
  | movable
  | claim
  /-- Another right on movables. -/
  | otherRight
  | immovable
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2784] «Possono essere dati in pegno i beni mobili, le universalita' di mobili, i crediti e altri
    diritti aventi per oggetto beni mobili.» -/
def PledgeObject.allowed : PledgeObject → Bool
  | .immovable => false
  | _ => true

/-- Who has the thing, or the document that gives exclusive control of it. -/
inductive Holder where
  | creditor
  | designatedThird
  /-- In the custody of both, so that the grantor cannot dispose of it alone. -/
  | both
  | grantor
  deriving DecidableEq, Repr

/-- Whether the pledge of a thing is constituted. No written form is needed for this.
    [RD:1942:262 art. 2786] «Il pegno si costituisce con la consegna al creditore della cosa o del documento che
    conferisce l'esclusiva disponibilita' della cosa. La cosa o il documento possono essere anche consegnati a un
    terzo designato dalle parti o possono essere posti in custodia di entrambe, in modo che il costituente sia
    nell'impossibilita' di disporne senza la cooperazione del creditore.»
    Pledges governed by special laws are apart: [RD:1942:262 art. 2785] «Le disposizioni del presente capo non
    derogano alle leggi speciali concernenti casi e forme particolari di costituzione di pegno» -/
def Holder.constitutes : Holder → Bool
  | .grantor => false
  | _ => true

/-- How the pledge is documented. -/
structure PledgeProof where
  written : Bool
  certainDate : Bool
  sufficientIndication : Bool
  /-- Policy or writing of an authorized body that lends on pledge professionally, with its date proved. -/
  pawnLender : Bool
  /-- For a claim: served on its debtor, or accepted by the debtor in a writing of certain date. -/
  servedOrAccepted : Bool
  /-- For other rights: the form needed to transfer the right. -/
  transferForm : Bool

/-- [RD:1942:262 art. 2787] «Quando il credito garantito eccede la somma di lire cinquemila, la prelazione non ha luogo
    se il pegno non risulta da scrittura con data certa, la quale contenga sufficiente indicazione del credito e
    della cosa. Se pero' il pegno risulta da polizza o da altra scrittura di enti che, debitamente autorizzati,
    compiono professionalmente operazioni di credito su pegno, la data della scrittura puo' essere accertata con
    ogni mezzo di prova.» The amount is in lire, as printed; its value in euros is not in the article. -/
def PledgeProof.sufficient (p : PledgeProof) (securedLire : Nat) : Bool :=
  decide (securedLire ≤ 5000) || (p.written && p.sufficientIndication && (p.certainDate || p.pawnLender))

/-- Whether the pledgee is preferred to other creditors; `none` where the text does not decide.
    [RD:1942:262 art. 2787] «La prelazione non si puo' far valere se la cosa data in pegno non e' rimasta in possesso del
    creditore o presso il terzo designato dalle parti.» Custody of both, allowed by art. 2786, is not named here.
    [RD:1942:262 art. 2800] «Nel pegno di crediti la prelazione non ha luogo, se non quando il pegno risulta da atto
    scritto e la costituzione di esso e' stata notificata al debitore del credito dato in pegno ovvero e' stata da
    questo accettata con scrittura avente data certa.»
    [RD:1942:262 art. 2806] «Il pegno di diritti diversi dai crediti si costituisce nella forma rispettivamente richiesta
    per il trasferimento dei diritti stessi, fermo il disposto del terzo comma dell'art. 2787. Sono salve le
    disposizioni delle leggi speciali.»

    Reading adopted: for claims art. 2800 replaces the writing of art. 2787. By [RD:1942:262 art. 2807] «Per tutto cio'
    che non e' regolato nella presente sezione si osservano, in quanto applicabili, le norme della sezione
    precedente» one could also ask for a sufficient indication of debt and claim. -/
def pledgePriority (o : PledgeObject) (h : Holder) (p : PledgeProof) (securedLire : Nat) : Option Bool :=
  match o with
  | .immovable => some false
  | .claim => some (p.written && p.servedOrAccepted)
  | .otherRight => some (p.transferForm && p.sufficient securedLire)
  | .movable =>
      if !p.sufficient securedLire then some false
      else match h with
        | .creditor | .designatedThird => some true
        | .grantor => some false
        | .both => none

/-- A pledge can exist and give no preference: delivered, but for more than 5000 lire and without a writing. -/
theorem delivery_is_not_priority (l : Nat) (hl : 5000 < l) (p : PledgeProof) (hw : p.written = false) (h : Holder) :
    Holder.creditor.constitutes = true ∧ pledgePriority .movable h p l = some false := by
  have : ¬ l ≤ 5000 := by omega
  simp [Holder.constitutes, pledgePriority, PledgeProof.sufficient, hw, this]

/-- FINDING: custody by both parties is a way to constitute the pledge (art. 2786), but the article on the
    preference (art. 2787) names only the creditor and the third person. To the letter, such a pledge is
    constituted and its preference is not provided for, unless custody with the grantor counts as possession of the
    creditor, which the articles do not say. -/
theorem joint_custody_gap (p : PledgeProof) (l : Nat) (h : p.sufficient l = true) :
    Holder.both.constitutes = true ∧ pledgePriority .movable .both p l = none := by
  simp [Holder.constitutes, pledgePriority, h]

/-- The creditor's use of the thing. [RD:1942:262 art. 2792] «Il creditore non puo', senza il consenso del costituente,
    usare della cosa, salvo che l'uso sia necessario per la conservazione di essa.» -/
def creditorMayUse (consent neededToPreserve : Bool) : Bool := consent || neededToPreserve

/-- [RD:1942:262 art. 2792] «Egli non puo' darla in pegno o concederne ad altri il godimento.» This sentence, unlike the
    one before it, does not say whether the consent of the grantor changes that: `none`. -/
def creditorMayPassOn (consent : Bool) : Option Bool := if consent then none else some false

/-- [RD:1942:262 art. 2791] «Se e' data in pegno una cosa fruttifera, il creditore, salvo patto contrario, ha la facolta' di
    fare suoi i frutti, imputandoli prima alle spese e agli interessi e poi al capitale.» What is left of costs
    with interest, and of capital, after `fruits`. -/
def afterFruits (contraryPact : Bool) (costsAndInterest capital fruits : NatCents) : NatCents × NatCents :=
  if contraryPact then (costsAndInterest, capital)
  else (costsAndInterest - fruits, capital - (fruits - costsAndInterest))

/-- Whether the grantor can have the thing back.
    [RD:1942:262 art. 2794] «Colui che ha costituito il pegno non puo' esigerne la restituzione, se non sono stati
    interamente pagati il capitale e gli interessi e non sono state rimborsate le spese relative al debito e al
    pegno.»
    [RD:1942:262 art. 2799] «Il pegno e' indivisibile e garantisce il credito finche' questo non e' integralmente
    soddisfatto, anche se il debito o la cosa data in pegno e' divisibile.»
    `retention` is the case of [RD:1942:262 art. 2794] «un altro debito sorto dopo la costituzione del pegno e scaduto
    prima che sia pagato il debito anteriore», for a pledge given by the debtor. -/
def returnDue (unpaid : NatCents) (retention : Bool) : Bool := decide (unpaid = 0) && !retention

/-- One cent unpaid keeps the whole pledge. -/
theorem pledge_is_indivisible (unpaid : NatCents) (r : Bool) (h : 0 < unpaid) : returnDue unpaid r = false := by
  have : unpaid ≠ 0 := by simp only [NatCents] at *; omega
  simp [returnDue, this]

inductive Opposition where
  | none
  | pending
  | rejected
  deriving DecidableEq, Repr

/-- Whether the creditor may have the thing sold. `otherTerm` replaces the five days if the debtor has no residence
    or elected domicile where the creditor resides; it is fixed by the code of civil procedure.
    [RD:1942:262 art. 2796] «puo' far vendere la cosa ricevuta in pegno secondo le forme stabilite dall'articolo seguente»
    [RD:1942:262 art. 2797] «Se entro cinque giorni dall'intimazione non e' proposta opposizione, o se questa e' rigettata,
    il creditore puo' far vendere la cosa al pubblico incanto, o, se la cosa ha un prezzo di mercato, anche a prezzo
    corrente»
    [RD:1942:262 art. 2797] «L'intimazione deve essere notificata anche al terzo che abbia costituito il pegno.» -/
def maySell (daysSinceNotice : Option Nat) (otherTerm : Option Nat) (o : Opposition) : Bool :=
  match daysSinceNotice, o with
  | some _, .rejected => true
  | some d, .none => decide (otherTerm.getD 5 < d)
  | _, _ => false

/-- What a clause of a pledge provides for the case of default. -/
inductive DefaultClause where
  | creditorBecomesOwner
  /-- Sale in a form other than the public auction. -/
  | otherFormOfSale
  /-- Assignment by the court, at the value of an estimate or at the current price. -/
  | courtAssignment
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2797] «Per la vendita della cosa data in pegno le parti possono convenire forme diverse.»
    [RD:1942:262 art. 2798] «Il creditore puo' sempre domandare al giudice che la cosa gli venga assegnata in pagamento fino
    alla concorrenza del debito, secondo la stima da farsi con perizia o secondo il prezzo corrente, se la cosa ha
    un prezzo di mercato.» -/
def DefaultClause.stands : DefaultClause → Option Bool
  | .creditorBecomesOwner => forfeitureStands .pledged false
  | .otherFormOfSale | .courtAssignment => some true

/-! ## Mortgage: grant and registration -/

inductive GrantForm where
  | publicDeed
  | privateWriting (signatureAuthenticated : Bool)
  | will
  | oral
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2821] «L'ipoteca puo' essere concessa anche mediante dichiarazione unilaterale. La concessione deve
    farsi per atto pubblico o per scrittura privata, sotto pena di nullita'. Non puo' essere concessa per
    testamento.» -/
def GrantForm.grants : GrantForm → Bool
  | .publicDeed | .privateWriting _ => true
  | .will | .oral => false

/-- [RD:1942:262 art. 2835] «Se il titolo per l'iscrizione risulta da scrittura privata, la sottoscrizione di chi ha concesso
    l'ipoteca deve essere autenticata o accertata giudizialmente.» The same forms hold for the consent to the
    cancellation: [RD:1942:262 art. 2882] «Per quest'atto devono essere osservate le forme prescritte dagli articoli 2821,
    2835 e 2837.» -/
def GrantForm.registrable : GrantForm → Bool
  | .publicDeed => true
  | .privateWriting a => a
  | .will | .oral => false

/-- A voluntary mortgage. -/
structure Grant where
  form : GrantForm
  /-- The thing is among those of art. 2810. -/
  capable : Bool
  /-- The thing is specifically designated and the sum is determined in money. -/
  specific : Bool
  /-- The grantor owns the thing, or has bought it since. -/
  owned : Bool
  /-- The grantor acted as a representative without power, and the owner has not ratified. -/
  unauthorized : Bool
  /-- The thing exists. -/
  exists_ : Bool

/-- Whether the mortgage can be validly registered now. Until then there is none, since it arises by registration.
    [RD:1942:262 art. 2808] «L'ipoteca puo' avere per oggetto beni del debitore o di un terzo e si costituisce mediante
    iscrizione nei registri immobiliari.»
    [RD:1942:262 art. 2809] «L'ipoteca deve essere iscritta su beni specialmente indicati e per una somma determinata in
    danaro.»
    [RD:1942:262 art. 2810] «Sono capaci d'ipoteca: 1) i beni immobili che sono in commercio con le loro pertinenze; 2)
    l'usufrutto dei beni stessi; 3) il diritto di superficie; 4) il diritto dell'enfiteuta e quello del concedente
    sul fondo enfiteutico.»
    [RD:1942:262 art. 2822] «Se l'ipoteca e' concessa da chi non e' proprietario della cosa, l'iscrizione puo' essere
    validamente presa solo quando la cosa e' acquistata dal concedente.»
    [RD:1942:262 art. 2822] «solo quando il proprietario ha ratificato la concessione»
    [RD:1942:262 art. 2823] «L'ipoteca su cosa futura puo' essere validamente iscritta solo quando la cosa e' venuta a
    esistenza.»
    [RD:1942:262 art. 2826] «l'immobile deve essere specificamente designato con l'indicazione della sua natura, del comune in
    cui si trova, nonche' dei dati di identificazione catastale» -/
def Grant.registrable (g : Grant) : Bool :=
  g.form.registrable && g.capable && g.specific && g.owned && !g.unauthorized && g.exists_

/-- A private writing grants a mortgage without authentication, but cannot be registered, so the creditor has a
    title and no mortgage yet. -/
theorem unauthenticated_grant (g : Grant) (h : g.form = .privateWriting false) :
    g.form.grants = true ∧ g.registrable = false := by
  simp [GrantForm.grants, Grant.registrable, GrantForm.registrable, h]

/-- What an omission or an inaccuracy in title or note leaves uncertain. -/
inductive Uncertainty where
  | creditorOrDebtor
  | amount
  | ownerWhenNeeded
  | identityOfGoods
  | nothingOfThese
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2841] «non nuoce alla validita' dell'iscrizione, salvo che induca incertezza sulla persona del creditore
    o del debitore o sull'ammontare del credito ovvero sulla persona del proprietario del bene gravato, quando
    l'indicazione ne e' necessaria, o sull'identita' dei singoli beni gravati» -/
def Uncertainty.harmsRegistration : Uncertainty → Bool
  | .nothingOfThese => false
  | _ => true

/-- A registration made on a voidable title. [RD:1942:262 art. 2824] «rimane convalidata con la convalida del titolo» -/
def registrationConfirmed (titleVoidable titleConfirmed : Bool) : Bool := !titleVoidable || titleConfirmed

/-- Sum for which the registration works. [RD:1942:262 art. 2838] «Se la somma di danaro non e' altrimenti determinata negli
    atti in base ai quali e' eseguita l'iscrizione o in atto successivo, essa e' determinata dal creditore nella nota
    per l'iscrizione. Qualora tra la somma enunciata nell'atto e quella enunciata nella nota vi sia divergenza,
    l'iscrizione ha efficacia per la somma minore.» -/
def registeredSum (inDeed : Option NatCents) (inNote : NatCents) : NatCents := min (inDeed.getD inNote) inNote

/-- Who bears the costs of the registration, which the applicant advances.
    [RD:1942:262 art. 2846] «Le spese d'iscrizione dell'ipoteca sono a carico del debitore, se non vi e' patto contrario» -/
def costsOnDebtor (contraryPact : Bool) : Bool := !contraryPact

/-- [RD:1942:262 art. 2811] «L'ipoteca si estende ai miglioramenti, nonche' alle costruzioni e alle altre accessioni
    dell'immobile ipotecato, salve le eccezioni stabilite dalla legge.» -/
def coversAccession (exceptionByLaw : Bool) : Bool := !exceptionByLaw

/-- Legal mortgage of the seller and of co-heirs and other sharers, entered by the registrar without a request.
    [RD:1942:262 art. 2817] «l'alienante sopra gli immobili alienati per lo adempimento degli obblighi che derivano dall'atto di
    alienazione»
    [RD:1942:262 art. 2834] «a meno che gli sia presentato un atto pubblico o una scrittura privata con sottoscrizione
    autenticata o accertata giudizialmente, da cui risulti che gli obblighi sono stati adempiuti o che vi e' stata
    rinunzia all'ipoteca» -/
def legalMortgageEntered (performanceShown waiverShown : Bool) : Bool := !(performanceShown || waiverShown)

/-- Mortgage on a share, after a partition that gives the grantor other goods: whether it passes to them.
    [RD:1942:262 art. 2825] «nei limiti del valore del bene in precedenza ipotecato, quale risulta dalla divisione, purche'
    l'ipoteca sia nuovamente iscritta con l'indicazione di detto valore entro novanta giorni dalla trascrizione della
    divisione medesima» -/
def passesToAssignedGoods (daysToNewRegistration : Option Nat) : Bool :=
  daysToNewRegistration.any fun d => decide (d ≤ 90)

/-- Part of the debt for which a mortgage on a building prevails over a preliminary contract transcribed before it;
    `assumed` is the part of the building loan that the promised buyer has taken on. For other loans the article
    says nothing (`none`).
    [RD:1942:262 art. 2825-bis] «prevale sulla trascrizione anteriore dei contratti preliminari di cui all'articolo
    2645-bis, limitatamente alla quota di debito derivante dal suddetto finanziamento che il promissario acquirente si
    sia accollata» -/
def prevailsOverPreliminary (buildingLoan : Bool) (assumed : NatCents) : Option NatCents :=
  if buildingLoan then some assumed else none

/-! ## Mortgage: duration, rank and interest -/

/-- A registration, or one renewed in time.
    [RD:1942:262 art. 2847] «L'iscrizione conserva il suo effetto per venti anni dalla sua data. L'effetto cessa se
    l'iscrizione non e' rinnovata prima che scada detto termine.»
    A mortgage for a loan of a bank ends earlier, with the debt: [RD:1942:262 art. 2847] «in deroga all'articolo 2847 del codice
    civile, se il creditore e' soggetto esercente attivita' bancaria o finanziaria, l'ipoteca iscritta a garanzia di
    obbligazioni derivanti da contratto di mutuo si estingue automaticamente alla data di avvenuta estinzione
    dell'obbligazione garantita» -/
def registrationEnds (date : Date) : Date := Span.lastDay (.years 20) date

/-- Rank after a later registration made on `again`: the old one if it renews in time, else its own.
    [RD:1942:262 art. 2852] «L'ipoteca prende grado dal momento della sua iscrizione, anche se e' iscritta per un credito
    condizionale.»
    [RD:1942:262 art. 2848] «Nonostante il decorso del termine indicato dall'articolo precedente, il creditore puo' procedere a
    nuova iscrizione; in tal caso l'ipoteca prende grado dalla data della nuova iscrizione. La nuova iscrizione non
    puo' essere presa contro i terzi acquirenti dell'immobile ipotecato che hanno trascritto il loro titolo.»
    `none`: the goods belong to such a purchaser, and the mortgage is lost. -/
def rankAfter (first again : Date) (purchaserTranscribed : Bool) : Option Date :=
  if again ≤ registrationEnds first then some first
  else if purchaserTranscribed then none else some again

/-- One day of delay costs the rank, or the whole mortgage if the goods were sold meanwhile. -/
theorem late_renewal_example :
    rankAfter ⟨2006, 5, 10⟩ ⟨2026, 5, 10⟩ true = some ⟨2006, 5, 10⟩ ∧
    rankAfter ⟨2006, 5, 10⟩ ⟨2026, 5, 11⟩ false = some ⟨2026, 5, 11⟩ ∧
    rankAfter ⟨2006, 5, 10⟩ ⟨2026, 5, 11⟩ true = none := by decide

/-- Distribution of `available` among claims of the same rank, each times the sum of the claims, when they exceed
    what is available. [RD:1942:262 art. 2854] «I crediti con iscrizione ipotecaria dello stesso grado sugli stessi beni
    concorrono tra loro in proporzione dell'importo relativo.» -/
def sameRankScaled (available : NatCents) (claims : List NatCents) : List Nat := claims.map (· * available)

/-- The whole amount is given out. -/
theorem same_rank_conserves (available : NatCents) (claims : List NatCents) :
    (sameRankScaled available claims).sum = claims.sum * available := sum_map_mul available claims

/-- Years of contractual interest up to the end of the current year that share the rank of the capital, when `arrears`
    earlier years are unpaid and the parties agreed on `agreed` years.
    [RD:1942:262 art. 2855] «purche' ne sia enunciata la misura nell'iscrizione. La collocazione degli interessi e' limitata alle
    due annate anteriori e a quella in corso al giorno del pignoramento, ancorche' sia stata pattuita l'estensione a un
    maggior numero di annualita'»
    After that year [RD:1942:262 art. 2855] «soltanto nella misura legale e fino alla data della vendita».
    Other arrears rank only by a registration of their own: [RD:1942:262 art. 2855] «le iscrizioni particolari prese per
    altri arretrati hanno effetto dalla loro data». -/
def mortgageInterestYears (rateRegistered : Bool) (arrears _agreed : Nat) : Nat :=
  if rateRegistered then min arrears 2 + 1 else 0

/-- For a pledge only the current year ranks, and then the legal rate until the sale.
    [RD:1942:262 art. 2788] «La prelazione ha luogo anche per gli interessi dell'anno in corso alla data del pignoramento o, in
    mancanza di questo, alla data della notificazione del precetto. La prelazione ha luogo inoltre per gli interessi
    successivamente maturati, nei limiti della misura legale, fino alla data della vendita.» -/
def pledgeInterestYears : Nat := 1

/-- A clause extending the mortgage to more years of contractual interest changes nothing: at most three years share the
    rank of the capital. -/
theorem extension_is_idle (r : Bool) (a x y : Nat) :
    mortgageInterestYears r a x = mortgageInterestYears r a y ∧ mortgageInterestYears r a x ≤ 3 := by
  refine ⟨rfl, ?_⟩
  unfold mortgageInterestYears; split <;> omega

/-! ## Mortgage: reduction -/

/-- Registered sum on request of the debtor after partial payments, times the original debt, for a sum fixed by
    agreement or judgment.
    [RD:1942:262 art. 2873] «Non e' ammessa domanda di riduzione riguardo alla quantita' dei beni ne' riguardo alla somma, se la
    quantita' dei beni o la somma e' stata determinata per convenzione o per sentenza. Tuttavia, se sono stati eseguiti
    pagamenti parziali cosi' da estinguere almeno il quinto del debito originario, si puo' chiedere una riduzione
    proporzionale per quanto riguarda la somma.»
    Not modelled: storeys added by the grantor, [RD:1942:262 art. 2873] «puo' chiedere che l'ipoteca sia ridotta, per modo che le
    sopraelevazioni ne restino esenti in tutto o in parte».
    The reduction works on the sum or on the goods: [RD:1942:262 art. 2872] «riducendo la somma per la quale e' stata presa
    l'iscrizione o restringendo l'iscrizione a una parte soltanto dei beni» -/
def agreedSumReducedScaled (registered original extinguished : NatCents) : Nat :=
  if original ≤ 5 * extinguished then registered * (original - extinguished) else registered * original

theorem reduction_from_a_fifth (registered original extinguished : NatCents) :
    agreedSumReducedScaled registered original extinguished ≤ registered * original ∧
    (5 * extinguished < original →
      agreedSumReducedScaled registered original extinguished = registered * original) := by
  constructor
  · unfold agreedSumReducedScaled; split
    · exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    · exact Nat.le_refl _
  · intro h
    have : ¬ original ≤ 5 * extinguished := by simp only [NatCents] at *; omega
    simp only [agreedSumReducedScaled, this, ite_false]

/-- Legal mortgages (but not those of seller and sharers) and judicial ones: whether the sum fixed by the creditor
    must be reduced.
    [RD:1942:262 art. 2874] «Le ipoteche legali, eccettuate quelle indicate dai numeri 1 e 2 dell'art. 2817, e le ipoteche
    giudiziali devono ridursi su domanda degli interessati, se i beni compresi nell'iscrizione hanno un valore che
    eccede la cautela da somministrarsi o se la somma determinata dal creditore nell'iscrizione eccede di un quinto
    quella che l'autorita' giudiziaria dichiara dovuta.» -/
def sumReducible (registered due : NatCents) : Bool := decide (6 * due ≤ 5 * registered)

/-- Whether the goods are too many. [RD:1942:262 art. 2875] «supera di un terzo l'importo dei crediti iscritti, accresciuto degli
    accessori a norma dell'art. 2855» at the registration and afterwards.
    Reading adopted: an excess of exactly one third counts; the reduction keeps that third (art. 2876), so nothing
    changes at the threshold. -/
def goodsReducible (valueThen valueNow secured : NatCents) : Bool :=
  decide (4 * secured ≤ 3 * valueThen) && decide (4 * secured ≤ 3 * valueNow)

/-- Registered sum after the reduction, times five.
    [RD:1942:262 art. 2876] «La riduzione si opera rispettando l'eccedenza del quinto per cio' che riguarda la somma del credito e
    l'eccedenza del terzo per cio' che riguarda il valore della cautela.» -/
def sumReducedTimes5 (registered due : NatCents) : Nat :=
  if sumReducible registered due then 6 * due else 5 * registered

/-- Whether an excess of exactly one fifth already counts does not matter: the reduction leaves that fifth, so
    nothing changes at the threshold; and it never raises the sum nor takes it below the debt. -/
theorem fifth_is_kept (registered due : NatCents) (h : due ≤ registered) :
    sumReducedTimes5 registered due ≤ 5 * registered ∧ 5 * due ≤ sumReducedTimes5 registered due ∧
    (5 * registered = 6 * due → sumReducedTimes5 registered due = 5 * registered) := by
  simp only [sumReducedTimes5, sumReducible, decide_eq_true_eq, NatCents] at *
  refine ⟨?_, ?_, ?_⟩ <;> split <;> omega

/-! ## Mortgage: end -/

/-- Whether a waiver of the creditor ends the mortgage.
    [RD:1942:262 art. 2879] «La rinunzia del creditore all'ipoteca deve essere espressa e deve risultare da atto scritto, sotto pena
    di nullita'.» Even a valid one does not work against some third persons: [RD:1942:262 art. 2879] «La rinunzia non ha
    effetto di fronte ai terzi che anteriormente alla cancellazione dell'ipoteca abbiano acquistato il diritto all'ipoteca
    medesima ed eseguito la relativa annotazione». -/
def waiverValid (express written : Bool) : Bool := express && written

/-- State of a mortgage. -/
structure MortgageState where
  cancelled : Bool
  renewalMissed : Bool
  debtExtinct : Bool
  goodsPerished : Bool
  waived : Bool
  /-- The term of the mortgage is over, or its resolutory condition fulfilled. -/
  ownTermOver : Bool
  /-- The transfer to the buyer in the enforcement has been ordered. -/
  soldInEnforcement : Bool

/-- [RD:1942:262 art. 2878] «L'ipoteca si estingue: 1) con la cancellazione dell'iscrizione; 2) con la mancata rinnovazione
    dell'iscrizione entro il termine indicato dall'art. 2847; 3) con l'estinguersi dell'obbligazione; 4) col perimento del
    bene ipotecato, salvo quanto e' stabilito dall'art. 2742; 5) con la rinunzia del creditore; 6) con lo spirare del
    termine a cui l'ipoteca e' stata limitata o col verificarsi della condizione risolutiva; 7) con la pronunzia del
    provvedimento che trasferisce all'acquirente il diritto espropriato» The insurance money of art. 2742 stays bound, unless it is
    used for the repair. -/
def MortgageState.extinct (m : MortgageState) : Bool :=
  m.cancelled || m.renewalMissed || m.debtExtinct || m.goodsPerished || m.waived || m.ownTermOver ||
    m.soldInEnforcement

/-- Last day before the limitation of the mortgage on goods bought by a third person, without the causes that suspend or
    interrupt it. It is a limitation, so art. 2963 applies.
    [RD:1942:262 art. 2880] «col decorso di venti anni dalla data della trascrizione del titolo di acquisto, salve le cause di
    sospensione e d'interruzione» -/
def limitationAgainstPurchaser (transcribed : Date) : Date := civilExpiry transcribed (.years 20)

/-- Rank of a mortgage registered again because the extinction of the debt, or the waiver, was void.
    [RD:1942:262 art. 2881] «Salvo diversa disposizione di legge, se la causa estintiva dell'obbligazione e' dichiarata nulla o
    altrimenti non sussiste ovvero e' dichiarata nulla la rinunzia fatta dal creditore all'ipoteca, e l'iscrizione non e'
    stata conservata, si puo' procedere a nuova iscrizione e questa prende grado dalla sua data.» -/
def rankAfterVoidExtinction (first : Date) (kept : Bool) (again : Option Date) : Option Date :=
  if kept then some first else again

/-- Whether a creditor with mortgages on several immovables answers for damages by giving up one of them after the notice of
    clearing or of the sale.
    [RD:1942:262 art. 2899] «qualora sia con cio' favorito un creditore a danno di altro creditore anteriormente iscritto; se egli
    rinunzia o si astiene, e' responsabile dei danni, a meno che vi siano giusti motivi»
    `harmsPriorCreditor` stands also for the second case: [RD:1942:262 art. 2899] «favorisca un terzo acquirente a danno di un
    creditore con ipoteca anteriore o di un altro terzo acquirente che abbia un titolo anteriormente trascritto». -/
def waiverCostsDamages (afterNotice harmsPriorCreditor : Bool) (goodReasons : Finding) : Option Bool :=
  if afterNotice && harmsPriorCreditor then goodReasons.decide false true else some false

/-! ## Clearing of the mortgages by a purchaser -/

/-- Whether the purchaser can clear the goods; `daysAfterSeizure` is `none` before a seizure.
    [RD:1942:262 art. 2889] «Il terzo acquirente dei beni ipotecati, che ha trascritto il suo titolo e non e' personalmente
    obbligato a pagare i creditori ipotecari, ha facolta' di liberare i beni da ogni ipoteca iscritta anteriormente alla
    trascrizione del suo titolo di acquisto. Tale facolta' spetta all'acquirente anche dopo il pignoramento, purche' nel
    termine di trenta giorni proceda in conformita' dell'articolo che segue.»
    [RD:1942:262 art. 2890] «il prezzo o il valore dichiarato non puo' essere inferiore a quello stabilito come base degli
    incanti» -/
def mayClear (transcribed personallyBound : Bool) (offered auctionBase : NatCents)
    (daysAfterSeizure : Option Nat) : Bool :=
  transcribed && !personallyBound && decide (auctionBase ≤ offered) &&
    daysAfterSeizure.all fun d => decide (d ≤ 30)

/-- What a creditor who wants the goods sold must bid (times 10) and deposit (times 50) within forty days.
    [RD:1942:262 art. 2891] «Entro il termine di quaranta giorni dalla notificazione»
    [RD:1942:262 art. 2891] «di aumentare di un decimo il prezzo stipulato o il valore dichiarato; 3) che contenga l'offerta di una
    cauzione per una somma eguale al quinto del prezzo aumentato come sopra» -/
def bidTimes10 (price : NatCents) : Nat := 11 * price
def depositTimes50 (price : NatCents) : Nat := bidTimes10 price

def creditorInTime (daysFromNotice : Nat) : Bool := decide (daysFromNotice ≤ 40)

/-- Whether an extension of these two terms, agreed or ordered, stands.
    [RD:1942:262 art. 2892] «I termini fissati dal secondo comma dell'art. 2889 e dal primo comma dell'art. 2891 non possono essere
    prorogati.» -/
def clearingExtensionStands : Bool := false

/-- Value of the goods for the creditors, times 10: without a request in time and in the prescribed manner the offer is
    final. `requested`: days of a request that meets all the conditions of art. 2891.
    [RD:1942:262 art. 2893] «il valore del bene rimane definitivamente stabilito nel prezzo che l'acquirente ha posto a
    disposizione dei creditori» -/
def leastProceedsTimes10 (price : NatCents) (requested : Option Nat) : Nat :=
  if requested.any creditorInTime then bidTimes10 price else 10 * price

/-- Silence of forty days gives up a tenth of the price; the deposit is 22 hundredths of the price offered. -/
theorem request_raises_price (price : NatCents) (d : Nat) :
    leastProceedsTimes10 price (some d) = (if d ≤ 40 then 11 * price else 10 * price) ∧
    2 * depositTimes50 price = 22 * price := by
  refine ⟨?_, by simp only [depositTimes50, bidTimes10, NatCents] at *; omega⟩
  by_cases h : d ≤ 40 <;> simp [leastProceedsTimes10, creditorInTime, bidTimes10, h]

/-! ## Antichresis -/

/-- Longest duration in years when `agreed` years were agreed (`none`: until the debt is paid).
    [RD:1942:262 art. 1960] «si obbliga a consegnare un immobile al creditore a garanzia del credito, affinche' il creditore ne
    percepisca i frutti, imputandoli agli interessi, se dovuti, e quindi al capitale»
    [RD:1942:262 art. 1962] «L'anticresi dura finche' il creditore sia stato interamente soddisfatto del suo credito, anche se il
    credito o l'immobile dato in anticresi sia divisibile, salvo che sia stata stabilita la durata. In ogni caso
    l'anticresi non puo' avere una durata superiore a dieci anni. Se e' stato stipulato un termine maggiore, questo si
    riduce al termine suddetto.» -/
def antichresisYears (agreed : Option Nat) : Nat := min 10 (agreed.getD 10)

/-- The limit reduces the term and does not make the contract void. -/
theorem antichresis_reduced (n : Nat) :
    antichresisYears (some n) ≤ 10 ∧ (antichresisYears (some n) = n ↔ n ≤ 10) ∧ antichresisYears none = 10 := by
  simp only [antichresisYears, Option.getD_some, Option.getD_none]; omega

/-- Whether the debtor can pay and take the immovable back at any time, because fruits and interest were set off by
    agreement.
    [RD:1942:262 art. 1964] «Salva la disposizione dell'art. 1448, e' valido il patto col quale le parti convengono che i frutti si
    compensino con gli interessi in tutto o in parte. In tal caso il debitore puo' in ogni tempo estinguere il suo debito
    e rientrare nel possesso dell'immobile.» Without the pact the article does not decide. The rescission of art. 1448
    is not modelled here. -/
def debtorMayRedeemAnyTime (setOffPact : Bool) : Option Bool := if setOffPact then some true else none

/-- Whether the creditor can get rid of the duties by giving the immovable back.
    [RD:1942:262 art. 1961] «Il creditore, se non e' stato convenuto diversamente, e' obbligato a pagare i tributi e i pesi annui
    dell'immobile ricevuto in anticresi.»
    [RD:1942:262 art. 1961] «puo', in ogni tempo, restituire l'immobile al debitore, purche' non abbia rinunziato a tale facolta'» -/
def creditorMayReturn (facultyWaived : Bool) : Bool := !facultyWaived

end ItalianLaw.Civil.Security
