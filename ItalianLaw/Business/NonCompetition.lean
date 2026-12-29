import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Pacts of non-competition

Four persons may bind themselves not to compete: a worker, an agent, the seller of a business, and any other trader. The
Civil Code has a rule for each, with a different form, a different limit of time and a different fate for a pact that goes
beyond it. Also: what is forbidden without any pact, and what passes with a business.

COVERS RD:1942:262 1751-bis, 2105, 2125
COVERS RD:1942:262 2557-2560
COVERS RD:1942:262 2595-2598
LEFT OUT RD:1942:262 2595: competition must respect the national economy and the limits of the law; a general principle without conditions of its own
LEFT OUT DLGS:2021:36 26: the other rules on sports employment are in Labour/SportsWork; only its ban on such pacts is used

Not modelled: the law on cartels and abuse of a dominant position, which these articles do not mention. Durations are in
whole months.
-/

namespace ItalianLaw.Business.NonCompetition

open ItalianLaw.Core

/-! ## The four pacts -/

inductive Bound where
  | worker (executive : Bool)
  | agent
  | sellerOfBusiness
  | trader
  deriving DecidableEq, Repr

/-- Longest duration in months.
    [RD:1942:262 art. 2125] «La durata del vincolo non puo' essere superiore a cinque anni, se si tratta di dirigenti, e a
    tre anni negli altri casi.»
    [RD:1942:262 art. 1751-bis] «la sua durata non puo' eccedere i due anni successivi all'estinzione del contratto»
    [RD:1942:262 art. 2557] «Esso non puo' eccedere la durata di cinque anni dal trasferimento.»
    [RD:1942:262 art. 2596] «non puo' eccedere la durata di cinque anni» -/
def Bound.capMonths : Bound → Nat
  | .worker executive => if executive then 60 else 36
  | .agent => 24
  | .sellerOfBusiness | .trader => 60

/-- What becomes of a pact. -/
inductive Outcome where
  | binds (months : Nat)
  | void
  /-- The pact breaks a rule, or its validity rests on a finding still open, and the text does not say what follows. -/
  | undecided
  deriving DecidableEq, Repr

/-- The pact of a worker for the time after the contract. -/
structure WorkerPact where
  executive : Bool
  written : Bool
  /-- A consideration in favour of the worker is agreed. The article sets no least amount. -/
  consideration : Bool
  limitedInObject : Bool
  limitedInPlace : Bool
  /-- Agreed duration; `none` if the pact has no limit of time. -/
  months : Option Nat
  /-- Sports employment, whose contract may not contain such a pact. -/
  sports : Bool
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2125] «e' nullo se non risulta da atto scritto, se non e' pattuito un corrispettivo a favore del
    prestatore di lavoro e se il vincolo non e' contenuto entro determinati limiti di oggetto, di tempo e di luogo» and
    «Se e' pattuita una durata maggiore, essa si riduce nella misura indicata dal comma precedente.»
    In sports employment a pact that art. 2125 would let stand is `undecided`: it is forbidden, but the act does not say void
    (`SportsWork.nonCompetitionAllowed`). [DLGS:2021:36 art. 26] «Il contratto non puo' contenere clausole di non concorrenza» -/
def WorkerPact.outcome (p : WorkerPact) : Outcome :=
  if p.written && p.consideration && p.limitedInObject && p.limitedInPlace then
    match p.months with
    | none => .void
    | some m => if p.sports then .undecided else .binds (min m (Bound.worker p.executive).capMonths)
  else .void

/-- The pact of an agent for the time after the agency. -/
structure AgentPact where
  written : Bool
  sameZone : Bool
  sameCustomers : Bool
  sameGoods : Bool
  months : Option Nat
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1751-bis] «Il patto che limita la concorrenza da parte dell'agente dopo lo scioglimento del contratto
    deve farsi per iscritto. Esso deve riguardare la medesima zona, clientela e genere di beni o servizi per i quali era
    stato concluso il contratto di agenzia e la sua durata non puo' eccedere i due anni successivi all'estinzione del
    contratto.» The article neither calls a pact that breaks these rules void nor reduces it: `undecided`. -/
def AgentPact.outcome (p : AgentPact) : Outcome :=
  match p.written && p.sameZone && p.sameCustomers && p.sameGoods, p.months with
  | true, some m => if m ≤ Bound.agent.capMonths then .binds m else .undecided
  | _, _ => .undecided

/-- The pact between traders. -/
structure TraderPact where
  limitedToZone : Bool
  limitedToActivity : Bool
  months : Option Nat
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2596] «Esso e' valido se circoscritto ad una determinata zona o ad una determinata attivita', e non
    puo' eccedere la durata di cinque anni. Se la durata del patto non e' determinata o e' stabilita per un periodo superiore
    a cinque anni, il patto e' valido per la durata di un quinquennio.» Reading adopted: a pact limited neither to a zone nor
    to an activity is not valid, since validity is given on that condition. -/
def TraderPact.outcome (p : TraderPact) : Outcome :=
  if p.limitedToZone || p.limitedToActivity then
    .binds (min (p.months.getD Bound.trader.capMonths) Bound.trader.capMonths)
  else .void

/-- Whether the pact can be relied on in court. Writing is asked here for proof, unlike in art. 2125.
    [RD:1942:262 art. 2596] «Il patto che limita la concorrenza deve essere provato per iscritto.» -/
def TraderPact.provable (written : Bool) : Bool := written

/-- The pact of the seller of a business that goes further than the ban of the law. -/
structure SellerPact where
  /-- Whether it would keep the seller from every professional activity. -/
  barsAllWork : Finding
  months : Option Nat
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2557] «Il patto di astenersi dalla concorrenza in limiti piu' ampi di quelli previsti dal comma
    precedente e' valido, purche' non impedisca ogni attivita' professionale dell'alienante. Esso non puo' eccedere la durata
    di cinque anni dal trasferimento. Se nel patto e' indicata una durata maggiore o la durata non e' stabilita, il divieto di
    concorrenza vale per il periodo di cinque anni dal trasferimento.» -/
def SellerPact.outcome (p : SellerPact) : Outcome :=
  match p.barsAllWork with
  | .established => .void
  | .denied => .binds (min (p.months.getD Bound.sellerOfBusiness.capMonths) Bound.sellerOfBusiness.capMonths)
  | .unassessed => .undecided

/-- **No pact binds beyond its limit.** -/
theorem never_beyond_cap (n : Nat) :
    (∀ p : WorkerPact, p.outcome = .binds n → n ≤ (Bound.worker p.executive).capMonths) ∧
    (∀ p : AgentPact, p.outcome = .binds n → n ≤ Bound.agent.capMonths) ∧
    (∀ p : TraderPact, p.outcome = .binds n → n ≤ Bound.trader.capMonths) ∧
    (∀ p : SellerPact, p.outcome = .binds n → n ≤ Bound.sellerOfBusiness.capMonths) := by
  refine ⟨fun p h => ?_, fun p h => ?_, fun p h => ?_, fun p h => ?_⟩
  · unfold WorkerPact.outcome at h
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact Nat.min_le_right _ _
    · cases h
  · unfold AgentPact.outcome at h
    split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
  · unfold TraderPact.outcome at h
    split at h
    · cases h; exact Nat.min_le_right _ _
    · cases h
  · unfold SellerPact.outcome at h
    split at h
    · cases h
    · cases h; exact Nat.min_le_right _ _
    · cases h

/-- Too long a duration never makes the pact of a worker void: if some duration binds, so does every other. -/
theorem worker_excess_is_cut (p : WorkerPact) (m n k : Nat) (h : { p with months := some m }.outcome = .binds k) :
    { p with months := some n }.outcome = .binds (min n (Bound.worker p.executive).capMonths) := by
  unfold WorkerPact.outcome at *
  simp only at *
  split at h
  · split at h
    · cases h
    · simp_all
  · cases h

/-- FINDING: a pact that states no duration has opposite effects. Between traders, and for the seller of a business, it holds
    for the longest time that the law allows; for a worker it is void. -/
theorem no_duration :
    (∀ p : TraderPact, (p.limitedToZone || p.limitedToActivity) = true → p.months = none → p.outcome = .binds 60) ∧
    (∀ p : SellerPact, p.barsAllWork = .denied → p.months = none → p.outcome = .binds 60) ∧
    (∀ p : WorkerPact, p.months = none → p.outcome = .void) := by
  refine ⟨fun p h hm => ?_, fun p h hm => ?_, fun p hm => ?_⟩
  · simp [TraderPact.outcome, h, hm, Bound.capMonths]
  · simp [SellerPact.outcome, h, hm, Bound.capMonths]
  · simp [WorkerPact.outcome, hm]

/-- FINDING: a pact of six years is cut to the limit for a worker, a seller and a trader; for an agent, whose limit is the
    shortest, the article states the limit but not what happens beyond it. -/
theorem six_years :
    WorkerPact.outcome ⟨false, true, true, true, true, some 72, false⟩ = .binds 36 ∧
    WorkerPact.outcome ⟨true, true, true, true, true, some 72, false⟩ = .binds 60 ∧
    SellerPact.outcome ⟨.denied, some 72⟩ = .binds 60 ∧
    TraderPact.outcome ⟨true, false, some 72⟩ = .binds 60 ∧
    AgentPact.outcome ⟨true, true, true, true, some 72⟩ = .undecided := by decide

/-- A trader needs a limit of zone or of activity; a worker needs both. -/
theorem zone_or_activity (executive : Bool) (m : Nat) :
    TraderPact.outcome ⟨true, false, some m⟩ = .binds (min m 60) ∧
    WorkerPact.outcome ⟨executive, true, true, false, true, some m, false⟩ = .void := by
  simp [TraderPact.outcome, WorkerPact.outcome, Bound.capMonths]

/-! ## The indemnity of the agent -/

/-- How the agent carries on his business. -/
inductive AgentForm where
  | individual | partnership | singleMemberCompany
  /-- A company formed only or mainly by commercial agents. -/
  | companyOfAgents
  | otherCompany
  deriving DecidableEq, Repr

/-- Whether accepting the pact gives the agent an indemnity; `sectorAgreement`: the national economic agreements of the
    sector extend it to companies of agents. [RD:1942:262 art. 1751-bis] «L'accettazione del patto di non concorrenza
    comporta, in occasione della cessazione del rapporto, la corresponsione all'agente commerciale di una indennita' di natura
    non provvigionale.»
    [L:2000:422 art. 23] «si applicano esclusivamente agli agenti che esercitano in forma individuale, di societa' di persone o
    di societa' di capitali con un solo socio, nonche', ove previsto da accordi economici nazionali di categoria, a societa'
    di capitali costituite esclusivamente o prevalentemente da agenti commerciali» -/
def agentIndemnity (form : AgentForm) (sectorAgreement : Bool) : Bool :=
  match form with
  | .individual | .partnership | .singleMemberCompany => true
  | .companyOfAgents => sectorAgreement
  | .otherCompany => false

/-- Who fixes its amount. The agreed amount has no least value in the article.
    [RD:1942:262 art. 1751-bis] «La determinazione della indennita' in base ai parametri di cui al precedente periodo e'
    affidata alla contrattazione tra le parti tenuto conto degli accordi economici nazionali di categoria. In difetto di
    accordo l'indennita' e' determinata dal giudice in via equitativa» -/
def courtFixesAgentIndemnity (amountAgreed : Bool) : Bool := !amountAgreed

/-- FINDING: silence on the money is fatal to the pact of a worker and harmless to that of an agent: there the pact is void,
    here the court fills the gap. -/
theorem silence_on_money (executive : Bool) (m : Nat) (h : m ≤ 24) :
    WorkerPact.outcome ⟨executive, true, false, true, true, some m, false⟩ = .void ∧
    AgentPact.outcome ⟨true, true, true, true, some m⟩ = .binds m ∧ courtFixesAgentIndemnity false = true := by
  simp [WorkerPact.outcome, AgentPact.outcome, courtFixesAgentIndemnity, Bound.capMonths, h]

/-! ## What is forbidden without a pact -/

/-- Conduct of a worker while the contract lasts. -/
structure Conduct where
  dealsInCompetition : Bool
  disclosesOrganisationOrMethods : Bool
  /-- Uses such information in a way that can harm the business. -/
  usesThemHarmfully : Bool
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2105] «Il prestatore di lavoro non deve trattare affari, per conto proprio o di terzi, in concorrenza con
    l'imprenditore, ne' divulgare notizie attinenti all'organizzazione e ai metodi di produzione dell'impresa, o farne uso in
    modo da poter recare ad essa pregiudizio.» -/
def Conduct.loyal (c : Conduct) : Bool :=
  !(c.dealsInCompetition || c.disclosesOrganisationOrMethods || c.usesThemHarmfully)

/-- Last day on which the seller of a business may not start one that can draw its customers away, with no pact at all.
    [RD:1942:262 art. 2557] «Chi aliena l'azienda deve astenersi, per il periodo di cinque anni dal trasferimento,
    dall'iniziare una nuova impresa che per l'oggetto, l'ubicazione o altre circostanze sia idonea a sviare la clientela
    dell'azienda ceduta.» -/
def sellerBanUntil (transferred : Date) : Date := (Span.years 5).lastDay transferred

/-- Whether the seller may open a business on the given day. For a farm the ban concerns only the connected activities:
    [RD:1942:262 art. 2557] «si applicano alle aziende agricole solo per le attivita' ad esse connesse, quando rispetto a queste
    sia possibile uno sviamento di clientela». -/
def sellerMayOpen (transferred day : Date) (drawsCustomers : Finding) (farmMainActivity : Bool) : Option Bool :=
  if farmMainActivity || decide (sellerBanUntil transferred < day) then some true else drawsCustomers.decide false true

/-- Whoever lets a business, or gives it in usufruct, is under the same ban until the end of the lease or usufruct, however
    long. [RD:1942:262 art. 2557] «Nel caso di usufrutto o di affitto dell'azienda il divieto di concorrenza disposto dal primo
    comma vale nei confronti del proprietario o del locatore per la durata dell'usufrutto o dell'affitto.» -/
def lessorBanMonths (leaseMonths : Nat) : Nat := leaseMonths

/-- The lessor of a business may be bound for longer than its seller, exactly when the lease exceeds five years. -/
theorem lessor_bound_longer_iff (leaseMonths : Nat) :
    Bound.sellerOfBusiness.capMonths < lessorBanMonths leaseMonths ↔ 60 < leaseMonths := Iff.rfl

/-- Acts of unfair competition, which no pact is needed to forbid. What is unfit or contrary to professional fairness is for
    the court. [RD:1942:262 art. 2598] «usa nomi o segni distintivi idonei a produrre confusione», «imita servilmente i
    prodotti di un concorrente», «diffonde notizie e apprezzamenti sui prodotti e sull'attivita' di un concorrente, idonei a
    determinarne il discredito, o si appropria di pregi dei prodotti o dell'impresa di un concorrente», «si vale direttamente
    o indirettamente di ogni altro mezzo non conforme ai principi della correttezza professionale e idoneo a danneggiare
    l'altrui azienda» -/
inductive UnfairAct where
  | confusion | discredit | takingMerits
  | otherMeans (contraryToFairness ableToHarm : Finding)
  deriving DecidableEq, Repr

/-- Other means need both elements, the named acts neither. -/
def UnfairAct.unfair : UnfairAct → Option Bool
  | .confusion | .discredit | .takingMerits => some true
  | .otherMeans .established .established => some true
  | .otherMeans .denied _ | .otherMeans _ .denied => some false
  | .otherMeans _ _ => none

/-- Whether a business may refuse a customer or treat him differently. For any but a legal monopoly this article sets no duty.
    [RD:1942:262 art. 2597] «Chi esercita un'impresa in condizione di monopolio legale ha l'obbligo di contrattare con chiunque
    richieda le prestazioni che formano oggetto dell'impresa, osservando la parita' di trattamento.» -/
def mustContract (legalMonopoly partOfBusiness : Bool) : Bool := legalMonopoly && partOfBusiness

/-! ## What passes with a business -/

/-- Whether the buyer takes over a contract made for the business. [RD:1942:262 art. 2558] «Se non e' pattuito diversamente,
    l'acquirente dell'azienda subentra nei contratti stipulati per l'esercizio dell'azienda stessa che non abbiano carattere
    personale.» The same holds for the usufructuary and the lessee while their right lasts. -/
def contractPasses (excludedByPact personal : Bool) : Bool := !excludedByPact && !personal

/-- Whether the other party to such a contract may withdraw on the given day.
    [RD:1942:262 art. 2558] «Il terzo contraente puo' tuttavia recedere dal contratto entro tre mesi dalla notizia del
    trasferimento, se sussiste una giusta causa, salvo in questo caso la responsabilita' dell'alienante.» -/
def thirdPartyMayWithdraw (learned day : Date) (cause : Finding) : Option Bool :=
  if day ≤ (Span.months 3).lastDay learned then cause.decide true false else some false

/-- Whether the transfer of the credits of the business counts against third persons, without notice to the debtor.
    [RD:1942:262 art. 2559] «ha effetto, nei confronti dei terzi, dal momento dell'iscrizione del trasferimento nel registro
    delle imprese» -/
def creditsPassedAgainstThirds (registered : Option Date) (day : Date) : Bool :=
  match registered with
  | none => false
  | some r => decide (r ≤ day)

/-- Whether a debtor who paid the seller is free. [RD:1942:262 art. 2559] «Tuttavia il debitore ceduto e' liberato se paga in
    buona fede all'alienante.» -/
def debtorFreedByPayingSeller (goodFaith : Finding) : Option Bool := goodFaith.decide true false

/-- Who answers for a debt of the business older than the transfer: the seller, and the buyer. The rule on the buyer is for
    commercial businesses; for others `none`. `special`: a tax or tax penalty of the seller, or the pay of a worker, for which other
    laws bind the buyer whatever the books say; then `none` for him: see `BusinessTransfer.buyerOwesTax` and
    `BusinessTransfer.Proceedings.buyerJointlyOwesOldPay`. [RD:1942:262 art. 2560] «L'alienante non e' liberato dai debiti, inerenti
    all'esercizio dell'azienda ceduta anteriori al trasferimento, se non risulta che i creditori vi hanno consentito. Nel
    trasferimento di un'azienda commerciale risponde dei debiti suddetti anche l'acquirente dell'azienda, se essi risultano dai
    libri contabili obbligatori.» -/
def debtors (special creditorConsented commercial inBooks : Bool) : Bool × Option Bool :=
  (!creditorConsented, if commercial && !special then some inBooks else none)

/-- A clause between seller and buyer that moves the debts frees nobody: without the consent of the creditor the seller always
    answers, whatever the books say. -/
theorem seller_not_freed (special commercial inBooks : Bool) : (debtors special false commercial inBooks).1 = true := rfl

end ItalianLaw.Business.NonCompetition
