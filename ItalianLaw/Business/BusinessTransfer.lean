import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms
import ItalianLaw.Business.NonCompetition
import ItalianLaw.Labour.Trial

/-!
# Transfer of a business: sale, usufruct and lease

What an agreement on a business needs (form, filing), what passes with it by itself and what only if the parties say so
(contracts, credits, debts, firm name, mark), the duties of a tenant or usufructuary, the rules on firm name, shop sign and
mark, the workers, and the taxes of the seller.

COVERS RD:1942:262 2555-2574
COVERS RD:1942:262 2112
COVERS L:1990:428 47
COVERS DLGS:2024:173 16
LEFT OUT RD:1942:262 2555: definition of the business
LEFT OUT RD:1942:262 2112: collective agreement, dismissal and resignation after the transfer, which are in Labour/Trial
LEFT OUT L:1990:428 47: paragraphs 1-bis and 4: in the proceedings of the crisis code the notice can come from the bidder alone, and the duties hold also when a controlling company took the decision
LEFT OUT L:1990:428 47: what the notice must contain and to which unions it goes
LEFT OUT DLGS:2024:173 16: the article holds, as far as it fits, for every transfer of a business, also a contribution to a company
LEFT OUT RD:1942:262 2557: ban on competition and the pact that widens it, in Business/NonCompetition
LEFT OUT RD:1942:262 2558: only its scope is used here; the passage of contracts is in Business/NonCompetition
LEFT OUT RD:1942:262 2560: only its scope is used here; who answers for the debts is NonCompetition.debtors
LEFT OUT RD:1942:262 2570: collective marks; the terms of their use are in the regulations of the holder
LEFT OUT RD:1942:262 2574: refers to the special laws, for which see Business/IndustrialProperty

Already in other modules: `NonCompetition.contractPasses`, `thirdPartyMayWithdraw`, `creditsPassedAgainstThirds`,
`debtorFreedByPayingSeller`, `debtors` (artt. 2558–2560); `Labour.Trial.oweOldCredits`, `oldAgreementApplies`,
`mayLeaveAfterTransfer` (art. 2112); `LabourSupply.takeoverIsNoTransfer` (new contractor taking over staff).
Special law: for a business in insolvency proceedings art. 47 of L. 428/1990 takes back parts of art. 2112; there the functions
of `Trial` return `none` (`special`): use `Proceedings`. For the taxes of the seller use `buyerOwesTax` instead of
`NonCompetition.debtors`. For the rights of a publisher that is sold: `Copyright.publisherMayTransfer`.
Not modelled: the shorter terms that notes 6 and 11a to art. 47 give for banks in crisis and for special administration; the
guarantee fund for severance pay; transfers of businesses to banks (art. 58 of D.Lgs. 385/1993).
-/

namespace ItalianLaw.Business.BusinessTransfer

open ItalianLaw.Core

/-! ## Form and filing -/

/-- A contract that transfers a business or gives the enjoyment of it. -/
structure Deed where
  /-- The business is of those that must be registered. -/
  registrable : Bool
  written : Bool
  /-- Public deed, or private writing authenticated by a notary. -/
  authenticated : Bool
  /-- The form that the law prescribes for the single goods (such as land), or for the special nature of the contract, is
      kept. For immovables see `Civil.ContractForm.voidForForm`. -/
  formOfGoodsKept : Bool
  deriving DecidableEq, Repr

inductive Defect where
  /-- The contract cannot be proved as art. 2556 requires. -/
  | proof
  /-- What follows is said by the rule that prescribes that form, not by art. 2556. -/
  | formOfGoods
  /-- The contract is not in the form in which it is filed for the register of businesses. -/
  | notForTheRegister
  deriving DecidableEq, Repr

/-- What is wrong with the form of the contract. For a business that need not be registered the article asks for nothing itself.
    [RD:1942:262 art. 2556] «Per le imprese soggette a registrazione i contratti che hanno per oggetto il trasferimento della
    proprieta' o il godimento dell'azienda devono essere provati per iscritto, salva l'osservanza delle forme stabilite dalla
    legge per il trasferimento dei singoli beni che compongono l'azienda o per la particolare natura del contratto.»
    [RD:1942:262 art. 2556] «I contratti di cui al primo comma, in forma pubblica o per scrittura privata autenticata, devono
    essere depositati per l'iscrizione nel registro delle imprese» -/
def Deed.defects (d : Deed) : List Defect :=
  (if d.registrable && !d.written then [.proof] else []) ++
  (if !d.formOfGoodsKept then [.formOfGoods] else []) ++
  (if d.registrable && !d.authenticated then [.notForTheRegister] else [])

/-- A plain writing can prove the contract but is not in the form for the register. -/
theorem plain_writing : Deed.defects ⟨true, true, false, true⟩ = [.notForTheRegister] := rfl

/-- Only a contract on a registrable business can fail for want of proof in writing. -/
theorem proof_defect_iff (d : Deed) : .proof ∈ d.defects ↔ d.registrable = true ∧ d.written = false := by
  obtain ⟨r, w, a, g⟩ := d
  cases r <;> cases w <;> cases a <;> cases g <;> decide

/-- Last day for the filing by the notary. From which day the thirty days run the article does not say: `start` is an input.
    [RD:1942:262 art. 2556] «nel termine di trenta giorni, a cura del notaio rogante o autenticante» -/
def filingDeadline (start : Date) : Date := plainExpiry start (.days 30)

/-! ## Which rules hold for a sale, a usufruct and a lease -/

inductive Title where
  | sale | usufruct | lease
  deriving DecidableEq, Repr

inductive Rule where
  | banOnCompetition
  | contractsPass
  | creditsPass
  | debtsOfTheSeller
  | managementAndInventory
  deriving DecidableEq, Repr

/-- Whether a rule on the transfer of a business holds for the title; `none` where the article does not name that title.
    `creditsIncluded`: the usufruct extends to the credits.
    [RD:1942:262 art. 2557] «Nel caso di usufrutto o di affitto dell'azienda il divieto di concorrenza disposto dal primo comma
    vale nei confronti del proprietario o del locatore per la durata dell'usufrutto o dell'affitto.»
    [RD:1942:262 art. 2558] «Le stesse disposizioni si applicano anche nei confronti dell'usufruttuario e dell'affittuario per
    la durata dell'usufrutto e dell'affitto.»
    [RD:1942:262 art. 2559] «Le stesse disposizioni si applicano anche nel caso di usufrutto dell'azienda, se esso si estende
    ai crediti relativi alla medesima.»
    [RD:1942:262 art. 2560] «L'alienante non e' liberato dai debiti, inerenti all'esercizio dell'azienda ceduta anteriori al
    trasferimento»
    [RD:1942:262 art. 2562] «Le disposizioni dell'articolo precedente si applicano anche nel caso di affitto dell'azienda.» -/
def ruleHolds (t : Title) (creditsIncluded : Bool) : Rule → Option Bool
  | .banOnCompetition | .contractsPass => some true
  | .creditsPass => match t with
    | .sale => some true
    | .usufruct => some creditsIncluded
    | .lease => none
  | .debtsOfTheSeller => match t with
    | .sale => some true
    | .usufruct | .lease => none
  | .managementAndInventory => some (t != .sale)

/-- FINDING: the tenant of a business takes over the contracts by law, but whether an assignment of the credits to him counts
    against third persons without notice to the debtors the text does not say: art. 2559 names the usufruct only, and art. 2562
    extends to the lease only the article on the usufructuary. -/
theorem lease_silent_on_credits (c : Bool) :
    ruleHolds .lease c .contractsPass = some true ∧ ruleHolds .lease c .creditsPass = none ∧
    ruleHolds .usufruct true .creditsPass = some true := ⟨rfl, rfl, rfl⟩

/-! ## Duties of the usufructuary and of the tenant -/

/-- How the usufructuary or tenant runs the business. -/
structure Management where
  underItsFirmName : Bool
  purposeChanged : Bool
  /-- Organisation, plant and normal stocks kept efficient. -/
  efficiencyKept : Finding
  stoppedArbitrarily : Finding
  deriving DecidableEq, Repr

/-- Whether art. 1015 applies: the court may end the right for abuse, or order a security, a lease, an administration or
    possession of the owner against a yearly sum. `none` also if the only breach is the dropped firm name: the obligation
    whose breach counts may be the duty of management alone or the one on the name as well, and the words do not settle it.
    [RD:1942:262 art. 2561] «L'usufruttuario dell'azienda deve esercitarla sotto la ditta che la contraddistingue. Egli deve
    gestire l'azienda senza modificarne la destinazione e in modo da conservare l'efficienza dell'organizzazione e degli
    impianti e le normali dotazioni di scorte. Se non adempie a tale obbligo o cessa arbitrariamente dalla gestione
    dell'azienda, si applica l'art. 1015.»
    [RD:1942:262 art. 1015] «L'usufrutto puo' anche cessare per l'abuso che faccia l'usufruttuario del suo diritto»,
    «L'autorita' giudiziaria puo', secondo le circostanze, ordinare che l'usufruttuario dia garanzia, qualora ne sia esente, o
    che i beni siano locati o posti sotto amministrazione a spese di lui» -/
def Management.abuse (m : Management) : Option Bool :=
  if m.purposeChanged || m.efficiencyKept == .denied || m.stoppedArbitrarily == .established then some true
  else if m.efficiencyKept == .established && m.stoppedArbitrarily == .denied && m.underItsFirmName then some false
  else none

/-- One kind of goods in the inventory. -/
structure InventoryLine where
  atStart : Nat
  atEnd : Nat
  /-- Current value of one unit at the end. -/
  valueAtEnd : NatCents
  deriving DecidableEq, Repr

/-- Money that settles the difference of the inventories; positive if there is more at the end than at the start. The value at
    the start does not count. [RD:1942:262 art. 2561] «La differenza tra le consistenze d'inventario all'inizio e al termine
    dell'usufrutto e' regolata in danaro, sulla base dei valori correnti al termine dell'usufrutto.» Whether the parties may
    settle it otherwise the article does not say. -/
def inventoryBalance (lines : List InventoryLine) : Int :=
  (lines.map fun l => ((l.atEnd : Int) - l.atStart) * l.valueAtEnd).sum

/-- Who gives back the same quantities owes nothing and is owed nothing, however much the prices rose. -/
theorem same_quantities_no_balance (lines : List InventoryLine) (h : ∀ l ∈ lines, l.atEnd = l.atStart) :
    inventoryBalance lines = 0 := by
  induction lines with
  | nil => rfl
  | cons l rest ih =>
    have h1 := h l (List.mem_cons_self ..)
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [inventoryBalance, List.map_cons, List.sum_cons] at *
    rw [h1, h2]; simp

/-! ## Firm name, company name and shop sign -/

/-- Whether the firm name contains what it must; `derived`: it was acquired with the business (art. 2565).
    [RD:1942:262 art. 2563] «La ditta, comunque sia formata, deve contenere almeno il cognome o la sigla dell'imprenditore,
    salvo quanto e' disposto dall'art. 2565.» -/
def firmNameComplete (surnameOrInitials derived : Bool) : Bool := surnameOrInitials || derived

/-- Whether the register must refuse the firm name of a commercial business.
    [RD:1942:262 art. 2566] «deve rifiutare l'iscrizione della ditta, se questa non e' conforme a quanto e' prescritto dal
    secondo comma dell'art. 2563 o, trattandosi di ditta derivata, se non e' depositata copia dell'atto in base al quale ha
    avuto luogo la successione nell'azienda» -/
def registerRefuses (surnameOrInitials derived deedFiled : Bool) : Bool :=
  !firmNameComplete surnameOrInitials derived || (derived && !deedFiled)

/-- A buyer who keeps the name of the seller has to file the deed, whatever the name contains. -/
theorem derived_name_needs_deed (s : Bool) : registerRefuses s true false = true ∧ registerRefuses s true true = false := by
  cases s <;> decide

inductive Sign where
  | firmName | companyName | shopSign
  deriving DecidableEq, Repr

/-- Whether a sign must be completed or changed because of the one another trader uses.
    [RD:1942:262 art. 2564] «Quando la ditta e' uguale o simile a quella usata da altro imprenditore e puo' creare confusione
    per l'oggetto dell'impresa e per il luogo in cui questa e' esercitata, deve essere integrata o modificata con indicazioni
    idonee a differenziarla.»
    [RD:1942:262 art. 2567] «Tuttavia si applicano anche ad esse le disposizioni dell'art. 2564.»
    [RD:1942:262 art. 2568] «Le disposizioni del primo comma dell'art. 2564 si applicano all'insegna.» -/
def mustDiffer (sameOrSimilar : Bool) (confusion : Finding) : Option Bool :=
  if sameOrSimilar then confusion.decide true false else some false

/-- Which of two commercial businesses has to change: `some true` if it is the first. `none` if the registers do not decide, or
    for a shop sign, to which only the first paragraph is extended; the days are those of registration.
    [RD:1942:262 art. 2564] «Per le imprese commerciali l'obbligo dell'integrazione o modificazione spetta a chi ha iscritto la
    propria ditta nel registro delle imprese in epoca posteriore.» -/
def firstMustChange (s : Sign) (first second : Option Date) : Option Bool :=
  match s, first, second with
  | .shopSign, _, _ => none
  | _, some a, some b => if b < a then some true else if a < b then some false else none
  | _, _, _ => none

/-- How the business comes to its new holder. -/
inductive Passage where
  | betweenLiving (sellerConsents : Bool)
  | onDeath (willSaysOtherwise : Bool)
  deriving DecidableEq, Repr

/-- Whether the firm name passes; `withBusiness`: the business passes too.
    [RD:1942:262 art. 2565] «La ditta non puo' essere trasferita separatamente dall'azienda. Nel trasferimento dell'azienda per
    atto tra vivi la ditta non passa all'acquirente senza il consenso dell'alienante. Nella successione nell'azienda per causa
    di morte la ditta si trasmette al successore, salvo diversa disposizione testamentaria.» -/
def firmNamePasses (withBusiness : Bool) : Passage → Bool
  | .betweenLiving consents => withBusiness && consents
  | .onDeath otherwise => withBusiness && !otherwise

/-- A clause that sells the name alone transfers nothing. -/
theorem name_alone_never_passes (p : Passage) : firmNamePasses false p = false := by cases p <;> rfl

/-- Whether an act passes the mark together with the business when it is silent on the mark; only a presumption.
    [RD:1942:262 art. 2573] «Quando il marchio e' costituito da un segno figurativo, da una denominazione di fantasia o da una
    ditta derivata, si presume che il diritto all'uso esclusivo di esso sia trasferito insieme con l'azienda.» -/
def markPresumedToPass (figurativeFancyOrDerivedName : Bool) : Bool := figurativeFancyOrDerivedName

/-- FINDING: a sale of a business that is silent on names and contracts has opposite effects on its parts. The contracts that
    are not personal pass, a mark made of a derived firm name is presumed to pass, and the same words as a firm name do not
    pass unless the seller consents (in what form he consents art. 2565 does not say). On death, silence passes the firm name
    too. -/
theorem silence_in_a_sale :
    NonCompetition.contractPasses false false = true ∧ markPresumedToPass true = true ∧
    firmNamePasses true (.betweenLiving false) = false ∧ firmNamePasses true (.onDeath false) = true := by decide

/-! ## Marks in the Civil Code -/

/-- Whether a registered mark may be transferred or licensed, for all or for a part of the goods. A condition of the transfer;
    what becomes of an act against it the article does not say. The special law has the same condition and more for licences:
    `IndustrialProperty.licenceMeetsConditions`. [RD:1942:262 art. 2573] «Il marchio puo' essere trasferito o concesso in licenza per la
    totalita' o per una parte dei prodotti o servizi per i quali e' stato registrato, purche' in ogni caso dal trasferimento o
    dalla licenza non derivi inganno in quei caratteri dei prodotti o servizi che sono essenziali nell'apprezzamento del
    pubblico.» -/
def markTransferAdmitted (deceivesPublic : Finding) : Option Bool := deceivesPublic.decide false true

/-- Whether a trader may use a mark that another has registered.
    [RD:1942:262 art. 2569] «ha diritto di valersene in modo esclusivo per i prodotti o servizi per i quali e' stato
    registrato», «In mancanza di registrazione il marchio e' tutelato a norma dell'art. 2571.»
    [RD:1942:262 art. 2571] «Chi ha fatto uso di un marchio non registrato ha la facolta' di continuare ad usarne, nonostante la
    registrazione da altri ottenuta, nei limiti in cui anteriormente se ne e' valso.» -/
def priorUserMayContinue (usedBeforeRegistration withinFormerLimits : Bool) : Bool :=
  usedBeforeRegistration && withinFormerLimits

/-- Whether a reseller deals lawfully with the marks on the goods; to add his own is always allowed. [RD:1942:262 art. 2572] «Il rivenditore puo' apporre il proprio marchio ai
    prodotti che mette in vendita, ma non puo' sopprimere il marchio del produttore.» -/
def resellerInOrder (removesMakersMark : Bool) : Bool := !removesMakersMark

/-! ## The workers -/

/-- An operation by which an activity passes to another holder. -/
structure Operation where
  /-- Following an assignment under contract or a merger, whatever the kind of act; usufruct and lease too. -/
  holderChanges : Bool
  /-- The economic activity was organised before the transfer; for a part, the activity to which it belongs. -/
  organisedBefore : Bool
  keepsIdentity : Finding
  /-- For a part of a business only: it is functionally autonomous. -/
  partAutonomous : Option Finding
  /-- For a part: seller and buyer identify it as such at the time of its transfer. -/
  partIdentified : Bool
  deriving DecidableEq, Repr

/-- Whether art. 2112 applies, so that the workers pass. An aim of profit is not needed. (Taking over staff as the new
    contractor is another case: `LabourSupply.takeoverIsNoTransfer`.) That the activity keeps its identity is said of the business;
    whether an autonomous and identified part must keep its own as well is not said: `none` if it does not.
    [RD:1942:262 art. 2112] «si intende per trasferimento d'azienda qualsiasi operazione che, in seguito a cessione
    contrattuale o fusione, comporti il mutamento nella titolarita' di un'attivita' economica organizzata, con o senza scopo di
    lucro, preesistente al trasferimento e che conserva nel trasferimento la propria identita' a prescindere dalla tipologia
    negoziale o dal provvedimento sulla base del quale il trasferimento e' attuato ivi compresi l'usufrutto o l'affitto di
    azienda. Le disposizioni del presente articolo si applicano altresi' al trasferimento di parte dell'azienda, intesa come
    articolazione funzionalmente autonoma di un'attivita' economica organizzata, identificata come tale dal cedente e dal
    cessionario al momento del suo trasferimento.» -/
def Operation.isTransfer (o : Operation) : Option Bool :=
  if !o.holderChanges || !o.organisedBefore then some false
  else match o.partAutonomous with
    | none => o.keepsIdentity.decide true false
    | some .denied => some false
    | some .unassessed => if o.partIdentified then none else some false
    | some .established =>
      if !o.partIdentified then some false else if o.keepsIdentity == .established then some true else none

/-- Where the seller of a part gives the buyer a contract for services carried out with that part, he answers with the buyer
    for the pay of the workers as client: `LabourSupply.clientLiable`, for two years from the end of the contract.
    [RD:1942:262 art. 2112] «Nel caso in cui l'alienante stipuli con l'acquirente un contratto di appalto la cui esecuzione
    avviene utilizzando il ramo d'azienda oggetto di cessione, tra appaltante e appaltatore opera un regime di solidarieta' di
    cui all'articolo 29, comma 2, del decreto legislativo 10 settembre 2003, n. 276.» -/
def sellerAnswersAsClient (contractBack carriedOutWithThePart : Bool) : Bool := contractBack && carriedOutWithThePart

/-- Whether the unions must be told beforehand. The whole business counts, also when only a part passes.
    [L:1990:428 art. 47] «un trasferimento d'azienda in cui sono complessivamente occupati piu' di quindici lavoratori, anche
    nel caso in cui il trasferimento riguardi una parte d'azienda» -/
def unionNoticeDue (workersInAll : Nat) : Bool := decide (15 < workersInAll)

/-- Whether the written notice was in time: before the deed, or before a binding agreement if there was one earlier.
    (Other terms hold for banks in crisis and some special administrations: see the header.)
    [L:1990:428 art. 47] «almeno venticinque giorni prima che sia perfezionato l'atto da cui deriva il trasferimento o che sia
    raggiunta un'intesa vincolante tra le parti, se precedente» -/
def noticeInTime (notice deed : Date) (bindingAgreement : Option Date) : Prop :=
  notice.addDays 25 ≤ Date.min deed (bindingAgreement.getD deed)

instance (n d : Date) (b : Option Date) : Decidable (noticeInTime n d b) := by unfold noticeInTime; infer_instance

/-- A preliminary contract that binds brings the term forward: a notice 25 days before the deed is too late if the parties were
    bound a day earlier. -/
theorem preliminary_counts :
    noticeInTime ⟨2026, 3, 1⟩ ⟨2026, 3, 26⟩ none ∧ ¬ noticeInTime ⟨2026, 3, 1⟩ ⟨2026, 3, 26⟩ (some ⟨2026, 3, 25⟩) ∧
    unionNoticeDue 15 = false ∧ unionNoticeDue 16 = true := by decide

/-- Last day on which the unions can ask for the joint examination, and last day to begin it.
    [L:1990:428 art. 47] «comunicata entro sette giorni dal ricevimento della comunicazione di cui al comma 1, il cedente e il
    cessionario sono tenuti ad avviare, entro sette giorni dal ricevimento della predetta richiesta, un esame congiunto» -/
def examinationTerm (received : Date) : Date := plainExpiry received (.days 7)

/-- Whether the consultation is over without an agreement. Reading adopted: ten whole days must have passed after the day of
    its beginning; one could also count that day.
    [L:1990:428 art. 47] «La consultazione si intende esaurita qualora, decorsi dieci giorni dal suo inizio, non sia stato
    raggiunto un accordo.» -/
def consultationOver (began day : Date) : Prop := plainExpiry began (.days 10) < day

instance (b d : Date) : Decidable (consultationOver b d) := by unfold consultationOver; infer_instance

/-- What the breach of these duties is. That the transfer is void or without effect the article does not say.
    [L:1990:428 art. 47] «Il mancato rispetto, da parte del cedente o del cessionario, degli obblighi previsti dai commi 1 e 2
    costituisce condotta antisindacale» -/
def antiUnionConduct (noticeDue noticeOk examinationRefused : Bool) : Bool := noticeDue && (!noticeOk || examinationRefused)

/-- State of the business that is transferred. -/
inductive Proceedings where
  /-- No proceedings, or a liquidation in which the activity goes on: paragraph 5 of art. 47 does not name it. -/
  | ordinary
  /-- Composition with creditors with indirect continuity, transfer after its opening; or debt restructuring agreements that
      were approved and do not aim at liquidation. -/
  | continuity
  /-- Judicial liquidation, composition for liquidation or administrative liquidation, when the activity is not continued by
      order or has ceased. -/
  | liquidation
  /-- Special administration of large businesses. -/
  | specialAdministration
  deriving DecidableEq, Repr

/-- How far a union agreement made in the consultation, to save jobs, can depart from art. 2112. -/
inductive Departure where
  | nothing
  /-- Only the conditions of work; the workers pass. -/
  | conditionsOfWork
  /-- Paragraphs 1, 3 and 4 of art. 2112: rights kept, collective agreement kept, transfer no ground for dismissal. -/
  | paragraphs1and3and4
  | ruledBySpecialLaw
  deriving DecidableEq, Repr

/-- [L:1990:428 art. 47] «con finalita' di salvaguardia dell'occupazione, l'articolo 2112 del codice civile, fermo il
    trasferimento al cessionario dei rapporti di lavoro, trova applicazione, per quanto attiene alle condizioni di lavoro, nei termini e con le limitazioni previste dall'accordo medesimo»
    [L:1990:428 art. 47] «nel caso in cui la continuazione dell'attivita' non sia stata disposta o sia cessata, i rapporti di
    lavoro continuano con il cessionario. Tuttavia, in tali ipotesi, nel corso delle consultazioni di cui ai precedenti commi,
    possono comunque stipularsi, con finalita' di salvaguardia dell'occupazione, contratti collettivi ai sensi dell'articolo 51
    del decreto legislativo 15 giugno 2015, n. 81, in deroga all'articolo 2112, commi 1, 3 e 4, del codice civile; resta
    altresi' salva la possibilita' di accordi individuali, anche in caso di esodo incentivato dal rapporto di lavoro, da
    sottoscriversi nelle sedi di cui all'articolo 2113, ultimo comma del codice civile»
    [L:1990:428 art. 47] «Se il trasferimento riguarda imprese ammesse all'amministrazione straordinaria trova applicazione la
    disciplina speciale di riferimento.» For an ordinary business the article provides no departure. -/
def Proceedings.unionMayDepart : Proceedings → Departure
  | .ordinary => .nothing
  | .continuity => .conditionsOfWork
  | .liquidation => .paragraphs1and3and4
  | .specialAdministration => .ruledBySpecialLaw

/-- Whether the buyer owes, with the seller, what the workers had earned before the transfer; `none` where another law decides.
    [RD:1942:262 art. 2112] «Il cedente ed il cessionario sono obbligati, in solido, per tutti i crediti che il lavoratore aveva
    al tempo del trasferimento.»
    [L:1990:428 art. 47] «Nelle ipotesi previste dal comma 5, non si applica l'articolo 2112, comma 2, del codice civile e il
    trattamento di fine rapporto e' immediatamente esigibile nei confronti del cedente dell'azienda.» -/
def Proceedings.buyerJointlyOwesOldPay : Proceedings → Option Bool
  | .ordinary | .continuity => some true
  | .liquidation => some false
  | .specialAdministration => none

/-- In an ordinary transfer the buyer owes the old pay even when the worker released the seller; from a business in liquidation
    whose activity does not go on he buys free of it. -/
theorem old_pay (released : Bool) :
    (Labour.Trial.oweOldCredits false released).2 = some true ∧ Proceedings.ordinary.buyerJointlyOwesOldPay = some true ∧
    Proceedings.liquidation.buyerJointlyOwesOldPay = some false := ⟨rfl, rfl, rfl⟩

/-- Whether a worker who did not pass comes first when the buyer hires; `agreedMonths`: longer period of a collective agreement.
    A worker hired so has no right from art. 2112.
    [L:1990:428 art. 47] «hanno diritto di precedenza nelle assunzioni che questi ultimi effettuino entro un anno dalla data del
    trasferimento, ovvero entro il periodo maggiore stabilito dagli accordi collettivi» -/
def precedenceOn (transferred hiring : Date) (agreedMonths : Option Nat) : Prop :=
  transferred ≤ hiring ∧ hiring ≤ plainExpiry transferred (.months (max 12 (agreedMonths.getD 12)))

instance (t h : Date) (m : Option Nat) : Decidable (precedenceOn t h m) := by unfold precedenceOn; infer_instance

/-! ## Taxes and penalties of the seller -/

/-- A tax debt of the seller when the business passes. -/
structure TaxDebt where
  /-- What is owed for tax and penalties. -/
  owed : NatCents
  /-- What the acts of the offices show at the day of the transfer. -/
  shownInActs : NatCents
  /-- Violation of the year of the transfer or of the two before, or penalty imposed and contested in that time. -/
  recentOrContested : Bool
  /-- The certificate asked for is negative, or was not given within forty days. -/
  certificateFrees : Bool
  /-- The transfer was made to defraud the tax claims. -/
  fraud : Finding
  /-- Transfer within the negotiated settlement of the crisis or a judicial instrument of the crisis code (for a subsidiary: on
      the further conditions of paragraph 6). -/
  crisisInstrument : Bool
  deriving DecidableEq, Repr

/-- What the buyer owes to the tax office for the seller, after the seller has been pursued first. A clause between the parties
    is not among the exceptions. `none` if the fraud is still open; under fraud the limits of the article fall away and the whole
    debt is owed. Reading adopted: the limitations that fall away are all those of the article, on value, time, acts and
    certificate; one could also mean the limits of the first two paragraphs alone. Whether the seller must still be pursued first in case of
    fraud is not said.
    [DLGS:2024:173 art. 16] «Il cessionario e' responsabile in solido, fatto salvo il beneficio della preventiva escussione del
    cedente ed entro i limiti del valore dell'azienda o del ramo d'azienda, per il pagamento dell'imposta e delle sanzioni
    riferibili alle violazioni commesse nell'anno in cui e' avvenuta la cessione e nei due precedenti, nonche' per quelle gia'
    irrogate e contestate nel medesimo periodo anche se riferite a violazioni commesse in epoca anteriore. 2. L'obbligazione del
    cessionario e' limitata al debito risultante, alla data del trasferimento, dagli atti degli uffici»
    [DLGS:2024:173 art. 16] «Il certificato, se negativo, ha pieno effetto liberatorio del cessionario, del pari liberato ove il
    certificato non sia rilasciato entro quaranta giorni dalla richiesta. 4. La responsabilita' del cessionario non e' soggetta
    alle limitazioni previste nel presente articolo qualora la cessione sia stata attuata in frode dei crediti tributari»
    [DLGS:2024:173 art. 16] «Salva l'applicazione del comma 4, la disposizione di cui al comma 1 non trova applicazione quando la
    cessione avviene nell'ambito della composizione negoziata della crisi» This code applies from 1 January 2027; until then the
    old law, art. 14 of D.Lgs. 472/1997, governs (`Tax.Codes`). -/
def buyerOwesTax (businessValue : NatCents) (d : TaxDebt) : Option NatCents :=
  d.fraud.decide d.owed
    (if d.recentOrContested && !d.certificateFrees && !d.crisisInstrument then min businessValue (min d.owed d.shownInActs)
     else 0)

/-- Whether the fraud is presumed, until the contrary is proved. [DLGS:2024:173 art. 16] «La frode si presume, salvo prova
    contraria, quando il trasferimento sia effettuato entro sei mesi dalla constatazione di una violazione penalmente
    rilevante.» -/
def fraudPresumed (crimeFound transferred : Date) : Prop :=
  crimeFound ≤ transferred ∧ transferred ≤ plainExpiry crimeFound (.months 6)

instance (c t : Date) : Decidable (fraudPresumed c t) := by unfold fraudPresumed; infer_instance

/-- Without fraud the buyer never owes more than the business is worth, nor more than the seller owed. -/
theorem buyer_tax_bounds (v n : NatCents) (d : TaxDebt) (hf : d.fraud = .denied) (h : buyerOwesTax v d = some n) :
    n ≤ v ∧ n ≤ d.owed := by
  simp only [buyerOwesTax, hf, Finding.decide, Option.some.injEq] at h
  subst h
  split
  · exact ⟨Nat.min_le_left .., Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_left ..)⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- The same debt, of 50 000 euros, on a business worth 30 000: the value is the limit without fraud, and none with it. -/
theorem fraud_removes_the_limit :
    buyerOwesTax (euros 30000) ⟨euros 50000, euros 50000, true, false, .denied, false⟩ = some (euros 30000) ∧
    buyerOwesTax (euros 30000) ⟨euros 50000, euros 50000, true, false, .established, false⟩ = some (euros 50000) := by decide

end ItalianLaw.Business.BusinessTransfer
