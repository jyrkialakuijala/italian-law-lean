import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Customer due diligence against money laundering

Who is bound; the own risk assessment; when a client must be identified and checked; what must be done, how, and before
what; who the beneficial owner is. D.Lgs. 21 November 2007, n. 231, artt. 1 to 20.

A definition here tells whether a step of a procedure does what the articles order. That a contract made against them is void
is nowhere said in these articles. Simplified and enhanced measures, third parties, the register of owners, duties of the
client: `EnhancedDueDiligence.lean`. Records, reports, the duty to abstain: `SuspiciousTransactions.lean`. Crimes and fines:
`AntiLaunderingPenalties.lean`.
Cash and cheques: `Civil/CashPayments.lean`. Frozen funds: `AssetFreezes.lean`. Whether a client is retail or professional
plays no part in these articles.

    COVERS DLGS:2007:231 1-3, 15-20
    LEFT OUT DLGS:2007:231 1: only the definitions used below; title IV has its own for gaming
    LEFT OUT DLGS:2007:231 2: aims and the meaning of laundering and financing of terrorism; the suspicion is an input here
    LEFT OUT DLGS:2007:231 3: how each category is defined by other acts; paragraph 8 is in SuspiciousTransactions; branches in other Member States follow the law there
    LEFT OUT DLGS:2007:231 16: requirements of size, and measures against a group in a third country, set by the authorities and by a regulation of the Union
    LEFT OUT DLGS:2007:231 16-ter: the national analysis made by the Committee; only the duty of paragraph 4 is used
    LEFT OUT DLGS:2007:231 17: criteria for graduating the measures, and proof towards the authorities that they are adequate; the degree of risk is an input
    LEFT OUT DLGS:2007:231 19: sources with which an identity may be checked, a free choice

The text used is the one in force since 23 July 2026; earlier wordings are not modelled.
-/

namespace ItalianLaw.Business.CustomerDueDiligence

open ItalianLaw.Core

/-- What a procedure leaves out: the items that are due and not done. A step complies when the list is empty. -/
def missing {α : Type} (due : List α) (done : α → Bool) : List α := due.filter fun a => !done a

theorem missing_nil_iff {α : Type} (due : List α) (done : α → Bool) :
    missing due done = [] ↔ ∀ a ∈ due, done a = true := by
  simp [missing, List.filter_eq_nil_iff]

/-! ## Who is bound -/

/-- Persons named in art. 3, as far as a fact besides their kind decides. -/
inductive Subject where
  /-- One of the banking and financial intermediaries of paragraph 2 that are named without a further condition: banks, Poste
      Italiane, institutions of electronic money and of payment, investment firms, managers, trust companies and others; also
      their branches here, and those of another Member State established here without a branch. -/
  | intermediary
  /-- Insurers, and insurance intermediaries under art. 109(2)(a), (b) and (d) of the insurance code. -/
  | insurance (lifeBranches : Bool)
  /-- Financial advisers of art. 18-bis and advisory firms of art. 18-ter of the consolidated law on finance. -/
  | financialAdviser
  /-- Provider of services for crypto-assets, authorized in Italy (or as said of the intermediaries). -/
  | cryptoProvider (onlyAdvice : Bool)
  /-- Other financial operators of paragraph 3: other trust companies, credit mediators, agents in financial activity, money
      changers. -/
  | otherFinancial
  /-- Accountants, labour consultants, others who give services in accounting and taxes, auditors. -/
  | accountingTaxOrAudit
  /-- Notaries and lawyers. `financialOrProperty`: they carry out an operation of a financial or property nature in the name or
      for the account of the client; `listedAssistance`: they assist in preparing or carrying out one of the listed operations. -/
  | notaryOrLawyer (financialOrProperty listedAssistance : Bool)
  | antiques (value : NatCents)
  /-- Trade in works of art, or mediation in it, also through galleries or auction houses; in free ports storage too. -/
  | art (value : NatCents)
  | gold
  /-- Estate agents; for a letting, the monthly rent. -/
  | estateAgent (monthlyRent : Option NatCents)
  /-- Transport of cash with guards, civil mediation, recovery of debts for others, gaming operators, providers of services to
      companies and trusts. -/
  | otherListed
  | notListed
  deriving DecidableEq, Repr

/-- Whether the decree binds the person for this business; `none` if the text does not decide.
    [DLGS:2007:231 art. 3] «Le disposizioni di cui al presente decreto si applicano alle categorie di soggetti individuati nel
    presente articolo, siano esse persone fisiche ovvero persone giuridiche.»
    [DLGS:2007:231 art. 3] «le imprese di assicurazione, che operano nei rami di cui all'articolo 2, comma 1, CAP»
    [DLGS:2007:231 art. 3] «ad eccezione del servizio di consulenza sulle cripto-attivita'»
    [DLGS:2007:231 art. 3] «i notai e gli avvocati quando, in nome o per conto dei propri clienti, compiono qualsiasi operazione
    di natura finanziaria o immobiliare e quando assistono i propri clienti nella predisposizione o nella realizzazione di
    operazioni riguardanti»
    [DLGS:2007:231 art. 3] «i soggetti che esercitano attivita' di commercio di cose antiche, i soggetti che esercitano il
    commercio di opere d'arte o che agiscono in qualita' di intermediari nel commercio delle medesime opere, anche quando tale
    attivita' e' effettuata da gallerie d'arte o case d'asta di cui all'articolo 115 TULPS qualora il valore dell'operazione,
    anche se frazionata o di operazioni collegate sia pari o superiore a 10.000 euro»
    [DLGS:2007:231 art. 3] «anche quando agiscono in qualita' di intermediari nella locazione di un bene immobile e, in tal caso,
    limitatamente alle sole operazioni per le quali il canone mensile e' pari o superiore a 10.000 euro»
    The values are those of the whole of split or linked operations.
    For antiques below 10 000 euros `none`: the condition on the value can be read with all the persons before it, or only with
    those who deal in works of art. -/
def Subject.bound : Subject → Option Bool
  | .intermediary | .financialAdviser | .otherFinancial | .accountingTaxOrAudit | .gold | .otherListed => some true
  | .insurance life => some life
  | .cryptoProvider onlyAdvice => some !onlyAdvice
  | .notaryOrLawyer operation assistance => some (operation || assistance)
  | .antiques v => if euros 10000 ≤ v then some true else none
  | .art v => some (decide (euros 10000 ≤ v))
  | .estateAgent none => some true
  | .estateAgent (some rent) => some (decide (euros 10000 ≤ rent))
  | .notListed => some false

/-- An estate agent is bound for a sale at any price, for a letting only from 10 000 euros a month. -/
theorem letting_threshold (rent : NatCents) :
    (Subject.estateAgent (some rent)).bound = some true ↔ euros 10000 ≤ rent := by
  simp [Subject.bound]

/-- Persons towards whom an intermediary has the duties of the decree though they are not its clients. -/
inductive Beyond where
  /-- Securitization of credits: debtors of the assigned credits, and subscribers of the securities. -/
  | assignedDebtor | subscriberOfSecurities
  /-- Collective investment undertakings in the form of a company with an external manager: who subscribes shares or takes part
      in another way, and who is financed by the undertaking. -/
  | participantInFund | financedByFund
  deriving DecidableEq, Repr

/-- Whether the duties hold towards them. `inCharge`: for a securitization, the intermediary is in charge of collection, cash and
    payment services and of the checks of conformity; for an undertaking, it is the external manager. The rule on external managers
    stands in the wording in force since 29 April 2026.
    [DLGS:2007:231 art. 3] «incaricati della riscossione dei crediti ceduti, dei servizi di cassa e di pagamento e delle verifiche di
    conformita' provvedono all'adempimento degli obblighi di cui al presente decreto anche nei confronti dei debitori ceduti alle
    societa' per la cartolarizzazione dei crediti nonche' dei sottoscrittori dei titoli emessi dalle medesime societa'»
    [DLGS:2007:231 art. 3] «provvedono all'adempimento degli obblighi di cui al presente decreto anche con riferimento ai
    sottoscrittori delle azioni e degli strumenti finanziari partecipativi», «e ai soggetti da questi finanziati» -/
def Beyond.covered (_ : Beyond) (inCharge : Bool) : Bool := inCharge

/-! ## Own risk assessment and procedures -/

/-- What the assessment of the own risk must have. -/
inductive AssessmentItem where
  /-- [DLGS:2007:231 art. 15] «procedure oggettive e coerenti rispetto ai criteri e alle metodologie di cui al comma 1» -/
  | objectiveProcedure
  /-- [DLGS:2007:231 art. 15] «tengono conto di fattori di rischio associati alla tipologia di clientela, all'area geografica di
      operativita', ai canali distributivi e ai prodotti e i servizi offerti» -/
  | clients | area | channels | products
  /-- [DLGS:2007:231 art. 15] «La valutazione di cui al comma 2 e' documentata, periodicamente aggiornata e messa a
      disposizione» -/
  | documented | updated | availableToAuthorities
  deriving DecidableEq, Repr

/-- Items missing from the assessment; none is due from a category that its authority has exempted.
    [DLGS:2007:231 art. 15] «le categorie di soggetti obbligati, rispettivamente vigilati, per i quali le disposizioni di cui al
    presente articolo non trovano applicazione» -/
def assessmentMissing (exempted : Bool) (done : AssessmentItem → Bool) : List AssessmentItem :=
  if exempted then [] else
    missing [.objectiveProcedure, .clients, .area, .channels, .products, .documented, .updated, .availableToAuthorities] done

/-- Duties on the internal organization. -/
inductive ControlItem where
  /-- Whether they are adequate to nature and size is an assessment.
      [DLGS:2007:231 art. 16] «adottano i presidi e attuano i controlli e le procedure, adeguati alla propria natura e
      dimensione, necessari a mitigare e gestire i rischi» -/
  | adequateControls
  /-- [DLGS:2007:231 art. 16] «idonee a rendere note al proprio personale gli obblighi cui sono tenuti» -/
  | staffInformed
  /-- [DLGS:2007:231 art. 16] «garantiscono lo svolgimento di programmi permanenti di formazione» -/
  | permanentTraining
  /-- [DLGS:2007:231 art. 16] «rispettano le prescrizioni e garanzie stabilite dal presente decreto e dalla normativa vigente
      in materia di protezione dei dati personali»
      [DLGS:2007:231 art. 3] «per i soli scopi e per le attivita' da esso previsti» -/
  | personalData
  /-- [DLGS:2007:231 art. 16-ter] «necessari a mitigare e gestire i rischi di mancata applicazione o evasione delle sanzioni
      finanziarie mirate» -/
  | targetedSanctions
  /-- Parent companies only.
      [DLGS:2007:231 art. 16] «la capogruppo adotta un approccio globale al rischio» -/
  | groupApproach
  /-- Providers of services for crypto-assets only, for transfers to or from a self-hosted address: to assess that risk and take
      one or more of four kinds of measure, the last of which is any measure that mitigates it.
      [DLGS:2007:231 art. 16-bis] «individuano e valutano il rischio di riciclaggio e di finanziamento del terrorismo associato
      ai trasferimenti di cripto-attivita' diretti a o provenienti da un indirizzo auto-ospitato»
      [DLGS:2007:231 art. 16-bis] «Tali misure comprendono una o piu' delle misure seguenti» -/
  | selfHostedAddresses
  deriving DecidableEq, Repr

def controlsMissing (parentOfGroup cryptoProvider : Bool) (done : ControlItem → Bool) : List ControlItem :=
  missing ([.adequateControls, .staffInformed, .permanentTraining, .personalData, .targetedSanctions] ++
    (if parentOfGroup then [.groupApproach] else []) ++ (if cryptoProvider then [.selfHostedAddresses] else [])) done

/-- Whether a rule of the procedure that shuts out a category of persons breaks paragraph 2-bis. All the features named are
    needed: a refusal decided case by case, or for another reason too, is not what the sentence forbids.
    [DLGS:2007:231 art. 16] «non escludano, in via preventiva e generalizzata, determinate categorie di soggetti dall'offerta di
    prodotti e servizi esclusivamente in ragione della loro potenziale elevata esposizione al rischio di riciclaggio o di
    finanziamento del terrorismo» -/
def categoryExclusionForbidden (preventiveAndGeneral onlyForPotentialHighRisk : Bool) : Bool :=
  preventiveAndGeneral && onlyForPotentialHighRisk

/-! ## When due diligence is required -/

/-- Whether several operations are one split operation. `unitary`: one operation in economic value, that reaches the limit,
    carried out in several, each below it.
    [DLGS:2007:231 art. 1] «un'operazione unitaria sotto il profilo del valore economico, di importo pari o superiore ai limiti
    stabiliti dal presente decreto, posta in essere attraverso piu' operazioni, singolarmente inferiori ai predetti limiti,
    effettuate in momenti diversi ed in un circoscritto periodo di tempo fissato in sette giorni, ferma restando la sussistenza
    dell'operazione frazionata quando ricorrano elementi per ritenerla tale» -/
def splitOperation (unitary : Finding) (withinSevenDays : Bool) (otherElements : Finding) : Finding :=
  match unitary with
  | .established => if withinSevenDays then .established else otherElements
  | .unassessed => if otherElements = .established then .established else .unassessed
  | .denied => .denied

/-- Spreading the parts over more than seven days does not decide by itself: other elements may still show the split. -/
theorem eight_days_do_not_decide (f : Finding) : splitOperation .established false f = f := rfl

inductive Occasion where
  /-- Start of a continuing relationship, or engagement for a professional service. -/
  | relationshipOrEngagement
  /-- Occasional operation ordered by the client that sends or moves means of payment. `split`: see `splitOperation`. -/
  | occasionalPayment (amounts : List NatCents) (split : Finding)
  /-- Occasional transfer as defined by the regulation (EU) 2023/1113: of funds (`ofFunds`) or of crypto-assets. -/
  | occasionalTransfer (ofFunds : Bool) (amounts : List NatCents) (split : Finding)
  /-- A bank, Poste Italiane, an institution of electronic money or of payment stands between, or is a party to, a transfer of
      cash or bearer securities between different persons. -/
  | cashThroughBank (total : NatCents)
  /-- Occasional operation in payment services or electronic money through agents. `art44Exempt`: through an agent or affiliate of
      art. 1(2)(nn), one of the payments that art. 44(3) takes out of his duties (`SuspiciousTransactions.agentDutiesApply`); never
      so through an agent in financial activity of art. 3(3)(c). -/
  | throughPaymentAgent (art44Exempt : Bool)
  /-- Withdrawal of cash through such agents, total of the day. -/
  | withdrawalThroughAgent (ofTheDay : NatCents)
  | gaming
  /-- Existing client whose risk has changed so that the check becomes opportune. -/
  | existingClientNewRisk
  /-- Existing client, when the duties of tax cooperation (directive 2011/16/EU) are carried out. -/
  | existingClientTaxCooperation
  | existingClientUnchanged
  deriving DecidableEq, Repr

/-- Whether the occasion by itself calls for due diligence.
    [DLGS:2007:231 art. 17] «in occasione dell'instaurazione di un rapporto continuativo o del conferimento dell'incarico per
    l'esecuzione di una prestazione professionale»
    [DLGS:2007:231 art. 17] «che comporti la trasmissione o la movimentazione di mezzi di pagamento di importo pari o superiore a
    15.000 euro, indipendentemente dal fatto che sia effettuata con una operazione unica o con piu' operazioni che appaiono
    collegate per realizzare un'operazione frazionata ovvero che consista in un trasferimento di fondi o di cripto-attivita'»,
    «superiore a mille euro»
    [DLGS:2007:231 art. 17] «di importo complessivamente pari o superiore a 15.000 euro»
    [DLGS:2007:231 art. 17] «per le operazioni occasionali di qualsiasi importo; nel servizio di prelievo di contante,
    l'osservanza di tali obblighi e' dovuta per le operazioni occasionali che superino l'importo complessivo di 250 euro al
    giorno»
    [DLGS:2007:231 art. 17] «rispetto ai quali l'adeguata verifica si renda opportuna in considerazione del mutato livello di
    rischio»
    `none` for transfers above 1 000 euros only together: the words on split operations stand with the limit of 15 000 euros, and
    whether they are meant for this limit too is not clear, though art. 1 defines a split operation by all the limits of the decree.
    A split transfer of funds that reaches 15 000 euros is in any case a movement of means of payment of that amount.
    `none` for gaming, where title IV (artt. 52 to 54, not modelled) adds
    its own rules. `none` for the payments of art. 44(3): art. 17 leaves that rule untouched, without saying whether the duty of
    the institution itself falls away with that of its agent.
    [DLGS:2007:231 art. 17] «restano ferme le disposizioni di cui all'articolo 44, comma 3» -/
def Occasion.requires : Occasion → Option Bool
  | .relationshipOrEngagement | .existingClientNewRisk | .existingClientTaxCooperation => some true
  | .occasionalPayment amounts split =>
      if amounts.any (euros 15000 ≤ ·) then some true
      else if amounts.sum < euros 15000 then some false
      else split.decide true false
  | .occasionalTransfer ofFunds amounts split =>
      if amounts.any (euros 1000 < ·) then some true
      else if amounts.sum ≤ euros 1000 ∨ split = .denied then some false
      else if ofFunds = true ∧ split = .established ∧ euros 15000 ≤ amounts.sum then some true
      else none
  | .cashThroughBank total => some (decide (euros 15000 ≤ total))
  | .withdrawalThroughAgent day => some (decide (euros 250 < day))
  | .throughPaymentAgent exempt => if exempt then none else some true
  | .gaming => none
  | .existingClientUnchanged => some false

/-- Whether due diligence is required. `onlyFilings`: the activity is only the drafting and sending of tax returns, or the
    administration of staff under art. 2(1) of L. 12/1979.
    [DLGS:2007:231 art. 17] «quando vi e' sospetto di riciclaggio o di finanziamento del terrorismo, indipendentemente da qualsiasi
    deroga, esenzione o soglia applicabile»
    [DLGS:2007:231 art. 17] «quando vi sono dubbi sulla veridicita' o sull'adeguatezza dei dati precedentemente ottenuti ai fini
    dell'identificazione»
    [DLGS:2007:231 art. 17] «Gli obblighi di adeguata verifica della clientela non si osservano in relazione allo svolgimento
    dell'attivita' di mera redazione e trasmissione ovvero di sola trasmissione delle dichiarazioni derivanti da obblighi fiscali
    e degli adempimenti in materia di amministrazione del personale»
    `none` for doubts on the data when only filings are made: the duty holds «in ogni caso», but only the letter on suspicion sets
    exemptions aside. -/
def required (o : Occasion) (suspicion doubtsOnData onlyFilings : Bool) : Option Bool :=
  if suspicion then some true
  else if onlyFilings then (if doubtsOnData then none else some false)
  else if doubtsOnData then some true
  else o.requires

/-- With a suspicion no limit and no exemption counts. -/
theorem suspicion_beats_everything (o : Occasion) (d f : Bool) : required o true d f = some true := rfl

/-- One payment: due diligence from exactly 15 000 euros; one transfer of funds: only above 1 000. -/
theorem occasional_limits (a : NatCents) (f : Finding) (funds : Bool) :
    (required (.occasionalPayment [a] f) false false false = some true ↔ euros 15000 ≤ a) ∧
    (required (.occasionalTransfer funds [a] f) false false false = some true ↔ euros 1000 < a) := by
  constructor
  · by_cases h : euros 15000 ≤ a
    · simp [required, Occasion.requires, h]
    · have : a < euros 15000 := Nat.lt_of_not_le h
      simp [required, Occasion.requires, h, this]
  · by_cases h : euros 1000 < a
    · simp [required, Occasion.requires, h]
    · have : a ≤ euros 1000 := Nat.le_of_not_lt h
      simp [required, Occasion.requires, this]

/-- Three payments of 5 000 euros that make one split operation call for it; the same payments without a link do not. -/
theorem split_example :
    required (.occasionalPayment [euros 5000, euros 5000, euros 5000] .established) false false false = some true ∧
    required (.occasionalPayment [euros 5000, euros 5000, euros 5000] .denied) false false false = some false := by decide

/-- Twenty linked transfers of 900 euros, each below its own limit, are one split movement of 18 000 euros. -/
theorem split_transfers_example :
    required (.occasionalTransfer true (List.replicate 20 (euros 900)) .established) false false false = some true := by decide

/-! ## What must be done, and when -/

inductive Service where
  | relationship
  | engagement
  | occasional
  deriving DecidableEq, Repr

inductive Risk where
  | low
  | ordinary
  | high
  deriving DecidableEq, Repr

inductive Measure where
  /-- [DLGS:2007:231 art. 18] «l'identificazione del cliente e la verifica della sua identita' sulla base di documenti, dati o
      informazioni ottenuti da una fonte affidabile e indipendente» -/
  | client
  /-- Who acts for the client, and the power to do so.
      [DLGS:2007:231 art. 18] «Le medesime misure si attuano nei confronti dell'esecutore, anche in relazione alla verifica
      dell'esistenza e dell'ampiezza del potere di rappresentanza» -/
  | executor
  /-- [DLGS:2007:231 art. 18] «l'identificazione del titolare effettivo e la verifica della sua identita' attraverso l'adozione
      di misure proporzionate al rischio» -/
  | beneficialOwner
  /-- [DLGS:2007:231 art. 18] «l'acquisizione e la valutazione di informazioni sullo scopo e sulla natura del rapporto
      continuativo o della prestazione professionale» -/
  | purpose
  /-- [DLGS:2007:231 art. 18] «il controllo costante del rapporto con il cliente, per tutta la sua durata» -/
  | monitoring
  deriving DecidableEq, Repr

/-- Measures due, when due diligence is required. For an occasional operation purpose and nature are asked only at high risk.
    [DLGS:2007:231 art. 18] «In presenza di un elevato rischio di riciclaggio e di finanziamento del terrorismo, i soggetti obbligati
    applicano la procedura di acquisizione e valutazione delle predette informazioni anche alle prestazioni o operazioni
    occasionali»
    Further data, on the economic situation of the client, may be asked according to the risk.
    [DLGS:2007:231 art. 18] «salva la possibilita' di acquisire, in funzione del rischio, ulteriori informazioni» -/
def measuresDue (s : Service) (r : Risk) (hasExecutor hasOwner : Bool) : List Measure :=
  [.client] ++ (if hasExecutor then [.executor] else []) ++ (if hasOwner then [.beneficialOwner] else []) ++
    (if s ≠ .occasional ∨ r = .high then [.purpose] else []) ++ (if s ≠ .occasional then [.monitoring] else [])

/-- The client is always identified, also at low risk. -/
theorem client_always (s : Service) (r : Risk) (e o : Bool) : Measure.client ∈ measuresDue s r e o := by
  simp [measuresDue]

/-- Higher risk never takes a measure away. -/
theorem high_risk_asks_no_less (s : Service) (r : Risk) (e o : Bool) (m : Measure) (h : m ∈ measuresDue s r e o) :
    m ∈ measuresDue s .high e o := by
  cases s <;> cases r <;> cases e <;> cases o <;> cases m <;> revert h <;> decide

/-- What purpose and constant control consist of. -/
inductive Content where
  /-- [DLGS:2007:231 art. 19] «verificando la compatibilita' dei dati e delle informazioni fornite dal cliente con le informazioni
      acquisite autonomamente dai soggetti obbligati» -/
  | compatibilityChecked
  /-- [DLGS:2007:231 art. 19] «l'analisi delle operazioni effettuate e delle attivita' svolte o individuate durante tutta la durata
      del rapporto, in modo da verificare che esse siano coerenti con la conoscenza che il soggetto obbligato ha del cliente e del suo
      profilo di rischio» -/
  | operationsAnalysed
  /-- [DLGS:2007:231 art. 18] «la verifica e l'aggiornamento dei dati e delle informazioni» -/
  | dataUpdated
  /-- [DLGS:2007:231 art. 18] «se necessaria in funzione del rischio, alla verifica della provenienza dei fondi e delle risorse» -/
  | originOfFunds
  deriving DecidableEq, Repr

/-- What is missing; `originNecessary`: the risk makes it necessary to check where the funds come from. -/
def contentMissing (s : Service) (r : Risk) (originNecessary : Bool) (done : Content → Bool) : List Content :=
  missing ((if s ≠ .occasional ∨ r = .high then [.compatibilityChecked] else []) ++
    (if s ≠ .occasional then [.operationsAnalysed, .dataUpdated] ++ (if originNecessary then [.originOfFunds] else []) else [])) done

/-- An account opened in order and never looked at again is a breach. -/
theorem unwatched_account_is_a_breach (r : Risk) (o : Bool) (done : Content → Bool) (h : done .operationsAnalysed = false) :
    contentMissing .relationship r o done ≠ [] := by
  unfold contentMissing
  rw [Ne, missing_nil_iff]
  intro k
  have := k .operationsAnalysed (by cases r <;> cases o <;> decide)
  simp [h] at this

/-- When the identity was checked, seen from the start of the relationship, the engagement or the operation. -/
inductive Checked where
  | before
  | after (day : Date)
  /-- Not yet, on this day. -/
  | notYet (today : Date)
  deriving DecidableEq, Repr

/-- Facts on which a later check rests. -/
structure Deferral where
  risk : Risk
  /-- Needed to allow the ordinary management of the activity. -/
  necessary : Bool
  /-- Identification data of client, executor and owner, and kind and amount of the operation, were taken at once. -/
  dataTaken : Bool
  /-- The check was completed as soon as possible. -/
  soonest : Finding
  deriving DecidableEq, Repr

/-- Last day of a check that was put off. -/
def lastDayOfCheck (start : Date) : Date := plainExpiry start (.days 30)

/-- Whether the check of the identity was in time; `none` if it depends on an assessment not yet made.
    [DLGS:2007:231 art. 18] «sono effettuate prima dell'instaurazione del rapporto continuativo o del conferimento dell'incarico
    per lo svolgimento di una prestazione professionale ovvero prima dell'esecuzione dell'operazione occasionale»
    [DLGS:2007:231 art. 18] «In presenza di un basso rischio di riciclaggio o di finanziamento del terrorismo, la verifica
    dell'identita' del cliente, dell'esecutore e del titolare effettivo puo' essere posticipata ad un momento successivo
    all'instaurazione del rapporto o al conferimento dell'incarico per lo svolgimento di una prestazione professionale, qualora
    cio' sia necessario a consentire l'ordinaria gestione dell'attivita' oggetto del rapporto»
    [DLGS:2007:231 art. 18] «completano le procedure di verifica dell'identita' dei medesimi al piu' presto e, comunque, entro
    trenta giorni dall'instaurazione del rapporto o dal conferimento dell'incarico»
    For an occasional operation nothing may be put off: the sentence names only relationships and engagements. After thirty days
    without a check see `mustAbstain` in `SuspiciousTransactions.lean`. -/
def checkInTime (s : Service) (start : Date) (c : Checked) (d : Deferral) : Option Bool :=
  let mayDefer := s ≠ .occasional ∧ d.risk = .low ∧ d.necessary = true ∧ d.dataTaken = true
  match c with
  | .before => some true
  | .after day | .notYet day =>
      if mayDefer ∧ day ≤ lastDayOfCheck start then d.soonest.decide true false else some false

/-- An occasional operation carried out before the check is always a breach. -/
theorem occasional_never_deferred (start day : Date) (d : Deferral) :
    checkInTime .occasional start (.after day) d = some false := by
  simp [checkInTime]

/-- Outside low risk nothing is put off. -/
theorem deferral_needs_low_risk (s : Service) (start day : Date) (d : Deferral) (h : d.risk ≠ .low) :
    checkInTime s start (.after day) d = some false := by
  simp [checkInTime, h]

theorem deferral_example :
    checkInTime .relationship ⟨2026, 9, 1⟩ (.after ⟨2026, 10, 1⟩) ⟨.low, true, true, .established⟩ = some true ∧
    checkInTime .relationship ⟨2026, 9, 1⟩ (.after ⟨2026, 10, 2⟩) ⟨.low, true, true, .established⟩ = some false ∧
    checkInTime .relationship ⟨2026, 9, 1⟩ (.after ⟨2026, 9, 2⟩) ⟨.ordinary, true, true, .established⟩ = some false := by decide

/-- Whether a professional may still leave the identity unchecked: while he examines the legal position of the client, or
    defends or represents him in or about proceedings, until the engagement is given. Identification itself is due.
    [DLGS:2007:231 art. 18] «Fermi gli obblighi di identificazione, i professionisti, limitatamente ai casi in cui esaminano la
    posizione giuridica del loro cliente o espletano compiti di difesa o di rappresentanza del cliente in un procedimento innanzi
    a un'autorita' giudiziaria o in relazione a tale procedimento»
    [DLGS:2007:231 art. 18] «sono esonerati dall'obbligo di verifica dell'identita' del cliente e del titolare effettivo fino al
    momento del conferimento dell'incarico» -/
def professionalMayWait (legalPositionOrDefence engagementGiven : Bool) : Bool := legalPositionOrDefence && !engagementGiven

/-! ## How the client is identified -/

/-- Ways to identify without the client being present. -/
inductive Remote where
  /-- Data from public deeds, authenticated private writings, or qualified certificates for a digital signature. -/
  | deedOrCertificate
  /-- Digital identity, Italian or notified in the Union. -/
  | digitalIdentity (atLeastSignificant : Bool)
  /-- Certificate for a qualified electronic signature, or a procedure that is secure and regulated, or authorized or recognized
      by the Agenzia per l'Italia digitale. -/
  | qualifiedSignatureOrRecognized
  /-- Declaration of an Italian embassy or consulate. -/
  | consular
  /-- Already identified by the same entity for another relationship or service still running. -/
  | alreadyIdentified (upToDateAndAdequate : Bool)
  /-- Transfer by the client to a payment account of the entity, after strong electronic identification. `cardOrDevice`: the
      relationship is on payment cards or similar devices, or on payment instruments on telecommunication, digital or computer
      devices; `canStartTransfer`: they can give the data needed for a credit transfer or direct debit from and to an account. -/
  | ownTransfer (strongIdentification cardOrDevice canStartTransfer : Bool)
  /-- Access to the data of the account that the client has with an entity that has already identified him in a Member State.
      `initiationOrInformation`: the relationship is on initiating payments or on information about accounts. -/
  | accountData (strongIdentification initiationOrInformation nameTaken : Bool)
  /-- A form set by the supervisory authorities. -/
  | setByAuthority
  /-- Any way not listed. -/
  | other
  deriving DecidableEq, Repr

/-- Whether the way stands in for the presence of the client.
    [DLGS:2007:231 art. 19] «L'obbligo di identificazione si considera assolto, anche senza la presenza fisica del cliente, nei
    seguenti casi»
    [DLGS:2007:231 art. 19] «per i clienti in possesso di un'identita' digitale, con livello di garanzia almeno significativo»
    [DLGS:2007:231 art. 19] «purche' le informazioni esistenti siano aggiornate e adeguate rispetto allo specifico profilo di
    rischio del cliente»
    [DLGS:2007:231 art. 19] «puo' essere utilizzata solo con riferimento a rapporti relativi a carte di pagamento e dispositivi
    analoghi, nonche' a strumenti di pagamento basati su dispositivi di telecomunicazione, digitali o informatici, con esclusione
    dei casi in cui tali carte, dispositivi o strumenti sono utilizzabili per generare l'informazione necessaria a effettuare
    direttamente un bonifico o un addebito diretto verso e da un conto di pagamento»
    [DLGS:2007:231 art. 19] «puo' essere utilizzata solo con riferimento a rapporti relativi a servizi di disposizione di ordini
    di pagamento e a servizi di informazione sui conti»
    [DLGS:2007:231 art. 19] «acquisisce in ogni caso il nome e il cognome del cliente»
    [DLGS:2007:231 art. 19] «attraverso idonee forme e modalita', individuate dalle Autorita' di vigilanza di settore» -/
def Remote.stands : Remote → Bool
  | .deedOrCertificate | .qualifiedSignatureOrRecognized | .consular | .setByAuthority => true
  | .digitalIdentity significant => significant
  | .alreadyIdentified upToDate => upToDate
  | .ownTransfer strong cardOrDevice canStart => strong && cardOrDevice && !canStart
  | .accountData strong service name => strong && service && name
  | .other => false

/-- Identification in the presence of the client or of who acts for him, or at a distance.
    [DLGS:2007:231 art. 19] «e' svolta in presenza del medesimo cliente ovvero dell'esecutore, anche attraverso dipendenti o
    collaboratori del soggetto obbligato e consiste nell'acquisizione dei dati identificativi forniti dal cliente, previa
    esibizione di un documento d'identita' in corso di validita' o altro documento di riconoscimento equipollente ai sensi della
    normativa vigente, del quale viene acquisita copia in formato cartaceo o elettronico» -/
inductive Identification where
  | inPresence (validDocument copyKept dataTaken : Bool)
  | atDistance (way : Remote)
  deriving DecidableEq, Repr

def Identification.complies : Identification → Bool
  | .inPresence document copy dataTaken => document && copy && dataTaken
  | .atDistance way => way.stands

/-- An account cannot be opened after a mere transfer from the client's bank: that way is for cards and like devices only. -/
theorem transfer_only_for_cards (strong canStart : Bool) :
    (Identification.atDistance (.ownTransfer strong false canStart)).complies = false := by
  cases strong <;> rfl

/-- Data that identify a natural person; `domicile` and `taxCode` where they apply.
    [DLGS:2007:231 art. 1] «il nome e il cognome, il luogo e la data di nascita, la residenza anagrafica e il domicilio, ove diverso
    dalla residenza anagrafica, e, ove assegnato, il codice fiscale o, nel caso di soggetti diversi da persona fisica, la
    denominazione, la sede legale e, ove assegnato, il codice fiscale» -/
inductive Datum where
  | name | birth | residence | domicile | taxCode | seat
  deriving DecidableEq, Repr

def dataDue (naturalPerson domicileDiffers taxCodeAssigned : Bool) : List Datum :=
  (if naturalPerson then [.name, .birth, .residence] ++ (if domicileDiffers then [.domicile] else []) else [.name, .seat]) ++
    (if taxCodeAssigned then [.taxCode] else [])

/-- Whether the documents and data taken at identification must be compared with other sources.
    [DLGS:2007:231 art. 19] «solo laddove, in relazione ad essi, sussistano dubbi, incertezze o incongruenze»
    For a client that is not a natural person, and for trustees, the structure of ownership and control is to be understood in any
    case. [DLGS:2007:231 art. 19] «idonee a comprendere la struttura di proprieta' e di controllo del cliente» -/
def comparisonDue (doubts : Bool) : Bool := doubts

def structureDue (naturalPerson trustee : Bool) : Bool := !naturalPerson || trustee

/-- Whether the data due on the beneficiary of an insurance benefit were taken; `atOnce`: as soon as he was named or designated.
    `designatedByClass`, by features or class: enough that the identity can be established when the benefit is paid.
    [DLGS:2007:231 art. 19] «non appena individuato o designato nonche' dell'effettivo percipiente della prestazione liquidata e dei
    rispettivi titolari effettivi»
    [DLGS:2007:231 art. 19] «nell'acquisizione del nome o della denominazione del soggetto specificamente individuato o designato
    quale beneficiario»
    [DLGS:2007:231 art. 19] «nei casi di beneficiario designato in base a particolari caratteristiche o classi, nell'acquisizione di
    informazioni sufficienti a consentire al soggetto obbligato di stabilirne l'identita' al momento del pagamento della
    prestazione» -/
def beneficiaryStepComplies (designatedByClass nameTaken enoughToIdentifyAtPayment atOnce : Bool) : Bool :=
  atOnce && if designatedByClass then enoughToIdentifyAtPayment else nameTaken

/-- Whether the benefit may be paid out, as far as due diligence goes: the actual recipient and the beneficial owners (of him and of
    the beneficiary) are to be known too. Reading adopted: at least the name, the first of the measures listed; the article lists
    measures for the beneficiary only. An exposed person: `EnhancedDueDiligence.exposedBeneficiaryComplies`.
    [DLGS:2007:231 art. 19] «dell'effettivo percipiente della prestazione liquidata e dei rispettivi titolari effettivi» -/
def payoutStepComplies (recipientNamed ownersExist ownersNamed : Bool) : Bool := recipientNamed && (!ownersExist || ownersNamed)

/-! ## The beneficial owner -/

/-- Whether the holding of a natural person in a company with share capital points to ownership; `direct` and `indirect` (through
    controlled companies, trust companies or a person interposed) in basis points of the capital.
    [DLGS:2007:231 art. 20] «costituisce indicazione di proprieta' diretta la titolarita' di una partecipazione superiore al 25 per
    cento del capitale del cliente, detenuta da una persona fisica»
    [DLGS:2007:231 art. 20] «costituisce indicazione di proprieta' indiretta la titolarita' di una percentuale di partecipazioni
    superiore al 25 per cento del capitale del cliente, posseduto per il tramite di societa' controllate, societa' fiduciarie o
    per interposta persona»
    `none` when only the two together are above 25 per cent: neither letter is met, but paragraph 1 asks for «la proprieta' diretta o
    indiretta» as a whole, the letters give an indication and are not said to be the only ones, and nothing says whether the two are
    added. Such a client cannot be passed as having no owner without a look at the whole. -/
def ownershipIndicated (direct indirect : BasisPoints) : Option Bool :=
  if 2500 < direct ∨ 2500 < indirect then some true
  else if 2500 < direct + indirect then none
  else some false

/-- Exactly a quarter is not enough. -/
theorem quarter_is_not_enough : ownershipIndicated 2500 0 = some false ∧ ownershipIndicated 2501 0 = some true := by decide

/-- At most three persons can each hold more than 25 per cent directly: four shares are never all above the limit. -/
theorem at_most_three_owners (shares : List BasisPoints) (h : shares.sum ≤ 10000) :
    (shares.filter fun s => decide (2500 < s)).length ≤ 3 := by
  have key : ∀ l : List Nat, 2501 * (l.filter fun s => decide (2500 < s)).length ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
        by_cases ha : 2500 < a
        · simp only [List.filter_cons, ha, decide_true, ite_true, List.length_cons, List.sum_cons]; omega
        · simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, ite_false, List.sum_cons]; omega
  have := key shares
  dsimp only [BasisPoints] at *
  omega

inductive Entity where
  /-- Private legal person under D.P.R. 361/2000. -/
  | privateLegalPerson
  /-- Company or other client that is not a natural person. -/
  | otherEntity
  deriving DecidableEq, Repr

/-- By which rule the beneficial owner is found. -/
inductive OwnerRule where
  | ownership
  | control
  /-- Founders alive, beneficiaries named or easily found, and holders of representation, direction and administration: all. -/
  | foundersBeneficiariesAndOfficers
  | officers
  deriving DecidableEq, Repr

/-- The rule that applies; the officers come last, only when the others name nobody unequivocally.
    [DLGS:2007:231 art. 20] «Nelle ipotesi in cui l'esame dell'assetto proprietario non consenta di individuare in maniera univoca la
    persona fisica o le persone fisiche cui e' attribuibile la proprieta' diretta o indiretta dell'ente, il titolare effettivo
    coincide con la persona fisica o le persone fisiche cui, in ultima istanza, e' attribuibile il controllo del medesimo»
    [DLGS:2007:231 art. 20] «del controllo della maggioranza dei voti esercitabili in assemblea ordinaria; b) del controllo di voti
    sufficienti per esercitare un'influenza dominante in assemblea ordinaria; c) dell'esistenza di particolari vincoli
    contrattuali che consentano di esercitare un'influenza dominante»
    [DLGS:2007:231 art. 20] «sono cumulativamente individuati, come titolari effettivi: a) i fondatori, ove in vita; b) i
    beneficiari, quando individuati o facilmente individuabili; c) i titolari di poteri di rappresentanza legale, direzione e
    amministrazione»
    [DLGS:2007:231 art. 20] «Qualora l'applicazione dei criteri di cui ai precedenti commi non consenta di individuare univocamente
    uno o piu' titolari effettivi, il titolare effettivo coincide con la persona fisica o le persone fisiche titolari,
    conformemente ai rispettivi assetti organizzativi o statutari, di poteri di rappresentanza legale, amministrazione o direzione
    della societa' o del cliente comunque diverso dalla persona fisica» -/
def ownerRule (e : Entity) (ownersClear controllersClear foundationPersonsClear : Bool) : OwnerRule :=
  match e with
  | .privateLegalPerson => if foundationPersonsClear then .foundersBeneficiariesAndOfficers else .officers
  | .otherEntity => if ownersClear then .ownership else if controllersClear then .control else .officers

/-- A procedure that writes down the director of a company whose owner or controller is clear applies the wrong rule. -/
theorem officers_only_last (o c f : Bool) (h : ownerRule .otherEntity o c f = .officers) : o = false ∧ c = false := by
  cases o <;> cases c <;> simp_all [ownerRule]

/-- Whether the records on the owner are enough.
    [DLGS:2007:231 art. 20] «I soggetti obbligati conservano traccia delle verifiche effettuate ai fini dell'individuazione del
    titolare effettivo nonche', con specifico riferimento al titolare effettivo individuato ai sensi del comma 5, delle ragioni che
    non hanno consentito di individuare il titolare effettivo ai sensi dei commi 1, 2, 3 e 4 del presente articolo» -/
def ownerRecordComplies (rule : OwnerRule) (traceKept reasonsKept : Bool) : Bool :=
  traceKept && (rule != .officers || reasonsKept)

end ItalianLaw.Business.CustomerDueDiligence
