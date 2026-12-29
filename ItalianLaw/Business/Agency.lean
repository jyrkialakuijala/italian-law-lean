import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Mandate, agency, mediation and franchising

Which clauses of these agreements stand, how they end, who owes what. Text: Civil Code, artt. 1703–1765, and
L. 6 May 2004, n. 129 (franchising).

COVERS RD:1942:262 1703-1765
COVERS L:2004:129 1-9
LEFT OUT RD:1942:262 1703-1707: notion of mandate and its effects towards third persons and creditors; nothing on whether a clause stands
LEFT OUT RD:1942:262 1710, 1714, 1717-1721: diligence, interest, substitutes, custody, means, expenses; duties of performance between the parties (art. 1719 yields to a contrary pact)
LEFT OUT RD:1942:262 1728: what the mandatary or his heirs must still do after a death or incapacity; duties of performance
LEFT OUT RD:1942:262 1731, 1732, 1737, 1739, 1741: notions of commission and forwarding, credit given to buyers, instructions, the forwarder as carrier
LEFT OUT RD:1942:262 1744, 1745, 1747, 1752: powers of the agent to collect and represent, duty to say that he is prevented; nothing on validity, amounts or time
LEFT OUT RD:1942:262 1751-bis: the agent's pact of non-competition is in Business/NonCompetition
LEFT OUT RD:1942:262 1753: insurance agents; the chapter applies to them unless usages or the nature of insurance say otherwise, which the text does not list
LEFT OUT RD:1942:262 1759, 1760, 1761, 1763, 1764: duties, powers and fines of the mediator; they are in Civil/Brokerage
LEFT OUT RD:1942:262 1765: keeps special laws in force without naming them; L. 39/1989 is in Civil/Brokerage
LEFT OUT L:2004:129 2, 6: scope, and duties of good faith and information before the contract, whose breach is given no consequence there
LEFT OUT L:2004:129 9: agreements older than the act, which had one year to adapt
-/

namespace ItalianLaw.Business.Agency

open ItalianLaw.Core

/-! ## Mandate: what it covers -/

structure Act where
  /-- One of the acts for which the mandate was given. -/
  conferred : Bool
  /-- Needed to carry out such an act. -/
  necessary : Bool
  beyondOrdinary : Bool
  expresslyNamed : Bool
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1708] «Il mandato comprende non solo gli atti per i quali e' stato conferito, ma anche
    quelli che sono necessari al loro compimento. Il mandato generale non comprende gli atti che eccedono
    l'ordinaria amministrazione, se non sono indicati espressamente.» -/
def covered (generalMandate : Bool) (a : Act) : Bool :=
  (a.conferred || a.necessary) && !(generalMandate && a.beyondOrdinary && !a.expresslyNamed)

/-- How an act departs from the mandate. -/
inductive Departure where
  | none
  /-- From instructions; the finding is whether unknown circumstances made approval reasonable to expect. -/
  | instructions (approvalToBeExpected : Finding)
  | limits
  deriving DecidableEq, Repr

/-- Whether the act stays at the expense of the mandatary. `ratified`, or approved by a late answer to the
    report. [RD:1942:262 art. 1711] «L'atto che esorbita dal mandato resta a carico del mandatario, se il
    mandante non lo ratifica. Il mandatario puo' discostarsi dalle istruzioni ricevute qualora circostanze
    ignote al mandante, e tali che non possano essergli comunicate in tempo, facciano ragionevolmente
    ritenere che lo stesso mandante avrebbe dato la sua approvazione.»
    [RD:1942:262 art. 1712] «Il ritardo del mandante a rispondere dopo aver ricevuto tale comunicazione, per un
    tempo superiore a quello richiesto dalla natura dell'affare o dagli usi, importa approvazione, anche se il
    mandatario si e' discostato dalle istruzioni o ha ecceduto i limiti del mandato.»
    `none` for instructions disregarded without excuse: the text does not say whether this is an act
    beyond the mandate. -/
def onMandatary (d : Departure) (ratified lateAnswer : Bool) : Option Bool :=
  if ratified || lateAnswer then some false else
  match d with
  | .none => some false
  | .limits => some true
  | .instructions .established => some false
  | .instructions _ => none

/-- Silence is approval: after a late answer nothing stays with the mandatary, whatever he did. -/
theorem silence_approves (d : Departure) (r : Bool) : onMandatary d r true = some false := by
  simp [onMandatary]

/-- Whether a release in advance from rendering accounts has effect. [RD:1942:262 art. 1713] «La dispensa
    preventiva dall'obbligo di rendiconto non ha effetto nei casi in cui il mandatario deve rispondere per
    dolo o per colpa grave.» -/
def accountWaiverStands (fault : Fault) : Bool := !fault.atLeastGross

/-- Whether a mandate to several persons who must act together takes effect.
    [RD:1942:262 art. 1716] «Salvo patto contrario, il mandato conferito a piu' persone designate a operare
    congiuntamente non ha effetto, se non e' accettato da tutte.» -/
def jointMandateEffective (contraryPact acceptedByAll : Bool) : Bool := contraryPact || acceptedByAll

/-- Whether the mandatary who acted in his own name answers for the persons he dealt with.
    [RD:1942:262 art. 1715] «In mancanza di patto contrario, il mandatario che agisce in proprio nome non
    risponde verso il mandante dell'adempimento delle obbligazioni assunte dalle persone con le quali ha
    contrattato, tranne il caso che l'insolvenza di queste gli fosse o dovesse essergli nota all'atto della
    conclusione del contratto.»
    A usage is enough only for the commission agent.
    [RD:1942:262 art. 1736] «Il commissionario che, in virtu' di patto o di uso, e' tenuto allo «star del
    credere» risponde nei confronti del committente per l'esecuzione dell'affare.» -/
def answersForThirdParty (pactOrUsage insolvencyKnown : Bool) : Bool := pactOrUsage || insolvencyKnown

/-! ## Who fixes the fee -/

/-- Which law governs a mediator; the caller must say it. [RD:1942:262 art. 1765] «Sono salve le disposizioni delle leggi
    speciali.» Most mediators are under L. 39/1989, others under laws of their own: see `Civil/Brokerage.lean`. -/
inductive MediationLaw where
  /-- Only the Civil Code, or the question is only what the Code says. -/
  | codeAlone
  /-- A special law: nothing is answered here. -/
  | specialLaw
  deriving DecidableEq, Repr

inductive Contract where
  | mandate | commission | delCredere | forwarding
  | mediation (law : MediationLaw)
  deriving DecidableEq, Repr

inductive Source where
  | parties
  /-- Professional tariffs. -/
  | tariffs
  | usages
  | court
  deriving DecidableEq, Repr

/-- The sources of the amount, in the order in which they apply. For a mandate they matter only if it is for a fee,
    which is presumed: [RD:1942:262 art. 1709] «Il mandato si presume oneroso.»
    [RD:1942:262 art. 1709] «La misura del compenso, se non e' stabilita dalle parti, e' determinata in base alle
    tariffe professionali o agli usi; in mancanza e' determinata dal giudice.» Tariffs and usages have no
    order there; they are listed in the order of the words.
    [RD:1942:262 art. 1733] «se non e' stabilita dalle parti, si determina secondo gli usi del luogo in cui e'
    compiuto l'affare. In mancanza di usi provvede il giudice secondo equita'.»
    [RD:1942:262 art. 1736] «in mancanza di patto, si determina secondo gli usi del luogo in cui e' compiuto
    l'affare. In mancanza di usi, provvede il giudice secondo equita'.»
    [RD:1942:262 art. 1740] «si determina, in mancanza di convenzione, secondo le tariffe professionali o, in
    mancanza, secondo gli usi del luogo in cui avviene la spedizione». Expenses are paid on the documents, «a meno
    che il rimborso e i compensi siano stati preventivamente convenuti in una somma globale unitaria».
    [RD:1942:262 art. 1755] «in mancanza di patto, di tariffe professionali o di usi, sono determinate dal
    giudice secondo equita'». For a mediator under a special law the list is empty: art. 6 of L. 39/1989 has other
    sources; see `Civil.Brokerage.feeBy`. -/
def Contract.feeSources : Contract → List Source
  | .mandate | .mediation .codeAlone => [.parties, .tariffs, .usages, .court]
  | .commission | .delCredere => [.parties, .usages, .court]
  | .forwarding => [.parties, .tariffs, .usages]
  | .mediation .specialLaw => []

/-- The source that decides, given which of them say something. The court, where it is a source, always can. `none`:
    forwarding with no source that says something, and mediation under a special law. -/
def feeFrom (c : Contract) (says : Source → Bool) : Option Source :=
  c.feeSources.find? fun s => s == .court || says s

/-- An agreed fee is never replaced by tariffs, usages or the court. -/
theorem agreed_fee_wins (c : Contract) (says : Source → Bool) (hc : c ≠ .mediation .specialLaw)
    (h : says .parties = true) : feeFrom c says = some .parties := by
  rcases c with _ | _ | _ | _ | (_ | _) <;> simp_all [feeFrom, Contract.feeSources]

/-- An agreement silent on the fee still has one, except in forwarding, whose article names no last resort; for a
    mediator under a special law the answer is not here. -/
theorem fee_always_found_iff (c : Contract) :
    (feeFrom c fun _ => false).isSome = true ↔ c ≠ .forwarding ∧ c ≠ .mediation .specialLaw := by
  rcases c with _ | _ | _ | _ | (_ | _) <;> decide

/-! ## The end of the mandate -/

/-- How a mandate was given, as far as its revocation goes. -/
structure Mandate where
  /-- Given also in the interest of the mandatary or of third persons, and not agreed to be revocable. -/
  inOthersInterest : Bool
  /-- Given by several persons in one act for an affair of common interest. -/
  collective : Bool
  irrevocable : Bool
  forFee : Bool
  /-- For a fixed time or for a given affair. -/
  forTermOrAffair : Bool
  deriving DecidableEq, Repr

/-- Whether a revocation ends the mandate. [RD:1942:262 art. 1723] «Il mandato conferito anche nell'interesse del
    mandatario o di terzi non si estingue per revoca da parte del mandante, salvo che sia diversamente stabilito
    o ricorra una giusta causa di revoca»
    [RD:1942:262 art. 1726] «la revoca non ha effetto qualora non sia fatta da tutti i mandanti, salvo che ricorra
    una giusta causa» -/
def revocationEnds (m : Mandate) (byAllPrincipals : Bool) (cause : Finding) : Option Bool :=
  if m.inOthersInterest || (m.collective && !byAllPrincipals) then cause.decide true false else some true

/-- Whether the principal who revokes owes damages; `unexpired` says that the term or the affair is not yet
    over. [RD:1942:262 art. 1723] «Il mandante puo' revocare il mandato; ma, se era stata pattuita
    l'irrevocabilita', risponde dei danni, salvo che ricorra una giusta causa.»
    [RD:1942:262 art. 1725] «La revoca del mandato oneroso, conferito per un tempo determinato o per un determinato
    affare, obbliga il mandante a risarcire i danni, se e' fatta prima della scadenza del termine o del
    compimento dell'affare, salvo che ricorra una giusta causa. Se il mandato e' a tempo indeterminato, la revoca
    obbliga il mandante al risarcimento, qualora non sia dato un congruo preavviso, salvo che ricorra una giusta
    causa.» What notice is adequate the text does not say. -/
def revocationDamages (m : Mandate) (unexpired adequateNotice : Bool) (cause : Finding) : Option Bool :=
  if m.irrevocable || (m.forFee && (if m.forTermOrAffair then unexpired else !adequateNotice)) then
    cause.decide false true
  else some false

/-- Just cause always ends the mandate, and at no cost. -/
theorem just_cause_frees (m : Mandate) (a u n : Bool) :
    revocationEnds m a .established = some true ∧ revocationDamages m u n .established = some false := by
  constructor
  · simp [revocationEnds, Finding.decide]
  · simp [revocationDamages, Finding.decide]

/-- A clause of irrevocability alone does not keep the mandate alive: it only costs damages. What keeps it
    alive is the interest of the mandatary or of a third person. -/
theorem irrevocable_ends_with_damages (m : Mandate) (u n : Bool) (hi : m.irrevocable = true)
    (ho : m.inOthersInterest = false) :
    revocationEnds m true .denied = some true ∧ revocationDamages m u n .denied = some true := by
  simp [revocationEnds, revocationDamages, hi, ho, Finding.decide]

/-- Whether the mandatary who gives up the mandate owes damages. [RD:1942:262 art. 1727] «Il mandatario che
    rinunzia senza giusta causa al mandato deve risarcire i danni al mandante. Se il mandato e' a tempo
    indeterminato, il mandatario che rinunzia senza giusta causa e' tenuto al risarcimento, qualora non abbia
    dato un congruo preavviso.» In every case the manner and time of the renunciation count, «salvo il caso
    d'impedimento grave da parte del mandatario»; the consequence of that is not stated. -/
def renunciationDamages (indefinite adequateNotice : Bool) (cause : Finding) : Option Bool :=
  if indefinite && adequateNotice then some false else cause.decide false true

inductive Side where
  | principal | mandatary
  deriving DecidableEq, Repr

/-- Whether death or supervening incapacity of one side ends the mandate.
    [RD:1942:262 art. 1722] «per la morte, l'interdizione o l'inabilitazione del mandante o del mandatario» and «il
    mandato che ha per oggetto il compimento di atti relativi all'esercizio di un'impresa non si estingue, se
    l'esercizio dell'impresa e' continuato, salvo il diritto di recesso delle parti o degli eredi»
    [RD:1942:262 art. 1723] «non si estingue per la morte o per la sopravvenuta incapacita' del mandante» -/
def deathEnds (who : Side) (businessGoesOn inOthersInterest : Bool) : Bool :=
  !businessGoesOn && !(inOthersInterest && who == .principal)

/-- The interest of others protects only against the death of the principal. -/
theorem death_of_mandatary (b : Bool) : deathEnds .mandatary false b = true := by cases b <;> rfl

/-- Whether an event that concerns one of several joint mandataries ends the whole mandate.
    [RD:1942:262 art. 1730] «Salvo patto contrario, il mandato conferito a piu' persone designate a operare
    congiuntamente si estingue anche se la causa di estinzione concerne uno solo dei mandatari.» -/
def oneJointMandataryEndsAll (contraryPact : Bool) : Bool := !contraryPact

/-- Whether an act done after the end binds the principal. [RD:1942:262 art. 1729] «Gli atti che il mandatario ha
    compiuti prima di conoscere l'estinzione del mandato sono validi nei confronti del mandante o dei suoi
    eredi.» [RD:1942:262 art. 1724] A new mandatary, or the principal acting himself, revokes the mandate, but
    «dal giorno in cui sono stati comunicati al mandatario». For later acts the text says nothing. -/
def lateActValid (knewOfTheEnd : Bool) : Option Bool := if knewOfTheEnd then none else some true

/-- Whether an order to a commission agent or a forwarder can still be revoked; he is then paid for what he did.
    [RD:1942:262 art. 1734] «Il committente puo' revocare l'ordine di concludere l'affare fino a che il
    commissionario non l'abbia concluso.»
    [RD:1942:262 art. 1738] «Finche' lo spedizioniere non abbia concluso il contratto di trasporto col vettore, il
    mittente puo' revocare l'ordine di spedizione» -/
def orderRevocable (concluded : Bool) : Bool := !concluded

/-- Whether a commission agent may deal with himself, for goods with a current price.
    [RD:1942:262 art. 1735] «se il committente non ha diversamente disposto, il commissionario puo' fornire al
    prezzo suddetto le cose che deve comprare, o puo' acquistare per se' le cose che deve vendere, salvo, in
    ogni caso, il suo diritto alla provvigione» -/
def maySelfDeal (currentPrice forbiddenByPrincipal : Bool) : Bool := currentPrice && !forbiddenByPrincipal

/-- Whether the price at which he does so respects the current one, when the principal has fixed a price.
    [RD:1942:262 art. 1735] «il commissionario che acquista per se' non puo' praticare un prezzo inferiore a quello
    corrente nel giorno in cui compie l'operazione, se questo e' superiore al prezzo fissato dal committente; e
    il commissionario che fornisce le cose che deve comprare non puo' praticare un prezzo superiore a quello
    corrente, se questo e' inferiore al prezzo fissato dal committente» -/
def selfDealingPriceOk (agentBuys : Bool) (fixed current price : NatCents) : Prop :=
  if agentBuys then fixed < current → current ≤ price else current < fixed → price ≤ current

instance (b : Bool) (f c p : NatCents) : Decidable (selfDealingPriceOk b f c p) := by
  unfold selfDealingPriceOk; infer_instance

/-! ## Agency: form, exclusivity, guarantees -/

/-- Clauses that the chapter strikes out by name. -/
inductive Clause where
  /-- Waiver of the signed document with the content of the agreement. -/
  | noSignedDocument
  /-- Release of the agent from loyalty, instructions, information on the market. -/
  | releaseOfAgent
  /-- Release of the principal from loyalty, information, statements of account and their time. -/
  | releaseOfPrincipal
  /-- General liability of the agent for customers who do not perform, also in part. -/
  | generalGuarantee
  /-- Return of commissions beyond the case of the article. -/
  | widerReturnOfCommission
  /-- Less than the indemnity on termination. -/
  | lessIndemnity
  | other
  deriving DecidableEq, Repr

/-- Whether the text strikes out the clause. The agreement itself needs writing only as evidence; that an oral one is
    void is not said: [RD:1942:262 art. 1742] «Il contratto deve essere provato per iscritto. Ciascuna parte ha diritto di ottenere dall'altra un documento dalla stessa
    sottoscritto che riproduca il contenuto del contratto e delle clausole aggiuntive. Tale diritto e'
    irrinunciabile.»
    [RD:1942:262 art. 1746] «E' nullo ogni patto contrario.» and «E' vietato il patto che ponga a carico
    dell'agente una responsabilita', anche solo parziale, per l'inadempimento del terzo.» The agent has the duties
    of a commission agent «ad eccezione di quelli di cui all'articolo 1736».
    [RD:1942:262 art. 1748] «E' nullo ogni patto piu' sfavorevole all'agente.» Reading adopted: this follows the
    rule on the return of commissions and is applied to it; it could also be read of the whole article, but other
    rules there yield «salvo che sia diversamente pattuito».
    [RD:1942:262 art. 1749] «E' nullo ogni patto contrario alle disposizioni del presente articolo.»
    [RD:1942:262 art. 1751] «Le disposizioni di cui al presente articolo sono inderogabili a svantaggio
    dell'agente.» -/
def Clause.struckOut : Clause → Bool
  | .other => false
  | _ => true

/-- A guarantee that the agent gives for one deal. Amounts in cents. -/
structure Guarantee where
  /-- Agreed each time, for single deals identified one by one. -/
  individuallyDetermined : Bool
  /-- Of particular nature and amount. -/
  particularDeal : Bool
  amount : NatCents
  commissionOnDeal : NatCents
  separateFee : Bool
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1746] «E' pero' consentito eccezionalmente alle parti di concordare di volta in volta la
    concessione di una apposita garanzia da parte dell'agente, purche' cio' avvenga con riferimento a singoli
    affari, di particolare natura ed importo, individualmente determinati; l'obbligo di garanzia assunto
    dall'agente non sia di ammontare piu' elevato della provvigione che per quell'affare l'agente medesimo avrebbe
    diritto a percepire; sia previsto per l'agente un apposito corrispettivo» -/
def Guarantee.allowed (g : Guarantee) : Prop :=
  g.individuallyDetermined = true ∧ g.particularDeal = true ∧ g.amount ≤ g.commissionOnDeal ∧ g.separateFee = true

instance (g : Guarantee) : Decidable g.allowed := by unfold Guarantee.allowed; infer_instance

/-- The two duties of exclusivity, which hold without any agreement. Whether the parties may agree otherwise the
    article does not say. [RD:1942:262 art. 1743] «Il preponente non puo' valersi contemporaneamente di piu' agenti
    nella stessa zona e per lo stesso ramo di attivita', ne' l'agente puo' assumere l'incarico di trattare nella
    stessa zona e per lo stesso ramo gli affari di piu' imprese in concorrenza tra loro.» -/
def exclusivityKept (sameZone sameBranch otherAgent otherCompetingFirm : Bool) : Bool :=
  !(sameZone && sameBranch && (otherAgent || otherCompetingFirm))

/-! ## Agency: commission -/

/-- Whether commission is due on a deal made during the contract. [RD:1942:262 art. 1748] «quando l'operazione e'
    stata conclusa per effetto del suo intervento», and for deals of the principal with customers whom the agent
    had acquired, or of his zone or group of customers, «salvo che sia diversamente pattuito». Not modelled: if principal
    and customer agree not to perform, the agent has for that part «una provvigione ridotta nella misura determinata dagli
    usi o, in mancanza, dal giudice secondo equita'». -/
def commissionDuring (byHisWork hisCustomerOrZone excludedByPact : Bool) : Bool :=
  byHisWork || (hisCustomerOrZone && !excludedByPact)

/-- Whether commission is due on a deal made after the end of the contract. [RD:1942:262 art. 1748] «se la proposta
    e' pervenuta al preponente o all'agente in data antecedente o gli affari sono conclusi entro un termine
    ragionevole dalla data di scioglimento del contratto e la conclusione e' da ricondurre prevalentemente
    all'attivita' da lui svolta». The next agent gets none, «salvo che da specifiche circostanze risulti equo
    ripartire la provvigione tra gli agenti intervenuti». Reading adopted: that the deal must be mainly his work is asked
    only in the second case, since the words «la conclusione» take up «gli affari sono conclusi»; they could also be read
    of both cases. -/
def commissionAfterEnd (offerCameBefore : Bool) (reasonableTimeAndMainlyHis : Finding) : Option Bool :=
  if offerCameBefore then some true else reasonableTimeAndMainlyHis.decide true false

/-- Day from which commission is due. `principalPerforms` and `customerPerforms` are the days on which each has
    performed or should have; `agreed` the day fixed by a pact.
    [RD:1942:262 art. 1748] «Salvo che sia diversamente pattuito, la provvigione spetta all'agente dal momento e
    nella misura in cui il preponente ha eseguito o avrebbe dovuto eseguire la prestazione»; «al piu' tardi,
    inderogabilmente dal momento e nella misura in cui il terzo ha eseguito o avrebbe dovuto eseguire la
    prestazione» -/
def commissionDay (principalPerforms customerPerforms : Date) (agreed : Option Date) : Date :=
  Date.min (agreed.getD principalPerforms) customerPerforms

/-- No clause can put commission off beyond the performance of the customer. -/
theorem commission_not_later (p c : Date) (agreed : Option Date) : commissionDay p c agreed ≤ c :=
  Date.min_le_right _ _

/-- Whether commissions received go back. A clause that asks for more is void (`Clause.widerReturnOfCommission`).
    [RD:1942:262 art. 1748] «L'agente e' tenuto a restituire le provvigioni riscosse solo nella ipotesi e nella
    misura in cui sia certo che il contratto tra il terzo e il preponente non avra' esecuzione per cause non
    imputabili al preponente.» -/
def commissionGoesBack (certainNonPerformance principalAnswers : Bool) : Bool :=
  certainNonPerformance && !principalAnswers

/-- Last day for the statement and for the payment of commissions accrued in the given month.
    [RD:1942:262 art. 1749] «al piu' tardi l'ultimo giorno del mese successivo al trimestre nel corso del quale esse
    sono maturate», «Entro il medesimo termine le provvigioni liquidate devono essere effettivamente pagate
    all'agente.» Reading adopted: quarters of the calendar year; the text does not say from when they run. -/
def statementBy (year : Int) (month : Nat) : Date :=
  let next := ((month - 1) / 3 + 1) * 3 + 1
  if next ≤ 12 then ⟨year, next, daysInMonth year next⟩ else ⟨year + 1, 1, 31⟩

theorem statement_examples :
    statementBy 2026 1 = ⟨2026, 4, 30⟩ ∧ statementBy 2026 6 = ⟨2026, 7, 31⟩ ∧ statementBy 2026 12 = ⟨2027, 1, 31⟩ := by
  decide

/-! ## Agency: term, notice, indemnity -/

/-- Whether the contract is for an indefinite time. [RD:1942:262 art. 1750] «Il contratto di agenzia a tempo
    determinato che continui ad essere eseguito dalle parti successivamente alla scadenza del termine si
    trasforma in contratto a tempo indeterminato.» -/
def isIndefinite (hasTerm performedAfterTerm : Bool) : Bool := !hasTerm || performedAfterTerm

/-- Least notice in months in the given year of the contract (1 = the first).
    [RD:1942:262 art. 1750] «Il termine di preavviso non puo' comunque essere inferiore ad un mese per il primo anno
    di durata del contratto, a due mesi per il secondo anno iniziato, a tre mesi per il terzo anno iniziato, a
    quattro mesi per il quarto anno, a cinque mesi per il quinto anno e a sei mesi per il sesto anno e per tutti
    gli anni successivi.» -/
def leastNotice (year : Nat) : Nat := min 6 (max 1 year)

/-- Whether the agreed terms of notice of a contract for an indefinite time, in months, respect the article. What replaces a term that does not is not
    said. [RD:1942:262 art. 1750] «Le parti possono concordare termini di preavviso di maggiore durata, ma il
    preponente non puo' osservare un termine inferiore a quello posto a carico dell'agente.» -/
def noticeClauseLawful (year byPrincipal byAgent : Nat) : Prop :=
  leastNotice year ≤ byAgent ∧ byAgent ≤ byPrincipal

instance (y p a : Nat) : Decidable (noticeClauseLawful y p a) := by unfold noticeClauseLawful; infer_instance

/-- A clause with one fixed term of notice for both sides is safe for the whole life of the contract exactly from
    six months on. -/
theorem fixed_notice_always_lawful_iff (n : Nat) : (∀ year, noticeClauseLawful year n n) ↔ 6 ≤ n := by
  constructor
  · intro h; have := (h 6).1; simpa [leastNotice] using this
  · intro h year; unfold noticeClauseLawful leastNotice; omega

/-- Last day of the notice. [RD:1942:262 art. 1750] «Salvo diverso accordo tra le parti, la scadenza del termine di
    preavviso deve coincidere con l'ultimo giorno del mese di calendario.» Reading adopted: a notice that would end
    during a month is lengthened to its end, since it may not be shorter. -/
def noticeEnds (notified : Date) (months : Nat) (otherwiseAgreed : Bool) : Date :=
  let d := notified.addMonths months
  if otherwiseAgreed then d else ⟨d.year, d.month, daysInMonth d.year d.month⟩

theorem notice_example : noticeEnds ⟨2026, 3, 10⟩ 2 false = ⟨2026, 5, 31⟩ := by decide

/-- How the relation ended. -/
inductive Ending where
  /-- By the principal for a breach of the agent; the finding is whether it was grave enough. -/
  | breachOfAgent (grave : Finding)
  /-- By the agent; the finding is whether circumstances of the principal, or age, infirmity or illness, justify it. -/
  | withdrawalOfAgent (justified : Finding)
  | transferToThird
  /-- Death of the agent, or any other end. -/
  | death | other
  deriving DecidableEq, Repr

/-- Whether the ending leaves room for the indemnity. [RD:1942:262 art. 1751] «quando il preponente risolve il
    contratto per un'inadempienza imputabile all'agente, la quale, per la sua gravita', non consenta la
    prosecuzione anche provvisoria del rapporto»; «quando l'agente recede dal contratto, a meno che il recesso sia
    giustificato da circostanze attribuibili al preponente o da circostanze attribuibili all'agente, quali eta',
    infermita' o malattia»; «l'agente cede ad un terzo i diritti e gli obblighi che ha in virtu' del contratto di
    agenzia»; «L'indennita' e' dovuta anche se il rapporto cessa per morte dell'agente.» -/
def Ending.admitsIndemnity : Ending → Option Bool
  | .breachOfAgent g => g.decide false true
  | .withdrawalOfAgent j => j.decide true false
  | .transferToThird => some false
  | .death | .other => some true

/-- Whether the indemnity is due. The two conditions are for the court: customers brought or business developed with
    lasting advantages for the principal, and fairness. [RD:1942:262 art. 1751] «l'agente abbia procurato nuovi
    clienti al preponente o abbia sensibilmente sviluppato gli affari con i clienti esistenti e il preponente riceva
    ancora sostanziali vantaggi derivanti dagli affari con tali clienti; il pagamento di tale indennita' sia equo»
    [RD:1942:262 art. 1751] «L'agente decade dal diritto all'indennita' prevista dal presente articolo se, nel
    termine di un anno dallo scioglimento del rapporto, omette di comunicare al preponente l'intenzione di far
    valere i propri diritti.» -/
def indemnityDue (e : Ending) (lastingAdvantage fair : Finding) (ended : Date) (claimed : Option Date) :
    Option Bool :=
  match claimed with
  | none => some false
  | some day =>
      if ¬ day ≤ (Span.years 1).lastDay ended then some false else
      match e.admitsIndemnity, lastingAdvantage, fair with
      | some false, _, _ | _, .denied, _ | _, _, .denied => some false
      | some true, .established, .established => some true
      | _, _, _ => none

/-- Largest indemnity, from the pay received in the last `months` months of the contract, at most sixty.
    [RD:1942:262 art. 1751] «L'importo dell'indennita' non puo' superare una cifra equivalente ad un'indennita' annua
    calcolata sulla base della media annuale delle retribuzioni riscosse dall'agente negli ultimi cinque anni e, se
    il contratto risale a meno di cinque anni, sulla media del periodo in questione.» No rounding is stated. -/
def indemnityCap (received : NatCents) (months : Nat) (mode : RoundingMode) : NatCents :=
  divRound (received * 12) (max 1 (min 60 months)) mode

/-- What the agent gets when the agreement names an amount: never less than the article gives. A larger one is not
    excluded, since the article forbids only departures against the agent. [RD:1942:262 art. 1751] «inderogabili a
    svantaggio dell'agente» -/
def indemnityPayable (byLaw : NatCents) (agreed : Option NatCents) : NatCents := max byLaw (agreed.getD 0)

/-- A waiver in the agreement changes nothing. -/
theorem indemnity_waiver_void (byLaw : NatCents) : indemnityPayable byLaw (some 0) = byLaw := by
  simp [indemnityPayable]

/-! ## Mediation -/

/-- [RD:1942:262 art. 1754] «senza essere legato ad alcuna di esse da rapporti di collaborazione, di dipendenza o di
    rappresentanza» -/
def isMediator (putInRelation tiedToAParty : Bool) : Bool := putInRelation && !tiedToAParty

/-- The state of the contract that the mediator brought about. -/
inductive Deal where
  | firm
  | suspended (conditionMet : Bool)
  /-- Under a condition that ends it, met or not. -/
  | resolutive (conditionMet : Bool)
  /-- Voidable or rescindable. -/
  | voidable (causeKnownToMediator : Bool)
  | void
  deriving DecidableEq, Repr

/-- Whether each party owes the fee by the Civil Code. [RD:1942:262 art. 1755] «se l'affare e' concluso per effetto del suo
    intervento» [RD:1942:262 art. 1757] «Se il contratto e' sottoposto a condizione sospensiva, il diritto alla
    provvigione sorge nel momento in cui si verifica la condizione. Se il contratto e' sottoposto a condizione
    risolutiva, il diritto alla provvigione non viene meno col verificarsi della condizione. La disposizione del
    comma precedente si applica anche quando il contratto e' annullabile o rescindibile, se il mediatore non
    conosceva la causa d'invalidita'.» For a void contract, and for a mediator who knew, nothing is said.
    [RD:1942:262 art. 1758] Of several mediators «ciascuno di essi ha diritto a una quota della provvigione»; how
    large, is not said.
    Under a special law always `none`: by L. 39/1989 only a registered mediator has a right to the commission; use
    `Civil.Brokerage.commissionDue`. -/
def mediatorFee : MediationLaw → (byHisWork : Bool) → Deal → Option Bool
  | .specialLaw, _, _ => none
  | .codeAlone, byHisWork, d => match d with
    | .firm | .resolutive _ => some byHisWork
    | .suspended met => some (byHisWork && met)
    | .voidable known => if known && byHisWork then none else some byHisWork
    | .void => if byHisWork then none else some false

/-- A condition that ends the contract never touches the fee; one that suspends it does until it is met. -/
theorem fee_and_conditions (b : Bool) :
    mediatorFee .codeAlone b (.resolutive true) = mediatorFee .codeAlone b .firm ∧
    mediatorFee .codeAlone b (.suspended false) = some false := by
  cases b <;> decide

/-- Whether expenses are owed by whoever gave the order, even without a deal. [RD:1942:262 art. 1756] «Salvo patti o
    usi contrari, il mediatore ha diritto al rimborso delle spese nei confronti della persona per incarico della
    quale sono state eseguite anche se l'affare non e' stato concluso.» By the Civil Code only; for a mediator under
    L. 39/1989, registered or not, see `Civil.Brokerage.expensesDue`. -/
def expensesOwed (contraryPactOrUsage : Bool) : Bool := !contraryPactOrUsage

/-- Whether the mediator himself answers for performance. [RD:1942:262 art. 1762] «Il mediatore che non manifesta a un
    contraente il nome dell'altro risponde dell'esecuzione del contratto», also after the name comes out: «ferma
    restando la responsabilita' del mediatore». -/
def mediatorAnswers (nameWithheld : Bool) : Bool := nameWithheld

/-! ## Franchising -/

/-- Whether an agreement is one of franchising, whatever its name. [L:2004:129 art. 1] «il contratto, comunque
    denominato, fra due soggetti giuridici, economicamente e giuridicamente indipendenti, in base al quale una parte
    concede la disponibilita' all'altra, verso corrispettivo, di un insieme di diritti di proprieta' industriale o
    intellettuale», «inserendo l'affiliato in un sistema costituito da una pluralita' di affiliati» -/
def isFranchise (independent rightsGranted forPay network : Bool) : Bool :=
  independent && rightsGranted && forPay && network

/-- [L:2004:129 art. 3] «Il contratto di affiliazione commerciale deve essere redatto per iscritto a pena di
    nullita'.» -/
def franchiseVoid (written : Bool) : Bool := !written

/-- Whether the agreed term is long enough, in months; `none` for no term. `amortisation` is the time that the
    franchisee's investment needs. A shorter term is a breach of the franchisor's duty; that it is lengthened the text
    does not say. [L:2004:129 art. 3] «Qualora il contratto sia a tempo determinato, l'affiliante dovra' comunque
    garantire all'affiliato una durata minima sufficiente all'ammortamento dell'investimento e comunque non inferiore a
    tre anni. E' fatta salva l'ipotesi di risoluzione anticipata per inadempienza di una delle parti.» -/
def franchiseTermLawful (term : Option Nat) (amortisation : Nat) : Prop :=
  match term with
  | none => True
  | some m => 36 ≤ m ∧ amortisation ≤ m

instance (t : Option Nat) (a : Nat) : Decidable (franchiseTermLawful t a) := by
  unfold franchiseTermLawful; split <;> infer_instance

/-- Three years are a floor, not a safe harbour: they are enough only if the investment is recovered in them. -/
theorem three_years_enough_iff (a : Nat) : franchiseTermLawful (some 36) a ↔ a ≤ 36 := by
  simp [franchiseTermLawful]

/-- What the document must state. -/
inductive Item where
  | investmentsAndEntryCosts | royalties | exclusivity | knowHow | creditForKnowHow | services | endAndRenewal
  deriving DecidableEq, Repr

/-- The items missing from an agreement. `agreed` tells which of the optional matters the parties have in fact agreed on;
    `stated` which items the document states. The consequence of an omission is not in the text.
    [L:2004:129 art. 3] «Il contratto deve inoltre espressamente indicare: a) l'ammontare degli investimenti e delle
    eventuali spese di ingresso che l'affiliato deve sostenere prima dell'inizio dell'attivita'; b) le modalita' di
    calcolo e di pagamento delle royalties, e l'eventuale indicazione di un incasso minimo da realizzare da parte
    dell'affiliato; c) l'ambito di eventuale esclusiva territoriale», «d) la specifica del know-how fornito
    dall'affiliante all'affiliato; e) le eventuali modalita' di riconoscimento dell'apporto di know-how da parte
    dell'affiliato; f) le caratteristiche dei servizi offerti dall'affiliante», «g) le condizioni di rinnovo, risoluzione
    o eventuale cessione del contratto stesso» -/
def missingItems (agreed stated : Item → Bool) : List Item :=
  let needed : Item → Bool
    | .exclusivity => agreed .exclusivity
    | .creditForKnowHow => agreed .creditForKnowHow
    | _ => true
  [.investmentsAndEntryCosts, .royalties, .exclusivity, .knowHow, .creditForKnowHow, .services, .endAndRenewal].filter
    fun i => needed i && !stated i

/-- Whether the franchisor kept his duties before the signature: the formula tested on the market, and the full copy
    with its annexes thirty days before. The consequence of a breach is not stated. Annexes kept back for confidentiality must be named in
    the agreement. [L:2004:129 art. 3] «l'affiliante deve aver sperimentato sul mercato la propria formula commerciale»
    [L:2004:129 art. 4] «Almeno trenta giorni prima della sottoscrizione di un contratto di affiliazione
    commerciale l'affiliante deve consegnare all'aspirante affiliato copia completa del contratto da sottoscrivere,
    corredato dei seguenti allegati, ad eccezione di quelli per i quali sussistano obiettive e specifiche esigenze di
    riservatezza, che comunque dovranno essere citati nel contratto» -/
def readyToSign (formulaTested : Bool) (delivered signed : Date) (withheldAnnexesNamed : Bool) : Prop :=
  formulaTested = true ∧ delivered.addDays 30 ≤ signed ∧ withheldAnnexesNamed = true

instance (t : Bool) (d s : Date) (b : Bool) : Decidable (readyToSign t d s b) := by
  unfold readyToSign; infer_instance

theorem copy_example :
    readyToSign true ⟨2026, 3, 1⟩ ⟨2026, 3, 31⟩ true ∧ ¬ readyToSign true ⟨2026, 3, 2⟩ ⟨2026, 3, 31⟩ true := by decide

/-- Whether the franchisee may move his seat. [L:2004:129 art. 5] «L'affiliato non puo' trasferire la sede, qualora sia
    indicata nel contratto, senza il preventivo consenso dell'affiliante, se non per causa di forza maggiore.» -/
def mayMoveSeat (seatInContract consent forceMajeure : Bool) : Bool := !seatInContract || consent || forceMajeure

/-- Whether the other party can have the agreement annulled for false information.
    [L:2004:129 art. 8] «Se una parte ha fornito false informazioni, l'altra parte puo' chiedere l'annullamento del
    contratto ai sensi dell'articolo 1439 del codice civile nonche' il risarcimento del danno, se dovuto.»
    [RD:1942:262 art. 1439] «quando i raggiri usati da uno dei contraenti sono stati tali che, senza di essi, l'altra
    parte non avrebbe contrattato». Reading adopted: the reference takes in this condition; the other reading is that
    false information is enough by itself. -/
def annulmentForFalseInformation (falseInformation : Bool) (decisive : Finding) : Option Bool :=
  if falseInformation then decisive.decide true false else some false

end ItalianLaw.Business.Agency
