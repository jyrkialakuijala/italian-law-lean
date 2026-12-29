import ItalianLaw.Civil.Contract

/-!
# Contracts in general: standard terms, cause, object, form, conditions, effects

What `Civil/Contract.lean` does not have. That module holds the exchange of proposal and acceptance, the
kinds of invalidity, partial nullity, the order of the rules of interpretation, the penalty and the
deposit; they are used here and not repeated. Consumer contracts have rules of their own, which are not
in this chapter.

COVERS RD:1942:262 1321-1382
COVERS RD:1942:262 1418-1424
LEFT OUT RD:1942:262 1323: only says that the general rules apply to every contract
LEFT OUT RD:1942:262 1326, 1327: conclusion of the contract, already in Civil/Contract.lean
LEFT OUT RD:1942:262 1332: only says to whom a later party addresses its adhesion
LEFT OUT RD:1942:262 1334, 1335: instant at which a declaration counts as known, already an input of Civil/Contract.lean
LEFT OUT RD:1942:262 1337: duty of good faith in negotiations; the article names no consequence
LEFT OUT RD:1942:262 1356, 1358: protective acts and good faith while a condition is pending; no consequence for validity
LEFT OUT RD:1942:262 1362-1366, 1369: criteria for a court to find a meaning; their order is in Civil/Contract.lean
LEFT OUT RD:1942:262 1374, 1375: add duties from law, usage, equity and good faith without saying which
LEFT OUT RD:1942:262 1382: penalty clause, already in Civil/Contract.lean
LEFT OUT RD:1942:262 1421, 1423: who may plead nullity and no validation, already in Civil/Contract.lean; other provisions may differ
-/

namespace ItalianLaw.Civil.ContractForm

open ItalianLaw.Core

/-- Whether at least one of several grounds is there: one established ground is enough, all must be denied
    to exclude it, and otherwise the answer waits (`none`). -/
def anyGround (grounds : List Finding) : Option Bool :=
  if grounds.any Finding.isEstablished then some true
  else if grounds.all (· == .denied) then some false
  else none

/-- A question already answered, as a finding. -/
def known (b : Bool) : Finding := if b then .established else .denied

theorem one_ground_is_enough (fs : List Finding) (h : Finding.established ∈ fs) :
    anyGround fs = some true := by
  have : fs.any Finding.isEstablished = true := List.any_eq_true.2 ⟨_, h, rfl⟩
  simp [anyGround, this]

/-! ## What a contract is -/

/-- [RD:1942:262 art. 1321] «Il contratto e' l'accordo di due o piu' parti per costituire, regolare o
    estinguere tra loro un rapporto giuridico patrimoniale.» -/
def isContract (parties : Nat) (agreed patrimonial : Bool) : Bool :=
  decide (2 ≤ parties) && agreed && patrimonial

/-- Whether the parties may make a contract of this kind. [RD:1942:262 art. 1322] «Le parti possono anche
    concludere contratti che non appartengano ai tipi aventi una disciplina particolare, purche' siano
    diretti a realizzare interessi meritevoli di tutela secondo l'ordinamento giuridico.» -/
def kindAdmitted (ownRules : Bool) (worthyInterest : Finding) : Option Bool :=
  if ownRules then some true else worthyInterest.decide true false

/-- [RD:1942:262 art. 1324] «Salvo diverse disposizioni di legge, le norme che regolano i contratti si
    osservano, in quanto compatibili, per gli atti unilaterali tra vivi aventi contenuto patrimoniale.» -/
def rulesReachUnilateralAct (otherProvision compatible betweenLiving patrimonial : Bool) : Bool :=
  !otherProvision && compatible && betweenLiving && patrimonial

/-! ## Conclusion: what `Contract.Exchange` leaves out -/

/-- Whether the proposer who revoked in time owes the expenses and losses of a performance begun.
    [RD:1942:262 art. 1328] «se l'accettante ne ha intrapreso in buona fede l'esecuzione prima di avere
    notizia della revoca, il proponente e' tenuto a indennizzarlo delle spese e delle perdite subite per
    l'iniziata esecuzione del contratto» -/
def revocationIndemnity (goodFaith : Bool) (performanceBegan noticeOfRevocation : Nat) : Bool :=
  goodFaith && decide (performanceBegan < noticeOfRevocation)

/-- Who made the declaration that death or incapacity overtakes. -/
inductive Declarant where
  | entrepreneurInBusiness
  /-- [RD:1942:262 art. 1330] «piccoli imprenditori» -/
  | smallEntrepreneur
  | other
  deriving DecidableEq, Repr

/-- Whether a proposal (`firm`: irrevocable for a time) or an acceptance keeps its effect when its author
    dies or becomes incapable before the conclusion. `excluded`: the nature of the business or other
    circumstances exclude it.
    [RD:1942:262 art. 1329] «la morte o la sopravvenuta incapacita' del proponente non toglie efficacia alla
    proposta, salvo che la natura dell'affare o altre circostanze escludano tale efficacia»
    [RD:1942:262 art. 1330] «non perde efficacia se l'imprenditore muore o diviene incapace prima della
    conclusione del contratto, salvo che si tratti di piccoli imprenditori o che diversamente risulti dalla
    natura dell'affare o da altre circostanze»
    For any other declaration these articles do not say what happens: `none`. -/
def survivesDeath (firm : Bool) (by_ : Declarant) (excluded : Finding) : Option Bool :=
  if firm || by_ == .entrepreneurInBusiness then excluded.decide false true else none

/-- An option: one party stays bound until the end of the term and the other may accept until then.
    [RD:1942:262 art. 1331] «la dichiarazione della prima si considera quale proposta irrevocabile per gli
    effetti previsti dall'art. 1329. Se per l'accettazione non e' stato fissato un termine, questo puo'
    essere stabilito dal giudice.» Without a term from the parties or the court: `none`. -/
def asOption (x : Contract.Exchange) (agreedTerm courtTerm : Option Nat) : Option Contract.Exchange :=
  (agreedTerm <|> courtTerm).map fun t => { x with firmUntil := some t, deadline := t }

/-- An acceptance that is good in itself and arrives within the term of the option concludes the contract,
    whenever the other party may have revoked. -/
theorem option_defeats_revocation (x y : Contract.Exchange) (t : Nat) (c : Option Nat)
    (rd : Contract.RevocationReading) (a : Contract.Declaration) (hy : asOption x (some t) c = some y)
    (ha : x.acceptance = some a) (hc : y.acceptanceHolds a = true) (ht : a.known ≤ t) :
    y.concluded rd = some a.known := by
  obtain rfl : { x with firmUntil := some t, deadline := t } = y := Option.some.inj hy
  have hp : Contract.Exchange.proposalStands { x with firmUntil := some t, deadline := t } rd a.known
      = true := by
    unfold Contract.Exchange.proposalStands
    cases x.proposalRevoked with
    | none => rfl
    | some r =>
        simp only [Option.all_some, Option.any_some, Bool.or_eq_true, decide_eq_true_eq]
        omega
  simp only [ha] at hc hp
  simp [Contract.Exchange.concluded, ha, hc, hp]

/-- [RD:1942:262 art. 1333] «e' irrevocabile appena giunge a conoscenza della parte alla quale e' destinata»
    The conclusion by silence is `Contract.concludedBySilence`. -/
def oneSidedProposalRevocable (obligesOnlyProposer knownToAddressee : Bool) : Bool :=
  !(obligesOnlyProposer && knownToAddressee)

/-- [RD:1942:262 art. 1336] «L'offerta al pubblico, quando contiene gli estremi essenziali del contratto alla
    cui conclusione e' diretta, vale come proposta, salvo che risulti diversamente dalle circostanze o
    dagli usi.» -/
def publicOfferIsProposal (essentialsStated otherwiseFromCircumstances : Bool) : Bool :=
  essentialsStated && !otherwiseFromCircumstances

/-- Whether the revocation works against a person who did not know of it.
    [RD:1942:262 art. 1336] «La revoca dell'offerta, se e' fatta nella stessa forma dell'offerta o in forma
    equipollente, e' efficace anche in confronto di chi non ne ha avuto notizia.»
    Of a revocation in another form the article says nothing: `none`. -/
def publicRevocationReachesUnaware (sameOrEquivalentForm : Bool) : Option Bool :=
  if sameOrEquivalentForm then some true else none

/-- [RD:1942:262 art. 1338] «La parte che, conoscendo o dovendo conoscere l'esistenza di una causa
    d'invalidita' del contratto, non ne ha dato notizia all'altra parte e' tenuta a risarcire il danno da
    questa risentito per avere confidato, senza sua colpa, nella validita' del contratto.» -/
def owesDamagesForInvalidity (knewOrShouldHave toldTheOther otherReliedWithoutFault : Bool) : Bool :=
  knewOrShouldHave && !toldTheOther && otherReliedWithoutFault

/-- The clause or price in force, given the one agreed and the one imposed by law, if any.
    [RD:1942:262 art. 1339] «sono di diritto inseriti nel contratto, anche in sostituzione delle clausole
    difformi apposte dalle parti» -/
def clauseInForce {α : Type} (agreed imposed : Option α) : Option α := imposed <|> agreed

/-- Where the law imposes a clause, what the parties wrote is indifferent, and the nullity of what they
    wrote does not bring down the contract (art. 1419, second paragraph). -/
theorem imposed_clause_prevails {α : Type} (agreed : Option α) (c : α) (f : Finding) :
    clauseInForce agreed (some c) = some c ∧ Contract.wholeContractVoid f true = false :=
  ⟨rfl, Contract.replaced_clause_saves_contract f⟩

/-- [RD:1942:262 art. 1340] «Le clausole d'uso s'intendono inserite nel contratto, se non risulta che non
    sono state volute dalle parti.» -/
def usageClauseIncluded (shownUnwanted : Bool) : Bool := !shownUnwanted

/-! ## Standard terms and forms -/

/-- Terms that need a specific approval in writing.
    [RD:1942:262 art. 1341] «limitazioni di responsabilita', facolta' di recedere dal contratto o di
    sospenderne l'esecuzione, ovvero sanciscono a carico dell'altro contraente decadenze, limitazioni alla
    facolta' di opporre eccezioni, restrizioni alla liberta' contrattuale nei rapporti coi terzi, tacita
    proroga o rinnovazione del contratto, clausole compromissorie o deroghe alla competenza dell'autorita'
    giudiziaria» -/
inductive Listed where
  | limitOfLiability
  | withdrawal
  | suspension
  | forfeiture
  | limitOnDefences
  | restraintWithThirdParties
  | tacitExtensionOrRenewal
  | arbitration
  | jurisdiction
  deriving DecidableEq, Repr

structure Term where
  /-- One of the general conditions prepared by one of the parties. -/
  generalCondition : Bool
  /-- In a printed form or model signed by the parties, prepared to rule certain relations uniformly. -/
  inForm : Bool
  /-- The kind, if it is on the list of art. 1341. -/
  listed : Option Listed
  /-- For the first three kinds: in favour of the party who prepared it; for the others: at the expense of
      the other party. -/
  sided : Bool
  /-- The other party knew it at the conclusion or would have with ordinary diligence. -/
  knowable : Bool
  /-- Specifically approved in writing. -/
  approved : Bool
  deriving DecidableEq, Repr

def Term.needsApproval (t : Term) : Bool :=
  (t.generalCondition || t.inForm) && t.listed.isSome && t.sided

/-- Whether the term has effect against the party who did not prepare it, as far as artt. 1341 and 1342 go.
    [RD:1942:262 art. 1341] «Le condizioni generali di contratto predisposte da uno dei contraenti sono
    efficaci nei confronti dell'altro, se al momento della conclusione del contratto questi le ha conosciute
    o avrebbe dovuto conoscerle usando l'ordinaria diligenza. In ogni caso non hanno effetto, se non sono
    specificamente approvate per iscritto, le condizioni che stabiliscono, a favore di colui che le ha
    predisposte»
    [RD:1942:262 art. 1342] «Si osserva inoltre la disposizione del secondo comma dell'articolo precedente.»
    What makes an approval specific the articles do not say: it is an input.
    For an arbitration clause or one on the competent court this is never the last word. Form and subject of the dispute:
    `Public.Arbitration.clauseBinds` and `Public.Arbitration.CourtClause.binds`. Labour disputes, agents included:
    `Public.SpecialArbitration.LabourClause.allowed`, and no clause on the court at all. Statutes of a company:
    `Public.SpecialArbitration.StatutoryClause.stands`. Consumers: letters t and u of `Business.Consumers.Listed` and
    `Business.Consumers.courtClauseStands`. A foreign court or a seat abroad: `Public.ForeignLaw.Derogation.binds`. -/
def Term.effective (t : Term) : Bool :=
  (!t.generalCondition || t.knowable) && (!t.needsApproval || t.approved)

/-- For a listed term knowledge, even full knowledge, does not replace the approval. -/
theorem knowledge_is_not_approval (t : Term) (h : t.needsApproval = true) (ha : t.approved = false) :
    t.effective = false := by
  simp [Term.effective, h, ha]

/-- And approval in writing does not replace the chance to know a general condition. -/
theorem approval_is_not_knowledge (t : Term) (h : t.generalCondition = true) (hk : t.knowable = false) :
    t.effective = false := by
  simp [Term.effective, h, hk]

/-- A term negotiated between the parties is outside both articles, whatever its content. -/
theorem negotiated_term_untouched (t : Term) (h : t.generalCondition = false) (hf : t.inForm = false) :
    t.effective = true := by
  simp [Term.effective, Term.needsApproval, h, hf]

/-- Whether a printed clause of a form still applies beside those added to it.
    [RD:1942:262 art. 1342] «le clausole aggiunte al modulo o al formulario prevalgono su quelle del modulo o
    del formulario qualora siano incompatibili con esse, anche se queste ultime non sono state cancellate» -/
def printedClauseApplies (incompatibleWithAdded : Bool) : Bool := !incompatibleWithAdded

/-! ## Cause, motive, object, and the nullity of the contract -/

/-- The cause, as found by a court. -/
structure Cause where
  present : Bool
  againstMandatoryRule : Finding
  againstPublicPolicy : Finding
  againstMorals : Finding
  /-- The contract is the means to evade a mandatory rule. -/
  evasion : Finding
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1343] «La causa e' illecita quando e' contraria a norme imperative, all'ordine pubblico
    o al buon costume.»
    [RD:1942:262 art. 1344] «Si reputa altresi' illecita la causa quando il contratto costituisce il mezzo
    per eludere l'applicazione di una norma imperativa.» -/
def Cause.unlawful (c : Cause) : Option Bool :=
  anyGround [c.againstMandatoryRule, c.againstPublicPolicy, c.againstMorals, c.evasion]

/-- [RD:1942:262 art. 1345] «Il contratto e' illecito quando le parti si sono determinate a concluderlo
    esclusivamente per un motivo illecito comune ad entrambe.» -/
def unlawfulMotive (illicit exclusive common : Bool) : Bool := illicit && exclusive && common

/-- [RD:1942:262 art. 1347] «Il contratto sottoposto a condizione sospensiva o a termine e' valido, se la
    prestazione inizialmente impossibile diviene possibile prima dell'avveramento della condizione o della
    scadenza del termine.» -/
def objectPossible (atConclusion suspendedOrWithTerm becamePossibleBefore : Bool) : Bool :=
  atConclusion || (suspendedOrWithTerm && becamePossibleBefore)

/-- [RD:1942:262 art. 1348] «La prestazione di cose future puo' essere dedotta in contratto, salvi i
    particolari divieti della legge.» -/
def futureThingAllowed (specialProhibition : Bool) : Bool := !specialProhibition

/-- What decides whether a contract is void. -/
structure Content where
  /-- Contrary to mandatory rules. -/
  againstMandatoryRule : Finding
  /-- The law provides for another consequence of that. -/
  otherConsequence : Bool
  agreement : Bool
  cause : Cause
  /-- `unlawfulMotive`. -/
  motiveUnlawful : Bool
  objectPresent : Bool
  /-- `objectPossible`. -/
  possible : Bool
  objectLawful : Finding
  determinable : Bool
  /-- A form is prescribed under pain of nullity and was not observed (`FormRule.satisfiedBy`). -/
  formMissing : Bool
  /-- Void by another provision. -/
  otherProvision : Bool
  deriving DecidableEq, Repr

private def negate : Finding → Finding
  | .established => .denied
  | .denied => .established
  | .unassessed => .unassessed

private def asFinding : Option Bool → Finding
  | some true => .established
  | some false => .denied
  | none => .unassessed

/-- [RD:1942:262 art. 1418] «Il contratto e' nullo quando e' contrario a norme imperative, salvo che la legge
    disponga diversamente. Producono nullita' del contratto la mancanza di uno dei requisiti indicati
    dall'art. 1325, l'illiceita' della causa, l'illiceita' dei motivi nel caso indicato dall'art. 1345 e la
    mancanza nell'oggetto dei requisiti stabiliti dall'art. 1346. Il contratto e' altresi' nullo negli altri
    casi stabiliti dalla legge.»
    [RD:1942:262 art. 1325] «1) l'accordo delle parti; 2) la causa; 3) l'oggetto; 4) la forma, quando risulta
    che e' prescritta dalla legge sotto pena di nullita'»
    [RD:1942:262 art. 1346] «L'oggetto del contratto deve essere possibile, lecito, determinato o
    determinabile.» -/
def Content.void (c : Content) : Option Bool :=
  anyGround [
    if c.otherConsequence then .denied else c.againstMandatoryRule,
    known !c.agreement, known !c.cause.present, known !c.objectPresent, known c.formMissing,
    asFinding c.cause.unlawful, known c.motiveUnlawful,
    known !c.possible, negate c.objectLawful, known !c.determinable, known c.otherProvision]

/-- A contract with nothing against it. -/
def soundContent : Content where
  againstMandatoryRule := .denied
  otherConsequence := false
  agreement := true
  cause := ⟨true, .denied, .denied, .denied, .denied⟩
  motiveUnlawful := false
  objectPresent := true
  possible := true
  objectLawful := .established
  determinable := true
  formMissing := false
  otherProvision := false

/-- A missing form voids the contract whatever else is found or still unassessed. -/
theorem missing_form_is_enough (c : Content) (h : c.formMissing = true) : c.void = some true :=
  one_ground_is_enough _ (by simp [h, known])

/-- The saving words of the first paragraph help only against the first ground: where the law gives another
    consequence to the breach of a mandatory rule, an unlawful cause still voids the contract. -/
theorem other_consequence_saves_only_first_ground (c : Content) (h : c.cause.unlawful = some true) :
    c.void = some true ∧
    { soundContent with againstMandatoryRule := .established, otherConsequence := true }.void
      = some false :=
  ⟨one_ground_is_enough _ (by simp [h, asFinding]), by decide⟩

/-- An unlawful motive of one party alone, or one among others, leaves the contract standing. -/
theorem private_motive_is_harmless (illicit exclusive common : Bool)
    (h : exclusive = false ∨ common = false) : unlawfulMotive illicit exclusive common = false := by
  rcases h with h | h <;> simp [unlawfulMotive, h]

/-! ### Determination left to a third person -/

/-- How a third person was asked to determine the performance. -/
inductive Mandate where
  /-- With fair judgement: the rule unless the parties meant the other. -/
  | fairJudgement
  | mereWill
  deriving DecidableEq, Repr

inductive Determination where
  | missing (partiesAgreeOnSubstitute : Bool)
  | made (manifestlyUnfairOrWrong badFaithProved : Bool)
  deriving DecidableEq, Repr

inductive DeterminationResult where
  | stands
  | byCourt
  | openToChallenge
  | bySubstitute
  | contractVoid
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1349] «Se manca la determinazione del terzo o se questa e' manifestamente iniqua o
    erronea, la determinazione e' fatta dal giudice. La determinazione rimessa al mero arbitrio del terzo
    non si puo' impugnare se non provando la sua mala fede. Se manca la determinazione del terzo e le parti
    non si accordano per sostituirlo, il contratto e' nullo.»
    Reading adopted: the last sentence concerns only the *mero arbitrio*, since for the fair judgement the
    first one gives the determination to the court. -/
def determination : Mandate → Determination → DeterminationResult
  | .fairJudgement, .missing _ => .byCourt
  | .fairJudgement, .made unfair _ => if unfair then .byCourt else .stands
  | .mereWill, .missing substitute => if substitute then .bySubstitute else .contractVoid
  | .mereWill, .made _ badFaith => if badFaith then .openToChallenge else .stands

/-- The contract falls for want of a determination in one case only, and even a manifestly unfair
    determination by *mero arbitrio* stands without proof of bad faith. -/
theorem void_only_by_mere_will (m : Mandate) (d : Determination) :
    (determination m d = .contractVoid ↔ m = .mereWill ∧ d = .missing false) ∧
    determination .mereWill (.made true false) = .stands := by
  refine ⟨?_, rfl⟩
  rcases m with _ | _ <;> rcases d with s | ⟨u, b⟩ <;>
    first | (cases s <;> decide) | (cases u <;> cases b <;> decide)

/-! ## Form -/

inductive Form where
  | oral
  | privateWriting
  /-- Private writing with authenticated signatures. -/
  | authenticated
  | publicDeed
  deriving DecidableEq, Repr

/-- Form that the law prescribes under pain of nullity. -/
inductive FormRule where
  | free
  | writing
  | publicDeed
  deriving DecidableEq, Repr

def FormRule.satisfiedBy : FormRule → Form → Bool
  | .free, _ => true
  | .writing, f => f != .oral
  | .publicDeed, f => f == .publicDeed

/-- Acts on the list of art. 1350, by its numbers. Durations are in months. -/
inductive Act where
  /-- 1) -/
  | transferOfLand
  /-- 2) Usufruct of immovables, *superficie*, rights of the grantor and of the *enfiteuta*. -/
  | usufructSurfaceEmphyteusis
  /-- 3) -/
  | coOwnership
  /-- 4) Easements, use of immovables, habitation. -/
  | easementUseHabitation
  /-- 5) -/
  | waiverOfThose
  /-- 6) -/
  | redemptionOfEmphyteusis
  /-- 7) -/
  | antichresis
  /-- 8) `none`: no duration agreed. Not for farm land: see the next. -/
  | leaseOfLand (months : Option Nat)
  /-- Lease of farm land under L. 203/1982, taken out of number 8 by its art. 41, whatever its duration. -/
  | leaseOfFarmLand
  /-- 9) Company or association to which the enjoyment of immovables is brought; `none`: indeterminate. -/
  | landToCompany (months : Option Nat)
  /-- 10) Perpetual or life annuities. -/
  | annuity (ofTheState : Bool)
  /-- 11) -/
  | divisionOfLand
  /-- 12) Settlement of a dispute; `listed`: about a relation named in the numbers before. -/
  | settlement (listed : Bool)
  /-- 13) -/
  | namedByOtherProvision
  /-- None of these. -/
  | other
  deriving DecidableEq, Repr

/-- Whether the act has to be in writing under pain of nullity.
    [RD:1942:262 art. 1350] «Devono farsi per atto pubblico o per scrittura privata, sotto pena di nullita'»,
    «8) i contratti di locazione di beni immobili per una durata superiore a nove anni; 9) i contratti di
    societa' o di associazione con i quali si conferisce il godimento di beni immobili o di altri diritti
    reali immobiliari per un tempo eccedente i nove anni o per un tempo indeterminato; 10) gli atti che
    costituiscono rendite perpetue o vitalizie, salve le disposizioni relative alle rendite dello Stato»,
    «12) le transazioni che hanno per oggetto controversie relative ai rapporti giuridici menzionati nei
    numeri precedenti; 13) gli altri atti specialmente indicati dalla legge»
    `none`: annuities of the State, sent to other provisions, and leases without an agreed duration, which
    number 8, unlike number 9, does not mention. Farm land: [L:1982:203 art. 41] «I contratti agrari ultranovennali,
    compresi quelli in corso, anche se verbali o non trascritti, sono validi ed hanno effetto anche riguardo ai
    terzi.» -/
def writingRequired : Act → Option Bool
  | .leaseOfLand months => months.map fun m => decide (9 * 12 < m)
  | .landToCompany months => some (months.all fun m => decide (9 * 12 < m))
  | .annuity ofTheState => if ofTheState then none else some true
  | .settlement listed => some listed
  | .other | .leaseOfFarmLand => some false
  | _ => some true

/-- An act void for want of writing, as far as art. 1350 goes. -/
def voidForForm (a : Act) (f : Form) : Option Bool :=
  (writingRequired a).map fun w => !(if w then FormRule.writing else .free).satisfiedBy f

/-- An oral lease of immovables other than farm land is void by this article exactly from the first month beyond nine years. -/
theorem oral_lease_threshold (m : Nat) : voidForForm (.leaseOfLand (some m)) .oral = some true ↔ 108 < m := by
  by_cases h : 108 < m <;> simp [voidForForm, writingRequired, FormRule.satisfiedBy, h]

/-- Any writing satisfies art. 1350: it never asks for a public deed. -/
theorem writing_is_enough (a : Act) (f : Form) (h : f ≠ .oral) : voidForForm a f ≠ some true := by
  have hf : (f != .oral) = true := by simpa using h
  unfold voidForForm
  cases writingRequired a with
  | none => simp
  | some w => cases w <;> simp [FormRule.satisfiedBy, hf]

/-- [RD:1942:262 art. 1351] «Il contratto preliminare e' nullo, se non e' fatto nella stessa forma che la legge
    prescrive per il contratto definitivo.» -/
def preliminaryVoid (finalContract : FormRule) (preliminary : Form) : Bool :=
  !finalContract.satisfiedBy preliminary

/-- An oral promise to sell land is void like an oral sale; where the final contract is free, so is the
    preliminary; and where it needs a public deed, a private writing is not enough for the promise. -/
theorem preliminary_follows_final (f : Form) :
    preliminaryVoid .writing .oral = true ∧ preliminaryVoid .free f = false ∧
    preliminaryVoid .publicDeed .authenticated = true := ⟨rfl, rfl, rfl⟩

/-- Whether a contract made without the form agreed for it is invalid.
    [RD:1942:262 art. 1352] «Se le parti hanno convenuto per iscritto di adottare una determinata forma per la
    futura conclusione di un contratto, si presume che la forma sia stata voluta per la validita' di questo.»
    `overcome`: it is shown that the form was wanted for another purpose. If the agreement on the form was
    not in writing the article does not speak: `none`. -/
def invalidForAgreedForm (agreedInWriting formUsed overcome : Bool) : Option Bool :=
  if agreedInWriting then some (!formUsed && !overcome) else none

/-! ## Conditions -/

inductive ConditionKind where
  | suspensive
  | resolutive
  deriving DecidableEq, Repr

structure Condition where
  kind : ConditionKind
  /-- The event is future and uncertain. -/
  futureUncertain : Bool
  /-- Contrary to mandatory rules, public policy or morals. -/
  unlawful : Finding
  impossible : Bool
  /-- It depends on the mere will of the party who disposes of the right or takes on the obligation. -/
  mereWillOfBound : Bool
  deriving DecidableEq, Repr

inductive ConditionResult where
  /-- Void: the contract (art. 1354), the clause to which the condition is attached, or the alienation or
      obligation that depends on it (art. 1355). -/
  | void
  /-- [RD:1942:262 art. 1354] «si ha come non apposta» -/
  | disregarded
  | operates
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1353] «Le parti possono subordinare l'efficacia o la risoluzione del contratto o di un
    singolo patto a un avvenimento futuro e incerto.»
    [RD:1942:262 art. 1354] «E' nullo il contratto al quale e' apposta una condizione, sospensiva o
    risolutiva, contraria a norme imperative, all'ordine pubblico o al buon costume. La condizione
    impossibile rende nullo il contratto se e' sospensiva; se e' risolutiva, si ha come non apposta.»
    [RD:1942:262 art. 1355] «E' nulla l'alienazione di un diritto o l'assunzione di un obbligo subordinata a
    una condizione sospensiva che la faccia dipendere dalla mera volonta' dell'alienante o, rispettivamente,
    da quella del debitore.»
    `none`: the event is not future and uncertain, so that these articles do not speak of it, or the
    unlawfulness is still unassessed and would decide. -/
def Condition.result (c : Condition) : Option ConditionResult :=
  if !c.futureUncertain && !c.impossible then none
  else if c.unlawful.isEstablished || (c.kind == .suspensive && (c.impossible || c.mereWillOfBound)) then
    some .void
  else c.unlawful.decide .void (if c.impossible then .disregarded else .operates)

/-- The same impossible event destroys the contract as a suspensive condition and is ignored as a
    resolutive one. -/
theorem impossible_condition (u w : Bool) :
    (Condition.mk .suspensive u .denied true w).result = some .void ∧
    (Condition.mk .resolutive u .denied true w).result = some .disregarded := by
  cases u <;> cases w <;> decide

/-- The mere will of the bound party is fatal only to a suspensive condition. -/
theorem mere_will_only_suspensive (k : ConditionKind) :
    (Condition.mk k true .denied false true).result = some .void ↔ k = .suspensive := by
  cases k <;> decide

/-- Whether a condition attached to a single clause brings down the whole contract; `none`: it would if the clause
    were void, and that is not decided (`Condition.result`).
    [RD:1942:262 art. 1354] «Se la condizione illecita o impossibile e' apposta a un patto singolo del
    contratto, si osservano, riguardo all'efficacia del patto, le disposizioni dei commi precedenti, fermo
    quanto e' disposto dall'art. 1419.» -/
def clauseConditionVoidsContract (c : Condition) (wouldNotHaveConcluded : Finding) (replaced : Bool) :
    Option Bool :=
  if Contract.wholeContractVoid wouldNotHaveConcluded replaced then c.result.map (· == .void) else some false

/-- [RD:1942:262 art. 1357] «Chi ha un diritto subordinato a condizione sospensiva o risolutiva puo' disporne in
    pendenza di questa; ma gli effetti di ogni atto di disposizione sono subordinati alla stessa
    condizione.» Whether the acquirer finally has the right. -/
def disposalHolds (k : ConditionKind) (fulfilled : Bool) : Bool :=
  match k with
  | .suspensive => fulfilled
  | .resolutive => !fulfilled

/-- [RD:1942:262 art. 1359] «La condizione si considera avverata qualora sia mancata per causa imputabile alla
    parte che aveva interesse contrario all'avveramento di essa.» -/
def countsAsFulfilled (happened failedThroughPartyInterestedAgainst : Bool) : Bool :=
  happened || failedThroughPartyInterestedAgainst

/-- Day from which the fulfilled condition works; `otherDay` is the one that follows from the will of the
    parties or the nature of the relation.
    [RD:1942:262 art. 1360] «Gli effetti dell'avveramento della condizione retroagiscono al tempo in cui e'
    stato concluso il contratto, salvo che, per volonta' delle parti o per la natura del rapporto, gli
    effetti del contratto o della risoluzione debbano essere riportati a un momento diverso.» -/
def effectsFrom (concluded : Nat) (otherDay : Option Nat) : Nat := otherDay.getD concluded

/-- Whether performances already made are touched by the resolutive condition.
    [RD:1942:262 art. 1360] «Se pero' la condizione risolutiva e' apposta a un contratto ad esecuzione
    continuata o periodica, l'avveramento di essa, in mancanza di patto contrario, non ha effetto riguardo
    alle prestazioni gia' eseguite.» -/
def pastPerformancesKept (k : ConditionKind) (continuing contraryPact : Bool) : Bool :=
  k == .resolutive && continuing && !contraryPact

/-- Day from which fruits are due; `otherRule`: other provision of law or agreement.
    [RD:1942:262 art. 1361] «Salvo diverse disposizioni di legge o diversa pattuizione, i frutti percepiti sono
    dovuti dal giorno in cui la condizione si e' avverata.»
    [RD:1942:262 art. 1361] «L'avveramento della condizione non pregiudica la validita' degli atti di
    amministrazione» of the party who had the exercise of the right. -/
def fruitsFrom (fulfilled : Nat) (otherRule : Option Nat) : Nat := otherRule.getD fulfilled

/-- Without other agreement the right goes back to the contract and the fruits do not. -/
theorem right_goes_back_fruits_do_not (concluded fulfilled : Nat) (h : concluded < fulfilled) :
    effectsFrom concluded none < fruitsFrom fulfilled none := h

/-! ## Rules of interpretation that decide something by themselves -/

/-- In doubt, the meanings with some effect. [RD:1942:262 art. 1367] «il contratto o le singole clausole devono
    interpretarsi nel senso in cui possono avere qualche effetto, anziche' in quello secondo cui non ne
    avrebbero alcuno» -/
def withEffect {α : Type} (hasEffect : α → Bool) (meanings : List α) : List α :=
  Contract.narrow hasEffect meanings

/-- As soon as one possible meaning gives the clause an effect, no meaning without effect is left. -/
theorem idle_meanings_dropped {α : Type} (e : α → Bool) (ms : List α) (m : α) (hm : m ∈ ms)
    (he : e m = true) : ∀ x ∈ withEffect e ms, e x = true := by
  unfold withEffect Contract.narrow
  split
  · next h => exact absurd (List.mem_filter.2 ⟨hm, he⟩) (by simp [h])
  · intro x hx; exact (List.mem_filter.1 hx).2

/-- Whose general practice explains an ambiguous clause. -/
inductive PracticeOf where
  | placeOfConclusion
  | seatOfTheBusiness
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1368] «Le clausole ambigue s'interpretano secondo cio' che si pratica generalmente nel
    luogo in cui il contratto e' stato concluso. Nei contratti in cui una delle parti e' un imprenditore, le
    clausole ambigue s'interpretano secondo cio' che si pratica generalmente nel luogo in cui e' la sede
    dell'impresa.» With entrepreneurs on both sides the article does not say which seat counts, or whether
    the first rule returns: `none`. -/
def practice (firstIsEntrepreneur secondIsEntrepreneur : Bool) : Option PracticeOf :=
  match firstIsEntrepreneur, secondIsEntrepreneur with
  | false, false => some .placeOfConclusion
  | true, true => none
  | _, _ => some .seatOfTheBusiness

inductive Side where
  | drafter | other
  deriving DecidableEq, Repr

/-- Whom a clause favours when its meaning stays in doubt. [RD:1942:262 art. 1370] «Le clausole inserite nelle
    condizioni generali di contratto o in moduli o formulari predisposti da uno dei contraenti
    s'interpretano, nel dubbio, a favore dell'altro.» For other clauses the article does not speak. -/
def doubtFavours (inStandardTermsOrForm inDoubt : Bool) : Option Side :=
  if inStandardTermsOrForm && inDoubt then some .other else none

/-- The last rule. -/
inductive FinalSense where
  | leastBurdenForDebtor
  | fairBalance
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1371] «esso deve essere inteso nel senso meno gravoso per l'obbligato, se e' a titolo
    gratuito, e nel senso che realizzi l'equo contemperamento degli interessi delle parti, se e' a titolo
    oneroso» -/
def finalSense (gratuitous : Bool) : FinalSense := if gratuitous then .leastBurdenForDebtor else .fairBalance

/-! ## Effects -/

/-- [RD:1942:262 art. 1372] «Non puo' essere sciolto che per mutuo consenso o per cause ammesse dalla legge.» -/
def dissolved (mutualConsent legalCause : Bool) : Bool := mutualConsent || legalCause

/-- [RD:1942:262 art. 1372] «Il contratto non produce effetto rispetto ai terzi che nei casi previsti dalla
    legge.» -/
def affectsThirdParty (caseProvidedByLaw : Bool) : Bool := caseProvidedByLaw

/-- A right of withdrawal agreed for one party. -/
structure Withdrawal where
  granted : Bool
  /-- Performance is continuing or periodic. -/
  continuing : Bool
  performanceBegun : Bool
  /-- A price for the withdrawal was agreed and is still unpaid. -/
  priceUnpaid : Bool
  /-- What a different agreement of the parties answers for these facts, if there is one. -/
  pact : Option Bool
  deriving DecidableEq, Repr

/-- Whether the withdrawal has effect. [RD:1942:262 art. 1373] «tale facolta' puo' essere esercitata finche' il
    contratto non abbia avuto un principio di esecuzione. Nei contratti a esecuzione continuata o periodica,
    tale facolta' puo' essere esercitata anche successivamente, ma il recesso non ha effetto per le
    prestazioni gia' eseguite o in corso di esecuzione. Qualora sia stata stipulata la prestazione di un
    corrispettivo per il recesso, questo ha effetto quando la prestazione e' eseguita. E' salvo in ogni caso
    il patto contrario.» -/
def Withdrawal.works (w : Withdrawal) : Bool :=
  w.granted && w.pact.getD ((w.continuing || !w.performanceBegun) && !w.priceUnpaid)

/-- If the parties said nothing more, a contract performed at one time can no longer be left once the
    performance has begun, although the right to withdraw was agreed. -/
theorem withdrawal_ends_with_performance (g p : Bool) : (Withdrawal.mk g false true p none).works = false := by
  cases g <;> cases p <;> rfl

/-- What is transferred. -/
inductive Thing where
  | specific
  /-- A given mass of things, even if still to be counted, weighed or measured. -/
  | mass
  | genericKind
  deriving DecidableEq, Repr

/-- Instant at which ownership passes. [RD:1942:262 art. 1376] «la proprieta' o il diritto si trasmettono e si
    acquistano per effetto del consenso delle parti legittimamente manifestato»
    [RD:1942:262 art. 1377] «si applica la disposizione dell'articolo precedente, ancorche', per determinati
    effetti, le cose debbano essere numerate, pesate o misurate»
    [RD:1942:262 art. 1378] «la proprieta' si trasmette con l'individuazione fatta d'accordo tra le parti o nei
    modi da esse stabiliti. Trattandosi di cose che devono essere trasportate da un luogo a un altro,
    l'individuazione avviene anche mediante la consegna al vettore o allo spedizioniere.» -/
def ownershipPasses (thing : Thing) (consent : Nat) (individuation : Option Nat) : Option Nat :=
  match thing with
  | .specific | .mass => some consent
  | .genericKind => individuation

/-- Whether an agreed prohibition to alienate is valid; it then binds only the parties.
    [RD:1942:262 art. 1379] «Il divieto di alienare stabilito per contratto ha effetto solo tra le parti, e non
    e' valido se non e' contenuto entro convenienti limiti di tempo e se non risponde a un apprezzabile
    interesse di una delle parti.»
    Reading adopted: each of the two is needed, since «se non» is repeated for each; the sentence could also be read
    to strike only a prohibition that lacks both. -/
def alienationBanValid (withinSuitableTime appreciableInterest : Finding) : Option Bool :=
  (anyGround [negate withinSuitableTime, negate appreciableInterest]).map (!·)

/-- A prohibition without any limit of time is not valid, however strong the interest behind it. -/
theorem perpetual_ban_invalid (i : Finding) : alienationBanValid .denied i = some false := by
  cases i <;> decide

/-- One of two persons to whom the enjoyment of the same thing was granted. -/
structure Grantee where
  /-- Day on which he obtained the enjoyment. -/
  obtained : Option Nat
  /-- Certain date of his title. -/
  certainDate : Option Nat
  deriving DecidableEq, Repr

/-- Whether the first of the two is preferred, apart from the effects of registration.
    [RD:1942:262 art. 1380] «il godimento spetta al contraente che per primo lo ha conseguito. Se nessuno dei
    contraenti ha conseguito il godimento, e' preferito quello che ha il titolo di data certa anteriore. Sono
    salve le norme relative agli effetti della trascrizione.»
    `none`: same day, or a title without certain date, which the article does not compare. -/
def firstPreferred (a b : Grantee) : Option Bool :=
  let earlier (x y : Nat) : Option Bool := if x = y then none else some (decide (x < y))
  match a.obtained, b.obtained with
  | some x, some y => earlier x y
  | some _, none => some true
  | none, some _ => some false
  | none, none =>
    match a.certainDate, b.certainDate with
    | some x, some y => earlier x y
    | _, _ => none

/-- [RD:1942:262 art. 1381] «Colui che ha promesso l'obbligazione o il fatto di un terzo e' tenuto a indennizzare
    l'altro contraente, se il terzo rifiuta di obbligarsi o non compie il fatto promesso.» -/
def promisorOwesIndemnity (thirdRefuses thirdDoesNotPerform : Bool) : Bool :=
  thirdRefuses || thirdDoesNotPerform

/-! ## Partial nullity among several parties, time, conversion -/

/-- Whether the nullity of one party's bond voids a contract of more than two parties with a common purpose.
    [RD:1942:262 art. 1420] «la nullita' che colpisce il vincolo di una sola delle parti non importa nullita'
    del contratto, salvo che la partecipazione di essa debba, secondo le circostanze, considerarsi
    essenziale»
    For other contracts the article does not speak; art. 1419 is in `Contract.wholeContractVoid`:
    [RD:1942:262 art. 1419] «se risulta che i contraenti non lo avrebbero concluso senza quella parte del suo
    contenuto che e' colpita dalla nullita'». -/
def oneBondVoidsAll (parties : Nat) (commonPurpose : Bool) (essential : Finding) : Option Bool :=
  if decide (2 < parties) && commonPurpose then essential.decide true false else none

/-- Whether what was given under a void contract can still be claimed back. The nullity itself can always be
    declared (`Contract.Defect.limitation`), but not its economic effects.
    [RD:1942:262 art. 1422] «L'azione per far dichiarare la nullita' non e' soggetta a prescrizione, salvi gli
    effetti dell'usucapione e della prescrizione delle azioni di ripetizione.» -/
def recoverable (acquiredByUsucapion recoveryBarred : Bool) : Bool := !acquiredByUsucapion && !recoveryBarred

/-- The action of nullity knows no limitation, and yet what was given may be lost for good. -/
theorem nullity_without_recovery (u : Bool) :
    Contract.Defect.limitation .nullity = none ∧ recoverable u true = false := by
  cases u <;> exact ⟨rfl, rfl⟩

/-- Whether a void contract can have the effects of a different one.
    [RD:1942:262 art. 1424] «Il contratto nullo puo' produrre gli effetti di un contratto diverso, del quale
    contenga i requisiti di sostanza e di forma, qualora, avuto riguardo allo scopo perseguito dalle parti,
    debba ritenersi che esse lo avrebbero voluto se avessero conosciuto la nullita'.» -/
def converts (hasSubstance : Bool) (otherForm : FormRule) (form : Form) (wouldHaveWanted : Finding) :
    Option Bool :=
  if hasSubstance && otherForm.satisfiedBy form then wouldHaveWanted.decide true false else some false

/-- Conversion does not mend an oral act into one that needs writing, such as the preliminary of the same
    sale of land. -/
theorem oral_sale_not_converted (s : Bool) (f : Finding) :
    voidForForm .transferOfLand .oral = some true ∧ converts s .writing .oral f = some false := by
  cases s <;> exact ⟨rfl, rfl⟩

end ItalianLaw.Civil.ContractForm
