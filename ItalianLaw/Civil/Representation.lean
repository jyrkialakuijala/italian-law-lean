import ItalianLaw.Civil.ContractForm
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Representation: power of attorney, conflict of interests, ratification, contract for a person to be named

Whether a contract made by one person for another binds the other, in what form the power must be given, when a change
of the power reaches third persons, and until when a party who reserved the right may name another in his place.

COVERS RD:1942:262 1387-1405
LEFT OUT RD:1942:262 1397: duty to give back the document of the power when it has ended; nothing on validity or time
LEFT OUT RD:1942:262 1400: only refers to book V; its artt. 2206, 2207 and 2209 are used for one definition here
LEFT OUT RD:1942:262 2204: cited only for the sale and mortgage of immovables by the institor

Special rules: a commission agent who enters the contract himself is in `Business/Agency.lean` (art. 1735), and so is
the mandate, which is the relation between the parties and not the power towards third persons. The rest of artt.
2203-2213 (staff of an enterprise) is not modelled. The action for annulment and its time limit are in
`Civil/Contract.lean`.
-/

namespace ItalianLaw.Civil.Representation

open ItalianLaw.Core ItalianLaw.Civil ItalianLaw.Civil.ContractForm

/-! ## Where the power comes from and what it does -/

/-- [RD:1942:262 art. 1387] «Il potere di rappresentanza e' conferito dalla legge ovvero dall'interessato.» -/
inductive Source where
  | byLaw
  | byPrincipal
  deriving DecidableEq, Repr

/-- A contract made by one person for another. -/
structure Dealing where
  inPrincipalsName : Bool
  inPrincipalsInterest : Bool
  withinPowers : Bool
  /-- Ratified under art. 1399; see `Ratification.holds`. -/
  ratified : Bool
  deriving DecidableEq, Repr

/-- Whether the contract takes effect directly for the principal. [RD:1942:262 art. 1388] «Il contratto concluso dal
    rappresentante in nome e nell'interesse del rappresentato, nei limiti delle facolta' conferitegli, produce
    direttamente effetto nei confronti del rappresentato.»
    Reading adopted: beyond the powers there is no effect until ratification, since [RD:1942:262 art. 1399] «il
    contratto puo' essere ratificato dall'interessato». The article could also be read as saying only when there is an
    effect, and nothing of the other cases. `none`: within the powers, but not in the name or not in the interest of the
    principal; this article does not say what follows. A limit or an end of the power may be beyond the reach of the
    third person: see `changeOpposable`. -/
def Dealing.bindsPrincipal (d : Dealing) : Option Bool :=
  if d.inPrincipalsName && d.inPrincipalsInterest then some (d.withinPowers || d.ratified)
  else none

/-- For a contract made in the name and interest of another, ratification does the work of the missing power. -/
theorem ratification_replaces_power (d : Dealing)
    (hn : d.inPrincipalsName = true) (hi : d.inPrincipalsInterest = true) :
    ({ d with ratified := true } : Dealing).bindsPrincipal =
      ({ d with withinPowers := true } : Dealing).bindsPrincipal := by
  simp [Dealing.bindsPrincipal, hn, hi]

/-! ## Capacity, vices of the will, knowledge -/

structure Persons where
  source : Source
  /-- Able to understand and to will, in view of the nature and content of this contract. -/
  agentUnderstands : Bool
  /-- Legal capacity of the agent, for example full age. -/
  agentLegallyCapable : Bool
  principalLegallyCapable : Bool
  /-- The contract is one that the principal may not make. -/
  forbiddenToPrincipal : Bool
  deriving DecidableEq, Repr

/-- Whether the contract is valid as far as the capacity of the persons goes. [RD:1942:262 art. 1389] «Quando la
    rappresentanza e' conferita dall'interessato, per la validita' del contratto concluso dal rappresentante basta che
    questi abbia la capacita' di intendere e di volere, avuto riguardo alla natura e al contenuto del contratto stesso,
    sempre che sia legalmente capace il rappresentato. In ogni caso, per la validita' del contratto concluso dal
    rappresentante e' necessario che il contratto non sia vietato al rappresentato.»
    `none`: the article says what is enough, and does not say what follows where that is missing, or for a power given
    by law. Nor does it say of what kind the invalidity of a contract forbidden to the principal is. -/
def Persons.capacityEnough (p : Persons) : Option Bool :=
  if p.forbiddenToPrincipal then some false
  else if p.source = .byPrincipal ∧ p.agentUnderstands = true ∧ p.principalLegallyCapable = true then some true
  else none

/-- The legal capacity of the agent never matters here: a minor who understands the contract can make it for an adult.
    -/
theorem agents_legal_capacity_irrelevant (p : Persons) (b : Bool) :
    ({ p with agentLegallyCapable := b } : Persons).capacityEnough = p.capacityEnough := rfl

/-- What is forbidden to the principal cannot be done through an agent, whoever gave the power. -/
theorem no_detour_through_an_agent (p : Persons) (h : p.forbiddenToPrincipal = true) :
    p.capacityEnough = some false := by
  simp [Persons.capacityEnough, h]

/-- Whether the contract is voidable under this article for a vice of the will; which vices count is
    `Contract.Vice.annuls`. [RD:1942:262 art. 1390] «Il contratto e' annullabile se e' viziata la volonta' del
    rappresentante. Quando pero' il vizio riguarda elementi predeterminati dal rappresentato, il contratto e'
    annullabile solo se era viziata la volonta' di questo.» -/
def voidableForVice (agentsWillVitiated principalsWillVitiated aboutPredetermined : Bool) : Bool :=
  if aboutPredetermined then principalsWillVitiated else agentsWillVitiated

/-- Whether the principal can rely on ignorance or good faith, where that matters. [RD:1942:262 art. 1391] «si ha
    riguardo alla persona del rappresentante, salvo che si tratti di elementi predeterminati dal rappresentato. In
    nessun caso il rappresentato che e' in mala fede puo' giovarsi dello stato d'ignoranza o di buona fede del
    rappresentante.» Reading adopted: for elements fixed by the principal his own state counts; the words only take them
    out of the rule on the agent, but the state of nobody else is left. -/
def reliesOnGoodFaith (agentInGoodFaith principalInGoodFaith aboutPredetermined : Bool) : Bool :=
  principalInGoodFaith && (aboutPredetermined || agentInGoodFaith)

/-- Bad faith of the principal cannot be cured by sending an agent who knows nothing. -/
theorem innocent_agent_does_not_help (agent predetermined : Bool) :
    reliesOnGoodFaith agent false predetermined = false := rfl

/-! ## Form of the power of attorney -/

/-- Whether the power of attorney has effect as to its form, where the law asks `prescribed` for the contract to be
    made. [RD:1942:262 art. 1392] «La procura non ha effetto se non e' conferita con le forme prescritte per il
    contratto che il rappresentante deve concludere.»
    Whether a form that only the parties agreed on (art. 1352) is also «prescritte» the article does not say; it is not
    modelled. -/
def powerHasForm (prescribed : FormRule) (power : Form) : Bool := prescribed.satisfiedBy power

/-- The same for an act of the list of art. 1350, whose rule on writing is `ContractForm.writingRequired`; `none` where
    that is open. -/
def powerHasFormFor (act : Act) (power : Form) : Option Bool :=
  (writingRequired act).map fun w => powerHasForm (if w then .writing else .free) power

/-- The power needs exactly what the contract needs: a form fails for the power if and only if it would make the
    contract void. -/
theorem power_follows_contract (act : Act) (f : Form) : powerHasFormFor act f = (voidForForm act f).map (!·) := by
  unfold powerHasFormFor voidForForm powerHasForm
  cases writingRequired act <;> simp

/-- An oral power to sell land has no effect; for a contract that is free in form an oral power is enough. -/
theorem oral_power (f : Form) :
    powerHasFormFor .transferOfLand .oral = some false ∧ powerHasFormFor .other f = some true ∧
    powerHasForm .publicDeed .authenticated = false := by
  cases f <;> decide

/-- What the third person may always ask of the agent. [RD:1942:262 art. 1393] «Il terzo che contratta col
    rappresentante puo' sempre esigere che questi giustifichi i suoi poteri e, se la rappresentanza risulta da un atto
    scritto, che gliene dia una copia da lui firmata.» -/
inductive Demand where
  | justification
  | signedCopy
  deriving DecidableEq, Repr

def demands (powerInWriting : Bool) : List Demand :=
  .justification :: if powerInWriting then [.signedCopy] else []

/-! ## Conflict of interests and contract with oneself -/

/-- Whether the principal can have the contract annulled for a conflict of interests; `none` while the conflict is not
    assessed. [RD:1942:262 art. 1394] «Il contratto concluso dal rappresentante in conflitto d'interessi col
    rappresentato puo' essere annullato su domanda del rappresentato, se il conflitto era conosciuto o riconoscibile dal
    terzo.» -/
def voidableForConflict (conflict : Finding) (knownOrRecognisable : Bool) : Option Bool :=
  if knownOrRecognisable then conflict.decide true false else some false

/-- A contract that the agent makes with himself, for himself or as agent of another party. -/
structure SelfDealing where
  /-- The principal authorised it specifically. -/
  specificallyAuthorised : Bool
  /-- The content is determined so as to exclude the possibility of a conflict of interests. -/
  contentExcludesConflict : Finding
  deriving DecidableEq, Repr

/-- Whether the principal can have the contract with oneself annulled. [RD:1942:262 art. 1395] «E' annullabile il
    contratto che il rappresentante conclude con se stesso, in proprio o come rappresentante di un'altra parte, a meno
    che il rappresentato lo abbia autorizzato specificatamente ovvero il contenuto del contratto sia determinato in modo
    da escludere la possibilita' di conflitto d'interessi. L'impugnazione puo' essere proposta soltanto dal
    rappresentato.» -/
def SelfDealing.voidable (s : SelfDealing) : Option Bool :=
  if s.specificallyAuthorised then some false else s.contentExcludesConflict.decide false true

/-- Who asks for the annulment. -/
inductive Challenger where
  | principal
  | agent
  | otherParty
  deriving DecidableEq, Repr

/-- Whether this person may challenge the contract under art. 1394 or art. 1395; see their words above.
    [RD:1942:262 art. 1394] «su domanda del rappresentato» [RD:1942:262 art. 1395] «soltanto dal rappresentato» -/
def mayChallenge (c : Challenger) : Bool := c == .principal

/-- Last day for the action of the principal. [RD:1942:262 art. 1442] «L'azione di annullamento si prescrive in cinque
    anni.» Neither ground is a vice of consent or a legal incapacity, so «Negli altri casi il termine decorre dal giorno
    della conclusione del contratto.» Sued for performance he can plead the defect later too
    (`Contract.Defect.pleaSurvives`). -/
def lastDayToChallenge (concluded : Date) : Date := Contract.Ground.other.lastDayToAct concluded

/-- Against self-dealing the principal need not show a conflict: the possibility of one is enough. For a contract with a
    third person who could not recognise the conflict, not even a proven conflict is enough. -/
theorem self_dealing_is_judged_more_strictly :
    SelfDealing.voidable ⟨false, .denied⟩ = some true ∧ voidableForConflict .established false = some false ∧
    voidableForConflict .denied true = some false := by decide

/-! ## Change and end of the power: what reaches third persons -/

inductive Change where
  /-- Modification or revocation. -/
  | changedOrRevoked
  /-- Any other cause that ends a power given by the principal. -/
  | endedOtherwise
  deriving DecidableEq, Repr

structure ThirdPerson where
  /-- The change was brought to the knowledge of third persons by suitable means. -/
  suitablyPublished : Finding
  /-- It is proved that he knew of it when the contract was made. -/
  provedToKnow : Bool
  /-- He did not know of it, and without fault. -/
  ignorantWithoutFault : Bool
  deriving DecidableEq, Repr

/-- Whether the change can be held against the third person. [RD:1942:262 art. 1396] «Le modificazioni e la revoca della
    procura devono essere portate a conoscenza dei terzi con mezzi idonei. In mancanza, esse non sono opponibili ai
    terzi, se non si prova che questi le conoscevano al momento della conclusione del contratto. Le altre cause di
    estinzione del potere di rappresentanza conferito dall'interessato non sono opponibili ai terzi che le hanno senza
    colpa ignorate.» For the staff of an enterprise see `enterpriseChangeOpposable`. -/
def changeOpposable (c : Change) (t : ThirdPerson) : Option Bool :=
  match c with
  | .changedOrRevoked => if t.provedToKnow then some true else t.suitablyPublished.decide true false
  | .endedOtherwise => some (!t.ignorantWithoutFault)

/-- A revocation that was not published does not reach a third person who ought to have known of it but is not proved to
    have known; an end for another cause does. -/
theorem fault_counts_only_for_other_endings :
    changeOpposable .changedOrRevoked ⟨.denied, false, false⟩ = some false ∧
    changeOpposable .endedOtherwise ⟨.denied, false, false⟩ = some true := by decide

/-- The same for the power of an *institore*, or of a *procuratore* in a lasting relation with an entrepreneur: the
    register takes the place of the suitable means. [RD:1942:262 art. 1400] «Le speciali forme di rappresentanza nelle
    imprese agricole e commerciali sono regolate dal libro V.» [RD:1942:262 art. 2207] «In mancanza dell'iscrizione, le
    limitazioni o la revoca non sono opponibili ai terzi, se non si prova che questi le conoscevano al momento della
    conclusione dell'affare.» [RD:1942:262 art. 2206] The same is said of limits in the power itself: «In mancanza
    dell'iscrizione, la rappresentanza si reputa generale». [RD:1942:262 art. 2209] «Le disposizioni degli articoli 2206
    e 2207 si applicano anche ai procuratori» [RD:1942:262 art. 2193] Once entered: «L'ignoranza dei fatti dei quali la
    legge prescrive l'iscrizione non puo' essere opposta dai terzi dal momento in cui l'iscrizione e' avvenuta. Sono
    salve le disposizioni particolari della legge.» Without an entry the bar binds, by the same article, «a meno che
    questi provi che i terzi ne abbiano avuto conoscenza». -/
def enterpriseChangeOpposable (entered provedToKnow : Bool) : Bool := entered || provedToKnow

/-- Whether an *institore* may sell or mortgage immovables of the enterprise. [RD:1942:262 art. 2204] «Tuttavia non puo'
    alienare o ipotecare i beni immobili del preponente, se non e' stato a cio' espressamente autorizzato.» -/
def institorMaySellLand (expresslyAuthorised : Bool) : Bool := expresslyAuthorised

/-! ## Acting without power, and ratification -/

/-- Whether the person who acted without power owes the third person the damage from having trusted in the contract.
    [RD:1942:262 art. 1398] «Colui che ha contrattato come rappresentante senza averne i poteri o eccedendo i limiti
    delle facolta' conferitegli, e' responsabile del danno che il terzo contraente ha sofferto per avere confidato senza
    sua colpa nella validita' del contratto.» The article speaks of this damage only, not of the performance that was
    promised. -/
def falseAgentLiable (withoutOrBeyondPower thirdTrustedWithoutFault : Bool) : Bool :=
  withoutOrBeyondPower && thirdTrustedWithoutFault

/-- Ratification of a contract made without power, by the principal or his heirs. -/
structure Ratification where
  /-- Form that the law prescribes for the contract. -/
  prescribed : FormRule
  form : Form
  on : Date
  /-- The third person and the false agent had dissolved the contract by agreement before the ratification. -/
  dissolvedBefore : Bool
  /-- Last day of a term that the third person set for the principal. -/
  termEnds : Option Date

/-- Whether the ratification holds. [RD:1942:262 art. 1399] «il contratto puo' essere ratificato dall'interessato, con
    l'osservanza delle forme prescritte per la conclusione di esso», «Il terzo e colui che ha contrattato come
    rappresentante possono d'accordo sciogliere il contratto prima della ratifica. Il terzo contraente puo' invitare
    l'interessato a pronunziarsi sulla ratifica assegnandogli un termine, scaduto il quale, nel silenzio, la ratifica
    s'intende negata. La facolta' di ratifica si trasmette agli eredi.» No least length of the term is named, and
    without one no time limit at all. -/
def Ratification.holds (r : Ratification) : Bool :=
  r.prescribed.satisfiedBy r.form && !r.dissolvedBefore && r.termEnds.all fun e => decide (r.on ≤ e)

/-- Day from which the ratified contract has effect. [RD:1942:262 art. 1399] «La ratifica ha effetto retroattivo, ma
    sono salvi i diritti dei terzi.» Towards third persons with rights of their own the retroactivity does not work. -/
def ratifiedEffectFrom (concluded ratified : Date) (towardsThirdWithRights : Bool) : Date :=
  if towardsThirdWithRights then ratified else concluded

/-- Only the third person can bring the uncertainty to an end alone, by setting a term: without one a ratification in
    the right form is never too late while the contract stands. -/
theorem no_term_no_expiry (r : Ratification) (hf : r.prescribed.satisfiedBy r.form = true)
    (hd : r.dissolvedBefore = false)
    (ht : r.termEnds = none) (day : Date) : ({ r with on := day } : Ratification).holds = true := by
  simp [Ratification.holds, hf, hd, ht]

/-- An oral word from the owner cannot ratify the sale of his land made without power. -/
theorem oral_ratification_of_land (day : Date) (t : Option Date) :
    Ratification.holds ⟨.writing, .oral, day, false, t⟩ = false := by simp [Ratification.holds, FormRule.satisfiedBy]

/-! ## Contract for a person to be named -/

/-- Last day to communicate the nomination. [RD:1942:262 art. 1402] «La dichiarazione di nomina deve essere comunicata
    all'altra parte nel termine di tre giorni dalla stipulazione del contratto, se le parti non hanno stabilito un
    termine diverso.» The agreed term has no upper limit in this article. -/
def nominationDeadline (stipulated : Date) (agreed : Option Date) : Date :=
  agreed.getD (plainExpiry stipulated (.days 3))

/-- Rank of the forms, from the least solemn. -/
def rank : Form → Nat
  | .oral => 0
  | .privateWriting => 1
  | .authenticated => 2
  | .publicDeed => 3

/-- Whether an act has the form that the parties used for the contract. [RD:1942:262 art. 1403] «non hanno effetto se
    non rivestono la stessa forma che le parti hanno usata per il contratto, anche se non prescritta dalla legge». A
    less solemn form fails. For a more solemn one `none`: it is not «la stessa», but whether the words want to exclude
    it is not clear. -/
def sameForm (contract act : Form) : Option Bool :=
  if act = contract then some true else if rank act < rank contract then some false else none

/-- A declaration that names the person who takes the place of a party. -/
structure Nomination where
  /-- The party reserved the right when the contract was made. -/
  reserved : Bool
  stipulated : Date
  /-- Last day agreed by the parties, if they agreed on one. -/
  agreedTerm : Option Date
  /-- Day on which the declaration was communicated to the other party. -/
  communicated : Date
  contractForm : Form
  declarationForm : Form
  /-- Form of the acceptance of the person named, if it came with the declaration. -/
  acceptance : Option Form
  /-- Form of a power of attorney given before the contract, if there is one. -/
  priorPower : Option Form

inductive Party where
  | personNamed
  | originalParty
  deriving DecidableEq, Repr

/-- The best of two answers: one yes is enough, two no are needed for a no. -/
def either : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- Whether the consent of the person named is there in the right form.
    [RD:1942:262 art. 1402] «La dichiarazione non ha effetto se non e' accompagnata dall'accettazione della persona
    nominata o se non esiste una procura anteriore al contratto.»
    Reading adopted: one of the two is enough. Taken by its letters the sentence would ask for both; but
    [RD:1942:262 art. 1403] speaks of «la procura o l'accettazione» and of «l'indicazione dell'atto di procura o
    dell'accettazione». -/
def Nomination.consent (n : Nomination) : Option Bool :=
  either (n.acceptance.elim (some false) (sameForm n.contractForm))
    (n.priorPower.elim (some false) (sameForm n.contractForm))

/-- Who has the rights and duties of the contract. [RD:1942:262 art. 1401] «Nel momento della conclusione del contratto
    una parte puo' riservarsi la facolta' di nominare successivamente la persona che deve acquistare i diritti e
    assumere gli obblighi nascenti dal contratto stesso.» [RD:1942:262 art. 1405] «Se la dichiarazione di nomina non e'
    fatta validamente nel termine stabilito dalla legge o dalle parti, il contratto produce i suoi effetti fra i
    contraenti originari.» `none`: it depends on a form more solemn than that of the contract. -/
def Nomination.partyIs (n : Nomination) : Option Party :=
  if !n.reserved || !decide (n.communicated ≤ nominationDeadline n.stipulated n.agreedTerm) then some .originalParty
  else match sameForm n.contractForm n.declarationForm, n.consent with
    | some false, _ | _, some false => some .originalParty
    | some true, some true => some .personNamed
    | _, _ => none

/-- Day from which the person named is a party. [RD:1942:262 art. 1404] «la persona nominata acquista i diritti e assume
    gli obblighi derivanti dal contratto con effetto dal momento in cui questo fu stipulato» -/
def Nomination.effectFrom (n : Nomination) : Option Date :=
  if n.partyIs = some .personNamed then some n.stipulated else none

/-- Whether the nomination has the effects for which the contract needs publicity. [RD:1942:262 art. 1403] «Se per il
    contratto e' richiesta a determinati effetti una forma di pubblicita', deve agli stessi effetti essere resa pubblica
    anche la dichiarazione di nomina, con l'indicazione dell'atto di procura o dell'accettazione della persona
    nominata.» -/
def nominationPublished (contractNeedsPublicity madePublic consentIndicated : Bool) : Bool :=
  !contractNeedsPublicity || (madePublic && consentIndicated)

/-- Whatever else is in order, one day after the term the original party remains bound. -/
theorem late_nomination_fails (n : Nomination) (h : ¬ n.communicated ≤ nominationDeadline n.stipulated n.agreedTerm) :
    n.partyIs = some .originalParty := by
  simp [Nomination.partyIs, h]

/-- A nomination on the third day after the contract is in time, on the fourth it is late. -/
theorem third_day_decides :
    Nomination.partyIs ⟨true, ⟨2026, 3, 10⟩, none, ⟨2026, 3, 13⟩, .privateWriting, .privateWriting,
      some .privateWriting, none⟩
      = some .personNamed ∧
    Nomination.partyIs ⟨true, ⟨2026, 3, 10⟩, none, ⟨2026, 3, 14⟩, .privateWriting, .privateWriting,
      some .privateWriting, none⟩
      = some .originalParty := by decide

/-- FINDING: the power of attorney follows two rules of form. For a contract that is free in form but was written, an
    oral power has effect for an agent who signs in the name of the principal (art. 1392: only the forms prescribed
    count), and none for a party who later names the same principal (art. 1403: the form used counts, even if not
    prescribed). -/
theorem oral_power_binds_agent_not_nominee (n : Nomination) (hc : n.contractForm = .privateWriting)
    (ha : n.acceptance = none)
    (hp : n.priorPower = some .oral) :
    powerHasForm .free .oral = true ∧ n.partyIs = some .originalParty := by
  refine ⟨rfl, ?_⟩
  have h : n.consent = some false := by simp [Nomination.consent, hc, ha, hp]; decide
  unfold Nomination.partyIs
  rw [h]
  split
  · rfl
  · split <;> simp_all

end ItalianLaw.Civil.Representation
