import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Contracts in general

Formation, invalidity (nullity, annulment, rescission), order of the rules of interpretation, penalty
clause and deposit. Text: Civil Code, artt. 428, 1326–1335, 1362–1371, 1382–1386, 1418–1452.

    LEFT OUT RD:1942:262 1329: death or incapacity of the proposer, in `ContractForm.survivesDeath`
    LEFT OUT RD:1942:262 1430, 1440: mistake in a calculation (correction only) and deceit that did not decide the consent
    LEFT OUT RD:1942:262 1448: conditions of rescission for lesion, in Civil/Breach.lean
    LEFT OUT RD:1942:262 1447: contract made in a state of danger; only the time limit and the plea of rescission are here
-/

namespace ItalianLaw.Civil.Contract

open ItalianLaw.Core

/-! ## Formation -/

/-- A declaration, with the instants at which it leaves and at which it counts as known.
    [RD:1942:262 art. 1335] «si reputano conosciute nel momento in cui giungono all'indirizzo del
    destinatario, se questi non prova di essere stato, senza sua colpa, nell'impossibilita' di averne
    notizia» -/
structure Declaration where
  sent : Nat
  known : Nat
  deriving DecidableEq, Repr

/-- An exchange of proposal and acceptance between persons at a distance. -/
structure Exchange where
  /-- Last instant for the acceptance: the term set by the proposer or the one ordinarily needed. -/
  deadline : Nat
  /-- End of the time for which the proposer bound himself, if he did. -/
  firmUntil : Option Nat
  acceptance : Option Declaration
  /-- The acceptance conforms to the proposal and has the form the proposer asked for. -/
  conforming : Bool
  /-- The proposer gave immediate notice that he holds a late acceptance effective. -/
  lateAdmitted : Bool
  proposalRevoked : Option Declaration
  acceptanceRevoked : Option Declaration
  deriving DecidableEq, Repr

/-- When the revocation of a proposal counts. Art. 1328 by itself does not say, but the general rule does:
    [RD:1942:262 art. 1334] «Gli atti unilaterali producono effetto dal momento in cui pervengono a conoscenza
    della persona alla quale sono destinati.»
    [RD:1942:262 art. 1335] «La proposta, l'accettazione, la loro revoca e ogni altra dichiarazione diretta a
    una determinata persona si reputano conosciute»
    These words support `onKnowledge`. `onDispatch` rests only on the contrast inside art. 1328, which asks
    expressly for knowledge in the case of the acceptance alone. -/
inductive RevocationReading where
  /-- When it is sent. -/
  | onDispatch
  /-- When it is known (artt. 1334 and 1335). -/
  | onKnowledge
  deriving DecidableEq, Repr

def RevocationReading.instant : RevocationReading → Declaration → Nat
  | .onDispatch, r => r.sent
  | .onKnowledge, r => r.known

/-- [RD:1942:262 art. 1326] «L'accettazione deve giungere al proponente nel termine da lui stabilito o in
    quello ordinariamente necessario», «Il proponente puo' ritenere efficace l'accettazione tardiva»,
    «Un'accettazione non conforme alla proposta equivale a nuova proposta.»
    [RD:1942:262 art. 1328] «L'accettazione puo' essere revocata, purche' la revoca giunga a conoscenza del
    proponente prima dell'accettazione.» -/
def Exchange.acceptanceHolds (x : Exchange) (a : Declaration) : Bool :=
  x.conforming && (decide (a.known ≤ x.deadline) || x.lateAdmitted) &&
    x.acceptanceRevoked.all fun r => decide (a.known ≤ r.known)

/-- [RD:1942:262 art. 1328] «La proposta puo' essere revocata finche' il contratto non sia concluso.»
    [RD:1942:262 art. 1329] «Se il proponente si e' obbligato a mantenere ferma la proposta per un certo
    tempo, la revoca e' senza effetto.» -/
def Exchange.proposalStands (x : Exchange) (rd : RevocationReading) (t : Nat) : Bool :=
  x.proposalRevoked.all fun r =>
    x.firmUntil.any (fun u => decide (rd.instant r ≤ u)) || decide (t ≤ rd.instant r)

/-- The instant of conclusion, if the contract is concluded. [RD:1942:262 art. 1326] «Il contratto e'
    concluso nel momento in cui chi ha fatto la proposta ha conoscenza dell'accettazione dell'altra
    parte.» Death and incapacity of a party in the meantime are in
    `ContractForm.survivesDeath`. -/
def Exchange.concluded (x : Exchange) (rd : RevocationReading) : Option Nat :=
  x.acceptance.bind fun a =>
    if x.acceptanceHolds a && x.proposalStands rd a.known then some a.known else none

theorem concluded_when_acceptance_known (x : Exchange) (rd : RevocationReading) (t : Nat)
    (h : x.concluded rd = some t) : ∃ a, x.acceptance = some a ∧ t = a.known := by
  unfold Exchange.concluded at h
  cases k : x.acceptance with
  | none => simp [k] at h
  | some a => simp [k] at h; exact ⟨a, rfl, h.2.symm⟩

/-- An acceptance with a changed term never concludes the contract, whatever else happens. -/
theorem counter_offer_concludes_nothing (x : Exchange) (rd : RevocationReading)
    (h : x.conforming = false) : x.concluded rd = none := by
  cases k : x.acceptance <;> simp [Exchange.concluded, Exchange.acceptanceHolds, k, h]

/-- A firm proposal: a revocation within the promised time is as if it had not been made. -/
theorem firm_proposal_ignores_revocation (x : Exchange) (rd : RevocationReading) (u : Nat)
    (r : Declaration) (hf : x.firmUntil = some u) (hr : x.proposalRevoked = some r)
    (h : rd.instant r ≤ u) :
    x.concluded rd = ({ x with proposalRevoked := none } : Exchange).concluded rd := by
  simp [Exchange.concluded, Exchange.proposalStands, Exchange.acceptanceHolds, hf, hr, h]

/-- What the choice of `RevocationReading` changes. For an acceptance that is good in itself
    and a proposal that is not firm, the two readings part exactly when the acceptance arrives after the
    revocation left and not after it arrived: there the contract exists when knowledge counts (artt. 1334,
    1335) and not when dispatch does. -/
theorem revocation_readings_part (x : Exchange) (a r : Declaration) (ha : x.acceptance = some a)
    (hr : x.proposalRevoked = some r) (hf : x.firmUntil = none) (hg : x.acceptanceHolds a = true)
    (ho : r.sent ≤ r.known) :
    x.concluded .onDispatch ≠ x.concluded .onKnowledge ↔ r.sent < a.known ∧ a.known ≤ r.known := by
  simp only [Exchange.concluded, ha, Option.bind_some, hg, Bool.true_and, Exchange.proposalStands, hr,
    hf, Option.all_some, Option.any_none, Bool.false_or, RevocationReading.instant]
  by_cases h1 : a.known ≤ r.sent <;> by_cases h2 : a.known ≤ r.known <;> simp [h1, h2] <;> omega

/-- [RD:1942:262 art. 1327] «il contratto e' concluso nel tempo e nel luogo in cui ha avuto inizio
    l'esecuzione. L'accettante deve dare prontamente avviso all'altra parte dell'iniziata esecuzione e, in
    mancanza, e' tenuto al risarcimento del danno.» Result: the instant, and whether damages are owed. -/
def concludedByPerformance (performanceWithoutReplyDue : Bool) (start : Nat) (promptNotice : Bool) :
    Option (Nat × Bool) :=
  if performanceWithoutReplyDue then some (start, !promptNotice) else none

/-- [RD:1942:262 art. 1333] «Il destinatario puo' rifiutare la proposta nel termine richiesto dalla natura
    dell'affare o dagli usi. In mancanza di tale rifiuto il contratto e' concluso.»
    Reading adopted: it is concluded when the time for refusal has passed. -/
def concludedBySilence (refusalTerm : Nat) (refusedAt : Option Nat) : Option Nat :=
  if refusedAt.any (fun r => decide (r ≤ refusalTerm)) then none else some refusalTerm

/-! ## Invalidity -/

inductive Defect where
  | nullity       -- nullita'
  | annulment     -- annullabilita'
  | rescission    -- rescindibilita'
  deriving DecidableEq, Repr

/-- Who may act: with nullity whoever has an interest. The convict under legal interdiction, whose
    incapacity can be raised by anybody interested (second paragraph of art. 1441), is not modelled.
    [RD:1942:262 art. 1421] «Salvo diverse disposizioni di legge, la nullita' puo' essere fatta valere da
    chiunque vi ha interesse e puo' essere rilevata d'ufficio dal giudice.»
    [RD:1942:262 art. 1441] «L'annullamento del contratto puo' essere domandato solo dalla parte nel cui
    interesse e' stabilito dalla legge.»
    [RD:1942:262 art. 1448] «la parte danneggiata puo' domandare la rescissione del contratto» -/
def Defect.anyoneInterested : Defect → Bool
  | .nullity => true
  | _ => false

/-- [RD:1942:262 art. 1421] «puo' essere rilevata d'ufficio dal giudice»: said of nullity only. -/
def Defect.raisedByCourt : Defect → Bool
  | .nullity => true
  | _ => false

/-- Limitation of the action. For nullity `none`, which concerns only the declaration:
    [RD:1942:262 art. 1422] «L'azione per far dichiarare la nullita' non e' soggetta a prescrizione, salvi gli
    effetti dell'usucapione e della prescrizione delle azioni di ripetizione.» Whether what was given can still
    be had back is therefore another question (`ContractForm.recoverable`).
    [RD:1942:262 art. 1442] «L'azione di annullamento si prescrive in cinque anni.»
    [RD:1942:262 art. 1449] «L'azione di rescissione si prescrive in un anno dalla conclusione del
    contratto; ma se il fatto costituisce reato, si applica l'ultimo comma dell'art. 2947.» The case of a crime is
    not modelled here (see `Limitation.damagesBarredAt`), nor the two years of art. 763 for a division. -/
def Defect.limitation : Defect → Option Span
  | .nullity => none
  | .annulment => some (.years 5)
  | .rescission => some (.years 1)

/-- Whether a party sued for performance can still plead the defect when the action is barred.
    [RD:1942:262 art. 1442] «L'annullabilita' puo' essere opposta dalla parte convenuta per l'esecuzione
    del contratto, anche se e' prescritta l'azione per farla valere.»
    [RD:1942:262 art. 1449] «La rescindibilita' del contratto non puo' essere opposta in via di eccezione
    quando l'azione e' prescritta.» -/
def Defect.pleaSurvives : Defect → Bool
  | .rescission => false
  | _ => true

/-- [RD:1942:262 art. 1423] «Il contratto nullo non puo' essere convalidato, se la legge non dispone
    diversamente.» [RD:1942:262 art. 1444] «Il contratto annullabile puo' essere convalidato dal contraente
    al quale spetta l'azione di annullamento» [RD:1942:262 art. 1451] «Il contratto rescindibile non puo'
    essere convalidato.» -/
def Defect.canBeValidated : Defect → Bool
  | .annulment => true
  | _ => false

/-- Whether the defect can still be used, by claim or by plea, given that the action is barred or not. -/
def Defect.usable (d : Defect) (asPlea actionBarred : Bool) : Bool :=
  !(actionBarred && d.limitation.isSome) || (asPlea && d.pleaSurvives)

/-- Time alone makes a contract unassailable only if it can be rescinded: against a suit for performance a
    voidable contract can always be resisted, and the nullity of a void one can always be declared (what was
    given under it may be lost all the same: art. 1422). -/
theorem only_rescission_heals_by_time (d : Defect) :
    (∀ asPlea, d.usable asPlea true = false) ↔ d = .rescission := by
  cases d <;> decide

/-- A defect that the court may raise by itself is one that the parties cannot validate and whose
    declaration no limitation bars. -/
theorem court_reach_excludes_validation (d : Defect) (h : d.raisedByCourt = true) :
    d.canBeValidated = false ∧ d.limitation = none ∧ d.anyoneInterested = true := by
  cases d <;> simp_all [Defect.raisedByCourt, Defect.canBeValidated, Defect.limitation,
    Defect.anyoneInterested]

/-- Rights bought by a third party in the meantime. -/
structure ThirdParty where
  forConsideration : Bool
  goodFaith : Bool
  deriving DecidableEq, Repr

/-- Whether the third party keeps his right, apart from the effects of registration (art. 2652, which for
    immovables also protects a third party in good faith if the claim is registered after five years).
    [RD:1942:262 art. 1445] «L'annullamento che non dipende da incapacita' legale non pregiudica i diritti
    acquistati a titolo oneroso dai terzi di buona fede, salvi gli effetti della trascrizione della domanda di
    annullamento.»
    [RD:1942:262 art. 1452] «La rescissione del contratto non pregiudica i diritti acquistati dai
    terzi, salvi gli effetti della trascrizione della domanda di rescissione.»
    Reading adopted: the third party outside the words of art. 1445 is not
    protected by them.
    For nullity this chapter says nothing: `none`. -/
def Defect.thirdPartyKeeps (d : Defect) (legalIncapacity : Bool) (t : ThirdParty) : Option Bool :=
  match d with
  | .nullity => none
  | .annulment => some (!legalIncapacity && t.forConsideration && t.goodFaith)
  | .rescission => some true

/-! ### Causes of annulment and the time to act -/

/-- Vices of consent, with what a court has to find about each. -/
inductive Vice where
  /-- `rectified`: before any prejudice the other party offered performance as the mistaken one meant. -/
  | mistake (essential recognisable rectified : Bool)
  | violence (serious byThirdParty : Bool)
  /-- `decisive`: without the deceit there would have been no contract. -/
  | deceit (decisive byThirdParty knownToBeneficiary : Bool)
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1428] «L'errore e' causa di annullamento del contratto quando e' essenziale ed e'
    riconoscibile dall'altro contraente.»
    [RD:1942:262 art. 1432] «La parte in errore non puo' domandare l'annullamento del contratto se, prima
    che ad essa possa derivarne pregiudizio, l'altra offre di eseguirlo»
    [RD:1942:262 art. 1434] «La violenza e' causa di annullamento del contratto, anche se esercitata da un
    terzo.»
    [RD:1942:262 art. 1439] «Quando i raggiri sono stati usati da un terzo, il contratto e' annullabile se
    essi erano noti al contraente che ne ha tratto vantaggio.» -/
def Vice.annuls : Vice → Bool
  | .mistake e r c => e && r && !c
  | .violence s _ => s
  | .deceit d t k => d && (!t || k)

/-- The code protects against a third party's threats without condition, and against his deceit only if
    the other contracting party knew of it. -/
theorem third_party_violence_against_deceit :
    (∀ t, (Vice.violence true t).annuls = true) ∧
    (∀ k, (Vice.deceit true true k).annuls = k) ∧ (∀ k, (Vice.deceit true false k).annuls = true) := by
  decide

/-- Ground of annulment, with the day on which its cause ended or was found out. -/
inductive Ground where
  | viceOfConsent (ceasedOrDiscovered : Date)
  /-- Minority, interdiction, disability declared by a court. -/
  | legalIncapacity (ended : Date)
  /-- Incapacity of understanding or will without a court order (art. 428). -/
  | naturalIncapacity (recovered : Option Date)
  | other
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1442] «il termine decorre dal giorno in cui e' cessata la violenza, e' stato scoperto
    l'errore o il dolo, e' cessato lo stato d'interdizione o d'inabilitazione, ovvero il minore ha
    raggiunto la maggiore eta'. Negli altri casi il termine decorre dal giorno della conclusione del
    contratto.»
    [RD:1942:262 art. 428] «L'azione si prescrive nel termine di cinque anni dal giorno in cui l'atto o il
    contratto e' stato compiuto. Resta salva ogni diversa disposizione di legge.» -/
def Ground.runsFrom (concluded : Date) : Ground → Date
  | .viceOfConsent d => d
  | .legalIncapacity d => d
  | .naturalIncapacity _ => concluded
  | .other => concluded

def Ground.lastDayToAct (g : Ground) (concluded : Date) : Date :=
  civilExpiry (g.runsFrom concluded) (.years 5)

/-- FINDING: for natural incapacity the five years run from the contract although the person is still
    incapable, and the grounds of suspension of art. 2942 name only minors and the interdicted. Whoever
    recovers after more than five years finds the action barred before he could bring it; if he had been under
    interdiction until the same day he would have five more years. Sued for performance, he can still plead
    the defect (art. 1442, last paragraph; `Defect.pleaSurvives`). -/
theorem natural_incapacity_barred_before_recovery :
    let concluded : Date := ⟨2020, 3, 2⟩
    let recovered : Date := ⟨2026, 6, 1⟩
    (Ground.naturalIncapacity (some recovered)).lastDayToAct concluded < recovered ∧
    (Ground.legalIncapacity recovered).lastDayToAct concluded = ⟨2031, 6, 3⟩ := by
  decide

theorem natural_incapacity_ignores_recovery (concluded : Date) (r r' : Option Date) :
    (Ground.naturalIncapacity r).lastDayToAct concluded
      = (Ground.naturalIncapacity r').lastDayToAct concluded := rfl

/-! ### Partial nullity -/

/-- Whether the nullity of a clause brings down the whole contract. [RD:1942:262 art. 1419] «se risulta che
    i contraenti non lo avrebbero concluso senza quella parte del suo contenuto che e' colpita dalla
    nullita'. La nullita' di singole clausole non importa la nullita' del contratto, quando le clausole
    nulle sono sostituite di diritto da norme imperative.» What does not appear stays without effect, so an
    unassessed finding leaves the rest standing. -/
def wholeContractVoid (wouldNotHaveConcluded : Finding) (replacedByMandatoryRule : Bool) : Bool :=
  wouldNotHaveConcluded.isEstablished && !replacedByMandatoryRule

/-- Where the law puts its own rule in the place of the void clause, the parties are held to a contract
    that they would not have made. -/
theorem replaced_clause_saves_contract (f : Finding) : wholeContractVoid f true = false := by
  cases f <;> rfl

/-! ## Order of the rules of interpretation -/

/-- Stages of interpretation. The order inside a stage is not given by the code. -/
inductive Stage where
  /-- Artt. 1362–1366: common intention, the clauses together, good faith. -/
  | intention
  /-- Artt. 1367–1370: rules that the text introduces with doubt or ambiguity. -/
  | doubt
  /-- Art. 1371. -/
  | final
  deriving DecidableEq, Repr

/-- Keep the meanings that a rule favours; a rule that favours none of those left decides nothing. -/
def narrow {α : Type} (rule : α → Bool) (meanings : List α) : List α :=
  match meanings.filter rule with
  | [] => meanings
  | kept => kept

/-- A stage is entered only while more than one meaning is left. -/
def applyStage {α : Type} (rules : List (α → Bool)) (meanings : List α) : List α :=
  if meanings.length ≤ 1 then meanings else rules.foldl (fun ms r => narrow r ms) meanings

/-- [RD:1942:262 art. 1362] «si deve indagare quale sia stata la comune intenzione delle parti»
    [RD:1942:262 art. 1370] «s'interpretano, nel dubbio, a favore dell'altro»
    [RD:1942:262 art. 1371] «Qualora, nonostante l'applicazione delle norme contenute in questo capo, il
    contratto rimanga oscuro, esso deve essere inteso nel senso meno gravoso per l'obbligato, se e' a
    titolo gratuito, e nel senso che realizzi l'equo contemperamento degli interessi delle parti, se e' a
    titolo oneroso.»
    Reading adopted: the rules for the case of doubt (artt. 1367, 1369, 1370) follow those on
    the intention; only the last place of art. 1371 is express. -/
def interpret {α : Type} (rules : Stage → List (α → Bool)) (meanings : List α) : List α :=
  applyStage (rules .final) (applyStage (rules .doubt) (applyStage (rules .intention) meanings))

private theorem narrow_spec {α : Type} (r : α → Bool) (ms : List α) :
    (∀ m ∈ narrow r ms, m ∈ ms) ∧ (ms ≠ [] → narrow r ms ≠ []) := by
  unfold narrow
  split
  · exact ⟨fun _ h => h, id⟩
  · next k hk =>
      refine ⟨fun m h => (List.mem_filter.1 h).1, fun _ => ?_⟩
      intro h0; exact hk h0

private theorem applyStage_spec {α : Type} (rs : List (α → Bool)) (ms : List α) :
    (∀ m ∈ applyStage rs ms, m ∈ ms) ∧ (ms ≠ [] → applyStage rs ms ≠ []) := by
  unfold applyStage
  split
  · exact ⟨fun _ h => h, id⟩
  · next h =>
    clear h
    induction rs generalizing ms with
    | nil => exact ⟨fun _ h => h, id⟩
    | cons r rs ih =>
        have a := narrow_spec r ms
        have b := ih (narrow r ms)
        exact ⟨fun m h => a.1 m (b.1 m h), fun h => b.2 (a.2 h)⟩

/-- Interpretation chooses among the meanings the words can bear and always leaves one: the rules never
    end in obscurity without remedy. -/
theorem interpretation_never_fails {α : Type} (rules : Stage → List (α → Bool)) (ms : List α)
    (h : ms ≠ []) : interpret rules ms ≠ [] ∧ ∀ m ∈ interpret rules ms, m ∈ ms := by
  have a := applyStage_spec (rules .intention) ms
  have b := applyStage_spec (rules .doubt) (applyStage (rules .intention) ms)
  have c := applyStage_spec (rules .final) (applyStage (rules .doubt) (applyStage (rules .intention) ms))
  exact ⟨c.2 (b.2 (a.2 h)), fun m hm => a.1 m (b.1 m (c.1 m hm))⟩

/-- When the common intention is found, neither the rule against the author of the form nor the final
    rule can change the result. -/
theorem intention_found_ends_interpretation {α : Type} (rules : Stage → List (α → Bool)) (ms : List α)
    (h : (applyStage (rules .intention) ms).length ≤ 1) :
    interpret rules ms = applyStage (rules .intention) ms := by
  have single : ∀ (rs : List (α → Bool)) (xs : List α), xs.length ≤ 1 → applyStage rs xs = xs :=
    fun rs xs hx => by simp [applyStage, hx]
  unfold interpret
  rw [single (rules .doubt) _ h, single (rules .final) _ h]

/-! ## Penalty clause -/

structure Penalty where
  amount : NatCents
  /-- The parties agreed that further damage can be claimed. -/
  furtherDamage : Bool
  /-- Agreed for mere delay. -/
  forDelay : Bool
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1382] «ha l'effetto di limitare il risarcimento alla prestazione promessa, se non e'
    stata convenuta la risarcibilita' del danno ulteriore. La penale e' dovuta indipendentemente dalla
    prova del danno.» -/
def Penalty.due (p : Penalty) (provenDamage : NatCents) : NatCents :=
  if p.furtherDamage then max p.amount provenDamage else p.amount

/-- [RD:1942:262 art. 1383] «Il creditore non puo' domandare insieme la prestazione principale e la penale,
    se questa non e' stata stipulata per il semplice ritardo.» -/
def Penalty.togetherWithPerformance (p : Penalty) : Bool := p.forDelay

/-- [RD:1942:262 art. 1384] «La penale puo' essere diminuita equamente dal giudice, se l'obbligazione
    principale e' stata eseguita in parte ovvero se l'ammontare della penale e' manifestamente eccessivo»
    `equitable` is the amount the court finds fair. -/
def Penalty.reduced (p : Penalty) (partlyPerformed manifestlyExcessive : Bool) (equitable : NatCents) :
    NatCents :=
  if partlyPerformed || manifestlyExcessive then min p.amount equitable else p.amount

/-- The penalty is owed in full with no damage at all, and without a further agreement it is also the
    most the creditor gets, however large the damage. -/
theorem penalty_is_floor_and_cap (p : Penalty) (damage : NatCents) :
    p.amount ≤ p.due damage ∧ (p.furtherDamage = false → p.due damage = p.amount) := by
  constructor
  · unfold Penalty.due; split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _
  · intro h; simp [Penalty.due, h]

/-- [RD:1942:262 art. 1229] «E' nullo qualsiasi patto che esclude o limita preventivamente la responsabilita'
    del debitore per dolo o per colpa grave.»
    Reading adopted: a penalty without further damages is such a pact, since by art. 1382 its effect is to limit
    the damages. -/
def Penalty.limitsLiabilityVoidly (p : Penalty) (fault : Fault) (damage : NatCents) : Bool :=
  fault.atLeastGross && decide (p.due damage < damage)

/-- FINDING: artt. 1382 and 1229 overlap. A penalty below the real damage has by art. 1382 the effect of
    limiting the damages, and art. 1229 makes void any pact that limits liability for intent or gross fault in
    advance; neither article mentions the other. The overlap arises exactly when no further damage was
    agreed, the fault is at least gross, and the damage exceeds the penalty. -/
theorem penalty_collides_with_1229 (p : Penalty) (f : Fault) (damage : NatCents) :
    p.limitsLiabilityVoidly f damage = true ↔
      p.furtherDamage = false ∧ f.atLeastGross = true ∧ p.amount < damage := by
  cases h : p.furtherDamage <;>
    simp [Penalty.limitsLiabilityVoidly, Penalty.due, h]
  dsimp only [NatCents] at *
  omega

/-! ## Deposits -/

inductive Party where
  | giver | receiver
  deriving DecidableEq, Repr

/-- What the giver of the deposit has gained or lost at the end, if the other party withdraws for breach.
    [RD:1942:262 art. 1385] «Se la parte che ha dato la caparra e' inadempiente, l'altra puo' recedere dal
    contratto, ritenendo la caparra; se inadempiente e' invece la parte che l'ha ricevuta, l'altra puo'
    recedere dal contratto ed esigere il doppio della caparra.» -/
def confirmatoryBalance (deposit : NatCents) (inBreach : Party) : Int :=
  match inBreach with
  | .giver => -(deposit : Int)
  | .receiver => 2 * (deposit : Int) - deposit

/-- [RD:1942:262 art. 1386] «il recedente perde la caparra data o deve restituire il doppio di quella che ha
    ricevuta» -/
def penitentialBalance (deposit : NatCents) (withdrawing : Party) : Int :=
  match withdrawing with
  | .giver => -(deposit : Int)
  | .receiver => 2 * (deposit : Int) - deposit

/-- The rule of the double is even-handed: it costs either party exactly one deposit, whether it breaks
    the contract or pays for the right to leave it. -/
theorem deposit_is_symmetric (d : NatCents) :
    confirmatoryBalance d .giver = -(d : Int) ∧ confirmatoryBalance d .receiver = d ∧
    ∀ p, penitentialBalance d p = confirmatoryBalance d p := by
  refine ⟨rfl, ?_, fun p => by cases p <;> rfl⟩
  simp only [confirmatoryBalance]; omega

/-- What the party not in breach can get: the deposit by withdrawing, or the damages proven under the
    general rules. [RD:1942:262 art. 1385] «Se pero' la parte che non e' inadempiente preferisce domandare
    l'esecuzione o la risoluzione del contratto, il risarcimento del danno e' regolato dalle norme
    generali.» -/
def bestWithDeposit (deposit provenDamage : NatCents) : NatCents := max deposit provenDamage

/-- For the same sum a deposit serves the innocent party better than a penalty: it never caps the
    damages. The two are worth the same only when the damage stays within the sum. -/
theorem deposit_beats_penalty (sum damage : NatCents) (delay : Bool) :
    (Penalty.due ⟨sum, false, delay⟩ damage ≤ bestWithDeposit sum damage) ∧
    (Penalty.due ⟨sum, false, delay⟩ damage = bestWithDeposit sum damage ↔ damage ≤ sum) := by
  simp only [Penalty.due, bestWithDeposit, Bool.false_eq_true, ite_false]
  dsimp only [NatCents] at *
  omega

/-- FINDING: the power to reduce an excessive sum is given in art. 1384 for the *penale* alone; artt. 1385
    and 1386 have none. For the same excessive sum the court can bring a penalty down to what is fair,
    and for a deposit these articles give it no such power. -/
theorem excessive_deposit_is_not_reducible (sum equitable : NatCents) (h : equitable < sum) :
    Penalty.reduced ⟨sum, false, false⟩ false true equitable = equitable ∧
    (confirmatoryBalance sum .giver).natAbs = sum := by
  constructor
  · simp only [Penalty.reduced, Bool.false_or, ite_true]
    dsimp only [NatCents] at *
    omega
  · simp [confirmatoryBalance]

end ItalianLaw.Civil.Contract
