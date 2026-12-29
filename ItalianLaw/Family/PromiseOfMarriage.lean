import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Promise of marriage

What an engagement binds to: not to the marriage, not to what was agreed for the case that it does not take place; only
to give gifts back and, if the promise had one of the forms of the law, to make good some expenses. Both claims within a
year.

    COVERS RD:1942:262 79-81

Not said by these articles, and so not modelled: whether the heirs of a dead party may claim the gifts, and what follows
if neither a refusal nor a death can be dated.
-/

namespace ItalianLaw.Family.PromiseOfMarriage

open ItalianLaw.Core

/-! ## No duty to marry, no penalty -/

/-- What the parties to an engagement may have written down. -/
inductive Clause where
  /-- To contract the marriage. -/
  | toMarry
  /-- Something to be paid, given or done if the marriage does not take place: a penalty, a forfeit. -/
  | ifNotFulfilled
  deriving DecidableEq, Repr

/-- Whether the promise binds to it.
    [RD:1942:262 art. 79] «La promessa di matrimonio non obbliga a contrarlo ne' ad eseguire cio' che si fosse convenuto
    per il caso di non adempimento.» -/
def Clause.binds : Clause → Bool
  | .toMarry | .ifNotFulfilled => false

/-! ## Gifts -/

/-- Why the marriage was not contracted, with the day from which the year runs. -/
inductive Failure where
  | refusal (day : Date)
  | death (day : Date)
  /-- Neither of the two events named by art. 80. -/
  | other
  deriving DecidableEq, Repr

/-- Last day to claim the gifts; `none`: the text names no starting day.
    [RD:1942:262 art. 80] «La domanda non e' proponibile dopo un anno dal giorno in cui s'e' avuto il rifiuto di celebrare
    il matrimonio o dal giorno della morte di uno dei promittenti.» Whether a last day that is a holiday is put off is
    not said (`Core.plainExpiry`). -/
def Failure.giftsUntil : Failure → Option Date
  | .refusal day | .death day => some (plainExpiry day (.years 1))
  | .other => none

/-- Whether one party may ask on `claim` for a gift back; `none` if the text or a missing assessment leaves it open.
    `becauseOfPromise`: the gift was made on account of the promise. The article asks for no form of the promise, and does
    not look at who refused or why.
    [RD:1942:262 art. 80] «Il promittente puo' domandare la restituzione dei doni fatti a causa della promessa di
    matrimonio, se questo non e' stato contratto.» -/
def giftReturned (married : Bool) (becauseOfPromise : Finding) (failure : Failure) (claim : Date) : Option Bool :=
  if married then some false
  else match becauseOfPromise with
    | .denied => some false
    | .unassessed => none
    | .established => failure.giftsUntil.map fun last => decide (claim ≤ last)

/-- After the marriage nothing is given back under this article. -/
theorem married_keep_gifts (b : Finding) (f : Failure) (d : Date) : giftReturned true b f d = some false := rfl

/-- The year is the same after a refusal and after a death. -/
theorem death_like_refusal (b : Finding) (day claim : Date) :
    giftReturned false b (.death day) claim = giftReturned false b (.refusal day) claim := rfl

/-! ## Damages -/

/-- How the promise was made. -/
inductive Form where
  | oral
  | privateWriting
  | publicDeed
  /-- It results from the request for the publication of the banns. -/
  | banns
  deriving DecidableEq, Repr

structure Promise where
  form : Form
  /-- Each promised to the other. -/
  exchanged : Bool
  /-- The promisor is of age, or a minor admitted to marriage under art. 84. -/
  capable : Bool
  deriving DecidableEq, Repr

/-- Whether a promise can lead to damages at all.
    [RD:1942:262 art. 81] «La promessa di matrimonio fatta vicendevolmente per atto pubblico o per scrittura privata da una
    persona maggiore di eta' o dal minore ammesso a contrarre matrimonio a norma dell'articolo 84, oppure risultante dalla
    richiesta della pubblicazione» -/
def Promise.qualified (p : Promise) : Bool :=
  p.form = .banns || (p.exchanged && p.capable && (p.form = .privateWriting || p.form = .publicDeed))

/-- What the party asked for damages did. -/
inductive Conduct where
  /-- Refused to marry. `justReason`: for a just reason, for a court to assess. -/
  | refused (justReason : Finding)
  /-- The other party refused; `gaveReason`: this party gave a just reason for it by its own fault. -/
  | wasRefused (gaveReason : Finding)
  deriving DecidableEq, Repr

/-- Whether the conduct obliges to compensate; `none` while the assessment is missing.
    [RD:1942:262 art. 81] «obbliga il promittente che senza giusto motivo ricusi di eseguirla a risarcire il danno
    cagionato all'altra parte», «Lo stesso risarcimento e' dovuto dal promittente che con la propria colpa ha dato giusto
    motivo al rifiuto dell'altro.» -/
def Conduct.liable : Conduct → Option Bool
  | .refused justReason => justReason.decide false true
  | .wasRefused gaveReason => gaveReason.decide true false

/-- Last day to claim damages.
    [RD:1942:262 art. 81] «La domanda non e' proponibile dopo un anno dal giorno del rifiuto di celebrare il matrimonio.»
    A death is not named here. -/
def damagesUntil (refusal : Date) : Date := plainExpiry refusal (.years 1)

/-- What can be claimed.
    `expenses`, `obligations`: spent and undertaken because of the promise.
    `suitable`: the limit up to which they correspond to the condition of the parties, for a court to set.
    [RD:1942:262 art. 81] «per le spese fatte e per le obbligazioni contratte a causa di quella promessa. Il danno e'
    risarcito entro il limite in cui le spese e le obbligazioni corrispondono alla condizione delle parti.» -/
def damages (p : Promise) (c : Conduct) (expenses obligations suitable : NatCents) (refusal claim : Date) :
    Option NatCents :=
  if !p.qualified || !decide (claim ≤ damagesUntil refusal) then some 0
  else c.liable.map fun l => if l then min (expenses + obligations) suitable else 0

/-- Whatever was agreed or suffered, no more is owed than what was spent and undertaken, nor more than what suits the
    condition of the parties. -/
theorem damages_bounded (p : Promise) (c : Conduct) (e o s : NatCents) (r d : Date) (x : NatCents)
    (h : damages p c e o s r d = some x) : x ≤ e + o ∧ x ≤ s := by
  unfold damages at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · cases hl : c.liable with
    | none => simp [hl] at h
    | some l =>
      cases l <;> simp [hl] at h <;> subst h
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-- An engagement by word alone gives no damages under art. 81, whoever broke it, but the gifts go back all the same: the two articles
    ask for different things. -/
theorem oral_promise (c : Conduct) (e o s : NatCents) (day claim : Date) (m k : Bool)
    (h : claim ≤ plainExpiry day (.years 1)) :
    damages ⟨.oral, m, k⟩ c e o s day claim = some 0 ∧
    giftReturned false .established (.refusal day) claim = some true := by
  constructor
  · simp [damages, Promise.qualified]
  · simp [giftReturned, Failure.giftsUntil, h]

/-- The one who refuses with a just reason owes nothing, and is owed the damages if the other gave that reason by its own
    fault. -/
theorem just_refusal_turns_the_debt :
    (Conduct.refused .established).liable = some false ∧ (Conduct.wasRefused .established).liable = some true :=
  ⟨rfl, rfl⟩

/-- A refusal on 10 May 2026: claims until 10 May 2027. -/
theorem year_example :
    damagesUntil ⟨2026, 5, 10⟩ = ⟨2027, 5, 10⟩ ∧
    (Failure.refusal ⟨2026, 5, 10⟩).giftsUntil = some ⟨2027, 5, 10⟩ := by decide

end ItalianLaw.Family.PromiseOfMarriage
