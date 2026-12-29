import ItalianLaw.Family.IntestateSuccession

/-!
# Forced heirship

Codice civile, artt. 536–564: the reserved shares (*legittima*), the disposable share, the notional mass
of art. 556, reduction of wills and gifts, and the reform of artt. 561–563 by L. 182/2025.
Amounts are exact rationals in one unit of money, so that no rounding rule has to be invented.

    LEFT OUT RD:1942:262 537: the opening words yield to art. 542, a spouse beside children, which `reserve` contains
    LEFT OUT RD:1942:262 563: gifts of movables, with art. 2690, and what the donee owes in money when a buyer keeps the thing
    LEFT OUT RD:1942:262 564: gifts and legacies to the ascendant represented; a dispensation does not harm earlier donees
    LEFT OUT RD:1942:262 2652: every claim other than that for reduction (nos. 1 and 8)
    LEFT OUT L:2025:182 44: the new texts are cited from the Code; of the transitional rule only the dates and the notices
-/

namespace ItalianLaw.Family.ForcedHeirship

open ItalianLaw.Core
open ItalianLaw.Family.IntestateSuccession (portions Portions parentsPart parentsPart_bounds atLeast)

/-! ## The reserved shares -/

structure Reserve where
  spouse : Rat := 0
  children : Rat := 0
  ascendants : Rat := 0
  deriving DecidableEq, Repr

def Reserve.sum (r : Reserve) : Rat := r.spouse + r.children + r.ascendants

/-- Shares reserved to the *legittimari*, by class.

    [RD:1942:262 art. 537] «se il genitore lascia un figlio solo, […] a questi e' riservata la meta' del
    patrimonio. Se i figli sono piu', e' loro riservata la quota dei due terzi, da dividersi in parti uguali
    tra tutti i figli […]»
    [RD:1942:262 art. 538] «Se chi muore non lascia figli […], ma ascendenti […], a favore di questi e' riservato un
    terzo del patrimonio, salvo quanto disposto dall'articolo 544.»
    [RD:1942:262 art. 540] «A favore del coniuge e' riservata la meta' del patrimonio dell'altro coniuge,
    salve le disposizioni dell'articolo 542 per il caso di concorso con i figli.»
    [RD:1942:262 art. 542] «Se chi muore lascia, oltre al coniuge, un solo figlio, […] a quest'ultimo e'
    riservato un terzo del patrimonio ed un altro terzo spetta al coniuge. Quando i figli […], sono piu' di uno,
    ad essi e' complessivamente riservata la meta' del patrimonio e al coniuge spetta un quarto del
    patrimonio del defunto.»
    [RD:1942:262 art. 544] «Quando chi muore non lascia figli, ma ascendenti […] e il coniuge, a quest'ultimo e'
    riservata la meta' del patrimonio, ed agli ascendenti un quarto.»

    `children` counts the stirpes: [RD:1942:262 art. 536] «A favore dei discendenti dei figli […], i quali
    vengono alla successione in luogo di questi, la legge riserva gli stessi diritti che sono riservati ai
    figli […].» Siblings have no reserve.
    Not modelled: whether a *legittimario* who renounces still counts for the size of the reserve. The
    statute does not say, so the caller decides whom to count. The rights of habitation and use of art. 540
    are not valued. -/
def reserve (spouse : Bool) (children : Nat) (ascendants : Bool) : Reserve :=
  if children = 0 then
    match spouse, ascendants with
    | true, true => { spouse := 1 / 2, ascendants := 1 / 4 }
    | true, false => { spouse := 1 / 2 }
    | false, true => { ascendants := 1 / 3 }
    | false, false => {}
  else if children = 1 then
    if spouse then { spouse := 1 / 3, children := 1 / 3 } else { children := 1 / 2 }
  else if spouse then { spouse := 1 / 4, children := 1 / 2 } else { children := 2 / 3 }

/-- *Porzione disponibile*: what the deceased could freely give away, as a fraction of the mass. -/
def disposable (spouse : Bool) (children : Nat) (ascendants : Bool) : Rat :=
  if children = 0 then
    match spouse, ascendants with
    | true, true => 1 / 4
    | true, false => 1 / 2
    | false, true => 2 / 3
    | false, false => 1
  else if children = 1 then (if spouse then 1 / 3 else 1 / 2)
  else if spouse then 1 / 4 else 1 / 3

/-- Reserved and disposable shares make the whole in every family. -/
theorem reserve_add_disposable (s : Bool) (n : Nat) (a : Bool) :
    (reserve s n a).sum + disposable s n a = 1 := by
  unfold reserve disposable
  cases s <;> cases a <;> (repeat' split) <;> simp_all [Reserve.sum] <;> grind

/-- At least a quarter can always be given away freely, and never more than two thirds once there is a
    *legittimario*. -/
theorem disposable_bounds (s : Bool) (n : Nat) (a : Bool) :
    1 / 4 ≤ disposable s n a ∧ ((s = true ∨ n ≠ 0 ∨ a = true) → disposable s n a ≤ 2 / 3) := by
  unfold disposable
  cases s <;> cases a <;> (repeat' split) <;> simp_all <;> grind

/-- A further child, after the first, never enlarges the disposable share. -/
theorem disposable_antitone_children (s : Bool) (n : Nat) (a : Bool) (h : 0 < n) :
    disposable s (n + 1) a ≤ disposable s n a := by
  unfold disposable
  cases s <;> (repeat' split) <;> first | omega | grind

/-- FINDING: the birth of a first child can enlarge the disposable share. A testator with a spouse and a
    living parent may dispose of 1/4; with a spouse, a parent and one child, of 1/3, because the child
    excludes the parent. It drops back to 1/4 with the second child. -/
theorem first_child_enlarges_disposable :
    disposable true 0 true = 1 / 4 ∧ disposable true 1 true = 1 / 3 ∧ disposable true 2 true = 1 / 4 := by
  decide +kernel

/-- The reserve of the spouse falls from 1/2 to 1/3 to 1/4 as children are added, and stays there. -/
theorem spouse_reserve (n : Nat) (a : Bool) :
    (reserve true n a).spouse = if n = 0 then 1 / 2 else if n = 1 then 1 / 3 else 1 / 4 := by
  unfold reserve
  cases a <;> (repeat' split) <;> simp_all

/-! ## Intestate shares against reserved shares -/

/-- The intestate share of every class of *legittimari* is at least its reserved share, for every family
    (`heads` parents or ascendants, siblings counting for `units`). Hence an estate without will and
    without gifts never violates a reserve. -/
theorem intestate_covers_reserve (s : Bool) (c heads units o : Nat) :
    let p := portions s c heads units o
    let r := reserve s c (decide (0 < heads))
    r.spouse ≤ p.spouse ∧ r.children ≤ p.children ∧ r.ascendants ≤ p.ascendants := by
  intro p r
  by_cases hh : 0 < heads
  · have hb := parentsPart_bounds heads units hh
    have hq : 1 / 4 ≤ atLeast (1 / 4) (1 / 3 * parentsPart heads units) := by
      unfold atLeast; split <;> grind
    simp only [p, r, portions, reserve, hh, decide_true]
    generalize atLeast (1 / 4) (1 / 3 * parentsPart heads units) = y at *
    generalize parentsPart heads units = x at *
    cases s <;> (repeat' split) <;> grind
  · simp only [p, r, portions, reserve, hh, decide_false]
    cases s <;> (repeat' split) <;> grind

/-- FINDING: the margin is zero in one group of families, a spouse with ascendants and siblings (other than
    two parents with one half-sibling). There the ascendants inherit exactly their reserve, so that after
    any gift in life their share of what is left falls short of it. Before the gift is reduced, art. 553 makes up the
    reserve from the shares of the siblings, who have none. -/
theorem ascendants_without_margin (heads units o : Nat) (h1 : 0 < heads) (h2 : heads ≤ 2)
    (hu : 0 < units) (hx : ¬ (heads = 2 ∧ units = 1)) :
    (portions true 0 heads units o).ascendants = (reserve true 0 true).ascendants := by
  rcases IntestateSuccession.quarter_overrides_proportions heads units o h1 h2 hu with h | h
  · exact absurd ⟨h.1, h.2.1⟩ hx
  · rw [h.2.1]; decide +kernel

/-! ## The mass and the effect of gifts -/

/-- What there is at death. All amounts are values at the opening of the succession.
    [RD:1942:262 art. 556] «si forma una massa di tutti i beni che appartenevano al defunto al tempo della
    morte, detraendone i debiti. Si riuniscono quindi fittiziamente i beni di cui sia stato disposto a
    titolo di donazione». -/
structure Estate where
  assets : Rat
  debts : Rat
  gifts : Rat

def nonneg (x : Rat) : Rat := if x < 0 then 0 else x

/-- What the heirs find after the debts. -/
def Estate.net (e : Estate) : Rat := nonneg (e.assets - e.debts)

/-- The mass on which the shares are computed.
    Reading adopted: the debts are deducted from what is left at death only, in the order of the article,
    and do not eat into the gifts when they exceed it. -/
def Estate.mass (e : Estate) : Rat := e.net + e.gifts

/-- The order matters for an insolvent estate only. There the literal order protects the *legittimari*:
    the reserve is still computed on the full value of the gifts. -/
theorem mass_of_insolvent (e : Estate) (h : e.assets < e.debts) :
    e.mass = e.gifts ∧ (e.assets + e.gifts) - e.debts < e.mass := by
  unfold Estate.mass Estate.net nonneg
  constructor <;> split <;> grind

/-- Exact exception to `intestate_covers_reserve`: with gifts, an intestate share `i` of the net estate
    falls short of the reserved share `r` of the mass just when `r · gifts` exceeds `(i − r) · net`. This is
    when art. 553 cuts the shares of those who have no reserve. -/
theorem intestate_shortfall_iff (e : Estate) (i r : Rat) :
    i * e.net < r * e.mass ↔ (i - r) * e.net < r * e.gifts := by
  unfold Estate.mass; constructor <;> intro h <;> grind

/-- An only child without a surviving spouse is safe while the gifts do not exceed what is left. -/
theorem only_child_margin (e : Estate) :
    (portions false 1 0 0 0).children * e.net < (reserve false 1 false).children * e.mass ↔
      e.net < e.gifts := by
  have h1 : (portions false 1 0 0 0).children = 1 := by decide +kernel
  have h2 : (reserve false 1 false).children = 1 / 2 := by decide +kernel
  rw [h1, h2]; unfold Estate.mass
  constructor <;> intro h <;> grind

/-! ## Reduction -/

/-- What the *legittimari* lack of their reserve when `left` is what they receive.
    [RD:1942:262 art. 564] «deve imputare alla sua porzione legittima le donazioni e i legati a lui fatti,
    salvo che ne sia stato espressamente dispensato»: such gifts and legacies belong to `left`. -/
def shortfall (reserved mass left : Rat) : Rat := nonneg (reserved * mass - left)

/-- [RD:1942:262 art. 555] «Le donazioni non si riducono se non dopo esaurito il valore dei beni di cui e'
    stato disposto per testamento.» The part of the shortfall borne by the will. -/
def fromWill (lack willed : Rat) : Rat := if lack ≤ willed then lack else willed

/-- [RD:1942:262 art. 558] «La riduzione delle disposizioni testamentarie avviene proporzionalmente, senza
    distinguere tra eredi e legatari.» What is taken from a disposition of the value `v`. Not modelled: the
    preference that a testator may declare. -/
def cutOfDisposition (lack willed v : Rat) : Rat := fromWill lack willed * (v / willed)

/-- [RD:1942:262 art. 559] «Le donazioni si riducono cominciando dall'ultima e risalendo via via alle
    anteriori.» The gifts are listed from the latest to the earliest; the result is what is taken from
    each. -/
def cutGifts : Rat → List Rat → List Rat
  | _, [] => []
  | lack, g :: gs => (if lack ≤ g then lack else g) :: cutGifts (if lack ≤ g then 0 else lack - g) gs

private theorem sum_mul (l : List Rat) (c : Rat) : (l.map (c * ·)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

/-- The cuts of the testamentary dispositions add up to the part the will bears. -/
theorem cutOfDisposition_sum (lack : Rat) (ds : List Rat) (h : ds.sum ≠ 0) :
    (ds.map (cutOfDisposition lack ds.sum)).sum = fromWill lack ds.sum := by
  have : cutOfDisposition lack ds.sum = ((fromWill lack ds.sum / ds.sum) * ·) := by
    funext v; unfold cutOfDisposition; grind
  rw [this, sum_mul]; grind

private theorem sum_nonneg (l : List Rat) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have h1 := h a (by simp)
      have h2 := ih fun x hx => h x (by simp [hx])
      simp only [List.sum_cons]; grind

/-- The gifts yield the shortfall when they are worth enough, else everything. -/
theorem cutGifts_sum (lack : Rat) (gs : List Rat) (h0 : 0 ≤ lack) (h : ∀ g ∈ gs, 0 ≤ g) :
    (cutGifts lack gs).sum = if lack ≤ gs.sum then lack else gs.sum := by
  induction gs generalizing lack with
  | nil => simp only [cutGifts, List.sum_nil]; grind
  | cons g gs ih =>
      have hg := h g (by simp)
      have ht : ∀ x ∈ gs, 0 ≤ x := fun x hx => h x (by simp [hx])
      have hs := sum_nonneg gs ht
      simp only [cutGifts, List.sum_cons]
      by_cases hc : lack ≤ g
      · simp only [hc, ite_true]; rw [ih 0 (by grind) ht]; grind
      · simp only [hc, ite_false]; rw [ih (lack - g) (by grind) ht]; grind

private theorem cutGifts_zero (gs : List Rat) (h : ∀ g ∈ gs, 0 ≤ g) :
    ∀ c ∈ cutGifts 0 gs, c = 0 := by
  induction gs with
  | nil => simp [cutGifts]
  | cons g gs ih =>
      have hg := h g (by simp)
      simp only [cutGifts, hg, ite_true, List.mem_cons]
      rintro c (hc | hc)
      · exact hc
      · exact ih (fun x hx => h x (by simp [hx])) c hc

/-- Earlier gifts are safe as long as the latest covers what is lacking. -/
theorem earlier_gifts_safe (lack g : Rat) (gs : List Rat) (h : lack ≤ g) (hn : ∀ x ∈ gs, 0 ≤ x) :
    ∃ rest, cutGifts lack (g :: gs) = lack :: rest ∧ ∀ c ∈ rest, c = 0 :=
  ⟨cutGifts 0 gs, by simp [cutGifts, h], cutGifts_zero gs hn⟩

/-- Reduction always suffices. Whatever the will and the gifts give to others, taking the shortfall first
    from the will and then from the gifts recovers all of it, and afterwards the *legittimari* have at
    least their reserve. If anything was lacking, the others are left with exactly the disposable share of
    the mass. -/
theorem reduction_restores_reserve (net willed reserved : Rat) (gifts : List Rat)
    (h1 : 0 ≤ willed) (h2 : willed ≤ net) (h3 : reserved ≤ 1) (hg : ∀ g ∈ gifts, 0 ≤ g) :
    let mass := net + gifts.sum
    let lack := shortfall reserved mass (net - willed)
    let taken := fromWill lack willed + (cutGifts (lack - fromWill lack willed) gifts).sum
    taken = lack ∧ reserved * mass ≤ net - willed + taken ∧
      (0 < lack → willed + gifts.sum - taken = (1 - reserved) * mass) := by
  intro mass lack taken
  have hG := sum_nonneg gifts hg
  have hm : 0 ≤ mass := by simp only [mass]; grind
  have hr : reserved * mass ≤ 1 * mass := Rat.mul_le_mul_of_nonneg_right h3 hm
  have hl : 0 ≤ lack ∧ lack ≤ willed + gifts.sum ∧ reserved * mass - (net - willed) ≤ lack ∧
      (0 < lack → lack = reserved * mass - (net - willed)) := by
    simp only [lack, shortfall, nonneg]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> grind
  have hw : 0 ≤ lack - fromWill lack willed := by unfold fromWill; split <;> grind
  have ht : taken = lack := by
    simp only [taken]
    rw [cutGifts_sum _ _ hw hg]
    unfold fromWill; repeat' split
    all_goals grind
  refine ⟨ht, by rw [ht]; grind, fun hp => ?_⟩
  have := hl.2.2.2 hp
  rw [ht, this]; simp only [mass]; grind

/-- An estate of 100 left entirely to a friend, after gifts of 80 (first) and 60 (last), with a spouse and
    two children: the mass is 240 and 180 are reserved. The friend loses all 100, the last donee 60 and
    the first donee 20. The others keep 60, a quarter of 240. -/
theorem reduction_example :
    let r := (reserve true 2 false).sum
    let lack := shortfall r (100 + 140) 0
    lack = 180 ∧ fromWill lack 100 = 100 ∧ cutGifts 80 [60, 80] = [60, 20] := by decide +kernel

/-- Who may ask for the reduction of gifts and legacies. [RD:1942:262 art. 564] «Il legittimario che non ha
    accettato l'eredita' col beneficio d'inventario non puo' chiedere la riduzione delle donazioni e dei
    legati, salvo che le donazioni e i legati siano stati fatti a persone chiamate come coeredi, ancorche'
    abbiano rinunziato all'eredita'. Questa disposizione non si applica all'erede che ha accettato col beneficio
    d'inventario e che ne e' decaduto.» So `withInventory` includes one who has lost the benefit since. -/
def mayClaimAgainst (withInventory recipientIsCoheir : Bool) : Bool := withInventory || recipientIsCoheir

inductive LandOutcome where
  | separatePart
  | leaveWholeInEstate
  | keepWholeAndPay
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 560] «Se la separazione non puo' farsi comodamente e il legatario o il donatario ha
    nell'immobile un'eccedenza maggiore del quarto della porzione disponibile, l'immobile si deve lasciare
    per intero nell'eredita', salvo il diritto di conseguire il valore della porzione disponibile. Se
    l'eccedenza non supera il quarto, il legatario o il donatario puo' ritenere tutto l'immobile,
    compensando in danaro i legittimari.» The recipient may keep, and need not.
    Not modelled: [RD:1942:262 art. 560] «Il legatario o il donatario che e' legittimario puo' ritenere tutto l'immobile,
    purche' il valore di esso non superi l'importo della porzione disponibile e della quota che gli spetta come
    legittimario.» -/
def landOutcome (divisible : Bool) (excess disposableValue : Nat) : LandOutcome :=
  if divisible then .separatePart
  else if disposableValue < 4 * excess then .leaveWholeInEstate else .keepWholeAndPay

/-- When nothing was disposable, a recipient who is not himself a *legittimario* cannot keep land that is hard to divide. -/
theorem no_disposable_no_land (excess : Nat) (h : 0 < excess) :
    landOutcome false excess 0 = .leaveWholeInEstate := by
  simp [landOutcome]; omega

/-! ## The reform of 2025: gifts and third parties -/

/-- A donee who cannot pay, after the thing has perished through him or his successors, or in the cases of artt. 561
    and 563 in which third persons keep their rights. The claims against him remain. [RD:1942:262 art. 562] «il valore della donazione che non si puo' recuperare dal
    donatario si detrae dalla massa ereditaria». -/
def massAfterInsolvency (mass lost : Rat) : Rat := mass - lost

/-- The loss is shared: the reserve bears its fraction of it and the disposable share the rest. -/
theorem insolvency_loss_is_shared (s : Bool) (n : Nat) (a : Bool) (mass lost : Rat) :
    (reserve s n a).sum * mass - (reserve s n a).sum * massAfterInsolvency mass lost
      = (reserve s n a).sum * lost ∧
    disposable s n a * mass - disposable s n a * massAfterInsolvency mass lost
      = lost - (reserve s n a).sum * lost := by
  have h := reserve_add_disposable s n a
  unfold massAfterInsolvency
  generalize (reserve s n a).sum = r at *
  have : disposable s n a = 1 - r := by grind
  rw [this]; constructor <;> grind

/-- Entry into force of L. 182/2025. -/
def reformInForce : Date := ⟨2025, 12, 18⟩

inductive Regime where
  | former
  | reformed
  deriving DecidableEq, Repr

/-- Which version of artt. 561–563 governs a succession opened on `opened`, seen from `today`.

    [L:2025:182 art. 44] «si applicano alle successioni aperte dopo la data di entrata in vigore della
    presente legge. Alle successioni aperte in data anteriore, i medesimi articoli continuano ad applicarsi
    nel testo previgente»; without notice and registration of a claim or opposition within six months the
    new text applies [L:2025:182 art. 44] «anche alle successioni aperte in data anteriore a quella di
    entrata in vigore della presente legge, decorsi sei mesi dalla sua entrata in vigore».

    `noticeInTime`: a claim for reduction, or an opposition to the gift, was served and registered within
    the six months, or an opposition had been before. `none`: no sentence applies. -/
def regime (opened today : Date) (noticeInTime : Bool) : Option Regime :=
  if reformInForce < opened then some .reformed
  else if opened < reformInForce then
    if noticeInTime then some .former
    else if reformInForce.addMonths 6 < today then some .reformed else some .former
  else none

/-- FINDING: the transitional rule forgets one day. It speaks of successions opened after the date of entry
    into force and of those opened before it; a person who died on 18 December 2025 itself falls under
    neither sentence, whatever was served and whenever one looks. -/
theorem reform_misses_a_day (today : Date) (n : Bool) :
    regime reformInForce today n = none ∧
    ∀ d, regime d today n = none → d.toEpochDays = reformInForce.toEpochDays := by
  constructor
  · have : ¬ reformInForce < reformInForce := by decide
    simp [regime, this]
  · intro d h
    unfold regime at h
    have a : reformInForce < d ↔ reformInForce.toEpochDays < d.toEpochDays := Iff.rfl
    have b : d < reformInForce ↔ d.toEpochDays < reformInForce.toEpochDays := Iff.rfl
    by_cases ha : reformInForce < d
    · simp [ha] at h
    · by_cases hb : d < reformInForce
      · simp only [ha, hb, ite_false, ite_true] at h
        repeat' split at h
        all_goals simp at h
      · rw [a] at ha; rw [b] at hb; omega

/-- A buyer for value from the donee, reformed text. [RD:1942:262 art. 563] «La riduzione della donazione,
    salvo il disposto del numero 1) del primo comma dell'articolo 2652, non pregiudica i terzi ai quali il
    donatario ha alienato gli immobili donati». [RD:1942:262 art. 2652] «Le sentenze che accolgono tali
    domande non pregiudicano i diritti acquistati dai terzi in base a un atto trascritto o iscritto
    anteriormente alla trascrizione della domanda». -/
def buyerFromDoneeSafe (purchaseRegistered claimRegistered : Date) : Prop :=
  purchaseRegistered < claimRegistered

/-- A buyer for value from an heir or legatee. [RD:1942:262 art. 2652] «Se la trascrizione e' eseguita dopo
    tre anni dall'apertura della successione, la sentenza che accoglie la domanda non pregiudica i terzi
    che hanno acquistato a titolo oneroso diritti dall'erede o dal legatario in base a un atto trascritto o
    iscritto anteriormente alla trascrizione della domanda». -/
def buyerFromHeirSafe (opened purchaseRegistered claimRegistered : Date) : Prop :=
  opened.addYears 3 < claimRegistered ∧ purchaseRegistered < claimRegistered

instance (p c : Date) : Decidable (buyerFromDoneeSafe p c) := inferInstanceAs (Decidable (_ < _))
instance (o p c : Date) : Decidable (buyerFromHeirSafe o p c) := inferInstanceAs (Decidable (_ ∧ _))

/-- FINDING: under the reformed text goods that came from a gift are safer to buy than goods inherited under
    a will. The buyer from a donee is protected whenever the buyer from an heir or legatee is, and also
    against a claim registered in the first three years, when the latter is not. -/
theorem donee_buyer_safer (o p c : Date) :
    (buyerFromHeirSafe o p c → buyerFromDoneeSafe p c) ∧
    (buyerFromDoneeSafe p c ∧ ¬ buyerFromHeirSafe o p c ↔ p < c ∧ ¬ o.addYears 3 < c) := by
  unfold buyerFromHeirSafe buyerFromDoneeSafe
  constructor
  · exact fun h => h.2
  · constructor
    · rintro ⟨h, k⟩; exact ⟨h, fun x => k ⟨x, h⟩⟩
    · rintro ⟨h, k⟩; exact ⟨h, fun x => k x.1⟩

end ItalianLaw.Family.ForcedHeirship
