import ItalianLaw.Core.Terms

/-!
# Intestate succession

Codice civile, artt. 565–586, with representation (467–469), renunciation (519–525) and the time limits
for acceptance (480–487). `Family` describes who survives the deceased, `division` gives every heir an
exact fraction, and `division_total` proves that the fractions add up to the whole estate for every
family. Shares are exact rationals.

    LEFT OUT RD:1942:262 480: limits for those called after others, if the earlier heirs lose what they acquired
    LEFT OUT RD:1942:262 487: inventory by one who holds no goods of the estate; if it is late he is a pure heir, or loses the right
    LEFT OUT RD:1942:262 521: gifts and legacies kept by the renouncer up to the disposable share, with artt. 551 and 552
    LEFT OUT RD:1942:262 540, 548, 584: rights of home, allowance of a spouse charged with the separation, putative spouse
    LEFT OUT L:2016:76 1: only the call of the civil partner to the succession (paragraph 21) is used
-/

namespace ItalianLaw.Family.IntestateSuccession

open ItalianLaw.Core

/-! ## Representation and division by stirpes -/

/-- A person with his or her issue. `comes` tells whether the person can and will accept; one who has died
    before the deceased, is unworthy or renounces does not come.
    [RD:1942:262 art. 467] «La rappresentazione fa subentrare i discendenti […] nel luogo e nel grado del loro
    ascendente, in tutti i casi in cui questi non puo' o non vuole accettare l'eredita' o il legato.»
    The issue of a person who comes takes nothing and need not be listed. -/
inductive Branch where
  | person (id : Nat) (comes : Bool) (issue : List Branch)

mutual
/-- Somebody of this stirps takes. -/
def Branch.live : Branch → Bool
  | .person _ comes issue => comes || anyLive issue
def anyLive : List Branch → Bool
  | [] => false
  | b :: bs => b.live || anyLive bs
end

def liveCount : List Branch → Nat
  | [] => 0
  | b :: bs => (if b.live then 1 else 0) + liveCount bs

theorem anyLive_iff (bs : List Branch) : anyLive bs = true ↔ 0 < liveCount bs := by
  induction bs with
  | nil => simp [anyLive, liveCount]
  | cons b bs ih => cases h : b.live <;> simp [anyLive, liveCount, h, ih]; omega

mutual
/-- [RD:1942:262 art. 469] «La rappresentazione ha luogo in infinito, siano uguali o disuguali il grado dei
    discendenti e il loro numero in ciascuna stirpe.» «Quando vi e' rappresentazione, la divisione si fa
    per stirpi. Se uno stipite ha prodotto piu' rami, la suddivisione avviene per stirpi anche in ciascun
    ramo, e per capi tra i membri del medesimo ramo.»
    Stirpes in which nobody comes are left out. -/
def Branch.divide : Branch → Rat → List (Nat × Rat)
  | .person id comes issue, q => if comes then [(id, q)] else divideEach issue (q / liveCount issue)
/-- `q` to every stirps in which somebody comes. -/
def divideEach : List Branch → Rat → List (Nat × Rat)
  | [], _ => []
  | b :: bs, q => (if b.live then b.divide q else []) ++ divideEach bs q
end

/-- Sum of the shares in a division. -/
def total {α : Type} (l : List (α × Rat)) : Rat := (l.map (·.2)).sum

theorem total_append {α : Type} (a b : List (α × Rat)) : total (a ++ b) = total a + total b := by
  simp [total, List.sum_append]

theorem total_single {α : Type} (a : α) (q : Rat) : total [(a, q)] = q := by
  simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; grind

theorem total_nil {α : Type} : total ([] : List (α × Rat)) = 0 := rfl

private theorem div_le_iff' (a b c : Rat) (h : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  rw [← Rat.not_lt, ← Rat.not_lt, Rat.lt_div_iff h]

private theorem mul_div_self' (n : Nat) (q : Rat) (h : 0 < n) : (n : Rat) * (q / n) = q := by
  have : (0 : Rat) < n := by exact_mod_cast h
  grind

mutual
/-- However the issue of a stirps is made up, the stirps as a whole receives exactly its share. -/
theorem Branch.divide_total : ∀ (b : Branch) (q : Rat), b.live = true → total (b.divide q) = q
  | .person id comes issue, q, h => by
      cases comes with
      | true => simp only [Branch.divide, ite_true, total_single]
      | false =>
          simp only [Branch.live, Bool.false_or] at h
          simp only [Branch.divide, Bool.false_eq_true, ite_false]
          rw [divideEach_total issue]
          exact mul_div_self' _ q ((anyLive_iff issue).mp h)
theorem divideEach_total : ∀ (bs : List Branch) (q : Rat),
    total (divideEach bs q) = (liveCount bs : Rat) * q
  | [], q => by simp [divideEach, total, liveCount]
  | b :: bs, q => by
      rw [divideEach, total_append, divideEach_total bs q]
      cases h : b.live with
      | true =>
          simp only [ite_true, liveCount, h, Rat.natCast_add]
          rw [Branch.divide_total b q h]; grind
      | false =>
          simp only [liveCount, h, total_nil, Bool.false_eq_true, ite_false, Nat.zero_add]; grind
end

/-- A line of `n` generations that do not come, with one living descendant at its end. -/
def distantIssue (id : Nat) : Nat → Branch
  | 0 => .person id true []
  | n + 1 => .person 0 false [distantIssue id n]

theorem distantIssue_live (id n : Nat) : (distantIssue id n).live = true := by
  induction n with
  | zero => simp [distantIssue, Branch.live]
  | succ n ih => simp [distantIssue, Branch.live, anyLive, ih]

theorem distantIssue_takes_all (id n : Nat) (q : Rat) : (distantIssue id n).divide q = [(id, q)] := by
  induction n generalizing q with
  | zero => simp [distantIssue, Branch.divide]
  | succ n ih =>
      have : q / ((1 : Nat) : Rat) = q := by grind
      simp only [distantIssue, Branch.divide, divideEach, liveCount, distantIssue_live, ite_true, ih,
        Bool.false_eq_true, ite_false, Nat.add_zero, this, List.append_nil]

/-! ## The family -/

/-- A relative who comes to the succession, with the degree of kinship (`Family/Kinship.lean`). -/
structure Relative where
  id : Nat
  degree : Nat
  deriving DecidableEq, Repr

/-- Who survives the deceased and comes to the succession.

    `spouse` is the entitled spouse. [RD:1942:262 art. 585] «Il coniuge cui non e' stata addebitata la
    separazione con sentenza passata in giudicato ha gli stessi diritti successori del coniuge non
    separato.» A spouse to whom the separation is charged is not entered. The survivor of a civil union
    is: [L:2016:76 art. 1] «si applicano le disposizioni previste dal capo III e dal capo X del titolo I,
    dal titolo II». A cohabitant is not an intestate heir.

    `children` are the deceased's children with their issue.
    [RD:1942:262 art. 468] «La rappresentazione ha luogo, nella linea retta, a favore dei discendenti dei
    figli, legittimati e adottivi, nonche' dei discendenti dei figli del defunto, e, nella linea
    collaterale, a favore dei discendenti dei fratelli e delle sorelle del defunto.»
    (FINDING, in the wording only: the text in force names the descendants of children twice. Two
    amendments of 2012 and 2013 replaced overlapping words of the older sentence.)

    `paternal` and `maternal` are the further ascendants of each line, `others` the relatives beyond the
    descendants of siblings. Not modelled: persons conceived but not born, and the life allowance of
    art. 580. -/
structure Family where
  spouse : Bool
  children : List Branch
  father : Option Nat
  mother : Option Nat
  paternal : List Relative
  maternal : List Relative
  fullSiblings : List Branch
  halfSiblings : List Branch
  others : List Relative

def Family.parents (f : Family) : List Nat := f.father.toList ++ f.mother.toList

/-- For how many parents the ascendants count beside siblings. [RD:1942:262 art. 571] «Se entrambi i
    genitori non possono o non vogliono venire alla successione e vi sono ulteriori ascendenti, a questi
    ultimi si devolve, nel modo determinato dall'articolo 569, la quota che sarebbe spettata a uno dei
    genitori in mancanza dell'altro.» -/
def Family.ascendantHeads (f : Family) : Nat :=
  if f.parents.length = 0 then (if f.paternal ++ f.maternal = [] then 0 else 1) else f.parents.length

/-- Siblings in units of half a share. [RD:1942:262 art. 570] «I fratelli e le sorelle unilaterali
    conseguono pero' la meta' della quota che conseguono i germani.» -/
def Family.siblingUnits (f : Family) : Nat := 2 * liveCount f.fullSiblings + liveCount f.halfSiblings

/-- [RD:1942:262 art. 572] «La successione non ha luogo tra i parenti oltre il sesto grado.» -/
def Family.callable (f : Family) : List Relative := f.others.filter (·.degree ≤ 6)

theorem ascendantHeads_le_two (f : Family) : f.ascendantHeads ≤ 2 := by
  unfold Family.ascendantHeads Family.parents
  cases f.father <;> cases f.mother <;> simp <;> split <;> omega

/-! ## The share of each class -/

def atLeast (floor x : Rat) : Rat := if x < floor then floor else x

/-- The part of `heads` parents beside siblings who count for `units` halves of a share.
    [RD:1942:262 art. 571] «tutti sono ammessi alla successione del medesimo per capi, purche' in nessun
    caso la quota, in cui succedono i genitori o uno di essi, sia minore della meta'. Se vi sono fratelli e
    sorelle unilaterali, ciascuno di essi consegue la meta' della quota che consegue ciascuno dei germani o
    dei genitori, salva in ogni caso la quota della meta' in favore di questi ultimi.» -/
def parentsPart (heads units : Nat) : Rat :=
  atLeast (1 / 2) ((2 * heads : Nat) / ((2 * heads : Nat) + units))

structure Portions where
  spouse : Rat := 0
  children : Rat := 0
  ascendants : Rat := 0
  siblings : Rat := 0
  others : Rat := 0
  state : Rat := 0
  deriving DecidableEq, Repr

def Portions.sum (p : Portions) : Rat :=
  p.spouse + p.children + p.ascendants + p.siblings + p.others + p.state

/-- The order of the classes and what each receives.

    [RD:1942:262 art. 566] «Al padre ed alla madre succedono i figli, in parti uguali.»
    [RD:1942:262 art. 581] «il coniuge ha diritto alla meta' dell'eredita', se alla successione concorre un
    solo figlio, e ad un terzo negli altri casi.»
    [RD:1942:262 art. 582] «Al coniuge sono devoluti i due terzi dell'eredita' se egli concorre con
    ascendenti […] o con fratelli e sorelle anche se unilaterali, ovvero con gli uni e con gli altri. In
    quest'ultimo caso la parte residua e' devoluta agli ascendenti, ai fratelli e alle sorelle, secondo le
    disposizioni dell'articolo 571, salvo in ogni caso agli ascendenti il diritto a un quarto della
    eredita'.»
    [RD:1942:262 art. 583] «In mancanza di figli […], di ascendenti, di fratelli o sorelle, al coniuge si
    devolve tutta l'eredita'.»
    [RD:1942:262 art. 572] «Se alcuno muore senza lasciare prole, ne' genitori, ne' altri ascendenti, ne'
    fratelli o sorelle o loro discendenti, la successione si apre a favore del parente o dei parenti
    prossimi, senza distinzione di linea.»
    [RD:1942:262 art. 586] «In mancanza di altri successibili, l'eredita' e' devoluta allo Stato.» -/
def portions (spouse : Bool) (children heads units others : Nat) : Portions :=
  if 0 < children then
    if spouse then
      if children = 1 then { spouse := 1 / 2, children := 1 / 2 }
      else { spouse := 1 / 3, children := 2 / 3 }
    else { children := 1 }
  else if 0 < heads ∧ 0 < units then
    if spouse then
      { spouse := 2 / 3
        ascendants := atLeast (1 / 4) (1 / 3 * parentsPart heads units)
        siblings := 1 / 3 - atLeast (1 / 4) (1 / 3 * parentsPart heads units) }
    else { ascendants := parentsPart heads units, siblings := 1 - parentsPart heads units }
  else if 0 < heads then
    if spouse then { spouse := 2 / 3, ascendants := 1 / 3 } else { ascendants := 1 }
  else if 0 < units then
    if spouse then { spouse := 2 / 3, siblings := 1 / 3 } else { siblings := 1 }
  else if spouse then { spouse := 1 }
  else if 0 < others then { others := 1 }
  else { state := 1 }

def Family.portions (f : Family) : Portions :=
  IntestateSuccession.portions f.spouse (liveCount f.children) f.ascendantHeads f.siblingUnits
    f.callable.length

theorem parentsPart_bounds (heads units : Nat) (h : 0 < heads) :
    1 / 2 ≤ parentsPart heads units ∧ parentsPart heads units ≤ 1 := by
  have h1 : (0 : Rat) < (2 * heads : Nat) := by exact_mod_cast (by omega : 0 < 2 * heads)
  have h2 : (0 : Rat) ≤ (units : Rat) := by exact_mod_cast Nat.zero_le units
  have h3 : ((2 * heads : Nat) : Rat) / ((2 * heads : Nat) + units) ≤ 1 := by
    rw [div_le_iff' _ _ _ (by grind)]; grind
  unfold parentsPart atLeast
  split <;> constructor <;> grind

/-- The classes together receive the whole estate, whoever survives. -/
theorem portions_sum (s : Bool) (c h u o : Nat) : (portions s c h u o).sum = 1 := by
  unfold portions
  repeat' split
  all_goals simp only [Portions.sum]; grind

/-- No class ever receives less than nothing. -/
theorem portions_nonneg (s : Bool) (c h u o : Nat) :
    let p := portions s c h u o
    0 ≤ p.spouse ∧ 0 ≤ p.children ∧ 0 ≤ p.ascendants ∧ 0 ≤ p.siblings ∧ 0 ≤ p.others ∧ 0 ≤ p.state := by
  intro p
  by_cases hh : 0 < h
  · have hb := parentsPart_bounds h u hh
    simp only [p, portions, atLeast]
    repeat' split
    all_goals grind
  · simp only [p, portions]
    repeat' split
    all_goals grind

/-! ## The share of each heir -/

inductive Heir where
  | spouse
  | person (id : Nat)
  | state
  deriving DecidableEq, Repr

def named (l : List (Nat × Rat)) : List (Heir × Rat) := l.map fun x => (.person x.1, x.2)

theorem named_total (l : List (Nat × Rat)) : total (named l) = total l := by
  simp [named, total, Function.comp_def]

/-- Equal shares by head. -/
def perHead (ids : List Nat) (q : Rat) : List (Nat × Rat) := ids.map fun i => (i, q / ids.length)

theorem total_const (ids : List Nat) (c : Rat) :
    total (ids.map fun i => (i, c)) = (ids.length : Rat) * c := by
  induction ids with
  | nil => simp [total]
  | cons a l ih =>
      simp only [total, List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add] at *
      rw [ih]; grind

theorem perHead_total (ids : List Nat) (q : Rat) (h : ids ≠ []) : total (perHead ids q) = q := by
  unfold perHead
  rw [total_const]
  exact mul_div_self' _ q (List.length_pos_iff.mpr h)

/-- The nearest relatives of a list. -/
def closest (rs : List Relative) : List Relative :=
  rs.filter fun r => rs.all fun s => decide (r.degree ≤ s.degree)

private theorem exists_nearest (rs : List Relative) (h : rs ≠ []) :
    ∃ r ∈ rs, ∀ s ∈ rs, r.degree ≤ s.degree := by
  induction rs with
  | nil => exact absurd rfl h
  | cons a l ih =>
      by_cases hl : l = []
      · exact ⟨a, by simp, by simp [hl]⟩
      · obtain ⟨r, hr, hm⟩ := ih hl
        by_cases hc : a.degree ≤ r.degree
        · refine ⟨a, by simp, fun s hs => ?_⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · exact Nat.le_refl _
          · exact Nat.le_trans hc (hm s hs)
        · refine ⟨r, by simp [hr], fun s hs => ?_⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · omega
          · exact hm s hs

theorem closest_ne_nil (rs : List Relative) (h : rs ≠ []) : closest rs ≠ [] := by
  obtain ⟨r, hr, hm⟩ := exists_nearest rs h
  exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hr, by simpa using hm⟩)

/-- [RD:1942:262 art. 569] «succedono per una meta' gli ascendenti della linea paterna e per l'altra meta'
    gli ascendenti della linea materna. Se pero' gli ascendenti non sono di eguale grado, l'eredita' e'
    devoluta al piu' vicino senza distinzione di linea.»
    Reading adopted: when only one line has ascendants of the nearest degree, they take everything. -/
def divideAscendants (paternal maternal : List Relative) (q : Rat) : List (Nat × Rat) :=
  let nearest := fun r : Relative => (paternal ++ maternal).all fun s => decide (r.degree ≤ s.degree)
  let p := (paternal.filter nearest).map (·.id)
  let m := (maternal.filter nearest).map (·.id)
  if p = [] ∨ m = [] then perHead (p ++ m) q else perHead p (q / 2) ++ perHead m (q / 2)

theorem divideAscendants_total (p m : List Relative) (q : Rat) (h : p ++ m ≠ []) :
    total (divideAscendants p m q) = q := by
  unfold divideAscendants
  dsimp only
  split
  · apply perHead_total
    rw [← List.map_append, ← List.filter_append]
    intro hn
    exact closest_ne_nil _ h (List.map_eq_nil_iff.mp hn)
  · next hn =>
      simp only [not_or] at hn
      rw [total_append, perHead_total _ _ hn.1, perHead_total _ _ hn.2]; grind

/-- Full siblings receive two units, half-siblings one. -/
def divideSiblings (full half : List Branch) (q : Rat) : List (Nat × Rat) :=
  let unit := q / ((2 * liveCount full + liveCount half : Nat) : Rat)
  divideEach full (2 * unit) ++ divideEach half unit

theorem divideSiblings_total (full half : List Branch) (q : Rat)
    (h : 0 < 2 * liveCount full + liveCount half) : total (divideSiblings full half q) = q := by
  unfold divideSiblings
  have hc := mul_div_self' _ q h
  simp only [total_append, divideEach_total]
  generalize q / ((2 * liveCount full + liveCount half : Nat) : Rat) = u at *
  simp only [Rat.natCast_add, Rat.natCast_mul] at hc
  grind

/-- Every heir with an exact fraction of the estate.
    [RD:1942:262 art. 568] «succedono il padre e la madre in eguali porzioni, o il genitore che
    sopravvive.» Children, siblings and their issue take by stirpes, the nearest other relatives by head. -/
def division (f : Family) : List (Heir × Rat) :=
  let p := f.portions
  (if f.spouse then [(.spouse, p.spouse)] else []) ++
  (if 0 < liveCount f.children then
    named (divideEach f.children (p.children / liveCount f.children)) else []) ++
  (if p.ascendants = 0 then [] else
    if f.parents = [] then named (divideAscendants f.paternal f.maternal p.ascendants)
    else named (perHead f.parents p.ascendants)) ++
  (if p.siblings = 0 then [] else named (divideSiblings f.fullSiblings f.halfSiblings p.siblings)) ++
  (if p.others = 0 then [] else named (perHead ((closest f.callable).map (·.id)) p.others)) ++
  (if p.state = 0 then [] else [(.state, p.state)])

private theorem portion_support (s : Bool) (c h u o : Nat) :
    let p := portions s c h u o
    (s = false → p.spouse = 0) ∧ (c = 0 → p.children = 0) ∧ (h = 0 → p.ascendants = 0) ∧
    (u = 0 → p.siblings = 0) ∧ (o = 0 → p.others = 0) := by
  intro p
  simp only [p, portions]
  repeat' split
  all_goals grind

/-- For every family configuration the fractions of the heirs add up to exactly one: nothing is left
    over and nothing is given twice. -/
theorem division_total (f : Family) : total (division f) = 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := portion_support f.spouse (liveCount f.children) f.ascendantHeads
    f.siblingUnits f.callable.length
  have hsum := portions_sum f.spouse (liveCount f.children) f.ascendantHeads f.siblingUnits
    f.callable.length
  change (f.portions).sum = 1 at hsum
  change f.spouse = false → f.portions.spouse = 0 at h1
  change liveCount f.children = 0 → f.portions.children = 0 at h2
  change f.ascendantHeads = 0 → f.portions.ascendants = 0 at h3
  change f.siblingUnits = 0 → f.portions.siblings = 0 at h4
  change f.callable.length = 0 → f.portions.others = 0 at h5
  unfold division
  dsimp only
  generalize f.portions = p at *
  have a1 : total (if f.spouse then [(Heir.spouse, p.spouse)] else []) = p.spouse := by
    cases hs : f.spouse with
    | true => exact total_single _ _
    | false => rw [h1 hs]; rfl
  have a2 : total (if 0 < liveCount f.children then
      named (divideEach f.children (p.children / liveCount f.children)) else []) = p.children := by
    split
    · next h => rw [named_total, divideEach_total]; exact mul_div_self' _ _ h
    · next h => rw [h2 (by omega)]; simp [total]
  have a3 : total (if p.ascendants = 0 then [] else
      if f.parents = [] then named (divideAscendants f.paternal f.maternal p.ascendants)
      else named (perHead f.parents p.ascendants)) = p.ascendants := by
    split
    · next h => rw [h]; simp [total]
    · next h =>
        split
        · next hp =>
            rw [named_total]
            apply divideAscendants_total
            intro hn
            exact h (h3 (by simp [Family.ascendantHeads, hp, hn]))
        · next hp => rw [named_total]; exact perHead_total _ _ hp
  have a4 : total (if p.siblings = 0 then [] else
      named (divideSiblings f.fullSiblings f.halfSiblings p.siblings)) = p.siblings := by
    split
    · next h => rw [h]; simp [total]
    · next h =>
        rw [named_total]
        apply divideSiblings_total
        rcases Nat.eq_zero_or_pos f.siblingUnits with h0 | h0
        · exact absurd (h4 h0) h
        · exact h0
  have a5 : total (if p.others = 0 then [] else
      named (perHead ((closest f.callable).map (·.id)) p.others)) = p.others := by
    split
    · next h => rw [h]; simp [total]
    · next h =>
        rw [named_total]
        apply perHead_total
        have : f.callable ≠ [] := fun hn => h (h5 (by simp [hn]))
        simpa using closest_ne_nil _ this
  have a6 : total (if p.state = 0 then [] else [(Heir.state, p.state)]) = p.state := by
    split
    · next h => rw [h]; simp [total]
    · exact total_single _ _
  simp only [total_append, a1, a2, a3, a4, a5, a6]
  exact hsum

/-! ## Parents, siblings and the spouse -/

/-- The guarantee of one half is what the parents get as soon as the siblings count for as many units as
    they do. With one parent a single full sibling is enough. -/
theorem parents_floor_iff (heads units : Nat) (h : 0 < heads) :
    parentsPart heads units = 1 / 2 ↔ 2 * heads ≤ units := by
  have h1 : (0 : Rat) < (2 * heads : Nat) := by exact_mod_cast (by omega : 0 < 2 * heads)
  have h2 : (0 : Rat) ≤ (units : Rat) := by exact_mod_cast Nat.zero_le units
  have h4 : 2 * heads ≤ units ↔ ((2 * heads : Nat) : Rat) ≤ (units : Rat) := by
    exact_mod_cast Iff.rfl
  rw [h4]
  unfold parentsPart atLeast
  generalize ((2 * heads : Nat) : Rat) = a at *
  have key : a / (a + units) * (a + units) = a := by grind
  have low : a / (a + units) < 1 / 2 ↔ a < 1 / 2 * (a + units) := Rat.div_lt_iff (by grind)
  constructor
  · split
    · next hlt => intro _; have := low.mp hlt; grind
    · intro he; rw [he] at key; grind
  · intro hle
    split
    · rfl
    · next hn =>
        have := (div_le_iff' a (a + units) (1 / 2) (by grind)).mpr (by grind)
        grind

/-- Art. 571 says that a half-sibling receives half of what each parent receives, and also that
    the parents never receive less than half of the estate. One parent beside three or more half-siblings
    (and nobody else) cannot have both: with three, half of the parent's 1/2 is 1/4, and three times
    1/4 exceeds what is left. The article settles it: the guarantee wins, [RD:1942:262 art. 571] «salva in ogni caso la quota della
    meta' in favore di questi ultimi», and the proportion to the parent is given up. -/
theorem half_sibling_proportion_fails :
    parentsPart 1 3 = 1 / 2 ∧ (1 - parentsPart 1 3) / 3 ≠ parentsPart 1 3 / 2 := by decide +kernel

/-- FINDING: beside a spouse, ascendants and siblings are to share the remaining third
    [RD:1942:262 art. 582] «secondo le disposizioni dell'articolo 571», but the guaranteed quarter
    overrides those proportions in every case except one: two parents and a single half-sibling, where the
    ascendants get 4/15. In all other families the siblings together get exactly 1/12. -/
theorem quarter_overrides_proportions (heads units o : Nat) (h1 : 0 < heads) (h2 : heads ≤ 2)
    (hu : 0 < units) :
    let p := portions true 0 heads units o
    (heads = 2 ∧ units = 1 ∧ p.ascendants = 4 / 15 ∧ p.siblings = 1 / 15) ∨
    (¬ (heads = 2 ∧ units = 1) ∧ p.ascendants = 1 / 4 ∧ p.siblings = 1 / 12) := by
  intro p
  by_cases hx : heads = 2 ∧ units = 1
  · obtain ⟨rfl, rfl⟩ := hx
    left
    have e : parentsPart 2 1 = 4 / 5 := by decide +kernel
    simp only [p, portions, e, atLeast]
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> simp <;> grind
  · right
    refine ⟨hx, ?_⟩
    have a : 6 * units ≥ 4 * heads := by omega
    have b : ((4 * heads : Nat) : Rat) ≤ ((6 * units : Nat) : Rat) := by exact_mod_cast a
    have c : (0 : Rat) < (heads : Rat) := by exact_mod_cast h1
    have d : (0 : Rat) < (units : Rat) := by exact_mod_cast hu
    have e : parentsPart heads units ≤ 3 / 4 := by
      unfold parentsPart atLeast
      split
      · grind
      · rw [div_le_iff' _ _ _ (by simp only [Rat.natCast_mul]; grind)]
        simp only [Rat.natCast_mul] at *
        grind
    have g : atLeast (1 / 4) (1 / 3 * parentsPart heads units) = 1 / 4 := by
      unfold atLeast; split <;> grind
    simp only [p, portions, h1, hu, and_self, ite_true, Nat.lt_irrefl, ite_false, g]
    constructor <;> grind

/-- The spouse never receives less than one third, and only children bring the share below two thirds. -/
theorem spouse_share_at_least (c h u o : Nat) :
    1 / 3 ≤ (portions true c h u o).spouse ∧ (c = 0 → 2 / 3 ≤ (portions true c h u o).spouse) := by
  unfold portions
  repeat' split
  all_goals first | contradiction | (constructor <;> grind)

/-- FINDING: representation has no limit of degree while the call of other relatives ends at the sixth.
    A descendant of a brother or sister any number of generations down, `2 + n` degrees away and for
    `n ≥ 5` not recognized as kin by art. 77, takes everything and excludes an uncle in the third
    degree. -/
theorem distant_issue_excludes_uncle (n id uncle : Nat) :
    division ⟨false, [], none, none, [], [], [distantIssue id n], [], [⟨uncle, 3⟩]⟩ =
      [(.person id, 1)] := by
  have e1 : (2 : Rat) * (1 / ((2 * 1 + 0 : Nat) : Rat)) = 1 := by decide +kernel
  simp [division, Family.portions, portions, Family.ascendantHeads, Family.siblingUnits, liveCount,
    Family.parents, distantIssue_live, divideSiblings, divideEach, distantIssue_takes_all, named]
  grind

/-! ## Renunciation -/

/-- [RD:1942:262 art. 521] «Chi rinunzia all'eredita' e' considerato come se non vi fosse mai stato
    chiamato.» Share of the spouse when, of `n + 1` children, one renounces and leaves no issue: the
    division is made anew with `n` children. This is the reading that `division` follows. -/
def spouseAfterRenunciation (n heads units : Nat) : Rat := (portions true n heads units 0).spouse

/-- [RD:1942:262 art. 522] «Nelle successioni legittime la parte di colui che rinunzia si accresce a coloro
    che avrebbero concorso col rinunziante, salvo il diritto di rappresentazione e salvo il disposto dell'ultimo
    comma dell'art. 571. Se il rinunziante e' solo, l'eredita' si devolve a coloro ai quali spetterebbe nel caso che
    egli mancasse.» The same share if the vacant part goes to all who concur, the spouse included. In which
    proportions they take it the article does not say; assumed here: in that of their shares. -/
def spouseByAccretion (n : Nat) : Rat :=
  let before := portions true (n + 1) 0 0 0
  let vacant := before.children / ((n + 1 : Nat) : Rat)
  before.spouse / (1 - vacant)

/-- FINDING: artt. 521 and 522 can be read so that they disagree. They agree if only the other children are held to
    concur with the renouncer, or if a child counts as alone when no other child is there; neither is said. Otherwise, with a spouse and one child of three renouncing, the spouse has 1/3
    if the renouncer is taken never to have been called, and 3/7 if the vacant share accrues to all who
    concur. With an only child renouncing while a parent of the deceased lives, the spouse has 2/3 under
    the first rule, the parent coming in for the rest, and everything under the second. With two
    children the rules agree. -/
theorem renunciation_rules_disagree :
    spouseAfterRenunciation 2 0 0 = 1 / 3 ∧ spouseByAccretion 2 = 3 / 7 ∧
    spouseAfterRenunciation 0 1 0 = 2 / 3 ∧ spouseByAccretion 0 = 1 ∧
    spouseAfterRenunciation 1 0 0 = spouseByAccretion 1 := by decide +kernel

/-! ## Adopted children -/

inductive Adoption where
  | minor
  | adult
  deriving DecidableEq, Repr

/-- Kinship with the adopter's relatives. [RD:1942:262 art. 74] «Il vincolo di parentela non sorge nei casi
    di adozione di persone maggiori di eta'», and it does in the others. -/
def Adoption.kinOfAdoptersFamily (a : Adoption) : Bool := a == .minor

/-- [RD:1942:262 art. 567] «I figli adottivi sono estranei alla successione dei parenti dell'adottante.»
    The words make no distinction. -/
def Adoption.strangerToSuccession (_ : Adoption) : Bool := true

/-- FINDING: art. 567 does not fit art. 74 as rewritten in 2012. A child adopted as a minor is a
    relative of the adopter's family, whom art. 572 calls to the succession, and at the same time a
    stranger to it under art. 567. The rules agree for adults only. No provision
    says which of the two gives way for minors; whoever lists the relatives in a `Family` must choose. -/
theorem adoption_rules_collide (a : Adoption) :
    (a.kinOfAdoptersFamily = true ∧ a.strangerToSuccession = true) ↔ a = .minor := by
  cases a <;> decide

/-! ## Time limits for acceptance -/

/-- [RD:1942:262 art. 480] «Il diritto di accettare l'eredita' si prescrive in dieci anni. Il termine decorre
    dal giorno dell'apertura della successione». `start` is another day in the cases of a conditional
    institution or of filiation established in court. -/
def acceptanceLimit (start : Date) : Date := civilExpiry start (.years 10)

/-- [RD:1942:262 art. 485] «deve fare l'inventario entro tre mesi dal giorno dell'apertura della successione
    o della notizia della devoluta eredita'.» Without an extension, see `silentPossessor`. -/
def inventoryLimit (start : Date) : Date := plainExpiry start (.months 3)

/-- [RD:1942:262 art. 485] «un termine di quaranta giorni da quello del compimento dell'inventario medesimo,
    per deliberare se accetta o rinunzia all'eredita'.» -/
def deliberationLimit (inventoryDone : Date) : Date := plainExpiry inventoryDone (.days 40)

inductive Standing where
  | called         -- may still accept or renounce
  | pureHeir       -- *erede puro e semplice*, liable without limit
  | rightLost
  deriving DecidableEq, Repr

/-- Standing on `today` of one called who holds goods of the estate and has declared nothing.
    `extended` is the later limit for the inventory set by the court, if any: [RD:1942:262 art. 485] «una
    proroga che, salvo gravi circostanze, non deve eccedere i tre mesi».
    [RD:1942:262 art. 485] «Trascorso tale termine senza che l'inventario sia stato compiuto, il chiamato
    all'eredita' e' considerato erede puro e semplice.» «Trascorso questo termine senza che abbia
    deliberato, e' considerato erede puro e semplice.» -/
def silentPossessor (start : Date) (extended inventoryDone : Option Date) (today : Date) : Standing :=
  let due := extended.getD (inventoryLimit start)
  let limit := match inventoryDone with
    | some d => if d ≤ due then deliberationLimit d else due
    | none => due
  if today ≤ limit then .called else .pureHeir

/-- Standing of one called who holds nothing. `fixed` is a limit set by the court.
    [RD:1942:262 art. 481] «Trascorso questo termine senza che abbia fatto la dichiarazione, il chiamato
    perde il diritto di accettare.» -/
def silentOutsider (start : Date) (fixed : Option Date) (today : Date) : Standing :=
  let limit := match fixed with
    | some d => Date.min d (acceptanceLimit start)
    | none => acceptanceLimit start
  if today ≤ limit then .called else .rightLost

/-- Silence has opposite effects: it makes the holder of goods an heir with all the debts, and it never
    makes the other one an heir. -/
theorem silence_has_opposite_effects (start today : Date) (x i f : Option Date) :
    silentPossessor start x i today ≠ .rightLost ∧ silentOutsider start f today ≠ .pureHeir := by
  constructor
  · unfold silentPossessor; dsimp only; repeat' split
    all_goals decide
  · unfold silentOutsider; dsimp only; repeat' split
    all_goals decide

/-- A death on 30 November 2025. The holder of goods has until 28 February 2026, the other until 30
    November 2035; a completed inventory gives the holder forty days from its end. With an extension to 28 May 2026
    an inventory completed on 4 May still gives them; without it the holder is by then an heir. -/
theorem acceptance_example :
    inventoryLimit ⟨2025, 11, 30⟩ = ⟨2026, 2, 28⟩ ∧ acceptanceLimit ⟨2025, 11, 30⟩ = ⟨2035, 11, 30⟩ ∧
    silentPossessor ⟨2025, 11, 30⟩ none none ⟨2026, 3, 2⟩ = .pureHeir ∧
    silentPossessor ⟨2025, 11, 30⟩ none (some ⟨2026, 2, 20⟩) ⟨2026, 3, 2⟩ = .called ∧
    silentPossessor ⟨2025, 11, 30⟩ (some ⟨2026, 5, 28⟩) (some ⟨2026, 5, 4⟩) ⟨2026, 6, 10⟩ = .called ∧
    silentPossessor ⟨2025, 11, 30⟩ none (some ⟨2026, 5, 4⟩) ⟨2026, 6, 10⟩ = .pureHeir ∧
    silentOutsider ⟨2025, 11, 30⟩ none ⟨2026, 3, 2⟩ = .called := by decide +kernel

/-- [RD:1942:262 art. 525] «Fino a che il diritto di accettare l'eredita' non e' prescritto contro i chiamati
    che vi hanno rinunziato, questi possono sempre accettarla, se non e' gia' stata acquistata da altro
    dei chiamati». -/
def mayRevokeRenunciation (start today : Date) (acquiredByOther : Bool) : Prop :=
  today ≤ acceptanceLimit start ∧ acquiredByOther = false

/-- [RD:1942:262 art. 524] «Il diritto dei creditori si prescrive in cinque anni dalla rinunzia.» -/
def creditorsLimit (renounced : Date) : Date := civilExpiry renounced (.years 5)

end ItalianLaw.Family.IntestateSuccession
