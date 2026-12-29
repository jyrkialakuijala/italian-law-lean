/-!
# Kinship and affinity

Codice civile, artt. 74–78. Kinship is computed on an explicit pedigree: `parents x` lists the persons
who are parents of `x` in law, by birth in or out of marriage or by adoption as a minor. Everything else,
the lines, the degrees and the limit of the sixth degree, follows from it.
-/

namespace ItalianLaw.Family.Kinship

/-! ## Paths and degrees -/

/-- A way from one relative to the other: `up` generations from the first to the common ancestor
    (*stipite comune*), then `down` generations to the second. -/
structure Path where
  up : Nat
  down : Nat
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 75] «Sono parenti in linea retta le persone di cui l'una discende dall'altra; in
    linea collaterale quelle che, pur avendo uno stipite comune, non discendono l'una dall'altra.» -/
def Path.direct (p : Path) : Prop := p.up = 0 ∨ p.down = 0

/-- [RD:1942:262 art. 76] «Nella linea retta si computano altrettanti gradi quante sono le generazioni,
    escluso lo stipite. Nella linea collaterale i gradi si computano dalle generazioni, salendo da uno
    dei parenti fino allo stipite comune e da questo discendendo all'altro parente, sempre restando
    escluso lo stipite.» Leaving out the common ancestor means counting steps, not persons. -/
def Path.degree (p : Path) : Nat := p.up + p.down

/-- The number of persons on the path, both ends and the common ancestor included. -/
def Path.persons (p : Path) : Nat := p.up + p.down + 1

/-- The same relation seen from the other relative. -/
def Path.reverse (p : Path) : Path := ⟨p.down, p.up⟩

instance (p : Path) : Decidable p.direct := inferInstanceAs (Decidable (_ ∨ _))

/-- Leaving out the *stipite* is one person fewer, in both lines. -/
theorem degree_excludes_ancestor (p : Path) : p.degree = p.persons - 1 := rfl

theorem degree_reverse (p : Path) : p.reverse.degree = p.degree := Nat.add_comm ..

/-- There is no first degree in the collateral line. -/
theorem collateral_from_second (p : Path) (h : ¬ p.direct) : 2 ≤ p.degree := by
  unfold Path.direct at h; unfold Path.degree; omega

/-- In the second degree the collateral relatives are the siblings and no one else. -/
theorem second_collateral_is_sibling (p : Path) (h : ¬ p.direct) (k : p.degree = 2) : p = ⟨1, 1⟩ := by
  obtain ⟨u, d⟩ := p
  simp only [Path.direct, Path.degree, Path.mk.injEq] at *; omega

/-- In the third they are uncle or aunt with nephew or niece. The degree alone does not tell which. -/
theorem third_collateral_is_uncle (p : Path) (h : ¬ p.direct) (k : p.degree = 3) :
    p = ⟨1, 2⟩ ∨ p = ⟨2, 1⟩ := by
  obtain ⟨u, d⟩ := p
  simp only [Path.direct, Path.degree, Path.mk.injEq] at *; omega

/-- [RD:1942:262 art. 77] «La legge non riconosce il vincolo di parentela oltre il sesto grado, salvo che
    per alcuni effetti specialmente determinati.» -/
def recognized (degree : Nat) : Prop := degree ≤ 6

instance (n : Nat) : Decidable (recognized n) := inferInstanceAs (Decidable (_ ≤ _))

/-! ## The family tree -/

/-- Persons are numbered. [RD:1942:262 art. 74] «La parentela e' il vincolo tra le persone che discendono
    da uno stesso stipite, sia nel caso in cui la filiazione e' avvenuta all'interno del matrimonio, sia
    nel caso in cui e' avvenuta al di fuori di esso, sia nel caso in cui il figlio e' adottivo. Il vincolo
    di parentela non sorge nei casi di adozione di persone maggiori di eta', di cui agli articoli 291 e
    seguenti.» So `parents` holds filiation in and out of marriage and the adoption of minors alike, and
    the adoption of an adult must not be entered. -/
structure Pedigree where
  parents : Nat → List Nat

/-- Ancestors exactly `k` generations above `x`. -/
def Pedigree.above (t : Pedigree) : Nat → Nat → List Nat
  | 0, x => [x]
  | k + 1, x => (t.parents x).flatMap (t.above k)

/-- `x` and `y` descend from a common ancestor along the path `p`. -/
def Pedigree.joinedBy (t : Pedigree) (p : Path) (x y : Nat) : Prop :=
  ∃ s, s ∈ t.above p.up x ∧ s ∈ t.above p.down y

/-- A tie of `n` degrees: some path of that length joins the two. -/
def Pedigree.tie (t : Pedigree) (n : Nat) (x y : Nat) : Prop :=
  ∃ p : Path, p.degree = n ∧ t.joinedBy p x y

/-- Kin in the eyes of the law. -/
def Pedigree.kin (t : Pedigree) (x y : Nat) : Prop :=
  x ≠ y ∧ ∃ n, recognized n ∧ t.tie n x y

theorem tie_symm (t : Pedigree) (n x y : Nat) (h : t.tie n x y) : t.tie n y x := by
  obtain ⟨p, hp, s, hx, hy⟩ := h
  exact ⟨p.reverse, by rw [degree_reverse, hp], s, hy, hx⟩

theorem kin_symm (t : Pedigree) (x y : Nat) (h : t.kin x y) : t.kin y x := by
  obtain ⟨hne, n, hn, ht⟩ := h
  exact ⟨hne.symm, n, hn, tie_symm t n x y ht⟩

/-- Each generation adds one degree: a child of `x` is one degree further from the relatives of `x`. -/
theorem child_adds_one (t : Pedigree) (n x y c : Nat) (hc : x ∈ t.parents c) (h : t.tie n x y) :
    t.tie (n + 1) c y := by
  obtain ⟨p, hp, s, hx, hy⟩ := h
  refine ⟨⟨p.up + 1, p.down⟩, ?_, s, ?_, hy⟩
  · unfold Path.degree at *; simp only; omega
  · exact List.mem_flatMap.mpr ⟨x, hc, hx⟩

/-- Children of the same parent are kin of the second degree, whether they share one parent or two. -/
theorem siblings_second_degree (t : Pedigree) (a b p : Nat) (ha : p ∈ t.parents a)
    (hb : p ∈ t.parents b) : t.tie 2 a b :=
  ⟨⟨1, 1⟩, rfl, p, by simp [Pedigree.above, ha], by simp [Pedigree.above, hb]⟩

/-- Children of siblings, first cousins, are kin of the fourth degree. -/
theorem cousins_fourth_degree (t : Pedigree) (a b p : Nat) (ha : p ∈ t.parents a)
    (hb : p ∈ t.parents b) (c d : Nat) (hc : a ∈ t.parents c) (hd : b ∈ t.parents d) : t.tie 4 c d :=
  tie_symm _ _ _ _ (child_adds_one t 3 b c d hd
    (tie_symm _ _ _ _ (child_adds_one t 2 a b c hc (siblings_second_degree t a b p ha hb))))

/-! ## The degree as a number -/

/-- The paths of `n` degrees. -/
def pathsOfDegree (n : Nat) : List Path := (List.range (n + 1)).map fun u => ⟨u, n - u⟩

theorem mem_pathsOfDegree (n : Nat) (p : Path) : p ∈ pathsOfDegree n ↔ p.degree = n := by
  obtain ⟨u, d⟩ := p
  simp only [pathsOfDegree, List.mem_map, List.mem_range, Path.mk.injEq, Path.degree]
  constructor
  · rintro ⟨a, h1, h2, h3⟩; omega
  · intro h; exact ⟨u, by omega, rfl, by omega⟩

def Pedigree.joins (t : Pedigree) (x y : Nat) (p : Path) : Bool :=
  (t.above p.up x).any fun s => (t.above p.down y).contains s

theorem joins_iff (t : Pedigree) (x y : Nat) (p : Path) : t.joins x y p = true ↔ t.joinedBy p x y := by
  simp [Pedigree.joins, Pedigree.joinedBy, List.any_eq_true]

def Pedigree.tied (t : Pedigree) (x y n : Nat) : Bool := (pathsOfDegree n).any (t.joins x y)

theorem tied_iff (t : Pedigree) (x y n : Nat) : t.tied x y n = true ↔ t.tie n x y := by
  simp only [Pedigree.tied, List.any_eq_true, mem_pathsOfDegree, joins_iff, Pedigree.tie]

/-- The degree of kinship, `none` where the law recognizes none.

    Reading adopted: when two persons are joined by more than one path (their ancestors were kin to each
    other), the shortest counts. Art. 76 speaks of one common ancestor and does not settle the case. -/
def Pedigree.degree (t : Pedigree) (x y : Nat) : Option Nat := (List.range 7).find? (t.tied x y)

theorem degree_recognized (t : Pedigree) (x y n : Nat) (h : t.degree x y = some n) :
    recognized n ∧ t.tie n x y := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  exact ⟨by unfold recognized; have := List.mem_range.mp h1; omega, (tied_iff ..).mp h2⟩

/-- The search is complete: a degree is found exactly when some recognized tie exists. -/
theorem degree_isSome_iff (t : Pedigree) (x y : Nat) :
    (t.degree x y).isSome = true ↔ ∃ n, recognized n ∧ t.tie n x y := by
  simp only [Pedigree.degree, List.find?_isSome, List.mem_range, tied_iff, recognized]
  constructor
  · rintro ⟨n, h, k⟩; exact ⟨n, by omega, k⟩
  · rintro ⟨n, h, k⟩; exact ⟨n, by omega, k⟩

/-- Both relatives count the same degree. -/
theorem degree_symm (t : Pedigree) (x y : Nat) : t.degree x y = t.degree y x := by
  have h : t.tied x y = t.tied y x := by
    funext n
    rw [Bool.eq_iff_iff, tied_iff, tied_iff]
    exact ⟨tie_symm t n x y, tie_symm t n y x⟩
  simp [Pedigree.degree, h]

/-! ## A worked family

    1 and 2 are the parents of 3 and 4; 2 has also 5 with another man. 6 is the child of 3 and 20,
    7 the child of 4, and so on down two lines. -/

def sample : Pedigree := ⟨fun
  | 3 => [1, 2] | 4 => [1, 2] | 5 => [2, 21]
  | 6 => [3, 20] | 7 => [4]
  | 8 => [6] | 9 => [7]
  | 10 => [8]
  | _ => []⟩

/-- Siblings, half-siblings, uncle, first cousins, second cousins. The child of a second cousin is in
    the seventh degree, no longer kin. -/
theorem sample_degrees :
    sample.degree 3 4 = some 2 ∧ sample.degree 3 5 = some 2 ∧ sample.degree 6 4 = some 3 ∧
    sample.degree 6 7 = some 4 ∧ sample.degree 8 9 = some 6 ∧ sample.degree 10 9 = none := by decide

/-- Kinship does not pass on: the parents 3 and 20 are both kin of their child and not of each other. -/
theorem kinship_not_transitive :
    sample.degree 3 6 = some 1 ∧ sample.degree 6 20 = some 1 ∧ sample.degree 3 20 = none := by decide

/-- A line of descent without end, each person the child of the one before. -/
def line : Pedigree := ⟨fun | 0 => [] | n + 1 => [n]⟩

theorem line_above (k x : Nat) : line.above k (x + k) = [x] := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : x + (k + 1) = (x + k) + 1 := by omega
      rw [h]
      simp [Pedigree.above, line]
      exact ih

/-- Art. 77 does not name the direct line, while other rules reckon with it without end, such as [RD:1942:262 art. 251] «un vincolo di parentela in linea retta all'infinito». Without
    such a rule art. 77 leaves an ancestor seven generations up outside kinship although the tie exists;
    the special rules are among those for which art. 77 makes room: [RD:1942:262 art. 77] «salvo che per alcuni
    effetti specialmente determinati». -/
theorem direct_line_is_cut_too : line.tie 7 0 7 ∧ line.degree 0 7 = none :=
  ⟨⟨⟨0, 7⟩, rfl, 0, by simp [Pedigree.above], by
    show 0 ∈ line.above 7 7
    rw [show line.above 7 7 = [0] from line_above 7 0]; exact List.mem_singleton_self 0⟩, by decide⟩

/-- Two ties at once: 32 is the child of 30 and of 30's daughter 31, so 31 is both parent and half-sibling
    of 32. The shortest path rules. -/
theorem double_tie :
    let t : Pedigree := ⟨fun | 31 => [30] | 32 => [30, 31] | _ => []⟩
    t.tied 31 32 1 = true ∧ t.tied 31 32 2 = true ∧ t.degree 31 32 = some 1 := by decide

/-! ## Affinity -/

/-- [RD:1942:262 art. 78] «L'affinita' e' il vincolo tra un coniuge e i parenti dell'altro coniuge. Nella
    linea e nel grado in cui taluno e' parente d'uno dei coniugi, egli e' affine dell'altro coniuge.»
    The degree in which `z` is an affine of the spouse of `spouse`. -/
def Pedigree.affinity (t : Pedigree) (spouse z : Nat) : Option Nat :=
  if spouse = z then none else t.degree spouse z

/-- Reasons why the marriage that created the affinity is over. -/
inductive Ending where
  | death
  | nullity
  | divorce
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 78] «L'affinita' non cessa per la morte, anche senza prole, del coniuge da cui deriva,
    salvo che per alcuni effetti specialmente determinati. Cessa se il matrimonio e' dichiarato nullo,
    salvi gli effetti di cui all'art. 87, n. 4.» The article says nothing of divorce, hence `none`: its
    text does not decide. -/
def affinitySurvives : Ending → Option Bool
  | .death => some true
  | .nullity => some false
  | .divorce => none

/-- An affine keeps the degree of the kin: a spouse's parent is in the first degree, a spouse's sibling in
    the second. -/
theorem affinity_degree (t : Pedigree) (spouse z : Nat) (h : spouse ≠ z) :
    t.affinity spouse z = t.degree spouse z := by simp [Pedigree.affinity, h]

/-- The limit of the sixth degree passes to affinity. -/
theorem affinity_recognized (t : Pedigree) (s z n : Nat) (h : t.affinity s z = some n) :
    recognized n := by
  unfold Pedigree.affinity at h
  split at h
  · cases h
  · exact (degree_recognized t s z n h).1

/-- Affines of affines are strangers. 3 and 4 are siblings, 20 is married to 3 and 22 to 4: 20 is an
    affine of 4, but 20 and 22 are neither kin nor affines, through either marriage. -/
theorem affinity_does_not_chain :
    sample.affinity 3 4 = some 2 ∧ sample.degree 20 22 = none ∧
    sample.affinity 3 22 = none ∧ sample.affinity 4 20 = none := by decide

end ItalianLaw.Family.Kinship
