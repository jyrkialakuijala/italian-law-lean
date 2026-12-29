/-!
# Sources of law: rank, citations, conflict between norms

The hierarchy of Italian sources: Constitution and constitutional laws, European Union law, acts with
the force of law, government regulations, ministerial regulations, custom (artt. 1, 3, 4, 8 of the
*disposizioni sulla legge in generale* placed before the Civil Code; art. 117 Cost.;
art. 17 L. 400/1988).
-/

namespace ItalianLaw.Core

/-- Rank of a source; the lower number prevails (*lex superior*). -/
inductive Rank where
  | constitutional       -- Costituzione, leggi costituzionali
  | europeanUnion        -- regulations and directly effective norms of the Union
  | primary              -- legge, decreto legislativo, decreto-legge
  | governmentRegulation -- regolamento governativo (D.P.R.)
  | ministerialRegulation-- regolamento ministeriale
  | custom               -- usi
  deriving DecidableEq, Repr

def Rank.level : Rank → Nat
  | .constitutional => 0
  | .europeanUnion => 1
  | .primary => 2
  | .governmentRegulation => 3
  | .ministerialRegulation => 4
  | .custom => 5

/-- Kinds of act in Normattiva that the formalized modules cite. -/
inductive Kind where
  | constitution | constitutionalLaw | law | legislativeDecree | decreeLaw | royalDecree
  | royalDecreeLaw | presidentialDecree | ministerialDecree
  deriving DecidableEq, Repr

def Kind.rank : Kind → Rank
  | .constitution | .constitutionalLaw => .constitutional
  | .law | .legislativeDecree | .decreeLaw | .royalDecreeLaw => .primary
  -- The codes were approved by royal decree under delegation and have the force of law; other royal
  -- decrees are regulations. A citation to one of those must not rely on this function.
  | .royalDecree => .primary
  | .presidentialDecree => .governmentRegulation
  | .ministerialDecree => .ministerialRegulation

/-- A norm as a party to a conflict: rank, day of entry into force (days since 1970-01-01), and
    whether it is special with respect to the other one, which is a legal assessment. -/
structure Norm where
  rank : Rank
  since : Int
  special : Bool := false
  deriving DecidableEq, Repr

/-- `prevails a b`: `a` displaces `b`. First the rank decides; at equal rank the special norm, even an
    older one (*lex posterior generalis non derogat legi priori speciali*); then the later norm
    (art. 15 *disposizioni sulla legge in generale*). -/
def prevails (a b : Norm) : Bool :=
  if a.rank.level < b.rank.level then true
  else if b.rank.level < a.rank.level then false
  else if a.special != b.special then a.special
  else decide (b.since < a.since)

theorem prevails_asymm (a b : Norm) (h : prevails a b = true) : prevails b a = false := by
  unfold prevails at *
  by_cases h1 : a.rank.level < b.rank.level
  · have : ¬ b.rank.level < a.rank.level := by omega
    simp [h1, this]
  · by_cases h2 : b.rank.level < a.rank.level
    · simp [h1, h2] at h
    · cases ha : a.special <;> cases hb : b.special <;> simp_all <;> omega

/-- No conflict stays undecided between norms of different rank. -/
theorem prevails_total_of_rank (a b : Norm) (h : a.rank.level ≠ b.rank.level) :
    prevails a b = true ∨ prevails b a = true := by
  unfold prevails
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left; simp [h]
  · right; simp [h]

/-- *Lex superior*: a later or more special norm of lower rank never prevails. -/
theorem lex_superior (a b : Norm) (h : a.rank.level < b.rank.level) : prevails b a = false :=
  prevails_asymm a b (by simp [prevails, h])

end ItalianLaw.Core
