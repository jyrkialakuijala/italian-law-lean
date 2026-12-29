import ItalianLaw.Core.Money
import ItalianLaw.Core.Time

/-!
# Municipalities: councils, elections, terms of office, dissolution, distress

*Testo unico degli enti locali* (D.Lgs. 267/2000). Council sizes are those of art. 37 as reduced by
L. 191/2009, art. 2(184), and by L. 56/2014, art. 1(135). Votes are data; which votes are valid is not
examined. Not modelled: provinces and metropolitan cities, preference votes, gender rules of the lists, ties
between candidates for mayor, seats won by a list with too few candidates (art. 73(8)).

    LEFT OUT L:2014:56 1: only paragraph 135 (councils up to 10,000 inhabitants) is used; metropolitan cities, provinces, unions and mergers of municipalities
    LEFT OUT DLGS:2000:267 243-bis: only the length of the plan is modelled; its procedure, its content apart from paragraph 6(c), the measures of paragraphs 8 and 9 and the loans beyond the limit of art. 204 (paragraphs 8(g), 9(d), 9-bis) are not
-/

namespace ItalianLaw.Public.LocalGovernment

open ItalianLaw.Core

/-! ## Size of the council -/

/-- Councillors besides the mayor.
    [DLGS:2000:267 art. 37] «da 60 membri nei comuni con popolazione superiore ad un milione di abitanti»,
    «da 50 membri nei comuni con popolazione superiore a 500.000 abitanti», «da 46 membri nei comuni con
    popolazione superiore a 250.000 abitanti», «da 40 membri nei comuni con popolazione superiore a 100.000
    abitanti o che, pur avendo popolazione inferiore, siano capoluoghi di provincia», «da 30 membri nei
    comuni con popolazione superiore a 30.000 abitanti», «da 20 membri nei comuni con popolazione superiore
    a 10.000 abitanti», «da 16 membri nei comuni con popolazione superiore a 3.000 abitanti», «da 12 membri
    negli altri comuni» -/
def councillorsBefore (provincialCapital : Bool) (population : Nat) : Nat :=
  if 1000000 < population then 60
  else if 500000 < population then 50
  else if 250000 < population then 46
  else if 100000 < population ∨ provincialCapital then 40
  else if 30000 < population then 30
  else if 10000 < population then 20
  else if 3000 < population then 16
  else 12

/-- The number in force. Art. 2(184) of L. 191/2009 cuts the numbers by a fifth and rounds the cut up; the
    mayor is not counted. For small municipalities a later law sets the number itself:
    [L:2014:56 art. 1] «per i comuni con popolazione fino a 3.000 abitanti, il consiglio comunale e'
    composto, oltre che dal sindaco, da dieci consiglieri e il numero massimo degli assessori e' stabilito
    in due», «per i comuni con popolazione superiore a 3.000 e fino a 10.000 abitanti, il consiglio comunale
    e' composto, oltre che dal sindaco, da dodici consiglieri e il numero massimo di assessori e' stabilito
    in quattro». It makes no exception for a provincial capital of that size, and none is made here. -/
def councillors (provincialCapital : Bool) (population : Nat) : Nat :=
  let n := councillorsBefore provincialCapital population
  if 10000 < population then n - divRound n 5 .ceil
  else if 3000 < population then 12 else 10

theorem council_sizes (c : Bool) (p : Nat) : councillors c p ∈ [10, 12, 16, 24, 32, 36, 40, 48] := by
  unfold councillors councillorsBefore
  cases c <;> simp only <;> repeat' split
  all_goals first | decide | simp_all | omega

/-- FINDING: art. 37 of the code still shows numbers that no municipality has any more: for every population
    the number in force is lower than the printed one. -/
theorem code_numbers_all_superseded (c : Bool) (p : Nat) :
    councillors c p < councillorsBefore c p := by
  unfold councillors councillorsBefore
  cases c <;> simp only <;> repeat' split
  all_goals first | decide | simp_all | omega

/-- Every council has an even number of councillors; with the mayor the number of votes is odd. -/
theorem councillors_even (c : Bool) (p : Nat) : 2 ∣ councillors c p := by
  have h := council_sizes c p
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-! ### The executive -/

/-- Greatest number of *assessori*. Above 10,000 inhabitants art. 2(185) of L. 191/2009 allows a quarter
    of the council, the mayor counted, rounded up, and
    [DLGS:2000:267 art. 47] «comunque non superiore a dodici unita'». -/
def maxExecutive (c : Bool) (p : Nat) : Nat :=
  if 10000 < p then min 12 (divRound (councillors c p + 1) 4 .ceil)
  else if 3000 < p then 4 else 2

/-- The executive never has a majority in the council, even if all its members sat there. -/
theorem executive_is_minority (c : Bool) (p : Nat) : 2 * maxExecutive c p < councillors c p + 1 := by
  have h := council_sizes c p
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  unfold maxExecutive
  split
  · rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  · split <;> omega

/-- Whether *assessori* may come from outside the council. `none`: the statute has no rule.
    [DLGS:2000:267 art. 47] «Nei comuni con popolazione superiore a 15.000 abitanti e nelle province gli
    assessori sono nominati dal sindaco o dal presidente della provincia, anche al di fuori dei componenti
    del consiglio», «Nei comuni con popolazione inferiore a 15.000 abitanti lo statuto puo' prevedere la
    nomina ad assessore di cittadini non facenti parte del consiglio» -/
inductive Outsiders where
  | byLaw | ifStatuteSays
  deriving DecidableEq, Repr

def outsiders (p : Nat) : Option Outsiders :=
  if 15000 < p then some .byLaw else if p < 15000 then some .ifStatuteSays else none

/-- FINDING: a municipality of exactly 15,000 inhabitants falls between the two paragraphs of art. 47. The
    electoral rules have no such hole: [DLGS:2000:267 art. 71] «Nei comuni con popolazione sino a 15.000
    abitanti» meets [DLGS:2000:267 art. 72] «Nei comuni con popolazione superiore a 15.000 abitanti». -/
theorem outsiders_gap (p : Nat) : outsiders p = none ↔ p = 15000 := by
  unfold outsiders; split <;> (try split) <;> simp <;> omega

/-- Transitional sizes of the executive while the municipal statute is silent, as printed. The later laws on
    the greatest number (`maxExecutive`) are not applied here, although several of these numbers exceed it.
    [DLGS:2000:267 art. 47] «non superiore a 4 nei comuni con popolazione inferiore a 10.000 abitanti; non
    superiore a 6 nei comuni con popolazione compresa tra 10.001 e 100.000 abitanti; non superiore a 10 nei
    comuni con popolazione compresa tra 100.001 e 250.000 abitanti e nei capoluoghi di provincia con
    popolazione inferiore a 100.000 abitanti» -/
def transitionalExecutive (capital : Bool) (p : Nat) : Option Nat :=
  if capital ∧ p < 100000 then some 10
  else if p < 10000 then some 4
  else if 10001 ≤ p ∧ p ≤ 100000 then some 6
  else if 100001 ≤ p ∧ p ≤ 250000 then some 10
  else if 250001 ≤ p ∧ p ≤ 500000 then some 12
  else if 500001 ≤ p ∧ p ≤ 1000000 then some 14
  else if 1000000 < p then some 16
  else none

/-- FINDING: the bands of art. 47(5) leave out a population of exactly 10,000, and a provincial capital of
    exactly 100,000 inhabitants may have fewer *assessori* than one with a single inhabitant less. -/
theorem transitional_gaps :
    transitionalExecutive false 10000 = none ∧
    transitionalExecutive true 99999 = some 10 ∧ transitionalExecutive true 100000 = some 6 := by
  decide

/-! ## Terms of office -/

/-- Whether a mayor may stand again at once after `consecutive` terms.
    [DLGS:2000:267 art. 51] «Chi ha ricoperto per due mandati consecutivi la carica di sindaco e di
    presidente della provincia non e', allo scadere del secondo mandato, immediatamente ricandidabile alle
    medesime cariche. Per i sindaci dei comuni con popolazione fino a 15.000 abitanti, il limite previsto
    dal primo periodo si applica allo scadere del terzo mandato. Le disposizioni di cui ai precedenti
    periodi non si applicano ai comuni con popolazione fino a 5.000 abitanti.», «e' consentito un terzo
    mandato consecutivo se uno dei due mandati precedenti ha avuto durata inferiore a due anni, sei mesi e
    un giorno, per causa diversa dalle dimissioni volontarie» -/
def mayStandAgain (population consecutive : Nat) (oneWasShort : Bool) : Prop :=
  population ≤ 5000 ∨ (population ≤ 15000 ∧ consecutive < 3) ∨ consecutive < 2 ∨
    (consecutive = 2 ∧ oneWasShort = true)

instance (p c : Nat) (s : Bool) : Decidable (mayStandAgain p c s) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- A smaller population never narrows the right to stand again. -/
theorem smaller_is_freer (p q c : Nat) (s : Bool) (h : p ≤ q) (k : mayStandAgain q c s) :
    mayStandAgain p c s := by
  unfold mayStandAgain at *
  rcases k with k | ⟨k, l⟩ | k | k
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨by omega, l⟩)
  · exact Or.inr (Or.inr (Or.inl k))
  · exact Or.inr (Or.inr (Or.inr k))

/-- Above 5,000 inhabitants nobody serves a fourth term in a row, whatever interrupted the others: the
    exception for a short term gives large municipalities the third term that the others have anyway. -/
theorem no_fourth_term (p c : Nat) (s : Bool) (hp : 5000 < p) (hc : 3 ≤ c) :
    ¬ mayStandAgain p c s := by
  unfold mayStandAgain; omega

/-! ## Distribution of seats by highest quotients (d'Hondt) -/

/-- A list or group of lists: votes, and seats already won. How many candidates it has is not examined. -/
structure Group where
  votes : Nat
  seats : Nat
  deriving DecidableEq, Repr

/-- `a` comes strictly before `b` for the next seat.
    [DLGS:2000:267 art. 73] «Salvo quanto disposto dal comma 10, per l'assegnazione del numero dei consiglieri a
    ciascuna lista o a ciascun gruppo di liste collegate», «si divide la cifra elettorale di ciascuna lista o gruppo di liste collegate
    successivamente per 1, 2, 3, 4, sino a concorrenza del numero dei consiglieri da eleggere e quindi si
    scelgono, fra i quozienti cosi ottenuti, i piu' alti, in numero eguale a quello dei consiglieri da
    eleggere», «A parita' di quoziente, nelle cifre intere e decimali, il posto e' attribuito alla lista o
    gruppo di liste che ha ottenuto la maggiore cifra elettorale e, a parita' di quest'ultima, per
    sorteggio.» Quotients are compared exactly, by cross multiplication. -/
def Group.before (a b : Group) : Bool :=
  decide (b.votes * (a.seats + 1) < a.votes * (b.seats + 1)) ||
    (decide (b.votes * (a.seats + 1) = a.votes * (b.seats + 1)) && decide (b.votes < a.votes))

/-- The group that wins the next seat. Between equal groups the first in the list wins: the order of the
    list stands for the drawing of lots. -/
def best (g : Group) : List Group → Group
  | [] => g
  | x :: xs => if x.before g then best x xs else best g xs

def give (g : Group) : List Group → List Group
  | [] => []
  | x :: xs => if x = g then ⟨x.votes, x.seats + 1⟩ :: xs else x :: give g xs

def nextSeat : List Group → List Group
  | [] => []
  | x :: xs => give (best x xs) (x :: xs)

def rounds : Nat → List Group → List Group
  | 0, l => l
  | n + 1, l => rounds n (nextSeat l)

/-- Groups with their seats when `n` seats are distributed. -/
def distribute (votes : List Nat) (n : Nat) : List Group := rounds n (votes.map (⟨·, 0⟩))

def total (l : List Group) : Nat := (l.map Group.seats).sum

/-- `b` is at least as good as `a`. -/
private theorem notBefore_iff (a b : Group) : a.before b = false ↔
    a.votes * (b.seats + 1) ≤ b.votes * (a.seats + 1) ∧
      (a.votes * (b.seats + 1) = b.votes * (a.seats + 1) → a.votes ≤ b.votes) := by
  simp only [Group.before, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

private theorem notBefore_trans {a b c : Group} (h1 : a.before b = false) (h2 : b.before c = false) :
    a.before c = false := by
  rw [notBefore_iff] at *
  obtain ⟨av, as⟩ := a; obtain ⟨bv, bs⟩ := b; obtain ⟨cv, cs⟩ := c
  simp only at *
  obtain ⟨hab, tab⟩ := h1
  obtain ⟨hbc, tbc⟩ := h2
  have e1 := Nat.mul_le_mul_right (cs + 1) hab
  have e2 := Nat.mul_le_mul_right (as + 1) hbc
  have r1 : av * (bs + 1) * (cs + 1) = av * (cs + 1) * (bs + 1) := Nat.mul_right_comm ..
  have r2 : bv * (as + 1) * (cs + 1) = bv * (cs + 1) * (as + 1) := Nat.mul_right_comm ..
  have r3 : cv * (bs + 1) * (as + 1) = cv * (as + 1) * (bs + 1) := Nat.mul_right_comm ..
  refine ⟨Nat.le_of_mul_le_mul_right (c := bs + 1) (by omega) (by omega), fun heq => ?_⟩
  have q : av * (cs + 1) * (bs + 1) = cv * (as + 1) * (bs + 1) := by rw [heq]
  have q1 : av * (bs + 1) * (cs + 1) = bv * (as + 1) * (cs + 1) := by omega
  have q2 : bv * (cs + 1) * (as + 1) = cv * (bs + 1) * (as + 1) := by omega
  have p1 : av * (bs + 1) = bv * (as + 1) := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos cs) q1
  have p2 : bv * (cs + 1) = cv * (bs + 1) := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos as) q2
  exact Nat.le_trans (tab p1) (tbc p2)

private theorem notBefore_of_before {a b : Group} (h : a.before b = true) : b.before a = false := by
  rw [notBefore_iff]
  simp only [Group.before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

private theorem before_irrefl (a : Group) : a.before a = false := by simp [Group.before]

private theorem best_mem (g : Group) (l : List Group) : best g l ∈ g :: l := by
  induction l generalizing g with
  | nil => simp [best]
  | cons x xs ih =>
    unfold best; split
    · exact List.mem_cons_of_mem _ (ih x)
    · rcases List.mem_cons.mp (ih g) with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

private theorem best_unbeaten (g : Group) (l : List Group) :
    ∀ x ∈ g :: l, x.before (best g l) = false := by
  induction l generalizing g with
  | nil => intro x hx; simp at hx; subst hx; exact before_irrefl x
  | cons y ys ih =>
    intro x hx
    unfold best
    split
    · next h =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact notBefore_trans (notBefore_of_before h) (ih y y List.mem_cons_self)
      · exact ih y x hx
    · next h =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ih x x List.mem_cons_self
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact notBefore_trans (by simpa using h) (ih g g List.mem_cons_self)
        · exact ih g x (List.mem_cons_of_mem _ hx)

private theorem give_total (g : Group) (l : List Group) (h : g ∈ l) :
    total (give g l) = total l + 1 := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold give; split
    · simp [total]; omega
    · next n =>
      have : g ∈ xs := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm n
        · exact h
      have := ih this
      simp only [total, List.map_cons, List.sum_cons] at *; omega

private theorem give_votes (g : Group) (l : List Group) :
    (give g l).map Group.votes = l.map Group.votes := by
  induction l with
  | nil => rfl
  | cons x xs ih => unfold give; split <;> simp [ih]

private theorem mem_give (g y : Group) (l : List Group) (h : y ∈ give g l) :
    y ∈ l ∨ y = ⟨g.votes, g.seats + 1⟩ := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold give at h
    split at h
    · next e =>
      subst e
      rcases List.mem_cons.mp h with h | h
      · exact Or.inr h
      · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl (h ▸ List.mem_cons_self)
      · rcases ih h with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

/-- More votes never bring fewer seats. -/
def Fair (l : List Group) : Prop := ∀ x ∈ l, ∀ y ∈ l, y.votes < x.votes → y.seats ≤ x.seats

private theorem nextSeat_fair (l : List Group) (h : Fair l) : Fair (nextSeat l) := by
  cases l with
  | nil => exact h
  | cons a as =>
    intro x hx y hy hv
    have bm := best_mem a as
    have bu := best_unbeaten a as
    simp only [nextSeat] at hx hy
    generalize best a as = b at *
    rcases mem_give _ _ _ hx with hx | hx <;> rcases mem_give _ _ _ hy with hy | hy
    · exact h x hx y hy hv
    · -- the winner of the seat has fewer votes than x: then x had more seats already
      subst hy
      have hs := h x hx b bm hv
      simp only at hv ⊢
      rcases Nat.lt_or_ge b.seats x.seats with k | k
      · exact k
      · have e : b.seats = x.seats := by omega
        have u := (notBefore_iff _ _).mp (bu x hx)
        rw [e] at u
        have := Nat.le_of_mul_le_mul_right u.1 (Nat.succ_pos _)
        omega
    · subst hx
      have := h b bm y hy hv
      simp only; omega
    · subst hx; subst hy; exact Nat.le_refl _

private theorem rounds_spec (n : Nat) (l : List Group) (hne : l ≠ []) (hf : Fair l) :
    total (rounds n l) = total l + n ∧ Fair (rounds n l) ∧
      (rounds n l).map Group.votes = l.map Group.votes := by
  induction n generalizing l with
  | zero => exact ⟨rfl, hf, rfl⟩
  | succ k ih =>
    cases l with
    | nil => exact absurd rfl hne
    | cons a as =>
      have v : (nextSeat (a :: as)).map Group.votes = (a :: as).map Group.votes := give_votes _ _
      have ne : nextSeat (a :: as) ≠ [] := by
        intro e; rw [e] at v; simp at v
      obtain ⟨h1, h2, h3⟩ := ih _ ne (nextSeat_fair _ hf)
      have t : total (nextSeat (a :: as)) = total (a :: as) + 1 := give_total _ _ (best_mem a as)
      refine ⟨?_, h2, h3.trans v⟩
      show total (rounds k (nextSeat (a :: as))) = _
      omega

private theorem start_fair (votes : List Nat) : Fair (votes.map (⟨·, 0⟩)) := by
  intro x hx y hy _
  simp only [List.mem_map] at hx hy
  obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy
  exact Nat.le_refl _

private theorem start_total (votes : List Nat) : total (votes.map (⟨·, 0⟩)) = 0 := by
  induction votes with
  | nil => rfl
  | cons a as ih => simp only [total, List.map_cons, List.sum_cons] at *; omega

/-- Every seat is given, and no other. -/
theorem distribute_total (votes : List Nat) (n : Nat) (h : votes ≠ []) :
    total (distribute votes n) = n := by
  have := (rounds_spec n (votes.map (⟨·, 0⟩)) (by simpa using h) (start_fair votes)).1
  rw [start_total] at this
  unfold distribute; omega

/-- The distribution by highest quotients never gives fewer seats to the list with more votes. -/
theorem distribute_fair (votes : List Nat) (n : Nat) : Fair (distribute votes n) := by
  by_cases h : votes = []
  · subst h
    have : ∀ n, rounds n ([] : List Group) = [] := fun n => by
      induction n with
      | zero => rfl
      | succ k ih => exact ih
    intro x hx; simp [distribute, this] at hx
  · exact (rounds_spec n _ (by simpa using h) (start_fair votes)).2.1

/-- The groups keep their votes and their order. -/
theorem distribute_votes (votes : List Nat) (n : Nat) (h : votes ≠ []) :
    (distribute votes n).map Group.votes = votes := by
  have := (rounds_spec n (votes.map (⟨·, 0⟩)) (by simpa using h) (start_fair votes)).2.2
  unfold distribute; rw [this]; simp [Function.comp_def]

/-! ## Municipalities up to 15,000 inhabitants -/

/-- Seats of the winning list.
    [DLGS:2000:267 art. 71] «sono attribuiti due terzi dei seggi assegnati al consiglio, con arrotondamento
    all'unita' superiore qualora il numero dei consiglieri da assegnare alla lista contenga una cifra
    decimale superiore a 50 centesimi» -/
def winnerSmall (seats : Nat) : Nat := divRound (2 * seats) 3 .halfUp

theorem winnerSmall_eq (seats : Nat) : winnerSmall seats = (2 * seats + 1) / 3 := by
  simp [winnerSmall, divRound]

/-- [DLGS:2000:267 art. 71] «E' proclamato eletto sindaco il candidato alla carica che ottiene il maggior
    numero di voti.», «I restanti seggi sono ripartiti proporzionalmente fra le altre liste.» The winner is
    given first. -/
def councilSmall (seats winnerVotes : Nat) (others : List Nat) : List Group :=
  ⟨winnerVotes, winnerSmall seats⟩ :: distribute others (seats - winnerSmall seats)

/-- The seats add up to the council. -/
theorem councilSmall_total (seats w : Nat) (others : List Nat) (h : others ≠ []) :
    total (councilSmall seats w others) = seats := by
  have d := distribute_total others (seats - winnerSmall seats) h
  have e := winnerSmall_eq seats
  simp only [councilSmall, total, List.map_cons, List.sum_cons] at *
  omega

private theorem seats_le_total (l : List Group) (g : Group) (h : g ∈ l) : g.seats ≤ total l := by
  induction l with
  | nil => cases h
  | cons a as ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- In small municipalities the bonus agrees with the vote: the mayor's list, which has the most votes,
    also has the most seats, and an absolute majority of them. -/
theorem small_bonus_follows_votes (seats w : Nat) (others : List Nat) (hs : 3 ≤ seats)
    (hw : ∀ v ∈ others, v ≤ w) : Fair (councilSmall seats w others) ∧
      seats < 2 * winnerSmall seats := by
  have e := winnerSmall_eq seats
  refine ⟨?_, by omega⟩
  intro x hx y hy hv
  rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
  · exact Nat.le_refl _
  · by_cases ho : others = []
    · subst ho
      have : ∀ n, rounds n ([] : List Group) = [] := fun n => by
        induction n with
        | zero => rfl
        | succ k ih => exact ih
      simp [distribute, this] at hy'
    · have a := seats_le_total _ _ hy'
      rw [distribute_total _ _ ho] at a
      simp only; omega
  · by_cases ho : others = []
    · subst ho
      have : ∀ n, rounds n ([] : List Group) = [] := fun n => by
        induction n with
        | zero => rfl
        | succ k ih => exact ih
      simp [distribute, this] at hx'
    · have m : x.votes ∈ (distribute others (seats - winnerSmall seats)).map Group.votes :=
        List.mem_map_of_mem hx'
      rw [distribute_votes _ _ ho] at m
      have := hw _ m
      simp only at hv; omega
  · exact distribute_fair _ _ x hx' y hy' hv

/-- A council of twelve elected with 1,200, 1,100 and 300 votes: 8, 3 and 1 seats. Hardly more than
    46 per cent of the votes make two thirds of the council. -/
theorem small_example :
    (councilSmall 12 1200 [1100, 300]).map Group.seats = [8, 3, 1] := by decide

/-- A single list: [DLGS:2000:267 art. 71] «purche' essa abbia riportato un numero di voti validi non
    inferiore al 50 per cento dei votanti ed il numero dei votanti non sia stato inferiore al 50 per cento
    degli elettori iscritti nelle liste elettorali del comune. Qualora non si siano raggiunte tali
    percentuali, la elezione e' nulla.» Not modelled: the lower turnout of 40 per cent, granted for the years
    2021, 2022 and 2024 only. -/
def singleListElected (registered voters valid : Nat) : Prop :=
  registered ≤ 2 * voters ∧ voters ≤ 2 * valid

/-- A single list with fewer votes than a quarter of the electorate is never elected. -/
theorem single_list_needs_a_quarter (r v k : Nat) (h : singleListElected r v k) : r ≤ 4 * k := by
  unfold singleListElected at h; omega

/-! ## Municipalities above 15,000 inhabitants -/

/-- [DLGS:2000:267 art. 72] «E' proclamato eletto sindaco il candidato alla carica che ottiene la
    maggioranza assoluta dei voti validi.» -/
def electedAtOnce (valid votes : Nat) : Prop := valid < 2 * votes

theorem at_most_one_elected (valid a b : Nat) (h : a + b ≤ valid) (ha : electedAtOnce valid a) :
    ¬ electedAtOnce valid b := by unfold electedAtOnce at *; omega

inductive Round where | first | second
  deriving DecidableEq, Repr

/-- Council election seen from the lists of the elected mayor. `valid` are the valid votes on which the
    percentages of art. 73(10) are taken. Lists below the threshold of 3 per cent are left out before.
    `others` are the other groups as linked in the round in which the mayor was elected: between the rounds
    the candidates may add lists ([DLGS:2000:267 art. 72] «facolta', entro sette giorni dalla prima votazione,
    di dichiarare il collegamento con ulteriori liste»). A bonus after the second round is blocked only by
    the groups as linked in the first, `firstRoundOthers`; for a mayor elected at once these are not used. -/
structure LargeElection where
  seats : Nat
  round : Round
  valid : Nat
  mayorLists : Nat
  others : List Nat
  firstRoundOthers : List Nat

/-- Seats without any bonus, the mayor's group first. -/
def LargeElection.proportional (e : LargeElection) : List Group :=
  distribute (e.mayorLists :: e.others) e.seats

def LargeElection.mayorProportional (e : LargeElection) : Nat :=
  match e.proportional with
  | [] => 0
  | g :: _ => g.seats

/-- [DLGS:2000:267 art. 73] «Qualora un candidato alla carica di sindaco sia proclamato eletto al primo
    turno, alla lista o al gruppo di liste a lui collegate che non abbia gia' conseguito, ai sensi del comma
    8, almeno il 60 per cento dei seggi del consiglio, ma abbia ottenuto almeno il 40 per cento dei voti
    validi, viene assegnato il 60 per cento dei seggi, sempreche' nessuna altra lista o altra gruppo di
    liste collegate abbia superato il 50 per cento dei voti validi. Qualora un candidato alla carica di
    sindaco sia proclamato eletto al secondo turno, alla lista o al gruppo di liste ad esso collegate che
    non abbia gia' conseguito, ai sensi del comma 8, almeno il 60 per cento dei seggi del consiglio, viene
    assegnato il 60 per cento dei seggi, sempreche' nessuna altra lista o altro gruppo di liste collegate al
    primo turno abbia gia' superato nel turno medesimo il 50 per cento dei voti validi.» -/
def LargeElection.bonus (e : LargeElection) : Bool :=
  decide (100 * e.mayorProportional < 60 * e.seats) &&
  (match e.round with
    | .first => decide (40 * e.valid ≤ 100 * e.mayorLists)
    | .second => true) &&
  (match e.round with
    | .first => e.others
    | .second => e.firstRoundOthers).all (fun v => decide (2 * v ≤ e.valid))

/-- Sixty per cent of the seats. The rounding is an argument, because art. 73(10) names none. -/
def bonusSeats (m : RoundingMode) (seats : Nat) : Nat := divRound (60 * seats) 100 m

/-- [DLGS:2000:267 art. 73] «I restanti seggi vengono assegnati alle altre liste o gruppi di liste
    collegate ai sensi del comma 8.» -/
def LargeElection.council (e : LargeElection) (m : RoundingMode) : List Group :=
  if e.bonus then
    ⟨e.mayorLists, bonusSeats m e.seats⟩ :: distribute e.others (e.seats - bonusSeats m e.seats)
  else e.proportional

theorem bonusSeats_le (m : RoundingMode) (n : Nat) : bonusSeats m n ≤ n := by
  cases m <;> simp [bonusSeats, divRound] <;> omega

/-- The seats always add up to the council, with or without the bonus. -/
theorem large_total (e : LargeElection) (m : RoundingMode) (h : e.others ≠ []) :
    total (e.council m) = e.seats := by
  unfold LargeElection.council
  split
  · have d := distribute_total e.others (e.seats - bonusSeats m e.seats) h
    have b := bonusSeats_le m e.seats
    simp only [total, List.map_cons, List.sum_cons] at *; omega
  · exact distribute_total _ _ (by simp)

/-- The bonus never costs the mayor's lists a seat, however it is rounded. -/
theorem bonus_never_harms (e : LargeElection) (m : RoundingMode) (h : e.bonus = true) :
    e.mayorProportional ≤ bonusSeats m e.seats := by
  unfold LargeElection.bonus at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have := h.1.1
  cases m <;> simp [bonusSeats, divRound] <;> omega

/-- Without the bonus the seats follow the votes. -/
theorem no_bonus_fair (e : LargeElection) (m : RoundingMode) (h : e.bonus = false) :
    Fair (e.council m) := by
  unfold LargeElection.council; simp only [h]; exact distribute_fair _ _

/-- FINDING: the bonus of art. 73(10) is not a whole number for five of the six sizes that a council can
    have above 15,000 inhabitants. Sixty per cent comes out even only for 40 seats; for 16, 24, 32, 36 and 48
    the statute says neither to round up nor down, although it does so for the two thirds of small
    municipalities and for the provinces: [DLGS:2000:267 art. 75] «con arrotondamento all'unita' superiore
    qualora il numero dei consiglieri da attribuire al gruppo o ai gruppi contenga una cifra decimale
    superiore a 50 centesimi». The gap came with the cut of the councils: nearly all numbers of art. 37
    were divisible by five. The seat in dispute decides nothing about the majority, but who sits. -/
theorem bonus_needs_rounding :
    ([16, 24, 32, 36, 40, 48].filter fun n => bonusSeats .floor n != bonusSeats .ceil n)
      = [16, 24, 32, 36, 48] ∧
    ([20, 30, 40, 46, 50, 60].filter fun n => bonusSeats .floor n != bonusSeats .ceil n) = [46] := by
  decide

/-- Whatever the rounding, the bonus gives an absolute majority of the councillors. -/
theorem bonus_is_majority (m : RoundingMode) (n : Nat) (h : n ∈ [16, 24, 32, 36, 40, 48]) :
    n < 2 * bonusSeats m n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> cases m <;> decide

/-- FINDING: above 15,000 inhabitants the bonus can put a lower list first. After a second round nothing
    is asked of the mayor's lists: with 10 per cent of the votes they get 60 per cent of the seats, and
    lists with four times their votes get a third of their seats. -/
theorem bonus_can_invert_the_vote :
    let e : LargeElection := ⟨40, .second, 10000, 1000, [4000, 3000, 2000], [4000, 3000, 2000]⟩
    (e.proportional.map Group.seats) = [4, 16, 12, 8] ∧
    (e.council .halfUp).map Group.seats = [24, 8, 5, 3] ∧ ¬ Fair (e.council .halfUp) := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  exact absurd (h ⟨4000, 8⟩ (by decide) ⟨1000, 24⟩ (by decide) (by decide)) (by decide)

/-- FINDING: the same lists do better when their candidate does worse. A mayor elected at once, with lists
    at 39 per cent, gets no bonus (*anatra zoppa*); had he been forced into a second round and won it, the
    bonus would be due. -/
theorem winning_later_pays :
    let first : LargeElection := ⟨32, .first, 10000, 3900, [3600, 2500], [3600, 2500]⟩
    first.bonus = false ∧ { first with round := .second }.bonus = true := by decide

/-- A coalition above half of the votes in the first round blocks the bonus in both rounds. -/
theorem majority_blocks_bonus (e : LargeElection) (v : Nat)
    (hv : v ∈ match e.round with | .first => e.others | .second => e.firstRoundOthers)
    (h : e.valid < 2 * v) : e.bonus = false := by
  cases b : e.bonus with
  | false => rfl
  | true =>
    unfold LargeElection.bonus at b
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at b
    have := b.2 v hv; omega

/-- A coalition that passes half of the votes only with the lists added for the second round does not
    block it. -/
theorem later_links_do_not_block :
    let e : LargeElection := ⟨40, .second, 10000, 4000, [5500], [3000, 2500]⟩
    e.bonus = true ∧ { e with firstRoundOthers := [5500] }.bonus = false := by decide

/-! ## End of the council -/

/-- Motion of no confidence. [DLGS:2000:267 art. 52] «votata per appello nominale dalla maggioranza
    assoluta dei componenti il consiglio», «sottoscritta da almeno due quinti dei consiglieri assegnati,
    senza computare a tal fine il sindaco e il presidente della provincia» -/
def noConfidenceCarried (councillors inFavour : Nat) : Prop := councillors + 1 < 2 * inFavour

def motionAdmissible (councillors signatures : Nat) : Prop := 2 * councillors ≤ 5 * signatures

/-- Joint resignation. [DLGS:2000:267 art. 141] «della meta' piu' uno dei membri assegnati, non computando
    a tal fine il sindaco o il presidente della provincia» -/
def jointResignation (councillors resigned : Nat) : Prop := councillors + 2 ≤ 2 * resigned

/-- The two ways to bring a mayor down need the same number, for every council there is: the motion counts
    the mayor among the members and the resignation does not, and since councils are even this makes no
    difference. -/
theorem two_ways_same_number (c : Bool) (p k : Nat) :
    noConfidenceCarried (councillors c p) k ↔ jointResignation (councillors c p) k := by
  have h := councillors_even c p
  unfold noConfidenceCarried jointResignation; omega

/-- A mayor with the bonus cannot be brought down by the others alone. -/
theorem bonus_protects_mayor (m : RoundingMode) (n k : Nat) (h : n ∈ [16, 24, 32, 36, 40, 48])
    (hk : k ≤ n - bonusSeats m n) : ¬ noConfidenceCarried n k := by
  have := bonus_is_majority m n h
  unfold noConfidenceCarried; omega

/-! ## Financial distress -/

/-- [DLGS:2000:267 art. 244] «Si ha stato di dissesto finanziario se l'ente non puo' garantire l'assolvimento
    delle funzioni e dei servizi indispensabili ovvero esistono nei confronti dell'ente locale crediti
    liquidi ed esigibili di terzi cui non si possa fare validamente fronte» -/
def distressed (essentialServicesGuaranteed unpayableClaims : Bool) : Bool :=
  !essentialServicesGuaranteed || unpayableClaims

/-- New loans. `yearlyInterest` is the interest of the new loan together with that of the earlier loans, bonds,
    credit lines and guarantees, net of State and regional contributions. The exceptions during a rebalancing
    plan (art. 243-bis, paragraphs 8(g) and 9-bis) are not modelled. [DLGS:2000:267 art. 204] «il 10 per cento, a decorrere dall'anno 2015, delle entrate
    relative ai primi tre titoli delle entrate del rendiconto del penultimo anno precedente» -/
def loanAllowed (yearlyInterest currentRevenue : Nat) : Prop := 10 * yearlyInterest ≤ currentRevenue

/-- Advances by the treasurer: [DLGS:2000:267 art. 222] «entro il limite massimo dei tre dodicesimi delle
    entrate accertate nel penultimo anno precedente», and for a distressed municipality «cinque dodicesimi».
    That rise is permanent law, for each municipality [DLGS:2000:267 art. 222] «per non oltre cinque anni».
    Not modelled: the other rise to five twelfths, for all municipalities, which ended with the year 2025
    (2027 for those bordering only on countries outside the Union). -/
def treasuryAdvance (revenue : Nat) (distressAndCashCrisis : Bool) : Nat :=
  (if distressAndCashCrisis then 5 else 3) * revenue / 12

inductive Body where | municipality | province
  deriving DecidableEq, Repr

/-- Longest duration of a rebalancing plan, in years, by liabilities and current commitments.
    `none`: the table has no row for the case. [DLGS:2000:267 art. 243-bis] «Fino al 20 per cento | 4 anni», «Superiore al 20 per cento | 10 anni | | e
    fino al 60 per cento», «Superiore al 60 per cento | 15 anni | | e fino al 100 per cento per i | | |
    comuni fino a 60.000 abitanti», «Oltre il 60 per cento per i | 20 anni | | comuni con popolazione | | |
    superiore a 60.000 abitanti | | | e oltre il 100 per cento per | | | tutti gli altri comuni» -/
def planYears (b : Body) (population liabilities commitments : Nat) : Option Nat :=
  if 5 * liabilities ≤ commitments then some 4
  else if 5 * liabilities ≤ 3 * commitments then some 10
  else match b with
    | .province => none
    | .municipality =>
        if population ≤ 60000 ∧ liabilities ≤ commitments then some 15 else some 20

/-- FINDING: provinces may use the procedure ([DLGS:2000:267 art. 243-bis] «I comuni e le province per i
    quali […] sussistano squilibri strutturali del bilancio»), but above 60 per cent the table that sets the
    greatest duration speaks of municipalities only: a province finds no row there. What remains for it is the
    general frame of paragraph 5, «durata compresa tra quattro e venti anni». -/
theorem province_without_duration (p l c : Nat) :
    planYears .province p l c = none ↔ 3 * c < 5 * l := by
  unfold planYears
  split
  · simp; omega
  · split
    · simp; omega
    · simp; omega

/-- A municipality always finds its row, and heavier liabilities never shorten the plan. -/
theorem municipality_duration (p l l' c : Nat) (h : l ≤ l') :
    ∃ a b, planYears .municipality p l c = some a ∧ planYears .municipality p l' c = some b ∧ a ≤ b := by
  unfold planYears
  simp only
  repeat' split
  all_goals first
    | exact ⟨_, _, rfl, rfl, by decide⟩
    | (exfalso; omega)

/-- FINDING: the plan may last [DLGS:2000:267 art. 243-bis] «tra quattro e venti anni», but its content must
    show the measures that cover the deficit «entro il periodo massimo di dieci anni» (paragraph 6(c)). For
    every municipality above 60 per cent the table allows a plan longer than the ten years of its content. -/
theorem plan_longer_than_its_content (p l c : Nat) (h : 3 * c < 5 * l) :
    ∃ y, planYears .municipality p l c = some y ∧ 10 < y := by
  unfold planYears
  have a : ¬ 5 * l ≤ c := by omega
  have b : ¬ 5 * l ≤ 3 * c := by omega
  simp only [a, b, ite_false]
  split
  · exact ⟨15, rfl, by decide⟩
  · exact ⟨20, rfl, by decide⟩

end ItalianLaw.Public.LocalGovernment
