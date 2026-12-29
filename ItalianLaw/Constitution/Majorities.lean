import ItalianLaw.Core.Terms

/-!
# Majorities, referendums and constitutional revision

The voting rules of the Constitution as decidable conditions on counted votes, with the relations
between them. Text: Costituzione, artt. 64, 75, 79, 83, 138, 139.
-/

namespace ItalianLaw.Constitution.Majorities

/-- A vote in an assembly. `against` counts the votes cast against; who is present and casts no vote
    in favour or against abstains. -/
structure Vote where
  members : Nat
  present : Nat
  inFavour : Nat
  against : Nat
  deriving DecidableEq, Repr

/-- The counts are possible. -/
structure Vote.Valid (v : Vote) : Prop where
  present_le : v.present ≤ v.members
  cast_le : v.inFavour + v.against ≤ v.present

/-- [COST:0:0 art. 64] «Le deliberazioni di ciascuna Camera e del Parlamento non sono valide se non e'
    presente la maggioranza dei loro componenti, e se non sono adottate a maggioranza dei presenti,
    salvo che la Costituzione prescriva una maggioranza speciale.»

    Reading adopted: everybody in the chamber is *presente*, so an abstention weighs against. The
    article does not say whether who abstains counts as present; `simpleOfVotesCast` is the other reading. -/
def Vote.simple (v : Vote) : Prop := v.members < 2 * v.present ∧ v.present < 2 * v.inFavour

/-- The same quorum, with the majority taken of the votes in favour and against. -/
def Vote.simpleOfVotesCast (v : Vote) : Prop := v.members < 2 * v.present ∧ v.against < v.inFavour

/-- *Maggioranza assoluta dei componenti.* -/
def Vote.absolute (v : Vote) : Prop := v.members < 2 * v.inFavour

/-- *Maggioranza dei due terzi dei componenti.* -/
def Vote.twoThirds (v : Vote) : Prop := 2 * v.members ≤ 3 * v.inFavour

instance (v : Vote) : Decidable v.simple := inferInstanceAs (Decidable (_ ∧ _))
instance (v : Vote) : Decidable v.simpleOfVotesCast := inferInstanceAs (Decidable (_ ∧ _))
instance (v : Vote) : Decidable v.absolute := inferInstanceAs (Decidable (_ < _))
instance (v : Vote) : Decidable v.twoThirds := inferInstanceAs (Decidable (_ ≤ _))

theorem absolute_of_twoThirds (v : Vote) (h : 0 < v.members) (k : v.twoThirds) : v.absolute := by
  unfold Vote.twoThirds at k; unfold Vote.absolute; omega

theorem simple_of_absolute (v : Vote) (hv : v.Valid) (k : v.absolute) : v.simple := by
  have := hv.present_le; have := hv.cast_le
  unfold Vote.absolute at k; unfold Vote.simple; omega

theorem votesCast_of_simple (v : Vote) (hv : v.Valid) (k : v.simple) : v.simpleOfVotesCast := by
  have := hv.cast_le
  unfold Vote.simple at k; unfold Vote.simpleOfVotesCast; omega

/-- The two readings of art. 64 differ: with abstentions a motion can win the votes cast and still
    lack the majority of those present. -/
theorem readings_differ :
    let v : Vote := ⟨400, 300, 140, 100⟩
    v.simpleOfVotesCast ∧ ¬ v.simple := by decide

/-- [COST:0:0 art. 79] «L'amnistia e l'indulto sono concessi con legge deliberata a maggioranza dei due
    terzi dei componenti di ciascuna Camera, in ogni suo articolo e nella votazione finale.» -/
def amnestyApproved (chamberVotes senateVotes : List Vote) : Prop :=
  chamberVotes ≠ [] ∧ senateVotes ≠ [] ∧
    (∀ v ∈ chamberVotes, v.twoThirds) ∧ (∀ v ∈ senateVotes, v.twoThirds)

/-! ## Election of the President of the Republic -/

/-- [COST:0:0 art. 83] «L'elezione del Presidente della Repubblica ha luogo per scrutinio segreto a
    maggioranza di due terzi della assemblea. Dopo il terzo scrutinio e' sufficiente la maggioranza
    assoluta.» Ballots are numbered from 1. -/
def presidentElected (ballot assembly votes : Nat) : Prop :=
  if ballot ≤ 3 then 2 * assembly ≤ 3 * votes else assembly < 2 * votes

instance (b a v : Nat) : Decidable (presidentElected b a v) := by
  unfold presidentElected; infer_instance

/-- Who is elected on some ballot would be elected with the same votes on every later one. -/
theorem president_threshold_never_rises (b b' a v : Nat) (h : b ≤ b') (ha : 0 < a)
    (k : presidentElected b a v) : presidentElected b' a v := by
  unfold presidentElected at *
  split at k <;> split <;> omega

/-! ## Abrogative referendum -/

/-- [COST:0:0 art. 75] «quando lo richiedono cinquecentomila elettori o cinque Consigli regionali» -/
def referendumRequested (voters regionalCouncils : Nat) : Prop :=
  500000 ≤ voters ∨ 5 ≤ regionalCouncils

/-- [COST:0:0 art. 75] «Non e' ammesso il referendum per le leggi tributarie e di bilancio, di amnistia
    e di indulto, di autorizzazione a ratificare trattati internazionali.» The Constitutional Court
    has added limits of its own, which are not modelled. -/
inductive Subject where
  | tax | budget | amnesty | pardon | treatyRatification | other
  deriving DecidableEq, Repr

def Subject.referendumAdmitted (s : Subject) : Prop := s = .other

/-- Result of a popular vote. -/
structure Ballot where
  entitled : Nat
  voters : Nat
  yes : Nat
  no : Nat
  deriving DecidableEq, Repr

/-- [COST:0:0 art. 75] «La proposta soggetta a referendum e' approvata se ha partecipato alla votazione
    la maggioranza degli aventi diritto, e se e' raggiunta la maggioranza dei voti validamente
    espressi.» -/
def Ballot.repeals (b : Ballot) : Prop := b.entitled < 2 * b.voters ∧ b.no < b.yes

/-- [COST:0:0 art. 138] «La legge sottoposta a referendum non e' promulgata, se non e' approvata dalla
    maggioranza dei voti validi.» There is no quorum. -/
def Ballot.confirms (b : Ballot) : Prop := b.no < b.yes

instance (b : Ballot) : Decidable b.repeals := inferInstanceAs (Decidable (_ ∧ _))
instance (b : Ballot) : Decidable b.confirms := inferInstanceAs (Decidable (_ < _))

/-- More votes against can turn a failed abrogative referendum into a valid one: staying at home is a
    stronger "no" than voting "no". The same ballots with 20 more "no" votes repeal the law. -/
theorem no_votes_can_help_repeal :
    ¬ Ballot.repeals ⟨100, 45, 40, 5⟩ ∧ Ballot.repeals ⟨100, 65, 40, 25⟩ := by decide

/-- A confirmative referendum has no such effect: one more "no" never helps. -/
theorem no_votes_never_help_confirm (b : Ballot) (extra : Nat)
    (h : Ballot.confirms { b with voters := b.voters + extra, no := b.no + extra }) : b.confirms := by
  unfold Ballot.confirms at *; simp at h; omega

/-! ## Constitutional revision -/

/-- What happened to a bill of constitutional revision. The first deliberation needs only the ordinary
    majority. -/
structure Revision where
  chamberFirst : Vote
  chamberFirstOn : Core.Date
  chamberSecond : Vote
  chamberSecondOn : Core.Date
  senateFirst : Vote
  senateFirstOn : Core.Date
  senateSecond : Vote
  senateSecondOn : Core.Date
  /-- Whether the bill touches the republican form of government. -/
  touchesRepublicanForm : Bool

/-- Reading adopted: the three months run in each chamber between its own two votes.
    [COST:0:0 art. 138] «con due successive deliberazioni ad intervallo non minore di tre mesi» and «a
    maggioranza assoluta dei componenti di ciascuna Camera nella seconda votazione».
    [COST:0:0 art. 139] «La forma repubblicana non puo' essere oggetto di revisione costituzionale.» -/
def Revision.adopted (r : Revision) : Prop :=
  r.touchesRepublicanForm = false ∧
  r.chamberFirst.simple ∧ r.senateFirst.simple ∧
  r.chamberFirstOn.addMonths 3 ≤ r.chamberSecondOn ∧
  r.senateFirstOn.addMonths 3 ≤ r.senateSecondOn ∧
  r.chamberSecond.absolute ∧ r.senateSecond.absolute

/-- Who asks for a referendum within three months of publication. -/
structure Request where
  chamberMembers : Nat := 0
  senateMembers : Nat := 0
  voters : Nat := 0
  regionalCouncils : Nat := 0

/-- [COST:0:0 art. 138] «ne facciano domanda un quinto dei membri di una Camera o cinquecentomila
    elettori o cinque Consigli regionali» -/
def Request.suffices (q : Request) (r : Revision) : Prop :=
  r.chamberSecond.members ≤ 5 * q.chamberMembers ∨ r.senateSecond.members ≤ 5 * q.senateMembers ∨
    500000 ≤ q.voters ∨ 5 ≤ q.regionalCouncils

/-- [COST:0:0 art. 138] «Non si fa luogo a referendum se la legge e' stata approvata nella seconda
    votazione da ciascuna delle Camere a maggioranza di due terzi dei suoi componenti.» -/
def Revision.referendumExcluded (r : Revision) : Prop :=
  r.chamberSecond.twoThirds ∧ r.senateSecond.twoThirds

/-- The bill may be promulgated: adopted, and either no referendum can be or was asked for, or the
    people confirmed it. `result` is the referendum, if one was held. -/
def Revision.promulgable (r : Revision) (q : Request) (result : Option Ballot) : Prop :=
  r.adopted ∧ (r.referendumExcluded ∨ ¬ q.suffices r ∨ ∃ b, result = some b ∧ b.confirms)

theorem republican_form_is_untouchable (r : Revision) (q : Request) (b : Option Ballot)
    (h : r.touchesRepublicanForm = true) : ¬ r.promulgable q b := by
  intro ⟨ha, _⟩
  have := ha.1
  simp [h] at this

/-- One fifth of one chamber blocks promulgation until the people have voted, unless both chambers
    reached two thirds. -/
theorem minority_can_force_referendum (r : Revision) (q : Request)
    (h : r.chamberSecond.members ≤ 5 * q.chamberMembers) (k : ¬ r.referendumExcluded) :
    ¬ r.promulgable q none := by
  rintro ⟨_, h1 | h2 | ⟨_, h3, _⟩⟩
  · exact k h1
  · exact h2 (Or.inl h)
  · exact absurd h3 (by simp)

end ItalianLaw.Constitution.Majorities
