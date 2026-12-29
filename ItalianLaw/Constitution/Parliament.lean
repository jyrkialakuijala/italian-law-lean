import ItalianLaw.Core.Time

/-!
# Composition of Parliament

Costituzione, artt. 48, 56–60, 84, 88, as amended by L. cost. 1/2020 (400 deputies, 200 senators) and
L. cost. 1/2021 (vote for the Senate at eighteen).

LEFT OUT COST:0:0 56, 57: the seats abroad are outside the apportionment; for the Senate it follows the minima, and how the two fit together is not modelled
LEFT OUT COST:0:0 59: former Presidents are senators by right unless they renounce
LEFT OUT RD:1942:262 2: other ages set by law, among them for work; no bearing on the offices here
-/

namespace ItalianLaw.Constitution.Parliament

open ItalianLaw.Core

/-- [COST:0:0 art. 56] «Il numero dei deputati e' di quattrocento, otto dei quali eletti nella
    circoscrizione Estero.» -/
def deputies : Nat := 400
def deputiesAbroad : Nat := 8

/-- [COST:0:0 art. 57] «Il numero dei senatori elettivi e' di duecento, quattro dei quali eletti nella
    circoscrizione Estero.» -/
def electedSenators : Nat := 200
def senatorsAbroad : Nat := 4

/-- [COST:0:0 art. 56] «dividendo il numero degli abitanti della Repubblica, quale risulta dall'ultimo
    censimento generale della popolazione, per trecentonovantadue»: the divisor is exactly the number
    of deputies elected in Italy. -/
theorem divisor_is_domestic_seats : deputies - deputiesAbroad = 392 := by decide

/-! ## Apportionment by whole quotients and largest remainders -/

/-- Seats from whole quotients: `⌊population · seats / total⌋`. -/
def wholeQuotient (seats total population : Nat) : Nat := population * seats / total

def seatsByQuotient (seats total : Nat) (populations : List Nat) : Nat :=
  (populations.map (wholeQuotient seats total)).sum

private theorem quotient_bounds (seats total : Nat) (ht : 0 < total) (ps : List Nat) :
    seatsByQuotient seats total ps * total ≤ ps.sum * seats ∧
    ps.sum * seats ≤ (seatsByQuotient seats total ps + ps.length) * total := by
  induction ps with
  | nil => simp [seatsByQuotient]
  | cons p ps ih =>
      obtain ⟨lo, hi⟩ := ih
      have h1 := Nat.div_mul_le_self (p * seats) total
      have h2 := Nat.lt_div_mul_add (a := p * seats) ht
      simp only [seatsByQuotient, wholeQuotient, List.map_cons, List.sum_cons, List.length_cons] at *
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega

/-- [COST:0:0 art. 56] «sulla base dei quozienti interi e dei piu' alti resti»: the rule always works
    out. The whole quotients never hand out more than the seats, and what is left is at most one seat
    per constituency, so one further seat for each of the largest remainders fills the house. -/
theorem largest_remainder_well_defined (seats : Nat) (ps : List Nat) (h : 0 < ps.sum) :
    seatsByQuotient seats ps.sum ps ≤ seats ∧
    seats - seatsByQuotient seats ps.sum ps ≤ ps.length := by
  obtain ⟨lo, hi⟩ := quotient_bounds seats ps.sum h ps
  have a : seatsByQuotient seats ps.sum ps ≤ seats :=
    Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm seats]; exact lo) h
  have b : seats ≤ seatsByQuotient seats ps.sum ps + ps.length :=
    Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm seats]; exact hi) h
  exact ⟨a, by omega⟩

/-- [COST:0:0 art. 57] «Nessuna Regione o Provincia autonoma puo' avere un numero di senatori inferiore
    a tre; il Molise ne ha due, la Valle d'Aosta uno.» -/
inductive Territory where
  | molise | valleDAosta | other
  deriving DecidableEq, Repr

def Territory.minimumSenators : Territory → Nat
  | .molise => 2
  | .valleDAosta => 1
  | .other => 3

/-- The minima (17 other regions and the two autonomous provinces of Trento and Bolzano) take 60 of the
    196 domestic seats; the rest follows population. -/
theorem minima_fit :
    19 * Territory.minimumSenators .other + Territory.minimumSenators .molise
      + Territory.minimumSenators .valleDAosta = 60 ∧ electedSenators - senatorsAbroad = 196 := by
  decide

/-! ## Ages -/

/-- Offices with an age limit in the Constitution. -/
inductive Office where
  | voter              -- art. 48 with art. 2 c.c.; also for the Senate, art. 58
  | deputy
  | senator
  | president
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2] «La maggiore eta' e' fissata al compimento del diciottesimo anno.»
    [COST:0:0 art. 48] «Sono elettori tutti i cittadini, uomini e donne, che hanno raggiunto la maggiore
    eta'.»
    [COST:0:0 art. 56] «Sono eleggibili a deputati tutti gli elettori che nel giorno delle elezioni
    hanno compiuto i venticinque anni di eta'.»
    [COST:0:0 art. 58] «Sono eleggibili a senatori gli elettori che hanno compiuto il quarantesimo
    anno.»
    [COST:0:0 art. 84] «ogni cittadino che abbia compiuto cinquanta anni d'eta'» -/
def Office.minimumAge : Office → Nat
  | .voter => 18
  | .deputy => 25
  | .senator => 40
  | .president => 50

def oldEnough (o : Office) (birth on : Date) : Bool :=
  decide ((o.minimumAge : Int) ≤ completedAgeYears birth on)

/-- Who is old enough to be President is old enough for every other office. -/
theorem president_age_suffices (o : Office) (birth on : Date)
    (h : oldEnough .president birth on = true) : oldEnough o birth on = true := by
  simp only [oldEnough, decide_eq_true_eq] at *
  cases o <;> simp only [Office.minimumAge] at * <;> omega

/-! ## Senators for life, terms, dissolution -/

/-- [COST:0:0 art. 59] «Il numero complessivo dei senatori in carica nominati dal Presidente della
    Repubblica non puo' in alcun caso essere superiore a cinque.» Former Presidents are not counted. -/
def mayAppointSenator (appointedInOffice : Nat) : Prop := appointedInOffice < 5

/-- [COST:0:0 art. 60] «La Camera dei deputati e il Senato della Repubblica sono eletti per cinque
    anni.» An extension by law in case of war (same article) is not modelled. -/
def endOfLegislature (elected : Date) : Date := elected.addYears 5

/-- [COST:0:0 art. 85] «Il Presidente della Repubblica e' eletto per sette anni.» -/
def endOfPresidency (swornIn : Date) : Date := swornIn.addYears 7

/-- `d` lies in the `n` months before `stop`. -/
def inLastMonths (n : Nat) (stop d : Date) : Prop := stop < d.addMonths n ∧ d ≤ stop

instance (n : Nat) (stop d : Date) : Decidable (inLastMonths n stop d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- [COST:0:0 art. 88] «Non puo' esercitare tale facolta' negli ultimi sei mesi del suo mandato, salvo
    che essi coincidano in tutto o in parte con gli ultimi sei mesi della legislatura.»
    The exception looks at the two periods, not at the day of dissolution: they overlap when each
    starts no later than the other ends. -/
def mayDissolve (presidencyEnd legislatureEnd today : Date) : Prop :=
  ¬ inLastMonths 6 presidencyEnd today ∨
    (presidencyEnd < legislatureEnd.addMonths 6 ∧ legislatureEnd < presidencyEnd.addMonths 6)

instance (p l t : Date) : Decidable (mayDissolve p l t) := inferInstanceAs (Decidable (_ ∨ _))

/-- A presidency that ends on 3 February 2029. Dissolution on 1 October 2028 is barred if the legislature
    runs until October 2030, and allowed if it ends on 1 May 2029, since the two last half-years then
    overlap. On 1 July 2028 the last half-year has not begun, and dissolution is free. -/
theorem white_semester_example :
    ¬ mayDissolve ⟨2029, 2, 3⟩ ⟨2030, 10, 13⟩ ⟨2028, 10, 1⟩ ∧
    mayDissolve ⟨2029, 2, 3⟩ ⟨2029, 5, 1⟩ ⟨2028, 10, 1⟩ ∧
    mayDissolve ⟨2029, 2, 3⟩ ⟨2030, 10, 13⟩ ⟨2028, 7, 1⟩ := by
  decide

end ItalianLaw.Constitution.Parliament
