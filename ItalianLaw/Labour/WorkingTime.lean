import ItalianLaw.Core.Terms

/-!
# Working time

D.Lgs. 66/2003: rest, breaks, the weekly average with its reference period, overtime, night work,
annual leave and the penalties, with the most hours that the rules allow together.

Durations are whole minutes. The general regime is modelled: not the sectors excluded by artt. 2 and 16,
nor the derogations by collective agreement or decree of art. 17, nor split shifts and stand-by duty.
A company-level or territorial agreement under art. 8 of D.L. 138/2011 may set aside, within its limits, the rules stated here on working time: see
`Labour.UnionRights`, `CompanyAgreement.bindsAll`.

LEFT OUT DLGS:2003:66 5: overtime beyond the 250 hours in the cases of paragraph 4, and the terms set by collective agreements
LEFT OUT DLGS:2003:66 7: work split over the day and stand-by duty, whose rest need not be consecutive
LEFT OUT DLGS:2003:66 8: longer breaks and breaks counted as work under collective agreements and the decrees of 1923
LEFT OUT DLGS:2003:66 9: shift changes, split work, railways and agreements (para. 2), and the choice of a day other than Sunday
LEFT OUT DLGS:2003:66 10: other ways of taking the leave in collective agreements, and the categories of art. 2(2)
LEFT OUT DLGS:2003:66 13: longer reference periods of collective agreements, listed hazardous work, bakeries, pay and shorter hours for night workers
LEFT OUT DLGS:2003:66 16: the exceptions from the normal week of forty hours
LEFT OUT DLGS:2003:66 17: derogations; executives and others whose time is not measured; mobile workers
LEFT OUT DLGS:2003:66 18: collective agreements for fishing, and how the hours of rest may be divided
-/

namespace ItalianLaw.Labour.WorkingTime

open ItalianLaw.Core

/-! ## Rest and breaks: one shift -/

/-- A shift, from its beginning to its end, with the break inside it (taken as one), and the free time up to the
    beginning of the next shift. -/
structure Shift where
  length : Nat
  breaks : Nat
  gapAfter : Nat
  deriving DecidableEq, Repr

/-- [DLGS:2003:66 art. 1] «qualsiasi periodo in cui il lavoratore sia al lavoro, a disposizione del datore
    di lavoro e nell'esercizio della sua attivita' o delle sue funzioni». Reading adopted: the break of
    art. 8 is not working time, unless a collective agreement says so. -/
def Shift.worked (s : Shift) : Nat := s.length - s.breaks

/-- [DLGS:2003:66 art. 7] «il lavoratore ha diritto a undici ore di riposo consecutivo ogni ventiquattro
    ore.» Reading adopted: the twenty-four hours run from the beginning of the shift, so eleven hours
    must follow its end within them. -/
def Shift.dailyRest (s : Shift) : Prop := 660 ≤ s.gapAfter ∧ s.length + 660 ≤ 1440

/-- [DLGS:2003:66 art. 8] «Qualora l'orario di lavoro giornaliero ecceda il limite di sei ore il
    lavoratore deve beneficiare di un intervallo per pausa» and, without a collective agreement, «di
    durata non inferiore a dieci minuti». -/
def Shift.breakGiven (s : Shift) : Prop := 360 < s.worked → 10 ≤ s.breaks

def Shift.lawful (s : Shift) : Prop := s.dailyRest ∧ s.breakGiven

instance (s : Shift) : Decidable s.dailyRest := inferInstanceAs (Decidable (_ ∧ _))
instance (s : Shift) : Decidable s.breakGiven := inferInstanceAs (Decidable (_ → _))
instance (s : Shift) : Decidable s.lawful := inferInstanceAs (Decidable (_ ∧ _))

/-- No limit of the day is written in the decree, but the rest implies one: a shift lasts at most
    thirteen hours and holds at most twelve hours and fifty minutes of work. -/
theorem longest_day (s : Shift) (h : s.lawful) : s.length ≤ 13 * 60 ∧ s.worked ≤ 12 * 60 + 50 := by
  obtain ⟨⟨_, h2⟩, h3⟩ := h
  unfold Shift.breakGiven Shift.worked at h3
  unfold Shift.worked
  omega

/-- The bound is reached. -/
theorem longest_day_reached :
    Shift.lawful ⟨780, 10, 660⟩ ∧ Shift.worked ⟨780, 10, 660⟩ = 12 * 60 + 50 := by decide

/-- A day of exactly six hours needs no break; one minute more needs ten. -/
theorem break_threshold (gap : Nat) :
    Shift.breakGiven ⟨360, 0, gap⟩ ∧ ¬ Shift.breakGiven ⟨361, 0, gap⟩ := by
  simp [Shift.breakGiven, Shift.worked]

/-! ## Weekly rest and the longest week -/

/-- Whole periods of twenty-four hours in the free time after a shift, beyond the eleven hours of daily
    rest. [DLGS:2003:66 art. 9] «Il lavoratore ha diritto ogni sette giorni a un periodo di riposo di
    almeno ventiquattro ore consecutive, di regola in coincidenza con la domenica, da cumulare con le ore
    di riposo giornaliero di cui all'articolo 7.» -/
def Shift.weeklyRests (s : Shift) : Nat := (s.gapAfter - 660) / 1440

def totalWorked (l : List Shift) : Nat := (l.map Shift.worked).sum
def totalElapsed (l : List Shift) : Nat := (l.map fun s => s.length + s.gapAfter).sum
def totalWeeklyRests (l : List Shift) : Nat := (l.map Shift.weeklyRests).sum

/-- The shifts fill exactly `weeks` weeks, each with its daily rest and break, and there is one weekly
    rest for each week. [DLGS:2003:66 art. 9] «Il suddetto periodo di riposo consecutivo e' calcolato come
    media in un periodo non superiore a quattordici giorni». For `weeks = 1` this is the rule without
    the average, for `weeks = 2` the longest period over which the average may be taken. -/
def Roster (weeks : Nat) (l : List Shift) : Prop :=
  (∀ s ∈ l, s.lawful) ∧ totalElapsed l = weeks * 10080 ∧ weeks ≤ totalWeeklyRests l

instance (w : Nat) (l : List Shift) : Decidable (Roster w l) := inferInstanceAs (Decidable (_ ∧ _))

private theorem density (l : List Shift) (h : ∀ s ∈ l, s.lawful) :
    144 * totalWorked l + 77 * 1440 * totalWeeklyRests l ≤ 77 * totalElapsed l := by
  induction l with
  | nil => simp [totalWorked, totalElapsed, totalWeeklyRests]
  | cons s l ih =>
      have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      obtain ⟨⟨h1, h2⟩, h3⟩ := h s List.mem_cons_self
      unfold Shift.breakGiven Shift.worked at h3
      simp only [totalWorked, totalElapsed, totalWeeklyRests, List.map_cons, List.sum_cons] at *
      unfold Shift.worked Shift.weeklyRests at *
      omega

/-- **The longest week.** Daily rest, weekly rest and breaks together leave at most seventy-seven hours of
    work for each week, however the shifts are laid out, also when the weekly rest is averaged. The
    decree states no such number; it follows from artt. 7, 8 and 9. -/
theorem longest_week (weeks : Nat) (l : List Shift) (h : Roster weeks l) :
    totalWorked l ≤ weeks * (77 * 60) := by
  obtain ⟨h1, h2, h3⟩ := h
  have := density l h1
  omega

def longDay : Shift := ⟨780, 10, 660⟩
def longDayThenRest : Shift := ⟨780, 10, 660 + 1440⟩

/-- Six days of 12 hours 50 minutes and a day off reach the bound. -/
theorem longest_week_reached :
    let l := List.replicate 5 longDay ++ [longDayThenRest]
    Roster 1 l ∧ totalWorked l = 77 * 60 := by decide

/-- With the average over fourteen days twelve such days may follow each other. -/
theorem twelve_days_in_a_row :
    let l := List.replicate 11 longDay ++ [⟨780, 10, 660 + 2 * 1440⟩]
    Roster 2 l ∧ totalWorked l = 2 * (77 * 60) := by decide

/-- More shifts do not mean more hours: with seven or more in the week the rests between them bring the
    most down to 67 hours. -/
theorem no_seven_long_days (l : List Shift) (h : Roster 1 l) (n : 6 < l.length) :
    totalWorked l ≤ 67 * 60 := by
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ l : List Shift, (∀ s ∈ l, s.lawful) →
      totalWorked l + 660 * l.length + 1440 * totalWeeklyRests l ≤ totalElapsed l := by
    intro l h
    induction l with
    | nil => simp [totalWorked, totalElapsed, totalWeeklyRests]
    | cons s l ih =>
        have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
        obtain ⟨⟨h1, h2⟩, _⟩ := h s List.mem_cons_self
        simp only [totalWorked, totalElapsed, totalWeeklyRests, List.map_cons, List.sum_cons,
          List.length_cons] at *
        unfold Shift.worked Shift.weeklyRests at *
        omega
  have := key l h1
  omega

/-! ## The average of forty-eight hours -/

/-- What a collective agreement says on the reference period. -/
inductive Agreement where
  | none | extended | extendedForStatedReasons
  deriving DecidableEq, Repr

/-- [DLGS:2003:66 art. 4] «la durata media dell'orario di lavoro deve essere calcolata con riferimento a un
    periodo non superiore a quattro mesi» and «fino a sei mesi ovvero fino a dodici mesi a fronte di
    ragioni obiettive, tecniche o inerenti all'organizzazione del lavoro, specificate negli stessi
    contratti collettivi». -/
def Agreement.referenceMonths : Agreement → Nat
  | .none => 4
  | .extended => 6
  | .extendedForStatedReasons => 12

/-- Hours in one reference period, in minutes. -/
structure Period where
  /-- All days of the period. -/
  days : Nat
  /-- [DLGS:2003:66 art. 6] «I periodi di ferie annue e i periodi di assenza per malattia non sono presi in
      considerazione ai fini del computo della media di cui all'articolo 4.» -/
  leaveOrSickDays : Nat
  workedMinutes : Nat
  /-- [DLGS:2003:66 art. 6] «se il riposo compensativo di cui ha beneficiato il lavoratore e' previsto in
      alternativa o in aggiunta alla maggiorazione retributiva di cui al comma 5 dell'articolo 5, le ore
      di lavoro straordinario prestate non si computano ai fini della media» -/
  overtimeWithCompensatoryRest : Nat
  deriving DecidableEq, Repr

/-- [DLGS:2003:66 art. 4] «La durata media dell'orario di lavoro non puo' in ogni caso superare, per ogni
    periodo di sette giorni, le quarantotto ore, comprese le ore di lavoro straordinario.» -/
def Period.averageLawful (p : Period) : Prop :=
  7 * (p.workedMinutes - p.overtimeWithCompensatoryRest) ≤ 48 * 60 * (p.days - p.leaveOrSickDays)

instance (p : Period) : Decidable p.averageLawful := inferInstanceAs (Decidable (_ ≤ _))

/-- **Weeks of 77 hours pass the average for a while, never for good.** In four months of 120 days ten of them
    fit under it, if nearly nothing is worked in the rest; eleven do not. The limits of overtime are apart. -/
theorem weeks_of_77_hours (k : Nat) :
    Period.averageLawful ⟨120, 0, k * (77 * 60), 0⟩ ↔ k ≤ 10 := by
  unfold Period.averageLawful; simp only [Nat.sub_zero]; omega

/-- A longer reference period does not add one hour to the total of a year; it only moves the peak:
    in twelve months the average alone lets thirty-two such weeks follow each other. -/
theorem weeks_of_77_hours_in_a_year (k : Nat) :
    Period.averageLawful ⟨365, 0, k * (77 * 60), 0⟩ ↔ k ≤ 32 := by
  unfold Period.averageLawful; simp only [Nat.sub_zero]; omega

/-- Days of leave cannot be used to make room for longer weeks: the limit falls with them. -/
theorem leave_gives_no_room (p : Period) (extra : Nat)
    (h : Period.averageLawful { p with leaveOrSickDays := p.leaveOrSickDays + extra }) :
    p.averageLawful := by
  unfold Period.averageLawful at *; simp only at h
  have : p.days - (p.leaveOrSickDays + extra) ≤ p.days - p.leaveOrSickDays := by omega
  exact Nat.le_trans h (Nat.mul_le_mul_left _ this)

/-- FINDING: art. 6(2) empties the limit that art. 4(2) declares insuperable in every case. Where a collective agreement
    provides for compensatory rest (art. 5(5)) and the worker has had it, the overtime is left out of the average
    altogether, and the length of that rest is not asked. If all overtime above forty hours is of that kind, every number of hours
    passes the test of the average; only the rest periods still bind. -/
theorem compensatory_rest_empties_average (days worked : Nat) :
    Period.averageLawful ⟨days, 0, worked, worked - 40 * 60 * days / 7⟩ := by
  unfold Period.averageLawful; simp only [Nat.sub_zero]; omega

/-! ## Normal hours and overtime -/

/-- [DLGS:2003:66 art. 3] «L'orario normale di lavoro e' fissato in 40 ore settimanali.» -/
def normalWeek : Nat := 40

/-- [DLGS:2003:66 art. 1] «e' il lavoro prestato oltre l'orario normale di lavoro cosi' come definito
    all'articolo 3» -/
def overtime (hours : Nat) : Nat := hours - normalWeek

def yearlyOvertime (weeks : List Nat) : Nat := (weeks.map overtime).sum

/-- [DLGS:2003:66 art. 5] «In difetto di disciplina collettiva applicabile, il ricorso al lavoro
    straordinario e' ammesso soltanto previo accordo tra datore di lavoro e lavoratore per un periodo che
    non superi le duecentocinquanta ore annuali.» Whole hours. In the cases of paragraph 4 overtime «e' inoltre ammesso»
    (exceptional needs, *forza maggiore*, fairs and the like): `weeks` must not contain the hours of that kind. -/
def overtimeLawful (agreedWithWorker : Bool) (weeks : List Nat) : Prop :=
  yearlyOvertime weeks = 0 ∨ (agreedWithWorker = true ∧ yearlyOvertime weeks ≤ 250)

instance (a : Bool) (w : List Nat) : Decidable (overtimeLawful a w) := inferInstanceAs (Decidable (_ ∨ _))

private theorem hours_le (weeks : List Nat) :
    weeks.sum ≤ normalWeek * weeks.length + yearlyOvertime weeks := by
  induction weeks with
  | nil => simp
  | cons w l ih =>
      simp only [yearlyOvertime, List.sum_cons, List.length_cons, List.map_cons, overtime, normalWeek] at *
      omega

/-- **The most hours in a year** where no collective agreement applies, apart from the cases of art. 5(4): forty-eight weeks
    remain after four of leave, and 2170 hours of work, whatever their distribution. -/
theorem most_hours_in_a_year (agreed : Bool) (weeks : List Nat) (hn : weeks.length ≤ 48)
    (h : overtimeLawful agreed weeks) : weeks.sum ≤ 2170 := by
  have := hours_le weeks
  unfold normalWeek at this
  rcases h with h | ⟨_, h⟩ <;> omega

/-- Without a collective agreement and outside art. 5(4) the average of 48 hours is therefore not what binds over a year: it
    would allow 2304 hours, 134 more than art. 5. A week of 48 hours can be kept for thirty-one weeks. -/
theorem overtime_cap_binds_first (n : Nat) :
    48 * 48 = 2170 + 134 ∧ (overtimeLawful true (List.replicate n 48) ↔ n ≤ 31) := by
  refine ⟨by decide, ?_⟩
  simp only [overtimeLawful, yearlyOvertime, overtime, normalWeek, List.map_replicate,
    List.sum_replicate_nat, true_and]
  omega

/-! ## Night work -/

/-- A window of the clock, in minutes from midnight; the evening before is negative. -/
structure Window where
  start : Int
  stop : Int
  deriving DecidableEq, Repr

/-- [DLGS:2003:66 art. 1] «periodo di almeno sette ore consecutive comprendenti l'intervallo tra la
    mezzanotte e le cinque del mattino» -/
def Window.isNightPeriod (w : Window) : Prop := w.start + 420 ≤ w.stop ∧ w.start ≤ 0 ∧ 300 ≤ w.stop

instance (w : Window) : Decidable w.isNightPeriod := inferInstanceAs (Decidable (_ ∧ _))

/-- Work from `a` to `b` that falls in the window. -/
def Window.overlap (w : Window) (a b : Int) : Int := max 0 (min w.stop b - max w.start a)

/-- [DLGS:2003:66 art. 1] «qualsiasi lavoratore che durante il periodo notturno svolga almeno tre ore del
    suo tempo di lavoro giornaliero impiegato in modo normale» -/
def nightWorkerByHabit (w : Window) (a b : Int) : Prop := 180 ≤ w.overlap a b

instance (w : Window) (a b : Int) : Decidable (nightWorkerByHabit w a b) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- [DLGS:2003:66 art. 1] «In difetto di disciplina collettiva e' considerato lavoratore notturno qualsiasi
    lavoratore che svolga per almeno tre ore lavoro notturno per un minimo di ottanta giorni lavorativi
    all'anno; il suddetto limite minimo e' riproporzionato in caso di lavoro a tempo parziale». The part
    time is `partHours` out of `fullHours`; the proportion is compared exactly. -/
def nightWorkerByDays (nights partHours fullHours : Nat) : Prop :=
  80 * partHours ≤ nights * fullHours

/-- A window of exactly seven hours begins between 22:00 and midnight. -/
theorem night_period_start (w : Window) (h7 : w.stop = w.start + 420) :
    w.isNightPeriod ↔ -120 ≤ w.start ∧ w.start ≤ 0 := by
  unfold Window.isNightPeriod; omega

/-- FINDING: the decree does not fix the night period, only its least extent, and nobody is told to
    choose. The same evening shift (22:00 to 01:00) makes a night worker if the period is 22–05 and does
    not if it is 24–07. -/
theorem night_worker_depends_on_window :
    ∃ v w : Window, v.isNightPeriod ∧ w.isNightPeriod ∧
      nightWorkerByHabit v (-120) 60 ∧ ¬ nightWorkerByHabit w (-120) 60 :=
  ⟨⟨-120, 300⟩, ⟨0, 420⟩, by decide⟩

/-- [DLGS:2003:66 art. 11] «E' in ogni caso vietato adibire le donne al lavoro, dalle ore 24 alle ore 6,
    dall'accertamento dello stato di gravidanza fino al compimento di un anno di eta' del bambino.» -/
def forbiddenToPregnant (a b : Int) : Prop := 0 < Window.overlap ⟨0, 360⟩ a b

instance (a b : Int) : Decidable (forbiddenToPregnant a b) := inferInstanceAs (Decidable (_ < _))

/-- The prohibition has a clock of its own: it leaves the hours from 22:00 to midnight free, which may
    be in the night period, and holds in any night period from midnight to five. -/
theorem prohibition_and_night_period :
    (∃ w : Window, w.isNightPeriod ∧ 0 < w.overlap (-120) 0 ∧ ¬ forbiddenToPregnant (-120) 0) ∧
    ∀ a b : Int, 0 ≤ a → a < b → b ≤ 300 → forbiddenToPregnant a b := by
  refine ⟨⟨⟨-120, 300⟩, by decide⟩, ?_⟩
  intro a b h1 h2 h3
  unfold forbiddenToPregnant Window.overlap; simp only; omega

/-- [DLGS:2003:66 art. 13] «L'orario di lavoro dei lavoratori notturni non puo' superare le otto ore in
    media nelle ventiquattro ore». Reading adopted: without a collective agreement, eight hours in each shift, since the
    article leaves only to such agreements «un periodo di riferimento piu' ampio» for the average. -/
def nightShiftLawful (s : Shift) : Prop := s.lawful ∧ s.worked ≤ 480

/-- With the weekly rest a night worker so protected reaches 48 hours at most in six shifts: the general
    average of art. 4 is then met without further control. -/
theorem night_week_within_average (l : List Shift) (h : ∀ s ∈ l, nightShiftLawful s) (n : l.length ≤ 6) :
    totalWorked l ≤ 48 * 60 := by
  have key : ∀ l : List Shift, (∀ s ∈ l, nightShiftLawful s) → totalWorked l ≤ 480 * l.length := by
    intro l h
    induction l with
    | nil => simp [totalWorked]
    | cons s l ih =>
        have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
        have := (h s List.mem_cons_self).2
        simp only [totalWorked, List.map_cons, List.sum_cons, List.length_cons] at *
        omega
  have := key l h
  omega

/-! ## Annual leave -/

/-- [DLGS:2003:66 art. 10] «il prestatore di lavoro ha diritto ad un periodo annuale di ferie retribuite non
    inferiore a quattro settimane» and «va goduto per almeno due settimane, consecutive in caso di
    richiesta del lavoratore, nel corso dell'anno di maturazione e, per le restanti due settimane, nei 18
    mesi successivi al termine dell'anno di maturazione». `inYear` and `later` are days taken within the
    year and within the following eighteen months. -/
def leaveTaken (inYear later : Nat) : Prop := 14 ≤ inYear ∧ 28 ≤ inYear + later

/-- Last day for the leave of a year, if the year of accrual is the calendar year. -/
def leaveDeadline (year : Int) : Date := Date.addMonths ⟨year, 12, 31⟩ 18

/-- It is always 30 June of the second year after. -/
theorem leave_deadline_is_june (year : Int) : leaveDeadline year = ⟨year + 2, 6, 30⟩ := by
  simp [leaveDeadline, Date.addMonths, daysInMonth]

/-- [DLGS:2003:66 art. 10] «Il predetto periodo minimo di quattro settimane non puo' essere sostituito dalla
    relativa indennita' per ferie non godute, salvo il caso di risoluzione del rapporto di lavoro.» Only
    days granted beyond the minimum may be paid while the relationship lasts. -/
def payableLeaveDays (granted taken : Nat) (ended : Bool) : Nat :=
  if ended then granted - taken else granted - max taken 28

theorem minimum_leave_never_paid (granted taken : Nat) (h : granted ≤ 28) :
    payableLeaveDays granted taken false = 0 := by
  simp only [payableLeaveDays, Bool.false_eq_true, ↓reduceIte]; omega

/-! ## Public holidays -/

/-- A holiday of art. 2 L. 260/1949 other than a Sunday, for a worker paid by the hour. -/
structure Holiday where
  /-- 25 April, 1 May, 2 June or 4 November. -/
  civil : Bool
  privateEmployer : Bool
  onSunday : Bool
  /-- Pay for the hours worked on that day, with the supplement for holiday work; 0 if not worked. -/
  hoursPay : Nat
  deriving DecidableEq, Repr

/-- [L:1949:260 art. 5] gives the treatment for «(2 giugno)», «(25 aprile)», «(1 maggio)» and «(4 novembre)».
    [L:1954:90 art. 3] «si estendono a tutte le ricorrenze festive previste dall'art. 2 della stessa legge,
    escluse le domeniche […] limitatamente ai lavoratori dipendenti da privati datori di lavoro, i quali
    siano retribuiti non in misura fissa». Not modelled: suspensions of more than two weeks. -/
def Holiday.covered (h : Holiday) : Bool := h.civil || h.privateEmployer

/-- Pay due by statute for the day, given the normal daily pay. [L:1949:260 art. 5] «oltre la normale
    retribuzione globale di fatto giornaliera, compreso ogni elemento accessorio, la retribuzione per le
    ore di lavoro effettivamente prestate» and «Qualora la festivita' ricorra nel giorno di domenica,
    spettera' ai lavoratori stessi […] anche una ulteriore retribuzione corrispondente all'aliquota
    giornaliera». -/
def Holiday.pay (h : Holiday) (daily : Nat) : Nat :=
  h.hoursPay + (if h.covered then daily * (if h.onSunday then 2 else 1) else 0)

/-- The new national holiday of Saint Francis was added to art. 2 but not to art. 5. Its first occurrence,
    4 October 2026, is a Sunday: a private employer owes the hourly worker who stays at home two daily
    wages, a public one nothing under these acts. -/
theorem saint_francis_2026 (daily : Nat) :
    (⟨2026, 10, 4⟩ : Date).isHolidayIT = true ∧ (⟨2026, 10, 4⟩ : Date).dayOfWeek = .sunday ∧
    Holiday.pay ⟨false, true, true, 0⟩ daily = 2 * daily ∧ Holiday.pay ⟨false, false, true, 0⟩ daily = 0 := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;> simp [Holiday.pay, Holiday.covered, Nat.mul_comm]

/-! ## Administrative penalties -/

inductive Breach where
  | average | weeklyRest | annualLeave | dailyRest
  deriving DecidableEq, Repr

/-- Workers concerned, and periods in which the breach occurred: reference periods of art. 4 for the
    average and the weekly rest, years for the leave, periods of twenty-four hours for the daily rest. -/
structure Case where
  breach : Breach
  workers : Nat
  periods : Nat
  deriving DecidableEq, Repr

inductive Tier where
  | first | second | third
  deriving DecidableEq, Repr

def Tier.rank : Tier → Nat
  | .first => 0 | .second => 1 | .third => 2

/-- [DLGS:2003:66 art. 18-bis] «Se la violazione si riferisce a piu' di dieci lavoratori ovvero si e'
    verificata in almeno cinque periodi di riferimento di cui all'articolo 4, commi 3 o 4»; for leave
    «Se la violazione si riferisce a piu' di cinque lavoratori ovvero si e' verificata in almeno due anni»
    and «ovvero si e' verificata in almeno quattro anni». -/
def Case.tier (c : Case) : Tier :=
  let (second, third) := if c.breach = .annualLeave then (2, 4) else (3, 5)
  if 10 < c.workers ∨ third ≤ c.periods then .third
  else if 5 < c.workers ∨ second ≤ c.periods then .second
  else .first

/-- Limits of the penalty as printed, in euros. [DLGS:2003:66 art. 18-bis] «da 100 a 750 euro» «da 400 a
    1.500 euro» «da 1.000 a 5.000 euro», leave «da 100 a 600 euro» «da 400 a 1.500 euro» «da 800 a 4.500
    euro», daily rest «da 50 a 150 euro» «da 300 a 1.000 euro» «da 900 a 1.500 euro». -/
def printedPenalty : Breach → Tier → Nat × Nat
  | .average, .first | .weeklyRest, .first => (100, 750)
  | .average, .second | .weeklyRest, .second => (400, 1500)
  | .average, .third | .weeklyRest, .third => (1000, 5000)
  | .annualLeave, .first => (100, 600)
  | .annualLeave, .second => (400, 1500)
  | .annualLeave, .third => (800, 4500)
  | .dailyRest, .first => (50, 150)
  | .dailyRest, .second => (300, 1000)
  | .dailyRest, .third => (900, 1500)

/-- The amounts due today, in cents. The printed figures were changed twice outside the text:
    [DLGS:2003:66 art. 18-bis] «con esclusione delle sanzioni previste per la violazione dell'articolo 10,
    comma 1, del medesimo decreto legislativo, sono raddoppiati» (D.L. 145/2013) and «del 20 per cento per
    quanto riguarda gli importi dovuti per la violazione delle disposizioni» (L. 145/2018, art. 1(445)(d)). By letter
    e) of the same paragraph the increase doubles, to 40 per cent, if the employer was punished for the same offences in
    the three years before (`punishedBefore`). Reading adopted: the increase applies to the doubled amounts, since it is
    one of the amounts due. -/
def penaltyDue (b : Breach) (t : Tier) (punishedBefore : Bool) : Nat × Nat :=
  let (lo, hi) := printedPenalty b t
  let factor := (if b = .annualLeave then 1 else 2) * (if punishedBefore then 140 else 120)
  (lo * factor, hi * factor)

/-- FINDING: the amounts printed in art. 18-bis(3) and (4) are not those due. In every case the real
    minimum and maximum are higher, 2.4 times for hours and rest and 1.2 times for leave, for an employer already
    punished 2.8 and 1.4 times. -/
theorem printed_amounts_understate (b : Breach) (t : Tier) (r : Bool) :
    100 * (printedPenalty b t).1 < (penaltyDue b t r).1 ∧
    100 * (printedPenalty b t).2 < (penaltyDue b t r).2 := by
  cases b <;> cases t <;> cases r <;> decide

/-- More workers or more periods never lead to a lower tier. -/
theorem tier_monotone (b : Breach) (w w' p p' : Nat) (hw : w ≤ w') (hp : p ≤ p') :
    (Case.tier ⟨b, w, p⟩).rank ≤ (Case.tier ⟨b, w', p'⟩).rank := by
  cases b <;> simp only [Case.tier, reduceCtorEq, ↓reduceIte] <;> (repeat' split) <;>
    simp only [Tier.rank] <;> omega

/-- For the daily rest the tiers do not overlap: the least penalty for six workers is twice the greatest
    for five. For the other breaches the ranges overlap. -/
theorem sixth_worker_cliff (r : Bool) :
    (penaltyDue .dailyRest .second r).1 = 2 * (penaltyDue .dailyRest .first r).2 ∧
    ∀ b, b ≠ .dailyRest → (penaltyDue b .second r).1 < (penaltyDue b .first r).2 := by
  refine ⟨by cases r <;> decide, ?_⟩
  intro b h; cases r <;> cases b <;> first | exact absurd rfl h | decide

/-- Reference periods touched by a breach that lasts without interruption for `months` from the beginning
    of the first. -/
def periodsTouched (months reference : Nat) : Nat := (months + reference - 1) / reference

/-- FINDING: repetition of a missing weekly rest is counted in reference periods of the *average* of
    art. 4, not in weeks. An employer of five workers or fewer who never grants the weekly rest stays in
    the lowest tier for eight months, and for two years where a collective agreement has set a reference
    period of twelve months for the average, which has nothing to do with the weekly rest. -/
theorem weekly_rest_repetition_is_slow (workers months : Nat) (hw : workers ≤ 5) (a : Agreement) :
    Case.tier ⟨.weeklyRest, workers, periodsTouched months a.referenceMonths⟩ = .first ↔
      months ≤ 2 * a.referenceMonths := by
  have h1 : ¬ 5 < workers := by omega
  have h2 : ¬ 10 < workers := by omega
  cases a <;>
    simp only [Case.tier, reduceCtorEq, ↓reduceIte, periodsTouched, Agreement.referenceMonths, h1, h2,
      false_or] <;> (repeat' split) <;> simp <;> omega

/-! ## Fishing vessels -/

/-- [DLGS:2003:66 art. 18] «Il numero massimo delle ore di lavoro a bordo non deve superare: 1) 14 ore in un
    periodo di 24 ore; 2) 72 ore per un periodo di sette giorni» -/
def fishingByWork (dayWork weekWork : Nat) : Prop := dayWork ≤ 14 ∧ weekWork ≤ 72

/-- [DLGS:2003:66 art. 18] «Il numero minimo delle ore di riposo non deve essere inferiore a: 1) 10 ore in
    un periodo di 24 ore; 2) 77 ore per un periodo di sette giorni.» All that is not work is rest. -/
def fishingByRest (dayWork weekWork : Nat) : Prop := 10 + dayWork ≤ 24 ∧ 77 + weekWork ≤ 168

/-- FINDING: art. 18(2) offers the two limits as alternatives (*ovvero*), but they agree only for the day.
    Whoever respects the first respects the second; the second also admits weeks of up to 91 hours, so
    the limit of 72 hours never binds an employer who relies on the hours of rest. Collective agreements may set other
    limits, and the average of the year, 48 hours a week, holds beside both. -/
theorem fishing_limits_disagree :
    (∀ d w, fishingByWork d w → fishingByRest d w) ∧
    (∀ w, w ≤ 91 → fishingByRest 14 w) ∧ ¬ fishingByWork 14 91 := by
  unfold fishingByWork fishingByRest
  refine ⟨?_, ?_, by decide⟩ <;> omega

end ItalianLaw.Labour.WorkingTime
