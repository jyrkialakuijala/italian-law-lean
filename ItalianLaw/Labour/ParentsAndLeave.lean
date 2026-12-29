import ItalianLaw.Labour.Dismissal

/-!
# Maternity, paternity and parental leave

D.Lgs. 151/2001 as in force from 1 January 2026: maternity and paternity leave, parental leave of both
parents together with its pay, daily rests, sickness of the child, prohibition of dismissal.

Parental leave is counted in thirtieths of a month, so that single days can be taken; pay in per cent of
the reference pay of art. 23. Not modelled: hourly leave, self-employed parents, public employment, the
rules for security forces, and adoption except where it is mentioned.

LEFT OUT DLGS:2001:151 16: return to work after the loss of the child (para. 1-bis), and since judgment 116/2011 the leave put off until a premature child comes home from hospital
LEFT OUT DLGS:2001:151 20: the jobs, listed by decree, in which the flexible placement is not allowed
LEFT OUT DLGS:2001:151 22: effects of the leave on seniority, holidays and the mobility lists
LEFT OUT DLGS:2001:151 27-bis: written notice of five days; since judgment 115/2025 the leave also belongs to the second mother in the civil register
LEFT OUT DLGS:2001:151 32: leave by the hour, notice to the employer, security and rescue forces
LEFT OUT DLGS:2001:151 33: no extension while the child is in full-time care, unless the doctors ask for the parent
LEFT OUT DLGS:2001:151 34: effects on seniority, holidays and yearly bonus
LEFT OUT DLGS:2001:151 47: certificates; days of holiday interrupted when the child is in hospital
LEFT OUT DLGS:2001:151 54: ban on suspension and on collective dismissal in the protected time, with its exceptions; penalties; adoption
-/

namespace ItalianLaw.Labour.ParentsAndLeave

open ItalianLaw.Core

/-! ## Maternity leave -/

/-- How the five months are placed around the birth. [DLGS:2001:151 art. 16] «durante i due mesi precedenti
    la data presunta del parto» «durante i tre mesi dopo il parto»; [DLGS:2001:151 art. 20] «a partire dal
    mese precedente la data presunta del parto e nei quattro mesi successivi al parto»;
    [DLGS:2001:151 art. 16] «esclusivamente dopo l'evento del parto entro i cinque mesi successivi allo
    stesso». The last two need a medical certificate, which is an input. -/
inductive Placement where
  | ordinary | flexible | allAfter
  deriving DecidableEq, Repr

def Placement.monthsBefore : Placement → Nat
  | .ordinary => 2 | .flexible => 1 | .allAfter => 0

def Placement.monthsAfter : Placement → Nat
  | .ordinary => 3 | .flexible => 4 | .allAfter => 5

def Placement.available (certificate : Bool) : Placement → Bool
  | .ordinary => true
  | .flexible | .allAfter => certificate

/-- No choice changes the length. -/
theorem five_months_always (p : Placement) : p.monthsBefore + p.monthsAfter = 5 := by
  cases p <;> rfl

/-- Leave in the ordinary placement in days, when the two months before are `before` days long, the three
    after `after` days, and the birth comes `late` days after the expected date (negative if early).
    [DLGS:2001:151 art. 16] «per il periodo intercorrente tra la data presunta e la data effettiva del
    parto» and «durante i giorni non goduti prima del parto, qualora il parto avvenga in data anticipata
    rispetto a quella presunta. Tali giorni si aggiungono al periodo di congedo di maternita' dopo il
    parto, anche qualora la somma dei periodi di cui alle lettere a) e c) superi il limite complessivo di
    cinque mesi.» Reading adopted: all days from the birth to the expected date are added. -/
def maternityDays (before after : Nat) (late : Int) : Int :=
  if 0 ≤ late then before + late + after
  else max 0 (before + late) + after + (-late)

/-- The day of the birth never shortens the leave. -/
theorem never_less_than_five_months (before after : Nat) (late : Int) :
    (before + after : Int) ≤ maternityDays before after late := by
  unfold maternityDays; split <;> omega

/-- The leave is longer than the five months exactly when the child comes late, or before the leave has
    even begun. This is what the closing words of letter d) provide for: if only the days of the two
    months could be recovered, the sum would never exceed five months and the words would be idle. -/
theorem longer_iff (before after : Nat) (late : Int) :
    (before + after : Int) < maternityDays before after late ↔ 0 < late ∨ late < -before := by
  unfold maternityDays; split <;> omega

/-- [DLGS:2001:151 art. 22] «un'indennita' giornaliera pari all'80 per cento della retribuzione per tutto il
    periodo del congedo di maternita'»; [DLGS:2001:151 art. 29] «per tutto il periodo un'indennita'
    giornaliera pari al 100 per cento della retribuzione» for the father's compulsory leave. -/
def maternityPayPercent : Nat := 80
def fatherPayPercent : Nat := 100

/-- Working days of the father's own leave. [DLGS:2001:151 art. 27-bis] «per un periodo di dieci giorni
    lavorativi» and «In caso di parto plurimo, la durata del congedo e' aumentata a venti giorni
    lavorativi.» -/
def fatherDays (multipleBirth : Bool) : Nat := if multipleBirth then 20 else 10

/-- [DLGS:2001:151 art. 27-bis] «dai due mesi precedenti la data presunta del parto ed entro i cinque mesi
    successivi». `twoMonthsBefore` is the day two months before the expected date. The text names only the expected date and
    does not say whether the five months follow that or the birth: `fiveMonthsFrom` is the day that the caller takes. -/
def fatherWindow (twoMonthsBefore fiveMonthsFrom day : Date) : Prop :=
  twoMonthsBefore ≤ day ∧ day ≤ fiveMonthsFrom.addMonths 5

/-! ## Parental leave: how long -/

/-- Parental leave taken for one child, in thirtieths of a month. -/
structure Parental where
  mother : Nat
  father : Nat
  deriving DecidableEq, Repr

def months (n : Nat) : Nat := 30 * n

/-- [DLGS:2001:151 art. 32] «Qualora il padre lavoratore eserciti il diritto di astenersi dal lavoro per un
    periodo continuativo o frazionato non inferiore a tre mesi, il limite complessivo dei congedi
    parentali dei genitori e' elevato a undici mesi.» -/
def Parental.fatherBonus (p : Parental) : Prop := months 3 ≤ p.father

instance (p : Parental) : Decidable p.fatherBonus := inferInstanceAs (Decidable (_ ≤ _))

/-- [DLGS:2001:151 art. 32] «non possono complessivamente eccedere il limite di dieci mesi, fattosalvo il
    disposto del comma 2», «alla madre lavoratrice, trascorso il periodo di congedo di maternita' di cui
    al Capo III, per un periodo continuativo o frazionato non superiore a sei mesi» and «al padre
    lavoratore, dalla nascita del figlio, per un periodo continuativo o frazionato non superiore a sei
    mesi, elevabile a sette nel caso di cui al comma 2». -/
def Parental.lawful (p : Parental) : Prop :=
  p.mother ≤ months 6 ∧ p.father ≤ (if p.fatherBonus then months 7 else months 6) ∧
    p.mother + p.father ≤ (if p.fatherBonus then months 11 else months 10)

instance (p : Parental) : Decidable p.lawful := inferInstanceAs (Decidable (_ ∧ _))

/-- [DLGS:2001:151 art. 32] «non superiore a undici mesi, qualora vi sia un solo genitore» or one with sole
    custody. -/
def singleParentLimit : Nat := months 11

/-- FINDING: of the five limits written in art. 32 two never bind. The general limit of ten months cannot be
    reached: a father who takes three months raises it to eleven, and with one who takes less the parents
    stay under nine. The father's six months do not bind either, since whoever takes more has taken at
    least three and is entitled to seven. The rule is equivalent to: mother six, father seven, together
    eleven. -/
theorem ten_month_limit_never_binds (p : Parental) :
    (p.lawful ↔ p.mother ≤ months 6 ∧ p.father ≤ months 7 ∧ p.mother + p.father ≤ months 11) ∧
    (p.lawful → ¬ p.fatherBonus → p.mother + p.father < months 9) := by
  unfold Parental.lawful Parental.fatherBonus months
  constructor
  · by_cases k : 30 * 3 ≤ p.father <;> simp only [k, ↓reduceIte] <;> omega
  · intro h k; simp only [k, ↓reduceIte] at h; omega

/-- **The most both parents can take is eleven months**, as much as a single parent, and only with at least
    five by the father. -/
theorem eleven_months_need_the_father (p : Parental) (h : p.lawful) :
    p.mother + p.father ≤ singleParentLimit ∧
    (p.mother + p.father = singleParentLimit → months 5 ≤ p.father) := by
  have := (ten_month_limit_never_binds p).1.mp h
  unfold singleParentLimit months at *; omega

/-- If the father takes nothing the family has six months, not ten: the rest cannot be transferred. -/
theorem without_father_six_months (mother : Nat) : Parental.lawful ⟨mother, 0⟩ ↔ mother ≤ months 6 := by
  rw [(ten_month_limit_never_binds _).1]; unfold months; simp only; omega

/-- [DLGS:2001:151 art. 32] «nei primi suoi quattordici anni di vita» -/
def parentalAge (birth day : Date) : Prop := birth ≤ day ∧ completedAgeYears birth day < 14

/-- For an adopted child [DLGS:2001:151 art. 36] «entro quattordici anni dall'ingresso del minore in
    famiglia, e comunque non oltre il raggiungimento della maggiore eta'». -/
def parentalAgeAdopted (birth entry day : Date) : Prop :=
  entry ≤ day ∧ completedAgeYears entry day < 14 ∧ completedAgeYears birth day < 18

/-- [DLGS:2001:151 art. 33] «per un periodo massimo, comprensivo dei periodi di cui all'articolo 32, non
    superiore a tre anni» for a child with a severe disability: what may be added to the ordinary leave. -/
def disabilityExtension (taken : Nat) : Nat := months 36 - taken

theorem extension_at_least_25_months (p : Parental) (h : p.lawful) :
    months 25 ≤ disabilityExtension (p.mother + p.father) := by
  have := (eleven_months_need_the_father p h).1
  unfold disabilityExtension singleParentLimit months at *; omega

/-! ## Parental leave: how it is paid -/

/-- Time that may be paid at 80 per cent instead of 30, by the end of the maternity or paternity leave of
    the parent; `none` for an end before 2024, for which the text in force gives no measure.
    [DLGS:2001:151 art. 34] «elevata, in alternativa tra i genitori, per la durata massima complessiva di
    due mesi fino al sesto anno di vita del bambino, alla misura dell'80 per cento della retribuzione e,
    per la durata massima di un ulteriore mese fino al sesto anno di vita del bambino, all'80 per cento
    della retribuzione» and «successivamente al 31 dicembre 2023 e al 31 dicembre 2024». -/
def raisedTime (maternityEnded : Date) : Option Nat :=
  if (⟨2024, 12, 31⟩ : Date) < maternityEnded then some (months 3)
  else if (⟨2023, 12, 31⟩ : Date) < maternityEnded then some (months 2)
  else none

/-- Time paid without regard to income. [DLGS:2001:151 art. 34] «a ciascun genitore lavoratore spetta per tre
    mesi, non trasferibili, un'indennita' pari al 30 per cento della retribuzione» and «in alternativa tra
    loro, ad un ulteriore periodo di congedo della durata complessiva di tre mesi, per i quali spetta
    un'indennita' pari al 30 per cento della retribuzione» -/
def Parental.own (p : Parental) : Nat := min p.mother (months 3) + min p.father (months 3)
def Parental.shared (p : Parental) : Nat :=
  min (months 3) ((p.mother - months 3) + (p.father - months 3))
def Parental.paid (p : Parental) : Nat := p.own + p.shared

/-- Pay in per cent of a month's pay, times thirty, for parents of equal pay. `beforeSix` is the leave taken
    before the child is six, `raised` the result of `raisedTime`, `lowIncome` whether the condition for
    the remaining time holds. [DLGS:2001:151 art. 34] «a condizione che il reddito individuale
    dell'interessato sia inferiore a 2,5 volte l'importo del trattamento minimo di pensione». Reading
    adopted: the higher rate falls on the three months of each parent that cannot be transferred. -/
def Parental.pay (p : Parental) (raised beforeSix : Nat) (lowIncome : Bool) : Nat :=
  30 * p.paid + 50 * min raised (min beforeSix p.own) +
    (if lowIncome then 30 * (p.mother + p.father - p.paid) else 0)

/-- [DLGS:2001:151 art. 34] «inferiore a 2,5 volte l'importo del trattamento minimo di pensione»; the yearly
    minimum pension is an input. -/
def lowIncome (income minimumPension : Nat) : Bool := decide (2 * income < 5 * minimumPension)

/-- At most nine months are paid whatever the income: the tenth and eleventh are leave without pay, except
    for low incomes. -/
theorem nine_months_paid (p : Parental) : p.paid ≤ months 9 := by
  unfold Parental.paid Parental.own Parental.shared months; omega

/-- **The most the parents can receive.** With the full higher rate nine paid months are worth 4.2 months of
    pay (420 per cent), and 4.8 with a low income, whatever the division. -/
theorem most_pay (p : Parental) (h : p.lawful) (raised beforeSix : Nat) (hr : raised ≤ months 3) (l : Bool) :
    p.pay raised beforeSix l ≤ 30 * (if l then 480 else 420) := by
  have h1 := (eleven_months_need_the_father p h).1
  have h2 := nine_months_paid p
  unfold Parental.pay singleParentLimit months at *
  cases l <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The bounds are reached with six months by the mother and five by the father. -/
theorem most_pay_reached :
    let p : Parental := ⟨months 6, months 5⟩
    p.lawful ∧ p.pay (months 3) (months 3) false = 30 * 420 ∧ p.pay (months 3) (months 3) true = 30 * 480 := by
  decide

/-- Waiting costs money: leave taken only after the sixth year is worth at most 2.7 months of pay. -/
theorem pay_after_six (p : Parental) (raised : Nat) : p.pay raised 0 false ≤ 30 * 270 := by
  have := nine_months_paid p
  unfold Parental.pay months at *; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- Pay of a single parent, literally. [DLGS:2001:151 art. 34] «Nel caso vi sia un solo genitore, allo
    stesso spetta un'indennita' pari al 30 per cento della retribuzione per un periodo massimo di nove
    mesi.» -/
def singleParentPay (taken : Nat) (lowIncome : Bool) : Nat :=
  30 * min taken (months 9) + (if lowIncome then 30 * (min taken (months 11) - months 9) else 0)

/-- FINDING: the sentence on the single parent does not mention the rate of 80 per cent. Read literally, a parent alone gets
    30 per cent for nine months (270) where a couple gets 420 for the same nine: the parent who has nobody to share with
    is paid least. Whether the higher rate extends to them the text does not say. A parent with sole custody by order of
    the court is treated better: to him or her goes the paid leave [DLGS:2001:151 art. 34] «riconosciuto complessivamente alla
    coppia genitoriale». -/
theorem single_parent_paid_less (taken : Nat) :
    singleParentPay taken false ≤ 30 * 270 ∧
    (Parental.pay ⟨months 6, months 3⟩ (months 3) (months 3) false) = 30 * 270 + 30 * 150 := by
  refine ⟨?_, by decide⟩
  simp only [singleParentPay, months, Bool.false_eq_true, ↓reduceIte]; omega

/-! ## Daily rests in the first year -/

/-- Minutes of rest a day. [DLGS:2001:151 art. 39] «durante il primo anno di vita del bambino, due periodi di
    riposo, anche cumulabili durante la giornata. Il riposo e' uno solo quando l'orario giornaliero di
    lavoro e' inferiore a sei ore.» «hanno la durata di un'ora ciascuno» «sono di mezz'ora ciascuno quando
    la lavoratrice fruisca dell'asilo nido». [DLGS:2001:151 art. 41] «In caso di parto plurimo, i periodi
    di riposo sono raddoppiati». -/
def restMinutes (dailyMinutes : Nat) (nursery multipleBirth : Bool) : Nat :=
  (if dailyMinutes < 360 then 1 else 2) * (if nursery then 30 else 60) * (if multipleBirth then 2 else 1)

/-- FINDING: the step at six hours turns the order of the working days round. A mother with a contract of
    six hours a day works four; one with a contract of any length between five and six hours works more
    than she does, for less pay. -/
theorem six_hour_cliff (m : Nat) (h5 : 300 < m) (h6 : m < 360) :
    360 - restMinutes 360 false false < m - restMinutes m false false := by
  simp only [restMinutes, h6, Nat.lt_irrefl, Bool.false_eq_true, ↓reduceIte]; omega

/-! ## Sickness of the child -/

/-- Working days a year for each parent; `none` when there is no limit. [DLGS:2001:151 art. 47] «per periodi
    corrispondenti alle malattie di ciascun figlio di eta' non superiore a tre anni» and «nel limite di
    dieci giorni lavorativi all'anno, per le malattie di ogni figlio di eta' compresa fra i tre e i
    quattordici anni». Reading adopted: up to and
    including the third and the fourteenth birthday; so the two brackets do not overlap. For an adopted child art. 50 has
    other ages. The parents may not be absent at the same time («alternativamente»). -/
def childSicknessDays (birth day : Date) : Option Nat :=
  if day ≤ birth.addYears 3 then none
  else if day ≤ birth.addYears 14 then some 10
  else some 0

/-! ## Prohibition of dismissal -/

/-- Exceptions to the prohibition. [DLGS:2001:151 art. 54] «a) di colpa grave da parte della lavoratrice,
    costituente giusta causa per la risoluzione del rapporto di lavoro; b) di cessazione dell'attivita'
    dell'azienda cui essa e' addetta; c) di ultimazione della prestazione per la quale la lavoratrice e'
    stata assunta o di risoluzione del rapporto di lavoro per la scadenza del termine; d) di esito
    negativo della prova» -/
inductive Reason where
  | grossFaultJustCause | businessClosed | taskOrTermEnded | trialFailed | other
  deriving DecidableEq, Repr

def Reason.excepted : Reason → Bool
  | .other => false
  | _ => true

/-- Protected time of the mother; `birth` is `none` while she is still pregnant. [DLGS:2001:151 art. 54] «dall'inizio del periodo di gravidanza fino al
    termine dei periodi di interdizione dal lavoro previsti dal Capo III, nonche' fino al compimento di un
    anno di eta' del bambino» -/
def motherProtected (pregnancyBegan : Date) (birth : Option Date) (day : Date) : Prop :=
  pregnancyBegan ≤ day ∧ ∀ b, birth = some b → day < b.addYears 1

/-- Protected time of the father, from his first day of leave under art. 27-bis or 28. Reading adopted: when the leave is
    taken in parts, the days between them are protected too, since the time is an extension of the leave.
    [DLGS:2001:151 art. 54] «si applica anche al padre lavoratore per la durata del congedo stesso e si
    estende fino al compimento di un anno di eta' del bambino» -/
def fatherProtected (firstLeaveDay : Option Date) (birth day : Date) : Prop :=
  ∃ f, firstLeaveDay = some f ∧ f ≤ day ∧ day < birth.addYears 1

/-- One single day of the ten protects the father for the rest of the child's first year; a father who
    takes none is not protected at all. -/
theorem one_day_protects (birth f day : Date) (h1 : f ≤ day) (h2 : day < birth.addYears 1) :
    fatherProtected (some f) birth day ∧ ¬ fatherProtected none birth day :=
  ⟨⟨f, rfl, h1, h2⟩, fun ⟨_, h, _⟩ => by cases h⟩

/-- What a dismissal within the protected time is. [DLGS:2001:151 art. 54] «Il licenziamento intimato alla
    lavoratrice in violazione delle disposizioni di cui ai commi 1, 2 e 3, e' nullo.» `none` only says that this rule does
    not strike the dismissal: at any time one «causato dalla domanda o dalla fruizione del congedo parentale e per la
    malattia del bambino» is void as well, and also in the excepted cases the ban on discrimination remains. -/
def flawOf (isProtected : Bool) (r : Reason) : Option Dismissal.Flaw :=
  if isProtected && !r.excepted then some .void else none

/-- The nullity leads to reinstatement and at least five months of pay whatever the size of the employer,
    also with the small one, whose other unlawful dismissals cost only money. -/
theorem protected_means_reinstated (r : Reason) (h : r.excepted = false) (size : Dismissal.Size) :
    ∃ f, flawOf true r = some f ∧ (Dismissal.remedy size f).reinstated = true ∧
      (Dismissal.remedy size f).least = 10 := by
  refine ⟨.void, by simp [flawOf, h], ?_⟩
  cases size <;> decide

/-! ## Resignation -/

/-- Whether a resignation, or an agreement to end the relation, has no effect until the labour inspectorate confirms it.
    `start` is the beginning of the pregnancy for the mother, the birth for the father. For an adopted child the three
    years run from the reception.
    [DLGS:2001:151 art. 55] «presentate dalla lavoratrice, durante il periodo di gravidanza, e dalla lavoratrice o dal
    lavoratore durante i primi tre anni di vita del bambino», «devono essere convalidate dal servizio ispettivo» -/
def resignationNeedsValidation (start birth day : Date) : Prop := start ≤ day ∧ day < birth.addYears 3

/-- Whether whoever resigns owes no notice: in the time in which dismissal is forbidden. `start` is the beginning of the
    pregnancy for the mother; for the father, whom the rule reaches only if he has taken paternity leave, the first day of
    that leave. [DLGS:2001:151 art. 55] «durante il periodo per cui e' previsto, a norma dell'articolo 54, il divieto di
    licenziamento», «La lavoratrice e il lavoratore che si dimettono nel predetto periodo non sono tenuti al preavviso» -/
def resignationWithoutNotice (start birth day : Date) : Prop := start ≤ day ∧ day < birth.addYears 1

instance (s a b : Date) : Decidable (resignationNeedsValidation s a b) := inferInstanceAs (Decidable (_ ∧ _))
instance (s a b : Date) : Decidable (resignationWithoutNotice s a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- A worker who resigns while pregnant is covered by both rules: here three months before the birth. -/
theorem covered_before_birth :
    resignationNeedsValidation ⟨2024, 6, 3⟩ ⟨2025, 3, 10⟩ ⟨2024, 12, 10⟩ ∧
    resignationWithoutNotice ⟨2024, 6, 3⟩ ⟨2025, 3, 10⟩ ⟨2024, 12, 10⟩ := by decide

/-- Between the first and the third birthday the two safeguards part: the resignation is still suspended
    until validated, but notice is due again. -/
theorem second_year_gap :
    resignationNeedsValidation ⟨2024, 6, 3⟩ ⟨2025, 3, 10⟩ ⟨2026, 3, 10⟩ ∧
    ¬ resignationWithoutNotice ⟨2024, 6, 3⟩ ⟨2025, 3, 10⟩ ⟨2026, 3, 10⟩ := by decide

end ItalianLaw.Labour.ParentsAndLeave
