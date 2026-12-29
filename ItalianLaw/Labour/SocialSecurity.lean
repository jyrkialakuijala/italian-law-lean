import ItalianLaw.Core.Money
import ItalianLaw.Core.Terms

/-!
# Unemployment benefit, wage guarantee fund, accidents at work, safety thresholds

NASpI (D.Lgs. 22/2015), *cassa integrazione* (D.Lgs. 148/2015), insurance against accidents at work
(D.P.R. 1124/1965 and art. 13 D.Lgs. 38/2000), and the thresholds of D.Lgs. 81/2008 that depend on the
number of workers.

Amounts that are revalued every year (threshold and ceiling of the NASpI, ceiling of the wage
guarantee) and the tables of INAIL are inputs: the texts give them only for 2015 or not at all. Not
modelled: the yearly exceptions of the budget laws to the limits of the wage guarantee (closing firms,
firms of strategic interest).

LEFT OUT DLGS:2015:22 2: permanent public employees and farm workers, to whom the NASpI does not apply (since 2022 it does to permanent farm workers of some cooperatives)
LEFT OUT DLGS:2015:22 3: the state of unemployment
LEFT OUT DLGS:2015:22 4: a contribution that is not taken from the benefit
LEFT OUT DLGS:2015:148 3: other ways of counting pay, sickness and holidays during the supplement; family allowances
LEFT OUT DLGS:2015:148 4: the temporary extensions of 2018 to 2023 in the notes
LEFT OUT DLGS:2015:148 5: the exemption of 2019 and 2020 for makers of household appliances
LEFT OUT DLGS:2015:148 12: events that could not be avoided (paras 2 and 3 do not apply to them), steps of thirteen weeks and the pause of 52 weeks
LEFT OUT DLGS:2015:148 13: ordinary contributions; none additional is due for events that could not be avoided
LEFT OUT DPR:1965:1124 73: better terms in laws, regulations, collective or individual agreements
LEFT OUT DPR:1965:1124 68: seafarers and fishermen, with 75 per cent from the day after they come ashore
LEFT OUT DPR:1965:1124 85: age limits, children conceived but not born, ascendants, brothers and sisters, the single payment
LEFT OUT DLGS:2000:38 13: rules on the tables, on revision and on accidents that follow each other
LEFT OUT DLGS:2008:81 31: the employer who does the service himself (art. 34); outside services
LEFT OUT DLGS:2008:81 47: how the representatives are chosen, and who acts if none is elected
-/

namespace ItalianLaw.Labour.SocialSecurity

open ItalianLaw.Core

/-! ## NASpI: who gets it -/

/-- Facts on the day unemployment begins, on or after 1 January 2025. -/
structure Unemployed where
  /-- Lost the job involuntarily, or resigned for just cause, or by the agreed end of art. 7 L. 604/1966. -/
  involuntary : Bool
  weeksInFourYears : Nat
  /-- Another permanent job left by plain resignation or agreement in the twelve months before; not one for just cause,
      by the procedure of art. 7 L. 604/1966, or as a parent in the time of art. 55 D.Lgs. 151/2001. -/
  resignedWithinYear : Bool
  weeksSinceResignation : Nat
  deriving DecidableEq, Repr

/-- [DLGS:2015:22 art. 3] «possano far valere, nei quattro anni precedenti l'inizio del periodo di
    disoccupazione, almeno tredici settimane di contribuzione» and «possano far valere almeno tredici
    settimane di contribuzione dall'ultimo evento di cessazione del rapporto di lavoro a tempo
    indeterminato interrotto per dimissioni volontarie». The thirty days of actual work of letter c) are no
    longer required: «cessa di applicarsi con riferimento agli eventi di disoccupazione verificatisi dal 1°
    gennaio 2022». -/
def Unemployed.entitled (u : Unemployed) : Prop :=
  u.involuntary = true ∧ 13 ≤ u.weeksInFourYears ∧
    (u.resignedWithinYear = true → 13 ≤ u.weeksSinceResignation)

instance (u : Unemployed) : Decidable u.entitled := inferInstanceAs (Decidable (_ ∧ _))

/-- Who resigned within the last year needs thirteen new weeks, however long the contributions before. -/
theorem resignation_resets_contributions (w new : Nat) (h : new < 13) :
    ¬ Unemployed.entitled ⟨true, w, true, new⟩ := by
  unfold Unemployed.entitled; simp only [forall_const]; omega

/-- Weeks of benefit. [DLGS:2015:22 art. 5] «per un numero di settimane pari alla meta' delle settimane di
    contribuzione degli ultimi quattro anni» without the periods «che hanno gia' dato luogo ad erogazione
    delle prestazioni di disoccupazione». What happens to a half week the text does not say; `mode` decides. -/
def benefitWeeks (weeksInFourYears alreadyUsed : Nat) (mode : RoundingMode) : Nat :=
  divRound (weeksInFourYears - alreadyUsed) 2 mode

/-- Four years hold 208 whole weeks: with no more than those the benefit lasts two years at most, and at least six weeks
    for whoever has thirteen weeks not used before, however the half week is rounded. -/
theorem benefit_duration (w used : Nat) (mode : RoundingMode) (h : w ≤ 208) :
    benefitWeeks w used mode ≤ 104 ∧ (13 ≤ w - used → 6 ≤ benefitWeeks w used mode) := by
  cases mode <;> simp only [benefitWeeks, divRound, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- FINDING: the thirteen weeks that open the right (art. 3) are counted without excluding weeks already
    used, the duration (art. 5) with that exclusion. A person can therefore be entitled to a benefit of no
    length at all. -/
theorem entitled_to_nothing :
    ∃ (u : Unemployed) (used : Nat), u.entitled ∧ ∀ mode, benefitWeeks u.weeksInFourYears used mode = 0 :=
  ⟨⟨true, 60, false, 0⟩, 60, by decide, fun mode => by cases mode <;> decide⟩

/-! ## NASpI: how much -/

/-- Monthly reference pay in cents. [DLGS:2015:22 art. 4] «alla retribuzione imponibile ai fini
    previdenziali degli ultimi quattro anni divisa per il numero di settimane di contribuzione e
    moltiplicata per il numero 4,33» -/
def referencePay (payFourYears weeks : Nat) (mode : RoundingMode) : Nat :=
  divRound (payFourYears * 433) (weeks * 100) mode

/-- Initial monthly benefit times four (so that the quarters are exact), for the threshold and the ceiling
    of the year. [DLGS:2015:22 art. 4] «la NASpI e' pari al 75 per cento della retribuzione mensile», above
    the threshold «al 75 per cento del predetto importo incrementato di una somma pari al 25 per cento
    della differenza tra la retribuzione mensile e il predetto importo», «non puo' in ogni caso superare
    nel 2015 l'importo mensile massimo di 1.300 euro». -/
def benefitTimesFour (threshold ceiling pay : Nat) : Nat :=
  min (4 * ceiling) (if pay ≤ threshold then 3 * pay else 3 * threshold + (pay - threshold))

/-- [DLGS:2015:22 art. 4] «nel 2015 all'importo di 1.195 euro». Both amounts are revalued every year. -/
def threshold2015 : Nat := euros 1195
def ceiling2015 : Nat := euros 1300

/-- More pay never gives less benefit, and one euro more of pay never more than 75 cents of benefit. -/
theorem benefit_monotone (t c p q : Nat) (h : p ≤ q) :
    benefitTimesFour t c p ≤ benefitTimesFour t c q ∧
    benefitTimesFour t c q ≤ benefitTimesFour t c p + 3 * (q - p) := by
  unfold benefitTimesFour; (repeat' split) <;> omega

/-- Nobody receives more than three quarters of the pay. -/
theorem at_most_three_quarters (t c p : Nat) : benefitTimesFour t c p ≤ 3 * p := by
  unfold benefitTimesFour; split <;> omega

/-- Where the ceiling begins: at four ceilings less twice the threshold. -/
theorem ceiling_reached_iff (t c p : Nat) (h : 3 * t < 4 * c) :
    benefitTimesFour t c p = 4 * c ↔ 4 * c - 2 * t ≤ p := by
  unfold benefitTimesFour; split <;> omega

/-- In 2015 that was a pay of 2810 euros a month. -/
theorem ceiling_2015 : 4 * ceiling2015 - 2 * threshold2015 = euros 2810 := by decide

/-- First month with a reduction. [DLGS:2015:22 art. 4] «si riduce del 3 per cento ogni mese a decorrere dal
    primo giorno del sesto mese di fruizione; tale riduzione decorre dal primo giorno dell'ottavo mese di
    fruizione per i beneficiari della NASpI che abbiano compiuto il cinquantacinquesimo anno di eta' alla
    data di presentazione della domanda» -/
def firstReducedMonth (age : Int) : Nat := if 55 ≤ age then 8 else 6

/-- Number of reductions applied in a month of benefit, counted from 1. -/
def reductions (age : Int) (month : Nat) : Nat := month + 1 - firstReducedMonth age

/-- Benefit of a month as a fraction of the initial one, numerator over `100ᵏ` for `k` reductions. Reading
    adopted: each reduction is taken from the amount of the month before.
    [DLGS:2015:22 art. 4] «si riduce del 3 per cento ogni mese» -/
def compoundShare (k : Nat) : Nat := 97 ^ k

/-- The other possible reading, three points of the initial amount each month, never gives more; so the
    reading adopted is the one more favourable to the unemployed. -/
theorem compound_not_less_than_linear (k : Nat) : (100 - 3 * k) * 100 ^ k ≤ 100 * compoundShare k := by
  unfold compoundShare
  induction k with
  | zero => simp
  | succ k ih =>
      have step : (100 - 3 * (k + 1)) * 100 ≤ (100 - 3 * k) * 97 := by omega
      calc (100 - 3 * (k + 1)) * 100 ^ (k + 1)
          = ((100 - 3 * (k + 1)) * 100) * 100 ^ k := by
            rw [Nat.pow_succ, Nat.mul_comm (100 ^ k), Nat.mul_assoc]
        _ ≤ ((100 - 3 * k) * 97) * 100 ^ k := Nat.mul_le_mul_right _ step
        _ = ((100 - 3 * k) * 100 ^ k) * 97 := by
            rw [Nat.mul_assoc, Nat.mul_comm 97, ← Nat.mul_assoc]
        _ ≤ (100 * 97 ^ k) * 97 := Nat.mul_le_mul_right _ ih
        _ = 100 * 97 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- In the twenty-fourth and last month between 56 and 57 per cent of the first amount is left (under the
    linear reading 43); from fifty-five years of age between 59 and 60 per cent. -/
theorem last_month :
    (reductions 40 24 = 19 ∧ 56 * 100 ^ 18 < compoundShare 19 ∧ compoundShare 19 < 57 * 100 ^ 18) ∧
    100 - 3 * 19 = 43 ∧
    (reductions 55 24 = 17 ∧ 59 * 100 ^ 16 < compoundShare 17 ∧ compoundShare 17 < 60 * 100 ^ 16) := by
  decide

/-! ## NASpI: when -/

/-- [DLGS:2015:22 art. 6] «entro il termine di decadenza di sessantotto giorni dalla cessazione del rapporto
    di lavoro» and «dall'ottavo giorno successivo alla cessazione del rapporto di lavoro o, qualora la
    domanda sia presentata successivamente a tale data, dal primo giorno successivo alla data di
    presentazione della domanda». Days after the end of the job. -/
def firstPaidDay (applicationDay : Nat) : Option Nat :=
  if 68 < applicationDay then none
  else if applicationDay ≤ 8 then some 8
  else some (applicationDay + 1)

/-- FINDING: no benefit can begin on the ninth day. An application of the eighth day is paid from that day,
    one of the ninth from the tenth: the first day of delay costs two. -/
theorem ninth_day_never (a : Nat) : firstPaidDay a ≠ some 9 ∧
    firstPaidDay 8 = some 8 ∧ firstPaidDay 9 = some 10 := by
  refine ⟨?_, by decide, by decide⟩
  unfold firstPaidDay
  split
  · simp
  · split <;> simp only [ne_eq, Option.some.injEq] <;> omega

/-! ## Wage guarantee fund -/

/-- Monthly amount in cents. [DLGS:2015:148 art. 3] «ammonta all'80 per cento della retribuzione globale che
    sarebbe spettata al lavoratore per le ore di lavoro non prestate» and «non puo' superare l'importo
    massimo mensile di cui al comma 5, lettera b), come rivalutato ai sensi del comma 6». The ceiling was
    1,167.91 euros in 2015 and is an input. The text states no rounding; here fractions of a cent are dropped, a
    simplification. -/
def wageSupplement (ceiling lostPay : Nat) : Nat := min ceiling (applyBpsFloor lostPay 8000)

/-- Months of supplement granted to one production unit within the moving five years. -/
structure Granted where
  ordinary : Nat
  reorganisation : Nat
  crisis : Nat
  solidarity : Nat
  deriving DecidableEq, Repr

def Granted.total (g : Granted) : Nat := g.ordinary + g.reorganisation + g.crisis + g.solidarity

/-- Months counted twice over, so that halves are exact. [DLGS:2015:148 art. 22] «la durata dei trattamenti
    per la causale di contratto di solidarieta' viene computata nella misura della meta' per la parte non
    eccedente i 24 mesi e per intero per la parte eccedente» and «La disposizione di cui al comma 5 non si
    applica alle imprese edili e affini.» -/
def Granted.countedTwice (g : Granted) (building : Bool) : Nat :=
  2 * (g.ordinary + g.reorganisation + g.crisis) +
    if building then 2 * g.solidarity else min g.solidarity 24 + 2 * (g.solidarity - 24)

/-- [DLGS:2015:148 art. 4] «non possono superare la durata massima complessiva di 24 mesi in un quinquennio
    mobile», for building firms «la durata massima complessiva di 30 mesi in un quinquennio mobile». Not
    modelled: quarrying, which has the 30 months too. -/
def Granted.withinOverall (g : Granted) (building : Bool) : Prop :=
  g.countedTwice building ≤ 2 * (if building then 30 else 24)

/-- [DLGS:2015:148 art. 22] «una durata massima di 24 mesi, anche continuativi, in un quinquennio mobile» for
    reorganisation and for solidarity, which may be longer: «Alle condizioni previste dal comma 5, la durata massima puo'
    raggiungere 36 mesi». Paragraph 5 does not apply to building firms, which so stay at 24. The twelve months for
    a crisis hold for each authorisation, not for the five years. -/
def Granted.withinCauses (g : Granted) (building : Bool) : Prop :=
  g.reorganisation ≤ 24 ∧ g.solidarity ≤ if building then 24 else 36

instance (g : Granted) (b : Bool) : Decidable (g.withinOverall b) := inferInstanceAs (Decidable (_ ≤ _))

/-- **The longest support in five years is 36 months**, whatever the mixture, and only with at least 24
    months of solidarity contract. -/
theorem longest_support (g : Granted) (h : g.withinOverall false) :
    g.total ≤ 36 ∧ (g.total = 36 → 24 ≤ g.solidarity) := by
  unfold Granted.withinOverall Granted.countedTwice at h
  unfold Granted.total
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  omega

theorem longest_support_reached :
    Granted.withinOverall ⟨0, 0, 0, 36⟩ false ∧ Granted.withinOverall ⟨12, 0, 0, 24⟩ false ∧
    ¬ Granted.withinOverall ⟨0, 0, 0, 37⟩ false := by decide

/-- For firms under the general limit those of 24 and 36 months of the single causes add nothing: they follow from the
    overall limit and its way of counting. For building firms they do add something: thirty months of solidarity alone
    pass the overall limit and not that of the cause. -/
theorem cause_limits_follow (g : Granted) (h : g.withinOverall false) :
    g.withinCauses false ∧ Granted.withinOverall ⟨0, 0, 0, 30⟩ true ∧ ¬ Granted.withinCauses ⟨0, 0, 0, 30⟩ true := by
  unfold Granted.withinOverall Granted.countedTwice at h
  unfold Granted.withinCauses
  simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  exact ⟨by omega, by decide, by omega⟩

/-- FINDING: building firms have the longer overall limit on paper (30 months against 24) and the shorter
    one in fact. Since the halving for solidarity contracts is denied to them, they stop at 30 months where
    a firm under the general limit can reach 36. -/
theorem builders_get_less (g : Granted) (h : g.withinOverall true) :
    g.total ≤ 30 ∧ ∃ k : Granted, k.withinOverall false ∧ k.total = 36 := by
  refine ⟨?_, ⟨0, 0, 0, 36⟩, by decide, by decide⟩
  unfold Granted.withinOverall Granted.countedTwice at h
  unfold Granted.total
  simp only [↓reduceIte] at h
  omega

/-- Ordinary supplement, in weeks. [DLGS:2015:148 art. 12] «non puo' superare complessivamente la durata di 52
    settimane in un biennio mobile», with authorised hours up to «un terzo delle ore ordinarie lavorabili
    nel biennio mobile». `weeksInTwoYears` leaves out the weeks for events that could not be avoided, except in building and
    stone firms, where they count: paragraph 3 does not hold for them. Not modelled: the steps of thirteen weeks. -/
def ordinaryLawful (weeksInTwoYears authorisedHours workableHours : Nat) : Prop :=
  weeksInTwoYears ≤ 52 ∧ 3 * authorisedHours ≤ workableHours

/-- The limit in hours makes the 52 weeks unreachable for a unit that closes altogether: with 104 workable
    weeks of `week` hours it is exhausted after 34. The 52 weeks need work to go on in part. -/
theorem hours_bind_first (weeks week : Nat) (hw : 0 < week)
    (h : ordinaryLawful weeks (weeks * week) (104 * week)) : weeks ≤ 34 := by
  have : (3 * weeks) * week ≤ 104 * week := by rw [Nat.mul_assoc]; exact h.2
  have := Nat.le_of_mul_le_mul_right this hw
  omega

/-- Thirds of a month to wait after a supplement for a crisis. [DLGS:2015:148 art. 22] «Una nuova
    autorizzazione non puo' essere concessa prima che sia decorso un periodo pari a due terzi di quello
    relativo alla precedente autorizzazione.» -/
def crisisPauseThirds (previousMonths : Nat) : Nat := 2 * previousMonths

/-- Contribution of the employer in per cent of a week's lost pay, summed over the weeks used in five years.
    [DLGS:2015:148 art. 5] «9 per cento della retribuzione globale che sarebbe spettata al lavoratore per le
    ore di lavoro non prestate», «sino a un limite complessivo di 52 settimane in un quinquennio mobile»,
    «12 per cento oltre il limite di cui alla lettera a) e sino a 104 settimane», «15 per cento oltre il
    limite di cui alla lettera b)»; for an employer without supplements in the last twenty-four months «al 6
    per cento» and «al 9 per cento». Reading adopted: each rate falls on the weeks of its own step, since the
    rates stand «relativamente ai periodi» of each step, and beyond 104 weeks, where the reduced scale is silent, the
    ordinary rate applies, since letter c) is general. -/
def employerContribution (reduced : Bool) (weeks : Nat) : Nat :=
  (if reduced then 6 else 9) * min weeks 52 + (if reduced then 9 else 12) * (min weeks 104 - 52) +
    15 * (weeks - 104)

/-- The reduction is worth at most 3.12 weeks of pay, and the employer never bears more than 15 per cent. -/
theorem reduction_worth (w : Nat) :
    employerContribution false w ≤ employerContribution true w + 312 ∧
    employerContribution false w ≤ 15 * w := by
  unfold employerContribution; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-! ## Accidents at work: temporary disability -/

inductive Payer where
  | employer | insurance
  deriving DecidableEq, Repr

/-- Who pays which share of the daily pay on day `n` after the accident (`0` is the day itself), as a legal
    minimum. [DPR:1965:1124 art. 73] «l'intera retribuzione per la giornata nella quale e' avvenuto
    l'infortunio e il sessanta per cento della retribuzione stessa […] per i giorni successivi fino a quando
    sussiste la carenza dell'assicurazione».
    [DPR:1965:1124 art. 68] «A decorrere dal quarto giorno successivo a quello in cui e' avvenuto
    l'infortunio», «nella misura del sessanta per cento della retribuzione giornaliera» and «a decorrere dal
    novantunesimo giorno, al settantacinque per cento». Reading adopted: the ninety days are those of the
    disability, from the day after the accident. -/
def dailyBenefit (n : Nat) : Payer × Nat :=
  if n = 0 then (.employer, 100)
  else if n < 4 then (.employer, 60)
  else if n ≤ 90 then (.insurance, 60)
  else (.insurance, 75)

/-- No day is left without cover, but after the first the worker always loses at least a quarter. -/
theorem always_covered (n : Nat) :
    60 ≤ (dailyBenefit n).2 ∧ (0 < n → (dailyBenefit n).2 ≤ 75) := by
  unfold dailyBenefit; (repeat' split) <;> simp only <;> omega

/-- An accident that heals within three days costs the insurance nothing. -/
theorem short_accidents_on_employer (n : Nat) : (dailyBenefit n).1 = .employer ↔ n ≤ 3 := by
  unfold dailyBenefit; (repeat' split) <;> simp <;> omega

/-- Per cent of a daily pay received over the days `0 … n`. -/
def benefitUpTo : Nat → Nat
  | 0 => (dailyBenefit 0).2
  | n + 1 => benefitUpTo n + (dailyBenefit (n + 1)).2

/-- The sum in closed form: sixty per cent for every day, forty more on the first, fifteen more for each
    after the ninetieth. -/
theorem benefitUpTo_eq (n : Nat) : benefitUpTo n = 60 * (n + 1) + 40 + 15 * (n - 90) := by
  induction n with
  | zero => decide
  | succ n ih =>
      simp only [benefitUpTo, ih, dailyBenefit]
      (repeat' split) <;> simp only <;> omega

/-! ## Accidents at work: permanent impairment -/

inductive Compensation where
  | none | lumpSum | annuity
  deriving DecidableEq, Repr

/-- Events since the tables of D.Lgs. 38/2000. [DLGS:2000:38 art. 13] «L'indennizzo delle menomazioni di grado
    pari o superiore al 6 per cento ed inferiore al 16 per cento e' erogato in capitale, dal 16 per cento
    e' erogato in rendita». Amounts depend on tables that are not in the text. -/
def compensation (degree : Nat) : Compensation :=
  if degree < 6 then .none else if degree < 16 then .lumpSum else .annuity

/-- Earlier events. [DPR:1965:1124 art. 74] «in misura superiore al dieci per cento per i casi di
    infortunio»; the twenty per cent for occupational diseases was struck out by judgment 93/1977, so ten
    applies to both. -/
def earlierCompensation (degree : Nat) : Compensation := if 10 < degree then .annuity else .none

/-- FINDING: the reform of 2000 did not simply raise the cover. From 6 to 10 per cent it gives a sum where
    there was nothing, from 11 to 15 per cent a single sum where there was an annuity; only in these two bands does the
    kind of compensation change. The two degrees do not measure the same thing: the older one is the loss of fitness for
    work, the newer the harm to body and mind, so that one injury may have different degrees under the two. -/
theorem reform_changes_two_bands (d : Nat) :
    (compensation d = .lumpSum ∧ earlierCompensation d = .none ↔ 6 ≤ d ∧ d ≤ 10) ∧
    (compensation d = .lumpSum ∧ earlierCompensation d = .annuity ↔ 11 ≤ d ∧ d ≤ 15) ∧
    (compensation d = earlierCompensation d ↔ d < 6 ∨ 16 ≤ d) := by
  unfold compensation earlierCompensation
  refine ⟨?_, ?_, ?_⟩ <;> (repeat' split) <;> simp <;> omega

/-- Share of pay of the earlier annuity from 61 per cent on. [DPR:1965:1124 art. 74] «dal sessantuno per cento
    al settantanove per cento, aliquota pari al grado di inabilita'» and «dall'ottanta per cento al cento
    per cento, aliquota pari al cento per cento». Below 61 the table annexed to the act decides. -/
def annuityShare (degree : Nat) (_ : 61 ≤ degree ∧ degree ≤ 100) : Nat :=
  if degree ≤ 79 then degree else 100

/-- One degree more, from 79 to 80, adds twenty-one points of pay. -/
theorem eighty_percent_step :
    annuityShare 80 (by decide) = annuityShare 79 (by decide) + 21 := by decide

/-- Degree of a new impairment when an unrelated one existed, as the fraction (numerator, denominator).
    [DLGS:2000:38 art. 13] «una frazione in cui il denominatore indica il grado d'integrita' psicofisica
    preesistente e il numeratore la differenza tra questa ed il grado d'integrita' psicofisica residuato
    dopo l'infortunio o la malattia professionale» -/
def degreeWithPrior (integrityBefore integrityAfter : Nat) : Nat × Nat :=
  (integrityBefore - integrityAfter, integrityBefore)

/-- An earlier impairment can only raise the degree: the same loss weighs more on who had less. -/
theorem prior_impairment_raises (before after : Nat) (h : before ≤ 100) :
    (degreeWithPrior before after).1 * (degreeWithPrior before after).2 ≤
      (degreeWithPrior before after).1 * 100 :=
  Nat.mul_le_mul_left _ h

/-- Five points lost by a healthy worker are not compensated; lost by one with integrity 80 they are 6.25
    per cent, and are. -/
theorem same_loss_compensated :
    compensation 5 = .none ∧ degreeWithPrior 80 75 = (5, 80) ∧ 6 * 80 ≤ 5 * 100 ∧ 5 * 100 < 16 * 80 := by
  decide

/-! ## Annuities of the survivors -/

/-- [DPR:1965:1124 art. 85] «il cinquanta per cento al coniuge superstite», «il venti per cento a ciascun
    figlio» and «il quaranta per cento se si tratti di orfani di entrambi i genitori». Only children in the
    age limits; with a spouse they are taken to be children of both, without one to be orphans of both parents, of the
    only one who recognised them (judgment 360/1985) or of a parent not married to the other (judgment 86/2009). Mixed
    families, and children whose other parent lives and was once married to the deceased, are not modelled. Per cent of
    the reference pay. -/
def survivorsNominal (spouse : Bool) (children : Nat) : Nat :=
  if spouse then 50 + 20 * children else 40 * children

/-- [DPR:1965:1124 art. 85] «non puo' superare l'importo dell'intera retribuzione calcolata come sopra» -/
def survivorsPaid (spouse : Bool) (children : Nat) : Nat := min 100 (survivorsNominal spouse children)

/-- Each single share, as a numerator and denominator.
    [DPR:1965:1124 art. 85] «le singole rendite sono proporzionalmente ridotte entro tale limite» -/
def reducedShare (nominalShare nominalSum : Nat) : Nat × Nat :=
  if nominalSum ≤ 100 then (nominalShare, 1) else (nominalShare * 100, nominalSum)

/-- The reduction begins with the third child, with or without a surviving spouse. -/
theorem reduction_from_third_child (spouse : Bool) (n : Nat) :
    100 < survivorsNominal spouse n ↔ 3 ≤ n := by
  cases spouse <;> simp only [survivorsNominal, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- When reduced, the shares of the spouse and the children add up to exactly the whole pay. -/
theorem reduced_shares_add_up (n : Nat) (h : 3 ≤ n) :
    let sum := survivorsNominal true n
    (reducedShare 50 sum).1 + n * (reducedShare 20 sum).1 = 100 * (reducedShare 50 sum).2 := by
  have : ¬ (50 + 20 * n ≤ 100) := by omega
  simp only [survivorsNominal, reducedShare, this, ↓reduceIte]; omega

/-- With one or two children the family left without a parent receives less than the one with a surviving
    spouse, though each orphan's share is doubled. -/
theorem orphans_receive_less (n : Nat) (h : n ≤ 2) :
    survivorsPaid false n < survivorsPaid true n := by
  simp only [survivorsPaid, survivorsNominal, Bool.false_eq_true, ↓reduceIte]; omega

/-! ## Safety: thresholds on the number of workers -/

/-- The least number of representatives; agreements may raise it.
    [DLGS:2008:81 art. 47] «In ogni caso il numero minimo dei rappresentanti di cui al comma 2 e' il seguente: a) un rappresentante nelle aziende ovvero unita' produttive sino a 200 lavoratori;
    b) tre rappresentanti nelle aziende ovvero unita' produttive da 201 a 1.000 lavoratori; c) sei
    rappresentanti in tutte le altre aziende o unita' produttive oltre i 1.000 lavoratori» -/
def safetyRepresentatives (workers : Nat) : Nat :=
  if workers ≤ 200 then 1 else if workers ≤ 1000 then 3 else 6

/-- [DLGS:2008:81 art. 35] «Nelle aziende e nelle unita' produttive che occupano piu' di 15 lavoratori» a
    meeting is due «almeno una volta all'anno»; below, the representative may ask for one when conditions
    change. -/
def yearlyMeeting (workers : Nat) : Prop := 15 < workers

/-- [DLGS:2008:81 art. 31] «nelle aziende industriali con oltre 200 lavoratori», «nelle industrie estrattive
    con oltre 50 lavoratori» and «nelle strutture di ricovero e cura pubbliche e private con oltre 50
    lavoratori»: the prevention service must be internal. Not modelled: the plants for which it must be so
    at any size. -/
inductive Sector where
  | industry | mining | healthCare
  /-- None of the cases that the article names. -/
  | other
  deriving DecidableEq, Repr

def internalService (s : Sector) (workers : Nat) : Prop :=
  match s with
  | .industry => 200 < workers
  | .mining | .healthCare => 50 < workers
  | .other => False

/-- The number of representatives never falls as the firm grows, and in industry the internal service and
    the third representative become due with the same worker, the 201st. -/
theorem thresholds_of_industry (w w' : Nat) (h : w ≤ w') :
    safetyRepresentatives w ≤ safetyRepresentatives w' ∧
    (internalService .industry w ↔ 3 ≤ safetyRepresentatives w) ∧
    (internalService .industry w → yearlyMeeting w) := by
  unfold internalService safetyRepresentatives yearlyMeeting
  refine ⟨?_, ?_, ?_⟩
  · (repeat' split) <;> omega
  · simp only; (repeat' split) <;> omega
  · simp only; omega

end ItalianLaw.Labour.SocialSecurity
