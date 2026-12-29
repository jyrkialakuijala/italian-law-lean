import ItalianLaw.Core.Time
import ItalianLaw.Criminal.Punishment

/-!
# Extinction: limitation, time limits of appeals, conditional suspension

Codice penale, artt. 157–161-bis (limitation), 163–168 (conditional suspension); codice di procedura
penale, art. 344-bis (improcedibility).

The reforms of 2005, 2017, 2019 and 2021 apply by the date of the act, so a case first falls into a
`Regime`. Terms are in the day count of `Punishment.lean` and become dates through `addTerm`. Not modelled:
waiver by the accused (157), start of the term (158, continued offences and offences against minors) and
causes of suspension (159).

    LEFT OUT L:2017:103 1: only the paragraphs on limitation (10 to 15) are used; the law amends many others
    LEFT OUT L:2019:3 1: only the paragraphs on limitation and their entry into force are used
-/

namespace ItalianLaw.Criminal.Extinction

open ItalianLaw.Core ItalianLaw.Criminal.Punishment

/-! ## The limitation period -/

/-- Penalty that the law attaches to the offence, completed or attempted. For `custody` a fine may be
    added or alternative: [RD:1930:1398 art. 157] «si ha riguardo soltanto alla pena detentiva». `other` is
    a penalty neither custodial nor pecuniary. -/
inductive StatutoryPenalty where
  | life
  | custody (offenceClass : OffenceClass) (range : Range)
  | money (offenceClass : OffenceClass)
  | other
  deriving DecidableEq, Repr

/-- [RD:1930:1398 art. 157] «un tempo non inferiore a sei anni se si tratta di delitto e a quattro anni se si
    tratta di contravvenzione, ancorche' puniti con la sola pena pecuniaria» -/
def floor : OffenceClass → Nat
  | .crime => years 6
  | .contravention => years 4

/-- `.life` also stands for an offence that only an aggravating circumstance makes punishable with life.
    [RD:1930:1398 art. 157] «La prescrizione estingue il reato decorso il tempo corrispondente al massimo della
    pena edittale stabilita dalla legge», «si applica il termine di tre anni», and «La prescrizione non
    estingue i reati per i quali la legge prevede la pena dell'ergastolo, anche come effetto
    dell'applicazione di circostanze aggravanti.» `none`: never. -/
def baseTerm : StatutoryPenalty → Option Nat
  | .life => none
  | .custody c r => some (Nat.max r.max (floor c))
  | .money c => some (floor c)
  | .other => some (years 3)

/-- Special rules by kind of offence.
    `doubled`: art. 157, sixth paragraph (artt. 375 third paragraph, 449, 589 second and third paragraph,
    589-bis) and seventh [RD:1930:1398 art. 157] «altresi' raddoppiati per i delitti di cui al titolo VI-bis
    del libro secondo, per il reato di cui all'articolo 572 e per i reati di cui alla sezione I del capo III
    del titolo XII del libro II e di cui agli articoli 609-bis, 609-quater, 609-quinquies e 609-octies, salvo
    che risulti la sussistenza delle circostanze attenuanti contemplate dal terzo comma dell'articolo 609-bis
    ovvero dal quarto comma dell'articolo 609-quater». `organised`: the offences of art. 51, paragraphs 3-bis
    and 3-quater, of the code of criminal procedure, doubled as well, and free of the ceiling on
    interruptions. -/
inductive Category where
  | ordinary | doubled | organised
  deriving DecidableEq, Repr

/-- [RD:1930:1398 art. 157] «I termini di cui ai commi che precedono sono raddoppiati» -/
def term (p : StatutoryPenalty) (c : Category) : Option Nat :=
  (baseTerm p).map fun t => match c with
    | .ordinary => t
    | .doubled | .organised => 2 * t

/-- [RD:1930:1398 art. 157] «senza tener conto della diminuzione per le circostanze attenuanti e dell'aumento
    per le circostanze aggravanti, salvo che per le aggravanti per le quali la legge stabilisce una pena di
    specie diversa da quella ordinaria e per quelle ad effetto speciale, nel qual caso si tiene conto
    dell'aumento massimo di pena previsto per l'aggravante». The increase is `num / den`; ordinary ones do
    not count, and no balancing with mitigating ones helps: «Non si applicano le disposizioni dell'articolo 69 e
    il tempo necessario a prescrivere e' determinato a norma del secondo comma.» Reading adopted: the ceiling
    of thirty years that art. 64 sets for increased imprisonment applies here too; art. 157 does not say so.
    For one circumstance with special effect (of several art. 63 lets only the gravest count); a penalty of
    another kind is not modelled. -/
def withAggravation (r : Range) (num den : Nat) : Range :=
  if specialEffect num den then ⟨r.min, Nat.min (years 30) (r.max + r.max * num / den)⟩ else r

/-- Only offences punished with life never lapse. -/
theorem never_lapses_iff (p : StatutoryPenalty) (c : Category) : term p c = none ↔ p = .life := by
  cases p <;> simp [term, baseTerm]

/-- No crime punished in money or custody lapses in less than six years, no contravention in less than
    four. -/
theorem term_at_least_floor (k : OffenceClass) (r : Range) (c : Category) (t : Nat)
    (h : term (.custody k r) c = some t ∨ term (.money k) c = some t) : floor k ≤ t := by
  have hm : floor k ≤ Nat.max r.max (floor k) := Nat.le_max_right _ _
  rcases h with h | h <;> cases c <;>
    simp only [term, baseTerm, Option.map_some, Option.some.injEq] at h <;> omega

/-- Below the floor the length of the penalty makes no difference: a crime punished with six months and one
    punished with six years lapse together. -/
theorem short_penalties_lapse_together (r r' : Range) (h : r.max ≤ years 6) (h' : r'.max ≤ years 6)
    (c : Category) : term (.custody .crime r) c = term (.custody .crime r') c := by
  have e : ∀ x, x ≤ years 6 → Nat.max x (years 6) = years 6 := fun x hx => Nat.max_eq_right hx
  simp only [term, baseTerm, floor, e _ h, e _ h']

/-! ## Interruption and its ceiling -/

/-- [RD:1930:1398 art. 161] «e del doppio nei casi di cui agli articoli 102, 103 e 105»: these words can mean
    an increase by twice the term, or up to twice the term. The text does not decide; the caller must
    choose. -/
inductive DoubleReading where
  | increaseByTwice | upToTwice
  deriving DecidableEq, Repr

/-- Criminal record, as far as art. 161 asks. -/
inductive Record where
  | ordinary                       -- also simple recidivism
  | aggravatedRecidivist           -- art. 99, second paragraph
  | reiteratedRecidivist           -- art. 99, fourth paragraph
  | habitual (r : DoubleReading)   -- artt. 102, 103, 105
  deriving DecidableEq, Repr

/-- Largest increase by interruption, as a fraction of the term. [RD:1930:1398 art. 161] «in nessun caso
    l'interruzione della prescrizione puo' comportare l'aumento di piu' di un quarto del tempo necessario a
    prescrivere, della meta' per i reati di cui agli articoli 318, 319, 319-ter, 319-quater, 320, 321,
    322-bis, limitatamente ai delitti richiamati dal presente comma, e 640-bis, nonche' nei casi di cui
    all'articolo 99, secondo comma, di due terzi nel caso di cui all'articolo 99, quarto comma».
    The rule holds «Salvo che si proceda per i reati di cui all'articolo 51, commi 3-bis e 3-quater, del codice
    di procedura penale»: see `ceiling`. `corruption`: one of the offences listed. If two cases concur, the
    larger increase is taken. -/
def extension (corruption : Bool) : Record → Nat × Nat
  | .ordinary => if corruption then (1, 2) else (1, 4)
  | .aggravatedRecidivist => (1, 2)
  | .reiteratedRecidivist => (2, 3)
  | .habitual .upToTwice => (1, 1)
  | .habitual .increaseByTwice => (2, 1)

/-- Longest possible limitation with interruptions, suspensions apart; `none`, no ceiling.
    [RD:1930:1398 art. 160] «ma in nessun caso i termini stabiliti nell'articolo 157 possono essere prolungati
    oltre i termini di cui all'articolo 161, secondo comma, fatta eccezione per i reati di cui all'articolo
    51, commi 3-bis e 3-quater, del codice di procedura penale.» -/
def ceiling (c : Category) (corruption : Bool) (r : Record) (t : Nat) : Option Nat :=
  if c = .organised then none
  else some (t + t * (extension corruption r).1 / (extension corruption r).2)

/-- [RD:1930:1398 art. 160] «La prescrizione interrotta comincia nuovamente a decorrere dal giorno della
    interruzione. Se piu' sono gli atti interruttivi, la prescrizione decorre dall'ultimo di essi». Days
    from the start to the end of the period, when the last interruption came `last` days after it (0: none). -/
def runsUntil (cap : Option Nat) (t last : Nat) : Nat :=
  match cap with
  | none => last + t
  | some c => Nat.min (last + t) c

/-- Interruptions never shorten the period and never carry it past the ceiling, which lies between 5/4 and
    3 times the term. -/
theorem interruption_bounds (c : Category) (corr : Bool) (r : Record) (t last m : Nat)
    (h : ceiling c corr r t = some m) :
    t ≤ runsUntil (some m) t last ∧ runsUntil (some m) t last ≤ m ∧
    t + t / 4 ≤ m ∧ m ≤ 3 * t := by
  unfold ceiling at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    have hb : t + t / 4 ≤ m ∧ m ≤ 3 * t := by
      rcases r with _ | _ | _ | (_ | _) <;> cases corr <;> simp [extension] at h <;> omega
    refine ⟨?_, Nat.min_le_right _ _, hb.1, hb.2⟩
    exact Nat.le_min.mpr ⟨by omega, by omega⟩

/-- For organised crime and terrorism every interruption gives a whole new term, without end: any day can
    be reached. The offence is not beyond limitation in name, but can be kept alive for ever. -/
theorem organised_crime_without_end (corr : Bool) (r : Record) (t day : Nat) :
    ∃ last, day ≤ runsUntil (ceiling .organised corr r t) t last :=
  ⟨day, by simp [ceiling, runsUntil]⟩

/-- FINDING: reiterated recidivism counts twice. Take the form of two thirds, alone among the circumstances
    with special effect, and a term above the floor of six years. As a circumstance with special effect it
    lengthens the term itself (art. 157, second paragraph), and the lengthened term is then extended by two
    thirds for interruptions (art. 161). The two add up to 25/9 of the statutory maximum, where a person
    without a record has 5/4. (`9 * k` days: a maximum that divides evenly.) -/
theorem reiterated_recidivism_counts_twice (k min : Nat) (h1 : years 6 ≤ 15 * k)
    (h2 : 15 * k ≤ years 30) :
    let r := withAggravation ⟨min, 9 * k⟩ 2 3
    baseTerm (.custody .crime r) = some (15 * k) ∧
    ceiling .ordinary false .reiteratedRecidivist (15 * k) = some (25 * k) := by
  have e : 9 * k + 9 * k * 2 / 3 = 15 * k := by omega
  have m1 : Nat.min (years 30) (15 * k) = 15 * k := Nat.min_eq_right h2
  have m2 : Nat.max (15 * k) (years 6) = 15 * k := Nat.max_eq_left h1
  constructor
  · have w : withAggravation ⟨min, 9 * k⟩ 2 3 = ⟨min, 15 * k⟩ := by
      unfold withAggravation
      rw [ite_eq_left (by decide)]
      simp only [e, m1]
    simp only [w, baseTerm, floor, m2]
  · simp only [ceiling, extension, reduceCtorEq, ite_false, Option.some.injEq]; omega

/-! ## Regimes by the date of the act -/

inductive Regime where
  | law2005   -- L. 251/2005: the period runs through all instances
  | law2017   -- L. 103/2017: suspended after a conviction, up to 18 months for each appeal
  | since2020 -- L. 3/2019 and L. 134/2021: ends with the first judgment, then art. 344-bis c.p.p.
  deriving DecidableEq, Repr

/-- [L:2017:103 art. 1] «Le disposizioni di cui ai commi da 10 a 14 si applicano ai fatti commessi dopo la
    data di entrata in vigore della presente legge.» The law is in force since 3 August 2017; read to the
    letter, acts of that very day are still under the older rules.
    [L:2019:3 art. 1] «Le disposizioni di cui al comma 1, lettere d), e) e f), entrano in vigore il 1° gennaio
    2020.»
    [DPR:1988:447 art. 344-bis] «si applica ai soli procedimenti di impugnazione che hanno a oggetto reati
    commessi a far data dal 1° gennaio 2020».

    Reading adopted: art. 161-bis (2021) goes together with art. 344-bis and covers acts from 1 January
    2020; acts between the two dates keep the suspension of 2017, although its text was replaced in 2019 and
    2021: which law governs them is a question of art. 2 that these texts do not settle. `none`: acts before 8
    December 2005, whose transitional rules (art. 10 of L. 251/2005) are not modelled. -/
def regimeOf (act : Date) : Option Regime :=
  if act < ⟨2005, 12, 8⟩ then none
  else if act ≤ ⟨2017, 8, 3⟩ then some .law2005
  else if act < ⟨2020, 1, 1⟩ then some .law2017
  else some .since2020

/-- The higher ceiling for corruption came in 2017 (paragraph 14) and does not reach earlier acts. -/
def corruptionExtended : Regime → Bool
  | .law2005 => false
  | .law2017 | .since2020 => true

/-- Largest suspension on appeal after convictions. [L:2017:103 art. 1] «per un tempo comunque non superiore a
    un anno e sei mesi», once after a conviction at first and once at second instance. Not modelled: the
    time is counted again if the next judgment acquits or annuls. -/
def appealSuspension (r : Regime) (convictedFirst convictedSecond : Bool) : Nat :=
  match r with
  | .law2017 => (if convictedFirst then months 18 else 0) + (if convictedSecond then months 18 else 0)
  | _ => 0

/-- Length of a period from its first day: whole months on the calendar, then the days left over.
    [RD:1930:1398 art. 14] «si osserva il calendario comune» and «il giorno della decorrenza non e' computato
    nel termine». -/
def addTerm (start : Date) (t : Nat) : Date := (start.addMonths (t / 30)).addDays (Int.ofNat (t % 30))

/-- An offence with its last day of limitation (`none`: it never lapses) and the day of the judgment at
    first instance, if there is one. -/
structure Clock where
  regime : Regime
  lastDay : Option Date
  firstJudgment : Option Date

/-- [RD:1930:1398 art. 161-bis] «Il corso della prescrizione del reato cessa definitivamente con la pronunzia
    della sentenza di primo grado.» An acquittal stops it as much as a conviction. Not modelled: the
    resumption when an annulment sends the case back to first instance. -/
def Clock.lapsed (c : Clock) (on : Date) : Prop :=
  match c.lastDay with
  | none => False
  | some e =>
      match c.regime, c.firstJudgment with
      | .since2020, some j => e < j ∧ e < on
      | _, _ => e < on

theorem life_never_lapses (c : Clock) (h : c.lastDay = none) (on : Date) : ¬ c.lapsed on := by
  simp [Clock.lapsed, h]

/-- For acts from 2020 on, a judgment at first instance in time ends limitation for good. -/
theorem judged_in_time_never_lapses (c : Clock) (e j on : Date) (hr : c.regime = .since2020)
    (he : c.lastDay = some e) (hj : c.firstJudgment = some j) (h : j ≤ e) : ¬ c.lapsed on := by
  simp only [Clock.lapsed, he, hr, hj]
  intro ⟨h1, _⟩
  have a : j.toEpochDays ≤ e.toEpochDays := h
  have b : e.toEpochDays < j.toEpochDays := h1
  omega

/-- For earlier acts the first judgment changes nothing: the offence lapses on appeal like before. -/
theorem older_acts_lapse_on_appeal (c : Clock) (e on : Date) (hr : c.regime ≠ .since2020)
    (he : c.lastDay = some e) : c.lapsed on ↔ e < on := by
  cases h : c.regime <;> simp_all [Clock.lapsed]

/-- What has lapsed stays lapsed. -/
theorem lapse_is_permanent (c : Clock) (d d' : Date) (h : d ≤ d') (k : c.lapsed d) : c.lapsed d' := by
  unfold Clock.lapsed at *
  split at k
  · exact k
  · split at k
    · exact ⟨k.1, Date.lt_of_lt_of_le k.2 h⟩
    · exact Date.lt_of_lt_of_le k h

/-! ## Improcedibility -/

inductive Appeal where
  | appeal | cassation
  deriving DecidableEq, Repr

/-- [DPR:1988:447 art. 344-bis] «La mancata definizione del giudizio di appello entro il termine di due anni
    costituisce causa di improcedibilita' dell'azione penale.» and «La mancata definizione del giudizio di
    cassazione entro il termine di un anno»; transitional rule: «Nei procedimenti di cui al comma 3 nei
    quali l'impugnazione e' proposta entro la data del 31 dicembre 2024, i termini previsti dai commi 1 e 2
    dell'articolo 344-bis del codice di procedura penale sono, rispettivamente, di tre anni per il giudizio
    di appello e di un anno e sei mesi per il giudizio di cassazione.» In months. Not modelled: several
    appeals (the first filed counts), the longer terms after a referral back, and appeals that had reached the
    court before the law of 2021. -/
def appealMonths (a : Appeal) (filed : Date) : Nat :=
  match a, decide (filed ≤ ⟨2024, 12, 31⟩) with
  | .appeal, true => 36
  | .appeal, false => 24
  | .cassation, true => 18
  | .cassation, false => 12

/-- Offences with their own rule on extensions of the limits of art. 344-bis. -/
inductive ExtensionClass where
  | ordinary
  | mafiaAggravated   -- aggravated under art. 416-bis.1, first paragraph
  | listed            -- terrorism, artt. 416-bis, 416-ter, sexual violence, drug association and others
  deriving DecidableEq, Repr

/-- Largest total extension in months; `none`, no limit in total. [DPR:1988:447 art. 344-bis] «per un periodo
    non superiore a un anno nel giudizio di appello e a sei mesi nel giudizio di cassazione. Ulteriori
    proroghe possono essere disposte» for the listed crimes; «i periodi di proroga non possono superare
    complessivamente tre anni nel giudizio di appello e un anno e sei mesi nel giudizio di cassazione» for
    the aggravated ones. Paragraph 8, on annulment with referral, «Fermo restando quanto previsto
    dall'articolo 624», is not modelled. -/
def maxExtension : ExtensionClass → Appeal → Option Nat
  | .ordinary, .appeal => some 12
  | .ordinary, .cassation => some 6
  | .mafiaAggravated, .appeal => some 36
  | .mafiaAggravated, .cassation => some 18
  | .listed, _ => none

/-- Months of extension that count: what the court granted, up to the largest total of the class. -/
def cappedExtension (c : ExtensionClass) (a : Appeal) (grantedMonths : Nat) : Nat :=
  match maxExtension c a with
  | some m => Nat.min grantedMonths m
  | none => grantedMonths

/-- Last day for the judgment on appeal. [DPR:1988:447 art. 344-bis] «decorrono dal novantesimo giorno
    successivo alla scadenza del termine previsto dall'articolo 544» and «Le disposizioni del presente
    articolo non si applicano nei procedimenti per i delitti puniti con l'ergastolo». `none`: no limit.
    `reasonsDue` is the last day for depositing the reasons (`Procedure.lean`); `grantedMonths` are the
    extensions granted, in months, of which no more counts than the statute allows. Not modelled: suspension
    of the terms (6) and the accused who asks to go on (7). -/
def appealDeadline (r : Regime) (life : Bool) (c : ExtensionClass) (a : Appeal) (filed reasonsDue : Date)
    (grantedMonths : Nat) : Option Date :=
  if r = .since2020 ∧ life = false then
    some ((reasonsDue.addDays 90).addMonths (appealMonths a filed + cappedExtension c a grantedMonths))
  else none

/-- An extension beyond the largest total moves the last day no further. -/
theorem extension_is_capped (r : Regime) (life : Bool) (c : ExtensionClass) (a : Appeal)
    (filed due : Date) (m x : Nat) (hm : maxExtension c a = some m) (hx : m ≤ x) :
    appealDeadline r life c a filed due x = appealDeadline r life c a filed due m := by
  have h : cappedExtension c a x = cappedExtension c a m := by
    simp only [cappedExtension, hm]
    exact (Nat.min_eq_right hx).trans (Nat.min_self m).symm
  simp only [appealDeadline, h]

/-- Exactly one clock guards the appeal stage of an offence not punished with life: limitation for acts
    before 2020, the limit of art. 344-bis for later ones. For life there is none. -/
theorem one_clock_on_appeal (r : Regime) (c : ExtensionClass) (a : Appeal) (filed due : Date) (x : Nat)
    (e j on : Date)
    (hj : j ≤ e) (hon : e < on) :
    (Clock.lapsed ⟨r, some e, some j⟩ on ↔ appealDeadline r false c a filed due x = none) ∧
    appealDeadline r true c a filed due x = none := by
  constructor
  · cases r
    · simp [Clock.lapsed, appealDeadline, hon]
    · simp [Clock.lapsed, appealDeadline, hon]
    · have := judged_in_time_never_lapses ⟨.since2020, some e, some j⟩ e j on rfl rfl rfl hj
      simp [this, appealDeadline]
  · simp [appealDeadline]

/-- FINDING: only the crimes *aggravated* by the mafia method have a total limit on extensions; for mafia
    association itself, terrorism, sexual violence and drug association the statute allows one after the
    other without end, so for them art. 344-bis guarantees no last day. -/
theorem listed_crimes_have_no_last_day (c : ExtensionClass) :
    (∃ a, maxExtension c a = none) ↔ c = .listed := by
  cases c
  · exact ⟨fun ⟨a, h⟩ => by cases a <;> simp [maxExtension] at h, fun h => by cases h⟩
  · exact ⟨fun ⟨a, h⟩ => by cases a <;> simp [maxExtension] at h, fun h => by cases h⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨.appeal, rfl⟩⟩

/-- The day of filing decides a whole year: reasons due on 1 October 2024, appeal lodged on 31 December or
    a day later. -/
theorem transitional_step :
    appealDeadline .since2020 false .ordinary .appeal ⟨2024, 12, 31⟩ ⟨2024, 10, 1⟩ 0 = some ⟨2027, 12, 30⟩ ∧
    appealDeadline .since2020 false .ordinary .appeal ⟨2025, 1, 1⟩ ⟨2024, 10, 1⟩ 0 = some ⟨2026, 12, 30⟩ := by
  decide

/-! ## Conditional suspension of the penalty -/

/-- Age when the offence was committed, artt. 163 and 98. -/
inductive AgeBand where
  | minor | young | adult | elderly
  deriving DecidableEq, Repr

/-- [RD:1930:1398 art. 163] «Se il reato e' stato commesso da un minore degli anni diciotto», «da persona di
    eta' superiore agli anni diciotto ma inferiore agli anni ventuno o da chi ha compiuto gli anni
    settanta». The day of the eighteenth birthday is counted as past eighteen. -/
def bandOf (age : Int) : AgeBand :=
  if age < 18 then .minor else if age < 21 then .young else if age < 70 then .adult else .elderly

/-- [RD:1930:1398 art. 163] «per un tempo non superiore a due anni», «una pena restrittiva della liberta'
    personale non superiore a tre anni» for minors, «non superiore a due anni e sei mesi» for the young and
    the old. -/
def AgeBand.limit : AgeBand → Nat
  | .minor => years 3
  | .young | .elderly => years 2 + months 6
  | .adult => years 2

structure Sentence where
  custody : Nat  -- days
  fine : Nat     -- cents

/-- Custody and money together, converted under art. 135. -/
def Sentence.total (s : Sentence) : Nat := s.custody + daysForFine s.fine

/-- What can be suspended. [RD:1930:1398 art. 163] «quando la pena nel complesso, ragguagliata a norma
    dell'articolo 135, sia superiore a due anni, il giudice puo' ordinare che l'esecuzione della pena
    detentiva rimanga sospesa.» -/
inductive Suspendable where
  | nothing | custodyOnly | everything
  deriving DecidableEq, Repr

/-- A fine alone above the limit leaves nothing to suspend. -/
def suspendable (b : AgeBand) (s : Sentence) : Suspendable :=
  if s.total ≤ b.limit then .everything
  else if 0 < s.custody ∧ s.custody ≤ b.limit then .custodyOnly
  else .nothing

/-- A fine never stands in the way of suspending the custody: only its own length counts. -/
theorem fine_never_blocks_custody (b : AgeBand) (s : Sentence) (hc : 0 < s.custody) :
    suspendable b s ≠ .nothing ↔ s.custody ≤ b.limit := by
  unfold suspendable Sentence.total
  by_cases h : s.custody ≤ b.limit
  · by_cases k : s.custody + daysForFine s.fine ≤ b.limit <;> simp [h, k, hc]
  · have k : ¬ s.custody + daysForFine s.fine ≤ b.limit := by omega
    simp [h, k]

/-- A fine alone within the ordinary maximum of art. 24 can always be suspended, even tripled for wealth. -/
theorem fine_alone_always_suspendable (b : AgeBand) (cents : Nat) (h : cents ≤ euros 150000) :
    suspendable b ⟨0, cents⟩ = .everything := by
  have k : daysForFine cents ≤ 600 := by simp only [daysForFine, euros] at *; omega
  have l : 720 ≤ b.limit := by cases b <;> decide
  unfold suspendable Sentence.total
  rw [ite_eq_left (by simp only [Nat.zero_add]; omega)]

/-- An earlier custodial sentence for a crime. -/
structure Prior where
  penalty : Nat
  suspended : Bool
  rehabilitated : Bool

/-- [RD:1930:1398 art. 164] «il giudice presume che il colpevole si asterra' dal commettere ulteriori reati» and
    «puo' disporre la sospensione condizionale qualora la pena da infliggere, cumulata con quella irrogata
    con la precedente condanna anche per delitto, non superi i limiti stabiliti dall'articolo 163». The
    Constitutional Court opened the same way after a sentence that was not suspended (95/1976), and beyond
    the limit after rehabilitation (32/2026). Reading adopted: judgment 32/2026 does not touch the rule
    that the benefit is granted once, so it helps only if the earlier sentence was not suspended. Second
    reading adopted: only custody is added to the earlier penalty, not a fine converted into days.
    Not modelled: several earlier sentences, habitual offenders, security measures (which the benefit makes
    inapplicable, «tranne che si tratti della confisca») and the obligations of art. 165. -/
def mayBeSuspended (goodPrognosis : Bool) (b : AgeBand) (s : Sentence) (prior : Option Prior) : Prop :=
  goodPrognosis = true ∧ suspendable b s ≠ .nothing ∧
    match prior with
    | none => True
    | some p => p.penalty + s.custody ≤ b.limit ∨ (p.rehabilitated = true ∧ p.suspended = false)

/-- Two suspended sentences never add up to more than the limit for one. -/
theorem two_suspensions_within_one_limit (g : Bool) (b : AgeBand) (s : Sentence) (p : Prior)
    (h : mayBeSuspended g b s (some p)) (k : p.suspended = true) : p.penalty + s.custody ≤ b.limit := by
  obtain ⟨_, _, h | ⟨_, h⟩⟩ := h
  · exact h
  · simp [k] at h

/-- [RD:1930:1398 art. 163] «per il termine di cinque anni se la condanna e' per delitto e di due anni se la
    condanna e' per contravvenzione»; one year if the penalty is at most one year and, before the
    first judgment, the harm was repaired, its consequences removed or a restorative programme completed. -/
def probation (c : OffenceClass) (shortAndRepaired : Bool) : Nat :=
  if shortAndRepaired then years 1 else match c with
    | .crime => years 5
    | .contravention => years 2

inductive Revocation where
  | mandatory | discretionary | none
  deriving DecidableEq, Repr

/-- What happened after the suspension. -/
inductive LaterEvent where
  /-- A crime, or a contravention of the same kind, committed in the period and punished with custody.
      `suspendedAgain`: the new penalty was itself suspended under the last paragraph of art. 164. -/
  | newOffenceWithCustody (suspendedAgain : Bool)
  | obligationsNotMet
  | convictedForEarlierCrime (penalty : Nat)
  | nothing

/-- [RD:1930:1398 art. 168] «Salva la disposizione dell'ultimo comma dell'art. 164, la sospensione
    condizionale della pena e' revocata di diritto qualora, nei termini stabiliti, il condannato: 1) commetta
    un delitto ovvero una contravvenzione della stessa indole, per cui venga inflitta una pena detentiva, o non
    adempia agli obblighi impostigli; 2) riporti un'altra condanna per un delitto anteriormente commesso a
    pena che, cumulata a quella precedentemente sospesa, supera i limiti stabiliti dall'art. 163» and «il
    giudice, tenuto conto dell'indole e della gravita' del reato, puo' revocare l'ordine di sospensione».
    Reading adopted of the opening words: a second suspension under art. 164 leaves the first standing. Not
    modelled: revocation of a suspension granted against art. 164, and the continued offence (judgment
    86/1970). -/
def revocation (b : AgeBand) (suspendedPenalty : Nat) : LaterEvent → Revocation
  | .newOffenceWithCustody suspendedAgain => if suspendedAgain then .none else .mandatory
  | .obligationsNotMet => .mandatory
  | .convictedForEarlierCrime p =>
      if b.limit < suspendedPenalty + p then .mandatory else .discretionary
  | .nothing => .none

/-- Granting and revoking use one threshold: a second penalty that could itself be suspended next to the
    first never revokes the first by operation of law. -/
theorem grant_and_revocation_agree (b : AgeBand) (s : Sentence) (p : Prior) (g : Bool)
    (h : mayBeSuspended g b s (some p)) (k : p.suspended = true) :
    revocation b p.penalty (.convictedForEarlierCrime s.custody) = .discretionary := by
  have := two_suspensions_within_one_limit g b s p h k
  simp only [revocation]
  rw [ite_eq_right (by omega)]

end ItalianLaw.Criminal.Extinction
