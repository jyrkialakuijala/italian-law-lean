import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Time
import ItalianLaw.Criminal.Punishment

/-!
# Criminal liability

Codice penale, artt. 1–2 (legality, succession of laws), 42–43, 47 (fault and mistake), 50–55
(justifications), 56 (attempt), 88, 89, 91, 92, 94, 95, 97, 98 (capacity), 110, 112, 114–116, 119
(participation). Not modelled: conversion of custody into money by a later law (2, third paragraph), mistake
of law and deceit by another (47, last paragraph, 48), threat by another (54, third paragraph), incapacity
caused by oneself or by others (86, 87), drugs (93), deaf-mutism (96), use of someone who cannot be punished
(111), negligent cooperation (113), special offenders (117).
-/

namespace ItalianLaw.Criminal.Liability

open ItalianLaw.Core ItalianLaw.Criminal.Punishment

/-! ## Legality and succession of laws -/

/-- What one law makes of the concrete case: `none`, no offence; `some n`, the penalty that the court would
    impose under it, on one scale of severity. -/
abbrev Result := Option Nat

/-- The law of the time of the act and all later ones, up to the judgment.
    `temporary`: the law of the time is exceptional or temporary. -/
structure Succession where
  atAct : Result
  later : List Result
  temporary : Bool

/-- [RD:1930:1398 art. 2] «Nessuno puo' essere punito per un fatto che, secondo la legge del tempo in cui fu
    commesso, non costituiva reato. Nessuno puo' essere punito per un fatto che, secondo una legge
    posteriore, non costituisce reato», «Se la legge del tempo in cui fu commesso il reato e le posteriori
    sono diverse, si applica quella le cui disposizioni sono piu' favorevoli al reo, salvo che sia stata
    pronunciata sentenza irrevocabile. Se si tratta di leggi eccezionali o temporanee, non si applicano le
    disposizioni dei capoversi precedenti.»

    Every later law counts, an intermediate one too. Not modelled: decree-laws that lapse (judgment
    51/1985 noted at art. 2) and the effect of a final judgment. -/
def Succession.applied (s : Succession) : Result :=
  match s.atAct with
  | none => none
  | some p =>
      if s.temporary then some p
      else s.later.foldl (fun best r => match best, r with
        | some a, some b => some (Nat.min a b)
        | _, _ => none) (some p)

private def combine (best r : Result) : Result :=
  match best, r with
  | some a, some b => some (Nat.min a b)
  | _, _ => none

private theorem foldl_none (rs : List Result) : rs.foldl combine none = none := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact ih

private theorem foldl_le (rs : List Result) (a t : Nat) (h : rs.foldl combine (some a) = some t) :
    t ≤ a ∧ ∀ r ∈ rs, ∃ b, r = some b ∧ t ≤ b := by
  induction rs generalizing a with
  | nil => simp at h; subst h; simp
  | cons r rs ih =>
      cases r with
      | none =>
          rw [List.foldl_cons, show combine (some a) none = none from rfl, foldl_none] at h
          cases h
      | some b =>
          have h' : rs.foldl combine (some (Nat.min a b)) = some t := h
          obtain ⟨h1, h2⟩ := ih _ h'
          have h3 : t ≤ a := Nat.le_trans h1 (Nat.min_le_left _ _)
          have h4 : t ≤ b := Nat.le_trans h1 (Nat.min_le_right _ _)
          refine ⟨h3, ?_⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨b, rfl, h4⟩
          · exact h2 r hr

/-- No punishment without a law in force at the time of the act. -/
theorem nulla_poena (s : Succession) (h : s.atAct = none) : s.applied = none := by
  simp [Succession.applied, h]

/-- The penalty applied is never above the one of any law in the succession: neither the law of the time,
    nor a later one, even if it has already been replaced. -/
theorem applied_is_most_favourable (s : Succession) (t : Nat) (ht : s.temporary = false)
    (h : s.applied = some t) :
    (∃ a, s.atAct = some a ∧ t ≤ a) ∧ ∀ r ∈ s.later, ∃ b, r = some b ∧ t ≤ b := by
  unfold Succession.applied at h
  cases ha : s.atAct with
  | none => simp [ha] at h
  | some a =>
      simp only [ha, ht] at h
      obtain ⟨h1, h2⟩ := foldl_le s.later a t h
      exact ⟨⟨a, rfl, h1⟩, h2⟩

/-- One later law without the offence is enough, even if a third law punishes the act again. -/
theorem abolition_is_final (s : Succession) (ht : s.temporary = false) (h : none ∈ s.later) :
    s.applied = none := by
  cases hs : s.applied with
  | none => rfl
  | some t =>
      obtain ⟨_, h2⟩ := applied_is_most_favourable s t ht hs
      obtain ⟨b, hb, _⟩ := h2 none h
      cases hb

/-- A temporary law outlives its own abolition for the acts done under it. -/
theorem temporary_law_survives (p : Nat) (later : List Result) :
    Succession.applied ⟨some p, later, true⟩ = some p := rfl

/-- `a` is more favourable than `b` in the abstract: both ends of its range are at most those of `b`. -/
def abstractlyMilder (a b : Range) : Prop := a.min ≤ b.min ∧ a.max ≤ b.max

instance (a b : Range) : Decidable (abstractlyMilder a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- "The more favourable law" has no answer for two ranges as such: 2 to 10 years against 3 to 8. A court
    near the minimum finds the first milder, one near the maximum the second. The rule of art. 2 is well
    defined only on concrete results, as in `Succession`. -/
theorem favourable_law_needs_the_concrete_case :
    let a : Range := ⟨years 2, years 10⟩
    let b : Range := ⟨years 3, years 8⟩
    ¬ abstractlyMilder a b ∧ ¬ abstractlyMilder b a ∧ a.min < b.min ∧ b.max < a.max := by decide

/-- When one range is milder in the abstract, a court that keeps the relative position of the penalty
    within the range (at `k` parts of `n`) always comes to the milder result under that law. -/
theorem abstract_implies_concrete (a b : Range) (n k : Nat) (hk : k ≤ n) (h : abstractlyMilder a b) :
    a.min * (n - k) + a.max * k ≤ b.min * (n - k) + b.max * k := by
  have := hk
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h.1) (Nat.mul_le_mul_right _ h.2)

/-! ## Fault -/

/-- [RD:1930:1398 art. 43] «e' doloso, o secondo l'intenzione», «e' preterintenzionale, o oltre
    l'intenzione», «e' colposo, o contro l'intenzione». -/
inductive Mens where
  | none | negligent | beyondIntention | intentional
  deriving DecidableEq, Repr

/-- What the statute says of an offence. -/
structure Offence where
  offenceClass : OffenceClass
  negligencePunished : Bool       -- only read for crimes
  beyondIntentionPunished : Bool  -- only read for crimes

/-- [RD:1930:1398 art. 42] «Nessuno puo' essere punito per un fatto preveduto dalla legge come delitto, se non
    l'ha commesso con dolo, salvi i casi di delitto preterintenzionale o colposo espressamente preveduti
    dalla legge.» and «Nelle contravvenzioni ciascuno risponde della propria azione od omissione cosciente
    e volontaria, sia essa dolosa o colposa.» Not modelled: strict liability (third paragraph). -/
def Offence.answersFor (o : Offence) (m : Mens) : Bool :=
  match o.offenceClass, m with
  | _, .none => false
  | .contravention, _ => true
  | .crime, .intentional => true
  | .crime, .negligent => o.negligencePunished
  | .crime, .beyondIntention => o.beyondIntentionPunished

theorem no_liability_without_fault (o : Offence) : o.answersFor .none = false := by
  cases o with
  | mk c a b => cases c <;> rfl

/-- `none`: a contravention committed by a negligent mistake, of which the article, speaking of negligent
    crimes (*delitto*) only, does not say whether it is punished.
    [RD:1930:1398 art. 47] «L'errore sul fatto che costituisce il reato esclude la punibilita' dell'agente.
    Nondimeno, se si tratta di errore determinato da colpa, la punibilita' non e' esclusa, quando il fatto
    e' preveduto dalla legge come delitto colposo.» -/
def Offence.answersAfterMistake (o : Offence) (mistakeByNegligence : Bool) : Option Bool :=
  match o.offenceClass with
  | .crime => some (mistakeByNegligence && o.negligencePunished)
  | .contravention => if mistakeByNegligence then none else some false

/-- A mistake of fact is a full defence to a crime that exists only in the intentional form, however
    careless the mistake. -/
theorem careless_mistake_excuses_intentional_crime (o : Offence) (c : Bool)
    (h : o.offenceClass = .crime) (k : o.negligencePunished = false) :
    o.answersAfterMistake c = some false := by
  simp [Offence.answersAfterMistake, h, k]

/-! ## Attempt -/

/-- Statutory penalty of a crime as far as attempt needs it. -/
inductive CrimePenalty where
  | life
  | imprisonment (r : Range)
  deriving DecidableEq, Repr

/-- [RD:1930:1398 art. 56] «con la reclusione non inferiore a dodici anni, se la pena stabilita e'
    l'ergastolo; e, negli altri casi, con la pena stabilita per il delitto, diminuita da un terzo a due
    terzi.» The range runs from the minimum less two thirds to the maximum less one third; art. 132 keeps
    it above fifteen days. -/
def attemptRange : CrimePenalty → Range
  | .life => atLeast (years 12)
  | .imprisonment r => ⟨Nat.max (days 15) (r.min / 3), Nat.max (days 15) (2 * r.max / 3)⟩

/-- The attempt is punished less than the completed crime, and never below the legal minimum of
    imprisonment. -/
theorem attempt_milder (r : Range) (hv : r.Valid) (h : days 15 ≤ r.min) :
    (attemptRange (.imprisonment r)).Valid ∧ abstractlyMilder (attemptRange (.imprisonment r)) r ∧
    days 15 ≤ (attemptRange (.imprisonment r)).min := by
  simp only [attemptRange, Range.Valid, abstractlyMilder, days, Nat.max_def] at *
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> (repeat' split) <;> omega

/-- Attempted murder: 7 to 16 years; if the completed murder is punished with life, 12 to 24. The floor of
    12 years is nearly twice that of the simple form. -/
theorem attempted_murder :
    attemptRange (.imprisonment (atLeast (years 21))) = ⟨years 7, years 16⟩ ∧
    attemptRange .life = ⟨years 12, years 24⟩ := by decide

/-- Conduct after the attempt has begun. [RD:1930:1398 art. 56] «Se il colpevole volontariamente desiste
    dall'azione, soggiace soltanto alla pena per gli atti compiuti, qualora questi costituiscano per se'
    un reato diverso. Se volontariamente impedisce l'evento, soggiace alla pena stabilita per il delitto
    tentato, diminuita da un terzo alla meta'.» -/
inductive Withdrawal where
  | none | desisted | preventedResult
  deriving DecidableEq, Repr

/-- Range for the attempted crime itself; `none`, it is not punished (another offence may be). -/
def afterWithdrawal (p : CrimePenalty) : Withdrawal → Option Range
  | .none => some (attemptRange p)
  | .desisted => none
  | .preventedResult =>
      let r := attemptRange p
      some ⟨Nat.max (days 15) (r.min / 2), Nat.max (days 15) (2 * r.max / 3)⟩

/-- Stopping in time pays more than undoing the harm afterwards, and that pays more than nothing. -/
theorem withdrawal_order (p : CrimePenalty) :
    afterWithdrawal p .desisted = none ∧
    ∀ r, afterWithdrawal p .preventedResult = some r →
      r.max ≤ (attemptRange p).max ∧ r.min ≤ (attemptRange p).min := by
  refine ⟨rfl, ?_⟩
  intro r h
  simp only [afterWithdrawal, Option.some.injEq] at h
  subst h
  have h1 : days 15 ≤ (attemptRange p).min := by
    cases p with
    | life => decide
    | imprisonment r => exact Nat.le_max_left _ _
  have h2 : days 15 ≤ (attemptRange p).max := by
    cases p with
    | life => decide
    | imprisonment r => exact Nat.le_max_left _ _
  constructor
  · exact Nat.max_le.mpr ⟨h2, by omega⟩
  · exact Nat.max_le.mpr ⟨h1, by omega⟩

/-! ## Capacity -/

/-- [RD:1930:1398 art. 97] «Non e' imputabile chi, nel momento in cui ha commesso il fatto, non aveva compiuto
    i quattordici anni.»
    [RD:1930:1398 art. 98] «E' imputabile chi, nel momento in cui ha commesso il fatto, aveva compiuto i
    quattordici anni, ma non ancora i diciotto, se aveva capacita' d'intendere e di volere; ma la pena e'
    diminuita. Nei casi di cui al primo periodo la capacita' di intendere e di volere del minore si presume
    fino a prova contraria.»

    The second sentence is in force since 23 October 2026. `presumed` says whether it applies to the case;
    whether it reaches earlier acts is a question of art. 2 left to the caller. Reading adopted for adults:
    capacity is taken for granted unless denied, since art. 88 names its absence as the exception; no
    article says so in words. -/
def imputable (age : Int) (capacity : Finding) (presumed : Bool) : Bool :=
  if age < 14 then false
  else if age < 18 && !presumed then capacity.isEstablished
  else capacity != .denied

theorem under_fourteen_never (age : Int) (c : Finding) (p : Bool) (h : age < 14) :
    imputable age c p = false := by simp [imputable, h]

/-- The reform of 2026 changes one situation only: a minor of 14 to 17 whose capacity has not been
    established either way was not imputable before and is imputable now. -/
theorem presumption_changes_only_doubt (age : Int) (c : Finding) :
    imputable age c true ≠ imputable age c false ↔ 14 ≤ age ∧ age < 18 ∧ c = .unassessed := by
  by_cases h : age < 14
  · have : ¬ 14 ≤ age := by omega
    simp [imputable, h, this]
  · have h' : 14 ≤ age := by omega
    by_cases k : age < 18
    · cases c <;> simp [imputable, h, k, h', Finding.isEstablished]
    · simp [imputable, h, k]

/-- State of mind at the time of the act, artt. 88–95. -/
inductive MentalState where
  | sound
  | insanity (total : Bool)
  | accidentalIntoxication (full : Bool)
  | otherIntoxication              -- voluntary or negligent
  | plannedIntoxication
  | habitualIntoxication
  | chronicIntoxication (total : Bool)
  deriving DecidableEq, Repr

inductive Effect where
  | notImputable | reduced | unchanged | increased
  deriving DecidableEq, Repr

/-- [RD:1930:1398 art. 88] «era, per infermita', in tale stato di mente da escludere la capacita' d'intendere o
    di volere» [RD:1930:1398 art. 89] «risponde del reato commesso; ma la pena e' diminuita»
    [RD:1930:1398 art. 91] «a cagione di piena ubriachezza derivata da caso fortuito o da forza maggiore»
    [RD:1930:1398 art. 92] «L'ubriachezza non derivata da caso fortuito o da forza maggiore non esclude ne'
    diminuisce la imputabilita'. Se l'ubriachezza era preordinata al fine di commettere il reato, o di
    prepararsi una scusa, la pena e' aumentata.»
    [RD:1930:1398 art. 94] «Quando il reato e' commesso in stato di ubriachezza, e questa e' abituale, la pena
    e' aumentata.»
    [RD:1930:1398 art. 95] «Per i fatti commessi in stato di cronica intossicazione prodotta da alcool ovvero
    da sostanze stupefacenti, si applicano le disposizioni contenute negli articoli 88 e 89.» -/
def MentalState.effect : MentalState → Effect
  | .sound => .unchanged
  | .insanity total | .accidentalIntoxication total | .chronicIntoxication total =>
      if total then .notImputable else .reduced
  | .otherIntoxication => .unchanged
  | .plannedIntoxication | .habitualIntoxication => .increased

/-- FINDING: the scale of the law turns round: habitual drunkenness (art. 94) raises the penalty, while chronic
    intoxication (art. 95), where it excludes or greatly reduces the capacity, excludes or lowers it. -/
theorem drinking_scale_turns_round :
    MentalState.otherIntoxication.effect = .unchanged ∧
    MentalState.habitualIntoxication.effect = .increased ∧
    (MentalState.chronicIntoxication false).effect = .reduced ∧
    (MentalState.chronicIntoxication true).effect = .notImputable := by decide

/-! ## Self-defence and necessity -/

/-- Facts of a claim of defence, each found by the court. -/
structure Defence where
  forced : Bool             -- costretto dalla necessità di difendere un diritto
  present : Bool            -- pericolo attuale
  unjust : Bool             -- offesa ingiusta
  proportionate : Bool      -- difesa proporzionata, judged without the presumptions
  /-- In a home (art. 614) or a place of business, where the defender is lawfully present. -/
  protectedPlace : Bool
  /-- A lawfully held weapon or another suitable means was used. -/
  lawfulMeans : Bool
  defendsSafety : Bool
  defendsProperty : Bool
  attackerDesisted : Bool
  dangerOfAggression : Bool
  /-- Repels an intrusion carried out with violence or the threat of arms or other physical coercion. -/
  repelsViolentIntrusion : Bool

/-- [RD:1930:1398 art. 52] «sussiste sempre il rapporto di proporzione di cui al primo comma del presente
    articolo se taluno legittimamente presente in uno dei luoghi ivi indicati usa un'arma legittimamente
    detenuta o altro mezzo idoneo al fine di difendere: a) la propria o la altrui incolumita': b) i beni
    propri o altrui, quando non vi e' desistenza e vi e' pericolo d'aggressione.» -/
def Defence.proportionPresumed (d : Defence) : Bool :=
  d.protectedPlace && d.lawfulMeans &&
    (d.defendsSafety || (d.defendsProperty && !d.attackerDesisted && d.dangerOfAggression))

/-- [RD:1930:1398 art. 52] «Non e' punibile chi ha commesso il fatto, per esservi stato costretto dalla
    necessita' di difendere un diritto proprio od altrui contro il pericolo attuale di un'offesa ingiusta,
    sempre che la difesa sia proporzionata all'offesa.» First three paragraphs. -/
def Defence.ordinary (d : Defence) : Bool :=
  d.forced && d.present && d.unjust && (d.proportionate || d.proportionPresumed)

/-- [RD:1930:1398 art. 52] «Nei casi di cui al secondo e al terzo comma agisce sempre in stato di legittima
    difesa colui che compie un atto per respingere l'intrusione posta in essere, con violenza o minaccia di
    uso di armi o di altri mezzi di coazione fisica, da parte di una o piu' persone». The text leaves open
    what the "cases" are: with `placesOnly` the places alone, otherwise also the lawful means and the purposes
    of the second paragraph. -/
def Defence.justified (placesOnly : Bool) (d : Defence) : Bool :=
  d.ordinary || (d.protectedPlace && d.repelsViolentIntrusion && (placesOnly || d.proportionPresumed))

/-- The presumption of the second paragraph replaces proportion only: without necessity or a present danger
    the home gives no licence. -/
theorem home_does_not_replace_necessity (placesOnly : Bool) (d : Defence)
    (h : d.forced = false ∨ d.present = false) (k : d.repelsViolentIntrusion = false) :
    d.justified placesOnly = false := by
  rcases h with h | h <;> simp [Defence.justified, Defence.ordinary, h, k]

/-- Property defended at home against an attacker who gives up is judged by the ordinary proportion. -/
theorem desisting_attacker_ends_presumption (d : Defence) (h : d.attackerDesisted = true)
    (k : d.defendsSafety = false) : d.proportionPresumed = false := by
  simp [Defence.proportionPresumed, h, k]

/-- FINDING: the fourth paragraph (which says "always") does not repeat the condition of the first that the
    defender was forced by necessity. Read to the letter it justifies, whatever its "cases" are, an act
    against a violent intrusion that nothing made necessary; or "state of legitimate defence" refers back to
    the first paragraph, and then the fourth adds little. The text does not settle it. -/
theorem literal_fourth_paragraph_drops_necessity :
    ∃ d : Defence, d.forced = false ∧ d.ordinary = false ∧ ∀ placesOnly, d.justified placesOnly = true :=
  ⟨⟨false, true, true, false, true, true, true, false, false, false, true⟩, rfl, rfl, by decide⟩

/-- [RD:1930:1398 art. 54] «per esservi stato costretto dalla necessita' di salvare se' od altri dal pericolo
    attuale di un danno grave alla persona, pericolo da lui non volontariamente causato, ne' altrimenti
    evitabile, sempre che il fatto sia proporzionato al pericolo. Questa disposizione non si applica a chi
    ha un particolare dovere giuridico di esporsi al pericolo.» -/
structure Necessity where
  forced : Bool
  present : Bool
  seriousHarmToPerson : Bool
  causedVoluntarily : Bool
  avoidable : Bool
  proportionate : Bool
  dutyToFaceDanger : Bool

def Necessity.excused (n : Necessity) : Bool :=
  n.forced && n.present && n.seriousHarmToPerson && !n.causedVoluntarily && !n.avoidable &&
    n.proportionate && !n.dutyToFaceDanger

/-- [RD:1930:1398 art. 55] «si applicano le disposizioni concernenti i delitti colposi, se il fatto e'
    preveduto dalla legge come delitto colposo.» and «la punibilita' e' esclusa se chi ha commesso il fatto
    per la salvaguardia della propria o altrui incolumita' ha agito nelle condizioni di cui all'articolo
    61, primo comma, n. 5) ovvero in stato di grave turbamento, derivante dalla situazione di pericolo in
    atto». `o` is the offence, `homeCase` a case of art. 52, second to fourth paragraph; `none` for a
    contravention, on which the article is silent. -/
def liableForNegligentExcess (o : Offence) (homeCase forSafety weakenedOrDistressed : Bool) : Option Bool :=
  if homeCase && forSafety && weakenedOrDistressed then some false
  else match o.offenceClass with
    | .crime => some o.negligencePunished
    | .contravention => none

/-- Grave distress excuses the excess at home, not in the street. -/
theorem distress_excuses_only_at_home (o : Offence) (h : o.offenceClass = .crime) :
    liableForNegligentExcess o true true true = some false ∧
    liableForNegligentExcess o false true true = some o.negligencePunished := by
  simp [liableForNegligentExcess, h]

/-! ## Participation -/

/-- A participant, as far as artt. 112, 114, 116, 118 and 119 ask. -/
structure Participant where
  minorContribution : Bool        -- minima importanza
  organizer : Bool                -- art. 112, first paragraph, no. 2
  usedAuthorityOrMinor : Bool     -- art. 112, first paragraph, nos. 3 and 4, or second paragraph
  personalExcuse : Bool           -- a subjective circumstance that excludes the penalty

/-- [RD:1930:1398 art. 112] «1° se il numero delle persone, che sono concorse nel reato, e' di cinque o piu',
    salvo che la legge disponga altrimenti; 2° per chi, anche fuori dei casi preveduti dai due numeri
    seguenti, ha promosso od organizzato la cooperazione nel reato» -/
def Participant.aggravated (group : List Participant) (p : Participant) : Bool :=
  decide (5 ≤ group.length) || p.organizer || p.usedAuthorityOrMinor

/-- [RD:1930:1398 art. 114] «Tale disposizione non si applica nei casi indicati nell'articolo 112.» -/
def Participant.mayBeMitigated (group : List Participant) (p : Participant) : Bool :=
  p.minorContribution && !p.aggravated group

/-- FINDING: in a group of five or more nobody can have the mitigation for a contribution of minimal
    importance, since art. 114 excludes all cases of art. 112 and no. 1 of that article is a mere head
    count. The fifth person takes the benefit from the other four, whatever each of them did (unless the law
    of the single offence disposes otherwise, as no. 1 itself allows). -/
theorem fifth_participant_removes_mitigation (group : List Participant) (p : Participant)
    (h : 5 ≤ group.length) : p.mayBeMitigated group = false ∧ p.aggravated group = true := by
  simp [Participant.mayBeMitigated, Participant.aggravated, h]

/-- In numbers: from 2/3 of the penalty, the best case of four participants, to at least the whole of it. -/
theorem fifth_participant_step (p q : Nat) (h : ordinaryIncrease p q) (hp : 0 < p) :
    ordinaryReduction p (p - p / 3) ∧ (3 ≤ p → p - p / 3 < q) := by
  simp only [ordinaryIncrease, ordinaryReduction] at *; omega

/-- [RD:1930:1398 art. 119] «Le circostanze soggettive le quali escludono la pena per taluno di coloro che
    sono concorsi nel reato hanno effetto soltanto riguardo alla persona a cui si riferiscono. Le
    circostanze oggettive che escludono la pena hanno effetto per tutti coloro che sono concorsi nel
    reato.»
    [RD:1930:1398 art. 110] «Quando piu' persone concorrono nel medesimo reato, ciascuna di esse soggiace alla
    pena per questo stabilita, salve le disposizioni degli articoli seguenti.» -/
def Participant.punishable (objectiveJustification : Bool) (p : Participant) : Bool :=
  !objectiveJustification && !p.personalExcuse

/-- A defence that lies in the act frees all; one that lies in the person frees that person only. -/
theorem excuses_travel_only_if_objective (group : List Participant) :
    group.filter (Participant.punishable true) = [] ∧
    ∀ p ∈ group, p.personalExcuse = false → p ∈ group.filter (Participant.punishable false) := by
  constructor
  · induction group with
    | nil => rfl
    | cons p ps ih => simp [Participant.punishable]
  · intro p hp h
    simp [hp, Participant.punishable, h]

/-- [RD:1930:1398 art. 115] «Salvo che la legge disponga altrimenti, qualora due o piu' persone si accordino
    allo scopo di commettere un reato, e questo non sia commesso, nessuna di esse e' punibile per il solo
    fatto dell'accordo.» Attempt begins with suitable, unequivocal acts directed to commit a crime (*delitto*,
    art. 56); agreement does not reach it. For an agreement to commit a crime the court may order a security
    measure (not modelled). -/
def punishableStage (agreed suitableUnequivocalActs : Bool) (associationOffence : Bool) : Bool :=
  suitableUnequivocalActs || (agreed && associationOffence)

/-- [RD:1930:1398 art. 116] «Qualora il reato commesso sia diverso da quello voluto da taluno dei concorrenti,
    anche questi ne risponde, se l'evento e' conseguenza della sua azione od omissione. Se il reato
    commesso e' piu' grave di quello voluto, la pena e' diminuita riguardo a chi volle il reato meno
    grave.» `none`: does not answer for it; `some b`: answers, with a reduction if `b`. -/
def answersForDifferentOffence (causal : Bool) (wanted committed : Nat) : Option Bool :=
  if causal then some (decide (wanted < committed)) else none

theorem agreement_alone_unpunished : punishableStage true false false = false := rfl

end ItalianLaw.Criminal.Liability
