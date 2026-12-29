import ItalianLaw.Core.Money

/-!
# Penalties: kinds, limits, circumstances, recidivism, conversion

Codice penale, artt. 17, 18, 22–26, 63–67, 69, 69-bis, 73, 78, 99, 132, 133-bis, 135. The list of the ordinary
circumstances (artt. 61, 62, 62-bis), the subjective ones (art. 70) and concurrence with life imprisonment
(art. 72) are not modelled.

    LEFT OUT RD:1930:1398 63: of several circumstances with special effect only the gravest counts (4, 5)
    LEFT OUT RD:1930:1398 27: proportional fines, which have no maximum
    LEFT OUT RD:1930:1398 78: limits for arrest, fines and penalties of different kinds

Custodial penalties are counted in days. Reading adopted: for the arithmetic of penalties a month is 30
days and a year is twelve such months (360 days), so that fractions of a penalty come out in whole
months; art. 134 c.p. applies penalties by days, months and years without fixing the length of either.
Periods that run on the calendar (`Extinction.lean`) are turned back into months before dates are added.
-/

namespace ItalianLaw.Criminal.Punishment

open ItalianLaw.Core

def days (n : Nat) : Nat := n
def months (n : Nat) : Nat := 30 * n
def years (n : Nat) : Nat := 360 * n

/-! ## Kinds and general limits -/

/-- [RD:1930:1398 art. 17] «Le pene principali stabilite per i delitti sono: […] 2° l'ergastolo; […] 3° la
    reclusione; 4° la multa. Le pene principali stabilite per le contravvenzioni sono: 1° l'arresto; 2°
    l'ammenda.» -/
inductive Kind where
  | life          -- ergastolo
  | imprisonment  -- reclusione
  | crimeFine     -- multa
  | arrest        -- arresto
  | minorFine     -- ammenda
  deriving DecidableEq, Repr

/-- The two classes of offence: *delitto* and *contravvenzione*. -/
inductive OffenceClass where
  | crime | contravention
  deriving DecidableEq, Repr

def Kind.offenceClass : Kind → OffenceClass
  | .life | .imprisonment | .crimeFine => .crime
  | .arrest | .minorFine => .contravention

/-- [RD:1930:1398 art. 18] «Sotto la denominazione di pene detentive o restrittive della liberta' personale
    la legge comprende: l'ergastolo, la reclusione e l'arresto.» -/
def Kind.custodial : Kind → Bool
  | .life | .imprisonment | .arrest => true
  | .crimeFine | .minorFine => false

/-- An inclusive range: days for custody, cents for money. -/
structure Range where
  min : Nat
  max : Nat
  deriving DecidableEq, Repr

def Range.Valid (r : Range) : Prop := r.min ≤ r.max
def Range.contains (r : Range) (x : Nat) : Prop := r.min ≤ x ∧ x ≤ r.max
/-- `a` lies within `b`. -/
def Range.within (a b : Range) : Prop := b.min ≤ a.min ∧ a.max ≤ b.max

instance (r : Range) : Decidable r.Valid := inferInstanceAs (Decidable (_ ≤ _))
instance (r : Range) (x : Nat) : Decidable (r.contains x) := inferInstanceAs (Decidable (_ ∧ _))
instance (a b : Range) : Decidable (a.within b) := inferInstanceAs (Decidable (_ ∧ _))

/-- Limits of each kind of penalty; none for *ergastolo*, which art. 22 calls perpetual.
    [RD:1930:1398 art. 22] «La pena dell'ergastolo e' perpetua»
    [RD:1930:1398 art. 23] «La pena della reclusione si estende da quindici giorni a ventiquattro anni»
    [RD:1930:1398 art. 24] «La pena della multa consiste nel pagamento allo Stato di una somma non inferiore
    a euro 50, ne' superiore a euro 50.000.»
    [RD:1930:1398 art. 25] «La pena dell'arresto si estende da cinque giorni a tre anni»
    [RD:1930:1398 art. 26] «una somma non inferiore a euro 20 ne' superiore a euro 10.000» -/
def Kind.limits : Kind → Option Range
  | .life => none
  | .imprisonment => some ⟨days 15, years 24⟩
  | .crimeFine => some ⟨euros 50, euros 50000⟩
  | .arrest => some ⟨days 5, years 3⟩
  | .minorFine => some ⟨euros 20, euros 10000⟩

theorem limits_valid (k : Kind) (r : Range) (h : k.limits = some r) : r.Valid := by
  cases k <;> simp only [Kind.limits, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> decide

/-- A statute that sets only a minimum leaves the maximum to art. 23.
    [RD:1930:1398 art. 575] «e' punito con la reclusione non inferiore ad anni ventuno» -/
def atLeast (min : Nat) : Range := ⟨min, years 24⟩

/-- [RD:1930:1398 art. 132] «Nell'aumento o nella diminuzione della pena non si possono oltrepassare i
    limiti stabiliti per ciascuna specie di pena, salvi i casi espressamente determinati dalla legge.» -/
def clamp (r : Range) (x : Nat) : Nat := Nat.max r.min (Nat.min r.max x)

/-- No increase or reduction leaves the limits of the kind of penalty. -/
theorem clamp_within (r : Range) (h : r.Valid) (x : Nat) : r.contains (clamp r x) := by
  unfold Range.Valid at h; unfold Range.contains clamp
  simp only [Nat.max_def, Nat.min_def]; (repeat' split) <;> omega

theorem clamp_of_contains (r : Range) (x : Nat) (h : r.contains x) : clamp r x = x := by
  unfold Range.contains at h; unfold clamp
  simp only [Nat.max_def, Nat.min_def]; (repeat' split) <;> omega

theorem clamp_mono (r : Range) (x y : Nat) (h : x ≤ y) : clamp r x ≤ clamp r y := by
  unfold clamp
  simp only [Nat.max_def, Nat.min_def]; (repeat' split) <;> omega

/-! ## One circumstance -/

/-- [RD:1930:1398 art. 64] «Quando ricorre una circostanza aggravante, e l'aumento di pena non e'
    determinato dalla legge, e' aumentata fino a un terzo la pena che dovrebbe essere inflitta per il reato
    commesso.» `q` may replace `p`. Reading adopted: "up to a third" does not exclude an increase of
    zero, since the text gives no minimum. -/
def ordinaryIncrease (p q : Nat) : Prop := p ≤ q ∧ 3 * q ≤ 4 * p

/-- [RD:1930:1398 art. 65] «3° le altre pene sono diminuite in misura non eccedente un terzo.» -/
def ordinaryReduction (p q : Nat) : Prop := q ≤ p ∧ 2 * p ≤ 3 * q

instance (p q : Nat) : Decidable (ordinaryIncrease p q) := inferInstanceAs (Decidable (_ ∧ _))
instance (p q : Nat) : Decidable (ordinaryReduction p q) := inferInstanceAs (Decidable (_ ∧ _))

/-- [RD:1930:1398 art. 64] «Nondimeno, la pena della reclusione da applicare per effetto dell'aumento non
    puo' superare gli anni trenta.» An express exception to the 24 years of art. 23. -/
def increasedCeiling : Nat := years 30

/-- [RD:1930:1398 art. 63] «Sono circostanze ad effetto speciale quelle che importano un aumento o una
    diminuzione della pena superiore ad un terzo.» The change is the fraction `num / den`. -/
def specialEffect (num den : Nat) : Prop := den < 3 * num

instance (n d : Nat) : Decidable (specialEffect n d) := inferInstanceAs (Decidable (_ < _))

/-! ## Several circumstances of the same sign -/

/-- [RD:1930:1398 art. 63] «Se concorrono piu' circostanze aggravanti, ovvero piu' circostanze attenuanti,
    l'aumento o la diminuzione di pena si opera sulla quantita' di essa risultante dall'aumento o dalla
    diminuzione precedente.» `Chain step n p q`: `q` can be reached from `p` in `n` successive steps. -/
def Chain (step : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | 0, p, q => q = p
  | n + 1, p, q => ∃ r, Chain step n p r ∧ step r q

/-- [RD:1930:1398 art. 66] «Se concorrono piu' circostanze aggravanti, la pena da applicare per effetto degli
    aumenti non puo' superare il triplo del massimo stabilito dalla legge per il reato, salvo che si tratti
    delle circostanze indicate nel secondo capoverso dell'articolo 63, ne' comunque eccedere: 1) gli anni
    trenta, se si tratta della reclusione; 2) gli anni cinque, se si tratta dell'arresto». Reading adopted: one
    circumstance of art. 63, third paragraph (penalty of another kind or special effect), among the others is
    enough to lift the threefold limit. -/
def aggravatedCustodyCap (k : Kind) (statutoryMax : Nat) (anySpecial : Bool) : Option Nat :=
  let absolute := match k with
    | .imprisonment => some (years 30)
    | .arrest => some (years 5)
    | _ => none
  absolute.map fun a => if anySpecial then a else Nat.min a (3 * statutoryMax)

/-- [RD:1930:1398 art. 67] «In tal caso, quando non si tratta delle circostanze indicate nel secondo
    capoverso dell'articolo 63, la pena non puo' essere applicata in misura inferiore ad un quarto.» -/
def mitigatedFloorRespected (p q : Nat) : Prop := p ≤ 4 * q

instance (p q : Nat) : Decidable (mitigatedFloorRespected p q) := inferInstanceAs (Decidable (_ ≤ _))

/-- The threefold ceiling of art. 66 is idle up to three ordinary aggravating circumstances … -/
theorem three_aggravating_below_triple (n : Nat) (hn : n ≤ 3) (p q max : Nat) (hp : p ≤ max)
    (h : Chain ordinaryIncrease n p q) : q ≤ 3 * max := by
  match n, hn with
  | 0, _ => simp only [Chain] at h; omega
  | 1, _ => simp only [Chain, ordinaryIncrease] at h; obtain ⟨r, h0, h1⟩ := h; omega
  | 2, _ =>
      simp only [Chain, ordinaryIncrease] at h; obtain ⟨r, ⟨s, h0, h1⟩, h2⟩ := h; omega
  | 3, _ =>
      simp only [Chain, ordinaryIncrease] at h; obtain ⟨r, ⟨s, ⟨t, h0, h1⟩, h2⟩, h3⟩ := h; omega

/-- … and the floor of one quarter of art. 67 is idle up to three ordinary mitigating ones. -/
theorem three_mitigating_above_quarter (n : Nat) (hn : n ≤ 3) (p q : Nat)
    (h : Chain ordinaryReduction n p q) : mitigatedFloorRespected p q := by
  unfold mitigatedFloorRespected
  match n, hn with
  | 0, _ => simp only [Chain] at h; omega
  | 1, _ => simp only [Chain, ordinaryReduction] at h; obtain ⟨r, h0, h1⟩ := h; omega
  | 2, _ =>
      simp only [Chain, ordinaryReduction] at h; obtain ⟨r, ⟨s, h0, h1⟩, h2⟩ := h; omega
  | 3, _ =>
      simp only [Chain, ordinaryReduction] at h; obtain ⟨r, ⟨s, ⟨t, h0, h1⟩, h2⟩, h3⟩ := h; omega

/-- Both limits start to matter with the fourth circumstance: (4/3)⁴ > 3 and (2/3)⁴ < 1/4. -/
theorem fourth_circumstance_binds :
    (Chain ordinaryIncrease 4 81 256 ∧ ¬ 256 ≤ 3 * 81) ∧
    (Chain ordinaryReduction 4 81 16 ∧ ¬ mitigatedFloorRespected 81 16) := by
  refine ⟨⟨⟨192, ⟨144, ⟨108, ⟨81, rfl, ?_⟩, ?_⟩, ?_⟩, ?_⟩, by decide⟩,
    ⟨⟨24, ⟨36, ⟨54, ⟨81, rfl, ?_⟩, ?_⟩, ?_⟩, ?_⟩, by decide⟩⟩ <;> decide

/-! ## Mitigation of life imprisonment -/

/-- [RD:1930:1398 art. 65] «2° alla pena dell'ergastolo e' sostituita la reclusione da venti a ventiquattro
    anni» -/
def lifeWithOneMitigating : Range := ⟨years 20, years 24⟩

/-- [RD:1930:1398 art. 67] «2° a dieci anni di reclusione, se per il delitto la legge stabilisce la pena
    dell'ergastolo.» -/
def lifeMitigatedFloor : Nat := years 10

/-- With two ordinary mitigating circumstances the penalty stays above thirteen years, so the floor of
    ten is idle; with three it can bind: 20 years, a third off twice, is less than nine. -/
theorem life_floor_binds_at_third (p : Nat) (hp : lifeWithOneMitigating.contains p) :
    (∀ q, Chain ordinaryReduction 1 p q → lifeMitigatedFloor < q) ∧
    ∃ q, Chain ordinaryReduction 2 (years 20) q ∧ q < lifeMitigatedFloor := by
  refine ⟨?_, 3200, ⟨4800, ⟨years 20, rfl, by decide⟩, by decide⟩, by decide⟩
  rintro q ⟨r, h0, h1⟩
  have h0 : r = p := h0
  simp only [ordinaryReduction, lifeMitigatedFloor, lifeWithOneMitigating, Range.contains, years] at *
  omega

/-- [RD:1930:1398 art. 577-bis] «Quando ricorre una sola circostanza attenuante ovvero quando una circostanza
    attenuante concorre con taluna delle circostanze aggravanti di cui al secondo comma, e la prima e'
    ritenuta prevalente, la pena non puo' essere inferiore ad anni ventiquattro.» -/
def femicideOneMitigatingFloor : Nat := years 24

/-- FINDING: for *femminicidio* by an adult with one ordinary mitigating circumstance the special floor (24
    years) equals the top of the range that art. 65 puts in the place of *ergastolo* (20 to 24): the penalty
    is fixed at exactly 24 years, and the court has nothing left to graduate. (With several the floor is
    fifteen years.) -/
theorem femicide_one_mitigating_is_fixed (p : Nat) :
    (lifeWithOneMitigating.contains p ∧ femicideOneMitigatingFloor ≤ p) ↔ p = years 24 := by
  simp only [Range.contains, lifeWithOneMitigating, femicideOneMitigatingFloor, years]; omega

/-! ## Balancing aggravating against mitigating circumstances -/

/-- Outcome of the comparison of art. 69, a judgement of the court. -/
inductive Balance where
  | aggravatingPrevail | equivalent | mitigatingPrevail
  deriving DecidableEq, Repr

/-- Limits that the law puts on the comparison.
    * `noPrevalence`: [RD:1930:1398 art. 69] «esclusi i casi previsti dall'articolo 99, quarto comma, nonche'
      dagli articoli 111 e 112, primo comma, numero 4), per cui vi e' divieto di prevalenza delle
      circostanze attenuanti sulle ritenute circostanze aggravanti».
    * `noComparison`: [RD:1930:1398 art. 69-bis] «non possono essere ritenute equivalenti o prevalenti rispetto
      a queste», «e le diminuzioni di pena si operano sulla quantita' di pena risultante dall'aumento
      conseguente alle predette aggravanti». Each article has its own exceptions, not modelled: art. 69-bis
      itself saves art. 98, and artt. 624-bis and 628 have a like rule with other exceptions. -/
inductive Ban where
  | none | noPrevalence | noComparison
  deriving DecidableEq, Repr

def Ban.allows : Ban → Balance → Bool
  | .none, _ => true
  | .noPrevalence, .mitigatingPrevail => false
  | .noPrevalence, _ => true
  | .noComparison, .aggravatingPrevail => true
  | .noComparison, _ => false

theorem bans_nested (b : Balance) (h : Ban.noComparison.allows b = true) :
    Ban.noPrevalence.allows b = true := by cases b <;> simp_all [Ban.allows]

/-- Which penalties `q` can follow from `p` with one ordinary aggravating and one ordinary mitigating
    circumstance. [RD:1930:1398 art. 69] «Se fra le circostanze aggravanti e quelle attenuanti il giudice
    ritiene che vi sia equivalenza, si applica la pena che sarebbe inflitta se non concorresse alcuna di
    dette circostanze.» Under `noComparison` the reduction is not lost: it follows the increase. -/
def balanced (ban : Ban) (p q : Nat) : Prop :=
  match ban with
  | .noComparison => ∃ r, ordinaryIncrease p r ∧ ordinaryReduction r q
  | b => (b.allows .aggravatingPrevail = true ∧ ordinaryIncrease p q) ∨
         (b.allows .equivalent = true ∧ q = p) ∨
         (b.allows .mitigatingPrevail = true ∧ ordinaryReduction p q)

/-- Where prevalence is barred the penalty never falls below the one without circumstances. -/
theorem no_prevalence_never_below (p q : Nat) (h : balanced .noPrevalence p q) : p ≤ q := by
  simp only [balanced, Ban.allows, ordinaryIncrease] at h
  rcases h with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · omega
  · simp at h

/-- FINDING: the stricter ban is not always the harsher one. Under art. 69-bis the increase comes first
    and the reduction is still granted on the result: +1/3 then -1/3 gives 8/9 of the penalty, less
    than what the milder ban of art. 69, fourth paragraph, allows at all. -/
theorem stricter_ban_can_be_milder :
    balanced .noComparison 9 8 ∧ ¬ balanced .noPrevalence 9 8 := by
  refine ⟨⟨12, by decide, by decide⟩, ?_⟩
  intro h; have := no_prevalence_never_below _ _ h; omega

/-- A whole increase of one third is needed for that: the reduction can never bring the penalty below
    two thirds, whatever the ban. -/
theorem two_thirds_always (ban : Ban) (p q : Nat) (h : balanced ban p q) : 2 * p ≤ 3 * q := by
  cases ban
  case noComparison =>
    obtain ⟨r, h1, h2⟩ := h
    simp only [ordinaryIncrease, ordinaryReduction] at h1 h2; omega
  all_goals
    simp only [balanced, ordinaryIncrease, ordinaryReduction] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- Mitigating circumstances for which the Constitutional Court has lifted the ban on prevalence over
    recidivism under art. 99, fourth paragraph; each item is one judgment noted at art. 69. -/
inductive Mitigating where
  | drugsMinor            -- d.P.R. 309/1990, art. 73, paragraph 5
  | drugsCooperation      -- d.P.R. 309/1990, art. 73, paragraph 7
  | drugAssociationCooperation -- d.P.R. 309/1990, art. 74, paragraph 7
  | receivingMinor        -- art. 648, second paragraph
  | selfLaunderingMinor   -- art. 648-ter.1, second paragraph, wording of 2014 to 2021
  | sexualViolenceMinor   -- art. 609-bis, third paragraph
  | bankruptcyMinor       -- r.d. 267/1942, art. 219, third paragraph
  | partialInsanity       -- art. 89
  | differentOffence      -- art. 116, second paragraph
  | kidnappingMinor       -- lieve entità, art. 630
  | robberyMinor          -- lieve entità, art. 628
  | smallLoss             -- art. 62, no. 4
  | fullReparation        -- art. 62, no. 6, first part
  | theftCooperation      -- art. 625-bis
  | generic               -- art. 62-bis
  | other
  deriving DecidableEq, Repr

/-- [RD:1930:1398 art. 69] «nella parte in cui, relativamente ai delitti puniti con la pena edittale
    dell'ergastolo, prevede il divieto di prevalenza delle circostanze attenuanti sulla recidiva reiterata»
    and «relativamente al reato di sequestro di persona a scopo di estorsione, di cui all'art. 630 cod.
    pen., il divieto di prevalenza delle circostanze attenuanti generiche» are void; the other judgments
    lift the ban for one circumstance each. -/
def banAgainstReiterated (m : Mitigating) (punishedWithLife kidnappingForRansom : Bool) : Ban :=
  if punishedWithLife then .none
  else match m with
    | .other => .noPrevalence
    | .generic => if kidnappingForRansom then .none else .noPrevalence
    | _ => .none

/-- The ban survives only for crimes not punished with *ergastolo*: the most serious crimes are the ones
    where every mitigating circumstance may prevail over reiterated recidivism. -/
theorem life_crimes_free_of_ban (m : Mitigating) (k : Bool) :
    banAgainstReiterated m true k = .none := rfl

/-! ## Recidivism -/

/-- The forms of art. 99, after the previous conviction for an intentional crime. `reiterated` is the
    fourth paragraph; its flag says that a case of the second paragraph is also present. -/
inductive Recidivism where
  | simple                       -- first paragraph
  | aggravated (cases : Nat)     -- second and third paragraph, by number of cases present
  | reiterated (aggravated : Bool)
  deriving DecidableEq, Repr

/-- Largest increase as a fraction. [RD:1930:1398 art. 99] «puo' essere sottoposto ad un aumento di un terzo
    della pena da infliggere per il nuovo delitto non colposo», «La pena puo' essere aumentata fino alla
    meta'», «Qualora concorrano piu' circostanze fra quelle indicate al secondo comma, l'aumento di pena
    e' della meta'» and «Se il recidivo commette un altro delitto non colposo, l'aumento della pena, nel
    caso di cui al primo comma, e' della meta' e, nei casi previsti dal secondo comma, e' di due terzi.» -/
def Recidivism.fraction : Recidivism → Nat × Nat
  | .simple => (1, 3)
  | .aggravated _ => (1, 2)
  | .reiterated false => (1, 2)
  | .reiterated true => (2, 3)

/-- [RD:1930:1398 art. 99] «In nessun caso l'aumento di pena per effetto della recidiva puo' superare il
    cumulo delle pene risultante dalle condanne precedenti alla commissione del nuovo delitto non colposo.»
    A maximum: whether the third and fourth paragraph, which say that the increase "is" a half or two thirds,
    leave the court a smaller one, the text does not decide. Judgment 185/2015 struck out only the words that
    made the increase of the fifth paragraph mandatory; its minimum of one third is not modelled. -/
def Recidivism.maxIncrease (r : Recidivism) (penalty previousPenalties : Nat) : Nat :=
  Nat.min (penalty * r.fraction.1 / r.fraction.2) previousPenalties

theorem recidivism_capped (r : Recidivism) (p c : Nat) : r.maxIncrease p c ≤ c :=
  Nat.min_le_right _ _

/-- Never more than two thirds, whatever the record. -/
theorem recidivism_at_most_two_thirds (r : Recidivism) (p c : Nat) : 3 * r.maxIncrease p c ≤ 2 * p := by
  have h : r.maxIncrease p c ≤ p * r.fraction.1 / r.fraction.2 := Nat.min_le_left _ _
  rcases r with _ | _ | (_ | _) <;> simp only [Recidivism.fraction] at h <;> omega

/-- Only simple recidivism is an ordinary circumstance; every other form has special effect, so it counts
    for limitation, jurisdiction and precautionary measures unless a rule excludes it. -/
theorem only_simple_recidivism_is_ordinary (r : Recidivism) :
    ¬ specialEffect r.fraction.1 r.fraction.2 ↔ r = .simple := by
  rcases r with _ | _ | (_ | _) <;> simp [Recidivism.fraction, specialEffect]

/-! ## Several offences -/

/-- [RD:1930:1398 art. 73] «Se piu' reati importano pene temporanee detentive della stessa specie, si applica
    una pena unica, per un tempo eguale alla durata complessiva delle pene» and «Quando concorrono piu'
    delitti, per ciascuno dei quali deve infliggersi la pena della reclusione non inferiore a ventiquattro
    anni, si applica l'ergastolo.» The Constitutional Court (168/1994) excluded minors from this.
    [RD:1930:1398 art. 78] «la pena da applicare a norma dello stesso articolo non puo' essere superiore al
    quintuplo della piu' grave fra le pene concorrenti, ne' comunque eccedere: 1) trenta anni per la
    reclusione». `none` is *ergastolo*. For imprisonment alone, in days. -/
def cumulate (minor : Bool) (penalties : List Nat) : Option Nat :=
  if minor = false ∧ 2 ≤ (penalties.filter (fun p => decide (years 24 ≤ p))).length then none
  else some (Nat.min (Nat.min penalties.sum (5 * penalties.foldr Nat.max 0)) (years 30))

theorem cumulate_at_most_thirty_years (m : Bool) (ps : List Nat) (t : Nat) (h : cumulate m ps = some t) :
    t ≤ years 30 := by
  unfold cumulate at h; split at h
  · simp at h
  · simp only [Option.some.injEq] at h; subst h; exact Nat.min_le_right _ _

/-- A minor never reaches *ergastolo* by cumulation. -/
theorem minor_cumulation_is_temporary (ps : List Nat) : (cumulate true ps).isSome = true := by
  simp [cumulate]

private theorem sum_le_length_mul (ps : List Nat) : ps.sum ≤ ps.length * ps.foldr Nat.max 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      simp only [List.sum_cons, List.length_cons, List.foldr_cons]
      have h1 : p ≤ Nat.max p (ps.foldr Nat.max 0) := Nat.le_max_left _ _
      have h2 : ps.foldr Nat.max 0 ≤ Nat.max p (ps.foldr Nat.max 0) := Nat.le_max_right _ _
      have h3 := Nat.mul_le_mul_left ps.length h2
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- The fivefold limit of art. 78 can matter only from the sixth offence on. -/
theorem fivefold_idle_up_to_five (ps : List Nat) (h : ps.length ≤ 5) :
    ps.sum ≤ 5 * ps.foldr Nat.max 0 :=
  Nat.le_trans (sum_le_length_mul ps) (Nat.mul_le_mul_right _ h)

/-- The step of art. 73: a day less on one of two penalties of 24 years turns life into thirty years. -/
theorem life_by_cumulation_cliff :
    cumulate false [years 24, years 24] = none ∧
    cumulate false [years 24, years 24 - 1] = some (years 30) := by decide

/-! ## Money: limits still written in lire -/

/-- Lire to cents at the fixed rate of 1936.27 lire for one euro, rounded to the nearest cent; the rate is
    not quoted from the texts used here. -/
def lire (l : Nat) : Nat := (l * 10000 + 96813) / 193627

/-- [RD:1930:1398 art. 66] «3) e, rispettivamente, lire venti milioni o quattro milioni, se si tratta della
    multa o dell'ammenda; ovvero, rispettivamente, lire sessanta milioni o dodici milioni se il giudice si
    avvale della facolta' di aumento indicata nel capoverso dell'articolo 133-bis». -/
def aggravatedFineCap (k : Kind) (increasedForWealth : Bool) : Option Nat :=
  match k, increasedForWealth with
  | .crimeFine, false => some (lire 20000000)
  | .crimeFine, true => some (lire 60000000)
  | .minorFine, false => some (lire 4000000)
  | .minorFine, true => some (lire 12000000)
  | _, _ => none

/-- FINDING: the ceilings of art. 66 for pecuniary penalties are still those of 1981 (€ 10,329.14 and
    € 2,065.83), while artt. 24 and 26, in force since 8 August 2009, set the ordinary maxima at € 50,000 and
    € 10,000. With several aggravating circumstances the "increased" fine is capped at about a fifth of
    the maximum without any; even with the tripling of art. 133-bis the cap on the *multa* stays below it. -/
theorem aggravated_fine_cap_below_ordinary_maximum :
    aggravatedFineCap .crimeFine false = some 1032914 ∧
    aggravatedFineCap .minorFine false = some 206583 ∧
    lire 60000000 < euros 50000 ∧ 4 * lire 20000000 < euros 50000 ∧ 4 * lire 4000000 < euros 10000 := by
  decide

/-! ## Conversion of money into custody -/

/-- [RD:1930:1398 art. 135] «Salvo quanto previsto da particolari disposizioni di legge», «il computo ha luogo
    calcolando euro 250, o frazione di euro 250, di pena pecuniaria per un giorno di pena detentiva»: every
    started € 250 is a day. -/
def daysForFine (cents : Nat) : Nat := (cents + 24999) / 25000

theorem conversion_mono (a b : Nat) (h : a ≤ b) : daysForFine a ≤ daysForFine b := by
  unfold daysForFine; omega

/-- Converting the total is never worse than converting each fine; two fines of one euro cost two days,
    the same two euros together cost one. -/
theorem convert_total_first (a b : Nat) :
    daysForFine (a + b) ≤ daysForFine a + daysForFine b ∧
    daysForFine (a + b) + 1 ≥ daysForFine a + daysForFine b ∧
    daysForFine (euros 1) + daysForFine (euros 1) = 2 * daysForFine (euros 1 + euros 1) := by
  refine ⟨?_, ?_, by decide⟩ <;> unfold daysForFine <;> omega

/-- The largest ordinary *multa* is worth 200 days, the largest *ammenda* 40. -/
theorem fine_maxima_in_days :
    daysForFine (euros 50000) = 200 ∧ daysForFine (euros 10000) = 40 := by decide

/-- [RD:1930:1398 art. 133-bis] «Il giudice puo' aumentare la multa o l'ammenda stabilite dalla legge sino al
    triplo o diminuirle sino ad un terzo» -/
def wealthAdjusted (fine adjusted : Nat) : Prop := fine ≤ 3 * adjusted ∧ adjusted ≤ 3 * fine

/-- Tripling for wealth keeps every fine below two years of custody (600 days at most). -/
theorem wealthy_fine_below_two_years (fine adjusted : Nat) (h : fine ≤ euros 50000)
    (k : wealthAdjusted fine adjusted) : daysForFine adjusted ≤ 600 := by
  simp only [wealthAdjusted, daysForFine, euros] at *; omega

end ItalianLaw.Criminal.Punishment
