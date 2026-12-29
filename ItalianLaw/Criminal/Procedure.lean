import ItalianLaw.Core.Terms
import ItalianLaw.Criminal.Extinction
import ItalianLaw.Criminal.Offences
import ItalianLaw.Public.Days

/-!
# Criminal procedure: courts, time limits, custody before judgment, special proceedings

Codice di procedura penale (D.P.R. 447/1988), artt. 4–6, 33-bis, 33-ter (courts), 405–407
(investigations), 273–275, 280, 303, 304 (custody), 438, 442, 444 (special proceedings), 544, 585 (reasons
and appeals). Not modelled: the reduction of the terms of custody for minors.

    LEFT OUT DPR:1988:447 405, 406, 407: notice of the end of the investigation, taking of evidence before trial, procedure
    LEFT OUT DPR:1988:447 172: terms in hours, filing by computer
    LEFT OUT DPR:1988:447 275: presumptions for listed crimes (3, 3.1), sick, old and pregnant persons (4 to 4-quinquies)
    LEFT OUT DPR:1988:447 280: breach of an earlier measure (3) and the crimes of paragraph 3-bis, open to prison all the same
    LEFT OUT DPR:1988:447 303: abbreviated trial (b-bis), terms that run again after a referral or an escape (2, 3)
    LEFT OUT DPR:1988:447 304: causes of suspension and co-accused; only the utmost limit of paragraph 6 is modelled
    LEFT OUT DPR:1988:447 438: request subject to evidence, nullities, other requests in the alternative
    LEFT OUT DPR:1988:447 544: term doubled when another judgment has precedence (3-bis)
    LEFT OUT DPR:1988:447 444: accessory penalties, confiscation, costs, restitution for crimes against the administration
-/

namespace ItalianLaw.Criminal.Procedure

open ItalianLaw.Core ItalianLaw.Criminal.Punishment ItalianLaw.Criminal.Extinction
open ItalianLaw.Criminal.Liability ItalianLaw.Criminal.Offences

/-! ## Which court -/

inductive Court where
  | assise | bench | singleJudge
  deriving DecidableEq, Repr

/-- An offence as the rules on jurisdiction see it. `penalty` follows art. 4: aggravating circumstances count
    only if they have special effect or change the kind of penalty. The four flags stand for the lists of
    offences by article, which are not reproduced. -/
structure Charge where
  penalty : CrimePenalty
  attempted : Bool
  /-- Excluded from the *corte di assise* by art. 5, letter a: attempted murder, robbery, extortion, mafia
      association, drug crimes. -/
  assiseExcluded : Bool
  /-- Given to it whatever the penalty: letters b and c (artt. 579, 580, 584; death caused by an
      intentional crime, but not under artt. 586, 588 and 593), d and d-bis. -/
  assiseByKind : Bool
  /-- Given to the bench by art. 33-bis, paragraph 1. -/
  benchByKind : Bool
  /-- Given to the single judge by art. 33-ter, paragraphs 1 and 1-bis (art. 73 of the drug act without the
      circumstances of art. 80, art. 572 aggravated, art. 612-ter). -/
  singleByKind : Bool

def maxAtLeast : CrimePenalty → Nat → Bool
  | .life, _ => true
  | .imprisonment r, n => decide (n ≤ r.max)

/-- [DPR:1988:447 art. 5] «per i delitti per i quali la legge stabilisce la pena dell'ergastolo o della
    reclusione non inferiore nel massimo a ventiquattro anni, esclusi i delitti, comunque aggravati, di
    tentato omicidio, di rapina, di estorsione e di associazioni di tipo mafioso anche straniere, e i
    delitti, comunque aggravati, previsti dal decreto del Presidente della Repubblica 9 ottobre 1990, n.
    309» [DPR:1988:447 art. 6] «Il tribunale e' competente per i reati che non appartengono alla competenza
    della corte di assise o del giudice di pace.»
    [DPR:1988:447 art. 33-bis] «salva la disposizione dell'articolo 33-ter, comma 1, i delitti puniti con la
    pena della reclusione superiore nel massimo a dieci anni, anche nell'ipotesi del tentativo»
    [DPR:1988:447 art. 33-ter] «Il tribunale giudica in composizione monocratica, altresi', in tutti i casi
    non previsti dall'articolo 33-bis o da altre disposizioni di legge.»

    `penalty` is that of the completed crime. Reading adopted: for the *assise* an attempt is measured by
    its own reduced penalty (art. 4), for the bench by that of the completed crime, which is how "even in
    the case of attempt" is taken. Not modelled: the justice of the peace. -/
def Charge.court (c : Charge) : Court :=
  let own := if c.attempted then .imprisonment (attemptRange c.penalty) else c.penalty
  if c.assiseByKind || (maxAtLeast own (years 24) && !c.assiseExcluded) then .assise
  else if c.benchByKind then .bench
  else if c.singleByKind then .singleJudge
  else if maxAtLeast c.penalty (years 10 + 1) then .bench
  else .singleJudge

/-- A crime with a maximum of exactly ten years goes to the single judge, the strict "more than ten" of
    art. 33-bis leaves it out; exactly twenty-four goes to the *assise*, whose rule is "not less than". -/
theorem court_thresholds (min : Nat) :
    Charge.court ⟨.imprisonment ⟨min, years 10⟩, false, false, false, false, false⟩ = .singleJudge ∧
    Charge.court ⟨.imprisonment ⟨min, years 24⟩, false, false, false, false, false⟩ = .assise ∧
    Charge.court ⟨.imprisonment ⟨min, years 24 - 1⟩, false, false, false, false, false⟩ = .bench := by
  simp [Charge.court, maxAtLeast, years]

/-- Murder is for the *assise*, attempted murder for the bench. A crime punished with life goes to the
    *assise* even when only attempted, since the attempt reaches 24 years, unless art. 5 excludes it. -/
theorem murder_courts :
    Charge.court ⟨Crime.murder.penalty, false, false, false, false, false⟩ = .assise ∧
    Charge.court ⟨Crime.murder.penalty, true, true, false, false, false⟩ = .bench ∧
    Charge.court ⟨.life, true, true, false, false, false⟩ = .bench ∧
    Charge.court ⟨.life, true, false, false, false, false⟩ = .assise := by decide

/-- FINDING: art. 33-ter gives the crimes of art. 73 of the drug act, without the circumstances of art. 80, to
    the single judge whatever the penalty: one judge alone can pass a sentence of twenty years, twice the ten
    above which art. 33-bis as a rule wants three. (The other crimes moved in this way are those of artt. 572
    aggravated and 612-ter.) -/
theorem single_judge_for_twenty_years :
    Charge.court ⟨.imprisonment ⟨years 6, years 20⟩, false, true, false, false, true⟩ = .singleJudge ∧
    Charge.court ⟨.imprisonment ⟨years 6, years 20⟩, false, true, false, false, false⟩ = .bench := by decide

/-! ## Length of investigations -/

inductive InvestigationKind where
  | contravention
  | crime
  | listed      -- art. 407, paragraph 2: serious crimes, complex cases, acts abroad, linked offices
  deriving DecidableEq, Repr

/-- In months. [DPR:1988:447 art. 405] «entro il termine di un anno dalla data in cui il nome della persona alla
    quale e' attribuito il reato e' iscritto nel registro delle notizie di reato. Il termine e' di sei mesi,
    se si procede per una contravvenzione, e di un anno e sei mesi, se si procede per taluno dei delitti
    indicati nell'articolo 407, comma 2.» -/
def InvestigationKind.term : InvestigationKind → Nat
  | .contravention => 6
  | .crime => 12
  | .listed => 18

/-- [DPR:1988:447 art. 406] «La proroga puo' essere autorizzata per una sola volta e per un tempo non superiore
    a sei mesi.» -/
def extensionMonths : Nat := 6

/-- [DPR:1988:447 art. 407] «la durata delle indagini preliminari non puo' comunque superare diciotto mesi o,
    se si procede per una contravvenzione, un anno.» «La durata massima e' tuttavia di due anni» -/
def InvestigationKind.maximum : InvestigationKind → Nat
  | .contravention => 12
  | .crime => 18
  | .listed => 24

/-- The two rules meet exactly: the term with its one extension is the maximum, for every kind. -/
theorem one_extension_reaches_maximum (k : InvestigationKind) :
    k.term + extensionMonths = k.maximum := by cases k <;> rfl

/-- [DPR:1988:447 art. 407] «non possono essere utilizzati gli atti di indagine compiuti dopo la scadenza del
    termine per la conclusione delle indagini preliminari stabilito dalla legge o prorogato dal giudice.» Not
    modelled: a term that starts with the complaint of the victim (405), and acts after the notice that the
    investigation is closed (415-bis). -/
def usable (k : InvestigationKind) (registered act : Date) (extended : Nat) : Prop :=
  act ≤ registered.addMonths (k.term + Nat.min extended extensionMonths)

/-- [L:2025:181 art. 13] «In tutti i casi in cui la legge fa riferimento all'articolo 575 del codice penale, il
    richiamo si intende a tutti gli effetti operato anche all'articolo 577-bis del medesimo codice».
    [DPR:1988:447 art. 407] «delitti consumati o tentati di cui agli articoli 575, 628, terzo comma, 628-bis,
    629, secondo comma, e 630». Without the clause *femminicidio* would have the ordinary term.
    By the name of the crime alone: any crime may be "listed" for the complexity of the case, and association
    (416) is where arrest is mandatory. -/
def kindOf : Crime → InvestigationKind
  | .murder | .murderOfFormerPartner | .murderAggravated | .femicide
  | .robberyAggravated | .robberyTwoAggravations | .robberyByGroup | .extortionAggravated
  | .kidnappingForRansom | .mafia | .mafiaLeader | .mafiaArmed | .mafiaArmedLeader => .listed
  | _ => .crime

/-- Whatever never lapses is investigated for the longest time. -/
theorem never_lapsing_is_listed (c : Crime) (h : c.limitation = none) : kindOf c = .listed := by
  rcases (never_lapse c).mp h with rfl | rfl <;> rfl

/-! ## Custody before judgment: conditions -/

/-- Grounds of art. 274. The danger must be concrete and present, which the court finds. -/
structure Grounds where
  evidence : Bool               -- letter a
  flight : Bool                 -- letter b
  seriousViolence : Bool        -- letter c, crimes with arms, violence, organised crime
  sameKind : Bool               -- letter c, crimes of the same kind

/-- Facts for a request of custody in prison, for an accused outside the presumptions of art. 275 (3, 3.1), the
    exceptions listed in paragraph 2-bis, the protection of sick, old and pregnant persons (4 and following)
    and the cases of art. 280 (3, 3-bis). `penalty` follows art. 278. -/
structure CustodyRequest where
  penalty : CrimePenalty
  strongEvidence : Bool         -- gravi indizi di colpevolezza
  justifiedOrExtinct : Bool     -- art. 273, paragraph 2
  grounds : Grounds
  expectedDays : Nat            -- custodial penalty that the court expects
  suspensionExpected : Bool     -- conditional suspension
  otherMeasuresAdequate : Bool

/-- [DPR:1988:447 art. 280] «possono essere applicate solo quando si procede per delitti per i quali la legge
    stabilisce la pena dell'ergastolo o della reclusione superiore nel massimo a tre anni.» -/
def anyCoerciveMeasure (p : CrimePenalty) : Bool := maxAtLeast p (years 3 + 1)

/-- [DPR:1988:447 art. 280] «La custodia cautelare in carcere puo' essere disposta solo per delitti, consumati o
    tentati, per i quali sia prevista la pena della reclusione non inferiore nel massimo a cinque anni».
    Not modelled: illegal financing of parties, breach of an earlier measure, paragraph 3-bis. -/
def prisonThreshold (p : CrimePenalty) : Bool := maxAtLeast p (years 5)

/-- [DPR:1988:447 art. 274] «sempre che il giudice ritenga che possa essere irrogata una pena superiore a due
    anni di reclusione» for flight; «di delitti per i quali e' prevista la pena della reclusione non
    inferiore nel massimo a cinque anni» for new crimes of the same kind, in the case of prison. -/
def CustodyRequest.groundPresent (q : CustodyRequest) : Bool :=
  q.grounds.evidence || (q.grounds.flight && decide (years 2 < q.expectedDays)) ||
    q.grounds.seriousViolence || (q.grounds.sameKind && maxAtLeast q.penalty (years 5))

/-- [DPR:1988:447 art. 273] «Nessuno puo' essere sottoposto a misure cautelari se a suo carico non sussistono
    gravi indizi di colpevolezza.»
    [DPR:1988:447 art. 275] «Non puo' essere applicata la misura della custodia cautelare in carcere o quella
    degli arresti domiciliari se il giudice ritiene che con la sentenza possa essere concessa la sospensione
    condizionale della pena.», «Non puo' applicarsi la misura della custodia cautelare in carcere se il
    giudice ritiene che, all'esito del giudizio, la pena detentiva irrogata non sara' superiore a tre anni.»
    and «La custodia cautelare in carcere puo' essere disposta soltanto quando le altre misure coercitive o
    interdittive, anche se applicate cumulativamente, risultino inadeguate.» -/
def CustodyRequest.prisonAllowed (q : CustodyRequest) : Bool :=
  q.strongEvidence && !q.justifiedOrExtinct && prisonThreshold q.penalty && q.groundPresent &&
    !q.suspensionExpected && decide (years 3 < q.expectedDays) && !q.otherMeasuresAdequate

/-- In this scope prison before judgment always looks forward to more than three years, so the condition of
    two years for the danger of flight adds nothing for prison; it matters for the other measures only. -/
theorem flight_condition_redundant_for_prison (q : CustodyRequest) (h : q.prisonAllowed = true) :
    years 2 < q.expectedDays := by
  simp only [CustodyRequest.prisonAllowed, Bool.and_eq_true, decide_eq_true_eq] at h
  have := h.1.2; simp only [years] at *; omega

/-- In this scope nobody whose penalty could be suspended for its length goes to prison before judgment, not
    even a minor, whose limit is the highest. -/
theorem suspendable_never_in_prison (q : CustodyRequest) (b : AgeBand) (h : q.expectedDays ≤ b.limit) :
    q.prisonAllowed = false := by
  have hb : b.limit ≤ years 3 := by cases b <;> decide
  have : ¬ years 3 < q.expectedDays := by omega
  simp [CustodyRequest.prisonAllowed, this]

/-- Crimes of the table for which custody in prison is not open, because the maximum is below five years; art.
    280 opens it all the same after the breach of an earlier measure (3) and for aggravated injury (3-bis). -/
theorem no_prison_before_judgment :
    all.filter (fun c => !prisonThreshold c.penalty) = [.injury, .theft, .fraud, .influencePeddling] := by
  decide

/-! ## Custody before judgment: maximum length -/

/-- Offence as art. 303 sees it: its statutory maximum (`none`: life), and whether it is one of art. 407,
    paragraph 2, letter a. -/
structure Held where
  maximum : Option Nat
  listed : Bool

def Held.upTo (h : Held) (n : Nat) : Bool :=
  match h.maximum with
  | none => false
  | some m => decide (m ≤ n)

/-- Until the trial is ordered, in months. [DPR:1988:447 art. 303] «1) tre mesi, quando si procede per un
    delitto per il quale la legge stabilisce la pena della reclusione non superiore nel massimo a sei anni;
    2) sei mesi, quando si procede per un delitto per il quale la legge stabilisce la pena della reclusione
    superiore nel massimo a sei anni, salvo quanto previsto dal numero 3); 3) un anno, quando si procede per
    un delitto per il quale la legge stabilisce la pena dell'ergastolo o la pena della reclusione non
    inferiore nel massimo a venti anni ovvero per uno dei delitti indicati nell'articolo 407, comma 2,
    lettera a), sempre che per lo stesso la legge preveda la pena della reclusione superiore nel massimo a
    sei anni». -/
def Held.phaseInvestigation (h : Held) : Nat :=
  if h.upTo (years 6) then 3
  else if h.listed || !h.upTo (years 20 - 1) then 12 else 6

/-- Until the first judgment, in an ordinary trial. [DPR:1988:447 art. 303] «2) un anno, quando si procede per
    un delitto per il quale la legge stabilisce la pena della reclusione non superiore nel massimo a venti
    anni», «sono aumentati fino a sei mesi» for the listed crimes; the increase is charged to the phase
    before, if it was not used up, or to the last one. Here it is taken in full. -/
def Held.phaseTrial (h : Held) : Nat :=
  (if h.upTo (years 6) then 6 else if h.upTo (years 20) then 12 else 18) + (if h.listed then 6 else 0)

/-- From the first judgment to that on appeal, by the sentence passed (`none`: life). [DPR:1988:447 art. 303]
    «1) nove mesi, se vi e' stata condanna alla pena della reclusione non superiore a tre anni; 2) un anno, se
    vi e' stata condanna alla pena della reclusione non superiore a dieci anni; 3) un anno e sei mesi, se vi
    e' stata condanna alla pena dell'ergastolo o della reclusione superiore a dieci anni». -/
def phaseAppeal : Option Nat → Nat
  | none => 18
  | some s => if s ≤ years 3 then 9 else if s ≤ years 10 then 12 else 18

/-- From the judgment on appeal to the end, by the sentence passed on appeal; `none`: no term of its own, only
    the total. [DPR:1988:447 art. 303] «gli stessi termini previsti dalla lettera c)», «Tuttavia, se vi e' stata
    condanna in primo grado, ovvero se la impugnazione e' stata proposta esclusivamente dal pubblico
    ministero, si applica soltanto la disposizione del comma 4.» -/
def phaseCassation (convictedFirst onlyProsecutorAppealed : Bool) (s : Option Nat) : Option Nat :=
  if convictedFirst || onlyProsecutorAppealed then none else some (phaseAppeal s)

/-- In all. [DPR:1988:447 art. 303] «La durata complessiva della custodia cautelare, considerate anche le
    proroghe previste dall'articolo 305, non puo' superare i seguenti termini: a) due anni», «b) quattro
    anni», «c) sei anni, quando si procede per un delitto per il quale la legge stabilisce la pena
    dell'ergastolo o della reclusione superiore nel massimo a venti anni.» In months. -/
def Held.overall (h : Held) : Nat :=
  if h.upTo (years 6) then 24 else if h.upTo (years 20) then 48 else 72

/-- FINDING: a maximum of exactly twenty years (drug trafficking) is on different sides of
    the line in the same article: "not less than twenty" puts it with life for the investigations (12
    months instead of 6), "not more than twenty" with the middle band for the trial and in all. -/
theorem twenty_years_on_both_sides :
    let h : Held := ⟨some (years 20), false⟩
    let below : Held := ⟨some (years 20 - 1), false⟩
    let life : Held := ⟨none, false⟩
    h.phaseInvestigation = life.phaseInvestigation ∧ h.phaseInvestigation ≠ below.phaseInvestigation ∧
    h.phaseTrial = below.phaseTrial ∧ h.phaseTrial ≠ life.phaseTrial ∧
    h.overall = below.overall ∧ h.overall ≠ life.overall := by decide

/-- For crimes of up to six years outside the list the phases up to the judgment on appeal, taken in full, stay
    three months or more below the total of two years; whoever was convicted at first instance has no other
    limit after that than this total. -/
theorem lesser_crimes_total_only_for_cassation (h : Held) (s : Nat) (only : Bool) (s2 : Option Nat)
    (k : h.upTo (years 6) = true) (l : h.listed = false) (hs : s ≤ years 6) :
    h.phaseInvestigation + h.phaseTrial + phaseAppeal (some s) + 3 ≤ h.overall ∧
    phaseCassation true only s2 = none := by
  have a : phaseAppeal (some s) ≤ 12 := by
    have hs' : s ≤ 360 * 10 := by simp only [years] at hs; omega
    by_cases h3 : s ≤ 360 * 3 <;> simp [phaseAppeal, years, h3, hs']
  refine ⟨?_, rfl⟩
  simp only [Held.overall, Held.phaseInvestigation, Held.phaseTrial, k, l, ite_true, Bool.false_eq_true,
    ite_false]
  omega

/-- With suspensions, in days. [DPR:1988:447 art. 304] «La durata della custodia cautelare non puo' comunque
    superare il doppio dei termini previsti dall'articolo 303, commi 1, 2 e 3 senza tenere conto
    dell'ulteriore termine previsto dall'articolo 303, comma 1, lettera b), numero 3-bis) e i termini
    aumentati della meta' previsti dall'articolo 303, comma 4, ovvero, se piu' favorevole, i due terzi del
    massimo della pena temporanea prevista per il reato contestato o ritenuto in sentenza. A tal fine la
    pena dell'ergastolo e' equiparata alla pena massima temporanea.»

    Only the total is computed, so the limit is the total of art. 303 raised by half; the double belongs to
    the limits of the single phases. Reading adopted: the greatest temporary penalty is the 24 years of
    art. 23; with 30 the result is the same, see `life_reading_irrelevant`. -/
def absoluteLimit (h : Held) : Nat :=
  Nat.min (months h.overall * 3 / 2) (2 * h.maximum.getD (years 24) / 3)

/-- Nobody is held before final judgment for more than nine years, nor for more than two thirds of the
    statutory maximum. -/
theorem absolute_limit_bounds (h : Held) :
    absoluteLimit h ≤ years 9 ∧ 3 * absoluteLimit h ≤ 2 * h.maximum.getD (years 24) := by
  have h1 : h.overall ≤ 72 := by unfold Held.overall; (repeat' split) <;> omega
  have a : absoluteLimit h ≤ months h.overall * 3 / 2 := Nat.min_le_left _ _
  have b : absoluteLimit h ≤ 2 * h.maximum.getD (years 24) / 3 := Nat.min_le_right _ _
  simp only [months, years] at *; omega

theorem life_reading_irrelevant (listed : Bool) :
    absoluteLimit ⟨none, listed⟩ = years 9 ∧
    absoluteLimit ⟨none, listed⟩ = Nat.min (years 9) (2 * years 30 / 3) := by
  cases listed <;> decide

/-- The limit of two thirds is the lower one exactly for maxima below 4 years and 6 months, and again for
    maxima between 6 and 9 years. -/
theorem two_thirds_binds_iff (m : Nat) (l : Bool) :
    2 * m / 3 < months (Held.overall ⟨some m, l⟩) * 3 / 2 ↔
      m < years 4 + months 6 ∨ (years 6 < m ∧ m < years 9) := by
  simp only [Held.overall, Held.upTo, months, years]
  by_cases h1 : m ≤ 360 * 6 <;> by_cases h2 : m ≤ 360 * 20 <;> simp [h1, h2] <;> omega

/-! ## Plea agreement and abbreviated trial -/

/-- [DPR:1988:447 art. 444] «di una pena detentiva quando questa, tenuto conto delle circostanze e diminuita
    fino a un terzo, non supera cinque anni soli o congiunti a pena pecuniaria», and «qualora la pena superi
    due anni soli o congiunti a pena pecuniaria» the crimes of paragraph 1-bis are excluded (`excluded`:
    organised crime, sexual crimes, reiterated recidivists and others). `before` is the penalty before the
    reduction, `agreed` the one applied. -/
def pleaAllowed (excluded : Bool) (before agreed : Nat) : Prop :=
  ordinaryReduction before agreed ∧ agreed ≤ (if excluded then years 2 else years 5)

/-- A plea is within reach up to a penalty of seven years and six months, three years for the excluded
    crimes. -/
theorem plea_reach (e : Bool) (before : Nat) :
    (∃ q, pleaAllowed e before q) ↔ before ≤ (if e then years 3 else years 7 + months 6) := by
  unfold pleaAllowed ordinaryReduction
  cases e <;> simp only [years, months, Bool.false_eq_true, ite_false, ite_true] <;>
    exact ⟨fun ⟨q, h⟩ => by omega, fun h => ⟨(2 * before + 2) / 3, by omega⟩⟩

/-- [DPR:1988:447 art. 438] «Non e' ammesso il giudizio abbreviato per i delitti puniti con la pena
    dell'ergastolo.»
    [DPR:1988:447 art. 442] «e' diminuita della meta' se si procede per una contravvenzione e di un terzo se si
    procede per un delitto» and «Quando ne' l'imputato, ne' il suo difensore hanno proposto impugnazione
    contro la sentenza di condanna, la pena inflitta e' ulteriormente ridotta di un sesto». Fractions of a
    day are dropped (art. 134 c.p.). `none`: not admitted. -/
def abbreviated (life : Bool) (c : OffenceClass) (noAppeal : Bool) (penalty : Nat) : Option Nat :=
  if life then none
  else
    let q := match c with
      | .crime => 2 * penalty / 3
      | .contravention => penalty / 2
    some (if noAppeal then 5 * q / 6 else q)

/-- Who takes the abbreviated trial and does not appeal gets 5/9 of the penalty, less than the best plea
    agreement can give (2/3). -/
theorem no_appeal_beats_plea (penalty agreed q : Nat) (hp : 0 < penalty)
    (h : ordinaryReduction penalty agreed) (k : abbreviated false .crime true penalty = some q) :
    q < agreed ∧ 9 * q ≤ 5 * penalty := by
  simp only [abbreviated, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq,
    ordinaryReduction] at *
  omega

/-- Three years before the reduction are two after it, which an adult can have suspended; without an appeal
    three years, seven months and six days suffice. The Constitutional Court (208/2024) lets the court of
    execution grant the suspension at that point. -/
theorem reach_of_suspension :
    abbreviated false .crime false (years 3) = some (AgeBand.limit .adult) ∧
    abbreviated false .crime true (years 3 + months 7 + 6) = some (AgeBand.limit .adult) ∧
    abbreviated false .crime false (years 3 + 2) = some (AgeBand.limit .adult + 1) := by decide

/-- *Ergastolo* closes the abbreviated trial. Who asked for it in vain has the reduction after all if the court
    finds that the fact proved is not such a crime (438, paragraph 6-ter): then `life` is false. -/
theorem life_has_no_abbreviated_trial (c : OffenceClass) (n : Bool) (p : Nat) :
    abbreviated true c n p = none := rfl

/-! ## Reasons and appeals -/

/-- When the reasons of the judgment are deposited, art. 544. -/
inductive Reasons where
  | atOnce                       -- paragraph 1, read out with the judgment
  | ordinary                     -- paragraph 2
  | complex (days : Nat)         -- paragraph 3, term set by the court
  deriving DecidableEq, Repr

/-- [DPR:1988:447 art. 544] «vi si provvede non oltre il quindicesimo giorno da quello della pronuncia» and «un
    termine piu' lungo, non eccedente comunque il novantesimo giorno da quello della pronuncia». Not
    modelled: the doubled term of paragraph 3-bis. -/
def Reasons.dueDays : Reasons → Nat
  | .atOnce => 0
  | .ordinary => 15
  | .complex d => Nat.min d 90

/-- [DPR:1988:447 art. 585] «a) di quindici giorni, per i provvedimenti emessi in seguito a procedimento in
    camera di consiglio e nel caso previsto dall'articolo 544 comma 1; b) di trenta giorni, nel caso previsto
    dall'articolo 544 comma 2; c) di quarantacinque giorni, nel caso previsto dall'articolo 544 comma 3» and
    «sono aumentati di quindici giorni per l'impugnazione del difensore dell'imputato giudicato in
    assenza.» `absent`: the appeal is that of the counsel of an accused judged in absence. -/
def Reasons.appealDays (r : Reasons) (absent : Bool) : Nat :=
  (match r with
    | .atOnce => 15
    | .ordinary => 30
    | .complex _ => 45) + (if absent then 15 else 0)

/-- Last day to appeal if the reasons are deposited in time. [DPR:1988:447 art. 585] «dalla scadenza del
    termine stabilito dalla legge o determinato dal giudice per il deposito della sentenza».
    [DPR:1988:447 art. 172] «Il termine stabilito a giorni, il quale scade in giorno festivo, e' prorogato di
    diritto al giorno successivo non festivo.»

    `reasonsLikeOtherTerms`: whether the days for depositing the reasons, which bind the judge, are themselves
    moved past a holiday and suspended in August, like the terms of the parties. The two rules speak of
    procedural terms in general and do not say; the caller must choose.

    `suspended`: whether August is left out. [L:1969:742 art. 2] «In materia penale la sospensione dei termini
    procedurali, compresi quelli stabiliti per la fase delle indagini preliminari, non opera nei procedimenti
    relativi ad imputati in stato di custodia cautelare, qualora essi o i loro difensori rinunzino alla
    sospensione dei termini.» Nor does it in cases declared urgent. If the days for the
    reasons end in August, a suspended term for the appeal runs from its end. -/
def lastDayToAppeal (reasonsLikeOtherTerms suspended : Bool) (judgment : Date) (r : Reasons) (absent : Bool) :
    Date :=
  let plain := judgment.addDays (Int.ofNat r.dueDays)
  let due := if r.dueDays = 0 || !reasonsLikeOtherTerms then plain
    else nextWorkingDay (if suspended then Public.suspendedLastDay judgment (.days r.dueDays) else plain)
  let term : Span := .days (r.appealDays absent)
  nextWorkingDay (if suspended then Public.suspendedLastDay due term else term.lastDay due)

/-- Between 15 and 150 days pass from the judgment to the end of the term. -/
theorem appeal_window (r : Reasons) (absent : Bool) :
    15 ≤ r.dueDays + r.appealDays absent ∧ r.dueDays + r.appealDays absent ≤ 150 := by
  have h : ∀ d, Nat.min d 90 ≤ 90 := fun d => Nat.min_le_right _ _
  cases r <;> cases absent <;> simp only [Reasons.dueDays, Reasons.appealDays] <;>
    first | decide | (rename_i d; have := h d; simp; omega)

/-- An example that ties the modules together: judgment on 3 March 2026 in a complex case with 90 days for the
    reasons, act of 2021 not punished with life. Appeal by 16 July 2026; the appeal must be decided by 30
    August 2028, or the prosecution can no longer be pursued. For a judgment of a month later August comes
    in between: 16 September, or 17 August if the suspension is waived. All this with the days for
    the reasons counted plainly. -/
theorem appeal_calendar_example :
    lastDayToAppeal false true ⟨2026, 3, 3⟩ (.complex 90) false = ⟨2026, 7, 16⟩ ∧
    lastDayToAppeal false true ⟨2026, 4, 3⟩ (.complex 90) false = ⟨2026, 9, 16⟩ ∧
    lastDayToAppeal false false ⟨2026, 4, 3⟩ (.complex 90) false = ⟨2026, 8, 17⟩ ∧
    appealDeadline .since2020 false .ordinary .appeal ⟨2026, 7, 16⟩
      ((⟨2026, 3, 3⟩ : Date).addDays 90) 0 = some ⟨2028, 8, 30⟩ := by decide

end ItalianLaw.Criminal.Procedure
