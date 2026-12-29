import ItalianLaw.Criminal.Extinction
import ItalianLaw.Criminal.Liability

/-!
# A table of offences: statutory penalties and the limitation that follows from them

The ranges are read from the text in force. For three articles (625, 628, 646) the consolidated text still
prints an old penalty and only its notes give the later amendments; the table uses the amended penalty.
FINDING: whoever reads the body of art. 628 finds three to ten years for robbery, while the law is five to
ten; for art. 625 one to six, while the law is two to six; for art. 646 up to three, while it is up to five.
Fines are left out, since they do not count for limitation when custody is provided. Each entry is one form
of its offence, with the limitation as if no circumstance beyond that form were present.

    LEFT OUT RD:1930:1398 157: which circumstances count and what is doubled is modelled in Criminal/Extinction.lean
    LEFT OUT RD:1930:1398 161: the exception for organised crime is modelled in Criminal/Extinction.lean
    LEFT OUT RD:1930:1398 416: armed association, association for trafficking or abuse, confiscation
    LEFT OUT RD:1930:1398 449: penalty doubled for disasters of trains, ships and aircraft
    LEFT OUT RD:1930:1398 578, 579: participants, aggravating circumstances barred, cases treated as murder
    LEFT OUT RD:1930:1398 582, 624: complaint of the victim
    LEFT OUT RD:1930:1398 589-bis: the other forms, and a death not caused by the driver alone
    LEFT OUT RD:1930:1398 605: complaint of the victim, victims under age and aggravated forms
    LEFT OUT RD:1930:1398 612-bis, 319-quater: only if the fact is not a graver offence; aggravated forms
    LEFT OUT RD:1930:1398 640: complaint of the victim
    LEFT OUT L:2017:103 1: only the paragraphs on robbery are used
-/

namespace ItalianLaw.Criminal.Offences

open ItalianLaw.Criminal.Punishment ItalianLaw.Criminal.Extinction ItalianLaw.Criminal.Liability

inductive Crime where
  -- life and person
  | murder | murderOfFormerPartner | murderAggravated | femicide | infanticide | consentingVictim
  | aidingSuicide | manslaughterBeyondIntention
  | negligentHomicide | negligentHomicideAtWork | negligentHomicideUnlicensed
  | roadHomicide | roadHomicideDrunk
  | injury | seriousInjury | verySeriousInjury | facialDisfigurement
  | domesticAbuse | sexualViolence | stalking | falseImprisonment | kidnappingForRansom
  -- public safety and order
  | arson | negligentArson | association | associationLeader | mafia | mafiaLeader | mafiaArmed
  | mafiaArmedLeader
  -- property
  | theft | theftAggravated | theftTwoAggravations | homeTheft
  | robbery | robberyAggravated | robberyTwoAggravations | robberyByGroup
  | extortion | extortionAggravated
  | fraud | fraudOnState | fraudOnVulnerable | fraudForPublicFunds
  | misappropriation | receiving | laundering
  -- public administration
  | embezzlement | extortionByOfficial | corruptionForOffice | corruptionForBreach
  | corruptionInCourt | corruptionInCourtUnjustSentence | corruptionInCourtHeavySentence
  | undueInducement | offerForOffice | offerForBreach | influencePeddling
  deriving DecidableEq, Repr

def all : List Crime :=
  [.murder, .murderOfFormerPartner, .murderAggravated, .femicide, .infanticide, .consentingVictim,
   .aidingSuicide, .manslaughterBeyondIntention, .negligentHomicide, .negligentHomicideAtWork,
   .negligentHomicideUnlicensed, .roadHomicide, .roadHomicideDrunk, .injury, .seriousInjury,
   .verySeriousInjury, .facialDisfigurement, .domesticAbuse, .sexualViolence, .stalking,
   .falseImprisonment, .kidnappingForRansom, .arson, .negligentArson, .association, .associationLeader,
   .mafia, .mafiaLeader, .mafiaArmed, .mafiaArmedLeader, .theft, .theftAggravated,
   .theftTwoAggravations, .homeTheft, .robbery, .robberyAggravated, .robberyTwoAggravations,
   .robberyByGroup, .extortion, .extortionAggravated, .fraud, .fraudOnState, .fraudOnVulnerable,
   .fraudForPublicFunds, .misappropriation, .receiving, .laundering, .embezzlement,
   .extortionByOfficial, .corruptionForOffice, .corruptionForBreach, .corruptionInCourt,
   .corruptionInCourtUnjustSentence, .corruptionInCourtHeavySentence, .undueInducement,
   .offerForOffice, .offerForBreach, .influencePeddling]

theorem all_complete (c : Crime) : c ∈ all := by cases c <;> decide

private def ys (a b : Nat) : CrimePenalty := .imprisonment ⟨years a, years b⟩
private def ms (a b : Nat) : CrimePenalty := .imprisonment ⟨months a, months b⟩

/-- Statutory penalty.

    Person: [RD:1930:1398 art. 575] «e' punito con la reclusione non inferiore ad anni ventuno».
    [RD:1930:1398 art. 576] «Si applica la pena dell'ergastolo se il fatto preveduto dall'articolo precedente
    e' commesso». [RD:1930:1398 art. 577] «La pena e' della reclusione da ventiquattro a trenta anni, se il
    fatto e' commesso contro il coniuge divorziato». [RD:1930:1398 art. 577-bis] «e' punito con la pena
    dell'ergastolo». [RD:1930:1398 art. 578] «con la reclusione da quattro a dodici anni».
    [RD:1930:1398 art. 579] «con la reclusione da sei a quindici anni». [RD:1930:1398 art. 580] «se il suicidio
    avviene, con la reclusione da cinque a dodici anni» (not punishable in the cases of judgment 242/2019,
    not modelled). [RD:1930:1398 art. 584] «con la reclusione da dieci a
    diciotto anni». [RD:1930:1398 art. 589] «con la reclusione da sei mesi a cinque anni», «la pena e' della
    reclusione da due a sette anni», «la pena e' della reclusione da tre a dieci anni».
    [RD:1930:1398 art. 589-bis] «con la reclusione da due a sette anni», «con la reclusione da otto a dodici
    anni». [RD:1930:1398 art. 582] «con la reclusione da sei mesi a tre anni». [RD:1930:1398 art. 583] «si
    applica la reclusione da tre a sette anni», «si applica la reclusione da sei a dodici anni».
    [RD:1930:1398 art. 583-quinquies] «con la reclusione da otto a quattordici anni».
    [RD:1930:1398 art. 572] «con la reclusione da tre a sette anni». [RD:1930:1398 art. 609-bis] «con la
    reclusione da sei a dodici anni». [RD:1930:1398 art. 612-bis] «con la reclusione da un anno a sei anni e
    sei mesi». [RD:1930:1398 art. 605] «con la reclusione da sei mesi a otto anni».
    [RD:1930:1398 art. 630] «con la reclusione da venticinque a trenta anni».

    Order: [RD:1930:1398 art. 423] «con la reclusione da tre a sette anni». [RD:1930:1398 art. 449] «con la
    reclusione da uno a cinque anni». [RD:1930:1398 art. 416] «con la reclusione da tre a sette anni», «la
    pena e' della reclusione da uno a cinque anni». [RD:1930:1398 art. 416-bis] «con la reclusione da dieci a
    quindici anni», «con la reclusione da dodici a diciotto anni», «la pena della reclusione da dodici a
    venti anni nei casi previsti dal primo comma e da quindici a ventisei anni nei casi previsti dal
    secondo comma».

    Property: [RD:1930:1398 art. 624] «con la reclusione da sei mesi a tre anni». [RD:1930:1398 art. 625] «della
    reclusione da due a sei anni», «la pena e' della reclusione da tre a dieci anni».
    [RD:1930:1398 art. 624-bis] «con la reclusione da quattro a sette anni». [L:2017:103 art. 1] «con la
    reclusione da quattro a dieci anni e con la multa da euro 927 a euro 2.500» for robbery, where
    [L:2019:36 art. 6] «al primo comma, la parola» for four was replaced by the one for five.
    [RD:1930:1398 art. 628] «La pena e' della reclusione da sei a venti anni», «la pena e' della reclusione da
    sette a venti anni». [RD:1930:1398 art. 628-bis] «La pena e' della reclusione da dieci a venticinque
    anni». [RD:1930:1398 art. 629] «con la reclusione da cinque a dieci anni», «La pena e' della reclusione da
    sette a venti anni». [RD:1930:1398 art. 640] «con la reclusione da sei mesi a tre anni», «La pena e' della
    reclusione da uno a cinque anni», «la pena e' della reclusione da due a sei anni».
    [RD:1930:1398 art. 640-bis] «La pena e' della reclusione da due a sette anni». [RD:1930:1398 art. 646] «con
    la reclusione da due a cinque anni e con la multa da euro 1.000 a euro 3.000», without the minimum of
    two years since judgment 46/2024, so that the fifteen days of art. 23 apply. [RD:1930:1398 art. 648] «con
    la reclusione da due ad otto anni». [RD:1930:1398 art. 648-bis] «con la reclusione da quattro a dodici
    anni».

    Administration: [RD:1930:1398 art. 314] «con la reclusione da quattro anni a dieci anni e sei mesi».
    [RD:1930:1398 art. 317] «con la reclusione da sei a dodici anni». [RD:1930:1398 art. 318] «con la reclusione
    da tre a otto anni». [RD:1930:1398 art. 319] «con la reclusione da sei a dieci anni».
    [RD:1930:1398 art. 319-ter] «la pena della reclusione da sei a dodici anni», «la pena e' della reclusione
    da sei a quattordici anni», «la pena e' della reclusione da otto a venti anni».
    [RD:1930:1398 art. 319-quater] «con la reclusione da sei anni a dieci anni e sei mesi».
    [RD:1930:1398 art. 322] «alla pena stabilita nel primo comma dell'articolo 318, ridotta di un terzo», «alla
    pena stabilita nell'articolo 319, ridotta di un terzo». [RD:1930:1398 art. 346-bis] «con la pena della
    reclusione da un anno e sei mesi a quattro anni e sei mesi». -/
def Crime.penalty : Crime → CrimePenalty
  | .murder => .imprisonment (atLeast (years 21))
  | .murderOfFormerPartner => ys 24 30
  | .murderAggravated | .femicide => .life
  | .infanticide => ys 4 12
  | .consentingVictim => ys 6 15
  | .aidingSuicide => ys 5 12
  | .manslaughterBeyondIntention => ys 10 18
  | .negligentHomicide => ms 6 60
  | .negligentHomicideAtWork => ys 2 7
  | .negligentHomicideUnlicensed => ys 3 10
  | .roadHomicide => ys 2 7
  | .roadHomicideDrunk => ys 8 12
  | .injury => ms 6 36
  | .seriousInjury => ys 3 7
  | .verySeriousInjury => ys 6 12
  | .facialDisfigurement => ys 8 14
  | .domesticAbuse => ys 3 7
  | .sexualViolence => ys 6 12
  | .stalking => ms 12 78
  | .falseImprisonment => ms 6 96
  | .kidnappingForRansom => ys 25 30
  | .arson => ys 3 7
  | .negligentArson => ys 1 5
  | .association => ys 1 5
  | .associationLeader => ys 3 7
  | .mafia => ys 10 15
  | .mafiaLeader => ys 12 18
  | .mafiaArmed => ys 12 20
  | .mafiaArmedLeader => ys 15 26
  | .theft => ms 6 36
  | .theftAggravated => ys 2 6
  | .theftTwoAggravations => ys 3 10
  | .homeTheft => ys 4 7
  | .robbery => ys 5 10
  | .robberyAggravated => ys 6 20
  | .robberyTwoAggravations => ys 7 20
  | .robberyByGroup => ys 10 25
  | .extortion => ys 5 10
  | .extortionAggravated => ys 7 20
  | .fraud => ms 6 36
  | .fraudOnState => ys 1 5
  | .fraudOnVulnerable => ys 2 6
  | .fraudForPublicFunds => ys 2 7
  | .misappropriation => .imprisonment ⟨days 15, years 5⟩
  | .receiving => ys 2 8
  | .laundering => ys 4 12
  | .embezzlement => ms 48 126
  | .extortionByOfficial => ys 6 12
  | .corruptionForOffice => ys 3 8
  | .corruptionForBreach => ys 6 10
  | .corruptionInCourt => ys 6 12
  | .corruptionInCourtUnjustSentence => ys 6 14
  | .corruptionInCourtHeavySentence => ys 8 20
  | .undueInducement => ms 72 126
  | .offerForOffice => ms 24 64
  | .offerForBreach => ms 48 80
  | .influencePeddling => ms 18 54

/-- [RD:1930:1398 art. 157] «per i reati di cui agli articoli 375, terzo comma, 449, 589, secondo e terzo comma,
    e 589-bis, nonche' per i reati di cui all'articolo 51, commi 3-bis e 3-quater, del codice di procedura
    penale» and «per il reato di cui all'articolo 572 e per i reati di cui alla sezione I del capo III del
    titolo XII del libro II e di cui agli articoli 609-bis»; art. 449 not for arson: «nella parte in cui
    prevede che i termini di cui ai precedenti commi del medesimo articolo sono raddoppiati per il reato di
    incendio colposo» it is void. [DPR:1988:447 art. 51] «416-bis , 416-ter, 452-quaterdecies e 630 del codice
    penale». Sexual violence in the minor form (art. 609-bis, third paragraph) is not doubled. -/
def Crime.category : Crime → Category
  | .negligentHomicideAtWork | .negligentHomicideUnlicensed | .roadHomicide | .roadHomicideDrunk
  | .domesticAbuse | .sexualViolence => .doubled
  | .kidnappingForRansom | .mafia | .mafiaLeader | .mafiaArmed | .mafiaArmedLeader => .organised
  | _ => .ordinary

/-- The list in art. 161, second paragraph: ceiling of one half instead of one quarter. [RD:1930:1398 art. 161]
    «per i reati di cui agli articoli 318, 319, 319-ter, 319-quater, 320, 321, 322-bis, limitatamente ai
    delitti richiamati dal presente comma, e 640-bis». -/
def Crime.longerCeiling : Crime → Bool
  | .corruptionForOffice | .corruptionForBreach | .corruptionInCourt
  | .corruptionInCourtUnjustSentence | .corruptionInCourtHeavySentence | .undueInducement
  | .fraudForPublicFunds => true
  | _ => false

def toStatutory : CrimePenalty → StatutoryPenalty
  | .life => .life
  | .imprisonment r => .custody .crime r

/-- Limitation of the completed crime. -/
def Crime.limitation (c : Crime) : Option Nat := term (toStatutory c.penalty) c.category

/-- Limitation of the attempt. [RD:1930:1398 art. 157] «si ha riguardo alla pena stabilita dalla legge per il
    reato consumato o tentato». Reading adopted: the category of the completed crime carries over.
    Without meaning for negligent crimes, since art. 56 asks for acts directed to commit a crime. -/
def Crime.attemptLimitation (c : Crime) : Option Nat :=
  term (.custody .crime (attemptRange c.penalty)) c.category

/-- With interruptions, for a person without a record and an act after 3 August 2017. -/
def Crime.longestLimitation (c : Crime) : Option Nat :=
  c.limitation.bind (ceiling c.category c.longerCeiling .ordinary)

/-! ## What the table shows -/

def Crime.range? (c : Crime) : Option Range :=
  match c.penalty with
  | .life => none
  | .imprisonment r => some r

/-- Every range is well formed and starts at or above the fifteen days of art. 23. -/
theorem ranges_sound (c : Crime) (r : Range) (h : c.range? = some r) :
    r.Valid ∧ days 15 ≤ r.min := by
  cases c <;> simp only [Crime.range?, Crime.penalty, ys, ms, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> decide

/-- Four entries go beyond the twenty-four years of art. 23, each by the express words of its article. -/
theorem beyond_general_maximum :
    all.filter (fun c => match c.range? with
      | some r => decide (years 24 < r.max)
      | none => false) =
    [.murderOfFormerPartner, .kidnappingForRansom, .mafiaArmedLeader, .robberyByGroup] := by decide

/-- In this table only aggravated murder and *femminicidio* never lapse. -/
theorem never_lapse (c : Crime) :
    c.limitation = none ↔ c = .murderAggravated ∨ c = .femicide := by
  cases c <;> decide

/-- Mafia association and kidnapping for ransom have a term, but no last day once it is interrupted. -/
theorem no_ceiling (c : Crime) :
    c.longestLimitation = none ↔ c.limitation = none ∨ c.category = .organised := by
  cases c <;> decide

/-- An attempt always lapses, even the attempt at a crime punished with life. -/
theorem attempts_lapse (c : Crime) : c.attemptLimitation ≠ none := by
  cases c <;> decide

theorem attempt_never_outlasts_crime (c : Crime) (t a : Nat) (h : c.limitation = some t)
    (k : c.attemptLimitation = some a) : a ≤ t := by
  have all : (match c.limitation, c.attemptLimitation with
      | some t, some a => decide (a ≤ t)
      | _, _ => true) = true := by cases c <;> decide
  rw [h, k] at all
  exact of_decide_eq_true all

/-- The crimes on the floor of six years, seven and a half with interruptions: ordinary theft (up to three
    years) lapses together with aggravated theft (up to six). -/
theorem crimes_on_the_floor :
    all.filter (fun c => c.limitation == some (years 6)) =
      [.negligentHomicide, .injury, .negligentArson, .association, .theft, .theftAggravated, .fraud,
       .fraudOnState, .fraudOnVulnerable, .misappropriation, .offerForOffice, .influencePeddling] ∧
    Crime.theft.longestLimitation = some (years 7 + months 6) := by decide

/-- FINDING: doubling overturns the order of gravity. Killing on the road while drunk, by negligence,
    lapses after 24 years, exactly like intentional murder, and long after attempted murder (16). A death
    caused by negligence in the unlicensed exercise of a profession lapses after 20 years, a death that
    follows an intentional assault after 18. -/
theorem doubling_overturns_gravity :
    Crime.roadHomicideDrunk.limitation = some (years 24) ∧
    Crime.murder.limitation = some (years 24) ∧
    Crime.murder.attemptLimitation = some (years 16) ∧
    Crime.negligentHomicideUnlicensed.limitation = some (years 20) ∧
    Crime.manslaughterBeyondIntention.limitation = some (years 18) := by decide

/-- The Constitutional Court removed one such case (143/2014): doubled, negligent arson would lapse after
    12 years and intentional arson after 7. The pairs of `doubling_overturns_gravity` have the same form. -/
theorem negligent_arson_if_doubled :
    term (toStatutory Crime.negligentArson.penalty) .doubled = some (years 12) ∧
    Crime.arson.limitation = some (years 7) ∧ Crime.negligentArson.limitation = some (years 6) := by
  decide

/-- FINDING: the list of art. 161 leaves out *concussione* (art. 317) and *peculato* (art. 314). Undue
    inducement, the lesser form of the same abuse, can stay open for 15 years and 9 months, the graver
    *concussione* for 15 years only. -/
theorem lesser_abuse_outlasts_graver :
    Crime.undueInducement.longestLimitation = some (years 15 + months 9) ∧
    Crime.extortionByOfficial.longestLimitation = some (years 15) ∧
    Crime.undueInducement.limitation = some (years 10 + months 6) ∧
    Crime.extortionByOfficial.limitation = some (years 12) := by decide

/-- FINDING: permanent disfigurement of the face (8 to 14 years) starts above the loss of a limb or of a
    sense (6 to 12) and above attempted murder (7 to 16). Judgment 83/2025 softened it only for facts of
    minor gravity. -/
theorem disfigurement_minimum_above_attempted_murder :
    Crime.facialDisfigurement.range? = some ⟨years 8, years 14⟩ ∧
    Crime.verySeriousInjury.range? = some ⟨years 6, years 12⟩ ∧
    (attemptRange Crime.murder.penalty).min = years 7 := by decide

/-- For a reiterated recidivist of the graver form (two thirds), with no other circumstance of special effect,
    theft goes from 7 years and 6 months at most to 10 years, and theft in a home from 8 years and 9 months to
    19 years, 5 months and 10 days. (With a circumstance of art. 625 as well, art. 63 lets only the gravest
    count, with an increase that is left to the court; not modelled.) -/
theorem theft_by_recidivist :
    Crime.theft.longestLimitation = some (years 7 + months 6) ∧
    (term (.custody .crime (withAggravation ⟨months 6, years 3⟩ 2 3)) .ordinary).bind
      (ceiling .ordinary false .reiteratedRecidivist) = some (years 10) ∧
    Crime.homeTheft.longestLimitation = some (years 8 + months 9) ∧
    (term (.custody .crime (withAggravation ⟨years 4, years 7⟩ 2 3)) .ordinary).bind
      (ceiling .ordinary false .reiteratedRecidivist) = some (years 19 + months 5 + days 10) := by decide

end ItalianLaw.Criminal.Offences
