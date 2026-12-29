import ItalianLaw.Criminal.Procedure

/-!
# Drug offences

D.P.R. 309/1990, artt. 73 (production, traffic, possession), 74 (association), 75 (personal use, an
administrative matter), 80 (aggravating circumstances).

FINDING: the official consolidated text of art. 73 is not the law in force. Its paragraphs 1 to 4 are those
of 2006, which the Constitutional Court struck down (judgment 32/2014); the text of 1990 applies again, and
the note sends the reader to an older version of the page. [DPR:1990:309 art. 73] «una volta dichiarata
l'illegittimita' costituzionale delle disposizioni impugnate riprende applicazione l'art. 73 del d.P.R. n. 309
del 1990 nel testo anteriore alle modifiche con queste apportate». That older text is not in the source used
here.

What follows for this module: for tables I and III the minimum rests on the note on judgment 40/2019, and the
maximum of twenty years is the printed one (reading adopted: the revived text has the same, which the source
used here does not show). The penalty for tables II and IV is not printed, so it is an argument of the
theorems and not a number. Paragraph 2 (abuse of an authorization) is left out for the same reason. The
conduct is supposed to be without the authorization of art. 17.

    LEFT OUT DPR:1990:309 73: graver offence, work in the public interest (5-bis, 5-ter), confiscation (7-bis)
    LEFT OUT DPR:1990:309 74: confiscation (7-bis); also ten members or addicts among them (3), minor facts (6)
-/

namespace ItalianLaw.Criminal.Drugs

open ItalianLaw.Core ItalianLaw.Criminal.Punishment ItalianLaw.Criminal.Extinction
open ItalianLaw.Criminal.Liability ItalianLaw.Criminal.Procedure

/-! ## Crime or administrative offence -/

/-- Conduct listed in art. 73, paragraphs 1 and 1-bis, as printed (the wording of 2006). -/
inductive Conduct where
  | grow | produce | sell | give | transport
  | importIt | exportIt | buy | receive | hold
  deriving DecidableEq, Repr

/-- [DPR:1990:309 art. 75] «Chiunque, per farne uso personale, illecitamente importa, esporta, acquista, riceve
    a qualsiasi titolo o comunque detiene sostanze stupefacenti o psicotrope e' sottoposto, per un periodo da
    due mesi a un anno, se si tratta di sostanze stupefacenti o psicotrope comprese nelle tabelle I e III
    previste dall'articolo 14, e per un periodo da uno a tre mesi, se si tratta di sostanze stupefacenti o
    psicotrope comprese nelle tabelle II e IV previste dallo stesso articolo, a una o piu' delle seguenti
    sanzioni amministrative». -/
def Conduct.openToPersonalUse : Conduct → Bool
  | .importIt | .exportIt | .buy | .receive | .hold => true
  | _ => false

inductive Consequence where
  | crime
  | administrative (sanction : Range)
  deriving DecidableEq, Repr

/-- Whether the use is only personal is found by the court on the signs of art. 75, paragraph 1-bis. -/
def consequence (c : Conduct) (onlyPersonalUse tableIorIII : Bool) : Consequence :=
  if onlyPersonalUse && c.openToPersonalUse then
    .administrative (if tableIorIII then ⟨months 2, months 12⟩ else ⟨months 1, months 3⟩)
  else .crime

/-- FINDING: art. 75 does not name growing. By the text alone, someone who grows a plant for personal use
    commits a crime (if growing is in the revived text of art. 73 as it is in the printed one), and someone who
    buys or imports the same amount for the same purpose does not. -/
theorem growing_is_not_privileged (t : Bool) :
    consequence .grow true t = .crime ∧ consequence .buy true t ≠ .crime ∧
    consequence .importIt true t ≠ .crime := by cases t <;> decide

/-- Personal use is never a crime for the five kinds of conduct named, whatever the substance. -/
theorem personal_use_not_a_crime (c : Conduct) (t : Bool) (h : c.openToPersonalUse = true) :
    consequence c true t ≠ .crime := by cases c <;> cases t <;> simp_all [consequence, Conduct.openToPersonalUse]

/-! ## Penalties of art. 73 -/

/-- Traffic in substances of tables I and III. [DPR:1990:309 art. 73] «e' punito con la reclusione da sei a
    venti anni e con la multa da euro 26.000 a euro 260.000»; the minimum of six years is also what judgment
    40/2019 put into the revived text: «nella parte in cui in cui prevede la pena minima edittale della
    reclusione nella misura di otto anni anziche' di sei anni». -/
def traffic : Range := ⟨years 6, years 20⟩

/-- Facts of minor gravity, paragraph 5, whose wording does not depend on the judgment of 2014.
    [DPR:1990:309 art. 73] «e' punito con le pene della reclusione da sei mesi a cinque anni e della multa da
    euro 1.032 a euro 10.329», «Chiunque commette uno dei fatti previsti dal primo periodo e' punito con la
    pena della reclusione da diciotto mesi a cinque anni e della multa da euro 2.500 a euro 10.329, quando
    la condotta assume caratteri di non occasionalita'.» -/
def minorFact (occasional : Bool) : Range :=
  ⟨if occasional then months 6 else months 18, years 5⟩

/-- How often the person does it. -/
inductive Frequency where
  | occasional | notOccasional | continuousAndHabitual
  deriving DecidableEq, Repr

/-- The range for a fact that is minor by means, manner, quality and quantity (`minor`), else `full`.
    [DPR:1990:309 art. 73] «Il fatto non si considera di lieve entita' quando, per l'allestimento di mezzi o di
    strumenti ovvero per le modalita' dell'azione, le condotte di cui al comma 1 risultano poste in essere in
    modo continuativo e abituale.» -/
def range73 (full : Range) (minor : Bool) (f : Frequency) : Range :=
  match minor, f with
  | true, .occasional => minorFact true
  | true, .notOccasional => minorFact false
  | _, _ => full

/-- Three steps of frequency move the minimum for the same small quantity from 6 to 18 months and then, at
    one stroke, to 6 years; the maximum goes from 5 to 20. The line between "not occasional" and "continuous
    and habitual" is worth four and a half years at least. -/
theorem frequency_steps :
    (range73 traffic true .occasional).min = months 6 ∧
    (range73 traffic true .notOccasional).min = months 18 ∧
    (range73 traffic true .continuousAndHabitual).min = years 6 ∧
    years 6 - months 18 = years 4 + months 6 := by decide

/-- Between the greatest penalty for a minor fact and the smallest for an ordinary one lies a gap of a year:
    no fact of tables I and III can be given a penalty of, say, five years and a half without circumstances
    that raise or lower it. -/
theorem gap_between_minor_and_ordinary (o : Bool) (x : Nat) (h1 : years 5 < x) (h2 : x < years 6) :
    ¬ (minorFact o).contains x ∧ ¬ traffic.contains x := by
  simp only [Range.contains, minorFact, traffic, years] at *; omega

/-- [DPR:1990:309 art. 73] «Le pene previste dai commi da 1 a 6 sono diminuite dalla meta' a due terzi per chi
    si adopera per evitare che l'attivita' delittuosa sia portata a conseguenze ulteriori». -/
def withCooperation (r : Range) : Range := ⟨r.min / 3, r.max / 2⟩

theorem cooperation_range : withCooperation traffic = ⟨years 2, years 10⟩ := by decide

/-- A trafficker who cooperates can reach a sentence that is suspended; without cooperation not even the
    minimum, reduced for one ordinary mitigating circumstance and for the abbreviated trial, comes down to two
    years. -/
theorem suspension_needs_cooperation (p q : Nat) (hp : traffic.contains p) (h : ordinaryReduction p q) :
    (withCooperation traffic).min ≤ AgeBand.limit .adult ∧
    ∀ t, abbreviated false .crime false q = some t → AgeBand.limit .adult < t := by
  refine ⟨by decide, ?_⟩
  intro t ht
  simp only [traffic, Range.contains, ordinaryReduction, years, abbreviated, Bool.false_eq_true,
    ite_false, Option.some.injEq, AgeBand.limit] at *
  omega

/-! ## Aggravating circumstances of art. 80 -/

/-- [DPR:1990:309 art. 80] «Le pene previste per i delitti di cui all'articolo 73 sono aumentate da un terzo
    alla meta'», «Se il fatto riguarda quantita' ingenti di sostanze stupefacenti o psicotrope, le pene sono
    aumentate dalla meta' a due terzi; la pena e' di trenta anni di reclusione quando i fatti previsti dai
    commi 1, 2 e 3 dell'art. 73 riguardano quantita' ingenti di sostanze stupefacenti o psicotrope e ricorre
    l'aggravante di cui alla lettera e) del comma 1.» -/
inductive Aggravation where
  | none | first | largeQuantity | largeQuantityAdulterated
  deriving DecidableEq, Repr

/-- Smallest increase on the minimum, greatest on the maximum, under the thirty years of art. 64 c.p. The last
    case is for facts of paragraphs 1 to 3 of art. 73 only, not for minor facts. -/
def aggravated (r : Range) : Aggravation → Range
  | .none => r
  | .first => ⟨Nat.min (years 30) (r.min + r.min / 3), Nat.min (years 30) (r.max + r.max / 2)⟩
  | .largeQuantity => ⟨Nat.min (years 30) (r.min + r.min / 2), Nat.min (years 30) (r.max + 2 * r.max / 3)⟩
  | .largeQuantityAdulterated => ⟨years 30, years 30⟩

/-- Two of the three aggravated ranges end at thirty years: from a base maximum of twenty the first group
    already reaches it, so for the upper end "large quantity" adds nothing. -/
theorem aggravated_traffic :
    aggravated traffic .first = ⟨years 8, years 30⟩ ∧
    aggravated traffic .largeQuantity = ⟨years 9, years 30⟩ ∧
    aggravated traffic .largeQuantityAdulterated = ⟨years 30, years 30⟩ := by decide

/-- Every aggravated range stays valid and within thirty years, and none is milder than the base. -/
theorem aggravated_sound (r : Range) (a : Aggravation) (hv : r.Valid) (h : r.max ≤ years 24) :
    (aggravated r a).Valid ∧ (aggravated r a).max ≤ years 30 ∧ abstractlyMilder r (aggravated r a) := by
  cases a <;> simp only [aggravated, Range.Valid, abstractlyMilder, years, Nat.min_def] at * <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> omega

/-- FINDING: large quantity together with adulteration fixes the penalty at thirty years: one number for all
    cases, the same that art. 64 c.p. sets as the utmost for any increase, and the court cannot graduate it
    unless mitigating circumstances come in. -/
theorem thirty_years_is_fixed (r : Range) (x : Nat) :
    (aggravated r .largeQuantityAdulterated).contains x ↔ x = years 30 := by
  simp only [aggravated, Range.contains]; omega

/-! ## Association -/

inductive Role where
  | leader | member
  deriving DecidableEq, Repr

/-- [DPR:1990:309 art. 74] «e' punito per cio' solo con la reclusione non inferiore a venti anni», «e' punito
    con la reclusione non inferiore a dieci anni», «Se l'associazione e' armata la pena, nei casi indicati dai
    commi 1 e 3, non puo' essere inferiore a ventiquattro anni di reclusione e, nel caso previsto dal comma 2,
    a dodici anni di reclusione.» No maximum is given, so that of art. 23 c.p. applies. Not modelled: an
    association for minor facts only, punished under art. 416 c.p. (6). -/
def association (role : Role) (armed : Bool) : Range :=
  atLeast <| match role, armed with
    | .leader, false => years 20
    | .leader, true => years 24
    | .member, false => years 10
    | .member, true => years 12

/-- FINDING: for the leader of an armed association the minimum of art. 74 meets the general maximum of
    art. 23 c.p.: the range is the single value of 24 years, unless another circumstance opens the way to
    the thirty of art. 64. -/
theorem armed_leader_is_fixed (x : Nat) :
    (association .leader true).contains x ↔ x = years 24 := by
  simp only [association, atLeast, Range.contains]; omega

/-- FINDING: mere membership (but for associations of paragraph 6) lapses after 48 years, double the term for
    intentional murder, and as an offence of art. 51, paragraph 3-bis, c.p.p. it has no ceiling once
    interrupted. [DPR:1988:447 art. 51] «per i delitti previsti dall'articolo 74 del testo unico approvato con
    decreto del Presidente della Repubblica 9 ottobre 1990, n. 309» -/
theorem membership_outlasts_murder (armed : Bool) (rec : Record) (t : Nat) :
    term (.custody .crime (association .member armed)) .organised = some (years 48) ∧
    Offences.Crime.murder.limitation = some (years 24) ∧
    ceiling .organised false rec t = none := by
  cases armed <;> exact ⟨by decide, by decide, rfl⟩

/-! ## Consequences in procedure -/

/-- Limitation of the offences of art. 73: twenty years for traffic, thirty when aggravated, six for a minor
    fact. -/
theorem limitation73 (o : Bool) :
    term (.custody .crime traffic) .ordinary = some (years 20) ∧
    term (.custody .crime (withAggravation traffic 2 3)) .ordinary = some (years 30) ∧
    term (.custody .crime (minorFact o)) .ordinary = some (years 6) := by
  cases o <;> decide

/-- For the substances of tables II and IV the source prints no penalty. Whatever it is, if its maximum is not
    above six years the offence lapses like a minor fact. -/
theorem light_drugs_on_the_floor (light : Range) (h : light.max ≤ years 6) (o : Bool) :
    term (.custody .crime light) .ordinary = term (.custody .crime (minorFact o)) .ordinary :=
  short_penalties_lapse_together _ _ h (by cases o <;> decide) _

/-- A minor fact has a maximum of exactly five years, the threshold of art. 280 c.p.p.: custody in prison is
    open for it, by a day; one day less in the maximum and it would be closed. -/
theorem minor_fact_at_the_prison_threshold (o : Bool) :
    prisonThreshold (.imprisonment (minorFact o)) = true ∧
    prisonThreshold (.imprisonment ⟨(minorFact o).min, (minorFact o).max - 1⟩) = false := by
  cases o <;> decide

/-- Every sentence for a minor fact is within reach of a plea agreement. -/
theorem minor_fact_always_open_to_plea (o : Bool) (p : Nat) (h : (minorFact o).contains p) :
    ∃ q, pleaAllowed false p q := by
  refine (plea_reach false p).mpr ?_
  simp only [Range.contains, minorFact, years, months, Bool.false_eq_true, ite_false] at *
  omega

end ItalianLaw.Criminal.Drugs
