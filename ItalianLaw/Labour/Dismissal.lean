import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Dismissal

The two regimes that live side by side: D.Lgs. 23/2015 (*contratto a tutele crescenti*) for workers hired
from 7 March 2015, and art. 18 L. 300/1970 with L. 604/1966 for those hired before; the time limits to
challenge; collective dismissal (L. 223/1991); artt. 2118 and 2119 of the Civil Code; whether the employer may dismiss
without a reason, and what a clause that says so is worth (L. 604/1966).

The printed texts still contain words struck out by the Constitutional Court; the notes of Normattiva say
which. Applied here: judgments 194/2018, 150/2020, 212/2020, 59/2021, 125/2022, 22/2024, 128/2024, 111/2025,
118/2025 and 174/2026. Amounts are in half-months of the reference pay, so that the halving for small
employers is exact.

Not modelled: the remedies for executives and domestic workers, the special rules for employers of political, religious and
similar character, the emergency bans of 2020 and 2021 in the notes to artt. 3 and 7 L. 604/1966.
Sports employment (`sports`): D.Lgs. 23/2015, artt. 1 to 3 and 5 to 8 of L. 604/1966, art. 18 of L. 300/1970, artt. 2, 4 and 5 of
L. 108/1990 and art. 24 of L. 223/1991 do not apply (D.Lgs. 36/2021, art. 26). Remedies, limits to challenge, burden of proof and
collective dismissal below are not for it; art. 4 of L. 604/1966 and art. 3 of L. 108/1990 on forbidden motives are not on that list.
A company-level or territorial agreement under art. 8 of D.L. 138/2011 may set aside, within its limits, the consequences of a
dismissal: see `Labour.UnionRights`, `CompanyAgreement.bindsAll`.
Working members of a cooperative: the work ends with withdrawal or exclusion from the cooperative, and art. 18 L. 300/1970 does not
apply when membership ends together with the work; see `Business/Cooperatives.lean` (`workEnds`,
`reinstatementArticleApplies`) before `olderRemedy`.

COVERS L:1966:604 1-12
COVERS RD:1942:262 2118, 2119
LEFT OUT L:1966:604 7: contents and service of the notice to the office, assistance, twenty days for the talks, suspension for up to fifteen days, settlement and its benefits
LEFT OUT L:1966:604 9: severance pay, due whatever ends the relation, is in Labour/Contracts
LEFT OUT L:1990:108 4: employers without profit of political, union, cultural, teaching or religious character, to whom art. 18 L. 300/1970 did not apply
LEFT OUT L:2010:183 30: limits of judicial review and the force of certified contracts
LEFT OUT DLGS:2015:23 2, 3: social contributions for the time out of work
LEFT OUT DLGS:2015:23 4: for a flaw of form the court may, if the worker asks, find a graver flaw and apply its remedy; the flaw is an input
LEFT OUT DLGS:2015:23 6: the offer does not exclude other ways of settling; its tax treatment
LEFT OUT L:1970:300 18: social contributions for the time out of work, and the graver flaw that the court may find behind one of form; the flaw is an input
LEFT OUT L:1966:604 6: the sixty days for the action after a conciliation or arbitration was refused or failed
LEFT OUT L:1991:223 4: other duties agreed with the unions to save jobs, and the older acts of the last paragraph
LEFT OUT RD:1942:262 2096: form and length of the trial are in Labour/Trial
LEFT OUT L:1991:223 24: executives (own indemnity), employers who are no entrepreneurs, and the cases where the article does not apply: end of a term, end of works in building, seasonal and occasional work
LEFT OUT DLGS:2021:36 26: the rules on the fixed term and on sanctions of the federations in sports employment, in Labour/SportsWork
-/

namespace ItalianLaw.Labour.Dismissal

open ItalianLaw.Core

/-! ## Grounds and notice in the Civil Code -/

/-- [RD:1942:262 art. 2119] «una causa che non consenta la prosecuzione, anche provvisoria, del rapporto»:
    what the court finds on it is an input. -/
abbrev JustCause := Finding

inductive Party where
  | employer | worker
  deriving DecidableEq, Repr

/-- Who owes the notice indemnity when a party leaves a contract for an indefinite term without notice;
    outer `none` while just cause has not been assessed. [RD:1942:262 art. 2118] «In mancanza di preavviso,
    il recedente e' tenuto verso l'altra parte a un'indennita' equivalente all'importo della retribuzione
    che sarebbe spettata per il periodo di preavviso.» [RD:1942:262 art. 2119] «Se il contratto e' a tempo
    indeterminato, al prestatore di lavoro che recede per giusta causa compete l'indennita' indicata nel
    secondo comma dell'articolo precedente.» During an agreed trial no notice is due ([RD:1942:262 art. 2096]). -/
def owesNotice (leaving : Party) (cause : JustCause) : Option (Option Party) :=
  match leaving with
  | .employer => cause.decide none (some .employer)
  | .worker => cause.decide (some .employer) (some .worker)

/-- Just cause is not symmetric. Whoever leaves with it never pays; but it only frees the employer, while
    it gives the worker the indemnity. -/
theorem just_cause_asymmetric :
    owesNotice .employer .established = some none ∧
    owesNotice .worker .established = some (some .employer) ∧
    ∀ p, owesNotice p .denied = some (some p) := by
  refine ⟨rfl, rfl, fun p => ?_⟩
  cases p <;> rfl

/-! ## Scope of D.Lgs. 23/2015 -/

/-- The day of entry into force. [DLGS:2015:23 art. 12] «il giorno successivo a quello della sua
    pubblicazione nella Gazzetta Ufficiale» -/
def inForceFrom : Date := ⟨2015, 3, 7⟩

/-- [DLGS:2015:23 art. 1] «assunti con contratto di lavoro subordinato a tempo indeterminato a decorrere
    dalla data di entrata in vigore del presente decreto», «nei casi di conversione, successiva all'entrata
    in vigore del presente decreto, di contratto a tempo determinato o di apprendistato» and «in
    conseguenza di assunzioni a tempo indeterminato avvenute successivamente all'entrata in vigore del
    presente decreto, integri il requisito occupazionale». Only blue-collar workers, employees and
    middle managers (*operai, impiegati, quadri*). -/
structure Hiring where
  executive : Bool
  permanentSince : Date
  convertedAfterwards : Bool
  employerGrewAfterwards : Bool
  deriving DecidableEq, Repr

def Hiring.covered (h : Hiring) : Prop :=
  h.executive = false ∧ (inForceFrom ≤ h.permanentSince ∨ h.convertedAfterwards = true ∨
    h.employerGrewAfterwards = true)

/-- Growth of the employer can move a worker hired long before 2015 into this decree. -/
theorem old_worker_can_be_covered (since : Date) : Hiring.covered ⟨false, since, false, true⟩ :=
  ⟨rfl, Or.inr (Or.inr rfl)⟩

/-! ## Flaws and remedies of the newer regime -/

/-- What the court finds wrong with the dismissal. -/
inductive Flaw where
  /-- [DLGS:2015:23 art. 2] «perche' discriminatorio», «riconducibile agli altri casi di nullita'
      espressamente previsti dalla legge» (the adverb was struck out by judgment 22/2024: every nullity
      counts), «intimato in forma orale», and unjustified by reason of disability. -/
  | void
  /-- [DLGS:2015:23 art. 3] «in cui sia direttamente dimostrata in giudizio l'insussistenza del fatto
      materiale contestato al lavoratore», and since judgment 128/2024 also «l'insussistenza del fatto
      materiale allegato dal datore di lavoro» in a dismissal for economic reasons. -/
  | factMissing
  /-- [DLGS:2015:23 art. 3] «non ricorrono gli estremi del licenziamento per giustificato motivo oggettivo o
      per giustificato motivo soggettivo o giusta causa» -/
  | unjustified
  /-- [DLGS:2015:23 art. 4] «con violazione del requisito di motivazione» or of the disciplinary
      procedure. -/
  | formal
  deriving DecidableEq, Repr

/-- [DLGS:2015:23 art. 10] «intimato senza l'osservanza della forma scritta, si applica il regime
    sanzionatorio di cui all'articolo 2» and «si applica il regime di cui all'articolo 3, comma 1» for a
    breach of the procedure or of the selection criteria. -/
inductive CollectiveFlaw where
  | notWritten | procedure | selectionCriteria
  deriving DecidableEq, Repr

def CollectiveFlaw.flaw : CollectiveFlaw → Flaw
  | .notWritten => .void
  | .procedure | .selectionCriteria => .unjustified

inductive Size where
  | small | large
  deriving DecidableEq, Repr

/-- Workforce, counted as art. 18 says (part-timers in proportion, without the close family). -/
structure Workforce where
  agricultural : Bool
  /-- In the unit where the dismissal took place, in the same municipality, and altogether. -/
  unit : Nat
  municipality : Nat
  total : Nat
  deriving DecidableEq, Repr

/-- [L:1970:300 art. 18] «occupa alle sue dipendenze piu' di quindici lavoratori o piu' di cinque se si
    tratta di imprenditore agricolo», «nell'ambito dello stesso comune occupa piu' di quindici dipendenti»
    and «in ogni caso al datore di lavoro, imprenditore e non imprenditore, che occupa piu' di sessanta
    dipendenti». D.Lgs. 23/2015 uses the same size in art. 9. -/
def Workforce.size (w : Workforce) : Size :=
  let limit := if w.agricultural then 5 else 15
  if limit < w.unit ∨ limit < w.municipality ∨ 60 < w.total then .large else .small

/-- Size is not only the number of employees: sixty spread over four municipalities make a small employer,
    sixteen in one place a large one. -/
theorem sixty_can_be_small :
    Workforce.size ⟨false, 15, 15, 60⟩ = .small ∧ Workforce.size ⟨false, 16, 16, 16⟩ = .large ∧
    ∀ w : Workforce, w.size = .small → w.total ≤ 60 := by
  refine ⟨by decide, by decide, fun w h => ?_⟩
  refine Nat.not_lt.mp fun k => ?_
  simp [Workforce.size, k] at h

/-- Outcome: reinstatement or the end of the relation, and the bounds of the indemnity in half-months.
    `most = none` means that the law sets no maximum. -/
structure Remedy where
  reinstated : Bool
  least : Nat
  most : Option Nat
  deriving DecidableEq, Repr

/-- The remedies of D.Lgs. 23/2015 as in force.
    [DLGS:2015:23 art. 2] «In ogni caso la misura del risarcimento non potra' essere inferiore a cinque
    mensilita'».
    [DLGS:2015:23 art. 3] «in misura comunque non inferiore a sei e non superiore a trentasei mensilita'»;
    the two months for each year of service were struck out by judgment 194/2018. For the missing fact
    «non puo' essere superiore a dodici mensilita'», counting only the time up to the ruling.
    [DLGS:2015:23 art. 4] «in misura comunque non inferiore a due e non superiore a dodici mensilita'»; the
    month for each year was struck out by judgment 150/2020.
    [DLGS:2015:23 art. 9] «non si applica l'articolo 3, comma 2, e l'ammontare delle indennita' […] e'
    dimezzato»; the ceiling of six months was struck out by judgment 118/2025.
    Reading adopted: the halving reaches both ends of the range. -/
def remedy : Size → Flaw → Remedy
  | _, .void => ⟨true, 10, none⟩
  | .large, .factMissing => ⟨true, 0, some 24⟩
  | .large, .unjustified => ⟨false, 12, some 72⟩
  | .large, .formal => ⟨false, 4, some 24⟩
  | .small, .factMissing => ⟨false, 6, some 36⟩
  | .small, .unjustified => ⟨false, 6, some 36⟩
  | .small, .formal => ⟨false, 2, some 12⟩

/-- Whether an award of `halfMonths` is within the bounds. -/
def Remedy.admits (r : Remedy) (halfMonths : Nat) : Prop :=
  r.least ≤ halfMonths ∧ ∀ m, r.most = some m → halfMonths ≤ m

/-- With a small employer only a void or oral dismissal leads back to the job: neither a missing fact nor
    any other flaw does. -/
theorem small_reinstates_only_void (f : Flaw) : (remedy .small f).reinstated = true ↔ f = .void := by
  cases f <;> decide

/-- Every bound for the small employer in an award of money is half that for the large one. -/
theorem small_is_half (f : Flaw) (h : f = .unjustified ∨ f = .formal) :
    2 * (remedy .small f).least = (remedy .large f).least ∧
    (remedy .small f).most.map (2 * ·) = (remedy .large f).most := by
  rcases h with h | h <;> subst h <;> decide

/-- The effect of judgment 118/2025: while the ceiling of six months (twelve half-months) stood, the most a
    small employer could owe was the least a large one owed. Now the two ranges share the awards from six
    to eighteen months. -/
theorem ranges_overlap_since_2025 (a : Nat) :
    ((remedy .small .unjustified).admits a ∧ a ≤ 12 ∧ (remedy .large .unjustified).admits a ↔ a = 12) ∧
    ((remedy .small .unjustified).admits a ∧ (remedy .large .unjustified).admits a ↔ 12 ≤ a ∧ a ≤ 36) := by
  simp only [remedy, Remedy.admits, Option.some.injEq, forall_eq']
  omega

/-- One employee more, at the size threshold, doubles the greatest award and opens the way back to the job
    where the fact is missing. -/
theorem size_cliff :
    (remedy .small .unjustified).most = some 36 ∧ (remedy .large .unjustified).most = some 72 ∧
    (remedy .small .factMissing).reinstated = false ∧ (remedy .large .factMissing).reinstated = true := by
  decide

/-! ## The older regime, and the two compared -/

/-- Remedies for workers hired before 7 March 2015; `none` where the law read here states no consequence of
    its own. `seniority` in years begun, since the text asks for more than ten and more than twenty: ten years and a day
    are entered as 11.
    A missing fact counts also in a dismissal for economic reasons, since judgments 59/2021 and 125/2022.
    [L:1970:300 art. 18] «per insussistenza del fatto contestato ovvero perche' il fatto rientra tra le
    condotte punibili con una sanzione conservativa», «In ogni caso la misura dell'indennita' risarcitoria
    non puo' essere superiore a dodici mensilita'», for the other unjustified ones «tra un minimo di dodici
    e un massimo di ventiquattro mensilita'», for flaws of form «tra un minimo di sei e un massimo di
    dodici mensilita'»; void: «non potra' essere inferiore a cinque mensilita'».
    [L:1966:604 art. 8] for the small employer «compreso tra un minimo di 2,5 ed un massimo di 6
    mensilita'», «fino a 10 mensilita' per il prestatore di lavoro con anzianita' superiore ai dieci anni e
    fino a 14 mensilita' per il prestatore di lavoro con anzianita' superiore ai venti anni». That this
    increase needed more than fifteen employees was struck out by judgment 174/2026. Under art. 8 the
    employer may also choose to take the worker back within three days; this is not reinstatement. -/
def olderRemedy (size : Size) (seniority : Nat) : Flaw → Option Remedy
  | .void => some ⟨true, 10, none⟩
  | .factMissing => some (match size with
      | .large => ⟨true, 0, some 24⟩
      | .small => smallAward)
  | .unjustified => some (match size with
      | .large => ⟨false, 24, some 48⟩
      | .small => smallAward)
  | .formal => match size with
      | .large => some ⟨false, 12, some 24⟩
      | .small => none
where smallAward := ⟨false, 5, some (if 20 < seniority then 28 else if 10 < seniority then 20 else 12)⟩

/-- FINDING: with a small employer both bounds of the award for an unjustified dismissal are now higher for the workers
    hired since 7 March 2015 than for those hired before, at every length of service: from 3 to 18 months of pay
    against 2.5 to at most 14. Only the numbers of months are compared: the monthly pay is not defined in the same way
    in the two acts, and under the older one the employer may choose to hire the worker again instead. -/
theorem small_newer_beats_older (seniority : Nat) :
    ∃ r, olderRemedy .small seniority .unjustified = some r ∧
      r.least < (remedy .small .unjustified).least ∧
      ∃ m n, r.most = some m ∧ (remedy .small .unjustified).most = some n ∧ m < n := by
  refine ⟨_, rfl, ?_, _, _, rfl, rfl, ?_⟩
  · simp [olderRemedy.smallAward, remedy]
  · (repeat' split) <;> decide

/-- With a large employer neither regime is the better one: every award of the older one (12 to 24 months)
    is possible under the newer, which also allows less and more (6 to 36). -/
theorem large_older_within_newer (seniority a : Nat) (r : Remedy)
    (hr : olderRemedy .large seniority .unjustified = some r) (h : r.admits a) :
    (remedy .large .unjustified).admits a ∧ a ≠ 12 ∧ a ≠ 72 := by
  simp only [olderRemedy, Option.some.injEq] at hr
  subst hr
  simp only [remedy, Remedy.admits, Option.some.injEq, forall_eq'] at *
  omega

/-- What the newer regime took away: a mistaken choice of the workers in a collective dismissal leads back
    to the job under the older one, and only to money under the newer.
    [L:1991:223 art. 5] «In caso di violazione dei criteri di scelta previsti dal comma 1, si applica il
    regime di cui al quarto comma del medesimo articolo 18.» -/
def CollectiveFlaw.olderFlaw : CollectiveFlaw → Flaw
  | .notWritten => .void
  | .procedure => .unjustified
  | .selectionCriteria => .factMissing

theorem selection_criteria_lost_reinstatement (y : Nat) :
    (olderRemedy .large y CollectiveFlaw.selectionCriteria.olderFlaw).map Remedy.reinstated = some true ∧
    (remedy .large CollectiveFlaw.selectionCriteria.flaw).reinstated = false := by
  exact ⟨rfl, rfl⟩

/-! ## Collective dismissal -/

/-- [L:1991:223 art. 24] «che occupino piu' di quindici dipendenti, compresi i dirigenti, e che, in
    conseguenza di una riduzione o trasformazione di attivita' o di lavoro, intendano effettuare almeno
    cinque licenziamenti, nell'arco di centoventi giorni» in one unit or in one province. -/
def isCollective (employees dismissalsIn120Days : Nat) : Prop :=
  15 < employees ∧ 5 ≤ dismissalsIn120Days

/-- Longest duration of the consultation in half-days, first with the unions, then before the office.
    [L:1991:223 art. 4] «entro quarantacinque giorni dalla data del ricevimento della comunicazione
    dell'impresa», «entro trenta giorni» and «Qualora il numero dei lavoratori interessati dalle procedure
    di licenziamento collettivo sia inferiore a dieci, i termini di cui ai commi 6 e 7 sono ridotti alla
    meta'.» -/
def consultationHalfDays (workers : Nat) : Nat × Nat := if workers < 10 then (45, 30) else (90, 60)

/-- FINDING: for five to nine workers the first time limit is half of forty-five days. That is no whole
    number of days, and the law does not say how to round it. -/
theorem half_of_45_days (w : Nat) (h : w < 10) :
    (consultationHalfDays w).1 % 2 = 1 := by simp [consultationHalfDays, h]

/-! ## Time limits to challenge -/

/-- [L:1966:604 art. 6] «a pena di decadenza entro sessanta giorni dalla ricezione della sua comunicazione in
    forma scritta» and «entro il successivo termine di centottanta giorni, dal deposito del ricorso nella
    cancelleria del tribunale». Reading adopted: the second limit runs from the challenge, which must be followed by the
    action within it. `received` is the day of the written communication, or of the reasons if they came later in writing.
    `filed` is the day of the action, of the request for conciliation or arbitration sent to the other side, or, since
    judgment 212/2020, of the application for interim measures. -/
def challengedInTime (received challenged filed : Date) : Prop :=
  challenged ≤ (Span.days 60).lastDay received ∧ filed ≤ (Span.days 180).lastDay challenged

/-- Judgment 111/2025, for a worker who was unable to understand or decide when the dismissal arrived or
    during the sixty days: no prior challenge, and the action [L:1966:604 art. 6] «entro il complessivo
    termine di decadenza di duecentoquaranta giorni dalla ricezione della sua comunicazione». -/
def incapacitatedInTime (received filed : Date) : Prop := filed ≤ (Span.days 240).lastDay received

/-- The two routes end together only for whoever challenges on the last day. Each day by which the challenge
    comes earlier is a day lost for the action. Days are counted from the receipt. -/
theorem early_challenge_costs_time (challengeDay : Nat) (h : challengeDay ≤ 60) :
    challengeDay + 180 ≤ 240 ∧ (challengeDay + 180 = 240 ↔ challengeDay = 60) := by omega

/-! ## The indemnity up to reinstatement, and the choice of money -/

/-- Months out of work, and months of pay earned elsewhere or that a suitable offer would have given. -/
structure TimeOut where
  months : Nat
  earnedElsewhere : Nat
  refusedOffers : Nat
  deriving DecidableEq, Repr

/-- Whole months. [DLGS:2015:23 art. 2] «dal giorno del licenziamento sino a quello dell'effettiva
    reintegrazione, dedotto quanto percepito, nel periodo di estromissione, per lo svolgimento di altre
    attivita' lavorative», at least five months. -/
def voidDamages (t : TimeOut) : Nat := max 5 (t.months - t.earnedElsewhere)

/-- The indemnity for the time up to the ruling that orders reinstatement; `t` ends there. From the ruling to the actual
    return pay goes on, and the ceiling does not cover it.
    [DLGS:2015:23 art. 3] «dedotto quanto il lavoratore abbia percepito per lo svolgimento di altre attivita'
    lavorative, nonche' quanto avrebbe potuto percepire accettando una congrua offerta di lavoro», at most
    twelve months. Reading adopted: the ceiling is applied after the deductions. -/
def missingFactIndemnity (t : TimeOut) : Nat := min 12 (t.months - t.earnedElsewhere - t.refusedOffers)

/-- The damages for a void dismissal are never less than the indemnity for a missing fact. -/
theorem void_at_least_missing_fact (t : TimeOut) : missingFactIndemnity t ≤ voidDamages t := by
  unfold missingFactIndemnity voidDamages; omega

/-- [DLGS:2015:23 art. 2] «in sostituzione della reintegrazione nel posto di lavoro, un'indennita' pari a
    quindici mensilita'»; [DLGS:2015:23 art. 3] «Al lavoratore e' attribuita la facolta' di cui all'articolo
    2, comma 3.» -/
def insteadOfReinstatement : Nat := 15

/-- FINDING: the better case may bring less money. A worker whose dismissal rests on a fact that never
    happened, and who wants money instead of the job, can obtain at most 12 + 15 = 27 months of pay, and besides the pay
    from the ruling until the relation ends; one who is only found to have been dismissed without sufficient reason, up
    to 36. As long as at most eight months pass after the ruling, the greatest amount is lower in the better case.
    [DLGS:2015:23 art. 3] «relativa al periodo antecedente alla pronuncia di reintegrazione» (Social contributions are left
    out.) -/
theorem missing_fact_pays_less (t : TimeOut) (monthsAfterRuling : Nat) (h : monthsAfterRuling ≤ 8) :
    2 * (missingFactIndemnity t + monthsAfterRuling + insteadOfReinstatement) < 72 ∧
    (remedy .large .unjustified).admits 72 := by
  refine ⟨?_, ⟨by decide, by simp [remedy]⟩⟩
  unfold missingFactIndemnity insteadOfReinstatement; omega

/-- Nor is there a least amount: a reinstated worker who earned as much elsewhere may receive nothing for the
    time lost, where an unjustified dismissal costs at least six months. -/
theorem missing_fact_has_no_floor :
    missingFactIndemnity ⟨3, 3, 0⟩ = 0 ∧ (remedy .large .unjustified).least = 2 * 6 := by decide

/-- [DLGS:2015:23 art. 2] «quando il lavoratore non abbia ripreso servizio entro trenta giorni dall'invito
    del datore di lavoro, salvo il caso in cui abbia richiesto l'indennita'» -/
def endsForNotReturning (invited : Date) (returned : Option Date) (choseMoney : Bool) (today : Date) : Prop :=
  choseMoney = false ∧ (Span.days 30).lastDay invited < today ∧
    ∀ d, returned = some d → (Span.days 30).lastDay invited < d

/-! ## Withdrawal and offer of conciliation -/

/-- [DLGS:2015:23 art. 5] «purche' effettuata entro il termine di quindici giorni dalla comunicazione al
    datore di lavoro dell'impugnazione del medesimo» -/
def withdrawalInTime (challengeReceived withdrawn : Date) : Prop :=
  withdrawn ≤ (Span.days 15).lastDay challengeReceived

instance (a b : Date) : Decidable (withdrawalInTime a b) := inferInstanceAs (Decidable (_ ≤ _))

/-- Months of service counted. [DLGS:2015:23 art. 8] «sono riproporzionati e le frazioni di mese uguali o
    superiori a quindici giorni si computano come mese intero» -/
def countedMonths (months extraDays : Nat) : Nat := if 15 ≤ extraDays then months + 1 else months

/-- Offer of the large employer in twelfths of a monthly pay. [DLGS:2015:23 art. 6] «di ammontare pari a una
    mensilita' della retribuzione di riferimento per il calcolo del trattamento di fine rapporto per ogni
    anno di servizio, in misura comunque non inferiore a tre e non superiore a ventisette mensilita'» -/
def offerTwelfths (serviceMonths : Nat) : Nat := min (27 * 12) (max (3 * 12) serviceMonths)

/-- The offer in cents, given the monthly pay; halved for a small employer (art. 9). -/
def offer (size : Size) (monthlyPay serviceMonths : Nat) (mode : RoundingMode) : Nat :=
  match size with
  | .large => divRound (monthlyPay * offerTwelfths serviceMonths) 12 mode
  | .small => divRound (monthlyPay * offerTwelfths serviceMonths) 24 mode

/-- Longer service never lowers the offer. -/
theorem offer_monotone (s s' : Nat) (h : s ≤ s') : offerTwelfths s ≤ offerTwelfths s' := by
  unfold offerTwelfths; omega

/-- FINDING: judgments 194/2018 and 150/2020 removed seniority as the sole measure from what the court may
    award, but the offer of art. 6 still follows it alone. Since then the statutory offer stays below the
    *least* that an unjustified dismissal costs in court for everyone with less than six years of
    service. -/
theorem offer_below_least_award (serviceMonths : Nat) :
    offerTwelfths serviceMonths < 6 * 12 ↔ serviceMonths < 6 * 12 := by
  unfold offerTwelfths; omega

/-- The offer is always higher than the least award for a formal flaw. -/
theorem offer_covers_formal_minimum (serviceMonths : Nat) :
    6 * (remedy .large .formal).least < offerTwelfths serviceMonths := by
  simp only [remedy, offerTwelfths]; omega

/-- The offer must come while the dismissal can still be challenged out of court, that is within sixty days.
    [DLGS:2015:23 art. 6] «entro i termini di impugnazione stragiudiziale del licenziamento» -/
def offerInTime (received offered : Date) : Prop := offered ≤ (Span.days 60).lastDay received

instance (a b : Date) : Decidable (offerInTime a b) := inferInstanceAs (Decidable (_ ≤ _))

/-- The employer may also wait for the challenge and then withdraw, since the fifteen days for that begin
    with the challenge: after one that arrives on 2 March 2026 against a dismissal of 1 January, he can
    still withdraw on 17 March, when an offer would be late. -/
theorem withdrawal_outlasts_offer :
    offerInTime ⟨2026, 1, 1⟩ ⟨2026, 3, 2⟩ ∧ withdrawalInTime ⟨2026, 3, 2⟩ ⟨2026, 3, 17⟩ ∧
    ¬ offerInTime ⟨2026, 1, 1⟩ ⟨2026, 3, 17⟩ := by decide

/-! ## Whether the employer may dismiss without a reason, and a clause that says so -/

/-- Category of the worker. [RD:1942:262 art. 2095] «I prestatori di lavoro subordinato si distinguono in dirigenti, quadri,
    impiegati e operai» -/
inductive Category where
  | executive | middleManager | clerk | manualWorker
  deriving DecidableEq, Repr

/-- Where the relation stands on the day of the dismissal. -/
structure Relation where
  /-- For an indefinite time. -/
  indefinite : Bool
  category : Category
  /-- Domestic service under L. 339/1958, which asks for at least four hours a day with the same employer. -/
  domestic : Bool
  /-- Sports employment under art. 26 of D.Lgs. 36/2021. -/
  sports : Bool
  /-- An agreed trial is running (one with a least time: `Trial.leaving`). -/
  onTrial : Bool
  sixMonthsOver : Bool
  /-- Over sixty, with the requirements for a pension, and without having chosen to go on. -/
  pensionable : Bool
  /-- A law, a regulation, or a collective or individual contract already assures the stability of the job. -/
  stabilityAssured : Bool
  deriving DecidableEq, Repr

/-- What the employer needs in order to end the relation. -/
inductive Ground where
  /-- Nothing: no reason, no notice, no indemnity. -/
  | nothing
  /-- Notice, or the indemnity instead; no reason. -/
  | noticeOnly
  /-- Just cause, or a justified reason with notice. -/
  | causeOrReason
  /-- Before the end of a fixed term, just cause. -/
  | justCause
  deriving DecidableEq, Repr

/-- Whether L. 604/1966 covers the worker by category and trial. Middle managers are not named in art. 10; another act puts them
    beside the clerks. Apprentices and crews of ships and aircraft were added by judgments 14/1970, 169/1973, 96/1987 and 41/1991.
    [L:1966:604 art. 10] «Le norme della presente legge si applicano nei confronti dei prestatori di lavoro che rivestano la
    qualifica di impiegato e di operaio, ai sensi dell'articolo 2095 del Codice civile e, per quelli assunti in prova, si applicano
    dal momento in cui l'assunzione diviene definitiva e, in ogni caso, quando sono decorsi sei mesi dall'inizio del rapporto di
    lavoro.»
    [L:1985:190 art. 2] «Salvo diversa espressa disposizione, ai lavoratori di cui al comma 1 si applicano le norme riguardanti la
    categoria degli impiegati.» -/
def Relation.inCategory (r : Relation) : Bool := r.category != .executive && (!r.onTrial || r.sixMonthsOver)

/-- What the employer needs; `none` where these texts do not decide: where stability is assured elsewhere those other rules
    count, and for the pensionable worker the act of 1990 takes away its own articles without naming art. 1 of L. 604/1966.
    [L:1966:604 art. 1] «Nel rapporto di lavoro a tempo indeterminato, intercedente con datori di lavoro privati o con enti
    pubblici, ove la stabilita' non sia assicurata da norme di legge, di regolamento e di contratto collettivo o individuale, il
    licenziamento del prestatore di lavoro non puo' avvenire che per giusta causa ai sensi dell'articolo 2119 del Codice civile o
    per giustificato motivo.»
    [RD:1942:262 art. 2118] «Ciascuno dei contraenti puo' recedere dal contratto di lavoro a tempo indeterminato, dando il preavviso
    nel termine e nei modi stabiliti dalle norme corporative, dagli usi o secondo equita'.»
    [RD:1942:262 art. 2119] «Ciascuno dei contraenti puo' recedere dal contratto prima della scadenza del termine, se il contratto e'
    a tempo determinato», «qualora si verifichi una causa che non consenta la prosecuzione, anche provvisoria, del rapporto»
    [RD:1942:262 art. 2096] «Durante il periodo di prova ciascuna delle parti puo' recedere dal contratto, senza obbligo di preavviso o
    d'indennita'.»
    [L:1990:108 art. 4] «Fermo restando quanto previsto dall'articolo 3, le disposizioni degli articoli 1 e 2 non trovano applicazione
    nei rapporti disciplinati dalla legge 2 aprile 1958, n. 339.» «Le disposizioni di cui all'articolo 18 della legge 20 maggio 1970, n.
    300, come modificato dall'articolo 1 della presente legge, e dell'articolo 2 non si applicano nei confronti dei prestatori di lavoro
    ultrasessantenni, in possesso dei requisiti pensionistici, sempre che non abbiano optato per la prosecuzione del rapporto di
    lavoro» «Sono fatte salve le disposizioni dell'articolo 3 della presente legge e dell'articolo 9 della legge 15 luglio 1966, n. 604.»
    [L:1958:339 art. 16] «Il rapporto di lavoro puo' essere risolto dalle parti, salvo il caso di risoluzione immediata per giusta causa,
    nei seguenti termini»
    [L:1958:339 art. 5] «Durante il periodo di prova ciascuna delle parti puo' recedere dal contratto senza obbligo di preavviso o di
    indennita'.»
    [DLGS:2021:36 art. 26] «Ai contratti di lavoro subordinato sportivo non si applicano le norme contenute negli articoli 4, 5, e 18
    della legge 20 maggio 1970, n. 300, negli articoli 1, 2, 3, 5, 6, 7, 8 della legge 15 luglio 1966, n. 604»: artt. 2118 and 2119 of
    the Code remain.
    Reading adopted: for domestic service the rule of its own act, which asks for notice alone, comes before art. 1 of L. 604/1966;
    the other reading is that art. 1, which names no such exception, holds beside it. -/
def Relation.needs (r : Relation) : Option Ground :=
  if r.stabilityAssured then none
  else if !r.indefinite then some (if r.onTrial then .nothing else .justCause)
  else if r.domestic || r.sports then some (if r.onTrial then .nothing else .noticeOnly)
  else if r.inCategory then (if r.pensionable then none else some .causeOrReason)
  else some (if r.onTrial then .nothing else .noticeOnly)

/-- Whether a clause of the individual contract stands that lets the employer dismiss without giving a reason. Where art. 1 of
    L. 604/1966 holds it does not: the act does not call the clause void in so many words, but leaves no dismissal to which it
    could apply. Where no reason is needed the clause only says what the law says; it does not follow that notice may be left
    out, on which art. 2118 is silent. For a fixed term, `none`: art. 2119 names only just cause and does not say what an agreed
    right to leave earlier is worth.
    [L:1966:604 art. 1] «non puo' avvenire che per giusta causa ai sensi dell'articolo 2119 del Codice civile o per giustificato
    motivo» -/
def Relation.clauseWithoutReasonStands (r : Relation) : Option Bool :=
  match r.needs with
  | some .nothing | some .noticeOnly => some true
  | some .causeOrReason => some false
  | some .justCause | none => none

/-- For clerks, manual workers and middle managers hired for an indefinite time the clause falls once the trial is over, and after
    six months even if it is not; the size of the employer does not matter. -/
theorem clause_falls_for_protected (r : Relation) (hi : r.indefinite = true) (hc : r.category ≠ .executive)
    (ht : r.onTrial = false ∨ r.sixMonthsOver = true) (hd : r.domestic = false) (ha : r.sports = false)
    (hp : r.pensionable = false) (hs : r.stabilityAssured = false) : r.clauseWithoutReasonStands = some false := by
  have h : r.inCategory = true := by
    rcases ht with h | h <;> simp [Relation.inCategory, hc, h]
  simp [Relation.clauseWithoutReasonStands, Relation.needs, hi, hd, ha, hp, hs, h]

/-- For an executive the clause stands, but it does not save the pay of the notice: without just cause the employer owes it. -/
theorem executive_clause_stands_but_costs (r : Relation) (hi : r.indefinite = true) (hc : r.category = .executive)
    (ht : r.onTrial = false) (hs : r.stabilityAssured = false) :
    r.clauseWithoutReasonStands = some true ∧ r.needs = some .noticeOnly ∧
    owesNotice .employer .denied = some (some .employer) := by
  refine ⟨?_, ?_, rfl⟩ <;>
    cases hd : r.domestic <;> cases ha : r.sports <;>
      simp [Relation.clauseWithoutReasonStands, Relation.needs, Relation.inCategory, hi, hc, ht, hs, hd, ha]

/-- The clause never stands where a reason is needed. -/
theorem clause_stands_iff (r : Relation) :
    r.clauseWithoutReasonStands = some true ↔ r.needs = some .nothing ∨ r.needs = some .noticeOnly := by
  unfold Relation.clauseWithoutReasonStands
  cases r.needs with
  | none => simp
  | some g => cases g <;> simp

/-- Whether a rule on dismissal in a collective agreement stands beside the act. An individual contract is not named here.
    [L:1966:604 art. 12] «Sono fatte salve le disposizioni di contratti collettivi e accordi sindacali che contengano, per la materia
    disciplinata dalla presente legge, condizioni piu' favorevoli ai prestatori di lavoro.» -/
def collectiveRuleSaved (moreFavourable : Finding) : Option Bool := moreFavourable.decide true false

/-- Whether the court takes into account the cases of just cause or justified reason that a contract lists. It takes them into
    account; the article does not say that they bind it. [L:2010:183 art. 30] «Nel valutare le motivazioni poste a base del
    licenziamento, il giudice tiene conto delle tipizzazioni di giusta causa e di giustificato motivo presenti nei contratti collettivi
    di lavoro stipulati dai sindacati comparativamente piu' rappresentativi ovvero nei contratti individuali di lavoro ove stipulati con
    l'assistenza e la consulenza delle commissioni di certificazione» -/
def listedCasesConsidered (representativeCollectiveAgreement individualBeforeCommission : Bool) : Bool :=
  representativeCollectiveAgreement || individualBeforeCommission

/-- What is found on the reasons for a dismissal. -/
structure Reasons where
  justCause : JustCause
  /-- A grave breach of the obligations of the worker (art. 3). -/
  seriousBreach : Finding
  /-- Reasons of production, organisation or regular working (art. 3). -/
  businessReason : Finding
  /-- One of the motives that art. 4 forbids determined the dismissal. -/
  forbiddenMotive : Finding
  deriving DecidableEq, Repr

inductive Verdict where
  | void | justified | unjustified
  deriving DecidableEq, Repr

/-- [L:1966:604 art. 3] «Il licenziamento per giustificato motivo con preavviso e' determinato da un notevole inadempimento degli
    obblighi contrattuali del prestatore di lavoro ovvero da ragioni inerenti all'attivita' produttiva, all'organizzazione del lavoro e
    al regolare funzionamento di essa.»
    [L:1966:604 art. 4] «Il licenziamento determinato da ragioni di credo politico o fede religiosa, dall'appartenenza a un sindacato,
    dalla partecipazione ad attivita' sindacali o conseguente all'esercizio di un diritto ovvero alla segnalazione, alla denuncia
    all'autorita' giudiziaria o contabile o alla divulgazione pubblica», «e' nullo.»
    `none` while something that matters is unassessed. If the proof fails in the end, enter `denied` for what the employer had to prove:
    [L:1966:604 art. 5] «L'onere della prova della sussistenza della giusta causa o del giustificato motivo di licenziamento spetta al
    datore di lavoro.» -/
def Reasons.verdict (g : Reasons) : Option Verdict :=
  match g.forbiddenMotive with
  | .established => some .void
  | .unassessed => none
  | .denied =>
      if g.justCause.isEstablished || g.seriousBreach.isEstablished || g.businessReason.isEstablished then some .justified
      else if g.justCause = .denied ∧ g.seriousBreach = .denied ∧ g.businessReason = .denied then some .unjustified
      else none

/-- An employer who relies on the clause alone, and so proves nothing, has dismissed without justification. -/
theorem clause_alone_proves_nothing : Reasons.verdict ⟨.denied, .denied, .denied, .denied⟩ = some .unjustified := rfl

/-- What the insolvency of the business is worth as just cause. [RD:1942:262 art. 2119] «Non costituisce giusta causa di risoluzione
    del contratto la liquidazione coatta amministrativa dell'impresa. Gli effetti della liquidazione giudiziale sui rapporti di lavoro
    sono regolati dal codice della crisi e dell'insolvenza». `none`: see that code. -/
def insolvencyIsJustCause (compulsoryAdministrativeLiquidation : Bool) : Option Bool :=
  if compulsoryAdministrativeLiquidation then some false else none

/-! ## Written form, reasons and prior procedure -/

/-- Whether the dismissal must be in writing; `none` where the texts read here do not decide: before the end of a fixed term;
    for the pensionable worker, for whom the article of 1990 that rewrote art. 2 is set aside; and for an executive in the first six
    months of a trial, since art. 2 names executives without a word on the trial, and art. 10 the trial only for clerks and manual workers.
    [L:1966:604 art. 2] «Il datore di lavoro, imprenditore o non imprenditore, deve comunicare per iscritto il licenziamento al prestatore
    di lavoro.» «Le disposizioni di cui al comma 1 e di cui all'articolo 9 si applicano anche ai dirigenti.»
    [L:1990:108 art. 4] «le disposizioni degli articoli 1 e 2 non trovano applicazione nei rapporti disciplinati dalla legge 2 aprile
    1958, n. 339»; nor does art. 2 of L. 604/1966 apply to sports employment (`Relation.needs`). -/
def Relation.writingNeeded (r : Relation) : Option Bool :=
  if !r.indefinite || r.pensionable then none
  else if r.domestic || r.sports then some false
  else if r.category == .executive then (if r.onTrial && !r.sixMonthsOver then none else some true)
  else some r.inCategory

/-- What becomes of a dismissal for its form. -/
inductive FormOutcome where
  | effective
  /-- *Inefficace*: no effect. -/
  | ineffective
  /-- The relation ends all the same; the worker gets the indemnity of `Flaw.formal`. -/
  | endsWithIndemnity
  deriving DecidableEq, Repr

/-- Dismissal of a worker whom L. 604/1966 covers, or of an executive, for whom only the writing is asked. `newer`: covered by D.Lgs.
    23/2015 (`Hiring.covered`). An oral dismissal is without effect in every case. Missing reasons have a consequence of their own
    in the later acts, except for the small employer under the older regime.
    [L:1966:604 art. 2] «La comunicazione del licenziamento deve contenere la specificazione dei motivi che lo hanno determinato. 3. Il
    licenziamento intimato senza l'osservanza delle disposizioni di cui ai commi 1 e 2 e' inefficace.»
    [DLGS:2015:23 art. 4] «Nell'ipotesi in cui il licenziamento sia intimato con violazione del requisito di motivazione di cui all'articolo
    2, comma 2, della legge n. 604 del 1966 o della procedura di cui all'articolo 7 della legge n. 300 del 1970, il giudice dichiara estinto
    il rapporto di lavoro alla data del licenziamento»
    [L:1970:300 art. 18] «Nell'ipotesi in cui il licenziamento sia dichiarato inefficace per violazione del requisito di motivazione di cui
    all'articolo 2, comma 2, della legge 15 luglio 1966, n. 604», «si applica il regime di cui al quinto comma, ma con attribuzione al
    lavoratore di un'indennita' risarcitoria onnicomprensiva» -/
def formOutcome (executive newer : Bool) (size : Size) (written reasonsGiven : Bool) : FormOutcome :=
  if !written then .ineffective
  else if executive || reasonsGiven then .effective
  else if newer || size == .large then .endsWithIndemnity
  else .ineffective

/-- FINDING: a written dismissal without reasons, such as one that only refers to a clause, has no effect at all for a worker of a small
    employer hired before 7 March 2015, but ends the relation against an indemnity for all
    others whom that act covers, those of large employers included. -/
theorem missing_reasons_weigh_most_with_small_older (newer : Bool) (size : Size) :
    formOutcome false newer size true false = .ineffective ↔ newer = false ∧ size = .small := by
  cases newer <;> cases size <;> decide

/-- Whether the employer must first write to the labour office, for a worker whom L. 604/1966 covers. Not for workers under D.Lgs. 23/2015, nor for an absence beyond the
    protected time, nor for the endings listed in art. 2(34) of L. 92/2012 (`exempt`).
    [L:1966:604 art. 7] «il licenziamento per giustificato motivo oggettivo di cui all'articolo 3, seconda parte, della presente legge,
    qualora disposto da un datore di lavoro avente i requisiti dimensionali di cui all'articolo 18, ottavo comma, della legge 20 maggio
    1970, n. 300, e successive modificazioni, deve essere preceduto da una comunicazione», «La procedura di cui al presente articolo non
    trova applicazione in caso di licenziamento per superamento del periodo di comporto di cui all'articolo 2110 del codice civile»
    [DLGS:2015:23 art. 3] «Al licenziamento dei lavoratori di cui all'articolo 1 non trova applicazione l'articolo 7 della legge 15 luglio
    1966, n. 604» -/
def priorProcedureNeeded (newer : Bool) (size : Size) (forBusinessReason exempt : Bool) : Bool :=
  !newer && size == .large && forBusinessReason && !exempt

/-- Whether the dismissal may follow, when the office received the request on `received`. Reading adopted: the failure of the attempt or
    the end of the seven days without a summons is enough; the words *e, comunque,* could also be read as asking for both. Whether
    talks that have not ended within their twenty days have failed is an input.
    [L:1966:604 art. 7] «trasmette la convocazione al datore di lavoro e al lavoratore nel termine perentorio di sette giorni dalla ricezione
    della richiesta» and «Se fallisce il tentativo di conciliazione e, comunque, decorso il termine di cui al comma 3, il datore di lavoro
    puo' comunicare il licenziamento al lavoratore.» -/
def mayDismissAfterProcedure (received day : Date) (summoned attemptFailed : Bool) : Bool :=
  attemptFailed || (!summoned && decide (plainExpiry received (.days 7) < day))

/-- Whether L. 604/1966 governs a dismissal at all, seen from its kind. [L:1966:604 art. 11] «La materia dei licenziamenti collettivi per
    riduzione di personale e' esclusa dalle disposizioni della presente legge.» -/
def individualRulesApply (collectiveForStaffCuts : Bool) : Bool := !collectiveForStaffCuts

end ItalianLaw.Labour.Dismissal
