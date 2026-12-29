import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Limitation, forfeiture and acquisition by possession

Periods of limitation, their course with suspension and interruption, presumptive periods, the civil
claim from a crime, *decadenza*, and *usucapione*. Text: Civil Code, artt. 1153–1167, 1310, 2934–2969;
L. 76/2016, art. 1. The computation of the last day is `Core.civilExpiry`.

    LEFT OUT L:2016:76 1: only the suspension between the parties of a civil union is taken from it
    LEFT OUT RD:1942:262 1164: possession under another right, which must first be changed into that of an owner
    LEFT OUT RD:1942:262 2942: suspension for minors, the interdicted and soldiers in war; used only in `yearsWithSuspension`
    LEFT OUT RD:1942:262 2957, 2958: from when the presumptive periods run, and that they run although supplies go on
-/

namespace ItalianLaw.Civil.Limitation

open ItalianLaw.Core

/-! ## Periods -/

/-- Rights with a period of their own, and the ordinary one. -/
inductive Right where
  | ordinary                    -- art. 2946
  | tort                        -- art. 2947
  | vehicleTort                 -- art. 2947
  | annuities                   -- art. 2948, 1
  | rent                        -- art. 2948, 3
  | interestAndPeriodic         -- art. 2948, 4
  | endOfEmployment             -- art. 2948, 5
  | companyRelations            -- art. 2949, company entered in the register
  | brokerCommission            -- art. 2950
  | carriage (outsideEurope : Bool)  -- art. 2951
  | insurancePremium            -- art. 2952
  | insurance                   -- art. 2952
  | lifeInsurance               -- art. 2952
  | nonUseOfServitude           -- art. 1073
  | nonUseOfUsufruct            -- art. 1014
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2946] «Salvi i casi in cui la legge dispone diversamente, i diritti si estinguono per prescrizione con il decorso di dieci anni»
    [RD:1942:262 art. 2947] «si prescrive in cinque anni dal giorno in cui il fatto si e' verificato. Per il
    risarcimento del danno prodotto dalla circolazione dei veicoli di ogni specie il diritto si prescrive
    in due anni.»
    [RD:1942:262 art. 2948] «Si prescrivono in cinque anni: 1) le annualita' delle rendite perpetue o
    vitalizie», «3) le pigioni delle case, i fitti dei beni rustici e ogni altro corrispettivo di locazioni»,
    «gli interessi e, in generale, tutto cio' che deve pagarsi periodicamente ad anno o in
    termini piu' brevi», «le indennita' spettanti per la cessazione del rapporto di lavoro»
    [RD:1942:262 art. 2949] «Si prescrivono in cinque anni i diritti che derivano dai rapporti sociali, se la
    societa' e' iscritta nel registro delle imprese.»
    [RD:1942:262 art. 2950] «Si prescrive in un anno il diritto del mediatore»
    [RD:1942:262 art. 2951] «Si prescrivono in un anno i diritti derivanti dal contratto di spedizione e dal contratto
    di trasporto. La prescrizione si compie con il decorso di diciotto mesi se il trasporto ha
    inizio o termine fuori d'Europa.»
    [RD:1942:262 art. 2952] «si prescrive in un anno dalle singole scadenze», «si prescrivono in due anni
    dal giorno in cui si e' verificato il fatto su cui il diritto si fonda, ad esclusione del contratto di
    assicurazione sulla vita i cui diritti si prescrivono in dieci anni»
    [RD:1942:262 art. 1073] «quando non se ne usa per venti anni»
    [RD:1942:262 art. 1014] «non uso durato per venti anni»
    Also five years, and not listed: bearer bonds of the State and maintenance pensions (art. 2948, 1-bis and 2).
    Not modelled: for insurance of civil liability the time runs from the claim of the injured person and stands
    still after the insurer was told of it (art. 2952). -/
def Right.months : Right → Nat
  | .ordinary | .lifeInsurance => 120
  | .tort | .annuities | .rent | .interestAndPeriodic | .endOfEmployment | .companyRelations => 60
  | .vehicleTort | .insurance => 24
  | .brokerCommission | .insurancePremium => 12
  | .carriage outsideEurope => if outsideEurope then 18 else 12
  | .nonUseOfServitude | .nonUseOfUsufruct => 240

/-- Last day of the period that starts on `start`, without suspension or interruption. -/
def Right.expiry (r : Right) (start : Date) : Date := civilExpiry start (.months r.months)

/-- [RD:1942:262 art. 2953] «I diritti per i quali la legge stabilisce una prescrizione piu' breve di dieci
    anni, quando riguardo ad essi e' intervenuta sentenza di condanna passata in giudicato, si prescrivono
    con il decorso di dieci anni.» -/
def monthsAfterJudgment (r : Right) : Nat := if r.months < 120 then 120 else r.months

/-- A final judgment makes all shorter periods equal, never shortens any, and leaves the long ones. -/
theorem judgment_lifts_to_ten_years (r : Right) :
    r.months ≤ monthsAfterJudgment r ∧ 120 ≤ monthsAfterJudgment r ∧
    (monthsAfterJudgment r = r.months ↔ 120 ≤ r.months) := by
  unfold monthsAfterJudgment; split <;> omega

/-- Two road accidents, on 28 February and 1 March 2024. The first claim ends on 28 February 2026, a
    Saturday, which is no holiday; the second would end on Sunday 1 March and ends on the Monday. -/
theorem road_accident_example :
    Right.vehicleTort.expiry ⟨2024, 2, 28⟩ = ⟨2026, 2, 28⟩ ∧
    Right.vehicleTort.expiry ⟨2024, 3, 1⟩ = ⟨2026, 3, 2⟩ := by decide

/-! ## The civil claim from a crime -/

/-- How the criminal side ended, in months from the fact. -/
inductive CriminalEnd where
  | open_
  /-- Final judgment, or the crime extinguished otherwise than by limitation. -/
  | endedAt (month : Nat)
  deriving DecidableEq, Repr

/-- Months from the fact at which the claim for damages is barred. `crime` is the limitation of the crime,
    if the fact is one. [RD:1942:262 art. 2947] «se il fatto e' considerato dalla legge come reato e per il
    reato e' stabilita una prescrizione piu' lunga, questa si applica anche all'azione civile. Tuttavia,
    se il reato e' estinto per causa diversa dalla prescrizione o e' intervenuta sentenza irrevocabile nel
    giudizio penale, il diritto al risarcimento del danno si prescrive nei termini indicati dai primi due
    commi, con decorrenza dalla data di estinzione del reato o dalla data in cui la sentenza e' divenuta
    irrevocabile.»
    Reading adopted: the new starting day holds also where the limitation of the crime is not longer than the civil
    one, since the last sentence does not repeat that condition. Acts that interrupt are not counted. A conviction to pay damages falls under art. 2953 and is left out. -/
def damagesBarredAt (vehicle : Bool) (crime : Option Nat) (e : CriminalEnd) : Nat :=
  let base := if vehicle then Right.vehicleTort.months else Right.tort.months
  match crime with
  | none => base
  | some c =>
    match e with
    | .open_ => max base c
    | .endedAt m => m + base

/-- The link with the crime never shortens the claim below the civil period. -/
theorem crime_never_shortens (v : Bool) (c : Option Nat) (e : CriminalEnd) :
    damagesBarredAt v none .open_ ≤ damagesBarredAt v c e := by
  cases c <;> cases e <;> simp only [damagesBarredAt] <;> omega

/-- FINDING: a quick end of the criminal case takes time away from the victim. The claim is barred
    earlier than if nobody had been tried whenever the end comes before the difference between the two
    periods: with a crime of six years on the road (72 months against 24), any final judgment in the
    first four years. -/
theorem early_judgment_shortens_the_claim (v : Bool) (c m : Nat) :
    damagesBarredAt v (some c) (.endedAt m) < damagesBarredAt v (some c) .open_ ↔
      m + damagesBarredAt v none .open_ < c := by
  simp only [damagesBarredAt]; omega

theorem early_judgment_example :
    damagesBarredAt true (some 72) .open_ = 72 ∧ damagesBarredAt true (some 72) (.endedAt 12) = 36 := by
  decide

/-! ## Presumptive periods -/

inductive PresumptiveClaim where
  | innkeeper                 -- art. 2954
  | teacher (byLongTerm : Bool)
  | wages (byLongTerm : Bool)
  | boardingSchool | bailiff | merchantToNonTrader | pharmacist   -- art. 2955
  | professional | notary     -- art. 2956
  deriving DecidableEq, Repr

/-- `byLongTerm`: for periods longer than a month.
    [RD:1942:262 art. 2954] «Si prescrive in sei mesi il diritto degli albergatori e degli osti»
    [RD:1942:262 art. 2955] «Si prescrive in un anno il diritto: 1) degli insegnanti, per la retribuzione
    delle lezioni che impartiscono a mesi o a giorni o a ore; 2) dei prestatori di lavoro, per le
    retribuzioni corrisposte a periodi non superiori al mese», «dei commercianti, per il prezzo delle merci
    vendute a chi non ne fa commercio»
    [RD:1942:262 art. 2956] «Si prescrive in tre anni il diritto: 1) dei prestatori di lavoro, per le
    retribuzioni corrisposte a periodi superiori al mese», «dei professionisti, per il compenso dell'opera
    prestata», «3) dei notai, per gli atti del loro ministero; 4) degli insegnanti, per la retribuzione delle lezioni
    impartite a tempo piu' lungo di un mese». For wages the Constitutional Court (judgment 63/1966) stopped the time from running during
    the employment. -/
def PresumptiveClaim.months : PresumptiveClaim → Nat
  | .innkeeper => 6
  | .teacher long | .wages long => if long then 36 else 12
  | .boardingSchool | .bailiff | .merchantToNonTrader | .pharmacist => 12
  | .professional | .notary => 36

/-- What happens to a claim when limitation is pleaded. -/
structure Defence where
  pleaded : Bool
  /-- The ordinary or special period of extinction has passed. -/
  extinguished : Bool
  /-- The presumptive period has passed. -/
  presumedPaid : Bool
  /-- The debtor admitted in court that the debt was not discharged. -/
  admitted : Bool
  /-- He was put on his oath: whether he swore that the debt was discharged. -/
  oath : Option Bool
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2938] «Il giudice non puo' rilevare d'ufficio la prescrizione non opposta.»
    [RD:1942:262 art. 2959] «L'eccezione e' rigettata, se chi oppone la prescrizione nei casi indicati dagli
    articoli 2954, 2955 e 2956 ha comunque ammesso in giudizio che l'obbligazione non e' stata estinta.»
    [RD:1942:262 art. 2960] «puo' deferire all'altra parte il giuramento per accertare se si e' verificata
    l'estinzione del debito»
    Who refuses the oath loses on the point: [RD:1940:1443 art. 239] «soccombe rispetto alla domanda o al punto di
    fatto relativamente al quale il giuramento e' stato ammesso». -/
def Defence.defeatsClaim (d : Defence) : Bool :=
  d.pleaded && (d.extinguished || (d.presumedPaid && !d.admitted && d.oath != some false))

/-- The two kinds of limitation part on honesty: who admits that he has not paid loses the presumptive
    defence and keeps the ordinary one. -/
theorem admission_defeats_only_the_presumption (d : Defence) (h : d.admitted = true) :
    d.defeatsClaim = (d.pleaded && d.extinguished) := by
  simp [Defence.defeatsClaim, h]

/-! ## The course of the time -/

/-- What happens while the time runs, in days. A year is reckoned here as so many days; the calendar
    rule for a whole period without incidents is `civilExpiry`. -/
inductive Phase where
  | running (days : Nat)
  /-- A ground of art. 2941 or 2942. -/
  | suspended (days : Nat)
  /-- An act that puts the debtor in default, such as a written demand. -/
  | demand
  /-- The debtor acknowledges the right. -/
  | acknowledgment
  /-- A suit, of so many days, ended by a final judgment. -/
  | suitDecided (days : Nat)
  /-- A suit that was extinguished without a judgment. -/
  | suitExtinguished (days : Nat)
  deriving DecidableEq, Repr

/-- One step from the days already run; `none`: the right is barred.
    [RD:1942:262 art. 2943] «da ogni altro atto che valga a costituire in mora il debitore»
    [RD:1942:262 art. 2944] «La prescrizione e' interrotta dal riconoscimento del diritto»
    [RD:1942:262 art. 2945] «Per effetto dell'interruzione s'inizia un nuovo periodo di prescrizione.», «la
    prescrizione non corre fino al momento in cui passa in giudicato la sentenza che definisce il giudizio.
    Se il processo si estingue, rimane fermo l'effetto interruttivo e il nuovo periodo di prescrizione
    comincia dalla data dell'atto interruttivo.»
    [RD:1942:262 art. 2962] «la prescrizione si verifica quando e' compiuto l'ultimo giorno del termine»
    After a judgment that orders payment the new period can be longer (`monthsAfterJudgment`). Arbitration is not
    modelled. -/
def step (period run : Nat) : Phase → Option Nat
  | .running d => if run + d < period then some (run + d) else none
  | .suspended _ => some run
  | .demand | .acknowledgment => some 0
  | .suitDecided _ => some 0
  | .suitExtinguished d => if d < period then some d else none

/-- Days run after a course of events, `none` if the right was barred on the way. -/
def course (period : Nat) : Nat → List Phase → Option Nat
  | run, [] => some run
  | run, p :: ps => (step period run p).bind fun r => course period r ps

/-- Calendar days of a phase. -/
def Phase.days : Phase → Nat
  | .running d | .suspended d | .suitDecided d | .suitExtinguished d => d
  | .demand | .acknowledgment => 0

theorem course_append (period run : Nat) (ps qs : List Phase) :
    course period run (ps ++ qs) = (course period run ps).bind fun r => course period r qs := by
  induction ps generalizing run with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.cons_append, course]
      cases step period run p with
      | none => rfl
      | some r => exact ih r

/-- Once barred, a right does not come back: no later demand or suit helps. -/
theorem barred_stays_barred (period run : Nat) (ps qs : List Phase)
    (h : course period run ps = none) : course period run (ps ++ qs) = none := by
  rw [course_append, h]; rfl

/-- A suspension of any length can be cut out of the course. -/
theorem suspension_leaves_no_trace (period run d : Nat) (ps qs : List Phase) :
    course period run (ps ++ .suspended d :: qs) = course period run (ps ++ qs) := by
  simp [course_append, course, step]

/-- A demand made in time makes all that went before irrelevant. -/
theorem demand_starts_afresh (period run : Nat) (ps qs : List Phase)
    (h : (course period run ps).isSome = true) :
    course period run (ps ++ .demand :: qs) = course period 0 qs := by
  rw [course_append]
  cases k : course period run ps with
  | none => simp [k] at h
  | some r => simp [course, step]

/-- *Decadenza*: only the calendar counts, as long as nothing has prevented it (`forfeiturePrevented`). [RD:1942:262 art. 2964] «non si applicano le norme relative
    all'interruzione della prescrizione. Del pari non si applicano le norme che si riferiscono alla
    sospensione, salvo che sia disposto altrimenti.» -/
def withinForfeitureTerm (period : Nat) (ps : List Phase) : Bool :=
  decide ((ps.map Phase.days).sum < period)

/-- Whether the forfeiture was prevented; the right is then subject to limitation only (art. 2967).
    `actDone`: the act that the law or the contract asks for was done in time.
    [RD:1942:262 art. 2966] «La decadenza non e' impedita se non dal compimento dell'atto previsto dalla legge o dal
    contratto. Tuttavia, se si tratta di un termine stabilito dal contratto o da una norma di legge relativa a
    diritti disponibili, la decadenza puo' essere anche impedita dal riconoscimento del diritto» -/
def forfeiturePrevented (actDone contractualOrDisposable acknowledged : Bool) : Bool :=
  actDone || (contractualOrDisposable && acknowledged)

private theorem alive_of_calendar (period run : Nat) (ps : List Phase)
    (h : run + (ps.map Phase.days).sum < period) : (course period run ps).isSome = true := by
  induction ps generalizing run with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons] at h
      cases p <;> simp only [Phase.days] at h
      · next d =>
          have : run + d < period := by omega
          simp only [course, step, this, ite_true, Option.bind_some]; exact ih _ (by omega)
      · simp only [course, step, Option.bind_some]; exact ih _ (by omega)
      · simp only [course, step, Option.bind_some]; exact ih _ (by omega)
      · simp only [course, step, Option.bind_some]; exact ih _ (by omega)
      · simp only [course, step, Option.bind_some]; exact ih _ (by omega)
      · next d =>
          have : d < period := by omega
          simp only [course, step, this, ite_true, Option.bind_some]; exact ih _ (by omega)

/-- For the same length limitation is always the milder of the two: a right still within a term of
    forfeiture could not have been barred by limitation, whatever happened. -/
theorem forfeiture_is_stricter (period : Nat) (ps : List Phase)
    (h : withinForfeitureTerm period ps = true) : (course period 0 ps).isSome = true := by
  apply alive_of_calendar
  simpa [withinForfeitureTerm] using h

/-- A suit that dies protects only from its first day: if it lasted as long as the period, the right is
    lost while the suit was pending, where a judgment on the same day would have given a new period. -/
theorem extinguished_suit_bars_backwards (period run d : Nat) (h : period ≤ d) :
    course period run [.suitExtinguished d] = none ∧ course period run [.suitDecided d] = some 0 := by
  have : ¬ d < period := by omega
  simp [course, step, this]

/-! ### Joint debtors -/

/-- The course as it counts for one joint debtor: a suspension that concerns another debtor is for him
    ordinary time, and so is an acknowledgment by another debtor, while interruptions by the creditor hold for all.
    [RD:1942:262 art. 1310] «Gli atti con i quali il creditore interrompe la prescrizione contro uno dei
    debitori in solido», «hanno effetto riguardo agli altri debitori», «La sospensione della prescrizione
    nei rapporti di uno dei debitori o di uno dei creditori in solido non ha effetto riguardo agli altri.»
    [RD:1942:262 art. 1309] «Il riconoscimento del debito fatto da uno dei debitori in solido non ha effetto riguardo
    agli altri»
    Reading adopted: of a suit against one debtor the others feel the whole effect on limitation, also that the time
    stands still until the judgment. -/
def viewOf (debtor : Nat) (events : List (Nat × Phase)) : List Phase :=
  events.map fun e => match e with
    | (i, .suspended d) => if i = debtor then .suspended d else .running d
    | (i, .acknowledgment) => if i = debtor then .acknowledgment else .running 0
    | (_, p) => p

/-- Joint debtors can fare differently only through suspensions and acknowledgments. -/
theorem joint_debtors_share_the_course (events : List (Nat × Phase)) (a b : Nat)
    (h : ∀ i d, (i, Phase.suspended d) ∉ events) (h' : ∀ i, (i, Phase.acknowledgment) ∉ events) :
    viewOf a events = viewOf b events := by
  unfold viewOf
  apply List.map_congr_left
  rintro ⟨i, p⟩ hm
  cases p with
  | suspended d => exact absurd hm (h i d)
  | acknowledgment => exact absurd hm (h' i)
  | _ => rfl

/-! ## Grounds of suspension -/

inductive Relation where
  | spouses | civilUnion | cohabitants
  | parentAndChild | guardianAndWard | curatorAndAssisted
  | heirAndInventoriedEstate | administratorAndOwner
  /-- This and the next three only for the actions of liability against the directors, while in office; in the
      general partnership too the judgment speaks of its directors. -/
  | legalPersonAndDirectors | limitedPartnershipAndDirectors | generalPartnershipAndPartners
  | unrecognisedAssociationAndDirectors
  | fraudulentlyConcealedDebt
  | engaged | siblings
  deriving DecidableEq, Repr

/-- Where the suspension comes from. -/
inductive Basis where
  | code
  | specialLaw
  /-- Judgment of the Constitutional Court: number and year. -/
  | court (number year : Nat)
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2941] «La prescrizione rimane sospesa: 1) tra i coniugi», «3) tra il tutore e il minore
    o l'interdetto soggetti alla tutela, finche' non sia stato reso e approvato il conto finale, salvo quanto e'
    disposto dall'art. 387 per le azioni relative alla tutela», «tra le persone giuridiche e
    i loro amministratori, finche' sono in carica, per le azioni di responsabilita' contro di essi», «tra il
    debitore che ha dolosamente occultato l'esistenza del debito e il creditore, finche' il dolo non sia
    stato scoperto»; and the notes: «sentenza 14-24 luglio 1998, n. 322», «sentenza 2-11 dicembre 2015, n.
    262», «sentenza 21 maggio - 26 giugno 2025, n. 86», «sentenza 1 dicembre 2025 - 23 gennaio 2026, n.
    7»
    [L:2016:76 art. 1] «La prescrizione rimane sospesa tra le parti dell'unione civile.» -/
def Relation.suspends : Relation → Option Basis
  | .spouses | .parentAndChild | .guardianAndWard | .curatorAndAssisted | .heirAndInventoriedEstate
  | .administratorAndOwner | .legalPersonAndDirectors | .fraudulentlyConcealedDebt => some .code
  | .civilUnion => some .specialLaw
  | .limitedPartnershipAndDirectors => some (.court 322 1998)
  | .generalPartnershipAndPartners => some (.court 262 2015)
  | .unrecognisedAssociationAndDirectors => some (.court 86 2025)
  | .cohabitants => some (.court 7 2026)
  | .engaged | .siblings => none

def allRelations : List Relation :=
  [.spouses, .civilUnion, .cohabitants, .parentAndChild, .guardianAndWard, .curatorAndAssisted,
   .heirAndInventoriedEstate, .administratorAndOwner, .legalPersonAndDirectors,
   .limitedPartnershipAndDirectors, .generalPartnershipAndPartners, .unrecognisedAssociationAndDirectors,
   .fraudulentlyConcealedDebt, .engaged, .siblings]

/-- FINDING: the printed list of art. 2941 is not the law in force: five relations suspend limitation
    without standing in it, four by judgments of the Constitutional Court and one by a law that did not
    amend the article. -/
theorem list_of_2941_is_incomplete :
    (allRelations.filter fun r => (r.suspends.any fun b => b != .code)) =
      [.civilUnion, .cohabitants, .limitedPartnershipAndDirectors, .generalPartnershipAndPartners,
       .unrecognisedAssociationAndDirectors] := by decide

/-! ## Agreements on time -/

inductive TimeLimit where
  | limitation | forfeiture
  deriving DecidableEq, Repr

/-- Whether the parties may set or change the limit. [RD:1942:262 art. 2936] «E' nullo ogni patto diretto a
    modificare la disciplina legale della prescrizione.»
    [RD:1942:262 art. 2965] «E' nullo il patto con cui si stabiliscono termini di decadenza che rendono
    eccessivamente difficile a una delle parti l'esercizio del diritto.»
    [RD:1942:262 art. 2968] «Le parti non possono modificare la disciplina legale della decadenza», «se
    questa e' stabilita dalla legge in materia sottratta alla disponibilita' delle parti»; this is the case
    `disposable = false`. -/
def pactValid (t : TimeLimit) (disposable : Bool) (excessivelyDifficult : Finding) : Option Bool :=
  match t with
  | .limitation => some false
  | .forfeiture => if disposable then excessivelyDifficult.decide false true else some false

theorem limitation_is_not_for_the_parties (d : Bool) (f : Finding) :
    pactValid .limitation d f = some false ∧ pactValid .forfeiture true .denied = some true := ⟨rfl, rfl⟩

/-! ## Usucapione -/

inductive Thing where
  | immovable
  /-- Rural land with buildings, in a mountain municipality or of low income (art. 1159-bis). -/
  | smallFarm
  | universality
  | movable
  /-- Entered in a public register: ships, aircraft, motor vehicles (art. 2683). -/
  | registeredMovable
  deriving DecidableEq, Repr

structure Possession where
  thing : Thing
  goodFaith : Bool
  /-- A title fit to transfer the property, from somebody who was not the owner. -/
  title : Bool
  transcribed : Bool
  deriving DecidableEq, Repr

/-- Years of possession needed; zero: acquired at once. The shorter periods that need a registered title run from
    the registration, the others from the possession.
    [RD:1942:262 art. 1158] «in virtu' del possesso continuato per venti anni»
    [RD:1942:262 art. 1159] «ne compie l'usucapione in suo favore col decorso di dieci anni dalla data della
    trascrizione»
    [RD:1942:262 art. 1159-bis] «in virtu' del possesso continuato per quindici anni», «col decorso di
    cinque anni dalla data di trascrizione»
    [RD:1942:262 art. 1160] «in virtu' del possesso continuato per venti anni. Nel caso di acquisto in buona
    fede da chi non e' proprietario, in forza di titolo idoneo, l'usucapione si compie con il decorso di
    dieci anni.»
    [RD:1942:262 art. 1161] «continuato per dieci anni, qualora il possesso sia stato acquistato in buona
    fede. Se il possessore e' di mala fede, l'usucapione si compie con il decorso di venti anni.»
    [RD:1942:262 art. 1162] «col decorso di tre anni dalla data della trascrizione. Se non concorrono le
    condizioni previste dal comma precedente, l'usucapione si compie col decorso di dieci anni.»
    [RD:1942:262 art. 1153] «ne acquista la proprieta' mediante il possesso, purche' sia in buona fede al
    momento della consegna e sussista un titolo idoneo» -/
def Possession.years (p : Possession) : Nat :=
  let full := p.goodFaith && p.title && p.transcribed
  match p.thing with
  | .immovable => if full then 10 else 20
  | .smallFarm => if full then 5 else 15
  | .universality => if p.goodFaith && p.title then 10 else 20
  | .movable => if p.goodFaith then (if p.title then 0 else 10) else 20
  | .registeredMovable => if full then 3 else 10

/-- Good faith never lengthens the time, nor does a title or its registration; twenty years always
    suffice. -/
theorem merits_never_harm (p : Possession) :
    ({ p with goodFaith := true } : Possession).years ≤ p.years ∧
    ({ p with title := true } : Possession).years ≤ p.years ∧
    ({ p with transcribed := true } : Possession).years ≤ p.years ∧ p.years ≤ 20 := by
  obtain ⟨t, g, i, r⟩ := p
  cases t <;> cases g <;> cases i <;> cases r <;> decide

/-- FINDING: in bad faith a car is acquired in ten years and a bicycle in twenty: the second paragraph of
    art. 1162 has one period for whoever lacks a condition of the first, good faith included, while
    art. 1161 doubles the time for bad faith. -/
theorem thief_of_a_registered_thing_is_favoured (title transcribed : Bool) :
    (Possession.mk .registeredMovable false title transcribed).years = 10 ∧
    (Possession.mk .movable false title transcribed).years = 20 := by
  cases title <;> cases transcribed <;> decide

/-- Years to acquire against an owner for whom time was suspended for `s` years under art. 2942 (a minor without
    a representative). For immovables `p` is the possession of a *terzo possessore*, a term that art. 1166 does not
    define; with a registered title and good faith he can use either road.
    [RD:1942:262 art. 1166] «Nell'usucapione ventennale non hanno luogo, riguardo al terzo possessore di un
    immobile o di un diritto reale sopra un immobile, ne' l'impedimento derivante da condizione o da
    termine, ne' le cause di sospensione indicate dall'art. 2942.»
    [RD:1942:262 art. 1165] «Le disposizioni generali sulla prescrizione, quelle relative alle cause di sospensione e
    d'interruzione e al computo dei termini si osservano, in quanto applicabili, rispetto all'usucapione.»
    The suspension therefore works in the shorter periods for immovables, and in all periods for movables. -/
def yearsWithSuspension (p : Possession) (s : Nat) : Nat :=
  match p.thing with
  | .immovable | .smallFarm => min 20 (p.years + s)
  | _ => if p.years = 0 then 0 else p.years + s

/-- A suspension of ten years or more takes from the buyer in good faith his whole advantage over a third
    possessor with neither title nor good faith; a shorter one leaves him the rest. -/
theorem suspension_eats_good_faith (s : Nat) :
    let buyer : Possession := ⟨.immovable, true, true, true⟩
    let usurper : Possession := ⟨.immovable, false, false, false⟩
    yearsWithSuspension usurper s = 20 ∧
    (yearsWithSuspension buyer s = yearsWithSuspension usurper s ↔ 10 ≤ s) := by
  simp only [yearsWithSuspension, Possession.years]
  constructor
  · simp
  · simp; omega

/-- [RD:1942:262 art. 1163] «Il possesso acquistato in modo violento o clandestino non giova per
    l'usucapione se non dal momento in cui la violenza o la clandestinita' e' cessata.»
    [RD:1942:262 art. 1167] «L'usucapione e' interrotta quando il possessore e' stato privato del possesso
    per oltre un anno. L'interruzione si ha come non avvenuta se e' stata proposta l'azione diretta a
    ricuperare il possesso e questo e' stato ricuperato.» -/
def usefulFrom (acquired : Date) (viceCeased : Option Date) : Date :=
  match viceCeased with
  | none => acquired
  | some d => Date.max acquired d

def interruptedByLoss (lost regained : Date) (recoveredByAction : Bool) : Bool :=
  decide (lost.addYears 1 < regained) && !recoveredByAction

/-- A dispossession of a year or less, or one undone by an action, leaves the possession continuous. -/
theorem short_loss_does_not_interrupt (l r : Date) (a : Bool) (h : r ≤ l.addYears 1 ∨ a = true) :
    interruptedByLoss l r a = false := by
  rcases h with h | h
  · have : ¬ l.addYears 1 < r := by
      intro k
      have h1 : (l.addYears 1).toEpochDays < r.toEpochDays := k
      have h2 : r.toEpochDays ≤ (l.addYears 1).toEpochDays := h
      omega
    simp [interruptedByLoss, this]
  · simp [interruptedByLoss, h]

end ItalianLaw.Civil.Limitation
