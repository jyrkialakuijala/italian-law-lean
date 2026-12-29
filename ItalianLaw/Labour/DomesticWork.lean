import ItalianLaw.Core.OpenTexture
import ItalianLaw.Labour.Contracts

/-!
# Domestic work

Trial, pay, rest, leave, notice and the end of the relation of those who work for the life of a family.
Text: L. 2 April 1958, n. 339; Civil Code, artt. 2240–2246.

Two regimes stand side by side: the act for continuous and prevalent work of at least four hours a day for the same
employer, the chapter of the Code for the rest and for what the act does not provide.

COVERS L:1958:339 1-21
COVERS RD:1942:262 2240-2246
LEFT OUT L:1958:339 2: notice of the hiring to the placement office, whose later rules on notices are not modelled here, and the ban on mediators
LEFT OUT L:1958:339 3: documents the worker shows when hired
LEFT OUT L:1958:339 5, 6, 8: diligence of the worker, a healthy room and food, time for civil and religious duties, rest by day; no term or amount
LEFT OUT L:1958:339 11, 12, 13, 14: central and provincial commissions, whose tariffs for board and lodging are inputs
LEFT OUT L:1958:339 19: refers for the thirteenth month to L. 940/1953, which was repealed in 2010; whether the month is still due by law these texts do not say
LEFT OUT L:1958:339 17: the old seniority indemnity, replaced by the severance pay of art. 2120 of the Code (`severance_always_due`)
LEFT OUT RD:1942:262 2245: as art. 17 of the act
LEFT OUT L:1958:339 20: seniority before May 1958
LEFT OUT RD:1942:262 2242: contributions to social insurance
LEFT OUT L:1958:339 21: other rules on domestic work stay in force for what the act does not provide
LEFT OUT DLGS:2003:66 2, 7, 9, 10, 19: excepted sectors, derogations by collective agreements and shifts, in Labour/WorkingTime
LEFT OUT DLGS:2022:104 1: other relations that the decree reaches or excludes
LEFT OUT DLGS:2022:104 7: shorter trials of collective agreements and trials in contracts for a fixed term, in Labour/Trial
LEFT OUT RD:1942:262 2120: how the pay is made up, in Labour/Contracts
LEFT OUT L:1982:297 4: seafarers, firms in crisis, public employees and other indemnities at the end of the relation

Dismissal needs notice only and no reason: `Labour.Dismissal`, `Relation.needs` and `Relation.inCategory`. The act does not
say in what form a contract is made or a dismissal given. Whether an agreed trial must be in writing, as art. 2096 of the
Code wants for work in a firm, is left open (see `Labour.Trial`). Maternity and paternity leave: D.Lgs. 151/2001, art. 62.
-/

namespace ItalianLaw.Labour.DomesticWork

open ItalianLaw.Core

/-! ## Which rules -/

/-- Facts of the work. -/
structure Service where
  /-- [L:1958:339 art. 1] «prestano a qualsiasi titolo la loro opera per il funzionamento della vita familiare» -/
  forFamilyLife : Bool
  continuous : Bool
  prevalent : Bool
  /-- Minutes a day for this employer. -/
  minutesPerDay : Nat
  deriving DecidableEq, Repr

inductive Regime where
  | act1958 | civilCode
  deriving DecidableEq, Repr

/-- Rules that govern the relation; `none` if the work is not domestic. How the hours of a week with unequal days are
    counted the text does not say. [L:1958:339 art. 1] «prestano la loro opera, continuativa e prevalente, di almeno 4 ore
    giornaliere presso lo stesso datore di lavoro».
    [RD:1942:262 art. 2240] «Il rapporto di lavoro che ha per oggetto la prestazione di servizi di carattere domestico e'
    regolato dalle disposizioni di questo capo» -/
def Service.regime (s : Service) : Option Regime :=
  if !s.forFamilyLife then none
  else if s.continuous && s.prevalent && decide (240 ≤ s.minutesPerDay) then some .act1958
  else some .civilCode

/-- Four hours a day are enough for the act; a minute less leaves the worker to the Code. -/
theorem four_hours :
    (Service.mk true true true 240).regime = some .act1958 ∧
    (Service.mk true true true 239).regime = some .civilCode := by decide

/-- Every domestic worker is under one of the two regimes. -/
theorem domestic_has_regime (s : Service) (h : s.forFamilyLife = true) : s.regime ≠ none := by
  unfold Service.regime
  simp only [h, Bool.not_true, Bool.false_eq_true, ite_false]
  split <;> simp

/-- Kind of duties. [L:1958:339 art. 5] «con mansioni impiegatizie (precettori, istitutori, governanti, bambinaie diplomate,
    maggiordomi, dame di compagnia)», «I prestatori d'opera manuale specializzata o generica (cuochi, giardinieri, balie,
    guardarobiere, bambinaie comuni, cameriere, domestiche tuttofare, custodi, portieri privati, personale di fatica,
    stallieri, lavandaie)» -/
inductive Duties where
  | clerical | manual
  deriving DecidableEq, Repr

/-- Whether a term agreed to the worker's advantage governs: `law` is what the law gives, `agreed` what the contract gives,
    in the same unit and such that more is better for the worker. Less than the law does not govern.
    [RD:1942:262 art. 2240] «e, in quanto piu' favorevoli al prestatore di lavoro, dalla convenzione e dagli usi» -/
def due (law agreed : Nat) : Nat := max law agreed

theorem agreement_never_lowers (law agreed : Nat) : law ≤ due law agreed ∧ (law ≤ agreed → due law agreed = agreed) :=
  ⟨Nat.le_max_left _ _, Nat.max_eq_right⟩

/-! ## Hiring and trial -/

/-- Whether a worker may be hired; for a minor the declaration must be written, endorsed by the mayor and consent to living
    with the family. Reading adopted: the duty falls on the hiring of any minor under the act, also one who will not live
    with the family, because the text makes no exception. What a hiring without it is worth the text does not say.
    [L:1958:339 art. 4] «dovra' farsi rilasciare, da chi esercita la patria potesta', una dichiarazione scritta e vidimata
    dal sindaco del Comune di residenza del lavoratore, in cui si consente al minorenne di convivere presso la famiglia» -/
def hiringRegular (minor writtenConsent endorsedByMayor : Bool) : Bool := !minor || (writtenConsent && endorsedByMayor)

/-- [L:1958:339 art. 4] «In caso di licenziamento il datore di lavoro e' obbligato a darne preventiva comunicazione a chi
    esercita la patria potesta'.» -/
def dismissalToldToParent (minor : Bool) : Bool := minor

/-- Length agreed for the trial: up to a day of the calendar or for a number of consecutive working days. -/
inductive TrialLength where
  | until (hired lastDay : Date)
  | workingDays (n : Nat)
  /-- Agreed in months, without days. -/
  | months (n : Nat)

/-- Whether the length of a trial in a contract for an indefinite time is within the act; for a fixed term the later decree
    sets further limits (`Trial.longestFixedTermTrial`); `none` where the text does not decide: a clerical trial counted in working
    days, a manual one counted by the calendar, and a clerical trial that ends on the same day of the next month, which is
    longer than a month if the day of hiring counts and exactly a month if it does not.
    Reading adopted: these limits hold beside the later general one of six months, [DLGS:2022:104 art. 7] «non puo' essere
    superiore a sei mesi», which also reaches [DLGS:2022:104 art. 1] «domestici, fatta eccezione per le previsioni di cui agli
    articoli 10 e 11» and says nothing of the shorter limits of special acts; the other reading is that it replaced them.
    [L:1958:339 art. 5] «sono soggetti ad un periodo di prova, regolarmente retribuito, che non puo' essere superiore ad un
    mese», «della durata massima di otto giorni lavorativi consecutivi» -/
def trialWithinAct : Duties → TrialLength → Option Bool
  | .clerical, .until hired last =>
      if last < hired.addMonths 1 then some true else if hired.addMonths 1 < last then some false else none
  | .clerical, .months n => some (decide (n ≤ 1))
  | .manual, .workingDays n => some (decide (n ≤ 8))
  | _, _ => none

theorem trial_limits :
    trialWithinAct .manual (.workingDays 8) = some true ∧ trialWithinAct .manual (.workingDays 9) = some false ∧
    trialWithinAct .clerical (.until ⟨2026, 3, 10⟩ ⟨2026, 4, 9⟩) = some true ∧
    trialWithinAct .clerical (.months 1) = some true ∧ trialWithinAct .clerical (.months 2) = some false ∧
    trialWithinAct .clerical (.until ⟨2026, 3, 10⟩ ⟨2026, 4, 10⟩) = none ∧
    trialWithinAct .clerical (.until ⟨2026, 3, 10⟩ ⟨2026, 4, 11⟩) = some false := by decide

/-- Whether a trial runs on day `day` of the relation (the first is 1) with no word about it in the contract. Under the act
    the worker is subject to a trial, but its length is only given as a maximum: `none`.
    [RD:1942:262 art. 2241] «Il patto di prova si presume per i primi otto giorni.» The presumption: whether it can be
    rebutted, and by what, the article does not say. -/
def silentTrial (r : Regime) (day : Nat) : Option Bool :=
  match r with
  | .civilCode => some (decide (day ≤ 8))
  | .act1958 => none

/-- [L:1958:339 art. 5] «Durante il periodo di prova ciascuna delle parti puo' recedere dal contratto senza obbligo di
    preavviso o di indennita'. Il lavoratore, che ha superato il periodo di prova senza aver ricevuto disdetta, s'intende
    automaticamente confermato.» -/
def confirmed (trialOver noticeGivenBefore : Bool) : Bool := trialOver && !noticeGivenBefore

/-! ## Pay, board and rest -/

/-- Interval in months between payments under the act. [L:1958:339 art. 6] «corrispondere puntualmente al lavoratore la
    remunerazione alle condizioni stabilite e comunque a periodi di tempo non superiori al mese» -/
def payIntervalStands (months : Nat) : Bool := decide (months ≤ 1)

/-- What a worker living with the family is owed. [RD:1942:262 art. 2242] «ha diritto, oltre alla retribuzione in danaro, al
    vitto, all'alloggio e, per le infermita' di breve durata, alla cura e all'assistenza medica» -/
inductive InKind where
  | board | lodging | careInShortIllness
  deriving DecidableEq, Repr

def owedInKind (livesWithFamily : Bool) : List InKind :=
  if livesWithFamily then [.board, .lodging, .careInShortIllness] else []

/-- Weekly rest agreed in a contract for every week. -/
inductive WeeklyRest where
  | wholeDay
  | twoHalfDays (oneOnSunday : Bool)
  | less
  deriving DecidableEq, Repr

/-- Whether the weekly rest satisfies the act. Sunday is only the rule for a whole day.
    [L:1958:339 art. 7] «un riposo settimanale di una giornata intera, di regola coincidente con la domenica, o di due mezze
    giornate, una delle quali coincidente con la domenica» -/
def WeeklyRest.withinAct : WeeklyRest → Bool
  | .wholeDay => true
  | .twoHalfDays sunday => sunday
  | .less => false

/-- Whether it stands today, for a relation under the act; for the others art. 2243 of the Code gives a weekly rest
    [RD:1942:262 art. 2243] «secondo gli usi». The later decree on working time wants [DLGS:2003:66 art. 9] «ventiquattro ore consecutive»,
    applies [DLGS:2003:66 art. 2] «a tutti i settori di attivita' pubblici e privati con le uniche eccezioni» it lists, among
    which domestic work is not, and says [DLGS:2003:66 art. 19] «sono abrogate tutte le disposizioni legislative e
    regolamentari nella materia disciplinata dal decreto legislativo medesimo, salve le disposizioni espressamente
    richiamate». Whether a relation inside a family is such a sector and two half days are therefore no longer enough, the
    texts do not say: `none`. -/
def WeeklyRest.stands : WeeklyRest → Option Bool
  | .wholeDay => some true
  | .twoHalfDays true => none
  | .twoHalfDays false => some false
  | .less => some false

/-- What fails the act never stands today. -/
theorem weekly_rest_needs_act (w : WeeklyRest) (h : w.withinAct = false) : w.stands = some false := by
  cases w with
  | wholeDay => cases h
  | twoHalfDays s => cases s with | true => cases h | false => rfl
  | less => rfl

/-- Consecutive hours of rest at night, for a relation under the act. Eight are the least of the act; from eleven the rule of the later decree is satisfied
    too; between the two the texts do not decide, for the reason given at `WeeklyRest.stands`.
    [L:1958:339 art. 8] «non meno di 8 ore, consecutive di riposo notturno. In caso di necessarie prestazioni notturne spetta
    un adeguato riposo compensativo durante il giorno.» [DLGS:2003:66 art. 7] «undici ore di riposo consecutivo ogni
    ventiquattro ore» -/
def nightRestStands (hours : Nat) : Option Bool :=
  if hours < 8 then some false else if 11 ≤ hours then some true else none

/-- Hours of paid leave on a holiday that falls in the week, out of the hours of a normal day, in half hours.
    [L:1958:339 art. 9] «Nelle giornate festive infrasettimanali spetta al lavoratore un permesso di mezza giornata senza,
    alcuna decurtazione della normale retribuzione.» -/
def holidayLeaveHalfHours (hoursPerDay : Nat) : Nat := hoursPerDay

/-! ## Yearly leave -/

/-- Seniority strictly above five years on `day`. -/
def aboveYears (n : Nat) (hired day : Date) : Bool := decide (hired.addYears n < day)

/-- Seniority of `n` years reached on `day`. -/
def reachedYears (n : Nat) (hired day : Date) : Bool := decide (hired.addYears n ≤ day)

/-- Days of leave a year of the act alone. [L:1958:339 art. 10] «a quindici giorni consecutivi fino a cinque anni di
    anzianita'; a venticinque giorni consecutivi per anzianita' superiore», «a quindici giorni consecutivi fino a cinque anni
    di anzianita'; a venti giorni per anzianita' superiore» -/
def leaveByAct (d : Duties) (aboveFiveYears : Bool) : Nat :=
  match d, aboveFiveYears with
  | _, false => 15
  | .clerical, true => 25
  | .manual, true => 20

/-- Days of leave of the Code alone. [RD:1942:262 art. 2243] «un periodo di ferie retribuito, che non puo' essere inferiore a
    otto giorni». The words that made it wait for a year of service were struck out: [RD:1942:262 art. 2243] «limitatamente
    all'inciso "dopo un anno di ininterrotto servizio"». -/
def leaveByCode : Nat := 8

/-- Days of leave due a year. Reading adopted: the decree on working time also reaches domestic workers, whom it does not name
    among [DLGS:2003:66 art. 2] «le uniche eccezioni»; the other reading, that a family is no sector of activity, would leave
    `leaveByAct` and `leaveByCode`. [DLGS:2003:66 art. 10] «ha diritto ad un periodo annuale di ferie retribuite non inferiore
    a quattro settimane» -/
def leaveDays (r : Regime) (d : Duties) (aboveFiveYears : Bool) : Nat :=
  max 28 (match r with
    | .act1958 => leaveByAct d aboveFiveYears
    | .civilCode => leaveByCode)

/-- FINDING: by the reading of `leaveDays`, with the four weeks of the decree none of the numbers of the act and of the Code
    has any effect left: neither duties nor seniority nor hours a day change the leave. -/
theorem old_numbers_have_no_effect (r : Regime) (d : Duties) (a : Bool) : leaveDays r d a = 28 := by
  cases r <;> cases d <;> cases a <;> rfl

/-- Leave owed when the relation ends within the year, in twelfths of a day; the text gives no rounding of a part of a day.
    [L:1958:339 art. 10] «spettano tanti giorni di ferie quanti ne risultano in proporzione al numero dei mesi di anzianita'
    considerando le frazioni di quindici giorni come mese intero» and «In caso di licenziamento - comunque avvenuto - o di
    dimissioni». Reading adopted: a fraction above fifteen days counts as a month too. -/
def proportionalLeaveTwelfths (yearly months extraDays : Nat) : Nat := yearly * Contracts.serviceMonths months extraDays

theorem half_month_counts (yearly months : Nat) :
    proportionalLeaveTwelfths yearly months 15 = yearly * (months + 1) ∧
    proportionalLeaveTwelfths yearly months 14 = yearly * months := by
  simp [proportionalLeaveTwelfths, Contracts.serviceMonths]

/-- Whether pay for board and lodging is added during leave. [L:1958:339 art. 10] «ove non usufruisca durante tale periodo di
    dette corresponsioni - un compenso sostitutivo» -/
def leaveBoardMoneyDue (hasBoardAndLodging keepsItOnLeave : Bool) : Bool := hasBoardAndLodging && !keepsItOnLeave

/-- Consecutive days of leave for marriage, paid in money and in kind and never part of the yearly leave.
    [L:1958:339 art. 15] «un permesso di quindici giorni consecutivi. Per tale congedo, che non puo' essere computato nel
    periodo delle ferie annuali, e' corrisposta la normale retribuzione in denaro ed il corrispettivo di quella in natura» -/
def marriageLeaveDays : Nat := 15

/-! ## Notice and end -/

/-- Three grades of clerical staff of the decree-law of 1924 to which the act refers. Where a tutor or a companion belongs
    the texts do not say. [RDL:1924:1825 art. 10] «direttori tecnici ed amministrativi ed impiegati di grado e funzioni
    equivalenti», «direttori o capi di speciali servizi ed impiegata di concetto», «altri impiegati di grado comune» -/
inductive Grade where
  | managing | conceptual | common
  deriving DecidableEq, Repr

/-- Least notice for clerical staff. The archive marks the decree-law as repealed, but gives its articles without a last day;
    the terms are used here because art. 16 of the act calls them by name. They bind the worker who leaves as well:
    [RDL:1924:1825 art. 14] «deve osservare gli stessi termini di preavviso indicati nell'art. 10». That they run from the middle or
    the end of a month is not computed.
    [L:1958:339 art. 16] «nei termini di preavviso previsti dal regio decreto-legge 13 novembre 1924, n. 1825».
    [RDL:1924:1825 art. 10] «quando l'uso o la convenzione non li assegnino in misura piu' larga», «non hanno raggiunto i 5
    anni di servizio: 1° mesi 2 di preavviso», «2° mesi 1 di preavviso», «3° giorni 15 di preavviso», «B) per gli impiegati che
    hanno raggiunto i 5 anni di servizio e non i 10: 1° mesi 3 di preavviso per la prima categoria; 2° giorni 45 per la seconda
    categoria; 3° giorni 30 per la terza categoria; C) per gli impiegati che hanno raggiunto i dieci anni di servizio: 1° mesi
    4 per la prima categoria; 2° mesi 2 per la seconda categoria; 3° giorni 45 per la terza categoria. I termini di disdetta
    decorrono dalla meta' o dalla fine di ciascun mese.» -/
def clericalNotice (g : Grade) (hired day : Date) : Span :=
  match g, reachedYears 5 hired day, reachedYears 10 hired day with
  | .managing, false, _ => .months 2
  | .conceptual, false, _ => .months 1
  | .common, false, _ => .days 15
  | .managing, true, false => .months 3
  | .conceptual, true, false => .days 45
  | .common, true, false => .days 30
  | .managing, true, true => .months 4
  | .conceptual, true, true => .months 2
  | .common, true, true => .days 45

/-- Days of notice for manual work under the act. [L:1958:339 art. 16] «in quindici giorni di preavviso, qualora non abbiano
    raggiunto i cinque anni di anzianita'; in trenta giorni per anzianita' pari o superiore ai cinque anni» -/
def manualNotice (hired day : Date) : Nat := if reachedYears 5 hired day then 30 else 15

/-- Least notice under the Code. [RD:1942:262 art. 2244] «Il periodo di preavviso non puo' essere inferiore a otto giorni o, se
    l'anzianita' di servizio e' superiore a due anni, a quindici giorni.» -/
def codeNotice (hired day : Date) : Nat := if aboveYears 2 hired day then 15 else 8

/-- Notice due on `day`; `trialRuns`: during the trial none is due, and none for a good cause (assessed by a court).
    [L:1958:339 art. 16] «salvo il caso di risoluzione immediata per giusta causa»
    [RD:1942:262 art. 2244] «sono applicabili le norme sul recesso volontario e per giusta causa, stabilite negli articoli 2118
    e 2119» -/
def noticeDue (r : Regime) (d : Duties) (g : Grade) (hired day : Date) (trialRuns : Bool) (justCause : Finding) :
    Option Span :=
  if trialRuns then some (.days 0)
  else justCause.decide (.days 0) (match r, d with
    | .civilCode, _ => .days (codeNotice hired day)
    | .act1958, .manual => .days (manualNotice hired day)
    | .act1958, .clerical => clericalNotice g hired day)

/-- The act never gives a manual worker less notice than the Code. -/
theorem act_notice_covers_code (hired day : Date) : codeNotice hired day ≤ manualNotice hired day := by
  unfold codeNotice manualNotice
  split <;> split <;> omega

/-- On the fifth anniversary the longer notice is already due, the longer leave of the act not yet: one term asks for five
    years reached, the other for more than five. -/
theorem fifth_anniversary (hired : Date) :
    manualNotice hired (hired.addYears 5) = 30 ∧ aboveYears 5 hired (hired.addYears 5) = false := by
  constructor
  · have h : reachedYears 5 hired (hired.addYears 5) = true := decide_eq_true (Int.le_refl _)
    simp [manualNotice, h]
  · exact decide_eq_false (fun h => absurd h (Int.lt_irrefl _))

/-- Whether an agreed notice in days that the employer must give stands. A longer one is better for the worker who is
    dismissed. A longer notice for the worker who leaves is another matter, which the text of the act does not settle.
    [RD:1942:262 art. 2244] «non puo' essere inferiore» -/
def employerNoticeStands (law agreed : Nat) : Bool := decide (law ≤ agreed)

/-- Indemnity for notice not given: the pay of the notice, and the substitute for board and lodging where the worker has them.
    [L:1958:339 art. 16] «una indennita' pari alla retribuzione corrispondente al periodo di preavviso spettante. Inoltre al
    lavoratore che usufruisca, oltre alla retribuzione in denaro, anche del vitto e dell'alloggio, spetta un compenso
    economico sostitutivo». `boardPerDay` comes from tariffs; the days of a month and the rounding are the caller's. -/
def noticeIndemnity (monthlyPay days daysPerMonth boardPerDay : Nat) (mode : RoundingMode) : Nat :=
  Contracts.noticeIndemnity monthlyPay days daysPerMonth mode + boardPerDay * days

/-- Free hours a week during notice to look for other work, under the act. [L:1958:339 art. 16] «non inferiore complessivamente
    ad otto ore settimanali, per la ricerca di un'altra occupazione» -/
def freeHoursStand (hoursPerWeek : Nat) : Bool := decide (8 ≤ hoursPerWeek)

/-- How the relation ended. -/
inductive Ending where
  | dismissal | dismissalForFault | resignation | death | other
  deriving DecidableEq, Repr

/-- Whether severance pay is due. Its amount is `Contracts.severancePay`, with board and lodging in the yearly pay.
    [RD:1942:262 art. 2120] «In ogni caso di cessazione del rapporto di lavoro subordinato»
    [L:1982:297 art. 4] «si applicano a tutti i rapporti di lavoro subordinato per i quali siano previste forme di indennita' di
    anzianita', di fine lavoro, di buonuscita, comunque denominate e da qualsiasi fonte disciplinate», «Sono abrogate tutte le
    altre norme di legge o aventi forza di legge che disciplinano le forme di indennita' di anzianita'» -/
def severanceDue (_ : Ending) : Bool := true

/-- FINDING: art. 2245 of the Code still reads that nothing is due after dismissal for fault or resignation; since the act of
    1982 it is due then too. The like exception in art. 17 of the act of 1958 had been struck down before, by judgment 85/1972. [RD:1942:262 art. 2245] «salvo il caso di licenziamento per colpa di lui o di dimissioni
    volontarie» [L:1958:339 art. 17] «salvo che si tratti di licenziamento in tronco» -/
theorem severance_always_due : severanceDue .dismissalForFault = true ∧ severanceDue .resignation = true := by decide

/-- A relative of a worker who died. -/
inductive Survivor where
  | spouse | child
  | relative (degree : Nat) (dependent : Bool)
  | inLaw (degree : Nat) (dependent : Bool)
  deriving DecidableEq, Repr

/-- Who has the indemnity in his own right; without any such person it follows intestate succession. Shares and pacts about
    them are in art. 2122 of the Code. [L:1958:339 art. 18] «deve essere corrisposta al coniuge, ai figli e, se vivevano a
    carico del prestatore di lavoro, ai parenti entro il 3° grado, ed agli affini entro il 2° grado» -/
def Survivor.entitled : Survivor → Bool
  | .spouse | .child => true
  | .relative degree dependent => dependent && decide (degree ≤ 3)
  | .inLaw degree dependent => dependent && decide (degree ≤ 2)

/-- An in-law of the third degree has nothing in his own right, a relative of that degree who was a dependant has. -/
theorem third_degree : (Survivor.inLaw 3 true).entitled = false ∧ (Survivor.relative 3 true).entitled = true := by decide

/-- Whether the certificate given at the end is complete.
    [RD:1942:262 art. 2246] «Alla cessazione del contratto il prestatore di lavoro ha diritto al rilascio
    di un certificato che attesti la natura delle mansioni disimpegnate e il periodo di servizio prestato.» -/
def certificateComplete (statesDuties statesPeriod : Bool) : Bool := statesDuties && statesPeriod

end ItalianLaw.Labour.DomesticWork
