import ItalianLaw.Core.Money
import ItalianLaw.Core.Time

/-!
# Road code: speed, alcohol, points, payment and appeals

*Nuovo codice della strada* (D.Lgs. 285/1992) with the general law on administrative penalties
(L. 689/1981) and the procedure before the justice of the peace (D.Lgs. 150/2011, art. 7).

The amounts are those printed in the code; their adjustment every two years is suspended:
[DLGS:1992:285 art. 195] «per gli anni 2023, 2024, 2025 e 2026 e' sospeso l'aggiornamento biennale delle
sanzioni amministrative pecuniarie». Speeds are in km/h, the unit of the law, and concentrations of
alcohol in hundredths of a gram per litre. Not modelled: the table of points, confiscation, drugs.

    LEFT OUT DLGS:1992:285 115: conditions for other vehicles and animals, and the fines for breaking them
    LEFT OUT DLGS:1992:285 142: sign of the maximum speed on the vehicle (4), use of the proceeds (12-bis to 12-quater)
    LEFT OUT DLGS:1992:285 202: ways of paying and deposit on the spot (2 to 2-quater); see also `reducedPayment`
    LEFT OUT DLGS:1992:285 201: cases without immediate contestation, automatic devices, stolen vehicles
    LEFT OUT DLGS:1992:285 186: more serious offence, vehicle, work in the public interest, alcohol lock; see `alcoholLicence`
    LEFT OUT DLGS:1992:285 186-bis: higher penalties, refusal and revocation for young, new and professional drivers
    LEFT OUT DLGS:1992:285 218-ter: relation to artt. 222 and 223, foreign licences, procedure and permit to drive
    LEFT OUT DLGS:2011:150 7: confirmation when the appellant does not appear, equity, exemption from taxes
    LEFT OUT L:1981:689 14: residents abroad with unknown address
    LEFT OUT L:1981:689 16: reduced payment fixed by municipalities and provinces for their own rules
    LEFT OUT L:1981:689 27: opposition to the order, payment by instalments
-/

namespace ItalianLaw.Public.RoadCode

open ItalianLaw.Core

/-! ## Speed limits -/

/-- The kinds of road of art. 142(1). -/
inductive Road where | motorway | mainExtraUrban | secondary | urban
  deriving DecidableEq, Repr

/-- [DLGS:1992:285 art. 142] «la velocita' massima non puo' superare i 130 km/h per le autostrade, i 110 km/h
    per le strade extraurbane principali, i 90 km/h per le strade extraurbane secondarie e per le strade
    extraurbane locali, ed i 50 km/h per le strade nei centri abitati», «In caso di precipitazioni
    atmosferiche di qualsiasi natura, la velocita' massima non puo' superare i 110 km/h per le autostrade ed
    i 90 km/h per le strade extraurbane principali.»

    These are the limits without a sign. Not modelled: signs, up to 150 km/h on some motorways and 70 km/h on
    some urban roads, and the lower limits of paragraph 3 for heavy and other vehicles. -/
def speedLimit (rain : Bool) : Road → Nat
  | .motorway => if rain then 110 else 130
  | .mainExtraUrban => if rain then 90 else 110
  | .secondary => 90
  | .urban => 50

theorem rain_never_raises (r : Road) : speedLimit true r ≤ speedLimit false r := by cases r <;> decide

/-- Excess that is punished, in twentieths of a km/h so that the reduction is exact.
    [DPR:1992:495 art. 345] «al valore rilevato sia applicata una riduzione pari al 5%, con un minimo di 5
    km/h» (for devices; other margins hold when the speed is computed from motorway tickets) -/
def excess (limit measured : Nat) : Nat := 20 * measured - max measured 100 - 20 * limit

/-- The four bands. [DLGS:1992:285 art. 142] «supera i limiti massimi di velocita' di non oltre 10 km/h»,
    «supera di oltre 10 km/h e di non oltre 40 km/h», «supera di oltre 40 km/h ma di non oltre 60 km/h»,
    «supera di oltre 60 km/h» -/
inductive SpeedBand where | upTo10 | upTo40 | upTo60 | beyond60
  deriving DecidableEq, Repr

def SpeedBand.holds : SpeedBand → Nat → Prop
  | .upTo10, e => 0 < e ∧ e ≤ 200
  | .upTo40, e => 200 < e ∧ e ≤ 800
  | .upTo60, e => 800 < e ∧ e ≤ 1200
  | .beyond60, e => 1200 < e

/-- The bands leave no gap and do not overlap: every excess has exactly one. -/
theorem speed_bands_partition (e : Nat) (h : 0 < e) :
    ∃ b : SpeedBand, b.holds e ∧ ∀ b' : SpeedBand, b'.holds e → b' = b := by
  have c : (0 < e ∧ e ≤ 200) ∨ (200 < e ∧ e ≤ 800) ∨ (800 < e ∧ e ≤ 1200) ∨ 1200 < e := by omega
  rcases c with c | c | c | c
  · exact ⟨.upTo10, c, fun b' k => by cases b' <;> simp only [SpeedBand.holds] at k <;> first | rfl | omega⟩
  · exact ⟨.upTo40, c, fun b' k => by cases b' <;> simp only [SpeedBand.holds] at k <;> first | rfl | omega⟩
  · exact ⟨.upTo60, c, fun b' k => by cases b' <;> simp only [SpeedBand.holds] at k <;> first | rfl | omega⟩
  · exact ⟨.beyond60, c, fun b' k => by cases b' <;> simp only [SpeedBand.holds] at k <;> first | rfl | omega⟩

def speedBand (e : Nat) : Option SpeedBand :=
  if e = 0 then none else if e ≤ 200 then some .upTo10 else if e ≤ 800 then some .upTo40
  else if e ≤ 1200 then some .upTo60 else some .beyond60

/-- On a motorway nothing is due while the instrument shows 136, and the second band begins at 148. -/
theorem motorway_thresholds :
    speedBand (excess 130 136) = none ∧ speedBand (excess 130 137) = some .upTo10 ∧
    speedBand (excess 130 147) = some .upTo10 ∧ speedBand (excess 130 148) = some .upTo40 := by decide

/-! ### Fines -/

/-- Minimum and maximum of a fine, in cents. -/
structure Fine where
  min : Nat
  max : Nat
  deriving DecidableEq, Repr

/-- `repeatedInTown`: [DLGS:1992:285 art. 142] «Se la violazione e' commessa all'interno del centro abitato e
    per almeno due volte nell'arco di un anno, si applicano la sanzione amministrativa del pagamento di una
    somma da euro 220 a euro 880 e la sanzione amministrativa accessoria della sospensione della patente di
    guida da quindici a trenta giorni». The other bands: «da € 42 a € 173», «da € 173 a € 694»,
    «da € 543 a € 2.170», «da € 845 a € 3.382».

    By night and for the heavy vehicles of paragraph 3 these amounts rise: see `speedFineRaised`. -/
def speedFine (repeatedInTown : Bool) : SpeedBand → Fine
  | .upTo10 => ⟨euros 42, euros 173⟩
  | .upTo40 => if repeatedInTown then ⟨euros 220, euros 880⟩ else ⟨euros 173, euros 694⟩
  | .upTo60 => ⟨euros 543, euros 2170⟩
  | .beyond60 => ⟨euros 845, euros 3382⟩

/-- The fine with its two increases, in thirds of a cent so that nothing is rounded.
    [DLGS:1992:285 art. 142] «commesse alla guida di uno dei veicoli indicati al comma 3, lettere b), e), f),
    g), h), i) e l) le sanzioni amministrative pecuniarie e quelle accessorie ivi previste sono raddoppiate»;
    [DLGS:1992:285 art. 195] «sono aumentate di un terzo quando la violazione e' commessa dopo le ore 22 e
    prima delle ore 7». Reading adopted: when both apply, the third is counted on the doubled fine. -/
def speedFineRaised (repeatedInTown heavy night : Bool) (b : SpeedBand) : Fine :=
  let k := (if heavy then 2 else 1) * (if night then 4 else 3)
  ⟨k * (speedFine repeatedInTown b).min, k * (speedFine repeatedInTown b).max⟩

/-- Suspension of the licence, in days for the repeated violation in town and in months for the others.
    [DLGS:1992:285 art. 142] «sospensione della patente di guida da uno a tre mesi», «sospensione della patente
    di guida da sei a dodici mesi», «Quando il titolare di una patente di guida sia incorso, in un periodo di
    due anni, in una ulteriore violazione del comma 9, la sanzione amministrativa accessoria e' della
    sospensione della patente da otto a diciotto mesi», «in una ulteriore violazione del comma 9-bis, la
    sanzione amministrativa accessoria e' la revoca della patente» -/
inductive Licence where
  | kept
  | suspendedDays (least most : Nat)
  | suspendedMonths (least most : Nat)
  | revoked
  deriving DecidableEq, Repr

/-- `earlier` are the violations of the last two years. For the vehicles named in paragraph 11 the periods
    are doubled too (not modelled here). -/
def speedLicence (repeatedInTown : Bool) (earlier : List SpeedBand) : SpeedBand → Licence
  | .upTo10 => .kept
  | .upTo40 => if repeatedInTown then .suspendedDays 15 30 else .kept
  | .upTo60 => if .upTo60 ∈ earlier then .suspendedMonths 8 18 else .suspendedMonths 1 3
  | .beyond60 => if .beyond60 ∈ earlier then .revoked else .suspendedMonths 6 12

/-- FINDING: art. 142(12) counts only a repetition of the same paragraph. Whoever exceeds the limit twice by
    50 km/h loses the licence for eight months at least; whoever does it first by 100 and then by 50 has a
    second suspension of only one to three months, although the earlier violation was graver. -/
theorem graver_past_counts_less :
    speedLicence false [.upTo60] .upTo60 = .suspendedMonths 8 18 ∧
    speedLicence false [.beyond60] .upTo60 = .suspendedMonths 1 3 := by decide

/-- Several violations within one hour on roads of the same body.
    [DLGS:1992:285 art. 142] «si applicano, se piu' favorevoli, le sanzioni amministrative previste per la
    violazione piu' grave aumentate di un terzo». In thirds of a cent, so that nothing is rounded. -/
def withinOneHour (fines : List Nat) : Nat := min (3 * fines.sum) (4 * fines.foldr max 0)

/-- Two equal violations cost four thirds of one, and so do ten. -/
theorem hour_rule_example (a n : Nat) (h : 2 ≤ n) :
    withinOneHour (List.replicate n a) = 4 * a := by
  have s : (List.replicate n a).sum = n * a := List.sum_replicate_nat
  have m : ∀ k, (List.replicate (k + 1) a).foldr max 0 = a := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, List.foldr_cons, ih]; exact Nat.max_self a
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold withinOneHour
  rw [s, m]
  have := Nat.mul_le_mul_right a h
  omega

/-! ## Paying, not paying, appealing -/

/-- Payment within five and within sixty days.
    [DLGS:1992:285 art. 202] «entro sessanta giorni dalla contestazione o dalla notificazione, una somma pari
    al minimo fissato dalle singole norme. Tale somma e' ridotta del 30 per cento se il pagamento e'
    effettuato entro cinque giorni dalla contestazione o dalla notificazione. La riduzione di cui al periodo
    precedente non si applica alle violazioni del presente codice per cui e' prevista la sanzione accessoria
    della confisca del veicolo, ai sensi del comma 3 dell'articolo 210, e la sanzione amministrativa accessoria
    della sospensione della patente di guida.» Only suspension is an input, since no violation of art. 142
    carries confiscation. Amounts are rounded to the cent, for which the text has no rule; with the fines of
    this file nothing needs rounding. No reduced payment at all for who did not stop or show the documents
    (3), nor for the violations listed in paragraph 3-bis. -/
def reducedPayment (f : Fine) (l : Licence) (day : Nat) : Option Nat :=
  if 60 < day then none
  else if day ≤ 5 ∧ l = .kept then some (divRound (70 * f.min) 100 .halfUp) else some f.min

/-- One km/h separates very different bills: 40 above the limit costs 121.10 euros if paid at once, and 41
    costs 543, because the suspension also takes the discount away. -/
theorem suspension_cliff :
    reducedPayment (speedFine false .upTo40) (speedLicence false [] .upTo40) 5 = some 12110 ∧
    reducedPayment (speedFine false .upTo60) (speedLicence false [] .upTo60) 5 = some 54300 := by decide

/-- The general law. [L:1981:689 art. 16] «pari alla terza parte del massimo della sanzione prevista per la
    violazione commessa o, se piu favorevole e qualora sia stabilito il minimo della sanzione edittale, pari
    al doppio del relativo importo» -/
def ordinaryReduced (f : Fine) : Nat := min (f.max / 3) (2 * f.min)

/-- The road code is the better bargain wherever the maximum is three times the minimum, as in all its
    bands. -/
theorem road_code_is_milder (f : Fine) (h : 3 * f.min ≤ f.max) : f.min ≤ ordinaryReduced f := by
  unfold ordinaryReduced; omega

/-- Neither paid nor appealed: [DLGS:1992:285 art. 203] «costituisce titolo esecutivo per una somma pari alla
    meta' del massimo della sanzione amministrativa edittale», «in deroga alle disposizioni di cui all'art. 17
    della legge 24 novembre 1981, n. 689» (costs of the procedure not counted) -/
def unpaid (f : Fine) : Nat := f.max / 2

/-- The least after an appeal to the prefect is rejected: [DLGS:1992:285 art. 204] «nel limite non inferiore
    al doppio del minimo edittale per ogni singola violazione» -/
def prefectLeast (f : Fine) : Nat := 2 * f.min

/-- The least after an appeal to the court is rejected: [DLGS:2011:150 art. 7] «il giudice determina l'importo
    della sanzione in una misura compresa tra il minimo e il massimo edittale stabilito dalla legge» -/
def courtLeast (f : Fine) : Nat := f.min

/-- FINDING: twice the minimum, the least for a rejected appeal to the prefect, is about what silence costs.
    For every band of art. 142 it lies between 2.50 euros below and one euro above what is collected without
    payment and without appeal, and before the court even the minimum remains possible. These are the lowest
    amounts: prefect and court may set more, up to the maximum, and costs are not counted. -/
theorem failed_appeal_costs_nothing (t : Bool) (b : SpeedBand) :
    let f := speedFine t b
    unpaid f ≤ prefectLeast f + 250 ∧ prefectLeast f ≤ unpaid f + 100 ∧
      courtLeast f < unpaid f := by
  cases t <;> cases b <;> decide

/-- Delay after the enforceable title.
    [L:1981:689 art. 27] «la somma dovuta e' maggiorata di un decimo per ogni semestre», «la maggiorazione non
    puo' comunque essere superiore ai tre quinti dell'importo della sanzione» -/
def withSurcharge (due halfYears : Nat) : Nat := due + min (halfYears * due / 10) (3 * due / 5)

/-- The cap works from the sixth half-year on. The claim itself lapses under [L:1981:689 art. 28] «nel termine
    di cinque anni dal giorno in cui e' stata commessa la violazione», unless interrupted. -/
theorem surcharge_stops (due n : Nat) (h : 6 ≤ n) : withSurcharge due n = due + 3 * due / 5 := by
  unfold withSurcharge
  have : 6 * due ≤ n * due := Nat.mul_le_mul_right due h
  omega

/-! ### Time limits -/

/-- Days within which the report must be served.
    [DLGS:1992:285 art. 201] «deve, entro novanta giorni dall'accertamento, essere notificato all'effettivo
    trasgressore», «Quando la violazione sia stata contestata immediatamente al trasgressore, il verbale deve
    essere notificato ad uno dei soggetti individuati ai sensi dell'articolo 196 entro cento giorni
    dall'accertamento della violazione. Per i residenti all'estero la notifica deve essere effettuata entro
    trecentosessanta giorni dall'accertamento.» When the person liable is identified only later, the ninety days
    run from the day on which the administration could identify him (not modelled). -/
inductive Addressee where | offender | liableAfterStop | abroad
  deriving DecidableEq, Repr

def serviceDays : Addressee → Nat
  | .offender => 90
  | .liableAfterStop => 100
  | .abroad => 360

/-- Late service ends the obligation of the person concerned.
    [L:1981:689 art. 14] «si estingue per la persona nei cui confronti e' stata omessa la notificazione nel
    termine prescritto»; so also [DLGS:1992:285 art. 201] «si estingue nei confronti del soggetto a cui la
    notificazione non sia stata effettuata nel termine prescritto». -/
def stillObliged (a : Addressee) (ascertained served : Date) : Bool :=
  decide (served ≤ ascertained.addDays (serviceDays a))

theorem service_example :
    stillObliged .offender ⟨2027, 1, 10⟩ ⟨2027, 4, 10⟩ = true ∧
    stillObliged .offender ⟨2027, 1, 10⟩ ⟨2027, 4, 11⟩ = false := by decide

/-- What is still open on the n-th day after service, for a resident.
    [DLGS:1992:285 art. 203] «nel termine di giorni sessanta dalla contestazione o dalla notificazione»;
    [DLGS:2011:150 art. 7] «entro trenta giorni dalla data di contestazione della violazione o di
    notificazione del verbale di accertamento», «Il ricorso e' altresi' inammissibile se e' stato previamente
    presentato ricorso ai sensi dell'articolo 203»; [DLGS:1992:285 art. 204-bis] «qualora non sia stato
    effettuato il pagamento in misura ridotta nei casi in cui e' consentito». For a violation without
    suspension of the licence; sixty days before the court for who lives abroad. Not modelled: holidays, the
    suspension of terms in August, and whether the minimum may still be paid after an appeal. -/
structure OpenPaths where
  discounted : Bool
  minimum : Bool
  court : Bool
  prefect : Bool
  deriving DecidableEq, Repr

def openPaths (day : Nat) (paid prefectSeized : Bool) : OpenPaths :=
  { discounted := decide (day ≤ 5) && !paid
    minimum := decide (day ≤ 60) && !paid
    court := decide (day ≤ 30) && !paid && !prefectSeized
    prefect := decide (day ≤ 60) && !paid }

/-- In the second month only the prefect can still be asked, and payment closes every appeal. -/
theorem second_month (d : Nat) (h : 30 < d) (k : d ≤ 60) :
    openPaths d false false = ⟨false, true, false, true⟩ ∧
    openPaths d true false = ⟨false, false, false, false⟩ := by
  constructor <;> simp [openPaths] <;> omega

/-- Days for the order of the prefect, from the appeal.
    [DLGS:1992:285 art. 203] «nel termine di trenta giorni dalla sua ricezione» (only when the appeal goes
    straight to the prefect), «nel termine di sessanta giorni dal deposito o dal ricevimento del ricorso»;
    [DLGS:1992:285 art. 204] «entro centoventi giorni», «sono perentori e si cumulano tra loro ai fini della
    considerazione di tempestivita' dell'adozione dell'ordinanza-ingiunzione. Decorsi detti termini senza che
    sia stata adottata l'ordinanza del prefetto, il ricorso si intende accolto.» Not modelled: the term stands
    still when the appellant has asked to be heard (204, paragraph 1-ter). -/
def prefectDays (straightToPrefect : Bool) : Nat := (if straightToPrefect then 30 else 0) + 60 + 120

def acceptedBySilence (straight : Bool) (filed today : Date) (order : Option Date) : Bool :=
  let last := filed.addDays (prefectDays straight)
  match order with
  | some o => decide (last < o)
  | none => decide (last < today)

/-- An appeal handed in at the police office must be decided a month sooner than one sent to the prefect: the
    same order may be in time or too late according to the address on the envelope. -/
theorem address_matters :
    acceptedBySilence false ⟨2027, 1, 10⟩ ⟨2027, 12, 1⟩ (some ⟨2027, 7, 20⟩) = true ∧
    acceptedBySilence true ⟨2027, 1, 10⟩ ⟨2027, 12, 1⟩ (some ⟨2027, 7, 20⟩) = false := by decide

/-! ## Alcohol -/

/-- The three bands of art. 186, and the one before them for young, new and professional drivers.
    [DLGS:1992:285 art. 186] «superiore a 0,5 e non superiore a 0,8 grammi per litro (g/l)», «superiore a 0,8 e
    non superiore a 1,5 grammi per litro (g/l)», «superiore a 1,5 grammi per litro (g/l)»;
    [DLGS:1992:285 art. 186-bis] «superiore a O (zero) e non superiore a 0,5 grammi per litro» -/
inductive AlcoholBand where | zeroTolerance | a | b | c
  deriving DecidableEq, Repr

def alcoholBand (special : Bool) (hundredths : Nat) : Option AlcoholBand :=
  if hundredths = 0 then none
  else if hundredths ≤ 50 then (if special then some .zeroTolerance else none)
  else if hundredths ≤ 80 then some .a
  else if hundredths ≤ 150 then some .b
  else some .c

/-- Nobody is free above 0.5, and a special driver only at zero. -/
theorem alcohol_free (x : Nat) :
    (alcoholBand false x = none ↔ x ≤ 50) ∧ (alcoholBand true x = none ↔ x = 0) := by
  unfold alcoholBand
  constructor <;> (repeat' split) <;> simp_all <;> omega

/-- [DLGS:1992:285 art. 186] «con la sanzione amministrativa del pagamento di una somma da € 543 a € 2.170»,
    «con l'ammenda da euro 800 a euro 3.200 e l'arresto fino a sei mesi», «con l'ammenda da euro 1.500 a euro
    6.000, l'arresto da sei mesi ad un anno»; [DLGS:1992:285 art. 186-bis] «da € 168 a € 672» -/
def alcoholFine : AlcoholBand → Fine
  | .zeroTolerance => ⟨euros 168, euros 672⟩
  | .a => ⟨euros 543, euros 2170⟩
  | .b => ⟨euros 800, euros 3200⟩
  | .c => ⟨euros 1500, euros 6000⟩

def isCrime : AlcoholBand → Bool
  | .b | .c => true
  | _ => false

/-- [DLGS:1992:285 art. 186] «sospensione della patente di guida da tre a sei mesi», «sospensione della patente
    di guida da sei mesi ad un anno», «sospensione della patente di guida da uno a due anni». Without accident,
    repetition or vehicle of another: for these see `alcoholLicenceGrave`. -/
def alcoholLicence : AlcoholBand → Licence
  | .zeroTolerance => .kept
  | .a => .suspendedMonths 3 6
  | .b => .suspendedMonths 6 12
  | .c => .suspendedMonths 12 24

/-- The same with the circumstances of art. 186.
    [DLGS:1992:285 art. 186] «Se il veicolo appartiene a persona estranea al reato, la durata della sospensione
    della patente di guida e' raddoppiata. La patente di guida e' sempre revocata, ai sensi del capo II, sezione
    II, del titolo VI, in caso di recidiva nel biennio.», «Se il conducente in stato di ebbrezza provoca un
    incidente stradale, le sanzioni di cui al comma 2 del presente articolo e al comma 3 dell'articolo 186-bis
    sono raddoppiate», and above 1.5 g/l «la patente di guida e' sempre revocata». Readings adopted: revocation
    for repetition belongs to letter c) alone, where it stands; the doubled penalties include the suspension.
    Not modelled: the higher penalties and the revocation of art. 186-bis for special drivers. -/
def alcoholLicenceGrave (strangersVehicle repeated accident : Bool) (band : AlcoholBand) : Licence :=
  let k := if accident || (strangersVehicle && band == .c) then 2 else 1
  if band == .c && (repeated || accident) then .revoked
  else match alcoholLicence band with
    | .suspendedMonths least most => .suspendedMonths (k * least) (k * most)
    | other => other

theorem alcoholLicenceGrave_plain (band : AlcoholBand) :
    alcoholLicenceGrave false false false band = alcoholLicence band := by cases band <;> decide

/-- The bands follow one another without a gap in the suspension, too: each begins where the one before
    ends. -/
theorem suspension_is_continuous :
    alcoholLicence .a = .suspendedMonths 3 6 ∧ alcoholLicence .b = .suspendedMonths 6 12 ∧
    alcoholLicence .c = .suspendedMonths 12 24 := ⟨rfl, rfl, rfl⟩

/-- Refusal of the test. [DLGS:1992:285 art. 186] «in caso di rifiuto dell'accertamento di cui ai commi 3, 4 o
    5, il conducente e' punito con le pene di cui al comma 2, lettera c). La condanna per il reato di cui al
    periodo che precede comporta la sanzione amministrativa accessoria della sospensione della patente di
    guida per un periodo da sei mesi a due anni» and confiscation of the vehicle, «salvo che il veicolo
    appartenga a persona estranea alla violazione»; revocation for who was convicted of the same offence in the
    two years before. -/
def refusalLicence : Licence := .suspendedMonths 6 24

/-- FINDING: a driver above 1.5 g/l who refuses the test risks the same penalties, but the suspension may be
    six months instead of at least twelve. -/
theorem refusal_halves_the_least_suspension :
    refusalLicence = .suspendedMonths 6 24 ∧ alcoholLicence .c = .suspendedMonths 12 24 := ⟨rfl, rfl⟩

/-- Articles whose fines rise by a third between 22 and 7.
    [DLGS:1992:285 art. 195] «Le sanzioni amministrative pecuniarie previste dagli articoli 141, 142, 145, 146,
    149, 154, 174, 176, commi 19 e 20, e 178 sono aumentate di un terzo quando la violazione e' commessa dopo
    le ore 22 e prima delle ore 7». Of art. 176 only the two paragraphs named are meant. -/
def raisedAtNight : List Nat := [141, 142, 145, 146, 149, 154, 174, 176, 178]

/-- FINDING: driving with alcohol up to 0.8 g/l costs the same at night, above it costs more. Art.
    195(2-bis) does not name art. 186, and art. 186 itself raises only the criminal fine:
    [DLGS:1992:285 art. 186] «L'ammenda prevista dal comma 2 e' aumentata da un terzo alla meta' quando il
    reato e' commesso dopo le ore 22 e prima delle ore 7.» The first band is not a crime and has no
    «ammenda», nor has the zero tolerance of art. 186-bis. (A note below art. 186 still mentions 200 euros
    more at night; art. 6-bis(2) of D.L. 117/2007, on which it rests, was repealed in 2009.) -/
def nightRaise (band : AlcoholBand) : Bool := isCrime band || decide (186 ∈ raisedAtNight)

theorem night_leaves_first_band (band : AlcoholBand) :
    nightRaise band = false ↔ band = .a ∨ band = .zeroTolerance := by cases band <;> decide

/-- Lowest age for the licence of category B after driving with alcohol as a minor.
    [DLGS:1992:285 art. 186-bis] «non puo' conseguire la patente di guida di categoria B prima del compimento
    del diciannovesimo anno di eta'», «non puo' conseguire la patente di guida di categoria B prima del
    compimento del ventunesimo anno di eta'»; for the others [DLGS:1992:285 art. 115] «anni diciotto per
    guidare».

    FINDING: the second of these sentences stands twice in the paragraph, the second time with a slip of the
    pen; the repetition has no effect of its own. -/
def ageForLicenceB (hundredthsAsMinor : Nat) : Nat :=
  if hundredthsAsMinor = 0 then 18 else if hundredthsAsMinor ≤ 50 then 19 else 21

theorem ageForLicenceB_mono (x y : Nat) (h : x ≤ y) : ageForLicenceB x ≤ ageForLicenceB y := by
  unfold ageForLicenceB; repeat' split
  all_goals omega

/-! ## Points -/

/-- Points left after violations found together.
    [DLGS:1992:285 art. 126-bis] «Qualora vengano accertate contemporaneamente piu' violazioni delle norme di
    cui al comma 1 possono essere decurtati un massimo di quindici punti. Le disposizioni del presente comma
    non si applicano nei casi in cui e' prevista la sospensione o la revoca della patente.» -/
def afterViolations (points : Nat) (losses : List Nat) (suspension : Bool) : Nat :=
  points - (if suspension then losses.sum else min 15 losses.sum)

/-- [DLGS:1992:285 art. 126-bis] «All'atto del rilascio della patente viene attribuito un punteggio di venti
    punti.» A driver with a clean record never has to repeat the test after one stop, unless a violation
    carries suspension or revocation of its own. -/
theorem one_stop_leaves_five (losses : List Nat) (p : Nat) (h : 20 ≤ p) :
    5 ≤ afterViolations p losses false := by unfold afterViolations; simp; omega

/-- Two years without violations.
    [DLGS:1992:285 art. 126-bis] «determina l'attribuzione del completo punteggio iniziale, entro il limite dei
    venti punti. Per i titolari di patente con almeno venti punti», «determina l'attribuzione di un credito di
    due punti, fino a un massimo di dieci punti», but «Salvo il caso di perdita totale del punteggio di cui al
    comma 6»: whoever has no points left gets none back in this way. Not modelled: the courses of paragraph 4,
    which give six or nine points back «Fatti salvi i casi previsti dal comma 5 e purche' il punteggio non sia
    esaurito». -/
def cleanTwoYears (p : Nat) : Nat := if p = 0 then 0 else if p < 20 then 20 else min 30 (p + 2)

/-- Good conduct never costs points, never takes anyone beyond 30, and keeps the order of merit. -/
theorem clean_years_help (p q : Nat) (hp : p ≤ 30) (h : p ≤ q) :
    p ≤ cleanTwoYears p ∧ cleanTwoYears p ≤ 30 ∧ cleanTwoYears p ≤ cleanTwoYears q := by
  unfold cleanTwoYears; repeat' split
  all_goals omega

/-- A new test of ability. [DLGS:1992:285 art. 126-bis] «Alla perdita totale del punteggio, il titolare della
    patente deve sottoporsi all'esame di idoneita' tecnica», and also who «dopo la notifica della prima
    violazione che comporti una perdita di almeno cinque punti, commetta altre due violazioni non contestuali,
    nell'arco di dodici mesi dalla data della prima violazione, che comportino ciascuna la decurtazione di
    almeno cinque punti». The list holds the first loss and those that satisfy these conditions. -/
def mustRepeatTest (points : Nat) (lossesInTwelveMonths : List Nat) : Bool :=
  decide (points = 0) || decide (3 ≤ (lossesInTwelveMonths.filter (5 ≤ ·)).length)

/-- Three violations of five points call for the test although the driver still has five points. -/
theorem test_before_zero : mustRepeatTest (20 - (5 + 5 + 5)) [5, 5, 5] = true := by decide

/-- Short suspension by points for the violations listed in art. 218-ter.
    [DLGS:1992:285 art. 218-ter] «inferiore a venti punti ma pari almeno a dieci punti» seven days,
    «inferiore a dieci punti» fifteen, «e' raddoppiata quando il conducente abbia provocato un incidente
    stradale». Only for drivers identified at the moment of the violation. -/
def shortSuspension (points : Nat) (accident : Bool) : Nat :=
  (if accident then 2 else 1) * (if 20 ≤ points then 0 else if 10 ≤ points then 7 else 15)

/-- FINDING: points of merit also buy freedom from the short suspension. Two drivers lose five points each
    and then commit the same violation: the one who had 30 keeps the licence, the one who had 20 loses it
    for a week, because the test is the number of points and not the deduction. -/
theorem merit_buys_immunity :
    shortSuspension (30 - 5) false = 0 ∧ shortSuspension (20 - 5) false = 7 := by decide

theorem shortSuspension_antitone (p q : Nat) (c : Bool) (h : p ≤ q) :
    shortSuspension q c ≤ shortSuspension p c := by
  unfold shortSuspension
  cases c <;> (repeat' split) <;> omega

end ItalianLaw.Public.RoadCode
