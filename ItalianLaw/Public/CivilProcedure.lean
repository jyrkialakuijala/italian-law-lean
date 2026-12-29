import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms
import ItalianLaw.Public.Days

/-!
# Civil procedure: competence by value, time limits, costs, attachment

Codice di procedura civile (R.D. 1443/1940), as changed by D.Lgs. 149/2022 and D.Lgs. 164/2024, with
the enlargement of the competence of the *giudice di pace* that D.Lgs. 116/2017 announces.

Not modelled: territorial competence; connected claims.
Attachment in the hands of a third party (artt. 543 to 554, art. 546 included) is in Public/AttachmentOfClaims.lean.

    LEFT OUT RD:1940:1443 326: remedies that run from the discovery of fraud, forgery or a document, and those of the public prosecutor
    LEFT OUT RD:1940:1443 327: the defaulting party who did not know of the case for a nullity of service, for whom the six months do not run
    LEFT OUT RD:1940:1443 82: leave to appear in person, and representation before the higher courts
    LEFT OUT RD:1940:1443 480: contents of the *precetto* other than the time to comply
    LEFT OUT RD:1940:1443 545: maintenance claims and subsidies, which cannot be attached or only by leave of the court, and the limits of special laws
-/

namespace ItalianLaw.Public.CivilProcedure

open ItalianLaw.Core ItalianLaw.Public

/-! ## Competence: *giudice di pace* or *tribunale* -/

/-- [DLGS:2017:116 art. 32] «Le disposizioni dell'articolo 27 entrano in vigore il 31 ottobre 2027.» -/
def enlargementInForce : Date := ⟨2027, 10, 31⟩

/-- Subject of a claim, as far as it decides the competence. -/
inductive Matter where
  /-- Movable things and sums of money. -/
  | movables
  /-- Damage from the circulation of vehicles and boats. -/
  | traffic
  /-- Placing of boundary markers, nuisance between homes, interest on late social security benefits. -/
  | anyValue
  /-- Added by the enlargement whatever the value: condominium, easements in use, water, *enfiteusi*,
      occupation, joining and mixing, possessor's restitution, rules of a co-ownership. -/
  | addedAnyValue
  /-- Added by the enlargement up to a value: *usucapione* of immovables, reordering of rural property,
      accession, *superficie*. -/
  | addedLand
  /-- Reserved to the *tribunale* by art. 9: taxes, status and capacity, *querela di falso*, forced
      execution, working of an artificial intelligence system. -/
  | reserved
  | other
  deriving DecidableEq, Repr

inductive Court where
  | giudiceDiPace | tribunale
  deriving DecidableEq, Repr

/-- Value of the claim in cents; `none` is a value that cannot be determined. -/
abbrev Value := Option Nat

def Value.within (v : Value) (limit : Nat) : Bool :=
  match v with
  | some x => decide (x ≤ limit)
  | none => false

/-- [RD:1940:1443 art. 7] «Il giudice di pace e' competente per le cause relative a beni mobili di valore
    non superiore a diecimila euro, quando dalla legge non sono attribuite alla competenza di altro giudice»,
    «cause di risarcimento del danno prodotto dalla circolazione di
    veicoli e di natanti, purche' il valore della controversia non superi venticinquemila euro»,
    «E' competente qualunque ne sia il valore», «purche' il valore della controversia, da determinarsi a
    norma dell'articolo 15, non sia superiore a trentamila euro».
    [RD:1940:1443 art. 9] «Il tribunale e' competente per tutte le cause che non sono di competenza di
    altro giudice.»

    The enlargement counts only from its entry into force; the amounts of ten and twenty-five thousand
    euros are already law. Not modelled: what nos. 1 and 2 of the third paragraph (boundary markers,
    condominium) say until the enlargement replaces them, which the consolidated text no longer shows; the
    distances of buildings (nos. 3-ter and 3-quater), which stay with the *tribunale*; and an added matter
    joined with a claim for the *tribunale*, which then goes there: [RD:1940:1443 art. 7] «sono proposte
    innanzi al tribunale affinche' siano decise nello stesso processo». -/
def competent (on : Date) (m : Matter) (v : Value) : Court :=
  let gdp : Bool := match m with
    | .movables => v.within (euros 10000)
    | .traffic => v.within (euros 25000)
    | .anyValue => true
    | .addedAnyValue => decide (enlargementInForce ≤ on)
    | .addedLand => decide (enlargementInForce ≤ on) && v.within (euros 30000)
    | .reserved | .other => false
  if gdp then .giudiceDiPace else .tribunale

/-- A higher value never brings a case down from the *tribunale* to the *giudice di pace*. -/
theorem tribunal_upward_closed (on : Date) (m : Matter) (x y : Nat) (h : x ≤ y)
    (k : competent on m (some x) = .tribunale) : competent on m (some y) = .tribunale := by
  cases m <;> simp [competent, Value.within] at * <;>
    first | omega | (intro e; have := k e; omega)

/-- Without a determinable value only the matters given regardless of value are for the
    *giudice di pace*. [RD:1940:1443 art. 9] «per ogni causa di valore indeterminabile» -/
theorem indeterminable_value (on : Date) (m : Matter)
    (h : competent on m none = .giudiceDiPace) : m = .anyValue ∨ m = .addedAnyValue := by
  cases m <;> simp [competent, Value.within] at *

/-- FINDING: Normattiva shows the fourth paragraph of art. 7 and nos. 3-ter to 3-undecies as in force
    since 31 October 2025, and its note names 31 October 2026, but art. 32(3) of D.Lgs. 116/2017 now says
    31 October 2027. Whoever reads art. 7 alone brings a claim of *usucapione* before a judge who is not
    competent until then: the same claim changes court between two consecutive days. -/
theorem consolidated_text_runs_ahead (v : Nat) (h : v ≤ euros 30000) :
    competent ⟨2027, 10, 30⟩ .addedLand (some v) = .tribunale ∧
    competent ⟨2027, 10, 31⟩ .addedLand (some v) = .giudiceDiPace := by
  have a : ¬ enlargementInForce ≤ (⟨2027, 10, 30⟩ : Date) := by decide
  have b : enlargementInForce ≤ (⟨2027, 10, 31⟩ : Date) := by decide
  simp [competent, Value.within, a, b, h]

/-- Replacing a word in a text, as an amending act orders it. -/
def replaceWord (old new : String) (text : List String) : List String :=
  text.map fun w => if w = old then new else w

/-- FINDING: the amounts of the enlargement cannot be put into the code.
    [DLGS:2017:116 art. 27] «al primo comma, la parola: […] e' sostituita dalla seguente:» orders
    "cinquemila" to become "trentamila", but D.Lgs. 149/2022 has meanwhile written "diecimila" there (and
    "venticinquemila" for "ventimila"). The replacement finds nothing and leaves the text as it is; a
    limit of thirty and fifty thousand euros needs a new act or a reading against the letter. -/
theorem amendment_finds_no_word :
    replaceWord "cinquemila" "trentamila" ["valore", "non", "superiore", "a", "diecimila", "euro"]
      = ["valore", "non", "superiore", "a", "diecimila", "euro"] ∧
    replaceWord "ventimila" "cinquantamila" ["non", "superi", "venticinquemila", "euro"]
      = ["non", "superi", "venticinquemila", "euro"] := by decide

/-! ### Value of the claim -/

/-- [RD:1940:1443 art. 10] «le domande proposte nello stesso processo contro la medesima persona si
    sommano tra loro, e gli interessi scaduti, le spese e i danni anteriori alla proposizione si sommano
    col capitale» -/
def claimValue (claims accrued : List Nat) : Nat := claims.sum + accrued.sum

/-- Two movable claims that each belong to the *giudice di pace* can leave him when joined; brought one
    by one they stay. The rule on value leaves the choice of court to who splits the claims. -/
theorem joining_can_change_court (on : Date) :
    competent on .movables (some (claimValue [euros 6000] [])) = .giudiceDiPace ∧
    competent on .movables (some (claimValue [euros 6000, euros 6000] [])) = .tribunale := by
  constructor <;> rfl

/-- Right in dispute over an immovable. -/
inductive LandRight where
  | ownership
  /-- Usufruct, use, dwelling, bare ownership, *enfiteusi*. -/
  | limited
  | easement
  deriving DecidableEq, Repr

/-- [RD:1940:1443 art. 15] «per duecento per le cause relative alla proprieta'; per cento per le cause
    relative all'usufrutto, all'uso, all'abitazione, alla nuda proprieta' e al diritto dell'enfiteuta;
    per cinquanta con riferimento al fondo servente per le cause relative alle servitu'» -/
def LandRight.multiplier : LandRight → Nat
  | .ownership => 200
  | .limited => 100
  | .easement => 50

/-- Value from the land register income. Without one the court takes the value from the file, or holds that it
    cannot be determined: [RD:1940:1443 art. 15] «ritiene la causa di valore indeterminabile». -/
def landValue (r : LandRight) (registerIncome : Nat) : Nat := registerIncome * r.multiplier

/-- What thirty thousand euros mean for a claim of ownership once the enlargement is in force: a register
    income of at most 150 euros a year. -/
theorem ownership_threshold (income : Nat) :
    competent enlargementInForce .addedLand (some (landValue .ownership income)) = .giudiceDiPace ↔
      income ≤ euros 150 := by
  have b : enlargementInForce ≤ enlargementInForce := by decide
  simp only [competent, Value.within, b, decide_true, Bool.true_and, decide_eq_true_eq]
  have e : landValue .ownership income ≤ euros 30000 ↔ income ≤ euros 150 := by
    show income * 200 ≤ 30000 * 100 ↔ income ≤ 150 * 100
    omega
  rw [← e]
  split <;> simp_all

/-! ### One judge or three -/

/-- Cases of art. 50-bis; everything else is for a single judge.
    [RD:1940:1443 art. 50-bis] «nelle cause nelle quali e' obbligatorio l'intervento del pubblico
    ministero, salvo che sia altrimenti disposto», «nelle cause devolute alle sezioni specializzate», «nelle cause di omologazione del
    concordato fallimentare e del concordato preventivo», «nei procedimenti in camera di consiglio
    disciplinati dagli articoli 737 e seguenti, salvo che sia altrimenti disposto» -/
structure TribunalCase where
  publicProsecutorRequired : Bool
  insolvencyOpposition : Bool
  specialisedSection : Bool
  compositionApproval : Bool
  judgesLiability : Bool
  inChambers : Bool
  /-- *Salvo che sia altrimenti disposto*: a law gives the case to a single judge. It counts for the
      first and the last case of the list only. -/
  otherwiseProvided : Bool

def TribunalCase.panel (c : TribunalCase) : Bool :=
  ((c.publicProsecutorRequired || c.inChambers) && !c.otherwiseProvided) || c.insolvencyOpposition ||
    c.specialisedSection || c.compositionApproval || c.judgesLiability

/-- Whether the simplified procedure may be, or has to be, used.
    [RD:1940:1443 art. 281-decies] «Quando i fatti di causa non sono controversi, oppure quando la domanda
    e' fondata su prova documentale, o e' di pronta soluzione o richiede un'istruzione non complessa, il
    giudizio e' introdotto nelle forme del procedimento semplificato.», «Nelle sole cause in cui il
    tribunale giudica in composizione monocratica, il giudizio puo' essere introdotto nelle forme del
    procedimento semplificato anche se non ricorrono i presupposti di cui al primo comma.» -/
inductive Simplified where
  | required | optional | excluded
  deriving DecidableEq, Repr

/-- `simple` is the assessment that the conditions of the first paragraph are met. -/
def simplifiedProcedure (c : TribunalCase) (simple : Bool) : Simplified :=
  if simple then .required else if c.panel then .excluded else .optional

theorem ordinary_procedure_forced_only_on_panels (c : TribunalCase) (s : Bool)
    (h : simplifiedProcedure c s = .excluded) : c.panel = true := by
  unfold simplifiedProcedure at h; split at h <;> simp_all

/-! ## Time limits counted back from the hearing -/

/-- A day on which a written act may fall due: no holiday, no Saturday. -/
def proceduralDay (d : Date) : Bool := !d.isHolidayIT && d.dayOfWeek != .saturday

/-- Cases in which the limits also run in August.
    [L:1969:742 art. 3] «In materia civile, l'articolo 1 non si applica alle cause ed ai procedimenti
    indicati nell'articolo 92 dell'ordinamento giudiziario 30 gennaio 1941, n. 12, nonche' alle controversie
    previste dagli articoli 429 e 459 del codice di procedura civile.» Labour and social security cases
    were in artt. 429 and 459 when the law was written. Reading adopted: the reference still means them. -/
inductive CivilCase where
  | ordinary | labourOrSocialSecurity | urgentByLaw
  deriving DecidableEq, Repr

def CivilCase.suspended : CivilCase → Bool
  | .ordinary => true
  | _ => false

/-- Last useful day of a limit of `n` days before the hearing. With the suspension the days of August do not
    count (`countedBack`).

    Art. 155 speaks only of a limit that is put off to the next day. Counted backwards that would leave less
    than the least number of days before the hearing that the articles below ask for. Reading adopted: the
    limit is brought forward to the last day before that is neither a holiday nor a Saturday. Whether an act
    done on the holiday itself would still be in time, the text does not say; the day given here is in time on
    every reading. -/
def beforeHearing (suspended : Bool) (n : Nat) (hearing : Date) : Date :=
  backwardExpiry proceduralDay suspended n hearing

/-- [RD:1940:1443 art. 163-bis] «termini liberi non minori di centoventi giorni se il luogo della
    notificazione si trova in Italia e di centocinquanta giorni se si trova all'estero». *Liberi*: neither
    the day of service nor that of the hearing counts, so service comes before the 120th day back. -/
def summonsTimely (suspended abroad : Bool) (served hearing : Date) : Prop :=
  served.toEpochDays < countedBack suspended (if abroad then 150 else 120) hearing

instance (s a : Bool) (d h : Date) : Decidable (summonsTimely s a d h) :=
  inferInstanceAs (Decidable (_ < _))

/-- Without the suspension this is the plain count of the days between. -/
theorem summonsTimely_iff (abroad : Bool) (served hearing : Date) :
    summonsTimely false abroad served hearing ↔
      (if abroad then 150 else 120) ≤ served.daysBetween hearing - 1 := by
  unfold summonsTimely countedBack Date.daysBetween
  cases abroad <;> simp <;> omega

/-- [RD:1940:1443 art. 166] «almeno settanta giorni prima dell'udienza di comparizione fissata nell'atto
    di citazione» -/
def defenceDue (suspended : Bool) (hearing : Date) : Date := beforeHearing suspended 70 hearing

/-- [RD:1940:1443 art. 171-ter] «almeno quaranta giorni prima dell'udienza di cui all'articolo 183»,
    «almeno venti giorni prima dell'udienza», «almeno dieci giorni prima dell'udienza» -/
def firstMemorialDue (suspended : Bool) (hearing : Date) : Date := beforeHearing suspended 40 hearing
def secondMemorialDue (suspended : Bool) (hearing : Date) : Date := beforeHearing suspended 20 hearing
def thirdMemorialDue (suspended : Bool) (hearing : Date) : Date := beforeHearing suspended 10 hearing

/-- [RD:1940:1443 art. 171-bis] «Scaduto il termine di cui all'articolo 166, entro i successivi quindici
    giorni il giudice istruttore verifica d'ufficio la regolarita' del contraddittorio.» and «Almeno
    cinquantacinque giorni prima della nuova udienza di comparizione delle parti»: both rules leave the
    judge the same day, 70 - 15 = 55 days before the hearing (away from August). -/
theorem preliminary_check_consistent (hearing : Date) (h : Modern hearing) :
    ((hearing.addDays (-70)).addDays 15).toEpochDays = (hearing.addDays (-55)).toEpochDays := by
  unfold Modern at h
  have e := toEpochDays_addDays hearing (-70) (by omega)
  have f := toEpochDays_addDays hearing (-55) (by omega)
  rw [toEpochDays_addDays _ _ (by omega), e, f]; omega

/-- For every hearing day, whatever the holidays and with August or without, the written stage keeps its
    order, and the time between defence and first memorial is never shorter than twenty days. -/
theorem written_stage_ordered (suspended : Bool) (hearing : Date) (h : Modern hearing) (hd : hearing.day ≤ 31) :
    defenceDue suspended hearing < firstMemorialDue suspended hearing ∧
    20 ≤ (defenceDue suspended hearing).daysBetween (firstMemorialDue suspended hearing) ∧
    firstMemorialDue suspended hearing < secondMemorialDue suspended hearing ∧
    secondMemorialDue suspended hearing ≤ thirdMemorialDue suspended hearing ∧
    thirdMemorialDue suspended hearing < hearing := by
  have a := backwardExpiry_bounds proceduralDay suspended 70 hearing h hd (by decide)
  have b := backwardExpiry_bounds proceduralDay suspended 40 hearing h hd (by decide)
  have c := backwardExpiry_bounds proceduralDay suspended 20 hearing h hd (by decide)
  have d := backwardExpiry_bounds proceduralDay suspended 10 hearing h hd (by decide)
  have ab := countedBack_apart suspended 40 30 hearing
  have bc := countedBack_apart suspended 20 20 hearing
  have cd := countedBack_apart suspended 10 10 hearing
  have dh := countedBack_bounds suspended 10 hearing hd
  simp only [Nat.reduceAdd] at ab bc cd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (backwardExpiry _ _ 70 _).toEpochDays < (backwardExpiry _ _ 40 _).toEpochDays; omega
  · show 20 ≤ (backwardExpiry _ _ 40 _).toEpochDays - (backwardExpiry _ _ 70 _).toEpochDays; omega
  · show (backwardExpiry _ _ 40 _).toEpochDays < (backwardExpiry _ _ 20 _).toEpochDays; omega
  · show (backwardExpiry _ _ 20 _).toEpochDays ≤ (backwardExpiry _ _ 10 _).toEpochDays; omega
  · show (backwardExpiry _ _ 10 _).toEpochDays < hearing.toEpochDays; omega

/-- The 120 free days are less than they look: a defendant served in Italy on the last useful day has 51
    days to enter his defence, and up to ten fewer when the limit falls on holidays. -/
theorem defence_time (suspended : Bool) (served hearing : Date) (h : Modern hearing) (hd : hearing.day ≤ 31)
    (k : summonsTimely suspended false served hearing) :
    41 ≤ served.daysBetween (defenceDue suspended hearing) := by
  have a := backwardExpiry_bounds proceduralDay suspended 70 hearing h hd (by decide)
  have b := countedBack_apart suspended 70 50 hearing
  unfold summonsTimely at k
  simp only [Nat.reduceAdd, Bool.false_eq_true, ite_false] at b k
  show 41 ≤ (backwardExpiry _ _ 70 _).toEpochDays - served.toEpochDays
  omega

/-- A hearing on Tuesday 6 July 2027, 121 days after service on 7 March: the defence is due 70 days
    before, on Tuesday 27 April, 51 days after service. -/
theorem defence_time_example :
    summonsTimely true false ⟨2027, 3, 7⟩ ⟨2027, 7, 6⟩ ∧ ¬ summonsTimely true false ⟨2027, 3, 8⟩ ⟨2027, 7, 6⟩ ∧
    defenceDue true ⟨2027, 7, 6⟩ = ⟨2027, 4, 27⟩ ∧
    Date.daysBetween ⟨2027, 3, 7⟩ ⟨2027, 4, 27⟩ = 51 := by decide +kernel

/-- For a hearing on 20 September 2027 the defence is due on Friday 11 June; in a labour case, where August
    counts, seventy days before is Monday 12 July. -/
theorem defence_over_august :
    defenceDue CivilCase.ordinary.suspended ⟨2027, 9, 20⟩ = ⟨2027, 6, 11⟩ ∧
    beforeHearing CivilCase.labourOrSocialSecurity.suspended 70 ⟨2027, 9, 20⟩ = ⟨2027, 7, 12⟩ := by
  decide +kernel

/-- FINDING: [RD:1940:1443 art. 616] «sono ridotti della meta' anche i termini di cui agli articoli 165,
    166, 171-bis e 171-ter» halves the fifteen, forty-five and fifty-five days of art. 171-bis, which are
    odd, and no rule says how to round. Half of 70 and half of 15 do not meet at half of 55 when both are
    rounded in the same direction for the judge's check. -/
theorem halved_check_has_no_whole_day :
    15 % 2 = 1 ∧ 45 % 2 = 1 ∧ 55 % 2 = 1 ∧ 70 / 2 - 15 / 2 ≠ 55 / 2 ∧
      70 / 2 - (15 + 1) / 2 ≠ (55 + 1) / 2 := by decide

/-! ## Time limits for appeals -/

inductive Remedy where
  | appello
  /-- Revocation for reasons that show from the judgment itself (nos. 4 and 5 of art. 395). -/
  | revocazione
  | cassazione
  deriving DecidableEq, Repr

/-- [RD:1940:1443 art. 325] «Il termine per proporre l'appello, la revocazione e l'opposizione di terzo di
    cui all'articolo 404, secondo comma, e' di trenta giorni.», «Il termine per proporre il ricorso per
    cassazione e' di giorni sessanta.» -/
def Remedy.shortDays : Remedy → Nat
  | .appello | .revocazione => 30
  | .cassazione => 60

/-- [RD:1940:1443 art. 326] «decorrono dalla notificazione della sentenza, sia per il soggetto notificante
    che per il destinatario della notificazione» -/
def shortLimit (suspended : Bool) (r : Remedy) (served : Date) : Date :=
  judicialExpiry suspended served (.days r.shortDays)

/-- [RD:1940:1443 art. 327] «Indipendentemente dalla notificazione, l'appello, il ricorso per cassazione e
    la revocazione per i motivi indicati nei numeri 4 e 5 dell'articolo 395 non possono proporsi dopo
    decorsi sei mesi dalla pubblicazione della sentenza.» -/
def longLimit (suspended : Bool) (published : Date) : Date :=
  judicialExpiry suspended published (.months 6)

/-- Last day for the remedy: the earlier of the two limits. Not modelled: the exception for the party who
    never knew of the case, and the extraordinary remedies that run from a discovery. -/
def remedyLimit (c : CivilCase) (r : Remedy) (published : Date) (served : Option Date) : Date :=
  match served with
  | none => longLimit c.suspended published
  | some s => Date.min (shortLimit c.suspended r s) (longLimit c.suspended published)

/-- Service of the judgment can only shorten the time for a remedy. -/
theorem service_never_extends (c : CivilCase) (r : Remedy) (p s : Date) :
    remedyLimit c r p (some s) ≤ remedyLimit c r p none := Date.min_le_right _ _

/-- Service whose short limit would end after the long one changes nothing: a judgment that has become
    final is not reopened. -/
theorem late_service_is_idle (c : CivilCase) (r : Remedy) (p s : Date)
    (h : longLimit c.suspended p < shortLimit c.suspended r s) :
    remedyLimit c r p (some s) = longLimit c.suspended p := by
  have h' : ¬ shortLimit c.suspended r s ≤ longLimit c.suspended p := by
    have a : (longLimit c.suspended p).toEpochDays < (shortLimit c.suspended r s).toEpochDays := h
    intro k
    have b : (shortLimit c.suspended r s).toEpochDays ≤ (longLimit c.suspended p).toEpochDays := k
    omega
  simp [remedyLimit, Date.min, h']

/-- The short time itself is always given in full, whatever the day of service. -/
theorem short_time_is_full (b : Bool) (r : Remedy) (s : Date) (h : Modern s) (hd : s.day ≤ 31) :
    r.shortDays ≤ s.daysBetween (shortLimit b r s) := by
  have := judicialExpiry_covers b s r.shortDays h hd
  unfold Date.daysBetween shortLimit; omega

/-- A judgment published on 12 January 2027. Without service the appeal is open until 12 July; served on 1
    March it ends on 31 March; served on 30 June it still ends on 12 July. -/
theorem appeal_example :
    remedyLimit .ordinary .appello ⟨2027, 1, 12⟩ none = ⟨2027, 7, 12⟩ ∧
    remedyLimit .ordinary .appello ⟨2027, 1, 12⟩ (some ⟨2027, 3, 1⟩) = ⟨2027, 3, 31⟩ ∧
    remedyLimit .ordinary .appello ⟨2027, 1, 12⟩ (some ⟨2027, 6, 30⟩) = ⟨2027, 7, 12⟩ := by decide

/-- The suspension makes the long limit leap. Of two judgments, the one published on 29
    January 2027 is open to appeal until 29 July, and the one published three days later until 1
    September: three days of difference in publication become 34 days of difference in time. In a labour
    case the second limit ends on 2 August, the first working day after Sunday 1 August. -/
theorem august_leap :
    remedyLimit .ordinary .appello ⟨2027, 1, 29⟩ none = ⟨2027, 7, 29⟩ ∧
    remedyLimit .ordinary .appello ⟨2027, 2, 1⟩ none = ⟨2027, 9, 1⟩ ∧
    remedyLimit .labourOrSocialSecurity .appello ⟨2027, 2, 1⟩ none = ⟨2027, 8, 2⟩ := by decide

/-- [RD:1940:1443 art. 334] «possono proporre impugnazione incidentale anche quando per esse e' decorso il
    termine o hanno fatto acquiescenza alla sentenza. In tal caso, se l'impugnazione principale e'
    dichiarata inammissibile o improcedibile, l'impugnazione incidentale perde ogni efficacia.» -/
def crossAppealEffective (inTime mainAdmissible : Bool) : Bool := inTime || mainAdmissible

/-- Only a late cross-appeal lives and dies with the main one. -/
theorem late_cross_appeal_depends (t m : Bool) (h : crossAppealEffective t m ≠ m) : t = true := by
  cases t <;> cases m <;> simp_all [crossAppealEffective]

/-! ## Costs -/

/-- Value up to which a party may appear alone before the *giudice di pace*. [RD:1940:1443 art. 82] «sono
    sostituite dalle seguenti: euro 1.100». Reading adopted: the new amount holds although the words that it
    replaces do not stand in the article (see the next theorem). -/
def withoutLawyerLimit : Nat := euros 1100

/-- FINDING: the text of [RD:1940:1443 art. 82] «nelle cause il cui valore non eccede lire un milione» was
    never brought up to date, because the amendment of 2011 replaces the words "euro 516,46", which are
    only the conversion of a million lire (at 1936.27 lire to the euro, a rate that this text does not give) and
    do not stand in the article. The consolidated text therefore still shows a limit less than half of the one
    meant. -/
theorem million_lire_is_not_the_limit :
    1000000 * 10000 / 193627 = 51645 ∧ 2 * 51646 < withoutLawyerLimit := by decide

/-- [RD:1940:1443 art. 91] «Nelle cause previste dall'articolo 82, primo comma, le spese, competenze ed
    onorari liquidati dal giudice non possono superare il valore della domanda.» These are cases before the
    *giudice di pace*; before the *tribunale* there is no cap. -/
def costsAwarded (value assessed : Nat) : Nat :=
  if value ≤ withoutLawyerLimit then min assessed value else assessed

/-- FINDING: the cap ends in a cliff. With costs assessed at 3,000 euros, the loser of a claim of 1,100
    euros owes 1,100, and the loser of a claim one cent higher owes 3,000. -/
theorem costs_cliff :
    costsAwarded (euros 1100) (euros 3000) = euros 1100 ∧
    costsAwarded (euros 1100 + 1) (euros 3000) = euros 3000 := by decide

theorem costs_monotone (v w c : Nat) (h : v ≤ w) : costsAwarded v c ≤ costsAwarded w c := by
  unfold costsAwarded
  split <;> split <;> omega

/-- Costs accrued after a settlement proposal fall on the winner who refused it.
    [RD:1940:1443 art. 91] «Se accoglie la domanda in misura non superiore all'eventuale proposta
    conciliativa, condanna la parte che ha rifiutato senza giustificato motivo la proposta al pagamento
    delle spese del processo maturate dopo la formulazione della proposta, salvo quanto disposto dal secondo
    comma dell'articolo 92»: the costs can still be set off (`SetOffGrounds`). -/
def refusalPunished (awarded proposal : Nat) (justified : Finding) : Option Bool :=
  if awarded ≤ proposal then justified.decide false true else some false

/-- Who obtains more than was offered never pays for having refused. -/
theorem better_award_is_safe (a p : Nat) (j : Finding) (h : p < a) :
    refusalPunished a p j = some false := by
  have h' : ¬ a ≤ p := by omega
  simp [refusalPunished, h']

/-- Grounds on which the judge may set off the costs.
    [RD:1940:1443 art. 92] «Se vi e' soccombenza reciproca ovvero nel caso di assoluta novita' della
    questione trattata o mutamento della giurisprudenza rispetto alle questioni dirimenti», widened by the
    Constitutional Court (77/2018): «anche qualora sussistano altre analoghe gravi ed eccezionali
    ragioni». After a settlement in court: «le spese si intendono compensate, salvo che le parti stesse
    abbiano diversamente convenuto». -/
structure SetOffGrounds where
  mutualDefeat : Bool
  novelQuestion : Bool
  changedCaseLaw : Bool
  otherGraveReasons : Finding

def SetOffGrounds.allowed (g : SetOffGrounds) : Bool :=
  g.mutualDefeat || g.novelQuestion || g.changedCaseLaw || g.otherGraveReasons.isEstablished

/-! ## Enforcement -/

/-- Days after service of the *precetto* on which execution may begin.
    [RD:1940:1443 art. 480] «entro un termine non minore di dieci giorni, salva l'autorizzazione di cui
    all'articolo 482»
    [RD:1940:1443 art. 482] «in ogni caso non prima che siano decorsi dieci giorni dalla notificazione di esso»
    [RD:1940:1443 art. 481] «Il precetto diventa inefficace, se nel termine di novanta giorni dalla sua
    notificazione non e' iniziata l'esecuzione.» Not modelled: the leave to begin at once (art. 482), and an
    opposition, during which the ninety days are suspended (art. 481). -/
def executionMayBegin (allowed day : Nat) : Prop := max allowed 10 < day ∧ day ≤ 90

instance (a d : Nat) : Decidable (executionMayBegin a d) := inferInstanceAs (Decidable (_ ∧ _))

/-- FINDING: art. 480 sets a least time to comply and no greatest one. A creditor who grants ninety days
    or more has served a *precetto* that lapses before the time has run, unless an opposition suspends the
    ninety days ([RD:1940:1443 art. 481] «il termine rimane sospeso») or the court allows an earlier start. -/
theorem generous_precetto_is_void (allowed : Nat) :
    (∃ day, executionMayBegin allowed day) ↔ allowed < 90 := by
  constructor
  · rintro ⟨d, h1, h2⟩; omega
  · intro h; exact ⟨90, by omega, Nat.le_refl _⟩

/-- Days after the attachment on which sale or assignment may be requested.
    [RD:1940:1443 art. 501] «non puo' essere proposta se non decorsi dieci giorni dal pignoramento, tranne che
    per le cose deteriorabili»
    [RD:1940:1443 art. 497] «Il pignoramento perde efficacia quando dal suo compimento sono trascorsi
    quarantacinque giorni senza che sia stata richiesta l'assegnazione o la vendita.» -/
def saleMayBeRequested (perishable : Bool) (day : Nat) : Prop := (perishable ∨ 10 < day) ∧ day ≤ 45

/-- Formal defects of the title or *precetto*: [RD:1940:1443 art. 617] «nel termine perentorio di venti
    giorni dalla notificazione del titolo esecutivo o del precetto», «prima che sia iniziata l'esecuzione».
    Once execution has begun, only oppositions «che sia stato impossibile proporre prima dell'inizio
    dell'esecuzione» and those on the service of the title or *precetto* (`laterRoute`): «venti giorni dal primo
    atto di esecuzione».

    `day` and `begun` (first act of execution, if there was one) are counted from the service. -/
def formalOppositionOpen (day : Nat) (begun : Option Nat) (laterRoute : Bool) : Prop :=
  match begun with
  | none => day ≤ 20
  | some s => laterRoute = true ∧ day ≤ s + 20

instance (d : Nat) (b : Option Nat) (l : Bool) : Decidable (formalOppositionOpen d b l) := by
  unfold formalOppositionOpen; split <;> infer_instance

/-- With the shortest *precetto* execution may begin before the twenty days are over, and by the letter that ends
    the time of a debtor who could have opposed the form before. -/
theorem execution_may_overtake_opposition :
    executionMayBegin 10 11 ∧ formalOppositionOpen 11 none false ∧
    ¬ formalOppositionOpen 11 (some 11) false := by decide

/-- Application to replace the attached things by money (*conversione*).
    [RD:1940:1443 art. 495] «una somma non inferiore a un sesto dell'importo del credito per cui e' stato
    eseguito il pignoramento e dei crediti dei creditori intervenuti», «con rateizzazioni mensili entro il
    termine massimo di quarantotto mesi», «L'istanza puo' essere avanzata una sola volta a pena di
    inammissibilita'.» Instalments are for the court to grant, for good reasons, and only when the attached things
    are immovables or movables: «Quando le cose pignorate siano costituite da beni immobili o cose mobili». -/
def conversionAdmissible (debt paid deposit : Nat) (first saleOrdered : Bool) : Prop :=
  first = true ∧ saleOrdered = false ∧ debt - paid ≤ 6 * deposit

/-- [RD:1940:1443 art. 495] «ometta o ritardi di oltre trenta giorni il versamento anche di una sola delle
    rate» -/
def instalmentsLapse (delays : List Nat) : Prop := ∃ d ∈ delays, 30 < d

/-- What remains for instalments after an admissible deposit is at most five sixths, so 48 equal
    instalments need not exceed 1/57.6 of the debt each, before interest and the costs of execution. -/
theorem conversion_remainder (debt deposit : Nat) (h : conversionAdmissible debt 0 deposit true false) :
    6 * (debt - deposit) ≤ 5 * debt := by
  have := h.2.2
  omega

/-! ## Limits on the attachment of wages and pensions -/

/-- [RD:1940:1443 art. 545] «Tali somme possono essere pignorate nella misura di un quinto per i tributi
    dovuti allo Stato, alle province e ai comuni, ed in eguale misura per ogni altro credito.» -/
def wageAttachable (wage : Nat) : Nat := wage / 5

/-- [RD:1940:1443 art. 545] «Il pignoramento per il simultaneo concorso delle cause indicate
    precedentemente non puo' estendersi oltre alla meta' dell'ammontare delle somme predette.» The share
    for maintenance claims is set by the court. -/
def wageAttachableTogether (wage maintenance : Nat) (taxes otherDebts : Bool) : Nat :=
  min (wage / 2) (maintenance + (if taxes then wage / 5 else 0) + (if otherDebts then wage / 5 else 0))

/-- Half of the wage always stays, whatever concurs. -/
theorem half_wage_is_safe (w m : Nat) (t o : Bool) :
    2 * wageAttachableTogether w m t o ≤ w := by
  have : wageAttachableTogether w m t o ≤ w / 2 := Nat.min_le_left _ _
  omega

/-- [RD:1940:1443 art. 545] «per un ammontare corrispondente al doppio della misura massima mensile
    dell'assegno sociale, con un minimo di 1.000 euro» -/
def pensionFloor (socialAllowance : Nat) : Nat := max (2 * socialAllowance) (euros 1000)

/-- [RD:1940:1443 art. 545] «La parte eccedente tale ammontare e' pignorabile nei limiti previsti dal
    terzo, dal quarto e dal quinto comma» -/
def pensionAttachable (socialAllowance pension : Nat) : Nat :=
  (pension - pensionFloor socialAllowance) / 5

/-- [RD:1940:1443 art. 545] «possono essere pignorate, per l'importo eccedente il triplo dell'assegno
    sociale, quando l'accredito ha luogo in data anteriore al pignoramento» -/
def creditedAttachable (socialAllowance balance : Nat) : Nat := balance - 3 * socialAllowance

/-- FINDING: the protected pension of art. 545 has no counterpart there for wages attached at the employer's. By
    this article a wage earner is left with four fifths of any wage, however low, so that whoever earns more
    than a pensioner can be left with less. The limits of special laws, which the article keeps, are not
    modelled. -/
theorem pensioner_keeps_more (a : Nat) :
    ∃ wage pension, pension < wage ∧
      wage - wageAttachable wage < pension - pensionAttachable a pension := by
  refine ⟨euros 1100, euros 1000, by decide, ?_⟩
  have h : euros 1000 - pensionFloor a = 0 :=
    Nat.sub_eq_zero_of_le (Nat.le_max_right _ _)
  unfold pensionAttachable
  rw [h]; decide

/-- FINDING: the same wage is protected in two ways that cross. Taken from the employer one fifth is
    attachable; once it lies on the account, everything above three social allowances is. The creditor
    does better by waiting for payday exactly when the wage exceeds 15/4 of the allowance. -/
theorem waiting_for_payday_pays (a w : Nat) (h : 5 ∣ w) :
    wageAttachable w < creditedAttachable a w ↔ 15 * a < 4 * w := by
  unfold wageAttachable creditedAttachable
  obtain ⟨k, rfl⟩ := h
  omega

/-- Below three allowances the account protects a wage that the employer would have had to pay in part. -/
theorem low_wage_safe_on_account (a w : Nat) (h : w ≤ 3 * a) : creditedAttachable a w = 0 :=
  Nat.sub_eq_zero_of_le h

end ItalianLaw.Public.CivilProcedure
