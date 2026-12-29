import ItalianLaw.Core.Time
import ItalianLaw.Public.Days

/-!
# Administrative procedure

L. 7 August 1990, n. 241: time limits, silence, certified notice of starting an activity (SCIA), annulment on
the administration's own motion, access to documents. Whether an act is unlawful, and whether the public
interest calls for its annulment, are inputs.

Not modelled: the choice between the forms of the conference of services beyond their time limits, the
compensation for delay of art. 2-bis, agreements, and the laws of regions and municipalities.

    LEFT OUT L:1990:241 2: limits set by a law of its own for a procedure, those of the supervisory authorities (paragraph 5), and the time for technical opinions of art. 17
    LEFT OUT L:1990:241 10-bis: competitions and the applications to social security bodies, for which no notice of the reasons is given
    LEFT OUT L:1990:241 14-bis: the simultaneous form, meetings, longer times under Union law, and what silence in the conference means
    LEFT OUT L:1990:241 17-bis: procedures in which Union law asks for an express act
    LEFT OUT L:1990:241 19: which acts a notice can replace, financial activities (paragraph 4-bis), building law, penalties for false statements
    LEFT OUT L:1990:241 20: the certificate that silence has become consent (paragraph 2-bis)
    LEFT OUT L:1990:241 21-novies: validation of a voidable act (paragraph 2)
    LEFT OUT L:1990:241 21-quater: when acts are carried out
    LEFT OUT L:1990:241 25: costs of copies
    LEFT OUT L:1990:241 29: agreements that take further cases out of these rules
    LEFT OUT DPR:2000:445 75: the penal rules of art. 76 and the ban on further benefits
-/

namespace ItalianLaw.Public.AdministrativeProcedure

open ItalianLaw.Core ItalianLaw.Public

/-! ## Time for the decision -/

/-- Who has set the time limit.
    [L:1990:241 art. 2] «devono concludersi entro il termine di trenta giorni», «i termini non superiori a
    novanta giorni», «I termini ivi previsti non possono comunque superare i centottanta giorni, con la sola
    esclusione dei procedimenti di acquisto della cittadinanza italiana e di quelli riguardanti
    l'immigrazione.» -/
inductive TimeLimit where
  | byLaw
  | byDecree (days : Nat)
  | byComplexDecree (days : Nat) (citizenshipOrImmigration : Bool)
  deriving DecidableEq, Repr

def TimeLimit.valid : TimeLimit → Prop
  | .byLaw => True
  | .byDecree d => d ≤ 90
  | .byComplexDecree d exempt => exempt = true ∨ d ≤ 180

def TimeLimit.days : TimeLimit → Nat
  | .byLaw => 30
  | .byDecree d => d
  | .byComplexDecree d _ => d

/-- Request for information. [L:1990:241 art. 2] «possono essere sospesi, per una sola volta e per un periodo
    non superiore a trenta giorni» -/
def daysWithRequest (t : TimeLimit) (suspension : Nat) : Nat := t.days + min 30 suspension

/-- Whoever may take over when the time is past.
    [L:1990:241 art. 2] «esercita il potere sostitutivo e, entro un termine pari alla meta' di quello
    originariamente previsto, conclude il procedimento» -/
def substituteDays (t : TimeLimit) : Nat := t.days / 2

/-- Outside citizenship and immigration these limits together never pass 300 days, the substitute included.
    The time taken by a notice under art. 10-bis comes on top. -/
theorem absolute_bound (t : TimeLimit) (s : Nat) (h : t.valid)
    (k : ∀ d, t ≠ .byComplexDecree d true) : daysWithRequest t s + substituteDays t ≤ 300 := by
  unfold daysWithRequest substituteDays
  cases t with
  | byLaw => simp [TimeLimit.days]; omega
  | byDecree d => simp only [TimeLimit.valid, TimeLimit.days] at *; omega
  | byComplexDecree d e =>
    cases e with
    | true => exact absurd rfl (k d)
    | false => simp only [TimeLimit.valid, TimeLimit.days, Bool.false_eq_true, false_or] at *; omega

/-! ### Notice of the reasons against the application -/

/-- [L:1990:241 art. 10-bis] «sospende i termini di conclusione dei procedimenti, che ricominciano a decorrere
    dieci giorni dopo la presentazione delle osservazioni o, in mancanza delle stesse, dalla scadenza del
    termine di cui al secondo periodo», which is «dieci giorni dal ricevimento della comunicazione».
    The day on which time runs again, counted from the notice. -/
def resumesAfter (observationsOn : Option Nat) : Nat :=
  match observationsOn with
  | some d => d + 10
  | none => 10

/-- Days from the application to the last day of the decision, when the notice comes on day `noticeOn`.
    `fresh`: the whole term starts again instead of the rest of it. -/
def lastDayWithNotice (fresh : Bool) (total noticeOn : Nat) (observationsOn : Option Nat) : Nat :=
  noticeOn + resumesAfter observationsOn + (if fresh then total else total - noticeOn)

/-- FINDING: [L:1990:241 art. 10-bis] says «sospende» and «ricominciano a decorrere» in one sentence, which are the
    words for a suspension and for a new start. The two readings differ by exactly the days already used,
    so that a notice on the last day either leaves nothing or doubles the time. The text does not settle it:
    `fresh` is an argument. -/
theorem suspension_or_restart (total n : Nat) (o : Option Nat) (h : n ≤ total) :
    lastDayWithNotice true total n o = lastDayWithNotice false total n o + n := by
  unfold lastDayWithNotice; simp; omega

/-- If the notice only suspends, it costs the applicant who answers in time at most twenty days. -/
theorem observations_cost (total n d : Nat) (h : n ≤ total) (hd : d ≤ 10) :
    lastDayWithNotice false total n (some d) ≤ total + 20 := by
  unfold lastDayWithNotice resumesAfter; simp; omega

/-! ## Silence as consent -/

/-- Matters left out of silent consent.
    [L:1990:241 art. 20] «Le disposizioni del presente articolo non si applicano agli atti e procedimenti
    riguardanti il patrimonio culturale e paesaggistico, l'ambiente, la tutela dal rischio idrogeologico, la
    difesa nazionale, la pubblica sicurezza, l'immigrazione, l'asilo e la cittadinanza, la salute e la
    pubblica incolumita'», nor to other cases named there: where Union law asks for an express act, where a law
    makes silence a refusal, and what the government lists by decree. All these are `excludedMatter`.
    [L:1990:241 art. 20] «Fatta salva l'applicazione dell'articolo 19». -/
structure Application where
  limit : TimeLimit
  received : Date
  excludedMatter : Bool
  /-- Received by the competent office, with object and reasons that can be told. -/
  wellFormed : Bool
  /-- Days of the only suspension for information. -/
  suspension : Nat
  /-- Days added by a notice of the reasons against the application, which [L:1990:241 art. 20] «Si applicano
      gli articoli 2, comma 7, e 10-bis» extends to silent consent; see `lastDayWithNotice`. -/
  noticeDays : Nat
  /-- The office called a conference of services in time: [L:1990:241 art. 20] «puo' indire, entro trenta
      giorni dalla presentazione dell'istanza di cui al comma 1, una conferenza di servizi». -/
  conferenceCalled : Bool

/-- Last day to refuse. [L:1990:241 art. 20] «il silenzio dell'amministrazione competente equivale a
    provvedimento di accoglimento della domanda, senza necessita' di ulteriori istanze o diffide, se la
    medesima amministrazione non comunica all'interessato, nel termine di cui all'articolo 2, commi 2 o 3, il
    provvedimento di diniego, ovvero non procede ai sensi del comma 2.»

    `none`: silence never becomes consent. -/
def refusalBy (a : Application) : Option Date :=
  if a.excludedMatter ∨ a.wellFormed = false ∨ a.conferenceCalled then none
  else some (a.received.addDays (daysWithRequest a.limit a.suspension + a.noticeDays : Nat))

/-- Whether the text ties consent to the silence after this limit; `false`: it does not decide.

    FINDING: art. 20 refers to paragraphs 2 and 3 of art. 2 and not to paragraph 4, which allows limits
    between 91 and 180 days. For these it names no day on which silence would become consent, although it
    does not list them among the exceptions and says [L:1990:241 art. 20] «Il silenzio assenso non si forma nei
    soli casi in cui la domanda non sia stata ricevuta dalla amministrazione competente o sia priva degli
    elementi indispensabili». On the other side paragraph 4 of art. 2 sets the longer limits by the same
    decrees, [L:1990:241 art. 2] «i decreti di cui al comma 3». Whether silence is consent there stays open. -/
def TimeLimit.silenceNamed : TimeLimit → Bool
  | .byComplexDecree _ _ => false
  | _ => true

inductive Outcome where
  | granted | refused | pending
  /-- The limit has passed in silence and the text does not say what that means. -/
  | undecided
  deriving DecidableEq, Repr

/-- State on `today`, given the day on which a refusal was communicated.
    [L:1990:241 art. 2] «adottate dopo la scadenza dei termini», «sono inefficaci, fermo restando quanto
    previsto dall'articolo 21-nonies» -/
def outcome (a : Application) (refusal : Option Date) (today : Date) : Outcome :=
  match refusalBy a with
  | none => if refusal.any (· ≤ today) then .refused else .pending
  | some last =>
      if refusal.any (fun r => decide (r ≤ last) && decide (r ≤ today)) then .refused
      else if last < today then (if a.limit.silenceNamed then .granted else .undecided) else .pending

/-- A refusal after the last day has no effect: the application has been granted. -/
theorem late_refusal_is_void (a : Application) (last r today : Date) (h : refusalBy a = some last)
    (hn : a.limit.silenceNamed = true) (hr : last < r) (ht : last < today) : outcome a (some r) today = .granted := by
  have h' : ¬ r ≤ last := by
    have x : last.toEpochDays < r.toEpochDays := hr
    intro k
    have y : r.toEpochDays ≤ last.toEpochDays := k
    omega
  simp [outcome, h, h', ht, hn]

/-- In an excluded matter silence never helps, however long. -/
theorem excluded_stays_pending (a : Application) (today : Date) (h : a.excludedMatter = true) :
    outcome a none today = .pending := by simp [outcome, refusalBy, h]

theorem silence_example :
    let a : Application := ⟨.byLaw, ⟨2027, 3, 1⟩, false, true, 0, 0, false⟩
    outcome a none ⟨2027, 3, 31⟩ = .pending ∧ outcome a none ⟨2027, 4, 1⟩ = .granted ∧
    outcome a (some ⟨2027, 4, 2⟩) ⟨2027, 4, 2⟩ = .granted ∧
    outcome { a with noticeDays := 20 } none ⟨2027, 4, 1⟩ = .pending ∧
    outcome { a with limit := .byComplexDecree 120 false } none ⟨2030, 1, 1⟩ = .undecided := by decide

/-- Assent of other administrations, in days, if no other limit is set and the time is not interrupted once by
    a request for further inquiry (thirty more days from the reply).
    [L:1990:241 art. 17-bis] «entro trenta giorni dal ricevimento dello schema di provvedimento», and for
    environment, landscape, heritage and health, «ove disposizioni di legge o i provvedimenti di cui all'articolo
    2 non prevedano un termine diverso», «e' di novanta giorni dal ricevimento della richiesta»;
    «Decorsi i suddetti termini senza che sia stato comunicato l'assenso, il concerto o il nulla osta, lo
    stesso si intende acquisito.» -/
def assentDays (sensitive : Bool) : Nat := if sensitive then 90 else 30

/-- The conference in simplified form, in days after it was called.
    [L:1990:241 art. 14-bis] «comunque non superiore a trenta giorni», and with a sensitive interest «il
    suddetto termine e' fissato in sessanta giorni», «fermo restando l'obbligo di rispettare il termine
    finale di conclusione del procedimento» -/
def conferenceDays (sensitive : Bool) : Nat := if sensitive then 60 else 30

/-- FINDING: where no law or decree sets another limit, the steps between administrations cannot fit into the
    procedure they belong to. The conference with a sensitive interest has a fixed term of sixty days and
    art. 17-bis gives ninety, while the procedure has thirty, and art. 14-bis declares the final limit
    untouched. The limit can only be kept if the others answer before their time. -/
theorem steps_exceed_procedure :
    TimeLimit.byLaw.days < conferenceDays true ∧ TimeLimit.byLaw.days < assentDays true ∧
    TimeLimit.byLaw.days ≤ conferenceDays false := by decide

/-- The sensitive interests keep thirty days more outside the conference than inside it, and
    everybody else the same time. -/
theorem conference_is_never_slower (s : Bool) : conferenceDays s ≤ assentDays s := by cases s <;> decide

/-! ## Annulment on the administration's own motion -/

/-- [L:1990:241 art. 21-novies] «entro un termine ragionevole, comunque non superiore a sei mesi dal momento
    dell'adozione dei provvedimenti di autorizzazione o di attribuzione di vantaggi economici, inclusi i casi
    in cui il provvedimento si sia formato ai sensi dell'articolo 20», and beyond it for acts obtained by
    «condotte costituenti reato, accertate con sentenza passata in giudicato». The source files the article
    under the label 21-novies; its heading is 21-nonies. -/
structure Annulment where
  adopted : Date
  /-- Authorisation or economic advantage; the other acts have only the reasonable term. -/
  favourable : Bool
  unlawful : Bool
  /-- One of the cases of art. 21-octies(2): only rules of procedure or form were broken, and
      [L:1990:241 art. 21-octies] «per la natura vincolata del provvedimento, sia palese che il suo contenuto
      dispositivo non avrebbe potuto essere diverso da quello in concreto adottato», or only the notice of the
      start was missing and the content would have been the same. The latter case [L:1990:241 art. 21-octies]
      «non si applica al provvedimento adottato in violazione dell'articolo 10-bis.» -/
  sameContentAnyway : Bool
  publicInterest : Bool
  reasonableTerm : Bool
  crimeFinallyJudged : Bool

/-- A crime finally judged lifts only the six months, [L:1990:241 art. 21-novies] «anche dopo la scadenza del
    termine di sei mesi di cui al comma 1»; of the reasonable term the paragraph says nothing, so it is still
    asked for. -/
def Annulment.allowed (a : Annulment) (on : Date) : Bool :=
  a.unlawful && !a.sameContentAnyway && a.publicInterest && a.reasonableTerm &&
    (!a.favourable || decide (on ≤ a.adopted.addMonths 6) || a.crimeFinallyJudged)

/-- After six months a favourable act stands, unless a crime has been finally established. -/
theorem favourable_act_stands (a : Annulment) (d : Date) (h : a.favourable = true)
    (k : a.crimeFinallyJudged = false) (late : a.adopted.addMonths 6 < d) : a.allowed d = false := by
  have n : ¬ d ≤ a.adopted.addMonths 6 := by
    have x : (a.adopted.addMonths 6).toEpochDays < d.toEpochDays := late
    intro q
    have y : d.toEpochDays ≤ (a.adopted.addMonths 6).toEpochDays := q
    omega
  simp [Annulment.allowed, h, k, n]

/-- FINDING: after six months a favourable act obtained by a falsehood that is discovered but not yet finally
    judged can no longer be annulled. The administration that holds the proof in the seventh month must wait
    for the criminal judgment. Another way stays open, [L:1990:241 art. 21-novies] «fatta salva l'applicazione […] delle
    sanzioni previste dal capo VI del testo unico»: for a false declaration, the loss of
    [DPR:2000:445 art. 75] «benefici eventualmente conseguenti al provvedimento emanato sulla base della
    dichiarazione non veritiera», for which no time limit is written. -/
theorem falsehood_waits_for_judgment :
    let a : Annulment := ⟨⟨2027, 1, 10⟩, true, true, false, true, true, false⟩
    a.allowed ⟨2027, 7, 10⟩ = true ∧ a.allowed ⟨2027, 7, 11⟩ = false ∧
    { a with crimeFinallyJudged := true }.allowed ⟨2032, 1, 1⟩ = true := by decide

/-- Suspension of a favourable act (authorization or economic advantage), for which the power of annulment has a
    fixed limit; for other acts there is only the reasonable term. [L:1990:241 art. 21-quater] «La sospensione non puo' comunque essere disposta o
    perdurare oltre i termini per l'esercizio del potere di annullamento di cui all'articolo 21-nonies.» -/
def suspensionEnds (adopted planned : Date) : Date := Date.min planned (adopted.addMonths 6)

theorem suspension_bounded (a p : Date) : suspensionEnds a p ≤ a.addMonths 6 := Date.min_le_right _ _

/-! ## Notice of starting an activity (SCIA) -/

/-- [L:1990:241 art. 19] «puo' essere iniziata, anche nei casi di cui all'articolo 19-bis, comma 2, dalla data
    della presentazione della segnalazione», «nel termine di sessanta giorni dal ricevimento della
    segnalazione». Not modelled: the reasoned act that asks for corrections, which «interrompe il termine di cui
    al primo periodo». [L:1990:241 art. 19] «Nei casi di Scia in materia edilizia, il termine di sessanta giorni di cui al primo
    periodo del comma 3 e' ridotto a trenta giorni.» -/
def controlEnds (building : Bool) (received : Date) : Date :=
  received.addDays (if building then 30 else 60)

/-- Last day of the powers under the conditions of art. 21-nonies.
    [L:1990:241 art. 21-novies] «decorre dalla data di scadenza del termine previsto dalla legge per
    l'esercizio del potere ordinario di verifica da parte dell'amministrazione competente» -/
def latePowerEnds (building : Bool) (received : Date) (months : Nat) : Date :=
  (controlEnds building received).addMonths months

inductive Power where
  /-- Prohibition whenever a requirement is missing. -/
  | full
  /-- Only with public interest and regard to the persons concerned. -/
  | conditioned
  /-- Only after a final criminal judgment; the penalty of art. 75 of D.P.R. 445/2000 stays possible. -/
  | spent
  deriving DecidableEq, Repr

def powerOn (building : Bool) (received today : Date) : Power :=
  if today ≤ controlEnds building received then .full
  else if today ≤ latePowerEnds building received 6 then .conditioned else .spent

/-- FINDING: the provision that fixes the start of this second term (art. 2(4) of D.Lgs. 222/2016) still
    calls it [L:1990:241 art. 21-novies] «il termine di diciotto mesi di cui all'articolo 21-nonies, comma
    1», while the article itself, in the text in force since 18 December 2025, says six. Reading
    adopted: the reference follows the article. Read by the letter, a neighbour's complaint about a SCIA of 1
    March 2027 could be acted on until October 2028 instead of October 2027. -/
theorem stale_eighteen_months :
    latePowerEnds false ⟨2027, 3, 1⟩ 6 = ⟨2027, 10, 30⟩ ∧
    latePowerEnds false ⟨2027, 3, 1⟩ 18 = ⟨2028, 10, 30⟩ := by decide

theorem scia_example :
    powerOn false ⟨2027, 3, 1⟩ ⟨2027, 4, 30⟩ = .full ∧
    powerOn false ⟨2027, 3, 1⟩ ⟨2027, 5, 1⟩ = .conditioned ∧
    powerOn true ⟨2027, 3, 1⟩ ⟨2027, 4, 1⟩ = .conditioned ∧
    powerOn false ⟨2027, 3, 1⟩ ⟨2027, 10, 31⟩ = .spent := by decide

/-- Building works leave the full power sooner than any other activity. -/
theorem building_control_is_shorter (received : Date) (h : Modern received) :
    controlEnds true received ≤ controlEnds false received := by
  show received.addDays 30 ≤ received.addDays 60
  exact addDays_le_addDays received 30 60 h (by decide) (by decide)

/-! ## Access to documents -/

/-- Stages after an application for access.
    [L:1990:241 art. 25] «Decorsi inutilmente trenta giorni dalla richiesta, questa si intende respinta.»,
    «Il difensore civico o la Commissione per l'accesso si pronunciano entro trenta giorni dalla
    presentazione dell'istanza. Scaduto infruttuosamente tale termine, il ricorso si intende respinto.»,
    «Se questa non emana il provvedimento confermativo motivato entro trenta giorni dal ricevimento della
    comunicazione del difensore civico o della Commissione, l'accesso e' consentito.» -/
inductive AccessStage where
  | applied | reviewed | reviewerDisagreed
  deriving DecidableEq, Repr

/-- Whether the access is open after the stage. `reply`: what was said on the access (`true`: in its favour);
    `none`: the thirty days of the stage have passed in silence. A reviewer who finds the refusal unlawful does
    not open the documents: [L:1990:241 art. 25] «ne informano il richiedente e lo comunicano all'autorita'
    disponente», and the stage `reviewerDisagreed` begins. -/
def accessAllowed (stage : AccessStage) (reply : Option Bool) : Bool :=
  match reply, stage with
  | some _, .reviewed => false
  | some r, _ => r
  | none, .reviewerDisagreed => true
  | none, _ => false

/-- The same silence of the same office is a refusal the first time and consent the second. -/
theorem silence_changes_meaning :
    accessAllowed .applied none = false ∧ accessAllowed .reviewerDisagreed none = true := by decide

/-- The way to the court after a refusal or silence, in days: answer, action within the thirty days of
    [DLGS:2010:104 art. 116] «entro trenta giorni dalla conoscenza della determinazione impugnata o dalla
    formazione del silenzio», or first the review, asked within the same time and unsuccessful, and then the
    action. Delivery times and the suspension in August are left out. -/
def daysToCourt (review : Bool) : Nat := 30 + 30 + (if review then 30 + 30 else 0)

theorem review_costs_two_months : daysToCourt true = daysToCourt false + 60 := by decide

/-- Access and its limits.
    [L:1990:241 art. 24] «Non sono ammissibili istanze di accesso preordinate ad un controllo generalizzato
    dell'operato delle pubbliche amministrazioni.», «non puo' essere negato ove sia sufficiente fare ricorso al
    potere di differimento», «Deve comunque essere garantito ai richiedenti l'accesso ai documenti
    amministrativi la cui conoscenza sia necessaria per curare o per difendere i propri interessi giuridici.»

    The last rule names no limit, while for State secrets and the other secrets of paragraph 1
    [L:1990:241 art. 24] «Il diritto di accesso e' escluso»: which of the two prevails, the text does not say
    (`none`). Over the privacy of others it prevails, but [L:1990:241 art. 24] «Nel caso di documenti contenenti
    dati sensibili e giudiziari, l'accesso e' consentito nei limiti in cui sia strettamente indispensabile»; for
    data on health and sexual life there are further terms in art. 60 of D.Lgs. 196/2003, not modelled.

    FINDING: art. 29(1) still extends to every administration [L:1990:241 art. 29] «25, commi 5, 5-bis e 6»,
    of which the last two were repealed in 2010. -/
structure AccessClaim where
  generalControl : Bool
  /-- State secret or another exclusion of paragraph 1. -/
  stateSecret : Bool
  /-- A regulation under paragraph 6(d) withholds the document for the privacy of others. -/
  thirdPartyPrivacy : Bool
  /-- Sensitive or judicial data. -/
  sensitiveData : Bool
  /-- Knowledge needed to look after or defend one's own legal interests. -/
  neededForDefence : Bool
  /-- Strictly indispensable for that. -/
  strictlyIndispensable : Bool

def AccessClaim.due (c : AccessClaim) : Option Bool :=
  if c.generalControl then some false
  else if c.stateSecret then (if c.neededForDefence then none else some false)
  else some (!c.thirdPartyPrivacy ||
    (c.neededForDefence && (!c.sensitiveData || c.strictlyIndispensable)))

theorem defence_beats_privacy (c : AccessClaim) (h : c.neededForDefence = true)
    (g : c.generalControl = false) (s : c.stateSecret = false) (d : c.sensitiveData = false) :
    c.due = some true := by
  simp [AccessClaim.due, h, g, s, d]

end ItalianLaw.Public.AdministrativeProcedure
