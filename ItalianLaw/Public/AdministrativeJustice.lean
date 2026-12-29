import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms
import ItalianLaw.Public.Days

/-!
# Administrative justice: actions, time limits, special procedures

*Codice del processo amministrativo* (annex 1 to D.Lgs. 104/2010): jurisdiction, the actions and their
time limits, the suspension in August, the halved limits of the shortened procedures, public
procurement, access and silence.

    LEFT OUT DLGS:2010:104 31: nullity of acts against a judgment (art. 114(4)(b)), and nullity raised as a defence or by the court, which has no time limit
    LEFT OUT DLGS:2010:104 45: filing before the claim has reached the other side, and longer limits for parties abroad
    LEFT OUT DLGS:2010:104 52: limits set by the court, special forms of service
    LEFT OUT DLGS:2010:104 55: conditions, bond and evidence of the interim application
    LEFT OUT DLGS:2010:104 71: requests for the hearing and their time
    LEFT OUT DLGS:2010:104 87: hearings behind closed doors; the hearings to clear the backlog (paragraph 4-bis), where nothing is halved
    LEFT OUT DLGS:2010:104 92: limits set by special laws, the start of the limit for revocation, and the party that did not know of the case (paragraph 4), for whom the six months do not run
    LEFT OUT DLGS:2010:104 119: which matters are heard in the shortened procedure, and its interim stage
    LEFT OUT DLGS:2010:104 120: contracts of artt. 121 to 125, decision after the interim hearing, new acts of the same tender
-/

namespace ItalianLaw.Public.AdministrativeJustice

open ItalianLaw.Core ItalianLaw.Public

/-! ## Jurisdiction -/

/-- What the claimant invokes. -/
inductive Position where
  /-- *Interesse legittimo*: an interest protected through the lawful exercise of power. -/
  | legitimateInterest
  /-- *Diritto soggettivo*. -/
  | right
  deriving DecidableEq, Repr

inductive Judge where
  | administrative
  /-- Not the administrative one: art. 7 only says what goes to the latter. -/
  | ordinary
  /-- Acts of political power are not open to challenge. -/
  | none
  deriving DecidableEq, Repr

/-- [DLGS:2010:104 art. 7] «Sono devolute alla giurisdizione amministrativa le controversie, nelle quali
    si faccia questione di interessi legittimi e, nelle particolari materie indicate dalla legge, di
    diritti soggettivi, concernenti l'esercizio o il mancato esercizio del potere amministrativo», «Non
    sono impugnabili gli atti o provvedimenti emanati dal Governo nell'esercizio del potere politico.»

    `aboutPower` is the link with the exercise of administrative power; `exclusive` says that the matter
    is listed in art. 133 or in another law. Not modelled: tax courts, Court of Auditors, water courts. -/
def judge (p : Position) (aboutPower exclusive politicalAct : Bool) : Judge :=
  if politicalAct then .none
  else if aboutPower && (p == .legitimateInterest || exclusive) then .administrative
  else .ordinary

/-- For a legitimate interest the matter is indifferent; for a right it decides, and nothing else does. -/
theorem matter_counts_only_for_rights (p : Position) (h : judge p true true false ≠ judge p true false false) :
    p = .right := by
  cases p <;> simp_all [judge]

/-- Outside the exercise of power the listed matters do not reach: they are no private forum of the
    administration. -/
theorem no_power_no_administrative_judge (p : Position) (e : Bool) :
    judge p false e false = .ordinary := by cases p <;> cases e <;> rfl

/-! ## Computing the time limits -/

/-- [DLGS:2010:104 art. 52] «Se il giorno di scadenza e' festivo il termine fissato dalla legge o dal
    giudice per l'adempimento e' prorogato di diritto al primo giorno seguente non festivo.», «La proroga
    di cui al comma 3 si applica anche ai termini che scadono nella giornata del sabato.»
    [DLGS:2010:104 art. 54] «I termini processuali sono sospesi dal 1° agosto al 31 agosto di ciascun
    anno.» and «La sospensione dei termini prevista dal comma 2 non si applica al
    procedimento cautelare.» -/
def expiry (interim : Bool) (start : Date) (s : Span) : Date := judicialExpiry (!interim) start s

/-- Limits counted back from a hearing. [DLGS:2010:104 art. 52] «Per i termini computati a ritroso, la
    scadenza e' anticipata al giorno antecedente non festivo.»

    FINDING: here the statute has a rule for limits counted backwards, on which art. 155 of the code of civil
    procedure is silent; but paragraph 5 extends only the *proroga* of paragraph 3 to
    Saturdays. By the letter a backward limit may therefore end on a Saturday, a forward one may not.
    `free` adds the day that *giorni liberi* leaves out. August does not count, save in interim
    proceedings. -/
def backwardLimit (interim : Bool) (hearing : Date) (n : Nat) (free : Bool) : Date :=
  backwardExpiry (fun d => !d.isHolidayIT) (!interim) (n + if free then 1 else 0) hearing

/-- Of two limits that both meet a Saturday, the forward one moves and the backward one stays: 6 March
    2027 is a Saturday. -/
theorem saturday_asymmetry :
    expiry false ⟨2027, 2, 4⟩ (.days 30) = ⟨2027, 3, 8⟩ ∧
    backwardLimit false ⟨2027, 4, 5⟩ 30 false = ⟨2027, 3, 6⟩ := by decide +kernel

/-- After a court has refused jurisdiction the case is taken up again before the right judge. If the Court of
    Cassation in joint chambers decided, the three months run from the publication (paragraph 4).
    [DLGS:2010:104 art. 11] «entro il termine perentorio di tre mesi dal suo passaggio in giudicato» -/
def resumptionLastDay (finalOn : Date) : Date := expiry false finalOn (.months 3)

/-! ## Actions -/

inductive Action where
  | annulment
  | nullity
  /-- Damages for a legitimate interest, claimed without annulment. -/
  | damagesAlone
  /-- Access to documents, also civic access. -/
  | access
  /-- Tenders and concessions under the code of public contracts. -/
  | procurement
  deriving DecidableEq, Repr

/-- Days for service of the claim at first instance.
    [DLGS:2010:104 art. 29] «si propone nel termine di decadenza di sessanta giorni»
    [DLGS:2010:104 art. 30] «entro il termine di decadenza di centoventi giorni decorrente dal giorno in
    cui il fatto si e' verificato ovvero dalla conoscenza del provvedimento se il danno deriva
    direttamente da questo»
    [DLGS:2010:104 art. 31] «si propone entro il termine di decadenza di centottanta giorni»
    [DLGS:2010:104 art. 116] «il ricorso e' proposto entro trenta giorni dalla conoscenza della
    determinazione impugnata o dalla formazione del silenzio»
    [DLGS:2010:104 art. 120] «sono proposti nel termine di trenta giorni» -/
def Action.days : Action → Nat
  | .annulment => 60
  | .nullity => 180
  | .damagesAlone => 120
  | .access | .procurement => 30

/-- [DLGS:2010:104 art. 41] «Il termine per la notificazione del ricorso e' aumentato di trenta giorni, se
    le parti o alcune di esse risiedono in altro Stato d'Europa, o di novanta giorni se risiedono fuori
    d'Europa.» -/
inductive Residence where
  | italy | europe | elsewhere
  deriving DecidableEq, Repr

def Residence.extraDays : Residence → Nat
  | .italy => 0
  | .europe => 30
  | .elsewhere => 90

def Action.lastDay (a : Action) (r : Residence) (known : Date) : Date :=
  expiry false known (.days (a.days + r.extraDays))

/-- A decision known on 10 July 2026 can be challenged until 9 October 2026: sixty days and August. -/
theorem annulment_over_august :
    Action.annulment.lastDay .italy ⟨2026, 7, 10⟩ = ⟨2026, 10, 9⟩ := by decide

/-- The action for damages outlives the one for annulment by sixty days: on the 61st to the 120th day the
    act stands and yet its harm can be claimed. -/
theorem damages_outlive_annulment (day : Nat) :
    (Action.annulment.days < day ∧ day ≤ Action.damagesAlone.days) ↔ (61 ≤ day ∧ day ≤ 120) := by
  simp [Action.days]; omega

/-- [DLGS:2010:104 art. 30] «esclude il risarcimento dei danni che si sarebbero potuti evitare usando
    l'ordinaria diligenza, anche attraverso l'esperimento degli strumenti di tutela previsti»: what a
    timely action would have avoided, `avoidable`, is assessed by the court. -/
def damagesDue (harm avoidable : Nat) : Nat := harm - avoidable

/-- With annulment sought in time the claim for damages stays open until 120 days after the judgment is
    final. [DLGS:2010:104 art. 30] «la domanda risarcitoria puo' essere formulata nel corso del giudizio
    o, comunque, sino a centoventi giorni dal passaggio in giudicato della relativa sentenza» -/
def damagesAfterAnnulment (judgmentFinal : Date) : Date := expiry false judgmentFinal (.days 120)

/-! ### Silence of the administration -/

/-- Last day of the action against silence, if the administration never answers.
    [DLGS:2010:104 art. 31] «L'azione puo' essere proposta fintanto che perdura l'inadempimento e,
    comunque, non oltre un anno dalla scadenza del termine di conclusione del procedimento.»

    `suspended`: whether the suspension of art. 54 in August is added to the year. The text does not say: the
    year is a limit for an action, and it is also written as an outer bound from the end of another limit. A
    year always meets one August; if the 31 days added for it reach the next, that one counts too. -/
def silenceLastDay (suspended : Bool) (procedureDue : Date) : Date :=
  let start : Date := if procedureDue.month = 8 then ⟨procedureDue.year, 8, 31⟩ else procedureDue
  let last := (start.addYears 1).addDays 31
  nextProceduralDay <|
    if !suspended then procedureDue.addYears 1
    else if start.month < 8 ∧ (⟨start.year + 1, 8, 1⟩ : Date) ≤ last then last.addDays 31 else last

/-- Day from which the 120 days for damages by delay run.
    [DLGS:2010:104 art. 30] «il termine di cui al comma 3 non decorre fintanto che perdura
    l'inadempimento. Il termine di cui al comma 3 inizia comunque a decorrere dopo un anno dalla scadenza
    del termine per provvedere.» -/
def delayDamagesStart (procedureDue : Date) (answeredOn : Option Date) : Date :=
  match answeredOn with
  | none => procedureDue.addYears 1
  | some a => Date.min a (procedureDue.addYears 1)

/-- An answer never puts off the start of the time for damages. -/
theorem answer_never_extends (due a : Date) :
    delayDamagesStart due (some a) ≤ delayDamagesStart due none := Date.min_le_right _ _

/-- FINDING: the right to be answered dies before the right to be paid for not having been. After the year
    of art. 31 the claim to a decision is lost, while the 120 days for damages only begin with its end; a
    claimant who let the year pass can obtain money for the delay but not the end of it, unless the application
    is made anew. Here for a procedure due on 1 March 2027, with and without August added to the year. -/
theorem silence_ends_as_damages_begin :
    silenceLastDay false ⟨2027, 3, 1⟩ = ⟨2028, 3, 1⟩ ∧ silenceLastDay true ⟨2027, 3, 1⟩ = ⟨2028, 4, 3⟩ ∧
    delayDamagesStart ⟨2027, 3, 1⟩ none = ⟨2028, 3, 1⟩ ∧
    expiry false (delayDamagesStart ⟨2027, 3, 1⟩ none) (.days 120) = ⟨2028, 6, 29⟩ := by decide

/-- What the court may order against silence.
    [DLGS:2010:104 art. 31] «Il giudice puo' pronunciare sulla fondatezza della pretesa dedotta in giudizio
    solo quando si tratta di attivita' vincolata o quando risulta che non residuano ulteriori margini di
    esercizio della discrezionalita' e non sono necessari adempimenti istruttori che debbano essere
    compiuti dall'amministrazione.» Reading adopted: the need of inquiries belongs to the second case only, as
    the order of the words suggests. -/
def mayDecideMerits (bound noDiscretionLeft inquiryNeeded : Bool) : Bool :=
  bound || (noDiscretionLeft && !inquiryNeeded)

/-! ## Procedures and their halved limits -/

inductive Procedure where
  | ordinary
  /-- In chambers: silence, access, enforcement of judgments (art. 87). -/
  | inChambers
  /-- Shortened procedure of art. 119, which art. 120 also uses. -/
  | shortened
  deriving DecidableEq, Repr

/-- Steps with a statutory time in days, for parties who reside in Italy. -/
inductive Step where
  | serviceOfClaim | filing | appearance
  | documents | memorials | replies
  | appeal
  /-- Appeal against an interim order, from its service; sixty days from its publication are not modelled. -/
  | interimAppeal
  deriving DecidableEq, Repr

/-- [DLGS:2010:104 art. 45] «nel termine perentorio di trenta giorni»
    [DLGS:2010:104 art. 46] «Nel termine di sessanta giorni dal perfezionamento nei propri confronti della
    notificazione del ricorso»
    [DLGS:2010:104 art. 73] «Le parti possono produrre documenti fino a quaranta giorni liberi prima
    dell'udienza, memorie fino a trenta giorni liberi e presentare repliche, ai nuovi documenti e alle
    nuove memorie depositate in vista dell'udienza, fino a venti giorni liberi.»
    [DLGS:2010:104 art. 92] «entro il termine perentorio di sessanta giorni decorrenti dalla notificazione
    della sentenza»
    [DLGS:2010:104 art. 62] «trenta giorni dalla notificazione dell'ordinanza» -/
def Step.ordinaryDays : Step → Nat
  | .serviceOfClaim => 60
  | .filing => 30
  | .appearance => 60
  | .documents => 40
  | .memorials => 30
  | .replies => 20
  | .appeal => 60
  | .interimAppeal => 30

/-- [DLGS:2010:104 art. 87] «tutti i termini processuali sono dimezzati rispetto a quelli del processo
    ordinario, tranne, nei giudizi di primo grado, quelli per la notificazione del ricorso introduttivo,
    del ricorso incidentale e dei motivi aggiunti»; interim proceedings are left out of the halving. For access
    the claim itself has thirty days and for silence a year: see `Action.days` and `silenceLastDay`.
    [DLGS:2010:104 art. 119] «Tutti i termini processuali ordinari sono dimezzati salvo, nei giudizi di
    primo grado, quelli per la notificazione del ricorso introduttivo, del ricorso incidentale e dei
    motivi aggiunti, nonche' quelli di cui all'articolo 62, comma 1» -/
def stepDays (p : Procedure) (s : Step) : Nat :=
  match p, s with
  | .ordinary, s => s.ordinaryDays
  | _, .serviceOfClaim => Step.serviceOfClaim.ordinaryDays
  | _, .interimAppeal => Step.interimAppeal.ordinaryDays
  | _, s => s.ordinaryDays / 2

/-- Unlike in civil procedure, every halved limit is a whole number of days. -/
theorem halving_is_exact (s : Step) : 2 ∣ s.ordinaryDays := by cases s <;> decide

/-- The special procedures only ever take time away, and never from the first claim. -/
theorem special_procedures_shorten (p : Procedure) (s : Step) :
    stepDays p s ≤ stepDays .ordinary s ∧
    stepDays p .serviceOfClaim = stepDays .ordinary .serviceOfClaim := by
  cases p <;> cases s <;> decide

/-- Months for an appeal when the judgment has not been served.
    [DLGS:2010:104 art. 92] «In difetto della notificazione della sentenza, l'appello, la revocazione di
    cui ai numeri 4 e 5 dell'articolo 395 del codice di procedura civile e il ricorso per cassazione
    devono essere notificati entro sei mesi dalla pubblicazione della sentenza.» -/
def longAppealMonths (p : Procedure) : Nat := match p with | .ordinary => 6 | _ => 3

/-- The limits art. 119(6) writes out for the grounds of an appeal against the operative part agree with
    the halving of paragraph 2: [DLGS:2010:104 art. 119] «entro trenta giorni dalla notificazione della
    sentenza ovvero entro tre mesi dalla sua pubblicazione». -/
theorem explicit_limits_agree_with_halving :
    stepDays .shortened .appeal = 30 ∧ longAppealMonths .shortened = 3 := by decide

/-- Last day for the appeal. A service after the long limit has ended changes nothing. `none`: the judgment was
    served so late in the six months that the sixty days from service pass their end. The long limit holds only
    without service, [DLGS:2010:104 art. 92] «In difetto della notificazione della sentenza», and nothing here says, as art. 327 of the code of civil
    procedure does for the ordinary courts, that it holds regardless of service. -/
def appealLastDay (p : Procedure) (published : Date) (served : Option Date) : Option Date :=
  let long := expiry false published (.months (longAppealMonths p))
  match served with
  | none => some long
  | some s =>
      let short := expiry false s (.days (stepDays p .appeal))
      if long < s then some long else if short ≤ long then some short else none

/-- Where the text decides, service never gives more time than its absence. -/
theorem service_never_extends_appeal (p : Procedure) (pub s d l : Date)
    (hd : appealLastDay p pub (some s) = some d) (hl : appealLastDay p pub none = some l) : d ≤ l := by
  simp only [appealLastDay, Option.some.injEq] at hl hd
  rw [hl] at hd
  split at hd
  · exact Option.some.inj hd ▸ Date.le_refl _
  · split at hd
    · next h => exact Option.some.inj hd ▸ h
    · exact absurd hd (by simp)

/-- A judgment published on 1 April 2027: without service the appeal ends on 2 November, six months, the
    31 days of August and the Monday of All Saints later; in the shortened procedure on 1 July. Served on 15
    April, the ordinary limit ends on 14 June; served on 1 October, the text leaves it open. -/
theorem appeal_example :
    appealLastDay .ordinary ⟨2027, 4, 1⟩ none = some ⟨2027, 11, 2⟩ ∧
    appealLastDay .shortened ⟨2027, 4, 1⟩ none = some ⟨2027, 7, 1⟩ ∧
    appealLastDay .ordinary ⟨2027, 4, 1⟩ (some ⟨2027, 4, 15⟩) = some ⟨2027, 6, 14⟩ ∧
    appealLastDay .ordinary ⟨2027, 4, 1⟩ (some ⟨2027, 10, 1⟩) = none := by decide

/-- First day on which the court may deal with an interim application, in the ordinary procedure.
    [DLGS:2010:104 art. 55] «nella prima camera di consiglio successiva al ventesimo giorno dal
    perfezionamento, anche per il destinatario, dell'ultima notificazione e, altresi', al decimo giorno
    dal deposito del ricorso»: both must have passed. -/
def interimHearingFrom (lastService filing : Date) : Date :=
  Date.max (lastService.addDays 21) (filing.addDays 11)

/-- Whatever the day of filing, the other side has twenty full days from service. -/
theorem interim_notice (s f : Date) (h : Modern s) :
    20 < s.daysBetween (interimHearingFrom s f) := by
  have a : (s.addDays 21).toEpochDays ≤ (interimHearingFrom s f).toEpochDays := Date.le_max_left _ _
  unfold Modern at h
  have e := toEpochDays_addDays s 21 (by omega)
  unfold Date.daysBetween; omega

/-- FINDING: [DLGS:2010:104 art. 71] «l'istanza di regolamento di competenza notificata ai sensi dello
    stesso articolo 15, comma 2» points to an application and a time limit that art. 15(2) does not hold. That
    paragraph, in the text in force since 2012, orders the court to decide on competence before the interim
    application; only paragraphs 4 and 7 name a number of days. By its letter the clause of art. 71(4), which
    lets a party put off the decision, refers to nothing. -/
def article15Limits : List (Nat × Nat) := [(4, 30), (7, 30)]

/-- [DLGS:2010:104 art. 15] «nel termine perentorio di trenta giorni dalla comunicazione di tale
    ordinanza», «alla scadenza del termine di trenta giorni dalla data di pubblicazione dell'ordinanza che
    regola la competenza» -/
theorem article71_reference_is_dead : article15Limits.lookup 2 = none := by decide

/-! ## Public procurement -/

/-- What the bidder was told, and when. -/
inductive ProcurementNotice where
  /-- Communication of the award, or publication of the call when that alone does harm. -/
  | communicated (on : Date)
  /-- The call was not published; the notice of the award, with its reasons, was. -/
  | awardNoticeOnly (on : Date)
  /-- Notices missing or not in the prescribed form; the contract was signed on that day. -/
  | none (contractSigned : Date)
  deriving DecidableEq, Repr

/-- Reading adopted: the six months stop in August like the thirty days, since [DLGS:2010:104 art. 54] «I termini
    processuali sono sospesi» makes no difference between them.
    [DLGS:2010:104 art. 120] «entro trenta giorni dalla data di pubblicazione dell'avviso di
    aggiudicazione», «il ricorso puo' essere proposto non oltre sei mesi dal giorno successivo alla data
    di stipulazione del contratto» -/
def procurementLastDay : ProcurementNotice → Date
  | .communicated d | .awardNoticeOnly d => expiry false d (.days 30)
  | .none d => expiry false (d.addDays 1) (.months 6)

/-- An administration that hides its award gains nothing: for the same day the unannounced contract stays
    open to challenge for longer. Shown for a day in March 2027. -/
theorem hiding_does_not_pay :
    procurementLastDay (.communicated ⟨2027, 3, 1⟩) = ⟨2027, 3, 31⟩ ∧
    procurementLastDay (.none ⟨2027, 3, 1⟩) = ⟨2027, 10, 5⟩ := by decide

/-- [DLGS:2010:104 art. 120] «una cauzione di importo commisurato al valore dell'appalto e comunque non
    superiore allo 0,5 per cento di tale valore» -/
def bondAllowed (contractValue bond : Nat) : Prop := 200 * bond ≤ contractValue

/-- Days from the claim's service to the hearing on the merits, unless it is put off for inquiries, for missing
    parties or for the time of the defence: the 30 days of the halved limit for appearance and 45 more. [DLGS:2010:104 art. 120] «da tenersi entro quarantacinque giorni dalla
    scadenza del termine per la costituzione delle parti diverse dal ricorrente» -/
theorem procurement_hearing_within :
    stepDays .shortened .appearance + 45 = 75 := by decide

end ItalianLaw.Public.AdministrativeJustice
