import ItalianLaw.Core.Money
import ItalianLaw.Core.Time

/-!
# Immigration and citizenship

*Testo unico sull'immigrazione* (D.Lgs. 286/1998) and the law on citizenship (L. 91/1992). Facts such as
danger to public order, risk of flight or legal residence are inputs. Not modelled: yearly quotas, asylum,
the special permits of artt. 18-20-bis, and the rules of the regulation of execution.

    LEFT OUT DLGS:1998:286 5: study, refusal and revocation (5 to 6), permits of other member States, single permit (8.1 to 8.2)
    LEFT OUT DLGS:1998:286 24: conditions, quotas and penalties for seasonal work; only the limit of nine months is used
    LEFT OUT DLGS:1998:286 9: permits with international protection, rights given by the permit, revocation and expulsion
    LEFT OUT DLGS:1998:286 10-bis: only named, for the consequence of staying without a permit
    LEFT OUT DLGS:1998:286 13: leave of the criminal judge, security measures, border checks, who may not be sent back
    LEFT OUT DLGS:1998:286 14: transfer between centres, measures instead of detention, fines for disobeying, riots
    LEFT OUT DLGS:1998:286 28: relatives of citizens of Italy and of the European Union
    LEFT OUT DLGS:1998:286 29: refugees (29-bis), parent joining a child, permit to assist a minor, excluded applicants
    LEFT OUT L:2007:68 1: declaration of presence and expulsion of visitors
-/

namespace ItalianLaw.Public.Immigration

open ItalianLaw.Core

/-! ## Residence permits -/

/-- Grounds of a permit whose duration the code itself bounds. For visits, business and tourism of up to
    three months [L:2007:68 art. 1] «non e' richiesto il permesso di soggiorno». -/
inductive Ground where
  | visit | seasonal | fixedTerm | openEnded | selfEmployed | family
  deriving DecidableEq, Repr

/-- Longest first permit, in months.
    [DLGS:1998:286 art. 5] «superiore a tre mesi, per visite, affari e turismo», «in relazione ad uno o piu'
    contratti di lavoro stagionale, la durata complessiva di nove mesi», «in relazione ad un contratto di
    lavoro subordinato a tempo determinato, la durata di un anno», «in relazione ad un contratto di lavoro
    subordinato a tempo indeterminato, la durata di due anni», «permesso di soggiorno per lavoro autonomo
    […] non puo' avere validita' superiore ad un periodo di due anni», «Nei casi di ricongiungimento
    familiare, ai sensi dell'articolo 29, la durata del permesso di soggiorno non puo' essere superiore a due
    anni.» -/
def firstMonths : Ground → Nat
  | .visit => 3
  | .seasonal => 9
  | .fixedTerm => 12
  | .openEnded | .selfEmployed | .family => 24

/-- Longest renewal under the special rule for work, self-employment and family.
    [DLGS:1998:286 art. 5] «Ciascun rinnovo non puo' superare la durata di tre anni.» Seasonal work has its own
    rule: see `renewalMonths`. -/
def renewalSpecial : Ground → Option Nat
  | .visit | .seasonal => none
  | _ => some 36

/-- Longest renewal under the general rule.
    [DLGS:1998:286 art. 5] «Fatti salvi i diversi termini previsti dal presente testo unico e dal regolamento
    di attuazione, il permesso di soggiorno e' rinnovato per una durata non superiore a quella stabilita con
    rilascio iniziale.» -/
def renewalGeneral (g : Ground) : Nat := firstMonths g

/-- Reading adopted: the three years of paragraphs 3-bis, 3-quater and 3-sexies are among those of
    [DLGS:1998:286 art. 5] «i diversi termini previsti dal presente testo unico» that the general rule itself
    saves, and prevail. `none` for seasonal work: there renewals only fill up the nine months of the first
    permit, [DLGS:1998:286 art. 24] «Fermo restando il limite di nove mesi di cui al comma 7, il nulla osta al
    lavoro stagionale si intende prorogato e il permesso di soggiorno puo' essere rinnovato». -/
def renewalMonths : Ground → Option Nat
  | .seasonal => none
  | g => some ((renewalSpecial g).getD (renewalGeneral g))

/-- The general rule had to yield: under it alone no permit could ever be renewed for the three years that
    the special rules mention. -/
theorem renewal_rules_disagree (g : Ground) (m : Nat) (h : renewalSpecial g = some m) :
    renewalGeneral g < m := by
  cases g <;> simp [renewalSpecial] at h <;> subst h <;> decide

/-- Last day to ask for the renewal.
    [DLGS:1998:286 art. 5] «Il rinnovo del permesso di soggiorno e' richiesto dallo straniero al questore della
    provincia in cui dimora, almeno novanta giorni prima della scadenza», since 22 May 2026. -/
def renewalRequestBy (expiry : Date) : Date := expiry.addDays (-90)

/-- FINDING: the ninety days are as long as the life of the shortest permits. The renewal of a permit for
    three months given on 1 February 2027, for instance for seasonal work, had to be asked for by 31 January,
    the day before it was given. -/
theorem renewal_before_issue :
    let issued : Date := ⟨2027, 2, 1⟩
    renewalRequestBy (issued.addMonths 3) = ⟨2027, 1, 31⟩ ∧ renewalRequestBy (issued.addMonths 3) < issued := by
  decide

/-- Expulsion for an expired permit.
    [DLGS:1998:286 art. 13] «quando il permesso di soggiorno sia scaduto da piu' di sessanta giorni e non ne e'
    stato chiesto il rinnovo» -/
def expiredTooLong (expiry today : Date) (renewalAsked : Bool) : Bool :=
  !renewalAsked && decide (expiry.addDays 60 < today)

/-- When the renewal is asked for: in time; late, but before the permit expires; within sixty days after it;
    or after them, when until the request the conditions of `expiredTooLong` were met. Whether a request made
    then still prevents the expulsion the text does not say. -/
inductive Lateness where | inTime | lateButValid | expired | expellable
  deriving DecidableEq, Repr

def lateness (expiry asked : Date) : Lateness :=
  if asked ≤ renewalRequestBy expiry then .inTime
  else if asked ≤ expiry then .lateButValid
  else if asked ≤ expiry.addDays 60 then .expired else .expellable

/-- FINDING: between the last day to ask and the first day of expulsion lie 150 days in which a request is
    late, and art. 5 attaches no consequence to the delay. Only in the first ninety is the permit still
    valid: who stays after its end without having asked may commit the offence of
    [DLGS:1998:286 art. 10-bis] «si trattiene nel territorio dello Stato, in violazione delle disposizioni del
    presente testo unico». -/
theorem late_window :
    let expiry : Date := ⟨2027, 6, 30⟩
    lateness expiry ⟨2027, 4, 1⟩ = .inTime ∧ lateness expiry ⟨2027, 4, 2⟩ = .lateButValid ∧
    lateness expiry ⟨2027, 7, 1⟩ = .expired ∧ lateness expiry ⟨2027, 8, 29⟩ = .expired ∧
    lateness expiry ⟨2027, 8, 30⟩ = .expellable ∧
    (renewalRequestBy expiry).daysBetween (expiry.addDays 60) = 150 := by decide

/-- While a request is pending the stay and work are lawful, however late the office is.
    [DLGS:1998:286 art. 5] «anche ove non venga rispettato il termine di novanta giorni di cui al comma 9, lo
    straniero puo' legittimamente soggiornare nel territorio dello Stato e svolgere temporaneamente attivita'
    lavorativa», «fino a eventuale comunicazione dell'Autorita' di pubblica sicurezza»; for work also the
    receipt of the request is needed. -/
def lawfulStay (permitValid requestPending refusalNotified : Bool) : Bool :=
  permitValid || (requestPending && !refusalNotified)

theorem delay_never_harms : lawfulStay false true false = true := rfl

/-! ### Long-term residents -/

/-- Absences from the country in the last five years, each in days, and their sum.
    [DLGS:1998:286 art. 9] «quando sono inferiori a sei mesi consecutivi e non superano complessivamente dieci
    mesi nel quinquennio, salvo che detta interruzione sia dipesa dalla necessita' di adempiere agli obblighi
    militari, da gravi e documentati motivi di salute ovvero da altri gravi e comprovati motivi». Readings
    adopted: months are counted as 30 days, and absences for the reasons just quoted do not belong in the list,
    neither for the six months nor for the ten. -/
def absencesHarmless (absences : List Nat) : Prop :=
  (∀ a ∈ absences, a < 180) ∧ absences.sum ≤ 300

instance (l : List Nat) : Decidable (absencesHarmless l) := inferInstanceAs (Decidable (_ ∧ _))

/-- [DLGS:1998:286 art. 9] «Lo straniero in possesso, da almeno cinque anni, di un permesso di soggiorno in
    corso di validita', che dimostra la disponibilita' di un reddito non inferiore all'importo annuo
    dell'assegno sociale», and «superamento, da parte del richiedente, di un test di conoscenza della lingua
    italiana». Dangerous persons and the grounds of paragraph 3 are excluded; periods with a permit of short
    duration or with diplomatic status do not count (5). Not modelled: the higher income and the lodging
    needed when relatives are included. -/
structure LongTermClaim where
  monthsWithPermit : Nat
  absences : List Nat
  income : Nat
  /-- Passed, or not required (researchers and holders of international protection, 2-bis and 2-ter). -/
  languageTest : Bool
  /-- An earlier permit of this kind was revoked for absence or for a like permit of another State:
      [DLGS:1998:286 art. 9] «il periodo di cui al comma 1, e' ridotto a tre anni». -/
  regained : Bool
  excludedGround : Bool
  dangerous : Bool

def LongTermClaim.due (c : LongTermClaim) (allowance : Nat) : Prop :=
  (if c.regained then 36 else 60) ≤ c.monthsWithPermit ∧ absencesHarmless c.absences ∧ allowance ≤ c.income ∧
    c.languageTest = true ∧ c.excludedGround = false ∧ c.dangerous = false

/-- Two absences just under six months exclude, one does not. -/
theorem absences_example : absencesHarmless [179] ∧ absencesHarmless [179, 121] ∧
    ¬ absencesHarmless [179, 179] ∧ ¬ absencesHarmless [180] := by decide

/-- An open-ended worker needs a renewal before the five years are reached, and one is enough. -/
theorem one_renewal_suffices : firstMonths .openEnded < 60 ∧
    renewalMonths .openEnded = some 36 ∧ 60 ≤ firstMonths .openEnded + 36 := by decide

/-! ## Family reunification -/

inductive Relative where | spouse | minorChild | disabledAdultChild | parent
  deriving DecidableEq, Repr

/-- Who may ask. [DLGS:1998:286 art. 28] «permesso di soggiorno di durata non inferiore a un anno rilasciato per
    motivi di lavoro subordinato o autonomo, ovvero in conseguenza del riconoscimento della protezione
    internazionale o per studio, per motivi religiosi o per motivi familiari», «un periodo ininterrotto di
    soggiorno legale di almeno due anni nel territorio nazionale» for the relatives of «lettere a), c) e d)»,
    with the holders of international protection and some permits for highly skilled work exempted. The ground
    of the permit and the conditions of each relative are not checked here. -/
def mayAsk (permitMonths monthsOfStay : Nat) (exempt : Bool) (r : Relative) : Prop :=
  12 ≤ permitMonths ∧ (exempt = true ∨ r = .minorChild ∨ 24 ≤ monthsOfStay)

instance (p m : Nat) (e : Bool) (r : Relative) : Decidable (mayAsk p m e r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Children come first: whoever may call the spouse may call the child, and not the other way round. -/
theorem child_before_spouse (p m : Nat) (e : Bool) (r : Relative) (h : mayAsk p m e r) :
    mayAsk p m e .minorChild := ⟨h.1, Or.inr (Or.inl rfl)⟩

/-- A seasonal permit for one season never gives the right. (Whether the permit for up to three yearly
    seasons of art. 5(3-ter) reaches the duration of one year the text does not say.) -/
theorem seasonal_never (m : Nat) (e : Bool) (r : Relative) :
    ¬ mayAsk (firstMonths .seasonal) m e r := by simp [mayAsk, firstMonths]

/-- Income required, with the yearly social allowance as the unit; the result is in half allowances.
    [DLGS:1998:286 art. 29] «non inferiore all'importo annuo dell'assegno sociale aumentato della meta'
    dell'importo dell'assegno sociale per ogni familiare da ricongiungere. Per il ricongiungimento di due o
    piu' figli di eta' inferiore agli anni quattordici e' richiesto, in ogni caso, un reddito non inferiore al
    doppio dell'importo annuo dell'assegno sociale.» -/
def incomeGeneral (relatives : Nat) : Nat := 2 + relatives

def incomeRequired (relatives childrenUnder14 : Nat) : Nat :=
  if 2 ≤ childrenUnder14 then max 4 (incomeGeneral relatives) else incomeGeneral relatives

/-- FINDING: the second sentence adds nothing. Read as it stands, a minimum of twice the allowance, it is
    always met by the general rule, since two children already make two halves. -/
theorem children_clause_is_idle (n k : Nat) (h : k ≤ n) : incomeRequired n k = incomeGeneral n := by
  unfold incomeRequired incomeGeneral
  split <;> omega

/-- The same sentence read as a favour: small children count for two halves at most. It would then have an
    effect, but the text sets a minimum; `incomeRequired` follows the words. -/
def incomeFavourable (relatives childrenUnder14 : Nat) : Nat :=
  2 + (relatives - childrenUnder14) + min 2 childrenUnder14

/-- The two readings part from the third child on. -/
theorem readings_differ (n k : Nat) (h : k ≤ n) :
    incomeFavourable n k < incomeRequired n k ↔ 3 ≤ k := by
  rw [children_clause_is_idle n k h]
  unfold incomeFavourable incomeGeneral; omega

/-- [DLGS:1998:286 art. 29] «Ai fini del ricongiungimento si considerano minori i figli di eta' inferiore a
    diciotto anni al momento della presentazione dell'istanza di ricongiungimento.» The length of the
    procedure («entro centocinquanta giorni dalla richiesta») does not make a child too old. -/
def isMinorChild (birth asked : Date) : Bool := decide (completedAgeYears birth asked < 18)

theorem procedure_length_is_harmless :
    let birth : Date := ⟨2009, 9, 1⟩
    let asked : Date := ⟨2027, 8, 31⟩
    isMinorChild birth asked = true ∧ isMinorChild birth (asked.addDays 150) = false := by decide

/-! ## Expulsion -/

/-- Detention for removal, in months. [DLGS:1998:286 art. 14] «La convalida comporta la permanenza nel centro
    per un periodo di complessivi tre mesi.», «il giudice, su richiesta del questore, puo' prorogare il termine
    di ulteriori tre mesi», «per ulteriori periodi di tre mesi e per una durata complessiva non superiore ad
    altri dodici mesi» -/
structure Detention where
  /-- The three further months for serious difficulties of identification. -/
  firstExtension : Bool
  /-- Further periods of three months for lack of cooperation or late documents. -/
  furtherPeriods : Nat
  /-- Six months already spent in prison. -/
  fromPrison : Bool

def Detention.lawful (d : Detention) : Prop :=
  d.furtherPeriods ≤ 4 ∧ (0 < d.furtherPeriods → d.firstExtension = true ∨ d.fromPrison = true)

/-- Reading adopted: [DLGS:1998:286 art. 14] «Lo straniero che sia gia' stato trattenuto presso le strutture
    carcerarie per un periodo pari a quello di sei mesi puo' essere trattenuto presso il centro alle
    condizioni e per la durata indicati nel periodo precedente», that is only the last twelve months. -/
def Detention.months (d : Detention) : Nat :=
  if d.fromPrison then 3 * d.furtherPeriods
  else 3 + (if d.firstExtension then 3 else 0) + 3 * d.furtherPeriods

/-- Eighteen months are the absolute maximum, twelve after six months of prison. A new order after an
    escape does not start again: [DLGS:1998:286 art. 14] «e' computato nel termine massimo per il
    trattenimento indicato dal comma 5». -/
theorem detention_bound (d : Detention) (h : d.lawful) :
    d.months ≤ 18 ∧ (d.fromPrison = true → d.months ≤ 12) := by
  obtain ⟨a, b, c⟩ := d
  obtain ⟨h1, _⟩ := h
  cases c <;> cases a <;> simp [Detention.months] at * <;> omega

theorem detention_bound_reached : ∃ d : Detention, d.lawful ∧ d.months = 18 :=
  ⟨⟨true, 4, false⟩, ⟨by decide, fun _ => Or.inl rfl⟩, rfl⟩

/-- Control by the judge, in hours. [DLGS:1998:286 art. 14] «entro le quarantotto ore dall'adozione del
    provvedimento», «entro le quarantotto ore successive», «Il provvedimento cessa di avere ogni effetto
    qualora non sia osservato il termine per la decisione.» -/
def detentionStands (hoursToTransmit hoursToDecide : Nat) (confirmed : Bool) : Bool :=
  decide (hoursToTransmit ≤ 48) && decide (hoursToDecide ≤ 48) && confirmed

/-- Without a judge nobody is held more than four days. -/
theorem four_days_at_most (a b : Nat) (c : Bool) (h : detentionStands a b c = true) : a + b ≤ 96 := by
  simp [detentionStands] at h; omega

/-- Appeal against the expulsion, in days. [DLGS:2011:150 art. 18] «entro venti giorni dalla notificazione del
    provvedimento, ovvero entro quaranta giorni se il ricorrente risiede all'estero», and «Il giudizio e'
    definito, in ogni caso, entro venti giorni dalla data di deposito del ricorso.» -/
def appealDays (abroad : Bool) : Nat := if abroad then 40 else 20

/-- FINDING: the expulsion may be over before the time to contest it is. The decree is
    [DLGS:1998:286 art. 13] «immediatamente esecutivo, anche se sottoposto a gravame o impugnativa», the forced
    removal waits for the confirmation within 96 hours (and for the leave of the criminal judge if there are
    proceedings), and the time for voluntary departure («entro un
    termine compreso tra 7 e 30 giorni») may also end before the twenty days of the appeal. -/
theorem removal_before_appeal : 96 < 24 * appealDays false ∧ 7 < appealDays false := by decide

/-- Ban on re-entry, in years. [DLGS:1998:286 art. 13] «per un periodo non inferiore a tre anni e non superiore
    a cinque anni»; for those found when leaving of their own accord «non inferiore a un anno e non superiore
    a tre anni»; for reasons of public order «puo' essere previsto un termine superiore a cinque anni». The ban
    «non si applica nei confronti dello straniero gia' espulso ai sensi dell'articolo 13, comma 2, lettere a) e
    b), per il quale e' stato autorizzato il ricongiungimento», and it may be revoked for who proves to have
    left within the time given for voluntary departure (both not modelled). -/
inductive ExpulsionKind where | foundWhenLeaving | ordinary | publicOrder
  deriving DecidableEq, Repr

def banAllowed : ExpulsionKind → Nat → Prop
  | .foundWhenLeaving, y => 1 ≤ y ∧ y ≤ 3
  | .ordinary, y => 3 ≤ y ∧ y ≤ 5
  | .publicOrder, y => 3 ≤ y

/-- The ban for those found when leaving is never longer than that of an ordinary expulsion. -/
theorem leaving_is_better (x y : Nat) (h : banAllowed .foundWhenLeaving x) (k : banAllowed .ordinary y) :
    x ≤ y := by simp only [banAllowed] at h k; omega

/-! ## Citizenship -/

/-- Someone born abroad with another citizenship.
    [L:1992:91 art. 3-bis] «In deroga agli articoli 1, 2, 3, 14 e 20 della presente legge», «e' considerato
    non avere mai acquistato la cittadinanza italiana chi e' nato all'estero anche prima della data di entrata
    in vigore del presente articolo ed e' in possesso di altra cittadinanza, salvo che ricorra una delle
    seguenti condizioni», among them «un ascendente di primo o di secondo grado possiede, o possedeva al
    momento della morte, esclusivamente la cittadinanza italiana» and «un genitore o adottante e' stato
    residente in Italia per almeno due anni continuativi successivamente all'acquisto della cittadinanza
    italiana e prima della data di nascita o di adozione del figlio». -/
structure Descent where
  parentCitizen : Bool
  bornAbroad : Bool
  otherCitizenship : Bool
  /-- Recognised on a claim made, or with an appointment communicated, by 27 March 2025 (letters a, a-bis, b).
      -/
  claimedInTime : Bool
  ascendantOnlyItalian : Bool
  parentTwoYearsInItaly : Bool

/-- [L:1992:91 art. 1] «il figlio di padre o di madre cittadini», with the exception of art. 3-bis. Not
    modelled: the declaration of the parents for a minor child, art. 4(1-bis). -/
def Descent.citizen (d : Descent) : Bool :=
  d.parentCitizen && (!d.bornAbroad || !d.otherCitizenship || d.claimedInTime ||
    d.ascendantOnlyItalian || d.parentTwoYearsInItaly)

/-- The restriction of 2025 makes nobody stateless. -/
theorem restriction_spares_stateless (d : Descent) (h : d.parentCitizen = true)
    (k : d.citizen = false) : d.otherCitizenship = true := by
  obtain ⟨a, b, c, e, f, g⟩ := d
  cases a <;> cases b <;> cases c <;> cases e <;> cases f <;> cases g <;> simp_all [Descent.citizen]

/-- FINDING: brothers and sisters may be treated differently by the place of birth alone, and the
    child of the same parents becomes a citizen or not according to whether another State also gives its
    citizenship. The Italian rule depends on foreign law. -/
theorem depends_on_foreign_law :
    (Descent.citizen ⟨true, true, false, false, false, false⟩) = true ∧
    (Descent.citizen ⟨true, true, true, false, false, false⟩) = false ∧
    (Descent.citizen ⟨true, false, true, false, false, false⟩) = true := by decide

/-- Years of legal residence for naturalisation.
    [L:1992:91 art. 9] «risiede legalmente nel territorio della Repubblica da almeno due anni, comunque
    fatto salvo quanto previsto dall'articolo 4, comma 1, lettera c)», «allo straniero nato nel territorio
    della Repubblica che vi risiede legalmente da almeno tre anni», «al cittadino di uno Stato membro delle
    Comunita' europee se risiede legalmente da almeno quattro anni», «all'apolide che risiede legalmente da
    almeno cinque anni», «allo straniero che risiede legalmente da almeno dieci anni». For an adopted adult
    the years run from the adoption. Without residence: service of the State for five years, and merit (not
    modelled). -/
inductive Applicant where | descendant | bornInItaly | euCitizen | stateless | adultAdopted | other
  deriving DecidableEq, Repr

def residenceMonths : Applicant → Nat
  | .descendant => 24
  | .bornInItaly => 36
  | .euCitizen => 48
  | .stateless | .adultAdopted => 60
  | .other => 120

/-- Husband or wife of a citizen, in months after the marriage.
    [L:1992:91 art. 5] «risieda legalmente da almeno due anni nel territorio della Repubblica, oppure dopo tre
    anni dalla data del matrimonio se residente all'estero», «I termini di cui al comma 1 sono ridotti della
    meta' in presenza di figli nati o adottati dai coniugi.» Dissolution of the marriage or separation before
    the decree excludes; not so, by judgment 195 of 2022, the death of the spouse during the procedure. -/
def spouseMonths (abroad children : Bool) : Nat :=
  (if abroad then 36 else 24) / (if children then 2 else 1)

/-- No ground of residence is quicker than marriage; without children the descendant's two years equal it. -/
theorem spouse_is_quickest (a : Applicant) (c : Bool) : spouseMonths false c ≤ residenceMonths a := by
  cases a <;> cases c <;> decide

/-- [L:1992:91 art. 9-ter] «ventiquattro mesi prorogabili fino al massimo di trentasei mesi» -/
def procedureMonths (extended : Bool) : Nat := if extended then 36 else 24

/-- FINDING: with children the time allowed for the procedure is twice the waiting it follows, and up to three
    times as long. As the marriage must still exist [L:1992:91 art. 5] «al momento dell'adozione del
    decreto», the halving of the term gives much less than half: 36 months instead of 48, if the
    ordinary time for the procedure is used up. -/
theorem procedure_outlasts_waiting :
    procedureMonths true = 3 * spouseMonths false true ∧
    spouseMonths false true + procedureMonths false = 36 ∧
    spouseMonths false false + procedureMonths false = 48 := by decide

/-- Born in Italy. [L:1992:91 art. 4] «che vi abbia risieduto legalmente senza interruzioni fino al
    raggiungimento della maggiore eta', diviene cittadino se dichiara di voler acquistare la cittadinanza
    italiana entro un anno dalla suddetta data». `informed`: the registrar has told the young person in the six
    months before the eighteenth birthday; [DL:2013:69 art. 33] «In mancanza, il diritto puo' essere esercitato
    anche oltre tale data.» -/
def byDeclaration (birth declared : Date) (uninterrupted informed : Bool) : Bool :=
  uninterrupted && decide (birth.addYears 18 ≤ declared) &&
    (!informed || decide (declared ≤ birth.addYears 19))

/-- One year decides between a right and a request: the day after the nineteenth birthday only the
    concession of art. 9 is left, which may be refused, unless the registrar was silent. -/
theorem one_year_window :
    byDeclaration ⟨2009, 5, 10⟩ ⟨2027, 5, 9⟩ true true = false ∧
    byDeclaration ⟨2009, 5, 10⟩ ⟨2027, 5, 10⟩ true true = true ∧
    byDeclaration ⟨2009, 5, 10⟩ ⟨2028, 5, 10⟩ true true = true ∧
    byDeclaration ⟨2009, 5, 10⟩ ⟨2028, 5, 11⟩ true true = false ∧
    byDeclaration ⟨2009, 5, 10⟩ ⟨2028, 5, 11⟩ true false = true := by decide

/-- Child of a new citizen, ages and stay in months.
    [L:1992:91 art. 14] «il minore risiede legalmente in Italia da almeno due anni continuativi o, se di eta'
    inferiore ai due anni, dalla nascita», and besides «se convivono con esso» (not modelled). -/
def childFollows (age stay : Nat) : Prop := if age < 24 then age ≤ stay else 24 ≤ stay

/-- The rule is one: the child must have lived here for two years or for its whole life. -/
theorem childFollows_iff (age stay : Nat) : childFollows age stay ↔ min 24 age ≤ stay := by
  unfold childFollows; split <;> omega

end ItalianLaw.Public.Immigration
