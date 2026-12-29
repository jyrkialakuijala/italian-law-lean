import ItalianLaw.Family.ForcedHeirship
import ItalianLaw.Family.Marriage

/-!
# Parenthood, minors, support

Codice civile: presumption of paternity (231–234), denial of paternity (243-bis–244), recognition (250,
263), ages (2, 250, 291, 315-bis), emancipation (390–397), guardianship (343–352), and the duty of support
among relatives (433–441).

    LEFT OUT RD:1942:262 2: the lower ages that special laws set for work
    LEFT OUT RD:1942:262 245: the terms of artt. 244 and 263 do not run against a person interdicted or gravely ill in mind
    LEFT OUT RD:1942:262 246: the new term of the relatives, and the case of a child who died without having sued
    LEFT OUT RD:1942:262 250: provisional orders of the court while the consent of the other parent is in dispute
    LEFT OUT RD:1942:262 251, 253: leave of the court for children of near kin or affines; no recognition against the status that the child has
    LEFT OUT RD:1942:262 438, 439: need of the claimant, and the smaller measure among siblings; see Family/SeparationAgreements.lean
    LEFT OUT L:2016:76 1: only the place of the former cohabitant among the obligors (paragraph 65) is used
-/

namespace ItalianLaw.Family.Parenthood

open ItalianLaw.Core

/-! ## Presumption of paternity -/

/-- A marriage as the presumption sees it. `separated` is the day of the judgment of separation, of the
    approval of a consensual one, or of the hearing at which the spouses were allowed to live apart. -/
structure Marriage where
  start : Date
  ended : Option Date
  separated : Option Date
  deriving DecidableEq, Repr

/-- The husband is presumed to be the father of a child born on `birth`.
    [RD:1942:262 art. 231] «Il marito e' padre del figlio concepito o nato durante il matrimonio.»
    [RD:1942:262 art. 232] «Si presume concepito durante il matrimonio il figlio nato quando non sono ancora
    trascorsi trecento giorni dalla data dell'annullamento, dello scioglimento o della cessazione degli
    effetti civili del matrimonio. La presunzione non opera decorsi trecento giorni dalla pronuncia di
    separazione giudiziale, o dalla omologazione di separazione consensuale, ovvero dalla data della
    comparizione dei coniugi avanti al giudice quando gli stessi sono stati autorizzati a vivere
    separatamente».
    The three hundredth day still counts.
    Reading adopted: more than three hundred days after the separation the husband is not presumed the father, even
    of a child born while the marriage still lasts. The words «o nato» of art. 231, taken alone, would make him so;
    but then there would be nothing left to prove under [RD:1942:262 art. 234] «Possono analogamente provare il
    concepimento durante la convivenza quando il figlio sia nato dopo i trecento giorni dalla pronuncia di
    separazione giudiziale». Proof to the contrary, and proof of conception in the marriage
    after a later birth (art. 234), are for the court. -/
def Marriage.presumesFather (m : Marriage) (birth : Date) : Prop :=
  m.start ≤ birth ∧
  (∀ e, m.ended = some e → Date.daysBetween e birth ≤ 300) ∧
  (∀ s, m.separated = some s → Date.daysBetween s birth ≤ 300)

/-- The waiting time of art. 89 and the presumption of art. 232 are the same three hundred days: a mother who
    waited before she married again never has a child with two presumed fathers. -/
theorem waiting_time_prevents_two_fathers (m m' : Marriage) (e birth : Date) (h : m.ended = some e)
    (w : Marriage.mayRemarry e m'.start false) :
    ¬ (m.presumesFather birth ∧ m'.presumesFather birth) := by
  rintro ⟨⟨_, h1, _⟩, h2, _⟩
  have h1 := h1 e h
  have h2 : m'.start.toEpochDays ≤ birth.toEpochDays := h2
  simp only [Marriage.mayRemarry, Date.daysBetween, Bool.false_eq_true, or_false] at *
  omega

/-- A long separation has the same effect: if the new marriage begins more than three hundred days after the separation, only one man is
    presumed the father. -/
theorem long_separation_suffices (m m' : Marriage) (s birth : Date) (h : m.separated = some s)
    (w : 300 < Date.daysBetween s m'.start) : ¬ (m.presumesFather birth ∧ m'.presumesFather birth) := by
  rintro ⟨⟨_, _, h1⟩, h2, _⟩
  have h1 := h1 s h
  have h2 : m'.start.toEpochDays ≤ birth.toEpochDays := h2
  simp only [Date.daysBetween] at *
  omega

/-- FINDING: the exemption rests on a separation that lasts longer than three hundred days, and
    [L:1970:898 art. 3] «sei mesi nel caso di separazione consensuale» no longer do. Spouses heard and
    separated by consent on 2 March 2026 may ask for divorce from 2 September. Divorced on 1 October, the
    woman may marry the next day without waiting, and a child born on 20 December has two presumed
    fathers. The twelve months of a contested separation still exclude it. -/
theorem short_divorce_two_fathers :
    let hearing : Date := ⟨2026, 3, 2⟩
    let divorce : Date := ⟨2026, 10, 1⟩
    let first : Marriage := ⟨⟨2020, 5, 9⟩, some divorce, some hearing⟩
    let second : Marriage := ⟨⟨2026, 10, 2⟩, none, none⟩
    let birth : Date := ⟨2026, 12, 20⟩
    Marriage.divorceFrom hearing true ≤ divorce ∧ Marriage.mayRemarry divorce second.start true ∧
    first.presumesFather birth ∧ second.presumesFather birth ∧
    300 < Date.daysBetween hearing (Marriage.divorceFrom hearing false) := by
  refine ⟨by decide, Or.inr rfl, ⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩, by decide⟩
  all_goals intro x hx; cases hx; try decide

/-! ## Denial of paternity: time limits -/

/-- The day from which the husband's year runs. [RD:1942:262 art. 244] «un anno che decorre dal giorno della
    nascita quando egli si trovava al tempo di questa nel luogo in cui e' nato il figlio; se prova di aver
    ignorato la propria impotenza di generare ovvero l'adulterio della moglie al tempo del concepimento, il
    termine decorre dal giorno in cui ne ha avuto conoscenza.» «Se il marito non si trovava nel luogo in cui
    e' nato il figlio il giorno della nascita il termine, di cui al secondo comma, decorre dal giorno del suo
    ritorno o dal giorno del ritorno nella residenza familiare se egli ne era lontano. In ogni caso, se egli
    prova di non aver avuto notizia della nascita in detti giorni, il termine decorre dal giorno in cui ne ha
    avuto notizia.» -/
inductive HusbandCase where
  | present
  | learnedCause (on : Date)
  | returned (on : Date)
  | learnedOfBirth (on : Date)
  deriving DecidableEq, Repr

/-- The outer limit of five years. -/
def fiveYears (start : Date) : Date := plainExpiry start (.years 5)

/-- Last day for the husband. [RD:1942:262 art. 244] «Nei casi previsti dal primo e dal secondo comma l'azione
    non puo' essere, comunque, proposta oltre cinque anni dal giorno della nascita.» The husband who was
    away is in the third paragraph. -/
def husbandLimit (birth : Date) : HusbandCase → Date
  | .present => Date.min (plainExpiry birth (.years 1)) (fiveYears birth)
  | .learnedCause d => Date.min (plainExpiry d (.years 1)) (fiveYears birth)
  | .returned d | .learnedOfBirth d => plainExpiry d (.years 1)

/-- Last day for the mother. [RD:1942:262 art. 244] «sei mesi dalla nascita del figlio ovvero dal giorno in cui
    e' venuta a conoscenza dell'impotenza di generare del marito al tempo del concepimento.» -/
def motherLimit (birth : Date) (learnedImpotence : Option Date) : Date :=
  Date.min (plainExpiry (learnedImpotence.getD birth) (.months 6)) (fiveYears birth)

/-- Whoever learns late of the impotence or the adultery is cut off after five years, the mother as well as
    the husband. -/
theorem late_knowledge_is_capped (birth d : Date) (l : Option Date) :
    husbandLimit birth (.learnedCause d) ≤ fiveYears birth ∧ motherLimit birth l ≤ fiveYears birth :=
  ⟨Date.min_le_right _ _, Date.min_le_right _ _⟩

/-- FINDING: the five years do not reach the third paragraph. The husband who was away, or who did not hear of
    the birth, has a year from his return or from the news however many years have passed: the limit does
    not depend on the day of birth at all. A husband who hears after ten years of the birth may deny the
    child; one who hears after ten years of the adultery may not. -/
theorem absent_husband_uncapped (birth birth' d : Date) :
    husbandLimit birth (.learnedOfBirth d) = husbandLimit birth' (.learnedOfBirth d) ∧
    ¬ husbandLimit ⟨2020, 3, 10⟩ (.learnedOfBirth ⟨2030, 3, 11⟩) ≤ fiveYears ⟨2020, 3, 10⟩ := by
  exact ⟨rfl, by decide⟩

/-- The child has no limit: [RD:1942:262 art. 244] «L'azione e' imprescrittibile riguardo al figlio.» Before
    majority a special curator acts, asked for by the child «che ha compiuto i quattordici anni», or by the
    public prosecutor or the other parent for a younger one. -/
def childMayDeny (birth today : Date) (curatorAppointed : Bool) : Prop :=
  18 ≤ completedAgeYears birth today ∨ curatorAppointed = true

/-- Death extends the action to relatives. [RD:1942:262 art. 246] «prima che sia decorso il termine previsto
    dall'articolo 244, sono ammessi ad esercitarla in loro vece i discendenti o gli ascendenti» -/
def passesToRelatives (limit death : Date) : Prop := death ≤ limit

/-! ## Recognition -/

/-- What a recognition of a child born out of wedlock needs. [RD:1942:262 art. 250] «Il riconoscimento del
    figlio che ha compiuto i quattordici anni non produce effetto senza il suo assenso. Il riconoscimento
    del figlio che non ha compiuto i quattordici anni non puo' avvenire senza il consenso dell'altro genitore
    che abbia gia' effettuato il riconoscimento.» «Il riconoscimento non puo' essere fatto dai genitori che
    non abbiano compiuto il sedicesimo anno di eta', salvo che il giudice li autorizzi». -/
structure Recognition where
  childAge : Nat
  childAssents : Bool
  otherParentRecognized : Bool
  /-- Consent of the other parent, or the judgment that takes its place. -/
  otherParentConsents : Bool
  parentAge : Nat
  authorized : Bool

def Recognition.effective (r : Recognition) : Prop :=
  (if 14 ≤ r.childAge then r.childAssents = true
    else r.otherParentRecognized = true → r.otherParentConsents = true) ∧
  (16 ≤ r.parentAge ∨ r.authorized = true)

/-- The veto passes from the other parent to the child on the fourteenth birthday; they never hold it at the
    same time. -/
theorem veto_passes_at_fourteen (r : Recognition) (h : 14 ≤ r.childAge) (c : Bool) :
    r.effective ↔ ({ r with otherParentConsents := c } : Recognition).effective := by
  simp [Recognition.effective, h]

/-- Challenge for untruth. [RD:1942:262 art. 263] «L'azione e' imprescrittibile riguardo al figlio.»
    «nel termine di un anno che decorre dal giorno dell'annotazione del riconoscimento sull'atto di nascita.
    Se l'autore del riconoscimento prova di aver ignorato la propria impotenza al tempo del concepimento, il
    termine decorre dal giorno in cui ne ha avuto conoscenza». «L'azione non puo' essere comunque proposta
    oltre cinque anni dall'annotazione del riconoscimento.» The mother who made the recognition has the same term from
    the day on which she learnt of the impotence. For the author impotence is only one case: the Constitutional
    Court (judgment 133/2021) struck the paragraph down [RD:1942:262 art. 263] «nella parte in cui non prevede che, per
    l'autore del riconoscimento, il termine annuale per proporre l'azione di impugnazione decorra dal giorno in cui
    ha avuto conoscenza della non paternita'». `learned` is that day. -/
def authorLimit (noted : Date) (learned : Option Date) : Date :=
  Date.min (plainExpiry (learned.getD noted) (.years 1)) (fiveYears noted)

/-- [RD:1942:262 art. 263] «L'azione di impugnazione da parte degli altri legittimati deve essere proposta nel
    termine di cinque anni che decorrono dal giorno dall'annotazione del riconoscimento sull'atto di
    nascita.» -/
def thirdPartyLimit (noted : Date) : Date := fiveYears noted

/-- The author of an untrue recognition never has more time than a stranger with an interest. -/
theorem author_never_later (noted : Date) (l : Option Date) :
    authorLimit noted l ≤ thirdPartyLimit noted := Date.min_le_right _ _

/-! ## Ages -/

/-- Steps on the way to full capacity. -/
inductive Step where
  | mustBeHeard            -- art. 315-bis
  | assentToRecognition    -- art. 250
  | marryIfAdmitted        -- art. 84
  | recognizeOwnChild      -- art. 250
  | fullCapacity           -- art. 2
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 315-bis] «Il figlio minore che abbia compiuto gli anni dodici, e anche di eta' inferiore
    ove capace di discernimento, ha diritto di essere ascoltato in tutte le questioni e le procedure che lo
    riguardano.»
    [RD:1942:262 art. 2] «La maggiore eta' e' fissata al compimento del diciottesimo anno.» -/
def Step.age : Step → Nat
  | .mustBeHeard => 12
  | .assentToRecognition => 14
  | .marryIfAdmitted | .recognizeOwnChild => 16
  | .fullCapacity => 18

/-- Marriage of a minor and recognition of a child open at the same age. -/
theorem marry_and_recognize_together : Step.marryIfAdmitted.age = Step.recognizeOwnChild.age := rfl

/-- Adoption of an adult. [RD:1942:262 art. 291] «hanno compiuto gli anni trentacinque e che superano almeno di
    diciotto anni l'eta' di coloro che intendano adottare.» «Quando eccezionali circostanze lo consigliano,
    il tribunale puo' autorizzare l'adozione se l'adottante ha raggiunto almeno l'eta' di trenta anni, ferma
    restando la differenza di eta'». Ages are given as dates of birth.
    `gapReduced`: the court shortens the eighteen years, as Corte cost. 5/2024 allows for a slight
    difference and good reasons. Not modelled: descendants of the adopter, who exclude the adoption unless they
    are of age and consent (Corte cost. 557/1988 and 245/2004, in the notes to the article). -/
def adultAdoptionByAge (adopterBirth adoptedBirth today : Date) (exceptional gapReduced : Bool) : Prop :=
  18 ≤ completedAgeYears adoptedBirth today ∧
  (35 ≤ completedAgeYears adopterBirth today ∨
    (exceptional = true ∧ 30 ≤ completedAgeYears adopterBirth today)) ∧
  (adopterBirth.addYears 18 ≤ adoptedBirth ∨ gapReduced = true)

/-- FINDING: in years the two age limits of art. 291 do nothing. The article is about the adoption of adults
    ([RD:1942:262 art. 74] «adozione di persone maggiori di eta', di cui agli articoli 291 e seguenti»): who is
    at least 18 years older than somebody of at least 18 is at least 36, so neither the 35 years nor the
    exceptional 30 can ever decide a case. They bite only where a court shortens the difference. -/
theorem adoption_age_limit_idle (adopter adopted : Nat) (h : 18 ≤ adopted) (d : adopted + 18 ≤ adopter) :
    36 ≤ adopter ∧ 35 ≤ adopter ∧ 30 ≤ adopter := by omega

/-! ## Emancipation -/

/-- [RD:1942:262 art. 390] «Il minore e' di diritto emancipato col matrimonio.» Emancipation by the guardianship
    judge (art. 391) was repealed in 1975. -/
def emancipated (birth today : Date) (wedding : Option Date) : Prop :=
  completedAgeYears birth today < 18 ∧ ∃ w, wedding = some w ∧ w ≤ today

inductive Act where
  | ordinary
  | collectCapital
  | litigate
  | extraordinary
  deriving DecidableEq, Repr

inductive Assistance where
  | alone
  | withCurator
  | withCuratorAndJudge
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 394] «L'emancipazione conferisce al minore la capacita' di compiere gli atti che non
    eccedono l'ordinaria amministrazione. Il minore emancipato puo' con l'assistenza del curatore riscuotere i
    capitali sotto la condizione di un idoneo impiego e puo' stare in giudizio sia come attore sia come
    convenuto. Per gli altri atti eccedenti l'ordinaria amministrazione, oltre il consenso del curatore, e'
    necessaria l'autorizzazione del giudice tutelare.»
    [RD:1942:262 art. 397] «Il minore emancipato, che e' autorizzato all'esercizio di un'impresa commerciale,
    puo' compiere da solo gli atti che eccedono l'ordinaria amministrazione, anche se estranei all'esercizio
    dell'impresa.» -/
def assistance (businessAuthorized : Bool) : Act → Assistance
  | .ordinary => .alone
  | .collectCapital | .litigate => if businessAuthorized then .alone else .withCurator
  | .extraordinary => if businessAuthorized then .alone else .withCuratorAndJudge

/-- The leave to run a business lifts every restriction of art. 394, for private acts as well. Gifts stay excluded:
    [RD:1942:262 art. 774] «Le disposizioni precedenti si applicano anche al minore emancipato autorizzato
    all'esercizio di un'impresa commerciale.» See `Gifts.Donor.canGive`. -/
theorem business_leave_frees_all (a : Act) : assistance true a = .alone := by cases a <;> rfl

/-! ## Guardianship -/

/-- [RD:1942:262 art. 343] «Se entrambi i genitori sono morti o per altre cause non possono esercitare la patria
    potesta', si apre la tutela». -/
def guardianshipOpens (fatherCan motherCan : Bool) : Bool := !fatherCan && !motherCan

/-- Offices exempt from guardianship. [RD:1942:262 art. 351] «1) i Principi della Famiglia Reale, salve le
    disposizioni che regolano la tutela dei Principi della stessa Famiglia; 2) il Primo Ministro, Capo del
    Governo; 3) i membri del Sacro Collegio; 4) i Presidenti delle Assemblee legislative; 5) i Ministri
    Segretari di Stato.» -/
inductive ExemptOffice where
  | royalPrince | primeMinister | cardinal | presidentOfAssembly | minister
  deriving DecidableEq, Repr

/-- Whether the exempt person may waive the exemption. [RD:1942:262 art. 351] «Le persone indicate nei numeri 2,
    3, 4 e 5 possono far noto al giudice tutelare che non intendono valersi della dispensa.» -/
def ExemptOffice.mayWaive (o : ExemptOffice) : Bool := o != .royalPrince

/-- Whether the office can exist in the Republic: [COST:0:0 art. 139] «La forma repubblicana non puo' essere
    oggetto di revisione costituzionale.» That the other four have a counterpart today, such as the *Presidente del
    Consiglio* for the *Primo Ministro, Capo del Governo*, is a reading; the article was never adapted. -/
def ExemptOffice.exists (o : ExemptOffice) : Bool := o != .royalPrince

/-- FINDING: art. 351 still exempts the princes of the Royal Family. The only exemption that may not be waived
    is the one that nobody can hold since 1948. -/
theorem unwaivable_exemption_is_empty (o : ExemptOffice) : o.mayWaive = false ↔ o.exists = false := by
  cases o <;> decide

/-- Some of the persons excused on request. [RD:1942:262 art. 352] «5) chi ha compiuto gli anni sessantacinque;
    6) chi ha piu' di tre figli minori; 7) chi esercita altra tutela». -/
def excusedOnRequest (age minorChildren : Nat) (otherGuardianship : Bool) : Bool :=
  decide (65 ≤ age) || decide (3 < minorChildren) || otherGuardianship

/-! ## Support: who owes it, in which order -/

/-- Whether a gift makes the donee an obligor at all.
    [RD:1942:262 art. 437] «Il donatario e' tenuto, con precedenza su ogni altro obbligato, a prestare gli alimenti al
    donante, a meno che si tratti di donazione fatta in riguardo di un matrimonio o di una donazione
    rimuneratoria.» -/
def doneeIsObligor (inViewOfMarriage remuneratory : Bool) : Bool := !inViewOfMarriage && !remuneratory

inductive Obligor where
  | donee (inViewOfMarriage remuneratory : Bool)
  | spouse
  | child
  | remoterDescendant
  | adopter
  | parent
  | remoterAscendant
  | childInLaw
  | parentInLaw
  | formerCohabitant
  | fullSibling
  | halfSibling
  deriving DecidableEq, Repr

/-- Place in the order; `none`: not in it. So for the donee of a gift in view of a marriage or of a remuneratory one
    (`doneeIsObligor`); if he is also a relative he keeps the place of the relative.
    [RD:1942:262 art. 437] «Il donatario e' tenuto, con precedenza su ogni altro obbligato»
    [RD:1942:262 art. 433] «1) il coniuge; 2) i figli, anche adottivi, e, in loro mancanza, i discendenti
    prossimi; 3) i genitori e, in loro mancanza, gli ascendenti prossimi; gli adottanti; 4) i generi e le
    nuore; 5) il suocero e la suocera; 6) i fratelli e le sorelle germani o unilaterali, con precedenza dei
    germani sugli unilaterali.»
    [RD:1942:262 art. 436] «Lo adottante deve gli alimenti al figlio adottivo con precedenza sui genitori […] di
    lui.»
    [L:2016:76 art. 1] «l'obbligo alimentare del convivente di cui al presente comma e' adempiuto con precedenza
    sui fratelli e sorelle.»
    The remoter descendants and ascendants are bound only where the nearer are lacking.
    Reading adopted: the former cohabitant comes after everybody but the siblings, whom alone the paragraph names. -/
def Obligor.place : Obligor → Option Nat
  | .donee m r => if doneeIsObligor m r then some 0 else none
  | .spouse => some 1
  | .child => some 2
  | .remoterDescendant => some 3
  | .adopter => some 4
  | .parent => some 5
  | .remoterAscendant => some 6
  | .childInLaw => some 7
  | .parentInLaw => some 8
  | .formerCohabitant => some 9
  | .fullSibling => some 10
  | .halfSibling => some 11

/-- No two kinds of obligor share a place. -/
theorem place_injective (a b : Obligor) (h : a.place = b.place) (hb : b.place ≠ none) : a = b := by
  cases a <;> cases b <;> simp_all [Obligor.place, doneeIsObligor]

/-- A wedding gift or a remuneratory gift puts nobody in the order. -/
theorem exempt_donee_has_no_place (m r : Bool) : (Obligor.donee m r).place = none ↔ m = true ∨ r = true := by
  cases m <;> cases r <;> decide

/-- Whether the duty of a relative by marriage is over. [RD:1942:262 art. 434] «1) quando la persona che ha
    diritto agli alimenti e' passata a nuove nozze; 2) quando il coniuge, da cui deriva l'affinita', e i figli
    nati dalla sua unione con l'altro coniuge e i loro discendenti sono morti.» -/
def inLawDutyEnds (claimantRemarried spouseDead issueExtinct : Bool) : Bool :=
  claimantRemarried || (spouseDead && issueExtinct)

/-- [RD:1942:262 art. 448-bis] «non sono tenuti all'adempimento dell'obbligo di prestare gli alimenti al genitore
    nei confronti del quale e' stata pronunciata la decadenza». -/
def childOwes (parentForfeited : Bool) : Bool := !parentForfeited

/-! ## Support: how the burden is spread

    The means of each obligor, what he or she can give without hardship, are found by the court. A donee's
    are limited: [RD:1942:262 art. 438] «Il donatario non e' tenuto oltre il valore della donazione tuttora
    esistente nel suo patrimonio.» -/

/-- What each degree bears of `need`, first degree first, given its total means.
    [RD:1942:262 art. 441] «Se le persone chiamate in grado anteriore alla prestazione non sono in condizioni di
    sopportare l'onere in tutto o in parte, l'obbligazione stessa e' posta in tutto o in parte a carico delle
    persone chiamate in grado posteriore.» The computation is that of the reduction of gifts: the first in
    line is used up before the next is touched. -/
def spread (need : Rat) (means : List Rat) : List Rat := ForcedHeirship.cutGifts need means

/-- [RD:1942:262 art. 441] «Se piu' persone sono obbligate nello stesso grado alla prestazione degli alimenti,
    tutte devono concorrere alla prestazione stessa, ciascuna in proporzione delle proprie condizioni
    economiche.» -/
def withinDegree (borne : Rat) (means : List Rat) : List Rat := means.map (borne / means.sum * ·)

/-- The need is covered whenever the means of all obligors together suffice, and never exceeded. -/
theorem spread_covers (need : Rat) (means : List Rat) (h0 : 0 ≤ need) (h : ∀ m ∈ means, 0 ≤ m) :
    (spread need means).sum = if need ≤ means.sum then need else means.sum :=
  ForcedHeirship.cutGifts_sum need means h0 h

/-- While the first degree can bear the need, all later ones owe nothing. -/
theorem later_degrees_free (need m : Rat) (rest : List Rat) (h : need ≤ m) (hn : ∀ x ∈ rest, 0 ≤ x) :
    ∃ r, spread need (m :: rest) = need :: r ∧ ∀ c ∈ r, c = 0 :=
  ForcedHeirship.earlier_gifts_safe need m rest h hn

/-- Within a degree the parts add up to what the degree bears. -/
theorem withinDegree_sum (borne : Rat) (means : List Rat) (h : means.sum ≠ 0) :
    (withinDegree borne means).sum = borne := by
  have key : ∀ (l : List Rat) (c : Rat), (l.map (c * ·)).sum = c * l.sum := by
    intro l c
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind
  unfold withinDegree
  rw [key]; grind

/-- A need of 900 a month; the children can give 400 and 200, the one sibling 1000. The children bear 600 in
    the proportion of two to one, the sibling the missing 300. -/
theorem support_example :
    spread 900 [600, 1000] = [600, 300] ∧ withinDegree 600 [400, 200] = [400, 200] := by decide +kernel

end ItalianLaw.Family.Parenthood
