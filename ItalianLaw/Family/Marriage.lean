import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms
import ItalianLaw.Family.Kinship

/-!
# Marriage

Codice civile, artt. 84–89 (capacity and impediments), 93–100 (banns), 117–124 (nullity and its time
limits), 156, 159–197 (community of property), 337-ter and 337-sexies (contributions, family home), with
L. 898/1970 on divorce and L. 76/2016 on civil unions and cohabitation where they meet these rules.

    LEFT OUT L:2016:76 1: used only where cited; the cohabitation contract is in Family/CohabitationContracts.lean
    LEFT OUT RD:1942:262 88: before the judgment, committal for trial or an order of arrest only suspends the wedding
    LEFT OUT RD:1942:262 100: shortening or leaving out the banns by leave of the court
    LEFT OUT RD:1942:262 117: who may sue, the claim of a parent or the prosecutor for minority, the marriage of the spouse of an absent person
    LEFT OUT RD:1942:262 122: which mistakes are essential, except the pregnancy; for convictions the action waits until they are final
    LEFT OUT RD:1942:262 179: the exception for goods that serve the common business is the input `servesCommonBusiness`
    LEFT OUT RD:1942:262 192: refund for goods taken by creditors of one spouse, see PropertyRegime.refundsCommunity
    LEFT OUT RD:1940:1443 473-bis.21: only the attempt at conciliation in the first hearing is used
    LEFT OUT L:1970:898 9: rights of children, parents and collaterals to the pension, several former spouses, procedure
-/

namespace ItalianLaw.Family.Marriage

open ItalianLaw.Core
open ItalianLaw.Family.Kinship (Path)

/-! ## Age -/

/-- [RD:1942:262 art. 84] «I minori di eta' non possono contrarre matrimonio.» The court may «ammettere per
    gravi motivi al matrimonio chi abbia compiuto i sedici anni.» -/
def oldEnoughToMarry (birth wedding : Date) (admittedByCourt : Bool) : Prop :=
  18 ≤ completedAgeYears birth wedding ∨ (16 ≤ completedAgeYears birth wedding ∧ admittedByCourt = true)

/-- [L:2016:76 art. 1] «Due persone maggiorenni dello stesso sesso costituiscono un'unione civile». No court
    can admit a minor. -/
def oldEnoughForCivilUnion (birth day : Date) : Prop := 18 ≤ completedAgeYears birth day

/-- The age rule of the civil union is the stricter one, and the two differ only for those of sixteen and
    seventeen admitted by the court. -/
theorem civil_union_age_stricter (birth day : Date) (c : Bool) :
    (oldEnoughForCivilUnion birth day → oldEnoughToMarry birth day c) ∧
    (oldEnoughToMarry birth day c ∧ ¬ oldEnoughForCivilUnion birth day ↔
      16 ≤ completedAgeYears birth day ∧ completedAgeYears birth day < 18 ∧ c = true) := by
  unfold oldEnoughForCivilUnion oldEnoughToMarry
  constructor
  · exact Or.inl
  · constructor
    · rintro ⟨h | h, k⟩
      · exact absurd h k
      · exact ⟨h.1, by omega, h.2⟩
    · rintro ⟨h, k, l⟩; exact ⟨Or.inr ⟨h, l⟩, by omega⟩

/-! ## Kinship, affinity, adoption -/

/-- Ties between two persons who want to marry. In `affine` the path runs between the spouse of the first
    and the second person; `annulled` tells that the marriage which created the affinity was declared
    void. In the collateral line an affinity must exist: art. 78 does not say whether it outlives a divorce
    (`Kinship.affinitySurvives`), so a tie through a dissolved marriage is entered only if it is held to last. -/
inductive Bond where
  | kin (path : Path)
  | affine (path : Path) (annulled : Bool)
  | adopterAndAdoptedOrIssue
  | adoptedBySamePerson
  | adoptedAndChildOfAdopter
  | adoptedAndSpouseOfAdopter
  | adopterAndSpouseOfAdopted
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 87] «Non possono contrarre matrimonio fra loro: 1) gli ascendenti e i discendenti in
    linea retta […]; 2) i fratelli e le sorelle germani, consanguinei o uterini; 3) lo zio e la nipote, la
    zia e il nipote; 4) gli affini in linea retta; il divieto sussiste anche nel caso in cui l'affinita'
    deriva da matrimonio dichiarato nullo o sciolto o per il quale e' stata pronunziata la cessazione degli
    effetti civili; 5) gli affini in linea collaterale in secondo grado; 6) l'adottante, l'adottato e i suoi
    discendenti; 7) i figli adottivi della stessa persona; 8) l'adottato e i figli dell'adottante; 9)
    l'adottato e il coniuge dell'adottante, l'adottante e il coniuge dell'adottato.» -/
def Bond.barred : Bond → Prop
  | .kin p => p.direct ∨ p = ⟨1, 1⟩ ∨ p = ⟨1, 2⟩ ∨ p = ⟨2, 1⟩
  | .affine p annulled => p.direct ∨ (p = ⟨1, 1⟩ ∧ annulled = false)
  | _ => True

instance (b : Bond) : Decidable b.barred := by cases b <;> unfold Bond.barred <;> infer_instance

/-- The paragraph of art. 87 under which the court may authorize the marriage, if any.
    [RD:1942:262 art. 87] «puo' autorizzare il matrimonio nei casi indicati dai numeri 3 e 5» (fourth
    paragraph) and «L'autorizzazione puo' essere accordata anche nel caso indicato dal numero 4, quando
    l'affinita' deriva da matrimonio dichiarato nullo» (fifth paragraph). -/
def Bond.waiverParagraph : Bond → Option Nat
  | .kin p => if p = ⟨1, 2⟩ ∨ p = ⟨2, 1⟩ then some 4 else none
  | .affine p annulled =>
      if p.direct then (if annulled then some 5 else none)
      else if p = ⟨1, 1⟩ ∧ annulled = false then some 4 else none
  | _ => none

/-- The nine numbers amount to a rule on degrees: among kin the direct line without limit and the
    collateral line to the third degree. First cousins (fourth degree) may marry, and so may a great-uncle
    and his great-niece. -/
theorem kin_barred_iff (p : Path) : (Bond.kin p).barred ↔ p.direct ∨ p.degree ≤ 3 := by
  obtain ⟨u, d⟩ := p
  simp only [Bond.barred, Path.direct, Path.degree, Path.mk.injEq]; omega

/-- Among affines the collateral line is barred to the second degree only, and only while the affinity
    lasts. -/
theorem affine_barred_iff (p : Path) (n : Bool) :
    (Bond.affine p n).barred ↔ p.direct ∨ (p.degree ≤ 2 ∧ n = false) := by
  obtain ⟨u, d⟩ := p
  simp only [Bond.barred, Path.direct, Path.degree, Path.mk.injEq]
  cases n <;> simp <;> omega

/-- Only what is barred can be authorized, and the direct line of kinship and adoption never can. -/
theorem waiver_only_if_barred (b : Bond) (n : Nat) (h : b.waiverParagraph = some n) :
    b.barred ∧ ∀ p : Path, p.direct → b ≠ .kin p := by
  cases b with
  | kin p =>
      simp only [Bond.waiverParagraph] at h
      split at h
      · next hp =>
          refine ⟨by unfold Bond.barred; rcases hp with h | h <;> simp [h], ?_⟩
          rintro q hq he
          cases he
          rcases hp with rfl | rfl <;> simp [Path.direct] at hq
      · cases h
  | affine p a =>
      refine ⟨?_, fun _ _ => by simp⟩
      simp only [Bond.waiverParagraph] at h
      unfold Bond.barred
      split at h
      · next hp => exact Or.inl hp
      · split at h
        · next hp => exact Or.inr hp
        · cases h
  | _ => simp [Bond.waiverParagraph] at h

/-- [RD:1942:262 art. 117] «Nei casi in cui si sarebbe potuta accordare l'autorizzazione ai sensi del quarto
    comma dell'articolo 87, il matrimonio non puo' essere impugnato dopo un anno dalla celebrazione.»
    Whether a marriage between persons so tied can still be challenged. -/
def Bond.challengeable (b : Bond) (wedding today : Date) : Prop :=
  b.barred ∧ (b.waiverParagraph = some 4 → today ≤ plainExpiry wedding (.years 1))

/-- FINDING: art. 117 refers to the fourth paragraph of art. 87 and forgets the fifth. Marriage with a
    parent or child of one's former spouse whose marriage was annulled could have been authorized just as
    well, yet it stays open to challenge for ever, while uncle and niece are safe after a year. -/
theorem annulled_affinity_never_safe (n : Nat) (wedding today : Date) :
    (Bond.affine ⟨0, n⟩ true).waiverParagraph = some 5 ∧
    (Bond.affine ⟨0, n⟩ true).challengeable wedding today ∧
    (plainExpiry wedding (.years 1) < today → ¬ (Bond.kin ⟨1, 2⟩).challengeable wedding today) := by
  refine ⟨by simp [Bond.waiverParagraph, Path.direct], ⟨by simp [Bond.barred, Path.direct], ?_⟩, ?_⟩
  · intro h; simp [Bond.waiverParagraph, Path.direct] at h
  · intro h k
    have h1 := k.2 (by decide)
    have a : (plainExpiry wedding (.years 1)).toEpochDays < today.toEpochDays := h
    have b : today.toEpochDays ≤ (plainExpiry wedding (.years 1)).toEpochDays := h1
    omega

/-! ## Homicide -/

inductive Partner where
  | spouse
  | civilPartner
  deriving DecidableEq, Repr

inductive NewUnion where
  | marriage
  | civilUnion
  deriving DecidableEq, Repr

/-- Whether a final conviction for killing, or trying to kill, somebody's partner bars a union with the
    survivor.
    [RD:1942:262 art. 88] «Non possono contrarre matrimonio tra loro le persone delle quali l'una e' stata
    condannata per omicidio consumato o tentato sul coniuge dell'altra.»
    [L:2016:76 art. 1] «la condanna definitiva di un contraente per omicidio consumato o tentato nei confronti
    di chi sia coniugato o unito civilmente con l'altra parte»
    `none`: art. 88 says *coniuge*. Paragraph 20 puts the civil partner beside the spouse in all laws, but this
    [L:2016:76 art. 1] «non si applica alle norme del codice civile non richiamate espressamente nella presente legge».
    The law does recall art. 88, though only for cohabitation contracts (paragraphs 57 and 58). Whether that is enough to
    carry the equation into art. 88 itself it does not say. -/
def homicideBars : NewUnion → Partner → Option Bool
  | .marriage, .spouse => some true
  | .marriage, .civilPartner => none
  | .civilUnion, _ => some true

/-- FINDING: the law of 2016 bars a civil union with the killer of a civil partner and leaves open whether the same
    person may marry the survivor. Art. 88 was not amended, as artt. 86 and 124 were, and the text decides neither
    way (`homicideBars`). -/
theorem homicide_gap (u : NewUnion) (p : Partner) :
    homicideBars u p = none ↔ u = .marriage ∧ p = .civilPartner := by
  cases u <;> cases p <;> decide

/-! ## The waiting time of the widow or divorcee -/

/-- [RD:1942:262 art. 89] «Non puo' contrarre matrimonio la donna, se non dopo trecento giorni dallo
    scioglimento, dall'annullamento o dalla cessazione degli effetti civili del precedente matrimonio.»
    `exempt` covers the divorces under art. 3, number 2, letters b) and f) of L. 898/1970, nullity for
    impotence, the authorization of the court and the end of a pregnancy. -/
def mayRemarry (ended wedding : Date) (exempt : Bool) : Prop :=
  300 < Date.daysBetween ended wedding ∨ exempt = true

/-- Months of separation before divorce can be asked for. [L:1970:898 art. 3] «almeno dodici mesi dalla data
    dell'udienza di comparizione dei coniugi nella procedura di separazione personale e da sei mesi nel
    caso di separazione consensuale»
    After a separation agreed through lawyers or before the registrar the time runs from the date of the agreement. -/
def separationMonths (consensual : Bool) : Nat := if consensual then 6 else 12

def divorceFrom (hearing : Date) (consensual : Bool) : Date :=
  hearing.addMonths (separationMonths consensual)

/-- Months from the first step to the request for dissolution of a civil union. [L:2016:76 art. 1] «la domanda
    di scioglimento dell'unione civile e' proposta decorsi tre mesi dalla data della manifestazione di
    volonta' di scioglimento dell'unione.» No separation comes before it. -/
def civilUnionMonths : Nat := 3

theorem civil_union_ends_sooner (c : Bool) : civilUnionMonths < separationMonths c := by
  cases c <;> decide

/-- Art. 4 of the divorce law went out of force on this day, for proceedings begun after it: [L:1970:898 art. 3]
    «Ai procedimenti pendenti alla data del 28 febbraio 2023 si applicano le disposizioni anteriormente vigenti». -/
def conciliationRepealed : Date := ⟨2023, 2, 28⟩

/-- What the judge must have before pronouncing the divorce. [L:1970:898 art. 1] «esperito inutilmente il
    tentativo di conciliazione di cui al successivo articolo 4, accerta che la comunione spirituale e
    materiale tra i coniugi non puo' essere mantenuta o ricostituita per l'esistenza di una delle cause
    previste dall'articolo 3». `attempt`: an attempt under art. 4 was made, in proceedings begun on that day. -/
def divorceGrantable (attempt : Option Date) (cause : Bool) : Prop :=
  cause = true ∧ ∃ d, attempt = some d ∧ d ≤ conciliationRepealed

/-- FINDING: a dead reference. Artt. 1 and 2 of the divorce law still ask for the attempt at conciliation of
    art. 4, [L:1970:898 art. 4] «ARTICOLO ABROGATO DAL D.LGS. 10 OTTOBRE 2022, N. 149, COME MODIFICATO DALLA
    L. 29 DICEMBRE 2022, N. 197». By the letter no divorce begun since could be granted by a
    court. The attempt that the judge makes today rests on another provision, [RD:1940:1443 art. 473-bis.21] «ne tenta la
    conciliazione», which artt. 1 and 2 do not name. -/
theorem divorce_letter_unsatisfiable (d : Date) (cause : Bool) (h : conciliationRepealed < d) :
    ¬ divorceGrantable (some d) cause := by
  rintro ⟨_, x, h1, h2⟩
  cases h1
  have a : conciliationRepealed.toEpochDays < d.toEpochDays := h
  have b : d.toEpochDays ≤ conciliationRepealed.toEpochDays := h2
  omega

/-! ## Banns -/

/-- Days on which the wedding may take place after the banns were completed on `published`.
    [RD:1942:262 art. 99] «Il matrimonio non puo' essere celebrato prima del quarto giorno dopo compiuta la
    pubblicazione. Se il matrimonio non e' celebrato nei centottanta giorni successivi, la pubblicazione si
    considera come non avvenuta.»
    `fromFourthDay`: the 180 days follow the fourth day; otherwise the completion of the banns. The words «giorni
    successivi» allow both. -/
def bannsCover (fromFourthDay : Bool) (published wedding : Date) : Prop :=
  4 ≤ Date.daysBetween published wedding ∧
    Date.daysBetween published wedding ≤ if fromFourthDay then 184 else 180

/-- [DPR:2000:396 art. 57] «Trascorsi i tre giorni successivi alla pubblicazione» -/
def registrarMayProceed (published wedding : Date) : Prop := 3 < Date.daysBetween published wedding

/-- The code and the civil registry rules count to the same first day. -/
theorem banns_rules_agree (f : Bool) (p w : Date) :
    bannsCover f p w ↔ registrarMayProceed p w ∧ Date.daysBetween p w ≤ if f then 184 else 180 := by
  unfold bannsCover registrarMayProceed; omega

/-- A woman bound by the 300 days cannot use banns completed before the end of her first marriage, however the 180
    days are counted. -/
theorem banns_expire_before_waiting_time (f : Bool) (published ended wedding : Date) (h : published ≤ ended)
    (k : mayRemarry ended wedding false) : ¬ bannsCover f published wedding := by
  have h' : published.toEpochDays ≤ ended.toEpochDays := h
  unfold mayRemarry at k; unfold bannsCover
  simp only [Date.daysBetween, Bool.false_eq_true, or_false] at *
  cases f <;> simp <;> omega

/-! ## Nullity: when the action is too late -/

inductive Ground where
  | minority        -- art. 84
  | priorBond       -- art. 86
  | interdiction    -- art. 119
  | incapacity      -- art. 120
  | coercion        -- art. 122
  | mistake         -- art. 122
  | simulation      -- art. 123
  deriving DecidableEq, Repr

/-- Facts on which the limits depend. -/
structure Course where
  birth : Date
  wedding : Date
  /-- The spouses lived together for a year after the interdiction was revoked, capacity was regained, the
      coercion ended or the mistake was found out. -/
  yearTogetherAfterwards : Bool
  /-- They lived as husband and wife after the wedding. -/
  livedAsSpouses : Bool

/-- Whether the spouse whom the ground protects may still bring the action: the one who married as a minor, was
    interdicted (after the revocation), incapable, coerced or mistaken. For a violation of art. 84 the limit of a year
    is named for that spouse only.

    [RD:1942:262 art. 117] «puo' essere proposta personalmente dal minore non oltre un anno dal
    raggiungimento della maggiore eta'»
    [RD:1942:262 art. 119] «L'azione non puo' essere proposta se, dopo revocata l'interdizione, vi e' stata
    coabitazione per un anno.»
    [RD:1942:262 art. 120] «L'azione non puo' essere proposta se vi e' stata coabitazione per un anno dopo che
    il coniuge incapace ha recuperato la pienezza delle facolta' mentali.»
    [RD:1942:262 art. 122] «L'azione non puo' essere proposta se vi e' stata coabitazione per un anno dopo che
    siano cessate la violenza o le cause che hanno determinato il timore ovvero sia stato scoperto
    l'errore.»
    [RD:1942:262 art. 123] «L'azione non puo' essere proposta decorso un anno dalla celebrazione del matrimonio
    ovvero nel caso in cui i contraenti abbiano convissuto come coniugi successivamente alla celebrazione
    medesima.»
    [RD:1942:262 art. 124] «Il coniuge puo' in qualunque tempo impugnare il matrimonio o l'unione civile tra
    persone dello stesso sesso dell'altro coniuge». Kinship and affinity are in `Bond.challengeable`. -/
def actionOpen (g : Ground) (c : Course) (today : Date) : Prop :=
  match g with
  | .minority => today ≤ plainExpiry (c.birth.addYears 18) (.years 1)
  | .priorBond => True
  | .interdiction | .incapacity | .coercion | .mistake => c.yearTogetherAfterwards = false
  | .simulation => today ≤ plainExpiry c.wedding (.years 1) ∧ c.livedAsSpouses = false

/-- For the defects of consent the passage of time alone never closes the action: whether it is open does
    not depend on the day. Only minority and simulation have a limit on the calendar. -/
theorem only_two_calendar_limits (g : Ground) (h : g ≠ .minority) (k : g ≠ .simulation) (c : Course)
    (t t' : Date) : actionOpen g c t ↔ actionOpen g c t' := by
  cases g <;> first | contradiction | exact Iff.rfl

/-- Art. 233 went out of force on this day. -/
def denialArticleRepealed : Date := ⟨2014, 2, 7⟩

/-- Mistake about a pregnancy caused by somebody else.
    [RD:1942:262 art. 122] «lo stato di gravidanza causato da persona diversa dal soggetto caduto in errore,
    purche' vi sia stato disconoscimento ai sensi dell'articolo 233, se la gravidanza e' stata portata a
    termine.» `denied` is the day on which paternity was denied. -/
def pregnancyMistake (carriedToTerm : Bool) (denied : Option Date) : Prop :=
  carriedToTerm = false ∨ ∃ d, denied = some d ∧ d < denialArticleRepealed

/-- FINDING: a dead reference. [RD:1942:262 art. 233] «ARTICOLO ABROGATO DAL D.LGS. 28 DICEMBRE 2013, N. 154».
    Denial of paternity is now in art. 243-bis, which art. 122 does not name. By its letter this ground of
    nullity can no longer be met when the child is born, whatever has been proved about paternity. -/
theorem pregnancy_mistake_dead (d : Date) (h : denialArticleRepealed ≤ d) :
    ¬ pregnancyMistake true (some d) := by
  rintro (h1 | ⟨x, h1, h2⟩)
  · cases h1
  · cases h1
    have a : denialArticleRepealed.toEpochDays ≤ d.toEpochDays := h
    have b : d.toEpochDays < denialArticleRepealed.toEpochDays := h2
    omega

/-! ## Community of property: what falls in

    [RD:1942:262 art. 159] «Il regime patrimoniale legale della famiglia, in mancanza di diversa convenzione
    stipulata a norma dell'articolo 162, e' costituito dalla comunione dei beni». -/

inductive Asset where
  | ownedBefore
  | giftOrInheritance (assignedToCommunity : Bool)
  | strictlyPersonal
  | professional (servesCommonBusiness : Bool)
  | damages
  | boughtWithPersonal (declared : Bool)
  | otherPurchase
  | fruitsOfOwnGoods
  | ownEarnings
  /-- Goods of a business that one spouse founded after the wedding, and what a business founded before has
      grown by. Its original goods are `ownedBefore`. -/
  | ownBusiness
  | businessRunTogether (foundedBefore : Bool)
  deriving DecidableEq, Repr

inductive Fate where
  | personal
  | common             -- from the day of purchase
  | commonIfLeft       -- only what is not consumed when the community ends
  | commonGains        -- profits and increases only
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 177] «a) gli acquisti compiuti dai due coniugi insieme o separatamente durante il
    matrimonio, ad esclusione di quelli relativi ai beni personali; b) i frutti dei beni propri di ciascuno
    dei coniugi, percepiti e non consumati allo scioglimento della comunione; c) i proventi dell'attivita'
    separata di ciascuno dei coniugi se, allo scioglimento della comunione, non siano stati consumati; d) le
    aziende gestite da entrambi i coniugi e costituite dopo il matrimonio.»
    [RD:1942:262 art. 178] «si considerano oggetto della comunione solo se sussistono al momento dello
    scioglimento di questa»
    [RD:1942:262 art. 179] «Non costituiscono oggetto della comunione e sono beni personali del coniuge».

    `registered`: land, or movables of art. 2683. `deedSaysSo`: the exclusion is in the deed and the other
    spouse was a party to it. [RD:1942:262 art. 179] «e' escluso dalla comunione, ai sensi delle lettere c), d)
    ed f) del precedente comma, quando tale esclusione risulti dall'atto di acquisto se di esso sia stato
    parte anche l'altro coniuge.» -/
def Asset.fate (a : Asset) (registered deedSaysSo : Bool) : Fate :=
  let formal := !registered || deedSaysSo
  match a with
  | .ownedBefore | .damages => .personal
  | .giftOrInheritance assigned => if assigned then .common else .personal
  | .strictlyPersonal => if formal then .personal else .common
  | .professional serves => if formal && !serves then .personal else .common
  | .boughtWithPersonal declared => if formal && declared then .personal else .common
  | .otherPurchase => .common
  | .fruitsOfOwnGoods | .ownEarnings | .ownBusiness => .commonIfLeft
  | .businessRunTogether before => if before then .commonGains else .common

/-- The form of the deed decides exactly the letters c), d) and f): for every other asset it is
    indifferent whether the other spouse signed. -/
theorem deed_matters_only (a : Asset) (r : Bool) (h : a.fate r true ≠ a.fate r false) :
    r = true ∧ (a = .strictlyPersonal ∨ a = .professional false ∨ a = .boughtWithPersonal true) := by
  cases r <;> cases a <;> simp_all [Asset.fate]

/-- Saved earnings are shared at the end, invested earnings at once, spent ones never: the same salary has
    three fates, and the choice belongs to the spouse who earns it. -/
theorem fate_of_a_salary :
    Asset.ownEarnings.fate false false = .commonIfLeft ∧
    Asset.otherPurchase.fate true true = .common := by decide

/-! ## Community of property: the end -/

/-- Accounts at the end of the community, in cents. `owedBy` is what a spouse took from the community for
    other ends, `owedTo` what a spouse put into it from personal goods (art. 192). -/
structure Accounts where
  assets : Nat
  debts : Nat
  owedByA : Nat
  owedByB : Nat
  owedToA : Nat
  owedToB : Nat

/-- [RD:1942:262 art. 194] «La divisione dei beni della comunione legale si effettua ripartendo in parti uguali
    l'attivo e il passivo.» -/
def Accounts.half (c : Accounts) : Rat :=
  ((c.assets : Rat) - c.debts + c.owedByA + c.owedByB - c.owedToA - c.owedToB) / 2

/-- [RD:1942:262 art. 192] «Ciascuno dei coniugi e' tenuto a rimborsare alla comunione le somme prelevate dal
    patrimonio comune per fini diversi dall'adempimento delle obbligazioni previste dall'articolo 186.» «Ciascuno
    dei coniugi puo' richiedere la restituzione delle somme prelevate dal patrimonio personale ed impiegate
    in spese ed investimenti del patrimonio comune.» -/
def Accounts.toA (c : Accounts) : Rat := c.half - c.owedByA + c.owedToA
def Accounts.toB (c : Accounts) : Rat := c.half - c.owedByB + c.owedToB

/-- Division gives out exactly the net community, and the spouses differ by nothing but their refunds. -/
theorem division_conserves (c : Accounts) :
    c.toA + c.toB = (c.assets : Rat) - c.debts ∧
    c.toA - c.toB = ((c.owedToA : Rat) - c.owedByA) - ((c.owedToB : Rat) - c.owedByB) := by
  unfold Accounts.toA Accounts.toB Accounts.half; constructor <;> grind

/-- A sum taken for private ends costs the taker half of it in the end, and gains the other nothing. -/
theorem withdrawal_costs_half (c : Accounts) (x : Nat) :
    let c' : Accounts := { c with assets := c.assets, owedByA := c.owedByA + x }
    c'.toA = c.toA - (x : Rat) / 2 ∧ c'.toB = c.toB + (x : Rat) / 2 := by
  simp only [Accounts.toA, Accounts.toB, Accounts.half, Rat.natCast_add]; constructor <;> grind

def smaller (a b : Rat) : Rat := if a ≤ b then a else b

/-- What a creditor of the community obtains: first the common goods, then the personal goods of each spouse.
    [RD:1942:262 art. 190] «I creditori possono agire in via sussidiaria sui beni personali di ciascuno dei
    coniugi, nella misura della meta' del credito, quando i beni della comunione non sono sufficienti a
    soddisfare i debiti su di essa gravanti.»
    Reading adopted: half of the credit, not of what the common goods left unpaid. Not modelled: a spouse who
    contracted the debt in person answers for all of it under the general rules. -/
def creditorObtains (credit common goodsA goodsB : Rat) : Rat :=
  let a := smaller (credit / 2) goodsA
  let b := smaller (credit / 2) goodsB
  smaller credit (common + a + b)

/-- FINDING: for a debt of the community that the richer spouse did not contract in person, the limit of one half
    makes the creditor bear the poverty of the other, however rich that spouse is. If one spouse has nothing, common goods below half of the credit leave the creditor unpaid, and the
    result does not change with the wealth of the other. -/
theorem creditor_bears_insolvency (credit common goodsA : Rat) (h0 : 0 ≤ credit)
    (h1 : common < credit / 2) (h2 : credit / 2 ≤ goodsA) :
    creditorObtains credit common goodsA 0 = common + credit / 2 ∧ common + credit / 2 < credit := by
  unfold creditorObtains smaller; constructor <;> grind

/-- If each spouse can bear half, the creditor is always paid in full. -/
theorem creditor_paid (credit common goodsA goodsB : Rat) (hc : 0 ≤ common)
    (h1 : credit / 2 ≤ goodsA) (h2 : credit / 2 ≤ goodsB) :
    creditorObtains credit common goodsA goodsB = credit := by
  unfold creditorObtains smaller; grind

/-- Whether the spouse who did not consent to a disposal of land may still have it annulled.
    [RD:1942:262 art. 184] «entro un anno dalla data in cui ha avuto conoscenza dell'atto e in ogni caso entro
    un anno dalla data di trascrizione. Se l'atto non sia stato trascritto e quando il coniuge non ne abbia
    avuto conoscenza prima dello scioglimento della comunione l'azione non puo' essere proposta oltre l'anno
    dallo scioglimento stesso.» -/
def mayAnnulDisposal (known registered dissolved : Option Date) (today : Date) : Prop :=
  let within := fun d : Option Date => ∀ x, d = some x → today ≤ plainExpiry x (.years 1)
  within known ∧ within registered ∧
    (registered = none → (∀ k, known = some k → ∀ x, dissolved = some x → x ≤ k) → within dissolved)

/-- Registration closes the action after a year even for a spouse who never knew of the disposal. -/
theorem registration_binds_the_ignorant (r today : Date) (dissolved : Option Date)
    (h : plainExpiry r (.years 1) < today) : ¬ mayAnnulDisposal none (some r) dissolved today := by
  intro k
  have h1 := k.2.1 r rfl
  have a : (plainExpiry r (.years 1)).toEpochDays < today.toEpochDays := h
  have b : today.toEpochDays ≤ (plainExpiry r (.years 1)).toEpochDays := h1
  omega

/-! ## After divorce -/

/-- Share of the other's severance pay. [L:1970:898 art. 12-bis] «Tale percentuale e' pari al quaranta per
    cento dell'indennita' totale riferibile agli anni in cui il rapporto di lavoro e' coinciso con il
    matrimonio.» Due only [L:1970:898 art. 12-bis] «se non passato a nuove nozze e in quanto sia titolare di
    assegno ai sensi dell'articolo 5».
    Reading adopted: the pay is spread evenly over the period of work, here counted in months; months of marriage
    beyond those worked do not count. -/
def severanceShare (pay : Rat) (monthsWorked monthsMarriedAndWorked : Nat) (holdsAllowance remarried : Bool) :
    Rat :=
  if holdsAllowance && !remarried then
    40 / 100 * (pay * ((Nat.min monthsMarriedAndWorked monthsWorked : Nat) / monthsWorked)) else 0

/-- At most 40 % of the whole, reached when all the work fell within the marriage. -/
theorem severance_full (pay : Rat) (n : Nat) (h : 0 < n) :
    severanceShare pay n n true false = 2 / 5 * pay := by
  have : (0 : Rat) < n := by exact_mod_cast h
  have hm : Nat.min n n = n := Nat.min_self n
  simp only [severanceShare, Bool.not_false, Bool.and_self, ite_true, hm]; grind

/-- Never more than 40 % of the whole, whatever the months. -/
theorem severance_at_most_two_fifths (pay : Rat) (w m : Nat) (a r : Bool) (hp : 0 ≤ pay) :
    severanceShare pay w m a r ≤ 2 / 5 * pay := by
  have hq : ((Nat.min m w : Nat) : Rat) / w ≤ 1 := by
    have hle : ((Nat.min m w : Nat) : Rat) ≤ w := by exact_mod_cast Nat.min_le_right m w
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp [Rat.div_def]; decide
    · have hw : (0 : Rat) < w := by exact_mod_cast h
      have hi : (0 : Rat) ≤ (w : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 hw)
      have hm := Rat.mul_le_mul_of_nonneg_right hle hi
      have h1 : (w : Rat) * (w : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
      rw [Rat.div_def]; grind
  have hx := Rat.mul_le_mul_of_nonneg_left hq hp
  unfold severanceShare
  split <;> grind

inductive PensionClaim where
  | whole
  | shareSetByCourt
  deriving DecidableEq, Repr

/-- Survivor's pension of a divorced spouse, or former civil partner, who holds an allowance and has not
    married again.
    [L:1970:898 art. 9] «in assenza di un coniuge superstite avente i requisiti per la pensione di
    reversibilita'» the whole (second paragraph); «Qualora esista un coniuge superstite» a «quota della
    pensione» that the court sets «tenendo conto della durata del rapporto» (third paragraph).
    [L:2016:76 art. 1] «Si applicano, in quanto compatibili, gli articoli 5, primo, quinto, sesto, settimo,
    ottavo, decimo e undicesimo comma, 9 secondo comma, 9-bis, 10 secondo comma, 12-bis».
    `none`: a former civil partner beside a survivor. Paragraph 25 names only the second paragraph of art. 9, but
    paragraph 20 extends all provisions with the word *coniuge*, [L:2016:76 art. 1] «ovunque ricorrono nelle leggi», and
    its exceptions do not include the divorce law. -/
def survivorPension (former : Partner) (survivingPartner : Bool) : Option PensionClaim :=
  if !survivingPartner then some .whole
  else match former with
    | .spouse => some .shareSetByCourt
    | .civilPartner => none

/-- FINDING: for civil unions paragraph 25 calls up only the second paragraph of art. 9, while the general clause of
    paragraph 20 would bring in the third as well. When the deceased has formed a new union, a divorced spouse shares
    the pension with the survivor; whether a former civil partner in the same position does, the two paragraphs leave
    undecided. -/
theorem civil_partner_pension_undecided (f : Partner) (s : Bool) :
    survivorPension f s = none ↔ f = .civilPartner ∧ s = true := by
  cases f <;> cases s <;> decide

/-! ## Maintenance and the home -/

/-- [RD:1942:262 art. 156] «stabilisce a vantaggio del coniuge cui non sia addebitabile la separazione il
    diritto di ricevere dall'altro coniuge quanto e' necessario al suo mantenimento, qualora egli non abbia
    adeguati redditi propri.» The adequacy of income is for the court. -/
def maintenanceDue (charged : Bool) (lacksIncome : Finding) : Option Bool :=
  if charged then some false else lacksIncome.decide true false

/-- [RD:1942:262 art. 337-ter] «Salvo accordi diversi liberamente sottoscritti dalle parti, ciascuno dei genitori
    provvede al mantenimento dei figli in misura proporzionale al proprio reddito». The rule without another
    agreement; the court takes note of agreements «se non contrari all'interesse dei figli», which is not
    modelled, nor are the five criteria by which the court fixes a periodic allowance. What a parent with `own` income owes of `need`, the other earning `other`. -/
def contribution (need own other : Rat) : Rat := need * (own / (own + other))

/-- The contributions cover the need, and each parent gives the same fraction of income. -/
theorem contributions_cover (need a b : Rat) (h : 0 < a + b) :
    contribution need a b + contribution need b a = need ∧
    contribution need a b * b = contribution need b a * a := by
  unfold contribution
  have e : b + a = a + b := by grind
  rw [e]
  constructor <;> grind

/-- [RD:1942:262 art. 337-sexies] «Il diritto al godimento della casa familiare viene meno nel caso che
    l'assegnatario non abiti o cessi di abitare stabilmente nella casa familiare o conviva more uxorio o
    contragga nuovo matrimonio.» -/
def keepsHome (livesThere cohabits remarried : Bool) : Bool := livesThere && !cohabits && !remarried

/-- Months for which a surviving cohabitant may stay in the home of the deceased. Not modelled: the assignment of the
    home under art. 337-sexies, which goes before, and the earlier end when the survivor leaves the home, marries or
    forms a civil union or a new cohabitation.
    [L:2016:76 art. 1] «per due anni o per un periodo pari alla convivenza se superiore a due anni e comunque non
    oltre i cinque anni. Ove nella stessa coabitino figli minori o figli disabili del convivente superstite,
    il medesimo ha diritto di continuare ad abitare nella casa di comune residenza per un periodo non
    inferiore a tre anni.» -/
def cohabitantStays (monthsTogether : Nat) (childAtHome : Bool) : Nat :=
  let base := min 60 (max 24 monthsTogether)
  if childAtHome then max 36 base else base

/-- Between two and five years, and three to five with a child at home. The child makes a difference only
    after less than three years together. -/
theorem cohabitant_stay_bounds (m : Nat) :
    24 ≤ cohabitantStays m false ∧ cohabitantStays m true ≤ 60 ∧ 36 ≤ cohabitantStays m true ∧
    (cohabitantStays m false < cohabitantStays m true ↔ m < 36) := by
  simp only [cohabitantStays]; simp; omega

end ItalianLaw.Family.Marriage
