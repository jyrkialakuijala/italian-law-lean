import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Gifts

What a gift is, what it can contain, who can give, the form, the clauses that may be added to it, and
its revocation. Text: Civil Code, artt. 769–809; L. 16 February 1913, n. 89, artt. 47, 48, 58 (witnesses to
the deed). The reduction of gifts that harm the reserved shares is in `Family/ForcedHeirship.lean`.

    COVERS RD:1942:262 769-809
    COVERS L:1913:89 47-48
    LEFT OUT RD:1942:262 599: only the presumption about persons put forward, to which art. 779 refers, is used
    LEFT OUT L:1913:89 47-bis, 47-ter: the electronic deed and its signature; the presence of the witnesses stays as in art. 48
    LEFT OUT L:1913:89 58: only its no. 4 is used, for the deed received without the witnesses
-/

namespace ItalianLaw.Family.Gifts

open ItalianLaw.Core

/-! ## What is a gift -/

/-- Why something is given for nothing. -/
inductive Occasion where
  | liberality
  /-- Out of gratitude, for merits, or as a special reward. -/
  | reward
  /-- What is usually given on the occasion of services, or otherwise according to usage. -/
  | usage
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 769] «La donazione e' il contratto col quale, per spirito di liberalita', una parte
    arricchisce l'altra, disponendo a favore di questa di un suo diritto o assumendo verso la stessa
    un'obbligazione.»
    [RD:1942:262 art. 770] «E' donazione anche la liberalita' fatta per riconoscenza o in considerazione dei
    meriti del donatario o per speciale rimunerazione. Non costituisce donazione la liberalita' che si suole
    fare in occasione di servizi resi o comunque in conformita' agli usi.» -/
def isGift (enriches spiritOfLiberality : Bool) (o : Occasion) : Bool :=
  enriches && spiritOfLiberality && o != .usage

/-- Spouses may make gifts to each other. The printed article forbids it:
    [RD:1942:262 art. 781] «I coniugi non possono, durante il matrimonio, farsi l'uno all'altro alcuna
    liberalita', salve quelle conformi agli usi.» Its note says that the Constitutional Court (judgment
    91/1973) declared «l'illegittimita' costituzionale dell'articolo 781 del codice civile.» -/
def allowedBetween (_spouses : Bool) : Bool := true

/-! ## What can be given -/

inductive Goods where
  | present
  | future
  /-- Fruits not yet separated. -/
  | unseparatedFruits
  deriving DecidableEq, Repr

/-- Whether the gift stands as to one of the goods in it.
    [RD:1942:262 art. 771] «La donazione non puo' comprendere che i beni presenti del donante. Se comprende
    beni futuri, e' nulla rispetto a questi, salvo che si tratti di frutti non ancora separati.» -/
def Goods.stands : Goods → Bool
  | .present | .unseparatedFruits => true
  | .future => false

/-- What is left of a list of goods. -/
def validPart (l : List Goods) : List Goods := l.filter Goods.stands

/-- Future goods fall out of the gift and leave the others in it: the gift is untouched just when it has none. -/
theorem future_goods_fall_out (l : List Goods) :
    Goods.future ∉ validPart l ∧ (∀ g ∈ l, g ≠ .future → g ∈ validPart l) ∧
    (validPart l = l ↔ Goods.future ∉ l) := by
  refine ⟨by simp [validPart, Goods.stands], ?_, ?_⟩
  · intro g hg hn; cases g <;> simp_all [validPart, Goods.stands]
  · unfold validPart
    rw [List.filter_eq_self]
    constructor
    · intro h k; exact absurd (h _ k) (by decide)
    · intro h g hg; cases g <;> first | rfl | exact absurd hg h

/-- Whether things added later to a *universalita'* of things belong to the gift.
    [RD:1942:262 art. 771] «Qualora oggetto della donazione sia un'universalita' di cose e il donante ne conservi
    il godimento trattenendola presso di se', si considerano comprese nella donazione anche le cose che vi si
    aggiungono successivamente, salvo che dall'atto risulti una diversa volonta'.»
    `none`: the donor has not kept it, a case of which the article does not speak. -/
def laterAdditionsIncluded (keptByDonor deedSaysOtherwise : Bool) : Option Bool :=
  if keptByDonor then some (!deedSaysOtherwise) else none

/-- Whether periodic payments go on after the death of the donor.
    [RD:1942:262 art. 772] «La donazione che ha per oggetto prestazioni periodiche si estingue alla morte del
    donante, salvo che risulti dall'atto una diversa volonta'.» -/
def periodicSurvivesDonor (deedSaysSo : Bool) : Bool := deedSaysSo

/-- Fraction of each of `accepting` donees, when the gift was made jointly to `accepting + missing` persons and
    the deed names no other shares.
    [RD:1942:262 art. 773] «La donazione fatta congiuntamente a favore di piu' donatari s'intende fatta per parti
    uguali, salvo che dall'atto risulti una diversa volonta'. E' valida la clausola con cui il donante dispone
    che, se uno dei donatari non puo' o non vuole accettare, la sua parte si accresca agli altri.»
    Without the clause each has the part given to him; the article does not say what becomes of the missing one.
    Reading adopted: with it the missing part is spread equally, the parts being equal; the words are only «si
    accresca agli altri». -/
def shareOfEach (accepting missing : Nat) (accretionClause : Bool) : Rat :=
  if accretionClause then 1 / (accepting : Rat) else 1 / ((accepting + missing : Nat) : Rat)

/-- With the clause the whole is given as long as one donee accepts. -/
theorem accretion_gives_the_whole (a m : Nat) (h : 0 < a) : (a : Rat) * shareOfEach a m true = 1 := by
  have : (a : Rat) ≠ 0 := by
    intro k; have : a = 0 := by exact_mod_cast k
    omega
  simp only [shareOfEach, ite_true]; grind

/-- Where nobody is missing the clause changes nothing. -/
theorem clause_idle_if_all_accept (a : Nat) : shareOfEach a 0 true = shareOfEach a 0 false := by
  simp [shareOfEach]

/-! ## Who can give -/

inductive Donor where
  | fullCapacity
  /-- Also one emancipated and authorised to run a business. -/
  | minor
  /-- *Inabilitato*. -/
  | disabled
  /-- Any other person without full capacity to dispose of his goods. -/
  | otherwiseIncapable
  deriving DecidableEq, Repr

/-- Whether this person can make the gift. `inMarriageContract`: in his own marriage contract, with the
    assistance that artt. 165 and 166 ask for.
    [RD:1942:262 art. 774] «Non possono fare donazione coloro che non hanno la piena capacita' di disporre dei
    propri beni. E' tuttavia valida la donazione fatta dal minore e dall'inabilitato nel loro contratto di
    matrimonio a norma degli articoli 165 e 166. Le disposizioni precedenti si applicano anche al minore
    emancipato autorizzato all'esercizio di un'impresa commerciale.»
    The article does not name the consequence of a gift by one who cannot give. -/
def Donor.canGive (d : Donor) (inMarriageContract : Bool) : Bool :=
  match d with
  | .fullCapacity => true
  | .minor | .disabled => inMarriageContract
  | .otherwiseIncapable => false

/-- A gift made for an incapable person by the father or the guardian.
    [RD:1942:262 art. 777] «Il padre e il tutore non possono fare donazioni per la persona incapace da essi
    rappresentata. Sono consentite, con le forme abilitative richieste, le liberalita' in occasione di nozze a
    favore dei discendenti dell'interdetto o dell'inabilitato.» -/
def representativeCanGive (forWedding toDescendantOfInterdictedOrDisabled authorised : Bool) : Bool :=
  forWedding && toDescendantOfInterdictedOrDisabled && authorised

/-- Whether the gift of a person not interdicted, but incapable at the moment of giving, can be annulled.
    [RD:1942:262 art. 775] «La donazione fatta da persona che, sebbene non interdetta, si provi essere stata per
    qualsiasi causa, anche transitoria, incapace d'intendere o di volere al momento in cui la donazione e'
    stata fatta, puo' essere annullata su istanza del donante, dei suoi eredi o aventi causa. L'azione si
    prescrive in cinque anni dal giorno in cui la donazione e' stata fatta.» -/
def annulledForIncapacity (provedIncapable byDonorOrSuccessor : Bool) (givenOn claim : Date) : Bool :=
  provedIncapable && byDonorOrSuccessor && decide (claim ≤ civilExpiry givenOn (.years 5))

/-- Whether the gift of a person declared *inabilitato* can be annulled. `afterSuit`: made after the
    proceedings for the declaration were started on the day `suit`.
    [RD:1942:262 art. 776] «puo' essere annullata se fatta dopo che e' stato promosso il giudizio
    d'inabilitazione. Il curatore dell'inabilitato per prodigalita' puo' chiedere l'annullamento della
    donazione, anche se fatta nei sei mesi anteriori all'inizio del giudizio d'inabilitazione.»
    The six months are counted from the gift. -/
def annulledForDisability (givenOn suit : Date) (afterSuit prodigality askedByCurator : Bool) : Bool :=
  afterSuit || (prodigality && askedByCurator && decide (suit ≤ givenOn.addMonths 6))

/-- A donee and the guardianship that he or somebody near him had over the donor. -/
inductive Donee where
  | formerGuardian
  /-- Father, mother, descendant or spouse of the former guardian. -/
  | nearFormerGuardian
  /-- Another person, proved to have been put forward for the guardian. -/
  | putForward
  | other
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 779] «E' nulla la donazione a favore di chi e' stato tutore o protutore del donante, se
    fatta prima che sia stato approvato il conto o sia estinta l'azione per il rendimento del conto medesimo. Si
    applicano le disposizioni dell'art. 599.»
    [RD:1942:262 art. 599] «sono nulle anche se fatte sotto nome d'interposta persona. Sono reputate persone
    interposte il padre, la madre, i discendenti e il coniuge della persona incapace» -/
def voidForGuardianship (d : Donee) (accountApproved accountActionExtinguished : Bool) : Bool :=
  d != .other && !accountApproved && !accountActionExtinguished

/-! ## Leaving the choice to somebody else -/

/-- What the donor leaves to another person. -/
inductive LeftToAnother where
  | anyDonee
  /-- Among persons named by the donor or belonging to certain categories. -/
  | doneeWithinCircle
  /-- Among legal persons indicated by the donor. -/
  | legalPersonAmongIndicated
  | anyObject
  /-- Among things indicated by the donor. -/
  | objectAmongIndicated
  /-- Within limits of value set by the donor. -/
  | objectWithinValue
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 778] «E' nullo il mandato con cui si attribuisce ad altri la facolta' di designare la
    persona del donatario o di determinare l'oggetto della donazione. E' peraltro valida la donazione a favore
    di persona che un terzo scegliera' tra piu' persone designate dal donante o appartenenti a determinate
    categorie, o a favore di una persona giuridica tra quelle indicate dal donante stesso. E' del pari valida la
    donazione che ha per oggetto una cosa che un terzo determinera' tra piu' cose indicate dal donante o entro i
    limiti di valore dal donante stesso stabiliti.» -/
def LeftToAnother.stands : LeftToAnother → Bool
  | .anyDonee | .anyObject => false
  | _ => true

/-! ## Form -/

inductive Thing where
  | immovable
  | movable
  /-- An obligation taken on towards the donee, or another right. -/
  | obligationOrOther
  deriving DecidableEq, Repr

/-- The deed of a gift of one thing. If a deed contains several movables, each is judged for itself. -/
structure Deed where
  thing : Thing
  notarialDeed : Bool
  /-- Witnesses present before the notary. -/
  witnesses : Nat
  /-- The thing is specified with its value in the deed, or in a note signed by donor, donee and notary. -/
  listedWithValue : Bool
  handedOver : Bool
  modestValue : Finding
  deriving DecidableEq, Repr

/-- [L:1913:89 art. 47] «L'atto notarile non puo' essere ricevuto dal notaio se non in presenza delle parti e, nei
    casi previsti dall'articolo 48, di due testimoni.»
    [L:1913:89 art. 48] «Oltre che in altri casi previsti per legge, e' necessaria la presenza di due testimoni per
    gli atti di donazione» -/
def witnessesNeeded : Nat := 2

/-- [L:1913:89 art. 58] «L'atto notarile e' nullo, salvo cio' che e' disposto dall'art. 1316 del Codice civile», «se
    non furono osservate le disposizioni degli articoli 27, 47, 48»
    Reading adopted: a void notarial deed is no *atto pubblico* for art. 782. The other reading, that the gift
    itself is untouched by the nullity of the deed, would leave art. 48 without effect on the gift. What art. 1316 (of the code
    in force in 1913) saves is not modelled. -/
def Deed.isPublicDeed (d : Deed) : Bool := d.notarialDeed && decide (witnessesNeeded ≤ d.witnesses)

/-- Whether the form is enough. `none`: it depends on whether the value is modest, and nobody has assessed it.
    [RD:1942:262 art. 782] «La donazione deve essere fatta per atto pubblico, sotto pena di nullita'. Se ha per
    oggetto cose mobili, essa non e' valida che per quelle specificate con indicazione del loro valore nell'atto
    medesimo della donazione, ovvero in una nota a parte sottoscritta dal donante, dal donatario e dal notaio.»
    [RD:1942:262 art. 783] «La donazione di modico valore che ha per oggetto beni mobili e' valida anche se manca
    l'atto pubblico, purche' vi sia stata la tradizione. La modicita' deve essere valutata anche in rapporto alle
    condizioni economiche del donante.»
    What usage asks for is no gift (`isGift`) and needs no such form. -/
def Deed.formHolds (d : Deed) : Option Bool :=
  if d.isPublicDeed && (d.thing != .movable || d.listedWithValue) then some true
  else if d.thing == .movable && d.handedOver then d.modestValue.decide true false
  else some false

/-- An immovable or a promise: only the deed with two witnesses will do, whatever the value and even after delivery. -/
theorem immovable_needs_deed_and_witnesses (d : Deed) (h : d.thing ≠ .movable) :
    d.formHolds = some true ↔ d.notarialDeed = true ∧ 2 ≤ d.witnesses := by
  obtain ⟨t, n, w, l, o, m⟩ := d
  cases t <;> cases n <;> simp_all [Deed.formHolds, Deed.isPublicDeed, witnessesNeeded] <;> exact decide_eq_true_iff

/-- Without a deed a movable passes just when it was handed over and its value is modest. -/
theorem without_deed (d : Deed) (h : d.notarialDeed = false) :
    d.formHolds = some true ↔ d.thing = .movable ∧ d.handedOver = true ∧ d.modestValue = .established := by
  obtain ⟨t, n, w, l, o, m⟩ := d
  cases t <;> cases o <;> cases m <;> simp_all [Deed.formHolds, Deed.isPublicDeed, Finding.decide]

/-- One witness less, and the deed of a house is worth nothing. -/
theorem second_witness_decides :
    (Deed.mk .immovable true 2 false true .unassessed).formHolds = some true ∧
    (Deed.mk .immovable true 1 false true .unassessed).formHolds = some false := by decide

/-! ## Acceptance -/

inductive Acceptance where
  | missing
  | inTheDeed
  /-- By a later public deed, with the day on which it was notified to the donor. -/
  | laterPublicDeed (notified : Option Date)
  | withoutPublicDeed
  deriving DecidableEq, Repr

/-- Day from which the gift is perfect. `futureMarriage`: made in view of a certain future marriage.
    [RD:1942:262 art. 782] «L'accettazione puo' essere fatta nell'atto stesso o con atto pubblico posteriore. In
    questo caso la donazione non e' perfetta se non dal momento in cui l'atto di accettazione e' notificato al
    donante.»
    [RD:1942:262 art. 785] «si perfeziona senza bisogno che sia accettata, ma non produce effetto finche' non segua
    il matrimonio» -/
def perfectFrom (givenOn : Date) (futureMarriage : Bool) (a : Acceptance) : Option Date :=
  if futureMarriage then some givenOn
  else match a with
    | .inTheDeed => some givenOn
    | .laterPublicDeed notified => notified
    | .missing | .withoutPublicDeed => none

/-- [RD:1942:262 art. 782] «Prima che la donazione sia perfetta, tanto il donante quanto il donatario possono
    revocare la loro dichiarazione.» -/
def mayWithdraw (givenOn : Date) (futureMarriage : Bool) (a : Acceptance) (today : Date) : Bool :=
  match perfectFrom givenOn futureMarriage a with
  | none => true
  | some d => decide (today < d)

/-- The donor who has not been notified of the acceptance is free, however long ago it was given. -/
theorem free_until_notified (givenOn today : Date) :
    mayWithdraw givenOn false (.laterPublicDeed none) today = true ∧
    ∀ n, mayWithdraw givenOn false (.laterPublicDeed (some n)) today = decide (today < n) := ⟨rfl, fun _ => rfl⟩

/-! ## Unborn donees and marriage -/

/-- Whether somebody not yet born can be the donee.
    [RD:1942:262 art. 784] «La donazione puo' essere fatta anche a favore di chi e' soltanto concepito, ovvero a
    favore dei figli di una determinata persona vivente al tempo della donazione, benche' non ancora
    concepiti.» -/
def unbornCanReceive (conceived childOfCertainPersonAlive : Bool) : Bool :=
  conceived || childOfCertainPersonAlive

inductive Side where
  | donor | donee
  deriving DecidableEq, Repr

/-- Who has the fruits that ripen before the birth.
    [RD:1942:262 art. 784] «I frutti maturati prima della nascita sono riservati al donatario se la donazione e' fatta a
    favore di un nascituro gia' concepito. Se e' fatta a favore di un non concepito, i frutti sono riservati al
    donante sino al momento della nascita del donatario.» -/
def fruitsBeforeBirth (conceived : Bool) : Side := if conceived then .donee else .donor

/-- Who manages the goods given to the unborn, unless the donor provides otherwise (the donor's side includes his
    heirs). [RD:1942:262 art. 784] «Salvo diversa disposizione del donante, l'amministrazione dei beni donati spetta al
    donante o ai suoi eredi, i quali possono essere obbligati a prestare idonea garanzia.» -/
def managesForUnborn (donorProvided : Option Side) : Side := donorProvided.getD .donor

inductive MarriageStage where
  | notYet
  | married
  /-- Annulled; `putativeEffects`: with the effects of a putative marriage towards the children concerned. -/
  | annulled (putativeEffects : Bool)
  deriving DecidableEq, Repr

/-- Whether a gift in view of a marriage has effect. `toChildren`: in favour of children to be born of it.
    [RD:1942:262 art. 785] «non produce effetto finche' non segua il matrimonio. L'annullamento del matrimonio importa la
    nullita' della donazione.», «La donazione in favore di figli nascituri rimane efficace per i figli rispetto ai
    quali si verificano gli effetti del matrimonio putativo.» -/
def marriageGiftEffective (toChildren : Bool) : MarriageStage → Bool
  | .notYet => false
  | .married => true
  | .annulled putative => toChildren && putative

/-- What outlives the annulment: rights bought by third parties, and fruits of the spouse in good faith.
    [RD:1942:262 art. 785] «Restano tuttavia salvi i diritti acquistati dai terzi di buona fede tra il giorno del
    matrimonio e il passaggio in giudicato della sentenza che dichiara la nullita' del matrimonio.» -/
def thirdPartySafeAfterAnnulment (goodFaith : Bool) (wedding judgmentFinal acquired : Date) : Bool :=
  goodFaith && decide (wedding ≤ acquired) && decide (acquired ≤ judgmentFinal)

/-- [RD:1942:262 art. 785] «Il coniuge di buona fede non e' tenuto a restituire i frutti percepiti anteriormente alla
    domanda di annullamento del matrimonio.» -/
def spouseKeepsFruits (goodFaith : Bool) (received claim : Date) : Bool :=
  goodFaith && decide (received < claim)

/-! ## Motive and burden -/

/-- What a court has found about a motive of the donor. -/
structure Motive where
  appearsFromDeed : Bool
  /-- It alone determined the donor to give. -/
  soleReason : Finding
  deriving DecidableEq, Repr

/-- Whether an error of fact or law on the motive lets the gift be attacked, and whether an unlawful motive makes it
    void: the condition is the same.
    [RD:1942:262 art. 787] «La donazione puo' essere impugnata per errore sul motivo, sia esso di fatto o di diritto,
    quando il motivo risulta dall'atto ed e' il solo che ha determinato il donante a compiere la liberalita'.»
    [RD:1942:262 art. 788] «Il motivo illecito rende nulla la donazione quando risulta dall'atto ed e' il solo che ha
    determinato il donante alla liberalita'.» -/
def Motive.counts (m : Motive) : Option Bool :=
  if m.appearsFromDeed then m.soleReason.decide true false else some false

/-- An unlawful or impossible burden: whether it makes the gift void. In any case it counts as not written.
    [RD:1942:262 art. 794] «L'onere illecito o impossibile si considera non apposto; rende tuttavia nulla la donazione
    se ne ha costituito il solo motivo determinante.» -/
def unlawfulBurdenVoidsGift (soleReason : Finding) : Option Bool := soleReason.decide true false

/-- For the burden art. 794 does not ask that its weight appear from the deed. The two rules part just when the deed
    is silent and the reason was, or may have been, the only one. -/
theorem burden_and_motive_part (m : Motive) :
    m.counts ≠ unlawfulBurdenVoidsGift m.soleReason ↔ m.appearsFromDeed = false ∧ m.soleReason ≠ .denied := by
  obtain ⟨a, s⟩ := m; cases a <;> cases s <;> decide

/-- What the donee has to spend on a burden.
    [RD:1942:262 art. 793] «La donazione puo' essere gravata da un onere. Il donatario e' tenuto all'adempimento
    dell'onere entro i limiti del valore della cosa donata.» -/
def burdenDue (burden valueGiven : NatCents) : NatCents := min burden valueGiven

/-- A donee never loses by a burden, and beyond the value of the thing a heavier one adds nothing. -/
theorem burden_capped (b v : NatCents) : burdenDue b v ≤ v ∧ (v ≤ b → burdenDue b v = v) := by
  unfold burdenDue; exact ⟨Nat.min_le_right b v, Nat.min_eq_right⟩

/-- Whether the gift can be dissolved because the burden is not performed.
    [RD:1942:262 art. 793] «La risoluzione per inadempimento dell'onere, se preveduta nell'atto di donazione, puo' essere
    domandata dal donante o dai suoi eredi.»
    To ask for performance is open to more people: «Per l'adempimento dell'onere puo' agire, oltre il donante,
    qualsiasi interessato, anche durante la vita del donante stesso.» -/
def dissolvedForBurden (foreseenInDeed notPerformed byDonorOrHeirs : Bool) : Bool :=
  foreseenInDeed && notPerformed && byDonorOrHeirs

/-! ## Clauses that keep something for the donor -/

/-- Whether the right to dispose of some of the goods given, kept by the donor, can still be used.
    [RD:1942:262 art. 790] «Quando il donante si e' riservata la facolta' di disporre di qualche oggetto compreso nella
    donazione o di una determinata somma sui beni donati, e muore senza averne disposto, tale facolta' non puo'
    essere esercitata dagli eredi.» -/
def reservedPowerUsable (reserved byHeirs : Bool) : Bool := reserved && !byHeirs

/-- The case for which the deed lets the goods return. -/
inductive Return where
  | doneeDiesFirst
  | doneeAndDescendantsDieFirst
  /-- The deed speaks of the return without saying when. -/
  | generic
  deriving DecidableEq, Repr

/-- Whether the goods come back to the donor who survives. `forDonor`: the clause is for the donor's own benefit.
    [RD:1942:262 art. 791] «Il donante puo' stipulare la riversibilita' delle cose donate, sia per il caso di premorienza
    del solo donatario, sia per il caso di premorienza del donatario e dei suoi discendenti. Nel caso in cui la
    donazione e' fatta con generica indicazione della riversibilita', questa riguarda la premorienza, non solo del
    donatario, ma anche dei suoi discendenti. Non si fa luogo a riversibilita' che a beneficio del solo donante. Il
    patto a favore di altri si considera non apposto.» -/
def comesBack (r : Return) (forDonor doneeDead descendantsDead : Bool) : Bool :=
  forDonor && doneeDead && (r == .doneeDiesFirst || descendantsDead)

/-- A clause that says nothing more is the weaker one: while a descendant of the donee lives the goods stay. -/
theorem generic_return_waits_for_descendants (f d s : Bool) :
    comesBack .generic f d s = comesBack .doneeAndDescendantsDieFirst f d s ∧
    comesBack .generic f d false = false ∧ comesBack .doneeDiesFirst true true false = true := by
  cases f <;> cases d <;> cases s <;> decide

/-- Whether a mortgage on the goods outlives their return; all sales are undone.
    [RD:1942:262 art. 792] «Il patto di riversibilita' produce l'effetto di risolvere tutte le alienazioni dei beni donati e di
    farli ritornare al donante liberi da ogni peso o ipoteca, ad eccezione dell'ipoteca iscritta a garanzia della dote
    o di altre convenzioni matrimoniali, quando gli altri beni del coniuge donatario non sono sufficienti, e nel caso
    soltanto in cui la donazione e' stata fatta con lo stesso contratto matrimoniale da cui l'ipoteca risulta.»
    The donor may promise more: «E' valido il patto per cui la riversione non deve pregiudicare la quota di riserva
    spettante al coniuge superstite sul patrimonio del donatario, compresi in esso i beni donati.» -/
def mortgageOutlivesReturn (securesMarriageAgreement otherGoodsEnough giftInSameContract : Bool) : Bool :=
  securesMarriageAgreement && !otherGoodsEnough && giftInSameContract

/-- [RD:1942:262 art. 795] «Nelle donazioni non sono permesse le sostituzioni se non nei casi e nei limiti stabiliti per
    gli atti di ultima volonta'. La nullita' delle sostituzioni non importa nullita' della donazione.»
    The result: whether the substitution stands, and whether the gift does. -/
def substitution (allowedInWills : Bool) : Bool × Bool := (allowedInWills, true)

/-- Whether a reserved usufruct is permitted. The donor comes first; `after` are the turns after him, each with the
    persons who enjoy the goods together.
    [RD:1942:262 art. 796] «E' permesso al donante di riservare l'usufrutto dei beni donati a proprio vantaggio, e dopo di
    lui a vantaggio di un'altra persona o anche di piu' persone, ma non successivamente.» -/
def usufructPermitted (after : List (List Nat)) : Bool := decide (after.length ≤ 1)

/-- The number of persons is free, the number of turns is not. -/
theorem usufruct_turns (persons : List Nat) (a b : List Nat) (rest : List (List Nat)) :
    usufructPermitted [] = true ∧ usufructPermitted [persons] = true ∧
    usufructPermitted (a :: b :: rest) = false := by
  simp [usufructPermitted]

/-! ## Liability of the donor -/

/-- For not performing, or late. [RD:1942:262 art. 789] «Il donante, in caso d'inadempimento o di ritardo nell'eseguire la
    donazione, e' responsabile soltanto per dolo o per colpa grave.» -/
def liableForNonPerformance (f : Fault) : Bool := f.atLeastGross

inductive Cover where
  | full
  | upTo (amount : NatCents)
  deriving DecidableEq, Repr

/-- What the donor warrants if the donee loses the thing to a third person. `burdens` are those the donee bears,
    `services` those the donor received and rewarded with the gift.
    [RD:1942:262 art. 797] «Il donante e' tenuto a garanzia verso il donatario, per l'evizione che questi puo' soffrire delle
    cose donate, nei casi seguenti: 1) se ha espressamente promesso la garanzia; 2) se l'evizione dipende dal dolo o
    dal fatto personale di lui; 3) se si tratta di donazione che impone oneri al donatario, o di donazione
    rimuneratoria, nei quali casi la garanzia e' dovuta fino alla concorrenza dell'ammontare degli oneri o
    dell'entita' delle prestazioni ricevute dal donante.»
    `none`: a rewarding gift with a burden. The article joins the two amounts with «o» and does not say whether they add
    up. -/
def evictionCover (promised ownDeed : Bool) (burdens services : NatCents) : Option Cover :=
  if promised || ownDeed then some .full
  else if burdens = 0 ∨ services = 0 then some (.upTo (burdens + services)) else none

/-- Of a plain gift the donor warrants nothing unless he promised it or caused the loss. -/
theorem plain_gift_not_warranted : evictionCover false false 0 0 = some (.upTo 0) := rfl

/-- [RD:1942:262 art. 798] «Salvo patto speciale, la garanzia del donante non si estende ai vizi della cosa, a meno che il
    donante sia stato in dolo.» -/
def liableForDefects (specialPact intent : Bool) : Bool := specialPact || intent

/-! ## Confirmation of a void gift -/

/-- Whether an heir or successor of the donor has lost the right to rely on the nullity. All three are needed.
    [RD:1942:262 art. 799] «La nullita' della donazione, da qualunque causa dipenda, non puo' essere fatta valere dagli
    eredi o aventi causa dal donante che, conoscendo la causa della nullita', hanno, dopo la morte di lui, confermato
    la donazione o vi hanno dato volontaria esecuzione.» -/
def nullityLostToHeir (knewCause afterDeath confirmedOrPerformed : Bool) : Bool :=
  knewCause && afterDeath && confirmedOrPerformed

/-! ## Revocation -/

/-- What the donee has done. -/
inductive Conduct where
  /-- Nos. 1, 2 and 3 of art. 463: killing or trying to kill, facts treated like it, slander or false testimony. -/
  | unworthiness
  | graveInjury
  /-- Grave harm to the donor's property, by *dolo*. -/
  | graveHarmToProperty
  | maintenanceRefused
  | other
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 801] «La domanda di revocazione per ingratitudine non puo' essere proposta che quando il donatario ha
    commesso uno dei fatti previsti dai numeri 1, 2 e 3 dell'art. 463, ovvero si e' reso colpevole d'ingiuria grave
    verso il donante o ha dolosamente arrecato grave pregiudizio al patrimonio di lui o gli ha rifiutato
    indebitamente gli alimenti dovuti ai sensi degli articoli 433, 435 e 436.» -/
def Conduct.isIngratitude : Conduct → Bool
  | .other => false
  | _ => true

/-- Children on whose account the gift may be revoked. -/
inductive ChildCase where
  /-- A child or descendant was born, or turned out to exist. `hadAndKnew`: when giving, the donor had children or
      descendants and knew it. -/
  | bornOrFound (hadAndKnew : Bool)
  /-- A child was recognised. `provedKnown`: it is proved that the donor knew of the child when giving. -/
  | recognised (provedKnown : Bool)
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 803] «Le donazioni fatte da chi non aveva o ignorava di avere figli o discendenti al tempo della
    donazione, possono essere revocate per la sopravvenienza o l'esistenza di un figlio o discendente del donante.
    Possono inoltre essere revocate per il riconoscimento di un figlio, salvo che si provi che al tempo della donazione
    il donante aveva notizia dell'esistenza del figlio. La revocazione puo' essere domandata anche se il figlio del
    donante era gia' concepito al tempo della donazione.» -/
def ChildCase.isGround : ChildCase → Bool
  | .bornOrFound hadAndKnew => !hadAndKnew
  | .recognised provedKnown => !provedKnown

/-- [RD:1942:262 art. 800] «La donazione puo' essere revocata per ingratitudine o per sopravvenienza di figli.»
    `since` is the day from which the time to sue runs.
    [RD:1942:262 art. 802] «entro l'anno dal giorno in cui il donante e' venuto a conoscenza del fatto che consente la
    revocazione. Se il donatario si e' reso responsabile di omicidio volontario in persona del donante o gli ha
    dolosamente impedito di revocare la donazione, il termine per proporre l'azione e' di un anno dal giorno in cui
    gli eredi hanno avuto notizia della causa di revocazione.»
    [RD:1942:262 art. 804] «entro cinque anni dal giorno della nascita dell'ultimo figlio nato nel matrimonio o
    discendente […] ovvero della notizia dell'esistenza del figlio o discendente, ovvero dell'avvenuto riconoscimento
    del figlio nato fuori del matrimonio. Il donante non puo' proporre o proseguire l'azione dopo la morte del figlio o
    del discendente.» -/
inductive Ground where
  | ingratitude (c : Conduct) (since : Date)
  | children (c : ChildCase) (since : Date) (childDead : Bool)
  deriving DecidableEq, Repr

def Ground.lastDay : Ground → Date
  | .ingratitude _ since => plainExpiry since (.years 1)
  | .children _ since _ => plainExpiry since (.years 5)

def Ground.holds : Ground → Bool
  | .ingratitude c _ => c.isIngratitude
  | .children c _ dead => c.isGround && !dead

/-- The gift whose revocation is asked. -/
structure Given where
  occasion : Occasion
  forCertainMarriage : Bool
  /-- The deed says that the donor renounces revocation. -/
  waivedInAdvance : Bool
  deriving DecidableEq, Repr

/-- Whether the gift can be revoked by a claim filed on `claim`. The waiver is looked at by nobody:
    [RD:1942:262 art. 806] «Non e' valida la rinunzia preventiva alla revocazione della donazione per ingratitudine o per
    sopravvenienza di figli.»
    [RD:1942:262 art. 805] «Non possono revocarsi per causa d'ingratitudine, ne' per sopravvenienza di figli, le donazioni
    rimuneratorie e quelle fatte in riguardo di un determinato matrimonio.»
    [RD:1942:262 art. 809] «Le liberalita', anche se risultano da atti diversi da quelli previsti dall'art. 769, sono
    soggette alle stesse norme che regolano la revocazione delle donazioni per causa d'ingratitudine e per
    sopravvenienza di figli, nonche' a quelle sulla riduzione delle donazioni per integrare la quota dovuta ai
    legittimari. Questa disposizione non si applica alle liberalita' previste dal secondo comma dell'art. 770 e a quelle
    che a norma dell'art. 742 non sono soggette a collazione.»
    Liberalities of the second paragraph of art. 770 are therefore out too; those of art. 742 are not modelled. -/
def revocable (g : Given) (why : Ground) (claim : Date) : Bool :=
  g.occasion == .liberality && !g.forCertainMarriage && why.holds && decide (claim ≤ why.lastDay)

/-- A renunciation written into the deed never makes a difference. -/
theorem advance_waiver_is_idle (g : Given) (w : Bool) (why : Ground) (d : Date) :
    revocable { g with waivedInAdvance := w } why d = revocable g why d := rfl

/-- A rewarding gift is safe whatever the donee does and however soon the donor sues. -/
theorem reward_is_never_revoked (g : Given) (h : g.occasion = .reward) (why : Ground) (d : Date) :
    revocable g why d = false := by simp [revocable, h]

/-- An insult learnt of on 10 March 2025 must be sued upon by 10 March 2026; for a child born on the first day there
    is time until 10 March 2030, a Sunday: no provision moves this limit, which is not one of prescription. -/
theorem revocation_example :
    (Ground.ingratitude .graveInjury ⟨2025, 3, 10⟩).lastDay = ⟨2026, 3, 10⟩ ∧
    (Ground.children (.bornOrFound false) ⟨2025, 3, 10⟩ false).lastDay = ⟨2030, 3, 10⟩ := by decide +kernel

/-- What the donee gives back of the goods after revocation.
    [RD:1942:262 art. 807] «il donatario deve restituire i beni in natura, se essi esistono ancora, e i frutti relativi, a
    partire dal giorno della domanda. Se il donatario ha alienato i beni, deve restituirne il valore, avuto riguardo al
    tempo della domanda, e i frutti relativi, a partire dal giorno della domanda stessa.»
    `none`: the goods have perished without being sold, of which the article says nothing. -/
inductive GivenBack where
  | inKind
  | valueAtClaim
  deriving DecidableEq, Repr

def givenBack (sold stillExist : Bool) : Option GivenBack :=
  if sold then some .valueAtClaim else if stillExist then some .inKind else none

/-- Whether a third person keeps what he acquired from the donee. The day of the claim counts;
    whether the registration of the claim works against him is an input, `registrationPrevails`.
    [RD:1942:262 art. 808] «La revocazione per ingratitudine o per sopravvenienza di figli non pregiudica i terzi che hanno
    acquistato diritti anteriormente alla domanda, salvi gli effetti della trascrizione di questa. Il donatario, che
    prima della trascrizione della domanda di revocazione ha costituito sui beni donati diritti reali che ne
    diminuiscono il valore, deve indennizzare il donante della diminuzione di valore sofferta dai beni stessi.» -/
def thirdPartyKeeps (acquired claim : Date) (registrationPrevails : Bool) : Bool :=
  decide (acquired < claim) && !registrationPrevails

end ItalianLaw.Family.Gifts
