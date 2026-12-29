import ItalianLaw.Civil.Limitation

/-!
# Settlement of disputes and agreements about limitation

When a *transazione* stands, in what form, and on what grounds it can still be attacked; what the parties can agree
about limitation, before and after it is complete. Text: Civil Code, artt. 1965–1976 and 2934–2940. The periods and
their course are in `Civil/Limitation.lean`, with the pacts on time (`Limitation.pactValid`).

    COVERS RD:1942:262 1965-1976
    COVERS RD:1942:262 2934-2940
    LEFT OUT RD:1942:262 1350: only the settlements of no. 12 are used; the list of acts to which it refers is an input
-/

namespace ItalianLaw.Civil.Settlement

open ItalianLaw.Core

/-! ## The contract -/

/-- Whether an agreement is a settlement at all.
    [RD:1942:262 art. 1965] «La transazione e' il contratto col quale le parti, facendosi reciproche concessioni, pongono
    fine a una lite gia' incominciata o prevengono una lite che puo' sorgere tra loro. Con le reciproche concessioni si
    possono creare, modificare o estinguere anche rapporti diversi da quello che ha formato oggetto della pretesa e
    della contestazione delle parti.»
    An agreement in which only one side gives way is therefore not one; the article does not say that it is void. -/
def isSettlement (firstConcedes secondConcedes disputePendingOrPossible : Bool) : Bool :=
  firstConcedes && secondConcedes && disputePendingOrPossible

/-- [RD:1942:262 art. 1966] «Per transigere le parti devono avere la capacita' di disporre dei diritti che formano oggetto
    della lite.» What follows from a lack of capacity the article does not say. -/
def maySettle (firstCanDispose secondCanDispose : Bool) : Bool := firstCanDispose && secondCanDispose

/-- Whether the settlement is void for its object. `byLaw`: an express provision takes the rights out of the hands of the
    parties; `byNature`: a court has found that their nature does.
    [RD:1942:262 art. 1966] «La transazione e' nulla se tali diritti, per loro natura o per espressa disposizione di legge,
    sono sottratti alla disponibilita' delle parti.» -/
def voidForObject (byLaw : Bool) (byNature : Finding) : Option Bool :=
  if byLaw then some true else byNature.decide true false

/-- An express provision settles the matter; without one everything hangs on the nature of the right. -/
theorem object_undecided_iff (l : Bool) (n : Finding) :
    voidForObject l n = none ↔ l = false ∧ n = .unassessed := by
  cases l <;> cases n <;> decide

/-! ## Form and approval -/

inductive Writing where
  /-- Without it the settlement is void. -/
  | forValidity
  /-- Without it the settlement cannot be proved. -/
  | forProof
  deriving DecidableEq, Repr

/-- What the writing is needed for. `aboutListedRelations`: the dispute concerns the relations of art. 1350, nos. 1 to 11,
    such as the property of immovables.
    [RD:1942:262 art. 1967] «La transazione deve essere provata per iscritto, fermo il disposto del n. 12 dell'art. 1350.»
    [RD:1942:262 art. 1350] «Devono farsi per atto pubblico o per scrittura privata, sotto pena di nullita'», «le
    transazioni che hanno per oggetto controversie relative ai rapporti giuridici menzionati nei numeri precedenti» -/
def writingNeeded (aboutListedRelations : Bool) : Writing :=
  if aboutListedRelations then .forValidity else .forProof

/-- Whether an oral settlement is void. -/
def oralIsVoid (aboutListedRelations : Bool) : Bool := writingNeeded aboutListedRelations == .forValidity

theorem oral_void_iff_listed (l : Bool) : oralIsVoid l = true ↔ l = true := by cases l <;> decide

/-- Whether a settlement in civil proceedings about a forged document has any effect.
    [RD:1942:262 art. 1968] «La transazione nei giudizi civili di falso non produce alcun effetto, se non e' stata omologata
    dal tribunale, sentito il pubblico ministero.» -/
def forgerySettlementEffective (approvedByCourt prosecutorHeard : Bool) : Bool := approvedByCourt && prosecutorHeard

/-! ## Attacks on a settlement -/

/-- What a party says against the settlement. -/
inductive Attack where
  /-- An error of law; `onDisputedQuestion`: on a question that was in dispute between the parties. -/
  | errorOfLaw (onDisputedQuestion : Bool)
  | lesion
  /-- The claim of the other party was reckless; `otherKnew`: he was aware of it. -/
  | recklessClaim (otherKnew : Bool)
  /-- It concerns an unlawful contract; `nullityDiscussed`: the parties dealt with its nullity. -/
  | unlawfulContract (nullityDiscussed : Bool)
  /-- It concerns a title void for another reason; `attackerDidNotKnow`: he was unaware of the cause. -/
  | voidTitle (attackerDidNotKnow : Bool)
  /-- It rests wholly or partly on documents later recognised as false. -/
  | falseDocuments
  /-- A final judgment had already decided the dispute; `someoneUnaware`: one party or both did not know. -/
  | alreadyJudged (someoneUnaware : Bool)
  /-- Documents found after a settlement of all affairs; `hiddenByOther`: the other party had concealed them. -/
  | documentsGeneral (hiddenByOther : Bool)
  /-- Documents found after a settlement of one affair; they prove that a party had no right at all. -/
  | documentsSingle (proveNoRight : Bool)
  deriving DecidableEq, Repr

inductive Result where
  | void
  /-- It can be annulled or attacked. -/
  | open_
  /-- The law shuts out this attack. -/
  | shut
  deriving DecidableEq, Repr

/-- What the attack achieves; `none`: these articles do not speak of the case, and the general rules on contracts decide.
    [RD:1942:262 art. 1969] «La transazione non puo' essere annullata per errore di diritto relativo alle questioni che sono
    state oggetto di controversia tra le parti.»
    [RD:1942:262 art. 1970] «La transazione non puo' essere impugnata per causa di lesione.»
    [RD:1942:262 art. 1971] «Se una delle parti era consapevole della temerarieta' della sua pretesa, l'altra puo' chiedere
    l'annullamento della transazione.»
    [RD:1942:262 art. 1972] «E' nulla la transazione relativa a un contratto illecito, ancorche' le parti abbiano trattato della
    nullita' di questo. Negli altri casi in cui la transazione e' stata fatta relativamente a un titolo nullo,
    l'annullamento di essa puo' chiedersi solo dalla parte che ignorava la causa di nullita' del titolo.»
    [RD:1942:262 art. 1973] «E' annullabile la transazione fatta, in tutto o in parte, sulla base di documenti che in seguito
    sono stati riconosciuti falsi.»
    [RD:1942:262 art. 1974] «E' pure annullabile la transazione fatta su lite gia' decisa con sentenza passata in giudicato,
    della quale le parti o una di esse non avevano notizia.»
    [RD:1942:262 art. 1975] «La transazione che le parti hanno conclusa generalmente sopra tutti gli affari che potessero
    esservi tra loro non puo' impugnarsi per il fatto che posteriormente una di esse venga a conoscenza di documenti che le
    erano ignoti al tempo della transazione, salvo che questi siano stati occultati dall'altra parte. La transazione e'
    annullabile, quando non riguarda che un affare determinato e con documenti posteriormente scoperti si prova che una
    delle parti non aveva alcun diritto.» -/
def Attack.result : Attack → Option Result
  | .errorOfLaw onDisputed => if onDisputed then some .shut else none
  | .lesion => some .shut
  | .recklessClaim otherKnew => if otherKnew then some .open_ else none
  | .unlawfulContract _ => some .void
  | .voidTitle didNotKnow => some (if didNotKnow then .open_ else .shut)
  | .falseDocuments => some .open_
  | .alreadyJudged unaware => if unaware then some .open_ else none
  | .documentsGeneral hidden => some (if hidden then .open_ else .shut)
  | .documentsSingle noRight => if noRight then some .open_ else none

/-- Only the unlawful contract makes the settlement void, and there talking about the nullity does not help. -/
theorem void_iff_unlawful (a : Attack) : a.result = some .void ↔ ∃ d, a = .unlawfulContract d := by
  cases a with
  | unlawfulContract d => simp [Attack.result]
  | lesion => simp [Attack.result]
  | falseDocuments => simp [Attack.result]
  | _ b => cases b <;> simp [Attack.result]

/-- A document that proves the other side had no right undoes a settlement of one affair; if the parties settled all their
    affairs, the same discovery is of no use unless the other side had hidden the document. -/
theorem general_settlement_is_firmer (hidden : Bool) :
    (Attack.documentsSingle true).result = some .open_ ∧
    ((Attack.documentsGeneral hidden).result = some .open_ ↔ hidden = true) := by
  cases hidden <;> decide

/-- Whether the settlement can be dissolved because it is not performed.
    [RD:1942:262 art. 1976] «La risoluzione della transazione per inadempimento non puo' essere richiesta se il rapporto
    preesistente e' stato estinto per novazione, salvo che il diritto alla risoluzione sia stato espressamente
    stipulato.» That the breach itself is grave enough is a matter of the general rules. -/
def dissolutionOpen (oldRelationNovated expresslyAgreed : Bool) : Bool := !oldRelationNovated || expresslyAgreed

theorem dissolution_shut_iff (n e : Bool) : dissolutionOpen n e = false ↔ n = true ∧ e = false := by
  cases n <;> cases e <;> decide

/-! ## Agreements about limitation -/

/-- Whether a right can be lost by limitation. `exemptByLaw`: the law names it among those that are not.
    [RD:1942:262 art. 2934] «Ogni diritto si estingue per prescrizione, quando il titolare non lo esercita per il tempo
    determinato dalla legge. Non sono soggetti alla prescrizione i diritti indisponibili e gli altri diritti indicati
    dalla legge.» -/
def subjectToLimitation (disposable exemptByLaw : Bool) : Bool := disposable && !exemptByLaw

/-- Last day of the period of a right that could first be exercised on `exercisable`, without suspension or interruption.
    [RD:1942:262 art. 2935] «La prescrizione comincia a decorrere dal giorno in cui il diritto puo' essere fatto valere.» -/
def lastDay (r : Limitation.Right) (exercisable : Date) : Date := r.expiry exercisable

/-- What the parties write about limitation. -/
inductive Clause where
  /-- A longer or shorter period, another starting day, or any other change of the legal rules. -/
  | changesRules
  /-- The debtor gives up the benefit; `complete`: the time had already run out. -/
  | waiver (complete : Bool)
  deriving DecidableEq, Repr

/-- `canDispose`: the person who waives can validly dispose of the right.
    [RD:1942:262 art. 2936] «E' nullo ogni patto diretto a modificare la disciplina legale della prescrizione.»
    [RD:1942:262 art. 2937] «Non puo' rinunziare alla prescrizione chi non puo' disporre validamente del diritto. Si puo'
    rinunziare alla prescrizione solo quando questa e' compiuta. La rinunzia puo' risultare da un fatto incompatibile con la
    volonta' di valersi della prescrizione.» -/
def Clause.stands (canDispose : Bool) : Clause → Bool
  | .changesRules => false
  | .waiver complete => canDispose && complete

/-- In the contract that creates a debt nothing about limitation can stand, since the time has not even begun. -/
theorem nothing_stands_in_advance (c : Clause) (d : Bool) (h : c ≠ .waiver true) : c.stands d = false := by
  cases c with
  | changesRules => rfl
  | waiver b => cases b <;> simp_all [Clause.stands]

/-- The same answer as `Limitation.pactValid` gives for a pact that changes the rules. -/
theorem agrees_with_limitation (d : Bool) (f : Finding) :
    Limitation.pactValid .limitation d f = some (Clause.changesRules.stands d) := rfl

/-- Who relies on limitation that has run out. -/
inductive Pleader where
  | debtor
  /-- A creditor of the debtor, or anybody else with an interest. -/
  | interested
  /-- The court of its own motion. -/
  | court
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2938] «Il giudice non puo' rilevare d'ufficio la prescrizione non opposta.»
    [RD:1942:262 art. 2939] «La prescrizione puo' essere opposta dai creditori e da chiunque vi ha interesse, qualora la parte non
    la faccia valere. Puo' essere opposta anche se la parte vi ha rinunziato.» `waived`: by a waiver that stands. -/
def Pleader.mayPlead (p : Pleader) (waived : Bool) : Bool :=
  match p with
  | .debtor => !waived
  | .interested => true
  | .court => false

/-- A waiver binds only the one who made it. -/
theorem waiver_binds_only_the_debtor (p : Pleader) :
    p.mayPlead true ≠ p.mayPlead false ↔ p = .debtor := by cases p <;> decide

/-- Whether what was paid on a debt barred by limitation can be claimed back; `none`: the payment was not spontaneous, of
    which the article does not speak.
    [RD:1942:262 art. 2940] «Non e' ammessa la ripetizione di cio' che e' stato spontaneamente pagato in adempimento di un debito
    prescritto.» -/
def recoverable (spontaneous : Bool) : Option Bool := if spontaneous then some false else none

end ItalianLaw.Civil.Settlement
