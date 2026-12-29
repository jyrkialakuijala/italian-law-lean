import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Breach, damages, termination, hardship, lesion

Text: Civil Code, artt. 763, 1218–1229, 1448–1450, 1453–1469.

    LEFT OUT RD:1942:262 1220, 1222: a timely informal offer excludes default; the rules on default do not apply to duties not to do
    LEFT OUT RD:1942:262 1224: interest on sums of money, in Civil/Interest.lean
    LEFT OUT RD:1942:262 1226: a loss that cannot be proved in its amount is assessed by the court in equity
    LEFT OUT RD:1942:262 1458, 1459, 1466: effects of termination, contracts with more than two parties
    LEFT OUT RD:1942:262 1461, 1462: suspension when the other party's assets are in danger; clauses against pleas
    LEFT OUT RD:1942:262 1464: performance impossible only in part
-/

namespace ItalianLaw.Civil.Breach

open ItalianLaw.Core

/-! ## Liability and default -/

/-- [RD:1942:262 art. 1218] «Il debitore che non esegue esattamente la prestazione dovuta e' tenuto al
    risarcimento del danno, se non prova che l'inadempimento o il ritardo e' stato determinato da
    impossibilita' della prestazione derivante da causa a lui non imputabile.» The debtor bears the risk
    that the cause stays unknown: only an established excuse frees him. -/
def liable (performedExactly : Bool) (excuse : Finding) : Bool :=
  !performedExactly && !excuse.isEstablished

/-- [RD:1942:262 art. 1221] «Il debitore che e' in mora non e' liberato per la sopravvenuta impossibilita'
    della prestazione derivante da causa a lui non imputabile, se non prova che l'oggetto della
    prestazione sarebbe ugualmente perito presso il creditore.»
    Not modelled: a thing taken unlawfully (second paragraph), whose loss never frees who took it. -/
def liableWhenInDefault (performedExactly : Bool) (excuse perishedAnyway : Finding) : Bool :=
  !performedExactly && !(excuse.isEstablished && perishedAnyway.isEstablished)

/-- An unknown cause weighs on the debtor, and default never makes his position better. -/
theorem burden_on_debtor (p : Bool) (e a : Finding) :
    liable false .unassessed = true ∧ (liable p e = true → liableWhenInDefault p e a = true) := by
  cases p <;> cases e <;> cases a <;> decide

/-- [RD:1942:262 art. 1219] «Non e' necessaria la costituzione in mora: 1) quando il debito deriva da fatto
    illecito; 2) quando il debitore ha dichiarato per iscritto di non volere eseguire l'obbligazione; 3)
    quando e' scaduto il termine, se la prestazione deve essere eseguita al domicilio del creditore.»
    The heirs have a rule of their own: [RD:1942:262 art. 1219] «Se il termine scade dopo la morte del debitore, gli
    eredi non sono costituiti in mora che mediante intimazione o richiesta fatta per iscritto, e decorsi otto
    giorni dall'intimazione o dalla richiesta.» -/
structure DefaultFacts where
  /-- For heirs, if the term expired after the death: only once the eight days have passed. -/
  writtenRequest : Bool
  fromTort : Bool
  writtenRefusal : Bool
  /-- During the life of the debtor. -/
  termExpired : Bool
  dueAtCreditorsDomicile : Bool
  deriving DecidableEq, Repr

def DefaultFacts.inDefault (f : DefaultFacts) : Bool :=
  f.writtenRequest || f.fromTort || f.writtenRefusal || (f.termExpired && f.dueAtCreditorsDomicile)

/-! ## Damages -/

/-- One item of loss (*perdita subita* or *mancato guadagno*). -/
structure Loss where
  amount : NatCents
  /-- Immediate and direct consequence. -/
  direct : Bool
  /-- Foreseeable when the obligation arose. -/
  foreseeable : Bool
  /-- The creditor could have avoided it with ordinary diligence. -/
  avoidable : Bool
  deriving DecidableEq, Repr

/-- Sum of the items that satisfy a test. -/
def total (test : Loss → Bool) (ls : List Loss) : NatCents := ((ls.filter test).map (·.amount)).sum

/-- [RD:1942:262 art. 1223] «cosi' la perdita subita dal creditore come il mancato guadagno, in quanto ne
    siano conseguenza immediata e diretta»
    [RD:1942:262 art. 1227] «Il risarcimento non e' dovuto per i danni che il creditore avrebbe potuto
    evitare usando l'ordinaria diligenza.» -/
def Loss.compensable (l : Loss) : Bool := l.direct && !l.avoidable

/-- [RD:1942:262 art. 1225] «Se l'inadempimento o il ritardo non dipende da dolo del debitore, il
    risarcimento e' limitato al danno che poteva prevedersi nel tempo in cui e' sorta l'obbligazione.» -/
def contractDamages (fault : Fault) (ls : List Loss) : NatCents :=
  total (fun l => l.compensable && (l.foreseeable || fault == .intent)) ls

/-- A wider test never gives a smaller sum. -/
theorem total_mono (p q : Loss → Bool) (h : ∀ l, p l = true → q l = true) (ls : List Loss) :
    total p ls ≤ total q ls := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons l ls ih =>
      unfold total at *
      by_cases a : p l = true
      · simp only [List.filter_cons, a, h l a, ite_true, List.map_cons, List.sum_cons]
        exact Nat.add_le_add_left ih _
      · simp only [List.filter_cons, a, Bool.false_eq_true, ite_false]
        split
        · simp only [List.map_cons, List.sum_cons]; exact Nat.le_trans ih (Nat.le_add_left _ _)
        · exact ih

/-- Intent only adds, and gross fault does not count as intent here, though it does in art. 1229. -/
theorem intent_removes_foreseeability_limit (f : Fault) (ls : List Loss) :
    contractDamages f ls ≤ contractDamages .intent ls ∧
    contractDamages .intent ls = total Loss.compensable ls ∧
    contractDamages .gross ls = contractDamages .slight ls := by
  refine ⟨?_, ?_, rfl⟩
  · apply total_mono
    intro l h
    simp at h ⊢
    exact h.1
  · simp [contractDamages]

/-- [RD:1942:262 art. 1227] «Se il fatto colposo del creditore ha concorso a cagionare il danno, il
    risarcimento e' diminuito secondo la gravita' della colpa e l'entita' delle conseguenze che ne sono
    derivate.» The court's assessment enters as weights, `creditor` and `debtor`; without any weight there
    is no reduction. Rounded down. -/
def reducedForFault (damage : NatCents) (debtor creditor : Nat) : NatCents :=
  if creditor = 0 then damage else damage * debtor / (debtor + creditor)

theorem reducedForFault_le (damage : NatCents) (d c : Nat) : reducedForFault damage d c ≤ damage := by
  unfold reducedForFault
  split
  · exact Nat.le_refl _
  · apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (d + c)]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right d c)

/-! ## Clauses that exclude liability -/

/-- Whose conduct caused the breach. -/
inductive Actor where
  | debtor | auxiliary
  deriving DecidableEq, Repr

/-- Whether a clause agreed in advance that excludes or limits liability is void.
    [RD:1942:262 art. 1229] «E' nullo qualsiasi patto che esclude o limita preventivamente la
    responsabilita' del debitore per dolo o per colpa grave. E' nullo altresi' qualsiasi patto preventivo
    di esonero o di limitazione di responsabilita' per i casi in cui il fatto del debitore o dei suoi
    ausiliari costituisca violazione di obblighi derivanti da norme di ordine pubblico.»
    [RD:1942:262 art. 1228] «Salva diversa volonta' delle parti, il debitore che nell'adempimento
    dell'obbligazione si vale dell'opera di terzi, risponde anche dei fatti dolosi o colposi di costoro.»

    Reading adopted: the first paragraph covers the fault of the debtor himself, since only the second one
    names his auxiliaries, and art. 1228 lets the parties agree otherwise about their acts. The liability
    of the debtor, of which it speaks, could also be read to include what he answers for under art. 1228.
    Hotel keepers and the businesses assimilated to them (artt. 1783-1786) have a stricter rule of their own: see
    `hotelClauseVoid` in `Civil/Deposit.lean`. -/
def exclusionVoid (who : Actor) (fault : Fault) (breaksPublicPolicyRule : Bool) : Bool :=
  breaksPublicPolicyRule || (who == .debtor && fault.atLeastGross)

/-- FINDING: on the reading of `exclusionVoid` a debtor cannot exclude his liability for his own gross fault, but can for the
    intentional acts of those he sends to perform in his place, unless a rule of public policy is broken.
    Delegating the performance makes the clause valid. -/
theorem delegation_validates_exclusion :
    exclusionVoid .debtor .gross false = true ∧ exclusionVoid .auxiliary .intent false = false ∧
    ∀ w f, exclusionVoid w f true = true := by
  refine ⟨by decide, by decide, fun _ _ => by simp [exclusionVoid]⟩

/-! ## Termination for breach -/

inductive Claim where
  | performance | termination
  deriving DecidableEq, Repr

/-- Whether a sequence of claims by the party not in breach is admissible; the flag says that termination
    has been claimed. Damages can be claimed with either: [RD:1942:262 art. 1453] «salvo, in ogni caso, il
    risarcimento del danno»
    [RD:1942:262 art. 1453] «La risoluzione puo' essere domandata anche quando il
    giudizio e' stato promosso per ottenere l'adempimento; ma non puo' piu' chiedersi l'adempimento quando
    e' stata domandata la risoluzione.»
    Not modelled: from the day of the claim for termination the party in breach can no longer perform. -/
def admissible : Bool → List Claim → Bool
  | _, [] => true
  | terminationClaimed, .performance :: cs => !terminationClaimed && admissible terminationClaimed cs
  | _, .termination :: cs => admissible true cs

private theorem no_performance_once_claimed (cs : List Claim) (h : admissible true cs = true) :
    Claim.performance ∉ cs := by
  induction cs with
  | nil => simp
  | cons c cs ih => cases c <;> simp_all [admissible]

/-- The choice can be changed once and in one direction only: after a claim for termination no claim for
    performance follows, in however long a suit. -/
theorem termination_is_a_one_way_door (before after : List Claim) (s : Bool)
    (h : admissible s (before ++ .termination :: after) = true) : Claim.performance ∉ after := by
  induction before generalizing s with
  | nil => exact no_performance_once_claimed after h
  | cons c cs ih =>
      cases c <;> simp only [List.cons_append, admissible, Bool.and_eq_true] at h
      · exact ih s h.2
      · exact ih true h

/-- [RD:1942:262 art. 1455] «Il contratto non si puo' risolvere se l'inadempimento di una delle parti ha
    scarsa importanza, avuto riguardo all'interesse dell'altra.» `slight` is the finding that the breach
    is of little importance. -/
def judicialTermination (slight : Finding) : Option Bool := slight.decide false true

/-- *Diffida ad adempiere.* [RD:1942:262 art. 1454] «Alla parte inadempiente l'altra puo' intimare per iscritto di
    adempiere in un congruo termine, con dichiarazione che, decorso inutilmente detto termine, il contratto
    s'intendera' senz'altro risoluto. Il termine non puo' essere inferiore a quindici giorni,
    salvo diversa pattuizione delle parti o salvo che, per la natura del contratto o secondo gli usi,
    risulti congruo un termine minore. Decorso il termine senza che il contratto sia stato adempiuto,
    questo e' risoluto di diritto.»
    Reading adopted: the breach must not be slight here either (art. 1455 makes no exception), and the term, being
    one for performance, is moved past a holiday (art. 1187, which saves other usages and agreements). -/
structure Notice where
  given : Date
  days : Nat
  inWriting : Bool
  /-- It says that the contract will otherwise be held terminated. -/
  warns : Bool
  shorterTermAllowed : Bool
  /-- The term is *congruo*. Fifteen days are only the least: a longer term can still be too short. -/
  adequate : Finding
  deriving DecidableEq, Repr

def Notice.effective (n : Notice) : Bool :=
  n.inWriting && n.warns && (decide (15 ≤ n.days) || n.shorterTermAllowed)

/-- Whether the notice has terminated the contract by the end of day `on`. -/
def Notice.terminates (n : Notice) (performed : Option Date) (slight : Finding) (on : Date) :
    Option Bool :=
  let last := civilExpiry n.given (.days n.days)
  if n.effective && decide (last ≤ on) && !(performed.any fun p => decide (p ≤ last)) then
    if n.adequate == .denied || slight == .established then some false
    else if n.adequate == .established && slight == .denied then some true
    else none
  else some false

/-- A term of less than fifteen days, without agreement, nature of the contract or usage to justify it,
    terminates nothing, however long one waits. -/
theorem short_notice_never_terminates (n : Notice) (p : Option Date) (s : Finding) (on : Date)
    (hd : n.days < 15) (hs : n.shorterTermAllowed = false) : n.terminates p s on = some false := by
  have : ¬ 15 ≤ n.days := by omega
  simp [Notice.terminates, Notice.effective, this, hs]

/-- [RD:1942:262 art. 1456] «In questo caso, la risoluzione si verifica di diritto quando la parte
    interessata dichiara all'altra che intende valersi della clausola risolutiva.» -/
def expressClauseTerminates (clauseBroken declared : Bool) : Bool := clauseBroken && declared

/-- Whether the contract is terminated once the three days have passed.
    [RD:1942:262 art. 1457] «questa, salvo patto o uso contrario, se vuole esigerne l'esecuzione nonostante la
    scadenza del termine, deve darne notizia all'altra parte entro tre giorni. In mancanza, il contratto s'intende
    risoluto di diritto»
    Contrary agreement or usage is not modelled. `insisted` is the day on which the creditor gave notice
    that he still wants the performance. The three days are counted by the calendar: no article moves the end of
    a term for a notice past a holiday (`Core.plainExpiry`). -/
def essentialTermTerminates (term : Date) (performedInTime : Bool) (insisted : Option Date) : Bool :=
  !performedInTime && !(insisted.any fun d => decide (d ≤ plainExpiry term (.days 3)))

/-- The same silence has opposite effects: with an express clause the contract goes on, with an essential
    term it is over. -/
theorem silence_cuts_both_ways (term : Date) :
    expressClauseTerminates true false = false ∧ essentialTermTerminates term false none = true := by
  simp [expressClauseTerminates, essentialTermTerminates]

/-- [RD:1942:262 art. 1460] «ciascuno dei contraenti puo' rifiutarsi di adempiere la sua obbligazione, se
    l'altro non adempie o non offre di adempiere contemporaneamente la propria, salvo che termini diversi
    per l'adempimento siano stati stabiliti dalle parti o risultino dalla natura del contratto», «non puo'
    rifiutarsi l'esecuzione se, avuto riguardo alle circostanze, il rifiuto e' contrario alla buona fede» -/
def mayWithhold (otherPerformedOrOffers differentTerms againstGoodFaith : Bool) : Bool :=
  !otherPerformedOrOffers && !differentTerms && !againstGoodFaith

/-- The plea is mutual: while neither offers, both may lawfully stand still, and an offer by either one
    takes the plea from the other. -/
theorem withholding_is_mutual (aOffers bOffers : Bool) :
    (mayWithhold bOffers false false = true ∧ mayWithhold aOffers false false = true) ↔
      (aOffers = false ∧ bOffers = false) := by
  cases aOffers <;> cases bOffers <;> decide

/-! ## Impossibility and risk of the price -/

/-- What the contract does, for the question who bears a loss that is nobody's fault. -/
inductive Exchange where
  /-- Each party has to perform something. -/
  | performances
  /-- Property in a specific thing or another real right passes by the contract, at once or at the end of a term;
      the thing perished without fault of the alienor. -/
  | specificThing
  /-- A thing defined by kind; `identified`: delivered or set apart. -/
  | genericThing (identified : Bool)
  /-- The transfer was under a suspensive condition that had not come true. -/
  | conditional
  deriving DecidableEq, Repr

/-- Whether the price is still owed when the performance has become impossible without fault.
    [RD:1942:262 art. 1463] «la parte liberata per la sopravvenuta impossibilita' della prestazione dovuta
    non puo' chiedere la controprestazione»
    [RD:1942:262 art. 1465] «non libera l'acquirente dall'obbligo di eseguire la controprestazione,
    ancorche' la cosa non gli sia stata consegnata», «se l'alienante ha fatto la consegna o se la cosa e'
    stata individuata», «se il trasferimento era sottoposto a condizione sospensiva e l'impossibilita' e'
    sopravvenuta prima che si verifichi la condizione» -/
def Exchange.priceStillOwed : Exchange → Bool
  | .performances => false
  | .specificThing => true
  | .genericThing identified => identified
  | .conditional => false

/-! ## Supervening hardship -/

structure Hardship where
  /-- Continuous, periodic or deferred performance. -/
  spreadInTime : Bool
  excessive : Finding
  extraordinaryAndUnforeseeable : Finding
  /-- Within the normal risk of the contract. -/
  normalRisk : Finding
  /-- Aleatory by nature or by the will of the parties (art. 1469). -/
  aleatory : Bool
  deriving DecidableEq, Repr

/-- All of them established, or one denied; otherwise open. -/
def conjunction : List Finding → Option Bool
  | [] => some true
  | f :: fs =>
    match f, conjunction fs with
    | .denied, _ => some false
    | _, some false => some false
    | .established, r => r
    | .unassessed, _ => none

/-- [RD:1942:262 art. 1467] «se la prestazione di una delle parti e' divenuta eccessivamente onerosa per il
    verificarsi di avvenimenti straordinari e imprevedibili, la parte che deve tale prestazione puo'
    domandare la risoluzione del contratto», «La risoluzione non puo' essere domandata se la sopravvenuta
    onerosita' rientra nell'alea normale del contratto.»
    [RD:1942:262 art. 1469] «Le norme degli articoli precedenti non si applicano ai contratti aleatori» -/
def Hardship.grounds (h : Hardship) : Option Bool :=
  if h.spreadInTime && !h.aleatory then
    (conjunction [h.excessive, h.extraordinaryAndUnforeseeable]).bind fun ok =>
      if ok then h.normalRisk.decide false true else some false
  else some false

/-- Who may ask for what. [RD:1942:262 art. 1467] «La parte contro la quale e' domandata la risoluzione puo'
    evitarla offrendo di modificare equamente le condizioni del contratto.»
    [RD:1942:262 art. 1468] «se si tratta di un contratto nel quale una sola delle parti ha assunto
    obbligazioni, questa puo' chiedere una riduzione della sua prestazione ovvero una modificazione nelle
    modalita' di esecuzione» -/
inductive Remedy where
  | termination | adaptation
  deriving DecidableEq, Repr

def burdenedMayAsk (bothPartiesBound : Bool) : Remedy → Bool
  | .termination => bothPartiesBound
  | .adaptation => !bothPartiesBound

/-- FINDING: under artt. 1467 and 1468 the party struck by hardship can ask for exactly one remedy, and it is the opposite one in
    the two kinds of contract. In an exchange he can only ask to end the contract; to keep it on fair
    terms he depends on an offer of the other party, who may prefer to let it end. -/
theorem hardship_remedies_are_disjoint (both : Bool) :
    ∃ r, burdenedMayAsk both r = true ∧ ∀ r', burdenedMayAsk both r' = true → r' = r := by
  cases both
  · exact ⟨.adaptation, by decide, by intro r'; cases r' <;> decide⟩
  · exact ⟨.termination, by decide, by intro r'; cases r' <;> decide⟩

/-! ## Lesion beyond half -/

/-- Value of what the injured party gave or promised, and of what he got for it. -/
structure Values where
  given : NatCents
  received : NatCents
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1448] «L'azione non e' ammissibile se la lesione non eccede la meta' del valore che la
    prestazione eseguita o promessa dalla parte danneggiata aveva al tempo del contratto.» -/
def Values.lesionBeyondHalf (v : Values) : Prop := v.given < 2 * (v.given - v.received)

instance (v : Values) : Decidable v.lesionBeyondHalf := inferInstanceAs (Decidable (_ < _))

/-- [RD:1942:262 art. 763] «di essere stato leso oltre il quarto»: the threshold for the division of an
    inheritance, on the value of the share. -/
def Values.lesionBeyondQuarter (v : Values) : Prop := v.given < 4 * (v.given - v.received)

instance (v : Values) : Decidable v.lesionBeyondQuarter := inferInstanceAs (Decidable (_ < _))

/-- The test means that the injured party got less than half of what he gave: getting exactly half does
    not suffice. An heir is protected much earlier than a contracting party. -/
theorem lesion_threshold (v : Values) :
    (v.lesionBeyondHalf ↔ 2 * v.received < v.given) ∧
    (v.lesionBeyondHalf → v.lesionBeyondQuarter) ∧
    (v.lesionBeyondQuarter ↔ 4 * v.received < 3 * v.given) := by
  unfold Values.lesionBeyondHalf Values.lesionBeyondQuarter
  dsimp only [NatCents] at *
  omega

/-- [RD:1942:262 art. 1448] «la sproporzione e' dipesa dallo stato di bisogno di una parte, del quale
    l'altra ha approfittato per trarne vantaggio», «La lesione deve perdurare fino al tempo in cui la
    domanda e' proposta. Non possono essere rescissi per causa di lesione i contratti aleatori. Sono salve le
    disposizioni relative alla rescissione della divisione.»
    Reading adopted: at the time of the claim the lesion must still exceed half, with the values of then, since
    «La lesione» there takes up the lesion of the sentence before; the article does not say so expressly.
    `need`: the disproportion comes from the state of need. -/
def rescissionForLesion (atContract atClaim : Values) (need exploited : Finding) (aleatory : Bool) :
    Option Bool :=
  if aleatory = false ∧ atContract.lesionBeyondHalf ∧ atClaim.lesionBeyondHalf then
    conjunction [need, exploited]
  else some false

/-- However large the disproportion, it is no ground by itself: without need, or without exploitation,
    the contract stands. -/
theorem disproportion_alone_is_no_ground (a c : Values) (n e : Finding) (al : Bool)
    (h : n = .denied ∨ e = .denied) : rescissionForLesion a c n e al = some false := by
  unfold rescissionForLesion
  split
  · rcases h with rfl | rfl
    · rfl
    · cases n <;> rfl
  · rfl

/-- A cent at the threshold: something worth 100 000 euros sold for 50 000, and for one cent less. -/
theorem lesion_cliff :
    ¬ Values.lesionBeyondHalf ⟨10000000, 5000000⟩ ∧ Values.lesionBeyondHalf ⟨10000000, 4999999⟩ := by
  decide

end ItalianLaw.Civil.Breach
