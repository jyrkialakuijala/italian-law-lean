import ItalianLaw.Civil.Breach

/-!
# Liability in tort

Text: Civil Code, artt. 1298–1299, 2043–2059; L. 184/1983, art. 77; L. 24/2017, art. 7. Damages and
contributory fault are those of `Breach.lean`.

    LEFT OUT RD:1942:262 2057: permanent harm to a person can be made good by a life annuity, at the choice of the court
    LEFT OUT L:2017:24 7: duties of the court in measuring the damages and the tables for harm to the person
-/

namespace ItalianLaw.Civil.Tort

open ItalianLaw.Core ItalianLaw.Civil.Breach

/-! ## The general clause, defences, capacity -/

/-- Grounds on which a harmful act is not, or not fully, answered for. -/
inductive Justification where
  | none
  /-- Also in the cases of art. 52, second to fourth paragraph, of the Criminal Code. -/
  | selfDefence
  /-- Self-defence exceeded in the case of art. 55, second paragraph, of the Criminal Code. -/
  | excusedExcess
  /-- Danger of grave harm to a person; `ownMaking`: caused by the agent's will. -/
  | necessity (ownMaking avoidable : Bool)
  deriving DecidableEq, Repr

structure Act where
  fault : Fault
  /-- The harm is unjust and caused by the act. -/
  unjustHarm : Bool
  /-- Able to understand and to will at the time of the act. -/
  capable : Bool
  /-- The incapacity comes from the agent's own fault. -/
  incapacityByOwnFault : Bool
  justification : Justification
  deriving DecidableEq, Repr

inductive Outcome where
  | nothing
  /-- A sum set by the court in equity. -/
  | indemnity
  | damages
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2046] «Non risponde delle conseguenze dal fatto dannoso chi non aveva la capacita'
    d'intendere o di volere al momento in cui lo ha commesso, a meno che lo stato d'incapacita' derivi da
    sua colpa.» -/
def Act.imputable (a : Act) : Bool := a.capable || a.incapacityByOwnFault

/-- What the agent himself owes. [RD:1942:262 art. 2043] «Qualunque fatto doloso o colposo, che cagiona ad
    altri un danno ingiusto, obbliga colui che ha commesso il fatto a risarcire il danno.»
    [RD:1942:262 art. 2044] «Non e' responsabile chi cagiona il danno per legittima difesa di se' o di
    altri.», «al danneggiato e' dovuta una indennita' la cui misura e' rimessa all'equo apprezzamento del
    giudice»
    [RD:1942:262 art. 2045] «Quando chi ha compiuto il fatto dannoso vi e' stato costretto dalla necessita' di
    salvare se' o altri dal pericolo attuale di un danno grave alla persona, e il pericolo non e' stato da lui
    volontariamente causato ne' era altrimenti evitabile, al danneggiato e' dovuta un'indennita'»
    The two indemnities do not depend on fault, which these articles do not mention. -/
def Act.owes (a : Act) : Outcome :=
  let general : Outcome := if a.fault = .none then .nothing else .damages
  if a.unjustHarm = false ∨ a.imputable = false then .nothing
  else match a.justification with
    | .none => general
    | .selfDefence => .nothing
    | .excusedExcess => .indemnity
    | .necessity own avoidable => if own || avoidable then general else .indemnity

/-- Damages are owed exactly by who acts with fault, answers for his acts, and has no defence. -/
theorem damages_iff (a : Act) :
    a.owes = .damages ↔ a.unjustHarm = true ∧ a.imputable = true ∧ a.fault ≠ .none ∧
      (a.justification = .none ∨ ∃ own av, a.justification = .necessity own av ∧
        (own = true ∨ av = true)) := by
  unfold Act.owes
  cases h1 : a.unjustHarm
  · simp
  cases h2 : a.imputable
  · simp
  by_cases h3 : a.fault = .none
  · cases a.justification with
    | necessity own av => cases own <;> cases av <;> simp [h3]
    | _ => simp [h3]
  · cases a.justification with
    | necessity own av => cases own <;> cases av <;> simp [h3]
    | _ => simp [h3]

/-- Who acts in necessity owes the indemnity even without fault. -/
theorem necessity_needs_no_fault (f : Fault) (c : Bool) :
    (Act.mk f true true c (.necessity false false)).owes = .indemnity := by
  simp [Act.owes, Act.imputable]

/-! ### Harm done by a person without capacity -/

/-- Who watches over the person who did the harm. -/
structure Guardian where
  /-- Established that he could not have prevented the act. -/
  couldNotPrevent : Finding
  /-- The victim in fact obtained the damages from him; `false`: he could not obtain them. -/
  paid : Bool
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2047] «il risarcimento e' dovuto da chi e' tenuto alla sorveglianza dell'incapace,
    salvo che provi di non aver potuto impedire il fatto.» -/
def Guardian.liable (g : Guardian) : Bool := !g.couldNotPrevent.isEstablished

/-- Whether the court may make the person without capacity pay an equitable indemnity.
    [RD:1942:262 art. 2047] «Nel caso in cui il danneggiato non abbia potuto ottenere il risarcimento da chi
    e' tenuto alla sorveglianza, il giudice, in considerazione delle condizioni economiche delle parti,
    puo' condannare l'autore del danno a un'equa indennita'.»
    Reading adopted: this covers also the case in which nobody was charged with the supervision, since then too the
    victim could not obtain the damages from such a person. -/
def indemnityOpen (guardian : Option Guardian) : Bool :=
  match guardian with
  | none => true
  | some g => !(g.liable && g.paid)

/-- The victim always has somebody to turn to: a guardian who paid, or the court's discretion against the
    author. -/
theorem victim_has_a_recourse (guardian : Option Guardian) :
    indemnityOpen guardian = true ∨ ∃ g, guardian = some g ∧ g.liable = true ∧ g.paid = true := by
  cases guardian with
  | none => exact Or.inl rfl
  | some g =>
      cases h1 : g.liable <;> cases h2 : g.paid <;> simp [indemnityOpen, h1, h2]

/-! ## Special liabilities -/

/-- Who answers without proof of his own fault. -/
inductive Special where
  | guardianOfIncapable       -- art. 2047
  /-- Parents and guardians living with the minor, teachers, masters of a craft.

      FINDING: art. 2048 still applies the rule to the *affiliante* (foster parent by *affiliazione*). The
      institution is gone: [L:1983:184 art. 77] «Gli articoli da 404 a 413 del codice civile sono
      abrogati.» The words are left without a subject, but for affiliations granted before 1983. -/
  | parentOrTeacher           -- art. 2048
  | employer                  -- art. 2049
  | dangerousActivity         -- art. 2050
  | custodian                 -- art. 2051
  | animalKeeper              -- art. 2052
  | buildingOwner             -- art. 2053
  | driver                    -- art. 2054, first paragraph: of a vehicle without rails
  /-- Art. 2054, third paragraph; in his place the usufructuary or the buyer under reservation of ownership. -/
  | vehicleOwner
  | vehicleDefect             -- art. 2054, fourth paragraph
  deriving DecidableEq, Repr

/-- Proofs that free from a special liability. -/
inductive Proof where
  | couldNotPreventTheAct
  | allSuitableMeasures
  | fortuitousEvent
  | noDefectOfUpkeepOrConstruction
  | didEverythingPossible
  | vehicleUsedAgainstWill
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2048] «soltanto se provano di non aver potuto impedire il fatto»
    [RD:1942:262 art. 2049] «I padroni e i committenti sono responsabili per i danni arrecati dal fatto
    illecito dei loro domestici e commessi nell'esercizio delle incombenze a cui sono adibiti.»
    [RD:1942:262 art. 2050] «se non prova di avere adottato tutte le misure idonee a evitare il danno»
    [RD:1942:262 art. 2051] «salvo che provi il caso fortuito»
    [RD:1942:262 art. 2052] «salvo che provi il caso fortuito»
    [RD:1942:262 art. 2053] «salvo che provi che questa non e' dovuta a difetto di manutenzione o a vizio di
    costruzione»
    [RD:1942:262 art. 2054] «se non prova di aver fatto tutto il possibile per evitare il danno», «se non
    prova che la circolazione del veicolo e' avvenuta contro la sua volonta'», «In ogni caso le persone
    indicate dai commi precedenti sono responsabili dei danni derivati da vizi di costruzione o da difetto
    di manutenzione del veicolo.» -/
def Special.freedBy : Special → Option Proof
  | .guardianOfIncapable => some .couldNotPreventTheAct
  | .parentOrTeacher => some .couldNotPreventTheAct
  | .employer => none
  | .dangerousActivity => some .allSuitableMeasures
  | .custodian => some .fortuitousEvent
  | .animalKeeper => some .fortuitousEvent
  | .buildingOwner => some .noDefectOfUpkeepOrConstruction
  | .driver => some .didEverythingPossible
  | .vehicleOwner => some .vehicleUsedAgainstWill
  | .vehicleDefect => none

def Special.liable (s : Special) (proved : List Proof) : Bool :=
  match s.freedBy with
  | none => true
  | some p => !proved.contains p

/-- For two liabilities these articles name no proof that frees, that of the employer and that for defects of the vehicle; in
    every other case exactly one proof frees, and any number of others is useless. -/
theorem liability_without_escape (s : Special) :
    ((∀ ps, s.liable ps = true) ↔ s = .employer ∨ s = .vehicleDefect) ∧
    (∀ p ps, s.freedBy = some p → p ∉ ps → s.liable ps = true) := by
  constructor
  · constructor
    · intro h
      cases s <;> simp <;>
        first
          | exact absurd (h [.couldNotPreventTheAct]) (by decide)
          | exact absurd (h [.allSuitableMeasures]) (by decide)
          | exact absurd (h [.fortuitousEvent]) (by decide)
          | exact absurd (h [.noDefectOfUpkeepOrConstruction]) (by decide)
          | exact absurd (h [.didEverythingPossible]) (by decide)
          | exact absurd (h [.vehicleUsedAgainstWill]) (by decide)
    · rintro (rfl | rfl) <;> intro ps <;> rfl
  · intro p ps h k
    simp [Special.liable, h, k]

/-! ## Several persons responsible -/

/-- Part of one person in the internal relations, in cents rounded down: damage × own weight / sum of the
    weights. [RD:1942:262 art. 2055] «ha regresso contro ciascuno degli altri, nella misura determinata
    dalla gravita' della rispettiva colpa e dall'entita' delle conseguenze che ne sono derivate.» -/
def share (damage : NatCents) (weights : List Nat) (own : Nat) : NatCents := damage * own / weights.sum

/-- [RD:1942:262 art. 2055] «Se il fatto dannoso e' imputabile a piu' persone, tutte sono obbligate in
    solido al risarcimento del danno.» Towards the victim nobody's part matters. -/
def owedToVictim (damage : NatCents) (_own : Nat) : NatCents := damage

private theorem shares_bounds (d t : Nat) (ht : 0 < t) (ws : List Nat) :
    (ws.map (fun w => d * w / t)).sum * t ≤ d * ws.sum ∧
    d * ws.sum ≤ ((ws.map (fun w => d * w / t)).sum + ws.length) * t := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
      obtain ⟨lo, hi⟩ := ih
      have h1 := Nat.div_mul_le_self (d * w) t
      have h2 := Nat.lt_div_mul_add (a := d * w) ht
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.mul_add,
        Nat.one_mul] at *
      omega

/-- The internal parts add up to the damage: rounding loses at most one cent for each person. -/
theorem shares_add_up (d : NatCents) (ws : List Nat) (h : 0 < ws.sum) :
    (ws.map (share d ws)).sum ≤ d ∧ d ≤ (ws.map (share d ws)).sum + ws.length := by
  obtain ⟨lo, hi⟩ := shares_bounds d ws.sum h ws
  exact ⟨Nat.le_of_mul_le_mul_right lo h, Nat.le_of_mul_le_mul_right hi h⟩

/-- [RD:1942:262 art. 2055] «Nel dubbio, le singole colpe si presumono uguali.» With equal weights, of any
    size, each of `n` persons bears one `n`-th. -/
theorem doubt_means_equal_parts (d : NatCents) (n w : Nat) (hw : 0 < w) :
    share d (List.replicate n w) w = d / n := by
  unfold share
  rw [List.sum_replicate_nat, Nat.mul_comm n w, Nat.mul_comm d w]
  exact Nat.mul_div_mul_left d n hw

/-- [RD:1942:262 art. 1299] «Se uno di questi e' insolvente, la perdita si ripartisce per contributo tra gli
    altri condebitori, compreso quello che ha fatto il pagamento.» The insolvent person's weight drops
    out. Reading adopted: this general rule on joint debts completes art. 2055, and the contribution
    follows the same weights. -/
def solventWeights (persons : List (Nat × Bool)) : List Nat :=
  (persons.filter (·.2)).map (·.1)

/-- The insolvency of one never lowers the part of another; the risk stays among the persons responsible
    and never reaches the victim. -/
theorem insolvency_never_helps (d : NatCents) (persons : List (Nat × Bool)) (own : Nat)
    (h : 0 < (solventWeights persons).sum) :
    share d (persons.map (·.1)) own ≤ share d (solventWeights persons) own := by
  apply Nat.div_le_div_left _ h
  clear h
  unfold solventWeights
  induction persons with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      split
      · simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add_left ih _
      · exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- Three responsible for 90 000 euros with weights 6, 2, 1; the first is insolvent. The part of the third
    grows from 10 000 to 30 000 euros, and the victim may ask him for the whole. -/
theorem insolvency_example :
    share 9000000 [6, 2, 1] 1 = 1000000 ∧
    share 9000000 (solventWeights [(6, false), (2, true), (1, true)]) 1 = 3000000 ∧
    owedToVictim 9000000 1 = 9000000 := by decide

/-! ## The victim's own fault -/

/-- [RD:1942:262 art. 2056] «Il risarcimento dovuto al danneggiato si deve determinare secondo le
    disposizioni degli articoli 1223, 1226 e 1227.»
    What the victim gets and what falls on him add up to
    the damage, but for the rounding: his fault is treated as if he were one of the persons responsible. -/
theorem victim_counts_as_one_more (d : NatCents) (others victim : Nat) (h : 0 < victim) :
    reducedForFault d others victim + share d [others, victim] victim ≤ d ∧
    d ≤ reducedForFault d others victim + share d [others, victim] victim + 2 := by
  have h0 : victim ≠ 0 := by omega
  have := shares_add_up d [others, victim] (by simp; omega)
  simpa [reducedForFault, h0, share] using this

/-! ## Collision of vehicles -/

/-- Cost that finally falls on a driver, times the sum of the weights: the part of his own damage that
    nobody makes good, and what he pays for the other's.
    [RD:1942:262 art. 2054] «Nel caso di scontro tra veicoli si presume, fino a prova contraria, che ciascuno
    dei conducenti abbia concorso ugualmente a produrre il danno subito dai singoli veicoli.» The weights
    are then equal. The Constitutional Court (judgment 205/1972, note 29 to the article) extended the
    presumption to a collision in which one vehicle has no damage. -/
def collisionCost (ownDamage otherDamage : NatCents) (ownWeight : Nat) : Nat :=
  ownWeight * ownDamage + ownWeight * otherDamage

/-- Without proof each driver bears half of the joint damage, whoever's vehicle was hit: the owner of an
    old car that ruins a precious one pays as if half of the precious one were his. -/
theorem collision_splits_the_whole (dA dB : NatCents) :
    2 * collisionCost dA dB 1 = 2 * collisionCost dB dA 1 ∧
    collisionCost dA dB 1 + collisionCost dB dA 1 = 2 * (dA + dB) := by
  simp only [collisionCost]
  dsimp only [NatCents] at *
  omega

/-- With proven weights the same holds in proportion, and the two costs make up the damage. -/
theorem collision_conserves (dA dB : NatCents) (a b : Nat) :
    collisionCost dA dB a + collisionCost dB dA b = (a + b) * (dA + dB) := by
  simp only [collisionCost, Nat.add_mul, Nat.mul_add]
  omega

/-! ## Measure of the damages -/

/-- [RD:1942:262 art. 2056] «secondo le disposizioni degli articoli 1223, 1226 e 1227»: art. 1225 on
    foreseeable damage is not among them. The amount of each loss is an input; for lost earnings it is the court's:
    [RD:1942:262 art. 2056] «Il lucro cessante e' valutato dal giudice con equo apprezzamento delle circostanze del
    caso.» -/
def tortDamages (ls : List Loss) : NatCents := total Loss.compensable ls

/-- FINDING: the same slight fault can cost more when it is a tort than when it is a breach of contract: the
    list in art. 2056 leaves out art. 1225, so that no rule limits the damages to foreseeable loss. The two measures
    agree for every loss only if the breach was intentional. In medical liability both stand side by side for one
    treatment: [L:2017:24 art. 7] «risponde, ai sensi degli articoli 1218 e 1228 del codice civile» the
    institution, «risponde del proprio operato ai sensi dell'articolo 2043 del codice civile, salvo che abbia agito
    nell'adempimento di obbligazione contrattuale assunta con il paziente» the doctor. -/
theorem tort_exceeds_contract (f : Fault) (ls : List Loss) :
    contractDamages f ls ≤ tortDamages ls ∧
    ((∀ ls, contractDamages f ls = tortDamages ls) ↔ f = .intent) := by
  have h := intent_removes_foreseeability_limit f ls
  refine ⟨Nat.le_trans h.1 (Nat.le_of_eq h.2.1), ?_, ?_⟩
  · intro k
    have := k [⟨1, true, false, false⟩]
    cases f
    · exact absurd this (by decide)
    · exact absurd this (by decide)
    · exact absurd this (by decide)
    · rfl
  · rintro rfl ls
    exact (intent_removes_foreseeability_limit .intent ls).2.1

/-- [RD:1942:262 art. 2059] «Il danno non patrimoniale deve essere risarcito solo nei casi determinati dalla
    legge.» Which cases these are is an input. -/
def compensation (patrimonial nonPatrimonial : NatCents) (caseSetByLaw : Bool) : NatCents :=
  patrimonial + if caseSetByLaw then nonPatrimonial else 0

/-- [RD:1942:262 art. 2058] «qualora sia in tutto o in parte possibile. Tuttavia il giudice puo' disporre che
    il risarcimento avvenga solo per equivalente, se la reintegrazione in forma specifica risulta
    eccessivamente onerosa per il debitore.» `none`: the court has a choice. -/
def restorationInKind (requested possible : Bool) (tooOnerous : Finding) : Option Bool :=
  if requested && possible then
    match tooOnerous with
    | .established => none
    | .denied => some true
    | .unassessed => none
  else some false

end ItalianLaw.Civil.Tort
