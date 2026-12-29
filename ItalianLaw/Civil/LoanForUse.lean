import ItalianLaw.Civil.ContractForm
import ItalianLaw.Civil.Loan
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Loan for use: validity, form and remedies, and the ban on lending weapons

The first section of `Civil/Loan.lean` already has the definition of the contract (`isLoanForUse`), the day of return
(`UseLoan.returnDue`), the risk of loss, wear, expenses and defects. Here are what the user may do with the thing, the
effect of a price and of an agreed term, the form, and a special law: L. 110/1975 forbids the loan and the lease of
weapons, with exceptions. For weapons ask `weaponLoanAllowed` before the general rules.

COVERS RD:1942:262 1803-1812
COVERS L:1975:110 22
LEFT OUT DLGS:1998:32 1: permits, municipalities and exclusive supply; only the contract with the operator is used
LEFT OUT DL:2011:98 28: the network of stations; only the other types of contract with the operator are named
LEFT OUT RD:1942:262 1805, 1806, 1807, 1808, 1812: loss, valuation, wear, expenses, defects; already in Civil/Loan.lean
LEFT OUT RD:1942:262 1350: only its number 8 is read, to show that it speaks of leases
LEFT OUT L:1975:110 1: ammunition, spent cases and their marking; only the weapons are used
LEFT OUT L:1975:110 2: making, import and sale, magazines, ammunition, tests of paint markers; only the list is used

The higher penalties for persons under a measure of prevention (note 17 to artt. 1 and 2) are not modelled. Other bans on
handing over weapons, in other articles or acts, were not read.
-/

namespace ItalianLaw.Civil.LoanForUse

open ItalianLaw.Core ItalianLaw.Civil

/-! ## The contract -/

/-- What a contract that hands over a thing for use, to be given back, is as to its price. -/
inductive Nature where
  | loanForUse
  /-- Something of the definition is missing, for example there is a price. Which contract it is, is not decided. -/
  | notLoanForUse
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1803] «Il comodato e' il contratto col quale una parte consegna all'altra una cosa mobile o
    immobile, affinche' se ne serva per un tempo o per un uso determinato, con l'obbligo di restituire la stessa cosa
    ricevuta. Il comodato e' essenzialmente gratuito.» How small a payment, or the taking over of which costs, is still
    compatible with this, the article does not say: `paid` is an input. -/
def nature (delivered sameThingBack paid : Bool) : Nature :=
  if Loan.isLoanForUse delivered sameThingBack paid then .loanForUse else .notLoanForUse

/-- A price clause cannot stand inside a loan for use: it changes the contract. -/
theorem price_changes_the_contract (d s : Bool) : nature d s true = .notLoanForUse := by
  cases d <;> cases s <;> decide

/-- Form that the law asks for a loan for use. Artt. 1803-1812 name none, and the list of art. 1350 does not name this
    contract: its number 8 is on leases, [RD:1942:262 art. 1350] «8) i contratti di locazione di beni immobili per una
    durata superiore a nove anni». So the act is `ContractForm.Act.other`. -/
def formAct : ContractForm.Act := .other

/-- An oral loan of a house for thirty years is not void for its form by art. 1350; an oral lease for the same time is.
    -/
theorem oral_loan_against_oral_lease :
    ContractForm.voidForForm formAct .oral = some false ∧
    ContractForm.voidForForm (.leaseOfLand (some 360)) .oral = some true := by decide

/-! ## What the borrower may do, and what follows if he does more -/

inductive Use where
  /-- The use agreed or, if none was agreed, the one that follows from the nature of the thing. -/
  | fixedUse
  | otherUse
  /-- A third person is given the enjoyment. -/
  | byThirdPerson (lenderConsents : Bool)
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1804] «Egli non puo' servirsene che per l'uso determinato dal contratto o dalla natura della cosa.
    Non puo' concedere a un terzo il godimento della cosa senza il consenso del comodante.» -/
def Use.allowed : Use → Bool
  | .fixedUse => true
  | .otherUse => false
  | .byThirdPerson c => c

/-- What the lender may ask at once. -/
inductive Remedy where
  | immediateReturn | damages
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1804] «Il comodatario e' tenuto a custodire e a conservare la cosa con la diligenza del buon padre
    di famiglia.», «Se il comodatario non adempie gli obblighi suddetti, il comodante puo' chiedere l'immediata
    restituzione della cosa, oltre al risarcimento del danno.» The article does not ask that the breach be serious. -/
def remedies (keptWithCare : Bool) (use : Use) : List Remedy :=
  if keptWithCare && use.allowed then [] else [.immediateReturn, .damages]

/-- To lend the thing on without consent costs the protection of the agreed term: the lender can ask for it at once. -/
theorem lending_on_ends_the_term (d today : Date) (n : Finding) (dead : Bool) :
    remedies true (.byThirdPerson false) = [.immediateReturn, .damages] ∧
    (Loan.UseLoan.mk (.untilDate d) true n dead true).returnDue today = some true := by
  refine ⟨rfl, ?_⟩
  simp [Loan.UseLoan.returnDue]

/-! ## Return before the agreed day -/

/-- Why the lender asks for the thing before the agreed day or the end of the agreed use. -/
inductive EarlyRequest where
  /-- An urgent and unforeseen need of his that has arisen. -/
  | need (urgentAndUnforeseen : Finding)
  | borrowerDied
  | borrowerInBreach
  | noReason
  deriving DecidableEq, Repr

/-- Whether he can have it. [RD:1942:262 art. 1809] «Se pero', durante il termine convenuto o prima che il comodatario
    abbia cessato di servirsi della cosa, sopravviene un urgente e impreveduto bisogno al comodante, questi puo'
    esigerne la restituzione immediata.» [RD:1942:262 art. 1811] «In caso di morte del comodatario, il comodante,
    benche' sia stato convenuto un termine, puo' esigere dagli eredi l'immediata restituzione della cosa.» For a breach
    see `remedies`. Without a term, and without a use from which one results, no reason is needed:
    [RD:1942:262 art. 1810] «il comodatario e' tenuto a restituirla non appena il comodante la richiede». Whether the
    parties can exclude these requests by a clause the articles do not say; the answer here is for an agreement that is
    silent on it. -/
def earlyReturn : EarlyRequest → Option Bool
  | .need f => f.decide true false
  | .borrowerDied | .borrowerInBreach => some true
  | .noReason => some false

/-- The facts of `Loan.UseLoan` that belong to a reason, for a loan until a day. -/
def asLoan (until_ : Date) : EarlyRequest → Loan.UseLoan
  | .need f => ⟨.untilDate until_, true, f, false, false⟩
  | .borrowerDied => ⟨.untilDate until_, true, .denied, true, false⟩
  | .borrowerInBreach => ⟨.untilDate until_, true, .denied, false, true⟩
  | .noReason => ⟨.untilDate until_, true, .denied, false, false⟩

/-- Before the agreed day this list of reasons and the general definition of the day of return agree. -/
theorem early_return_agrees (r : EarlyRequest) (until_ today : Date) (h : ¬ until_ ≤ today) :
    (asLoan until_ r).returnDue today = earlyReturn r := by
  cases r with
  | need f => cases f <;> simp [asLoan, earlyReturn, Loan.UseLoan.returnDue, Finding.decide, h]
  | _ => simp [asLoan, earlyReturn, Loan.UseLoan.returnDue, Finding.decide, h]

/-! ## Weapons -/

/-- Working of a firearm, as far as the list of art. 2 asks for it. -/
inductive Action where
  /-- Repeating or single-loading, worked by hand. -/
  | manual
  | semiautomatic
  | automatic
  deriving DecidableEq, Repr

/-- An instrument that throws paint capsules by compressed air or gas. Energy in joule, calibre in metre. -/
structure Marker where
  smoothBore : Bool
  automatic : Bool
  /-- The capsules hold no substance or mixture classed as dangerous. -/
  harmlessCapsules : Bool
  energy : Rat
  calibre : Rat
  deriving DecidableEq

/-- [L:1975:110 art. 2] «Non sono armi gli strumenti ad aria compressa o gas compresso a canna liscia e a funzionamento
    non automatico, destinati al lancio di capsule sferiche marcatrici prive di sostanze o miscele classificate come
    pericolose», «che erogano una energia cinetica non superiore a 12,7 joule, purche' di calibro non inferiore a 12,7
    millimetri e non superiore a 17,27 millimetri» -/
def Marker.noWeapon (m : Marker) : Bool :=
  m.smoothBore && !m.automatic && m.harmlessCapsules && decide (m.energy ≤ 127 / 10) &&
    decide (127 / 10000 ≤ m.calibre) && decide (m.calibre ≤ 1727 / 100000)

/-- Things that art. 1 or art. 2 of L. 110/1975 speak of. -/
inductive Item where
  /-- Weapons, bombs, chemical, biological or radioactive agents, deadly devices, explosive or incendiary bottles. -/
  | warWeapon
  /-- Takes the ammunition of weapons of war, or fires in bursts, or shares their ballistic or operating features. -/
  | warTypeWeapon
  /-- Firearm that looks like another object. -/
  | disguisedFirearm
  /-- Art. 2 a): smooth bore, also semiautomatic. -/
  | smoothBoreGun
  /-- b) two rifled barrels, c) two or three mixed barrels: repeating, by hand. -/
  | severalBarrels (action : Action)
  /-- d) one rifled barrel, also semiautomatic. -/
  | rifledGun
  /-- e) rimfire. -/
  | rimfireGun (action : Action)
  /-- f) -/
  | revolver
  /-- g) -/
  | semiautomaticPistol
  /-- h) muzzle-loading replica of an antique weapon of a model before 1890. -/
  | antiqueReplica (singleShot : Bool)
  /-- Rifle that could take ammunition of war, but is made for hunting or sport, with little volume of fire and for
      ammunition of another type than the military one. -/
  | huntingOrSportRifle
  /-- Parlour target weapon, or one that emits gas. -/
  | parlourOrGasEmitting (harmless : Bool)
  /-- By compressed air or gas; energy in joule. `harmless`: for fishing, or the National Proof House excludes that it
      can hurt a person. -/
  | airOrGas (energy : Rat) (harmless : Bool)
  | rocketLauncher (harmless : Bool)
  | marker (m : Marker)
  /-- Something that neither article names, for example a knife. -/
  | unnamed
  deriving DecidableEq

/-- Whether the thing is a weapon of art. 1 or art. 2.
    [L:1975:110 art. 1] «sono armi da guerra le armi di ogni specie che, per la loro spiccata potenzialita' di offesa,
    sono o possono essere destinate al moderno armamento delle truppe nazionali o estere per l'impiego bellico», «Fatto
    salvo quanto stabilito nel secondo comma dell'articolo 2, sono armi tipo guerra quelle che, pur non rientrando tra
    le armi da guerra, possono utilizzare lo stesso munizionamento delle armi da guerra o sono predisposte al
    funzionamento automatico per l'esecuzione del tiro a raffica», «Agli effetti della legge penale sono, altresi',
    considerate armi tipo guerra le armi da fuoco camuffate».
    [L:1975:110 art. 2] «a) i fucili anche semiautomatici con una o piu' canne ad anima liscia; b) i fucili con due
    canne ad anima rigata, a caricamento successivo con azione manuale; c) i fucili con due o tre canne miste, ad anime
    lisce o rigate, a caricamento successivo con azione manuale; d) i fucili, le carabine ed i moschetti ad una canna ad
    anima rigata, anche se predisposti per il funzionamento semiautomatico; e) i fucili e le carabine che impiegano
    munizioni a percussione anulare, purche' non a funzionamento automatico; f) le rivoltelle a rotazione; g) le pistole
    a funzionamento semiautomatico; h) le repliche di armi antiche ad avancarica di modelli anteriori al 1890 fatta
    eccezione per quelle a colpo singolo», «Sono altresi' armi comuni da sparo i fucili e le carabine che, pur potendosi
    prestare all'utilizzazione del munizionamento da guerra, presentino specifiche caratteristiche per l'effettivo
    impiego per uso di caccia o sportivo, abbiano limitato volume di fuoco», «Sono infine considerate armi comuni da
    sparo quelle denominate 'da bersaglio da sala', o ad emissione di gas, nonche' le armi ad aria compressa o gas
    compressi, sia lunghe sia corte i cui proiettili erogano un'energia cinetica superiore a 7,5 joule, e gli strumenti
    lanciarazzi, salvo che si tratti di armi destinate alla pesca ovvero di armi e strumenti per i quali il Banco
    nazionale di prova escluda, in relazione alle rispettive caratteristiche, l'attitudine a recare offesa alla
    persona.» The disguised firearm counts by art. 1 only for penal law; reading adopted: the ban of art. 22, which
    carries a penalty, is among those effects.
    `none`: a gun of several barrels or for rimfire that works otherwise than its letter says (it may be of
    another letter or of art. 1), and a paint marker that misses a condition. Reading adopted: the exception of letter
    h) for single-shot replicas prevails over the other letters, also for one with a smooth bore. -/
def Item.isWeapon : Item → Option Bool
  | .warWeapon | .warTypeWeapon | .disguisedFirearm => some true
  | .smoothBoreGun | .rifledGun | .revolver | .semiautomaticPistol | .huntingOrSportRifle => some true
  | .severalBarrels a => if a = .manual then some true else none
  | .rimfireGun a => if a = .automatic then none else some true
  | .antiqueReplica singleShot => some (!singleShot)
  | .parlourOrGasEmitting harmless | .rocketLauncher harmless => some (!harmless)
  | .airOrGas e harmless => some (!harmless && decide (15 / 2 < e))
  | .marker m => if m.noWeapon then some false else none
  | .unnamed => some false

/-- An air rifle of exactly 7.5 joule is not on the list; anything above is, unless it is for fishing or held harmless.
    -/
theorem air_rifle_threshold (e : Rat) : (Item.airOrGas e false).isWeapon = some true ↔ 15 / 2 < e := by
  simp [Item.isWeapon]

/-- A weapon for the stage. -/
structure StageUse where
  /-- It is a firearm; only for these the article defines the use on the stage. -/
  firearm : Bool
  /-- The barrel is partly closed, only to keep it from firing a projectile. -/
  barrelClosed : Bool
  /-- It is used always under the control of the armourer who has charge of it. -/
  underArmourer : Bool
  deriving DecidableEq, Repr

/-- [L:1975:110 art. 22] «Per armi da fuoco per uso scenico si intendono le armi alle quali, con semplici accorgimenti
    tecnici, venga occlusa parzialmente la canna al solo scopo di impedire che possa espellere un proiettile ed il cui
    impiego avvenga costantemente sotto il controllo dell'armaiolo che le ha in carico.» They are also submitted to the
    National Proof House, «che vi apporra' specifico punzone»; that a weapon without the mark loses the exception is not
    said. The exception itself speaks of «armi per uso scenico» in general: for one that is no firearm, `none`. -/
def StageUse.counts (s : StageUse) : Option Bool :=
  if s.firearm then some (s.barrelClosed && s.underArmourer) else none

/-- A weapon to be lent or let. -/
structure WeaponLoan where
  item : Item
  /-- Meant for the stage. -/
  stage : Option StageUse
  /-- The weapon is one destined to sport or hunting. -/
  sportOrHunting : Finding
  /-- Whoever receives it is authorised to make weapons or ammunition. -/
  receiverMakesWeapons : Bool
  /-- The contract is made for needs of study, experiment or testing. -/
  studyExperimentTest : Bool

/-- Whether the loan for use, or the lease, is allowed by this article.
    [L:1975:110 art. 22] «Non e' consentita la locazione o il comodato delle armi di cui agli articoli 1 e 2, salvo che
    si tratti di armi per uso scenico, ovvero di armi destinate ad uso sportivo o di caccia, ovvero che il conduttore o
    accomodatario sia munito di autorizzazione per la fabbricazione di armi o munizioni ed il contratto avvenga per
    esigenze di studio, di esperimento, di collaudo.»
    `none`: it is open whether the thing is a weapon, whether it is destined to sport or hunting, or whether a weapon
    that is no firearm is for the stage. A thing that is no
    weapon of artt. 1 and 2 is outside this ban. The article does not say what becomes of the forbidden contract; for a
    contract against a mandatory rule see `Criminal.ForbiddenAgreements.contractVoid`. -/
def weaponLoanAllowed (l : WeaponLoan) : Option Bool :=
  if l.item.isWeapon = some false then some true
  else if l.stage.any (·.counts == some true) || (l.receiverMakesWeapons && l.studyExperimentTest) then some true
  else match l.sportOrHunting, l.item.isWeapon with
    | .established, _ => some true
    | .unassessed, _ => none
    | .denied, some _ => if l.stage.any (·.counts == none) then none else some false
    | .denied, none => none

/-- To lend a revolver to a friend is forbidden, a licence to make weapons is no help without one of the three purposes,
    and with one it is. -/
theorem revolver_to_a_friend :
    weaponLoanAllowed ⟨.revolver, none, .denied, false, false⟩ = some false ∧
    weaponLoanAllowed ⟨.revolver, none, .denied, true, false⟩ = some false ∧
    weaponLoanAllowed ⟨.revolver, none, .denied, true, true⟩ = some true := ⟨rfl, rfl, rfl⟩

/-- A theatre that uses a firearm without its armourer has no exception for the stage. -/
theorem stage_needs_the_armourer (i : Item) (closed : Bool) (h : i.isWeapon = some true) :
    weaponLoanAllowed ⟨i, some ⟨true, closed, false⟩, .denied, false, false⟩ = some false := by
  simp [weaponLoanAllowed, StageUse.counts, h]

/-- The exceptions do not look at the kind of weapon: by the words of this article one destined to sport or hunting may
    be lent, whatever its place in artt. 1 and 2. -/
theorem sport_exception_general (i : Item) (s : Option StageUse) (a b : Bool) :
    weaponLoanAllowed ⟨i, s, .established, a, b⟩ = some true := by
  unfold weaponLoanAllowed
  split
  · rfl
  · split <;> rfl

/-- Penalty for giving or receiving a weapon against the ban. Prison in years, fine in cents of euro. -/
structure Penalty where
  prison : Nat × Nat
  fine : NatCents × NatCents
  deriving DecidableEq, Repr

/-- [L:1975:110 art. 22] «E' punito con la reclusione da due ad otto anni», «chiunque da' o riceve in locazione o
    comodato armi in violazione del divieto di cui al precedente comma», «La pena e' raddoppiata se l'attivita' di
    locazione o comodato delle armi risulta abituale.»
    Reading adopted for the fine: the amounts of note 16, from D.Lgs. 204/2010: [L:1975:110 art. 22] «"da euro 206 a
    euro 1549" sono sostituite dalle seguenti: "da 2.000 euro a 20.000 euro"». The printed paragraph still has
    [L:1975:110 art. 22] «con la multa da lire duecentomila a lire un milione e cinquecentomila»; the words that the
    amendment replaces are not in it, so one could also hold that it changed nothing. -/
def penalty (habitual : Bool) : Penalty :=
  let k := if habitual then 2 else 1
  ⟨(k * 2, k * 8), (k * euros 2000, k * euros 20000)⟩

/-- The penalty is for whoever gives and whoever receives. `gives`: he hands the weapon over; otherwise he
    receives it. `none`: it is open whether the loan is allowed. Not modelled: intent, and other general conditions of
    criminal liability. -/
def punished (_gives : Bool) (habitual : Bool) (l : WeaponLoan) : Option (Option Penalty) :=
  (weaponLoanAllowed l).map fun ok => if ok then none else some (penalty habitual)

theorem same_for_both_sides (h : Bool) (l : WeaponLoan) : punished true h l = punished false h l := rfl

/-- To meet the definition of the contract, in a form that art. 1350 does not object to, says nothing on the ban: the
    same loan can be a crime of both parties by the thing lent alone. -/
theorem loan_for_use_and_punished :
    nature true true false = .loanForUse ∧ ContractForm.voidForForm formAct .oral = some false ∧
    punished false false ⟨.semiautomaticPistol, none, .denied, false, false⟩ = some (some (penalty false)) :=
  ⟨rfl, rfl, rfl⟩

/-! ## Fuel stations: a loan for use with a least term -/

/-- Years for which the operator of a fuel station has the equipment under a free loan, when the contract says `agreed` years.
    `otherType`: a contract of another type, defined by the agreements of the associations of the sector, which this rule does not
    reach (`none`). Nor are the terms of those associations' agreements on the free loan in the sources.
    [DLGS:1998:32 art. 1] «mediante contratti di durata non inferiore a sei anni aventi per oggetto la cessione gratuita dell'uso
    di tutte le attrezzature fisse e mobili finalizzate alla distribuzione di carburanti per uso di autotrazione»
    [DLGS:1998:32 art. 1] «Ogni pattuizione contraria al presente articolo e' nulla di diritto. Le clausole previste dal presente
    articolo sono di diritto inserite nel contratto di gestione, anche in sostituzione delle clausole difformi apposte dalle
    parti.»
    [DL:2011:98 art. 28] «in aggiunta agli attuali contratti di comodato e fornitura ovvero somministrazione possono essere
    adottate, alla scadenza dei contratti esistenti, o in qualunque momento con assenso delle parti, differenti tipologie
    contrattuali» -/
def fuelStationYears (otherType : Bool) (agreed : Nat) : Option Nat :=
  if otherType then none else some (max 6 agreed)

/-- A shorter term is replaced, a longer one stands. -/
theorem fuel_station_six_years : fuelStationYears false 2 = some 6 ∧ fuelStationYears false 9 = some 9 := ⟨rfl, rfl⟩

end ItalianLaw.Civil.LoanForUse
