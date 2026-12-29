import ItalianLaw.Core.OpenTexture
import ItalianLaw.Family.ForcedHeirship

/-!
# Agreements about successions

Pacts on a succession that is not yet open, the family pact, acceptance and renunciation as acts that can be bought,
sold or made conditional, and agreements between co-heirs about the division. Text: Civil Code, artt. 457–459, 470–481,
519–527, 557, 713–736, 768 to 768-octies. The time limits for acceptance, the revocation of a renunciation and the
claim of the creditors are in `Family/IntestateSuccession.lean`; the reserved shares and reduction are in
`Family/ForcedHeirship.lean`.

    COVERS RD:1942:262 457-459, 470-481, 519-527, 557-557, 713-736, 768-768
    LEFT OUT RD:1942:262 481, 524, 525: already in Family/IntestateSuccession (silentOutsider, creditorsLimit, mayRevokeRenunciation)
    LEFT OUT RD:1942:262 522, 523: who takes the part of one who renounces; the intestate case is in Family/IntestateSuccession
    LEFT OUT RD:1942:262 722: extends artt. 720 and 721 to goods that a law declares indivisible; special laws are not modelled
    LEFT OUT RD:1942:262 723, 724, 725, 726, 727: accounts, collation, withdrawals, valuation and make-up of the portions; procedure of the division
    LEFT OUT RD:1942:262 731, 736: division within a stirps by the same rules, and the handing over of documents
    LEFT OUT RD:1942:262 1350: only no. 11, the division of immovables, is used
    LEFT OUT RD:1942:262 2: only the age of majority is used, not the special ages for work
-/

namespace ItalianLaw.Family.SuccessionAgreements

open ItalianLaw.Core

/-! ## Pacts on a future succession -/

/-- What an agreement does with a succession. -/
inductive Pact where
  /-- Somebody disposes by agreement of his own succession. -/
  | ownSuccession
  /-- Somebody disposes of rights that may come to him in the succession of another. -/
  | expectedRights
  /-- Somebody renounces such rights. -/
  | renouncesExpectedRights
  deriving DecidableEq, Repr

/-- Whether the pact is void. `opened`: the succession of the other person was open; `underFamilyPact`: artt. 768-bis and
    following provide for it (`FamilyPact`).
    [RD:1942:262 art. 458] «Fatto salvo quanto disposto dagli articoli 768-bis e seguenti, e' nulla ogni convenzione con cui
    taluno dispone della propria successione. E' del pari nullo ogni atto col quale taluno dispone dei diritti che gli
    possono spettare su una successione non ancora aperta, o rinunzia ai medesimi.»
    [RD:1942:262 art. 457] «L'eredita' si devolve per legge o per testamento.»
    Reading adopted: the exception holds for both sentences, since art. 768-quater lets participants renounce their
    payment; it could also be read as belonging only to the first, in which it stands. -/
def Pact.isVoid (p : Pact) (opened underFamilyPact : Bool) : Bool :=
  !underFamilyPact && (p == .ownSuccession || !opened)

/-- Outside a family pact only dealings with a succession already open escape. -/
theorem pact_stands_iff (p : Pact) (o : Bool) :
    p.isVoid o false = false ↔ p ≠ .ownSuccession ∧ o = true := by
  cases p <;> cases o <;> decide

/-- Whether a will gives way or the law does.
    [RD:1942:262 art. 457] «Non si fa luogo alla successione legittima se non quando manca, in tutto o in parte, quella
    testamentaria. Le disposizioni testamentarie non possono pregiudicare i diritti che la legge riserva ai
    legittimari.» -/
def intestateRulesApply (willCoversWholeEstate : Bool) : Bool := !willCoversWholeEstate

/-- Whether somebody with a reserved share can renounce the reduction of a gift.
    [RD:1942:262 art. 557] «Essi non possono rinunziare a questo diritto, finche' vive il donante, ne' con dichiarazione
    espressa, ne' prestando il loro assenso alla donazione.» -/
def mayWaiveReduction (donorAlive : Bool) : Bool := !donorAlive

/-- Art. 557 says for reduction what art. 458 says for all expected rights: the death decides. -/
theorem waiver_of_reduction_agrees (donorAlive : Bool) :
    mayWaiveReduction donorAlive = !(Pact.renouncesExpectedRights.isVoid (!donorAlive) false) := by
  cases donorAlive <;> decide

inductive Claimant where
  | reservedHeir
  | heirOrSuccessorOfReservedHeir
  | donee | legatee
  /-- `withInventory`: the reserved heir accepted with the benefit of inventory. -/
  | creditorOfDeceased (withInventory : Bool)
  deriving DecidableEq, Repr

/-- Who may ask for reduction. `none`: creditors after an acceptance without inventory, of whom the last sentence does not
    say that they may ask, while the first names others only.
    [RD:1942:262 art. 557] «non puo' essere domandata che dai legittimari e dai loro eredi o aventi causa.», «I donatari e i
    legatari non possono chiedere la riduzione, ne' approfittarne. Non possono chiederla ne' approfittarne nemmeno i
    creditori del defunto, se il legittimario avente diritto alla riduzione ha accettato con il beneficio
    d'inventario.» -/
def Claimant.mayAsk : Claimant → Option Bool
  | .reservedHeir | .heirOrSuccessorOfReservedHeir => some true
  | .donee | .legatee => some false
  | .creditorOfDeceased withInventory => if withInventory then some false else none

/-! ## The family pact -/

/-- The contract by which a business or shares pass to descendants. -/
structure FamilyPact where
  /-- An entrepreneur transfers his business, or a holder his shares, wholly or in part. -/
  transfersBusinessOrShares : Bool
  allRecipientsDescendants : Bool
  /-- Compatible with the rules on family businesses and on the type of company. -/
  compatible : Finding
  publicDeed : Bool
  deriving DecidableEq, Repr

/-- Whether the contract stands as a family pact.
    [RD:1942:262 art. 768-bis] «E' patto di famiglia il contratto con cui, compatibilmente con le disposizioni in materia di
    impresa familiare e nel rispetto delle differenti tipologie societarie, l'imprenditore trasferisce, in tutto o in
    parte, l'azienda, e il titolare di partecipazioni societarie trasferisce, in tutto o in parte, le proprie quote, ad
    uno o piu' discendenti.»
    [RD:1942:262 art. 768-ter] «A pena di nullita' il contratto deve essere concluso per atto pubblico.» -/
def FamilyPact.stands (p : FamilyPact) : Option Bool :=
  if p.transfersBusinessOrShares && p.allRecipientsDescendants && p.publicDeed
  then p.compatible.decide true false else some false

/-- A house, a transfer to a spouse or brother, or a private writing: none of them is saved from art. 458. -/
theorem family_pact_needs (p : FamilyPact) (h : p.stands = some true) :
    p.transfersBusinessOrShares = true ∧ p.allRecipientsDescendants = true ∧ p.publicDeed = true := by
  obtain ⟨a, b, c, d⟩ := p
  cases a <;> cases b <;> cases d <;> simp_all [FamilyPact.stands]

/-- Whether everybody who has to take part does. What follows if somebody is missing is said only by art. 768-sexies: he
    can ask for the payment (`outsiderPayment`); the articles do not say that the contract is void.
    [RD:1942:262 art. 768-quater] «Al contratto devono partecipare anche il coniuge e tutti coloro che sarebbero legittimari ove
    in quel momento si aprisse la successione nel patrimonio dell'imprenditore.» -/
def everybodyTakesPart (needed present : List Nat) : Bool := needed.all present.contains

/-- What the recipients pay to a participant who gets no part of the business. `share` is the reserved share of artt. 536
    and following (`ForcedHeirship.reserve`, divided among those of a class), `waived` the part he renounces.
    [RD:1942:262 art. 768-quater] «Gli assegnatari dell'azienda o delle partecipazioni societarie devono liquidare gli altri
    partecipanti al contratto, ove questi non vi rinunzino in tutto o in parte, con il pagamento di una somma
    corrispondente al valore delle quote previste dagli articoli 536 e seguenti; i contraenti possono convenire che la
    liquidazione, in tutto o in parte, avvenga in natura.»
    The article does not say on what value the share is taken, so `base` is an input. -/
def participantPayment (base share waived : Rat) : Rat := ForcedHeirship.nonneg (base * share - waived)

/-- A participant can renounce the whole payment, though the succession is not open. -/
theorem payment_can_be_waived (base share : Rat) : participantPayment base share (base * share) = 0 := by
  unfold participantPayment ForcedHeirship.nonneg; grind

/-- What a spouse or reserved heir who took no part can ask for when the succession opens.
    [RD:1942:262 art. 768-sexies] «All'apertura della successione dell'imprenditore, il coniuge e gli altri legittimari che non
    abbiano partecipato al contratto possono chiedere ai beneficiari del contratto stesso il pagamento della somma
    prevista dal secondo comma dell'articolo 768-quater, aumentata degli interessi legali.» If they are not paid this is a
    ground of attack: «L'inosservanza delle disposizioni del primo comma costituisce motivo di impugnazione ai sensi
    dell'articolo 768-quinquies.» -/
def outsiderPayment (base share legalInterest : Rat) : Rat := participantPayment base share 0 + legalInterest

/-- A spouse with two children, one of whom takes a business of 1 200 000 (if that is the base): each of the reserved
    shares is a quarter, 300 000. -/
theorem family_pact_example :
    participantPayment 1200000 (ForcedHeirship.reserve true 2 false).spouse 0 = 300000 ∧
    participantPayment 1200000 ((ForcedHeirship.reserve true 2 false).children / 2) 0 = 300000 := by decide +kernel

/-- [RD:1942:262 art. 768-quater] «Quanto ricevuto dai contraenti non e' soggetto a collazione o a riduzione.» For those who
    were not parties the sentence says nothing. -/
def subjectToReductionOrCollation (receivedByPartyUnderFamilyPact : Bool) : Option Bool :=
  if receivedByPartyUnderFamilyPact then some false else none

/-- Whether goods can be assigned to the others by a later contract.
    [RD:1942:262 art. 768-quater] «l'assegnazione puo' essere disposta anche con successivo contratto che sia espressamente
    dichiarato collegato al primo e purche' vi intervengano i medesimi soggetti che hanno partecipato al primo contratto o
    coloro che li abbiano sostituiti» -/
def laterAssignmentStands (declaredLinked samePartiesOrSubstitutes : Bool) : Bool :=
  declaredLinked && samePartiesOrSubstitutes

/-- Last day to attack the pact for a defect of consent. From which day the year runs the article does not say; `start` is an
    input. [RD:1942:262 art. 768-quinquies] «Il patto puo' essere impugnato dai partecipanti ai sensi degli articoli 1427 e
    seguenti. L'azione si prescrive nel termine di un anno.» -/
def lastDayToAttack (start : Date) : Date := civilExpiry start (.years 1)

/-- How the parties want to leave or change the pact. -/
inductive Exit where
  /-- By a new contract; `sameRequirements`: with the features and conditions of a family pact. -/
  | newContract (samePersons sameRequirements : Bool)
  | withdrawal (foreseenInContract certifiedByNotary : Bool)
  | otherwise
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 768-septies] «Il contratto puo' essere sciolto o modificato dalle medesime persone che hanno concluso il
    patto di famiglia nei modi seguenti: 1) mediante diverso contratto, con le medesime caratteristiche e i medesimi
    presupposti di cui al presente capo; 2) mediante recesso, se espressamente previsto nel contratto stesso e,
    necessariamente, attraverso dichiarazione agli altri contraenti certificata da un notaio.» -/
def Exit.effective : Exit → Bool
  | .newContract same reqs => same && reqs
  | .withdrawal foreseen certified => foreseen && certified
  | .otherwise => false

/-- Whether a court can be asked at once. [RD:1942:262 art. 768-octies] «Le controversie derivanti dalle disposizioni di cui al
    presente capo sono devolute preliminarmente a uno degli organismi di conciliazione previsti dall'articolo 38 del
    decreto legislativo 17 gennaio 2003, n. 5».
    That article has been repealed, and references to it go to mediation: [DLGS:2010:28 art. 23] «Sono abrogati gli articoli da
    38 a 40 del decreto legislativo 17 gennaio 2003, n. 5, e i rinvii operati dalla legge a tali articoli si intendono
    riferiti alle corrispondenti disposizioni del presente decreto.» -/
def courtOpen (conciliationTried : Bool) : Bool := conciliationTried

/-! ## Acceptance -/

inductive Called where
  | adult
  | minorOrInterdicted
  | emancipatedOrDisabled
  | company
  /-- Another legal person, or an association, foundation or body without recognition. -/
  | otherBody
  deriving DecidableEq, Repr

/-- Whether an acceptance is possible only with the benefit of inventory.
    [RD:1942:262 art. 470] «L'eredita' puo' essere accettata puramente e semplicemente o col beneficio d'inventario.
    L'accettazione col beneficio d'inventario puo' farsi nonostante qualunque divieto del testatore.»
    [RD:1942:262 art. 471] «Non si possono accettare le eredita' devolute ai minori e agli interdetti, se non col beneficio
    d'inventario»
    [RD:1942:262 art. 472] «I minori emancipati e gli inabilitati non possono accettare le eredita', se non col beneficio
    d'inventario»
    [RD:1942:262 art. 473] «non puo' farsi che col beneficio d'inventario. Il presente articolo non si applica alle societa'» -/
def Called.onlyWithInventory : Called → Bool
  | .adult | .company => false
  | _ => true

/-- What somebody called to an inheritance does. -/
inductive Act where
  /-- He declares in a public deed or private writing that he accepts, or takes the title of heir there. -/
  | declaresInWriting (conditionalTermOrPartial : Bool)
  /-- An act that supposes the will to accept and that only an heir may do. -/
  | actsAsHeir
  /-- He gives, sells or assigns his rights in the succession to a stranger, or to all or some of the others called. -/
  | transfersRights
  | other
  deriving DecidableEq, Repr

/-- Whether the act makes him an heir.
    [RD:1942:262 art. 474] «L'accettazione puo' essere espressa o tacita.»
    [RD:1942:262 art. 475] «L'accettazione e' espressa quando, in un atto pubblico o in una scrittura privata, il chiamato
    all'eredita' ha dichiarato di accettarla oppure ha assunto il titolo di erede. E' nulla la dichiarazione di accettare
    sotto condizione o a termine. Parimenti e' nulla la dichiarazione di accettazione parziale di eredita'.»
    [RD:1942:262 art. 476] «compie un atto che presuppone necessariamente la sua volonta' di accettare e che non avrebbe il
    diritto di fare se non nella qualita' di erede»
    [RD:1942:262 art. 477] «La donazione, la vendita o la cessione, che il chiamato all'eredita' faccia dei suoi diritti di
    successione a un estraneo o a tutti gli altri chiamati o ad alcuno di questi, importa accettazione dell'eredita'.» -/
def Act.accepts : Act → Bool
  | .declaresInWriting conditional => !conditional
  | .actsAsHeir | .transfersRights => true
  | .other => false

/-- [RD:1942:262 art. 459] «L'eredita' si acquista con l'accettazione. L'effetto dell'accettazione risale al momento nel quale
    si e' aperta la successione.» -/
def heirSince (opened : Date) (_accepted : Date) : Date := opened

/-- Whether the ten years to accept run against one called after others. `earlierAccepted`: somebody called before him had
    accepted; `fellAway`: that acquisition later failed.
    [RD:1942:262 art. 480] «Il termine non corre per i chiamati ulteriori, se vi e' stata accettazione da parte di precedenti
    chiamati e successivamente il loro acquisto ereditario e' venuto meno.» -/
def timeRunsForFurtherCalled (earlierAccepted fellAway : Bool) : Bool := !(earlierAccepted && fellAway)

/-- An heir of somebody who died before accepting: whether he takes the first inheritance, given what he does with the estate
    of the dead man and with that inheritance.
    [RD:1942:262 art. 479] «Se il chiamato all'eredita' muore senza averla accettata, il diritto di accettarla si trasmette agli
    eredi. Se questi non sono d'accordo per accettare o rinunziare, colui che accetta l'eredita' acquista tutti i diritti e
    soggiace a tutti i pesi ereditari, mentre vi rimane estraneo chi ha rinunziato. La rinunzia all'eredita' propria del
    trasmittente include rinunzia all'eredita' che al medesimo e' devoluta.» -/
def takesTransmitted (acceptsEstateOfDeadMan acceptsTransmitted : Bool) : Bool :=
  acceptsEstateOfDeadMan && acceptsTransmitted

/-! ## Renunciation -/

inductive InFavourOf where
  | nobodyNamed
  /-- All those to whom the part would go anyway. -/
  | allWhoWouldTake
  | someOnly
  deriving DecidableEq, Repr

/-- A renunciation of an inheritance, alone or within an agreement. -/
structure Renunciation where
  /-- The person whose inheritance it is has died. -/
  opened : Bool
  /-- Declared to a notary or to the clerk of the court, and entered in the register of successions. -/
  formObserved : Bool
  forPayment : Bool
  inFavour : InFavourOf
  /-- Under a condition, for a time, or for a part only. -/
  conditionalTermOrPartial : Bool
  /-- He has taken or hidden goods of the estate. -/
  hidGoods : Bool
  deriving DecidableEq, Repr

inductive Outcome where
  | renounced
  | void
  /-- It counts as an acceptance. -/
  | acceptance
  /-- He is heir without the benefit of inventory in spite of what he declared. -/
  | pureHeir
  /-- No effect until the form is observed. -/
  | noEffectYet
  deriving DecidableEq, Repr

/-- What the renunciation brings about.
    [RD:1942:262 art. 519] «La rinunzia all'eredita' deve farsi con dichiarazione, ricevuta da un notaio o dal cancelliere del
    tribunale del circondario in cui si e' aperta la successione, e inserita nel registro delle successioni.», «La
    rinunzia fatta gratuitamente a favore di tutti coloro ai quali si sarebbe devoluta la quota del rinunziante non ha
    effetto finche', a cura di alcuna delle parti, non siano osservate le forme indicate nel comma precedente.»
    [RD:1942:262 art. 520] «E' nulla la rinunzia fatta sotto condizione o a termine o solo per parte.»
    [RD:1942:262 art. 478] «La rinunzia ai diritti di successione, qualora sia fatta verso corrispettivo o a favore di alcuni
    soltanto dei chiamati, importa accettazione.»
    [RD:1942:262 art. 527] «decadono dalla facolta' di rinunziarvi e si considerano eredi puri e semplici, nonostante la loro
    rinunzia»
    [RD:1942:262 art. 458] «rinunzia ai medesimi»
    `none` in two cases that the text does not decide: a plain renunciation without the form, for which art. 519 does not
    name the consequence, and one that is both paid (or for some only) and conditional, on which artt. 478 and 520 say
    different things. -/
def Renunciation.outcome (r : Renunciation) : Option Outcome :=
  if !r.opened then some .void
  else if r.hidGoods then some .pureHeir
  else if r.forPayment || r.inFavour == .someOnly then
    if r.conditionalTermOrPartial then none else some .acceptance
  else if r.conditionalTermOrPartial then some .void
  else if r.formObserved then some .renounced
  else if r.inFavour == .allWhoWouldTake then some .noEffectYet
  else none

/-- When a renunciation does what it says: every one of the six conditions is needed. -/
theorem renounced_iff (r : Renunciation) :
    r.outcome = some .renounced ↔ r.opened = true ∧ r.formObserved = true ∧ r.forPayment = false ∧
      r.inFavour ≠ .someOnly ∧ r.conditionalTermOrPartial = false ∧ r.hidGoods = false := by
  obtain ⟨o, f, p, i, c, h⟩ := r
  cases o <;> cases f <;> cases p <;> cases i <;> cases c <;> cases h <;> decide

/-- Whoever is paid to renounce, or renounces for one brother only, never renounces. If nothing else is wrong he has
    become an heir. -/
theorem paid_renunciation_accepts (r : Renunciation) (h : r.forPayment = true ∨ r.inFavour = .someOnly) :
    r.outcome ≠ some .renounced ∧
    (r.opened = true → r.hidGoods = false → r.conditionalTermOrPartial = false → r.outcome = some .acceptance) := by
  obtain ⟨o, f, p, i, c, g⟩ := r
  cases o <;> cases f <;> cases p <;> cases i <;> cases c <;> cases g <;> simp_all [Renunciation.outcome]

/-- What a person who renounced may keep of a gift or claim of a legacy, up to the disposable part.
    [RD:1942:262 art. 521] «Il rinunziante puo' tuttavia ritenere la donazione o domandare il legato a lui fatto sino alla
    concorrenza della porzione disponibile, salve le disposizioni degli articoli 551 e 552.» Those two articles (a legacy
    in place of or on account of the reserve) are not modelled. -/
def keptByRenouncer (giftOrLegacy disposable : Rat) : Rat :=
  if giftOrLegacy ≤ disposable then giftOrLegacy else disposable

inductive Defect where
  | violence | deceit | mistake
  deriving DecidableEq, Repr

/-- Whether a renunciation can be attacked on `claim`; `ended`: the day on which the violence ended or the deceit was found
    out. [RD:1942:262 art. 526] «La rinunzia all'eredita' si puo' impugnare solo se e' l'effetto di violenza o di dolo. L'azione si
    prescrive in cinque anni dal giorno in cui e' cessata la violenza o e' stato scoperto il dolo.» -/
def renunciationAttackable (d : Defect) (ended claim : Date) : Bool :=
  d != .mistake && decide (claim ≤ civilExpiry ended (.years 5))

/-- Who renounced by mistake, thinking for instance that there were only debts, is bound by it at once. -/
theorem mistake_does_not_count (ended claim : Date) : renunciationAttackable .mistake ended claim = false := rfl

/-! ## When co-heirs can divide -/

/-- Years for which an agreement of the co-heirs not to divide holds.
    [RD:1942:262 art. 713] «I coeredi possono sempre domandare la divisione.»
    [RD:1942:262 art. 1111] «Il patto di rimanere in comunione per un tempo non maggiore di dieci anni e' valido e ha effetto
    anche per gli aventi causa dai partecipanti. Se e' stato stipulato per un termine maggiore, questo si riduce a dieci
    anni.»
    Reading adopted: art. 1111 holds for heirs too, for the goods that they hold in common. The rules on co-ownership
    apply [RD:1942:262 art. 1100] «Quando la proprieta' o altro diritto reale spetta in comune a piu' persone, se il
    titolo o la legge non dispone diversamente», and [RD:1942:262 art. 732] «lo stato di comunione ereditaria» is such a
    case. The other reading is that [RD:1942:262 art. 713] «possono sempre domandare» provides otherwise and leaves no
    room for the pact; but [RD:1942:262 art. 1111] «puo' sempre domandare» stands beside the pact in one article. Art. 1116
    does not help: it carries the rules on heirs to co-owners, not the other way. For credits of the estate, which are
    no real right, the text gives no support.
    A court can end the community earlier: [RD:1942:262 art. 1111] «Se gravi circostanze lo richiedono, l'autorita'
    giudiziaria puo' ordinare lo scioglimento della comunione prima del tempo convenuto.» -/
def undividedYears (agreed : Nat) : Nat := min agreed 10

theorem undivided_at_most_ten (n : Nat) : undividedYears n ≤ 10 ∧ (undividedYears n = n ↔ n ≤ 10) := by
  unfold undividedYears; omega

/-- Whether the testator may put off the division until `until_`. `youngestMinorBorn`: birthday of the last born, when some
    of the heirs he named are minors.
    [RD:1942:262 art. 713] «Quando pero' tutti gli eredi istituiti o alcuni di essi sono minori di eta', il testatore puo' disporre
    che la divisione non abbia luogo prima che sia trascorso un anno dalla maggiore eta' dell'ultimo nato. Egli puo' anche
    disporre che la divisione dell'eredita' o di alcuni beni di essa non abbia luogo prima che sia trascorso dalla sua morte
    un termine non eccedente il quinquennio.» «Tuttavia in ambedue i casi l'autorita' giudiziaria, qualora gravi circostanze
    lo richiedano, puo', su istanza di uno o piu' coeredi, consentire che la divisione si effettui senza indugio o dopo un
    termine minore»
    [RD:1942:262 art. 2] «La maggiore eta' e' fissata al compimento del diciottesimo anno.»
    What becomes of a longer time the article does not say. -/
def testatorMayDelay (death : Date) (youngestMinorBorn : Option Date) (until_ : Date) : Bool :=
  decide (until_ ≤ death.addYears 5) ||
    (match youngestMinorBorn with
      | some b => decide (until_ ≤ b.addYears 19)
      | none => false)

/-- With a new-born heir the testator can keep the estate together for nearly nineteen years, otherwise for five. -/
theorem delay_example :
    testatorMayDelay ⟨2026, 1, 10⟩ (some ⟨2025, 12, 1⟩) ⟨2044, 12, 1⟩ = true ∧
    testatorMayDelay ⟨2026, 1, 10⟩ none ⟨2031, 1, 10⟩ = true ∧
    testatorMayDelay ⟨2026, 1, 10⟩ none ⟨2031, 1, 11⟩ = false := by decide

/-- What may stand in the way of a division. -/
structure Obstacles where
  /-- A child conceived, or somebody not yet conceived, is among those called. -/
  unbornCalled : Bool
  /-- Pending: a suit on filiation, the admission of a recognition, or the recognition of a body named as heir. -/
  statusPending : Bool
  authorisedByCourt : Bool
  /-- An heir has acquired the goods by *usucapione* through exclusive possession. -/
  acquiredByPossession : Bool
  deriving DecidableEq, Repr

/-- Whether the division can take place now.
    [RD:1942:262 art. 714] «Puo' domandarsi la divisione anche quando uno o piu' coeredi hanno goduto separatamente parte dei beni
    ereditari, salvo che si sia verificata l'usucapione per effetto di possesso esclusivo.»
    [RD:1942:262 art. 715] «Se tra i chiamati alla successione vi e' un concepito, la divisione non puo' aver luogo prima della
    nascita del medesimo. Parimenti la divisione non puo' aver luogo durante la pendenza di un giudizio sulla filiazione»,
    «L'autorita' giudiziaria puo' tuttavia autorizzare la divisione, fissando le opportune cautele. La disposizione del comma
    precedente si applica anche se tra i chiamati alla successione vi sono nascituri non concepiti.» -/
def Obstacles.divisible (o : Obstacles) : Bool :=
  !o.acquiredByPossession && (o.authorisedByCourt || (!o.unbornCalled && !o.statusPending))

/-- [RD:1942:262 art. 717] «puo' sospendere, per un periodo di tempo non eccedente i cinque anni, la divisione dell'eredita' o di
    alcuni beni, qualora l'immediata sua esecuzione possa recare notevole pregiudizio al patrimonio ereditario» -/
def courtMaySuspend (askedByCoheir gravePrejudice : Bool) (start until_ : Date) : Bool :=
  askedByCoheir && gravePrejudice && decide (until_ ≤ start.addYears 5)

/-! ## Agreements on the division -/

/-- Whether the agreement on the division needs a writing on pain of nullity.
    [RD:1942:262 art. 1350] «Devono farsi per atto pubblico o per scrittura privata, sotto pena di nullita'», «gli atti di divisione
    di beni immobili e di altri diritti reali immobiliari» -/
def writingNeededToDivide (immovables : Bool) : Bool := immovables

inductive SaleForDebts where
  | notAllowed
  | publicAuction
  /-- Among the co-heirs only and without publicity. -/
  | amongThemselves
  deriving DecidableEq, Repr

/-- How goods may be sold to pay the debts of the estate; `share` is the part of those who agree that it is necessary.
    [RD:1942:262 art. 719] «Se i coeredi aventi diritto a piu' della meta' dell'asse concordano nella necessita' della vendita per il
    pagamento dei debiti e pesi ereditari, si procede alla vendita all'incanto dei beni mobili e, se occorre, di quei beni
    immobili la cui alienazione rechi minor pregiudizio agli interessi dei condividenti. Quando concorre il consenso di
    tutte le parti, la vendita puo' seguire tra i soli condividenti e senza pubblicita', salvo che vi sia opposizione dei
    legatari o dei creditori.»
    [RD:1942:262 art. 721] «qualora non siano concordati dai condividenti, sono stabiliti dall'autorita' giudiziaria» -/
def saleForDebts (share : Rat) (allConsent opposition : Bool) : SaleForDebts :=
  if allConsent && !opposition then .amongThemselves
  else if 1 / 2 < share then .publicAuction else .notAllowed

/-- Two heirs with a half each: one alone cannot bring about the sale. -/
theorem half_is_not_enough (o : Bool) : saleForDebts (1 / 2) false o = .notAllowed := by
  cases o <;> decide +kernel

/-- What can be done with an immovable that cannot be divided conveniently.
    `largestWilling`: an heir with the largest share takes it; `severalAsk`: several ask for it together.
    [RD:1942:262 art. 720] «essi devono preferibilmente essere compresi per intero, con addebito dell'eccedenza, nella porzione di uno
    dei coeredi aventi diritto alla quota maggiore, o anche nelle porzioni di piu' coeredi, se questi ne richiedono
    congiuntamente l'attribuzione. Se nessuno dei coeredi e' a cio' disposto, si fa luogo alla vendita all'incanto.»
    [RD:1942:262 art. 718] «Ciascun coerede puo' chiedere la sua parte in natura dei beni mobili e immobili dell'eredita', salve le
    disposizioni degli articoli seguenti.» -/
inductive IndivisibleLand where
  | toHeirWithLargestShare
  | toSeveralTogether
  | auction
  deriving DecidableEq, Repr

/-- The solutions the article names; between the first two it leaves the choice open. -/
def landSolutions (largestWilling severalAsk : Bool) : List IndivisibleLand :=
  (if largestWilling then [.toHeirWithLargestShare] else []) ++
  (if severalAsk then [.toSeveralTogether] else []) ++
  (if !largestWilling && !severalAsk then [.auction] else [])

theorem auction_is_last_resort (l s : Bool) :
    IndivisibleLand.auction ∈ landSolutions l s ↔ l = false ∧ s = false := by
  cases l <;> cases s <;> decide

/-- What an heir has to receive in money (negative: to pay), for his quota of an estate worth `whole` and goods worth
    `received`. [RD:1942:262 art. 728] «L'ineguaglianza in natura nelle quote ereditarie si compensa con un equivalente in
    danaro.» -/
def moneyBalance (whole quota received : Rat) : Rat := quota * whole - received

/-- If all goods are assigned and the quotas make the whole, the payments between the heirs cancel out. -/
theorem balances_cancel (whole : Rat) (heirs : List (Rat × Rat))
    (hq : (heirs.map (·.1)).sum = 1) (hr : (heirs.map (·.2)).sum = whole) :
    (heirs.map fun h => moneyBalance whole h.1 h.2).sum = 0 := by
  have key : ∀ l : List (Rat × Rat), (l.map fun h => moneyBalance whole h.1 h.2).sum
      = (l.map (·.1)).sum * whole - (l.map (·.2)).sum := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil]; grind
    | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; unfold moneyBalance; grind
  rw [key, hq, hr]; grind

inductive Assignment where
  | byLot | byAttribution
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 729] «L'assegnazione delle porzioni eguali e' fatta mediante estrazione a sorte. Per le porzioni diseguali si
    procede mediante attribuzione. Tuttavia, rispetto a beni costituenti frazioni eguali di quote diseguali, si puo'
    procedere per estrazione a sorte.» The last sentence permits lots and does not order them; it is not modelled. The
    article does not say whether the heirs can agree on another way. -/
def assignment (equalPortions : Bool) : Assignment := if equalPortions then .byLot else .byAttribution

/-- Whether the operations can be left to a notary.
    [RD:1942:262 art. 730] «Le operazioni indicate negli articoli precedenti possono essere, col consenso di tutti i coeredi, deferite a
    un notaio. La nomina di questo, in mancanza di accordo, e' fatta con decreto» -/
def notaryMayDivide (consents : List Bool) : Bool := consents.all id

/-! ## Division by the testator -/

/-- Whether rules of the testator for forming the portions bind the heirs.
    [RD:1942:262 art. 733] «queste norme sono vincolanti per gli eredi, salvo che l'effettivo valore dei beni non corrisponda alle
    quote stabilite dal testatore» -/
def testatorRulesBind (valuesMatchQuotas : Bool) : Bool := valuesMatchQuotas

/-- Whether a division proposed by the person whom the testator named binds the heirs.
    [RD:1942:262 art. 733] «secondo la stima di persona da lui designata che non sia erede o legatario: la divisione proposta da questa
    persona non vincola gli eredi, se l'autorita' giudiziaria, su istanza di taluno di essi, la riconosce contraria alla
    volonta' del testatore o manifestamente iniqua» -/
def namedPersonBinds (heirOrLegatee foundContraryOrUnfair : Bool) : Bool := !heirOrLegatee && !foundContraryOrUnfair

inductive TestatorsDivision where
  | void
  /-- It stands, but an heir may ask for reduction against the others. -/
  | openToReduction
  | stands
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 734] «Il testatore puo' dividere i suoi beni tra gli eredi comprendendo nella divisione anche la parte non
    disponibile. Se nella divisione fatta dal testatore non sono compresi tutti i beni lasciati al tempo della morte, i beni in
    essa non compresi sono attribuiti conformemente alla legge, se non risulta una diversa volonta' del testatore.»
    [RD:1942:262 art. 735] «La divisione nella quale il testatore non abbia compreso qualcuno dei legittimari o degli eredi istituiti
    e' nulla. Il coerede che e' stato leso nella quota di riserva puo' esercitare l'azione di riduzione contro gli altri
    coeredi.» -/
def testatorsDivision (heirsToInclude included : List Nat) (reserveHarmed : Bool) : TestatorsDivision :=
  if !heirsToInclude.all included.contains then .void
  else if reserveHarmed then .openToReduction else .stands

/-- To forget an heir is worse than to give him too little. -/
theorem forgotten_heir_voids (needed inc : List Nat) (h : Bool) :
    testatorsDivision needed inc h = .void ↔ ∃ x ∈ needed, x ∉ inc := by
  unfold testatorsDivision
  cases hc : needed.all inc.contains with
  | true =>
      have : ∀ x ∈ needed, x ∈ inc := by simpa using hc
      cases h <;> simp <;> exact this
  | false =>
      have : ∃ x ∈ needed, x ∉ inc := by simpa using hc
      simpa using this

/-! ## Sale of a share of the inheritance -/

/-- A co-heir transfers his share, or part of it. -/
structure ShareSale where
  toStranger : Bool
  /-- Day of the last notice to the other heirs, with the price; `none`: they were not all given notice. -/
  lastNotice : Option Date
  deriving DecidableEq, Repr

/-- Whether another heir can step in on `today`, by pre-emption after a notice or by redemption without one.
    [RD:1942:262 art. 732] «Il coerede, che vuole alienare a un estraneo la sua quota o parte di essa, deve notificare la proposta di
    alienazione, indicandone il prezzo, agli altri coeredi, i quali hanno diritto di prelazione. Questo diritto deve essere
    esercitato nel termine di due mesi dall'ultima delle notificazioni. In mancanza della notificazione, i coeredi hanno
    diritto di riscattare la quota dall'acquirente e da ogni successivo avente causa, finche' dura lo stato di comunione
    ereditaria.» -/
def ShareSale.othersMayStepIn (s : ShareSale) (undivided : Bool) (today : Date) : Bool :=
  s.toStranger && match s.lastNotice with
    | some d => decide (today ≤ plainExpiry d (.months 2))
    | none => undivided

/-- Without a notice the buyer is never safe by the passing of time alone, only by the division. -/
theorem no_notice_no_time_limit (undivided : Bool) (today : Date) :
    (ShareSale.mk true none).othersMayStepIn undivided today = undivided := rfl

/-- Between co-heirs there is neither notice nor pre-emption. -/
theorem sale_between_heirs_free (n : Option Date) (u : Bool) (t : Date) :
    (ShareSale.mk false n).othersMayStepIn u t = false := rfl

/-- Part of the redeemed share for each of `n` heirs who redeem it, whatever their own quotas.
    [RD:1942:262 art. 732] «Se i coeredi che intendono esercitare il diritto di riscatto sono piu', la quota e' assegnata a tutti in parti
    uguali.» -/
def redeemedPart (share : Rat) (n : Nat) : Rat := share / (n : Rat)

/-- Whether an heir who has sold his portion can still attack the division for deceit or violence.
    [RD:1942:262 art. 768] «Il coerede che ha alienato la sua porzione o una parte di essa non e' piu' ammesso a impugnare la divisione per
    dolo o violenza, se l'alienazione e' seguita quando il dolo era stato scoperto o la violenza era cessata. Il coerede non
    perde il diritto di proporre l'impugnazione, se la vendita e' limitata a oggetti di facile deterioramento o di valore
    minimo in rapporto alla quota.» -/
def mayStillAttackDivision (soldAfterDiscoveryOrEnd onlyPerishableOrMinimal : Bool) : Bool :=
  !soldAfterDiscoveryOrEnd || onlyPerishableOrMinimal

end ItalianLaw.Family.SuccessionAgreements
