import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Civil.ContractForm

/-!
# Superficies, emphyteusis, usufruct, use and habitation

How long these rights can last, which clauses of the title stand, who may pass them on, who pays for repairs and charges,
what is due at the end. The form of the contracts is decided by `ContractForm.writingRequired` (art. 1350): see
`form_of_real_rights`. Two later laws take precedence over the Civil Code for the *enfiteusi*: L. 22 July 1966, n. 607
and L. 18 December 1970, n. 1138.

    COVERS RD:1942:262 952-1026
    LEFT OUT RD:1942:262 959: the emphyteuta has the rights of an owner on fruits, treasure and subsoil
    LEFT OUT RD:1942:262 974: creditors in the suit for devolution
    LEFT OUT RD:1942:262 978: the usufruct arises by law, by will of man or by usucapion; no limits
    LEFT OUT RD:1942:262 981, 982, 983, 984: enjoyment, possession, accessions and division of the fruits of the last year
    LEFT OUT RD:1942:262 987, 988, 989, 990, 991, 992, 993, 994: mines, treasure, woods, trees, nurseries and herds
    LEFT OUT RD:1942:262 996, 997, 998: state in which worn things, plants and stock are given back; no term or fixed amount
    LEFT OUT RD:1942:262 1000: collection of capital under usufruct
    LEFT OUT RD:1942:262 1003: what is done with the goods when no guarantee is given
    LEFT OUT RD:1942:262 1007: extends artt. 1005 and 1006 to the partial ruin of an accessory building
    LEFT OUT RD:1942:262 1012, 1013: reporting of encroachments and costs of suits
    LEFT OUT RD:1942:262 1016, 1017, 1018, 1019, 1020: on what the usufruct goes on after loss, insurance or expropriation
    LEFT OUT RD:1942:262 1350: only the numbers on these rights are quoted; the whole list is in ContractForm
    LEFT OUT L:1966:607 1: greatest rent, by land-register income of 1939, declared partly unconstitutional
    LEFT OUT L:1970:1138 9: only the sum is used; how the rent is found is in artt. 1, 2, 5 and 6 of the law
-/

namespace ItalianLaw.Civil.RealRights

open ItalianLaw.Core

/-! ## Form -/

/-- Contracts on these rights over immovables are void unless in writing.
    [RD:1942:262 art. 1350] «2) i contratti che costituiscono, modificano o trasferiscono il diritto di usufrutto su
    beni immobili, il diritto di superficie, il diritto del concedente e dell'enfiteuta», «il diritto di uso su beni
    immobili e il diritto di abitazione; 5) gli atti di rinunzia ai diritti indicati dai numeri precedenti; 6) i
    contratti di affrancazione del fondo enfiteutico» -/
theorem form_of_real_rights :
    ContractForm.voidForForm .usufructSurfaceEmphyteusis .oral = some true ∧
    ContractForm.voidForForm .easementUseHabitation .oral = some true ∧
    ContractForm.voidForForm .waiverOfThose .oral = some true ∧
    ContractForm.voidForForm .redemptionOfEmphyteusis .oral = some true := by decide

/-! ## Superficies -/

inductive OnTheLand where
  | buildingAbove
  | buildingBelow
  | plantings
  deriving DecidableEq, Repr

/-- Whether its ownership may be created or transferred apart from that of the ground.
    [RD:1942:262 art. 952] «puo' alienare la proprieta' della costruzione gia' esistente, separatamente dalla proprieta'
    del suolo»
    [RD:1942:262 art. 955] «Le disposizioni precedenti si applicano anche nel caso in cui e' concesso il diritto di fare
    e mantenere costruzioni al disotto del suolo altrui.»
    [RD:1942:262 art. 956] «Non puo' essere costituita o trasferita la proprieta' delle piantagioni separatamente dalla
    proprieta' del suolo.» -/
def separateOwnership : OnTheLand → Bool
  | .buildingAbove | .buildingBelow => true
  | .plantings => false

/-- Whether the building belongs to the owner of the ground on `today`, for a right with this last day (`none`: no term
    was set, and artt. 952 and 953 name no other end).
    [RD:1942:262 art. 953] «allo scadere del termine il diritto di superficie si estingue e il proprietario del suolo
    diventa proprietario della costruzione» -/
def buildingFellToGround (lastDay : Option Date) (today : Date) : Bool :=
  lastDay.any fun d => decide (d < today)

/-- Whether the right outlives the building.
    [RD:1942:262 art. 954] «Il perimento della costruzione non importa, salvo patto contrario, l'estinzione del diritto
    di superficie.» -/
def outlivesBuilding (contraryPact : Bool) : Bool := !contraryPact

/-- Last day on which the right to make the building can first be used. The article speaks of the right to build only,
    not of the ownership of a building already made.
    [RD:1942:262 art. 954] «Il diritto di fare la costruzione sul suolo altrui si estingue per prescrizione per effetto
    del non uso protratto per venti anni.» -/
def buildBy (unusedSince : Date) : Date := civilExpiry unusedSince (.years 20)

/-- Last day of a lease of the building when the superficies ends because its term expired. `yearEnds`: end of the year
    in course at that time; the article does not say from when that year is counted.
    [RD:1942:262 art. 954] «I contratti di locazione, che hanno per oggetto la costruzione, non durano se non per l'anno
    in corso alla scadenza del termine.» -/
def leaseOfBuildingEnds (agreedEnd yearEnds : Date) : Date := if agreedEnd ≤ yearEnds then agreedEnd else yearEnds

/-- What weighs on the property when the term expires. -/
inductive Burden where
  /-- Real right granted by the holder of the superficies, other than a mortgage. -/
  | grantedByHolder
  /-- Mortgage on the superficies; `payment`: the holder is entitled to a payment. -/
  | mortgageOnHolder (payment : Bool)
  /-- Burden on the ground, other than a mortgage. -/
  | onGround
  | mortgageOnGround
  deriving DecidableEq, Repr

inductive Fate where
  | extinguished
  | movesToPayment
  | extendsToBuilding
  | staysOnGround
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 954] «L'estinzione del diritto di superficie per scadenza del termine importa l'estinzione dei
    diritti reali imposti dal superficiario. I diritti gravanti sul suolo si estendono alla costruzione, salvo, per le
    ipoteche, il disposto del primo comma dell'art. 2816.»
    [RD:1942:262 art. 2816] «Le ipoteche che hanno per oggetto il diritto di superficie si estinguono nel caso di
    devoluzione della superficie al proprietario del suolo per decorso del termine. Se pero' il superficiario ha diritto
    a un corrispettivo, le ipoteche iscritte contro di lui si risolvono sul corrispettivo medesimo. Le ipoteche iscritte
    contro il proprietario del suolo non si estendono alla superficie.» -/
def Burden.atExpiry : Burden → Fate
  | .grantedByHolder => .extinguished
  | .mortgageOnHolder payment => if payment then .movesToPayment else .extinguished
  | .onGround => .extendsToBuilding
  | .mortgageOnGround => .staysOnGround

/-! ## Emphyteusis -/

/-- Whether the title may depart from this paragraph of an article on the *enfiteusi*.
    [RD:1942:262 art. 957] «L'enfiteusi, salvo che il titolo disponga altrimenti, e' regolata dalle norme contenute
    negli articoli seguenti. Il titolo non puo' tuttavia derogare alle norme contenute negli articoli 958, secondo
    comma, 961, secondo comma, 962, 965, 968, 971 e 973.»
    What is said below on the *enfiteusi* holds, for the other articles, only where the title is silent.
    FINDING, in the wording only: art. 957 still names art. 962, of which only [RD:1942:262 art. 962] «ARTICOLO
    ABROGATO» is left. The pre-emption of the grantor is gone too: [RD:1942:262 art. 966] «ARTICOLO ABROGATO». -/
def titleMayDepart (article paragraph : Nat) : Bool :=
  !([(958, 2), (961, 2)].contains (article, paragraph) || [962, 965, 968, 971, 973].contains article)

/-- Whether the agreed length stands, in years (`none`: perpetual). What becomes of a shorter one the article does not
    say.
    [RD:1942:262 art. 958] «L'enfiteusi puo' essere perpetua o a tempo. L'enfiteusi temporanea non puo' essere
    costituita per una durata inferiore ai venti anni.» -/
def emphyteusisTermStands (years : Option Nat) : Bool := years.all (decide <| 20 ≤ ·)

theorem emphyteusis_term (n : Nat) :
    (emphyteusisTermStands (some n) = true ↔ 20 ≤ n) ∧ emphyteusisTermStands none = true ∧
    titleMayDepart 958 2 = false := by simp [emphyteusisTermStands, titleMayDepart]

/-- Whether a clause that forbids the emphyteuta to dispose of the right stands as written. `years`: length of the ban
    (`none`: without limit). For a longer ban the article does not say whether it is reduced or void.
    [RD:1942:262 art. 965] «L'enfiteuta puo' disporre del proprio diritto, sia per atto tra vivi, sia per atto di ultima
    volonta'.» «Nell'atto costitutivo puo' essere vietato all'enfiteuta di disporre per atto tra vivi, in tutto o in
    parte, del proprio diritto, per un tempo non maggiore di venti anni.» -/
def disposalBanStands (inTheFoundingDeed coversWills : Bool) (years : Option Nat) : Bool :=
  inTheFoundingDeed && !coversWills && years.any (decide <| · ≤ 20)

/-- What the grantor may ask for because the right is sold, whatever sum was agreed: nothing.
    [RD:1942:262 art. 965] «Per l'alienazione del diritto dell'enfiteuta non e' dovuta alcuna prestazione al
    concedente.» By art. 957 the title cannot provide otherwise (`titleMayDepart`). -/
def paymentOnSale (_agreed : NatCents) : NatCents := 0

/-- Whether an emphyteuta who sold is freed from the duties towards the grantor.
    [RD:1942:262 art. 965] «Nel caso di alienazione compiuta contro tale divieto, l'enfiteuta non e' liberato dai suoi
    obblighi verso il concedente ed e' tenuto a questi solidalmente con l'acquirente.»
    [RD:1942:262 art. 967] «il nuovo enfiteuta e' obbligato solidalmente col precedente al pagamento dei canoni non
    soddisfatti. Il precedente enfiteuta non e' liberato dai suoi obblighi, prima che sia stato notificato l'atto di
    acquisto al concedente.»
    Reading adopted: after the notice a seller who broke no ban is freed; the words say only «prima che», and could also
    be read as leaving open what follows. For rents already unpaid art. 967 keeps both bound. -/
def sellerFreed (againstBan notified : Bool) : Bool := !againstBan && notified

/-- Whether who bought the right of the grantor can demand performance.
    [RD:1942:262 art. 967] «l'acquirente non puo' pretendere l'adempimento degli obblighi dell'enfiteuta prima che a
    questo sia stata notificata l'alienazione» -/
def newGrantorCanDemand (notified : Bool) : Bool := notified

/-- [RD:1942:262 art. 968] «La subenfiteusi non e' ammessa.» No clause can allow it: art. 957. -/
def subEmphyteusisAllowed (_clause : Bool) : Bool := false

/-- What one of several emphyteutas or heirs owes of the rent. `divided`: the community has ended and the land is
    enjoyed separately; `portion`: value of this one's portion over the whole.
    [RD:1942:262 art. 961] «L'obbligo del pagamento del canone grava solidalmente su tutti i coenfiteuti e sugli eredi
    dell'enfiteuta finche' dura la comunione. Nel caso in cui segua la divisione e il fondo venga goduto separatamente
    dagli enfiteuti o dagli eredi, ciascuno risponde per gli obblighi inerenti all'enfiteusi proporzionalmente al valore
    della sua porzione.» The title may change the first rule, not the second (art. 957). -/
def rentOwedByOne (divided : Bool) (rent portion : Rat) : Rat := if divided then rent * portion else rent

/-- What the title can put on the grantor of the yearly taxes and other burdens.
    [RD:1942:262 art. 964] «Le imposte e gli altri pesi che gravano sul fondo sono a carico dell'enfiteuta, salve le
    disposizioni delle leggi speciali. Se in virtu' del titolo costitutivo sono a carico del concedente, tale obbligo
    non puo' eccedere l'ammontare del canone.» -/
def grantorsTaxes (byTitle : Bool) (taxes rent : NatCents) : NatCents := if byTitle then min taxes rent else 0

/-- The grantor never pays more than the rent brings in, and the rest stays with the emphyteuta. -/
theorem grantor_capped (b : Bool) (t r : NatCents) :
    grantorsTaxes b t r ≤ r ∧ grantorsTaxes b t r + (t - grantorsTaxes b t r) = t := by
  unfold grantorsTaxes NatCents; split <;> omega

inductive AfterLoss where
  /-- The *enfiteusi* ends. -/
  | ended
  /-- According to the circumstances a fair reduction of the rent, or giving the right up. -/
  | reductionOrWaiver
  | nothing
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 963] «Quando il fondo enfiteutico perisce interamente, l'enfiteusi si estingue. Se e' perita una
    parte notevole del fondo e il canone risulta sproporzionato al valore della parte residua, l'enfiteuta, secondo le
    circostanze, puo' chiedere una congrua riduzione del canone, o rinunziare al suo diritto, restituendo il fondo al
    concedente, salvo il diritto al rimborso dei miglioramenti sulla parte residua. La domanda di riduzione del canone e
    la rinunzia al diritto non sono ammesse, decorso un anno dall'avvenuto perimento.»
    [RD:1942:262 art. 960] «L'enfiteuta non puo' pretendere remissione o riduzione del canone per qualunque insolita
    sterilita' del fondo o perdita di frutti.» -/
def afterLoss (whole notablePart rentOutOfProportion : Bool) (lost claim : Date) : AfterLoss :=
  if whole then .ended
  else if notablePart && rentOutOfProportion && decide (claim ≤ plainExpiry lost (.years 1)) then .reductionOrWaiver
  else .nothing

/-- [RD:1942:262 art. 970] «Il diritto dell'enfiteuta si prescrive per effetto del non uso protratto per venti anni.» -/
def emphyteusisUseBy (unusedSince : Date) : Date := civilExpiry unusedSince (.years 20)

/-- From when the grantor may ask for a deed that recognises the right; `twentiethYearEnds`: the article does not say
    from when the twenty years are counted.
    [RD:1942:262 art. 969] «Il concedente puo' richiedere la ricognizione del proprio diritto da chi si trova nel
    possesso del fondo enfiteutico, un anno prima del compimento del ventennio.» -/
def mayAskRecognition (twentiethYearEnds today : Date) : Bool := decide (twentiethYearEnds ≤ today.addYears 1)

/-! ### Redemption (*affrancazione*) and devolution -/

/-- Sum with which the land is freed, for this yearly rent.
    [L:1970:1138 art. 9] «L'affrancazione del fondo si opera in ogni caso, anche quando si tratti di enfiteusi urbane o
    edificatorie, mediante il pagamento di una somma pari a 15 volte l'ammontare del canone.»
    Which rent is multiplied is an input: the Constitutional Court wants it kept up to date,
    [L:1966:607 art. 1] «mediante l'applicazione di coefficienti di maggiorazione idonei a mantenerne adeguata, con una
    ragionevole approssimazione, la corrispondenza con la effettiva realta' economica», and the texts fix no
    coefficients. -/
def redemptionSum (rent : NatCents) : NatCents := 15 * rent

/-- Whether `sum` is the rent capitalised at the legal interest `rate`.
    [RD:1942:262 art. 971] «L'affrancazione si opera mediante il pagamento di una somma risultante dalla
    capitalizzazione del canone annuo sulla base dell'interesse legale. Le modalita' sono stabilite da leggi speciali.»
    -/
def isCapitalised (sum rent : NatCents) (rate : BasisPoints) : Prop := sum * rate = rent * 10000

/-- FINDING: the Code still prints a sum that the later law has replaced. Fifteen times the rent is never the rent
    capitalised at a rate in whole hundredths of a percent; it would take a legal interest of 6.666… %. The later law names
    only the first three paragraphs of art. 971 when it repeals, [L:1970:1138 art. 10] «Sono abrogati l'articolo 966 ed il
    primo, secondo e terzo comma dell'articolo 971», so the paragraph on the sum was left in print. It is no open conflict:
    the fifteen rents hold [L:1970:1138 art. 9] «in ogni caso», and [L:1970:1138 art. 13] «Sono abrogate tutte le
    disposizioni incompatibili con la presente legge.» -/
theorem code_and_law_disagree (rent : NatCents) (rate : BasisPoints) (h : 0 < rent) :
    ¬ isCapitalised (redemptionSum rent) rent rate := by
  unfold isCapitalised redemptionSum
  intro e
  have e' : rent * (15 * rate) = rent * 10000 := by rw [← e]; simp only [Nat.mul_left_comm, Nat.mul_assoc]
  have := Nat.eq_of_mul_eq_mul_left h e'
  omega

/-- What the grantor may do against the emphyteuta. -/
inductive GrantorAct where
  | demandsDevolution
  | invokesTerminationClause
  deriving DecidableEq, Repr

/-- Whether the emphyteuta can still redeem the land.
    [RD:1942:262 art. 973] «La dichiarazione del concedente di valersi della clausola risolutiva espressa non impedisce
    l'esercizio del diritto di affrancazione»
    [L:1970:1138 art. 10] «Le domande di riscatto e di devoluzione esercitate dal concedente a norma dell'articolo 972
    del codice civile non precludono in nessun caso all'enfiteuta il diritto di affrancazione.» Art. 973 binds the
    title. -/
def stillRedeemable : GrantorAct → Bool
  | .demandsDevolution | .invokesTerminationClause => true

/-- Who may redeem, and how much, where there are several.
    [RD:1942:262 art. 971] «Se piu' sono gli enfiteuti, l'affrancazione puo' promuoversi anche da uno solo di essi, ma
    per la totalita'. In questo caso l'affrancante subentra nei diritti del concedente verso gli altri enfiteuti, salva,
    a favore di questi, una riduzione proporzionale del canone. Se piu' sono i concedenti, l'affrancazione puo'
    effettuarsi per la quota che spetta a ciascun concedente.» -/
def partialRedemption (severalGrantors : Bool) : Bool := severalGrantors

/-- Whether the grantor's claim that the land be given back can succeed.
    [RD:1942:262 art. 972] «Il concedente puo' chiedere la devoluzione del fondo enfiteutico: 1) se l'enfiteuta
    deteriora il fondo o non adempie all'obbligo di migliorarlo; 2) se l'enfiteuta e' in mora nel pagamento di due
    annualita' di canone. La devoluzione non ha luogo se l'enfiteuta ha effettuato il pagamento dei canoni maturati
    prima che sia intervenuta nel giudizio sentenza, ancorche' di primo grado, che abbia accolto la domanda.»
    `none`: he deteriorates the land or does not improve it, and has paid. The last sentence has no limit to the second
    ground; but without such a limit the first ground would never serve against somebody who pays. The text does not decide.
    The title may provide otherwise (art. 957 does not name art. 972). -/
def devolution (deterioratesOrFailsToImprove : Bool) (yearsUnpaid : Nat) (paidBeforeJudgment : Bool) : Option Bool :=
  if deterioratesOrFailsToImprove then (if paidBeforeJudgment then none else some true)
  else some (decide (2 ≤ yearsUnpaid) && !paidBeforeJudgment)

theorem one_unpaid_year_is_not_enough (p : Bool) :
    devolution false 1 p = some false ∧ devolution false 2 false = some true ∧ devolution false 2 true = some false := by
  cases p <;> decide

/-! ## Usufruct: length and transfer -/

inductive Holder where
  /-- `died`: day of death, if known. -/
  | person (died : Option Date)
  | legalPerson
  deriving DecidableEq, Repr

private def earlier (a : Date) : Option Date → Date
  | none => a
  | some b => if a ≤ b then a else b

/-- Last day of a usufruct created on `start` with this agreed last day; `none`: no end is known yet.
    [RD:1942:262 art. 979] «La durata dell'usufrutto non puo' eccedere la vita dell'usufruttuario. L'usufrutto
    costituito a favore di una persona giuridica non puo' durare piu' di trent'anni.»
    Not here: the other ends (`Ends`), and a usufruct that was assigned, for which `Holder` is not defined by the
    article. -/
def usufructEnd (start : Date) (h : Holder) (agreed : Option Date) : Option Date :=
  match h with
  | .person none => agreed
  | .person (some d) => some (earlier d agreed)
  | .legalPerson => some (earlier (plainExpiry start (.years 30)) agreed)

theorem earlier_le (a : Date) (b : Option Date) : earlier a b ≤ a := by
  cases b with
  | none => exact Date.le_refl a
  | some b =>
    unfold earlier
    by_cases h : a ≤ b
    · simp only [h, ite_true]; exact Date.le_refl a
    · simp only [h, ite_false]
      have : ¬ a.toEpochDays ≤ b.toEpochDays := h
      show b.toEpochDays ≤ a.toEpochDays
      omega

/-- No term, however long, carries the usufruct beyond the life of a person or thirty years for a legal person. -/
theorem usufruct_never_longer (s d : Date) (agreed : Option Date) :
    (∃ e, usufructEnd s (.person (some d)) agreed = some e ∧ e ≤ d) ∧
    (∃ e, usufructEnd s .legalPerson agreed = some e ∧ e ≤ plainExpiry s (.years 30)) :=
  ⟨⟨_, rfl, earlier_le _ _⟩, ⟨_, rfl, earlier_le _ _⟩⟩

inductive RealRight where
  | usufruct
  | use
  | habitation
  deriving DecidableEq, Repr

/-- Whether the holder may assign the right. For use and habitation the article names no exception; whether the title
    can make one it does not say.
    [RD:1942:262 art. 980] «L'usufruttuario puo' cedere il proprio diritto per un certo tempo o per tutta la sua durata,
    se cio' non e' vietato dal titolo costitutivo.»
    [RD:1942:262 art. 1024] «I diritti di uso e di abitazione non si possono cedere o dare in locazione.» -/
def mayAssign (forbiddenByTitle : Bool) : RealRight → Bool
  | .usufruct => !forbiddenByTitle
  | .use | .habitation => false

/-- Whether the holder may let the thing. For the usufruct art. 999 takes such leases for granted.
    [RD:1942:262 art. 1024] «non si possono cedere o dare in locazione»
    [RD:1942:262 art. 999] «Le locazioni concluse dall'usufruttuario» -/
def mayLet : RealRight → Bool
  | .usufruct => true
  | .use | .habitation => false

/-- Whether the assignor answers to the owner together with the assignee.
    [RD:1942:262 art. 980] «La cessione dev'essere notificata al proprietario; finche' non sia stata notificata,
    l'usufruttuario e' solidalmente obbligato con il cessionario verso il proprietario.» -/
def assignorStillBound (notified : Bool) : Bool := !notified

/-- How else a usufruct ends.
    [RD:1942:262 art. 1014] «1) per prescrizione per effetto del non uso durato per venti anni; 2) per la riunione
    dell'usufrutto e della proprieta' nella stessa persona; 3) per il totale perimento della cosa su cui e' costituito»
    [RD:1942:262 art. 1015] «L'usufrutto puo' anche cessare per l'abuso che faccia l'usufruttuario del suo diritto
    alienando i beni o deteriorandoli o lasciandoli andare in perimento per mancanza di ordinarie riparazioni.»
    An abuse may also lead to milder measures: [RD:1942:262 art. 1015] «L'autorita' giudiziaria puo', secondo le
    circostanze, ordinare che l'usufruttuario dia garanzia». The twenty years: `Limitation.Right.nonUseOfUsufruct`. -/
structure Ends where
  unusedForTwentyYears : Bool
  sameOwner : Bool
  thingWhollyLost : Bool
  /-- The court ends it for abuse. -/
  endedForAbuse : Finding

/-- `none`: abuse is alleged and not yet decided. -/
def Ends.extinct (e : Ends) : Option Bool :=
  if e.unusedForTwentyYears || e.sameOwner || e.thingWhollyLost then some true else e.endedForAbuse.decide true false

/-! ## Leases granted by a usufructuary or an emphyteuta -/

/-- Lease running when the usufruct ends. -/
structure RunningLease where
  agreedEnd : Date
  /-- By public deed, or by private writing with a certain earlier date. -/
  proven : Bool
  /-- End of the year in course or, for farm land whose main crop takes two or three years, of the two or three years.
      -/
  periodEnds : Date

/-- Last day of the lease after the usufruct ended on `ended`. `byTerm`: because its agreed term expired.
    [RD:1942:262 art. 999] «Le locazioni concluse dall'usufruttuario, in corso al tempo della cessazione dell'usufrutto,
    purche' constino da atto pubblico o da scrittura privata di data certa anteriore, continuano per la durata
    stabilita, ma non oltre il quinquennio dalla cessazione dell'usufrutto. Se la cessazione dell'usufrutto avviene per
    la scadenza del termine stabilito, le locazioni non durano in ogni caso se non per l'anno, e, trattandosi di fondi
    rustici dei quali il principale raccolto e' biennale o triennale, se non per il biennio o triennio che si trova in
    corso al tempo in cui cessa l'usufrutto.»
    [RD:1942:262 art. 976] «Per le locazioni concluse dall'enfiteuta si applicano le norme dell'art. 999.»
    Without such a document the article grants no continuation: the lease ends with the right. Not here: whether the
    owner may keep the tenant all the same, and whether the least terms of `Leases` and `FarmLeases` bind the owner;
    art. 999 is silent on both. -/
def RunningLease.lastDay (l : RunningLease) (ended : Date) (byTerm : Bool) : Date :=
  if !l.proven then ended
  else
    let upTo := earlier (plainExpiry ended (.years 5)) (some l.agreedEnd)
    if byTerm then earlier upTo (some l.periodEnds) else upTo

/-- A tenant with a document has at most five years, and at most what was agreed. -/
theorem tenant_at_most_five_years (l : RunningLease) (e : Date) (b : Bool) (h : l.proven = true) :
    l.lastDay e b ≤ plainExpiry e (.years 5) := by
  have h1 := earlier_le (plainExpiry e (.years 5)) (some l.agreedEnd)
  cases b
  · simpa [RunningLease.lastDay, h] using h1
  · simpa [RunningLease.lastDay, h] using Date.le_trans (earlier_le _ (some l.periodEnds)) h1

/-- The same lease of nine years ends sooner when the usufruct had a term than when the usufructuary dies. -/
theorem term_is_worse_for_the_tenant :
    let l : RunningLease := ⟨⟨2034, 12, 31⟩, true, ⟨2026, 12, 31⟩⟩
    l.lastDay ⟨2026, 6, 30⟩ false = ⟨2031, 6, 30⟩ ∧ l.lastDay ⟨2026, 6, 30⟩ true = ⟨2026, 12, 31⟩ := by decide

/-! ## Improvements and things used up -/

/-- What is due for improvements at the end.
    [RD:1942:262 art. 975] «Quando cessa l'enfiteusi, all'enfiteuta spetta il rimborso dei miglioramenti nella misura
    dell'aumento di valore conseguito dal fondo per effetto dei miglioramenti stessi, quali sono accertati al tempo
    della riconsegna.» The title may provide otherwise (art. 957). Not here: additions that can be taken away, for which the
    grantor who keeps them pays their value, and the right to hold the land until paid. -/
def emphyteutaImprovements (_spent increase : NatCents) : NatCents := increase

/-- [RD:1942:262 art. 985] «L'usufruttuario ha diritto a un'indennita' per i miglioramenti che sussistono al momento
    della restituzione della cosa. L'indennita' si deve corrispondere nella minor somma tra l'importo della spesa e
    l'aumento di valore conseguito dalla cosa per effetto dei miglioramenti.»
    The court may let it be paid by instalments against a guarantee.
    The like for additions that the owner keeps: [RD:1942:262 art. 986] «Egli ha diritto di toglierle alla fine
    dell'usufrutto, qualora cio' possa farsi senza nocumento della cosa, salvo che il proprietario preferisca ritenere
    le addizioni stesse. In questo caso deve essere corrisposta all'usufruttuario un'indennita' pari alla minor somma
    tra l'importo della spesa e il valore delle addizioni al tempo della riconsegna.» -/
def usufructuaryImprovements (spent increase : NatCents) : NatCents := min spent increase

/-- For the same works a usufructuary never gets more than an emphyteuta, and less when the value rose by more than was
    spent. -/
theorem usufructuary_gets_less (s i : NatCents) :
    usufructuaryImprovements s i ≤ emphyteutaImprovements s i ∧
    (usufructuaryImprovements s i < emphyteutaImprovements s i ↔ s < i) := by
  unfold usufructuaryImprovements emphyteutaImprovements NatCents; omega

/-- What is owed at the end for things that are used up. -/
inductive UsedUp where
  | money (sum : NatCents)
  /-- At the choice of the usufructuary: this value, or as many things of equal quality. -/
  | moneyOrKind (sum : NatCents)
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 995] «ha l'obbligo di pagarne il valore al termine dell'usufrutto secondo la stima convenuta.
    Mancando la stima, e' in facolta' dell'usufruttuario di pagare le cose secondo il valore che hanno al tempo in cui
    finisce l'usufrutto o di restituirne altre in eguale qualita' e quantita'.»
    [RD:1942:262 art. 1001] «L'usufruttuario deve restituire le cose che formano oggetto del suo diritto, al termine
    dell'usufrutto, salvo quanto e' disposto dall'art. 995.» -/
def usedUpDue (agreedEstimate : Option NatCents) (valueAtEnd : NatCents) : UsedUp :=
  match agreedEstimate with
  | some e => .money e
  | none => .moneyOrKind valueAtEnd

/-! ## Inventory and guarantee -/

inductive Origin where
  /-- Statutory usufruct of parents on the goods of their minor children. -/
  | parents
  /-- Kept by the seller or the donor. -/
  | reservedBySellerOrDonor
  /-- Assigned by a seller or donor who had kept it. -/
  | assignedBySellerOrDonor
  | other
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1002] «L'usufruttuario deve inoltre dare idonea garanzia. Dalla prestazione della garanzia sono
    dispensati i genitori che hanno l'usufrutto legale sui beni dei loro figli minori. Sono anche dispensati il
    venditore e il donante con riserva d'usufrutto; ma, qualora questi cedano l'usufrutto, il cessionario e' tenuto a
    prestare garanzia.» -/
def guaranteeDue : Origin → Bool
  | .parents | .reservedBySellerOrDonor => false
  | .assignedBySellerOrDonor | .other => true

/-- Whether the usufructuary can have the goods handed over. `dispensed`: from the inventory; the article speaks of such
    a dispensation without saying who grants it.
    [RD:1942:262 art. 1002] «Quando l'usufruttuario e' dispensato dal fare l'inventario, questo puo' essere richiesto
    dal proprietario a sue spese.» «L'usufruttuario non puo' conseguire il possesso dei beni prima di avere adempiuto
    agli obblighi su indicati.» -/
def possessionDue (o : Origin) (inventoryMade dispensed guaranteeGiven : Bool) : Bool :=
  (inventoryMade || dispensed) && (guaranteeGiven || !guaranteeDue o)

/-! ## Repairs and charges -/

inductive Cost where
  | ordinaryUpkeep
  /-- `neglect`: made necessary by failure to do the ordinary upkeep. -/
  | extraordinaryRepair (neglect : Bool)
  /-- Taxes, ground rents and other burdens on the income. -/
  | yearlyCharge
  /-- Charges laid on the ownership during the usufruct. -/
  | chargeOnOwnership
  deriving DecidableEq, Repr

inductive Bearer where
  | usufructuary
  | owner
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1004] «Le spese e, in genere, gli oneri relativi alla custodia, amministrazione e manutenzione
    ordinaria della cosa sono a carico dell'usufruttuario. Sono pure a suo carico le riparazioni straordinarie rese
    necessarie dall'inadempimento degli obblighi di ordinaria manutenzione.»
    [RD:1942:262 art. 1005] «Le riparazioni straordinarie sono a carico del proprietario. Riparazioni straordinarie sono
    quelle necessarie ad assicurare la stabilita' dei muri maestri e delle volte, la sostituzione delle travi, il
    rinnovamento, per intero o per una parte notevole, dei tetti, solai, scale, argini, acquedotti, muri di sostegno o
    di cinta.»
    [RD:1942:262 art. 1008] «L'usufruttuario e' tenuto, per la durata del suo diritto, ai carichi annuali, come le
    imposte, i canoni, le rendite fondiarie e gli altri pesi che gravano sul reddito.»
    [RD:1942:262 art. 1009] «Al pagamento dei carichi imposti sulla proprieta' durante l'usufrutto, salvo diverse
    disposizioni di legge, e' tenuto il proprietario»
    Whether the parties can share these costs otherwise the articles do not say. -/
def Cost.bearer : Cost → Bearer
  | .ordinaryUpkeep | .extraordinaryRepair true | .yearlyCharge => .usufructuary
  | .extraordinaryRepair false | .chargeOnOwnership => .owner

/-- Yearly interest between the two on a sum that falls on the owner. `advancedBy`: who paid it first.
    [RD:1942:262 art. 1005] «L'usufruttuario deve corrispondere al proprietario, durante l'usufrutto, l'interesse delle
    somme spese per le riparazioni straordinarie.»
    [RD:1942:262 art. 1006] «Se il proprietario rifiuta di eseguire le riparazioni poste a suo carico o ne ritarda
    l'esecuzione senza giusto motivo, e' in facolta' dell'usufruttuario di farle eseguire a proprie spese. Le spese
    devono essere rimborsate alla fine dell'usufrutto senza interesse.»
    [RD:1942:262 art. 1009] «l'usufruttuario gli deve corrispondere l'interesse della somma pagata. Se l'usufruttuario
    ne anticipa il pagamento, ha diritto di essere rimborsato del capitale alla fine dell'usufrutto.»
    [RD:1942:262 art. 1010] «e' in facolta' dell'usufruttuario di fornire la somma occorrente, che gli deve essere
    rimborsata senza interesse alla fine dell'usufrutto»
    Result: interest that the usufructuary owes the owner, rounded down to the cent, which the articles do not order; the
    owner never owes any. -/
def interestToOwner (advancedBy : Bearer) (sum : NatCents) (rate : BasisPoints) : NatCents :=
  match advancedBy with
  | .owner => applyBpsFloor sum rate
  | .usufructuary => 0

/-- Whether the usufructuary who paid may keep the thing until refunded. `refused`: the owner refused the repairs, or put
    them off without a good reason; without that art. 1006 gives no refund and no right to keep. For the charges on the
    ownership art. 1011 asks for nothing of the kind.
    [RD:1942:262 art. 1006] «A garanzia del rimborso l'usufruttuario ha diritto di ritenere l'immobile riparato.»
    [RD:1942:262 art. 1011] «l'usufruttuario ha diritto di ritenzione sui beni che sono in suo possesso fino alla
    concorrenza della somma a lui dovuta»
    [RD:1942:262 art. 1010] «salvo ricorso all'autorita' giudiziaria in caso di dissenso» concerns only the sale of
    goods to pay the debts of an estate. -/
def mayRetain (c : Cost) (advancedBy : Bearer) (refused : Bool) : Bool :=
  c.bearer == .owner && advancedBy == .usufructuary && (c == .chargeOnOwnership || refused)

/-! ## Use and habitation -/

/-- Who counts when the needs of the family are measured.
    [RD:1942:262 art. 1021] «per quanto occorre ai bisogni suoi e della sua famiglia»
    [RD:1942:262 art. 1022] «limitatamente ai bisogni suoi e della sua famiglia» -/
inductive Member where
  | childBornLater
  | adoptedOrRecognisedLater
  /-- `lodged`: lives with the holder in order to serve the holder or the family. -/
  | servant (lodged : Bool)
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1023] «Nella famiglia si comprendono anche i figli nati dopo che e' cominciato il diritto d'uso o
    d'abitazione», «Si comprendono inoltre i figli adottivi e i figli riconosciuti, anche se l'adozione o il
    riconoscimento sono seguiti dopo che il diritto era gia' sorto.» «Si comprendono infine le persone che convivono con
    il titolare del diritto per prestare a lui o alla sua famiglia i loro servizi.» -/
def Member.counts : Member → Bool
  | .childBornLater | .adoptedOrRecognisedLater => true
  | .servant lodged => lodged

/-- Part of the costs of cultivation, ordinary repairs and taxes borne by the holder who enjoys `part` of the whole.
    [RD:1942:262 art. 1025] «Chi ha l'uso di un fondo e ne raccoglie tutti i frutti o chi ha il diritto di abitazione e
    occupa tutta la casa e' tenuto alle spese di coltura, alle riparazioni ordinarie e al pagamento dei tributi come
    l'usufruttuario. Se non raccoglie che una parte dei frutti o non occupa che una parte della casa, contribuisce in
    proporzione di cio' che gode.» -/
def usersShare (costs part : Rat) : Rat := costs * part

/-- Whether a rule on the usufruct reaches use and habitation: yes, unless it is incompatible, which is for the reader
    to judge.
    [RD:1942:262 art. 1026] «Le disposizioni relative all'usufrutto si applicano, in quanto compatibili, all'uso e
    all'abitazione.» -/
def usufructRuleApplies (compatible : Finding) : Option Bool := compatible.decide true false

/-- An *enfiteusi* granted by a legal person follows the same articles.
    [RD:1942:262 art. 977] «si applicano anche alle enfiteusi costituite dalle persone giuridiche, salvo che sia
    disposto diversamente dalle leggi speciali» -/
def sameRulesForLegalPersons (specialLaw : Bool) : Option Bool := if specialLaw then none else some true

end ItalianLaw.Civil.RealRights
