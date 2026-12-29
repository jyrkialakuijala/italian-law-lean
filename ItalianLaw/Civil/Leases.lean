import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Leases

Least and greatest duration, renewal and its refusal, withdrawal, rent and its updating, deposit, charges, loss of
goodwill, pre-emption, sublease, void clauses; and the general rules of the Civil Code. Four layers: the Civil Code
(artt. 1571–1614), L. 27 July 1978, n. 392 for urban property (artt. 27–42 and 79 for uses other than dwelling, and
artt. 2, 4, 7, 8, 11, which stay in force for dwellings too, since art. 14 of the next law does not name them), and
L. 9 December 1998, n. 431 for dwellings.
Farm land is outside this module: its leases follow L. 3 May 1982, n. 203, in `Civil/FarmLeases.lean`, with another least
length, renewal and pre-emption. No answer given here on length, notice or form may be used for them.

    COVERS L:1978:392 27-42, 79
    COVERS L:1998:431 1-14
    COVERS RD:1942:262 1571-1614
    LEFT OUT L:1978:392 30: procedure in court for the release of the premises
    LEFT OUT L:1978:392 33: seasonal rents are updated as in art. 32, which says the same itself
    LEFT OUT L:1978:392 34: only the deposit of the sum named by the parties before the final judgment
    LEFT OUT L:1978:392 37: who succeeds the tenant on death, separation or withdrawal; not what a clause may say
    LEFT OUT L:1998:431 4, 4-bis: how the national agreement and the model contracts are made; amounts are in decrees
    LEFT OUT L:1998:431 6, 7: execution of orders of release; art. 7 was declared unconstitutional
    LEFT OUT L:1998:431 10, 11, 12: funds, tax relief and statistics
    LEFT OUT L:1998:431 14: transition from the law before 1998, and list of repealed articles
    LEFT OUT DLGS:2025:123 58: only paragraph 10, on contracts with the State, is used; see Tax/TaxPacts.lean
    LEFT OUT RD:1942:262 1350: only its number 8 on leases is used
    LEFT OUT RD:1942:262 1571, 1575, 1587: definition and main duties of the parties, without limits or amounts
    LEFT OUT RD:1942:262 1577, 1582, 1583: notice of repairs, alterations, and duty to bear urgent repairs
    LEFT OUT RD:1942:262 1585, 1586: disturbance by third parties and how the landlord is called in
    LEFT OUT RD:1942:262 1588, 1589, 1611: liability of the tenant for loss and fire
    LEFT OUT RD:1942:262 1595, 1601, 1602, 1604: actions between landlord, subtenant and buyer
    LEFT OUT RD:1942:262 1608: eviction of a tenant without furniture or other guarantee

Art. 9 of L. 392/1978 (charges) is modelled without quotation: the text at hand gives the present wording until
31 December 2026 only.
-/

namespace ItalianLaw.Civil.Leases

open ItalianLaw.Core

inductive Use where
  | dwelling
  /-- Industry, trade, crafts and tourism. -/
  | business
  | selfEmployment
  /-- Hotels. Businesses assimilated to them (art. 1786 of the Civil Code) and theatres have the same least term, but
      are not modelled apart: art. 28 on the notice names theatres and not the assimilated businesses, art. 34 on the
      compensation names neither. -/
  | hotel
  deriving DecidableEq, Repr

/-- Least duration of one term, in years.
    [L:1998:431 art. 2] «Le parti possono stipulare contratti di locazione di durata non inferiore a quattro
    anni, decorsi i quali i contratti sono rinnovati per un periodo di quattro anni»
    [L:1978:392 art. 27] «non puo' essere inferiore a sei anni»
    [L:1978:392 art. 27] «La durata della locazione non puo' essere inferiore a nove anni se l'immobile
    urbano, anche se ammobiliato, e' adibito ad attivita' alberghiere» -/
def leastTerm : Use → Nat
  | .dwelling => 4
  | .business | .selfEmployment => 6
  | .hotel => 9

/-- Whether the parties may depart from L. 392/1978: large leases of premises other than dwellings.
    [L:1978:392 art. 79] «per i quali sia pattuito un canone annuo superiore ad euro 250.000, e che non siano
    riferiti a locali qualificati di interesse storico a seguito di provvedimento regionale o comunale, e'
    facolta' delle parti concordare contrattualmente termini e condizioni in deroga alle disposizioni della
    presente legge». In such a lease every rule of L. 392/1978 below holds only as far as the parties did not agree
    otherwise, also where a definition has no input `free`.
    [L:1978:392 art. 79] «In deroga alle disposizioni del primo comma, nei contratti di locazione di immobili adibiti ad
    uso diverso da quello di abitazione, anche se adibiti ad attivita' alberghiera»
    [L:1978:392 art. 79] «I contratti di cui al periodo precedente devono essere provati per iscritto». -/
def freeTerms (u : Use) (yearlyRent : NatCents) (historic : Bool) : Bool :=
  u != .dwelling && !historic && decide (euros 250000 < yearlyRent)

/-- Duration in years of a lease for which `agreed` years were agreed (`none`: nothing agreed).
    [L:1978:392 art. 27] «Se e' convenuta una durata inferiore o non e' convenuta alcuna durata, la
    locazione si intende pattuita per la durata rispettivamente prevista nei commi precedenti.»
    [L:1998:431 art. 13] «E' nulla ogni pattuizione volta a derogare ai limiti di durata del contratto
    stabiliti dalla presente legge.»
    [RD:1942:262 art. 1573] «Se stipulata per un periodo piu' lungo o in perpetuo, e' ridotta al termine
    suddetto.»
    `free`: an agreed duration stands even below the least one, because the lease is a large one (`freeTerms`) or the
    activity is transitory by nature (`businessDuration`). For a dwelling it is always false.
    Reading adopted: for dwellings too the void shorter duration is replaced by the least one.
    [RD:1942:262 art. 1573] «Salvo diverse norme di legge, la locazione non puo' stipularsi per un tempo eccedente i
    trenta anni.» One such rule is art. 1607 (`lifeLeaseStands`). Not for seasonal leases, nor for dwellings
    other than under art. 2(1) of L. 431/1998: see `reformApplies` and `dwellingDuration`. -/
def duration (free : Bool) (u : Use) (agreed : Option Nat) : Nat :=
  min 30 (if free then agreed.getD (leastTerm u) else max (leastTerm u) (agreed.getD 0))

theorem duration_bounds (u : Use) (agreed : Option Nat) :
    leastTerm u ≤ duration false u agreed ∧ duration false u agreed ≤ 30 := by
  have : leastTerm u ≤ 30 := by cases u <;> decide
  simp only [duration, Bool.false_eq_true, ite_false]
  omega

/-- Only an agreement between the two limits is applied as it stands. -/
theorem duration_as_agreed_iff (u : Use) (n : Nat) :
    duration false u (some n) = n ↔ leastTerm u ≤ n ∧ n ≤ 30 := by
  have : leastTerm u ≤ 30 := by cases u <;> decide
  simp only [duration, Option.getD_some, Bool.false_eq_true, ite_false]
  omega

/-- One euro of yearly rent decides: a shop let for five years at 250 000 euros a year is let for six, at
    250 001 euros for five. -/
theorem large_lease_cliff :
    duration (freeTerms .business (euros 250000) false) .business (some 5) = 6 ∧
    duration (freeTerms .business (euros 250001) false) .business (some 5) = 5 := by decide

/-- A dwelling is never exempt, whatever the rent. -/
theorem dwelling_never_free (rent : NatCents) (h : Bool) : freeTerms .dwelling rent h = false := rfl

/-- Months of notice the landlord has to give before an expiry.
    [L:1978:392 art. 28] «rispettivamente almeno 12 o 18 mesi prima della scadenza»
    [L:1998:431 art. 3] «dandone comunicazione al conduttore con preavviso di almeno sei mesi» -/
def noticeMonths : Use → Nat
  | .dwelling => 6
  | .business | .selfEmployment => 12
  | .hotel => 18

/-- Whether the landlord can end the lease at its `expiry`-th expiry (1 = the first), unless the parties were
    free to agree otherwise (`freeTerms`); `none` if the text does not decide.
    [L:1978:392 art. 28] «Alla prima scadenza contrattuale, rispettivamente di sei o di nove anni, il
    locatore puo' esercitare la facolta' di diniego della rinnovazione soltanto per i motivi di cui
    all'articolo 29»
    [L:1998:431 art. 3] «Alla prima scadenza dei contratti stipulati ai sensi del comma 1 dell'articolo 2»
    [L:1998:431 art. 2] «Alla seconda scadenza del contratto, ciascuna delle parti ha diritto di attivare la procedura per
    il rinnovo a nuove condizioni o per la rinuncia al rinnovo del contratto»
    For a dwelling the text speaks of the first and of the second expiry only. After a renewal in silence «alle medesime
    condizioni» it does not say for how long the lease runs nor how it is ended: `none` from the third expiry on. (For
    contracts on local terms the authentic interpretation of 2019 does speak of each expiry, see `firstExtension`.) -/
def landlordCanEnd (u : Use) (expiry : Nat) (ground : Bool) (noticeGiven : Nat) : Option Bool :=
  if u = .dwelling ∧ 3 ≤ expiry then none
  else some (0 < expiry && noticeMonths u ≤ noticeGiven && (ground || 2 ≤ expiry))

/-- Years for which a tenant who performs is safe from a landlord without a legal ground: 8 for a
    dwelling at a freely agreed rent, 12 for a business, 18 for a hotel. -/
theorem safe_years (u : Use) (expiry given : Nat) (h : landlordCanEnd u expiry false given = some true) :
    2 * leastTerm u ≤ expiry * leastTerm u := by
  unfold landlordCanEnd at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Nat.mul_le_mul_right _ h.2

/-- What a landlord without a ground can do with a dwelling at the second expiry is not settled for the third. -/
theorem third_expiry_of_a_dwelling :
    landlordCanEnd .dwelling 2 false 6 = some true ∧ landlordCanEnd .dwelling 3 false 6 = none ∧
    landlordCanEnd .business 3 false 12 = some true := by decide

/-! ## The second expiry of a lease of a dwelling -/

/-- What the parties do before the second expiry. -/
inductive Exchange where
  | nobodyWrites
  | noAnswer
  | answered (agreement : Bool)
  deriving DecidableEq, Repr

/-- Whether a lease under art. 2(1) of L. 431/1998 goes on. (For contracts on local terms, paragraph 5 says nothing of
    a proposal that is not answered.)
    [L:1998:431 art. 2] «In mancanza di risposta o di accordo il contratto si intendera' scaduto alla data di
    cessazione della locazione. In mancanza della comunicazione di cui al secondo periodo il contratto e'
    rinnovato tacitamente alle medesime condizioni.» -/
def goesOn : Exchange → Bool
  | .nobodyWrites => true
  | .noAnswer => false
  | .answered agreement => agreement

/-- FINDING: silence has opposite effects. If neither party writes, the lease is renewed; if one proposes
    new conditions and the other is silent, it ends, although the proposer may have wanted only a
    different rent. -/
theorem silence_renews_and_ends : goesOn .nobodyWrites = true ∧ goesOn .noAnswer = false := ⟨rfl, rfl⟩

/-! ## Loss of goodwill -/

/-- Compensation in months of the last rent. `arises`: it is owed at all, which depends on the premises and on the cause
    of the end (`goodwillArises`, artt. 34 and 35).
    [L:1978:392 art. 34] «per le attivita' indicate ai numeri 1) e 2) dello articolo 27, ad una indennita' pari
    a 18 mensilita' dell'ultimo canone corrisposto; per le attivita' alberghiere l'indennita' e' pari a 21
    mensilita'.»
    [L:1978:392 art. 34] «Il conduttore ha diritto ad una ulteriore indennita' pari all'importo di quelle
    rispettivamente sopra previste»
    FINDING, in the wording only: the text in force of art. 27 does not print the numbers 1) and 2) to
    which art. 34 refers. They are read here as the activities of its first paragraph. -/
def goodwillMonths (arises : Bool) (u : Use) (sameTradeWithinYear : Bool) : Nat :=
  let base := if !arises then 0 else match u with
    | .business => 18
    | .hotel => 21
    | .dwelling | .selfEmployment => 0
  if sameTradeWithinYear then 2 * base else base

/-- Compensation due when the parties agreed on `agreed` months (`none`: nothing agreed; `some 0`: waived).
    [L:1978:392 art. 79] «E' nulla ogni pattuizione diretta a limitare la durata legale del contratto o ad
    attribuire al locatore un canone maggiore rispetto a quello previsto dagli articoli precedenti ovvero ad
    attribuirgli altro vantaggio in contrasto con le disposizioni della presente legge.» -/
def goodwillDue (arises free : Bool) (u : Use) (sameTradeWithinYear : Bool) (agreed : Option Nat) : Nat :=
  let statutory := goodwillMonths arises u sameTradeWithinYear
  if free then agreed.getD statutory else max statutory (agreed.getD 0)

/-- Below the limit a waiver has no effect; above it the waiver stands. -/
theorem waiver_of_goodwill (a : Bool) (u : Use) (s : Bool) :
    goodwillDue a false u s (some 0) = goodwillMonths a u s ∧ goodwillDue a true u s (some 0) = 0 := by
  simp [goodwillDue]

/-- FINDING: a hotel is bound for longer but gets less in proportion. At a constant rent the
    compensation is a quarter of the rent of one least term for a business (18 months of 72), and
    less than a fifth for a hotel (21 of 108). -/
theorem hotel_goodwill_is_relatively_lower :
    4 * goodwillMonths true .business false = 12 * leastTerm .business ∧
    5 * goodwillMonths true .hotel false < 12 * leastTerm .hotel := by decide

/-! ## Pre-emption when the premises are sold -/

/-- [L:1978:392 art. 38] «entro il termine di sessanta giorni dalla ricezione della comunicazione»
    Not modelled: the 180 days for buildings let to public administrations under art. 10 of D.L. 9/1992. -/
def exerciseBy (received : Date) : Date := plainExpiry received (.days 60)

/-- When the price is due, unless the landlord's notice names another condition (`agreedPayBy`).
    [L:1978:392 art. 38] «entro il termine di trenta giorni decorrenti dal sessantesimo giorno successivo a
    quello dell'avvenuta notificazione della comunicazione»
    A term for performance: a last day that is a holiday is put off (art. 1187 of the Civil Code). -/
def payBy (received : Date) : Date := civilExpiry (received.addDays 60) (.days 30)

/-- [L:1978:392 art. 38] «salvo diversa condizione indicata nella comunicazione del locatore» -/
def agreedPayBy (inNotice : Option Date) (received : Date) : Date := inNotice.getD (payBy received)

/-- Whether a co-tenant who acts `day` days after the notice is in time towards the owner. -/
def inTimeForOwner (day : Nat) : Bool := day ≤ 60

/-- Whether this co-tenant still counts among those who wish to buy.
    [L:1978:392 art. 38] «L'avente titolo che, entro trenta giorni dalla notificazione di cui al primo comma,
    non abbia comunicato agli altri aventi diritto la sua intenzione di avvalersi della prelazione, si
    considera avere rinunciato alla prelazione medesima.» -/
def inTimeForCoTenants (day : Nat) : Bool := day ≤ 30

/-- FINDING: co-tenants have half the time of a single tenant. One who first speaks up between the 31st and
    the 60th day is in time by the second rule and has renounced by the other. -/
theorem co_tenant_window (day : Nat) :
    (inTimeForOwner day = true ∧ inTimeForCoTenants day = false) ↔ 31 ≤ day ∧ day ≤ 60 := by
  simp only [inTimeForOwner, inTimeForCoTenants, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- Facts for the redemption of premises sold to a third person. -/
structure SaleToThird where
  notified : Bool
  notifiedPrice : Nat
  deedPrice : Nat
  /-- There was no pre-emption (`preemptionOnSale` is false): a gift, premises of art. 35, a sale to the spouse or to
      relatives within the second degree, or between co-heirs. -/
  exempt : Bool
  deriving DecidableEq, Repr

/-- [L:1978:392 art. 39] «Qualora il proprietario non provveda alla notificazione di cui all'articolo
    precedente, o il corrispettivo indicato sia superiore a quello risultante dall'atto di trasferimento a
    titolo oneroso dell'immobile, l'avente diritto alla prelazione puo', entro sei mesi dalla trascrizione
    del contratto, riscattare l'immobile» -/
def redeemable (s : SaleToThird) : Bool :=
  !s.exempt && (!s.notified || s.deedPrice < s.notifiedPrice)

/-- An owner who notified is safe exactly when the deed does not state a lower price. -/
theorem honest_notice_is_safe (s : SaleToThird) (h : s.notified = true) (he : s.exempt = false) :
    redeemable s = false ↔ s.notifiedPrice ≤ s.deedPrice := by
  simp [redeemable, h, he]

/-! ## Pre-emption for a new lease -/

/-- [L:1978:392 art. 40] «almeno sessanta giorni prima della scadenza»
    [L:1978:392 art. 40] «entro trenta giorni dalla ricezione della comunicazione»
    Days are counted before the expiry: an answer to a timely offer always comes at least 30 days
    before the lease ends. -/
theorem answer_precedes_expiry (offer answer : Nat) (h1 : 60 ≤ offer) (h2 : offer ≤ answer + 30) :
    30 ≤ answer := by omega

/-! ## Rent beyond the registered contract -/

/-- What the tenant of a dwelling can claim back.
    [L:1998:431 art. 13] «E' nulla ogni pattuizione volta a determinare un importo del canone di locazione
    superiore a quello risultante dal contratto scritto e registrato.»
    [L:1998:431 art. 13] «nel termine di sei mesi dalla riconsegna dell'immobile locato» -/
def claimBack (paid registered : Nat) (returned action : Date) : Nat :=
  if action ≤ plainExpiry returned (.months 6) then paid - registered else 0

/-- In time, the tenant ends up having paid the registered rent and no more. -/
theorem secret_rent_is_undone (paid registered : Nat) (returned action : Date)
    (h : action ≤ plainExpiry returned (.months 6)) (hp : registered ≤ paid) :
    paid - claimBack paid registered returned action = registered := by
  simp only [claimBack, h, ite_true]
  omega

/-! ## Uses other than dwelling: duration, withdrawal, renewal -/

/-- Duration in years of a lease for a use other than dwelling.
    [L:1978:392 art. 27] «Il contratto di locazione puo' essere stipulato per un periodo piu' breve qualora
    l'attivita' esercitata o da esercitare nell'immobile abbia, per sua natura, carattere transitorio.» If no duration
    was agreed, the least one holds even then. -/
def businessDuration (free transitoryByNature : Bool) (u : Use) (agreed : Option Nat) : Nat :=
  duration (free || transitoryByNature) u agreed

theorem transitory_needs_agreement (u : Use) (free : Bool) :
    businessDuration free true u none = businessDuration free false u none ∧
    businessDuration free true u (some 1) = 1 := by
  cases u <;> cases free <;> decide

/-- Leases for recreation, welfare, culture, schools, parties and trade unions, and those taken by the State or by
    territorial public bodies as tenants: at least six years.
    [L:1978:392 art. 42] «hanno la durata di cui al primo comma dell'articolo 27. A tali contratti si applicano le
    disposizioni degli articoli 32 e 41, nonche' le disposizioni processuali di cui al titolo I, capo III, ed il
    preavviso per il rilascio di cui all'articolo 28.» Artt. 34 and 38–40 are not among them; art. 41 speaks of the
    latter only to take the leases of art. 35 out. -/
def institutionalDuration (agreed : Option Nat) : Nat := min 30 (max 6 (agreed.getD 0))

/-- Whether the landlord of a seasonal lease must let the premises again for the same season to the same tenant;
    `year` counts the years of this duty from 1.
    [L:1978:392 art. 27] «allo stesso conduttore che gliene abbia fatta richiesta con lettera raccomandata prima della
    scadenza del contratto. L'obbligo del locatore ha la durata massima di sei anni consecutivi o di nove se si tratta
    di utilizzazione alberghiera.» -/
def seasonalDuty (hotel requestedInTime : Bool) (year : Nat) : Bool :=
  requestedInTime && decide (year ≤ if hotel then 9 else 6)

/-- A tenant who wants to leave before the end. -/
structure Withdrawal where
  dwelling : Bool
  /-- The contract lets the tenant withdraw at any time. -/
  clause : Bool
  graveReasons : Finding
  noticeMonths : Nat
  /-- Notice by registered letter. -/
  registeredLetter : Bool
  deriving DecidableEq, Repr

/-- Whether the withdrawal ends the lease; `none` if the text does not decide.
    [L:1978:392 art. 27] «E' in facolta' delle parti consentire contrattualmente che il conduttore possa recedere in
    qualsiasi momento dal contratto dandone avviso al locatore, mediante lettera raccomandata, almeno sei mesi prima
    della data in cui il recesso deve avere esecuzione. Indipendentemente dalle previsioni contrattuali il conduttore,
    qualora ricorrano gravi motivi, puo' recedere in qualsiasi momento dal contratto con preavviso di almeno sei mesi
    da comunicarsi con lettera raccomandata.»
    [L:1978:392 art. 4] «E' in facolta' delle parti consentire contrattualmente che il conduttore possa recedere in
    qualsiasi momento», the same for dwellings.
    [L:1998:431 art. 3] «Il conduttore, qualora ricorrano gravi motivi, puo' recedere in qualsiasi momento dal
    contratto, dando comunicazione al locatore con preavviso di sei mesi.»
    Reading adopted: for grave reasons in a dwelling the later law, which asks for no registered letter, goes before
    art. 4, which still asks for one. What a clause with a shorter or less
    formal notice is worth is not said: `none`. -/
def Withdrawal.ends (w : Withdrawal) : Option Bool :=
  if w.noticeMonths < 6 then (if w.clause then none else some false)
  else if w.registeredLetter then (if w.clause then some true else w.graveReasons.decide true false)
  else if w.dwelling && w.graveReasons = .established then some true
  else if w.clause || (w.dwelling && w.graveReasons = .unassessed) then none else some false

/-- The contract cannot take the withdrawal for grave reasons away, except in a large lease (`freeTerms`). -/
theorem grave_reasons_always (d c : Bool) (n : Nat) (h : 6 ≤ n) :
    Withdrawal.ends ⟨d, c, .established, n, true⟩ = some true := by
  have : ¬ n < 6 := by omega
  cases c <;> simp [Withdrawal.ends, this, Finding.decide]

/-- A clause by which the *landlord* may withdraw after `years`: it shortens the legal duration if it can be used
    before the least term has run. A clause that can be used only later meets the renewal, which the landlord may refuse
    at the first expiry only on the grounds of the law; whether it stands is not said: `none`. For dwellings, contracts
    of art. 2(1) of L. 431/1998.
    [L:1978:392 art. 79] «E' nulla ogni pattuizione diretta a limitare la durata legale del contratto»; for dwellings
    [L:1998:431 art. 13] «E' nulla ogni pattuizione volta a derogare ai limiti di durata del contratto stabiliti dalla
    presente legge.» -/
def landlordWithdrawalStands (free : Bool) (u : Use) (years : Nat) : Option Bool :=
  if free then some true else if years < leastTerm u then some false else none

/-! ## Grounds for refusing the first renewal -/

/-- What the landlord wants to do, or reproaches to the tenant. -/
inductive Ground where
  /-- To live there, alone or with relatives named by the law. -/
  | ownHome
  /-- To carry on an activity there; for a hotel, the same activity as the tenant's. -/
  | ownActivity
  /-- A body wants the premises for its institutional purposes. `publicBody`: a public administration or public body, not
      only one with social, cultural or like aims; `offersOther`: it offers other suitable premises. -/
  | institutional (publicBody offersOther : Bool)
  | tenantHasOtherHome
  /-- The building is gravely damaged, must be rebuilt or made safe, and the tenant's staying hinders the works. -/
  | damagedBuilding
  /-- Demolition, complete renovation or restoration, as the law on that use describes them. -/
  | works
  /-- Enlarging the selling area as town plans require, where the tenant cannot stay. -/
  | sellingArea
  | tenantAbsent
  /-- Sale to a third person; `ownsOther`: the landlord owns other dwellings besides the own home. -/
  | sale (ownsOther : Bool)
  deriving DecidableEq, Repr

/-- Whether the law admits the ground at the first expiry; `none` where it refers to other laws.
    [L:1978:392 art. 29] «adibire l'immobile ad abitazione propria o del coniuge o dei parenti entro il secondo grado in
    linea retta», «adibire l'immobile all'esercizio, in proprio o da parte del coniuge o dei parenti entro il secondo
    grado in linea retta, di una delle attivita' indicate nell'articolo 27 o, se si tratta di pubbliche amministrazioni,
    enti pubblici o di diritto pubblico, all'esercizio di attivita' tendenti al conseguimento delle loro finalita'
    istituzionali», «demolire l'immobile per ricostruirlo, ovvero procedere alla sua integrale ristrutturazione o
    completo restauro», «sempre che le opere da effettuarsi rendano incompatibile la permanenza del conduttore
    nell'immobile», «il motivo, tra quelli tassativamente indicati nei commi precedenti»; for a hotel «se intende
    esercitare personalmente nell'immobile o farvi esercitare dal coniuge o da parenti entro il secondo grado in linea
    retta la medesima attivita' del conduttore», and other cases of a law of 1963.
    [L:1998:431 art. 3] «quando il locatore intenda destinare l'immobile ad uso abitativo, commerciale, artigianale o
    professionale proprio, del coniuge, dei genitori, dei figli o dei parenti entro il secondo grado», «ed offra al
    conduttore altro immobile idoneo e di cui il locatore abbia la piena disponibilita'», «quando il conduttore abbia la
    piena disponibilita' di un alloggio libero ed idoneo nello stesso comune», «quando l'immobile sia compreso in un
    edificio gravemente danneggiato», «quando l'immobile si trovi in uno stabile del quale e' prevista l'integrale
    ristrutturazione», «il conduttore non occupi continuativamente l'immobile senza giustificato motivo», «quando il
    locatore intenda vendere l'immobile a terzi e non abbia la proprieta' di altri immobili ad uso abitativo oltre a
    quello eventualmente adibito a propria abitazione», «fra quelli tassativamente indicati al comma 1». -/
def Ground.admitted (g : Ground) : Use → Option Bool
  | .dwelling => match g with
      | .institutional _ offersOther => some offersOther
      | .sale ownsOther => some (!ownsOther)
      | .sellingArea => some false
      | _ => some true
  | .business | .selfEmployment => match g with
      | .institutional publicBody _ => some publicBody
      | .ownHome | .ownActivity | .works | .sellingArea => some true
      | _ => some false
  | .hotel => if g = .ownActivity then some true else none

/-- Whether the landlord's refusal ends the lease at the first expiry. `stated`: the ground named in the notice.
    [L:1978:392 art. 29] «Nella comunicazione deve essere specificato, a pena di nullita', il motivo», «Se il locatore
    non adempie alle prescrizioni di cui ai precedenti commi il contratto s'intende rinnovato a norma dell'articolo
    precedente.»
    [L:1998:431 art. 3] «Nella comunicazione del locatore deve essere specificato, a pena di nullita', il motivo» -/
def refusalAtFirstExpiry (u : Use) (stated : Option Ground) (noticeGiven : Nat) : Option Bool :=
  match stated with
  | none => some false
  | some g => (g.admitted u).bind fun ok => landlordCanEnd u 1 ok noticeGiven

/-- A sale ends the lease of a dwelling whose landlord has no other, never that of a shop; the enlargement of the
    selling area the other way round. -/
theorem grounds_differ (n : Nat) (h : 12 ≤ n) :
    refusalAtFirstExpiry .dwelling (some (.sale false)) n = some true ∧
    refusalAtFirstExpiry .business (some (.sale false)) n = some false ∧
    refusalAtFirstExpiry .dwelling (some .sellingArea) n = some false ∧
    refusalAtFirstExpiry .business (some .sellingArea) n = some true := by
  have : 6 ≤ n := by omega
  simp [refusalAtFirstExpiry, Ground.admitted, landlordCanEnd, noticeMonths, h, this]

/-- Compensation, as least and greatest number of months of rent, when the landlord got the premises back and did not
    do what was declared: within six months for a business, twelve for a dwelling.
    [L:1978:392 art. 31] «nel termine di sei mesi dall'avvenuta consegna», «e' tenuto, se il conduttore lo richiede, al
    ripristino del contratto, salvi i diritti acquistati da terzi in buona fede, e al rimborso delle spese di trasloco
    e degli altri oneri sopportati, ovvero al risarcimento del danno nei confronti del conduttore in misura non
    superiore a quarantotto mensilita' del canone di locazione percepito prima della risoluzione del contratto, oltre
    alle indennita' previste ai sensi dell'articolo 34»
    [L:1998:431 art. 3] «nel termine di dodici mesi dalla data in cui ha riacquistato la disponibilita'», «in misura non
    inferiore a trentasei mensilita' dell'ultimo canone di locazione percepito», or the lease is restored. -/
def shamRefusalMonths : Use → Nat × Option Nat
  | .dwelling => (36, none)
  | _ => (0, some 48)

/-- FINDING: the two laws take opposite techniques. For a dwelling the compensation has a floor and no ceiling, for a
    business a ceiling and no floor. -/
theorem floor_against_ceiling :
    (shamRefusalMonths .dwelling).2 = none ∧ 0 < (shamRefusalMonths .dwelling).1 ∧
    (shamRefusalMonths .business).2 = some 48 ∧ (shamRefusalMonths .business).1 = 0 := by decide

/-! ## Rent, deposit, charges -/

/-- Greatest share of the ISTAT change that a clause may pass on, in per cent; `none`: no limit in art. 32.
    [L:1978:392 art. 32] «Le variazioni in aumento del canone», «per i contratti stipulati per durata non superiore a
    quella di cui all'articolo 27, non possono essere superiori al 75 per cento di quelle, accertate dall'ISTAT,
    dell'indice dei prezzi al consumo per le famiglie di operai ed impiegati.» The limit of the article is for uses other
    than dwelling (and those of art. 42); L. 431/1998 sets none for contracts of art. 2(1), and leaves those on local
    terms to the agreements. -/
def indexShareLimit (free : Bool) (u : Use) (years : Nat) : Option Nat :=
  if free || u = .dwelling then none else if years ≤ leastTerm u then some 75 else none

/-- Whether a clause that passes on `share` per cent of the ISTAT change stands. -/
def indexClauseStands (free : Bool) (u : Use) (years share : Nat) : Bool :=
  match indexShareLimit free u years with
  | some m => share ≤ m
  | none => true

/-- FINDING: one year more frees the index. A shop let for six years cannot follow the whole index, one let for seven
    can. -/
theorem seventh_year_frees_index :
    indexClauseStands false .business 6 100 = false ∧ indexClauseStands false .business 7 100 = true := by decide

/-- Greatest rent after a yearly update for a change of the index of `istat` basis points, when the clause passes on
    `share` per cent. Without a clause, or without a request, the rent stays.
    [L:1978:392 art. 32] «Le parti possono convenire che il canone di locazione sia aggiornato annualmente su richiesta
    del locatore per eventuali variazioni del potere di acquisto della lira.»
    Reading adopted: a clause above the limit is applied up to the limit, because the article forbids the increase in
    so far as it is higher; the other reading is that the whole clause is void (art. 79). Steps agreed beforehand
    without any index are not mentioned by the text, and are not covered here. -/
def updatedRent (free : Bool) (u : Use) (years : Nat) (clause : Option Nat) (requested : Bool) (istat : BasisPoints)
    (rent : NatCents) : NatCents :=
  match clause with
  | some share =>
      if requested then rent + rent * istat * min share ((indexShareLimit free u years).getD share) / 1000000 else rent
  | none => rent

theorem update_bounded (u : Use) (years share istat rent : Nat) (r : Bool) (hu : u ≠ .dwelling)
    (h : years ≤ leastTerm u) :
    updatedRent false u years (some share) r istat rent ≤ rent + rent * istat * 75 / 1000000 := by
  have hl : indexShareLimit false u years = some 75 := by simp [indexShareLimit, hu, h]
  simp only [updatedRent, hl, Option.getD_some]
  split
  · exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))) _
  · exact Nat.le_add_right _ _

/-- [L:1978:392 art. 11] «Il deposito cauzionale non puo' essere superiore a tre mensilita' del canone.» For uses other
    than dwelling [L:1978:392 art. 41] «Ai contratti previsti nell'articolo 27 si applicano le disposizioni degli
    articoli da 7 a 11.» -/
def depositAllowed (free : Bool) (monthlyRent deposit : NatCents) : Bool := free || decide (deposit ≤ 3 * monthlyRent)

/-- [L:1978:392 art. 11] «Esso e' produttivo di interessi legali che debbono essere corrisposti al conduttore alla fine di
    ogni anno.» A clause that the deposit bears no interest gives the landlord an advantage against the law:
    [L:1978:392 art. 79] «ad attribuirgli altro vantaggio in contrasto con le disposizioni della presente legge». That
    article no longer holds for dwellings, and neither art. 11 nor L. 431/1998 says what such a clause is worth there:
    `none`. -/
def noInterestOnDepositStands (free : Bool) (u : Use) : Option Bool :=
  if u = .dwelling then none else some free

/-- What the tenant of premises other than a dwelling can claim back of what was paid beyond the limits of the law.
    [L:1978:392 art. 79] «Il conduttore con azione proponibile fino a sei mesi dopo la riconsegna dell'immobile locato,
    puo' ripetere le somme sotto qualsiasi forma corrisposte in violazione dei divieti e dei limiti previsti dalla
    presente legge.» -/
def businessClaimBack (paid allowed : NatCents) (returned action : Date) : NatCents :=
  if action ≤ plainExpiry returned (.months 6) then paid - allowed else 0

/-- Share of a cost borne by the tenant, in per cent (art. 9 L. 392/1978): cleaning, lift, water, power, heating, air
    conditioning, drains and other common services wholly, unless otherwise agreed; the porter for 90 per cent, unless
    a lower share is agreed. -/
def tenantChargeShare (free porter : Bool) (agreed : Option Nat) : Nat :=
  if porter && !free then min 90 (agreed.getD 90) else agreed.getD (if porter then 90 else 100)

/-- Charges are payable within two months from the request (art. 9 L. 392/1978); before paying the tenant may ask for
    the detail of the expenses and the criteria of division, and see the documents. -/
def chargesDue (requested : Date) : Date := civilExpiry requested (.months 2)

/-- The porter is the only cost that cannot be put wholly on the tenant. -/
theorem porter_share_capped (agreed : Option Nat) :
    tenantChargeShare false true agreed ≤ 90 ∧ tenantChargeShare false false (some 100) = 100 := by
  constructor
  · simp only [tenantChargeShare, Bool.not_false, Bool.and_self, ite_true]; exact Nat.min_le_left _ _
  · decide

/-- Whether the State is a party to the lease. Other public bodies are not the State. -/
inductive StateParty where
  | neither | landlord | tenant
  deriving DecidableEq, Repr

/-- [L:1978:392 art. 8] «Le spese di registrazione del contratto di locazione sono a carico del conduttore e del locatore
    in parti uguali.» The tenant's half of an even sum.
    With the State as a party the other party alone owes the registration tax:
    [DLGS:2025:123 art. 58] «Nei contratti in cui e' parte lo Stato, obbligata al pagamento dell'imposta e' unicamente
    l'altra parte contraente, anche in deroga all'articolo 8 della legge 27 luglio 1978, n. 392, sempreche' non si tratti di
    imposta dovuta per atti presentati volontariamente per la registrazione dalle amministrazioni dello Stato.»
    (from 1 January 2027; until then art. 57, paragraph 7, D.P.R. 131/1986 says the same). There `cost` is the tax alone.
    Not modelled: a lease that a State administration presented voluntarily. Clauses on the tax: `Tax/TaxPacts.lean`. -/
def tenantRegistrationShare (cost : NatCents) : StateParty → NatCents
  | .neither => cost / 2
  | .landlord => cost
  | .tenant => 0

/-- The State never bears a part of the tax, on whichever side it stands. -/
theorem state_bears_no_registration_tax (cost : NatCents) :
    cost - tenantRegistrationShare cost .landlord = 0 ∧ tenantRegistrationShare cost .tenant = 0 :=
  ⟨Nat.sub_self cost, rfl⟩

/-- A clause that the lease ends if the property is sold. `law392`: the lease is under L. 392/1978 (all uses of art. 27,
    through art. 41, and dwellings except those left to the Civil Code alone).
    [L:1978:392 art. 7] «E' nulla la clausola che prevede la risoluzione del contratto in caso di alienazione della cosa
    locata.»
    [RD:1942:262 art. 1603] «Se si e' convenuto che il contratto possa sciogliersi in caso di alienazione della cosa
    locata, l'acquirente che vuole valersi di tale facolta' deve dare licenza al conduttore rispettando il termine di
    preavviso stabilito dal secondo comma dell'art. 1596. In tal caso al conduttore licenziato non spetta il
    risarcimento dei danni, salvo patto contrario.» -/
def releaseOnSaleStands (law392 free : Bool) : Bool := !law392 || free

/-! ## Goodwill: when it is owed at all -/

/-- Why the lease ended. -/
inductive EndCause where
  | tenantBreach
  /-- Notice or withdrawal by the tenant. -/
  | tenantLeft
  /-- One of the insolvency procedures of R.D. 267/1942; for art. 40, against the tenant. -/
  | insolvency
  | publicOrder
  | other
  deriving DecidableEq, Repr

structure Premises where
  directPublicContact : Bool
  professionalActivity : Bool
  transitoryActivity : Bool
  /-- Inside or complementary to stations, ports, airports, service areas, hotels, tourist villages. -/
  insideLargerFacility : Bool
  deriving DecidableEq, Repr

/-- [L:1978:392 art. 35] «Le disposizioni di cui all'articolo precedente non si applicano in caso di cessazione di rapporti
    di locazione relativi ad immobili utilizzati per lo svolgimento di attivita' che non comportino contatti
    diretti con il pubblico degli utenti e dei consumatori nonche' destinati all'esercizio di attivita' professionali,
    ad attivita' di carattere transitorio, ed agli immobili complementari o interni a stazioni ferroviarie, porti,
    aeroporti, aree di servizio stradali o autostradali, alberghi e villaggi turistici» -/
def Premises.excluded (p : Premises) : Bool :=
  !p.directPublicContact || p.professionalActivity || p.transitoryActivity || p.insideLargerFacility

/-- [L:1978:392 art. 34] «che non sia dovuta a risoluzione per inadempimento o disdetta o recesso del conduttore o a una
    delle procedure previste dal regio decreto 16 marzo 1942, n. 267», and, since judgment 542/1989 of the
    Constitutional Court, «i provvedimenti della pubblica Amministrazione». A lease ended by consent is not named among
    the exceptions, so that by the letter the compensation is owed. -/
def goodwillArises (p : Premises) (c : EndCause) : Bool := !p.excluded && decide (c = .other)

/-- Compensation in months of rent, exclusions included. -/
def goodwillOwed (free : Bool) (u : Use) (p : Premises) (c : EndCause) (sameTradeWithinYear : Bool)
    (agreed : Option Nat) : Nat :=
  goodwillDue (goodwillArises p c) free u sameTradeWithinYear agreed

/-- Where the premises or the cause of the end exclude it, only what was agreed is owed. -/
theorem goodwill_excluded (free : Bool) (u : Use) (p : Premises) (c : EndCause) (s : Bool) (agreed : Option Nat)
    (h : goodwillArises p c = false) : goodwillOwed free u p c s agreed = agreed.getD 0 := by
  cases free <;> cases s <;> simp [goodwillOwed, goodwillDue, goodwillMonths, h]

/-- [L:1978:392 art. 41] «Le disposizioni di cui agli articoli 38, 39 e 40 non si applicano ai rapporti di locazione di cui
    all'articolo 35.»
    [L:1978:392 art. 38] «Le norme del presente articolo non si applicano nelle ipotesi previste dall'articolo 732 del
    codice civile, per le quali la prelazione opera a favore dei coeredi, e nella ipotesi di trasferimento effettuato a
    favore del coniuge o dei parenti entro il secondo grado.» -/
def preemptionOnSale (p : Premises) (onerous coHeirs toSpouseOrRelative : Bool) : Bool :=
  onerous && !p.excluded && !coHeirs && !toSpouseOrRelative

/-- The premises without goodwill are also those without pre-emption. -/
theorem no_goodwill_no_preemption (p : Premises) (h : p.excluded = true) (c : EndCause) (o a b : Bool) :
    goodwillArises p c = false ∧ preemptionOnSale p o a b = false := by
  simp [goodwillArises, preemptionOnSale, h]

/-- Pre-emption when the premises are let again at the expiry of the contract renewed under art. 28. Only that expiry
    gives rise to it, so an end by act of the public authority does not:
    [L:1978:392 art. 40] «alla scadenza del contratto rinnovato ai sensi dell'articolo 28». Not modelled: the right is kept if the new lease is dissolved within a year, or if the landlord
    who did not mean to let again does so within six months.
    [L:1978:392 art. 40] «Tale obbligo non ricorre quando il conduttore abbia comunicato che non intende rinnovare la
    locazione e nei casi di cessazione del rapporto di locazione dovuti a risoluzione per inadempimento o recesso del
    conduttore o ad una delle procedure previste dal regio decreto 16 marzo 1942, n. 267» -/
def preemptionOnNewLease (p : Premises) (c : EndCause) (tenantDeclined : Bool) : Bool :=
  !p.excluded && !tenantDeclined && decide (c = .other)

/-- Pre-emption of the tenant of a dwelling: only if the renewal was refused for a sale, or if the premises are let again
    after the works for which it was refused.
    [L:1998:431 art. 3] «In tal caso al conduttore e' riconosciuto il diritto di prelazione, da esercitare con le modalita' di
    cui agli articoli 38 e 39 della legge 27 luglio 1978, n. 392.»
    [L:1998:431 art. 3] «Il conduttore ha diritto di prelazione, da esercitare con le modalita' di cui all'articolo 40 della
    legge 27 luglio 1978, n. 392, se il proprietario, terminati i lavori, concede nuovamente in locazione l'immobile.» -/
def dwellingPreemption (refusedFor : Ground) (sold letAgain : Bool) : Bool :=
  match refusedFor with
  | .sale _ => sold
  | .works | .damagedBuilding => letAgain
  | _ => false

/-- Last day for the action of redemption, from the transcription of the sale.
    [L:1978:392 art. 39] «entro sei mesi dalla trascrizione del contratto» -/
def redeemBy (transcribed : Date) : Date := plainExpiry transcribed (.months 6)

/-! ## Sublease and assignment -/

inductive Transfer where
  | wholeSublease
  | partialSublease
  | assignment
  deriving DecidableEq, Repr

/-- The rule for all things not under a special law; `clauseForbids`: the contract forbids the sublease.
    [RD:1942:262 art. 1594] «Il conduttore, salvo patto contrario, ha facolta' di sublocare la cosa locatagli, ma non puo'
    cedere il contratto senza il consenso del locatore. Trattandosi di cosa mobile, la sublocazione deve essere
    autorizzata dal locatore o consentita dagli usi.» -/
def transferAllowedByCode (t : Transfer) (movable usage clauseForbids consent : Bool) : Bool :=
  consent || match t with
    | .assignment => false
    | _ => !clauseForbids && (!movable || usage)

/-- The rule for dwellings.
    [L:1978:392 art. 2] «Il conduttore non puo' sublocare totalmente l'immobile, ne' puo' cedere ad altri il contratto
    senza il consenso del locatore. Salvo patto contrario il conduttore ha la facolta' di sublocare parzialmente
    l'immobile, previa comunicazione al locatore con lettera raccomandata» -/
def transferAllowedDwelling (t : Transfer) (clauseForbids notified consent : Bool) : Bool :=
  consent || (t = .partialSublease && !clauseForbids && notified)

/-- The rule for uses other than dwelling when the business goes with the premises.
    [L:1978:392 art. 36] «Il conduttore puo' sublocare l'immobile o cedere il contratto di locazione anche senza il
    consenso del locatore, purche' venga insieme ceduta o locata l'azienda, dandone comunicazione al locatore mediante
    lettera raccomandata con avviso di ricevimento. Il locatore puo' opporsi, per gravi motivi, entro trenta giorni dal
    ricevimento della comunicazione.» `opposition`: days after which the landlord opposed, and whether the reasons are
    grave. -/
def transferWithBusiness (notified : Bool) (opposition : Option (Nat × Finding)) : Option Bool :=
  if notified then
    match opposition with
    | none => some true
    | some (day, grave) => if day ≤ 30 then grave.decide false true else some true
  else some false

/-- [L:1978:392 art. 36] «Nel caso di cessione il locatore, se non ha liberato il cedente, puo' agire contro il medesimo
    qualora il cessionario non adempia le obbligazioni assunte.» -/
def assignorLiable (released assigneeDefaults : Bool) : Bool := !released && assigneeDefaults

/-! ## Contracts for dwellings -/

/-- Dwellings with rules of their own. -/
inductive DwellingKind where
  | ordinary
  /-- Listed building, or cadastral category A/1, A/8 or A/9. -/
  | listedOrLuxury
  | publicHousing
  /-- Let only for tourism. -/
  | tourist
  /-- Taken by a local authority for transitory needs of housing. -/
  | localAuthorityTransitory
  deriving DecidableEq, Repr

/-- Whether artt. 2, 3, 4, 4-bis, 7 and 13 of L. 431/1998 apply; if not, the Civil Code does (for public housing the
    rules on it).
    [L:1998:431 art. 1] «della presente legge non si applicano: a) ai contratti di locazione relativi agli immobili vincolati
    ai sensi della legge 1 giugno 1939, n. 1089, o inclusi nelle categorie catastali A/1, A/8 e A/9, che sono sottoposti esclusivamente alla disciplina di cui agli articoli 1571 e seguenti del codice
    civile qualora non siano stipulati secondo le modalita' di cui al comma 3 dell'articolo 2 della presente legge»,
    «agli alloggi di edilizia residenziale pubblica, ai quali si applica la relativa normativa vigente, statale e
    regionale», «agli alloggi locati esclusivamente per finalita' turistiche», «7 e 13 della presente legge non si applicano ai contratti di locazione stipulati dagli enti locali in qualita' di
    conduttori per soddisfare esigenze abitative di carattere transitorio, ai quali si applicano le disposizioni di cui
    agli articoli 1571 e seguenti del codice civile. A tali contratti non si applica l'articolo 56» -/
def reformApplies (k : DwellingKind) (byLocalAgreement : Bool) : Bool :=
  match k with
  | .ordinary => true
  | .listedOrLuxury => byLocalAgreement
  | _ => false

/-- Whether the lease must be in writing. For a dwelling of any kind, tourist ones included, because the exclusions of
    art. 1 do not name its fourth paragraph: [L:1998:431 art. 1] «per la stipula di validi contratti di locazione e'
    richiesta la forma scritta». For other immovables [RD:1942:262 art. 1350] «i contratti di locazione di beni immobili
    per una durata superiore a nove anni». -/
def writingRequired (dwelling : Bool) (years : Nat) : Bool := dwelling || decide (9 < years)

inductive DwellingContract where
  /-- Art. 2(1): rent agreed freely. -/
  | freeRent
  /-- Art. 2(3): on the terms of the local agreements. -/
  | localAgreement
  /-- Art. 5(1), on the conditions of the ministerial decree. -/
  | transitory (conditionsMet : Bool)
  /-- Art. 5(2)–(3), on the model contracts. -/
  | students
  deriving DecidableEq, Repr

/-- Duration in years of a contract for a dwelling under L. 431/1998; `none` if this law does not decide.
    [L:1998:431 art. 2] «I contratti di locazione stipulati ai sensi del comma 3 non possono avere durata inferiore ai tre
    anni, ad eccezione di quelli di cui all'articolo 5.»
    [L:1998:431 art. 5] «definisce le condizioni e le modalita' per la stipula di contratti di locazione di natura
    transitoria anche di durata inferiore ai limiti previsti dalla presente legge per soddisfare particolari esigenze
    delle parti»
    What becomes of a transitory contract without the conditions of the decree is not said here, nor how long one may
    last at most. For the dwellings of `reformApplies`. Reading adopted, as in `duration`: a shorter agreement on local
    terms counts as one of three years. -/
def dwellingDuration (c : DwellingContract) (agreed : Option Nat) : Option Nat :=
  match c with
  | .freeRent => some (duration false .dwelling agreed)
  | .localAgreement => some (min 30 (max 3 (agreed.getD 0)))
  | .transitory true => agreed
  | .transitory false | .students => none

/-- Years after which the first renewal, or extension, also ends.
    [L:1998:431 art. 2] «decorsi i quali i contratti sono rinnovati per un periodo di quattro anni, fatti salvi i casi in cui
    il locatore intenda adibire l'immobile agli usi o effettuare sullo stesso le opere di cui all'articolo 3, ovvero
    vendere l'immobile alle condizioni e con le modalita' di cui al medesimo articolo 3»
    [L:1998:431 art. 2] «ove le parti non concordino sul rinnovo del medesimo, il contratto e' prorogato di diritto per due
    anni fatta salva la facolta' di disdetta da parte del locatore che intenda adibire l'immobile agli usi o effettuare
    sullo stesso le opere di cui all'articolo 3»; later, without notice, «il contratto e' rinnovato tacitamente, a
    ciascuna scadenza, per un ulteriore biennio». -/
def firstExtension : DwellingContract → Option Nat
  | .freeRent => some 4
  | .localAgreement => some 2
  | _ => none

/-- The two ordinary patterns, "4 + 4" and "3 + 2": a contract on local terms protects the tenant three years less. -/
theorem patterns :
    dwellingDuration .freeRent none = some 4 ∧ firstExtension .freeRent = some 4 ∧
    dwellingDuration .localAgreement none = some 3 ∧ firstExtension .localAgreement = some 2 := by decide

/-- Last day to answer a proposal to renew on new conditions, or a notice not to renew, at the second expiry.
    [L:1998:431 art. 2] «La parte interpellata deve rispondere a mezzo lettera raccomandata entro sessanta giorni dalla data
    di ricezione della raccomandata di cui al secondo periodo.» The first letter must leave «almeno sei mesi prima
    della scadenza». Only for contracts of art. 2(1). -/
def answerBy (received : Date) : Date := plainExpiry received (.days 60)

/-- Rent that can be asked for a dwelling. `registered`: rent of the written contract, registered if registration is
    compulsory; `localMax`: for a contract on local terms, the greatest rent of the local agreement.
    [L:1998:431 art. 13] «superiore a quello risultante dal contratto scritto e registrato», «e' nulla ogni pattuizione
    volta ad attribuire al locatore un canone superiore a quello massimo definito dagli accordi conclusi in sede
    locale»; «I riferimenti alla registrazione del contratto di cui alla presente legge non producono effetti se non vi
    e' obbligo di registrazione del contratto stesso».
    Without a registered contract the judge fixes the rent: «il giudice determina il canone dovuto, che non puo'
    eccedere quello del valore minimo definito ai sensi dell'articolo 2»; hence `none`. -/
def dwellingRent (agreed : NatCents) (registered localMax : Option NatCents) : Option NatCents :=
  registered.map fun r => min agreed (min r (localMax.getD r))

/-- No agreement gives the landlord more than the registered rent or than the local maximum. -/
theorem dwellingRent_bounded (a r m : NatCents) (l : Option NatCents) :
    (∀ x, dwellingRent a (some r) l = some x → x ≤ r) ∧ (∀ x, dwellingRent a (some r) (some m) = some x → x ≤ m) := by
  constructor <;> intro x h <;> simp only [dwellingRent, Option.map_some, Option.some.injEq, Option.getD_some] at h <;>
    subst h
  · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)

/-! ## The Civil Code: duration, renewal, end -/

/-- [RD:1942:262 art. 1572] «Il contratto di locazione per una durata superiore a nove anni e' atto eccedente l'ordinaria
    amministrazione. Sono altresi' atti eccedenti l'ordinaria amministrazione le anticipazioni del corrispettivo della
    locazione per una durata superiore a un anno.» Durations in months. -/
def beyondOrdinaryAdministration (leaseMonths rentInAdvanceMonths : Nat) : Bool :=
  decide (108 < leaseMonths) || decide (12 < rentInAdvanceMonths)

/-- A lease for the life of the tenant and `yearsAfter` more.
    [RD:1942:262 art. 1607] «La locazione di una casa per abitazione puo' essere convenuta per tutta la durata della vita
    dell'inquilino e per due anni successivi alla sua morte.» Not for other premises, where a lease without end is cut
    to thirty years (art. 1573). -/
def lifeLeaseStands (dwelling : Bool) (yearsAfter : Nat) : Bool := dwelling && decide (yearsAfter ≤ 2)

inductive Thing where
  /-- House without furniture, or premises for a profession, industry or trade. -/
  | unfurnishedOrBusiness
  /-- Furnished rooms or flats. -/
  | furnishedRooms
  | movable
  /-- Furniture supplied by the landlord for a building. -/
  | furnitureForBuilding
  deriving DecidableEq, Repr

/-- Months for which a lease is taken to be agreed when nothing was said, where no special law gives a least term.
    `usage`: local usage; `rentUnit`: months to which the rent refers; `building`: months of the lease of the building.
    [RD:1942:262 art. 1574] «per la durata di un anno, salvi gli usi locali», «per la durata corrispondente all'unita' di
    tempo a cui e' commisurata la pigione», «per la durata corrispondente all'unita' di tempo a cui e' commisurato il
    corrispettivo», «per la durata della locazione del fondo stesso» -/
def undeterminedMonths (t : Thing) (usage : Option Nat) (rentUnit building : Nat) : Nat :=
  match t with
  | .unfurnishedOrBusiness => usage.getD 12
  | .furnishedRooms | .movable => rentUnit
  | .furnitureForBuilding => building

/-- Whether a lease for a fixed time is renewed in silence under the Civil Code.
    [RD:1942:262 art. 1596] «La locazione per un tempo determinato dalle parti cessa con lo spirare del termine, senza che
    sia necessaria la disdetta.»
    [RD:1942:262 art. 1597] «La locazione si ha per rinnovata se, scaduto il termine di essa, il conduttore rimane ed e'
    lasciato nella detenzione della cosa locata», «Se e' stata data licenza, il conduttore non puo' opporre la tacita
    rinnovazione, salvo che consti la volonta' del locatore di rinnovare il contratto.»
    The new lease has the same conditions, but «la sua durata e' quella stabilita per le locazioni a tempo
    indeterminato» (`undeterminedMonths`). -/
def renewedInSilence (leftInPossession noticeGiven landlordWantsRenewal : Bool) : Bool :=
  leftInPossession && (!noticeGiven || landlordWantsRenewal)

/-- Whether a lease without agreed duration is renewed: whenever no notice was given in time.
    [RD:1942:262 art. 1597] «o se, trattandosi di locazione a tempo indeterminato, non e' stata comunicata la disdetta a
    norma dell'articolo precedente» -/
def undeterminedRenewed (noticeInTime : Bool) : Bool := !noticeInTime

/-- [RD:1942:262 art. 1598] «Le garanzie prestate da terzi non si estendono alle obbligazioni derivanti da proroghe della
    durata del contratto.» `arisen` and `originalEnd` in days. -/
def thirdPartyGuaranteeCovers (arisen originalEnd : Int) : Bool := decide (arisen ≤ originalEnd)

/-- Withdrawal that the landlord reserved in order to live in the house, under the Civil Code alone.
    [RD:1942:262 art. 1612] «deve dare licenza motivata nel termine stabilito dagli usi locali» -/
def reservedForOwnHome (reserved reasonsGiven inUsualTime : Bool) : Bool := reserved && reasonsGiven && inUsualTime

/-- A transferred public employee may withdraw whatever the contract says.
    [RD:1942:262 art. 1613] «Gli impiegati delle pubbliche amministrazioni possono, nonostante patto contrario, recedere dal
    contratto nel caso di trasferimento, purche' questo non sia stato disposto su loro domanda. Tale facolta' si esercita
    mediante disdetta motivata, e il recesso ha effetto dal secondo mese successivo a quello in corso alla data della
    disdetta.» -/
def transferredEmployeeMayWithdraw (publicEmployee transferred atOwnRequest _clauseForbids : Bool) : Bool :=
  publicEmployee && transferred && !atOwnRequest

/-- The heirs of the tenant. [RD:1942:262 art. 1614] «se la locazione deve ancora durare per piu' di un anno ed e' stata
    vietata la sublocazione, gli eredi possono recedere dal contratto entro tre mesi dalla morte. Il recesso si deve
    esercitare mediante disdetta comunicata con preavviso non inferiore a tre mesi.» -/
def heirsMayWithdraw (monthsLeft : Nat) (subleaseForbidden : Bool) (died notice : Date) (noticeMonths : Nat) : Bool :=
  decide (12 < monthsLeft) && subleaseForbidden && decide (notice ≤ plainExpiry died (.months 3)) &&
    decide (3 ≤ noticeMonths)

/-! ## The Civil Code: state of the thing -/

/-- A clause that excludes or limits the landlord's liability for defects.
    [RD:1942:262 art. 1579] «non ha effetto se il locatore li ha in mala fede taciuti al conduttore oppure se i vizi sono tali
    da rendere impossibile il godimento della cosa» -/
def defectExclusionWorks (concealedInBadFaith useImpossible : Bool) : Bool := !concealedInBadFaith && !useImpossible

/-- Whether the tenant may have the contract ended for a defect.
    [RD:1942:262 art. 1578] «affetta da vizi che ne diminuiscono in modo apprezzabile l'idoneita' all'uso pattuito, il
    conduttore puo' domandare la risoluzione del contratto o una riduzione del corrispettivo, salvo che si tratti di vizi
    da lui conosciuti o facilmente riconoscibili»
    [RD:1942:262 art. 1580] «espongono a serio pericolo la salute del conduttore o dei suoi familiari o dipendenti, il
    conduttore puo' ottenere la risoluzione del contratto, anche se i vizi gli erano noti, nonostante qualunque rinunzia»
    [RD:1942:262 art. 1581] «anche nel caso di vizi della cosa sopravvenuti nel corso della locazione» -/
def mayEndForDefect (appreciable knownOrEvident dangerToHealth validExclusion : Bool) : Bool :=
  dangerToHealth || (appreciable && !knownOrEvident && !validExclusion)

/-- No knowledge and no waiver counts against danger to health. -/
theorem health_beats_waiver (a k e : Bool) : mayEndForDefect a k true e = true := by simp [mayEndForDefect]

/-- Whether the rent is reduced for repairs of `days` days in a lease of `leaseDays`.
    [RD:1942:262 art. 1584] «per oltre un sesto della durata della locazione e, in ogni caso, per oltre venti giorni». The
    words allow two readings, that both limits must be passed, or that more than twenty days are enough in any case.
    Where they differ the answer is `none`. Not modelled: the end of the contract when the dwelling part cannot be lived
    in. -/
def rentReducedForRepairs (days leaseDays : Nat) : Option Bool :=
  match decide (leaseDays < 6 * days), decide (20 < days) with
  | true, true => some true
  | false, false => some false
  | _, _ => none

/-- Who pays a repair. -/
inductive Repair where
  /-- Small maintenance, for wear by use. -/
  | smallFromUse
  /-- Small, but from age or chance. -/
  | smallFromAgeOrChance
  | other
  /-- Emptying of wells and latrines. -/
  | drains
  deriving DecidableEq, Repr

/-- Whether the tenant of an immovable bears the cost when the contract says nothing.
    [RD:1942:262 art. 1576] «Il locatore deve eseguire, durante la locazione, tutte le riparazioni necessarie, eccettuate
    quelle di piccola manutenzione che sono a carico del conduttore. Se si tratta di cose mobili, le spese di conservazione e
    di ordinaria manutenzione sono, salvo patto contrario, a carico del conduttore.»
    [RD:1942:262 art. 1609] «sono quelle dipendenti da deterioramenti prodotti dall'uso, e non quelle dipendenti da vetusta' o
    da caso fortuito»
    [RD:1942:262 art. 1610] «Lo spurgo dei pozzi e delle latrine e' a carico del locatore.» L. 392/1978 (art. 9) puts it on the
    tenant of urban property. What a clause that moves the other repairs of an immovable to the tenant is worth, these
    articles do not say. -/
def tenantBears (r : Repair) (law392 : Bool) : Bool :=
  match r with
  | .smallFromUse => true
  | .drains => law392
  | _ => false

/-- State in which the thing counts as received: described by the parties, or good.
    [RD:1942:262 art. 1590] «nello stato medesimo in cui l'ha ricevuta, in conformita' della descrizione che ne sia stata
    fatta dalle parti, salvo il deterioramento o il consumo risultante dall'uso della cosa in conformita' del contratto. In
    mancanza di descrizione, si presume che il conduttore abbia ricevuto la cosa in buono stato di manutenzione. Il
    conduttore non risponde del perimento o del deterioramento dovuti a vetusta'.» -/
def tenantAnswersForWear (worseThanReceived fromAgreedUse fromAge : Bool) : Bool :=
  worseThanReceived && !fromAgreedUse && !fromAge

/-- Owed for late return: the agreed rent of the delay, or the whole damage proven if that is greater.
    [RD:1942:262 art. 1591] «e' tenuto a dare al locatore il corrispettivo convenuto fino alla riconsegna, salvo l'obbligo di
    risarcire il maggior danno» -/
def lateReturn (rentOfDelay provenDamage : NatCents) : NatCents := max rentOfDelay provenDamage

/-- Compensation for improvements, and for additions that the owner chooses to keep.
    [RD:1942:262 art. 1592] «Salvo disposizioni particolari della legge o degli usi, il conduttore non ha diritto a indennita'
    per i miglioramenti apportati alla cosa locata. Se pero' vi e' stato il consenso del locatore, questi e' tenuto a pagare
    un'indennita' corrispondente alla minor somma tra l'importo della spesa e il valore del risultato utile al tempo della
    riconsegna.»
    [RD:1942:262 art. 1593] «salvo che il proprietario preferisca ritenere le addizioni stesse. In tal caso questi deve pagare
    al conduttore un'indennita' pari alla minor somma tra l'importo della spesa e il valore delle addizioni al tempo della
    riconsegna.» -/
def improvementsOwed (consentOrKept : Bool) (spent usefulValue : NatCents) : NatCents :=
  if consentOrKept then min spent usefulValue else 0

/-! ## The Civil Code: a new owner -/

/-- How far a buyer must respect the lease. -/
inductive Binding where
  | full
  /-- At most so many years from the start of the lease. -/
  | years (n : Nat)
  /-- Only for the time of a lease without agreed duration. -/
  | undetermined
  | notBound
  deriving DecidableEq, Repr

structure LeaseAgainstBuyer where
  buyerPromised : Bool
  certainDateBeforeSale : Bool
  immovable : Bool
  transcribed : Bool
  /-- An unregistered movable whose possession the buyer got in good faith. -/
  movablePossessedInGoodFaith : Bool
  tenantInPossessionBeforeSale : Bool
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1599] «Il contratto di locazione e' opponibile al terzo acquirente, se ha data certa anteriore
    all'alienazione della cosa. La disposizione del comma precedente non si applica alla locazione di beni mobili non
    iscritti in pubblici registri, se l'acquirente ne ha conseguito il possesso in buona fede. Le locazioni di beni immobili
    non trascritte non sono opponibili al terzo acquirente, se non nei limiti di un novennio dall'inizio della locazione.
    L'acquirente e' in ogni caso tenuto a rispettare la locazione, se ne ha assunto l'obbligo verso l'alienante.»
    [RD:1942:262 art. 1600] «Se la locazione non ha data certa, ma la detenzione del conduttore e' anteriore al
    trasferimento, l'acquirente non e' tenuto a rispettare la locazione che per una durata corrispondente a quella stabilita
    per le locazioni a tempo indeterminato.» -/
def LeaseAgainstBuyer.binding (l : LeaseAgainstBuyer) : Binding :=
  if l.buyerPromised then .full
  else if l.certainDateBeforeSale then
    if l.immovable then (if l.transcribed then .full else .years 9)
    else if l.movablePossessedInGoodFaith then .notBound else .full
  else if l.tenantInPossessionBeforeSale then .undetermined else .notBound

/-- Rent released or assigned in advance that a buyer must accept, in years.
    [RD:1942:262 art. 1605] «non puo' opporsi al terzo acquirente della cosa locata, se non risulta da atto scritto avente data
    certa anteriore al trasferimento», «Se la liberazione o la cessione e' stata fatta per un periodo eccedente i tre anni e
    non e' stata trascritta, puo' essere opposta solo entro i limiti di un triennio». Not modelled: payment in advance
    according to local usage, and the case of three years already run. -/
def rentReleasedAgainstBuyer (writtenWithCertainDate transcribed : Bool) (years : Nat) : Nat :=
  if !writtenWithCertainDate then 0 else if transcribed then years else min years 3

/-- A lease granted by someone whose right ends with effect from the beginning.
    [RD:1942:262 art. 1606] «le locazioni da lui concluse aventi data certa sono mantenute, purche' siano state fatte senza
    frode e non eccedano il triennio. Sono salve le diverse disposizioni di legge.» -/
def survivesLandlordsRight (certainDate fraud : Bool) (years : Nat) : Bool :=
  certainDate && !fraud && decide (years ≤ 3)

/-- FINDING: a lease of the ordinary least duration for urban property does not meet the limit of art. 1606. A dwelling at
    a freely agreed rent is let for four years at least and a shop for six, both more than three: only another provision
    of law, which the article reserves, can keep them. A dwelling let on local terms, for three years, is within it. -/
theorem least_terms_exceed_three_years (u : Use) (c f : Bool) :
    survivesLandlordsRight c f (leastTerm u) = false ∧
    (dwellingDuration .localAgreement none).map (survivesLandlordsRight true false) = some true := by
  cases u <;> cases c <;> cases f <;> decide

end ItalianLaw.Civil.Leases
