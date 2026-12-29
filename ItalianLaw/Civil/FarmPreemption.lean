import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money

/-!
# Pre-emption on farm land (*prelazione agraria*)

Who may buy farm land before others when it is sold: the farmer who holds it, and the farmer next to it; notice, answer,
payment and redemption from the buyer. L. 26 May 1965, n. 590, art. 8, and L. 14 August 1971, n. 817, art. 7. Pre-emption on a new
lease (`FarmLeases.NewLease`) and on stock (`FarmLeases.buyStockBy`) is in `Civil/FarmLeases.lean`.

    COVERS L:1965:590 8
    COVERS L:1971:817 7
    LEFT OUT L:1965:590 8: redemption within five years, by the rest of a farming family, of the share of one who left it
    LEFT OUT DLGS:2019:14 349: only replaces the word for bankruptcy in older laws
    LEFT OUT DLGS:2004:99 2: only its paragraph 3 is used
-/

namespace ItalianLaw.Civil.FarmPreemption

open ItalianLaw.Core

/-! ## Who -/

inductive Person where
  /-- *Coltivatore diretto*: farms himself and habitually, and with the family does at least a third of the work needed. -/
  | farmer
  /-- Farming partnership (*società agricola di persone*): partners, and those registered as farmers. -/
  | partnership (partners farmers : Nat)
  /-- Cooperative of farmers: the same for members and for directors. -/
  | cooperative (members farmers directors farmerDirectors : Nat)
  /-- *Imprenditore agricolo professionale* insured as such, who is not a farmer in the first sense. -/
  | professional
  | other
  deriving DecidableEq, Repr

/-- Whether the right of a farmer is open to this person.
    [L:1965:590 art. 31] «coloro che direttamente ed abitualmente si dedicano alla coltivazione dei fondi ed
    all'allevamento ed al governo del bestiame, sempreche' la complessiva forza lavorativa del nucleo familiare non sia
    inferiore ad un terzo di quella occorrente»
    [DLGS:2004:99 art. 2] «spetta anche alla societa' agricola di persone qualora almeno la meta' dei soci sia in
    possesso della qualifica di coltivatore diretto»
    [DL:2014:91 art. 7-ter] «spetta anche alle societa' cooperative di cui all'articolo 1, comma 2, del decreto
    legislativo 18 maggio 2001, n. 228, qualora almeno la meta' degli amministratori e dei soci sia in possesso della
    qualifica di coltivatore diretto» -/
def Person.asFarmer : Person → Bool
  | .farmer => true
  | .partnership n f => decide (n ≤ 2 * f)
  | .cooperative m f d fd => decide (m ≤ 2 * f) && decide (d ≤ 2 * fd)
  | .professional | .other => false

/-- Who holds the land that is sold, other than the owner. -/
inductive Settled where
  | nobody
  /-- Sharecropper, tenant, crop sharer or *enfiteuta* who is a farmer. -/
  | farmer
  /-- One of these who is not a farmer. -/
  | notFarmer
  deriving DecidableEq, Repr

inductive Position where
  /-- Holds the land by lease, *mezzadria*, *colonia parziaria* or crop sharing. -/
  | holder (seasonalCropSharing : Bool)
  /-- Owns land next to it. -/
  | neighbour (settled : Settled)
  deriving DecidableEq, Repr

/-- How the land changes hands. -/
inductive Transfer where
  | sale
  /-- For payment, but neither a sale nor one of the cases below. -/
  | otherForPayment
  | emphyteusis
  | gift
  | exchange
  /-- Forced sale, compulsory liquidation, bankruptcy (now to be read as [DLGS:2019:14 art. 349] «liquidazione
      giudiziale»). -/
  | forcedOrInsolvency
  | expropriation
  deriving DecidableEq, Repr

structure Claim where
  person : Person
  position : Position
  /-- Full years for which he has farmed the land that is sold; for a neighbour, his own land next to it. -/
  yearsFarmed : Nat
  /-- In the two years before he sold other farm land with a taxable value over one thousand lire. -/
  soldLand : Bool
  /-- That sale served to join plots together (*ricomposizione fondiaria*). -/
  soldToJoinPlots : Bool
  /-- Area of the land that is sold, with what he already has as owner or *enfiteuta*. -/
  areaAfter : Rat
  /-- Area that corresponds to the working capacity of the family. -/
  familyCapacity : Rat

/-- Conditions of art. 8 that do not depend on the position.
    [L:1965:590 art. 8] «non abbia venduto, nel biennio precedente, altri fondi rustici di imponibile fondiario
    superiore a lire mille, salvo il caso di cessione a scopo di ricomposizione fondiaria, ed il fondo per il quale
    intende esercitare la prelazione in aggiunta ad altri eventualmente posseduti in proprieta' od enfiteusi non superi il
    triplo della, superficie corrispondente alla capacita' lavorativa della, sua famiglia» -/
def Claim.conditions (c : Claim) : Bool :=
  (!c.soldLand || c.soldToJoinPlots) && decide (c.areaAfter ≤ 3 * c.familyCapacity)

/-- Whether pre-emption is open on this transfer. `builtUpByPlan`: a town plan, even one not yet approved, sets the land
    apart for building, industry or tourism.
    [L:1965:590 art. 8] «In caso di trasferimento a titolo oneroso o di concessione in enfiteusi»
    [L:1965:590 art. 8] «La prelazione non e' consentita nei casi di permuta, vendita forzata, liquidazione coatta,
    fallimento, espropriazione per pubblica utilita' e quando i terreni in base a piani regolatori, anche se non ancora
    approvati, siano destinati ad utilizzazione edilizia, industriale o turistica.» -/
def Transfer.opens (t : Transfer) (builtUpByPlan : Bool) : Bool :=
  !builtUpByPlan && match t with
    | .sale | .otherForPayment | .emphyteusis => true
    | .gift | .exchange | .forcedOrInsolvency | .expropriation => false

/-- Whether this person has the right of pre-emption, at equal terms.
    [L:1965:590 art. 8] «di fondi concessi in affitto a coltivatori diretti, a mezzadria, a colonia parziaria, o a
    compartecipazione, esclusa quella stagionale, l'affittuario, il mezzadro, il colono o il compartecipante, a parita'
    di condizioni ha diritto di prelazione purche' coltivi il fondo stesso da almeno quattro anni»
    [L:1971:817 art. 7] «Il termine di quattro anni previsto dal primo comma dell'articolo 8 della legge 26 maggio 1965,
    n. 590, per l'esercizio del diritto di prelazione e' ridotto a due anni.»
    [L:1971:817 art. 7] «2) al coltivatore diretto proprietario di terreni confinanti con fondi offerti in vendita,
    purche' sugli stessi non siano insediati mezzadri, coloni, affittuari, compartecipanti od enfiteuti coltivatori
    diretti; 2-bis) all'imprenditore agricolo professionale iscritto nella previdenza agricola proprietario di terreni
    confinanti con fondi offerti in vendita»
    `none`, all for the neighbour: a transfer other than a sale, since the words are «offerti in vendita»; land held by a
    tenant who is not a farmer, since «coltivatori diretti» may go with all the persons named or only with the last; and
    less than two years of farming, since the condition of art. 8 is to farm the land that is sold, which does not fit
    him, and art. 7 does not say what takes its place.
    Reading adopted: a sharecropper too must be a farmer; only for the tenant do the words say it openly. -/
def Claim.preempts (c : Claim) (t : Transfer) (builtUpByPlan : Bool) : Option Bool :=
  if !t.opens builtUpByPlan || !c.conditions then some false
  else match c.position with
    | .holder seasonal => some (!seasonal && c.person.asFarmer && decide (2 ≤ c.yearsFarmed))
    | .neighbour settled =>
        if !(c.person.asFarmer || c.person == .professional) || settled == .farmer then some false
        else if t != .sale || settled == .notFarmer || decide (c.yearsFarmed < 2) then none
        else some true

/-- FINDING: a professional farmer who owns the land next door can buy before others; one who for years has held and farmed
    the very land that is sold cannot. L. 154/2016 added him to the neighbours of art. 7 only, art. 8 speaks of land let to
    *coltivatori diretti*, and art. 7 of L. 203/1982 equates the two [L:1982:203 art. 7] «ai fini della presente legge»,
    which is on leases. -/
theorem professional_next_door_but_not_inside (c : Claim) (hp : c.person = .professional) (hc : c.conditions = true)
    (hy : 2 ≤ c.yearsFarmed) :
    { c with position := .neighbour .nobody }.preempts .sale false = some true ∧
    { c with position := .holder false }.preempts .sale false = some false := by
  have hn : ¬ c.yearsFarmed < 2 := by omega
  unfold Claim.conditions at hc
  constructor <;> simp [Claim.preempts, Claim.conditions, hc, Transfer.opens, hp, Person.asFarmer, hn]

/-- A farmer who holds the land shuts out the neighbours, also when he does not meet the conditions himself: the words ask
    only that he be settled there. -/
theorem settled_farmer_shuts_out_neighbours (c : Claim) (t : Transfer) (b : Bool)
    (h : c.position = .neighbour .farmer) : c.preempts t b = some false := by
  simp [Claim.preempts, h]

/-! ## Who goes first -/

/-- Farming business of young people: at least eighteen and not yet forty-one. -/
inductive Young where
  /-- The owner of the business. -/
  | individual
  /-- At least half the partners or members. -/
  | partnershipOrCooperative
  /-- At least half the capital, and at least half of the directors. -/
  | company
  deriving DecidableEq, Repr

def Young.order : Young → Nat
  | .individual => 0
  | .partnershipOrCooperative => 1
  | .company => 2

/-- Whether the first of two neighbours goes before the second. `skilled`: he has the knowledge and skills that the law
    names.
    [L:2024:36 art. 2] «il titolare sia un imprenditore agricolo di eta' superiore a diciotto e inferiore a quarantuno
    anni compiuti»
    [L:2024:36 art. 8] «nel caso di piu' soggetti confinanti, sono preferiti i soggetti di cui all'articolo 2, comma 1,
    con priorita', tra di essi, nell'ordine, per quelli di cui alla lettera a), alla lettera b) e alla lettera c), e, a
    parita' di condizioni, il soggetto che e' in possesso di conoscenze e competenze adeguate»
    `none`: the two are equal, or neither is young, for whom the words do not clearly say that skill decides. -/
def goesBefore (a b : Option Young) (aSkilled bSkilled : Bool) : Option Bool :=
  match a, b with
  | none, none => none
  | some _, none => some true
  | none, some _ => some false
  | some x, some y =>
      if x.order < y.order then some true
      else if y.order < x.order then some false
      else if aSkilled == bSkilled then none else some aSkilled

/-- Co-heirs of the seller go before the persons of the first paragraph.
    [L:1965:590 art. 8] «Ai soggetti di cui al primo comma sono preferiti, se coltivatori diretti, i coeredi del
    venditore.» -/
def coHeirGoesFirst (farmer : Bool) : Bool := farmer

/-- Whether another member of a farming family may buy before others when a member sells a share of the land.
    [L:1965:590 art. 8] «gli altri componenti hanno diritto alla prelazione sempreche' siano coltivatori manuali o
    continuino l'esercizio dell'impresa familiare in comune» -/
def familyMemberPreempts (manualFarmer goesOnWithFamilyBusiness : Bool) : Bool :=
  manualFarmer || goesOnWithFamilyBusiness

/-- Whether those tenants of one piece of land who want to buy may do so. `others`: some of the tenants gave it up; one who
    does not tell the others within `tellOthersBy` counts as such.
    [L:1965:590 art. 8] «la prelazione non puo' essere esercitata che da tutti congiuntamente. Qualora alcuno abbia
    rinunciato, la prelazione puo' essere esercitata congiuntamente dagli altri affittuari, mezzadri o coloni purche' la
    superficie del fondo non ecceda il triplo della complessiva capacita' lavorativa delle loro famiglie.»
    Where several pieces of land are sold together, each may buy his own, or all together the whole:
    [L:1971:817 art. 7] «puo' esercitare singolarmente o congiuntamente il diritto di prelazione». -/
def jointPreemption (othersGaveUp : Bool) (area capacityOfTheRest : Rat) : Bool :=
  !othersGaveUp || decide (area ≤ 3 * capacityOfTheRest)

/-- [L:1965:590 art. 8] «Si considera rinunciatario l'avente titolo che entro quindici giorni dalla notificazione di cui
    al quarto comma non abbia comunicato agli altri aventi diritto la sua intenzione di avvalersi della prelazione.» -/
def tellOthersBy (notified : Date) : Date := plainExpiry notified (.days 15)

/-! ## Notice, answer, payment -/

/-- What the owner sent. -/
structure Notice where
  registeredLetter : Bool
  /-- With the preliminary contract, which names the buyer, the price and the other terms. -/
  contractAttached : Bool
  price : NatCents
  received : Date

/-- [L:1965:590 art. 8] «Il proprietario deve notificare con lettera raccomandata al coltivatore la proposta di
    alienazione trasmettendo il preliminare di compravendita in cui devono essere indicati il nome dell'acquirente, il
    prezzo di vendita e le altre norme pattuite compresa la clausola per l'eventualita' della prelazione.» -/
def Notice.regular (n : Notice) : Bool := n.registeredLetter && n.contractAttached

/-- Last day for the answer.
    [L:1965:590 art. 8] «Il coltivatore deve esercitare il suo diritto entro il termine di 30 giorni.»
    Reading adopted: from the notice, since the time for payment is counted from the thirtieth day after it. -/
def answerBy (notified : Date) : Date := plainExpiry notified (.days 30)

/-- Last day for the price. `agreed`: other day agreed by the parties. If the farmer has applied for the loan of art. 1, the
    time stands still for at most a year, which is not modelled; nor whether a last day that is a holiday is moved
    (art. 1187 of the Civil Code), since the purchase itself hangs on this term.
    [L:1965:590 art. 8] «il versamento del prezzo di acquisto deve essere effettuato entro il termine di sei mesi,
    decorrenti dal trentesimo giorno dall'avvenuta notifica da parte del proprietario, salvo che non sia diversamente
    pattuito tra le parti» -/
def payBy (notified : Date) (agreed : Option Date) : Date := agreed.getD (plainExpiry (answerBy notified) (.months 6))

/-- Whether the land passes to who used the pre-emption: only if the price is paid in time.
    [L:1965:590 art. 8] «In tutti i casi nei quali il pagamento del prezzo e' differito il trasferimento della proprieta'
    e' sottoposto alla condizione sospensiva del pagamento stesso entro il termine stabilito.» -/
def landPasses (paid : Option Date) (lastDay : Date) : Bool := paid.any fun d => decide (d ≤ lastDay)

/-- Notice on 2 March 2026: answer by 1 April, price by 1 October. -/
theorem march_notice : answerBy ⟨2026, 3, 2⟩ = ⟨2026, 4, 1⟩ ∧ payBy ⟨2026, 3, 2⟩ none = ⟨2026, 10, 1⟩ := by decide

/-! ## Redemption from the buyer -/

/-- Whether somebody who had the right of pre-emption can take the land from the buyer, and from whoever has it after him.
    `registered`: day of registration of the sale (`none`: not registered; the year does not run).
    [L:1965:590 art. 8] «Qualora il proprietario non provveda a tale notificazione o il prezzo indicato sia superiore a
    quello risultante dal contratto di compravendita, l'avente titolo al diritto di prelazione puo', entro un anno dalla
    trascrizione del contratto di compravendita, riscattare il fondo dall'acquirente e da ogni altro successivo avente
    causa.»
    Reading adopted: a notice without the letter or the contract is not «tale notificazione». -/
def mayRedeem (hadPreemption : Bool) (notice : Option Notice) (contractPrice : NatCents) (registered : Option Date)
    (today : Date) : Bool :=
  hadPreemption && !(notice.any fun n => n.regular && decide (n.price ≤ contractPrice)) &&
    registered.all fun d => decide (today ≤ plainExpiry d (.years 1))

/-- Last day for the price of a redemption. `settled`: day on which the buyer accepted it in writing or, if he contested
    it, on which the judgment became final. The parties may agree on another day, as for the pre-emption.
    [L:1979:2 art. 1] «I termini decorrono dalla comunicazione scritta dell'adesione del terzo acquirente, o di successivo
    avente causa, alla dichiarazione di riscatto, oppure, ove sorga contestazione, dal passaggio in giudicato della
    sentenza che riconosce il diritto.» -/
def redemptionPriceBy (settled : Date) : Date := plainExpiry settled (.months 6)

/-- A regular notice with a price no higher than that of the sale closes the way to redemption, whenever the sale is
    registered. -/
theorem honest_notice_protects_the_buyer (h : Bool) (n : Notice) (p : NatCents) (r : Option Date) (d : Date)
    (hr : n.regular = true) (hp : n.price ≤ p) : mayRedeem h (some n) p r d = false := by
  simp [mayRedeem, hr, hp]

/-- As long as the sale is not registered, an owner who told nothing leaves the buyer exposed without limit of time in this
    article. -/
theorem unregistered_sale_stays_exposed (p : NatCents) (d : Date) : mayRedeem true none p none d = true := rfl

end ItalianLaw.Civil.FarmPreemption
