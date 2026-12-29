import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Supply of food, and subcontracted supply

Two laws that protect the weaker side of a chain of enterprises. D.Lgs. 198/2021 for the sale of agricultural and food
products: written form, least duration, days for payment, forbidden practices, sales below cost. L. 192/1998 for
subcontracting (*subfornitura*): written form, days for payment, passing the work on, void clauses, abuse of economic
dependence.

    COVERS DLGS:2021:198 1-7
    COVERS L:1998:192 1-9
    LEFT OUT DLGS:2021:198 2: definitions of public authority, turnover, inspectorate and average cost; only the others are used
    LEFT OUT DLGS:2021:198 3: paragraphs 6 to 6-quater (annex of buying centres, rules of wholesale markets)
    LEFT OUT DLGS:2021:198 6: the four criteria of paragraph 2 for a contract in good faith, and the advertising label of paragraph 3
    LEFT OUT DLGS:2021:198 10: the fines, outside the range; one sentence is used for the oral contract
    LEFT OUT DLGS:2002:231 4: only paragraph 4, on public debtors; the rest is in Civil/Interest
    LEFT OUT L:1998:192 3: discounts for early payment, and the order for payment enforceable at once (paragraph 4)
    LEFT OUT L:1998:192 5: complaints of the client, within the terms of the contract and of the general law (paragraph 4)
    LEFT OUT L:1998:192 7: who owns the design and bears its risk; no limit, form or time
    LEFT OUT L:1998:192 8: payment of value added tax
    LEFT OUT L:1998:192 9: powers of the competition authority and the competent court

Not modelled: the principles of art. 3(1) of D.Lgs. 198/2021 (fairness, prices that take account of the costs of production),
which name no measure.
-/

namespace ItalianLaw.Business.SupplyChains

open ItalianLaw.Core

/-! ## Food: scope and form -/

/-- A supply of agricultural or food products. -/
structure FoodSale where
  supplierInItaly : Bool
  buyerInItaly : Bool
  buyerIsConsumer : Bool
  /-- Goods handed over and price paid at the same moment. -/
  cashAndCarry : Bool
  /-- Delivered by a farmer or fisher to a cooperative or producers' organization of which he is a member. -/
  memberToOwnBody : Bool
  deriving DecidableEq, Repr

/-- Whether the decree applies. The size of the parties does not matter.
    [DLGS:2021:198 art. 1] «si applicano alla cessione di prodotti agricoli ed alimentari, eseguite da fornitori che siano
    stabiliti nel territorio nazionale o da fornitori che siano stabiliti in altri Stati membri o in Paesi terzi quando
    l'acquirente e' stabilito in Italia, indipendentemente dal fatturato dei fornitori e degli acquirenti», «non si applica
    ai contratti di cessione direttamente conclusi tra fornitori e consumatori» -/
def FoodSale.decreeApplies (s : FoodSale) : Bool := (s.supplierInItaly || s.buyerInItaly) && !s.buyerIsConsumer

/-- Whether it is a *contratto di cessione* in the sense of artt. 3 and 4, on form, duration and days for payment.
    [DLGS:2021:198 art. 2] «ad eccezione di quelli conclusi con il consumatore, delle cessioni con contestuale consegna e
    pagamento del prezzo pattuito, nonche' dei conferimenti di prodotti agricoli ed alimentari da parte di imprenditori
    agricoli e ittici a cooperative di cui essi sono soci o ad organizzazioni di produttori» -/
def FoodSale.isSupplyContract (s : FoodSale) : Bool := s.decreeApplies && !s.cashAndCarry && !s.memberToOwnBody

/-- What a clause contrary to artt. 3, 4, 5 and 7 is worth: void, and the contract stays.
    [DLGS:2021:198 art. 1] «E' nulla qualunque pattuizione o clausola contrattuale contraria alle predette disposizioni. La
    nullita' della clausola non comporta la nullita' del contratto.» They hold «qualunque sia la legge applicabile al contratto
    di cessione». -/
structure Outcome where
  clauseStands : Bool
  contractStands : Bool
  deriving DecidableEq, Repr

def outcomeOf (clauseContrary : Bool) : Outcome := ⟨!clauseContrary, true⟩

/-- What the contract states in writing. -/
structure FoodContent where
  duration : Bool
  quantity : Bool
  characteristics : Bool
  /-- Fixed, or to be determined by criteria in the contract. -/
  price : Bool
  delivery : Bool
  payment : Bool
  deriving DecidableEq, Repr

def FoodContent.complete (c : FoodContent) : Bool :=
  c.duration && c.quantity && c.characteristics && c.price && c.delivery && c.payment

/-- Where the content is written down. -/
inductive FoodForm where
  /-- A deed in writing; `beforeDelivery`: made before the delivery. -/
  | writtenContract (beforeDelivery : Bool)
  /-- Transport or delivery documents, invoices, orders. `frameworkAgreed`: the content was agreed in a framework
      agreement. -/
  | documents (frameworkAgreed : Bool)
  | oral
  deriving DecidableEq, Repr

/-- Whether the duty of form and content is met.
    [DLGS:2021:198 art. 3] «sono conclusi obbligatoriamente mediante atto scritto stipulato prima della consegna dei prodotti
    ceduti ed indicano la durata, le quantita' e le caratteristiche del prodotto venduto, il prezzo, che puo' essere fisso o
    determinabile sulla base di criteri stabiliti nel contratto, le modalita' di consegna e di pagamento», «documenti di
    trasporto o di consegna, fatture, ordini di acquisto», «a condizione che gli elementi contrattuali di cui ai commi 1 e 2
    siano concordati tra acquirente e fornitore mediante un accordo quadro» -/
def FoodForm.dutyMet (c : FoodContent) : FoodForm → Bool
  | .writtenContract beforeDelivery => beforeDelivery && c.complete
  | .documents frameworkAgreed => frameworkAgreed && c.complete
  | .oral => false

/-- Whether the contract is valid as to its form; `none` where the duty is not met: art. 1 makes void the clause that is
    contrary to art. 3, but no article says that a contract without the form is void. Art. 10 fines it and lets it be repeated
    in writing.
    [DLGS:2021:198 art. 10] «la ripetizione in forma scritta del contratto concluso oralmente» -/
def FoodForm.valid (c : FoodContent) (f : FoodForm) : Option Bool := if f.dutyMet c then some true else none

/-! ## Food: duration -/

/-- Why a term under twelve months may stand. -/
inductive ShortTerm where
  | noReason
  /-- A reasoned exception, agreed by the parties or resulting from a contract made with the help of the professional
      organizations named by the law. -/
  | reasonedException
  /-- A condition of a framework agreement made by those organizations. -/
  | organizationsFramework
  /-- The buyer serves food and drink in a public establishment. -/
  | restaurantBuyer
  deriving DecidableEq, Repr

/-- Duration in months of a contract that states `agreed` months. `none` if it states none: the text extends a term that is too
    short, and does not speak of one that is missing.
    [DLGS:2021:198 art. 3] «La durata dei contratti di cessione non puo' essere inferiore a dodici mesi, salvo deroga motivata,
    anche in ragione della stagionalita' dei prodotti oggetto di cessione, concordata dalle parti contraenti o risultante da un
    contratto stipulato con l'assistenza delle rispettive organizzazioni professionali maggiormente rappresentative», «Nell'ipotesi
    in cui il contratto abbia una durata inferiore a quella minima, all'infuori delle deroghe espressamente ammesse dal presente
    comma, essa si considera comunque pari a dodici mesi. Il presente comma non si applica ai contratti di cessione ove la parte
    acquirente esercita l'attivita' di somministrazione di alimenti e bevande in un pubblico esercizio»
    [DLGS:2021:198 art. 3] «Fermo restando quanto disposto dagli articoli 4 e 5, sono fatte salve le condizioni contrattuali,
    comprese quelle relative ai prezzi stabiliti nel rispetto dei costi di produzione sostenuti», «definite nell'ambito di accordi
    quadro»; «sono fatte salve le funzioni e le competenze dell'Autorita' garante»
    Reading adopted: a shorter term is one of the conditions kept by the framework agreements of the organizations. The other
    reading is that only the exceptions «espressamente ammesse dal presente comma» count. -/
def foodDuration (why : ShortTerm) (agreed : Option Nat) : Option Nat :=
  match why with
  | .noReason => agreed.map (max 12)
  | _ => agreed

theorem food_duration_least (a n : Nat) (h : foodDuration .noReason (some a) = some n) : 12 ≤ n ∧ a ≤ n := by
  simp only [foodDuration, Option.map_some, Option.some.injEq] at h
  omega

/-- A term of a year or more is never touched. -/
theorem long_term_as_agreed (w : ShortTerm) (a : Nat) (h : 12 ≤ a) : foodDuration w (some a) = some a := by
  cases w <;> simp [foodDuration, Nat.max_eq_right h]

/-! ## Food: days for payment -/

/-- Meat measured by water activity (in thousandths) and pH (in hundredths).
    [DLGS:2021:198 art. 2] «aw superiore a 0,95 e pH superiore a 5,2 oppure aw superiore a 0,91 oppure pH uguale o superiore a
    4,5» -/
def perishableMeat (aw pH : Nat) : Bool :=
  (decide (950 < aw) && decide (520 < pH)) || decide (910 < aw) || decide (450 ≤ pH)

/-- FINDING: the first of the three tests for meat decides nothing: whatever passes it also passes each of the other two. -/
theorem first_meat_test_idle (aw pH : Nat) :
    perishableMeat aw pH = (decide (910 < aw) || decide (450 ≤ pH)) := by
  rw [Bool.eq_iff_iff]
  simp only [perishableMeat, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- One description of a product. A product that fits several of them is paid as perishable if one of them is. -/
inductive Product where
  /-- By nature or processing it may become unfit for sale within `days` days from harvest, production or processing. -/
  | byNature (days : Nat)
  | meat (aw pH : Nat)
  /-- Prepacked, with an expiry date or least shelf life of `days` days. -/
  | prepacked (days : Nat)
  /-- Loose, also if wrapped or chilled; `treatedToLast`: treated to last longer than sixty days. -/
  | loose (treatedToLast : Bool)
  | milk
  | other
  deriving DecidableEq, Repr

/-- Whether the shorter time for payment applies.
    [DLGS:2021:198 art. 2] «potrebbero diventare inadatti alla vendita entro 30 giorni dalla raccolta, produzione o
    trasformazione»
    [DLGS:2021:198 art. 4] «preconfezionati che riportano una data di scadenza o un termine minimo di conservazione non superiore a
    sessanta giorni; b) sfusi, anche se posti in involucro protettivo o refrigerati, non sottoposti a trattamenti atti a
    prolungare la durabilita' degli stessi per un periodo superiore a sessanta giorni», «d) tutti i tipi di latte» -/
def Product.paidAsPerishable : Product → Bool
  | .byNature days => decide (days ≤ 30)
  | .meat aw pH => perishableMeat aw pH
  | .prepacked days => decide (days ≤ 60)
  | .loose treatedToLast => !treatedToLast
  | .milk => true
  | .other => false

/-- Whether deliveries are periodic, with the payments left out of the ban for these only.
    [DLGS:2021:198 art. 4] «Il divieto di cui al comma 1, lettera a), non si applica ai pagamenti», «nel quadro di programmi di
    distribuzione di prodotti ortofrutticoli e di latte destinati alle scuole», «effettuati da enti pubblici che forniscono
    assistenza sanitaria», «tra fornitori di uve o mosto per la produzione di vino e i loro acquirenti diretti» if the terms are in
    model contracts binding before 2019 and renewed without harm to the suppliers and the contracts are, or become, «pluriennali». -/
inductive Delivery where
  | single
  | periodic (exempt : Bool)
  deriving DecidableEq, Repr

/-- A debtor that is a public administration for schools or health, with an express agreement on a longer time that the nature
    or features of the contract justify. Not modelled: the days of that article run from the invoice or other events.
    [DLGS:2021:198 art. 4] «in cui il debitore e' una pubblica amministrazione del settore scolastico e sanitario, e' fatto salvo
    quanto previsto dall'articolo 4, comma 4, del decreto legislativo n. 231 del 2002»
    [DLGS:2002:231 art. 4] «le parti possono pattuire, purche' in modo espresso, un termine per il pagamento superiore a quello
    previsto dal comma 2, quando cio' sia oggettivamente giustificato dalla natura particolare del contratto o da talune sue
    caratteristiche. In ogni caso i termini di cui al comma 2 non possono essere superiori a sessanta giorni.» -/
abbrev PublicAgreement := Bool

/-- Most days for payment; `none`: this decree sets no limit.
    [DLGS:2021:198 art. 4] «il versamento del corrispettivo, da parte dell'acquirente di prodotti agricoli e alimentari
    deperibili, dopo oltre trenta giorni», «il versamento del corrispettivo, da parte dell'acquirente di prodotti agricoli e
    alimentari non deperibili, dopo oltre sessanta giorni» -/
def maxDays (p : Product) (d : Delivery) (publicAgreement : PublicAgreement) : Option Nat :=
  if d = .periodic true then none
  else some (if p.paidAsPerishable && !publicAgreement then 30 else 60)

/-- FINDING: the payments left out by paragraph 3 are left out of letter a) only. The same buyer, a public health body or a
    maker of wine, stays bound to the days of letter b) for a single delivery. -/
theorem exemption_only_for_periodic (p : Product) (a : PublicAgreement) :
    maxDays p (.periodic true) a = none ∧ maxDays p .single a ≠ none := by
  simp [maxDays]

/-- Whether a clause that sets `days` days stands, as far as this decree goes. If it is void, the decree does not say what term
    takes its place; interest runs from the day after the greatest one (`lateRate`). -/
def paymentClauseStands (p : Product) (d : Delivery) (a : PublicAgreement) (days : Nat) : Bool :=
  match maxDays p d a with
  | none => true
  | some m => decide (days ≤ m)

/-- What may be agreed for a perishable product may be agreed for any other. -/
theorem perishable_is_stricter (p q : Product) (d : Delivery) (a : PublicAgreement) (n : Nat)
    (hq : q.paidAsPerishable = false) (h : paymentClauseStands p d a n = true) :
    paymentClauseStands q d a n = true := by
  unfold paymentClauseStands maxDays at *
  by_cases hd : d = .periodic true
  · simp [hd]
  · cases hp : p.paidAsPerishable <;> cases a <;> simp_all <;> omega

/-- Day from which the days for payment run. `amountSet`: day on which the sum due was fixed. A period of delivery longer than a
    month counts for a month.
    [DLGS:2021:198 art. 4] «dal termine del periodo di consegna convenuto in cui le consegne sono state effettuate, che in ogni
    caso non puo' essere superiore a un mese», «dalla data di consegna oppure dopo oltre trenta giorni dalla data in cui e'
    stabilito l'importo da corrispondere, a seconda di quale delle due date sia successiva»
    Reading adopted: a longer period is cut to a month from its first day, that day not counted; the text says only that it
    cannot be longer, not how the month is counted. -/
def singleStart (delivered amountSet : Date) : Date := Date.max delivered amountSet

@[inherit_doc singleStart]
def periodicStart (periodBegins periodEnds amountSet : Date) : Date :=
  Date.max (Date.min periodEnds (plainExpiry periodBegins (.months 1))) amountSet

/-- Last day for payment: a term for performance, so a last day that is a holiday is put off. -/
def payBy (start : Date) (days : Nat) : Date := civilExpiry start (.days days)

/-- A buyer cannot gain time with a longer period of delivery. -/
theorem long_period_gains_nothing (b e₁ e₂ s : Date)
    (h₁ : plainExpiry b (.months 1) ≤ e₁) (h₂ : plainExpiry b (.months 1) ≤ e₂) :
    (periodicStart b e₁ s).toEpochDays = (periodicStart b e₂ s).toEpochDays := by
  have m : ∀ e : Date, plainExpiry b (.months 1) ≤ e →
      (Date.min e (plainExpiry b (.months 1))).toEpochDays = (plainExpiry b (.months 1)).toEpochDays := by
    intro e he
    exact Int.le_antisymm (Date.min_le_right _ _) (Date.le_min he (Date.le_refl _))
  have mx : ∀ x y : Date, x.toEpochDays = y.toEpochDays →
      (Date.max x s).toEpochDays = (Date.max y s).toEpochDays := by
    intro x y hxy
    apply Int.le_antisymm
    · exact Date.max_le (show x.toEpochDays ≤ _ from hxy ▸ Date.le_max_left y s) (Date.le_max_right y s)
    · exact Date.max_le (show y.toEpochDays ≤ _ from hxy ▸ Date.le_max_left x s) (Date.le_max_right x s)
  exact mx _ _ ((m e₁ h₁).trans (m e₂ h₂).symm)

/-- Two ways to read the rate on a late payment. -/
inductive RateReading where
  /-- *Interessi legali di mora* as this decree defines them: the bare reference rate. -/
  | asDefinedHere
  /-- As the general law on late payment defines them: eight points above it. -/
  | asInGeneralLaw
  deriving DecidableEq, Repr

/-- Yearly rate in basis points on a payment later than the days above, from the day after; `reference`: the reference rate of
    the half-year. No agreement can change it. The text can be read in two ways, and the reading is an input.
    [DLGS:2021:198 art. 4] «Fermo restando il diritto del fornitore di avvalersi dei rimedi previsti in caso di ritardo nei
    pagamenti ai sensi del decreto legislativo 9 ottobre 2002, n. 231», «gli interessi legali di mora che decorrono
    automaticamente dal giorno successivo alla scadenza del termine. In questi casi il saggio degli interessi e' maggiorato di
    ulteriori quattro punti percentuali ed e' inderogabile.»
    [DLGS:2021:198 art. 2] «interessi di mora ad un tasso che e' pari al tasso di riferimento, come definito alla lettera o)»,
    «il tasso di interesse, come definito dalla vigente normativa nazionale di recepimento delle direttive comunitarie in materia
    di lotta contro i ritardi di pagamento nelle transazioni commerciali»
    [DLGS:2002:231 art. 2] «ad un tasso che e' pari al tasso di riferimento maggiorato di otto punti percentuali»
    For the first reading speaks the definition; for the second the word *ulteriori*, which supposes an earlier increase that the
    definition does not contain. -/
def lateRate (r : RateReading) (reference : BasisPoints) : BasisPoints :=
  match r with
  | .asDefinedHere => reference + 400
  | .asInGeneralLaw => reference + 800 + 400

/-- FINDING: by the definition printed in the decree itself the raised rate for food is four points below the ordinary rate of the
    general law on late payment, which the decree leaves open to the supplier; only by the other reading is it higher. The text does
    not settle which one holds. -/
theorem raised_rate_may_be_lower (ref : BasisPoints) :
    lateRate .asDefinedHere ref + 400 = ref + 800 ∧ lateRate .asInGeneralLaw ref = ref + 800 + 400 := by
  constructor <;> simp [lateRate, Nat.add_assoc]

/-! ## Food: forbidden practices -/

/-- What art. 4(1), letters c) to j), forbids whatever the parties agreed. Letters a) and b) are the days for payment. -/
inductive AlwaysForbidden where
  /-- c) The buyer cancels an order of perishables `noticeDays` before. `tooShort`: so short that the supplier may be presumed
      unable to place the goods elsewhere. `agreedNotice`: shorter notice agreed where the ministerial regulation allows it. -/
  | cancelledOrder (noticeDays : Nat) (tooShort : Finding) (agreedNotice : Option Nat)
  /-- d) Either party changes alone frequency, method, place, time or volume of supply, quality, payment, prices, or services. -/
  | unilateralChange
  /-- e) -/
  | paymentUnrelatedToSale
  /-- f) The supplier bears the loss or decay at the buyer's premises or after delivery. -/
  | lossAfterDelivery (supplierAtFault : Bool)
  /-- g) Refusal to confirm in writing the terms, asked for by the supplier. `memberOfBody`: goods due by a member to its own
      organization or cooperative, whose rules have like effects. -/
  | noWrittenConfirmation (memberOfBody : Bool)
  /-- h) -/
  | tradeSecretsMisused
  /-- i) Threat or act of retaliation against a supplier who uses its rights. -/
  | retaliation
  /-- j) The supplier pays for examining the complaints of customers. -/
  | complaintCosts (supplierAtFault : Bool)
  deriving DecidableEq, Repr

/-- Whether it is forbidden. A clause that provides for a forbidden practice is contrary to art. 4, and so void (`outcomeOf`).
    [DLGS:2021:198 art. 4] «con un preavviso talmente breve da far ragionevolmente presumere che il fornitore non possa trovare
    destinazioni alternative per i propri prodotti; un preavviso inferiore a trenta giorni deve essere sempre considerato breve»,
    «i casi particolari, nonche' i settori nei quali le parti di un contratto di cessione possono stabilire termini di preavviso
    inferiori a trenta giorni», «la modifica unilaterale, da parte dell'acquirente o del fornitore, delle condizioni di un contratto
    di cessione», «pagamenti che non sono connessi alla vendita», «purche' tale deterioramento o perdita non siano stati causati da
    negligenza o colpa del fornitore», «il rifiuto, da parte dell'acquirente o del fornitore, di confermare per iscritto le condizioni
    di un contratto di cessione in essere», «salvo che il contratto di cessione riguardi prodotti che devono essere consegnati da un
    socio alla propria organizzazione di produttori o ad una cooperativa della quale sia socio», «di segreti commerciali del
    fornitore», «di ritorsioni commerciali nei confronti del fornitore», «del risarcimento del costo sostenuto per esaminare i
    reclami dei clienti», «benche' non risultino negligenze o colpe da parte di quest'ultimo»
    Reading adopted: a notice that respects a shorter term, agreed where the regulation allows it, is not too short, whatever the
    circumstances; the text does not say whether they still count. -/
def AlwaysForbidden.forbidden : AlwaysForbidden → Option Bool
  | .cancelledOrder notice tooShort agreedNotice =>
      if notice < min 30 (agreedNotice.getD 30) then some true
      else if agreedNotice.any (· < 30) then some false
      else tooShort.decide true false
  | .lossAfterDelivery supplierAtFault | .complaintCosts supplierAtFault => some (!supplierAtFault)
  | .noWrittenConfirmation memberOfBody => some (!memberOfBody)
  | .unilateralChange | .paymentUnrelatedToSale | .tradeSecretsMisused | .retaliation => some true

/-- Outside the regulation a cancellation under thirty days is forbidden whatever the circumstances; from thirty days on they
    decide. -/
theorem thirty_days_notice (n : Nat) (f : Finding) :
    (n < 30 → (AlwaysForbidden.cancelledOrder n f none).forbidden = some true) ∧
    (30 ≤ n → (AlwaysForbidden.cancelledOrder n f none).forbidden = f.decide true false) := by
  constructor
  · intro h; simp [AlwaysForbidden.forbidden, h]
  · intro h
    have : ¬ n < 30 := by omega
    simp [AlwaysForbidden.forbidden, this]

/-- What art. 4(4) forbids unless it was agreed. -/
inductive ForbiddenUnlessAgreed where
  /-- a) Unsold goods go back without payment for them or for their disposal. -/
  | unsoldReturned
  /-- b) Payment for storage, display, listing or putting on the market. -/
  | listingFee
  /-- c) Cost of discounts in a promotion. `announced`: the buyer named the period and the quantity expected at the lower price
      before it. -/
  | discountCosts (announced : Bool)
  /-- d) -/
  | advertisingCosts
  /-- e) -/
  | marketingCosts
  /-- f) Staff to arrange the selling space for the supplier's goods. -/
  | staffCosts
  deriving DecidableEq, Repr

/-- `agreedClearly`: agreed before, in clear and unambiguous terms, in the contract, the framework agreement or a later one.
    [DLGS:2021:198 art. 4] «salvo che esse siano state precedentemente concordate da fornitore e acquirente, nel contratto di
    cessione, nell'accordo quadro ovvero in un altro accordo successivo, in termini chiari ed univoci», «a meno che, prima di una
    promozione avviata dall'acquirente, quest'ultimo ne specifichi il periodo e indichi la quantita' prevista dei prodotti agricoli e
    alimentari da ordinare a prezzo scontato»
    Reading adopted: for discounts either of the two is enough, as the words stand; the other reading asks for both.
    On request the buyer also gives «una stima per iscritto dei pagamenti unitari o dei pagamenti complessivi». -/
def ForbiddenUnlessAgreed.forbidden (p : ForbiddenUnlessAgreed) (agreedClearly : Bool) : Bool :=
  !agreedClearly && p != .discountCosts true

/-- A clear clause saves every practice of paragraph 4; in paragraph 1 the agreement does not count. -/
theorem clear_clause_saves (p : ForbiddenUnlessAgreed) : p.forbidden true = false := by simp [ForbiddenUnlessAgreed.forbidden]

/-- The further practices of art. 5. `Finding`: a court assesses the word quoted in `forbidden`. -/
inductive OtherPractice where
  /-- a) Electronic tenders and auctions with double reduction. -/
  | doubleReductionAuction
  /-- b) Terms imposed that weigh too much on the seller; `belowCost`: prices below the costs of production are imposed. -/
  | burdensomeTerms (belowCost : Bool) (excessive : Finding)
  /-- c) A condition of art. 168(4) of Regulation (EU) 1308/2013 is left out of the contract. -/
  | conditionOmitted
  /-- d) -/
  | unjustifiedTerms (unjustified : Finding)
  /-- e) -/
  | unequalTerms (equivalent : Finding)
  /-- f), i) Services or conditions without connection with the supply. -/
  | unconnectedServices (unconnected : Finding)
  /-- g) -/
  | undueUnilateralBenefit (undue : Finding)
  /-- h) Any other unfair conduct. -/
  | otherUnfair (unfair : Finding)
  /-- j) Late interest or costs of recovery excluded to the harm of the creditor. -/
  | lateInterestExcluded
  /-- k) A least time after delivery before the supplier may issue the invoice. `lotsInOneMonth`: goods delivered in several lots in
      one month, and the invoice may follow the last one. -/
  | invoiceDelayed (lotsInOneMonth : Bool)
  /-- l) -/
  | riskShifted (unjustifiedAndDisproportionate : Finding)
  /-- m) Expiry dates too near, imposed on the buyer. -/
  | shortExpiry (tooShort : Finding)
  /-- n), o), p) An assortment, new products or a privileged place on the shelf imposed on the buyer. -/
  | assortmentImposed
  deriving DecidableEq, Repr

/-- [DLGS:2021:198 art. 5] «gare e aste elettroniche a doppio ribasso; b) l'imposizione di condizioni contrattuali eccessivamente gravose
    per il venditore, ivi compresa quella di vendere prodotti agricoli e alimentari a prezzi al di sotto dei costi di produzione; c)
    l'omissione», «ingiustificatamente gravose; e) l'applicazione di condizioni oggettivamente diverse per prestazioni equivalenti»,
    «non abbiano alcuna connessione», «indebite prestazioni unilaterali», «ogni ulteriore condotta commerciale sleale», «l'esclusione
    dell'applicazione di interessi di mora a danno del creditore o delle spese di recupero dei crediti; k) la previsione nel contratto di
    una clausola che obbligatoriamente imponga al fornitore, successivamente alla consegna dei prodotti, un termine minimo prima di poter
    emettere la fattura, fatto salvo il caso di consegna dei prodotti in piu' quote nello stesso mese, nel qual caso la fattura potra'
    essere emessa solo successivamente all'ultima consegna del mese; l) l'imposizione di un trasferimento ingiustificato e
    sproporzionato del rischio economico», «con date di scadenza troppo brevi», «vincoli contrattuali per il mantenimento di un
    determinato assortimento», «dell'inserimento di prodotti nuovi nell'assortimento», «di posizioni privilegiate» -/
def OtherPractice.forbidden : OtherPractice → Option Bool
  | .doubleReductionAuction | .conditionOmitted | .lateInterestExcluded | .assortmentImposed => some true
  | .burdensomeTerms belowCost excessive => if belowCost then some true else excessive.decide true false
  | .invoiceDelayed lotsInOneMonth => some (!lotsInOneMonth)
  | .unjustifiedTerms f | .unequalTerms f | .unconnectedServices f | .undueUnilateralBenefit f | .otherUnfair f | .riskShifted f
  | .shortExpiry f => f.decide true false

/-- A price imposed below the costs of production needs no further assessment. -/
theorem below_cost_imposed (f : Finding) : (OtherPractice.burdensomeTerms true f).forbidden = some true := rfl

/-- Whether an agreement counts as putting the principles of fairness into practice, if artt. 3, 4, 5 and 7 are respected.
    `chainMonths`: duration of an agreement of the whole chain, if it is one.
    [DLGS:2021:198 art. 6] «Fermo restando il rispetto delle disposizioni di cui agli articoli 3, 4, 5 e 7», «gli accordi ed i contratti
    di filiera che abbiano durata di almeno tre anni nonche' i contratti di cui all'articolo 3, conformi alle condizioni contrattuali
    definite nell'ambito degli accordi quadro ovvero che siano conclusi con l'assistenza delle rispettive organizzazioni
    professionali» -/
def goodPractice (rulesRespected : Bool) (chainMonths : Option Nat) (asInFramework withOrganizations : Bool) : Bool :=
  rulesRespected && (chainMonths.any (36 ≤ ·) || asInFramework || withOrganizations)

/-! ## Food sold below cost -/

/-- Whether fresh and perishable food may be sold below cost.
    [DLGS:2021:198 art. 7] «Fermo restando quanto previsto dal decreto legislativo 31 marzo 1998, n. 114», «e' consentita solo nel caso di
    prodotto invenduto a rischio di deperibilita' oppure nel caso di operazioni commerciali programmate e concordate con il fornitore
    in forma scritta»
    «E', in ogni caso, vietato imporre al fornitore condizioni contrattuali tali da far ricadere sullo stesso le conseguenze
    economiche» of decay or loss that is not due to its negligence. -/
def belowCostAllowed (unsoldAtRisk plannedInWritingWithSupplier : Bool) : Bool := unsoldAtRisk || plannedInWritingWithSupplier

/-- Price that takes the place of the agreed one if the sale was not allowed.
    [DLGS:2021:198 art. 7] «il prezzo stabilito dalle parti e' sostituito di diritto, ai sensi dell'articolo 1339 del codice civile, dal
    prezzo risultante dalle fatture d'acquisto oppure, qualora non sia possibile il riscontro con le fatture d'acquisto, dal prezzo
    calcolato sulla base dei costi medi di produzione rilevati dall'Istituto di servizi per il mercato agricolo alimentare - ISMEA
    ovvero, in mancanza di quest'ultimo, dal prezzo medio praticato per prodotti similari nel mercato di riferimento» -/
def priceAfter (allowed : Bool) (agreed : NatCents) (invoice averageCost : Option NatCents) (market : NatCents) : NatCents :=
  if allowed then agreed else invoice.getD (averageCost.getD market)

/-- An invoice decides alone. -/
theorem invoice_first (a i m : NatCents) (c : Option NatCents) : priceAfter false a (some i) c m = i := rfl

/-! ## Subcontracting: scope and form -/

/-- What the enterprise undertakes for its client. -/
inductive Work where
  /-- To work on semi-finished products or raw materials supplied by the client. -/
  | processing
  /-- To supply products or services to be built into, or used in, the client's activity or a complex product. -/
  | supply
  /-- Raw materials, public utilities, or capital goods that are not equipment. -/
  | excluded
  deriving DecidableEq, Repr

/-- Whether the contract is one of *subfornitura*. `clientDesign`: carried out according to designs, technical knowledge, models or
    prototypes of the client. `none`: processing without them, since the words on the design may go with the supply alone or with
    both.
    [L:1998:192 art. 1] «si impegna a effettuare per conto di una impresa committente lavorazioni su prodotti semilavorati o su materie
    prime forniti dalla committente medesima, o si impegna a fornire all'impresa prodotti o servizi destinati ad essere incorporati o
    comunque ad essere utilizzati nell'ambito dell'attivita' economica del committente o nella produzione di un bene complesso, in
    conformita' a progetti esecutivi, conoscenze tecniche e tecnologiche, modelli o prototipi forniti dall'impresa committente. 2. Sono
    esclusi dalla definizione di cui al comma 1 i contratti aventi ad oggetto la fornitura di materie prime, di servizi di pubblica
    utilita' e di beni strumentali non riconducibili ad attrezzature.» -/
def isSubcontract (w : Work) (clientDesign : Bool) : Option Bool :=
  match w with
  | .excluded => some false
  | .supply => some clientDesign
  | .processing => if clientDesign then some true else none

/-- How the contract was made. -/
structure SubForm where
  /-- Both consents in writing, by fax or other telematic means. -/
  written : Bool
  /-- The client sent a proposal in that form. -/
  writtenProposal : Bool
  /-- The subcontractor began the work or the supplies. -/
  begun : Bool
  /-- It asked for a change of the proposal. -/
  askedForChange : Bool
  deriving DecidableEq, Repr

/-- [L:1998:192 art. 2] «deve essere stipulato in forma scritta a pena di nullita'. Costituiscono forma scritta le comunicazioni degli atti
    di consenso alla conclusione o alla modificazione dei contratti effettuate per telefax o altra via telematica», «che tuttavia inizia
    le lavorazioni o le forniture, senza che abbia richiesto la modificazione di alcuno dei suoi elementi, il contratto si considera
    concluso per iscritto agli effetti della presente legge e ad esso si applicano le condizioni indicate nella proposta, ferma restando
    l'applicazione dell'articolo 1341 del codice civile»
    In a continuing contract each order needs the same form: «anche gli ordinativi relativi alle singole forniture devono essere comunicati
    dal committente al fornitore in una delle forme previste al comma 1 e anche ad essi si applica quanto disposto dallo stesso comma 1». -/
def SubForm.valid (f : SubForm) : Bool := f.written || (f.writtenProposal && f.begun && !f.askedForChange)

/-- What the subcontractor is owed besides the price of a valid contract: if the contract is void for want of form, the work done and
    the expenses made in good faith.
    [L:1998:192 art. 2] «il subfornitore ha comunque diritto al pagamento delle prestazioni gia' effettuate e al risarcimento delle spese
    sostenute in buona fede ai fini dell'esecuzione del contratto» -/
def owedIfVoid (f : SubForm) (workDone goodFaithExpenses : NatCents) : NatCents :=
  if f.valid then 0 else workDone + goodFaithExpenses

/-- By starting to work on a written proposal without a word the subcontractor accepts it; by asking for a change and starting all the
    same it works under a void contract. -/
theorem starting_is_accepting :
    SubForm.valid ⟨false, true, true, false⟩ = true ∧ SubForm.valid ⟨false, true, true, true⟩ = false := by decide

/-- Whether the contract says what it must; what follows if it does not is not said. `clearPrice`: determined, or to be determined, clearly
    and precisely.
    [L:1998:192 art. 2] «in modo chiaro e preciso, tale da non ingenerare incertezze», «i requisiti specifici del bene o del servizio
    richiesti dal committente», «il prezzo pattuito; c) i termini e le modalita' di consegna, di collaudo e di pagamento» -/
def subContentMet (requirements clearPrice deliveryTestingPayment : Bool) : Bool :=
  requirements && clearPrice && deliveryTestingPayment

/-! ## Subcontracting: payment -/

/-- Most days for payment. `collective`: days set by a national agreement for the sector, or by a local one signed at the chamber of
    commerce.
    [L:1998:192 art. 3] «Il prezzo pattuito deve essere corrisposto in un termine che non puo' eccedere i sessanta giorni dal momento della
    consegna del bene o della comunicazione dell'avvenuta esecuzione della prestazione. Tuttavia, puo' essere fissato un diverso termine,
    non eccedente i novanta giorni, in accordi nazionali per settori e comparti specifici», «in ogni caso non eccedente i novanta giorni,
    in accordi riferiti al territorio di competenza della camera di commercio» -/
def subMaxDays (collective : Option Nat) : Nat :=
  match collective with
  | none => 60
  | some d => min 90 d

/-- Last day for payment when the contract says `agreed` days; `start`: delivery, or notice that the work is done. A longer term gives no
    more time than the greatest one: the price must be paid within it. -/
def subPayBy (start : Date) (collective agreed : Option Nat) : Date :=
  civilExpiry start (.days (min (subMaxDays collective) (agreed.getD (subMaxDays collective))))

/-- No agreement gives more than ninety days. -/
theorem never_beyond_ninety (c : Option Nat) : subMaxDays c ≤ 90 := by
  cases c <;> simp [subMaxDays]
  omega

/-- Yearly rate on a late payment, in basis points; `ecb`: rate of the main refinancing operations for the half-year. An agreement counts
    only if it gives more.
    [L:1998:192 art. 3] «senza bisogno di costituzione in mora», «maggiorato di otto punti percentuali, salva la pattuizione tra le parti di
    interessi moratori in misura superiore e salva la prova del danno ulteriore» -/
def subLateRate (ecb : BasisPoints) (agreed : Option BasisPoints) : BasisPoints := max (ecb + 800) (agreed.getD 0)

theorem sub_rate_floor (e : BasisPoints) (a : Option BasisPoints) : e + 800 ≤ subLateRate e a := Nat.le_max_left _ _

/-- Penalty for a delay of `days` days beyond the agreed term, on the sum paid late. Rounded down to the cent, on which the text is silent.
    `none` at thirty days exactly: the words can mean a delay that reaches thirty days or one that goes beyond them.
    [L:1998:192 art. 3] «Ove il ritardo nel pagamento ecceda di trenta giorni il termine convenuto, il committente incorre, inoltre, in una
    penale pari al 5 per cento dell'importo in relazione al quale non ha rispettato i termini.» -/
def latePenalty (days : Nat) (sum : NatCents) : Option NatCents :=
  if days < 30 then some 0 else if days = 30 then none else some (applyBpsFloor sum 500)

/-- The whole penalty falls due at once: on 10 000 euros, nothing after twenty-nine days and 500 euros after thirty-one. -/
theorem penalty_cliff :
    latePenalty 29 (euros 10000) = some 0 ∧ latePenalty 31 (euros 10000) = some (euros 500) := by decide

/-- Whether the price has to be adjusted, also if the contract is silent.
    [L:1998:192 art. 3] «su richiesta del committente, significative modifiche e varianti che comportino comunque incrementi dei costi, il
    subfornitore avra' diritto ad un adeguamento del prezzo anche se non esplicitamente previsto dal contratto» -/
def priceAdjusted (askedByClient costsRise : Bool) (significant : Finding) : Option Bool :=
  if askedByClient && costsRise then significant.decide true false else some false

/-! ## Subcontracting: passing the work on -/

/-- Whether an agreement stands by which the subcontractor passes on a `share` (basis points of the value). `measure`: share named by the
    parties in the main contract. `none`: they named less than half, and the share is between the two; the text speaks only of a greater
    measure.
    [L:1998:192 art. 4] «senza l'autorizzazione del committente per una quota superiore al 50 per cento del valore della fornitura, salvo che le
    parti nel contratto non abbiano indicato una misura maggiore. 2. Gli accordi con cui il subfornitore affidi ad altra impresa
    l'esecuzione delle proprie prestazioni in violazione di quanto stabilito al comma 1 sono nulli.» -/
def passingOnStands (authorized : Bool) (measure : Option BasisPoints) (share : BasisPoints) : Option Bool :=
  if authorized then some true
  else if max 5000 (measure.getD 0) < share then some false
  else if measure.getD 5000 < share then none
  else some true

/-- Up to half needs no authorization if the contract is silent; beyond it the agreement is void. -/
theorem half_may_be_passed_on (s : BasisPoints) :
    passingOnStands false none s = some (decide (s ≤ 5000)) := by
  unfold passingOnStands
  by_cases h : s ≤ 5000
  · have : ¬ 5000 < s := Nat.not_lt.mpr h
    simp [h, this]
  · have : 5000 < s := Nat.lt_of_not_le h
    simp [h, this]

/-- Whether the days for payment in the second contract, itself one of *subfornitura*, stand against those of the main one.
    [L:1998:192 art. 4] «I termini di pagamento di detto nuovo contratto di subfornitura non possono essere peggiorativi di quelli contenuti nel
    contratto di subfornitura principale.» -/
def secondTermAllowed (mainDays secondDays : Nat) : Bool := decide (secondDays ≤ mainDays)

/-! ## Subcontracting: void clauses -/

inductive SubClause where
  /-- One party may change terms of the contract alone. -/
  | unilateralChange
  /-- The client may specify quantities and times. `withNoticeAndLimits`: with notice, and within terms and limits fixed in the contract. -/
  | clientSpecifies (withNoticeAndLimits : Bool)
  /-- Withdrawal from a continuing contract. -/
  | withdrawal (fairNotice : Finding)
  /-- The subcontractor gives industrial or intellectual property rights to the client. -/
  | rightsToClient (fairPrice : Finding)
  /-- The subcontractor does not answer for the working and quality of what it made. -/
  | noLiabilityForOwnWork
  /-- It answers for defects of materials or tools of the client; `reported`: that it reported in good time. -/
  | liableForClientMaterials (reported : Bool)
  deriving DecidableEq, Repr

/-- Whether the clause stands; `none` while an assessment is missing.
    [L:1998:192 art. 6] «E' nullo il patto tra subfornitore e committente che riservi ad uno di essi la facolta' di modificare unilateralmente una o
    piu' clausole del contratto di subfornitura. Sono tuttavia validi gli accordi contrattuali che consentano al committente di precisare,
    con preavviso ed entro termini e limiti contrattualmente prefissati, le quantita' da produrre ed i tempi di esecuzione della
    fornitura.» «la facolta' di recesso senza congruo preavviso», «senza congruo corrispettivo, di diritti di privativa industriale o
    intellettuale»
    [L:1998:192 art. 5] «Il subfornitore ha la responsabilita' del funzionamento e della qualita' della parte o dell'assemblaggio da lui prodotti»,
    «non puo' essere ritenuto responsabile per difetti di materiali o attrezzi fornitigli dal committente per l'esecuzione del contratto,
    purche' li abbia tempestivamente segnalati al committente. 3. Ogni pattuizione contraria ai commi 1 e 2 e' da ritenersi nulla.» -/
def SubClause.stands : SubClause → Option Bool
  | .unilateralChange | .noLiabilityForOwnWork => some false
  | .clientSpecifies withNoticeAndLimits => some withNoticeAndLimits
  | .withdrawal f | .rightsToClient f => f.decide true false
  | .liableForClientMaterials reported => some (!reported)

/-- The same power of the client is void or valid by its limits alone. -/
theorem limits_make_the_difference (b : Bool) : (SubClause.clientSpecifies b).stands = some true ↔ b = true := by
  simp [SubClause.stands]

/-- Both laws refuse a clause by which one side alone changes the contract. -/
theorem no_unilateral_change :
    AlwaysForbidden.unilateralChange.forbidden = some true ∧ SubClause.unilateralChange.stands = some false := ⟨rfl, rfl⟩

/-! ## Abuse of economic dependence -/

/-- What is known of the dependence of an enterprise on another; the rule is not limited to subcontracting. -/
structure Dependence where
  /-- The other can bring about an excessive imbalance of rights and duties. -/
  found : Finding
  /-- It uses the intermediation of a digital platform with a decisive role to reach users or suppliers. -/
  decisivePlatform : Bool
  /-- Widespread and repeated violation of D.Lgs. 231/2002 to the harm of enterprises. -/
  repeatedLatePayment : Bool
  deriving DecidableEq, Repr

/-- Whether a pact is void for abuse. `abuse`: the pact carries an abuse out, for example by terms without justification or
    discriminating; for a court to assess. Reading adopted: repeated late payment spares the proof of dependence for the pact too,
    although the sentence stands in the paragraph on the competition authority, and spares nothing else.
    [L:1998:192 art. 9] «Il patto attraverso il quale si realizzi l'abuso di dipendenza economica e' nullo.» «Si considera dipendenza economica la
    situazione in cui un impresa sia in grado di determinare, nei rapporti commerciali con un'altra impresa, un eccessivo squilibrio di
    diritti e di obblighi.» «Salvo prova contraria, si presume la dipendenza economica nel caso in cui un'impresa utilizzi i servizi di
    intermediazione forniti da una piattaforma digitale», «nella imposizione di condizioni contrattuali ingiustificatamente gravose o
    discriminatorie», «In caso di violazione diffusa e reiterata della disciplina di cui al decreto legislativo 9 ottobre 2002, n. 231»,
    «l'abuso si configura a prescindere dall'accertamento della dipendenza economica»
    By a note to the article the presumption for platforms applies from 31 October 2022. -/
def pactVoidForAbuse (d : Dependence) (abuse : Finding) : Option Bool :=
  let dependent : Option Bool :=
    if d.repeatedLatePayment then some true
    else match d.found with
      | .unassessed => if d.decisivePlatform then some true else none
      | f => some f.isEstablished
  match dependent, abuse with
  | some false, _ | _, .denied => some false
  | some true, .established => some true
  | _, _ => none

/-- On a decisive platform dependence need not be proved, but it can be disproved. -/
theorem platform_presumption :
    pactVoidForAbuse ⟨.unassessed, true, false⟩ .established = some true ∧
    pactVoidForAbuse ⟨.unassessed, false, false⟩ .established = none ∧
    pactVoidForAbuse ⟨.denied, true, false⟩ .established = some false := by decide

end ItalianLaw.Business.SupplyChains
