import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Tax.Codes

/-!
# Agreements about who bears a tax

Which clauses on registration tax, stamp duty and value added tax are void, who owes the tax to the State whatever the
parties agreed, and what taking over the tax debt of another does. The rules were rewritten in the new codes, which
apply from 1 January 2027 (`Codes.lean`):

* registration tax: artt. 57, 62 and 69 D.P.R. 131/1986 to 31 December 2026, then artt. 58 and 63 D.Lgs. 123/2025 and,
  for the penalty, art. 41 D.Lgs. 173/2024;
* stamp duty: artt. 8, 22 and 23 D.P.R. 642/1972 to 31 December 2026, then artt. 145, 159 and 160 D.Lgs. 123/2025;
* value added tax: artt. 18 and 27 D.P.R. 633/1972 to 31 December 2026, then artt. 55 and 109 D.Lgs. 10/2026;
* taking over a tax debt: art. 8 L. 212/2000 throughout, with art. 1 D.L. 124/2019, then art. 251 D.Lgs. 141/2026.

The new wording is quoted. The old articles were read beside it and say the same on every point used here, except where
a comment names a difference (`Levy.nullityRule`, `Person.owes`, `vatDivisor`). D.L. 124/2019 was repealed on 7 August
2026, before its successor applies, but is printed as in force to 31 December: see `Codes.assessment_gap`.

COVERS DLGS:2025:123 58, 63, 145, 159, 160
COVERS DLGS:2026:10 55, 109
COVERS DLGS:2024:173 41
COVERS DLGS:2026:141 251
COVERS L:2000:212 8
COVERS DPR:1986:131 57, 62, 69
COVERS DPR:1972:642 8, 22, 23
COVERS DPR:1972:633 18, 27
COVERS DL:2019:124 1
LEFT OUT DPR:1986:131 57, 62, 69: in force to 31 December 2026 only; quoted in the wording of their successors
LEFT OUT DPR:1972:642 8, 22, 23: in force to 31 December 2026 only; quoted in the wording of their successors
LEFT OUT DPR:1972:633 18, 27: in force to 31 December 2026 only; quoted in the wording of their successors
LEFT OUT DL:2019:124 1: in force to 31 December 2026 only; quoted in the wording of its successor
LEFT OUT DLGS:2025:123 58: par. 2, tax on judicial orders; par. 6, tax due when a condition is fulfilled; par. 9, deeds with several provisions
LEFT OUT DLGS:2025:123 159: par. 3, stamp duty on electronic invoices issued by a third person, which the supplier owes too
LEFT OUT DLGS:2026:10 55: par. 5, rank of the claim for the tax charged
LEFT OUT DLGS:2026:10 109: par. 1, difference in favour of the taxpayer; par. 2 is used only for the price that includes the tax
LEFT OUT DLGS:2024:173 41: par. 1-bis, contracts mentioned in another deed
LEFT OUT L:2000:212 8: only par. 2 on taking over a tax debt is used; the others are on set-off, limitation, guarantees, records and publication
LEFT OUT DLGS:2026:141 251: par. 4, technical measures; the penalties of par. 3 are named, not computed
-/

namespace ItalianLaw.Tax.TaxPacts

open ItalianLaw.Core

/-! ## Which article makes the clause void -/

inductive Levy where
  | registration | stamp | valueAdded
  deriving DecidableEq, Repr

/-- Act and article that make a contrary agreement void on day `d`; the new acts apply from 1 January 2027.
    [DLGS:2025:123 art. 205] «Le disposizioni del presente testo unico si applicano a decorrere dal 1° gennaio 2027.»
    [DLGS:2026:10 art. 171] «Le disposizioni del presente testo unico si applicano a decorrere dal 1° gennaio 2027.»
    One difference: the old art. 62 spoke of agreements against the whole act on registration tax, penalties included,
    the new art. 63 only of those against its first part; the penalty now stands in another code. Not said by the
    text: whether the day of the agreement or the day of the tax decides. -/
def Levy.nullityRule (l : Levy) (d : Date) : String × String :=
  if d < ⟨2027, 1, 1⟩ then
    match l with
    | .registration => ("DPR:1986:131", "62")
    | .stamp => ("DPR:1972:642", "23")
    | .valueAdded => ("DPR:1972:633", "18")
  else
    match l with
    | .registration => ("DLGS:2025:123", "63")
    | .stamp => ("DLGS:2025:123", "160")
    | .valueAdded => ("DLGS:2026:10", "55")

/-- For registration tax this is the change of act of `Codes.lean`. -/
theorem registration_rule_follows_codes (d : Date) :
    (Levy.registration.nullityRule d).1 = Codes.Field.registrationAndGifts.governing d := by
  unfold Levy.nullityRule
  by_cases h : d < ⟨2027, 1, 1⟩
  · rw [Codes.old_act_governs_before_2027 _ _ h, ite_eq_left h]; rfl
  · rw [Codes.new_code_governs_from_2027 _ _ (Int.not_lt.mp h), ite_eq_right h]; rfl

/-! ## Registration tax: who owes it -/

inductive Deed where
  /-- Any deed that has to be registered and to which none of the next cases applies; the State is no party. -/
  | ordinary
  /-- Registered only in case of use, or presented voluntarily. -/
  | caseOfUseOrVoluntary
  /-- The State is a party, and the tax is not due for a deed that a State administration presented voluntarily. -/
  | withState
  /-- Expropriation, or compulsory transfer of property or of a real right of enjoyment. -/
  | compulsoryTransfer
  deriving DecidableEq, Repr

inductive Person where
  /-- The expropriating body or the acquirer in a compulsory transfer; in other deeds a contracting party. -/
  | acquirer
  | otherParty
  /-- The State as a party (in a compulsory transfer: as the one who expropriates or acquires). -/
  | stateAsParty
  /-- Notary or other official who drew up, received or authenticated the deed. -/
  | publicOfficial
  /-- Who asked for the registration, or in whose interest it was asked. -/
  | requester
  /-- Estate agent, for a private deed without authentication concluded through the agent's activity. -/
  | estateAgent
  /-- User of a building under a financial lease, for the contract by which the lessor acquired it. -/
  | financialLessee
  deriving DecidableEq, Repr

inductive TaxKind where
  | principal | complementary | supplementary
  deriving DecidableEq, Repr

/-- Whether the office may ask this person for the tax.
    [DLGS:2025:123 art. 58] «Oltre ai pubblici ufficiali, che hanno redatto, ricevuto o autenticato l'atto, e ai soggetti
    nel cui interesse fu richiesta la registrazione, sono solidalmente obbligati al pagamento dell'imposta le parti
    contraenti»
    «Gli agenti immobiliari di cui all'articolo 10, comma 1, lettera e), sono solidalmente tenuti al pagamento
    dell'imposta per le scritture private non autenticate di natura negoziale stipulate a seguito della loro attivita'
    per la conclusione degli affari.»
    «L'utilizzatore dell'immobile concesso in locazione finanziaria e' solidalmente obbligato al pagamento del tributo per
    l'immobile»
    «La responsabilita' dei pubblici ufficiali non si estende al pagamento delle imposte complementari e suppletive.»
    «Per gli atti soggetti a registrazione in caso d'uso e per quelli presentati volontariamente alla registrazione,
    obbligato al pagamento dell'imposta e' esclusivamente chi ha richiesto la registrazione.»
    «Nei contratti in cui e' parte lo Stato, obbligata al pagamento dell'imposta e' unicamente l'altra parte contraente,
    anche in deroga all'articolo 8 della legge 27 luglio 1978, n. 392, sempreche' non si tratti di imposta dovuta per atti
    presentati volontariamente per la registrazione dalle amministrazioni dello Stato.»
    «l'imposta e' dovuta solo dall'ente espropriante o dall'acquirente senza diritto di rivalsa, anche in deroga al
    richiamato articolo 8 della legge n. 392 del 1978; l'imposta non e' dovuta se espropriante o acquirente e' lo Stato»
    The old art. 57 names the one who expropriates and the acquirer together, the new text one or the other.
    Not modelled: a complementary tax due for a fact of one party alone, which only that party owes
    (`RegistrationPact.complementaryOnOther`). -/
def Person.owes (p : Person) (d : Deed) (k : TaxKind) : Bool :=
  match d with
  | .caseOfUseOrVoluntary => p == .requester
  | .withState => p == .acquirer || p == .otherParty
  | .compulsoryTransfer => p == .acquirer
  | .ordinary => p != .stateAsParty && (p != .publicOfficial || k == .principal)

/-- In an ordinary deed every contracting party owes the whole; in a contract with the State the State never does. -/
theorem parties_owe (k : TaxKind) :
    Person.owes .acquirer .ordinary k = true ∧ Person.owes .otherParty .ordinary k = true ∧
    Person.owes .stateAsParty .withState k = false := by cases k <;> decide

/-! ## Registration tax: the clause -/

inductive RegistrationPact where
  /-- The tax and any penalties fall on the party in breach (for instance: on the party whose breach makes the
      registration necessary). -/
  | onDefaultingParty
  /-- A party that owes the tax is declared not to owe it to the office. -/
  | releasedTowardsOffice
  /-- The State bears the tax of a contract to which it is a party. `presentedByState`: a State administration presented
      the deed voluntarily. -/
  | onState (presentedByState : Bool)
  /-- The one who expropriates or acquires gets the tax back from the owner. -/
  | refundFromFormerOwner
  /-- Complementary tax due for a fact of one party alone is put on the other party. -/
  | complementaryOnOther
  /-- The parties divide the tax between themselves, or put it on one of them, without regard to a breach. -/
  | sharedAmongParties
  /-- Only the penalty is put on the party that caused it. -/
  | onlyPenaltyOnWhoCausedIt
  deriving DecidableEq, Repr

/-- Whether the clause stands between the parties; `none`: the text does not decide.
    [DLGS:2025:123 art. 63] «I patti contrari alle disposizioni della presente parte I, compresi quelli che pongono
    l'imposta e le eventuali sanzioni a carico della parte inadempiente, sono nulli anche fra le parti.»
    [DLGS:2025:123 art. 58] «L'imposta complementare dovuta per un fatto imputabile soltanto a una delle parti contraenti
    e' a carico esclusivamente di questa.» «senza diritto di rivalsa»
    If a State administration presented the deed voluntarily, the one who asked is the only debtor, so that a clause that
    leaves the tax with the State is not contrary to the article.
    `sharedAmongParties`: art. 58 makes the parties jointly liable to the office and does not say how they divide the tax,
    so it names no rule that the clause breaks; nor does it say that they are free. For some contracts another article
    speaks of the costs: [RD:1942:262 art. 1475] «Le spese del contratto di vendita e le altre accessorie sono a carico del
    compratore, se non e' stato pattuito diversamente.» [L:1978:392 art. 8] «Le spese di registrazione del contratto di
    locazione sono a carico del conduttore e del locatore in parti uguali.»
    `onlyPenaltyOnWhoCausedIt`: the words name the tax and any penalties together, not the penalties alone. -/
def RegistrationPact.stands : RegistrationPact → Option Bool
  | .onDefaultingParty | .releasedTowardsOffice | .refundFromFormerOwner | .complementaryOnOther => some false
  | .onState presentedByState => some presentedByState
  | .sharedAmongParties | .onlyPenaltyOnWhoCausedIt => none

/-- Nothing in the text confirms a clause on this tax except the one on the State's own request. -/
theorem only_one_pact_confirmed (p : RegistrationPact) : p.stands = some true ↔ p = .onState true := by
  cases p with
  | onState b => cases b <;> decide
  | _ => decide

/-- Penalty for registration not asked for (`none`) or asked for so many days late, in hundredths of a cent: this is what
    a clause on the penalties would shift. Reading adopted: a request more than thirty days late is punished like none, since
    only a delay up to thirty days has the lower penalty.
    [DLGS:2024:173 art. 41] «Chi omette la richiesta di registrazione degli atti e dei fatti rilevanti ai fini
    dell'applicazione dell'imposta» «e' punito con la sanzione amministrativa pari al 120 per cento dell'imposta dovuta, con
    un minimo di 250 euro. Se la richiesta di registrazione e' effettuata con ritardo non superiore a trenta giorni, si
    applica la sanzione amministrativa del 45 per cento dell'ammontare delle imposte dovute, con un minimo di 150 euro.»
    The old art. 69 has the same percentages for violations from 1 September 2024; its wording with the two minimum sums is
    in force only from 13 June 2025. -/
def registrationPenalty (tax : NatCents) (daysLate : Option Nat) : Nat :=
  if daysLate = some 0 then 0
  else if daysLate.any (fun n => decide (n ≤ 30)) then max (tax * 45) (euros 150 * 100)
  else max (tax * 120) (euros 250 * 100)

/-- A request within thirty days always costs less than none, whatever the tax. -/
theorem late_cheaper_than_never (tax : NatCents) (n : Nat) (h : n ≤ 30) :
    registrationPenalty tax (some n) < registrationPenalty tax none := by
  have k : ∀ t : Nat, max (t * 45) (150 * 100 * 100) < max (t * 120) (250 * 100 * 100) := by omega
  have z : ∀ t : Nat, 0 < max (t * 120) (250 * 100 * 100) := by omega
  by_cases n0 : n = 0
  · subst n0; exact z tax
  · simp only [registrationPenalty, Option.some.injEq, n0, Option.any_some, h, decide_true, ite_true, Option.any_none,
      Bool.false_eq_true, ite_false, reduceCtorEq]
    exact k tax

/-! ## Stamp duty -/

inductive StampPact where
  /-- Tax and any penalties on the party in breach. -/
  | onDefaultingParty
  /-- Tax and any penalties on the party that made the use of an irregular deed necessary. -/
  | onWhoMadeUseNecessary
  /-- A party that signed or accepted the irregular deed is declared not to owe the tax or the penalty. -/
  | releasedTowardsOffice
  /-- The State bears the duty in its relations with another party. -/
  | onState
  /-- The parties divide the duty between themselves, or put it on one of them, without regard to a breach. -/
  | sharedAmongParties
  deriving DecidableEq, Repr

/-- Whether the clause stands between the parties; `none`: the text does not decide, for the same reason as for
    registration tax.
    [DLGS:2025:123 art. 160] «I patti contrari alle disposizioni del presente titolo, compreso quello che pone l'imposta e le
    eventuali sanzioni a carico della parte inadempiente o di quella che abbia determinato la necessita' di far uso degli
    atti o dei documenti irregolari, sono nulli anche tra le parti.»
    [DLGS:2025:123 art. 159] «Sono obbligati in solido per il pagamento dell'imposta e delle eventuali sanzioni
    amministrative: a) tutte le parti che sottoscrivono, ricevono, accettano o negoziano atti, documenti o registri non in
    regola con le disposizioni del presente titolo ovvero li enunciano o li allegano ad altri atti o documenti;»
    [DLGS:2025:123 art. 145] «Nei rapporti con lo Stato l'imposta di bollo, quando dovuta, e' a carico dell'altra parte,
    nonostante qualunque patto contrario.» -/
def StampPact.stands : StampPact → Option Bool
  | .onDefaultingParty | .onWhoMadeUseNecessary | .releasedTowardsOffice | .onState => some false
  | .sharedAmongParties => none

/-- The two taxes treat the clause on the party in breach alike. -/
theorem breach_clause_void : RegistrationPact.onDefaultingParty.stands = some false ∧
    StampPact.onDefaultingParty.stands = some false := ⟨rfl, rfl⟩

/-- Last day for one who received an irregular deed to present it to the office. -/
def regulariseBy (received : Date) : Date := plainExpiry received (.days 15)

/-- Whether one who received an irregular deed is free from liability for the violation. `tookPart`: in drawing up the
    deed. The tax itself has to be paid.
    [DLGS:2025:123 art. 159] «La parte a cui viene rimesso un atto, un documento o un registro, non in regola con le
    disposizioni del presente titolo, alla formazione del quale non abbia partecipato, e' esente da qualsiasi
    responsabilita' derivante dalle violazioni commesse ove, entro quindici giorni dalla data del ricevimento, lo presenti
    all'ufficio dell'Agenzia delle entrate e provveda alla sua regolarizzazione col pagamento della sola imposta.» -/
def freeAfterRegularising (tookPart taxPaid : Bool) (received presented : Date) : Prop :=
  tookPart = false ∧ taxPaid = true ∧ presented ≤ regulariseBy received

instance (a b : Bool) (r p : Date) : Decidable (freeAfterRegularising a b r p) := by
  unfold freeAfterRegularising; infer_instance

/-- Who took part in the deed cannot escape in this way, however quickly it acts. -/
theorem author_never_free (paid : Bool) (r p : Date) : ¬ freeAfterRegularising true paid r p :=
  fun h => Bool.noConfusion h.1

/-! ## Value added tax -/

inductive VatPact where
  /-- The supplier will not charge the tax, or will pay it out of its own pocket. -/
  | notCharged
  /-- The agreed price includes the tax. -/
  | includedInPrice
  /-- The tax comes on top of the agreed price. -/
  | addedToPrice
  deriving DecidableEq, Repr

/-- Whether the clause stands, for a taxable supply by the one who owes the tax. `invoiceRequired`: an invoice is
    prescribed for the operation. `chargeMandatory`: false for the free supplies, own use and the like that paragraph 3
    names.
    [DLGS:2026:10 art. 55] «Il soggetto che effettua la cessione di beni o prestazione di servizi imponibile deve
    addebitare la relativa imposta, a titolo di rivalsa, al cessionario o al committente. 2. Per le operazioni per le quali
    non e' prescritta l'emissione della fattura il prezzo o il corrispettivo si intende comprensivo dell'imposta.»
    «La rivalsa non e' obbligatoria per le cessioni di cui all'articolo 5, comma 2, lettere d) ed e), e per le prestazioni di
    servizi di cui all'articolo 10, comma 3, primo periodo.»
    «E' nullo ogni patto contrario alle disposizioni dei commi 1, 2 e 3.»
    A clause that repeats what the paragraphs say, or that they allow, is not contrary to them. `none`: a price that
    includes the tax where an invoice is prescribed. The article demands that the tax be charged and does not say how the
    price is expressed. Not modelled: operations for which the customer is the debtor of the tax. -/
def VatPact.stands (invoiceRequired chargeMandatory : Bool) : VatPact → Option Bool
  | .notCharged => some (!chargeMandatory)
  | .includedInPrice => if invoiceRequired then none else some true
  | .addedToPrice => some invoiceRequired

/-- The supplier who has to charge the tax cannot give it up by agreement, with or without an invoice. -/
theorem tax_must_be_charged (inv : Bool) : VatPact.notCharged.stands inv true = some false := rfl

/-- Where no invoice is prescribed the customer cannot be bound to pay the tax on top of the price. -/
theorem retail_price_includes_tax (m : Bool) :
    VatPact.addedToPrice.stands false m = some false ∧ VatPact.includedInPrice.stands false m = some true := ⟨rfl, rfl⟩

/-- Number by which a price that includes the tax is divided, by rate in per cent; `none`: a rate the paragraph does not
    name.
    [DLGS:2026:10 art. 109] «dividendo i corrispettivi stessi per centoquattro quando l'imposta e' del 4 per cento, per
    centocinque quando l'imposta e' del 5 per cento, per centodieci quando l'imposta e' del 10 per cento, per centoventidue
    quando l'imposta e' del 22 per cento»
    The old art. 27 still printed 104, 110 and 121, the last for a rate of 21 per cent, and had no number for 5 or 22. -/
def vatDivisor : Nat → Option Nat
  | 4 => some 104
  | 5 => some 105
  | 10 => some 110
  | 22 => some 122
  | _ => none

/-- Price without the tax, when the customer asks for an invoice that is not prescribed. The remainder is the tax.
    [DLGS:2026:10 art. 55] «Se la fattura e' emessa su richiesta del cliente il prezzo o il corrispettivo deve essere
    diminuito della percentuale indicata nell'articolo 109, comma 2.»
    [DLGS:2026:10 art. 109] «moltiplicando il quoziente per cento ed arrotondando il prodotto, per difetto o per eccesso, al
    centesimo di euro» Reading adopted: to the nearest cent; at exactly half a cent the words do not choose, here it goes
    up. -/
def priceWithoutTax (price : NatCents) (rate : Nat) : Option NatCents :=
  (vatDivisor rate).map (fun d => divRound (price * 100) d .halfUp)

theorem price_of_122 : priceWithoutTax (euros 122) 22 = some (euros 100) ∧
    priceWithoutTax (euros 122) 21 = none := by decide

/-! ## Taking over the tax debt of another (*accollo*) -/

/-- Whether the first debtor is freed when another takes over the debt. `creditorJoins`: the creditor accepted the
    agreement; `expressCondition`: release is an express condition of it; `declaredFree`: the creditor said so expressly.
    [L:2000:212 art. 8] «E' ammesso l'accollo del debito d'imposta altrui senza liberazione del contribuente originario.»
    [RD:1942:262 art. 1273] «L'adesione del creditore importa liberazione del debitore originario solo se cio' costituisce
    condizione espressa della stipulazione o se il creditore dichiara espressamente di liberarlo.»
    Reading adopted: for a tax the special rule leaves no room for the release of the general one. -/
def firstDebtorFreed (taxDebt creditorJoins expressCondition declaredFree : Bool) : Bool :=
  !taxDebt && creditorJoins && (expressCondition || declaredFree)

/-- Whether an agreement to take over a tax debt is admitted. What follows for the rest of an agreement that promises the
    release is not said. -/
def assumptionAdmitted (releasesTaxpayer : Bool) : Bool := !releasesTaxpayer

/-- The clause by which a buyer takes over all tax debts leaves the seller a debtor, whatever the parties and the office
    wrote. -/
theorem taxpayer_never_freed (j c d : Bool) : firstDebtorFreed true j c d = false := rfl

/-- For a private debt the same words can free the first debtor. -/
theorem private_debtor_can_be_freed : firstDebtorFreed false true true false = true := rfl

/-- Whether a payment by the one who took over the debt counts.
    [DLGS:2026:141 art. 251] «Per il pagamento, in ogni caso, e' escluso l'utilizzo in compensazione di crediti
    dell'accollante. 3. I versamenti in violazione del comma 2 si considerano come non avvenuti a tutti gli effetti di
    legge.» -/
def paymentCounts (setOffWithOwnCredits : Bool) : Bool := !setOffWithOwnCredits

/-- Last day on which the office may notify the recovery to both, for a payment that does not count and whose order was
    presented in year `y`. Then the one who took over the debt is liable with the taxpayer.
    [DLGS:2026:141 art. 251] «con atti di recupero da notificare, a pena di decadenza, entro il 31 dicembre dell'ottavo anno
    successivo a quello in cui e' stata presentata la delega di pagamento»
    «Per l'importo di cui al presente comma e per gli interessi l'accollante e' coobbligato in solido.» -/
def recoveryNotifiedBy (y : Int) : Date := ⟨y + 8, 12, 31⟩

end ItalianLaw.Tax.TaxPacts
