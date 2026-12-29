import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Business.Consumers

/-!
# Credit to consumers

Which wording of the law a contract follows; credit on residential property (chapter I-bis); other credit to consumers (chapter
II): scope, consent, form, costs outside the annual percentage rate (TAEG), withdrawal, open-ended credit, linked credit, early
repayment, assignment, default. *Testo unico bancario* (D.Lgs. 385/1993), artt. 120-quinquies to 125-novies, and 125-decies(2).

Many paragraphs were rewritten by D.Lgs. 212/2025, whose wording is the only one in the texts used here. A contract made before the
day that `Dates.amended` computes follows the earlier wording, which is not printed: for it the answers below are `none`,
except where the paragraph was not touched. Credit on residential property has a date of its own, `propertyRulesFrom`. A function
that takes neither `Dates`, nor `CreditKind`, nor the day of signature rests on words that these reforms left alone. Contracts older than the present
chapters (2010) are not considered.

Beside this module: the clause by which the property pays the whole debt (art. 120-quinquiesdecies, paragraphs 3 and 4) is in
Civil/Security.lean. Credit sold at a distance has in `Consumers.financialWithdrawalEnd` a rule with the same periods, but
for a consumer credit the present chapter decides; it also answers what `Consumers.accessoryEnds` leaves open (`accessoryEnds`
here). General rules on bank contracts are in `BankContracts.lean`: [DLGS:1993:385 art. 115] «Le disposizioni del presente
capo, a meno che siano espressamente richiamate, non si applicano ai contratti di credito disciplinati dai capi I-bis e II».

    COVERS DLGS:1993:385 120-quinquies, 120-sexies, 120-septies, 120-octies, 120-novies, 120-decies, 120-undecies, 120-undecies.1
    COVERS DLGS:1993:385 120-duodecies, 120-terdecies, 120-quaterdecies, 120-quaterdecies.1, 120-quinquiesdecies
    COVERS DLGS:1993:385 120-sexiesdecies, 120-septiesdecies, 120-octiesdecies, 120-noviesdecies
    COVERS DLGS:1993:385 121, 122, 122-bis, 123, 123-bis, 124, 124.1, 124.2, 124-bis, 125, 125-bis, 125-ter, 125-quater
    COVERS DLGS:1993:385 125-quinquies, 125-sexies, 125-septies, 125-octies, 125-octies.1, 125-novies, 125-decies
    LEFT OUT DLGS:1993:385 120-quinquies, 121: definitions; consumer, linked credit and total cost are inputs
    LEFT OUT DLGS:1993:385 120-sexies: list of credits on residential property outside chapter I-bis, taken as already checked
    LEFT OUT DLGS:1993:385 120-septies, 122-bis: diligence, free information and ban on discrimination, without a consequence
    LEFT OUT DLGS:1993:385 120-octies, 123: advertising
    LEFT OUT DLGS:1993:385 120-novies, 120-decies, 123-bis, 124: information before the contract, except the period of reflection
    LEFT OUT DLGS:1993:385 120-undecies.1, 125: data banks
    LEFT OUT DLGS:1993:385 120-duodecies, 120-sexiesdecies, 120-septiesdecies: valuation, statistics, staff
    LEFT OUT DLGS:1993:385 120-terdecies, 124.2: advice on credit
    LEFT OUT DLGS:1993:385 120-quaterdecies: conditions for the conversion that the authorities may set, and its notice
    LEFT OUT DLGS:1993:385 120-quinquiesdecies: clause of paragraphs 3 and 4, in Civil/Security.lean, and procedures of the lender
    LEFT OUT DLGS:1993:385 120-noviesdecies: list of articles of chapter I that apply also to these credits
    LEFT OUT DLGS:1993:385 124-bis: how the assessment is made; automated processing
    LEFT OUT DLGS:1993:385 125-octies: overdraft, to which only some articles of the chapter apply, and its notice
    LEFT OUT DLGS:2016:72 3: later start of the articles on information, valuation and the clause on the property, not used here
    LEFT OUT DLGS:2024:116 3: rules on those who manage bad debts; only the paragraph on consumer contracts is used
-/

namespace ItalianLaw.Business.ConsumerCredit

open ItalianLaw.Core

/-! ## Which wording applies -/

/-- When the contract was made, and what is known of the date from which the new wording applies. -/
structure Dates where
  concluded : Date
  /-- Day on which the provisions of the Bank of Italy that carry out D.Lgs. 212/2025 came into force; `none`: not known, or not
      yet. The texts used here do not give it. -/
  bankRules : Option Date

/-- Last day on which contracts are still made under the earlier wording.
    [DLGS:2025:212 art. 6] «Fatto salvo quanto previsto dall'articolo 4, comma 2, i finanziatori e gli intermediari del credito
    si adeguano alle disposizioni del presente decreto entro il 20 novembre 2026 ovvero, se successivo, entro il termine di
    novanta giorni dalla data di entrata in vigore delle disposizioni di attuazione dell'articolo 1 adottate dalla Banca
    d'Italia.» -/
def lastDayEarlier (bankRules : Date) : Date := Date.max ⟨2026, 11, 20⟩ (plainExpiry bankRules (.days 90))

/-- Whether the wording of D.Lgs. 212/2025 applies; `none`: the date of the provisions of the Bank of Italy decides, and is not
    known.
    [DLGS:2025:212 art. 6] «Ai contratti di credito ai consumatori stipulati prima della scadenza di tale termine continuano ad
    applicarsi le pertinenti disposizioni» For open-ended contracts made before and still running, [DLGS:2025:212 art. 6] «In
    deroga al comma 2» some provisions named in a directive apply, which is not read here: `some false` says nothing about them. -/
def Dates.amended (c : Dates) : Option Bool :=
  if c.concluded ≤ ⟨2026, 11, 20⟩ then some false
  else c.bankRules.map fun r => decide (lastDayEarlier r < c.concluded)

/-- An answer of the new wording: only for contracts that follow it. -/
def Dates.under (c : Dates) {α : Type} (answer : α) : Option α := if c.amended = some true then some answer else none

/-- No contract made up to 20 November 2026 follows the new wording, whenever the Bank of Italy acts. -/
theorem never_before_november (c : Dates) (h : c.concluded ≤ ⟨2026, 11, 20⟩) {α : Type} (a : α) : c.under a = none := by
  simp [Dates.under, Dates.amended, h]

/-- The later the provisions of the Bank of Italy, the fewer the contracts under the new wording: rules of 1 October 2026 leave
    to the earlier wording the contracts made up to 30 December. -/
theorem late_rules_example :
    Dates.amended ⟨⟨2026, 12, 30⟩, some ⟨2026, 10, 1⟩⟩ = some false ∧
    Dates.amended ⟨⟨2026, 12, 31⟩, some ⟨2026, 10, 1⟩⟩ = some true ∧
    Dates.amended ⟨⟨2026, 12, 31⟩, none⟩ = none := by decide

/-! ## Credit on residential property (chapter I-bis) -/

/-- The chapter holds for contracts signed after this day.
    [DLGS:2016:72 art. 3] «le disposizioni del presente decreto si applicano a partire dal 1° luglio 2016 e ai contratti di
    credito sottoscritti successivamente a tale data. Ai contratti sottoscritti anteriormente continuano ad applicarsi le
    disposizioni vigenti nel giorno di entrata in vigore» For a contract signed on that very day the two halves of the first
    sentence do not agree; Reading adopted: the words on contracts decide, and leave it out. -/
def propertyRulesFrom : Date := ⟨2016, 7, 1⟩

/-- An answer of the chapter on credit on residential property: only for contracts that it reaches; for others `none`, as the
    law in force before is not used here. -/
def onProperty (signed : Date) {α : Type} (answer : α) : Option α := if propertyRulesFrom < signed then some answer else none

/-- Which chapter a credit belongs to, with the dates that decide on its wording. -/
inductive CreditKind where
  /-- Credit on residential property. -/
  | property (signed : Date)
  /-- Any other credit to a consumer. -/
  | other (dates : Dates)

/-- An answer that is old for credit on residential property and came to the other credits with D.Lgs. 212/2025. -/
def CreditKind.under (k : CreditKind) {α : Type} (answer : α) : Option α :=
  match k with
  | .property signed => onProperty signed answer
  | .other dates => dates.under answer

/-- The same rule reaches a home loan of 2017 and not one of 2015, nor a personal loan made in October 2026. -/
theorem reach_example :
    CreditKind.under (.property ⟨2017, 3, 1⟩) true = some true ∧ CreditKind.under (.property ⟨2015, 3, 1⟩) true = none ∧
    CreditKind.under (.other ⟨⟨2026, 10, 1⟩, some ⟨2026, 6, 1⟩⟩) true = none := by decide

/-- Last day on which the lender is bound by its offer. The consumer may accept on any day of the period, also the first.
    `days`: longer period granted. For offers from 1 November 2016.
    [DLGS:1993:385 art. 120-novies] «il consumatore ha diritto a un periodo di riflessione di almeno sette giorni», «Durante il
    periodo di riflessione, l'offerta e' vincolante per il finanziatore e il consumatore puo' accettare l'offerta in qualunque
    momento.» -/
def offerBindsUntil (offered : Date) (days : Nat) : Date := plainExpiry offered (.days (max 7 days))

/-- Whether the lender may end the contract, or change it against the consumer, because creditworthiness was assessed badly or
    on incomplete information. For credits other than on residential property only in the new wording, which does not speak of
    incomplete information; Reading adopted: that is one way of a wrong assessment.
    [DLGS:1993:385 art. 120-undecies] «salvo che il consumatore abbia intenzionalmente omesso di fornire tali informazioni o
    abbia fornito informazioni false»
    [DLGS:1993:385 art. 120-undecies] «a meno che il credito supplementare fosse previsto e incluso nella valutazione del merito
    creditizio originaria»: before a significant increase of the credit a new assessment is needed, unless that was so.
    [DLGS:1993:385 art. 124-bis] «non puo' costituire motivo per l'adozione di modifiche unilaterali svantaggiose per il
    consumatore ovvero per la risoluzione del contratto di credito da parte del finanziatore, salvo che il consumatore abbia
    intenzionalmente omesso di fornire le informazioni previste dal comma 1-bis o abbia fornito informazioni false» -/
def badAssessmentHelpsLender (k : CreditKind) (omittedOnPurpose false' : Bool) : Option Bool :=
  k.under (omittedOnPurpose || false')

/-- Rate of exchange for the conversion of a loan in a foreign currency.
    [DLGS:1993:385 art. 120-quaterdecies] «il consumatore ha il diritto di convertire in qualsiasi momento la valuta in cui e'
    denominato il contratto»
    [DLGS:1993:385 art. 120-quaterdecies] «Salvo che non sia diversamente previsto nel contratto, il tasso di cambio al quale
    avviene la conversione e' pari al tasso rilevato dalla Banca centrale europea nel giorno in cui e' stata presentata la
    domanda di conversione.» The rate is in millionths of a euro for one unit of the foreign currency. -/
def conversionRate (signed : Date) (agreed : Option Nat) (centralBankOnDayOfRequest : Nat) : Option Nat :=
  onProperty signed (agreed.getD centralBankOnDayOfRequest)

/-- Whether the lender has to tell the consumer of a change of the exchange rate: residual credit at the rate of the contract
    and today.
    [DLGS:1993:385 art. 120-quaterdecies] «varia di oltre il 20 per cento rispetto a quello che risulterebbe applicando il tasso
    di cambio» -/
def exchangeNoticeDue (signed : Date) (atContractRate today : NatCents) : Option Bool :=
  onProperty signed (decide (120 * atContractRate < 100 * today) || decide (100 * today < 80 * atContractRate))

/-- Exactly twenty per cent is not yet enough. -/
theorem exchange_threshold :
    exchangeNoticeDue ⟨2020, 1, 10⟩ (euros 100000) (euros 120000) = some false ∧
    exchangeNoticeDue ⟨2020, 1, 10⟩ (euros 100000) (euros 120000 + 1) = some true := by
  decide

/-- Reduction of the cost when a credit on residential property is repaid early: what would have been owed for the rest of the
    contract.
    [DLGS:1993:385 art. 120-quaterdecies.1] «ha diritto a una riduzione del costo totale del credito, in misura pari all'importo
    degli interessi e dei costi dovuti per la vita residua del contratto» The article was inserted in 2021 without a rule on
    contracts already running. `none`: signed before the day on which it came into force, 25 July 2021. -/
def propertyCreditReduction (signed : Date) (interestStillToFallDue costsStillToFallDue : NatCents) : Option NatCents :=
  if signed < ⟨2021, 7, 25⟩ then none else some (interestStillToFallDue + costsStillToFallDue)

/-- Whether charges for the consumer's default are within the limit. For credits other than on residential property the same
    words apply to contracts made since the provisions of the Bank of Italy under D.Lgs. 116/2024 came into force, a date that
    the texts used here do not give: it is the input `rulesOf2024`, not needed for credit on property. `none`: that date is not
    known, or the contract is older than the rule.
    [DLGS:2024:116 art. 3] «si applicano ai contratti di credito immobiliare ai consumatori e di credito ai consumatori
    stipulati a partire dalla medesima data»
    [DLGS:1993:385 art. 120-quinquiesdecies] «Il finanziatore non puo' imporre al consumatore oneri, derivanti
    dall'inadempimento, superiori a quelli necessari a compensare i costi sostenuti a causa dell'inadempimento stesso.»
    [DLGS:1993:385 art. 125-decies] «Il finanziatore non puo' imporre al consumatore oneri, derivanti dall'inadempimento,
    superiori a quelli necessari a compensare i costi sostenuti a causa dell'inadempimento stesso.» -/
def defaultChargesLawful (k : CreditKind) (rulesOf2024 : Option Date) (charges costsOfDefault : NatCents) : Option Bool :=
  let answer := decide (charges ≤ costsOfDefault)
  match k with
  | .property signed => onProperty signed answer
  | .other dates => rulesOf2024.bind fun r => if r ≤ dates.concluded then some answer else none

/-- After the sale of the property in an enforcement, day from which the rest of the debt has to be paid; not where the clause
    of art. 120-quinquiesdecies(3) was agreed.
    [DLGS:1993:385 art. 120-quinquiesdecies] «residui un debito a carico del consumatore, il relativo obbligo di pagamento
    decorre dopo sei mesi dalla conclusione della procedura esecutiva» -/
def residualDebtFrom (signed enforcementEnded : Date) : Option Date :=
  onProperty signed ((plainExpiry enforcementEnded (.months 6)).addDays 1)

/-- Whether the credit may be offered in a package with other distinct financial products. For credits other than on residential
    property only in the new wording: [DLGS:1993:385 art. 124.1] «Si applica quanto stabilito dall'articolo 120-octiesdecies.»
    The article forbids the practice and does not say what becomes of the contract.
    [DLGS:1993:385 art. 120-octiesdecies] «qualora il contratto di credito non sia disponibile per il consumatore separatamente.
    2. E' fatto salvo quanto stabilito dall'articolo 23, comma 4, del decreto legislativo 24 febbraio 1998, n. 58, dall'articolo
    28 del decreto-legge 24 gennaio 2012, n. 1» -/
def packageLawful (k : CreditKind) (alsoAvailableAlone : Bool) : Option Bool := k.under alsoAvailableAlone

/-! ## Other credit: scope (chapter II, new wording) -/

/-- A deferral of payment granted by the seller for its own goods or services. -/
structure Deferral where
  days : Nat
  /-- Without interest and expenses, except limited ones for late payment. -/
  free : Bool
  /-- A third party offers or buys the credit. -/
  thirdParty : Bool
  /-- The seller is no micro, small or medium enterprise and makes the contract at a distance by an information society service. -/
  largeOnlineSeller : Bool

/-- Whether the deferral is outside the chapter; `none` for a large online seller that grants between fifteen and fifty days.
    The general exclusion covers fifty days for every seller; the one for large online sellers covers fourteen. The text does
    not say that the second takes the place of the first, but if it did not, it would exclude nothing that is not already
    excluded.
    [DLGS:1993:385 art. 122] «senza offerta di credito da parte di terzi, concede al consumatore tempo non superiore a cinquanta
    giorni dalla consegna dei beni o dalla prestazione dei servizi», «sempre che la dilazione sia offerta gratuitamente, senza
    interessi o altre spese, fatta eccezione per spese limitate eventualmente applicabili in caso di ritardi di pagamento»
    [DLGS:1993:385 art. 122] «il pagamento sia interamente eseguito entro quattordici giorni dalla consegna dei beni o dalla
    prestazione dei servizi; 3) il prezzo d'acquisto sia pagato senza interessi e senza altre spese, fatta eccezione per le
    spese limitate» An agreement of the seller with a lender on the later transfer of the claim counts as an offer by a third
    party: [DLGS:1993:385 art. 122] «si considera offerta di credito da parte di terzi anche quella in cui la dilazione di
    pagamento e' offerta dal fornitore di beni o prestatore di servizi sulla base di convenzioni con soggetti terzi». -/
def Deferral.outside (d : Deferral) : Option Bool :=
  if !d.free || d.thirdParty || decide (50 < d.days) then some false
  else if d.largeOnlineSeller && decide (14 < d.days) then none
  else some true

/-- A credit to a consumer, for the purpose of the scope. -/
structure Credit where
  dates : Dates
  amount : NatCents
  unsecured : Bool
  /-- To renovate a residential building. -/
  renovation : Bool
  /-- To buy or keep land or a building, or secured by a mortgage. -/
  propertyOrMortgage : Bool
  deferral : Option Deferral
  /-- Lease without duty or option to buy. -/
  leaseWithoutPurchase : Bool
  /-- For a card with deferred debit: days to repay, without interest and with limited expenses only. -/
  deferredDebitDays : Option Nat
  /-- Another case of the list: supply contracts, financial instruments, credit by the employer, agreement before a court, free
      deferral of an earlier debt, pledge without personal liability, credit of general interest at better conditions,
      overdraft. -/
  otherExclusion : Bool

/-- Whether chapter II applies; `none` also for contracts under the earlier wording.
    [DLGS:1993:385 art. 122] «finanziamenti di importo superiore a 100.000 euro», «finanziamenti garantiti da ipoteca su beni
    immobili»
    [DLGS:1993:385 art. 122] «dilazioni del pagamento di un debito preesistente concesse gratuitamente dal finanziatore»,
    «finanziamenti garantiti da pegno su un bene mobile, se il consumatore non e' obbligato per un ammontare eccedente il valore
    del bene», «contratti di credito sotto forma di sconfinamento del conto corrente, salvo quanto disposto dall'articolo
    125-octies»
    [DLGS:1993:385 art. 122] «che non prevedono obbligo od opzione di acquisto dell'oggetto del contratto», «il cui credito deve
    essere rimborsato entro quaranta giorni, senza interessi e senza altre spese, fatta eccezione per spese limitate connesse
    alla prestazione del servizio di pagamento»
    [DLGS:1993:385 art. 122] «In deroga a quanto previsto al comma 1, lettera a), il presente capo si applica ai contratti di
    credito non garantiti finalizzati alla ristrutturazione di un immobile residenziale» above that amount too. Small credits,
    below 200 euros, are inside, but for them the Bank of Italy «individua le disposizioni che non si applicano ai seguenti
    contratti di credito». Some articles do not apply to agreements after a default: [DLGS:1993:385 art. 122] «non si applicano
    gli articoli 122-bis, comma 2, 123-bis, 124, commi 5 e 6-bis». -/
def Credit.inChapter (c : Credit) : Option Bool :=
  if c.dates.amended = some true then
    if c.propertyOrMortgage || c.leaseWithoutPurchase || c.otherExclusion ||
        (decide (euros 100000 < c.amount) && !(c.unsecured && c.renovation)) ||
        (match c.deferredDebitDays with | some n => decide (n ≤ 40) | none => false) then some false
    else match c.deferral with
      | none => some true
      | some d => d.outside.map (!·)
  else none

/-- Exactly 100,000 euros is inside the chapter; one cent more is outside, but not for the unsecured renovation of a home. -/
theorem hundred_thousand :
    let d : Dates := ⟨⟨2027, 6, 1⟩, some ⟨2026, 6, 1⟩⟩
    Credit.inChapter ⟨d, euros 100000, true, false, false, none, false, none, false⟩ = some true ∧
    Credit.inChapter ⟨d, euros 100000 + 1, true, false, false, none, false, none, false⟩ = some false ∧
    Credit.inChapter ⟨d, euros 100000 + 1, true, true, false, none, false, none, false⟩ = some true := by decide

/-- Whether a seller may itself give credit, beside the deferrals outside the chapter. New wording.
    [DLGS:1993:385 art. 122] «Fermi restando i casi di esclusione di cui al comma 1, lettere i-bis) e i-ter), i fornitori di
    beni o i prestatori di servizi possono concludere contratti di credito, a titolo accessorio rispetto alla propria attivita'
    commerciale o professionale, nella sola forma della dilazione di pagamento gratuita per l'acquisto di beni o servizi da essi
    offerti, salve limitate spese» -/
def sellerCreditLawful (c : Dates) (ancillary freeDeferral ownGoods : Bool) : Option Bool :=
  c.under (ancillary && freeDeferral && ownGoods)

/-! ## Consent, form and costs -/

/-- Whether the consumer has consented to the credit or to an accessory service. New wording.
    [DLGS:1993:385 art. 124.1] «E' vietata ogni concessione di credito al consumatore senza previa richiesta ed esplicito
    consenso di questo.»
    [DLGS:1993:385 art. 124.1] «non possono desumere il consenso del consumatore alla conclusione del contratto di credito o
    all'acquisto di servizi accessori presentati tramite l'utilizzo di opzioni predefinite, incluse le caselle preselezionate»
    [DLGS:1993:385 art. 124.1] «e' dato tramite un'azione positiva univoca» -/
def consentGiven (c : Dates) (unequivocalAct preselected : Bool) : Option Bool := c.under (unequivocalAct && !preselected)

/-- What a written credit contract says. -/
structure Content where
  /-- On paper or another durable medium that satisfies the written form, or in another form admitted by the authorities. -/
  inForm : Bool
  kind : Bool
  parties : Bool
  amountDrawingRepayment : Bool

/-- Whether the contract is valid. Only these gaps void it; other missing contents are filled by the law (`replacementMonths`)
    or cost nothing to the validity.
    [DLGS:1993:385 art. 125-bis] «sono redatti su supporto cartaceo o su altro supporto durevole che soddisfi i requisiti della
    forma scritta nei casi previsti dalla legge»
    [DLGS:1993:385 art. 125-bis] «Ai contratti di credito si applicano l'articolo 117, commi 2, 3 e 6»
    [DLGS:1993:385 art. 125-bis] «Il contratto e' nullo se non contiene le informazioni essenziali ai sensi del comma 1 su: a)
    il tipo di contratto; b) le parti del contratto; c) l'importo totale del finanziamento e le condizioni di prelievo e di
    rimborso.» -/
def Content.valid (k : Content) : Bool := k.inForm && k.kind && k.parties && k.amountDrawingRepayment

/-- What the consumer has to give back when the contract is void, and in how many instalments he may do it.
    [DLGS:1993:385 art. 125-bis] «non puo' essere tenuto a restituire piu' delle somme utilizzate e ha facolta' di pagare quanto
    dovuto a rate, con la stessa periodicita' prevista nel contratto o, in mancanza, in trentasei rate mensili» -/
def afterNullity (used : NatCents) (instalmentsInContract : Option Nat) : NatCents × Nat := (used, instalmentsInContract.getD 36)

/-- Whether a clause on a cost for the consumer is void. `inTotalCost`: it belongs to the total cost of the credit.
    [DLGS:1993:385 art. 125-bis] «Sono nulle le clausole del contratto relative a costi a carico del consumatore che,
    contrariamente a quanto previsto ai sensi dell'articolo 121, comma 1, lettera e), non sono stati inclusi o sono stati
    inclusi in modo non corretto nel TAEG pubblicizzato» -/
def costClauseVoid (inTotalCost correctlyInRate : Bool) : Bool := inTotalCost && !correctlyInRate

/-- Whether a sum can be charged at all.
    [DLGS:1993:385 art. 125-bis] «Nessuna somma puo' essere richiesta o addebitata al consumatore se non sulla base di espresse
    previsioni contrattuali.» -/
def chargeable (expresslyInContract : Bool) (inTotalCost correctlyInRate : Bool) : Bool :=
  expresslyInContract && !costClauseVoid inTotalCost correctlyInRate

/-- Rate that takes the place of a missing or void one, in basis points a year. `lowestTreasuryRate`: lowest nominal rate of the
    yearly treasury bills, or similar securities named by the minister, issued in the twelve months before the contract.
    [DLGS:1993:385 art. 125-bis] «il TAEG equivale al tasso nominale minimo dei buoni del tesoro annuali o di altri titoli
    similari eventualmente indicati», «Nessuna altra somma e' dovuta dal consumatore a titolo di tassi di interesse, commissioni
    o altre spese» A void rate below that one is kept (art. 127(2), see `durationMonths`). -/
def annualRate (agreed : Option BasisPoints) (void : Bool) (lowestTreasuryRate : BasisPoints) : BasisPoints :=
  match agreed with
  | some x => if void then min x lowestTreasuryRate else x
  | none => lowestTreasuryRate

/-- Length of the credit in months. `consumerRelies`: the clause is void and the consumer wants its replacement.
    [DLGS:1993:385 art. 125-bis] «la durata del credito e' di trentasei mesi» where the clause is missing or void. A void clause
    on rate or length is replaced only if this helps the consumer: [DLGS:1993:385 art. 127] «Le nullita' previste dal presente
    titolo operano soltanto a vantaggio del cliente». -/
def durationMonths (agreed : Option Nat) (consumerRelies : Bool) : Nat :=
  if consumerRelies then 36 else agreed.getD 36

/-- Whether the consent to several written contracts offered together was given properly. `linked`: linked in the sense of art.
    121(1)(d).
    [DLGS:1993:385 art. 125-bis] «il consenso del consumatore va acquisito distintamente per ciascun contratto attraverso
    documenti separati» -/
def separateConsent (linked separateDocuments : Bool) : Bool := linked || separateDocuments

/-- Whether the fee of a credit intermediary was agreed as the article wants; what follows if the agreement came later or in
    another form it does not say (`none`).
    [DLGS:1993:385 art. 125-novies] «Il compenso e' oggetto di accordo tra il consumatore e l'intermediario del credito su
    supporto cartaceo o altro supporto durevole prima della conclusione del contratto di credito.» -/
def intermediaryFeeOwed (agreed onDurableMedium beforeCredit : Bool) : Option Bool :=
  if !agreed then some false else if onDurableMedium && beforeCredit then some true else none

/-! ## Withdrawal -/

/-- End of the period of withdrawal. -/
inductive WithdrawalEnd where
  | lastDay (d : Date)
  /-- The period does not end. -/
  | never
  /-- The date from which the new wording applies decides, and is not known. -/
  | unsettled
  deriving DecidableEq, Repr

structure Informed where
  /-- Day on which all terms and information of art. 125-bis(1) had arrived. -/
  complete : Option Date
  /-- The consumer was told of the right to withdraw, its terms and conditions, before the outer limit (`outerLimit`). -/
  toldOfRight : Bool

/-- Twelve months and fourteen days after the contract. -/
def outerLimit (concluded : Date) : Date := (concluded.addMonths 12).addDays 14

/-- Last day of the withdrawal. `goodsReturnEnd`: in a linked credit for goods, last day of a longer period in which the goods
    can be given back for the whole price.
    [DLGS:1993:385 art. 125-ter] «Il consumatore puo' recedere dal contratto di credito entro quattordici giorni; il termine
    decorre dalla conclusione del contratto o, se successivo, dal momento in cui il consumatore riceve tutte le condizioni e le
    informazioni» New wording only: [DLGS:1993:385 art. 125-ter] «il periodo di recesso scade in ogni caso dodici mesi e
    quattordici giorni dopo la conclusione del contratto di credito»
    [DLGS:1993:385 art. 125-ter] «Il comma 1-bis non si applica se il consumatore non e' stato informato dell'esistenza del
    diritto di recesso»
    [DLGS:1993:385 art. 125-ter] «il diritto di recesso dal contratto di credito e' esercitabile entro tale piu' ampio periodo»
    The notice counts if sent in time: [DLGS:1993:385 art. 125-ter] «inviandogli, prima della scadenza del termine». For
    distance contracts made online see `Consumers.lean` on the withdrawal function. -/
def withdrawalEnd (c : Dates) (i : Informed) (goodsReturnEnd : Option Date) : WithdrawalEnd :=
  let early : Option Date := i.complete.map fun r => (Date.max c.concluded r).addDays 14
  match c.amended with
  | none => match early, goodsReturnEnd with
    | some d, none => if d ≤ outerLimit c.concluded then .lastDay d else .unsettled
    | _, _ => .unsettled
  | some false => match early with
    | some d => .lastDay d
    | none => .never
  | some true =>
    let base : Option Date := match early, i.toldOfRight with
      | some d, true => some (Date.min d (outerLimit c.concluded))
      | some d, false => some d
      | none, true => some (outerLimit c.concluded)
      | none, false => none
    match base, goodsReturnEnd with
    | some d, some g => .lastDay (Date.max d g)
    | some d, none => .lastDay d
    | none, _ => .never

/-- Under the new wording silence about the right itself keeps it open for good, silence about the rest for a year and two
    weeks; under the earlier one either gap kept it open. -/
theorem silence_on_the_right :
    let new : Dates := ⟨⟨2027, 3, 1⟩, some ⟨2026, 6, 1⟩⟩
    let old : Dates := ⟨⟨2026, 3, 1⟩, none⟩
    withdrawalEnd new ⟨none, false⟩ none = .never ∧ withdrawalEnd new ⟨none, true⟩ none = .lastDay ⟨2028, 3, 15⟩ ∧
    withdrawalEnd old ⟨none, true⟩ none = .never := by decide +kernel

/-- For a contract under the new wording that is not linked to goods, the period ends as the one of the code of consumers for
    financial services sold at a distance: with complete information, with the right alone, and with neither. -/
theorem same_as_distance_services (c : Dates) (r : Date) (h : c.amended = some true) :
    (∃ d, withdrawalEnd c ⟨some r, false⟩ none = .lastDay d ∧
      Consumers.financialWithdrawalEnd c.concluded (some r) false false = some d) ∧
    (∃ d, withdrawalEnd c ⟨none, true⟩ none = .lastDay d ∧
      Consumers.financialWithdrawalEnd c.concluded none false true = some d) ∧
    withdrawalEnd c ⟨none, false⟩ none = .never ∧ Consumers.financialWithdrawalEnd c.concluded none false false = none := by
  unfold withdrawalEnd
  rw [h]
  exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl⟩

/-- What the consumer owes after the withdrawal: capital, interest until he gives it back, and what the lender paid to public
    offices and cannot recover.
    [DLGS:1993:385 art. 125-ter] «restituisce il capitale e paga gli interessi maturati fino al momento della restituzione,
    calcolati secondo quanto stabilito dal contratto. Inoltre, rimborsa al finanziatore le somme non ripetibili da questo
    corrisposte alla pubblica amministrazione. 3. Il finanziatore non puo' pretendere somme ulteriori» -/
def owedAfterWithdrawal (capital interest publicCharges : NatCents) : NatCents := capital + interest + publicCharges

/-- [DLGS:1993:385 art. 125-ter] «entro trenta giorni dall'invio della comunicazione» -/
def repayAfterWithdrawalBy (sent : Date) : Date := civilExpiry sent (.days 30)

/-- Whether a contract on an accessory service ends with the credit withdrawn from, also against the terms of its own sector.
    [DLGS:1993:385 art. 125-ter] «si estende automaticamente, anche in deroga alle condizioni e ai termini eventualmente
    previsti dalla normativa di settore, ai contratti aventi a oggetto servizi accessori connessi col contratto di credito, se
    tali servizi sono resi dal finanziatore ovvero da un terzo sulla base di un accordo col finanziatore. L'esistenza
    dell'accordo e' presunta. E' ammessa, da parte del terzo, la prova contraria.» -/
def accessoryEnds (connected byLender thirdPartyDisprovesAgreement : Bool) : Bool :=
  connected && (byLender || !thirdPartyDisprovesAgreement)

/-! ## Open-ended credit -/

/-- Last day on which an open-ended credit can still bind a consumer who gave notice; `clauseMonths`: notice in the contract.
    [DLGS:1993:385 art. 125-quater] «Fermo restando quanto previsto dall'articolo 125-ter, nei contratti di credito a tempo
    indeterminato il consumatore ha il diritto di recedere in ogni momento senza penalita' e senza spese. Il contratto puo'
    prevedere un preavviso non superiore a un mese.» `none`: the clause asks for more than a month. It is not lawful, and the
    article does not say whether it is void or reduced. -/
def consumerNoticeEnds (notified : Date) (clauseMonths : Nat) : Option Date :=
  if clauseMonths = 0 then some notified else if clauseMonths ≤ 1 then some (plainExpiry notified (.months clauseMonths)) else none

/-- Whether the lender can end an open-ended credit on the day named.
    [DLGS:1993:385 art. 125-quater] «possono prevedere il diritto del finanziatore a: a) recedere dal contratto con un preavviso
    di almeno due mesi, comunicato al consumatore su supporto cartaceo o altro supporto durevole» -/
def lenderMayEnd (inContract onDurableMedium : Bool) (notified ends : Date) : Bool :=
  inContract && onDurableMedium && decide (plainExpiry notified (.months 2) ≤ ends)

/-- Whether the lender may suspend the use of the credit.
    [DLGS:1993:385 art. 125-quater] «sospendere, per una giusta causa, l'utilizzo del credito da parte del consumatore» -/
def lenderMaySuspend (inContract : Bool) (justCause : Finding) : Option Bool :=
  if inContract then justCause.decide true false else some false

/-- Capital of each instalment, without interest and rounded down, when the credit line on an account or the possibility of an
    overdraft is cut. New wording. The consumer may pay sooner; no other cost.
    [DLGS:1993:385 art. 125-octies.1] «Salvo che il consumatore decida di effettuare il rimborso in anticipo, il rimborso
    avviene in dodici rate mensili di pari importo, al tasso debitore applicabile» -/
def cutCreditInstalment (c : Dates) (drawnAboveNewLimit : NatCents) : Option NatCents := c.under (drawnAboveNewLimit / 12)

/-! ## Linked credit -/

/-- What happened to the contract on goods or services that a linked credit finances. -/
inductive SupplyEvent where
  /-- The consumer withdrew from it under artt. 52–57 of the code of consumers. -/
  | withdrawn
  /-- The supplier did not perform. `formalNotice`: put in default without result. `serious`: the breach is not of slight
      importance (art. 1455 of the Civil Code). -/
  | notPerformed (formalNotice : Bool) (serious : Finding)
  deriving DecidableEq, Repr

/-- Whether the credit ends, by law (withdrawal) or because the consumer has the right to terminate it (breach).
    [DLGS:1993:385 art. 125-quinquies] «Il contratto di credito collegato si intende risolto di diritto, senza alcuna penalita',
    nel caso in cui il consumatore eserciti il diritto di recesso da un contratto di fornitura di beni o prestazione di servizi»
    (new wording)
    [DLGS:1993:385 art. 125-quinquies] «dopo aver inutilmente effettuato la costituzione in mora del fornitore», «ha diritto
    alla risoluzione del contratto di credito, se con riferimento al contratto di fornitura di beni», «ricorrono le condizioni
    di cui all'articolo 1455 del codice civile» Reading adopted: the marks of the amendment in the second paragraph touch only
    the words on the provider of services, so that the rule holds for earlier contracts too. An assignee of the credit is bound as
    well: [DLGS:1993:385 art. 125-quinquies] «anche nei confronti del terzo al quale il finanziatore abbia ceduto i diritti». Not
    modelled: financial leases, in which the consumer asks the lender to terminate the supply and may stop paying meanwhile. -/
def creditEnds (c : Dates) : SupplyEvent → Option Bool
  | .withdrawn => c.under true
  | .notPerformed formalNotice serious => if formalNotice then serious.decide true false else some false

/-- What the lender gives back after such a termination for breach. The consumer does not return what the lender had paid to the
    supplier, from whom the lender can claim it.
    [DLGS:1993:385 art. 125-quinquies] «l'obbligo del finanziatore di rimborsare al consumatore le rate gia' pagate, nonche'
    ogni altro onere eventualmente applicato. La risoluzione del contratto di credito non comporta l'obbligo del consumatore di
    rimborsare al finanziatore l'importo che sia stato gia' versato al fornitore» -/
def refundAfterTermination (instalmentsPaid chargesPaid : NatCents) : NatCents := instalmentsPaid + chargesPaid

/-! ## Early repayment -/

/-- An early repayment. -/
structure EarlyRepayment where
  dates : Dates
  repaidOn : Date
  /-- Last day of the contract as agreed. -/
  contractEnds : Date
  repaid : NatCents
  wholeResidualDebt : Bool
  /-- Interest that the consumer would have paid until the end. -/
  remainingInterest : NatCents
  /-- Costs of the lender directly linked with the repayment, justified objectively. -/
  lendersCosts : NatCents
  /-- Paid under an insurance that secures the credit. -/
  byInsurance : Bool
  creditLine : Bool
  /-- A fixed percentage laid down in the contract applies in the period of the repayment. -/
  fixedRate : Bool

/-- Cases in which nothing is owed to the lender.
    [DLGS:1993:385 art. 125-sexies] «L'indennizzo di cui al comma 4 non e' dovuto: a) se il rimborso anticipato e' effettuato in
    esecuzione di un contratto di assicurazione destinato a garantire il credito; b) se il rimborso anticipato riguarda un
    contratto di apertura di credito; c) se il rimborso anticipato ha luogo in un periodo in cui non si applica un tasso di
    interesse espresso da una percentuale specifica fissa predeterminata nel contratto; d) se l'importo rimborsato
    anticipatamente corrisponde all'intero debito residuo ed e' pari o inferiore a 10.000 euro.» -/
def EarlyRepayment.exempt (e : EarlyRepayment) : Bool :=
  e.byInsurance || e.creditLine || !e.fixedRate || (e.wholeResidualDebt && decide (e.repaid ≤ euros 10000))

/-- Highest rate of the compensation: 1 % if more than a year is left, else 0,5 %. -/
def EarlyRepayment.rate (e : EarlyRepayment) : BasisPoints := if plainExpiry e.repaidOn (.years 1) < e.contractEnds then 100 else 50

/-- Most that the lender can ask for the early repayment.
    [DLGS:1993:385 art. 125-sexies] «ha diritto a un indennizzo equo e oggettivamente giustificato per eventuali costi
    direttamente collegati al rimborso anticipato»
    [DLGS:1993:385 art. 125-sexies] «se la vita residua del contratto e' superiore a un anno, ovvero lo 0,5 per cento del
    medesimo importo, se la vita residua del contratto e' pari o inferiore a un anno. In ogni caso, l'indennizzo non puo'
    superare l'importo degli interessi che il consumatore avrebbe pagato per la vita residua del contratto.» `none`: contract
    under an earlier wording, for which only the exempt cases can be told, and these only if it was signed after 25 July 2021, the
    day on which the law that converted D.L. 73/2021 came into force:
    [DLGS:1993:385 art. 125-sexies] «si applica ai contratti sottoscritti successivamente alla data di entrata in vigore della legge
    di conversione del presente decreto» -/
def EarlyRepayment.mostCompensation (e : EarlyRepayment) : Option NatCents :=
  if e.exempt && decide (⟨2021, 7, 25⟩ < e.dates.concluded) then some 0
  else e.dates.under (min e.lendersCosts (min (applyBpsFloor e.repaid e.rate) e.remainingInterest))

/-- The compensation never exceeds one per cent of the sum repaid, nor the interest saved. -/
theorem compensation_bounds (e : EarlyRepayment) (x : NatCents) (h : e.mostCompensation = some x) :
    x ≤ applyBpsFloor e.repaid 100 ∧ x ≤ e.remainingInterest := by
  unfold EarlyRepayment.mostCompensation at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · unfold Dates.under at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      refine ⟨Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_left _ _) ?_),
        Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)⟩
      unfold applyBpsFloor EarlyRepayment.rate
      apply Nat.div_le_div_right
      apply Nat.mul_le_mul_left
      split <;> decide
    · simp at h

/-- Repaying 10,000 euros, the whole rest, is free; for one cent more the lender may ask up to a hundred euros. -/
theorem ten_thousand_cliff :
    let e : NatCents → EarlyRepayment := fun x =>
      ⟨⟨⟨2027, 1, 10⟩, some ⟨2026, 6, 1⟩⟩, ⟨2028, 1, 10⟩, ⟨2030, 1, 10⟩, x, true, euros 900, euros 300, false, false, true⟩
    (e (euros 10000)).mostCompensation = some 0 ∧ (e (euros 10000 + 1)).mostCompensation = some (euros 100) := by
  decide +kernel

/-- A cost of the credit, for the reduction. -/
inductive CostItem where
  | interest
  /-- Asked by the lender, whether or not it depends on the duration, for itself or in favour of a third party. -/
  | byLender
  /-- Asked by a third party and paid directly to it. -/
  | byThirdPartyDirectly (dependsOnDuration : Bool)
  | tax
  deriving DecidableEq, Repr

/-- Whether the cost is reduced when the credit is repaid early; `none` for contracts under an earlier wording, except where a
    transitional rule answers: for those made up to 25 July 2021 taxes are not reduced. Reading adopted: all taxes are left out;
    the other reading is that only those are which do not depend on the duration, as for the expenses named with them. A cost of a
    third party that does depend on it is not among the exclusions, and so is reduced.
    [DLGS:1993:385 art. 125-sexies] «comprende anche i costi che non dipendono dalla durata di tale contratto di credito,
    inclusi quelli relativi ad attivita' pienamente esaurite all'atto della concessione del credito, e le spese addebitate dal
    finanziatore a favore di un terzo. Sono escluse dal calcolo della riduzione le imposte e le spese applicate da un terzo e
    pagate direttamente a quest'ultimo dal consumatore e che non dipendono dalla durata del contratto di credito.»
    [DLGS:1993:385 art. 125-sexies] «non sono comunque soggetti a riduzione le imposte e i costi sostenuti per la conclusione
    dei medesimi contratti» (earlier contracts) -/
def CostItem.reduced (k : CostItem) (c : Dates) : Option Bool :=
  if k = .tax ∧ c.concluded ≤ ⟨2021, 7, 25⟩ then some false
  else c.under (match k with
    | .interest | .byLender => true
    | .byThirdPartyDirectly dependsOnDuration => dependsOnDuration
    | .tax => false)

inductive Criterion where
  | linear
  | amortizedCost
  deriving DecidableEq, Repr

/-- Criterion of the reduction. For contracts up to 25 July 2021 the transitional rule names the same default.
    [DLGS:1993:385 art. 125-sexies] «Ove non sia diversamente indicato, si applica il criterio del costo ammortizzato. 3. Salva
    diversa pattuizione tra il finanziatore e l'intermediario del credito», the lender recovers from the intermediary the part
    of its fee. -/
def criterion (stated : Option Criterion) : Criterion := stated.getD .amortizedCost

/-- Reduction by the linear criterion, for a cost spread over the contract: the share of the days left.
    [DLGS:1993:385 art. 125-sexies] «proporzionata alla durata residua del contratto di credito» -/
def linearReduction (cost : NatCents) (daysLeft daysInAll : Nat) : NatCents :=
  if daysInAll = 0 then 0 else cost * min daysLeft daysInAll / daysInAll

/-- The reduction is never more than the cost, and it is the whole cost on the first day. -/
theorem linearReduction_bounds (cost : NatCents) (left all : Nat) (h : 0 < all) :
    linearReduction cost left all ≤ cost ∧ linearReduction cost all all = cost := by
  have hz : all ≠ 0 := by omega
  constructor
  · simp only [linearReduction, hz, ite_false]
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm all]; exact Nat.mul_le_mul_left cost (Nat.min_le_right left all))
  · simp only [linearReduction, hz, ite_false, Nat.min_self]
    exact Nat.mul_div_cancel cost h

/-! ## Assignment of the claim -/

/-- Whether the consumer can raise a defence against the assignee: always when he could raise it against the assignor. That he
    accepted the assignment, which under art. 1248 of the Civil Code can cost a debtor the set-off, changes nothing.
    [DLGS:1993:385 art. 125-septies] «il consumatore puo' sempre opporre al cessionario tutte le eccezioni che poteva far valere
    nei confronti del cedente, ivi inclusa la compensazione, anche in deroga al disposto dell'articolo 1248 del codice civile»
    [DLGS:1993:385 art. 125-septies] «Il consumatore e' informato della cessione del credito, a meno che il cedente, in accordo
    con il cessionario, continui a gestire il credito nei confronti del consumatore.» -/
def defenceAgainstAssignee (againstAssignor _acceptedAssignment : Bool) : Bool := againstAssignor

end ItalianLaw.Business.ConsumerCredit
