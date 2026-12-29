import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Offers of securities and other financial products to the public

When a prospectus is needed, what must happen before the offer starts, who answers for its contents and for how long,
when an investor may take back his acceptance, the documents of open funds, crowdfunding, advertising, and what a breach
costs. Consolidated law on finance, D.Lgs. 24 February 1998, n. 58. Who may meet the client off the premises, and the
seven days for withdrawal, are in `Business/FinancialAdvisers.lean`; take-over bids are in `Business/Finance.lean`.

    COVERS DLGS:1998:58 93-bis, 94, 94-bis, 96, 98, 98-ter, 98-ter.1, 100, 100-ter, 101, 191
    LEFT OUT DLGS:1998:58 93-bis: only the classes of products are used; the other definitions name acts of the Union, the lead manager, the home and host State, and the KIID and KID
    LEFT OUT DLGS:1998:58 94: agreements between the authorities and time limits for approval, which are in the Regulation
    LEFT OUT DLGS:1998:58 95, 98-quater: what the Consob lays down by regulation, such as duties to inform in offers of securities without prospectus above 8 million euros (from 5 June 2026) and equal treatment of the addressees
    LEFT OUT DLGS:1998:58 97, 98-quinquies: requests of the Consob for data and documents to issuers, offerors, intermediaries and buyers
    LEFT OUT DLGS:1998:58 98-ter.1: a KID chosen for investors who are not retail must follow Regulation (EU) 1286/2014; not modelled
    LEFT OUT DLGS:1998:58 99: powers of the Consob to suspend or forbid an offer or trading; an offer that goes on in spite of such an order is not modelled
    LEFT OUT DLGS:1998:58 100-bis: repealed by D.Lgs. 27 March 2026, n. 47; the source gives no text
    LEFT OUT DLGS:1998:58 101: how the Consob acquires the advertising material (paragraph 1), and its orders that forbid advertising or the offer (paragraph 4, letters c and d)
    LEFT OUT DLGS:1998:58 187-quinquiesdecies: only the increase for a gain above the maximum is used
    LEFT OUT DLGS:1998:58 190-quater: only the fine for breach of art. 100-ter, paragraph 9, is used
    LEFT OUT DLGS:1998:58 191: officers and staff are fined too in the cases of art. 190-bis, not modelled; nor closed alternative funds under Regulation (EU) 2019/1156
    LEFT OUT DLGS:1998:58 191-bis: accessory sanctions on natural persons, and refusal of a prospectus to an issuer or offeror for repeated breaches
    LEFT OUT DLGS:1998:58 194.1: from the ninth month after 7 August 2026 only relevant breaches are sanctioned, as a regulation defines them; no least fine of this module is above the 30 000 euros that make a breach relevant in any case
    LEFT OUT DLGS:1998:58 191-ter: only the fines for artt. 98, 98-ter, 98-ter.1 and 101 are used, not the temporary loss of requirements (paragraph 6); the fine for the key information document under art. 193-quinquies comes on top and is missing
    LEFT OUT DLGS:2026:86 2, 4: only the change of the days in art. 94-bis and the date for art. 100 are used

What Regulation (EU) 2017/1129 on the prospectus and Regulation (EU) 2020/1503 on crowdfunding demand, and the figures
in the regulations of the Consob, are inputs. That there is an offer to the public in the sense of art. 1, paragraph 1, letter
t, is presupposed. The articles name no nullity of a contract concluded in a wrong offer, so
no definition here answers "void".
-/

namespace ItalianLaw.Business.SecuritiesOffers

open ItalianLaw.Core

/-! ## Products and exemptions (artt. 93-bis, 100, 100-ter) -/

inductive Product where
  /-- *Titoli*. [DLGS:1998:58 art. 93-bis] «i valori mobiliari individuati dall'articolo 2, paragrafo 1, lettera a), del
      regolamento prospetto, ivi incluse le quote o azioni di Oicr chiusi» -/
  | securities
  /-- Units or shares of open collective investment undertakings. -/
  | openFund
  /-- Any other financial product. -/
  | other
  deriving DecidableEq, Repr

/-- How far Chapter I reaches an offer. Reading adopted: the chapter is artt. 93-bis to 101; the source prints no headings of
    chapters, but art. 101-bis opens another subject with definitions of its own. -/
inductive Regime where
  | full
  /-- No duty to publish a prospectus; the rest of the chapter stays. -/
  | noProspectus
  /-- The chapter does not apply. -/
  | outside
  deriving DecidableEq, Repr

structure Offer where
  day : Date
  product : Product
  /-- An offer of Regulation 2017/1129, art. 1, paragraph 2, letters b to f. -/
  excludedByRegulation : Bool
  /-- For securities: the conditions of its art. 3, paragraph 2, are met, or another provision of that Regulation, which
      governs these offers (art. 94, paragraph 1), frees them from the prospectus. -/
  regulationExemption : Finding
  crowdfunding : Bool
  /-- Only to qualified investors, as the Consob defines them. -/
  qualifiedOnly : Bool
  /-- For open funds: an Italian harmonised fund (*OICVM italiano*). -/
  italianUcits : Bool
  recipients : Nat
  /-- Greatest number of persons in the regulation of the Consob, if known. -/
  recipientsLimit : Option Nat
  amount : NatCents
  /-- Greatest total amount in the regulation of the Consob, if known. -/
  amountLimit : Option NatCents
  /-- Money market instruments issued by a bank, and their maturity in full months, a fraction left out. -/
  bankMoneyMarket : Bool
  maturityMonths : Nat
  /-- A regulation of the Consob under paragraph 4 touches this kind of offer. -/
  consobExemption : Finding

/-- One of the four cases of art. 100, paragraph 3.
    [DLGS:1998:58 art. 100] «a) rivolte ai soli investitori qualificati, come definiti dalla Consob» «b) rivolte a un numero
    di soggetti non superiore a quello indicato dalla Consob con regolamento; c) di ammontare complessivo non superiore a
    quello indicato dalla Consob con regolamento; d) aventi ad oggetto strumenti del mercato monetario emessi da banche con
    una scadenza inferiore a dodici mesi» -/
def Offer.listedExemption (o : Offer) : Option Bool :=
  if o.qualifiedOnly || o.recipientsLimit.any (o.recipients ≤ ·) || o.amountLimit.any (o.amount ≤ ·) ||
    (o.bankMoneyMarket && decide (o.maturityMonths < 12)) then some true
  else if o.recipientsLimit.isNone || o.amountLimit.isNone then none else some false

/-- `none`: a figure or finding is missing, or the text does not decide.
    [DLGS:1998:58 art. 100-ter] «Salvo quanto previsto dal presente articolo, le disposizioni del presente Capo non si
    applicano alle offerte di crowdfunding.»
    [DLGS:1998:58 art. 100] «Le disposizioni del presente Capo non si applicano alle offerte di cui all'articolo 1,
    paragrafo 2, lettere da b) a f), del regolamento prospetto.» «Sono esentate dall'obbligo di pubblicazione del prospetto
    le offerte al pubblico di titoli, ove ricorrano le condizioni di cui all'articolo 3, paragrafo 2, del regolamento
    prospetto» «Le disposizioni del presente Capo non si applicano alle offerte aventi ad oggetto prodotti finanziari
    diversi dai titoli e» «La Consob puo' individuare con regolamento le offerte al pubblico di prodotti finanziari diversi
    dai titoli alle quali le disposizioni del presente Capo non si applicano in tutto o in parte.»
    The present wording on securities holds from 5 June 2026: [DLGS:2026:86 art. 4] «si applicano a decorrere dal 5 giugno
    2026». Before, an amount fixed by the Consob had to be kept as well ([DLGS:2026:86 art. 2] «le offerte di titoli di
    ammontare complessivo non superiore a quello indicato dalla Consob»), which is not an input: `none` for an earlier offer
    that meets the conditions of the Regulation. An exemption under paragraph 4 may be partial: also `none`.
    Italian harmonised funds offered to qualified investors only: letter a takes the offer out of the chapter, while
    art. 98-ter.1, in the same chapter, orders a notice for such funds not offered to retail investors; `none`.
    `outside` does not mean free of rules: crowdfunding keeps art. 100-ter and its Regulation. -/
def Offer.regime (o : Offer) : Option Regime :=
  if o.crowdfunding || o.excludedByRegulation then some .outside
  else match o.product with
    | .securities =>
      match o.regulationExemption with
      | .denied => some .full
      | .established => if o.day < ⟨2026, 6, 5⟩ then none else some .noProspectus
      | .unassessed => none
    | p =>
      if p = .openFund ∧ o.italianUcits = true ∧ o.qualifiedOnly = true then none
      else match o.listedExemption with
        | some true => some .outside
        | some false => if o.consobExemption = .denied then some .full else none
        | none => none

/-- Exactly at the number fixed by the Consob the offer is still exempt, one person more and it is not for this reason. -/
theorem recipients_threshold (o : Offer) (n m : Nat) (hq : o.qualifiedOnly = false) (hb : o.bankMoneyMarket = false)
    (hn : o.recipientsLimit = some n) (hm : o.amountLimit = some m) (ha : m < o.amount) :
    o.listedExemption = some (decide (o.recipients ≤ n)) := by
  have h' : ¬ o.amount ≤ m := Nat.not_le.mpr ha
  by_cases h : o.recipients ≤ n <;> simp [Offer.listedExemption, hq, hb, hn, hm, h, h']

/-- Securities are never taken out of the whole chapter for the small size or the qualified addressees of art. 100(3). -/
theorem securities_only_lose_the_prospectus (o : Offer) (hp : o.product = .securities) (hc : o.crowdfunding = false)
    (he : o.excludedByRegulation = false) : o.regime ≠ some .outside := by
  unfold Offer.regime
  simp only [hp, hc, he]
  cases o.regulationExemption <;> by_cases h : o.day < ⟨2026, 6, 5⟩ <;> simp [h]

/-! ## Before the offer: securities (art. 94) -/

/-- Whether an offer of securities may be made under this chapter; other rules may bind an offer outside it.
    `rulesOfRegulation`: approval, publication and contents are as the
    Regulation demands, which this article only recalls.
    [DLGS:1998:58 art. 94] «L'offerta pubblica di titoli e' disciplinata dal regolamento prospetto e dalle disposizioni
    attuative, nonche' dalle disposizioni della presente sezione.» «Coloro che intendono effettuare un'offerta al pubblico
    di titoli presentano la domanda di approvazione del prospetto alla Consob, allegandone una bozza.»
    `italyHomeState`: Italy is the *Stato membro d'origine* of art. 93-bis. If it is only the host State and no application
    was made to the Consob, `none`: the sentence makes no difference between the two, but refers to the Regulation. -/
def securitiesOfferAllowed (r : Regime) (italyHomeState applicationWithDraft : Bool) (rulesOfRegulation : Finding) :
    Option Bool :=
  match r with
  | .outside => some true
  | .noProspectus => rulesOfRegulation.decide true false
  | .full =>
    if rulesOfRegulation = .denied then some false
    else if applicationWithDraft then rulesOfRegulation.decide true false
    else if italyHomeState then some false else none

/-- What the prospectus must say about those who answer for it.
    [DLGS:1998:58 art. 94] «sono chiaramente indicate nel prospetto con i loro nomi e la loro funzione o, nel caso di
    persone giuridiche, con la denominazione e la sede legale; e' inoltre riportata una loro attestazione certificante che,
    per quanto a loro conoscenza, le informazioni del prospetto sono conformi ai fatti e che nel prospetto non vi sono
    omissioni tali da alterarne il senso» -/
structure ResponsiblePerson where
  legalPerson : Bool
  name : Bool
  function : Bool
  seat : Bool
  statement : Bool

def ResponsiblePerson.shownRightly (p : ResponsiblePerson) : Bool :=
  p.name && p.statement && (if p.legalPerson then p.seat else p.function)

/-! ## Before the offer: other products (artt. 94-bis, 96) -/

/-- What the Consob has done with the application. -/
inductive Decision where
  | approved (day : Date)
  | refused
  /-- The time for the decision has passed without one. -/
  | silent
  | pending
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 94-bis] «La mancata decisione da parte della Consob nei termini previsti non costituisce
    approvazione del prospetto.» -/
def Decision.approvedOn : Decision → Option Date
  | .approved d => some d
  | _ => none

theorem silence_is_no_approval : Decision.silent.approvedOn = none := rfl

structure ProspectusProcedure where
  applicationWithDraft : Bool
  decision : Decision
  published : Option Date
  offerStarts : Date
  /-- A summary in short and non-technical language with the key information is included. -/
  summary : Bool
  /-- All information that matters for a well-founded judgement, in a form easy to analyse and understand. -/
  contents : Finding

/-- Whether the procedure for an offer of products other than securities and open funds, inside the chapter (`Regime.full`),
    keeps to paragraph 1. The order of
    events within one day is not seen here.
    [DLGS:1998:58 art. 94-bis] «pubblicano preventivamente un prospetto. A tal fine, presentano la domanda di approvazione
    dello stesso alla Consob, allegandone la bozza. Il prospetto non puo' essere pubblicato finche' non e' approvato dalla
    Consob» «Il prospetto contiene, in una forma facilmente analizzabile e comprensibile, tutte le informazioni che, a
    seconda delle caratteristiche dell'emittente e dei prodotti finanziari offerti, siano rilevanti per un investitore»
    «Il prospetto contiene, altresi', una nota di sintesi la quale, concisamente e con linguaggio non tecnico, fornisce le
    informazioni chiave.» -/
def ProspectusProcedure.complies (p : ProspectusProcedure) : Option Bool :=
  match p.decision.approvedOn, p.published with
  | some a, some b =>
    if p.applicationWithDraft = true ∧ p.summary = true ∧ a ≤ b ∧ b ≤ p.offerStarts then p.contents.decide true false
    else some false
  | _, _ => some false

/-- Without an approval no other fact saves the offer. -/
theorem no_approval_no_offer (p : ProspectusProcedure) (h : p.decision.approvedOn = none) :
    p.complies = some false := by
  simp [ProspectusProcedure.complies, h]

/-- Opinion of the auditor on the accounts. -/
inductive Opinion where
  | favourable
  /-- With remarks, but neither negative nor impossible to give. -/
  | withRemarks
  | negative
  /-- The auditor declares that he cannot give an opinion. -/
  | impossible
  | noReport
  deriving DecidableEq, Repr

/-- Whether the accounts allow the offer. `accounts`: the last yearly and, if drawn up, consolidated accounts, and those
    approved or drawn up while the offer runs. Only for products other than securities.
    [DLGS:1998:58 art. 96] «sono corredati delle relazioni di revisione nelle quali un revisore legale o una societa' di
    revisione legale iscritti nel registro» «esprimono il proprio giudizio. L'offerta non puo' essere effettuata se il
    revisore legale o la societa' di revisione legale hanno espresso un giudizio negativo ovvero si sono dichiarati
    impossibilitati ad esprimere un giudizio.»
    `none` for an issuer that has no accounts yet: the article does not speak of it. -/
def accountsAllow (accounts : List Opinion) : Option Bool :=
  if accounts.isEmpty then none else some (accounts.all (fun o => o == .favourable || o == .withRemarks))

/-- Good accounts of the last year do not outweigh bad ones approved while the offer runs. -/
theorem one_bad_opinion_stops (accounts : List Opinion) (h : .negative ∈ accounts ∨ .impossible ∈ accounts) :
    accountsAllow accounts = some false := by
  have hne : accounts.isEmpty = false := by
    cases accounts with
    | nil => simp at h
    | cons _ _ => rfl
  have hall : accounts.all (fun o => o == .favourable || o == .withRemarks) = false := by
    rw [List.all_eq_false]
    rcases h with h | h
    · exact ⟨_, h, by decide⟩
    · exact ⟨_, h, by decide⟩
  simp [accountsAllow, hne, hall]

/-! ## Supplement and taking back an acceptance (art. 94-bis, paragraphs 4, 6, 7) -/

/-- Whether a supplement is due. [DLGS:1998:58 art. 94-bis] «Qualunque fatto nuovo significativo, errore o imprecisione
    rilevanti relativi alle informazioni contenute nel prospetto che possano influire sulla valutazione dei prodotti
    finanziari e che sopravvengano o siano rilevati tra il momento in cui e' approvato il prospetto e quello in cui si
    chiude il periodo di offerta deve essere menzionato senza indebito ritardo in un supplemento al prospetto.» -/
def supplementDue (significant : Finding) (approved offerCloses factKnown : Date) : Option Bool :=
  if approved ≤ factKnown ∧ factKnown ≤ offerCloses then significant.decide true false else some false

/-- Whether the step on a new fact complies: `published` tells whether a supplement was published, `undueDelay` whether it
    came too late; the text gives no number of days. -/
def supplementStep (due published : Bool) (undueDelay : Finding) : Option Bool :=
  if !due then some true else if !published then some false else undueDelay.decide false true

/-- Working days for the right to take back an acceptance after a supplement.
    [DLGS:1998:58 art. 94-bis] «esercitabile entro tre giorni lavorativi dopo tale pubblicazione»
    Three replaced two in 2026: [DLGS:2026:86 art. 2] «all'articolo 94-bis, comma 7, primo periodo». The source gives 22 May
    2026 as the first day of the wording. Reading adopted: the day of publication of the supplement decides, since the
    decree has no rule for offers under way; the other reading looks at the day of acceptance. -/
def supplementWorkingDays (published : Date) : Nat := if published < ⟨2026, 5, 22⟩ then 2 else 3

/-- Whether the investor may take back the acceptance after a supplement. `workingDaysPassed`: working days from the
    publication to the revocation; `extended`: days granted by the issuer or offeror, if more.
    `none`: the fact came up on the very day of closing or delivery, and the hour decides.
    [DLGS:1998:58 art. 94-bis] «Gli investitori che hanno gia' accettato di acquistare o sottoscrivere i prodotti finanziari
    prima della pubblicazione di un supplemento hanno il diritto» «di revocare la loro accettazione, sempre che il fatto
    nuovo significativo, l'errore o l'imprecisione rilevante siano emersi o siano stati rilevati prima della chiusura del
    periodo di offerta o della consegna dei prodotti finanziari, se precedente. Tale termine puo' essere prorogato
    dall'emittente o dall'offerente.» -/
def revocableAfterSupplement (acceptedBefore : Bool) (published factKnown closes : Date) (delivered : Option Date)
    (extended workingDaysPassed : Nat) : Option Bool :=
  let limit := match delivered with
    | some d => Date.min closes d
    | none => closes
  if acceptedBefore = false ∨ limit < factKnown ∨ max extended (supplementWorkingDays published) < workingDaysPassed then
    some false
  else if factKnown < limit then some true else none

/-- Whether the supplement states the time rightly: the last day is named, and it is not earlier than the law allows.
    [DLGS:1998:58 art. 94-bis] «La data ultima entro la quale il diritto di revoca dell'accettazione e' esercitabile e'
    indicata nel supplemento.» -/
def supplementStatesTerm (published : Date) (statedWorkingDays : Option Nat) : Bool :=
  statedWorkingDays.any (supplementWorkingDays published ≤ ·)

/-- Working days beyond the legal ones count only if the issuer or offeror granted them. -/
theorem fourth_day_needs_extension :
    revocableAfterSupplement true ⟨2026, 9, 1⟩ ⟨2026, 8, 31⟩ ⟨2026, 9, 30⟩ none 0 3 = some true ∧
    revocableAfterSupplement true ⟨2026, 9, 1⟩ ⟨2026, 8, 31⟩ ⟨2026, 9, 30⟩ none 0 4 = some false ∧
    revocableAfterSupplement true ⟨2026, 9, 1⟩ ⟨2026, 8, 31⟩ ⟨2026, 9, 30⟩ none 5 4 = some true := by decide

/-- What the prospectus says on price and quantity. -/
structure PriceTerms where
  finalPrice : Bool
  finalQuantity : Bool
  maximumPrice : Bool
  maximumQuantity : Bool
  /-- Methods of valuation and the criteria or conditions for the final price, with an explanation of the methods. -/
  methodsExplained : Bool

/-- Whether acceptances may be taken back because price or quantity was open.
    [DLGS:1998:58 art. 94-bis] «Ove il prospetto non indichi il prezzo d'offerta definitivo o la quantita' di prodotti
    finanziari definitiva da offrire al pubblico, ne' siano presenti il prezzo massimo o la quantita' massima di prodotti
    finanziari o i metodi di valutazione ed i criteri o le condizioni in base ai quali il prezzo di offerta definitivo deve
    essere determinato, nonche' una spiegazione dei metodi di valutazione utilizzati, l'accettazione dell'acquisto o della
    sottoscrizione dei prodotti finanziari puo' essere revocata»
    `none` where the prospectus has a substitute, but for the other of the two (the greatest quantity, while the price is
    open): the words do not say whether it serves. -/
def PriceTerms.revocable (p : PriceTerms) : Option Bool :=
  let priceSettled := p.finalPrice || p.maximumPrice || p.methodsExplained
  let quantitySettled := p.finalQuantity || p.maximumQuantity
  if priceSettled && quantitySettled then some false
  else if !(p.maximumPrice || p.maximumQuantity || p.methodsExplained) then some true
  else none

/-- Whether the term in the prospectus for taking back is long enough, in working days from the filing of the final price or
    quantity. [DLGS:1998:58 art. 94-bis] «entro il termine indicato nel prospetto e comunque entro un termine non inferiore
    a due giorni lavorativi calcolati a decorrere dal momento in cui vengono depositati il prezzo d'offerta definitivo o la
    quantita' dei prodotti finanziari offerti al pubblico» -/
def priceTermLongEnough (workingDays : Nat) : Bool := decide (2 ≤ workingDays)

/-- Two working days are enough after the filing of the price, no longer after a supplement. -/
theorem two_days_price_not_supplement (published : Date) (h : ¬ published < ⟨2026, 5, 22⟩) :
    priceTermLongEnough 2 = true ∧ supplementStatesTerm published (some 2) = false := by
  simp [priceTermLongEnough, supplementStatesTerm, supplementWorkingDays, h]

/-! ## Liability for the prospectus (art. 94, paragraphs 5, 8, 9)

For other products and open funds too: [DLGS:1998:58 art. 94-bis] «si applica l'articolo 94, commi 5, 6, 7 e 9. Per la
predisposizione della nota di sintesi, si applica il regime di responsabilita' previsto dal comma 8 dell'articolo 94.»
[DLGS:1998:58 art. 98-ter] «Si applica l'articolo 94, commi 5, 6, 7 e 9.» Paragraph 7 of art. 94 is repealed:
[DLGS:1998:58 art. 94] «COMMA ABROGATO DALLA L. 5 MARZO 2024, N. 21». -/

inductive Role where
  | issuerOrOfferor
  | guarantor
  /-- Answers for certain parts of the prospectus. -/
  | responsibleForParts
  deriving DecidableEq, Repr

/-- Whether this person answers for the investor's damage. `wrongInOwnPart`: the false or missing information is in the part
    for which the person is responsible.
    [DLGS:1998:58 art. 94] «L'emittente o l'offerente, a seconda dei casi, nonche' l'eventuale garante e le persone
    responsabili di talune parti delle informazioni contenute nel prospetto rispondono, queste ultime limitatamente a tali
    parti, dei danni subiti dall'investitore che abbia fatto ragionevole affidamento sulla veridicita' e completezza delle
    informazioni contenute nel prospetto e in un suo eventuale supplemento, a meno che non provi di aver adottato ogni
    diligenza» -/
def answersForProspectus (r : Role) (wrongInformation wrongInOwnPart damage : Bool) (reasonableReliance : Finding)
    (everyDiligenceProved : Bool) : Option Bool :=
  if !wrongInformation || !damage || everyDiligenceProved || (r == .responsibleForParts && !wrongInOwnPart) then some false
  else reasonableReliance.decide true false

/-- Whether liability can rest on the summary alone. [DLGS:1998:58 art. 94] «Nessuno puo' essere ritenuto civilmente
    responsabile esclusivamente in base alla nota di sintesi» «a meno che la nota di sintesi sia fuorviante, imprecisa o
    incoerente se letta insieme con altre parti del prospetto o non offra, se letta insieme con le altre parti del
    prospetto, le informazioni chiave» -/
def summaryAloneSuffices (misleadingImpreciseOrIncoherent lacksKeyInformation : Bool) : Bool :=
  misleadingImpreciseOrIncoherent || lacksKeyInformation

/-- Whether an action for damages is in time. [DLGS:1998:58 art. 94] «Le azioni risarcitorie sono esercitate entro cinque
    anni dalla pubblicazione del prospetto, salvo che l'investitore provi di avere scoperto le falsita' delle informazioni o
    le omissioni nei due anni precedenti l'esercizio dell'azione.»
    The paragraph does not call the term a limitation: no extension past a holiday is computed. -/
def actionInTime (published brought : Date) (discovered : Option Date) : Bool :=
  decide (brought ≤ plainExpiry published (.years 5)) ||
    discovered.any (fun d => decide (d ≤ brought ∧ brought ≤ plainExpiry d (.years 2)))

/-- An investor who proves a discovery in the last two years may sue however old the prospectus is: the paragraph sets no
    outer limit. Whether the general limitation of the civil code runs beside it is not said. -/
theorem no_outer_limit (published brought d : Date) (h₁ : d ≤ brought) (h₂ : brought ≤ plainExpiry d (.years 2)) :
    actionInTime published brought (some d) = true := by
  simp [actionInTime, h₁, h₂]

theorem action_example :
    actionInTime ⟨2020, 3, 2⟩ ⟨2025, 3, 2⟩ none = true ∧ actionInTime ⟨2020, 3, 2⟩ ⟨2025, 3, 3⟩ none = false ∧
    actionInTime ⟨2020, 3, 2⟩ ⟨2025, 3, 3⟩ (some ⟨2023, 3, 3⟩) = true := by decide

/-! ## Open funds (artt. 98-ter, 98-ter.1) -/

inductive Fund where
  /-- Italian harmonised fund (*OICVM italiano*). -/
  | italianUcits
  | euUcits
  | italianOpenAif
  /-- Open alternative fund of another State, of the EU or not. -/
  | foreignOpenAif
  deriving DecidableEq, Repr

structure FundOffer where
  fund : Fund
  toRetail : Bool
  /-- Day of the notice to the Consob. -/
  notice : Option Date
  offerStarts : Date
  prospectusAttached : Bool
  /-- Key information document of Regulation 1286/2014. -/
  kidAttached : Bool
  /-- Key information of Directive 2009/65/EC. -/
  kiidAttached : Bool
  /-- For alternative funds: the documents named by the Consob. -/
  offerDocumentsAttached : Bool

/-- Whether the notice to the Consob before the offer is in order.
    [DLGS:1998:58 art. 98-ter] «L'offerta al pubblico di quote o azioni di Oicr aperti italiani, FIA UE e non UE e'
    preceduta da una comunicazione alla Consob. Nel caso di offerta di OICVM italiani, alla comunicazione sono allegati il
    KID e il prospetto destinati alla pubblicazione. Nel caso di offerta di FIA italiani aperti, FIA UE e non UE, alla
    comunicazione e' allegata la documentazione d'offerta individuata dalla Consob»
    [DLGS:1998:58 art. 98-ter.1] «Nel caso in cui l'offerta di OICVM italiani non sia rivolta a investitori al dettaglio, gli
    offerenti scelgono se redigere il KIID o il KID.» «L'offerta di cui al comma 1 e' preceduta da una comunicazione alla
    Consob alla quale sono allegati il KIID o il KID e il prospetto.»
    Whether a notice given on the first day of the offer came before it is not seen here: it counts as in time.
    `none` for harmonised funds of other EU States, which paragraph 1 does not name: see `mayPublishFundDocuments`. -/
def FundOffer.noticeComplies (o : FundOffer) : Option Bool :=
  let before := o.notice.any (fun n => decide (n ≤ o.offerStarts))
  match o.fund with
  | .euUcits => none
  | .italianUcits => some (before && o.prospectusAttached && (o.kidAttached || (!o.toRetail && o.kiidAttached)))
  | .italianOpenAif | .foreignOpenAif => some (before && o.offerDocumentsAttached)

/-- The old key information does for investors who are not retail, never for retail ones. -/
theorem kiid_not_for_retail (o : FundOffer) (hf : o.fund = .italianUcits) (hr : o.toRetail = true)
    (hk : o.kidAttached = false) : o.noticeComplies = some false := by
  simp [FundOffer.noticeComplies, hf, hr, hk]

/-- Whether the documents may be published in Italy; `none` for Italian harmonised funds, for which the article names no
    procedure to wait for.
    [DLGS:1998:58 art. 98-ter] «il KID e il prospetto possono essere pubblicati in Italia una volta espletata la procedura di
    notifica prevista dall'articolo 42» «la documentazione d'offerta e' pubblicata quando si e' conclusa la procedura
    prevista dall'articolo 43 o dall'articolo 44 e dalle relative disposizioni di attuazione» -/
def mayPublishFundDocuments (procedureConcluded : Bool) : Fund → Option Bool
  | .italianUcits => none
  | _ => some procedureConcluded

/-- Whether the prospectus of a closed alternative fund may be published: for an Italian offer (home State) after the procedure
    of art. 43, for a fund of the EU (host State) after that of art. 44.
    [DLGS:1998:58 art. 98] «il prospetto e' pubblicato quando si e' conclusa la procedura prevista, rispettivamente,
    dall'articolo 43 e dall'articolo 44 e dalle relative disposizioni di attuazione» -/
def mayPublishClosedFundProspectus (procedureConcluded : Bool) : Bool := procedureConcluded

/-- Whether the prospectus of the fund is good enough. [DLGS:1998:58 art. 98-ter] «Il prospetto deve consentire agli
    investitori di poter ragionevolmente comprendere la natura e i rischi dell'investimento proposto e, di conseguenza,
    effettuare una scelta consapevole in merito all'investimento. Il prospetto ha natura precontrattuale.» -/
def fundProspectusComplies (understandable : Finding) : Option Bool := understandable.decide true false

/-- Whether the KIID complies. The name of the fund counts from 16 April 2026.
    [DLGS:1998:58 art. 98-ter.1] «Il KIID deve consentire agli investitori di poter ragionevolmente comprendere la natura e i
    rischi dell'investimento proposto» «Le informazioni chiave per gli investitori contenute nel KIID , compreso il nome
    dell'OICVM, sono corrette, chiare, non fuorvianti e coerenti con le corrispondenti parti del prospetto.»
    `europeanRules`: [DLGS:1998:58 art. 98-ter.1] «Il KIID e' redatto in conformita' ai regolamenti europei» -/
def kiidComplies (day : Date) (understandable : Finding) (correctClearCoherent nameMisleading europeanRules : Bool) :
    Option Bool :=
  if !correctClearCoherent || !europeanRules || (nameMisleading && decide ((⟨2026, 4, 16⟩ : Date) ≤ day)) then some false
  else understandable.decide true false

/-- [DLGS:1998:58 art. 98-ter.1] «Nessuno puo' essere ritenuto civilmente responsabile esclusivamente sulla base del KIID,
    ivi compresa la relativa traduzione, a meno che il KIID possa risultare fuorviante, impreciso o non coerente con le
    corrispondenti parti del prospetto.» -/
def kiidAloneSuffices (misleadingImpreciseOrIncoherent : Bool) : Bool := misleadingImpreciseOrIncoherent

/-! ## Crowdfunding (art. 100-ter)

That quotas of a limited liability company may be offered at all is in `Business/ShareholderAgreements.lean`:
[DLGS:1998:58 art. 100-ter] «In deroga a quanto previsto dall'articolo 2468, primo comma, del codice civile, le quote di
partecipazione in societa' a responsabilita' limitata possono costituire oggetto di offerta al pubblico di prodotti
finanziari, anche attraverso le piattaforme di crowdfunding, nei limiti previsti dal regolamento (UE) 2020/1503». The regime
for quotas below is an alternative that the investor may choose. -/

/-- What the alternative regime for quotas of a limited liability company demands of the intermediary and the platform. -/
inductive QuotaDuty where
  /-- [DLGS:1998:58 art. 100-ter] «intermediari abilitati alla prestazione di uno o piu' dei servizi di investimento
      previsti dall'articolo 1, comma 5, lettere a), b), c), c-bis), ed e)» -/
  | intermediaryEnabled
  /-- [DLGS:1998:58 art. 100-ter] «effettuano la sottoscrizione delle quote in nome proprio e per conto dei sottoscrittori o
      degli acquirenti che abbiano aderito» -/
  | ownNameForSubscribers
  /-- [DLGS:1998:58 art. 100-ter] «una certificazione attestante la loro titolarita' di soci per conto di terzi, sopportandone
      il relativo costo» -/
  | costOfFilingBorne
  /-- [DLGS:1998:58 art. 100-ter] «prevedono espressamente che l'adesione all'offerta di crowdfunding, in caso di buon fine
      della stessa e qualora l'investitore decida di avvalersi del regime alternativo di cui al presente comma, comporta il
      contestuale e obbligatorio conferimento di mandato» -/
  | mandateInTerms
  /-- [DLGS:1998:58 art. 100-ter] «tenendo adeguata evidenza dell'identita' degli stessi e delle quote possedute» -/
  | recordsOfHolders
  /-- [DLGS:1998:58 art. 100-ter] «rilascino, a richiesta del sottoscrittore o del successivo acquirente, una certificazione
      comprovante la titolarita' delle quote» -/
  | certificateOnRequest
  /-- [DLGS:1998:58 art. 100-ter] «consentano ai sottoscrittori che ne facciano richiesta di alienare le quote» -/
  | saleOnRequest
  /-- [DLGS:1998:58 art. 100-ter] «la facolta' di richiedere, in ogni momento, l'intestazione diretta a se' stessi delle quote
      di loro pertinenza» -/
  | directRegistrationAnyTime
  /-- [DLGS:1998:58 art. 100-ter] «e' chiaramente indicato nella piattaforma di crowdfunding, ove sono altresi' predisposte
      apposite idonee modalita' per consentire all'investitore di esercitare l'opzione oppure indicare l'intenzione di
      applicare il regime ordinario» -/
  | regimeShownWithChoice
  deriving DecidableEq, Repr

def quotaDuties : List QuotaDuty :=
  [.intermediaryEnabled, .ownNameForSubscribers, .costOfFilingBorne, .mandateInTerms, .recordsOfHolders,
    .certificateOnRequest, .saleOnRequest, .directRegistrationAnyTime, .regimeShownWithChoice]

/-- Duties that the procedure leaves out. -/
def missingQuotaDuties (provides : QuotaDuty → Bool) : List QuotaDuty := quotaDuties.filter (fun d => !provides d)

theorem no_missing_quota_duty_iff (provides : QuotaDuty → Bool) :
    missingQuotaDuties provides = [] ↔ ∀ d, provides d = true := by
  constructor
  · intro h d
    have := List.filter_eq_nil_iff.mp h d (by cases d <;> decide)
    simpa using this
  · intro h
    exact List.filter_eq_nil_iff.mpr (by simp [h])

/-- Whether the certificate was filed with the business register in time. [DLGS:1998:58 art. 100-ter] «entro i trenta giorni
    successivi alla chiusura dell'offerta, gli intermediari abilitati depositano al registro delle imprese» -/
def filedInTime (offerClosed filed : Date) : Bool :=
  decide (offerClosed ≤ filed ∧ filed ≤ plainExpiry offerClosed (.days 30))

/-- Whether a step that passes the certificate of ownership to someone else, or uses it to transfer the quota, is right:
    never. [DLGS:1998:58 art. 100-ter] «non e' trasferibile, neppure in via temporanea ne' a qualsiasi titolo, a terzi e non
    costituisce valido strumento per il trasferimento della proprieta' delle quote» -/
def certificateUseAllowed (passedToOthers usedToTransferQuota : Bool) : Bool := !passedToOthers && !usedToTransferQuota

/-- Whether the quota has passed to the buyer in the alternative regime. [DLGS:1998:58 art. 100-ter] «avviene mediante semplice
    annotazione del trasferimento nei registri tenuti dall'intermediario» -/
def quotaTransferred (noteInIntermediaryRegister : Bool) : Bool := noteInIntermediaryRegister

/-- Whether a written contract is needed to carry out a subscription, purchase or sale; `none` outside the ways of letters b
    and c of paragraph 2. [DLGS:1998:58 art. 100-ter] «effettuati secondo le modalita' previste alle lettere b) e c) del comma
    2, non necessita della stipulazione di un contratto scritto» -/
def writtenContractNeeded (alternativeRegime : Bool) : Option Bool := if alternativeRegime then some false else none

/-- For what the intermediary asks money. -/
inductive Charge where
  /-- Entry or transfer of the quotas in the alternative regime. -/
  | entryOrTransfer
  | anyOther
  deriving DecidableEq, Repr

inductive Payer where
  | subscriber
  | buyerOrSeller
  deriving DecidableEq, Repr

/-- What subscriber, buyer or seller owes the intermediary. [DLGS:1998:58 art. 100-ter] «La scritturazione e il trasferimento
    delle quote di cui al comma 2 non comportano costi o oneri ne' per l'acquirente ne' per l'alienante.» «Ogni corrispettivo,
    spesa o onere gravante sul sottoscrittore, acquirente o alienante e' indicato nel portale dell'offerta, con separata e
    chiara evidenziazione delle condizioni praticate da ciascuno degli intermediari coinvolti, nonche' in apposita sezione del
    sito internet di ciascun intermediario. In difetto, nulla e' dovuto agli intermediari.»
    `none`: a charge for the entry asked of the subscriber and shown in both places. The first sentence frees buyer and seller;
    the second names the subscriber beside them, so whether the first covers him is not said. -/
def chargeOwed (p : Payer) (c : Charge) (shownOnPortalSeparately shownOnOwnSite : Bool) (asked : NatCents) :
    Option NatCents :=
  if !(shownOnPortalSeparately && shownOnOwnSite) then some 0
  else match c, p with
    | .anyOther, _ => some asked
    | .entryOrTransfer, .buyerOrSeller => some 0
    | .entryOrTransfer, .subscriber => none

/-- A charge shown in only one of the two places is not owed, and one for the transfer never by buyer or seller. -/
theorem charge_owed_only_if_shown_twice (p : Payer) (c : Charge) (a s : Bool) (asked n : NatCents)
    (h : chargeOwed p c a s asked = some n) (hn : 0 < n) : c = .anyOther ∧ a = true ∧ s = true := by
  cases p <;> cases c <;> cases a <;> cases s <;> simp_all [chargeOwed] <;> omega

/-- Whether the key investment information sheet was made available as the Consob lays down. [DLGS:1998:58 art. 100-ter] «e'
    resa disponibile agli investitori» «secondo modalita' e termini stabiliti dalla Consob» -/
def keySheetStep (madeAvailable : Bool) (asConsobLaysDown : Finding) : Option Bool :=
  if madeAvailable then asConsobLaysDown.decide true false else some false

/-- Who answers for a sheet. `caseOfRegulation`: a case of art. 23, paragraph 10, or art. 24, paragraph 5, of the Regulation.
    [DLGS:1998:58 art. 100-ter] «il titolare del progetto e' responsabile delle informazioni fornite in una scheda contenente
    le informazioni chiave sull'investimento, comprese le sue eventuali traduzioni» «il fornitore di servizi di crowdfunding
    e' responsabile delle informazioni fornite in una scheda contenente le informazioni chiave sull'investimento a livello di
    piattaforma» -/
inductive SheetAuthor where
  | projectOwner
  | serviceProvider
  deriving DecidableEq, Repr

def sheetLiability (platformLevel caseOfRegulation : Bool) : Option SheetAuthor :=
  if caseOfRegulation then some (if platformLevel then .serviceProvider else .projectOwner) else none

/-- Whether a provider of crowdfunding services outside the Regulation gives the warning in full. `exactWords`: the wording of
    paragraph 9 is used. [DLGS:1998:58 art. 100-ter] «pubblicano sul proprio sito web e includono nelle informazioni rese alla
    clientela relative al servizio prestato la seguente avvertenza» «Questo servizio di crowdfunding non e' soggetto ad
    autorizzazione o vigilanza da parte della Banca d'Italia o della Consob. A questo servizio non si applicano le regole e le
    tutele previste dal regolamento europeo sui fornitori di servizi di crowdfunding n. 1503/2020.»
    «L'avvertenza e' attivata, in particolare, anche all'accesso al sito web del soggetto che presta il servizio e resta visibile per l'intera durata della navigazione.» -/
def warningComplies (exactWords onSite inClientInformation atAccess visibleThroughout : Bool) : Bool :=
  exactWords && onSite && inClientInformation && atAccess && visibleThroughout

/-! ## Advertising and selected information (art. 101) -/

/-- Whether an advertisement may be spread on `day` (the day of publication itself counts as after it), for an offer inside
    the chapter; `none` for securities, of which paragraph 2 does not speak. Reading adopted: for an open alternative fund
    `prospectusPublished` is the day on which its offer documents (art. 98-ter, paragraph 5-bis) were published; the paragraph
    names only the prospectus.
    [DLGS:1998:58 art. 101] «Prima della pubblicazione del prospetto e' vietata la diffusione di qualsiasi
    annuncio pubblicitario riguardante offerte al pubblico di prodotti finanziari diversi dai titoli.» -/
def advertisingTimeAllowed (p : Product) (prospectusPublished : Option Date) (day : Date) : Option Bool :=
  if p = .securities then none else some (prospectusPublished.any (fun d => decide (d ≤ day)))

/-- Whether its contents comply; `none` for securities and open funds, which paragraph 3 leaves out.
    [DLGS:1998:58 art. 101] «La pubblicita' relativa a un'offerta al pubblico di prodotti finanziari diversi dai titoli e dalle
    quote o azioni di OICR aperti e' effettuata secondo i criteri stabiliti dalla Consob con regolamento in conformita' alle
    disposizioni europee e, in ogni caso, avendo riguardo alla correttezza dell'informazione e alla sua coerenza con quella
    contenuta nel prospetto.» -/
def advertisingContentsComply (p : Product) (correct coherentWithProspectus : Bool) (consobCriteria : Finding) :
    Option Bool :=
  if p ≠ .other then none
  else if correct && coherentWithProspectus then consobCriteria.decide true false else some false

/-- A teaser before the prospectus is forbidden for every product but securities. -/
theorem no_teaser (p : Product) (day : Date) (h : p ≠ .securities) :
    advertisingTimeAllowed p none day = some false := by
  simp [advertisingTimeAllowed, h]

/-- Longest suspension of advertising on a well-founded suspicion. [DLGS:1998:58 art. 101] «per un periodo non superiore a dieci
    giorni lavorativi consecutivi per ciascuna occasione» (securities) «per un periodo non superiore a novanta giorni» (others) -/
inductive Suspension where
  | workingDays (n : Nat)
  | days (n : Nat)
  deriving DecidableEq, Repr

def longestSuspension : Product → Suspension
  | .securities => .workingDays 10
  | _ => .days 90

/-- Whether information given to some investors is shared as it must be. `none` if it is not shared, and
    - the product is a security: the words name other products only for what is said at meetings, and do not settle whether
      the whole paragraph is so limited; or
    - the offer is outside the chapter: art. 100 takes it out, and this paragraph, which is in the chapter, speaks of offers
      addressed only to qualified investors (`qualified_only_outside`).
    [DLGS:1998:58 art. 101] «A prescindere dall'obbligo di pubblicazione di un prospetto, le informazioni rilevanti fornite
    dall'emittente o dall'offerente agli investitori qualificati o a categorie speciali di investitori, comprese le informazioni
    comunicate nel corso di riunioni riguardanti offerte di prodotti finanziari diversi dai titoli, devono essere divulgate a
    tutti gli investitori qualificati o a tutte le categorie speciali di investitori a cui l'offerta e' diretta in esclusiva.» -/
def selectedInformationShared (r : Regime) (p : Product) (relevant toAllAddressees : Bool) : Option Bool :=
  if !relevant || toAllAddressees then some true else if p = .securities ∨ r = .outside then none else some false

/-- FINDING: art. 101, paragraph 5, orders equal information in offers of other products addressed only to qualified investors,
    but art. 100, paragraph 3, letter a, takes every such offer out of the chapter in which art. 101 stands. The paragraph keeps
    its use for offers addressed only to special categories of investors that no exemption of art. 100 covers. -/
theorem qualified_only_outside (o : Offer) (hp : o.product = .other) (hq : o.qualifiedOnly = true) :
    o.regime = some .outside ∧ selectedInformationShared .outside .other true false = none := by
  constructor
  · unfold Offer.regime
    simp [hp, hq, Offer.listedExemption]
  · rfl

/-! ## Fines (artt. 191, 191-ter, 190-quater) -/

inductive Breach where
  /-- Provisions listed in art. 38, paragraph 1, letter a, of the prospectus Regulation. -/
  | regulation
  /-- An offer without a prospectus approved under art. 94-bis, paragraph 3. -/
  | noApprovedProspectus
  /-- Another breach of art. 94-bis, paragraph 1 or 4. -/
  | prospectusRules
  /-- Art. 96. -/
  | accounts
  /-- Art. 101; `openFund`: in an offer of an open fund. -/
  | advertising (openFund : Bool)
  /-- Art. 98, in an offer of a closed alternative fund; `italyHomeState`: Italy is the home State of the offer. -/
  | closedFundPublication (italyHomeState : Bool)
  /-- Art. 98-ter, paragraph 1, and art. 98-ter.1, paragraph 2. -/
  | fundNotice
  /-- Art. 98-ter, paragraph 3, and art. 98-ter.1, paragraphs 3 and 4. -/
  | fundDocuments
  /-- Art. 98-ter, paragraphs 5 and 5-bis. -/
  | fundPublication
  /-- Art. 100-ter, paragraph 9. -/
  | crowdfundingWarning
  /-- Any other paragraph of art. 100-ter. -/
  | crowdfundingOther
  deriving DecidableEq, Repr

/-- Least fine, greatest fine, and the share of turnover (basis points) that replaces the greatest when it is higher.
    [DLGS:1998:58 art. 191] «si applica la sanzione amministrativa pecuniaria da cinquemila euro fino a cinque milioni di euro,
    ovvero fino al tre per cento del fatturato, quando tale importo e' superiore a euro cinque milioni» «Se la violazione delle
    disposizioni di cui al comma 1 e' commessa da una persona fisica si applica la sanzione amministrativa pecuniaria da
    cinquemila euro a settecentomila euro.» «Chiunque effettua un'offerta al pubblico in assenza di un prospetto approvato dalla
    Consob ai sensi dell'articolo 94-bis, comma 3, e' punito con la sanzione amministrativa pecuniaria da venticinquemila euro
    fino a cinque milioni di euro.» «Chiunque viola gli articoli 94-bis, commi 1 e 4, 96, 97, commi 1 e 3, 101» «da cinquemila
    euro fino a settecentocinquantamila euro»
    [DLGS:1998:58 art. 191-ter] «chiunque effettua un'offerta al pubblico in violazione degli articoli 98-ter, comma 1, e
    98-ter.1, comma 2, e' punito con la sanzione amministrativa pecuniaria da venticinquemila euro fino a cinque milioni di
    euro» «La stessa sanzione si applica in caso di violazione dell'articolo 98, limitatamente ai casi di offerta al pubblico di
    quote o azioni di FIA chiusi per le quali l'Italia e' lo Stato membro d'origine.»
    «chiunque viola gli articoli 98-ter, comma 3, e 98-ter.1, commi 3 e 4» «da cinquemila euro fino a cinque milioni di
    euro. Le medesime sanzioni si applicano alla violazione dell'articolo 101» «quando le stesse sono commesse nell'ambito di
    un'offerta di OICR aperti» «e' elevato fino al dieci per cento del fatturato, quando tale importo e' superiore a cinque
    milioni di euro»
    [DLGS:1998:58 art. 190-quater] «in caso di inosservanza dell'articolo 100-ter, comma 9, si applica la sanzione amministrativa
    pecuniaria da euro 500 fino a euro 500.000, ovvero fino al 5 per cento del fatturato»
    `none`: these three articles do not name the breach. Whether art. 190 does, which names artt. 42-44, is not examined. -/
def Breach.scale (company : Bool) : Breach → Option (NatCents × NatCents × BasisPoints)
  | .regulation => some (if company then (euros 5000, euros 5000000, 300) else (euros 5000, euros 700000, 0))
  | .noApprovedProspectus => some (euros 25000, euros 5000000, 0)
  | .prospectusRules | .accounts | .advertising false => some (euros 5000, euros 750000, 0)
  | .fundNotice | .closedFundPublication true => some (euros 25000, euros 5000000, if company then 1000 else 0)
  | .fundDocuments | .advertising true => some (euros 5000, euros 5000000, if company then 1000 else 0)
  | .crowdfundingWarning => some (euros 500, euros 500000, 500)
  | .fundPublication | .closedFundPublication false | .crowdfundingOther => none

/-- Least and greatest fine. `turnover` and `gain`: `none` if they cannot be determined.
    [DLGS:1998:58 art. 187-quinquiesdecies] «Se il vantaggio ottenuto dall'autore della violazione come conseguenza della
    violazione stessa e' superiore ai limiti massimi indicati nel presente articolo, la sanzione amministrativa pecuniaria e'
    elevata fino al doppio dell'ammontare del vantaggio ottenuto, purche' tale ammontare sia determinabile.»
    [DLGS:1998:58 art. 191] «Si applica l'articolo 187-quinquiesdecies, comma 1-quater.»
    [DLGS:1998:58 art. 191-ter] «si applica l'articolo 187-quinquiesdecies, comma 1-quater»; art. 190-quater, paragraph 3, says
    the same itself. -/
def Breach.fine (b : Breach) (company : Bool) (turnover gain : Option NatCents) : Option (NatCents × NatCents) :=
  (b.scale company).map fun (least, most, share) =>
    let top := max most (applyBpsFloor (turnover.getD 0) share)
    (least, if top < gain.getD 0 then 2 * gain.getD 0 else top)

/-- The same misleading advertisement costs a company with a turnover of 100 million euros up to 10 million in an offer of an
    open fund, and up to 750 000 euros for any other product. -/
theorem advertising_fund_or_not :
    (Breach.advertising true).fine true (some (euros 100000000)) none = some (euros 5000, euros 10000000) ∧
    (Breach.advertising false).fine true (some (euros 100000000)) none = some (euros 5000, euros 750000) := by decide

/-- For an offer without an approved prospectus the turnover does not matter: the greatest fine is the same for all sizes. -/
theorem unapproved_prospectus_ignores_turnover (company : Bool) (t t' g : Option NatCents) :
    Breach.noApprovedProspectus.fine company t g = Breach.noApprovedProspectus.fine company t' g := by
  simp [Breach.fine, Breach.scale, applyBpsFloor]

end ItalianLaw.Business.SecuritiesOffers
