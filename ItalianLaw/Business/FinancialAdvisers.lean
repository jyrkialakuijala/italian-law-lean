import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Business.CorporateLiability

/-!
# Financial advisers and off-premises offers

Who may provide investment services to the public, what an autonomous adviser and an advice company may do, when an
offer is made off the premises and by whom, the seven days in which the contract has no effect and the investor may
withdraw, the duties of a firm towards the clients of its tied advisers, and what a breach costs. Consolidated law on
finance, D.Lgs. 24 February 1998, n. 58. Public offers and their prospectus are in `Business/SecuritiesOffers.lean`.

    COVERS DLGS:1998:58 18, 18-bis, 18-ter, 30, 30-bis, 31, 32, 166, 196
    LEFT OUT DLGS:1998:58 1: only the lists of services and of professional clients and the tied adviser are used
    LEFT OUT DLGS:1998:58 18: powers of the Minister to add services and instruments (paragraph 5)
    LEFT OUT DLGS:1998:58 27, 29-bis: only the exception for tied agents established in the home State is used
    LEFT OUT DLGS:1998:58 31: how the register body is formed, financed and supervised, its powers to ask for data and to inspect, and what the Consob and the Minister lay down by regulation (rules of conduct towards clients included, paragraph 6, letter g)
    LEFT OUT DLGS:1998:58 32: the rules on distance marketing are left to a regulation of the Consob; only the definition is modelled
    LEFT OUT DLGS:1998:58 166: central counterparties, and reports of the authorities to the prosecutor
    LEFT OUT DLGS:1998:58 190: only the amounts of paragraph 1 and the paragraphs of artt. 30 and 31 it names are used; it does not apply to registered managers below the thresholds (paragraph 3.1), and officers and staff are fined under art. 190-bis
    LEFT OUT DLGS:1998:58 196: principles of the procedure and appeal
    LEFT OUT DLGS:1998:58 194.1: from the ninth month after 7 August 2026 only relevant breaches are sanctioned, as a regulation defines them; no amount of this module is above the 30 000 euros that make a breach relevant in any case
    LEFT OUT DLGS:1998:58 7-septies: suspension of advisers as a precaution
    LEFT OUT DLGS:1998:58 28: only its words on professional clients on request are used, to read art. 30
    LEFT OUT DLGS:2026:47 2, 11, 12: only what changes in artt. 18, 30 and 31, from when, and for whom the earlier wording stays, is used
    LEFT OUT DLGS:2026:39 1, 3: only the change of the services in art. 18 and its date are used
    LEFT OUT DLGS:2015:72 6: only the paragraph on the fivefold fines is used
    LEFT OUT DLGS:2017:129 5: only the new penalty in art. 166 is used
    LEFT OUT L:2005:262 39: only the doubling of penalties and the fivefold fines are used

The authorisation of a single firm for a single service (art. 19) and the general rules of conduct (artt. 21-24) are
outside: an answer `true` here means that no article of this module is broken.
Withdrawal of a consumer from a financial service sold at a distance has another source and other terms:
`Consumers.financialWithdrawalEnd` in `Business/Consumers.lean`, and `Business/DistanceFinancialServices.lean`.
Art. 32 still refers to D.Lgs. 19 August 2005, n. 190, which the source marks as repealed.
Not decided by these articles: whether withdrawal must be written, whether sending or receipt within the seven days
counts, and whether the investor may give up the seven days.
-/

namespace ItalianLaw.Business.FinancialAdvisers

open ItalianLaw.Core

/-! ## From when the wording of 2026 applies -/

/-- First day of the wording of artt. 18, 30 and 31 that D.Lgs. 47/2026 brought.
    [DLGS:2026:47 art. 11] «Le disposizioni modificative della parte II, titoli II e III, del testo unico di cui al
    decreto legislativo n. 58 del 1998, e le disposizioni modificative delle relative definizioni, si applicano a
    partire da nove mesi successivi all'entrata in vigore del presente decreto»
    The day of entry into force, 29 April 2026, is the one the source gives for the articles of that decree.
    For Italian managers under the former derogation the earlier wording stays longer: `Firm.italianManagerInTransition`. -/
def newWordingFrom : Date := (Span.months 9).lastDay ⟨2026, 4, 29⟩

def newWording (day : Date) : Bool := decide (newWordingFrom ≤ day)

theorem new_wording_from_january_2027 : newWordingFrom = ⟨2027, 1, 29⟩ := by decide

/-! ## Who may provide investment services (art. 18) -/

/-- [DLGS:1998:58 art. 1] «Per "servizi e attivita' di investimento" si intendono i seguenti, quando hanno per oggetto
    strumenti finanziari» -/
inductive Service where
  /-- Letter a. -/
  | ownAccount
  /-- Letter b. -/
  | executionOfOrders
  /-- Letter c. -/
  | firmCommitmentPlacement
  /-- Letter c-bis. -/
  | placement
  /-- Letter d. -/
  | portfolioManagement
  /-- Letter e. -/
  | orderTransmission
  /-- Letter f. -/
  | advice
  /-- Letter g. -/
  | multilateralFacility
  /-- Letter g-bis. -/
  | organisedFacility
  deriving DecidableEq, Repr

inductive Firm where
  | sim
  | euInvestmentFirm
  | italianBank
  | euBank
  /-- Firm of a third country that is not a bank. -/
  | thirdCountryFirm
  | thirdCountryBank
  /-- *Sgr autorizzata*. -/
  | authorisedSgr
  /-- *Sgr* below the thresholds, entered only in the register of art. 35-quaterdecies. -/
  | registeredSgr
  /-- Italian manager (`sgr`: an *Sgr*, else a Sicaf) that used the derogations of art. 35-undecies on 29 April 2026, for as long
      as the time to ask for authorisation or registration runs or the procedure is open.
      [DLGS:2026:47 art. 12] «in pendenza del termine di cui al comma 1 e fino alla conclusione dei procedimenti di
      autorizzazione o di registrazione ivi previsti, ai gestori italiani continuano ad applicarsi le disposizioni del testo
      unico cui al decreto legislativo n. 58 del 1998 e le relative disposizioni attuative nella formulazione anteriore alle
      modifiche introdotte dal presente decreto» -/
  | italianManagerInTransition (sgr : Bool)
  | euManagementCompany
  /-- Sicav or Sicaf that manages itself and is authorised. -/
  | authorisedSicavOrSicaf
  /-- Any other Sicav or Sicaf: only registered, or managed by someone else. -/
  | otherSicavOrSicaf
  /-- Another *gestore autorizzato* of art. 1: an authorised partnership company that manages itself, the managers of EuVECA,
      EuSEF, ELTIF and money market funds. -/
  | otherAuthorisedManager
  | euAifManager
  | nonEuAifManager
  /-- Entered in the register of art. 106 of the banking law. -/
  | financialIntermediary
  | anyoneElse
  deriving DecidableEq, Repr

/-- Whether the exercise of a service is reserved at all. [DLGS:1998:58 art. 18] «L'esercizio professionale nei confronti
    del pubblico dei servizi e delle attivita' di investimento e' riservato» -/
def reserved (professional towardsPublic : Bool) : Bool := professional && towardsPublic

/-- Whether art. 18 opens a service to this kind of firm; `none` if it does not decide.
    [DLGS:1998:58 art. 18] «e' riservato alle Sim, alle imprese di investimento UE, alle banche italiane, alle banche UE e
    alle imprese di paesi terzi» «Le Sgr autorizzate possono prestare professionalmente nei confronti del pubblico i
    servizi previsti dall'articolo 1, comma 5, lettere d), e) e f)» «Le societa' di gestione UE possono prestare
    professionalmente nei confronti del pubblico i servizi previsti dall'articolo 1, comma 5, lettere d), e) e f),
    qualora autorizzate nello Stato membro d'origine» (`homeAuthorised`)
    [DLGS:1998:58 art. 18] «nei casi e alle condizioni stabilite dalla Banca d'Italia, sentita la Consob, i servizi e le
    attivita' previsti dall'articolo 1, comma 5, lettere a) e b), limitatamente agli strumenti finanziari derivati,
    nonche' il servizio previsto dall'articolo 1, comma 5, lettere c) e c-bis)» (`bankOfItalyConditions`,
    `derivativesOnly`)
    The word that limits the *Sgr* to the authorised ones was inserted in 2026 (`newWording`).
    Transmission of orders by an *Sgr* or a management company of the EU before 16 April 2026: `none`. The two sentences on
    them then named only [DLGS:2026:39 art. 1] «lettere d) ed f)», and of the sentence that stood between them the source
    says only [DLGS:2026:39 art. 1] «il secondo periodo e' soppresso». [DLGS:2026:39 art. 3] «si applicano a decorrere dal
    16 aprile 2026»
    Managers of alternative funds from abroad: art. 18 does not name them, while [DLGS:1998:58 art. 30] «i GEFIA UE e non
    UE possono effettuare l'offerta fuori sede dei propri servizi e attivita' di investimento» supposes that they have
    services of their own; hence `none`. -/
def openTo (day : Date) (homeAuthorised derivativesOnly : Bool) (bankOfItalyConditions : Finding) (f : Firm)
    (s : Service) : Option Bool :=
  let managerService := s == .portfolioManagement || s == .orderTransmission || s == .advice
  let manager (may : Bool) : Option Bool :=
    if !(may && managerService) then some false
    else if s == .orderTransmission && decide (day < ⟨2026, 4, 16⟩) then none else some true
  match f with
  | .sim | .euInvestmentFirm | .italianBank | .euBank | .thirdCountryFirm | .thirdCountryBank => some true
  | .authorisedSgr => manager true
  | .registeredSgr => manager (!newWording day)
  | .italianManagerInTransition sgr => manager sgr
  | .euManagementCompany => manager homeAuthorised
  | .euAifManager | .nonEuAifManager => none
  | .financialIntermediary =>
    match s with
    | .ownAccount | .executionOfOrders =>
      if derivativesOnly then bankOfItalyConditions.decide true false else some false
    | .firmCommitmentPlacement | .placement => bankOfItalyConditions.decide true false
    | _ => some false
  | .authorisedSicavOrSicaf | .otherSicavOrSicaf | .otherAuthorisedManager | .anyoneElse => some false

/-- Whether a step in which `f` provides `s` keeps to art. 18. A service that is not professional, or not towards the
    public, is not reserved by it. Natural persons and companies of advisers: `adviceAllowed`. -/
def serviceStepAllowed (day : Date) (professional towardsPublic homeAuthorised derivativesOnly : Bool)
    (conditions : Finding) (f : Firm) (s : Service) : Option Bool :=
  if reserved professional towardsPublic then openTo day homeAuthorised derivativesOnly conditions f s else some true

/-- A financial intermediary of art. 106 may never manage portfolios or advise under art. 18. -/
theorem intermediary_never_manages (day : Date) (h d : Bool) (c : Finding) :
    openTo day h d c .financialIntermediary .portfolioManagement = some false ∧
    openTo day h d c .financialIntermediary .advice = some false := ⟨rfl, rfl⟩

/-- An *Sgr* that is only registered loses the three services on 29 January 2027; one that is still in the transition of
    art. 12 of the decree does not. -/
theorem registered_sgr_loses_services :
    openTo ⟨2027, 1, 28⟩ false false .unassessed .registeredSgr .advice = some true ∧
    openTo ⟨2027, 1, 29⟩ false false .unassessed .registeredSgr .advice = some false ∧
    openTo ⟨2027, 1, 29⟩ false false .unassessed (.italianManagerInTransition true) .advice = some true := by decide

/-- Other business of a *Sim*. [DLGS:1998:58 art. 18] «Le SIM possono prestare professionalmente nei confronti del
    pubblico i servizi accessori e altre attivita' finanziarie, nonche' attivita' connesse o strumentali. Sono salve le
    riserve di attivita' previste dalla legge.» -/
def simOtherBusinessAllowed (ancillaryFinancialOrConnected reservedByLaw entitled : Bool) : Bool :=
  ancillaryFinancialOrConnected && (!reservedByLaw || entitled)

/-! ## Autonomous advisers and advice companies (artt. 18-bis, 18-ter) -/

inductive AdviserForm where
  | naturalPerson
  /-- *Societa' per azioni*. -/
  | jointStock
  /-- *Societa' a responsabilita' limitata*. -/
  | limitedLiability
  | otherForm
  deriving DecidableEq, Repr

/-- What the advice is about. [DLGS:1998:58 art. 18-bis] «relativamente a valori mobiliari e a quote di organismi di
    investimento collettivo». Whether shares (not units) of a fund company fall under one of the two is an input. -/
inductive AdviceObject where
  | transferableSecurities
  | fundUnits
  | otherFinancialInstrument
  /-- No financial instrument: then the advice is no investment service in the sense of art. 1, paragraph 5. -/
  | notAnInstrument
  deriving DecidableEq, Repr

structure AdviceStep where
  form : AdviserForm
  /-- Entered in the section of the register for this kind of adviser. -/
  registered : Bool
  /-- Requirements fixed by regulation: professional skill, honour, independence, assets. -/
  requirements : Finding
  service : Service
  about : AdviceObject
  /-- The adviser holds money or securities of the client at some moment of the step. -/
  holdsClientAssets : Bool

/-- Whether an independent adviser may take the step, professionally and towards the public.
    [DLGS:1998:58 art. 18-bis] «per le persone fisiche, in possesso dei requisiti di professionalita', onorabilita',
    indipendenza e patrimoniali stabiliti con regolamento» «ed iscritte in una sezione apposita dell'albo di cui
    all'articolo 31, comma 4, di prestare la consulenza in materia di investimenti, relativamente a valori mobiliari e a
    quote di organismi di investimento collettivo, senza detenere fondi o titoli appartenenti ai clienti»
    [DLGS:1998:58 art. 18-ter] «per le societa' costituite in forma di societa' per azioni o societa' a responsabilita'
    limitata, in possesso dei requisiti patrimoniali e di indipendenza» «di prestare la consulenza in materia di
    investimenti relativamente a valori mobiliari e a quote di organismi d'investimento collettivo, senza detenere fondi
    o titoli appartenenti ai clienti»
    `requirements` covers for a company also those of its officers: [DLGS:1998:58 art. 18-ter] «i requisiti di
    professionalita', onorabilita' e indipendenza che gli esponenti aziendali devono possedere».
    `none`: the requirements are not yet assessed, or the advice is about no financial instrument. -/
def adviceAllowed (s : AdviceStep) : Option Bool :=
  if s.about = .notAnInstrument then none
  else if s.form = .otherForm ∨ s.registered = false ∨ s.service ≠ .advice ∨ s.about = .otherFinancialInstrument ∨
    s.holdsClientAssets = true then some false
  else s.requirements.decide true false

/-- An adviser who lets the client's money or securities pass through his hands breaks the rule whatever his title. -/
theorem holding_client_assets_never_allowed (s : AdviceStep) (h : s.holdsClientAssets = true) :
    adviceAllowed s ≠ some true := by
  unfold adviceAllowed
  split <;> simp [h]

/-- No other investment service is open to them, placement and transmission of orders included. -/
theorem only_advice (s : AdviceStep) (h : s.service ≠ .advice) : adviceAllowed s ≠ some true := by
  unfold adviceAllowed
  split <;> simp [h]

/-- Whether an advice company answers for damage done by an adviser, together with him.
    [DLGS:1998:58 art. 18-ter] «Le societa' di consulenza finanziaria rispondono in solido dei danni arrecati a terzi dai
    consulenti finanziari autonomi di cui esse si avvalgono nell'esercizio dell'attivita', anche se tali danni siano
    conseguenti a responsabilita' accertata in sede penale.»
    A term of the internal rules that keeps the company out in case of a crime does not change this answer. -/
def adviceCompanyAnswers (usesAdviserInItsActivity damageToThirdParty _criminalLiability : Bool) : Bool :=
  usesAdviserInItsActivity && damageToThirdParty

/-! ## What is an off-premises offer (art. 30, paragraphs 1, 2 and 9) -/

/-- Client to whom the offer is made. [DLGS:1998:58 art. 1] «"clienti professionali o investitori professionali": i clienti
    professionali ai sensi dell'articolo 6, commi 2-quater, lettere d-bis) e d-ter), e 2-sexies, nonche' gli enti di cui
    al decreto legislativo 30 giugno 1994, n. 509 e al decreto legislativo 10 febbraio 1996, n. 103» and «i clienti o gli
    investitori che non sono clienti professionali o investitori professionali» -/
inductive Client where
  | retail
  /-- Letter d-bis: private professional clients. -/
  | privateProfessional
  /-- Letter d-ter: private persons treated as professional at their request. -/
  | privateProfessionalOnRequest
  /-- Paragraph 2-sexies. -/
  | publicProfessional
  /-- Bodies of D.Lgs. 509/1994 and D.Lgs. 103/1996. -/
  | pensionBody
  deriving DecidableEq, Repr

/-- Art. 1, letter m-undecies. -/
def Client.isProfessional (c : Client) : Bool := c != .retail

/-- Whether an offer to this client on `day` is taken out of the rules by paragraph 2, letter a, of art. 30.
    [DLGS:1998:58 art. 30] «l'offerta effettuata nei confronti di clienti professionali, come individuati ai sensi
    dell'articolo 6, commi 2-quater, lettera d-bis) e 2-sexies»
    `none` in this wording for the two classes that art. 1 calls professional and the letter does not name. For clients on
    request art. 28 points to an exemption, since it finds them too in letter d-bis: [DLGS:1998:58 art. 28] «clienti
    professionali su richiesta come individuati ai sensi dell'articolo 6, comma 2-quater, lettera d-bis)»; but art. 6 has
    them in letter d-ter.
    Until 28 January 2027 the letter refers to the whole of paragraph 2-quinquies of art. 6, in place of letter d-bis. That
    paragraph is repealed ([DLGS:2026:47 art. 2] «il comma 2-quinquies e' abrogato») and the source no longer prints it, but
    its letter b held the clients on request: in art. 28, paragraph 3, on these clients, the decree replaces the words
    [DLGS:2026:47 art. 2] «2-quinquies, lettera b)». Reading adopted: the reference keeps its former content until then, so
    that both private classes are exempt; the other reading is that it has been empty since the repeal. -/
def Client.exempt (day : Date) : Client → Option Bool
  | .retail => some false
  | .privateProfessional | .publicProfessional => some true
  | .privateProfessionalOnRequest => if newWording day then none else some true
  | .pensionBody => none

/-- FINDING: art. 1 counts four classes of clients as professional; art. 30, in the wording that applies from 29 January 2027,
    names only two of them. For a private person treated as professional at his request, who was covered before, and for the
    pension bodies, its text does not say whether the seven days and the other rules on off-premises offers hold. -/
theorem professional_yet_not_named (day : Date) (h : newWording day = true) (c : Client) :
    (c.isProfessional = true ∧ c.exempt day ≠ some true) ↔ c = .privateProfessionalOnRequest ∨ c = .pensionBody := by
  cases c <;> simp [Client.isProfessional, Client.exempt, h]

/-- Issuer of the shares in an offer of own shares. -/
inductive Issuer where
  | ordinaryCompany
  | sicavOrSicaf
  /-- *Societa' di partenariato*. -/
  | partnershipCompany
  deriving DecidableEq, Repr

structure Offer where
  day : Date
  /-- Promotion and placement towards the public of financial instruments, investment services, structured deposits or
      other financial products. The text joins the two with "and"; whether one of them is enough is left to the finding. -/
  promotionAndPlacement : Finding
  /-- For instruments: at the seat or a branch of the issuer, of the proposer of the investment or of the one charged
      with promotion or placement. For services: of the one who provides, promotes or places the service. -/
  atSeatOrBranch : Bool
  client : Client
  /-- The issuer's own instruments, offered to members of its board of directors or management board, employees or
      non-subordinate collaborators of the issuer, its parent or its subsidiaries, at their seats or branches. -/
  ownInstrumentsToStaffAtSeats : Bool
  /-- Sale or subscription of the issuer's own shares. -/
  ownShares : Bool
  /-- Sale or subscription of its own instruments that allow to acquire or subscribe its shares. -/
  ownInstrumentsForShares : Bool
  issuer : Issuer
  /-- The issuer's shares trade on an Italian or EU regulated market or multilateral facility. -/
  issuerTraded : Bool
  /-- Made by the issuer through its own directors or staff with managerial functions. -/
  byDirectorsOrManagers : Bool
  /-- Amount of the subscription or purchase. -/
  amount : NatCents

/-- The large direct offer. [DLGS:1998:58 art. 30] «le offerte di vendita o di sottoscrizione di azioni di propria
    emissione o di altri strumenti finanziari di propria emissione che permettano di acquisire o sottoscrivere tali
    azioni, purche' emessi da emittenti con azioni negoziate in mercati regolamentati o sistemi multilaterali di
    negoziazione italiani o di paesi dell'Unione europea, a condizione che siano effettuate dall'emittente attraverso i
    propri amministratori o il proprio personale con funzioni direttive per importi di sottoscrizione o acquisto superiori
    o uguali a euro 250.000. La presente lettera non si applica alle azioni emesse da Sicav, da Sicaf e da societa' di
    partenariato»
    The partnership companies were added in 2026 (`newWording`). The last sentence speaks of shares only, not of the other
    instruments. -/
def Offer.largeDirect (o : Offer) : Bool :=
  let sharesExcluded := match o.issuer with
    | .ordinaryCompany => false
    | .sicavOrSicaf => true
    | .partnershipCompany => newWording o.day
  o.issuerTraded && o.byDirectorsOrManagers && decide (euros 250000 ≤ o.amount) &&
    if o.ownShares then !sharesExcluded else o.ownInstrumentsForShares

/-- Whether the step is an off-premises offer; `none` if the text or an open finding does not decide.
    [DLGS:1998:58 art. 30] «la promozione e il collocamento presso il pubblico: a) di strumenti finanziari in luogo diverso
    dalla sede legale o dalle dipendenze dell'emittente, del proponente l'investimento o del soggetto incaricato della
    promozione o del collocamento; b) di servizi e attivita' di investimento in luogo diverso dalla sede legale o dalle
    dipendenze di chi presta, promuove o colloca il servizio o l'attivita'»
    [DLGS:1998:58 art. 30] «l'offerta di propri strumenti finanziari rivolta ai componenti del consiglio di
    amministrazione ovvero del consiglio di gestione, ai dipendenti, nonche' ai collaboratori non subordinati
    dell'emittente, della controllante ovvero delle sue controllate, effettuata presso le rispettive sedi o dipendenze»
    [DLGS:1998:58 art. 30] «Il presente articolo si applica anche ai depositi strutturati e ai prodotti finanziari diversi
    dagli strumenti finanziari.» -/
def Offer.offPremises (o : Offer) : Option Bool :=
  if o.atSeatOrBranch || o.ownInstrumentsToStaffAtSeats || o.largeDirect then some false
  else match o.client.exempt o.day, o.promotionAndPlacement with
    | some true, _ => some false
    | _, .denied => some false
    | some false, .established => some true
    | _, _ => none

/-- A direct offer of a listed company's own shares for exactly 250 000 euros is already outside, one cent less is not. -/
theorem large_direct_threshold (o : Offer) (hs : o.ownShares = true) (ht : o.issuerTraded = true)
    (hb : o.byDirectorsOrManagers = true) (hi : o.issuer = .ordinaryCompany) :
    o.largeDirect = true ↔ euros 250000 ≤ o.amount := by
  simp [Offer.largeDirect, hs, ht, hb, hi]

/-- A step at the counter is never an off-premises offer, whoever the client is. -/
theorem at_the_branch (o : Offer) (h : o.atSeatOrBranch = true) : o.offPremises = some false := by
  simp [Offer.offPremises, h]

/-! ## Who may offer off the premises, and through whom (art. 30, paragraphs 3-5; art. 31, paragraph 1) -/

inductive Offered where
  | instruments
  /-- Units or shares of collective investment undertakings. -/
  | fundUnits
  | ownServices
  | servicesOfOthers
  /-- Structured deposits, and financial products that are no financial instruments (art. 30, paragraph 9). -/
  | structuredDepositsOrFinancialProducts
  /-- Other products, neither instruments nor investment services. -/
  | otherProducts
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 30] «dai gestori autorizzati, dalle societa' di gestione UE, dai GEFIA UE e non UE, limitatamente
    alle quote o azioni di Oicr»
    Until the wording of 2026 applies, any *Sgr*, Sicav or Sicaf, but no other Italian manager: [DLGS:2026:47 art. 2] «dalle
    Sgr, dalle societa' di gestione UE, dalle Sicav, dalle Sicaf» -/
def Firm.mayPlaceFunds (day : Date) : Firm → Bool
  | .authorisedSgr | .authorisedSicavOrSicaf | .italianManagerInTransition _ | .euManagementCompany | .euAifManager
  | .nonEuAifManager => true
  | .registeredSgr | .otherSicavOrSicaf => !newWording day
  | .otherAuthorisedManager => newWording day
  | _ => false

/-- [DLGS:1998:58 art. 30] «Le Sim, le imprese di investimento UE, le imprese di paesi terzi, le banche, gli intermediari
    finanziari iscritti nell'albo previsto dall'articolo 106 del Testo Unico bancario, le Sgr autorizzate, le societa' di
    gestione UE, i GEFIA UE e non UE possono effettuare l'offerta fuori sede dei propri servizi» -/
def Firm.mayOfferOwnServices (day : Date) : Firm → Bool
  | .registeredSgr => !newWording day
  | .italianManagerInTransition sgr => sgr
  | .authorisedSicavOrSicaf | .otherSicavOrSicaf | .otherAuthorisedManager | .anyoneElse => false
  | _ => true

/-- [DLGS:1998:58 art. 30] «Le Sim, le imprese di investimento UE, le imprese di paesi terzi diverse dalle banche possono
    procedere all'offerta fuori sede di prodotti diversi dagli strumenti finanziari e dai servizi e attivita'
    d'investimento, le cui caratteristiche sono stabilite con regolamento dalla CONSOB» -/
def Firm.mayOfferOtherProducts : Firm → Bool
  | .sim | .euInvestmentFirm | .thirdCountryFirm => true
  | _ => false

/-- Whether the firm may make this off-premises offer. `placementAuthorised`: authorised for the services of letters c or
    c-bis. `consobFeatures`: the product has the features fixed by the regulation of the Consob.
    [DLGS:1998:58 art. 30] «L'offerta fuori sede di strumenti finanziari puo' essere effettuata: a) dai soggetti
    autorizzati allo svolgimento dei servizi previsti dall'articolo 1, comma 5, lettere c) e c-bis)»
    [DLGS:1998:58 art. 30] «Ove l'offerta abbia per oggetto servizi e attivita' prestati da altri intermediari, le Sim, le
    imprese di investimento UE, le imprese di paesi terzi e le banche devono essere autorizzate allo svolgimento dei
    servizi previsti dall'articolo 1, comma 5, lettere c) o c-bis)»
    Reading adopted: for instruments too one of the two authorisations is enough; the letter joins them with "and",
    paragraph 4 with "or".
    The own services must be open to the firm: see `openTo`. Services of others offered by any other firm, and other
    products offered by a firm that paragraph 5 does not name: `none`, the article does not speak of them.
    Reading adopted: since paragraph 9 applies the article to structured deposits and to financial products that are
    no instruments too, they follow the rule on instruments, or paragraph 5 for the firms it names; the other reading applies to
    them only paragraph 5. -/
def mayOffer (day : Date) (placementAuthorised : Bool) (consobFeatures : Finding) (f : Firm) : Offered → Option Bool
  | .instruments => some placementAuthorised
  | .fundUnits => some (placementAuthorised || f.mayPlaceFunds day)
  | .ownServices => some (f.mayOfferOwnServices day)
  | .servicesOfOthers =>
    match f with
    | .sim | .euInvestmentFirm | .thirdCountryFirm | .thirdCountryBank | .italianBank | .euBank =>
      some placementAuthorised
    | _ => none
  | .structuredDepositsOrFinancialProducts =>
    if placementAuthorised then some true
    else if f.mayOfferOtherProducts then consobFeatures.decide true false else some false
  | .otherProducts => if f.mayOfferOtherProducts then consobFeatures.decide true false else none

/-- A fund manager without authorisation for placement may carry only fund units to the client's home, no other
    instrument. -/
theorem manager_only_funds (day : Date) (c : Finding) :
    mayOffer day false c .authorisedSgr .fundUnits = some true ∧
    mayOffer day false c .authorisedSgr .instruments = some false := ⟨rfl, rfl⟩

/-- The person who meets the client away from the seat. -/
inductive Contact where
  /-- *Consulente finanziario abilitato all'offerta fuori sede*, entered in the register. -/
  | registeredTiedAdviser
  /-- Tied agent established in the home State of an EU firm or bank that works here without a branch, the notice to the
      Consob having been given. -/
  | homeStateTiedAgent
  /-- Anyone else, an employee who is not in the register included. -/
  | notRegistered
  deriving DecidableEq, Repr

/-- Whether the off-premises offer goes through the right person; `none` for a firm that the paragraph does not name.
    [DLGS:1998:58 art. 31] «Per l'offerta fuori sede le Sim, le banche italiane, le imprese di investimento e le banche UE,
    le imprese di paesi terzi, i gestori autorizzati, le societa' di gestione UE, i GEFIA UE e non UE, gli intermediari
    finanziari iscritti nell'albo previsto dall'articolo 106 del testo unico bancario si avvalgono di consulenti finanziari
    abilitati all'offerta fuori sede, fermo restando quanto previsto dagli articoli 27, comma 2, e 29-bis, comma 2»
    Until the wording of 2026 applies: [DLGS:2026:47 art. 2] «le Sgr, le societa' di gestione UE, le Sicav, le Sicaf»
    An employee is no way around it: [DLGS:1998:58 art. 1] «la persona fisica iscritta nell'apposita sezione dell'albo
    previsto dall'articolo 31, comma 4, del presente decreto che, in qualita' di agente collegato, esercita
    professionalmente l'offerta fuori sede come dipendente, agente o mandatario»
    [DLGS:1998:58 art. 27] «anche avvalendosi di agenti collegati stabiliti nello Stato membro d'origine, i quali non
    possono detenere denaro e/o strumenti finanziari dei clienti»
    [DLGS:1998:58 art. 29-bis] «anche avvalendosi di agenti collegati stabiliti nello Stato membro d'origine» -/
def contactAllowed (day : Date) (f : Firm) (c : Contact) : Option Bool :=
  match f with
  | .anyoneElse => none
  | .registeredSgr | .otherSicavOrSicaf => if newWording day then none else some (c == .registeredTiedAdviser)
  | .otherAuthorisedManager => if newWording day then some (c == .registeredTiedAdviser) else none
  | .euInvestmentFirm | .euBank => some (c == .registeredTiedAdviser || c == .homeStateTiedAgent)
  | _ => some (c == .registeredTiedAdviser)

theorem unregistered_contact_never_allowed (day : Date) (f : Firm) :
    contactAllowed day f .notRegistered ≠ some true := by
  cases f <;> simp [contactAllowed]

/-- Tied advisers established in Italy of firms from abroad count as a branch for the rules of conduct.
    [DLGS:1998:58 art. 31] «sono equiparati, ai fini dell'applicazione delle regole di condotta, a una succursale
    costituita nel territorio della Repubblica» -/
def countsAsBranch (adviserEstablishedInItaly : Bool) : Firm → Bool
  | .euInvestmentFirm | .euBank | .thirdCountryFirm | .thirdCountryBank | .euManagementCompany | .euAifManager
  | .nonEuAifManager => adviserEstablishedInItaly
  | _ => false

/-! ## The seven days (art. 30, paragraphs 6-8) -/

/-- What the forms handed to the investor say about the right to withdraw. -/
inductive Forms where
  | rightStated
  | rightOmitted
  /-- No form was handed over. -/
  | noForms
  deriving DecidableEq, Repr

structure OffPremisesContract where
  /-- See `Offer.offPremises`. -/
  offPremises : Bool
  service : Service
  /-- Day on which the investor signed the contract, or the contractual proposal: [DLGS:1998:58 art. 30] «La medesima
      disciplina si applica alle proposte contrattuali effettuate fuori sede.» -/
  signed : Date
  /-- Public offer for sale or subscription of voting shares, or of instruments that allow to acquire or subscribe them. -/
  publicOfferOfVotingShares : Bool
  /-- These shares or instruments trade on a regulated market of Italy or the EU. -/
  onRegulatedMarket : Bool
  forms : Forms

/-- Services to which the seven days apply.
    [DLGS:1998:58 art. 30] «L'efficacia dei contratti di collocamento di strumenti finanziari o di gestione di portafogli
    individuali conclusi fuori sede e' sospesa per la durata di sette giorni» «Ferma restando l'applicazione della
    disciplina di cui al primo e al secondo periodo ai servizi di investimento di cui all'articolo 1, comma 5, lettere c),
    c-bis) e d), per i contratti sottoscritti a decorrere dal 1° settembre 2013 la medesima disciplina si applica anche ai
    servizi di investimento di cui all'articolo 1, comma 5, lettera a)»
    `placement` stands also for the placement of structured deposits and of financial products that are no instruments:
    [DLGS:1998:58 art. 30] «Il presente articolo si applica anche ai depositi strutturati e ai prodotti finanziari diversi
    dagli strumenti finanziari.» -/
def sevenDaysService (signed : Date) : Service → Bool
  | .firmCommitmentPlacement | .placement | .portfolioManagement => true
  | .ownAccount => decide ((⟨2013, 9, 1⟩ : Date) ≤ signed)
  | _ => false

/-- Whether suspension and withdrawal apply. [DLGS:1998:58 art. 30] «Il comma 6 non si applica alle offerte pubbliche di
    vendita o di sottoscrizione di azioni con diritto di voto o di altri strumenti finanziari che permettano di acquisire
    o sottoscrivere tali azioni, purche' le azioni o gli strumenti finanziari siano negoziati in mercati regolamentati
    italiani o di paesi dell'Unione Europea.» -/
def OffPremisesContract.sevenDays (c : OffPremisesContract) : Bool :=
  c.offPremises && sevenDaysService c.signed c.service && !(c.publicOfferOfVotingShares && c.onRegulatedMarket)

/-- Last of the seven days. [DLGS:1998:58 art. 30] «decorrenti dalla data di sottoscrizione da parte dell'investitore»
    Reading adopted: the day of signature is not counted. The article does not say so; the two rules on counting that the codes
    have both leave the first day out, though neither is written for this term: [RD:1942:262 art. 2963] «Non si computa il
    giorno nel corso del quale cade il momento iniziale del termine» (limitation) and [RD:1940:1443 art. 155] «si escludono il
    giorno o l'ora iniziali» (procedure). If it were counted, the period would end a day earlier: only the answer for the last
    day depends on this, and a contract carried out later is outside the seven days on both readings. Whether a last day that
    is a holiday is moved is open too; here it is not. -/
def lastOfSevenDays (signed : Date) : Date := plainExpiry signed (.days 7)

/-- The contract has no effect on `day`: a step that carries it out then has no effective contract under it. The article
    names no other consequence for such a step. -/
def OffPremisesContract.suspendedOn (c : OffPremisesContract) (day : Date) : Bool :=
  c.sevenDays && decide (day ≤ lastOfSevenDays c.signed)

/-- Whether the investor's withdrawal, communicated on `day`, stands under this article.
    [DLGS:1998:58 art. 30] «Entro detto termine l'investitore puo' comunicare il proprio recesso» -/
def OffPremisesContract.withdrawalStands (c : OffPremisesContract) (day : Date) : Bool :=
  c.sevenDays && decide (c.signed ≤ day) && decide (day ≤ lastOfSevenDays c.signed)

/-- From the signature on, the investor may leave exactly as long as the contract has no effect. -/
theorem withdrawal_iff_suspended (c : OffPremisesContract) (day : Date) (h : c.signed ≤ day) :
    c.withdrawalStands day = c.suspendedOn day := by
  simp [OffPremisesContract.withdrawalStands, OffPremisesContract.suspendedOn, h]

/-- Whether the procedure treats a withdrawal rightly; `none` where the article gives no right to withdraw.
    [DLGS:1998:58 art. 30] «puo' comunicare il proprio recesso senza spese ne' corrispettivo al consulente finanziario
    abilitato all'offerta fuori sede o al soggetto abilitato»
    Any charge is wrong. A procedure that takes no notice of a withdrawal told to the adviser is `none`: the words "to the
    adviser or to the firm" can name those to whom it is communicated, or those who get no payment. -/
def withdrawalHandled (c : OffPremisesContract) (day : Date) (charge : NatCents)
    (acceptedAlsoFromAdviser : Bool) : Option Bool :=
  if c.withdrawalStands day then
    if charge ≠ 0 then some false else if acceptedAlsoFromAdviser then some true else none
  else none

/-- One cent of cost makes the step unlawful. -/
theorem any_charge_is_a_breach (c : OffPremisesContract) (day : Date) (charge : NatCents) (b : Bool)
    (hw : c.withdrawalStands day = true) (h : 0 < charge) : withdrawalHandled c day charge b = some false := by
  simp [withdrawalHandled, hw, Nat.ne_of_gt h]

/-- Whether the forms keep to the article. [DLGS:1998:58 art. 30] «tale facolta' e' indicata nei moduli o formulria
    consegnati all'investitore». `none`: no form was handed over, or the seven days do not apply. -/
def OffPremisesContract.formsComply (c : OffPremisesContract) : Option Bool :=
  if c.sevenDays then
    match c.forms with
    | .rightStated => some true
    | .rightOmitted => some false
    | .noForms => none
  else none

/-- Nullity for this reason. [DLGS:1998:58 art. 30] «L'omessa indicazione della facolta' di recesso nei moduli o formulari
    comporta la nullita' dei relativi contratti, che puo' essere fatta valere solo dal cliente.»
    `none`: there were no forms, and the text speaks only of an omission in them. -/
def OffPremisesContract.void (c : OffPremisesContract) : Option Bool :=
  if c.sevenDays then
    match c.forms with
    | .rightStated => some false
    | .rightOmitted => some true
    | .noForms => none
  else some false

/-- The firm cannot invoke this nullity against its client. -/
def mayInvokeNullity (byClient : Bool) (c : OffPremisesContract) : Option Bool :=
  if byClient then c.void else some false

/-- The silence of the forms does no harm where no right to withdraw exists: the public offer of listed voting shares. -/
theorem listed_public_offer_not_void (c : OffPremisesContract) (h : c.publicOfferOfVotingShares = true)
    (m : c.onRegulatedMarket = true) : c.void = some false ∧ ∀ day, c.suspendedOn day = false := by
  simp [OffPremisesContract.void, OffPremisesContract.suspendedOn, OffPremisesContract.sevenDays, h, m]

/-- A contract signed at the client's home on Friday 4 December 2026: the seven days end on the 11th; a purchase carried
    out on the 9th has no effective contract under it, one on the 12th has. -/
theorem seven_days_example :
    let c : OffPremisesContract := ⟨true, .placement, ⟨2026, 12, 4⟩, false, false, .rightStated⟩
    lastOfSevenDays c.signed = ⟨2026, 12, 11⟩ ∧ c.suspendedOn ⟨2026, 12, 9⟩ = true ∧
      c.suspendedOn ⟨2026, 12, 12⟩ = false := by decide

/-! ## Advice contracts of autonomous advisers away from their seat (art. 30-bis) -/

/-- Whether the way of promoting or giving advice is allowed. `company`: an advice company, else an adviser alone.
    [DLGS:1998:58 art. 30-bis] «I consulenti finanziari autonomi, iscritti nell'albo di cui all'articolo 31, comma 4,
    possono promuovere e prestare il servizio di consulenza in materia di investimenti anche in luogo diverso dal domicilio
    eletto. Le societa' di consulenza finanziaria, iscritte nell'albo di cui all'articolo 31, comma 4, possono promuovere
    e prestare il servizio di consulenza in materia di investimenti anche in luogo diverso dalla sede legale mediante
    consulenti finanziari autonomi.» -/
def adviceAwayAllowed (company registered throughAutonomousAdviser : Bool) : Bool :=
  registered && (!company || throughAutonomousAdviser)

structure AdviceContract where
  /-- Concluded away from the elected domicile of the adviser or the legal seat of the company. -/
  away : Bool
  retail : Bool
  signed : Date
  forms : Forms

/-- Whether the contract has no effect on `day` and the client may withdraw (from the signature on).
    [DLGS:1998:58 art. 30-bis] «L'efficacia del contratto di consulenza concluso in luogo diverso dal domicilio eletto o
    dalla sede legale e' sospesa per la durata di sette giorni decorrenti dalla data di sottoscrizione da parte del
    cliente al dettaglio. Entro detto termine il cliente puo' comunicare il proprio recesso senza spese, ne'
    corrispettivo»
    `none` for another client: the term starts only from the signature of a retail client, and the article does not say
    whether the first words reach further. -/
def AdviceContract.suspendedOn (c : AdviceContract) (day : Date) : Option Bool :=
  if c.away = false then some false
  else if c.retail then some (decide (day ≤ lastOfSevenDays c.signed)) else none

/-- Whether a charge on withdrawal is right. -/
def AdviceContract.withdrawalHandled (c : AdviceContract) (day : Date) (charge : NatCents) : Option Bool :=
  if c.signed ≤ day ∧ c.suspendedOn day = some true then some (charge == 0) else none

/-- Nullity, for the retail client only. [DLGS:1998:58 art. 30-bis] «tale facolta' e' indicata nei moduli o formulari
    consegnati al cliente al dettaglio» «L'omessa indicazione della facolta' di recesso nei moduli o formulari comporta la
    nullita' dei relativi contratti, che puo' essere fatta valere solo dal cliente dal dettaglio.» -/
def AdviceContract.void (c : AdviceContract) : Option Bool :=
  if c.away = false then some false
  else if c.retail then
    match c.forms with
    | .rightStated => some false
    | .rightOmitted => some true
    | .noForms => none
  else none

/-- Only the retail client can invoke this nullity, not the adviser or the company. -/
def AdviceContract.mayInvokeNullity (byRetailClient : Bool) (c : AdviceContract) : Option Bool :=
  if byRetailClient then c.void else some false

/-- FINDING: a contract for investment advice signed at a retail client's home has no effect for seven days when an
    autonomous adviser or an advice company concludes it, while art. 30 does not suspend the same contract with a bank or a
    *Sim*: paragraph 6 there names the services of letters a, c, c-bis and d, and advice is letter f. -/
theorem advice_at_home_depends_on_the_adviser (signed day : Date) (forms : Forms) (p m : Bool)
    (h : day ≤ lastOfSevenDays signed) :
    (AdviceContract.mk true true signed forms).suspendedOn day = some true ∧
    (OffPremisesContract.mk true .advice signed p m forms).suspendedOn day = false := by
  simp [AdviceContract.suspendedOn, OffPremisesContract.suspendedOn, OffPremisesContract.sevenDays, sevenDaysService, h]

/-! ## Tied advisers and their firm (art. 31, paragraphs 2-3-bis) -/

/-- What a tied adviser does. -/
inductive Activity where
  /-- Promotes or places investment or ancillary services. -/
  | placesServices
  /-- Receives and transmits orders or instructions on investment services or financial products. -/
  | transmitsOrders
  | placesFinancialProducts
  /-- Advises on these products or services. -/
  | advises
  /-- Promotes or places contracts for loans or payment services. -/
  | placesLoansOrPaymentServices
  | anythingElse
  deriving DecidableEq, Repr

/-- Whether the activity is allowed. `principals`: number of firms for which he works as a tied adviser; `forPrincipal`:
    done for the firm in whose interest he works.
    [DLGS:1998:58 art. 31] «L'attivita' di consulente finanziario abilitato all'offerta fuori sede e' svolta esclusivamente
    nell'interesse di un solo soggetto.» «promuove e colloca i servizi d'investimento e/o i servizi accessori presso
    clienti o potenziali clienti, riceve e trasmette le istruzioni o gli ordini dei clienti riguardanti servizi
    d'investimento o prodotti finanziari, promuove e colloca prodotti finanziari, presta consulenza in materia di
    investimenti ai clienti o potenziali clienti rispetto a detti prodotti o servizi finanziari»
    [DLGS:1998:58 art. 31] «puo' promuovere e collocare contratti relativi alla concessione di finanziamenti o alla
    prestazione di servizi di pagamento per conto del soggetto nell'interesse del quale esercita l'attivita' di offerta
    fuori sede»
    `anythingElse` is `none`: the paragraph does not forbid other business, and paragraph 3-bis supposes it. -/
def tiedActivityAllowed (principals : Nat) (forPrincipal : Bool) : Activity → Option Bool
  | .anythingElse => if 1 < principals then some false else none
  | _ => some (decide (principals = 1) && forPrincipal)

theorem two_principals_never (n : Nat) (b : Bool) (a : Activity) (h : 1 < n) :
    tiedActivityAllowed n b a = some false := by
  have h' : ¬ n = 1 := by omega
  cases a <;> simp [tiedActivityAllowed, h, h']

/-- Whether a step in which client's money or instruments reach the tied adviser is lawful. `holds`: whether he thereby
    holds them; the article does not define it (a cheque made out to the firm, for one), so it is an input.
    [DLGS:1998:58 art. 31] «non possono detenere denaro e/o strumenti finanziari dei clienti o potenziali clienti del
    soggetto per cui operano»
    No amount and no short time is excepted. -/
def tiedAdviserCustodyAllowed (holds : Finding) : Option Bool := holds.decide false true

/-- Whether the firm answers for damage done to third parties by its tied adviser, jointly with him.
    [DLGS:1998:58 art. 31] «Il soggetto che conferisce l'incarico e' responsabile in solido dei danni arrecati a terzi dal
    consulente finanziario abilitato all'offerta fuori sede, anche se tali danni siano conseguenti a responsabilita'
    accertata in sede penale.»
    How closely the damage must be linked with the task is not said. -/
def firmAnswers (conferredTheTask damageToThirdParty _criminalLiability : Bool) : Bool :=
  conferredTheTask && damageToThirdParty

/-- Duties of a firm that uses tied advisers. -/
inductive FirmDuty where
  /-- [DLGS:1998:58 art. 31] «garantiscono che i consulenti finanziari abilitati all'offerta fuori sede comunichino
      immediatamente a qualsiasi cliente o potenziale cliente in che veste operano e quale soggetto rappresentano» -/
  | capacityAndFirmDisclosedAtOnce
  /-- [DLGS:1998:58 art. 31] «adottano tutti i necessari controlli sulle attivita' esercitate dai consulenti finanziari
      abilitati all'offerta fuori sede in modo che essi stessi continuino a rispettare le disposizioni del presente
      decreto» -/
  | necessaryControls
  /-- [DLGS:1998:58 art. 31] «verificano che i medesimi possiedano le conoscenze e la competenza adeguate per essere in
      grado di prestare i servizi d'investimento o i servizi accessori e di comunicare accuratamente tutte le informazioni
      riguardanti i servizi proposti al cliente o potenziale cliente» -/
  | knowledgeVerified
  /-- [DLGS:1998:58 art. 31] «adottano misure adeguate per evitare qualsiasi eventuale impatto negativo delle attivita' di
      questi ultimi che non rientrano nell'ambito di applicazione della direttiva 2014/65/UE sulle attivita' esercitate
      dagli stessi per loro conto» -/
  | otherBusinessContained
  deriving DecidableEq, Repr

def firmDuties : List FirmDuty :=
  [.capacityAndFirmDisclosedAtOnce, .necessaryControls, .knowledgeVerified, .otherBusinessContained]

/-- Duties that the procedure leaves out. Whether controls and measures are sufficient is assessed outside. -/
def missingDuties (provides : FirmDuty → Bool) : List FirmDuty := firmDuties.filter (fun d => !provides d)

/-- The procedure complies only if it provides for all four. -/
theorem no_missing_duty_iff (provides : FirmDuty → Bool) :
    missingDuties provides = [] ↔ ∀ d, provides d = true := by
  constructor
  · intro h d
    have := List.filter_eq_nil_iff.mp h d (by cases d <;> decide)
    simpa using this
  · intro h
    exact List.filter_eq_nil_iff.mpr (by simp [h])

/-! ## Distance techniques (art. 32) -/

/-- [DLGS:1998:58 art. 32] «Per tecniche di comunicazione a distanza si intendono le tecniche di contatto con la clientela,
    diverse dalla pubblicita', che non comportano la presenza fisica e simultanea del cliente e del soggetto offerente o di
    un suo incaricato.» So a video call is one: the presence is simultaneous, not physical. -/
def distanceTechnique (advertising physicalPresence simultaneousPresence : Bool) : Bool :=
  !advertising && !(physicalPresence && simultaneousPresence)

/-! ## What a breach costs (artt. 166, 190, 196) -/

/-- What someone who is not enabled under the act does. -/
structure Unlicensed where
  servicesOrFundManagement : Bool
  /-- Offers units or shares of collective investment undertakings in Italy. -/
  offersFundUnits : Bool
  /-- Offers financial products, instruments or investment services off the premises, or promotes or places them by
      distance techniques. -/
  offPremisesOrDistance : Bool
  /-- Runs a publication arrangement or reporting mechanism that falls under the derogation of the Regulation. -/
  runsReportingService : Bool

/-- Crime of unlicensed business. [DLGS:1998:58 art. 166] «chiunque, senza esservi abilitato ai sensi del presente decreto:
    a) svolge servizi o attivita' di investimento o di gestione collettiva del risparmio; b) offre in Italia quote o azioni
    di OICR; c) offre fuori sede, ovvero promuove o colloca mediante tecniche di comunicazione a distanza, prodotti
    finanziari o strumenti finanziari o servizi o attivita' di investimento» «gestisce un APA o un ARM» -/
def unlicensedCrime (enabled : Bool) (u : Unlicensed) : Bool :=
  !enabled && (u.servicesOrFundManagement || u.offersFundUnits || u.offPremisesOrDistance || u.runsReportingService)

/-- [DLGS:1998:58 art. 166] «Con la stessa pena e' punito chiunque esercita l'attivita' di consulente finanziario abilitato
    all'offerta fuori sede senza essere iscritto nell'albo indicato dall'articolo 31.» -/
def unregisteredTiedAdviserCrime (actsAsTiedAdviser registered : Bool) : Bool := actsAsTiedAdviser && !registered

/-- Penalty for both, before any rule of the general part. [DLGS:1998:58 art. 166] «con la reclusione da uno a otto anni e
    con la multa da euro quattromila a euro diecimila»
    [L:2005:262 art. 39] «Le pene previste» «dal testo unico di cui al decreto legislativo 24 febbraio 1998, n. 58» «sono
    raddoppiate». Reading adopted: this raised the penalties of 2005 and not this one, which a later decree wrote anew:
    [DLGS:2017:129 art. 5] «l'alinea del comma 1 e' sostituito dal seguente». The other reading doubles it too. -/
structure Penalty where
  minYears : Nat := 1
  maxYears : Nat := 8
  minFine : NatCents := euros 4000
  maxFine : NatCents := euros 10000
  deriving DecidableEq, Repr

def unlicensedPenalty (crime : Bool) : Option Penalty := if crime then some {} else none

/-- Paragraphs of artt. 30 and 31 whose breach by a firm is fined under art. 190. -/
inductive Rule where
  | art30 (paragraph : Nat)
  | art31par1 | art31par2 | art31par2bis | art31par3 | art31par3bis
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 190] «per la mancata osservanza degli articoli 6» «30, comma 5; 31, commi 1, 2, 2-bis, 3-bis, 5, 6 e
    7; 32, comma 2» -/
def Rule.finedForFirm : Rule → Bool
  | .art30 n => n == 5
  | .art31par3 => false
  | _ => true

/-- Least and greatest fine for the firm, if art. 190 names the rule; `turnover` if it can be determined. Before the
    increase for a gain above the maximum.
    [DLGS:1998:58 art. 190] «Salvo che il fatto costituisca reato ai sensi dell'articolo 166» «da euro trentamila fino a
    euro cinque milioni, ovvero fino al dieci per cento del fatturato, quando tale importo e' superiore a euro cinque
    milioni e il fatturato e' determinabile» -/
def firmFine (r : Rule) (crime166 : Bool) (turnover : Option NatCents) : Option (NatCents × NatCents) :=
  if r.finedForFirm && !crime166 then
    some (euros 30000, max (euros 5000000) (applyBpsFloor (turnover.getD 0) 1000))
  else none

/-- The list of art. 190(1) does not name paragraph 6 of art. 30: forms that are silent on the right to withdraw make the
    contract void at the client's instance, but that paragraph is no ground for this fine. Whether the same step breaks another
    article of the list, such as art. 21, is not examined, and an adviser in the register answers under art. 196. -/
theorem silent_forms_void_not_fined (c : OffPremisesContract) (h : c.sevenDays = true) (f : c.forms = .rightOmitted)
    (t : Option NatCents) : c.void = some true ∧ firmFine (.art30 6) false t = none := by
  simp [OffPremisesContract.void, h, f, firmFine, Rule.finedForFirm]

/-- Sanctions on those entered in the register, of all three sections. -/
inductive RegisterSanction where
  | writtenWarning
  | fine (amount : NatCents)
  | suspension (months : Nat)
  | strikingOff
  deriving DecidableEq, Repr

/-- Least and greatest fine. The article still has lire: [DLGS:1998:58 art. 196] «sanzione amministrativa pecuniaria da lire un
    milione a lire cinquanta milioni». They are converted by `CorporateLiability.toEuros`, which drops the decimals:
    [DLGS:1998:213 art. 51] «ogni sanzione penale o amministrativa espressa in lire nelle vigenti disposizioni normative e'
    tradotta in Euro secondo il tasso di conversione irrevocabilmente fissato ai sensi del Trattato»
    The amounts are not raised to the fivefold: [DLGS:2015:72 art. 6] «Alle sanzioni amministrative previste dal decreto
    legislativo 24 febbraio 1998, n. 58, non si applica l'articolo 39, comma 3, della legge 28 dicembre 2005, n. 262.» -/
def registerFineLimits : NatCents × NatCents :=
  (euros (CorporateLiability.toEuros 1000000), euros (CorporateLiability.toEuros 50000000))

theorem register_fine_in_euros : registerFineLimits = (euros 516, euros 25822) := by decide

/-- Whether one sanction keeps to the article; which one is chosen follows gravity and recidivism and is not computed.
    [DLGS:1998:58 art. 196] «I soggetti iscritti all'albo di cui all'articolo 31, comma 4 che violano le norme del presente
    decreto o le disposizioni generali o particolari emanate in forza di esso, sono puniti, in base alla gravita' della
    violazione e tenuto conto dell'eventuale recidiva, con una delle seguenti sanzioni» «c) sospensione da uno a quattro mesi
    dall'albo; d) radiazione dall'albo» -/
def RegisterSanction.withinBounds : RegisterSanction → Bool
  | .writtenWarning | .strikingOff => true
  | .fine a => decide (registerFineLimits.1 ≤ a ∧ a ≤ registerFineLimits.2)
  | .suspension m => decide (1 ≤ m ∧ m ≤ 4)

/-- Last day for the charges, from the day the breach was ascertained. [DLGS:1998:58 art. 196] «da effettuarsi entro
    centottanta giorni dall'accertamento ovvero entro trecentossessanta giorni se l'interessato risiede o ha la sede
    all'estero» -/
def chargesLastDay (ascertained : Date) (abroad : Bool) : Date :=
  plainExpiry ascertained (.days (if abroad then 360 else 180))

/-- Last day to answer the charges and to ask to be heard. [DLGS:1998:58 art. 196] «valutate le deduzioni da essi
    presentate nei successivi trenta giorni. Nello stesso termine gli interessati possono altresi' chiedere di essere
    sentiti personalmente.» -/
def defenceLastDay (charged : Date) : Date := plainExpiry charged (.days 30)

/-- What the firm owes of the adviser's fine, and must then recover from him: an internal rule by which the firm keeps the
    cost is not in line with it. [DLGS:1998:58 art. 196] «Le societa' che si avvalgano dei responsabili delle violazioni
    rispondono, in solido con essi, del pagamento delle sanzioni pecuniarie e sono tenute ad esercitare il regresso verso i
    responsabili.» -/
def firmOwesForAdviser : RegisterSanction → NatCents
  | .fine a => a
  | _ => 0

def recourseRuleComplies (firmPaid recoversFromAdviser : Bool) : Bool := !firmPaid || recoversFromAdviser

/-- Someone who works as a tied adviser commits a crime if he is not in the register; art. 196 is for those who are. -/
theorem register_divides_crime_and_sanction (registered : Bool) :
    unregisteredTiedAdviserCrime true registered = !registered := rfl

end ItalianLaw.Business.FinancialAdvisers
