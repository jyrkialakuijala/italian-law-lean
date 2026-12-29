import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Clients' data owed by banks and financial operators to the tax authorities

Transfers from and to foreign countries that banks report of their own accord; requests for clients' data: who may authorize them, to whom
and how they are sent, how long the answer may take, when the client is told; access to the premises; fines and crime. And the client's own
declaration of what he holds abroad.

Two periods. Until 31 December 2026: D.L. 28 June 1990, n. 167, artt. 1, 2, 4 and 6, D.P.R. 600/1973, artt. 32 and 33, D.P.R. 633/1972, artt. 51
and 52, D.Lgs. 471/1997, art. 10, and D.L. 201/2011, art. 11(1). From 1 January 2027: D.Lgs. 5 August 2026, n. 141 (artt. 18, 58, 59, 159, 160, 161)
and D.Lgs. 5 November 2024, n. 173 (artt. 35, 67, 100); see Tax/Codes.lean for the days between. The old articles expire on 31 December 2026,
so the new ones are quoted. Every old paragraph was compared word by word, by script, with the one that takes its place. Besides numbers of acts and
articles the differences that bear on a step are these, and each definition takes the day and answers by the text of that day:
who authorizes a request (`authorized`) or one on foreign operations (`foreignAuthorized`), who extends the time (`mayExtend`), and which transfers are
reported (`transferReported`). Two more change no answer here. Art. 32, no. 8-bis, speaks of *ogni altro soggetto*, the new letter f of *qualsiasi
soggetto* (`Request.follows`). Art. 51 has requests sent by registered letter and does not name the day from which the time runs, but for requests to
banks it has the same sentence on telematic means only. Definitions without a day have the same words in both periods.

    COVERS DL:1990:167 1-7
    COVERS DLGS:2026:141 18, 58-60, 159, 160
    COVERS DLGS:2024:173 35, 67
    LEFT OUT DL:1990:167 3, 3-bis, 3-ter, 5-bis, 5-ter: repealed; cash carried across the border is not modelled
    LEFT OUT DL:1990:167 5-quater, 5-quinquies, 5-sexies, 5-septies, 5-octies: voluntary disclosure by taxpayers, with terms that have run out
    LEFT OUT DL:1990:167 7: audits of individuals by the administration, and the fine for breach of the director's decisions, by reference to D.P.R. 605/1973
    LEFT OUT DLGS:2026:141 15: financial operators also send the movements and amounts of every relation periodically, as D.L. 201/2011, art. 11(2) says until 2026; not modelled
    LEFT OUT DLGS:2026:141 159: powers towards taxpayers, public bodies, notaries and condominiums, and evidence that a taxpayer held back
    LEFT OUT DLGS:2026:141 161: only the access to premises of financial operators is used
    LEFT OUT DLGS:2026:141 7: only the data that financial operators record and send of every client are used
    LEFT OUT DLGS:2024:173 35: fines for data on electronic payments (paragraph 3) and which office imposes the fine (paragraph 5)
    LEFT OUT DLGS:2024:173 100: only false answers to requests are used, not voluntary disclosure

How the authorities transmit and in which format is set by decisions of the director of the *Agenzia delle entrate*, not modelled.
-/

namespace ItalianLaw.Tax.FinancialReporting

open ItalianLaw.Core

/-- First day of the new text. [DLGS:2026:141 art. 368] «Le disposizioni del presente testo unico si applicano a decorrere dal 1° gennaio 2027.»
    [DLGS:2024:173 art. 102] «Le disposizioni del presente testo unico si applicano a decorrere dal 1° gennaio 2027.» -/
def newTextFrom : Date := ⟨2027, 1, 1⟩

/-! ## Transfers from and to foreign countries -/

/-- For whose account or in whose favour the transfer is made. Either is enough: a payment by a company to an individual is made in favour of an
    individual. Enter `company` only if both sides are such. -/
inductive Client where
  | individual
  | nonCommercialEntity
  /-- *Societa' semplici* and associations put on a par with them. -/
  | simplePartnership
  /-- Any other company or commercial body. -/
  | company
  deriving DecidableEq, Repr

structure Transfer where
  /-- A bank or another intermediary of art. 3(2) of D.Lgs. 231/2007, a trust company of art. 3(3)(a) or a currency exchange of (d). Not an
      agent in financial activity or a credit broker, who are in letters b and c. -/
  byBoundOperator : Bool
  /-- Of means of payment, from or to a foreign country, by a movement of accounts or otherwise. -/
  crossBorder : Bool
  inCryptoAssets : Bool
  amount : NatCents
  client : Client
  deriving DecidableEq, Repr

/-- What the director of the Agency has decided under art. 7, which stays in force.
    [DL:1990:167 art. 7] «Con gli stessi provvedimenti tali obblighi ed adempimenti possono essere limitati per specifiche categorie o causali e
    possono esserne variati gli importi.» -/
structure Decision where
  /-- The kind of operation, or its reason, has been taken out. The article on transfers says so itself in both periods: [DLGS:2026:141 art. 18] «Con il
      medesimo provvedimento, la trasmissione puo' essere limitata per specifiche categorie di operazioni o causali.» -/
  excluded : Bool
  /-- Another amount in place of that of the law. -/
  otherAmount : Option NatCents
  deriving DecidableEq, Repr

/-- Whether the operator has to send the data of a transfer to the Agency of its own accord, without a request.
    [DLGS:2026:141 art. 18] «che intervengono, anche attraverso movimentazione di conti, nei trasferimenti da o verso l'estero di mezzi di
    pagamento», «sono tenuti a trasmettere all'Agenzia delle entrate i dati di cui all'articolo 31, comma 2, del menzionato decreto relativi
    alle predette operazioni, effettuate in cripto-attivita'», «di importo pari o superiore a 5.000 euro, limitatamente alle operazioni
    eseguite per conto o a favore di persone fisiche, enti non commerciali e di societa' semplici e associazioni equiparate»
    Until 31 December 2026 the same sentence says that the operations are made *also* in crypto-assets (*anche in cripto-attivita'*): every
    transfer counts. From 2027 that word is missing. `none`: a transfer in ordinary money from then on. By the letter only operations in
    crypto-assets are left; against it stands that the sentence still begins with all means of payment and that its heading names the
    old article as its source. The article does not say that linked transfers are added up.
    `none` too, from 2027 on, where only an amount changed by the director decides: art. 7 speaks of the duties of the old decree, and the new code
    has a rule on kinds and reasons but none on amounts.
    `day`: of the operation. Which text holds for data sent in 2027 on operations of 2026 the code does not say. -/
def transferReported (day : Date) (d : Decision) (t : Transfer) : Option Bool :=
  let byDecision := decide (d.otherAmount.getD (euros 5000) ≤ t.amount)
  let byLaw := decide (euros 5000 ≤ t.amount)
  if !t.byBoundOperator || !t.crossBorder || t.client == .company || d.excluded then some false
  else if day < newTextFrom then some byDecision
  else if !byDecision && !byLaw then some false
  else if byDecision && byLaw && t.inCryptoAssets then some true
  else none

/-- Exactly 5 000 euros are reported, one cent less is not; the text sets no other amount for crypto-assets. -/
theorem five_thousand (c : Bool) :
    transferReported ⟨2026, 12, 31⟩ ⟨false, none⟩ ⟨true, true, c, euros 5000, .individual⟩ = some true ∧
    transferReported ⟨2026, 12, 31⟩ ⟨false, none⟩ ⟨true, true, c, euros 5000 - 1, .individual⟩ = some false := by
  cases c <;> decide

/-- FINDING: one word was lost when the rule passed into the new code. From 1 January 2027 it is open for a transfer in ordinary money of an
    individual, however large, whether the bank must report it; the day before it had to. -/
theorem lost_word (amount : NatCents) (h : euros 5000 ≤ amount) :
    transferReported ⟨2026, 12, 31⟩ ⟨false, none⟩ ⟨true, true, false, amount, .individual⟩ = some true ∧
    transferReported ⟨2027, 1, 1⟩ ⟨false, none⟩ ⟨true, true, false, amount, .individual⟩ = none := by
  constructor
  · simp [transferReported, h, show ((⟨2026, 12, 31⟩ : Date) < newTextFrom) from by decide]
  · simp [transferReported, h, show ¬ ((⟨2027, 1, 1⟩ : Date) < newTextFrom) from by decide]

/-- Least and greatest fine for a transfer that was not reported.
    [DLGS:2024:173 art. 67] «si applica la sanzione amministrativa pecuniaria dal 10 al 25 per cento dell'importo dell'operazione non segnalata»
    The printed paragraph still refers to art. 1 of the old decree; the note to it says that D.Lgs. 141/2026 replaced the reference by one to
    art. 18 of the new code. -/
def missingTransferFine (amount : NatCents) : NatCents × NatCents := (applyBpsFloor amount 1000, applyBpsFloor amount 2500)

/-! ## Requests to a bank -/

/-- What a request is based on, by the letters of art. 159(2). -/
inductive Basis where
  /-- Letter g: data on persons, singly or by category, from public bodies, insurers and those who collect and pay for others. -/
  | generalData
  /-- Letter l: relations and operations of clients, services, guarantees, and for whom operations were made. -/
  | clientRelations
  /-- Letter f: documents relevant for tax on given relations with the taxpayer. -/
  | singleDocuments
  deriving DecidableEq, Repr

/-- The number that had the place of the letter until 31 December 2026, in D.P.R. 600/1973, art. 32, and in D.P.R. 633/1972, art. 51. -/
def letterBefore2027 : Basis → String × String
  | .generalData => ("5", "5")
  | .clientRelations => ("7", "7")
  | .singleDocuments => ("8-bis", "4")

inductive Requester where
  | taxAgency
  | financePolice  -- *Guardia di finanza*
  deriving DecidableEq, Repr

inductive Authorizer where
  /-- The central director for assessment of the Agency. -/
  | centralDirector
  /-- Another central office of the Agency that is the competent one. -/
  | competentCentralOffice
  | regionalDirector
  | regionalCommander  -- of the *Guardia di finanza*
  /-- The head of the office that proceeds, or a judge, or nobody. -/
  | otherOrNone
  deriving DecidableEq, Repr

/-- Whether the authorization comes from the right person, before the request.
    [DLGS:2026:141 art. 159] «richiedere, previa autorizzazione del competente ufficio centrale dell'Agenzia delle entrate o del direttore
    regionale della stessa, ovvero, per il Corpo della Guardia di finanza, del comandante regionale, alle banche, alla societa' Poste italiane
    Spa, per le attivita' finanziarie e creditizie, alle societa' ed enti di assicurazione per le attivita' finanziarie, agli intermediari
    finanziari, alle imprese di investimento, agli organismi di investimento collettivo del risparmio, alle societa' di gestione del
    risparmio e alle societa' fiduciarie, dati, notizie e documenti relativi a qualsiasi rapporto intrattenuto od operazione effettuata»
    Until 31 December 2026 the old articles name the central director for assessment (*direttore centrale dell'accertamento*) where the new
    one has the competent central office. `none`: that director from 2027, who counts only if his is the competent office. -/
def authorized (day : Date) : Requester → Authorizer → Option Bool
  | .taxAgency, .regionalDirector | .financePolice, .regionalCommander => some true
  | .taxAgency, .centralDirector => if day < newTextFrom then some true else none
  | .taxAgency, .competentCentralOffice => some (!decide (day < newTextFrom))
  | _, _ => some false

/-- The signature of the central director for assessment is good on the last day of 2026 and no longer by itself the day after; that of another central
    office that is the competent one, the other way round. -/
theorem signer_changes :
    authorized ⟨2026, 12, 31⟩ .taxAgency .centralDirector = some true ∧ authorized ⟨2027, 1, 1⟩ .taxAgency .centralDirector = none ∧
    authorized ⟨2026, 12, 31⟩ .taxAgency .competentCentralOffice = some false ∧
    authorized ⟨2027, 1, 1⟩ .taxAgency .competentCentralOffice = some true := by decide

/-- A request signed only by the office that proceeds is not authorized, in either period. -/
theorem office_alone_is_not_enough (day : Date) (r : Requester) : authorized day r .otherOrNone = some false := by cases r <;> rfl

structure Request where
  basis : Basis
  requester : Requester
  authorizer : Authorizer
  /-- The authorization was given before the request. -/
  authorizedBefore : Bool
  /-- Sent by telematic means. -/
  telematic : Bool
  /-- Addressed to the head of the central unit, or to the head of the seat or office to which it is sent. -/
  toHeadOfUnit : Bool
  /-- Days given for the answer, from the notification. -/
  days : Nat
  deriving DecidableEq, Repr

/-- Whether a request to a bank or another financial operator for data of its clients follows the article; `none`: not decided. `day`: of the request.
    General requests do not reach them: [DLGS:2026:141 art. 159] «Questa disposizione non si applica», «salvo il disposto della lettera l), alle
    banche, alla societa' Poste italiane Spa, per le attivita' finanziarie e creditizie, alle societa' ed enti di assicurazione per le attivita'
    finanziarie, agli intermediari finanziari, alle imprese di investimento, agli organismi di investimento collettivo del risparmio, alle
    societa' di gestione del risparmio e alle societa' fiduciarie».
    [DLGS:2026:141 art. 159] «La richiesta deve essere indirizzata al responsabile della struttura accentrata, ovvero al responsabile della sede o
    dell'ufficio destinatario», «ovvero per il caso di cui al comma 2, lettera l) a trenta giorni», «Le richieste di cui al comma 2, lettera
    l), nonche' le relative risposte, anche se negative, sono effettuate esclusivamente in via telematica.»
    `none` for letter f: it speaks of any subject and of documents on given relations with the taxpayer, [DLGS:2026:141 art. 159] «invitare
    qualsiasi soggetto ad esibire o trasmettere, anche in copia fotostatica, atti, fatture e documenti fiscalmente rilevanti», without an
    authorization; whether a bank can be asked in this way for what letter l covers it does not say. Until 31 December 2026 art. 32 has here *every
    other* subject, after the numbers on banks: that points against such a request, but art. 51 has *any* subject even then.
    That an irregular request leaves the bank free not to answer, or the data without use, is not said either. -/
def Request.follows (day : Date) (r : Request) : Option Bool :=
  match r.basis with
  | .generalData => some false
  | .singleDocuments => none
  | .clientRelations =>
      if r.authorizedBefore && r.telematic && r.toHeadOfUnit && decide (30 ≤ r.days) then authorized day r.requester r.authorizer
      else some false

/-- Fewer than thirty days, paper, or no prior authorization: each alone makes the request irregular. -/
theorem request_defects (day : Date) (r : Request) (hb : r.basis = .clientRelations)
    (h : r.days < 30 ∨ r.telematic = false ∨ r.authorizedBefore = false) : r.follows day = some false := by
  rcases h with h | h | h
  · simp [Request.follows, hb, Nat.not_le.mpr h]
  · simp [Request.follows, hb, h]
  · simp [Request.follows, hb, h]

/-- What may be asked of an insurer. [DLGS:2026:141 art. 159] «per quanto riguarda i rapporti con gli assicurati del ramo vita, possono essere
    richiesti dati e notizie attinenti esclusivamente alla durata del contratto di assicurazione, all'ammontare del premio e alla
    individuazione del soggetto tenuto a corrisponderlo» That limit is in letter g; for its financial activities the insurer is under letter l. -/
inductive LifePolicyDatum where
  | duration | premium | whoPays | other
  deriving DecidableEq, Repr

def askableOfLifeInsurer : LifePolicyDatum → Bool
  | .other => false
  | _ => true

/-! ## The answer -/

/-- Who may grant the extension. Until 31 December 2026 the old articles name the competent central director (*competente direttore centrale*) where the
    new one, quoted at `answerEnd`, has the competent central office. Reading adopted for that time: the central director for assessment is the
    competent one, since he authorizes the request. `none`: another central office before 2027, of whose head the old words do not say that he is
    competent; and the director for assessment from 2027, as in `authorized`. -/
def mayExtend (day : Date) : Requester → Authorizer → Option Bool
  | .taxAgency, .regionalDirector | .financePolice, .regionalCommander => some true
  | .taxAgency, .centralDirector => if day < newTextFrom then some true else none
  | .taxAgency, .competentCentralOffice => if day < newTextFrom then none else some true
  | _, _ => some false

/-- Whether twenty more days have been granted as the article wants it: at the request of the operator, for good reasons, by the right person. -/
def extensionStands (day : Date) (r : Requester) (by_ : Authorizer) (askedByOperator : Bool) (goodReasons : Finding) : Option Bool :=
  if !askedByOperator || goodReasons == .denied || mayExtend day r by_ == some false then some false
  else if goodReasons == .unassessed then none
  else mayExtend day r by_

/-- A bank that takes the twenty days on its own, or has them from the office that proceeds, has no extension. -/
theorem no_extension_of_its_own (day : Date) (r : Requester) (a : Authorizer) (g : Finding) :
    extensionStands day r a false g = some false ∧ extensionStands day r .otherOrNone true g = some false := by
  cases r <;> cases g <;> simp [extensionStands, mayExtend]

/-- End of the time to answer, by the calendar. `extended`: twenty more days, granted for good reasons at the request of the operator.
    [DLGS:2026:141 art. 159] «Dalla data di notifica decorre il termine fissato dall'ufficio per l'adempimento», «Il termine puo' essere prorogato
    per un periodo di venti giorni su istanza dell'operatore finanziario, per giustificati motivi, dal competente ufficio centrale o dal
    direttore regionale dell'Agenzia delle entrate, ovvero, per il Corpo della Guardia di finanza, dal comandante regionale.» The extension
    is not the operator's to take (`extensionStands`), and there is one period of twenty days. -/
def answerEnd (notified : Date) (days : Nat) (extended : Bool) : Date :=
  plainExpiry notified (.days (if extended then days + 20 else days))

/-- Whether an answer comes in time. A last day that is a Saturday or a holiday is put off towards the Agency:
    [DLGS:2026:141 art. 343] «ovvero che devono essere effettuati nei confronti delle medesime articolazioni o presso i relativi uffici, i cui
    termini scadono di sabato o di giorno festivo, sono prorogati al primo giorno lavorativo successivo» The article names the branches of the
    Ministry of economy and finance and the tax agencies: `none` for the *Guardia di finanza* in those few days. Until 31 December 2026 the same words
    are in D.L. 70/2011, art. 7(2)(l), so the rule holds on every day. -/
def answeredInTime (r : Requester) (notified : Date) (days : Nat) (extended : Bool) (answered : Date) : Option Bool :=
  let last := answerEnd notified days extended
  if answered ≤ last then some true
  else if answered ≤ nextProceduralDay last then (if r == .taxAgency then some true else none)
  else some false

/-- In 2026: notified on 1 October with thirty days, 31 October is a Saturday, 1 November a Sunday: Monday 2 November is in time towards the Agency. -/
theorem answer_example_2026 :
    answeredInTime .taxAgency ⟨2026, 10, 1⟩ 30 false ⟨2026, 11, 2⟩ = some true ∧
    answeredInTime .taxAgency ⟨2026, 10, 1⟩ 30 false ⟨2026, 11, 3⟩ = some false := by decide +kernel

/-- Notified on 4 January 2027 with thirty days: 3 February; with the extension 23 February. Notified on the 7th: Saturday 6 February becomes
    Monday the 8th towards the Agency. -/
theorem answer_example :
    answerEnd ⟨2027, 1, 4⟩ 30 false = ⟨2027, 2, 3⟩ ∧ answerEnd ⟨2027, 1, 4⟩ 30 true = ⟨2027, 2, 23⟩ ∧
    answeredInTime .taxAgency ⟨2027, 1, 7⟩ 30 false ⟨2027, 2, 8⟩ = some true ∧
    answeredInTime .financePolice ⟨2027, 1, 7⟩ 30 false ⟨2027, 2, 8⟩ = none ∧
    answeredInTime .taxAgency ⟨2027, 1, 7⟩ 30 false ⟨2027, 2, 9⟩ = some false := by
  decide +kernel

/-- How the bank deals with a request under letter l. -/
structure Reply where
  /-- An answer is sent, also when there is nothing to tell. -/
  sent : Bool
  telematic : Bool
  /-- To the head of the office that proceeds. -/
  toHeadOfOffice : Bool
  /-- The client was told of the request. -/
  clientTold : Bool
  toldAtOnce : Finding
  deriving DecidableEq, Repr

/-- Whether the steps of the bank follow the article; time is in `answeredInTime`.
    [DLGS:2026:141 art. 159] «che ne da' notizia immediata al soggetto interessato; la relativa risposta deve essere inviata al titolare
    dell'ufficio procedente», «nonche' le relative risposte, anche se negative»
    Reading adopted: the head of the central unit has to tell the client as the head of a seat has; the words «che ne da' notizia» can be
    joined to the last named alone, but the sentence sets the two up as alternative recipients of one request. The article has no exception
    that lets the bank keep the request from the client, and it does not make the notice wait for the answer. `none`: whether the notice came
    at once has not been assessed. -/
def Reply.follows (r : Reply) : Option Bool :=
  if r.sent && r.telematic && r.toHeadOfOffice && r.clientTold then r.toldAtOnce.decide true false else some false

/-- A procedure that keeps silent towards the client, or answers only when it has data, is a breach. -/
theorem silent_procedures (r : Reply) (h : r.clientTold = false ∨ r.sent = false) : r.follows = some false := by
  rcases h with h | h <;> simp [Reply.follows, h]

/-- What the office may ask of a person under assessment, inspection or audit himself: a list of his relations with financial operators, in
    Italy and abroad. `closedYearsAgo`: `none` for one still open.
    [DLGS:2026:141 art. 159] «ai soggetti sottoposti ad accertamento, ispezione o verifica il rilascio di una dichiarazione contenente l'indicazione
    della natura, del numero e degli estremi identificativi dei rapporti intrattenuti», «in corso ovvero estinti da non piu' di cinque anni
    dalla data della richiesta» The same authorization is needed as under letter l. -/
def mustListRelation (underAudit : Bool) (request : Date) (closed : Option Date) : Bool :=
  underAudit && closed.all fun c => decide (request ≤ plainExpiry c (.years 5))

/-! ## Requests on foreign operations -/

/-- What the special unit of the Agency or the special units of the *Guardia di finanza* ask for. -/
inductive ForeignAsk where
  /-- Operations with foreign countries, even for masses of taxpayers, in a given period. -/
  | operationsInPeriod
  /-- Beneficial owners behind given foreign operations or linked relations. -/
  | beneficialOwners
  deriving DecidableEq, Repr

/-- By whom the request must be authorized.
    [DLGS:2026:141 art. 160] «possono richiedere, in deroga ad ogni vigente disposizione di legge, previa autorizzazione, rispettivamente, del Capo
    della Divisione contribuenti dell'Agenzia delle entrate ovvero del Comandante generale della Guardia di finanza o autorita' dallo stesso
    delegata». Until 31 December 2026 the old article names the central director for assessment for the Agency. -/
inductive ForeignAuthorizer where
  | centralDirector | headOfTaxpayerDivision | commanderGeneral | delegateOfCommander | other
  deriving DecidableEq, Repr

def foreignAuthorized (day : Date) : Requester → ForeignAuthorizer → Bool
  | .financePolice, .commanderGeneral | .financePolice, .delegateOfCommander => true
  | .taxAgency, .centralDirector => decide (day < newTextFrom)
  | .taxAgency, .headOfTaxpayerDivision => !decide (day < newTextFrom)
  | _, _ => false

/-- Whom the unit may ask. `intermediary`: art. 3(2) of D.Lgs. 231/2007, or 3(3)(a) or (d); `otherObliged`: the others of art. 3(3) to (6), such as
    professionals. The first request keeps to the limits of the reports on transfers: `transferReported`. How and by when they answer is
    left to a joint decision of the two bodies.
    [DLGS:2026:141 art. 160] «di fornire evidenza, entro i limiti di carattere oggettivo stabiliti dall'articolo 18, comma 1, delle operazioni
    intercorse con l'estero anche per masse di contribuenti e con riferimento ad uno specifico periodo temporale», «ai soggetti di cui
    all'articolo 3, commi 2, 3, 4, 5 e 6, del decreto legislativo 21 novembre 2007, n. 231, con riferimento a specifiche operazioni con l'estero o
    rapporti ad esse collegate, l'identita' dei titolari effettivi» -/
def mayBeAsked (ask : ForeignAsk) (intermediary otherObliged : Bool) : Bool :=
  match ask with
  | .operationsInPeriod => intermediary
  | .beneficialOwners => intermediary || otherObliged

/-! ## Access to the premises of a financial operator -/

structure PremisesVisit where
  /-- The data asked for did not come in time. -/
  dataMissing : Bool
  /-- There is well-founded suspicion that the answer is incomplete or inexact. -/
  suspicion : Finding
  requester : Requester
  /-- Who authorized the visit beforehand; `otherOrNone` if the authorization came later. -/
  authorizer : Authorizer
  /-- Officials not below *funzionario tributario*, or officers of the *Guardia di finanza* not below captain. -/
  rankFits : Bool
  /-- At hours when the counters are open to the public. -/
  duringCounterHours : Bool
  /-- The head of the seat or office, or his delegate, is there. -/
  headPresent : Bool
  /-- The head tells the client at once. -/
  clientTold : Bool
  deriving DecidableEq, Repr

/-- Whether the visit follows the article.
    [DLGS:2026:141 art. 161] «non trasmessi entro il termine previsto nel comma 3 del citato articolo 159 o allo scopo di rilevare direttamente la
    completezza o l'esattezza delle risposte allorche' l'ufficio abbia fondati sospetti che le pongano in dubbio», «devono essere eseguiti,
    previa autorizzazione, per l'Agenzia delle entrate, del competente ufficio centrale dell'Agenzia delle entrate o del Direttore regionale,
    ovvero, per la Guardia di finanza, del comandante regionale, da funzionari con qualifica non inferiore a quella di funzionario
    tributario e da ufficiali della Guardia di finanza di grado non inferiore a capitano, e devono avvenire in orari diversi da quelli di
    sportello aperto al pubblico; le ispezioni e le rilevazioni debbono essere eseguite alla presenza del responsabile della sede o
    dell'ufficio presso cui avvengono o di un suo delegato e di esse e' data immediata notizia a cura del predetto responsabile al soggetto
    interessato» -/
def PremisesVisit.follows (day : Date) (v : PremisesVisit) : Option Bool :=
  if !v.rankFits || v.duringCounterHours || !v.headPresent || !v.clientTold then some false
  else if authorized day v.requester v.authorizer == some false then some false
  else if v.dataMissing then authorized day v.requester v.authorizer
  else match v.suspicion with
    | .denied => some false
    | .unassessed => none
    | .established => authorized day v.requester v.authorizer

/-- No visit without a request that went wrong: if all data came in time and there is no founded suspicion, it is irregular. -/
theorem no_visit_without_cause (day : Date) (v : PremisesVisit) (h : v.dataMissing = false) (hs : v.suspicion = .denied) :
    v.follows day = some false := by
  simp only [PremisesVisit.follows, h, hs]
  split
  · rfl
  · split <;> rfl

/-! ## Data kept of every client -/

/-- Whether the operator must record who the client is, tax code included. It also tells the tax register that the relation exists, and any operation
    made outside a lasting relation. `postalSlip`: made by a slip of a postal current account.
    [DLGS:2026:141 art. 7] «sono tenuti a rilevare e a tenere in evidenza i dati identificativi, compreso il codice fiscale, di ogni soggetto che
    intrattenga con loro qualsiasi rapporto o effettui, per conto proprio ovvero per conto o a nome di terzi, qualsiasi operazione di natura
    finanziaria ad esclusione di quelle effettuate tramite bollettino di conto corrente postale per un importo unitario inferiore a 1.500
    euro»
    A person not resident in Italy is recorded too; only the tax code is another matter (`taxCodeNeeded`). So the answer is never `none`. -/
def mustRecord (_resident relation postalSlip : Bool) (amount : NatCents) : Option Bool :=
  some (relation || !postalSlip || decide (euros 1500 ≤ amount))

/-- Whether the record must have the tax code. For a person not resident who has none yet the data of art. 4 are enough, with the seat or domicile
    abroad. The same rule is in D.P.R. 605/1973, art. 6(2), until 31 December 2026.
    [DLGS:2026:141 art. 7] «fatto salvo quanto disposto dal dall'articolo 6, comma 2 per i soggetti non residenti»
    [DLGS:2026:141 art. 6] «L'obbligo di indicazione del numero di codice fiscale dei soggetti non residenti nel territorio dello Stato, cui tale codice
    non risulti gia' attribuito, si intende adempiuto con la sola indicazione dei dati di cui all'articolo 4, con l'eccezione del domicilio fiscale,
    in luogo del quale va indicato il domicilio o sede legale all'estero.» -/
def taxCodeNeeded (resident codeAlreadyGiven : Bool) : Bool := resident || codeAlreadyGiven

/-- To open an account for a foreigner without any record is a breach; to open it without a tax code that he does not have is none. -/
theorem foreigner_recorded (slip : Bool) (a : NatCents) : mustRecord false true slip a = some true ∧ taxCodeNeeded false false = false := by
  simp [mustRecord, taxCodeNeeded]

/-! ## Fines and crime -/

inductive Failure where
  /-- Nothing sent, or sent after the time: `daysLate` counts from the end of the time to answer; `none`: never. -/
  | notInTime (daysLate : Option Nat)
  /-- Documents not true or incomplete. -/
  | untrueOrIncomplete
  deriving DecidableEq, Repr

/-- Least and greatest fine for an answer to a request under letter l that fails. The same measure is set for breach of the duties of communication of
    art. 7(6); of the duty to record alone (`mustRecord`) the paragraph does not speak.
    [DLGS:2024:173 art. 35] «si applica la sanzione amministrativa da euro 1.500 a euro 15.000. Si considera omessa la trasmissione non eseguita nel
    termine prescritto. La sanzione e' ridotta alla meta' se la trasmissione avviene nei quindici giorni successivi.», «La sanzione prevista
    al comma 1 si applica nel caso di violazione degli obblighi di comunicazione previsti» -/
def answerFine : Failure → NatCents × NatCents
  | .notInTime (some d) => if d ≤ 15 then (euros 750, euros 7500) else (euros 1500, euros 15000)
  | .notInTime none | .untrueOrIncomplete => (euros 1500, euros 15000)

/-- On the sixteenth day of delay the whole fine is due, as if nothing had been sent. -/
theorem late_answer (d : Nat) : answerFine (.notInTime (some d)) = answerFine (.notInTime none) ↔ 15 < d := by
  by_cases h : d ≤ 15
  · simp [answerFine, h, euros]
  · simp [answerFine, h]; omega

/-- Whether an untrue answer to a request is a crime.
    [DLGS:2024:173 art. 100] «esibisce o trasmette atti o documenti falsi in tutto o in parte ovvero fornisce dati e notizie non rispondenti al vero
    e' punito ai sensi dell'articolo 76 del decreto del Presidente della Repubblica 28 dicembre 2000, n. 445», «relativamente ai dati e alle notizie
    non rispondenti al vero, si applica solo se a seguito delle richieste di cui al medesimo periodo si configurano le fattispecie di cui al
    presente capo» `taxCrimeFollows`: one of the tax crimes of that chapter is there; until 31 December 2026 the sentence, in D.L. 201/2011, art. 11(1),
    names those of D.Lgs. 74/2000 instead, and is otherwise the same. The state of mind is outside this article. -/
def falseAnswerPunished (falseDocuments untrueData : Bool) (taxCrimeFollows : Finding) : Option Bool :=
  if falseDocuments then some true else if untrueData then taxCrimeFollows.decide true false else some false

/-! ## What the client declares himself -/

inductive Holding where
  /-- Bank deposits and current accounts abroad, with the greatest total value reached in the tax period. -/
  | bankAccounts (greatestTotal : NatCents)
  | financial
  | cryptoAssets
  /-- Land and buildings abroad, and whether anything changed in the tax period. -/
  | realEstate (changed : Bool)
  | otherInvestment
  deriving DecidableEq, Repr

structure Holder where
  /-- An individual, a non-commercial entity, a *societa' semplice* or one put on a par with it; not a company. -/
  kindBound : Bool
  resident : Bool
  /-- Holder in his own name, or beneficial owner without being the direct holder. -/
  holderOrBeneficialOwner : Bool
  /-- Entrusted to resident intermediaries, or contract made through them, and flows and income taxed by them at source. -/
  taxedByResidentIntermediary : Bool
  /-- It can yield income taxable in Italy. -/
  canYieldTaxableIncome : Bool
  deriving DecidableEq, Repr

/-- Whether a holding abroad must be shown in the yearly tax return, before the exemptions of art. 60 (`mustDeclareUnlessExempt`).
    [DLGS:2026:141 art. 58] «detengono investimenti all'estero, attivita' estere di natura finanziaria ovvero cripto-attivita', suscettibili di
    produrre redditi imponibili in Italia, devono indicarli nella dichiarazione annuale dei redditi», «siano titolari effettivi
    dell'investimento», «non sussistono per le attivita' finanziarie e patrimoniali affidate in gestione o in amministrazione agli
    intermediari residenti e per i contratti comunque conclusi attraverso il loro intervento, qualora i flussi finanziari e i redditi
    derivanti da tali attivita' e contratti siano stati assoggettati a ritenuta o imposta sostitutiva dagli intermediari stessi», «per i
    depositi e conti correnti bancari costituiti all'estero il cui valore massimo complessivo raggiunto nel corso del periodo d'imposta non
    sia superiore a 15.000 euro», «per gli immobili situati all'estero per i quali non siano intervenute variazioni nel corso del periodo
    d'imposta, fatti salvi i versamenti relativi all'imposta sul valore degli immobili situati all'estero» -/
def mustDeclare (h : Holder) (x : Holding) : Bool :=
  h.kindBound && h.resident && h.holderOrBeneficialOwner && h.canYieldTaxableIncome && !h.taxedByResidentIntermediary &&
    match x with
    | .bankAccounts top => decide (euros 15000 < top)
    | .realEstate changed => changed
    | _ => true

/-- Persons whom art. 60 frees from the declaration. The same words are in D.L. 78/2010, art. 38(13) and (13.1), until 31 December 2026. -/
inductive Exemption where
  | noExemption
  /-- Works abroad for the Italian State, a part of it or a local body, or for an international organization of which Italy is a member and is resident in
      Italy by a ratified agreement, against the ordinary criteria. `whileAbroad`: for the time in which the work is done abroad. -/
  | publicOrInternationalWork (whileAbroad : Bool)
  /-- Resident who works continuously abroad in frontier zones or other neighbouring countries. `heldWhereHeWorks`: in the country of the work. -/
  | frontierWorker (heldWhereHeWorks : Bool)
  /-- Spouse or relative in the first degree of a frontier worker, as joint holder or with a power over the account for his pay. -/
  | familyOnPayAccount (onlyThePay : Bool)
  deriving DecidableEq, Repr

/-- Whether the exemption takes in the holding.
    [DLGS:2026:141 art. 60] «Gli obblighi dichiarativi previsti dall'articolo 58, non si applicano: a) alle persone fisiche che prestano lavoro all'estero per lo Stato italiano, per una sua suddivisione politica o amministrativa o per un
    suo ente locale e le persone fisiche che lavorano all'estero presso organizzazioni internazionali cui aderisce l'Italia
    la cui residenza fiscale in Italia sia determinata, in deroga agli ordinari criteri», «in base ad accordi internazionali ratificati. Tale esonero si applica
    limitatamente al periodo di tempo in cui l'attivita' lavorativa e' svolta all' estero», «con riferimento agli investimenti e alle attivita' estere di
    natura finanziaria detenute nel Paese in cui svolgono la propria attivita' lavorativa», «con riferimento al conto corrente costituito all'estero
    per l'accredito degli stipendi o degli altri emolumenti derivanti dalle attivita' lavorative ivi svolte e limitatamente alle predette somme, anche al
    coniuge e ai familiari di primo grado del titolare del conto»
    Crypto-assets are not named for frontier workers, while art. 58 keeps them apart from financial assets: not taken in. -/
def Exemption.takesIn : Exemption → Holding → Bool
  | .noExemption, _ => false
  | .publicOrInternationalWork whileAbroad, _ => whileAbroad
  | .frontierWorker there, x => there && x != .cryptoAssets
  | .familyOnPayAccount only, .bankAccounts _ => only
  | .familyOnPayAccount _, _ => false

def mustDeclareUnlessExempt (e : Exemption) (h : Holder) (x : Holding) : Bool := mustDeclare h x && !e.takesIn x

/-- An account with any balance in the country where a frontier worker works need not be declared; one elsewhere follows the general rule. -/
theorem frontier_worker (h : Holder) (top : NatCents) :
    mustDeclareUnlessExempt (.frontierWorker true) h (.bankAccounts top) = false ∧
    mustDeclareUnlessExempt (.frontierWorker false) h (.bankAccounts top) = mustDeclare h (.bankAccounts top) := by
  simp [mustDeclareUnlessExempt, Exemption.takesIn, show (Holding.bankAccounts top != Holding.cryptoAssets) = true from rfl]

/-- Fifteen thousand euros are the greatest value of the whole year and of all accounts together, not the balance at its end. -/
theorem account_limit (top : NatCents) :
    mustDeclare ⟨true, true, true, false, true⟩ (.bankAccounts top) = true ↔ euros 15000 < top := by simp [mustDeclare]

/-- Least and greatest fine for a holding not declared. `listedState`: in one of the states with a privileged regime of the two decrees of 1999
    and 2001; `lateDays`: the return with the declaration came so many days after its time.
    [DLGS:2024:173 art. 67] «dal 3 al 15 per cento dell'ammontare degli importi non dichiarati», «relativa alla detenzione di investimenti
    all'estero ovvero di attivita' estere di natura finanziaria negli Stati o territori a regime fiscale privilegiato», «dal 6 al 30 per cento
    dell'ammontare degli importi non dichiarati», «sia presentata entro novanta giorni dal termine, si applica la sanzione di euro 258»
    The sentence on those states does not name crypto-assets, which art. 58 keeps apart from financial assets: the ordinary measure. -/
def undeclaredFine (listedState : Bool) (x : Holding) (amount : NatCents) (lateDays : Option Nat) : NatCents × NatCents :=
  if lateDays.any (· ≤ 90) then (euros 258, euros 258)
  else if listedState && x != .cryptoAssets then (applyBpsFloor amount 600, applyBpsFloor amount 3000)
  else (applyBpsFloor amount 300, applyBpsFloor amount 1500)

/-- For small holdings the fixed fine of a late return is not the milder one: below 1 720 euros it exceeds even the greatest ordinary fine. -/
theorem fixed_fine_can_be_heavier (amount : NatCents) (h : amount < euros 1720) :
    (undeclaredFine false .financial amount none).2 < (undeclaredFine false .financial amount (some 90)).1 := by
  simp only [undeclaredFine, applyBpsFloor, euros, NatCents, Option.any, Bool.false_and] at *
  simp
  omega

/-- What income a holding whose income is not declared is taken to have. `officialRate`: the official reference rate in Italy in the tax period.
    [DLGS:2026:141 art. 59] «si presumono, salvo prova contraria, fruttiferi in misura pari al tasso ufficiale di riferimento vigente in Italia nel
    relativo periodo d'imposta, a meno che, in sede di dichiarazione dei redditi, venga specificato che si tratta di redditi la cui percezione
    avviene in un successivo periodo d'imposta, o sia indicato che determinate attivita' non possono essere produttive di redditi»
    `reservation`: one of the two statements is in the return, and proved when asked. The article speaks of foreign investments and foreign
    financial assets, not of crypto-assets. -/
def presumedIncome (contraryProof reservation : Bool) (amount : NatCents) (officialRate : BasisPoints) : NatCents :=
  if contraryProof || reservation then 0 else applyBpsFloor amount officialRate

/-- Last day, by the calendar, for the proof of the two statements.
    [DLGS:2026:141 art. 59] «entro sessanta giorni dal ricevimento della espressa richiesta notificatagli dall'ufficio dell'Agenzia delle entrate»
    Towards the Agency a Saturday or a holiday is put off, as in `answeredInTime`. -/
def proofBy (received : Date) : Date := nextProceduralDay (plainExpiry received (.days 60))

end ItalianLaw.Tax.FinancialReporting
