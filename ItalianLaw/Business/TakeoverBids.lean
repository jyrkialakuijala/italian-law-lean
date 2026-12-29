import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Conduct of a takeover bid

*Testo unico della finanza* (D.Lgs. 58/1998), artt. 102 to 104-ter: announcement, offer document, terms, irrevocability, equal treatment, statement
of the board, defences of the target, neutralisation and reciprocity; and what Business/Finance.lean leaves out of artt. 105 to 111: bid in
securities, exemptions, preventive bid, price and form of the purchase after the bid, concert by agreement alone, loss of the vote, squeeze-out in
time; the new purchase of all shares by resolution of the company (art. 112-bis); and the fines of art. 192.

When a bid is due, its least price and the thresholds of 90 and 95 per cent are in `Business.Finance` (`Step.bidDue`, `minimumPrice`,
`AfterBid`). Shareholders' agreements are in ShareholderAgreements.lean, prospectuses in SecuritiesOffers.lean.

The wording is that in force from 29 April 2026 (D.Lgs. 27 March 2026, n. 47), except art. 112-bis, which applies later (`companySaleAvailable`).
The earlier wording is not modelled: do not use this module for a step taken before that day. For a bid already open on it the decree has no rule.
Regulations of the Consob are not used.

    COVERS DLGS:1998:58 101-bis, 102-112, 192
    LEFT OUT DLGS:1998:58 101-bis: definitions, used where needed; the Consob may add cases of concert, and of bids to which these rules do not apply
    LEFT OUT DLGS:1998:58 102: powers of enquiry of the Consob, and exchange offers for bonds that ask for the rules on public offers
    LEFT OUT DLGS:1998:58 103: requests for information by the Consob from the parties, and what its regulation has to deal with
    LEFT OUT DLGS:1998:58 104-bis: how the court measures the compensation; special powers of the State and limits on holdings in privatised companies
    LEFT OUT DLGS:1998:58 105: that the section on mandatory bids is for Italian companies listed on Italian regulated markets, and art. 101-ter for the others; what counts as a holding, own shares without vote and derivatives, by regulation
    LEFT OUT DLGS:1998:58 106: thresholds and least price are in Finance.lean; cases that the Consob regulates or decides are inputs there
    LEFT OUT DLGS:1998:58 107: how the holders of securities approve the preventive bid
    LEFT OUT DLGS:1998:58 109: thresholds and joint liability are in Finance.lean
    LEFT OUT DLGS:1998:58 110: how resolutions passed with forbidden votes are challenged, by reference to art. 14, whose paragraphs have been renumbered since
    LEFT OUT DLGS:1998:58 112-bis: enquiries, suspension and higher prices imposed by the Consob, and its regulation
    LEFT OUT DLGS:2026:47 11: dates of application of all the other articles that the decree changes
    LEFT OUT DLGS:1998:58 187-quinquiesdecies: used only for the rise of the greatest fine with the gain
    LEFT OUT DLGS:1998:58 192: fines of officers and staff, by reference to art. 190-bis

`none`: the text does not decide, or a standard has not been assessed. None of the articles moves a term past a holiday: `plainExpiry`.
-/

namespace ItalianLaw.Business.TakeoverBids

open ItalianLaw.Core

/-! ## Announcement and offer document -/

/-- Kind of bid, as far as it shuts out the rules on workers and on defences. -/
structure Bid where
  /-- For securities that vote on the appointment or removal of directors or of the supervisory board. -/
  forVotingSecurities : Bool
  /-- The bidder alone already has the majority of the votes in the ordinary assembly. -/
  bidderHasMajority : Bool
  /-- A company bids to buy its own shares. An exchange offer for them is not meant: letter d, unlike a to c, names purchase only. -/
  forOwnShares : Bool
  deriving DecidableEq, Repr

/-- Whether artt. 102(2) and (5), 103(3-bis), 104, 104-bis and 104-ter apply.
    [DLGS:1998:58 art. 101-bis] «non si applicano alle: a) offerte pubbliche di acquisto o di scambio aventi ad oggetto prodotti finanziari diversi dai
    titoli; b) offerte pubbliche di acquisto o scambio che non hanno ad oggetto titoli che attribuiscono il diritto di voto sugli argomenti di cui
    all'articolo 105, commi 2 e 3; c) offerte pubbliche di acquisto o di scambio promosse da chi detiene individualmente, direttamente o
    indirettamente, la maggioranza dei diritti di voto esercitabili nell'assemblea ordinaria della societa'; d) offerte pubbliche di acquisto
    aventi ad oggetto azioni proprie» «Salvo quanto previsto dal comma 3» the Consob may leave out others by regulation. -/
def Bid.workersAndDefences (b : Bid) : Bool := b.forVotingSecurities && !b.bidderHasMajority && !b.forOwnShares

/-- Whether the announcement follows art. 102(1). `atOnce`: told to the Consob without delay after the decision to bid, or after the duty arose;
    `publicAtSameTime`: not first to the Consob and later to the public, nor the reverse.
    [DLGS:1998:58 art. 102] «La decisione ovvero il sorgere dell'obbligo di promuovere un'offerta pubblica di acquisto o di scambio sono senza indugio
    comunicati alla Consob e contestualmente resi pubblici.» -/
def announcementComplies (atOnce : Finding) (publicAtSameTime : Bool) : Option Bool :=
  if publicAtSameTime then atOnce.decide true false else some false

/-- Duties towards workers: of the target and of the bidder, each for its own. `announced`: they were told as soon as the bid was public;
    `documentSent`: they got the offer document as soon as it was public. Representatives, or the workers themselves if there are none.
    [DLGS:1998:58 art. 102] «Non appena l'offerta sia stata resa pubblica, il consiglio di amministrazione o di gestione della societa' emittente e
    dell'offerente ne informano i rispettivi rappresentanti dei lavoratori o, in mancanza di rappresentanti, i lavoratori stessi.», «Non appena il
    documento sia stato reso pubblico, il consiglio di amministrazione o di gestione della societa' emittente e dell'offerente lo trasmettono ai
    rispettivi rappresentanti dei lavoratori o, in mancanza di rappresentanti, ai lavoratori stessi.» -/
def workersInformed (b : Bid) (announced documentSent : Bool) : Bool := !b.workersAndDefences || (announced && documentSent)

/-- Last day for the offer document of a voluntary bid. [DLGS:1998:58 art. 102] «l'offerente promuove l'offerta tempestivamente, e comunque non oltre venti
    giorni dalla comunicazione di cui al comma 1, presentando alla Consob il documento d'offerta destinato alla pubblicazione» -/
def documentBy (communicated : Date) : Date := plainExpiry communicated (.days 20)

/-- Whether the document comes in time. A mandatory bid has a rule of its own, [DLGS:1998:58 art. 102] «Salvo quanto previsto dall'articolo 106, comma 2»,
    with as many days: [DLGS:1998:58 art. 106] «l'offerta e' promossa entro venti giorni». That article does not say from when they run: from the
    day of the acquisition (`acquired`) or from the communication; between the two last days the answer is `none`.
    `some true` is about the last day only. The bid must also be made promptly (*tempestivamente*), which is not assessed here; the bar of twelve months
    is tied to the last day. -/
def documentInTime (mandatoryAcquired : Option Date) (communicated filed : Date) : Option Bool :=
  match mandatoryAcquired with
  | none => some (decide (filed ≤ documentBy communicated))
  | some a =>
      if filed ≤ documentBy communicated && filed ≤ documentBy a then some true
      else if filed ≤ documentBy communicated || filed ≤ documentBy a then none
      else some false

/-- Why someone is shut out for a time from bidding for products of the same issuer. -/
inductive Bar where
  /-- The document of a voluntary bid came late. [DLGS:1998:58 art. 102] «In caso di mancato rispetto del termine il documento d'offerta e' dichiarato
      irricevibile e l'offerente non puo' promuovere un'ulteriore offerta avente a oggetto prodotti finanziari del medesimo emittente nei successivi
      dodici mesi.» -/
  | lateDocument
  /-- Rumours were about; the Consob set a time, and the possible bidder said no or nothing. [DLGS:1998:58 art. 102] «La Consob puo' stabilire un termine
      entro il quale il potenziale offerente deve rendere nota al mercato la decisione di promuovere un'offerta. In caso di silenzio o diniego,
      l'offerente non puo' promuovere un'offerta avente a oggetto titoli del medesimo emittente nei successivi dodici mesi.» -/
  | silenceOrDenial
  deriving DecidableEq, Repr

/-- `since`: the end of the time that was missed, or the day of the denial. -/
def mayBidAgain (since day : Date) (_ : Bar) : Bool := decide (plainExpiry since (.months 12) < day)

/-- Silence costs as much as a denial, and both as much as a late document: twelve months. -/
theorem bar_example (b : Bar) :
    mayBidAgain ⟨2027, 3, 1⟩ ⟨2028, 3, 1⟩ b = false ∧ mayBidAgain ⟨2027, 3, 1⟩ ⟨2028, 3, 2⟩ b = true := by cases b <;> decide +kernel

/-- [DLGS:1998:58 art. 102] «Il documento d'offerta e' redatto in un formato leggibile in via automatizzata, in italiano o in una lingua comunemente
    utilizzata nel mondo della finanza internazionale a scelta dell'offerente. Se il documento e' redatto in una lingua diversa dall'italiano, e'
    predisposta una nota di sintesi in italiano.» -/
def documentForm (machineReadable italian customaryLanguage summaryInItalian : Bool) : Bool :=
  machineReadable && (italian || (customaryLanguage && summaryInItalian))

/-- State of the examination by the Consob. -/
structure Examination where
  filed : Date
  /-- The products bid for or offered in exchange are not listed, or are traded on multilateral trading facilities. -/
  unlisted : Bool
  /-- Day on which the authorizations of other authorities, where sector rules ask for them, were communicated: `none` if none is needed. -/
  authorizations : Option Date
  /-- Suspended, once, for grave lack of information: the first day and the day on which the information came. -/
  suspended : Option (Date × Date)
  deriving DecidableEq, Repr

/-- Day after which the document counts as approved if the Consob is silent.
    [DLGS:1998:58 art. 102] «Entro quindici giorni dalla presentazione del documento d'offerta, la Consob lo approva se esso e' idoneo a consentire ai
    destinatari di pervenire ad un giudizio con cognizione di causa sull'offerta.», «Il termine e' di trenta giorni per le offerte aventi ad oggetto o
    corrispettivo prodotti finanziari non quotati o negoziati in sistemi multilaterali di negoziazione. Qualora sussistano gravi carenze
    informative, la Consob puo' sospendere tali termini, per una sola volta, fino alla ricezione delle informazioni mancanti.», «la Consob approva
    il documento d'offerta entro dieci giorni dalla comunicazione delle autorizzazioni stesse. Decorsi i termini di cui al presente comma, il
    documento d'offerta si considera approvato.» The information itself must come within a time set by the Consob, fifteen days at most.
    Readings adopted: with authorizations the ten days take the place of the others (the other reading keeps the longer of the two); after a suspension
    the days that were left run on (the other reading starts the count anew). -/
def approvedAfter (e : Examination) : Date :=
  match e.authorizations with
  | some a => plainExpiry a (.days 10)
  | none =>
      let days := if e.unlisted then 30 else 15
      match e.suspended with
      | none => plainExpiry e.filed (.days days)
      | some (from_, received) => (plainExpiry e.filed (.days days)).addDays (received.toEpochDays - from_.toEpochDays).toNat

theorem approval_example :
    approvedAfter ⟨⟨2027, 3, 1⟩, false, none, none⟩ = ⟨2027, 3, 16⟩ ∧
    approvedAfter ⟨⟨2027, 3, 1⟩, true, none, none⟩ = ⟨2027, 3, 31⟩ ∧
    approvedAfter ⟨⟨2027, 3, 1⟩, false, none, some (⟨2027, 3, 10⟩, ⟨2027, 3, 20⟩)⟩ = ⟨2027, 3, 26⟩ := by decide +kernel

/-- What the Consob may do while the bid is open. [DLGS:1998:58 art. 102] «sospenderla in via cautelare, in caso di fondato sospetto di violazione»,
    «sospenderla, per un termine non superiore a trenta giorni, nel caso intervengano fatti nuovi o non resi noti in precedenza tali da non consentire
    ai destinatari di pervenire ad un fondato giudizio sull'offerta», «dichiararla decaduta, in caso di accertata violazione» -/
inductive Occasion where
  | suspectedBreach | newFacts | provenBreach
  deriving DecidableEq, Repr

inductive Measure where
  | suspension
  /-- For thirty days at most. -/
  | suspensionUpToThirtyDays
  | lapse
  deriving DecidableEq, Repr

def Occasion.measure : Occasion → Measure
  | .suspectedBreach => .suspension
  | .newFacts => .suspensionUpToThirtyDays
  | .provenBreach => .lapse

/-! ## The bid itself -/

inductive Term where
  /-- The bidder may withdraw or shorten the bid as he likes. -/
  | freeWithdrawal
  /-- The bid takes effect only if an event happens that does not depend on him. -/
  | conditionOutsideHisWill
  /-- Better terms for some holders of the same products. -/
  | betterTermsForSome
  deriving DecidableEq, Repr

inductive TermEffect where
  | void
  /-- Against the article, which does not say what becomes of the term. -/
  | forbidden
  deriving DecidableEq, Repr

/-- `none`: the article does not speak of it; that a bid may depend on an event is taken for granted in art. 107(1)(b).
    [DLGS:1998:58 art. 103] «L'offerta e' irrevocabile. Ogni clausola contraria e' nulla. L'offerta e' rivolta a parita' di condizioni a tutti i titolari
    dei prodotti finanziari che ne formano oggetto.» -/
def Term.effect : Term → Option TermEffect
  | .freeWithdrawal => some .void
  | .betterTermsForSome => some .forbidden
  | .conditionOutsideHisWill => none

/-- Statement of the board of the target. -/
structure Statement where
  issued : Bool
  /-- All data useful to judge the bid, and the board's own view of it. -/
  dataAndOpinion : Bool
  /-- Effects on the interests of the enterprise, on employment and on where the sites are. -/
  effectsOnWork : Bool
  /-- Sent at the same time to the representatives of the workers, or to the workers. -/
  sentToWorkers : Bool
  /-- The opinion of their representatives came in good time. -/
  workersOpinionReceived : Bool
  workersOpinionAnnexed : Bool
  /-- The company has a supervisory board. -/
  supervisoryBoard : Bool
  approvedBySupervisoryBoard : Bool
  deriving DecidableEq, Repr

/-- Whether the statement is as the article wants it. The board must give a view; which one is its own matter.
    [DLGS:1998:58 art. 103] «diffonde un comunicato contenente ogni dato utile per l'apprezzamento dell'offerta e la propria valutazione sulla medesima», «e'
    approvato dal consiglio di gestione e dal consiglio di sorveglianza», «una valutazione degli effetti che l'eventuale successo dell'offerta avra'
    sugli interessi dell'impresa, nonche' sull'occupazione e la localizzazione dei siti produttivi. Contestualmente alla sua diffusione, il
    comunicato e' trasmesso ai rappresentanti dei lavoratori della societa' o, in loro mancanza, ai lavoratori direttamente. Se ricevuto in tempo
    utile, al comunicato e' allegato il parere dei rappresentanti dei lavoratori quanto alle ripercussioni sull'occupazione.» -/
def Statement.complies (b : Bid) (s : Statement) : Bool :=
  s.issued && s.dataAndOpinion && (!s.supervisoryBoard || s.approvedBySupervisoryBoard) &&
    (!b.workersAndDefences || (s.effectsOnWork && s.sentToWorkers && (!s.workersOpinionReceived || s.workersOpinionAnnexed)))

/-! ## Defences of the target -/

/-- What an Italian listed company does while it is the target. -/
inductive Act where
  /-- An act or operation that can stand in the way of the aims of the bid, decided now. -/
  | newDefence
  /-- A decision from before the announcement, not yet carried out in full, outside the ordinary course of business, that can stand in their way. -/
  | earlierDecisionOutsideOrdinaryCourse
  /-- Looking for other bids, and no more. -/
  | seekOtherBids
  /-- Anything that cannot stand in the way of the bid, or an earlier decision within the ordinary course. -/
  | harmless
  deriving DecidableEq, Repr

structure Defence where
  bid : Bid
  act : Act
  /-- Between the communication of art. 102(1) and the close or lapse of the bid. -/
  whileBidRuns : Bool
  /-- By the ordinary assembly, or the extraordinary one for what belongs to it. -/
  authorizedNow : Bool
  /-- The company's articles set the rule aside for such acts (art. 104(1-ter)). -/
  articlesDerogate : Bool
  /-- The bidder, one of the joint bidders, or who controls the bidder, is not bound by these rules or by equivalent ones. -/
  bidderNotBound : Bool
  /-- Months between an express authorization of the assembly, given in view of a possible bid, and the announcement: `none` if there is none. -/
  authorizedMonthsBefore : Option Nat
  deriving DecidableEq, Repr

/-- Whether the act keeps to artt. 104 and 104-ter.
    [DLGS:1998:58 art. 104] «Salvo autorizzazione dell'assemblea ordinaria o di quella straordinaria per le delibere di competenza, le societa' italiane
    quotate i cui titoli sono oggetto dell'offerta si astengono dal compiere atti od operazioni che possono contrastare il conseguimento degli
    obiettivi dell'offerta. L'obbligo di astensione si applica dalla comunicazione di cui all'articolo 102, comma 1, e fino alla chiusura
    dell'offerta ovvero fino a quando l'offerta stessa non decada. La mera ricerca di altre offerte non costituisce atto od operazione in contrasto
    con gli obiettivi dell'offerta.», «che non rientri nel corso normale delle attivita' della societa'», «Gli statuti possono derogare, in tutto o in
    parte, alle disposizioni dei commi 1 e 1-bis.»
    [DLGS:1998:58 art. 104-ter] «non si applicano in caso di offerta pubblica promossa da chi non sia soggetto a tali disposizioni ovvero a disposizioni
    equivalenti, ovvero da una societa' o ente da questi controllata. In caso di offerta promossa di concerto, e' sufficiente che a tali
    disposizioni non sia soggetto anche uno solo fra gli offerenti.»
    So the assembly must have voted expressly, with a possible bid in view, at most eighteen months before.
    [DLGS:1998:58 art. 104-ter] «Qualsiasi misura idonea a contrastare il conseguimento degli obiettivi dell'offerta adottata dalla societa' emittente in
    virtu' di quanto disposto al comma 1 deve essere espressamente autorizzata dall'assemblea in vista di una eventuale offerta pubblica, nei diciotto
    mesi anteriori alla comunicazione» So against a bidder who is not bound the board is not free either: it needs the older authorization.
    Reading adopted: an authorization given now, or articles that set the rule aside, are enough there too, as against a bidder who is bound, because
    paragraph 4 is on measures taken «in virtu' di quanto disposto al comma 1», that is, by use of the exemption alone; by the other reading only the
    older authorization counts against an unbound bidder. -/
def Defence.allowed (d : Defence) : Bool :=
  !d.whileBidRuns || !d.bid.workersAndDefences || d.act == .seekOtherBids || d.act == .harmless || d.articlesDerogate || d.authorizedNow ||
    (d.bidderNotBound && d.authorizedMonthsBefore.any (· ≤ 18))

/-- FINDING: that the bidder is not bound by such rules does not by itself give the board a free hand: without any vote of the assembly, and with
    articles that are silent, a defence is forbidden against him as against any other bidder. -/
theorem reciprocity_needs_a_vote (d : Defence) (h : d.whileBidRuns = true) (hb : d.bid.workersAndDefences = true) (ha : d.act = .newDefence)
    (hn : d.authorizedNow = false) (hs : d.articlesDerogate = false) (ho : d.authorizedMonthsBefore = none) : d.allowed = false := by
  simp [Defence.allowed, h, hb, ha, hn, hs, ho]

/-- An older authorization is of use against an unbound bidder only. -/
theorem old_authorization (d : Defence) (h : d.whileBidRuns = true) (hb : d.bid.workersAndDefences = true) (ha : d.act = .newDefence)
    (hn : d.authorizedNow = false) (hs : d.articlesDerogate = false) :
    d.allowed = true ↔ d.bidderNotBound = true ∧ d.authorizedMonthsBefore.any (· ≤ 18) = true := by
  simp [Defence.allowed, h, hb, ha, hn, hs]

/-- What must be told when the articles set the rule on defences aside, and when the assembly gives the older authorization of art. 104-ter(4). -/
structure DefenceNews where
  articlesDerogate : Bool
  toldConsob : Bool
  /-- Supervisors on takeover bids of the member states where the securities are listed or their listing was asked for; `true` if there are none. -/
  toldAuthoritiesOfListing : Bool
  derogationToldToPublic : Finding
  olderAuthorization : Bool
  /-- The market was told of it promptly. -/
  authorizationToldToMarket : Finding
  deriving DecidableEq, Repr

/-- `none`: whether the public or the market was told promptly has not been assessed. That a derogation or an authorization not told is without effect the
    articles do not say.
    [DLGS:1998:58 art. 104] «Le societa' comunicano le deroghe approvate ai sensi del presente comma alla Consob e alle autorita' di vigilanza in materia di
    offerte pubbliche di acquisto degli Stati membri in cui i loro titoli sono ammessi alla negoziazione su un mercato regolamentato o in cui e' stata
    chiesta tale ammissione. Tali deroghe sono altresi' tempestivamente comunicate al pubblico»
    [DLGS:1998:58 art. 104-ter] «L'autorizzazione prevista dal presente comma e' tempestivamente comunicata al mercato» -/
def DefenceNews.complies (n : DefenceNews) : Option Bool :=
  if n.articlesDerogate && (!n.toldConsob || !n.toldAuthoritiesOfListing || n.derogationToldToPublic == .denied) then some false
  else if n.olderAuthorization && n.authorizationToldToMarket == .denied then some false
  else if (n.articlesDerogate && n.derogationToldToPublic == .unassessed) ||
      (n.olderAuthorization && n.authorizationToldToMarket == .unassessed) then none
  else some true

/-- What follows from a forbidden act: the directors, members of the boards and general managers stay liable. That the act is void the article does not
    say. [DLGS:1998:58 art. 104] «Resta ferma la responsabilita' degli amministratori, dei componenti del consiglio di gestione e di sorveglianza e dei
    direttori generali per gli atti e le operazioni compiuti.» The sentence has no exception for acts that the assembly authorized. -/
def liabilityRemains (_authorized : Bool) : Bool := true

/-- Last day for the notice of an assembly on defences: a shorter time than for other assemblies.
    [DLGS:1998:58 art. 104] «e' pubblicato con le modalita' di cui all'articolo 125-bis entro il quindicesimo giorno precedente la data fissata per
    l'assemblea» -/
def noticeInTime (published assembly : Date) : Bool := decide (published.addDays 15 ≤ assembly)

/-! ## Neutralisation -/

/-- What can stand in the way of a bidder. -/
inductive Restriction where
  | transferLimitInArticles
  | transferLimitInAgreement
  | votingLimitInArticles
  | votingLimitInAgreement
  | multipleVotes
  | increasedVotes  -- art. 127-quinquies
  /-- Special right to appoint or remove directors or members of the boards. -/
  | appointmentRightInArticles
  deriving DecidableEq, Repr

inductive Moment where
  /-- A purchase in the bid, while it is open for acceptance. -/
  | transferInBid
  /-- Assembly on defences in that period. -/
  | assemblyOnDefences
  /-- First assembly after the close, to change the articles or to remove or appoint directors, with the bidder at `heldPercent` per cent of the capital
      that votes on them. -/
  | firstAssemblyAfter (heldPercent : Nat)
  deriving DecidableEq, Repr

/-- Whether the restriction is without effect towards the bidder. `optedIn`: the articles of an Italian listed company that is no cooperative adopt the
    rules; `privileged`: a voting limit in the articles for securities with privileges in money; `bidderNotBound`: as in `Defence`.
    [DLGS:1998:58 art. 104-bis] «gli statuti delle societa' italiane quotate, diverse dalle societa' cooperative, possono prevedere che, quando sia promossa
    un'offerta pubblica di acquisto o di scambio avente ad oggetto i titoli da loro emessi si applichino le regole previste dai commi 2 e 3», «non
    hanno effetto nei confronti dell'offerente le limitazioni al trasferimento di titoli previste nello statuto ne' hanno effetto, nelle assemblee
    chiamate a decidere sugli atti e le operazioni previsti dall'articolo 104, le limitazioni al diritto di voto previste nello statuto o da patti
    parasociali. Nelle medesime assemblee le azioni a voto plurimo conferiscono soltanto un voto e non si computano i diritti di voto assegnati ai
    sensi dell'articolo 127-quinquies», «almeno il settantacinque per cento del capitale con diritto di voto», «qualsiasi diritto speciale in materia di
    nomina o revoca», «non si applicano alle limitazioni statutarie al diritto di voto attribuito da titoli dotati di privilegi di natura patrimoniale»
    Limits on transfer in an agreement between shareholders are not named; for those see the right to withdraw of
    [DLGS:1998:58 art. 123] «Gli azionisti che intendano aderire a un'offerta pubblica di acquisto o di scambio promossa ai sensi degli articoli 106 o 107
    possono recedere senza preavviso dai patti». -/
def neutralised (bid : Bid) (optedIn bidderNotBound privileged : Bool) (o : Moment) (r : Restriction) : Bool :=
  optedIn && bid.workersAndDefences && !bidderNotBound && !(privileged && r == .votingLimitInArticles) &&
    match o, r with
    | .transferInBid, .transferLimitInArticles => true
    | .assemblyOnDefences, .votingLimitInArticles | .assemblyOnDefences, .votingLimitInAgreement
    | .assemblyOnDefences, .multipleVotes | .assemblyOnDefences, .increasedVotes => true
    | .firstAssemblyAfter p, .votingLimitInArticles | .firstAssemblyAfter p, .votingLimitInAgreement | .firstAssemblyAfter p, .multipleVotes
    | .firstAssemblyAfter p, .increasedVotes | .firstAssemblyAfter p, .appointmentRightInArticles => decide (75 ≤ p)
    | _, _ => false

/-- Articles that say nothing on it leave every restriction in force: the rule must be chosen, while that on defences must be set aside. -/
theorem neutralisation_is_opt_in (b : Bid) (n p : Bool) (o : Moment) (r : Restriction) : neutralised b false n p o r = false := by
  simp [neutralised]

/-- Whether the bidder owes fair compensation for the loss, if there is one, from rights that the rules above made ineffective, and whether the claim came in
    time. `rightsBefore`: the clauses were in
    force before the announcement; `pactLeftBefore`: loss from a vote against an agreement after notice of withdrawal under art. 123(3) had been given;
    `from_`: the close of the bid, or the day of the assembly for the rights of paragraph 3.
    [DLGS:1998:58 art. 104-bis] «Qualora l'offerta di cui al comma 1 abbia avuto esito positivo, l'offerente e' tenuto a corrispondere un equo indennizzo
    per l'eventuale pregiudizio patrimoniale», «fossero efficaci anteriormente alla comunicazione», «a pena di decadenza, entro novanta giorni dalla
    chiusura dell'offerta ovvero, nel caso di cui al comma 3, entro novanta giorni dalla data dell'assemblea», «non e' dovuto per l'eventuale
    pregiudizio patrimoniale derivante dall'esercizio del diritto di voto in contrasto con un patto parasociale, se al momento dell'esercizio del
    diritto di voto e' gia' stata presentata la dichiarazione di recesso» -/
def compensationDue (bidSucceeded rightsBefore pactLeftBefore : Bool) (from_ claimed : Date) : Bool :=
  bidSucceeded && rightsBefore && !pactLeftBefore && decide (claimed ≤ plainExpiry from_ (.days 90))

/-! ## Consideration and exemptions from the mandatory bid -/

/-- Whether a mandatory bid must offer cash at least as an alternative to securities. `boughtForCash`: per cent of the votes that the bidder and his
    partners bought for cash from six months before the announcement to the close of the bid.
    [DLGS:1998:58 art. 106] «Il corrispettivo dell'offerta puo' essere costituito in tutto o in parte da titoli.», «non siano ammessi alla negoziazione su di
    un mercato regolamentato in uno Stato dell'Unione europea», «abbia acquistato verso un corrispettivo in denaro, nel periodo di cui al comma 2 e
    fino alla chiusura dell'offerta, titoli che conferiscono almeno il cinque per cento dei diritti di voto», «l'offerente deve proporre ai
    destinatari dell'offerta, almeno in alternativa al corrispettivo in titoli, un corrispettivo in contanti» -/
def cashAlternativeNeeded (securitiesOffered listedInUnion : Bool) (boughtForCash : Nat) : Bool :=
  securitiesOffered && (!listedInUnion || decide (5 ≤ boughtForCash))

/-- Price where the threshold was crossed by buying shares of art. 127-sexies (multiple votes): that price for every category; `multiplePrice` is it.
    `otherwise`: `Business.Finance.minimumPrice` of the category.
    [DLGS:1998:58 art. 106] «Qualora il superamento della soglia indicata nel comma 1 sia avvenuto a seguito dell'acquisto di azioni di cui all'articolo
    127-sexies l'offerta su tutte le categorie di titoli e' promossa al medesimo prezzo pagato per l'acquisto delle predette azioni.» -/
def categoryPrice (multiplePrice : Option NatCents) (otherwise : NatCents) : NatCents := multiplePrice.getD otherwise

/-- Cases that the act itself takes out of the duty to bid; those left to the Consob (paragraphs 5 and 6 of art. 106) are not here. -/
inductive Exemption where
  /-- The holding comes from a bid to all holders for all their securities; in an exchange offer the securities are listed in a member state or
      cash is an alternative. -/
  | afterBidForAll (exchange listedOrCash : Bool)
  /-- Consolidation in a small or medium enterprise whose articles say so, until the assembly on the accounts of the fifth year after listing. It frees
      from the bid for more than ten per cent only, not from that at thirty. -/
  | youngSmallCompany (articlesSaySo beforeThatAssembly forCrossingThirty : Bool)
  /-- Increased votes that come from a merger, cross-border conversion or proportional division under D.Lgs. 19/2023, without a change of control. -/
  | reorganisation (controlUnchanged : Bool)
  /-- Preventive bid: see `Preventive.exempt`. -/
  | preventive (conditionsMet : Bool)
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 106] «L'obbligo di offerta non sussiste se la partecipazione indicata nel comma 1 e' detenuta a seguito di un'offerta pubblica di
    acquisto o di scambio rivolta a tutti i possessori di titoli per la totalita' dei titoli in loro possesso, purche', nel caso di offerta pubblica
    di scambio, siano offerti titoli ammessi alla negoziazione in un mercato regolamentato di uno Stato comunitario o sia offerto come alternativa un
    corrispettivo in denaro.», «L'obbligo di offerta previsto dal comma 3, lettera b), non si applica alle PMI, a condizione che cio' sia previsto dallo
    statuto, sino alla data dell'assemblea convocata per approvare il bilancio relativo al quinto esercizio successivo alla quotazione.», «laddove in
    ciascuno dei suddetti casi non vi sia una modifica del rapporto di controllo» -/
def Exemption.holds : Exemption → Bool
  | .afterBidForAll exchange ok => !exchange || ok
  | .youngSmallCompany said before thirty => said && before && !thirty
  | .reorganisation same => same
  | .preventive met => met

structure Preventive where
  /-- Per cent of the securities of each category bid for; the least of the categories. -/
  percentBidFor : Nat
  /-- Bidder and partners bought more than one per cent in the twelve months before the announcement or during the bid, forward contracts included. -/
  boughtOverOnePercent : Bool
  /-- The bid took effect only on approval by holders of the majority of the securities, those of the bidder, of a greatest shareholder above ten per cent and
      of their partners not counted. -/
  conditionalOnApproval : Bool
  consobGrants : Bool
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 107] «avente a oggetto almeno il cinquanta per cento dei titoli di ciascuna categoria , ove ricorrano congiuntamente le seguenti
    condizioni», «non abbiano acquistato partecipazioni in misura superiore all'uno per cento», «l'efficacia dell'offerta sia stata condizionata
    all'approvazione di tanti possessori di titoli che possiedano la maggioranza dei titoli stessi», «la CONSOB accordi l'esenzione» -/
def Preventive.exempt (p : Preventive) : Bool :=
  decide (50 ≤ p.percentBidFor) && !p.boughtOverOnePercent && p.conditionalOnApproval && p.consobGrants

/-- The exemption is lost by what happens in the six months after the close: further purchases above one per cent, or a merger or division, resolved by the
    company, that takes it off the market. [DLGS:1998:58 art. 107] «L'offerente e' tenuto a promuovere l'offerta pubblica prevista dall'articolo 106 se, nei sei
    mesi successivi alla chiusura dell'offerta preventiva», «in misura superiore all'uno per cento, anche mediante contratti a termine con scadenza
    successiva», «operazioni di fusione o di scissione da cui consegua la revoca dalla quotazione» -/
def exemptionLost (closed event : Date) (purchasesOverOnePercent delistingMerger : Bool) : Bool :=
  (purchasesOverOnePercent || delistingMerger) && decide (closed ≤ event) && decide (event ≤ plainExpiry closed (.months 6))

/-- Whether those who go over the threshold together only by making an agreement on votes owe a bid. `overInTwelveMonths`: they came to hold more than it in
    the twelve months before the agreement. [DLGS:1998:58 art. 109] «costituisce effetto della stipula di un patto», «salvo che gli aderenti siano venuti a
    detenere una partecipazione complessiva superiore alle predette percentuali nei dodici mesi precedenti la stipulazione del patto» -/
def agreementAloneTriggers (overInTwelveMonths : Bool) : Bool := overInTwelveMonths

/-- Whether persons are taken to act in concert, and on whom the proof lies. `unassessed` rebuttal: not yet proved, so the presumption stands. `none`: no
    presumption, and whether there is an agreement has not been assessed. The agreement must aim at acquiring or strengthening control of the company, or
    at standing in the way of a bid.
    [DLGS:1998:58 art. 101-bis] «sulla base di un accordo, espresso o tacito, verbale o scritto, ancorche' invalido o inefficace», «si presumono persone che
    agiscono di concerto, ai sensi del comma 4, salvo che provino che non ricorrono le condizioni di cui al medesimo comma 4» Presumed: parties to a voting
    agreement of art. 122 even if void, controller and controlled, companies under one control, a company and its directors. -/
def inConcert (presumedCase : Bool) (rebutted agreementProved : Finding) : Option Bool :=
  if presumedCase then some (!rebutted.isEstablished) else agreementProved.decide true false

/-! ## After the bid -/

/-- How the price of the purchase of the rest is set (duty of art. 108, right of art. 111). -/
inductive RestPrice where
  /-- That of the bid for all that went before, in the same form. -/
  | sameAsBid
  | setByConsob
  deriving DecidableEq, Repr

/-- `thresholdByBidAlone`: 95 per cent, or more than 90 reached only by a bid for all; `voluntary` and `takenUp`: per cent, of the voting capital comprised in a
    voluntary bid, that the bidder bought in it.
    Which of the two duties applies: [DLGS:1998:58 art. 108] «Salvo quanto previsto al comma 1, chiunque venga a detenere una partecipazione superiore al
    novanta per cento». At the price of the bid the duty may be met by opening the bid again: «l'obbligo puo' essere adempiuto attraverso una riapertura
    dei termini della stessa».
    [DLGS:1998:58 art. 108] «il corrispettivo e' pari a quello dell'offerta pubblica totalitaria precedente, sempre che, in caso di offerta volontaria,
    l'offerente abbia acquistato a seguito dell'offerta stessa, titoli che rappresentano non meno del novanta per cento del capitale con diritto di
    voto compreso nell'offerta», «Al di fuori dei casi di cui al comma 3, il corrispettivo e' determinato dalla Consob»
    [DLGS:1998:58 art. 111] «Il corrispettivo e la forma che esso deve assumere sono determinati ai sensi dell'articolo 108, commi 3, 4 e 5.» -/
def restPrice (thresholdByBidAlone voluntary : Bool) (takenUp : Nat) : RestPrice :=
  if thresholdByBidAlone && (!voluntary || decide (90 ≤ takenUp)) then .sameAsBid else .setByConsob

/-- Whether a holder can ask for all in cash. [DLGS:1998:58 art. 108] «Nel caso in cui in tale offerta siano offerti strumenti finanziari diversi da titoli
    ammessi alla negoziazione su un mercato regolamentato dell'Unione europea, il possessore dei titoli puo' sempre esigere che gli sia corrisposto in
    misura integrale un corrispettivo in denaro» If the bid offered listed securities only, the price keeps that form and the sentence on cash does not
    reach it: [DLGS:1998:58 art. 108] «il corrispettivo assume la stessa forma di quello dell'offerta». All this is for the cases in which the threshold was
    reached by a bid for all alone (`thresholdByBidAlone` in `restPrice`), given as the first argument; `none` in the others, whose form the paragraph does
    not set. -/
def fullCashOnRequest (thresholdByBidAlone bidGaveOnlyCash bidGaveListedSecuritiesOnly : Bool) : Option Bool :=
  if !thresholdByBidAlone then none else some (bidGaveOnlyCash || !bidGaveListedSecuritiesOnly)

/-- Time to restore the float above ninety per cent, and time for the right to buy. The day from which the ninety days run is not named; it is taken to be that
    on which the threshold was passed.
    [DLGS:1998:58 art. 108] «se non ripristina entro novanta giorni un flottante sufficiente»
    [DLGS:1998:58 art. 111] «entro tre mesi dalla scadenza del termine per l'accettazione dell'offerta ovvero dall'acquisto ai sensi dell'articolo 108, comma
    2» -/
def floatBy (passed : Date) : Date := plainExpiry passed (.days 90)

/-- The article extends the right to bids for financial instruments other than securities: [DLGS:1998:58 art. 111] «almeno pari al 90 per cento di tali
    strumenti finanziari». -/
def squeezeOutBy (acceptanceEndedOrBought : Date) : Date := plainExpiry acceptanceEndedOrBought (.months 3)

/-- When the shares pass in a squeeze-out. The holders' consent is not needed: the deposit of the price and the communication to the company are.
    [DLGS:1998:58 art. 111] «Il trasferimento ha efficacia dal momento della comunicazione dell'avvenuto deposito del prezzo di acquisto presso una banca alla
    societa' emittente» -/
def squeezeOutEffective (priceDeposited companyTold : Bool) : Bool := priceDeposited && companyTold

/-! ## Breach of the duty to bid or to buy -/

inductive Cure where
  | none_
  /-- Holdings above the threshold sold. -/
  | sold
  /-- The bid for all that the Consob imposed in place of the sale has been made. [DLGS:1998:58 art. 110] «Fermo restando quanto stabilito dall'articolo
      192, comma 1, la Consob, in alternativa all'alienazione di cui al comma 1, con provvedimento motivato», «puo' imporre la promozione dell'offerta
      totalitaria al prezzo da essa stabilito»: the fine for the bid not made stays. -/
  | imposedBidMade
  deriving DecidableEq, Repr

/-- Whether someone in breach may vote; not even with the shares below the threshold.
    [DLGS:1998:58 art. 110] «il diritto di voto inerente all'intera partecipazione detenuta non puo' essere esercitato», «L'alienazione prevista dal comma 1 o
    la promozione dell'offerta prevista dal comma 1-bis fanno venire meno la sospensione del diritto di voto» -/
def mayVote (inBreach : Bool) (c : Cure) : Bool := !inBreach || c != .none_

theorem breach_silences_all_shares : mayVote true .none_ = false ∧ mayVote true .sold = true := by decide

/-- Last day to sell what is above the threshold; the article does not name the first day, taken to be that of the breach.
    [DLGS:1998:58 art. 110] «eccedenti le percentuali indicate negli articoli 106 e 108 devono essere alienati entro dodici mesi» -/
def sellBy (breach : Date) : Date := plainExpiry breach (.months 12)

/-- Whether the omitted sale is a crime: of directors of a listed company, or of a company that holds a part of one. Of others bound to sell the article
    does not speak. `sold`: `none` if nothing had been sold when the twelve months were over; before that there is no omission yet, and the question is
    not for this definition. [DLGS:1998:58 art. 173] «Gli amministratori di societa' con azioni quotate, o di societa' che partecipano al capitale di societa' con
    azioni quotate, i quali violano gli obblighi di alienazione delle partecipazioni previsti dagli articoli 110 e 121 sono puniti con la reclusione
    fino ad un anno e con la multa» -/
def omittedSaleIsCrime (directorOfSuchCompany : Bool) (breach : Date) (sold : Option Date) : Bool :=
  directorOfSuchCompany && !sold.any fun d => decide (d ≤ sellBy breach)

/-- Conduct named, or not, in the article on fines. -/
inductive Breach where
  | bidNotMade
  /-- Announcement, document in time: art. 102(1), (3); or a bid carried on against a suspension: 102(6). -/
  | bidAgainstArticle102
  | documentForm  -- art. 102(3-bis): machine-readable, language, summary
  | consobIndicationsIgnored  -- art. 102(4)
  | boardStatement  -- art. 103(3), (3-bis)
  | restNotBought  -- art. 108(1), (2)
  | votedDespiteBan  -- art. 110
  | imposedBidNotMade  -- art. 110(1-bis)
  | workersNotInformed  -- art. 102(2), (5)
  | unequalTerms  -- art. 103(1)
  | forbiddenDefence  -- artt. 104, 104-ter
  deriving DecidableEq, Repr

/-- Whether art. 192 names the conduct. `false` is no licence: the duty stays, and other articles or the regulation may punish.
    [DLGS:1998:58 art. 192] «Chiunque viola l'obbligo di promuovere un'offerta pubblica di acquisto o di scambio ovvero effettua un'offerta pubblica di acquisto o
    di scambio in violazione delle disposizioni dell'articolo 102, commi 1, 3 e 6», «non rispetta le indicazioni fornite dalla CONSOB ai sensi dell'articolo
    102, comma 4», «viola le disposizioni di cui all'articolo 103, commi 3 e 3-bis», «viola le disposizioni relative all'obbligo di acquisto di cui
    all'articolo 108, commi 1 e 2», «esercita il diritto di voto in violazione delle disposizioni dell'articolo 110», «viola l'obbligo di cui all'articolo 110,
    comma 1-bis» -/
def Breach.fined : Breach → Bool
  | .documentForm | .workersNotInformed | .unequalTerms | .forbiddenDefence => false
  | _ => true

/-- FINDING: the article on fines for takeover bids names the bidder's breaches and the statement of the target's board, but not a defence taken without the
    assembly, for which art. 104 itself keeps only the liability of the directors. -/
theorem forbidden_defence_not_fined : Breach.fined .forbiddenDefence = false ∧ Breach.fined .boardStatement = true := by decide

/-- Least and greatest fine. `consideration`: all that the bidder owed, or would have owed if the bid had been made.
    [DLGS:1998:58 art. 192] «di importo non inferiore ad euro venticinquemila e non superiore al corrispettivo complessivamente dovuto dall'offerente ovvero che
    sarebbe stato complessivamente dovuto dall'offerente se l'offerta fosse stata promossa», «La sanzione massima applicabile ad una persona fisica per le
    violazioni previste ai commi 1 e 2 non puo' essere superiore a euro cinque milioni» The greatest fine can rise with the gain: `raisedMaximum`. -/
def fine (naturalPerson : Bool) (consideration : NatCents) : NatCents × NatCents :=
  (euros 25000, if naturalPerson then min consideration (euros 5000000) else consideration)

/-- A company is fined up to the whole price of the bid, a person up to five million at most, as long as the gain from the breach is not greater. -/
theorem fine_of_a_person (c : NatCents) : (fine true c).2 ≤ euros 5000000 ∧ (fine false c).2 = c :=
  ⟨Nat.min_le_right _ _, rfl⟩

/-- Greatest fine when the gain from the breach is known; `none`: it cannot be determined.
    [DLGS:1998:58 art. 192] «Si applica l'articolo 187-quinquiesdecies, comma 1-quater»
    [DLGS:1998:58 art. 187-quinquiesdecies] «Se il vantaggio ottenuto dall'autore della violazione come conseguenza della violazione stessa e' superiore ai limiti
    massimi indicati nel presente articolo, la sanzione amministrativa pecuniaria e' elevata fino al doppio dell'ammontare del vantaggio ottenuto,
    purche' tale ammontare sia determinabile.»
    Reading adopted: applied to the bids, the limits are those of art. 192, not those of the article that the sentence stands in. -/
def raisedMaximum (naturalPerson : Bool) (consideration : NatCents) (gain : Option NatCents) : NatCents :=
  let greatest := (fine naturalPerson consideration).2
  match gain with
  | some g => if greatest < g then 2 * g else greatest
  | none => greatest

/-- The five million of a person are no ceiling for one who gained more from the breach. -/
theorem gain_lifts_the_ceiling (c g : NatCents) (h : euros 5000000 < g) : euros 5000000 < raisedMaximum true c (some g) := by
  have h1 : (fine true c).2 < g := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) h
  simp only [raisedMaximum, h1, ite_true]
  simp only [NatCents] at *
  omega

/-! ## Purchase of all shares by resolution of the company (art. 112-bis) -/

/-- Whether the procedure can be used on a day. `regulationApplies`: the Consob's regulation on it applies already. The regulation is due within twelve months
    of 29 April 2026. The term ends with 29 April 2027; that day itself is taken to be the first of the application, not the one after it.
    [DLGS:1998:58 art. 112-bis] «si applicano a decorrere dalla data di applicazione delle disposizioni di attuazione ivi previste e in ogni caso alla scadenza del
    termine previsto dal comma 5»
    [DLGS:2026:47 art. 11] «dagli articoli 112-bis, comma 7, e 133, comma 1-bis, che sono adottate entro dodici mesi a decorrere dalla medesima data» -/
def companySaleAvailable (regulationApplies : Bool) (day : Date) : Bool := regulationApplies || decide (⟨2027, 4, 29⟩ ≤ day)

structure CompanySale where
  price : NatCents
  cashOnly : Bool
  /-- Weighted average of the closing prices in the six months before the communication. -/
  average : NatCents
  /-- Highest price paid by the buyer or his partners in that time. -/
  highestPaid : NatCents
  /-- Binding and irrevocable proposal, the same for all holders of the same securities; a committee of independent directors agreed. -/
  proposalFits : Bool
  communicated : Date
  reportToConsob : Date
  reportPublished : Date
  assembly : Date
  /-- Authorizations that sector rules ask for are there, or none is needed. -/
  authorizationsThere : Bool
  /-- Capital represented in the extraordinary assembly, and in favour. -/
  represented : Nat
  inFavour : Nat
  /-- Among the shareholders present, other than the proposer, his partners, and a greatest shareholder with more than a tenth. -/
  othersPresent : Nat
  othersInFavour : Nat
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 112-bis] «il corrispettivo, esclusivamente in denaro, non puo' essere inferiore alla media ponderata dei prezzi di chiusura delle azioni nei
    sei mesi che precedono la comunicazione di cui al comma 3 o all'eventuale maggiore prezzo pagato» -/
def CompanySale.priceFits (c : CompanySale) : Bool := c.cashOnly && decide (max c.average c.highestPaid ≤ c.price)

/-- [DLGS:1998:58 art. 112-bis] «entro venti giorni dalla comunicazione di cui al comma 3, alla Consob», «Decorso il termine di quindici giorni dalla notifica, la
    relazione e' messa a disposizione del pubblico», «Tra la data della pubblicazione della relazione illustrativa e l'assemblea straordinaria non possono
    decorrere meno di trenta giorni.» -/
def CompanySale.timesFit (c : CompanySale) : Bool :=
  decide (c.reportToConsob ≤ plainExpiry c.communicated (.days 20)) && decide (c.reportToConsob.addDays 15 < c.reportPublished) &&
    decide (c.reportPublished.addDays 30 ≤ c.assembly)

/-- Both majorities. Reading adopted: the second counts the shares of the other shareholders present; the words on the majority of the members could also mean heads.
    [DLGS:1998:58 art. 112-bis] «con il voto favorevole di almeno tre quarti del capitale sociale rappresentato in assemblea. La deliberazione richiede, altresi', il voto
    favorevole della maggioranza dei soci dell'emittente, presenti in assemblea, diversi» -/
def CompanySale.resolved (c : CompanySale) : Bool :=
  decide (3 * c.represented ≤ 4 * c.inFavour) && decide (c.othersPresent < 2 * c.othersInFavour)

def CompanySale.stands (c : CompanySale) : Bool :=
  c.priceFits && c.proposalFits && c.timesFit && c.authorizationsThere && c.resolved

/-- However large the majority of the capital, a purchase that the other shareholders do not approve fails. -/
theorem others_can_stop_it (c : CompanySale) (h : 2 * c.othersInFavour ≤ c.othersPresent) : c.stands = false := by
  simp [CompanySale.stands, CompanySale.resolved, Nat.not_lt.mpr h]

/-- When the shares pass to the buyer: `registered` is the entry of the resolution in the register of enterprises, or the other day that the resolution sets.
    [DLGS:1998:58 art. 112-bis] «La deliberazione deve risultare da verbale redatto da un notaio», «Il trasferimento delle azioni ha effetto con l'iscrizione
    della deliberazione nel registro delle imprese o alla diversa data stabilita nella deliberazione stessa, previa comunicazione dell'avvenuto deposito del
    prezzo di acquisto presso una banca alla societa' emittente» -/
def sharesPass (c : CompanySale) (notarialMinutes registered priceDeposited companyTold : Bool) : Bool :=
  c.stands && notarialMinutes && registered && priceDeposited && companyTold

/-- Six months, not twelve as for a bid (`mayBidAgain`), after silence or denial. [DLGS:1998:58 art. 112-bis] «In caso di silenzio o di diniego, il potenziale
    acquirente non puo' presentare una proposta avente oggetto titoli del medesimo emittente nei successivi sei mesi.» -/
def mayProposeAgain (since day : Date) : Bool := decide (plainExpiry since (.months 6) < day)

/-- Restrictions that do not count in this procedure: voting limits in agreements between shareholders, and limits on transfer in articles and agreements.
    [DLGS:1998:58 art. 112-bis] «Le limitazioni al diritto di voto previste nei patti parasociali non hanno effetto nelle assemblee chiamate a deliberare ai sensi del comma
    5.», «Le limitazioni al trasferimento delle azioni previste nello statuto e nei patti parasociali non hanno effetto nei confronti dell'acquirente.» -/
def ignoredInCompanySale : Restriction → Bool
  | .votingLimitInAgreement | .transferLimitInArticles | .transferLimitInAgreement => true
  | _ => false

end ItalianLaw.Business.TakeoverBids
