import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Agreements of public bodies

Agreements that settle or replace an administrative act, and agreements between administrations (L. 7 August 1990, n. 241, artt. 11
and 15); when cooperation between contracting authorities stays outside the code of public contracts, and the contract by which a
bidder relies on the means of another firm (*avvalimento*) (D.Lgs. 31 March 2023, n. 36, artt. 7 and 104).

    COVERS L:1990:241 11, 15
    COVERS DLGS:2023:36 7, 104
    LEFT OUT L:1990:241 11: the calendar of meetings before the agreement (paragraph 1-bis)
    LEFT OUT DLGS:2023:36 7: award to in-house companies (paragraphs 2 and 3), and the artt. 7 of the annexes
    LEFT OUT DLGS:2023:36 95: the other grounds of exclusion; only the offers that come from one centre of decision are used (paragraph 1, letter d)
    LEFT OUT DLGS:2023:36 104: declarations and certificates of the auxiliary firm and how they are checked (paragraphs 4 to 6), clarifications (paragraph 12)
    LEFT OUT DLGS:2023:36 104: anti-mafia duties, controls while the contract runs, notices to the parties and to the authority (paragraphs 7 and 9)

Contracts awarded under the code are in `Public.PublicContractForm`. Where an article demands something without saying what follows if it is
missing, the functions say so and state no nullity.
-/

namespace ItalianLaw.Public.PublicAgreements

open ItalianLaw.Core

/-- What a defect does to the agreement. -/
inductive Status where
  | regular
  | void
  /-- A requirement is not met, but the article does not say what follows. -/
  | requirementMissing
  deriving DecidableEq, Repr

/-! ## Agreements with those concerned by an administrative act -/

/-- What the agreement does. -/
inductive Purpose where
  /-- It settles the discretionary content of the final act. -/
  | settlesContent
  /-- It takes the place of the act. -/
  | replacesAct
  deriving DecidableEq, Repr

structure ActAgreement where
  purpose : Purpose
  written : Bool
  /-- A law provides another form. -/
  otherFormByLaw : Bool
  /-- It states its reasons as an administrative act does. -/
  reasoned : Bool
  /-- It takes up observations and proposals made in the proceeding. -/
  followsProposals : Bool
  /-- The body competent for the act decided beforehand that the agreement be made. -/
  priorDecision : Bool
  /-- The controls foreseen for the act that it replaces have taken place. -/
  controlsPassed : Bool
  pursuesPublicInterest : Finding
  harmsThirdParties : Finding
  deriving DecidableEq, Repr

/-- Whether the chapter on participation, to which art. 11 belongs, applies to the proceeding at all.
    [L:1990:241 art. 13] «Le disposizioni contenute nel presente capo non si applicano nei confronti dell'attivita' della pubblica amministrazione diretta alla
    emanazione di atti normativi, amministrativi generali, di pianificazione e di programmazione, per i quali restano ferme le particolari norme che ne regolano
    la formazione. 2. Dette disposizioni non si applicano altresi' ai procedimenti tributari per i quali restano parimenti ferme le particolari norme che li
    regolano , nonche' ai procedimenti previsti dal decreto-legge 15 gennaio 1991, n. 8», «e dal decreto legislativo 29 marzo 1993, n. 119»
    (`listedProceeding`: one under those two acts) -/
def participationApplies (rulesGeneralActsOrPlanning taxProceeding listedProceeding : Bool) : Bool :=
  !rulesGeneralActsOrPlanning && !taxProceeding && !listedProceeding

/-- The status of the agreement; `none` while the public interest or the harm to others is unassessed and nothing else is missing. For an agreement
    made today: the duty to state reasons is in the text only since 28 November 2012.
    [L:1990:241 art. 11] «In accoglimento di osservazioni e proposte presentate a norma dell'articolo 10, l'amministrazione procedente puo' concludere, senza pregiudizio
    dei diritti dei terzi, e in ogni caso nel perseguimento del pubblico interesse, accordi con gli interessati al fine di determinare il contenuto discrezionale del
    provvedimento finale ovvero in sostituzione di questo.» «Gli accordi di cui al presente articolo debbono essere stipulati, a pena di nullita' per atto scritto,
    salvo che la legge disponga altrimenti.» «Gli accordi di cui al presente articolo devono essere motivati ai sensi dell'articolo 3.» «Gli accordi sostitutivi di
    provvedimenti sono soggetti ai medesimi controlli previsti per questi ultimi.» «la stipulazione dell'accordo e' preceduta da una determinazione dell'organo che
    sarebbe competente per l'adozione del provvedimento» -/
def ActAgreement.status (a : ActAgreement) : Option Status :=
  if !a.written && !a.otherFormByLaw then some .void
  else if !(a.reasoned && a.followsProposals && a.priorDecision && (a.purpose == .settlesContent || a.controlsPassed)) then
    some .requirementMissing
  else match a.pursuesPublicInterest, a.harmsThirdParties with
    | .denied, _ | _, .established => some .requirementMissing
    | .established, .denied => some .regular
    | _, _ => none

/-- Only the form is a ground of nullity named by the article. -/
theorem void_only_for_form (a : ActAgreement) : a.status = some .void ↔ a.written = false ∧ a.otherFormByLaw = false := by
  obtain ⟨p, w, o, r, f, d, c, i, h⟩ := a
  cases w <;> cases o <;> simp [ActAgreement.status] <;> split <;> (try split) <;> simp

/-- Whether the rules of the Civil Code on obligations and contracts reach the agreement; compatibility is for the court.
    [L:1990:241 art. 11] «Ad essi si applicano, ove non diversamente previsto, i principi del codice civile in materia di obbligazioni e contratti in quanto
    compatibili.» -/
def civilCodeApplies (otherwiseProvided : Bool) (compatible : Finding) : Option Bool :=
  if otherwiseProvided then some false else compatible.decide true false

/-- Whether the administration may withdraw from an agreement under art. 11. The article gives this power to nobody else, and does not say whether a clause may
    exclude it. [L:1990:241 art. 11] «Per sopravvenuti motivi di pubblico interesse l'amministrazione recede unilateralmente dall'accordo» -/
def administrationMayWithdraw (newReasonsOfPublicInterest : Finding) : Option Bool := newReasonsOfPublicInterest.decide true false

/-- Whether it then owes an indemnity: if the private party has suffered harm. The amount is not fixed, nor is it said whether the right can be given up beforehand.
    [L:1990:241 art. 11] «salvo l'obbligo di provvedere alla liquidazione di un indennizzo in relazione agli eventuali pregiudizi verificatisi in danno del privato» -/
def indemnityOwed (harmToPrivateParty : Finding) : Option Bool := harmToPrivateParty.decide true false

/-! ## Agreements between administrations -/

/-- How the agreement is signed. -/
inductive Signature where
  | byHand
  /-- An electronic signature that is neither advanced nor qualified. -/
  | simpleElectronic
  | advanced
  | qualified
  | digital
  deriving DecidableEq, Repr

/-- [L:1990:241 art. 15] «sono sottoscritti con firma digitale», «con firma elettronica avanzata», «ovvero con altra firma elettronica qualificata» -/
def Signature.accepted : Signature → Bool
  | .advanced | .qualified | .digital => true
  | .byHand | .simpleElectronic => false

/-- [L:1990:241 art. 15] «A fare data dal 30 giugno 2014» -/
def electronicFrom : Date := ⟨2014, 6, 30⟩

structure JointAgreement where
  /-- All parties are public administrations. -/
  onlyAdministrations : Bool
  /-- It regulates activities of common interest, to be carried on together. -/
  commonInterest : Finding
  written : Bool
  reasoned : Bool
  signature : Signature
  signedOn : Date
  /-- Programme for the safety of school buildings under the CIPE resolutions 32/2010 and 6/2012. -/
  schoolProgramme : Bool
  deriving DecidableEq, Repr

/-- Whether the agreement is void for the way it is signed. For earlier days the notes keep agreements signed otherwise valid, and those on schools could still be signed by
    hand on the first day.
    [L:1990:241 art. 15] «A fare data dal 30 giugno 2014 gli accordi di cui al comma 1 sono sottoscritti con firma digitale», «pena la nullita' degli stessi», «in deroga a quanto
    disposto dall'articolo 15, comma 2-bis, della legge 7 agosto 1990, n. 241, possono essere sottoscritte in forma olografa fino al 30 giugno 2014», «sono validi gli accordi di cui
    al presente articolo, comma 2-bis, non stipulati in modalita' elettronica a far data dal 1° gennaio 2013 e fino alla data in cui la stipula in modalita' elettronica diventa
    obbligatoria» -/
def JointAgreement.voidForSignature (a : JointAgreement) : Bool :=
  !a.signature.accepted && decide (electronicFrom ≤ a.signedOn) &&
    !(a.schoolProgramme && a.signature == .byHand && decide (a.signedOn ≤ electronicFrom))

/-- The status of the agreement as one under art. 15; outer `none` if a party is no administration, since the article is then not the one that governs it, or while the common
    interest is unassessed. The rules of art. 11 on writing and reasons hold as far as applicable; reading adopted: both can be applied here (reasons only since
    28 November 2012; enter earlier agreements as `reasoned`). The controls of art. 11(3) are
    for agreements that replace an act and are left to the caller.
    [L:1990:241 art. 15] «le amministrazioni pubbliche possono sempre concludere tra loro accordi per disciplinare lo svolgimento in collaborazione di attivita' di interesse comune. 2.
    Per detti accordi si osservano, in quanto applicabili, le disposizioni previste dall'articolo 11, commi 2 e 3.»
    [L:1990:241 art. 11] «a pena di nullita' per atto scritto, salvo che la legge disponga altrimenti» -/
def JointAgreement.status (a : JointAgreement) : Option Status :=
  if !a.onlyAdministrations then none
  else if !a.written || a.voidForSignature then some .void
  else if !a.reasoned then some .requirementMissing
  else a.commonInterest.decide .regular .requirementMissing

/-- Since July 2014 a signature by hand always makes the agreement void, however clear the common interest. -/
theorem signed_by_hand_is_void (a : JointAgreement) (hp : a.onlyAdministrations = true) (hs : a.signature = .byHand)
    (hd : electronicFrom < a.signedOn) : a.status = some .void := by
  have h1 : electronicFrom ≤ a.signedOn := Date.le_of_lt hd
  have h2 : ¬ a.signedOn ≤ electronicFrom := fun k => absurd (Date.lt_of_lt_of_le hd k) (Int.lt_irrefl _)
  simp [JointAgreement.status, JointAgreement.voidForSignature, Signature.accepted, hp, hs, h1, h2]

/-- Withdrawal for new reasons of public interest, by kind of agreement; `none` where the law read here says nothing. Art. 15 takes over paragraphs 2 and 3 of art. 11, not
    paragraph 4, so that an administration that wants a way out must look to the agreement itself or to the principles of the Civil Code.
    [L:1990:241 art. 15] «le disposizioni previste dall'articolo 11, commi 2 e 3» -/
def withdrawalRule (betweenAdministrations : Bool) (newReasons : Finding) : Option Bool :=
  if betweenAdministrations then none else administrationMayWithdraw newReasons

/-- FINDING: the power to withdraw for new reasons of public interest is given against private parties, with an indemnity, but not against another administration, for which
    the act refers only to form, reasons, civil law and controls. -/
theorem no_statutory_withdrawal_between_administrations (f : Finding) :
    withdrawalRule true f = none ∧ withdrawalRule false .established = some true := ⟨rfl, rfl⟩

/-! ## Cooperation outside the code of public contracts -/

/-- Cooperation between contracting authorities. -/
structure Cooperation where
  /-- Only contracting authorities or granting bodies take part. -/
  onlyAuthorities : Bool
  aimsAtCommonInterest : Finding
  /-- All parties really share in the tasks of the common activity, in a spirit of cooperation alone. -/
  allTakePart : Finding
  /-- One performance is exchanged for the other. -/
  exchangeOfPerformances : Finding
  /-- The activities converge on the common interest. -/
  convergence : Finding
  /-- It serves the institutional task of one party only. -/
  servesOnePartyOnly : Finding
  /-- Share of the activities concerned that the parties carry on in the open market, in basis points. -/
  marketShare : BasisPoints
  deriving DecidableEq, Repr

/-- The other answer to the same question. -/
def negated : Finding → Finding
  | .established => .denied
  | .denied => .established
  | .unassessed => .unassessed

/-- What must all be established. -/
def Cooperation.findings (c : Cooperation) : List Finding :=
  [c.aimsAtCommonInterest, c.allTakePart, negated c.exchangeOfPerformances, c.convergence, negated c.servesOnePartyOnly]

/-- Whether the cooperation is outside the code; `none` while a condition is unassessed and none has failed. `some false` means only that this paragraph does not take it out; the
    code still applies only to what is a contract under its art. 13.
    [DLGS:2023:36 art. 7] «La cooperazione tra stazioni appaltanti o enti concedenti volta al perseguimento di obiettivi di interesse comune non rientra nell'ambito di applicazione del
    codice quando concorrono tutte le seguenti condizioni: a) interviene esclusivamente tra due o piu' stazioni appaltanti o enti concedenti, anche con competenze diverse; b) garantisce la
    effettiva partecipazione di tutte le parti allo svolgimento di compiti funzionali all'attivita' di interesse comune, in un'ottica esclusivamente collaborativa e senza alcun rapporto
    sinallagmatico tra prestazioni; c) determina una convergenza sinergica su attivita' di interesse comune, pur nella eventuale diversita' del fine perseguito da ciascuna amministrazione,
    purche' l'accordo non tenda a realizzare la missione istituzionale di una sola delle amministrazioni aderenti; d) le stazioni appaltanti o gli enti concedenti partecipanti svolgono sul
    mercato aperto meno del 20 per cento delle attivita' interessate dalla cooperazione.» -/
def Cooperation.outsideCode (c : Cooperation) : Option Bool :=
  if !c.onlyAuthorities || decide (2000 ≤ c.marketShare) || c.findings.any (· == .denied) then some false
  else if c.findings.all (· == .established) then some true
  else none

/-- Exactly a fifth in the open market is already too much. -/
theorem a_fifth_is_too_much (c : Cooperation) (h : 2000 ≤ c.marketShare) : c.outsideCode = some false := by
  simp [Cooperation.outsideCode, h]

/-- Where one performance is exchanged for the other this paragraph does not take the agreement out of the code, whatever else is shown. -/
theorem exchange_brings_back (c : Cooperation) (h : c.exchangeOfPerformances = .established) : c.outsideCode = some false := by
  have : c.findings.any (· == .denied) = true := by simp [Cooperation.findings, negated, h]
  simp [Cooperation.outsideCode, this]

/-- The two questions are apart: an agreement that is regular under art. 15 of L. 241/1990 may still not be taken out of the code of contracts. -/
theorem regular_agreement_may_need_tender :
    ∃ (a : JointAgreement) (c : Cooperation), a.status = some .regular ∧ c.outsideCode = some false :=
  ⟨⟨true, .established, true, true, .digital, ⟨2026, 1, 15⟩, false⟩,
    ⟨true, .established, .established, .established, .established, .denied, 0⟩, by decide, by decide⟩

/-! ## Relying on the means of another firm -/

/-- Why the bidder relies on another firm. -/
inductive Reliance where
  /-- To reach a requirement for taking part. -/
  | requirement
  /-- To improve the offer. -/
  | betterOffer
  deriving DecidableEq, Repr

/-- The contract between the bidder and the auxiliary firm. -/
structure RelianceContract where
  written : Bool
  /-- The means made available are named one by one. -/
  meansSpecified : Bool
  /-- They are promised for the whole time of the public contract. -/
  wholeDuration : Bool
  paid : Bool
  /-- The contract answers an interest of the auxiliary firm too. -/
  auxiliaryInterested : Finding
  /-- It is to supply the enrolment in the national register of environmental managers. -/
  forEnvironmentalRegister : Bool
  deriving DecidableEq, Repr

/-- Whether the contract is void; `none` if the text does not decide. Certain is the nullity of one that is not in writing. The threat of nullity stands between the written form and
    the specific indication of the means; whether it reaches the second too the order of the words leaves open.
    [DLGS:2023:36 art. 104] «Il contratto di avvalimento e' concluso in forma scritta a pena di nullita' con indicazione specifica delle risorse messe a disposizione dell'operatore
    economico.» -/
def RelianceContract.void (c : RelianceContract) : Option Bool :=
  if !c.written then some true else if c.meansSpecified then some false else none

/-- Whether the contract may be free of charge. The word *normalmente* leaves it open what a free contract without such an interest is worth: `none`.
    [DLGS:2023:36 art. 104] «Il contratto di avvalimento e' normalmente oneroso, salvo che risponda anche a un interesse dell'impresa ausiliaria, e puo' essere concluso a prescindere
    dalla natura giuridica dei legami tra le parti.» -/
def RelianceContract.priceInOrder (c : RelianceContract) : Option Bool :=
  if c.paid || c.auxiliaryInterested.isEstablished then some true else none

/-- Whether the contract can serve its purpose in the tender. [DLGS:2023:36 art. 104] «si obbligano a mettere a disposizione di un operatore economico che concorre in una procedura di gara
    dotazioni tecniche e risorse umane e strumentali per tutta la durata dell'appalto» and «L'avvalimento non e' ammesso per soddisfare il requisito dell'iscrizione all'Albo nazionale dei
    gestori ambientali» -/
def RelianceContract.usable (c : RelianceContract) : Option Bool :=
  if !c.wholeDuration || c.forEnvironmentalRegister then some false else c.void.map (!·)

/-- An oral contract is of no use, and neither is one for part of the time. -/
theorem oral_or_partial_unusable (c : RelianceContract) (h : c.written = false ∨ c.wholeDuration = false) :
    c.usable = some false := by
  rcases h with h | h
  · simp [RelianceContract.usable, RelianceContract.void, h]
  · simp [RelianceContract.usable, h]

inductive PublicContract where
  | works (amount : NatCents)
  | servicesOrSupplies
  deriving DecidableEq, Repr

/-- Whether the means lent must be those that would have given the bidder the qualification asked for. For smaller works the paragraph says nothing.
    [DLGS:2023:36 art. 104] «Qualora il contratto di avvalimento sia concluso per acquisire un requisito necessario alla partecipazione a una procedura di aggiudicazione di un appalto di
    lavori di importo pari o superiore a euro 150.000, o di un appalto di servizi e forniture, esso ha per oggetto le dotazioni tecniche e le risorse che avrebbero consentito
    all'operatore economico di ottenere l'attestazione di qualificazione richiesta.» -/
def meansMustQualify (r : Reliance) : PublicContract → Bool
  | .works amount => r == .requirement && decide (euros 150000 ≤ amount)
  | .servicesOrSupplies => r == .requirement

inductive Performer where
  | bidder | auxiliary
  deriving DecidableEq, Repr

/-- Who carries out the contract; `licenceOrTitle`: the auxiliary firm lends an authorization or a title of study or profession that the tender or the work requires. In that case the
    rules on subcontracting apply. [DLGS:2023:36 art. 104] «Qualora il contratto di avvalimento sia stipulato con impresa ausiliaria in possesso di autorizzazione o altro titolo abilitativo
    richiesto per la partecipazione alla procedura di aggiudicazione ai sensi dell'articolo 100, comma 3, o con un soggetto in possesso di titoli di studio o professionali necessari
    all'esecuzione della prestazione oggetto dell'appalto, i lavori o i servizi sono eseguiti direttamente dall'impresa ausiliaria. Si applicano le disposizioni in materia di subappalto.» «Il
    contratto e' in ogni caso eseguito dall'impresa che partecipa alla gara, alla quale e' rilasciato il certificato di esecuzione, salvo quanto previsto dal comma 3.» -/
def performer (licenceOrTitle : Bool) : Performer := if licenceOrTitle then .auxiliary else .bidder

/-- Who answers to the contracting authority, whoever carries out the work: both, each for the whole. An agreement between the two firms is no exception that the article names.
    [DLGS:2023:36 art. 104] «L'operatore economico e l'impresa ausiliaria sono responsabili in solido nei confronti della stazione appaltante in relazione alle prestazioni oggetto del
    contratto.» -/
def answersToAuthority : Performer → Bool
  | .bidder | .auxiliary => true

/-- Whether the bidder and the auxiliary firm may both take part in the same tender. The ban of art. 104, from which only proof of independence frees, is for reliance that improves the
    offer. Whatever the reliance is for, both are excluded where strong signs show that the offers come from one centre of decision because of agreements between bidders
    (`offersFromOneCentre`). `none` while what matters is unassessed.
    [DLGS:2023:36 art. 95] «sussistere rilevanti indizi tali da far ritenere che le offerte degli operatori economici siano imputabili ad un unico centro decisionale a cagione di accordi
    intercorsi con altri operatori economici partecipanti alla stessa gara»
    [DLGS:2023:36 art. 104] «Nei soli casi in cui l'avvalimento sia finalizzato a migliorare l'offerta, non e' consentito che partecipino alla medesima gara l'impresa ausiliaria e quella che
    si avvale delle risorse da essa messe a disposizione, salvo che la prima non dimostri in concreto e con adeguato supporto documentale, in sede di presentazione della propria domanda, che non
    sussistono collegamenti tali da ricondurre entrambe le imprese ad uno stesso centro decisionale.» -/
def bothMayBid (r : Reliance) (independenceShown offersFromOneCentre : Finding) : Option Bool :=
  if offersFromOneCentre = .established ∨ (r = .betterOffer ∧ independenceShown = .denied) then some false
  else if offersFromOneCentre = .denied ∧ (r = .requirement ∨ independenceShown = .established) then some true
  else none

/-- What the bidder must attach. [DLGS:2023:36 art. 104] «L'operatore economico allega alla domanda di partecipazione il contratto di avvalimento in originale o copia autentica, specificando se
    intende avvalersi delle risorse altrui per acquisire un requisito di partecipazione o per migliorare la propria offerta, e allega, nel caso di cui al comma 2, la certificazione rilasciata
    dalla SOA» -/
structure Attachments where
  contractOriginalOrCertifiedCopy : Bool
  purposeStated : Bool
  soaCertificate : Bool
  deriving DecidableEq, Repr

def Attachments.complete (a : Attachments) (r : Reliance) (p : PublicContract) : Bool :=
  a.contractOriginalOrCertifiedCopy && a.purposeStated && (a.soaCertificate || !meansMustQualify r p)

/-- After false statements of the auxiliary firm: whether the bidder stays in the tender by naming another suitable one. `daysGiven`: days that the authority has set, at most ten.
    `none` if it has set more. [DLGS:2023:36 art. 104] «In caso di dichiarazioni mendaci», «la stazione appaltante assegna all'operatore economico concorrente un termine, non superiore a dieci giorni, per
    indicare un'altra impresa ausiliaria idonea, purche' la sostituzione dell'impresa ausiliaria non conduca a una modifica sostanziale dell'offerta dell'operatore economico. Nel caso di mancato
    rispetto del termine assegnato, la stazione appaltante esclude l'operatore economico.» «fermo restando l'applicazione dell'articolo 96, comma 15, nei confronti dei sottoscrittori» -/
def staysAfterReplacement (assigned : Date) (daysGiven : Nat) (named : Option Date) (suitable changesOffer : Bool) : Option Bool :=
  if 10 < daysGiven then none
  else some (match named with
    | none => false
    | some d => decide (d ≤ plainExpiry assigned (.days daysGiven)) && suitable && !changesOffer)

/-- Whether the authority lets the bidder replace a firm that lacks a requirement or for which there is a ground of exclusion, without false statements; no time is set for it.
    [DLGS:2023:36 art. 104] «La stazione appaltante consente all'operatore economico di sostituire i soggetti che non soddisfano un pertinente criterio di selezione o per i quali sussistono motivi di
    esclusione.» -/
def replacementAllowed (lacksCriterion groundOfExclusion : Bool) : Bool := lacksCriterion || groundOfExclusion

/-- Whether a task may be left to the auxiliary firm: not an essential one that the documents of the tender reserve to the bidder. They may do so for works, services, and laying or
    installation within a supply; for a mere supply the paragraph gives no such power, so that `reservedInDocuments` is then to be `false`.
    [DLGS:2023:36 art. 104] «le stazioni appaltanti possono prevedere nei documenti di gara che taluni compiti essenziali», «siano direttamente svolti dall'offerente o, nel caso di un'offerta presentata
    da un raggruppamento di operatori economici, da un partecipante al raggruppamento» -/
def taskMayBeLent (essential reservedInDocuments : Bool) : Bool := !(essential && reservedInDocuments)

/-- Independence must be proven only where the means lent improve the offer; for a requirement it is enough that no strong signs of a common centre are found. Where they are, neither
    kind of reliance helps. -/
theorem independence_proven_only_for_better_offer (r : Reliance) (i : Finding) :
    bothMayBid .requirement .denied .denied = some true ∧ bothMayBid .betterOffer .denied .denied = some false ∧
    bothMayBid r i .established = some false := by
  refine ⟨rfl, rfl, ?_⟩
  simp [bothMayBid]

end ItalianLaw.Public.PublicAgreements
