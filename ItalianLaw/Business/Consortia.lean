import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Civil.ContractForm

/-!
# Consortia and network contracts

Agreements between enterprises that stay independent: the consortium (artt. 2602-2620 of the Civil Code) and the network
contract (*contratto di rete*, art. 3 of D.L. 5/2009, paragraphs 4-ter and following).

    COVERS RD:1942:262 2602-2620
    COVERS DL:2009:5 3-3
    LEFT OUT RD:1942:262 2605, 2608, 2613: inspections, liability of those in charge as under a mandate, and who can be sued
    LEFT OUT RD:1942:262 2616, 2617: compulsory consortia, set up by the authority
    LEFT OUT RD:1942:262 2619: supervision by the authority
    LEFT OUT DL:2009:5 3-bis: not on network contracts
    LEFT OUT DL:2009:5 3: paragraphs 1 to 4-bis, 4-ter.1, 4-ter.2, 4-quinquies and 4-septies: districts, public finance and procedures

Special and general law. The network rules are special for contracts under D.L. 5/2009; they take over from the consortium
only artt. 2614, 2615(2) and 2615-bis(3). The use of workers inside a network (secondment) is in `Labour/LabourSupply.lean`,
where `networkHasEffect` says the same as `networkEffectFrom` here. Ban on competition between enterprises:
`Business/NonCompetition.lean`. A consortium in the form of a company follows the rules of that form (`Business/Companies.lean`).
-/

namespace ItalianLaw.Business.Consortia

open ItalianLaw.Core
open ItalianLaw.Civil.ContractForm (Form)

/-! ## The contract of consortium -/

/-- Whether the agreement is a consortium.
    [RD:1942:262 art. 2602] «Con il contratto di consorzio piu' imprenditori istituiscono un'organizzazione comune per la disciplina o per
    lo svolgimento di determinate fasi delle rispettive imprese.» «salve le diverse disposizioni delle leggi speciali» -/
def isConsortium (entrepreneurs : Nat) (commonOrganisation forPhasesOfTheirEnterprises : Bool) : Bool :=
  decide (2 ≤ entrepreneurs) && commonOrganisation && forPhasesOfTheirEnterprises

/-- Whether the contract, or a change of it, is void for want of form.
    [RD:1942:262 art. 2603] «Il contratto deve essere fatto per iscritto sotto pena di nullita'.»
    [RD:1942:262 art. 2607] «Le modificazioni devono essere fatte per iscritto sotto pena di nullita'.» -/
def voidForForm (f : Form) : Bool := f = .oral

inductive Item where
  | objectAndDuration | office | dutiesAndContributions | organs | admission | withdrawalAndExclusion | sanctions
  | quotas
  deriving DecidableEq, Repr

/-- What the contract must state. `hasOffice`: an office is set up. `limitsProduction`: the object is to share out
    production or trade. The article joins nullity to the writing only; what a missing item means is not said, but for the
    duration see `endOfTerm`.
    [RD:1942:262 art. 2603] «Esso deve indicare: 1) l'oggetto e la durata del consorzio; 2) la sede dell'ufficio eventualmente costituito;
    3) gli obblighi assunti e i contributi dovuti dai consorziati; 4) le attribuzioni e i poteri degli organi consortili anche in
    ordine alla rappresentanza in giudizio; 5) le condizioni di ammissione di nuovi consorziati; 6) i casi di recesso e di
    esclusione; 7) le sanzioni per l'inadempimento degli obblighi dei consorziati. Se il consorzio ha per oggetto il contingentamento
    della produzione o degli scambi, il contratto deve inoltre stabilire le quote dei singoli consorziati o i criteri per la
    determinazione di esse.» -/
def required (hasOffice limitsProduction : Bool) : List Item :=
  [.objectAndDuration, .dutiesAndContributions, .organs, .admission, .withdrawalAndExclusion, .sanctions]
    ++ (if hasOffice then [.office] else []) ++ (if limitsProduction then [.quotas] else [])

def missing (hasOffice limitsProduction : Bool) (stated : List Item) : List Item :=
  (required hasOffice limitsProduction).filter (!stated.contains ·)

/-- Duration in years. The article sets no longest term.
    [RD:1942:262 art. 2604] «In mancanza di determinazione della durata del contratto, questo e' valido per dieci anni.» -/
def durationYears (agreed : Option Nat) : Nat := agreed.getD 10

def endOfTerm (start : Date) (agreed : Option Nat) : Date := plainExpiry start (.years (durationYears agreed))

/-- A longer agreed term is not cut to ten years. -/
theorem agreed_term_stands (n : Nat) : durationYears (some n) = n ∧ durationYears none = 10 := ⟨rfl, rfl⟩

/-- Whether a contract that needs it has the approval of the authority.
    [RD:1942:262 art. 2618] «se sono tali da influire sul mercato generale dei beni in essi contemplati, sono soggetti ad approvazione da
    parte dell'autorita' governativa»
    [RD:1942:262 art. 2620] «L'autorita' governativa puo' sempre disporre lo scioglimento della societa', quando la costituzione di questa
    non abbia avuto l'approvazione prevista nell'art. 2618.» For a contract without approval no consequence is named. -/
def approvalInOrder (influencesGeneralMarket : Finding) (approved : Bool) : Option Bool :=
  if approved then some true else influencesGeneralMarket.decide false true

/-! ## Decisions, changes, challenge -/

/-- Whether a decision to carry out the object is taken: by heads, all members counted, not only those present. `ownRule`: the
    result under another rule of the contract.
    [RD:1942:262 art. 2606] «Se il contratto non dispone diversamente, le deliberazioni relative all'attuazione dell'oggetto del consorzio
    sono prese col voto favorevole della maggioranza dei consorziati.» -/
def decisionTaken (ownRule : Option Bool) (members inFavour : Nat) : Bool :=
  ownRule.getD (decide (members < 2 * inFavour))

/-- Whether the contract is changed.
    [RD:1942:262 art. 2607] «Il contratto, se non e' diversamente convenuto, non puo' essere modificato senza il consenso di tutti i
    consorziati.» -/
def contractChanged (ownRule : Option Bool) (members inFavour : Nat) (f : Form) : Bool :=
  !voidForForm f && ownRule.getD (decide (members ≤ inFavour))

/-- A clause may lower the majority for changes, but not dispense with the writing. -/
theorem change_needs_writing (r : Option Bool) (m f : Nat) : contractChanged r m f .oral = false := rfl

/-- Among members who are at least one, whoever can change the contract can take any other decision. -/
theorem change_implies_decision (m k : Nat) (f : Form) (h : 0 < m) (c : contractChanged none m k f = true) :
    decisionTaken none m k = true := by
  simp only [contractChanged, decisionTaken, Option.getD_none, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- Last day to challenge a decision that was not taken as this article or the contract asks. For a member who was present the article does not name the
    first day, so it is given by the caller; for one who was absent it is the communication or, for a decision that has to be
    registered, the registration (`registered`; `none`: it need not be registered).
    [RD:1942:262 art. 2606] «possono essere impugnate davanti all'autorita' giudiziaria entro trenta giorni. Per i consorziati assenti il
    termine decorre dalla comunicazione o, se si tratta di deliberazione soggetta ad iscrizione, dalla data di questa.» -/
def challengeBy (from' : Date) : Date := plainExpiry from' (.days 30)
def absentCountsFrom (communicated : Date) (registered : Option Date) : Date := registered.getD communicated

/-- Whether the decision of a third person on the quotas can be challenged in court on this day.
    [RD:1942:262 art. 2603] «le decisioni di queste possono essere impugnate innanzi all'autorita' giudiziaria, se sono manifestamente
    inique od erronee, entro trenta giorni dalla notizia» -/
def quotaDecisionOpen (manifestlyUnfairOrWrong : Finding) (learned today : Date) : Option Bool :=
  if (plainExpiry learned (.days 30)).toEpochDays < today.toEpochDays then some false
  else manifestlyUnfairOrWrong.decide true false

/-! ## Members who come and go -/

/-- Quota of a member after another has left, as a fraction (numerator, denominator); quotas are weights that add up to `total`.
    [RD:1942:262 art. 2609] «Nei casi di recesso e di esclusione previsti dal contratto, la quota di partecipazione del consorziato
    receduto o escluso si accresce proporzionalmente a quelle degli altri.» -/
def quotaAfter (own leaving total : Nat) : Nat × Nat := (own, total - leaving)

/-- Nobody loses by the exit of another, compared by cross-multiplication with his old quota `own / total`. -/
theorem quota_never_falls (own leaving total : Nat) :
    own * (quotaAfter own leaving total).2 ≤ (quotaAfter own leaving total).1 * total :=
  Nat.mul_le_mul_left own (Nat.sub_le total leaving)

/-- The quotas of those who stay make up the whole again. -/
theorem quotas_fill_up (a b leaving : Nat) :
    (quotaAfter a leaving (a + b + leaving)).1 + (quotaAfter b leaving (a + b + leaving)).1 =
      (quotaAfter a leaving (a + b + leaving)).2 := by
  simp [quotaAfter]

/-- Whether the mandate given for the purposes of the consortium still binds a member who has left.
    [RD:1942:262 art. 2609] «ancorche' dato con unico atto, cessa nei confronti del consorziato receduto o escluso» -/
def mandateBinds (hasLeft : Bool) : Bool := !hasLeft

/-- Whether whoever acquires the business of a member takes his place.
    [RD:1942:262 art. 2610] «Salvo patto contrario, in caso di trasferimento a qualunque titolo dell'azienda l'acquirente subentra nel
    contratto di consorzio.» -/
def acquirerEnters (contraryPact : Bool) : Bool := !contraryPact

/-- Whether the others may exclude the acquirer on this day.
    [RD:1942:262 art. 2610] «se sussiste una giusta causa, in caso di trasferimento dell'azienda per atto fra vivi, gli altri consorziati
    possono deliberare, entro un mese dalla notizia dell'avvenuto trasferimento, l'esclusione dell'acquirente dal consorzio» -/
def mayExcludeAcquirer (betweenLiving : Bool) (justCause : Finding) (learned today : Date) : Option Bool :=
  if !betweenLiving || decide ((plainExpiry learned (.months 1)).toEpochDays < today.toEpochDays) then some false
  else justCause.decide true false

/-- An heir who takes over the business cannot be excluded in this way, whatever the cause. -/
theorem heir_not_excluded (c : Finding) (l t : Date) : mayExcludeAcquirer false c l t = some false := rfl

inductive Ending where
  | termOver | objectReachedOrImpossible | unanimousWill
  /-- Majority under art. 2606. -/
  | majority (justCause : Finding)
  | authority | causeInContract
  deriving DecidableEq, Repr

/-- Whether the event ends the contract.
    [RD:1942:262 art. 2611] «1) per il decorso del tempo stabilito per la sua durata; 2) per il conseguimento dell'oggetto o per
    l'impossibilita' di conseguirlo; 3) per volonta' unanime dei consorziati; 4) per deliberazione dei consorziati, presa a norma
    dell'art. 2606, se sussiste una giusta causa; 5) per provvedimento dell'autorita' governativa, nei casi ammessi dalla legge; 6)
    per le altre cause previste nel contratto» -/
def ends : Ending → Option Bool
  | .majority c => c.decide true false
  | _ => some true

/-! ## Consortia that deal with third parties -/

/-- Last day to file the extract of the contract, if an office is to deal with third parties.
    [RD:1942:262 art. 2612] «Se il contratto prevede l'istituzione di un ufficio destinato a svolgere un'attivita' con i terzi, un estratto
    del contratto deve, a cura degli amministratori, entro trenta giorni dalla stipulazione, essere depositato per l'iscrizione» -/
def fileExtractBy (officeForThirdParties : Bool) (signed : Date) : Option Date :=
  if officeForThirdParties then some (plainExpiry signed (.days 30)) else none

/-- Last day to file the yearly statement of assets.
    [RD:1942:262 art. 2615-bis] «Entro due mesi dalla chiusura dell'esercizio annuale»
    The same term binds the common organ of a network that is a legal subject:
    [DL:2009:5 art. 3] «entro due mesi dalla chiusura dell'esercizio annuale l'organo comune redige una situazione patrimoniale» -/
def fileStatementBy (yearClosed : Date) : Date := plainExpiry yearClosed (.months 2)

/-- Whether a member may ask for the division of the fund, or a private creditor of his may reach it.
    [RD:1942:262 art. 2614] «Per la durata del consorzio i consorziati non possono chiedere la divisione del fondo, e i creditori particolari
    dei consorziati non possono far valere i loro diritti sul fondo medesimo.» -/
def fundOpenTo (consortiumLasts : Bool) : Bool := !consortiumLasts

inductive Obligation where
  /-- Taken on in the name of the consortium by its representatives. -/
  | inNameOfConsortium
  /-- Taken on by its organs on behalf of single members. -/
  | onBehalfOfMember
  deriving DecidableEq, Repr

inductive Debtor where
  | fund
  /-- The member on whose behalf the organ acted. -/
  | memberConcerned
  | otherMember
  deriving DecidableEq, Repr

/-- Who answers to the third party.
    [RD:1942:262 art. 2615] «Per le obbligazioni assunte in nome del consorzio dalle persone che ne hanno la rappresentanza, i terzi possono
    far valere i loro diritti esclusivamente sul fondo consortile. Per le obbligazioni assunte dagli organi del consorzio per conto
    dei singoli consorziati rispondono questi ultimi solidalmente col fondo consortile.» -/
def answers : Obligation → Debtor → Bool
  | _, .fund => true
  | .onBehalfOfMember, .memberConcerned => true
  | _, _ => false

/-- The words in which the organ acts decide whether a member answers with his own assets. -/
theorem in_whose_name (o : Obligation) : answers o .memberConcerned = true ↔ o = .onBehalfOfMember := by
  cases o <;> simp [answers]

/-- Part of another member in the debt of one who is insolvent, in whole cents rounded down. `quotas`: sum of all quotas among
    whom it is shared.
    [RD:1942:262 art. 2615] «In caso d'insolvenza nei rapporti tra i consorziati il debito dell'insolvente si ripartisce tra tutti in
    proporzione delle quote.» -/
def shareOfInsolvent (debt : NatCents) (own quotas : Nat) : NatCents := debt * own / quotas

/-- Company of which kinds may have the purpose of a consortium.
    [RD:1942:262 art. 2615-ter] «Le societa' previste nei capi III e seguenti del titolo V possono assumere come oggetto sociale gli scopi
    indicati nell'articolo 2602.» -/
inductive CompanyKind where
  /-- *Societa' semplice*, chapter II. -/
  | simplePartnership
  | chapterThreeOrLater
  deriving DecidableEq, Repr

def mayBeConsortiumCompany : CompanyKind → Bool
  | .simplePartnership => false
  | .chapterThreeOrLater => true

/-- Whether its members owe contributions in money beyond their shares.
    [RD:1942:262 art. 2615-ter] «In tal caso l'atto costitutivo puo' stabilire l'obbligo dei soci di versare contributi in denaro.» -/
def moneyContributionsOwed (clauseInDeed : Bool) : Bool := clauseInDeed

/-! ## Network contracts -/

/-- How the contract was signed. -/
inductive Signature where
  | publicDeed | authenticated
  /-- Signed digitally under art. 24 of the code on digital administration (D.Lgs. 82/2005). -/
  | digital24
  /-- Signed digitally with authentication under art. 25 of that code. -/
  | digital25
  | plainWriting | oral
  deriving DecidableEq, Repr

/-- Whether the form serves for the registration of the contract.
    [DL:2009:5 art. 3] «Ai fini degli adempimenti pubblicitari di cui al comma 4-quater, il contratto deve essere redatto per atto pubblico o
    per scrittura privata autenticata, ovvero per atto firmato digitalmente a norma degli articoli 24 o 25 del codice di cui al decreto
    legislativo 7 marzo 2005, n. 82»
    Not modelled: farming networks, which [DL:2009:5 art. 3] «puo' essere sottoscritto dalle parti con l'assistenza di una o piu'
    organizzazioni professionali agricole», and the networks for employment of the years 2020 and 2021, signed
    [DL:2009:5 art. 3] «in deroga a quanto previsto dal comma 4-ter», «ai sensi dell'articolo 24 del codice dell'amministrazione digitale». -/
def mayBeRegistered : Signature → Bool
  | .publicDeed | .authenticated | .digital24 | .digital25 => true
  | .plainWriting | .oral => false

/-- Whether the form serves for a network that is a legal subject.
    [DL:2009:5 art. 3] «Per acquistare la soggettivita' giuridica il contratto deve essere stipulato per atto pubblico o per scrittura privata
    autenticata, ovvero per atto firmato digitalmente a norma dell'articolo 25» -/
def formForSubject : Signature → Bool
  | .publicDeed | .authenticated | .digital25 => true
  | .digital24 | .plainWriting | .oral => false

/-- FINDING: two paragraphs of one article ask for different forms, and they part in one case only: a contract signed digitally
    under art. 24 can be registered and have effect, but the network cannot become a legal subject on it. -/
theorem forms_part_at_digital_24 (s : Signature) :
    (mayBeRegistered s = true ∧ formForSubject s = false) ↔ s = .digital24 := by
  cases s <;> decide

/-- Day from which the contract has effect: the last registration of the original parties; `none` while one is missing. The
    list has one entry for each original party.
    [DL:2009:5 art. 3] «l'efficacia del contratto inizia a decorrere da quando e' stata eseguita l'ultima delle iscrizioni prescritte a carico
    di tutti coloro che ne sono stati sottoscrittori originari» -/
def networkEffectFrom : List (Option Date) → Option Date
  | [] => none
  | [r] => r
  | r :: rest => match r, networkEffectFrom rest with
    | some a, some b => some (if a.toEpochDays ≤ b.toEpochDays then b else a)
    | _, _ => none

/-- One party who does not register holds up the contract for all. -/
theorem one_missing_registration (l : List (Option Date)) (h : none ∈ l) : networkEffectFrom l = none := by
  induction l with
  | nil => rfl
  | cons r rest ih =>
    cases rest with
    | nil => simp_all [networkEffectFrom]
    | cons s t =>
      cases r with
      | none => rfl
      | some a =>
        have m : none ∈ s :: t := by simpa using h
        have e := ih m
        unfold networkEffectFrom
        rw [e]

/-- Whether the network is a legal subject. An organ and a fund alone do not make it one.
    [DL:2009:5 art. 3] «Il contratto di rete che prevede l'organo comune e il fondo patrimoniale non e' dotato di soggettivita' giuridica, salva
    la facolta' di acquisto della stessa»
    [DL:2009:5 art. 3] «se e' prevista la costituzione del fondo comune, la rete puo' iscriversi nella sezione ordinaria del registro delle
    imprese», «con l'iscrizione nella sezione ordinaria del registro delle imprese nella cui circoscrizione e' stabilita la sua sede la
    rete acquista soggettivita' giuridica» -/
def legalSubject (hasFund inOrdinarySection : Bool) (s : Signature) : Bool := hasFund && inOrdinarySection && formForSubject s

inductive NetworkItem where
  | parties | goals | programme
  /-- Duration, entry of others and, if agreed, withdrawal. -/
  | durationAndEntry
  | decisions
  /-- Name and seat of the network. -/
  | nameAndSeat
  /-- Measure and valuation of the contributions, and rules on the fund. -/
  | fundRules
  /-- Who is the common organ, with its powers and replacement. -/
  | organ
  /-- How the programme can be changed by majority. -/
  | majorityChanges
  deriving DecidableEq, Repr

/-- What the contract must state.
    [DL:2009:5 art. 3] «il nome, la ditta, la ragione o la denominazione sociale di ogni partecipante», «nonche' la denominazione e la sede
    della rete, qualora sia prevista l'istituzione di un fondo patrimoniale comune», «l'indicazione degli obiettivi strategici di
    innovazione e di innalzamento della capacita' competitiva dei partecipanti», «la definizione di un programma di rete, che contenga
    l'enunciazione dei diritti e degli obblighi assunti da ciascun partecipante», «la misura e i criteri di valutazione dei
    conferimenti iniziali», «la durata del contratto, le modalita' di adesione di altri imprenditori», «se il contratto ne prevede
    l'istituzione, il nome, la ditta, la ragione o la denominazione sociale del soggetto prescelto per svolgere l'ufficio di organo
    comune», «le regole per l'assunzione delle decisioni dei partecipanti», «se il contratto prevede la modificabilita' a maggioranza
    del programma di rete, le regole relative alle modalita' di assunzione delle decisioni di modifica» -/
def networkRequired (hasFund hasOrgan changeableByMajority : Bool) : List NetworkItem :=
  [.parties, .goals, .programme, .durationAndEntry, .decisions]
    ++ (if hasFund then [.nameAndSeat, .fundRules] else [])
    ++ (if hasOrgan then [.organ] else [])
    ++ (if changeableByMajority then [.majorityChanges] else [])

def networkMissing (hasFund hasOrgan changeableByMajority : Bool) (stated : List NetworkItem) : List NetworkItem :=
  (networkRequired hasFund hasOrgan changeableByMajority).filter (!stated.contains ·)

/-- Whether a party may leave early. Grounds agreed in the contract are optional; the general rules always apply beside them, so
    without an agreed ground the answer is that of those rules.
    [DL:2009:5 art. 3] «se pattuite, le cause facoltative di recesso anticipato e le condizioni per l'esercizio del relativo diritto, ferma
    restando in ogni caso l'applicazione delle regole generali di legge in materia di scioglimento totale o parziale dei contratti
    plurilaterali con comunione di scopo» -/
def mayLeaveEarly (agreedGround : Bool) (underGeneralRules : Finding) : Option Bool :=
  if agreedGround then some true else underGeneralRules.decide true false

/-- Whether third parties can reach only the common fund for obligations that the common organ took on for the programme; `none`
    if there is no fund or no organ that deals with third parties, or if the obligation is another one.
    [DL:2009:5 art. 3] «Se il contratto prevede l'istituzione di un fondo patrimoniale comune e di un organo comune destinato a svolgere
    un'attivita', anche commerciale, con i terzi», «in ogni caso, per le obbligazioni contratte dall'organo comune in relazione al
    programma di rete, i terzi possono far valere i loro diritti esclusivamente sul fondo comune»
    The rule does not ask that the network be a legal subject. -/
def onlyFundAnswers (hasFund organDealsWithThirdParties byOrganForProgramme : Bool) : Option Bool :=
  if hasFund && organDealsWithThirdParties && byOrganForProgramme then some true else none

inductive ActsFor where
  | network | participants | asAgreed
  deriving DecidableEq, Repr

/-- For whom the common organ acts in the procedures with public administrations, credit guarantees and promotion abroad.
    [DL:2009:5 art. 3] «L'organo comune agisce in rappresentanza della rete, quando essa acquista soggettivita' giuridica e, in assenza della
    soggettivita', degli imprenditori, anche individuali, partecipanti al contratto salvo che sia diversamente disposto nello stesso»
    Reading adopted: the reservation for another rule belongs to the second case, where the organ acts for the participants; the
    other reading extends it to the network that is a legal subject. -/
def organActsFor (isSubject otherwiseAgreed : Bool) : ActsFor :=
  if isSubject then .network else if otherwiseAgreed then .asAgreed else .participants

/-- Whether a network contract may be made to keep up employment in chains struck by a crisis.
    [DL:2009:5 art. 3] «Per gli anni 2020 e 2021, il contratto di rete puo' essere stipulato per favorire il mantenimento dei livelli di
    occupazione delle imprese di filiere colpite da crisi economiche» -/
def employmentNetworkAllowed (signed : Date) : Bool := signed.year = 2020 || signed.year = 2021

/-- Whether the parties to a forest agreement are the right ones; it then counts as a farming network.
    [DL:2009:5 art. 3] «sono stipulati tra due o piu' soggetti, singoli o associati, di cui almeno la meta' deve essere titolare del diritto di
    proprieta' o di un altro diritto reale o personale di godimento su beni agro-silvo-pastorali o almeno un contraente deve
    rappresentare, in forma consortile o associativa o ad altro titolo, soggetti titolari»
    [DL:2009:5 art. 3] «Fatto salvo quanto previsto dai commi 4-quinquies.1 e 4-quinquies.2, gli accordi di foresta sono equiparati alle reti di
    impresa agricole.» -/
def forestAgreementParties (parties holders : Nat) (oneRepresentsHolders : Bool) : Bool :=
  decide (2 ≤ parties) && (decide (parties ≤ 2 * holders) || oneRepresentsHolders)

end ItalianLaw.Business.Consortia
