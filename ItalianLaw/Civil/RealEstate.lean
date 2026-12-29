import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Deeds about land and buildings

What a deed has to contain or to have attached so as not to be void (planning certificate, building
permit, cadastral conformity), how an omission is made good, the protection of the buyer of a building
still to be built, and registration in the land registers with its effects towards third parties.
Whether a deed needs writing at all is in `Civil/ContractForm.lean` (art. 1350).

COVERS DPR:2001:380 30
COVERS DPR:2001:380 46
COVERS L:1985:47 40
COVERS L:1985:52 29
COVERS DLGS:2005:122 1-7
COVERS RD:1942:262 2643-2645
LEFT OUT DPR:2001:380 137: only says that art. 40 of L. 47/1985 stays in force; its other savings are not on deeds
LEFT OUT DLGS:2005:122 1: its definitions are used below; the one exception in the printed text stands in the preamble and is no rule
LEFT OUT DLGS:2005:122 7: amends art. 39 of DLGS:1993:385; its time limit is formalized here from that article
LEFT OUT DLGS:1993:385 39: only the time limit for dividing a loan is taken from it; the rest is on bank mortgages
LEFT OUT RD:1942:262 2645-quater: orders the registration of public-use restrictions; no effect, form or time limit stated
-/

namespace ItalianLaw.Civil.RealEstate

open ItalianLaw.Core

/-! ## Common facts -/

/-- The object of the deed. -/
inductive Effect where
  /-- Transfer or creation of ownership or another real right, or dissolution of co-ownership; not one of the
      two below. -/
  | realRight
  /-- Creation, change or end of a mortgage or other real right of guarantee. -/
  | guarantee
  /-- Creation, change or end of an easement. -/
  | easement
  /-- Anything else, such as a lease or a promise. -/
  | other
  deriving DecidableEq, Repr

inductive Form where
  | oral
  | privateWriting
  | authenticated
  | publicDeed
  deriving DecidableEq, Repr

def Form.publicOrAuthenticated : Form → Bool
  | .authenticated | .publicDeed => true
  | _ => false

/-! ## Land: the certificate of planning use -/

/-- Paper attached to the deed about the planning use of the land. -/
inductive PlanningPaper where
  | nothing
  /-- `changed`: the plan was changed after the issue; `declared`: the alienor or a co-owner who takes part in
      the division declares in the deed that it was not. -/
  | certificate (issued : Date) (changed declared : Bool)
  /-- Declaration in place of a certificate requested and not issued in time; `complete`: it attests the
      request and the planning use, or that there is no plan, or that an implementing plan is required. -/
  | declaration (requested : Date) (complete : Bool)
  deriving DecidableEq, Repr

/-- Whether the paper is good for a deed of day `deed`.
    [DPR:2001:380 art. 30] «Esso conserva validita' per un anno dalla data di rilascio se, per dichiarazione
    dell'alienante o di uno dei condividenti, non siano intervenute modificazioni degli strumenti
    urbanistici.»
    [DPR:2001:380 art. 30] «entro il termine perentorio di trenta giorni dalla presentazione della relativa
    domanda»
    [DPR:2001:380 art. 30] «In caso di mancato rilascio del suddetto certificato nel termine previsto, esso
    puo' essere sostituito da una dichiarazione dell'alienante o di uno dei condividenti attestante
    l'avvenuta presentazione della domanda, nonche' la destinazione urbanistica dei terreni»
    Reading adopted: a certificate without validity counts as not attached; the article does not say so in
    so many words. The year is not prolonged by a holiday. -/
def PlanningPaper.good (p : PlanningPaper) (deed : Date) : Bool :=
  match p with
  | .nothing => false
  | .certificate issued changed declared =>
      decide (issued ≤ deed) && decide (deed ≤ issued.addYears 1) && !changed && declared
  | .declaration requested complete => decide ((Span.days 30).lastDay requested < deed) && complete

/-- Deeds on which art. 30 has no hold. -/
inductive LandException where
  | none
  | divisionOfInheritance
  /-- Between spouses or relatives in the direct line. -/
  | familyDonation
  | will
  deriving DecidableEq, Repr

structure LandDeed where
  day : Date
  effect : Effect
  betweenLiving : Bool
  exception_ : LandException
  /-- Total area in square metres, if the land belongs to a building recorded in the urban cadastre. -/
  appurtenanceArea : Option Nat
  paper : PlanningPaper
  deriving DecidableEq, Repr

/-- [DPR:2001:380 art. 30] «Le disposizioni di cui al presente comma non si applicano quando i terreni
    costituiscano pertinenze di edifici censiti nel nuovo catasto edilizio urbano, purche' la superficie
    complessiva dell'area di pertinenza medesima sia inferiore a 5.000 metri quadrati.»
    [DPR:2001:380 art. 30] «si applicano agli atti stipulati ed ai frazionamenti presentati ai competenti uffici
    del catasto dopo il 17 marzo 1985, e non si applicano comunque alle divisioni ereditarie, alle donazioni
    fra coniugi e fra parenti in linea retta ed ai testamenti, nonche' agli atti costitutivi, modificativi od
    estintivi di diritti reali di garanzia e di servitu'» -/
def LandDeed.needsPaper (d : LandDeed) : Bool :=
  d.effect == .realRight && d.betweenLiving && d.exception_ == .none &&
    decide ((⟨1985, 3, 17⟩ : Date) < d.day) && !d.appurtenanceArea.any fun a => decide (a < 5000)

/-- [DPR:2001:380 art. 30] «Gli atti tra vivi, sia in forma pubblica sia in forma privata, aventi ad oggetto
    trasferimento o costituzione o scioglimento della comunione di diritti reali relativi a terreni sono
    nulli e non possono essere stipulati ne' trascritti nei pubblici registri immobiliari ove agli atti stessi
    non sia allegato il certificato di destinazione urbanistica» -/
def LandDeed.void (d : LandDeed) : Bool := d.needsPaper && !d.paper.good d.day

/-- One square metre decides: with 4 999 the garden of a house passes without a certificate, with 5 000 the
    deed is void. -/
theorem garden_threshold (day : Date) (h : (⟨1985, 3, 17⟩ : Date) < day) (area : Nat) :
    (LandDeed.mk day .realRight true .none (some area) .nothing).void = true ↔ 5000 ≤ area := by
  simp [LandDeed.void, LandDeed.needsPaper, PlanningPaper.good, h]

/-- An easement over land never needs the certificate. -/
theorem easement_needs_no_certificate (d : LandDeed) (h : d.effect = .easement) : d.void = false := by
  simp [LandDeed.void, LandDeed.needsPaper, h]

/-- Whether a later deed makes the void one good; one party alone, or his successors, can make it.
    [DPR:2001:380 art. 30] «possono essere confermati o integrati anche da una sola delle parti o dai suoi
    aventi causa, mediante atto pubblico o autenticato, al quale sia allegato un certificato contenente le
    prescrizioni urbanistiche riguardanti le aree interessate al giorno in cui e' stato stipulato l'atto da
    confermare o contenente la dichiarazione omessa» -/
def landDeedConfirmed (form : Form) (certificateForDayOfDeed omittedDeclaration : Bool) : Bool :=
  form.publicOrAuthenticated && (certificateForDayOfDeed || omittedDeclaration)

/-- An order suspending an unauthorized division into building plots, in days of one count. -/
structure PlotOrder where
  registered : Nat
  /-- Day of its cancellation from the registers or of its loss of effect. -/
  ended : Option Nat
  deriving DecidableEq, Repr

/-- Whether a deed about such plots is void. [DPR:2001:380 art. 30] «Gli atti aventi per oggetto lotti di
    terreno, per i quali sia stato emesso il provvedimento previsto dal comma 7, sono nulli e non possono
    essere stipulati, ne' in forma pubblica ne' in forma privata, dopo la trascrizione di cui allo stesso
    comma e prima della sua eventuale cancellazione o della sopravvenuta inefficacia del provvedimento»
    What makes a division unauthorized (first paragraph) is for the municipality to find. -/
def PlotOrder.voids (o : PlotOrder) (deed : Nat) : Bool :=
  decide (o.registered < deed) && o.ended.all fun e => decide (deed < e)

/-- Whether the plots have passed to the municipality. [DPR:2001:380 art. 30] «Trascorsi novanta giorni, ove non
    intervenga la revoca del provvedimento di cui al comma 7, le aree lottizzate sono acquisite di diritto al
    patrimonio disponibile del comune»
    The article does not say from which day the ninety run: `elapsed` is an input. -/
def plotsPassToMunicipality (elapsed : Nat) (revoked : Bool) : Bool := decide (90 < elapsed) && !revoked

/-! ## Buildings: the permit in the deed -/

/-- What the deed says or has attached about the building permit. -/
inductive PermitPaper where
  | nothing
  /-- Details of the licence, concession or permit, declared by the alienor. -/
  | permit
  /-- Details of the permit or concession granted later in regularization. -/
  | regularization
  /-- Details of the certified notice (*segnalazione certificata*) that takes the place of the permit. -/
  | certifiedNotice
  /-- Copy of the application for regularization with the details of its filing (L. 47/1985, art. 31);
      `instalments`: the payment of the first two instalments is stated. -/
  | pendingApplication (instalments : Bool)
  /-- Sworn declaration that the works began before 1 September 1967. -/
  | oldBuildingDeclaration
  /-- Resolution of the municipality for a building of its own. -/
  | municipalResolution
  deriving DecidableEq, Repr

structure BuildingDeed where
  effect : Effect
  betweenLiving : Bool
  /-- It follows from a forced sale, individual or in insolvency. -/
  forcedSale : Bool
  /-- It follows from extraordinary administration or compulsory administrative liquidation, which art. 40 names
      beside the forced sales and art. 46 does not name. -/
  administrativeProcedure : Bool
  constructionBegan : Date
  municipalProperty : Bool
  paper : PermitPaper
  /-- Only a fine is provided for (art. 38) and no permit in regularization: `some paid` tells whether the
      proof of full payment is attached. -/
  onlyFine : Option Bool
  deriving DecidableEq, Repr

/-- Whether art. 46 governs the deed.
    [DPR:2001:380 art. 46] «relativi ad edifici, o loro parti, la cui costruzione e' iniziata dopo il 17 marzo
    1985»
    [DPR:2001:380 art. 46] «Tali disposizioni non si applicano agli atti costitutivi, modificativi o estintivi di
    diritti reali di garanzia o di servitu'.»
    [DPR:2001:380 art. 46] «Le nullita' di cui al presente articolo non si applicano agli atti derivanti da
    procedure esecutive immobiliari, individuali o concorsuali.» -/
def BuildingDeed.under46 (d : BuildingDeed) : Bool :=
  d.effect == .realRight && d.betweenLiving && !d.forcedSale &&
    decide ((⟨1985, 3, 17⟩ : Date) < d.constructionBegan)

/-- [DPR:2001:380 art. 46] «sono nulli e non possono essere stipulati ove da essi non risultino, per
    dichiarazione dell'alienante, gli estremi del permesso di costruire o del permesso in sanatoria»
    [DPR:2001:380 art. 46] «Le disposizioni del presente articolo si applicano anche agli interventi edilizi
    realizzati mediante segnalazione certificata di inizio attivita' ai sensi dell'articolo 22, comma 3,
    qualora nell'atto non siano indicati gli estremi della stessa.» (Note 31 to the article: the reference is now
    to art. 23, paragraph 01.) -/
def PermitPaper.good46 : PermitPaper → Bool
  | .permit | .regularization | .certifiedNotice => true
  | _ => false

/-- Whether the deed is void under art. 46. Where only a fine is provided for,
    [DPR:2001:380 art. 46] «agli atti di cui al comma 1 deve essere allegata la prova dell'integrale pagamento
    della sanzione medesima»: the article does not say whether the proof takes the place of the details of
    the permit, or whether the deed is void when only the proof is missing. In both cases: `none`. -/
def BuildingDeed.void46 (d : BuildingDeed) : Option Bool :=
  if !d.under46 then some false
  else match d.onlyFine with
    | none => some !d.paper.good46
    | some proof => if d.paper.good46 == proof then some !proof else none

/-- Whether the paper satisfies art. 40 of L. 47/1985.
    [L:1985:47 art. 40] «gli estremi della licenza o della concessione ad edificare o della concessione
    rilasciata in sanatoria ai sensi dell'articolo 31 ovvero se agli stessi non viene allegata la copia per
    il richiedente della relativa domanda, munita degli estremi dell'avvenuta presentazione»
    [L:1985:47 art. 40] «e non siano indicati gli estremi dell'avvenuto versamento delle prime due rate
    dell'oblazione»
    [L:1985:47 art. 40] «Per le opere iniziate anteriormente al 1 settembre 1967, in luogo degli estremi della
    licenza edilizia puo' essere prodotta una dichiarazione sostitutiva di atto notorio»
    [L:1985:47 art. 40] «Per gli edifici di proprieta' comunale, in luogo degli estremi della licenza edilizia o
    della concessione di edificare, possono essere prodotti quelli della deliberazione»
    Of the certified notice this article does not speak. -/
def BuildingDeed.paperGood40 (d : BuildingDeed) : Bool :=
  match d.paper with
  | .permit | .regularization => true
  | .pendingApplication instalments => instalments
  | .oldBuildingDeclaration => decide (d.constructionBegan < (⟨1967, 9, 1⟩ : Date))
  | .municipalResolution => d.municipalProperty
  | .nothing | .certifiedNotice => false

/-- Whether the deed is void by the words of art. 40 of L. 47/1985, which set no limit by the date of the building.
    The article is still in force: [DPR:2001:380 art. 137] «Restano in vigore le seguenti disposizioni», among them
    «legge 28 febbraio 1985, n. 47 ad eccezione degli articoli di cui all'articolo 136, comma 2, lettera f)», a list
    in which art. 40 does not stand.
    [L:1985:47 art. 40] «Gli atti tra vivi aventi per oggetto diritti reali, esclusi quelli di costituzione,
    modificazione ed estinzione di diritti di garanzia o di servitu', relativi ad edifici o loro parti, sono
    nulli e non possono essere rogati»
    [L:1985:47 art. 40] «non si applicano ai trasferimenti derivanti da procedure esecutive immobiliari
    individuali o concorsuali nonche' a quelli derivanti da procedure di amministrazione straordinaria e di
    liquidazione coatta amministrativa» -/
def BuildingDeed.void40 (d : BuildingDeed) : Bool :=
  d.effect == .realRight && d.betweenLiving && !d.forcedSale && !d.administrativeProcedure &&
    !d.paperGood40

/-- Whether the deed is void for want of the building papers, by either law. For a building begun after 17 March 1985
    the text does not say whether art. 40 applies beside art. 46, which names just these buildings. Where art. 46 lets
    the deed stand, or leaves its case open, and the words of art. 40 make it void: `none`. The two answers are
    `void40` and `void46`. -/
def BuildingDeed.void (d : BuildingDeed) : Option Bool :=
  if d.void46 = some true then some true
  else if d.void40 then
    if d.constructionBegan ≤ (⟨1985, 3, 17⟩ : Date) then some true else none
  else d.void46

/-- A deed that shows the details of the permit is not void by either law, unless only a fine was provided
    for. -/
theorem permit_stated_is_safe (d : BuildingDeed) (h : d.paper = .permit) (hf : d.onlyFine = none) :
    d.void = some false := by
  have h40 : d.void40 = false := by simp [BuildingDeed.void40, BuildingDeed.paperGood40, h]
  simp [BuildingDeed.void, h40, BuildingDeed.void46, hf, h, PermitPaper.good46]

/-- The sworn declaration helps only an old building: for any begun on 1 September 1967 or later the sale is
    void with it. -/
theorem declaration_only_before_1967 (began : Date) (h : ¬ began < (⟨1967, 9, 1⟩ : Date)) :
    (BuildingDeed.mk .realRight true false false began false .oldBuildingDeclaration none).void
      = some true := by
  by_cases k : began ≤ (⟨1985, 3, 17⟩ : Date)
  · simp [BuildingDeed.void, BuildingDeed.void40, BuildingDeed.paperGood40, h, k]
  · have k' : (⟨1985, 3, 17⟩ : Date) < began := by
      have hn : ¬ began.toEpochDays ≤ (⟨1985, 3, 17⟩ : Date).toEpochDays := k
      exact Int.not_le.1 hn
    simp [BuildingDeed.void, BuildingDeed.void46, BuildingDeed.under46, PermitPaper.good46, k']

/-- A later building made on a certified notice whose details the deed states: art. 46 is satisfied, art. 40 does not
    know the notice, and which of them counts the text does not say. -/
theorem certified_notice_left_open (began : Date) (h : (⟨1985, 3, 17⟩ : Date) < began) :
    let d := BuildingDeed.mk .realRight true false false began false .certifiedNotice none
    d.void46 = some false ∧ d.void40 = true ∧ d.void = none := by
  have k : ¬ began ≤ (⟨1985, 3, 17⟩ : Date) := Int.not_le.2 h
  simp [BuildingDeed.void, BuildingDeed.void40, BuildingDeed.void46, BuildingDeed.under46,
    BuildingDeed.paperGood40, PermitPaper.good46, h, k]

/-- A pending application for regularization serves the older buildings and not those begun after
    17 March 1985. -/
theorem pending_application_only_for_older :
    (BuildingDeed.mk .realRight true false false ⟨1980, 5, 2⟩ false (.pendingApplication true) none).void
      = some false ∧
    (BuildingDeed.mk .realRight true false false ⟨1990, 5, 2⟩ false (.pendingApplication true) none).void
      = some true := by decide

/-- Whether a later deed makes good the void one; one party is enough. `existedAtDeed`: the permit (or, for
    art. 40, the licence, concession or application) existed when the void deed was made; for the sworn
    declaration of art. 40, the works did not begin after 1 September 1967.
    [DPR:2001:380 art. 46] «Se la mancata indicazione in atto degli estremi non sia dipesa dalla insussistenza
    del permesso di costruire al tempo in cui gli atti medesimi sono stati stipulati, essi possono essere
    confermati anche da una sola delle parti mediante atto successivo, redatto nella stessa forma del
    precedente, che contenga la menzione omessa.»
    [L:1985:47 art. 40] «non sia dipesa dall'insussistenza della licenza o della concessione o dalla inesistenza
    della domanda di concessione in sanatoria al tempo in cui gli atti medesimi sono stati stipulati, ovvero
    dal fatto che la costruzione sia stata iniziata successivamente al 1 settembre 1967» -/
def buildingDeedConfirmed (existedAtDeed : Bool) (form earlierForm : Form) (statesOmitted : Bool) : Bool :=
  existedAtDeed && form == earlierForm && statesOmitted

/-- A building that had no permit cannot be saved by a later deed. -/
theorem no_permit_no_confirmation (f g : Form) (s : Bool) : buildingDeedConfirmed false f g s = false := rfl

/-- Whether a mortgage or easement acquired from the buyer survives the judgment of nullity.
    [DPR:2001:380 art. 46] «non pregiudica i diritti di garanzia o di servitu' acquisiti in base ad un atto
    iscritto o trascritto anteriormente alla trascrizione della domanda diretta a far accertare la nullita'
    degli atti»
    Of other rights of third parties the article does not speak: `none`.
    FINDING, in the wording only: for its own deeds art. 40 refers for this to an article since repealed.
    [L:1985:47 art. 40] «Si applica in ogni caso il disposto del terzo comma dell'articolo 17»
    [L:1985:47 art. 17] «ARTICOLO ABROGATO DAL D.P.R. 6 GIUGNO 2001, N. 380» -/
def survivesNullity (right : Effect) (rightRegistered claimRegistered : Nat) : Option Bool :=
  match right with
  | .guarantee | .easement => if rightRegistered < claimRegistered then some true else none
  | _ => none

/-! ## Buildings: cadastral conformity -/

structure CadastralDeed where
  day : Date
  form : Form
  effect : Effect
  betweenLiving : Bool
  /-- It concerns an urban unit of a building that already exists. -/
  existingUrbanUnit : Bool
  identification : Bool
  /-- Reference to the plans deposited in the cadastre. -/
  plansCited : Bool
  /-- Declaration by the registered holders that data and plans conform to the actual state. -/
  conformityDeclared : Bool
  /-- Attestation of conformity by a qualified technician. -/
  technicianAttests : Bool
  deriving DecidableEq, Repr

/-- [L:1985:52 art. 29] «Gli atti pubblici e le scritture private autenticate tra vivi aventi ad oggetto il
    trasferimento, la costituzione o lo scioglimento di comunione di diritti reali su fabbricati gia'
    esistenti, ad esclusione dei diritti reali di garanzia, devono contenere, per le unita' immobiliari
    urbane, a pena di nullita'»
    In force for this from 1 July 2010 (note 5 to the article). Easements are not excluded. The case of an act
    that ends or changes an easement, which these words do not name, must be entered as `Effect.other`. -/
def CadastralDeed.inScope (d : CadastralDeed) : Bool :=
  decide ((⟨2010, 7, 1⟩ : Date) ≤ d.day) && d.form.publicOrAuthenticated && d.betweenLiving &&
    (d.effect == .realRight || d.effect == .easement) && d.existingUrbanUnit

/-- [L:1985:52 art. 29] «oltre all'identificazione catastale, il riferimento alle planimetrie depositate in catasto
    e la dichiarazione, resa in atti dagli intestatari, della conformita' allo stato di fatto dei dati
    catastali e delle planimetrie, sulla base delle disposizioni vigenti in materia catastale. La predetta
    dichiarazione puo' essere sostituita da un'attestazione di conformita' rilasciata da un tecnico
    abilitato»
    Reading adopted: the nullity, which stands before all three elements, belongs to the cadastral identification
    too. -/
def CadastralDeed.void (d : CadastralDeed) : Bool :=
  d.inScope && !(d.identification && d.plansCited && (d.conformityDeclared || d.technicianAttests))

/-- Whether a later deed of one party can supply what is missing.
    [L:1985:52 art. 29] «Se la mancanza del riferimento alle planimetrie depositate in catasto o della
    dichiarazione, resa dagli intestatari, della conformita' allo stato di fatto dei dati catastali e delle
    planimetrie, ovvero dell'attestazione di conformita' rilasciata da un tecnico abilitato non siano dipese
    dall'inesistenza delle planimetrie o dalla loro difformita' dallo stato di fatto, l'atto puo' essere
    confermato anche da una sola delle parti mediante atto successivo, redatto nella stessa forma del
    precedente, che contenga gli elementi omessi.»
    `none`: the paragraph does not speak of a missing cadastral identification. -/
def CadastralDeed.confirmable (d : CadastralDeed) (plansExisted plansConformed : Bool) : Option Bool :=
  if d.identification then some (plansExisted && plansConformed) else none

/-- FINDING: paragraph 1-bis names three elements after the words on nullity, and the remedy of paragraph 1-ter only
    two. Either a deed without the cadastral identification is void and no confirmation is provided for it, as in
    `CadastralDeed.void`, or the identification is not under the nullity; the text does not say which. -/
theorem missing_identification_has_no_remedy (d : CadastralDeed) (hs : d.inScope = true)
    (h : d.identification = false) (p c : Bool) : d.void = true ∧ d.confirmable p c = none := by
  simp [CadastralDeed.void, CadastralDeed.confirmable, hs, h]

/-- FINDING: a private writing without authentication is outside this nullity, which names only public deeds
    and authenticated writings, while the nullities for want of a planning certificate or of the permit reach
    deeds in either form:
    [DPR:2001:380 art. 46] «sia in forma pubblica, sia in forma privata». -/
theorem plain_writing_escapes_cadastral_nullity (d : CadastralDeed) (h : d.form = .privateWriting) :
    d.void = false := by
  simp [CadastralDeed.void, CadastralDeed.inScope, Form.publicOrAuthenticated, h]

/-- FINDING: an easement on an existing building needs no mention of the permit, but is void without the
    cadastral statements, since art. 29 excludes only rights of guarantee. -/
theorem easement_only_cadastral (b : BuildingDeed) (c : CadastralDeed) (hb : b.effect = .easement)
    (hs : c.inScope = true) (hp : c.plansCited = false) : b.void = some false ∧ c.void = true := by
  simp [BuildingDeed.void, BuildingDeed.void40, BuildingDeed.void46, BuildingDeed.under46, hb,
    CadastralDeed.void, hs, hp]

/-- [L:1985:52 art. 29] «l'immobile deve essere designato anche con l'indicazione di almeno tre dei suoi confini»
    For deeds granting a mortgage or to be registered; the article names no consequence. -/
def boundariesStated (boundaries : Nat) : Bool := decide (3 ≤ boundaries)

/-! ## Buildings still to be built (D.Lgs. 122/2005) -/

/-- [DLGS:2005:122 art. 1] «gli immobili per i quali sia stato richiesto il permesso di costruire e che siano
    ancora da edificare o la cui costruzione non risulti essere stata ultimata versando in stadio tale da non
    consentire ancora il rilascio del certificato di agibilita'»
    By these words a sale agreed before any permit was requested is outside. (The Constitutional Court struck
    this down, by judgment 43/2022 reported in the note, only for the right of pre-emption of art. 9.) -/
def toBeBuilt (permitRequested usabilityCertificatePossible : Bool) : Bool :=
  permitRequested && !usabilityCertificatePossible

structure OffPlanContract where
  /-- The buyer is a natural person. [DLGS:2005:122 art. 1] «la persona fisica che sia promissaria acquirente o
      che acquisti un immobile da costruire», [DLGS:2005:122 art. 1] «ogni altro contratto, compreso quello di
      leasing», for himself «o ad un proprio parente in primo grado», or who has taken on obligations towards a
      building cooperative -/
  buyerNaturalPerson : Bool
  /-- [DLGS:2005:122 art. 1] «l'imprenditore o la cooperativa edilizia che promettano in vendita o che vendano un
      immobile da costruire» -/
  sellerBusinessOrCooperative : Bool
  /-- `toBeBuilt`. -/
  toBeBuilt : Bool
  /-- [DLGS:2005:122 art. 2] «il trasferimento non immediato della proprieta' o di altro diritto reale di
      godimento» -/
  laterTransfer : Bool
  /-- Day on which the permit or other title was requested. -/
  titleRequested : Date
  deriving DecidableEq, Repr

/-- Whether artt. 2, 3 and 4 protect the buyer. [DLGS:2005:122 art. 5] «immobili per i quali il permesso di
    costruire o altra denuncia o provvedimento abilitativo sia stato richiesto successivamente alla data di
    entrata in vigore del presente decreto»: 21 July 2005, the first day in force of its articles. -/
def OffPlanContract.isProtected (c : OffPlanContract) : Bool :=
  c.buyerNaturalPerson && c.sellerBusinessOrCooperative && c.toBeBuilt && c.laterTransfer &&
    decide ((⟨2005, 7, 21⟩ : Date) < c.titleRequested)

/-- The date in art. 5(1-ter) has two readings, because D.Lgs. 14/2019 has two. -/
inductive ReformReading where
  /-- That of the articles that amend D.Lgs. 122/2005: 16 March 2019. -/
  | ofTheAmendments
  /-- That of the decree in general: 15 July 2022. -/
  | ofTheDecree
  deriving DecidableEq, Repr

/-- Whether the rules of 2019 apply: nullity for want of the insurance policy, public or authenticated form of
    the preliminary.
    [DLGS:2005:122 art. 5] «si applicano ai contratti aventi ad oggetto immobili da costruire per i quali il titolo
    abilitativo edilizio sia stato richiesto o presentato successivamente alla data di entrata in vigore del
    decreto stesso»
    [DLGS:2019:14 art. 389] «Il presente decreto entra in vigore il 15 luglio 2022, salvo quanto previsto al comma
    2.»
    [DLGS:2019:14 art. 389] «385, 386, 387 e 388 entrano in vigore il trentesimo giorno successivo alla
    pubblicazione nella Gazzetta Ufficiale del presente decreto»: artt. 5 and 6 as amended are in force from
    16 March 2019. The update notes to artt. 3 and 4 speak instead of 15 July 2022. -/
def reformApplies (rd : ReformReading) (titleRequested : Date) : Bool :=
  match rd with
  | .ofTheAmendments => decide ((⟨2019, 3, 16⟩ : Date) < titleRequested)
  | .ofTheDecree => decide ((⟨2022, 7, 15⟩ : Date) < titleRequested)

/-- FINDING: for a permit requested between the two dates it depends on the reading whether a sale without the
    insurance policy is void. -/
theorem reform_readings_part (t : Date) :
    reformApplies .ofTheAmendments t ≠ reformApplies .ofTheDecree t ↔
      (⟨2019, 3, 16⟩ : Date) < t ∧ ¬ (⟨2022, 7, 15⟩ : Date) < t := by
  have key : (⟨2022, 7, 15⟩ : Date) < t → (⟨2019, 3, 16⟩ : Date) < t := fun h =>
    Int.lt_trans (by decide : (⟨2019, 3, 16⟩ : Date).toEpochDays < (⟨2022, 7, 15⟩ : Date).toEpochDays) h
  by_cases h1 : (⟨2019, 3, 16⟩ : Date) < t <;> by_cases h2 : (⟨2022, 7, 15⟩ : Date) < t <;>
    simp [reformApplies, h1, h2]
  exact h1 (key h2)

/-! ### Guarantee and insurance -/

/-- Sums and other consideration under the contract, before the transfer. -/
structure Payments where
  collected : NatCents
  stillDueBeforeTransfer : NatCents
  /-- Part of these to be paid out by a lender. -/
  fromLender : NatCents
  /-- Part of these that is a public contribution with a guarantee of its own. -/
  guaranteedContributions : NatCents
  deriving DecidableEq, Repr

/-- [DLGS:2005:122 art. 2] «di importo corrispondente alle somme e al valore di ogni altro eventuale corrispettivo
    che il costruttore ha riscosso e, secondo i termini e le modalita' stabilite nel contratto, deve ancora
    riscuotere dall'acquirente prima del trasferimento della proprieta' o di altro diritto reale di godimento.
    Restano comunque esclusi le somme per le quali e' pattuito che debbano essere erogate da un soggetto
    mutuante, nonche' i contributi pubblici gia' assistiti da autonoma garanzia.» -/
def Payments.guaranteeDue (p : Payments) : NatCents :=
  p.collected + p.stillDueBeforeTransfer - p.fromLender - p.guaranteedContributions

/-- Whether the buyer can have the contract declared void for want of the guarantee. `guarantee`: amount of the
    one handed over at or before the conclusion (`none`: there is none).
    [DLGS:2005:122 art. 2] «All'atto della stipula di un contratto»
    [DLGS:2005:122 art. 2] «ovvero in un momento precedente, il costruttore e' obbligato, a pena di nullita' del
    contratto che puo' essere fatta valere unicamente dall'acquirente, a procurare il rilascio ed a consegnare
    all'acquirente una fideiussione»
    Reading adopted: a lower amount is a breach of the same duty, since the amount belongs to its description. -/
def OffPlanContract.voidForGuarantee (c : OffPlanContract) (p : Payments) (guarantee : Option NatCents) : Bool :=
  c.isProtected && !guarantee.any fun g => decide (p.guaranteeDue ≤ g)

/-- Without any guarantee the contract is exposed even if nothing is to be paid before the transfer: the
    article makes no exception for that case. -/
theorem no_guarantee_is_void (c : OffPlanContract) (p : Payments) (h : c.isProtected = true) :
    c.voidForGuarantee p none = true := by simp [OffPlanContract.voidForGuarantee, h]

/-- A guarantee for the sums already collected alone is not enough while more is due from the buyer before the
    transfer. -/
theorem guarantee_covers_future_sums (c : OffPlanContract) (collected due : NatCents)
    (h : c.isProtected = true) (hd : 0 < due) :
    c.voidForGuarantee ⟨collected, due, 0, 0⟩ (some collected) = true := by
  have : ¬ collected + due ≤ collected := by dsimp only [NatCents] at *; omega
  simp [OffPlanContract.voidForGuarantee, Payments.guaranteeDue, h, this]

/-- Whether the buyer can have the transfer declared void for want of the ten-year insurance policy.
    [DLGS:2005:122 art. 4] «Il costruttore e' obbligato a contrarre ed a consegnare all'acquirente all'atto del
    trasferimento della proprieta' a pena di nullita' del contratto che puo' essere fatta valere solo
    dall'acquirente, una polizza assicurativa indennitaria decennale a beneficio dell'acquirente»
    Until a model exists the parties settle the content of the policy; the decree with the model does not reach
    older titles: [DLGS:2019:14 art. 389] «non si applicano agli immobili per i quali il titolo edilizio sia
    stato rilasciato prima della data di entrata in vigore del medesimo decreto».
    The nullity belongs to the amendments of 2019; before them this module says nothing: `none`. -/
def OffPlanContract.voidForPolicy (c : OffPlanContract) (rd : ReformReading) (years : Option Nat) :
    Option Bool :=
  if reformApplies rd c.titleRequested then some (c.isProtected && !years.any fun y => decide (10 ≤ y))
  else none

inductive Person where
  | buyer | builder | other
  deriving DecidableEq, Repr

/-- Who may plead these two nullities: neither the builder nor a third person. For nullity in general see
    `Contract.Defect.anyoneInterested`. [DLGS:2005:122 art. 2] «puo' essere fatta valere unicamente
    dall'acquirente» [DLGS:2005:122 art. 4] «puo' essere fatta valere solo dall'acquirente» -/
def mayPlead (p : Person) : Bool := p == .buyer

/-- Whether a waiver of this protection by the buyer has effect.
    [DLGS:2005:122 art. 5] «L'acquirente non puo' rinunciare alle tutele previste dal presente decreto; ogni
    clausola contraria e' nulla e deve intendersi come non apposta.» The contract stays. -/
def waiverHasEffect (againstProtection : Bool) : Bool := !againstProtection

/-- Terms of the guarantee. -/
structure Guarantee where
  fromBankOrInsurer : Bool
  /-- It covers sums collected and legal interest, for the crisis of the builder and for the missing policy. -/
  coversCrisisAndPolicy : Bool
  /-- It gives up the prior enforcement against the main debtor. -/
  waivesPriorEnforcement : Bool
  /-- It can be called by a written request of the buyer with documents of the amounts. -/
  callableOnWrittenRequest : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2005:122 art. 3] «La fideiussione e' rilasciata da una banca o da un'impresa esercente le
    assicurazioni; essa deve garantire»
    [DLGS:2005:122 art. 3] «La fideiussione deve prevedere la rinuncia al beneficio della preventiva escussione
    del debitore principale di cui all'articolo 1944, secondo comma, del codice civile e deve essere
    escutibile, verificatesi le condizioni di cui al comma 3, a richiesta scritta dell'acquirente»
    The article does not say what follows if one of these terms is missing. -/
def Guarantee.asPrescribed (g : Guarantee) : Bool :=
  g.fromBankOrInsurer && g.coversCrisisAndPolicy && g.waivesPriorEnforcement && g.callableOnWrittenRequest

/-- What has happened. -/
inductive CallEvent where
  /-- Seizure of the building registered. -/
  | seizure
  /-- Bankruptcy, compulsory liquidation, *concordato preventivo*, insolvency (letters b, c and d);
      `takesOver`: the body of the procedure has said that it enters the contract. -/
  | insolvency (takesOver : Bool)
  /-- The notary attests that no policy was received for the day of the transfer. -/
  | noPolicy
  deriving DecidableEq, Repr

/-- Whether the buyer can call the guarantee; `withdraws`: he told the builder that he withdraws.
    [DLGS:2005:122 art. 3] «l'acquirente abbia comunicato al costruttore la propria volonta' di recedere dal
    contratto e, per le ipotesi di cui alle lettere b), c) e d) del comma 2, il competente organo della
    procedura concorsuale non abbia comunicato la volonta' di subentrare nel contratto preliminare»
    [DLGS:2005:122 art. 3] «di non aver ricevuto per la data dell'atto di trasferimento della proprieta' la polizza
    assicurativa conforme al decreto ministeriale di cui all'articolo 4, quando l'acquirente ha comunicato al
    costruttore la propria volonta' di recedere dal contratto» -/
def callable (e : CallEvent) (withdraws : Bool) : Bool :=
  match e with
  | .seizure | .noPolicy => withdraws
  | .insolvency takesOver => !takesOver

/-- [DLGS:2005:122 art. 3] «entro il termine di trenta giorni dalla data di ricevimento della richiesta»
    After it the guarantor owes the costs of recovery and interest too. A term for performance, so moved past a
    holiday unless usage or agreement differs (art. 1187 of the Civil Code). -/
def guarantorPaysBy (requestReceived : Date) : Date := civilExpiry requestReceived (.days 30)

/-- Whether the guarantee has ended. [DLGS:2005:122 art. 3] «L'efficacia della fideiussione cessa nel momento in cui
    il fideiussore riceve dal costruttore o da un altro dei contraenti copia dell'atto di trasferimento della
    proprieta' o di altro diritto reale di godimento sull'immobile o dell'atto definitivo di assegnazione il
    quale contenga la menzione di cui all'articolo 4, comma 1-quater.»
    An unpaid premium does not end it for the buyer:
    [DLGS:2005:122 art. 3] «Il mancato pagamento del premio o della commissione non e' opponibile all'acquirente.» -/
def guaranteeEnded (copyReceived policyMentioned : Bool) : Bool := copyReceived && policyMentioned

/-! ### Contents of the preliminary contract -/

/-- What has to be in the contract or attached to it, by the letters of art. 6. -/
inductive Item where
  | partiesAndProperty        -- a)
  | description               -- b)
  | planningAgreements        -- c)
  | technicalFeatures         -- d)
  | latestCompletion          -- e)
  | priceAndPayment           -- f)
  | guaranteeDetails          -- g)
  | mortgagesAndCharges       -- h)
  | permitDetails             -- i)
  | contractors               -- l)
  | specificationOfMaterials  -- second paragraph, a)
  | projectDrawings           -- second paragraph, b)
  deriving DecidableEq, Repr

/-- All of them. Some have an object only in certain cases, as agreements with the municipality:
    [DLGS:2005:122 art. 6] «gli estremi di eventuali atti d'obbligo e convenzioni urbanistiche». -/
def requiredItems : List Item :=
  [.partiesAndProperty, .description, .planningAgreements, .technicalFeatures, .latestCompletion,
   .priceAndPayment, .guaranteeDetails, .mortgagesAndCharges, .permitDetails, .contractors,
   .specificationOfMaterials, .projectDrawings]

/-- What is missing in the contract, `without` listing the items that have no object in the case.
    [DLGS:2005:122 art. 6] «e) i termini massimi di esecuzione della costruzione»,
    «g) gli estremi della fideiussione di cui all'articolo 2 e l'attestazione della sua conformita' al modello»,
    «h) l'eventuale esistenza di ipoteche o trascrizioni pregiudizievoli di qualsiasi tipo sull'immobile»,
    «i) gli estremi del permesso di costruire o della sua richiesta se non ancora rilasciato»,
    «a) il capitolato contenente le caratteristiche dei materiali da utilizzarsi»
    The article does not say what follows from an omission. -/
def missingItems (present without : List Item) : List Item :=
  requiredItems.filter fun i => !(present.contains i || without.contains i)

/-- Whether the preliminary has the form of art. 6, for titles requested after the reform (`reformApplies`).
    [DLGS:2005:122 art. 6] «devono essere stipulati per atto pubblico o per scrittura privata autenticata»
    The article does not say that another form makes the contract void, as artt. 2 and 4 do for the
    guarantee and the policy, and [DLGS:2005:122 art. 6] «Sono fatte salve le disposizioni di cui al regio decreto
    28 marzo 1929, n. 499.» -/
def preliminaryFormObserved (f : Form) : Bool := f.publicOrAuthenticated

/-- Last day for the bank to divide the loan and the mortgage among the units, from a complete request.
    [DLGS:1993:385 art. 39] «entro il termine di novanta giorni dalla data di ricevimento della richiesta di
    suddivisione del finanziamento in quote»
    [DLGS:1993:385 art. 39] «Tale termine e' aumentato a centoventi giorni, se la richiesta riguarda un
    finanziamento da suddividersi in piu' di cinquanta quote.»
    Reading adopted: the division is owed to the applicant, so that the term is one for performance and is moved
    past a holiday (art. 1187 of the Civil Code). -/
def loanDivisionBy (received : Date) (shares : Nat) : Date :=
  civilExpiry received (.days (if 50 < shares then 120 else 90))

/-! ## Registration -/

/-- Contracts and acts to be registered, by the numbers of art. 2643. Durations are in months. -/
inductive Registrable where
  | ownership                          -- 1)
  | usufructSurfaceEmphyteusis         -- 2)
  | buildingRights                     -- 2-bis)
  | coOwnership                        -- 3)
  | easementUseHabitation              -- 4)
  | waiver                             -- 5)
  | redemptionOfEmphyteusis            -- 7)
  /-- Not for farm land: see the next. -/
  | leaseOfLand (months : Nat)         -- 8)
  /-- Lease of farm land under L. 203/1982, whatever its duration. -/
  | leaseOfFarmLand
  /-- Release or assignment of rents not yet due. -/
  | rentsInAdvance (months : Nat)      -- 9)
  /-- Company, association or consortium to which the enjoyment of immovables is brought; `none`:
      indeterminate duration. -/
  | enjoymentToCompany (months : Option Nat)  -- 10), 11)
  | antichresis                        -- 12)
  | mediationOnUsucapion               -- 12-bis)
  | settlement                         -- 13)
  | courtOrder                         -- 6), 14)
  /-- Not on the list. `sameEffects`: it has one of the effects of the contracts on it, and no provision
      excludes registration or gives it other effects. -/
  | other (sameEffects : Bool)
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2643] «Si devono rendere pubblici col mezzo della trascrizione»,
    «8) i contratti di locazione di beni immobili che hanno durata superiore a nove anni; 9) gli atti e le
    sentenze da cui risulta liberazione o cessione di pigioni o di fitti non ancora scaduti, per un termine
    maggiore di tre anni», «quando la durata della societa' o dell'associazione eccede i nove anni o e'
    indeterminata», «eccettuato il caso di vendita seguita nel processo di liberazione degli immobili dalle
    ipoteche a favore del terzo acquirente»
    [RD:1942:262 art. 2645] «ogni altro atto o provvedimento che produce in relazione a beni immobili o a diritti
    immobiliari taluno degli effetti dei contratti menzionati nell'art. 2643, salvo che dalla legge risulti che
    la trascrizione non e' richiesta o e' richiesta a effetti diversi»
    The sale excepted in number 6 must be entered as `other false`. For farm leases the answer is no because they need no
    registration to hold against third parties, so that art. 2644 (`firstPrevails`) does not reach them:
    [L:1982:203 art. 41] «anche se verbali o non trascritti, sono validi ed hanno effetto anche riguardo ai terzi». -/
def mustBeRegistered : Registrable → Bool
  | .leaseOfLand m => decide (9 * 12 < m)
  | .leaseOfFarmLand => false
  | .rentsInAdvance m => decide (3 * 12 < m)
  | .enjoymentToCompany m => m.all fun m => decide (9 * 12 < m)
  | .other sameEffects => sameEffects
  | _ => true

/-- Whether the first of two persons who acquired from the same author has the right against the second, given
    the order of the registrations (`none`: not registered) of acts that must be registered.
    [RD:1942:262 art. 2644] «non hanno effetto riguardo ai terzi che a qualunque titolo hanno acquistato diritti
    sugli immobili in base a un atto trascritto o iscritto anteriormente alla trascrizione degli atti
    medesimi. Seguita la trascrizione, non puo' avere effetto contro colui che ha trascritto alcuna
    trascrizione o iscrizione di diritti acquistati verso il suo autore, quantunque l'acquisto risalga a data
    anteriore.»
    The dates of the contracts are not an input, because they do not count. `none`: the article does not
    decide (neither is registered, or both at the same place in the order). -/
def firstPrevails (a b : Option Nat) : Option Bool :=
  match a, b with
  | some x, some y => if x = y then none else some (decide (x < y))
  | some _, none => some true
  | none, some _ => some false
  | none, none => none

/-- The rule is even-handed: whoever prevails, the other does not. -/
theorem priority_is_antisymmetric (a b : Option Nat) :
    firstPrevails b a = (firstPrevails a b).map (!·) := by
  cases a <;> cases b <;> try rfl
  next x y =>
    by_cases h : x = y
    · simp [firstPrevails, h]
    · have h' : ¬ y = x := fun e => h e.symm
      simp only [firstPrevails, h, h', ite_false, Option.map_some, Option.some.injEq]
      by_cases k : x < y
      · have : ¬ y < x := by omega
        simp [k, this]
      · have : y < x := by omega
        simp [k, this]

/-! ### Preliminary contracts -/

/-- Whether a preliminary for this contract must be registered.
    [RD:1942:262 art. 2645-bis] «I contratti preliminari aventi ad oggetto la conclusione di taluno dei contratti di
    cui ai numeri 1), 2), 3) e 4) dell'articolo 2643, anche se sottoposti a condizione o relativi a edifici da
    costruire o in corso di costruzione, devono essere trascritti se risultano da atto pubblico o da scrittura
    privata con sottoscrizione autentica o accertata giudizialmente.» -/
def preliminaryRegistered (finalContract : Registrable) (f : Form) (signatureVerifiedByCourt : Bool) : Bool :=
  (match finalContract with
    | .ownership | .usufructSurfaceEmphyteusis | .coOwnership | .easementUseHabitation => true
    | _ => false) &&
  (f.publicOrAuthenticated || (f == .privateWriting && signatureVerifiedByCourt))

/-- FINDING: a contract on building rights (number 2-bis of art. 2643) must be registered, but its preliminary
    is not among those that art. 2645-bis names, so that the promise cannot be given priority in this way. -/
theorem building_rights_preliminary_left_out (f : Form) (v : Bool) :
    mustBeRegistered .buildingRights = true ∧ preliminaryRegistered .buildingRights f v = false :=
  ⟨rfl, rfl⟩

/-- Last day on which the final contract, another act of performance or the claim for specific performance can be
    registered so as to keep the priority of the preliminary.
    [RD:1942:262 art. 2645-bis] «cessano e si considerano come mai prodotti se entro un anno dalla data convenuta tra
    le parti per la conclusione del contratto definitivo, e in ogni caso entro tre anni dalla trascrizione
    predetta, non sia eseguita la trascrizione»
    Without an agreed date only the second limit is left. The calendar only: no article moves the end of these terms
    past a holiday (`Core.plainExpiry`). -/
def priorityUntil (registered : Date) (agreedForFinal : Option Date) : Date :=
  let latest := plainExpiry registered (.years 3)
  match agreedForFinal with
  | none => latest
  | some d => Date.min (plainExpiry d (.years 1)) latest

/-- Whether the buyer, who registered the preliminary, prevails over an entry made against the seller afterwards.
    [RD:1942:262 art. 2645-bis] «prevale sulle trascrizioni ed iscrizioni eseguite contro il promittente alienante
    dopo la trascrizione del contratto preliminare»
    `final`: day of registration of the final contract, an act of performance or the claim. With the claim the buyer
    prevails only if the judgment grants it and is registered:
    [RD:1942:262 art. 2645-bis] «ovvero della sentenza che accoglie la domanda diretta ad ottenere l'esecuzione in forma
    specifica dei contratti preliminari predetti» -/
def buyerPrevails (registered : Date) (agreedForFinal final : Option Date) (entry : Date) : Bool :=
  decide (registered < entry) && final.any fun f => decide (f ≤ priorityUntil registered agreedForFinal)

/-- An agreed date can only shorten the three years. -/
theorem three_years_at_most (registered : Date) (agreed : Option Date) :
    priorityUntil registered agreed ≤ plainExpiry registered (.years 3) := by
  unfold priorityUntil
  cases agreed with
  | none => exact Int.le_refl _
  | some d =>
      show (Date.min _ _).toEpochDays ≤ _
      unfold Date.min
      split
      · assumption
      · exact Int.le_refl _

/-- A final contract agreed for four years after the registration comes too late to keep the priority. -/
theorem long_preliminary_loses_priority :
    priorityUntil ⟨2026, 3, 2⟩ (some ⟨2030, 3, 4⟩) = ⟨2029, 3, 2⟩ ∧
    buyerPrevails ⟨2026, 3, 2⟩ (some ⟨2030, 3, 4⟩) (some ⟨2030, 3, 4⟩) ⟨2026, 6, 1⟩ = false := by decide

/-- What a preliminary for part of a building to be built must state to be registered.
    [RD:1942:262 art. 2645-bis] «devono indicare, per essere trascritti, la superficie utile della porzione di
    edificio e la quota del diritto spettante al promissario acquirente relativa all'intero costruendo
    edificio espressa in millesimi» -/
def portionRegistrable (usefulAreaStated shareInThousandthsStated : Bool) : Bool :=
  usefulAreaStated && shareInThousandthsStated

/-- Whether a difference in area or share between the preliminary and the building has no effect; both in the same
    unit. [RD:1942:262 art. 2645-bis] «L'eventuale differenza di superficie o di quota contenuta nei limiti di un
    ventesimo rispetto a quelle indicate nel contratto preliminare non produce effetti.» -/
def differenceIgnored (stated actual : Nat) : Bool :=
  decide (20 * (max stated actual - min stated actual) ≤ stated)

/-- [RD:1942:262 art. 2645-bis] «si intende esistente l'edificio nel quale sia stato eseguito il rustico,
    comprensivo delle mura perimetrali delle singole unita', e sia stata completata la copertura» -/
def buildingExists (shellWithWallsOfUnits roofCompleted : Bool) : Bool := shellWithWallsOfUnits && roofCompleted

/-! ### Assets tied to a purpose -/

inductive PurposeDuration where
  | years (n : Nat)
  | lifeOfBeneficiary
  deriving DecidableEq, Repr

/-- Whether the act can be registered, so that third parties are bound by the purpose.
    [RD:1942:262 art. 2645-ter] «Gli atti in forma pubblica con cui beni immobili o beni mobili iscritti in pubblici
    registri sono destinati, per un periodo non superiore a novanta anni o per la durata della vita della
    persona fisica beneficiaria, alla realizzazione di interessi meritevoli di tutela»
    [RD:1942:262 art. 2645-ter] «possono essere trascritti al fine di rendere opponibile ai terzi il vincolo di
    destinazione» -/
def purposeRegistrable (f : Form) (duration : PurposeDuration) (worthyInterest : Finding) : Option Bool :=
  let inTime := match duration with
    | .years n => decide (n ≤ 90)
    | .lifeOfBeneficiary => true
  if f == .publicDeed && inTime then worthyInterest.decide true false else some false

/-- An authenticated private writing, which is enough for a preliminary, is not enough here. -/
theorem purpose_needs_public_deed (d : PurposeDuration) (i : Finding) :
    preliminaryRegistered .ownership .authenticated false = true ∧
    purposeRegistrable .authenticated d i = some false := ⟨rfl, rfl⟩

/-- Whether a creditor can seize the assets so tied. `seizureFirst`: the seizure is earlier than the registration.
    [RD:1942:262 art. 2645-ter] «possono costituire oggetto di esecuzione, salvo quanto previsto dall'articolo 2915,
    primo comma, solo per debiti contratti per tale scopo»
    [RD:1942:262 art. 2915] «Non hanno effetto in pregiudizio del creditore pignorante e dei creditori che
    intervengono nell'esecuzione gli atti che importano vincoli di indisponibilita', se non sono stati
    trascritti prima del pignoramento» -/
def seizable (debtForThePurpose seizureFirst : Bool) : Bool := debtForThePurpose || seizureFirst

end ItalianLaw.Civil.RealEstate
