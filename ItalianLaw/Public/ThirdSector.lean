import ItalianLaw.Business.Meetings
import ItalianLaw.Civil.Breach
import ItalianLaw.Civil.ContractForm

/-!
# The third sector and social enterprises

Which bodies may enter, activities, form and contents of the deed, least assets, members, votes and organs: D.Lgs. 117/2017
(the Code), and what D.Lgs. 112/2017 says on the same points for social enterprises. Volunteers and workers, the ban on
distributing profits, the end of the body and the control of social enterprises are in `Public/ThirdSectorConduct.lean`.

    COVERS DLGS:2017:117 1-55
    COVERS DLGS:2017:112 1-2
    COVERS DLGS:2017:112 5-6
    LEFT OUT DLGS:2017:117 1, 2: aims and principles
    LEFT OUT DLGS:2017:117 7, 10: fund raising follows guidelines set by decree; assets set aside for one business follow the Civil Code
    LEFT OUT DLGS:2017:117 8, 9, 16, 17, 18, 33, 36, 50: in Public/ThirdSectorConduct.lean
    LEFT OUT DLGS:2017:117 11: duty to register, and effect of the register of enterprises for social enterprises
    LEFT OUT DLGS:2017:117 13, 14, 15: accounts, social report and books; no clause is decided
    LEFT OUT DLGS:2017:117 19, 55: how public bodies promote volunteering and involve the bodies
    LEFT OUT DLGS:2017:117 27, 28, 29: refer to the Civil Code for conflicts of interest, liability and complaints
    LEFT OUT DLGS:2017:117 38, 39: resources and social report of philanthropic bodies
    LEFT OUT DLGS:2017:117 40, 42, 43, 44: references to the laws on social enterprises, social cooperatives and mutual aid societies
    LEFT OUT DLGS:2017:117 45, 48, 49, 51, 53, 54: how the register is kept, reviewed and was first filled
    LEFT OUT DLGS:2017:112 1: deeds that serve only the members, and social cooperatives, are in Public/ThirdSectorConduct.lean
    LEFT OUT DLGS:2017:112 6: the name must contain the words that say it is a social enterprise, as in `nameMet`

General law: for what these acts do not say the Civil Code applies, as far as it is compatible (art. 3 of the Code), so
`Civil/Associations.lean` is the next place to look: withdrawal and exclusion of members, majorities, debts of an
association without legal personality. Cooperatives: `Business/Cooperatives.lean`; the law of 1991 on social cooperatives is
not modelled.
-/

namespace ItalianLaw.Public.ThirdSector

open ItalianLaw.Core
open ItalianLaw.Civil.Breach (conjunction)
open ItalianLaw.Civil.ContractForm (Form known)

/-! ## Who may be a body of the third sector -/

inductive Category where
  /-- *Organizzazione di volontariato*, ODV. -/
  | volunteerOrganisation
  /-- *Associazione di promozione sociale*, APS. -/
  | socialPromotion
  | philanthropic
  | socialEnterprise
  /-- *Rete associativa*. -/
  | network
  /-- *Societa' di mutuo soccorso*, under a law of 1886. -/
  | mutualAid
  | other
  deriving DecidableEq, Repr

inductive Shape where
  | recognisedAssociation | unrecognisedAssociation | foundation
  /-- A company of Book V of the Civil Code. -/
  | company (onlyMemberIsOneNaturalPerson : Bool)
  | otherPrivateBody
  deriving DecidableEq, Repr

/-- Whether a body of this shape fits the category; `none` for the mutual aid societies, which follow a law of their own.
    [DLGS:2017:117 art. 32] «costituiti in forma di associazione, riconosciuta o non riconosciuta»
    [DLGS:2017:117 art. 35] «costituiti in forma di associazione, riconosciuta o non riconosciuta»
    [DLGS:2017:117 art. 41] «costituiti in forma di associazione, riconosciuta o non riconosciuta»
    [DLGS:2017:117 art. 37] «costituiti in forma di associazione riconosciuta o di fondazione»
    [DLGS:2017:117 art. 4] «le associazioni, riconosciute o non riconosciute, le fondazioni e gli altri enti di carattere
    privato diversi dalle societa'»
    [DLGS:2017:112 art. 1] «tutti gli enti privati, inclusi quelli costituiti nelle forme di cui al libro V del codice
    civile»
    [DLGS:2017:112 art. 1] «Non possono acquisire la qualifica di impresa sociale le societa' costituite da un unico socio
    persona fisica» -/
def shapeFits : Category → Shape → Option Bool
  | .mutualAid, _ => none
  | .volunteerOrganisation, s | .socialPromotion, s | .network, s =>
    some (s = .recognisedAssociation || s = .unrecognisedAssociation)
  | .philanthropic, s => some (s = .recognisedAssociation || s = .foundation)
  | .socialEnterprise, .company single => some (!single)
  | .socialEnterprise, _ => some true
  | .other, .company _ => some false
  | .other, _ => some true

/-- Apart from the mutual aid societies, a company can enter the third sector only as a social enterprise. -/
theorem company_only_as_social_enterprise (c : Category) (single : Bool)
    (h : shapeFits c (.company single) = some true) : c = .socialEnterprise := by
  cases c <;> simp_all [shapeFits]

/-- Whether a body is shut out because of what it is or who controls it. `listed`: public administration, political
    association, trade union, professional association or association of employers.
    [DLGS:2017:117 art. 4] «Non sono enti del Terzo settore le amministrazioni pubbliche», «le formazioni e le associazioni
    politiche, i sindacati, le associazioni professionali e di rappresentanza di categorie economiche, le associazioni di
    datori di lavoro, nonche' gli enti sottoposti a direzione e coordinamento o controllati dai suddetti enti, ad
    esclusione dei soggetti operanti nel settore della protezione civile»
    `outsideTheBan`: volunteer fire brigades of Trento, Bolzano and Aosta, and private bodies that come from the former
    public charities. [DLGS:2017:117 art. 4] «Sono esclusi dall'ambito di applicazione del presente comma i corpi volontari
    dei vigili del fuoco»
    `none`: a body of the list itself that works in civil protection. The exception can belong to the controlled bodies, the
    last of the list, or to the whole list; art. 32(4) speaks of municipal groups of civil protection as members. -/
def shutOut (listed controlledByListed civilProtection outsideTheBan : Bool) : Option Bool :=
  if outsideTheBan then some false
  else if listed then (if civilProtection then none else some true)
  else some (controlledByListed && !civilProtection)

/-- Whether the law applies to a foundation of banking origin. [DLGS:2017:117 art. 3] «Salvo quanto previsto dal Capo II
    del Titolo VIII, le disposizioni del presente Codice non si applicano agli enti di cui al decreto legislativo 17
    maggio 1999, n. 153.»
    [DLGS:2017:112 art. 1] «Le disposizioni del presente decreto non si applicano agli enti di cui al decreto legislativo 17 maggio
    1999, n. 153.» -/
def codeApplies (bodyOfDecree153of1999 : Bool) : Bool := !bodyOfDecree153of1999

/-- Conditions to be a body of the third sector, registration included.
    [DLGS:2017:117 art. 4] «costituiti per il perseguimento, senza scopo di lucro, di finalita' civiche, solidaristiche e di
    utilita' sociale mediante lo svolgimento, in via esclusiva o principale, di una o piu' attivita' di interesse generale»,
    «ed iscritti nel registro unico nazionale del Terzo settore»
    [DLGS:2017:117 art. 11] «Per le imprese sociali, l'iscrizione nell'apposita sezione del registro delle imprese soddisfa il
    requisito» -/
def isThirdSector (shape : Option Bool) (isShutOut nonProfit registered : Bool)
    (civicPurpose mainlyGeneralInterest : Finding) : Option Bool :=
  if isShutOut || !nonProfit || !registered then some false
  else shape.bind fun ok => if ok then conjunction [civicPurpose, mainlyGeneralInterest] else some false

/-- Without registration an association is no body of the third sector, whatever its statute says. -/
theorem not_without_registration (s : Option Bool) (x n : Bool) (p g : Finding) :
    isThirdSector s x n false p g = some false := by simp [isThirdSector]

/-- Form of the internal rule by which a recognised religious body carries on such activities.
    [DLGS:2017:117 art. 4] «a condizione che per tali attivita' adottino un regolamento, in forma di atto pubblico o
    scrittura privata autenticata»
    [DLGS:2017:112 art. 1] «adottino un regolamento, in forma di atto pubblico o scrittura privata autenticata» -/
def religiousRuleForm (f : Form) : Bool := f = .publicDeed || f = .authenticated

/-! ## Activities -/

/-- The activities of the two lists, letters of art. 5 of the Code.
    [DLGS:2017:117 art. 5] «interventi e servizi sociali», «interventi e prestazioni sanitarie», «prestazioni
    socio-sanitarie», «educazione, istruzione e formazione professionale», «salvaguardia e al miglioramento delle condizioni
    dell'ambiente», «alla tutela degli animali e alla prevenzione del randagismo», «condivisione di energia da fonti
    rinnovabili a fini di autoconsumo», «tutela e valorizzazione del patrimonio culturale e del paesaggio», «formazione
    universitaria e post-universitaria», «ricerca scientifica di particolare interesse sociale», «attivita' culturali,
    artistiche o ricreative di interesse sociale», «radiodiffusione sonora a carattere comunitario», «attivita' turistiche
    di interesse sociale, culturale o religioso», «formazione extra-scolastica», «servizi strumentali ad enti del Terzo
    settore», «cooperazione allo sviluppo», «filiere del commercio equo e solidale», «reinserimento nel mercato del lavoro»,
    «alloggio sociale», «accoglienza umanitaria ed integrazione sociale dei migranti», «agricoltura sociale», «attivita'
    sportive dilettantistiche», «beneficenza, sostegno a distanza», «promozione della cultura della legalita'», «promozione e
    tutela dei diritti umani, civili, sociali e politici», «adozione internazionale», «protezione civile»,
    «riqualificazione di beni pubblici inutilizzati»
    [DLGS:2017:112 art. 2] «microcredito», «salvaguardia e al miglioramento delle condizioni dell'ambiente» -/
inductive Activity where
  | socialServices | health | socioSanitary | education | environment | animals | energySharing | heritage | university
  | research | culture | communityRadio | tourism | extraSchool | servicesToSector | development | fairTrade
  | workInsertion | housing | migrants | socialFarming | amateurSport | charity | legality | rights | adoption
  | civilProtection | reuseOfAssets | microcredit
  /-- [DLGS:2017:117 art. 5] «con esclusione dell'attivita', esercitata abitualmente, di raccolta e riciclaggio dei
      rifiuti urbani, speciali e pericolosi» -/
  | habitualWasteCollection
  deriving DecidableEq, Repr

/-- Whether the activity is on the list, for social enterprises (art. 2 of D.Lgs. 112/2017) or for the others (art. 5 of the
    Code). It counts only [DLGS:2017:117 art. 5] «se svolte in conformita' alle norme particolari che ne disciplinano
    l'esercizio». The lists can be extended by decree; these are the printed ones. -/
def onList (socialEnterprise : Bool) : Activity → Bool
  | .habitualWasteCollection => false
  | .microcredit => socialEnterprise
  | .animals | .charity | .legality | .rights | .adoption | .civilProtection => !socialEnterprise
  | _ => true

/-- Whether a body that renders services to others of the sector is made up as letter m) asks.
    [DLGS:2017:117 art. 5] «resi da enti composti in misura non inferiore al settanta per cento da enti del Terzo settore»
    [DLGS:2017:112 art. 2] «in misura non inferiore al settanta per cento da imprese sociali o da altri enti del Terzo settore» -/
def servesTheSector (members ofTheSector : Nat) : Bool := decide (7 * members ≤ 10 * ofTheSector)

/-- An activity stands on one list and not on the other in exactly seven cases. An association that lives of charity
    or of civil protection is no social enterprise because of that object; it can still be one because of the persons it
    employs (`employsEnough`). -/
theorem lists_differ (a : Activity) : onList true a ≠ onList false a ↔
    a ∈ [.microcredit, .animals, .charity, .legality, .rights, .adoption, .civilProtection] := by
  cases a <;> decide

/-- Whether other activities may be exercised. How far they are secondary depends on a ministerial decree.
    [DLGS:2017:117 art. 6] «a condizione che l'atto costitutivo o lo statuto lo consentano e siano secondarie e strumentali
    rispetto alle attivita' di interesse generale, secondo criteri e limiti definiti con decreto»
    [DLGS:2017:117 art. 6] «e' fatta salva l'applicazione dell'articolo 9, comma 1-bis» — for amateur sport, not
    modelled. -/
def otherActivities (statuteAllows : Bool) (secondaryAndInstrumental : Finding) : Option Bool :=
  if statuteAllows then secondaryAndInstrumental.decide true false else some false

/-- Whether the activity of general interest is the main one of a social enterprise.
    [DLGS:2017:112 art. 2] «si intende svolta in via principale l'attivita' per la quale i relativi ricavi siano superiori al
    settanta per cento dei ricavi complessivi dell'impresa sociale, secondo criteri di computo definiti con decreto» (what counts
    as revenue is left to the caller). -/
def mainActivity (its total : NatCents) : Bool := decide (total * 70 < its * 100)

/-- Whether an enterprise with any object is of general interest because of whom it employs. `very`: very disadvantaged
    workers engaged for no more than 24 months; `others`: disadvantaged, disabled, protected or homeless persons.
    [DLGS:2017:112 art. 2] «un numero di persone di cui alle lettere a) e b) non inferiore al trenta per cento dei
    lavoratori. Ai fini del computo di questa percentuale minima, i lavoratori di cui alla lettera a) non possono contare per
    piu' di un terzo e per piu' di ventiquattro mesi dall'assunzione.»
    Reading adopted: a third of the least percentage, a tenth of the workers. The other reading, a third of the
    persons counted, gives the same answer: `third_of_what`. -/
def employsEnough (workers very others : Nat) : Bool := decide (3 * workers ≤ 10 * others + min (10 * very) workers)

theorem third_of_what (workers very others : Nat) :
    employsEnough workers very others = true ↔ 3 * workers ≤ 5 * (2 * others + min (2 * very) others) := by
  simp only [employsEnough, decide_eq_true_eq]
  omega

/-! ## Form, contents, name -/

inductive Deed where
  /-- The enterprise must be founded by public deed. -/
  | publicDeedNeeded
  /-- The notary who received the deed files it. -/
  | throughNotary
  /-- No form is named, but the deed has to be deposited with the application. -/
  | documentToDeposit
  deriving DecidableEq, Repr

/-- How the deed has to be made.
    [DLGS:2017:112 art. 5] «L'impresa sociale e' costituita con atto pubblico.»
    [DLGS:2017:117 art. 22] «Il notaio che ha ricevuto l'atto costitutivo di una associazione o di una fondazione del Terzo
    settore, o la pubblicazione di un testamento con il quale si dispone una fondazione del Terzo settore»
    [DLGS:2017:117 art. 47] «Salvo quanto previsto dall'articolo 22, la domanda di iscrizione nel Registro unico nazionale del
    Terzo settore e' presentata dal rappresentante legale dell'ente», «depositando l'atto costitutivo, lo statuto ed
    eventuali allegati» -/
def deedFor (socialEnterprise wantsLegalPersonality : Bool) : Deed :=
  if socialEnterprise then .publicDeedNeeded
  else if wantsLegalPersonality then .throughNotary else .documentToDeposit

inductive Item where
  | name | nonProfitAndPurposes | activity | seat | organisation | firstOrgans | devolution
  | initialAssets | memberRights | admission
  deriving DecidableEq, Repr

/-- What the deed must state. The duration only if there is one.
    [DLGS:2017:117 art. 21] «L'atto costitutivo deve indicare la denominazione dell'ente; l'assenza di scopo di lucro e le
    finalita' civiche, solidaristiche e di utilita' sociale perseguite; l'attivita' di interesse generale che costituisce
    l'oggetto sociale; la sede legale il patrimonio iniziale ai fini dell'eventuale riconoscimento della personalita'
    giuridica; le norme sull'ordinamento, l'amministrazione e la rappresentanza dell'ente; i diritti e gli obblighi degli
    associati, ove presenti; i requisiti per l'ammissione di nuovi associati, ove presenti», «la nomina dei primi componenti
    degli organi sociali obbligatori», «le norme sulla devoluzione del patrimonio residuo in caso di scioglimento o di
    estinzione»
    [DLGS:2017:117 art. 20] «Le disposizioni del presente titolo si applicano a tutti gli enti del Terzo settore costituiti in
    forma di associazione, riconosciuta o non riconosciuta, o di fondazione.» -/
def required (hasMembers wantsLegalPersonality : Bool) : List Item :=
  [.name, .nonProfitAndPurposes, .activity, .seat, .organisation, .firstOrgans, .devolution]
    ++ (if wantsLegalPersonality then [.initialAssets] else [])
    ++ (if hasMembers then [.memberRights, .admission] else [])

def missing (hasMembers wantsLegalPersonality : Bool) (stated : List Item) : List Item :=
  (required hasMembers wantsLegalPersonality).filter (!stated.contains ·)

/-- Rules on what is left at the end are needed here; for an association of the Civil Code they are optional (art. 16). -/
theorem devolution_always_required (m p : Bool) : Item.devolution ∈ required m p := by
  cases m <;> cases p <;> decide

/-- Which clause counts if deed and statute differ. [DLGS:2017:117 art. 21] «In caso di contrasto tra le clausole dell'atto
    costitutivo e quelle dello statuto prevalgono le seconde.» -/
def clauseThatCounts {α : Type} (deed statute : Option α) : Option α := statute <|> deed

/-- Whether the name carries the words that the law asks for. `sector`: ente del Terzo settore or ETS; `own`: the words of
    the category.
    [DLGS:2017:117 art. 12] «La denominazione sociale, in qualunque modo formata, deve contenere l'indicazione di ente del Terzo
    settore o l'acronimo ETS.»
    [DLGS:2017:117 art. 32] «La denominazione sociale deve contenere l'indicazione di organizzazione di volontariato o
    l'acronimo ODV.»
    [DLGS:2017:117 art. 35] «La denominazione sociale deve contenere l'indicazione di associazione di promozione sociale o
    l'acronimo APS.»
    [DLGS:2017:117 art. 37] «La denominazione sociale deve contenere l'indicazione di ente filantropico.»
    `none`: only the words of the category. Art. 12 speaks of all bodies; by [DLGS:2017:117 art. 3] «ove non derogate ed in
    quanto compatibili» it is not said whether the special words take the place of the general ones. Mutual aid
    societies have a law of their own.
    [DLGS:2017:117 art. 12] «La disposizione di cui al comma 1 non si applica agli enti di cui all'articolo 4, comma 3.» (Religious
    bodies.) -/
def nameMet (c : Category) (religiousBody sector own : Bool) : Option Bool :=
  if religiousBody then some true
  else match c with
    | .volunteerOrganisation | .socialPromotion | .philanthropic | .socialEnterprise =>
      if !own then some false else if sector then some true else none
    | .network | .other => some sector
    | .mutualAid => none

/-! ## Legal personality -/

/-- Whether the rules of D.P.R. 361/2000 on recognition still govern a body with legal personality.
    [DLGS:2017:117 art. 22] «in deroga al decreto del Presidente della Repubblica 10 febbraio 2000, n. 361, acquistare la personalita'
    giuridica mediante l'iscrizione nel registro unico nazionale del Terzo settore»
    [DLGS:2017:117 art. 22] «le predette associazioni e fondazioni non perdono la personalita' giuridica acquisita con la pregressa
    iscrizione e non si applicano le disposizioni di cui al citato decreto» (as long as the body is registered here). -/
def generalRecognitionRules (inThirdSectorRegister : Bool) : Bool := !inThirdSectorRegister

/-- Least assets for legal personality, liquid and available.
    [DLGS:2017:117 art. 22] «una somma liquida e disponibile non inferiore a 15.000 euro per le associazioni e a 30.000 euro
    per le fondazioni» -/
def minimumAssets (foundation : Bool) : NatCents := if foundation then euros 30000 else euros 15000

/-- Whether the assets suffice. [DLGS:2017:117 art. 22] «Se tale patrimonio e' costituito da beni diversi dal denaro, il loro
    valore deve risultare da una relazione giurata, allegata all'atto costitutivo, di un revisore legale o di una societa' di
    revisione legale»
    Reading adopted: money and goods may be added up; the paragraph speaks of assets in money and of assets in goods, not of
    a mixture. -/
def assetsSuffice (foundation : Bool) (cash inKind : NatCents) (swornReport : Bool) : Bool :=
  decide (minimumAssets foundation ≤ cash + if swornReport then inKind else 0)

/-- Goods without a sworn report count for nothing. -/
theorem goods_without_report (f : Bool) (goods : NatCents) : assetsSuffice f 0 goods false = false := by
  cases f <;> rfl

/-- Whether losses oblige the organs to rebuild the assets, transform, go on without personality, merge or dissolve.
    [DLGS:2017:117 art. 22] «Quando risulta che il patrimonio minimo di cui al comma 4 e' diminuito di oltre un terzo in
    conseguenza di perdite» -/
def mustReact (foundation : Bool) (assetsAfterLosses : NatCents) : Bool :=
  decide (3 * assetsAfterLosses < 2 * minimumAssets foundation)

/-- An association must react below 10 000 euros, a foundation below 20 000. -/
theorem reaction_thresholds (n : Nat) :
    (mustReact false n = true ↔ n < euros 10000) ∧ (mustReact true n = true ↔ n < euros 20000) := by
  simp only [mustReact, decide_eq_true_eq]
  constructor
  · show 3 * n < 2 * (15000 * 100) ↔ n < 10000 * 100
    omega
  · show 3 * n < 2 * (30000 * 100) ↔ n < 20000 * 100
    omega

/-- Whether a change of the statute has effect (bodies with legal personality).
    [DLGS:2017:117 art. 22] «Le modificazioni dell'atto costitutivo e dello statuto devono risultare da atto pubblico e
    diventano efficaci con l'iscrizione nel registro unico nazionale del Terzo settore.» -/
def changeEffective (f : Form) (registered : Bool) : Bool := f = .publicDeed && registered

inductive Route where
  /-- Application of the legal representative. -/
  | representative
  /-- The notary finds the conditions met and files the deed. -/
  | notary
  /-- The notary has refused and the founders apply themselves. -/
  | againstNotary
  deriving DecidableEq, Repr

/-- What sixty days of silence of the office mean: accepted (`some true`), refused, or not said. It is no silence if the
    office has asked for more documents; on the first route the sixty days then start again when they are filed.
    [DLGS:2017:117 art. 47] «Decorsi sessanta giorni dalla presentazione della domanda o dalla presentazione della domanda completata
    o rettificata ovvero della documentazione integrativa», «la domanda di iscrizione s'intende accolta»
    [DLGS:2017:117 art. 22] «Se nel termine di sessanta giorni dalla presentazione della domanda l'ufficio del registro non
    comunica ai richiedenti il motivato diniego, ovvero non chiede di integrare la documentazione o non provvede
    all'iscrizione, questa si intende negata.» -/
def silenceMeans : Route → Option Bool
  | .representative => some true
  | .againstNotary => some false
  | .notary => none

/-- FINDING: the same office, the same register and the same sixty days, but opposite effects of silence: for a body that asks
    without personality it is accepted, for founders whom the notary turned down it is refused. -/
theorem silence_has_two_meanings :
    silenceMeans .representative = some true ∧ silenceMeans .againstNotary = some false := ⟨rfl, rfl⟩

/-- Last of the sixty days, from the filing of the application or, on the first route, of what completes it. -/
def silenceComplete (filed : Date) : Date := plainExpiry filed (.days 60)

/-- Days within which the notary files the deed, and within which the founders may apply after his refusal.
    [DLGS:2017:117 art. 22] «entro venti giorni presso il competente ufficio del registro unico nazionale del Terzo settore»
    [DLGS:2017:117 art. 22] «nei trenta giorni successivi al ricevimento della comunicazione del notaio» -/
def notaryFilesBy (deed : Date) : Date := plainExpiry deed (.days 20)
def foundersApplyBy (refusalReceived : Date) : Date := plainExpiry refusalReceived (.days 30)

/-- Whether members or directors are spared the debts of the body. For an association without personality see
    `Civil.Associations.answersForDebts`.
    [DLGS:2017:117 art. 22] «Nelle fondazioni e nelle associazioni riconosciute come persone giuridiche, per le obbligazioni
    dell'ente risponde soltanto l'ente con il suo patrimonio.» -/
def onlyBodyAnswers (legalPersonality : Bool) : Option Bool := if legalPersonality then some true else none

/-- Whether an act that had to be registered or deposited can be held against a third party; `none` on the day of
    publication itself.
    [DLGS:2017:117 art. 52] «sono opponibili ai terzi soltanto dopo la relativa pubblicazione nel Registro stesso, a meno che
    l'ente provi che i terzi ne erano a conoscenza», «Per le operazioni compiute entro il quindicesimo giorno dalla
    pubblicazione di cui al comma 1, gli atti non sono opponibili ai terzi che provino di essere stati nella impossibilita' di
    averne conoscenza.» -/
def opposable (published : Option Date) (operation : Date) (knew couldNotKnow : Bool) : Option Bool :=
  if knew then some true
  else match published with
    | none => some false
    | some p =>
      let days := p.daysBetween operation
      if days < 0 || (days ≤ 15 && couldNotKnow) then some false
      else if days = 0 then none else some true

/-- Whether a body may stand in several sections of the register. [DLGS:2017:117 art. 46] «Ad eccezione delle reti associative,
    nessun ente puo' essere contemporaneamente iscritto in due o piu' sezioni.» -/
def severalSections (c : Category) : Bool := c = .network

/-! ## Members -/

/-- Whether there are enough members to found an ODV or an APS: natural persons, or bodies of the same kind.
    [DLGS:2017:117 art. 32] «da un numero non inferiore a sette persone fisiche o a tre organizzazioni di volontariato»
    [DLGS:2017:117 art. 35] «da un numero non inferiore a sette persone fisiche o a tre associazioni di promozione sociale» -/
def enoughFounders (persons sameKind : Nat) : Bool := decide (7 ≤ persons) || decide (3 ≤ sameKind)

/-- Last day to come back to the least number, before the body is struck off (it may ask for another section).
    [DLGS:2017:117 art. 32] «esso deve essere integrato entro un anno, trascorso il quale l'organizzazione di volontariato e'
    cancellata dal Registro»
    [DLGS:2017:117 art. 35] «esso deve essere integrato entro un anno»
    [DLGS:2017:117 art. 41] «esso deve essere reintegrato entro un anno» (networks) -/
def restoreNumberBy (fellBelow : Date) : Date := plainExpiry fellBelow (.years 1)

/-- Whether the deed may accept this many other bodies as members. `sportPromotion`: a body of sport promotion recognised by
    CONI, only for APS.
    [DLGS:2017:117 art. 32] «a condizione che il loro numero non sia superiore al cinquanta per cento del numero delle
    organizzazioni di volontariato»
    [DLGS:2017:117 art. 35] «a condizione che il loro numero non sia superiore al cinquanta per cento del numero delle
    associazioni di promozione sociale»
    [DLGS:2017:117 art. 35] «Il comma 3 non si applica agli enti di promozione sportiva riconosciuti dal CONI che associano un
    numero non inferiore a cinquecento associazioni di promozione sociale.»
    For civil protection the municipal, intermunicipal and provincial groups are not counted (art. 32(4)).
    Reading adopted: `sameKind` counts the ODV or APS that are members. The articles do not write "members", but no other
    number of organisations is at hand. -/
def otherBodiesAdmitted (sportPromotion : Bool) (others sameKind : Nat) : Bool :=
  (sportPromotion && decide (500 ≤ sameKind)) || decide (2 * others ≤ sameKind)

/-- FINDING: the limit is measured on the member organisations only, as read in `otherBodiesAdmitted`. An ODV whose members
    are natural persons, however many, can accept no body that is not an ODV, and one with a single ODV among its members
    cannot either; it has to take in two ODV first. The same holds for an APS. -/
theorem founded_by_persons_admits_no_body (sport : Bool) (others sameKind : Nat) (h : sameKind ≤ 1) :
    otherBodiesAdmitted sport others sameKind = true ↔ others = 0 := by
  have : ¬ 500 ≤ sameKind := by omega
  simp [otherBodiesAdmitted, this]
  omega

/-- Clauses that keep an association from being an APS.
    [DLGS:2017:117 art. 35] «dispongono limitazioni con riferimento alle condizioni economiche e discriminazioni di qualsiasi
    natura in relazione all'ammissione degli associati o prevedono il diritto di trasferimento, a qualsiasi titolo, della quota
    associativa o che, infine, collegano, in qualsiasi forma, la partecipazione sociale alla titolarita' di azioni o quote di
    natura patrimoniale» -/
def clausesFitPromotion (economicLimitsOrDiscrimination shareTransferable tiedToShares : Bool) : Bool :=
  !economicLimitsOrDiscrimination && !shareTransferable && !tiedToShares

/-- Whether an association has the numbers of a network, or of a national one. It must also coordinate, protect, represent or
    support its members (art. 41(1)(b)). `regions`: with seats, autonomous provinces included. Bodies that belong to it only
    through its members count too.
    [DLGS:2017:117 art. 41] «un numero non inferiore a 100 enti del Terzo settore, o, in alternativa, almeno 20 fondazioni del
    Terzo settore, le cui sedi legali o operative siano presenti in almeno cinque regioni o province autonome»
    [DLGS:2017:117 art. 41] «un numero non inferiore a 500 enti del Terzo settore o, in alternativa, almeno 100 fondazioni del
    Terzo settore, le cui sedi legali o operative siano presenti in almeno dieci regioni o province autonome» -/
def isNetwork (national : Bool) (bodies foundations regions : Nat) : Bool :=
  if national then (decide (500 ≤ bodies) || decide (100 ≤ foundations)) && decide (10 ≤ regions)
  else (decide (100 ≤ bodies) || decide (20 ≤ foundations)) && decide (5 ≤ regions)

theorem national_is_network (b f r : Nat) (h : isNetwork true b f r = true) : isNetwork false b f r = true := by
  simp only [isNetwork, ite_true, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
  omega

/-- Last day to give reasons for a refused application, and for the applicant to go to the meeting. `own`: another term or
    another rule of the statute.
    [DLGS:2017:117 art. 23] «Se l'atto costitutivo o lo statuto non dispongono diversamente, l'organo competente ai sensi del comma
    1 deve entro sessanta giorni motivare la deliberazione di rigetto della domanda di ammissione e comunicarla agli
    interessati.» «chi ha proposto la domanda puo' entro sessanta giorni dalla comunicazione della deliberazione di rigetto
    chiedere che sull'istanza si pronunci, l'assemblea o un altro organo eletto dalla medesima» -/
def admissionTerm (own : Option Span) (from' : Date) : Date := plainExpiry from' (own.getD (.days 60))

/-! ## The meeting of an association -/

/-- Whether a member may vote. [DLGS:2017:117 art. 24] «hanno diritto di voto tutti coloro che sono iscritti da almeno tre mesi nel
    libro degli associati, salvo che l'atto costitutivo o lo statuto non dispongano diversamente» -/
def mayVote (ownRule : Option Bool) (entered meeting : Date) : Bool :=
  ownRule.getD (decide ((plainExpiry entered (.months 3)).toEpochDays ≤ meeting.toEpochDays))

/-- Whether a clause that gives a member this many votes stands. More than one vote must be in proportion to the members of
    that body.
    [DLGS:2017:117 art. 24] «Ciascun associato ha un voto. Agli associati che siano enti del Terzo settore l'atto costitutivo o lo
    statuto possono attribuire piu' voti, sino ad un massimo di cinque, in proporzione al numero dei loro associati o
    aderenti.»
    [DLGS:2017:117 art. 41] «possono disciplinare il diritto di voto degli associati in assemblea anche in deroga a quanto stabilito
    dall'articolo 24, comma 2» (networks: within the principles of democracy and equality of paragraph 7, so `none`). -/
def votesClauseStands (network memberIsThirdSectorBody proportional : Bool) (votes : Nat) : Option Bool :=
  if votes = 1 then some true
  else if network then none
  else some (memberIsThirdSectorBody && proportional && decide (2 ≤ votes) && decide (votes ≤ 5))

/-- A natural person never has more than one vote, outside a network. -/
theorem one_person_one_vote (p : Bool) (votes : Nat) :
    votesClauseStands false false p votes = some true ↔ votes = 1 := by
  by_cases h : votes = 1 <;> simp [votesClauseStands, h]

/-- Greatest number of members whom one member can represent.
    [DLGS:2017:117 art. 24] «Ciascun associato puo' rappresentare sino ad un massimo di tre associati nelle associazioni con un numero
    di associati inferiore a cinquecento e di cinque associati in quelle con un numero di associati non inferiore a
    cinquecento.» -/
def proxyLimit (members : Nat) : Nat := if members < 500 then 3 else 5

/-- Whether a clause on proxies stands: it may forbid them or lower the number, and only a network may raise it.
    [DLGS:2017:117 art. 24] «Se l'atto costitutivo o lo statuto non dispongono diversamente, ciascun associato puo' farsi rappresentare
    nell'assemblea da un altro associato mediante delega scritta»
    [DLGS:2017:117 art. 41] «possono disciplinare le modalita' e i limiti delle deleghe di voto in assemblea anche in deroga a quanto
    stabilito dall'articolo 24, comma 3»
    Reading adopted: the greatest number stands in a sentence without the reservation for another rule, so the
    statute cannot raise it. The other reading extends the reservation to the whole paragraph. `none`: a network above the
    number, which must still respect the principles of paragraph 7. -/
def proxyClauseStands (network : Bool) (members allowed : Nat) : Option Bool :=
  if allowed ≤ proxyLimit members then some true else if network then none else some false

/-- Whether members may take part and vote from a distance; in this wording since 3 August 2024.
    [DLGS:2017:117 art. 24] «Salvo che l'atto costitutivo o lo statuto non lo vietino espressamente, gli associati possono intervenire
    all'assemblea mediante mezzi di telecomunicazione ed esprimere il voto per via elettronica, purche' sia possibile verificare
    l'identita' dell'associato che partecipa e vota e nel rispetto dei principi di buona fede e di parita' di trattamento» (the
    principles are left to the caller). Voting by letter needs a clause of the statute. -/
def remoteVote (expresslyForbidden identityVerifiable : Bool) : Bool := !expresslyForbidden && identityVerifiable

inductive Matter where
  | organs | auditor | accounts | liability | exclusionOfMembers | amendments | rulesOfMeeting | endOrTransformation
  deriving DecidableEq, Repr

/-- Whether the statute may take a matter from the meeting. `toElectedOrgan`: to an organ elected by the meeting.
    [DLGS:2017:117 art. 25] «delibera sull'esclusione degli associati, se l'atto costitutivo o lo statuto non attribuiscono la
    relativa competenza ad altro organo eletto dalla medesima»
    [DLGS:2017:117 art. 25] «che hanno un numero di associati non inferiore a cinquecento possono disciplinare le competenze
    dell'assemblea anche in deroga a quanto stabilito al comma precedente, nel rispetto dei principi di democraticita', pari
    opportunita' ed eguaglianza di tutti gli associati e di elettivita' delle cariche sociali»
    [DLGS:2017:117 art. 41] «possono disciplinare le competenze dell'assemblea degli associati anche in deroga a quanto stabilito
    dall'articolo 25, comma 1» -/
def mayLeaveMeeting (network : Bool) (members : Nat) (principlesRespected : Finding) (toElectedOrgan : Bool) (m : Matter) :
    Option Bool :=
  if m = .exclusionOfMembers ∧ toElectedOrgan = true then some true
  else if network ∨ 500 ≤ members then principlesRespected.decide true false
  else some false

/-- In a small association only the exclusion of members can go to another organ. -/
theorem only_exclusion_can_move (members : Nat) (h : members < 500) (p : Finding) (e : Bool) (m : Matter) :
    mayLeaveMeeting false members p e m = some true ↔ m = .exclusionOfMembers ∧ e = true := by
  have : ¬ 500 ≤ members := by omega
  unfold mayLeaveMeeting
  by_cases c : m = .exclusionOfMembers ∧ e = true
  · simp [c]
  · rw [ite_eq_right c, ite_eq_right (by simp [this])]
    simp [c]

/-! ## Organs -/

/-- Whether the choice of the directors of an association is lawful. `associated`: natural persons who are members or were
    named by member bodies; `namedByOthers`: appointed by outsiders under the statute.
    [DLGS:2017:117 art. 26] «Salvo quanto previsto dall'articolo 25, comma 2, la nomina degli amministratori spetta
    all'assemblea, fatta eccezione per i primi amministratori che sono nominati nell'atto costitutivo.» «La maggioranza degli
    amministratori e' scelta tra le persone fisiche associate ovvero indicate dagli enti
    giuridici associati.» «In ogni caso, la nomina della maggioranza degli amministratori e', salvo quanto previsto
    dall'articolo 25, comma 2, riservata all'assemblea.»
    [DLGS:2017:117 art. 34] «Tutti gli amministratori delle organizzazioni di volontariato sono scelti tra le persone fisiche associate
    ovvero indicate, tra i propri associati, dagli enti associati.»
    With 500 members or more the statute may set another rule on who appoints. -/
def boardLawful (volunteerOrganisation ownRuleOfLargeAssociation : Bool) (directors associated namedByOthers : Nat) : Bool :=
  (if volunteerOrganisation then decide (directors ≤ associated) else decide (directors < 2 * associated)) &&
    (ownRuleOfLargeAssociation || decide (directors < 2 * (directors - namedByOthers)))

/-- Whether a limit on the power of the directors holds against a third party. [DLGS:2017:117 art. 26] «Le limitazioni del potere di
    rappresentanza non sono opponibili ai terzi se non sono iscritte nel Registro unico nazionale del Terzo settore o se non si
    prova che i terzi ne erano a conoscenza.» -/
def limitOpposable (registered known : Bool) : Bool := registered || known

/-- Whether a member of an organ of an ODV can be paid for the office, beyond his documented expenses.
    [DLGS:2017:117 art. 34] «Ai componenti degli organi sociali, ad eccezione di quelli di cui all'articolo 30, comma 5 che siano in
    possesso dei requisiti di cui all'articolo 2397, secondo comma, del codice civile, non puo' essere attribuito alcun
    compenso, salvo il rimborso delle spese effettivamente sostenute e documentate» -/
def odvOfficePaid (controlOrgan professionallyQualified : Bool) : Bool := controlOrgan && professionallyQualified

open ItalianLaw.Business.Meetings (Year Limits)

/-- Limits for the organ of control, in this wording since 3 August 2024; employees in hundredths.
    [DLGS:2017:117 art. 30] «totale dell'attivo dello stato patrimoniale: 150.000 euro», «entrate comunque denominate: 300.000 euro»,
    «dipendenti occupati in media durante l'esercizio: 7 unita'» -/
def controlLimits : Limits := ⟨euros 150000, euros 300000, 700⟩
/-- [DLGS:2017:117 art. 31] «totale dell'attivo dello stato patrimoniale: 1.500.000 euro», «entrate comunque denominate: 3 milioni di
    euro», «dipendenti occupati in media durante l'esercizio: 20 unita'» -/
def auditLimits : Limits := ⟨euros 1500000, euros 3000000, 2000⟩

/-- Whether two years in a row make the organ (or, with `auditLimits`, the auditor) compulsory for an association.
    [DLGS:2017:117 art. 30] «quando siano superati per due esercizi consecutivi due dei seguenti limiti»
    [DLGS:2017:117 art. 31] «quando superino per due esercizi consecutivi due dei seguenti limiti»
    Assets set aside for one business make both compulsory without the limits.
    Reading adopted: any two of the three limits in each year; the text does not ask that they be the same two in both. -/
def sizeObliges (l : Limits) (earlier later : Year) : Bool :=
  decide (2 ≤ earlier.exceeded l) && decide (2 ≤ later.exceeded l)

/-- Whether an organ of control must be appointed because of what the last two years or the shape say.
    [DLGS:2017:117 art. 30] «Nelle fondazioni del Terzo settore deve essere nominato un organo di controllo, anche monocratico.»
    [DLGS:2017:117 art. 30] «La nomina dell'organo di controllo e' altresi' obbligatoria quando siano stati costituiti patrimoni
    destinati ai sensi dell'articolo 10.» -/
def controlOrganNeeded (foundation assetsSetAside : Bool) (earlier later : Year) : Bool :=
  foundation || assetsSetAside || sizeObliges controlLimits earlier later

/-- Whether two years end the duty. `none`: one limit at most was exceeded in a year, and in some year one was. The words can
    mean that none is exceeded, or that no two are.
    [DLGS:2017:117 art. 30] «L'obbligo di cui al comma 2 cessa se, per due esercizi consecutivi, i predetti limiti non vengono
    superati.» [DLGS:2017:117 art. 31] «Salvo quanto previsto dall'articolo 30, comma 6» (the organ of control may audit). -/
def dutyEnds (l : Limits) (earlier later : Year) : Option Bool :=
  if earlier.exceeded l = 0 ∧ later.exceeded l = 0 then some true
  else if 2 ≤ earlier.exceeded l ∨ 2 ≤ later.exceeded l then some false else none

/-- Whoever needs an auditor because of size needs an organ of control. -/
theorem audit_implies_control (a b : Year) (h : sizeObliges auditLimits a b = true) : sizeObliges controlLimits a b = true := by
  have one : ∀ y : Year, y.exceeded auditLimits ≤ y.exceeded controlLimits := by
    intro y
    have step : ∀ {l l' n : Nat}, l' ≤ l → (if l < n then 1 else 0) ≤ (if l' < n then 1 else 0) := by
      intro l l' n h
      by_cases a : l < n
      · have b : l' < n := by omega
        simp [a, b]
      · simp [a]
    exact Nat.add_le_add (Nat.add_le_add (step (by decide)) (step (by decide))) (step (by decide))
  simp only [sizeObliges, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨Nat.le_trans h.1 (one a), Nat.le_trans h.2 (one b)⟩

end ItalianLaw.Public.ThirdSector
