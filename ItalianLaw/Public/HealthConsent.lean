import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Consent to medical treatment, advance directives, and liability and insurance in health care

Who consents and in what form, what a refusal binds the doctor to, form and force of advance directives (*disposizioni anticipate di
trattamento*, DAT) and of a shared plan of care: L. 219/2017. Liability of hospitals and professionals, the attempt that must come before
an action, recourse against the professional, and what a policy must cover: L. 24/2017, with the decree on the least contents of the
policies (D.M. 232/2023) to which its art. 10 refers.

    COVERS L:2017:219 1-8
    COVERS L:2017:24 1-14
    COVERS DM:2023:232 1-8, 14, 18
    LEFT OUT L:2017:219 1: record of the consent in the medical files, organization and training, special laws on single treatments
    LEFT OUT L:2017:219 7, 8: finance and report to Parliament
    LEFT OUT L:2017:24 1, 2, 3: safety of care, ombudsman and regional centres, observatory
    LEFT OUT L:2017:24 5: how guidelines are made; that professionals follow them, or good practice, has no effect on a contract by itself
    LEFT OUT L:2017:24 6: criminal liability, now art. 590-sexies of the Criminal Code
    LEFT OUT L:2017:24 7: the tables for the measure of the damages, and the conduct of the professional as a factor
    LEFT OUT L:2017:24 8: joining of the insurers and sanctions for those who stay away
    LEFT OUT L:2017:24 9: evidence, and bar to higher posts after a judgment
    LEFT OUT L:2017:24 10: publication of the policies and supervision
    LEFT OUT L:2017:24 14: contributions to the guarantee fund and its management
    LEFT OUT DM:2023:232 1, 2: definitions and scope; what counts as a claim is an input
    LEFT OUT DM:2023:232 3: whose damage is covered, premium by past claims, tasks of the supervisor
    LEFT OUT DM:2023:232 7: publication of policies and of damages paid
    LEFT OUT DM:2023:232 14, 18: change of insurer, reserve funds of the institutions

Neither act gives a sum for the harm done by a treatment without consent. For the measure of damages in contract and in tort see
Civil/Breach and Civil/Tort (`tort_exceeds_contract`), for limitation Civil/Limitation, for clauses that limit liability for injury to a
consumer letter a of `Business.Consumers.Listed`.
-/

namespace ItalianLaw.Public.HealthConsent

open ItalianLaw.Core

/-! ## Consent -/

/-- The patient, as far as his capacity decides who consents. -/
inductive Patient where
  | capable
  | minor
  /-- *Interdetto*. -/
  | interdicted
  /-- *Inabilitato*. -/
  | partlyIncapacitated
  /-- With an *amministratore di sostegno* whose appointment covers health care: necessary assistance. -/
  | assisted
  /-- The same, with exclusive representation. -/
  | represented
  deriving DecidableEq, Repr

inductive Consenter where
  | patient
  /-- Those who exercise parental responsibility, or the guardian. -/
  | parentsOrGuardian
  | guardian
  | administrator
  deriving DecidableEq, Repr

/-- Who must consent. The wishes of the minor and of the person assisted are taken into account in any case.
    [L:2017:219 art. 1] «nessun trattamento sanitario puo' essere iniziato o proseguito se privo del consenso libero e informato della persona
    interessata, tranne che nei casi espressamente previsti dalla legge»
    [L:2017:219 art. 3] «Il consenso informato al trattamento sanitario del minore e' espresso o rifiutato dagli esercenti la responsabilita'
    genitoriale o dal tutore»
    [L:2017:219 art. 3] «Il consenso informato della persona interdetta ai sensi dell'articolo 414 del codice civile e' espresso o rifiutato dal
    tutore, sentito l'interdetto ove possibile»
    [L:2017:219 art. 3] «Il consenso informato della persona inabilitata e' espresso dalla medesima persona inabilitata. Nel caso in cui sia stato
    nominato un amministratore di sostegno la cui nomina preveda l'assistenza necessaria o la rappresentanza esclusiva in ambito sanitario, il
    consenso informato e' espresso o rifiutato anche dall'amministratore di sostegno ovvero solo da quest'ultimo» -/
def consenters : Patient → List Consenter
  | .capable | .partlyIncapacitated => [.patient]
  | .minor => [.parentsOrGuardian]
  | .interdicted => [.guardian]
  | .assisted => [.patient, .administrator]
  | .represented => [.administrator]

/-- A person under *inabilitazione* decides alone, like a capable one. -/
theorem partly_incapacitated_decides (p : Patient) :
    consenters p = [.patient] ↔ p = .capable ∨ p = .partlyIncapacitated := by cases p <;> decide

/-- How a consent, a refusal or a revocation is documented. -/
inductive Record where
  | writing
  | video
  /-- A device by which a person with a disability can communicate. -/
  | device (personWithDisability : Bool)
  | wordsOnly
  deriving DecidableEq, Repr

/-- Whether the record has one of the forms of the act. What follows if it has none, the act does not say.
    [L:2017:219 art. 1] «e' documentato in forma scritta o attraverso videoregistrazioni o, per la persona con disabilita', attraverso dispositivi
    che le consentano di comunicare»
    [L:2017:219 art. 1] «con le stesse forme di cui al comma 4, qualsiasi accertamento diagnostico o trattamento sanitario»
    [L:2017:219 art. 1] «revocare in qualsiasi momento, con le stesse forme di cui al comma 4, il consenso prestato, anche quando la revoca comporti
    l'interruzione del trattamento» -/
def Record.documented : Record → Bool
  | .writing | .video => true
  | .device personWithDisability => personWithDisability
  | .wordsOnly => false

/-- What the patient, or whoever decides for him, has said of the treatment. -/
inductive Will where
  /-- Free and informed. -/
  | consent
  /-- Refused, given up, or consent revoked, also for artificial nutrition and hydration. -/
  | refusal
  | unknown
  deriving DecidableEq, Repr

/-- Whether the treatment may be begun or go on. A refusal by somebody who decides for the patient may go to the court (`afterRefusal`); if the
    present will is unknown but there are advance directives, these come first (`directivesOutcome`).
    `statutoryCase`: a case in which statute allows it without consent; `emergency`: the state of
    the patient and the circumstances do not allow to receive his will.
    [L:2017:219 art. 1] «Nelle situazioni di emergenza o di urgenza il medico e i componenti dell'equipe sanitaria assicurano le cure necessarie, nel
    rispetto della volonta' del paziente ove le sue condizioni cliniche e le circostanze consentano di recepirla.»
    [L:2017:219 art. 1] «sono considerati trattamenti sanitari la nutrizione artificiale e l'idratazione artificiale» -/
def treatmentAllowed (w : Will) (statutoryCase emergency : Bool) : Bool :=
  statutoryCase || match w with
    | .consent => true
    | .refusal => false
    | .unknown => emergency

/-- An emergency does not set aside a refusal of the patient that is known. -/
theorem known_refusal_holds_in_emergency : treatmentAllowed .refusal false true = false := rfl

/-- Whether the doctor must do what the patient asks.
    [L:2017:219 art. 1] «Il medico e' tenuto a rispettare la volonta' espressa dal paziente di rifiutare il trattamento sanitario o di rinunciare al
    medesimo e, in conseguenza di cio', e' esente da responsabilita' civile o penale. Il paziente non puo' esigere trattamenti sanitari contrari a
    norme di legge, alla deontologia professionale o alle buone pratiche clinico-assistenziali; a fronte di tali richieste, il medico non ha obblighi
    professionali.» `none`: a request for a proper treatment, on which this article is silent. -/
def doctorBound (asksToStopOrNotToTreat contraryToLawEthicsOrPractice : Bool) : Option Bool :=
  if asksToStopOrNotToTreat then some true else if contraryToLawEthicsOrPractice then some false else none

/-- Who receives the information. The patient may refuse it or name somebody who receives it, and who consents for him if he wants.
    [L:2017:219 art. 1] «Puo' rifiutare in tutto o in parte di ricevere le informazioni ovvero indicare i familiari o una persona di sua fiducia
    incaricati di riceverle e di esprimere il consenso in sua vece se il paziente lo vuole.»
    Relatives have no such role without his wish: [L:2017:219 art. 1] «se il paziente lo desidera». -/
def relativeMayConsent (namedByPatient patientWantsHimToConsent : Bool) : Bool := namedByPatient && patientWantsHimToConsent

inductive Decider where
  | asDecided
  /-- *Giudice tutelare*. -/
  | court
  /-- The advance directives are followed, see `directivesOutcome`. -/
  | directives
  deriving DecidableEq, Repr

/-- Who decides when a treatment is refused: by the representative, or by the capable patient himself. `directives`: there are advance
    directives (they matter for a guardian or an administrator, not for the representative of a minor); then the paragraph does not send the case
    to the court, and the doctor is bound by them: [L:2017:219 art. 4] «il medico e' tenuto al rispetto delle DAT». `none`: a person under
    *inabilitazione*, who decides himself by paragraph 4, refuses what the doctor holds necessary; paragraph 5 names only a refusal by a
    representative and does not say what holds then.
    [L:2017:219 art. 3] «Nel caso in cui il rappresentante legale della persona interdetta o inabilitata oppure l'amministratore di sostegno, in
    assenza delle disposizioni anticipate di trattamento (DAT) di cui all'articolo 4, o il rappresentante legale della persona minore rifiuti le cure
    proposte e il medico ritenga invece che queste siano appropriate e necessarie, la decisione e' rimessa al giudice tutelare» -/
def afterRefusal (p : Patient) (directives doctorHoldsNecessary : Bool) : Option Decider :=
  if !doctorHoldsNecessary then some .asDecided else match p with
  | .capable => some .asDecided
  | .minor => some .court
  | .partlyIncapacitated => if directives then some .directives else none
  | .interdicted | .assisted | .represented => some (if directives then .directives else .court)

/-- Parents alone cannot stop a treatment that the doctor holds necessary; a capable adult can. -/
theorem refusal_of_parents (d : Bool) : afterRefusal .minor d true = some .court ∧
    afterRefusal .capable d true = some .asDecided := ⟨rfl, rfl⟩

/-- Whether deep continuous palliative sedation may be used.
    [L:2017:219 art. 2] «In presenza di sofferenze refrattarie ai trattamenti sanitari, il medico puo' ricorrere alla sedazione palliativa profonda
    continua in associazione con la terapia del dolore, con il consenso del paziente.» A short prognosis is required, or death at hand: «Nei casi di
    paziente con prognosi infausta a breve termine o di imminenza di morte». Reading adopted: that condition of the first sentence holds for
    this one too; the other reading asks only for refractory suffering. -/
def sedationAllowed (shortPrognosisOrDying refractorySuffering patientConsents : Bool) : Bool :=
  shortPrognosisOrDying && refractorySuffering && patientConsents

/-! ## Advance directives -/

inductive DirectiveForm where
  | publicDeed
  /-- Private writing with authenticated signature. -/
  | authenticated
  /-- Private writing handed over at the civil status office. `inPerson`: by the author himself; `ownMunicipality`: where he lives. -/
  | civilStatusOffice (inPerson ownMunicipality : Bool)
  /-- Private writing handed over at a health institution, by the author himself too; `regionAllows`: the conditions of paragraph 7 are met there. -/
  | healthInstitution (inPerson regionAllows : Bool)
  /-- Video or device. `noOtherWay`: the physical state of the patient does not allow the other forms. -/
  | videoOrDevice (noOtherWay : Bool)
  /-- Any other writing, kept at home or given to the family doctor. -/
  | plainWriting
  deriving DecidableEq, Repr

/-- Forms of directives, of their renewal, change and revocation.
    [L:2017:219 art. 4] «Le DAT devono essere redatte per atto pubblico o per scrittura privata autenticata ovvero per scrittura privata consegnata
    personalmente dal disponente presso l'ufficio dello stato civile del comune di residenza del disponente medesimo, che provvede all'annotazione in
    apposito registro, ove istituito, oppure presso le strutture sanitarie, qualora ricorrano i presupposti di cui al comma 7.»
    [L:2017:219 art. 4] «Nel caso in cui le condizioni fisiche del paziente non lo consentano, le DAT possono essere espresse attraverso
    videoregistrazione o dispositivi che consentano alla persona con disabilita' di comunicare. Con le medesime forme esse sono rinnovabili,
    modificabili e revocabili in ogni momento.» -/
def DirectiveForm.sufficient : DirectiveForm → Bool
  | .publicDeed | .authenticated => true
  | .civilStatusOffice inPerson ownMunicipality => inPerson && ownMunicipality
  | .healthInstitution inPerson regionAllows => inPerson && regionAllows
  | .videoOrDevice noOtherWay => noOtherWay
  | .plainWriting => false

structure Directives where
  adult : Bool
  /-- Able to understand and to will when he made them. -/
  capable : Bool
  /-- After adequate medical information on the consequences of the choices. -/
  informed : Bool
  form : DirectiveForm
  deriving DecidableEq, Repr

/-- Whether the directives meet all that the act asks for. What a failure entails the act does not say in so many words.
    [L:2017:219 art. 4] «Ogni persona maggiorenne e capace di intendere e di volere, in previsione di un'eventuale futura incapacita' di
    autodeterminarsi e dopo avere acquisito adeguate informazioni mediche sulle conseguenze delle sue scelte, puo', attraverso le DAT, esprimere le
    proprie volonta' in materia di trattamenti sanitari» -/
def Directives.complete (d : Directives) : Bool := d.adult && d.capable && d.informed && d.form.sufficient

/-- A signed sheet kept in a drawer does not have the form of the act. -/
theorem plain_writing_not_enough (a c i : Bool) : Directives.complete ⟨a, c, i, .plainWriting⟩ = false := by
  simp [Directives.complete, DirectiveForm.sufficient]

/-- Documents of before the act. [L:2017:219 art. 6] «depositati presso il comune di residenza o presso un notaio prima della data di entrata in vigore
    della presente legge, si applicano le disposizioni della medesima legge»: in force since 31 January 2018. -/
def olderDocumentCounts (deposited : Date) (withMunicipalityOrNotary : Bool) : Bool :=
  withMunicipalityOrNotary && decide (deposited < ⟨2018, 1, 31⟩)

/-- Whether directives are revoked. `witnesses`: number of witnesses who assist the doctor.
    [L:2017:219 art. 4] «Nei casi in cui ragioni di emergenza e urgenza impedissero di procedere alla revoca delle DAT con le forme previste dai periodi
    precedenti, queste possono essere revocate con dichiarazione verbale raccolta o videoregistrata da un medico, con l'assistenza di due
    testimoni.» -/
def directivesRevoked (form : Option DirectiveForm) (emergency toldToDoctor : Bool) (witnesses : Nat) : Bool :=
  form.any DirectiveForm.sufficient || (emergency && toldToDoctor && decide (2 ≤ witnesses))

/-- Whether the trusted person (*fiduciario*) has accepted in a valid way. The directives keep their force without one.
    [L:2017:219 art. 4] «Il fiduciario deve essere una persona maggiorenne e capace di intendere e di volere. L'accettazione della nomina da parte del
    fiduciario avviene attraverso la sottoscrizione delle DAT o con atto successivo, che e' allegato alle DAT.»
    [L:2017:219 art. 4] «Nel caso in cui le DAT non contengano l'indicazione del fiduciario o questi vi abbia rinunciato o sia deceduto o sia divenuto
    incapace, le DAT mantengono efficacia in merito alle volonta' del disponente.» -/
def trusteeInOffice (adult capable signedOrLaterAct renouncedInWriting revoked : Bool) : Bool :=
  adult && capable && signedOrLaterAct && !renouncedInWriting && !revoked

/-- What becomes of the directives when the doctor wants to depart from them. -/
inductive Outcome where
  | followed
  | setAside
  | court
  deriving DecidableEq, Repr

/-- `ground`: they appear plainly incongruous or do not match the present clinical state, or there are therapies that could not be foreseen and give
    real chances of a better life; `trustee`: whether the trusted person agrees to set them aside, `none` if there is none. The last `none`:
    there is a ground but no trusted person, for which the paragraph has no rule except that a court may appoint an administrator.
    [L:2017:219 art. 4] «Fermo restando quanto previsto dal comma 6 dell'articolo 1, il medico e' tenuto al rispetto delle DAT, le quali possono essere
    disattese, in tutto o in parte, dal medico stesso, in accordo con il fiduciario, qualora esse appaiano palesemente incongrue o non corrispondenti alla
    condizione clinica attuale del paziente ovvero sussistano terapie non prevedibili all'atto della sottoscrizione, capaci di offrire concrete
    possibilita' di miglioramento delle condizioni di vita. Nel caso di conflitto tra il fiduciario e il medico, si procede ai sensi del comma 5,
    dell'articolo 3.» -/
def directivesOutcome (ground : Bool) (trustee : Option Bool) : Option Outcome :=
  if !ground then some .followed else trustee.map fun agrees => if agrees then .setAside else .court

/-- Doctor and trusted person together cannot set directives aside without one of the grounds. -/
theorem no_ground_no_departure (t : Option Bool) : directivesOutcome false t = some .followed := rfl

/-- Whether a plan of care agreed with the doctor binds him and his team. `cannotConsent`: the patient can no longer express consent or is
    incapable.
    [L:2017:219 art. 5] «rispetto all'evolversi delle conseguenze di una patologia cronica e invalidante o caratterizzata da inarrestabile evoluzione con
    prognosi infausta»
    [L:2017:219 art. 5] «alla quale il medico e l'equipe sanitaria sono tenuti ad attenersi qualora il paziente venga a trovarsi nella condizione di non
    poter esprimere il proprio consenso o in una condizione di incapacita'»
    [L:2017:219 art. 5] «sono espressi in forma scritta ovvero, nel caso in cui le condizioni fisiche del paziente non lo consentano, attraverso
    video-registrazione o dispositivi»
    No notary or office is needed, unlike for directives. While the patient can speak, his present will counts (`treatmentAllowed`). -/
def planBinds (illnessOfTheArticle written videoForPhysicalReasons cannotConsent : Bool) : Bool :=
  illnessOfTheArticle && (written || videoForPhysicalReasons) && cannotConsent

/-! ## Liability -/

inductive Basis where
  /-- Artt. 1218 and 1228 of the Civil Code. -/
  | contract
  /-- Art. 2043 of the Civil Code. -/
  | tort
  deriving DecidableEq, Repr

inductive Debtor where
  /-- A hospital or other institution, public or private. -/
  | institution
  /-- A professional; `ownContract`: he took on an obligation by contract with the patient. -/
  | professional (ownContract : Bool)
  deriving DecidableEq, Repr

/-- [L:2017:24 art. 7] «anche se scelti dal paziente e ancorche' non dipendenti della struttura stessa, risponde, ai sensi degli articoli 1218 e 1228
    del codice civile, delle loro condotte dolose o colpose»
    [L:2017:24 art. 7] «risponde del proprio operato ai sensi dell'articolo 2043 del codice civile, salvo che abbia agito nell'adempimento di
    obbligazione contrattuale assunta con il paziente» -/
def Debtor.basis : Debtor → Basis
  | .institution => .contract
  | .professional ownContract => if ownContract then .contract else .tort

/-- Whether a clause in a contract with a hospital stands that departs from these rules, for instance one by which it does not answer for a doctor
    who is not its employee.
    [L:2017:24 art. 7] «Le disposizioni del presente articolo costituiscono norme imperative ai sensi del codice civile.»
    [RD:1942:262 art. 1418] «Il contratto e' nullo quando e' contrario a norme imperative, salvo che la legge disponga diversamente.» -/
def liabilityClauseStands (departsFromArticle7 : Bool) : Bool := !departsFromArticle7

/-- Days within which a hospital gives the patient his documents, and within which it completes them.
    [L:2017:24 art. 4] «entro sette giorni dalla presentazione della richiesta da parte degli interessati aventi diritto», «entro il termine massimo di
    trenta giorni dalla presentazione della suddetta richiesta» -/
def documentsBy (asked : Date) : Date × Date := (plainExpiry asked (.days 7), plainExpiry asked (.days 30))

/-! ### Before an action -/

/-- Where the attempt that must come first stands. -/
inductive Attempt where
  | none
  /-- Mediation has been tried instead. -/
  | mediation
  /-- Application for a preliminary expert opinion, `filed` on this day; `failed`: conciliation did not succeed. -/
  | expert (filed : Date) (failed : Bool)
  deriving DecidableEq, Repr

/-- Whether an action for damages for medical liability can be heard on a day.
    [L:2017:24 art. 8] «La presentazione del ricorso di cui al comma 1 costituisce condizione di procedibilita' della domanda di risarcimento. E' fatta salva
    la possibilita' di esperire in alternativa il procedimento di mediazione»
    [L:2017:24 art. 8] «Ove la conciliazione non riesca o il procedimento non si concluda entro il termine perentorio di sei mesi dal deposito del ricorso,
    la domanda diviene procedibile»
    Without an attempt the action is not lost: the court gives fifteen days to make up for it, and the defect must be raised by the first
    hearing. -/
def Attempt.actionHeard (a : Attempt) (today : Date) : Bool :=
  match a with
  | .none => false
  | .mediation => true
  | .expert filed failed => failed || decide (plainExpiry filed (.months 6) < today)

/-- Last day to file the action and keep the effects of the first application. `from_`: day on which the opinion was filed, or end of the six
    months. [L:2017:24 art. 8] «gli effetti della domanda sono salvi se, entro novanta giorni dal deposito della relazione o dalla scadenza del termine
    perentorio, e' depositato, presso il giudice che ha trattato il procedimento di cui al comma 1, il ricorso» -/
def actionKeepsEffectsBy (from_ : Date) : Date := proceduralExpiry from_ (.days 90)

/-! ### Recourse against the professional -/

structure Recourse where
  fault : Fault
  /-- The professional took part in the case or in the settlement procedure. -/
  tookPart : Bool
  /-- Day on which the damages were paid. -/
  paid : Date
  /-- He was told, completely, of the action or of the negotiations within 45 days. -/
  toldInTime : Bool

/-- Whether the action against the professional may be brought on a day.
    [L:2017:24 art. 9] «puo' essere esercitata solo in caso di dolo o colpa grave»
    [L:2017:24 art. 9] «Se l'esercente la professione sanitaria non e' stato parte del giudizio o della procedura stragiudiziale di risarcimento del danno,
    l'azione di rivalsa nei suoi confronti puo' essere esercitata soltanto successivamente al risarcimento avvenuto sulla base di titolo giudiziale o
    stragiudiziale ed e' esercitata, a pena di decadenza, entro un anno dall'avvenuto pagamento.»
    [L:2017:24 art. 13] «entro quarantacinque giorni»
    [L:2017:24 art. 13] «L'omissione, la tardivita' o l'incompletezza delle comunicazioni di cui al presente comma preclude l'ammissibilita' delle azioni di
    rivalsa o di responsabilita' amministrativa di cui all'articolo 9.»
    Damages paid by a public institution are claimed by the public prosecutor at the Court of Auditors (paragraph 5), which is not modelled.
    If he took part, the article sets neither the order nor the year: only the other two conditions are tested. -/
def Recourse.open (r : Recourse) (today : Date) : Bool :=
  r.fault.atLeastGross && r.toldInTime &&
    (r.tookPart || (decide (r.paid ≤ today) && decide (today ≤ plainExpiry r.paid (.years 1))))

/-- For slight fault there is no recourse. -/
theorem no_recourse_for_slight_fault (r : Recourse) (d : Date) (h : r.fault = .slight) : r.open d = false := by
  have : Fault.atLeastGross .slight = false := by decide
  simp [Recourse.open, h, this]

/-- Last day to tell the professional of an action or of negotiations. -/
def tellProfessionalBy (served : Date) : Date := plainExpiry served (.days 45)

/-- Greatest sum of the recourse for one event; `none`: no limit. `bestYear`: the highest gross pay or professional income of the year in which the
    conduct began, the one before or the one after. `outside`: a professional of art. 10, paragraph 2 (outside an institution, freelance within
    it, or with his own contract with the patient), when a private institution or its insurer has paid.
    [L:2017:24 art. 9] «per singolo evento, in caso di colpa grave, non puo' superare una somma pari al triplo del valore maggiore della retribuzione lorda
    o del corrispettivo convenzionale conseguiti nell'anno di inizio della condotta causa dell'evento o nell'anno immediatamente precedente o
    successivo»
    [L:2017:24 art. 9] «Il limite alla misura della rivalsa, di cui al periodo precedente, non si applica nei confronti degli esercenti la professione
    sanitaria di cui all'articolo 10, comma 2.» -/
def Recourse.limit (r : Recourse) (bestYear : NatCents) (outside : Bool) : Option NatCents :=
  if r.fault = .intent ∨ outside then none else some (3 * bestYear)

/-- Whether a settlement between the hospital and the patient can be used against the professional.
    [L:2017:24 art. 9] «In nessun caso la transazione e' opponibile all'esercente la professione sanitaria nel giudizio di rivalsa.» -/
def settlementBindsProfessional : Bool := false

/-! ## Insurance -/

/-- Kinds of activity to which the least sums belong. -/
inductive Risk where
  /-- Out-patient institutions without services reserved to protected ones, laboratories included. -/
  | outpatient
  /-- Institutions without surgery, orthopaedics, anaesthesia and births; residential care; dentistry. -/
  | noSurgery
  | surgery
  | professionalNoSurgery
  | professionalSurgery
  deriving DecidableEq, Repr

/-- Least sum insured for one claim. For a year, and for several claims that come from one cause, it is three times as much.
    [DM:2023:232 art. 4] «massimale non inferiore ad € 1.000.000,00 per sinistro ed un massimale per ciascun anno non inferiore al triplo di quello per
    sinistro»
    [DM:2023:232 art. 4] «massimale non inferiore a € 2.000.000,00 per sinistro e massimale per ciascun anno non inferiore al triplo del massimale per
    sinistro»
    [DM:2023:232 art. 4] «per le strutture che svolgono anche attivita' chirurgica, ortopedica, anestesiologica e parto: massimale non inferiore a €
    5.000.000,00 per sinistro»
    [DM:2023:232 art. 4] «per gli esercenti la professione sanitaria che non svolgono attivita' chirurgica, ortopedica, anestesiologica e parto: massimale non
    inferiore a € 1.000.000,00», «per gli esercenti la professione sanitaria che svolgono anche attivita' chirurgica, ortopedica, anestesiologica e parto:
    massimale non inferiore a € 2.000.000,00»
    For the liability towards those who work there: [DM:2023:232 art. 4] «pari a € 2.000.000,00 per sinistro e per anno» (not modelled).
    The sums «possono essere rideterminati annualmente» by decree. The policy for gross fault of those who work in an institution has other
    sums, those of `Recourse.limit`: [DM:2023:232 art. 4] «corrispondono agli importi previsti dall'articolo 9, commi 5 e 6 della Legge. I limiti
    degli importi previsti non si applicano nei confronti degli esercenti attivita' libero professionale di cui all'articolo 3, comma 2.» -/
def Risk.leastSum : Risk → NatCents
  | .outpatient | .professionalNoSurgery => euros 1000000
  | .noSurgery | .professionalSurgery => euros 2000000
  | .surgery => euros 5000000

/-- Reading adopted: the sum for a year is three times the sum for one claim that the policy has; the other reading is three times the least one. -/
def Risk.sumsSuffice (r : Risk) (perClaim perYear : NatCents) : Bool :=
  decide (r.leastSum ≤ perClaim) && decide (3 * perClaim ≤ perYear)

example : Risk.sumsSuffice .professionalSurgery (euros 2000000) (euros 5000000) = false := by decide

/-- Who must be insured, and for what.
    [L:2017:24 art. 10] «Le strutture sanitarie e sociosanitarie pubbliche e private devono essere provviste di copertura assicurativa o di altre analoghe
    misure», «Le disposizioni di cui al periodo precedente non si applicano in relazione agli esercenti la professione sanitaria di cui al comma 2.»
    [L:2017:24 art. 10] «ciascun esercente la professione sanitaria operante a qualunque titolo in strutture sanitarie o sociosanitarie pubbliche o private
    provvede alla stipula, con oneri a proprio carico, di un'adeguata polizza di assicurazione per colpa grave»
    [L:2017:24 art. 10] «resta fermo l'obbligo di cui all'articolo 3, comma 5, lettera e), del decreto-legge 13 agosto 2011, n. 138» -/
inductive Duty where
  | cover
  | grossFaultCover
  deriving DecidableEq, Repr

/-- Policies of a professional. `inInstitution`: he works in one, in whatever position; `outside`: he is one of paragraph 2 (see
    `Recourse.limit`). -/
def professionalDuties (inInstitution outside : Bool) : List Duty :=
  (if outside then [.cover] else []) ++ (if inInstitution then [.grossFaultCover] else [])

/-- A policy of a professional. `concluded`: day of the (first) contract; `ends`: last day of the last renewal; `ceased`: end of his activity for good. -/
structure Policy where
  concluded : Date
  ends : Date
  ceased : Option Date

/-- Whether the least contents of a policy comprise a claim made for the first time on `claimed`, for a fact of `fact`. After the end of the
    activity the policy is the one that was running then.
    [L:2017:24 art. 11] «La garanzia assicurativa deve prevedere una operativita' temporale anche per gli eventi accaduti nei dieci anni antecedenti la
    conclusione del contratto assicurativo, purche' denunciati all'impresa di assicurazione durante la vigenza temporale della polizza.»
    [L:2017:24 art. 11] «un periodo di ultrattivita' della copertura per le richieste di risarcimento presentate per la prima volta entro i dieci anni
    successivi e riferite a fatti generatori della responsabilita' verificatisi nel periodo di efficacia della polizza, incluso il periodo di retroattivita'
    della copertura. L'ultrattivita' e' estesa agli eredi e non e' assoggettabile alla clausola di disdetta.»
    [DM:2023:232 art. 5] «In caso di rinnovo, la garanzia assicurativa opera fin dalla decorrenza della prima polizza.»
    [DM:2023:232 art. 5] «prevede un massimale pari a quello della polizza di assicurazione in corso al momento della cessazione»
    Not modelled: the act asks that facts of the ten years before are reported to the insurer while the policy runs, the decree that the claim is
    made while it runs, with thirty days to report it (`reportClaimBy`); whether a report after the end is enough the texts do not settle. -/
def Policy.covers (p : Policy) (fact claimed : Date) : Bool :=
  decide (p.concluded ≤ fact.addYears 10) && decide (fact ≤ p.ends) &&
    ((decide (p.concluded ≤ claimed) && decide (claimed ≤ p.ends)) ||
      p.ceased.any fun c => decide (p.concluded ≤ c) && decide (c ≤ p.ends) && decide (c ≤ claimed) && decide (claimed ≤ c.addYears 10))

/-- FINDING: the cover follows the claim, not the fault. The policy of a doctor who goes on working but lets it end need not cover a claim made
    afterwards for an operation done while it ran; that of one who stops working for good must, for ten years. A new policy, concluded within ten
    years of the operation, must cover it again for claims made while that policy runs. -/
theorem claims_made :
    Policy.covers ⟨⟨2024, 4, 1⟩, ⟨2026, 3, 31⟩, none⟩ ⟨2025, 6, 2⟩ ⟨2026, 9, 1⟩ = false ∧
    Policy.covers ⟨⟨2024, 4, 1⟩, ⟨2026, 3, 31⟩, some ⟨2026, 3, 31⟩⟩ ⟨2025, 6, 2⟩ ⟨2026, 9, 1⟩ = true := by decide

/-- Last day for the insured to tell the insurer of a claim. [DM:2023:232 art. 5] «A parziale deroga dell'articolo 1913 codice civile e fatte salve le norme in materia di prescrizione dei
    diritti assicurativi di cui all'articolo 2952, commi 2 e 3 del codice civile, in caso di sinistro denunciato ai sensi dei commi 1 e 2, l'assicurato deve
    darne avviso all'assicuratore entro 30 giorni da quello
    in cui la richiesta e' pervenuta o l'assicurato ne ha avuta conoscenza. Non e' necessario l'avviso se l'assicuratore interviene entro il
    predetto termine alle operazioni di salvataggio o di constatazione del sinistro.» -/
def reportClaimBy (known : Date) : Date := plainExpiry known (.days 30)

/-- Whether the insurer may leave the contract before its end because of claims.
    [DM:2023:232 art. 6] «l'assicuratore non puo' esercitare il diritto di recesso dal contratto a seguito della denuncia del sinistro o del suo
    risarcimento»
    [DM:2023:232 art. 6] «solo in caso di reiterata condotta gravemente colposa dell'esercente la professione sanitaria per piu' di un sinistro, accertata con
    sentenza definitiva che abbia comportato il pagamento di un risarcimento del danno» -/
def insurerMayWithdraw (claimsWithGrossFaultFinallyJudgedAndPaid : Nat) : Bool := decide (1 < claimsWithGrossFaultFinallyJudgedAndPaid)

/-- Objections of the insurer to the injured person. -/
inductive Objection where
  | activityNotCovered
  | outsideThePeriods
  /-- Retention or deductible. -/
  | retention
  | premiumUnpaid
  | other
  deriving DecidableEq, Repr

/-- Whether the objection can be raised against the injured person. `approved`: the clause was signed and specifically approved in writing;
    `institution`: cover of an institution, not of a professional.
    [DM:2023:232 art. 8] «Sono opponibili al danneggiato, previa sottoscrizione di clausola contrattuale da approvare specificamente per iscritto, le seguenti
    eccezioni: a) i fatti dannosi derivanti dallo svolgimento di attivita' che non sono oggetto della copertura assicurativa; b) fatti generatori di
    responsabilita' verificatisi e le richieste di risarcimento presentate al di fuori dei periodi contemplati dall'articolo 5; c) le limitazioni del contratto
    assicurativo di cui all'articolo 1, comma 1, lettere q) ed r), con riferimento alle coperture assicurative di cui al comma 1 dell'articolo 10 della Legge;
    d) il mancato pagamento del premio.»
    [L:2017:24 art. 12] «Non sono opponibili al danneggiato, per l'intero massimale di polizza, eccezioni derivanti dal contratto diverse da quelle stabilite
    dal decreto di cui all'articolo 10, comma 6» -/
def Objection.raisedAgainstInjured (o : Objection) (approved institution : Bool) : Bool :=
  approved && match o with
    | .activityNotCovered | .outsideThePeriods | .premiumUnpaid => true
    | .retention => institution
    | .other => false

/-- The deductible of a doctor's own policy cannot be held against the patient. -/
theorem deductible_of_a_doctor (a : Bool) : Objection.raisedAgainstInjured .retention a false = false := by
  cases a <;> rfl

/-- Whether the policy has effect as far as the duty of continuous training goes, in hundredths of the duty of the last useful period of three years.
    [DL:2021:152 art. 38-bis] «a decorrere dal triennio formativo 2023-2025, l'efficacia delle polizze assicurative di cui all'articolo 10 della legge 8 marzo
    2017, n. 24, e' condizionata all'assolvimento in misura non inferiore al 70 per cento dell'obbligo formativo individuale dell'ultimo triennio utile»
    [DM:2023:232 art. 8] «Resta fermo quanto previsto dall'articolo 38-bis»: whether the insurer may use it against the injured person as well, neither text
    says more clearly. -/
def trainingEnough (percent : Nat) : Bool := decide (70 ≤ percent)

/-- Whether the injured person may sue the insurer directly. `ofInstitutionOrOutside`: the policy is that of an institution, or of a professional
    of art. 10, paragraph 2, and not the one for gross fault of a person who works in an institution. The rule began with the decree on the
    policies.
    [L:2017:24 art. 12] «Fatte salve le disposizioni dell'articolo 8, il soggetto danneggiato ha diritto di agire direttamente, entro i limiti delle somme per le
    quali e' stato stipulato il contratto di assicurazione»
    [L:2017:24 art. 12] «Le disposizioni del presente articolo si applicano a decorrere dalla data di entrata in vigore del decreto di cui al comma 6
    dell'articolo 10»: 16 March 2024. Reading adopted: the day that counts is that of the action; the other reading takes that of the fact or of the
    policy. The policy need not have been adapted yet: [DM:2023:232 art. 18] «Entro 24 mesi dall'entrata in vigore del presente decreto, fermo restando
    quanto previsto dall'articolo 3, comma 8, gli assicuratori adeguano i contratti di assicurazione». -/
def directActionOpen (ofInstitutionOrOutside : Bool) (today : Date) (attemptMade : Bool) : Bool :=
  ofInstitutionOrOutside && decide ((⟨2024, 3, 16⟩ : Date) ≤ today) && attemptMade

/-- Cases in which the guarantee fund pays, within its means, for claims first made after the act came into force.
    [L:2017:24 art. 14] «Il Fondo di garanzia di cui al comma 1 concorre al risarcimento del danno nei limiti delle effettive disponibilita' finanziarie.»
    [L:2017:24 art. 14] «qualora il danno sia di importo eccedente rispetto ai massimali previsti dai contratti di assicurazione», «si trovi in stato di insolvenza
    o di liquidazione coatta amministrativa o vi venga posta successivamente», «siano sprovvisti di copertura assicurativa per recesso unilaterale
    dell'impresa assicuratrice ovvero per la sopravvenuta inesistenza o cancellazione dall'albo dell'impresa assicuratrice stessa»
    [L:2017:24 art. 14] «si applicano ai sinistri denunciati per la prima volta dopo la data di entrata in vigore della presente legge» -/
inductive FundCase where
  | damageAboveSums | insurerInsolvent | insurerWithdrewOrGone
  /-- The professional or the institution never took out a policy. -/
  | neverInsured
  deriving DecidableEq, Repr

def FundCase.paid : FundCase → Bool
  | .damageAboveSums | .insurerInsolvent | .insurerWithdrewOrGone => true
  | .neverInsured => false

/-- FINDING: the fund helps the patient of a doctor whose insurer left or failed, and one whose damage exceeds the sums of a policy that follows the
    decree, but not the patient of a doctor who never had a policy: that case is not on the list. (An institution in which the doctor worked
    answers all the same, `Debtor.basis`.) How the fund pays is left to a regulation that is not in the sources. -/
theorem never_insured_not_covered (c : FundCase) : c.paid = false ↔ c = .neverInsured := by cases c <;> decide

end ItalianLaw.Public.HealthConsent
