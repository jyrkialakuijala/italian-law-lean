import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Industrial property: marks, inventions and trade secrets in contracts

How long marks, patents and designs last; what a transfer or a licence of a mark needs and which breaches of the licence the
owner can fight with his exclusive right; when a mark is lost; what can be transferred of an invention; to whom belong the
inventions of employees and of researchers, with premium, option and terms; trade secrets. Text: Code of industrial property
(D.Lgs. 30/2005) and Civil Code, artt. 2584–2594.

COVERS DLGS:2005:30 15, 19-28, 60-70
COVERS DLGS:2005:30 98, 99, 16, 37, 38, 138, 139
COVERS RD:1942:262 2584-2594
LEFT OUT DLGS:2005:30 15: limits of protection to the goods registered, and waiver by the owner
LEFT OUT DLGS:2005:30 20, 21: what the owner of a mark can forbid to third persons without a contract
LEFT OUT DLGS:2005:30 25: grounds of nullity, which lie in other articles on what can be registered
LEFT OUT DLGS:2005:30 61: supplementary certificates are ruled by European regulations
LEFT OUT DLGS:2005:30 98: tests and other secret data handed in to have chemical, pharmaceutical or agricultural products admitted, protected by paragraph 2 on conditions of their own
LEFT OUT DLGS:2005:30 99: goods that profit from a secret used unlawfully (paragraph 1-ter)
LEFT OUT DLGS:2005:30 65-bis: offices for technology transfer; organisation only
LEFT OUT DLGS:2005:30 66: what the owner of a patent can forbid to third persons without a contract
LEFT OUT DLGS:2005:30 28: later marks registered against artt. 8 and 14, to which the same rule extends
LEFT OUT DLGS:2005:30 68: free private and experimental use, medicines and foreign ships; only paragraphs 2 and 3 are used
LEFT OUT DLGS:2005:30 69: duty to work the invention; its sanction is the compulsory licence of art. 70
LEFT OUT DLGS:2005:30 70-bis: compulsory licences in a health emergency
LEFT OUT DLGS:2005:30 138, 139: seizure, judgments, wills and European patents; only the effect of contracts is used
LEFT OUT RD:1942:262 2584, 2585, 2586, 2592, 2593: definition of the exclusive rights and of what can be patented
LEFT OUT RD:1942:262 2591, 2594: refer to the special laws

The code of industrial property prescribes no form for the transfer or licence of these rights in the articles read here; to count
against third persons the act must be entered (`countsAgainst`). The transfer of a mark with a business is in
Business/BusinessTransfer. Software, databases and works of design made by employees: Business/Copyright. For new plant varieties art.
111 refers to art. 64. For unfair competition see `NonCompetition.UnfairAct`.
-/

namespace ItalianLaw.Business.IndustrialProperty

open ItalianLaw.Core

/-! ## How long the rights last -/

/-- Last day of the registration of a mark filed on `filed` and renewed `renewals` times. There is no greatest number of renewals.
    [DLGS:2005:30 art. 15] «La registrazione dura dieci anni a partire dalla data di deposito della domanda, salvo il caso di
    rinuncia del titolare.» [DLGS:2005:30 art. 16] «La rinnovazione si effettua per periodi di dieci anni.» -/
def markEnds (filed : Date) (renewals : Nat) : Date := plainExpiry filed (.years (10 * (renewals + 1)))

/-- Last day of a patent. No renewal and no clause makes it longer.
    [DLGS:2005:30 art. 60] «dura venti anni a decorrere dalla data di deposito della domanda e scade con lo spirare dell'ultimo
    istante del giorno corrispondente a quello di deposito della domanda. 2. Il brevetto non puo' essere rinnovato, ne' puo'
    esserne prorogata la durata» -/
def patentEnds (filed : Date) : Date := plainExpiry filed (.years 20)

/-- Years for which a design is protected after `extensions` extensions.
    [DLGS:2005:30 art. 37] «La registrazione del disegno o modello dura cinque anni a decorrere dalla data di presentazione della
    domanda. Il titolare puo' ottenere la proroga della durata per uno o piu' periodi di cinque anni fino ad un massimo di
    venticinque anni» -/
def designYears (extensions : Nat) : Nat := min 25 (5 * (extensions + 1))

/-- A fifth extension of a design adds nothing. -/
theorem design_cap (n : Nat) : designYears n ≤ 25 ∧ (designYears n = 25 ↔ 4 ≤ n) := by
  unfold designYears; omega

theorem patent_and_mark_example :
    patentEnds ⟨2026, 12, 29⟩ = ⟨2046, 12, 29⟩ ∧ markEnds ⟨2026, 12, 29⟩ 1 = ⟨2046, 12, 29⟩ := by decide

/-! ## Transfer and licence of a mark -/

/-- A licence of a registered mark, for all or a part of the goods and of the territory. -/
structure Licence where
  exclusive : Bool
  /-- The licensee binds himself expressly to use the mark for goods or services equal to those that the owner or the other
      licensees put on the Italian market with it. -/
  equalGoodsPromised : Bool
  /-- The licence deceives in characters of the goods that are essential for the public. -/
  deceivesPublic : Finding
  deriving DecidableEq, Repr

/-- Whether the licence fulfils the conditions of the code. What becomes of a licence that does not, the article does not say. For a
    transfer only the last condition counts. (The licences of collective marks follow their regulations.)
    [DLGS:2005:30 art. 23] «Il marchio puo' essere trasferito per la totalita' o per una parte dei prodotti o servizi per i quali e'
    stato registrato. 2. Il marchio puo' essere oggetto di licenza anche non esclusiva per la totalita' o per parte dei prodotti o
    dei servizi per i quali e' stato registrato e per la totalita' o per parte del territorio dello Stato, a condizione che, in caso
    di licenza non esclusiva, il licenziatario si obblighi espressamente ad usare il marchio per contraddistinguere prodotti o
    servizi eguali a quelli corrispondenti messi in commercio o prestati nel territorio dello Stato con lo stesso marchio dal
    titolare o da altri licenziatari.»
    [DLGS:2005:30 art. 23] «In ogni caso, dal trasferimento e dalla licenza del marchio non deve derivare inganno in quei caratteri
    dei prodotti o servizi che sono essenziali nell'apprezzamento del pubblico.» -/
def licenceMeetsConditions (l : Licence) : Option Bool :=
  if !l.exclusive && !l.equalGoodsPromised then some false else l.deceivesPublic.decide false true

/-- A non-exclusive licence without the clause on equal goods lacks a condition of the law; an exclusive one does not need it. -/
theorem equal_goods_clause (promised : Bool) :
    licenceMeetsConditions ⟨false, false, .denied⟩ = some false ∧ licenceMeetsConditions ⟨true, promised, .denied⟩ = some true := by
  cases promised <;> decide

/-- Term of a licence that the licensee breaks. -/
inductive LicenceTerm where
  | duration | mannerOfUse | natureOfGoods | territory | quality
  /-- Any other, such as the royalties. -/
  | other
  deriving DecidableEq, Repr

/-- Whether the owner can use his exclusive right on the mark against the licensee, and not only the contract. For other terms the
    paragraph does not give it. [DLGS:2005:30 art. 23] «Il titolare del marchio d'impresa puo' far valere il diritto all'uso esclusivo
    del marchio stesso contro il licenziatario che violi le disposizioni del contratto di licenza relativamente alla durata; al modo
    di utilizzazione del marchio, alla natura dei prodotti o servizi per i quali la licenza e' concessa, al territorio in cui il
    marchio puo' essere usato o alla qualita' dei prodotti fabbricati e dei servizi prestati dal licenziatario.» -/
def LicenceTerm.enforcedByMark : LicenceTerm → Bool
  | .other => false
  | _ => true

/-- Whether the applicant is one whom art. 19 admits; what can be registered is in other articles. `usesOrIntends`: also for a public body,
    which can register marks by paragraph 3; whether it must use the mark is not said there. [DLGS:2005:30 art. 19] «Puo' ottenere una registrazione per marchio d'impresa chi lo utilizzi o si
    proponga di utilizzarlo, nella fabbricazione o commercio di prodotti o nella prestazione di servizi della propria impresa o di
    imprese di cui abbia il controllo o che ne facciano uso con il suo consenso. 2. Non puo' ottenere una registrazione per marchio
    di impresa chi abbia fatto la domanda in mala fede.» -/
def mayRegister (usesOrIntends : Bool) (badFaith : Finding) : Option Bool :=
  if usesOrIntends then badFaith.decide false true else some false

/-- Where a public body may spend what it earns by licensing a mark taken from the cultural, historic, architectural or environmental
    heritage of its territory. [DLGS:2005:30 art. 19] «dovranno essere destinati al finanziamento delle attivita' istituzionali o alla
    copertura degli eventuali disavanzi pregressi dell'ente» -/
def heritageProceedsWellSpent (institutionalActivity pastDeficits : Bool) : Bool := institutionalActivity || pastDeficits

/-- Whether another's mark forbids a firm name, company name, shop sign or domain name. `related`: the activity and the goods are the same
    or alike and confusion can arise. `ownName`: a natural person uses his own name; art. 21 keeps the owner from forbidding its fair use in
    trade, and whether that covers taking it as a firm name is not said: `none`. The rights of an earlier local user (art. 12) are not modelled.
    [DLGS:2005:30 art. 21] «non permettono al titolare di vietare ai terzi l'uso nell'attivita' economica, purche' l'uso sia conforme ai
    principi della correttezza professionale: a) del loro nome», «qualora si tratti di una persona fisica»
    [DLGS:2005:30 art. 22] «E' vietato adottare come ditta, denominazione o ragione sociale, insegna e
    nome a dominio di un sito usato nell'attivita' economica o altro segno distintivo un segno uguale o simile all'altrui marchio se, a
    causa dell'identita' o dell'affinita' tra l'attivita' di impresa dei titolari di quei segni ed i prodotti o servizi per i quali il
    marchio e' adottato, possa determinarsi un rischio di confusione»
    [DLGS:2005:30 art. 22] «che goda nello Stato di rinomanza se l'uso del segno senza giusto motivo consente di trarre indebitamente
    vantaggio dal carattere distintivo o dalla rinomanza del marchio o reca pregiudizio agli stessi» -/
def nameForbidden (sameOrSimilar ownName : Bool) (related renownExploited : Finding) : Option Bool :=
  if !sameOrSimilar then some false
  else if related == .established || renownExploited == .established then (if ownName then none else some true)
  else if related == .denied && renownExploited == .denied then some false
  else none

/-! ## Loss of a mark that is not used -/

/-- The use of a mark, by the owner or with his consent. -/
structure Use where
  /-- Day of the registration, or the day on which the use stopped. -/
  idleSince : Date
  /-- Day on which effective use began or began again, if it did. -/
  resumed : Option Date
  legitimateReason : Finding
  /-- He prepared to use it only after learning that a claim of loss was coming. -/
  preparedAfterWarning : Bool
  /-- Third persons acquired rights on the mark by filing or use. -/
  thirdPartyRights : Bool
  /-- He owns a similar mark in force which he uses for the same goods. -/
  similarMarkUsed : Bool
  deriving DecidableEq, Repr

/-- Whether the mark is lost for want of use when this is claimed on `claimed`. A use that began or began again on the last day of the five
    years is in time.
    [DLGS:2005:30 art. 24] «A pena di decadenza il marchio deve formare oggetto di uso effettivo da parte del titolare o con il suo consenso,
    per i prodotti o servizi per i quali e' stato registrato, entro cinque anni dalla registrazione, e tale uso non deve essere sospeso per
    un periodo ininterrotto di cinque anni, salvo che il mancato uso non sia giustificato da un motivo legittimo.»
    [DLGS:2005:30 art. 24] «Salvo il caso di diritti acquistati sul marchio da terzi con il deposito o con l'uso, la decadenza non puo'
    essere fatta valere qualora fra la scadenza del quinquennio di non uso e la proposizione della domanda o dell'eccezione di decadenza
    sia iniziato o ripreso l'uso effettivo del marchio. Tuttavia se il titolare effettua i preparativi per l'inizio o per la ripresa
    dell'uso del marchio solo dopo aver saputo che sta per essere proposta la domanda o eccezione di decadenza, tale inizio o ripresa non
    vengono presi in considerazione se non effettuati almeno tre mesi prima della proposizione della domanda o eccezione di decadenza; tale
    periodo assume peraltro rilievo solo se decorso successivamente alla scadenza del quinquennio di mancato uso.»
    [DLGS:2005:30 art. 24] «neppure avra' luogo la decadenza per non uso se il titolare del marchio non utilizzato sia titolare, in pari
    tempo, di altro o altri marchi simili tuttora in vigore di almeno uno dei quali faccia effettiva utilizzazione per contraddistinguere
    gli stessi prodotti o servizi»
    For an international mark the five years run from another day; for collective marks the use by those entitled counts. -/
def Use.lost (u : Use) (claimed : Date) : Option Bool :=
  let fiveYears := plainExpiry u.idleSince (.years 5)
  if u.similarMarkUsed || claimed ≤ fiveYears then some false
  else
    let healed := match u.resumed with
      | none => false
      | some r => decide (r ≤ fiveYears) ||
          (!u.thirdPartyRights && decide (r < claimed) &&
            (!u.preparedAfterWarning || decide (r.addMonths 3 ≤ claimed)))
    if healed then some false else u.legitimateReason.decide false true

/-- A licensor whose mark nobody used for five years and who begins again two months before the claim keeps it, unless he acted only on the
    warning: then two months are too few. -/
theorem late_use :
    Use.lost ⟨⟨2020, 1, 10⟩, some ⟨2025, 3, 1⟩, .denied, false, false, false⟩ ⟨2025, 5, 1⟩ = some false ∧
    Use.lost ⟨⟨2020, 1, 10⟩, some ⟨2025, 3, 1⟩, .denied, true, false, false⟩ ⟨2025, 5, 1⟩ = some true ∧
    Use.lost ⟨⟨2020, 1, 10⟩, some ⟨2025, 3, 1⟩, .denied, true, false, false⟩ ⟨2025, 6, 1⟩ = some false := by decide

/-- The claim before the end of the five years always fails. -/
theorem not_lost_early (u : Use) (d : Date) (h : d ≤ plainExpiry u.idleSince (.years 5)) : u.lost d = some false := by
  simp [Use.lost, h]

/-- All grounds of loss, and their reach. [DLGS:2005:30 art. 26] «a) per volgarizzazione ai sensi dell'articolo 13, comma 4; b) per
    illiceita' sopravvenuta ai sensi dell'articolo 14, comma 2; c) per non uso ai sensi dell'articolo 24»
    [DLGS:2005:30 art. 27] «la decadenza o nullita' riguardano solo questa parte dei prodotti o servizi» -/
def markLostFor (becameGeneric becameUnlawful unused : Bool) (concerned : Bool) : Bool :=
  concerned && (becameGeneric || becameUnlawful || unused)

/-- Whether the owner of an older mark, or of an earlier use known more than locally, can still attack a later registered mark that he
    tolerated knowingly, without a break since the given day. Only for the goods and services for which the later mark was used; for others this
    article bars nothing. [DLGS:2005:30 art. 28] «i quali abbiano, durante cinque anni consecutivi, tollerato, essendone a conoscenza, l'uso di
    un marchio posteriore registrato uguale o simile, non possono domandare la dichiarazione di nullita' del marchio posteriore ne'
    opporsi all'uso dello stesso per i prodotti o servizi in relazione ai quali il detto marchio e' stato usato sulla base del proprio
    marchio anteriore o del proprio preuso, salvo il caso in cui il marchio posteriore sia stato domandato in mala fede.» -/
def mayStillAttack (toleratedKnowinglySince attack : Date) (laterMarkInBadFaith : Finding) : Option Bool :=
  if attack ≤ plainExpiry toleratedKnowinglySince (.years 5) then some true else laterMarkInBadFaith.decide true false

/-! ## Inventions: what can be transferred -/

inductive InventionRight where
  | toBeNamedInventor
  /-- Right to the patent and all other rights from the invention. -/
  | economic
  deriving DecidableEq, Repr

/-- [DLGS:2005:30 art. 63] «I diritti nascenti dalle invenzioni industriali, tranne il diritto di essere riconosciuto autore, sono alienabili
    e trasmissibili. 2. Il diritto al brevetto per invenzione industriale spetta all'autore dell'invenzione e ai suoi aventi causa.»
    [RD:1942:262 art. 2588] «Il diritto di brevetto spetta all'autore dell'invenzione e ai suoi aventi causa.»
    [RD:1942:262 art. 2589] «tranne il diritto di esserne riconosciuto autore, sono trasferibili»
    After his death that right is claimed by the family: [DLGS:2005:30 art. 62] «dopo la sua morte, dal coniuge e dai discendenti fino al
    secondo grado; in loro mancanza o dopo la loro morte, dai genitori e dagli altri ascendenti ed in mancanza, o dopo la morte anche di
    questi, dai parenti fino al quarto grado incluso». -/
def InventionRight.transferable : InventionRight → Bool
  | .toBeNamedInventor => false
  | .economic => true

/-- Whether a patent can be worked. The buyer or licensee of a dependent patent needs the consent of the owners of the older ones too, or a compulsory
    licence on them: [DLGS:2005:30 art. 71] «Puo' essere concessa licenza obbligatoria se l'invenzione protetta dal brevetto non possa essere
    utilizzata senza pregiudizio dei diritti relativi ad un brevetto concesso in base a domanda precedente.»
    [RD:1942:262 art. 2587] «non pregiudica i diritti dei titolari di questi ultimi, e non puo' essere attuato ne' utilizzato senza il
    consenso di essi. Sono salve le disposizioni delle leggi speciali.»
    [DLGS:2005:30 art. 68] «non puo' essere attuato, ne' utilizzato, senza il consenso dei titolari di questi ultimi» -/
def patentWorkable (dependsOnOlderInForce olderOwnersConsent compulsoryLicence : Bool) : Bool :=
  !dependsOnOlderInForce || olderOwnersConsent || compulsoryLicence

/-- Whether one who used the invention in his business before the filing can go on, or his successor. `transferred`: he passed on this faculty
    alone (`some false`) or with the business in which the invention is used (`some true`).
    [DLGS:2005:30 art. 68] «Chiunque, nel corso dei dodici mesi anteriori alla data di deposito della domanda di brevetto o alla data di
    priorita', abbia fatto uso nella propria azienda dell'invenzione puo' continuare ad usarne nei limiti del preuso. Tale facolta' e'
    trasferibile soltanto insieme all'azienda in cui l'invenzione viene utilizzata.» -/
def priorUseHolds (usedInTheTwelveMonths withinFormerLimits : Bool) (transferred : Option Bool) : Bool :=
  usedInTheTwelveMonths && withinFormerLimits && transferred.getD true

/-- Whether supplying the means of a patented method is presumed to give a licence for it.
    [DLGS:2005:30 art. 67] «Quando il titolare di un brevetto concernente un nuovo metodo o processo industriale somministra ad altri i mezzi
    univocamente destinati ad attuare l'oggetto del brevetto, si presume che abbia anche dato licenza di fare uso di tale metodo o
    processo, purche' non esistano patti contrari.» The other presumption of that article, on identical goods, holds «salvo prova contraria». -/
def licencePresumed (meansOnlyForTheMethod contraryPact : Bool) : Bool := meansOnlyForTheMethod && !contraryPact

/-- Whether others can ask for a compulsory licence of a patent that is not worked enough: after three years from the grant or four from the
    filing, whichever ends later. `suspended`: work was suspended or gravely reduced for over three years, for which paragraph 2 sets no other term. Lack of money, or of
    demand at home for a product sold abroad, is no cause outside his will. The applicant must fulfil art. 72 too (such as having asked for a licence by contract
    in vain). [DLGS:2005:30 art. 70] «qualora l'attuazione dell'invenzione sia stata, per oltre tre anni, sospesa o ridotta»
    [DLGS:2005:30 art. 70] «Trascorsi tre anni dalla data di rilascio del brevetto o quattro anni dalla data di
    deposito della domanda se questo termine scade successivamente al precedente»
    [DLGS:2005:30 art. 70] «La licenza obbligatoria non viene concessa se la mancata o insufficiente attuazione e' dovuta a cause
    indipendenti dalla volonta' del titolare del brevetto o del suo avente causa.» -/
def compulsoryLicenceOpen (filed granted day : Date) (suspended : Bool) (notWorkedEnough causesOutsideHisWill : Finding) : Option Bool :=
  if !suspended && day ≤ Date.max (plainExpiry granted (.years 3)) (plainExpiry filed (.years 4)) then some false
  else match notWorkedEnough, causesOutsideHisWill with
    | .denied, _ | _, .established => some false
    | .established, .denied => some true
    | _, _ => none

/-- Which entry prevails: the effect of a transfer or licence against third persons who acquired rights on the same title and kept them
    lawfully. [DLGS:2005:30 art. 138] «Debbono essere resi pubblici mediante trascrizione presso l'Ufficio italiano brevetti e marchi: a)
    gli atti fra vivi, a titolo oneroso o gratuito, che trasferiscono o estinguono in tutto o in parte, i diritti su titoli di proprieta'
    industriale; b) gli atti fra vivi, a titolo oneroso o gratuito, che costituiscono, modificano o trasferiscono diritti personali o reali
    di godimento»
    [DLGS:2005:30 art. 139] «tranne i testamenti e gli altri atti e sentenze indicati alle lettere d), i) ed l) dell'articolo 138, finche'
    non siano trascritti, non hanno effetto di fronte ai terzi» «Nel conflitto di piu' acquirenti dello stesso diritto di proprieta'
    industriale dal medesimo titolare, e' preferito chi ha trascritto per primo il suo titolo di acquisto.» The order is that of the
    presentation of the requests, here a number; `none`: not entered. -/
def countsAgainst (mine rival : Option Nat) : Bool :=
  match mine, rival with
  | none, _ => false
  | some _, none => true
  | some a, some b => decide (a < b)

/-- An unregistered transfer never counts against a rival, whatever its date. -/
theorem not_entered_no_effect (rival : Option Nat) : countsAgainst none rival = false := rfl

/-! ## Inventions of employees -/

/-- An invention of an employee of a private business or of the administration. -/
structure EmployeeInvention where
  /-- Made in performing the contract or relation of work. -/
  madeAtWork : Bool
  /-- The contract provides for inventive activity as its object. -/
  inventingIsTheObject : Bool
  /-- A pay for that activity is provided for and fixed. -/
  paidForInventing : Bool
  /-- It falls in the field of activity of the employer. -/
  inEmployersField : Bool
  /-- The employer or his successors obtain the patent or use the invention in secret. -/
  patentedOrUsedInSecret : Bool
  deriving DecidableEq, Repr

inductive Allocation where
  /-- The employer owns it and owes nothing more. -/
  | employer
  /-- The employer owns it; a fair premium is due if he patents it or uses it in secret. -/
  | employerWithPremium (due : Bool)
  /-- The inventor owns it; the employer can take a licence or buy the patent, for a price. -/
  | inventorWithOption
  | inventor
  /-- The article does not decide. -/
  | undecided
  deriving DecidableEq, Repr

/-- To whom the invention belongs. For universities, public research bodies and research hospitals see `ResearchInvention`. Reading adopted: where
    the contract has inventing as its object but fixes no pay for it, the second case holds, since the first asks for both. A pay for inventing where that is
    not the object fits neither case: `undecided`. No case allows the parties to agree
    otherwise, and none says that such an agreement is void: whether the premium can be waived beforehand is not decided.
    [DLGS:2005:30 art. 64] «in cui l'attivita' inventiva e' prevista come oggetto del contratto o del rapporto e a tale scopo retribuita, i diritti
    derivanti dall'invenzione stessa appartengono al datore di lavoro, salvo il diritto spettante all'inventore di esserne riconosciuto autore.
    2. Se non e' prevista e stabilita una retribuzione, in compenso dell'attivita' inventiva, e l'invenzione e' fatta nell'esecuzione o
    nell'adempimento di un contratto o di un rapporto di lavoro o di impiego, i diritti derivanti dall'invenzione appartengono al datore di
    lavoro, ma all'inventore, salvo sempre il diritto di essere riconosciuto autore, spetta, qualora il datore di lavoro o suoi aventi causa
    ottengano il brevetto o utilizzino l'invenzione in regime di segretezza industriale, un equo premio»
    [DLGS:2005:30 art. 64] «Qualora non ricorrano le condizioni previste nei commi 1 e 2 e si tratti di invenzione industriale che rientri nel campo di
    attivita' del datore di lavoro, quest'ultimo ha il diritto di opzione»
    [RD:1942:262 art. 2590] «Il prestatore di lavoro ha diritto di essere riconosciuto autore dell'invenzione fatta nello svolgimento del rapporto
    di lavoro.» -/
def EmployeeInvention.allocation (i : EmployeeInvention) : Allocation :=
  if i.madeAtWork then
    if !i.paidForInventing then .employerWithPremium i.patentedOrUsedInSecret
    else if i.inventingIsTheObject then .employer else .undecided
  else if i.inEmployersField then .inventorWithOption
  else .inventor

/-- **What is made at work belongs to the employer; pay decides only about the premium.** -/
theorem employer_owns_iff_at_work (i : EmployeeInvention) (h : i.paidForInventing = true → i.inventingIsTheObject = true) :
    i.madeAtWork = true ↔ i.allocation = .employer ∨ ∃ b, i.allocation = .employerWithPremium b := by
  obtain ⟨w, o, p, f, u⟩ := i
  cases w <;> cases o <;> cases p <;> cases f <;> simp_all [EmployeeInvention.allocation]

/-- Whether an invention patented after the end of the work still counts as made during it. `field`: it falls in the field of activity of the
    business or office he left. A clause for a longer time is not foreseen by the article, which does not say what it is worth.
    [DLGS:2005:30 art. 64] «si considera fatta durante l'esecuzione del contratto o del rapporto di lavoro o d'impiego l'invenzione industriale per
    la quale sia chiesto il brevetto entro un anno da quando l'inventore ha lasciato l'azienda privata o l'amministrazione pubblica nel cui campo di
    attivita' l'invenzione rientra» -/
def countsAsMadeAtWork (left filed : Date) (field : Bool) : Prop := field = true ∧ filed ≤ plainExpiry left (.years 1)

instance (l f : Date) (b : Bool) : Decidable (countsAsMadeAtWork l f b) := by unfold countsAsMadeAtWork; infer_instance

/-- Whether the employer uses his option in time: three months from the day he receives the news that the patent was applied for.
    [DLGS:2005:30 art. 64] «entro tre mesi dalla data di ricevimento della comunicazione dell'avvenuto deposito della domanda di brevetto» -/
def optionInTime (newsReceived exercised : Date) : Prop := exercised ≤ plainExpiry newsReceived (.months 3)

instance (n e : Date) : Decidable (optionInTime n e) := by unfold optionInTime; infer_instance

/-- Price or fee after the option: the help that the employer gave is taken off. `none` if the help is worth more than the price, which the article does
    not foresee. [DLGS:2005:30 art. 64] «verso corresponsione del canone o del prezzo, da fissarsi con deduzione di una somma corrispondente agli
    aiuti che l'inventore abbia comunque ricevuti dal datore di lavoro per pervenire all'invenzione» -/
def optionPrice (value help : NatCents) : Option NatCents := if help ≤ value then some (value - help) else none

/-- Whether the relation made by the option has ended by itself. [DLGS:2005:30 art. 64] «si risolvono di diritto, ove non venga integralmente pagato
    alla scadenza il corrispettivo dovuto» -/
def optionLapses (due paidAtMaturity : NatCents) : Prop := paidAtMaturity < due

/-- One cent less than the price ends the purchase of the patent, without any notice in the text. -/
theorem partial_payment_is_not_enough (due : NatCents) (h : 0 < due) : optionLapses due (due - 1) :=
  Nat.sub_lt h Nat.one_pos

/-- Who fixes the premium, fee or price. [DLGS:2005:30 art. 64] «se non si raggiunga l'accordo circa l'ammontare degli stessi, anche se l'inventore e' un
    dipendente di amministrazione statale, alla determinazione dell'ammontare provvede un collegio di arbitratori» «Se la determinazione e'
    manifestamente iniqua od erronea la determinazione e' fatta dal giudice.» -/
inductive FixedBy where
  | agreement | threeArbitrators | court
  deriving DecidableEq, Repr

def amountFixedBy (agreed : Bool) (manifestlyUnfairOrWrong : Bool) : FixedBy :=
  if agreed then .agreement else if manifestlyUnfairOrWrong then .court else .threeArbitrators

/-! ## Inventions of researchers -/

/-- An invention made in performing a contract, also for a fixed term, with a university, a public research body or a research hospital. -/
structure ResearchInvention where
  /-- Day on which the body received the communication of the invention; `none` if the inventor did not make it. -/
  communicated : Option Date
  /-- The body filed the application for a patent in time. -/
  filedByBody : Bool
  /-- It told the inventor that it is not interested. -/
  noInterest : Bool
  /-- Months by which it prolonged its term, with notice to the inventor, to complete evaluations begun at once. -/
  prolongedMonths : Nat
  deriving DecidableEq, Repr

/-- Last day for the body to file or to refuse. [DLGS:2005:30 art. 65] «entro sei mesi decorrenti dalla ricezione della comunicazione di cui al comma 2,
    deposita la domanda di brevetto o comunica all'inventore l'assenza di interesse a procedervi. Il termine di sei mesi di cui al primo periodo
    e' prorogato per un massimo di tre mesi, previa comunicazione all'inventore» -/
def bodyDeadline (received : Date) (prolongedMonths : Nat) : Date := plainExpiry received (.months (6 + min 3 prolongedMonths))

/-- Whether the inventor can file in his own name. The rights belong to the body from the start. For research paid by others the contract rules the rights:
    `fundedContractInOrder`.
    [DLGS:2005:30 art. 65] «In deroga all'articolo 64, quando l'invenzione industriale e' fatta nell'esecuzione o nell'adempimento di un contratto»
    [DLGS:2005:30 art. 65] «con onere a carico di entrambe le parti di salvaguardare la novita' della stessa»
    [DLGS:2005:30 art. 65] «i diritti nascenti dall'invenzione spettano alla struttura di appartenenza dell'inventore, salvo il diritto spettante
    all'inventore di esserne riconosciuto autore»
    [DLGS:2005:30 art. 65] «Qualora non effettui detta comunicazione, l'inventore non puo' depositare a proprio nome la domanda di brevetto, ai sensi
    del comma 3, fermi restando la possibilita' di rivendica ai sensi dell'articolo 118 e quanto previsto dagli obblighi contrattuali.»
    [DLGS:2005:30 art. 65] «Qualora la struttura di appartenenza non provveda entro il predetto termine a depositare la domanda di brevetto,
    l'inventore puo' procedere autonomamente al deposito a proprio nome della domanda di brevetto. L'inventore puo' altresi' procedere autonomamente
    al deposito qualora la struttura di appartenenza abbia comunicato, in pendenza del predetto termine, l'assenza di interesse a procedervi.» -/
def ResearchInvention.inventorMayFile (i : ResearchInvention) (day : Date) : Bool :=
  match i.communicated with
  | none => false
  | some received => !i.filedByBody && (i.noInterest || decide (bodyDeadline received i.prolongedMonths < day))

/-- An inventor who does not communicate the invention can never file in his own name under this article; if he does and the body does not file, the end of
    its term frees him. -/
theorem researcher_silence (d day : Date) (n : Nat) (h : bodyDeadline d n < day) :
    ResearchInvention.inventorMayFile ⟨none, false, false, n⟩ day = false ∧
    ResearchInvention.inventorMayFile ⟨some d, false, false, n⟩ day = true := by
  simp [ResearchInvention.inventorMayFile, h]

/-- Whether several bodies own the invention in equal parts. [DLGS:2005:30 art. 65] «appartengono a tutte le strutture interessate in parti uguali,
    salva diversa pattuizione e fermo restando quanto previsto dall'articolo 6» -/
def equalShares (agreedOtherwise : Bool) : Bool := !agreedOtherwise

/-- Who rules the rights when somebody else pays for the research, in whole or in part: the contract, which has to follow the ministerial guidelines, unless it
    was made before them. What becomes of a contract that departs from them is not said.
    [DLGS:2005:30 art. 65] «sono disciplinati dagli accordi contrattuali tra le parti redatti sulla base delle linee guida»
    [DLGS:2005:30 art. 65] «Sono fatti salvi gli accordi stipulati tra le parti prima dell'emanazione delle predette linee guida» -/
def fundedContractInOrder (madeBeforeGuidelines followsGuidelines : Bool) : Bool := madeBeforeGuidelines || followsGuidelines

/-! ## Designs of employees -/

/-- Whether the employer owns the registration of a design made by an employee as part of his duties. Here, unlike for inventions, a pact decides first.
    [DLGS:2005:30 art. 38] «Salvo patto contrario, la registrazione per disegni e modelli, che siano opera di dipendenti, in quanto tale opera
    rientri tra le loro mansioni, spetta al datore di lavoro, fermo restando il diritto del dipendente di essere riconosciuto come autore del
    disegno o modello e di fare inserire il suo nome nell'attestato di registrazione.» -/
def employerOwnsDesign (partOfDuties contraryPact : Bool) : Bool := partOfDuties && !contraryPact

/-! ## Trade secrets -/

/-- Information of a business: technical, commercial, and also data, algorithms and mathematical methods for the training of artificial intelligence. -/
structure Information where
  /-- As a whole or in its exact configuration it is not generally known or easily accessible to the experts of the field. -/
  secret : Finding
  valuableBecauseSecret : Finding
  /-- Under measures to be held reasonably adequate to keep it secret. -/
  protectiveMeasures : Finding
  deriving DecidableEq, Repr

/-- Whether it is a trade secret. All three conditions are needed; a clause that merely calls something confidential is not one of them, though it may be a measure.
    [DLGS:2005:30 art. 98] «a) siano segrete, nel senso che non siano nel loro insieme o nella precisa configurazione e combinazione dei loro elementi
    generalmente note o facilmente accessibili agli esperti ed agli operatori del settore; b) abbiano valore economico in quanto segrete; c) siano
    sottoposte, da parte delle persone al cui legittimo controllo sono soggette, a misure da ritenersi ragionevolmente adeguate a mantenerle segrete»
    [DLGS:2005:30 art. 98] «sono ricompresi anche i dati, gli algoritmi e i metodi matematici per l'addestramento di sistemi di intelligenza artificiale» -/
def Information.isTradeSecret (i : Information) : Option Bool :=
  let all := [i.secret, i.valuableBecauseSecret, i.protectiveMeasures]
  if all.any (· == .denied) then some false else if all.all (· == .established) then some true else none

/-- Without protective measures there is no trade secret, however secret and valuable the information is. -/
theorem measures_needed (s v : Finding) : Information.isTradeSecret ⟨s, v, .denied⟩ = some false := by
  cases s <;> cases v <;> rfl

/-- Whether the lawful holder can stop someone who acquires, reveals or uses the secret. `throughUnlawfulUser`: he had it, directly or not, from one who used or
    revealed it unlawfully, and knew that or should have known it.
    [DLGS:2005:30 art. 99] «ha il diritto di vietare ai terzi, salvo proprio consenso, di acquisire, rivelare a terzi od utilizzare, in modo abusivo, tali
    segreti, salvo il caso in cui essi siano stati conseguiti in modo indipendente dal terzo»
    [DLGS:2005:30 art. 99] «era a conoscenza o, secondo le circostanze, avrebbe dovuto essere a conoscenza del fatto che i segreti commerciali erano stati
    ottenuti direttamente o indirettamente da un terzo che li utilizzava o rivelava illecitamente» -/
def secretUseStopped (consent independentlyObtained : Bool) (abusive throughUnlawfulUser : Finding) : Option Bool :=
  if consent || independentlyObtained then some false
  else if abusive == .established || throughUnlawfulUser == .established then some true
  else if abusive == .denied && throughUnlawfulUser == .denied then some false
  else none

/-- Last day for an action. The article does not name the day from which the five years run.
    [DLGS:2005:30 art. 99] «si prescrivono in cinque anni» -/
def secretActionExpires (start : Date) : Date := civilExpiry start (.years 5)

end ItalianLaw.Business.IndustrialProperty
