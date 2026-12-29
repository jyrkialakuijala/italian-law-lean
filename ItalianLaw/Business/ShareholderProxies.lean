import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Business.Cooperatives

/-!
# Proxies for the meeting of a company, and their solicitation

Who may represent a shareholder and how many of them (art. 2372 of the Civil Code), and for listed companies: how many
representatives a holder may appoint, form and duration of the proxy, substitutes, conflict of interest, the
representative designated by the company, solicitation of proxies, associations of shareholders, and the fine for a breach
(*testo unico della finanza*, D.Lgs. 58/1998).

    COVERS DLGS:1998:58 135-novies, 135-decies, 135-undecies, 136-144, 194
    COVERS RD:1942:262 2372
    LEFT OUT DLGS:1998:58 125-bis.1: used only for proxies to the only representative
    LEFT OUT DLGS:1998:58 194.1: from 2027 only breaches of some weight are fined; cited, its criteria are missing
    LEFT OUT DLGS:2026:47 6: cited only for what it changed in art. 135-undecies
    LEFT OUT DLGS:2026:128 10: cited only for the day from which art. 194.1 applies
    LEFT OUT DLGS:1998:58 119: cited only for the companies to which the chapter applies
    LEFT OUT DLGS:2005:82 20, 21: cited only for the signature of an electronic proxy
    LEFT OUT RD:1942:262 2325-bis: cited only for the companies that resort to the market for risk capital
    LEFT OUT RD:1942:262 2539: the number is in Business/Cooperatives.lean; relatives who may represent are missing

Except for art. 2372 these rules bind
[DLGS:1998:58 art. 119] «salvo che sia diversamente specificato, alle societa' italiane con azioni quotate
in mercati regolamentati italiani o di altri paesi dell'Unione Europea». Art. 2372 of
the Civil Code holds for all companies limited by shares, listed or not; its paragraphs on persons who cannot be appointed
and on the highest number of members leave out listed companies other than cooperatives (`GeneralCompany.strictRules`). A
listed cooperative therefore has to keep both sets of rules. A portfolio manager may have a proxy for several meetings
under art. 24 of the same act: `InvestmentContracts.PortfolioClause`.

Record date and communication of the intermediary are in Business/SecuritiesAccounts.lean. Artt. 135-undecies.1,
135-duodecies, 139 and 140 are repealed. A `Bool` about a step is `true` when the step complies.
-/

namespace ItalianLaw.Business.ShareholderProxies

open ItalianLaw.Core

/-! ## Number of representatives, form and duration -/

/-- The representatives appointed for one meeting; substitutes are not counted. -/
structure Appointment where
  representatives : Nat
  accounts : Nat  -- accounts of the holder for which a communication under art. 83-sexies has been made
  oneForEachAccount : Bool  -- each representative is appointed for a different one of these accounts
  /-- The holder named in the communication acts for its own clients, also as a trustee (*intestazione fiduciaria*). -/
  holderActsForClients : Bool
  allClientsOrDesignees : Bool  -- all representatives are those clients or third parties designated by them
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 135-novies] «Colui al quale spetta il diritto di voto puo' indicare un unico rappresentante per
    ciascuna assemblea, salva la facolta' di indicare uno o piu' sostituti.»
    [DLGS:1998:58 art. 135-novies] «In deroga al comma 1, colui al quale spetta il diritto di voto puo' delegare un
    rappresentante diverso per ciascuno dei conti, destinati a registrare i movimenti degli strumenti finanziari, a
    valere sui quali sia stata effettuata la comunicazione prevista dall'articolo 83-sexies»
    [DLGS:1998:58 art. 135-novies] «In deroga al comma 1, qualora il soggetto indicato come titolare delle azioni
    nella comunicazione prevista dall'articolo 83-sexies agisca, anche mediante intestazioni fiduciarie, per conto di
    propri clienti, questi puo' indicare come rappresentante i soggetti per conto dei quali esso agisce ovvero uno o
    piu' terzi designati da tali soggetti.» The same holds for a transfer of the shares by proxy:
    [DLGS:1998:58 art. 135-novies] «I commi 1, 2, 3 e 4 si applicano anche nel caso di trasferimento delle azioni per
    procura.» -/
def Appointment.numberAllowed (a : Appointment) : Bool :=
  decide (a.representatives ≤ 1) ||
  (a.oneForEachAccount && decide (a.representatives ≤ a.accounts)) ||
  (a.holderActsForClients && a.allClientsOrDesignees)

/-- A holder with one account that acts for itself has one representative at most. -/
theorem one_account_one_representative (a : Appointment) (h1 : a.accounts ≤ 1) (h2 : a.holderActsForClients = false) :
    a.numberAllowed = true ↔ a.representatives ≤ 1 := by
  simp only [Appointment.numberAllowed, h2, Bool.false_and, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  omega

inductive ProxyForm where
  | oral
  | paper  -- signed on paper
  | electronicSigned  -- electronic document with a digital, qualified or advanced electronic signature
  /-- Electronic document of another kind; whether it satisfies the written form is for the court. -/
  | electronicOther (sufficient : Finding)
  deriving DecidableEq, Repr

/-- Whether the form of the proxy is good.
    [RD:1942:262 art. 2372] «La rappresentanza deve essere conferita per iscritto e i documenti relativi devono essere
    conservati dalla societa'.»
    [DLGS:1998:58 art. 135-novies] «La delega puo' essere conferita con documento informatico sottoscritto in forma
    elettronica ai sensi dell'articolo 21, comma 2, del decreto legislativo 7 marzo 2005, n. 82.»
    [DLGS:2005:82 art. 20] «Il documento informatico soddisfa il requisito della forma scritta e ha l'efficacia
    prevista dall'articolo 2702 del Codice civile quando vi e' apposta una firma digitale, altro tipo di firma
    elettronica qualificata o una firma elettronica avanzata»
    [DLGS:2005:82 art. 20] «In tutti gli altri casi, l'idoneita' del documento informatico a soddisfare il requisito
    della forma scritta e il suo valore probatorio sono liberamente valutabili in giudizio» Reading adopted: since the
    paragraph named by art. 135-novies is repealed (`article21`), the general rule of art. 20 decides. A document
    formed by a process of art. 20 that identifies its author belongs to `electronicSigned`. -/
def ProxyForm.valid : ProxyForm → Option Bool
  | .oral => some false
  | .paper | .electronicSigned => some true
  | .electronicOther f => f.decide true false

/-- Whether the company keeps the proxies and the papers on them; for how long the article does not say.
    [RD:1942:262 art. 2372] «i documenti relativi devono essere conservati dalla societa'» -/
def companyKeepsProxies (kept : Bool) : Bool := kept

/-- Paragraphs of art. 21 of the code of digital administration, and whether they are in force (`true`) or repealed.
    [DLGS:2005:82 art. 21] «2. COMMA ABROGATO DAL D.LGS. 13 DICEMBRE 2017, N. 217» -/
def article21 : List (String × Bool) :=
  [("1", false), ("2", false), ("2-bis", true), ("2-ter", true), ("3", false), ("4", false), ("5", true)]

/-- FINDING: a dead reference. The paragraph on electronic signatures to which art. 135-novies(6) sends the reader has
    been repealed, so the article itself no longer says which signature a proxy needs. -/
theorem electronic_proxy_dead_reference : article21.lookup "2" = some false := by decide

/-- Whether the by-laws give an electronic way to notify the proxy to the company.
    [DLGS:1998:58 art. 135-novies] «Le societa' indicano nello statuto almeno una modalita' di notifica elettronica
    della delega.» -/
def bylawsOnNoticeComply (electronicWays : Nat) : Bool := decide (1 ≤ electronicWays)

inductive ProxySpan where
  | oneMeeting  -- with its later calls
  | severalMeetings
  deriving DecidableEq, Repr

inductive Grant where
  | general  -- *procura generale*
  | entityToOwnEmployee  -- by a company, association, foundation or other body to one of its employees
  /-- By an Sgr, a Sicav, a harmonised management company, or an entity from outside the Union that manages
      collectively. -/
  | assetManager
  | otherGrant
  deriving DecidableEq, Repr

/-- Whether a proxy for a listed company may cover this span (for others see `GeneralCompany.spanAllowed`).
    `solicited`: given in a solicitation (`solicit`, art. 136).
    [RD:1942:262 art. 2372] «la rappresentanza puo' essere conferita solo per singole assemblee, con effetto anche per
    le successive convocazioni, salvo che si tratti di procura generale o di procura conferita da una societa',
    associazione, fondazione o altro ente collettivo o istituzione ad un proprio dipendente»
    [DLGS:1998:58 art. 135-novies] «Resta fermo quanto previsto dall'articolo 2372 del codice civile.In deroga
    all'articolo 2372, secondo comma, del codice civile, le Sgr, le Sicav, le societa' di gestione armonizzate,
    nonche' i soggetti extracomunitari che svolgono attivita' di gestione collettiva del risparmio, possono conferire
    la rappresentanza per piu' assemblee.»
    [DLGS:1998:58 art. 142] «puo' essere conferita soltanto per singole assemblee gia' convocate, con effetto per le
    eventuali convocazioni successive» -/
def spanAllowed (solicited : Bool) (g : Grant) : ProxySpan → Bool
  | .oneMeeting => true
  | .severalMeetings => !solicited && g != .otherGrant

/-- An asset manager may give a proxy for several meetings, but not in answer to a solicitation. -/
theorem solicited_only_single :
    spanAllowed false .assetManager .severalMeetings = true ∧
    ∀ g, spanAllowed true g .severalMeetings = false := ⟨rfl, fun g => by cases g <;> rfl⟩

/-- Whether a clause on the name and on revocation stands.
    [RD:1942:262 art. 2372] «La delega non puo' essere rilasciata con il nome del rappresentante in bianco ed e'
    sempre revocabile nonostante ogni patto contrario.» -/
def proxyClauseStands (nameLeftBlank madeIrrevocable : Bool) : Bool := !nameLeftBlank && !madeIrrevocable

/-- Whether the representative may hand over a copy, also on a data carrier, in place of the original.
    [DLGS:1998:58 art. 135-novies] «Il rappresentante puo', in luogo dell'originale, consegnare o trasmettere una
    copia, anche su supporto informatico, della delega, attestando sotto la propria responsabilita' la conformita'
    della delega all'originale e l'identita' del delegante.» -/
def copyAccepted (attestsConformity attestsIdentityOfGrantor : Bool) : Bool :=
  attestsConformity && attestsIdentityOfGrantor

/-- Whether the representative keeps the original, and a trace of the voting instructions it received, long enough.
    [DLGS:1998:58 art. 135-novies] «Il rappresentante conserva l'originale della delega e tiene traccia delle
    istruzioni di voto eventualmente ricevute per un anno a decorrere dalla conclusione dei lavori assembleari.» Whether
    this also binds one who has handed the original itself to the company is not said. -/
def keptLongEnough (endOfMeeting : Date) (originalUntil instructionsUntil : Date) (anyInstructions : Bool) : Bool :=
  let last := plainExpiry endOfMeeting (.years 1)
  decide (last ≤ originalUntil) && (!anyInstructions || decide (last ≤ instructionsUntil))

/-- Destroying the proxies of a meeting of 20 October 2026 at the end of June breaks the rule. -/
theorem kept_example :
    keptLongEnough ⟨2026, 10, 20⟩ ⟨2027, 6, 30⟩ ⟨2027, 6, 30⟩ false = false ∧
    keptLongEnough ⟨2026, 10, 20⟩ ⟨2027, 10, 20⟩ ⟨2027, 10, 20⟩ true = true := by decide

/-! ## Conflict of interest and substitutes -/

/-- What ties the representative or the substitute to the company. -/
inductive Tie where
  | control  -- controls the company, is controlled by it, or is under common control with it, also jointly
  | association  -- is associated with the company, or one has a significant influence over the other
  | bodyMember  -- member of the administrative or supervisory body of the company or of one of the persons above
  /-- Employee or auditor of the company or of a person tied to it by `control` (not of one tied by `association`). -/
  | employeeOrAuditor
  | spouse  -- spouse of a person of one of the first three kinds
  | relative (degree : Nat)  -- relative or relative by marriage, of this degree, of the same persons
  /-- Self-employed or salaried work or other relations of a pecuniary nature with the company, with persons of one of
      the first three kinds or with their spouses and relatives; whether they compromise independence. It is not clear
      whether work too counts only then. -/
  | business (compromised : Finding)
  | noneOfThese
  deriving DecidableEq, Repr

/-- Whether there is a conflict of interest; `none`: the article does not decide. The list holds for every case, but
    the article does not say that it is complete.
    [DLGS:1998:58 art. 135-decies] «sussiste in ogni caso un conflitto di interessi ove il rappresentante o il
    sostituto»
    [DLGS:1998:58 art. 135-decies] «controlli, anche congiuntamente, la societa' o ne sia controllato, anche
    congiuntamente, ovvero sia sottoposto a comune controllo con la societa'»
    [DLGS:1998:58 art. 135-decies] «sia collegato alla societa' o eserciti un'influenza notevole su di essa ovvero
    quest'ultima eserciti sul rappresentante stesso un'influenza notevole»
    [DLGS:1998:58 art. 135-decies] «sia un componente dell'organo di amministrazione o di controllo della societa' o
    dei soggetti indicati alle lettere a) e b)»
    [DLGS:1998:58 art. 135-decies] «sia un dipendente o un revisore della societa' o dei soggetti indicati alla
    lettera a)»
    [DLGS:1998:58 art. 135-decies] «sia coniuge, parente o affine entro quarto grado dei soggetti indicati alle
    lettere da a) a c)»
    [DLGS:1998:58 art. 135-decies] «da rapporti di lavoro autonomo o subordinato ovvero da altri rapporti di natura
    patrimoniale che ne compromettano l'indipendenza» -/
def Tie.conflict : Tie → Option Bool
  | .control | .association | .bodyMember | .employeeOrAuditor | .spouse => some true
  | .relative d => if d ≤ 4 then some true else none
  | .business .established => some true
  | .business _ | .noneOfThese => none

/-- Whether a proxy to this representative is allowed. `conflict`: `Tie.conflict`, or the finding of a court.
    `disclosedInWriting`: the representative can prove that it told the member in writing the circumstances of the
    conflict.
    [DLGS:1998:58 art. 135-decies] «Il conferimento di una delega ad un rappresentante in conflitto di interessi e'
    consentito purche' il rappresentante comunichi per iscritto al socio le circostanze da cui deriva tale conflitto e
    purche' vi siano specifiche istruzioni di voto per ciascuna delibera in relazione alla quale il rappresentante
    dovra' votare per conto del socio. Spetta al rappresentante l'onere della prova di aver comunicato al socio le
    circostanze che danno luogo al conflitto d'interessi.Non si applica l'articolo 1711, secondo comma, del codice
    civile.»
    [DLGS:1998:58 art. 135-decies] «Il presente articolo si applica anche nel caso di trasferimento delle azioni per
    procura.» What becomes of the votes cast under a proxy that was not allowed the article does not say. -/
def proxyAllowed (conflict : Option Bool) (disclosedInWriting instructionsForEachItem : Bool) : Option Bool :=
  if disclosedInWriting && instructionsForEachItem then some true else conflict.map (!·)

/-- Disclosure and instructions item by item satisfy art. 135-decies whatever the ties. In a listed cooperative art.
    2372 may still bar the person (`Relation.mayRepresent`). -/
theorem disclosure_and_instructions_suffice (c : Option Bool) : proxyAllowed c true true = some true := rfl

/-- A director of the company with written disclosure but a general instruction only may not be the representative. -/
theorem director_needs_instructions : proxyAllowed Tie.bodyMember.conflict true false = some false := rfl

/-- Whether the representative may be replaced by this substitute. The last two inputs as in `proxyAllowed`; the duty
    to disclose stays with the representative.
    [DLGS:1998:58 art. 135-novies] «Se la delega prevede tale facolta', il delegato puo' farsi sostituire da un
    soggetto di propria scelta, fermo il rispetto dell'articolo 135-decies, comma 3, e ferma la facolta' del
    rappresentato di indicare uno o piu' sostituti.»
    [DLGS:1998:58 art. 135-decies] «La sostituzione del rappresentante con un sostituto in conflitto di interessi e'
    consentita solo qualora il sostituto sia stato indicato dal socio. Si applica in tal caso il comma 1. Gli obblighi
    di comunicazione e il relativo onere della prova rimangono in capo al rappresentante.» Reading adopted: a free
    choice is enough if the proxy allows it, although art. 135-novies also leaves in force
    [RD:1942:262 art. 2372] «Il rappresentante puo' farsi sostituire solo da chi sia espressamente indicato nella
    delega.» Under the other reading, that the person must be named in the proxy, the paragraph on free choice would
    have no use. A solicited proxy follows `promoterSubstituteAllowed`. -/
def substituteAllowed (namedByMember proxyAllowsFreeChoice : Bool) (conflict : Option Bool)
    (disclosedInWriting instructionsForEachItem : Bool) : Option Bool :=
  if namedByMember then proxyAllowed conflict disclosedInWriting instructionsForEachItem
  else if proxyAllowsFreeChoice then conflict.map (!·)
  else some false

/-- A substitute with a conflict whom the representative chose itself is never allowed, whatever was disclosed. -/
theorem conflicted_free_choice_barred (free d i : Bool) : substituteAllowed false free (some true) d i = some false := by
  cases free <;> rfl

/-! ## Every company limited by shares: art. 2372 of the Civil Code -/

/-- A company limited by shares, or a cooperative under the rules on such companies. -/
structure GeneralCompany where
  listed : Bool  -- shares on a regulated market
  widelyHeld : Bool  -- shares spread among the public to a considerable extent
  cooperative : Bool
  capital : NatCents
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2325-bis] «sono societa' che fanno ricorso al mercato del capitale di rischio le societa' con
    azioni quotate in mercati regolamentati o diffuse fra il pubblico in misura rilevante» -/
def GeneralCompany.resortsToMarket (c : GeneralCompany) : Bool := c.listed || c.widelyHeld

/-- Whether the by-laws may exclude or limit representation.
    [RD:1942:262 art. 2372] «Coloro ai quali spetta il diritto di voto possono farsi rappresentare nell'assemblea
    salvo che, nelle societa' che non fanno ricorso al mercato del capitale di rischio e nelle societa' cooperative,
    lo statuto disponga diversamente.» -/
def GeneralCompany.bylawsMayLimit (c : GeneralCompany) : Bool := !c.resortsToMarket || c.cooperative

/-- Whether a proxy may cover this span. Only companies that resort to the market are bound to single meetings.
    [RD:1942:262 art. 2372] «Nelle societa' che fanno ricorso al mercato del capitale di rischio la rappresentanza
    puo' essere conferita solo per singole assemblee, con effetto anche per le successive convocazioni, salvo che si
    tratti di procura generale o di procura conferita da una societa', associazione, fondazione o altro ente
    collettivo o istituzione ad un proprio dipendente.» `none`: an asset manager in a widely held company that is not
    listed; the derogation of art. 135-novies(8) names no kind of company, but stands in a chapter on listed ones. -/
def GeneralCompany.spanAllowed (c : GeneralCompany) (g : Grant) (s : ProxySpan) : Option Bool :=
  if !c.resortsToMarket then some true
  else if !c.listed && g == .assetManager && s == .severalMeetings then none
  else some (ShareholderProxies.spanAllowed false g s)

/-- Whether another may stand in for the representative where art. 135-novies does not apply (for listed companies see
    `substituteAllowed`).
    [RD:1942:262 art. 2372] «Il rappresentante puo' farsi sostituire solo da chi sia espressamente indicato nella
    delega.» -/
def generalSubstituteAllowed (namedInProxy : Bool) : Bool := namedInProxy

/-- Whether the person who appears for a representative that is a company or another body may do so.
    [RD:1942:262 art. 2372] «Se la rappresentanza e' conferita ad una societa', associazione, fondazione od altro ente
    collettivo o istituzione, questi possono delegare soltanto un proprio dipendente o collaboratore.» This paragraph
    holds for listed companies too: [DLGS:1998:58 art. 135-novies] «Resta fermo quanto previsto dall'articolo 2372 del
    codice civile.» -/
def bodyMaySend (employeeOrCollaboratorOfTheBody : Bool) : Bool := employeeOrCollaboratorOfTheBody

/-- What the representative is to the company whose meeting it is. -/
inductive Relation where
  | bodyMember  -- member of its administrative or supervisory body
  | employee
  | controlledCompany
  | controlledBodyMember  -- member of the administrative or supervisory body of a company it controls
  | controlledEmployee  -- employee of a company it controls
  | noneOfThese  -- also a shareholder, or a company that controls it: the article does not name them
  deriving DecidableEq, Repr

/-- Whether the paragraphs on persons who cannot be appointed and on the number of members apply.
    [RD:1942:262 art. 2372] «Le disposizioni del quinto e del sesto comma non si applicano alle societa' con azioni
    quotate nei mercati regolamentati diverse dalle societa' cooperative.» -/
def GeneralCompany.strictRules (c : GeneralCompany) : Bool := !c.listed || c.cooperative

/-- Whether this person may represent a shareholder. In a listed company that is no cooperative the paragraph does not
    apply, and `proxyAllowed` decides. No disclosure and no instruction lifts the bar elsewhere.
    [RD:1942:262 art. 2372] «La rappresentanza non puo' essere conferita ne' ai membri degli organi amministrativi o
    di controllo o ai dipendenti della societa', ne' alle societa' da essa controllate o ai membri degli organi
    amministrativi o di controllo o ai dipendenti di queste.»
    [RD:1942:262 art. 2372] «Le disposizioni del quinto e del sesto comma di questo articolo si applicano anche nel
    caso di girata delle azioni per procura.» What becomes of the votes cast the article does not say. -/
def Relation.mayRepresent (r : Relation) (c : GeneralCompany) : Bool := !c.strictRules || r == .noneOfThese

/-- An employee of the company may not represent a shareholder, unless the shares are listed and the company is no
    cooperative. -/
theorem employee_only_if_listed (c : GeneralCompany) :
    Relation.employee.mayRepresent c = true ↔ c.listed = true ∧ c.cooperative = false := by
  cases c with | mk l w k n => cases l <;> cases k <;> simp [Relation.mayRepresent, GeneralCompany.strictRules]

/-- Greatest number of members whom the same person may represent in a meeting; `none`: this article sets no limit.
    [RD:1942:262 art. 2372] «La stessa persona non puo' rappresentare in assemblea piu' di venti soci o, se si tratta
    di societa' previste nel secondo comma di questo articolo, piu' di cinquanta soci se la societa' ha capitale non
    superiore a cinque milioni di euro, piu' di cento soci se la societa' ha capitale superiore a cinque milioni di
    euro e non superiore a venticinque milioni di euro, e piu' di duecento soci se la societa' ha capitale superiore a
    venticinque milioni di euro.» The companies of the second paragraph are those that resort to the market. -/
def GeneralCompany.mostMembers (c : GeneralCompany) : Option Nat :=
  if !c.strictRules then none
  else some (if !c.resortsToMarket then 20
    else if c.capital ≤ euros 5000000 then 50
    else if c.capital ≤ euros 25000000 then 100
    else 200)

inductive Representative where
  | member
  | notAMember
  | designated  -- the representative designated by the company under art. 135-undecies
  deriving DecidableEq, Repr

/-- Whether one representative may act for `n` members. `peoplesBank`: number in the by-laws of a cooperative people's
    bank. A member of a cooperative has the lower limit of `Cooperatives.proxies`:
    [RD:1942:262 art. 2372] «Resta fermo quanto previsto dall'articolo 2539.» `none`: that number is not decided, or a
    designated representative goes beyond the limit of art. 2372; for it [DLGS:1998:58 art. 135-undecies] «in deroga
    all'articolo 150-bis, comma 2-bis, del T.U. bancario e all'articolo 2539, primo comma, del codice civile» does not
    name art. 2372. -/
def GeneralCompany.numberAllowed (c : GeneralCompany) (r : Representative) (peoplesBank : Option Nat) (n : Nat) :
    Option Bool :=
  let general := match c.mostMembers with
    | none => true
    | some m => decide (n ≤ m)
  match r with
  | .member => if c.cooperative then (Cooperatives.proxies false peoplesBank).map (fun m => general && decide (n ≤ m))
    else some general
  | .notAMember => some general
  | .designated => if general then some true else none

/-- Fifty members at a capital of exactly five million euros, a hundred at one cent more; twenty in a closed company,
    ten for a member of a cooperative, and no limit in a listed company. -/
theorem number_limits (n : Nat) :
    (GeneralCompany.mk false true false (euros 5000000)).mostMembers = some 50 ∧
    (GeneralCompany.mk false true false (euros 5000000 + 1)).mostMembers = some 100 ∧
    (GeneralCompany.mk false true false (euros 25000000 + 1)).mostMembers = some 200 ∧
    (GeneralCompany.mk false false false n).mostMembers = some 20 ∧
    (GeneralCompany.mk false false true 0).numberAllowed .member none 11 = some false ∧
    (GeneralCompany.mk true true false n).mostMembers = none := by
  refine ⟨by decide, by decide, by decide, rfl, by decide, rfl⟩

/-! ## The representative designated by the company -/

/-- First day of a meeting to which the paragraph on companies on a multilateral facility and on cooperatives applies.
    [DLGS:1998:58 art. 135-undecies] «si applicano alle assemblee da svolgersi successivamente al 30 settembre 2026» -/
def printedTextFrom : Date := ⟨2026, 10, 1⟩

inductive Company where
  | listed  -- with listed shares, not a cooperative
  | facility  -- with shares on a multilateral trading facility, not a cooperative
  | cooperative
  deriving DecidableEq, Repr

/-- Whether the company has to designate a representative for the meeting. For listed companies the duty is older than
    2026: the decree of that year only added a paragraph and shortened the heading:
    [DLGS:2026:47 art. 6] «dopo il comma 5 e' aggiunto il seguente» `none`: a meeting of another company
    under the earlier rules, which are not at hand.
    [DLGS:1998:58 art. 135-undecies] «Salvo che lo statuto disponga diversamente, le societa' con azioni quotate
    designano per ciascuna assemblea un soggetto al quale i soci possono conferire»
    [DLGS:1998:58 art. 135-undecies] «Lo statuto delle societa' le cui azioni sono negoziate su un sistema
    multilaterale di negoziazione e delle societa' cooperative, in deroga all'articolo 150-bis, comma 2-bis, del T.U.
    bancario e all'articolo 2539, primo comma, del codice civile, puo' prevedere che l'intervento in assemblea,
    ordinaria e straordinaria, possa avvenire anche mediante il rappresentante designato ai sensi del presente
    articolo, con esclusione del comma 5 limitatamente alle societa' cooperative.» `bylawsOtherwise`: for a listed
    company, the by-laws rule out the designation; for the others, they provide for it. Whether a cooperative with
    listed shares falls under the first sentence too is not said; here it follows the second. -/
def mustDesignate (meeting : Date) (c : Company) (bylawsOtherwise : Bool) : Option Bool :=
  match c with
  | .listed => some (!bylawsOtherwise)
  | .facility | .cooperative => if meeting < printedTextFrom then none else some bylawsOtherwise

/-- Whether a proxy to the designated representative, or its revocation, is still in time. `openDaysLeft`: open market
    days after the day of the act and before the day fixed for the meeting (or for its later call).
    [DLGS:1998:58 art. 135-undecies] «entro la fine del secondo giorno di mercato aperto precedente la data fissata
    per l'assemblea, anche in convocazione successiva alla prima»
    [DLGS:1998:58 art. 135-undecies] «La delega e le istruzioni di voto sono sempre revocabili entro il termine
    indicato nel comma 1.» On the second open day before the meeting one open day is left. -/
def designatedInTime (openDaysLeft : Nat) : Bool := decide (1 ≤ openDaysLeft)

/-- Whether the proxy to the designated representative is taken as it must be. The content of the form is set by a
    regulation of the Consob (`formAsRegulated`).
    [DLGS:1998:58 art. 135-undecies] «La delega e' conferita mediante la sottoscrizione di un modulo di delega il cui
    contenuto e' disciplinato dalla Consob con regolamento. Il conferimento della delega non comporta spese per il
    socio.» -/
def designatedProxyComplies (signedForm formAsRegulated chargedToMember : Bool) : Bool :=
  signedForm && formAsRegulated && !chargedToMember

/-- Shares of a proxy to the designated representative that count for one proposal: whether the meeting is duly
    constituted (first), and majority and share of capital needed for approval (second).
    [DLGS:1998:58 art. 135-undecies] «una delega con istruzioni di voto su tutte o alcune delle proposte all'ordine
    del giorno. La delega ha effetto per le sole proposte in relazione alle quali siano conferite istruzioni di voto.»
    [DLGS:1998:58 art. 135-undecies] «Le azioni per le quali e' stata conferita la delega, anche parziale, sono
    computate ai fini della regolare costituzione dell'assemblea. In relazione alle proposte per le quali non siano
    state conferite istruzioni di voto, le azioni non sono computate ai fini del calcolo della maggioranza e della
    quota di capitale richiesta per l'approvazione delle delibere.» -/
def designatedShares (shares : Nat) (instructed : Bool) : Nat × Nat := (shares, if instructed then shares else 0)

inductive Recipient where
  | ownStaff  -- its own employees and auxiliaries, bound to the same secrecy
  | anyoneElse  -- also the company, its directors and other members
  deriving DecidableEq, Repr

/-- Whether the designated representative may tell the content of the voting instructions.
    [DLGS:1998:58 art. 135-undecies] «Mantiene altresi' la riservatezza sul contenuto delle istruzioni di voto
    ricevute fino all'inizio dello scrutinio, salva la possibilita' di comunicare tali informazioni ai propri
    dipendenti e ausiliari, i quali sono soggetti al medesimo di dovere di riservatezza.» -/
def mayTellInstructions (r : Recipient) (countingStarted : Bool) : Bool := countingStarted || r == .ownStaff

/-- Before the counting the company cannot learn from its own designated representative how the votes stand. -/
theorem company_waits_for_counting (counting : Bool) : mayTellInstructions .anyoneElse counting = counting := by
  cases counting <;> rfl

/-- Whether the designated representative has fulfilled its duty to tell its interests, its own or of others.
    [DLGS:1998:58 art. 135-undecies] «Il soggetto designato come rappresentante e' tenuto a comunicare eventuali
    interessi che per conto proprio o di terzi abbia rispetto alle proposte di delibera all'ordine del giorno.» -/
def interestsTold (hasInterest told : Bool) : Bool := !hasInterest || told

inductive Attendance where
  | open_  -- members may also attend in another way
  | onlyThroughDesignatedByBoard  -- so decided by the board under art. 125-bis.1(2)
  | onlyThroughDesignatedByBylaws
  deriving DecidableEq, Repr

/-- Whether the designated representative may also take ordinary proxies or sub-proxies under art. 135-novies.
    [DLGS:1998:58 art. 135-undecies] «Al soggetto designato come rappresentante non possono essere conferite deleghe
    se non nel rispetto del presente articolo.»
    [DLGS:1998:58 art. 125-bis.1] «esclusivamente per il tramite del rappresentante designato dalla societa' ai sensi
    dell'articolo 135-undecies, cui possono essere conferite deleghe o sub-deleghe ai sensi dell'articolo 135-novies,
    in deroga all'articolo 135-undecies, comma 4» The derogation stands in the sentence on the decision of the board;
    whether it also holds when the by-laws make this the only way is not said: `none`. Art. 125-bis.1 applies to
    meetings from `printedTextFrom` on; for earlier ones the last two answers do not hold. -/
def ordinaryProxyToDesignated : Attendance → Option Bool
  | .open_ => some false
  | .onlyThroughDesignatedByBoard => some true
  | .onlyThroughDesignatedByBylaws => none

/-- Whether the designated representative may vote differently from the instructions. `caseOfRegulation`: one of the
    cases that the Consob may establish; `anyTie`: one of the conditions of art. 135-decies.
    [DLGS:1998:58 art. 135-undecies] «la Consob puo' stabilire i casi in cui il rappresentante che non si trovi in
    alcuna delle condizioni indicate all'articolo 135-decies puo' esprimere un voto difforme da quello indicato nelle
    istruzioni» -/
def mayDepart (c : Company) (caseOfRegulation anyTie : Bool) : Bool :=
  c != .cooperative && caseOfRegulation && !anyTie

/-! ## Solicitation of proxies -/

/-- An association of shareholders. `holdings`: shares with voting rights of each member that is a natural person (0 for
    one who owns none and so does not count). -/
structure Association where
  authenticatedDeed : Bool
  noOtherBusiness : Bool  -- it carries on no business, or only activities directly instrumental to its purpose
  holdings : List Nat
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 141] «sono costituite con scrittura privata autenticata»
    [DLGS:1998:58 art. 141] «non esercitano attivita' di impresa, salvo quelle direttamente strumentali al
    raggiungimento dello scopo associativo»
    [DLGS:1998:58 art. 141] «sono composte da almeno cinquanta persone fisiche ciascuna delle quali e' proprietaria di
    un quantitativo di azioni non superiore allo 0,1 per cento del capitale sociale rappresentato da azioni con
    diritto di voto» Reading adopted: fifty such persons are enough, also beside larger holders. Under the other
    reading no member may hold more. `votingCapital` in shares. -/
def Association.qualifies (a : Association) (votingCapital : Nat) : Bool :=
  a.authenticatedDeed && a.noOtherBusiness &&
  decide (50 ≤ (a.holdings.filter (fun h => decide (0 < h ∧ 1000 * h ≤ votingCapital))).length)

/-- A request to give proxies. -/
structure Request where
  addressees : Nat  -- shareholders addressed, members of a qualifying association that asks not counted
  ownMembers : Nat  -- members of a qualifying association (`Association.qualifies`) that asks them; 0 for anyone else
  onSpecificProposals : Bool
  withRecommendations : Bool  -- with recommendations, statements or other indications suited to influence the vote
  deriving DecidableEq, Repr

/-- Whether so many addressees make the request a solicitation. The definition can be read in two ways: more than two
    hundred addressees in both cases, or only where the request has no recommendations. Where they differ, for a
    request with recommendations to two hundred shareholders or fewer: `none`.
    [DLGS:1998:58 art. 136] «la richiesta di conferimento di deleghe di voto rivolta a piu' di duecento azionisti su
    specifiche proposte di voto ovvero accompagnata da raccomandazioni, dichiarazioni o altre indicazioni idonee a
    influenzare il voto» -/
def solicitsCount (n : Nat) (specific recommends : Bool) : Option Bool :=
  if 200 < n then some (specific || recommends)
  else if recommends && decide (0 < n) then none
  else some false

/-- Whether a request is a solicitation, so that artt. 137–144 apply.
    [DLGS:1998:58 art. 141] «Non costituisce sollecitazione ai sensi dell'articolo 136, comma 1, lettera b), la
    richiesta di conferimento di deleghe di voto accompagnata da raccomandazioni, dichiarazioni o altre indicazioni
    idonee a influenzare il voto rivolta ai propri associati dalle associazioni di azionisti»
    [DLGS:1998:58 art. 141] «Le deleghe conferite all'associazione di azionisti ai sensi del comma 1 non sono
    computate ai fini del calcolo del limite di duecento azionisti previsto dall'articolo 136, comma 1, lettera b).»
    The exemption names only requests with recommendations, so without them the association's members count like
    others. -/
def Request.solicit (r : Request) : Option Bool :=
  if r.withRecommendations then solicitsCount r.addressees r.onSpecificProposals true
  else solicitsCount (r.addressees + r.ownMembers) r.onSpecificProposals false

/-- An association may write to its own members with recommendations, however many they are. -/
theorem association_exempt (n : Nat) (s : Bool) : (Request.mk 0 n s true).solicit = some false := by
  simp [Request.solicit, solicitsCount]

/-- FINDING: the exemption is lost by leaving the recommendations out: 201 members asked on specific proposals without
    a word of advice are solicited, with advice they are not. -/
theorem advice_makes_it_exempt :
    (Request.mk 0 201 true false).solicit = some true ∧ (Request.mk 0 201 true true).solicit = some false := by decide

/-- Two hundred is not enough, two hundred and one is. -/
theorem two_hundred :
    (Request.mk 200 0 true false).solicit = some false ∧ (Request.mk 201 0 true false).solicit = some true := by decide

inductive Securities where
  | listedShares
  /-- Securities other than shares of an Italian company, on a regulated market of the Union with its consent. -/
  | listedOther
  | otherSecurities
  deriving DecidableEq, Repr

/-- Whether the section on solicitation applies.
    [DLGS:1998:58 art. 137] «Le disposizioni della presente sezione non si applicano alle societa' cooperative.»
    [DLGS:1998:58 art. 137] «Le disposizioni della presente sezione si applicano anche alle societa' italiane con
    strumenti finanziari diversi dalle azioni ammessi con il consenso dell'emittente alla negoziazione sui mercati
    regolamentati italiani o di altri Paesi dell'Unione europea, con riguardo al conferimento della rappresentanza per
    l'esercizio del diritto di voto nelle assemblee dei titolari di tali strumenti finanziari.» -/
def solicitationRulesApply (cooperative : Bool) (s : Securities) : Bool := !cooperative && s != .otherSecurities

/-- Whether a clause of the by-laws binds a proxy given in a solicitation under the section.
    [DLGS:1998:58 art. 137] «Le clausole statutarie che limitano in qualsiasi modo la rappresentanza nelle assemblee
    non si applicano alle deleghe di voto conferite in conformita' delle disposizioni della presente sezione.»
    [DLGS:1998:58 art. 137] «Lo statuto puo' prevedere disposizioni dirette a facilitare l'espressione del voto
    tramite delega da parte degli azionisti dipendenti.» -/
def bylawClauseBinds (limitsRepresentation : Bool) : Bool := !limitsRepresentation

/-- How the promoter, who may be the issuer itself, goes about it.
    [DLGS:1998:58 art. 136] «compreso l'emittente, o i soggetti che congiuntamente promuovono la sollecitazione» -/
structure Solicitation where
  prospectusSpread : Bool
  proxyFormSpread : Bool
  /-- The law provides for controls on holdings in this company (as for some supervised ones). -/
  holdingsControlled : Bool
  /-- Copy of prospectus and form was sent to the competent supervisory authorities before the solicitation. -/
  copySentBefore : Bool
  forbiddenOrSuspended : Bool  -- by the Consob or by these authorities
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 138] «La sollecitazione e' effettuata dal promotore mediante la diffusione di un prospetto e di
    un modulo di delega.»
    [DLGS:1998:58 art. 144] «Nei casi in cui la legge preveda forme di controllo sulle partecipazioni al capitale
    delle societa', copia del prospetto e del modulo di delega deve essere inviata alle autorita' di vigilanza
    competenti prima della sollecitazione. Le autorita' vietano la sollecitazione quando pregiudica il perseguimento
    delle finalita' inerenti ai controlli sulle partecipazioni al capitale.»
    [DLGS:1998:58 art. 144] «sospendere l'attivita' di sollecitazione in caso di fondato sospetto di violazione delle
    disposizioni della presente sezione ovvero vietarla in caso di accertata violazione delle predette disposizioni»
    The content of prospectus and form and the procedure are left to the Consob: [DLGS:1998:58 art. 144] «stabilisce
    con regolamento regole di trasparenza e correttezza per lo svolgimento della sollecitazione e della raccolta di
    deleghe». -/
def Solicitation.complies (s : Solicitation) : Bool :=
  s.prospectusSpread && s.proxyFormSpread && (!s.holdingsControlled || s.copySentBefore) && !s.forbiddenOrSuspended

/-- Whether another may vote in place of the promoter.
    [DLGS:1998:58 art. 138] «Il voto relativo alle azioni per le quali e' stata rilasciata la delega e' esercitato dal
    promotore. Il promotore puo' farsi sostituire solo da chi sia espressamente indicato nel modulo di delega e nel
    prospetto di sollecitazione» -/
def promoterSubstituteAllowed (namedInForm namedInProspectus : Bool) : Bool := namedInForm && namedInProspectus

/-- A proxy given in a solicitation. -/
structure SolicitedProxy where
  signedByGrantor : Bool
  revocable : Bool
  oneMeetingAlreadyCalled : Bool  -- for a single meeting, called when the proxy is given
  inBlank : Bool
  dated : Bool
  namesDelegate : Bool
  givesInstructions : Bool
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 142] «La delega di voto e' sottoscritta dal delegante, e' revocabile e puo' essere conferita
    soltanto per singole assemblee gia' convocate, con effetto per le eventuali convocazioni successive; essa non puo'
    essere rilasciata in bianco e indica la data, il nome del delegato e le istruzioni di voto.» The rules on
    representatives and conflicts above hold too: [DLGS:1998:58 art. 137] «Al conferimento di deleghe di voto ai sensi
    della presente sezione si applicano gli articoli 135-novies e 135-decies.» The section does not say whether a
    proxy that lacks one of these points is void. -/
def SolicitedProxy.complies (p : SolicitedProxy) : Bool :=
  p.signedByGrantor && p.revocable && p.oneMeetingAlreadyCalled && !p.inBlank && p.dated && p.namesDelegate &&
  p.givesInstructions

/-- Whether the representative has to vote on an item of the agenda for the grantor.
    [DLGS:1998:58 art. 142] «La delega puo' essere conferita anche solo per alcune delle proposte di voto indicate nel
    modulo di delega o solo per alcune materie all'ordine del giorno. Il rappresentante e' tenuto a votare per conto
    del delegante anche sulle materie iscritte all'ordine del giorno, sulle quali abbia ricevuto istruzioni, non
    oggetto della sollecitazione.» A form that offers only all proposals or none breaks the first sentence. All shares
    count for the constitution of the meeting: [DLGS:1998:58 art. 142] «Le azioni per le quali e' stata conferita la
    delega, anche parziale, sono computate ai fini della regolare costituzione dell'assemblea.» -/
def mustVoteOn (onAgenda instructed : Bool) : Bool := onAgenda && instructed

/-- Whether the promoter answers for damage from a breach of these rules, and who has to prove care: without proof of
    the diligence required the promoter is taken not to have used it. `breach`: also information not suited to an
    informed decision or incomplete.
    [DLGS:1998:58 art. 143] «devono essere idonee a consentire all'azionista di assumere una decisione consapevole;
    dell'idoneita' risponde il promotore»
    [DLGS:1998:58 art. 143] «Il promotore e' responsabile della completezza delle informazioni diffuse nel corso della
    sollecitazione.»
    [DLGS:1998:58 art. 143] «spetta al promotore l'onere della prova di avere agito con la diligenza richiesta» -/
def promoterLiable (breach : Finding) (damage diligenceProved : Bool) : Option Bool :=
  if damage && !diligenceProved then breach.decide true false else some false

/-! ## Fine -/

inductive Provision where
  | solicitation  -- art. 138: prospectus, form, substitutes
  | solicitedProxy  -- art. 142(1) and (2)
  | copyToAuthorities  -- art. 144(4)
  | consobRegulation  -- the regulation under art. 144(1)
  | designatedDuties  -- art. 135-undecies(4): interests, secrecy and proxies of the designated representative
  | information  -- art. 143
  | otherRule  -- artt. 135-novies, 135-decies, the rest of art. 135-undecies, art. 137
  deriving DecidableEq, Repr

/-- Least and highest fine under art. 194, for the promoter or the designated representative of a company with listed
    shares.
    [DLGS:1998:58 art. 194] «Il soggetto che promuove una sollecitazione di deleghe di voto che viola le norme degli
    articoli 138, 142, commi 1 e 2, 144, comma 4, e del regolamento emanato a norma dell'articolo 144, comma 1, e'
    punito con la sanzione amministrativa pecuniaria da euro cinquemila a euro settecentocinquantamila.»
    [DLGS:1998:58 art. 194] «La sanzione prevista al comma 2 si applica al rappresentante designato dalla societa' con
    azioni quotate che viola l'articolo 135-undecies, comma 4.» A company or body pays itself; its managers and staff
    do so too only in some cases: [DLGS:1998:58 art. 194] «nei casi previsti dall'articolo 190-bis, comma 1, lettera
    a)». `none`: this article has no fine, which does not make the conduct lawful.
    Not yet applied in 2026: [DLGS:1998:58 art. 194.1] «Le sanzioni amministrative previste dal presente decreto si
    applicano quando le violazioni rivestono carattere rilevante secondo quanto stabilito con regolamento»
    [DLGS:2026:128 art. 10] «a partire dal nono mese successivo dalla data di entrata in vigore del presente decreto»,
    which was 7 August 2026. -/
def fineRange : Provision → Option (NatCents × NatCents)
  | .information | .otherRule => none
  | _ => some (euros 5000, euros 750000)

/-- FINDING: art. 194 does not list the article on the information given to shareholders. Unsuitable or incomplete
    information is fined under it only as far as it also breaks the regulation of the Consob or another article on the
    list; otherwise it leads to damages alone, with the burden of proof on the promoter. -/
theorem information_not_listed :
    fineRange .information = none ∧ fineRange .consobRegulation = some (euros 5000, euros 750000) ∧
    promoterLiable .established true false = some true := by decide

end ItalianLaw.Business.ShareholderProxies
