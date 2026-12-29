import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms
import ItalianLaw.Labour.Whistleblowing

/-!
# Reports of breaches inside banks and investment firms

Artt. 4-undecies and 4-duodecies of the *testo unico della finanza* (D.Lgs. 58/1998) and artt. 52-bis and 52-ter of the *testo unico
bancario* (D.Lgs. 385/1993): the procedure by which staff report breaches inside the firm, what it must guarantee, and reports to the
Bank of Italy and the Consob.

Two bodies of law side by side. The general decree on reports, D.Lgs. 24/2023, is in Labour/Whistleblowing.lean and
Labour/WhistleblowerProtection.lean. It gives way to acts that already regulate reports in a binding way
(`Labour.Whistleblowing.Report.excluded`); whether these four articles do so for a given report they do not say themselves. They have no
days for an acknowledgement or an answer, no term of storage and no rule on oral reports: for those only the decree has figures. Reports
under the law on money laundering are in SuspiciousTransactions.lean.

    COVERS DLGS:1998:58 4-undecies, 4-duodecies, 193-sexies
    COVERS DLGS:1993:385 52-bis, 52-ter
    LEFT OUT DLGS:1998:58 8-bis, 8-ter: repealed by D.Lgs. 3 August 2017, n. 129; their matter is now in artt. 4-undecies and 4-duodecies
    LEFT OUT DLGS:1998:58 4-undecies: implementing provisions of the Bank of Italy and the Consob (paragraph 4)
    LEFT OUT DLGS:1998:58 4-duodecies: understanding between the two authorities, and the Union directive on how the Consob receives reports
    LEFT OUT DLGS:1993:385 58-quinquies, 61: cited only for the references to artt. 52-bis and 52-ter
    LEFT OUT DLGS:1993:385 144: cited only for the fine for breach of art. 52-bis
    LEFT OUT DLGS:2003:196 2-undecies: cited only for reports; see Public/PersonalData.lean
    LEFT OUT DLGS:2023:24 23, 24: cited only for what became of the paragraphs of D.Lgs. 231/2001 to which art. 4-undecies refers
-/

namespace ItalianLaw.Business.InternalReports

open ItalianLaw.Core

/-- Which of the two acts binds the firm. A bank that provides investment services can be bound by both. -/
inductive Act where
  | finance  -- D.Lgs. 58/1998
  | banking  -- D.Lgs. 385/1993
  deriving DecidableEq, Repr

/-! ## Who must have a procedure -/

structure Firm where
  /-- Among those governed by parts II and III of D.Lgs. 58/1998. -/
  underPartsTwoOrThree : Bool
  /-- An enterprise authorised to carry on banking; not a branch of a bank of a third state, for which see below. -/
  bank : Bool
  /-- Parent of a banking group, financial holding companies that are parents included. -/
  bankingParent : Bool
  branchOfThirdStateBank : Bool
  deriving DecidableEq, Repr

/-- Whether the act orders the firm to have an internal procedure. No size is named.
    [DLGS:1998:58 art. 4-undecies] «I soggetti di cui alle parti II e III adottano procedure specifiche per la segnalazione al proprio
    interno, da parte del personale»
    [DLGS:1993:385 art. 52-bis] «Le banche e le relative capogruppo adottano procedure specifiche per la segnalazione al proprio interno da
    parte del personale»
    [DLGS:1993:385 art. 61] «Alla societa' di partecipazione finanziaria e alla societa' di partecipazione finanziaria mista capogruppo si
    applicano gli articoli 51, comma 1-bis, 52, 52-bis e 52-ter»
    [DLGS:1993:385 art. 58-quinquies] «Si applicano gli articoli 52-bis e 52-ter in materia di segnalazione di violazioni.» That paragraph is
    on the branches of banks of third states; by the note to the article its paragraphs 2 to 7 «si applicano a partire dall'11 gennaio
    2027». `none`: such a branch before that day; whether it was a bank bound by art. 52-bis itself the text does not say. -/
def mustHaveProcedure (day : Date) (f : Firm) : Act → Option Bool
  | .finance => some f.underPartsTwoOrThree
  | .banking =>
      if f.bank || f.bankingParent then some true
      else if !f.branchOfThirdStateBank then some false
      else if (⟨2027, 1, 11⟩ : Date) ≤ day then some true
      else none

/-- A branch of a bank of a third state: open on the last day before the change, bound from the next. -/
theorem third_state_branch :
    mustHaveProcedure ⟨2027, 1, 10⟩ ⟨false, false, false, true⟩ .banking = none ∧
    mustHaveProcedure ⟨2027, 1, 11⟩ ⟨false, false, false, true⟩ .banking = some true := by decide

/-- What a report is about. -/
inductive Subject where
  /-- Rules on the activity carried on by a firm under D.Lgs. 58/1998. -/
  | investmentBusiness
  /-- Another rule of D.Lgs. 58/1998, not on the activity of the firm. -/
  | otherFinanceRule
  /-- Prospectus regulation of the Union. -/
  | prospectus
  /-- Regulation (EU) 596/2014 on market abuse. -/
  | marketAbuse
  /-- Rules on banking business in titles II and III of D.Lgs. 385/1993, and directly applicable acts of the Union in the same matters. -/
  | bankingBusiness
  /-- Rules on banking business that stand elsewhere. -/
  | bankingOutsideTitles
  | other
  deriving DecidableEq, Repr

/-- Breaches that the internal procedure must take in.
    [DLGS:1998:58 art. 4-undecies] «di atti o fatti che possano costituire violazioni delle norme disciplinanti l'attivita' svolta, nonche'
    del regolamento prospetto come definito all'articolo 93-bis, comma 1, lettera a), e del regolamento (UE) n. 596/2014»
    [DLGS:1993:385 art. 52-bis] «atti o fatti che possano costituire una violazione delle norme disciplinanti l'attivita' bancaria» -/
def mustTakeIn : Act → Subject → Bool
  | .finance, .investmentBusiness | .finance, .prospectus | .finance, .marketAbuse => true
  | .banking, .bankingBusiness | .banking, .bankingOutsideTitles => true
  | _, _ => false

/-- A procedure takes in all it must. The two articles speak of facts that may be a breach, so a procedure that asks for proof before it
    receives a report leaves out what they want: enter `false` for that subject. `none`: something is left out that an act wants, and it is
    open whether that act binds the firm (`mustHaveProcedure`). -/
def scopeComplies (day : Date) (f : Firm) (takesIn : Subject → Bool) : Option Bool :=
  let short (a : Act) : Bool :=
    [Subject.investmentBusiness, .otherFinanceRule, .prospectus, .marketAbuse, .bankingBusiness, .bankingOutsideTitles].any fun s =>
      mustTakeIn a s && !takesIn s
  let gap (duty : Option Bool) : Bool := [Act.finance, Act.banking].any fun a => short a && mustHaveProcedure day f a == duty
  if gap (some true) then some false else if gap none then none else some true

/-- A bank that is also under D.Lgs. 58/1998 needs a procedure for the breaches of both acts. -/
theorem bank_with_investment_services (day : Date) (f : Firm) (hf : f.underPartsTwoOrThree = true) (hb : f.bank = true)
    (t : Subject → Bool) :
    scopeComplies day f t = some true ↔
      t .investmentBusiness = true ∧ t .prospectus = true ∧ t .marketAbuse = true ∧ t .bankingBusiness = true ∧
        t .bankingOutsideTitles = true := by
  cases h1 : t .investmentBusiness <;> cases h2 : t .prospectus <;> cases h3 : t .marketAbuse <;> cases h4 : t .bankingBusiness <;>
    cases h5 : t .bankingOutsideTitles <;> simp [scopeComplies, mustHaveProcedure, mustTakeIn, hf, hb, h1, h2, h3, h4, h5]

/-! ## What the procedure must guarantee -/

structure Procedure where
  /-- For the breaches of the act: `scopeComplies`. -/
  inPlace : Bool
  /-- Personal data of the reporter are kept confidential. -/
  reporterConfidential : Bool
  /-- Personal data of the person said to be responsible are kept confidential too. -/
  accusedConfidential : Bool
  /-- Adequate protection from retaliation, discrimination or other unfair conduct that follows the report. -/
  protection : Finding
  /-- A channel for reports, not the ordinary line of command or mailbox. -/
  specificChannel : Bool
  independentChannel : Bool
  autonomousChannel : Bool
  deriving DecidableEq, Repr

/-- Whether the procedure is as the article wants it; both acts have the same three letters.
    [DLGS:1998:58 art. 4-undecies] «la riservatezza dei dati personali del segnalante e del presunto responsabile della violazione», «la
    tutela adeguata del soggetto segnalante contro condotte ritorsive, discriminatorie o comunque sleali conseguenti la segnalazione»,
    «un canale specifico, indipendente e autonomo per la segnalazione»
    [DLGS:1993:385 art. 52-bis] «garantire la riservatezza dei dati personali del segnalante e del presunto responsabile della violazione»,
    «tutelare adeguatamente il soggetto segnalante contro condotte ritorsive, discriminatorie o comunque sleali conseguenti la
    segnalazione», «assicurare per la segnalazione un canale specifico, indipendente e autonomo»
    `none`: whether the protection is adequate has not been assessed. -/
def Procedure.complies (p : Procedure) : Option Bool :=
  if p.inPlace && p.reporterConfidential && p.accusedConfidential && p.specificChannel && p.independentChannel && p.autonomousChannel
  then p.protection.decide true false
  else some false

/-- A procedure under which reports go through the superior of the reporter, with no channel of their own, is a breach whatever else it
    contains; so is one that hides the reporter and names the accused to all. -/
theorem no_channel_or_accused_exposed (p : Procedure) (h : p.specificChannel = false ∨ p.accusedConfidential = false) :
    p.complies = some false := by
  rcases h with h | h <;> simp [Procedure.complies, h]

/-! ## Identity of the reporter -/

/-- To whom or in what setting the identity is to be told. -/
inductive Setting where
  /-- Within the procedure of the firm, at any stage, or towards the person reported. -/
  | firm
  /-- Investigations or proceedings of the judicial authority on the facts reported. -/
  | judicial
  deriving DecidableEq, Repr

/-- Whether the identity of the reporter may be revealed. `indispensable`: knowing it is indispensable for the defence of the person
    reported.
    [DLGS:1998:58 art. 4-undecies] «non puo' essere rivelata per tutte le fasi della procedura, salvo suo consenso o quando la conoscenza sia
    indispensabile per la difesa del segnalato»
    [DLGS:1993:385 art. 52-bis] «puo' essere rivelata solo con il suo consenso o quando la conoscenza sia indispensabile per la difesa del
    segnalato»
    For the judicial authority both leave its own rules as they are, which are not modelled: `none`.
    [DLGS:1998:58 art. 4-undecies] «ferme restando le regole che disciplinano le indagini o i procedimenti avviati dall'autorita' giudiziaria
    in relazione ai fatti oggetto della segnalazione»
    [DLGS:1993:385 art. 52-bis] «ferme restando le regole che disciplinano le indagini o i procedimenti avviati dall'autorita' giudiziaria»
    The Bank of Italy keeps to the same rule with a report made to it: [DLGS:1993:385 art. 52-ter] «Si applica l'articolo 52-bis, commi 3 e 4.»
    Neither article speaks apart of the staff who handle the report and so learn the name: the decree does (`mayRevealReporter`). -/
def mayRevealIdentity (s : Setting) (consent : Bool) (indispensable : Finding) : Option Bool :=
  match s with
  | .judicial => none
  | .firm => if consent then some true else indispensable.decide true false

/-- FINDING: the two bodies of law part where the accused cannot defend himself without the name and the reporter does not consent. Under
    these articles the name may be told; in the disciplinary case under D.Lgs. 24/2023 it may not, and the report cannot be used. -/
theorem defence_without_consent :
    mayRevealIdentity .firm false .established = some true ∧
    Labour.Whistleblowing.mayRevealInDisciplinary .theReport false = some false ∧
    Labour.Whistleblowing.reportUsable .theReport true false = some false := by decide

/-- The mere wish of the accused or of the management to know is no ground. -/
theorem no_need_no_name : mayRevealIdentity .firm false .denied = some false := rfl

/-- Whether a request of the accused under the rights of artt. 15 to 22 of Regulation (EU) 2016/679 can be refused because of the reporter.
    `realPrejudice`: an actual and concrete harm to the confidentiality of his identity could follow.
    [DLGS:2003:196 art. 2-undecies] «non possono essere esercitati con richiesta al titolare del trattamento ovvero con reclamo ai sensi
    dell'articolo 77 del Regolamento qualora dall'esercizio di tali diritti possa derivare un pregiudizio effettivo e concreto», «ovvero che
    segnala violazioni ai sensi degli articoli 52-bis e 52-ter del decreto legislativo 1° settembre 1993, n. 385, o degli articoli
    4-undecies e 4-duodecies del decreto legislativo 24 febbraio 1998, n. 58» How and with what notice the right is refused or delayed:
    paragraph 3, in `Public.PersonalData.Refusal`. The four articles still name for this art. 7(2) of the same code, which has been repealed. -/
def accessRightBlocked (realPrejudice : Finding) : Option Bool := realPrejudice.decide true false

/-! ## The report and the employment -/

/-- Whether making the report, as such, is a breach of the duties of the employment. `withinProcedure`: made by the procedure of the
    firm or, for D.Lgs. 58/1998, to the authority. `calumnyOrDefamation`: there is liability for calumny or defamation, or for the same
    under art. 2043 of the Civil Code.
    [DLGS:1998:58 art. 4-undecies] «Fuori dei casi di responsabilita' a titolo di calunnia o diffamazione, ovvero per lo stesso titolo ai
    sensi dell'articolo 2043 del Codice civile, la presentazione di una segnalazione nell'ambito della procedura di cui al comma 1 non
    costituisce violazione degli obblighi derivanti dal rapporto di lavoro.»
    [DLGS:1998:58 art. 4-duodecies] «Alle segnalazioni di violazioni effettuate con le procedure di cui al presente articolo si applica
    l'articolo 4-undecies, comma 3.»
    [DLGS:1993:385 art. 52-bis] «La presentazione di una segnalazione non costituisce di per se' violazione degli obblighi derivanti dal
    rapporto di lavoro.»
    [DLGS:1993:385 art. 52-ter] «Si applica l'articolo 52-bis, commi 3 e 4.»
    `none`: these articles do not say. They do not say that a calumnious report is a breach, only that they do not protect it. -/
def reportBreachesEmployment (a : Act) (withinProcedure calumnyOrDefamation : Bool) : Option Bool :=
  match a with
  | .banking => some false
  | .finance => if withinProcedure && !calumnyOrDefamation then some false else none

/-- A clause or a disciplinary code that punishes the mere making of a report through the procedure goes against both acts. -/
theorem no_punishment_for_reporting (a : Act) : reportBreachesEmployment a true false = some false := by cases a <;> rfl

/-- Whether the paragraphs of D.Lgs. 231/2001 to which art. 4-undecies(3) refers still have a content for a report of this day.
    [DLGS:1998:58 art. 4-undecies] «Si applicano le disposizioni contenute nell'articolo 6, commi 2-ter e 2-quater, del decreto legislativo 8
    giugno 2001, n. 231.»
    [DLGS:2023:24 art. 23] «l'articolo 6, commi 2-ter e 2-quater, del decreto legislativo 8 giugno 2001, n. 231»
    [DLGS:2023:24 art. 24] «Le disposizioni di cui al presente decreto hanno effetto a decorrere dal 15 luglio 2023.», «a quelle effettuate fino al 14 luglio
    2023, continuano ad applicarsi le disposizioni di cui all'articolo 54-bis del decreto legislativo n. 165 del 2001, all'articolo 6,
    commi 2-bis, 2-ter e 2-quater, del decreto legislativo n. 231 del 2001» What they said is not in the text at hand. -/
def referredParagraphsAlive (report : Date) : Bool := decide (report ≤ ⟨2023, 7, 14⟩)

/-- FINDING: art. 4-undecies(3) still orders the application of two paragraphs that have been repealed. For reports from 15 July 2023 the
    sentence points to nothing, and the article does not name what took their place. -/
theorem dead_reference : referredParagraphsAlive ⟨2023, 7, 14⟩ = true ∧ referredParagraphsAlive ⟨2023, 7, 15⟩ = false := by decide

/-! ## Reports to the authorities -/

inductive Reporter where
  /-- Staff of a firm bound by the act. -/
  | staff
  | anyoneElse
  deriving DecidableEq, Repr

/-- Whether the act orders the authority to receive the report. `banking`: the Bank of Italy, on titles II and III and the acts of the Union
    in the same matters, so on less than the internal procedure (`mustTakeIn`); `finance`: the Bank of Italy or the Consob, each in its own field,
    on any rule of the act, so on more than the internal procedure; from anyone only for the prospectus and market abuse, to the Consob.
    `false`: the act does not order it; that the report may not be sent is not said.
    [DLGS:1998:58 art. 4-duodecies] «ricevono, ciascuna per le materie di propria competenza, da parte del personale dei soggetti indicati
    dall'articolo 4-undecies, segnalazioni che si riferiscono a violazioni delle norme del presente decreto, nonche' di atti dell'Unione
    europea direttamente applicabili nelle stesse materie», «si applica alle segnalazioni alla Consob, da chiunque effettuate di violazioni
    del regolamento prospetto come definito all'articolo 93-bis, comma 1, lettera a), o, di violazioni del regolamento (UE) n. 596/2014»
    [DLGS:1993:385 art. 52-ter] «La Banca d'Italia riceve, da parte del personale delle banche e delle relative capogruppo, segnalazioni che si
    riferiscono a violazioni riguardanti norme del titolo II e III, nonche' atti dell'Unione europea direttamente applicabili nelle stesse
    materie.»
    `internalFirst`: the reporter has used the procedure of the firm before. The articles do not ask for it. The authorities may set
    conditions and limits for the receipt, not modelled: [DLGS:1998:58 art. 4-duodecies] «possono stabilire condizioni, limiti e procedure per
    la ricezione delle segnalazioni» -/
def authorityReceives (a : Act) (r : Reporter) (s : Subject) (_internalFirst : Bool) : Bool :=
  match a, r with
  | .finance, .staff => s == .investmentBusiness || s == .otherFinanceRule || s == .prospectus || s == .marketAbuse
  | .finance, .anyoneElse => s == .prospectus || s == .marketAbuse
  | .banking, .staff => s == .bankingBusiness
  | .banking, .anyoneElse => false

/-- An internal rule under which staff may write to the authority only after an internal report asks for a step that these articles do not
    know. -/
theorem internal_report_is_no_condition (a : Act) (r : Reporter) (s : Subject) :
    authorityReceives a r s false = authorityReceives a r s true := rfl

/-- What staff may tell the authority and what the firm must take in are not the same list, in either act. -/
theorem inside_and_outside_differ (i : Bool) :
    (authorityReceives .finance .staff .otherFinanceRule i = true ∧ mustTakeIn .finance .otherFinanceRule = false) ∧
    (authorityReceives .banking .staff .bankingOutsideTitles i = false ∧ mustTakeIn .banking .bankingOutsideTitles = true) := by
  cases i <;> decide

/-- Clients and outsiders have the way to the Consob for two regulations of the Union only. -/
theorem outsiders_only_for_two_regulations (a : Act) (s : Subject) (i : Bool) :
    authorityReceives a .anyoneElse s i = true ↔ a = .finance ∧ (s = .prospectus ∨ s = .marketAbuse) := by
  cases a <;> cases s <;> cases i <;> decide

/-- What a person who asks for the administrative documents on a report gets. -/
inductive Access where
  | none
  /-- The document, shown in a way that keeps the reporter hidden. -/
  | withReporterHidden
  deriving DecidableEq, Repr

/-- Access under L. 241/1990 to the files of the authority.
    [DLGS:1998:58 art. 4-duodecies] «sono sottratti all'accesso previsto dagli articoli 22 e seguenti della legge 7 agosto 1990, n. 241»
    [DLGS:1993:385 art. 52-ter] «l'ostensione del documento e' effettuata con modalita' che salvaguardino comunque la riservatezza del
    segnalante» -/
def accessToReport : Act → Access
  | .finance => .none
  | .banking => .withReporterHidden

/-- FINDING: the same report on the same bank can be seen or not according to the act under which the authority received it. -/
theorem access_differs : accessToReport .finance ≠ accessToReport .banking := by decide

inductive AuthorityUse where
  | supervision
  /-- The aims of art. 5 of D.Lgs. 385/1993. -/
  | aimsOfBankingSupervision
  | other
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 4-duodecies] «si avvalgono delle informazioni contenute nelle segnalazioni, ove rilevanti, esclusivamente nell'esercizio
    delle funzioni di vigilanza»
    [DLGS:1993:385 art. 52-ter] «esclusivamente nell'esercizio delle funzioni di vigilanza e per il perseguimento delle finalita' previste
    dall'articolo 5» -/
def mayUse : Act → AuthorityUse → Bool
  | _, .supervision => true
  | .banking, .aimsOfBankingSupervision => true
  | _, _ => false

/-- Whether the Bank of Italy passes a report on to the European Central Bank.
    [DLGS:1993:385 art. 52-ter] «La Banca d'Italia inoltra alla BCE le segnalazioni ricevute, quando esse riguardano soggetti significativi o
    violazioni di regolamenti o decisioni della BCE.» -/
def forwardedToCentralBank (significantBank ecbRuleBroken : Bool) : Bool := significantBank || ecbRuleBroken

/-! ## Fines -/

/-- Least and greatest fine of the firm for a breach of the article on internal reports. `turnover`: when it can be determined.
    [DLGS:1998:58 art. 193-sexies] «In caso di inosservanza delle disposizioni previste dall'articolo 4-undecies e dalle relative
    disposizioni attuative, si applica la sanzione amministrativa pecuniaria da euro trentamila fino a euro cinque milioni, ovvero fino al
    dieci per cento del fatturato, quando tale importo e' superiore a euro cinque milioni e il fatturato e' determinabile»
    [DLGS:1993:385 art. 144] «Nei confronti delle banche», «si applica la sanzione amministrativa pecuniaria da euro 30.000 fino al 10 per
    cento del fatturato», «52-bis»
    `none`: the turnover of a bank is not known, and the greatest amount is a part of it only.
    Not modelled: for a bank the greatest amount can rise, [DLGS:1993:385 art. 144] «Se il vantaggio ottenuto dall'autore della violazione come
    conseguenza della violazione stessa e' superiore ai massimali indicati nel presente articolo, le sanzioni amministrative pecuniarie di cui al
    presente articolo sono elevate fino al doppio dell'ammontare del vantaggio ottenuto, purche' tale ammontare sia determinabile.» For a turnover
    below 300 000 euros a tenth of it is less than the least fine: the article does not say which of the two then gives way. -/
def firmFine (a : Act) (turnover : Option NatCents) : Option (NatCents × NatCents) :=
  match a, turnover with
  | .finance, t => some (euros 30000, max (euros 5000000) (t.getD 0 / 10))
  | .banking, some t => some (euros 30000, t / 10)
  | .banking, none => none

/-- Least and greatest fine of officers and staff, for a breach of art. 4-undecies, in the cases of art. 190-bis(1)(a).
    [DLGS:1998:58 art. 193-sexies] «si applica anche la sanzione amministrativa pecuniaria da euro cinquemila fino a euro cinque milioni nei
    confronti degli esponenti aziendali e del personale della societa' o dell'ente nei casi previsti dall'articolo 190-bis, comma 1,
    lettera a)» `none`: outside those cases this article sets no fine for them. It is added to the fine of the firm: «fermo restando quanto previsto per le societa' e gli enti nei confronti dei quali sono
    accertate le violazioni» -/
def staffFine (caseOfArticle190bis : Bool) : Option (NatCents × NatCents) :=
  if caseOfArticle190bis then some (euros 5000, euros 5000000) else none

/-- Below a turnover of fifty million the greatest fine for a bank under the banking act is the lower one; from there on they are equal. An
    advantage above the greatest amount is left aside. -/
theorem bank_fine_at_most (t : NatCents) :
    ∃ b f, firmFine .banking (some t) = some b ∧ firmFine .finance (some t) = some f ∧ b.2 ≤ f.2 ∧
      (euros 50000000 ≤ t → b.2 = f.2) := by
  refine ⟨_, _, rfl, rfl, Nat.le_max_right _ _, fun h => ?_⟩
  simp only [euros, NatCents, Option.getD_some] at *
  omega

end ItalianLaw.Business.InternalReports
