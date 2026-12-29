import ItalianLaw.Core.Money
import ItalianLaw.Core.Time

/-!
# Personal data, civic access and self-certification

*Codice in materia di protezione dei dati personali* (D.Lgs. 196/2003), the decree on transparency
(D.Lgs. 33/2013) and the *testo unico* on administrative documents (D.P.R. 445/2000). Regulation (EU)
2016/679 is outside the sources: the amounts of its fines are not given here. Whether publication would cause
a concrete prejudice is an input.

    LEFT OUT DLGS:2003:196 132: orders to keep and protect data (90 days, at most six months), data on subscribers, conditions of the ordinary acquisition
    LEFT OUT DLGS:2003:196 166: procedure of the authority, publication of the order, and processing by the courts, to which the fines do not apply
    LEFT OUT DLGS:2011:150 10: competent court, action after the silence of the authority, hearing and judgment
    LEFT OUT DLGS:2013:33 5: costs of reproduction, and review at the request of the opponent
    LEFT OUT DLGS:2013:33 5-bis: access to the parts of a document that no limit concerns
    LEFT OUT L:1990:241 25: costs of copies, and the opinions between the commission for access and the authority for personal data
    LEFT OUT DPR:2000:445 47: declarations on facts of others, and on lost documents
-/

namespace ItalianLaw.Public.DataAndTransparency

open ItalianLaw.Core

/-! ## Consent of minors -/

/-- Who gives consent to online services offered directly to a minor.
    [DLGS:2003:196 art. 2-quinquies] «il minore che ha compiuto i quattordici anni puo' esprimere il consenso
    al trattamento dei propri dati personali in relazione all'offerta diretta di servizi della societa'
    dell'informazione. Con riguardo a tali servizi, il trattamento dei dati personali del minore di eta'
    inferiore a quattordici anni, fondato sull'articolo 6, paragrafo 1, lettera a), del Regolamento, e' lecito
    a condizione che sia prestato da chi esercita la responsabilita' genitoriale.»

    FINDING: the second sentence has lost its subject. Literally it is the processing that must be given by
    the parents, while it can only be the consent; the word is supplied here. -/
inductive ConsentBy where | person | parents
  deriving DecidableEq, Repr

def consentBy (birth today : Date) : ConsentBy :=
  if 14 ≤ completedAgeYears birth today then .person else .parents

theorem consent_at_fourteen :
    consentBy ⟨2013, 6, 15⟩ ⟨2027, 6, 14⟩ = .parents ∧ consentBy ⟨2013, 6, 15⟩ ⟨2027, 6, 15⟩ = .person := by
  decide

/-! ## Fines of the Garante -/

/-- Breaches of the rules on the consent of minors. -/
inductive MinorBreach where
  /-- Processing without the consent of art. 2-quinquies, paragraph 1. -/
  | consent
  /-- Information that is not clear and simple, paragraph 2. -/
  | information
  deriving DecidableEq, Repr

/-- Paragraph of art. 83 of the Regulation that sets the fine.
    [DLGS:2003:196 art. 166] «Sono soggette alla sanzione amministrativa di cui all'articolo 83, paragrafo 4,
    del Regolamento le violazioni delle disposizioni di cui agli articoli 2-quinquies, comma 2», and «alla
    sanzione amministrativa di cui all'articolo 83, paragrafo 5, del Regolamento le violazioni delle
    disposizioni di cui agli articoli 2-ter, 2-quinquies, comma 1» -/
def fineParagraph : MinorBreach → Nat
  | .information => 4
  | .consent => 5

/-- Settlement. [DLGS:2003:196 art. 166] «adeguandosi alle prescrizioni del Garante, ove impartite, e mediante il
    pagamento di un importo pari alla meta' della sanzione irrogata», within the time for the action:
    [DLGS:2011:150 art. 10] «entro trenta giorni dalla data di comunicazione del provvedimento ovvero entro
    sessanta giorni se il ricorrente risiede all'estero». `complied`: the orders were followed, or none was
    given. The half of an odd number of cents is rounded up. -/
def settlement (fine : Nat) (day : Nat) (abroad complied : Bool) : Option Nat :=
  if complied ∧ day ≤ (if abroad then 60 else 30) then some (divRound fine 2 .halfUp) else none

/-- Time for the decision on a complaint, in months.
    [DLGS:2003:196 art. 143] «entro nove mesi dalla data di presentazione», «In presenza di motivate esigenze
    istruttorie, che il Garante comunica all'interessato, il reclamo e' deciso entro dodici mesi». Not modelled:
    the time stands still during the cooperation of art. 60 of the Regulation. -/
def complaintMonths (complex : Bool) : Nat := if complex then 12 else 9

/-! ## Traffic data -/

inductive Traffic where | telephone | telematic | missedCall
  deriving DecidableEq, Repr

/-- Last day of storage.
    [DLGS:2003:196 art. 132] «per ventiquattro mesi dalla data della comunicazione», «per dodici mesi dalla
    data della comunicazione», «sono conservati per trenta giorni». For the crimes of artt. 51(3-quater) and
    407(2)(a) c.p.p. (`gravest`) [L:2017:167 art. 24] «e' stabilito in settantadue mesi, in deroga a quanto previsto dall'articolo 132,
    commi 1 e 1-bis». -/
def storedUntil (gravest : Bool) (t : Traffic) (communication : Date) : Date :=
  if gravest then communication.addMonths 72
  else match t with
    | .telephone => communication.addMonths 24
    | .telematic => communication.addMonths 12
    | .missedCall => communication.addDays 30

/-- FINDING: the length of storage depends on the crime that the data will serve to prove, and neither article
    says how the provider is to know it. Reading adopted: whoever has to keep data for one of the two purposes
    has to keep them, thus all of them for 72 months, and the 24 months, 12 months and 30 days of the code only
    limit the use; [DLGS:2003:196 art. 132] «la periodica distruzione dei dati, decorsi i termini» then has
    nothing to destroy before. -/
def mustKeep (t : Traffic) (communication today : Date) : Bool :=
  decide (today ≤ storedUntil false t communication) || decide (today ≤ storedUntil true t communication)

theorem code_limits_delete_nothing :
    let c : Date := ⟨2027, 1, 10⟩
    ∀ t : Traffic, mustKeep t c ⟨2033, 1, 10⟩ = true ∧ mustKeep t c ⟨2033, 1, 11⟩ = false := by
  intro c t; cases t <;> decide

/-- Urgent acquisition by the prosecutor, in hours. [DLGS:2003:196 art. 132] «immediatamente, e comunque non
    oltre quarantotto ore, al giudice competente», «Il giudice, nelle quarantotto ore successive, decide
    sulla convalida», «I dati acquisiti in violazione delle disposizioni dei commi 3 e 3-bis non possono essere
    utilizzati». Reading adopted: a late decision of the judge is such a violation too. -/
def urgentAcquisitionUsable (toJudge decision : Nat) (confirmed : Bool) : Bool :=
  decide (toJudge ≤ 48) && decide (decision ≤ 48) && confirmed

theorem urgent_within_four_days (a b : Nat) (c : Bool) (h : urgentAcquisitionUsable a b c = true) :
    a + b ≤ 96 := by simp [urgentAcquisitionUsable] at h; omega

/-! ## Civic access -/

inductive Prejudice where | none | publicInterest | personalData | otherPrivate
  deriving DecidableEq, Repr

/-- What is asked for.
    [DLGS:2013:33 art. 5] «chiunque ha diritto di accedere ai dati e ai documenti detenuti dalle pubbliche
    amministrazioni, ulteriori rispetto a quelli oggetto di pubblicazione», «L'istanza di accesso civico
    identifica i dati, le informazioni o i documenti richiesti e non richiede motivazione»;
    [DLGS:2013:33 art. 5-bis] «Il diritto di cui all'articolo 5, comma 2, e' escluso nei casi di segreto di
    Stato e negli altri casi di divieti di accesso o divulgazione previsti dalla legge» -/
structure Request where
  /-- The law orders the publication, and it was omitted. -/
  publicationDue : Bool
  secret : Bool
  prejudice : Prejudice
  /-- Postponement would protect the interest as well. -/
  postponementEnough : Bool

inductive Answer where | granted | postponed | refused
  deriving DecidableEq, Repr

/-- [DLGS:2013:33 art. 5-bis] «L'accesso civico non puo' essere negato ove, per la tutela degli interessi di
    cui ai commi 1 e 2, sia sufficiente fare ricorso al potere di differimento.» -/
def answer (r : Request) : Answer :=
  if r.publicationDue then .granted
  else if r.secret then .refused
  else if r.prejudice = .none then .granted
  else if r.postponementEnough then .postponed else .refused

/-- What the law orders to publish is never weighed again. -/
theorem due_publication_granted (r : Request) (h : r.publicationDue = true) : answer r = .granted := by
  simp [answer, h]

/-- A refusal always has one of the grounds of art. 5-bis. -/
theorem refusal_needs_ground (r : Request) (h : answer r = .refused) :
    r.secret = true ∨ r.prejudice ≠ .none := by
  obtain ⟨a, b, c, d⟩ := r
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [answer]

/-- Longest time for the answer, in days.
    [DLGS:2013:33 art. 5] «nel termine di trenta giorni dalla presentazione dell'istanza», «Entro dieci giorni
    dalla ricezione della comunicazione, i controinteressati possono presentare una motivata opposizione»,
    «il termine di cui al comma 6 e' sospeso fino all'eventuale opposizione dei controinteressati».

    The suspension begins with the communication («A decorrere dalla comunicazione ai controinteressati»), the ten
    days with its receipt, `delivery` days later. `opposedAfter` is the day of the opposition, counted from the
    receipt; without opposition the ten days run out. `thirdParty`: persons with a private interest were
    informed, which is not done for data whose publication is due. -/
def answerDays (thirdParty : Bool) (delivery : Nat) (opposedAfter : Option Nat) : Nat :=
  30 + (if thirdParty then delivery + min 10 (opposedAfter.getD 10) else 0)

/-- A quick opposition speeds up the answer; no third party can delay it by more than ten days beyond the
    delivery. -/
theorem third_party_delay (t : Bool) (n : Nat) (o : Option Nat) :
    30 ≤ answerDays t n o ∧ answerDays t n o ≤ 40 + n := by unfold answerDays; split <;> omega

/-- Access granted against an opposition: [DLGS:2013:33 art. 5] «non prima di quindici giorni dalla ricezione
    della stessa comunicazione da parte del controinteressato», «salvi i casi di comprovata indifferibilita'»
    (`urgent`) -/
def handedOverFrom (grantReceived : Date) (opposed urgent : Bool) : Date :=
  if opposed ∧ ¬ urgent then grantReceived.addDays 15 else grantReceived

/-- FINDING: the fifteen days end before the time for an action. The action of [DLGS:2010:104 art. 116] «entro
    trenta giorni dalla conoscenza della determinazione impugnata» may still be brought by the opponent when
    the applicant has had the documents for two weeks. -/
theorem handover_before_action_ends :
    handedOverFrom ⟨2027, 3, 1⟩ true false < (⟨2027, 3, 1⟩ : Date).addDays 30 := by decide

/-- Review inside the administration and by the ombudsman, in days.
    [DLGS:2013:33 art. 5] «entro il termine di venti giorni», «per un periodo non superiore ai predetti dieci
    giorni», «Il difensore civico si pronuncia entro trenta giorni dalla presentazione del ricorso.» These are
    the longest times; the *Garante* is heard only if personal data are the ground. -/
inductive ReviewBy where | transparencyOfficer | ombudsman
  deriving DecidableEq, Repr

def reviewDays (r : ReviewBy) (garanteHeard : Bool) : Nat :=
  (match r with | .transparencyOfficer => 20 | .ombudsman => 30) + (if garanteHeard then 10 else 0)

/-- What silence means on each step. -/
inductive Silence where
  | refusal | consent
  /-- The law attaches no decision to it. -/
  | noEffect
  deriving DecidableEq, Repr

inductive Step where | administration | officer | ombudsman | administrationAfterOmbudsman
  deriving DecidableEq, Repr

/-- Access to documents of a procedure: [L:1990:241 art. 25] «Decorsi inutilmente trenta giorni dalla
    richiesta, questa si intende respinta.», «Scaduto infruttuosamente tale termine, il ricorso si intende
    respinto.», «Se questa non emana il provvedimento confermativo motivato entro trenta giorni dal
    ricevimento della comunicazione del difensore civico o della Commissione, l'accesso e' consentito.» -/
def documentSilence : Step → Option Silence
  | .administration => some .refusal
  | .officer => none
  | .ombudsman => some .refusal
  | .administrationAfterOmbudsman => some .consent

/-- Civic access: [DLGS:2013:33 art. 5] «Se questa non conferma il diniego o il differimento entro trenta
    giorni dal ricevimento della comunicazione del difensore civico, l'accesso e' consentito.» -/
def civicSilence : Step → Option Silence
  | .administrationAfterOmbudsman => some .consent
  | _ => some .noEffect

/-- FINDING: civic access has remedies like those of the older access, but not its rules on silence. Art. 5 gives
    no meaning to the silence of the administration, of the officer or of the ombudsman; after that of the
    administration it opens the review ([DLGS:2013:33 art. 5] «o di mancata risposta entro il termine»), for
    which it sets no limit. The thirty days of the action run [DLGS:2010:104 art. 116] «dalla formazione del
    silenzio», and art. 5 does not say when, or whether, a silence of the officer or the ombudsman is formed. -/
theorem civic_silence_is_empty (s : Step) :
    civicSilence s = some .consent ↔ documentSilence s = some .consent := by cases s <;> decide

theorem refusal_only_for_documents (s : Step) :
    civicSilence s ≠ some .refusal := by cases s <;> decide

/-! ## Self-certification -/

inductive Counterpart where | administration | privatePerson
  deriving DecidableEq, Repr

/-- What the law says of the fact to be proved. -/
inductive Fact where
  /-- One of the list of art. 46. -/
  | listed
  | other
  /-- A certificate that nothing replaces, or that is exempt from the ban. [DPR:2000:445 art. 49] «I certificati
      medici, sanitari, veterinari, di origine, di conformita' CE, di marchi o brevetti non possono essere
      sostituiti da altro documento, salvo diverse disposizioni della normativa di settore.»; those for the
      keeper of the land registers: [DPR:2000:445 art. 40] «non si applicano ai certificati e alle attestazioni
      da produrre al conservatore dei registri immobiliari per l'esecuzione di formalita' ipotecarie»; other
      exceptions: [DPR:2000:445 art. 47] «Fatte salve le eccezioni espressamente previste per legge». -/
  | certificateOnly
  deriving DecidableEq, Repr

inductive Proof where
  /-- Declaration in place of a certificate, art. 46. -/
  | certificationDeclaration
  /-- Declaration in place of an affidavit, art. 47. -/
  | affidavitDeclaration
  | certificate
  deriving DecidableEq, Repr

/-- Means of proof that the law provides.
    [DPR:2000:445 art. 40] «sono valide e utilizzabili solo nei rapporti tra privati. Nei rapporti con gli
    organi della pubblica amministrazione e i gestori di pubblici servizi i certificati e gli atti di
    notorieta' sono sempre sostituiti dalle dichiarazioni di cui agli articoli 46 e 47.»;
    [DPR:2000:445 art. 47] «tutti gli stati, le qualita' personali e i fatti non espressamente indicati
    nell'articolo 46 sono comprovati dall'interessato mediante la dichiarazione sostitutiva di atto di
    notorieta'»

    Between private persons certificates are valid, but the *testo unico* also governs [DPR:2000:445 art. 2] «la
    produzione di atti e documenti agli organi della pubblica amministrazione» and «ai privati»; whether a private
    person has to be content with a declaration, these articles do not say. -/
def proof (c : Counterpart) (f : Fact) : List Proof :=
  match f, c with
  | .certificateOnly, _ => [.certificate]
  | .listed, .privatePerson => [.certificate, .certificationDeclaration]
  | .other, .privatePerson => [.certificate, .affidavitDeclaration]
  | .listed, .administration => [.certificationDeclaration]
  | .other, .administration => [.affidavitDeclaration]

/-- Outside the exceptions an office never needs a certificate; asking for one or accepting it is a breach of
    duty ([DPR:2000:445 art. 74] «la richiesta e l'accettazione di certificati o di atti di notorieta'»). -/
theorem office_never_needs_certificate (f : Fact) :
    .certificate ∈ proof .administration f ↔ f = .certificateOnly := by
  cases f <;> decide

/-- [DPR:2000:445 art. 41] «non soggetti a modificazioni hanno validita' illimitata. Le restanti certificazioni
    hanno validita' di sei mesi dalla data di rilascio se disposizioni di legge o regolamentari non prevedono una
    validita' superiore» (`special`, in months), and [DPR:2000:445 art. 48] «Le dichiarazioni sostitutive hanno la
    stessa validita' temporale degli atti che sostituiscono.» -/
def validOn (unchangeable : Bool) (issued today : Date) (special : Nat := 6) : Bool :=
  unchangeable || decide (today ≤ issued.addMonths (max 6 special))

theorem birth_never_expires (i t : Date) : validOn true i t = true := rfl

theorem residence_expires : validOn false ⟨2027, 1, 15⟩ ⟨2027, 7, 15⟩ = true ∧
    validOn false ⟨2027, 1, 15⟩ ⟨2027, 7, 16⟩ = false := by decide

/-- Consequences of a false declaration.
    [DPR:2000:445 art. 75] «Fermo restando quanto previsto dall'articolo 76» (`raisedPenalty`), «il dichiarante decade dai benefici eventualmente conseguenti al provvedimento
    emanato sulla base della dichiarazione non veritiera», «il divieto di accesso a contributi, finanziamenti
    e agevolazioni per un periodo di 2 anni decorrenti da quando l'amministrazione ha adottato l'atto di
    decadenza». The ban does not touch «gli interventi, anche economici, in favore dei minori e per le situazioni
    familiari e sociali di particolare disagio». -/
structure Consequence where
  benefitLost : Bool
  bannedUntil : Option Date
  deriving DecidableEq, Repr

/-- FINDING: the two paragraphs of art. 75 use different words. The benefit is lost when the declaration
    is [DPR:2000:445 art. 75] «non veritiera», the ban follows «La dichiarazione mendace». Reading adopted: the
    first is objective, the second needs knowledge of the falsehood; an honest mistake costs the benefit but not
    the two years. The other reading takes the two words for one, so that the ban follows every untruth
    (`knowingly := true`); the article does not define them. -/
def consequence (untrue knowingly : Bool) (forfeited : Date) : Consequence :=
  { benefitLost := untrue
    bannedUntil := if untrue && knowingly then some (forfeited.addYears 2) else none }

theorem honest_mistake (d : Date) : consequence true false d = ⟨true, none⟩ := rfl

/-- The ban runs from the act of forfeiture and not from the declaration: a slow control makes it end
    later, and artt. 71 and 75 set no limit to the delay. -/
theorem late_control_later_end :
    (consequence true true ⟨2027, 5, 1⟩).bannedUntil = some ⟨2029, 5, 1⟩ ∧
    (consequence true true ⟨2032, 5, 1⟩).bannedUntil = some ⟨2034, 5, 1⟩ := by decide

/-- Penalty of the criminal code, in months, raised for false declarations; parts of a month are dropped.
    [DPR:2000:445 art. 76] «La sanzione ordinariamente prevista dal codice penale e' aumentata da un terzo alla
    meta'.» -/
def raisedPenalty (months : Nat) : Nat × Nat := (months + months / 3, months + months / 2)

theorem raisedPenalty_ordered (m : Nat) : m ≤ (raisedPenalty m).1 ∧ (raisedPenalty m).1 ≤ (raisedPenalty m).2 := by
  unfold raisedPenalty; constructor <;> simp <;> omega

end ItalianLaw.Public.DataAndTransparency
