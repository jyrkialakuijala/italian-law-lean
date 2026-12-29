import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms
import ItalianLaw.Civil.ContractForm

/-!
# Arbitration agreements and clauses on the competent court

Which disputes may go to arbitrators, form and extent of the agreement, number and choice of the arbitrators, seat, term and
effects of the award, what a waiver of challenges is worth; and agreements on the territorial competence. *Codice di procedura
civile*, artt. 28-30 and 806-832. Clauses in the statutes of companies, arbitration of labour disputes (with agency and coordinated
work) and foreign awards are in Public/SpecialArbitration.

    COVERS RD:1940:1443 28-30, 806-837
    LEFT OUT RD:1940:1443 30-bis: judges as parties of a case; not an agreement, and mostly declared unconstitutional
    LEFT OUT RD:1940:1443 811: replaced arbitrators are named as the first ones were, otherwise under art. 810
    LEFT OUT RD:1940:1443 813: public status of the arbitrators
    LEFT OUT RD:1940:1443 813-ter: only the greatest amount of damages is modelled, not when the action may be brought
    LEFT OUT RD:1940:1443 814: how the president of the court settles the fees
    LEFT OUT RD:1940:1443 815: decision on the challenge of an arbitrator and its costs
    LEFT OUT RD:1940:1443 816-bis: lawyers of the parties and orders of the president of the panel
    LEFT OUT RD:1940:1443 816-ter, 816-sexies: taking of evidence, and death of a party during the case
    LEFT OUT RD:1940:1443 816-quinquies: joining of third persons, which needs the consent of all but for some cases
    LEFT OUT RD:1940:1443 818-bis, 818-ter: complaint against interim measures of the arbitrators and their execution
    LEFT OUT RD:1940:1443 819, 819-bis: preliminary questions and suspension of the case
    LEFT OUT RD:1940:1443 819-ter: which rules of the code do not apply between arbitration and court, partly unconstitutional (2013)
    LEFT OUT RD:1940:1443 824, 826: originals and copies; only what a correction may add to an award is used
    LEFT OUT RD:1940:1443 825: how the award is filed and declared enforceable
    LEFT OUT RD:1940:1443 831: revocation and opposition of third persons, on grounds in other articles
    LEFT OUT RD:1940:1443 70, 38: only the numbers to which art. 28 refers, and the agreement of the parties before the court
    LEFT OUT RD:1940:1443 413: only the nullity of clauses on the territorial competence is used

Special rules elsewhere. In general conditions a clause of either kind needs a specific approval in writing:
`Civil.ContractForm.Term.effective` (used in `clauseBinds`). With a consumer, clauses that take a dispute from the courts or
name a court away from his home are presumed unfair: letters t and u of `Business.Consumers.Listed`, and see
`Business.Consumers.courtClauseStands`. Public works, services and supplies: art. 213 of D.Lgs. 36/2023 has rules of its own
(authorization, refusal by the winner, choice of the panel), not modelled. A foreign court or a seat abroad: Public/ForeignLaw.
International conventions on arbitration are not modelled.

Terms for acts before a court end as in art. 155 (`Core.proceduralExpiry`); their suspension in August is not applied here,
see Public/CivilProcedure. The wording of artt. 806-832 is that in force since 2 March 2006 or later; for older agreements the
printed text has no transitional rule.
-/

namespace ItalianLaw.Public.Arbitration

open ItalianLaw.Core

/-! ## Which disputes -/

structure Dispute where
  /-- It is about rights that the parties may dispose of. -/
  disposable : Bool
  /-- A statute expressly forbids arbitration. -/
  forbidden : Bool
  /-- One of the disputes of art. 409: employment, agency, coordinated and continuous work, farm contracts. -/
  labour : Bool
  /-- Arbitration is provided for by statute or in the collective contracts. Used only if `labour`. -/
  labourProvided : Bool
  deriving DecidableEq, Repr

/-- [RD:1940:1443 art. 806] «Le parti possono far decidere da arbitri le controversie tra di loro insorte che non abbiano per
    oggetto diritti indisponibili, salvo espresso divieto di legge. Le controversie di cui all'articolo 409 possono essere decise
    da arbitri solo se previsto dalla legge o nei contratti o accordi collettivi di lavoro.»
    [RD:1940:1443 art. 409] «rapporti di lavoro subordinato privato, anche se non inerenti all'esercizio di una impresa»,
    «rapporti di agenzia, di rappresentanza commerciale ed altri rapporti di collaborazione che si concretino in una
    prestazione di opera continuativa e coordinata, prevalentemente personale, anche se non a carattere subordinato»,
    «rapporti derivanti da altri contratti agrari, salva la competenza delle sezioni specializzate agrarie»,
    «sempreche' non siano devoluti dalla legge ad altro giudice». -/
def Dispute.arbitrable (d : Dispute) : Bool :=
  d.disposable && !d.forbidden && (!d.labour || d.labourProvided)

/-- An agent or an employee cannot rely on the general rule: without a statute or a collective contract no dispute of art. 409
    goes to arbitrators, even one about rights that can be waived. -/
theorem labour_needs_a_basis (d : Dispute) (h : d.labour = true) (hp : d.labourProvided = false) :
    d.arbitrable = false := by simp [Dispute.arbitrable, h, hp]

/-! ## Form and content of the agreement -/

/-- How the will of the parties is expressed. -/
inductive Form where
  | writing
  /-- Telegraph, telex, telefax or electronic message. `rulesKept`: as the rules on documents sent at a distance require. -/
  | transmitted (rulesKept : Bool)
  | oral
  deriving DecidableEq, Repr

/-- [RD:1940:1443 art. 807] «La forma scritta s'intende rispettata anche quando la volonta' delle parti e' espressa per
    telegrafo, telescrivente, telefacsimile o messaggio telematico nel rispetto della normativa, anche regolamentare,
    concernente la trasmissione e la ricezione dei documenti teletrasmessi.» -/
def Form.written : Form → Bool
  | .writing => true
  | .transmitted rulesKept => rulesKept
  | .oral => false

inductive Kind where
  /-- *Compromesso*, for a dispute that has arisen. -/
  | submission
  /-- *Clausola compromissoria*, for the disputes that arise from a contract. -/
  | clause
  /-- Agreement for future disputes from relations that are not contractual. -/
  | nonContractual
  deriving DecidableEq, Repr

structure Agreement where
  kind : Kind
  form : Form
  /-- What must be named is named: the object of the dispute (submission), or the relations (`nonContractual`). A clause refers
      to its contract, and the field is not used. -/
  objectNamed : Bool
  deriving DecidableEq, Repr

/-- Whether the arbitration agreement is valid as to dispute, form and object.
    [RD:1940:1443 art. 807] «Il compromesso deve, a pena di nullita', essere fatto per iscritto e determinare l'oggetto della
    controversia.»
    [RD:1940:1443 art. 808] «Le parti, nel contratto che stipulano o in un atto separato, possono stabilire che le controversie
    nascenti dal contratto medesimo siano decise da arbitri, purche' si tratti di controversie che possono formare oggetto di
    convenzione d'arbitrato. La clausola compromissoria deve risultare da atto avente la forma richiesta per il compromesso
    dall'articolo 807.»
    [RD:1940:1443 art. 808-bis] «le controversie future relative a uno o piu rapporti non contrattuali determinati. La
    convenzione deve risultare da atto avente la forma richiesta per il compromesso dall'articolo 807.»
    Reading adopted: the form «richiesta per il compromesso» is required for the other two under the same sanction, nullity; the
    other reading is that artt. 808 and 808-bis require it without naming a sanction.
    This is the general rule only. A clause for labour disputes needs a certificate too (`SpecialArbitration.LabourClause.allowed`), one in the
    statutes of a company a choice of the arbitrators by an outsider (`SpecialArbitration.StatutoryClause.stands`), and one with a consumer is
    presumed unfair (see the header). -/
def Agreement.valid (a : Agreement) (d : Dispute) : Bool :=
  d.arbitrable && a.form.written && (a.kind == .clause || a.objectNamed)

theorem oral_agreement_never_valid (k : Kind) (o : Bool) (d : Dispute) :
    Agreement.valid ⟨k, .oral, o⟩ d = false := by simp [Agreement.valid, Form.written]

/-- Whether an arbitration clause is valid when the contract it belongs to is not (`_contractValid`): it makes no difference.
    [RD:1940:1443 art. 808] «La validita' della clausola compromissoria deve essere valutata in modo autonomo rispetto al
    contratto al quale si riferisce» -/
def clauseValidIn (_contractValid : Bool) (a : Agreement) (d : Dispute) : Bool := a.valid d

/-- Whether who acts for a party may agree on the clause; `none`: he may not make the contract, and the text says nothing of a
    power for the clause alone.
    [RD:1940:1443 art. 808] «il potere di stipulare il contratto comprende il potere di convenire la clausola
    compromissoria» -/
def mayAgreeClause (mayMakeContract : Bool) : Option Bool := if mayMakeContract then some true else none

/-- Whether an arbitration clause binds the party who did not write the contract: valid under the code of procedure and, in general
    conditions or forms, specifically approved in writing.
    [RD:1942:262 art. 1341] «In ogni caso non hanno effetto, se non sono specificamente approvate per iscritto», «clausole
    compromissorie o deroghe alla competenza dell'autorita' giudiziaria»
    With a consumer the rules on unfair terms come in addition (see the header), for labour disputes and companies those named at
    `Agreement.valid`: `true` is not the last word for them. -/
def clauseBinds (a : Agreement) (d : Dispute) (t : Civil.ContractForm.Term) : Bool :=
  a.valid d && { t with listed := some .arbitration }.effective

/-- A written clause in the general conditions of the other party is not enough: the second signature is missing. -/
theorem unapproved_clause_in_general_conditions (a : Agreement) (d : Dispute) (t : Civil.ContractForm.Term)
    (hg : t.generalCondition = true) (hs : t.sided = true) (ha : t.approved = false) : clauseBinds a d t = false := by
  simp [clauseBinds, Civil.ContractForm.Term.effective, Civil.ContractForm.Term.needsApproval, hg, hs, ha]

/-! ## Extent, and when the agreement stops to bind -/

/-- Whether a dispute that arises from the contract or relation is covered. `wording`: what the agreement clearly says of it;
    `none`: there is doubt.
    [RD:1940:1443 art. 808-quater] «Nel dubbio, la convenzione d'arbitrato si interpreta nel senso che la competenza arbitrale si
    estende a tutte le controversie che derivano dal contratto o dal rapporto cui la convenzione si riferisce.» -/
def covered (wording : Option Bool) : Bool := wording.getD true

/-- Part of a counterclaim that the arbitrators may set off, though it is outside the agreement.
    [RD:1940:1443 art. 817-bis] «Gli arbitri sono competenti a conoscere dell'eccezione di compensazione, nei limiti del valore
    della domanda, anche se il controcredito non e' compreso nell'ambito della convenzione di arbitrato.» -/
def setOffHeard (claim counterclaim : NatCents) : NatCents := min claim counterclaim

/-- Events after which one asks whether the agreement still binds. -/
inductive Event where
  /-- The arbitration ended without a decision on the merits. -/
  | endedWithoutMerits
  /-- The advance on the costs was not paid within the term set by the arbitrators, by either party. -/
  | advanceUnpaid
  /-- The arbitral institution refuses to administer the case. -/
  | institutionRefuses
  /-- A court decided the dispute and the defendant did not object in his first answer. -/
  | courtDecidedWithoutObjection
  deriving DecidableEq, Repr

/-- Whether the agreement still binds after the event, for the dispute concerned (`sameDispute`) or for another one.
    [RD:1940:1443 art. 808-quinquies] «La conclusione del procedimento arbitrale senza pronuncia sul merito, non toglie efficacia
    alla convenzione d'arbitrato.»
    [RD:1940:1443 art. 816-septies] «Se le parti non provvedono all'anticipazione nel termine fissato dagli arbitri, non sono piu'
    vincolate alla convenzione di arbitrato con riguardo alla controversia che ha dato origine al procedimento arbitrale.»
    [RD:1940:1443 art. 832] «Se l'istituzione arbitrale rifiuta di amministrare l'arbitrato, la convenzione d'arbitrato mantiene
    efficacia e si applicano i precedenti capi di questo titolo.»
    [RD:1940:1443 art. 819-ter] «L'eccezione di incompetenza del giudice in ragione della convenzione di arbitrato deve essere
    proposta, a pena di decadenza, nella comparsa di risposta. La mancata proposizione dell'eccezione esclude la competenza
    arbitrale limitatamente alla controversia decisa in quel giudizio.» -/
def Event.stillBinds : Event → (sameDispute : Bool) → Bool
  | .endedWithoutMerits, _ | .institutionRefuses, _ => true
  | .advanceUnpaid, same | .courtDecidedWithoutObjection, same => !same

/-- No event frees the parties for their other disputes. -/
theorem other_disputes_stay_bound (e : Event) : e.stillBinds false = true := by cases e <;> rfl

/-- Share of the advance on the costs. [RD:1940:1443 art. 816-septies] «Salvo diverso accordo delle parti, gli arbitri determinano
    la misura dell'anticipazione a carico di ciascuna parte. Se una delle parti non presta l'anticipazione richiestale, l'altra
    puo' anticipare la totalita' delle spese.» -/
def advanceShare (agreed : Option NatCents) (setByArbitrators : NatCents) : NatCents := agreed.getD setByArbitrators

/-- Last day to go on before the arbitrators after a court has declined, or before the court after they have. `final`: day on
    which the decision is final, or on which the decision on its challenge is published.
    [RD:1940:1443 art. 819-quater] «se una delle parti procede a norma dell'articolo 810 entro tre mesi dal passaggio in giudicato
    della sentenza con cui e' negata la competenza in ragione di una convenzione di arbitrato o dell'ordinanza di regolamento»,
    «L'inosservanza dei termini fissati per la riassunzione ai sensi del presente articolo comporta l'estinzione del
    processo.»
    [RD:1940:1443 art. 816-bis.1] «La domanda di arbitrato produce gli effetti sostanziali della domanda giudiziale e li mantiene
    nei casi previsti dall'articolo 819-quater.» -/
def resumeBy (beforeCourt : Bool) (final : Date) : Date :=
  if beforeCourt then proceduralExpiry final (.months 3) else plainExpiry final (.months 3)

/-- Whether a court may be asked to declare the agreement invalid; `none`: no arbitration is pending, on which the article is silent.
    [RD:1940:1443 art. 819-ter] «In pendenza del procedimento arbitrale non possono essere proposte domande giudiziali aventi ad
    oggetto l'invalidita' o inefficacia della convenzione d'arbitrato.» -/
def courtActionOnAgreement (arbitrationPending : Bool) : Option Bool := if arbitrationPending then some false else none

/-! ## The arbitrators -/

/-- Number of arbitrators. `agreed`: the number in the agreement or agreed later (`none`: none; zero is no number).
    [RD:1940:1443 art. 809] «Gli arbitri possono essere uno o piu', purche' in numero dispari.»
    [RD:1940:1443 art. 809] «In caso d'indicazione di un numero pari di arbitri, un ulteriore arbitro, se le parti non hanno
    diversamente convenuto, e' nominato dal presidente del tribunale nei modi previsti dall'articolo 810. Se manca l'indicazione del
    numero degli arbitri e le parti non si accordano al riguardo, gli arbitri sono tre»
    Reading adopted: what the parties may arrange otherwise is who names the further arbitrator, not whether there is one, since
    the number must be odd. -/
def arbitrators (agreed : Option Nat) : Nat :=
  match agreed with
  | none | some 0 => 3
  | some n => if n % 2 = 0 then n + 1 else n

/-- A clause with a wrong number, or with none, does not fail for that: there is always an odd panel. -/
theorem arbitrators_odd (agreed : Option Nat) : arbitrators agreed % 2 = 1 := by
  unfold arbitrators
  split
  · rfl
  · rfl
  · split <;> omega

theorem two_arbitrators_become_three : arbitrators (some 2) = 3 ∧ arbitrators (some 1) = 1 := ⟨rfl, rfl⟩

/-- Who names an arbitrator. -/
inductive Appointer where
  | asAgreed
  | presidentOfTheCourt
  deriving DecidableEq, Repr

/-- Who names an arbitrator. `wayAgreed`: the agreement names him or says how he is named; `done`: whoever had to has done it in
    time.
    [RD:1940:1443 art. 809] «La convenzione d'arbitrato deve contenere la nomina degli arbitri oppure stabilire il numero di essi e
    il modo di nominarli.»
    [RD:1940:1443 art. 809] «in mancanza di nomina, se le parti non hanno diversamente convenuto, provvede il presidente del
    tribunale»
    [RD:1940:1443 art. 810] «Le stesse disposizioni si applicano se la nomina di uno o piu' arbitri e' demandata dalla convenzione
    d'arbitrato all'autorita' giudiziaria o se, essendo demandata a un terzo, questi non vi ha provveduto.»
    The president names nobody if the agreement is «manifestamente inesistente» or provides manifestly for a foreign
    arbitration. -/
def appointer (wayAgreed done : Bool) : Appointer := if wayAgreed && done then .asAgreed else .presidentOfTheCourt

/-- Last day to name one's own arbitrator after the invitation of the other party.
    [RD:1940:1443 art. 810] «La parte, alla quale e' rivolto l'invito, deve notificare per iscritto, nei venti giorni successivi, le
    generalita' dell'arbitro o degli arbitri da essa nominati.» Afterwards the other may ask the president. -/
def nameArbitratorBy (invited : Date) : Date := plainExpiry invited (.days 20)

/-- Whether a person can be arbitrator, whatever the parties agree.
    [RD:1940:1443 art. 812] «Non puo' essere arbitro chi e' privo, in tutto o in parte, della capacita' legale di agire.»
    [RD:1940:1443 art. 832] «Le istituzioni di carattere associativo e quelle costituite per la rappresentanza degli interessi di
    categorie professionali non possono nominare arbitri nelle controversie che contrappongono i propri associati o appartenenti
    alla categoria professionale a terzi.» -/
def appointmentAllowed (fullCapacity namedByAssociation memberAgainstThirdParty : Bool) : Bool :=
  fullCapacity && !(namedByAssociation && memberAgainstThirdParty)

/-- Whether an acceptance is valid. [RD:1940:1443 art. 813] «L'accettazione degli arbitri e' data per iscritto, anche mediante
    sottoscrizione del compromesso o del verbale della prima riunione, ed e' accompagnata, a pena di nullita', da una dichiarazione
    nella quale e' indicata ogni circostanza rilevante ai sensi dell'articolo 815, primo comma, ovvero la relativa
    insussistenza.» Reading adopted: the sanction covers the writing too; the other reading limits it to the declaration. -/
def acceptanceValid (written declaration : Bool) : Bool := written && declaration

/-- Last day to ask the removal of an arbitrator who declared nothing or not everything, and to challenge one.
    [RD:1940:1443 art. 813] «entro dieci giorni dalla accettazione o dalla scoperta delle circostanze»
    [RD:1940:1443 art. 815] «entro il termine perentorio di dieci giorni dalla notificazione della nomina o dalla sopravvenuta
    conoscenza della causa di ricusazione» -/
def challengeArbitratorBy (known : Date) : Date := proceduralExpiry known (.days 10)

/-- Whether a party may challenge an arbitrator on a ground of the article.
    [RD:1940:1443 art. 815] «Una parte non puo' ricusare l'arbitro che essa ha nominato o contribuito a nominare se non per motivi
    conosciuti dopo la nomina.» -/
def mayChallengeArbitrator (ground ownArbitrator learntAfter : Bool) : Bool := ground && (!ownArbitrator || learntAfter)

/-- First day on which a party may turn to the president because an arbitrator does nothing, unless the parties agreed on another
    way. [RD:1940:1443 art. 813-bis] «Se le parti non hanno diversamente convenuto, l'arbitro che omette, o ritarda di compiere un
    atto relativo alle sue funzioni, puo' essere sostituito d'accordo tra le parti», «decorso il termine di quindici giorni da
    apposita diffida comunicata per mezzo di lettera raccomandata all'arbitro» -/
def removalFrom (warned : Date) : Date := warned.addDays 16

/-- Greatest sum an arbitrator owes for damages; `none`: no limit. `fee`: as agreed or, failing that, by the tariff.
    [RD:1940:1443 art. 813-ter] «Se la responsabilita non dipende da dolo dell'arbitro, la misura del risarcimento non puo'
    superare una somma pari al triplo del compenso' convenuto o, in mancanza di determinazione convenzionale, pari al triplo del
    compenso previsto dalla tariffa applicabile.» -/
def arbitratorDamagesLimit (intent : Bool) (fee : NatCents) : Option NatCents := if intent then none else some (3 * fee)

/-- What each party may be asked for the fees: all of them. `acceptedByParties`: the sum fixed by the arbitrators themselves is
    accepted; `none`: it does not bind, and the president of the court sets it.
    [RD:1940:1443 art. 814] «Le parti sono tenute solidalmente al pagamento, salvo rivalsa tra loro. Quando gli arbitri provvedono
    direttamente alla liquidazione delle spese e dell'onorario, tale liquidazione non e' vincolante per le parti se esse non
    l'accettano.» -/
def feesDueFromEachParty (acceptedByParties : Bool) (fixedByArbitrators : NatCents) : Option NatCents :=
  if acceptedByParties then some fixedByArbitrators else none

/-- Whether one party may bring several others, bound by the same agreement, into one case.
    [RD:1940:1443 art. 816-quater] «se la convenzione d'arbitrato devolve a un terzo la nomina degli arbitri, se gli arbitri sono
    nominati con l'accordo di tutte le parti, ovvero se le altre parti, dopo che la prima ha nominato l'arbitro o gli arbitri,
    nominano d'accordo un ugual numero di arbitri o ne affidano a un terzo la nomina» -/
def oneCaseForAll (namedByThird namedByAllTogether othersAgreeOnEqualNumber : Bool) : Bool :=
  namedByThird || namedByAllTogether || othersAgreeOnEqualNumber

/-- Cases that go on with more than two parties: one, or one for each of the `others`; `none`: no arbitration is possible, because
    all must be in the same case.
    [RD:1940:1443 art. 816-quater] «il procedimento iniziato da una parte nei confronti di altre si scinde in tanti procedimenti
    quante sono queste ultime. Se non si verifica l'ipotesi prevista nel primo comma e si versa in caso di litisconsorzio
    necessario, l'arbitrato e' improcedibile.» -/
def cases (together necessaryJoinder : Bool) (others : Nat) : Option Nat :=
  if together then some 1 else if necessaryJoinder then none else some others

/-! ## Seat, rules and interim measures -/

/-- Seat of the arbitration: as the parties, or else the arbitrators, fix it; otherwise the place of the agreement (`madeIn`,
    `none` if abroad), otherwise Rome. For a seat in Italy; a seat abroad is a matter of Public/ForeignLaw.
    [RD:1940:1443 art. 816] «Le parti determinano la sede dell'arbitrato nel territorio della Repubblica; altrimenti provvedono gli
    arbitri. Se le parti e gli arbitri non hanno determinato la sede dell'arbitrato, questa e' nel luogo in cui e' stata stipulata
    la convenzione di arbitrato. Se tale luogo non si trova nel territorio nazionale, la sede e' a Roma.» -/
def seat (byParties byArbitrators madeIn : Option String) : String :=
  (byParties.or (byArbitrators.or madeIn)).getD "Roma"

/-- The rule that applies when agreement and rules of the institution differ: the agreement.
    [RD:1940:1443 art. 832] «Nel caso di contrasto tra quanto previsto nella convenzione di arbitrato e quanto previsto dal
    regolamento, prevale la convenzione di arbitrato. Se le parti non hanno diversamente convenuto, si applica il regolamento in
    vigore al momento in cui il procedimento arbitrale ha inizio.»
    [RD:1940:1443 art. 816-bis] «Le parti possono stabilire nella convenzione d'arbitrato, o con atto scritto separato, purche'
    anteriore all'inizio del giudizio arbitrale, le norme che gli arbitri debbono osservare nel procedimento e la lingua
    dell'arbitrato.» -/
def ruleApplied {α : Type} (inAgreement inInstitutionRules : Option α) : Option α := inAgreement.or inInstitutionRules

/-- Whether the changes of 2022 (interim measures, effects of the request, continuation, choice of a foreign law) apply to an
    arbitration `started` on a day; `none`: the notes do not settle it.
    [RD:1940:1443 art. 818] «si applicano ai procedimenti arbitrali instaurati dopo il 30 giugno 2023» is the rule for arbitrations,
    while the general rule, «come modificato dalla L. 29 dicembre 2022, n. 197», now reads «hanno effetto a decorrere dal 28
    febbraio 2023 e si applicano ai procedimenti instaurati successivamente a tale data»; whether the special rule was moved too
    the notes do not say. -/
def changesOf2022Apply (started : Date) : Option Bool :=
  if started ≤ ⟨2023, 2, 28⟩ then some false else if started ≤ ⟨2023, 6, 30⟩ then none else some true

inductive InterimJudge where
  | court
  | arbitrators
  deriving DecidableEq, Repr

/-- Who grants interim measures, under the wording of 2022. `granted`: the parties gave the power in the agreement or in a writing
    before the case, also by reference to rules; `panelReady`: the sole arbitrator has accepted or the panel is constituted.
    [RD:1940:1443 art. 818] «Le parti, anche mediante rinvio a regolamenti arbitrali, possono attribuire agli arbitri il potere di
    concedere misure cautelari con la convenzione di arbitrato o con atto scritto anteriore all'instaurazione del giudizio
    arbitrale. La competenza cautelare attribuita agli arbitri e' esclusiva. Prima dell'accettazione dell'arbitro unico o della
    costituzione del collegio arbitrale, la domanda cautelare si propone al giudice competente» -/
def interimJudge (granted panelReady : Bool) : InterimJudge := if granted && panelReady then .arbitrators else .court

inductive Standard where
  | law
  | equity
  deriving DecidableEq, Repr

/-- By what the arbitrators decide. `companyExclusion`: under a clause in the statutes of a company they had to deal with questions
    that cannot go to arbitrators, or the case is about the validity of resolutions of the meeting.
    [RD:1940:1443 art. 822] «Gli arbitri decidono secondo le norme di diritto, salvo che le parti abbiano disposto con qualsiasi
    espressione che gli arbitri pronunciano secondo equita'.»
    [RD:1940:1443 art. 838-quater] «Anche se la clausola compromissoria autorizza gli arbitri a decidere secondo equita' ovvero con
    lodo non impugnabile, gli arbitri debbono decidere secondo diritto, con lodo impugnabile anche a norma dell'articolo 829, terzo
    comma, quando per decidere abbiano conosciuto di questioni non compromettibili ovvero quando l'oggetto del giudizio sia
    costituito dalla validita' di delibere assembleari.» -/
def standard (equityAgreed companyExclusion : Bool) : Standard := if equityAgreed && !companyExclusion then .equity else .law

/-- Law applied to the merits: the one named by the parties, in the agreement or in a writing before the case; `none`: the
    arbitrators find it by the criteria of conflict they hold applicable.
    [RD:1940:1443 art. 822] «possono indicare le norme o la legge straniera quale legge applicabile al merito della controversia. In
    mancanza, gli arbitri applicano le norme o la legge individuate ai sensi dei criteri di conflitto ritenuti applicabili.» -/
def lawOfMerits {α : Type} (named : Option α) (inWritingBeforeTheCase : Bool) : Option α :=
  if inWritingBeforeTheCase then named else none

/-! ## Term for the award -/

/-- Events of which each prolongs the term once. -/
structure Prolongations where
  evidence : Bool
  expert : Bool
  partialAward : Bool
  panelChanged : Bool
  deriving DecidableEq, Repr

def Prolongations.count (p : Prolongations) : Nat :=
  p.evidence.toNat + p.expert.toNat + p.partialAward.toNat + p.panelChanged.toNat

/-- Days added by statute. [RD:1940:1443 art. 820] «Se le parti non hanno disposto diversamente, il termine e' prorogato di
    centottanta giorni nei casi seguenti e per non piu' di una volta nell'ambito di ciascuno di essi» -/
def Prolongations.days (p : Prolongations) (excludedByParties : Bool) : Nat :=
  if excludedByParties then 0 else 180 * p.count

/-- Last day for the award, before suspensions and before prolongations by the parties or by the president of the court.
    `agreed`: a last day fixed by the parties, in the agreement or before the arbitrators accepted.
    [RD:1940:1443 art. 820] «Le parti possono, con la convenzione di arbitrato o con accordo anteriore all'accettazione degli
    arbitri, fissare un termine per la pronuncia del lodo. Se non e' stato fissato un termine per la pronuncia del lodo, gli arbitri
    debbono pronunciare il lodo nel termine di duecentoquaranta giorni dall'accettazione della nomina.» -/
def awardDue (accepted : Date) (agreed : Option Date) (p : Prolongations) (excludedByParties : Bool) : Date :=
  (agreed.getD (plainExpiry accepted (.days 240))).addDays (p.days excludedByParties)

/-- By statute alone the term grows by at most 720 days, whatever happens. -/
theorem prolongation_bounded (p : Prolongations) (x : Bool) : p.days x ≤ 720 := by
  have h (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have := h p.evidence; have := h p.expert; have := h p.partialAward; have := h p.panelChanged
  unfold Prolongations.days Prolongations.count
  split <;> omega

/-- Days left after a suspension. [RD:1940:1443 art. 820] «Il termine per la pronuncia del lodo e' sospeso durante la sospensione del
    procedimento. In ogni caso, dopo la ripresa del procedimento, il termine residuo, se inferiore, e' esteso a novanta
    giorni.» -/
def daysAfterResumption (left : Nat) : Nat := max left 90

/-- Whether an award given after the term can be set aside for that.
    [RD:1940:1443 art. 829] «se il lodo e' stato pronunciato dopo la scadenza del termine stabilito, salvo il disposto dell'articolo
    821»
    [RD:1940:1443 art. 821] «Il decorso del termine indicato nell'articolo precedente non puo' essere fatto valere come causa di
    nullita' del lodo se la parte, prima della deliberazione del lodo risultante dal dispositivo sottoscritto dalla maggioranza
    degli arbitri, non abbia notificato alle altre parti e agli arbitri che intende far valere la loro decadenza.» -/
def lateAwardVoidable (late notifiedBeforeDecision : Bool) : Bool := late && notifiedBeforeDecision

/-! ## The award -/

inductive AwardKind where
  /-- With the effects of a judgment. -/
  | judgment
  /-- *Arbitrato irrituale*: with the effects of a contract. -/
  | contract
  deriving DecidableEq, Repr

/-- [RD:1940:1443 art. 808-ter] «Le parti possono, con disposizione espressa per iscritto, stabilire che, in deroga a quanto disposto
    dall'articolo 824-bis, la controversia sia definita dagli arbitri mediante determinazione contrattuale. Altrimenti si applicano
    le disposizioni del presente titolo.»
    [RD:1940:1443 art. 824-bis] «Salvo quanto disposto dall'articolo 825, il lodo ha dalla data della sua ultima sottoscrizione gli
    effetti della sentenza pronunciata dall'autorita' giudiziaria.» -/
def awardKind (contractualExpresslyInWriting : Bool) : AwardKind := if contractualExpresslyInWriting then .contract else .judgment

/-- Whether an award may be declared enforceable by the court. For one with the effects of a contract the title excludes it.
    [RD:1940:1443 art. 808-ter] «Al lodo contrattuale non si applica l'articolo 825.»
    [RD:1940:1443 art. 825] «Il tribunale, accertata la regolarita' formale del lodo, lo dichiara esecutivo con decreto.»
    Labour awards under artt. 412 and 412-quater have a decree of their own. -/
def AwardKind.enforceableUnder825 : AwardKind → Bool
  | .judgment => true
  | .contract => false

/-- What an award must contain, by number of art. 823. -/
inductive Element where
  | arbitratorsNames | seat | parties | agreementAndRequests | reasons | decision | signatures | dates
  deriving DecidableEq, Repr

/-- Elements whose absence makes the award void. [RD:1940:1443 art. 829] «se il lodo non ha i requisiti indicati nei numeri 5), 6),
    7) dell'articolo 823»
    [RD:1940:1443 art. 823] «l'esposizione sommaria dei motivi», «il dispositivo», «la sottoscrizione degli arbitri. La
    sottoscrizione della maggioranza degli arbitri e' sufficiente, se accompagnata dalla dichiarazione che esso e' stato deliberato
    con la partecipazione di tutti e che gli altri non hanno voluto o non hanno potuto sottoscriverlo» -/
def Element.absenceVoids : Element → Bool
  | .reasons | .decision | .signatures => true
  | _ => false

/-- Elements that a party may ask to have added within a year from the communication of the award.
    [RD:1940:1443 art. 826] «di integrare il lodo con uno degli elementi indicati nell'articolo 823, numeri 1), 2), 3), 4)» -/
def Element.mayBeAdded : Element → Bool
  | .arbitratorsNames | .seat | .parties | .agreementAndRequests => true
  | _ => false

/-- Only the dates of the signatures are in neither list. Whether their absence is a material omission, which art. 826 allows to
    correct as well, the text does not say. -/
theorem only_dates_in_no_list (e : Element) : (e.absenceVoids = false ∧ e.mayBeAdded = false) ↔ e = .dates := by
  cases e <;> decide

/-! ## Challenges and waivers -/

/-- Last day of the challenge for nullity. `served`: day on which the award was served, if it was. Not modelled: the corrected parts of an award,
    for which the terms run again: [RD:1940:1443 art. 828] «il lodo puo' essere impugnato relativamente alle parti corrette nei termini
    ordinari, a decorrere dalla comunicazione dell'atto di correzione».
    [RD:1940:1443 art. 828] «nel termine di novanta giorni dalla notificazione del lodo», «L'impugnazione non e' piu' proponibile
    decorsi sei mesi dalla data dell'ultima sottoscrizione.» -/
def challengeBy (lastSignature : Date) (served : Option Date) : Date :=
  let long := proceduralExpiry lastSignature (.months 6)
  match served with
  | none => long
  | some d => let short := proceduralExpiry d (.days 90); if short ≤ long then short else long

/-- Whether an award may be challenged at once or only together with the final one.
    [RD:1940:1443 art. 827] «Il lodo che decide parzialmente il merito della controversia e' immediatamente impugnabile, ma il lodo
    che risolve alcune delle questioni insorte senza definire il giudizio arbitrale e' impugnabile solo unitamente al lodo
    definitivo.» -/
def challengeableAtOnce (final decidesPartOfMerits : Bool) : Bool := final || decidesPartOfMerits

/-- An award served four months after the signature leaves two months, not ninety days. -/
theorem late_service_shortens :
    challengeBy ⟨2026, 1, 12⟩ (some ⟨2026, 5, 12⟩) = ⟨2026, 7, 13⟩ ∧ challengeBy ⟨2026, 1, 12⟩ (some ⟨2026, 1, 20⟩) = ⟨2026, 4, 20⟩ := by
  decide

/-- Whether an award with the effects of a judgment may be challenged for errors of law on the merits.
    [RD:1940:1443 art. 829] «L'impugnazione per violazione delle regole di diritto relative al merito della controversia e' ammessa se
    espressamente disposta dalle parti o dalla legge.»
    [RD:1940:1443 art. 829] «L'impugnazione per violazione delle regole di diritto relative al merito della controversia e' sempre
    ammessa: 1) nelle controversie previste dall'articolo 409; 2) se la violazione delle regole di diritto concerne la soluzione di
    questione pregiudiziale su materia che non puo' essere oggetto di convenzione di arbitrato.»
    In labour disputes a breach of collective contracts is a ground as well: [RD:1940:1443 art. 829] «anche per violazione dei contratti e
    accordi collettivi». `companyExclusion`: as in `standard`. -/
def errorsOfLawReviewed (agreed byStatute labour preliminaryNotArbitrable companyExclusion : Bool) : Bool :=
  agreed || byStatute || labour || preliminaryNotArbitrable || companyExclusion

/-- An agreement that is silent gives up the review of the law, except in the cases where it is always open. -/
theorem silent_agreement_no_review : errorsOfLawReviewed false false false false false = false := rfl

/-- Grounds on which the challenge remains, by what the parties said. -/
inductive Ground where
  /-- The twelve numbers of art. 829, first paragraph. -/
  | listed
  | publicPolicy
  | errorOfLaw
  deriving DecidableEq, Repr

/-- Whether a clause that gives up the challenge beforehand stands; for errors of law it is the rule itself that gives it up
    (`errorsOfLawReviewed`), and in the cases in which their review is always open no clause can.
    [RD:1940:1443 art. 829] «L'impugnazione per nullita' e' ammessa, nonostante qualunque preventiva rinuncia, nei casi seguenti»
    [RD:1940:1443 art. 829] «E' ammessa in ogni caso l'impugnazione delle decisioni per contrarieta' all'ordine pubblico.»
    [RD:1940:1443 art. 831] «Il lodo, nonostante qualsiasi rinuncia, e' soggetto a revocazione nei casi indicati nei numeri 1), 2),
    3) e 6) dell'articolo 395»
    A waiver after the ground has arisen is another matter, see `invalidityStillRaised`. -/
def advanceWaiverStands (g : Ground) (alwaysOpen : Bool) : Bool := g == .errorOfLaw && !alwaysOpen

/-- Whether the invalidity of the agreement can still be used against an award with the effects of a judgment, as far as art. 817 goes. For a
    party who made no defence at all the paragraph does not say what holds.
    [RD:1940:1443 art. 817] «La parte che non eccepisce nella prima difesa successiva all'accettazione degli arbitri l'incompetenza di
    questi per inesistenza, invalidita' o inefficacia della convenzione d'arbitrato, non puo' per questo motivo impugnare il lodo,
    salvo il caso di controversia non arbitrabile.»
    [RD:1940:1443 art. 829] «se la convenzione d'arbitrato e' invalida, ferma la disposizione dell'articolo 817, terzo comma»
    Not modelled: a further bar, which has no exception for disputes that cannot be arbitrated: [RD:1940:1443 art. 829] «La parte che ha dato
    causa a un motivo di nullita', o vi ha rinunciato», «non puo' per questo motivo impugnare il lodo».
    Whether silence is enough against a consumer is not decided here either: [DLGS:2005:206 art. 36] «La nullita' opera soltanto a vantaggio
    del consumatore e puo' essere rilevata d'ufficio dal giudice», and the rules on unfair terms carry out an act of the European Union, which
    is not in the sources and to which the national answer may give way. -/
def invalidityStillRaised (objectedInFirstDefence arbitrable : Bool) : Bool := objectedInFirstDefence || !arbitrable

/-- FINDING: an oral arbitration agreement is void, but a party who takes part and does not object in his first defence after the arbitrators
    accepted can no longer challenge the award for that reason, unless the dispute was one that cannot go to arbitrators. (For an award with the
    effects of a judgment; for the other kind see `contractualAwardVoidable`.) -/
theorem silence_cures_form_not_subject (k : Kind) (o : Bool) (d : Dispute) :
    Agreement.valid ⟨k, .oral, o⟩ d = false ∧ invalidityStillRaised false d.arbitrable = !d.arbitrable :=
  ⟨oral_agreement_never_valid _ _ _, rfl⟩

/-- Whether a court annuls an award with the effects of a contract; `none`: the agreement was invalid and nobody objected during the arbitration.
    [RD:1940:1443 art. 808-ter] «Il lodo contrattuale e' annullabile dal giudice competente secondo le disposizioni del libro I: 1) se
    la convenzione dell'arbitrato e' invalida, o gli arbitri hanno pronunciato su conclusioni che esorbitano dai suoi limiti e la
    relativa eccezione e' stata sollevata nel procedimento arbitrale; 2) se gli arbitri non sono stati nominati con le forme e nei modi
    stabiliti dalla convenzione arbitrale; 3) se il lodo e' stato pronunciato da chi non poteva essere nominato arbitro a norma
    dell'articolo 812; 4) se gli arbitri non si sono attenuti alle regole imposte dalle parti come condizione di validita' del lodo; 5)
    se non e' stato osservato nel procedimento arbitrale il principio del contraddittorio.»
    `objected`: the objection was raised in the arbitration. It is needed for a decision beyond the limits; whether number 1 asks it for an
    invalid agreement too its words leave open, and they have no exception for disputes that cannot be arbitrated, unlike art. 817. -/
def contractualAwardVoidable (invalid beyondLimits objected wrongAppointment incapable rulesBroken noHearing : Bool) : Option Bool :=
  if wrongAppointment || incapable || rulesBroken || noHearing || ((invalid || beyondLimits) && objected) then some true
  else if invalid then none else some false

/-- A decision beyond the limits of the agreement stands if nobody objected. -/
theorem beyond_limits_needs_objection : contractualAwardVoidable false true false false false false false = some false := rfl

/-- Whether the court of appeal, after setting the award aside, decides the dispute itself. `groundAllows`: numbers 5 to 9, 11 or 12,
    or the third, fourth or fifth paragraph of art. 829; `foreign`: a party lived or had its seat abroad when the agreement was signed;
    `arranged`: what the parties agreed about it, if anything (`some true`: that the court decides).
    [RD:1940:1443 art. 830] «la corte d'appello decide la controversia nel merito salvo che le parti non abbiano stabilito diversamente
    nella convenzione di arbitrato o con accordo successivo. Tuttavia, se una delle parti, alla data della sottoscrizione della
    convenzione di arbitrato, risiede o ha la propria sede effettiva all'estero, la corte d'appello decide la controversia nel merito
    solo se le parti hanno cosi' stabilito nella convenzione di arbitrato o ne fanno concorde richiesta.» -/
def courtDecidesMerits (groundAllows foreign : Bool) (arranged : Option Bool) : Bool :=
  groundAllows && arranged.getD (!foreign)

/-- Otherwise the agreement applies again, unless it was itself the reason.
    [RD:1940:1443 art. 830] «Quando la corte d'appello non decide nel merito, alla controversia si applica la convenzione di arbitrato,
    salvo che la nullita' dipenda dalla sua invalidita' o inefficacia.» -/
def backToArbitrators (courtDecides voidForAgreement : Bool) : Bool := !courtDecides && !voidForAgreement

/-! ## Agreements on the competent court -/

/-- Cases in which the parties cannot choose another court by agreement. -/
inductive FixedCourt where
  /-- Cases that the public prosecutor could bring, on marriage, or on status and capacity (art. 70, numbers 1 to 3), and others in
      which statute wants him (number 5). -/
  | prosecutor
  | enforcement
  | interimOrPossessory
  | inChambers
  /-- Declared not open to derogation by another provision. -/
  | expresslyFixed
  /-- One of the disputes of art. 409. -/
  | labour
  deriving DecidableEq, Repr

structure CourtClause where
  /-- The case is one with a fixed court. -/
  fixed : Option FixedCourt
  written : Bool
  /-- It refers to one or more definite matters. -/
  definiteMatters : Bool
  /-- It says expressly that the court named is the only one. -/
  exclusiveExpressly : Bool
  deriving DecidableEq, Repr

/-- Whether the agreement on the territorial competence stands.
    [RD:1940:1443 art. 28] «La competenza per territorio puo' essere derogata per accordo delle parti, salvo che per le cause previste nei
    numeri 1, 2, 3 e 5 dell'articolo 70, per i casi di esecuzione forzata, di opposizione alla stessa, di procedimenti cautelari e
    possessori, di procedimenti in camera di consiglio e per ogni altro caso in cui l'inderogabilita' sia disposta espressamente dalla
    legge.»
    [RD:1940:1443 art. 29] «L'accordo delle parti per la deroga della competenza territoriale deve riferirsi ad uno o piu' affari
    determinati e risultare da atto scritto.»
    [RD:1940:1443 art. 413] «Sono nulle le clausole derogative della competenza per territorio.»
    Only the competence by territory can be agreed on: [RD:1940:1443 art. 6] «La competenza non puo' essere derogata per accordo delle
    parti, salvo che nei casi stabiliti dalla legge.» -/
def CourtClause.stands (c : CourtClause) : Bool := c.fixed.isNone && c.written && c.definiteMatters

/-- Whether another court that is competent by the general rules stays open beside the one agreed on.
    [RD:1940:1443 art. 29] «L'accordo non attribuisce al giudice designato competenza esclusiva quando cio' non e' espressamente
    stabilito.» -/
def CourtClause.otherCourtsStayOpen (c : CourtClause) : Bool := !(c.stands && c.exclusiveExpressly)

/-- "Any dispute goes to the court of Milan", without more, adds a court and closes none. -/
theorem court_clause_without_exclusivity (c : CourtClause) (h : c.exclusiveExpressly = false) :
    c.otherCourtsStayOpen = true := by simp [CourtClause.otherCourtsStayOpen, h]

/-- An employee, an agent or a coordinated worker is never bound by a clause on the court. -/
theorem labour_court_clause_void (w m x : Bool) : CourtClause.stands ⟨some .labour, w, m, x⟩ = false := rfl

/-- Whether the clause binds the party who did not write the general conditions: `stands`, and approved specifically. -/
def CourtClause.binds (c : CourtClause) (t : Civil.ContractForm.Term) : Bool :=
  c.stands && { t with listed := some .jurisdiction }.effective

/-- Whether a number of the list in art. 70 closes the case to an agreement on the court through the first exception of art. 28. Number
    3-bis is not named there: [RD:1940:1443 art. 70] «nelle cause in cui devono essere emessi provvedimenti relativi ai figli minori»,
    while [RD:1940:1443 art. 28] has only «numeri 1, 2, 3 e 5 dell'articolo 70». Such a case may still be closed as a marriage case, as one in
    chambers, or because another provision fixes the court expressly. -/
def prosecutorNumberCloses (number : String) : Bool := ["1", "2", "3", "5"].contains number

theorem number_3_bis_not_named : prosecutorNumberCloses "3-bis" = false ∧ prosecutorNumberCloses "3" = true := by decide

/-- A person who elected a domicile may also be sued there. [RD:1940:1443 art. 30] «Chi ha eletto domicilio a norma dell'art. 47 del codice
    civile puo' essere convenuto davanti al giudice del domicilio stesso.» The article adds a court and does not say that the others are
    closed. -/
def mayBeSuedAtElectedDomicile (elected : Bool) : Option Bool := if elected then some true else none

/-- Last day to take the case up before the court on which the parties agreed after the start of the case.
    [RD:1940:1443 art. 38] «Fuori dei casi previsti dall'articolo 28, quando le parti costituite aderiscono all'indicazione del giudice
    competente per territorio, la competenza del giudice indicato rimane ferma se la causa e' riassunta entro tre mesi dalla cancellazione
    della stessa dal ruolo.» -/
def takeUpAgreedCourtBy (struckOff : Date) : Date := proceduralExpiry struckOff (.months 3)

end ItalianLaw.Public.Arbitration
