import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# The oncological right to be forgotten

L. 7 December 2023, n. 193: from when a person who has recovered from cancer need not speak of it; what banks, insurers and any other
party to a contract may not ask, find out, use or charge for it; what they must tell him; erasure of data already given; which clauses
are void. The same right in adoption and in competitions and selections for work.

A special law beside general ones. The duty of the insured to tell the insurer what bears on the risk, and what follows from silence, are
in Civil/Insurance.lean (`Misstatement`), questions of an employer in the modules of Labour. Where this law gives the right not to
tell, an answer of those modules that rests on a duty to tell cannot be taken over as it is: art. 1 says that he need not give the information. How
this law and artt. 1892 and 1893 of the Civil Code fit together it does not say in terms.

Artt. 2 and 5 are in force in this wording from 10 January 2026. The change (D.Lgs. 212/2025) is only in who sets the details and who supervises: the time
until 20 November 2026 that the notes give to lenders is for the duties of that decree, not for those of this law.

    COVERS L:2023:193 1-5
    LEFT OUT L:2023:193 1: the constitutional, Union and international rules that the law carries out
    LEFT OUT L:2023:193 2: powers of the Bank of Italy, the Consob and the IVASS to set how paragraphs 1 and 2 are carried out
    LEFT OUT L:2023:193 3: the decree on how the rule is carried out in adoption
    LEFT OUT L:2023:193 4: work policies that a ministerial decree may promote
    LEFT OUT L:2023:193 5: how the certificate is issued, who supervises, and costs of the public bodies

The list of illnesses with a shorter term, and the form of the certificate, are in decrees of the Minister of health: inputs here.
-/

namespace ItalianLaw.Business.OncologicalOblivion

open ItalianLaw.Core

/-- First day of the law, from the date of the official text. -/
def inForceFrom : Date := ⟨2024, 1, 2⟩

/-! ## When the right is there -/

/-- The course of an illness. -/
structure Illness where
  /-- Last day of active treatment; `none`: still going on. -/
  treatmentEnded : Option Date
  /-- There was an episode of recurrence after that day. -/
  recurrence : Bool
  /-- It arose before the twenty-first birthday. -/
  beforeTwentyOne : Bool
  /-- Shorter term, in months, that the decree of the Minister of health sets for this illness. -/
  shorterByDecree : Option Nat
  deriving DecidableEq, Repr

/-- Months that must have gone by, without recurrence, since the end of active treatment.
    [L:2023:193 art. 2] «il cui trattamento attivo si sia concluso, senza episodi di recidiva, da piu' di dieci anni alla data della richiesta. Tale
    periodo e' ridotto della meta' nel caso in cui la patologia sia insorta prima del compimento del ventunesimo anno di eta'.»
    [L:2023:193 art. 4] «Tale periodo e' ridotto della meta' nel caso in cui la patologia sia insorta prima del compimento del ventunesimo anno di
    eta'.»
    [L:2023:193 art. 5] «e' definito l'elenco delle eventuali patologie oncologiche per le quali si applicano termini inferiori rispetto a quelli
    previsti dagli articoli 2, comma 1, 3, comma 1, lettera a), e 4, comma 1. Fino all'emanazione del decreto di cui al primo periodo, si
    applicano comunque i termini previsti dalla presente legge.» The decree can only shorten: the lesser of the two counts. Whether a shorter term of the decree is halved too for an
    illness of youth the law does not say; it is not halved here, so between the half and the whole of it the answer below is open. -/
def Illness.months (i : Illness) : Nat :=
  let ordinary := if i.beforeTwentyOne then 60 else 120
  min ordinary (i.shorterByDecree.getD ordinary)

/-- Whether the illness is covered on a day: the day on which the information is asked for. The words ask for more than ten years: on the tenth anniversary
    itself the right is not there yet. A recurrence shuts the period that began before it out; enter then the end of the last treatment as
    `treatmentEnded` and `recurrence := false` only if none followed.
    [L:2023:193 art. 2] «concernenti patologie oncologiche da cui la stessa sia stata precedentemente affetta» -/
def Illness.covered (i : Illness) (day : Date) : Bool :=
  !i.recurrence && i.treatmentEnded.any fun e => decide (plainExpiry e (.months i.months) < day)

/-- Treatment that ended on 10 March 2017: a question on 10 March 2027 is allowed, one a day later is not. If the illness arose before the age
    of 21, five years are enough. -/
theorem ten_years :
    (Illness.mk (some ⟨2017, 3, 10⟩) false false none).covered ⟨2027, 3, 10⟩ = false ∧
    (Illness.mk (some ⟨2017, 3, 10⟩) false false none).covered ⟨2027, 3, 11⟩ = true ∧
    (Illness.mk (some ⟨2017, 3, 10⟩) false true none).covered ⟨2022, 3, 11⟩ = true := by decide +kernel

/-- The term is never longer than ten years, nor than five for an illness of youth, whatever a decree says. -/
theorem months_at_most (i : Illness) : i.months ≤ 120 ∧ (i.beforeTwentyOne = true → i.months ≤ 60) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [Illness.months]
    have := Nat.min_le_left (if i.beforeTwentyOne then 60 else 120) (i.shorterByDecree.getD (if i.beforeTwentyOne then 60 else 120))
    split at this <;> simp_all <;> omega
  · simp only [Illness.months, h, ite_true]
    exact Nat.min_le_left _ _

/-! ## Steps towards the contracting person -/

/-- The contract about which the parties deal. -/
structure Deal where
  /-- Bank, financial, investment or insurance service. -/
  financial : Bool
  /-- For any other contract, between private persons too: the information can influence its conditions and terms, when it is made or later. -/
  canInfluenceTerms : Bool
  /-- The person whose health is in question is a natural person and the party to the contract. -/
  naturalPersonParty : Bool
  deriving DecidableEq, Repr

/-- Whether art. 2(1) is about the deal.
    [L:2023:193 art. 2] «Ai fini della stipulazione o del rinnovo di contratti relativi a servizi bancari, finanziari, di investimento e
    assicurativi nonche' nell'ambito della stipulazione di ogni altro tipo di contratto, anche esclusivamente tra privati, quando, al momento
    della stipulazione del contratto o successivamente, le informazioni sono suscettibili di influenzarne condizioni e termini, non e'
    ammessa la richiesta di informazioni relative allo stato di salute della persona fisica contraente»
    Reading adopted: the condition that the information can influence the terms belongs to the other contracts; joined to both, it would have to
    be shown for a bank contract too. A person who is not a party, such as the insured life of a contract made by another, is outside the
    words «persona fisica contraente». -/
def Deal.within (d : Deal) : Bool := d.naturalPersonParty && (d.financial || d.canInfluenceTerms)

/-- Who takes the step. -/
inductive Actor where
  /-- Bank, credit institution, insurer, financial or insurance intermediary. -/
  | financialOperator
  | anyoneElse
  deriving DecidableEq, Repr

inductive Step where
  /-- To ask the person about the past illness, in a form, a questionnaire or by word of mouth. -/
  | ask
  /-- To get the information from another source than the person. -/
  | acquireElsewhere
  /-- To use for the conditions of the contract what is at hand anyhow. -/
  | useForConditions
  /-- To ask for a medical check or examination. -/
  | requireExamination
  /-- Limits, costs or burdens added, or another treatment than that of all other customers. -/
  | worseTreatment
  deriving DecidableEq, Repr

/-- Whether the law forbids a step on a day; `none`: it does not say. `none` is not a permission: other laws, on personal data for instance, may
    forbid the step.
    [L:2023:193 art. 2] «non possono essere acquisite neanche da fonti diverse dal contraente e, qualora siano comunque nella disponibilita'
    dell'operatore o dell'intermediario, non possono essere utilizzate per la determinazione delle condizioni contrattuali»
    [L:2023:193 art. 2] «non possono essere altresi' applicati al contraente limiti, costi e oneri aggiuntivi ne' trattamenti diversi rispetto a
    quelli previsti per la generalita' dei contraenti a legislazione vigente»
    [L:2023:193 art. 2] «E' fatto divieto alle banche, agli istituti di credito, alle imprese di assicurazione e agli intermediari finanziari e
    assicurativi di richiedere l'effettuazione di visite mediche di controllo e di accertamenti sanitari, nei casi di cui al comma 1, per la
    stipulazione dei contratti indicati al medesimo comma.» Of examinations asked for by others the law does not speak. Nor does the ban on using what is
    at hand name others than the operator or intermediary; but terms made worse by it are `worseTreatment`, which binds everyone. -/
def forbidden (day : Date) (d : Deal) (i : Illness) (a : Actor) (s : Step) : Option Bool :=
  if day < inForceFrom || !d.within || !i.covered day then none
  else match s, a with
    | .requireExamination, .anyoneElse | .useForConditions, .anyoneElse => none
    | _, _ => some true

/-- For a bank or an insurer every one of these steps is forbidden once the term has run, and none of them by this law before. -/
theorem forbidden_iff_covered (day : Date) (i : Illness) (s : Step) (h : (day < inForceFrom) = False) :
    forbidden day ⟨true, false, true⟩ i .financialOperator s = some true ↔ i.covered day = true := by
  cases hc : i.covered day <;> cases s <;> simp [forbidden, Deal.within, hc, h]

/-- A private landlord or seller is bound as a bank is not to ask, if the answer could influence the terms. -/
theorem private_parties_bound (day : Date) (i : Illness) (h : (day < inForceFrom) = False) (hc : i.covered day = true) :
    forbidden day ⟨false, true, true⟩ i .anyoneElse .ask = some true := by
  simp [forbidden, Deal.within, hc, h]

/-- Whether a question in a form stands: it is asked of everyone, and the answer cannot be known before. `carvesOut`: it says that past illness
    covered by the right need not be told. Reading adopted: without it the form asks some persons what may not be asked of them. The other reading
    is that the express mention of the right in the form (`Information`) is enough.
    [L:2023:193 art. 1] «il diritto delle persone guarite da una patologia oncologica di non fornire informazioni ne' subire indagini in merito alla
    propria pregressa condizione patologica» -/
def generalHealthQuestionAllowed (asksPastCancer carvesOut : Bool) : Bool := !asksPastCancer || carvesOut

/-! ## Information on the right -/

/-- What a bank, an insurer or an intermediary does towards the customer. -/
structure Information where
  /-- Adequate information on the right, in talks before the contract as well as at its conclusion and renewal. -/
  adequate : Finding
  inEveryPhase : Bool
  /-- The forms used for conclusion or renewal mention the right expressly. -/
  namedInForms : Bool
  deriving DecidableEq, Repr

/-- Whether the duty to inform is met. It is owed to every customer: the paragraph does not wait for him to speak of an illness, nor for the term
    to have run. `none`: whether the information was adequate has not been assessed.
    [L:2023:193 art. 2] «In tutte le fasi di accesso a servizi bancari, finanziari, di investimento e assicurativi, ivi compresi le trattative
    precontrattuali e la stipulazione o il rinnovo di contratti, le banche, gli istituti di credito, le imprese di assicurazione e gli
    intermediari finanziari e assicurativi forniscono alla controparte adeguate informazioni circa il diritto di cui al comma 1, di cui e'
    fatta espressa menzione nei moduli o formulari predisposti e utilizzati ai fini della stipulazione o del rinnovo dei predetti contratti.» -/
def Information.complies (x : Information) : Option Bool :=
  if x.inEveryPhase && x.namedInForms then x.adequate.decide true false else some false

/-- Telling the customer by word of mouth, with forms that are silent, is not enough. -/
theorem silent_forms (x : Information) (h : x.namedInForms = false) : x.complies = some false := by simp [Information.complies, h]

/-! ## Information given before -/

/-- How the certificate was sent. [L:2023:193 art. 2] «mediante raccomandata con avviso di ricevimento o posta elettronica certificata» -/
inductive Sending where
  | registeredLetterWithReceipt
  | certifiedEmail
  | otherWay
  deriving DecidableEq, Repr

/-- Whether this law bars the operator from using information that he has had since before to value the risk or the solvency of the customer. `received`: the
    day on which the certificate came, and how.
    [L:2023:193 art. 2] «Qualora le informazioni di cui al comma 1 siano state fornite precedentemente, non possono essere utilizzate ai fini della
    valutazione del rischio dell'operazione o della solvibilita' del contraente, decorso il termine stabilito dal medesimo comma 1. A tal
    fine, il contraente invia tempestivamente alla banca, all'istituto di credito, all'impresa di assicurazione o all'intermediario
    finanziario o assicurativo»
    `none`: the term has run but no certificate came in one of the two ways. The first sentence lets the time alone decide; the second has the
    certificate sent to that end. For the conditions of a new contract `forbidden` asks for no certificate. -/
def olderDataBarred (day : Date) (i : Illness) (certificate : Option (Date × Sending)) : Option Bool :=
  if !i.covered day then some false
  else match certificate with
    | some (r, .registeredLetterWithReceipt) | some (r, .certifiedEmail) => if r ≤ day then some true else none
    | _ => none

/-- Last day for the erasure. [L:2023:193 art. 2] «Entro trenta giorni dal ricevimento della certificazione, gli operatori di cui al secondo periodo in
    possesso delle informazioni di cui al comma 1 del presente articolo procedono alla loro cancellazione.» -/
def eraseBy (received : Date) : Date := plainExpiry received (.days 30)

def erasedInTime (received : Date) (erased : Option Date) : Bool := erased.any fun e => decide (e ≤ eraseBy received)

/-- To mark the data as blocked and to keep them is not to erase them. -/
theorem kept_data_is_breach (received : Date) : erasedInTime received none = false := rfl

/-! ## Void clauses -/

/-- What becomes of a contract. -/
inductive Effect where
  | clauseStands
  /-- Clause and clauses connected with it are void, the rest of the contract stands. -/
  | clauseVoidRestStands
  deriving DecidableEq, Repr

/-- Effect of a clause that goes against paragraphs 1 to 5, or is connected with one that does.
    [L:2023:193 art. 2] «stipulati successivamente alla data di entrata in vigore della presente legge, la violazione delle disposizioni di cui ai commi
    da 1 a 5 determina la nullita' delle singole clausole contrattuali difformi rispetto ai principi di cui al comma 1 e di quelle a esse
    connesse e non comporta la nullita' del contratto, che rimane valido ed efficace per il resto»
    The same while the decrees are missing: [L:2023:193 art. 5] «i contratti bancari, finanziari e assicurativi stipulati dopo la data di entrata in
    vigore della presente legge», «devono conformarsi ai principi ivi introdotti, a pena di nullita' delle singole clausole contrattuali»
    `none`: a contract made on 2 January 2024 or before, of which neither sentence speaks; that the clause may be bad on other grounds is
    not excluded. What a renewal after that day changes for an old contract is not said. -/
def effect (concluded : Date) (againstTheRules : Bool) : Option Effect :=
  if !againstTheRules then some .clauseStands
  else if inForceFrom < concluded then some .clauseVoidRestStands
  else none

/-- For whom the nullity works. [L:2023:193 art. 2] «La nullita' opera soltanto a vantaggio della persona fisica contraente ed e' rilevabile d'ufficio in
    ogni stato e grado del procedimento.» -/
inductive Invoker where
  | protectedPerson | otherParty | courtOfItsOwnMotion
  deriving DecidableEq, Repr

/-- `favoursPerson`: the nullity works to the advantage of the natural person. The other party cannot rely on it, nor can the court declare it
    against him. -/
def mayRely (favoursPerson : Bool) : Invoker → Bool
  | .protectedPerson | .courtOfItsOwnMotion => favoursPerson
  | .otherParty => false

/-- The bank that wrote the clause cannot use its nullity to get out of the contract. -/
theorem operator_is_held (f : Bool) (concluded : Date) (h : inForceFrom < concluded) :
    mayRely f .otherParty = false ∧ effect concluded true = some .clauseVoidRestStands := by simp [mayRely, effect, h]

/-! ## Adoption, competitions, selections -/

/-- Whether an inquiry on the health of persons who ask to adopt, in Italy or from abroad, may report a past cancer.
    [L:2023:193 art. 3] «non possono riportare informazioni relative a patologie oncologiche pregresse quando siano trascorsi piu' di dieci anni dalla
    conclusione del trattamento attivo della patologia, in assenza di recidive o ricadute, ovvero piu' di cinque anni se la patologia e'
    insorta prima del compimento del ventunesimo anno di eta'»
    The sentence names no day at which the years are counted; `day` is that of the report. Relapses are named beside recurrences: enter either as
    `recurrence`. -/
def inquiryMayReport (day : Date) (i : Illness) : Bool := !i.covered day

/-- Whether candidates in a public or private competition or selection may be asked. `healthChecked`: requirements of body, mind or health are
    ascertained in it; without that the article does not speak (`none`).
    [L:2023:193 art. 4] «Ai fini. dell'accesso alle procedure concorsuali e selettive, pubbliche e private, quando nel loro ambito sia previsto
    l'accertamento di requisiti psico-fisici o concernenti lo stato di salute dei candidati, e' fatto divieto di richiedere informazioni
    relative allo stato di salute dei candidati medesimi concernenti patologie oncologiche»
    `none` too before the term has run: the article then forbids nothing, but it gives no leave either. -/
def candidateMayBeAsked (day : Date) (healthChecked : Bool) (i : Illness) : Option Bool :=
  if healthChecked && i.covered day then some false else none

/-- A selection that checks no requirement of health is outside the ban of art. 4. Whether other rules on questions to candidates apply is
    outside this law. -/
theorem ban_needs_a_health_check (day : Date) (i : Illness) : candidateMayBeAsked day false i = none := rfl

/-- What becomes of the acts of a competition announced, or of an adoption case pending, that go against the principles, while the decrees are
    missing. [L:2023:193 art. 5] «i procedimenti in corso per l'adozione, nazionale e internazionale, nonche' i concorsi banditi dopo la medesima data di
    entrata in vigore della presente legge devono conformarsi ai principi ivi introdotti, a pena di nullita' delle singole clausole
    contrattuali o della parte degli atti amministrativi, anche endoprocedimentali, da essi difformi»
    `none`: competitions announced until 2 January 2024, and the time after the decrees, of which the sentence does not speak. -/
def actVoid (competition : Bool) (announced : Date) (decreesMissing againstPrinciples : Bool) : Option Bool :=
  if !againstPrinciples then some false
  else if decreesMissing && (!competition || decide (inForceFrom < announced)) then some true
  else none

end ItalianLaw.Business.OncologicalOblivion
