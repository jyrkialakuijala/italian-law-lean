import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Intellectual professions

Pay without registration, the fee and its form, the lawyer's fee, helpers, liability, withdrawal, and the crime of
practising without a licence.
Text: Civil Code, artt. 2229–2238; L. 31 December 2012, n. 247, art. 13; Criminal Code, art. 348.

COVERS RD:1942:262 2229-2238
COVERS L:2012:247 13
COVERS RD:1930:1398 348
LEFT OUT L:2023:49 3: only named, for fees owed by strong clients; see FairPay.lean
LEFT OUT RD:1942:262 2229: which professions need registration is left to other laws; keeping of the registers and appeals
LEFT OUT RD:1942:262 2230: order of sources: special laws first, then these rules, then those on the self-employed worker
LEFT OUT RD:1942:262 2238: reference to the rules on enterprises and on employed helpers
LEFT OUT L:2012:247 13: how the ministerial parameters are drawn up (7), conciliation and opinion of the bar council (9)
-/

namespace ItalianLaw.Civil.Professions

open ItalianLaw.Core

/-! ## Registration -/

/-- State of a professional with respect to the register that his activity requires. -/
inductive Registration where
  /-- The activity is not subject to registration in an *albo* or list. -/
  | notRequired
  | registered
  | missing
  /-- Struck off while the contract was running. -/
  | struckOffDuring
  deriving DecidableEq, Repr

/-- What the professional can sue for. -/
inductive PayClaim where
  | fee
  /-- Refund of expenses and a compensation adequate to the usefulness of the work done. -/
  | expensesAndUsefulWork
  /-- No action for the pay. On the expenses of one who was not registered the article is silent. -/
  | nothing
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2231] «Quando l'esercizio di un'attivita' professionale e' condizionato all'iscrizione in un albo o
    elenco, la prestazione eseguita da chi non e' iscritto non gli da' azione per il pagamento della retribuzione. La
    cancellazione dall'albo o elenco risolve il contratto in corso, salvo il diritto del prestatore d'opera al rimborso
    delle spese incontrate e a un compenso adeguato all'utilita' del lavoro compiuto.»
    The article denies the action. It does not say whether a client who has paid can have the money back. -/
def Registration.payClaim : Registration → PayClaim
  | .notRequired | .registered => .fee
  | .missing => .nothing
  | .struckOffDuring => .expensesAndUsefulWork

/-- Only for one struck off during the contract does the article provide a compensation for useful work. -/
theorem useful_work_needs_registration (r : Registration) :
    r.payClaim = .expensesAndUsefulWork ↔ r = .struckOffDuring := by cases r <;> decide

/-! ## The crime of practising without a licence -/

/-- Part in the unlawful practice. -/
inductive Part where
  | practised
  /-- A professional who caused others to commit the crime or directed those who took part in it. -/
  | professionalBehind
  deriving DecidableEq, Repr

structure CrimePenalty where
  /-- Imprisonment (*reclusione*), in months. -/
  minMonths : Nat
  maxMonths : Nat
  minFine : NatCents
  maxFine : NatCents
  deriving DecidableEq, Repr

/-- Penalty for the unlawful practice of a profession for which a special State licence is required; `none`: the
    profession requires none, or the practice was not unlawful.
    [RD:1930:1398 art. 348] «Chiunque abusivamente esercita una professione per la quale e' richiesta una speciale
    abilitazione dello Stato e' punito con la reclusione da sei mesi a tre anni e con la multa da euro 10.000 a euro
    50.000.», «Si applica la pena della reclusione da uno a cinque anni e della multa da euro 15.000 a euro 75.000 nei
    confronti del professionista che ha determinato altri a commettere il reato di cui al primo comma ovvero ha diretto
    l'attivita' delle persone che sono concorse nel reato medesimo»
    Not modelled: publication of the sentence, confiscation, and the ban from another profession lawfully practised. -/
def unlawfulPractice (stateLicenceRequired unlawful : Bool) (p : Part) : Option CrimePenalty :=
  if stateLicenceRequired && unlawful then
    some (match p with
      | .practised => ⟨6, 36, euros 10000, euros 50000⟩
      | .professionalBehind => ⟨12, 60, euros 15000, euros 75000⟩)
  else none

/-- The professional behind the scene is punished more heavily than the one who practises, at every limit. -/
theorem heavier_behind_the_scene (a b : CrimePenalty)
    (ha : unlawfulPractice true true .practised = some a)
    (hb : unlawfulPractice true true .professionalBehind = some b) :
    a.minMonths < b.minMonths ∧ a.maxMonths < b.maxMonths ∧ a.minFine < b.minFine ∧ a.maxFine < b.maxFine := by
  simp only [unlawfulPractice, Bool.and_self, ite_true, Option.some.injEq] at ha hb
  subst ha hb
  decide

/-! ## Performance -/

/-- Whether the professional may use substitutes and helpers, always under his own direction and responsibility.
    [RD:1942:262 art. 2232] «Il prestatore d'opera deve eseguire personalmente l'incarico assunto. Puo' tuttavia valersi,
    sotto la propria direzione e responsabilita', di sostituti e ausiliari, se la collaborazione di altri e' consentita
    dal contratto o dagli usi e non e' incompatibile con l'oggetto della prestazione.» -/
def helpersAllowed (byContract byUsage compatible : Bool) : Bool := (byContract || byUsage) && compatible

/-- No clause makes helpers lawful where the object of the service excludes them. -/
theorem incompatible_helpers (c u : Bool) : helpersAllowed c u false = false := by simp [helpersAllowed]

/-- Whether the client must advance the expenses. [RD:1942:262 art. 2234] «Il cliente, salvo diversa pattuizione, deve
    anticipare al prestatore d'opera le spese occorrenti al compimento dell'opera e corrispondere, secondo gli usi, gli
    acconti sul compenso.» For a client under L. 49/2023 a clause that puts the advance on the professional is void
    (`FairPay.Clause.void`), so `agreed` is then a clause that the law allows. -/
def clientAdvancesExpenses (agreed : Option Bool) : Bool := agreed.getD true

/-- Whether the professional may keep the things and documents received.
    [RD:1942:262 art. 2235] «non puo' ritenere le cose e i documenti ricevuti, se non per il periodo strettamente necessario
    alla tutela dei propri diritti secondo le leggi professionali» -/
def mayRetain (strictlyNecessary : Finding) : Option Bool := strictlyNecessary.decide true false

/-- Whether the professional answers for damages; `none`: no problem of special difficulty, a case that the article
    leaves to the general rules. It says nothing on clauses that limit liability.
    [RD:1942:262 art. 2236] «Se la prestazione implica la soluzione di problemi tecnici di speciale difficolta', il
    prestatore d'opera non risponde dei danni, se non in caso di dolo o di colpa grave.» -/
def answersForDamages (specialDifficulty : Finding) (fault : Fault) : Option Bool :=
  match specialDifficulty with
  | .established => some fault.atLeastGross
  | _ => none

/-- Special difficulty excuses slight fault and nothing beyond it. -/
theorem difficulty_excuses_slight_fault (f : Fault) :
    answersForDamages .established f = some false ↔ f = .none ∨ f = .slight := by cases f <;> decide

/-! ## The fee -/

inductive FeeSource where
  | agreement | tariffOrUsage
  /-- After the opinion of the professional association. -/
  | judge
  deriving DecidableEq, Repr

/-- Where the fee comes from.
    [RD:1942:262 art. 2233] «Il compenso, se non e' convenuto dalle parti e non puo' essere determinato secondo le tariffe o
    gli usi, e' determinato dal giudice, sentito il parere dell'associazione professionale a cui il professionista
    appartiene.» -/
def feeSource (validAgreement tariffOrUsage : Bool) : FeeSource :=
  if validAgreement then .agreement else if tariffOrUsage then .tariffOrUsage else .judge

/-- Whether the measure of the fee meets the law, whatever its source. The article does not say what follows if not.
    [RD:1942:262 art. 2233] «In ogni caso la misura del compenso deve essere adeguata all'importanza dell'opera e al decoro
    della professione.» -/
def feeAdequate (adequate : Finding) : Option Bool := adequate.decide true false

/-- Ways to set a lawyer's fee. -/
inductive LawyerFee where
  | gratuitous
  | byTime
  | lumpSum
  /-- By an agreement on one or more matters. -/
  | byMatters
  /-- According to the fulfilment and the times of the service. -/
  | byFulfilment
  /-- By single phases or services, or for the whole activity. -/
  | byPhases
  /-- A percentage of the value of the matter. -/
  | percentOfValue
  /-- A percentage of what the client is expected to gain. -/
  | percentOfExpectedBenefit
  /-- A percentage of what the client will actually obtain. -/
  | percentOfOutcome
  /-- All or part of the fee is a share of the thing in question or of the disputed claim. -/
  | shareOfThingOrClaim
  deriving DecidableEq, Repr

/-- Whether the way of setting the fee is permitted.
    [L:2012:247 art. 13] «L'incarico puo' essere svolto a titolo gratuito.», «La pattuizione dei compensi e' libera: e'
    ammessa la pattuizione a tempo, in misura forfetaria, per convenzione avente ad oggetto uno o piu' affari, in base
    all'assolvimento e ai tempi di erogazione della prestazione, per singole fasi o prestazioni o per l'intera attivita',
    a percentuale sul valore dell'affare o su quanto si prevede possa giovarsene», «Sono vietati i patti con i quali
    l'avvocato percepisca come compenso in tutto o in parte una quota del bene oggetto della prestazione o della ragione
    litigiosa.»
    `none` for a percentage of the outcome: the list speaks of the value and of the expected benefit, the prohibition of
    a share of the thing or claim, and the words do not say on which side it falls. The article forbids; it does not say
    what becomes of a forbidden pact. This is the way of setting the fee, not its amount: for the amount see `stands`. -/
def LawyerFee.permitted : LawyerFee → Option Bool
  | .shareOfThingOrClaim => some false
  | .percentOfOutcome => none
  | _ => some true

/-- Whether an agreement on fees between a lawyer, or a trainee licensed to practise, and the client is void for want of
    form; `none`: an unwritten agreement to work for nothing, of which the words do not speak.
    [RD:1942:262 art. 2233] «Sono nulli, se non redatti in forma scritta, i patti conclusi tra gli avvocati ed i praticanti
    abilitati con i loro clienti che stabiliscono i compensi professionali»
    The later law asks for writing only as a rule: [L:2012:247 art. 13] «Il compenso spettante al professionista e'
    pattuito di regola per iscritto all'atto del conferimento dell'incarico professionale.»
    Reading adopted: this concerns the moment of the agreement and leaves the nullity as it is; art. 2233 is in force
    with its words unchanged, and paragraph 6 of the later law still tells written fees from the others (see
    `parametersApply`). The other reading would take "as a rule" to admit oral pacts. -/
def LawyerFee.voidForForm (f : LawyerFee) (inWriting : Bool) : Option Bool :=
  if inWriting then some false else if f = .gratuitous then none else some true

/-- A lawyer's fee agreement stands when it is written and permitted. `fairPayLaw`: L. 49/2023 applies to the engagement
    (`FairPay.Engagement.covered`: banks, insurers, larger enterprises, public clients). Then writing and form are not enough
    and the amount decides, see `FairPay.FeeClause.void`: `none` here.
    [L:2023:49 art. 3] «Sono nulle le clausole che non prevedono un compenso equo e proporzionato all'opera prestata» -/
def LawyerFee.stands (f : LawyerFee) (inWriting fairPayLaw : Bool) : Option Bool :=
  match f.voidForForm inWriting, f.permitted with
  | some true, _ | _, some false => some false
  | some false, some true => if fairPayLaw then none else some true
  | _, _ => none

/-- An oral agreement on a lawyer's fee never stands; a written one falls by these rules only as a share of the thing or
    claim. -/
theorem lawyer_fee_stands (f : LawyerFee) (l : Bool) :
    f.stands false l ≠ some true ∧ (f.stands true l = some false ↔ f = .shareOfThingOrClaim) := by
  cases f <;> cases l <;> decide

/-- For a client under the law on fair pay no way of setting the fee is confirmed without looking at the amount. -/
theorem fair_pay_never_confirmed (f : LawyerFee) (w : Bool) : f.stands w true ≠ some true := by
  cases f <;> cases w <;> decide

/-- Whether the ministerial parameters set the lawyer's fee.
    [L:2012:247 art. 13] «si applicano quando all'atto dell'incarico o successivamente il compenso non sia stato determinato
    in forma scritta, in ogni caso di mancata determinazione consensuale, in caso di liquidazione giudiziale dei compensi
    e nei casi in cui la prestazione professionale e' resa nell'interesse di terzi o per prestazioni officiose previste
    dalla legge» -/
def parametersApply (writtenAgreement settledByCourt forThirdOrOfficial : Bool) : Bool :=
  !writtenAgreement || settledByCourt || forThirdOrOfficial

/-- The writing may come later than the engagement, and then it excludes the parameters between lawyer and client. -/
theorem parameters_excluded_iff (w c t : Bool) :
    parametersApply w c t = false ↔ w = true ∧ c = false ∧ t = false := by
  cases w <;> cases c <;> cases t <;> decide

/-- Whether the lawyer met his duty to inform on the cost. The article does not say what follows if he did not.
    [L:2012:247 art. 13] «e' altresi' tenuto a comunicare in forma scritta a colui che conferisce l'incarico professionale la
    prevedibile misura del costo della prestazione, distinguendo fra oneri, spese, anche forfetarie, e compenso
    professionale» -/
def estimateGiven (inWriting separatesChargesExpensesFee : Bool) : Bool := inWriting && separatesChargesExpensesFee

/-- What is due to the lawyer in all. `decreeMaximum` is the highest lump sum for expenses under the ministerial decree.
    [L:2012:247 art. 13] «Oltre al compenso per la prestazione professionale, all'avvocato e' dovuta, sia dal cliente in caso
    di determinazione contrattuale, sia in sede di liquidazione giudiziale, oltre al rimborso delle spese effettivamente
    sostenute e di tutti gli oneri e contributi eventualmente anticipati nell'interesse del cliente, una somma per il
    rimborso delle spese forfetarie, la cui misura massima e' determinata dal decreto di cui al comma 6» -/
def lawyersTotal (fee actualExpenses chargesAdvanced lumpExpenses decreeMaximum : NatCents) : NatCents :=
  fee + actualExpenses + chargesAdvanced + min lumpExpenses decreeMaximum

/-- A lawyer of a suit that the parties settled. -/
structure SettledSuit where
  /-- He entered an appearance (*avvocato costituito*). -/
  appeared : Bool
  workedInLastThreeYears : Bool
  stillUnpaid : Bool
  waivedJointLiability : Bool
  deriving DecidableEq, Repr

/-- Whether he can claim from all the parties, the opponent of his client too.
    [L:2012:247 art. 13] «Quando una controversia oggetto di procedimento giudiziale o arbitrale viene definita mediante
    accordi presi in qualsiasi forma, le parti sono solidalmente tenute al pagamento dei compensi e dei rimborsi delle
    spese a tutti gli avvocati costituiti che hanno prestato la loro attivita' professionale negli ultimi tre anni e che
    risultino ancora creditori, salvo espressa rinuncia al beneficio della solidarieta'.» -/
def SettledSuit.allPartiesLiable (s : SettledSuit) : Bool :=
  s.appeared && s.workedInLastThreeYears && s.stillUnpaid && !s.waivedJointLiability

/-! ## Withdrawal -/

inductive Withdrawing where
  | client | professional
  deriving DecidableEq, Repr

/-- Whether a party may withdraw. The article does not say whether the parties may agree otherwise.
    [RD:1942:262 art. 2237] «Il cliente puo' recedere dal contratto», «Il prestatore d'opera puo' recedere dal contratto per
    giusta causa.», «Il recesso del prestatore d'opera deve essere esercitato in modo da evitare pregiudizio al
    cliente.» -/
def mayWithdraw (w : Withdrawing) (goodCause : Finding) : Option Bool :=
  match w with
  | .client => some true
  | .professional => goodCause.decide true false

/-- What the client pays after a withdrawal; for that of the professional only if he had a good cause (`mayWithdraw`).
    `feeForWork` is the fee for the work done, `feeByUsefulResult` the one fixed
    with regard to the useful result for the client.
    [RD:1942:262 art. 2237] «rimborsando al prestatore d'opera le spese sostenute e pagando il compenso per l'opera svolta»,
    «In tal caso egli ha diritto al rimborso delle spese fatte e al compenso per l'opera svolta, da determinarsi con
    riguardo al risultato utile che ne sia derivato al cliente.» -/
def withdrawalPay (w : Withdrawing) (expenses feeForWork feeByUsefulResult : NatCents) : NatCents :=
  match w with
  | .client => expenses + feeForWork
  | .professional => expenses + feeByUsefulResult

/-- What the client of another self-employed worker pays, for comparison.
    [RD:1942:262 art. 2227] «tenendo indenne il prestatore d'opera delle spese, del lavoro eseguito e del mancato
    guadagno» -/
def withdrawalPayWorker (expenses workDone lostProfit : NatCents) : NatCents := expenses + workDone + lostProfit

/-- To leave a professional costs less than to leave another self-employed worker, by exactly the lost profit, which
    art. 2237 does not name. -/
theorem lost_profit_is_the_difference (e w u p : NatCents) :
    withdrawalPayWorker e w p = withdrawalPay .client e w u + p := rfl

end ItalianLaw.Civil.Professions
