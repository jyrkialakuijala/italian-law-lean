import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Sports work, sports agents, advertising for gambling

Text: D.Lgs. 28 February 2021, n. 36, artt. 25–38 (since 1 July 2023); D.Lgs. 28 February 2021, n. 37 (since 1 January 2023);
D.L. 12 July 2018, n. 87, art. 9.

COVERS DLGS:2021:36 25-38
COVERS DLGS:2021:37 1-15
COVERS DL:2018:87 9
LEFT OUT DLGS:2021:36 25: how the list of further tasks is approved, certification, referees and their notices, military sports groups, personal data
LEFT OUT DLGS:2021:36 26: the fund for severance pay; disciplinary sanctions of the federations
LEFT OUT DLGS:2021:36 26-bis: collective agreements to be brought to eight years; clubs' accounts
LEFT OUT DLGS:2021:36 27: work in professional sport by others than athletes, under the general articles of the title
LEFT OUT DLGS:2021:36 28: how notices and the pay register are kept, and the first months of 2023
LEFT OUT DLGS:2021:36 28-bis: refunds to the employers, military sports groups
LEFT OUT DLGS:2021:36 29: insurance of volunteers and notices on the refunds
LEFT OUT DLGS:2021:36 30: courses and titles of study, the rules on apprentices that do not apply (dismissal and the end of the period)
LEFT OUT DLGS:2021:36 31: how the federations divide the premium for training
LEFT OUT DLGS:2021:36 32, 33, 34: medical checks, safety, insurance against accidents
LEFT OUT DLGS:2021:36 35: which fund, additional rates, aid for the last months of 2023
LEFT OUT DLGS:2021:36 36: value added tax and regional tax, prizes, end-of-career indemnity; the 15 000 euros free of tax for athletes under twenty-three in professional clubs
LEFT OUT DLGS:2021:36 37, 38: administrative collaborators, and what is professional and what amateur, which the federations decide
LEFT OUT DLGS:2021:37 1, 2, 7, 11, 12, 13, 14, 15, 15-bis: aims, definitions, conduct, discipline, decrees, funding, transition, repeals
LEFT OUT DLGS:2021:37 3: lawyers, whose competences are untouched
LEFT OUT DLGS:2021:37 4: examination and foreign titles
LEFT OUT DLGS:2021:37 6: gifts to win clients; further causes in the code of ethics
LEFT OUT DLGS:2021:37 10: remuneration of the agent by the parents
LEFT OUT DL:2018:87 9: contracts running in 2018, the tax on gaming machines, who applies the fine

Sports employment is a special case of rules treated elsewhere, which give way to it: `Labour.Contracts` on fixed terms,
`Labour.Dismissal` on reasons and remedies, `Business.NonCompetition` on covenants after the contract (art. 2125 of the
Code). See `GeneralRule.applies` and `nonCompetitionAllowed`. Not modelled: D.M. 218/2025 on sports agents (register, training,
occasional activity, sanctions).
-/

namespace ItalianLaw.Labour.SportsWork

open ItalianLaw.Core

/-! ## Who is a sports worker -/

/-- Task of the person. -/
inductive Task where
  /-- [DLGS:2021:36 art. 25] «l'atleta, l'allenatore, l'istruttore, il direttore tecnico, il direttore sportivo, il preparatore
      atletico e il direttore di gara» -/
  | listed
  /-- [DLGS:2021:36 art. 25] «ogni altro tesserato», «le mansioni rientranti, sulla base dei regolamenti tecnici della singola
      disciplina sportiva, tra quelle necessarie per lo svolgimento di attivita' sportiva» -/
  | necessary (memberOfFederation : Bool)
  /-- [DLGS:2021:36 art. 25] «con esclusione delle mansioni di carattere amministrativo-gestionale» -/
  | administrative
  deriving DecidableEq, Repr

/-- [DLGS:2021:36 art. 25] «indipendentemente dal settore professionistico o dilettantistico, esercita l'attivita' sportiva verso
    un corrispettivo», «Non sono lavoratori sportivi coloro che forniscono prestazioni nell'ambito di una professione la cui
    abilitazione professionale e' rilasciata al di fuori dell'ordinamento sportivo e per il cui esercizio devono essere iscritti
    in appositi albi o elenchi tenuti dai rispettivi ordini professionali» -/
def isSportsWorker (t : Task) (paid forSportsBody outsideRegisteredProfession : Bool) : Bool :=
  paid && forSportsBody && !outsideRegisteredProfession && match t with
    | .listed => true
    | .necessary member => member
    | .administrative => false

theorem unpaid_is_no_sports_worker (t : Task) (b p : Bool) : isSportsWorker t false b p = false := by simp [isSportsWorker]

/-- Type of contract that a presumption gives. -/
inductive ContractType where
  | employment | selfEmployed | coordinated
  deriving DecidableEq, Repr

/-- Work of an athlete in a professional sector. -/
structure ProfessionalAthlete where
  mainOrPrevalentActivity : Bool
  continuous : Bool
  /-- One event, or several linked events in a short time. -/
  singleEvent : Bool
  /-- Bound by the contract to attend training. -/
  boundToTraining : Bool
  hoursPerWeek : Nat
  daysPerMonth : Nat
  daysPerYear : Nat
  deriving DecidableEq, Repr

/-- One of the signs of letters a to c. [DLGS:2021:36 art. 27] «a) l'attivita' sia svolta nell'ambito di una singola
    manifestazione sportiva o di piu' manifestazioni tra loro collegate in un breve periodo di tempo; b) lo sportivo non sia
    contrattualmente vincolato per cio' che riguarda la frequenza a sedute di preparazione o allenamento; c) la prestazione
    che e' oggetto del contratto, pur avendo carattere continuativo, non superi otto ore settimanali oppure cinque giorni
    ogni mese ovvero trenta giorni ogni anno» -/
def ProfessionalAthlete.selfEmployedSign (a : ProfessionalAthlete) : Bool :=
  a.singleEvent || !a.boundToTraining ||
    decide (a.hoursPerWeek ≤ 8) || decide (a.daysPerMonth ≤ 5) || decide (a.daysPerYear ≤ 30)

/-- `none`: the article presumes nothing, and the general rules decide. Whether the presumption can be rebutted beyond the three
    signs the article does not say. [DLGS:2021:36 art. 27] «prestato dagli atleti come attivita' principale, ovvero prevalente, e
    continuativa, si presume oggetto di contratto di lavoro subordinato. 3. Esso costituisce, tuttavia, oggetto di contratto di
    lavoro autonomo quando ricorra almeno uno dei seguenti requisiti» -/
def ProfessionalAthlete.contract (a : ProfessionalAthlete) : Option ContractType :=
  if !a.mainOrPrevalentActivity || !a.continuous then none
  else if a.selfEmployedSign then some .selfEmployed
  else some .employment

/-- An athlete who is not bound to train is self-employed, however many hours he plays. -/
theorem not_bound_to_train (a : ProfessionalAthlete) (h : a.boundToTraining = false) :
    a.contract ≠ some .employment := by
  unfold ProfessionalAthlete.contract
  have hs : a.selfEmployedSign = true := by simp [ProfessionalAthlete.selfEmployedSign, h]
  simp only [hs, ite_true]
  split <;> simp

/-- Presumed type in amateur sport, for one client; `none`: no presumption. Hours at events are not counted.
    [DLGS:2021:36 art. 28] «si presume oggetto di contratto di lavoro autonomo, nella forma della collaborazione coordinata e
    continuativa, quando ricorrono i seguenti requisiti nei confronti del medesimo committente: a) la durata delle prestazioni
    oggetto del contratto, pur avendo carattere continuativo, non supera le ventiquattro ore settimanali, escluso il tempo
    dedicato alla partecipazione a manifestazioni sportive; b) le prestazioni oggetto del contratto risultano coordinate
    sotto il profilo tecnico-sportivo» -/
def amateurContract (hoursPerWeekWithoutEvents : Nat) (coordinatedByFederationRules : Bool) : Option ContractType :=
  if hoursPerWeekWithoutEvents ≤ 24 && coordinatedByFederationRules then some .coordinated else none

theorem twenty_four_hours : amateurContract 24 true = some .coordinated ∧ amateurContract 25 true = none := by decide

/-! ## Sports employment -/

/-- Rules on employees named by art. 26. -/
inductive GeneralRule where
  /-- L. 300/1970, artt. 4 and 5: remote control, health checks by the employer. -/
  | controls
  /-- L. 604/1966, artt. 1–3 and 5–8, L. 108/1990, artt. 2, 4 and 5, L. 300/1970, art. 18: reasons, challenge and remedies. -/
  | dismissalReasonsAndRemedies
  /-- D.Lgs. 23/2015. -/
  | dismissalOfNewerStaff
  /-- L. 223/1991, art. 24. -/
  | staffCuts
  /-- Art. 2103 of the Code. -/
  | duties
  /-- D.Lgs. 81/2015, artt. 19–29. -/
  | fixedTerm
  | anyOther
  deriving DecidableEq, Repr

/-- Whether the rule applies to sports employment. [DLGS:2021:36 art. 26] «non si applicano le norme contenute negli articoli
    4, 5, e 18 della legge 20 maggio 1970, n. 300, negli articoli 1, 2, 3, 5, 6, 7, 8 della legge 15 luglio 1966, n. 604,
    negli articoli 2, 4 e 5 della legge 11 maggio 1990, n. 108, nell'articolo 24 della legge 23 luglio 1991, n. 223, e nel
    decreto legislativo 4 marzo 2015, n. 23 nell'articolo 2103 del codice civile», «Non si applicano gli articoli da 19 a 29
    del decreto legislativo 15 giugno 2015, n. 81.» [DLGS:2021:36 art. 25] «si applicano, in quanto compatibili, le norme di
    legge sui rapporti di lavoro nell'impresa»: for any other rule compatibility has to be assessed. -/
def GeneralRule.applies (r : GeneralRule) (compatible : Finding) : Option Bool :=
  match r with
  | .anyOther => compatible.decide true false
  | _ => some false

/-- Whether the term of an employment contract stands. For contracts before 1 July 2025 the maximum was in another wording,
    which is not at hand: `none`. What an excessive term becomes the article does not say.
    [DLGS:2021:36 art. 26] «un termine finale non superiore a otto anni dalla data di inizio del rapporto» -/
def termStands (signed starts ends : Date) : Option Bool :=
  if signed < ⟨2025, 7, 1⟩ then none else some (decide (ends ≤ plainExpiry starts (.years 8)))

theorem eight_years :
    termStands ⟨2026, 6, 1⟩ ⟨2026, 7, 1⟩ ⟨2034, 6, 30⟩ = some true ∧
    termStands ⟨2026, 6, 1⟩ ⟨2026, 7, 1⟩ ⟨2035, 6, 30⟩ = some false := by decide

/-- Contracts with a term may follow one another without number, interval or total: the article only says that they may.
    [DLGS:2021:36 art. 26] «E' ammessa la successione di contratti a tempo determinato fra gli stessi soggetti.» -/
def anotherTermAllowed : Bool := true

/-- Whether the contract may be passed to another club before its end. [DLGS:2021:36 art. 26] «purche' vi consenta l'altra
    parte e siano osservate le modalita' fissate dalle Federazioni Sportive Nazionali» -/
def assignmentAllowed (beforeEnd otherPartyConsents federationRulesObserved : Bool) : Bool :=
  beforeEnd && otherPartyConsents && federationRulesObserved

/-- Whether an arbitration clause has the contents asked for. [DLGS:2021:36 art. 26] «dovra' contenere la nomina degli
    arbitri oppure stabilire il numero degli arbitri e il modo in cui questi dovranno essere nominati» -/
def arbitrationClauseComplete (namesArbitrators statesNumber statesWayOfAppointment : Bool) : Bool :=
  namesArbitrators || (statesNumber && statesWayOfAppointment)

/-- Whether a clause may bind the athlete's work after the end of the contract, whatever its pay, length and place, agreed at
    the start or later. The article forbids it, without the word void. It is written for
    contracts of employment; for other sports contracts it says nothing. [DLGS:2021:36 art. 26] «Il contratto non puo'
    contenere clausole di non concorrenza o, comunque, limitative della liberta' professionale dello sportivo per il periodo
    successivo alla cessazione del contratto stesso ne' puo' essere integrato, durante lo svolgimento del rapporto, con tali
    pattuizioni.» A pact made after the end is not named: `none`. -/
def nonCompetitionAllowed (agreedAfterTheEnd : Bool) : Option Bool := if agreedAfterTheEnd then none else some false

/-- Effect of a contract. -/
inductive Effect where
  | void
  /-- Without effect because approval, or deposit in time, is missing. Whether it can still be had the text does not say. -/
  | ineffective
  | effective
  deriving DecidableEq, Repr

/-- A contract between a club and an athlete in a professional sector. [DLGS:2021:36 art. 27] «con la stipulazione di un
    contratto in forma scritta, a pena di nullita'», «L'approvazione secondo le regole stabilite dalla Federazione sportiva
    nazionale o dalla Disciplina sportiva associata e' condizione di efficacia del contratto.» -/
def professionalContract (written approved : Bool) : Effect :=
  if !written then .void else if approved then .effective else .ineffective

theorem approval_does_not_heal_form (a : Bool) : professionalContract false a = .void := rfl

/-- Last day for the club to deposit the contract, with all others between the parties, on image rights too. Being late is
    not among the causes of nullity. [DLGS:2021:36 art. 27] «entro 7 giorni dalla stipulazione», «ivi compresi quelli che
    abbiano ad oggetto diritti di immagine o promo-pubblicitari» -/
def depositBy (signed : Date) : Date := plainExpiry signed (.days 7)

/-- Which text governs a point of the contract. [DLGS:2021:36 art. 27] «Le eventuali clausole contenenti deroghe peggiorative sono
    sostituite di diritto da quelle del contratto tipo.» -/
inductive Governing where
  | clause | standardContract
  deriving DecidableEq, Repr

def governing (worseForAthlete : Bool) : Governing := if worseForAthlete then .standardContract else .clause

/-- [DLGS:2021:36 art. 27] «Nel contratto individuale deve essere prevista la clausola contenente l'obbligo dello sportivo al
    rispetto delle istruzioni tecniche e delle prescrizioni impartite per il conseguimento degli scopi agonistici.» -/
def technicalInstructionsClauseRequired : Bool := true

/-! ## Volunteers, public employees, young athletes -/

/-- Whether the arrangement with a volunteer is within the act: no pay, flat refunds within 400 euros a month, no paid
    relation with the same body. `refundAdmitted`: the refund is for a recognized event, and the federation or like body has
    resolved that such expenses and activities may be refunded in this way. [DLGS:2021:36 art. 29] «non sono retribuite in alcun modo, nemmeno dal beneficiario», «nel
    limite complessivo di 400 euro mensili, in occasione di manifestazioni ed eventi sportivi riconosciuti», «purche' questi
    ultimi individuino, con proprie deliberazioni, le tipologie di spese e le attivita' di volontariato per le quali e' ammessa
    questa modalita' di rimborso», «sono incompatibili con qualsiasi forma di rapporto di lavoro subordinato o
    autonomo e con ogni altro rapporto di lavoro retribuito con l'ente di cui il volontario e' socio o associato o tramite il
    quale svolge la propria attivita' sportiva» -/
def volunteerRegular (pay monthlyRefund : Nat) (refundAdmitted paidRelationWithBody : Bool) : Prop :=
  pay = 0 ∧ (monthlyRefund = 0 ∨ monthlyRefund ≤ euros 400 ∧ refundAdmitted = true) ∧ paidRelationWithBody = false

instance (p r : Nat) (a b : Bool) : Decidable (volunteerRegular p r a b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- What a public employee needs for sports work; amounts in cents a year. The text speaks of a notice for volunteers and of
    an authorization above 5 000 euros; for paid work up to that sum it says neither. -/
inductive PublicEmployeeDuty where
  | notice | authorization | notStated
  deriving DecidableEq, Repr

/-- [DLGS:2021:36 art. 25] «possono prestare in qualita' di volontari la propria attivita'», «fuori dall'orario di lavoro,
    fatti salvi gli obblighi di servizio, previa comunicazione all'amministrazione di appartenenza», «un corrispettivo
    superiore all'importo complessivo di euro 5.000 annui, la stessa puo' essere svolta solo previa autorizzazione
    dell'amministrazione di appartenenza» -/
def publicEmployeeDuty (yearlyPay : Nat) : PublicEmployeeDuty :=
  if yearlyPay = 0 then .notice else if euros 5000 < yearlyPay then .authorization else .notStated

/-- Whether the authorization is held on `day`; `answer`: what the office answered in time. Silence is consent.
    [DLGS:2021:36 art. 25] «entro trenta giorni dalla ricezione della richiesta», «l'autorizzazione e' da ritenersi in ogni
    caso accordata» -/
def authorized (received day : Date) (answer : Option Bool) : Bool :=
  match answer with
  | some granted => granted
  | none => decide (plainExpiry received (.days 30) < day)

theorem silence_is_consent :
    authorized ⟨2026, 9, 1⟩ ⟨2026, 10, 1⟩ none = false ∧ authorized ⟨2026, 9, 1⟩ ⟨2026, 10, 2⟩ none = true := by decide

/-- Whether a bond of the athlete to the club beyond the contract (*vincolo sportivo*) stands. `byFederation`: the federation
    provides for it. [DLGS:2021:36 art. 31] «Decorsi i termini di cui al primo e al secondo periodo del presente comma, il
    vincolo sportivo si intende abolito.» [DL:2023:75 art. 41] «non si applica agli atleti che non hanno rapporti di lavoro
    di natura professionistica, per i quali le federazioni sportive nazionali e le discipline sportive associate possono
    prevedere un tesseramento soggetto a vincolo per una durata massima di due anni». For days after 1 July 2025, when the
    last of the two terms had passed. -/
def bondStands (professionalRelation byFederation : Bool) (months : Nat) : Bool :=
  !professionalRelation && byFederation && decide (months ≤ 24)

theorem professional_never_bound (b : Bool) (m : Nat) : bondStands true b m = false := by cases b <;> rfl

/-- Least age for an apprenticeship in sport; `towardsTitle` is the one toward a school or vocational title of art. 43 of
    D.Lgs. 81/2015, not the higher one of art. 45, on whose age this act is silent. [DLGS:2021:36 art. 30] «e' fissato a 14 anni»; for a professional club and a
    vocational apprenticeship «il limite minimo di eta' e' fissato a 15 anni, fermo il limite massimo dei 23 anni» -/
inductive Apprenticeship where
  | towardsTitle | vocationalInProfessionalClub
  deriving DecidableEq, Repr

/-- `none`: the text gives no more than the least age, or the apprentice is twenty-three and the words do not say whether the
    birthday closes the age. For the highest age of the first type see art. 43 of D.Lgs. 81/2015. -/
def Apprenticeship.ageStands (a : Apprenticeship) (age : Nat) : Option Bool :=
  match a with
  | .towardsTitle => if age < 14 then some false else none
  | .vocationalInProfessionalClub =>
      if age < 15 || 23 < age then some false else if age = 23 then none else some true

/-- Whether an apprenticeship toward a title goes on after its period if nobody gives notice; in ordinary employment it would.
    [DLGS:2021:36 art. 30] «Al termine del periodo di apprendistato, fissato nel contratto, quest'ultimo si risolve
    automaticamente.» -/
def continuesWithoutNotice : Bool := false

/-- Days off that the employer of a paralympic athlete of the highest level must allow. [DLGS:2021:36 art. 28-bis] «nei
    limiti di novanta giorni l'anno e di massimo trenta giorni continuativi» -/
def paralympicLeaveDue (daysThisYear inARow : Nat) : Bool := decide (daysThisYear ≤ 90) && decide (inARow ≤ 30)

/-! ## Contributions and tax in amateur sport -/

/-- Pension contributions in cents for an amateur sports worker who is not an employee; the additional rates and the share of
    each party are not modelled, nor flat refunds to a volunteer, which count towards the 5 000 euros (art. 29). The text gives no rounding: the mode is the caller's.
    [DLGS:2021:36 art. 35] «in misura pari al 24 per cento», «nella misura pari al 25 per cento», «sono calcolate sulla parte
    di compenso eccedente i primi 5.000,00 euro annui», «Fino al 31 dicembre 2027 la contribuzione al fondo di cui ai commi
    6, 7 e 8 e' dovuta nei limiti del 50 per cento dell'imponibile contributivo.» -/
def pensionContribution (yearlyPay : Nat) (insuredElsewhere : Bool) (paidOn : Date) (mode : RoundingMode) : Nat :=
  let base := yearlyPay - euros 5000
  let rate := if insuredElsewhere then 24 else 25
  divRound (base * rate) (if paidOn ≤ ⟨2027, 12, 31⟩ then 200 else 100) mode

theorem contribution_example :
    pensionContribution (euros 13000) false ⟨2026, 9, 30⟩ .floor = euros 1000 ∧
    pensionContribution (euros 13000) false ⟨2028, 9, 30⟩ .floor = euros 2000 ∧
    pensionContribution (euros 5000) false ⟨2026, 9, 30⟩ .floor = 0 := by decide

/-- Part of the yearly pay that counts for income tax, flat refunds to a volunteer included in the sum.
    [DLGS:2021:36 art. 36] «non costituiscono base imponibile ai fini fiscali fino all'importo complessivo annuo di euro 15.000,00»
    [DLGS:2021:36 art. 29] «Detti rimborsi concorrono al superamento dei limiti di non imponibilita'» -/
def taxablePay (yearlyPay yearlyRefunds : Nat) : Nat := yearlyPay - (euros 15000 - min (euros 15000) yearlyRefunds)

theorem fifteen_thousand_free : taxablePay (euros 15000) 0 = 0 ∧ taxablePay (euros 16000) 0 = euros 1000 := by decide

/-- Whether a pay slip must be given. [DLGS:2021:36 art. 28] «Nel caso in cui il compenso annuale non superi l'importo di
    euro 15.000,00, non vi e' obbligo di emissione del relativo prospetto paga.» -/
def paySlipDue (yearlyPay : Nat) : Bool := decide (euros 15000 < yearlyPay)

/-! ## Mandate to a sports agent -/

/-- Whom the agent assists under one mandate. [DLGS:2021:37 art. 5] «non piu' di due soggetti da lui assistiti», «L'agente
    sportivo assiste unicamente il lavoratore sportivo e una tra la societa' sportiva cessionaria e la societa' sportiva
    cedente, ovvero il lavoratore sportivo e la societa' sportiva in vista del rinnovo del contratto di lavoro
    professionistico o per apportare integrazioni o modificazioni allo stesso» -/
inductive Assisted where
  | workerAlone | workerAndBuyer | workerAndSeller | workerAndOwnClubForRenewal
  | clubAlone
  | buyerAndSeller
  | threeOrMore
  deriving DecidableEq, Repr

/-- `none`: for a club alone the paragraph has no clear answer, since the limits are given for the case of two. -/
def Assisted.allowed : Assisted → Option Bool
  | .workerAlone | .workerAndBuyer | .workerAndSeller | .workerAndOwnClubForRenewal => some true
  | .clubAlone => none
  | .buyerAndSeller | .threeOrMore => some false

/-- A mandate. -/
structure Mandate where
  written : Bool
  /-- [DLGS:2021:37 art. 5] «a) le generalita' complete delle parti contraenti; b) l'oggetto del contratto; c) la data di
      stipulazione del contratto; d) il compenso dovuto all'agente sportivo, nonche' le modalita' e le condizioni di
      pagamento, conformemente a quanto previsto dall'articolo 8; e) la sottoscrizione delle parti del contratto» -/
  elementsComplete : Bool
  agentRegistered : Bool
  /-- One of the bars of art. 6 at the time of the contract. -/
  agentBarred : Bool
  workerAge : Nat
  /-- One of the parents, or the guardian, has signed. -/
  guardianSigned : Bool
  assisted : Assisted
  signed : Date
  /-- Deposited by the agent with the federation. -/
  deposited : Option Date

/-- Whether a mandate is void by a rule that says so. [DLGS:2021:37 art. 5] «deve, a pena di nullita', essere redatto in
    forma scritta e contenere i seguenti elementi», «E' nullo il contratto di mandato sportivo stipulato da un soggetto non
    iscritto al Registro nazionale degli agenti sportivi o che si trovi in una delle situazioni di incompatibilita' o di
    conflitto d'interessi di cui all'articolo 6.» [DLGS:2021:37 art. 10] «deve essere sottoscritto, a pena di nullita', da
    uno degli esercenti la responsabilita' genitoriale o dall'esercente la tutela o la curatela legale» -/
def Mandate.void (m : Mandate) : Bool :=
  !m.written || !m.elementsComplete || !m.agentRegistered || m.agentBarred || (decide (m.workerAge < 18) && !m.guardianSigned)

/-- Effect of the mandate. `none`: a rule is broken whose consequence the act does not state, namely the parties who may be
    assisted, or the age of fourteen. A deposit after the twentieth day is treated like none.
    What a breach of the rules on language is worth (`languageObserved`) the act does not say either; it is not looked at here.
    [DLGS:2021:37 art. 5] «a pena di inefficacia, entro venti giorni dalla data della sua stipulazione»
    [DLGS:2021:37 art. 10] «a partire dal compimento del quattordicesimo anno di eta'» -/
def Mandate.effect (m : Mandate) : Option Effect :=
  if m.void then some .void
  else if m.workerAge < 14 || m.assisted.allowed != some true then none
  else match m.deposited with
    | some d => if d ≤ plainExpiry m.signed (.days 20) then some .effective else some .ineffective
    | none => some .ineffective

/-- No signature of a parent and no deposit heals the lack of registration. -/
theorem unregistered_agent (m : Mandate) (h : m.agentRegistered = false) : m.effect = some .void := by
  simp [Mandate.effect, Mandate.void, h]

theorem twenty_days :
    (Mandate.mk true true true false 25 false .workerAlone ⟨2026, 6, 1⟩ (some ⟨2026, 6, 21⟩)).effect = some .effective ∧
    (Mandate.mk true true true false 25 false .workerAlone ⟨2026, 6, 1⟩ (some ⟨2026, 6, 22⟩)).effect = some .ineffective ∧
    (Mandate.mk true true true false 17 false .workerAlone ⟨2026, 6, 1⟩ (some ⟨2026, 6, 2⟩)).effect = some .void := by decide

/-- Length of a mandate in months; `none`: no term agreed. [DLGS:2021:37 art. 5] «un termine di durata non superiore a due
    anni. Nel caso di apposizione di un termine superiore o di mancata indicazione del termine, la durata del contratto e' da
    intendersi automaticamente pari a due anni.» -/
def mandateMonths : Option Nat → Nat
  | none => 24
  | some m => min 24 m

/-- FINDING: a mandate with no term is not weaker than one with a term: it gives the agent the longest time that can be agreed. -/
theorem no_term_is_longest (t : Option Nat) : mandateMonths t ≤ mandateMonths none := by
  cases t with
  | none => exact Nat.le_refl _
  | some m => exact Nat.min_le_left _ _

/-- Whether a clause of a mandate stands. -/
inductive MandateClause where
  | tacitRenewal | exclusive
  deriving DecidableEq, Repr

/-- [DLGS:2021:37 art. 5] «Sono nulle le clausole di tacito rinnovo del contratto.», «puo' contenere una clausola di
    esclusiva in favore dell'agente sportivo, in assenza della quale si intende a titolo non esclusivo» -/
def MandateClause.stands : MandateClause → Bool
  | .tacitRenewal => false
  | .exclusive => true

/-- Day on which a mandate ends if the agent comes under a bar while it runs: not at once, but with the season.
    [DLGS:2021:37 art. 5] «determina la risoluzione del contratto di mandato sportivo al termine della stagione sportiva in
    corso al momento della sopraggiunta incompatibilita'» -/
def endsAfterBar (agreedEnd seasonEnd : Date) : Date := Date.min agreedEnd seasonEnd

/-- Bars of art. 6. -/
inductive Bar where
  /-- [DLGS:2021:37 art. 6] «i dipendenti delle amministrazioni pubbliche», «i titolari di incarichi elettivi o di
      rappresentanza in partiti politici o in organizzazioni sindacali» (letters a to c) -/
  | publicOrPoliticalOffice
  /-- [DLGS:2021:37 art. 6] «d) i lavoratori sportivi; e) gli atleti tesserati alla Federazione Sportiva Nazionale presso la
      quale abbiano conseguito il titolo abilitativo» -/
  | workerOrAthlete
  /-- [DLGS:2021:37 art. 6] «cariche sociali o associative, incarichi dirigenziali o tecnico-sportivi», «un'influenza sulle
      Associazioni o Societa' Sportive» (letters f and g) -/
  | postOrInfluenceInSport
  deriving DecidableEq, Repr

/-- Last day of the bar after the position has ended on `ended`; `none`: for the first group the text gives no time after the
    end. [DLGS:2021:37 art. 6] «cessa al termine della stagione sportiva nella quale il soggetto abbia concluso l'attivita'
    sportiva», «viene meno decorsi sei mesi dalla data della cessazione» -/
def Bar.lastDay (b : Bar) (ended seasonEnd : Date) : Option Date :=
  match b with
  | .publicOrPoliticalOffice => none
  | .workerOrAthlete => some seasonEnd
  | .postOrInfluenceInSport => some (plainExpiry ended (.months 6))

/-- Whether an agent may deal with a club in which a relative has shares or a post. [DLGS:2021:37 art. 6] «in cui il coniuge
    o un parente o affine entro il secondo grado dell'agente detengano partecipazioni anche indirettamente, ricoprano cariche
    sociali o associative, incarichi dirigenziali o tecnico-sportivi» -/
def mayDealWithClub (spouseInvolved : Bool) (relativeDegree : Option Nat) : Bool :=
  !spouseInvolved && match relativeDegree with
    | none => true
    | some d => decide (2 < d)

/-- Agent's pay. -/
structure AgentPay where
  /-- Flat, or a percentage of the transfer or of the gross pay in the contract made with the agent's help. -/
  flatOrPercentage : Bool
  traceable : Bool
  /-- Paid by a party to the mandate. -/
  paidByMandator : Bool
  /-- Paid by the club for the worker, authorized after the sports contract was made. -/
  authorizedClubAfterContract : Bool
  /-- Asked of a worker under eighteen. -/
  fromMinor : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2021:37 art. 8] «in misura forfettaria o in termini percentuali sul valore della transazione», «sulla retribuzione
    lorda complessiva», «mediante modalita' di pagamento tracciabile», «esclusivamente dal soggetto o dai soggetti che hanno
    stipulato il contratto di mandato», «dopo la conclusione del contratto di lavoro sportivo, puo' autorizzare la Societa' o
    Associazione Sportiva datrice di lavoro a provvedere direttamente, per suo conto» [DLGS:2021:37 art. 10] «Nessun
    pagamento, utilita' o beneficio e' dovuto all'agente sportivo da parte del minore» -/
def AgentPay.regular (p : AgentPay) : Bool :=
  p.flatOrPercentage && p.traceable && (p.paidByMandator || p.authorizedClubAfterContract) && !p.fromMinor

/-- Whether a mandate may be made in a language, the Italian original deposited or not. [DLGS:2021:37 art. 5] «in lingua
    italiana o, in subordine, in una lingua di uno dei Paesi dell'Unione europea. In tale seconda ipotesi, le parti
    depositano presso la Federazione Sportiva Nazionale anche un originale del contratto in lingua italiana». For a minor:
    [DLGS:2021:37 art. 10] «anche nella lingua di nazionalita' del minore». -/
def languageObserved (italian otherEuLanguage italianOriginalDeposited minor inMinorsLanguage : Bool) : Bool :=
  (italian || (otherEuLanguage && italianOriginalDeposited)) && (!minor || inMinorsLanguage)

/-- Whether a company of agents may be registered. [DLGS:2021:37 art. 9] «la maggioranza assoluta delle quote della societa'
    deve essere detenuta da soggetti iscritti nel Registro», «la rappresentanza e i poteri di gestione della societa' devono
    essere conferiti a soggetti iscritti nel Registro», «i soci non devono possedere, in via diretta o mediata, quote di
    partecipazione in altre societa' di agenti sportivi», «l'oggetto sociale deve essere costituito dalle attivita' di cui
    all'articolo 3» -/
def agentCompanyAdmitted (registeredShares allShares : Nat) (managersRegistered objectFits sharesInOthers : Bool) : Bool :=
  decide (allShares < 2 * registeredShares) && managersRegistered && objectFits && !sharesInOthers

/-- Whether a person may enter the ordinary register after the examination; `none` for citizens of other countries, whom a
    decree admits under conditions of its own (para. 6). Agents qualified in another member state have a section of their own. [DLGS:2021:37 art. 4] «il cittadino italiano o di altro Stato membro dell'Unione
    europea, nel pieno godimento dei diritti civili, che non abbia riportato condanne penali per delitti non colposi
    nell'ultimo quinquennio, in possesso del diploma di istruzione secondaria di secondo grado o equipollente, e che abbia
    validamente superato un esame di abilitazione» -/
def registerAdmits (euCitizen fullCivilRights convictedLastFiveYears diploma examination : Bool) : Option Bool :=
  if euCitizen then some (fullCivilRights && !convictedLastFiveYears && diploma && examination) else none

/-! ## Advertising for gambling -/

/-- What is advertised. -/
inductive Advertised where
  | gamesWithMoneyPrizes
  /-- [DL:2018:87 art. 9] «le lotterie nazionali a estrazione differita», «le manifestazioni di sorte locali», «i loghi sul
      gioco sicuro e responsabile dell'Agenzia delle dogane e dei monopoli» -/
  | deferredNationalLottery | localLottery | safeGamingLogo
  | somethingElse
  deriving DecidableEq, Repr

/-- Whether advertising or a sponsorship is forbidden; for days from 1 January 2019, since when sponsorships are too. The
    article forbids and fines; what a contract of sponsorship against the ban is worth it does not say.
    [DL:2018:87 art. 9] «e' vietata qualsiasi forma di pubblicita', anche indiretta, relativa a giochi o scommesse con
    vincite di denaro nonche' al gioco d'azzardo, comunque effettuata e su qualunque mezzo, incluse le manifestazioni
    sportive», «si applica anche alle sponsorizzazioni di eventi», «Sono esclusi dal divieto di cui al presente comma» -/
def Advertised.forbidden : Advertised → Bool
  | .gamesWithMoneyPrizes => true
  | _ => false

/-- Fine in cents for one breach, on the client, the owner of the medium and the organizer alike; the text gives no rounding,
    and a part of a cent is left out. [DL:2018:87 art. 9] «a carico del committente, del proprietario del mezzo o del sito di
    diffusione o di destinazione e dell'organizzatore della manifestazione, evento o attivita'», «pari al 20 per cento del
    valore della sponsorizzazione o della pubblicita'» -/
def usualFine (value : Nat) : Nat := max (applyBpsFloor value 2000) (euros 50000)

/-- Whether a fine is lawful. Since the judgment noted under the article it may be below 50 000 euros if that sum is
    manifestly out of proportion. Reading adopted: below the least sum, but not below a fifth of the value, since only the
    least sum was struck at. [DL:2018:87 art. 9] «salva la possibilita' di applicare un importo minore, in caso di manifesta
    sproporzione» -/
def fineLawful (value fine : Nat) (manifestDisproportion : Finding) : Option Bool :=
  if fine = usualFine value then some true
  else if fine < usualFine value ∧ applyBpsFloor value 2000 ≤ fine then manifestDisproportion.decide true false
  else some false

/-- The least sum counts for contracts of less than 250 000 euros. -/
theorem fine_examples :
    usualFine (euros 100000) = euros 50000 ∧ usualFine (euros 250000) = euros 50000 ∧ usualFine (euros 1000000) = euros 200000 ∧
    fineLawful (euros 100000) (euros 20000) .established = some true ∧
    fineLawful (euros 100000) (euros 20000) .denied = some false := by decide

end ItalianLaw.Labour.SportsWork
