import ItalianLaw.Labour.Contracts
import ItalianLaw.Labour.WorkingTime
import ItalianLaw.Core.OpenTexture

/-!
# Part time, and fixed terms with rules of their own

Part-time employment: form, extra hours, elastic clauses, change from full time to part time and back, equal treatment, and what
follows when something is missing (D.Lgs. 15 June 2015, n. 81, artt. 4–12). Then the time limits and the indemnity for a fixed term
(art. 28) and the contracts for a fixed term that the general rules leave out (art. 29), among them those of executives.

COVERS DLGS:2015:81 4-12, 28, 29
LEFT OUT DLGS:2015:81 8: information of the staff on part-time hirings, and that requests of full-time staff be considered (para. 8)
LEFT OUT DLGS:2015:81 11: bases of social contributions, family allowances, insurance and pension; nothing on the agreement
LEFT OUT DLGS:2015:81 29: extension until 2023 of contracts made in 2019 by opera foundations, and recovery of damages from their managers
LEFT OUT L:1966:604 6: the sixty days for the action after a conciliation or arbitration was refused or failed
LEFT OUT DL:2018:87 1: the other changes of 2018, written into the articles used here and in Labour/Contracts
LEFT OUT DLGS:2001:165 36: when public bodies may hire for a fixed term, and their reports; only para. 5 on the consequences is used
LEFT OUT DLGS:2015:81 19, 21: general rules on the fixed term are in Labour/Contracts; here only which of them opera staff escape

Hours are whole minutes, as in `Labour.WorkingTime`, whose normal week of forty hours and overtime are used here. The general rules
on the fixed term (duration, extensions, quota, indemnity) are in `Labour.Contracts`; its `supplementaryLawful` is the case without
a collective rule of `Extra.lawful` below. Collective agreements are those of art. 51 of the decree; for public administrations those
made by ARAN. A company-level or territorial agreement under art. 8 of D.L. 138/2011 may set aside, within its limits, the rules stated here on part time and
fixed terms: see
`Labour.UnionRights`, `CompanyAgreement.bindsAll`.
-/

namespace ItalianLaw.Labour.PartTime

open ItalianLaw.Core

/-! ## Form and contents -/

/-- Normal week in minutes. [DLGS:2003:66 art. 3] «L'orario normale di lavoro e' fissato in 40 ore settimanali. 2. I contratti collettivi di
    lavoro possono stabilire, ai fini contrattuali, una durata minore» Reading adopted: where the decree on part time refers to the normal
    hours of that article, it means the shorter week of a collective agreement too; the other reading is always forty hours.
    Not modelled: the average that an agreement may take over up to a year. -/
def normalWeek (collectiveMinutes : Option Nat) : Nat :=
  min (60 * WorkingTime.normalWeek) (collectiveMinutes.getD (60 * WorkingTime.normalWeek))

/-- Whether an agreed week is part time. The decree sets no least number of hours. [DLGS:2015:81 art. 4] «Nel rapporto di lavoro subordinato,
    anche a tempo determinato, l'assunzione puo' avvenire a tempo pieno, ai sensi dell'articolo 3 del decreto legislativo 8 aprile 2003,
    n. 66, o a tempo parziale.» -/
def isPartTime (collectiveMinutes : Option Nat) (agreed : Nat) : Prop := agreed < normalWeek collectiveMinutes

instance (c : Option Nat) (a : Nat) : Decidable (isPartTime c a) := inferInstanceAs (Decidable (_ < _))

/-- A part-time contract. -/
structure Contract where
  /-- Concluded in writing. -/
  written : Bool
  /-- Whether it is proven that part time was agreed. [DLGS:2015:81 art. 5] «Il contratto di lavoro a tempo parziale e' stipulato in forma
      scritta ai fini della prova.» Which proof is enough without a writing the decree does not say. -/
  proven : Finding
  /-- [DLGS:2015:81 art. 5] «puntuale indicazione della durata della prestazione lavorativa» -/
  statesDuration : Bool
  /-- [DLGS:2015:81 art. 5] «della collocazione temporale dell'orario con riferimento al giorno, alla settimana, al mese e all'anno» -/
  statesTimes : Bool
  /-- Work in shifts, and the contract refers to planned shifts. -/
  refersToShifts : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2015:81 art. 5] «Quando l'organizzazione del lavoro e' articolata in turni, l'indicazione di cui al comma 2 puo' avvenire anche mediante
    rinvio a turni programmati di lavoro articolati su fasce orarie prestabilite.» Reading adopted: planned shifts can also state the
    duration, since the reference takes the place of the whole indication of paragraph 2; the other reading is that they state only the times. -/
def Contract.complete (c : Contract) : Bool := c.refersToShifts || (c.statesDuration && c.statesTimes)

/-- What the worker can obtain from the court. -/
inductive Outcome where
  /-- The contract stands as part time. -/
  | partTime
  /-- Full time, because part time is not proven. -/
  | fullTime
  /-- Full time from the ruling on, and damages for the time before. -/
  | fullTimeFromRuling
  /-- Part time; the court fixes the hours of the day, and damages for the time before. -/
  | courtFixesTimes
  deriving DecidableEq, Repr

/-- [DLGS:2015:81 art. 10] «In difetto di prova in ordine alla stipulazione a tempo parziale del contratto di lavoro, su domanda del lavoratore e'
    dichiarata la sussistenza fra le parti di un rapporto di lavoro a tempo pieno, fermo restando, per il periodo antecedente alla data della
    pronuncia giudiziale, il diritto alla retribuzione ed al versamento dei contributi previdenziali dovuti per le prestazioni effettivamente
    rese.» «Qualora nel contratto scritto non sia determinata la durata della prestazione lavorativa, su domanda del lavoratore e' dichiarata la
    sussistenza di un rapporto di lavoro a tempo pieno a partire dalla pronuncia. Qualora l'omissione riguardi la sola collocazione temporale
    dell'orario, il giudice determina le modalita' temporali di svolgimento della prestazione lavorativa a tempo parziale»
    `none` while the proof is unassessed; for an oral contract, proven otherwise, that leaves the duration or the times open, since paragraph 2
    speaks of the written one; and for a public administration, to which art. 10 does not apply. The words on the request of the worker are
    not repeated for the times of work; reading adopted: there too somebody has to ask, and it is the worker:
    [DLGS:2015:81 art. 12] «con esclusione di quelle contenute negli articoli 6, commi 2 e 6, e 10, e, comunque, fermo restando quanto previsto da
    disposizioni speciali in materia» -/
def Contract.outcome (publicEmployer workerAsks : Bool) (c : Contract) : Option Outcome :=
  if publicEmployer then none
  else if !workerAsks then some .partTime
  else match c.proven with
    | .unassessed => none
    | .denied => some .fullTime
    | .established =>
        if c.complete then some .partTime
        else if !c.written then none
        else some (if c.statesDuration then .courtFixesTimes else .fullTimeFromRuling)

/-- Whether damages are due besides the pay for the work done. [DLGS:2015:81 art. 10] «Per il periodo antecedente alla pronuncia, il lavoratore ha in
    entrambi i casi diritto, in aggiunta alla retribuzione dovuta per le prestazioni effettivamente rese, a un'ulteriore somma a titolo di
    risarcimento del danno.» The two cases are those of paragraph 2; the article gives no amount. -/
def Outcome.damages : Outcome → Bool
  | .fullTimeFromRuling | .courtFixesTimes => true
  | .partTime | .fullTime => false

/-- An oral part-time contract that can be proven is no full-time contract: writing serves the proof only. -/
theorem proven_and_complete_stands (a : Bool) (c : Contract) (hp : c.proven = .established) (hc : c.complete = true) :
    c.outcome false a = some .partTime := by
  cases a <;> simp [Contract.outcome, hp, hc]

/-- Only the worker can bring about full time. -/
theorem nothing_without_request (c : Contract) : c.outcome false false = some .partTime := by simp [Contract.outcome]

/-- FINDING: damages are promised to the worker whose contract is incomplete, not to the one whose part time cannot be proven at all. He is
    declared full time, but for the time before the ruling the article gives him only the pay and the contributions for the work done. -/
theorem no_damages_without_proof (c : Contract) (h : c.proven = .denied) :
    (c.outcome false true).map Outcome.damages = some false := by
  simp [Contract.outcome, h, Outcome.damages]

/-! ## Supplementary hours -/

/-- Work asked for beyond the agreed hours, in minutes a week. Hours beyond those agreed for a day or a month are supplementary too, but are
    not modelled. -/
structure Extra where
  normal : Nat
  agreed : Nat
  extra : Nat
  deriving DecidableEq, Repr

/-- What the collective agreement applied to the relation says on supplementary hours. -/
inductive CollectiveRule where
  | silent
  /-- It regulates them; `most`: its limit in minutes a week, if it has one. -/
  | regulates (most : Option Nat)
  deriving DecidableEq, Repr

/-- Whether the employer may ask for the hours. Without a collective rule a public administration has no limit in per cent, since that
    paragraph does not apply to it; what else limits it the decree does not say.
    [DLGS:2015:81 art. 6] «Nel rispetto di quanto previsto dai contratti collettivi, il datore di lavoro ha la facolta' di richiedere, entro i limiti
    dell'orario normale di lavoro di cui all'articolo 3 del decreto legislativo n. 66 del 2003, lo svolgimento di prestazioni supplementari»
    and «Nel caso in cui il contratto collettivo applicato al rapporto di lavoro non disciplini il lavoro supplementare, il datore di lavoro
    puo' richiedere al lavoratore lo svolgimento di prestazioni di lavoro supplementare in misura non superiore al 25 per cento delle ore di
    lavoro settimanali concordate.» For public bodies: [DLGS:2015:81 art. 12] «con esclusione di quelle contenute negli articoli 6, commi 2 e 6» -/
def Extra.lawful (publicEmployer : Bool) (rule : CollectiveRule) (e : Extra) : Prop :=
  e.agreed + e.extra ≤ e.normal ∧
  match rule with
  | .regulates most => e.extra ≤ most.getD e.normal
  | .silent => publicEmployer = true ∨ 4 * e.extra ≤ e.agreed

instance (p : Bool) (r : CollectiveRule) (e : Extra) : Decidable (e.lawful p r) := by
  unfold Extra.lawful; cases r <;> infer_instance

/-- With a normal week of forty hours and no collective rule this is the rule of `Contracts.supplementaryLawful`, there in quarters of an
    hour. -/
theorem agrees_with_contracts (agreed extra : Nat) :
    Extra.lawful false .silent ⟨normalWeek none, 15 * agreed, 15 * extra⟩ ↔ Contracts.supplementaryLawful agreed extra := by
  simp only [Extra.lawful, Contracts.supplementaryLawful, normalWeek, WorkingTime.normalWeek, Option.getD_none, Nat.min_self,
    Bool.false_eq_true, false_or]
  omega

/-- The quarter is what binds up to four fifths of the normal week, the normal week beyond. -/
theorem quarter_binds_up_to_four_fifths (n a x : Nat) (h : 5 * a ≤ 4 * n) :
    Extra.lawful false .silent ⟨n, a, x⟩ ↔ 4 * x ≤ a := by
  simp only [Extra.lawful, Bool.false_eq_true, false_or]; omega

/-- A shorter normal week in the collective agreement leaves less room. -/
theorem shorter_week_less_room (p : Bool) (n n' a x : Nat) (h : n ≤ n') (hl : Extra.lawful p .silent ⟨n, a, x⟩) :
    Extra.lawful p .silent ⟨n', a, x⟩ := by
  simp only [Extra.lawful] at *; exact ⟨by omega, hl.2⟩

/-- Whether the worker may refuse; `none` where a collective agreement regulates the matter, or the employer is public, because the sentence
    belongs to the case without a collective rule. [DLGS:2015:81 art. 6] «In tale ipotesi, il lavoratore puo' rifiutare lo svolgimento del lavoro
    supplementare ove giustificato da comprovate esigenze lavorative, di salute, familiari o di formazione professionale.» -/
def mayRefuseExtra (publicEmployer : Bool) (rule : CollectiveRule) (provenNeed : Finding) : Option Bool :=
  if publicEmployer then none
  else match rule with
    | .silent => provenNeed.decide true false
    | .regulates _ => none

/-- Supplement on the hourly pay in basis points, both for supplementary hours and for hours moved or added under an elastic clause, where no
    collective agreement regulates them and the employer is not a public administration (art. 12). [DLGS:2015:81 art. 6] «Il lavoro supplementare e' retribuito con una maggiorazione del 15 per cento della
    retribuzione oraria globale di fatto, comprensiva dell'incidenza della retribuzione delle ore supplementari sugli istituti retributivi
    indiretti e differiti.» «Le modifiche dell'orario di cui al secondo periodo comportano il diritto del lavoratore ad una maggiorazione del 15
    per cento della retribuzione oraria globale di fatto, comprensiva dell'incidenza della retribuzione sugli istituti retributivi indiretti e
    differiti.» -/
def supplement : BasisPoints := 1500

/-- Pay in cents for `minutes` at `hourly` cents with the supplement, rounded once; the decree gives no rounding. -/
def payWithSupplement (hourly minutes : Nat) (mode : RoundingMode) : Nat :=
  divRound (hourly * minutes * (10000 + supplement)) (60 * 10000) mode

/-- Ten euros an hour: an hour with the supplement costs 11.50 euros, whatever the rounding. -/
theorem an_hour_at_ten_euros (mode : RoundingMode) : payWithSupplement (euros 10) 60 mode = 1150 := by cases mode <;> decide

/-- Part of the hours that is overtime and no longer supplementary. [DLGS:2015:81 art. 6] «Nel rapporto di lavoro a tempo parziale e' consentito lo
    svolgimento di prestazioni di lavoro straordinario, cosi' come definito dall'articolo 1, comma 2, lettera c), del decreto legislativo n. 66
    del 2003.» -/
def overtime (e : Extra) : Nat := e.agreed + e.extra - e.normal

/-- Lawful supplementary hours never contain overtime. -/
theorem supplementary_is_no_overtime (p : Bool) (r : CollectiveRule) (e : Extra) (h : e.lawful p r) : overtime e = 0 := by
  have := h.1; unfold overtime; omega

/-! ## Elastic clauses -/

/-- A clause by which the employer may move the hours or add to them. -/
structure ElasticClause where
  written : Bool
  /-- Agreed before a certification commission. -/
  beforeCommission : Bool
  statesConditions : Bool
  /-- How the change is made, with the notice of two working days. -/
  statesManner : Bool
  /-- Greatest increase in minutes a year, if the clause states one; zero if it only moves the hours. -/
  mostIncrease : Option Nat
  /-- Part-time minutes normally worked in a year. -/
  yearly : Nat
  deriving DecidableEq, Repr

inductive ClauseStatus where
  | stands
  /-- Not agreed in the only way that the article allows; it does not itself say that the clause is void. -/
  | notInAllowedWay
  /-- Void: one of the contents required on pain of nullity is missing. -/
  | void
  /-- The increase goes beyond the limit; whether the whole clause or only the excess falls is not said. -/
  | beyondLimit
  deriving DecidableEq, Repr

/-- `followsCollective`: whether the clause respects the collective agreement, `none` if that says nothing on elastic clauses. For a public
    administration without a collective rule the answer is `none`: the paragraph on the certification commissions does not apply.
    [DLGS:2015:81 art. 6] «Nel rispetto di quanto previsto dai contratti collettivi, le parti del contratto di lavoro a tempo parziale possono pattuire, per
    iscritto, clausole elastiche relative alla variazione della collocazione temporale della prestazione lavorativa ovvero relative alla variazione
    in aumento della sua durata.» «Nel caso in cui il contratto collettivo applicato al rapporto non disciplini le clausole elastiche queste possono
    essere pattuite per iscritto dalle parti avanti alle commissioni di certificazione», «Le clausole elastiche prevedono, a pena di nullita', le
    condizioni e le modalita' con le quali il datore di lavoro, con preavviso di due giorni lavorativi, puo' modificare la collocazione temporale della
    prestazione e variarne in aumento la durata, nonche' la misura massima dell'aumento, che non puo' eccedere il limite del 25 per cento della
    normale prestazione annua a tempo parziale.»
    Reading adopted: the contents on pain of nullity belong to the clause without a collective rule, since the sentence stands in that paragraph;
    the other reading asks them of every elastic clause. -/
def ElasticClause.status (publicEmployer : Bool) (followsCollective : Option Bool) (c : ElasticClause) : Option ClauseStatus :=
  match followsCollective with
  | some f => some (if c.written && f then .stands else .notInAllowedWay)
  | none =>
      if publicEmployer then none
      else if !(c.written && c.beforeCommission) then some .notInAllowedWay
      else if !(c.statesConditions && c.statesManner) then some .void
      else match c.mostIncrease with
        | none => some .void
        | some m => some (if 4 * m ≤ c.yearly then .stands else .beyondLimit)

/-- Without a collective rule a clause signed only between the parties never stands, whatever it says. -/
theorem private_signature_is_not_enough (c : ElasticClause) (h : c.beforeCommission = false) :
    c.status false none = some .notInAllowedWay := by
  simp [ElasticClause.status, h]

/-- What a clause that stands without a collective rule must contain. -/
theorem stands_without_collective_iff (c : ElasticClause) :
    c.status false none = some .stands ↔
      c.written = true ∧ c.beforeCommission = true ∧ c.statesConditions = true ∧ c.statesManner = true ∧
        ∃ m, c.mostIncrease = some m ∧ 4 * m ≤ c.yearly := by
  obtain ⟨w, b, s, k, m, y⟩ := c
  cases w <;> cases b <;> cases s <;> cases k <;> cases m <;> simp [ElasticClause.status]

/-- Working days of notice due before a change; `agreed`: another notice agreed by the parties. Paragraph 5 lets them agree otherwise in the cases of
    paragraph 4; without a collective rule the clause itself must provide for two days, and nothing is said of agreeing on fewer. Reading adopted:
    the other agreements of paragraph 5 do not reach the clause of paragraph 6. A public administration, to which paragraph 6 does not apply, is under
    paragraph 5 in any case (`collectiveRegulates := true`).
    [DLGS:2015:81 art. 6] «Nei casi di cui al comma 4, il prestatore di lavoro ha diritto a un preavviso di due giorni lavorativi, fatte salve le
    diverse intese tra le parti, nonche' a specifiche compensazioni, nella misura ovvero nelle forme determinate dai contratti collettivi.» -/
def elasticNotice (collectiveRegulates : Bool) (agreed : Option Nat) : Nat := if collectiveRegulates then agreed.getD 2 else 2

/-- Whoever may take back the consent to an elastic clause. -/
inductive Circumstance where
  /-- Cancer or a grave chronic and worsening disease of the worker, with the ability to work reduced as a public medical board has found. -/
  | ownDisease
  /-- Such a disease of the spouse, civil or cohabiting partner, child or parent, or care for a cohabitant who is gravely disabled. -/
  | familyDisease
  /-- A cohabiting child of thirteen years or less, or with a disability. -/
  | child
  /-- Student in a school of primary, secondary or vocational education that gives legal qualifications. -/
  | schoolStudent
  | universityStudent
  | noneOfThese
  deriving DecidableEq, Repr

/-- [DLGS:2015:81 art. 6] «Al lavoratore che si trova nelle condizioni di cui all'articolo 8, commi da 3 a 5, ovvero in quelle di cui all'articolo 10, primo
    comma, della legge 20 maggio 1970, n. 300, e' riconosciuta la facolta' di revocare il consenso prestato alla clausola elastica.»
    [L:1970:300 art. 10] «I lavoratori studenti, iscritti e frequentanti corsi regolari di studio in scuole di istruzione primaria, secondaria e di
    qualificazione professionale», while «compresi quelli universitari» stands in the second paragraph only. -/
def Circumstance.mayRevokeElasticClause : Circumstance → Bool
  | .ownDisease | .familyDisease | .child | .schoolStudent => true
  | .universityStudent | .noneOfThese => false

/-- FINDING: a pupil of an evening school may take back the consent, a university student may not: the decree refers to the first paragraph of art. 10
    of L. 300/1970, and universities are named only in the second. Reading adopted: a university is none of the schools that the first paragraph lists. -/
theorem university_students_bound :
    Circumstance.mayRevokeElasticClause .schoolStudent = true ∧ Circumstance.mayRevokeElasticClause .universityStudent = false := ⟨rfl, rfl⟩

/-- Whether damages are due, besides the pay, for hours worked under an elastic clause; not for public administrations, to which art. 10 does not
    apply (`none`). [DLGS:2015:81 art. 10] «Lo svolgimento di prestazioni in esecuzione di clausole elastiche senza il rispetto delle condizioni, delle modalita'
    e dei limiti previsti dalla legge o dai contratti collettivi comporta il diritto del lavoratore, in aggiunta alla retribuzione dovuta, a
    un'ulteriore somma a titolo di risarcimento del danno.» -/
def elasticDamages (publicEmployer rulesRespected : Bool) : Option Bool := if publicEmployer then none else some (!rulesRespected)

/-! ## From full time to part time and back -/

inductive Refusal where
  /-- To agree on changes of the hours. -/
  | changeOfHours
  /-- To change from full time to part time. -/
  | toPartTime
  /-- To change from part time to full time. -/
  | toFullTime
  deriving DecidableEq, Repr

/-- Whether the refusal is a justified reason for dismissal; a clause that made it one would meet art. 1 of L. 604/1966 (`Labour.Dismissal`).
    [DLGS:2015:81 art. 6] «Il rifiuto del lavoratore di concordare variazioni dell'orario di lavoro non costituisce giustificato motivo di licenziamento.»
    [DLGS:2015:81 art. 8] «Il rifiuto del lavoratore di trasformare il proprio rapporto di lavoro a tempo pieno in rapporto a tempo parziale, o viceversa,
    non costituisce giustificato motivo di licenziamento.» -/
def Refusal.justifiesDismissal : Refusal → Bool
  | .changeOfHours | .toPartTime | .toFullTime => false

/-- Whether an agreed change of the relation has the form that the article asks for; `none` for the change to full time, of whose form it says nothing.
    What an oral change to part time is worth is not said here; if part time is not proven see `Contract.outcome`.
    [DLGS:2015:81 art. 8] «Su accordo delle parti risultante da atto scritto e' ammessa la trasformazione del rapporto di lavoro a tempo pieno in rapporto a
    tempo parziale.» -/
def changeAdmitted (toPartTime written : Bool) : Option Bool := if toPartTime then some written else none

/-- What a worker with full time can ask for. -/
inductive Claim where
  /-- The change must be granted, and full time again on request. -/
  | right
  /-- He comes before others. -/
  | priority
  /-- Only by agreement. -/
  | agreementOnly
  deriving DecidableEq, Repr

/-- [DLGS:2015:81 art. 8] «I lavoratori del settore pubblico e del settore privato affetti da patologie oncologiche nonche' da gravi patologie
    cronico-degenerative ingravescenti, per i quali residui una ridotta capacita' lavorativa, eventualmente anche a causa degli effetti invalidanti di
    terapie salvavita, accertata da una commissione medica», «hanno diritto alla trasformazione del rapporto di lavoro a tempo pieno in lavoro a
    tempo parziale. A richiesta del lavoratore il rapporto di lavoro a tempo parziale e' trasformato nuovamente in rapporto di lavoro a tempo pieno.»
    For diseases of the family and care of a cohabitant, and «In caso di richiesta del lavoratore o della lavoratrice, con figlio convivente di eta' non
    superiore a tredici anni o con figlio convivente portatore di handicap», «e' riconosciuta la priorita' nella trasformazione del contratto di lavoro da
    tempo pieno a tempo parziale». For the change in place of parental leave see `leaveSwapGranted`. -/
def Circumstance.claim : Circumstance → Claim
  | .ownDisease => .right
  | .familyDisease | .child => .priority
  | .schoolStudent | .universityStudent | .noneOfThese => .agreementOnly

/-- Whether a measure taken against the worker because of his request is void under this article (a penalty, lower duties, dismissal, transfer or any other
    with bad effects on the conditions of work). [DLGS:2015:81 art. 8] «La lavoratrice o il lavoratore che richiede la trasformazione del contratto, ai sensi dei
    commi 4 e 5, non puo' essere sanzionato, demansionato, licenziato, trasferito o sottoposto ad altra misura organizzativa avente effetti negativi, diretti
    o indiretti, sulle condizioni di lavoro. Qualunque misura adottata in violazione del precedente periodo e' da considerarsi ritorsiva o discriminatoria
    e, pertanto, nulla.» -/
def Circumstance.retaliationVoidHere : Circumstance → Bool
  | .familyDisease | .child => true
  | .ownDisease | .schoolStudent | .universityStudent | .noneOfThese => false

/-- FINDING: whoever has the strongest claim is not named in the rule against retaliation. It protects the requests of paragraphs 4 and 5, which give a
    priority, and passes over paragraph 3, which gives the sick worker a right; he must look to the general rules. -/
theorem retaliation_rule_skips_the_sick (c : Circumstance) :
    (c.retaliationVoidHere = true ↔ c.claim = .priority) ∧ (c.claim = .right → c.retaliationVoidHere = false) := by
  cases c <;> decide

/-- Whether a breach of these rules keeps the employer from the certificate of gender equality asked for on `asked`. [DLGS:2015:81 art. 8] «La violazione delle
    disposizioni di cui ai commi 3, 4, 5 e 5-bis, ove rilevata nei due anni antecedenti alla richiesta della certificazione della parita' di genere»,
    «impedisce al datore di lavoro il conseguimento delle stesse certificazioni» -/
def certificateBarred (found asked : Date) : Prop := found ≤ asked ∧ asked ≤ plainExpiry found (.years 2)

instance (f a : Date) : Decidable (certificateBarred f a) := inferInstanceAs (Decidable (_ ∧ _))

/-- Part time in place of parental leave. -/
structure LeaveSwap where
  /-- Leave is still due under D.Lgs. 151/2001. -/
  leaveLeft : Bool
  alreadyUsed : Bool
  fullMinutes : Nat
  newMinutes : Nat
  deriving DecidableEq, Repr

/-- Whether the employer must grant it. [DLGS:2015:81 art. 8] «Il lavoratore puo' chiedere, per una sola volta, in luogo del congedo parentale od entro i limiti del
    congedo ancora spettante», «la trasformazione del rapporto di lavoro a tempo pieno in rapporto a tempo parziale, purche' con una riduzione d'orario
    non superiore al 50 per cento.» -/
def leaveSwapGranted (s : LeaveSwap) : Bool :=
  s.leaveLeft && !s.alreadyUsed && decide (s.newMinutes < s.fullMinutes) && decide (s.fullMinutes ≤ 2 * s.newMinutes)

/-- Last day for the employer to carry out the change: performance of an obligation, so that a holiday is passed over ([RD:1942:262 art. 1187], «E' salva in ogni caso una diversa pattuizione.»).
    [DLGS:2015:81 art. 8] «Il datore di lavoro e' tenuto a dar corso alla trasformazione entro quindici giorni dalla richiesta.» -/
def leaveSwapBy (asked : Date) : Date := civilExpiry asked (.days 15)

/-- Whether a worker who changed to part time comes first when the employer hires for full time. No time limit is set for this right.
    [DLGS:2015:81 art. 8] «Il lavoratore il cui rapporto sia trasformato da tempo pieno in tempo parziale ha diritto di precedenza nelle assunzioni con contratto a
    tempo pieno per l'espletamento delle stesse mansioni o di mansioni di pari livello e categoria legale» -/
def precedenceForFullTime (changedFromFullTime sameOrEqualDuties : Bool) : Bool := changedFromFullTime && sameOrEqualDuties

/-! ## Equal treatment and head count -/

/-- Pay in proportion to the hours, in cents. [DLGS:2015:81 art. 7] «Il lavoratore a tempo parziale non deve ricevere un trattamento meno favorevole rispetto al
    lavoratore a tempo pieno di pari inquadramento.» «Il lavoratore a tempo parziale ha i medesimi diritti di un lavoratore a tempo pieno comparabile ed il suo
    trattamento economico e normativo e' riproporzionato in ragione della ridotta entita' della prestazione lavorativa.» No rounding is given. -/
def proportionalPay (fullPay partMinutes fullMinutes : Nat) (mode : RoundingMode) : Nat := divRound (fullPay * partMinutes) fullMinutes mode

/-- Whether an agreed pay is at least in proportion, compared exactly. -/
def payLawful (fullPay partMinutes fullMinutes agreedPay : Nat) : Prop := fullPay * partMinutes ≤ agreedPay * fullMinutes

instance (a b c d : Nat) : Decidable (payLawful a b c d) := inferInstanceAs (Decidable (_ ≤ _))

/-- What a collective agreement may adapt to the hours. [DLGS:2015:81 art. 7] «I contratti collettivi possono modulare la durata del periodo di prova, del periodo di
    preavviso in caso di licenziamento o dimissioni e quella del periodo di conservazione del posto di lavoro in caso di malattia ed infortunio in
    relazione all'articolazione dell'orario di lavoro.» An individual contract is not named. -/
inductive Adaptable where
  | trial | notice | keepingOfJobInSickness
  deriving DecidableEq, Repr

/-- Part-timers in the head count, from their minutes. The fraction beyond the whole units is rounded; in which direction the article does not say.
    [DLGS:2015:81 art. 9] «i lavoratori a tempo parziale sono computati in proporzione all'orario svolto, rapportato al tempo pieno. A tal fine,
    l'arrotondamento opera per le frazioni di orario che eccedono la somma degli orari a tempo parziale corrispondente a unita' intere di orario a
    tempo pieno.» -/
def headCount (partTimers : List Nat) (fullMinutes : Nat) (mode : RoundingMode) : Nat := divRound partTimers.sum fullMinutes mode

/-- The hours are added first and rounded once: three at half time and rounding up count for two, not for three. -/
theorem sum_before_rounding : headCount [1200, 1200, 1200] 2400 .ceil = 2 ∧
    ([1200, 1200, 1200].map fun m => headCount [m] 2400 .ceil).sum = 3 := by decide

/-! ## Fixed term: time limits and indemnity -/

/-- Whether the term is challenged in time: first in writing, then in court or with a request for conciliation or arbitration. For contracts of public
    administrations, private universities and research bodies the changes of 2018 do not count (`earlierRules`), among them the one from 120 to 180
    days. [DLGS:2015:81 art. 28] «L'impugnazione del contratto a tempo determinato deve avvenire, con le modalita' previste dal primo comma dell'articolo 6 della
    legge 15 luglio 1966, n. 604, entro centottanta giorni dalla cessazione del singolo contratto. Trova altresi' applicazione il secondo comma del suddetto
    articolo 6.»
    [DL:2018:87 art. 1] for «centoventi giorni» now «centottanta giorni»; «Le disposizioni di cui al
    presente articolo, nonche' quelle di cui agli articoli 2 e 3, non si applicano ai contratti stipulati dalle pubbliche amministrazioni»
    The rule itself, with its second limit, is `Contracts.challengeInTime`. -/
def termClaimInTime (earlierRules : Bool) (ended challenged filed : Date) : Prop :=
  Contracts.challengeInTime earlierRules ended challenged filed

instance (e : Bool) (a b c : Date) : Decidable (termClaimInTime e a b c) :=
  inferInstanceAs (Decidable (Contracts.challengeInTime e a b c))

/-- A claim against a public administration has sixty days less for the challenge: the 121st day is too late there and in time elsewhere. -/
theorem public_challenge_is_shorter :
    termClaimInTime false ⟨2026, 1, 31⟩ ⟨2026, 6, 1⟩ ⟨2026, 9, 1⟩ ∧ ¬ termClaimInTime true ⟨2026, 1, 31⟩ ⟨2026, 6, 1⟩ ⟨2026, 9, 1⟩ ∧
    termClaimInTime true ⟨2026, 1, 31⟩ ⟨2026, 5, 31⟩ ⟨2026, 9, 1⟩ := by decide

/-- Whether pay lost between the end of the term and the ruling can be claimed besides the indemnity of `Contracts.conversionIndemnityLawful`. It
    cannot; a greater loss that the worker proves may raise the indemnity itself.
    [DLGS:2015:81 art. 28] «La predetta indennita' ristora per intero il pregiudizio subito dal lavoratore, comprese le conseguenze retributive e contributive relative
    al periodo compreso tra la scadenza del termine e la pronuncia con la quale il giudice ha ordinato la ricostituzione del rapporto di lavoro.» -/
def lostPayBesidesIndemnity : Bool := false

/-- Indemnity for the abuse of successive fixed terms by a public administration, in whole months of pay; there the relation never becomes permanent.
    [DLGS:2015:81 art. 29] «Resta fermo quanto disposto dall'articolo 36 del decreto legislativo n. 165 del 2001.»
    [DLGS:2001:165 art. 36] «non puo' comportare la costituzione di rapporti di lavoro a tempo indeterminato con le medesime pubbliche amministrazioni»,
    «fatta salva la facolta' per il lavoratore di provare il maggior danno, il giudice stabilisce un'indennita' nella misura compresa tra un minimo di quattro e
    un massimo di ventiquattro mensilita'» -/
def publicAbuseIndemnityLawful (greaterLossProved : Bool) (months : Nat) : Prop := 4 ≤ months ∧ (months ≤ 24 ∨ greaterLossProved = true)

instance (g : Bool) (m : Nat) : Decidable (publicAbuseIndemnityLawful g m) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## Contracts outside the general rules -/

/-- Contracts for a fixed term to which the chapter (artt. 19 to 29) does not apply. -/
inductive Special where
  /-- Under art. 8(2) of L. 223/1991, repealed since. -/
  | mobilityList
  | farmWorker
  | volunteerFirefighter
  | executive
  /-- Special services in tourism and public houses, of so many days. -/
  | specialService (days : Nat) (caseInCollectiveAgreement : Bool)
  | temporaryPortWork
  /-- Substitute teachers and school staff; medical staff, executives included, of the National Health Service. -/
  | schoolSubstituteOrHealthService
  /-- Under L. 240/2010. -/
  | university
  deriving DecidableEq, Repr

/-- Whether the contract is outside the chapter; for `mobilityList` artt. 25 (equal treatment) and 27 (head count) hold all the same. [DLGS:2015:81 art. 29] «Sono esclusi dal campo di applicazione del presente capo, in quanto gia' disciplinati da
    specifiche normative: a) ferme restando le disposizioni di cui agli articoli 25 e 27, i rapporti instaurati ai sensi dell'articolo 8, comma 2, della legge
    n. 223 del 1991; b) i rapporti di lavoro tra i datori di lavoro dell'agricoltura e gli operai a tempo determinato», «c) i richiami in servizio del
    personale volontario del Corpo nazionale dei vigili del fuoco» «b) i rapporti per l'esecuzione di speciali servizi di durata non superiore a tre giorni,
    nel settore del turismo e dei pubblici esercizi, nei casi individuati dai contratti collettivi, nonche' quelli instaurati per la fornitura di lavoro portuale
    temporaneo», «c) i contratti a tempo determinato stipulati con il personale docente ed ATA per il conferimento delle supplenze e con il personale sanitario,
    anche dirigente, del Servizio sanitario nazionale; d) i contratti a tempo determinato stipulati ai sensi della legge 30 dicembre 2010, n. 240» -/
def Special.outsideChapter : Special → Bool
  | .specialService days inAgreement => decide (days ≤ 3) && inAgreement
  | _ => true

/-- A fourth day, or a case that no collective agreement names, brings a special service back under the general rules. -/
theorem fourth_day_brings_back (d : Nat) (a : Bool) : (Special.specialService d a).outsideChapter = true ↔ d ≤ 3 ∧ a = true := by
  simp [Special.outsideChapter]

/-- Whether the start of a special service or of temporary port work was notified in time. [DLGS:2015:81 art. 29] «fermo l'obbligo di comunicare l'instaurazione del
    rapporto di lavoro entro il giorno antecedente» -/
def notifiedInTime (notified start : Date) : Prop := notified < start

/-! ### Executives -/

/-- Whether the term of an executive is lawful. What becomes of a longer one the article does not say. Reading adopted: the day of the start is not
    counted, as in `Core.Span.lastDay`, so that the same day of the month five years later is still within the limit. [DLGS:2015:81 art. 29] «i contratti di lavoro a tempo determinato con
    i dirigenti, che non possono avere una durata superiore a cinque anni, salvo il diritto del dirigente di recedere a norma dell'articolo 2118 del codice
    civile una volta trascorso un triennio» -/
def executiveTermLawful (start stop : Date) : Prop := stop ≤ plainExpiry start (.years 5)

instance (a b : Date) : Decidable (executiveTermLawful a b) := inferInstanceAs (Decidable (_ ≤ _))

inductive Side where
  | employer | executive
  deriving DecidableEq, Repr

/-- Whether a side may leave on `day`, before the end of the term, without just cause; with notice, or the indemnity in its place. The right is given to the
    executive alone; whether the contract may take it away is not said. With just cause either side may always leave.
    [DLGS:2015:81 art. 29] «salvo il diritto del dirigente di recedere a norma dell'articolo 2118 del codice civile una volta trascorso un triennio»
    [RD:1942:262 art. 2119] «Ciascuno dei contraenti puo' recedere dal contratto prima della scadenza del termine, se il contratto e' a tempo determinato», «qualora si
    verifichi una causa che non consenta la prosecuzione, anche provvisoria, del rapporto» -/
def mayLeaveWithNotice (side : Side) (start day : Date) : Prop := side = .executive ∧ plainExpiry start (.years 3) < day

instance (s : Side) (a b : Date) : Decidable (mayLeaveWithNotice s a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- The employer never gets the right, however long the term has run. -/
theorem employer_bound_to_the_end (start day : Date) : ¬ mayLeaveWithNotice .employer start day := by
  intro h; exact absurd h.1 (by decide)

/-- In a term of up to three years the right is empty: no day before the end comes after the third year. -/
theorem three_year_term_binds_both (s : Side) (start stop day : Date) (h : stop ≤ plainExpiry start (.years 3)) (hd : day ≤ stop) :
    ¬ mayLeaveWithNotice s start day := by
  intro k
  exact absurd (Date.lt_of_lt_of_le k.2 (Date.le_trans hd h)) (Int.lt_irrefl _)

/-- Five years from 1 March 2026: the last lawful day of the term, one too many, and the first day on which the executive may leave with notice. -/
theorem executive_example :
    executiveTermLawful ⟨2026, 3, 1⟩ ⟨2031, 3, 1⟩ ∧ ¬ executiveTermLawful ⟨2026, 3, 1⟩ ⟨2031, 3, 2⟩ ∧
    ¬ mayLeaveWithNotice .executive ⟨2026, 3, 1⟩ ⟨2029, 3, 1⟩ ∧ mayLeaveWithNotice .executive ⟨2026, 3, 1⟩ ⟨2029, 3, 2⟩ := by decide

/-! ### Opera and music foundations -/

/-- Rules on the fixed term that do not hold for the artistic and technical staff of music foundations. [DLGS:2015:81 art. 29] «Al personale artistico e tecnico delle
    fondazioni di produzione musicale di cui al decreto legislativo 29 giugno 1996, n. 367, non si applicano le disposizioni di cui all'articolo 19, commi da 1 a 3, e
    21.» -/
def bindsMusicStaff (article paragraph : Nat) : Bool := !((article == 19 && 1 ≤ paragraph && paragraph ≤ 3) || article == 21)

/-- A fixed term of an opera foundation, a *teatro di tradizione* or a subsidised body that applies their collective agreement. -/
structure OperaContract where
  written : Bool
  /-- The need that allows it, or the productions for which the worker is hired, is named in the contract. -/
  conditionStated : Bool
  seasonal : Bool
  /-- Months with the same worker for duties of the same level from 1 July 2019 on, extensions and renewals included. -/
  totalMonths : Nat
  deriving DecidableEq, Repr

inductive OperaOutcome where
  /-- Nothing in this paragraph is against it. -/
  | stands
  /-- The worker may have damages; the relation does not become permanent. -/
  | void
  /-- Too long: damages, but no permanent relation. -/
  | damagesOnly
  deriving DecidableEq, Repr

/-- `agreementMonths`: another limit in a collective agreement. The quota of art. 23 comes on top (`Contracts.fixedTermLawful`).
    Not modelled: whether the need that the contract names exists in fact; if it does not, paragraph 3-ter gives damages here too. [DLGS:2015:81 art. 29] «Fermo restando quanto previsto dall'articolo 23, in presenza di esigenze contingenti o
    temporanee», «con atto scritto a pena di nullita'», «per una durata che non puo' superare complessivamente, a decorrere dal 1° luglio 2019, fatte salve le diverse
    disposizioni dei contratti collettivi, i trentasei mesi, anche non continuativi, anche all'esito di successive proroghe o rinnovi.» «A pena di nullita', il contratto
    reca l'indicazione espressa della condizione che, ai sensi del presente comma, consente l'assunzione a tempo determinato, la proroga o il rinnovo.» «Fatta salva
    l'obbligatorieta' della forma scritta a pena di nullita', il presente comma non trova applicazione nei confronti dei lavoratori impiegati nelle attivita'
    stagionali» «La violazione di norme inderogabili riguardanti la costituzione, la durata, la proroga o i rinnovi di contratti di lavoro subordinato a tempo
    determinato di cui al comma 3-bis non ne comporta la conversione in contratti a tempo indeterminato. Il lavoratore interessato ha diritto al risarcimento del
    danno» -/
def OperaContract.outcome (agreementMonths : Option Nat) (c : OperaContract) : OperaOutcome :=
  if !c.written then .void
  else if c.seasonal then .stands
  else if !c.conditionStated then .void
  else if agreementMonths.getD 36 < c.totalMonths then .damagesOnly
  else .stands

/-- Seasonal work needs the writing and nothing else of this paragraph. -/
theorem seasonal_opera_work (a : Option Nat) (c : OperaContract) (h : c.seasonal = true) :
    c.outcome a = .stands ↔ c.written = true := by
  cases hw : c.written <;> simp [OperaContract.outcome, h, hw]

end ItalianLaw.Labour.PartTime
