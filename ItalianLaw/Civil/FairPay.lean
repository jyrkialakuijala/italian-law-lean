import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Fair pay of professionals (*equo compenso*)

L. 21 April 2023, n. 49: to which clients and agreements it applies, when the clause on the fee is void, which other
clauses are void, what the court may award, and from which day the times run. The amounts of the parameters are in
ministerial decrees and are an input. The general rules on the fee are in `Professions.lean`.

    COVERS L:2023:49 1-13
    LEFT OUT L:2023:49 9: class action; no rule on a clause, an amount or a time
    LEFT OUT L:2023:49 10: the national observatory and its yearly report
    LEFT OUT L:2023:49 12: list of repealed rules
    LEFT OUT L:2023:49 13: no new cost for public finance
    LEFT OUT DLGS:2023:36 8: only paragraph 2, on free intellectual work and fair pay, is used
    LEFT OUT DLGS:2023:36 41: only paragraphs 15-bis and 15-quater, on how far the fee may be lowered, are used
-/

namespace ItalianLaw.Civil.FairPay

open ItalianLaw.Core

/-! ## Where the law applies -/

inductive Client where
  | bankOrInsurer
  /-- A company controlled by a bank or an insurer. -/
  | controlledByBankOrInsurer
  /-- A *mandataria* of a bank or an insurer. -/
  | agentOfBankOrInsurer
  /-- Any other enterprise: employees and yearly revenue (cents) in the year before the engagement. -/
  | otherEnterprise (employees : Nat) (revenue : NatCents)
  | publicAdministration
  /-- A company under the code of companies with public shareholding, D.Lgs. 175/2016. -/
  | publiclyOwnedCompany
  /-- A *società veicolo di cartolarizzazione*, whoever controls it. -/
  | securitisationVehicle
  /-- An *agente della riscossione*, whoever owns it. -/
  | collectionAgent
  /-- A private person or another client that is no enterprise. -/
  | other
  deriving DecidableEq, Repr

/-- The enterprises of art. 2, paragraph 1.
    [L:2023:49 art. 2] «delle attivita' professionali svolte in favore di imprese bancarie e assicurative nonche'
    delle loro societa' controllate, delle loro mandatarie e delle imprese che nell'anno precedente al conferimento
    dell'incarico hanno occupato alle proprie dipendenze piu' di cinquanta lavoratori o hanno presentato ricavi annui
    superiori a 10 milioni di euro, fermo restando quanto previsto al secondo periodo del comma 3» -/
def Client.isEnterprise : Client → Bool
  | .bankOrInsurer | .controlledByBankOrInsurer | .agentOfBankOrInsurer => true
  | .otherEnterprise employees revenue => decide (50 < employees) || decide (euros 10000000 < revenue)
  | _ => false

/-- [L:2023:49 art. 2] «si applicano altresi' alle prestazioni rese dai professionisti in favore della pubblica
    amministrazione e delle societa' disciplinate dal testo unico in materia di societa' a partecipazione pubblica» -/
def Client.isPublic : Client → Bool
  | .publicAdministration | .publiclyOwnedCompany => true
  | _ => false

structure Engagement where
  client : Client
  /-- The work is a *prestazione d'opera intellettuale* under art. 2230 of the Civil Code. -/
  intellectualWork : Bool
  /-- The agreement, preliminary or final, binds the professional. -/
  bindsProfessional : Bool
  signedOn : Date

/-- First day on which the law was in force, from the date of the official text. -/
def inForceSince : Date := ⟨2023, 5, 20⟩

/-- Whether L. 49/2023 applies to an engagement.
    [L:2023:49 art. 2] «La presente legge si applica ai rapporti professionali aventi ad oggetto la prestazione d'opera
    intellettuale di cui all'articolo 2230 del codice civile regolati da convenzioni»
    [L:2023:49 art. 2] «si applicano a ogni tipo di accordo preparatorio o definitivo, purche' vincolante per il
    professionista, le cui clausole sono comunque utilizzate dalle imprese di cui al comma 1»
    [L:2023:49 art. 2] «Esse non si applicano, in ogni caso, alle prestazioni rese dai professionisti in favore di
    societa' veicolo di cartolarizzazione ne' a quelle rese in favore degli agenti della riscossione.»
    [L:2023:49 art. 11] «non si applicano alle convenzioni in corso, sottoscritte prima della data di entrata in vigore
    della medesima legge»
    For public clients the text speaks of the work done and does not ask for a binding agreement. Not decided by the
    text: an assignment given after 20 May 2023 under a framework agreement signed before; `signedOn` is the day of
    the agreement whose clause is examined. Nor whether a contract that one enterprise negotiated for one engagement alone
    has clauses used by enterprises in the sense of paragraph 2; it is taken as covered, since that paragraph speaks of
    every type of agreement. -/
def Engagement.covered (e : Engagement) : Prop :=
  e.intellectualWork = true ∧ inForceSince ≤ e.signedOn ∧
  ((e.client.isEnterprise = true ∧ e.bindsProfessional = true) ∨ e.client.isPublic = true)

instance (e : Engagement) : Decidable e.covered := by unfold Engagement.covered; infer_instance

/-- Both thresholds are strict and either is enough: an enterprise with 50 employees and exactly ten million euros is
    outside, one more employee or one more cent brings it in. -/
theorem enterprise_thresholds :
    (Client.otherEnterprise 50 (euros 10000000)).isEnterprise = false ∧
    (Client.otherEnterprise 51 0).isEnterprise = true ∧
    (Client.otherEnterprise 0 (euros 10000000 + 1)).isEnterprise = true := by decide

/-- Growth of the client never takes the protection away. -/
theorem growth_keeps_protection (n m : Nat) (r s : NatCents) (hn : n ≤ m) (hr : r ≤ s)
    (h : (Client.otherEnterprise n r).isEnterprise = true) : (Client.otherEnterprise m s).isEnterprise = true := by
  simp only [Client.isEnterprise, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  exact h.imp (fun k => Nat.lt_of_lt_of_le k hn) (fun k => Nat.lt_of_lt_of_le k hr)

/-- A securitisation vehicle, a collection agent and a private person are outside, whatever was signed. -/
theorem never_covered (e : Engagement)
    (h : e.client = .securitisationVehicle ∨ e.client = .collectionAgent ∨ e.client = .other) : ¬ e.covered := by
  rintro ⟨-, -, ⟨k, -⟩ | k⟩ <;> rcases h with h | h | h <;> rw [h] at k <;> cases k

/-- The duty that remains for a collection agent. The text does not say what follows if it is breached.
    [L:2023:49 art. 2] «Gli agenti della riscossione garantiscono comunque, all'atto del conferimento dell'incarico
    professionale, la pattuizione di compensi adeguati all'importanza dell'opera, tenendo conto, in ogni caso,
    dell'eventuale ripetitivita' della prestazione richiesta.» -/
def collectionAgentComplies (adequateToWork : Finding) : Option Bool := adequateToWork.decide true false

/-! ## The clause on the fee -/

/-- Whose decree sets the parameters.
    [L:2023:49 art. 1] «conforme ai compensi previsti rispettivamente: a) per gli avvocati, dal decreto del Ministro
    della giustizia emanato ai sensi dell'articolo 13, comma 6, della legge 31 dicembre 2012, n. 247; b) per i
    professionisti iscritti agli ordini e collegi, dai decreti ministeriali adottati ai sensi dell'articolo 9 del
    decreto-legge 24 gennaio 2012, n. 1» «c) per i professionisti di cui al comma 2 dell'articolo 1 della legge 14
    gennaio 2013, n. 4, dal decreto del Ministro delle imprese e del made in Italy» -/
inductive Professional where
  | lawyer
  | memberOfOrder
  /-- A profession without an order, L. 4/2013. -/
  | withoutOrder
  deriving DecidableEq, Repr

structure FeeClause where
  fee : NatCents
  /-- Amount that the parameters of the decree give for this work; `none`: no decree sets one. -/
  parameter : Option NatCents
  /-- The fee is fair and proportionate to the work, the costs of the professional counted (to be assessed). -/
  proportionate : Finding
  /-- The fee is that of a standard model agreed between the enterprise and the National Council of the profession. -/
  standardModel : Bool
  /-- The clause repeats a rule of statute, or repeats or applies an international convention to which all Member States
      or the European Union are party. -/
  repeatsLaw : Bool
  /-- An award for which art. 41 of the code of public contracts says how far the fee may be lowered (`Award`). -/
  publicContract : Bool

def FeeClause.belowParameter (c : FeeClause) : Bool := c.parameter.any (fun p => decide (c.fee < p))

/-- Whether the clause on the fee is void, in an engagement that is `covered`; `none`: not yet decided.
    [L:2023:49 art. 3] «Sono nulle le clausole che non prevedono un compenso equo e proporzionato all'opera prestata,
    tenendo conto a tale fine anche dei costi sostenuti dal prestatore d'opera; sono tali le pattuizioni di un compenso
    inferiore agli importi stabiliti dai parametri per la liquidazione dei compensi dei professionisti iscritti agli
    ordini o ai collegi professionali»
    [L:2023:49 art. 3] «Non sono nulle le clausole che riproducono disposizioni di legge ovvero che riproducono
    disposizioni o attuano principi contenuti in convenzioni internazionali»
    [L:2023:49 art. 6] «E' facolta' delle imprese di cui all'articolo 2, comma 1, adottare modelli standard di
    convenzione, concordati con i Consigli nazionali degli ordini o collegi professionali. 2. I compensi previsti nei
    modelli standard di cui al comma 1 si presumono equi fino a prova contraria.»
    A fee at or above the parameters is not fair by that alone: the first sentence of art. 3 stays, and the assessment
    is an input. A fee of a standard model is taken as fair until `proportionate` is denied.
    Not decided by the text, hence `none`: a fee of a standard model that is below the parameters. One may read art. 3
    as the proof of the contrary, or art. 6 as asking for a further proof. Nor a fee below the parameters in a public
    contract: the later code secures fair pay there in its own way, which admits reductions, and does not mention art. 3.
    [DLGS:2023:36 art. 8] «la pubblica amministrazione garantisce comunque l'applicazione del principio dell'equo compenso
    secondo le modalita' previste dall'articolo 41, commi 15-bis, 15-ter e 15-quater.» -/
def FeeClause.void (c : FeeClause) : Option Bool :=
  if c.repeatsLaw then some false
  else if c.belowParameter then
    if c.publicContract || (c.standardModel && c.proportionate != .denied) then none else some true
  else if c.standardModel then some (c.proportionate == .denied)
  else c.proportionate.decide false true

/-- One cent below the parameter is enough, however fair the fee was found; the parameter itself is not below. -/
theorem parameter_threshold (p : NatCents) (f : Finding) :
    (FeeClause.mk p (some (p + 1)) f false false false).void = some true ∧
    (FeeClause.mk p (some p) .established false false false).void = some false := by
  simp [FeeClause.void, FeeClause.belowParameter, Finding.decide]

/-- Below the parameters no assessment in favour of the client saves an individually agreed fee, public contracts apart. -/
theorem below_parameter_void (c : FeeClause) (h : c.belowParameter = true) (m : c.standardModel = false)
    (l : c.repeatsLaw = false) (k : c.publicContract = false) : c.void = some true := by
  simp [FeeClause.void, h, m, l, k]

/-- Raising the fee, all else equal, never makes a valid clause void. -/
theorem higher_fee_stays_valid (f g : NatCents) (p : Option NatCents) (d : Finding) (m l c : Bool) (h : f ≤ g)
    (v : (FeeClause.mk f p d m l c).void = some false) : (FeeClause.mk g p d m l c).void = some false := by
  cases l
  · have hb : (FeeClause.mk f p d m false c).belowParameter = false := by
      cases hb : (FeeClause.mk f p d m false c).belowParameter
      · rfl
      · simp only [FeeClause.void, hb, Bool.false_eq_true, ite_false, ite_true] at v
        split at v <;> cases v
    have hg : (FeeClause.mk g p d m false c).belowParameter = false := by
      cases p with
      | none => rfl
      | some q =>
        simp only [FeeClause.belowParameter, Option.any_some, decide_eq_false_iff_not] at hb ⊢
        exact fun k => hb (Nat.lt_of_le_of_lt h k)
    simp only [FeeClause.void, hb, Bool.false_eq_true, ite_false] at v
    simp only [FeeClause.void, hg, Bool.false_eq_true, ite_false]
    exact v
  · rfl

/-! ## Other clauses that are void -/

/-- What a clause of the agreement, or of a document apart from it, provides. -/
inductive Clause where
  /-- The professional may not ask for payments on account. -/
  | banOnPaymentsOnAccount
  /-- The professional must advance the expenses (in the opening words and again in letter d). -/
  | professionalAdvancesExpenses
  /-- a) The client may change the conditions alone. -/
  | clientChangesTerms
  /-- b) The client may refuse to put the essential elements in writing. -/
  | clientMayRefuseWriting
  /-- c) The client may ask for additional work free of charge. -/
  | additionalWorkFree
  /-- e) The professional gives up the refund of the expenses of the work. -/
  | noRefundOfExpenses
  /-- f) Term of payment in days from the receipt of the invoice or of an equivalent request. -/
  | paymentTerm (days : Nat)
  /-- g) Costs of the suit awarded to the client: the lawyer gets only the lesser of the agreed and the awarded sum. -/
  | lesserOfAgreedAndAwarded
  /-- h) A new agreement with the same client applies to pending or not yet invoiced work; `lower`: its fees are lower. -/
  | newFeesForPendingWork (lower : Bool)
  /-- i) The fee for help with a contract is due only if the contract is signed. -/
  | feeOnlyIfContractSigned
  /-- l) The professional pays the client or third parties for software, data banks, training or other goods and services
      whose use the client requires. -/
  | professionalPaysForClientTools
  | other
  deriving DecidableEq, Repr

/-- Whether the clause is one of those the text names, for a professional of this kind.
    [L:2023:49 art. 3] «Sono, altresi', nulle le pattuizioni che vietino al professionista di pretendere acconti nel
    corso della prestazione o che impongano l'anticipazione di spese»
    «a) nella riserva al cliente della facolta' di modificare unilateralmente le condizioni del contratto;
    b) nell'attribuzione al cliente della facolta' di rifiutare la stipulazione in forma scritta degli elementi
    essenziali del contratto; c) nell'attribuzione al cliente della facolta' di pretendere prestazioni aggiuntive che il
    professionista deve eseguire a titolo gratuito; d) nell'anticipazione delle spese a carico del professionista;
    e) nella previsione di clausole che impongono al professionista la rinuncia al rimborso delle spese connesse alla
    prestazione dell'attivita' professionale oggetto della convenzione; f) nella previsione di termini di pagamento
    superiori a sessanta giorni dalla data di ricevimento da parte del cliente della fattura o di una richiesta di
    pagamento di contenuto equivalente; g) nel caso di un incarico conferito a un avvocato, nella previsione che, in
    caso di liquidazione delle spese di lite in favore del cliente, all'avvocato sia riconosciuto solo il minore importo
    previsto nella convenzione»
    «ovvero solo il minore importo liquidato, nel caso in cui l'importo previsto nella convenzione sia maggiore»
    «si applichi, se comporta compensi inferiori a quelli previsti nel precedente accordo, anche agli incarichi pendenti
    o, comunque, non ancora definiti o fatturati»
    «i) nella previsione che il compenso pattuito per l'assistenza e la consulenza in materia contrattuale spetti solo in
    caso di sottoscrizione del contratto; l) nell'obbligo per il professionista di corrispondere al cliente o a soggetti
    terzi compensi, corrispettivi o rimborsi connessi all'utilizzo di software, banche di dati, sistemi gestionali» -/
def Clause.named (p : Professional) : Clause → Bool
  | .paymentTerm days => decide (60 < days)
  | .lesserOfAgreedAndAwarded => p == .lawyer
  | .newFeesForPendingWork lower => lower
  | .other => false
  | _ => true

/-- Whether the clause is void, in an engagement that is `covered`. A clause that is not named can still give the client
    a disproportionate advantage.
    [L:2023:49 art. 3] «o che, comunque, attribuiscano al committente vantaggi sproporzionati rispetto alla quantita' e
    alla qualita' del lavoro svolto o del servizio reso, nonche' le clausole e le pattuizioni, anche se contenute in
    documenti contrattuali distinti dalla convenzione, dall'incarico o dall'affidamento tra il cliente e il
    professionista»
    [L:2023:49 art. 3] «Non sono nulle le clausole che riproducono disposizioni di legge» -/
def Clause.void (p : Professional) (c : Clause) (disproportionate : Finding) (repeatsLaw : Bool) : Option Bool :=
  if repeatsLaw then some false
  else if c.named p then some true
  else disproportionate.decide true false

/-- For a clause on the list nobody has to show that the advantage is disproportionate. -/
theorem named_clause_void (p : Professional) (c : Clause) (d : Finding) (h : c.named p = true) :
    c.void p d false = some true := by simp [Clause.void, h]

theorem sixty_days (p : Professional) (n : Nat) : (Clause.paymentTerm n).named p = true ↔ 60 < n := by
  simp [Clause.named]

/-- Letter g protects lawyers only. An engineer has to show the disproportionate advantage. -/
theorem letter_g_for_lawyers (p : Professional) :
    Clause.lesserOfAgreedAndAwarded.void p .unassessed false = some true ↔ p = .lawyer := by
  cases p <;> decide

/-! ## Effects -/

/-- Whether a clause still binds the professional. Only the void clause falls, and only if this is to the advantage of
    the professional; the client cannot use the nullity for its own gain. The court raises it of its own motion.
    [L:2023:49 art. 3] «La nullita' delle singole clausole non comporta la nullita' del contratto, che rimane valido ed
    efficace per il resto. La nullita' opera solo a vantaggio del professionista ed e' rilevabile d'ufficio.» -/
def clauseBinds (void nullityFavoursProfessional : Bool) : Bool := !(void && nullityFavoursProfessional)

/-- Difference to which the client is condemned. `fair`: the fee set by the court under the parameters.
    [L:2023:49 art. 4] «ridetermina il compenso dovuto al professionista e condanna il cliente al pagamento della
    differenza tra l'equo compenso cosi' determinato e quanto gia' versato al professionista»
    [L:2023:49 art. 3] «Il tribunale procede alla rideterminazione secondo i parametri previsti dai decreti ministeriali
    di cui al comma 1 relativi alle attivita' svolte dal professionista, tenendo conto dell'opera effettivamente
    prestata» -/
def difference (fair paid : NatCents) : NatCents := fair - paid

/-- Whether an indemnity on top of the difference is within the law. The court may give it and need not. Compensation of
    a greater damage comes on top and has no limit in the text.
    [L:2023:49 art. 4] «Il giudice puo' altresi' condannare il cliente al pagamento di un indennizzo in favore del
    professionista fino al doppio della differenza di cui al primo periodo, fatto salvo il risarcimento dell'eventuale
    maggiore danno.» -/
def indemnityAllowed (fair paid indemnity : NatCents) : Prop := indemnity ≤ 2 * difference fair paid

instance (f p i : NatCents) : Decidable (indemnityAllowed f p i) := by unfold indemnityAllowed; infer_instance

/-- Difference and indemnity together never exceed three times what was missing. -/
theorem award_at_most_triple (fair paid indemnity : NatCents) (h : indemnityAllowed fair paid indemnity) :
    difference fair paid + indemnity ≤ 3 * difference fair paid := by
  have k : ∀ d i : Nat, i ≤ 2 * d → d + i ≤ 3 * d := by omega
  exact k _ _ h

/-- A client that has already paid the fair fee owes neither, although a lower fee was agreed: the measure is what was
    paid and not what was agreed. -/
theorem nothing_if_fair_fee_paid (fair paid indemnity : NatCents) (h : fair ≤ paid)
    (i : indemnityAllowed fair paid indemnity) : difference fair paid = 0 ∧ indemnity = 0 := by
  have d : difference fair paid = 0 := Nat.sub_eq_zero_of_le h
  unfold indemnityAllowed at i
  rw [d] at i
  exact ⟨d, Nat.le_zero.mp i⟩

/-- Whether the agreement counts as drawn up by the client alone.
    [L:2023:49 art. 5] «Gli accordi preparatori o definitivi, purche' vincolanti per il professionista, conclusi tra i
    professionisti e le imprese di cui all'articolo 2 si presumono unilateralmente predisposti dalle imprese stesse,
    salva prova contraria.» For public clients, which the sentence does not name: `none`. -/
def drawnUpByClient (c : Client) (binding contraryProved : Bool) : Option Bool :=
  if c.isEnterprise && binding then some (!contraryProved) else none

/-! ## Times -/

/-- Work done for one client. -/
inductive Work where
  | single
  /-- More than one performance under one assignment, agreement, contract, tender or list. -/
  | several (periodic : Bool)
  deriving DecidableEq, Repr

/-- Day from which the limitation of the claim for the fee runs. The end of the relation counts only for a client that is
    one of the enterprises of art. 2; for a public client the sentence is silent: `none`. The second sentence names no client.
    [L:2023:49 art. 5] «La prescrizione del diritto del professionista al pagamento dell'onorario decorre dal momento in
    cui, per qualsiasi causa, cessa il rapporto con l'impresa di cui all'articolo 2 della presente legge. In caso di una
    pluralita' di prestazioni rese a seguito di un unico incarico, convenzione, contratto, esito di gara, predisposizione
    di un elenco di fiduciari o affidamento e non aventi carattere periodico, la prescrizione decorre dal giorno del
    compimento dell'ultima prestazione.» -/
def feeLimitationRunsFrom (c : Client) (w : Work) (relationEnded lastPerformance : Date) : Option Date :=
  match w with
  | .several false => some lastPerformance
  | .single | .several true => if c.isEnterprise then some relationEnded else none

/-- Last day of the limitation of the fee. The law sets no period of its own but refers to the Civil Code:
    [L:2023:49 art. 5] «Per quanto non previsto dal presente articolo, alle convenzioni di cui all'articolo 2 si applicano
    le disposizioni del codice civile.» So `period` is an input; see `Limitation.lean` for the periods of the code. -/
def feeLimitationEnds (c : Client) (w : Work) (relationEnded lastPerformance : Date) (period : Span) : Option Date :=
  (feeLimitationRunsFrom c w relationEnded lastPerformance).map (civilExpiry · period)

/-- Day from which the limitation of the claim against the professional runs, also when the damage shows later: the
    article has no exception.
    [L:2023:49 art. 8] «Il termine di prescrizione per l'esercizio dell'azione di responsabilita' professionale decorre
    dal giorno del compimento della prestazione da parte del professionista.» -/
def liabilityRunsFrom (performed _damageKnown : Date) : Date := performed

/-- FINDING: where the relation with an enterprise outlasts the work, the two limitations of one engagement start on
    different days. The claim of the client starts when the work is done, that of the professional only when the relation ends. -/
theorem fee_claim_starts_later (c : Client) (performed relationEnded damageKnown : Date) (e : c.isEnterprise = true)
    (h : performed < relationEnded) :
    ∃ d, feeLimitationRunsFrom c .single relationEnded performed = some d ∧ liabilityRunsFrom performed damageKnown < d :=
  ⟨relationEnded, by simp [feeLimitationRunsFrom, e], h⟩

/-- Last day for the client to oppose the opinion of the order on the fee.
    [L:2023:49 art. 7] «se il debitore non propone opposizione innanzi all'autorita' giudiziaria, ai sensi dell'articolo
    281-undecies del codice di procedura civile, entro quaranta giorni dalla notificazione del parere stesso a cura del
    professionista»
    The calendar only: the article does not say whether a last day that is a holiday is moved. -/
def opposeOpinionBy (notified : Date) : Date := plainExpiry notified (.days 40)

/-- Whether the opinion of the order is an enforceable title on day `today`. `procedureKept`: issued under L. 241/1990.
    [L:2023:49 art. 7] «il parere di congruita' emesso dall'ordine o dal collegio professionale sul compenso o sugli
    onorari richiesti dal professionista costituisce titolo esecutivo, anche per tutte le spese sostenute e documentate,
    se rilasciato nel rispetto della procedura di cui alla legge 7 agosto 1990, n. 241» -/
def opinionEnforceable (procedureKept opposedInTime : Bool) (notified today : Date) : Prop :=
  procedureKept = true ∧ opposedInTime = false ∧ opposeOpinionBy notified < today

theorem not_enforceable_within_forty_days (k o : Bool) (n t : Date) (h : t ≤ opposeOpinionBy n) :
    ¬ opinionEnforceable k o n t := fun ⟨_, _, e⟩ => Int.not_lt.mpr h e

/-! ## Public clients -/

/-- Whether a professional may work free of charge for a public administration.
    [DLGS:2023:36 art. 8] «Le prestazioni d'opera intellettuale non possono essere rese dai professionisti gratuitamente,
    salvo che in casi eccezionali e previa adeguata motivazione. Salvo i predetti casi eccezionali, la pubblica
    amministrazione garantisce comunque l'applicazione del principio dell'equo compenso secondo le modalita' previste
    dall'articolo 41, commi 15-bis, 15-ter e 15-quater.» -/
def freeWorkAllowed (exceptionalCase : Finding) (reasonsGiven : Bool) : Option Bool :=
  exceptionalCase.decide reasonsGiven false

inductive Award where
  /-- Tender under art. 108, paragraph 2, letter b, of the code of public contracts. -/
  | tender
  /-- Engineering and architecture, awarded under art. 50, paragraph 1, letter b. -/
  | directEngineering
  deriving DecidableEq, Repr

/-- Part of the amount of annex I.13 below which the fee cannot go, in basis points.
    [DLGS:2023:36 art. 41] «per il 65 per cento dell'importo determinato ai sensi del primo periodo, l'elemento relativo al
    prezzo assume la forma di un prezzo fisso» «il restante 35 per cento dell'importo da porre a base di gara puo' essere
    assoggettato a ribasso in sede di presentazione delle offerte»
    [DLGS:2023:36 art. 41] «i corrispettivi determinati secondo le modalita' dell'allegato I.13 possono essere ridotti in
    percentuale non superiore al 20 per cento»
    The amount of the tender includes expenses and charges beside the fee. Not modelled: exclusion of abnormal offers
    (par. 15-ter). -/
def Award.floor : Award → BasisPoints
  | .tender => 6500
  | .directEngineering => 8000

def Award.feeWithinLimits (a : Award) (annexAmount fee : NatCents) : Prop := a.floor * annexAmount ≤ 10000 * fee

instance (a : Award) (x f : NatCents) : Decidable (a.feeWithinLimits x f) := by
  unfold Award.feeWithinLimits; infer_instance

/-- An engineer engaged directly is better protected than one who wins a tender: at 70 per cent of the annex the
    tender is within the law and the direct award is not. -/
theorem seventy_per_cent :
    Award.tender.feeWithinLimits (euros 100000) (euros 70000) ∧
    ¬ Award.directEngineering.feeWithinLimits (euros 100000) (euros 70000) := by decide

end ItalianLaw.Civil.FairPay
