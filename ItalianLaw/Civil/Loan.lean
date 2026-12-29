import ItalianLaw.Civil.Interest
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Loan for use, loan of money, and usury

COVERS RD:1942:262 1803-1822
COVERS L:1996:108 2
COVERS RD:1930:1398 644
LEFT OUT RD:1930:1398 644: cited for what makes interest usurious; penalties, aggravating circumstances and confiscation are missing
LEFT OUT DL:2008:185 2-bis: cited for what counts in the rate; the transitional limit until the average rate was measured in the new way is missing
LEFT OUT DL:2000:394 1: cited for the moment that counts; the substitute rates for fixed-rate loans running at the end of 2000, and the loans of public debt, are missing

Three rules outside the range are read because usury and the cost of a loan depend on them: the authentic
interpretation of L. 108/1996 (D.L. 394/2000, art. 1), the commissions of banks (D.L. 185/2008, art. 2-bis) and early
repayment (D.Lgs. 385/1993, art. 120-ter).
The average rate is an input: it is published every quarter in the Official Gazette for each category of
operations and is in none of these acts. How charges are turned into a yearly rate is not in them either, so the
components of the cost are inputs already referred to a year.
Not modelled: land credit (D.Lgs. 385/1993, art. 40) and consumer credit, which have rules of their own on default
and early repayment. The legal rate, compounding and imputation are in `Civil.Interest`.
-/

namespace ItalianLaw.Civil.Loan

open ItalianLaw.Core

/-! ## Loan for use (*comodato*) -/

/-- [RD:1942:262 art. 1803] «Il comodato e' il contratto col quale una parte consegna all'altra una cosa mobile o immobile,
    affinche' se ne serva per un tempo o per un uso determinato, con l'obbligo di restituire la stessa cosa ricevuta.
    Il comodato e' essenzialmente gratuito.» So a contract with a price is not one, whatever its name. -/
def isLoanForUse (delivered sameThingBack paid : Bool) : Bool := delivered && sameThingBack && !paid

/-- What the parties fixed on the duration. -/
inductive UsePeriod where
  | untilDate (d : Date)
  /-- No date, but the use for which the thing was lent has an end; `over` once it was used as agreed. -/
  | forUse (over : Bool)
  /-- Neither a date nor a use from which one results. -/
  | undetermined
  deriving DecidableEq, Repr

structure UseLoan where
  period : UsePeriod
  /-- The lender asks for the thing. -/
  requested : Bool
  /-- An urgent and unforeseen need of the lender has arisen. -/
  urgentNeed : Finding
  borrowerDead : Bool
  /-- The borrower fails in custody or use, or let a third person use the thing without consent. -/
  dutiesBroken : Bool

/-- Whether the thing must be given back on a day; `none` while the need of the lender is not assessed.
    [RD:1942:262 art. 1809] «Il comodatario e' obbligato a restituire la cosa alla scadenza del termine convenuto o, in
    mancanza di termine, quando se ne e' servito in conformita' del contratto. Se pero', durante il termine convenuto o
    prima che il comodatario abbia cessato di servirsi della cosa, sopravviene un urgente e impreveduto bisogno al
    comodante, questi puo' esigerne la restituzione immediata.»
    [RD:1942:262 art. 1810] «Se non e' stato convenuto un termine ne' questo risulta dall'uso a cui la cosa doveva essere
    destinata, il comodatario e' tenuto a restituirla non appena il comodante la richiede.»
    [RD:1942:262 art. 1811] «In caso di morte del comodatario, il comodante, benche' sia stato convenuto un termine, puo'
    esigere dagli eredi l'immediata restituzione della cosa.»
    [RD:1942:262 art. 1804] «Non puo' concedere a un terzo il godimento della cosa senza il consenso del comodante. Se il
    comodatario non adempie gli obblighi suddetti, il comodante puo' chiedere l'immediata restituzione della cosa,
    oltre al risarcimento del danno.» -/
def UseLoan.returnDue (l : UseLoan) (today : Date) : Option Bool :=
  let ended := match l.period with
    | .untilDate d => decide (d ≤ today)
    | .forUse over => over
    | .undetermined => l.requested
  if ended || (l.requested && (l.borrowerDead || l.dutiesBroken)) then some true
  else if l.requested then l.urgentNeed.decide true false
  else some false

/-- A loan without any term lasts only as long as the lender likes; an agreed date protects the borrower, but not
    from an urgent need. -/
theorem precarious_or_protected (n : Finding) (d t : Date) (h : ¬ d ≤ t) :
    (UseLoan.mk .undetermined true n false false).returnDue t = some true ∧
    (UseLoan.mk (.untilDate d) true .denied false false).returnDue t = some false ∧
    (UseLoan.mk (.untilDate d) true .established false false).returnDue t = some true := by
  simp [UseLoan.returnDue, h, Finding.decide]

/-- How the thing was lost. -/
structure Loss where
  /-- For a cause not imputable to the borrower. -/
  notImputable : Bool
  valuedInContract : Bool
  /-- The borrower could have saved it with a thing of his own, or preferred his own. -/
  ownThingPreferred : Bool
  /-- Used otherwise or longer than allowed. -/
  beyondPermission : Bool
  /-- Proof that it would have perished anyway. -/
  wouldHavePerished : Bool

/-- Whether the borrower bears the loss.
    [RD:1942:262 art. 1805] «Il comodatario e' responsabile se la cosa perisce per un caso fortuito a cui poteva sottrarla
    sostituendola con la cosa propria, o se, potendo salvare una delle due cose, ha preferito la propria. Il
    comodatario che impiega la cosa per un uso diverso o per un tempo piu' lungo di quello a lui consentito, e'
    responsabile della perdita avvenuta per causa a lui non imputabile, qualora non provi che la cosa sarebbe perita
    anche se non l'avesse impiegata per l'uso diverso o l'avesse restituita a tempo debito.»
    [RD:1942:262 art. 1806] «Se la cosa e' stata stimata al tempo del contratto, il suo perimento e' a carico del comodatario,
    anche se avvenuto per causa a lui non imputabile.»
    For an imputable loss: [RD:1942:262 art. 1804] «Il comodatario e' tenuto a custodire e a conservare la cosa con la diligenza
    del buon padre di famiglia.» -/
def Loss.onBorrower (l : Loss) : Bool :=
  !l.notImputable || l.valuedInContract || l.ownThingPreferred || (l.beyondPermission && !l.wouldHavePerished)

/-- Naming a value in the contract shifts every loss to the borrower. -/
theorem valuation_shifts_risk (l : Loss) (h : l.valuedInContract = true) : l.onBorrower = true := by
  simp [Loss.onBorrower, h]

/-- [RD:1942:262 art. 1807] «Se la cosa si deteriora per solo effetto dell'uso per cui e' stata consegnata e senza colpa del
    comodatario, questi non risponde del deterioramento.» -/
def wearOnLender (onlyAgreedUse borrowerAtFault : Bool) : Bool := onlyAgreedUse && !borrowerAtFault

/-- What the lender refunds.
    [RD:1942:262 art. 1808] «Il comodatario non ha diritto al rimborso delle spese sostenute per servirsi della cosa. Egli
    pero' ha diritto di essere rimborsato delle spese straordinarie sostenute per la conservazione della cosa, se
    queste erano necessarie e urgenti.» -/
def refund (_forUse extraordinary : NatCents) (necessaryAndUrgent : Bool) : NatCents :=
  if necessaryAndUrgent then extraordinary else 0

/-- Whether the lender answers for damage by defects of the thing lent for use.
    [RD:1942:262 art. 1812] «il comodante e' tenuto al risarcimento qualora, conoscendo i vizi della cosa, non ne abbia
    avvertito il comodatario» -/
def lenderForUseLiable (knew warned : Bool) : Bool := knew && !warned

/-! ## Loan of money or other fungible things (*mutuo*) -/

/-- [RD:1942:262 art. 1813] «Il mutuo e' il contratto col quale una parte consegna all'altra una determinata quantita' di danaro o
    di altre cose fungibili, e l'altra si obbliga a restituire altrettante cose della stessa specie e qualita'.»
    The borrower becomes owner: [RD:1942:262 art. 1814] «Le cose date a mutuo passano in proprieta' del mutuatario.»
    Before delivery there may be a promise of a loan. -/
def isLoan (delivered fungible sameKindBack : Bool) : Bool := delivered && fungible && sameKindBack

/-- Whether whoever promised a loan can refuse it.
    [RD:1942:262 art. 1822] «puo' rifiutare l'adempimento della sua obbligazione, se le condizioni patrimoniali dell'altro
    contraente sono divenute tali da rendere notevolmente difficile la restituzione, e non gli sono offerte idonee
    garanzie» -/
def mayRefusePromise (repaymentHarder : Finding) (securityOffered : Bool) : Option Bool :=
  if securityOffered then some false else repaymentHarder.decide true false

/-- For whose benefit a term for repayment is presumed.
    [RD:1942:262 art. 1816] «Il termine per la restituzione si presume stipulato a favore di entrambe le parti e, se il mutuo e' a
    titolo gratuito, a favore del mutuatario.» -/
inductive Favoured where
  | both
  | borrower
  deriving DecidableEq, Repr

def termFavours (gratuitous : Bool) : Favoured := if gratuitous then .borrower else .both

/-- What the contract says on the time of repayment. -/
inductive Repayment where
  | onDate (d : Date)
  | nothingFixed
  /-- When the borrower will be able to. -/
  | whenAble
  deriving DecidableEq, Repr

/-- The date fixed by the parties; `none`: a court fixes it.
    [RD:1942:262 art. 1817] «Se non e' fissato un termine per la restituzione, questo e' stabilito dal giudice, avuto riguardo
    alle circostanze. Se e' stato convenuto che il mutuatario paghi solo quando potra', il termine per il pagamento e'
    pure fissato dal giudice.» -/
def Repayment.agreedDate : Repayment → Option Date
  | .onDate d => some d
  | .nothingFixed | .whenAble => none

/-- A loan of money without a term is not due on demand, unlike a loan for use without a term. -/
theorem no_term_differs (n : Finding) (t : Date) :
    Repayment.agreedDate .nothingFixed = none ∧
    (UseLoan.mk .undetermined true n false false).returnDue t = some true := by
  simp [Repayment.agreedDate, UseLoan.returnDue]

/-- Whether the borrower owes the value instead of the things.
    [RD:1942:262 art. 1818] «Se sono state mutuate cose diverse dal danaro, e la restituzione e' divenuta impossibile o
    notevolmente difficile per causa non imputabile al debitore, questi e' tenuto a pagarne il valore» -/
def valueInstead (money impossibleOrHard imputable : Bool) : Bool := !money && impossibleOrHard && !imputable

/-- Whether the lender can ask for the whole after unpaid instalments. One is enough, but the circumstances count.
    [RD:1942:262 art. 1819] «Se e' stata convenuta la restituzione rateale delle cose mutuate e il mutuatario non adempie
    l'obbligo del pagamento anche di una sola rata, il mutuante puo' chiedere, secondo le circostanze, l'immediata
    restituzione dell'intero.» -/
def wholeDue (unpaidInstalments : Nat) (circumstances : Finding) : Option Bool :=
  if unpaidInstalments = 0 then some false else circumstances.decide true false

/-- [RD:1942:262 art. 1820] «Se il mutuatario non adempie l'obbligo del pagamento degli interessi, il mutuante puo' chiedere la
    risoluzione del contratto.» -/
def terminationForInterest (interestDueUnpaid : Bool) : Bool := interestDueUnpaid

/-- Whether the lender of fungible things answers for damage by their defects.
    [RD:1942:262 art. 1821] «Il mutuante e' responsabile del danno cagionato al mutuatario per i vizi delle cose date a prestito,
    se non prova di averli ignorati senza colpa. Se il mutuo e' gratuito, il mutuante e' responsabile solo nel caso in
    cui, conoscendo i vizi, non ne abbia avvertito il mutuatario.» -/
def lenderLiable (gratuitous provesBlamelessIgnorance knew warned : Bool) : Bool :=
  if gratuitous then knew && !warned else !provesBlamelessIgnorance

/-- Whether a clause on a charge for early repayment stands.
    [DLGS:1993:385 art. 120-ter] «E' nullo qualunque patto o clausola, anche posteriore alla conclusione del contratto, con il quale
    si convenga che il mutuatario sia tenuto al pagamento di un compenso o penale o ad altra prestazione a favore del
    soggetto mutuante per l'estinzione anticipata o parziale dei mutui stipulati o accollati a seguito di frazionamento,
    anche ai sensi del decreto legislativo 20 giugno 2005, n. 122, per l'acquisto o per la ristrutturazione di unita'
    immobiliari adibite ad abitazione ovvero allo svolgimento della propria attivita' economica o professionale da parte
    di persone fisiche. La nullita' del patto o della clausola opera di diritto e non comporta la nullita' del
    contratto.» For other loans the articles read here do not decide. -/
def earlyRepaymentChargeStands (naturalPerson buyOrRenovate homeOrOwnActivity : Bool) : Option Bool :=
  if naturalPerson && buyOrRenovate && homeOrOwnActivity then some false else none

/-! ## Usury: the limit -/

/-- Yearly cost of a credit, in basis points of the capital, by component. -/
structure Cost where
  interest : BasisPoints
  commissions : BasisPoints
  /-- Remuneration under any title. -/
  remuneration : BasisPoints
  /-- Expenses linked to the granting of the credit. -/
  expenses : BasisPoints
  taxes : BasisPoints
  deriving DecidableEq, Repr

/-- Rate to compare with the limit.
    [RD:1930:1398 art. 644] «Per la determinazione del tasso di interesse usurario si tiene conto delle commissioni, remunerazioni
    a qualsiasi titolo e delle spese, escluse quelle per imposte e tasse, collegate alla erogazione del credito.»
    [DL:2008:185 art. 2-bis] «Gli interessi, le commissioni e le provvigioni derivanti dalle clausole, comunque denominate, che
    prevedono una remunerazione, a favore della banca, dipendente dall'effettiva durata dell'utilizzazione dei fondi da
    parte del cliente, […] sono comunque rilevanti ai fini dell'applicazione dell'articolo 1815 del codice civile» -/
def Cost.rate (c : Cost) : BasisPoints := c.interest + c.commissions + c.remuneration + c.expenses

/-- Calling interest by another name changes nothing. -/
theorem renaming_is_idle (i c r e t x : BasisPoints) :
    (Cost.mk (i + x) c r e t).rate = (Cost.mk i (c + x) r e t).rate ∧
    (Cost.mk (i + x) c r e t).rate = (Cost.mk i c r (e + x) t).rate := by
  dsimp only [Cost.rate, BasisPoints] at *
  constructor <;> omega

/-- The two wordings of the limit. The first one was replaced by the amendment of 2011. -/
inductive Wording where
  | of1996
  | of2011
  deriving DecidableEq, Repr

/-- Limit above which interest is always usurious, times four (so that a quarter is exact), for the published average rate
    `average` of the category.
    [L:1996:108 art. 2] «e' stabilito nel tasso medio risultante dall'ultima rilevazione pubblicata nella Gazzetta Ufficiale ai
    sensi del comma 1 relativamente alla categoria di operazioni in cui il credito e' compreso, aumentato di un quarto,
    cui si aggiunge un margine di ulteriori quattro punti percentuali. La differenza tra il limite e il tasso medio non
    puo' essere superiore a otto punti percentuali.»
    The first wording is in the notes: [RD:1930:1398 art. 644] «relativamente alla categoria di operazioni in cui il credito e'
    compreso, aumentato della meta'» -/
def limitTimes4 (w : Wording) (average : BasisPoints) : Nat :=
  match w with
  | .of1996 => 6 * average
  | .of2011 => min (5 * average + 1600) (4 * average + 3200)

/-- At an average of 16 per cent the cap of eight points begins to bind. -/
theorem cap_binds_iff (average : BasisPoints) :
    limitTimes4 .of2011 average = 4 * average + 3200 ↔ 1600 ≤ average := by
  simp only [limitTimes4, BasisPoints] at *; omega

/-- FINDING: the amendment of 2011 is not a relaxation for all, nor a tightening for all. Below an average of 16 per cent
    the new limit is higher than the old one, above it lower; at 16 per cent both are 24. -/
theorem amendment_turns_at_sixteen (average : BasisPoints) :
    (limitTimes4 .of1996 average < limitTimes4 .of2011 average ↔ average < 1600) ∧
    (limitTimes4 .of2011 average < limitTimes4 .of1996 average ↔ 1600 < average) ∧
    limitTimes4 .of1996 1600 = 4 * 2400 ∧ limitTimes4 .of2011 1600 = 4 * 2400 := by
  refine ⟨?_, ?_, by decide, by decide⟩ <;> simp only [limitTimes4, BasisPoints] at * <;> omega

/-- A higher average never lowers the limit, and the limit is always more than four points and at most eight points above
    a positive average. -/
theorem limit_bounds (a b : BasisPoints) (h : a ≤ b) (ha : 0 < a) :
    limitTimes4 .of2011 a ≤ limitTimes4 .of2011 b ∧ 4 * (a + 400) < limitTimes4 .of2011 a ∧
    limitTimes4 .of2011 a ≤ 4 * (a + 800) := by
  simp only [limitTimes4, BasisPoints] at *; omega

/-! ## Usury: what is usurious, and the effect on the loan -/

/-- Terms of a credit as they were when they were agreed: the average rate and the wording are those of that moment.
    [DL:2000:394 art. 1] «Ai fini dell'applicazione dell'articolo 644 del codice penale e dell'articolo 1815, secondo comma, del
    codice civile, si intendono usurari gli interessi che superano il limite stabilito dalla legge nel momento in cui essi
    sono promessi o comunque convenuti, a qualunque titolo, indipendentemente dal momento del loro pagamento.»
    [DL:2000:394 art. 1] «Le disposizioni legislative in materia di limiti di tassi di interesse non si applicano ai finanziamenti ed
    ai prestiti, in essere alla data di entrata in vigore del presente decreto, concessi o ricevuti in applicazione di leggi
    speciali in materia di debito pubblico»: these are outside the model. -/
structure Credit where
  cost : Cost
  wording : Wording
  averageThen : BasisPoints
  /-- Out of proportion with the money or the service, given the facts and the average rate for similar operations. -/
  disproportionate : Finding
  /-- Whoever gave or promised was in economic or financial difficulty. -/
  inDifficulty : Finding

def Credit.aboveLimit (c : Credit) : Prop := limitTimes4 c.wording c.averageThen < 4 * c.cost.rate

instance (c : Credit) : Decidable c.aboveLimit := inferInstanceAs (Decidable (_ < _))

/-- Whether the interest is usurious; `none` below the limit while disproportion or difficulty is not assessed.
    [RD:1930:1398 art. 644] «La legge stabilisce il limite oltre il quale gli interessi sono sempre usurari. Sono altresi' usurari
    gli interessi, anche se inferiori a tale limite, e gli altri vantaggi o compensi che, avuto riguardo alle concrete
    modalita' del fatto e al tasso medio praticato per operazioni similari, risultano comunque sproporzionati rispetto alla
    prestazione di denaro o di altra utilita', ovvero all'opera di mediazione, quando chi li ha dati o promessi si trova in
    condizioni di difficolta' economica o finanziaria.» -/
def Credit.usurious (c : Credit) : Option Bool :=
  if c.aboveLimit then some true
  else match c.disproportionate, c.inDifficulty with
    | .established, .established => some true
    | .denied, _ | _, .denied => some false
    | _, _ => none

/-- Above the limit nothing else matters; below it both further facts are needed. -/
theorem usurious_iff (c : Credit) :
    c.usurious = some true ↔ c.aboveLimit ∨ (c.disproportionate = .established ∧ c.inDifficulty = .established) := by
  unfold Credit.usurious
  by_cases h : c.aboveLimit
  · simp [h]
  · cases hd : c.disproportionate <;> cases hi : c.inDifficulty <;> simp [h]

/-- The limit is not a safe harbour: every rate, however low, is usurious if the two facts are established. -/
theorem no_safe_harbour (cost : Cost) (w : Wording) (a : BasisPoints) :
    (Credit.mk cost w a .established .established).usurious = some true :=
  (usurious_iff _).2 (Or.inr ⟨rfl, rfl⟩)

/-- Interest rate the borrower owes on a loan, given the legal rate; `none` while usury is open.
    [RD:1942:262 art. 1815] «Salvo diversa volonta' delle parti, il mutuatario deve corrispondere gli interessi al mutuante. Per la
    determinazione degli interessi si osservano le disposizioni dell'art. 1284. Se sono convenuti interessi usurari, la
    clausola e' nulla e non sono dovuti interessi.»
    `agreed` is the agreed rate of interest alone (`none`: no rate agreed), and `excluded` says that the parties wanted no
    interest. The rule of art. 1284 on the written form is `Interest.conventionalRate`. The article speaks of interest;
    what becomes of commissions and expenses it does not say.
    If no rate was agreed, `usurious` is about the other charges (`some false` if there are none). Whether usurious charges
    alone also cancel the legal interest is left open (`none`): the article speaks of agreed usurious interest, while
    commissions count for its application (see `Cost.rate`). -/
def interestDue (legal : BasisPoints) (excluded : Bool) (agreed : Option BasisPoints) (written : Bool)
    (usurious : Option Bool) : Option BasisPoints :=
  if excluded then some 0
  else match agreed with
    | none => if usurious = some false then some legal else none
    | some r => usurious.map fun u => if u then 0 else Interest.conventionalRate legal (some r) written

/-- A loan is not free by silence: without usurious charges interest is owed at the legal rate. -/
theorem silence_bears_interest (legal : BasisPoints) (w : Bool) :
    interestDue legal false none w (some false) = some legal := rfl

/-- FINDING: the two sanctions differ. An oral rate above the legal one falls to the legal rate, a usurious one to
    zero: with a legal rate above zero, the lender who agreed usury is worse off than one who agreed nothing or did not
    write. -/
theorem usury_worse_than_no_writing (legal r : BasisPoints) (w : Bool) (hr : legal < r) (hl : 0 < legal) :
    interestDue legal false (some r) false (some false) = some legal ∧
    interestDue legal false (some r) w (some true) = some 0 ∧
    (0 : Nat) < legal := by
  have hr' : legal < r := hr
  exact ⟨by simp [interestDue, Interest.conventionalRate, hr'], by simp [interestDue], hl⟩

/-- A worked case with an arbitrary average of 10 per cent, not a published one: the limit is 16,5 per cent. An interest of 14 with 2 of
    commissions stays below it, one more point of expenses goes over, and taxes do not count. -/
theorem worked_case :
    limitTimes4 .of2011 1000 = 4 * 1650 ∧
    ¬ (Credit.mk ⟨1400, 200, 0, 0, 300⟩ .of2011 1000 .unassessed .unassessed).aboveLimit ∧
    (Credit.mk ⟨1400, 200, 0, 100, 0⟩ .of2011 1000 .unassessed .unassessed).aboveLimit := by decide

end ItalianLaw.Civil.Loan
