import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Supplementary pensions: joining, contributions, benefits, advances, transfer

D.Lgs. 5 December 2005, n. 252, artt. 8 and 11 to 14. "TFR" is the severance pay of art. 2120 of the Civil Code.

Artt. 11 and 14: Normattiva gives their wording as in force until 31 December 2026 only, because their tax paragraphs move on
1 January 2027 to artt. 258 and 259 of the new income tax code, D.Lgs. 117/2026, which art. 376 of that code repeals here. What
those two articles repeat is quoted from the code; it has the same figures as the paragraphs it replaces. The other paragraphs of
artt. 11 and 14 are not repealed there; their words are given between double quotes ("…") and are not checked by
`check_quotes.py`. No later wording of them was at hand.

So the definitions on benefits, advances, redemption and tax answer for 2026 by artt. 11 and 14 and from 2027 by artt. 258 and 259 and by the
paragraphs of artt. 11 and 14 that art. 376 of the code does not repeal; the answers are the same.

Dates: the rules on automatic membership, on the fixed-term annuity and on withdrawals apply from 1 July 2026, those on payment in instalments and on
the employer's contribution after a transfer from 31 October 2026. What held before is not modelled, except where a comment says so.
Members of old funds employed before 29 April 1993 have rules of their own on capital and tax (art. 23, par. 7), see `greatestCapital`.

    COVERS DLGS:2005:252 8, 12, 13
    COVERS DLGS:2026:117 258, 259
    LEFT OUT DLGS:2005:252 8: who pays (1), public employees (3), dependants (5), housewives and payments by card (12), lines of investment (13), how contributions are measured (2), contributions the employer adds of his own will (10)
    LEFT OUT DLGS:2005:252 11, 14: see above; also the count of remaining years by ISTAT, schemes for life annuities, and funds' own rules
    LEFT OUT DLGS:2005:252 13: the pension age of those without income from work
    LEFT OUT DLGS:2026:117 258: which part of a benefit is taxable, by periods of accrual, and who withholds
    LEFT OUT DLGS:2005:252 23: transition of 2007, tax on amounts accrued before 2007, public employees
    LEFT OUT DLGS:2026:117 259: public employees
-/

namespace ItalianLaw.Business.PensionFunds

open ItalianLaw.Core

/-! ## Membership on first employment, from 1 July 2026 -/

/-- [DLGS:2005:252 art. 8] «le presenti disposizioni si applicano a decorrere dal 1° luglio 2026» stands in the note on the changes made
    by L. 199/2025. -/
def newRulesFrom : Date := ⟨2026, 7, 1⟩

/-- Whether a worker becomes a member without a choice of his own.
    [DLGS:2005:252 art. 8] «I lavoratori dipendenti del settore privato di prima assunzione, esclusi i lavoratori domestici, aderiscono
    automaticamente alla previdenza complementare secondo le modalita' di cui ai commi 7-bis e 7-ter, salvo quanto previsto dal comma
    7-quater», and for a worker employed before who belongs to a fund: «entro sessanta giorni dalla data di assunzione, a quale forma
    pensionistica complementare conferire il TFR maturando da tale data, precisando che in difetto si applica il meccanismo di adesione automatica
    di cui ai commi da 7 a 7-ter». `choseInTime`: he renounced or chose another fund within the sixty days. `none`: hired before the new
    rules. Reading adopted: domestic workers stay outside on a later employment too, since the mechanism is that of paragraph 7. -/
def automaticMember (hired : Date) (privateEmployee firstEmployment memberAlready domestic choseInTime : Bool) : Option Bool :=
  if hired < newRulesFrom then none
  else some (privateEmployee && (firstEmployment || memberAlready) && !domestic && !choseInTime)

/-- A member of a fund who changes his employer and stays silent is taken in like a first employee. -/
theorem silent_after_change (h : Date) (k : ¬ h < newRulesFrom) : automaticMember h true false true false false = some true ∧
    automaticMember h true false false false false = some false := by simp [automaticMember, k]

/-- Last day for the choice, from the first employment or, for a member of a fund, from the new one. [DLGS:2005:252 art. 8] «Entro sessanta giorni dalla data di prima assunzione il lavoratore puo' comunque
    scegliere di rinunciare all'adesione automatica e conferire l'intero importo del TFR maturando a un'altra forma di previdenza
    complementare dallo stesso liberamente prescelta ovvero mantenere il TFR secondo il regime di cui all'articolo 2120 del codice
    civile. Tale scelta puo' essere successivamente revocata» -/
def choiceUntil (hired : Date) : Date := plainExpiry hired (.days 60)

/-- A form that leaves the new worker fewer days to renounce takes away what the paragraph gives him. -/
def choicePeriodCompliant (hired lastDayGiven : Date) : Bool := decide (choiceUntil hired ≤ lastDayGiven)

theorem thirty_days_are_too_few : choicePeriodCompliant ⟨2027, 1, 11⟩ (Date.addDays ⟨2027, 1, 11⟩ 30) = false ∧
    choicePeriodCompliant ⟨2027, 1, 11⟩ ⟨2027, 3, 12⟩ = true := by decide

/-- Where the automatic member goes. -/
inductive Destination where
  | onlyFundOfAgreements
  | fundNamedByCompanyAgreement
  | fundWithMostWorkersOfFirm
  /-- The residual fund of the decree of 31 March 2020, n. 85, with the whole TFR. -/
  | residualFund
  deriving DecidableEq, Repr

/-- `funds`: number of collective funds that the agreements for the firm provide for.
    [DLGS:2005:252 art. 8] «opera verso la forma pensionistica collettiva prevista dagli accordi o dai contratti collettivi, anche
    territoriali o aziendali. In caso di presenza di piu' forme pensionistiche di cui al precedente periodo, la forma pensionistica
    complementare di destinazione e' quella alla quale abbia aderito il maggior numero di lavoratori dell'azienda, salvo diverso accordo
    aziendale.», «In assenza degli accordi o dei contratti di cui al comma 7-bis, la forma pensionistica complementare di destinazione
    dell'adesione automatica e' quella residuale» -/
def destination (funds : Nat) (companyAgreementNamesOne : Bool) : Destination :=
  match funds with
  | 0 => .residualFund
  | 1 => .onlyFundOfAgreements
  | _ => if companyAgreementNamesOne then .fundNamedByCompanyAgreement else .fundWithMostWorkersOfFirm

/-- The employer has no choice of his own: a fund outside the agreements, such as an open fund he prefers, is never the destination. -/
theorem no_choice_of_employer (n : Nat) (b : Bool) : destination n b = .residualFund ↔ n = 0 := by
  match n with
  | 0 => simp [destination]
  | 1 => simp [destination]
  | n + 2 => cases b <;> simp [destination]

/-- Whether the automatic member must pay a contribution of his own.
    [DLGS:2005:252 art. 8] «Cio' comporta la devoluzione dell'intero TFR e della contribuzione a carico del datore di lavoro e del lavoratore
    nella misura definita dagli accordi. La contribuzione a carico del lavoratore non e' obbligatoria nel caso in cui la retribuzione annuale
    lorda corrisposta dal datore di lavoro risulti inferiore al valore pari all'assegno sociale». In the residual fund paragraph 7-ter
    speaks of the TFR only. -/
def workerContributionDue (d : Destination) (yearlyPay socialAllowance : NatCents) : Bool :=
  d != .residualFund && decide (socialAllowance ≤ yearlyPay)

/-- First month (year, month) in which the employer pays to the fund, and what the payments cover.
    [DLGS:2005:252 art. 8] «ne da' comunicazione alla forma pensionistica complementare di destinazione e inizia a effettuare i relativi
    versamenti dal mese successivo alla scadenza dei sessanta giorni di cui al comma 7-quater. Tali versamenti comprendono quanto dovuto
    dalla data di prima assunzione e l'adesione decorre da detta data». -/
def firstPayment (hired : Date) : Int × Nat :=
  let e := choiceUntil hired
  if e.month = 12 then (e.year + 1, 1) else (e.year, e.month + 1)

theorem first_payment_example : firstPayment ⟨2027, 1, 11⟩ = (2027, 4) ∧ firstPayment ⟨2026, 10, 15⟩ = (2027, 1) := by decide

/-- Whether the employer handled the automatic membership as the same paragraph wants: the fund is told, the payments begin in the month of
    `firstPayment` and go back to the day of employment.
    [DLGS:2005:252 art. 8] «In caso di adesione automatica di cui al comma 7, il datore di lavoro ne da' comunicazione alla forma pensionistica
    complementare di destinazione» -/
def automaticMembershipHandled (hired : Date) (fundTold : Bool) (paidIn : Int × Nat) (backToHiring : Bool) : Bool :=
  fundTold && paidIn == firstPayment hired && backToHiring

/-- Steps of the employer on engagement of a worker, from 1 July 2026. -/
structure Engagement where
  firstEmployment : Bool
  /-- Collective agreements that apply. -/
  toldAgreements : Bool
  toldAutomaticMembership : Bool
  toldDestination : Bool
  toldChoicesAndTimes : Bool
  /-- For others than first employees: the earlier choice was checked and a declaration was taken. -/
  earlierChoiceDeclared : Bool
  /-- Such a worker belongs to a fund already. -/
  memberAlready : Bool
  /-- He was told that he has sixty days to name the fund for the TFR and what happens otherwise. -/
  toldSixtyDays : Bool
  /-- The worker made a declaration of choice. -/
  declared : Bool
  declarationKept : Bool
  copyGiven : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2005:252 art. 8] «Al momento della prima assunzione il datore di lavoro fornisce informativa al lavoratore sugli accordi collettivi
    applicabili in tema di previdenza complementare, sul meccanismo di adesione automatica, sulla forma pensionistica complementare
    destinataria dell'adesione automatica, sulle diverse scelte disponibili e sulla relativa tempistica.», «Il datore di lavoro deve conservare
    la dichiarazione resa dal lavoratore, al quale ne rilascia copia.», «Con riferimento ai lavoratori non di prima assunzione, contestualmente
    all'assunzione, il datore di lavoro e' tenuto a fornire informativa al lavoratore sugli accordi collettivi applicabili in tema di previdenza
    complementare e a verificare quale sia stata la scelta in precedenza compiuta dal lavoratore in merito alla previdenza complementare,
    facendosi rilasciare apposita dichiarazione. Nel caso in cui il lavoratore abbia in essere un'adesione a una forma pensionistica
    complementare, il datore di lavoro fornisce informativa al lavoratore circa la possibilita' per lo stesso di indicare, entro sessanta
    giorni dalla data di assunzione, a quale forma pensionistica complementare conferire il TFR maturando da tale data, precisando che in
    difetto si applica il meccanismo di adesione automatica». The keeping of the declaration and the copy stand in the paragraph on first
    employment. -/
def Engagement.compliant (e : Engagement) : Bool :=
  if e.firstEmployment then
    e.toldAgreements && e.toldAutomaticMembership && e.toldDestination && e.toldChoicesAndTimes &&
      (!e.declared || (e.declarationKept && e.copyGiven))
  else e.toldAgreements && e.earlierChoiceDeclared && (!e.memberAlready || e.toldSixtyDays)

/-- Where the money of those who did not choose is invested.
    [DLGS:2005:252 art. 8] «Gli statuti e i regolamenti delle forme pensionistiche complementari prevedono che i contributi e le quote di TFR
    pervenuti a seguito di adesioni non esplicite siano investiti in percorsi o linee di investimento caratterizzati da differenti profili di
    rischiorendimento, tenendo conto in particolare dell'orizzonte temporale dell'investimento e dell'eta' anagrafica dell'aderente» -/
def silentMembersInvested (differentRiskProfiles byHorizon byAge : Bool) : Bool := differentRiskProfiles && byHorizon && byAge

/-! ## Contributions -/

/-- Share of the TFR, in basis points, that goes to the fund of a member by agreement. `least`: percentage set by the agreements.
    [DLGS:2005:252 art. 8] «Gli accordi possono anche stabilire la percentuale minima di TFR maturando da destinare a previdenza complementare.
    In assenza di tale indicazione il conferimento e' totale.» -/
def leastTfrShare (least : Option BasisPoints) : BasisPoints := least.getD 10000

/-- The same for one who was first insured in the public scheme before 29 April 1993 and whose agreements do not provide for TFR at all, on a later
    employment. [DLGS:2005:252 art. 8] «per i lavoratori di prima iscrizione alla previdenza obbligatoria in data antecedente al 29 aprile 1993
    per i quali gli accordi non prevedano la destinazione del TFR a previdenza complementare, in misura non inferiore al 50 per cento» -/
def leastTfrShareOldInsured : BasisPoints := 5000

/-- Whether the employer owes his contribution to the fund that the worker chose. For automatic members the contributions of both are those of the
    agreements, and the employer's does not fall away with that of a low-paid worker (`workerContributionDue`).
    [DLGS:2005:252 art. 8] «Nel caso in cui il lavoratore intenda contribuire alla forma pensionistica complementare e qualora abbia diritto ad
    un contributo del datore di lavoro in base ad accordi collettivi, anche aziendali, detto contributo affluisce alla forma pensionistica
    prescelta dal lavoratore stesso, nei limiti e secondo le modalita' stabilite dai predetti contratti o accordi.»; with the TFR alone:
    «non comporta l'obbligo della contribuzione a carico del lavoratore e del datore di lavoro». -/
def employerContributionFollows (workerContributes entitledByAgreement : Bool) : Bool := workerContributes && entitledByAgreement

/-- Contribution after the pension age. [DLGS:2005:252 art. 8] «a condizione che l'aderente, alla data del pensionamento, possa far valere almeno
    un anno di contribuzione a favore delle forme di previdenza complementare» -/
def mayContinueAfterPensionAge (yearsContributed : Nat) : Bool := decide (1 ≤ yearsContributed)

/-- Yearly amount of contributions that may be deducted from income, in cents.
    [DLGS:2005:252 art. 8] «per un importo non superiore ad euro 5.164,57», «A decorrere dal periodo d'imposta 2026, il limite di cui al primo
    periodo e' innalzato a euro 5.300». The employer's contributions count, and so do the sums he sets
    aside: «si tiene conto anche delle quote accantonate dal datore di lavoro ai fondi di previdenza di cui all'articolo 105, comma 1, del citato
    TUIR» (part of `employerPaid` below). -/
def deductionLimit (taxYear : Nat) : NatCents := if 2026 ≤ taxYear then euros 5300 else 516457

def deductible (taxYear : Nat) (workerPaid employerPaid : NatCents) : NatCents := min (workerPaid + employerPaid) (deductionLimit taxYear)

/-- Extra deduction for those first employed after the decree came into force, in each of the twenty years after the fifth of membership.
    `unused`: contributions deductible in the first five years and not paid, as far as not yet used.
    [DLGS:2005:252 art. 8] «Ai lavoratori di prima occupazione successiva alla data di entrata in vigore del presente decreto e, limitatamente ai
    primi cinque anni di partecipazione alle forme pensionistiche complementari, e' consentito, nei venti anni successivi al quinto anno di
    partecipazione a tali forme, dedurre dal reddito complessivo contributi eccedenti il limite di cui al comma 4 pari all'ammontare
    complessivo dei contributi deducibili nei primi cinque anni di partecipazione ma non effettivamente versati e comunque per un importo non
    superiore alla meta' del predetto limite annuo di cui al comma 4»
    Before 2026 the paragraph printed its own figure, repeated in L. 199/2025, art. 1(201): "per un importo non superiore a
    2.582,29 euro annui".
    Reading adopted: the new words hold for the whole tax year 2026, like the new limit; the note to art. 8 applies them from 1 July 2026. -/
def extraDeduction (taxYear yearOfMembership : Nat) (unused : NatCents) : NatCents :=
  if 5 < yearOfMembership ∧ yearOfMembership ≤ 25 then min unused (if taxYear < 2026 then 258229 else deductionLimit taxYear / 2) else 0

/-- From 2026 at most one and a half limits in a year; before, one cent more, by the rounding of the printed figure. -/
theorem extra_deduction_bound (t y u : Nat) (h : 2026 ≤ t) : 2 * extraDeduction t y u ≤ deductionLimit t := by
  unfold extraDeduction; dsimp only [NatCents]; rw [ite_eq_right (Nat.not_lt.mpr h)]; split <;> omega

/-- Last day on which the member tells the fund what he did not deduct.
    [DLGS:2005:252 art. 8] «entro il 31 dicembre dell'anno successivo a quello in cui e' stato effettuato il versamento, ovvero, se antecedente,
    alla data in cui sorge il diritto alla prestazione» -/
def notDeductedBy (yearPaid : Int) (rightArises : Option Date) : Date :=
  let last : Date := ⟨yearPaid + 1, 12, 31⟩
  match rightArises with
  | some d => Date.min last d
  | none => last

/-! ## Open funds and individual plans -/

/-- [DLGS:2005:252 art. 12] «l'adesione ai fondi pensione aperti puo' avvenire, oltre che su base individuale, anche su base collettiva»; the
    fund needs a licence and rules approved beforehand: «Ferma restando l'applicazione delle norme del presente decreto legislativo in tema di
    finanziamento, prestazioni e trattamento tributario, l'autorizzazione alla costituzione e all'esercizio e' rilasciata, ai sensi
    dell'articolo 4, comma 3, dalla COVIP», «redatti in base alle direttive impartite dalla COVIP e dalla stessa preventivamente approvati». -/
def openFundMayTakeMembers (licensed rulesApproved _collective : Bool) : Bool := licensed && rulesApproved

/-- An individual plan made through a life insurance contract.
    [DLGS:2005:252 art. 13] «contratti di assicurazione sulla vita, stipulati con imprese di assicurazioni autorizzate», «sono corredati da un
    regolamento, redatto in base alle direttive impartite dalla COVIP e dalla stessa preventivamente approvato», «recante disposizioni circa
    le modalita' di partecipazione, il trasferimento delle posizioni individuali verso altre forme pensionistiche, la comparabilita' dei costi e
    dei risultati di gestione e la trasparenza dei costi e delle condizioni contrattuali nonche' le modalita' di comunicazione, agli iscritti e
    alla COVIP, delle attivita' della forma pensionistica e della posizione individuale. Il suddetto regolamento e' parte integrante dei
    contratti medesimi. Le condizioni generali dei contratti devono essere comunicate dalle imprese assicuratrici alla COVIP, prima della loro
    applicazione. Le risorse delle forme pensionistiche individuali di cui al comma 1, lettera b), costituiscono patrimonio autonomo e
    separato» -/
structure IndividualPlan where
  insurerAuthorised : Bool
  rulesApproved : Bool
  /-- They cover all of this: how to take part, transfer, comparable costs and results, clear costs and conditions, reports to members and COVIP. -/
  rulesCoverTransferAndCosts : Bool
  conditionsSentBeforeUse : Bool
  assetsSeparate : Bool
  deriving DecidableEq, Repr

def IndividualPlan.compliant (p : IndividualPlan) : Bool :=
  p.insurerAuthorised && p.rulesApproved && p.rulesCoverTransferAndCosts && p.conditionsSentBeforeUse && p.assetsSeparate

/-- Whether a clause that binds the member to the agreed contribution for the whole time agrees with the article; what becomes of such a clause it does
    not say.
    [DLGS:2005:252 art. 13] «L'ammontare dei contributi, definito anche in misura fissa all'atto dell'adesione, puo' essere successivamente
    variato.» -/
def contributionLockStands : Bool := false

/-! ## Benefits (art. 11) -/

/-- Right to the pension. Art. 11(2): "al momento della maturazione dei requisiti di accesso alle prestazioni stabiliti nel regime
    obbligatorio di appartenenza, con almeno cinque anni di partecipazione alle forme pensionistiche complementari"; "Il predetto termine
    e' ridotto a tre anni per il lavoratore il cui rapporto di lavoro in corso cessa per motivi indipendenti dal fatto che lo stesso
    acquisisca il diritto a una pensione complementare e che si sposta tra Stati membri dell'Unione europea". Art. 11(9) counts all periods for
    which there was no total redemption. `movesWithinUnion`: both conditions of the second sentence. -/
def pensionRight (publicRequirementsMet movesWithinUnion : Bool) (years : Nat) : Bool :=
  publicRequirementsMet && decide ((if movesWithinUnion then 3 else 5) ≤ years)

/-- Greatest part paid as capital, in cents. Art. 11(3): "possono essere erogate in capitale, secondo il valore attuale, fino ad un massimo del
    50 per cento del montante finale accumulato, e in rendita vitalizia. Nel computo dell'importo complessivo erogabile in capitale sono
    detratte le somme erogate a titolo di anticipazione per le quali non si sia provveduto al reintegro. Nel caso in cui la rendita
    vitalizia derivante dalla conversione di almeno il 70 per cento del montante finale sia inferiore al 50 per cento dell'assegno sociale
    […], la prestazione puo' essere interamente erogata in capitale". `annuity70`: yearly annuity from the conversion of 70 per cent. The
    allowance must be taken for the same time as the annuity. The words apply from 1 July 2026; the 60 per cent of L. 199/2025 never applied:
    [DL:2026:62 art. 16-ter] «le parole: "60 per cento" sono sostituite dalle seguenti: "50 per cento". La disposizione di cui al presente comma si
    applica a decorrere dal termine del 1° luglio 2026»
    Not for members of old funds: [DLGS:2005:252 art. 23] «Per i lavoratori assunti antecedentemente al 29 aprile 1993 e che entro tale data risultino
    iscritti a forme pensionistiche complementari istituite alla data di entrata in vigore dalla legge 23 ottobre 1992, n. 421», «ferma restando la
    possibilita' di richiedere la liquidazione della intera prestazione pensionistica complementare in capitale» (`wholeCapitalForOldMember`). -/
def greatestCapital (finalAmount advancesNotRepaid annuity70 socialAllowance : NatCents) : NatCents :=
  if 2 * annuity70 < socialAllowance then finalAmount else finalAmount / 2 - advancesNotRepaid

/-- Whether the exception of art. 23, par. 7 opens the whole benefit as capital, whatever the annuity. -/
def wholeCapitalForOldMember (hired joinedOldFund : Date) : Bool := decide (hired < ⟨1993, 4, 29⟩) && decide (joinedOldFund ≤ ⟨1993, 4, 29⟩)

/-- An annuity of exactly half the allowance does not open the way to capital alone. -/
theorem half_allowance_is_not_below (f a s : Nat) : greatestCapital f a s (2 * s) = f / 2 - a := by simp [greatestCapital]

/-- Other forms in place of the life annuity. Art. 11(3-bis): "nelle forme a contribuzione definita"; "rendita a durata definita, per un numero di
    anni pari alla vita attesa residua"; "prelievi liberamente determinabili nei limiti di cui al comma 3-quater"; "erogazione frazionata del
    montante accumulato per un periodo non inferiore a cinque anni". -/
inductive Payout where
  | lifeAnnuity
  | fixedTermAnnuity (years remainingLife : Nat)
  /-- `instalmentsDue`: instalments of the fixed-term annuity fallen due and not drawn. -/
  | withdrawal (amount instalmentsDue : NatCents)
  | instalments (years : Nat)
  deriving DecidableEq, Repr

/-- First day of each form; `none`: the texts at hand set no first day. The note to art. 11 on L. 199/2025, art. 1(202): "si applicano a decorrere dal 1° luglio
    2026, fatta eccezione per la disposizione di cui alla lettera c) del medesimo comma 201 nonche' per l'erogazione frazionata del montante
    accumulato per un periodo non inferiore a cinque anni, di cui alla lettera b), numero 2), capoverso 3-bis, del suddetto comma 201, che si
    applicano a decorrere dal 31 ottobre 2026". -/
def Payout.firstDay : Payout → Option Date
  | .lifeAnnuity => none
  | .fixedTermAnnuity _ _ | .withdrawal _ _ => some newRulesFrom
  | .instalments _ => some ⟨2026, 10, 31⟩

def Payout.allowed (day : Date) (definedContribution : Bool) (p : Payout) : Bool :=
  (p.firstDay.all fun f => decide (f ≤ day)) &&
  match p with
  | .lifeAnnuity => true
  | .fixedTermAnnuity y r => definedContribution && y == r
  | .withdrawal a i => definedContribution && decide (a ≤ i)
  | .instalments y => definedContribution && decide (5 ≤ y)

/-- A fund that paid in five yearly instalments in September 2026 was early; from 31 October it may. -/
theorem instalments_from_october : (Payout.instalments 5).allowed ⟨2026, 9, 15⟩ true = false ∧
    (Payout.instalments 5).allowed ⟨2026, 10, 31⟩ true = true ∧ (Payout.instalments 4).allowed ⟨2027, 1, 1⟩ true = false := by decide

/-- How the fund carries out the new forms. Art. 11(3-quinquies): "sono erogate direttamente dalla forma pensionistica complementare e il relativo montante e'
    mantenuto in gestione. In caso di morte del beneficiario di una delle prestazioni di cui al comma 3-bis, il montante residuo e' riscattato dai
    soggetti dallo stesso indicati al momento dell'esercizio dell'opzione". `restToNamed`: true also if nobody died. For the life annuity
    art. 11(5) lets the schemes provide for a rest and does not order it. -/
def Payout.carriedOutRightly (paidByFundItself restKeptInManagement restToNamed : Bool) : Payout → Bool
  | .lifeAnnuity => true
  | _ => paidByFundItself && restKeptInManagement && restToNamed

/-- Early temporary annuity (RITA). Art. 11(4): "Ai lavoratori che cessino l'attivita' lavorativa e maturino l'eta' anagrafica per la pensione di
    vecchiaia nel regime obbligatorio di appartenenza entro i cinque anni successivi, e che abbiano maturato alla data di presentazione della
    domanda […] un requisito contributivo complessivo di almeno venti anni nei regimi obbligatori di appartenenza, le prestazioni delle forme
    pensionistiche complementari, con esclusione di quelle in regime di prestazione definita, possono essere erogate, in tutto o in parte";
    art. 11(4-bis): "ai lavoratori che risultino inoccupati per un periodo di tempo superiore a ventiquattro mesi e che maturino l'eta' anagrafica
    per la pensione di vecchiaia nel regime obbligatorio di appartenenza entro i dieci anni successivi", which does not repeat the twenty
    years. Months to the pension age and months without work. -/
def earlyAnnuity (definedBenefit stoppedWork : Bool) (monthsToPensionAge contributionYears monthsUnemployed : Nat) : Bool :=
  !definedBenefit && ((stoppedWork && decide (monthsToPensionAge ≤ 60) && decide (20 ≤ contributionYears)) ||
    (decide (24 < monthsUnemployed) && decide (monthsToPensionAge ≤ 120)))

/-! ## Advances -/

inductive Reason where
  /-- Therapies and extraordinary operations recognised by the public health bodies, for very grave situations. -/
  | health (recognised : Bool)
  /-- Purchase of the first home by notarial deed, or works on it documented as the rules want. -/
  | firstHome (documented : Bool)
  | otherNeeds
  deriving DecidableEq, Repr

inductive ForWhom where | self | spouse | child | another
  deriving DecidableEq, Repr

/-- Whether an advance may be asked for. Amounts in cents: the individual position, the sum asked for. In 2026 the same words are in art. 11(7) and (8).
    [DLGS:2026:117 art. 258] «in qualsiasi momento, per un importo non superiore al 75 per cento, per spese sanitarie a seguito di gravissime
    situazioni relative a se', al coniuge e ai figli per terapie e interventi straordinari riconosciuti dalle competenti strutture pubbliche»,
    «decorsi otto anni di iscrizione, per un importo non superiore al 75 per cento, per l'acquisto della prima casa di abitazione per se' o per i
    figli, documentato con atto notarile, o per la realizzazione degli interventi», «relativamente alla prima casa di abitazione»,
    «decorsi otto anni di iscrizione, per un importo non superiore al 30 per cento, per ulteriori esigenze degli aderenti».
    `earlier`: advances taken before and not repaid; `paid`: all payments with their gains:
    [DLGS:2026:117 art. 258] «Le somme percepite a titolo di anticipazione non possono mai eccedere, complessivamente, il 75 per cento del totale
    dei versamenti, comprese le quote del TFR, maggiorati delle plusvalenze tempo per tempo realizzate, effettuati alle forme
    pensionistiche complementari». Reading adopted: a sum paid back no longer counts among the sums received; the other reading counts it.
    `none`: other needs that are those of a relative; whether they are needs of the member the words do not settle. -/
def advanceAllowed (r : Reason) (w : ForWhom) (yearsOfMembership : Nat) (position asked earlier paid : NatCents) : Option Bool :=
  let within := decide (4 * (earlier + asked) ≤ 3 * paid)
  match r with
  | .health rec => some (within && rec && w != .another && decide (4 * asked ≤ 3 * position))
  | .firstHome doc => some (within && doc && (w == .self || w == .child) && decide (8 ≤ yearsOfMembership) && decide (4 * asked ≤ 3 * position))
  | .otherNeeds =>
      if within && decide (8 ≤ yearsOfMembership) && decide (10 * asked ≤ 3 * position) then (if w = .self then some true else none) else some false

/-- Refusing an advance for health because the member joined less than eight years ago is a breach: years do not count there. -/
theorem health_needs_no_years (w : ForWhom) (a b p x e q : Nat) :
    advanceAllowed (.health true) w a p x e q = advanceAllowed (.health true) w b p x e q := rfl

/-- A home for the spouse alone is not among the reasons, health of the spouse is. -/
theorem spouse_home (y p x e q : Nat) (d : Bool) : advanceAllowed (.firstHome d) .spouse y p x e q = some false := by
  simp [advanceAllowed, show (ForWhom.spouse == ForWhom.self) = false from rfl, show (ForWhom.spouse == ForWhom.child) = false from rfl]

/-! ## Redemption, death and transfer (art. 14) -/

/-- Why the member no longer meets the conditions to belong to the fund. -/
inductive Exit where
  /-- Work ended and no other work for this many months. -/
  | unemployed (months : Nat)
  /-- Mobility procedure or wage supplement fund, ordinary or extraordinary. -/
  | mobilityOrWageSupplement
  /-- Permanent disability that leaves less than a third of the capacity to work. -/
  | disabilityBelowThird
  /-- Any other cause, such as new employment elsewhere. -/
  | otherCause
  deriving DecidableEq, Repr

inductive Redemption where | half | whole
  deriving DecidableEq, Repr

/-- What may be redeemed. Art. 14(2): "il riscatto parziale, nella misura del 50 per cento della posizione individuale maturata, nei casi di cessazione
    dell'attivita' lavorativa che comporti l'inoccupazione per un periodo di tempo non inferiore a 12 mesi e non superiore a 48 mesi, ovvero in
    caso di ricorso da parte del datore di lavoro a procedure di mobilita', cassa integrazione guadagni ordinaria o straordinaria"; "il riscatto
    totale della posizione individuale maturata per i casi di invalidita' permanente che comporti la riduzione della capacita' di lavoro a meno
    di un terzo e a seguito di cessazione dell'attivita' lavorativa che comporti l'inoccupazione per un periodo di tempo superiore a 48 mesi".
    [DLGS:2026:117 art. 259] «In caso di cessazione dei requisiti di partecipazione per cause diverse da quelle di cui all'articolo 14, commi 2 e
    3, del decreto legislativo 5 dicembre 2005, n. 252, e' previsto il riscatto della posizione sia nelle forme collettive sia in quelle
    individuali». `none`: less than twelve months without work; whether the last rule covers it is not said. -/
def redemption : Exit → Option Redemption
  | .unemployed m => if m < 12 then none else if m ≤ 48 then some .half else some .whole
  | .mobilityOrWageSupplement => some .half
  | .disabilityBelowThird | .otherCause => some .whole

theorem forty_eight_months : redemption (.unemployed 48) = some .half ∧ redemption (.unemployed 49) = some .whole := by decide

/-- What the fund does with the position of one who left and chose nothing. Art. 14(2)(c-bis): "il mantenimento della posizione individuale in
    gestione presso la forma pensionistica complementare anche in assenza di ulteriore contribuzione. Tale opzione trova automatica applicazione
    in difetto di diversa scelta da parte dell'iscritto e fatta salva l'ipotesi di valore della posizione individuale maturata, non superiore
    all'importo di una mensilita' dell'assegno sociale"; "in questo caso le forme pensionistiche complementari informano l'iscritto […] della
    facolta' di esercitare il trasferimento ad altra forma pensionistica complementare ovvero di richiedere il riscatto". -/
inductive Silent where | keptInFund | informOfTransferOrRedemption
  deriving DecidableEq, Repr

def silentLeaver (position monthlySocialAllowance : NatCents) : Silent :=
  if position ≤ monthlySocialAllowance then .informOfTransferOrRedemption else .keptInFund

/-- Who gets the position when the member dies before the right to a pension. Art. 14(3): "l'intera posizione individuale maturata e' riscattata dagli
    eredi ovvero dai diversi soggetti dallo stesso designati, siano essi persone fisiche o giuridiche. In mancanza di tali soggetti, la posizione,
    limitatamente alle forme pensionistiche complementari individuali, viene devoluta a finalita' sociali […]. Nelle forme pensionistiche
    complementari collettive, la suddetta posizione resta acquisita al fondo pensione." -/
inductive OnDeath where | designated | heirs | socialPurposes | fund
  deriving DecidableEq, Repr

/-- `none`: there are heirs and other persons named by the member; "eredi ovvero dai diversi soggetti" does not say who comes first. -/
def onDeath (hasDesignated hasHeirs individualForm : Bool) : Option OnDeath :=
  match hasDesignated, hasHeirs with
  | true, true => none
  | true, false => some .designated
  | false, true => some .heirs
  | false, false => some (if individualForm then .socialPurposes else .fund)

/-- The fund keeps the position only if it is a collective one and there is nobody else. -/
theorem fund_comes_last (d h i : Bool) : onDeath d h i = some .fund ↔ d = false ∧ h = false ∧ i = false := by
  cases d <;> cases h <;> cases i <;> decide

/-- Whether the member has the right to move his whole position to another fund on a day; that a fund may not agree to it earlier is not said. Art. 14(6): "Decorsi due anni dalla data di partecipazione ad una forma
    pensionistica complementare l'aderente ha facolta' di trasferire l'intera posizione individuale maturata ad altra forma pensionistica."
    `leavesFund`: he lost the conditions and joins the fund of his new activity, art. 14(2)(a), for which no two years are asked. -/
def transferAllowed (joined day : Date) (leavesFund : Bool) : Bool := leavesFund || decide (plainExpiry joined (.years 2) < day)

/-- Clauses on transfer in the rules of a fund. -/
inductive Clause where
  /-- Limits the right to move the whole position, in law or in fact, for example a longer wait or the consent of the fund. -/
  | limitsTransfer
  /-- An item of cost on joining or on transfer. `muchHigher`: significantly higher than those during the relation, so that it can
      hinder transfer. -/
  | cost (muchHigher : Finding)
  /-- The rules do not mention the faculty at all. -/
  | facultyNotMentioned
  deriving DecidableEq, Repr

/-- Whether the rules may have it. Art. 14(6): "Gli statuti e i regolamenti delle forme pensionistiche prevedono esplicitamente la predetta facolta' e non
    possono contenere clausole che risultino, anche di fatto, limitative del suddetto diritto alla portabilita' dell'intera posizione
    individuale. Sono comunque inefficaci clausole che, all'atto dell'adesione o del trasferimento, consentano l'applicazione di voci di costo,
    comunque denominate, significativamente piu' elevate di quelle applicate nel corso del rapporto". -/
def Clause.allowed : Clause → Option Bool
  | .limitsTransfer | .facultyNotMentioned => some false
  | .cost h => h.decide false true

/-- Whether the clause has effect: the paragraph says so for the costs only; for the others it forbids without naming the effect (`none`). -/
def Clause.effective : Clause → Option Bool
  | .cost h => h.decide false true
  | _ => none

/-- After the transfer the TFR to come and the employer's contribution, if any, go to the new fund. Art. 14(6): "il lavoratore ha diritto al versamento
    alla forma pensionistica da lui prescelta del TFR maturando e dell'eventuale contributo a carico del datore di lavoro". The words that left
    this to the limits of the collective agreements are gone from 31 October 2026. `none`: before that day. -/
def employerFollowsTransfer (day : Date) : Option Bool := if day < ⟨2026, 10, 31⟩ then none else some true

/-- Last day for the fund to carry out a transfer or redemption. Art. 14(8): "devono essere effettuati entro il termine massimo di sei mesi dalla data di
    esercizio stesso". -/
def carriedOutBy (exercised : Date) : Date := plainExpiry exercised (.months 6)

def carriedOutInTime (exercised done : Date) : Bool := decide (done ≤ carriedOutBy exercised)

theorem six_months : carriedOutInTime ⟨2027, 1, 15⟩ ⟨2027, 7, 15⟩ = true ∧ carriedOutInTime ⟨2027, 1, 15⟩ ⟨2027, 7, 16⟩ = false := by decide

/-- Whether creditors of the member may attach a sum, and with which limits. `accumulating` lasts "fino alla richiesta di liquidazione".
    Art. 11(10): "Ferma restando l'intangibilita' delle posizioni individuali
    costituite presso le forme pensionistiche complementari nella fase di accumulo"; benefits, RITA and advances for health "sono sottoposte agli
    stessi limiti di cedibilita', sequestrabilita' e pignorabilita' in vigore per le pensioni a carico degli istituti di previdenza
    obbligatoria"; "I crediti relativi alle somme oggetto di riscatto totale e parziale e le somme oggetto di anticipazione di cui al comma 7,
    lettere b) e c), non sono assoggettati ad alcun vincolo di cedibilita', sequestrabilita' e pignorabilita'". -/
inductive Attachment where | none | asPublicPensions | free
  deriving DecidableEq, Repr

inductive Sum where | accumulating | pension | earlyAnnuity | advanceForHealth | otherAdvance | redeemed
  deriving DecidableEq, Repr

def Sum.attachment : Sum → Attachment
  | .accumulating => .none
  | .pension | .earlyAnnuity | .advanceForHealth => .asPublicPensions
  | .otherAdvance | .redeemed => .free

/-! ## Withholding tax -/

/-- Rate in basis points for pensions, RITA, advances for health and the redemptions of art. 14(2) and (3), after `years` of membership. In 2026
    the same figures are in artt. 11(4-ter), (6), (7) and 14(4). Of the years before 2007 at most fifteen count:
    [DLGS:2026:117 art. 258] «gli anni di iscrizione prima del 2007 sono computati fino a un massimo di quindici» (said there for the early annuity).
    Who draws the early annuity may choose ordinary taxation: «ha facolta' di non avvalersi della tassazione sostitutiva».
    [DLGS:2026:117 art. 258] «con l'aliquota del 15 per cento ridotta di una quota pari a 0,30 punti percentuali per ogni anno eccedente il
    quindicesimo anno di partecipazione a forme pensionistiche complementari con un limite massimo di riduzione di 6 punti percentuali»
    [DLGS:2026:117 art. 259] «con l'aliquota del 15 per cento ridotta di una quota pari a 0,30 punti percentuali per ogni anno eccedente il
    quindicesimo anno» -/
def reducedRate (years : Nat) : BasisPoints := 1500 - min 600 (30 * (years - 15))

/-- Rate for payment in instalments, possible from 31 October 2026; in 2026 art. 11(6-ter), the same. [DLGS:2026:117 art. 258] «con l'aliquota del 20 per cento ridotta di una quota pari a 0,25 punti percentuali per
    ogni anno eccedente il quindicesimo anno di partecipazione a forme pensionistiche complementari con un limite massimo di riduzione di 5
    punti percentuali» -/
def instalmentsRate (years : Nat) : BasisPoints := 2000 - min 500 (25 * (years - 15))

/-- Other advances and redemption for other causes; in 2026 artt. 11(7) and 14(5), the same. [DLGS:2026:117 art. 258] «si applica una ritenuta a titolo di imposta del 23 per cento»
    [DLGS:2026:117 art. 259] «si applica una ritenuta a titolo di imposta con l'aliquota del 23 per cento» -/
def fullRate : BasisPoints := 2300

/-- The same money taxed by the way it is paid out: instalments always cost more than capital, an annuity or an advance for health, and
    less than any other advance or a redemption for other causes. -/
theorem order_of_rates (y : Nat) : reducedRate y < instalmentsRate y ∧ instalmentsRate y < fullRate := by
  show 1500 - min 600 (30 * (y - 15)) < 2000 - min 500 (25 * (y - 15)) ∧ 2000 - min 500 (25 * (y - 15)) < 2300
  omega

theorem lowest_rates : reducedRate 15 = 1500 ∧ reducedRate 35 = 900 ∧ instalmentsRate 35 = 1500 := by decide

/-- Transfer to another fund; in 2026 art. 14(7), the same. [DLGS:2026:117 art. 259] «sono esenti da ogni onere fiscale, a condizione che avvengano a favore di forme pensionistiche disciplinate dal citato
    decreto» -/
def transferTaxFree (toFundUnderDecree252 : Bool) : Bool := toFundUnderDecree252

end ItalianLaw.Business.PensionFunds
