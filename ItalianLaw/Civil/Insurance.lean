import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Civil.Limitation

/-!
# Insurance contracts: the Civil Code

Form and proof, false statements, risk that changes, duration, unpaid premiums, excluded losses, measure of the
indemnity, several insurers, notice of loss, liability insurance, sale of the things insured, and which rules a policy
may change to the detriment of the insured. Text: Civil Code, artt. 1882–1918, 1928–1932 and 2952. Life insurance
(artt. 1919–1927) is in Civil/LifeInsurance.lean.

General law. The insurance code (D.Lgs. 209/2005) goes first where it says otherwise (its art. 165): compulsory motor
insurance has its own duration and no tacit renewal, a life proposal can be revoked, and a life policy can be left within
thirty days. See Business/InsuranceContracts.lean.

    COVERS RD:1942:262 1882-1918
    COVERS RD:1942:262 1928-1932
    LEFT OUT RD:1942:262 1882, 1883, 1884: definition; who may be an insurer; mutual insurance follows the same rules as far as fit
    LEFT OUT RD:1942:262 1885, 1886: risks of navigation and social insurance have laws of their own, not modelled
    LEFT OUT RD:1942:262 1889: transfer of policies to order or to bearer
    LEFT OUT RD:1942:262 1890: until the insurer hears of ratification or refusal the policyholder is bound himself
    LEFT OUT RD:1942:262 1891: defences of the insurer against the insured; privilege of the policyholder for premiums and costs
    LEFT OUT RD:1942:262 1902, 1903: merger and winding-up of insurers, see the insurance code; powers of agents
    LEFT OUT RD:1942:262 1910: recourse among the insurers, and the share of one who is insolvent
    LEFT OUT RD:1942:262 1914: only the costs and the damage of the rescue are used; not the insurer who takes part in it himself
    LEFT OUT RD:1942:262 1915: nothing but the heading, which the quotation does not repeat
    LEFT OUT RD:1942:262 1916: the insured answers for harm to the recourse; accident insurance follows the same rules
    LEFT OUT RD:1942:262 1929, 1930, 1931: reinsurer and insured have no relation; set-off in winding-up
-/

namespace ItalianLaw.Civil.Insurance

open ItalianLaw.Core

/-! ## Form and proof -/

inductive Act where
  | insurance
  /-- Consent of a third person to insurance for the case of his death. -/
  | consentOfThirdLife
  /-- General contract of reinsurance on a series of relations. -/
  | reinsuranceTreaty
  /-- Reinsurance of a single risk, or in performance of a general contract. -/
  | singleReinsurance
  deriving DecidableEq, Repr

/-- Whether the act must be proved in writing. This is about proof: the articles do not say that the act is void without
    writing.
    [RD:1942:262 art. 1888] «Il contratto di assicurazione deve essere provato per iscritto.»
    [RD:1942:262 art. 1919] «Il consenso deve essere provato per iscritto.»
    [RD:1942:262 art. 1928] «I contratti generali di riassicurazione relativi a una serie di rapporti assicurativi devono
    essere provati per iscritto. I rapporti di riassicurazione in esecuzione dei contratti generali e i contratti di
    riassicurazione per singoli rischi possono essere provati secondo le regole generali.» -/
def writtenProof : Act → Bool
  | .insurance | .consentOfThirdLife | .reinsuranceTreaty => true
  | .singleReinsurance => false

/-- Last day on which a written proposal binds the one who made it to the insurer.
    [RD:1942:262 art. 1887] «rimane ferma per il termine di quindici giorni, o di trenta giorni quando occorre una visita
    medica. Il termine decorre dalla data della consegna o della spedizione della proposta.»
    For most individual life policies the proposal can be revoked all the same (art. 176 of the insurance code). -/
def proposalFirmUntil (deliveredOrSent : Date) (medicalVisit : Bool) : Date :=
  plainExpiry deliveredOrSent (.days (if medicalVisit then 30 else 15))

/-! ## Contracts that are void from the start -/

structure Foundations where
  /-- The risk existed at some time and had not ceased before the conclusion. -/
  riskExists : Bool
  /-- Insurance against damage (not on life). -/
  againstDamage : Bool
  /-- The insured has an interest in compensation when the insurance is to begin. -/
  interestAtStart : Bool
  /-- For the case of death of a third person. -/
  onDeathOfThird : Bool
  thirdOrRepresentativeConsents : Bool
  deriving DecidableEq, Repr

/-- Whether the contract can stand.
    [RD:1942:262 art. 1895] «Il contratto e' nullo se il rischio non e' mai esistito o ha cessato di esistere prima della
    conclusione del contratto.»
    [RD:1942:262 art. 1904] «Il contratto di assicurazione contro i danni e' nullo se, nel momento in cui l'assicurazione
    deve avere inizio, non esiste un interesse dell'assicurato al risarcimento del danno.»
    [RD:1942:262 art. 1919] «L'assicurazione contratta per il caso di morte di un terzo non e' valida se questi o il suo
    legale rappresentante non da' il consenso alla conclusione del contratto.» -/
def Foundations.valid (f : Foundations) : Bool :=
  f.riskExists && (!f.againstDamage || f.interestAtStart) && (!f.onDeathOfThird || f.thirdOrRepresentativeConsents)

/-- An interest that arises after the conclusion but before the insurance begins is early enough; without a risk nothing
    helps. -/
theorem risk_is_needed (f : Foundations) (h : f.riskExists = false) : f.valid = false := by
  simp [Foundations.valid, h]

/-- Whether insurance in the name of another binds him. He can ratify after the loss.
    [RD:1942:262 art. 1890] «Se il contraente stipula l'assicurazione in nome altrui senza averne il potere, l'interessato
    puo' ratificare il contratto anche dopo la scadenza o il verificarsi del sinistro.» -/
def bindsPrincipal (hadPower ratified _afterLoss : Bool) : Bool := hadPower || ratified

/-- Whether the policyholder can claim the rights from insurance taken out for another.
    [RD:1942:262 art. 1891] «il contraente, anche se in possesso della polizza, non puo' farli valere senza espresso consenso
    dell'assicurato medesimo»
    The duties are his: [RD:1942:262 art. 1891] «salvi quelli che per loro natura non possono essere adempiuti che
    dall'assicurato». -/
def policyholderMayClaim (forAnother _holdsPolicy expressConsent : Bool) : Bool :=
  !forAnother || expressConsent

/-! ## False or missing statements -/

/-- Sum reduced in the proportion of the premium agreed to the higher one that the true risk called for (artt. 1893, 1898,
    1926); rounded down to the cent. Without a higher premium nothing is reduced. -/
def reducedSum (sum agreed proper : Nat) : NatCents := if agreed < proper then sum * agreed / proper else sum

/-- A statement of the policyholder that is inexact, or a silence, on circumstances such that the insurer would not have
    consented, or not on the same terms. In insurance in the name or for the account of a third person what he knew counts
    as well: [RD:1942:262 art. 1894] «se questi hanno conoscenza dell'inesattezza delle dichiarazioni o delle reticenze relative
    al rischio, si applicano a favore dell'assicuratore le disposizioni degli articoli 1892 e 1893». -/
structure Misstatement where
  fault : Fault
  /-- Day on which the insurer learnt of it. -/
  learnt : Option Date
  /-- Day of his declaration that he challenges the contract, or withdraws from it. -/
  declared : Option Date
  deriving DecidableEq, Repr

/-- Last day for the declaration.
    [RD:1942:262 art. 1892] «entro tre mesi dal giorno in cui ha conosciuto l'inesattezza della dichiarazione o la
    reticenza»
    [RD:1942:262 art. 1893] «nei tre mesi dal giorno in cui ha conosciuto l'inesattezza della dichiarazione o la reticenza» -/
def declareBy (learnt : Date) : Date := plainExpiry learnt (.months 3)

/-- Sum due for a loss; `agreed` and `proper`: the premium agreed and the one that would have been applied, `none` if the
    insurer would not have insured at all: for that case art. 1893 gives no measure of the reduction. The answer is `none` then,
    and if the outcome depends on the action for annulment, or on what follows a withdrawal.
    [RD:1942:262 art. 1892] «sono causa di annullamento del contratto quando il contraente ha agito con dolo o con colpa
    grave», «Se il sinistro si verifica prima che sia decorso il termine indicato dal comma precedente, egli non e' tenuto a
    pagare la somma assicurata.» Without the declaration in time he [RD:1942:262 art. 1892] «decade dal diritto d'impugnare il
    contratto».
    [RD:1942:262 art. 1893] «Se il sinistro si verifica prima che l'inesattezza della dichiarazione o la reticenza sia
    conosciuta dall'assicuratore, o prima che questi abbia dichiarato di recedere dal contratto, la somma dovuta e' ridotta
    in proporzione della differenza tra il premio convenuto e quello che sarebbe stato applicato se si fosse conosciuto il
    vero stato delle cose.»
    Reading adopted: an insurer who never declares his withdrawal is always at a time before that declaration, so the
    reduction does not end with the three months; the words can also be read of the time in which he may still withdraw. -/
def Misstatement.due (m : Misstatement) (loss : Date) (sum agreed : Nat) (proper : Option Nat) : Option NatCents :=
  if m.fault.atLeastGross then
    match m.learnt with
    | none => some 0
    | some l =>
        if loss ≤ declareBy l then some 0
        else match m.declared with
          | some d => if d ≤ declareBy l then none else some sum
          | none => some sum
  else match m.declared with
    | some d => if loss < d then proper.map (reducedSum sum agreed) else none
    | none => proper.map (reducedSum sum agreed)

/-- An insurer who never learnt of a statement made with intent or gross fault pays nothing. -/
theorem undiscovered_fraud (m : Misstatement) (hf : m.fault.atLeastGross = true) (hl : m.learnt = none)
    (loss : Date) (s a : Nat) (p : Option Nat) : m.due loss s a p = some 0 := by
  simp [Misstatement.due, hf, hl]

/-- FINDING: an insurer who learns of the truth and lets the three months pass in silence owes the whole sum to a
    policyholder who had acted with intent or gross fault, because he has lost the challenge, but only the reduced sum to one
    without such fault: the words of art. 1893 end the reduction with his declaration of withdrawal, not with the end of the
    time for it (see the reading adopted in `Misstatement.due`; under the other one both get the whole sum). -/
theorem silence_favours_the_guilty (loss l : Date) (hl : ¬ loss ≤ declareBy l) (s a p : Nat)
    (hs : 0 < s) (h : a < p) :
    (Misstatement.mk .intent (some l) none).due loss s a (some p) = some s ∧
    ∃ r, (Misstatement.mk .slight (some l) none).due loss s a (some p) = some r ∧ r < s := by
  have hi : Fault.atLeastGross .intent = true := by decide
  have hn : Fault.atLeastGross .slight = false := by decide
  refine ⟨by simp [Misstatement.due, hi, hl], s * a / p, by simp [Misstatement.due, reducedSum, hn, h], ?_⟩
  exact (Nat.div_lt_iff_lt_mul (by omega)).2 (Nat.mul_lt_mul_of_pos_left h hs)

/-- Whether the contract holds for a person or thing insured, when several are and the insurer has it annulled.
    [RD:1942:262 art. 1892] «Se l'assicurazione riguarda piu' persone o piu' cose, il contratto e' valido per quelle persone o
    per quelle cose alle quali non si riferisce la dichiarazione inesatta o la reticenza.» -/
def survivesAnnulment (statementConcernsIt : Bool) : Bool := !statementConcernsIt

/-- Premiums the insurer keeps on annulment: those of the current period and in any case that of the first year.
    [RD:1942:262 art. 1892] «ha diritto ai premi relativi al periodo di assicurazione in corso al momento in cui ha domandato
    l'annullamento e, in ogni caso, al premio convenuto per il primo anno»
    `year`: year of the contract in which annulment is asked, from 1; one premium a year. Of the years between the first and the
    current one the article says nothing. -/
def keptOnAnnulment (year : Nat) (firstPremium currentPremium : NatCents) : NatCents :=
  if year ≤ 1 then firstPremium else firstPremium + currentPremium

/-! ## Risk that ends, falls or grows -/

/-- Whether premiums are still due after the risk ceased: until the insurer is told or learns of it, the period then current
    in full. Before the insurance took effect: only his costs.
    [RD:1942:262 art. 1896] «Il contratto si scioglie se il rischio cessa di esistere dopo la conclusione del contratto stesso,
    ma l'assicuratore ha diritto al pagamento dei premi finche' la cessazione del rischio non gli sia comunicata o non venga
    altrimenti a sua conoscenza. I premi relativi al periodo di assicurazione in corso al momento della comunicazione o della
    conoscenza sono dovuti per intero.» «l'assicuratore ha diritto al solo rimborso delle spese» -/
def premiumDueAfterEnd (tookEffect : Bool) (periodStart insurerLearnt : Date) : Bool :=
  tookEffect && decide (periodStart ≤ insurerLearnt)

/-- Lower risk: from the next premium on only the lower one is due, but the insurer can withdraw until this day.
    [RD:1942:262 art. 1897] «a decorrere dalla scadenza del premio o della rata di premio successiva alla comunicazione
    suddetta, non puo' esigere che il minor premio, ma ha facolta' di recedere dal contratto entro due mesi dal giorno in cui
    e' stata fatta la comunicazione. La dichiarazione di recesso dal contratto ha effetto dopo un mese.» -/
def withdrawForLowerRiskBy (told : Date) : Date := plainExpiry told (.months 2)

def lowerRiskWithdrawalEffect (declared : Date) : Date := plainExpiry declared (.months 1)

/-- A risk that grew. -/
structure Aggravation where
  /-- The insurer would not have insured at all; otherwise he would have asked a higher premium. -/
  wouldHaveRefused : Bool
  /-- Day on which he was told or learnt of it. -/
  learnt : Option Date
  /-- Day on which he communicated his withdrawal in writing. -/
  withdrew : Option Date
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1898] «L'assicuratore puo' recedere dal contratto, dandone comunicazione per iscritto all'assicurato entro
    un mese dal giorno in cui ha ricevuto l'avviso o ha avuto in altro modo conoscenza dell'aggravamento del rischio.» -/
def withdrawForHigherRiskBy (learnt : Date) : Date := plainExpiry learnt (.months 1)

/-- Last day before the withdrawal has effect.
    [RD:1942:262 art. 1898] «Il recesso dell'assicuratore ha effetto immediato se l'aggravamento e' tale che l'assicuratore non
    avrebbe consentito l'assicurazione; ha effetto dopo quindici giorni, se l'aggravamento del rischio e' tale che per
    l'assicurazione sarebbe stato richiesto un premio maggiore.» -/
def Aggravation.lastDay (a : Aggravation) (withdrew : Date) : Date :=
  if a.wouldHaveRefused then withdrew else plainExpiry withdrew (.days 15)

/-- Sum due for a loss after the risk grew.
    [RD:1942:262 art. 1898] «Se il sinistro si verifica prima che siano trascorsi i termini per la comunicazione e per
    l'efficacia del recesso, l'assicuratore non risponde qualora l'aggravamento del rischio sia tale che egli non avrebbe
    consentito l'assicurazione se il nuovo stato di cose fosse esistito al momento del contratto; altrimenti, la somma dovuta
    e' ridotta, tenuto conto del rapporto tra il premio stabilito nel contratto e quello che sarebbe stato fissato se il
    maggiore rischio fosse esistito al tempo del contratto stesso.»
    Reading adopted: if the insurer did not withdraw in time, there is no second term and the full sum is due after the
    month; the other reading adds the fifteen days to the month even then. A withdrawal after the month counts for nothing. -/
def Aggravation.due (a : Aggravation) (loss : Date) (sum agreed proper : Nat) : NatCents :=
  let within := if a.wouldHaveRefused then 0 else reducedSum sum agreed proper
  match a.learnt with
  | none => within
  | some l =>
      match a.withdrew with
      | some w =>
          if w ≤ withdrawForHigherRiskBy l then (if loss ≤ a.lastDay w then within else 0)
          else if loss ≤ withdrawForHigherRiskBy l then within else sum
      | none => if loss ≤ withdrawForHigherRiskBy l then within else sum

/-- Telling the insurer pays, also for a risk that he would have refused: a month after the notice, if he does not withdraw, the
    whole sum is due; while he neither is told nor learns of it, nothing is. -/
theorem notice_restores_cover (a : Aggravation) (l loss : Date) (s p q : Nat) (hr : a.wouldHaveRefused = true)
    (hw : a.withdrew = none) (h : ¬ loss ≤ withdrawForHigherRiskBy l) :
    ({ a with learnt := some l }).due loss s p q = s ∧ ({ a with learnt := none }).due loss s p q = 0 := by
  simp [Aggravation.due, hr, hw, h]

/-! ## Duration -/

/-- Years of a tacit extension that the contract gives as `agreed`.
    [RD:1942:262 art. 1899] «Il contratto puo' essere tacitamente prorogato una o piu' volte, ma ciascuna proroga tacita non
    puo' avere una durata superiore a due anni. Le norme del presente articolo non si applicano alle assicurazioni sulla
    vita.»
    [RD:1942:262 art. 1932] «Le clausole che derogano in senso meno favorevole all'assicurato sono sostituite di diritto dalle
    corrispondenti disposizioni di legge.»
    For compulsory motor insurance there is no tacit renewal at all (art. 170-bis of the insurance code). -/
def tacitExtension (life : Bool) (agreed : Nat) : Nat := if life then agreed else min 2 agreed

theorem extension_bound (agreed : Nat) : tacitExtension false agreed ≤ 2 := by
  simp only [tacitExtension, Bool.false_eq_true, ite_false]; exact Nat.min_le_left 2 agreed

/-- Whether art. 1899 lets the insured leave a contract made for `years` years when he gives notice on day `notice`: never for life
    insurance, which has a right of its own (`InsuranceContracts.leaveLifeBy`). `none` for contracts
    made up to 15 August 2009, from which the words are in force: older ones fall under wording that is not printed.
    [RD:1942:262 art. 1899] «se il contratto supera i cinque anni, l'assicurato, trascorso il quinquennio, ha facolta' di
    recedere dal contratto»
    [RD:1942:262 art. 1899] «si applicano ai contratti stipulati successivamente alla data di entrata in vigore della presente
    legge»
    The longer duration is offered [RD:1942:262 art. 1899] «a fronte di una riduzione del premio rispetto a quello previsto per la
    stessa copertura dal contratto annuale»; what follows if there is no reduction the article does not say. -/
def mayLeaveMultiYear (life : Bool) (start : Date) (years : Nat) (notice : Date) : Option Bool :=
  if life then some false
  else if start ≤ (⟨2009, 8, 15⟩ : Date) then none
  else some (decide (5 < years) && decide (start.addYears 5 < notice))

/-- Last day of the contract for an insured who has that right; `endOfYear`: end of the year of the contract in which he gives
    notice. `none` for a notice in the last sixty days of the year: it cannot respect both the notice and the end of that year,
    and the text does not say which gives way.
    [RD:1942:262 art. 1899] «con preavviso di sessanta giorni e con effetto dalla fine dell'annualita' nel corso della quale la
    facolta' di recesso e' stata esercitata» -/
def multiYearExit (endOfYear notice : Date) : Option Date :=
  if notice.addDays 60 ≤ endOfYear then some endOfYear else none

/-- Ten years from 1 March 2020: the right is there on 10 June 2025 and not a year before; a contract for five years never
    gives it. -/
theorem multi_year_example :
    mayLeaveMultiYear false ⟨2020, 3, 1⟩ 10 ⟨2025, 6, 10⟩ = some true ∧
    mayLeaveMultiYear false ⟨2020, 3, 1⟩ 10 ⟨2024, 6, 10⟩ = some false ∧
    mayLeaveMultiYear false ⟨2020, 3, 1⟩ 5 ⟨2025, 6, 10⟩ = some false ∧
    multiYearExit ⟨2026, 3, 1⟩ ⟨2025, 6, 10⟩ = some ⟨2026, 3, 1⟩ ∧
    multiYearExit ⟨2026, 3, 1⟩ ⟨2026, 1, 10⟩ = none := by decide

/-! ## Unpaid premiums, except life -/

/-- Days of cover after the due date of a later premium, when the policy names `agreed` days of grace.
    [RD:1942:262 art. 1901] «Se alle scadenze convenute il contraente non paga i premi successivi, l'assicurazione resta sospesa
    dalle ore ventiquattro del quindicesimo giorno dopo quello della scadenza.»
    Shorter grace is less favourable and replaced (art. 1932, `clauseStands`). -/
def graceDays (agreed : Option Nat) : Nat := max 15 (agreed.getD 0)

/-- Whether there is cover on `day` (the whole day) although the first premium, or a later one due on `due`, was not paid on
    time; `paid`: day of payment.
    [RD:1942:262 art. 1901] «Se il contraente non paga il premio o la prima rata di premio stabilita dal contratto,
    l'assicurazione resta sospesa fino alle ore ventiquattro del giorno in cui il contraente paga quanto e' da lui dovuto.»
    Reading adopted: for a later premium too the suspension ends at midnight of the day of payment; the second paragraph does
    not name its end. After six months the contract may be dissolved, see `dissolvedOn`. -/
def coveredOn (first : Bool) (due : Date) (grace : Option Nat) (paid : Option Date) (day : Date) : Bool :=
  (!first && decide (day ≤ due.addDays (graceDays grace))) ||
    match paid with
    | some p => decide (p < day)
    | none => false

/-- The fifteenth day is covered and the sixteenth is not; who pays on the twentieth is covered from the twenty-first. -/
theorem grace_example :
    coveredOn false ⟨2026, 3, 1⟩ none (some ⟨2026, 3, 20⟩) ⟨2026, 3, 16⟩ = true ∧
    coveredOn false ⟨2026, 3, 1⟩ none (some ⟨2026, 3, 20⟩) ⟨2026, 3, 17⟩ = false ∧
    coveredOn false ⟨2026, 3, 1⟩ none (some ⟨2026, 3, 20⟩) ⟨2026, 3, 20⟩ = false ∧
    coveredOn false ⟨2026, 3, 1⟩ none (some ⟨2026, 3, 20⟩) ⟨2026, 3, 21⟩ = true ∧
    coveredOn true ⟨2026, 3, 1⟩ none none ⟨2026, 3, 2⟩ = false := by decide

/-- Whether the contract is dissolved by law on `day`; `sued`: day on which the insurer acted for the premium.
    [RD:1942:262 art. 1901] «il contratto e' risoluto di diritto se l'assicuratore, nel termine di sei mesi dal giorno in cui il
    premio o la rata sono scaduti, non agisce per la riscossione; l'assicuratore ha diritto soltanto al pagamento del premio
    relativo al periodo di assicurazione in corso e al rimborso delle spese. La presente norma non si applica alle assicurazioni
    sulla vita.» For life insurance see `LifeInsurance.lifeDissolvedAfter`. -/
def dissolvedOn (due : Date) (sued : Option Date) (day : Date) : Bool :=
  let last := plainExpiry due (.months 6)
  decide (last < day) && match sued with
    | some s => decide (last < s)
    | none => true

/-! ## Losses that are not covered -/

inductive Actor where
  /-- Policyholder, insured or beneficiary. -/
  | party
  /-- A person for whose acts the insured must answer. -/
  | dependant
  deriving DecidableEq, Repr

/-- Whether the insurer is bound for a loss caused by someone; `none` if the article does not say. `clause`: what the policy says of
    losses by gross fault (of the parties) or by these persons, if anything: covered or not. `solidarity`: the act was done from a
    duty of human solidarity or to protect interests shared with the insurer.
    [RD:1942:262 art. 1900] «L'assicuratore non e' obbligato per i sinistri cagionati da dolo o da colpa grave del contraente,
    dell'assicurato o del beneficiario, salvo patto contrario per i casi di colpa grave. L'assicuratore e' obbligato per il
    sinistro cagionato da dolo o da colpa grave delle persone del fatto delle quali l'assicurato deve rispondere. Egli e'
    obbligato altresi', nonostante patto contrario, per i sinistri conseguenti ad atti del contraente, dell'assicurato o del
    beneficiario, compiuti per dovere di solidarieta' umana o nella tutela degli interessi comuni all'assicuratore.» -/
def coversCausedLoss (who : Actor) (fault : Fault) (solidarity : Bool) (clause : Option Bool) : Option Bool :=
  match who with
  | .party =>
      if solidarity then some true
      else match fault with
        | .intent => some false
        | .gross => some (clause == some true)
        | .none | .slight => if clause = some false then none else some true
  | .dependant => if clause = some false then none else some true

/-- A clause can bring gross fault into the cover, never intent. -/
theorem intent_not_insurable (c : Option Bool) :
    coversCausedLoss .party .intent false c = some false ∧
    coversCausedLoss .party .gross false (some true) = some true := by
  cases c <;> simp [coversCausedLoss]

/-- Whether the damage is covered when it comes from an earthquake, war, insurrection or riot.
    [RD:1942:262 art. 1912] «Salvo patto contrario, l'assicuratore non e' obbligato per i danni determinati da movimenti
    tellurici, da guerra, da insurrezione o da tumulti popolari.» -/
def coversCatastrophe (agreed : Bool) : Bool := agreed

/-- Whether the insurer answers for damage by a defect inherent in the thing. If the defect only made the damage worse, he pays,
    unless otherwise agreed, what he would have paid without it.
    [RD:1942:262 art. 1906] «Salvo patto contrario, l'assicuratore non risponde dei danni prodotti da vizio intrinseco della
    cosa assicurata, che non gli sia stato denunziato. Se il vizio ha aggravato il danno, l'assicuratore, salvo patto contrario,
    risponde del danno nella misura in cui sarebbe stato a suo carico, qualora il vizio non fosse esistito.» -/
def coversInherentDefect (agreed : Option Bool) (toldOfDefect : Bool) : Bool := agreed.getD toldOfDefect

/-! ## How much is paid -/

/-- A loss of or to one thing. -/
structure Loss where
  /-- Value at the time of the loss, or the one fixed by an estimate accepted in writing. -/
  value : Nat
  damage : Nat
  insured : Nat
  /-- It is agreed that the proportional rule does not apply. -/
  noProportion : Bool
  deriving DecidableEq, Repr

/-- The value from which the damage is measured. A value declared in the policy is no estimate.
    [RD:1942:262 art. 1908] «non si puo' attribuire alle cose perite o danneggiate un valore superiore a quello che avevano al
    tempo del sinistro. Il valore delle cose assicurate puo' essere tuttavia stabilito al tempo della conclusione del contratto,
    mediante stima accettata per iscritto dalle parti. Non equivale a stima la dichiarazione di valore delle cose assicurate
    contenuta nella polizza o in altri documenti.»
    For crops: [RD:1942:262 art. 1908] «al valore che i prodotti avrebbero avuto al tempo della maturazione o al
    tempo in cui ordinariamente si raccolgono». -/
def valueCounted (atLoss : Nat) (estimateAcceptedInWriting _declaredInPolicy : Option Nat) : Nat :=
  estimateAcceptedInWriting.getD atLoss

/-- Indemnity in cents, before deductibles of the policy; rounded down.
    [RD:1942:262 art. 1905] «nei modi e nei limiti stabiliti dal contratto, il danno sofferto dall'assicurato in conseguenza del
    sinistro. L'assicuratore risponde del profitto sperato solo se si e' espressamente obbligato.»
    [RD:1942:262 art. 1907] «Se l'assicurazione copre solo una parte del valore che la cosa assicurata aveva nel tempo del
    sinistro, l'assicuratore risponde dei danni in proporzione della parte suddetta, a meno che non sia diversamente
    convenuto.» -/
def Loss.indemnity (l : Loss) : NatCents :=
  let d := min l.damage l.value
  if l.insured < l.value && !l.noProportion then d * l.insured / l.value else min d l.insured

/-- The indemnity never exceeds the damage nor the sum insured. -/
theorem indemnity_bounds (l : Loss) : l.indemnity ≤ l.damage ∧ l.indemnity ≤ l.insured := by
  unfold Loss.indemnity
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  · next h =>
      have hv : 0 < l.value := by omega
      constructor
      · refine Nat.le_trans (Nat.div_le_of_le_mul ?_) (Nat.min_le_left l.damage l.value)
        rw [Nat.mul_comm l.value]
        exact Nat.mul_le_mul_left _ (by omega)
      · refine Nat.div_le_of_le_mul ?_
        exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
  · exact ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _), Nat.min_le_right _ _⟩

/-- A house worth 200 000 euros insured for 100 000: a damage of 60 000, well below the sum insured, is paid by half. -/
theorem proportional_example :
    (Loss.mk (euros 200000) (euros 60000) (euros 100000) false).indemnity = euros 30000 ∧
    (Loss.mk (euros 200000) (euros 60000) (euros 100000) true).indemnity = euros 60000 := by decide

inductive OverInsurance where
  | notValid
  /-- The contract has effect up to the real value, and the premium is reduced for the future. -/
  | upToRealValue
  deriving DecidableEq, Repr

/-- Effect of an insurance for more than the real value: what the first sentence says, then what the second says, each `none` if
    its condition is not met.
    [RD:1942:262 art. 1909] «L'assicurazione per una somma che eccede il valore reale della cosa assicurata non e' valida se vi e'
    stato dolo da parte dell'assicurato; l'assicuratore, se e' in buona fede, ha diritto ai premi del periodo di assicurazione
    in corso. Se non vi e' stato dolo da parte del contraente, il contratto ha effetto fino alla concorrenza del valore reale
    della cosa assicurata, e il contraente ha diritto di ottenere per l'avvenire una proporzionale riduzione del premio.» -/
def overInsurance (intentOfInsured intentOfPolicyholder : Bool) : Option OverInsurance × Option OverInsurance :=
  (if intentOfInsured then some .notValid else none, if intentOfPolicyholder then none else some .upToRealValue)

/-- FINDING: the first sentence looks at the intent of the insured, the second at that of the policyholder. When they are one person
    exactly one sentence applies. When they are two and only the insured acted with intent, the contract is both not valid and
    effective up to the real value; when only the policyholder did, neither sentence applies. -/
theorem over_insurance_two_persons (i p : Bool) :
    ((overInsurance i p).1.isSome ≠ (overInsurance i p).2.isSome ↔ i = p) ∧
    overInsurance true false = (some .notValid, some .upToRealValue) ∧ overInsurance false true = (none, none) := by
  cases i <;> cases p <;> decide

/-- Costs of rescue that the insurer bears; `imprudent`: he proves that they were incurred without thought. They come on top
    of the indemnity.
    [RD:1942:262 art. 1914] «sono a carico dell'assicuratore, in proporzione del valore assicurato rispetto a quello che la cosa
    aveva nel tempo del sinistro, anche se il loro ammontare, unitamente a quello del danno, supera la somma assicurata, e
    anche se non si e' raggiunto lo scopo, salvo che l'assicuratore provi che le spese sono state fatte inconsideratamente»
    Rounded down. He answers as well for the damage that the means of rescue did to the things, [RD:1942:262 art. 1914] «salvo che
    egli provi che tali mezzi sono stati adoperati inconsideratamente»; that sentence does not repeat the proportion. -/
def rescueCosts (costs insured value : Nat) (imprudent : Bool) : NatCents :=
  if imprudent then 0 else if insured < value then costs * insured / value else costs

/-! ## Several insurers -/

/-- What the insured can collect in all under separate contracts for the same risk; `hidIntentionally`: he kept back with intent
    the notice of the other contracts.
    [RD:1942:262 art. 1910] «l'assicurato deve dare avviso di tutte le assicurazioni a ciascun assicuratore. Se l'assicurato omette
    dolosamente di dare l'avviso, gli assicuratori non sono tenuti a pagare l'indennita'.» «purche' le somme complessivamente
    riscosse non superino l'ammontare del danno» -/
def collectable (hidIntentionally : Bool) (damage : Nat) (dues : List Nat) : NatCents :=
  if hidIntentionally then 0 else min damage dues.sum

/-- Two policies for the full value do not pay twice. -/
theorem no_double_payment (h : Bool) (damage : Nat) (dues : List Nat) : collectable h damage dues ≤ damage := by
  unfold collectable; split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

/-- What a co-insurer under one policy owes: his share and no more; `share` in basis points.
    [RD:1942:262 art. 1911] «ciascun assicuratore e' tenuto al pagamento dell'indennita' assicurata soltanto in proporzione della
    rispettiva quota, anche se unico e' il contratto sottoscritto da tutti gli assicuratori» -/
def coInsurerOwes (indemnity : NatCents) (share : BasisPoints) : NatCents := applyBpsFloor indemnity share

/-! ## Notice of a loss -/

/-- Last day for the notice; for insurance of livestock against death twenty-four hours, unless otherwise agreed, which is `none`
    here.
    [RD:1942:262 art. 1913] «entro tre giorni da quello in cui il sinistro si e' verificato o l'assicurato ne ha avuta conoscenza.
    Non e' necessario l'avviso, se l'assicuratore o l'agente autorizzato alla conclusione del contratto intervengono entro il
    detto termine alle operazioni di salvataggio o di constatazione del sinistro.»
    [RD:1942:262 art. 1913] «l'avviso, salvo patto contrario, deve essere dato entro ventiquattro ore» -/
def noticeOfLossBy (livestock : Bool) (happenedOrKnown : Date) : Option Date :=
  if livestock then none else some (plainExpiry happenedOrKnown (.days 3))

/-- What is paid when the notice or the rescue was omitted; `prejudice`: what the insurer lost by it. Lateness without intent or
    negligence has no effect here.
    [RD:1942:262 art. 1915] «L'assicurato che dolosamente non adempie l'obbligo dell'avviso o del salvataggio perde il diritto
    all'indennita'. Se l'assicurato omette colposamente di adempiere tale obbligo, l'assicuratore ha diritto di ridurre
    l'indennita' in ragione del pregiudizio sofferto.» -/
def afterOmission (fault : Fault) (indemnity prejudice : Nat) : NatCents :=
  match fault with
  | .none => indemnity
  | .slight | .gross => indemnity - prejudice
  | .intent => 0

/-- A notice that was only negligently late and harmed nobody costs nothing. -/
theorem harmless_delay (i : Nat) : afterOmission .slight i 0 = i ∧ afterOmission .gross i 0 = i := ⟨rfl, rfl⟩

/-! ## Recourse against the one who caused the damage -/

inductive Wrongdoer where
  | stranger
  | spouse
  /-- Child, ascendant, other relative or in-law; `livesWithInsured`: permanently.
      Reading adopted: living together is required of children and ascendants too; the words can also require it only of the
      other relatives. -/
  | relative (livesWithInsured : Bool)
  | domesticWorker
  deriving DecidableEq, Repr

/-- Whether the insurer who paid takes over the rights of the insured, up to what he paid.
    [RD:1942:262 art. 1916] «e' surrogato, fino alla concorrenza dell'ammontare di essa, nei diritti dell'assicurato verso i terzi
    responsabili. Salvo il caso di dolo, la surrogazione non ha luogo se il danno e' causato dai figli,»
    [RD:1942:262 art. 1916] «dagli ascendenti, da altri parenti o da affini dell'assicurato stabilmente con lui conviventi o da
    domestici»
    The spouse was added by the Constitutional Court: [RD:1942:262 art. 1916] «nella parte in cui non annovera, tra le persone nei
    confronti delle quali non e' ammessa surrogazione, il coniuge dell'assicurato». Never for what is owed to the insured
    [RD:1942:262 art. 1916] «a titolo di risarcimento del danno biologico». -/
def subrogated (w : Wrongdoer) (intent biologicalDamage : Bool) : Bool :=
  !biologicalDamage && (intent || match w with
    | .stranger => true
    | .spouse | .domesticWorker => false
    | .relative lives => !lives)

/-! ## Insurance of civil liability -/

/-- Whether the claim of a third person is covered: the event, not the claim, must fall in the time of the insurance.
    [RD:1942:262 art. 1917] «e' obbligato a tenere indenne l'assicurato di quanto questi, in conseguenza del fatto accaduto durante
    il tempo dell'assicurazione, deve pagare a un terzo, in dipendenza della responsabilita' dedotta nel contratto. Sono esclusi i
    danni derivanti da fatti dolosi.»
    This article excludes intent only. Whether gross fault, which art. 1900 leaves out unless otherwise agreed
    (`coversCausedLoss`), is excluded here as well it does not say.
    This first paragraph is not among those that art. 1932 protects: whether a clause that asks for the claim to come within the
    time of the insurance stands, these articles do not say. -/
def liabilityCovered (eventDuringInsurance liabilityNamedInContract intentional : Bool) : Bool :=
  eventDuringInsurance && liabilityNamedInContract && !intentional

/-- Costs of defence that the insurer bears; `none` if more than the sum insured is owed to the injured person: then the costs
    of the case are shared by interest, `sharedDefence`.
    [RD:1942:262 art. 1917] «Le spese sostenute per resistere all'azione del danneggiato contro l'assicurato sono a carico
    dell'assicuratore nei limiti del quarto della somma assicurata.» -/
def defenceCosts (costs insured owed : Nat) : Option NatCents :=
  if insured < owed then none else some (min costs (insured / 4))

/-- [RD:1942:262 art. 1917] «Tuttavia, nel caso che sia dovuta al danneggiato una somma superiore al capitale assicurato, le spese
    giudiziali si ripartiscono tra assicuratore e assicurato in proporzione del rispettivo interesse.»
    Reading adopted: the interest of the insurer is the sum insured, that of the insured the rest of what is owed. The article does
    not say whether the limit of a quarter goes on to apply. -/
def sharedDefence (costs insured owed : Nat) : NatCents := if insured < owed then costs * insured / owed else costs

/-- Whether the insurer must pay the injured person directly.
    [RD:1942:262 art. 1917] «ha facolta', previa comunicazione all'assicurato, di pagare direttamente al terzo danneggiato
    l'indennita' dovuta, ed e' obbligato al pagamento diretto se l'assicurato lo richiede» -/
def mustPayDirectly (insuredAsks : Bool) : Bool := insuredAsks

/-- Day from which the two years of limitation run for the insured: the claim or the action of the injured person. Telling the
    insurer of it stops the time.
    [RD:1942:262 art. 2952] «il termine decorre dal giorno in cui il terzo ha richiesto il risarcimento all'assicurato o ha
    promosso contro di questo l'azione», «sospende il corso della prescrizione finche' il credito del danneggiato non sia
    divenuto liquido ed esigibile oppure il diritto del terzo danneggiato non sia prescritto»
    `none` while the time stands still. The periods are those of `Limitation.Right.months`. -/
def liabilityClaimBarredAfter (claimByThird : Date) (insurerTold : Bool) : Option Date :=
  if insurerTold then none else some (Limitation.Right.insurance.expiry claimByThird)

/-! ## Sale of the things insured -/

/-- Last day on which the buyer, told of the insurance, can say that he does not take it over; the seller who tells neither side
    goes on owing the premiums. With a policy to order or to bearer nobody can withdraw: `none`.
    [RD:1942:262 art. 1918] «L'alienazione delle cose assicurate non e' causa di scioglimento del contratto di assicurazione.»
    [RD:1942:262 art. 1918] «entro dieci giorni dalla scadenza del primo premio successivo all'alienazione, non dichiara
    all'assicuratore, mediante raccomandata, che non intende subentrare nel contratto», «cosi' quest'ultimo come l'acquirente non
    possono recedere dal contratto» -/
def buyerDeclinesBy (toOrderOrBearer : Bool) (firstPremiumAfterSale : Date) : Option Date :=
  if toOrderOrBearer then none else some (plainExpiry firstPremiumAfterSale (.days 10))

/-- Last day for the insurer to withdraw, and the notice he must give in days.
    [RD:1942:262 art. 1918] «L'assicuratore, entro dieci giorni da quello in cui ha avuto notizia dell'avvenuta alienazione, puo'
    recedere dal contratto con preavviso di quindici giorni» -/
def insurerLeavesAfterSale (toOrderOrBearer : Bool) (learntOfSale : Date) : Option (Date × Nat) :=
  if toOrderOrBearer then none else some (plainExpiry learntOfSale (.days 10), 15)

/-! ## Clauses less favourable to the insured -/

/-- Whether art. 1932 protects a paragraph; `par` counts the paragraphs of the article from 1. Every number is taken from the list.
    [RD:1942:262 art. 1932] «Le disposizioni degli articoli 1887, 1892, 1893, 1894, 1897, 1898, 1899, secondo comma, 1901, 1903, secondo
    comma, 1914, secondo comma, 1915, secondo comma, 1917, terzo e quarto comma e 1926 non possono essere derogate se non in senso
    piu' favorevole all'assicurato.» -/
def protectedRule (article par : Nat) : Bool :=
  match article with
  | 1887 | 1892 | 1893 | 1894 | 1897 | 1898 | 1901 | 1926 => true
  | 1899 | 1903 | 1914 | 1915 => par == 2
  | 1917 => par == 3 || par == 4
  | _ => false

/-- Whether a clause that departs from a rule of this chapter stands; `none`: art. 1932 does not name the rule and leaves the answer
    to the article itself (which may say *salvo patto contrario*) and to other laws.
    [RD:1942:262 art. 1932] «Le clausole che derogano in senso meno favorevole all'assicurato sono sostituite di diritto dalle
    corrispondenti disposizioni di legge.» -/
def clauseStands (article par : Nat) (lessFavourable : Bool) : Option Bool :=
  if protectedRule article par then some (!lessFavourable) else none

/-- FINDING: the right of the insured to leave a contract of more than five years after the fifth is in the first paragraph of
    art. 1899, where the law that wrote it put it: [L:2009:99 art. 21] «Al primo comma dell'articolo 1899 del codice civile, il
    secondo periodo e' sostituito dai seguenti»; and art. 1932 protects only the second, that on tacit extension. So the list does not
    say that a clause excluding that right is replaced. Nor does it name the three days for the notice of a loss (art. 1913). -/
theorem five_year_exit_not_on_the_list :
    clauseStands 1899 1 true = none ∧ clauseStands 1899 2 true = some false ∧ clauseStands 1913 1 true = none := by decide

/-- A clause that is better for the insured always survives the list. -/
theorem favourable_clause_stands (a p : Nat) : clauseStands a p false ≠ some false := by
  unfold clauseStands; split <;> simp

end ItalianLaw.Civil.Insurance
