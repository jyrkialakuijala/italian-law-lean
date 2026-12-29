import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Business.Insolvency

/-!
# Listed companies, bank deposits, interest, market abuse

Takeover bids and major holdings (*testo unico della finanza*, D.Lgs. 58/1998, artt. 14, 105–111,
120–121), sanctions for market abuse (artt. 184, 187-bis–187-terdecies), guarantee of deposits and
substitute interest rates (*testo unico bancario*, D.Lgs. 385/1993, artt. 91, 96-bis.1, 117, 118, 120).
The limit of usury (L. 108/1996) and the rate to compare with it are computed in `Civil.Loan`; here they are inputs.

LEFT OUT DLGS:1998:58 14: requirements on the holders of an investment firm; cited only for the paragraphs to which artt. 110 and 120 refer
LEFT OUT DLGS:1998:58 106: the exemptions, that of small and medium enterprises by their statutes included, are the input `exempt`; prices corrected by the Consob, shares with multiple votes and exchange offers are missing
LEFT OUT DLGS:1998:58 108: price, classes of securities and the Consob rules are missing
LEFT OUT DLGS:1998:58 109: increased voting rights; the case of a shareholders' agreement without purchases in the last twelve months belongs to the input `exempt`
LEFT OUT DLGS:1998:58 110: cited only for its references; loss of the vote, disposal within twelve months and the bid imposed by the Consob are missing
LEFT OUT DLGS:1998:58 120: thresholds that the Consob may lower or waive, changes of intentions, and holdings of the Ministry through subsidiaries, which these notify, are missing
LEFT OUT DLGS:1998:58 121: cited only for the limit; the case where the later company is not known, and limits exceeded by a bid for at least sixty per cent, are missing
LEFT OUT DLGS:1998:58 187-bis: the criteria for the increase are missing; attempt is in `Business.InsideInformation`
LEFT OUT DLGS:1998:58 187-ter.1: other infringements, natural persons, the lump-sum scales and the further measures are missing here (see `Business.InsideInformation`); the wording used is in force from 22 October 2026, the earlier one is not modelled
LEFT OUT DLGS:1998:58 187-quinquies: the increase up to ten times a considerable profit, and the defences of the entity, are missing
LEFT OUT DLGS:1998:58 187-terdecies: that the second authority also weighs the first sanction when it sets its own is missing
LEFT OUT DLGS:1993:385 91: preferential and secured claims, second-tier and subordinated debt, separate assets of clients and partial distributions are missing
LEFT OUT DLGS:1993:385 96-bis.1: deposits that are not eligible, such as those of banks and public bodies, are missing
LEFT OUT DLGS:1993:385 96-bis.2: cited only for the subrogation; times, suspension and loss of the refund are missing
LEFT OUT DLGS:1993:385 120: default interest on unpaid interest, and the dates of the yearly account, are missing
LEFT OUT RD:1942:262 1815: cited only for usury; the rest is in `Civil.Loan`
LEFT OUT RD:1930:1398 644: cited only for what makes interest usurious; the crime is missing
-/

namespace ItalianLaw.Business.Finance

open ItalianLaw.Core

/-! ## Mandatory takeover bid -/

/-- Voting rights of one holder, or of all who act in concert, before and after an acquisition. -/
structure Step where
  total : Nat
  before : Nat
  after : Nat
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 106] «venga a detenere una partecipazione superiore alla soglia del trenta per cento
    ovvero a disporre di diritti di voto in misura superiore al trenta per cento dei medesimi promuove
    un'offerta pubblica di acquisto rivolta a tutti i possessori di titoli» -/
def Step.crosses (s : Step) : Prop := 10 * s.before ≤ 3 * s.total ∧ 3 * s.total < 10 * s.after

/-- [DLGS:1998:58 art. 106] «l'obbligo di offerta consegue ad acquisti ovvero a maggiorazione dei diritti di
    voto superiori al 10 per cento del numero complessivo dei diritti di voto da parte di coloro che gia'
    detengono la partecipazione indicata nel comma 1 senza detenere la maggioranza dei diritti di voto
    nell'assemblea ordinaria». The paragraph leaves the cases to a regulation of the Consob, which is not modelled, and
    does not say over which period purchases are added up; here one step is all that counts together. -/
def Step.consolidates (s : Step) : Prop :=
  3 * s.total < 10 * s.before ∧ 2 * s.before ≤ s.total ∧ s.total < 10 * (s.after - s.before)

/-- `exempt` covers the exemptions of art. 106, paragraphs 3-quater to 6, of art. 107 and of art. 109, paragraph 2. -/
def Step.bidDue (s : Step) (exempt : Bool) : Prop := exempt = false ∧ (s.crosses ∨ s.consolidates)

instance (s : Step) : Decidable s.crosses := inferInstanceAs (Decidable (_ ∧ _))
instance (s : Step) : Decidable s.consolidates := inferInstanceAs (Decidable (_ ∧ _))
instance (s : Step) (e : Bool) : Decidable (s.bidDue e) := inferInstanceAs (Decidable (_ ∧ _))

/-- Buying more in the same step never removes the duty. -/
theorem bid_monotone (s : Step) (e : Bool) (more : Nat) (h : s.bidDue e) :
    Step.bidDue { s with after := s.after + more } e := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  simp only [Step.crosses, Step.consolidates] at *
  omega

/-- From at most 30 % nobody reaches a majority in one step without a bid. -/
theorem majority_needs_bid (s : Step) (h0 : 10 * s.before ≤ 3 * s.total) (h : s.total < 2 * s.after) :
    s.bidDue false := ⟨rfl, Or.inl ⟨h0, by omega⟩⟩

/-- FINDING: the step free of a bid is a tenth of the votes. From 31 % two steps make a majority without any bid, if they
    are not counted together (see `Step.consolidates`), and after the second the rule no longer applies.
    Whoever holds exactly 30 % may not take one more vote. -/
theorem creeping_control :
    ¬ Step.bidDue ⟨100, 31, 41⟩ false ∧ ¬ Step.bidDue ⟨100, 41, 51⟩ false ∧
    ¬ Step.bidDue ⟨100, 51, 90⟩ false ∧ Step.bidDue ⟨100, 30, 31⟩ false := by decide

/-- [DLGS:1998:58 art. 109] «Sono solidalmente tenuti agli obblighi previsti dagli articoli 106 e 108 le
    persone che agiscono di concerto quando vengano a detenere, a seguito di acquisti effettuati anche da
    uno solo di essi, una partecipazione complessiva superiore alle percentuali indicate». Holdings of the
    partners, before and after. -/
def concert (total : Nat) (before after : List Nat) : Step := ⟨total, before.sum, after.sum⟩

theorem mem_le_sum (x : Nat) (xs : List Nat) (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.1 h with e | h
    · simp [e]
    · have := ih h; simp; omega

/-- Dividing purchases among partners does not avoid the bid: if one of them alone goes over 30 % the
    concert is over it too, and only the sum counts. -/
theorem concert_catches_each (total : Nat) (before after : List Nat) (x : Nat) (hx : x ∈ after)
    (h : 3 * total < 10 * x) (hb : 10 * before.sum ≤ 3 * total) :
    (concert total before after).bidDue false := by
  have := mem_le_sum x after hx
  exact ⟨rfl, Or.inl ⟨hb, by simp only [concert]; omega⟩⟩

/-- [DLGS:1998:58 art. 106] «a un prezzo non inferiore a quello piu' elevato pagato dall'offerente e da
    persone che agiscono di concerto con il medesimo, nei sei mesi anteriori» and «Qualora non siano stati
    effettuati acquisti a titolo oneroso di titoli della medesima categoria nel periodo indicato, l'offerta
    e' promossa per tale categoria di titoli ad un prezzo non inferiore a quello medio ponderato di
    mercato». The corrections by the Consob and the rule on multiple-vote shares are not modelled. -/
def minimumPrice (paid : List NatCents) (marketAverage : NatCents) : NatCents :=
  match paid with
  | [] => marketAverage
  | p :: ps => ps.foldl max p

private theorem foldl_max_ge (p : Nat) (ps : List Nat) :
    p ≤ ps.foldl max p ∧ ∀ x ∈ ps, x ≤ ps.foldl max p := by
  induction ps generalizing p with
  | nil => simp
  | cons q ps ih =>
    obtain ⟨a, b⟩ := ih (max p q)
    refine ⟨by simp only [List.foldl_cons]; omega, fun x hx => ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with e | h
    · subst e; omega
    · exact b x h

/-- Equal treatment: nobody who sells in the bid gets less than anybody who sold to the bidder or its partners in the
    six months before, unless the Consob admits a lower price (paragraph 3, letter c). -/
theorem equal_treatment (paid : List NatCents) (avg : NatCents) : ∀ x ∈ paid, x ≤ minimumPrice paid avg := by
  intro x hx
  cases paid with
  | nil => simp at hx
  | cons p ps =>
    rcases List.mem_cons.1 hx with e | h
    · subst e; exact (foldl_max_ge x ps).1
    · exact (foldl_max_ge p ps).2 x h

/-! ## Sell-out and squeeze-out -/

/-- Position after a bid for all securities. -/
structure AfterBid where
  capital : Nat
  held : Nat
  /-- The intention to buy the rest was declared in the offer document. -/
  declared : Bool
  /-- A sufficient free float is restored within ninety days. -/
  floatRestored : Bool

/-- [DLGS:1998:58 art. 108] «una partecipazione almeno pari al novantacinque per cento del capitale
    rappresentato da titoli in una societa' italiana quotata ha l'obbligo di acquistare i restanti titoli da
    chi ne faccia richiesta» and «una partecipazione superiore al novanta per cento […] ha l'obbligo di
    acquistare i restanti titoli ammessi alla negoziazione in un mercato regolamentato da chi ne faccia
    richiesta se non ripristina entro novanta giorni un flottante sufficiente» -/
def AfterBid.mustBuy (a : AfterBid) : Prop :=
  95 * a.capital ≤ 100 * a.held ∨ (90 * a.capital < 100 * a.held ∧ a.floatRestored = false)

/-- [DLGS:1998:58 art. 111] «una partecipazione almeno pari al 90 per cento del capitale rappresentato da
    titoli in una societa' italiana quotata ha diritto di acquistare i titoli residui entro tre mesi» «se ha
    dichiarato nel documento d'offerta l'intenzione di avvalersi di tale diritto» -/
def AfterBid.mayBuy (a : AfterBid) : Prop := 90 * a.capital ≤ 100 * a.held ∧ a.declared = true

/-- Whoever must buy may also buy, if the intention was declared; -/
theorem duty_implies_right (a : AfterBid) (h : a.mustBuy) (hd : a.declared = true) : a.mayBuy := by
  refine ⟨?_, hd⟩
  rcases h with h | ⟨h, _⟩ <;> omega

/-- FINDING: but not the reverse. The right to buy starts at 90 per cent, the unconditional duty only at 95.
    From 90 up to 95 per cent the offeror who restores the float
    can force the minority out, while the minority cannot force the offeror to buy; at exactly 90 per cent
    this holds even without a float. -/
theorem right_without_duty (a : AfterBid) (hd : a.declared = true)
    (h1 : 90 * a.capital ≤ 100 * a.held) (h2 : 100 * a.held < 95 * a.capital)
    (hf : a.floatRestored = true ∨ 100 * a.held = 90 * a.capital) : a.mayBuy ∧ ¬ a.mustBuy := by
  refine ⟨⟨h1, hd⟩, ?_⟩
  rintro (h | ⟨h, k⟩)
  · omega
  · rcases hf with f | f
    · rw [f] at k; exact absurd k (by decide)
    · omega

/-! ## Major holdings -/

/-- [DLGS:1998:58 art. 120] «in misura superiore al tre per cento del capitale ne danno comunicazione» and
    «Nel caso in cui l'emittente sia una PMI, tale soglia e' pari al cinque per cento.» -/
def mustNotify (sme : Bool) (total held : Nat) : Prop :=
  (if sme then 5 else 3) * total < 100 * held

/-- [DLGS:1998:58 art. 120] «pari o superiore alle soglie del 10 per cento, 20 per cento e 25 per cento del
    relativo capitale». The thresholds, in per cent, reached by an acquisition. -/
def intentThresholds (total before after : Nat) : List Nat :=
  [10, 20, 25].filter fun p => decide (100 * before < p * total ∧ p * total ≤ 100 * after)

/-- The market learns of a bidder early: whoever owes a bid for crossing 30 % has to notify, in any
    company, and has declared intentions or must do so for this very step. -/
theorem bidder_is_known (s : Step) (sme : Bool) (h : s.crosses) :
    mustNotify sme s.total s.after ∧
    (25 * s.total ≤ 100 * s.before ∨ 25 ∈ intentThresholds s.total s.before s.after) := by
  obtain ⟨_, h2⟩ := h
  constructor
  · unfold mustNotify; split <;> omega
  · by_cases k : 25 * s.total ≤ 100 * s.before
    · exact Or.inl k
    · refine Or.inr ?_
      simp only [intentThresholds, List.mem_filter, decide_eq_true_eq]
      exact ⟨by decide, by omega, by omega⟩

/-- [DLGS:1998:58 art. 121] «la societa' che ha superato il limite successivamente non puo' esercitare il
    diritto di voto inerente alle azioni eccedenti e deve alienarle entro dodici mesi» and «Il limite
    richiamato nel comma 1 e' elevato al cinque per cento, ovvero, nei casi previsti dall'articolo 120,
    comma 2, secondo periodo, al dieci per cento». In per cent. -/
def crossHoldingLimit (sme agreementAuthorized : Bool) : Nat :=
  match sme, agreementAuthorized with
  | false, false => 3
  | true, false => 5
  | false, true => 5
  | true, true => 10

theorem agreement_only_raises (sme : Bool) :
    crossHoldingLimit sme false < crossHoldingLimit sme true := by cases sme <;> decide

/-- Contents of the last paragraphs of art. 14.
    [DLGS:1998:58 art. 14] «non possono essere esercitati i diritti di voto» (5), «In caso di inosservanza
    del divieto, la deliberazione od il diverso atto […] sono impugnabili» (6), «L'impugnazione puo' essere
    proposta anche dalla Banca d'Italia […] entro centottanta giorni» (7). -/
inductive Content where
  | votesSuspended | resolutionVoidable | timeLimit
  deriving DecidableEq, Repr

def article14 : Nat → Option Content
  | 5 => some .votesSuspended
  | 6 => some .resolutionVoidable
  | 7 => some .timeLimit
  | _ => none

/-- FINDING: the references of art. 110 to the paragraphs of art. 14 as now in force are one too low.
    [DLGS:1998:58 art. 110] «Nel caso in cui il diritto di voto venga esercitato, si applica l'articolo 14,
    comma 5. L'impugnazione puo' essere proposta anche dalla CONSOB entro il termine indicato
    nell'articolo 14, comma 6.» Paragraph 5 does not say what happens to the resolution, and paragraph 6 sets
    no time limit of its own. By a note to art. 14 the version before 2015 goes on applying until the implementing
    regulation is in force; whether that has happened, and the older numbers, are not in the text read here.
    [DLGS:1998:58 art. 120] «si applica l'articolo 14, comma 6. L'impugnazione puo' essere proposta anche
    dalla Consob entro il termine indicato nell'articolo 14, comma 7.» is right. -/
theorem article110_off_by_one :
    (article14 5, article14 6) ≠ (some .resolutionVoidable, some .timeLimit) ∧
    (article14 6, article14 7) = (some .resolutionVoidable, some .timeLimit) := by decide

/-! ## Guarantee of deposits -/

/-- One depositor at one bank. Shares in joint accounts are already divided. -/
structure Depositor where
  /-- Balances, own accounts and shares in joint ones. -/
  balances : List NatCents
  /-- For a natural person, the part credited or available for less than nine months that comes from rights in a home,
      divorce, retirement, end of a job, disability or death, insurance benefits, or damages for crimes against the person
      or unjust detention. -/
  protectedInflow : NatCents
  /-- Debts to the bank that are due and can be set off. -/
  dueDebts : NatCents
  /-- How much of these debts is set off against `protectedInflow`. The article does not say which part of the
      deposit a debt reduces. -/
  debtsOnProtected : NatCents

/-- [DLGS:1993:385 art. 96-bis.1] «si tiene conto della compensazione dell'ammontare complessivo del deposito
    con eventuali debiti del depositante nei confronti della banca, se esigibili» -/
def Depositor.net (d : Depositor) : NatCents := d.balances.sum - d.dueDebts

/-- [DLGS:1993:385 art. 96-bis.1] «e' pari a 100.000 euro per ciascun depositante» and «Il limite indicato al
    comma 3 non si applica, nei nove mesi successivi al loro accredito o al momento in cui divengono
    disponibili, ai depositi di persone fisiche aventi ad oggetto importi derivanti da» -/
def Depositor.guaranteed (d : Depositor) : NatCents :=
  let special := min (d.protectedInflow - d.debtsOnProtected) d.net
  special + min (euros 100000) (d.net - special)

/-- The guarantee never pays more than the deposit and always pays at least the smaller of the deposit and
    100 000 euros. -/
theorem guaranteed_bounds (d : Depositor) :
    d.guaranteed ≤ d.net ∧ min (euros 100000) d.net ≤ d.guaranteed := by
  simp only [Depositor.guaranteed, NatCents]; omega

/-- The limit is one for each depositor: opening more accounts at the same bank changes nothing. -/
theorem splitting_accounts_is_idle (xs : List NatCents) (x y p q r : NatCents) :
    Depositor.guaranteed ⟨(x + y) :: xs, p, q, r⟩ = Depositor.guaranteed ⟨x :: y :: xs, p, q, r⟩ := by
  simp only [Depositor.guaranteed, Depositor.net, List.sum_cons, Nat.add_assoc]

/-- A joint account covers each holder: 200 000 euros of two people are fully guaranteed. -/
theorem joint_account_doubles :
    Depositor.guaranteed ⟨[euros 100000], 0, 0, 0⟩ + Depositor.guaranteed ⟨[euros 100000], 0, 0, 0⟩
      = euros 200000 ∧
    Depositor.guaranteed ⟨[euros 200000], 0, 0, 0⟩ = euros 100000 := by decide

/-- Unsecured claims in the liquidation of a bank, by rank; the assets below are those left for them. [DLGS:1993:385 art. 91] «sono soddisfatti con preferenza
    rispetto ai crediti indicati alla lettera a): 1) i depositi protetti; 2) i crediti vantati dai sistemi di
    garanzia dei depositanti a seguito della surroga», then «la parte dei depositi di persone fisiche,
    microimprese, piccole e medie imprese ammissibili al rimborso e superiore all'importo previsto», then
    «gli altri depositi presso la banca», then the other unsecured claims, up to the second-tier and subordinated debt that
    comes after them all. -/
structure BankClaims where
  protectedOrFund : NatCents
  excessOfSmall : NatCents
  otherDeposits : NatCents
  unsecured : NatCents

def BankClaims.ranks (c : BankClaims) : List Nat :=
  [c.protectedOrFund, c.excessOfSmall, c.otherDeposits, c.unsecured]

/-- By subrogation the fund takes the place of those it has paid ([DLGS:1993:385 art. 96-bis.2] «subentrano
    nei diritti dei depositanti»), so paying out changes nothing for anybody else: the fund recovers what
    the protected depositors would have got, and loses the rest. -/
theorem fund_loss (assets : Nat) (c : BankClaims) :
    (Insolvency.waterfall assets c.ranks).head? = some (min assets c.protectedOrFund) ∧
    (Insolvency.waterfall assets c.ranks).sum = min assets c.ranks.sum :=
  ⟨rfl, Insolvency.waterfall_sum assets c.ranks⟩

/-- Other unsecured creditors absorb losses first: as long as they get a cent, no depositor has lost
    anything. -/
theorem depositors_before_bondholders (assets : Nat) (c : BankClaims)
    (h : c.protectedOrFund + c.excessOfSmall + c.otherDeposits < assets) :
    Insolvency.waterfall assets c.ranks =
      [c.protectedOrFund, c.excessOfSmall, c.otherDeposits,
        min (assets - c.protectedOrFund - c.excessOfSmall - c.otherDeposits) c.unsecured] := by
  simp only [NatCents] at *
  simp only [BankClaims.ranks, Insolvency.waterfall, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## Interest in bank contracts -/

/-- Rate that replaces a missing or void one, in basis points; lowest and highest rate of the one-year
    treasury bills in the twelve months before the contract and before the operation.
    [DLGS:1993:385 art. 117] «il tasso nominale minimo e quello massimo, rispettivamente per le operazioni
    attive e per quelle passive, dei buoni ordinari del tesoro annuali» «emessi nei dodici mesi precedenti
    la conclusione del contratto o, se piu' favorevoli per il cliente, emessi nei dodici mesi precedenti lo
    svolgimento dell'operazione» -/
structure BillRates where
  lowestAtContract : BasisPoints
  highestAtContract : BasisPoints
  lowestAtOperation : BasisPoints
  highestAtOperation : BasisPoints

def BillRates.onLoan (r : BillRates) : BasisPoints := min r.lowestAtContract r.lowestAtOperation
def BillRates.onDeposit (r : BillRates) : BasisPoints := max r.highestAtContract r.highestAtOperation

/-- The bank that leaves the rate out borrows from the client at no less than it lends. -/
theorem substitute_rate_favours_client (r : BillRates) (h : r.lowestAtContract ≤ r.highestAtContract) :
    r.onLoan ≤ r.onDeposit := by
  simp only [BillRates.onLoan, BillRates.onDeposit, BasisPoints] at *; omega

/-- [DLGS:1993:385 art. 120] «gli interessi debitori maturati […] non possono produrre interessi ulteriori,
    salvo quelli di mora, e sono calcolati esclusivamente sulla sorte capitale». Interest of `years` whole
    years, times 10000 to stay exact. -/
def simpleInterest (capital rate years : Nat) : Nat := capital * rate * years

/-- [DLGS:1993:385 art. 120] «il cliente puo' autorizzare, anche preventivamente, l'addebito degli interessi
    sul conto al momento in cui questi divengono esigibili; in questo caso la somma addebitata e'
    considerata sorte capitale»: debt after `years` years, times `10000 ^ years`. -/
def compoundDebt (capital rate : Nat) : Nat → Nat
  | 0 => capital
  | n + 1 => compoundDebt capital rate n * (10000 + rate)

/-- Default interest apart, which the article allows also on interest due, the authorization never helps the client: the
    debt grows at least as fast as with simple interest. -/
theorem authorization_costs (capital rate years : Nat) :
    (capital * 10000 + simpleInterest capital rate years) * 10000 ^ years
      ≤ compoundDebt capital rate years * 10000 := by
  induction years with
  | zero => simp [simpleInterest, compoundDebt]
  | succ n ih =>
    have low : capital * 10000 ^ n ≤ compoundDebt capital rate n := by
      have a : capital * 10000 * 10000 ^ n ≤ (capital * 10000 + simpleInterest capital rate n) * 10000 ^ n :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      have b : capital * 10000 ^ n * 10000 = capital * 10000 * 10000 ^ n := by ac_rfl
      exact Nat.le_of_mul_le_mul_right (by omega) (by decide : 0 < 10000)
    calc (capital * 10000 + simpleInterest capital rate (n + 1)) * 10000 ^ (n + 1)
        = (capital * 10000 + simpleInterest capital rate n) * 10000 ^ n * 10000
            + capital * 10000 ^ n * rate * 10000 := by
          simp only [simpleInterest, Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_one]
          have e1 : capital * rate * n * (10000 ^ n * 10000) = capital * rate * n * 10000 ^ n * 10000 := by
            ac_rfl
          have e2 : capital * rate * (10000 ^ n * 10000) = capital * 10000 ^ n * rate * 10000 := by ac_rfl
          have e3 : capital * 10000 * (10000 ^ n * 10000) = capital * 10000 * 10000 ^ n * 10000 := by ac_rfl
          omega
      _ ≤ compoundDebt capital rate n * 10000 * 10000 + compoundDebt capital rate n * rate * 10000 :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ih)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ low))
      _ = compoundDebt capital rate (n + 1) * 10000 := by
          simp only [compoundDebt, Nat.mul_add, Nat.add_mul]

/-- Rate of interest due; `none` while the second ground of usury is not assessed.
    [RD:1942:262 art. 1815] «Se sono convenuti interessi usurari, la clausola e' nulla e non sono dovuti
    interessi». `threshold` is the legal limit at the time of the agreement and `cost` the yearly cost to compare with it:
    [RD:1930:1398 art. 644] «si tiene conto delle commissioni, remunerazioni a qualsiasi titolo e delle spese, escluse
    quelle per imposte e tasse, collegate alla erogazione del credito» (`Civil.Loan.limitTimes4`, `Civil.Loan.Cost.rate`).
    `disproportionateInDifficulty` is the ground below the limit:
    [RD:1930:1398 art. 644] «Sono altresi' usurari gli interessi, anche se inferiori a tale limite, e gli altri vantaggi o
    compensi che, avuto riguardo alle concrete modalita' del fatto e al tasso medio praticato per operazioni similari,
    risultano comunque sproporzionati rispetto alla prestazione di denaro o di altra utilita', ovvero all'opera di
    mediazione, quando chi li ha dati o promessi si trova in condizioni di difficolta' economica o finanziaria.» -/
def rateDue (interest cost threshold : BasisPoints) (disproportionateInDifficulty : Finding) : Option BasisPoints :=
  if threshold < cost then some 0 else disproportionateInDifficulty.decide 0 interest

/-- The sanction is total: one basis point above the limit the lender keeps nothing. At the limit or below the interest
    stays only if it is not disproportionate towards a person in difficulty; so the limit is no safe harbour. Whatever is
    kept is never more than the limit. -/
theorem usury_cliff (threshold : BasisPoints) :
    rateDue threshold threshold threshold .denied = some threshold ∧
    (∀ f, rateDue (threshold + 1) (threshold + 1) threshold f = some 0) ∧
    (∀ interest cost, rateDue interest cost threshold .established = some 0) ∧
    ∀ interest cost f x, interest ≤ cost → rateDue interest cost threshold f = some x → x ≤ threshold := by
  refine ⟨by simp [rateDue, Finding.decide], fun f => by simp [rateDue], fun i c => ?_, fun i c f x hi h => ?_⟩
  · simp [rateDue, Finding.decide]
  · simp only [rateDue, BasisPoints] at *
    split at h
    · simp only [Option.some.injEq] at h; omega
    · cases f <;> simp only [Finding.decide, Option.some.injEq, reduceCtorEq] at h <;> omega

/-- [DLGS:1993:385 art. 118] «con preavviso minimo di due mesi» and «Le variazioni contrattuali per le quali
    non siano state osservate le prescrizioni del presente articolo sono inefficaci, se sfavorevoli per il
    cliente.» The rate of a loan after a unilateral change. `justified`: a clause specifically approved by the client allows
    changes of the rate, there is a justified reason, and the notice has the prescribed form and wording. For the rate such
    a clause is possible only in contracts [DLGS:1993:385 art. 118] «a tempo indeterminato»; in others
    [DLGS:1993:385 art. 118] «esclusivamente per le clausole non aventi ad oggetto i tassi di interesse», with an exception
    in paragraph 2-bis for clients who are neither consumers nor micro-enterprises. -/
def rateAfterChange (old new : BasisPoints) (justified : Bool) (noticed effective : Date) : BasisPoints :=
  if justified = true ∧ noticed.addMonths 2 ≤ effective then new else min old new

theorem irregular_change_never_hurts (old new : BasisPoints) (n e : Date) :
    rateAfterChange old new false n e ≤ old := by
  simp only [rateAfterChange, Bool.false_eq_true, false_and, ite_false]
  exact Nat.min_le_left _ _

/-! ## Market abuse -/

inductive Offence where
  | insiderByOffice    -- art. 184, paragraphs 1 and 2
  | insiderOther       -- art. 184, paragraph 3
  | administrative     -- art. 187-bis
  deriving DecidableEq, Repr

/-- Highest fine before the increase. [DLGS:1998:58 art. 184] «con la multa da euro ventimila a euro tre
    milioni» and «con la multa da euro ventimila a euro due milioni e cinquecentomila»
    [DLGS:1998:58 art. 187-bis] «con la sanzione amministrativa pecuniaria da ventimila euro a cinque milioni
    di euro» -/
def Offence.ordinaryMaximum : Offence → NatCents
  | .insiderByOffice => euros 3000000
  | .insiderOther => euros 2500000
  | .administrative => euros 5000000

/-- [DLGS:1998:58 art. 184] «la pena della multa puo' essere aumentata fino al triplo o fino al maggior
    importo di dieci volte il prodotto o il profitto conseguito dal reato»
    [DLGS:1998:58 art. 187-bis] «sono aumentate fino al triplo o fino al maggiore importo di dieci volte il
    profitto conseguito ovvero le perdite evitate»
    Both only if the ordinary fine appears inadequate even at its maximum. `profit` is the amount to be multiplied: for the
    crime the product or the profit, for the administrative offence the profit or the losses avoided. -/
def Offence.increasedMaximum (o : Offence) (profit : NatCents) : NatCents :=
  max (3 * o.ordinaryMaximum) (10 * profit)

/-- FINDING: the pecuniary scale of the administrative offence is higher than that of insider dealing as a crime, for the
    same amount to be multiplied; the two meet only from 1.5 million euros on. The crime adds prison, and only its fine may
    be measured on the product instead of the profit. -/
theorem administrative_fine_exceeds_criminal (o : Offence) (profit : NatCents) :
    o.increasedMaximum profit ≤ Offence.administrative.increasedMaximum profit ∧
    (euros 1500000 ≤ profit →
      o.increasedMaximum profit = Offence.administrative.increasedMaximum profit) := by
  cases o <;> simp only [Offence.increasedMaximum, Offence.ordinaryMaximum, euros] <;>
    refine ⟨?_, fun h => ?_⟩ <;> simp only [NatCents] at * <;> omega

/-- The increased fine can always reach ten times the profit. -/
theorem crime_does_not_pay (o : Offence) (profit : NatCents) : 10 * profit ≤ o.increasedMaximum profit :=
  Nat.le_max_right _ _

/-- What the second authority may still collect for the same fact. [DLGS:1998:58 art. 187-terdecies]
    «l'esazione della pena pecuniaria, della sanzione pecuniaria dipendente da reato ovvero della sanzione
    pecuniaria amministrativa e' limitata alla parte eccedente quella riscossa» -/
def stillCollectable (second collected : NatCents) : NatCents := second - collected

/-- In all, the heavier of the two fines is paid, whichever came first. -/
theorem double_track_pays_the_heavier (a b : NatCents) :
    a + stillCollectable b a = max a b ∧ b + stillCollectable a b = max a b := by
  simp only [stillCollectable, NatCents]; omega

/-- Highest fine for the entity, before the increase for a considerable profit (paragraph 2). [DLGS:1998:58 art. 187-quinquies] «da ventimila euro fino a quindici milioni
    di euro, ovvero fino al quindici per cento del fatturato, quando tale importo e' superiore a quindici
    milioni di euro e il fatturato e' determinabile» -/
def entityMaximum (turnover : Option NatCents) : NatCents :=
  max (euros 15000000) (applyBpsFloor (turnover.getD 0) 1500)

/-- The share of turnover starts to count above 100 million euros, and a turnover that cannot be
    determined is treated like a small one. -/
theorem entity_maximum_scales (t : NatCents) :
    (t ≤ euros 100000000 → entityMaximum (some t) = euros 15000000) ∧
    entityMaximum none ≤ entityMaximum (some t) := by
  simp only [entityMaximum, applyBpsFloor, euros, NatCents, Option.getD_some, Option.getD_none] at *
  omega

/-- Range of the fine of a company for late or missing publication of inside information (first) and for
    breaches on insider lists and managers' dealings (second).
    [DLGS:1998:58 art. 187-ter.1] «da cinquemila euro fino al 2 per cento del fatturato» and «da cinquemila
    euro fino allo 0,8 per cento del fatturato» -/
def disclosureRange (insiderLists : Bool) (turnover : NatCents) : NatCents × NatCents :=
  (euros 5000, applyBpsFloor turnover (if insiderLists then 80 else 200))

/-- FINDING: below a turnover of 250 000 euros (625 000 for the lists) the lowest fine is above the highest
    one, and the range is empty. Only the discretionary scale, for a result that is
    [DLGS:1998:58 art. 187-ter.1] «sproporzionatamente basso», leaves a lawful amount. -/
theorem empty_range (turnover : NatCents) :
    ((disclosureRange false turnover).2 < (disclosureRange false turnover).1 ↔ turnover < euros 250000) ∧
    ((disclosureRange true turnover).2 < (disclosureRange true turnover).1 ↔ turnover < euros 625000) := by
  simp only [disclosureRange, applyBpsFloor, euros, NatCents] at *; simp; omega

/-- [DLGS:1998:58 art. 187-ter.1] «Se il vantaggio ottenuto dall'autore della violazione come conseguenza
    della violazione stessa e' superiore ai limiti massimi indicati nel presente articolo, la sanzione
    amministrativa pecuniaria e' elevata fino al triplo dell'ammontare del vantaggio ottenuto» -/
def maximumWithAdvantage (maximum advantage : NatCents) : NatCents :=
  if maximum < advantage then 3 * advantage else maximum

/-- FINDING: a cliff. An advantage equal to the maximum leaves the maximum as it is; one cent more triples
    it. Confiscation apart, an offender who gained exactly the maximum loses nothing by the fine, one who gained a cent
    more may lose twice the gain. The multiple applies [DLGS:1998:58 art. 187-ter.1] «purche' tale ammontare sia
    determinabile». -/
theorem advantage_cliff (m : NatCents) :
    maximumWithAdvantage m m = m ∧ maximumWithAdvantage m (m + 1) = 3 * m + 3 := by
  simp only [maximumWithAdvantage, NatCents] at *
  refine ⟨by simp, ?_⟩
  rw [ite_eq_left (by omega)]; omega

end ItalianLaw.Business.Finance
