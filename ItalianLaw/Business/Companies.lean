import ItalianLaw.Core.Money
import ItalianLaw.Business.Months

/-!
# Capital of the *società per azioni* and the *società a responsabilità limitata*

Minimum capital, contributions, legal reserve, losses beyond one third, distribution of profits, own
shares, reduction of capital and the payment of a withdrawing shareholder. Civil Code, artt. 2327,
2342–2343, 2357–2357-bis, 2430–2433, 2437–2437-quater, 2445–2447, 2463–2464, 2473, 2478-bis,
2482–2482-quater. Amounts are cents. Special laws (banks, innovative start-ups, listed companies) are
not modelled. For the losses that emerged in the financial year under way on 31 December 2022 art. 6 of
D.L. 23/2020 puts the duties of artt. 2446, second paragraph, 2447, 2482-bis, fourth paragraph, and 2482-ter off
to the fifth following year; that is not modelled either.
Cooperatives: `Business/Cooperatives.lean` comes first. They have no fixed capital and rules of their own on the greatest holding,
the legal reserve, dividends, withdrawal and payment of a member; the rules here apply only where those are silent.

LEFT OUT DL:2020:23 6: the suspension of the duties on losses of the year under way on 31 December 2022
LEFT OUT RD:1942:262 2343: who gets the shares after a cancellation (last sentence); sworn report and control
LEFT OUT RD:1942:262 2430: special laws on the legal reserve
LEFT OUT RD:1942:262 2437: further grounds in the statute; companies under direction and coordination
LEFT OUT RD:1942:262 2437-bis: loss of effect when the resolution is revoked within ninety days or the company dissolved
LEFT OUT RD:1942:262 2445: creditors opposing are an input; limits of artt. 2413 (bonds) and 2357 (own shares after it)
LEFT OUT RD:1942:262 2463-bis: natural persons only, standard deed; other rules of the s.r.l. apply where compatible
LEFT OUT RD:1942:262 2473: grounds of withdrawal in an s.r.l.; companies under direction and coordination
LEFT OUT RD:1942:262 2478-bis: time limits for the presentation and deposit of the accounts
-/

namespace ItalianLaw.Business.Companies

open ItalianLaw.Core

/-! ## Minimum capital and contributions -/

inductive Company where
  | spa            -- società per azioni
  | srl            -- società a responsabilità limitata
  | simplifiedSrl  -- società a responsabilità limitata semplificata
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2327] «La societa' per azioni deve costituirsi con un capitale non inferiore a
    cinquantamila euro.»
    [RD:1942:262 art. 2463] «l'ammontare del capitale, non inferiore a diecimila euro» -/
def Company.ordinaryMinimum : Company → NatCents
  | .spa => euros 50000
  | .srl | .simplifiedSrl => euros 10000

/-- [RD:1942:262 art. 2463] «L'ammontare del capitale puo' essere determinato in misura inferiore a euro
    diecimila, pari almeno a un euro.»
    [RD:1942:262 art. 2463-bis] «l'ammontare del capitale sociale, pari almeno ad 1 euro e inferiore
    all'importo di 10.000 euro previsto all'articolo 2463» -/
def Company.capitalAllowed (c : Company) (capital : NatCents) : Prop :=
  match c with
  | .spa => euros 50000 ≤ capital
  | .srl => euros 1 ≤ capital
  | .simplifiedSrl => euros 1 ≤ capital ∧ capital < euros 10000

instance (c : Company) (k : NatCents) : Decidable (c.capitalAllowed k) := by
  cases c <;> unfold Company.capitalAllowed <;> infer_instance

/-- What the founders promise in money and in kind. -/
structure Contributions where
  cash : NatCents
  inKind : NatCents
  /-- Share premium. -/
  premium : NatCents
  /-- Formed by the unilateral act of a single member. -/
  unilateral : Bool

/-- What is paid at the signature of the deed is enough.
    [RD:1942:262 art. 2342] «deve essere versato presso una banca almeno il venticinque per cento dei
    conferimenti in danaro o, nel caso di costituzione con atto unilaterale, il loro intero ammontare»
    and «Le azioni corrispondenti a tali conferimenti devono essere integralmente liberate al momento
    della sottoscrizione.»
    [RD:1942:262 art. 2464] «almeno il venticinque per cento dei conferimenti in danaro e l'intero
    soprapprezzo o, nel caso di costituzione con atto unilaterale, il loro intero ammontare»
    [RD:1942:262 art. 2463] «In tal caso i conferimenti devono farsi in denaro e devono essere versati
    per intero»
    Reading adopted: art. 2342 does not name the premium of an s.p.a. (art. 2439 does, for a later increase
    of the capital, and art. 2464 for the s.r.l., both beside the contributions), so it is not among the
    contributions in cash, and what is paid of it at the formation is not checked. `cash` and `inKind` are
    without the premium; together they are the capital.
    Not modelled: the ninety days for what is still due when a single member is left; the insurance policy or bank guarantee that may replace the payment in an s.r.l. -/
def paidEnough (c : Company) (k : Contributions) (cashPaid inKindPaid premiumPaid : NatCents) : Prop :=
  k.inKind ≤ inKindPaid ∧
  (if k.unilateral then k.cash ≤ cashPaid else k.cash ≤ 4 * cashPaid) ∧
  match c with
  | .spa => True
  | .srl => k.premium ≤ premiumPaid ∧
      (k.cash + k.inKind < euros 10000 → k.inKind = 0 ∧ k.cash ≤ cashPaid)
  | .simplifiedSrl => k.premium ≤ premiumPaid ∧ k.inKind = 0 ∧ k.cash ≤ cashPaid

/-- At least a quarter of any promised capital is there on the first day, whatever the type. -/
theorem quarter_always_paid (c : Company) (k : Contributions) (a b p : NatCents)
    (h : paidEnough c k a b p) : k.cash + k.inKind ≤ 4 * (a + b) := by
  obtain ⟨h1, h2, _⟩ := h
  simp only [NatCents] at *
  split at h2 <;> omega

/-- The smaller companies must pay more: an s.r.l. with a capital below the ordinary minimum starts with
    all of it, while an s.p.a. of 50 000 euros may start with 12 500 euros in the bank. -/
theorem small_srl_fully_paid (k : Contributions) (a b p : NatCents) (h : paidEnough .srl k a b p)
    (hk : k.cash + k.inKind < euros 10000) : k.cash + k.inKind ≤ a + b := by
  obtain ⟨_, _, _, h3⟩ := h
  obtain ⟨h4, h5⟩ := h3 hk
  simp only [NatCents] at *
  omega

/-- [RD:1942:262 art. 2343] «Se risulta che il valore dei beni o dei crediti conferiti era inferiore di
    oltre un quinto a quello per cui avvenne il conferimento, la societa' deve proporzionalmente ridurre
    il capitale sociale». The capital recognized for a contribution in kind after the check. The member
    may pay the difference or withdraw instead. -/
def capitalAfterCheck (assigned actual : NatCents) : NatCents :=
  if 5 * actual < 4 * assigned then actual else assigned

/-- The check guarantees four fifths of the capital raised in kind, not all of it: an overvaluation of
    exactly one fifth stays on the books. -/
theorem check_covers_four_fifths (assigned actual : NatCents) :
    4 * capitalAfterCheck assigned actual ≤ 5 * actual ∧
    capitalAfterCheck (euros 100000) (euros 80000) = euros 100000 := by
  refine ⟨?_, by decide⟩
  simp only [capitalAfterCheck, NatCents] at *
  split <;> omega

/-! ## Legal reserve -/

/-- Smallest whole number of cents that is at least `amount / n`. -/
def partOf (n amount : Nat) : Nat := (amount + (n - 1)) / n

/-- [RD:1942:262 art. 2430] «Dagli utili netti annuali deve essere dedotta una somma corrispondente
    almeno alla ventesima parte di essi per costituire una riserva, fino a che questa non abbia raggiunto
    il quinto del capitale sociale.» Reading adopted: the last allocation need only fill the gap. -/
def ordinaryAllocation (capital reserve profit : NatCents) : NatCents :=
  min (partOf 20 profit) (partOf 5 capital - reserve)

/-- [RD:1942:262 art. 2463] «deve essere almeno pari a un quinto degli stessi, fino a che la riserva non
    abbia raggiunto, unitamente al capitale, l'ammontare di diecimila euro» -/
def reinforcedAllocation (capital reserve profit : NatCents) : NatCents :=
  min (partOf 5 profit) (euros 10000 - (capital + reserve))

/-- The compulsory allocation of the year. Reading adopted: once capital and reserve make 10 000 euros
    the ordinary rule of art. 2430 applies again, since art. 2463 speaks of [RD:1942:262 art. 2463] «la riserva prevista
    dall'articolo 2430». -/
def allocation (c : Company) (capital reserve profit : NatCents) : NatCents :=
  if c ≠ .spa ∧ capital + reserve < euros 10000 then reinforcedAllocation capital reserve profit
  else ordinaryAllocation capital reserve profit

theorem allocation_le_profit (c : Company) (k r p : NatCents) : allocation c k r p ≤ p := by
  unfold allocation
  split <;> simp only [reinforcedAllocation, ordinaryAllocation, partOf, NatCents, euros] at * <;> omega

/-- A full reserve asks for nothing more, and a reserve that is not full never gets nothing out of a
    profit, however small. -/
theorem ordinaryAllocation_zero_iff (k r p : NatCents) (hp : 0 < p) :
    ordinaryAllocation k r p = 0 ↔ k ≤ 5 * r := by
  simp only [ordinaryAllocation, partOf, NatCents] at *
  omega

/-- For a capital up to five sixths of 10 000 euros the reinforced rule sets aside at least as much as
    the ordinary one would, whatever the profit and the reserve. -/
theorem reinforced_ge_ordinary (k r p : NatCents) (h : 6 * k + 5 ≤ 5 * euros 10000) :
    ordinaryAllocation k r p ≤ reinforcedAllocation k r p := by
  simp only [ordinaryAllocation, reinforcedAllocation, partOf, NatCents, euros] at *
  omega

/-- When capital and reserve together reach 10 000 euros, the reserve is also complete under art. 2430,
    provided the capital is at most five sixths of that sum (8 333.33 euros). -/
theorem reinforced_completes_ordinary (k r p : NatCents) (h : euros 10000 ≤ k + r)
    (hk : 6 * k ≤ 5 * euros 10000) : ordinaryAllocation k r p = 0 := by
  simp only [ordinaryAllocation, partOf, NatCents, euros] at *
  omega

/-- Above that the member of a small s.r.l. meets two rules one after the other: with a capital of
    9 000 euros one fifth of the profit is due until the reserve is 1 000, then one twentieth until it is
    1 800. -/
theorem two_reserve_regimes :
    allocation .srl (euros 9000) (euros 0) (euros 1000) = euros 200 ∧
    allocation .srl (euros 9000) (euros 1000) (euros 1000) = euros 50 ∧
    allocation .srl (euros 9000) (euros 1800) (euros 1000) = 0 := by decide

/-! ## Profits -/

/-- Balance sheet at the end of a year, with the profit of the year still to be allocated. -/
structure Accounts where
  capital : NatCents
  legalReserve : NatCents
  otherReserves : NatCents
  pastLosses : NatCents
  profit : NatCents

def Accounts.netAssets (a : Accounts) : Int :=
  a.capital + a.legalReserve + a.otherReserves + a.profit - a.pastLosses

/-- [RD:1942:262 art. 2433] «Non possono essere pagati dividendi sulle azioni, se non per utili realmente
    conseguiti e risultanti dal bilancio regolarmente approvato. Se si verifica una perdita del capitale
    sociale, non puo' farsi luogo a ripartizione di utili fino a che il capitale non sia reintegrato o
    ridotto in misura corrispondente.»
    [RD:1942:262 art. 2478-bis] «Se si verifica una perdita del capitale sociale, non puo' farsi luogo a
    ripartizione degli utili»
    `dividend` is what is paid out of the profit of the year. Profits set aside in earlier years may be
    distributed too; that is not modelled, so a `dividend` above the profit of the year is not decided here. -/
def mayDistribute (c : Company) (a : Accounts) (dividend : NatCents) : Prop :=
  dividend + allocation c a.capital a.legalReserve a.profit ≤ a.profit ∧
  (dividend = 0 ∨ (a.capital : Int) ≤ a.netAssets - dividend)

instance (c : Company) (a : Accounts) (d : NatCents) : Decidable (mayDistribute c a d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A dividend out of the profit of the year leaves the capital covered, and what is paid out,
    what goes to the reserve and what is carried forward add up to the profit. -/
theorem dividend_preserves_capital (c : Company) (a : Accounts) (d : NatCents) (hd : 0 < d)
    (h : mayDistribute c a d) :
    (a.capital : Int) ≤ a.netAssets - d ∧
    ∃ carried, d + allocation c a.capital a.legalReserve a.profit + carried = a.profit := by
  obtain ⟨h1, h2⟩ := h
  simp only [NatCents] at *
  exact ⟨by omega, a.profit - (d + allocation c a.capital a.legalReserve a.profit), by omega⟩

/-- A profit that does not make good a loss of capital cannot be paid out. -/
theorem no_dividend_while_capital_is_lost (c : Company) (a : Accounts) (d : NatCents)
    (h : mayDistribute c a d) (hl : a.netAssets ≤ a.capital) : d = 0 := by
  obtain ⟨_, h2⟩ := h
  simp only [NatCents] at *
  omega

/-- Whoever may pay a dividend may pay a smaller one. -/
theorem smaller_dividend (c : Company) (a : Accounts) (d e : NatCents) (h : mayDistribute c a d)
    (he : e ≤ d) : mayDistribute c a e := by
  simp only [mayDistribute, NatCents] at *
  omega

/-! ## Losses beyond one third -/

/-- [RD:1942:262 art. 2446] «Quando risulta che il capitale e' diminuito di oltre un terzo in conseguenza
    di perdite, gli amministratori […] devono senza indugio convocare l'assemblea»
    [RD:1942:262 art. 2482-bis] «Quando risulta che il capitale e' diminuito di oltre un terzo in
    conseguenza di perdite». Reading adopted: losses consume the reserves first, so the capital that is
    left is the net assets, and the loss is `capital - netAssets`. -/
def lostOverThird (capital : NatCents) (netAssets : Int) : Prop :=
  (capital : Int) < 3 * (capital - netAssets)

/-- [RD:1942:262 art. 2446] «Se entro l'esercizio successivo la perdita non risulta diminuita a meno di
    un terzo, l'assemblea ordinaria […] deve ridurre il capitale in proporzione delle perdite
    accertate.» -/
def mustReduceNextYear (capital : NatCents) (netAssets : Int) : Prop :=
  ¬ 3 * ((capital : Int) - netAssets) < capital

/-- [RD:1942:262 art. 2447] «Se, per la perdita di oltre un terzo del capitale, questo si riduce al
    disotto del minimo stabilito dall'articolo 2327»: the meeting must at once reduce and raise the
    capital or transform the company; there is no year of grace.
    [RD:1942:262 art. 2482-ter] «Se, per la perdita di oltre un terzo del capitale, questo si riduce al
    disotto del minimo stabilito dal numero 4) dell'articolo 2463» «E' fatta salva la possibilita' di
    deliberare la trasformazione della societa'.» -/
def mustRecapitalize (minimum capital : NatCents) (netAssets : Int) : Prop :=
  lostOverThird capital netAssets ∧ netAssets < minimum

instance (k : NatCents) (n : Int) : Decidable (lostOverThird k n) := inferInstanceAs (Decidable (_ < _))
instance (k : NatCents) (n : Int) : Decidable (mustReduceNextYear k n) :=
  inferInstanceAs (Decidable (¬ _))
instance (m k : NatCents) (n : Int) : Decidable (mustRecapitalize m k n) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- FINDING: art. 2446 opens the procedure for a loss of more than a third and closes it only for a loss
    of less than a third. A loss of exactly one third asks for nothing in the first year, but forces a
    reduction of the capital if a larger loss came down to it in the second. The two tests differ at this
    point only. -/
theorem exactly_one_third (capital : NatCents) (n : Int) :
    (mustReduceNextYear capital n ∧ ¬ lostOverThird capital n) ↔ 3 * (capital - n) = capital := by
  simp only [mustReduceNextYear, lostOverThird]; omega

/-- FINDING: the year of grace of artt. 2446 and 2482-bis does not exist for small capitals. Up to one
    and a half times the minimum (75 000 euros for an s.p.a., 15 000 for an s.r.l.) every loss over one
    third takes the capital below the minimum, and the meeting must act at once. -/
theorem no_grace_for_small_capital (minimum capital : NatCents) (n : Int)
    (h : 2 * capital ≤ 3 * minimum) (l : lostOverThird capital n) :
    mustRecapitalize minimum capital n := by
  simp only [mustRecapitalize, lostOverThird, NatCents] at *; omega

/-- The bound is exact: with any larger capital some loss over a third leaves the year of grace. -/
theorem grace_above (minimum capital : NatCents) (h : 3 * minimum + 3 ≤ 2 * capital) :
    ∃ n : Int, lostOverThird capital n ∧ ¬ mustRecapitalize minimum capital n := by
  refine ⟨minimum, ?_⟩
  simp only [mustRecapitalize, lostOverThird, NatCents] at *; omega

/-- A capital below the minimum is tolerated when the loss is a third or less: 60 000 euros reduced to
    45 000 trigger neither article. -/
theorem below_minimum_tolerated :
    ¬ lostOverThird (euros 60000) (euros 45000 : Nat) ∧
    ¬ mustRecapitalize (Company.ordinaryMinimum .spa) (euros 60000) (euros 45000 : Nat) := by decide

/-- FINDING: art. 2482-ter measures the loss against number 4) of art. 2463, 10 000 euros, although the
    later paragraphs of that article let an s.r.l. live with one euro, and nothing coordinates the two. If
    the reference is taken at its word, a small s.r.l. that loses more than a third must raise its capital
    to 10 000 euros, more than it needed to be founded, or be transformed. The text does not decide it: such
    a capital was under 10 000 euros before the loss and is not brought there by it. So the minimum is an
    input of `mustRecapitalize`; this is the first reading, the next theorem the second. -/
theorem small_srl_must_exceed_its_origin (capital : NatCents) (n : Int)
    (h : capital < euros 10000) (l : lostOverThird capital n) :
    mustRecapitalize (Company.ordinaryMinimum .srl) capital n ∧
    capital < Company.ordinaryMinimum .srl := by
  simp only [mustRecapitalize, lostOverThird, Company.ordinaryMinimum, NatCents, euros] at *; omega

/-- Under the other reading, with one euro as the minimum, the same company would only have to act when
    its net assets fall below one euro. -/
theorem small_srl_other_reading :
    mustRecapitalize (Company.ordinaryMinimum .srl) (euros 5000) (euros 3000 : Nat) ∧
    ¬ mustRecapitalize (euros 1) (euros 5000) (euros 3000 : Nat) := by decide

/-- A worse balance sheet never relieves of the duties. -/
theorem duties_monotone (m k : NatCents) (n n' : Int) (h : n' ≤ n) :
    (lostOverThird k n → lostOverThird k n') ∧ (mustReduceNextYear k n → mustReduceNextYear k n') ∧
    (mustRecapitalize m k n → mustRecapitalize m k n') := by
  simp only [mustRecapitalize, lostOverThird, mustReduceNextYear]; omega

/-- Reduction in proportion to the losses: the capital becomes what is left. After it no loss remains and
    profits may be distributed again. -/
def reducedCapital (netAssets : Nat) : NatCents := netAssets

theorem reduction_clears (netAssets : Nat) (h : 0 < netAssets) :
    ¬ mustReduceNextYear (reducedCapital netAssets) netAssets := by
  simp only [mustReduceNextYear, reducedCapital]; omega

/-- [RD:1942:262 art. 2482-quater] «In tutti i casi di riduzione del capitale per perdite e' esclusa ogni
    modificazione delle quote di partecipazione e dei diritti spettanti ai soci.» With quotas as parts
    `share / whole`, the reduced nominal value of two members keeps their ratio exactly. -/
theorem reduction_keeps_ratio (shareA shareB whole capital reduced : Nat)
    (valueA valueB : Nat) (ha : valueA * whole = shareA * capital) (hb : valueB * whole = shareB * capital)
    (newA newB : Nat) (hna : newA * whole = shareA * reduced) (hnb : newB * whole = shareB * reduced)
    (hw : 0 < whole) : newA * valueB = newB * valueA := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hw hw)
  calc newA * valueB * (whole * whole) = (newA * whole) * (valueB * whole) := by ac_rfl
    _ = (shareA * reduced) * (shareB * capital) := by rw [hna, hb]
    _ = (shareB * reduced) * (shareA * capital) := by ac_rfl
    _ = (newB * whole) * (valueA * whole) := by rw [hnb, ha]
    _ = newB * valueA * (whole * whole) := by ac_rfl

/-! ## Voluntary reduction and own shares -/

/-- [RD:1942:262 art. 2445] «La deliberazione puo' essere eseguita soltanto dopo novanta giorni dal giorno
    dell'iscrizione nel registro delle imprese, purche' entro questo termine nessun creditore sociale
    anteriore all'iscrizione abbia fatto opposizione.» and «dispone che l'operazione abbia luogo
    nonostante l'opposizione» (`opposed`: by a creditor older than the registration, within the ninety days);
    for the s.r.l. [RD:1942:262 art. 2482] «puo' essere eseguita soltanto dopo
    novanta giorni dal giorno dell'iscrizione nel registro delle imprese» -/
def reductionExecutable (minimum newCapital : NatCents) (registered today : Date)
    (opposed courtAllows : Bool) : Prop :=
  minimum ≤ newCapital ∧ registered.addDays 90 < today ∧ (opposed = false ∨ courtAllows = true)

/-- A planned purchase of own shares by an s.p.a. -/
structure Purchase where
  price : NatCents
  nominal : NatCents
  /-- Nominal value of the shares already bought under art. 2357 and of those that controlled companies hold. -/
  held : NatCents
  fullyPaidUp : Bool
  authorizedMonths : Nat
  withinAuthorization : Bool

/-- [RD:1942:262 art. 2357] «La societa' non puo' acquistare azioni proprie se non nei limiti degli utili
    distribuibili e delle riserve disponibili risultanti dall'ultimo bilancio regolarmente approvato.
    Possono essere acquistate soltanto azioni interamente liberate.» «la durata, non superiore ai diciotto
    mesi» «Il valore nominale delle azioni acquistate a norma del primo e secondo comma dalle societa' che
    fanno ricorso al mercato del capitale di rischio non puo' eccedere la quinta parte del capitale
    sociale, tenendosi conto a tal fine anche delle azioni possedute da societa' controllate.»
    The special cases of art. 2357-bis are in `acquisitionLawful`. -/
def Purchase.lawful (q : Purchase) (openCompany : Bool) (capital freeFunds : NatCents) : Prop :=
  q.price ≤ freeFunds ∧ q.fullyPaidUp = true ∧ q.authorizedMonths ≤ 18 ∧
  q.withinAuthorization = true ∧ (openCompany = true → 5 * (q.held + q.nominal) ≤ capital)

instance (q : Purchase) (o : Bool) (k f : NatCents) : Decidable (q.lawful o k f) := by
  unfold Purchase.lawful; infer_instance

/-- The cases in which the limits of art. 2357 do not hold.
    [RD:1942:262 art. 2357-bis] «Le limitazioni contenute nell'articolo 2357 non si applicano quando l'acquisto di
    azioni proprie avvenga: 1) in esecuzione di una deliberazione dell'assemblea di riduzione del capitale, da
    attuarsi mediante riscatto e annullamento di azioni; 2) a titolo gratuito, sempre che si tratti di azioni
    interamente liberate; 3) per effetto di successione universale o di fusione o scissione; 4) in occasione di
    esecuzione forzata per il soddisfacimento di un credito della societa', sempre che si tratti di azioni
    interamente liberate.»
    [RD:1942:262 art. 2437-quater] «utilizzando riserve disponibili anche in deroga a quanto previsto dal terzo
    comma dell'articolo 2357»: only the cap of one fifth is lifted. -/
inductive SpecialCase where
  | redemption          -- reduction of the capital by redemption and cancellation
  | gratuitous
  | universalSuccession -- merger and division included
  | forcedExecution
  | withdrawal          -- shares of a withdrawing member that nobody else took
  deriving DecidableEq, Repr

/-- Whether own shares may be acquired, in a special case or (`none`) by an ordinary purchase. For the
    shares of a withdrawing member the other limits of art. 2357 stay, since the derogation names only its third
    paragraph. -/
def acquisitionLawful (special : Option SpecialCase) (q : Purchase) (openCompany : Bool)
    (capital freeFunds : NatCents) : Prop :=
  match special with
  | none => q.lawful openCompany capital freeFunds
  | some .redemption | some .universalSuccession => True
  | some .gratuitous | some .forcedExecution => q.fullyPaidUp = true
  | some .withdrawal => q.lawful false capital freeFunds

instance (x : Option SpecialCase) (q : Purchase) (o : Bool) (k f : NatCents) :
    Decidable (acquisitionLawful x q o k f) := by
  unfold acquisitionLawful; split <;> infer_instance

/-- In the special cases a company on the capital market may pass the fifth of the capital. -/
theorem special_case_lifts_the_cap :
    let q : Purchase := ⟨0, euros 30000, 0, true, 0, false⟩
    acquisitionLawful (some .gratuitous) q true (euros 100000) 0 ∧
    ¬ acquisitionLawful none q true (euros 100000) 0 := by decide

/-- A lawful purchase is paid with free funds only: capital and legal reserve stay covered. -/
theorem purchase_preserves_capital (q : Purchase) (o : Bool) (capital legal free : NatCents)
    (netAssets : Nat) (hn : capital + legal + free ≤ netAssets) (h : q.lawful o capital free) :
    capital + legal ≤ netAssets - q.price := by
  have := h.1
  simp only [NatCents] at *; omega

/-- FINDING: outside the capital market nothing limits the share of its own capital that an s.p.a. may
    hold. For every capital the purchase of all shares but one cent is lawful if the free funds suffice;
    what this does to the meeting is in `Meetings.lean`. -/
theorem closed_company_may_buy_almost_all (capital : NatCents) :
    ∃ q : Purchase, q.lawful false capital capital ∧ q.held + q.nominal = capital - 1 := by
  refine ⟨⟨capital, capital - 1, 0, true, 18, true⟩, ?_, by simp⟩
  simp [Purchase.lawful]

/-- Time to sell: twelve months for shares bought against art. 2357; in the special cases 2) to 4) of art.
    2357-bis thirty-six, and only for what exceeds a fifth of the capital.
    [RD:1942:262 art. 2357] «debbono essere alienate secondo modalita' da determinarsi dall'assemblea,
    entro un anno dal loro acquisto»
    [RD:1942:262 art. 2357-bis] «il termine entro il quale deve avvenire l'alienazione e' di tre anni» -/
def disposalMonths (specialCase : Bool) : Nat := if specialCase then 36 else 12

theorem special_case_never_shorter (bought : Date) (h : Real bought) :
    bought.addMonths (disposalMonths false) ≤ bought.addMonths (disposalMonths true) :=
  addMonths_mono bought h (by decide)

/-! ## Withdrawal -/

/-- Subjects of the resolutions of art. 2437. A change of the object counts only
    [RD:1942:262 art. 2437] «quando consente un cambiamento significativo dell'attivita' della societa'»: to be assessed before. -/
inductive Cause where
  | changeOfObject | transformation | revocationOfLiquidation | removalOfCauses | changeOfValuation
  | votingOrParticipationRights
  | extensionOfTerm | transferRestrictions
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2437] «E' nullo ogni patto volto ad escludere o rendere piu' gravoso l'esercizio del
    diritto di recesso nelle ipotesi previste dal primo comma del presente articolo.» and «Salvo che lo
    statuto disponga diversamente, hanno diritto di recedere i soci che non hanno concorso
    all'approvazione delle deliberazioni riguardanti: a) la proroga del termine; b) l'introduzione o la
    rimozione di vincoli alla circolazione dei titoli azionari.» -/
def Cause.mandatory : Cause → Bool
  | .extensionOfTerm | .transferRestrictions => false
  | _ => true

/-- Whether a shareholder of an s.p.a. may withdraw because of a resolution. -/
def mayWithdraw (cause : Cause) (concurred excludedByStatute : Bool) : Bool :=
  !concurred && (cause.mandatory || !excludedByStatute)

theorem statute_cannot_exclude (cause : Cause) (h : cause.mandatory = true) (x : Bool) :
    mayWithdraw cause false x = true := by simp [mayWithdraw, h]

/-- Last day to send the letter of withdrawal. [RD:1942:262 art. 2437-bis] «entro quindici giorni
    dall'iscrizione nel registro delle imprese della delibera che lo legittima» and «Se il fatto che
    legittima il recesso e' diverso da una deliberazione, esso e' esercitato entro trenta giorni dalla sua
    conoscenza da parte del socio». So `none` means that the ground is not a resolution, and for a resolution
    knowledge does not count. -/
def withdrawalDeadline (resolutionRegistered : Option Date) (knownOn : Date) : Date :=
  match resolutionRegistered with
  | some d => d.addDays 15
  | none => knownOn.addDays 30

/-- A longer term of notice that the statute or the deed may set, as the last day for a letter sent on `sent`:
    [RD:1942:262 art. 2437] «lo statuto puo' prevedere un termine maggiore, non superiore ad un anno»
    [RD:1942:262 art. 2473] «l'atto costitutivo puo' prevedere un periodo di preavviso di durata maggiore purche'
    non superiore ad un anno». -/
def noticeTermAllowed (sent termEnd : Date) : Prop :=
  sent.addDays 180 ≤ termEnd ∧ termEnd ≤ sent.addYears 1

/-- Whether the notice a member gives is long enough, in a company without a fixed term whose shares are not
    listed: [RD:1942:262 art. 2437] «con il preavviso di almeno centottanta giorni»; the same in
    [RD:1942:262 art. 2473] «con un preavviso di almeno centottanta giorni». The year caps the term that the
    statute may ask for, not the notice that the member gives. `termEnd` is the end of the statute's longer
    term, if it has one that is allowed (`noticeTermAllowed`). -/
def statutoryNoticeValid (sent noticeEnd : Date) (termEnd : Option Date := none) : Prop :=
  sent.addDays 180 ≤ noticeEnd ∧ match termEnd with | none => True | some t => t ≤ noticeEnd

instance (a b : Date) : Decidable (noticeTermAllowed a b) := inferInstanceAs (Decidable (_ ∧ _))
instance (a b : Date) (t : Option Date) : Decidable (statutoryNoticeValid a b t) := by
  unfold statutoryNoticeValid; cases t <;> infer_instance

/-- A member may announce the withdrawal two years ahead. -/
theorem long_notice_is_valid : statutoryNoticeValid ⟨2026, 1, 1⟩ ⟨2028, 1, 1⟩ := by decide

/-- Who pays the leaving shareholder. -/
structure Payment where
  members : NatCents
  thirdParties : NatCents
  reserves : NatCents
  capitalReduction : NatCents
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2437-quater] «Gli amministratori offrono in opzione le azioni del socio recedente
    agli altri soci» «Qualora i soci non acquistino in tutto o in parte le azioni del recedente, gli
    amministratori possono collocarle presso terzi» «vengono rimborsate mediante acquisto da parte della
    societa' utilizzando riserve disponibili» «In assenza di utili e riserve disponibili, deve essere
    convocata l'assemblea straordinaria per deliberare la riduzione del capitale sociale, ovvero lo
    scioglimento della societa'.»
    [RD:1942:262 art. 2473] «il rimborso e' effettuato utilizzando riserve disponibili o, in mancanza,
    corrispondentemente riducendo il capitale sociale»
    `capitalReduction` is what the reduction has to bring if the meeting does not choose the dissolution. -/
def payment (value members thirdParties reserves : NatCents) : Payment :=
  let a := min value members
  let b := min (value - a) thirdParties
  let c := min (value - a - b) reserves
  ⟨a, b, c, value - a - b - c⟩

/-- The four sources add up to the whole value (unless the reduction of the capital fails). -/
theorem payment_conserves (v m t r : NatCents) :
    let p := payment v m t r
    p.members + p.thirdParties + p.reserves + p.capitalReduction = v := by
  simp only [payment, NatCents]; omega

/-- The capital is touched only when members, third parties and reserves are exhausted, and then for the
    exact shortfall. -/
theorem capital_is_last (v m t r : NatCents) :
    (payment v m t r).capitalReduction = v - (m + t + r) := by
  simp only [payment, NatCents]; omega

/-- [RD:1942:262 art. 2473] «qualora sulla base di esso non risulti possibile il rimborso della
    partecipazione del socio receduto, la societa' viene posta in liquidazione». «Esso» is art. 2482: this is
    its limit by the minimum capital; the other way to the liquidation, a creditor whose opposition is upheld, is
    not modelled. -/
def dissolvedByWithdrawal (minimum capital : NatCents) (paid : Payment) : Prop :=
  capital < minimum + paid.capitalReduction

/-- More bought by the other members never brings the company closer to dissolution. -/
theorem members_save_company (minimum capital v m m' t r : NatCents) (h : m ≤ m')
    (d : dissolvedByWithdrawal minimum capital (payment v m' t r)) :
    dissolvedByWithdrawal minimum capital (payment v m t r) := by
  simp only [dissolvedByWithdrawal, capital_is_last, NatCents] at *; omega

end ItalianLaw.Business.Companies
