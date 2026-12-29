import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Interest on money debts

The legal rate and its yearly changes since 1999, exact accrual, order of imputation, compounding,
interest in default, late payment in commercial transactions with its link to the legal rate, and the
clauses on default interest and recovery costs.
Text: Civil Code, artt. 821, 1194, 1224, 1282–1284; D.Lgs. 231/2002, artt. 1–7-bis.

    COVERS RD:1942:262 1282-1284
    COVERS DLGS:2002:231 1-7
    LEFT OUT DLGS:2002:231 7-ter: figures on payment times in the social report of companies
    LEFT OUT RD:1942:262 821: only the rule on accrual day by day is used; not who owns the fruits
    LEFT OUT DLGS:2002:231 4: only the paragraphs on advances of cash to public bodies until 2020 (7-bis to 7-novies)
    LEFT OUT DLGS:2002:231 7-bis: practices, not clauses; they give only a right to damages
    LEFT OUT DL:2008:112 83-bis: carriage of goods by road is in Business/RoadHaulage
-/

namespace ItalianLaw.Civil.Interest

open ItalianLaw.Core

/-! ## The legal rate, year by year -/

/-- A ministerial decree that sets the legal rate from 1 January of `year`. -/
structure RateDecree where
  year : Nat
  issued : Date
  published : Date
  bps : BasisPoints
  deriving DecidableEq, Repr

/-- The decrees recorded in the update notes of the article, oldest first.
    [RD:1942:262 art. 1284] «fissata al 2,5 per cento in ragione d'anno, con decorrenza dal 1 gennaio
    1999» … «fissata al 5 per cento in ragione d'anno, con decorrenza dal 1° gennaio 2023», «Il Decreto
    29 novembre 2023 (in G.U. 11/12/2023, n. 288)», «fissata al 2,50 per cento in ragione d'anno, con
    decorrenza dal 1° gennaio 2024», «Il Decreto 10 dicembre 2024 (in G.U. 16/12/2024, n. 294)»,
    «fissata al 2 per cento in ragione d'anno, con decorrenza dal 1° gennaio 2025», «fissata all'1,60
    per cento in ragione d'anno, con decorrenza dal 1° gennaio 2026».
    The notes do not go further back than 1999. -/
def decrees : List RateDecree := [
  ⟨1999, ⟨1998, 12, 10⟩, ⟨1998, 12, 11⟩, 250⟩,
  ⟨2001, ⟨2000, 12, 11⟩, ⟨2000, 12, 15⟩, 350⟩,
  ⟨2002, ⟨2001, 12, 11⟩, ⟨2001, 12, 14⟩, 300⟩,
  ⟨2004, ⟨2003, 12, 1⟩,  ⟨2003, 12, 10⟩, 250⟩,
  ⟨2008, ⟨2007, 12, 12⟩, ⟨2007, 12, 15⟩, 300⟩,
  ⟨2010, ⟨2009, 12, 4⟩,  ⟨2009, 12, 15⟩, 100⟩,
  ⟨2011, ⟨2010, 12, 7⟩,  ⟨2010, 12, 15⟩, 150⟩,
  ⟨2012, ⟨2011, 12, 12⟩, ⟨2011, 12, 15⟩, 250⟩,
  ⟨2014, ⟨2013, 12, 12⟩, ⟨2013, 12, 13⟩, 100⟩,
  ⟨2015, ⟨2014, 12, 11⟩, ⟨2014, 12, 15⟩, 50⟩,
  ⟨2016, ⟨2015, 12, 11⟩, ⟨2015, 12, 15⟩, 20⟩,
  ⟨2017, ⟨2016, 12, 7⟩,  ⟨2016, 12, 14⟩, 10⟩,
  ⟨2018, ⟨2017, 12, 13⟩, ⟨2017, 12, 15⟩, 30⟩,
  ⟨2019, ⟨2018, 12, 12⟩, ⟨2018, 12, 15⟩, 80⟩,
  ⟨2020, ⟨2019, 12, 12⟩, ⟨2019, 12, 14⟩, 5⟩,
  ⟨2021, ⟨2020, 12, 11⟩, ⟨2020, 12, 15⟩, 1⟩,
  ⟨2022, ⟨2021, 12, 13⟩, ⟨2021, 12, 15⟩, 125⟩,
  ⟨2023, ⟨2022, 12, 13⟩, ⟨2022, 12, 15⟩, 500⟩,
  ⟨2024, ⟨2023, 11, 29⟩, ⟨2023, 12, 11⟩, 250⟩,
  ⟨2025, ⟨2024, 12, 10⟩, ⟨2024, 12, 16⟩, 200⟩,
  ⟨2026, ⟨2025, 12, 10⟩, ⟨2025, 12, 13⟩, 160⟩]

/-- The years for which the table answers. -/
def firstYear : Nat := 1999
def lastYear : Nat := 2026

/-- [RD:1942:262 art. 1284] «pubblicato nella Gazzetta Ufficiale della Repubblica italiana non oltre il
    15 dicembre dell'anno precedente a quello cui il saggio si riferisce» -/
def RateDecree.publishedInTime (d : RateDecree) : Bool :=
  decide (d.published ≤ ⟨(d.year : Int) - 1, 12, 15⟩)

/-- The legal rate in a year, given the decrees taken as valid; `none` outside the table.
    [RD:1942:262 art. 1284] «Qualora entro il 15 dicembre non sia fissata una nuova misura del saggio,
    questo rimane invariato per l'anno successivo.» -/
def legalRate (ds : List RateDecree) (year : Nat) : Option BasisPoints :=
  if firstYear ≤ year ∧ year ≤ lastYear then
    ((ds.filter (fun d => decide (d.year ≤ year))).getLast?).map (·.bps)
  else none

/-- Without a decree for the next year the rate goes on unchanged, whatever the decrees are. -/
theorem rate_carries_over (ds : List RateDecree) (y : Nat) (h1 : firstYear ≤ y) (h2 : y < lastYear)
    (h : ∀ d ∈ ds, d.year ≠ y + 1) : legalRate ds (y + 1) = legalRate ds y := by
  have hf : ds.filter (fun d => decide (d.year ≤ y + 1)) = ds.filter (fun d => decide (d.year ≤ y)) := by
    apply List.filter_congr
    intro d hd
    have := h d hd
    simp only [decide_eq_decide]
    omega
  have a : firstYear ≤ y + 1 ∧ y + 1 ≤ lastYear := by omega
  have b : firstYear ≤ y ∧ y ≤ lastYear := by omega
  simp only [legalRate, hf, a, b, and_self, ite_true]

/-- `legalRate` takes the last decree that applies, so the table must be in order of years; and it ends
    where `lastYear` says. A new decree added elsewhere, or without `lastYear`, breaks the build. -/
theorem table_in_order :
    (decrees.zip decrees.tail).all (fun p => decide (p.1.year < p.2.year)) = true ∧
    decrees.head?.map (·.year) = some firstYear ∧ decrees.getLast?.map (·.year) = some lastYear := by
  decide

/-- The table answers for each of its years; the extremes are one hundredth of a point and five points,
    two years apart. -/
theorem rate_range :
    (∀ i < 28, ∃ r, legalRate decrees (1999 + i) = some r ∧ 1 ≤ r ∧ r ≤ 500) ∧
    legalRate decrees 2021 = some 1 ∧ legalRate decrees 2023 = some 500 := by
  refine ⟨?_, by decide, by decide⟩
  have h : ∀ i < 28, ((legalRate decrees (1999 + i)).any fun r => decide (1 ≤ r ∧ r ≤ 500)) = true := by
    decide
  intro i hi
  have := h i hi
  cases k : legalRate decrees (1999 + i) with
  | none => simp [k] at this
  | some r => exact ⟨r, rfl, by simpa [k] using this⟩

/-- FINDING: the decree with the rate for 2025 was published on 16 December 2024, one day after the last
    day the code allows; it is the only late one of the twenty-one. By the letter of the article the rate
    for 2025 stays at 2,5 per cent instead of 2. (15 December 2024 was a Sunday. The code has no
    extension for this time limit, which is not one of limitation; if the last sentence, which
    speaks of a rate being fixed and not of its publication, looks at the day of issue, 10 December, the
    decree is in time.) -/
theorem decree_for_2025_is_late :
    (decrees.filter (fun d => !d.publishedInTime)).map (·.year) = [2025] ∧
    legalRate decrees 2025 = some 200 ∧
    legalRate (decrees.filter (·.publishedInTime)) 2025 = some 250 ∧
    legalRate (decrees.filter (·.publishedInTime)) 2026 = legalRate decrees 2026 ∧
    (∀ d ∈ decrees, d.issued ≤ ⟨(d.year : Int) - 1, 12, 15⟩) := by
  decide

/-! ## Exact accrual -/

/-- Epoch day of 1 January. -/
def yearStart (y : Nat) : Int := (⟨y, 1, 1⟩ : Date).toEpochDays

/-- Days of the year `y` after day `a` and up to day `b` included. [RD:1942:262 art. 821] «I frutti
    civili si acquistano giorno per giorno, in ragione della durata del diritto.» -/
def daysInYear (y : Nat) (a b : Int) : Nat :=
  (min b (yearStart (y + 1) - 1) - max a (yearStart y - 1)).toNat

/-- Simple interest over the `n` years from `y0`, times 10 000 · 365: capital × rate × days, summed
    without rounding.

    Reading adopted: a day bears 1/365 of the yearly rate, in leap years too (the code gives a
    yearly rate and says nothing about the length of the year). -/
def accruedScaled (rate : Nat → Nat) (capital : Nat) (y0 : Nat) : Nat → Int → Int → Nat
  | 0, _, _ => 0
  | n + 1, a, b =>
      accruedScaled rate capital y0 n a b + capital * rate (y0 + n) * daysInYear (y0 + n) a b

def scale : Nat := 10000 * 365

/-- Legal interest in cents from the day after `start` to `stop`, rounded down once at the end; `none`
    if the table does not cover the period or `stop` is before `start`. -/
def legalInterest (ds : List RateDecree) (capital : NatCents) (start stop : Date) : Option NatCents :=
  if (firstYear : Int) ≤ start.year ∧ stop.year ≤ (lastYear : Int) ∧ start ≤ stop then
    some (accruedScaled (fun y => (legalRate ds y).getD 0) capital firstYear (lastYear + 1 - firstYear)
      start.toEpochDays stop.toEpochDays / scale)
  else none

private theorem daysInYear_split (y : Nat) (a m b : Int) (h1 : a ≤ m) (h2 : m ≤ b)
    (hy : yearStart y ≤ yearStart (y + 1)) :
    daysInYear y a b = daysInYear y a m + daysInYear y m b := by
  unfold daysInYear; omega

private theorem yearStart_mono (y : Nat) : yearStart y ≤ yearStart (y + 1) := by
  simp only [yearStart, Date.toEpochDays]
  simp only [Nat.reduceLeDiff, ite_true, Nat.reduceLT, gt_iff_lt, ite_false]
  omega

/-- Nothing is gained or lost by reckoning a period in two parts, for any rates and any day between. -/
theorem accrual_additive (rate : Nat → Nat) (c y0 n : Nat) (a m b : Int) (h1 : a ≤ m) (h2 : m ≤ b) :
    accruedScaled rate c y0 n a b = accruedScaled rate c y0 n a m + accruedScaled rate c y0 n m b := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [accruedScaled, ih, daysInYear_split _ a m b h1 h2 (yearStart_mono _), Nat.mul_add]
      omega

/-- Higher rates never give less interest. -/
theorem accrual_mono_rate (r s : Nat → Nat) (h : ∀ y, r y ≤ s y) (c y0 n : Nat) (a b : Int) :
    accruedScaled r c y0 n a b ≤ accruedScaled s c y0 n a b := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
      exact Nat.add_le_add ih (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c (h _)))

/-- 10 000 euros owed from 31 December 2021 to 31 December 2025: 1,25 + 5 + 2,5 + 2 per cent, and one
    more day of 2024, 0,68 euros. If the rate of 2025 is the one the letter of art. 1284 gives, the
    creditor gets 50 euros more. -/
theorem four_years_example :
    legalInterest decrees 1000000 ⟨2021, 12, 31⟩ ⟨2025, 12, 31⟩ = some 107568 ∧
    legalInterest (decrees.filter (·.publishedInTime)) 1000000 ⟨2021, 12, 31⟩ ⟨2025, 12, 31⟩
      = some 112568 := by
  decide

/-- A period given backwards has no answer, rather than no interest. -/
theorem reversed_period_has_no_answer :
    legalInterest decrees 1000000 ⟨2025, 12, 31⟩ ⟨2021, 12, 31⟩ = none := by decide

/-! ## Which claims bear interest, and at what rate -/

/-- Kinds of claim that art. 1282 treats apart. -/
inductive ClaimKind where
  | ordinary
  | rent
  /-- Expenses for a thing to be given back, while the claimant enjoys it for nothing. -/
  | expensesWhileEnjoying
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1282] «I crediti liquidi ed esigibili di somme di danaro producono interessi di pieno
    diritto», «i crediti per fitti e pigioni non producono interessi se non dalla costituzione in mora».
    This is the rule when nothing else is provided; see `bearsInterestUnder`. -/
def bearsInterest (k : ClaimKind) (liquid due inDefault : Bool) : Bool :=
  liquid && due && match k with
    | .ordinary => true
    | .rent => inDefault
    | .expensesWhileEnjoying => false

/-- The same when the law or the parties provide otherwise (`some b`; `none`: nothing provided).
    [RD:1942:262 art. 1282] «salvo che la legge o il titolo stabiliscano diversamente», and for rents «Salvo
    patto contrario». -/
def bearsInterestUnder (provided : Option Bool) (k : ClaimKind) (liquid due inDefault : Bool) : Bool :=
  provided.getD (bearsInterest k liquid due inDefault)

/-- [RD:1942:262 art. 1284] «Allo stesso saggio si computano gli interessi convenzionali, se le parti non
    ne hanno determinato la misura. Gli interessi superiori alla misura legale devono essere determinati
    per iscritto; altrimenti sono dovuti nella misura legale.» -/
def conventionalRate (legal : BasisPoints) (agreed : Option BasisPoints) (inWriting : Bool) : BasisPoints :=
  match agreed with
  | none => legal
  | some r => if legal < r ∧ inWriting = false then legal else r

theorem unwritten_never_exceeds_legal (legal : BasisPoints) (agreed : Option BasisPoints) :
    conventionalRate legal agreed false ≤ legal := by
  cases agreed with
  | none => exact Nat.le_refl _
  | some r => 
    simp only [conventionalRate]
    split
    · exact Nat.le_refl _
    · next h => simp only [and_true] at h; exact Nat.le_of_not_lt h

/-- [RD:1942:262 art. 1283] «gli interessi scaduti possono produrre interessi solo dal giorno della domanda
    giudiziale o per effetto di convenzione posteriore alla loro scadenza, e sempre che si tratti di
    interessi dovuti almeno per sei mesi»
    Reading adopted: a claim in court made before the interest fell due counts too, from the day on which it is due; the
    other reading is that only interest already due on the day of the claim can bear interest. -/
structure Compounding where
  contraryUsage : Bool
  /-- When the interest fell due. -/
  maturity : Date
  /-- The interest is owed from the day after `owedFrom` to `owedTo`, as in `legalInterest`. -/
  owedFrom : Date
  owedTo : Date
  judicialDemand : Option Date
  agreement : Option Date
  deriving Repr

def Compounding.allowedOn (c : Compounding) (d : Date) : Prop :=
  c.contraryUsage = true ∨
  (c.owedFrom.addMonths 6 ≤ c.owedTo ∧ c.maturity ≤ d ∧
    ((c.judicialDemand.any fun j => decide (j ≤ d)) = true ∨
     (c.agreement.any fun a => decide (c.maturity < a ∧ a ≤ d)) = true))

/-- A clause made in advance never compounds interest: without usage and without a claim in court it
    must be younger than the maturity. -/
theorem no_compounding_in_advance (c : Compounding) (a d : Date) (hu : c.contraryUsage = false)
    (hj : c.judicialDemand = none) (ha : c.agreement = some a) (h : a ≤ c.maturity) :
    ¬ c.allowedOn d := by
  have hn : ¬ c.maturity < a := by
    intro hlt
    have h1 : c.maturity.toEpochDays < a.toEpochDays := hlt
    have h2 : a.toEpochDays ≤ c.maturity.toEpochDays := h
    omega
  simp [Compounding.allowedOn, hu, hj, ha, hn]

/-! ## Imputation of payments -/

/-- What is still owed: capital, and interest with costs. -/
structure Debt where
  capital : NatCents
  accessories : NatCents
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1194] «Il pagamento fatto in conto di capitale e d'interessi deve essere imputato
    prima agli interessi.» -/
def Debt.payInterestFirst (d : Debt) (p : NatCents) : Debt :=
  ⟨d.capital - (p - d.accessories), d.accessories - p⟩

def Debt.payCapitalFirst (d : Debt) (p : NatCents) : Debt :=
  ⟨d.capital - p, d.accessories - (p - d.capital)⟩

/-- [RD:1942:262 art. 1194] «Il debitore non puo' imputare il pagamento al capitale, piuttosto che agli
    interessi e alle spese, senza il consenso del creditore.» -/
def Debt.pay (d : Debt) (debtorNamesCapital creditorConsents : Bool) (p : NatCents) : Debt :=
  if debtorNamesCapital && creditorConsents then d.payCapitalFirst p else d.payInterestFirst p

/-- The order does not change what is owed on the day of payment, but interest first leaves at least as
    much capital, so at least as much interest to come: this is what the consent of art. 1194 guards. -/
theorem imputation_order (d : Debt) (p : NatCents) :
    (d.payInterestFirst p).capital + (d.payInterestFirst p).accessories
      = (d.payCapitalFirst p).capital + (d.payCapitalFirst p).accessories ∧
    (d.payCapitalFirst p).capital ≤ (d.payInterestFirst p).capital := by
  simp only [Debt.payInterestFirst, Debt.payCapitalFirst]
  dsimp only [NatCents] at *
  omega

/-! ## Interest in default -/

/-- [RD:1942:262 art. 1224] «sono dovuti dal giorno della mora gli interessi legali», «Se prima della mora
    erano dovuti interessi in misura superiore a quella legale, gli interessi moratori sono dovuti nella
    stessa misura.»

    Reading adopted: the comparison is made once, on the day of default, and the higher rate then stays
    as it was («nella stessa misura»). `legalAtDefault` is the legal rate of that day, `legalNow` that of
    the day for which interest is reckoned. -/
def defaultRate (owedBefore : Option BasisPoints) (legalAtDefault legalNow : BasisPoints) : BasisPoints :=
  match owedBefore with
  | some r => if legalAtDefault < r then r else legalNow
  | none => legalNow

/-- The other reading: the legal rate is a floor on every day. -/
def defaultRateWithFloor (owedBefore : Option BasisPoints) (legalAtDefault legalNow : BasisPoints) :
    BasisPoints :=
  max legalNow (defaultRate owedBefore legalAtDefault legalNow)

/-- FINDING: art. 1224 compares the two rates but does not foresee that the legal rate changes. In the
    reading of `defaultRate`, a creditor whose rate was above the legal one at default gets less than a creditor who had
    agreed nothing, as soon as the legal rate passes the agreed one; the two readings differ exactly
    then. -/
theorem agreed_rate_overtaken (r l0 l1 : BasisPoints) (h : l0 < r) :
    (defaultRate (some r) l0 l1 < defaultRate none l0 l1 ↔ r < l1) ∧
    (defaultRateWithFloor (some r) l0 l1 ≠ defaultRate (some r) l0 l1 ↔ r < l1) := by
  simp only [defaultRateWithFloor, defaultRate, h, ite_true, true_and, Nat.max_def]
  dsimp only [BasisPoints] at *
  split <;> omega

/-- It happened on 1 January 2023: at 2 per cent agreed, in default in 2022, against 5 per cent. -/
theorem overtaken_in_2023 :
    ∃ l0 l1, legalRate decrees 2022 = some l0 ∧ legalRate decrees 2023 = some l1 ∧
      defaultRate (some 200) l0 l1 = 200 ∧ defaultRate none l0 l1 = 500 :=
  ⟨125, 500, by decide⟩

/-! ## Late payment in commercial transactions -/

/-- [DLGS:2002:231 art. 2] «interessi semplici di mora su base giornaliera ad un tasso che e' pari al tasso
    di riferimento maggiorato di otto punti percentuali». The reference rate is that of the main
    refinancing operations of the European Central Bank and is an input. -/
def latePaymentRate (reference : BasisPoints) : BasisPoints := reference + 800

/-- [DLGS:2002:231 art. 5] «per il primo semestre dell'anno cui si riferisce il ritardo, e' quello in vigore
    il 1° gennaio di quell'anno», «per il secondo semestre dell'anno cui si riferisce il ritardo, e' quello
    in vigore il 1° luglio di quell'anno» -/
def referenceDay (d : Date) : Date := if d.month ≤ 6 then ⟨d.year, 1, 1⟩ else ⟨d.year, 7, 1⟩

/-- Rate once a claim is brought. [RD:1942:262 art. 1284] «Se le parti non ne hanno determinato la misura,
    dal momento in cui e' proposta domanda giudiziale il saggio degli interessi legali e' pari a quello
    previsto dalla legislazione speciale relativa ai ritardi di pagamento nelle transazioni
    commerciali.» The same holds for a request for arbitration. Whether the paragraph covers obligations
    that do not come from a contract is not decided here. For proceedings begun from the thirtieth day after the law
    converting D.L. 132/2014 came into force. -/
def rateAfterClaim (agreed : Option BasisPoints) (reference : BasisPoints) : BasisPoints :=
  agreed.getD (latePaymentRate reference)

/-- FINDING: an agreement on the rate, even one above the legal rate, takes away the higher rate of the
    fourth paragraph. Once in court, the creditor who had agreed `r` is worse off than one who had agreed
    nothing whenever `r` is less than eight points above the reference rate. -/
theorem agreement_costs_the_creditor_in_court (r reference : BasisPoints) :
    rateAfterClaim (some r) reference < rateAfterClaim none reference ↔ r < reference + 800 := by
  simp [rateAfterClaim, latePaymentRate]

/-- The rate after a claim is above every legal rate fixed from 1999 on, even with a reference rate of zero. -/
theorem claim_always_raises_the_rate (reference y : Nat) (l : BasisPoints)
    (h : legalRate decrees y = some l) : l < rateAfterClaim none reference := by
  have hy : 1999 ≤ y ∧ y ≤ 2026 := by
    by_cases k : firstYear ≤ y ∧ y ≤ lastYear
    · exact k
    · simp [legalRate, k] at h
  obtain ⟨r, hr, _, hle⟩ := rate_range.1 (y - 1999) (by omega)
  rw [show 1999 + (y - 1999) = y by omega, h] at hr
  cases hr
  simp only [rateAfterClaim, latePaymentRate, Option.getD]
  dsimp only [BasisPoints] at *
  omega

/-- Facts from which the thirty days run; `invoice` is `none` if its day of receipt is not certain. -/
structure Supply where
  invoice : Option Int
  goods : Int
  /-- Acceptance or check of conformity, where the law or the contract provides for one. -/
  acceptance : Option Int
  deriving DecidableEq, Repr

/-- Day from which the term runs. [DLGS:2002:231 art. 4] «trenta giorni dalla data di ricevimento da parte
    del debitore della fattura», «quando non e' certa la data di ricevimento della fattura», «quando la
    data in cui il debitore riceve la fattura o la richiesta equivalente di pagamento e' anteriore a
    quella del ricevimento delle merci», «qualora il debitore riceva la fattura o la richiesta equivalente
    di pagamento in epoca non successiva a tale data». Reading adopted: letter b first, then d, c and a. -/
def Supply.termStart (s : Supply) : Int :=
  match s.invoice, s.acceptance with
  | none, _ => s.goods
  | some i, some c => if i ≤ c then c else if i < s.goods then s.goods else i
  | some i, none => if i < s.goods then s.goods else i

/-- The letters amount to one rule: the term runs from the latest of the three events, provided the
    invoice has a certain date and acceptance does not come before the goods. -/
theorem termStart_is_latest (i g c : Int) (h : g ≤ c) :
    Supply.termStart ⟨some i, g, some c⟩ = max i (max g c) ∧
    Supply.termStart ⟨some i, g, none⟩ = max i g := by
  simp only [Supply.termStart]
  constructor
  · split
    · omega
    · split <;> omega
  · split <;> omega

/-- FINDING: letters b and d do not say which goes first when the date of the invoice is uncertain and an
    acceptance is due. By letter b, which has no exception for it, the term runs from the goods, and the thirty
    days can be over before the debtor has accepted them. Letter d would need proof that the invoice came no later than
    the acceptance; if there is such proof although the exact day is unknown, both letters fit. -/
theorem uncertain_invoice_ignores_acceptance (g c : Int) (h : g + 30 < c) :
    Supply.termStart ⟨none, g, some c⟩ + 30 < c := h

/-- [DLGS:2002:231 art. 4] «Salvo quanto previsto dai commi 3, 4 e 5, il periodo di pagamento non puo' superare i
    seguenti termini»: these are the agreements that paragraphs 3 and 4 allow.
    [DLGS:2002:231 art. 4] «Nelle transazioni commerciali tra imprese le parti possono pattuire un termine
    per il pagamento superiore», «Termini superiori a sessanta giorni, purche' non siano gravemente iniqui
    per il creditore ai sensi dell'articolo 7, devono essere pattuiti espressamente.» For a public debtor
    «quando cio' sia oggettivamente giustificato» and «non possono essere superiori a sessanta giorni». -/
structure TermClause where
  days : Nat
  express : Bool
  publicDebtor : Bool
  /-- The debtor is one of the bodies of art. 4(5), whose statutory terms are doubled. -/
  doubled : Bool
  objectivelyJustified : Bool
  creditorIsSme : Bool
  allPartiesSme : Bool
  /-- Assessment of gross unfairness under art. 7. -/
  grosslyUnfair : Finding

/-- [DLGS:2002:231 art. 7] «Nelle transazioni commerciali in cui il creditore sia una PMI, […] si presume
    che sia gravemente iniqua la clausola che prevede termini di pagamento superiori a sessanta giorni. Il
    presente comma non si applica quando tutte le parti del contratto sono PMI» -/
def TermClause.presumedUnfair (c : TermClause) : Bool :=
  c.creditorIsSme && !c.allPartiesSme && decide (60 < c.days)

/-- Statutory term in days. [DLGS:2002:231 art. 4] «I termini di cui al comma 2 sono raddoppiati: a) per le
    imprese pubbliche che sono tenute al rispetto dei requisiti di trasparenza di cui al decreto legislativo
    11 novembre 2003, n. 333; b) per gli enti pubblici che forniscono assistenza sanitaria e che siano stati
    debitamente riconosciuti a tale fine.» -/
def TermClause.statutoryDays (c : TermClause) : Nat := if c.doubled then 60 else 30

/-- The clause stands; `none` while unfairness has to be assessed. Silence of the evidence decides only
    where the law presumes. Terms up to the statutory one need no agreement of this kind.
    This is the answer of the general decree alone; `TermClause.valid` asks first whether a special law governs. -/
def TermClause.validByDecree (c : TermClause) : Option Bool :=
  if c.days ≤ c.statutoryDays then some true
  else if c.publicDebtor then
    if c.express && c.objectivelyJustified && decide (c.days ≤ 60) then c.grosslyUnfair.decide false true
    else some false
  else if 60 < c.days && !c.express then some false
  else match c.grosslyUnfair with
    | .established => some false
    | .denied => some true
    | .unassessed => if c.presumedUnfair then some false else none

/-- The clause stands; `none` also where a special law has rules of its own on the time of payment, which `specialLaw` states.
    Those modelled: carriage of goods by road ([DL:2008:112 art. 83-bis] «non puo', comunque, essere superiore a sessanta
    giorni, decorrenti dalla data di emissione della fattura»), in `RoadHaulage.paymentTermStands`; work of a self-employed
    person protected by the act of 2017 ([L:2017:81 art. 3] «termini di pagamento superiori a sessanta giorni dalla data
    del ricevimento da parte del committente della fattura o della richiesta di pagamento»), in
    `IndependentWork.Clause.struck`; supply of agricultural products and subcontracting, in `Business/SupplyChains.lean`. -/
def TermClause.valid (specialLaw : Bool) (c : TermClause) : Option Bool :=
  if specialLaw then none else c.validByDecree

/-- A public debtor can never have more than sixty days, whatever is agreed or assessed. -/
theorem public_debtor_sixty_days (c : TermClause) (hp : c.publicDebtor = true) (h : c.validByDecree = some true) :
    c.days ≤ 60 := by
  have hs : c.statutoryDays ≤ 60 := by unfold TermClause.statutoryDays; split <;> decide
  unfold TermClause.validByDecree at h
  split at h
  · omega
  · split at h
    · next h2 => simp at h2; exact h2.2
    · simp at h

/-- A health authority has its sixty days without a reason, and not one day more even with one; another public
    body needs a reason from the thirty-first day. -/
theorem health_authority_sixty_days (e j s a : Bool) (f : Finding) :
    (TermClause.mk 60 e true true j s a f).validByDecree = some true ∧
    (TermClause.mk 61 e true true j s a f).validByDecree = some false ∧
    (TermClause.mk 31 e true false false s a f).validByDecree = some false := by
  cases e <;> cases j <;> cases s <;> cases a <;> cases f <;> decide

/-- The presumption does its work: a small creditor facing a larger debtor need prove nothing. -/
theorem presumption_voids (c : TermClause) (hp : c.publicDebtor = false) (hu : c.presumedUnfair = true)
    (h : c.grosslyUnfair = .unassessed) : c.validByDecree = some false := by
  have h60 : 60 < c.days := by
    simp [TermClause.presumedUnfair] at hu; exact hu.2
  have h30 : ¬ c.days ≤ c.statutoryDays := by unfold TermClause.statutoryDays; split <;> omega
  unfold TermClause.validByDecree
  simp only [h30, hp, h, hu, ite_false, ite_true, Bool.false_eq_true]
  split <;> rfl

/-- [DLGS:2002:231 art. 6] «Al creditore spetta, senza che sia necessaria la costituzione in mora, un
    importo forfettario di 40 euro a titolo di risarcimento del danno. E' fatta salva la prova del maggior
    danno»
    Reading adopted: `provenTotal` is the whole damage proven, costs of recovery included, and the 40 euros are the least
    that is due; the other reading adds them to the costs that paragraph 1 lets the creditor recover. -/
def recoveryCosts (provenTotal : NatCents) : NatCents := max (euros 40) provenTotal

/-! ## Which payments the decree on late payment covers -/

structure Payment where
  /-- Price for goods or services, exclusively or mainly. -/
  priceForGoodsOrServices : Bool
  /-- The parties are undertakings (professionals included), or an undertaking and a public administration. -/
  commercialParties : Bool
  /-- The debt is caught in insolvency proceedings opened against the debtor, restructuring included. -/
  debtorInsolvencyProceedings : Bool
  damages : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2002:231 art. 1] «si applicano ad ogni pagamento effettuato a titolo di corrispettivo in una transazione
    commerciale», not to «debiti oggetto di procedure concorsuali aperte a carico del debitore» nor to «pagamenti
    effettuati a titolo di risarcimento del danno»
    [DLGS:2002:231 art. 2] «i contratti, comunque denominati, tra imprese ovvero tra imprese e pubbliche
    amministrazioni, che comportano, in via esclusiva o prevalente, la consegna di merci o la prestazione di servizi
    contro il pagamento di un prezzo», and an undertaking is «ogni soggetto esercente un'attivita' economica
    organizzata o una libera professione». A contract with a consumer is outside. -/
def Payment.covered (p : Payment) : Bool :=
  p.priceForGoodsOrServices && p.commercialParties && !p.debtorInsolvencyProceedings && !p.damages

/-- Whether interest in default runs without any notice of default.
    [DLGS:2002:231 art. 3] «Il creditore ha diritto alla corresponsione degli interessi moratori sull'importo dovuto, ai
    sensi degli articoli 4 e 5, salvo che il debitore dimostri che il ritardo nel pagamento del prezzo e' stato
    determinato dall'impossibilita' della prestazione derivante da causa a lui non imputabile.»
    [DLGS:2002:231 art. 4] «Gli interessi moratori decorrono, senza che sia necessaria la costituzione in mora, dal
    giorno successivo alla scadenza del termine per il pagamento.» -/
def lateInterestRuns (p : Payment) (termEnd day : Int) (debtorProvedImpossibility : Bool) : Bool :=
  p.covered && decide (termEnd < day) && !debtorProvedImpossibility

/-! ## Clauses on default interest and recovery costs -/

/-- What a clause of a commercial transaction says about interest in default. -/
inductive InterestClause where
  | excluded
  | rate (r : BasisPoints)
  deriving DecidableEq, Repr

/-- Whether the clause stands; `none` while its unfairness has to be assessed. `reference` is the reference rate.
    [DLGS:2002:231 art. 7] «Si considera gravemente iniqua la clausola che esclude l'applicazione di interessi di mora.
    Non e' ammessa prova contraria.»
    [DLGS:2002:231 art. 7] «Le clausole relative al termine di pagamento, al saggio degli interessi moratori o al
    risarcimento per i costi di recupero, a qualunque titolo previste o introdotte nel contratto, sono nulle quando
    risultano gravemente inique in danno del creditore.»
    [DLGS:2002:231 art. 5] «Gli interessi moratori sono determinati nella misura degli interessi legali di mora. Nelle
    transazioni commerciali tra imprese e' consentito alle parti di concordare un tasso di interesse diverso, nei
    limiti previsti dall'articolo 7.»
    Readings adopted: a rate of zero excludes interest (the other reading, that it only fixes a rate, would leave it to
    the assessment); and since a different rate is allowed only between undertakings, one agreed with a public
    administration does not stand. -/
def InterestClause.stands (betweenUndertakings : Bool) (reference : BasisPoints) (grosslyUnfair : Finding) :
    InterestClause → Option Bool
  | .excluded => some false
  | .rate r =>
      if r = 0 then some false
      else if r = latePaymentRate reference then some true
      else if betweenUndertakings then grosslyUnfair.decide false true
      else some false

/-- The rate that applies in the end; `none` while the clause has to be assessed. A void clause is replaced:
    [DLGS:2002:231 art. 7] «Si applicano gli articoli 1339 e 1419, secondo comma, del codice civile.» -/
def InterestClause.rateDue (c : InterestClause) (betweenUndertakings : Bool) (reference : BasisPoints)
    (grosslyUnfair : Finding) : Option BasisPoints :=
  (c.stands betweenUndertakings reference grosslyUnfair).map fun ok =>
    match ok, c with
    | true, .rate r => r
    | _, _ => latePaymentRate reference

/-- A clause without interest never stands, whatever a court finds about its fairness, and costs the creditor nothing:
    the statutory rate comes in its place. -/
theorem exclusion_is_replaced (b : Bool) (reference : BasisPoints) (f : Finding) :
    InterestClause.excluded.stands b reference f = some false ∧
    InterestClause.excluded.rateDue b reference f = some (reference + 800) := ⟨rfl, rfl⟩

/-- Only fairness between undertakings is open: with a public administration the answer never waits for a court. -/
theorem public_rate_always_decided (c : InterestClause) (reference : BasisPoints) (f : Finding) :
    (c.stands false reference f).isSome = true := by
  cases c with
  | excluded => rfl
  | rate r =>
    simp only [InterestClause.stands]
    split
    · rfl
    · split <;> rfl

/-- What a clause says about the compensation for recovery costs. -/
inductive RecoveryClause where
  | excluded
  /-- Limited to at most this amount. -/
  | limited (amount : NatCents)
  deriving DecidableEq, Repr

/-- [DLGS:2002:231 art. 7] «Si presume che sia gravemente iniqua la clausola che esclude il risarcimento per i costi di
    recupero di cui all'articolo 6.» Here, unlike for interest, the text does not bar proof to the contrary, so a
    proved fairness saves the clause. For a clause that only limits the compensation there is no presumption. -/
def RecoveryClause.stands (grosslyUnfair : Finding) : RecoveryClause → Option Bool
  | .excluded => some (grosslyUnfair = .denied)
  | .limited _ => grosslyUnfair.decide false true

/-- What is due for recovery costs under the clause; `none` while it has to be assessed. -/
def RecoveryClause.due (c : RecoveryClause) (grosslyUnfair : Finding) (provenTotal : NatCents) : Option NatCents :=
  (c.stands grosslyUnfair).map fun ok =>
    match ok, c with
    | true, .excluded => 0
    | true, .limited a => min a (recoveryCosts provenTotal)
    | false, _ => recoveryCosts provenTotal

/-- The two exclusions are not treated alike: proof that the clause is fair saves the one on costs, never the one on
    interest. Without any proof both fall. -/
theorem exclusions_compared (b : Bool) (reference : BasisPoints) :
    RecoveryClause.excluded.stands .denied = some true ∧
    InterestClause.excluded.stands b reference .denied = some false ∧
    RecoveryClause.excluded.stands .unassessed = some false ∧
    InterestClause.excluded.stands b reference .unassessed = some false := by
  refine ⟨by decide, rfl, by decide, rfl⟩

/-- A clause that fixes beforehand, or changes, the day on which the invoice counts as received.
    [DLGS:2002:231 art. 7] «Nelle transazioni commerciali in cui il debitore e' una pubblica amministrazione e' nulla la
    clausola avente ad oggetto la predeterminazione o la modifica della data di ricevimento della fattura.» For another
    debtor only the general test is left. -/
def invoiceDateClauseStands (publicDebtor : Bool) (grosslyUnfair : Finding) : Option Bool :=
  if publicDebtor then some false else grosslyUnfair.decide false true

/-- Whether the time for checking conformity may be `days` long; `none` while its unfairness has to be assessed.
    [DLGS:2002:231 art. 4] «essa non puo' avere una durata superiore a trenta giorni dalla data della consegna della
    merce o della prestazione del servizio, salvo che sia diversamente ed espressamente concordato dalle parti e
    previsto nella documentazione di gara e purche' cio' non sia gravemente iniquo per il creditore ai sensi
    dell'articolo 7. L'accordo deve essere provato per iscritto.»
    `agreed`: agreed expressly, provided for in the tender documents, and proved in writing. The text asks for the
    tender documents of every contract, and does not say what holds where there is no tender. -/
def verificationTimeStands (days : Nat) (agreed : Bool) (grosslyUnfair : Finding) : Option Bool :=
  if days ≤ 30 then some true else if agreed then grosslyUnfair.decide false true else some false

/-- A clause on a longer term, judged with its proof.
    [DLGS:2002:231 art. 4] «La clausola relativa al termine deve essere provata per iscritto.» -/
def TermClause.validWithProof (c : TermClause) (provedInWriting : Bool) : Option Bool :=
  if c.days ≤ c.statutoryDays then some true else if provedInWriting then c.validByDecree else some false

/-- Writing only adds a condition: what stands with proof stood without asking for it. -/
theorem proof_only_restricts (c : TermClause) (w : Bool) (h : c.validWithProof w = some true) :
    c.validByDecree = some true := by
  unfold TermClause.validWithProof at h
  split at h
  · next k => simp [TermClause.validByDecree, k]
  · split at h
    · exact h
    · simp at h

/-- Late instalments. [DLGS:2002:231 art. 4] «qualora una delle rate non sia pagata alla data concordata, gli interessi
    e il risarcimento previsti dal presente decreto sono calcolati esclusivamente sulla base degli importi scaduti»:
    the sum on which interest runs, from the instalments with the day on which each falls due. -/
def overdueInstalments (instalments : List (Int × NatCents)) (day : Int) : NatCents :=
  ((instalments.filter fun i => decide (i.1 < day)).map (·.2)).sum

end ItalianLaw.Civil.Interest
