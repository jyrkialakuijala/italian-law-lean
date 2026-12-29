import ItalianLaw.Core.Terms
import ItalianLaw.Core.OpenTexture

/-!
# Making and unmaking of laws

Promulgation, publication and entry into force; decree-laws and their conversion; the end of a norm
declared unconstitutional. Costituzione, artt. 73, 77, 81, 94, 136; *disposizioni sulla legge in
generale*, artt. 10, 11, 15.
-/

namespace ItalianLaw.Constitution.LawMaking

open ItalianLaw.Core

/-! ## Entry into force -/

/-- [COST:0:0 art. 73] «Le leggi sono pubblicate subito dopo la promulgazione ed entrano in vigore il
    quindicesimo giorno successivo alla loro pubblicazione, salvo che le leggi stesse stabiliscano un
    termine diverso.» `own` is the date the law itself sets. -/
def entryIntoForce (published : Date) (own : Option Date) : Date :=
  own.getD (published.addDays 15)

/-- The *vacatio legis* is no time limit for an act of anybody, so a holiday does not move it:
    published on 10 December 2026, a law is in force on Christmas Day. -/
theorem vacatio_ignores_holidays :
    entryIntoForce ⟨2026, 12, 10⟩ none = ⟨2026, 12, 25⟩ ∧
    (⟨2026, 12, 25⟩ : Date).isHolidayIT = true := by decide

/-- [RD:1942:262 art. 11] The law «non dispone che per l'avvenire: essa non ha effetto retroattivo.»
    This provision has the rank of an ordinary law, so a later law can depart from it, except in
    criminal matters, where [COST:0:0 art. 25] «Nessuno puo' essere punito se non in forza di una legge
    che sia entrata in vigore prima del fatto commesso.» -/
def mayApply (criminal expresslyRetroactive : Bool) (inForceFrom fact : Date) : Bool :=
  decide (inForceFrom ≤ fact) || (expresslyRetroactive && !criminal)

theorem no_retroactive_punishment (r : Bool) (f d : Date) (h : ¬ f ≤ d) :
    mayApply true r f d = false := by
  simp [mayApply, h]

/-! ## Decree-laws -/

/-- What became of a decree-law. -/
structure DecreeLaw where
  published : Date
  /-- Day on which the law of conversion was published, if there was one. -/
  converted : Option Date
  deriving DecidableEq, Repr

/-- [COST:0:0 art. 77] «entro sessanta giorni dalla loro pubblicazione». The day of publication does
    not count. Reading adopted: the limit is not extended when it ends on a holiday, and it is met by the
    publication of the law of conversion; the article only says «convertiti in legge». -/
def DecreeLaw.lastDay (d : DecreeLaw) : Date := d.published.addDays 60

def DecreeLaw.convertedInTime (d : DecreeLaw) : Bool :=
  match d.converted with
  | none => false
  | some c => decide (c ≤ d.lastDay)

/-- Legal effect of a decree-law on a day `on`, seen from a day `today`.
    [COST:0:0 art. 77] «I decreti perdono efficacia sin dall'inizio, se non sono convertiti in legge
    entro sessanta giorni dalla loro pubblicazione.» The loss reaches back, so the answer about one and
    the same day changes with the day on which the question is asked. Entry into force is taken to be
    the day of publication, as decree-laws usually say; the article does not lay it down. A law may still settle
    what was done under a lapsed decree: «Le Camere possono tuttavia regolare con legge i rapporti giuridici sorti sulla base dei decreti non convertiti.» Such a law is not modelled. -/
def DecreeLaw.effective (d : DecreeLaw) (on today : Date) : Bool :=
  decide (d.published ≤ on) && decide (on ≤ today) &&
    (decide (today ≤ d.lastDay) || d.convertedInTime)

/-- Lapse is retroactive: once the sixty days are over without conversion, the decree has had no effect
    on any day. -/
theorem lapse_is_retroactive (d : DecreeLaw) (on today : Date) (h : d.convertedInTime = false)
    (late : ¬ today ≤ d.lastDay) : d.effective on today = false := by
  simp [DecreeLaw.effective, h, late]

/-- A decree converted in time is effective from its publication without a gap. -/
theorem conversion_leaves_no_gap (d : DecreeLaw) (on today : Date) (h : d.convertedInTime = true)
    (a : d.published ≤ on) (b : on ≤ today) : d.effective on today = true := by
  simp [DecreeLaw.effective, h, a, b]

/-- The same day, two answers: with effect while the sixty days run, without afterwards. -/
theorem one_day_two_answers :
    let d : DecreeLaw := ⟨⟨2026, 1, 10⟩, none⟩
    d.effective ⟨2026, 2, 1⟩ ⟨2026, 3, 11⟩ = true ∧
    d.effective ⟨2026, 2, 1⟩ ⟨2026, 3, 12⟩ = false := by decide

/-! ## Judgment of unconstitutionality -/

/-- How a law ceases. -/
inductive End where
  /-- Repeal by a later law, from its entry into force. -/
  | repealed (from_ : Date)
  /-- Declared unconstitutional by a decision published on a day. -/
  | annulled (published : Date)
  deriving DecidableEq, Repr

/-- [COST:0:0 art. 136] «la norma cessa di avere efficacia dal giorno successivo alla pubblicazione della
    decisione.»
    [L:1953:87 art. 30] «Le norme dichiarate incostituzionali non possono avere applicazione dal giorno successivo alla pubblicazione della decisione.»
    So the norm may not be applied from that day on, not even to earlier facts. `exhausted` is for relationships
    that are closed (final judgment, limitation, forfeiture); that these stay as they are is no word of the
    two articles but settled case law, so it is an input. It must be `false` for a final criminal conviction:
    «Quando in applicazione della norma dichiarata incostituzionale e' stata pronunciata sentenza irrevocabile di condanna, ne cessano la esecuzione e tutti gli effetti penali.»
    A repealed norm goes on governing the facts of its time (milder criminal laws apart, not modelled). -/
def appliesTo (inForceFrom : Date) (e : Option End) (fact judged : Date) (exhausted : Bool) : Bool :=
  decide (inForceFrom ≤ fact) &&
    match e with
    | none => true
    | some (.repealed f) => decide (fact < f)
    | some (.annulled p) => decide (judged ≤ p) || exhausted

/-- The difference between repeal and annulment: for a fact that came before both, a pending case is
    still decided by the repealed norm and no longer by the annulled one. -/
theorem repeal_differs_from_annulment (start stop fact judged : Date) (a : start ≤ fact)
    (b : fact < stop) (c : ¬ judged ≤ stop) :
    appliesTo start (some (.repealed stop)) fact judged false = true ∧
    appliesTo start (some (.annulled stop)) fact judged false = false := by
  simp [appliesTo, a, b, c]

/-! ## Confidence and provisional budget -/

/-- [COST:0:0 art. 94] «La mozione di sfiducia deve essere firmata da almeno un decimo dei componenti
    della Camera e non puo' essere messa in discussione prima di tre giorni dalla sua presentazione.» -/
def noConfidenceMayBeDebated (members signatures : Nat) (tabled debate : Date) : Prop :=
  members ≤ 10 * signatures ∧ tabled.addDays 3 ≤ debate

/-- In the Chamber forty signatures suffice, thirty-nine do not. -/
theorem forty_signatures (t d : Date) (h : t.addDays 3 ≤ d) :
    noConfidenceMayBeDebated 400 40 t d ∧ ¬ noConfidenceMayBeDebated 400 39 t d :=
  ⟨⟨by decide, h⟩, fun k => absurd k.1 (by decide)⟩

/-- [COST:0:0 art. 81] «L'esercizio provvisorio del bilancio non puo' essere concesso se non per legge e
    per periodi non superiori complessivamente a quattro mesi.» -/
def provisionalBudgetAllowed (monthsGranted : List Nat) : Prop := monthsGranted.sum ≤ 4

/-- Splitting the period does not lengthen it. -/
theorem provisional_budget_split (a b : Nat) (rest : List Nat) :
    provisionalBudgetAllowed (a :: b :: rest) ↔ provisionalBudgetAllowed ((a + b) :: rest) := by
  simp [provisionalBudgetAllowed, Nat.add_assoc]

end ItalianLaw.Constitution.LawMaking
