import ItalianLaw.Core.Money
import ItalianLaw.Business.Months
import ItalianLaw.Public.Days

/-!
# Meetings of members, rights of minorities, auditors

Quorums and majorities of the meetings of an s.p.a. and of an s.r.l., time limits for challenging
resolutions, shares of capital that give rights to a minority, and the size limits for auditors and
short balance sheets. Civil Code, artt. 2357-ter, 2367–2369, 2377–2379-ter, 2393–2393-bis,
2396-ter–2396-quater, 2435-bis–2435-ter, 2477, 2479–2479-ter. Higher majorities in the statute of the
company, multiple votes and listed-company law are not modelled.
Cooperatives: the counts by capital here do not fit them. There a member has one vote whatever he holds, and the deed sets the
majorities; see `Business/Cooperatives.lean`.

LEFT OUT RD:1942:262 2366: a meeting with the whole capital present needs no convocation
LEFT OUT RD:1942:262 2368: higher majorities and special rules for appointments in the statute; statutory quorums
LEFT OUT RD:1942:262 2369: higher majorities and quorums in the statute or in special laws; statutes that keep several calls
LEFT OUT RD:1942:262 2377: grounds on which a resolution is not annulled; damages; rights of third parties
LEFT OUT RD:1942:262 2379-bis: cure of a void resolution
LEFT OUT RD:1942:262 2379-ter: missing convocation; no invalidity after execution on the capital market; damages
LEFT OUT RD:1942:262 2435-bis: contents of the abbreviated accounts and the notes
LEFT OUT RD:1942:262 2435-ter: exclusion of investment and financial holding companies; contents of the accounts
LEFT OUT RD:1942:262 2479-bis: other rules in the deed; the meeting with the whole capital present
-/

namespace ItalianLaw.Business.Meetings

open ItalianLaw.Core

/-! ## The s.p.a. -/

/-- Shares counted at a meeting, by nominal value. `barred` are shares represented whose vote cannot be
    exercised, or was not exercised because of a declared conflict of interests. Shares without a vote that are
    not represented are not counted apart, though art. 2368 leaves them out of the capital too. The rules below are meant
    for counts that are `Valid` and do not check it. -/
structure Count where
  capital : Nat
  represented : Nat
  barred : Nat
  inFavour : Nat
  deriving DecidableEq, Repr

structure Count.Valid (c : Count) : Prop where
  represented_le : c.represented ≤ c.capital
  cast_le : c.barred + c.inFavour ≤ c.represented

/-- [RD:1942:262 art. 2368] «Le medesime azioni e quelle per le quali il diritto di voto non e' stato
    esercitato a seguito della dichiarazione del soggetto al quale spetta il diritto di voto di
    astenersi per conflitto di interessi non sono computate ai fini del calcolo della maggioranza e
    della quota di capitale richiesta per l'approvazione della deliberazione.» -/
def Count.voting (c : Count) : Nat := c.represented - c.barred
def Count.capitalBase (c : Count) : Nat := c.capital - c.barred

/-- `later` is the third call and any after it; `single` the only call that is the rule for companies on
    the capital market (other companies have no such call: theirs is `first`). -/
inductive Call where
  | first | second | later | single
  deriving DecidableEq, Repr

/-- `fundamental` are the subjects of art. 2369, fifth paragraph. -/
inductive Matter where
  | ordinary | extraordinary | fundamental
  deriving DecidableEq, Repr

/-- `openCompany`: *società che fa ricorso al mercato del capitale di rischio*. -/
def quorum (openCompany : Bool) (m : Matter) (call : Call) (c : Count) : Prop :=
  match m, call with
  /- [RD:1942:262 art. 2368] «L'assemblea ordinaria e' regolarmente costituita quando e' rappresentata
     almeno la meta' del capitale sociale, escluse dal computo le azioni prive del diritto di voto
     nell'assemblea medesima.» Those shares are left out of `capital` for an ordinary meeting.
     [RD:1942:262 art. 2369] «In seconda convocazione l'assemblea ordinaria delibera […] qualunque sia
     la parte di capitale rappresentata» -/
  | .ordinary, .first => c.capital ≤ 2 * c.represented
  | .ordinary, .single => openCompany = true
  | .ordinary, _ => True
  /- [RD:1942:262 art. 2368] «Nelle societa' che fanno ricorso al mercato del capitale di rischio
     l'assemblea straordinaria e' regolarmente costituita quando e' rappresentata almeno la meta' del
     capitale sociale». For other companies the majority of the whole capital makes a quorum needless. -/
  | _, .first => openCompany = true → c.capital ≤ 2 * c.represented
  /- [RD:1942:262 art. 2369] «l'assemblea straordinaria e' regolarmente costituita con la partecipazione
     di oltre un terzo del capitale sociale» -/
  | _, .second => c.capital < 3 * c.represented
  /- [RD:1942:262 art. 2369] «Nelle societa' che fanno ricorso al mercato del capitale di rischio
     l'assemblea straordinaria e' costituita, nelle convocazioni successive alla seconda, quando e'
     rappresentato almeno un quinto del capitale sociale»; in the others «si applicano le disposizioni
     del terzo, quarto e quinto comma». -/
  | _, .later => if openCompany then c.capital ≤ 5 * c.represented else c.capital < 3 * c.represented
  /- [RD:1942:262 art. 2369] «si tengono in unica convocazione alla quale si applicano […] per l'assemblea
     straordinaria, le maggioranze previste dal settimo comma del presente articolo» -/
  | _, .single => openCompany = true ∧ c.capital ≤ 5 * c.represented

/-- [RD:1942:262 art. 2368] «Essa delibera a maggioranza assoluta» and «L'assemblea straordinaria
    delibera con il voto favorevole di […] piu' della meta' del capitale sociale»; in companies on the
    capital market «delibera con il voto favorevole di almeno i due terzi del capitale rappresentato in
    assemblea».
    [RD:1942:262 art. 2369] «delibera con il voto favorevole di almeno i due terzi del capitale
    rappresentato in assemblea» and «e' necessario, anche in seconda convocazione, il voto favorevole di
    piu' di un terzo del capitale sociale per le deliberazioni concernenti il cambiamento dell'oggetto
    sociale, la trasformazione della societa', lo scioglimento anticipato»

    Reading adopted: the absolute majority is that of the shares represented, so abstentions count
    against; art. 2368 leaves out only the abstentions declared for a conflict of interests. -/
def majority (openCompany : Bool) (m : Matter) (call : Call) (c : Count) : Prop :=
  match m, call with
  | .ordinary, _ => c.voting < 2 * c.inFavour
  | _, .first =>
      if openCompany then 2 * c.voting ≤ 3 * c.inFavour else c.capitalBase < 2 * c.inFavour
  | .extraordinary, _ => 2 * c.voting ≤ 3 * c.inFavour
  | .fundamental, _ =>
      2 * c.voting ≤ 3 * c.inFavour ∧ (openCompany = false → c.capitalBase < 3 * c.inFavour)

def adopted (openCompany : Bool) (m : Matter) (call : Call) (c : Count) : Prop :=
  quorum openCompany m call c ∧ majority openCompany m call c

instance (o : Bool) (m : Matter) (k : Call) (c : Count) : Decidable (quorum o m k c) := by
  cases m <;> cases k <;> unfold quorum <;> infer_instance
instance (o : Bool) (m : Matter) (k : Call) (c : Count) : Decidable (majority o m k c) := by
  cases m <;> cases k <;> unfold majority <;> infer_instance
instance (o : Bool) (m : Matter) (k : Call) (c : Count) : Decidable (adopted o m k c) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Call.rank : Call → Nat
  | .first => 0
  | .second => 1
  | .later | .single => 2

/-- The quorum never rises from one call to the next: who could meet on some call can meet with the same
    shares on every later one, in every kind of company. (In a closed company the first call has no
    quorum of its own, so the resolution must have the votes for it.) -/
theorem later_quorum_never_higher (o : Bool) (m : Matter) (k k' : Call) (c : Count) (hv : c.Valid)
    (h0 : 0 < c.capital) (hs : k = .single ∨ k' = .single → o = true) (h : k.rank ≤ k'.rank)
    (a : adopted o m k c) : quorum o m k' c := by
  have h1 := hv.represented_le; have h2 := hv.cast_le
  obtain ⟨q, w⟩ := a
  cases m <;> cases k <;> cases k' <;> cases o <;>
    simp [quorum, majority, Call.rank, Count.voting, Count.capitalBase] at * <;> omega

/-- Ordinary meetings everywhere, and extraordinary meetings of companies on the capital market: what is
    adopted on some call would be adopted with the same votes on every later one. -/
theorem later_call_never_harder (o : Bool) (m : Matter) (k k' : Call) (c : Count) (hv : c.Valid)
    (h0 : 0 < c.capital) (hs : k = .single ∨ k' = .single → o = true) (h : k.rank ≤ k'.rank)
    (hm : m = .ordinary ∨ o = true) (a : adopted o m k c) : adopted o m k' c := by
  refine ⟨later_quorum_never_higher o m k k' c hv h0 hs h a, ?_⟩
  obtain ⟨_, w⟩ := a
  cases m <;> cases k <;> cases k' <;> cases o <;> simp_all [majority]

/-- FINDING: in an s.p.a. outside the capital market the second call of the extraordinary meeting may be
    harder than the first. More than half of the whole capital suffices on the first call, two thirds of
    the capital represented on the second. With everybody present 60 % amend the statute on the first
    call and fail on the second. -/
theorem second_call_can_be_harder :
    let c : Count := ⟨100, 100, 0, 60⟩
    adopted false .extraordinary .first c ∧ ¬ adopted false .extraordinary .second c := by decide

/-- The exact limit: up to three quarters of the capital voting, the second call is never harder; -/
theorem second_call_easier_up_to_three_quarters (m : Matter) (c : Count) (hv : c.Valid)
    (hq : 4 * c.voting ≤ 3 * c.capitalBase) (a : adopted false m .first c) :
    adopted false m .second c := by
  have h1 := hv.represented_le; have h2 := hv.cast_le
  obtain ⟨q, w⟩ := a
  cases m <;> simp [adopted, quorum, majority, Count.voting, Count.capitalBase] at * <;> omega

/-- above it (by a few units of rounding) there is always a result that passes on the first call and fails on the second. -/
theorem second_call_harder_above_three_quarters (capital represented : Nat)
    (hr : represented ≤ capital) (h : 3 * capital + 6 < 4 * represented) :
    ∃ votes, let c : Count := ⟨capital, represented, 0, votes⟩
      c.Valid ∧ adopted false .extraordinary .first c ∧ ¬ adopted false .extraordinary .second c := by
  refine ⟨capital / 2 + 1, ⟨hr, ?_⟩, ?_, ?_⟩
  all_goals simp [adopted, quorum, majority, Count.voting, Count.capitalBase]
  all_goals omega

/-- How small a minority may amend the statute: more than two ninths of the capital on the second call,
    two fifteenths in a company on the capital market from the third call on or in a single call. -/
theorem smallest_deciding_share (c : Count) (hb : c.barred = 0) :
    (adopted false .extraordinary .second c → 2 * c.capital < 9 * c.inFavour) ∧
    (adopted true .extraordinary .single c → 2 * c.capital ≤ 15 * c.inFavour) := by
  simp [adopted, quorum, majority, Count.voting, hb]; omega

theorem smallest_deciding_share_attained :
    adopted false .extraordinary .second ⟨900, 301, 0, 201⟩ ∧
    adopted true .extraordinary .single ⟨1500, 300, 0, 200⟩ := by decide

/-- The matters of the fifth paragraph need a real third of the capital, which is more than two ninths. -/
theorem fundamental_needs_third (k : Call) (c : Count) (hb : c.barred = 0)
    (a : adopted false .fundamental k c) : c.capital < 3 * c.inFavour := by
  obtain ⟨_, w⟩ := a
  cases k <;> simp [majority, Count.capitalBase, hb] at w <;> omega

/-! ## Own shares at the meeting -/

/-- FINDING: [RD:1942:262 art. 2357-ter] «Il diritto di voto e' sospeso, ma le azioni proprie sono tuttavia
    computate ai fini del calcolo delle maggioranze e delle quote richieste per la costituzione e per le
    deliberazioni dell'assemblea.» A closed s.p.a. may buy its own shares without a cap (see
    `Companies.closed_company_may_buy_almost_all`). When it holds half of them, no extraordinary
    resolution can pass on the first call; when it holds two thirds, none can pass on any call, not even
    the one that would cancel the own shares. Reading adopted: own shares count in the capital of which
    the quorum and the majority are a fraction, and are not themselves represented. -/
theorem own_shares_deadlock (m : Matter) (hm : m ≠ .ordinary) (k : Call) (hk : k ≠ .single) (c : Count)
    (own : Nat) (hb : c.barred = 0) (hv : c.Valid) (hown : own + c.represented ≤ c.capital) :
    (c.capital ≤ 2 * own → ¬ adopted false m .first c) ∧
    (2 * c.capital ≤ 3 * own → ¬ adopted false m k c) := by
  have h2 := hv.cast_le
  cases m <;> cases k <;> simp [adopted, quorum, majority, Count.capitalBase, hb] at * <;> omega

/-! ## The s.r.l. -/

/-- The default rule for a meeting of an s.r.l. [RD:1942:262 art. 2479-bis] «l'assemblea […] e'
    regolarmente costituita con la presenza di tanti soci che rappresentano almeno la meta' del capitale
    sociale e delibera a maggioranza assoluta e, nei casi previsti dai numeri 4) e 5) del secondo comma
    dell'articolo 2479, con il voto favorevole dei soci che rappresentano almeno la meta' del capitale
    sociale». `special` marks those cases: changes to the deed and substantial changes of the object or
    of the members' rights.
    The words do not say whether in those cases half of the capital is needed instead of the absolute majority
    or besides it (`both`). They say nothing of votes that are `barred` either, so these count as not in favour. -/
def srlAdopted (both special : Bool) (c : Count) : Prop :=
  c.capital ≤ 2 * c.represented ∧ (special = true → c.capital ≤ 2 * c.inFavour) ∧
    (special = false ∨ both = true → c.represented < 2 * c.inFavour)

instance (b s : Bool) (c : Count) : Decidable (srlAdopted b s c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- FINDING: [RD:1942:262 art. 2479-bis] «almeno la meta'» is not a majority, and the article does not say whether
    it takes the place of the absolute majority or is added to it. If it takes its place, in an s.r.l. of two equal
    members either one alone amends the deed against the other, while an ordinary matter needs both of them; if it
    is added, neither can. -/
theorem half_amends_the_deed (half : Nat) (h : 0 < half) :
    let c : Count := ⟨2 * half, 2 * half, 0, half⟩
    srlAdopted false true c ∧ ¬ srlAdopted true true c ∧ ∀ b, ¬ srlAdopted b false c := by
  simp [srlAdopted]; omega

/-- Two incompatible amendments can both be adopted, by one half each, only if the two halves are exactly
    equal. -/
theorem opposite_amendments (b : Bool) (c d : Count) (hc : d.capital = c.capital)
    (hx : c.inFavour + d.inFavour ≤ c.capital) (a : srlAdopted b true c) (e : srlAdopted b true d) :
    2 * c.inFavour = c.capital ∧ 2 * d.inFavour = c.capital := by
  simp [srlAdopted] at a e; omega

/-- With a real majority of the capital both rules are met, on either reading. -/
theorem special_stricter (b : Bool) (c : Count) (h : c.capital < 2 * c.inFavour) (hv : c.Valid) :
    srlAdopted b true c ∧ srlAdopted b false c := by
  have h1 := hv.represented_le; have h2 := hv.cast_le
  simp [srlAdopted]; omega

/-! ## Challenging a resolution -/

/-- Defects of a resolution of an s.p.a. -/
inductive Defect where
  /-- Any breach of the law or the statute. -/
  | voidable
  /-- No convocation, no minutes, impossible or unlawful object. -/
  | void
  /-- A change of the object of the company to unlawful or impossible activities. -/
  | unlawfulObject
  deriving DecidableEq, Repr

/-- Last day for the action; `none` if there is none. `from'` is the day of the resolution, or that of
    its registration or deposit when it is subject to one; for a void resolution not subject to either,
    that of its transcription.
    [RD:1942:262 art. 2377] «nel termine di novanta giorni dalla data della deliberazione, ovvero, se
    questa e' soggetta ad iscrizione nel registro delle imprese, entro novanta giorni dall'iscrizione»
    [RD:1942:262 art. 2379] «da chiunque vi abbia interesse entro tre anni dalla sua iscrizione o deposito
    nel registro delle imprese» and «Possono essere impugnate senza limiti di tempo le deliberazioni che
    modificano l'oggetto sociale prevedendo attivita' illecite o impossibili.»
    [RD:1942:262 art. 2379-ter] «l'impugnativa dell'aumento di capitale, della riduzione del capitale ai
    sensi dell'articolo 2445 o della emissione di obbligazioni non puo' essere proposta dopo che siano
    trascorsi centottanta giorni dall'iscrizione della deliberazione nel registro delle imprese»: this is
    `capitalOperation`. Not modelled, so not to be asked here: such an operation without convocation, whose limit
    runs from the approval of the accounts, and companies on the capital market after the execution. -/
def challengeEnds (d : Defect) (capitalOperation : Bool) (from' : Date) : Option Date :=
  match d, capitalOperation with
  | .voidable, _ => some (from'.addDays 90)
  | .void, false => some (from'.addYears 3)
  | .void, true => some (from'.addDays 180)
  | .unlawfulObject, _ => none

/-- An action is still open on a day. -/
def challengeOpen (d : Defect) (capitalOperation : Bool) (from' today : Date) : Prop :=
  match challengeEnds d capitalOperation from' with
  | none => True
  | some e => today ≤ e

/-- From the same starting day, the worse the defect, the longer the action stays open. -/
theorem worse_defect_longer (op : Bool) (f today : Date) (hf : Real f) (hm : Public.Modern f)
    (h : challengeOpen .voidable op f today) :
    challengeOpen .void op f today ∧ challengeOpen .unlawfulObject op f today := by
  have hm' := hm
  unfold Public.Modern at hm'
  refine ⟨?_, trivial⟩
  cases op
  · refine Date.le_trans h ?_
    show (f.addDays 90).toEpochDays ≤ (f.addMonths 36).toEpochDays
    have := addMonths_ge f hf 36
    rw [Public.toEpochDays_addDays f 90 (by omega)]
    omega
  · exact Date.le_trans h (Public.addDays_le_addDays f 90 180 hm (by decide) (by decide))

/-! ## Rights of a minority -/

inductive Right where
  | callMeeting        -- art. 2367
  | challenge          -- art. 2377
  | suePerCompany      -- art. 2393-bis
  | blockWaiver        -- art. 2393, last paragraph
  | complainToAuditors -- art. 2396-ter, once 2408
  | complainToCourt    -- art. 2396-quater, once 2409
  deriving DecidableEq, Repr

/-- Smallest share of the capital, as one part in `n`.
    [RD:1942:262 art. 2367] «almeno il ventesimo del capitale sociale nelle societa' che fanno ricorso al
    mercato del capitale di rischio e il decimo del capitale sociale nelle altre»
    [RD:1942:262 art. 2377] «l'uno per mille del capitale sociale nelle societa' che fanno ricorso al
    mercato del capitale di rischio e il cinque per cento nelle altre»
    [RD:1942:262 art. 2393-bis] «almeno un quinto del capitale sociale» and «un quarantesimo del capitale
    sociale»
    [RD:1942:262 art. 2393] «almeno il quinto del capitale sociale o, nelle societa' che fanno ricorso al
    mercato del capitale di rischio, almeno un ventesimo del capitale sociale, ovvero la misura prevista
    nello statuto»
    [RD:1942:262 art. 2396-ter] «un ventesimo del capitale sociale o un cinquantesimo nelle societa' che
    fanno ricorso al mercato del capitale di rischio»
    [RD:1942:262 art. 2396-quater] «il decimo del capitale sociale o, nelle societa' che fanno ricorso al
    mercato del capitale di rischio, il ventesimo del capitale sociale»
    The other shares which the statute may set are not modelled. -/
def Right.part (r : Right) (openCompany : Bool) : Nat :=
  match r, openCompany with
  | .callMeeting, true => 20
  | .callMeeting, false => 10
  | .challenge, true => 1000
  | .challenge, false => 20
  | .suePerCompany, true => 40
  | .suePerCompany, false => 5
  | .blockWaiver, true => 20
  | .blockWaiver, false => 5
  | .complainToAuditors, true => 50
  | .complainToAuditors, false => 20
  | .complainToCourt, true => 20
  | .complainToCourt, false => 10

def Right.held (r : Right) (openCompany : Bool) (shares capital : Nat) : Prop :=
  capital ≤ r.part openCompany * shares

instance (r : Right) (o : Bool) (s k : Nat) : Decidable (r.held o s k) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- Going to the capital market never takes a right away from a minority, nor do more shares. -/
theorem open_market_never_worse (r : Right) (o : Bool) (s s' k : Nat) (hs : s ≤ s') (h : r.held o s k) :
    r.held true s' k := by
  have e : r.part o ≤ r.part true := by cases r <;> cases o <;> decide
  exact Nat.le_trans h (Nat.mul_le_mul e hs)

/-- Whoever may sue the directors for a closed company holds every other right as well. -/
theorem suing_is_the_highest_step (r : Right) (s k : Nat) (h : Right.suePerCompany.held false s k) :
    r.held false s k := by
  have e : Right.suePerCompany.part false ≤ r.part false := by cases r <;> decide
  exact Nat.le_trans h (Nat.mul_le_mul_right s e)

/-- FINDING: on the capital market one fortieth of the capital may sue the directors for the company, but
    a twentieth is needed to stop the company from waiving or settling the claim. Between 2.5 % and 5 %
    the minority may bring an action that the majority can take from it (art. 2393-bis applies the last
    paragraph of art. 2393 to that action), unless the statute sets its own share for the action, which then
    holds for the veto too. In closed companies the two shares are the same. -/
theorem suit_without_veto :
    (Right.suePerCompany.held true 30 1000 ∧ ¬ Right.blockWaiver.held true 30 1000) ∧
    ∀ s k, Right.suePerCompany.held false s k ↔ Right.blockWaiver.held false s k :=
  ⟨by decide, fun _ _ => Iff.rfl⟩

/-- FINDING: the complaint to the court moved from art. 2409 to art. 2396-quater in 2026, and two articles
    still send the reader to the old place.
    [RD:1942:262 art. 2409] «ARTICOLO ABROGATO DAL D.LGS. 27 MARZO 2026, N. 47»
    [RD:1942:262 art. 2477] «Si applicano le disposizioni dell'articolo 2409 anche se la societa' e' priva
    di organo di controllo.»
    [RD:1942:262 art. 2545-quindecies] «I fatti previsti dall'articolo 2409 possono essere denunciati al
    tribunale»
    (citing article, cited article) and the articles of this chapter repealed by D.Lgs. 47/2026. -/
def references : List (String × Nat) := [("2477", 2409), ("2545-quindecies", 2409)]
def repealedIn2026 : List Nat := [2408, 2409]

theorem references_are_dead : ∀ r ∈ references, r.2 ∈ repealedIn2026 := by decide

/-! ## Auditors and short balance sheets -/

/-- One financial year. Employees are the yearly average in hundredths. -/
structure Year where
  assets : NatCents
  revenue : NatCents
  employees : Nat
  deriving DecidableEq, Repr

structure Limits where
  assets : NatCents
  revenue : NatCents
  employees : Nat

/-- [RD:1942:262 art. 2477] «1) totale dell'attivo dello stato patrimoniale: 4 milioni di euro; 2) ricavi
    delle vendite e delle prestazioni: 4 milioni di euro; 3) dipendenti occupati in media durante
    l'esercizio: 20 unita'» -/
def auditorLimits : Limits := ⟨euros 4000000, euros 4000000, 2000⟩
/-- [RD:1942:262 art. 2435-bis] «totale dell'attivo dello stato patrimoniale: 5.500.000 euro» «ricavi delle
    vendite e delle prestazioni: 11.000.000 euro» «dipendenti occupati in media durante l'esercizio: 50
    unita'» -/
def abbreviatedLimits : Limits := ⟨euros 5500000, euros 11000000, 5000⟩
/-- [RD:1942:262 art. 2435-ter] «totale dell'attivo dello stato patrimoniale: 220.000 euro» «ricavi delle
    vendite e delle prestazioni: 440.000 euro» «dipendenti occupati in media durante l'esercizio: 5
    unita'» -/
def microLimits : Limits := ⟨euros 220000, euros 440000, 500⟩

/-- Number of limits exceeded. -/
def Year.exceeded (y : Year) (l : Limits) : Nat :=
  (if l.assets < y.assets then 1 else 0) + (if l.revenue < y.revenue then 1 else 0) +
    (if l.employees < y.employees then 1 else 0)

def Year.quiet (y : Year) : Bool := y.exceeded auditorLimits == 0

/-- The latest year of a history is quiet, or there is none. -/
def latestQuiet : List Year → Bool
  | x :: _ => x.quiet
  | [] => true

/-- Whether an s.r.l. must have a supervisory body or auditor because of its size; years from the latest
    to the first. [RD:1942:262 art. 2477] «ha superato per due esercizi consecutivi almeno uno dei
    seguenti limiti» and «cessa quando, per tre esercizi consecutivi, non e' superato alcuno dei predetti
    limiti». Reading adopted: the limit passed need not be the same in the two years, since each year is asked for
    «almeno uno». Not modelled: the other two grounds of the article (consolidated accounts, control of a company
    bound to an audit). -/
def mustAppoint : List Year → Bool
  | y :: z :: rest =>
    if !y.quiet && !z.quiet then true
    else if y.quiet && z.quiet && latestQuiet rest then false
    else mustAppoint (z :: rest)
  | [_] => false
  | [] => false

/-- Growth in every second year only: never two years in a row over a limit. -/
def neverTwoLoud : List Year → Prop
  | y :: z :: rest => (y.quiet = true ∨ z.quiet = true) ∧ neverTwoLoud (z :: rest)
  | _ => True

/-- An s.r.l. that exceeds the limits, by whatever amount, in every other year never has to appoint a
    supervisory body or an auditor because of its size; -/
theorem alternating_never_audited (ys : List Year) (h : neverTwoLoud ys) : mustAppoint ys = false := by
  induction ys with
  | nil => rfl
  | cons y t ih =>
    cases t with
    | nil => rfl
    | cons z rest =>
      obtain ⟨h1, h2⟩ := h
      have e := ih h2
      rw [mustAppoint]
      split
      · rcases h1 with h1 | h1 <;> simp_all
      · split
        · rfl
        · exact e

/-- and one that has become obliged stays so until three quiet years have followed each other. -/
theorem audit_persists (y z x : Year) (rest : List Year) (h : mustAppoint (z :: x :: rest) = true)
    (q : ¬ (y.quiet = true ∧ z.quiet = true ∧ x.quiet = true)) :
    mustAppoint (y :: z :: x :: rest) = true := by
  rw [mustAppoint]
  split
  · rfl
  · split
    · simp_all [latestQuiet]
    · exact h

/-- [RD:1942:262 art. 2435-bis] «quando, nel primo esercizio o, successivamente, per due esercizi
    consecutivi, non abbiano superato due dei seguenti limiti» and «devono redigerlo in forma ordinaria
    quando per il secondo esercizio consecutivo abbiano superato due dei limiti»; the same words in
    [RD:1942:262 art. 2435-ter] «quando per il secondo esercizio consecutivo abbiano superato due dei
    limiti indicati nel primo comma». Between the two tests the earlier regime goes on. -/
def smallRegime (l : Limits) : List Year → Bool
  | [] => false
  | [y] => decide (y.exceeded l ≤ 1)
  | y :: z :: rest =>
    if y.exceeded l ≤ 1 ∧ z.exceeded l ≤ 1 then true
    else if 2 ≤ y.exceeded l ∧ 2 ≤ z.exceeded l then false
    else smallRegime l (z :: rest)

private theorem over_antitone (a b x : Nat) (h : a ≤ b) :
    (if b < x then 1 else 0) ≤ (if a < x then 1 else 0) := by
  split <;> split <;> omega

/-- Higher limits are exceeded less often. -/
theorem exceeded_antitone (y : Year) (l l' : Limits) (h1 : l.assets ≤ l'.assets)
    (h2 : l.revenue ≤ l'.revenue) (h3 : l.employees ≤ l'.employees) :
    y.exceeded l' ≤ y.exceeded l :=
  Nat.add_le_add (Nat.add_le_add (over_antitone _ _ _ h1) (over_antitone _ _ _ h2))
    (over_antitone _ _ _ h3)

/-- Over any history a company in the micro regime is also entitled to the abbreviated balance sheet, so
    the reference from art. 2435-ter to the companies of art. 2435-bis never excludes anybody by size. -/
theorem micro_is_abbreviated (ys : List Year) (h : smallRegime microLimits ys = true) :
    smallRegime abbreviatedLimits ys = true := by
  have key : ∀ y : Year, y.exceeded abbreviatedLimits ≤ y.exceeded microLimits := fun y =>
    exceeded_antitone y microLimits abbreviatedLimits (by decide) (by decide) (by decide)
  induction ys with
  | nil => simp [smallRegime] at h
  | cons y t ih =>
    have hy := key y
    cases t with
    | nil => simp only [smallRegime, decide_eq_true_eq] at *; omega
    | cons z rest =>
      have hz := key z
      rw [smallRegime] at h ⊢
      split
      · rfl
      · split
        · rename_i h1 h2
          have c1 : ¬ (y.exceeded microLimits ≤ 1 ∧ z.exceeded microLimits ≤ 1) := by omega
          have c2 : 2 ≤ y.exceeded microLimits ∧ 2 ≤ z.exceeded microLimits := by omega
          rw [ite_eq_right c1, ite_eq_left c2] at h
          exact absurd h (by decide)
        · apply ih
          rename_i h1 h2
          have c1 : ¬ (y.exceeded microLimits ≤ 1 ∧ z.exceeded microLimits ≤ 1) := by omega
          rw [ite_eq_right c1] at h
          split at h
          · exact absurd h (by decide)
          · exact h

/-- FINDING: in an s.r.l. the duty to appoint a supervisory body or an auditor depends on any one limit, the short
    balance sheet on two of three. A company that owns land worth 5 million euros, without revenue or staff, may
    keep the accounts of a micro-enterprise, without cash flow statement, and without notes if a few facts stand
    at the foot of the balance sheet, and must appoint one of the two. -/
theorem audited_micro_enterprise :
    let y : Year := ⟨euros 5000000, 0, 0⟩
    smallRegime microLimits [y, y] = true ∧ mustAppoint [y, y] = true := by decide

end ItalianLaw.Business.Meetings
