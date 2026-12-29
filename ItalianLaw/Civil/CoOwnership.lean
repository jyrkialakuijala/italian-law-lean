import ItalianLaw.Civil.Condominium

/-!
# Simple co-ownership (*comunione*)

What a majority may do with a thing held in common, what needs everybody, who may challenge a resolution, use of the thing
and end of the community. Majorities and votes are those of `Civil/Condominium.lean`, which by art. 1139 falls back on these
articles; waiver, refund and the liability of the buyer of a share are there (`freedByWaiver`, `refunded`, `buyerAnswers`), as is
the challenge of the regulation (`challengeRegulation`). The agreement to stay in co-ownership (art. 1111, ten years at most)
is `Family/SuccessionAgreements.undividedYears`.

    COVERS RD:1942:262 1100-1116
    LEFT OUT RD:1942:262 1101, 1103: equal shares are presumed, and each may dispose of his own share
    LEFT OUT RD:1942:262 1104, 1107, 1110: costs, regulation and refund, in Civil/Condominium.lean
    LEFT OUT RD:1942:262 1106: regulation and administrator, by the majority of art. 1105
    LEFT OUT RD:1942:262 1111: only the delay by the court is here; the pact is in Family/SuccessionAgreements.lean
    LEFT OUT RD:1942:262 1113, 1115: creditors in the division, and joint debts paid out of it
-/

namespace ItalianLaw.Civil.CoOwnership

open ItalianLaw.Core ItalianLaw.Civil.Condominium

/-- One owner decides on ordinary administration if his share is above one half; in a condominium he decides nothing alone
    where another is present (`Condominium.one_owner_decides_nothing`). All must have been informed: `CommonAct.binds`. -/
theorem majority_share_decides_co_ownership (v : Vote) (h : v.value < 2 * v.favourValue) :
    Majority.byValue.reached v = true := by simpa [Majority.reached] using h

/-- Use of a common thing by one participant. [RD:1942:262 art. 1102] «purche' non ne alteri la destinazione e non
    impedisca agli altri partecipanti di farne parimenti uso secondo il loro diritto» -/
def useAllowed (changesPurpose hindersOthers : Bool) : Bool := !changesPurpose && !hindersOthers

/-- Acts on a thing held in common, where neither the title nor the law provides otherwise
    ([RD:1942:262 art. 1100] «se il titolo o la legge non dispone diversamente»). -/
inductive CommonAct where
  | ordinary
  /-- Innovation or other act beyond ordinary administration. -/
  | extraordinary
  /-- Also any mortgage other than the last one of this list. -/
  | saleOrRealRight
  | lease (years : Nat)
  /-- Mortgage for a loan to rebuild or improve the thing. -/
  | mortgageForWorks
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1105] «Per gli atti di ordinaria amministrazione le deliberazioni della maggioranza dei
    partecipanti, calcolata secondo il valore delle loro quote, sono obbligatorie per la minoranza dissenziente.»
    [RD:1942:262 art. 1108] «per le locazioni di durata superiore a nove anni. L'ipoteca puo' essere tuttavia consentita
    dalla maggioranza indicata dal primo comma, qualora abbia lo scopo di garantire la restituzione delle somme mutuate»
    `none`: a lease of nine years or less; whether it is ordinary administration the articles do not say. -/
def CommonAct.needs : CommonAct → Option Majority
  | .ordinary => some .byValue
  | .extraordinary | .mortgageForWorks => some .allOwnersTwoThirds
  | .saleOrRealRight => some .everybody
  | .lease years => if 9 < years then some .everybody else none

/-- Whether the resolution binds those against it.
    [RD:1942:262 art. 1105] «si richiede che tutti i partecipanti siano stati preventivamente informati dell'oggetto
    della deliberazione»
    [RD:1942:262 art. 1108] «purche' esse non pregiudichino il godimento di alcuno dei partecipanti e non importino una
    spesa eccessivamente gravosa» For acts that are not innovations only the harm counts: [RD:1942:262 art. 1108] «sempre
    che non risultino pregiudizievoli all'interesse di alcuno dei partecipanti». The limit is not repeated for the
    mortgage. -/
def CommonAct.binds (a : CommonAct) (allInformed harmsSomeoneOrTooCostly : Bool) (v : Vote) : Option Bool :=
  a.needs.map fun m => allInformed && m.reached v && !(a == .extraordinary && harmsSomeoneOrTooCostly)

/-- Whether a resolution of the majority can be challenged at all. `gravelyHarmful`: to the common thing;
    `againstArt1108`: contrary to the first or second paragraph of that article.
    [RD:1942:262 art. 1109] «1) nel caso previsto dal secondo comma dell'articolo 1105, se la deliberazione e'
    gravemente pregiudizievole alla cosa comune; 2) se non e' stata osservata la disposizione del terzo comma dell'art.
    1105; 3) se la deliberazione relativa a innovazioni o ad altri atti eccedenti l'ordinaria amministrazione e' in
    contrasto con le norme del primo e del secondo comma dell'art. 1108.» -/
def groundForChallenge (a : CommonAct) (gravelyHarmful allInformed againstArt1108 : Bool) : Bool :=
  !allInformed || (if a == .ordinary then gravelyHarmful else againstArt1108)

/-- Last day for the challenge. The persons and the days are those of art. 1107 (`Condominium.challengeRegulation`).
    [RD:1942:262 art. 1109] «Ciascuno dei componenti la minoranza dissenziente puo' impugnare»
    [RD:1942:262 art. 1109] «sotto pena di decadenza, entro trenta giorni dalla deliberazione. Per gli assenti il
    termine decorre dal giorno in cui e' stata loro comunicata la deliberazione.» -/
def challengeResolution (ground : Bool) (resolved : Date) (s : Stance) : Challenge :=
  if ground then challengeRegulation resolved s else .notOpen

/-- A grave harm is a ground against ordinary administration only; for a greater act art. 1108 has its own limits. -/
theorem harm_counts_for_ordinary_acts :
    groundForChallenge .ordinary true true false = true ∧ groundForChallenge .extraordinary true true false = false ∧
    groundForChallenge .extraordinary false true true = true := by decide

/-- Whether a participant can have the community dissolved. `boundBy`: a pact to stay in common still runs (at most ten
    years).
    [RD:1942:262 art. 1111] «Ciascuno dei partecipanti puo' sempre domandare lo scioglimento della comunione»
    [RD:1942:262 art. 1112] «Lo scioglimento della comunione non puo' essere chiesto quando si tratta di cose che, se
    divise, cesserebbero di servire all'uso a cui sono destinate.»
    If so, in kind when [RD:1942:262 art. 1114] «la cosa puo' essere comodamente divisa in parti corrispondenti alle
    quote dei partecipanti», and [RD:1942:262 art. 1116] «si applicano le norme sulla divisione dell'eredita', in quanto
    non siano in contrasto con quelle sopra stabilite». -/
def mayAskDissolution (pactRuns graveReasons uselessIfDivided : Bool) : Bool :=
  !uselessIfDivided && (!pactRuns || graveReasons)

/-- Longest delay that the court can grant, where an immediate end can harm the others.
    [RD:1942:262 art. 1111] «in ogni caso non superiore a cinque anni, se l'immediato scioglimento puo' pregiudicare gli
    interessi degli altri»
    Reading adopted: the five years run from the decision (`today`); the article does not say from when. -/
def courtDelayUntil (today asked : Date) : Date :=
  if asked ≤ plainExpiry today (.years 5) then asked else plainExpiry today (.years 5)

end ItalianLaw.Civil.CoOwnership
