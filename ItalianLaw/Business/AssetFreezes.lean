import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Frozen funds and economic resources

What nobody may do with the funds and goods of designated persons, when an act is void, from when a freeze binds and for how
long, what bound entities must tell whom within what time, and the fines. D.Lgs. 22 June 2007, n. 109.

Who is a bound entity: `CustomerDueDiligence.lean`. Reports of suspicion, a different duty: `SuspiciousTransactions.lean`.
For designated persons this decree is the special rule: an act on frozen assets that is good by the general rules is void here.

    COVERS DLGS:2007:109 1-2, 4-5, 7-8, 13
    LEFT OUT DLGS:2007:109 1: definitions, except those of the freeze, of funds, of resources and of the regulations
    LEFT OUT DLGS:2007:109 4-ter, 4-quater, 4-quinquies, 4-sexies: how persons are proposed, listed, notified and taken off the lists
    LEFT OUT DLGS:2007:109 4-septies: how the Committee grants exemptions; whether one was granted is an input
    LEFT OUT DLGS:2007:109 12: how the Agenzia del demanio keeps, runs, returns or sells frozen goods; only its competence is used
    LEFT OUT DLGS:2007:109 13-bis: publication of the fines
    LEFT OUT DLGS:2007:109 13-ter: criteria, and a reduction for who cooperates, of which the words do not say whether it is by a third or down to a third
    LEFT OUT DLGS:2007:109 13-quater: how violations are ascertained and notified; only the term of the decree and the reduced payment are used

Art. 8 (reports) is repealed since 29 December 2007 ([DLGS:2007:109 art. 8] «ARTICOLO ABROGATO DAL D.LGS. 21 NOVEMBRE 2007, N. 231»):
it gives no duty in 2026. Reports of suspicion, also of financing of terrorism, rest on art. 35 of D.Lgs. 231/2007
(`SuspiciousTransactions.reportComplies`).
 What the regulations of the Union forbid beyond this decree is not modelled, nor the crimes on
restrictive measures that art. 13-quater names. [DLGS:2007:109 art. 2] «non si applica alle sanzioni di natura commerciale nei
confronti di Paesi terzi, incluso l'embargo di armi»: about these nothing here may be used.
-/

namespace ItalianLaw.Business.AssetFreezes

open ItalianLaw.Core

/-! ## Forbidden acts -/

inductive Asset where
  /-- Financial assets of any kind: cash, credits, deposits, securities, interest, guarantees, life policies.
      [DLGS:2007:109 art. 1] «le attivita' ed utilita' finanziarie di qualsiasi natura, possedute anche per interposta persona fisica
      o giuridica» -/
  | funds
  /-- Any other goods that can serve to obtain funds, goods or services.
      [DLGS:2007:109 art. 1] «che non sono fondi ma che possono essere utilizzate per ottenere fondi, beni o servizi, possedute,
      detenute o controllate, anche parzialmente, direttamente o indirettamente, ovvero per interposta persona fisica o giuridica, da
      parte di soggetti designati» -/
  | economicResource
  deriving DecidableEq, Repr

inductive Act where
  /-- Transfer or disposal: for goods also sale, lease or a real security.
      [DLGS:2007:109 art. 1] «compresi, a titolo meramente esemplificativo, la vendita, la locazione, l'affitto o la costituzione di
      diritti reali di garanzia» -/
  | transferOrDisposal
  /-- Use; `toObtain`: in order to get funds, goods or services in any way. -/
  | use (toObtain : Bool)
  /-- Funds: movement, change, management, also of a portfolio, or access to them, that changes their amount, place, owner or nature.
      [DLGS:2007:109 art. 1] «il divieto, in virtu' dei regolamenti comunitari e della normativa nazionale, di movimentazione,
      trasferimento, modifica, utilizzo o gestione dei fondi o di accesso ad essi»
      [DLGS:2007:109 art. 1] «compresa la gestione di portafoglio» -/
  | management
  deriving DecidableEq, Repr

/-- What lifts the ban. -/
inductive Leave where
  | none
  /-- Exemption granted under art. 4-septies, or set by the decree of art. 4. -/
  | exemption
  /-- Act of the Agenzia del demanio, or of who administers for it, in its tasks under art. 12. -/
  | stateAgency
  deriving DecidableEq, Repr

/-- Whether the act is forbidden while the asset is frozen.
    [DLGS:2007:109 art. 5] «I fondi sottoposti a congelamento non possono costituire oggetto di alcun atto di trasferimento, disposizione
    o utilizzo.»
    [DLGS:2007:109 art. 5] «Le risorse economiche sottoposte a congelamento non possono costituire oggetto di alcun atto di
    trasferimento, disposizione o, al fine di ottenere in qualsiasi modo fondi, beni o servizi, utilizzo, fatte salve le attribuzioni
    conferite all'Agenzia del demanio ai sensi dell'articolo 12.»
    [DLGS:2007:109 art. 4] «sono individuate, sulla base delle disposizioni contenute nelle risoluzioni, le esenzioni dal
    congelamento»
    For goods `management` is not in the words of the ban, but custody and management belong to the Agenzia del demanio: `none`.
    [DLGS:2007:109 art. 12] «provvede alla custodia, all'amministrazione ed alla gestione delle risorse economiche oggetto di
    congelamento» -/
def forbidden (a : Asset) (act : Act) (l : Leave) : Option Bool :=
  match a, l with
  | _, .exemption => some false
  | .economicResource, .stateAgency => some false
  | .funds, _ => some true
  | .economicResource, .none => match act with
      | .transferOrDisposal => some true
      | .use toObtain => some toObtain
      | .management => none

/-- To live in the frozen house is outside the ban of art. 5(2), to let it is not; with frozen money nothing may be done without an
    exemption. (What the Agenzia del demanio, which has the custody, may order is another matter.) -/
theorem house_and_money :
    forbidden .economicResource (.use false) .none = some false ∧
    forbidden .economicResource .transferOrDisposal .none = some true ∧
    ∀ act, forbidden .funds act .none = some true := by
  refine ⟨rfl, rfl, fun act => rfl⟩

inductive Breach where
  /-- A forbidden act on frozen funds or goods (art. 5(1) and (2)). -/
  | actOnFrozenAsset
  /-- Funds or goods put at the disposal of designated persons, directly or not, or set aside for their benefit (art. 5(4)). -/
  | madeAvailable
  /-- Knowing and deliberate part in activities whose aim or result is to get round the freeze (art. 5(5)). -/
  | circumvention
  /-- Communication of art. 7 omitted or late. -/
  | communication
  /-- Restrictive rules of the regulations of the Union, duties to notify or to ask for authorization (art. 13(3)). -/
  | regulationsOfTheUnion
  deriving DecidableEq, Repr

/-- Whether something, frozen or not, may be given to somebody. `none` with an exemption: it is one from the freeze, and
    whether it covers this ban is not said here.
    [DLGS:2007:109 art. 5] «E' vietato mettere direttamente o indirettamente fondi o risorse economiche a disposizione dei soggetti
    designati o stanziarli a loro vantaggio.» -/
def mayBeMadeAvailable (toOrForDesignated exemption : Bool) : Option Bool :=
  if !toOrForDesignated then some true else if exemption then none else some false

/-- Whether taking part in a scheme is forbidden: knowledge and will are needed, a result is enough without the aim.
    [DLGS:2007:109 art. 5] «E' vietata la partecipazione consapevole e deliberata ad attivita' aventi l'obiettivo o il risultato, diretto
    o indiretto, di aggirare le misure di congelamento.» -/
def circumventionForbidden (knowingAndDeliberate aimOrResult : Bool) : Bool := knowingAndDeliberate && aimOrResult

/-- Whether the act is void for the breach; `none`: this decree does not say so.
    [DLGS:2007:109 art. 5] «Sono nulli gli atti posti in essere in violazione dei divieti di cui ai commi 1 e 2.» -/
def Breach.void : Breach → Option Bool
  | .actOnFrozenAsset => some true
  | _ => none

/-- FINDING: a sale by a designated person of his frozen house is void; of money or goods put at his disposal by others the decree
    only says that it is forbidden and fined, with the same fine. Nullity is tied to paragraphs 1 and 2, not to 4 and 5.
    Whether the general rules on contracts against the law make such an act void is not decided here. -/
theorem nullity_only_for_frozen_assets (b : Breach) : b.void = some true ↔ b = .actOnFrozenAsset := by
  cases b <;> decide

/-- Whether who froze, or refused a service, holding in good faith that this decree asked for it, is liable. `none`: when negligence
    is proved the exemption falls, and the general rules decide; so also without good faith.
    [DLGS:2007:109 art. 5] «non comportano alcun genere di responsabilita' per la persona fisica o giuridica, il gruppo o l'entita' che lo
    applica, ne' per i suoi direttori o dipendenti, a meno che si dimostri che il congelamento e' stato determinato da negligenza» -/
def freezerLiable (goodFaith negligenceProved : Bool) : Option Bool :=
  if goodFaith && !negligenceProved then some false else none

/-- Whether a freeze stands in the way of a seizure or confiscation of the same assets in criminal or administrative proceedings.
    [DLGS:2007:109 art. 5] «Il congelamento non pregiudica gli effetti di eventuali provvedimenti di sequestro o confisca» -/
def freezeStopsSeizure : Bool := false

/-! ## From when and for how long -/

inductive Source where
  | regulationOfTheUnion (inForce : Date)
  /-- Decree of the Minister under art. 4, pending the Union's act on a list of the United Nations. -/
  | decreeForUnitedNations (published : Date)
  /-- National decree under art. 4-bis; `noticed`: the day of the notice in the Gazzetta Ufficiale. -/
  | nationalDecree (adopted noticed : Date)
  deriving DecidableEq, Repr

/-- Whether the freeze has begun to bind on `day`.
    [DLGS:2007:109 art. 5] «Il congelamento e' efficace dalla data di entrata in vigore dei regolamenti comunitari ovvero dal giorno
    successivo alla data di pubblicazione nella Gazzetta Ufficiale della Repubblica italiana dei decreti di cui agli articoli 4 e
    4-bis.»
    [DLGS:2007:109 art. 4-bis] «Il decreto di cui al comma 1, avente efficacia fin dalla data della sua adozione, e' pubblicato senza
    ritardo su apposita sezione del sito web»
    [DLGS:2007:109 art. 4-bis] «verra' data notizia mediante avviso pubblicato nella Gazzetta Ufficiale»
    `none` for a national decree from its adoption to the day of the notice. Reading adopted: the notice is the publication that art. 5
    means; for these decrees art. 4-bis orders no other in the Gazzetta Ufficiale. -/
def hasBegun (s : Source) (day : Date) : Option Bool :=
  match s with
  | .regulationOfTheUnion inForce => some (decide (inForce ≤ day))
  | .decreeForUnitedNations published => some (decide (published < day))
  | .nationalDecree adopted noticed => if noticed < day then some true else if day < adopted then some false else none

/-- FINDING: for a national decree the two articles give two starting days: art. 4-bis the day of adoption, art. 5(6) the day after
    publication in the Gazzetta Ufficiale. A transfer made in between is void by the first and not touched by the second.
    Neither rule gives way by its words: art. 5(6) names the decrees of art. 4-bis expressly. Who freezes from the adoption can invoke
    good faith (`freezerLiable`). -/
theorem two_starting_days (adopted noticed day : Date) (h : ¬ day < adopted) (k : ¬ noticed < day) :
    hasBegun (.nationalDecree adopted noticed) day = none := by
  simp [hasBegun, h, k]

theorem starting_example :
    hasBegun (.nationalDecree ⟨2026, 9, 1⟩ ⟨2026, 9, 10⟩) ⟨2026, 9, 5⟩ = none ∧
    hasBegun (.decreeForUnitedNations ⟨2026, 9, 10⟩) ⟨2026, 9, 10⟩ = some false ∧
    hasBegun (.regulationOfTheUnion ⟨2026, 9, 10⟩) ⟨2026, 9, 10⟩ = some true := by decide

/-- Whether a decree under art. 4 still runs, `from_` being its first day; a renewal is a new decree. `ownTerm`: another last day
    written in it. `unionPublished`: day on which the Union's act on the same list came out in its Official Journal.
    [DLGS:2007:109 art. 4] «salva diversa indicazione in esso espressamente contenuta, ha durata semestrale ed e' rinnovabile nelle
    medesime forme e modalita'. In ogni caso, il decreto cessa di avere efficacia al momento della pubblicazione nella Gazzetta
    Ufficiale dell'Unione europea delle deliberazioni di cui al comma 1.»
    [DLGS:2007:109 art. 4] «fatte salve le iniziative assunte dall'autorita' giudiziaria in sede penale» -/
def decreeRuns (from_ day : Date) (ownTerm unionPublished : Option Date) : Bool :=
  decide (from_ ≤ day) && decide (day ≤ ownTerm.getD (plainExpiry from_ (.months 6))) && unionPublished.all fun u => decide (day < u)

/-- The act of the Union ends the decree also before its own term. -/
theorem union_act_ends_decree (from_ day : Date) (t : Option Date) : decreeRuns from_ day t (some day) = false := by
  have : ¬ day < day := Int.lt_irrefl _
  simp [decreeRuns, this]

/-- Last day of a national decree that is not renewed; it can be renewed while the conditions last. `begins`: the first day of the
    freeze, which is the adoption or the day after the notice (`two_starting_days`).
    [DLGS:2007:109 art. 4-bis] «per un periodo di sei mesi, rinnovabili nelle stesse forme fino a quando ne permangano le condizioni» -/
def nationalDecreeEnds (begins : Date) : Date := plainExpiry begins (.months 6)

/-- Whether a national decree, not renewed, freezes on `day`: `none` where the two starting days give different answers, at the
    beginning and at the end. -/
def nationalDecreeFreezes (adopted noticed day : Date) : Option Bool :=
  if day ≤ nationalDecreeEnds adopted then hasBegun (.nationalDecree adopted noticed) day
  else if day ≤ nationalDecreeEnds (noticed.addDays 1) then none
  else some false

theorem national_decree_example :
    nationalDecreeFreezes ⟨2026, 3, 2⟩ ⟨2026, 3, 9⟩ ⟨2026, 9, 2⟩ = some true ∧
    nationalDecreeFreezes ⟨2026, 3, 2⟩ ⟨2026, 3, 9⟩ ⟨2026, 9, 3⟩ = none ∧
    nationalDecreeFreezes ⟨2026, 3, 2⟩ ⟨2026, 3, 9⟩ ⟨2026, 9, 11⟩ = some false := by decide

/-! ## Communications -/

/-- Last day for a bound entity to tell what it has frozen; `measure`: entry into force of the regulation, decision or decree; `held`:
    since when the entity holds the assets.
    [DLGS:2007:109 art. 7] «La comunicazione e' effettuata entro trenta giorni dalla data di entrata in vigore dei regolamenti comunitari,
    delle decisioni degli organismi internazionali e dell'Unione europea di cui all'articolo 4-ter e dei decreti di cui gli articoli 4
    e 4-bis ovvero, se successiva, dalla data di detenzione dei fondi e delle risorse economiche.» -/
def communicateBy (measure held : Date) : Date := plainExpiry (if measure < held then held else measure) (.days 30)

/-- A new client who was already listed: the thirty days run from the day his money came in. -/
theorem later_holding_counts (measure held : Date) (h : measure < held) :
    communicateBy measure held = held.addDays 30 := by
  simp [communicateBy, h, plainExpiry, Span.lastDay]

inductive CommunicationItem where
  /-- [DLGS:2007:109 art. 7] «indicando i soggetti coinvolti, l'ammontare e la natura dei fondi o delle risorse economiche» -/
  | persons | amount | nature
  /-- [DLGS:2007:109 art. 7] «comunicano alla UIF, le misure applicate ai sensi del presente decreto» -/
  | toUif
  /-- [DLGS:2007:109 art. 7] «Limitatamente alle misure aventi ad oggetto risorse economiche, le comunicazioni di cui al presente articolo
      sono effettuate anche al Nucleo speciale di polizia valutaria della Guardia di finanza.» -/
  | toCurrencyPolice
  deriving DecidableEq, Repr

/-- What a communication lacks; it complies when nothing is missing and it is in time (`communicateBy`). -/
def communicationMissing (a : Asset) (done : CommunicationItem → Bool) : List CommunicationItem :=
  let due : List CommunicationItem :=
    [.persons, .amount, .nature, .toUif] ++ if a = .economicResource then [.toCurrencyPolice] else []
  due.filter fun i => !done i

/-- For a frozen house a letter to the UIF alone is not enough. -/
theorem goods_need_two_addressees (done : CommunicationItem → Bool) (h : done .toCurrencyPolice = false) :
    communicationMissing .economicResource done ≠ [] := by
  intro k
  have := List.filter_eq_nil_iff.mp k .toCurrencyPolice (by decide)
  simp [h] at this

/-- Whether other data on designated persons, or on persons about to be designated, are handed on as ordered; no number of days.
    `onFrozenGoods`: they go with a measure on economic resources, and are due to the currency police too.
    [DLGS:2007:109 art. 7] «le comunicazioni di cui al presente articolo sono effettuate anche al Nucleo speciale»
    [DLGS:2007:109 art. 7] «comunicano tempestivamente alla UIF i dati relativi a operazioni o rapporti, nonche' ogni altra informazione
    disponibile riconducibili ai soggetti designati ovvero a quelli in via di designazione» -/
def otherDataComplies (told onFrozenGoods currencyPoliceTold : Bool) (promptly : Finding) : Option Bool :=
  if told && (!onFrozenGoods || currencyPoliceTold) then promptly.decide true false else some false

/-! ## Fines -/

/-- Least and greatest fine, unless the fact is a crime (this reserve is not made for the communication).
    [DLGS:2007:109 art. 13] «Salvo che il fatto costituisca reato, la violazione delle disposizioni di cui all'articolo 5, commi 1, 2, 4 e 5
    e' punita con una sanzione amministrativa pecuniaria da 5.000 euro ad 500.000 euro. 2. La violazione delle disposizioni di cui
    all'articolo 7 e' punita con una sanzione amministrativa pecuniaria da 500 euro ad 25.000 euro.»
    [DLGS:2007:109 art. 13] «Salvo che il fatto costituisca reato, e' punita con una sanzione amministrativa pecuniaria da 5000 euro a
    500.000 euro qualsiasi violazione delle disposizioni restrittive previste dai regolamenti comunitari»
    [DLGS:2007:109 art. 13] «nonche' qualsiasi violazione degli obblighi di notifica o di richiesta di autorizzazione» -/
def Breach.fine : Breach → NatCents × NatCents
  | .communication => (euros 500, euros 25000)
  | _ => (euros 5000, euros 500000)

/-- Greatest fine when the violations are grave, repeated, systematic or multiple.
    [DLGS:2007:109 art. 13-ter] «le sanzioni amministrative pecuniarie ivi previste sono aumentate sino al triplo»
    For several violations in one design it is three times that for the gravest.
    [DLGS:2007:109 art. 13-ter] «soggiace alla sanzione prevista per la violazione piu' grave, aumentata sino al triplo» -/
def Breach.greatestIfAggravated (b : Breach) : NatCents := 3 * b.fine.2

/-- Letters of art. 1(1) with what they define, as far as art. 13(3) is concerned. -/
inductive Defined where
  | antiLaunderingLaw
  | regulationsOfTheUnion
  | somethingElse
  deriving DecidableEq, Repr

/-- [DLGS:2007:109 art. 1] «g) legge antiriciclaggio: il decreto legislativo 21 novembre 2007, n. 231»
    [DLGS:2007:109 art. 1] «h) regolamenti comunitari: i regolamenti» -/
def definedAt (letter : Char) : Defined :=
  if letter = 'g' then .antiLaunderingLaw else if letter = 'h' then .regulationsOfTheUnion else .somethingElse

/-- FINDING: the fine for breaches of the restrictive regulations of the Union names them by the wrong letter: letter g) of art. 1 is
    the law against laundering, the regulations are letter h).
    [DLGS:2007:109 art. 13] «qualsiasi violazione delle disposizioni restrittive previste dai regolamenti comunitari di cui all'articolo
    1, comma 1, lettera g), del presente decreto» -/
theorem wrong_letter : definedAt 'g' ≠ .regulationsOfTheUnion ∧ definedAt 'h' = .regulationsOfTheUnion := by decide

/-- Last day for the Ministry to issue the fine, from when it received the records of the violation; afterwards nothing is owed.
    `extended`: a hearing or a technical opinion was asked.
    [DLGS:2007:109 art. 13-quater] «nel termine perentorio di due anni dalla data in cui riceve i verbali di contestazione»
    [DLGS:2007:109 art. 13-quater] «il termine di cui al comma 7 e' prorogato di sessanta giorni. La mancata emanazione del decreto nel
    termine indicato al comma 7 comporta l'estinzione dell'obbligazione al pagamento delle somme dovute» -/
def fineIssuedBy (received : Date) (extended : Bool) : Date :=
  let last := plainExpiry received (.years 2)
  if extended then last.addDays 60 else last

/-- Whether the early reduced payment of L. 689/1981 is open; for violations on cash it can be (`CashPayments.earlyPaymentOpen`).
    [DLGS:2007:109 art. 13-quater] «non e' applicabile il pagamento in misura ridotta» -/
def earlyPaymentOpen : Bool := false

end ItalianLaw.Business.AssetFreezes
