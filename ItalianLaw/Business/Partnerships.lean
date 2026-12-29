import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Partnerships: *società semplice*, *in nome collettivo*, *in accomandita semplice*

Which clauses of a partnership agreement stand, who is liable for the debts, and how a partner leaves.
The *società in nome collettivo* follows its own chapter and, where that is silent, the rules of the
*società semplice* (art. 2293); the *accomandita* follows the *nome collettivo* where compatible (art. 2315).

COVERS RD:1942:262 2247-2324
LEFT OUT RD:1942:262 2250: particulars on letters and documents; nothing on the validity of the contract
LEFT OUT RD:1942:262 2254: refers warranty and risk of contributed things to the rules on sale and lease
LEFT OUT RD:1942:262 2256: use of company things for other ends needs the consent of the others; no effect on the contract is stated
LEFT OUT RD:1942:262 2260, 2276: duties and liability of managers and liquidators, by reference to the mandate
LEFT OUT RD:1942:262 2266: who represents the simple partnership by default; no limit on the clause
LEFT OUT RD:1942:262 2271: no set-off between a debt to the company and a credit against a partner; not a clause of the contract
LEFT OUT RD:1942:262 2274, 2277, 2278, 2279, 2310: tasks and powers during the liquidation
LEFT OUT RD:1942:262 2281, 2283: return of things lent to the company and division in kind; no amounts or time limits
LEFT OUT RD:1942:262 2294: an incapable partner; refers to artt. 320, 397, 424 and 425
LEFT OUT RD:1942:262 2299, 2302, 2309: filing of branch offices, account books, filing of the appointment of liquidators
LEFT OUT RD:1942:262 1267: only the extent of the guarantee is used, by reference from art. 2255
LEFT OUT RD:1942:262 1350: only the numbers on immovable property brought into a company are used
-/

namespace ItalianLaw.Business.Partnerships

open ItalianLaw.Core

inductive Kind where
  | simple    -- società semplice
  | general   -- società in nome collettivo
  | limited   -- società in accomandita semplice
  deriving DecidableEq, Repr

/-! ## Contract, type and form -/

/-- Whether a contract is one of company, and not mere co-ownership.
    [RD:1942:262 art. 2247] «due o piu' persone conferiscono beni o servizi per l'esercizio in comune di una
    attivita' economica allo scopo di dividerne gli utili»
    [RD:1942:262 art. 2248] «La comunione costituita o mantenuta al solo scopo del godimento di una o piu'
    cose e' regolata dalle norme del titolo VII del libro III.» -/
def isCompany (persons : Nat) (allContribute commonActivity toDivideProfit : Bool) : Bool :=
  2 ≤ persons && allContribute && commonActivity && toDivideProfit

/-- Type that governs the company among the three of this module; `chosen = none`: the partners named none.
    [RD:1942:262 art. 2249] «Le societa' che hanno per oggetto l'esercizio di una attivita' commerciale
    devono costituirsi secondo uno dei tipi regolati nei capi III e seguenti di questo titolo.» «sono regolate
    dalle disposizioni sulla societa' semplice, a meno che i soci abbiano voluto costituire la societa' secondo
    uno degli altri tipi»
    `none`: a commercial company without a permitted type; this article does not say what then applies.
    Not modelled: [RD:1942:262 art. 2249] «Sono salve le disposizioni riguardanti le societa' cooperative e
    quelle delle leggi speciali» -/
def governingType (commercial : Bool) (chosen : Option Kind) : Option Kind :=
  match commercial, chosen with
  | false, c => some (c.getD .simple)
  | true, some .general => some .general
  | true, some .limited => some .limited
  | true, _ => none

theorem commercial_never_simple (c : Option Kind) : governingType true c ≠ some .simple := by
  rcases c with _ | k
  · decide
  · cases k <;> decide

/-- What a partner brings in. -/
inductive Asset where
  | other
  | landOwnership
  /-- Enjoyment of immovable property for so many months; `none`: for an indefinite time. -/
  | landUse (months : Option Nat)
  deriving DecidableEq, Repr

/-- Whether the contract must be in writing, under pain of nullity.
    [RD:1942:262 art. 2251] «il contratto non e' soggetto a forme speciali, salve quelle richieste dalla
    natura dei beni conferiti»
    [RD:1942:262 art. 1350] «Devono farsi per atto pubblico o per scrittura privata, sotto pena di nullita':
    1) i contratti che trasferiscono la proprieta' di beni immobili» «9) i contratti di societa' o di
    associazione con i quali si conferisce il godimento di beni immobili o di altri diritti reali immobiliari
    per un tempo eccedente i nove anni o per un tempo indeterminato» -/
def Asset.needsWriting : Asset → Bool
  | .other => false
  | .landOwnership | .landUse none => true
  | .landUse (some m) => decide (108 < m)

/-- An oral simple partnership is valid unless one contribution asks for writing. -/
def simpleFormValid (written : Bool) (contributions : List Asset) : Bool :=
  written || !contributions.any Asset.needsWriting

theorem oral_valid_iff (cs : List Asset) :
    simpleFormValid false cs = true ↔ ∀ a ∈ cs, a.needsWriting = false := by
  simp [simpleFormValid]

/-- What the deed of a registered partnership states. -/
inductive Item where
  | partners | firmName | managers | seat | object | contributions | workOwed | shares | duration
  | whoIsLimited
  deriving DecidableEq, Repr

/-- Items missing from the deed. The articles do not say that the contract is void without one.
    [RD:1942:262 art. 2295] «L'atto costitutivo della societa' deve indicare» «2) la ragione sociale; 3) i soci
    che hanno l'amministrazione e la rappresentanza della societa'; 4) la sede della societa' e le eventuali
    sedi secondarie; 5) l'oggetto sociale; 6) i conferimenti di ciascun socio, il valore ad essi attribuito e
    il modo di valutazione; 7) le prestazioni a cui sono obbligati i soci di opera; 8) le norme secondo le quali
    gli utili devono essere ripartiti e la quota di ciascun socio negli utili e nelle perdite; 9) la durata
    della societa'.»
    [RD:1942:262 art. 2316] «L'atto costitutivo deve indicare i soci accomandatari e i soci accomandanti.» -/
def missingItems (k : Kind) (stated : List Item) : List Item :=
  let general : List Item := [.partners, .firmName, .managers, .seat, .object, .contributions, .workOwed, .shares, .duration]
  let required : List Item := match k with
    | .simple => []
    | .general => general
    | .limited => general ++ [.whoIsLimited]
  required.filter (fun i => !stated.contains i)

/-- Last day to file the deed.
    [RD:1942:262 art. 2296] «L'atto costitutivo della societa', con sottoscrizione autenticata dei contraenti, o
    una copia autentica di esso se la stipulazione e' avvenuta per atto pubblico, deve entro trenta giorni
    essere depositato per l'iscrizione» -/
def filingDeadline (signed : Date) : Date := plainExpiry signed (.days 30)

/-- Whether the firm name is lawful. `named`: names of the partners in it, `true` for a partner with unlimited
    liability; `formerWithoutConsent`: it keeps the name of a former partner who, or whose heirs, did not agree.
    [RD:1942:262 art. 2292] «costituita dal nome di uno o piu' soci con l'indicazione del rapporto sociale»
    «se il socio receduto o gli eredi del socio defunto vi consentono»
    [RD:1942:262 art. 2314] «costituita dal nome di almeno uno dei soci accomandatari, con l'indicazione di
    societa' in accomandita semplice, salvo il disposto del secondo comma dell'art. 2292»
    `none`: no rule for the simple partnership. -/
def firmNameLawful (k : Kind) (named : List Bool) (statesType formerWithoutConsent : Bool) : Option Bool :=
  match k with
  | .simple => none
  | .general => some (!named.isEmpty && statesType && !formerWithoutConsent)
  | .limited => some (named.any id && statesType && !formerWithoutConsent)

/-! ## Changing the contract -/

/-- Whether a change of the contract is adopted; `ownRule`: outcome under the rule the contract sets for
    changes,
    `none` if it sets none.
    [RD:1942:262 art. 2252] «Il contratto sociale puo' essere modificato soltanto con il consenso di tutti i
    soci, se non e' convenuto diversamente.» -/
def changeAdopted (allConsent : Bool) (ownRule : Option Bool) : Bool := ownRule.getD allConsent

/-- Whether a change of the deed counts against a third person.
    [RD:1942:262 art. 2300] «Le modificazioni dell'atto costitutivo, finche' non sono iscritte, non sono
    opponibili ai terzi, a meno che si provi che questi ne erano a conoscenza.» -/
def changeOpposable (registered known : Bool) : Bool := registered || known

/-- Whether a quota is transferred with effect for the company. `ownRule` as in `changeAdopted`; `capitalFor`:
    capital of the partners who agree.
    [RD:1942:262 art. 2322] «Salvo diversa disposizione dell'atto costitutivo, la quota puo' essere ceduta, con
    effetto verso la societa', con il consenso dei soci che rappresentano la maggioranza del capitale.»
    Reading adopted: the articles have no rule for the quota of any other partner; its transfer is taken as a
    change of the contract (art. 2252). The other reading is that the text leaves that transfer open. -/
def transferEffective (ofLimitedPartner allConsent : Bool) (capitalFor capital : Nat)
    (ownRule : Option Bool) : Bool :=
  if ofLimitedPartner then ownRule.getD (decide (capital < 2 * capitalFor))
  else changeAdopted allConsent ownRule

/-! ## Contributions, profits and losses -/

/-- What one of `members` partners owes, in parts of what the object of the company needs.
    [RD:1942:262 art. 2253] «Se i conferimenti non sono determinati, si presume che i soci siano obbligati a
    conferire, in parti eguali tra loro, quanto e' necessario per il conseguimento dell'oggetto sociale.»
    Rounded down to the cent. -/
def contributionOwed (agreed : Option NatCents) (needed : NatCents) (members : Nat) : NatCents :=
  agreed.getD (needed / members)

/-- What a partner who brought in a credit answers for when the debtor is insolvent, interest, costs and damage
    apart; `received`: what the partner got for it.
    [RD:1942:262 art. 2255] «risponde della insolvenza del debitore, nei limiti indicati dall'art. 1267 per il
    caso di assunzione convenzionale della garanzia»
    [RD:1942:262 art. 1267] «egli risponde nei limiti di quanto ha ricevuto» -/
def creditGuarantee (unpaid received : NatCents) : NatCents := min unpaid received

/-- What the contract says about the parts of the partners, as weights, one for each partner. -/
structure Parts where
  members : Nat
  profit : Option (List Nat)
  loss : Option (List Nat)
  /-- Values of the contributions, if the contract determines them. -/
  contributions : Option (List Nat)
  /-- A partner contributes work, and the contract does not determine this partner's part. -/
  openWork : Bool

/-- [RD:1942:262 art. 2263] «Le parti spettanti ai soci nei guadagni e nelle perdite si presumono proporzionali
    ai conferimenti. Se il valore dei conferimenti non e' determinato dal contratto, esse si presumono eguali.»
    Meaningful only if no part is left to the court; see `Parts.parts`. -/
def Parts.profitWeights (p : Parts) : List Nat :=
  p.profit.getD (p.contributions.getD (List.replicate p.members 1))

/-- [RD:1942:262 art. 2263] «Se il contratto determina soltanto la parte di ciascun socio nei guadagni, nella
    stessa misura si presume che debba determinarsi la partecipazione alle perdite.» -/
def Parts.lossWeights (p : Parts) : List Nat := p.loss.getD p.profitWeights

/-- Parts in the profits and in the losses; `none`: the court has to fix them.
    [RD:1942:262 art. 2263] «La parte spettante al socio che ha conferito la propria opera, se non e'
    determinata dal contratto, e' fissata dal giudice secondo equita'.» -/
def Parts.parts (p : Parts) : Option (List Nat × List Nat) :=
  if p.openWork then none else some (p.profitWeights, p.lossWeights)

/-- Nobody is left without any part. -/
def NobodyExcluded (weights : List Nat) : Prop := ∀ w ∈ weights, 0 < w

instance (l : List Nat) : Decidable (NobodyExcluded l) := by unfold NobodyExcluded; infer_instance

/-- Whether the clauses on profits and losses stand.
    [RD:1942:262 art. 2265] «E' nullo il patto con il quale uno o piu' soci sono esclusi da ogni partecipazione
    agli utili o alle perdite.» Either exclusion is enough. The words ask for exclusion from *every* part: the
    article sets no least part, and does not say what replaces the void clause. Whether other clauses (a fixed
    return, a duty of the others to refund losses) exclude a partner in fact is to be assessed first and entered
    here as the weight 0. -/
def Parts.clausesStand (p : Parts) : Prop :=
  NobodyExcluded (p.profit.getD []) ∧ NobodyExcluded (p.loss.getD [])

instance (p : Parts) : Decidable p.clausesStand := by unfold Parts.clausesStand; infer_instance

/-- The presumptions of art. 2263 never produce what art. 2265 forbids: if the clauses that were written stand
    and every contribution is worth something, every partner has a part in profits and in losses. -/
theorem presumptions_never_exclude (p : Parts) (h : p.clausesStand)
    (hc : NobodyExcluded (p.contributions.getD [])) :
    NobodyExcluded p.profitWeights ∧ NobodyExcluded p.lossWeights := by
  obtain ⟨n, pr, lo, co, op⟩ := p
  have hp : NobodyExcluded (Parts.profitWeights ⟨n, pr, lo, co, op⟩) := by
    cases pr with
    | some l => exact h.1
    | none =>
      cases co with
      | some l => exact hc
      | none =>
        intro w hw
        simp only [Parts.profitWeights, Option.getD_none] at hw
        have := List.eq_of_mem_replicate hw
        omega
  refine ⟨hp, ?_⟩
  cases lo with
  | some l => exact h.2
  | none => exact hp

/-- A partner without losses makes the clause void, one with a thousandth of them does not. -/
theorem least_part_suffices :
    ¬ (⟨2, some [1, 1], some [1, 0], none, false⟩ : Parts).clausesStand ∧
    (⟨2, some [1, 1], some [999, 1], none, false⟩ : Parts).clausesStand := by decide

/-- Whether a partner may still challenge the parts fixed by a third person; `ground`: one of the cases of art.
    1349.
    [RD:1942:262 art. 2264] «puo' essere impugnata soltanto nei casi previsti dall'art. 1349 e nel termine di
    tre mesi dal giorno in cui il socio, che pretende di esserne leso, ne ha avuto comunicazione. L'impugnazione
    non puo' essere proposta dal socio che ha volontariamente eseguito la determinazione del terzo.» -/
def thirdPartyPartsOpen (ground : Finding) (performed : Bool) (communicated today : Date) : Option Bool :=
  if performed || decide (plainExpiry communicated (.months 3) < today) then some false
  else ground.decide true false

/-- Whether a payment to the partners is lawful.
    [RD:1942:262 art. 2303] «Non puo' farsi luogo a ripartizione di somme tra soci se non per utili realmente
    conseguiti. Se si verifica una perdita del capitale sociale, non puo' farsi luogo a ripartizione di utili
    fino a che il capitale non sia reintegrato o ridotto in misura corrispondente.»
    `none`: the chapter on the simple partnership has no such rule; it only says when the profit is due,
    [RD:1942:262 art. 2262] «Salvo patto contrario, ciascun socio ha diritto di percepire la sua parte di utili
    dopo l'approvazione del rendiconto.» -/
def mayDistribute (k : Kind) (realProfit amount : NatCents) (capitalLost : Bool) : Option Bool :=
  match k with
  | .simple => none
  | .general | .limited => some (decide (amount ≤ realProfit) && !capitalLost)

/-- Whether a limited partner must give back profits already received.
    [RD:1942:262 art. 2321] «I soci accomandanti non sono tenuti alla restituzione degli utili riscossi in buona
    fede secondo il bilancio regolarmente approvato.» Without these conditions the article is silent (`none`).
    -/
def limitedPartnerRefunds (goodFaith approvedAccounts : Bool) : Option Bool :=
  if goodFaith && approvedAccounts then some false else none

/-- Months after which partners who do not manage get an account, for affairs that last over a year.
    [RD:1942:262 art. 2261] «i soci hanno diritto di avere il rendiconto dell'amministrazione al termine di ogni
    anno, salvo che il contratto stabilisca un termine diverso» -/
def accountEvery (agreedMonths : Option Nat) : Nat := agreedMonths.getD 12

/-! ## Management -/

inductive Management where
  | separate               -- each manager alone
  | joint                  -- all managers together
  | byMajority             -- by agreement, a majority
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2257] «Salvo diversa pattuizione, l'amministrazione della societa' spetta a ciascuno dei
    soci disgiuntamente dagli altri.» -/
def managementOf (agreed : Option Management) : Management := agreed.getD .separate

/-- Majority by parts in the profits, not by heads.
    [RD:1942:262 art. 2257] «La maggioranza dei soci, determinata secondo la parte attribuita a ciascun socio
    negli utili, decide sull'opposizione.» -/
def profitMajority (inFavour total : Nat) : Bool := decide (total < 2 * inFavour)

/-- Whether a manager may carry out an act. `opposed`: another manager objected before it was done.
    [RD:1942:262 art. 2257] «ciascun socio amministratore ha diritto di opporsi all'operazione che un altro
    voglia compiere, prima che sia compiuta»
    [RD:1942:262 art. 2258] «e' necessario il consenso di tutti i soci amministratori» «Se e' convenuto che per
    l'amministrazione o per determinati atti sia necessario il consenso della maggioranza, questa si determina a
    norma dell'ultimo comma dell'articolo precedente.» «i singoli amministratori non possono compiere da soli
    alcun atto, salvo che vi sia urgenza di evitare un danno alla societa'»
    `inFavour`: parts in the profits of the partners for the act; the rest of `total` counts as against it.
    `none`: on an exact half no majority decides on the opposition, and the text does not say what follows. -/
def mayAct (m : Management) (opposed allManagersConsent urgent : Bool) (inFavour total : Nat) : Option Bool :=
  match m with
  | .separate =>
    if opposed && total == 2 * inFavour then none else some (!opposed || profitMajority inFavour total)
  | .joint => some (allManagersConsent || urgent)
  | .byMajority => some (profitMajority inFavour total || urgent)

inductive Outcome where
  | effective | ineffective
  | mandateRules   -- the rules on the mandate decide, not this article
  | notAssessed
  deriving DecidableEq, Repr

/-- Removal of a manager by the partners.
    [RD:1942:262 art. 2259] «La revoca dell'amministratore nominato con il contratto sociale non ha effetto se
    non ricorre una giusta causa. L'amministratore nominato con atto separato e' revocabile secondo le norme sul
    mandato.» Besides, for just cause each partner may ask the court for it: [RD:1942:262 art. 2259] «puo' in
    ogni caso essere chiesta giudizialmente da ciascun socio». -/
def removal (namedInContract : Bool) (justCause : Finding) : Outcome :=
  if !namedInContract then .mandateRules
  else match justCause with
    | .established => .effective
    | .denied => .ineffective
    | .unassessed => .notAssessed

/-- Whether a clause may give the management to this partner; only the *accomandita* has a bar.
    [RD:1942:262 art. 2318] «L'amministrazione della societa' puo' essere conferita soltanto a soci
    accomandatari.» -/
def mayBeManager (k : Kind) (limitedPartner : Bool) : Bool := !(k == .limited && limitedPartner)

/-- Appointment of a manager of an *accomandita* (and removal of one appointed by a separate act). `capitalFor`,
    `capital`: capital subscribed by the limited partners who approve, and by all limited partners.
    [RD:1942:262 art. 2319] «Se l'atto costitutivo non dispone diversamente» «sono necessari il consenso dei
    soci accomandatari e l'approvazione di tanti soci accomandanti che rappresentino la maggioranza del capitale
    da essi sottoscritto» -/
def limitedAppointment (generalPartnersConsent : Bool) (capitalFor capital : Nat) (ownRule : Option Bool) : Bool :=
  ownRule.getD (generalPartnersConsent && decide (capital < 2 * capitalFor))

/-- Whether a limit on the powers of a representative counts against a third person.
    [RD:1942:262 art. 2298] «Le limitazioni non sono opponibili ai terzi, se non sono iscritte nel registro
    delle imprese o se non si prova che i terzi ne hanno avuto conoscenza.» «salve le limitazioni che risultano
    dall'atto costitutivo o dalla procura»
    [RD:1942:262 art. 2297] «non sono opponibili ai terzi, a meno che si provi che questi ne erano a conoscenza»
    Reading adopted: registration or knowledge is enough, as art. 2300 says of changes of the deed; taken word by
    word, the "or" of art. 2298 would ask for both, and registration alone would be of no use. Not for the simple
    partnership, for which art. 2266 refers to the rules on powers of attorney. -/
def limitOpposable (companyRegistered limitRegistered known : Bool) : Bool :=
  known || (companyRegistered && limitRegistered)

/-! ## Liability for the debts of the company -/

/-- A partner, as seen by one creditor of the company. -/
structure Partner where
  /-- *Accomandante*; only in an *accomandita*. -/
  limitedPartner : Bool
  /-- Acted in the name and on behalf of the company. -/
  acted : Bool
  /-- The contract limits or excludes this partner's liability. -/
  pact : Bool
  /-- The pact was made known by suitable means, or the creditor knew of it. -/
  pactKnown : Bool
  /-- A limited partner who allows the own name in the firm name. -/
  nameInFirm : Bool
  /-- A limited partner who manages, or negotiates or concludes business in the name of the company. Work under the
      direction of the managers, and advice, consent and inspection that the deed allows, are not meant:
      [RD:1942:262 art. 2320] «possono tuttavia prestare la loro opera sotto la direzione degli amministratori». -/
  interferes : Bool
  /-- With a special power of attorney for single affairs. -/
  specialProxy : Bool
  /-- Took part in the operations of the company. -/
  tookPart : Bool

inductive Liability where
  | personal     -- with the own assets, jointly with the others
  | asAgreed     -- as the pact says
  | upToQuota    -- limited to the quota contributed
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2267] «rispondono inoltre personalmente e solidalmente i soci che hanno agito in nome e
    per conto della societa' e, salvo patto contrario, gli altri soci. Il patto deve essere portato a conoscenza
    dei terzi con mezzi idonei; in mancanza, la limitazione della responsabilita' o l'esclusione della
    solidarieta' non e' opponibile a coloro che non ne hanno avuto conoscenza.»
    [RD:1942:262 art. 2291] «tutti i soci rispondono solidalmente e illimitatamente per le obbligazioni sociali.
    Il patto contrario non ha effetto nei confronti dei terzi.» This holds before registration too:
    [RD:1942:262 art. 2297] «ferma restando la responsabilita' illimitata e solidale di tutti i soci»
    [RD:1942:262 art. 2313] «i soci accomandanti rispondono limitatamente alla quota conferita»
    [RD:1942:262 art. 2314] «L'accomandante, il quale consente che il suo nome sia compreso nella ragione
    sociale, risponde di fronte ai terzi illimitatamente e solidalmente»
    [RD:1942:262 art. 2320] «non possono compiere atti di amministrazione, ne' trattare o concludere affari in
    nome della societa', se non in forza di procura speciale per singoli affari» «assume responsabilita'
    illimitata e solidale verso i terzi per tutte le obbligazioni sociali»
    [RD:1942:262 art. 2317] «i soci accomandanti rispondono limitatamente alla loro quota, salvo che abbiano
    partecipato alle operazioni sociali»
    Reading adopted: in art. 2320 the special power excuses acts of management as well as single affairs, since
    the exception follows both after a comma; one could also refer it to the affairs only. -/
def liability (k : Kind) (registered : Bool) (p : Partner) : Liability :=
  match k with
  | .simple => if p.acted || !p.pact || !p.pactKnown then .personal else .asAgreed
  | .general => .personal
  | .limited =>
    if !p.limitedPartner || p.nameInFirm || (p.interferes && !p.specialProxy) || (!registered && p.tookPart)
    then .personal else .upToQuota

/-- No clause limits the liability to third persons in a *società in nome collettivo*. -/
theorem general_pact_without_effect (r : Bool) (p : Partner) : liability .general r p = .personal := rfl

/-- A limited partner keeps the limit exactly under these conditions. -/
theorem limited_partner_protected_iff (r : Bool) (p : Partner) :
    liability .limited r p = .upToQuota ↔
      p.limitedPartner = true ∧ p.nameInFirm = false ∧ (p.interferes = true → p.specialProxy = true) ∧
      (r = false → p.tookPart = false) := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := p
  cases r <;> cases a <;> cases e <;> cases f <;> cases g <;> cases h <;> simp [liability]

/-- Registration never makes the position of a partner worse. -/
theorem registration_never_harms (k : Kind) (p : Partner) (h : liability k true p = .personal) :
    liability k false p = .personal := by
  cases k <;> simp_all [liability]

/-- Whether a creditor of the company may collect from a partner who is liable; `exhausted`: the assets of the
    company have been enforced against; `namesAssets`: the partner names assets on which the creditor can easily
    be paid.
    [RD:1942:262 art. 2268] «puo' domandare, anche se la societa' e' in liquidazione, la preventiva escussione
    del patrimonio sociale, indicando i beni sui quali il creditore possa agevolmente soddisfarsi»
    [RD:1942:262 art. 2304] «non possono pretendere il pagamento dai singoli soci, se non dopo l'escussione del
    patrimonio sociale»
    [RD:1942:262 art. 2297] «Fino a quando la societa' non e' iscritta nel registro delle imprese, i rapporti
    tra la societa' e i terzi» «sono regolati dalle disposizioni relative alla societa' semplice» -/
def mayCollect (k : Kind) (registered exhausted namesAssets : Bool) : Bool :=
  exhausted || ((k == .simple || !registered) && !namesAssets)

/-- Whether a partner answers for a debt that arose on `debt`; `joined`: day of entry, `left`: day of exit.
    [RD:1942:262 art. 2269] «risponde con gli altri soci per le obbligazioni sociali anteriori all'acquisto
    della qualita' di socio»
    [RD:1942:262 art. 2290] «sono responsabili verso i terzi per le obbligazioni sociali fino al giorno in cui
    si verifica lo scioglimento. Lo scioglimento deve essere portato a conoscenza dei terzi con mezzi idonei; in
    mancanza non e' opponibile ai terzi che lo hanno senza colpa ignorato.» So the day of entry does not matter.
    -/
def answersFor (debt : Date) (left : Option Date) (exitPublished creditorUnaware : Bool) : Bool :=
  match left with
  | none => true
  | some d => decide (debt ≤ d) || (!exitPublished && creditorUnaware)

/-- Making the exit known ends the liability for every later debt, and for no earlier one. -/
theorem published_exit (debt left : Date) (u : Bool) :
    answersFor debt (some left) true u = true ↔ debt ≤ left := by simp [answersFor]

/-- What a creditor unpaid after the liquidation of an *accomandita* may still ask from a limited partner.
    [RD:1942:262 art. 2324] «Salvo il diritto previsto dal secondo comma dell'art. 2312 nei confronti degli
    accomandatari e dei liquidatori» «anche nei confronti degli accomandanti, limitatamente alla quota di
    liquidazione»
    [RD:1942:262 art. 2312] «possono far valere i loro crediti nei confronti dei soci e, se il mancato pagamento
    e' dipeso da colpa dei liquidatori, anche nei confronti di questi» -/
def claimAfterLiquidation (unpaid : NatCents) (limitedShare : Option NatCents) : NatCents :=
  match limitedShare with
  | some received => min unpaid received
  | none => unpaid

/-! ## Competition by a partner -/

/-- Whether a partner may compete, alone, for others, or as partner with unlimited liability of a competitor.
    `knownBefore`: the activity existed before the contract and the others knew it, so consent is presumed.
    [RD:1942:262 art. 2301] «Il socio non puo', senza il consenso degli altri soci, esercitare per conto proprio
    o altrui un'attivita' concorrente con quella della societa', ne' partecipare come socio illimitatamente
    responsabile ad altra societa' concorrente. Il consenso si presume, se l'esercizio dell'attivita' o la
    partecipazione ad altra societa' preesisteva al contratto sociale, e gli altri soci ne erano a conoscenza.»
    «la societa' ha diritto al risarcimento del danno, salva l'applicazione dell'art. 2286»
    [RD:1942:262 art. 2318] «I soci accomandatari hanno i diritti e gli obblighi dei soci della societa' in nome
    collettivo.»
    `none`: the simple partnership has no such rule, and for the limited partner the text only says
    [RD:1942:262 art. 2315] «in quanto siano compatibili con le norme seguenti».
    [RD:1942:262 art. 2293] «in quanto queste non dispongano, dalle norme del capo precedente» goes the other
    way: it does not extend this article to the simple partnership. -/
def mayCompete (k : Kind) (limitedPartner consent knownBefore : Bool) : Option Bool :=
  match k with
  | .simple => none
  | .general => some (consent || knownBefore)
  | .limited => if limitedPartner then none else some (consent || knownBefore)

/-! ## Duration and dissolution -/

inductive Duration where
  | fixed          -- until a day or for a number of years
  | indefinite
  | lifeOfPartner  -- for the whole life of one partner
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2273] «La societa' e' tacitamente prorogata a tempo indeterminato quando, decorso il tempo
    per cui fu contratta, i soci continuano a compiere le operazioni sociali.» -/
def durationNow (agreed : Duration) (termOver continued : Bool) : Duration :=
  if agreed == .fixed && termOver && continued then .indefinite else agreed

inductive Event where
  | termOver | objectReachedOrImpossible | allPartnersWish | contractualCause | controlledLiquidation
  /-- One partner is left; `restored`: a second one came in within six months. -/
  | onePartnerLeft (restored : Bool)
  | authorityOrder | judicialLiquidation
  /-- Only limited, or only unlimited, partners are left; `restored` as above. -/
  | oneClassLeft (restored : Bool)
  deriving DecidableEq, Repr

/-- Whether an event dissolves the company.
    [RD:1942:262 art. 2272] «1) per il decorso del termine; 2) per il conseguimento dell'oggetto sociale o per
    la sopravvenuta impossibilita' di conseguirlo; 3) per la volonta' di tutti i soci; 4) quando viene a mancare
    la pluralita' dei soci, se nel termine di sei mesi questa non e' ricostituita; 5) per le altre cause
    previste dal contratto sociale. 5-bis) per l'apertura della procedura di liquidazione controllata.»
    [RD:1942:262 art. 2308] «oltre che per le cause indicate dall'articolo 2272, per provvedimento
    dell'autorita' governativa nei casi stabiliti dalla legge e per l'apertura della procedura di liquidazione
    giudiziale»
    [RD:1942:262 art. 2323] «quando rimangono soltanto soci accomandanti o soci accomandatari, sempreche' nel
    termine di sei mesi non sia stato sostituito il socio che e' venuto meno» -/
def dissolves (k : Kind) : Event → Bool
  | .termOver | .objectReachedOrImpossible | .allPartnersWish | .contractualCause | .controlledLiquidation => true
  | .onePartnerLeft restored => !restored
  | .authorityOrder | .judicialLiquidation => k != .simple
  | .oneClassLeft restored => k == .limited && !restored

/-- Last day to bring in the missing partner. -/
def restoreBy (lost : Date) : Date := plainExpiry lost (.months 6)

/-- Every cause of the simpler type is one of the more complex type. -/
theorem causes_grow (e : Event) :
    (dissolves .simple e = true → dissolves .general e = true) ∧
    (dissolves .general e = true → dissolves .limited e = true) := by
  cases e <;> simp [dissolves]

/-! ## A partner leaves -/

/-- Death of a partner. The survivors choose among three ways. -/
inductive AfterDeath where
  | payHeirs | dissolve | continueWithHeirs
  deriving DecidableEq, Repr

/-- Whether a way is open to the survivors. `none`: the contract has a clause of its own, which decides; or the
    partner was a limited one, whose quota passes on by itself.
    [RD:1942:262 art. 2284] «Salvo contraria disposizione del contratto sociale, in caso di morte di uno dei
    soci, gli altri devono liquidare la quota agli eredi, a meno che preferiscano sciogliere la societa', ovvero
    continuarla con gli eredi stessi e questi vi acconsentano.»
    [RD:1942:262 art. 2322] «La quota di partecipazione del socio accomandante e' trasmissibile per causa di
    morte.» -/
def afterDeath (ownClause limitedPartner heirsConsent : Bool) (way : AfterDeath) : Option Bool :=
  if ownClause || limitedPartner then none
  else some (way != .continueWithHeirs || heirsConsent)

/-- Whether a withdrawal is effective on `effect`; `contractCase`: a case the contract provides for.
    [RD:1942:262 art. 2285] «Ogni socio puo' recedere dalla societa' quando questa e' contratta a tempo
    indeterminato o per tutta la vita di uno dei soci. Puo' inoltre recedere nei casi previsti nel contratto
    sociale ovvero quando sussiste una giusta causa. Nei casi previsti nel primo comma il recesso deve essere
    comunicato agli altri soci con un preavviso di almeno tre mesi.»
    [RD:1942:262 art. 2307] «In caso di proroga tacita ciascun socio puo' sempre recedere dalla societa', dando
    preavviso a norma dell'art. 2285» The article does not say whether a clause may exclude the withdrawal or
    change the notice, nor from how many years a fixed term counts as one for life. `none`: just cause is not
    yet assessed. -/
def withdrawalEffective (d : Duration) (contractCase : Bool) (justCause : Finding)
    (communicated effect : Date) : Option Bool :=
  if contractCase || (d != .fixed && decide (communicated.addMonths 3 ≤ effect)) then some true
  else justCause.decide true false

/-- In a company for a fixed term, without a clause, only just cause lets a partner go, however long the notice;
    once the term is over and the business goes on, three months of notice are enough. -/
theorem fixed_term_binds (j : Finding) (c e : Date) :
    withdrawalEffective .fixed false j c e = j.decide true false ∧
    (c.addMonths 3 ≤ e → withdrawalEffective (durationNow .fixed true true) false j c e = some true) := by
  refine ⟨by simp [withdrawalEffective], fun h => ?_⟩
  simp [withdrawalEffective, durationNow, h]

inductive Ground where
  | seriousBreach (serious : Finding)
  | legalIncapacity          -- interdizione, inabilitazione
  | convictionWithBan        -- a penalty that entails a ban from public office
  | unfitForWorkContributed
  | lentThingPerished (faultOfManagers : Bool)
  | thingPerishedBeforeTransfer
  | insolvencyProceedings    -- judicial or controlled liquidation of the partner
  | creditorObtainedQuota    -- art. 2270
  | interferenceOfLimitedPartner
  /-- A ground that only the contract names. -/
  | contractual
  deriving DecidableEq, Repr

/-- Whether the partners may exclude for this ground. `none`: breach not assessed, or a ground the articles do
    not name; they do not say whether the contract may add any.
    [RD:1942:262 art. 2286] «per gravi inadempienze delle obbligazioni che derivano dalla legge o dal contratto
    sociale, nonche' per l'interdizione, l'inabilitazione del socio o per la sua condanna ad una pena che
    importa l'interdizione, anche temporanea, dai pubblici uffici» «per la sopravvenuta inidoneita' a svolgere
    l'opera conferita o per il perimento della cosa dovuto a causa non imputabile agli amministratori» «se
    questa e' perita prima che la proprieta' sia acquistata alla societa'»
    [RD:1942:262 art. 2320] «puo' essere escluso a norma dell'art. 2286» -/
def Ground.allows : Ground → Option Bool
  | .seriousBreach s => s.decide true false
  | .lentThingPerished f => some (!f)
  | .contractual => none
  | _ => some true

/-- Exclusion that needs no decision.
    [RD:1942:262 art. 2288] «E' escluso di diritto il socio nei confronti del quale e' stata aperta o al quale
    e' stata estesa la procedura di liquidazione giudiziale o di liquidazione controllata.» «Parimenti e'
    escluso di diritto il socio nei cui confronti un suo creditore particolare abbia ottenuto la liquidazione
    della quota a norma dell'art. 2270.» -/
def Ground.automatic : Ground → Bool
  | .insolvencyProceedings | .creditorObtainedQuota => true
  | _ => false

/-- Whether the partners themselves can decide the exclusion; `votes`: partners in favour, by heads.
    [RD:1942:262 art. 2287] «L'esclusione e' deliberata dalla maggioranza dei soci, non computandosi nel numero
    di questi il socio da escludere» «Se la societa' si compone di due soci, l'esclusione di uno di essi e'
    pronunciata dal tribunale, su domanda dell'altro.» -/
def excludedByVote (members votes : Nat) : Bool := decide (3 ≤ members) && decide (members - 1 < 2 * votes)

/-- With three partners the two others must agree, and one alone never decides. -/
theorem one_vote_never_excludes (members votes : Nat) (h : excludedByVote members votes = true) : 2 ≤ votes := by
  simp only [excludedByVote, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- First day on which an exclusion has effect, and last day to oppose it before the court.
    [RD:1942:262 art. 2287] «ha effetto decorsi trenta giorni dalla data della comunicazione al socio escluso.
    Entro questo termine il socio escluso puo' fare opposizione davanti al tribunale, il quale puo' sospendere
    l'esecuzione.» -/
def exclusionEffect (communicated : Date) : Date := communicated.addDays 31
def opposeBy (communicated : Date) : Date := plainExpiry communicated (.days 30)

/-- Last day to pay the partner who left, or the heirs, the value of the quota in money; three months when a
    creditor of the partner asked for it, unless the dissolution of the company is decided.
    [RD:1942:262 art. 2289] «hanno diritto soltanto ad una somma di danaro che rappresenti il valore della
    quota. La liquidazione della quota e' fatta in base alla situazione patrimoniale della societa' nel giorno
    in cui si verifica lo scioglimento.» «Salvo quanto e' disposto nell'art. 2270, il pagamento della quota
    spettante al socio deve essere fatto entro sei mesi dal giorno in cui si verifica lo scioglimento del
    rapporto.»
    [RD:1942:262 art. 2270] «La quota deve essere liquidata entro tre mesi dalla domanda, salvo che sia
    deliberato lo scioglimento della societa'.» The articles do not say whether a clause may set another value
    or term. -/
def payQuotaBy (askedByCreditor : Bool) (from' : Date) : Date :=
  civilExpiry from' (.months (if askedByCreditor then 3 else 6))

/-- Whether a creditor of the partner, not of the company, can have the quota paid out while the company lasts.
    [RD:1942:262 art. 2270] «Se gli altri beni del debitore sono insufficienti a soddisfare i suoi crediti, il
    creditore particolare del socio puo' inoltre chiedere in ogni tempo la liquidazione della quota del suo
    debitore.»
    [RD:1942:262 art. 2305] «finche' dura la societa', non puo' chiedere la liquidazione della quota del socio
    debitore»
    [RD:1942:262 art. 2307] «il creditore particolare del socio puo' chiedere la liquidazione della quota del
    suo debitore a norma dell'art. 2270». For a registered *nome collettivo* or *accomandita*. -/
def creditorTakesQuota (k : Kind) (tacitlyExtended otherAssetsInsufficient : Bool) : Bool :=
  (k == .simple || tacitlyExtended) && otherAssetsInsufficient

/-- An express extension protects the company better than a tacit one: against it the creditor has only an
    opposition of three months (if it is upheld, the company must pay out the quota). [RD:1942:262 art. 2307] «entro tre mesi dalla iscrizione della deliberazione di
    proroga nel registro delle imprese» -/
def opposeExtensionBy (registered : Date) : Date := plainExpiry registered (.months 3)

theorem quota_safe_until_tacit_extension (k : Kind) (h : k ≠ .simple) (i : Bool) :
    creditorTakesQuota k false i = false ∧ creditorTakesQuota k true true = true := by
  cases k <;> simp_all [creditorTakesQuota]

/-! ## Reduction of capital and liquidation -/

/-- Whether a reduction of capital by refund or release of the partners may be carried out.
    [RD:1942:262 art. 2306] «puo' essere eseguita soltanto dopo tre mesi dal giorno della iscrizione nel
    registro delle imprese, purche' entro questo termine nessun creditore sociale anteriore all'iscrizione abbia
    fatto opposizione. Il tribunale, nonostante l'opposizione, puo' disporre che l'esecuzione abbia luogo,
    previa prestazione da parte della societa' di un'idonea garanzia.» -/
def reductionExecutable (registered today : Date) (opposed courtAllowsWithGuarantee : Bool) : Bool :=
  decide (registered.addMonths 3 < today) && (!opposed || courtAllowsWithGuarantee)

/-- [RD:1942:262 art. 2275] «Se il contratto non prevede il modo di liquidare il patrimonio sociale e i soci non
    sono d'accordo nel determinarlo, la liquidazione e' fatta da uno o piu' liquidatori, nominati con il
    consenso di tutti i soci o, in caso di disaccordo, dal presidente del tribunale.» -/
inductive LiquidationBy where
  | contract | agreement | liquidatorsOfAll | liquidatorsOfCourt
  deriving DecidableEq, Repr

def liquidationBy (clause agreedWay agreedLiquidators : Bool) : LiquidationBy :=
  if clause then .contract else if agreedWay then .agreement
  else if agreedLiquidators then .liquidatorsOfAll else .liquidatorsOfCourt

/-- What one partner gets at the end; `own`: the own contribution, `weight / total`: the part in the profits.
    Rounded down.
    [RD:1942:262 art. 2280] «I liquidatori non possono ripartire tra i soci, neppure parzialmente, i beni
    sociali, finche' non siano pagati i creditori della societa' o non siano accantonate le somme necessarie per
    pagarli.»
    [RD:1942:262 art. 2282] «Estinti i debiti sociali, l'attivo residuo e' destinato al rimborso dei
    conferimenti. L'eventuale eccedenza e' ripartita tra i soci in proporzione della parte di ciascuno nei
    guadagni.»
    `none`: the assets do not cover debts and contributions; the article does not say how the lack is shared. -/
def finalShare (assets debts contributions own : NatCents) (weight total : Nat) : Option NatCents :=
  if debts + contributions ≤ assets then
    some (own + (assets - debts - contributions) * weight / total)
  else none

/-- Two partners never get more than what is left after the debts. -/
theorem final_shares_covered (assets debts a b : NatCents) (v w x y : Nat) (hw : 0 < v + w)
    (hx : finalShare assets debts (a + b) a v (v + w) = some x)
    (hy : finalShare assets debts (a + b) b w (v + w) = some y) : debts + x + y ≤ assets := by
  unfold finalShare at hx hy
  split at hx
  · rename_i h
    simp only [h, ite_true] at hy
    simp only [Option.some.injEq] at hx hy
    subst hx hy
    generalize he : assets - debts - (a + b) = e
    have h1 := Nat.div_mul_le_self (e * v) (v + w)
    have h2 := Nat.div_mul_le_self (e * w) (v + w)
    have h3 : (e * v / (v + w) + e * w / (v + w)) * (v + w) ≤ e * (v + w) := by
      rw [Nat.add_mul, Nat.mul_add e v w]; exact Nat.add_le_add h1 h2
    have h4 := Nat.le_of_mul_le_mul_right h3 hw
    simp only [NatCents] at *
    omega
  · simp at hx

/-- Last day to challenge the final accounts and the plan of distribution; after it they are approved.
    [RD:1942:262 art. 2311] «s'intendono approvati se non sono stati impugnati nel termine di due mesi dalla
    comunicazione» -/
def challengeAccountsBy (communicated : Date) : Date := plainExpiry communicated (.months 2)

end ItalianLaw.Business.Partnerships
