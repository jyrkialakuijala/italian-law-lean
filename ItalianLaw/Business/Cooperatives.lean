import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Civil.ContractForm

/-!
# Cooperatives and their working members

Form, number of members, shares, votes, prevalence of the dealings with members, dividends and reserves, transfer,
withdrawal and exclusion (artt. 2511-2548 of the Civil Code), and the pay of working members (L. 142/2001).

    COVERS RD:1942:262 2511-2548
    COVERS L:2001:142 1-7
    LEFT OUT RD:1942:262 2511, 2517, 2520: definition, other mutual bodies, and relation to special laws
    LEFT OUT RD:1942:262 2523, 2524: deposit and registration, and capital that varies without a change of the deed
    LEFT OUT RD:1942:262 2529, 2545-ter: purchase of own shares, and order in which reserves cover losses
    LEFT OUT RD:1942:262 2541, 2543, 2544: meetings of holders of instruments, body of control and other systems of administration
    LEFT OUT RD:1942:262 2545, 2545-bis: yearly report and inspection of the books
    LEFT OUT RD:1942:262 2545-novies, 2545-duodecies: refer to the rules on companies for changes, mergers and dissolution
    LEFT OUT RD:1942:262 2545-terdecies, 2545-quaterdecies, 2545-quindecies: insolvency and supervision
    LEFT OUT RD:1942:262 2545-sexdecies, 2545-septiesdecies, 2545-duodevicies: measures of the supervising authority
    LEFT OUT RD:1942:262 2546, 2547: mutual insurance companies; only the votes of supporting members are used
    LEFT OUT L:2001:142 1, 4, 7: description of the working member, contributions, and delegation to the Government

General law: for what this title does not say the rules on the s.p.a. apply, or on the s.r.l. if the deed says so
(`mayUseSrlRules`): `Business/Companies.lean`, `Business/Meetings.lean`. For the dismissal of a working member who also
loses membership `reinstatementArticleApplies` comes before `Labour/Dismissal.lean`.
-/

namespace ItalianLaw.Business.Cooperatives

open ItalianLaw.Core
open ItalianLaw.Civil.ContractForm (Form anyGround)

/-! ## Foundation -/

/-- Whether the deed has the form required. [RD:1942:262 art. 2521] «La societa' deve costituirsi per atto pubblico.»
    What nullity means for a registered company is in art. 2332, to which art. 2523 refers. -/
def formMet (f : Form) : Bool := f = .publicDeed

/-- Whether the deed may choose the rules of the s.r.l.
    [RD:1942:262 art. 2519] «nelle cooperative con un numero di soci cooperatori inferiore a venti ovvero con un attivo dello
    stato patrimoniale non superiore ad un milione di euro» -/
def mayUseSrlRules (members : Nat) (assets : NatCents) : Bool := decide (members < 20) || decide (assets ≤ euros 1000000)

/-- Whether the members are enough to found a cooperative. `allNaturalPersons`: for farming, simple partnerships count too.
    [RD:1942:262 art. 2522] «Per costituire una societa' cooperativa e' necessario che i soci siano almeno nove. Puo' essere
    costituita una societa' cooperativa da almeno tre soci quando i medesimi sono persone fisiche e la societa' adotta le norme
    della societa' a responsabilita' limitata; nel caso di attivita' agricola possono essere soci anche le societa' semplici.»
    Not modelled: other numbers set by law for particular kinds of cooperative, and finance companies, which by a note to the
    article may join a cooperative [RD:1942:262 art. 2522] «In deroga a quanto previsto dall'articolo 2522» although it was
    founded by fewer than nine. -/
def enoughMembers (members : Nat) (allNaturalPersons srlRules : Bool) : Bool :=
  decide (9 ≤ members) || (decide (3 ≤ members) && allNaturalPersons && srlRules)

/-- A cooperative of three to eight natural persons needs the rules of the s.r.l., and may always choose them. -/
theorem small_cooperative (members : Nat) (srl : Bool) (assets : NatCents) (h : 3 ≤ members) (k : members < 9) :
    (enoughMembers members true srl = true ↔ srl = true) ∧ mayUseSrlRules members assets = true := by
  have a : ¬ 9 ≤ members := by omega
  have b : members < 20 := by omega
  simp [enoughMembers, mayUseSrlRules, h, a, b]

/-- Last day to come back to the least number, before the company is dissolved.
    [RD:1942:262 art. 2522] «esso deve essere integrato nel termine massimo di un anno, trascorso il quale la societa' si scioglie
    e deve essere posta in liquidazione» -/
def restoreNumberBy (fellBelow : Date) : Date := plainExpiry fellBelow (.years 1)

/-- Whether the name is lawful. [RD:1942:262 art. 2515] «deve contenere l'indicazione di societa' cooperativa. L'indicazione di
    cooperativa non puo' essere usata da societa' che non hanno scopo mutualistico.» -/
def nameLawful (mutualPurpose saysCooperative : Bool) : Bool := mutualPurpose == saysCooperative

/-- Whether internal rules made by the directors bind: they need the approval of the meeting unless they are part of the deed.
    [RD:1942:262 art. 2521] «I regolamenti, quando non costituiscono parte integrante dell'atto costitutivo, sono predisposti
    dagli amministratori e approvati dall'assemblea con le maggioranze previste per le assemblee straordinarie.»
    They must also respect [RD:1942:262 art. 2516] «il principio di parita' di trattamento». -/
def rulesAdopted (partOfDeed approvedByExtraordinaryMajority : Bool) : Bool :=
  partOfDeed || approvedByExtraordinaryMajority

/-- Who answers for the debts of the company: never the members.
    [RD:1942:262 art. 2518] «per le obbligazioni sociali risponde soltanto la societa' con il suo patrimonio» -/
def memberAnswersForDebts : Bool := false

/-! ## Shares -/

/-- Whether the nominal value of one share (`isShare`) or quota is allowed.
    [RD:1942:262 art. 2525] «Il valore nominale di ciascuna azione o quota non puo' essere inferiore a venticinque euro ne' per le
    azioni superiore a cinquecento euro.» -/
def nominalValueLawful (isShare : Bool) (value : NatCents) : Bool :=
  decide (euros 25 ≤ value) && (!isShare || decide (value ≤ euros 500))

/-- Greatest holding of one member, in cents; `none`: no limit. `raised`: the deed raises it to the two per cent.
    `exempt`: contribution in kind or of credits, reserves or rebates assigned, member who is not a natural person,
    holder of instruments with rights of administration.
    [RD:1942:262 art. 2525] «Ove la legge non preveda diversamente, nelle societa' cooperative nessun socio puo' avere una quota
    superiore a centomila euro, ne' tante azioni il cui valore nominale superi tale somma. L'atto costitutivo, nelle societa'
    cooperative con piu' di cinquecento soci, puo' elevare il limite previsto nel precedente comma sino al due per cento del
    capitale sociale.»
    [RD:1942:262 art. 2525] «I limiti di cui ai commi precedenti non si applicano nel caso di conferimenti di beni in natura o di
    crediti, nei casi previsti dagli articoli 2545-quinquies e 2545-sexies, e con riferimento ai soci diversi dalle persone
    fisiche ed ai sottoscrittori degli strumenti finanziari dotati di diritti di amministrazione.» -/
def holdingLimit (exempt raised : Bool) (members : Nat) (capital : NatCents) : Option NatCents :=
  if exempt then none
  else if raised && decide (500 < members) then some (max (euros 100000) (capital * 2 / 100))
  else some (euros 100000)

/-- Up to 500 members the deed cannot raise the limit. -/
theorem no_raise_up_to_500 (members : Nat) (h : members ≤ 500) (r : Bool) (c : NatCents) :
    holdingLimit false r members c = some (euros 100000) := by
  have : ¬ 500 < members := by omega
  simp [holdingLimit, this]

/-! ## Prevalence of the dealings with members -/

/-- One kind of dealing: the part done with members and the whole. -/
structure Dealing where
  withMembers : Nat
  total : Nat
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 2513] «i ricavi dalle vendite dei beni e dalle prestazioni di servizi verso i soci sono superiori al cinquanta
    per cento», «il costo del lavoro dei soci e' superiore al cinquanta per cento»
    [RD:1942:262 art. 2513] «Nelle cooperative agricole la condizione di prevalenza sussiste quando la quantita' o il valore dei
    prodotti conferiti dai soci e' superiore al cinquanta per cento della quantita' o del valore totale dei prodotti.» -/
def Dealing.prevails (d : Dealing) : Bool := decide (d.total < 2 * d.withMembers)

/-- Whether dealings with members prevail in the year. With several kinds the average counts; the article does not say by
    what the percentages are weighted, so the answer is `none` unless all kinds are on the same side.
    [RD:1942:262 art. 2513] «Quando si realizzano contestualmente piu' tipi di scambio mutualistico, la condizione di prevalenza e'
    documentata facendo riferimento alla media ponderata delle percentuali delle lettere precedenti.» -/
def prevalence (ds : List Dealing) : Option Bool :=
  if ds = [] then none
  else if ds.all Dealing.prevails then some true
  else if ds.all (!·.prevails) then some false
  else none

/-- Exactly one half is not enough. -/
theorem half_is_not_prevalence (n : Nat) : prevalence [⟨n, 2 * n⟩] = some false := by
  simp [prevalence, Dealing.prevails]

/-- The four clauses of the statute of a cooperative with prevalent mutuality.
    [RD:1942:262 art. 2514] «il divieto di distribuire i dividendi in misura superiore all'interesse massimo dei buoni postali
    fruttiferi, aumentato di due punti e mezzo rispetto al capitale effettivamente versato», «il divieto di remunerare gli
    strumenti finanziari offerti in sottoscrizione ai soci cooperatori in misura superiore a due punti rispetto al limite massimo
    previsto per i dividendi», «il divieto di distribuire le riserve fra i soci cooperatori», «l'obbligo di devoluzione, in caso di
    scioglimento della societa', dell'intero patrimonio sociale, dedotto soltanto il capitale sociale e i dividendi eventualmente
    maturati, ai fondi mutualistici» -/
structure Clauses where
  dividendCap : Bool
  instrumentCap : Bool
  noReservesToMembers : Bool
  assetsToFunds : Bool
  deriving DecidableEq, Repr

def Clauses.complete (c : Clauses) : Bool :=
  c.dividendCap && c.instrumentCap && c.noReservesToMembers && c.assetsToFunds

/-- Greatest rates of a cooperative with prevalent mutuality, in basis points on the capital paid in, from the highest
    interest of postal savings bonds: for dividends, and for instruments offered to cooperating members. -/
def dividendRateCap (bondRate : BasisPoints) : BasisPoints := bondRate + 250
def instrumentRateCap (bondRate : BasisPoints) : BasisPoints := dividendRateCap bondRate + 200

/-- Whether the cooperative has prevalent mutuality after two years.
    [RD:1942:262 art. 2512] «Sono societa' cooperative a mutualita' prevalente», «Le societa' cooperative a mutualita' prevalente si
    iscrivono in un apposito albo»
    [RD:1942:262 art. 2545-octies] «La cooperativa perde la qualifica di cooperativa a mutualita' prevalente quando, per due esercizi
    consecutivi, non rispetti la condizione di prevalenza, di cui all'articolo 2513, ovvero quando modifichi le previsioni
    statutarie di cui all'articolo 2514.» For a cooperative that had the quality at the beginning. -/
def keepsQuality (statuteStillComplete prevailedEarlier prevailedLater : Bool) : Bool :=
  statuteStillComplete && (prevailedEarlier || prevailedLater)

/-- One bad year does no harm; one struck clause does at once. -/
theorem one_year_or_one_clause : keepsQuality true true false = true ∧ keepsQuality false true true = false := ⟨rfl, rfl⟩

/-! ## Profits and reserves -/

/-- Least part of the yearly net profit that goes to the legal reserve, rounded up.
    [RD:1942:262 art. 2545-quater] «Qualunque sia l'ammontare del fondo di riserva legale, deve essere a questo destinato almeno il
    trenta per cento degli utili netti annuali.» Another part goes to the mutual funds «nella misura e con le modalita' previste
    dalla legge». -/
def toLegalReserve (netProfit : NatCents) : NatCents := (netProfit * 30 + 99) / 100

/-- Whether dividends, purchases of own shares and assignments of divisible reserves are allowed by the state of the accounts.
    [RD:1942:262 art. 2545-quinquies] «se il rapporto tra il patrimonio netto e il complessivo indebitamento della societa' e'
    superiore ad un quarto. La condizione non si applica nei confronti dei possessori di strumenti finanziari.»
    [RD:1942:262 art. 2545-quinquies] «Le disposizioni dei commi secondo e terzo non si applicano alle cooperative con azioni quotate in
    mercati regolamentati.» -/
def mayDistribute (holderOfInstruments listed : Bool) (netAssets debts : NatCents) : Bool :=
  holderOfInstruments || listed || decide (debts < 4 * netAssets)

theorem a_quarter_is_not_enough (n : Nat) : mayDistribute false false n (4 * n) = false := by
  simp [mayDistribute]

/-- Greatest rise of the shares of members out of divisible reserves, if the deed authorizes it.
    [RD:1942:262 art. 2545-quinquies] «mediante aumento proporzionale delle quote sottoscritte e versate, o mediante l'emissione di nuove
    azioni, anche in deroga a quanto previsto dall'articolo 2525, nella misura massima complessiva del venti per cento del valore
    originario» -/
def riseFromReserves (originalValue : NatCents) : NatCents := originalValue * 20 / 100

/-- Whether a rule of the deed on rebates (*ristorni*) stands.
    [RD:1942:262 art. 2545-sexies] «L'atto costitutivo determina i criteri di ripartizione dei ristorni ai soci proporzionalmente alla
    quantita' e qualita' degli scambi mutualistici.» A key by capital held is not one of them. Rebates may also raise the shares of a member [RD:1942:262 art. 2545-sexies] «in deroga
    a quanto previsto dall'articolo 2525». -/
def rebateRuleStands (byQuantityAndQualityOfDealings : Bool) : Bool := byQuantityAndQualityOfDealings

/-! ## Votes, meetings, directors -/

/-- Whether a clause that gives a cooperating member this many votes stands. `integration`: members pursue the purpose by
    integrating their enterprises; votes may then follow the dealings, within a tenth of the votes for one and a third for all.
    [RD:1942:262 art. 2538] «Ciascun socio cooperatore ha un voto, qualunque sia il valore della quota o il numero delle azioni
    possedute.» «Ai soci cooperatori persone giuridiche l'atto costitutivo puo' attribuire piu' voti, ma non oltre cinque, in
    relazione all'ammontare della quota oppure al numero dei loro membri.»
    [RD:1942:262 art. 2538] «in modo che nessuno di essi possa esprimere piu' del decimo dei voti in ciascuna assemblea generale. In ogni
    caso, ad essi non puo' essere attribuito piu' di un terzo dei voti spettanti all'insieme dei soci presenti o rappresentati» -/
def votesStand (legalPerson integration : Bool) (votes allSuchVotes meetingVotes : Nat) : Bool :=
  votes == 1 || (legalPerson && decide (2 ≤ votes) && decide (votes ≤ 5)) ||
    (integration && decide (2 ≤ votes) && decide (10 * votes ≤ meetingVotes) && decide (3 * allSuchVotes ≤ meetingVotes))

/-- A natural person has one vote however much he holds, unless the members integrate their enterprises. -/
theorem one_head_one_vote (votes a m : Nat) : votesStand false false votes a m = true ↔ votes = 1 := by
  simp [votesStand]

/-- Whether a member may vote. [RD:1942:262 art. 2538] «hanno diritto di voto coloro che risultano iscritti da almeno novanta giorni nel
    libro dei soci» -/
def mayVote (entered meeting : Date) : Bool := decide (90 ≤ entered.daysBetween meeting)

/-- Greatest number of members whom one can represent, where the rules of the s.p.a. apply; `none`: this article sets no number.
    [RD:1942:262 art. 2539] «Nelle cooperative disciplinate dalle norme sulla societa' per azioni ciascun socio puo' rappresentare sino
    ad un massimo di dieci soci.» Cooperative people's banks: [RD:1942:262 art. 2539] «questo numero non e' inferiore a 10 e non e'
    superiore a 20» (`peoplesBank`, number of the
    statute; what counts if it is outside this range is not said, `none`).
    Not modelled: [RD:1942:262 art. 2539] «Il socio imprenditore individuale puo' farsi rappresentare nell'assemblea anche dal
    coniuge», and by near relatives who work in the enterprise. -/
def proxies (srlRules : Bool) (peoplesBank : Option Nat) : Option Nat :=
  if srlRules then none else match peoplesBank with
    | some n => if 10 ≤ n ∧ n ≤ 20 then some n else none
    | none => some 10

/-- Whether the deed must provide for separate meetings.
    [RD:1942:262 art. 2540] «quando la societa' cooperativa ha piu' di tremila soci e svolge la propria attivita' in piu' province
    ovvero se ha piu' di cinquecento soci e si realizzano piu' gestioni mutualistiche»
    [RD:1942:262 art. 2540] «Le disposizioni del presente articolo non si applicano alle societa' cooperative con azioni ammesse alla
    quotazione in mercati regolamentati.» -/
def separateMeetingsNeeded (listed : Bool) (members : Nat) (severalProvinces severalManagements : Bool) : Bool :=
  !listed && ((decide (3000 < members) && severalProvinces) || (decide (500 < members) && severalManagements))

/-- Whether the holders of financial instruments may have this part of the votes or of the directors.
    [RD:1942:262 art. 2526] «Ai possessori di strumenti finanziari non puo', in ogni caso, essere attribuito piu' di un terzo dei voti
    spettanti all'insieme dei soci presenti ovvero rappresentati in ciascuna assemblea generale.»
    [RD:1942:262 art. 2542] «ai possessori di strumenti finanziari non puo' essere attribuito il diritto di eleggere piu' di un terzo degli
    amministratori» -/
def instrumentHoldersPart (theirs all : Nat) : Bool := decide (3 * theirs ≤ all)

/-- Whether the board is lawful. `members`: cooperating members or persons named by member legal persons; `byOthers`: named by
    the State or public bodies under the deed.
    [RD:1942:262 art. 2542] «L'amministrazione della societa' e' affidata ad un organo collegiale formato da almeno tre soggetti.», «La
    maggioranza degli amministratori e' scelta tra i soci cooperatori ovvero tra le persone indicate dai soci cooperatori persone
    giuridiche.», «la nomina della maggioranza degli amministratori e' riservata all'assemblea»
    [RD:1942:262 art. 2542] «fatta eccezione per i primi amministratori che sono nominati nell'atto costitutivo e salvo quanto disposto
    nell'ultimo comma del presente articolo»
    Not modelled: the term of office of art. 2383, second paragraph, for cooperatives that may choose the rules of the s.r.l. -/
def boardLawful (directors members byOthers : Nat) : Bool :=
  decide (3 ≤ directors) && decide (directors < 2 * members) && decide (directors < 2 * (directors - byOthers))

/-- A cooperative cannot have a sole director. -/
theorem no_sole_director (m b : Nat) : boardLawful 1 m b = false := by simp [boardLawful]

/-- Whether supporting members of a mutual insurance company may have these votes.
    [RD:1942:262 art. 2548] «puo' attribuire a ciascuno dei soci sovventori piu' voti, ma non oltre cinque, in relazione all'ammontare del
    conferimento. I voti attribuiti ai soci sovventori, come tali, devono in ogni caso essere inferiori al numero dei voti spettanti
    ai soci assicurati.» -/
def supportersVotes (each all insured : Nat) : Bool := decide (each ≤ 5) && decide (all < insured)

/-! ## Entry and transfer -/

/-- Whether someone may be admitted as a new member. `criteriaNotDiscriminatory`: the rules of the deed are not
    discriminatory and fit the purpose.
    [RD:1942:262 art. 2527] «secondo criteri non discriminatori coerenti con lo scopo mutualistico e l'attivita' economica svolta. Non
    possono in ogni caso divenire soci quanti esercitano in proprio imprese in concorrenza con quella della cooperativa.» -/
def mayBeAdmitted (meetsRequirements competesOnOwnAccount : Bool) : Bool := meetsRequirements && !competesOnOwnAccount

/-- Whether the special category for training or insertion is lawful.
    [RD:1942:262 art. 2527] «I soci ammessi alla categoria speciale non possono in ogni caso superare un terzo del numero totale dei soci
    cooperatori. Al termine di un periodo comunque non superiore a cinque anni il nuovo socio e' ammesso a godere i diritti che
    spettano agli altri soci cooperatori.» -/
def specialCategoryLawful (special allMembers months : Nat) : Bool := decide (3 * special ≤ allMembers) && decide (months ≤ 60)

/-- Term of the directors to give reasons for a refusal, of the applicant to turn to the meeting, of the directors to answer a
    request of transfer, and of the member to go to court against their refusal, a denied withdrawal or his exclusion:
    always sixty days.
    [RD:1942:262 art. 2528] «deve entro sessanta giorni motivare la deliberazione di rigetto della domanda di ammissione», «puo' entro
    sessanta giorni dalla comunicazione del diniego chiedere che sull'istanza si pronunci l'assemblea»
    [RD:1942:262 art. 2530] «entro sessanta giorni dal ricevimento della richiesta», «il socio entro sessanta giorni dal ricevimento della
    comunicazione puo' proporre opposizione al tribunale»
    [RD:1942:262 art. 2532] «entro sessanta giorni dal ricevimento della comunicazione, puo' proporre opposizione innanzi il tribunale»
    [RD:1942:262 art. 2533] «nel termine di sessanta giorni dalla comunicazione» -/
def sixtyDays (from' : Date) : Date := plainExpiry from' (.days 60)

/-- Whether the transfer of a share has effect towards the company, where the deed does not forbid transfers (then see
    `withdrawalForBanFrom`). `answer`: of the directors, if given within the term.
    [RD:1942:262 art. 2530] «non possono essere cedute con effetto verso la societa', se la cessione non e' autorizzata dagli
    amministratori», «Decorso tale termine, il socio e' libero di trasferire la propria partecipazione e la societa' deve iscrivere nel
    libro dei soci l'acquirente che abbia i requisiti previsti per divenire socio.» -/
def transferEffective (answer : Option Bool) (requested today : Date) (buyerQualified : Bool) : Bool :=
  match answer with
  | some a => a
  | none => decide ((sixtyDays requested).toEpochDays < today.toEpochDays) && buyerQualified

/-- Reading adopted: the deed may ban transfers altogether, since the article gives the member who meets such a ban the right to leave.
    First day on which a member can withdraw because the deed bans transfers: after two years, with ninety days of notice.
    [RD:1942:262 art. 2530] «Qualora l'atto costitutivo vieti la cessione della quota o delle azioni il socio puo' recedere dalla societa'
    con preavviso di novanta giorni. Il diritto di recesso, in caso di divieto statutario di trasferimento della partecipazione,
    non puo' essere esercitato prima che siano decorsi due anni dall'ingresso del socio nella societa'.»
    The notice is counted from the day of the exercise, so the member is out ninety days later. -/
def withdrawalForBanFrom (entered : Date) : Date := plainExpiry entered (.years 2)
def outAfterBan (exercised : Date) : Date := plainExpiry exercised (.days 90)

/-! ## Withdrawal, exclusion, death -/

/-- Whether the withdrawal is allowed at all.
    [RD:1942:262 art. 2532] «Il socio cooperatore puo' recedere dalla societa' nei casi previsti dalla legge e dall'atto costitutivo. Il
    recesso non puo' essere parziale.» -/
def mayWithdraw (caseOfLaw caseOfDeed partialOnly : Bool) : Bool := (caseOfLaw || caseOfDeed) && !partialOnly

/-- Day on which the dealings with the company end; membership itself ends when the acceptance is communicated.
    [RD:1942:262 art. 2532] «Ove la legge o l'atto costitutivo non preveda diversamente, per i rapporti mutualistici tra socio e societa'
    il recesso ha effetto con la chiusura dell'esercizio in corso, se comunicato tre mesi prima, e, in caso contrario, con la
    chiusura dell'esercizio successivo.» -/
def dealingsEnd (otherRule : Option Date) (communicated yearEnd nextYearEnd : Date) : Date :=
  otherRule.getD
    (if (plainExpiry communicated (.months 3)).toEpochDays ≤ yearEnd.toEpochDays then yearEnd else nextYearEnd)

/-- One day decides a year. -/
theorem withdrawal_cliff :
    dealingsEnd none ⟨2027, 9, 30⟩ ⟨2027, 12, 31⟩ ⟨2028, 12, 31⟩ = ⟨2027, 12, 31⟩ ∧
    dealingsEnd none ⟨2027, 10, 1⟩ ⟨2027, 12, 31⟩ ⟨2028, 12, 31⟩ = ⟨2028, 12, 31⟩ := by decide

/-- Whether there is a ground of exclusion.
    [RD:1942:262 art. 2531] «Il socio che non esegue in tutto o in parte il pagamento delle quote o delle azioni sottoscritte puo', previa
    intimazione da parte degli amministratori, essere escluso»
    [RD:1942:262 art. 2533] «nei casi previsti dall'atto costitutivo», «per gravi inadempienze delle obbligazioni che derivano dalla legge,
    dal contratto sociale, dal regolamento o dal rapporto mutualistico», «per mancanza o perdita dei requisiti previsti per la
    partecipazione alla societa'», «nei casi previsti dall'articolo 2286», «nei casi previsti dell'articolo 2288, primo comma» -/
def exclusionGround (unpaidAfterWarning caseOfDeed graveBreach requirementsLost partnershipCases : Finding) : Option Bool :=
  anyGround [unpaidAfterWarning, caseOfDeed, graveBreach, requirementsLost, partnershipCases]

/-- Whether the right organ decides. [RD:1942:262 art. 2533] «L'esclusione deve essere deliberata dagli amministratori o, se l'atto
    costitutivo lo prevede, dall'assemblea.» -/
def rightOrgan (byMeeting deedNamesMeeting : Bool) : Bool := byMeeting == deedNamesMeeting

/-- Whether the dealings end with membership. [RD:1942:262 art. 2533] «Qualora l'atto costitutivo non preveda diversamente, lo scioglimento
    del rapporto sociale determina anche la risoluzione dei rapporti mutualistici pendenti.» -/
def dealingsFollow (otherRule : Option Bool) : Bool := otherRule.getD true

/-- Whether heirs take the place of the dead member instead of being paid.
    [RD:1942:262 art. 2534] «gli eredi hanno diritto alla liquidazione della quota o al rimborso delle azioni», «L'atto costitutivo puo'
    prevedere che gli eredi provvisti dei requisiti per l'ammissione alla societa' subentrino nella partecipazione del socio
    deceduto.», «debbono nominare un rappresentante comune, salvo che la quota sia divisibile e la societa' consenta la divisione» -/
def heirsEnter (deedAllows meetRequirements : Bool) : Bool := deedAllows && meetRequirements

/-- Last day to pay the member who left, from the approval of the accounts of that year; for the part that came from reserves or
    rebates the deed may allow instalments.
    [RD:1942:262 art. 2535] «Il pagamento deve essere fatto entro centottanta giorni dall'approvazione. L'atto costitutivo puo' prevedere
    che, per la frazione della quota o le azioni assegnate al socio», «possa essere corrisposto in piu' rate entro un termine massimo
    di cinque anni»
    Reading adopted: the five years run from the approval too, like the term of the sentence before; the text does not name
    their first day. -/
def payBy (fromReservesOrRebates deedAllowsInstalments : Bool) (approved : Date) : Date :=
  if fromReservesOrRebates && deedAllowsInstalments then civilExpiry approved (.years 5) else civilExpiry approved (.days 180)

/-- Whether the premium is part of the sum. [RD:1942:262 art. 2535] «Salvo diversa disposizione, la liquidazione comprende anche il
    rimborso del soprapprezzo, ove versato, qualora sussista nel patrimonio della societa' e non sia stato destinato ad aumento
    gratuito del capitale» -/
def premiumRepaid (otherRule : Option Bool) (paid stillThere usedForCapital : Bool) : Bool :=
  otherRule.getD (paid && stillThere && !usedForCapital)

/-- What a former member, or the heirs, still owe the company: contributions not paid, and, if insolvency shows within the year,
    what they were paid out.
    [RD:1942:262 art. 2536] «per il pagamento dei conferimenti non versati, per un anno dal giorno in cui il recesso, la esclusione o la
    cessione della quota si e' verificata. Se entro un anno dallo scioglimento del rapporto associativo si manifesta l'insolvenza
    della societa', il socio uscente e' obbligato verso questa nei limiti di quanto ricevuto» -/
def formerMemberOwes (unpaid paidOut : NatCents) (claimWithinYear insolvencyWithinYear : Bool) : NatCents :=
  (if claimWithinYear then unpaid else 0) + (if insolvencyWithinYear then paidOut else 0)

/-- Whether a private creditor of a member may seize his share. [RD:1942:262 art. 2537] «finche' dura la societa', non puo' agire
    esecutivamente sulla quota e sulle azioni del medesimo» -/
def mayBeSeized (companyLasts : Bool) : Bool := !companyLasts

/-! ## Transformation and groups -/

/-- Whether the transformation into another company or a consortium is adopted. `largeRule`: the deed has the rule for
    more than 10 000 members.
    [RD:1942:262 art. 2545-decies] «Le societa' cooperative diverse da quelle a mutualita' prevalente possono deliberare, con il voto
    favorevole di almeno la meta' dei soci della cooperativa, la trasformazione», «Quando i soci sono meno di cinquanta, la
    deliberazione deve essere approvata con il voto favorevole dei due terzi di essi. Quando i soci sono piu' di diecimila, l'atto
    costitutivo puo' prevedere che la trasformazione sia deliberata con il voto favorevole dei due terzi dei votanti se all'assemblea
    sono presenti, personalmente o per delega, almeno il venti per cento dei soci.»
    `none`: the rule of the deed applies, half of the members are in favour, but not two thirds of the voters. The article does
    not say whether the rule of the deed takes the place of the general one or stands beside it. -/
def transformationAdopted (prevalent largeRule : Bool) (members present voting inFavour : Nat) : Option Bool :=
  if prevalent then some false
  else if members < 50 then some (decide (2 * members ≤ 3 * inFavour))
  else if largeRule && decide (10000 < members) && decide (members ≤ 5 * present) then
    if 2 * voting ≤ 3 * inFavour then some true else if members ≤ 2 * inFavour then none else some false
  else some (decide (members ≤ 2 * inFavour))

/-- A cooperative with prevalent mutuality cannot transform, whatever the majority. -/
theorem prevalent_cannot_transform (l : Bool) (m p v f : Nat) : transformationAdopted true l m p v f = some false := rfl

/-- What goes to the mutual funds on transformation. `minimumOfNewCompany`: the capital is topped up to it.
    [RD:1942:262 art. 2545-undecies] «devolve il valore effettivo del patrimonio, dedotti il capitale versato e rivalutato e i dividendi non
    ancora distribuiti, eventualmente aumentato fino a concorrenza dell'ammontare minimo del capitale della nuova societa'» -/
def toMutualFunds (realValue capital dividends minimumOfNewCompany : NatCents) : NatCents :=
  realValue - (max capital minimumOfNewCompany + dividends)

/-- Whether the meeting may proceed to the transformation. [RD:1942:262 art. 2545-undecies] «qualora la cooperativa non sia stata sottoposta a
    revisione da parte dell'autorita' di vigilanza nell'anno precedente o, comunque, gli amministratori non ne abbiano fatto richiesta
    da almeno novanta giorni»
    Reading adopted: a review in the last year or a request ninety days old is enough, because «o, comunque» puts the request
    in the place of a review that has not come. The other reading, by the bare form of the sentence, asks for both. -/
def meetingMayTransform (reviewedInLastYear : Bool) (requestedOn : Option Date) (today : Date) : Bool :=
  reviewedInLastYear || match requestedOn with
    | none => false
    | some r => decide (90 ≤ r.daysBetween today)

inductive GroupItem where
  | duration | leaders | otherBodies | entryAndExit | compensation
  deriving DecidableEq, Repr

/-- What the contract of an equal cooperative group must state; the part of other bodies only if there is one.
    [RD:1942:262 art. 2545-septies] «deve indicare: 1) la durata; 2) la cooperativa o le cooperative cui e' attribuita direzione del gruppo,
    indicandone i relativi poteri; 3) l'eventuale partecipazione di altri enti pubblici e privati; 4) i criteri e le condizioni di
    adesione e di recesso dal contratto; 5) i criteri di compensazione e l'equilibrio nella distribuzione dei vantaggi» -/
def groupItems (otherBodiesTakePart : Bool) : List GroupItem :=
  [.duration, .leaders, .entryAndExit, .compensation] ++ if otherBodiesTakePart then [.otherBodies] else []

/-- Whether a charge for leaving the group stands. [RD:1942:262 art. 2545-septies] «La cooperativa puo' recedere dal contratto senza che ad essa
    possano essere imposti oneri di alcun tipo qualora, per effetto dell'adesione al gruppo, le condizioni dello scambio risultino
    pregiudizievoli per i propri soci.» For a withdrawal on another ground the article does not say (`none`). -/
def exitChargeStands (dealingsHarmful : Finding) : Option Bool :=
  if dealingsHarmful = .established then some false else none

/-! ## Working members -/

inductive Relation where
  | employee
  | otherWork
  deriving DecidableEq, Repr

/-- Least overall pay of a working member. `collective`: least pay of the national agreement of the sector or a like one, for
    similar work; `specificAgreement` and `usualFees` for work that is not employment.
    [L:2001:142 art. 3] «Fermo restando quanto previsto dall'articolo 36 della legge 20 maggio 1970, n. 300», «un trattamento economico
    complessivo proporzionato alla quantita' e qualita' del lavoro prestato e comunque non inferiore ai minimi previsti, per
    prestazioni analoghe, dalla contrattazione collettiva nazionale del settore o della categoria affine, ovvero, per i rapporti di
    lavoro diversi da quello subordinato, in assenza di contratti o accordi collettivi specifici, ai compensi medi in uso per
    prestazioni analoghe rese in forma di lavoro autonomo»
    [L:2001:142 art. 3] «In deroga alle disposizioni di cui al comma 1, le cooperative della piccola pesca» may pay in proportion to the
    catch (`smallFishing`: `none`), but [L:2001:142 art. 3] «La disposizione di cui al comma 2-bis non si applica ai soci lavoratori delle
    cooperative della piccola pesca» under conditions set in another decree, which are left to the caller.
    If the sector has several national agreements, `collective` is the one of the most representative organisations:
    [DL:2007:248 art. 7] «in presenza di una pluralita' di contratti collettivi della medesima categoria», «i trattamenti economici
    complessivi non inferiori a quelli dettati dai contratti collettivi stipulati dalle organizzazioni datoriali e sindacali
    comparativamente piu' rappresentative a livello nazionale nella categoria».
    Not modelled: social cooperatives of art. 1(1)(b) of L. 381/1991, which [L:2001:142 art. 6] «possono definire accordi
    territoriali» to make the national agreement compatible with their activity. -/
def leastPay (smallFishing : Bool) (r : Relation) (collective usualFees : NatCents) (specificAgreement : Option NatCents) :
    Option NatCents :=
  if smallFishing then none
  else match r with
    | .employee => some collective
    | .otherWork => some (specificAgreement.getD usualFees)

/-- What a clause of the internal rules is about. [L:2001:142 art. 6] «un piano di crisi aziendale, nel quale siano salvaguardati, per
    quanto possibile, i livelli occupazionali», «la possibilita' di riduzione temporanea dei trattamenti economici integrativi», «forme
    di apporto anche economico, da parte dei soci lavoratori», «un piano d'avviamento» -/
inductive RuleClause where
  /-- Crisis plan; letter d) names only cuts of the extra pay of art. 3(2)(b). -/
  | crisisPlanOnExtraPay
  /-- Contributions, also economic, of the working members to overcome the crisis. -/
  | crisisContribution
  /-- Plan for the start of a new cooperative, under collective agreements. -/
  | startUpPlan
  | anyOther
  deriving DecidableEq, Repr

/-- Whether a clause of the internal rules that gives less than the least pay is void.
    [L:2001:142 art. 6] «Salvo quanto previsto alle lettere d), e) ed f) del comma 1 nonche' all'articolo 3, comma 2-bis, il regolamento non
    puo' contenere disposizioni derogatorie in pejus rispetto al solo trattamento economico minimo di cui all'articolo 3, comma 1. Nel
    caso in cui violi la disposizione di cui al primo periodo, la clausola e' nulla.»
    `smallFishing`: pay by the catch is allowed (see `leastPay`). `none`: a crisis plan that goes below the least pay. Letter d)
    is among the exceptions, but it names only cuts of the extra pay. -/
def clauseVoid (smallFishing : Bool) (c : RuleClause) (belowLeastPay : Bool) : Option Bool :=
  if !belowLeastPay || smallFishing then some false
  else match c with
    | .anyOther => some true
    | .crisisPlanOnExtraPay => none
    | .crisisContribution | .startUpPlan => some false

/-- This nullity guards the least pay and nothing else, as the word "solo" says. Whether a clause that worsens another
    treatment stands under other rules is not said here. -/
theorem only_least_pay_is_protected (f : Bool) (c : RuleClause) : clauseVoid f c false = some false := by
  simp [clauseVoid]

/-- Greatest rebate to working members for the year. [L:2001:142 art. 3] «a titolo di ristorno, in misura non superiore al 30 per cento dei
    trattamenti retributivi complessivi di cui al comma 1 e alla lettera a)», also as shares «in deroga ai limiti stabiliti dall'articolo 24» of a
    decree of 1947. -/
def greatestRebate (pay raises : NatCents) : NatCents := (pay + raises) * 30 / 100

theorem rebate_below_pay (pay raises : NatCents) : greatestRebate pay raises ≤ pay + raises := by
  unfold greatestRebate
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by decide))

/-- Whether art. 18 of the Workers' Statute applies to a member who is an employee.
    [L:2001:142 art. 2] «si applica la legge 20 maggio 1970, n. 300, con esclusione dell'articolo 18 ogni volta che venga a cessare, col
    rapporto di lavoro, anche quello associativo», «Agli altri soci lavoratori si applicano gli articoli 1, 8, 14 e 15 della medesima
    legge n. 300 del 1970» -/
def reinstatementArticleApplies (r : Relation) (membershipEndsToo : Bool) : Bool :=
  r = .employee && !membershipEndsToo

/-- Whether the work ends with the withdrawal or exclusion of the member.
    [L:2001:142 art. 5] «Il rapporto di lavoro si estingue con il recesso o l'esclusione del socio deliberati nel rispetto delle previsioni
    statutarie e in conformita' con gli articoli 2526 e 2527 del codice civile.» -/
def workEnds (leftOrExcluded inAccordanceWithStatuteAndLaw : Bool) : Bool := leftOrExcluded && inAccordanceWithStatuteAndLaw

inductive Topic where
  | instruments | requirements | withdrawal | exclusion
  deriving DecidableEq, Repr

/-- What the articles are mainly about in the text in force. (Art. 2526 also has a sentence on withdrawal, but only of holders of
    financial instruments: [RD:1942:262 art. 2526] «Il recesso dei possessori di strumenti finanziari forniti del diritto di voto e'
    disciplinato dagli articoli 2437 e seguenti».) [RD:1942:262 art. 2526] «L'atto costitutivo puo' prevedere l'emissione di strumenti
    finanziari», [RD:1942:262 art. 2527] «L'atto costitutivo stabilisce i requisiti per l'ammissione dei nuovi soci»,
    [RD:1942:262 art. 2532] «Il socio cooperatore puo' recedere dalla societa'», [RD:1942:262 art. 2533] «L'esclusione del socio». -/
def topic : List (Nat × Topic) :=
  [(2526, .instruments), (2527, .requirements), (2532, .withdrawal), (2533, .exclusion)]

/-- FINDING: art. 5 of L. 142/2001 asks that withdrawal and exclusion of the working member follow artt. 2526 and 2527. In the
    text in force these rule neither: they are about financial instruments and about the requirements for admission. Withdrawal
    and exclusion of members are in artt. 2532 and 2533. -/
theorem reference_misses : ∀ p ∈ topic, p.1 = 2526 ∨ p.1 = 2527 → p.2 ≠ .withdrawal ∧ p.2 ≠ .exclusion := by decide

/-- Whether the internal rules are in order: approved by the meeting, with the contents of letters a) to f) that apply.
    [L:2001:142 art. 6] «definiscono un regolamento, approvato dall'assemblea, sulla tipologia dei rapporti che si intendono attuare», «Il
    regolamento deve contenere in ogni caso: a) il richiamo ai contratti collettivi applicabili, per cio' che attiene ai soci lavoratori
    con rapporto di lavoro subordinato», «c) il richiamo espresso alle normative di legge vigenti per i rapporti di lavoro diversi da
    quello subordinato»
    The article does not say that the contract of work is void without them. -/
def internalRulesInOrder (approvedByMeeting contentsComplete : Bool) : Bool := approvedByMeeting && contentsComplete

/-- Last day to deposit them. [L:2001:142 art. 6] «Il regolamento deve essere depositato entro trenta giorni dall'approvazione» -/
def depositRulesBy (approved : Date) : Date := plainExpiry approved (.days 30)

end ItalianLaw.Business.Cooperatives
