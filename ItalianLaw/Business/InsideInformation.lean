import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Inside information and market manipulation

Which facts the title on market abuse covers, which conduct with inside information and which manipulation of the market is a
crime or an administrative offence, what a breach of the duties of the market abuse regulation costs, and accessory
sanctions (*testo unico della finanza*, D.Lgs. 58/1998, part V, title I-bis).

    COVERS DLGS:1998:58 180, 182-186, 187, 187-bis, 187-ter, 187-ter.1, 187-quater
    LEFT OUT DLGS:1998:58 194.1: from 2027 only breaches of some weight are fined; cited, its criteria are missing
    LEFT OUT DLGS:1998:58 195.1: cited only for a change of the fine after the breach
    LEFT OUT DLGS:1998:58 195: cited only for the meaning of turnover
    LEFT OUT DLGS:2026:128 10: cited only for the days from which arts. 194.1 and 195 apply
    LEFT OUT RD:1930:1398 240: cited only for its use in a confiscation
    LEFT OUT DLGS:1998:58 180: definitions other than the kinds of securities, which refer to the regulation of the Union

Already in Business/Finance.lean and not repeated: the highest fines for insider dealing (`Finance.Offence`), the fine of the
entity, the credit of one fine against the other, the range of the fines measured on turnover for artt. 17–19 of the
regulation (`Finance.disclosureRange`) and the multiple of the advantage (`Finance.maximumWithAdvantage`).

The administrative offences punish a breach of artt. 14 and 15 of Regulation (EU) 596/2014, and art. 187-ter.1 one of its artt.
16–20. The regulation is not part of the texts at hand, so what it orders (insider lists, publication, report of suspicious
orders, notice of managers' dealings) is not modelled: a breach of it is an input. Art. 187-novies, which had its own rule on
suspicious operations, is repealed; the report of them must now be looked up in art. 16 of the regulation. Artt. 181 and
187-novies are repealed.

Artt. 187-ter.1 and 187-quater are printed as in force from 22 October 2026. For an earlier breach the milder rule counts:
[DLGS:1998:58 art. 195.1] «in caso di modifica del trattamento sanzionatorio per gli illeciti amministrativi previsti dal
presente decreto si applica quello piu' favorevole al sanzionato, salvo che il provvedimento di applicazione delle sanzioni
sia definitivo». The earlier wording is not at hand. From nine months after 7 August 2026 on, administrative sanctions need
a breach of some weight: [DLGS:1998:58 art. 194.1] «si applicano quando le violazioni rivestono carattere rilevante secondo
quanto stabilito con regolamento»; [DLGS:2026:128 art. 10] «a partire dal nono mese successivo dalla data di entrata in
vigore del presente decreto».

Crime and administrative offence are kept apart; none of these articles makes a contract void.
-/

namespace ItalianLaw.Business.InsideInformation

open ItalianLaw.Core

/-! ## Scope -/

/-- What the conduct is about. -/
inductive Instrument where
  /-- Admitted to a regulated market or a multilateral trading facility of Italy or another State of the Union, or
      the admission has been asked for. -/
  | admittedOrAsked
  | organisedFacility  -- traded on an organised trading facility
  | linked  -- another security whose price or value depends on that of one of the former, or has an effect on it
  | auctioned  -- product auctioned on an authorised platform, such as emission allowances
  /-- Spot contract on goods, not a wholesale energy product, suited to alter noticeably the price of securities. -/
  | spotOnGoods
  | affectingSpot  -- security suited to alter noticeably the price of a spot contract on goods that depends on it
  | benchmark
  | noneOfThese
  deriving DecidableEq, Repr

inductive Abuse where
  | insider  -- artt. 184 and 187-bis
  | manipulation  -- artt. 185 and 187-ter
  deriving DecidableEq, Repr

/-- Whether the articles on this abuse cover the facts.
    [DLGS:1998:58 art. 182] «Le disposizioni degli articoli 184, 185, 187-bis e 187-ter si applicano ai fatti
    concernenti: a) strumenti finanziari ammessi alla negoziazione o per i quali e' stata presentata una richiesta di
    ammissione alla negoziazione in un mercato regolamentato italiano o di altro Paese dell'Unione europea»
    [DLGS:1998:58 art. 182] «c) strumenti finanziari negoziati su un sistema organizzato di negoziazione; d) strumenti
    finanziari non previsti dalle lettere a), b) e c), il cui prezzo o valore dipende dal prezzo o dal valore di uno
    strumento finanziario menzionato nelle stesse lettere ovvero ha un effetto su tale prezzo o valore, compresi, ma
    non in via esclusiva, i credit default swap e i contratti differenziali; e) condotte od operazioni, comprese le
    offerte, relative alle aste su una piattaforma d'asta autorizzata»
    [DLGS:1998:58 art. 182] «Le disposizioni degli articoli 185 e 187-ter si applicano altresi' ai fatti concernenti:
    a) i contratti a pronti su merci che non sono prodotti energetici all'ingrosso, idonei a provocare una sensibile
    alterazione del prezzo o del valore degli strumenti finanziari»
    [DLGS:1998:58 art. 182] «c) gli indici di riferimento (benchmark)» The definition of securities for the title has
    the same kinds: [DLGS:1998:58 art. 180] «gli strumenti finanziari non contemplati dai precedenti numeri, il cui
    prezzo o valore dipende dal prezzo o dal valore di uno strumento finanziario ivi menzionato». -/
def covered (a : Abuse) : Instrument → Bool
  | .admittedOrAsked | .organisedFacility | .linked | .auctioned => true
  | .spotOnGoods | .affectingSpot | .benchmark => a == .manipulation
  | .noneOfThese => false

/-- Whatever insider dealing covers, manipulation covers too. -/
theorem manipulation_is_wider (i : Instrument) (h : covered .insider i = true) : covered .manipulation i = true := by
  cases i <;> simp_all [covered]

/-- Whether trading outside every trading venue takes the conduct out of the title: it does not.
    [DLGS:1998:58 art. 182] «Le disposizioni del presente titolo si applicano a qualsiasi operazione, ordine o altra
    condotta relativi agli strumenti finanziari di cui ai commi 1 e 2, indipendentemente dal fatto che tale
    operazione, ordine o condotta avvenga in una sede di negoziazione.» -/
def coveredOffVenue (a : Abuse) (i : Instrument) (_onTradingVenue : Bool) : Bool := covered a i

/-- Whether Italian law punishes conduct abroad. `italianVenue`: securities admitted, or with admission asked for, on
    an Italian regulated market or multilateral trading facility, or traded on an Italian organised facility.
    [DLGS:1998:58 art. 182] «sono sanzionati secondo la legge italiana, anche se commessi in territorio estero, quando
    attengono a strumenti finanziari ammessi o per i quali e' stata presentata una richiesta di ammissione alla
    negoziazione in un mercato regolamentato italiano o in un sistema multilaterale di negoziazione italiano o a
    strumenti finanziari negoziati su un sistema organizzato di negoziazione italiano» `none`: abroad, and not about
    such securities; this paragraph does not extend Italian law to it. Reading adopted: for conduct in Italy the
    paragraph is no limit, since paragraph 1 covers markets of other States of the Union too; its words can also be
    read so that Italian sanctions always need one of these securities. -/
def italianSanctions (committedInItaly italianVenue : Bool) : Option Bool :=
  if committedInItaly || italianVenue then some true else none

inductive Exemption where
  /-- Monetary or exchange rate policy, public debt management, climate, agricultural or fisheries policy of the
      Union: by the persons and in the ways of art. 6 of Regulation (EU) 596/2014. -/
  | publicPolicy (conformsToArticle6 : Bool)
  | ownShares (conformsToArticle5 : Bool)  -- trade in own shares under art. 5 of the regulation
  /-- Trade to stabilise the price under art. 5(4) and (5) of the regulation. -/
  | stabilisation (conformsToArticle5 : Bool)
  | noExemption
  deriving DecidableEq, Repr

/-- Whether the whole title does not apply. The conditions of the regulation of the Union are inputs.
    [DLGS:1998:58 art. 183] «Le disposizioni di cui al presente titolo non si applicano: a) alle operazioni, agli
    ordini o alle condotte previsti dall'articolo 6 del regolamento (UE) n. 596/2014, dai soggetti ivi indicati»
    [DLGS:1998:58 art. 183] «alle negoziazioni di azioni proprie effettuate ai sensi dell'articolo 5 del regolamento
    (UE) n. 596/2014»
    [DLGS:1998:58 art. 183] «per la stabilizzazione di valori mobiliari, quando tali negoziazioni sono effettuate
    conformemente all'articolo 5, paragrafi 4 e 5, del medesimo regolamento» -/
def Exemption.applies : Exemption → Bool
  | .publicPolicy b | .ownShares b | .stabilisation b => b
  | .noExemption => false

/-! ## Insider dealing as a crime -/

/-- How a person came to have the inside information. -/
inductive Source where
  /-- As a member of an administrative, management or supervisory body of the issuer, through a holding in its
      capital, or through work, a profession, a function (also public) or an office. -/
  | positionOrWork
  | preparingOrCommittingCrime
  | otherWay (knowsItIsInside : Bool)  -- for any other reason
  deriving DecidableEq, Repr

inductive Conduct where
  /-- Buys, sells or carries out other operations on securities, directly or not, for itself or for others. -/
  | trades (usesTheInformation : Bool)
  /-- Tells the information to others. `normalExercise`: in the normal exercise of work, profession, function or
      office; `marketSounding`: in a sounding under art. 11 of Regulation (EU) 596/2014. -/
  | tells (normalExercise : Finding) (marketSounding : Bool)
  | recommends (onBasisOfInformation : Bool)  -- recommends such an operation to others or induces them to it
  | nothing
  deriving DecidableEq, Repr

/-- Whether the conduct is one of the three that art. 184 punishes; `none` while the normal exercise is not assessed.
    [DLGS:1998:58 art. 184] «acquista, vende o compie altre operazioni, direttamente o indirettamente, per conto
    proprio o per conto di terzi, su strumenti finanziari utilizzando le informazioni medesime»
    [DLGS:1998:58 art. 184] «comunica tali informazioni ad altri, al di fuori del normale esercizio del lavoro, della
    professione, della funzione o dell'ufficio o di un sondaggio di mercato effettuato ai sensi dell'articolo 11 del
    regolamento (UE) n. 596/2014»
    [DLGS:1998:58 art. 184] «raccomanda o induce altri, sulla base di tali informazioni, al compimento di taluna delle
    operazioni indicate nella lettera a)» -/
def Conduct.forbidden : Conduct → Option Bool
  | .trades uses => some uses
  | .tells normal sounding => if sounding then some false else normal.decide false true
  | .recommends basis => some basis
  | .nothing => some false

/-- Prison (months, least and highest) and fine (least and highest) before any increase. -/
structure Penalty where
  prisonMonths : Nat × Nat
  fine : NatCents × NatCents
  deriving DecidableEq, Repr

/-- The penalty for one of the three kinds of conduct, by the source of the information.
    [DLGS:1998:58 art. 184] «E' punito con la reclusione da due a dodici anni e con la multa da euro ventimila a euro
    tre milioni chiunque, essendo in possesso di informazioni privilegiate in ragione della sua qualita' di membro di
    organi di amministrazione, direzione o controllo dell'emittente, della partecipazione al capitale dell'emittente
    ovvero dell'esercizio di un'attivita' lavorativa, di una professione o di una funzione, anche pubblica, o di un
    ufficio»
    [DLGS:1998:58 art. 184] «La stessa pena di cui al comma 1 si applica a chiunque, essendo in possesso di
    informazioni privilegiate a motivo della preparazione o dell'esecuzione di attivita' delittuose, commette taluno
    dei fatti di cui al medesimo comma 1.»
    [DLGS:1998:58 art. 184] «Fuori dei casi di concorso nei reati di cui ai commi 1 e 2, e' punito con la reclusione
    da un anno e sei mesi a dieci anni e con la multa da euro ventimila a euro due milioni e cinquecentomila chiunque,
    essendo in possesso di informazioni privilegiate per ragioni diverse da quelle indicate ai commi 1 e 2 e
    conoscendo il carattere privilegiato di tali informazioni» -/
def Source.penalty : Source → Option Penalty
  | .positionOrWork | .preparingOrCommittingCrime => some ⟨(24, 144), (euros 20000, euros 3000000)⟩
  | .otherWay true => some ⟨(18, 120), (euros 20000, euros 2500000)⟩
  | .otherWay false => none

/-- Whether a step with inside information is conduct that art. 184 punishes; the general conditions of a crime, such
    as intent, and attempt and complicity are not modelled. One who takes part in the crime of an insider has the
    penalty of the insider, not the lower one (first words of paragraph 3, quoted at `Source.penalty`). -/
def insiderCrime (i : Instrument) (e : Exemption) (s : Source) (c : Conduct) : Option Bool :=
  if covered .insider i && !e.applies && s.penalty.isSome then c.forbidden else some false

/-- An employee of a bank who learns at work of a deal and advises a client on the strength of it is within the
    article, also if nobody then trades. -/
theorem tip_at_work :
    insiderCrime .admittedOrAsked .noExemption .positionOrWork (.recommends true) = some true := by decide

/-- The article asks for knowledge that the information is inside information only of those who have it for other
    reasons than their position, their work or a crime. -/
theorem knowledge_only_for_others :
    Source.positionOrWork.penalty.isSome = true ∧ ∀ k, (Source.otherWay k).penalty.isSome = k :=
  ⟨rfl, fun k => by cases k <;> rfl⟩

/-- A sounding of the market under the regulation is no unlawful disclosure, whatever the source of the information. -/
theorem sounding_is_lawful (i : Instrument) (e : Exemption) (s : Source) (f : Finding) :
    insiderCrime i e s (.tells f true) = some false := by
  simp [insiderCrime, Conduct.forbidden]

/-! ## Manipulation as a crime -/

inductive Manipulation where
  | falseNews  -- spreads false news
  | simulatedOperations
  | otherArtifice
  deriving DecidableEq, Repr

/-- Whether conduct of one of these kinds is a crime. `suited`: it is concretely suited to alter the price of
    securities noticeably. `byOrders`: the fact was committed by means of orders to buy or sell, or of operations.
    `legitimateAndAdmitted`: these were made for legitimate reasons and in conformity with an admitted market
    practice.
    [DLGS:1998:58 art. 185] «Chiunque diffonde notizie false o pone in essere operazioni simulate o altri artifizi
    concretamente idonei a provocare una sensibile alterazione del prezzo di strumenti finanziari, e' punito»
    [DLGS:1998:58 art. 185] «Non e' punibile chi ha commesso il fatto per il tramite di ordini di compravendita o
    operazioni effettuate per motivi legittimi e in conformita' a prassi di mercato ammesse, ai sensi dell'articolo 13
    del regolamento (UE) n. 596/2014.»
    [DLGS:1998:58 art. 180] «prassi ammessa dalla Consob conformemente all'articolo 13 del regolamento (UE) n.
    596/2014» Two readings: news and simulated operations too must be suited to alter the price, or only the other
    artifices. So for news and simulated operations that are not suited to it the answer is `none`. That a price did
    change is not asked. -/
def manipulationCrime (i : Instrument) (e : Exemption) (kind : Manipulation) (suited : Finding)
    (byOrders legitimateAndAdmitted : Bool) : Option Bool :=
  if !covered .manipulation i || e.applies || (byOrders && legitimateAndAdmitted) then some false
  else match suited with
    | .established => some true
    | .denied => if kind == .otherArtifice then some false else none
    | .unassessed => none

/-- The excuse of an admitted practice does not reach false news spread otherwise than by orders or operations. -/
theorem no_excuse_for_news :
    manipulationCrime .admittedOrAsked .noExemption .falseNews .established false true = some true := by decide

/-- [DLGS:1998:58 art. 185] «con la reclusione da uno a sei anni e con la multa da euro ventimila a euro cinque
    milioni. La pena e' della reclusione da due a sette anni e della multa da euro venticinquemila a euro sei milioni
    se il fatto e' commesso mediante l'impiego di sistemi di intelligenza artificiale» -/
def manipulationPenalty (byArtificialIntelligence : Bool) : Penalty :=
  if byArtificialIntelligence then ⟨(24, 84), (euros 25000, euros 6000000)⟩
  else ⟨(12, 72), (euros 20000, euros 5000000)⟩

/-- Highest fine for manipulation if the ordinary one appears inadequate even at its maximum. `proceeds`: product or
    profit of the crime.
    [DLGS:1998:58 art. 185] «Il giudice puo' aumentare la multa fino al triplo o fino al maggiore importo di dieci
    volte il prodotto o il profitto conseguito dal reato quando, per la rilevante offensivita' del fatto, per le
    qualita' personali del colpevole o per l'entita' del prodotto o del profitto conseguito dal reato, essa appare
    inadeguata anche se applicata nel massimo.» For insider dealing see `Finance.Offence.increasedMaximum`. -/
def manipulationIncreased (byArtificialIntelligence : Bool) (proceeds : NatCents) : NatCents :=
  max (3 * (manipulationPenalty byArtificialIntelligence).fine.2) (10 * proceeds)

/-- The use of artificial intelligence never lowers the increased maximum, and no longer matters once the proceeds
    reach 1.8 million euros. -/
theorem ai_increase (p : NatCents) :
    manipulationIncreased false p ≤ manipulationIncreased true p ∧
    (euros 1800000 ≤ p → manipulationIncreased false p = manipulationIncreased true p) := by
  simp only [manipulationIncreased, manipulationPenalty, euros, NatCents, Bool.false_eq_true, ite_false, ite_true] at *
  omega

/-! ## What follows a conviction -/

/-- Whether the length in months of the accessory penalties after a conviction is within the limits.
    [DLGS:1998:58 art. 186] «importa l'applicazione delle pene accessorie previste dagli articoli 28, 30, 32-bis e
    32-ter del codice penale per una durata non inferiore a sei mesi e non superiore a due anni, nonche' la
    pubblicazione della sentenza su almeno due quotidiani, di cui uno economico, a diffusione nazionale» -/
def accessoryPenaltyLength (months : Nat) : Bool := decide (6 ≤ months ∧ months ≤ 24)

/-- What is confiscated on a conviction: always the profit; if that cannot be done, a sum of the same value may be taken
    instead, and this is then the most.
    [DLGS:1998:58 art. 187] «e' sempre ordinata la confisca dei beni che ne costituiscono il profitto»
    [DLGS:1998:58 art. 187] «Qualora non sia possibile eseguire la confisca a norma del comma 1, la stessa puo' avere
    ad oggetto una somma di denaro o beni di valore equivalente.» For the rest the general rule holds, which also lets
    the court take what served for the crime: [RD:1930:1398 art. 240] «il giudice puo' ordinare la confisca delle cose
    che servirono o furono destinate a commettere il reato». -/
def confiscated (profit : NatCents) (_profitFound : Bool) : NatCents := profit

/-! ## Administrative offences -/

/-- Whether conduct is the administrative offence. `breach`: breach of art. 14 (insider) or art. 15 (manipulation) of
    Regulation (EU) 596/2014, to be looked up there. `attemptOnly`: it stopped at an attempt.
    [DLGS:1998:58 art. 187-bis] «chiunque viola il divieto di abuso di informazioni privilegiate e di comunicazione
    illecita di informazioni privilegiate di cui all'articolo 14 del regolamento (UE) n. 596/2014»
    [DLGS:1998:58 art. 187-bis] «Per le fattispecie previste dal presente articolo il tentativo e' equiparato alla
    consumazione.»
    [DLGS:1998:58 art. 187-ter] «chiunque viola il divieto di manipolazione del mercato di cui all'articolo 15 del
    regolamento (UE) n. 596/2014»
    [DLGS:1998:58 art. 187-ter] «Non puo' essere assoggettato a sanzione amministrativa ai sensi del presente articolo
    chi dimostri di avere agito per motivi legittimi e in conformita' alle prassi di mercato ammesse nel mercato
    interessato.» (`legitimateProved`; the burden is on the one who acted). Art. 187-ter has no sentence on the
    attempt: `none`, unless art. 15 of the regulation itself forbids it, in which case it is a breach and no
    `attemptOnly`. -/
def administrativeOffence (a : Abuse) (i : Instrument) (e : Exemption) (breach : Finding)
    (attemptOnly legitimateProved : Bool) : Option Bool :=
  if !covered a i || e.applies then some false
  else match a with
    | .insider => breach.decide true false
    | .manipulation =>
      if legitimateProved then some false
      else if attemptOnly && breach.isEstablished then none
      else breach.decide true false

/-- For insider dealing it makes no difference whether the operation was carried through; no legitimate purpose
    excuses it here. -/
theorem insider_attempt_equal (i : Instrument) (e : Exemption) (b : Finding) (l l' : Bool) :
    administrativeOffence .insider i e b true l = administrativeOffence .insider i e b false l' := rfl

/-- Least and highest administrative fine, before the increase, for both abuses.
    [DLGS:1998:58 art. 187-bis] «Salve le sanzioni penali quando il fatto costituisce reato, e' punito con la sanzione
    amministrativa pecuniaria da ventimila euro a cinque milioni di euro»
    [DLGS:1998:58 art. 187-ter] «Salve le sanzioni penali quando il fatto costituisce reato, e' punito con la sanzione
    amministrativa pecuniaria da ventimila euro a cinque milioni di euro»
    [DLGS:1998:58 art. 187-ter] «Si applica la disposizione dell'articolo 187-bis, comma 5.» For this increase, the
    same for manipulation, see `Finance.Offence.increasedMaximum` with `administrative`. -/
def administrativeRange : NatCents × NatCents := (euros 20000, euros 5000000)

/-! ## Duties under artt. 16–20 of the regulation -/

inductive RegulationArticle where
  | a16 | a17 | a18 | a19 | a20
  deriving DecidableEq, Repr

/-- Least and highest fine of a natural person.
    [DLGS:1998:58 art. 187-ter.1] «da cinquemila euro fino a un milione di euro per le violazioni degli articoli 16 e
    17 del regolamento (UE) n. 596/2014»
    [DLGS:1998:58 art. 187-ter.1] «da cinquemila euro fino a un cinquecentomila euro per le violazioni degli articoli
    18, 19 e 20 del regolamento (UE) n. 596/2014» Managers and staff of the company in breach pay it too, but only in
    some cases: [DLGS:1998:58 art. 187-ter.1] «Fermo restando quanto previsto dal comma 1, la sanzione indicata dal
    comma 3 si applica nei confronti degli esponenti aziendali e del personale della societa' o dell'ente responsabile
    della violazione, nei casi previsti dall'articolo 190-bis, comma 1, lettera a).» -/
def personRange : RegulationArticle → NatCents × NatCents
  | .a16 | .a17 => (euros 5000, euros 1000000)
  | .a18 | .a19 | .a20 => (euros 5000, euros 500000)

/-- Highest fine of a company or body. `turnover`: `none` if it cannot be determined. `tooLow`: the amount based on
    turnover is disproportionately low by the criteria of the act; `small`: it is an SME as the regulation defines it.
    [DLGS:1998:58 art. 187-ter.1] «in caso di violazione dell'articolo 16 del regolamento (UE) n. 596/2014, una
    sanzione amministrativa pecuniaria da cinquemila euro fino a duemilionicinquecentomila euro, ovvero fino al 2 per
    cento del fatturato»
    [DLGS:1998:58 art. 187-ter.1] «da cinquemila euro fino al 2 per cento del fatturato; se l'importo basato sul
    fatturato risulta sproporzionatamente basso», «la Consob puo' irrogare una sanzione amministrativa pecuniaria fino
    a duemilionicinquecentomila euro o, qualora il soggetto responsabile sia una PMI, come definita dall'articolo 30,
    paragrafo 4, del regolamento (UE) n. 596/2014, fino a un milione di euro»
    [DLGS:1998:58 art. 187-ter.1] «da cinquemila euro fino allo 0,8 per cento del fatturato; se l'importo basato sul
    fatturato risulta sproporzionatamente basso», «fino a un milione di euro o, qualora il soggetto responsabile sia
    una PMI, come definita dall'articolo 30, paragrafo 4, del regolamento (UE) n. 596/2014, fino a quattrocentomila
    euro»
    [DLGS:1998:58 art. 187-ter.1] «una sanzione amministrativa pecuniaria da cinquemila euro fino a un milione di
    euro, ovvero fino allo 0,8 per cento del fatturato»
    [DLGS:1998:58 art. 187-ter.1] «si tiene conto del fatturato qualora sia determinabile» Turnover is
    defined by a paragraph that applies only from nine months after 7 August 2026 on:
    [DLGS:1998:58 art. 195] «per fatturato si intende il fatturato totale annuo della societa' o dell'ente, risultante
    dall'ultimo bilancio disponibile approvato dall'organo competente» Reading adopted: where a
    sum and a share of turnover stand side by side (artt. 16 and 20) the higher is the limit, since each of the two is
    open to the Consob; the words do not say which of them counts.
    `none` for artt. 17–19: the turnover cannot be determined, and the text then names no
    limit, or `tooLow` has not been assessed. -/
def entityMaximum (a : RegulationArticle) (turnover : Option NatCents) (tooLow : Finding) (small : Bool) :
    Option NatCents :=
  let share (bps : BasisPoints) := applyBpsFloor (turnover.getD 0) bps
  let onTurnover (bps : BasisPoints) (sum : NatCents) : Option NatCents :=
    if turnover.isNone then none else tooLow.decide (max sum (share bps)) (share bps)
  match a with
  | .a16 => some (max (euros 2500000) (share 200))
  | .a20 => some (max (euros 1000000) (share 80))
  | .a17 => onTurnover 200 (euros (if small then 1000000 else 2500000))
  | .a18 | .a19 => onTurnover 80 (euros (if small then 400000 else 1000000))

/-- FINDING: a company whose turnover cannot be determined has a highest fine for artt. 16 and 20, but none for late
    publication (art. 17), insider lists (art. 18) and managers' dealings (art. 19): the sum there is only for a
    turnover amount that is too low. -/
theorem no_limit_without_turnover (f : Finding) (s : Bool) :
    entityMaximum .a17 none f s = none ∧ entityMaximum .a18 none f s = none ∧ entityMaximum .a19 none f s = none ∧
    entityMaximum .a16 none f s = some (euros 2500000) ∧ entityMaximum .a20 none f s = some (euros 1000000) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Highest fine after disregard of a measure of art. 30(2) of the regulation within the time set.
    [DLGS:1998:58 art. 187-ter.1] «importa l'aumento fino a un terzo della sanzione amministrativa pecuniaria irrogata
    ovvero l'applicazione della sanzione amministrativa pecuniaria prevista per la violazione originariamente
    contestata aumentata fino a un terzo» `fine`: the fine imposed, or the one provided for the first breach. -/
def afterDisregard (fine : NatCents) : NatCents := fine + fine / 3

/-! ## Accessory administrative sanctions -/

/-- Accessory sanctions of art. 187-quater(1). -/
inductive Accessory where
  /-- a) Ban from office in authorised intermediaries, pension funds or financial advice companies. -/
  | banAtIntermediaries
  /-- b) Ban from office in listed companies and their group, benchmark administrators or supervised contributors. -/
  | banAtListedCompanies
  | auditorSuspended  -- c)
  | adviserSuspended  -- d) also independent financial advisers
  | shareholderIntegrityLost  -- e) temporary loss of the integrity requirement of holders of capital
  deriving DecidableEq, Repr

/-- Whether the Consob may add this sanction. `abuse`: the fine is for a breach of artt. 14 or 15 of the regulation;
    otherwise it is for one of artt. 16–20.
    [DLGS:1998:58 art. 187-quater] «con il provvedimento di applicazione delle sanzioni amministrative previste per la
    violazione dei divieti di cui dagli articoli 14 e 15 del regolamento (UE) n. 596/2014»
    [DLGS:1998:58 art. 187-quater] «la sospensione dall'albo di cui all'articolo 31, comma 4, per i consulenti
    finanziari abilitati all'offerta fuori sede e per i consulenti finanziari autonomi»
    [DLGS:1998:58 art. 187-quater] «con il provvedimento di applicazione delle sanzioni amministrative pecuniarie
    previste dall'articolo 187-ter.1, puo' applicare le sanzioni amministrative accessorie indicate dal comma 1,
    lettere a) e b)» -/
def accessoryAvailable (abuse : Bool) (x : Accessory) : Bool :=
  abuse || x == .banAtIntermediaries || x == .banAtListedCompanies

/-- An adviser fined only for a breach of artt. 16–20 cannot be suspended from the register under this article. -/
theorem adviser_suspended_only_for_abuse (abuse : Bool) : accessoryAvailable abuse .adviserSuspended = abuse := by
  cases abuse <;> rfl

/-- Whether the length in months of a temporary accessory sanction is within the limits.
    [DLGS:1998:58 art. 187-quater] «hanno una durata non inferiore a due mesi e non superiore a tre anni» -/
def accessoryLength (months : Nat) : Bool := decide (2 ≤ months ∧ months ≤ 36)

/-- Whether the ban from office is permanent. `earlierInTenYears`: crimes of the title, or breaches of artt. 187-bis
    and 187-ter with intent or gross fault, in the last ten years; `bannedMonths`: bans already applied to the same
    person, together.
    [DLGS:1998:58 art. 187-quater] «Quando l'autore dell'illecito ha gia' commesso, due o piu' volte negli ultimi
    dieci anni, uno dei reati previsti nel Capo II ovvero una violazione, con dolo o colpa grave, delle disposizioni
    previste dagli articoli 187-bis e 187-ter, si applica la sanzione amministrativa accessoria dell'interdizione
    permanente»
    [DLGS:1998:58 art. 187-quater] «nel caso in cui al medesimo soggetto sia stata gia' applicata l'interdizione per
    un periodo complessivo non inferiore a cinque anni» -/
def banPermanent (earlierInTenYears bannedMonths : Nat) : Bool :=
  decide (2 ≤ earlierInTenYears ∧ 60 ≤ bannedMonths)

/-- A single earlier ban, at most three years long, is never enough for a permanent one. -/
theorem one_ban_not_enough (n m : Nat) (h : accessoryLength m = true) : banPermanent n m = false := by
  simp only [accessoryLength, banPermanent, decide_eq_true_eq, decide_eq_false_iff_not] at *
  omega

/-- Whether an intermediary, market operator, listed issuer or audit firm may use the services of an offender.
    `orderedNotTo`: the Consob has ordered it not to; `orderMonths`: for how long; `monthsSince`: complete months
    since the order.
    [DLGS:1998:58 art. 187-quater] «puo' intimare ai soggetti abilitati, ai gestori del mercato, agli emittenti
    quotati e alle societa' di revisione nonche' agli amministratori di indici di riferimento o ai contributori
    sottoposti a vigilanza di non avvalersi, nell'esercizio della propria attivita' e per un periodo non superiore a
    tre anni, dell'autore della violazione»
    [DLGS:1998:58 art. 187-quater] «l'interdizione temporanea dalla conclusione di operazioni, ovvero alla immissione
    di ordini di compravendita in contropartita diretta di strumenti finanziari, per un periodo non superiore a tre
    anni» (the offender itself). An order for longer than three years binds here for three; the text does not say what
    becomes of such an order. -/
def mayUseOffender (orderedNotTo : Bool) (orderMonths monthsSince : Nat) : Bool :=
  !orderedNotTo || decide (min orderMonths 36 ≤ monthsSince)

end ItalianLaw.Business.InsideInformation
