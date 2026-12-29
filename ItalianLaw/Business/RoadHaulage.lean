import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Civil.Interest
import ItalianLaw.Civil.Limitation

/-!
# Carriage of goods by road for others

Written form and what it must contain, price without it, adjustment to fuel, waiting at loading and unloading,
subcontracting, liability of the client for wages and contributions, direct action, term of payment, void clauses and
agreements between associations. Text: D.Lgs. 21 November 2005, n. 286, artt. 1–12; D.L. 25 June 2008, n. 112,
art. 83-bis.

Special law. Where it is silent the general rules hold: Civil/Carriage.lean for loss, damage, delivery and limitation.
On the term of payment it is stricter than D.Lgs. 231/2002, see `paymentTermStands` against
`Interest.TermClause.validByDecree`. The rules on fuel in art. 6(3)(c-bis) and art. 83-bis(5-bis) are in force from 24 October
2026.

    COVERS DLGS:2005:286 1-12
    COVERS DL:2008:112 83-bis
    LEFT OUT DLGS:2005:286 1, 3: purpose of the act; repeal of the old obligatory tariffs
    LEFT OUT DLGS:2005:286 5: the transition to 31 December 2006 and the body that checks the agreements
    LEFT OUT DLGS:2005:286 7: fines and confiscation for using a carrier without title; what the police verify after an accident
    LEFT OUT DLGS:2005:286 7: the loader always answers for excess weight and bad stowage (7); fine for a missing register number (5)
    LEFT OUT DLGS:2005:286 8: how the authority asks for the written contract and applies the fines
    LEFT OUT DLGS:2005:286 10: it changed art. 1696 of the Civil Code, since replaced; see Civil/Carriage.lean
    LEFT OUT DLGS:2005:286 12: documents on board and at the yearly inspection; the client must check the title of the carrier
    LEFT OUT DL:2008:112 83-bis: only paragraphs 4 to 5-bis and 12 to 14; the rest is on filling stations, funds of 2008 and controls
-/

namespace ItalianLaw.Business.RoadHaulage

open ItalianLaw.Core
open ItalianLaw.Civil

/-! ## Who is a carrier -/

/-- Whether the undertaking is a carrier in the sense of these rules.
    [DLGS:2005:286 art. 2] «l'impresa di autotrasporto iscritta all'albo nazionale delle persone fisiche e giuridiche che
    esercitano l'autotrasporto di cose per conto di terzi, ovvero l'impresa non stabilita in Italia, abilitata ad eseguire
    attivita' di autotrasporto internazionale o di cabotaggio stradale in territorio italiano»
    The service is [DLGS:2005:286 art. 2] «eseguita in modo professionale e non strumentale ad altre attivita'». -/
def isCarrier (registered foreignAndEntitled professionalForOthers : Bool) : Bool :=
  professionalForOthers && (registered || foreignAndEntitled)

/-! ## Written form -/

/-- What the document contains. -/
structure Document where
  /-- a) Name and seat of the carrier and of the client and, if another, of the loader. -/
  parties : Bool
  /-- b) Number of the carrier in the national register. -/
  registerNumber : Bool
  /-- c) Kind and quantity of the goods, within what the vehicle papers allow. -/
  goods : Bool
  /-- c-bis) Value of the fuel cost at the conclusion and its incidence on the services. -/
  fuelCost : Bool
  /-- d) Price and manner of payment. -/
  price : Bool
  /-- d) Clause that adjusts the price to the fuel cost. -/
  fuelClause : Bool
  /-- e) Places of taking over and of redelivery. -/
  places : Bool
  /-- e-bis) Greatest times for loading and unloading. -/
  loadingTimes : Bool
  deriving DecidableEq, Repr

/-- All the elements of art. 6(3) but the one on the fuel cost, which is new. -/
def Document.olderElements (d : Document) : Bool :=
  d.parties && d.registerNumber && d.goods && d.price && d.fuelClause && d.places && d.loadingTimes

/-- Whether a signed document counts as a contract in written form; `none` if it lacks only the fuel cost and was made
    before 24 October 2026: the text does not say whether letter c-bis reaches such contracts. Other letters were added over
    the years as well: for old contracts look at the wording of their time.
    [DLGS:2005:286 art. 6] «Elementi essenziali dei contratti stipulati in forma scritta sono: a) nome e sede del vettore e
    del committente e, se diverso, del caricatore; b) numero di iscrizione del vettore all'Albo nazionale», «c) tipologia e
    quantita' della merce oggetto del trasporto», «c-bis) valore del costo del carburante all'atto della stipula e incidenza
    del costo del carburante per le prestazioni di trasporto disciplinate dal contratto; d) corrispettivo del servizio di
    trasporto e modalita' di pagamento, nonche' clausola di adeguamento di tale corrispettivo al costo del carburante»,
    «e) luoghi di presa in consegna della merce da parte del vettore e di riconsegna della stessa al destinatario; e-bis) i
    tempi massimi per il carico e lo scarico della merce trasportata.»
    [DLGS:2005:286 art. 6] «In assenza di anche uno degli elementi indicati al comma 3, il contratto di trasporto si
    considera non stipulato in forma scritta.» -/
def countsAsWritten (concluded : Date) (d : Document) : Option Bool :=
  if !d.olderElements then some false
  else if d.fuelCost then some true
  else if (⟨2026, 10, 24⟩ : Date) ≤ concluded then some false else none

/-- A signed contract without times for loading and unloading is, for this law, not in writing. -/
theorem one_gap_undoes_the_form (c : Date) (d : Document) (h : d.loadingTimes = false) :
    countsAsWritten c d = some false := by
  simp [countsAsWritten, Document.olderElements, h]

/-- Whether the contract is void because it is not in written form: no, other rules apply to it. As to the certain date
    that it must have in any case, the article does not say what follows if it lacks one.
    [DLGS:2005:286 art. 6] «e' stipulato, di regola, in forma scritta e, comunque, con data certa»
    [DLGS:2005:286 art. 6] «nei contratti di trasporto di merci su strada conclusi in forma non scritta» the price is found as
    in `priceBasis`; [DLGS:2005:286 art. 9] «stipulati non in forma scritta, sono applicati gli usi e le consuetudini raccolti
    nei bollettini predisposti dalle camere di commercio» -/
def voidForWantOfForm (_written : Bool) : Bool := false

/-- Elements that a contract for *cabotage* must have besides those of `Document`.
    [DLGS:2005:286 art. 6] «Per i trasporti eseguiti in regime di cabotaggio stradale, il contratto di autotrasporto deve
    contenere gli elementi di cui al comma 3 ed alla lettera a) del comma 4, nonche' gli estremi della licenza comunitaria e
    di ogni altra eventuale documentazione prevista dalle vigenti disposizioni.»
    Paragraph 6 on the missing written form names only the elements of paragraph 3. -/
def cabotageComplete (d : Document) (timeOfRedelivery communityLicence otherPapers : Bool) : Bool :=
  d.olderElements && d.fuelCost && timeOfRedelivery && communityLicence && otherPapers

/-! ## Price -/

inductive PriceBasis where
  | agreement
  /-- The indicative values of running costs that the ministry publishes. -/
  | referenceValues
  deriving DecidableEq, Repr

/-- What art. 6(6-bis) says.
    [DLGS:2005:286 art. 6] «il corrispettivo, nei contratti di trasporto di merci su strada conclusi in forma non scritta, si
    determina in base ai valori indicativi di riferimento dei costi di esercizio dell'impresa di trasporto merci per conto di
    terzi»
    [DLGS:2005:286 art. 4] «sono determinati dalla libera contrattazione delle parti che stipulano il contratto di trasporto» -/
def priceBasis (written : Bool) : PriceBasis := if written then .agreement else .referenceValues

/-- What art. 83-bis(4) says.
    [DL:2008:112 art. 83-bis] «Nel contratto di trasporto, anche stipulato in forma non scritta», «i prezzi e le condizioni
    sono rimessi all'autonomia negoziale delle parti, tenuto conto dei principi di adeguatezza in materia di sicurezza
    stradale e sociale» -/
def priceBasis83bis (_written : Bool) : PriceBasis := .agreement

/-- FINDING: two provisions in force give a different source for the price of a contract not in written form, and neither says
    which goes first. Art. 83-bis(4) leaves it to the parties and names these contracts expressly; art. 6(6-bis) says that it is
    determined on the basis of the published costs, with no exception for a price agreed by word of mouth. For written contracts
    they agree.
    Reading adopted in `priceBasis`: the second, which is on these contracts alone; the other reading keeps it for contracts in
    which no price was agreed. -/
theorem price_rules_conflict_iff (written : Bool) :
    priceBasis written ≠ priceBasis83bis written ↔ written = false := by
  cases written <;> decide

/-- Whether the share of the price that stands for fuel must be adjusted. `days`: span of time over which the services are
    to be performed; prices in any unit.
    [DL:2008:112 art. 83-bis] «prestazioni di trasporto da effettuare in un arco temporale eccedente i trenta giorni», «e'
    adeguata sulla base delle variazioni intervenute nel prezzo del gasolio per autotrazione, ove tali variazioni superino del
    2 per cento il valore preso a riferimento al momento della sottoscrizione del contratto stesso o dell'ultimo adeguamento
    effettuato»
    Reading adopted: a change of more than two per cent up or down; the words can also mean a price more than two per cent
    above the reference. By how much the share is adjusted, and whether by all the change or only by what exceeds two per
    cent, the text does not say; for changes of the motorway tolls it names no threshold. The written contract must have a
    clause with the same threshold whatever its length (`Document.fuelClause`). -/
def fuelAdjustmentDue (days reference current : Nat) : Bool :=
  decide (30 < days) && decide (2 * reference < 100 * ((current - reference) + (reference - current)))

/-- Exactly two per cent is not enough, nor are thirty days. -/
theorem fuel_thresholds :
    fuelAdjustmentDue 31 1500 1530 = false ∧ fuelAdjustmentDue 31 1500 1531 = true ∧
    fuelAdjustmentDue 31 1500 1469 = true ∧ fuelAdjustmentDue 30 1500 3000 = false := by decide

/-- Least share of fuel, in basis points of the price, for the invoices of a contract not in written form. For written
    contracts made from the same day on the published values are only a reference. `published`: the minimum for the class
    of the vehicle; it is not in the text.
    [DL:2008:112 art. 83-bis] «Per i contratti di trasporto per conto di terzi stipulati in forma non scritta, i valori minimi
    individuati ai sensi del primo periodo sono assunti obbligatoriamente come parametro di calcolo per l'emissione delle
    fatture relative alle prestazioni effettuate dal vettore dalla data di entrata in vigore della presente disposizione»
    «Ferma restando l'autonomia negoziale delle parti sulla determinazione dei prezzi, di cui al comma 4, i valori minimi e
    massimi individuati ai sensi del primo periodo sono assunti a riferimento per i contratti scritti stipulati a decorrere
    dalla data di entrata in vigore della presente disposizione.» -/
def obligatoryFuelShare (written : Bool) (performed : Date) (published : BasisPoints) : Option BasisPoints :=
  if !written && decide ((⟨2026, 10, 24⟩ : Date) ≤ performed) then some published else none

/-! ## Waiting at loading and unloading -/

/-- One operation of loading or unloading, in minutes. -/
structure Waiting where
  /-- From the arrival of the carrier, inactivity of client, loader or consignee included. If he was not told place and time of the
      operation, he can prove his arrival by satellite tracking or tachograph. -/
  waited : Nat
  /-- The time beyond the free period is attributable to the carrier. -/
  carriersFault : Bool
  deriving DecidableEq, Repr

/-- Compensation at `perHour` for each hour or part of an hour. -/
def forHours (perHour : NatCents) (minutes : Nat) : NatCents := divRound minutes 60 .ceil * perHour

/-- Compensation for waiting. `perHour`: 100 euros, revalued each year (the text gives no revalued amount).
    [DLGS:2005:286 art. 6-bis] «e' pari a novanta minuti per ciascuna operazione»
    [DLGS:2005:286 art. 6-bis] «Il committente e il caricatore sono tenuti in solido a corrispondere al vettore un indennizzo,
    per il superamento del periodo di franchigia di cui al comma 1, pari a 100 euro per ogni ora o frazione di ora di ritardo.
    E' fatto salvo il diritto di rivalsa tra i coobbligati nei confronti dell'effettivo responsabile. L'indennizzo non e'
    dovuto qualora il superamento del periodo di franchigia sia imputabile al vettore.»
    [DLGS:2005:286 art. 6-bis] «e' soggetto a rivalutazione automatica, con cadenza annuale» -/
def waitingCompensation (perHour : NatCents) (w : Waiting) : NatCents :=
  if w.carriersFault then 0 else forHours perHour (w.waited - 90)

/-- Ninety minutes are free, the next minute costs a whole hour. -/
theorem ninety_first_minute :
    waitingCompensation (euros 100) ⟨90, false⟩ = 0 ∧ waitingCompensation (euros 100) ⟨91, false⟩ = euros 100 ∧
    waitingCompensation (euros 100) ⟨150, false⟩ = euros 100 ∧
    waitingCompensation (euros 100) ⟨151, false⟩ = euros 200 := by decide

/-- Compensation when the loading or unloading itself takes longer than the contract says; `documented`: that appears from a
    document that goes with the goods or that loader, client or carrier signed. How the two kinds of delay add up the text
    does not say.
    [DLGS:2005:286 art. 6-bis] «Fermo restando quanto previsto dall'articolo 7, commi 3 e 4, l'indennizzo di cui al comma 2 del
    presente articolo e' dovuto anche qualora siano superati i tempi di esecuzione materiale delle operazioni di carico e
    scarico indicati nel contratto di trasporto e cio' risulti dalla documentazione di accompagnamento della merce o da ogni
    altro documento sottoscritto dal caricatore, dal committente o dal vettore.» -/
def operationCompensation (perHour : NatCents) (taken : Nat) (inContract : Option Nat) (documented : Bool) : NatCents :=
  match inContract with
  | some t => if documented then forHours perHour (taken - t) else 0
  | none => 0

/-- Whether a clause on the free period stands. The article neither allows nor forbids another agreement, so for a period
    other than ninety minutes it does not decide. -/
def freePeriodClause (minutes : Nat) : Option Bool := if minutes = 90 then some true else none

/-- Last day to ask for the compensation. `redelivery`: day on which the goods were or should have been redelivered, from
    which art. 2951 counts.
    [DLGS:2005:286 art. 6-bis] «nel termine di prescrizione previsto dall'articolo 2951 del codice civile, ferma restando la
    possibilita' di proporre domanda di ingiunzione di pagamento»
    [RD:1942:262 art. 2951] «dal giorno in cui e' avvenuta o sarebbe dovuta avvenire la riconsegna della cosa al luogo di
    destinazione» -/
def askCompensationBy (redelivery : Date) (outsideEurope : Bool) : Date :=
  (Limitation.Right.carriage outsideEurope).expiry redelivery

/-- The driver may always be present at the loading, whatever the contract says.
    [DLGS:2005:286 art. 6-bis] «Fermo restando che le operazioni di scarico possono essere svolte anche in assenza del
    conducente, e' sempre assicurata al medesimo conducente la possibilita' di essere presente e di visionare la regolarita'
    delle operazioni di carico» -/
def driverMayWatchLoading (_agreedOtherwise : Bool) : Bool := true

/-! ## Subcontracting -/

/-- Who passes the carriage on. -/
inductive Handover where
  /-- The carrier; `agreed`: the parties agreed on it, at the conclusion or during performance. -/
  | byCarrier (agreed : Bool)
  | bySubcarrier
  deriving DecidableEq, Repr

inductive Effect where
  | stands
  /-- The client can have his contract with the carrier terminated for non-performance. -/
  | terminable
  /-- The contract between the subcarrier and the next carrier is void. -/
  | void
  deriving DecidableEq, Repr

/-- Effect of passing the carriage on; `none` if the text does not decide. `groupage`: consignments of no more than 5000
    kilograms each are grouped, with breaking of the load, and passed on after a breaking.
    [DLGS:2005:286 art. 6-ter] «puo' avvalersi di sub-vettori nel caso in cui le parti concordino, alla stipulazione del
    contratto o nel corso dell'esecuzione dello stesso, di ricorrere alla sub-vettura»
    [DLGS:2005:286 art. 6-ter] «In mancanza dell'accordo di cui al comma 1, in caso di affidamento da parte del vettore di
    eventuale sub-vettura il contratto puo' essere risolto per inadempimento, fatto salvo il pagamento del compenso pattuito
    per le prestazioni gia' eseguite.»
    [DLGS:2005:286 art. 6-ter] «Il sub-vettore non puo' a sua volta affidare ad altro vettore lo svolgimento della prestazione
    di trasporto. In caso di violazione di tale divieto il relativo contratto e' nullo, fatto salvo il pagamento del compenso
    pattuito per le prestazioni gia' eseguite.»
    [DLGS:2005:286 art. 6-ter] «ciascuna di peso non superiore a 50 quintali, con servizi che implicano la rottura del
    carico», «e' concessa la facolta' di avvalersi per l'esecuzione, in tutto o in parte, delle prestazioni di trasporto di
    uno o piu' sub-vettori dopo ogni rottura di carico»
    Reading adopted: this faculty needs no agreement with the client; the other reading is that it only allows several
    subcarriers in turn. Whether a subcarrier who does groupage has it too the text does not say. -/
def handoverEffect (h : Handover) (groupage : Bool) : Option Effect :=
  match h with
  | .byCarrier agreed => some (if agreed || groupage then .stands else .terminable)
  | .bySubcarrier => if groupage then none else some .void

/-- Whether consignments are light enough for groupage; 50 quintals are 5000 kilograms. -/
def groupageWeights (consignmentsKg : List Nat) : Bool := consignmentsKg.all (· ≤ 5000)

/-- Consent of the client repairs the first step, never the second: `Handover` has no place for it there. -/
theorem second_step_is_void (agreed : Bool) :
    handoverEffect .bySubcarrier false = some .void ∧ handoverEffect (.byCarrier agreed) false ≠ some .void := by
  cases agreed <;> decide

/-- Pay of the next carrier for what he performed under the void contract: that of the first subcarrier, whatever the two
    had agreed.
    [DLGS:2005:286 art. 6-ter] «il sub-vettore successivo al primo ha diritto a percepire il compenso gia' previsto per il primo
    sub-vettore il quale, in caso di giudizio, e' tenuto a esibire la propria fattura a semplice richiesta» -/
def payOfNextCarrier (firstSubcarriersPay _agreedWithNext : NatCents) : NatCents := firstSubcarriersPay

/-- So the first subcarrier earns no margin on work he passed on. -/
theorem no_margin_on_void_handover (first agreed : NatCents) : first - payOfNextCarrier first agreed = 0 :=
  Nat.sub_self _

/-! ## The client answers for the carrier's debts -/

/-- Whether the certificate on contributions is recent enough at the conclusion of the contract.
    [DL:2008:112 art. 83-bis] «un'attestazione rilasciata dagli enti previdenziali, di data non anteriore a tre mesi, dalla
    quale risulti che l'azienda e' in regola ai fini del versamento dei contributi assicurativi e previdenziali»
    Once the central committee of the register has adopted its resolution, the check is made on its portal instead:
    [DL:2008:112 art. 83-bis] «e' assolta dal committente mediante accesso ad apposita sezione del portale internet». -/
def certificateRecent (issued concluded : Date) : Bool := decide (concluded ≤ plainExpiry issued (.months 3))

inductive Debt where
  | wages
  | contributions
  | insurancePremiums
  /-- Administrative penalties for not paying the first three. -/
  | penalties
  | taxes
  /-- Breaches of the road code in the performance of this carriage. -/
  | roadCodeBreaches
  deriving DecidableEq, Repr

/-- Whether the client bears a debt of the carrier or of a subcarrier, for the services received while the contract lasted.
    `checked`: the regularity of the carrier was checked before the conclusion.
    [DL:2008:112 art. 83-bis] «il committente e' tenuto a verificare preliminarmente alla stipulazione del contratto tale
    regolarita'», «In tal caso il committente non assume gli oneri di cui ai commi 4-ter e 4-quinquies.»
    [DL:2008:112 art. 83-bis] «e' obbligato in solido con il vettore, nonche' con ciascuno degli eventuali sub-vettori, entro il
    limite di un anno dalla cessazione del contratto di trasporto, a corrispondere ai lavoratori i trattamenti retributivi,
    nonche' i contributi previdenziali e i premi assicurativi agli enti competenti, dovuti limitatamente alle prestazioni
    ricevute nel corso della durata del contratto di trasporto, restando escluso qualsiasi obbligo per le sanzioni
    amministrative di cui risponde solo il responsabile dell'inadempimento»
    [DL:2008:112 art. 83-bis] «In caso di contratto di trasporto stipulato in forma non scritta il committente che non esegue la
    verifica», «si assume anche gli oneri relativi all'inadempimento degli obblighi fiscali e alle violazioni del codice
    della strada»
    The carrier bears the same burden towards his subcarrier: [DLGS:2005:286 art. 6-ter] «Il vettore assume gli oneri e le
    responsabilita' gravanti sul committente connessi alla verifica della regolarita' del sub-vettore», and so does a subcarrier who
    passes the work on against the ban. -/
def clientBears (checked written : Bool) : Debt → Bool
  | .wages | .contributions | .insurancePremiums => !checked
  | .penalties => false
  | .taxes | .roadCodeBreaches => !checked && !written

/-- The check frees from everything; without it the written form still keeps taxes and road breaches away. -/
theorem check_and_form (d : Debt) (w : Bool) :
    clientBears true w d = false ∧ (clientBears false false d ≠ clientBears false true d ↔ d = .taxes ∨ d = .roadCodeBreaches) := by
  cases d <;> cases w <;> decide

/-- Last day on which the client answers for wages, contributions and premiums; for taxes and road breaches the text names
    no time limit. -/
def clientBoundUntil (contractEnded : Date) : Debt → Option Date
  | .wages | .contributions | .insurancePremiums => some (plainExpiry contractEnded (.years 1))
  | .penalties | .taxes | .roadCodeBreaches => none

/-! ## Direct action for the price -/

/-- What a carrier who worked for another carrier can claim from anyone up the chain who ordered the carriage. `share`: the
    share of the price agreed. The text does not say whether one who already paid his own carrier is freed: it gives him
    recourse against that carrier.
    [DLGS:2005:286 art. 7-ter] «ha azione diretta per il pagamento del corrispettivo nei confronti di tutti coloro che hanno
    ordinato il trasporto, i quali sono obbligati in solido nei limiti delle sole prestazioni ricevute e della quota di
    corrispettivo pattuita, fatta salva l'azione di rivalsa di ciascuno nei confronti della propria controparte
    contrattuale» -/
def directClaim (unpaid forServicesReceived share : NatCents) : NatCents := min unpaid (min forServicesReceived share)

/-! ## Term of payment -/

/-- Whether a term of payment stands. `daysFromIssue`: counted from the day the invoice was issued; `sectorAccord`: it rests
    on a voluntary agreement of the sector between associations of carriers and of clients; `general`: the answer of the general
    rule on commercial transactions for the same term, `Interest.TermClause.validByDecree`.
    [DL:2008:112 art. 83-bis] «Ferma restando l'applicazione delle disposizioni di cui al decreto legislativo 9 ottobre 2002, n.
    231, il termine di pagamento del corrispettivo relativo ai contratti di trasporto di merci su strada non puo', comunque,
    essere superiore a sessanta giorni, decorrenti dalla data di emissione della fattura da parte del creditore. E' esclusa
    qualsiasi diversa pattuizione tra le parti, scritta o verbale, che non sia basata su accordi volontari di settore»
    The same holds for [DL:2008:112 art. 83-bis] «prestazioni fatturate dagli operatori della filiera, diversi dai vettori, che
    partecipano al servizio di trasporto di merci su strada». -/
def paymentTermStands (daysFromIssue : Nat) (sectorAccord : Bool) (general : Option Bool) : Option Bool :=
  if 60 < daysFromIssue && !sectorAccord then some false else general

/-- Ninety days agreed expressly and found fair stand between undertakings in general, not for road haulage. -/
theorem ninety_days (sme allSme : Bool) :
    (Interest.TermClause.mk 90 true false false false sme allSme .denied).validByDecree = some true ∧
    paymentTermStands 90 false (Interest.TermClause.mk 90 true false false false sme allSme .denied).validByDecree = some false := by
  cases sme <;> cases allSme <;> decide

/-- The sixty days are only an upper bound: a term within them must still pass the general rule. -/
theorem within_sixty_days (n : Nat) (a : Bool) (g : Option Bool) (h : n ≤ 60) : paymentTermStands n a g = g := by
  have : ¬ 60 < n := by omega
  simp [paymentTermStands, this]

/-- Last day for paying at the end of the longest term. A term for performance: a last day that is a holiday is put off
    (art. 1187 of the Civil Code). -/
def latestPayment (issued : Date) : Date := civilExpiry issued (.days 60)

/-- Fine for paying late, besides interest on arrears (`Interest.latePaymentRate`), by the days from the issue of the invoice
    to the payment. `none` if a longer term based on a sector accord was still running: the sentence on the ninetieth day has no
    exception for it, but it speaks of a debtor who owes interest on arrears.
    [DL:2008:112 art. 83-bis] «Ove il pagamento del corrispettivo avvenga oltre il novantesimo giorno dalla data di emissione
    della fattura, oltre agli interessi moratori, al committente debitore si applicano le sanzioni di cui al comma 14.»
    [DL:2008:112 art. 83-bis] «consegue la sanzione amministrativa pecuniaria pari al 10 per cento dell'importo della fattura e
    comunque non inferiore a 1.000 euro» -/
def lateFine (invoice : NatCents) (paidAfter : Nat) (accordTerm : Option Nat) : Option NatCents :=
  if paidAfter ≤ 90 then some 0
  else if paidAfter ≤ accordTerm.getD 0 then none
  else some (max (euros 1000) (applyBpsFloor invoice 1000))

/-- For an invoice below a thousand euros the fine is greater than the debt; from ten thousand on it is a tenth. -/
theorem fine_on_small_invoices (invoice : NatCents) (d : Nat) (h : 90 < d) :
    (invoice < euros 1000 → ∃ f, lateFine invoice d none = some f ∧ invoice < f) ∧
    (euros 10000 ≤ invoice → lateFine invoice d none = some (applyBpsFloor invoice 1000)) := by
  have h1 : ¬ d ≤ 90 := by omega
  have h2 : ¬ d ≤ 0 := by omega
  simp only [lateFine, h1, h2, Option.getD_none, ite_false, euros, applyBpsFloor]
  dsimp only [NatCents] at *
  constructor
  · intro hi
    exact ⟨_, rfl, by omega⟩
  · intro hi
    congr 1
    omega

/-! ## Other clauses -/

inductive Clause where
  /-- Manner or conditions of performance contrary to the rules on road safety. -/
  | contraryToRoadSafety (found : Finding)
  /-- The carrier is to bear the fines imposed on client, loader or owner for breaches of road safety. -/
  | shiftsFinesToCarrier
  /-- No direct action of the subcarrier for his price. -/
  | noDirectAction (sectorAccord : Bool)
  /-- Client and consignee agreed on the return of packaging or handling units, and the carrier is to answer if the consignee
      refuses. -/
  | carrierAnswersForPallets
  deriving DecidableEq, Repr

/-- Whether the clause stands; `none` if it has to be assessed or the text does not say.
    [DLGS:2005:286 art. 4] «Sono nulle le clausole dei contratti di trasporto che comportano modalita' e condizioni di esecuzione
    delle prestazioni contrarie alle norme sulla sicurezza della circolazione stradale.»
    [DLGS:2005:286 art. 7] «Sono nulli e privi di effetti gli atti ed i comportamenti diretti a far gravare sul vettore le
    conseguenze economiche delle sanzioni applicate al committente, al caricatore ed al proprietario della merce in conseguenza
    della violazione delle norme sulla sicurezza della circolazione.»
    [DLGS:2005:286 art. 7-ter] «E' esclusa qualsiasi diversa pattuizione, che non sia basata su accordi volontari di settore»
    [DLGS:2005:286 art. 11-bis] «Qualora il committente e il destinatario della merce si siano accordati per la riconsegna degli
    imballaggi o delle unita' di movimentazione, il vettore non e' responsabile per il rifiuto di restituzione da parte del
    destinatario di unita' di movimentazione di numero o di qualita' inferiore rispetto a quelle con cui e' stato effettuato il
    trasporto, ed ha comunque diritto ad un compenso per ogni prestazione accessoria eseguita»: the article does not say
    that a clause to the contrary is void. -/
def Clause.stands : Clause → Option Bool
  | .contraryToRoadSafety f => f.decide false true
  | .shiftsFinesToCarrier => some false
  | .noDirectAction accord => some accord
  | .carrierAnswersForPallets => none

/-- Whether the carrier has a duty of his own, without an agreement, to bring packaging or handling units back; `none` if the goods
    were not packed or stowed by ancillary services of persons acting for the carrier: the sentence is only on that case.
    [DLGS:2005:286 art. 11-bis] «Nell'ipotesi in cui la merce da trasportare sia imballata, oppure stivata su apposite unita' per
    la sua movimentazione per mezzo di servizi ancillari resi da soggetti che, nell'esecuzione del trasporto, abbiano agito
    nell'esercizio delle loro funzioni in favore del vettore»
    [DLGS:2005:286 art. 11-bis] «non ha alcun obbligo di gestione e non e' tenuto alla restituzione degli imballaggi o delle unita'
    di movimentazione utilizzate» -/
def mustReturnPallets (byServicesForCarrier : Bool) : Option Bool := if byServicesForCarrier then some false else none

/-! ## Fines of the client for the driver's breaches -/

/-- What the police find after a driver broke a speed limit or the rules on driving and rest. -/
structure Check where
  written : Bool
  /-- Written instructions are on board. -/
  instructionsOnBoard : Bool
  /-- The contract (if written) or the instructions cannot be followed without breaking the rule. -/
  incompatible : Bool
  deriving DecidableEq, Repr

/-- Whether the client is fined with the driver.
    [DLGS:2005:286 art. 7] «qualora le modalita' di esecuzione della prestazione, previste nella documentazione contrattuale,
    risultino incompatibili con il rispetto, da parte del conducente, delle norme sulla sicurezza della circolazione stradale
    violate»
    [DLGS:2005:286 art. 7] «Quando il contratto di trasporto non sia stato stipulato in forma scritta, anche mediante richiamo ad
    un accordo di diritto privato concluso ai sensi dell'articolo 5», «In mancanza delle istruzioni di cui sopra a bordo del
    veicolo, al vettore ed al committente si applicano le sanzioni amministrative pecuniarie previste per le violazioni
    contestate al conducente. Le stesse sanzioni sono altresi' applicate al vettore e al committente quando le istruzioni di
    trasporto sono incompatibili con il rispetto delle predette norme.»
    Reading adopted: in the first rule the words «che abbiano fornito istruzioni al conducente» describe the loader and the
    owner of the goods; they can also be read of the client.
    For written contracts the breach can also be one of the rules on size, weight or load (art. 7(6)). A written contract that is not
    produced when the authority asks for it leads to the same fines: [DLGS:2005:286 art. 8] «Le stesse sanzioni sono irrogate in
    caso di mancata presentazione della documentazione richiesta entro il termine indicato». -/
def clientFined (c : Check) : Bool :=
  if c.written then c.incompatible else !c.instructionsOnBoard || c.incompatible

/-- Paragraph 4 of art. 7, the part for contracts not in written form, applies. -/
def paragraph4Applies (c : Check) : Bool := !c.written

/-- The exemption for sensitive goods entrusted to a certified carrier.
    [DLGS:2005:286 art. 11] «le disposizioni di cui all'articolo 7, commi 4 e 5, non si applicano ai trasporti di merci su strada di
    cui al comma 1, laddove il committente abbia concluso in forma scritta il contratto di trasporto con vettore in possesso di
    specifica certificazione di qualita'» -/
def certifiedExemption (c : Check) (certified : Bool) : Bool := c.written && certified

/-- FINDING: if "written form" means the same in both articles, the exemption of art. 11(2) never has an effect. It asks for a
    contract in written form and then takes away art. 7(4) and (5), which apply only to contracts that are not in written form.
    It has some effect only if a signed contract that lacks an element, and so counts as unwritten by art. 6(6), is still written
    for art. 11(2); the text does not say so. -/
theorem exemption_is_empty (c : Check) (certified : Bool) :
    (paragraph4Applies c && certifiedExemption c certified) = false := by
  cases hw : c.written <;> simp [paragraph4Applies, certifiedExemption, hw]

/-! ## Agreements between associations -/

/-- An agreement of private law between associations of carriers and of users. -/
structure Accord where
  goodsCategory : Bool
  writtenFormRequired : Bool
  regularCarrierRequired : Bool
  liabilityForSafety : Bool
  declarationOnLabourAndGoods : Bool
  months : Nat
  controlBody : Bool
  conciliation : Bool
  deriving DecidableEq, Repr

/-- Whether the agreement has the essential elements. What follows if one is missing the article does not say.
    [DLGS:2005:286 art. 5] «Elementi essenziali degli accordi di cui al presente articolo sono: a) indicazione della categoria
    merceologica alla quale sono applicabili; b) previsione della obbligatorieta' della forma scritta dei contratti di
    trasporto stipulati in conformita' degli accordi stessi», «f) durata predeterminata, comunque non superiore al triennio,
    con possibilita' di proroga tacita, salvo disdetta da comunicarsi entro un congruo periodo di tempo anteriore alla
    scadenza» and the other letters -/
def Accord.complete (a : Accord) : Bool :=
  a.goodsCategory && a.writtenFormRequired && a.regularCarrierRequired && a.liabilityForSafety &&
  a.declarationOnLabourAndGoods && decide (0 < a.months ∧ a.months ≤ 36) && a.controlBody && a.conciliation

/-- First day in force. [DLGS:2005:286 art. 5] «Gli accordi entrano in vigore dieci giorni dopo la notifica degli stessi, da
    effettuarsi a cura delle organizzazioni firmatarie, al Ministero» -/
def accordInForceFrom (notified : Date) : Date := notified.addDays 10

theorem accord_at_most_three_years (a : Accord) (h : a.complete = true) : a.months ≤ 36 := by
  simp only [Accord.complete, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

end ItalianLaw.Business.RoadHaulage
