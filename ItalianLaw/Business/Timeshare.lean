import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Public.Days
import ItalianLaw.Business.Months

/-!
# Timeshare, long-term holiday products, resale and exchange

The four contracts between a trader and a consumer that artt. 69–81-bis of the Consumer Code govern: which contracts they
are, form and content, bank guarantee, withdrawal, the ban on payments in advance, instalments, contracts that end with
the main one, void clauses, fines.

    COVERS DLGS:2005:206 69-81
    LEFT OUT DLGS:2005:206 69: definitions of consumer, trader, durable medium and codes of conduct
    LEFT OUT DLGS:2005:206 79, 80: remedies before authorities and courts, codes of conduct, mediation; nothing on the contract
    LEFT OUT DLGS:2005:206 81: how violations are found (reference to art. 66)

What the text requires without saying what follows for the contract (language, content, copy, payments in advance) is
modelled as a duty with, at most, its fine; no nullity is added.
-/

namespace ItalianLaw.Business.Timeshare

open ItalianLaw.Core

/-! ## The four contracts -/

inductive Kind where
  | timeshare
  /-- Long-term holiday product: mainly the right to discounts or other benefits on accommodation. -/
  | holidayProduct
  | resale
  | exchange
  deriving DecidableEq, Repr

/-- Whether the chapter governs a contract of this kind between a trader and a consumer. `months`: its duration in
    months, a part of a month counted as a whole one;
    `renewalMonths`: what tacit renewal or extension under its clauses can add; `periods`: periods of occupation.
    [DLGS:2005:206 art. 69] «un contratto di durata superiore a un anno tramite il quale un consumatore acquisisce a titolo
    oneroso il diritto di godimento su uno o piu' alloggi per il pernottamento per piu' di un periodo di occupazione», «un
    contratto di durata superiore a un anno ai sensi del quale un consumatore acquisisce a titolo oneroso essenzialmente il
    diritto di ottenere sconti o altri vantaggi relativamente ad un alloggio», «un contratto ai sensi del quale un operatore
    assiste a titolo oneroso un consumatore nella vendita o nell'acquisto di una multiproprieta' o di un prodotto per le
    vacanze di lungo termine», «un contratto ai sensi del quale un consumatore partecipa a titolo oneroso a un sistema di
    scambio»
    [DLGS:2005:206 art. 69] «si tiene conto di qualunque disposizione del contratto che ne consenta il rinnovo tacito o la
    proroga» -/
def governed (k : Kind) (onerous : Bool) (months renewalMonths periods : Nat) : Bool :=
  onerous && match k with
    | .timeshare => decide (12 < months + renewalMonths) && decide (1 < periods)
    | .holidayProduct => decide (12 < months + renewalMonths)
    | .resale | .exchange => true

/-- A contract for one year falls under the chapter as soon as a clause lets it be extended, by however little. -/
theorem extension_clause_counts (r p : Nat) (h : 1 < p) :
    governed .timeshare true 12 0 p = false ∧ (governed .timeshare true 12 r p = true ↔ 0 < r) := by
  simp [governed, h]

/-- Whether an offer may be presented as an investment.
    [DLGS:2005:206 art. 70] «Una multiproprieta' o un prodotto per le vacanze di lungo termine non sono commercializzati o
    venduti come investimenti.»
    At an event the trader «indica chiaramente nell'invito lo scopo commerciale e la natura dell'evento», and every
    advertisement tells how to get the information of art. 71(1). -/
def mayBeSoldAsInvestment : Kind → Bool
  | .timeshare | .holidayProduct => false
  | .resale | .exchange => true

/-! ## Form -/

structure Document where
  written : Bool
  /-- On paper or another durable medium. -/
  durable : Bool
  /-- In Italian, and in the official Union language of the consumer's State of residence or citizenship, at the consumer's
      choice. -/
  languages : Bool
  deriving DecidableEq, Repr

/-- Whether the contract stands as to its form; `none`: the text does not decide.
    [DLGS:2005:206 art. 72] «Il contratto deve essere redatto per iscritto, a pena di nullita', su carta o altro supporto
    durevole, nella lingua italiana e in una delle lingue dello Stato dell'Unione europea in cui il consumatore risiede oppure
    di cui e' cittadino, a sua scelta, purche' si tratti di una lingua ufficiale della Unione europea.»
    The words on nullity stand after «per iscritto» and before the medium and the languages: whether a written contract on
    another medium or in the wrong language is void too can be read both ways.
    For a specific building in another State of the Union the trader also gives «una traduzione conforme del contratto nella
    lingua dello Stato dell'Unione europea in cui e' situato l'immobile». -/
def Document.valid (d : Document) : Option Bool :=
  if !d.written then some false else if d.durable && d.languages then some true else none

/-- A finding common to all readings of an ambiguous text: `none` if they differ. -/
def agreed : List Bool → Option Bool
  | [] => none
  | b :: rest => if rest.all (· == b) then some b else none

structure Trader where
  /-- A company with share capital (*societa' di capitali*). -/
  capitalCompany : Bool
  paidUpCapital : NatCents
  /-- Registered office in Italy. -/
  registeredOffice : Bool
  /-- Secondary offices in Italy. -/
  branches : Bool
  deriving DecidableEq, Repr

/-- Whether the trader must give a bank or insurance guarantee for the timeshare; `none` if the readings differ.
    [DLGS:2005:206 art. 72-bis] «L'operatore non avente la forma giuridica di societa' di capitali ovvero con un capitale
    sociale versato inferiore a 5.500.000 euro e non avente sede legale e sedi secondarie nel territorio dello Stato e'
    obbligato a prestare idonea fideiussione bancaria o assicurativa a garanzia della corretta esecuzione del contratto. 2.
    L'operatore e' in ogni caso obbligato a prestare fideiussione bancaria o assicurativa allorquando l'alloggio oggetto del
    contratto di multiproprieta' sia in corso di costruzione»
    Two doubts: whether the lack of offices in Italy («e non avente») is asked of both kinds of trader or only of the
    company with little capital; and whether it takes the lack of both sorts of offices or of one. All four readings are
    tried. -/
def guaranteeRequired (t : Trader) (underConstruction : Bool) : Option Bool :=
  if underConstruction then some true
  else
    let small := t.capitalCompany && decide (t.paidUpCapital < euros 5500000)
    let absences := [!t.registeredOffice && !t.branches, !t.registeredOffice || !t.branches]
    agreed <| absences.flatMap fun absent => [(!t.capitalCompany || small) && absent, !t.capitalCompany || (small && absent)]

/-- A building not finished always needs the guarantee; a company with enough capital otherwise never does. -/
theorem guarantee_by_capital (t : Trader) (h : t.capitalCompany = true) (hc : euros 5500000 ≤ t.paidUpCapital) :
    guaranteeRequired t true = some true ∧ guaranteeRequired t false = some false := by
  have : ¬ t.paidUpCapital < euros 5500000 := Nat.not_lt.mpr hc
  refine ⟨rfl, ?_⟩
  simp [guaranteeRequired, agreed, h, this]

/-- FINDING: for a partnership or a sole trader established in Italy the text does not settle whether the guarantee is
    needed, and with it whether a contract that does not mention one is void. -/
theorem partnership_in_italy_unsettled (c : NatCents) : guaranteeRequired ⟨false, c, true, true⟩ false = none := by
  simp [guaranteeRequired, agreed]

/-- Whether a timeshare contract stands as to form and guarantee.
    [DLGS:2005:206 art. 72-bis] «Delle fideiussioni deve farsi espressa menzione nel contratto di multiproprieta' a pena di
    nullita'.» -/
def timeshareStands (d : Document) (required : Option Bool) (guaranteeMentioned : Bool) : Option Bool :=
  match d.valid, guaranteeMentioned, required with
  | some false, _, _ => some false
  | _, false, some true => some false
  | v, true, _ => v
  | v, false, some false => v
  | _, false, none => none

/-- A building under construction and no word of the guarantee: void, whoever the trader is and however the contract is
    written. -/
theorem unmentioned_guarantee_voids (d : Document) (t : Trader) :
    timeshareStands d (guaranteeRequired t true) false = some false := by
  rcases d with ⟨w, m, l⟩
  cases w <;> cases m <;> cases l <;> rfl

/-! ## Content -/

/-- What the contract has to contain or to come with. -/
inductive Item where
  /-- The information of the form for this kind of contract (art. 71, par. 1). -/
  | information
  /-- Identity, residence and signature of each party. -/
  | partiesAndSignatures
  | dateAndPlace
  /-- The clauses on withdrawal, its period and the ban on payments in advance, signed apart by the consumer. -/
  | clausesSignedApart
  /-- The separate form for withdrawal. -/
  | withdrawalForm
  | copyForConsumer
  deriving DecidableEq, Repr

/-- [DLGS:2005:206 art. 72] «Le informazioni di cui all'articolo 71, comma 1, costituiscono parte integrante e sostanziale del
    contratto», «l'identita', il luogo di residenza e la firma di ciascuna delle parti», «la data e il luogo di conclusione del
    contratto», «le quali devono essere sottoscritte separatamente dal consumatore. Il contratto include un formulario
    separato di recesso», «Il consumatore riceve una copia o piu' copie del contratto all'atto della sua conclusione.» -/
def requiredItems : List Item :=
  [.information, .partiesAndSignatures, .dateAndPlace, .clausesSignedApart, .withdrawalForm, .copyForConsumer]

/-- What is missing. The article does not say that the contract is void for it; two of the items move the end of the
    withdrawal period (`Papers.withdrawalEnd`). -/
def missing (present : List Item) : List Item := requiredItems.filter (!present.contains ·)

/-- Whether the information given before the contract is given rightly. `clear`: clear, accurate and sufficient. `languages`: in
    Italian and in the language chosen by the consumer, as for the contract.
    [DLGS:2005:206 art. 71] «In tempo utile prima che il consumatore sia vincolato da un contratto o da un'offerta», «in
    maniera chiara e comprensibile, informazioni accurate e sufficienti», «sono fornite a titolo gratuito dall'operatore su
    carta o altro supporto durevole facilmente accessibile al consumatore», «sono redatte nella lingua italiana e in una delle
    lingue dello Stato dell'Unione europea in cui il consumatore risiede oppure di cui e' cittadino» -/
def informationRight (inGoodTime clear : Finding) (free durable languages : Bool) : Option Bool :=
  if !(free && durable && languages) then some false
  else match inGoodTime, clear with
    | .denied, _ | _, .denied => some false
    | .established, .established => some true
    | _, _ => none

/-- Whether the contract may depart from the information given before.
    [DLGS:2005:206 art. 72] «non possono essere modificate salvo qualora vi sia l'accordo esplicito delle parti oppure qualora
    le modifiche siano causate da circostanze eccezionali e imprevedibili, indipendenti dalla volonta' dell'operatore, le cui
    conseguenze non avrebbero potuto essere evitate neanche con la dovuta diligenza. Tali modifiche, indicate espressamente
    nel contratto, sono comunicate al consumatore su carta o altro supporto durevole a lui facilmente accessibile, prima della
    conclusione del contratto.» -/
def informationMayChange (explicitAgreement : Bool) (exceptional : Finding) (statedAndToldBefore : Bool) : Option Bool :=
  if !statedAndToldBefore then some false
  else if explicitAgreement then some true
  else exceptional.decide true false

/-! ## Withdrawal -/

/-- When the consumer got the papers. -/
structure Papers where
  concluded : Date
  /-- Day on which the consumer got the contract. -/
  received : Date
  /-- Day on which the consumer got the filled-in withdrawal form, if ever. -/
  form : Option Date
  /-- Day on which the consumer got the information of art. 71, if ever. -/
  information : Option Date
  deriving DecidableEq, Repr

/-- [DLGS:2005:206 art. 73] «dal giorno della conclusione del contratto definitivo o del contratto preliminare», «dal giorno in
    cui il consumatore riceve il contratto definitivo o il contratto preliminare, se posteriore alla data di cui alla lettera
    a)» -/
def Papers.start (p : Papers) : Date := Date.max p.concluded p.received

/-- End of the period with regard to one paper, due within `months` from the start. -/
def endFor (start : Date) (months : Nat) (handedOver : Option Date) : Date :=
  match handedOver with
  | some d => if d ≤ plainExpiry start (.months months) then (Date.max start d).addDays 14
      else (plainExpiry start (.months months)).addDays 14
  | none => (plainExpiry start (.months months)).addDays 14

/-- Last day of the period of withdrawal, for all four contracts.
    [DLGS:2005:206 art. 73] «un periodo di quattordici giorni, naturali e consecutivi, per recedere, senza specificare il
    motivo», «dopo un anno e quattordici giorni a decorrere dalla data di cui al comma 2 del presente articolo se il formulario
    di recesso separato previsto all'articolo 72, comma 4, non e' stato compilato dall'operatore e consegnato al consumatore
    per iscritto», «dopo tre mesi e quattordici giorni a partire dalla data di cui al comma 2 del presente articolo se le
    informazioni di cui all'articolo 71, comma 1», «non sono state fornite al consumatore per iscritto», «entro un anno dalla
    data di cui al comma 2 del presente articolo, il periodo di recesso inizia a decorrere dal giorno in cui il consumatore
    riceve tale formulario», «entro tre mesi dal giorno di cui al comma 2 del presente articolo, il periodo di recesso inizia
    a decorrere dal giorno in cui il consumatore riceve tali informazioni»
    Reading adopted: if both papers are missing or late, the later of the two ends holds. By the other reading, that the
    earlier one is enough, a trader who withholds the information besides the form would shorten the period.
    FINDING, in the wording only: the form is in paragraph 6 of art. 72, not in paragraph 4, and the article speaks of annexes
    III to VI where art. 71 names II-bis to II-quinquies; art. 74 repeats the first error and looks for the form in annex VII,
    where art. 72 names II-sexies; art. 72 names art. 76 for the ban on payments in advance, which is in
    art. 75. -/
def Papers.withdrawalEnd (p : Papers) : Date :=
  Date.max (endFor p.start 12 p.form) (endFor p.start 3 p.information)

private theorem lt_of_not_le' {a b : Date} (h : ¬ a ≤ b) : b ≤ a := by
  have h' : ¬ a.toEpochDays ≤ b.toEpochDays := h
  show b.toEpochDays ≤ a.toEpochDays
  omega

private theorem endFor_ge (s : Date) (hr : Real s) (hm : Public.Modern s) (n : Nat) (g : Option Date) :
    s.addDays 14 ≤ endFor s n g := by
  have key : ∀ d : Date, s ≤ d → s.addDays 14 ≤ d.addDays 14 := by
    intro d h
    have h' : s.toEpochDays ≤ d.toEpochDays := h
    unfold Public.Modern at hm
    show (s.addDays 14).toEpochDays ≤ (d.addDays 14).toEpochDays
    rw [Public.toEpochDays_addDays _ _ (by omega), Public.toEpochDays_addDays _ _ (by omega)]
    omega
  have late : s ≤ plainExpiry s (.months n) := by
    have := addMonths_ge s hr n
    show s.toEpochDays ≤ (s.addMonths n).toEpochDays
    omega
  unfold endFor
  split
  · split
    · exact key _ (Date.le_max_left _ _)
    · exact key _ late
  · exact key _ late

/-- Whatever papers come and when, the consumer never has less than fourteen days from the start. -/
theorem never_less_than_fourteen_days (p : Papers) (hr : Real p.start) (hm : Public.Modern p.start) :
    p.start.addDays 14 ≤ p.withdrawalEnd :=
  Date.le_trans (endFor_ge _ hr hm 12 p.form) (Date.le_max_left _ _)

/-- Without the form the year and fourteen days are had, whatever was done with the information. -/
theorem no_form_long_period (c r : Date) (i : Option Date) :
    (plainExpiry (Date.max c r) (.months 12)).addDays 14 ≤ Papers.withdrawalEnd ⟨c, r, none, i⟩ :=
  Date.le_max_left _ _

/-- All papers on 1 June 2026: until 15 June. No information: until 15 September. No form: until 15 June 2027. The form handed
    over on 1 March 2027: until 15 March 2027. -/
theorem withdrawal_examples :
    Papers.withdrawalEnd ⟨⟨2026, 6, 1⟩, ⟨2026, 6, 1⟩, some ⟨2026, 6, 1⟩, some ⟨2026, 6, 1⟩⟩ = ⟨2026, 6, 15⟩ ∧
    Papers.withdrawalEnd ⟨⟨2026, 6, 1⟩, ⟨2026, 6, 1⟩, some ⟨2026, 6, 1⟩, none⟩ = ⟨2026, 9, 15⟩ ∧
    Papers.withdrawalEnd ⟨⟨2026, 6, 1⟩, ⟨2026, 6, 1⟩, none, some ⟨2026, 6, 1⟩⟩ = ⟨2027, 6, 15⟩ ∧
    Papers.withdrawalEnd ⟨⟨2026, 6, 1⟩, ⟨2026, 6, 1⟩, some ⟨2027, 3, 1⟩, some ⟨2026, 6, 1⟩⟩ = ⟨2027, 3, 15⟩ := by
  decide +kernel

/-- An exchange contract offered together with a timeshare has the period of the latter.
    [DLGS:2005:206 art. 73] «Nel caso in cui il contratto di scambio sia offerto al consumatore contestualmente al contratto di
    multiproprieta', ai due contratti si applica un unico periodo di recesso conformemente al comma 1. Il periodo di recesso
    per i due contratti e' calcolato secondo le disposizioni del comma 2.»
    Reading adopted: the one period is counted from the papers of the timeshare; the text does not say from which of the
    two. -/
def exchangeEnd (offeredTogether : Bool) (timeshare exchange : Papers) : Date :=
  if offeredTogether then timeshare.withdrawalEnd else exchange.withdrawalEnd

/-- Whether a withdrawal is effective. `written`: on paper or a durable medium that proves the sending. `sent`: day of sending;
    that of arrival does not count.
    [DLGS:2005:206 art. 74] «si esercita dandone comunicazione scritta, su carta o altro supporto durevole che assicuri la prova
    della spedizione anteriore alla scadenza del periodo di recesso, alla persona indicata nel contratto o, in mancanza,
    all'operatore» -/
def withdrawalEffective (p : Papers) (written toRightPerson : Bool) (sent : Date) : Bool :=
  written && toRightPerson && decide (sent ≤ p.withdrawalEnd)

/-- What withdrawal costs the consumer, whatever the trader spent or did before it.
    [DLGS:2005:206 art. 74] «non sostiene alcuna spesa, non e' tenuto a pagare alcuna penalita', ne' e' debitore del valore
    corrispondente all'eventuale servizio reso prima del recesso», «pone fine all'obbligo delle parti di eseguire il
    contratto» -/
def withdrawalCost (_expenses _penalty _servicesRendered : NatCents) : NatCents := 0

/-- Another contract tied to the one withdrawn from. -/
inductive Tied where
  /-- Exchange contract accessory to it, or any other accessory contract. -/
  | accessory
  /-- Credit for the price, given by the trader or by a third person under an agreement with the trader. -/
  | credit
  deriving DecidableEq, Repr

/-- Whether it ends, at no cost, with the withdrawal from a contract of kind `k`.
    [DLGS:2005:206 art. 77] «L'esercizio da parte del consumatore del diritto di recesso dal contratto di multiproprieta' o dal
    contratto relativo a un prodotto per le vacanze di lungo termine comporta automaticamente e senza alcuna spesa per il
    consumatore la risoluzione di tutti i contratti di scambio ad esso accessori e di qualsiasi altro contratto accessorio. 2.
    Fatto salvo quanto previsto dagli articoli 125-ter e 125-quinquies del decreto legislativo 1° settembre 1993, n. 385», «il
    contratto di credito e' risolto senza costi per il consumatore qualora il consumatore eserciti il diritto di recesso dal
    contratto di multiproprieta', dal contratto relativo a prodotti per le vacanze di lungo termine, o dal contratto di
    rivendita o di scambio.» `none`: the article does not name the case. -/
def endsWith (k : Kind) : Tied → Option Bool
  | .credit => some true
  | .accessory => match k with
      | .timeshare | .holidayProduct => some true
      | .resale | .exchange => none

theorem credit_always_ends (k : Kind) : endsWith k .credit = some true := rfl

/-! ## Payments -/

/-- Whether the consumer may already be made to pay, give security, set money aside or acknowledge a debt on `day`.
    `resaleOver`: the sale has taken place or the resale contract has ended otherwise.
    [DLGS:2005:206 art. 75] «e' vietato qualunque versamento di danaro a titolo di acconto, prestazione di garanzie,
    l'accantonamento di denaro sotto forma di deposito bancario, il riconoscimento esplicito di debito od ogni altro onere da
    parte di un consumatore a favore dell'operatore o di un terzo prima della fine del periodo di recesso»; for resale «prima
    che la vendita abbia effettivamente luogo o che sia posta fine in altro modo al contratto di rivendita»
    The article does not say what becomes of the clause or of the money. -/
def advanceAllowed (k : Kind) (withdrawalEnd day : Date) (resaleOver : Bool) : Bool :=
  match k with
  | .resale => resaleOver
  | _ => decide (withdrawalEnd < day)

/-- For a resale the end of the withdrawal period changes nothing: nothing can be asked for before the sale or the end of the
    contract. -/
theorem resale_pays_after_sale (e d : Date) : advanceAllowed .resale e d false = false := rfl

/-- Whether a plan of payment for a long-term holiday product is lawful. `instalments`: the yearly ones, membership fees
    included, before any indexation provided for by law.
    [DLGS:2005:206 art. 76] «il pagamento e' effettuato secondo scadenze periodiche. E' vietato qualsiasi pagamento del prezzo
    specificato nel contratto che non sia conforme al piano di pagamento periodico concordato. I pagamenti, comprese le quote
    di affiliazione, sono ripartiti in rate annuali, ciascuna di pari valore, fermo restando gli adeguamenti riferiti ai
    sistemi di indicizzazione previsti dalla legge.» The whole price in one payment is not divided into instalments. -/
def planLawful : List NatCents → Bool
  | [] | [_] => false
  | first :: rest => rest.all (· == first)

/-- A larger first instalment is never lawful. -/
theorem no_large_first_instalment (first next : NatCents) (rest : List NatCents) (h : next < first) :
    planLawful (first :: next :: rest) = false := by
  have : next ≠ first := Nat.ne_of_lt h
  simp [planLawful, this]

/-- Latest day on which the trader may send the written request for an instalment.
    [DLGS:2005:206 art. 76] «almeno quattordici giorni, naturali e consecutivi, prima di ciascuna data di esigibilita'» -/
def requestBy (due : Date) : Date := due.addDays (-14)

/-- Whether the consumer can end a long-term holiday product without penalty at the `instalment`-th payment (1 = the first).
    [DLGS:2005:206 art. 76] «Fatto salvo quanto previsto dall'articolo 73, a partire dal secondo pagamento rateale, il consumatore
    puo' porre fine al contratto senza incorrere in penali dando preavviso all'operatore entro quattordici giorni, naturali e
    consecutivi, dalla ricezione della richiesta di pagamento per ciascuna rata.» -/
def mayEndAt (instalment : Nat) (requestReceived notice : Date) : Bool :=
  decide (2 ≤ instalment) && decide (notice ≤ plainExpiry requestReceived (.days 14))

/-! ## Clauses -/

inductive Clause where
  /-- The consumer gives up a right of this chapter, in the contract or in an added pact. -/
  | waiver
  /-- It limits the liability that falls on the trader. -/
  | limitsLiability
  /-- Another court than that of the residence or domicile of the consumer, for disputes on this chapter.
      `consumerInItaly`: that place is in Italy. -/
  | otherCourt (consumerInItaly : Bool)
  /-- By the guarantees of art. 72-bis the consumer must first act against the trader. Reading adopted: the text prints
      *esclusione* (exclusion), which gives no plain sense here; it is read as *escussione*, first recourse against the
      trader. -/
  | guarantorAfterTrader
  /-- Another law than the Italian one governs the contract. -/
  | foreignLaw
  deriving DecidableEq, Repr

/-- What the text says of a clause. -/
inductive Effect where
  | void
  /-- Contrary to the law; the text does not name the consequence. -/
  | notAllowed
  /-- It stands, but the consumer keeps the protection of this chapter. -/
  | standsWithProtection
  /-- Left to other rules.
      [DLGS:2005:206 art. 81-bis] «Le disposizioni del presente capo non escludono, ne' limitano i diritti che sono attribuiti
      al consumatore da altre norme dell'ordinamento giuridico. 2. Per quanto non previsto dal presente capo, si applicano le
      disposizioni del codice civile in tema di contratti.» -/
  | notDecided
  deriving DecidableEq, Repr

/-- [DLGS:2005:206 art. 78] «Sono nulle le clausole contrattuali o i patti aggiunti di rinuncia del consumatore ai diritti previsti
    dal presente capo o di limitazione delle responsabilita' previste a carico dell'operatore.» «la competenza territoriale
    inderogabile e' del giudice del luogo di residenza o di domicilio del consumatore, se ubicati nel territorio dello Stato.»
    «Ove le parti abbiano scelto di applicare ai contratti di cui al presente capo, una legislazione diversa da quella italiana,
    al consumatore devono comunque essere riconosciute le condizioni di tutela previste dal presente capo.» Paragraph 4, on the
    law of a State outside the Union, says when the protection of the whole code cannot be taken away either.
    [DLGS:2005:206 art. 72-bis] «Le garanzie di cui ai commi 1 e 2 non possono imporre al consumatore la preventiva esclusione
    dell'operatore.» -/
def Clause.effect : Clause → Effect
  | .waiver | .limitsLiability => .void
  | .otherCourt inItaly => if inItaly then .notAllowed else .notDecided
  | .guarantorAfterTrader => .notAllowed
  | .foreignLaw => .standsWithProtection

/-! ## Fines -/

/-- Duties of the trader, by article. -/
inductive Duty where
  /-- Art. 70, par. 1 and 2. -/
  | invitationAndAdvertising
  /-- Art. 70, par. 3. -/
  | notAsInvestment
  /-- Art. 71. -/
  | information
  /-- Art. 72. -/
  | formAndContent
  /-- Art. 72-bis. -/
  | guarantee
  /-- Art. 75. -/
  | noAdvancePayment
  /-- Art. 76. -/
  | instalments
  /-- Art. 77. -/
  | tiedContracts
  deriving DecidableEq, Repr

/-- Least and greatest fine for each violation, unless the fact is a crime; `none`: art. 81 does not name the duty.
    [DLGS:2005:206 art. 81] «Salvo che il fatto costituisca reato, l'operatore che contravviene alle norme di cui agli articoli 70,
    commi 1 e 2, 71, 72, 72-bis, 75, 76 e 77, e' punito, per ogni singola violazione, con la sanzione amministrativa pecuniaria da
    1.000 euro a 5.000 euro.» «la sanzione amministrativa accessoria della sospensione dall'esercizio dell'attivita' da 30 giorni a
    sei mesi all'operatore che abbia commesso una ripetuta violazione» -/
def Duty.fine : Duty → Option (NatCents × NatCents)
  | .notAsInvestment => none
  | _ => some (euros 1000, euros 5000)

/-- FINDING: selling a timeshare as an investment is forbidden by paragraph 3 of art. 70, but art. 81 fines only paragraphs 1 and
    2: of all the duties listed here it is the only one without a fine in this chapter. Art. 79 leaves the consumer the tools of
    art. 27, on unfair practices, which are not modelled. -/
theorem investment_ban_without_fine (d : Duty) : d.fine = none ↔ d = .notAsInvestment := by
  cases d <;> simp [Duty.fine]

end ItalianLaw.Business.Timeshare
