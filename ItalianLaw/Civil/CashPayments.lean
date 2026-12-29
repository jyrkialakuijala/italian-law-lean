import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Limits on cash

What may be paid in cash or in bearer securities, how cheques must be made out, and the fines. All of it concerns the
payment. These articles say nothing of the contract under which it is made, and art. 63 opens by leaving the effect of
the acts untouched: nothing here says that a contract, a clause or a payment is void.

    COVERS DLGS:2007:231 49-51, 63, 67-68
    LEFT OUT DLGS:2007:231 49: rest of paragraphs 1 (how an intermediary passes cash on), 9 and 11 (refund of the cover, data for the tax office)
    LEFT OUT DLGS:2007:231 51: who reports in case of cheques, and no duty for a transfer already reported as suspicious; only the time limit is used
    LEFT OUT DLGS:2007:231 65: the procedure of the fines, except when the early reduced payment is open
    LEFT OUT DLGS:2007:231 67: criteria to measure a fine; the reduction for lesser gravity in paragraph 2 names artt. 56 and 57, not 63
    LEFT OUT DL:2011:201 12: only the repeal of the rule on rents is used; paragraph 1 still prints a limit of 1 000 euros, older than paragraph 3-bis of art. 49

Periods before 1 July 2020 are not modelled.
-/

namespace ItalianLaw.Civil.CashPayments

open ItalianLaw.Core

/-! ## The limit -/

inductive Operation where
  /-- Any transfer between different persons, whatever its cause. -/
  | ordinary
  /-- Money remittance. -/
  | remittance
  /-- Spot exchange of currency by an authorized dealer. -/
  | currencyExchange
  deriving DecidableEq, Repr

/-- Value from which cash is forbidden; `none` before 1 July 2020.
    [DLGS:2007:231 art. 49] «E' vietato il trasferimento di denaro contante e di titoli al portatore in euro o in valuta
    estera, effettuato a qualsiasi titolo tra soggetti diversi, siano esse persone fisiche o giuridiche, quando il valore
    oggetto di trasferimento, e' complessivamente pari o superiore a 3.000 euro.»
    «A decorrere dal 1° luglio 2020 e fino al 31 dicembre 2022, il divieto di cui al comma 1 e la soglia di cui al comma 3
    sono riferiti alla cifra di 2.000 euro. A decorrere dal 1° gennaio 2023, il predetto divieto di cui al comma 1 e'
    riferito alla cifra di 5.000 euro.»
    «Per il servizio di rimessa di denaro», «la soglia e' di 1.000 euro», «Per la negoziazione a pronti di mezzi di
    pagamento in valuta», «la soglia e' di 3.000 euro». -/
def limit (o : Operation) (day : Date) : Option NatCents :=
  if day < ⟨2020, 7, 1⟩ then none
  else some <| match o with
    | .ordinary => if day < ⟨2023, 1, 1⟩ then euros 2000 else euros 5000
    | .remittance => euros 1000
    | .currencyExchange => if day < ⟨2023, 1, 1⟩ then euros 2000 else euros 3000

/-- FINDING: the figure of 3 000 euros in the first sentence of art. 49 governs no ordinary transfer since July 2020: the
    limit is in paragraph 3-bis. -/
theorem printed_figure_is_not_the_limit (day : Date) : limit .ordinary day ≠ some (euros 3000) := by
  unfold limit
  split
  · simp
  · dsimp only; split <;> decide

/-- Since 2023 currency dealers have a lower limit than everybody else; until then it was the same. -/
theorem exchange_limit_apart :
    limit .currencyExchange ⟨2022, 12, 31⟩ = limit .ordinary ⟨2022, 12, 31⟩ ∧
    limit .currencyExchange ⟨2023, 1, 1⟩ = some (euros 3000) ∧
    limit .ordinary ⟨2023, 1, 1⟩ = some (euros 5000) := by decide

/-- Who takes part in the transfer, as far as the text looks at it. -/
inductive Setting where
  | privateParties
  /-- One party is a bank, Poste Italiane, an electronic money or payment institution.
      [DLGS:2007:231 art. 49] «non si applicano ai trasferimenti in cui siano parte banche o Poste Italiane S.p.A., istituti
      di moneta elettronica e istituti di pagamento, nonche' ai trasferimenti tra gli stessi effettuati in proprio o per il
      tramite di vettori specializzati» -/
  | intermediary
  /-- Certificates of fund units, with one of the firms named in paragraph 14 as a party.
      [DLGS:2007:231 art. 49] «Le disposizioni di cui al comma 1 non si applicano ai trasferimenti di certificati
      rappresentativi di quote in cui siano parte banche, Poste Italiane S.p.A., SIM, SGR, SICAV, SICAF e imprese di
      assicurazione» -/
  | fundUnits
  /-- Payment to or by the State or another public body, or to the bailiff under art. 494 of the Code of Civil Procedure:
      other provisions decide.
      [DLGS:2007:231 art. 49] «Restano ferme le disposizioni relative ai pagamenti effettuati allo Stato o agli altri enti
      pubblici e alle erogazioni da questi comunque disposte verso altri soggetti. E' altresi' fatto salvo quanto previsto
      dall'articolo 494 del codice di procedura civile.» -/
  | publicBodyOrBailiff
  deriving DecidableEq, Repr

/-- A payment in cash or bearer securities for one operation. -/
structure Transfer where
  operation : Operation
  setting : Setting
  day : Date
  /-- The single payments, in cents. -/
  payments : List NatCents
  /-- Payer and payee are different persons. -/
  differentPersons : Bool
  /-- The payments appear artificially split. -/
  artificiallySplit : Finding
  deriving DecidableEq, Repr

/-- Whether the transfer is forbidden for a limit `l`.
    [DLGS:2007:231 art. 49] «Il trasferimento superiore al predetto limite, quale che ne sia la causa o il titolo, e' vietato
    anche quando e' effettuato con piu' pagamenti, inferiori alla soglia, che appaiono artificiosamente frazionati e puo'
    essere eseguito esclusivamente per il tramite di banche, Poste italiane S.p.a., istituti di moneta elettronica e istituti
    di pagamento» (with an exception for some of the latter).
    For a total that is exactly the limit and was artificially split: the first sentence forbids a value «complessivamente
    pari o superiore», the sentence on split payments one that is «superiore al predetto limite»: `none`.
    Reading adopted: payments that were not artificially split are each judged by itself, because the text adds payments up
    only in this case. By the other reading «complessivamente» would add up every payment for the same thing. -/
def forbiddenAt (l : NatCents) (payments : List NatCents) (split : Finding) : Option Bool :=
  if payments.any (l ≤ ·) then some true
  else if payments.sum < l then some false
  else match split with
    | .denied => some false
    | .unassessed => none
    | .established => if l < payments.sum then some true else none

/-- Whether art. 49 forbids the transfer. For a foreign tourist the raised `touristLimit` goes into `forbiddenAt` instead.
    `none` for a remittance with an intermediary as a party: paragraph 2 sets a limit for this service, paragraph 13 leaves out
    every transfer to which a payment institution is a party, and the text does not say how the two go together. -/
def Transfer.forbidden (t : Transfer) : Option Bool :=
  if !t.differentPersons then some false
  else match t.setting with
    | .intermediary => if t.operation = .remittance then none else some false
    | .fundUnits => some false
    | .publicBodyOrBailiff => none
    | .privateParties => (limit t.operation t.day).bind fun l => forbiddenAt l t.payments t.artificiallySplit

/-- A single payment is forbidden exactly from the limit on. -/
theorem single_payment (l x : NatCents) (f : Finding) : forbiddenAt l [x] f = some (decide (l ≤ x)) := by
  by_cases h : l ≤ x
  · simp [forbiddenAt, h]
  · have : x < l := Nat.lt_of_not_le h
    simp [forbiddenAt, h, this]

/-- Splitting below the limit never helps when the total stays above it and the split is found artificial. -/
theorem artificial_split_does_not_help (l : NatCents) (ps : List NatCents) (h : l < ps.sum) :
    forbiddenAt l ps .established = some true := by
  unfold forbiddenAt
  have : ¬ ps.sum < l := Nat.lt_asymm h
  split
  · rfl
  · simp

/-- Today: 4 999.99 euros may be paid in cash, 5 000 may not; of a price split artificially, two
    payments of 2 500 are not decided and two of 2 600 are forbidden. -/
theorem today_example :
    forbiddenAt (euros 5000) [499999] .denied = some false ∧
    forbiddenAt (euros 5000) [euros 5000] .denied = some true ∧
    forbiddenAt (euros 5000) [euros 2500, euros 2500] .established = none ∧
    forbiddenAt (euros 5000) [euros 2600, euros 2600] .established = some true := by decide

/-! ## Foreign tourists and rents -/

/-- A purchase of goods or services linked to tourism. -/
structure TouristPurchase where
  /-- The seller is one of those of artt. 22 and 74-ter of the VAT decree (retail trade, travel agencies). -/
  sellerNamed : Bool
  /-- The buyer is a natural person, not an Italian citizen, resident outside the State. -/
  foreignResident : Bool
  /-- The seller did what the rule asks: prior communication to the tax office, copy of the passport and declaration of the
      buyer, payment of the cash into an account on the first working day after. -/
  dutiesDone : Bool
  deriving DecidableEq, Repr

/-- Limit for such a purchase, for days up to 31 December 2026, where the version now in force of the rule (art. 3 of
    D.L. 16/2012) ends in the source used here; `none` where nothing is known.
    [DLGS:2007:231 art. 49] «dalle persone fisiche di cittadinanza diversa da quella italiana e che abbiano residenza fuori
    del territorio dello Stato, il limite per il trasferimento di denaro contante di cui all'articolo 49, comma 1, del
    decreto legislativo 21 novembre 2007, n. 231, e' elevato a 15.000 euro a condizione che il cedente del bene o il
    prestatore del servizio provveda ai seguenti adempimenti»
    «La disposizione di cui al comma 1 opera a condizione che i cedenti o i prestatori che intendono aderire alla disciplina
    del presente articolo inviino apposita comunicazione preventiva» -/
def touristLimit (p : TouristPurchase) (day : Date) : Option NatCents :=
  if p.sellerNamed && p.foreignResident && p.dutiesDone then
    if day < ⟨2020, 7, 1⟩ ∨ ⟨2026, 12, 31⟩ < day then none else some (euros 15000)
  else limit .ordinary day

/-- One missing formality of the seller brings the limit back from 15 000 to 5 000 euros. -/
theorem tourist_formalities (s f : Bool) :
    touristLimit ⟨true, true, true⟩ ⟨2026, 6, 1⟩ = some (euros 15000) ∧
    touristLimit ⟨s, f, false⟩ ⟨2026, 6, 1⟩ = some (euros 5000) := by
  cases s <;> cases f <;> decide

/-- The limit for the rent of a dwelling is the ordinary one. A note to art. 49 still prints a rule by
    which such rents had to be paid without cash whatever the amount, but that rule is repealed.
    [DL:2011:201 art. 12] «1.1. COMMA ABROGATO DALLA L. 28 DICEMBRE 2015, N. 208.» -/
def rentLimit (day : Date) : Option NatCents := limit .ordinary day

/-! ## Cheques, drafts, passbooks -/

/-- Whether a bank or postal cheque must name the payee and bear the clause of non-transferability.
    [DLGS:2007:231 art. 49] «Gli assegni bancari e postali emessi per importi pari o superiori a 1.000 euro devono recare
    l'indicazione del nome o della ragione sociale del beneficiario e la clausola di non trasferibilita'.» -/
def chequeMustBeBound (amount : NatCents) : Bool := decide (euros 1000 ≤ amount)

/-- Whether a banker's draft or money order must; below 1 000 euros the customer may ask otherwise in writing.
    [DLGS:2007:231 art. 49] «Gli assegni circolari, vaglia postali e cambiari sono emessi con l'indicazione del nome o della
    ragione sociale del beneficiario e la clausola di non trasferibilita'. 8. Il rilascio di assegni circolari, vaglia
    postali e cambiari, di importo inferiore a 1.000 euro puo' essere richiesto, per iscritto, dal cliente senza la clausola
    di non trasferibilita'.» -/
def draftMustBeBound (amount : NatCents) (askedInWriting : Bool) : Bool :=
  !(decide (amount < euros 1000) && askedInWriting)

/-- Whether a bank cheque without name or clause is a violation, from 2023 on.
    [DLGS:2007:231 art. 49] «I commi 5 e 7 dell'articolo 49 del decreto legislativo 21 novembre 2007, n. 231, si interpretano
    nel senso che costituiscono violazione l'emissione, il trasferimento e la presentazione all'incasso di assegni bancari e
    postali, di assegni circolari, vaglia postali e cambiari privi dell'indicazione del nome o della ragione sociale del
    beneficiario e della clausola di non trasferibilita' per importi pari o superiori al limite previsto dal comma 1, primo
    periodo.»
    Paragraph 5 asks for them from 1 000 euros; the interpretation, printed as a note, speaks of the limit of paragraph 1,
    which is printed as 3 000 euros and is 5 000 by paragraph 3-bis. How the two go together between the two figures is not said: `none`. -/
def unboundChequeViolates (amount : NatCents) : Option Bool :=
  if euros 5000 ≤ amount then some true
  else if euros 1000 ≤ amount then none
  else some false

/-- A cheque that lacks what paragraph 5 asks for, without being a violation by its interpretation for certain: exactly from
    1 000 to 5 000 euros. -/
theorem cheque_gap (a : NatCents) :
    (chequeMustBeBound a = true ∧ unboundChequeViolates a ≠ some true) ↔ euros 1000 ≤ a ∧ a < euros 5000 := by
  have e : euros 1000 ≤ euros 5000 := by decide
  unfold chequeMustBeBound unboundChequeViolates
  dsimp only [NatCents] at *
  split
  · simp; omega
  · split <;> simp <;> omega

/-- Whether a cheque to the drawer's own order may be passed to this holder.
    [DLGS:2007:231 art. 49] «Gli assegni bancari e postali emessi all'ordine del traente possono essere girati unicamente per
    l'incasso a una banca o a Poste Italiane S.p.A.» -/
def ownOrderChequeMayGoTo (bankOrPost forCollection : Bool) : Bool := bankOrPost && forCollection

/-- Stamp duty for cheque forms or drafts asked for without the clause.
    [DLGS:2007:231 art. 49] «Per ciascun modulo di assegno bancario o postale richiesto in forma libera ovvero per ciascun
    assegno circolare o vaglia postale o cambiario rilasciato in forma libera e' dovuta dal richiedente, a titolo di imposta
    di bollo, la somma di 1,50 euro.» -/
def freeFormDuty (forms : Nat) : NatCents := 150 * forms

/-- Whether a passbook or account may be issued or passed on.
    [DLGS:2007:231 art. 49] «e' ammessa esclusivamente l'emissione di libretti di deposito, bancari o postali, nominativi ed
    e' vietato il trasferimento di libretti di deposito bancari o postali al portatore che, ove esistenti, sono estinti dal
    portatore entro il 31 dicembre 2018»
    [DLGS:2007:231 art. 50] «L'apertura in qualunque forma di conti o libretti di risparmio in forma anonima o con
    intestazione fittizia nonche' l'emissione di prodotti di moneta elettronica anonimi e' vietata.» «L'utilizzo, in
    qualunque forma, di conti o libretti di risparmio in forma anonima o con intestazione fittizia», opened abroad, «e'
    vietato». -/
def accountAllowed (bearer anonymous fictitiousName : Bool) : Bool := !bearer && !anonymous && !fictitiousName

/-! ## Fines -/

/-- Least and greatest fine for the transfer of `amount` against paragraphs 1, 2, 3, 5, 6 or 7 of art. 49.
    [DLGS:2007:231 art. 63] «Fatta salva l'efficacia degli atti, alle violazioni delle disposizioni di cui all'articolo 49,
    commi 1, 2, 3, 5, 6 e 7, si applica la sanzione amministrativa pecuniaria da 3.000 euro a 50.000 euro.»
    «Per le violazioni commesse e contestate dal 1° luglio 2020 al 31 dicembre 2021 il minimo edittale, applicabile ai sensi
    del comma 1, e' fissato a 2.000 euro. Per le violazioni commesse e contestate a decorrere dal 1° gennaio 2022, il minimo
    edittale, applicabile ai sensi del comma 1, e' fissato a 1.000 euro.»
    «Per le violazioni di cui al comma 1 del presente articolo, che riguardano importi superiori a 250.000 euro, la sanzione
    e' quintuplicata nel minimo e nel massimo edittali.»
    Reading adopted: «commesse e contestate» asks that both days lie in the period; the other reading, that one of them is
    enough, would make both figures apply to a violation of 2021 notified in 2022. -/
def fineRange (committed notified : Date) (amount : NatCents) : NatCents × NatCents :=
  let least :=
    if ⟨2022, 1, 1⟩ ≤ committed ∧ ⟨2022, 1, 1⟩ ≤ notified then euros 1000
    else if ⟨2020, 7, 1⟩ ≤ committed ∧ ⟨2020, 7, 1⟩ ≤ notified ∧ committed ≤ ⟨2021, 12, 31⟩ ∧ notified ≤ ⟨2021, 12, 31⟩
    then euros 2000
    else euros 3000
  if euros 250000 < amount then (5 * least, 5 * euros 50000) else (least, euros 50000)

/-- FINDING: a violation of December 2021 notified in January 2022 falls into neither period, if both days have to lie
    in it (the reading adopted in `fineRange`), and gets the old minimum of 3 000 euros, more than both an earlier and a later
    one. The rule on the more favourable law does not help: it is for older violations.
    [DLGS:2007:231 art. 69] «Per le violazioni commesse anteriormente all'entrata in vigore del decreto legislativo 25 maggio
    2017, n. 90» -/
theorem violation_between_the_periods :
    (fineRange ⟨2021, 11, 1⟩ ⟨2021, 12, 1⟩ (euros 6000)).1 = euros 2000 ∧
    (fineRange ⟨2021, 12, 20⟩ ⟨2022, 1, 20⟩ (euros 6000)).1 = euros 3000 ∧
    (fineRange ⟨2022, 1, 10⟩ ⟨2022, 1, 20⟩ (euros 6000)).1 = euros 1000 := by decide

/-- One cent above 250 000 euros multiplies the least and the greatest fine by five. -/
theorem fine_cliff (c n : Date) :
    fineRange c n 25000001 =
      (5 * (fineRange c n (euros 250000)).1, 5 * (fineRange c n (euros 250000)).2) := by
  have h : euros 250000 < 25000001 := by decide
  simp only [fineRange, h, Nat.lt_irrefl, ite_true, ite_false]

/-- Least fine for a bank cheque without name or clause, if the circumstances of lesser gravity are found; `none`: the
    special minimum does not apply.
    [DLGS:2007:231 art. 63] «Fermo quanto previsto dal comma 1, per le violazioni di cui all'articolo 49, comma 5, relative a
    importi inferiori a 30.000 euro, l'entita' della sanzione minima e' pari al 10 per cento dell'importo trasferito in
    violazione della predetta disposizione. La disposizione di cui al presente comma si applica qualora ricorrano le
    circostanze di minore gravita' della violazione, accertate ai sensi dell'articolo 67.»
    [DLGS:2007:231 art. 67] «la gravita' e durata della violazione» -/
def lesserChequeMinimum (amount : NatCents) (lesserGravity : Bool) : Option NatCents :=
  if lesserGravity && decide (amount < euros 30000) then some (applyBpsFloor amount 1000) else none

/-- FINDING: since the ordinary minimum fell to 1 000 euros in 2022, the minimum meant for lesser gravity is higher than the
    ordinary one for every cheque above 10 000 euros (here for whole euros), up to 30 000. The text does not say that the lower
    one is taken; it only opens by leaving paragraph 1 untouched.
    [DLGS:2007:231 art. 63] «Fermo quanto previsto dal comma 1» -/
theorem lesser_gravity_can_cost_more (e : Nat) (h1 : 10000 < e) (h2 : e < 30000) (c n : Date)
    (hc : ⟨2022, 1, 1⟩ ≤ c) (hn : ⟨2022, 1, 1⟩ ≤ n) :
    ∃ m, lesserChequeMinimum (euros e) true = some m ∧ (fineRange c n (euros e)).1 < m := by
  have a : euros e < euros 30000 := by unfold euros; dsimp only [NatCents]; omega
  have b : ¬ euros 250000 < euros e := by unfold euros; dsimp only [NatCents]; omega
  refine ⟨applyBpsFloor (euros e) 1000, by simp [lesserChequeMinimum, a], ?_⟩
  simp only [fineRange, hc, hn, b, and_self, ite_true, ite_false]
  unfold applyBpsFloor euros
  dsimp only [NatCents]
  omega

/-- The other violations of the same title. -/
inductive OtherViolation where
  /-- Bearer passbooks (art. 49, par. 12). -/
  | bearerPassbook
  /-- Opening anonymous or falsely named accounts, issuing anonymous electronic money (art. 50, par. 1). -/
  | anonymousAccountOpened
  /-- Using those opened or issued abroad (art. 50, par. 2). -/
  | anonymousAccountUsed
  /-- No communication of a violation to the Ministry within thirty days, by those bound to it (art. 51, par. 1). -/
  | notReported
  deriving DecidableEq, Repr

/-- Least and greatest fine; `balance` of the account. Rounded down to the cent, on which the text is silent.
    [DLGS:2007:231 art. 63] «La violazione della prescrizione di cui all'articolo 49, comma 12, e' punita con la sanzione
    amministrativa pecuniaria da 250 euro a 500 euro.» «La violazione del divieto di cui all'articolo 50, comma 1, e' punita
    con una sanzione amministrativa pecuniaria dal 20 per cento al 40 per cento del saldo. 4. La violazione del divieto di cui
    all'articolo 50, comma 2, e' punita con una sanzione amministrativa pecuniaria dal 10 per cento al 40 per cento del
    saldo. 5. La violazione dell'obbligo di cui all'articolo 51, comma 1, del presente decreto e' punita con una sanzione
    amministrativa pecuniaria da 3.000 euro a 15.000 euro.» «Per le violazioni di cui ai commi 3 e 4 del presente articolo,
    che riguardino importi superiori a 50.000 euro, la sanzione minima e massima e' aumentata del 50 per cento.»
    [DLGS:2007:231 art. 51] «ne riferiscono entro trenta giorni al Ministero dell'economia e delle finanze» -/
def OtherViolation.fineRange (balance : NatCents) : OtherViolation → NatCents × NatCents
  | .bearerPassbook => (euros 250, euros 500)
  | .notReported => (euros 3000, euros 15000)
  | .anonymousAccountOpened => (share 2000, share 4000)
  | .anonymousAccountUsed => (share 1000, share 4000)
where
  share (bps : BasisPoints) : NatCents :=
    applyBpsFloor balance (if euros 50000 < balance then bps + bps / 2 else bps)

theorem anonymous_account_example :
    OtherViolation.anonymousAccountOpened.fineRange (euros 50000) = (euros 10000, euros 20000) ∧
    OtherViolation.anonymousAccountOpened.fineRange (euros 60000) = (euros 18000, euros 36000) := by decide

/-- Whether the early reduced payment of art. 16 of L. 689/1981 is open for a violation of paragraphs 1, 2, 5, 6 or 7 of
    art. 49 or of art. 51. `daysSinceLast`: days between the notifications, if the person has already used it for another
    such violation.
    [DLGS:2007:231 art. 65] «si applica solo per le violazioni dell'articolo 49, commi 1, 2, 5, 6 e 7 e dell'articolo 51 il cui
    importo non sia superiore a 250.000 euro», «nei 365 giorni precedenti la ricezione dell'atto di contestazione
    concernente l'illecito per cui si procede» -/
def earlyPaymentOpen (amount : NatCents) (daysSinceLast : Option Nat) : Bool :=
  decide (amount ≤ euros 250000) && match daysSinceLast with
    | none => true
    | some d => decide (365 < d)

/-- What is paid if the fine imposed is reduced on request, made before the time to challenge it ends.
    [DLGS:2007:231 art. 68] «La riduzione ammessa e' pari a un terzo dell'entita' della sanzione irrogata. L'applicazione della
    sanzione in misura ridotta non e' ammessa qualora il destinatario del decreto sanzionatorio si sia gia' avvalso, nei
    cinque anni precedenti, della stessa facolta'.» «Il pagamento in misura ridotta e' effettuato entro novanta giorni dalla
    notifica del provvedimento»; otherwise the whole fine is due. -/
def reducedFine (imposed : NatCents) (requestedInTime usedInFiveYears paidInNinetyDays : Bool) : NatCents :=
  if requestedInTime && !usedInFiveYears && paidInNinetyDays then imposed - imposed / 3 else imposed

theorem reduction_never_below_two_thirds (i : NatCents) (a b c : Bool) :
    2 * i ≤ 3 * reducedFine i a b c ∧ reducedFine i a b c ≤ i := by
  unfold reducedFine
  dsimp only [NatCents] at *
  split <;> omega

end ItalianLaw.Civil.CashPayments
