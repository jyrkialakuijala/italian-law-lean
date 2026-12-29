import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Tax.Codes

/-!
# Substitute tax on gains, what banks do for it, and the assets of a deceased client

Three ways to tax the gains of a private client: his own tax return (art. 304 of the income tax code, D.Lgs. 117/2026), the tax taken by
the custodian on each gain (art. 306), the tax taken by the portfolio manager on the yearly result (art. 307); the certificates and
reports of those who take part in operations (art. 11 D.Lgs. 141/2026); and what banks, debtors and holders may not do with the
assets of a deceased person (art. 130 D.Lgs. 123/2025).

The three codes apply from 1 January 2027 (`Tax/Codes.lean`). For every day until 31 December 2026 the same matter is in D.Lgs. 461/1997,
artt. 5, 6, 7 and 10, and in D.Lgs. 346/1990, art. 48. The old and the new articles were compared word by word with a script. Apart from
numbers of articles and names of offices they say the same, except for the printed rate (`printedRate`), the printed day of payment
(`custodianPaysBy`), the place of two fines, and the number of the list of crypto operators. So each definition below answers for 2026
under the old article and from 2027 under the new one, unless its comment gives other periods; where the answer differs it takes the day.

| until 31 December 2026 | from 1 January 2027 |
| D.Lgs. 461/1997 art. 5; L. 207/2024 art. 1(24) | D.Lgs. 117/2026 art. 304 |
| art. 6(1), (1-bis), (2) to (7), (9), (10) | art. 306(1), (2), (3) to (8), (9), (10) |
| art. 7(1) to (13) | art. 307(1) to (13) |
| art. 10 | D.Lgs. 141/2026 art. 11 |
| D.Lgs. 346/1990 art. 48(2), (3), (4), (4-bis), (5), (6), (7) | D.Lgs. 123/2025 art. 130(1) to (7) |
| D.Lgs. 346/1990 art. 53 | D.Lgs. 173/2024 art. 49 |

Artt. 48 and 53 D.Lgs. 346/1990, art. 1(1-100) L. 207/2024, artt. 17 and 18 D.Lgs. 241/1997 and art. 37 D.L. 223/2006 are printed as in force
only until 31 December 2026, so `check_quotes.py` does not take them: they are named without a tag and their words stand between double
quotes ("…").

    COVERS DLGS:2026:117 304, 306, 307
    COVERS DLGS:2026:141 11
    COVERS DLGS:2025:123 130
    COVERS DLGS:1997:461 5, 6, 7, 10
    LEFT OUT DLGS:1997:461 5, 6, 7, 10: the wording until 2026, quoted only where it differs from the new codes; what is left out of the new articles is left out here too
    LEFT OUT DLGS:1990:346 48, 53: the wording until 2026, see above; acts of officials, judges and arbitrators, cultural goods
    LEFT OUT DLGS:2026:117 304: gains from companies in low-tax States, exemption of residents abroad and its limits
    LEFT OUT DLGS:2026:117 307: withholding taxes that fall away within a managed portfolio, the declaration of the manager, foreign low-tax holdings, value of assets moved from one managed portfolio to another
    LEFT OUT DLGS:2026:117 306: value taken for a transfer that counts as a sale
    LEFT OUT DLGS:2026:141 11: monitoring of transfers from and to foreign countries
    LEFT OUT DL:2014:66 3: transition of 2014 and the incomes outside this module
    LEFT OUT DLGS:2025:33 3, 8, 11: set-off of credits, social contributions and other payments
    LEFT OUT DLGS:2025:123 130: acts of officials, judges and arbitrators
    LEFT OUT DLGS:2024:173 49: cultural goods, and requests of the office for data and documents
-/

namespace ItalianLaw.Tax.InvestmentIncome

open ItalianLaw.Core

/-! ## Rates -/

inductive Asset where
  | ordinary
  /-- Government bonds and assimilated bonds, bonds of listed States and of their territorial bodies. -/
  | publicBonds
  | cryptoAsset
  /-- Electronic money token in euro, with reserves wholly in euro held by bodies authorised in the Union. -/
  | euroToken
  deriving DecidableEq, Repr

/-- Rate for gains realised from 1 January 2026 on, in basis points.
    For 2026, art. 1(23) and (24) L. 207/2024: "L'aliquota dell'imposta sostitutiva sulle plusvalenze e sugli altri redditi diversi, di cui all'articolo 5 del
    decreto legislativo 21 novembre 1997, n. 461, e' pari al 26 per cento."; "realizzati a decorrere dal 1° gennaio 2026, l'imposta sostitutiva
    di cui agli articoli 5, 6 e 7 del decreto legislativo 21 novembre 1997, n. 461, e' applicata con l'aliquota del 33 per cento. Le
    disposizioni di cui al primo periodo si applicano con l'aliquota del 26 per cento, in luogo di quella ordinaria del 33 per cento, ai redditi
    diversi e agli altri proventi […] derivanti da operazioni di detenzione, cessione o impiego di token di moneta elettronica denominati in euro".
    From 2027: [DLGS:2026:117 art. 304] «sono soggetti a imposta sostitutiva delle imposte sui redditi con l'aliquota del 26 per cento», «Sulle plusvalenze e
    sugli altri proventi di cui all'articolo 76, comma 1, lettera i), realizzati a decorrere dal 1° gennaio 2026, l'imposta sostitutiva di cui ai
    commi da 1 a 5 e agli articoli 306 e 307, e' applicata con l'aliquota del 33 per cento. Le disposizioni di cui al primo periodo si applicano
    con l'aliquota del 26 per cento, in luogo di quella ordinaria del 33 per cento, ai redditi diversi e agli altri proventi […] derivanti da
    operazioni di detenzione, cessione o impiego di token di moneta elettronica denominati in euro» -/
def Asset.rate : Asset → BasisPoints
  | .cryptoAsset => 3300
  | _ => 2600

/-- Part of the gain that counts, in basis points. The same in 2026: [DLGS:1997:461 art. 5] «sono computati nella misura del 48,08 per cento
    dell'ammontare realizzato». From 2027: [DLGS:2026:117 art. 304] «sono computati, nella misura del 48,08 per cento dell'ammontare
    realizzato» -/
def Asset.counted : Asset → BasisPoints
  | .publicBonds => 4808
  | _ => 10000

/-- Tax on a gain, in units of 10⁻⁸ of a cent, so that nothing is rounded: the articles do not round. -/
def tax (a : Asset) (gain : NatCents) : Nat := gain * a.counted * a.rate

/-- On public bonds the two figures make 12.5008 per cent, not 12.50. -/
theorem effective_rate_public_bonds (g : NatCents) : tax .publicBonds g = g * 12500800 := by
  show g * 4808 * 2600 = g * 12500800; rw [Nat.mul_assoc]

/-- The rate printed in the old articles until the end of 2026: [DLGS:1997:461 art. 5] «con l'aliquota del 12,50 per cento»,
    [DLGS:1997:461 art. 7] «con l'aliquota del 12,50 per cento». -/
def printedRate : BasisPoints := 1250

/-- FINDING: the old articles still print 12.50 per cent, but [DL:2014:66 art. 3] «ovunque ricorrano, sono stabilite nella misura del 26 per
    cento» set the rate from outside, on gains of letters c-bis) to c-quinquies) «realizzati a decorrere dal 1° luglio 2014», and so does
    art. 1(23) L. 207/2024 ("e' pari al 26 per cento") for all gains of art. 5. A procedure of 2026 that
    follows the words of artt. 5 and 7 takes less than half of the tax due on ordinary gains. The new code prints 26. -/
theorem printed_rate_is_less_than_half : 2 * printedRate < Asset.ordinary.rate := by decide

/-- Whether a change between euro and a token in euro is a realisation. The same sentence stands in L. 207/2024, art. 1(24), for 2026. [DLGS:2026:117 art. 304] «Non costituisce realizzo di plusvalenza o
    minusvalenza la mera conversione tra euro e token di moneta elettronica denominati in euro, ne' il rimborso in euro del relativo valore
    nominale.» `none`: other exchanges are not dealt with there. -/
def conversionTaxed : Asset → Option Bool
  | .euroToken => some false
  | _ => none

/-! ## The option: the custodian takes the tax on each gain -/

/-- When the client gives the notice of option. -/
inductive OptionTime where
  /-- Together with the mandate and the opening of the deposit or account. -/
  | atOpening
  /-- For a relation in being, before the tax period begins. -/
  | beforeTaxPeriod
  /-- On concluding the first contract of the tax period. -/
  | atFirstContract
  /-- At any other time in the course of the period. -/
  | duringPeriod
  deriving DecidableEq, Repr

/-- `derivatives`: relations of art. 76(1)(g) and (h), such as futures and options, where the intermediary takes part.
    [DLGS:2026:117 art. 306] «L'opzione di cui al comma 1 e' esercitata con comunicazione sottoscritta contestualmente al conferimento dell'incarico e
    dell'apertura del deposito o conto corrente o, per i rapporti in essere, anteriormente all'inizio del periodo d'imposta; per i rapporti di cui
    all'articolo 76, comma 1, lettera g), e per i rapporti e le cessioni di cui all'articolo 76, comma 1, lettera h), l'opzione puo' essere esercitata
    anche all'atto della conclusione del primo contratto nel periodo d'imposta»
    [DLGS:2026:117 art. 307] «mediante comunicazione sottoscritta rilasciata al soggetto gestore all'atto della stipula del contratto e, nel caso dei
    rapporti in essere, anteriormente all'inizio del periodo d'imposta» -/
def optionGood (signed derivatives managed : Bool) (t : OptionTime) : Bool :=
  signed && match t with
    | .atOpening | .beforeTaxPeriod => true
    | .atFirstContract => derivatives && !managed
    | .duringPeriod => false

/-- An option marked by the bank for the client without his signature is never good. -/
theorem option_needs_signature (d m : Bool) (t : OptionTime) : optionGood false d m t = false := rfl

/-- Whether the assets can be under the option for the custodian.
    [DLGS:2026:117 art. 306] «con esclusione di quelle relative a depositi in valuta, a condizione che i titoli, quote o certificati siano in custodia o
    in amministrazione presso banche e societa' di intermediazione mobiliare e altri soggetti individuati in appositi decreti» -/
def optionPossible (currencyDeposit inCustodyOfListedBody : Bool) : Bool := !currencyDeposit && inCustodyOfListedBody

/-- The same for gains on the forward sale of currency, on derivatives and on crypto-assets.
    `bodyTakesPart`: a listed body takes part as intermediary or counterparty; `relationWithIt`: custody, administration or deposit with it.
    [DLGS:2026:117 art. 306] «l'opzione puo' essere esercitata sempreche' intervengano nei predetti rapporti o cessioni, come intermediari professionali
    o come controparti, i soggetti indicati nel primo periodo con cui siano intrattenuti rapporti di custodia, amministrazione, deposito.», «l'opzione
    di cui al comma 1 puo' essere resa agli operatori di cui all'articolo 3, comma 2, lettera v-bis), del decreto legislativo 21 novembre 2007, n. 231»
    Until 2026 the operators are [DLGS:1997:461 art. 6] «operatori non finanziari di cui alle lettere i) e i-bis) del comma 5 dell'articolo 3». -/
def optionPossibleForContracts (bodyTakesPart relationWithIt crypto givenToListedCryptoOperator : Bool) : Bool :=
  (bodyTakesPart && relationWithIt) || (crypto && givenToListedCryptoOperator)

/-- First calendar year in which a revocation works. [DLGS:2026:117 art. 306] «puo' essere revocata entro la scadenza di ciascun anno solare, con
    effetto per il periodo d'imposta successivo»; the same in [DLGS:2026:117 art. 307] «puo' essere revocata solo entro la scadenza di ciascun anno
    solare, con effetto per il periodo d'imposta successivo». -/
def revocationWorksFrom (revoked : Date) : Int := revoked.year + 1

/-- Whether the custodian takes the tax on a gain.
    [DLGS:2026:117 art. 306] «Per i soggetti non residenti nonche' per le plusvalenze realizzate mediante cessione a titolo oneroso o rimborso di quote o
    azioni di organismi di investimento collettivo del risparmio l'imposta sostitutiva di cui al comma 1 e' applicata dagli intermediari, anche in
    mancanza di esercizio dell'opzione, salva la facolta' del contribuente di rinunciare a tale regime con effetto dalla prima operazione
    successiva.» `waived`: he had renounced before this operation. -/
def custodianTaxes (option nonResident fundUnits waived : Bool) : Bool := option || ((nonResident || fundUnits) && !waived)

/-- A foreign intermediary may renounce for the assets of others that it holds here, on two conditions.
    [DLGS:2026:117 art. 306] «La predetta rinuncia puo' essere esercitata anche dagli intermediari non residenti relativamente ai rapporti di custodia,
    amministrazione e deposito a essi intestati e sui quali siano detenute attivita' finanziarie di terzi; in tal caso gli intermediari non residenti
    sono tenuti ad assolvere gli obblighi di comunicazione di cui all'articolo 10 del decreto legislativo 21 novembre 1997, n. 461 e nominano quale
    rappresentante a detti fini uno degli intermediari di cui al comma 1.» -/
def foreignWaiverCompliant (reports representativeNamed : Bool) : Bool := reports && representativeNamed

/-- Who opted has nothing to declare. [DLGS:2026:117 art. 304] «L'obbligo di dichiarazione non sussiste per le plusvalenze e gli altri proventi per i
    quali il contribuente abbia esercitato l'opzione di cui all'articolo 306.» Without option he pays himself: «e' corrisposta mediante versamento
    diretto nei termini e nei modi previsti per il versamento delle imposte sui redditi dovute a saldo in base alla dichiarazione»
    `taxedWithoutOption`: the intermediary took the tax without an option (`custodianTaxes`); the sentence speaks of the option only, so `none`. -/
def mustDeclare (option taxedWithoutOption : Bool) : Option Bool :=
  if option then some false else if taxedWithoutOption then none else some true

/-- How the custodian proceeds with an operation when he lacks data, such as the purchase cost. -/
structure MissingData where
  askedBeforeOperation : Bool
  /-- Before the operation the client gave the data with documents, a copy being enough. -/
  documents : Bool
  /-- He had no documents and gave a declaration in their place, before the operation. -/
  selfDeclaration : Bool
  crypto : Bool
  /-- The bank carried out the operation. -/
  carriedOut : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2026:117 art. 306] «Qualora tali soggetti non siano in possesso dei dati e delle informazioni necessarie per l'applicazione dell'imposta sostitutiva
    di cui al comma 1 sulle plusvalenze e gli altri redditi ivi indicati, devono richiederle al contribuente, anteriormente all'effettuazione delle
    operazioni; il contribuente comunica al soggetto incaricato dell'applicazione dell'imposta i dati e le informazioni richieste, consegnando, anche
    in copia, la relativa documentazione, o, in mancanza, una dichiarazione sostitutiva in cui attesti i predetti dati e informazioni. I soggetti di
    cui al comma 1 sospendono l'esecuzione delle operazioni a cui sono tenuti in relazione al rapporto, fino a che non ottengono i dati e le
    informazioni necessarie all'applicazione dell'imposta.», «Per le cripto-attivita' di cui all'articolo 76, comma 1, lettera i), la dichiarazione
    sostitutiva di cui al secondo periodo del presente comma non e' ammessa.» -/
def MissingData.compliant (m : MissingData) : Bool :=
  m.askedBeforeOperation && (!m.carriedOut || m.documents || (m.selfDeclaration && !m.crypto))

/-- To carry out the sale first and ask for the cost afterwards, or to take a cost of zero, is a breach. -/
theorem sell_first_is_breach (d s c : Bool) : (MissingData.mk false d s c true).compliant = false ∧
    (MissingData.mk true false false c true).compliant = false := by simp [MissingData.compliant]

/-- Fine on a client who gave wrong data, least and greatest, on the additional tax. The bank does not owe the missing tax:
    [DLGS:2026:117 art. 306] «Nel caso di inesatta comunicazione, il recupero dell'imposta sostitutiva non applicata o applicata in misura inferiore e'
    effettuato esclusivamente a carico del contribuente»
    [DLGS:2024:173 art. 69-bis] «la sanzione amministrativa dal cento al duecento per cento dell'ammontare della maggiore imposta sostitutiva dovuta»
    Until 2026: [DLGS:1997:461 art. 6] «con applicazione della sanzione amministrativa dal cento al duecento per cento dell'ammontare della maggiore
    imposta sostitutiva dovuta». -/
def wrongDataFine (additionalTax : NatCents) : NatCents × NatCents := (additionalTax, 2 * additionalTax)

/-- Cost of the units sold out of several purchases of one kind: quantity and unit price of each purchase, and quantity sold. In cents, as a
    fraction (numerator, denominator). [DLGS:2026:117 art. 306] «escluse quelle realizzate mediante la cessione a termine di valute estere», «assumono come
    costo o valore di acquisto il costo o valore medio ponderato relativo a ciascuna categoria» -/
def costOfSold (purchases : List (Nat × NatCents)) (sold : Nat) : Nat × Nat :=
  (sold * (purchases.map fun p => p.1 * p.2).sum, (purchases.map (·.1)).sum)

/-- 100 units at 10.00 and 300 at 14.00: the 100 sold cost 13.00 each, neither the first nor the last price. -/
theorem average_example : costOfSold [(100, 1000), (300, 1400)] 100 = (52000000, 400) ∧ 52000000 / 400 = 100 * 1300 := by decide

/-! ## Losses -/

/-- Whether a loss may be set against a gain of the same client.
    [DLGS:2026:117 art. 306] «dalle plusvalenze, differenziali positivi o proventi realizzati nelle successive operazioni poste in essere nell'ambito del
    medesimo rapporto, nello stesso periodo d'imposta e nei successivi ma non oltre il quarto. Qualora sia revocata l'opzione o sia chiuso il
    rapporto di custodia, amministrazione o deposito o siano rimborsate o cedute anche parzialmente le quote o azioni di organismi di investimento
    collettivo del risparmio, le minusvalenze, perdite o differenziali negativi possono essere portati in deduzione, non oltre il quarto periodo
    d'imposta successivo a quello del realizzo, dalle plusvalenze, proventi e differenziali positivi realizzati nell'ambito di altro rapporto di cui al
    comma 1, intestato agli stessi soggetti intestatari del rapporto o deposito di provenienza, ovvero portate in deduzione ai sensi dell'articolo 77,
    comma 4»
    `gainLater`: the gain came after the loss. `released`: option revoked, relation closed or fund units redeemed or sold. `none`: a gain of the
    other relation that came before the loss, since only the first sentence speaks of later operations. The last way, in the tax return of the client
    after release, is not decided here. -/
def lossUsable (yearOfLoss yearOfGain : Nat) (gainLater sameRelation released sameHolders : Bool) : Option Bool :=
  if yearOfGain < yearOfLoss ∨ yearOfLoss + 4 < yearOfGain then some false
  else if sameRelation then some gainLater
  else if released && sameHolders then (if gainLater then some true else none)
  else some false

theorem loss_of_2027 : lossUsable 2026 2030 true true false true = some true ∧ lossUsable 2027 2031 true true false true = some true ∧
    lossUsable 2027 2032 true true false true = some false := by decide

/-- Within one relation the tax on a gain is not given back for a later loss, not even within the same year. -/
theorem no_carry_back (y : Nat) (b c : Bool) : lossUsable y y false true b c = some false := by simp [lossUsable]

/-- Certificates the custodian owes the client: of losses that may still be used when the relation ends, and of the value of what was
    transferred. [DLGS:2026:117 art. 306] «rilasciano al contribuente apposita certificazione dalla quale risultino i dati e le informazioni necessarie a
    consentire la deduzione delle predette minusvalenze, perdite o differenziali negativi», «rilasciano al contribuente apposita certificazione dalla
    quale risulti il valore dei titoli, quote, certificati, rapporti o cripto-attivita' trasferiti» -/
def closingCompliant (lossesLeft lossCertificate deemedDisposal valueCertificate : Bool) : Bool :=
  (!lossesLeft || lossCertificate) && (!deemedDisposal || valueCertificate)

/-- Whether the custodian gave the certificate of cost that goes with securities taken away, moved to another bank in the same names, or left there
    after revocation of the option.
    [DLGS:2026:117 art. 306] «Nel caso di prelievo dei titoli, quote, certificati, rapporti o cripto-attivita' di cui al comma 1 o di loro trasferimento a
    rapporti di custodia o amministrazione, intestati agli stessi soggetti intestatari dei rapporti di provenienza, e comunque di revoca
    dell'opzione di cui al comma 3», «si assume il costo o valore determinati ai sensi dei commi 4 e 5 sulla base di apposita certificazione
    rilasciata dai soggetti di cui al comma 1» -/
def costCertified (withdrawnOrMovedOrRevoked costCertificate : Bool) : Bool := !withdrawnOrMovedOrRevoked || costCertificate

/-! ## Transfers -/

inductive Target where
  | sameHolders
  /-- None of them holds the account of origin. -/
  | otherHolders
  /-- Some holders are the same and others not, such as from a joint account to the account of one of its holders. -/
  | partlySameHolders
  /-- A managed portfolio for which the option of art. 307 was made. -/
  | managedPortfolio
  deriving DecidableEq, Repr

/-- Whether a transfer of securities is taxed as a sale.
    [DLGS:2026:117 art. 306] «si considera cessione a titolo oneroso anche il trasferimento dei titoli, quote, certificati, rapporti o cripto-attivita' di cui al
    comma 1 a rapporti di custodia o amministrazione di cui al medesimo comma, intestati a soggetti diversi dagli intestatari del rapporto di
    provenienza, nonche' a un rapporto di gestione di cui all'articolo 307, salvo che il trasferimento non sia avvenuto per successione o donazione»
    `none`: some of the holders change; whether they are then other persons than the holders of origin the words do not settle. -/
def transferIsSale (t : Target) (inheritanceOrGift : Bool) : Option Bool :=
  if inheritanceOrGift then some false
  else match t with
    | .sameHolders => some false
    | .otherHolders | .managedPortfolio => some true
    | .partlySameHolders => none

/-- Moving the securities to another bank in the same names is no sale; to the account of somebody else it is. -/
theorem change_of_bank (b : Bool) : transferIsSale .sameHolders b = some false ∧ transferIsSale .otherHolders false = some true := by
  cases b <;> decide

/-- Whether the custodian may hold back a transfer until the client provides the money for the tax.
    [DLGS:2026:117 art. 306] «possono sospendere l'esecuzione delle operazioni fino a che non ottengano dal contribuente provvista per il versamento
    dell'imposta dovuta» -/
def mayHoldBack (t : Target) (inheritanceOrGift providedMoney : Bool) : Option Bool :=
  if providedMoney then some false else transferIsSale t inheritanceOrGift

/-- Holding back a mere change of bank for the tax has no ground in the article. -/
theorem no_holding_back_same_holders (b p : Bool) : mayHoldBack .sameHolders b p = some false := by
  cases b <;> cases p <;> decide

/-! ## Payment, attestation, reports -/

/-- Last day of a month for payments by the single form, such as substitute taxes, that fall due in it.
    From 2027: [DLGS:2025:33 art. 3] «alle imposte sostitutive delle imposte sui redditi»
    [DLGS:2025:33 art. 8] «devono essere versate entro il giorno 16 del mese di scadenza. Se il termine scade di sabato o di giorno festivo il versamento e'
    tempestivo se effettuato il primo giorno lavorativo successivo.»
    [DLGS:2025:33 art. 11] «che hanno scadenza dal 1° al 20 agosto di ogni anno, possono essere effettuati entro il giorno 20 dello stesso mese, senza alcuna
    maggiorazione»
    In 2026 the same rules are in artt. 17(2)(c) and 18(1) D.Lgs. 241/1997 ("entro il giorno sedici del mese di scadenza") and in art. 37(11-bis)
    D.L. 223/2006 ("possono essere effettuati entro il giorno 20 dello stesso mese, senza alcuna maggiorazione").
    Reading adopted: a 20 August that is a Saturday or a holiday is moved as well; the other reading keeps the 20th. -/
def paymentDay (year : Int) (month : Nat) : Date := nextProceduralDay ⟨year, month, if month = 8 then 20 else 16⟩

/-- Last day for the custodian to pay the tax taken on a day. For operations on Italian regulated markets `taken` is the day of settlement.
    [DLGS:2026:117 art. 306] «l'operazione si considera effettuata, ai fini del versamento, entro il termine previsto per le relative liquidazioni», «entro il giorno 16 del secondo mese successivo a quello in cui e' stata applicata»
    For 2026 the old article prints a day less, [DLGS:1997:461 art. 6] «entro il quindicesimo giorno del secondo mese successivo a quello in cui e' stata
    applicata», but the later wording of art. 18 D.Lgs. 241/1997 puts all payments of substitute taxes on the sixteenth (`paymentDay`): a payment
    on the sixteenth is in time in 2026 too. -/
def custodianPaysBy (taken : Date) : Date :=
  let m := (⟨taken.year, taken.month, 1⟩ : Date).addMonths 2
  paymentDay m.year m.month

theorem payment_examples : custodianPaysBy ⟨2026, 9, 30⟩ = ⟨2026, 11, 16⟩ ∧ custodianPaysBy ⟨2026, 12, 3⟩ = ⟨2027, 2, 16⟩ ∧
    custodianPaysBy ⟨2026, 6, 10⟩ = ⟨2026, 8, 20⟩ ∧ custodianPaysBy ⟨2027, 11, 3⟩ = ⟨2028, 1, 17⟩ := by decide

/-- Attestation of payments. [DLGS:2026:117 art. 306] «rilasciano al contribuente una attestazione dei versamenti entro il mese di marzo dell'anno successivo
    ovvero entro 12 giorni dalla richiesta degli interessati» -/
def attestationBy (yearOfPayments : Int) (request : Option Date) : Date :=
  match request with
  | some d => plainExpiry d (.days 12)
  | none => ⟨yearOfPayments + 1, 3, 31⟩

/-- What the custodian owes for each year: the attestation above and the report of the totals to the tax office.
    [DLGS:2026:117 art. 306] «comunicano all'Agenzia delle entrate entro il termine stabilito per la presentazione della dichiarazione dei sostituti d'imposta»,
    «l'ammontare complessivo delle plusvalenze e degli altri proventi e quello delle imposte sostitutive applicate nell'anno solare precedente»
    The day is that of the return of withholding agents, set elsewhere: an input. -/
def custodianYearCompliant (attestationInTime totalsReportedInTime : Bool) : Bool := attestationInTime && totalsReportedInTime

/-- What someone who takes part in an operation owes if no option was made: notaries, professional intermediaries, issuing companies.
    [DLGS:2026:141 art. 11] «rilasciano alle parti la relativa certificazione. Gli stessi soggetti comunicano all'amministrazione finanziaria i dati relativi
    alle singole operazioni effettuate nell'anno precedente», «Le disposizioni del presente comma non si applicano alle cessioni ed altre operazioni che
    generino plusvalenze od altri proventi non imponibili nei confronti dei soggetti non residenti.»
    `nonTaxableNonResident`: the gain is not taxable for a client resident abroad. -/
def participantCompliant (option nonTaxableNonResident certificateGiven reported : Bool) : Bool :=
  option || nonTaxableNonResident || (certificateGiven && reported)

/-- The same persons report income from capital of clients abroad that is taxed less or not at all.
    [DLGS:2026:141 art. 11] «comunicano, altresi', i redditi di capitale non imponibili o imponibili in misura ridotta, imputabili a soggetti non residenti» -/
def foreignCapitalIncomeCompliant (untaxedOrReduced nonResident reported : Bool) : Bool := !(untaxedOrReduced && nonResident) || reported

/-- Fine for a breach of those duties that prevents the persons from being identified, until 2026, in lire as printed.
    [DLGS:1997:461 art. 10] «sono punite con la sanzione amministrativa da lire un milione a lire dieci milioni». -/
def identificationFineLire : Nat × Nat := (1000000, 10000000)

/-- The same from 2027, in cents, in the code of penalties.
    [DLGS:2024:173 art. 69-terdecies] «per effetto delle quali risulti impedita l'identificazione dei soggetti cui le operazioni si riferiscono, sono punite
    con la sanzione amministrativa da euro 516 a euro 5.165» -/
def identificationFine : NatCents × NatCents := (euros 516, euros 5165)

/-! ## Managed portfolios -/

/-- Yearly figures of a portfolio, in cents. -/
structure ManagedYear where
  /-- At the end of the calendar year or at the end of the contract, before the substitute tax. -/
  valueAtEnd : Int
  /-- At the start of the year or on the day of the contract. -/
  valueAtStart : Int
  withdrawn : Int
  contributed : Int
  /-- Incomes subject to a withholding tax, incomes of the general return, exempt and untaxed incomes. -/
  otherwiseTreated : Int
  /-- Costs and fees of the portfolio, if not yet taken out of its value. -/
  costs : Int
  deriving DecidableEq, Repr

/-- [DLGS:2026:117 art. 307] «sottraendo dal valore del patrimonio gestito al termine di ciascun anno solare, al lordo dell'imposta sostitutiva, aumentato dei
    prelievi e diminuito di conferimenti effettuati nell'anno, i redditi maturati nel periodo e soggetti a ritenuta, i redditi che concorrono a formare il
    reddito complessivo del contribuente, i redditi esenti o comunque non soggetti a imposta maturati nel periodo, e il valore del patrimonio stesso
    all'inizio dell'anno. Il risultato e' computato al netto degli oneri e delle commissioni relative al patrimonio gestito.» Not modelled: public
    bonds count for 48.08 per cent here too. -/
def ManagedYear.result (y : ManagedYear) : Int :=
  y.valueAtEnd + y.withdrawn - y.contributed - y.otherwiseTreated - y.valueAtStart - y.costs

/-- Money put in or taken out during the year is no result. -/
theorem contributions_are_no_result (y : ManagedYear) (c : Int) :
    ({ y with valueAtEnd := y.valueAtEnd + c, contributed := y.contributed + c }).result = y.result := by
  simp only [ManagedYear.result]; omega

/-- Tax of the manager in ten-thousandths of a cent, after negative results of earlier years that may still be used.
    [DLGS:2026:117 art. 307] «Il risultato maturato della gestione e' soggetto a imposta sostitutiva delle imposte sui redditi con l'aliquota del 26 per cento.»,
    «Se in un anno il risultato della gestione e' negativo, il corrispondente importo e' computato in diminuzione del risultato della gestione dei periodi
    d'imposta successivi ma non oltre il quarto per l'intero importo che trova capienza in essi.» Crypto-assets at 33 per cent are not included. The
    same rate holds in 2026, though art. 7 D.Lgs. 461/1997 prints 12.50 (`printedRate`):
    [DL:2014:66 art. 3] «la misura dell'aliquota di cui al comma 1 si applica sui risultati maturati a decorrere dal 1° luglio 2014». -/
def managedTax (result : Int) (usableLosses : Nat) : Nat := (result.toNat - usableLosses) * 2600

/-- The result taxed is the accrued one: the client pays also on gains that were never realised, and nothing in a year of loss. -/
theorem no_tax_on_loss (r : Int) (l : Nat) (h : r ≤ 0) : managedTax r l = 0 := by
  simp [managedTax, Int.toNat_of_nonpos h]

/-- Last day for the manager to pay. `revoked`: day on which the mandate was revoked.
    [DLGS:2026:117 art. 307] «entro il 16 febbraio di ciascun anno ovvero entro il sedicesimo giorno del secondo mese successivo a quello in cui e' stato revocato il
    mandato di gestione»; the same days in [DLGS:1997:461 art. 7] «entro il 16 febbraio di ciascun anno ovvero entro il sedicesimo giorno del secondo mese
    successivo a quello in cui e' stato revocato il mandato di gestione». Saturdays, holidays and August: see `paymentDay`. -/
def managerPaysBy (yearOfResult : Int) (revoked : Option Date) : Date :=
  match revoked with
  | some d => let m := (⟨d.year, d.month, 1⟩ : Date).addMonths 2; paymentDay m.year m.month
  | none => paymentDay (yearOfResult + 1) 2

/-- Whether the manager may sell assets to pay the tax. `moneyBy15th`: the client gave the sum by the fifteenth of the month of payment.
    [DLGS:2026:117 art. 307] «puo' effettuare, anche in deroga al regolamento di gestione, i disinvestimenti necessari al versamento dell'imposta, salvo che il
    contribuente non fornisca direttamente le somme corrispondenti entro il quindicesimo giorno del mese nel quale l'imposta stessa e' versata» -/
def mayDisinvest (needed sold : NatCents) (moneyBy15th : Bool) : Bool := !moneyBy15th && decide (sold ≤ needed)

/-- Whether the manager may hold back what the client asks for until he provides the money for the tax. `withdrawal`: assets taken out or moved, not by
    inheritance or gift, or option revoked.
    [DLGS:2026:117 art. 307] «nelle ipotesi previste al comma 8 il soggetto gestore puo' sospendere l'esecuzione delle prestazioni fino a che non ottenga dal
    contribuente provvista per il versamento dell'imposta dovuta» -/
def managerMayHoldBack (withdrawal providedMoney : Bool) : Bool := withdrawal && !providedMoney

/-- Valuation of assets not traded on regulated markets, and of crypto-assets. `average`: their average yearly value; `managed`: average assets managed.
    [DLGS:2026:117 art. 307] «il cui valore complessivo medio annuo sia superiore al 10 per cento dell'attivo medio gestito, essi sono valutati secondo il loro valore
    normale, ferma restando la facolta' del contribuente di revocare l'opzione limitatamente ai predetti titoli»; otherwise by the rules of Consob. -/
def normalValueNeeded (average managed : NatCents) : Bool := decide (managed < 10 * average)

/-- Certificates of the manager (`withdrawal`: also revocation of the option): at the end of a contract with a negative result, and on withdrawal, transfer or revocation.
    [DLGS:2026:117 art. 307] «rilascia al mandante apposita certificazione dalla quale risulti il valore dei titoli», «Nel caso in cui alla conclusione del contratto
    il risultato della gestione sia negativo, il soggetto gestore rilascia al mandante apposita certificazione dalla quale risulti l'importo
    computabile in diminuzione». Withdrawals by inheritance or gift are apart: «salvo che il trasferimento non sia avvenuto per successione o per
    donazione». -/
def managerCertifies (endsWithLoss lossCertificate withdrawal inheritanceOrGift valueCertificate : Bool) : Bool :=
  (!endsWithLoss || lossCertificate) && (!(withdrawal && !inheritanceOrGift) || valueCertificate)

/-! ## Assets of a deceased client

Until 31 December 2026 art. 48 D.Lgs. 346/1990, from 1 January 2027 art. 130 D.Lgs. 123/2025. Paragraph by paragraph, for a bank in 2026:
- art. 48(3): it may not pay out the account or deliver goods held, without one of the proofs (`Proof.enough`, `mayCarryOut`); payments of
  credits disputed in court or towards public bodies are reported within ten days (`reportPaymentBy`);
- art. 48(4): it may not book or carry out any operation on the securities without one of the proofs (`mayCarryOut`);
- art. 48(4-bis): it releases assets to the sole heir of up to twenty-six years for the taxes on the land (`refusalIsBreach`);
- art. 48(5): it sends on the statements that no declaration was due, within fifteen days (`sendStatementBy`);
- art. 48(6) and (7): safe-deposit boxes and closed parcels (`Opening.lawful`);
- art. 53: fines (`Breach.fine`), which are not the same as from 2027.
What art. 48 says is repeated in art. 130 with other numbers; the quotations of art. 130 below stand for both. -/

/-- What the heir or legatee showed. -/
structure Proof where
  /-- The declaration of succession was presented, also after the five years. -/
  declarationPresented : Bool
  /-- It, or a supplementary one, names the securities, credits or goods in question. -/
  namesTheAssets : Bool
  /-- The office assessed the tax, by correction or of its own motion. -/
  assessed : Bool
  /-- Written statement of the person concerned that no declaration was due. -/
  writtenNoDuty : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2025:123 art. 130] «se non e' stata fornita la prova della presentazione, anche dopo il termine di cinque anni di cui all'articolo 112, comma 5, della
    dichiarazione della successione o integrativa con l'indicazione dei suddetti titoli, o dell'intervenuto accertamento in rettifica o d'ufficio, e non e' stato
    dichiarato per iscritto dall'interessato che non vi era obbligo di presentare la dichiarazione» -/
def Proof.enough (p : Proof) : Bool := (p.declarationPresented && p.namesTheAssets) || p.assessed || p.writtenNoDuty

/-- What the heirs ask for. -/
inductive Request where
  /-- Entry in the books or any operation on securities that passed by the death. -/
  | securities
  /-- Payment of a debt to the deceased, such as the balance of an account, or delivery of goods held for him. -/
  | debtOrGoods
  deriving DecidableEq, Repr

/-- The special case of the young sole heir. -/
structure YoungHeir where
  soleHeir : Bool
  /-- Completed years of age. -/
  age : Nat
  /-- It is his birthday. -/
  birthday : Bool
  landInEstate : Bool
  asked : NatCents
  /-- Mortgage, cadastral and stamp taxes to be paid. -/
  taxesDue : NatCents
  /-- Day of the death. -/
  death : Date
  deriving DecidableEq, Repr

/-- `none`: he is past his twenty-sixth birthday and not yet twenty-seven; the limit may count whole years or time. The words:
    [DLGS:2025:123 art. 130] «di eta' anagrafica non superiore a ventisei anni». -/
def YoungHeir.ageGood (y : YoungHeir) : Option Bool :=
  if y.age < 26 ∨ (y.age = 26 ∧ y.birthday = true) then some true else if y.age = 26 then none else some false

/-- Whether the exception for the young heir covers a death. It came with D.Lgs. 139/2024, art. 9(3) of which, repeated in the note to art. 48, says
    "si applicano […] alle successioni aperte […] a partire da tale data", 1 January 2025. `none`: from 2027 on for an earlier death, since
    art. 130 has no such limit. `day`: day of the request. -/
def YoungHeir.deathCovered (y : YoungHeir) (day : Date) : Option Bool :=
  if (⟨2025, 1, 1⟩ : Date) ≤ y.death then some true else if day < ⟨2027, 1, 1⟩ then some false else none

/-- Whether a bank or other intermediary may carry out the request on a day.
    [DLGS:2025:123 art. 130] «non possono provvedere ad alcuna annotazione nelle loro scritture ne' ad alcuna operazione concernente i titoli trasferiti per causa di
    morte», «I debitori del defunto ed i detentori di beni che gli appartenevano non possono pagare le somme dovute o consegnare i beni detenuti agli eredi, ai
    legatari e ai loro aventi causa», «In deroga a quanto previsto dal comma 3, i soggetti ivi indicati, anche prima della presentazione della dichiarazione di
    successione, consentono, in presenza di beni immobili nell'asse ereditario e nei limiti delle somme dovute per il versamento delle imposte catastali,
    ipotecarie e di bollo, lo svincolo delle attivita' cadute in successione quando a richiederlo sia l'unico erede»
    The same in art. 48(3), (4) and (4-bis) until 2026.
    `none`: the age or the date of death is doubtful, or money on account is asked for: the exception speaks of all assets that passed but departs from paragraph 3 on
    securities alone and not from paragraph 2 on debts. -/
def mayCarryOut (day : Date) (r : Request) (p : Proof) (y : Option YoungHeir) : Option Bool :=
  if p.enough then some true
  else match y with
    | none => some false
    | some y =>
      if y.soleHeir && y.landInEstate && decide (y.asked ≤ y.taxesDue) then
        match r, y.ageGood, y.deathCovered day with
        | _, some false, _ | _, _, some false => some false
        | .securities, some true, some true => some true
        | _, _, _ => none
      else some false

/-- A will, a certificate of heirship or an indemnity of the heirs without one of the three proofs does not suffice, not even for a small sum. -/
theorem no_proof_no_payment (d : Date) (r : Request) : mayCarryOut d r ⟨false, false, false, false⟩ none = some false := rfl

/-- A declaration that forgot the securities does not release them. -/
theorem declaration_must_name_assets (d : Date) (r : Request) : mayCarryOut d r ⟨true, false, false, false⟩ none = some false := rfl

/-- To the young sole heir the bank must release securities, for the taxes only; a refusal is then a breach:
    [DLGS:2025:123 art. 130] «consentono, in presenza di beni immobili nell'asse ereditario». -/
def refusalIsBreach (day : Date) (p : Proof) (y : YoungHeir) : Bool := !p.enough && mayCarryOut day .securities p (some y) == some true

theorem young_heir_example :
    refusalIsBreach ⟨2026, 9, 1⟩ ⟨false, false, false, false⟩ ⟨true, 22, false, true, 300000, 350000, ⟨2026, 5, 4⟩⟩ = true ∧
    mayCarryOut ⟨2026, 9, 1⟩ .securities ⟨false, false, false, false⟩ (some ⟨true, 22, false, true, 400000, 350000, ⟨2026, 5, 4⟩⟩) = some false ∧
    mayCarryOut ⟨2026, 9, 1⟩ .securities ⟨false, false, false, false⟩ (some ⟨true, 22, false, true, 300000, 350000, ⟨2024, 5, 4⟩⟩) = some false := by
  decide

/-- Last day to send the agency the statements that no declaration was due; until 2026 art. 48(5). [DLGS:2025:123 art. 130] «devono essere trasmesse entro quindici giorni all'ufficio
    dell'Agenzia delle entrate competente» -/
def sendStatementBy (received : Date) : Date := plainExpiry received (.days 15)

/-- Last day for a debtor to report by registered letter that he paid credits that were disputed in court, or credits towards public bodies;
    until 2026 art. 48(3), which names the same credits by art. 12, letters d) and e).
    [DLGS:2025:123 art. 130] «devono comunicare per lettera raccomandata all'ufficio dell'Agenzia delle entrate competente, entro dieci giorni, l'avvenuto pagamento dei
    crediti di cui all'articolo 97, comma 1, lettere d) ed e)»
    [DLGS:2025:123 art. 97] «i crediti contestati giudizialmente alla data di apertura della successione», «i crediti verso lo Stato, gli enti pubblici
    territoriali e gli enti pubblici che gestiscono forme obbligatorie di previdenza e di assistenza sociale» -/
def reportPaymentBy (paid : Date) : Date := plainExpiry paid (.days 10)

/-- Opening of a safe-deposit box, or of cupboards, safes, bags, cases and closed parcels deposited with a bank. -/
structure Opening where
  /-- The holder signed the register before, with day and hour. -/
  signedWithDayAndHour : Bool
  /-- The register is kept in order of time, without blank sheets or spaces. -/
  registerInOrder : Bool
  /-- He declared in writing on the register that the others who may open are still alive (true also if there are none). -/
  othersDeclaredAlive : Bool
  /-- The holder, or one of the holders, is dead. -/
  aHolderIsDead : Bool
  officialOrNotary : Bool
  inventory : Bool
  /-- The bank had told the agency the day and hour of the opening. -/
  agencyToldBefore : Bool
  deriving DecidableEq, Repr

/-- [DLGS:2025:123 art. 130] «Le cassette di sicurezza non possono essere aperte dai concessionari, prima che gli stessi abbiano apposto la loro firma, con
    l'indicazione della data e dell'ora dell'apertura, su apposito registro tenuto dai concedenti in forma cronologica e senza fogli o spazi bianchi e abbiano
    dichiarato per iscritto sul registro stesso che le eventuali altre persone aventi facolta' di aprirle sono tuttora in vita. Le cassette di sicurezza, dopo la
    morte del concessionario o di uno dei concessionari, possono essere aperte solo alla presenza di un funzionario dell'amministrazione finanziaria o di un
    notaio, che redige l'inventario del contenuto, previa comunicazione da parte del concedente all'ufficio dell'Agenzia delle entrate, nella cui
    circoscrizione deve essere redatto l'inventario, del giorno e dell'ora dell'apertura.», «Le disposizioni del comma 6 si applicano anche nel caso di armadi,
    casseforti, borse, valige, plichi e pacchi chiusi depositati presso banche o altri soggetti che esercitano tale servizio.»
    The same in art. 48(6) and (7) until 2026. Reading adopted: after a death the second sentence stands in place of the first; the other reading asks
    for the signature on the register too. -/
def Opening.lawful (o : Opening) : Bool :=
  if o.aHolderIsDead then o.officialOrNotary && o.inventory && o.agencyToldBefore
  else o.signedWithDayAndHour && o.registerInOrder && o.othersDeclaredAlive

/-- After the death of one holder the surviving one may not open the box alone, even if he signs. -/
theorem survivor_cannot_open_alone (a b c d e : Bool) : (Opening.mk a b c true false d e).lawful = false := by simp [Opening.lawful]

inductive Breach where
  /-- Paragraph 3 of art. 130, art. 48(4) until 2026. -/
  | securities
  /-- Paragraph 2: money paid or goods delivered; art. 48(3) until 2026. -/
  | debtOrGoods
  /-- Paragraph 4: the young sole heir was refused; art. 48(4-bis) until 2026. -/
  | youngHeirRefused
  /-- Paragraph 5: the statement that no declaration was due was not sent on in time; art. 48(5) until 2026. -/
  | statementNotSent
  /-- Paragraphs 6 and 7; art. 48(6) and (7) until 2026. -/
  | boxOpened
  deriving DecidableEq, Repr

inductive Fine where
  /-- Share, in basis points, of the tax due on the goods concerned. -/
  | ofTax (share : BasisPoints)
  | between (least greatest : NatCents)
  deriving DecidableEq, Repr

/-- Fine for a breach committed on a day. `none`: the article on fines does not name the paragraph; or the day is before 1 September 2024, from which the
    figures of art. 53 apply.
    Until 2026, art. 53(2) to (4) D.Lgs. 346/1990: "Chi viola i divieti stabiliti dall'articolo 48, commi da 2 a 4, o non adempie all'obbligo di cui
    al comma 5 dello stesso articolo, e' punito con la sazione amministrativa pari all'ottanta percento dell'imposta o della maggior imposta dovuta in
    relazione ai beni e ai diritti ai quali si riferisce la violazione"; for art. 48(6) and (7) "da euro 250 a euro 2000"; "La sanzione indicata nei
    commi 2 e 3 e' raddoppiata per la violazione di obblighi o di divieti posti a carico di […] banche, societa' di credito o di intermediazione".
    From 2027: [DLGS:2024:173 art. 49] «Chi viola i divieti stabiliti dall'articolo 130, commi 1 e 3», «o non adempie all'obbligo di cui al comma 4 dello stesso
    articolo, e' punito con la sanzione amministrativa pari all'80 per cento dell'imposta o della maggior imposta dovuta in relazione ai beni e ai diritti ai
    quali si riferisce la violazione», «i concedenti o i depositari, sono puniti con la sanzione amministrativa da euro 250 a euro 2.000», «La sanzione
    indicata nei commi 2 e 3 e' raddoppiata per la violazione di obblighi o di divieti posti a carico di pubblici ufficiali o di pubblici impiegati, ovvero di
    banche, societa' di credito o di intermediazione o di Poste Italiane S.p.A.» -/
def Breach.fine (day : Date) (bank : Bool) (b : Breach) : Option Fine :=
  let share : Option Fine := some (.ofTax (if bank then 16000 else 8000))
  if day < ⟨2024, 9, 1⟩ then none
  else match b with
    | .boxOpened => some (if bank then .between (euros 500) (euros 4000) else .between (euros 250) (euros 2000))
    | .securities => share
    | .debtOrGoods | .statementNotSent => if day < ⟨2027, 1, 1⟩ then share else none
    | .youngHeirRefused => if day < ⟨2027, 1, 1⟩ then none else share

/-- FINDING: until 31 December 2026 a bank that pays out the account before the proof is fined 160 per cent of the tax on the money, by art. 53
    D.Lgs. 346/1990. From 2027 art. 130 still forbids the payment in paragraph 2, but art. 49 of the code of penalties names paragraphs 1 and 3 and the
    duty of paragraph 4, where the old numbers 2 to 4 and 5 have become 1 to 3 and 5: it no longer names a fine for the money nor for the
    statements that are not sent on. Both remain breaches. -/
theorem paying_the_account_has_no_fine_there :
    mayCarryOut ⟨2026, 12, 31⟩ .debtOrGoods ⟨false, false, false, false⟩ none = some false ∧
    mayCarryOut ⟨2027, 1, 1⟩ .debtOrGoods ⟨false, false, false, false⟩ none = some false ∧
    Breach.debtOrGoods.fine ⟨2026, 12, 31⟩ true = some (.ofTax 16000) ∧ Breach.debtOrGoods.fine ⟨2027, 1, 1⟩ true = none ∧
    Breach.statementNotSent.fine ⟨2026, 12, 31⟩ true = some (.ofTax 16000) ∧ Breach.statementNotSent.fine ⟨2027, 1, 1⟩ true = none ∧
    Breach.securities.fine ⟨2027, 1, 1⟩ true = some (.ofTax 16000) := by decide

end ItalianLaw.Tax.InvestmentIncome
