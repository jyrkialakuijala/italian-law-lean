import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Dormant accounts

What banks, investment firms, managers, insurers and the post have to do with deposits, securities and life policies on
which nothing has moved for ten years: when a relationship is dormant, the invitation to the holder, its extinction, the
yearly check whether holders are alive, the yearly report, the list, and the transfer to the fund of the Ministry of
Economy. DPR 22 June 2007, n. 116, and the paragraphs 343 to 345-quinquiesdecies of art. 1 of L. 23 December 2005, n. 266.

    COVERS DPR:2007:116 1-7
    LEFT OUT DLGS:2005:82 6: only that a message to a digital domicile equals a registered letter; addresses, lists and moment of delivery are missing
    LEFT OUT DPR:2007:116 6: only that the supervisory authorities check the intermediaries
    LEFT OUT DPR:2007:116 7: transition for relationships already dormant when the regulation entered into force in 2007
    LEFT OUT L:2005:266 1/301-400: modelled without quotation, see below; use of the fund, compensation of defrauded savers, the social card, recovered State aid and first application in 2008 are missing

The paragraphs of L. 266/2005 are modelled without quotation: the text at hand gives the present wording of that part
of art. 1 until 31 December 2026 only. The definitions that rest on them name the paragraph. Whether a later wording
says the same must be checked for facts from 2027 on. The same holds for the fines, which refer to artt. 1 and 13 of
D.Lgs. 471/1997: the text at hand gives these articles until 31 December 2026 only.

General law on the contracts themselves is elsewhere: `Business/BankContracts.lean`, `Business/InsuranceContracts.lean`.
-/

namespace ItalianLaw.Business.DormantAccounts

open ItalianLaw.Core

/-! ## Who and what -/

/-- [DPR:2007:116 art. 1] «le banche italiane e le succursali in Italia di banche comunitarie ed extracomunitarie»,
    «gli intermediari finanziari di cui agli articoli 106 e 107», «le imprese di assicurazione operanti in Italia»,
    «le societa' di intermediazione mobiliare», «le succursali in Italia di imprese di investimento comunitarie ed
    extracomunitarie», «le societa' di gestione del risparmio», «la societa' per azioni Poste italiane - Divisione
    Bancoposta» -/
inductive Intermediary where
  | bank
  | financialIntermediary
  | insurer
  /-- Investment firms, with the branches in Italy of foreign ones. -/
  | investmentFirm
  /-- Asset managers, with the branches in Italy of harmonised ones. -/
  | assetManager
  | post
  deriving DecidableEq, Repr

inductive Relationship where
  /-- [DPR:2007:116 art. 2] «deposito di somme di denaro, effettuato presso l'intermediario con l'obbligo di rimborso» -/
  | moneyDeposit
  /-- [DPR:2007:116 art. 2] «deposito di strumenti finanziari in custodia ed amministrazione» -/
  | securitiesDeposit
  /-- [DPR:2007:116 art. 2] «contratto di assicurazione di cui all'articolo 2, comma 1, del decreto legislativo 7
      settembre 2005, n. 209, in tutti i casi in cui l'assicuratore si impegna al pagamento di una rendita o di un
      capitale al beneficiario ad una data prefissata». The input tells whether there is such a date. -/
  | lifePolicy (paysAtFixedDate : Bool)
  | other
  deriving DecidableEq, Repr

/-- Whether the regulation applies at all.
    [DPR:2007:116 art. 2] «Rientrano nel campo di applicazione del presente regolamento i seguenti rapporti
    contrattuali»
    [DPR:2007:116 art. 2] «L'applicazione del presente regolamento e' esclusa nei casi in cui il valore dei beni di cui
    al comma 1 non superi i cento euro.» -/
def inScope (r : Relationship) (value : NatCents) : Bool :=
  decide (euros 100 < value) &&
    match r with
    | .moneyDeposit | .securitiesDeposit => true
    | .lifePolicy paysAtFixedDate => paysAtFixedDate
    | .other => false

/-- A deposit of exactly one hundred euros is outside, one cent more is inside. -/
theorem hundred_euro_threshold :
    inScope .moneyDeposit (euros 100) = false ∧ inScope .moneyDeposit (euros 100 + 1) = true := by decide

/-! ## Dormant after ten years -/

/-- Who started an operation. -/
inductive Author where
  | holder
  /-- A third person delegated by the holder. -/
  | delegate
  | intermediary (delegatedInWriting : Bool)
  | stranger
  deriving DecidableEq, Repr

/-- Whether an operation keeps the relationship awake.
    [DPR:2007:116 art. 1] «alcuna operazione o movimentazione ad iniziativa del titolare del rapporto o di terzi da
    questo delegati, escluso l'intermediario non specificatamente delegato in forma scritta» -/
def countsAsMovement : Author → Bool
  | .holder | .delegate => true
  | .intermediary delegatedInWriting => delegatedInWriting
  | .stranger => false

/-- Interest or charges booked by the bank on its own do not interrupt the ten years. -/
theorem bank_bookings_do_not_count : countsAsMovement (.intermediary false) = false := rfl

/-- Last of the ten years that begin on `d`. [DPR:2007:116 art. 1] «per il periodo di tempo di 10 anni» -/
def tenYearsFrom (d : Date) : Date := plainExpiry d (.years 10)

/-- Whether the relationship is dormant on `today`; `movements`: days of the operations that count
    (`countsAsMovement`).
    [DPR:2007:116 art. 1] «non sia stata effettuata alcuna operazione o movimentazione ad iniziativa del titolare del
    rapporto o di terzi da questo delegati» «per il periodo di tempo di 10 anni decorrenti dalla data di libera
    disponibilita' delle somme e degli strumenti finanziari»
    The text lets the ten years run from the day on which the money could be freely disposed of, and does not say
    whether they start again after a movement. Two readings: only the first ten years count, or any ten years without
    movement. Where they agree the answer is given, where they differ it is `none`. A movement up to the day on which the
    money became available lies before the ten years. -/
def dormant (available : Date) (movements : List Date) (today : Date) : Option Bool :=
  if today ≤ tenYearsFrom available then some false
  else
    let quietFirst := movements.all fun m => decide (m ≤ available) || decide (tenYearsFrom available < m)
    let quietSince := movements.all fun m => decide (tenYearsFrom m < today)
    if quietFirst = quietSince then some quietFirst else none

theorem not_dormant_within_ten_years (a : Date) (ms : List Date) (t : Date) (h : t ≤ tenYearsFrom a) :
    dormant a ms t = some false := by simp [dormant, h]

/-- Without any movement both readings agree: dormant as soon as the ten years are over. -/
theorem dormant_without_movement (a t : Date) (h : ¬ t ≤ tenYearsFrom a) : dormant a [] t = some true := by
  simp [dormant, h]

/-- Money available from 10 March 2016: still awake on 10 March 2026, dormant the day after; one payment in 2020 and
    the text does not decide in 2031. -/
theorem dormant_examples :
    dormant ⟨2016, 3, 10⟩ [] ⟨2026, 3, 10⟩ = some false ∧ dormant ⟨2016, 3, 10⟩ [] ⟨2026, 3, 11⟩ = some true ∧
    dormant ⟨2016, 3, 10⟩ [⟨2016, 3, 10⟩] ⟨2026, 3, 11⟩ = some true ∧
    dormant ⟨2016, 3, 10⟩ [⟨2020, 5, 4⟩] ⟨2026, 3, 11⟩ = some false ∧
    dormant ⟨2016, 3, 10⟩ [⟨2020, 5, 4⟩] ⟨2031, 1, 1⟩ = none := by decide

/-! ## The invitation to the holder -/

/-- Whether the intermediary has to send the invitation now. No number of days is set for sending it. Before the ten
    years are over there is no invitation under this article.
    [DPR:2007:116 art. 3] «Al verificarsi delle condizioni di cui all'articolo 1, lettera b), l'intermediario invia» -/
def mustInvite (r : Relationship) (value : NatCents) (available : Date) (movements : List Date) (today : Date) :
    Option Bool :=
  if inScope r value then dormant available movements today else some false

inductive Channel where
  | registeredLetterWithReceipt
  /-- Message to a digital domicile of the addressee under the code of digital administration. -/
  | digitalDomicile
  | ordinaryLetter
  /-- Any other electronic message. -/
  | electronic
  | other
  deriving DecidableEq, Repr

/-- Whether the channel is the letter that art. 3 asks for or has the same effects.
    [DLGS:2005:82 art. 6] «Le comunicazioni elettroniche trasmesse ad uno dei domicili digitali di cui all'articolo
    3-bis producono, quanto al momento della spedizione e del ricevimento, gli stessi effetti giuridici delle
    comunicazioni a mezzo raccomandata
    con ricevuta di ritorno» «salvo che la legge disponga diversamente»
    Reading adopted: art. 3 of the regulation, which only names the letter, is no law that provides otherwise. The other
    reading, that naming the letter excludes everything else, would leave the rule of the code without use. -/
def Channel.asRegisteredLetter : Channel → Bool
  | .registeredLetterWithReceipt | .digitalDomicile => true
  | .ordinaryLetter | .electronic | .other => false

/-- The invitation an intermediary sends once a relationship is dormant. -/
structure Invitation where
  channel : Channel
  /-- To the last address the holder gave or that is otherwise known, or to a delegate of the holder. -/
  toLastKnownAddressOrDelegate : Bool
  /-- Days left to the addressee to give instructions, counted from receipt. -/
  daysFromReceipt : Nat
  /-- It invites to give instructions. -/
  invitesInstructions : Bool
  /-- It says that after the term the relationship is extinguished. -/
  warnsOfExtinction : Bool
  /-- It says that the money and securities then go to the fund. -/
  warnsOfTransferToFund : Bool
  deriving DecidableEq, Repr

/-- [DPR:2007:116 art. 3] «l'intermediario invia al titolare del rapporto, mediante lettera raccomandata con avviso di
    ricevimento indirizzata all'ultimo indirizzo comunicato o comunque conosciuto, o a terzi da lui eventualmente
    delegati, l'invito ad impartire disposizioni entro il termine di 180 giorni dalla data della ricezione,
    avvisandolo che, decorso tale termine, il rapporto verra' estinto e le somme ed i valori relativi a ciascun rapporto
    verranno devoluti al fondo» For the channel see `Channel.asRegisteredLetter`. A term other than 180 days is not the
    one of the article. -/
def Invitation.complies (i : Invitation) : Bool :=
  i.channel.asRegisteredLetter && i.toLastKnownAddressOrDelegate && i.invitesInstructions && i.daysFromReceipt == 180 &&
    i.warnsOfExtinction && i.warnsOfTransferToFund

/-- An electronic message outside a digital domicile is not the letter of the article, whatever it says. -/
theorem electronic_invitation_breaches (i : Invitation) (h : i.channel = .electronic) : i.complies = false := by
  simp [Invitation.complies, Channel.asRegisteredLetter, h]

/-- Last day for the holder. [DPR:2007:116 art. 3] «entro il termine di 180 giorni dalla data della ricezione» -/
def instructionsBy (received : Date) : Date := plainExpiry received (.days 180)

/-- Whether the relationship is extinguished on `today`. `received`: day of receipt of a complying invitation, if any;
    `movements`: days of the operations that count, since the invitation was sent; `instructionsOnly`: within the term
    the holder answered, but nothing was moved.
    [DPR:2007:116 art. 3] «Il rapporto non si estingue se, entro il predetto termine di 180 giorni, viene effettuata
    un'operazione o movimentazione ad iniziativa del titolare del rapporto o di terzi da questo delegati, escluso
    l'intermediario non specificatamente delegato in forma scritta.»
    The text leaves two cases open, `none`: the letter that never reached the holder (the term runs from receipt), and
    the answer without an operation (the letter invites to give instructions, the exception speaks of operations).
    Not modelled: other grounds on which the rights end ([DPR:2007:116 art. 3] «Restano impregiudicate la cause di
    estinzione dei diritti»). -/
def extinguished (received : Option Date) (movements : List Date) (instructionsOnly : Bool) (today : Date) :
    Option Bool :=
  match received with
  | none => none
  | some r =>
    if today ≤ instructionsBy r then some false
    else if movements.any fun m => decide (m ≤ instructionsBy r) then some false
    else if instructionsOnly then none
    else some true

/-- An intermediary that closes the account before the 180 days are over breaks the article. -/
theorem no_extinction_within_term (r : Date) (ms : List Date) (i : Bool) (t : Date) (h : t ≤ instructionsBy r) :
    extinguished (some r) ms i t = some false := by simp [extinguished, h]

/-- One movement within the term is enough, on whatever later day one looks. -/
theorem movement_saves (r m : Date) (ms : List Date) (i : Bool) (t : Date) (hm : m ∈ ms)
    (h : m ≤ instructionsBy r) : extinguished (some r) ms i t = some false := by
  have h' : (ms.any fun m => decide (m ≤ instructionsBy r)) = true :=
    List.any_eq_true.mpr ⟨m, hm, by simp [h]⟩
  simp only [extinguished, h', ite_true, ite_self]

/-- Received on 12 January 2026: the last day is 11 July 2026. -/
theorem instructions_example : instructionsBy ⟨2026, 1, 12⟩ = ⟨2026, 7, 11⟩ := by decide

/-! ## The yearly check whether holders are alive -/

/-- Last day of the check for a year.
    [DPR:2007:116 art. 3] «verificano, entro il 31 dicembre di ciascun anno, tramite servizio di cooperazione
    informatica con l'Agenzia delle entrate, esclusivamente per i dati strettamente necessari, l'esistenza in vita» -/
def lifeCheckBy (year : Int) : Date := ⟨year, 12, 31⟩

/-- Whose life has to be checked. [DPR:2007:116 art. 3] «l'esistenza in vita degli assicurati delle polizze vita, contro
    gli infortuni e titolari di prodotti di investimento assicurativo» for an insurer, «l'esistenza in vita dei titolari
    dei rapporti contrattuali di cui all'articolo 2» for the others. The second duty is not limited to dormant
    relationships. The whole regulation leaves out relationships of up to one hundred euros (`inScope`). -/
inductive Person where
  | insuredLife
  | insuredAccident
  | holderOfInsuranceInvestmentProduct
  | holderOfDepositOrSecurities
  deriving DecidableEq, Repr

def mustCheckLife (i : Intermediary) (p : Person) : Bool :=
  match i, p with
  | .insurer, .holderOfDepositOrSecurities => false
  | .insurer, _ => true
  | _, .holderOfDepositOrSecurities => true
  | _, _ => false

/-- One yearly check as an intermediary plans it. -/
structure LifeCheck where
  year : Int
  doneOn : Option Date
  throughRevenueAgency : Bool
  onlyStrictlyNecessaryData : Bool
  deriving DecidableEq, Repr

/-- The check was made in the year, by the service of the revenue agency, with no more data than needed. -/
def LifeCheck.complies (c : LifeCheck) : Bool :=
  (match c.doneOn with
    | none => false
    | some d => decide (⟨c.year, 1, 1⟩ ≤ d) && decide (d ≤ lifeCheckBy c.year)) &&
    c.throughRevenueAgency && c.onlyStrictlyNecessaryData

/-- What is done once a tax code turns out to belong to a dead person. -/
structure DeathStep where
  /-- Insurer: it starts paying the insured sum to the beneficiary by itself. -/
  startsPayment : Bool
  beneficiaryNamedInPolicy : Bool
  searchesBeneficiary : Bool
  /-- Others: registered letter with return receipt, or its equal (`Channel.asRegisteredLetter`), to the last known
  address or to a delegate of the holder, … -/
  registeredLetter : Bool
  /-- … inviting the possible lawful heirs to give instructions. -/
  invitesHeirs : Bool
  deriving DecidableEq, Repr

/-- [DPR:2007:116 art. 3] «In caso di corrispondenza tra il codice fiscale dell'assicurato e persona deceduta, l'impresa
    di assicurazione attiva la procedura per la corresponsione della somma assicurata al beneficiario, inclusa la
    ricerca del beneficiario ove non espressamente indicato nella polizza.»
    [DPR:2007:116 art. 3] «In caso di corrispondenza tra il codice fiscale del titolare del rapporto contrattuale e
    persona deceduta, l'intermediario invia al titolare del rapporto, mediante lettera raccomandata con avviso di
    ricevimento indirizzata all'ultimo indirizzo di residenza o di domicilio comunicato o comunque conosciuto, o a terzi
    da lui eventualmente delegati, l'invito ad impartire disposizioni da parte di possibili legittimi eredi.» -/
def deathStepComplies (i : Intermediary) (s : DeathStep) : Bool :=
  match i with
  | .insurer => s.startsPayment && (s.beneficiaryNamedInPolicy || s.searchesBeneficiary)
  | _ => s.registeredLetter && s.invitesHeirs

/-- An insurer that waits for a claim of the beneficiary breaks the article. -/
theorem insurer_may_not_wait (s : DeathStep) (h : s.startsPayment = false) : deathStepComplies .insurer s = false := by
  simp [deathStepComplies, h]

/-- Report of an insurer on the payments made. [DPR:2007:116 art. 3] «Le imprese di assicurazione riferiscono
    all'Istituto per la vigilanza sulle assicurazioni (IVASS), entro il 31 marzo dell'anno successivo, sui pagamenti
    effettuati ai beneficiari.» -/
def supervisorReportBy (year : Int) : Date := ⟨year + 1, 3, 31⟩

/-- Insurers also consult the national register of residents, once it is complete.
    [DPR:2007:116 art. 3] «A seguito del completamento dell'Anagrafe nazionale della popolazione residente (ANPR)»
    «accedono gratuitamente alla ANPR e la consultano obbligatoriamente almeno una volta all'anno» -/
def registerConsultationComplies (i : Intermediary) (registerComplete : Bool) (consultationsInYear : Nat) : Bool :=
  i != .insurer || !registerComplete || decide (1 ≤ consultationsInYear)

/-- Duties of art. 3, by paragraph. -/
inductive Duty where
  | invitation            -- 1
  | insurerLifeCheck      -- 1-bis, with the payment procedure and the report
  | otherLifeCheck        -- 1-ter, with the letter for the heirs
  | registerConsultation  -- 1-quinquies
  deriving DecidableEq, Repr

inductive Sanction where
  /-- Chapter II of title XVIII of the insurance code. -/
  | insuranceCode
  /-- By the Bank of Italy, under the articles of the banking act and of the finance act that are listed. -/
  | bankOfItaly
  deriving DecidableEq, Repr

/-- Sanction that art. 3 itself attaches to a breach; `none`: this article attaches none.
    [DPR:2007:116 art. 3] «La violazione degli obblighi di cui al comma 1-bis e' punita con le sanzioni previste dal
    capo II del titolo XVIII del codice delle assicurazioni private»
    [DPR:2007:116 art. 3] «La violazione degli obblighi di cui al comma 1-ter e' sanzionata dalla Banca d'Italia in base
    agli articoli 144, comma 1, 144-bis, 144-ter, 144-quater e 145 del decreto legislativo 1° settembre 1993, n. 385, e
    all'articolo 195 del decreto legislativo 24 febbraio 1998, n. 58» -/
def sanctionInArticle3 : Duty → Option Sanction
  | .insurerLifeCheck => some .insuranceCode
  | .otherLifeCheck => some .bankOfItaly
  | .invitation | .registerConsultation => none

/-! ## Report, list and transfer to the fund -/

/-- Report to the Ministry of the relationships whose conditions for extinction were met in `year`.
    [DPR:2007:116 art. 4] «Gli intermediari comunicano, entro il 31 marzo di ogni anno, al Ministero dell'economia e delle
    finanze i rapporti per i quali, nell'anno precedente, si siano verificate le condizioni per l'estinzione» -/
def ministryReportBy (year : Int) : Date := ⟨year + 1, 3, 31⟩

/-- The public list of the same relationships. -/
structure PublicList where
  publishedOn : Date
  /-- One notice for all, with the name, the date and the place of birth of each holder. -/
  cumulative : Bool
  namesHolders : Bool
  givesBirthDateAndPlace : Bool
  inNationalDaily : Bool
  onMinistryWebsite : Bool
  deriving DecidableEq, Repr

/-- [DPR:2007:116 art. 4] «e' pubblicato entro il medesimo termine del 31 marzo di ciascun anno, mediante avviso
    cumulativo, indicante il nome, la data ed il luogo di nascita di ciascun titolare del rapporto. La pubblicazione e'
    effettuata a cura dell'intermediario su un quotidiano a diffusione nazionale e sul sito web del Ministero
    dell'economia e delle finanze» -/
def PublicList.complies (l : PublicList) (year : Int) : Bool :=
  decide (l.publishedOn ≤ ministryReportBy year) && l.cumulative && l.namesHolders && l.givesBirthDateAndPlace &&
    l.inNationalDaily && l.onMinistryWebsite

/-- The list on the website of the intermediary alone is not enough. -/
theorem list_needs_daily_and_ministry (l : PublicList) (y : Int) (h : l.complies y = true) :
    l.inNationalDaily = true ∧ l.onMinistryWebsite = true := by
  simp [PublicList.complies] at h
  exact ⟨h.1.2, h.2⟩

/-- Who may be charged for the publication. [DPR:2007:116 art. 4] «con oneri a carico dei titolari del rapporto» -/
def publicationCostOnHolder : Bool := true

/-- Transfer to the fund, for relationships whose conditions for extinction were met in `year`.
    [DPR:2007:116 art. 4] «Gli intermediari provvedono, entro il 31 maggio di ogni anno, a riversare al fondo il denaro,
    gli strumenti finanziari e i titoli»
    Reading adopted: the 31 May that follows the report of 31 March, since the same article sets both yearly dates. The
    words do not name the year, so a later 31 May is the other reading. -/
def transferBy (year : Int) : Date := ⟨year + 1, 5, 31⟩

/-- The transfer itself. [DPR:2007:116 art. 4] «Gli intermediari provvedono al versamento delle relative somme
    all'entrata del bilancio dello Stato, con imputazione all'apposito capitolo n. 3382 del capo X, ai fini della
    successiva riassegnazione al fondo.» -/
def transferComplies (paidOn : Date) (year : Int) (toThatChapterOfStateBudget : Bool) : Bool :=
  decide (paidOn ≤ transferBy year) && toThatChapterOfStateBudget

/-- Whether money or securities may go to the fund on `today`: only after the relationship is extinguished. -/
def mayTransfer (received : Option Date) (movements : List Date) (instructionsOnly : Bool) (today : Date) :
    Option Bool := extinguished received movements instructionsOnly today

/-- Whole calendar for a bank deposit free since 10 March 2015: letter received on 1 April 2025, extinguished after 28
    September 2025, reported by 31 March and transferred by 31 May 2026. -/
theorem calendar_example :
    dormant ⟨2015, 3, 10⟩ [] ⟨2025, 4, 1⟩ = some true ∧ instructionsBy ⟨2025, 4, 1⟩ = ⟨2025, 9, 28⟩ ∧
    mayTransfer (some ⟨2025, 4, 1⟩) [] false ⟨2025, 9, 28⟩ = some false ∧
    mayTransfer (some ⟨2025, 4, 1⟩) [] false ⟨2025, 9, 29⟩ = some true ∧
    ministryReportBy 2025 = ⟨2026, 3, 31⟩ ∧ transferBy 2025 = ⟨2026, 5, 31⟩ := by decide

/-- Securities are sold before the transfer, and the fund gets the proceeds less the costs of the sale under the contract
    (par. 345-terdecies of art. 1 of L. 266/2005). Listed ones: at the market price, on one of the ten open market days
    before the last day for the transfer. Others: under the terms agreed at subscription, in the ten days before that
    day. `daysBefore`: open market days for listed securities, days for the others. -/
def saleOfSecuritiesComplies (listed : Bool) (daysBefore : Nat) (atMarketPrice onContractTerms : Bool) : Bool :=
  decide (1 ≤ daysBefore) && decide (daysBefore ≤ 10) && (if listed then atMarketPrice else onContractTerms)

/-- Unlisted securities that are objectively hard to sell are notified to the Ministry at least a month before the last
    day for the transfer; the Ministry then says how they pass to the fund (same paragraph, letter b). -/
def difficultSaleNoticeComplies (notified transferDay : Date) : Bool :=
  decide (plainExpiry notified (.months 1) ≤ transferDay)

/-! ## Rights that lapse by limitation -/

/-- Other sums that go to the fund when the right to them is time-barred (parr. 345-ter, 345-quater, 345-quinquies of
    art. 1 of L. 266/2005). -/
inductive LapsedSum where
  /-- Uncashed *assegno circolare*. -/
  | cashierCheque
  /-- Sum due under a life policy. The rule on supplementary pension schemes (art. 14 par. 3 of D.Lgs. 252/2005)
      stays untouched and is not modelled. -/
  | lifePolicy
  /-- Interest-bearing post office certificate issued on `issued`; only those issued after 14 April 2001. -/
  | postalCertificate (issued : Date)
  deriving DecidableEq, Repr

def LapsedSum.goesToFund : LapsedSum → Bool
  | .cashierCheque | .lifePolicy => true
  | .postalCertificate issued => decide ((⟨2001, 4, 14⟩ : Date) < issued)

/-- End of limitation for a cashier's cheque. [RD:1933:1736 art. 84] «L'azione contro l'emittente si prescrive nel termine
    di tre anni dall'emissione.» For the other sums the end of limitation is an input of the definitions below. -/
def chequeLimitation (issued : Date) : Date := civilExpiry issued (.years 3)

/-- Report to the Ministry by 31 March of the year after the one in which the limitation ended. For a life policy the
    insurer reports by 31 March of the year after the one in which it came to
    know of it (par. 345-octies): `known` is that year. Paragraphs 345-ter and 345-quinquies say for the report on
    cheques and certificates only "by 31 March of each year"; reading adopted: of the year of the payment. -/
def lapsedReportBy (s : LapsedSum) (limitationEnd : Date) (known : Int) : Date :=
  match s with
  | .lifePolicy => ⟨known + 1, 3, 31⟩
  | _ => ⟨limitationEnd.year + 1, 3, 31⟩

/-- Payment to the fund by 31 May of the year after the one in which the limitation ended. For a life policy of which
    the insurer came to know only in a later year (`known`) two paragraphs collide: 345-quater keeps that date,
    345-octies lets the insurer
    pay at the term of the regulation (31 May) also for sums of which it learns later. `none` then. -/
def lapsedPaymentBy (s : LapsedSum) (limitationEnd : Date) (known : Int) : Option Date :=
  if s = .lifePolicy ∧ limitationEnd.year < known then none else some ⟨limitationEnd.year + 1, 5, 31⟩

/-- The date of par. 345-quater can lie before the insurer has to report at all: limitation ended in 2024, known in
    2026. -/
theorem late_knowledge_example :
    lapsedReportBy .lifePolicy ⟨2024, 6, 1⟩ 2026 = ⟨2027, 3, 31⟩ ∧ lapsedPaymentBy .lifePolicy ⟨2024, 6, 1⟩ 2026 = none ∧
    lapsedPaymentBy .lifePolicy ⟨2024, 6, 1⟩ 2024 = some ⟨2025, 5, 31⟩ := by decide

/-- A cheque issued on 3 February 2023 lapses on 3 February 2026 and is paid to the fund by 31 May 2027. -/
theorem cheque_example :
    chequeLimitation ⟨2023, 2, 3⟩ = ⟨2026, 2, 3⟩ ∧
    lapsedPaymentBy .cashierCheque (chequeLimitation ⟨2023, 2, 3⟩) 2026 = some ⟨2027, 5, 31⟩ := by
  decide

/-- Whether somebody can still claim the sum from the fund. For cheques paragraph 345-ter keeps the right of the person
    who asked for the cheque to be issued (not of the payee) to have the sum back. For the others, dormant accounts
    included, neither act says it: `none`. -/
def claimAgainstFund (cheque applicant : Bool) : Option Bool :=
  if cheque && applicant then some true else none

/-! ## Fines for the report and the payment (par. 345-sexies of art. 1 of L. 266/2005) -/

inductive FundBreach where
  | reportMissing
  /-- The report gives false sums. -/
  | reportFalse
  | paymentMissing
  deriving DecidableEq, Repr

/-- Provision of D.Lgs. 471/1997 from which the measure of the fine is taken; for dormant accounts and for lapsed sums
    alike. -/
inductive FineRule where
  /-- Art. 1 par. 1, first sentence, on the sums due to the fund. -/
  | article1Paragraph1
  /-- Art. 1 par. 2, first sentence, on the sums due to the fund. -/
  | article1Paragraph2
  /-- Art. 13, on each sum not paid. -/
  | article13
  deriving DecidableEq, Repr

def fineRule : FundBreach → FineRule
  | .reportMissing => .article1Paragraph1
  | .reportFalse => .article1Paragraph2
  | .paymentMissing => .article13

/-- Fine in cents for a report that is missing at its term, from the `full` fine: the one for an omitted income tax return
    (art. 1 par. 1, first sentence, of D.Lgs. 471/1997) computed on the sums due to the fund. It is halved when the sums
    are reported within twenty days after the term. `none`: never reported. Half a cent is dropped, of which the
    paragraph says nothing. -/
def missingReportFine (full : NatCents) : Option Nat → NatCents
  | some d => if d = 0 then 0 else if d ≤ 20 then divRound full 2 .floor else full
  | none => full

/-- The twentieth day is the last one that halves the fine. -/
theorem twenty_day_cliff :
    missingReportFine 100000 (some 20) = 50000 ∧ missingReportFine 100000 (some 21) = 100000 := by decide

theorem missingReportFine_le (full : NatCents) (d : Option Nat) : missingReportFine full d ≤ full := by
  unfold missingReportFine divRound
  cases d with
  | none => exact Nat.le_refl _
  | some n =>
    show (if n = 0 then 0 else if n ≤ 20 then full / 2 else full) ≤ full
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.div_le_self _ _
      · exact Nat.le_refl _

end ItalianLaw.Business.DormantAccounts
