import ItalianLaw.Business.Meetings
import ItalianLaw.Civil.ContractForm

/-!
# The third sector: volunteers, workers, profits, assets

What a body of the third sector may pay to volunteers, workers and insiders, the ban on distributing profits, what becomes of
the assets, and who controls a social enterprise. Entry, form, members and organs are in `Public/ThirdSector.lean`.

    COVERS DLGS:2017:117 8-9
    COVERS DLGS:2017:117 16-18
    COVERS DLGS:2017:117 33-33
    COVERS DLGS:2017:117 36-36
    COVERS DLGS:2017:117 50-50
    COVERS DLGS:2017:112 1-21
    LEFT OUT DLGS:2017:112 1, 2, 6: shape, activities and name are in Public/ThirdSector.lean
    LEFT OUT DLGS:2017:112 9, 14, 15: accounts, insolvency and inspections
    LEFT OUT DLGS:2017:112 10: the deed must provide for auditors; their powers are not modelled
    LEFT OUT DLGS:2017:112 16, 18, 20: contributions to funds, tax relief and cover of costs; art. 18(9) makes artt. 16 and 18 depend on a European authorisation
    LEFT OUT DLGS:2017:112 17, 19, 21: transition, repeal and entry into force

Special law: these rules come before those of the Civil Code on associations (`Civil/Associations.lean`, for example its
`devolution`) and on companies.
-/

namespace ItalianLaw.Public.ThirdSectorConduct

open ItalianLaw.Core
open ItalianLaw.Business.Meetings (Year)

/-- Bodies with a rule of their own on the numbers of workers and volunteers. -/
inductive Category where
  /-- ODV. -/
  | volunteerOrganisation
  /-- APS. -/
  | socialPromotion
  | socialEnterprise
  /-- No ratio is set for the others. -/
  | other
  deriving DecidableEq, Repr

/-! ## Volunteers and workers -/

structure Reimbursement where
  flatRate : Bool
  actuallySpent : Bool
  documented : Bool
  /-- Within the limits and conditions that the body fixed beforehand. -/
  withinOwnRules : Bool
  /-- Only a self-declaration in the place of documents: sums of the day and of the month. -/
  selfDeclared : Option (NatCents × NatCents)
  /-- The organ has resolved for which expenses and activities self-declarations are admitted. -/
  resolution : Bool
  bloodOrOrganDonation : Bool
  deriving DecidableEq, Repr

/-- Whether a volunteer may be paid this sum. Pay is never allowed.
    [DLGS:2017:117 art. 17] «Al volontario possono essere rimborsate dall'ente del Terzo settore tramite il quale svolge l'attivita'
    soltanto le spese effettivamente sostenute e documentate per l'attivita' prestata, entro limiti massimi e alle condizioni
    preventivamente stabilite dall'ente medesimo. Sono in ogni caso vietati rimborsi spese di tipo forfetario.»
    [DLGS:2017:117 art. 17] «purche' non superino l'importo di 10 euro giornalieri e 150 euro mensili e l'organo sociale competente
    deliberi sulle tipologie di spese e le attivita' di volontariato per le quali e' ammessa questa modalita' di rimborso. La
    disposizione di cui al presente comma non si applica alle attivita' di volontariato aventi ad oggetto la donazione di sangue
    e di organi.» -/
def Reimbursement.lawful (r : Reimbursement) : Bool :=
  !r.flatRate && r.actuallySpent && r.withinOwnRules &&
    (r.documented || match r.selfDeclared with
      | none => false
      | some (day, month) =>
        decide (day ≤ euros 10) && decide (month ≤ euros 150) && r.resolution && !r.bloodOrOrganDonation)

/-- A clause that pays volunteers a fixed sum a day is unlawful, however small the sum. -/
theorem flat_rate_never (r : Reimbursement) (h : r.flatRate = true) : r.lawful = false := by
  simp [Reimbursement.lawful, h]

/-- Whether a paid contract of work with the same body is compatible with being its volunteer.
    [DLGS:2017:117 art. 17] «La qualita' di volontario e' incompatibile con qualsiasi forma di rapporto di lavoro subordinato o autonomo e
    con ogni altro rapporto di lavoro retribuito con l'ente di cui il volontario e' socio o associato o tramite il quale svolge
    la propria attivita' volontaria.» «Le disposizioni di cui al presente comma non si applicano agli operatori che prestano
    attivita' di soccorso per le organizzazioni» of two laws of Bolzano and Trento (`alpineRescue`).
    [DLGS:2017:117 art. 17] «Le disposizioni di cui al presente titolo non si applicano agli operatori volontari del servizio civile
    universale, al personale impiegato all'estero a titolo volontario nelle attivita' di cooperazione internazionale allo
    sviluppo, nonche' agli operatori che prestano le attivita' di cui alla legge 21 marzo 2001, n. 74» (`outsideTheTitle`:
    `none`). -/
def workAndVolunteering (alpineRescue outsideTheTitle : Bool) : Option Bool :=
  if outsideTheTitle then none else some alpineRescue

/-- Whether the body must insure its volunteers. [DLGS:2017:117 art. 18] «devono assicurarli contro gli infortuni e le malattie connessi
    allo svolgimento dell'attivita' di volontariato, nonche' per la responsabilita' civile verso i terzi»
    [DLGS:2017:112 art. 13] «L'impresa sociale deve assicurare i volontari» -/
def mustInsure (volunteers : Nat) : Bool := decide (0 < volunteers)

/-- Whether the number of workers is lawful. Rules on their need and on the prevalence of volunteers come on top.
    [DLGS:2017:117 art. 33] «il numero dei lavoratori impiegati nell'attivita' non puo' essere superiore al cinquanta per cento del numero
    dei volontari»
    [DLGS:2017:117 art. 36] «il numero dei lavoratori impiegati nell'attivita' non puo' essere superiore al cinquanta per cento del numero
    dei volontari o al venti per cento del numero degli associati», «fermo restando il rispetto di quanto disposto dall'articolo 35,
    comma 1»
    [DLGS:2017:117 art. 36] «fatto comunque salvo quanto disposto dall'articolo 17, comma 5» (`workAndVolunteering`).
    [DLGS:2017:112 art. 13] «Salva la specifica disciplina per gli enti di cui all'articolo 1, comma 3», «il numero dei volontari impiegati
    nell'attivita' d'impresa», «non puo' essere superiore a quello dei lavoratori»
    For an APS `none` if only one of the two limits is kept: the word that joins them may allow the body to choose, or may
    forbid passing either. -/
def workersLawful (c : Category) (workers volunteers members : Nat) : Option Bool :=
  match c with
  | .volunteerOrganisation => some (decide (2 * workers ≤ volunteers))
  | .socialPromotion =>
    match decide (2 * workers ≤ volunteers), decide (5 * workers ≤ members) with
    | true, true => some true
    | false, false => some false
    | _, _ => none
  | .socialEnterprise => some (decide (volunteers ≤ workers))
  | _ => some true

/-- What an ODV may take for an activity of general interest: only documented expenses, unless the activity is a secondary one.
    [DLGS:2017:117 art. 33] «Salvo quanto previsto dal comma 3», «possono ricevere, soltanto il rimborso delle spese effettivamente
    sostenute e documentate», «salvo che tale attivita' sia svolta quale attivita' secondaria e strumentale» -/
def odvPriceLawful (secondaryActivity : Bool) (price documentedExpenses : NatCents) : Bool :=
  secondaryActivity || decide (price ≤ documentedExpenses)

/-- No body with volunteers could be an ODV and a social enterprise by these numbers. -/
theorem opposite_ratios (w v m : Nat) (h₁ : workersLawful .volunteerOrganisation w v m = some true)
    (h₂ : workersLawful .socialEnterprise w v m = some true) : w = 0 ∧ v = 0 := by
  simp only [workersLawful, Option.some.injEq, decide_eq_true_eq] at h₁ h₂
  omega

/-- Whether the highest and the lowest yearly gross pay of employees are close enough. `provenNeed`: specific skills needed for
    the activity of general interest.
    [DLGS:2017:117 art. 16] «la differenza retributiva tra lavoratori dipendenti non puo' essere superiore al rapporto uno a otto, da
    calcolarsi sulla base della retribuzione annua lorda. In presenza di comprovate esigenze attinenti alla necessita' di
    acquisire specifiche competenze ai fini dello svolgimento delle attivita' di interesse generale di cui all'articolo 5,
    comma 1, il rapporto di cui al periodo precedente e' stabilito in uno a dodici.»
    [DLGS:2017:112 art. 13] «non puo' essere superiore al rapporto uno ad otto», «In presenza di comprovate esigenze», «il rapporto di
    cui al periodo precedente e' stabilito in uno a dodici» -/
def payRatioLawful (highest lowest : NatCents) (provenNeed : Finding) : Option Bool :=
  if highest ≤ 8 * lowest then some true
  else if 12 * lowest < highest then some false
  else provenNeed.decide true false

/-! ## No distribution of profits -/

inductive Payment where
  /-- To a holder of an office. -/
  | office (outOfProportion aboveComparableBodies : Finding)
  | worker (pay collective : NatCents) (provenNeed : Finding)
  | purchase (price normalValue : NatCents) (validEconomicReasons : Finding)
  /-- Sale or service to a member, founder, member of an organ, donor, their relatives or their companies. -/
  | insider (betterThanMarket onlyForWhoTheyAre objectOfTheActivity : Bool)
  /-- Interest in basis points a year. -/
  | loan (fromBankOrIntermediary : Bool) (rate reference : BasisPoints)
  /-- Yearly pay of financial instruments other than shares; `bondRate`: highest interest of postal savings bonds. -/
  | instruments (socialEnterprise toBankOrIntermediary : Bool) (rate bondRate : BasisPoints)
  deriving DecidableEq, Repr

/-- Whether a payment is one of the cases always counted as indirect distribution. `some false` means that it is not on the
    list, not that it is lawful for every other reason. The law on social enterprises has the same cases and one more, on financial
    instruments.
    [DLGS:2017:117 art. 8] «compensi individuali non proporzionati all'attivita' svolta, alle responsabilita' assunte e alle specifiche
    competenze o comunque superiori a quelli previsti in enti che operano nei medesimi o analoghi settori e condizioni»
    [DLGS:2017:117 art. 8] «superiori del quaranta per cento rispetto a quelli previsti, per le medesime qualifiche, dai contratti
    collettivi», «salvo comprovate esigenze attinenti alla necessita' di acquisire specifiche competenze»
    [DLGS:2017:117 art. 8] «l'acquisto di beni o servizi per corrispettivi che, senza valide ragioni economiche, siano superiori al loro
    valore normale»
    [DLGS:2017:117 art. 8] «a condizioni piu' favorevoli di quelle di mercato», «esclusivamente in ragione della loro qualita', salvo che
    tali cessioni o prestazioni non costituiscano l'oggetto dell'attivita' di interesse generale»
    [DLGS:2017:117 art. 8] «a soggetti diversi dalle banche e dagli intermediari finanziari autorizzati, di interessi passivi, in
    dipendenza di prestiti di ogni specie, superiori di quattro punti al tasso annuo di riferimento»
    [DLGS:2017:112 art. 3] «la remunerazione degli strumenti finanziari diversi dalle azioni o quote, a soggetti diversi dalle banche e
    dagli intermediari finanziari autorizzati, in misura superiore a due punti rispetto al limite massimo previsto per la
    distribuzione di dividendi» (that limit is in `dividendLawful`)
    [DLGS:2017:117 art. 8] «Il predetto limite puo' essere aggiornato con decreto»
    [DLGS:2017:112 art. 3] «superiori di quattro punti al tasso annuo di riferimento. Il predetto limite puo' essere aggiornato con
    decreto», «salvo comprovate esigenze attinenti alla necessita'», «salvo che tali cessioni o prestazioni» -/
def indirectDistribution : Payment → Option Bool
  | .office p a => ItalianLaw.Civil.ContractForm.anyGround [p, a]
  | .worker pay collective need =>
    if pay * 100 ≤ collective * 140 then some false else need.decide false true
  | .purchase price normal reasons => if price ≤ normal then some false else reasons.decide false true
  | .insider better only object => some (better && only && !object)
  | .loan bank rate reference => some (!bank && decide (reference + 400 < rate))
  | .instruments social bank rate bondRate => some (social && !bank && decide (bondRate + 250 + 200 < rate))

/-- Four points over the reference rate are allowed, one hundredth more is not; a bank may ask for any rate here. -/
theorem loan_threshold (reference rate : BasisPoints) :
    indirectDistribution (.loan true rate reference) = some false ∧
    (indirectDistribution (.loan false rate reference) = some true ↔ reference + 400 < rate) := by
  simp [indirectDistribution]

/-- Whether a clause that gives profits, surpluses or reserves to founders, members, workers or directors stands, also on
    withdrawal.
    [DLGS:2017:117 art. 8] «e' vietata la distribuzione, anche indiretta, di utili ed avanzi di gestione, fondi e riserve comunque
    denominate a fondatori, associati, lavoratori e collaboratori, amministratori ed altri componenti degli organi sociali, anche
    nel caso di recesso o di ogni altra ipotesi di scioglimento individuale del rapporto associativo»
    Social enterprises in the form of a company may pay dividends within limits: less than half of the yearly profit after
    earlier losses goes to all the uses of art. 3(3) together, and the dividend stays within the rate of postal savings
    bonds (`bondRate`) plus two and a half points on the capital paid in.
    [DLGS:2017:112 art. 3] «Salvo quanto previsto dal comma 3 e dall'articolo 16», «L'impresa sociale puo' destinare una quota inferiore al
    cinquanta per cento degli utili e degli avanzi di gestione annuali, dedotte eventuali perdite maturate negli esercizi
    precedenti: a) se costituita nelle forme di cui al libro V del codice civile», «di dividendi ai soci, in misura comunque non
    superiore all'interesse massimo dei buoni postali fruttiferi, aumentato di due punti e mezzo rispetto al capitale
    effettivamente versato»
    Not modelled: in the form of a company [DLGS:2017:112 art. 3] «e' ammesso il rimborso al socio del capitale effettivamente versato
    ed eventualmente rivalutato o aumentato»; that is no dividend.
    Rebates to members of a cooperative are not a distribution (art. 3(2-bis)): see `Business/Cooperatives.lean`. -/
def dividendLawful (socialEnterprise companyForm : Bool) (profit earlierLosses otherUses dividend paidIn : NatCents)
    (bondRate : BasisPoints) : Bool :=
  dividend == 0 || (socialEnterprise && companyForm && decide (2 * (dividend + otherUses) < profit - earlierLosses) &&
    decide (dividend * 10000 ≤ paidIn * (bondRate + 250)))

/-- Outside social enterprises in the form of a company every dividend is unlawful. -/
theorem no_dividend_elsewhere (s c : Bool) (p l o d k : NatCents) (r : BasisPoints) (h : (s && c) = false) :
    dividendLawful s c p l o d k r = true ↔ d = 0 := by
  cases s <;> cases c <;> simp_all [dividendLawful]

/-! ## The end of the body -/

/-- Whether a clause on the remaining assets stands.
    [DLGS:2017:117 art. 9] «il patrimonio residuo e' devoluto, previo parere positivo dell'Ufficio di cui all'articolo 45, comma 1, e salva
    diversa destinazione imposta dalla legge, ad altri enti del Terzo settore secondo le disposizioni statutarie o dell'organo
    sociale competente o, in mancanza, alla Fondazione Italia Sociale»
    [DLGS:2017:112 art. 12] «e' devoluto, salvo quanto specificamente previsto in tema di societa' cooperative, ad altri enti del Terzo
    settore costituiti ed operanti da almeno tre anni o ai fondi di cui all'articolo 16, comma 1, secondo le disposizioni
    statutarie. La disposizione di cui al presente comma non si applica agli enti di cui all'articolo 1, comma 3.» (Voluntary end or
    loss of the qualification.) `yearsActive`: of the recipient. So this does not judge the clause of a religious body with a
    social enterprise; for a cooperative the mutual funds of art. 2514 of the Civil Code count as `imposedByLaw`. -/
def devolutionClauseStands (socialEnterprise imposedByLaw toThirdSectorBody toPromotionFund : Bool) (yearsActive : Nat) : Bool :=
  imposedByLaw ||
    if socialEnterprise then toPromotionFund || (toThirdSectorBody && decide (3 ≤ yearsActive)) else toThirdSectorBody

/-- A clause that gives the assets back to the members does not stand, unless a law orders it. -/
theorem not_back_to_members (s : Bool) (y : Nat) : devolutionClauseStands s false false false y = false := by
  cases s <;> rfl

inductive Opinion where
  | positive | negative | notAsked
  /-- Asked for, received by the office on that day, and not answered. -/
  | silentSince (received : Date)
  deriving DecidableEq, Repr

/-- Whether an act that gives away the remaining assets is void.
    [DLGS:2017:117 art. 9] «Il parere e' reso entro trenta giorni dalla data di ricezione della richiesta», «decorsi i quali il parere si
    intende reso positivamente. Gli atti di devoluzione del patrimonio residuo compiuti in assenza o in difformita' dal parere
    sono nulli.» -/
def devolutionVoid (o : Opinion) (actOn : Date) : Bool :=
  match o with
  | .positive => false
  | .negative | .notAsked => true
  | .silentSince r => decide (actOn.toEpochDays ≤ (plainExpiry r (.days 30)).toEpochDays)

theorem silence_of_30_days :
    devolutionVoid (.silentSince ⟨2027, 3, 1⟩) ⟨2027, 3, 31⟩ = true ∧
    devolutionVoid (.silentSince ⟨2027, 3, 1⟩) ⟨2027, 4, 1⟩ = false := by decide

/-- What a body has to give away. One that is struck off and goes on under the Civil Code gives only what it gained while it was
    registered.
    [DLGS:2017:117 art. 50] «deve preventivamente devolvere il proprio patrimonio ai sensi dell'articolo 9, limitatamente all'incremento
    patrimoniale realizzato negli esercizi in cui l'ente e' stato iscritto nel Registro unico nazionale»
    A social enterprise in the form of a company first deducts capital and dividends resolved.
    [DLGS:2017:112 art. 12] «dedotto, nelle imprese sociali costituite nelle forme di cui al libro V del codice civile, il capitale
    effettivamente versato dai soci, eventualmente rivalutato o aumentato, e i dividendi deliberati e non distribuiti»
    `capitalAndDividends` is 0 for every other body. -/
def toGiveAway (goesOnUnderCivilCode : Bool) (assets gainWhileRegistered capitalAndDividends : NatCents) : NatCents :=
  if goesOnUnderCivilCode then min assets gainWhileRegistered else assets - capitalAndDividends

/-! ## Social enterprises: who controls and who decides -/

/-- Whether a deed that limits goods and services to the members keeps a body from being a social enterprise.
    [DLGS:2017:112 art. 1] «gli enti i cui atti costitutivi limitino, anche indirettamente, l'erogazione dei beni e dei servizi in favore dei
    soli soci o associati»
    [DLGS:2017:112 art. 1] «Le cooperative sociali e i loro consorzi, di cui alla legge 8 novembre 1991, n. 381, acquisiscono di diritto la
    qualifica di imprese sociali.» «fermo restando l'ambito di attivita' di cui all'articolo 1 della citata legge» -/
def mayQualify (publicBody limitedToMembers socialCooperative : Bool) : Bool :=
  socialCooperative || (!publicBody && !limitedToMembers)

/-- Whether `who` may control or direct a social enterprise, and the last day to challenge a decision taken against the ban (it
    can be annulled). `barred`: a company of one natural person, a body for profit or a public administration.
    [DLGS:2017:112 art. 4] «non possono esercitare attivita' di direzione e coordinamento o detenere, in qualsiasi forma, anche analoga,
    congiunta o indiretta, il controllo di un'impresa sociale ai sensi dell'articolo 2359 del codice civile», «ad eccezione delle
    associazioni o fondazioni di diritto privato ex Ipab»
    [DLGS:2017:112 art. 4] «Le decisioni assunte in violazione del divieto di cui al comma 3 sono annullabili e possono essere impugnate in
    conformita' delle norme del codice civile entro il termine di centottanta giorni.» The day from which the term runs is
    not named. -/
def mayControl (barred formerPublicCharity : Bool) : Bool := !barred || formerPublicCharity
def challengeBy (from' : Date) : Date := plainExpiry from' (.days 180)

/-- Whether a clause on who appoints the board stands. [DLGS:2017:112 art. 7] «la nomina della maggioranza dei componenti dell'organo di
    amministrazione e' riservata all'assemblea degli associati o dei soci dell'impresa sociale»
    [DLGS:2017:112 art. 7] «Fermo restando quanto previsto dal decreto legislativo 8 aprile 2013, n. 39, l'atto costitutivo deve prevedere
    specifici requisiti di onorabilita', professionalita' ed indipendenza per coloro che assumono cariche sociali.»
    Not modelled: [DLGS:2017:112 art. 7] «Non possono assumere la presidenza dell'impresa sociale rappresentanti degli enti di cui
    all'articolo 4, comma 3.» (`barred` in `mayControl`.) -/
def outsideAppointmentsStand (board appointedOutside : Nat) : Bool := decide (board < 2 * (board - appointedOutside))

/-- One seat of three may be filled from outside, two of four may not. -/
theorem outside_seats : outsideAppointmentsStand 3 1 = true ∧ outsideAppointmentsStand 4 2 = false := by decide

/-- What the statute of a social enterprise must provide for its workers: a place in the organs above half of the limits for short
    balance sheets, and rules on their part in the meeting in every case.
    [DLGS:2017:112 art. 11] «nelle imprese sociali che superino due dei limiti indicati nel primo comma dell'articolo 2435-bis del codice
    civile ridotti della meta', la nomina, da parte dei lavoratori ed eventualmente degli utenti di almeno un componente sia
    dell'organo di amministrazione che dell'organo di controllo»
    [DLGS:2017:112 art. 11] «Il presente articolo non si applica alle imprese sociali costituite nella forma di societa' cooperativa a
    mutualita' prevalente e agli enti di cui all'articolo 1, comma 3.» -/
def workersNameAMember (exempt : Bool) (y : Year) : Bool :=
  let l := ItalianLaw.Business.Meetings.abbreviatedLimits
  !exempt && decide (2 ≤ y.exceeded ⟨l.assets / 2, l.revenue / 2, l.employees / 2⟩)

/-- Whether the statute must let a rejected applicant or an excluded member turn to the meeting, as far as the legal form allows.
    [DLGS:2017:112 art. 8] «gli atti costitutivi o gli statuti disciplinano la facolta' per l'istante di investire l'assemblea degli associati
    o dei soci, o un altro organo eletto dalla medesima, in relazione ai provvedimenti di diniego di ammissione o di esclusione» -/
def appealClauseNeeded (compatibleWithForm : Bool) : Bool := compatibleWithForm

/-- Whether a transformation, merger, division or transfer of the business has effect. `decision`: of the ministry, if it has
    answered within the ninety days; otherwise ninety days from the notice.
    [DLGS:2017:112 art. 12] «L'efficacia degli atti di cui al comma 1 e' subordinata all'autorizzazione del Ministero del lavoro e delle
    politiche sociali, che si intende concessa decorsi novanta giorni dalla ricezione della notificazione.»
    [DLGS:2017:112 art. 12] «Salvo quanto specificamente previsto dal codice civile per le societa' cooperative» -/
def changeAuthorised (decision : Option Bool) (noticeReceived today : Date) : Bool :=
  decision.getD (decide ((plainExpiry noticeReceived (.days 90)).toEpochDays < today.toEpochDays))

/-- Last day to deposit deed and changes with the register of enterprises. [DLGS:2017:112 art. 5] «devono essere depositati entro trenta
    giorni a cura del notaio o degli amministratori presso l'ufficio del registro delle imprese» -/
def depositBy (deed : Date) : Date := plainExpiry deed (.days 30)

end ItalianLaw.Public.ThirdSectorConduct
