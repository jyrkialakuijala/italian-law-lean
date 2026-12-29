import ItalianLaw.Business.Agency
import ItalianLaw.Civil.Limitation
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Brokerage: registration, commission, duties and incompatibilities of the mediator

The Civil Code gives the general rules, and its art. 1765 saves the special laws. L. 39/1989 is the special law for most
mediators: only those who are registered have a right to the commission, and where nothing is agreed the board of the
chamber of commerce, not the court, sets it.

COVERS RD:1942:262 1754-1765
COVERS L:1989:39 1-11
COVERS DLGS:2010:59 73
LEFT OUT RD:1942:262 1763: only says that the mediator may stand surety for a party
LEFT OUT L:1989:39 2: the personal requirements for entry (paragraph 3) are missing; the duty to register is used
LEFT OUT L:1989:39 4, 7: commissions suppressed by DL:2006:223 art. 11, functions now with Ministry and chambers
LEFT OUT L:1989:39 9, 10, 11: transition of 1989, repeal of the law before it, power to make the regulation
LEFT OUT DLGS:2010:59 73: the way of notifying the start of the activity, and activities outside L. 39/1989

Of the regulation DM:1990:452 only artt. 17 and 21, on printed forms, are used.

In `Business/Agency.lean` are already: who is a mediator (`isMediator`), the commission in conditional, voidable and
void contracts (`mediatorFee`), expenses (`expensesOwed`), the mediator who withholds a name (`mediatorAnswers`), and
the order of sources of art. 1755 (`feeFrom`). Those are the general rules: for a mediator under L. 39/1989 use
`commissionDue`, `expensesDue` and `feeBy` here instead. Exchange agents, public, maritime and credit mediators have
provisions of their own (for example L. 478/1968 and D.Lgs. 385/1993, art. 128-sexies), not modelled: for them the
answers here on commission, expenses, amount and incompatibility are `none`.
-/

namespace ItalianLaw.Civil.Brokerage

open ItalianLaw.Core ItalianLaw.Business

/-! ## Which law -/

inductive Kind where
  | estateAgent
  /-- Goods, services, businesses, agents with a mandate for a fee, and every other mediator not named below. -/
  | otherMediator
  /-- *Agente di cambio*. -/
  | exchangeAgent
  | publicMediator
  | maritimeMediator
  | creditMediator
  deriving DecidableEq, Repr

/-- Whether L. 39/1989 governs the mediator. [RD:1942:262 art. 1765] «Sono salve le disposizioni delle leggi speciali.»
    [L:1989:39 art. 1] «Le norme previste dalla presente legge si applicano ai mediatori di cui al capo XI del titolo
    III del libro IV del codice civile, eccezion fatta per gli agenti di cambio, per i mediatori pubblici e per i
    mediatori marittimi, categorie per le quali continuano ad avere applicazione le disposizioni attualmente in vigore.»
    `none` for credit mediation: it is not among the exceptions, but [L:1989:39 art. 5] «rimane assoggettato alla
    relativa disciplina di settore e ai relativi controlli», and how much of this law that leaves is not said. -/
def Kind.underSpecialLaw : Kind → Option Bool
  | .estateAgent | .otherMediator => some true
  | .exchangeAgent | .publicMediator | .maritimeMediator => some false
  | .creditMediator => none

/-! ## Registration and the right to the commission -/

/-- What a person does. -/
structure Activity where
  mediates : Bool
  /-- Works for the conclusion of deals on immovables or businesses, on a mandate for consideration. -/
  paidMandateOnLandOrBusiness : Bool
  occasional : Bool
  deriving DecidableEq, Repr

/-- Whether whoever does this must be registered, if L. 39/1989 governs him (`Kind.underSpecialLaw`). [L:1989:39 art. 2]
    «devono iscriversi coloro che svolgono o intendono svolgere l'attivita' di mediazione, anche se esercitata in modo
    discontinuo o occasionale», «L'iscrizione al ruolo deve essere richiesta anche se l'attivita' viene esercitata in
    modo occasionale o discontinuo, da coloro che svolgono, su mandato a titolo oneroso, attivita' per la conclusione di
    affari relativi ad immobili od aziende.» The roll itself is gone, the registration is not: [DLGS:2010:59 art. 73]
    «E' soppresso il ruolo di cui all'articolo 2 della legge 3 febbraio 1989, n. 39», but «i richiami al ruolo contenuti
    nella legge 3 febbraio 1989, n. 39, si intendono riferiti alle iscrizioni previste dal presente articolo nel
    registro delle imprese o nel repertorio delle notizie economiche e amministrative (REA)». That article is in force
    since 8 May 2010. -/
def Activity.mustRegister (a : Activity) : Bool := a.mediates || a.paidMandateOnLandOrBusiness

/-- A single deal is enough: the law has no exemption for the occasional mediator. -/
theorem no_exemption_for_occasional (a : Activity) (b : Bool) :
    ({ a with occasional := b } : Activity).mustRegister = a.mustRegister :=
  rfl

/-- Whether each party owes the commission. [L:1989:39 art. 6] «Hanno diritto alla provvigione soltanto coloro che sono
    iscritti nei ruoli.» For one who is registered, the rules of the Civil Code (`Agency.mediatorFee`):
    [RD:1942:262 art. 1755] «Il mediatore ha diritto alla provvigione da ciascuna delle parti, se l'affare e' concluso
    per effetto del suo intervento.»
    [RD:1942:262 art. 1757] «Se il contratto e' sottoposto a
    condizione sospensiva, il diritto alla provvigione sorge nel momento in cui si verifica la condizione.»
    [RD:1942:262 art. 1758] «Se l'affare e' concluso per l'intervento di piu' mediatori, ciascuno di essi ha diritto a
    una quota della provvigione.» On which day the registration must exist (work, conclusion, claim) the law does not
    say; it is an input. `none`: a mediator outside this law, for whom special provisions remain that are not modelled, or
    one of the cases left open by `Agency.mediatorFee`.
    -/
def commissionDue (k : Kind) (registered byHisWork : Bool) (d : Agency.Deal) : Option Bool :=
  if k.underSpecialLaw = some true then
    if registered then Agency.mediatorFee .codeAlone byHisWork d else some false
  else none

/-- An unregistered estate agent has no right to a commission, however useful his work was, and whatever the state of
    the contract. -/
theorem unregistered_agent_gets_nothing (w : Bool) (d : Agency.Deal) :
    commissionDue .estateAgent false w d = some false := rfl

/-- FINDING: the general rules alone give the wrong answer for mediators under L. 39/1989: a firm deal made by the work
    of an unregistered agent earns the commission by art. 1755 of the Civil Code, and none by art. 6 of the special law,
    which art. 1765 saves. -/
theorem special_law_takes_the_commission_away :
    Agency.mediatorFee .codeAlone true .firm = some true ∧
    commissionDue .otherMediator false true .firm = some false := by decide

/-- What an unregistered mediator under this law must give back to the parties, of the commissions he has received.
    [L:1989:39 art. 8] «Chiunque esercita l'attivita' di mediazione senza essere iscritto nel ruolo e' punito con la
    sanzione amministrativa del pagamento di una somma compresa fra euro 7.500 e euro 15.000 ed e' tenuto alla
    restituzione alle parti contraenti delle provvigioni percepite.» -/
def mustGiveBack (registered : Bool) (received : NatCents) : NatCents := if registered then 0 else received

/-- What follows from working without registration. -/
structure Unregistered where
  /-- Least and greatest administrative sanction. -/
  sanction : NatCents × NatCents
  /-- Also the penalties of art. 348 of the Criminal Code and the rule of art. 2231 of the Civil Code. -/
  crimeAndNoClaim : Bool
  deriving DecidableEq, Repr

/-- [L:1989:39 art. 8] The sanction of its first paragraph, quoted at `mustGiveBack`, and then «A coloro che siano gia'
    incorsi nella sanzione di cui al comma 1, anche se vi sia stato pagamento con effetto liberatorio, si applicano le
    pene previste dall'articolo 348 del codice penale, nonche' l'articolo 2231 del codice civile.» For art. 2231 see
    `Professions.Registration.payClaim`. Not modelled: a conviction is published (paragraph 3). -/
def unregistered (alreadySanctioned : Bool) : Unregistered := ⟨(euros 7500, euros 15000), alreadySanctioned⟩

/-- Whether whoever gave the order owes the expenses. [RD:1942:262 art. 1756] «Salvo patti o usi contrari, il mediatore
    ha diritto al rimborso delle spese nei confronti della persona per incarico della quale sono state eseguite anche se
    l'affare non e' stato concluso.» `none` for one who should be registered and is not, since art. 6 and art. 8 of
    L. 39/1989 speak of the commission only; and for a mediator outside that law, whose own provisions are not modelled.
    -/
def expensesDue (k : Kind) (registered contraryPactOrUsage : Bool) : Option Bool :=
  if k.underSpecialLaw = some true ∧ (registered = true ∨ contraryPactOrUsage = true) then
    some (Agency.expensesOwed contraryPactOrUsage)
  else none

/-- Whether everybody who works for an organised enterprise of mediation needs an entry of his own, and to whom one who
    is registered may pass his functions. [L:1989:39 art. 3] «Tutti coloro che esercitano, a qualsiasi titolo, le
    attivita' disciplinate dalla presente legge per conto di imprese organizzate, anche in forma societaria, per
    l'esercizio dell'attivita' di mediazione debbono essere iscritti nel ruolo.», «l'iscritto non puo' delegare le
    funzioni relative all'esercizio della mediazione, se non ad altro agente di affari in mediazione iscritto nel ruolo»
    -/
def mayAct (personRegistered : Bool) : Bool := personRegistered

/-! ## Amount of the commission -/

/-- Who sets the commission and the share of each party. -/
inductive FeeBy where
  | general (s : Agency.Source)
  /-- The board of the chamber of commerce, taking account of local usages. -/
  | chamberBoard
  deriving DecidableEq, Repr

/-- The source that decides, given which of them say something. [L:1989:39 art. 6] «La misura delle provvigioni e la
    proporzione in cui questa deve gravare su ciascuna delle parti, in mancanza di patto, sono determinate dalle giunte
    camerali, sentito il parere della commissione provinciale di cui all'articolo 7 e tenendo conto degli usi locali.»
    The commission of art. 7 is suppressed, and [DL:2006:223 art. 11] its functions «sono svolte rispettivamente dal
    Ministero dello sviluppo economico e dalle camere di commercio, industria, artigianato e agricoltura».
    `none`: without a pact and without a decision of the board, since this law does not say whether one goes back to
    [RD:1942:262 art. 1755] «in mancanza di patto, di tariffe professionali o di usi, sono determinate dal giudice
    secondo equita'»; and every mediator outside this law, whose own provisions are not modelled. -/
def feeBy (k : Kind) (boardDecided : Bool) (says : Agency.Source → Bool) : Option FeeBy :=
  if k.underSpecialLaw = some true then
    if says .parties then some (.general .parties) else if boardDecided then some .chamberBoard else none
  else none

/-- An agreed commission stands under the Code and under L. 39/1989. No limit to its amount is named. -/
theorem agreed_commission_wins (k : Kind) (b : Bool) (says : Agency.Source → Bool)
    (hk : k.underSpecialLaw = some true) (h : says .parties = true) :
    feeBy k b says = some (.general .parties) ∧
    Agency.feeFrom (.mediation .codeAlone) says = some .parties :=
  ⟨by simp [feeBy, hk, h], Agency.agreed_fee_wins _ _ (by simp) h⟩

/-- FINDING: where the parties fixed no commission, the two laws send to different deciders. By art. 1755 of the Civil
    Code the court decides in the end; for an estate agent art. 6 of L. 39/1989 names not the court but the board of
    the chamber, whose decision comes before usages. -/
theorem silent_pact_goes_to_the_board :
    Agency.feeFrom (.mediation .codeAlone) (fun _ => false) = some .court ∧
    (∀ says : Agency.Source → Bool, says .parties = false → feeBy .estateAgent true says = some .chamberBoard) ∧
    ∀ b says, feeBy .estateAgent b says ≠ some (.general .court) := by
  refine ⟨by decide, fun s h => by simp [feeBy, h, Kind.underSpecialLaw], fun b s => ?_⟩
  cases h : s .parties <;> cases b <;> simp [feeBy, h, Kind.underSpecialLaw]

/-! ## Time -/

/-- Day on which the right to the commission arises. `conditionMet` is the day on which a suspensive condition is met;
    `suspended` tells whether there is one. [RD:1942:262 art. 1757] «il diritto alla provvigione sorge nel momento in
    cui si verifica la condizione» -/
def commissionArises (concluded : Date) (suspended : Bool) (conditionMet : Option Date) : Option Date :=
  if suspended then conditionMet else some concluded

/-- Last day to claim the commission, without suspension or interruption, counted from the day on which the right arises
    (reading adopted: the article does not name the first day). [RD:1942:262 art. 2950] «Si prescrive in un
    anno il diritto del mediatore al pagamento della provvigione.» -/
def lastDayToClaim (concluded : Date) (suspended : Bool) (conditionMet : Option Date) : Option Date :=
  (commissionArises concluded suspended conditionMet).map (Limitation.Right.brokerCommission.expiry ·)

/-- While a suspensive condition is pending, no time runs against the mediator. -/
theorem pending_condition_no_time (c : Date) : lastDayToClaim c true none = none := rfl

example : lastDayToClaim ⟨2026, 3, 10⟩ false none = some ⟨2027, 3, 10⟩ := by decide

/-! ## Independence and incompatibilities -/

/-- What a mediator may do for one of the parties. -/
inductive ActsFor where
  /-- He is tied to the party by collaboration, dependence or representation when he brings the parties together. -/
  | whenMediating
  /-- He represents the party in performing the contract concluded with his help. -/
  | inPerformance
  deriving DecidableEq, Repr

/-- Whether he is still a mediator. [RD:1942:262 art. 1754] «E' mediatore colui che mette in relazione due o piu' parti
    per la conclusione di un affare, senza essere legato ad alcuna di esse da rapporti di collaborazione, di dipendenza
    o di rappresentanza.» [RD:1942:262 art. 1761] «Il mediatore puo' essere incaricato da una delle parti di
    rappresentarla negli atti relativi all'esecuzione del contratto concluso con il suo intervento.» -/
def staysMediator : ActsFor → Bool
  | .whenMediating => Agency.isMediator true true
  | .inPerformance => true

/-- Another activity or position of the mediator. -/
inductive OtherActivity where
  /-- Enterprise that produces, sells, represents or promotes goods; `sameSector`: of the sector in which he mediates.
      -/
  | enterprise (sameSector : Bool)
  | employeeOfSuchEnterprise (sameSector : Bool)
  | publicEmployee
  /-- Employee or collaborator of an enterprise of financial services (art. 4 of D.Lgs. 59/2010). -/
  | financialServices
  /-- Employee or collaborator of an enterprise of credit mediation. -/
  | creditMediationStaff
  | intellectualProfession (sameSector : Bool)
  | other
  deriving DecidableEq, Repr

/-- Whether the activity can not go together with mediation. [L:1989:39 art. 5] «L'esercizio dell'attivita' di
    mediazione e' incompatibile con l'esercizio di attivita' imprenditoriale di produzione, vendita, rappresentanza o
    promozione dei beni afferenti al medesimo settore merceologico per il quale si esercita l'attivita' di mediazione
    ovvero con la qualita' di dipendente di tale imprenditore, nonche' con l'attivita' svolta in qualita' di dipendente
    di ente pubblico o di dipendente o collaboratore di imprese esercenti i servizi finanziari di cui all'articolo 4 del
    decreto legislativo 26 marzo 2010, n. 59, o con l'esercizio di professioni intellettuali afferenti al medesimo
    settore merceologico per cui si esercita l'attivita' di mediazione e comunque in situazioni di conflitto di
    interessi.», «In deroga a quanto disposto dal comma 3, l'esercizio dell'attivita' di agente immobiliare e'
    compatibile con quella di dipendente o collaboratore di imprese esercenti l'attivita' di mediazione creditizia». The
    derogation is in force since 27 August 2022. `none`: a conflict not assessed (also where another sector is named,
    since the last words reach every case), and staff of credit mediation beside a mediation other than that of
    immovables: whether those enterprises are among the financial services is not in this article; and every mediator
    outside this law. What follows for a contract or a commission the law does not say. -/
def incompatible (k : Kind) (a : OtherActivity) (conflict : Finding) : Option Bool :=
  if k.underSpecialLaw ≠ some true then none
  else match a with
  | .publicEmployee | .financialServices => some true
  | .enterprise true | .employeeOfSuchEnterprise true | .intellectualProfession true => some true
  | .creditMediationStaff => if k = .estateAgent then some false
    else if conflict = .established then some true else none
  | .enterprise false | .employeeOfSuchEnterprise false | .intellectualProfession false | .other =>
    conflict.decide true false

/-- Another sector is no safe harbour: a conflict of interests is enough. -/
theorem conflict_reaches_other_sectors (k : Kind) (hk : k.underSpecialLaw = some true) :
    incompatible k (.enterprise false) .established = some true ∧
    incompatible k (.enterprise false) .denied = some false := by
  cases k <;> first | decide | (exact absurd hk (by decide))

/-! ## Duties of the mediator -/

/-- Whether the mediator must tell the parties of a circumstance. [RD:1942:262 art. 1759] «Il mediatore deve comunicare
    alle parti le circostanze a lui note, relative alla valutazione e alla sicurezza dell'affare, che possono influire
    sulla conclusione di esso.» What he ought to have known, but did not, is not in the words. -/
def mustDisclose (knownToHim onValueOrSafety mayInfluence : Bool) : Bool :=
  knownToHim && onValueOrSafety && mayInfluence

/-- Whether he answers for the genuineness of a signature. [RD:1942:262 art. 1759] «Il mediatore risponde
    dell'autenticita' della sottoscrizione delle scritture e dell'ultima girata dei titoli trasmessi per il suo
    tramite.» Of earlier endorsements nothing is said. -/
def answersForSignature (passedThroughHim : Bool) : Bool := passedThroughHim

/-- The place of the mediator who withheld a name. [RD:1942:262 art. 1762] «Il mediatore che non manifesta a un
    contraente il nome dell'altro risponde dell'esecuzione del contratto e, quando lo ha eseguito, subentra nei diritti
    verso il contraente non nominato. Se dopo la conclusione del contratto il contraente non nominato si manifesta
    all'altra parte o e' nominato dal mediatore, ciascuno dei contraenti puo' agire direttamente contro l'altro, ferma
    restando la responsabilita' del mediatore.» -/
structure WithheldName where
  performedByMediator : Bool
  /-- The other party came forward or was named after the conclusion. -/
  cameOut : Bool
  deriving DecidableEq, Repr

def WithheldName.takesRights (w : WithheldName) : Bool := w.performedByMediator
def WithheldName.partiesMaySueEachOther (w : WithheldName) : Bool := w.cameOut
def WithheldName.mediatorLiable (_ : WithheldName) : Bool := Agency.mediatorAnswers true

/-- To name the party later opens the direct action, and does not free the mediator. -/
theorem naming_later_does_not_free (p : Bool) :
    (WithheldName.mk p true).partiesMaySueEachOther = true ∧
    (WithheldName.mk p true).mediatorLiable = true := ⟨rfl, rfl⟩

/-- What a professional mediator in goods or securities must do. [RD:1942:262 art. 1760] «1) conservare i campioni delle
    merci vendute sopra campione, finche' sussista la possibilita' di controversia, sull'identita' della merce; 2)
    rilasciare al compratore una lista firmata dei titoli negoziati, con l'indicazione della serie e del numero; 3)
    annotare su apposito libro gli estremi essenziali del contratto che si stipula col suo intervento e rilasciare alle
    parti copia da lui sottoscritta di ogni annotazione» -/
inductive ProfessionalDuty where
  | keepSamples | signedListOfSecurities | bookAndCopies
  deriving DecidableEq, Repr

/-- Whether he is liable to the fine of the Code. [RD:1942:262 art. 1764] «Il mediatore che non adempie gli obblighi
    imposti dall'art. 1760 e' punito con l'ammenda da lire cinquanta a lire cinquemila. Nei casi piu' gravi puo' essere
    aggiunta la sospensione dalla professione fino a sei mesi. Alle stesse pene e' soggetto il mediatore che presta la
    sua attivita' nell'interesse di persona notoriamente insolvente o della quale conosce lo stato d'incapacita'.»
    Whether other acts have changed the amounts was not examined. -/
def finable (broken : List ProfessionalDuty) (forNotoriouslyInsolvent forPersonKnownIncapable : Bool) : Bool :=
  !broken.isEmpty || forNotoriouslyInsolvent || forPersonKnownIncapable

/-! ## Insurance and printed forms -/

/-- Range of the sanction for working without insurance; `none`: none in this law. [L:1989:39 art. 3] «Per l'esercizio
    della professione di mediatore deve essere prestata idonea garanzia assicurativa a copertura dei rischi
    professionali ed a tutela dei clienti. Gli agenti immobiliari che esercitano l'attivita' di mediazione in violazione
    dell'obbligo di cui al precedente periodo sono puniti con la sanzione amministrativa del pagamento di una somma
    compresa fra euro 3.000 ed euro 5.000.» The duty is of all, the sanction of estate agents. That the commission is
    lost is not said. -/
def noInsuranceSanction (k : Kind) (insured : Bool) : Option (NatCents × NatCents) :=
  if k = .estateAgent ∧ insured = false then some (euros 3000, euros 5000) else none

/-- What is wrong with a printed form of the mediator. -/
inductive FormFault where
  | notDeposited
  /-- Not clear, not easy to understand, or not inspired by good faith. -/
  | notClear
  | noRegistrationDetails
  deriving DecidableEq, Repr

/-- A form that a mediator uses for his contracts. -/
structure PrintedForm where
  deposited : Bool
  clear : Bool
  statesRegistration : Bool
  deriving DecidableEq, Repr

/-- The faults of a form. [L:1989:39 art. 5] «Il mediatore che per l'esercizio della propria attivita' si avvalga di
    moduli o formulari, nei quali siano indicate le condizioni del contratto, deve preventivamente depositarne copia
    presso la commissione di cui all'articolo 7.» For the commission now the chamber of commerce, as at `feeBy`.
    [DM:1990:452 art. 17] «devono essere chiari, facilmente comprensibili e ispirati ai principi della buona fede
    contrattuale. Non possono essere utilizzati se non recano gli estremi della iscrizione nel ruolo dell'agente», or
    for a company those of its legal representative or person in charge.
    [DM:1990:452 art. 21] «Fatte salve le sanzioni disciplinari», a form not deposited «e' punito con la sanzione di
    lire tremilioni», one that differs from the deposited one «e' punito con la sanzione di lire unmilione». None of
    these articles says that a contract made on such a form is void. -/
def PrintedForm.faults (f : PrintedForm) : List FormFault :=
  (if f.deposited then [] else [.notDeposited]) ++ (if f.clear then [] else [.notClear]) ++
    (if f.statesRegistration then [] else [.noRegistrationDetails])

theorem sound_form_iff (f : PrintedForm) : f.faults = [] ↔ f = ⟨true, true, true⟩ := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

end ItalianLaw.Civil.Brokerage
