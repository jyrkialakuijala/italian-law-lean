import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Dematerialised securities and the accounts of the intermediaries

Securities that exist only as book entries, how they are transferred and pledged, how the intermediary keeps the accounts
of its clients, what it must report to the issuer and by when, its fees and liability, the shareholders' register,
identification of the shareholders and the fine for a breach (*testo unico della finanza*, D.Lgs. 58/1998).

    COVERS DLGS:1998:58 83-bis, 83-quater, 83-quinquies, 83-sexies, 83-septies, 83-octies, 83-novies, 83-novies.1
    COVERS DLGS:1998:58 83-decies, 83-undecies, 83-duodecies, 83-terdecies, 190.1
    LEFT OUT DLGS:1998:58 190-bis: the fine on managers and staff is only pointed to; its conditions are missing
    LEFT OUT DLGS:1998:58 82: cited only for what a regulation of the Consob may settle
    LEFT OUT DLGS:1998:58 83-quaterdecies: applies the section to Italian securities at a depository of another State
    LEFT OUT DLGS:1998:58 194.1: from 2027 only breaches of some weight are fined; cited, its criteria are missing
    LEFT OUT DLGS:1998:58 194-bis.1: order to end the breach or public statement, beside or in place of the fine
    LEFT OUT DLGS:1998:58 196-quinquies: used only for a breach of art. 83-duodecies
    LEFT OUT DLGS:2026:128 10: cited only for the days from which the rules on sanctions apply
    LEFT OUT DL:2012:179 26: cited only for quotas in book-entry form, to which the section applies
    LEFT OUT DLGS:2019:49 2: cited only for the repeal of a paragraph; the rest is in the articles it amended
    LEFT OUT RD:1942:262 2352: cited only for its last paragraph; the vote is in Business/ShareholderAgreements.lean

An *intermediary* here is whoever keeps the accounts: [DLGS:1998:58 art. 79-decies] «i soggetti abilitati alla tenuta dei
conti sui quali sono registrati gli strumenti finanziari e i relativi trasferimenti». None of these articles
distinguishes retail from professional clients.

A definition that returns a `Bool` for a step says `true` when the step complies. Days on which the market is open are not
in the text: the calendar is the input `isOpen`. Art. 83-ter is repealed.

Artt. 83-novies(1)(g-bis), 83-novies.1 and 83-duodecies are printed as rewritten in 2019. That wording holds only
[DLGS:1998:58 art. 83-novies.1] «a decorrere dalla data di applicazione del regolamento di esecuzione (UE) 2018/1212 del 3
settembre 2018», a day that has to be looked up in that regulation.
-/

namespace ItalianLaw.Business.SecuritiesAccounts

open ItalianLaw.Core

/-! ## Days on which the market is open -/

/-- The `n`-th open market day before `d` (`n` from 1), looking back at most `fuel` days; `none` if not found. -/
def openDayBefore (isOpen : Date → Bool) : Nat → Nat → Date → Option Date
  | 0, _, _ => none
  | fuel + 1, n, d =>
    let p := d.addDays (-1)
    if isOpen p then (if n ≤ 1 then some p else openDayBefore isOpen fuel (n - 1) p)
    else openDayBefore isOpen fuel n p

/-- Number of open market days strictly between two dates. -/
def openDaysBetween (isOpen : Date → Bool) (a b : Date) : Nat :=
  ((List.range (Date.daysBetween a b - 1).toNat).filter (fun (i : Nat) => isOpen (a.addDays (Int.ofNat i + 1)))).length

/-! ## Which securities exist only as book entries -/

/-- Whether the securities are governed by the section on dematerialised securities. The first ground also says that
    they may exist only as book entries:
    [DLGS:1998:58 art. 83-bis] «I valori mobiliari regolati dalla legge italiana ammessi alla negoziazione o negoziati
    in una sede di negoziazione italiana o di altro Paese dell'Unione europea con il consenso dell'emittente possono
    esistere solo in forma scritturale.»
    [DLGS:1998:58 art. 83-bis] «puo' prevedere che siano assoggettati alla disciplina della presente sezione anche
    strumenti finanziari non aventi le caratteristiche indicate al comma 1» (`byRegulation`). `optedIn`: the issuer
    has chosen the regime (`Depository.allowsOptIn`), or they are quotas of a small or medium company issued as book
    entries: [DL:2012:179 art. 26] «Alle quote emesse in forma scritturale ai sensi del comma 2-bis si applica la
    disciplina di cui alla sezione I del capo IV del titolo II-bis della parte III».
    `euRuleApplies`: whether art. 3(1) of Regulation (EU) 909/2014 applies already. From that day the
    first paragraph is gone:
    [DLGS:1998:58 art. 83-bis] «Il comma 1 dell'articolo 83-bis si applica fino alla data di applicazione
    dell'articolo 3, paragrafo 1, del regolamento (UE) n. 909/2014.» The duty then follows from the regulation of the
    Union, which is not modelled, and the act does not print the date: `none`, unless one of the other two grounds is
    given. -/
def governedBySection (euRuleApplies italianLaw tradedWithConsent byRegulation optedIn : Bool) : Option Bool :=
  if byRegulation || optedIn then some true
  else if euRuleApplies then none
  else some (italianLaw && tradedWithConsent)

inductive Depository where
  | italian
  /-- Of another State, authorised to provide services in Italy under art. 23 of Regulation (EU) 909/2014. -/
  | authorizedCrossBorder
  | other
  deriving DecidableEq, Repr

/-- Whether issue or deposit with this depository fulfils the duty.
    [DLGS:1998:58 art. 83-bis] «puo' essere assolto tramite emissione diretta o immissione, in regime di
    dematerializzazione, presso un depositario centrale stabilito nel territorio della Repubblica, o presso un
    depositario centrale autorizzato alla prestazione transfrontaliera dei servizi nel territorio della Repubblica».
    The wording that replaces it from the date of `euRuleApplies` names the same two. -/
def Depository.fulfilsDuty : Depository → Bool
  | .italian | .authorizedCrossBorder => true
  | .other => false

/-- Whether an issuer may opt in for securities that do not have to be book entries.
    [DLGS:1998:58 art. 83-bis] «L'emittente strumenti finanziari diversi da quelli di cui al comma 1 puo'
    volontariamente assoggettarli al regime di dematerializzazione presso un depositario centrale stabilito nel
    territorio della Repubblica, secondo la disciplina della presente sezione.» For the authorised depository of
    another State the paragraph gives no such right, unlike the paragraph on the duty. -/
def Depository.allowsOptIn : Depository → Bool
  | .italian => true
  | _ => false

/-! ## Transfers, accounts and encumbrances -/

/-- Whether a transfer of securities, or the exercise of the rights to money they give, is made in the only permitted
    way.
    [DLGS:1998:58 art. 83-quater] «Il trasferimento degli strumenti finanziari soggetti alla disciplina della presente
    sezione nonche' l'esercizio dei relativi diritti patrimoniali possono effettuarsi soltanto tramite gli
    intermediari.» -/
def transferComplies (subjectToSection throughIntermediary : Bool) : Bool :=
  !subjectToSection || throughIntermediary

/-- How an intermediary that provides the service keeps the accounts. -/
structure ClientBooks where
  /-- Each account holder has an account distinct and separate from those of the other holders. -/
  apartFromOtherClients : Bool
  apartFromOwn : Bool  -- the accounts of the holders are distinct and separate from those of the intermediary itself
  everythingBooked : Bool  -- the securities, transfers, acts of exercise and encumbrances of each holder are booked
  bookedAfterSettlement : Bool  -- transfers are booked once the operation has been settled, not earlier
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 83-quater] «L'intermediario, qualora incaricato dello svolgimento del servizio, registra per
    ogni titolare di conto gli strumenti finanziari di sua pertinenza nonche' il trasferimento, gli atti di esercizio
    ed i vincoli di cui all'articolo 83-octies, disposti dal titolare o a carico del medesimo, in conti distinti e
    separati sia tra loro sia rispetto agli eventuali conti di pertinenza dell'intermediario stesso.»
    [DLGS:1998:58 art. 83-quater] «La registrazione dei trasferimenti e' effettuata dagli intermediari all'esito del
    regolamento delle relative operazioni.» One common account for several clients is a breach; the text makes no
    exception for their consent. The accounts are held in turn at the central depository:
    [DLGS:1998:58 art. 83-quater] «A nome e su richiesta degli intermediari, i depositari centrali accendono per ogni
    intermediario conti». -/
def ClientBooks.comply (b : ClientBooks) : Bool :=
  b.apartFromOtherClients && b.apartFromOwn && b.everythingBooked && b.bookedAfterSettlement

/-- One account for the securities of several clients is a breach, however well the rest is kept. -/
theorem common_account_breaches (own booked settled : Bool) :
    (ClientBooks.mk false own booked settled).comply = false := rfl

/-- Whether a central depository has done what an intermediary asked of it: accounts of its own for each one.
    [DLGS:1998:58 art. 83-quater] «A nome e su richiesta degli intermediari, i depositari centrali accendono per ogni
    intermediario conti destinati a registrare i movimenti degli strumenti finanziari disposti tramite lo stesso.» -/
def depositoryComplies (askedByIntermediary openedForItAlone : Bool) : Bool := !askedByIntermediary || openedForItAlone

/-- Whether a report or record that provisions in force want by number of the certificates is made as it must be.
    [DLGS:1998:58 art. 83-quater] «Le rilevazioni e le comunicazioni prescritte dalle norme vigenti che prevedono la
    individuazione numerica dei certificati sono effettuate mediante l'indicazione della specie e della quantita'
    degli strumenti finanziari cui esse si riferiscono.» -/
def numberedReportComplies (givesKind givesQuantity : Bool) : Bool := givesKind && givesQuantity

/-- An intermediary that takes part in the operation without keeping the account of the holder.
    [DLGS:1998:58 art. 83-quater] «In ogni altro caso l'intermediario fornisce comunicazione dell'avvenuta operazione
    all'intermediario presso cui il titolare ha aperto il conto, per i successivi adempimenti.» -/
def otherIntermediaryComplies (keepsTheAccount informedAccountKeeper : Bool) : Bool :=
  keepsTheAccount || informedAccountKeeper

/-- Whether an encumbrance (such as a pledge) of any kind has come into being. `ground`: what else it needs, such as
    an agreement; these articles do not say what.
    [DLGS:1998:58 art. 83-octies] «I vincoli di ogni genere sugli strumenti finanziari disciplinati dalla presente
    sezione, ivi compresi quelli previsti dalla normativa speciale sui titoli di debito pubblico, si costituiscono
    unicamente con le registrazioni in apposito conto tenuto dall'intermediario.» -/
def encumbranceExists (ground bookedInProperAccount : Bool) : Bool := ground && bookedInProperAccount

/-- Whether the intermediary answers for an account opened to encumber all the securities in it.
    [DLGS:1998:58 art. 83-octies] «Possono essere accesi specifici conti destinati a consentire la costituzione di
    vincoli sull'insieme degli strumenti finanziari in essi registrati; in tal caso l'intermediario e' responsabile
    dell'osservanza delle istruzioni ricevute all'atto di costituzione del vincolo in ordine alla conservazione
    dell'integrita' del valore del vincolo ed all'esercizio dei diritti relativi agli strumenti finanziari.» `false`
    says only that this sentence does not make it answer. -/
def answersForPledgedAccount (accountEncumberedAsWhole instructionsFollowed : Bool) : Bool :=
  accountEncumberedAsWhole && !instructionsFollowed

/-! ## Rights of the account holder -/

/-- Whether one is entitled to exercise the rights that the securities give. `asItsAgent`: in the name of the account
    holder and by its mandate (`Occasion.exerciseForHolder`, or a proxy for the meeting).
    [DLGS:1998:58 art. 83-quinquies] «Effettuata la registrazione, il titolare del conto indicato nell'articolo
    83-quater, comma 3, ha la legittimazione piena ed esclusiva all'esercizio dei diritti relativi agli strumenti
    finanziari in esso registrati, secondo la disciplina propria di ciascuno di essi e le norme del presente titolo.»
    The record date of a meeting and the rights shared with a pledgee are such norms (`votingUnits`, `Certificate`).
    -/
def entitledToRights (holderOfTheAccount registered asItsAgent : Bool) : Bool :=
  registered && (holderOfTheAccount || asItsAgent)

/-- Whether an earlier holder can still claim the securities from the one in whose favour they were registered;
    `goodFaith` is for the court to assess.
    [DLGS:1998:58 art. 83-quinquies] «Colui il quale ha ottenuto la registrazione in suo favore, in base a titolo
    idoneo e in buona fede, non e' soggetto a pretese o azioni da parte di precedenti titolari.» `none`: the paragraph
    gives no protection, and does not say whether the claim succeeds. -/
def earlierHolderCanClaim (registered suitableTitle : Bool) (goodFaith : Finding) : Option Bool :=
  if registered && suitableTitle && goodFaith.isEstablished then some false else none

/-- A certificate issued, or a communication made to the issuer, so that a right can be exercised. -/
structure Certificate where
  matchesBooks : Bool  -- in conformity with the books of the intermediary
  forTheRightHolder : Bool  -- in favour of the person who has the right
  namesTheRight : Bool  -- it names the right that can be exercised
  secondForSameRights : Bool  -- another one is out for the same securities and the same rights
  /-- The case of the last paragraph of art. 2352 of the Civil Code: rights that belong both to the member and to
      the pledgee or usufructuary, unless the title or a court says otherwise. Never the vote. -/
  sharedByPledgeOrUsufruct : Bool
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 83-quinquies] «Salvo quanto previsto all'articolo 83-sexies, la legittimazione all'esercizio
    dei diritti indicati nel comma 1 e' attestata dall'esibizione di certificazioni o da comunicazioni all'emittente,
    rilasciate o effettuate dagli intermediari, in conformita' alle proprie scritture contabili, in favore del
    soggetto a cui spetta il diritto e recanti l'indicazione del diritto sociale esercitabile»
    [DLGS:1998:58 art. 83-quinquies] «Fuori dai casi previsti dall'articolo 2352, ultimo comma, del codice civile non
    puo' esservi, per gli stessi strumenti finanziari, piu' di una certificazione o comunicazione ai fini della
    legittimazione all'esercizio degli stessi diritti.»
    [RD:1942:262 art. 2352] «Salvo che dal titolo o dal provvedimento del giudice risulti diversamente, i diritti
    amministrativi diversi da quelli previsti nel presente articolo spettano, nel
    caso di pegno o di usufrutto, sia al socio sia al creditore pignoratizio o all'usufruttuario» What a regulation of
    the Consob adds is not modelled. -/
def Certificate.complies (c : Certificate) : Bool :=
  c.matchesBooks && c.forTheRightHolder && c.namesTheRight && (!c.secondForSameRights || c.sharedByPledgeOrUsufruct)

/-- Two certificates for the same securities and rights are a breach, except for rights shared with a pledgee or
    usufructuary. -/
theorem second_certificate (shared : Bool) : (Certificate.mk true true true true shared).complies = shared := by
  cases shared <;> rfl

/-- Whether an act that disposes of the certificate itself (a sale, a pledge of it) is void.
    [DLGS:1998:58 art. 83-quinquies] «Le certificazioni e le comunicazioni non conferiscono altri diritti oltre alla
    legittimazione sopra indicata. Sono nulli gli atti di disposizione aventi a oggetto le certificazioni suddette.» -/
def disposalVoid (ofCertificateItself : Bool) : Option Bool :=
  if ofCertificateItself then some true else none

inductive Defence where
  | personalToHolder  -- personal to the one in whose favour the securities are registered
  | commonToAllHolders  -- common to all other holders of the same rights
  | other  -- any other, such as one personal to an earlier holder
  deriving DecidableEq, Repr

/-- Whether the issuer may raise the defence against the registered holder.
    [DLGS:1998:58 art. 83-septies] «l'emittente puo' opporre soltanto le eccezioni personali al soggetto stesso e
    quelle comuni a tutti gli altri titolari degli stessi diritti» -/
def Defence.opposable : Defence → Bool
  | .personalToHolder | .commonToAllHolders => true
  | .other => false

/-! ## Vote in the meeting -/

inductive Meeting where
  /-- Of holders of securities admitted, with the consent of the issuer, to a regulated market or a multilateral
      trading facility of Italy or another State of the Union. -/
  | traded
  | untraded
  | cooperative (traded : Bool)  -- of a cooperative; `traded` as above
  deriving DecidableEq, Repr

/-- The date from which the days are counted back.
    [DLGS:1998:58 art. 83-sexies] «si ha riguardo alla data della prima convocazione purche' le date delle eventuali
    convocazioni successive siano indicate nell'unico avviso di convocazione; in caso contrario si ha riguardo alla
    data di ciascuna convocazione» -/
def referenceDate (firstCall thisCall : Date) (allCallsInOneNotice : Bool) : Date :=
  if allCallsInOneNotice then firstCall else thisCall

/-- The day at the end of whose accounting the holdings count (record date), for a reference date `d`.
    [DLGS:1998:58 art. 83-sexies] «relative al termine della giornata contabile del settimo giorno di mercato aperto
    precedente la data fissata per l'assemblea» None for cooperatives, to which paragraph 2 is not extended:
    [DLGS:1998:58 art. 83-sexies] «Alle assemblee dei portatori di strumenti finanziari emessi dalle societa'
    cooperative si applicano i commi 1, 3 e 4.» -/
def recordDate (isOpen : Date → Bool) (m : Meeting) (d : Date) : Option Date :=
  match m with
  | .traded => openDayBefore isOpen 60 7 d
  | .untraded | .cooperative _ => none

/-- Units with which one votes in a meeting with a record date (`Meeting.traded`), from those held at the
    record date and those held later: the seller votes, not the buyer.
    [DLGS:1998:58 art. 83-sexies] «Le registrazioni in accredito o in addebito compiute sui conti successivamente a
    tale termine non rilevano ai fini della legittimazione all'esercizio del diritto di voto nell'assemblea.» -/
def votingUnits (atRecordDate _later : Nat) : Nat := atRecordDate

/-- Whether the communication of the intermediary for a meeting is drawn up as required. `fromRecordDate`: it shows
    the holdings at the end of the record date, where there is one (`recordDate`). `secondForSameShares`: another one for
    the vote with the same securities is out already.
    [DLGS:1998:58 art. 83-sexies] «La legittimazione all'intervento in assemblea e all'esercizio del diritto di voto
    e' attestata da una comunicazione all'emittente, effettuata dall'intermediario, in conformita' alle proprie
    scritture contabili, in favore del soggetto a cui spetta il diritto di voto.»
    [DLGS:1998:58 art. 83-quinquies] «non puo' esservi, per gli stessi strumenti finanziari, piu' di una
    certificazione o comunicazione ai fini della legittimazione all'esercizio degli stessi diritti» The exception for
    pledge and usufruct is about rights other than the vote. -/
def meetingCommunicationComplies (m : Meeting) (matchesBooks forTheVoter fromRecordDate secondForSameShares : Bool) :
    Bool :=
  matchesBooks && forTheVoter && (m != .traded || fromRecordDate) && !secondForSameShares

/-- Whether a clause of the by-laws may ask that the securities be registered from a term before the meeting on.
    `nonHolidays`: that term, in days that are not holidays.
    [DLGS:1998:58 art. 83-sexies] «Per le assemblee diverse da quelle indicate al comma 2, lo statuto puo' richiedere
    che gli strumenti finanziari oggetto di comunicazione siano registrati nel conto del soggetto a cui spetta il
    diritto di voto a partire da un termine prestabilito, eventualmente prevedendo che essi non possano essere ceduti
    fino alla chiusura dell'assemblea.»
    [DLGS:1998:58 art. 83-sexies] «il termine indicato al comma 3 non puo' essere superiore a due giorni non festivi»
    The limit is set only for cooperatives whose securities are traded. For meetings with a record date the paragraph
    gives no such power. -/
def blockingClauseAllowed (m : Meeting) (nonHolidays : Nat) : Bool :=
  match m with
  | .traded => false
  | .untraded | .cooperative false => true
  | .cooperative true => decide (nonHolidays ≤ 2)

/-- Whether the intermediary must correct the communication it has sent, because the securities were sold.
    [DLGS:1998:58 art. 83-sexies] «Qualora lo statuto non impedisca la cessione degli strumenti finanziari,
    l'eventuale cessione degli stessi comporta l'obbligo per l'intermediario di rettificare la comunicazione
    precedentemente inviata.» The sentence stands in paragraph 3, on the meetings without a record date. -/
def mustCorrect (m : Meeting) (bylawsForbidSale soldAfterCommunication : Bool) : Bool :=
  m != .traded && !bylawsForbidSale && soldAfterCommunication

/-- Last day on which the communication has to reach the issuer, for a reference date `d`.
    [DLGS:1998:58 art. 83-sexies] «devono pervenire all'emittente entro la fine del terzo giorno di mercato aperto
    precedente la data indicata nel comma 2, ultimo periodo ovvero il diverso termine stabilito dalla Consob, d'intesa
    con la Banca d'Italia con regolamento, oppure entro il successivo termine stabilito nello statuto delle societa'
    indicate nel comma 3»
    [DLGS:1998:58 art. 83-sexies] «entro il successivo termine indicato nello statuto ai sensi del comma 3 e del comma
    5» `byRegulation`: a different term set by regulation, which has to be looked up there. `byBylaws`: a term in the
    by-laws; it counts only if later, and not for meetings with a record date. -/
def communicationDeadline (isOpen : Date → Bool) (m : Meeting) (d : Date) (byRegulation byBylaws : Option Date) :
    Option Date :=
  let general := match byRegulation with
    | some t => some t
    | none => openDayBefore isOpen 60 3 d
  match m, byBylaws, general with
  | .traded, _, g => g
  | _, some b, some g => some (Date.max g b)
  | _, _, g => g

/-- Whether the holder is admitted to the meeting and to the vote, as far as the time of the communication goes. A term of
    the by-laws from which the securities had to be registered (`blockingClauseAllowed`) is
    another condition.
    [DLGS:1998:58 art. 83-sexies] «Resta ferma la legittimazione all'intervento e al voto qualora le comunicazioni
    siano pervenute all'emittente oltre i termini indicati nel presente comma, purche' entro l'inizio dei lavori
    assembleari della singola convocazione.» -/
def admittedToVote (arrivedInTime arrivedBeforeOpening : Bool) : Bool := arrivedInTime || arrivedBeforeOpening

/-- FINDING: for the right to vote only the opening of the meeting counts: a communication that arrives before it
    admits the holder whether the last day was kept or not. The late intermediary may still have to answer for the
    delay (`answersTo`). -/
theorem lateness_costs_no_vote (inTime beforeOpening : Bool) (h : inTime = true → beforeOpening = true) :
    admittedToVote inTime beforeOpening = beforeOpening := by
  cases inTime <;> cases beforeOpening <;> simp_all [admittedToVote]

/-- Market open from Monday to Friday, apart from holidays: an assumption for the example, not a rule. -/
def weekdays (d : Date) : Bool := !d.isHolidayIT && d.dayOfWeek != .saturday

/-- For a meeting on Tuesday 20 October 2026 the holdings of Friday 9 October count, and the communication must arrive
    by Thursday 15 October. -/
theorem october_example :
    recordDate weekdays .traded ⟨2026, 10, 20⟩ = some ⟨2026, 10, 9⟩ ∧
    communicationDeadline weekdays .traded ⟨2026, 10, 20⟩ none none = some ⟨2026, 10, 15⟩ := by decide

/-! ## Tasks, fees and liability of the intermediary -/

/-- What makes the intermediary act. -/
inductive Occasion where
  /-- It exercises rights in the name of the account holder; `mandate`: the holder has given one. -/
  | exerciseForHolder (mandate : Bool)
  /-- Certificate or communication for a right other than the vote. -/
  | certificateAsked (askedByPersonConcerned necessary : Bool)
  /-- Communication for a meeting; `standing`: an earlier request covers all meetings of the issuer and has not been
      changed. -/
  | meeting (askedNow standing : Bool)
  deriving DecidableEq, Repr

/-- What the intermediary has to do: `some true` it must act, `some false` it may not, `none` the letters of paragraph
    1 neither oblige nor forbid.
    [DLGS:1998:58 art. 83-novies] «esercita, in nome e per conto del titolare del conto i diritti inerenti agli
    strumenti finanziari, qualora quest'ultimo gli abbia conferito il relativo mandato»
    [DLGS:1998:58 art. 83-novies] «a richiesta dell'interessato, effettua le comunicazioni e rilascia le
    certificazioni di cui all'articolo 83-quinqiues, comma 3, quando necessarie per l'esercizio dei diritti relativi
    agli strumenti finanziari»
    [DLGS:1998:58 art. 83-novies] «la richiesta puo' essere effettuata con riferimento a tutte le assemblee di uno o
    piu' emittenti, fino a diversa indicazione; in tal caso, l'intermediario provvede senza necessita' di ulteriori
    richieste all'invio delle comunicazioni» That the intermediary has no right of its own to act also follows from
    [DLGS:1998:58 art. 83-quinquies] «Effettuata la registrazione, il titolare del conto indicato nell'articolo
    83-quater, comma 3, ha la legittimazione piena ed esclusiva all'esercizio dei diritti relativi agli strumenti
    finanziari in esso registrati». -/
def Occasion.duty : Occasion → Option Bool
  | .exerciseForHolder mandate => some mandate
  | .certificateAsked asked necessary => if asked && necessary then some true else none
  | .meeting askedNow standing => if askedNow || standing then some true else none

/-- Whether what the intermediary does (`acts`) or leaves undone is in keeping with these letters. -/
def Occasion.complies (o : Occasion) (acts : Bool) : Bool := o.duty != some (!acts)

/-- To leave a certificate or a communication that was duly asked for undone is a breach, and so is the exercise of
    rights without a mandate; not to act where nobody asked is none. -/
theorem omission_and_excess :
    (Occasion.certificateAsked true true).complies false = false ∧ (Occasion.meeting true false).complies false = false ∧
    (Occasion.exerciseForHolder false).complies true = false ∧ (Occasion.exerciseForHolder true).complies true = true ∧
    (Occasion.meeting false false).complies false = true := by decide

/-- A bank that asks for a new request for every meeting, although a standing one exists, fails its duty. -/
theorem standing_request_suffices (askedNow : Bool) : (Occasion.meeting askedNow true).duty = some true := by
  simp [Occasion.duty]

/-- What the intermediary learns about a person who has rights on the securities. -/
inductive ReportCause where
  | askedForCertificate
  | paidDividend
  | acquiredByOption  -- became holder of registered (*nominativi*) securities by an option or another right
  | askedOrRequired  -- the person concerned asks for the report, or provisions in force require it
  /-- Has the right, but the certificate was asked by, or the communication made for, someone else. -/
  | rightHolderIsAnother
  deriving DecidableEq, Repr

/-- Whether a separate report of the identity to the issuer is due; `communicated`: the communication to the issuer
    has been made.
    [DLGS:1998:58 art. 83-novies] «segnala all'emittente i dati identificativi dei soggetti che hanno richiesto la
    certificazione prevista dall'articolo 83-quinquies, comma 3, nonche' di coloro ai quali sono stati pagati
    dividendi e di coloro che, esercitando il diritto di opzione o altro diritto, hanno acquisito la titolarita' di
    strumenti finanziari nominativi, specificandone le relative quantita'»
    [DLGS:1998:58 art. 83-novies] «salvo quanto previsto dalla lettera f), nei casi in cui si da' luogo alla
    comunicazione, essa soddisfa gli obblighi di segnalazione»
    [DLGS:1998:58 art. 83-novies] «segnala altresi' all'emittente, a richiesta dell'interessato ovvero quando previsto
    dalle disposizioni vigenti i dati identificativi degli aventi diritti sugli strumenti finanziari»
    [DLGS:1998:58 art. 83-novies] «nei casi in cui siano diversi dai soggetti richiedenti le certificazioni o a cui
    favore siano state effettuate le comunicazioni, segnala all'emittente i dati identificativi degli aventi diritti»
    Reading adopted: the communication also stands in for the report of letter e), since it speaks of the duties to
    report without naming letters and saves only letter f); the other reading, that it stands in
    only for those of letter d) where the sentence is, would make the report due. The terms are left to a
    regulation: [DLGS:1998:58 art. 82] «i termini entro i quali gli intermediari e i depositari centrali adempiono». -/
def ReportCause.reportDue (c : ReportCause) (communicated : Bool) : Bool :=
  match c with
  | .rightHolderIsAnother => true
  | _ => !communicated

/-- Whether a separate report says what it must: who the persons are and, for the causes of letter d), the quantities.
    [DLGS:1998:58 art. 83-novies] «specificandone le relative quantita' ai fini degli adempimenti a carico
    dell'emittente» Letters e) and f) ask only for the identity. -/
def ReportCause.contentComplies (c : ReportCause) (identity quantities : Bool) : Bool :=
  identity && (quantities || c == .askedOrRequired || c == .rightHolderIsAnother)

/-- Whether a communication or report to the issuer is complete as to encumbrances.
    [DLGS:1998:58 art. 83-novies] «segnala all'emittente i vincoli sugli strumenti finanziari iscritti ai sensi
    dell'articolo 83-octies» -/
def reportsEncumbrances (encumbranceBooked encumbranceNamed : Bool) : Bool := !encumbranceBooked || encumbranceNamed

/-- Whether information for the exercise of shareholders' rights is passed on as required. In which cases it must be
    is left to a regulation (`caseInRegulation`).
    [DLGS:1998:58 art. 83-novies] «trasmette le informazioni necessarie per l'esercizio dei diritti degli azionisti
    nei casi individuati dal regolamento di cui all'articolo 82, comma 4-bis» -/
def informationComplies (caseInRegulation passedOn : Bool) : Bool := !caseInRegulation || passedOn

/-- Whether an issuer may still ask for the deposit of the title before a right is exercised.
    [DLGS:1998:58 art. 83-novies] «Il deposito delle certificazioni rilasciate dall'intermediario e la ricezione delle
    comunicazioni da parte dell'emittente sostituiscono, ad ogni effetto di legge, il deposito del titolo previsto da
    disposizioni vigenti.» -/
def titleDepositStillDue (requiredByLaw certificateDeposited communicationReceived : Bool) : Bool :=
  requiredByLaw && !(certificateDeposited || communicationReceived)

/-- Fees that an intermediary or a central depository charges to shareholders, to issuers with shares on a regulated
    market of a State of the Union or to other intermediaries. -/
structure Fees where
  /-- For services under chapter I-bis of Directive 2007/36/EC: made public, separately for each service. -/
  publishedPerService : Bool
  nonDiscriminatory : Finding
  proportionateToCosts : Finding  -- proportionate to the costs actually borne for the services
  crossBorderDiffers : Bool  -- national and cross-border exercise of rights are charged differently
  /-- The difference is duly justified and takes account of the difference in actual costs. -/
  differenceJustifiedByCosts : Finding
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 83-novies.1] «Gli intermediari e i depositari centrali comunicano al pubblico i corrispettivi
    per i servizi prestati ai sensi del capo I-bis della direttiva 2007/36/CE, distintamente per ciascun servizio.»
    [DLGS:1998:58 art. 83-novies.1] «devono essere non discriminatori e proporzionati ai costi effettivi sostenuti per
    la prestazione dei servizi. Qualsiasi differenza fra i corrispettivi applicati per l'esercizio dei diritti a
    livello nazionale e transfrontaliero e' consentita unicamente se debitamente giustificata e se tiene conto della
    variazione dei costi effettivi sostenuti per la prestazione dei connessi servizi.» `none`: no point fails, but one
    has not been assessed. -/
def Fees.comply (f : Fees) : Option Bool :=
  let points := [f.nonDiscriminatory, f.proportionateToCosts] ++
    (if f.crossBorderDiffers then [f.differenceJustifiedByCosts] else [])
  if !f.publishedPerService || points.contains .denied then some false
  else if points.contains .unassessed then none
  else some true

inductive Creditor where
  | accountHolder | issuer | other
  deriving DecidableEq, Repr

inductive Failure where
  | transferOrAccounts  -- transferring securities through it, or keeping the accounts
  | otherDuty  -- a duty of the act or of the regulation, other than reports and communications to the issuer
  | reportToIssuer  -- a communication or report to the issuer
  deriving DecidableEq, Repr

/-- Whether art. 83-decies makes the intermediary answer to this creditor.
    [DLGS:1998:58 art. 83-decies] «verso il titolare del conto, per i danni derivanti dall'esercizio dell'attivita' di
    trasferimento suo tramite degli strumenti finanziari, di tenuta dei conti, e per il puntuale adempimento degli
    obblighi posti dal presente decreto e dal regolamento»
    [DLGS:1998:58 art. 83-decies] «verso l'emittente, per l'adempimento degli obblighi di comunicazione e segnalazione
    imposti dal presente decreto e dal regolamento» The article does not say whether fault is needed nor whether a
    clause may limit the liability; `false` says only that this article gives no claim. -/
def answersTo (f : Failure) : Creditor → Bool
  | .accountHolder => true
  | .issuer => f == .reportToIssuer
  | .other => false

/-! ## Shareholders' register and dividends -/

/-- Last day on which an issuer of shares enters a communication or report received on `received` in the register of
    members. Those that count are the ones for certificates, meetings, reports and encumbrances (art. 83-novies(1),
    letters b to g), for identification and, in a solicitation of proxies by the issuer itself, those of art. 144(1).
    [DLGS:1998:58 art. 83-undecies] «Gli emittenti azioni aggiornano il libro dei soci in conformita' alle
    comunicazioni e alle segnalazioni effettuate dagli intermediari», «entro trenta giorni dal ricevimento delle
    medesime»
    [DLGS:1998:58 art. 83-undecies] «Alle societa' cooperative non si applica il comma 1.» -/
def registerDeadline (cooperative : Bool) (received : Date) : Option Date :=
  if cooperative then none else some (plainExpiry received (.days 30))

/-- Whether a member who asks is given the content of the register as required. Cooperatives are bound too: only
    paragraph 1 is lifted for them.
    [DLGS:1998:58 art. 83-undecies] «Fermo restando l'articolo 2421 del codice civile, anche qualora il libro soci non
    sia formato o tenuto con strumenti informatici, le risultanze del medesimo libro sono messe a disposizione dei
    soci, a loro richiesta, anche su supporto informatico in un formato comunemente utilizzato.»
    [DLGS:1998:58 art. 83-undecies] «Resta fermo quanto previsto dall'articolo 7 della legge 29 dicembre 1962, n.
    1745.» -/
def registerCopyComplies (askedByMember onDataCarrierInCommonFormat : Bool) : Bool :=
  !askedByMember || onDataCarrierInCommonFormat

/-- Units for which a dividend or another distribution is paid: those in the account at the end of the accounting day
    that the issuer has fixed.
    [DLGS:1998:58 art. 83-terdecies] «In deroga all'articolo 4 della legge 29 dicembre 1962, n. 1745, la
    legittimazione al pagamento degli utili e delle altre distribuzioni afferenti gli strumenti finanziari registrati
    nei conti indicati all'articolo 83-quater, comma 3, e' determinata con riferimento alle evidenze dei conti
    relative al termine della giornata contabile individuata dall'emittente che stabilisce altresi' le modalita' del
    relativo pagamento.» -/
def dividendUnits (atEndOfFixedDay _atPayment : Nat) : Nat := atEndOfFixedDay

/-! ## Identification of the shareholders -/

inductive IssuerKind where
  | italianListed  -- Italian, with shares on a regulated market of Italy or another State of the Union
  /-- Italian, with shares on a multilateral trading facility with its consent. -/
  | italianFacility (bylawsApplyArticle : Bool)
  | otherStateListed  -- with its seat in another State of the Union and shares on a regulated market of the Union
  | cooperative
  | otherIssuer
  deriving DecidableEq, Repr

/-- Whether art. 83-duodecies gives the issuer the right to ask who its shareholders are.
    [DLGS:1998:58 art. 83-duodecies] «gli emittenti italiani con azioni ammesse alle negoziazioni nei mercati
    regolamentati italiani o di altri Stati membri dell'Unione europea hanno il diritto di richiedere»
    [DLGS:1998:58 art. 83-duodecies] «con il consenso dell'emittente nei sistemi multilaterali di negoziazione
    italiani o di altri Paesi dell'Unione europea possono prevedere che si applichi il presente articolo. Il presente
    articolo non si applica alle societa' cooperative.» -/
def IssuerKind.mayAsk : IssuerKind → Bool
  | .italianListed => true
  | .italianFacility b => b
  | _ => false

/-- Whether the intermediary may hand the identity over to the issuer under art. 83-duodecies. For an issuer of
    another State it is entitled to answer, not said to be obliged.
    [DLGS:1998:58 art. 83-duodecies] «Gli intermediari e i depositari centrali sono legittimati ad adempiere alle
    richieste dei dati identificativi degli azionisti formulate da emittenti aventi la sede legale in un altro Stato
    membro dell'Unione europea, con azioni ammesse alle negoziazioni nei mercati regolamentati italiani o di altri
    Stati membri dell'Unione europea.» `false` says only that this article gives no ground. -/
def IssuerKind.mayBeAnswered (i : IssuerKind) : Bool := i.mayAsk || i == .otherStateListed

/-- Whether the one who is asked has to answer. `namedByRegulation`: it is one of those to whom a regulation lets the
    request be made; `above`: the shareholder is over the threshold (`identifiable`). Reading adopted: a right to ask
    these persons binds them to answer; the article does not say so in as many words since its paragraph 2 on the time
    of the answers is repealed (`answeredInTime`). `none`: an issuer of another State, for which the paragraph only
    entitles to answer. `some false`: this article does not oblige.
    [DLGS:1998:58 art. 83-duodecies] «hanno il diritto di richiedere ai soggetti indicati dal regolamento di cui
    all'articolo 82, comma 4-bis, l'identificazione degli azionisti» -/
def IssuerKind.mustBeAnswered (i : IssuerKind) (namedByRegulation above : Bool) : Option Bool :=
  if i == .otherStateListed then none else some (i.mayAsk && namedByRegulation && above)

/-- Whether an Italian issuer may ask for the identity of a shareholder with `held` of the `voting` units of capital
    with voting rights.
    [DLGS:1998:58 art. 83-duodecies] «l'identificazione degli azionisti che detengono azioni in misura superiore allo
    0,5% del capitale sociale con diritto di voto» -/
def identifiable (held voting : Nat) : Bool := decide (voting < 200 * held)

/-- Exactly one half per cent is not enough; and who may be identified stays so with a larger holding. -/
theorem identifiable_threshold (n held more : Nat) :
    identifiable n (200 * n) = false ∧
    (identifiable held (200 * n) = true → identifiable (held + more) (200 * n) = true) := by
  simp only [identifiable, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- Who bears the costs of a request of the issuer's own motion.
    [DLGS:1998:58 art. 83-duodecies] «La richiesta di identificazione puo' essere avanzata anche tramite un soggetto
    terzo designato dall'emittente. I costi del processo di identificazione sono a carico dell'emittente.» For a
    request of members the costs are shared: [DLGS:1998:58 art. 83-duodecies] «secondo i criteri stabiliti dalla
    Consob con regolamento» (`none`). -/
def costsOnIssuer (atRequestOfMembers : Bool) : Option Bool := if atRequestOfMembers then none else some true

/-- Whether the issuer must make the request because members ask for it. `leastStake`: the least holding that the
    Consob fixes under art. 147-ter(1), in the same units as `theirs`.
    [DLGS:1998:58 art. 83-duodecies] «L'emittente e' tenuto a effettuare la medesima richiesta su istanza di tanti
    soci che rappresentino almeno la meta' della quota minima di partecipazione stabilita dalla Consob ai sensi
    dell'articolo 147-ter, comma 1.» -/
def mustAskForMembers (i : IssuerKind) (theirs leastStake : Nat) : Bool :=
  i.mayAsk && decide (leastStake ≤ 2 * theirs)

/-- What the issuer publishes when a request is made. -/
structure IdentificationNotice where
  prompt : Finding
  atRequestOfMembers : Bool
  givesReasons : Bool  -- for a request of its own: the reasons
  givesMembersAndHolding : Bool  -- for a request of members: who they are and their holding together
  /-- The data received are at the members' disposal on a data carrier in a common format, free of charge. -/
  dataFreeForMembers : Bool
  deriving DecidableEq, Repr

/-- [DLGS:1998:58 art. 83-duodecies] «Gli emittenti pubblicano tempestivamente, secondo le modalita' previste dalla
    Consob con regolamento, un comunicato con cui danno notizia dell'avvenuta presentazione dell'istanza di
    identificazione, rendendo note le relative motivazioni nel caso di richiesta ai sensi del comma 1, o l'identita' e
    la partecipazione complessiva dei soci istanti nel caso di richiesta ai sensi del comma 3. I dati ricevuti sono
    messi a disposizione dei soci su supporto informatico in un formato comunemente utilizzato senza oneri a loro
    carico, fermo restando l'obbligo di aggiornamento del libro soci.» No number of days is given for
    «tempestivamente». -/
def IdentificationNotice.complies (n : IdentificationNotice) : Option Bool :=
  let content := (if n.atRequestOfMembers then n.givesMembersAndHolding else n.givesReasons) && n.dataFreeForMembers
  if content then n.prompt.decide true false else some false

/-- Whether an answer on day `answered` to a request of day `asked` is in time. `otherTerm`: a different last day
    fixed by regulation.
    [DLGS:1998:58 art. 83-duodecies] «pervengono all'emittente entro dieci giorni di mercato aperto dal giorno della
    richiesta, ovvero il diverso termine stabilito dalla Consob, d'intesa con la Banca d'Italia, con regolamento» The
    printed article still has this paragraph 2, but the decree that rewrote the article repeals it from the day on
    which Regulation (EU) 2018/1212 applies (`repealed`), a day the decree does not print: [DLGS:2019:49 art. 2] «il
    comma 2 e' abrogato». After that the article itself has no term: `none`, unless a regulation fixes one. -/
def answeredInTime (isOpen : Date → Bool) (repealed : Bool) (asked answered : Date) (otherTerm : Option Date) :
    Option Bool :=
  match otherTerm with
  | some last => some (decide (answered ≤ last))
  | none => if repealed then none else some (decide (openDaysBetween isOpen asked answered < 10))

/-- Asked on Thursday 1 October 2026, the answer is due on Thursday 15 October. -/
theorem ten_market_days_example :
    answeredInTime weekdays false ⟨2026, 10, 1⟩ ⟨2026, 10, 15⟩ none = some true ∧
    answeredInTime weekdays false ⟨2026, 10, 1⟩ ⟨2026, 10, 16⟩ none = some false := by decide

/-! ## Fine -/

inductive Offender where
  | centralDepository | intermediary | shareIssuer
  deriving DecidableEq, Repr

/-- The provision that is broken. -/
inductive Provision where
  | clientAccounts  -- Art. 83-quater(3): accounts of the clients, notice to the intermediary that keeps the account
  | tasks  -- Art. 83-novies(1): certificates, communications and reports
  | fees  -- Art. 83-novies.1: fees
  | identification  -- Art. 83-duodecies: identification of the shareholders
  | registerUpdate  -- Art. 83-undecies(1): updating the register of members
  | otherOfChapter  -- any other provision of artt. 83-bis–83-terdecies
  deriving DecidableEq, Repr

/-- Least and highest fine under art. 190.1.
    [DLGS:1998:58 art. 190.1] «Nei confronti dei depositari centrali di titoli, nel caso di inosservanza delle
    disposizioni previste dal Capo IV del titolo II-bis della parte III», «si applica la sanzione amministrativa
    pecuniaria da euro trentamila fino a euro dieci milioni»
    [DLGS:1998:58 art. 190.1] «per inosservanza delle disposizioni di cui all'articolo 83-quater, comma 3, 83-novies,
    comma 1, 83-novies.1, 83-duodecies, e di quelle emanate in base ad esse»
    [DLGS:1998:58 art. 190.1] «agli emittenti azioni in caso di inosservanza di quanto previsto dall'articolo
    83-undecies, comma 1» `none`: this article has no fine, which does not make the conduct lawful. For managers and
    staff see
    [DLGS:1998:58 art. 190-bis] «da euro cinquemila fino a euro cinque milioni».
    Not yet applied in 2026: [DLGS:1998:58 art. 194.1] «Le sanzioni amministrative previste dal presente decreto si
    applicano quando le violazioni rivestono carattere rilevante secondo quanto stabilito con regolamento». A least
    fine of thirty thousand euros does not settle this, since a breach has weight in any case only with one
    [DLGS:1998:58 art. 194.1] «superiore nel minimo a trentamila euro». It applies [DLGS:2026:128 art. 10] «a partire
    dal nono mese successivo dalla data di entrata in vigore del presente decreto», which was 7 August 2026. -/
def fineRange (o : Offender) (p : Provision) : Option (NatCents × NatCents) :=
  let range := (euros 30000, euros 10000000)
  match o, p with
  | .centralDepository, _ => some range
  | .intermediary, .clientAccounts | .intermediary, .tasks | .intermediary, .fees
  | .intermediary, .identification => some range
  | .shareIssuer, .registerUpdate => some range
  | _, _ => none

/-- What closes a case on art. 83-duodecies early: twice the least fine. `days`: from the notice of the charge to the
    payment; `usedBefore`: the same person has paid in this way in the twelve months before the breach.
    [DLGS:1998:58 art. 196-quinquies] «Possono essere estinte mediante pagamento, nel termine di trenta giorni dalla
    notificazione della lettera di contestazione, di una somma pari al doppio del minimo della sanzione edittale»
    [DLGS:1998:58 art. 196-quinquies] «dall'articolo 190.1, per la violazione dell'articolo 83-duodecies e delle
    relative disposizioni attuative»
    [DLGS:1998:58 art. 196-quinquies] «Il pagamento in misura ridotta non puo' essere effettuato nel caso in cui il
    soggetto interessato abbia gia' usufruito di tale misura nei dodici mesi precedenti alla violazione contestata.»
    In force from 7 August 2026, for proceedings begun after: [DLGS:2026:128 art. 10] «si applicano, anche se riferite
    a violazioni commesse prima della data di entrata in vigore del presente decreto, ai procedimenti sanzionatori
    avviati successivamente alla relativa data di applicazione» -/
def reducedPayment (o : Offender) (p : Provision) (days : Nat) (usedBefore : Bool) : Option NatCents :=
  if p == .identification && decide (days ≤ 30) && !usedBefore then (fineRange o p).map (2 * ·.1) else none

/-- Sixty thousand euros on the thirtieth day close the case; a day later, or for the accounts of clients, no such
    payment does. -/
theorem reduced_payment_limits :
    reducedPayment .intermediary .identification 30 false = some (euros 60000) ∧
    reducedPayment .intermediary .identification 31 false = none ∧
    reducedPayment .intermediary .clientAccounts 30 false = none := by decide

/-- FINDING: art. 190.1 fines an intermediary for a breach of the article on identification, but not an issuer that
    refuses the request its members are entitled to or does not publish it; the issuer is fined only for the register.
    No other article of the act has a fine for a breach of art. 83-duodecies. -/
theorem issuer_not_fined_for_identification :
    (fineRange .intermediary .identification).isSome = true ∧ fineRange .shareIssuer .identification = none ∧
    ∀ p, (fineRange .shareIssuer p).isSome = true ↔ p = .registerUpdate := by
  refine ⟨rfl, rfl, fun p => ?_⟩
  cases p <;> simp [fineRange]

end ItalianLaw.Business.SecuritiesAccounts
