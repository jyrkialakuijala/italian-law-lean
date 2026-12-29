import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Union rights, strikes in essential services, company-level agreements

Text: L. 20 May 1970, n. 300, artt. 14–28 and 30; L. 12 June 1990, n. 146; D.L. 13 August 2011, n. 138, art. 8.

COVERS L:1970:300 4, 14-30
COVERS L:1990:146 1-20
COVERS DL:2011:138 8
LEFT OUT L:1970:300 14: the freedom to form unions; no term or amount
LEFT OUT L:1970:300 18: dismissal, in Labour/Dismissal
LEFT OUT L:1970:300 21, 25, 26: ballots, notice boards, collecting dues at work; no term or amount
LEFT OUT L:1970:300 22: the paragraphs of art. 18 on dismissal that hold for the same time
LEFT OUT L:1970:300 28: how the court proceeds
LEFT OUT L:1970:300 29: how the numbers of art. 23 are counted when company unions merge
LEFT OUT L:1970:300 35: shipping firms, whose collective agreements apply the principles of the act
LEFT OUT L:1990:146 1: the full list of services and what is essential in each
LEFT OUT L:1990:146 2: which office receives the attempt at conciliation; what the media must tell
LEFT OUT L:1990:146 2-bis: codes of the self-employed and their approval; for lawyers see also the judgment noted there
LEFT OUT L:1990:146 3: least services for the islands
LEFT OUT L:1990:146 4: how the Commission proceeds; the exceptions of 1999 for old breaches
LEFT OUT L:1990:146 5, 6, 7, 7-bis, 11, 12, 15, 17, 18, 19, 20, 20-bis: reports, changes to other acts, actions of users, the Commission itself, transition, repeals
LEFT OUT L:1990:146 8: who gives the order and how it is made known
LEFT OUT L:1990:146 9: suspension of the persons in charge in the firm or office; the exceptions of 1999 for old breaches
LEFT OUT L:1990:146 10: when the court suspends the order
LEFT OUT L:1990:146 13: other tasks of the Commission
LEFT OUT L:1990:146 14: ballot among the workers on disputed services
LEFT OUT DL:2011:138 8: railways (para. 3-bis); deposit of the agreements (para. 1-bis), without a term or a consequence

Rules that a company agreement may set aside: `Labour.Contracts`, `Labour.PartTime`, `Labour.LabourSupply`,
`Labour.WorkingTime`. They state the law without such an agreement.
-/

namespace ItalianLaw.Labour.UnionRights

open ItalianLaw.Core

/-! ## Discrimination -/

/-- What a pact or act is aimed at. [L:1970:300 art. 15] «subordinare l'occupazione di un lavoratore alla condizione che aderisca
    o non aderisca ad una associazione sindacale ovvero cessi di farne parte», «licenziare un lavoratore, discriminarlo nella
    assegnazione di qualifiche o mansioni, nei trasferimenti, nei provvedimenti disciplinari, o recargli altrimenti pregiudizio
    a causa della sua affiliazione o attivita' sindacale ovvero della sua partecipazione ad uno sciopero», «a fini di
    discriminazione politica, religiosa, razziale, di lingua o di sesso, di handicap, di eta'», «di nazionalita'», «o basata
    sull'orientamento sessuale o sulle convinzioni personali» -/
inductive Aim where
  | unionMembershipAsCondition | harmForUnionActivity | harmForStrike
  | politics | religion | race | language | sex | disability | age | nationality | sexualOrientation | personalConvictions
  | other
  deriving DecidableEq, Repr

/-- Whether art. 15 makes a pact or act void; `aimed`: it is directed to that aim. `some false` is only the answer of this
    article. [L:1970:300 art. 15] «E' nullo qualsiasi patto od atto diretto a» -/
def voidByArt15 (aim : Aim) (aimed : Finding) : Option Bool :=
  if aim = .other then some false else aimed.decide true false

/-- A clause that asks for membership and one that forbids it are void alike: both are the same aim of letter a. A worker's
    consent is no exception. -/
theorem union_condition_void : voidByArt15 .unionMembershipAsCondition .established = some true := by decide

/-- Sum the employer pays to the pension fund for discriminatory extra pay: what was unlawfully paid in at most one year. The
    sum does not go to the workers who were left out. The article does not say which year if it lasted longer: `yearPaid` is an
    input. [L:1970:300 art. 16] «condanna il datore di lavoro al pagamento, a favore del fondo adeguamento pensioni, di una somma
    pari all'importo dei trattamenti economici di maggior favore illegittimamente corrisposti nel periodo massimo di un anno» -/
def discriminatoryPaySum (requested : Bool) (yearPaid : Nat) : Nat := if requested then yearPaid else 0

/-! ## Company unions -/

/-- Where title III applies. [L:1970:300 art. 35] «a ciascuna sede, stabilimento, filiale, ufficio o reparto autonomo che occupa
    piu' di quindici dipendenti», «alle imprese agricole che occupano piu' di cinque dipendenti», «nell'ambito dello stesso
    comune», «anche se ciascuna unita' produttiva, singolarmente considerata, non raggiunge tali limiti». For other employers
    than industrial, commercial and farming firms this article gives no number. -/
def titleIIIApplies (farming : Bool) (inUnit inMunicipality : Nat) : Bool :=
  let limit := if farming then 5 else 15
  decide (limit < inUnit) || decide (limit < inMunicipality)

theorem sixteen_employees :
    titleIIIApplies false 16 16 = true ∧ titleIIIApplies false 15 15 = false ∧ titleIIIApplies false 9 16 = true := by decide

/-- Union within which the workers want to form a company representation. -/
structure Union where
  /-- [L:1970:300 art. 19] «firmatarie di contratti collettivi di lavoro applicati nell'unita' produttiva» -/
  signedApplied : Bool
  /-- [L:1970:300 art. 19] «pur non firmatarie dei contratti collettivi applicati nell'unita' produttiva, abbiano comunque
      partecipato alla negoziazione relativa agli stessi contratti quali rappresentanti dei lavoratori dell'azienda» -/
  negotiatedApplied : Bool
  /-- [L:1970:300 art. 19] «associazioni sindacali comparativamente piu' rappresentative sul piano nazionale» -/
  mostRepresentative : Bool
  deriving DecidableEq, Repr

/-- Whether a representation may be formed, on the workers' initiative; the second and third cases were added by the judgments
    noted under the article, the third since November 2025. [L:1970:300 art. 19] «Rappresentanze sindacali aziendali possono
    essere costituite ad iniziativa dei lavoratori in ogni unita' produttiva» -/
def Union.mayBeRepresented (u : Union) : Bool := u.signedApplied || u.negotiatedApplied || u.mostRepresentative

/-- Refusing to sign does not cost the representation if the union took part in the negotiation. -/
theorem refusing_to_sign (r : Bool) : (Union.mk false true r).mayBeRepresented = true := by cases r <;> rfl

/-- Paid hours of assembly a year in working time. [L:1970:300 art. 20] «durante l'orario di lavoro, nei limiti di dieci ore
    annue, per le quali verra' corrisposta la normale retribuzione. Migliori condizioni possono essere stabilite dalla
    contrattazione collettiva.» -/
def assemblyHours (agreement : Option Nat) : Nat := max 10 (agreement.getD 10)

theorem assembly_never_below_ten (a : Option Nat) : 10 ≤ assemblyHours a := Nat.le_max_left _ _

/-- Leaders with a right to paid leave for each representation, at least, out of the employees of the category for which it is
    organized. Reading adopted for more than 3 000: ten as for 3 000, and one for each 500 or part of them above; the other
    reading counts the 500 on all employees. [L:1970:300 art. 23] «Salvo clausole piu' favorevoli dei contratti collettivi di
    lavoro», «a) un dirigente per ciascuna rappresentanza sindacale aziendale nelle unita' produttive che occupano fino a 200
    dipendenti», «b) un dirigente ogni 300 o frazione di 300 dipendenti per ciascuna rappresentanza sindacale aziendale nelle
    unita' produttive che occupano fino a 3.000 dipendenti», «c) un dirigente ogni 500 o frazione di 500 dipendenti», «in
    aggiunta al numero minimo di cui alla precedente lettera b)» -/
def leadersOnLeave (employees : Nat) : Nat :=
  if employees ≤ 200 then 1
  else if employees ≤ 3000 then (employees + 299) / 300
  else 10 + (employees - 3000 + 499) / 500

theorem leaders_grow (m n : Nat) (h : m ≤ n) : leadersOnLeave m ≤ leadersOnLeave n := by
  unfold leadersOnLeave
  split <;> split <;> (try split) <;> (try split) <;> omega

/-- Paid hours a year for a representation, at least. Reading adopted: the eight hours a month are for each leader.
    [L:1970:300 art. 23] «non potranno essere inferiori a otto ore mensili nelle aziende di cui alle lettere b) e c) del comma
    precedente; nelle aziende di cui alla lettera a) i permessi retribuiti non potranno essere inferiori ad un'ora all'anno per
    ciascun dipendente» -/
def paidLeaveHours (employees : Nat) : Nat :=
  if employees ≤ 200 then employees else 96 * leadersOnLeave employees

/-- FINDING: the least number of paid hours falls when a unit grows past 200 employees: 200 hours a year with 200 employees, 96
    with 201. If the eight hours were for all leaders together it would fall no less. -/
theorem hours_fall_above_200 : paidLeaveHours 200 = 200 ∧ paidLeaveHours 201 = 96 := by decide

/-- It takes more than 600 employees to have again as many hours as with 200. -/
theorem hours_recover (n : Nat) (h : 200 < n) (h2 : 200 ≤ paidLeaveHours n) : 600 < n := by
  unfold paidLeaveHours leadersOnLeave at h2
  split at h2
  · omega
  · split at h2 <;> omega

/-- Unpaid leave of the same leaders for negotiations and congresses, days a year. [L:1970:300 art. 24] «in misura non inferiore
    a otto giorni all'anno» -/
def unpaidLeaveStands (days : Nat) : Bool := decide (8 ≤ days)

/-- Whether the written notice of leave was given as is the rule. A shorter notice is not excluded: the text says only how it is
    as a rule. [L:1970:300 art. 23] «comunicazione scritta al datore di lavoro di regola 24 ore prima»
    [L:1970:300 art. 24] «comunicazione scritta al datore di lavoro di regola tre giorni prima» -/
def usualNotice (paid : Bool) (hoursBefore : Nat) : Bool := decide ((if paid then 24 else 72) ≤ hoursBefore)

/-- What room the representations have, where title III applies. [L:1970:300 art. 27] «nelle unita' produttive con almeno 200 dipendenti pone
    permanentemente a disposizione», «con un numero inferiore di dipendenti le rappresentanze sindacali aziendali hanno diritto
    di usufruire, ove ne facciano richiesta, di un locale idoneo per le loro riunioni» -/
inductive Room where
  | permanent | onRequest
  deriving DecidableEq, Repr

def room (employees : Nat) : Room := if 200 ≤ employees then .permanent else .onRequest

/-- With exactly 200 employees a unit is large for the room and small for the leave of art. 23. -/
theorem two_hundred : room 200 = .permanent ∧ leadersOnLeave 200 = 1 ∧ room 199 = .onRequest := by decide

/-- Last day on which a leader is protected against transfer; `inOffice` has no end yet.
    [L:1970:300 art. 22] «sino alla fine del terzo mese successivo a quello in cui e' stata eletta la commissione interna per i
    candidati nelle elezioni della commissione stessa e sino alla fine dell'anno successivo a quello in cui e' cessato l'incarico
    per tutti gli altri» -/
inductive Protected where
  | candidate (elected : Date)
  | inOffice
  | leftOffice (ended : Date)

def Protected.until : Protected → Option Date
  | .candidate e => some ((Date.addMonths ⟨e.year, e.month, 1⟩ 4).addDays (-1))
  | .inOffice => none
  | .leftOffice e => some ⟨e.year + 1, 12, 31⟩

theorem protection_ends :
    (Protected.candidate ⟨2026, 3, 10⟩).until = some ⟨2026, 6, 30⟩ ∧
    (Protected.leftOffice ⟨2026, 1, 15⟩).until = some ⟨2027, 12, 31⟩ := by decide

/-- Whether a transfer to another unit may be ordered. [L:1970:300 art. 22] «puo' essere disposto solo previo nulla osta delle
    associazioni sindacali di appartenenza» -/
def Protected.transferAllowed (p : Protected) (day : Date) (unionConsentsBefore : Bool) : Bool :=
  unionConsentsBefore || match p.until with
    | none => false
    | some last => decide (last < day)

/-- Last day to oppose the decree against anti-union conduct. The decree itself is enforceable at once.
    [L:1970:300 art. 28] «entro 15 giorni dalla comunicazione del decreto alle parti, opposizione davanti al pretore in
    funzione di giudice del lavoro» -/
def oppositionBy (communicated : Date) : Date := plainExpiry communicated (.days 15)

/-- Paid leave for members of provincial and national bodies exists as far as collective agreements regulate it; the act gives no
    number. [L:1970:300 art. 30] «hanno diritto a permessi retribuiti, secondo le norme dei contratti di lavoro» -/
def higherOfficersLeave (agreementHours : Option Nat) : Option Nat := agreementHours

/-! ## Strikes in essential public services -/

/-- Call of a strike in a service of art. 1. -/
structure StrikeCall where
  /-- Days from the communication to the start. -/
  noticeDays : Nat
  /-- Longer notice in the collective agreement or code. -/
  agreedNotice : Option Nat
  written : Bool
  /-- Sent both to the firm or office that gives the service and to the office for the order of art. 8. -/
  sentToBoth : Bool
  statesDuration : Bool
  statesWays : Bool
  statesReasons : Bool
  /-- Cooling-off and conciliation were tried before the call. -/
  conciliationTried : Bool
  indispensableServicesKept : Bool
  /-- [L:1990:146 art. 2] «in difesa dell'ordine costituzionale, o di protesta per gravi eventi lesivi dell'incolumita' e della
      sicurezza dei lavoratori» -/
  constitutionalOrSafetyProtest : Bool
  deriving DecidableEq, Repr

/-- Least notice in days. [L:1990:146 art. 2] «il preavviso di cui al comma 1 non puo' essere inferiore a dieci giorni», «possono
    essere determinati termini superiori» -/
def StrikeCall.leastNotice (c : StrikeCall) : Nat := max 10 (c.agreedNotice.getD 10)

/-- Whether the call follows art. 2. The two causes of para. 7 free from notice and from stating the duration, not from the rest.
    [L:1990:146 art. 2] «hanno l'obbligo di comunicare per iscritto, nel termine di preavviso, la durata e le modalita' di
    attuazione, nonche' le motivazioni, dell'astensione collettiva dal lavoro», «procedure di raffreddamento e di conciliazione,
    obbligatorie per entrambe le parti, da esperire prima della proclamazione dello sciopero», «sono tenuti all'effettuazione
    delle prestazioni indispensabili», «Le disposizioni del presente articolo in tema di preavviso minimo e di indicazione della
    durata non si applicano nei casi di astensione dal lavoro» -/
def StrikeCall.regular (c : StrikeCall) : Bool :=
  c.written && c.sentToBoth && c.statesWays && c.statesReasons && c.conciliationTried && c.indispensableServicesKept &&
    (c.constitutionalOrSafetyProtest || (c.statesDuration && decide (c.leastNotice ≤ c.noticeDays)))

/-- An agreement can only lengthen the notice. -/
theorem notice_at_least_ten (c : StrikeCall) : 10 ≤ c.leastNotice := Nat.le_max_left _ _

/-- Ten days are enough without a longer agreed notice, nine are not, unless the strike is one of the two protests. -/
theorem ten_days_notice :
    (StrikeCall.mk 10 none true true true true true true true false).regular = true ∧
    (StrikeCall.mk 9 none true true true true true true true false).regular = false ∧
    (StrikeCall.mk 0 none true true false true true true true true).regular = true := by decide

/-- Even such a protest must keep the indispensable services. -/
theorem protest_keeps_services (c : StrikeCall) (h : c.indispensableServicesKept = false) : c.regular = false := by
  simp [StrikeCall.regular, h]

/-- Last day for the firm to tell the users. [L:1990:146 art. 2] «almeno cinque giorni prima dell'inizio dello sciopero» -/
def usersToldBy (start : Date) : Date := start.addDays (-5)

/-- Whether calling the strike off is unfair conduct. [L:1990:146 art. 2] «Salvo che sia intervenuto un accordo tra le parti
    ovvero vi sia stata una richiesta da parte della Commissione di garanzia o dell'autorita' competente ad emanare
    l'ordinanza di cui all'articolo 8, la revoca spontanea dello sciopero proclamato, dopo che e' stata data informazione
    all'utenza ai sensi del presente comma, costituisce forma sleale di azione sindacale» -/
def revocationUnfair (usersInformed agreement requested : Bool) : Bool := usersInformed && !agreement && !requested

/-- Disciplinary measures against a worker who strikes against the rules or refuses the indispensable work.
    [L:1990:146 art. 4] «sono soggetti a sanzioni disciplinari proporzionate alla gravita' dell'infrazione, con esclusione delle
    misure estintive del rapporto o di quelle che comportino mutamenti definitivi dello stesso» -/
inductive Measure where
  | dismissal | permanentChange | temporary
  deriving DecidableEq, Repr

def Measure.allowed : Measure → Bool
  | .temporary => true
  | .dismissal | .permanentChange => false

/-- Who is sanctioned under art. 4. -/
inductive Offender where
  | union | firmOrOffice | selfEmployedBody
  deriving DecidableEq, Repr

/-- Range of the sanction in cents; `despiteInvitation`: the strike was held against the invitation of the Commission.
    [L:1990:146 art. 4] «per un ammontare economico complessivo non inferiore a euro 2.500 e non superiore a euro 50.000»,
    «sanzione amministrativa pecuniaria da euro 2.500 a euro 50.000», «Alla medesima sanzione sono soggetti le associazioni e
    gli organismi rappresentativi dei lavoratori autonomi», «sono raddoppiate nel massimo se l'astensione collettiva viene
    effettuata nonostante la delibera di invito della Commissione di garanzia» -/
def sanctionRange (_ : Offender) (despiteInvitation : Bool) : Nat × Nat :=
  (euros 2500, if despiteInvitation then 2 * euros 50000 else euros 50000)

theorem doubled_only_at_the_top (o : Offender) :
    (sanctionRange o true).1 = (sanctionRange o false).1 ∧ (sanctionRange o true).2 = euros 100000 := by cases o <;> decide

/-- Whether an order against the strike comes in time. [L:1990:146 art. 8] «non meno di quarantotto ore prima dell'inizio
    dell'astensione collettiva, salvo che sia ancora in corso il tentativo, di conciliazione o vi siano ragioni di urgenza» -/
def orderInTime (hoursBefore : Nat) (conciliationRunning urgent : Bool) : Bool :=
  decide (48 ≤ hoursBefore) || conciliationRunning || urgent

/-- Last day to appeal against the order; `known`: day of the communication or, for those told by posting, the day after the
    posting. The appeal does not stop the order. [L:1990:146 art. 10] «nel termine di sette giorni dalla sua comunicazione o,
    rispettivamente, dal giorno successivo a quello della sua affissione nei luoghi di lavoro», «non sospende l'immediata
    esecutivita' dell'ordinanza» -/
def appealBy (known : Date) : Date := plainExpiry known (.days 7)

/-- Fine in cents for not obeying the order, for so many days. [L:1990:146 art. 9] «per ogni giorno di mancata ottemperanza»,
    «da un minimo di euro 500 a un massimo di euro 1.000», «da euro 2.500 a euro 50.000 per ogni giorno di mancata
    ottemperanza» -/
def disobedienceFine (organization : Bool) (days : Nat) : Nat × Nat :=
  if organization then (euros 2500 * days, euros 50000 * days) else (euros 500 * days, euros 1000 * days)

/-- Whether the indispensable services set by the Commission are within the usual measure. More is possible for special cases with
    reasons, and services in guaranteed hours are given in full and not counted.
    [L:1990:146 art. 13] «salvo casi particolari, devono essere contenute in misura non eccedente mediamente il 50 per cento delle
    prestazioni normalmente erogate e riguardare quote strettamente necessarie di personale non superiori mediamente ad un terzo
    del personale normalmente utilizzato», «non rientrano nella predetta percentuale del 50 per cento. Eventuali deroghe da parte
    della Commissione, per casi particolari, devono essere adeguatamente motivate» -/
def withinUsualMeasure (servicesKept servicesNormal staffKept staffNormal : Nat) (reasonedSpecialCase : Bool) : Bool :=
  reasonedSpecialCase || (decide (2 * servicesKept ≤ servicesNormal) && decide (3 * staffKept ≤ staffNormal))

/-- Whether the clauses on indispensable services end with the collective agreement that has them. Notice of them alone is needed,
    and early. [L:1990:146 art. 16] «restano in vigore fino ad eventuale specifica disdetta comunicata almeno sei mesi prima della
    scadenza dei contratti collettivi» -/
def serviceClausesEnd (agreementExpires : Date) (specificNotice : Option Date) : Bool :=
  match specificNotice with
  | none => false
  | some d => decide (d.addMonths 6 ≤ agreementExpires)

/-! ## Company-level and territorial agreements -/

/-- Matters of an agreement under art. 8. [DL:2011:138 art. 8] «a) agli impianti audiovisivi e alla introduzione di nuove
    tecnologie; b) alle mansioni del lavoratore, alla classificazione e inquadramento del personale; c) ai contratti a
    termine, ai contratti a orario ridotto, modulato o flessibile, al regime della solidarieta' negli appalti e ai casi di
    ricorso alla somministrazione di lavoro; d) alla disciplina dell'orario di lavoro; e) alle modalita' di assunzione e
    disciplina del rapporto di lavoro», «alla trasformazione e conversione dei contratti di lavoro e alle conseguenze del
    recesso dal rapporto di lavoro» -/
inductive Matter where
  | camerasAndTechnology | dutiesAndGrades | fixedTerm | partTimeAndFlexible | contractorsLiability | agencyWork
  | workingTime | hiringAndDiscipline | conversionOfContracts | consequencesOfWithdrawal
  | somethingElse
  deriving DecidableEq, Repr

/-- Dismissals that stay out of reach. [DL:2011:138 art. 8] «fatta eccezione per il licenziamento discriminatorio», «il
    licenziamento della lavoratrice in concomitanza del matrimonio, il licenziamento della lavoratrice dall'inizio del
    periodo di gravidanza fino al termine dei periodi di interdizione al lavoro, nonche' fino ad un anno di eta' del bambino,
    il licenziamento causato dalla domanda o dalla fruizione del congedo parentale e per la malattia del bambino da parte
    della lavoratrice o del lavoratore ed il licenziamento in caso di adozione o affidamento» -/
inductive ProtectedDismissal where
  | discriminatory | marriage | pregnancyToFirstYear | parentalLeaveOrChildIllness | adoptionOrFostering
  deriving DecidableEq, Repr

/-- A specific understanding in a company-level or territorial agreement. -/
structure CompanyAgreement where
  signed : Date
  /-- [DL:2011:138 art. 8] «da associazioni dei lavoratori comparativamente piu' rappresentative sul piano nazionale o
      territoriale ovvero dalle loro rappresentanze sindacali operanti in azienda» -/
  representativeSigners : Bool
  /-- [DL:2011:138 art. 8] «sottoscritte sulla base di un criterio maggioritario relativo alle predette rappresentanze
      sindacali» -/
  majority : Bool
  /-- [DL:2011:138 art. 8] «finalizzate alla maggiore occupazione, alla qualita' dei contratti di lavoro, all'adozione di forme di
      partecipazione dei lavoratori, alla emersione del lavoro irregolare, agli incrementi di competitivita' e di salario, alla
      gestione delle crisi aziendali e occupazionali, agli investimenti e all'avvio di nuove attivita'» -/
  listedAim : Finding
  matter : Matter
  protectedDismissal : Option ProtectedDismissal
  /-- [DL:2011:138 art. 8] «Fermo restando il rispetto della Costituzione, nonche' i vincoli derivanti dalle normative
      comunitarie e dalle convenzioni internazionali sul lavoro» -/
  higherLawRespected : Finding
  /-- Worse terms than the law or the national agreement. -/
  worseTerms : Bool
  /-- An agreement at company level of an employer with at most fifteen employees. -/
  smallEmployer : Bool
  signedAtInspectorate : Bool
  deriving DecidableEq, Repr

/-- First day of the wording on small employers and on written information. -/
def newWordingFrom : Date := ⟨2026, 6, 28⟩

/-- The place of signing is missing where the text now asks for it.
    [DL:2011:138 art. 8] «applicati dai datori di lavoro che occupano fino a quindici dipendenti», «ove prevedano trattamenti
    peggiorativi, sono sottoscritte presso l'Ispettorato territoriale del lavoro competente per territorio» -/
def CompanyAgreement.inspectorateMissing (a : CompanyAgreement) : Bool :=
  a.smallEmployer && a.worseTerms && decide (newWordingFrom ≤ a.signed) && !a.signedAtInspectorate

/-- Whether the agreement binds all workers concerned, members of the union or not, and may set aside the law and the national
    agreement on its matter. `none`: something is still to be assessed, or the agreement was not signed at the inspectorate:
    the article does not say what follows. [DL:2011:138 art. 8] «con efficacia nei confronti di tutti i lavoratori
    interessati a condizione di essere sottoscritte sulla base di un criterio maggioritario», «operano anche in deroga alle
    disposizioni di legge che disciplinano le materie richiamate dal comma 2 ed alle relative regolamentazioni contenute nei
    contratti collettivi nazionali di lavoro» -/
def CompanyAgreement.bindsAll (a : CompanyAgreement) : Option Bool :=
  if !a.representativeSigners || !a.majority || a.matter == .somethingElse || a.protectedDismissal.isSome ||
      a.listedAim == .denied || a.higherLawRespected == .denied then some false
  else if a.listedAim == .unassessed || a.higherLawRespected == .unassessed || a.inspectorateMissing then none
  else some true

/-- No agreement of this kind reaches the protected dismissals, whoever signs it. -/
theorem protected_dismissals_untouched (a : CompanyAgreement) (d : ProtectedDismissal) (h : a.protectedDismissal = some d) :
    a.bindsAll = some false := by
  simp [CompanyAgreement.bindsAll, h]

/-- An agreement that binds all was signed by a majority. -/
theorem binding_needs_majority (a : CompanyAgreement) (h : a.bindsAll = some true) : a.majority = true := by
  cases hm : a.majority with
  | true => rfl
  | false => simp [CompanyAgreement.bindsAll, hm] at h

/-- Last day for the firm to inform the workers of worse terms in writing; `none`: no such duty. What follows from silence the
    article does not say. [DL:2011:138 art. 8] «qualora le specifiche intese di cui al comma 1 prevedano trattamenti peggiorativi,
    l'impresa informa i lavoratori interessati, entro tre giorni dalla sottoscrizione, con comunicazione scritta» -/
def CompanyAgreement.informBy (a : CompanyAgreement) : Option Date :=
  if a.worseTerms && decide (newWordingFrom ≤ a.signed) then some (plainExpiry a.signed (.days 3)) else none

/-- Agreements at company level signed before 28 June 2011 bind the whole staff if a majority of the workers voted for them.
    [DL:2011:138 art. 8] «approvati e sottoscritti prima dell'accordo interconfederale del 28 giugno 2011», «sono efficaci
    nei confronti di tutto il personale delle unita' produttive cui il contratto stesso si riferisce a condizione che sia
    stato approvato con votazione a maggioranza dei lavoratori» -/
def oldAgreementBindsStaff (signed : Date) (votedByMajority : Bool) : Bool :=
  decide (signed < ⟨2011, 6, 28⟩) && votedByMajority

/-! ## Employer and union; cameras -/

/-- Whether the employer may give something to a union of workers. `owed`: the act itself gives the union a right to it (paid leave,
    room, collection of dues); `support`: it amounts to supporting the union, which a court assesses for what goes beyond that.
    Reading adopted: what the act makes the employer give is no forbidden support; the article has no words on it.
    [L:1970:300 art. 17] «E' fatto divieto ai datori di lavoro e alle associazioni di datori di lavoro di costituire o
    sostenere, con mezzi finanziari o altrimenti, associazioni sindacali di lavoratori.» The article does not say what becomes
    of an agreement that breaks the ban. -/
def mayGiveToUnion (owed : Bool) (support : Finding) : Option Bool :=
  if owed then some true else support.decide false true

/-- Money paid to support a union is forbidden, whatever the agreement calls it. -/
theorem no_financing_of_unions : mayGiveToUnion false .established = some false := rfl

/-- Who allowed the devices. -/
inductive Permission where
  /-- Agreement with the unitary representation or the company representations of the unions. -/
  | companyUnions
  /-- Agreement with the unions that are comparatively most representative in the country. -/
  | nationalUnions
  /-- Permission of the labour inspectorate. -/
  | inspectorate
  | none
  deriving DecidableEq, Repr

/-- Cameras and other devices that also make it possible to watch the work from a distance. -/
structure Monitoring where
  /-- Used only for needs of organization and production, safety at work or protection of the assets. -/
  admittedPurposeOnly : Bool
  permission : Permission
  /-- Production units in several provinces of a region or in several regions. -/
  severalProvinces : Bool
  /-- No agreement with the unions was reached. -/
  agreementMissing : Bool
  /-- Instrument with which the worker does the work, or that records entry and presence. -/
  toolOrAttendance : Bool

/-- Whether the devices may be installed. Rules on personal data are not modelled.
    [L:1970:300 art. 4] «possono essere impiegati esclusivamente per esigenze organizzative e produttive, per la sicurezza del
    lavoro e per la tutela del patrimonio aziendale e possono essere installati previo accordo collettivo stipulato dalla
    rappresentanza sindacale unitaria o dalle rappresentanze sindacali aziendali»
    [L:1970:300 art. 4] «nel caso di imprese con unita' produttive ubicate in diverse province della stessa regione ovvero in piu'
    regioni, tale accordo puo' essere stipulato dalle associazioni sindacali comparativamente piu' rappresentative sul piano
    nazionale», «In mancanza di accordo, gli impianti e gli strumenti di cui al primo periodo possono essere installati previa
    autorizzazione»
    [L:1970:300 art. 4] «La disposizione di cui al comma 1 non si applica agli strumenti utilizzati dal lavoratore per rendere la
    prestazione lavorativa e agli strumenti di registrazione degli accessi e delle presenze.» -/
def Monitoring.allowed (m : Monitoring) : Bool :=
  m.toolOrAttendance || (m.admittedPurposeOnly && match m.permission with
    | .companyUnions => true
    | .nationalUnions => m.severalProvinces
    | .inspectorate => m.agreementMissing
    | .none => false)

/-- Whether what the devices record may be used in the employment relation, for tools of work too.
    [L:1970:300 art. 4] «sono utilizzabili a tutti i fini connessi al rapporto di lavoro a condizione che sia data al lavoratore
    adeguata informazione delle modalita' d'uso degli strumenti e di effettuazione dei controlli e nel rispetto di quanto disposto
    dal decreto legislativo 30 giugno 2003, n. 196» -/
def recordingsUsable (m : Monitoring) (workersInformed dataRulesRespected : Bool) : Bool :=
  m.allowed && workersInformed && dataRulesRespected

/-- Without an agreement of the unions or a permission of the inspectorate cameras are not allowed, for whatever purpose. -/
theorem no_permission_no_cameras (p s a : Bool) : Monitoring.allowed ⟨p, .none, s, a, false⟩ = false := by
  cases p <;> rfl

end ItalianLaw.Labour.UnionRights
