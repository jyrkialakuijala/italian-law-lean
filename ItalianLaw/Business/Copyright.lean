import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Copyright in contracts

What an author or a performer can give away and what stays with him whatever he signs; proof, age and scope of a transfer; pay that
cannot be waived; the end of a contract for want of use; contracts on works not yet made; the publishing contract and the contract on
public performance. Text: L. 22 April 1941, n. 633.

COVERS L:1941:633 18-bis, 19-24, 46-46, 80-85, 107-141
COVERS L:1941:633 12-bis, 12-ter
LEFT OUT L:1941:633 18-bis: what rental and lending are; only the pay kept by the author is used
LEFT OUT L:1941:633 46: use by the producer of adaptations; only the pay of authors and performers is used
LEFT OUT L:1941:633 80: list of the exclusive rights of performers; only the pay for rental is used
LEFT OUT L:1941:633 81, 82: who counts as a performer, and the defence of his honour
LEFT OUT L:1941:633 85-bis: retransmission is authorised as in art. 110-bis
LEFT OUT L:1941:633 85-quater: only the length of the right of the editor of a critical edition is used
LEFT OUT L:1941:633 110-ter: help of the authority in negotiations on video on demand; no rule on the contract
LEFT OUT L:1941:633 112, 113, 114: expropriation by the State
LEFT OUT L:1941:633 116, 117: administration of the rights held in common by heirs; only its beginning is used
LEFT OUT L:1941:633 123: marks on the copies, by regulation
LEFT OUT L:1941:633 125, 126, 137, 138: duties of the parties in performing the contract, without limits that decide a clause
LEFT OUT L:1941:633 129: changes by the author before printing and updating by others
LEFT OUT L:1941:633 131, 133: price fixed by the publisher, and offer of unsold copies to the author
LEFT OUT L:1941:633 134: list of the ways in which the publishing contract ends; end by failure of the work, by a judgment or law that stops it, and by its withdrawal are missing
LEFT OUT L:1941:633 20: changes to a building of recognised artistic importance, whose study and execution belong to the author
LEFT OUT L:1941:633 84-bis: performers with recurring pay, from which nothing is deducted after the fiftieth year
LEFT OUT L:1941:633 141: music for performance follows the same rules as far as they fit

The rules of 2021 (`newRulesReach`) are special for authors and performers and come before the general rules on contracts: a waiver
that would stand by general law may not stand here (`Pay.waiver`). The exclusive rights themselves, their length for authors, and the
withdrawal of a work for grave moral reasons (artt. 142–143) are not modelled. Portraits and letters are in Public/ThePerson.
-/

namespace ItalianLaw.Business.Copyright

open ItalianLaw.Core

/-- Whether the rules brought in by D.Lgs. 177/2021 reach a contract. They hold for works and material protected on 7 June 2021.
    [L:1941:633 art. 107] «ha disposto (con l'art. 3, comma 1) che la presente modifica si applica anche alle opere e agli altri
    materiali protetti dalla normativa nazionale in materia di diritto d'autore e diritti connessi vigente alla data del 7 giugno
    2021. Sono fatti salvi i contratti conclusi e i diritti acquisiti fino al 6 giugno 2021.» -/
def newRulesReach (concluded : Date) : Bool := decide (⟨2021, 6, 7⟩ ≤ concluded)

/-! ## What the author keeps -/

/-- Alteration of a work to which the author has given away the economic rights. -/
structure Alteration where
  /-- It can harm his honour or reputation. -/
  harmful : Finding
  /-- He knew and accepted it. -/
  acceptedKnowingly : Bool
  /-- A work of architecture, and the change was necessary. -/
  necessaryInBuilding : Bool
  deriving DecidableEq, Repr

/-- Whether the author can oppose it. A clause by which he gives up this right beforehand does not count: the right cannot be alienated,
    and only knowledge and acceptance of the changes stop him.
    [L:1941:633 art. 20] «ed anche dopo la cessione dei diritti stessi, l'autore conserva il diritto di rivendicare la paternita'
    dell'opera e di opporsi a qualsiasi deformazione, mutilazione od altra modificazione, ed a ogni atto a danno dell'opera stessa, che
    possano essere di pregiudizio al suo onore o alla sua reputazione. Tuttavia nelle opere dell'architettura l'autore non puo' opporsi
    alle modificazioni che si rendessero necessarie nel corso della realizzazione. Del pari non potra' opporsi a quelle altre
    modificazioni che si rendesse necessario apportare all'opera gia' realizzata.»
    [L:1941:633 art. 22] «I diritti indicati nei precedenti articoli sono inalienabili. Tuttavia l'autore che abbia conosciute ed
    accettate le modificazioni della propria opera non e' piu' ammesso ad agire per impedirne l'esecuzione o per chiederne la
    soppressione.» -/
def Alteration.authorMayOppose (a : Alteration) : Option Bool :=
  if a.acceptedKnowingly || a.necessaryInBuilding then some false else a.harmful.decide true false

/-- Whether whoever has the rights must name an author who published without his name and then revealed himself; the pact against it does
    not matter. The heirs claim the rights of art. 20 without limit of time: [L:1941:633 art. 23] «puo' essere fatto valere, senza limite
    di tempo, dal coniuge e dai figli».
    [L:1941:633 art. 21] «Nonostante qualunque precedente patto contrario, gli aventi causa dell'autore che si sia rivelato ne dovranno
    indicare il nome» -/
def mustNameAuthor (revealedHimself _pactAgainst : Bool) : Bool := revealedHimself

/-- A performer of the first parts has a right to his name too; the article does not say that it cannot be given up.
    [L:1941:633 art. 83] «hanno diritto che il loro nome sia indicato nella comunicazione al pubblico della loro recitazione, esecuzione o
    rappresentazione» -/
def performerNamed (firstPart : Bool) : Bool := firstPart

/-- Unpublished works after the death of the author. -/
structure Unpublished where
  /-- The author expressly forbade publication. -/
  forbidden : Bool
  entrustedToOthers : Bool
  /-- Day before which he did not want it. -/
  notBefore : Option Date
  /-- The heirs disagree: then the court decides. -/
  heirsDisagree : Bool
  deriving DecidableEq, Repr

/-- Whether heirs or legatees can publish on that day; `none`: the court has to decide.
    [L:1941:633 art. 24] «Il diritto di pubblicare le opere inedite spetta agli eredi dell'autore o ai legatari delle opere stesse, salvo che
    l'autore abbia espressamente vietata la pubblicazione o l'abbia affidata ad altri. Qualora l'autore abbia fissato un termine per la
    pubblicazione, le opere inedite non possono essere pubblicate prima della sua scadenza. Quando le persone indicate nel primo comma siano
    piu' e vi sia tra loro dissenso, decide l'autorita' giudiziaria, sentito il pubblico ministero. E' rispettata, in ogni caso, la volonta'
    del defunto, quando risulti da scritto.» -/
def Unpublished.heirsMayPublish (u : Unpublished) (day : Date) : Option Bool :=
  if u.forbidden || u.entrustedToOthers || (u.notBefore.any fun d => decide (day < d)) then some false
  else if u.heirsDisagree then none else some true

/-! ## Transfer: age, proof, scope -/

/-- Whether a minor who is the author can sign contracts on his own works. [L:1941:633 art. 108] «L'autore che abbia compiuto sedici anni di
    eta' ha la capacita' di compiere tutti gli atti giuridici relativi alle opere da lui create» -/
def authorMaySign (years : Nat) : Bool := decide (16 ≤ years)

/-- Whether a transfer of rights can be proved. Writing serves for proof; that an oral transfer is void the article does not say.
    [L:1941:633 art. 110] «La trasmissione dei diritti di utilizzazione deve essere provata per iscritto.»
    [L:1941:633 art. 107] «possono essere acquistati, alienati o trasmessi in tutti i modi e forme consentiti dalla legge, salva
    l'applicazione delle norme contenute in questo capo» -/
def transferProvable (written : Bool) : Bool := written

/-- A thing sold by the author. -/
inductive ThingSold where
  | copyOfTheWork
  /-- Mould, engraved plate or like means for reproducing a work of art, or the negative of a photograph (art. 89), when the seller has the right to
      reproduce. -/
  | mould
  deriving DecidableEq, Repr

/-- Whether the right to reproduce goes with the thing; `pact`: what the parties agreed, if anything.
    [L:1941:633 art. 109] «La cessione di uno o piu' esemplari dell'opera non importa, salvo patto contrario, la trasmissione dei diritti di
    utilizzazione, regolati da questa legge. Tuttavia la cessione di uno stampo, di un rame inciso o di altro simile mezzo usato per riprodurre
    un'opera d'arte, comprende, salvo patto contrario, la facolta' di riprodurre l'opera stessa, sempreche' tale facolta' spetti al cedente.»
    [L:1941:633 art. 89] «La cessione del negativo o di analogo mezzo di riproduzione della fotografia comprende, salvo patto contrario, la cessione dei
    diritti previsti all'articolo precedente, sempreche' tali diritti spettino al cedente.» -/
def reproductionPasses (t : ThingSold) (pact : Option Bool) : Bool := pact.getD (t == .mould)

/-- What a contract on publishing rights may be read to include. -/
inductive Scope where
  /-- The granted rights are exclusive. -/
  | exclusivity
  /-- Rights that depend on elaborations: film, broadcasting, recording. -/
  | elaborations
  /-- Another right that does not depend necessarily on the one granted. -/
  | anotherRight
  /-- Rights that a later law gives, wider or longer. -/
  | rightsOfLaterLaws
  deriving DecidableEq, Repr

/-- Whether it is included; `agreed`: what the contract says of it, if anything (for elaborations it must say so expressly).
    [L:1941:633 art. 119] «Salvo patto contrario, si presume che siano stati trasferiti i diritti esclusivi. Non possono essere compresi i futuri
    diritti eventualmente attribuiti da leggi posteriori, che comportino una protezione del diritto di autore piu' larga nel suo contenuto o di
    maggiore durata. Salvo pattuizione espressa, l'alienazione non si estende ai diritti di utilizzazione dipendenti dalle eventuali
    elaborazioni e trasformazioni di cui l'opera e' suscettibile, compresi gli adattamenti alla cinematografia, alla radiodiffusione ed alla
    registrazione su apparecchi meccanici. L'alienazione di uno o piu' diritti di utilizzazione non implica, salvo patto contrario, il
    trasferimento di altri diritti di che non siano necessariamente dipendenti dal diritto trasferito»
    [L:1941:633 art. 19] «I diritti esclusivi previsti dagli articoli precedenti sono fra loro indipendenti.» -/
def Scope.included (agreed : Option Bool) : Scope → Bool
  | .exclusivity => agreed.getD true
  | .elaborations | .anotherRight => agreed.getD false
  | .rightsOfLaterLaws => false

/-- A clause on all rights, present and future, does not reach the rights that a later law gives. -/
theorem later_rights_never (agreed : Option Bool) : Scope.included agreed .rightsOfLaterLaws = false := rfl

/-- Whether a licence for public performance is exclusive, or can be passed on, when the contract says `agreed`.
    [L:1941:633 art. 136] «Salvo patto contrario, la concessione di detta facolta' non e' esclusiva e non e' trasferibile ad altri.» -/
def performanceExclusive (agreed : Option Bool) : Bool := agreed.getD false

/-- FINDING: silence on exclusivity has opposite effects. The publisher of a play is presumed to have the exclusive right to print it; the theatre has no
    exclusive right to stage it. -/
theorem silence_on_exclusivity : Scope.included none .exclusivity = true ∧ performanceExclusive none = false := ⟨rfl, rfl⟩

/-- Works made by employees: software and databases made in performing their duties or on instructions, works of industrial design made in performing
    their duties (instructions alone do not count there). Photographs have their own rule in art. 88. Of other works these articles say nothing.
    [L:1941:633 art. 12-bis] «Salvo patto contrario, il datore di lavoro e' titolare del diritto esclusivo di utilizzazione economica del programma
    per elaboratore o della banca di dati creati dal lavoratore dipendente nell'esecuzione delle sue mansioni o su istruzioni impartite dallo stesso
    datore di lavoro.»
    [L:1941:633 art. 12-ter] «Salvo patto contrario, qualora un'opera di disegno industriale sia creata dal lavoratore dipendente nell'esercizio delle
    sue mansioni, il datore di lavoro e' titolare dei diritti esclusivi di utilizzazione economica dell'opera.» -/
def employerOwns (partOfDutiesOrInstructed contraryPact : Bool) : Bool := partOfDutiesOrInstructed && !contraryPact

/-- Whether performers are presumed to have ceded to the producer of a film the rights of fixing, copying, broadcasting, distributing and of allowing rental.
    [L:1941:633 art. 84] «Salva diversa volonta' delle parti, si presume che gli artisti interpreti ed esecutori abbiano ceduto i diritti di fissazione,
    riproduzione, radiodiffusione, ivi compresa la comunicazione al pubblico via satellite, distribuzione, nonche' il diritto di autorizzare il noleggio
    contestualmente alla stipula del contratto per la produzione di un'opera cinematografica o audiovisiva» -/
def filmRightsPresumedCeded (agreedOtherwise : Bool) : Bool := !agreedOtherwise

/-- Whether the rights can be pledged. While they belong to the author himself they cannot, by contract or by execution; his earnings and the copies can.
    [L:1941:633 art. 111] «non possono formare oggetto di pegno, pignoramento e sequestro, ne' per atto contrattuale, ne' per via di esecuzione forzata,
    finche' spettano personalmente all'autore. Possono invece essere dati in pegno o essere pignorati o sequestrati i proventi dell'utilizzazione e gli
    esemplari dell'opera» -/
def pledgeable (theRightsThemselves belongToAuthor : Bool) : Bool := !(theRightsThemselves && belongToAuthor)

/-- Last day on which the heirs must keep the right undivided, unless the author ordered otherwise or the court allows the division for grave reasons.
    [L:1941:633 art. 115] «quando l'autore stesso non abbia altrimenti disposto, deve rimanere indiviso fra gli eredi per il periodo di tre anni dalla
    morte medesima, salvo che l'autorita' giudiziaria, sopra istanza di uno o piu' coeredi, consenta, per gravi ragioni, che la divisione si effettui
    senza indugio» After that they can agree to go on in common. If they name no administrator within a year from the opening of the succession, the court
    entrusts the administration to SIAE: [L:1941:633 art. 116] «entro l'anno dall'apertura della successione». -/
def undividedUntil (died : Date) : Date := plainExpiry died (.years 3)

/-! ## Pay and other rights that a contract cannot take away -/

/-- Rights of an author or performer against those who use the work. -/
inductive Pay where
  /-- Fair pay for the rental of films and records, after the rental right is ceded to the producer. -/
  | rental
  /-- Separate pay of the authors of the music when the film is shown in public. -/
  | musicOfFilm
  /-- Share of the box office for other authors and performers of the film. -/
  | boxOffice
  /-- Pay for broadcasting and other uses of a film, for its authors and for the performers of notable parts. -/
  | broadcast
  /-- Adequate and proportionate pay for any licence or transfer. -/
  | proportionate
  /-- Further pay if the agreed one proves disproportionately low. -/
  | adjustment
  /-- Information at least every six months, and settlement of disputes by the authority. -/
  | information
  /-- Yearly supplement of performers on a record after the fiftieth year. -/
  | recordSupplement
  deriving DecidableEq, Repr

/-- What the text says of a clause that takes the right away. -/
inductive Fate where
  | void
  /-- The right cannot be waived. -/
  | notWaivable
  | noEffect
  /-- The clause cannot be relied on against the author or performer. -/
  | notAgainstTheAuthor
  /-- The article does not say. -/
  | notSaid
  /-- The rule does not reach the contract. -/
  | outOfReach
  deriving DecidableEq, Repr

/-- Fate of the clause; `software`: the author of a computer program; `concluded`: day of the contract. The choice of a foreign law does not avoid the
    rules on adjustment and information: [L:1941:633 art. 114-bis] «costituiscono norme di applicazione necessaria».
    [L:1941:633 art. 18-bis] «conserva il diritto di ottenere un'equa remunerazione per il noleggio da questi a sua volta concluso con terzi. Ogni patto
    contrario e' nullo.»
    [L:1941:633 art. 80] «conserva il diritto di ottenere un'equa remunerazione per il noleggio concluso dal produttore con terzi. Ogni patto contrario e'
    nullo.»
    [L:1941:633 art. 46] «hanno diritto di percepire direttamente da coloro che proiettano pubblicamente l'opera un compenso separato per la proiezione»
    [L:1941:633 art. 46] «Tale compenso e' irrinunciabile e le relative forme ed entita' sono stabilite con accordi tra le categorie interessate.»
    [L:1941:633 art. 46-bis] «Fermo restando quanto stabilito dall'articolo 46, in caso di cessione del diritto di diffusione al produttore, spetta agli autori»
    [L:1941:633 art. 46-bis] «Ciascun compenso tra quelli previsti dai commi 1, 2 e 3 non e' rinunciabile»
    [L:1941:633 art. 84] «Il compenso previsto dai commi 2 e 3 non e' rinunciabile»
    [L:1941:633 art. 107] «Sono nulle le pattuizioni contrarie a quanto previsto dal presente comma.»
    [L:1941:633 art. 114-bis] «Qualsiasi pattuizione contraria agli articoli 110-quater, 110-quinquies e 110-sexies e' inopponibile agli autori, artisti
    interpreti o esecutori dell'opera»
    [L:1941:633 art. 114-bis] «Le disposizioni di cui agli articoli 107, secondo comma, 110-quater, 110-quinquies e 110-sexies e 110-septies non si applicano agli
    autori di programmi per elaboratore.»
    [L:1941:633 art. 84-bis] «La rinuncia al diritto di ottenere tale remunerazione non produce effetti.» -/
def Pay.waiver (software : Bool) (concluded : Date) : Pay → Fate
  | .rental => .void
  | .musicOfFilm => .notSaid
  | .boxOffice => if newRulesReach concluded then .notWaivable else .outOfReach
  | .broadcast => .notWaivable
  | .proportionate => if software || !newRulesReach concluded then .outOfReach else .void
  | .adjustment | .information => if software || !newRulesReach concluded then .outOfReach else .notAgainstTheAuthor
  | .recordSupplement => .noEffect

/-- **In a contract made since 7 June 2021, except on software, the text forbids or disarms the waiver of every one of these rights but one**: of the separate pay
    of the authors of film music it only says that it is due. -/
theorem waivers_today (d : Date) (h : ⟨2021, 6, 7⟩ ≤ d) (p : Pay) :
    (p.waiver false d = .notSaid ↔ p = .musicOfFilm) ∧ p.waiver false d ≠ .outOfReach := by
  have : newRulesReach d = true := decide_eq_true h
  cases p <;> simp [Pay.waiver, this]

/-- Whether a single lump sum is enough for a licence or transfer; `none` if a finding is open. Outside the reach of the rule it is not forbidden by it. Reading
    adopted: a lump sum is admitted only in the case that the last sentence names.
    [L:1941:633 art. 107] «a una remunerazione adeguata e proporzionata al valore dei diritti concessi in licenza o trasferiti, nonche' commisurata ai ricavi che
    derivano dal loro sfruttamento»
    [L:1941:633 art. 107] «fatto salvo il diritto al compenso previsto da altre disposizioni di legge, ivi incluse quelle di cui agli articoli 46-bis e 84»
    [L:1941:633 art. 107] «E' ammessa una remunerazione forfettaria per l'autore o l'artista quando il suo contributo all'opera o all'esecuzione ha carattere
    meramente accessorio e i costi delle operazioni di calcolo sono sproporzionati allo scopo.» -/
def lumpSumAdmitted (software : Bool) (concluded : Date) (accessory costsDisproportionate : Finding) : Option Bool :=
  if software || !newRulesReach concluded then some true
  else match accessory, costsDisproportionate with
    | .denied, _ | _, .denied => some false
    | .established, .established => some true
    | _, _ => none

/-- Whether more is due because the agreed pay proves too low. Not for contracts concluded by collecting bodies, and as far as collective agreements do not settle it.
    [L:1941:633 art. 110-quinquies] «Fatto salvo quanto stabilito in materia dagli accordi collettivi»
    [L:1941:633 art. 110-quinquies] «se la remunerazione concordata si rivela sproporzionatamente bassa rispetto ai proventi originati nel tempo dallo sfruttamento delle
    loro opere o prestazioni artistiche»
    [L:1941:633 art. 110-quinquies] «non si applicano ai contratti conclusi dagli organismi di gestione collettiva e dalle entita' di gestione indipendenti» -/
def adjustmentDue (software : Bool) (concluded : Date) (byCollectingBody ruledCollectively : Bool) (disproportionatelyLow : Finding) : Option Bool :=
  if software || !newRulesReach concluded || byCollectingBody then some false
  else if ruledCollectively then none
  else disproportionatelyLow.decide true false

/-- Whether the user of the work is late with the information that he owes at least every six months, since 7 June 2022, under the contracts that the rule reaches (see `Pay.waiver`). Reading
    adopted: the first six months run from that day; the first information could also be due on the day itself. If he does not give it, the pay is presumed
    inadequate, and the authority can fine him up to 1 per cent of the turnover.
    [L:1941:633 art. 110-quater] «con cadenza almeno semestrale, informazioni aggiornate, pertinenti e complete sullo sfruttamento delle opere e prestazioni artistiche, e la
    remunerazione dovuta»
    [L:1941:633 art. 110-quater] «applica una sanzione amministrativa pecuniaria a carico del soggetto inadempiente fino all'1 per cento del fatturato realizzato nell'ultimo
    esercizio chiuso anteriormente alla notifica della contestazione»
    [L:1941:633 art. 110-quater] «la mancata comunicazione delle informazioni di cui ai commi 1, 2 e 3 costituisce una presunzione legale di inadeguatezza del compenso in favore
    dei titolari dei diritti»
    [L:1941:633 art. 110-quater] «si applicano a decorrere dal 7 giugno 2022» The duty is proportionate and those informed must keep secrets: «Resta fermo l'obbligo dei soggetti che
    hanno ricevuto le informazioni del rispetto della riservatezza delle stesse». Disputes: [L:1941:633 art. 110-sexies] «risolve la controversia nel termine di novanta giorni dalla
    richiesta», «fermo restando il diritto di adire l'autorita' giudiziaria». -/
def informationLate (last day : Date) : Prop :=
  ⟨2022, 6, 7⟩ ≤ day ∧ plainExpiry (Date.max last ⟨2022, 6, 7⟩) (.months 6) < day

instance (l d : Date) : Decidable (informationLate l d) := by unfold informationLate; infer_instance

/-! ## Records after fifty years, and how long performers are protected -/

/-- Last calendar year of the rights of a performer. Years only: the terms run from 1 January of the year after the event. `published`: year in which a recording was first
    lawfully published or, if earlier, communicated to the public; `onRecord`: that recording is a sound record.
    [L:1941:633 art. 85] «durano cinquanta anni a partire dalla esecuzione, rappresentazione o recitazione»
    [L:1941:633 art. 85] «e' lecitamente pubblicata o lecitamente comunicata al pubblico durante tale termine, i diritti durano cinquanta anni a partire dalla prima
    pubblicazione, o, se anteriore, dalla prima comunicazione al pubblico»
    [L:1941:633 art. 85] «i diritti durano settanta anni dalla data della prima pubblicazione o, se anteriore, da quella della prima comunicazione al pubblico»
    [L:1941:633 art. 85-quinquies] «si computano, nei rispettivi casi, a decorrere dal 1 gennaio dell'anno successivo a quello in cui si verifica l'evento considerato
    dalla norma»
    The terms of 70 years, the yearly supplement and the right to withdraw (`recordSupplement`, `performerMayWithdraw`) hold for records still protected on 1 November 2013 and for later ones. -/
def performerLastYear (performed : Nat) (published : Option Nat) (onRecord : Bool) : Nat :=
  match published with
  | some p => if p ≤ performed + 50 then p + (if onRecord then 70 else 50) else performed + 50
  | none => performed + 50

/-- A lawful publication within the term never shortens the protection. -/
theorem publication_never_shortens (y p : Nat) (r : Bool) (h : y ≤ p) : performerLastYear y none r ≤ performerLastYear y (some p) r := by
  unfold performerLastYear
  cases r <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> split <;> omega

/-- Years for which whoever first publishes an old unpublished work, or a critical edition of a work in the public domain, has the rights, from the first publication.
    [L:1941:633 art. 85-ter] «e' di venticinque anni a partire dalla prima lecita pubblicazione o comunicazione al pubblico»
    [L:1941:633 art. 85-quater] «e' di venti anni a partire dalla prima lecita pubblicazione, in qualunque modo o con qualsiasi mezzo effettuata» -/
def firstPublisherYears (criticalEdition : Bool) : Nat := if criticalEdition then 20 else 25

/-- Sum that the producer sets apart for a year for the performers who were paid once for all, after the fiftieth year from the publication of the record. `revenue`: of the year
    before, from copying, distributing and making the record available after the fiftieth year, costs not deducted. `rounding`: the text does not say how.
    [L:1941:633 art. 84-bis] «per ogni anno completo immediatamente successivo al cinquantesimo anno dalla pubblicazione lecita del fonogramma»
    [L:1941:633 art. 84-bis] «corrisponde al 20 per cento del ricavo che il produttore di fonogrammi ha percepito» -/
def recordSupplement (rounding : RoundingMode) (paidOnce : Bool) (completeYearsSincePublication : Nat) (revenue : NatCents) : NatCents :=
  if paidOnce && decide (50 < completeYearsSincePublication) then divRound (revenue * 20) 100 rounding else 0

/-- Whether a performer can withdraw from the contract with the producer of a record that is no longer sold. Fifty years have passed since the publication (or, without it, since the
    communication to the public); he gave notice; and within a year the producer did not both sell enough copies and make the record available online. The waiver has no effect.
    With several performers all must agree, or the court decides if one refuses without reason.
    [L:1941:633 art. 84-ter] «puo' recedere dal contratto con cui l'artista ha trasferito o ceduto i suoi diritti di fissazione dell'esecuzione al produttore di fonogrammi. La
    rinuncia al diritto di recesso non produce effetti.»
    [L:1941:633 art. 84-ter] «entro un anno dalla comunicazione dell'artista, interprete o esecutore, dell'intenzione di recedere dal contratto di trasferimento o cessione ai sensi
    del primo comma, non realizza entrambe le forme di utilizzazione di cui al medesimo comma»
    [L:1941:633 art. 84-ter] «con il consenso di tutti gli artisti, interpreti o esecutori» -/
def performerMayWithdraw (published notice day : Date) (soldAndOnlineWithinYear allAgree : Bool) : Prop :=
  plainExpiry published (.years 50) < notice ∧ plainExpiry notice (.years 1) < day ∧ soldAndOnlineWithinYear = false ∧ allAgree = true

instance (p n d : Date) (s a : Bool) : Decidable (performerMayWithdraw p n d s a) := by unfold performerMayWithdraw; infer_instance

/-! ## A work that is not used -/

/-- Whether a clause that takes away the right to end the contract, or its exclusivity, for want of use is void. `outOfReach`: software and contracts before 7 June 2021.
    [L:1941:633 art. 110-septies] «Qualsiasi disposizione contrattuale in deroga al diritto di agire per la risoluzione o per la revoca di cui al comma 1 e' nulla salvo che sia prevista
    da un accordo collettivo.» For a clause that a collective agreement provides the nullity is excepted: `none`. -/
def waiverOfNonUse (software : Bool) (concluded : Date) (inCollectiveAgreement : Bool) : Option Fate :=
  if software || !newRulesReach concluded then some .outOfReach else if inCollectiveAgreement then none else some .void

/-- Whether author or performer can ask for the end of an exclusive contract that is not used. In a collective work those with the greatest part in it must ask together.
    `none` also for software and for contracts before 7 June 2021, which this article does not reach.
    [L:1941:633 art. 110-septies] «in caso di mancato sfruttamento puo' agire per la risoluzione, anche parziale, del contratto di licenza o di trasferimento dei diritti dell'opera o
    degli altri materiali protetti, oppure revocare l'esclusiva del contratto»
    [L:1941:633 art. 110-septies] «Il comma 1 non si applica quando il mancato sfruttamento e' dovuto a circostanze alle quali l'autore, l'artista interprete o esecutore puo'
    ragionevolmente porre rimedio.» -/
def mayEndForNonUse (software : Bool) (concluded : Date) (exclusive termExpiredUnused : Bool) (authorCouldRemedy : Finding) : Option Bool :=
  if software || !newRulesReach concluded then none
  else if exclusive && termExpiredUnused then authorCouldRemedy.decide false true else some false

/-- Whether an agreed term for the use of the work keeps to the greatest ones: five years, or two from when the work is at the disposal of publisher or producer. Months are counted from the
    contract; `available`: month in which the work was handed over. `none` if it goes beyond one or both: the text does not say which of the two holds when, and its first words leave room for a
    different clause. For publishing see `publicationDeadline`, which is stricter. Reach of the article: as in `mayEndForNonUse`.
    [L:1941:633 art. 110-septies] «Salvo diversa previsione contrattuale o diversa disposizione di legge, lo sfruttamento dell'opera o della prestazione artistica deve avvenire nel termine
    stabilito dal contratto, comunque non superiore a cinque anni o a due anni successivi alla disponibilita' dell'opera da parte dell'editore o del produttore. In mancanza, l'autore o
    artista interprete o esecutore assegna un termine congruo» -/
def useTermAdmitted (agreed available : Nat) : Option Bool := if agreed ≤ 60 ∧ agreed ≤ available + 24 then some true else none

/-- Whether the contract proposed by the third person chosen by the parties, when a retransmission is not authorised, is taken as accepted.
    [L:1941:633 art. 110-bis] «La proposta del terzo si ritiene accettata se nessuna delle parti interessate vi si oppone entro novanta giorni dalla notifica.» -/
def proposalAccepted (notified day : Date) (opposed : Option Date) : Bool :=
  let last := plainExpiry notified (.days 90)
  decide (last < day) && !(opposed.any fun o => decide (o ≤ last))

/-! ## Contracts on works not yet made -/

/-- What the articles say of a clause or contract. -/
inductive Verdict where
  | stands
  | void
  /-- It breaks a limit, and the article does not say what follows. -/
  | beyondLimit
  /-- The article does not decide. -/
  | undecided
  deriving DecidableEq, Repr

/-- A contract on works still to be made. Contracts of work and employment keep their own rules. `allWorks`: on all the works, or categories of works, that the author may make;
    `years`: its length, `none` without a limit of time. A contract on given works without a stated length is `undecided`: the first rule does not reach it, and whether it
    goes beyond the ten years of the second is not said.
    [L:1941:633 art. 120] «1) e' nullo il contratto che abbia per oggetto tutte le opere o categorie di opere che l'autore possa creare, senza limite di tempo; 2) senza pregiudizio delle
    norme regolanti i contratti di lavoro o di impiego, i contratti concernenti l'alienazione dei diritti esclusivi di autore per opere da crearsi non possono avere una durata superiore ai
    dieci anni» If the work is fixed but no day for its delivery, the court sets one: [L:1941:633 art. 120] «l'editore ha sempre il diritto di ricorrere all'autorita' giudiziaria per la
    fissazione di un termine». -/
def futureWorks (allWorks : Bool) (years : Option Nat) : Verdict :=
  match years with
  | none => if allWorks then .void else .undecided
  | some n => if n ≤ 10 then .stands else .beyondLimit

/-- An unlimited contract on all works is void; with a limit of eleven years the article forbids it, but does not say that it is void. -/
theorem all_works : futureWorks true none = .void ∧ futureWorks true (some 10) = .stands ∧ futureWorks true (some 11) = .beyondLimit := by decide

/-! ## The publishing contract -/

/-- Kinds of work that the rules on publishing treat apart. -/
inductive Work where
  | dictionaryOrEncyclopedia
  /-- Anthologies and other works in collaboration. -/
  | anthology
  /-- Translations, articles of newspapers and reviews, speeches and lectures. -/
  | translationArticleOrSpeech
  | scientific
  | map
  | dramaticoMusicalOrSymphonic
  | otherMusic
  | figurativeArt
  /-- Sketches, drawings, vignettes, illustrations, photographs and the like for industrial use. -/
  | industrialDrawing
  | other
  deriving DecidableEq, Repr

/-- [L:1941:633 art. 122] «Tale termine di venti anni non si applica ai contratti di edizione riguardanti: enciclopedie, dizionari; schizzi, disegni, vignette, illustrazioni, fotografie e simili,
    ad uso industriale; lavori di cartografia; opere drammatico-musicali e sinfoniche.» -/
def Work.freeOfTwentyYears : Work → Bool
  | .dictionaryOrEncyclopedia | .industrialDrawing | .map | .dramaticoMusicalOrSymphonic => true
  | _ => false

/-- The two kinds of publishing contract. -/
inductive Edition where
  /-- By number of editions, with the copies of each. -/
  | byEdition (editions copies : Option Nat)
  /-- For a number of years, with the least number of copies of each edition. -/
  | forTerm (years : Nat) (leastCopies : Option Nat)
  deriving DecidableEq, Repr

/-- Whether the contract stands. [L:1941:633 art. 122] «conferisce all'editore il diritto di eseguire quel numero di edizioni che stima necessario durante il termine, che non puo' eccedere venti anni, e per
    il numero minimo di esemplari per edizione, che deve essere indicato nel contratto, a pena di nullita' del contratto medesimo» Reading adopted: the nullity sanctions the missing number of copies, next to
    which it stands, and not a term beyond twenty years, for which `beyondLimit`. -/
def Edition.verdict (w : Work) : Edition → Verdict
  | .byEdition _ _ => .stands
  | .forTerm _ none => .void
  | .forTerm y (some _) => if y ≤ 20 || w.freeOfTwentyYears then .stands else .beyondLimit

/-- Editions and copies that a contract by edition gives. If only one of the two numbers is missing the text does not say whether both are replaced: `none`. The editions must be made within twenty years from the
    delivery of the whole manuscript. [L:1941:633 art. 122] «conferisce all'editore il diritto di eseguire una o piu' edizioni entro vent'anni dalla consegna del manoscritto completo»
    [L:1941:633 art. 122] «Se mancano tali indicazioni si intende che il contratto ha per oggetto una sola edizione per il numero massimo di duemila esemplari.» -/
def editionsGiven (editions copies : Option Nat) : Option (Nat × Nat) :=
  match editions, copies with
  | some e, some c => some (e, c)
  | none, none => some (1, 2000)
  | _, _ => none

/-- FINDING: a publishing contract that says nothing of the number of copies is saved if it is by edition (one edition, at most 2000 copies) and void if it is for a term. -/
theorem copies_not_stated (w : Work) (years : Nat) :
    editionsGiven none none = some (1, 2000) ∧ (Edition.byEdition none none).verdict w = .stands ∧ (Edition.forTerm years none).verdict w = .void := ⟨rfl, rfl, rfl⟩

/-- What the contract is for. -/
inductive Purpose where
  | printing
  /-- Public performance. `dramaticoMusical`: opera and the like. -/
  | performance (dramaticoMusical : Bool)
  deriving DecidableEq, Repr

/-- Whether an agreed term, in months from the delivery of the final copy, stands. The clause that waives a term is void too.
    [L:1941:633 art. 127] «tale termine non puo' essere superiore a due anni, decorrenti dal giorno della effettiva consegna all'editore dell'esemplare completo e definitivo dell'opera»
    [L:1941:633 art. 127] «E' nullo ogni patto che contenga rinuncia alla fissazione di un termine o che contenga fissazione di un termine superiore al termine massimo sopra stabilito. Il termine di due anni non si
    applica alle opere collettive.» -/
def termClauseStands (collective : Bool) (months : Nat) : Bool := collective || decide (months ≤ 24)

/-- Last day to publish or perform. Without a valid clause: two years from the written request of the author, or five for the performance of works of drama with music; `none` without a request, and for collective works,
    to which the two years do not apply. The court can set a shorter term. A last day that is a holiday is moved as for any performance (`Core.civilExpiry`), unless agreed otherwise. Reading adopted: a void clause leaves the contract without a term, so that the rule for silence takes its place.
    [L:1941:633 art. 127] «In mancanza di termini contrattuali, la pubblicazione o la riproduzione dell'opera deve aver luogo non oltre due anni dalla richiesta scritta fattane all'editore.»
    [L:1941:633 art. 139] «si applicano le norme degli articoli 127 e 128, meno per quanto riguarda il termine fissato al secondo comma dell'art. 127 che viene elevato a cinque anni, quando si tratti di opere
    drammatico-musicali» -/
def publicationDeadline (p : Purpose) (collective : Bool) (agreedMonths : Option Nat) (delivered : Date) (requested : Option Date) : Option Date :=
  let inSilence := if collective then none else requested.map fun r => civilExpiry r (.years (match p with | .performance true => 5 | _ => 2))
  match agreedMonths with
  | some m => if termClauseStands collective m then some (civilExpiry delivered (.months m)) else inSilence
  | none => inSilence

/-- FINDING: for an opera, art. 139 raises to five years the term of the second paragraph of art. 127, which holds in silence, but not the greatest term that can be agreed, which is in the first. So a clause of three
    years is void as too long, and what takes its place, by the reading adopted in `publicationDeadline`, is a term of five years from the request. -/
theorem opera_term :
    termClauseStands false 36 = false ∧
    publicationDeadline (.performance true) false (some 36) ⟨2026, 2, 3⟩ (some ⟨2026, 2, 3⟩) = some ⟨2031, 2, 3⟩ ∧
    publicationDeadline (.performance true) false (some 24) ⟨2026, 2, 3⟩ (some ⟨2026, 2, 3⟩) = some ⟨2028, 2, 3⟩ := by decide

/-- Longest delay, in days, that the court can grant to a publisher who missed a term of so many days, when the author asks to end the contract. The article speaks of the term agreed and of that set by the court, not of the one that holds in silence.
    [L:1941:633 art. 128] «l'autore ha diritto di domandare la risoluzione del contratto. L'autorita' giudiziaria puo' accordare all'acquirente una dilazione, non superiore alla meta' del termine predetto»
    If the whole contract ends he owes damages: [L:1941:633 art. 128] «a meno che provi che la pubblicazione o riproduzione e' mancata malgrado la dovuta diligenza».
    A theatre that neglects the work after the first performances, through its fault: [L:1941:633 art. 140] «ha diritto di chiedere la risoluzione del contratto». -/
def longestDelay (termDays : Nat) : Nat := termDays / 2

/-- Whether a lump sum can take the place of a share of the price, in the rules on publishing. For drawings of industrial use `none`: whether they are works of figurative art is not said.
    [L:1941:633 art. 130] «Il compenso spettante all'autore e' costituito da una partecipazione, calcolata, salvo patto in contrario, in base ad una percentuale sul prezzo di copertina degli esemplari venduti.
    Tuttavia il compenso puo' essere rappresentato da una somma a stralcio per le edizioni di: dizionari, enciclopedie, antologie, ed altre opere in collaborazione; traduzioni, articoli di giornali o di riviste;
    discorsi o conferenze; opere scientifiche; lavori di cartografia; opere musicali o drammatico-musicali; opere delle arti figurative.» -/
def Work.lumpSumInPublishing : Work → Option Bool
  | .other => some false
  | .industrialDrawing => none
  | _ => some true

/-- FINDING: two rules of the same chapter are not fitted to each other. For a scientific book art. 130 lets the publisher pay a lump sum; art. 107, whose contrary pacts are void, admits one in a contract of today if
    the author's part is merely accessory and the costs of the calculation are out of proportion. Art. 107 leaves untouched the right to pay under other provisions, [L:1941:633 art. 107] «fatto salvo il diritto al compenso previsto da altre
    disposizioni di legge», but does not say whether art. 130 is one of them, and art. 118 submits the publishing contract to both: [L:1941:633 art. 118] «e' regolato, oltreche' dalle disposizioni contenute nei codici, dalle disposizioni generali di questo capo e dalle disposizioni particolari che seguono». -/
theorem lump_sum_collision : Work.lumpSumInPublishing .scientific = some true ∧
    lumpSumAdmitted false ⟨2026, 12, 29⟩ .denied .denied = some false ∧ lumpSumAdmitted false ⟨2021, 6, 6⟩ .denied .denied = some true := by decide

/-- Whether the publisher can pass his rights to another. `businessSold`: together with the business.
    [L:1941:633 art. 132] «L'editore non puo' trasferire ad altri, senza il consenso dell'autore, i diritti acquistati, salvo pattuizione contraria oppure nel caso di cessione dell'azienda. Tuttavia, in questo ultimo caso i
    diritti dell'editore cedente non possono essere trasferiti se vi sia pregiudizio alla reputazione o alla diffusione dell'opera.» `none` also if the business is sold, the work is harmed and the author
    had consented: whether the last sentence takes back his consent is not said. -/
def publisherMayTransfer (authorConsentsOrContractAllows businessSold : Bool) (harmsTheWork : Finding) : Option Bool :=
  if businessSold then
    match harmsTheWork with
    | .denied => some true
    | .established => if authorConsentsOrContractAllows then none else some false
    | .unassessed => none
  else some authorConsentsOrContractAllows

/-- Whether the contract is dissolved because no new edition was made, when several were foreseen. The author has a right to damages unless the publisher had good reasons.
    [L:1941:633 art. 124] «Se l'editore ha dichiarato di rinunciare ad una nuova edizione o se, avendo dichiarato di volere procedere ad una nuova edizione, non vi procede nel termine di due anni dalla notifica di detta
    dichiarazione, il contratto si intende risoluto.» -/
def dissolvedWithoutNewEdition (declaredNo : Bool) (declarationNotified day : Date) (madeOn : Option Date) : Bool :=
  let last := plainExpiry declarationNotified (.years 2)
  declaredNo || (decide (last < day) && !(madeOn.any fun d => decide (d ≤ last)))

/-- What the publisher can do with a work that death or inability left unfinished, when a notable part that stands by itself was delivered: choose between the end of the contract and paying in proportion for that part, unless
    the author, or the family of art. 23, does not want it published unfinished.
    [L:1941:633 art. 121] «l'editore ha la scelta di considerare risoluto il contratto, oppure di considerarlo compiuto per la parte consegnata, pagando un compenso proporzionato, salvo che l'autore abbia manifestato o
    manifesti la volonta' che l'opera non sia pubblicata se non compiuta interamente, o uguale volonta' sia manifestata dalle persone indicate nell'art. 23» -/
def publisherMayKeepPart (notablePartDelivered authorOrFamilyAgainst : Bool) : Bool := notablePartDelivered && !authorOrFamilyAgainst

/-- Whether the liquidation (once *fallimento*) of the publisher ends the contract: not by itself, but if within a year the liquidator neither goes on with the business nor gives it to another publisher.
    [L:1941:633 art. 135] «Il fallimento dell'editore non determina la risoluzione del contratto di edizione. Il contratto di edizione e' tuttavia risolto se il curatore, entro un anno dalla dichiarazione del fallimento, non
    continua l'esercizio dell'azienda editoriale o non la cede ad un altro editore nelle condizioni indicate nell'art. 132.» -/
def endedByLiquidation (opened day : Date) (continuedOrGivenWithinYear : Bool) : Bool :=
  decide (plainExpiry opened (.years 1) < day) && !continuedOrGivenWithinYear

end ItalianLaw.Business.Copyright
