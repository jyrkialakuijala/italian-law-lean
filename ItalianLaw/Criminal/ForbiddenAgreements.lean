import ItalianLaw.Core.Terms
import ItalianLaw.Core.OpenTexture

/-!
# Agreements that are a crime, and bets

The elements, not the penalties, of the crimes whose object is an agreement: corruption, traffic in influence, collusion in
public tenders, votes from the mafia, unlawful recruitment of labour, games of chance. Then what the Civil Code gives the
winner of a game or bet, and the ban on work for former public officials. Criminal Code (R.D. 1398/1930), artt. 318–322,
346-bis, 353, 353-bis, 416-ter, 603-bis, 718–723; Civil Code, artt. 1418, 1933–1935; D.Lgs. 165/2001, art. 53(16-ter).

That something is undue, who is a public official, or that somebody exploits a state of need, is an input. The articles on
crimes do not themselves say what the contract is worth: for that see `contractVoid`.

    COVERS RD:1930:1398 318-321, 322, 322-bis, 346-bis, 353, 353-bis, 416-ter, 603-bis, 718-723
    COVERS RD:1942:262 1933-1935
    COVERS DLGS:2001:165 53
    LEFT OUT RD:1930:1398 319-bis: aggravating circumstance; it only raises the penalty
    LEFT OUT RD:1930:1398 322-ter, 322-ter.1, 322-quater: confiscation and reparation, consequences of a sentence
    LEFT OUT RD:1930:1398 719, 722: aggravating circumstances, publication of the sentence and confiscation
    LEFT OUT DLGS:2001:165 53: only paragraph 16-ter is modelled; the others are on second jobs of serving employees
-/

namespace ItalianLaw.Criminal.ForbiddenAgreements

open ItalianLaw.Core

/-! ## Corruption -/

inductive Role where
  | publicOfficial
  /-- *Incaricato di un pubblico servizio*. -/
  | publicService
  | privatePerson
  deriving DecidableEq, Repr

/-- Persons of the Union, of international courts and bodies and of other States are put on the same footing. `role`: the function to
    which theirs corresponds. Not modelled: outside the Union receiving is a crime only if the financial interests of the Union
    are harmed, and there the two sides are treated apart.
    [RD:1930:1398 art. 322-bis] «Le persone indicate nel primo comma sono assimilate ai pubblici ufficiali, qualora esercitino funzioni
    corrispondenti, e agli incaricati di un pubblico servizio negli altri casi.» -/
def Role.isPublic : Role → Bool
  | .privatePerson => false
  | _ => true

/-- What the advantage is for. -/
inductive Purpose where
  /-- The exercise of the function or of the powers. -/
  | function
  /-- To omit or delay an act of the office, or for having done so. -/
  | omissionOrDelay
  /-- To do an act against the duties of the office, or for having done so. -/
  | actAgainstDuty
  | unrelated
  deriving DecidableEq, Repr

/-- How far the parties got. -/
inductive Stage where
  /-- Offered or promised by the private person, not accepted. -/
  | offeredOnly
  /-- Asked for by the official, not given or promised. -/
  | solicitedOnly
  /-- Given, or promised and accepted. -/
  | agreed
  deriving DecidableEq, Repr

structure Bribe where
  role : Role
  purpose : Purpose
  stage : Stage
  /-- Money or another advantage, for the official or for a third person. -/
  advantage : Bool
  /-- Not owed to the official. -/
  undue : Bool
  /-- To favour or harm a party in a civil, criminal or administrative trial. -/
  inTrial : Bool
  /-- The act or omission was already past when the advantage was offered. -/
  past : Bool
  deriving DecidableEq, Repr

inductive BribeCrime where
  | forFunction | againstDuty | inJudicialActs | incitement
  deriving DecidableEq, Repr

/-- The crime, if any.
    [RD:1930:1398 art. 318] «per l'esercizio delle sue funzioni o dei suoi poteri, indebitamente riceve, per se' o per un terzo, denaro
    o altra utilita' o ne accetta la promessa»
    [RD:1930:1398 art. 319] «per omettere o ritardare o per aver omesso o ritardato un atto del suo ufficio, ovvero per compiere o per
    aver compiuto un atto contrario ai doveri di ufficio, riceve, per se' o per un terzo, denaro od altra utilita', o ne accetta
    la promessa»
    [RD:1930:1398 art. 319-ter] «Se i fatti indicati negli articoli 318 e 319 sono commessi per favorire o danneggiare una parte in un
    processo civile, penale o amministrativo»
    [RD:1930:1398 art. 320] «Le disposizioni degli articoli 318 e 319 si applicano anche all'incaricato di un pubblico servizio.»
    [RD:1930:1398 art. 322] «Chiunque offre o promette denaro od altra utilita' non dovuti ad un pubblico ufficiale o ad un incaricato
    di un pubblico servizio», «qualora l'offerta o la promessa non sia accettata», «che sollecita una promessa o dazione di denaro
    o altra utilita'»
    `undue` is asked for only where the text asks for it: artt. 318 and 322 for the giver do, art. 319 and the request by the
    official do not. An offer, not accepted, for an omission or an act against duty that is already past
    is not named by the second paragraph of art. 322, «per indurre»; the result is then `none`, though a court might still find
    the first paragraph fulfilled. Reading adopted: art. 319-ter also reaches a person in charge of a public service, because art.
    320 extends to him the facts of artt. 318 and 319; the other reading is that it does not, since art. 320 does not name it. -/
def Bribe.crime (b : Bribe) : Option BribeCrime :=
  if !b.role.isPublic || !b.advantage || b.purpose = .unrelated then none
  else match b.stage with
    | .offeredOnly => if b.undue && !(b.past && b.purpose != .function) then some .incitement else none
    | .solicitedOnly => some .incitement
    | .agreed =>
        if b.purpose = .function && !b.undue then none
        else if b.inTrial then some .inJudicialActs
        else if b.purpose = .function then some .forFunction else some .againstDuty

/-- Both sides of an agreement are punished.
    [RD:1930:1398 art. 321] «si applicano anche a chi da o promette al pubblico ufficiale o all'incaricato di un pubblico servizio il
    denaro od altra utilita'» -/
def Bribe.bothSidesPunished (b : Bribe) : Bool := b.stage = .agreed && b.crime.isSome

/-- An act that breaks no duty is enough: paying an official for the mere exercise of the function is a crime, before or after. -/
theorem lawful_act_is_no_excuse (r : Role) (p : Bool) (h : r.isPublic = true) :
    (Bribe.crime ⟨r, .function, .agreed, true, true, false, p⟩) = some .forFunction := by simp [Bribe.crime, h]

/-- No agreement is needed: whatever stage it stops at, an undue advantage for something still to be done is punished under some title. -/
theorem every_stage_is_a_crime (r : Role) (p : Purpose) (s : Stage) (t : Bool) (h : r.isPublic = true)
    (hp : p ≠ .unrelated) : (Bribe.crime ⟨r, p, s, true, true, t, false⟩).isSome = true := by
  cases p <;> cases s <;> cases t <;> simp_all [Bribe.crime]

/-- Undue inducement: here the private person who yields is punished as well.
    [RD:1930:1398 art. 319-quater] «Salvo che il fatto costituisca piu' grave reato, il pubblico ufficiale o l'incaricato di pubblico
    servizio che, abusando della sua qualita' o dei suoi poteri, induce taluno a dare o a promettere indebitamente, a lui o a un
    terzo, denaro o altra utilita'», «Nei casi previsti dal primo comma, chi da' o promette denaro o altra utilita' e' punito» -/
def undueInducement (r : Role) (abuseOfPosition induced advantage graverCrime : Bool) : Bool :=
  r.isPublic && abuseOfPosition && induced && advantage && !graverCrime

/-! ## Traffic in influence -/

/-- An agreement with somebody who offers his connections with an official. -/
structure InfluenceDeal where
  /-- Existing relations with an official, used on purpose. -/
  usesRealRelations : Bool
  /-- Money or another economic advantage, undue, given or promised. -/
  undueEconomicAdvantage : Bool
  /-- To pay the official in relation to the function. -/
  toPayOfficial : Bool
  /-- To induce the official to an act against duty that is itself a crime and may give an undue advantage. -/
  toInduceCriminalAct : Bool
  /-- Participation in corruption under artt. 318, 319, 319-ter or 322-bis. -/
  alreadyCorruption : Bool
  deriving DecidableEq, Repr

/-- [RD:1930:1398 art. 346-bis] «fuori dei casi di concorso nei reati di cui agli articoli 318, 319 e 319-ter e nei reati di
    corruzione di cui all'articolo 322-bis, utilizzando intenzionalmente allo scopo relazioni esistenti con un pubblico ufficiale o
    un incaricato di un pubblico servizio», «indebitamente fa dare o promettere, a se' o ad altri, denaro o altra utilita'
    economica, per remunerare un pubblico ufficiale o un incaricato di un pubblico servizio», «ovvero per realizzare un'altra
    mediazione illecita», «la mediazione per indurre il pubblico ufficiale o l'incaricato di un pubblico servizio o uno degli altri
    soggetti di cui all'articolo 322-bis a compiere un atto contrario ai doveri d'ufficio costituente reato dal quale possa derivare
    un vantaggio indebito», «La stessa pena si applica a chi indebitamente da' o promette denaro o altra utilita' economica.» -/
def InfluenceDeal.crime (d : InfluenceDeal) : Bool :=
  !d.alreadyCorruption && d.usesRealRelations && d.undueEconomicAdvantage && (d.toPayOfficial || d.toInduceCriminalAct)

/-- FINDING: a paid mediation is outside this article, however improper, if nobody pays the official and the act asked for is not
    itself a crime; and so is one that rests on relations merely boasted of. -/
theorem outside_traffic (d : InfluenceDeal)
    (h : d.usesRealRelations = false ∨ (d.toPayOfficial = false ∧ d.toInduceCriminalAct = false)) : d.crime = false := by
  rcases h with h | ⟨h1, h2⟩
  · simp [InfluenceDeal.crime, h]
  · simp [InfluenceDeal.crime, h1, h2]

/-! ## Collusion in tenders -/

inductive Contest where
  /-- Public auction, or private tender on behalf of a public administration. -/
  | publicTender
  /-- Private tender for private persons, directed by a public official or by a person authorized by law. -/
  | privateDirectedByOfficial
  /-- The procedure that fixes the contents of the call or of an equivalent act. -/
  | preparationOfCall
  | purelyPrivate
  deriving DecidableEq, Repr

/-- Agreements among bidders, or between a bidder and somebody else, that disturb a contest.
    [RD:1930:1398 art. 353] «con violenza o minaccia, o con doni, promesse, collusioni o altri mezzi fraudolenti, impedisce o turba la
    gara nei pubblici incanti o nelle licitazioni private per conto di pubbliche Amministrazioni, ovvero ne allontana gli
    offerenti», «anche nel caso di licitazioni private per conto di privati, dirette da un pubblico ufficiale o da persona
    legalmente autorizzata»
    [RD:1930:1398 art. 353-bis] «Salvo che il fatto costituisca piu' grave reato», «turba il procedimento amministrativo diretto a stabilire
    il contenuto del bando o di altro atto equipollente al fine di condizionare le modalita' di scelta del contraente»
    `means`: gifts, promises, collusion, violence, threat or other fraud. `disturbs`: the contest is prevented or disturbed, or bidders
    are kept away. `aimsAtChoice` counts only for the preparation of the call. -/
def collusionCrime (c : Contest) (means disturbs aimsAtChoice : Bool) : Bool :=
  means && disturbs && match c with
    | .publicTender | .privateDirectedByOfficial => true
    | .preparationOfCall => aimsAtChoice
    | .purelyPrivate => false

/-! ## Votes from the mafia -/

/-- `byMembers`: the votes are to be procured by members of an association of art. 416-bis; `byItsMethods`: by the methods of its third
    paragraph.
    [RD:1930:1398 art. 416-ter] «accetta, direttamente o a mezzo di intermediari, la promessa di procurare voti da parte di soggetti
    appartenenti alle associazioni di cui all'articolo 416-bis o mediante le modalita' di cui al terzo comma dell'articolo 416-bis in
    cambio dell'erogazione o della promessa di erogazione di denaro o di qualunque altra utilita' o in cambio della disponibilita' a
    soddisfare gli interessi o le esigenze dell'associazione mafiosa», «La stessa pena si applica a chi promette» -/
def votesForFavours (promiseAccepted byMembers byItsMethods advantageOrPromise readyToServe : Bool) : Bool :=
  promiseAccepted && (byMembers || byItsMethods) && (advantageOrPromise || readyToServe)

/-- Neither payment nor any promise of money is needed: to be ready to serve the interests of the association is enough. -/
theorem readiness_is_enough : votesForFavours true true false false true = true := rfl

/-! ## Unlawful recruitment and exploitation of labour -/

/-- Signs of exploitation; one is enough. Pay and hours count only if the breach is repeated.
    [RD:1930:1398 art. 603-bis] «la sussistenza di una o piu' delle seguenti condizioni», «la reiterata corresponsione di retribuzioni in modo
    palesemente difforme dai contratti collettivi nazionali o territoriali stipulati dalle organizzazioni sindacali piu'
    rappresentative a livello nazionale, o comunque sproporzionato rispetto alla quantita' e qualita' del lavoro prestato», «la
    reiterata violazione della normativa relativa all'orario di lavoro, ai periodi di riposo, al riposo settimanale, all'aspettativa
    obbligatoria, alle ferie», «la sussistenza di violazioni delle norme in materia di sicurezza e igiene nei luoghi di lavoro», «la
    sottoposizione del lavoratore a condizioni di lavoro, a metodi di sorveglianza o a situazioni alloggiative degradanti» -/
structure LabourSigns where
  payRepeatedlyFarBelow : Bool
  hoursRepeatedlyBroken : Bool
  safetyBroken : Bool
  degradingConditions : Bool
  deriving DecidableEq, Repr

def LabourSigns.any (s : LabourSigns) : Bool :=
  s.payRepeatedlyFarBelow || s.hoursRepeatedlyBroken || s.safetyBroken || s.degradingConditions

/-- Whether somebody who recruits for others (`recruits`) or employs commits the crime; `none` while exploitation or profit from need
    is not assessed. The signs are only an index, so that the court still has to find the exploitation.
    [RD:1930:1398 art. 603-bis] «Salvo che il fatto costituisca piu' grave reato»
    [RD:1930:1398 art. 603-bis] «recluta manodopera allo scopo di destinarla al lavoro presso terzi in condizioni di sfruttamento,
    approfittando dello stato di bisogno dei lavoratori», «utilizza, assume o impiega manodopera, anche mediante l'attivita' di
    intermediazione di cui al numero 1), sottoponendo i lavoratori a condizioni di sfruttamento ed approfittando del loro stato di
    bisogno» -/
def exploitation (recruitsOrEmploys : Bool) (exploited profitsFromNeed : Finding) : Option Bool :=
  if !recruitsOrEmploys then some false
  else match exploited, profitsFromNeed with
    | .denied, _ | _, .denied => some false
    | .established, .established => some true
    | _, _ => none

/-- Violence or threat is not an element of the crime, it only raises the penalty; a state of need, instead, is indispensable. -/
theorem need_is_indispensable (r : Bool) (e : Finding) : exploitation r e .denied = some false := by
  cases r <;> cases e <;> rfl

/-! ## Games of chance -/

/-- [RD:1930:1398 art. 721] «sono giuochi di azzardo quelli nei quali ricorre il fine di lucro e la vincita o la perdita e'
    interamente o quasi interamente aleatoria» -/
def gameOfChance (forGain almostWhollyChance : Bool) : Bool := forGain && almostWhollyChance

/-- `publicPlace`: public, open to the public, or a private club of any kind. `atSea`: on board a cruise ship or a passenger ship of the
    international register, on the voyages for which the update notes set these rules aside.
    [RD:1930:1398 art. 718] «in un luogo pubblico o aperto al pubblico, o in circoli privati di qualunque specie, tiene un giuoco
    d'azzardo o lo agevola»; «non si applicano ai fatti commessi a bordo delle navi adibite a crociera durante il periodo di
    navigazione oltre lo Stretto di Gibilterra ed il Canale di Suez», «non si applicano ai fatti commessi a bordo delle navi
    passeggeri iscritte nel Registro internazionale, durante il periodo di navigazione al di la' del mare territoriale»
    [RD:1930:1398 art. 720] «senza esser concorso nella contravvenzione preveduta dall'articolo 718, e' colto mentre prende parte al giuoco
    di azzardo». So a player who is not caught in the act is not punished. -/
def gamingOffence (chance publicPlace atSea holdsOrHelps caughtPlaying : Bool) : Bool :=
  chance && publicPlace && !atSea && (holdsOrHelps || caughtPlaying)

/-- Other games that the authority has forbidden, in a room licensed for games.
    [RD:1930:1398 art. 723] «essendo autorizzato a tenere sale da giuoco o da bigliardo, tollera che vi si facciano giuochi non d'azzardo, ma
    tuttavia vietati dall'Autorita'» -/
def forbiddenGameTolerated (licensedRoom chance forbiddenByAuthority : Bool) : Bool :=
  licensedRoom && !chance && forbiddenByAuthority

/-! ## Debts from games and bets -/

inductive Bet where
  | ordinary
  /-- Games that train in the use of arms, races of every kind and other sports, for outsiders who bet on them too. -/
  | sport
  | authorizedLottery
  deriving DecidableEq, Repr

/-- What the winner can get in court; `none` while a stake on a sport is not yet judged to be excessive or not.
    [RD:1942:262 art. 1933] «Non compete azione per il pagamento di un debito di giuoco o di scommessa, anche se si tratta di giuoco o di
    scommessa non proibiti.»
    [RD:1942:262 art. 1934] «Sono eccettuati dalla norma del primo comma dell'articolo precedente, anche rispetto alle persone che non vi
    prendono parte, i giuochi che addestrano al maneggio delle armi, le corse di ogni specie e ogni altra competizione sportiva.
    Tuttavia il giudice puo' rigettare o ridurre la domanda, qualora ritenga la posta eccessiva.»
    [RD:1942:262 art. 1935] «Le lotterie danno luogo ad azione in giudizio, qualora siano state legalmente autorizzate.»
    `reduced`: what a court leaves of an excessive stake, 0 if it rejects the claim. -/
def recoverable (b : Bet) (stake : Nat) (excessive : Finding) (reduced : Nat) : Option Nat :=
  match b with
  | .ordinary => some 0
  | .authorizedLottery => some stake
  | .sport => excessive.decide (min stake reduced) stake

/-- Whether the loser can have back what was paid. Reading adopted: fraud and payment before the end of the game each open the claim,
    since both are conditions of the rule that bars it.
    [RD:1942:262 art. 1933] «Il perdente tuttavia non puo' ripetere quanto abbia spontaneamente pagato dopo l'esito di un giuoco o di una
    scommessa in cui non vi sia stata alcuna frode. La ripetizione e' ammessa in ogni caso se il perdente e' un incapace.» -/
def loserMayReclaim (spontaneous afterOutcome fraud incapable : Bool) : Bool :=
  incapable || !spontaneous || !afterOutcome || fraud

/-- The debt from an ordinary bet lies between a valid one and nothing: the winner cannot claim it, and the capable loser who paid it
    freely and without fraud cannot have it back. -/
theorem neither_claim_nor_return (stake : Nat) (f : Finding) (r : Nat) :
    recoverable .ordinary stake f r = some 0 ∧ loserMayReclaim true true false false = false := ⟨rfl, rfl⟩

/-- Whatever the kind of bet and the view of the court, the winner never gets more than the stake. -/
theorem court_never_gives_more_than_stake (b : Bet) (stake : Nat) (f : Finding) (r x : Nat)
    (h : recoverable b stake f r = some x) : x ≤ stake := by
  cases b <;> cases f <;> simp [recoverable, Finding.decide] at h <;> omega

/-! ## Work for former public officials -/

/-- A contract or appointment given to somebody who has left the public service. -/
structure Revolving where
  /-- Held powers of decision or negotiation for a public administration in the last three years of service. -/
  powersInLastThreeYears : Bool
  /-- The private body was addressed by the activity carried out through those powers. -/
  addressedByThem : Bool
  leftService : Date
  /-- First day of the work or of the professional activity. -/
  workFrom : Date
  /-- Signed before L. 190/2012 came into force. -/
  signedBeforeRule : Bool

/-- Whether the contract is void; the fees received must then be given back and the private body may not contract with public
    administrations for three years.
    [DLGS:2001:165 art. 53] «I dipendenti che, negli ultimi tre anni di servizio, hanno esercitato poteri autoritativi o negoziali per conto
    delle pubbliche amministrazioni di cui all'articolo 1, comma 2, non possono svolgere, nei tre anni successivi alla cessazione del
    rapporto di pubblico impiego, attivita' lavorativa o professionale presso i soggetti privati destinatari dell'attivita' della
    pubblica amministrazione svolta attraverso i medesimi poteri. I contratti conclusi e gli incarichi conferiti in violazione di
    quanto previsto dal presente comma sono nulli ed e' fatto divieto ai soggetti privati che li hanno conclusi o conferiti di
    contrattare con le pubbliche amministrazioni per i successivi tre anni con obbligo di restituzione dei compensi eventualmente
    percepiti e accertati ad essi riferiti.»
    [DLGS:2001:165 art. 53] «non si applicano ai contratti gia' sottoscritti alla data di entrata in vigore della presente legge» -/
def Revolving.void (r : Revolving) : Bool :=
  r.powersInLastThreeYears && r.addressedByThem && !r.signedBeforeRule &&
    decide (r.workFrom ≤ (Span.years 3).lastDay r.leftService)

/-- Until when the private body is shut out, from the day of the void contract. The text does not name the day from which the three years
    run; reading adopted: from the contract, not from its declaration as void. -/
def excludedUntil (contract : Date) : Date := (Span.years 3).lastDay contract

/-- A day decides: work that begins on the last day of the third year is forbidden, on the next day free. -/
theorem last_day_of_three_years :
    Revolving.void ⟨true, true, ⟨2024, 3, 31⟩, ⟨2027, 3, 31⟩, false⟩ = true ∧
    Revolving.void ⟨true, true, ⟨2024, 3, 31⟩, ⟨2027, 4, 1⟩, false⟩ = false := by decide

/-! ## What the contract is worth -/

/-- Whether a contract against a mandatory rule is void. That a rule of the Criminal Code is mandatory for this purpose, and that the
    contract itself (not only the conduct of a party) is against it, is for the court.
    [RD:1942:262 art. 1418] «Il contratto e' nullo quando e' contrario a norme imperative, salvo che la legge disponga diversamente.» -/
def contractVoid (againstMandatoryRule : Finding) (lawProvidesOtherwise : Bool) : Option Bool :=
  if lawProvidesOtherwise then some false else againstMandatoryRule.decide true false

end ItalianLaw.Criminal.ForbiddenAgreements
