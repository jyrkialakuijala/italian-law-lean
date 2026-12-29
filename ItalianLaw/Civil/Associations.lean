import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Civil.Breach

/-!
# Associations, foundations and committees

Form and contents of the deed, recognition as a legal person, majorities, withdrawal and exclusion of members, liability
for debts, and what happens to the assets at the end.

    COVERS RD:1942:262 14-42
    COVERS DPR:2000:361 1-11
    LEFT OUT RD:1942:262 22: who resolves on and brings the actions against the directors
    LEFT OUT RD:1942:262 25, 26: control of the authority over foundations and joint management; no clause is decided
    LEFT OUT RD:1942:262 30: refers to the implementing rules for the liquidation
    LEFT OUT RD:1942:262 35: penalty for registrations not asked for
    LEFT OUT DPR:2000:361 3, 4: how the register is kept and what is entered in it
    LEFT OUT DPR:2000:361 5, 7, 10: which office is competent, and transition
    LEFT OUT DPR:2000:361 6: how the extinction is ascertained and notified
    LEFT OUT DPR:2000:361 8, 11: references to repealed rules and list of repeals
    LEFT OUT DPR:2000:361 9: only names the bodies with rules of their own, such as those of the Church

Special law. A body entered in the register of the third sector follows D.Lgs. 117/2017 first: contents of the deed,
least assets, votes, organs and devolution are in `Public/ThirdSector.lean`, and the answers below hold for it only where
that code is silent. A contribution of land needs a writing whatever the body is: `Civil/ContractForm.lean`.
-/

namespace ItalianLaw.Civil.Associations

open ItalianLaw.Core

inductive Kind where
  | association | foundation
  deriving DecidableEq, Repr

/-! ## Form and contents of the deed -/

inductive Deed where
  | publicDeed
  | will
  /-- Private writing, with or without authenticated signatures, or no writing. -/
  | other
  deriving DecidableEq, Repr

/-- Whether the deed has the form that art. 14 asks for.
    [RD:1942:262 art. 14] «Le associazioni e le fondazioni devono essere costituite con atto pubblico. La fondazione
    puo' essere disposta anche con testamento.» The article does not say what follows if the form is missing.
    Reading adopted: it is about associations that want recognition, because artt. 36-38 give rules for associations
    not recognised and name no form. The other reading, by the bare word «associazioni», would ask all for a public
    deed. -/
def formMet : Kind → Deed → Bool
  | _, .publicDeed => true
  | .foundation, .will => true
  | _, _ => false

/-- A will can found a foundation and never an association. -/
theorem will_only_for_foundations (k : Kind) : formMet k .will = true ↔ k = .foundation := by
  cases k <;> simp [formMet]

inductive Item where
  | name | purpose | assets | seat | organisation
  /-- Rights and duties of the members. -/
  | memberRights
  | admission
  /-- Criteria and manner of paying out the income. -/
  | payout
  deriving DecidableEq, Repr

/-- What deed and statute have to contain. Rules on the end of the body and on its assets are optional.
    [RD:1942:262 art. 16] «L'atto costitutivo e lo statuto devono contenere la denominazione dell'ente, l'indicazione
    dello scopo, del patrimonio e della sede, nonche' le norme sull'ordinamento e sull'amministrazione. Devono anche
    determinare, quando trattasi di associazioni, i diritti e gli obblighi degli associati e le condizioni della loro
    ammissione; e, quando trattasi di fondazioni, i criteri e le modalita' di erogazione delle rendite.»
    [RD:1942:262 art. 16] «possono inoltre contenere le norme relative alla estinzione dell'ente e alla devoluzione del
    patrimonio, e, per le fondazioni, anche quelle relative alla loro trasformazione» -/
def required : Kind → List Item
  | .association => [.name, .purpose, .assets, .seat, .organisation, .memberRights, .admission]
  | .foundation => [.name, .purpose, .assets, .seat, .organisation, .payout]

def missing (k : Kind) (stated : List Item) : List Item := (required k).filter (!stated.contains ·)

/-- Nothing is missing exactly if every required item is stated. -/
theorem missing_nil_iff (k : Kind) (stated : List Item) :
    missing k stated = [] ↔ ∀ i ∈ required k, i ∈ stated := by
  simp [missing, List.filter_eq_nil_iff]

/-- The deed of an association does not serve for a foundation: the criteria of payment are missing. -/
theorem association_deed_is_not_a_foundation :
    missing .foundation (required .association) = [.payout] := by decide

/-- Whether the act of foundation can still be revoked, and by whom: by the founder, never by his heirs.
    [RD:1942:262 art. 15] «L'atto di fondazione puo' essere revocato dal fondatore fino a quando non sia intervenuto il
    riconoscimento ovvero il fondatore non abbia fatto iniziare l'attivita' dell'opera da lui disposta. La facolta' di
    revoca non si trasmette agli eredi.»
    Reading adopted: either event ends the power (the two facts are joined by «ovvero»); the other reading would let it
    last until both have happened. -/
def revocable (byFounder recognised activityStartedByFounder : Bool) : Bool :=
  byFounder && !recognised && !activityStartedByFounder

/-! ## Recognition -/

/-- Conditions of recognition, all of them needed. The text names no sum: whether the assets are adequate is assessed.
    [DPR:2000:361 art. 1] «Ai fini del riconoscimento e' necessario che siano state soddisfatte le condizioni previste da
    norme di legge o di regolamento per la costituzione dell'ente, che lo scopo sia possibile e lecito e che il
    patrimonio risulti adeguato alla realizzazione dello scopo.» -/
def recognitionConditions (constitution purposePossibleAndLawful assetsAdequate : Finding) : Option Bool :=
  Breach.conjunction [constitution, purposePossibleAndLawful, assetsAdequate]

/-- An assessment of the assets that has not been made leaves the question open, unless something else is missing. -/
theorem adequacy_not_assessed :
    recognitionConditions .established .established .unassessed = none ∧
    recognitionConditions .denied .established .unassessed = some false := by decide

/-- When the body is a legal person: on registration only.
    [DPR:2000:361 art. 1] «Salvo quanto previsto dagli articoli 7 e 9, le associazioni, le fondazioni e le altre
    istituzioni di carattere privato acquistano la personalita' giuridica mediante il riconoscimento determinato
    dall'iscrizione nel registro delle persone giuridiche, istituito presso le prefetture.» (Art. 7: the register of
    the region. Art. 9: bodies of the Church and other special rules. Third sector: art. 22 of D.Lgs. 117/2017.) -/
def legalPersonFrom (registered : Option Date) : Option Date := registered

/-- Last day for the prefect to register, or to send the reasons against it.
    [DPR:2000:361 art. 1] «Entro il termine di centoventi giorni dalla data di presentazione della domanda il prefetto
    provvede all'iscrizione.» -/
def prefectDecidesBy (filed : Date) : Date := plainExpiry filed (.days 120)

/-- Last day after which silence is a refusal, once the reasons against registration were communicated.
    [DPR:2000:361 art. 1] «ne da' motivata comunicazione ai richiedenti, i quali, nei successivi trenta giorni, possono
    presentare memorie e documenti. Se, nell'ulteriore termine di trenta giorni, il prefetto non comunica ai richiedenti
    il motivato diniego ovvero non provvede all'iscrizione, questa si intende negata.»
    If nothing at all was communicated (`none`), the article does not say what the silence means. -/
def silenceRefusesAfter (reasonsCommunicated : Option Date) : Option Date :=
  reasonsCommunicated.map fun d => plainExpiry (plainExpiry d (.days 30)) (.days 30)

/-- Refusal by silence presupposes that the prefect has written once. -/
theorem no_letter_no_refusal (d : Option Date) : silenceRefusesAfter d = none ↔ d = none := by
  cases d <;> simp [silenceRefusesAfter]

/-- Whether a change of deed or statute needs approval in the same way as the recognition. (Recognised bodies.)
    [DPR:2000:361 art. 2] «Le modificazioni dello statuto e dell'atto costitutivo sono approvate con le modalita' e nei
    termini previsti per l'acquisto della personalita' giuridica dall'articolo 1, salvo i casi di riconoscimento della
    personalita' giuridica per atto legislativo.» -/
def changeNeedsApproval (recognisedByStatute : Bool) : Bool := !recognisedByStatute

/-- Whether a limit on the power to represent the body can be held against a third party. The register is now that of
    D.P.R. 361/2000.
    [RD:1942:262 art. 19] «Le limitazioni del potere di rappresentanza, che non risultano dal registro indicato nell'art.
    33, non possono essere opposte ai terzi, salvo che si provi che essi ne erano a conoscenza.»
    [DPR:2000:361 art. 8] «I richiami a norme abrogate dal presente regolamento contenuti nel codice civile e nelle leggi
    speciali s'intendono riferiti alle corrispondenti disposizioni del regolamento medesimo.» -/
def limitOpposable (inRegister thirdPartyKnew : Bool) : Bool := inRegister || thirdPartyKnew

/-- Whether a director is exempt from liability towards the body for an act that caused damage.
    [RD:1942:262 art. 18] «E' pero' esente da responsabilita' quello degli amministratori il quale non abbia partecipato
    all'atto che ha causato il danno, salvo il caso in cui, essendo a cognizione che l'atto si stava per compiere, egli non
    abbia fatto constare del proprio dissenso.» -/
def directorExempt (tookPart knewBeforehand dissentRecorded : Bool) : Bool :=
  !tookPart && (!knewBeforehand || dissentRecorded)

/-! ## The meeting of a recognised association

For an association not recognised the agreements of the members decide (`rulesOf` below). -/

/-- Whether the directors have to call the meeting.
    [RD:1942:262 art. 20] «L'assemblea delle associazioni deve essere convocata dagli amministratori una volta l'anno per
    l'approvazione del bilancio. L'assemblea deve essere inoltre convocata quando se ne ravvisa la necessita' o quando ne
    e' fatta richiesta motivata da almeno un decimo degli associati.» -/
def mustCall (yearlyAccountsDue necessary reasoned : Bool) (requesting members : Nat) : Bool :=
  yearlyAccountsDue || necessary || (reasoned && decide (members ≤ 10 * requesting))

/-- Counts of a meeting; `against` and abstentions are part of those present. -/
structure Vote where
  members : Nat
  present : Nat
  inFavour : Nat
  against : Nat
  deriving DecidableEq, Repr

inductive Call where
  | first | second
  deriving DecidableEq, Repr

/-- Whether an ordinary resolution is adopted.
    [RD:1942:262 art. 21] «Le deliberazioni dell'assemblea sono prese a maggioranza di voti e con la presenza di almeno la
    meta' degli associati. In seconda convocazione la deliberazione e' valida qualunque sia il numero degli intervenuti.»
    «maggioranza di voti» does not say whether those who abstain are counted. With more than half of all present the
    majority is there, with no more votes for than against it is not; in between `none`. -/
def ordinaryAdopted (call : Call) (v : Vote) : Option Bool :=
  if call = .first ∧ 2 * v.present < v.members then some false
  else if v.present < 2 * v.inFavour then some true
  else if v.inFavour ≤ v.against then some false
  else none

/-- Who has no vote. [RD:1942:262 art. 21] «Nelle deliberazioni di approvazione del bilancio e in quelle che riguardano la
    loro responsabilita' gli amministratori non hanno voto.» -/
def hasVote (director onAccounts onDirectorsLiability : Bool) : Bool :=
  !(director && (onAccounts || onDirectorsLiability))

/-- Whether a change of deed or statute is adopted. `ownRule`: the result under a rule of deed or statute, if they have one.
    [RD:1942:262 art. 21] «Per modificare l'atto costitutivo e lo statuto, se in essi non e' altrimenti disposto, occorrono
    la presenza di almeno tre quarti degli associati e il voto favorevole della maggioranza dei presenti.»
    `none`: on second call with fewer than three quarters present. The words on the second call («qualunque sia il numero
    degli intervenuti») stand before this sentence, which has a quorum of its own; the text does not say which prevails. -/
def amendmentAdopted (ownRule : Option Bool) (call : Call) (v : Vote) : Option Bool :=
  match ownRule with
  | some r => some r
  | none =>
    if v.present < 2 * v.inFavour then
      if 3 * v.members ≤ 4 * v.present then some true
      else if call = .first then some false else none
    else some false

/-- Whether the resolution to dissolve the association and give away its assets is adopted.
    [RD:1942:262 art. 21] «Per deliberare lo scioglimento dell'associazione e la devoluzione del patrimonio occorre il voto
    favorevole di almeno tre quarti degli associati.» The members count, not those present, so the call makes no
    difference. The words «se in essi non e' altrimenti disposto» stand only in the sentence on amendments; what a
    clause with another majority is worth here is not said. -/
def dissolutionAdopted (v : Vote) : Bool := decide (3 * v.members ≤ 4 * v.inFavour)

/-- Whoever can dissolve the association can also change its statute (an association with members, votes not more than
    those present). -/
theorem dissolution_implies_amendment (call : Call) (v : Vote) (some_ : 0 < v.members)
    (votes : v.inFavour ≤ v.present) (all : v.present ≤ v.members) (h : dissolutionAdopted v = true) :
    amendmentAdopted none call v = some true := by
  have h := of_decide_eq_true h
  unfold amendmentAdopted
  have a : v.present < 2 * v.inFavour := by omega
  have b : 3 * v.members ≤ 4 * v.present := by omega
  simp [a, b]

/-- Not the other way round: of 100 members 75 come and 38 vote for. That changes the statute and does not dissolve. -/
theorem amendment_with_38_of_100 :
    amendmentAdopted none .first ⟨100, 75, 38, 37⟩ = some true ∧ dissolutionAdopted ⟨100, 75, 38, 37⟩ = false := by
  decide

inductive Claimant where
  | organ | member | publicProsecutor | other
  deriving DecidableEq, Repr

/-- Whether a resolution can be annulled on the claim of `who`. The article sets no time limit.
    [RD:1942:262 art. 23] «Le deliberazioni dell'assemblea contrarie alla legge, all'atto costitutivo o allo statuto
    possono essere annullate su istanza degli organi dell'ente, di qualunque associato o del pubblico ministero.» -/
def annullable (contraryToLawOrStatute : Finding) (who : Claimant) : Option Bool :=
  if who = .other then some false else contraryToLawOrStatute.decide true false

/-- Whether the annulment touches rights of a third party. [RD:1942:262 art. 23] «L'annullamento della deliberazione non
    pregiudica i diritti acquistati dai terzi di buona fede in base ad atti compiuti in esecuzione della deliberazione
    medesima.» -/
def rightSurvivesAnnulment (goodFaith byActInExecution : Bool) : Bool := goodFaith && byActInExecution

/-! ## Members who leave a recognised association -/

/-- Whether membership can be passed on.
    [RD:1942:262 art. 24] «La qualita' di associato non e' trasmissibile, salvo che la trasmissione sia consentita
    dall'atto costitutivo o dallo statuto.» -/
def membershipTransferable (allowedByDeedOrStatute : Bool) : Bool := allowedByDeedOrStatute

/-- Whether the member can withdraw without a reason. A clause that takes this away from someone who did not bind himself
    for a definite time does not stand.
    [RD:1942:262 art. 24] «L'associato puo' sempre recedere dall'associazione se non ha assunto l'obbligo di farne parte
    per un tempo determinato.» Whether a member bound for a time may leave for a grave reason is not said. -/
def freeWithdrawal (boundForDefiniteTime : Bool) : Bool := !boundForDefiniteTime

/-- Day on which the withdrawal has effect; `yearEnd` is the last day of the current year.
    [RD:1942:262 art. 24] «La dichiarazione di recesso deve essere comunicata per iscritto agli amministratori e ha
    effetto con lo scadere dell'anno in corso, purche' sia fatta almeno tre mesi prima.»
    `none`: not written, or later than three months before. The article does not say that a late declaration has effect
    at the end of the next year, nor that it is lost. -/
def withdrawalEffect (written : Bool) (declared yearEnd : Date) : Option Date :=
  if written && decide ((plainExpiry declared (.months 3)).toEpochDays ≤ yearEnd.toEpochDays) then some yearEnd else none

/-- 30 September is in time for 31 December, 1 October is not. -/
theorem last_day_to_withdraw :
    withdrawalEffect true ⟨2027, 9, 30⟩ ⟨2027, 12, 31⟩ = some ⟨2027, 12, 31⟩ ∧
    withdrawalEffect true ⟨2027, 10, 1⟩ ⟨2027, 12, 31⟩ = none := by decide

/-- Whether the exclusion of a member holds. A clause that allows it without grave reasons is not enough. `none` also if another
    organ than the meeting resolved: the article speaks only of the meeting.
    [RD:1942:262 art. 24] «L'esclusione d'un associato non puo' essere deliberata dall'assemblea che per gravi motivi» -/
def exclusionHolds (resolvedByMeeting : Bool) (graveReasons : Finding) : Option Bool :=
  if resolvedByMeeting then graveReasons.decide true false else none

/-- Last day for the excluded member to go to court. [RD:1942:262 art. 24] «l'associato puo' ricorrere all'autorita'
    giudiziaria entro sei mesi dal giorno in cui gli e' stata notificata la deliberazione» -/
def challengeExclusionBy (notified : Date) : Date := plainExpiry notified (.months 6)

inductive Status where
  | recognised | unrecognised
  deriving DecidableEq, Repr

/-- Whether a member who leaves can ask for his contributions or for a part of the assets. `promised`: statute or
    agreements grant it; the articles do not say whether such a promise is good.
    [RD:1942:262 art. 24] «non possono ripetere i contributi versati, ne' hanno alcun diritto sul patrimonio
    dell'associazione»
    [RD:1942:262 art. 37] «Finche' questa dura, i singoli associati non possono chiedere la divisione del fondo comune, ne'
    pretenderne la quota in caso di recesso.» For an association not recognised this is about its fund while it lasts;
    `none` after its end. -/
def leaverHasClaim (s : Status) (lasts promised : Bool) : Option Bool :=
  if promised then none
  else match s with
    | .recognised => some false
    | .unrecognised => if lasts then some false else none

/-- While the association lasts and nothing is promised, recognition makes no difference for the member who leaves. -/
theorem leaving_empty_handed (s : Status) : leaverHasClaim s true false = some false := by cases s <;> rfl

/-! ## Associations not recognised -/

/-- Who orders the inner life of an association: the answer of the Code for a recognised one, the agreement of the members
    for one that is not; `none` if those agreements are silent, since the articles do not say whether artt. 20-24
    then apply.
    [RD:1942:262 art. 36] «L'ordinamento interno e l'amministrazione delle associazioni non riconosciute come persone
    giuridiche sono regolati dagli accordi degli associati.» -/
def rulesOf {α : Type} (s : Status) (code agreed : Option α) : Option α :=
  match s with
  | .recognised => code
  | .unrecognised => agreed

inductive Debtor where
  | commonFund
  /-- Whoever acted in the name and on behalf of the association, member or not. -/
  | whoActed
  /-- A member who did not act. -/
  | otherMember
  deriving DecidableEq, Repr

/-- Who answers for an obligation taken on by those who represent an association that is not recognised.
    [RD:1942:262 art. 38] «i terzi possono far valere i loro diritti sul fondo comune. Delle obbligazioni stesse rispondono
    anche personalmente e solidalmente le persone che hanno agito in nome e per conto dell'associazione.» The article
    names nobody else. -/
def answersForDebts : Debtor → Bool
  | .commonFund | .whoActed => true
  | .otherMember => false

/-! ## Committees -/

inductive CommitteeRole where
  | organiser | fundManager | component | subscriber
  deriving DecidableEq, Repr

/-- Who answers personally and jointly for the obligations taken on by a committee.
    [RD:1942:262 art. 41] «Qualora il comitato non abbia ottenuto la personalita' giuridica, i suoi componenti rispondono
    personalmente e solidalmente delle obbligazioni assunte. I sottoscrittori sono tenuti soltanto a effettuare le
    oblazioni promesse.»
    [RD:1942:262 art. 39] «sono regolati dalle disposizioni seguenti, salvo quanto e' stabilito nelle leggi speciali»
    `none`: organisers and managers of the funds who are not components (the text speaks only of the funds for them),
    and components of a committee with legal personality. -/
def committeeDebts (legalPerson : Bool) : CommitteeRole → Option Bool
  | .component => if legalPerson then none else some true
  | .subscriber => some false
  | .organiser | .fundManager => none

/-- Who answers personally and jointly for keeping the funds and using them for the purpose announced.
    [RD:1942:262 art. 40] «Gli organizzatori e coloro che assumono la gestione dei fondi raccolti sono responsabili
    personalmente e solidalmente della conservazione dei fondi e della loro destinazione allo scopo annunziato.» -/
def answersForFunds : CommitteeRole → Bool
  | .organiser | .fundManager => true
  | .component | .subscriber => false

/-- In an association that is not recognised a member who did not act does not answer; in a committee without personality
    every component does. -/
theorem committee_is_stricter :
    answersForDebts .otherMember = false ∧ committeeDebts false .component = some true := ⟨rfl, rfl⟩

inductive Decider where
  /-- The rule agreed: deed, statute or act of constitution. -/
  | ownRule
  | dissolvingMeeting
  | authority
  deriving DecidableEq, Repr

/-- Who decides what is done with funds of a committee that are too small, useless or left over.
    [RD:1942:262 art. 42] «l'autorita' governativa stabilisce la devoluzione dei beni, se questa non e' stata disciplinata
    al momento della costituzione» -/
def committeeFunds (settledAtConstitution : Bool) : Decider :=
  if settledAtConstitution then .ownRule else .authority

/-! ## The end of the body -/

/-- Whether a recognised body is extinguished. A foundation cannot end for want of members.
    [RD:1942:262 art. 27] «Oltre che per le cause previste nell'atto costitutivo e nello statuto, la persona giuridica si
    estingue quando lo scopo e' stato raggiunto o e' divenuto impossibile. Le associazioni si estinguono inoltre quando
    tutti gli associati sono venuti a mancare.» -/
def extinguished (k : Kind) (causeInStatute purposeReached purposeImpossible noMemberLeft : Bool) : Bool :=
  causeInStatute || purposeReached || purposeImpossible || (k == .association && noMemberLeft)

/-- Whether the authority may transform a foundation instead of declaring it extinguished.
    [RD:1942:262 art. 28] «Quando lo scopo e' esaurito o divenuto impossibile o di scarsa utilita', o il patrimonio e'
    divenuto insufficiente, l'autorita' governativa, anziche' dichiarare estinta la fondazione, puo' provvedere alla sua
    trasformazione»
    [RD:1942:262 art. 28] «La trasformazione non e' ammessa quando i fatti che vi darebbero luogo sono considerati
    nell'atto di fondazione come causa di estinzione della persona giuridica e di devoluzione dei beni a terze persone.»
    [RD:1942:262 art. 28] «Le disposizioni del primo comma di questo articolo e dell'art. 26 non si applicano alle
    fondazioni destinate a vantaggio soltanto di una o piu' famiglie determinate.» -/
def authorityMayTransform (groundOfArt28 deedMakesItAnEndWithDevolution onlyForFamilies : Bool) : Bool :=
  groundOfArt28 && !deedMakesItAnEndWithDevolution && !onlyForFamilies

/-- A founder can shut out the transformation by a clause that ends the foundation and gives the assets to others. -/
theorem clause_bars_transformation (g f : Bool) : authorityMayTransform g true f = false := by
  cases g <;> rfl

/-- Whether directors answer personally and jointly for a new operation: from the moment the measure was communicated to
    them, or the meeting resolved.
    [RD:1942:262 art. 29] «Gli amministratori non possono compiere nuove operazioni, appena e' stato loro comunicato il
    provvedimento che dichiara l'estinzione della persona giuridica», «o appena e' stata adottata dall'assemblea la
    deliberazione di scioglimento dell'associazione medesima. Qualora trasgrediscano a questo divieto, assumono
    responsabilita' personale e solidale.» -/
def personallyLiableForNew (measureCommunicated meetingDissolved : Bool) : Bool := measureCommunicated || meetingDissolved

/-- Who decides on what is left after the liquidation of a legal person.
    [RD:1942:262 art. 31] «sono devoluti in conformita' dell'atto costitutivo o dello statuto. Qualora questi non
    dispongano, se trattasi di fondazione, provvede l'autorita' governativa, attribuendo i beni ad altri enti che hanno
    fini analoghi; se trattasi di associazione, si osservano le deliberazioni dell'assemblea che ha stabilito lo
    scioglimento e, quando anche queste mancano, provvede nello stesso modo l'autorita' governativa.»
    Not for the third sector (art. 9 of D.Lgs. 117/2017). Goods given for another particular purpose go by art. 32. -/
def devolution (k : Kind) (statuteProvides meetingProvides : Bool) : Decider :=
  if statuteProvides then .ownRule
  else match k with
    | .association => if meetingProvides then .dissolvingMeeting else .authority
    | .foundation => .authority

/-- The authority decides for an association only if both statute and meeting are silent. -/
theorem authority_comes_last (s m : Bool) :
    devolution .association s m = .authority ↔ s = false ∧ m = false := by
  cases s <;> cases m <;> decide

/-- Goods given to the body for a purpose other than its own do not follow the statute.
    [RD:1942:262 art. 32] «Nel caso di trasformazione o di scioglimento di un ente, al quale sono stati donati o lasciati
    beni con destinazione a scopo diverso da quello proprio dell'ente, l'autorita' governativa devolve tali beni, con lo
    stesso onere, ad altre persone giuridiche che hanno fini analoghi.» -/
def devolutionOf (givenForAnotherPurpose : Bool) (k : Kind) (statuteProvides meetingProvides : Bool) : Decider :=
  if givenForAnotherPurpose then .authority else devolution k statuteProvides meetingProvides

/-- What a creditor who kept silent during the liquidation can ask of one who received `received` of the `distributed`
    assets, in whole cents rounded down.
    [RD:1942:262 art. 31] «possono chiedere il pagamento a coloro ai quali i beni sono stati devoluti, entro l'anno dalla
    chiusura della liquidazione, in proporzione e nei limiti di cio' che hanno ricevuto» -/
def lateCreditorClaim (credit received distributed : NatCents) : NatCents :=
  min received (credit * received / distributed)

def lateCreditorBy (liquidationClosed : Date) : Date := plainExpiry liquidationClosed (.years 1)

theorem late_claim_within_received (c r d : NatCents) : lateCreditorClaim c r d ≤ r := Nat.min_le_left _ _

/-- Two recipients together never pay more than the credit. -/
theorem late_claims_within_credit (c r₁ r₂ : NatCents) :
    lateCreditorClaim c r₁ (r₁ + r₂) + lateCreditorClaim c r₂ (r₁ + r₂) ≤ c := by
  unfold lateCreditorClaim
  refine Nat.le_trans (Nat.add_le_add (Nat.min_le_right _ _) (Nat.min_le_right _ _)) ?_
  rcases Nat.eq_zero_or_pos (r₁ + r₂) with zero | pos
  · simp [zero]
  · have a := Nat.div_mul_le_self (c * r₁) (r₁ + r₂)
    have b := Nat.div_mul_le_self (c * r₂) (r₁ + r₂)
    refine Nat.le_of_mul_le_mul_right ?_ pos
    rw [Nat.add_mul, Nat.mul_add c]
    omega

/-! ## Transformation, merger and division -/

/-- Whether associations, recognised or not, and foundations may turn into one another, merge or divide. In this wording
    since 3 August 2017.
    [RD:1942:262 art. 42-bis] «Se non e' espressamente escluso dall'atto costitutivo o dallo statuto, le associazioni
    riconosciute e non riconosciute e le fondazioni di cui al presente titolo possono operare reciproche trasformazioni,
    fusioni o scissioni.» Committees are not named. -/
def mayTransform (expresslyExcluded : Bool) : Bool := !expresslyExcluded

/-- Whether the report on assets with the list of creditors is recent enough for the resolution to transform.
    [RD:1942:262 art. 42-bis] «una relazione relativa alla situazione patrimoniale dell'ente in via di trasformazione
    contenente l'elenco dei creditori, aggiornata a non piu' di centoventi giorni precedenti la delibera di
    trasformazione» -/
def reportRecent (updated resolution : Date) : Bool :=
  decide (0 ≤ updated.daysBetween resolution) && decide (updated.daysBetween resolution ≤ 120)

theorem report_of_120_days :
    reportRecent ⟨2027, 1, 1⟩ ⟨2027, 5, 1⟩ = true ∧ reportRecent ⟨2027, 1, 1⟩ ⟨2027, 5, 2⟩ = false := by decide

end ItalianLaw.Civil.Associations
