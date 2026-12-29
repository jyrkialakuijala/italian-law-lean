import ItalianLaw.Core.Terms
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Family.Parenthood

/-!
# Acts for minors and for adults under protection

Who signs for a minor child, for a minor under guardianship, for an interdicted person, for a person with a curator and for
the beneficiary of support administration; which acts need the leave of the guardianship judge (*giudice tutelare*); what
the money may be invested in; who can have an act annulled that was made without these rules. For a bank or an investment
firm: whose signature and which order of the judge a step needs.

    COVERS RD:1942:262 316, 320-325, 357, 371-378, 388, 394, 396, 404-413, 424, 425, 427
    COVERS DLGS:2022:149 21
    LEFT OUT RD:1942:262 316: how the parents settle residence, school and education, and the hearing of the child; agreements are in Family/SeparationAgreements.lean
    LEFT OUT RD:1942:262 325: refers to the duties of a usufructuary
    LEFT OUT RD:1942:262 371: where the minor lives and studies, and the yearly expense; the judge settles them
    LEFT OUT RD:1942:262 406, 407: who applies for support administration and how the judge proceeds; only the duty of the services is modelled
    LEFT OUT RD:1942:262 413: how the judge ends the support administration or replaces the administrator; the day of the end is an input
    LEFT OUT RD:1942:262 424: whom the judge should prefer as guardian or curator
    LEFT OUT RD:1942:262 356: a donor or testator can name a special curator for what he gives to a minor; cited only for who then acts
    LEFT OUT DLGS:2022:149 21: whom the notary can hear, and inherited property where nobody is under protection
    LEFT OUT RD:1942:262 405: urgent measures, registers and communications of the clerk
    LEFT OUT RD:1942:262 428: acts before the interdiction, to which art. 427 refers, are in Civil/Contract.lean

Art. 375, once on the leave of the court, is repealed. Emancipation (art. 390) and the degrees of help of art. 394 are in
`Family/Parenthood.lean`, gifts to a former guardian (art. 779) in `Gifts.voidForGuardianship`, the limitation of an action
to annul a contract (art. 1442) in `Contract.Ground.lastDayToAct`. A definition that returns `Option Bool` for a step says
`some true` when it complies, `some false` when it breaks the article, `none` when the text or a missing assessment leaves it open.
-/

namespace ItalianLaw.Family.ActsForOthers

open ItalianLaw.Core

/-- Two requirements together: one that fails is enough for a breach, even if the other is still open. -/
def both : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

theorem both_eq_true (a b : Option Bool) : both a b = some true ↔ a = some true ∧ b = some true := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> decide

/-! ## Leave by a notary instead of the judge -/

/-- Leave given by the notary who draws up the deed, for a minor, an interdicted person, an *inabilitato* or the beneficiary of support
    administration. Wherever this module asks for the leave of the judge, one that `countsOn` the day of the act is as good. -/
structure NotaryLeave where
  /-- The act is made by public deed or authenticated private writing, and this notary draws it up. -/
  ownDeed : Bool
  /-- The parties asked for it in writing. -/
  writtenRequest : Bool
  /-- It is to bring, give up, settle or submit to arbitrators a suit, or to go on with a commercial business. -/
  reservedToCourt : Bool
  /-- By the act money is collected for the protected person. -/
  priceCollected : Bool
  /-- The notary has said in the leave how that money is used. -/
  useOfPriceFixed : Bool
  /-- Day of the last of the two communications, to the registry of the court and to the public prosecutor. -/
  communicated : Option Date
  /-- A complaint was brought within the twenty days. -/
  complaint : Bool
  /-- Day on which the guardianship judge revoked it. -/
  revoked : Option Date
  deriving DecidableEq, Repr

/-- Whether the leave of the notary has effect on this day; `none`: a complaint was brought, and its outcome decides.
    [DLGS:2022:149 art. 21] «Le autorizzazioni per la stipula degli atti pubblici e scritture private autenticate nei quali interviene un
    minore, un interdetto, un inabilitato o un soggetto beneficiario della misura dell'amministrazione di sostegno, ovvero aventi ad oggetto
    beni ereditari, possono essere rilasciate, previa richiesta scritta delle parti, personalmente o per il tramite di procuratore legale, dal
    notaio rogante.»
    [DLGS:2022:149 art. 21] «Ove per effetto della stipula dell'atto debba essere riscosso un corrispettivo nell'interesse del minore o di un
    soggetto sottoposto a misura di protezione, il notaio, nell'atto di autorizzazione, stabilisce il modo di reimpiego del medesimo.»
    [DLGS:2022:149 art. 21] «Le autorizzazioni acquistano efficacia decorsi venti giorni dalle comunicazioni previste dal comma 4 senza che sia
    stato proposto reclamo. Esse possono essere in ogni tempo modificate o revocate dal giudice tutelare, ma restano salvi i diritti acquistati
    in buona fede dai terzi in forza di convenzioni anteriori alla modificazione o alla revoca.»
    [DLGS:2022:149 art. 21] «Restano riservate in via esclusiva all'autorita' giudiziaria le autorizzazioni per promuovere, rinunciare,
    transigere o compromettere in arbitri giudizi, nonche' per la continuazione dell'impresa commerciale.» -/
def NotaryLeave.countsOn (n : NotaryLeave) (day : Date) : Option Bool :=
  if !n.ownDeed || !n.writtenRequest || n.reservedToCourt || (n.priceCollected && !n.useOfPriceFixed) ||
      n.revoked.any (decide <| · ≤ day) then some false
  else match n.communicated with
    | none => some false
    | some c => if day ≤ plainExpiry c (.days 20) then some false else if n.complaint then none else some true

/-- The deed cannot be signed on the twentieth day after the communications, only from the next one. -/
theorem notary_leave_waits :
    NotaryLeave.countsOn ⟨true, true, false, false, false, some ⟨2026, 3, 2⟩, false, none⟩ ⟨2026, 3, 22⟩ = some false ∧
    NotaryLeave.countsOn ⟨true, true, false, false, false, some ⟨2026, 3, 2⟩, false, none⟩ ⟨2026, 3, 23⟩ = some true := by decide

/-- No notary can give leave to go on with a business or to settle a suit. -/
theorem notary_cannot_replace_court (n : NotaryLeave) (h : n.reservedToCourt = true) (d : Date) : n.countsOn d = some false := by
  simp [NotaryLeave.countsOn, h]

/-! ## Parents -/

/-- An act for a child under parental responsibility. -/
inductive ParentAct where
  /-- To alienate, mortgage or pledge what came to the child by whatever title. -/
  | sellMortgagePledge
  | acceptOrRenounceInheritanceOrLegacy
  | acceptGift
  /-- Dissolution of a co-ownership. -/
  | divide
  /-- To take out a loan (*mutuo*). -/
  | borrow
  | leaseOverNineYears
  /-- To bring, settle or submit to arbitrators a suit about one of these acts. -/
  | suitOnSuchActs
  | collectCapital
  | continueBusiness
  /-- Contract that grants or acquires a personal right of enjoyment, such as a lease of up to nine years. -/
  | personalRightOfUse (exceedsOrdinary : Finding)
  /-- Any other act, such as opening an account or buying securities: the article does not name it, so whether it exceeds ordinary
      administration has to be assessed. -/
  | other (exceedsOrdinary : Finding)
  deriving DecidableEq, Repr

/-- Whether the act needs the leave of the guardianship judge.
    [RD:1942:262 art. 320] «I genitori non possono alienare, ipotecare o dare in pegno i beni pervenuti al figlio a qualsiasi
    titolo, anche a causa di morte, accettare o rinunziare ad eredita' o legati, accettare donazioni, procedere allo scioglimento di
    comunioni, contrarre mutui o locazioni ultranovennali o compiere altri atti eccedenti la ordinaria amministrazione ne'
    promuovere, transigere o compromettere in arbitri giudizi relativi a tali atti, se non per necessita' o utilita' evidente del
    figlio dopo autorizzazione del giudice tutelare.»
    [RD:1942:262 art. 320] «I capitali non possono essere riscossi senza autorizzazione del giudice tutelare»
    [RD:1942:262 art. 320] «L'esercizio di una impresa commerciale non puo' essere continuato se non con l'autorizzazione del
    giudice tutelare.» -/
def ParentAct.needsLeave : ParentAct → Option Bool
  | .personalRightOfUse f | .other f => f.decide true false
  | _ => some true

/-- Whether one of two parents can do the act alone.
    [RD:1942:262 art. 320] «Gli atti di ordinaria amministrazione, esclusi i contratti con i quali si concedono o si acquistano
    diritti personali di godimento, possono essere compiuti disgiuntamente da ciascun genitore.» That to collect capital and to be in a
    suit are beyond ordinary administration art. 394 shows, which goes on after them:
    [RD:1942:262 art. 394] «Per gli altri atti eccedenti l'ordinaria amministrazione». Reading adopted: so is going on with a business,
    which art. 320 also puts under the judge; it does not say so in terms. -/
def ParentAct.oneParentSuffices : ParentAct → Option Bool
  | .other f => f.decide false true
  | _ => some false

/-- Conflict of interests about property. -/
inductive Conflict where
  | none
  | amongChildren
  /-- Between the children and all the parents who exercise the responsibility: both, or the only one. -/
  | withParents
  /-- Between the children and only one of two parents who both exercise it. -/
  | withOneOfTwo
  deriving DecidableEq, Repr

/-- Who signs for the child. -/
inductive Signature where
  /-- One parent; `inConflict`: it is the one whose interests conflict. -/
  | oneParent (inConflict : Bool)
  | bothParents
  /-- Special curator named by the judge for this act or conflict. -/
  | specialCurator
  deriving DecidableEq, Repr

/-- Whether the right person signs. `sole`: one parent exercises the responsibility alone (and is the one who signs as
    `oneParent`); `disagreement`: the parents disagree, or one acts against what they decided. Then art. 316 applies, by which
    each can turn to the judge; whether the act of one of them stands in the meantime is not said: `none`.
    [RD:1942:262 art. 320] «I genitori congiuntamente, o quello di essi che esercita in via esclusiva la responsabilita'
    genitoriale, rappresentano i figli nati e nascituri, fino alla maggiore eta' o all'emancipazione, in tutti gli atti civili e ne
    amministrano i beni.»
    [RD:1942:262 art. 320] «Si applicano, in caso di disaccordo o di esercizio difforme dalle decisioni concordate, le disposizioni
    dello articolo 316.»
    [RD:1942:262 art. 316] «ciascuno dei genitori puo' ricorrere senza formalita' al giudice»
    [RD:1942:262 art. 320] «Se sorge conflitto di interessi patrimoniali tra i figli soggetti alla stessa responsabilita'
    genitoriale, o tra essi e i genitori o quello di essi che esercita in via esclusiva la responsabilita' genitoriale, il giudice
    tutelare nomina ai figli un curatore speciale. Se il conflitto sorge tra i figli e uno solo dei genitori esercenti la
    responsabilita' genitoriale, la rappresentanza dei figli spetta esclusivamente all'altro genitore.»
    Of two signatures, that of the parent without conflict is the one that counts.
    A special curator is also named for a single act that the parents cannot or will not do (`curatorOnRequest`). Whether he can be in the
    place of the parent without conflict, to whom alone the child is entrusted, is not said: `none`.
    Of goods given or left to the child the donor or testator can name another administrator, who then acts under the rules for the guardian
    (`guardianStep`), and not the parents: [RD:1942:262 art. 356] «puo' nominargli un curatore speciale per l'amministrazione dei beni donati
    o lasciati». -/
def rightSignature (act : ParentAct) (sole disagreement : Bool) (c : Conflict) (s : Signature) : Option Bool :=
  match s, c with
  | .specialCurator, .withOneOfTwo => none
  | .specialCurator, _ => some true
  | _, .amongChildren | _, .withParents => some false
  | .oneParent inConflict, .withOneOfTwo => some (!inConflict)
  | .bothParents, .withOneOfTwo => some true
  | .bothParents, .none => some true
  | .oneParent _, .none =>
      if sole then some true
      else if act.oneParentSuffices = some true && disagreement then none
      else act.oneParentSuffices

/-- One parent is enough for ordinary acts only: never for one that needs the judge, nor for a lease, however short. -/
theorem two_signatures (act : ParentAct) (h : act.needsLeave = some true) (b : Bool) :
    rightSignature act false false .none (.oneParent b) = some false := by
  cases act with
  | other f => cases f <;> simp_all [ParentAct.needsLeave, rightSignature, ParentAct.oneParentSuffices, Finding.decide]
  | _ => rfl

theorem short_lease_two_signatures (f : Finding) (b : Bool) :
    rightSignature (.personalRightOfUse f) false false .none (.oneParent b) = some false := rfl

/-- An act for a child, as a procedure would let it pass. -/
structure ParentStep where
  act : ParentAct
  sole : Bool
  disagreement : Bool
  conflict : Conflict
  signature : Signature
  /-- The guardianship judge gave leave before the act, a notary did so in his place (`NotaryLeave.countsOn`), or the judge authorized
      the special curator to do it when he named him (art. 321). -/
  leaveBefore : Bool
  /-- The act is necessary or evidently useful for the child. -/
  necessaryOrUseful : Finding
  /-- Capital collected is used as the judge has settled. -/
  capitalUsedAsOrdered : Bool
  deriving DecidableEq, Repr

/-- Whether the leave of the judge is in order. Necessity or evident use is a condition of the acts of the third paragraph only.
    [RD:1942:262 art. 320] «se non per necessita' o utilita' evidente del figlio dopo autorizzazione del giudice tutelare»
    [RD:1942:262 art. 320] «il quale ne determina l'impiego»
    The third paragraph speaks to the parents («I genitori non possono»); whether a special curator named for a conflict of interests also
    needs leave it does not say: `none`. The rules on capital and on the business name nobody and hold for him too. -/
def ParentStep.leaveInOrder (p : ParentStep) : Option Bool :=
  match p.act with
  | .collectCapital => some (p.leaveBefore && p.capitalUsedAsOrdered)
  | .continueBusiness => some p.leaveBefore
  | a => if p.signature = .specialCurator then
      (if a.needsLeave = some false || (p.leaveBefore && p.necessaryOrUseful == .established) then some true else none)
    else match a.needsLeave with
    | some false => some true
    | some true => if p.leaveBefore then p.necessaryOrUseful.decide true false else some false
    | none => if p.leaveBefore && p.necessaryOrUseful == .established then some true else none

def ParentStep.complies (p : ParentStep) : Option Bool :=
  both (rightSignature p.act p.sole p.disagreement p.conflict p.signature) p.leaveInOrder

/-- The signature of both parents does not replace the leave of the judge. -/
theorem no_leave_no_capital (p : ParentStep) (h : p.act = .collectCapital) (l : p.leaveBefore = false) :
    p.complies = some false := by
  simp only [ParentStep.complies, ParentStep.leaveInOrder, h, l, Bool.false_and]
  cases rightSignature .collectCapital p.sole p.disagreement p.conflict p.signature with
  | none => rfl
  | some b => cases b <;> rfl

/-- Who can ask for a special curator when the parents cannot or will not do an act. -/
inductive Applicant where
  | child
  | prosecutor
  | relative (interested : Bool)
  | other
  deriving DecidableEq, Repr

/-- Whether the judge can name a special curator for an act that the parents leave undone.
    [RD:1942:262 art. 321] «non possono o non vogliono compiere uno o piu' atti di interesse del figlio, eccedente l'ordinaria
    amministrazione, il giudice, su richiesta del figlio stesso, del pubblico ministero o di uno dei parenti che vi abbia
    interesse, e sentiti i genitori, puo' nominare al figlio un curatore speciale autorizzandolo al compimento di tali atti» -/
def curatorOnRequest (exceedsOrdinary : Finding) (inInterestOfChild parentsHeard : Bool) (a : Applicant) : Option Bool :=
  let may := match a with
    | .child | .prosecutor => true
    | .relative interested => interested
    | .other => false
  exceedsOrdinary.decide (inInterestOfChild && parentsHeard && may) false

/-! ### What parents may not acquire, and their usufruct -/

/-- What somebody who acts for another acquires from him, directly or through a person put forward. -/
inductive SelfDealing where
  /-- Goods or rights of the protected person, also at a public auction. -/
  | buys
  /-- Assignment of a claim against the protected person. -/
  | takesClaimAgainst
  deriving DecidableEq, Repr

/-- Who acts for the protected person. -/
inductive Actor where
  | parent
  | guardianOrSupervisor
  | curator
  /-- `compatible`: the rule of art. 378 is compatible with support administration. -/
  | supportAdministrator (compatible : Finding)
  deriving DecidableEq, Repr

/-- Whether the act is forbidden to him, whatever leave he has. Not to be confused with what follows (`voidable`).
    [RD:1942:262 art. 323] «non possono diventare cessionari di alcuna ragione o credito verso il minore»
    [RD:1942:262 art. 378] «Il tutore e il protutore non possono, neppure all'asta pubblica, rendersi acquirenti direttamente o per iterposta
    persona dei beni e dei diritti del minore.» -/
def SelfDealing.forbidden : Actor → SelfDealing → Option Bool
  | .supportAdministrator compatible, _ => compatible.decide true false
  | _, _ => some true

/-- Whether such an act can be annulled. Both are forbidden to parents, guardian and supervising guardian (*protutore*), the
    curator of art. 394 and the support administrator (artt. 378, 396, 411, the last as far as compatible). For the assignment
    of a claim artt. 323 and 378 do not say what follows: `none`; art. 412 does for the administrator, whose acts against the law can
    all be annulled.
    [RD:1942:262 art. 323] «non possono, neppure all'asta pubblica, rendersi acquirenti direttamente o per interposta persona dei
    beni e dei diritti del minore. Gli atti compiuti in violazione del divieto previsto nel comma precedente possono essere
    annullati»
    [RD:1942:262 art. 323] «non possono diventare cessionari di alcuna ragione o credito verso il minore»
    [RD:1942:262 art. 378] «Gli atti compiuti in violazione di questi divieti possono essere annullati»
    [RD:1942:262 art. 378] «Il tutore e il protutore non possono neppure diventare cessionari di alcuna ragione o credito verso il
    minore.»
    [RD:1942:262 art. 396] «Sono applicabili al curatore le disposizioni dell'art. 378.»
    [RD:1942:262 art. 412] «Gli atti compiuti dall'amministratore di sostegno in violazione di disposizioni di legge» -/
def SelfDealing.voidable : Actor → SelfDealing → Option Bool
  | .supportAdministrator compatible, _ => compatible.decide true false
  | _, .buys => some true
  | _, .takesClaimAgainst => none

/-- Whether guardian or supervising guardian may rent goods of the minor; the same holds for the curator (art. 396) and, as far as
    compatible, for the support administrator (art. 411). A lease against this rule can be annulled (`Broken.purchaseByGuardian`).
    [RD:1942:262 art. 378] «Non possono prendere in locazione i beni del minore senza l'autorizzazione e le cautele fissate dal
    giudice tutelare.» -/
def guardianMayRent (leave precautionsKept : Bool) : Bool := leave && precautionsKept

/-- Where a thing of the child comes from. -/
inductive Origin where
  | ownWork
  /-- Left or given so that the child takes up a career, an art or a profession. -/
  | forCareer
  /-- Left or given on condition that the parents, or one of them, do not have the usufruct; `forcedShare`: it belongs to the child
      as forced share. -/
  | withoutUsufruct (forcedShare : Bool)
  /-- Inheritance, legacy or gift accepted for the child against the will of both parents. -/
  | acceptedAgainstBoth
  /-- The same, while one of them was in favour. -/
  | acceptedAgainstOne
  | other
  deriving DecidableEq, Repr

inductive Usufruct where
  | common
  | onlyTheParentInFavour
  | none
  deriving DecidableEq, Repr

/-- Who has the legal usufruct of a thing of a minor child. `ofAge`: of age or emancipated.
    Reading adopted: a condition against one parent takes the thing out of the usufruct altogether, as the words
    say (they are not subject to it); they could also be read as leaving it to the other parent.
    [RD:1942:262 art. 324] «hanno in comune l'usufrutto dei beni del figlio , fino alla maggiore eta' o all'emancipazione»
    [RD:1942:262 art. 324] «Non sono soggetti ad usufrutto legale: 1) i beni acquistati dal figlio con i proventi del proprio lavoro;
    2) i beni lasciati o donati al figlio per intraprendere una carriera, un'arte o una professione; 3) i beni lasciati o donati con
    la condizione che i genitori esercenti la responsabilita' genitoriale o uno di essi non ne abbiano l'usufrutto: la condizione
    pero' non ha effetto per i beni spettanti al figlio a titolo di legittima; 4) i beni pervenuti al figlio per eredita', legato o
    donazione e accettati nell'interesse del figlio contro la volonta' dei genitori»
    [RD:1942:262 art. 324] «Se uno solo di essi era favorevole all'accettazione, l'usufrutto legale spetta esclusivamente a lui.» -/
def usufruct (ofAge : Bool) (o : Origin) : Usufruct :=
  if ofAge then .none
  else match o with
    | .ownWork | .forCareer | .acceptedAgainstBoth | .withoutUsufruct false => .none
    | .acceptedAgainstOne => .onlyTheParentInFavour
    | .withoutUsufruct true | .other => .common

/-- Whether the income of the usufruct is spent as ordered.
    [RD:1942:262 art. 324] «I frutti percepiti sono destinati al mantenimento della famiglia e all'istruzione ed educazione dei
    figli.» -/
def incomeWellSpent (spentOnOtherThings : Nat) : Bool := spentOnOtherThings == 0

/-! ## Guardian -/

/-- An act of the guardian, who [RD:1942:262 art. 357] «ha la cura della persona del minore, lo rappresenta in tutti gli atti civili
    e ne amministra i beni». The rules hold also for the guardian of an interdicted person: [RD:1942:262 art. 424] «Le disposizioni
    sulla tutela dei minori e quelle sulla curatela dei minori emancipati si applicano rispettivamente alla tutela degli interdetti e
    alla curatela degli inabilitati.» -/
inductive GuardianAct where
  /-- `neededMovables`: movables needed for the use of the minor, for the household or for the administration. -/
  | buy (neededMovables : Bool)
  /-- `perishableOrFruits`: fruits, or movables that easily deteriorate. -/
  | sell (perishableOrFruits : Bool)
  | collectCapital
  | pledgeOrMortgage
  /-- To consent to the cancellation of a mortgage or the release of a pledge. -/
  | releaseSecurity
  /-- `necessaryExpense`: for the maintenance of the minor or the ordinary administration of his property. -/
  | assumeObligation (necessaryExpense : Bool)
  | acceptOrRenounceInheritance
  | acceptGift (burdenOrCondition : Bool)
  | acceptLegacy (burdenOrCondition : Bool)
  | divide
  | settleOrArbitrate
  /-- Lease of an immovable; `majority`: day on which the minor comes of age, `none` for an adult. -/
  | lease (start last : Date) (majority : Option Date)
  /-- `exempt`: new works or feared damage, possession, eviction, collection of fruits, conservatory measures. -/
  | sue (exempt : Bool)
  /-- Not in the list of art. 374. -/
  | unlisted
  deriving DecidableEq, Repr

/-- Whether art. 374 requires the leave of the guardianship judge. `none`: a gift without burden or condition. In number 6 the words on
    burdens and conditions may go with the legacies only or with the gifts too, and in number 1 it is open whether to acquire goods includes
    to be given them. No other article settles it; art. 320 asks a parent for leave for
    every gift, but of a guardian it does not speak. To renounce a legacy is not named here.
    [RD:1942:262 art. 374] «1) acquistare beni, eccettuati i mobili necessari per l'uso del minore, per l'economia domestica e per
    l'amministrazione del patrimonio; 2) alienare beni, eccettuati i frutti e i mobili soggetti a facile deterioramento; 3) riscuotere
    capitali; 4) costituire pegni o ipoteche, ovvero consentire alla cancellazione di ipoteche o allo svincolo di pegni; 5) assumere
    obbligazioni, salvo che queste riguardino le spese necessarie per il mantenimento del minore e per l'ordinaria amministrazione
    del suo patrimonio; 6) accettare eredita' o rinunciarvi, accettare donazioni o legati soggetti a pesi o a condizioni, procedere a
    divisioni; 7) fare compromessi e transazioni o accettare concordati; 8) fare contratti di locazione di immobili oltre il
    novennio o che in ogni caso si prolunghino oltre un anno dopo il raggiungimento della maggiore eta'; 9) promuovere giudizi, salvo
    che si tratti di denunzie di nuova opera o di danno temuto, di azioni possessorie o di sfratto e di azioni per riscuotere frutti
    o per ottenere provvedimenti conservativi» -/
def GuardianAct.needsLeave : GuardianAct → Option Bool
  | .buy exempt | .sell exempt | .assumeObligation exempt | .sue exempt => some (!exempt)
  | .collectCapital | .pledgeOrMortgage | .releaseSecurity | .acceptOrRenounceInheritance | .divide | .settleOrArbitrate => some true
  | .acceptGift burden => if burden then some true else none
  | .acceptLegacy burden => some burden
  | .lease start last majority =>
      some (decide (plainExpiry start (.years 9) < last) ||
        majority.any fun m => decide (plainExpiry m (.years 1) < last))
  | .unlisted => some false

/-- Whether the act of a guardian complies with art. 374; for a sale see also `saleAsOrdered`, for investments
    `investmentStands`. `leave`: of the judge, or of a notary (`NotaryLeave.countsOn`).
    [RD:1942:262 art. 374] «Il tutore non puo' senza l'autorizzazione del giudice tutelare» -/
def guardianStep (a : GuardianAct) (leave : Bool) : Option Bool := if leave then some true else a.needsLeave.map (!·)

/-- A lease of three years needs no leave for a child of ten, but does for one who is sixteen and a half. -/
theorem lease_near_majority :
    guardianStep (.lease ⟨2026, 1, 1⟩ ⟨2028, 12, 31⟩ (some ⟨2034, 1, 1⟩)) false = some true ∧
    guardianStep (.lease ⟨2026, 1, 1⟩ ⟨2028, 12, 31⟩ (some ⟨2027, 7, 1⟩)) false = some false := by decide

/-- How the judge orders a sale: by auction or privately, at what least price, and what to do with the price.
    [RD:1942:262 art. 376] «Nell'autorizzare la vendita di beni, il giudice tutelare determina se debba farsi all'incanto o a
    trattative private, fissandone in ogni caso il prezzo minimo e stabilendo il modo di erogazione o di reimpiego del prezzo.» -/
structure SaleOrder where
  byAuction : Bool
  leastPrice : Nat
  deriving DecidableEq, Repr

def saleAsOrdered (o : SaleOrder) (soldByAuction : Bool) (price : Nat) (priceUsedAsOrdered : Bool) : Bool :=
  soldByAuction == o.byAuction && o.leastPrice ≤ price && priceUsedAsOrdered

/-- What the guardian puts capital of the minor into. -/
inductive Investment where
  /-- Securities of the State or guaranteed by it. -/
  | stateSecurities
  /-- Immovables in the State (the article still says in the Kingdom). -/
  | immovableInItaly
  /-- Loans secured by a suitable mortgage on goods there, or bonds of public institutes authorized to land credit. -/
  | mortgageLoanOrLandCreditBonds
  /-- Interest-bearing deposits at postal banks, other savings banks or *monti di credito su pegno*. -/
  | postalOrSavingsDeposit
  | depositAtOtherBank
  /-- Anything else, such as shares, units of funds or insurance contracts. -/
  | other
  /-- The capital is not to be invested at all. How long the guardian may take to invest it the article does not say. -/
  | leftUninvested
  deriving DecidableEq, Repr

/-- Whether an investment by the guardian stands. All need leave beforehand; a deposit at another bank and any other investment need
    a leave given after hearing the guardian and the supervising guardian, the second also particular reasons. To leave the capital
    uninvested is a breach. A provisional guardian of a person to be interdicted has no supervising guardian beside him who could be heard:
    [RD:1942:262 art. 424] «Per l'interdicendo non si nomina il protutore provvisorio.»
    [RD:1942:262 art. 372] «I capitali del minore devono, previa autorizzazione del giudice tutelare, essere dal tutore investiti: 1)
    in titoli dello Stato o garantiti dallo Stato; 2) nell'acquisto di beni immobili posti nel Regno; 3) in mutui garantiti da idonea
    ipoteca sopra beni posti nel Regno, o in obbligazioni emesse da pubblici istituti autorizzati a esercitare il credito fondiario;
    4) in depositi fruttiferi presso le casse postali o presso altre casse di risparmio o monti di credito su pegno. Il giudice,
    sentito il tutore e il protutore, puo' autorizzare il deposito presso altri istituti di credito, ovvero, per motivi particolari,
    un investimento diverso da quelli sopra indicati.» -/
def investmentStands (i : Investment) (leaveBefore bothHeard : Bool) (particularReasons : Finding) : Option Bool :=
  if !leaveBefore then some false
  else match i with
    | .depositAtOtherBank => some bothHeard
    | .other => if bothHeard then particularReasons.decide true false else some false
    | .leftUninvested => some false
    | _ => some true

/-- No investment of a ward's capital stands on the signature of the guardian alone. -/
theorem investment_needs_leave (i : Investment) (h : Bool) (f : Finding) : investmentStands i false h f = some false := rfl

/-- Whether the guardian deals rightly with bearer securities of the minor.
    [RD:1942:262 art. 373] «il tutore deve farli convertire in nominativi, salvo che il giudice tutelare disponga che siano
    depositati in cauta custodia» -/
def bearerSecuritiesInOrder (madeRegistered judgeOrdersDeposit deposited : Bool) : Bool :=
  if judgeOrdersDeposit then deposited else madeRegistered

/-- Whether a business of the minor may go on under the guardian. `courtLeave`: `none` while the court has not decided. The article
    still names the court (*tribunale*) here, while a parent needs the guardianship judge (`ParentAct.continueBusiness`).
    [RD:1942:262 art. 371] «Nel caso in cui il giudice stimi evidentemente utile per il minore la continuazione dell'esercizio
    dell'impresa, il tutore deve domandare l'autorizzazione del tribunale. In pendenza della deliberazione del tribunale il giudice
    tutelare puo' consentire l'esercizio provvisorio dell'impresa.» -/
def businessMayGoOn (judgeFindsUseful : Bool) (courtLeave : Option Bool) (provisionalConsent : Bool) : Bool :=
  judgeFindsUseful && courtLeave.getD provisionalConsent

/-- Whether an agreement between the former guardian and the minor now of age comes too early, so that it can be annulled.
    [RD:1942:262 art. 388] «Nessuna convenzione tra il tutore e il minore divenuto maggiore puo' aver luogo prima che sia decorso un
    anno dall'approvazione del conto della tutela. La convenzione puo' essere annullata su istanza del minore o dei suoi eredi o
    aventi causa.» -/
def tooEarlyWithGuardian (accountApproved : Option Date) (agreed : Date) : Bool :=
  match accountApproved with
  | none => true
  | some d => decide (agreed ≤ plainExpiry d (.years 1))

/-! ## Curator: emancipated minor and *inabilitato* -/

/-- An act of a person who has a curator, with the degrees of `Parenthood.assistance`. -/
structure CuratorStep where
  /-- An emancipated minor; otherwise an *inabilitato* (art. 424). -/
  emancipated : Bool
  act : Parenthood.Act
  /-- Consent or help of the curator, or of the special curator named after an unjustified refusal (art. 395). If the interests of the
      curator conflict, only that of the special curator named for it. -/
  curator : Bool
  /-- Also by a notary (`NotaryLeave.countsOn`). -/
  judgeLeave : Bool
  /-- The capital collected is put to a suitable use. -/
  suitableUse : Finding
  /-- Leave to run a commercial business. -/
  businessLeave : Bool
  /-- The judgment, or a later order, lets the *inabilitato* do this act without the curator. -/
  freedByOrder : Bool
  deriving DecidableEq, Repr

/-- Whether the step complies. Leave to run a business frees the emancipated minor from every restriction; whether it does so for an
    *inabilitato* the text does not say (art. 425 speaks only of going on with the business): `none`.
    [RD:1942:262 art. 394] «puo' con l'assistenza del curatore riscuotere i capitali sotto la condizione di un idoneo impiego e puo'
    stare in giudizio sia come attore sia come convenuto. Per gli altri atti eccedenti l'ordinaria amministrazione, oltre il consenso
    del curatore, e' necessaria l'autorizzazione del giudice tutelare.»
    [RD:1942:262 art. 394] «Qualora nasca conflitto di interessi fra il minore e il curatore, e' nominato un curatore speciale»
    [RD:1942:262 art. 425] «L'inabilitato puo' continuare l'esercizio dell'impresa commerciale soltanto se autorizzato dal giudice
    tutelare.»
    [RD:1942:262 art. 427] «o che taluni atti eccedenti l'ordinaria amministrazione possano essere compiuti dall'inabilitato senza
    l'assistenza del curatore». That such an order also spares the leave of the judge is not said: then `none`. -/
def CuratorStep.complies (s : CuratorStep) : Option Bool :=
  let business := if s.businessLeave then (if s.emancipated then some true else none) else some false
  let freed := !s.emancipated && s.freedByOrder
  match s.act with
  | .ordinary => some true
  | .collectCapital =>
      if business = some true then some true
      else if (s.curator || freed) && s.suitableUse != .denied then s.suitableUse.decide true false else business
  | .litigate => if s.curator || freed then some true else business
  | .extraordinary =>
      if s.judgeLeave && (s.curator || freed) then some true else if freed then none else business

/-- For the emancipated minor the step agrees with `Parenthood.assistance`: where that says that he acts alone, no curator is
    needed. -/
theorem alone_needs_nobody (s : CuratorStep) (e : s.emancipated = true) (b : s.businessLeave = true) :
    Parenthood.assistance s.businessLeave s.act = .alone ∧ s.complies = some true := by
  obtain ⟨_, act, c, j, u, _, f⟩ := s
  simp only at e b
  subst e b
  cases act <;> cases c <;> cases j <;> simp_all [Parenthood.assistance, CuratorStep.complies]

/-- Whether the *inabilitato* may go on with his business. `managerRequired`: the judge made the leave depend on a manager (*institore*).
    [RD:1942:262 art. 425] «L'autorizzazione puo' essere subordinata alla nomina di un institore.» -/
def inabilitatedBusinessMayGoOn (judgeLeave managerRequired managerNamed : Bool) : Bool :=
  judgeLeave && (!managerRequired || managerNamed)

/-! ## Support administration (*amministrazione di sostegno*) -/

/-- Who can have it.
    [RD:1942:262 art. 404] «per effetto di una infermita' ovvero di una menomazione fisica o psichica, si trova nella impossibilita',
    anche parziale o temporanea, di provvedere ai propri interessi, puo' essere assistita da un amministratore di sostegno, nominato
    dal giudice tutelare» -/
def supportOpen (infirmityOrImpairment unableToProvide : Finding) : Option Bool :=
  both (infirmityOrImpairment.decide true false) (unableToProvide.decide true false)

/-- Contents that the decree of appointment must have.
    [RD:1942:262 art. 405] «Il decreto di nomina dell'amministratore di sostegno deve contenere l'indicazione: 1) delle generalita'
    della persona beneficiaria e dell'amministratore di sostegno; 2) della durata dell'incarico, che puo' essere anche a tempo
    indeterminato; 3) dell'oggetto dell'incarico e degli atti che l'amministratore di sostegno ha il potere di compiere in nome e per
    conto del beneficiario; 4) degli atti che il beneficiario puo' compiere solo con l'assistenza dell'amministratore di sostegno; 5)
    dei limiti, anche periodici, delle spese che l'amministratore di sostegno puo' sostenere con utilizzo delle somme di cui il
    beneficiario ha o puo' avere la disponibilita'; 6) della periodicita' con cui l'amministratore di sostegno deve riferire al
    giudice» -/
inductive DecreeItem where
  | persons | duration | objectAndPowers | actsWithAssistance | spendingLimits | reporting
  deriving DecidableEq, Repr

def decreeItems : List DecreeItem :=
  [.persons, .duration, .objectAndPowers, .actsWithAssistance, .spendingLimits, .reporting]

def decreeComplete (has : DecreeItem → Bool) : Bool := decreeItems.all has

/-- Whom the decree concerns. -/
inductive Beneficiary where
  | adult
  /-- Minor who is not emancipated. -/
  | minor (birth : Date)
  /-- Interdicted or *inabilitato*; `revoked`: publication of the judgment that ends that state. -/
  | interdictedOrInabilitated (revoked : Option Date)
  deriving DecidableEq, Repr

/-- First day on which the decree can be carried out; `none`: not yet. If the other state had already ended, the decree has effect at once.
    [RD:1942:262 art. 405] «con decreto motivato immediatamente esecutivo»
    [RD:1942:262 art. 405] «Il decreto che riguarda un minore non emancipato puo' essere emesso solo nell'ultimo anno della sua minore
    eta' e diventa esecutivo a decorrere dal momento in cui la maggiore eta' e' raggiunta. Se l'interessato e' un interdetto o un
    inabilitato, il decreto e' esecutivo dalla pubblicazione della sentenza di revoca dell'interdizione o dell'inabilitazione.» -/
def Beneficiary.effectiveFrom (decree : Date) : Beneficiary → Option Date
  | .adult => some decree
  | .minor birth => some (birth.addYears 18)
  | .interdictedOrInabilitated revoked => revoked.map fun r => if r < decree then decree else r

/-- Whether the decree can be issued on this day. -/
def Beneficiary.decreeInTime (decree : Date) : Beneficiary → Bool
  | .minor birth => decide (birth.addYears 17 ≤ decree) && decide (decree < birth.addYears 18)
  | _ => true

/-- Last day for the judge to decide on the request.
    [RD:1942:262 art. 405] «provvede entro sessanta giorni dalla data di presentazione della richiesta alla nomina» -/
def appointmentBy (request : Date) : Date := plainExpiry request (.days 60)

/-- What the decree says on an act or kind of acts. A limit for the interdicted or the *inabilitato* that the judge has extended to the
    beneficiary (art. 411) belongs here too: that he cannot do the act himself, or only with help. -/
structure DecreeOnAct where
  /-- The administrator has the power to do it in the name of the beneficiary. For a provisional administrator: it is one of the acts
      that he is authorized to do. -/
  administratorMay : Bool
  /-- That power is exclusive: the beneficiary cannot do the act himself. Not every power given is said to be. -/
  exclusive : Finding
  /-- The beneficiary can do it only with the help of the administrator. -/
  assistanceNeeded : Bool
  deriving DecidableEq, Repr

/-- Whether the beneficiary can do an act alone. `dailyLife`: it is needed for his daily life. An act that the decree does not name
    stays with him.
    [RD:1942:262 art. 409] «Il beneficiario conserva la capacita' di agire per tutti gli atti che non richiedono la rappresentanza
    esclusiva o l'assistenza necessaria dell'amministratore di sostegno. Il beneficiario dell'amministrazione di sostegno puo' in ogni
    caso compiere gli atti necessari a soddisfare le esigenze della propria vita quotidiana.» -/
def beneficiaryAlone (d : DecreeOnAct) (dailyLife : Bool) : Option Bool :=
  if dailyLife then some true
  else if d.assistanceNeeded then some false
  else if !d.administratorMay then some true
  else d.exclusive.decide false true

/-- No decree takes the acts of daily life away: the sentence says that he can do them in any case. -/
theorem daily_life_always (d : DecreeOnAct) : beneficiaryAlone d true = some true := rfl

/-- What the decree does not mention the beneficiary does alone. -/
theorem unnamed_act_is_free (f : Finding) (b : Bool) : beneficiaryAlone ⟨false, f, false⟩ b = some true := by cases b <;> rfl

/-- An operation that the administrator asks for. -/
structure AdministratorStep where
  day : Date
  /-- Day from which the decree can be carried out (`Beneficiary.effectiveFrom`). -/
  effective : Option Date
  /-- Last day of the office, as extended; `none`: without a term. The office also ends when the judge says so, and
      [RD:1942:262 art. 413] «con la nomina del tutore o del curatore provvisorio ai sensi dell'articolo 419, ovvero con la dichiarazione di
      interdizione o di inabilitazione». -/
  lastDay : Option Date
  decree : DecreeOnAct
  /-- The spending limits of the decree are kept. -/
  withinSpendingLimits : Bool
  act : GuardianAct
  /-- The judge gave leave for this act, in the decree or later. -/
  leave : Bool
  /-- The rule of art. 374 on this act is compatible with support administration. -/
  compatible : Finding
  deriving DecidableEq, Repr

/-- Whether the leave of the judge that art. 374 requires of a guardian is in order for the administrator; for a sale see also
    `saleAsOrdered`.
    [RD:1942:262 art. 411] «Si applicano all'amministratore di sostegno, in quanto compatibili, le disposizioni di cui agli articoli da
    349 a 353 e da 374 a 388.» -/
def AdministratorStep.leaveInOrder (s : AdministratorStep) : Option Bool :=
  match guardianStep s.act s.leave with
  | some true => some true
  | r => if s.compatible = .denied then some true else if s.compatible = .unassessed then none else r

/-- Whether the act of the administrator complies: in office, with the power, within the limits, with the leave of the judge.
    [RD:1942:262 art. 412] «in violazione di disposizioni di legge, od in eccesso rispetto all'oggetto dell'incarico o ai poteri
    conferitigli dal giudice»
    [RD:1942:262 art. 405] «Puo' procedere alla nomina di un amministratore di sostegno provvisorio indicando gli atti che e'
    autorizzato a compiere.» -/
def AdministratorStep.complies (s : AdministratorStep) : Option Bool :=
  let inOffice := s.effective.any (decide <| · ≤ s.day) && s.lastDay.all (decide <| s.day ≤ ·)
  if inOffice && s.decree.administratorMay && s.withinSpendingLimits then s.leaveInOrder else some false

/-- The leave of the judge does not widen the powers: without the power in the decree the step is a breach. -/
theorem no_power_no_act (s : AdministratorStep) (h : s.decree.administratorMay = false) : s.complies = some false := by
  simp [AdministratorStep.complies, h]

/-- Whether an extension of a fixed term is in time.
    [RD:1942:262 art. 405] «il giudice tutelare puo' prorogarlo con decreto motivato pronunciato anche d'ufficio prima della scadenza
    del termine» -/
def extensionInTime (lastDay extension : Date) : Bool := decide (extension ≤ lastDay)

/-- Whether artt. 371 to 373 (how capital is invested, bearer securities) bind who acts. Art. 411 leaves them out for the support
    administrator, but the judge can extend to the beneficiary a limit laid down for the interdicted.
    [RD:1942:262 art. 411] «puo' disporre che determinati effetti, limitazioni o decadenze, previsti da disposizioni di legge per
    l'interdetto o l'inabilitato, si estendano al beneficiario dell'amministrazione di sostegno» -/
inductive Office where
  | guardianOfMinor
  | guardianOfInterdicted
  | supportAdministrator (extendedByJudge : Bool)
  deriving DecidableEq, Repr

def Office.investmentRules : Office → Bool
  | .guardianOfMinor | .guardianOfInterdicted => true
  | .supportAdministrator extended => extended

/-- Duty to inform. [RD:1942:262 art. 410] «L'amministratore di sostegno deve tempestivamente informare il beneficiario circa gli atti
    da compiere nonche' il giudice tutelare in caso di dissenso con il beneficiario stesso.» -/
def informedRightly (beneficiaryInformedInTime dissent judgeInformed : Bool) : Bool :=
  beneficiaryInformedInTime && (!dissent || judgeInformed)

/-- Whether the administrator can refuse to go on. `closeFamily`: spouse, stable cohabitant, ascendant or descendant.
    [RD:1942:262 art. 410] «non e' tenuto a continuare nello svolgimento dei suoi compiti oltre dieci anni, ad eccezione dei casi in cui
    tale incarico e' rivestito dal coniuge, dalla persona stabilmente convivente, dagli ascendenti o dai discendenti» -/
def mayStop (began today : Date) (closeFamily : Bool) : Bool := !closeFamily && decide (plainExpiry began (.years 10) < today)

/-- Form of the designation that a person makes for his own future incapacity, and of its revocation. -/
inductive DesignationForm where
  | publicDeed
  | authenticatedPrivateWriting
  | plainWriting
  | oral
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 408] «mediante atto pubblico o scrittura privata autenticata»
    [RD:1942:262 art. 408] «possono essere revocate dall'autore con le stesse forme» -/
def DesignationForm.valid : DesignationForm → Bool
  | .publicDeed | .authenticatedPrivateWriting => true
  | _ => false

/-- Whether somebody can be the administrator. The person designated can be passed over only for grave reasons.
    [RD:1942:262 art. 408] «In mancanza, ovvero in presenza di gravi motivi, il giudice tutelare puo' designare con decreto motivato un
    amministratore di sostegno diverso.»
    [RD:1942:262 art. 408] «Non possono ricoprire le funzioni di amministratore di sostegno gli operatori dei servizi pubblici o privati
    che hanno in cura o in carico il beneficiario.» -/
def mayBeAppointed (operatorOfCaringService anotherWasDesignated : Bool) (graveReasons : Finding) : Option Bool :=
  if operatorOfCaringService then some false
  else if anotherWasDesignated then graveReasons.decide true false
  else some true

/-- Duty of those who run health and social services engaged in the care.
    [RD:1942:262 art. 406] «ove a conoscenza di fatti tali da rendere opportuna l'apertura del procedimento di amministrazione di
    sostegno, sono tenuti a proporre al giudice tutelare il ricorso di cui all'articolo 407 o a fornirne comunque notizia al pubblico
    ministero» -/
def serviceDutyMet (knowsOfFacts application prosecutorTold : Bool) : Bool := !knowsOfFacts || application || prosecutorTold

/-- Whether a will or an agreement in favour of the administrator stands because of who he is; `none`: this sentence does not cover
    him, and artt. 388, 596, 599 and 779 apply as far as compatible.
    [RD:1942:262 art. 411] «Sono in ogni caso valide le disposizioni testamentarie e le convenzioni in favore dell'amministratore di
    sostegno che sia parente entro il quarto grado del beneficiario, ovvero che sia coniuge o persona che sia stata chiamata alla
    funzione in quanto con lui stabilmente convivente.»
    [RD:1942:262 art. 411] «si applicano altresi', in quanto compatibili, le disposizioni degli articoli 596, 599 e 779» -/
def favourStands (degreeOfKin : Option Nat) (spouseOrChosenAsCohabitant : Bool) : Option Bool :=
  if spouseOrChosenAsCohabitant || degreeOfKin.any (· ≤ 4) then some true else none

/-! ## Acts of the interdicted and the *inabilitato* themselves -/

/-- When the act was done. -/
inductive Stage where
  /-- Before the judgment and before a provisional guardian or curator: art. 427 refers to art. 428 for the interdicted. -/
  | before
  /-- After the appointment of a provisional guardian or curator; `followed`: the judgment came, `none` if it is not known yet. -/
  | provisional (followed : Option Bool)
  | afterJudgment
  deriving DecidableEq, Repr

/-- Whether art. 427 has taken hold; `none`: the judgment is still awaited. -/
def Stage.reached : Stage → Option Bool
  | .before => some false
  | .provisional followed => followed
  | .afterJudgment => some true

/-- Whether an act done by the interdicted person himself can be annulled under art. 427. `allowed`: the judgment or a later order lets
    him do this ordinary act alone, or with the help of the guardian and he had it.
    [RD:1942:262 art. 427] «puo' stabilirsi che taluni atti di ordinaria amministrazione possano essere compiuti dall'interdetto senza
    l'intervento ovvero con l'assistenza del tutore»
    [RD:1942:262 art. 427] «Gli atti compiuti dall'interdetto dopo la sentenza di interdizione possono essere annullati»
    [RD:1942:262 art. 427] «Sono del pari annullabili gli atti compiuti dall'interdetto dopo la nomina del tutore provvisorio, qualora
    alla nomina segua la sentenza d'interdizione.» -/
def interdictedActVoidable (s : Stage) (allowed : Bool) : Option Bool := if allowed then some false else s.reached

/-- The same for the *inabilitato*: only acts beyond ordinary administration, and only without the forms required
    (`CuratorStep.complies`).
    [RD:1942:262 art. 427] «gli atti eccedenti l'ordinaria amministrazione fatti dall'inabilitato, senza l'osservanza delle prescritte
    formalita', dopo la sentenza di inabilitazione o dopo la nomina del curatore provvisorio, qualora alla nomina sia seguita
    l'inabilitazione» -/
def inabilitatedActVoidable (s : Stage) (exceedsOrdinary : Finding) (formalitiesKept : Bool) : Option Bool :=
  if formalitiesKept then some false else both (exceedsOrdinary.decide true false) s.reached

/-! ## Who can have the act annulled -/

/-- Rule that was broken. In all of them the act can be annulled, it is not void of itself. -/
inductive Broken where
  /-- Artt. 316 to 321, by the parents. -/
  | parents
  /-- Purchase by a parent, art. 323. -/
  | purchaseByParent
  /-- Artt. 343 to 376, by the guardian. -/
  | guardian
  /-- Purchase or lease by the guardian, art. 378. -/
  | purchaseByGuardian
  /-- Agreement too early after the guardianship, art. 388. -/
  | agreementWithFormerGuardian
  /-- Art. 394, act of an emancipated minor. -/
  | emancipatedMinor
  | byInterdicted
  | byInabilitated
  /-- Act of the support administrator against the law or beyond his powers. -/
  | bySupportAdministrator
  /-- Act of the beneficiary against the law or the decree. -/
  | byBeneficiary
  deriving DecidableEq, Repr

inductive Claimant where
  /-- The minor, interdicted, *inabilitato* or beneficiary. -/
  | protectedPerson
  | heirsOrSuccessors
  | parent
  /-- Guardian; `didTheAct`: he himself made the forbidden purchase or lease. If the supervising guardian did, the guardian can act. -/
  | guardian (didTheAct : Bool)
  | curator
  | supportAdministrator
  | prosecutor
  /-- The bank, buyer or other party to the act. -/
  | otherParty
  deriving DecidableEq, Repr

/-- Whom the article names for the action.
    [RD:1942:262 art. 322] «Gli atti compiuti senza osservare le norme dei precedenti articoli del presente titolo possono essere
    annullati su istanza dei genitori esercenti la responsabilita' genitoriale o del figlio o dei suoi eredi o aventi causa.»
    [RD:1942:262 art. 323] «possono essere annullati su istanza del figlio o dei suoi eredi o aventi causa»
    [RD:1942:262 art. 377] «possono essere annullati su istanza del tutore o del minore o dei suoi eredi o aventi causa»
    [RD:1942:262 art. 378] «su istanza delle persone indicate dell'articolo precedente, ad eccezione del tutore e del protutore che li
    hanno compiuti»
    [RD:1942:262 art. 388] «su istanza del minore o dei suoi eredi o aventi causa»
    [RD:1942:262 art. 396] «possono essere annullati su istanza del minore o dei suoi eredi o aventi causa»
    [RD:1942:262 art. 427] «possono essere annullati su istanza del tutore, dell'interdetto o dei suoi eredi o aventi causa»
    [RD:1942:262 art. 427] «Possono essere annullati su istanza dell'inabilitato o dei suoi eredi o aventi causa»
    [RD:1942:262 art. 412] «possono essere annullati su istanza dell'amministratore di sostegno, del pubblico ministero, del
    beneficiario o dei suoi eredi ed aventi causa. Possono essere parimenti annullati su istanza dell'amministratore di sostegno, del
    beneficiario, o dei suoi eredi ed aventi causa, gli atti compiuti personalmente dal beneficiario» -/
def Broken.mayBeAnnulledBy : Broken → Claimant → Bool
  | _, .protectedPerson | _, .heirsOrSuccessors => true
  | .parents, .parent => true
  | .guardian, .guardian _ | .byInterdicted, .guardian _ => true
  | .purchaseByGuardian, .guardian didTheAct => !didTheAct
  | .bySupportAdministrator, .supportAdministrator | .byBeneficiary, .supportAdministrator => true
  | .bySupportAdministrator, .prosecutor => true
  | _, _ => false

/-- The other party is never named: a bank cannot free itself from the act by pointing to the missing leave. -/
theorem other_party_cannot (b : Broken) : b.mayBeAnnulledBy .otherParty = false := by cases b <;> rfl

/-- The public prosecutor is named for acts of the support administrator only. -/
theorem prosecutor_iff (b : Broken) : b.mayBeAnnulledBy .prosecutor = true ↔ b = .bySupportAdministrator := by
  cases b <;> decide

/-- A guardian can attack his own act without leave, but not his own purchase. -/
theorem guardian_against_himself :
    Broken.mayBeAnnulledBy .guardian (.guardian true) = true ∧
    Broken.mayBeAnnulledBy .purchaseByGuardian (.guardian true) = false := by decide

/-- Last day of the action of art. 412, for acts of the administrator and of the beneficiary alike; `none`: the support administration
    still lasts, so that the time has not begun to run. Artt. 322, 377, 396 and 427 name no term of their own.
    [RD:1942:262 art. 412] «Le azioni relative si prescrivono nel termine di cinque anni. Il termine decorre dal momento in cui e' cessato
    lo stato di sottoposizione all'amministrazione di sostegno.» -/
def supportActionUntil (ended : Option Date) : Option Date := ended.map (civilExpiry · (.years 5))

/-- An act of 2015 can still be attacked in 2031 if the support administration ended in 2026: the last day is a Sunday and moves to
    Monday. -/
theorem old_acts_stay_open : supportActionUntil (some ⟨2026, 3, 2⟩) = some ⟨2031, 3, 3⟩ := by decide

end ItalianLaw.Family.ActsForOthers
