import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms
import ItalianLaw.Family.Parenthood

/-!
# Agreements between spouses on their property

Which pacts spouses may make, in what form, and against whom they count; the patrimonial fund; who administers and
who pays in the community of property; separate goods; the family enterprise.
Text: Civil Code, artt. 143, 144, 159–230-ter. What falls into the community, its division and the time limit of the
action of art. 184 are in `Family/Marriage.lean` and are not repeated here.

    COVERS RD:1942:262 143, 144, 159-230
    LEFT OUT RD:1942:262 143-bis, 143-ter: surname and citizenship of the wife; no agreement is decided by them
    LEFT OUT RD:1942:262 159, 177, 178, 179, 190, 194: legal community, its contents, subsidiary liability and equal division are modelled in Family/Marriage.lean
    LEFT OUT RD:1942:262 183: exclusion of a spouse from the administration by the court; no rule on agreements
    LEFT OUT RD:1942:262 185: only refers to art. 217, which is modelled
    LEFT OUT RD:1942:262 218: only refers to the duties of the usufructuary
    LEFT OUT L:2016:76 1: only paragraph 13 is used, which carries these rules over to civil unions
-/

namespace ItalianLaw.Family.PropertyRegime

open ItalianLaw.Core

/-- What the text says of a clause. `forbidden`: the text excludes it but does not name the consequence. `void`: the
    text says that it is null. `stands`: these articles allow it. -/
inductive Standing where
  | stands
  | forbidden
  | void
  deriving DecidableEq, Repr

/-! ## The pacts -/

/-- What the spouses owe each other.
    [RD:1942:262 art. 143] «Con il matrimonio il marito e la moglie acquistano gli stessi diritti e assumono i
    medesimi doveri. Dal matrimonio deriva l'obbligo reciproco alla fedelta', all'assistenza morale e materiale,
    alla collaborazione nell'interesse della famiglia e alla coabitazione. Entrambi i coniugi sono tenuti,
    ciascuno in relazione alle proprie sostanze e alla propria capacita' di lavoro professionale o casalingo, a
    contribuire ai bisogni della famiglia». -/
inductive Duty where
  | equalRights
  | fidelity
  | assistance
  | collaboration
  | cohabitation
  | contribution
  deriving DecidableEq, Repr

/-- The personal goods of art. 179, by letter. -/
inductive PersonalGood where
  /-- a) owned before the marriage -/
  | ownedBefore
  /-- b) gift or succession -/
  | giftOrSuccession
  /-- c) strictly personal use -/
  | strictlyPersonal
  /-- d) exercise of the profession -/
  | professional
  /-- e) damages, and the pension for lost capacity to work -/
  | damagesOrPension
  /-- f) bought with the price of the others -/
  | boughtWithPersonal
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 210] «I beni indicati alle lettere c), d) ed e) dell'articolo 179 non possono essere compresi
    nella comunione convenzionale.» -/
def PersonalGood.mayJoin : PersonalGood → Bool
  | .strictlyPersonal | .professional | .damagesOrPension => false
  | .ownedBefore | .giftOrSuccession | .boughtWithPersonal => true

inductive Clause where
  /-- Each keeps what he or she buys. -/
  | separateGoods
  /-- Personal goods are put into the community. -/
  | bringsIn (g : PersonalGood)
  /-- Shares other than equal; `legal`: in goods that would be in the legal community anyway. -/
  | unequalShares (legal : Bool)
  /-- The common goods are administered otherwise than the law says; `legal` as above. -/
  | otherAdministration (legal : Bool)
  /-- The property is governed by the law of some State, or by custom, without stating the contents. -/
  | genericReference
  | dowry
  /-- Takes something away from a duty, or from the right that answers to it. -/
  | derogatesFrom (d : Duty)
  /-- Gives up in advance a right that would arise on separation or divorce, such as maintenance. The input says
      whether that right is one given by the law as an effect of the marriage. -/
  | givesUpRightAtEnd (effectOfMarriage : Finding)
  /-- Direction of family life and residence. -/
  | directionAndResidence
  deriving DecidableEq, Repr

/-- The contents of a clause, leaving the form aside.
    [RD:1942:262 art. 215] «I coniugi possono convenire che ciascuno di essi conservi la titolarita' esclusiva dei
    beni acquistati durante il matrimonio».
    [RD:1942:262 art. 210] «I coniugi possono, mediante convenzione stipulata a norma dell'articolo 162, modificare
    il regime della comunione legale dei beni purche' i patti non siano in contrasto con le disposizioni
    dell'articolo 161.» «Non sono derogabili le norme della comunione legale relative all'amministrazione dei beni
    della comunione e all'uguaglianza delle quote limitatamente ai beni che formerebbero oggetto della comunione
    legale».
    [RD:1942:262 art. 161] «Gli sposi non possono pattuire in modo generico che i loro rapporti patrimoniali siano in
    tutto o in parte regolati da leggi alle quali non sono sottoposti o dagli usi, ma devono enunciare in modo
    concreto il contenuto dei patti».
    [RD:1942:262 art. 166-bis] «E' nulla ogni convenzione che comunque tenda alla costituzione di beni in dote».
    [RD:1942:262 art. 160] «Gli sposi non possono derogare ne' ai diritti ne' ai doveri previsti dalla legge per
    effetto del matrimonio».
    [RD:1942:262 art. 144] «I coniugi concordano tra loro l'indirizzo della vita familiare e fissano la residenza
    della famiglia secondo le esigenze di entrambi e quelle preminenti della famiglia stessa.»

    `none`, the text does not decide:
    - administration of goods that only the agreement made common: the last words of art. 210 may limit both rules or
      only that on equal shares;
    - a right that arises when the marriage breaks down: art. 160 speaks of rights that the law gives as an effect of
      the marriage and does not say whether they include it. Only when that is established does the prohibition reach
      the clause. -/
def Clause.contents : Clause → Option Standing
  | .separateGoods | .directionAndResidence => some .stands
  | .bringsIn g => some (if g.mayJoin then .stands else .forbidden)
  | .unequalShares legal => some (if legal then .forbidden else .stands)
  | .otherAdministration legal => if legal then some .forbidden else none
  | .genericReference | .derogatesFrom _ => some .forbidden
  | .dowry => some .void
  | .givesUpRightAtEnd f => if f.isEstablished then some .forbidden else none

/-- Whether the clause sets the property regime, so that it needs the form of a marriage agreement. The code does not
    say whether giving up rights at the end of the marriage is a marriage agreement; such clauses are not counted. -/
def Clause.setsRegime : Clause → Bool
  | .derogatesFrom _ | .givesUpRightAtEnd _ | .directionAndResidence => false
  | _ => true

/-- [RD:1942:262 art. 162] «Le convenzioni matrimoniali debbono essere stipulate per atto pubblico sotto pena di
    nullita'. La scelta del regime di separazione puo' anche essere dichiarata nell'atto di celebrazione del
    matrimonio.» `publicDeed` and `inWeddingRecord` mean acts validly received; art. 48 of the notarial law (L. 89/1913)
    asks for two witnesses at both. -/
def Clause.formKept (c : Clause) (publicDeed inWeddingRecord : Bool) : Bool :=
  !c.setsRegime || publicDeed || (inWeddingRecord && c == .separateGoods)

/-- A clause between spouses, form and contents. The day does not matter: [RD:1942:262 art. 162] «Le convenzioni
    possono essere stipulate in ogni tempo, ferme restando le disposizioni dell'articolo 194». Without any agreement
    the regime is the legal community (`Marriage.Asset.fate`).
    For civil unions: [L:2016:76 art. 1] «In materia di forma, modifica, simulazione e capacita'
    per la stipula delle convenzioni patrimoniali si applicano gli articoli 162, 163, 164 e 166 del codice civile. Le
    parti non possono derogare ne' ai diritti ne' ai doveri previsti dalla legge per effetto dell'unione civile. Si
    applicano le disposizioni di cui alle sezioni II, III, IV, V e VI del capo VI del titolo VI del libro primo del
    codice civile.» Artt. 161, 165 and 166-bis are not named there (161
    comes in through art. 210). The duties of civil partners are in that law and are not listed here. -/
def Clause.standing (c : Clause) (publicDeed inWeddingRecord : Bool) : Option Standing :=
  if c.formKept publicDeed inWeddingRecord then c.contents else some .void

/-- A private writing, even signed by both, never changes the property regime. -/
theorem private_writing_is_void (c : Clause) (h : c.setsRegime = true) : c.standing false false = some .void := by
  simp [Clause.standing, Clause.formKept, h]

/-- The declaration at the wedding serves one choice only. -/
theorem wedding_record_only_for_separation (c : Clause) (h : c.setsRegime = true) :
    c.standing false true = some .stands ↔ c = .separateGoods := by
  constructor
  · intro k
    cases c <;> simp_all [Clause.standing, Clause.formKept, Clause.setsRegime]
  · rintro rfl; rfl

/-- The most solemn form does not save a clause whose contents are excluded. -/
theorem deed_does_not_cure (d : Duty) (w : Bool) :
    (Clause.derogatesFrom d).standing true w = some .forbidden ∧ Clause.dowry.standing true w = some .void ∧
    (Clause.unequalShares true).standing true w = some .forbidden := ⟨rfl, rfl, rfl⟩

/-! ## Who may conclude them, who may change them, against whom they count -/

inductive Party where
  | capable
  /-- A minor admitted to marry. -/
  | admittedMinor (assisted : Bool)
  | otherMinor
  /-- Partially incapacitated, or with proceedings to that end under way. -/
  | partiallyIncapacitated (withCurator : Bool)
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 165] «Il minore ammesso a contrarre matrimonio e' pure capace di prestare il consenso per tutte
    le relative convenzioni matrimoniali, le quali sono valide se egli e' assistito dai genitori esercenti la
    responsabilita' genitoriale su di lui o dal tutore o dal curatore speciale nominato a norma dell'articolo 90.»
    [RD:1942:262 art. 166] «Per la validita' delle stipulazioni e delle donazioni, fatte nel contratto di matrimonio
    dall'inabilitato o da colui contro il quale e' stato promosso giudizio di inabilitazione, e' necessaria
    l'assistenza del curatore gia' nominato.» Of other minors these articles do not speak. -/
def Party.validConsent : Party → Option Bool
  | .capable => some true
  | .admittedMinor assisted => some assisted
  | .otherMinor => none
  | .partiallyIncapacitated withCurator => some withCurator

/-- Who agreed to change an existing marriage agreement. -/
inductive Consents where
  /-- All who were parties to it, or their heirs. -/
  | all
  /-- One spouse consented by public deed and died; the others consented afterwards. -/
  | restAfterDeath (approvedByCourt : Bool)
  | someMissing
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 163] «Le modifiche delle convenzioni matrimoniali, anteriori o successive al matrimonio, non
    hanno effetto se l'atto pubblico non e' stipulato col consenso di tutte le persone che sono state parti nelle
    convenzioni medesime, o dei loro eredi. Se uno dei coniugi muore dopo aver consentito con atto pubblico alla
    modifica delle convenzioni, questa produce i suoi effetti se le altre parti esprimono anche successivamente il
    loro consenso, salva l'omologazione del giudice.» -/
def changeHasEffect (publicDeed : Bool) (c : Consents) : Bool :=
  publicDeed && match c with
    | .all => true
    | .restAfterDeath approved => approved
    | .someMissing => false

/-- What is noted in the margin of the record of the marriage. -/
structure MarginNote where
  date : Bool
  notary : Bool
  parties : Bool
  /-- The choice of separation declared at the wedding. -/
  choiceOfSeparation : Bool
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 162] «Le convenzioni matrimoniali non possono essere opposte ai terzi quando a margine
    dell'atto di matrimonio non risultano annotati la data del contratto, il notaio rogante e le generalita' dei
    contraenti, ovvero la scelta di cui al secondo comma.» For changes: [RD:1942:262 art. 163] «hanno effetto
    rispetto ai terzi solo se ne e' fatta annotazione in margine all'atto del matrimonio.» -/
def countsAgainstThirdPersons (n : MarginNote) : Bool :=
  (n.date && n.notary && n.parties) || n.choiceOfSeparation

/-- A secret writing that contradicts the marriage agreement. [RD:1942:262 art. 164] «E' consentita ai terzi la prova
    della simulazione delle convenzioni matrimoniali. Le controdichiarazioni scritte possono aver effetto nei
    confronti di coloro tra i quali sono intervenute, solo se fatte con la presenza ed il simultaneo consenso di
    tutte le persone che sono state parti nelle convenzioni matrimoniali». -/
def counterDeclarationMayBind (written allPresent simultaneousConsent : Bool) : Bool :=
  written && allPresent && simultaneousConsent

/-! ## The patrimonial fund -/

inductive Founder where
  /-- One spouse or both. -/
  | spouses
  | thirdPersonInLife
  | thirdPersonByWill
  deriving DecidableEq, Repr

inductive Good where
  | immovable
  | registeredMovable
  | creditInstrument (bound : Bool)
  | other
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 167] «destinando determinati beni, immobili o mobili iscritti in pubblici registri, o titoli di
    credito» «I titoli di credito devono essere vincolati rendendoli nominativi con annotazione del vincolo o in altro
    modo idoneo». -/
def Good.fitForFund : Good → Bool
  | .immovable | .registeredMovable => true
  | .creditInstrument bound => bound
  | .other => false

/-- Whether the fund is constituted; also during the marriage.
    [RD:1942:262 art. 167] «Ciascuno o ambedue i coniugi, per atto pubblico, o un terzo, anche per testamento, possono
    costituire un fondo patrimoniale» «La costituzione del fondo patrimoniale per atto tra vivi, effettuata dal
    terzo, si perfeziona con l'accettazione dei coniugi. L'accettazione puo' essere fatta con atto pubblico
    posteriore.»
    `none`: the text does not say outright in which form a third person constitutes the fund during life. The validity
    of the will is another matter. -/
def fundConstituted (f : Founder) (publicDeed acceptedBySpouses : Bool) : Option Bool :=
  match f with
  | .spouses => some publicDeed
  | .thirdPersonByWill => some true
  | .thirdPersonInLife => if !acceptedBySpouses then some false else if publicDeed then some true else none

/-- Whether goods of the fund may be sold, mortgaged, pledged or otherwise bound.
    [RD:1942:262 art. 169] «Se non e' stato espressamente consentito nell'atto di costituzione, non si possono
    alienare, ipotecare, dare in pegno o comunque vincolare beni del fondo patrimoniale se non con il consenso di
    entrambi i coniugi e, se vi sono figli minori, con l'autorizzazione concessa dal giudice, con provvedimento
    emesso in camera di consiglio, nei soli casi di necessita' od utilita' evidente».
    Reading adopted: express permission in the deed frees from both requirements, since the sentence puts both under
    the same condition; the other reading keeps the leave of the court for minors. What becomes of a disposal without
    consent or leave, art. 169 does not say. -/
def fundDisposalAllowed (permittedInDeed bothConsent minorChildren courtLeave : Bool) : Bool :=
  permittedInDeed || (bothConsent && (!minorChildren || courtLeave))

/-- Two consenting spouses are free exactly when they have no minor children. -/
theorem minors_add_the_court (minor : Bool) : fundDisposalAllowed false true minor false = !minor := by
  cases minor <;> rfl

/-- Whose the goods are and what the fruits are for.
    [RD:1942:262 art. 168] «La proprieta' dei beni costituenti il fondo patrimoniale spetta ad entrambi i coniugi,
    salvo che sia diversamente stabilito nell'atto di costituzione. I frutti dei beni costituenti il fondo
    patrimoniale sono impiegati per i bisogni della famiglia.» The administration follows that of the community
    (`actEffect`). -/
def fundOwners {α : Type} (bothSpouses : α) (statedInDeed : Option α) : α := statedInDeed.getD bothSpouses

/-- Whether a creditor may seize goods or fruits of the fund.
    [RD:1942:262 art. 170] «La esecuzione sui beni del fondo e sui frutti di essi non puo' aver luogo per debiti che
    il creditore conosceva essere stati contratti per scopi estranei ai bisogni della famiglia». -/
def fundSeizable (foreignToFamilyNeeds creditorKnew : Bool) : Bool := !(foreignToFamilyNeeds && creditorKnew)

/-- The fund protects against nobody who lent for the family, nor against one who did not know. -/
theorem fund_shield (foreign knew : Bool) :
    fundSeizable foreign knew = false ↔ foreign = true ∧ knew = true := by
  cases foreign <;> cases knew <;> decide

/-- The day on which the fund ends. `lastBirth`: birth of the youngest child, if there are minor children.
    [RD:1942:262 art. 171] «La destinazione del fondo termina a seguito dell'annullamento o dello scioglimento o della
    cessazione degli effetti civili del matrimonio. Se vi sono figli minori il fondo dura fino al compimento della
    maggiore eta' dell'ultimo figlio.» Separation is not in the list. Whether the spouses may end the fund by
    agreement the article does not say. -/
def fundEnd (marriageEnds : Date) (lastBirth : Option Date) : Date :=
  match lastBirth with
  | none => marriageEnds
  | some b => Date.max marriageEnds (b.addYears 18)

/-- Minor children can only prolong the fund. -/
theorem fund_outlives_marriage (m : Date) (b : Option Date) : m ≤ fundEnd m b := by
  cases b with
  | none => exact Date.le_refl m
  | some b => exact Date.le_max_left m _

/-! ## Acts on common goods -/

inductive Dealing where
  | ordinary
  | extraordinary
  /-- A contract that gives or acquires a personal right of enjoyment, such as a lease. -/
  | personalEnjoyment
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 180] «L'amministrazione dei beni della comunione e la rappresentanza in giudizio per gli atti
    ad essa relativi spettano disgiuntamente ad entrambi i coniugi. Il compimento degli atti eccedenti l'ordinaria
    amministrazione, nonche' la stipula dei contratti con i quali si concedono o si acquistano diritti personali di
    godimento […] spettano congiuntamente ad entrambi i coniugi». -/
def Dealing.needsBoth : Dealing → Bool
  | .ordinary => false
  | .extraordinary | .personalEnjoyment => true

/-- What stands in for the signature of the other spouse. -/
inductive Cover where
  | consent
  | ratification
  /-- Refused consent, or distance or impediment, with leave of the court. -/
  | courtLeave
  /-- Business run together, act necessary for it, delegation by the other spouse. -/
  | delegation
  | nothing
  deriving DecidableEq, Repr

inductive Effect where
  | binds
  /-- The other spouse may have the act annulled. -/
  | annullable
  /-- The spouse who acted must restore the community, or pay the equivalent. -/
  | restore
  deriving DecidableEq, Repr

/-- Effect of an act by one spouse alone. `registered`: land, or movables of art. 2683.
    [RD:1942:262 art. 184] «Gli atti compiuti da un coniuge senza il necessario consenso dell'altro coniuge e da
    questo non convalidati sono annullabili se riguardano beni immobili o beni mobili elencati nell'articolo 2683.»
    «Se gli atti riguardano beni mobili diversi da quelli indicati nel primo comma, il coniuge che li ha compiuti
    senza il consenso dell'altro e' obbligato su istanza di quest'ultimo a ricostituire la comunione nello stato in
    cui era prima del compimento dell'atto o, qualora cio' non sia possibile, al pagamento dell'equivalente».
    [RD:1942:262 art. 181] «l'altro coniuge puo' rivolgersi al giudice per ottenere l'autorizzazione nel caso in cui
    la stipulazione dell'atto e' necessaria nell'interesse della famiglia o dell'azienda».
    [RD:1942:262 art. 182] «puo' compiere, previa autorizzazione del giudice e con le cautele eventualmente da questo
    stabilite, gli atti necessari» «Nel caso di gestione comune di azienda, uno dei coniugi puo' essere delegato
    dall'altro al compimento di tutti gli atti necessari all'attivita' dell'impresa».
    The time limit of the annulment is `Marriage.mayAnnulDisposal`. -/
def actEffect (d : Dealing) (registered : Bool) (c : Cover) : Effect :=
  if !d.needsBoth || c != .nothing then .binds else if registered then .annullable else .restore

/-- A sale of common land signed by one spouse is open to annulment, not without effect from the start; for other
    movables the article names only a duty of the spouse who acted. -/
theorem lone_disposal (registered : Bool) :
    actEffect .extraordinary registered .nothing = if registered then .annullable else .restore := by
  cases registered <;> rfl

/-! ## Which debts reach the common goods -/

inductive Debt where
  /-- Burdens on the goods when acquired. -/
  | burden
  | administration
  /-- Upkeep of the family, education of the children, or any debt in the interest of the family, by one or both. -/
  | familyInterest
  | joint
  | beforeMarriage
  /-- Burdens of a gift or succession not given to the community. -/
  | unsharedGift
  /-- Extraordinary act without the necessary consent. -/
  | loneExtraordinary
  | otherOfOneSpouse
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 186] «I beni della comunione rispondono: a) di tutti i pesi ed oneri gravanti su di essi al
    momento dell'acquisto; b) di tutti i carichi dell'amministrazione; c) delle spese per il mantenimento della
    famiglia e per l'istruzione e l'educazione dei figli e di ogni obbligazione contratta dai coniugi, anche
    separatamente, nell'interesse della famiglia; d) di ogni obbligazione contratta congiuntamente dai coniugi». -/
def Debt.ofCommunity : Debt → Bool
  | .burden | .administration | .familyInterest | .joint => true
  | .beforeMarriage | .unsharedGift | .loneExtraordinary | .otherOfOneSpouse => false

/-- How much a creditor for `debt` can take from common goods worth `common`, when the debtor spouse has personal
    goods worth `own` within reach and a share worth `share` of the common goods. Amounts in cents.
    [RD:1942:262 art. 187] «I beni della comunione, salvo quanto disposto nell'articolo 189, non rispondono delle
    obbligazioni contratte da uno dei coniugi prima del matrimonio».
    [RD:1942:262 art. 188] «salvo quanto disposto nell'articolo 189, non rispondono delle obbligazioni da cui sono
    gravate le donazioni e le successioni conseguite dai coniugi durante il matrimonio e non attribuite alla
    comunione».
    [RD:1942:262 art. 189] «fino al valore corrispondente alla quota del coniuge obbligato, rispondono, quando i
    creditori non possono soddisfarsi sui beni personali» «I creditori particolari di uno dei coniugi, anche se il
    credito e' sorto anteriormente al matrimonio, possono soddisfarsi in via sussidiaria sui beni della comunione,
    fino al valore corrispondente alla quota del coniuge obbligato.»
    Not modelled: the priority of the creditors of the community over unsecured ones of one spouse. -/
def reachOfCommonGoods (d : Debt) (debt own common share : Nat) : Nat :=
  if d.ofCommunity then min debt common else min (debt - own) (min share common)

/-- The share of the other spouse is safe from the debts of one alone, whatever their amount. -/
theorem other_share_is_safe (d : Debt) (h : d.ofCommunity = false) (debt own common share : Nat) :
    reachOfCommonGoods d debt own common share ≤ share := by
  simp only [reachOfCommonGoods, h, Bool.false_eq_true, ite_false]; omega

/-- FINDING: the rule and its exception fall together. Arts. 187 and 188 say that the common goods do not answer for
    debts from before the marriage or on unshared gifts, except as art. 189 says, and the exception gives these
    creditors exactly what every other creditor of one spouse has. (Art. 211 adds something only for goods which the
    debtor brought into the community by agreement.) -/
theorem premarital_debts_are_not_special (d : Debt) (h : d.ofCommunity = false) (debt own common share : Nat) :
    reachOfCommonGoods d debt own common share =
      reachOfCommonGoods .otherOfOneSpouse debt own common share := by
  have k : Debt.otherOfOneSpouse.ofCommunity = false := rfl
  simp only [reachOfCommonGoods, h, k]

/-- Debts from before the marriage when that spouse brought own goods into the community by agreement.
    [RD:1942:262 art. 211] «I beni della comunione rispondono delle obbligazioni contratte da uno dei coniugi prima
    del matrimonio limitatamente al valore dei beni di proprieta' del coniuge stesso prima del matrimonio che, in
    base a convenzione stipulata a norma dell'articolo 162, sono entrati a far parte della comunione dei beni».
    Whether this comes on top of art. 189 or takes its place the text does not say. -/
def reachThroughGoodsBroughtIn (debt broughtIn : Nat) : Nat := min debt broughtIn

/-! ## End of the community -/

inductive EndOfCommunity where
  | absenceOrPresumedDeath
  | marriageEnds
  | personalSeparation
  | judicialSeparationOfGoods
  | changeOfRegime (publicDeed : Bool)
  | bankruptcy
  /-- Agreement to end it only for the business run together. -/
  | businessOnly (publicDeed : Bool)
  /-- The spouses merely live apart, or divide their goods in a private writing. -/
  | inFactOnly
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 191] «La comunione si scioglie per la dichiarazione di assenza o di morte presunta di uno dei
    coniugi, per l'annullamento, per lo scioglimento o per la cessazione degli effetti civili del matrimonio, per la
    separazione personale, per la separazione giudiziale dei beni, per mutamento convenzionale del regime
    patrimoniale, per il fallimento di uno dei coniugi.» «Nel caso di azienda di cui alla lettera d) dell'articolo
    177, lo scioglimento della comunione puo' essere deciso, per accordo dei coniugi, osservata la forma prevista
    dall'articolo 162.» -/
def EndOfCommunity.has : EndOfCommunity → Bool
  | .changeOfRegime deed | .businessOnly deed => deed
  | .inFactOnly => false
  | _ => true

/-- The day on which separation ends the community. `leave`: the president allows the spouses to live apart;
    `signed`: they sign the minutes of a consensual separation.
    [RD:1942:262 art. 191] «nel momento in cui il presidente del tribunale autorizza i coniugi a vivere separati,
    ovvero alla data di sottoscrizione del processo verbale di separazione consensuale dei coniugi dinanzi al
    presidente, purche' omologato.» Of agreements reached through lawyers or before the registrar the article does
    not speak. -/
def communityEndsOn (leave signed : Option Date) (approved : Bool) : Option Date :=
  match leave with
  | some d => some d
  | none => if approved then signed else none

/-- [RD:1942:262 art. 193] «La sentenza che pronunzia la separazione retroagisce al giorno in cui e' stata proposta
    la domanda ed ha lo effetto di instaurare il regime di separazione dei beni regolato nella sezione V del presente
    capo, salvi i diritti dei terzi.» The day from which the goods are separate, towards the spouse; for third
    persons whose rights came earlier the text only says that they are safe. -/
def judicialSeparationFrom (claim _judgment : Date) : Date := claim

/-- Whether a spouse must refund the value of common goods taken by own creditors.
    [RD:1942:262 art. 192] «E' tenuto altresi' a rimborsare il valore dei beni di cui all'articolo 189, a meno che,
    trattandosi di atto di straordinaria amministrazione da lui compiuto, dimostri che l'atto stesso sia stato
    vantaggioso per la comunione o abbia soddisfatto una necessita' della famiglia.» -/
def refundsCommunity (extraordinaryAct provedUseful : Bool) : Bool := !(extraordinaryAct && provedUseful)

/-- Whether a spouse may take movables out before the division.
    [RD:1942:262 art. 195] «hanno diritto di prelevare i beni mobili che appartenevano ai coniugi stessi prima della
    comunione o che sono ad essi pervenuti durante la medesima per successione o donazione. In mancanza di prova
    contraria si presume che i beni mobili facciano parte della comunione».
    [RD:1942:262 art. 197] «non puo' farsi, a pregiudizio dei terzi, qualora la proprieta' individuale dei beni non
    risulti da atto avente data certa. E' fatto salvo al coniuge o ai suoi eredi il diritto di regresso sui beni
    della comunione spettanti all'altro coniuge nonche' sugli altri beni di lui». -/
def mayTakeOut (provedOwn harmsThirdPersons certainDate : Bool) : Bool :=
  provedOwn && (!harmsThirdPersons || certainDate)

/-- Whether the value can be claimed when the movables cannot be found.
    [RD:1942:262 art. 196] «possono ripeterne il valore provandone l'ammontare anche per notorieta', salvo che la
    mancanza di quei beni sia dovuta a consumazione per uso o perimento o per altra causa non imputabile all'altro
    coniuge». -/
def valueOfMissing (value : Nat) (causeNotImputable : Bool) : Nat := if causeNotImputable then 0 else value

/-! ## Separate goods -/

/-- How one spouse came to administer the goods of the other. -/
inductive Mandate where
  | withAccount
  | withoutAccount
  | againstOpposition
  deriving DecidableEq, Repr

/-- Fruits to be handed over, of those still there and those consumed.
    [RD:1942:262 art. 217] «Se ad uno dei coniugi e' stata conferita la procura ad amministrare i beni dell'altro con
    l'obbligo di rendere conto dei frutti, egli e' tenuto verso l'altro coniuge secondo le regole del mandato.» «con
    procura senza l'obbligo di rendere conto dei frutti, egli ed i suoi eredi […] sono tenuti a consegnare i frutti
    esistenti e non rispondono per quelli consumati.» «nonostante l'opposizione dell'altro, amministra i beni di
    questo o comunque compie atti relativi a detti beni risponde dei danni e della mancata percezione dei frutti».
    `none`: left to the rules on mandate, or to the damage found. -/
def fruitsDue (m : Mandate) (existing _consumed : Nat) : Option Nat :=
  match m with
  | .withoutAccount => some existing
  | .withAccount | .againstOpposition => none

/-- Fraction of a thing that belongs to the first of two spouses with separate goods.
    [RD:1942:262 art. 219] «Il coniuge puo' provare con ogni mezzo nei confronti dell'altro la proprieta' esclusiva
    di un bene. I beni di cui nessuno dei coniugi puo' dimostrare la proprieta' esclusiva sono di proprieta' indivisa
    per pari quota di entrambi i coniugi». -/
def ownedByFirst (firstProves secondProves : Bool) : Rat :=
  if firstProves then 1 else if secondProves then 0 else 1 / 2

/-! ## The family enterprise -/

inductive Relation where
  | spouse
  | blood (degree : Nat)
  | affinity (degree : Nat)
  /-- *Convivente di fatto*. -/
  | cohabitant
  | stranger
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 230-bis] «si intende come familiare il coniuge, i parenti entro il terzo grado, gli affini
    entro il secondo» and, by a judgment of the Constitutional Court of 2024 printed under the article, the paragraph
    is unconstitutional «nella parte in cui non prevede come familiare anche il» *de facto* cohabitant. As a
    consequence the separate and smaller right of the cohabitant is gone too: [RD:1942:262 art. 230-ter] «in via
    consequenziale, ai sensi dell'art. 27 della legge 11 marzo 1953, n. 87 (Norme sulla costituzione e sul
    funzionamento della Corte costituzionale), l'illegittimita' costituzionale dell'art. 230-ter cod. civ». -/
def Relation.isFamily : Relation → Bool
  | .spouse | .cohabitant => true
  | .blood d => 1 ≤ d && d ≤ 3
  | .affinity d => 1 ≤ d && d ≤ 2
  | .stranger => false

/-- Whether a person has the rights of a member of the family enterprise: maintenance and a part of profits, of goods
    bought with them and of the increase of the business. No agreement is needed.
    [RD:1942:262 art. 230-bis] «Salvo che sia configurabile un diverso rapporto, il familiare che presta in modo
    continuativo la sua attivita' di lavoro nella famiglia o nell'impresa familiare ha diritto al mantenimento
    secondo la condizione patrimoniale della famiglia e partecipa agli utili dell'impresa familiare ed ai beni
    acquistati con essi nonche' agli incrementi della azienda, anche in ordine all'avviamento, in proporzione alla
    quantita' e qualita' del lavoro prestato.» Whether these rights can be given up in advance the article does not
    say. -/
def takesPart (r : Relation) (continuousWork otherRelationship : Bool) : Bool :=
  r.isFamily && continuousWork && !otherRelationship

/-- Parts of `pool` in proportion to the work, whose quantity and quality are weighed by the court.
    [RD:1942:262 art. 230-bis] «in proporzione alla quantita' e qualita' del lavoro prestato.» -/
def enterpriseShares (pool : Rat) (work : List Rat) : List Rat := Parenthood.withinDegree pool work

/-- Nothing of the profits is left over. -/
theorem enterprise_shares_sum (pool : Rat) (work : List Rat) (h : work.sum ≠ 0) :
    (enterpriseShares pool work).sum = pool := Parenthood.withinDegree_sum pool work h

/-- Transfer of the right to take part.
    [RD:1942:262 art. 230-bis] «Il diritto di partecipazione di cui al primo comma e' intrasferibile, salvo che il
    trasferimento avvenga a favore di familiari indicati nel comma precedente col consenso di tutti i partecipi.» -/
def transferOfPart (to : Relation) (allConsent : Bool) : Standing :=
  if to.isFamily && allConsent then .stands else .forbidden

/-- Nobody outside the family can acquire the part, even if all consent. -/
theorem stranger_never_acquires (c : Bool) : transferOfPart .stranger c = .forbidden := rfl

/-- Last day for the members' pre-emption when the business is transferred or the estate divided.
    [RD:1942:262 art. 230-bis] «i partecipi di cui al primo comma hanno diritto di prelazione sull'azienda. Si
    applica, nei limiti in cui e' compatibile, la disposizione dell'articolo 732.»
    [RD:1942:262 art. 732] «Questo diritto deve essere esercitato nel termine di due mesi dall'ultima delle
    notificazioni.»
    Reading adopted: the time limit is among the compatible parts; the text leaves open which parts are. -/
def preemptionBy (lastNotice : Date) : Date := plainExpiry lastNotice (.months 2)

end ItalianLaw.Family.PropertyRegime
