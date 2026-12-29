import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Money
import ItalianLaw.Core.Terms

/-!
# Agreements on body, name and image

What a person can agree about his or her own body, organs, name and portrait.
Text: Civil Code, artt. 5–10; L. 26 June 1967, n. 458 (kidney from a living donor); L. 1 April 1999, n. 91 as far as
it decides agreements; L. 22 April 1941, n. 633, artt. 96 and 97 (portrait). Personal data and the consent of minors
to services on line are in `Public/DataAndTransparency.lean`.

    COVERS RD:1942:262 5-10
    COVERS L:1941:633 96, 97
    COVERS L:1967:458 1-8
    COVERS L:1999:91 1-28
    LEFT OUT L:1967:458 5, 8: benefits and insurance that the law itself gives the donor, regulation and publication
    LEFT OUT L:1999:91 1, 2, 7-18, 20, 21, 24-28: aims, information, organization, tariffs, transplants abroad at public expense, training, funding, entry into force
    LEFT OUT L:1999:91 4, 5, 23: the declaration on donation after death and its registration; a declaration to the State, not an agreement
    LEFT OUT L:1999:91 6-bis, 22-bis: quality of organs, access to the data of donors
    LEFT OUT L:1999:91 19, 22: authorization of import and export, administrative fines; only the bans on trade are used
    LEFT OUT RD:1930:1398 601-bis: only trade and mediation are used, not journeys and advertisements
-/

namespace ItalianLaw.Public.ThePerson

open ItalianLaw.Core

inductive Standing where
  | stands
  /-- The text excludes it without naming the consequence. -/
  | forbidden
  | void
  deriving DecidableEq, Repr

/-! ## Acts of disposal of one's body -/

/-- Whether a person may dispose of his or her body by an act.
    [RD:1942:262 art. 5] «Gli atti di disposizione del proprio corpo sono vietati quando cagionino una diminuzione
    permanente della integrita' fisica, o quando siano altrimenti contrari alla legge, all'ordine pubblico o al buon
    costume.» `derogation`: a law allows the diminution, as those on transplants do. `contrary`: contrary to law,
    public order or morals on other grounds, for the court. -/
def disposalOfBody (permanentDiminution derogation : Bool) (contrary : Finding) : Option Standing :=
  if permanentDiminution && !derogation then some .forbidden else contrary.decide .forbidden .stands

/-- Consent does not help: a permanent diminution that no law allows is excluded whatever else is found. -/
theorem permanent_diminution_excluded (f : Finding) : disposalOfBody true false f = some .forbidden := rfl

/-- An act without lasting harm is not free for that reason alone. -/
theorem harmless_may_still_be_excluded (d : Bool) : disposalOfBody false d .established = some .forbidden := rfl

/-! ## Organs from a living person -/

inductive Organ where
  | kidney
  | partOfLiver
  | partOfLung
  | partOfPancreas
  | partOfIntestine
  | other
  deriving DecidableEq, Repr

/-- Organs for which a law lifts the ban of art. 5.
    [L:1967:458 art. 1] «In deroga al divieto di cui all'articolo 5 del Codice civile, e' ammesso disporre a titolo
    gratuito del rene al fine del trapianto tra persone viventi.»
    [L:1999:483 art. 1] «In deroga al divieto di cui all'articolo 5 del codice civile e' ammesso disporre a titolo
    gratuito di parti di fegato al fine esclusivo del trapianto tra persone viventi.»
    [L:2012:167 art. 1] «In deroga al divieto di cui all'articolo 5 del codice civile, e' ammesso disporre a titolo
    gratuito di parti di polmone, pancreas e intestino al fine esclusivo del trapianto tra persone viventi.»
    `other` stands for organs that none of the three names. -/
def Organ.derogation : Organ → Bool
  | .other => false
  | _ => true

inductive Donor where
  /-- Parent, child, brother or sister of the patient, of the full or half blood. -/
  | closeRelative
  /-- Another relative or a stranger; `closeRelativeFit`: a close relative exists who is suitable and available. -/
  | outsider (closeRelativeFit : Bool)
  deriving DecidableEq, Repr

/-- [L:1967:458 art. 1] «La deroga e' consentita ai genitori, ai figli, ai fratelli germani o non germani del
    paziente che siano maggiorenni» «Solo nel caso che il paziente non abbia i consanguinei di cui al precedente
    comma o nessuno di essi sia idoneo o disponibile, la deroga puo' essere consentita anche per altri parenti e per
    donatori estranei.» -/
def Donor.admitted : Donor → Bool
  | .closeRelative => true
  | .outsider closeRelativeFit => !closeRelativeFit

/-- Facts of a gift of an organ between living persons. -/
structure LivingGift where
  organ : Organ
  donor : Donor
  free : Bool
  forTransplant : Bool
  donorAdult : Bool
  donorCapable : Bool
  /-- Knows the limits of the therapy and the consequences for himself or herself. -/
  donorInformed : Bool
  /-- Decided freely and spontaneously. -/
  donorSpontaneous : Bool
  /-- Favourable verdict of the panel of doctors. -/
  favourableVerdict : Bool
  /-- The act was received by the judge, who gave leave. -/
  leaveOfJudge : Bool
  recipientConsents : Bool
  /-- State of necessity of the patient. -/
  necessity : Bool
  deriving DecidableEq, Repr

/-- Whether the transplant may take place.
    [L:1967:458 art. 2] «La donazione di un rene puo' essere autorizzata, a condizione che il donatore abbia
    raggiunto la maggiore eta', sia in possesso della capacita' di intendere e di volere, sia a conoscenza dei limiti
    della terapia del trapianto del rene tra viventi e sia consapevole delle conseguenze personali che il suo
    sacrificio comporta.» «che il donatore si e' determinato all'atto della donazione di un rene liberamente e
    spontaneamente» «accertata l'esistenza del giudizio tecnico favorevole al prelievo ed al trapianto del rene
    contenuto nel referto medico collegiale di cui all'articolo seguente, puo' concedere, con decreto da emettersi
    entro tre giorni, il nulla osta all'esecuzione del trapianto.»
    [L:1967:458 art. 3] «con la partecipazione di un medico di fiducia del donatore»
    [L:1967:458 art. 4] «non puo' aver luogo senza il consenso di questo o in assenza di uno stato di necessita'.»
    For parts of other organs the law of 1967 applies [L:1999:483 art. 1] «in quanto compatibili» and [L:2012:167
    art. 1] «in quanto compatibili». Reading adopted: all these conditions are compatible, since they concern the
    persons, their consent and the procedure, and none presupposes a kidney; the text leaves open which are. For
    lung, pancreas and intestine a ministerial regulation (no. 116/2010) applies as well and is not modelled. The law names the *pretore* as the judge. -/
def LivingGift.permitted (g : LivingGift) : Bool :=
  g.organ.derogation && g.donor.admitted && g.free && g.forTransplant && g.donorAdult && g.donorCapable &&
    g.donorInformed && g.donorSpontaneous && g.favourableVerdict && g.leaveOfJudge && g.recipientConsents && g.necessity

/-- No payment, no minor donor, no private arrangement without the judge: each excludes the transplant by itself. -/
theorem gift_needs (g : LivingGift) (h : g.permitted = true) :
    g.free = true ∧ g.donorAdult = true ∧ g.leaveOfJudge = true ∧ g.organ ≠ .other := by
  simp only [LivingGift.permitted, Bool.and_eq_true] at h
  refine ⟨by simp_all, by simp_all, by simp_all, ?_⟩
  intro k; simp_all [Organ.derogation]

/-- A stranger may give only where no close relative can. -/
theorem stranger_comes_last (g : LivingGift) (h : g.donor = .outsider true) : g.permitted = false := by
  simp [LivingGift.permitted, h, Donor.admitted]

/-- Clauses found next to the gift of an organ. -/
inductive GiftClause where
  /-- Money or another advantage to induce the donor. -/
  | reward
  | condition
  | irrevocable
  /-- A right of the donor against the recipient. -/
  | claimOnRecipient
  /-- Costs and lost earnings of the donor are refunded. -/
  | refundOfCosts
  deriving DecidableEq, Repr

/-- [L:1967:458 art. 6] «Qualsiasi pattuizione privata che preveda un compenso in denaro o altra utilita' in favore
    del donatore, per indurlo all'atto di disposizione e destinazione, e' nulla e di nessun effetto.»
    [L:1967:458 art. 2] «L'atto, che e' a titolo gratuito e non tollera l'apposizione di condizioni o di altre
    determinazioni accessorie di volonta', e' sempre revocabile sino al momento dello intervento chirurgico e non fa
    sorgere diritti di sorta del donatore nei confronti del ricevente.»
    `none`: the text does not say whether a mere refund is an advantage that induces the donor. -/
def GiftClause.standing : GiftClause → Option Standing
  | .reward => some .void
  | .condition | .irrevocable | .claimOnRecipient => some .forbidden
  | .refundOfCosts => none

/-- Whether the donor may still change his or her mind (art. 2, as above). -/
def mayRevoke (surgeryBegun : Bool) : Bool := !surgeryBegun

/-! ## Trade in organs -/

/-- What is done with an organ against payment. -/
inductive Trade where
  /-- Sale or purchase of an organ taken from a living person. -/
  | living
  /-- Mediation for gain in a gift by a living person. -/
  | mediation
  /-- Organ or tissue of a dead person, procured for gain or traded. -/
  | dead
  deriving DecidableEq, Repr

/-- Prison for whoever does it, least and greatest number of years.
    [RD:1930:1398 art. 601-bis] «Chiunque, illecitamente, commercia, vende, acquista ovvero, in qualsiasi modo e a
    qualsiasi titolo, procura o tratta organi o parti di organi prelevati da persona vivente e' punito con la
    reclusione da tre a dodici anni» «Chiunque svolge opera di mediazione nella donazione di organi da vivente al
    fine di trarne un vantaggio economico e' punito con la reclusione da tre a otto anni»
    [L:1999:91 art. 22] «Chiunque procura per scopo di lucro un organo o un tessuto prelevato da soggetto di cui sia
    stata accertata la morte» «ovvero ne fa comunque commercio, e' punito con la reclusione da due a cinque anni».
    What becomes of the contract these articles do not say. -/
def Trade.prison : Trade → Nat × Nat
  | .living => (3, 12)
  | .mediation => (3, 8)
  | .dead => (2, 5)

/-- Every trade in organs is a crime, and gravest when the source is a living person. -/
theorem trade_always_punished (t : Trade) :
    0 < t.prison.1 ∧ t.prison.1 ≤ t.prison.2 ∧ t.prison.2 ≤ Trade.living.prison.2 := by cases t <;> decide

/-- What may be taken from the dead, and for what.
    [L:1999:91 art. 3] «E' vietato il prelievo delle gonadi e dell'encefalo.»
    [L:1999:91 art. 6] «sono effettuati esclusivamente a scopo di trapianto terapeutico.»
    Consent to the removal is a further condition and is not modelled. -/
def removableFromDead (gonadsOrBrain forTherapeuticTransplant : Bool) : Bool :=
  !gonadsOrBrain && forTherapeuticTransplant

/-- States with which organs may not be exchanged. [L:1999:91 art. 19] «E' vietata l'esportazione di organi e tessuti
    verso gli Stati che ne fanno libero commercio.» «E' vietata l'importazione di tessuti e di organi a scopo di
    trapianto da Stati la cui legislazione prevede la possibilita' di prelievo e relativa vendita di organi
    provenienti da cadaveri di cittadini condannati a morte.» -/
def exchangeBanned (export_ freeTradeThere sellsOrgansOfExecuted : Bool) : Bool :=
  if export_ then freeTradeThere else sellsOrgansOfExecuted

/-! ## The name -/

/-- An agreement by which somebody takes, adds or changes a name.
    [RD:1942:262 art. 6] «Non sono ammessi cambiamenti, aggiunte o rettifiche al nome, se non nei casi e con le
    formalita' dalla legge indicati.» -/
def changeOfName (caseGivenByLaw formalitiesKept : Bool) : Standing :=
  if caseGivenByLaw && formalitiesKept then .stands else .forbidden

/-- The will of the parties is no case given by law. -/
theorem no_change_by_agreement (f : Bool) : changeOfName false f = .forbidden := rfl

/-- Whether a person can ask the court to stop another.
    [RD:1942:262 art. 7] «La persona, alla quale si contesti il diritto all'uso del proprio nome o che possa
    risentire pregiudizio dall'uso che altri indebitamente ne faccia, puo' chiedere giudizialmente la cessazione del
    fatto lesivo, salvo il risarcimento dei danni.» Whether a use is undue when the bearer agreed to it, for how long
    and for what, the text does not say: `undue` is for the court. -/
def nameProtected (contested mayHarm : Bool) (undue : Finding) : Option Bool :=
  if contested then some true else if mayHarm then undue.decide true false else some false

/-- Use that is not undue cannot be stopped, even if it harms. -/
theorem due_use_of_name (mayHarm : Bool) : nameProtected false mayHarm .denied = some false := by
  cases mayHarm <;> rfl

/-- Who may bring the action.
    [RD:1942:262 art. 8] «anche da chi, pur non portando il nome contestato o indebitamente usato, abbia alla tutela
    del nome un interesse fondato su ragioni familiari degne d'essere protette.»
    [RD:1942:262 art. 9] «Lo pseudonimo, usato da una persona in modo che abbia acquistato l'importanza del nome,
    puo' essere tutelato ai sensi dell'art. 7.» -/
inductive Claimant where
  | bearer
  | bearerOfPseudonym (asImportantAsName : Finding)
  | relative (worthyFamilyReasons : Finding)
  deriving DecidableEq, Repr

def Claimant.entitled : Claimant → Option Bool
  | .bearer => some true
  | .bearerOfPseudonym f | .relative f => f.decide true false

/-! ## The portrait -/

/-- Grounds that make consent unnecessary.
    [L:1941:633 art. 97] «Non occorre il consenso della persona ritrattata quando la riproduzione dell'immagine e'
    giustificata dalla notorieta' o dall'ufficio pubblico coperto, da necessita' di giustizia o di polizia, da scopi
    scientifici, didattici o culturali, o quando la riproduzione e' collegata a fatti, avvenimenti, cerimonie di
    interesse pubblico o svoltisi in pubblico.» -/
inductive Justification where
  | fame
  | publicOffice
  | justiceOrPolice
  | scienceTeachingCulture
  | publicEvent
  deriving DecidableEq, Repr

structure PortraitUse where
  /-- The person portrayed agreed to this use. -/
  consent : Bool
  justification : Option Justification
  /-- Exhibited or put on the market, not only reproduced. -/
  shown : Bool
  /-- Harm to honour, reputation or decorum. -/
  harm : Finding
  deriving DecidableEq, Repr

/-- Whether the use of a portrait is lawful.
    [L:1941:633 art. 96] «Il ritratto di una persona non puo' essere esposto, riprodotto o messo in commercio senza
    il consenso di questa, salve le disposizioni dell'articolo seguente.»
    [L:1941:633 art. 97] «Il ritratto non puo' tuttavia essere esposto o messo in commercio, quando l'esposizione o
    messa in commercio rechi pregiudizio all'onore, alla reputazione od anche al decoro della persona ritrattata.»
    `none` also where the person agreed and the use harms: «tuttavia» may limit only the uses without consent of
    which art. 97 speaks, or every use. In which form and for how long consent is given, and whether it can be
    withdrawn, the two articles do not say. -/
def PortraitUse.lawful (u : PortraitUse) : Option Bool :=
  if u.consent then
    if u.shown && u.harm != .denied then none else some true
  else match u.justification with
    | none => some false
    | some _ => if u.shown then u.harm.decide false true else some true

/-- Fame, or any other ground, makes consent unnecessary but does not cover harm. -/
theorem no_ground_covers_harm (j : Justification) :
    (PortraitUse.mk false (some j) true .established).lawful = some false := rfl

/-- Without consent and without a ground no use is lawful, not even a harmless one. -/
theorem consent_is_the_rule (s : Bool) (h : Finding) : (PortraitUse.mk false none s h).lawful = some false := rfl

/-- Whether the court may stop the exposure or publication of the image of a person, or of the parents, spouse or
    children.
    [RD:1942:262 art. 10] «Qualora l'immagine di una persona o dei genitori, del coniuge o dei figli sia stata
    esposta o pubblicata fuori dei casi in cui l'esposizione o la pubblicazione e' dalla legge consentita, ovvero con
    pregiudizio al decoro o alla reputazione della persona stessa o dei detti congiunti, l'autorita' giudiziaria, su
    richiesta dell'interessato, puo' disporre che cessi l'abuso, salvo il risarcimento dei danni.» -/
def imageAbuse (outsideTheLaw harmsDecorumOrReputation : Bool) : Bool := outsideTheLaw || harmsDecorumOrReputation

/-- Whose consent is needed after the death of the person portrayed. -/
inductive Survivors where
  | spouseAndChildren
  | parents
  | siblings
  /-- Ascendants and direct descendants up to the fourth degree. -/
  | directLine
  deriving DecidableEq, Repr

/-- [L:1941:633 art. 96] «Dopo la morte della persona ritrattata si applicano le disposizioni del 2°, 3° e 4° comma
    dell'art. 93.»
    [L:1941:633 art. 93] «occorre il consenso del coniuge e dei figli, o, in loro mancanza, dei genitori; mancando il
    coniuge, i figli e i genitori, dei fratelli e delle sorelle, e, in loro mancanza, degli ascendenti e dei
    discendenti diretti fino al quarto grado.» If they disagree the court decides, and [L:1941:633 art. 93] «E'
    rispettata, in ogni caso, la volonta' del defunto quando risulti da scritto.» The arguments say who is alive.
    `none`: nobody is left whose consent the article asks for. -/
def consentAfterDeath (spouseOrChildren parents siblings directLine : Bool) : Option Survivors :=
  if spouseOrChildren then some .spouseAndChildren
  else if parents then some .parents
  else if siblings then some .siblings
  else if directLine then some .directLine
  else none

/-- As long as a spouse or a child is alive, an agreement with the parents or siblings alone is not enough. -/
theorem nearest_exclude_others (p s d : Bool) :
    consentAfterDeath true p s d = some .spouseAndChildren := rfl

end ItalianLaw.Public.ThePerson
