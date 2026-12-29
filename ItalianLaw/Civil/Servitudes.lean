import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Civil.ContractForm

/-!
# Servitudes between plots of land (*servitù prediali*)

How a servitude can arise, when a neighbour must grant one and at what price, who may grant it, how it may be used, moved,
paid for and given up, and when it ends. A contract that creates or changes one is void unless in writing
(`contract_in_writing`).

    COVERS RD:1942:262 1027-1099
    LEFT OUT RD:1942:262 1028: advantage may be comfort or industrial use; what an advantage is stays an input
    LEFT OUT RD:1942:262 1034, 1035, 1036, 1040, 1041, 1042: how the works of a watercourse are built, crossed and maintained
    LEFT OUT RD:1942:262 1043, 1044, 1045, 1046: discharge and drainage, by reference to the rules on the passage of water
    LEFT OUT RD:1942:262 1047, 1048: weirs on the banks and care among users of water
    LEFT OUT RD:1942:262 1056, 1057: power lines and cableways, sent to special laws
    LEFT OUT RD:1942:262 1064, 1066: what the right includes and which use counts in suits on possession
    LEFT OUT RD:1942:262 1079: actions in court
    LEFT OUT RD:1942:262 1080, 1085, 1086, 1087, 1088, 1089: when and in what turns water is taken
    LEFT OUT RD:1942:262 1091: works that the grantor of water has to do, unless the title says otherwise
    LEFT OUT RD:1942:262 1092: how scarcity of water is shared, with powers of the court
    LEFT OUT RD:1942:262 1094, 1095, 1096, 1097, 1098: servitude on run-off water
    LEFT OUT RD:1942:262 1350: only number 4 on servitudes is used; the whole list is in ContractForm
-/

namespace ItalianLaw.Civil.Servitudes

open ItalianLaw.Core

/-! ## What can be a servitude, and how it arises -/

/-- [RD:1942:262 art. 1027] «La servitu' prediale consiste nel peso imposto sopra un fondo per l'utilita' di un altro
    fondo appartenente a diverso proprietario.» An agreement for the advantage of a person and not of a plot is not one;
    what it is instead the article does not say. -/
def isServitude (burdensOnePlot servesAnotherPlot differentOwners : Bool) : Bool :=
  burdensOnePlot && servesAnotherPlot && differentOwners

/-- [RD:1942:262 art. 1350] «4) i contratti che costituiscono o modificano le servitu' prediali» -/
theorem contract_in_writing (f : ContractForm.Form) :
    ContractForm.voidForForm .easementUseHabitation f = some true ↔ f = .oral := by cases f <;> decide

inductive Origin where
  | contract
  | will
  /-- Judgment, where the law gives a right to it. -/
  | judgment
  /-- Act of an administrative authority, only in the cases that the law names. -/
  | administrativeAct
  | usucapion
  /-- *Destinazione del padre di famiglia*: see `leftByCommonOwner`. -/
  | commonOwner
  deriving DecidableEq, Repr

/-- Whether a servitude can arise in this way. `apparent`: there are visible and permanent works meant for its use.
    [RD:1942:262 art. 1031] «Le servitu' prediali possono essere costituite coattivamente o volontariamente. Possono
    anche essere costituite per usucapione o per destinazione del padre di famiglia.»
    [RD:1942:262 art. 1032] «Puo' anche essere costituita con atto dell'autorita' amministrativa nei casi specialmente
    determinati dalla legge.»
    [RD:1942:262 art. 1058] «Le servitu' prediali possono essere costituite per contratto o per testamento.»
    [RD:1942:262 art. 1061] «Le servitu' non apparenti non possono acquistarsi per usucapione o per destinazione del
    padre di famiglia. Non apparenti sono le servitu' quando non si hanno opere visibili e permanenti destinate al loro
    esercizio.» -/
def Origin.possible (o : Origin) (apparent : Bool) : Bool :=
  match o with
  | .contract | .will | .judgment | .administrativeAct => true
  | .usucapion | .commonOwner => apparent

/-- Whether a servitude arises because one owner left two plots as they were.
    [RD:1942:262 art. 1062] «due fondi, attualmente divisi, sono stati posseduti dallo stesso proprietario, e che questi
    ha posto o lasciato le cose nello stato dal quale risulta la servitu'. Se i due fondi cessarono di appartenere allo
    stesso proprietario, senza alcuna disposizione relativa alla servitu', questa s'intende stabilita attivamente e
    passivamente a favore e sopra ciascuno dei fondi separati.» -/
def leftByCommonOwner (samePossessorBefore leftInThatState anyClauseOnIt apparent : Bool) : Bool :=
  samePossessorBefore && leftInThatState && !anyClauseOnIt && Origin.commonOwner.possible apparent

/-- Day from which the grant has effect. `awaited`: `none` if both plots and buildings exist and are owned; otherwise
    the day on which the building was made or the plot acquired, if it has come.
    [RD:1942:262 art. 1029] «E' ammessa altresi' a favore o a carico di un edificio da costruire o di un fondo da
    acquistare; ma in questo caso la costituzione non ha effetto se non dal giorno in cui l'edificio e' costruito o il
    fondo e' acquistato.» -/
def effectiveFrom (granted : Date) (awaited : Option (Option Date)) : Option Date :=
  match awaited with
  | none => some granted
  | some day => day

/-! ## Who can grant it -/

/-- What a grant by some of the co-owners does.
    [RD:1942:262 art. 1059] «La servitu' concessa da uno dei comproprietari di un fondo indiviso non e' costituita se
    non quando gli altri l'hanno anch'essi concessa unitamente o separatamente. La concessione, pero', fatta da uno dei
    comproprietari, indipendentemente dagli altri, obbliga il concedente e i suoi eredi o aventi causa a non porre
    impedimento all'esercizio del diritto concesso.» -/
def createdByCoOwners (granted : List Bool) : Bool := !granted.isEmpty && granted.all id

/-- Whether this co-owner must let the servitude be used: whoever granted it must, also before it exists. -/
def mustNotHinder (granted : List Bool) (i : Nat) : Bool := granted.getD i false

theorem lone_grantor_is_bound :
    createdByCoOwners [true, false] = false ∧ mustNotHinder [true, false] 0 = true ∧
    mustNotHinder [true, false] 1 = false := by decide

/-- Whether the owner of land under usufruct can grant a servitude. `none`: it harms the usufruct and the usufructuary
    agrees; the article speaks only of grants without that consent.
    [RD:1942:262 art. 1060] «Il proprietario puo', senza il consenso dell'usufruttuario, imporre sul fondo le servitu'
    che non pregiudicano il diritto di usufrutto.» -/
def ownerUnderUsufructCanGrant (harmsUsufruct consent : Bool) : Option Bool :=
  if !harmsUsufruct then some true else if consent then none else some false

/-! ## Passage that a neighbour must grant -/

/-- Land over which passage or water is asked. Houses, yards, gardens and threshing floors that belong to them are
    exempt.
    [RD:1942:262 art. 1033] «Sono esenti da questa servitu' le case, i cortili, i giardini e le aie ad esse attinenti.»
    [RD:1942:262 art. 1051] «Sono esenti da questa servitu' le case, i cortili, i giardini e le aie ad esse attinenti.»
    -/
def exempt (houseOrItsYardOrGarden : Bool) : Bool := houseOrItsYardOrGarden

inductive Need where
  /-- Surrounded by the land of others, with no way out to the public road, nor to be had without excessive expense or
      trouble. -/
  | enclosed
  /-- There is a way out, unfit or insufficient for the needs of the land, which cannot be widened. -/
  | poorAccess
  /-- There is already a passage over the land of another, which must be widened for vehicles, for cultivation and proper
      use of the land. -/
  | widening
  deriving DecidableEq, Repr

/-- Public need that the court must recognise where the land is not enclosed. -/
structure CourtView where
  farmingOrIndustry : Finding
  /-- Access for disabled persons to buildings meant for dwelling. -/
  accessibility : Finding

/-- [RD:1942:262 art. 1052] «Il passaggio puo' essere concesso dall'autorita' giudiziaria solo quando questa riconosce
    che la domanda risponde alle esigenze dell'agricoltura o dell'industria.» The Constitutional Court added
    [RD:1942:262 art. 1052] «quando questa riconosca che la domanda risponde alle esigenze di accessibilita' - di cui
    alla legislazione relativa ai portatori di handicap - degli edifici destinati ad uso abitativo». -/
def CourtView.enough (v : CourtView) : Option Bool :=
  if v.farmingOrIndustry = .established ∨ v.accessibility = .established then some true
  else if v.farmingOrIndustry = .denied ∧ v.accessibility = .denied then some false
  else none

/-- Whether the neighbour can be made to grant passage.
    [RD:1942:262 art. 1051] «Il proprietario, il cui fondo e' circondato da fondi altrui, e che non ha uscita sulla via
    pubblica ne' puo' procurarsela senza eccessivo dispendio o disagio, ha diritto di ottenere il passaggio sul fondo
    vicino per la coltivazione e il conveniente uso del proprio fondo.» «Le stesse disposizioni si applicano nel caso in
    cui taluno, avendo un passaggio sul fondo altrui, abbia bisogno ai fini suddetti di ampliarlo per il transito dei
    veicoli anche a trazione meccanica.»
    [RD:1942:262 art. 1052] «Le disposizioni dell'articolo precedente si possono applicare anche se il proprietario del
    fondo ha un accesso alla via pubblica, ma questo e' inadatto o insufficiente ai bisogni del fondo e non puo' essere
    ampliato.» The exemption of houses and yards is one of those provisions. -/
def passageDue (n : Need) (overExemptLand : Bool) (v : CourtView) : Option Bool :=
  if exempt overExemptLand then some false
  else match n with
    | .enclosed | .widening => some true
    | .poorAccess => v.enough

/-- An enclosed plot needs no finding on farming or industry; a badly served one does. -/
theorem enclosed_needs_no_finding (v : CourtView) :
    passageDue .enclosed false v = some true ∧
    passageDue .poorAccess false ⟨.denied, .denied⟩ = some false ∧
    passageDue .poorAccess false ⟨.denied, .established⟩ = some true := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

/-- What is due for the passage. `stripValue`: value of land taken up by lasting works or left untilled, paid before the
    works or the passage begin. `fromOtherParty`: the plot became closed on every side by a transfer for payment or by a
    division, and passage is asked of the other party to it.
    [RD:1942:262 art. 1053] «e' dovuta un'indennita' proporzionata al danno cagionato dal passaggio. Qualora, per
    attuare il passaggio, sia necessario occupare con opere stabili o lasciare incolta una zona del fondo servente, il
    proprietario che lo domanda deve, prima d'imprendere le opere o d'iniziare il passaggio, pagare il valore della zona
    predetta»
    [RD:1942:262 art. 1054] «Se il fondo e' divenuto da ogni parte chiuso per effetto di alienazione a titolo oneroso,
    il proprietario ha diritto di ottenere dall'altro contraente il passaggio senza alcuna indennita'. La stessa norma
    si applica in caso di divisione.»
    Reading adopted: «senza alcuna indennita'» frees also from the value of the strip; art. 1053 sets it beside the
    compensation, under the one heading *Indennità*. A gift is not «a titolo oneroso»: the ordinary sum is due. -/
def passagePrice (fromOtherParty : Bool) (damage stripValue : NatCents) : NatCents :=
  if fromOtherParty then 0 else damage + stripValue

/-- Whether a passage granted because it was needed can be removed at the request of either owner.
    [RD:1942:262 art. 1055] «Se il passaggio cessa di essere necessario, puo' essere soppresso in qualunque tempo a
    istanza del proprietario del fondo dominante o del fondo servente.»
    A right of way that was agreed though not needed is outside these words. -/
def passageRemovable (stillNecessary : Bool) : Bool := !stillNecessary

/-- What the owner of the servient land gives back when the passage is removed. `reduction`: what the court lets him
    keep, with regard to the time that passed and the damage.
    [RD:1942:262 art. 1055] «Quest'ultimo deve restituire il compenso ricevuto; ma l'autorita' giudiziaria puo' disporre
    una riduzione della somma, avuto riguardo alla durata della servitu' e al danno sofferto. Se l'indennita' fu
    convenuta in annualita', la prestazione cessa dall'anno successivo.» For yearly payments nothing is said of giving
    back. -/
def giveBack (received reduction : NatCents) : NatCents := received - reduction

/-- Whether the servient owner may keep the servitude, which he had to grant by law, from being used. `indemnityDue`: the
    judgment or the contract sets one.
    [RD:1942:262 art. 1032] «Quando, in forza di legge, il proprietario di un fondo ha diritto di ottenere da parte del
    proprietario di un altro fondo la costituzione di una servitu', questa, in mancanza di contratto, e' costituita con
    sentenza.» «Prima del pagamento dell'indennita' il proprietario del fondo servente puo' opporsi all'esercizio della
    servitu'.» -/
def mayOpposeUse (indemnityDue indemnityPaid : Bool) : Bool := indemnityDue && !indemnityPaid

/-! ## Passage of water -/

/-- What who wants to lead water over the land of another has to prove; and his right to the water.
    [RD:1942:262 art. 1033] «da parte di chi ha, anche solo temporaneamente, il diritto di utilizzarle per i bisogni
    della vita o per usi agrari o industriali»
    [RD:1942:262 art. 1037] «deve dimostrare che puo' disporre dell'acqua durante il tempo per cui chiede il passaggio;
    che la medesima e' sufficiente per l'uso al quale si vuol destinare; che il passaggio richiesto e' il piu'
    conveniente e il meno pregiudizievole al fondo servente» -/
structure WaterPassage where
  /-- He has a right to use the water for the needs of life, or for farming or industry. -/
  rightToUseIt : Bool
  waterAvailable : Bool
  waterSufficient : Bool
  bestAndLeastHarmful : Finding
  overExemptLand : Bool

def WaterPassage.due (w : WaterPassage) : Option Bool :=
  if exempt w.overExemptLand || !w.rightToUseIt || !w.waterAvailable || !w.waterSufficient then some false
  else w.bestAndLeastHarmful.decide true false

/-- Sum to pay before the works begin. `occupied`: value of the land taken; `deposit`: value of the land used only for
    what is dug out and cleared; `damage`: damage, also from cutting the land in parts. `years`: time asked for (`none`:
    for ever).
    [RD:1942:262 art. 1038] «deve pagare il valore, secondo la stima, dei terreni da occupare, senza detrazione delle
    imposte e degli altri carichi inerenti al fondo, oltre l'indennita' per i danni», «Per i terreni, pero', che sono
    occupati soltanto per il deposito delle materie estratte e per il getto dello spurgo non si deve pagare che la meta'
    del valore del suolo»
    [RD:1942:262 art. 1039] «Qualora il passaggio delle acque sia domandato per un tempo non maggiore di nove anni, il
    pagamento dei valori e delle indennita' indicati dall'articolo precedente e' ristretto alla sola meta', ma con
    l'obbligo, scaduto il termine, di rimettere le cose nel primitivo stato.» -/
def waterPrice (occupied deposit damage : Rat) (years : Option Nat) : Rat :=
  let full := occupied + deposit / 2 + damage
  if years.any (decide <| · ≤ 9) then full / 2 else full

/-- What makes a temporary passage of water perpetual. `interest`: legal interest from the day the passage was used.
    `none`: too late, and what was paid for the temporary passage no longer counts.
    [RD:1942:262 art. 1039] «Il passaggio temporaneo puo' essere reso perpetuo prima della scadenza del termine mediante
    il pagamento dell'altra meta' con gli interessi legali dal giorno in cui il passaggio e' stato praticato; scaduto il
    termine, non si tiene piu' conto di cio' che e' stato pagato per la concessione temporanea.» -/
def toPerpetual (occupied deposit damage interest : Rat) (termExpired : Bool) : Option Rat :=
  if termExpired then none else some (waterPrice occupied deposit damage (some 9) + interest)

/-- Before the term ends, the two halves make the price of a perpetual passage, plus interest. -/
theorem two_halves (o d g i : Rat) :
    (toPerpetual o d g i false).map (waterPrice o d g (some 9) + ·) = some (waterPrice o d g none + i) := by
  simp only [toPerpetual, waterPrice, Bool.false_eq_true, ite_false, Option.map_some, Option.any_some, Option.any_none,
    Nat.le_refl, decide_true, ite_true, Option.some.injEq]
  grind

/-- FINDING: past nine years the price doubles at once. For ten years as much is due as for ever, for nine only half, with
    the duty to put the land back as it was (art. 1039). Art. 1038 has no scale by time. -/
theorem nine_year_cliff (o d g : Rat) :
    waterPrice o d g (some 10) = waterPrice o d g none ∧ waterPrice o d g (some 9) = waterPrice o d g none / 2 :=
  ⟨rfl, rfl⟩

/-- Surplus water that a neighbour must let be drawn for a house, or for a plot without water.
    [RD:1942:262 art. 1049] «Se a una casa o alle sue dipendenze manca l'acqua necessaria per l'alimentazione degli
    uomini o degli animali e per gli altri usi domestici, e non e' possibile procurarla senza eccessivo dispendio, il
    proprietario del fondo vicino deve consentire che sia dedotta l'acqua di sopravanzo nella misura indispensabile per
    le necessita' anzidette.»
    [RD:1942:262 art. 1050] «Le norme stabilite dall'articolo precedente si applicano anche se il proprietario di un
    fondo non ha acqua per irrigarlo, quando le acque del fondo vicino consentono una parziale somministrazione, dopo
    soddisfatto ogni bisogno domestico, agricolo o industriale. Le disposizioni di questo articolo e del precedente non
    si applicano nel caso in cui delle acque si dispone in forza di concessione amministrativa.»
    Before the works, the value of the water for one year is paid: [RD:1942:262 art. 1049] «calcolato per
    un'annualita'». -/
def surplusWaterDue (lacksWater tooCostlyElsewhere surplusLeft byAdministrativeConcession : Bool) : Bool :=
  lacksWater && tooCostlyElsewhere && surplusLeft && !byAdministrativeConcession

/-! ## Use, change, costs -/

/-- Where the extent and the manner of use are found. -/
inductive Source where
  | title
  | possession
  /-- For servitudes to draw water only. -/
  | localUsage
  | code
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1063] «L'estensione e l'esercizio delle servitu' sono regolati dal titolo e, in mancanza, dalle
    disposizioni seguenti.» The second of these names possession for every servitude: [RD:1942:262 art. 1065] «non puo'
    usarne se non a norma del suo titolo o del suo possesso».
    [RD:1942:262 art. 1084] «Per l'esercizio della servitu' di presa d'acqua, quando non dispone il titolo o non e'
    possibile riferirsi al possesso, si osservano gli usi locali. In mancanza di tali usi si osservano le disposizioni
    dei tre articoli seguenti.»
    If a clause is doubtful: [RD:1942:262 art. 1065] «la servitu' deve ritenersi costituita in guisa da soddisfare il
    bisogno del fondo dominante col minor aggravio del fondo servente». -/
def governedBy (drawingWater titleSays possessionSays localUsage : Bool) : Source :=
  if titleSays then .title
  else if possessionSays then .possession
  else if drawingWater && localUsage then .localUsage
  else .code

/-- Whether the owner of the servient land has to do anything himself for the servitude.
    [RD:1942:262 art. 1030] «Il proprietario del fondo servente non e' tenuto a compiere alcun atto per rendere
    possibile l'esercizio della servitu' da parte del titolare, salvo che la legge o il titolo disponga altrimenti.» -/
def servientMustAct (lawOrTitleSaysSo : Bool) : Bool := lawOrTitleSaysSo

/-- Change made by one side. [RD:1942:262 art. 1067] «Il proprietario del fondo dominante non puo' fare innovazioni che
    rendano piu' gravosa la condizione del fondo servente. Il proprietario del fondo servente non puo' compiere alcuna
    cosa che tenda a diminuire l'esercizio della servitu' o a renderlo piu' incomodo.» -/
def changeAllowed (byDominant heavierForServient tendsToHinderUse : Bool) : Bool :=
  if byDominant then !heavierForServient else !tendsToHinderUse

/-- Whether the servitude can be moved to another place without the consent of the other side.
    [RD:1942:262 art. 1068] «se l'originario esercizio e' divenuto piu' gravoso per il fondo servente o se impedisce di
    fare lavori, riparazioni o miglioramenti, il proprietario del fondo servente puo' offrire al proprietario dell'altro
    fondo un luogo egualmente comodo per l'esercizio dei suoi diritti, e questi non puo' ricusarlo. Il cambiamento di
    luogo per l'esercizio della servitu' si puo' del pari concedere su istanza del proprietario del fondo dominante, se
    questi prova che il cambiamento riesce per lui di notevole vantaggio e non reca danno al fondo servente.»
    Not modelled: the court may move it to other land of the servient owner, or of a third person who agrees. -/
inductive MoveRequest where
  | byServient (becameHeavierOrPreventsWorks equallyConvenient : Bool)
  | byDominant (notableAdvantage harmsServient : Bool)
  deriving DecidableEq, Repr

def MoveRequest.succeeds : MoveRequest → Bool
  | .byServient reason equallyConvenient => reason && equallyConvenient
  | .byDominant notableAdvantage harmsServient => notableAdvantage && !harmsServient

/-- Part of the cost of the works that the dominant owner bears. `byTitleOrLaw`: part put on him by the title or the
    law, if they provide; `benefitDominant`, `benefitServient`: advantages of the two plots, not both zero.
    [RD:1942:262 art. 1069] «Egli deve fare le opere a sue spese, salvo che sia diversamente stabilito dal titolo o
    dalla legge. Se pero' le opere giovano anche al fondo servente, le spese sono sostenute in proporzione dei
    rispettivi vantaggi.»
    [RD:1942:262 art. 1090] «quando il titolo non dispone altrimenti, il proprietario del fondo servente puo' domandare
    che il canale sia mantenuto convenientemente spurgato e le sue sponde siano tenute in stato di buona manutenzione a
    spese del proprietario del fondo dominante»
    Reading adopted: a provision of the title prevails also where the works serve both; the words of the last sentence
    could be read as limiting it. -/
def dominantPart (byTitleOrLaw : Option Rat) (benefitDominant benefitServient : Rat) : Rat :=
  byTitleOrLaw.getD (benefitDominant / (benefitDominant + benefitServient))

/-- Without a clause, works useful to the dominant plot only are paid by its owner alone. -/
theorem dominant_pays_alone (b : Rat) (h : b ≠ 0) : dominantPart none b 0 = 1 := by
  simp only [dominantPart, Option.getD_none, Rat.add_zero]
  rw [Rat.div_def, Rat.mul_inv_cancel _ h]

/-- Whether the servient owner can escape the costs that the title or the law puts on him by giving up the land, or the
    part of it on which the servitude is used. The article says always, and makes no exception for a clause.
    [RD:1942:262 art. 1070] «puo' sempre liberarsene, rinunziando alla proprieta' del fondo servente a favore del
    proprietario del fondo dominante. Nel caso in cui l'esercizio della servitu' sia limitato a una parte del fondo, la
    rinunzia puo' limitarsi alla parte stessa.» -/
def freedByGivingUp (gaveUpWholeOrBurdenedPart : Bool) : Bool := gaveUpWholeOrBurdenedPart

/-- Whether a servitude on run-off or surplus water can be bought off with living water, in the quantity fixed by the
    court.
    [RD:1942:262 art. 1099] «puo' sempre liberarsi da tale servitu' mediante la concessione e l'assicurazione al fondo
    dominante di un corpo d'acqua viva, la cui quantita' e' determinata dall'autorita' giudiziaria» -/
def freedByLivingWater (runOffOrSurplus secured : Bool) : Bool := runOffOrSurplus && secured

/-! ## Division of the land -/

/-- Whether a portion is burdened after the servient land was divided. `fallsOnOnePart`: the servitude is used on a
    definite part.
    [RD:1942:262 art. 1071] «Se il fondo dominante viene diviso, la servitu' e' dovuta a ciascuna porzione, senza che
    pero' si renda piu' gravosa la condizione del fondo servente. Se il fondo servente viene diviso e la servitu' ricade
    su una parte determinata del fondo stesso, le altre parti sono liberate.» -/
def portionBurdened (fallsOnOnePart isThatPart : Bool) : Bool := !fallsOnOnePart || isThatPart

/-! ## End -/

/-- Kind of servitude, for the start of the twenty years. -/
inductive Exercise where
  /-- Used by acts of man: from the day on which it was last used. -/
  | byActs (lastUsed : Date)
  /-- Negative, or needing no act of man: from the day of a fact that prevented it, if there was one. -/
  | withoutActs (preventedOn : Option Date)
  /-- Used at intervals: from the day on which it could have been used again and was not. -/
  | atIntervals (couldHaveBeenUsed : Date)
  deriving DecidableEq, Repr

/-- [RD:1942:262 art. 1073] «Il termine decorre dal giorno in cui si e' cessato di esercitarla; ma, se si tratta di
    servitu' negativa o di servitu' per il cui esercizio non e' necessario il fatto dell'uomo, il termine decorre dal
    giorno in cui si e' verificato un fatto che ne ha impedito l'esercizio. Nelle servitu' che si esercitano a
    intervalli, il termine decorre dal giorno in cui la servitu' si sarebbe potuta esercitare e non ne fu ripreso
    l'esercizio.» -/
def Exercise.start : Exercise → Option Date
  | .byActs d | .atIntervals d => some d
  | .withoutActs d => d

/-- Last day on which use still saves the servitude; `none`: no time is running.
    [RD:1942:262 art. 1073] «La servitu' si estingue per prescrizione quando non se ne usa per venti anni.» «Agli
    effetti dell'estinzione si computa anche il tempo per il quale la servitu' non fu esercitata dai precedenti
    titolari. Se il fondo dominante appartiene a piu' persone in comune, l'uso della servitu' fatto da una di esse
    impedisce l'estinzione riguardo a tutte.»
    [RD:1942:262 art. 1076] «L'esercizio di una servitu' in tempo diverso da quello determinato dal titolo o dal
    possesso non ne impedisce l'estinzione per prescrizione.» Such use does not count as `lastUsed`.
    [RD:1942:262 art. 1075] «La servitu' esercitata in modo da trarne un'utilita' minore di quella indicata dal titolo
    si conserva per intero.» -/
def useBy (e : Exercise) : Option Date := e.start.map fun d => civilExpiry d (.years 20)

/-- A right to a view, for instance, does not lapse as long as nothing obstructs it. -/
theorem negative_servitude_does_not_lapse : useBy (.withoutActs none) = none := rfl

/-- Other events. -/
inductive Event where
  /-- One person becomes owner of both plots. -/
  | sameOwner
  | useImpossible
  | noLongerUseful
  | usedLessThanAllowed
  deriving DecidableEq, Repr

/-- Whether the event ends the servitude at once.
    [RD:1942:262 art. 1072] «La servitu' si estingue quando in una sola persona si riunisce la proprieta' del fondo
    dominante con quella del fondo servente.»
    [RD:1942:262 art. 1074] «L'impossibilita' di fatto di usare della servitu' e il venir meno dell'utilita' della
    medesima non fanno estinguere la servitu', se non e' decorso il termine indicato dall'articolo precedente.» For a
    passage that the neighbour had to grant there is a special rule: `passageRemovable`. -/
def Event.ends : Event → Bool
  | .sameOwner => true
  | .useImpossible | .noLongerUseful | .usedLessThanAllowed => false

/-- A right of way that has become useless lasts on for up to twenty years if it was a servitude like any other, and can
    be removed at any time if it was one that the neighbour had to grant. -/
theorem useless_way : Event.noLongerUseful.ends = false ∧ passageRemovable false = true := ⟨rfl, rfl⟩

/-- Whether a servitude granted on, or acquired for, land held by a tenant in *enfiteusi* or a usufructuary outlives
    that right. `endedByTermNonUseOrDevolution`: the *enfiteusi* ended by its term, by non-use or by devolution.
    [RD:1942:262 art. 1077] «Le servitu' costituite dall'enfiteuta sul fondo enfiteutico cessano quando l'enfiteusi si
    estingue per decorso del termine, per prescrizione o per devoluzione.»
    [RD:1942:262 art. 1078] «Le servitu' costituite dall'enfiteuta a favore del fondo enfiteutico non cessano con
    l'estinguersi dell'enfiteusi. Lo stesso vale per le servitu' costituite dall'usufruttuario a favore del fondo di cui
    ha l'usufrutto» `none`: the *enfiteusi* ended in another way, or a usufructuary burdened the land; the two articles
    do not speak of it. -/
def outlivesHolder (inFavourOfTheLand byEmphyteuta endedByTermNonUseOrDevolution : Bool) : Option Bool :=
  if inFavourOfTheLand then some true
  else if byEmphyteuta && endedByTermNonUseOrDevolution then some false
  else none

/-! ## Water by quantity -/

/-- Litres a second in this many modules, tenths and so on.
    [RD:1942:262 art. 1081] «Nelle servitu' in cui e' convenuta ed espressa una costante quantita' di acqua, la
    quantita' deve esprimersi in relazione al modulo.» «Esso e' un corpo d'acqua che scorre nella costante quantita' di
    cento litri al minuto secondo e si divide in decimi, centesimi e millesimi.» -/
def litresPerSecond (modules : Rat) : Rat := 100 * modules

/-- Whether a party can still complain that the intake gives too much or too little water. `formFixed`: the form of the
    mouth and of the works was settled; `years`: how long works built without that have been held.
    [RD:1942:262 art. 1082] «Quando, per la derivazione di una data e costante quantita' di acqua corrente, e' stata
    determinata la forma della bocca e dell'edificio derivatore, le parti non possono chiederne la modificazione per
    eccedenza deficienza d'acqua, salvo che l'eccedenza o la deficienza provenga da variazioni seguite
    nel canale dispensatore o nel corso delle acque in esso correnti. Se la forma non e' stata determinata, ma la bocca
    e l'edificio derivatore sono stati costruiti e posseduti per cinque anni, non e' neppure ammesso dopo tale tempo
    alcun reclamo delle parti per eccedenza o deficienza d'acqua, salvo nel caso di variazione seguita nel canale o nel
    corso delle acque.»
    [RD:1942:262 art. 1083] «Quando la quantita' d'acqua non e' stata determinata, ma la derivazione e' stata fatta per
    un dato scopo, s'intende concessa la quantita' necessaria per lo scopo medesimo» -/
def mayComplain (formFixed : Bool) (years : Nat) (canalOrFlowChanged : Bool) : Bool :=
  canalOrFlowChanged || (!formFixed && decide (years < 5))

/-- Whether the servient owner can have a servitude to draw water reduced, against fair compensation.
    [RD:1942:262 art. 1093] «per fatti indipendenti dalla volonta' del proprietario si verifica una diminuzione
    dell'acqua tale che essa non possa bastare alle esigenze del fondo servente, il proprietario di questo puo' chiedere
    una riduzione della servitu', avuto riguardo ai bisogni di ciascun fondo. In questo caso e' dovuta una congrua
    indennita' al proprietario del fondo dominante.» -/
def mayAskReduction (lessWater causedByServient enoughForServient : Bool) : Bool :=
  lessWater && !causedByServient && !enoughForServient

end ItalianLaw.Civil.Servitudes
