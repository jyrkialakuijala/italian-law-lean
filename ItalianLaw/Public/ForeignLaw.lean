import ItalianLaw.Core.OpenTexture
import ItalianLaw.Civil.ContractForm

/-!
# Contracts and torts with a foreign element: which court, which law

When Italian courts have jurisdiction, what an agreement on a foreign court or a foreign arbitration is worth, which law governs a
contract, whether the choice of a foreign law stands and what it cannot take away, the form of the contract, agents, promises,
securities and torts. L. 218/1995, artt. 3-12 and 57-63, and the Convention of Rome of 19 June 1980 to which art. 57 refers, printed
with L. 975/1984 (its articles are cited under the number of that act).

    COVERS L:1995:218 3-12, 57-63
    COVERS L:1984:975 1-17
    LEFT OUT L:1995:218 6: preliminary questions outside the jurisdiction are decided incidentally
    LEFT OUT L:1995:218 7: stay for a foreign case on a preliminary question, which the court may order but need not
    LEFT OUT L:1995:218 9: jurisdiction in non-contentious matters
    LEFT OUT L:1995:218 12: civil procedure in Italy follows Italian law; no agreement is concerned
    LEFT OUT L:1995:218 59: only securities other than bills, promissory notes and cheques, which have conventions of their own
    LEFT OUT L:1984:975 1: insurance of risks inside the Community, and details of the excluded matters
    LEFT OUT L:1984:975 4: a separable part of the contract that is closer to another country
    LEFT OUT L:1984:975 10: which questions the law of the contract governs (interpretation, performance, breach, limitation, nullity)
    LEFT OUT L:1984:975 12, 13: assignment of a claim and subrogation
    LEFT OUT L:1984:975 14: presumptions and means of proof

ACTS OF THE EUROPEAN UNION ARE NOT IN THE SOURCES. Regulations on jurisdiction, on the law of contracts and on the law of torts are
therefore not modelled, nor is what they would decide. Where such an act applies it goes first, and the answers of this module are
those of the national act and of the Convention only: [L:1984:975 art. 20] «non pregiudica l'applicazione delle disposizioni che, in
materie particolari, regolano i conflitti di leggi nel campo delle obbligazioni contrattuali e che sono contenute in atti emanati o da
emanarsi dalle istituzioni delle Comunita' europee». International conventions go first as well: [L:1995:218 art. 2] «Le disposizioni
della presente legge non pregiudicano l'applicazione delle convenzioni internazionali in vigore per l'Italia.»

Consumers: a choice of the law of a country outside the Union can be void, `Business.Consumers.foreignLawClauseVoid`. Seat of an
arbitration in Italy and foreign awards: Public/Arbitration, Public/SpecialArbitration. Contracts of cohabitation:
Family/CohabitationContracts. Whether a foreign judgment is recognized (artt. 64 ff.) is not modelled.
-/

namespace ItalianLaw.Public.ForeignLaw

open ItalianLaw.Core

/-- A country, by name. -/
abbrev Country := String

/-! ## Jurisdiction -/

structure Suit where
  /-- The defendant has his domicile or residence in Italy. -/
  defendantInItaly : Bool
  /-- He has a representative in Italy who may appear in court for him (art. 77 of the code of civil procedure). -/
  representativeInItaly : Bool
  /-- Another provision gives jurisdiction. -/
  otherProvision : Bool
  /-- The matter is one of the Convention of Brussels of 1968. -/
  conventionMatter : Bool
  /-- A criterion of its sections 2, 3 and 4 points to Italy. -/
  conventionCriterion : Bool
  /-- A criterion of the territorial competence points to a place in Italy. -/
  venueInItaly : Bool
  /-- An action on a right in immovable property abroad. -/
  foreignLand : Bool
  deriving DecidableEq, Repr

/-- Jurisdiction without any agreement.
    [L:1995:218 art. 3] «La giurisdizione italiana sussiste quando il convenuto e' domiciliato o residente in Italia o vi ha un
    rappresentante che sia autorizzato a stare in giudizio a norma dell'articolo 77 del codice di procedura civile e negli altri casi in
    cui e' prevista dalla legge.»
    [L:1995:218 art. 3] «in base ai criteri stabiliti dalle sezioni 2, 3 e 4 del titolo II della Convenzione», «anche allorche' il
    convenuto non sia domiciliato nel territorio di uno Stato contraente, quando si tratti di una delle materie comprese nel campo di
    applicazione della Convenzione. Rispetto alle altre materie la giurisdizione sussiste anche in base ai criteri stabiliti per la
    competenza per territorio.»
    One such criterion, in the wording of 1968: [L:1971:804 art. 5] «in materia contrattuale, davanti al giudice del luogo in cui
    l'obbligazione dedotta in giudizio e' stata o deve essere eseguita». Later changes, to
    which art. 3 refers too, are not printed there: whether a criterion is met is an input.
    National answer only: an act of the European Union goes before it (see the header). -/
def Suit.byStatute (s : Suit) : Bool :=
  s.defendantInItaly || s.representativeInItaly || s.otherProvision ||
    (if s.conventionMatter then s.conventionCriterion else s.venueInItaly)

/-- In a matter of the Convention the general rules on the territorial competence give no jurisdiction: its criteria take their
    place. -/
theorem venue_does_not_help_in_convention_matters (s : Suit) (h : s.conventionMatter = true) (v : Bool) :
    ({ s with venueInItaly := v } : Suit).byStatute = s.byStatute := by simp [Suit.byStatute, h]

/-- Agreement to accept the Italian courts, or appearance before them.
    [L:1995:218 art. 4] «Quando non vi sia giurisdizione in base all'articolo 3, essa nondimeno sussiste se le parti l'abbiano
    convenzionalmente accettata e tale accettazione sia provata per iscritto, ovvero il convenuto compaia nel processo senza eccepire il
    difetto di giurisdizione nel primo atto difensivo.»
    National answer only: an act of the European Union goes before it (see the header). -/
def accepted (agreed provedInWriting appearsWithoutObjection : Bool) : Bool :=
  (agreed && provedInWriting) || appearsWithoutObjection

/-- Agreement on a foreign court or on arbitration abroad. -/
structure Derogation where
  /-- The clause takes the case from the Italian courts. Whether one that only names a foreign court, without calling it exclusive,
      does so the article does not say. -/
  derogates : Bool
  provedInWriting : Bool
  /-- The case is about rights that the parties may dispose of. -/
  disposable : Bool
  /-- The court or the arbitrators decline or cannot hear the case. -/
  declined : Bool
  deriving DecidableEq, Repr

/-- Whether the derogation has effect.
    [L:1995:218 art. 4] «La giurisdizione italiana puo' essere convenzionalmente derogata a favore di un giudice straniero o di un
    arbitrato estero se la deroga e' provata per iscritto e la causa verte su diritti disponibili. 3. La deroga e' inefficace se il
    giudice o gli arbitri incaricati declinano la giurisdizione o comunque non possono conoscere della causa.»
    National answer only: an act of the European Union goes before it (see the header). -/
def Derogation.effective (d : Derogation) : Bool := d.derogates && d.provedInWriting && d.disposable && !d.declined

/-- No agreement leaves a party without a judge: if the foreign court or the arbitrators decline, the derogation falls. -/
theorem declined_forum_gives_case_back (d : Derogation) (h : d.declined = true) : d.effective = false := by
  simp [Derogation.effective, h]

/-- The same against the party who did not write the general conditions or the form: a specific approval in writing is needed too.
    [RD:1942:262 art. 1341] «clausole compromissorie o deroghe alla competenza dell'autorita' giudiziaria»
    Reading adopted: a derogation from the jurisdiction is one from the «competenza dell'autorita' giudiziaria»; the other reading limits
    these words to the competence among Italian courts.
    With a consumer the rules on unfair terms come in addition (letters t and u of `Business.Consumers.Listed`); for labour contracts the act
    has no rule on the derogation.
    National answer only: an act of the European Union goes before it (see the header). -/
def Derogation.binds (d : Derogation) (t : Civil.ContractForm.Term) : Bool :=
  d.effective && { t with listed := some .jurisdiction }.effective

/-- Whether the Italian courts have jurisdiction; `none`: there are both a derogation with effect and an acceptance.
    [L:1995:218 art. 5] «La giurisdizione italiana non sussiste rispetto ad azioni reali aventi ad oggetto beni immobili situati
    all'estero.»
    [L:1995:218 art. 8] «Tuttavia la giurisdizione sussiste se i fatti e le norme che la determinano sopravvengono nel corso del
    processo.»: the facts are those of any day of the case.
    Reading adopted: for land abroad no acceptance helps, since art. 11 lets the court raise this of its own motion; the other reading is
    that art. 4 applies here too. A defendant who appears in spite of a derogation and does not object: art. 4 speaks of his
    appearance only where art. 3 gives no jurisdiction, but art. 11 (`whoMayObject`) then leaves nobody to object; hence `none`.
    National answer only: an act of the European Union goes before it (see the header). -/
def Suit.jurisdiction (s : Suit) (acceptance : Bool) (d : Option Derogation) : Option Bool :=
  if s.foreignLand then some false
  else if d.any Derogation.effective then (if acceptance then none else some false)
  else some (s.byStatute || acceptance)

theorem land_abroad_never (s : Suit) (a : Bool) (d : Option Derogation) (h : s.foreignLand = true) :
    s.jurisdiction a d = some false := by simp [Suit.jurisdiction, h]

inductive Objector where
  | defendant | court | nobody
  deriving DecidableEq, Repr

/-- Who may raise the lack of jurisdiction, at any stage. When the court may, the defendant who appeared without accepting may too.
    [L:1995:218 art. 11] «Il difetto di giurisdizione puo' essere rilevato, in qualunque stato e grado del processo, soltanto dal convenuto
    costituito che non abbia espressamente o tacitamente accettato la giurisdizione italiana. E' rilevato dal giudice d'ufficio, sempre in
    qualunque stato e grado del processo, se il convenuto e' contumace, se ricorre l'ipotesi di cui all'articolo 5, ovvero se la
    giurisdizione italiana e' esclusa per effetto di una norma internazionale.» -/
def whoMayObject (inDefault foreignLand excludedByInternationalRule hasAccepted : Bool) : Objector :=
  if inDefault || foreignLand || excludedByInternationalRule then .court else if hasAccepted then .nobody else .defendant

/-- Interim measures can be had in Italy even if the merits belong abroad.
    [L:1995:218 art. 10] «In materia cautelare, la giurisdizione italiana sussiste quando il provvedimento deve essere eseguito in Italia o
    quando il giudice italiano ha giurisdizione nel merito.»
    National answer only: an act of the European Union goes before it (see the header). -/
def interimJurisdiction (executedInItaly jurisdictionOnMerits : Bool) : Bool := executedInItaly || jurisdictionOnMerits

/-- What an Italian court does when the same case was already pending abroad; `none`: whether the foreign decision could have effect in
    Italy is not assessed.
    [L:1995:218 art. 7] «se ritiene che il provvedimento straniero possa produrre effetto per l'ordinamento italiano, sospende il
    giudizio»
    National answer only: an act of the European Union goes before it (see the header). -/
def staysForForeignCase (pleaded earlierAbroad : Bool) (effectInItalyPossible : Finding) : Option Bool :=
  if pleaded && earlierAbroad then effectInItalyPossible.decide true false else some false

/-! ## Law of the contract -/

/-- Matters outside the Convention. [L:1984:975 art. 1] «alle questioni di stato e di capacita' delle persone fisiche, fatto salvo
    l'articolo 11», «testamenti e successioni», «regimi matrimoniali», «ai compromessi, alle clausole compromissorie e alle convenzioni sul
    foro competente», «alle questioni inerenti al diritto delle societa', associazioni e persone giuridiche», «alla prova e alla procedura,
    fatto salvo l'articolo 14» -/
inductive Outside where
  | statusAndCapacity | wills | matrimonialProperty | familyDuties | negotiableInstruments | arbitrationAndForum | companyLaw
  | powerToBindPrincipal | trusts | proofAndProcedure
  deriving DecidableEq, Repr

/-- Whether the rules below apply. `contractsAfter`: concluded after the Convention came into force for Italy.
    [L:1995:218 art. 57] «Le obbligazioni contrattuali sono in ogni caso regolate dalla Convenzione di Roma del 19 giugno 1980»,
    «senza pregiudizio delle altre convenzioni internazionali, in quanto applicabili»
    [L:1984:975 art. 2] «La legge designata dalla presente convenzione si applica anche se e' la legge di uno Stato non contraente.»
    [L:1984:975 art. 17] «ai contratti conclusi dopo la sua entrata in vigore in questo Stato»
    `unionAct`: an act of the European Union governs the contract, see the header; then the answer is negative for this module only, and
    does not mean that the law cannot be chosen. -/
def conventionApplies (outside : Option Outside) (contractAfter unionAct : Bool) : Bool :=
  outside.isNone && contractAfter && !unionAct

/-- Facts that decide the law of a contract without a choice. -/
structure Links where
  /-- Country of the party who owes the characteristic performance (habitual residence or central administration; for a business its main
      place, or the place from which the performance is due); `none`: that performance cannot be determined. -/
  performer : Option Country
  /-- Country of the immovable, if the contract is on a right in it or on its use. -/
  immovable : Option Country
  /-- For the carriage of goods: main place of the carrier, and whether loading, unloading or the main place of the sender is in the same
      country. -/
  carrier : Option (Country × Bool)
  /-- Another country with which the contract is more closely connected, as found from all circumstances. -/
  closer : Option Country
  deriving DecidableEq, Repr

/-- Law of the contract if the parties chose none; `none`: the closest connection must be found by the court without a presumption.
    [L:1984:975 art. 4] «il contratto e' regolato dalla legge del paese col quale presenta il collegamento piu' stretto»
    [L:1984:975 art. 4] «Salvo quanto disposto dal paragrafo 5, si presume che il contratto presenti il collegamento piu' stretto col paese
    in cui la parte che deve fornire la prestazione caratteristica ha, al momento della conclusione del contratto, la propria residenza
    abituale»
    [L:1984:975 art. 4] «si presume, in deroga al paragrafo 2, che il contratto presenti il collegamento piu' stretto con il paese in cui
    l'immobile e' situato»
    [L:1984:975 art. 4] «La presunzione del paragrafo 2 non vale per il contratto di trasporto di merci.»
    [L:1984:975 art. 4] «Le presunzioni dei paragrafi 2, 3 e 4 vengono meno quando dal complesso delle circostanze risulta che il contratto
    presenta un collegamento» closer «con un altro paese».
    National answer only: an act of the European Union goes before it (see the header). -/
def Links.law (l : Links) : Option Country :=
  l.closer.or <| l.immovable.or <| match l.carrier with
    | some (c, coincides) => if coincides then some c else none
    | none => l.performer

/-- Law of the contract. `chosen`: the law chosen, expressly or with reasonable certainty, at any time; a later choice does not harm the rights of
    third persons. Without a choice this is not the rule for a consumer or a worker: see `ConsumerContract.lawWithoutChoice` and
    `Work.lawWithoutChoice`; with one, see `protectedBy`. Only if `conventionApplies`.
    [L:1984:975 art. 3] «Il contratto e' regolato dalla legge scelta dalle parti. La scelta dev'essere espressa, o risultare in modo
    ragionevolmente certo dalle disposizioni del contratto o dalle circostanze. Le parti possono designare la legge applicabile a tutto il
    contratto, ovvero a una parte soltanto di esso. 2. Le parti possono convenire, in qualsiasi momento, di sottoporre il contratto ad una
    legge diversa»
    [L:1984:975 art. 15] «ad esclusione delle norme di diritto internazionale privato»: the law named does not send on to another one.
    National answer only: an act of the European Union goes before it (see the header). -/
def contractLaw (chosen : Option Country) (l : Links) : Option Country := chosen.or l.law

/-- A choice needs no connection with the country chosen. -/
theorem choice_decides (c : Country) (l : Links) : contractLaw (some c) l = some c := by simp [contractLaw]

/-- A lease of a house in Italy between two foreigners who chose nothing is under Italian law, unless it is closer to another country. -/
theorem lease_of_italian_house (l : Links) (h : l.immovable = some "Italy") (hc : l.closer = none) :
    contractLaw none l = some "Italy" := by simp [contractLaw, Links.law, h, hc]

/-! ### What the choice cannot take away -/

/-- How a consumer came to a contract for goods, services or their financing, for a use outside his profession. -/
structure ConsumerContract where
  home : Country
  /-- A specific proposal or advertising came first in his country, and he did there what was needed to conclude. -/
  approachedAtHome : Bool
  /-- The other party or its agent received the order in his country. -/
  orderTakenAtHome : Bool
  /-- A sale of goods on a journey that the seller arranged in order to sell. -/
  sellersJourney : Bool
  /-- A contract of carriage. -/
  carriage : Bool
  /-- Services due only outside his country. -/
  servicesOnlyAbroad : Bool
  /-- Carriage and lodging for one price. -/
  packageTravel : Bool
  deriving DecidableEq, Repr

/-- Whether the special article for consumers applies.
    [L:1984:975 art. 5] «se la conclusione del contratto e' stata preceduta in tale paese da una proposta specifica o da una pubblicita' e
    se il consumatore ha compiuto nello stesso paese gli atti necessari per la conclusione del contratto»
    [L:1984:975 art. 5] «se l'altra parte o il suo rappresentante ha ricevuto l'ordine del consumatore nel paese di residenza», «a
    condizione che il viaggio sia stato organizzato dal venditore per incitare il consumatore a concludere una vendita»
    [L:1984:975 art. 5] «Il presente articolo non si applica: a) al contratto di trasporto; b) al contratto di fornitura di servizi quando i
    servizi dovuti al consumatore devono essere forniti esclusivamente in un paese diverso da quello in cui egli risiede abitualmente. 5. In
    deroga al paragrafo 4, il presente articolo si applica al contratto che prevede per un prezzo globale prestazioni combinate di
    trasporto e di alloggio.» -/
def ConsumerContract.protected (c : ConsumerContract) : Bool :=
  (c.approachedAtHome || c.orderTakenAtHome || c.sellersJourney) && (c.packageTravel || !(c.carriage || c.servicesOnlyAbroad))

/-- Law of a consumer's contract without a choice.
    [L:1984:975 art. 5] «In deroga all'articolo 4 ed in mancanza di scelta effettuata a norma dell'articolo 3, tali contratti sono sottoposti
    alla legge del paese nel quale il consumatore ha la sua residenza abituale»
    National answer only: an act of the European Union goes before it (see the header). -/
def ConsumerContract.lawWithoutChoice (c : ConsumerContract) (l : Links) : Option Country :=
  if c.protected then some c.home else l.law

/-- Where a worker works. -/
structure Work where
  /-- Country in which he usually works, also when sent elsewhere for a time; `none`: no single country. -/
  usualPlace : Option Country
  hiredFrom : Country
  /-- Another country with a closer connection, as found from all circumstances. -/
  closer : Option Country
  deriving DecidableEq, Repr

/-- Law of a contract of employment without a choice.
    [L:1984:975 art. 6] «In deroga all'articolo 4 ed in mancanza di scelta a norma dell'articolo 3, il contratto di lavoro e' regolato: a)
    dalla legge del paese in cui il lavoratore, in esecuzione del contratto compie abitualmente il suo lavoro, anche se
    e' inviato temporaneamente in un altro paese, oppure b) dalla legge del paese dove si trova la sede che ha proceduto ad assumere il
    lavoratore, qualora questi non compia abitualmente il suo lavoro in uno stesso paese, a meno che non risulti dall'insieme delle
    circostanze che il contratto di lavoro presenta un collegamento piu' stretto con un altro paese. In questo caso si applica la legge di
    quest'altro paese.»
    National answer only: an act of the European Union goes before it (see the header). -/
def Work.lawWithoutChoice (w : Work) : Country := w.closer.getD (w.usualPlace.getD w.hiredFrom)

/-- Who the weaker party is, if any. -/
inductive Party where
  | consumer (c : ConsumerContract)
  | worker (w : Work)
  | other
  deriving DecidableEq, Repr

/-- Countries whose mandatory rules stay in force in spite of the choice of another law. `allElsewhere`: the only country to which all
    other facts belong when the choice is made, if there is one.
    [L:1984:975 art. 3] «qualora nel momento della scelta tutti gli altri dati di fatto si riferiscano a un unico paese»
    [L:1984:975 art. 5] «In deroga all'articolo 3, la scelta ad opera delle parti della legge applicabile non puo' aver per risultato di privare il consumatore della
    protezione garantitagli dalle disposizioni imperative della legge del paese nel quale risiede abitualmente»
    [L:1984:975 art. 6] «In deroga all'articolo 3, nei contratti di lavoro, la scelta della legge applicabile ad opera delle parti non vale a privare il lavoratore della protezione
    assicuratagli dalle norme imperative della legge che regolerebbe il contratto, in mancanza di scelta»
    Which rules are mandatory, and whether the chosen law protects less, is for the reader of those laws.
    National answer only: an act of the European Union goes before it (see the header). -/
def protectedBy (p : Party) (allElsewhere : Option Country) : List Country :=
  allElsewhere.toList ++ match p with
    | .consumer c => if c.protected then [c.home] else []
    | .worker w => [w.lawWithoutChoice]
    | .other => []

/-- Two businesses that choose a foreign law for a contract with links to more than one country keep no
    protection of their own law under these three articles; overriding rules and public policy remain (`foreignRuleApplied`). -/
theorem businesses_bound_by_choice : protectedBy .other none = [] := rfl

/-- An employee who usually works in Italy keeps the mandatory rules of Italian law whatever law the contract names, unless the contract is
    closer to another country. -/
theorem worker_in_italy (w : Work) (h : w.usualPlace = some "Italy") (hc : w.closer = none) (a : Option Country) :
    "Italy" ∈ protectedBy (.worker w) a := by simp [protectedBy, Work.lawWithoutChoice, h, hc]

/-- Whether a rule of the foreign law of the contract is applied. `overridingItalian`: an Italian rule that governs the case whatever law applies;
    `againstPublicPolicy`: manifestly incompatible with public policy; `none` while that is not assessed. Overriding rules of a third
    country may be given effect as well, but need not: [L:1984:975 art. 7] «potra' essere data efficacia».
    [L:1984:975 art. 7] «La presente convenzione non puo' impedire l'applicazione delle norme in vigore nel paese del giudice, le quali
    disciplinano imperativamente il caso concreto indipendentemente dalla legge che regola il contratto.»
    [L:1984:975 art. 16] «puo' essere esclusa solo se tale applicazione sia manifestamente incompatibile con l'ordine pubblico del foro»
    The same holds for the laws found by artt. 58 to 63, but there it is enough that the effects are contrary to public policy:
    [L:1995:218 art. 16] «La legge straniera non e' applicata se i suoi effetti sono contrari all'ordine pubblico.»
    [L:1995:218 art. 17] «E' fatta salva la prevalenza sulle disposizioni che seguono delle norme italiane che, in considerazione del loro
    oggetto e del loro scopo, debbono essere applicate nonostante il richiamo alla legge straniera.»
    National answer only: an act of the European Union goes before it (see the header). -/
def foreignRuleApplied (overridingItalian : Bool) (againstPublicPolicy : Finding) : Option Bool :=
  if overridingItalian then some false else againstPublicPolicy.decide false true

/-! ### Consent, form, capacity -/

/-- Whether the clause that chooses the law, or any other, is valid is judged by the law that would apply if it were. A party may refer
    to the law of his habitual residence to show that he did not consent, if the other result is unreasonable.
    [L:1984:975 art. 8] «L'esistenza e la validita' del contratto o di una sua disposizione si stabiliscono in base alla legge che sarebbe
    applicabile in virtu' della presente convenzione se il contratto o la disposizione fossero validi.»
    [L:1984:975 art. 8] «puo' riferirsi alla legge del paese in cui ha la sua residenza abituale, se dalle circostanze risulti che non sarebbe
    ragionevole stabilire l'effetto del comportamento di questo contraente secondo la legge prevista nel paragrafo 1»
    National answer only: an act of the European Union goes before it (see the header). -/
def consentGiven (byLawOfContract byLawOfHome : Bool) (unreasonable : Finding) : Option Bool :=
  if byLawOfContract && !byLawOfHome then unreasonable.decide false true else some byLawOfContract

/-- Which laws find the form of the contract sufficient. -/
structure FormTest where
  bySubstance : Bool
  /-- By the law of the place where it was concluded; if the parties were in different countries, by the law of one of them. The country
      of an agent counts, not that of his principal. -/
  byPlace : Bool
  /-- By the law of the habitual residence of the consumer. -/
  byConsumersHome : Bool
  /-- By the rules of form of the country of the immovable that are mandatory whatever the place and the law of the contract; true if there
      are none. -/
  byLandRules : Bool
  deriving DecidableEq, Repr

/-- Whether the contract is valid as to form.
    [L:1984:975 art. 9] «se soddisfa i requisiti di forma della legge che ne regola la sostanza in forza della presente convenzione o della
    legge di uno di questi paesi»
    [L:1984:975 art. 9] «I paragrafi da 1 a 4 non si applicano ai contratti cui si applica l'articolo 5, conclusi nelle circostanze enunciate
    nell'articolo 5, paragrafo 2. La forma di questi contratti e' regolata dalla legge del paese in cui il consumatore ha la sua residenza abituale.»
    [L:1984:975 art. 9] «In deroga ai paragrafi da 1 a 4, qualsiasi contratto che ha per oggetto un diritto reale su un immobile o un diritto
    di utilizzazione di un immobile e' sottoposto alle regole imperative di forma della legge del paese in cui l'immobile e' situato»
    Reading adopted: such mandatory rules of form are added to those of the first four paragraphs; the other reading is that they alone
    decide.
    National answer only: an act of the European Union goes before it (see the header). -/
def FormTest.valid (f : FormTest) (consumer immovable : Bool) : Bool :=
  if consumer then f.byConsumersHome else (f.bySubstance || f.byPlace) && (!immovable || f.byLandRules)

/-- Except for consumers and land, the law that is more lenient on form is enough. -/
theorem lenient_law_enough (f : FormTest) : f.valid false false = (f.bySubstance || f.byPlace) := by simp [FormTest.valid]

/-- A person capable by the law of the country where both parties were may plead incapacity by another law only against a party who knew of
    it or was imprudent.
    [L:1984:975 art. 11] «soltanto se, al momento della conclusione del contratto, l'altra parte contraente era a conoscenza di tale
    incapacita' o l'ha ignorata soltanto per imprudenza da parte sua»
    National answer only: an act of the European Union goes before it (see the header). -/
def mayPleadIncapacity (sameCountry capableThere otherKnewOrImprudent : Bool) : Option Bool :=
  if sameCountry && capableThere then some otherKnewOrImprudent else none

/-! ## Agents, promises, securities -/

/-- Law of the authority of an agent, towards third persons and the principal. `seat`: country of his place of business.
    [L:1995:218 art. 60] «La rappresentanza volontaria e' regolata dalla legge dello Stato in cui il rappresentante ha la propria sede d'affari
    sempre che egli agisca a titolo professionale e che tale sede sia conosciuta o conoscibile dal terzo. In assenza di tali condizioni si
    applica la legge dello Stato in cui il rappresentante esercita in via principale i suoi poteri nel caso concreto.» -/
def authorityLaw (professional seatKnowable : Bool) (seat usedMainlyIn : Country) : Country :=
  if professional && seatKnowable then seat else usedMainlyIn

/-- Form of the act that gives the authority. [L:1995:218 art. 60] «e' valido, quanto alla forma, se considerato tale dalla legge che ne
    regola la sostanza oppure dalla legge dello Stato in cui e' posto in essere» -/
def authorityFormValid (byItsLaw byPlace : Bool) : Bool := byItsLaw || byPlace

/-- [L:1995:218 art. 58] «La promessa unilaterale e' regolata dalla legge dello Stato in cui viene manifestata.» -/
def promiseLaw (declaredIn : Country) : Country := declaredIn

/-- Law of a security other than a bill of exchange, a promissory note or a cheque. `mainObligation`: false for the others in it.
    [L:1995:218 art. 59] «Gli altri titoli di credito sono regolati dalla legge dello Stato in cui il titolo e' stato emesso.», «sono regolate
    dalla legge dello Stato in cui ciascuna e' stata assunta» -/
def securityLaw (mainObligation : Bool) (issuedIn assumedIn : Country) : Country := if mainObligation then issuedIn else assumedIn

/-! ## Obligations without a contract -/

/-- Management of another's affairs, enrichment without cause, undue payment and other statutory obligations.
    [L:1995:218 art. 61] «sono sottoposti alla legge dello Stato in cui si e' verificato il fatto da cui deriva l'obbligazione»
    National answer only: an act of the European Union goes before it (see the header). -/
def statutoryObligationLaw (factIn : Country) : Country := factIn

/-- Law of a tort. `common`: the country of which all persons involved are citizens and in which they live, if there is one.
    [L:1995:218 art. 62] «La responsabilita' per fatto illecito e' regolata dalla legge dello Stato in cui si e' verificato l'evento. Tuttavia
    il danneggiato puo' chiedere l'applicazione della legge dello Stato in cui si e' verificato il fatto che ha causato il danno. 2. Qualora il
    fatto illecito coinvolga soltanto cittadini di un medesimo Stato in esso residenti, si applica la legge di tale Stato.»
    Reading adopted: the second paragraph goes before the request of the injured person; the other reading leaves him the choice there
    too.
    National answer only: an act of the European Union goes before it (see the header). -/
def tortLaw (event cause : Country) (injuredAsksForCause : Bool) (common : Option Country) : Country :=
  common.getD (if injuredAsksForCause then cause else event)

/-- An accident abroad between persons who are all Italian and live in Italy is under Italian law. -/
theorem italians_abroad (e c : Country) (a : Bool) : tortLaw e c a (some "Italy") = "Italy" := rfl

inductive ProductChoice where
  | producersCountry | countryOfPurchase
  deriving DecidableEq, Repr

/-- Whether the injured person may have damage by a product judged by the law he chose.
    [L:1995:218 art. 63] «a scelta del danneggiato, dalla legge dello Stato in cui si trova il domicilio o l'amministrazione del produttore,
    oppure da quella dello Stato in cui il prodotto e' stato acquistato, a meno che il produttore provi che il prodotto vi e' stato immesso
    in commercio senza il suo consenso»
    National answer only: an act of the European Union goes before it (see the header). -/
def productChoiceOpen (c : ProductChoice) (producerProvesNoConsentThere : Bool) : Bool :=
  c == .producersCountry || !producerProvesNoConsentThere

end ItalianLaw.Public.ForeignLaw
