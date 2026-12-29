import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Arbitration of company and labour disputes, and foreign awards

Special rules beside those of Public/Arbitration: clauses in the statutes of companies (*codice di procedura civile*, artt.
838-bis to 838-quinquies), arbitration of the disputes of art. 409 on employment, agency, coordinated work and farm contracts (artt.
412 to 412-quater, and L. 183/2010, art. 31), and foreign awards (artt. 839, 840).

    COVERS RD:1940:1443 409-412, 838-840
    COVERS L:2010:183 31
    LEFT OUT RD:1940:1443 409: which disputes are labour disputes is an input, see Public/Arbitration
    LEFT OUT RD:1940:1443 838-quater: decision by the law and not in equity, in `Public.Arbitration.standard`
    LEFT OUT RD:1940:1443 839: which court is asked, and the documents
    LEFT OUT RD:1940:1443 410, 411: the attempt at conciliation, its commission and its record
    LEFT OUT RD:1940:1443 412-quater: course of the procedure before the panel and its terms, liquidation of the costs
    LEFT OUT RD:1940:1443 838-ter: filing of the request, joining of others and suspension of resolutions in company cases
    LEFT OUT RD:1940:1443 840: procedure of the opposition and its suspension; incapacity of a party and the grounds of refusal 2 to 5
    LEFT OUT RD:1940:1443 840-bis, 840-ter, 840-quater, 840-quinquies, 840-sexies, 840-septies, 840-octies: class actions, no arbitration
    LEFT OUT RD:1940:1443 840-novies, 840-decies, 840-undecies, 840-duodecies, 840-terdecies: class actions, no arbitration
    LEFT OUT RD:1940:1443 840-quaterdecies, 840-quinquiesdecies, 840-sexiesdecies: class actions, no arbitration
    LEFT OUT L:2010:183 31: new wording of articles of the code, certification bodies as arbitrators, decree in place of the agreements

For the time limits see Public/Arbitration. An arbitration clause in the general conditions of an agency contract needs a specific
approval in writing as well (`Public.Arbitration.clauseBinds`). The changes of company clauses by D.Lgs. 149/2022 apply from the days
in `Public.Arbitration.changesOf2022Apply`; what held before is not printed. International conventions are not modelled.
-/

namespace ItalianLaw.Public.SpecialArbitration

open ItalianLaw.Core

/-! ## Clauses in the statutes of companies -/

structure StatutoryClause where
  /-- The company resorts to the market of risk capital (art. 2325-bis of the Civil Code). -/
  riskCapitalMarket : Bool
  /-- All arbitrators are named by somebody outside the company. -/
  allNamedByOutsider : Bool
  /-- Number of the arbitrators and way of naming them are stated. -/
  numberAndWayStated : Bool
  deriving DecidableEq, Repr

/-- Whether the clause stands; `none`: number or way are missing, for which the article names no consequence.
    Reading adopted: a company that resorts to the market of risk capital can have no such clause; the other reading is that it is only
    outside this article, and art. 808 stays open to it.
    [RD:1940:1443 art. 838-bis] «Gli atti costitutivi delle societa', ad eccezione di quelle che fanno ricorso al mercato del capitale
    di rischio a norma dell'articolo 2325-bis del codice civile, possono, mediante clausole compromissorie, prevedere la devoluzione ad
    arbitri»
    [RD:1940:1443 art. 838-bis] «La clausola deve prevedere il numero e le modalita' di nomina degli arbitri, conferendo in ogni caso, a
    pena di nullita', il potere di nomina di tutti gli arbitri a soggetto estraneo alla societa'.» -/
def StatutoryClause.stands (c : StatutoryClause) : Option Bool :=
  if c.riskCapitalMarket || !c.allNamedByOutsider then some false else if c.numberAndWayStated then some true else none

/-- The usual clause, each side names one arbitrator, is void in the statutes of a company. -/
theorem each_side_names_one_is_void (m s : Bool) : StatutoryClause.stands ⟨m, false, s⟩ = some false := by
  simp [StatutoryClause.stands]

/-- Whether a dispute may be covered by such a clause. `concernsOffice`: brought by or against directors, liquidators or auditors;
    `clauseNamesOffice`: the deed says that the clause covers them.
    [RD:1940:1443 art. 838-bis] «controversie insorgenti tra i soci ovvero tra i soci e la societa' che abbiano ad oggetto diritti
    disponibili relativi al rapporto sociale», «Gli atti costitutivi possono prevedere che la clausola abbia ad oggetto controversie
    promosse da amministratori, liquidatori e sindaci ovvero nei loro confronti e, in tal caso, essa, a seguito dell'accettazione
    dell'incarico, e' vincolante per costoro. Non possono essere oggetto di clausola compromissoria le controversie nelle quali la legge
    prevede l'intervento obbligatorio del pubblico ministero.» -/
def statutoryClauseCovers (disposable concernsOffice clauseNamesOffice publicProsecutor : Bool) : Bool :=
  disposable && !publicProsecutor && (!concernsOffice || clauseNamesOffice)

/-- Majority to put such a clause into the deed or to take it out.
    [RD:1940:1443 art. 838-bis] «devono essere approvate dai soci che rappresentino almeno i due terzi del capitale sociale» -/
def clauseChangeApproved (inFavour capital : NatCents) : Prop := 2 * capital ≤ 3 * inFavour

instance (f c : NatCents) : Decidable (clauseChangeApproved f c) := inferInstanceAs (Decidable (_ ≤ _))

/-- Exactly two thirds is enough. -/
theorem two_thirds_is_enough (k : Nat) : clauseChangeApproved (2 * k) (3 * k) := by
  unfold clauseChangeApproved; dsimp only [NatCents]; omega

/-- Last day for absent or dissenting members to withdraw.
    [RD:1940:1443 art. 838-bis] «I soci assenti o dissenzienti possono, entro i successivi novanta giorni, esercitare il diritto di
    recesso.» From which day (approval or entry in the register) the text does not say more clearly: `change` is an input. -/
def withdrawalBy (change : Date) : Date := plainExpiry change (.days 90)

/-- Companies whose deed may leave deadlocks between directors to third persons.
    [RD:1940:1443 art. 838-quinquies] «Gli atti costitutivi delle societa' a responsabilita' limitata e delle societa' di persone possono
    anche contenere clausole con le quali si deferiscono ad uno o piu' terzi i contrasti tra coloro che hanno il potere di
    amministrazione in ordine alle decisioni da adottare nella gestione della societa'.» -/
def deadlockClauseAllowed (limitedLiabilityCompanyOrPartnership : Bool) : Option Bool :=
  if limitedLiabilityCompanyOrPartnership then some true else none

/-! ## Labour contracts -/

structure LabourClause where
  /-- Provided for by agreements between confederations or collective contracts of the comparatively most representative national
      organizations. -/
  collectiveBasis : Bool
  /-- Certified by a body of art. 76 of D.Lgs. 276/2003. -/
  certified : Bool
  /-- Day of the labour contract. -/
  hired : Date
  /-- Last day of a trial period, if there is one. -/
  trialEnds : Option Date
  /-- Day on which the clause was signed. -/
  signed : Date

/-- First day on which the clause may be signed.
    [L:2010:183 art. 31] «La clausola compromissoria non puo' essere pattuita e sottoscritta prima della conclusione del periodo di prova,
    ove previsto, ovvero se non siano trascorsi almeno trenta giorni dalla data di stipulazione del contratto di lavoro, in tutti gli
    altri casi.» Reading adopted: with a trial period the clause may be signed from the day after its last day. -/
def LabourClause.signableFrom (c : LabourClause) : Date :=
  match c.trialEnds with
  | some d => d.addDays 1
  | none => c.hired.addDays 30

/-- Whether the clause, in a contract of art. 409, may be agreed as it was.
    [L:2010:183 art. 31] «le parti contrattuali possono pattuire clausole compromissorie di cui all'articolo 808 del codice di procedura
    civile che rinviano alle modalita' di espletamento dell'arbitrato di cui agli articoli 412 e 412-quater del codice di procedura civile,
    solo ove cio' sia previsto da accordi interconfederali o contratti collettivi di lavoro»
    [L:2010:183 art. 31] «La clausola compromissoria, a pena di nullita', deve essere certificata»
    Nullity is named for the missing certificate; for the other two conditions the paragraph says only that the clause «non puo'» be
    signed. Until there are such agreements a decree may provide, «fatta salva la possibilita' di integrazioni e deroghe»: whether there
    is one is part of `collectiveBasis`. The paragraph is about clauses that refer to the ways of artt. 412 and 412-quater; for a clause
    that refers to none of them `Arbitration.Dispute.arbitrable` applies, and whether it needs the certificate too is left open. -/
def LabourClause.allowed (c : LabourClause) : Bool :=
  c.collectiveBasis && c.certified && decide (c.signableFrom ≤ c.signed)

/-- Whether a dispute falls under the clause. [L:2010:183 art. 31] «La clausola compromissoria non puo' riguardare controversie relative
    alla risoluzione del contratto di lavoro.» -/
def LabourClause.reaches (c : LabourClause) (aboutTermination : Bool) : Bool := c.allowed && !aboutTermination

/-- Without a trial period: a clause signed with the labour contract is not allowed, one signed thirty days later is. -/
theorem clause_signed_at_hiring :
    LabourClause.allowed ⟨true, true, ⟨2026, 3, 2⟩, none, ⟨2026, 3, 2⟩⟩ = false ∧
    LabourClause.allowed ⟨true, true, ⟨2026, 3, 2⟩, none, ⟨2026, 4, 1⟩⟩ = true := by decide

/-- Ways in which a dispute of art. 409 may be decided by arbitrators once it has arisen.
    [RD:1940:1443 art. 412] «possono accordarsi per la risoluzione della lite, affidando alla commissione di conciliazione il mandato a
    risolvere in via arbitrale la controversia»
    [RD:1940:1443 art. 412-ter] «possono essere svolti altresi' presso le sedi e con le modalita' previste dai contratti collettivi
    sottoscritti dalle associazioni sindacali maggiormente rappresentative»
    [RD:1940:1443 art. 412-quater] «Ferma restando la facolta' di ciascuna delle parti di adire l'autorita' giudiziaria e di avvalersi
    delle procedure di conciliazione e di arbitrato previste dalla legge», the dispute may be brought «innanzi al collegio di
    conciliazione e arbitrato irrituale» -/
inductive LabourRoute where
  | commission | collectiveContract | panel
  deriving DecidableEq, Repr

/-- Whether the way is open without any arbitration clause. `bothAgree`: both sides want it. The commission can be given the mandate only during
    the attempt at conciliation before it or at its end: [RD:1940:1443 art. 412] «In qualunque fase del tentativo di conciliazione, o al suo
    termine in caso di mancata riuscita».
    [RD:1940:1443 art. 412-quater] «Se la parte convenuta intende accettare la procedura di conciliazione e arbitrato nomina il proprio
    arbitro di parte» -/
def LabourRoute.open (r : LabourRoute) (bothAgree collectiveContractProvides : Bool) : Bool :=
  bothAgree && (r != .collectiveContract || collectiveContractProvides)

/-- Last day for the award of the commission, whatever longer term the parties name; after it the mandate counts as revoked.
    [RD:1940:1443 art. 412] «il termine per l'emanazione del lodo, che non puo' comunque superare i sessanta giorni dal conferimento del
    mandato, spirato il quale l'incarico deve intendersi revocato» -/
def commissionAwardBy (mandate : Date) (namedDays : Nat) : Date := plainExpiry mandate (.days (min namedDays 60))

/-- Last day to challenge a labour award of the commission or of the panel.
    [RD:1940:1443 art. 412] «Il ricorso e' depositato entro il termine di trenta giorni dalla notificazione del lodo.»
    [RD:1940:1443 art. 412-quater] «Il ricorso e' depositato entro il termine di trenta giorni dalla notificazione del lodo.» -/
def labourAwardChallengeBy (served : Date) : Date := proceduralExpiry served (.days 30)

/-- Fee of the chairman of the panel, and what each party pays of it, in cents, rounded down.
    [RD:1940:1443 art. 412-quater] «Il compenso del presidente del collegio e' fissato in misura pari al 2 per cento del valore della
    controversia dichiarato nel ricorso ed e' versato dalle parti, per meta' ciascuna» -/
def panelChairFee (value : NatCents) : NatCents := applyBpsFloor value 200

example : panelChairFee (euros 20000) = euros 400 := by decide

/-! ## Foreign awards -/

/-- Whether the president of the court of appeal declares a foreign award enforceable.
    [RD:1940:1443 art. 839] «Il presidente della corte d'appello, accertata la regolarita' formale del lodo, dichiara con decreto
    l'efficacia immediatamente esecutiva del lodo straniero nella Repubblica, salvoche': 1) la controversia non potesse formare oggetto
    di compromesso secondo la legge italiana; 2) il lodo contenga disposizioni contrarie all'ordine pubblico.»
    `arbitrable`: `Arbitration.Dispute.arbitrable`, by Italian law. `againstPublicPolicy` is for the court; `none` while it is not assessed.
    The decree is not the last word: the opposition has further grounds (`foreignAgreementRefused` and those left out), and international
    conventions go first. -/
def foreignAwardEnforceable (arbitrable formallyRegular : Bool) (againstPublicPolicy : Finding) : Option Bool :=
  if !formallyRegular || !arbitrable then some false else againstPublicPolicy.decide false true

/-- Last day of the opposition. [RD:1940:1443 art. 840] «entro trenta giorni dalla comunicazione, nel caso di decreto che nega
    l'efficacia, ovvero dalla notificazione nel caso di decreto che l'accorda» -/
def oppositionBy (communicatedOrServed : Date) : Date := proceduralExpiry communicatedOrServed (.days 30)

/-- Whether the invalidity of the agreement behind a foreign award is a ground of refusal, if the party against whom it is used proves it. The
    article has other grounds (incapacity, no notice, decision outside the agreement, wrong panel or procedure, award not binding or set aside):
    `false` does not mean that the award is recognized.
    [RD:1940:1443 art. 840] «la convenzione arbitrale non era valida secondo la legge alla quale le parti l'hanno sottoposta o, in
    mancanza di indicazione a tale proposito, secondo la legge dello Stato in cui il lodo e' stato pronunciato»
    [RD:1940:1443 art. 840] «Sono in ogni caso salve le norme stabilite in convenzioni internazionali.» -/
def foreignAgreementRefused (validUnderChosenLaw : Option Bool) (validWhereAwardGiven : Bool) : Bool :=
  !(validUnderChosenLaw.getD validWhereAwardGiven)

end ItalianLaw.Public.SpecialArbitration
