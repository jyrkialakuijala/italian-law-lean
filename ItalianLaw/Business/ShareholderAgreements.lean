import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Business.Companies

/-!
# Agreements between shareholders, shares, quotas, and limits to their transfer

How long a *patto parasociale* binds, which clauses on votes and transfers stand in the statute of an s.p.a.
and in the deed of an s.r.l., and how a member of an s.r.l. withdraws or is excluded.
Purchases of own shares under art. 2357 and the sources of the payment to a leaving member are in `Companies.lean`,
the count of votes in `Meetings.lean`. Votes that grow with the time of holding (listed companies) are not modelled.

COVERS RD:1942:262 2341-bis, 2341-ter
COVERS RD:1942:262 2346-2358
COVERS RD:1942:262 2468-2474
LEFT OUT RD:1942:262 2347: shares are indivisible, co-owners act through one representative; no choice for a clause
LEFT OUT RD:1942:262 2349: shares and instruments for employees; it only enables the meeting to issue them
LEFT OUT RD:1942:262 2357: limits to the purchase of own shares are in Companies.lean
LEFT OUT RD:1942:262 2357-ter: use of own shares by the managers; the effect on votes is in Meetings.lean
LEFT OUT RD:1942:262 2352: only the vote is modelled; subscription rights and calls on pledged shares are left out
LEFT OUT RD:1942:262 2355: only the time from which a transfer counts for the company is modelled, not the endorsement in detail
LEFT OUT DLGS:1998:58 100-ter: only its derogation from art. 2468 is used
LEFT OUT DL:2012:179 26: only its derogations from artt. 2468 and 2474 are used
-/

namespace ItalianLaw.Business.ShareholderAgreements

open ItalianLaw.Core

/-! ## Agreements between shareholders -/

/-- What an agreement is about. -/
inductive Subject where
  | vote | transferLimits | dominantInfluence
  /-- Duty to consult before voting, purchase of shares, or a public offer: only art. 122 TUF names these. -/
  | consultationPurchaseOrOffer
  | other
  deriving DecidableEq, Repr

structure Pact where
  subject : Subject
  /-- It concerns an s.p.a., or a company that controls one. An s.r.l. that controls no s.p.a. is not named by
      the text. -/
  aboutSpa : Bool
  /-- The s.p.a. has listed shares. -/
  listed : Bool
  /-- Its purpose is to stabilise ownership or government of the company (to be assessed). -/
  stabilises : Bool
  /-- It serves a collaboration in the production or exchange of goods or services. -/
  servesCollaboration : Bool
  /-- The company belongs entirely to the parties of the collaboration. -/
  whollyOwned : Bool
  /-- Agreed duration in months; `none`: no term. -/
  agreed : Option Nat

/-- The limits that apply to an agreement: longest duration in months, and notice for one without a term. -/
structure Limits where
  longest : Nat
  notice : Span
  deriving DecidableEq, Repr

/-- `none`: neither article limits the duration of the agreement.
    [RD:1942:262 art. 2341-bis] «I patti, in qualunque forma stipulati, che al fine di stabilizzare gli assetti
    proprietari o il governo della societa': a) hanno per oggetto l'esercizio del diritto di voto nelle societa'
    per azioni o nelle societa' che le controllano; b) pongono limiti al trasferimento delle relative azioni o
    delle partecipazioni in societa' che le controllano; c) hanno per oggetto o per effetto l'esercizio anche
    congiunto di un'influenza dominante su tali societa', non possono avere durata superiore a cinque anni e si
    intendono stipulati per questa durata anche se le parti hanno previsto un termine maggiore» «ciascun
    contraente ha diritto di recedere con un preavviso di centottanta giorni» «non si applicano ai patti
    strumentali ad accordi di collaborazione nella produzione o nello scambio di beni o servizi e relativi a
    societa' interamente possedute dai partecipanti all'accordo»
    [DLGS:1998:58 art. 122] «Ai patti di cui al presente articolo non si applicano gli articoli 2341-bis e
    2341-ter del codice civile.»
    [DLGS:1998:58 art. 123] «se a tempo determinato, non possono avere durata superiore a tre anni e si
    intendono stipulati per tale durata anche se le parti hanno previsto un termine maggiore» «in tal caso
    ciascun contraente ha diritto di recedere con un preavviso di sei mesi»
    Reading adopted: a mere duty to consult is not an agreement on the vote under art. 2341-bis, because art.
    122 TUF names it apart; one could also hold that it has the exercise of the vote as its object. -/
def Pact.limits (p : Pact) : Option Limits :=
  if !p.aboutSpa || p.subject == .other then none
  else if p.listed then some ⟨36, .months 6⟩
  else if p.subject == .consultationPurchaseOrOffer || !p.stabilises || (p.servesCollaboration && p.whollyOwned) then none
  else some ⟨60, .days 180⟩

/-- Duration in months that binds the parties; `none`: no term. A longer term is reduced, the agreement stays
    valid. At the end of the term both allow a renewal ([RD:1942:262 art. 2341-bis] «i patti sono rinnovabili
    alla scadenza»); they do not say whether a renewal may be agreed in advance. -/
def Pact.duration (p : Pact) : Option Nat :=
  match p.limits, p.agreed with
  | some l, some n => some (min n l.longest)
  | _, a => a

/-- Notice with which a party may leave at will; `none`: these articles give no such right. The withdrawal of a
    party who tenders to a public offer is in `Pact.leavesForOffer`. -/
def Pact.withdrawalNotice (p : Pact) : Option Span :=
  match p.limits, p.agreed with
  | some l, none => some l.notice
  | _, _ => none

/-- Whether a party may leave without notice, whatever the term, to tender listed shares in a public offer of
    artt. 106 or 107 TUF; `transferred`: the transfer of the shares was completed.
    [DLGS:1998:58 art. 123] «possono recedere senza preavviso dai patti indicati nell'articolo 122. La
    dichiarazione di recesso non produce effetto se non si e' perfezionato il trasferimento delle azioni.» -/
def Pact.leavesForOffer (p : Pact) (tenders transferred : Bool) : Bool :=
  p.listed && p.limits.isSome && tenders && transferred

/-- Where one of the articles applies, no term binds for more than five years, renewals apart: the agreement
    has a term of at most 60 months or can be left. -/
theorem never_bound_for_ever (p : Pact) (l : Limits) (h : p.limits = some l) :
    (∃ n, p.duration = some n ∧ n ≤ 60) ∨ p.withdrawalNotice = some l.notice := by
  have hl : l.longest ≤ 60 := by
    unfold Pact.limits at h
    repeat' split at h
    all_goals simp at h
    all_goals subst h; decide
  unfold Pact.duration Pact.withdrawalNotice
  rw [h]
  cases p.agreed with
  | none => right; rfl
  | some n => left; exact ⟨_, rfl, Nat.le_trans (Nat.min_le_right _ _) hl⟩

/-- An agreement within the limit is applied as it stands. -/
theorem duration_as_agreed (p : Pact) (n : Nat) (h : p.agreed = some n)
    (hn : ∀ l, p.limits = some l → n ≤ l.longest) : p.duration = some n := by
  unfold Pact.duration
  rw [h]
  cases hl : p.limits with
  | none => rfl
  | some l => simp [Nat.min_eq_left (hn l hl)]

/-- Ten years agreed on the votes in an s.p.a. bind for five, for three if it is listed, and are untouched by
    these articles if the company is an s.r.l. that controls no s.p.a. -/
theorem ten_year_pact :
    (⟨.vote, true, false, true, false, false, some 120⟩ : Pact).duration = some 60 ∧
    (⟨.vote, true, true, true, false, false, some 120⟩ : Pact).duration = some 36 ∧
    (⟨.vote, false, false, true, false, false, some 120⟩ : Pact).duration = some 120 := by decide

/-- Who has to make an agreement public. -/
inductive Market where
  | closed       -- no recourse to the capital market
  /-- Shares widely held by the public, or traded in a multilateral system, but not listed. -/
  | open'
  | listed
  deriving DecidableEq, Repr

structure Disclosure where
  /-- Communicated to the company and declared at the opening of the meeting. -/
  declaredInMeeting : Bool
  /-- For listed shares: within five days sent to CONSOB, published, filed and sent to the company. -/
  publishedInFiveDays : Bool
  /-- Listed: the shares together are under the threshold of art. 120(2) TUF. -/
  belowThreshold : Bool

/-- Whether the shares under an agreement may vote.
    [RD:1942:262 art. 2341-ter] «Nelle societa' che fanno ricorso al mercato del capitale di rischio o con
    azioni negoziate in sistemi multilaterali di negoziazione i patti parasociali devono essere comunicati alla
    societa' e dichiarati in apertura di ogni assemblea.» «i possessori delle azioni cui si riferisce il patto
    parasociale non possono esercitare il diritto di voto»
    [RD:1942:262 art. 2325-bis] «le societa' con azioni quotate in mercati regolamentati o diffuse fra il
    pubblico in misura rilevante»
    [DLGS:1998:58 art. 122] «entro cinque giorni dalla stipulazione» «Il diritto di voto inerente alle azioni
    quotate per le quali non sono stati adempiuti gli obblighi previsti dal comma 1 non puo' essere esercitato.»
    «Gli obblighi di comunicazione di cui al comma 1 del presente articolo non si applicano ai patti, in
    qualunque forma stipulati, aventi ad oggetto partecipazioni complessivamente inferiori alla soglia indicata
    all'articolo 120, comma 2.» -/
def mayVote (m : Market) (d : Disclosure) : Bool :=
  match m with
  | .closed => true
  | .open' => d.declaredInMeeting
  | .listed => d.publishedInFiveDays || d.belowThreshold

/-- Whether the agreement itself is void for lack of publicity.
    [DLGS:1998:58 art. 122] «In caso di inosservanza degli obblighi previsti dal comma 1 i patti sono nulli.»
    For the other companies art. 2341-ter names only the loss of the vote and the challenge of the resolution.
    -/
def voidForSilence (m : Market) (d : Disclosure) : Bool := m == .listed && !mayVote m d

/-- Whether a resolution can be challenged because shares under an undeclared agreement voted; `needed`: the
    least number of votes that adopts it. [RD:1942:262 art. 2341-ter] «le deliberazioni assembleari adottate con
    il loro voto determinante sono impugnabili a norma dell'articolo 2377» -/
def challengeable (votesFor undeclared needed : Nat) : Bool :=
  decide (needed ≤ votesFor) && decide (votesFor - undeclared < needed)

/-! ## Shares and their votes -/

/-- One subscriber: part of the capital subscribed, value contributed, nominal value of the shares received. -/
structure Subscriber where
  subscribed : NatCents
  contributed : NatCents
  assigned : NatCents

/-- Whether the shares are lawfully distributed among the subscribers.
    [RD:1942:262 art. 2346] «A ciascun socio e' assegnato un numero di azioni proporzionale alla parte del
    capitale sociale sottoscritta e per un valore non superiore a quello del suo conferimento. Lo statuto puo'
    prevedere una diversa assegnazione delle azioni. In nessun caso il valore dei conferimenti puo' essere
    complessivamente inferiore all'ammontare globale del capitale sociale.» Left out: [RD:1942:262 art. 2346]
    «salvo diversa disposizione di leggi speciali lo statuto puo' escludere l'emissione dei relativi titoli» and
    [RD:1942:262 art. 2346] «Resta salva la possibilita' che la societa'» issues other financial instruments,
    never with a vote in the general meeting. -/
def distributionLawful (statuteDiffers : Bool) (capital : NatCents) (ss : List Subscriber) : Prop :=
  capital ≤ (ss.map Subscriber.contributed).sum ∧
  (statuteDiffers = true ∨ ∀ s ∈ ss, s.assigned = s.subscribed ∧ s.assigned ≤ s.contributed)

instance (b : Bool) (k : NatCents) (ss : List Subscriber) : Decidable (distributionLawful b k ss) := by
  unfold distributionLawful; infer_instance

/-- With a clause in the statute one founder may pay everything and the other get half the shares; without it
    not. -/
theorem unequal_distribution_needs_clause :
    distributionLawful true (euros 50000) [⟨euros 25000, euros 50000, euros 25000⟩, ⟨euros 25000, 0, euros 25000⟩] ∧
    ¬ distributionLawful false (euros 50000)
      [⟨euros 25000, euros 50000, euros 25000⟩, ⟨euros 25000, 0, euros 25000⟩] := by decide

/-- Whether two shares may carry different rights: only in different classes, made by the statute.
    [RD:1942:262 art. 2348] «Le azioni devono essere di uguale valore e conferiscono ai loro possessori uguali
    diritti. Si possono tuttavia creare, con lo statuto o con successive modificazioni di questo, categorie di
    azioni fornite di diritti diversi anche per quanto concerne la incidenza delle perdite.» «Tutte le azioni
    appartenenti ad una medesima categoria conferiscono uguali diritti.» -/
def rightsMayDiffer (sameClass classInStatute : Bool) : Bool := !sameClass && classInStatute

/-- Highest dividend on shares tied to the results of one sector.
    [RD:1942:262 art. 2350] «Non possono essere pagati dividendi ai possessori delle azioni previste dal
    precedente comma se non nei limiti degli utili risultanti dal bilancio della societa'.» The rule for
    ordinary shares is a proportional part,
    [RD:1942:262 art. 2350] «salvi i diritti stabiliti a favore di speciali categorie di azioni». -/
def sectorDividend (sectorResult companyProfit : NatCents) : NatCents := min sectorResult companyProfit

/-- A class of shares according to its votes in the statute. -/
inductive VoteClass where
  | oneVote
  | noVote
  | onlySomeSubjects
  /-- Vote that depends on a condition; whether the condition is merely potestative is to be assessed. -/
  | onCondition (merelyPotestative : Finding)
  | plural (votes : Nat)
  /-- A highest number of votes for one holder, or steps. -/
  | cappedByHolding
  deriving DecidableEq, Repr

/-- Whether the statute may create the class. `listed`: new shares of a company already on a regulated market,
    but `false` for the further shares in the cases named in the last quotation.
    [RD:1942:262 art. 2351] «Salvo quanto previsto dalle leggi speciali, lo statuto puo' prevedere la creazione
    di azioni senza diritto di voto, con diritto di voto limitato a particolari argomenti, con diritto di voto
    subordinato al verificarsi di particolari condizioni non meramente potestative.» «Lo statuto puo' altresi'
    prevedere che, in relazione alla quantita' delle azioni possedute da uno stesso soggetto, il diritto di voto
    sia limitato a una misura massima o disporne scaglionamenti. Salvo quanto previsto dalle leggi speciali, lo
    statuto puo' prevedere la creazione di azioni con diritto di voto plurimo» «Ciascuna azione a voto plurimo
    puo' avere fino a un massimo di dieci voti.»
    [DLGS:1998:58 art. 127-sexies] «In deroga all'articolo 2351, quarto comma, del codice civile, gli statuti
    non possono prevedere l'emissione di azioni a voto plurimo.» «Le azioni a voto plurimo emesse anteriormente
    all'inizio delle negoziazioni in un mercato regolamentato mantengono le loro caratteristiche e diritti.»
    «possono procedere all'emissione di azioni a voto plurimo con le medesime caratteristiche e diritti di
    quelle gia' emesse limitatamente ai casi di: a) aumento di capitale ai sensi dell'articolo 2442 del codice
    civile ovvero mediante nuovi conferimenti senza esclusione o limitazione del diritto d'opzione; b) fusione o
    scissione» -/
def VoteClass.allowed (listed : Bool) : VoteClass → Option Bool
  | .oneVote | .noVote | .onlySomeSubjects | .cappedByHolding => some true
  | .onCondition p => p.decide false true
  | .plural v => some (decide (v ≤ 10) && !listed)

/-- [RD:1942:262 art. 2351] «Il valore di tali azioni non puo' complessivamente superare la meta' del capitale
    sociale.» For the shares without a vote, or with a limited or conditional one, together. -/
def limitedVotesWithinHalf (capital limitedValue : NatCents) : Prop := 2 * limitedValue ≤ capital

instance (k l : NatCents) : Decidable (limitedVotesWithinHalf k l) := by unfold limitedVotesWithinHalf; infer_instance

/-- FINDING: art. 2351 sets a limit for shares without a vote and a limit for shares with many votes, but none
    for the two together. With half of the capital without a vote and ten votes for each share of the founders,
    the founders have more votes than all others as soon as they hold more than one part in 22 of the capital,
    less than 5 per cent. All shares have the same nominal value here. -/
theorem one_part_in_22 (silent founders others : Nat)
    (hhalf : 2 * silent = silent + founders + others)
    (h : silent + founders + others < 22 * founders) :
    limitedVotesWithinHalf (silent + founders + others) silent ∧
    (VoteClass.plural 10).allowed false = some true ∧ others < 10 * founders := by
  refine ⟨?_, by decide, by omega⟩
  simp only [limitedVotesWithinHalf, NatCents] at *
  omega

/-- 46 of 1000 shares are enough, 45 are not. -/
theorem one_part_in_22_example : 454 < 10 * 46 ∧ ¬ 455 < 10 * 45 := by decide

inductive Voter where
  | member | pledgeeOrUsufructuary | custodian
  deriving DecidableEq, Repr

inductive Burden where
  | none | pledge | usufruct | seizure
  deriving DecidableEq, Repr

/-- Who votes with shares, or with the quota of an s.r.l., that others have rights in.
    [RD:1942:262 art. 2352] «Nel caso di pegno o usufrutto sulle azioni, il diritto di voto spetta, salvo
    convenzione contraria, al creditore pignoratizio o all'usufruttuario. Nel caso di sequestro delle azioni il
    diritto di voto e' esercitato dal custode.»
    [RD:1942:262 art. 2471-bis] «La partecipazione puo' formare oggetto di pegno, usufrutto e sequestro. Salvo
    quanto disposto dal terzo comma dell'articolo che precede, si applicano le disposizioni dell'articolo 2352.»
    -/
def voter (b : Burden) (agreedForMember : Bool) : Voter :=
  match b with
  | .none => .member
  | .pledge | .usufruct => if agreedForMember then .member else .pledgeeOrUsufructuary
  | .seizure => .custodian

/-- Whether shares given in place of shares already refunded vote.
    [RD:1942:262 art. 2353] «Salvo diversa disposizione dello statuto, le azioni di godimento attribuite ai
    possessori delle azioni rimborsate non danno diritto di voto nell'assemblea.» -/
def refundedSharesVote (statuteGivesVote : Bool) : Bool := statuteGivesVote

/-- Whether certificates to bearer may be issued; `barred`: the statute or a special law does not allow them.
    [RD:1942:262 art. 2354] «I titoli possono essere nominativi o al portatore, a scelta del socio, se lo
    statuto o le leggi speciali non stabiliscono diversamente. Finche' le azioni non siano interamente liberate,
    non possono essere emessi titoli al portatore.» Not modelled: [RD:1942:262 art. 2354] «Sono salve le
    disposizioni delle leggi speciali in tema di strumenti finanziari negoziati» -/
def bearerAllowed (fullyPaid barred : Bool) : Bool := fullyPaid && !barred

/-! ## Limits to the transfer of shares and of quotas -/

/-- Clause of a statute or deed on the transfer between living persons. -/
inductive TransferClause where
  | free
  /-- No transfer at all for so many months from the constitution, or from the introduction of the ban; `none`:
      without end. -/
  | ban (months : Option Nat)
  /-- Mere approval of organs, members or (s.r.l.) third persons, without conditions and limits. The two flags:
      the company or the others must buy, or the seller may withdraw. -/
  | mereApproval (dutyToBuy rightToWithdraw : Bool)
  /-- Other particular conditions, such as pre-emption. -/
  | conditions
  deriving DecidableEq, Repr

/-- Whether the clause has effect in an s.p.a. with registered shares or without certificates. For bearer shares
    the article gives no power to limit the transfer.
    [RD:1942:262 art. 2355-bis] «lo statuto puo' sottoporre a particolari condizioni il loro trasferimento e
    puo', per un periodo non superiore a cinque anni dalla costituzione della societa' o dal momento in cui il
    divieto viene introdotto, vietarne il trasferimento. Le clausole dello statuto che subordinano il
    trasferimento delle azioni al mero gradimento di organi sociali o di altri soci sono inefficaci se non
    prevedono, a carico della societa' o degli altri soci, un obbligo di acquisto oppure il diritto di recesso
    dell' alienante; resta ferma l'applicazione dell'articolo 2357.» For a longer ban `false` means only that
    the clause as written is not allowed: the article does not say whether it is void or stands for five years.
    The limits also [RD:1942:262 art. 2355-bis] «devono risultare dal titolo»; what follows if they do not is
    not said. -/
def TransferClause.standsForShares : TransferClause → Bool
  | .free | .conditions => true
  | .ban (some m) => decide (m ≤ 60)
  | .ban none => false
  | .mereApproval buy withdraw => buy || withdraw

/-- Whether limits in the statute bind the heirs of a shareholder.
    [RD:1942:262 art. 2355-bis] «La disposizione del precedente comma si applica in ogni ipotesi di clausole che
    sottopongono a particolari condizioni il trasferimento a causa di morte delle azioni, salvo che sia previsto
    il gradimento e questo sia concesso.» -/
def limitOnHeirsStands (dutyToBuy rightToWithdraw approvalProvidedAndGiven : Bool) : Bool :=
  dutyToBuy || rightToWithdraw || approvalProvidedAndGiven

/-- FINDING: the Code has two limits of five years on ties to shares, and only one says what happens beyond it.
    An agreement of the shareholders for six years is cut to five; a ban of six years in the statute is not
    allowed, and art. 2355-bis, unlike art. 2341-bis, has no words that reduce it. -/
theorem two_limits_of_five_years :
    (⟨.transferLimits, true, false, true, false, false, some 72⟩ : Pact).duration = some 60 ∧
    (TransferClause.ban (some 72)).standsForShares = false ∧
    (TransferClause.ban (some 60)).standsForShares = true := by decide

/-- Whether the clause of an s.r.l. lets the member (or the heirs, for obstacles on death) withdraw. The clause
    itself stands.
    [RD:1942:262 art. 2469] «Le partecipazioni sono liberamente trasferibili per atto tra vivi e per successione
    a causa di morte, salvo contraria disposizione dell'atto costitutivo. Qualora l'atto costitutivo preveda
    l'intrasferibilita' delle partecipazioni o ne subordini il trasferimento al gradimento di organi sociali, di
    soci o di terzi senza prevederne condizioni e limiti, o ponga condizioni o limiti che nel caso concreto
    impediscono il trasferimento a causa di morte, il socio o i suoi eredi possono esercitare il diritto di
    recesso ai sensi dell'articolo 2473.» `blocksHeirs`: conditions or limits prevent the transfer on death in
    the case at hand. Reading adopted: a ban for a limited time is «intrasferibilita'» too, [RD:1942:262 art.
    2469] «preveda l'intrasferibilita'»; one could also hold that only a ban without end is meant. -/
def TransferClause.opensWithdrawal (c : TransferClause) (blocksHeirs : Bool) : Bool :=
  match c with
  | .ban _ | .mereApproval _ _ => true
  | .free | .conditions => blocksHeirs

/-- The same clause of mere approval, without a duty to buy or a right to withdraw, has no effect in an s.p.a.;
    in an s.r.l. it stands and the member may leave. -/
theorem mere_approval_in_two_companies :
    (TransferClause.mereApproval false false).standsForShares = false ∧
    (TransferClause.mereApproval false false).opensWithdrawal false = true := ⟨rfl, rfl⟩

/-- Whether a clause that postpones this withdrawal is within the limit; months from the constitution of the
    company or from the subscription of the quota. [RD:1942:262 art. 2469] «un termine, non superiore a due anni
    dalla costituzione della societa' o dalla sottoscrizione della partecipazione, prima del quale il recesso
    non puo' essere esercitato» -/
def postponementAllowed (months : Nat) : Bool := decide (months ≤ 24)

/-! ## Effect of a transfer -/

/-- How a participation is transferred. -/
inductive Transfer where
  | sharesWithoutCertificate (inMembersBook : Bool)
  | bearerShare (delivered : Bool)
  | registeredShare (authenticatedEndorsement : Bool)
  | quota (filed : Bool)
  deriving DecidableEq, Repr

/-- Whether the acquirer counts as member for the company, and may act as such.
    [RD:1942:262 art. 2355] «il trasferimento delle azioni ha effetto nei confronti della societa' dal momento
    dell'iscrizione nel libro dei soci. Le azioni al portatore si trasferiscono con la consegna del titolo. Il
    trasferimento delle azioni nominative si opera mediante girata autenticata da un notaio o da altro soggetto
    secondo quanto previsto dalle leggi speciali.» «ed e' comunque legittimato ad esercitare i diritti sociali»
    [RD:1942:262 art. 2470] «Il trasferimento delle partecipazioni ha effetto di fronte alla societa' dal
    momento del deposito di cui al successivo comma.»
    Not modelled: registered shares transferred by other means than endorsement, and book entries. -/
def Transfer.countsForCompany : Transfer → Bool
  | .sharesWithoutCertificate b | .bearerShare b | .registeredShare b | .quota b => b

inductive Signature where
  | plain | authenticated | digital
  deriving DecidableEq, Repr

/-- Whether a deed that transfers a quota can be filed, and so reach the company; `intermediary`: filed by an
    authorised one. The articles set the form for the filing and do not say that a deed in another form is void
    between the parties.
    [RD:1942:262 art. 2470] «L'atto di trasferimento, con sottoscrizione autenticata, deve essere depositato
    entro trenta giorni, a cura del notaio autenticante»
    [DL:2008:112 art. 36] «puo' essere sottoscritto con firma digitale» «a cura di un intermediario abilitato»
    «Resta salva la disciplina tributaria applicabile agli atti di cui al presente comma.» «e' in deroga al
    secondo comma dell'articolo 2470 del codice civile». Not about quotas, but about the acts of the next
    paragraph: [DL:2008:112 art. 36] «e fatti salvi i requisiti formali per l'iscrizione nel registro delle
    imprese». Not modelled: quotas held through intermediaries after a crowdfunding offer (art. 100-ter TUF) or
    as book entries. -/
def quotaDeedFileable (s : Signature) (intermediary : Bool) : Bool :=
  s == .authenticated || (s == .digital && intermediary)

/-- Last day to file the transfer. -/
def fileTransferBy (signed : Date) : Date := plainExpiry signed (.days 30)

/-- An acquirer of a quota sold twice. `registered`: day of the entry in the register of enterprises, if any. -/
structure Buyer where
  registered : Option Date
  goodFaith : Bool

/-- Whether `a` is preferred to `b`; the dates of the contracts do not count.
    [RD:1942:262 art. 2470] «quella tra esse che per prima ha effettuato in buona fede l'iscrizione nel registro
    delle imprese e' preferita alle altre, anche se il suo titolo e' di data posteriore» -/
def Buyer.preferred (a b : Buyer) : Bool :=
  match a.goodFaith, a.registered with
  | true, some d =>
    match b.goodFaith, b.registered with
    | true, some e => decide (d < e)
    | _, _ => true
  | _, _ => false

theorem preferred_asymmetric (a b : Buyer) (h : a.preferred b = true) : b.preferred a = false := by
  obtain ⟨ra, ga⟩ := a
  obtain ⟨rb, gb⟩ := b
  cases ga <;> cases gb <;> cases ra <;> cases rb <;> simp_all [Buyer.preferred]
  rename_i d e
  exact fun h' => Int.lt_irrefl _ (Int.lt_trans h h')

/-- What the seller of a participation not fully paid up still owes on `today`; `entered`: entry of the transfer
    in the members' book (s.p.a.) or the register of enterprises (s.r.l.).
    [RD:1942:262 art. 2356] «sono obbligati in solido con gli acquirenti per l'ammontare dei versamenti ancora
    dovuti, per il periodo di tre anni dall'annotazione del trasferimento nel libro dei soci. Il pagamento non
    puo' essere ad essi domandato se non nel caso in cui la richiesta al possessore dell'azione sia rimasta
    infruttuosa.»
    [RD:1942:262 art. 2472] «per il periodo di tre anni dall'iscrizione del trasferimento nel registro delle
    imprese, per i versamenti ancora dovuti. Il pagamento non puo' essere domandato all'alienante se non quando
    la richiesta al socio moroso e' rimasta infruttuosa.» -/
def sellerOwes (unpaid : NatCents) (entered today : Date) (holderAskedInVain : Bool) : NatCents :=
  if holderAskedInVain ∧ today ≤ entered.addYears 3 then unpaid else 0

/-- Whether the forced sale of a quota that is not freely transferable stays without effect; `offered`: price of
    another buyer presented by the company, and the day.
    [RD:1942:262 art. 2471] «la vendita e' priva di effetto se, entro dieci giorni dall'aggiudicazione, la
    societa' presenta un altro acquirente che offra lo stesso prezzo» -/
def forcedSaleUndone (price : NatCents) (awarded : Date) (offered : Option (NatCents × Date)) : Bool :=
  match offered with
  | some (p, d) => decide (price ≤ p) && decide (d ≤ plainExpiry awarded (.days 10))
  | none => false

/-! ## Own shares: special cases and financial assistance -/

/-- How a company comes to own its shares. -/
inductive OwnShares where
  | purchase | reductionOfCapital | gift | successionOrMerger | enforcement
  deriving DecidableEq, Repr

/-- Whether the limits of art. 2357 (`Companies.Purchase.lawful`) are lifted.
    [RD:1942:262 art. 2357-bis] «Le limitazioni contenute nell'articolo 2357 non si applicano quando l'acquisto
    di azioni proprie avvenga: 1) in esecuzione di una deliberazione dell'assemblea di riduzione del capitale,
    da attuarsi mediante riscatto e annullamento di azioni; 2) a titolo gratuito, sempre che si tratti di azioni
    interamente liberate; 3) per effetto di successione universale o di fusione o scissione; 4) in occasione di
    esecuzione forzata per il soddisfacimento di un credito della societa', sempre che si tratti di azioni
    interamente liberate.» -/
def OwnShares.exempt (o : OwnShares) (fullyPaid : Bool) : Bool :=
  match o with
  | .purchase => false
  | .reductionOfCapital | .successionOrMerger => true
  | .gift | .enforcement => fullyPaid

inductive Payer where
  | promotersAndFounders | managers | nameLender
  deriving DecidableEq, Repr

/-- Who counts as subscriber, and must pay, when a company subscribes its own shares.
    [RD:1942:262 art. 2357-quater] «Salvo quanto previsto dall'articolo 2357-ter, secondo comma, la societa' non
    puo' sottoscrivere azioni proprie. Le azioni sottoscritte in violazione del divieto stabilito nel precedente
    comma si intendono sottoscritte e devono essere liberate dai promotori e dai soci fondatori o, in caso di
    aumento del capitale sociale, dagli amministratori. La presente disposizione non si applica a chi dimostri
    di essere esente da colpa. Chiunque abbia sottoscritto in nome proprio, ma per conto della societa', azioni
    di quest'ultima e' considerato a tutti gli effetti sottoscrittore per conto proprio.» «a meno che dimostrino
    di essere esenti da colpa» Whoever proves to be without fault is freed; the name lender is not among them.
    Beside the name lender, promoters and founders, or the managers, answer jointly for the payment. -/
def ownSubscriptionPayer (inOwnName atIncrease : Bool) : Payer :=
  if inOwnName then .nameLender else if atIncrease then .managers else .promotersAndFounders

/-- A loan or guarantee by an s.p.a. for the purchase or subscription of its own shares. -/
structure Assistance where
  /-- Purpose: purchase by employees of the company, or of a controlling or controlled one. -/
  forEmployees : Bool
  authorisedByExtraordinaryMeeting : Bool
  /-- Report with the required contents, filed during the thirty days before the meeting. -/
  managersReport : Bool
  amount : NatCents
  /-- Already used for loans, guarantees and purchases of own shares. -/
  alreadyUsed : NatCents

/-- [RD:1942:262 art. 2358] «La societa' non puo', direttamente o indirettamente, accordare prestiti, ne'
    fornire garanzie per l'acquisto o la sottoscrizione delle proprie azioni, se non alle condizioni previste
    dal presente articolo. Tali operazioni sono preventivamente autorizzate dall'assemblea straordinaria.»
    «durante i trenta giorni che precedono l'assemblea» «L'importo complessivo delle somme impiegate e delle
    garanzie fornite ai sensi del presente articolo non puo' eccedere il limite degli utili distribuibili e
    delle riserve disponibili risultanti dall'ultimo bilancio regolarmente approvato, tenuto conto anche
    dell'eventuale acquisto di proprie azioni» «Salvo quanto previsto dal comma sesto, le disposizioni del
    presente articolo non si applicano alle operazioni effettuate per favorire l'acquisto di azioni da parte di
    dipendenti della societa' o di quelli di societa' controllanti o controllate.»
    Reading adopted: the sixth paragraph is the one on the total amount, as the paragraphs print. The article
    does not say what becomes of a loan granted against these rules. Not modelled: the price, loans to managers,
    [RD:1942:262 art. 2358] «In deroga all'articolo 2357-ter» and [RD:1942:262 art. 2358] «Resta salvo quanto
    previsto dagli articoli 2391-bis e 2501-bis.» -/
def Assistance.lawful (a : Assistance) (freeFunds : NatCents) : Prop :=
  a.alreadyUsed + a.amount ≤ freeFunds ∧
  (a.forEmployees = true ∨ (a.authorisedByExtraordinaryMeeting = true ∧ a.managersReport = true))

instance (a : Assistance) (f : NatCents) : Decidable (a.lawful f) := by unfold Assistance.lawful; infer_instance

/-- Whoever buys the shares, the help never exceeds the free funds. -/
theorem assistance_within_free_funds (a : Assistance) (f : NatCents) (h : a.lawful f) : a.amount ≤ f :=
  Nat.le_trans (Nat.le_add_left _ _) h.1

/-- Whether a company may take its own shares as security.
    [RD:1942:262 art. 2358] «La societa' non puo', neppure per tramite di societa' fiduciaria, o per interposta
    persona, accettare azioni proprie in garanzia.» The exception for purchases by employees covers this too. -/
def mayTakeOwnSharesAsSecurity (forEmployees : Bool) : Bool := forEmployees

/-- Operations of an s.r.l. on its own quotas. -/
inductive OwnQuotaOperation where
  | purchase | acceptAsSecurity
  /-- Loan for the purchase or the subscription of its quotas. -/
  | loan
  /-- Guarantee for the same. -/
  | guarantee
  deriving DecidableEq, Repr

/-- Whether an s.r.l. may do it. `sme`: small or medium-sized enterprise; `incentivePlan`: the operation carries out a plan
    that gives quotas to employees, collaborators, directors, or providers of work and services, also professional.
    [RD:1942:262 art. 2474] «In nessun caso la societa' puo' acquistare o accettare in garanzia partecipazioni proprie,
    ovvero accordare prestiti o fornire garanzia per il loro acquisto o la loro sottoscrizione.»
    [DL:2012:179 art. 26] «Nelle PMI. costituite in forma di societa' a responsabilita' limitata, il divieto di operazioni
    sulle proprie partecipazioni stabilito dall'articolo 2474 del codice civile non trova applicazione qualora l'operazione
    sia compiuta in attuazione di piani di incentivazione che prevedano l'assegnazione di quote di partecipazione a
    dipendenti, collaboratori o componenti dell'organo amministrativo, prestatori di opera e servizi anche professionali.»
    Neither article says what becomes of an operation done against the ban. -/
def OwnQuotaOperation.allowed (_ : OwnQuotaOperation) (sme incentivePlan : Bool) : Bool := sme && incentivePlan

/-- An authorised loan within the free funds is lawful for the shares of an s.p.a. (art. 2358) and never for the quotas of an
    s.r.l. outside an incentive plan. -/
theorem assistance_for_shares_not_for_quotas (amount free : NatCents) (h : amount ≤ free) (sme : Bool) :
    ({ amount := amount, forEmployees := false, authorisedByExtraordinaryMeeting := true, managersReport := true,
       alreadyUsed := 0 } : Assistance).lawful free ∧ OwnQuotaOperation.loan.allowed sme false = false := by
  refine ⟨⟨?_, .inr ⟨rfl, rfl⟩⟩, by cases sme <;> rfl⟩
  show 0 + amount ≤ free
  rw [Nat.zero_add]; exact h

/-! ## Quotas of an s.r.l. -/

/-- Part of one member in the capital, as numerator over the sum of the contributions.
    [RD:1942:262 art. 2468] «Se l'atto costitutivo non prevede diversamente, le partecipazioni dei soci sono
    determinate in misura proporzionale al conferimento.» «Salvo quanto disposto dal terzo comma del presente
    articolo, i diritti sociali spettano ai soci in misura proporzionale alla partecipazione da ciascuno
    posseduta.» -/
def quotaWeight (contribution : NatCents) (agreed : Option Nat) : Nat := agreed.getD contribution

/-- How the deed gives a right that is not proportional to the quota. -/
inductive SpecialRight where
  /-- To a named member, on the management or on the distribution of profits. -/
  | memberOnManagementOrProfits
  /-- To a named member, on something else. -/
  | memberOnOtherSubject
  | classOfQuotas
  deriving DecidableEq, Repr

/-- Whether the deed may give it. `sme`: small or medium-sized enterprise. `none`: the article names only
    management and profits, and does not say that the list is closed.
    [RD:1942:262 art. 2468] «Resta salva la possibilita' che l'atto costitutivo preveda l'attribuzione a singoli
    soci di particolari diritti riguardanti l'amministrazione della societa' o la distribuzione degli utili.»
    [DL:2012:179 art. 26] «L'atto costitutivo della PMI. costituita in forma di societa' a responsabilita'
    limitata puo' creare categorie di quote fornite di diritti diversi» «anche in deroga a quanto previsto
    dall'articolo 2468, commi secondo e terzo, del codice civile» -/
def SpecialRight.allowed (sme : Bool) : SpecialRight → Option Bool
  | .memberOnManagementOrProfits => some true
  | .memberOnOtherSubject => none
  | .classOfQuotas => if sme then some true else none

/-- Whether the special right of a member is changed; `ownRule`: outcome under the rule of the deed for this, if
    it has one.
    [RD:1942:262 art. 2468] «Salvo diversa disposizione dell'atto costitutivo e salvo in ogni caso quanto
    previsto dal primo comma dell'articolo 2473, i diritti previsti dal precedente comma possono essere
    modificati solo con il consenso di tutti i soci.» -/
def specialRightChanged (allConsent : Bool) (ownRule : Option Bool) : Bool := ownRule.getD allConsent

/-- Whether quotas may be offered to the public. As shares they never exist: [RD:1942:262 art. 2468] «Le
    partecipazioni dei soci non possono essere rappresentate da azioni ne' costituire oggetto di offerta al
    pubblico di prodotti finanziari.»
    [DLGS:1998:58 art. 100-ter] «In deroga a quanto previsto dall'articolo 2468, primo comma, del codice civile,
    le quote di partecipazione in societa' a responsabilita' limitata possono costituire oggetto di offerta al
    pubblico di prodotti finanziari, anche attraverso le piattaforme di crowdfunding, nei limiti previsti dal
    regolamento (UE) 2020/1503.»
    [DL:2012:179 art. 26] «le quote di partecipazione in PMI. costituite in forma di societa' a responsabilita'
    limitata possono costituire oggetto di offerta al pubblico di prodotti finanziari» «nei limiti previsti
    dalle leggi speciali» -/
def publicOfferAllowed (withinRegulation2020_1503 sme withinSpecialLaws : Bool) : Bool :=
  withinRegulation2020_1503 || (sme && withinSpecialLaws)

/-! ## Withdrawal from an s.r.l. -/

inductive Cause where
  | changeOfObject | changeOfType | mergerOrDivision | revocationOfLiquidation | removalOfCauses
  /-- Operations that in substance change the object fixed in the deed, or change notably the special rights of
      members. -/
  | substantialChange (assessed : Finding)
  /-- A cause that only the deed names. -/
  | deed
  /-- Ban, mere approval or obstacles for heirs (`TransferClause.opensWithdrawal`). -/
  | transferClause
  deriving DecidableEq, Repr

/-- Whether a member may withdraw. `cancelled`: the company revoked the decision or decided its dissolution.
    [RD:1942:262 art. 2473] «L'atto costitutivo determina quando il socio puo' recedere dalla societa' e le
    relative modalita'. In ogni caso il diritto di recesso compete ai soci che non hanno consentito al
    cambiamento dell'oggetto o del tipo di societa', alla sua fusione o scissione, alla revoca dello stato di
    liquidazione ... alla eliminazione di una o piu' cause di recesso previste dall'atto costitutivo e al
    compimento di operazioni che comportano una sostanziale modificazione dell'oggetto della societa'
    determinato nell'atto costitutivo o una rilevante modificazione dei diritti attribuiti ai soci a norma
    dell'articolo 2468, quarto comma.» «Il recesso non puo' essere esercitato e, se gia' esercitato, e' privo di
    efficacia, se la societa' revoca la delibera che lo legittima ovvero se e' deliberato lo scioglimento della
    societa'.» Since these causes count in every case, a clause that excludes them is not an input. Not
    modelled:
    [RD:1942:262 art. 2473] «Restano salve le disposizioni in materia di recesso per le societa' soggette ad
    attivita' di direzione e coordinamento.» -/
def mayWithdraw (c : Cause) (consented cancelled : Bool) : Option Bool :=
  if cancelled then some false
  else match c with
    | .deed | .transferClause => some true
    | .substantialChange a => if consented then some false else a.decide true false
    | _ => some (!consented)

/-- Notice in days for leaving an s.r.l. without a term; `clause`: longer notice in the deed. `none`: the clause
    goes beyond the year allowed, and the article does not say what then applies. A year is counted as 365 days.
    [RD:1942:262 art. 2473] «Nel caso di societa' contratta a tempo indeterminato il diritto di recesso compete
    al socio in ogni momento e puo' essere esercitato con un preavviso di almeno centottanta giorni; l'atto
    costitutivo puo' prevedere un periodo di preavviso di durata maggiore purche' non superiore ad un anno.» -/
def noticeDays (clause : Option Nat) : Option Nat :=
  match clause with
  | none => some 180
  | some n => if 365 < n then none else some (max 180 n)

theorem notice_bounds (clause : Option Nat) (n : Nat) (h : noticeDays clause = some n) : 180 ≤ n ∧ n ≤ 365 := by
  unfold noticeDays at h
  split at h
  · simp at h; omega
  · split at h
    · simp at h
    · simp at h; omega

/-- Value to refund: the part of the member in the assets at market value on the day of the declaration, rounded
    down.
    [RD:1942:262 art. 2473] «hanno diritto di ottenere il rimborso della propria partecipazione in proporzione
    del patrimonio sociale. Esso a tal fine e' determinato tenendo conto del suo valore di mercato al momento
    della dichiarazione di recesso; in caso di disaccordo la determinazione e' compiuta tramite relazione
    giurata di un esperto nominato dal tribunale» The article does not say whether the deed may set other
    criteria. -/
def refund (marketValueOfAssets : NatCents) (quota whole : Nat) : NatCents := marketValueOfAssets * quota / whole

/-- [RD:1942:262 art. 2473] «deve essere eseguito entro centottanta giorni dalla comunicazione del medesimo
    fatta alla societa'» -/
def refundBy (communicated : Date) : Date := civilExpiry communicated (.days 180)

/-! ## Exclusion from an s.r.l. -/

/-- Whether a member can be excluded for a case under this article; `inDeed`: the deed names this specific case.
    [RD:1942:262 art. 2473-bis] «L'atto costitutivo puo' prevedere specifiche ipotesi di esclusione per giusta
    causa del socio.» -/
def mayExclude (inDeed specific : Bool) (justCause : Finding) : Option Bool :=
  if inDeed && specific then justCause.decide true false else some false

/-- Whether the excluded member can be paid without touching the capital; `members`, `thirdParties`: what they
    pay for the quota.
    [RD:1942:262 art. 2473-bis] «si applicano le disposizioni del precedente articolo, esclusa la possibilita'
    del rimborso della partecipazione mediante riduzione del capitale sociale» If it is `false` the article does
    not say what becomes of the exclusion. -/
def exclusionPayable (value members thirdParties reserves : NatCents) : Bool :=
  (Companies.payment value members thirdParties reserves).capitalReduction == 0

/-- An exclusion can be paid exactly when members, third parties and reserves cover the whole value; a
    withdrawal has the capital as a further source. -/
theorem exclusion_payable_iff (v m t r : NatCents) : exclusionPayable v m t r = true ↔ v ≤ m + t + r := by
  simp only [exclusionPayable, Companies.capital_is_last, beq_iff_eq, NatCents]
  omega

end ItalianLaw.Business.ShareholderAgreements
