import ItalianLaw.Core.Terms
import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Civil.ContractForm

/-!
# Leases of farm land (*affitto di fondi rustici*)

L. 3 May 1982, n. 203: least length, renewal, pre-emption, withdrawal and termination, sublease, improvements, compensation,
death of a party, and which clauses are void; with what is left in force of L. 567/1962, L. 606/1966 and L. 11/1971, and the
articles of the Civil Code on the lease of farm land. This law, and not the general rules of `Civil/Leases.lean`
(`Leases.duration`, `Leases.leastTerm`), governs a lease of farm land. On form and registration it takes leases of more
than nine years out of the general rules of the Civil Code: see `oral_farm_lease_stands`. Pre-emption on a sale of the land is
in `Civil/FarmPreemption.lean`.

    COVERS L:1982:203 1-63
    COVERS RD:1942:262 1628-1654
    LEFT OUT L:1982:203 2: contracts already running on 6 May 1982
    LEFT OUT L:1982:203 8, 9, 10, 11, 12, 13, 14, 15, 24, 62: rent by table; the table of art. 9 was declared unconstitutional
    LEFT OUT L:1982:203 18, 55: rent after improvements by the owner, and land-register income of converted contracts
    LEFT OUT L:1982:203 25, 26, 28, 29, 30, 31, 32, 33, 33-bis, 34, 35-bis, 36, 37, 38: conversion of old sharecropping
    LEFT OUT L:1982:203 40: repeals the statutory extensions
    LEFT OUT L:1982:203 42: only its limit in time is used
    LEFT OUT L:1982:203 44, 59: tax relief and social insurance
    LEFT OUT L:1982:203 50: release of land for which there is a building permit; procedure and estimate
    LEFT OUT L:1982:203 53, 54, 57: contracts running in 1982, improvement tenancies, and autonomous provinces
    LEFT OUT L:1982:203 60, 61, 63: consolidated text, offices, entry into force
    LEFT OUT RD:1942:262 1628: least length by corporative rules
    LEFT OUT RD:1942:262 1630: lease without a term; what is left of it beside L. 203/1982 is not decided here
    LEFT OUT RD:1942:262 1631: wrong measure of the land, sent to the rules on sale
    LEFT OUT RD:1942:262 1634: says that artt. 1632 and 1633 are binding, but both are repealed
    LEFT OUT RD:1942:262 1638: share of the tenant in the compensation for expropriation
    LEFT OUT RD:1942:262 1640, 1641, 1642, 1643, 1644, 1645: tools and livestock handed over; the parties may agree otherwise
    LEFT OUT RD:1942:262 1646, 1652: outgoing and incoming tenant, and advances of seed by the landlord
    LEFT OUT RD:1942:262 1654: says that what precedes is binding, not how far back
    LEFT OUT L:1966:606 1: end of the lease on a sale to farmers is not modelled
    LEFT OUT DLGS:2001:228 6: the same laws hold for land of public bodies, which may withdraw with six months' notice
-/

namespace ItalianLaw.Civil.FarmLeases

open ItalianLaw.Core

/-! ## Who and what -/

/-- Share of the work needed on the land that comes from the tenant and the family; machines count. -/
structure Worker where
  ownWork : Rat
  /-- Cooperative of farm workers, group of farmers, or professional farmer (*imprenditore agricolo professionale*)
      insured as such. -/
  equated : Bool
  /-- Graduate or holder of a diploma in farming or forestry, or veterinary for livestock farms; at most 55 years old,
      who undertakes to farm for at least nine years. -/
  graduate : Bool

inductive Tenant where
  /-- *Coltivatore diretto*, or equated to one. -/
  | farmer
  | other
  deriving DecidableEq, Repr

/-- [L:1982:203 art. 6] «coloro che coltivano il fondo con il lavoro proprio e della propria famiglia, sempreche' tale
    forza lavorativa costituisca almeno un terzo di quella occorrente per le normali necessita' di coltivazione del
    fondo»
    [L:1982:203 art. 7] «Sono equiparati ai coltivatori diretti, ai fini della presente legge, anche le cooperative
    costituite dai lavoratori agricoli e i gruppi di coltivatori diretti», «in eta' non superiore ai cinquantacinque
    anni, che si impegnino ad esercitare in proprio la coltivazione dei fondi, per almeno nove anni», «anche gli
    imprenditori agricoli professionali iscritti nella previdenza agricola»
    The Civil Code asks for more: [RD:1942:262 art. 1647] «col lavoro prevalentemente proprio o di persone della sua
    famiglia». -/
def Worker.kind (w : Worker) : Tenant := if 1 / 3 ≤ w.ownWork ∨ w.equated ∨ w.graduate then .farmer else .other

inductive Agreement where
  | lease
  /-- *Mezzadria*, *colonia parziaria*. -/
  | sharecropping
  /-- *Compartecipazione agraria*. -/
  | cropSharing (seasonal : Bool)
  /-- *Soccida*. -/
  | livestockSharing
  /-- Grant for a crop between two main crops, or sale of grass for less than a year, on land under rotation. -/
  | betweenCropsOrGrass
  deriving DecidableEq, Repr

/-- Whether such a contract may be concluded today, even with the assistance of the farmers' organisations.
    [L:1982:203 art. 45] «E' fatto comunque divieto di stipulare contratti di mezzadria, colonia parziaria, di
    compartecipazione agraria, esclusi quelli stagionali e quelli di soccida.» -/
def Agreement.allowed : Agreement → Bool
  | .sharecropping => false
  | .cropSharing seasonal => seasonal
  | _ => true

/-- Whether the rules on farm leases govern a contract concluded after 6 May 1982. `givesLand`: it grants farm land or
    puts farm land among what is given.
    [L:1982:203 art. 27] «Le norme regolatrici dell'affitto dei fondi rustici si applicano anche a tutti i contratti
    agrari, stipulati dopo l'entrata in vigore della presente legge, aventi per oggetto la concessione di fondi rustici
    o tra le cui prestazioni vi sia il conferimento di fondi rustici.»
    [L:1982:203 art. 56] «non si applicano ai contratti agrari di compartecipazione limitata a singole coltivazioni
    stagionali ne' alle concessioni per coltivazioni intercalari ne' alle vendite di erbe di durata inferiore ad un anno
    quando si tratta di terreni non destinati a pascolo permanente, ma soggetti a rotazione agraria» -/
def Agreement.governedAsLease (a : Agreement) (givesLand : Bool) : Bool :=
  match a with
  | .lease => true
  | .cropSharing true | .betweenCropsOrGrass => false
  | .sharecropping | .cropSharing false | .livestockSharing => givesLand

/-- A sharecropping contract may not be concluded, and if land is given under one the rules on leases apply to it. -/
theorem sharecropping_is_a_lease :
    Agreement.sharecropping.allowed = false ∧ Agreement.sharecropping.governedAsLease true = true := ⟨rfl, rfl⟩

/-! ## Clauses against the law -/

/-- How the agreement was made. -/
inductive Making where
  | alone
  /-- With the assistance of the organisation of each party, among the most representative nationally, or as a
      settlement before the competent court. -/
  | assisted
  deriving DecidableEq, Repr

/-- Whether a clause that departs from the rules on farm contracts stands. `entryMoney`: it promises a sum for being let
    in; `research`: a clause for research or teaching on the farm of a university or a farming school.
    [L:1982:203 art. 58] «Tutte le norme previste nella presente legge sono inderogabili. Le convenzioni in contrasto
    con esse sono nulle di pieno diritto e la loro nullita' puo' essere rilevata anche d'ufficio, salvo il disposto
    degli articoli 45 e 51.»
    [L:1982:203 art. 45] «Sono validi tra le parti, anche in deroga alle norme vigenti in materia di contratti agrari,
    gli accordi, anche non aventi natura transattiva, stipulati tra le parti stesse in materia di contratti agrari con
    l'assistenza delle rispettive organizzazioni professionali agricole maggiormente rappresentative a livello
    nazionale, tramite le loro organizzazioni provinciali, e le transazioni stipulate davanti al giudice competente.»
    «E' fatto altresi' divieto di corrispondere somme per buona entrata.»
    [L:1982:203 art. 51] «sono valide le clausole particolari previste per consentire lo svolgimento delle attivita' di
    ricerca, didattiche e scientifiche»
    Reading adopted: the ban on entry money holds for assisted agreements too, since it is placed beside the ban on
    sharecropping, which holds in any event: [L:1982:203 art. 45] «E' fatto comunque divieto». The sentence on entry
    money does not repeat that word. -/
def departureStands (m : Making) (entryMoney research : Bool) : Bool := !entryMoney && (m == .assisted || research)

/-- Last day on which a tenant can attack a waiver or a settlement of his rights made without that assistance.
    [L:1971:11 art. 23] «Le rinunce e le transazioni, che hanno per oggetto diritti dell'affittuario derivanti dalla
    presente legge e da ogni altra legge, nazionale o regionale, non sono valide. L'impugnazione deve essere proposta a
    pena di decadenza nei termini stabiliti dall'articolo 2113 del codice civile.»
    An assisted agreement cannot be attacked in this way: [L:1971:11 art. 23] «Sono validi tra le parti, anche in deroga
    alle norme vigenti in materia di contratti agrari, gli accordi». The other exception of the Civil Code is for
    settlements of labour disputes: [RD:1942:262 art. 2113] «Le disposizioni del presente articolo non si applicano alla
    conciliazione intervenuta».
    [RD:1942:262 art. 2113] «entro sei mesi dalla data di cessazione del rapporto o dalla data della rinunzia o della
    transazione, se queste sono intervenute dopo la cessazione medesima» -/
def attackWaiverBy (leaseEnded waived : Date) : Date :=
  plainExpiry (if leaseEnded < waived then waived else leaseEnded) (.months 6)

/-! ## Form -/

/-- Whether an oral lease of farm land stands, whatever its length.
    [L:1982:203 art. 41] «I contratti agrari ultranovennali, compresi quelli in corso, anche se verbali o non
    trascritti, sono validi ed hanno effetto anche riguardo ai terzi.» Up to nine years art. 1350 of the Civil Code asks
    for no writing either. -/
def oralLeaseStands (_years : Nat) : Bool := true

/-- FINDING: by the general rule an oral lease of land for fifteen years, the least length of a farm lease, is void; by
    art. 41 it is valid for farm land, and binds third parties though not registered. The list of art. 1350 does not
    mention this exception. -/
theorem oral_farm_lease_stands :
    ContractForm.voidForForm (.leaseOfLand (some (15 * 12))) .oral = some true ∧
    ContractForm.voidForForm .leaseOfFarmLand .oral = some false ∧ oralLeaseStands 15 = true := by decide

/-- Whether the contract has to be proved in writing, which is not the same as being void without it.
    [L:1966:606 art. 3] «Il contratto di affitto di fondi rustici a conduttore non coltivatore diretto deve essere
    provato per iscritto.» Art. 41 of the later law says that oral contracts are valid and does not speak of proof. -/
def writtenProof : Tenant → Bool
  | .farmer => false
  | .other => true

/-! ## Length -/

inductive Land where
  | ordinary
  /-- One or more plots in a mountain zone named by the region, which do not make a sufficient farm even with the other
      land of the tenant. -/
  | mountainPlots
  /-- Mountain land for summer grazing, with buildings for people and animals. -/
  | summerPasture
  /-- Land let, as local usage has it, for less than a farm year. -/
  | shortByUsage
  deriving DecidableEq, Repr

/-- Least length in years.
    [L:1982:203 art. 1] «I contratti di affitto a coltivatori diretti, singoli o associati, hanno la durata minima di
    quindici anni, salvo quanto previsto dalla presente legge.»
    [L:1982:203 art. 22] «La durata minima dei contratti di affitto a conduttore non coltivatore diretto, prevista
    dall'articolo 17 della legge 11 febbraio 1971, n. 11, e' di quindici anni»
    [L:1982:203 art. 3] «e' ridotta a sei anni, quando oggetto del contratto siano uno o piu' appezzamenti di terreno
    non costituenti, neppure unitamente ad altri fondi condotti dall'affittuario, una unita' produttiva idonea»
    [L:1982:203 art. 23] «Al contratto di affitto a conduttore non coltivatore diretto si applicano le norme previste
    negli articoli 3, 5, 15, 16, 17, 18, 20, 21, 42, 43 e 45.»
    [L:1982:203 art. 52] «possono essere stipulati contratti di affitto di durata inferiore a quella stabilita
    dall'articolo 1, purche' non inferiore a sei anni»
    `none`, for a tenant who is not a farmer: summer pasture, because art. 52 departs from art. 1 only and art. 23 does not
    name it; and leases that are short by local usage, which L. 606/1966 took out of its own least length,
    [L:1966:606 art. 4] «Le norme dell'articolo 1 non si applicano ai contratti di affitto che, secondo gli usi locali,
    hanno durata inferiore all'annata agraria.» Art. 22 raises that length and does not say whether the exception is left.
    -/
def leastYears : Tenant → Land → Option Nat
  | _, .ordinary => some 15
  | _, .mountainPlots => some 6
  | .farmer, .summerPasture => some 6
  | .farmer, .shortByUsage => some 15
  | .other, .summerPasture | .other, .shortByUsage => none

/-- Length in years when `agreed` years were agreed (`none`: nothing).
    Reading adopted: a shorter length is void by art. 58, and the least one takes its place, because art. 1 says that
    the contracts have it. An assisted agreement (art. 45) may be shorter. At most thirty years, [RD:1942:262 art. 1573]
    «Salvo diverse norme di legge, la locazione non puo' stipularsi per un tempo eccedente i trenta anni. Se stipulata per
    un periodo piu' lungo o in perpetuo, e' ridotta al termine suddetto.» For land to be planted with trees [RD:1942:262 art. 1629] «puo' essere stipulato per
    un termine massimo di novantanove anni». Result `none`: the least length is open (`leastYears`); an assisted
    agreement goes beyond thirty years, where it is open whether art. 1573 is one of the rules on farm contracts that it
    may set aside; or more than ninety-nine years, for which art. 1629 does not say what follows. -/
def years (t : Tenant) (l : Land) (m : Making) (trees : Bool) (agreed : Option Nat) : Option Nat :=
  if trees && agreed.any (decide <| 99 < ·) then none
  else match m, agreed with
    | .assisted, some n => if trees || decide (n ≤ 30) then some n else none
    | _, _ => (leastYears t l).map fun least =>
        if trees then max least (agreed.getD 0) else min 30 (max least (agreed.getD 0))

/-- Five years agreed by the parties alone are fifteen; with the assistance of their organisations they are five. -/
theorem assistance_matters (t : Tenant) :
    years t .ordinary .alone false (some 5) = some 15 ∧ years t .ordinary .assisted false (some 5) = some 5 := by
  cases t <;> decide

/-- Without assistance a lease of ordinary farm land runs from fifteen to thirty years, and as agreed only within these
    limits. -/
theorem ordinary_length (t : Tenant) (n : Nat) :
    years t .ordinary .alone false (some n) = some (min 30 (max 15 n)) ∧
    (years t .ordinary .alone false (some n) = some n ↔ 15 ≤ n ∧ n ≤ 30) := by
  have h : years t .ordinary .alone false (some n) = some (min 30 (max 15 n)) := by cases t <;> simp [years, leastYears]
  refine ⟨h, ?_⟩
  rw [h, Option.some.injEq]
  omega

/-! ## Renewal and new lease -/

/-- Whether the notice against renewal is in time and in form. `letter`: registered letter with return receipt;
    `served`: served deed, which only the law on other tenants names.
    [L:1982:203 art. 4] «La disdetta deve essere comunicata almeno un anno prima della scadenza del contratto, mediante
    lettera raccomandata con avviso di ricevimento.»
    [L:1966:606 art. 1] «Se non e' stata data disdetta da una delle parti almeno dodici mesi prima della scadenza, il
    contratto si rinnova per lo stesso periodo.»
    [L:1966:606 art. 1] «non hanno effetto se non sono comunicate mediante raccomandata con avviso di ricevimento o
    mediante atto notificato» -/
def noticeGood (t : Tenant) (communicated expiry : Date) (letter served : Bool) : Bool :=
  decide (communicated.addYears 1 ≤ expiry) && (letter || (served && t == .other))

/-- Years for which the lease goes on in the absence of such a notice; `last`: length of the term that ends.
    [L:1982:203 art. 4] «il contratto di affitto si intende tacitamente rinnovato per il periodo minimo,
    rispettivamente, di quindici anni per l'affitto ordinario e di sei anni per l'affitto particellare, e cosi' di
    seguito» For other tenants art. 23 does not refer to art. 4, and L. 606/1966 is the rule: [L:1966:606 art. 1] «il
    contratto si rinnova per lo stesso periodo». But their least length runs anew from each contract,
    [L:1982:203 art. 22] «sia nel caso di nuova convenzione sottoscritta sia nel caso di tacita rinnovazione e proroga del
    precedente contratto».
    `none`: with a farmer, summer pasture and leases short by usage, of which art. 4 does not speak; with another tenant, a
    term shorter than the least length (fifteen years where that length is itself open), for which the two articles do not
    agree. -/
def renewedFor (t : Tenant) (l : Land) (last : Nat) : Option Nat :=
  match t, l with
  | .farmer, .ordinary => some 15
  | .farmer, .mountainPlots => some 6
  | .farmer, .summerPasture | .farmer, .shortByUsage => none
  | .other, _ => if (leastYears .other l).getD 15 ≤ last then some last else none

/-- FINDING: a lease that nobody ends in time does not go on for its own length with a farmer: five years, agreed with
    assistance, become fifteen more, and so do twenty. With another tenant twenty years are followed by twenty; what follows
    five is open. The parties can agree otherwise with assistance. -/
theorem short_lease_renews_long :
    renewedFor .farmer .ordinary 5 = some 15 ∧ renewedFor .farmer .ordinary 20 = some 15 ∧
    renewedFor .other .ordinary 20 = some 20 ∧ renewedFor .other .ordinary 5 = none := by decide

/-- The old lease ends and the landlord lets the land to somebody else. -/
structure NewLease where
  expiry : Date
  /-- The tenant said that he does not want to renew, or the lease ended for his grave breach or his withdrawal. -/
  tenantOut : Bool
  /-- Day on which the offers received were communicated by registered letter with return receipt. -/
  offersTold : Option Date
  letOn : Date
  /-- The terms given to the third person are better than those communicated. -/
  betterTerms : Bool

/-- Whether the landlord told the offers in time.
    [L:1982:203 art. 4-bis] «deve comunicare al conduttore le offerte ricevute, mediante lettera raccomandata con avviso
    di ricevimento, almeno novanta giorni prima della scadenza» -/
def NewLease.toldInTime (n : NewLease) : Bool := n.offersTold.any fun d => decide (d.addDays 90 ≤ n.expiry)

/-- Last day for the tenant to offer the same terms, in the same form.
    [L:1982:203 art. 4-bis] «entro quarantacinque giorni dal ricevimento della comunicazione di cui al comma 1 e nelle
    forme ivi previste, offre condizioni uguali» -/
def matchOfferBy (received : Date) : Date := plainExpiry received (.days 45)

/-- Whether the tenant can still take the place of the third person on `today`.
    [L:1982:203 art. 4-bis] «L'obbligo di cui al comma 1 non ricorre quando il conduttore abbia comunicato che non
    intende rinnovare l'affitto e nei casi di cessazione del rapporto di affitto per grave inadempienza o recesso del
    conduttore»
    [L:1982:203 art. 4-bis] «Nel caso in cui il locatore entro i sei mesi successivi alla scadenza del contratto abbia
    concesso il fondo in affitto a terzi senza preventivamente comunicare le offerte ricevute secondo le modalita' e i
    termini di cui al comma 1 ovvero a condizioni piu' favorevoli di quelle comunicate al conduttore, quest'ultimo
    conserva il diritto di prelazione da esercitare nelle forme di cui al comma 3
    entro il termine di un anno dalla scadenza del contratto non rinnovato.»
    Reading adopted: a lease to a third person made before the old one expired counts as made within the six months. -/
def NewLease.tenantMayStepIn (n : NewLease) (today : Date) : Bool :=
  !n.tenantOut && decide (n.letOn ≤ plainExpiry n.expiry (.months 6)) && (!n.toldInTime || n.betterTerms) &&
    decide (today ≤ plainExpiry n.expiry (.years 1))

/-- FINDING: art. 4-bis lets the tenant step in only against a lease made within six months of the expiry. A landlord who
    told nobody of the offers and lets the land a day later keeps the new tenant. Whether he owes damages for not having told
    offers that he had at the expiry the article does not say. -/
theorem six_months_of_patience :
    NewLease.tenantMayStepIn ⟨⟨2026, 11, 10⟩, false, none, ⟨2027, 5, 10⟩, false⟩ ⟨2027, 11, 10⟩ = true ∧
    NewLease.tenantMayStepIn ⟨⟨2026, 11, 10⟩, false, none, ⟨2027, 5, 11⟩, false⟩ ⟨2027, 11, 10⟩ = false := by decide

/-! ## Withdrawal and termination -/

/-- Last day of the farm year in which `d` falls. [L:1982:203 art. 39] «Ai fini della presente legge l'annata agraria ha
    inizio l'11 novembre.» -/
def farmYearEnd (d : Date) : Date :=
  if d ≤ ⟨d.year, 11, 10⟩ then ⟨d.year, 11, 10⟩ else ⟨d.year + 1, 11, 10⟩

/-- Day on which the lease ends when the tenant gives notice, unless its term expires before. No reason is needed, and a clause that takes the right
    away falls under `departureStands`.
    [L:1982:203 art. 5] «L'affittuario coltivatore diretto puo' sempre recedere dal contratto col semplice preavviso da
    comunicarsi al locatore, mediante lettera raccomandata con avviso di ricevimento, almeno un anno prima della
    scadenza dell'annata agraria.» For other tenants art. 23 refers to the same article. -/
def withdrawalEnds (communicated : Date) : Date := farmYearEnd (communicated.addYears 1)

/-- One day costs a year: notice on 10 November 2026 ends the lease in 2027, on 11 November in 2028. -/
theorem withdrawal_cliff :
    withdrawalEnds ⟨2026, 11, 10⟩ = ⟨2027, 11, 10⟩ ∧ withdrawalEnds ⟨2026, 11, 11⟩ = ⟨2028, 11, 10⟩ := by decide

/-- Breach by the tenant. -/
inductive Breach where
  /-- Rent unpaid, in years of rent; `credit`: he proves a credit at least as high, or repairs of the house that he may
      set off. -/
  | unpaidRent (yearsOfRent : Rat) (credit : Bool)
  /-- Bad farming, neglect of the land or its equipment, sublease, or another breach; gravity is for the court. -/
  | other (grave : Finding)

/-- [L:1982:203 art. 5] «La morosita' del conduttore costituisce grave inadempimento ai fini della pronunzia di
    risoluzione del contratto ai sensi del secondo comma del presente articolo quando si concreti nel mancato pagamento
    del canone per almeno una annualita'.»
    [L:1973:508 art. 2] «Non puo' essere dichiarata risoluzione del contratto per morosita', qualora l'affittuario,
    convenuto in giudizio, dimostri un credito per somme pari o superiori all'importo del canone non pagato», «o per le
    spese fatte ai sensi del primo comma dell'art. 16 della legge 11 febbraio 1971, n. 11»
    [L:1973:508 art. 2] «salvo quanto previsto dal terzo comma dell'art. 23» concerns the old extensions. -/
def Breach.grave : Breach → Option Bool
  | .unpaidRent y credit => some (decide (1 ≤ y) && !credit)
  | .other g => g.decide true false

/-- Whether the court can end the lease. `objected`: arrival of the registered letter in which the landlord names the
    breach; `cured`: day on which the tenant put it right.
    [L:1982:203 art. 5] «Prima di ricorrere all'autorita' giudiziaria, il locatore e' tenuto a contestare all'altra
    parte, mediante lettera raccomandata con avviso di ricevimento, l'inadempimento e ad illustrare le proprie motivate
    richieste. Ove il conduttore sani l'inadempienza entro tre mesi dal ricevimento di tale comunicazione, non si da'
    luogo alla risoluzione del contratto.» -/
def Breach.endsLease (b : Breach) (objected cured : Option Date) : Option Bool :=
  match objected with
  | none => some false
  | some o => if cured.any (fun c => decide (c ≤ plainExpiry o (.months 3))) then some false else b.grave

theorem no_letter_no_termination (b : Breach) (c : Option Date) : b.endsLease none c = some false := rfl

/-- Eleven months of rent unpaid are not enough, twelve are. -/
theorem one_year_of_rent (o : Date) :
    (Breach.unpaidRent (11 / 12) false).endsLease (some o) none = some false ∧
    (Breach.unpaidRent 1 false).endsLease (some o) none = some true := by
  constructor <;> simp only [Breach.endsLease, Breach.grave, Option.any_none, Bool.false_eq_true, ite_false] <;>
    decide +kernel

/-- Whether a landlord farmer can take the land back before the end for himself or his family.
    [L:1982:203 art. 42] «Per tutti i contratti agrari previsti dalla presente legge in corso, o in regime di proroga,
    alla data di entrata in vigore della medesima»: 6 May 1982. For later contracts the law gives no such right; the
    conditions for the old ones are not modelled. -/
def retakeOpen (concluded : Date) : Bool := decide (concluded ≤ ⟨1982, 5, 6⟩)

/-! ## Sublease -/

/-- Last day for the landlord to attack a sublease.
    [L:1982:203 art. 21] «Sono vietati i contratti di subaffitto, di sublocazione e comunque di subconcessione dei fondi
    rustici. La violazione del divieto, ai fini della dichiarazione di nullita' del subaffitto o della subconcessione,
    della risoluzione del contratto di affitto e della restituzione del fondo, puo' essere fatta valere soltanto dal
    locatore, entro quattro mesi dalla data in cui ne e' venuto a conoscenza.»
    If the landlord consents: [RD:1942:262 art. 1649] «questo e' considerato come locazione diretta tra il locatore e il
    nuovo affittuario». -/
def attackSubleaseBy (learned : Date) : Date := plainExpiry learned (.months 4)

/-- Last day on which the subtenant may stay in the place of the tenant. `attacked`: day on which the landlord used his
    right, if he did.
    [L:1982:203 art. 21] «Se il locatore non si avvale di tale facolta', il subaffittuario o il subconcessionario
    subentra nella posizione giuridica dell'affittuario o del concessionario. Se il locatore fa valere i propri diritti,
    il subaffittuario o il subconcessionario ha facolta' di subentrare nella posizione giuridica dell'affittuario o del
    concessionario per tre annate agrarie a partire dalla scadenza di quella in corso e
    comunque per una durata non eccedente quella del contratto originario.»
    Reading adopted: the farm year in course is the one in which the landlord acts. -/
def subtenantStays (leaseEnds : Date) (attacked : Option Date) : Date :=
  match attacked with
  | none => leaseEnds
  | some d => let three := (farmYearEnd d).addYears 3; if three ≤ leaseEnds then three else leaseEnds

/-- FINDING: the ban on subleases does not free the land at once. A landlord who acts in March 2026 against a lease that
    runs to 2035 may have the subtenant until November 2029. -/
theorem banned_and_still_there : subtenantStays ⟨2035, 11, 10⟩ (some ⟨2026, 3, 1⟩) = ⟨2029, 11, 10⟩ := by decide

/-! ## Rent and lost crops -/

/-- Whether a rent in crops, or in a share of them, is allowed.
    [L:1962:567 art. 1] «Nell'affitto di fondo rustico il canone e' determinato e corrisposto in denaro.» The later law
    repeals [L:1962:567 art. 18] «ogni altra norma incompatibile con la presente legge»; the Civil Code still prints
    [RD:1942:262 art. 1639] «Il fitto puo' consistere anche in una quota ovvero in una quantita' fissa o variabile dei
    frutti del fondo locato.» An assisted agreement may depart from the first rule (`departureStands`).
    What becomes of a rent in crops agreed otherwise the law does not say. Nor is it decided here whether a greatest
    rent is left: the table of art. 9 of L. 203/1982 was declared unconstitutional
    ([L:1982:203 art. 9] «"l'illegittimita' costituzionale" del presente articolo»), and so were the older multipliers that
    art. 3 of L. 567/1962 still prints (judgment n. 153 of 1977, in its notes). -/
def rentInCropsAllowed (m : Making) : Bool := m == .assisted

/-- Whether the tenant can ask for less rent because crops were lost by accident. `lost`: part of the normal yield of
    the year; `madeGood`: the loss is made up for by earlier crops.
    [L:1962:567 art. 12] «La riduzione del canone di cui agli articoli 1635, comma primo, secondo e terzo, e 1636 del
    Codice civile, e' ammessa in relazione a ciascuna annata agraria a favore dell'affittuario, qualora per caso
    fortuito si verifichi perimento di frutti non ancora separati o mancata produzione di essi, in misura non inferiore
    al terzo della normale produzione.»
    [RD:1942:262 art. 1635] «salvo che la perdita trovi compenso nei precedenti raccolti»
    `none`: the loss is made good. The later law looks at each year alone and does not say whether this exception is
    left. -/
def reductionOpen (lost : Rat) (madeGood : Bool) : Option Bool :=
  if lost < 1 / 3 then some false else if madeGood then none else some true

/-- Limit of the Civil Code alone. [RD:1942:262 art. 1635] «almeno la meta' dei frutti di un anno non ancora separati
    perisce per caso fortuito»
    [RD:1942:262 art. 1636] «la perdita per caso fortuito di almeno la meta' dei frutti» -/
def codeLimitReached (lost : Rat) : Bool := decide (1 / 2 ≤ lost)

/-- Whoever reads only the first words of the Civil Code misses the losses between a third and a half. -/
theorem two_fifths_lost : codeLimitReached (2 / 5) = false ∧ reductionOpen (2 / 5) false = some true := by
  constructor <;> decide +kernel

/-- [RD:1942:262 art. 1635] «La riduzione non puo' mai eccedere la meta' del fitto.»
    [RD:1942:262 art. 1636] «in misura non superiore alla meta'» What the tenant gets otherwise for the loss is also taken into
    account ([RD:1942:262 art. 1635] «si deve tener conto degli indennizzi»); that is not modelled. -/
def reducedRent (rent reduction : NatCents) : NatCents := rent - min reduction (rent / 2)

theorem at_least_half_is_paid (r x : NatCents) : r ≤ 2 * reducedRent r x := by unfold reducedRent NatCents at *; omega

/-- Whether a clause that puts the risk of accidents on the tenant stands. `ordinary`: accidents that the parties could
    reasonably think probable.
    [RD:1942:262 art. 1637] «L'affittuario puo', con patto espresso, assumere il rischio dei casi fortuiti ordinari.
    Sono reputati tali i fortuiti che, avuto riguardo ai luoghi e a ogni altra circostanza, le parti potevano
    ragionevolmente ritenere probabili. E' nullo il patto col quale l'affittuario si assoggetta ai casi fortuiti
    straordinari.» -/
def riskClauseStands (express ordinary : Bool) : Bool := express && ordinary

/-- Whether the court may let a farmer who took that risk pay by instalments.
    [RD:1942:262 art. 1648] «Il giudice, con riguardo alle condizioni economiche dell'affittuario, puo' disporre il
    pagamento rateale del fitto se per un caso fortuito ordinario, le cui conseguenze l'affittuario ha assunte a suo
    carico, si verifica la perdita di almeno la meta' dei frutti del fondo.» -/
def instalmentsPossible (tookTheRisk : Bool) (lost : Rat) : Bool := tookTheRisk && decide (1 / 2 ≤ lost)

/-! ## Improvements and compensation -/

/-- Whether the tenant may carry out works.
    [L:1982:203 art. 16] «Ciascuna delle parti puo' eseguire opere di miglioramento fondiario, addizioni e
    trasformazioni degli ordinamenti produttivi e dei fabbricati rurali, purche' le medesime non modifichino la
    destinazione agricola del fondo», «in mancanza di un preventivo accordo, deve
    comunicare all'altra parte e all'ispettorato provinciale dell'agricoltura»
    [L:1982:203 art. 16] «il proprietario del fondo deve fare conoscere, entro sessanta giorni dalla comunicazione di
    cui al comma precedente», «In caso di dichiarazione negativa o di silenzio, l'affittuario puo' procedere senz'altro»
    [L:1982:203 art. 19] «L'affittuario puo' eseguire piccoli miglioramenti in deroga alle procedure previste
    dall'articolo 16, previa comunicazione da inviarsi al concedente, venti giorni prima della esecuzione delle opere,
    mediante lettera raccomandata con avviso di ricevimento.» -/
inductive Works where
  | agreed
  /-- `told`: day on which the favourable decision of the office was communicated; `ownerWillDoIt`: his answer, if he
      gave one. If he says that he will and does not start or finish in time, the tenant may do the works after all. -/
  | approved (told : Date) (ownerWillDoIt : Option Bool)
  /-- Done with the work of the tenant and the family, without changing what is grown. For a tenant who is not a farmer art.
      23 does not name art. 19: enter such works as `agreed` or `approved`. -/
  | small (letterSent : Date)
  deriving DecidableEq, Repr

def Works.mayStart (w : Works) (keepsFarmUse : Bool) (today : Date) : Bool :=
  keepsFarmUse && match w with
    | .agreed => true
    | .approved _ (some ownerWillDoIt) => !ownerWillDoIt
    | .approved told none => decide (plainExpiry told (.days 60) < today)
    | .small sent => decide (sent.addDays 20 ≤ today)

/-- What is due to the tenant for improvements when the lease ends; what they cost does not matter. A clause that gives
    less falls under `departureStands`. The tenant keeps the land until paid.
    [L:1982:203 art. 17] «L'affittuario che ha eseguito le opere di cui al primo comma dell'articolo 16 ha diritto ad
    una indennita' corrispondente all'aumento del valore di mercato conseguito dal fondo a seguito dei miglioramenti da
    lui effettuati e quale risultante al momento della cessazione del rapporto, con
    riferimento al valore attuale di mercato del fondo non trasformato.»
    [L:1982:203 art. 17] «All'affittuario compete la ritenzione del fondo»
    [L:1982:203 art. 20] «salvo che il locatore non presti idonea garanzia»
    The court may allow instalments [L:1982:203 art. 20] «entro cinque anni».
    Not modelled: public funds of a tenant who does not farm as a main occupation, which [L:1982:203 art. 17] «non sono
    computati», and the seller of the land, who is freed if the deed declares the debt. -/
def improvementsDue (valueWith valueWithout : NatCents) : NatCents := valueWith - valueWithout

inductive EndOfLease where
  /-- Ended early without fault of the tenant. -/
  | earlyWithoutFault
  | tenantWithdrew
  | expired
  deriving DecidableEq, Repr

/-- Least and greatest compensation of a tenant, for this yearly rent and number of years left; the court fixes the sum
    if the parties do not agree.
    [L:1982:203 art. 43] «In tutti i casi di risoluzione incolpevole di contratti di affitto», «a fronte
    dell'interruzione della durata del contratto, un equo indennizzo»
    [L:1982:203 art. 43] «non puo' essere superiore a dodici annualita' del canone ne' inferiore al canone relativo alle
    annualita' residue di durata del contratto, purche' non superiori a dodici»
    [L:1982:203 art. 43] «L'indennizzo non compete in caso di recesso unilaterale da parte dell'affittuario», «e di
    cessazione del rapporto alla naturale scadenza contrattuale»
    Reading adopted: with more than twelve years left the least is twelve rents. The words could also mean that there is
    then no least sum; but then a tenant who loses thirteen years would be worse off than one who loses twelve. -/
def compensation (e : EndOfLease) (rent yearsLeft : Nat) : Option (Nat × Nat) :=
  match e with
  | .earlyWithoutFault => some (rent * min yearsLeft 12, rent * 12)
  | .tenantWithdrew | .expired => none

/-- The limits never cross, and from twelve years left on they leave the court no choice. -/
theorem compensation_limits (r y lo hi : Nat) (h : compensation .earlyWithoutFault r y = some (lo, hi)) :
    lo ≤ hi ∧ (12 ≤ y → lo = hi) := by
  simp only [compensation, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1 h2
  refine ⟨Nat.mul_le_mul_left _ (Nat.min_le_right _ _), fun hy => ?_⟩
  rw [Nat.min_eq_right hy]

/-! ## Death, family, heirs -/

/-- Last day of the lease after a death. `heirFarms`: among the heirs of the tenant somebody has farmed and goes on
    farming as a farmer or as a main occupation.
    [L:1982:203 art. 49] «I contratti agrari non si sciolgono per la morte del concedente. In caso di morte
    dell'affittuario, mezzadro, colono, compartecipante o soccidario, il contratto si scioglie alla fine dell'annata
    agraria in corso, salvo che tra gli eredi vi sia persona che abbia esercitato e continui ad
    esercitare attivita' agricola in qualita' di coltivatore diretto o di imprenditore a titolo principale»
    Not here: a lease held by a family business, of which art. 48 says [L:1982:203 art. 48] «Il rapporto continua anche con
    un solo familiare, purche' la sua forza lavorativa costituisca almeno un terzo di quella occorrente». -/
def endsAfterDeath (tenantDied heirFarms : Bool) (leaseEnds died : Date) : Date :=
  if tenantDied && !heirFarms && decide (farmYearEnd died ≤ leaseEnds) then farmYearEnd died else leaseEnds

/-- Whether an heir of the owner becomes by law the tenant of the shares of the other heirs, under this law and from the
    day of the death. It limits what the heirs can do with the land in a division (`Family/SuccessionAgreements.lean`).
    [L:1982:203 art. 49] «Nel caso di morte del proprietario di fondi rustici condotti o coltivati direttamente da lui o
    dai suoi familiari, quelli tra gli eredi che, al momento dell'apertura della successione, risultino avere esercitato
    e continuino ad esercitare su tali fondi attivita' agricola», «hanno diritto a
    continuare nella conduzione o coltivazione dei fondi stessi anche per le porzioni ricomprese nelle quote degli altri
    coeredi e sono considerati affittuari di esse»
    [L:1982:203 art. 49] «L'alienazione della propria quota dei fondi o di parte di essa effettuata da parte degli eredi
    di cui al comma precedente e' causa di decadenza dal diritto» -/
def heirBecomesTenant (landFarmedByOwnerOrFamily heirFarmedAndGoesOn soldPartOfShare : Bool) : Bool :=
  landFarmedByOwnerOrFamily && heirFarmedAndGoesOn && !soldPartOfShare

/-- Whether the tenant may hand the lease to a member of the family without the consent of the landlord.
    [L:1982:203 art. 48] «Qualora non sussista impresa familiare, il contratto puo' essere ceduto dal concessionario,
    anche senza il consenso del locatore, ad uno o piu' componenti la propria famiglia che continuino la diretta
    conduzione o coltivazione del fondo, purche' gia' svolgano da almeno tre anni attivita' agricola a
    titolo principale.»
    For debts of the family: [L:1982:203 art. 48] «salvo patto contrario, anche gli altri» members answer. -/
def familyMayTakeOver (familyBusiness goesOnFarming : Bool) (yearsInFarming : Nat) : Bool :=
  !familyBusiness && goesOnFarming && decide (3 ≤ yearsInFarming)

/-- Last day to use the pre-emption when stock, tools or livestock are sold by the other party.
    [L:1982:203 art. 35] «Il diritto di prelazione deve essere esercitato entro il termine perentorio di quindici giorni
    dalla comunicazione scritta, mediante lettera raccomandata con ricevuta di ritorno.» -/
def buyStockBy (told : Date) : Date := plainExpiry told (.days 15)

end ItalianLaw.Civil.FarmLeases
