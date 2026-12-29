import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture
import ItalianLaw.Core.Terms

/-!
# Internships

Agreement, length, numbers and consequences of a training internship (*tirocinio*).
Text: L. 24 June 1997, n. 196, art. 18; D.M. 25 March 1998, n. 142; D.L. 30 April 2026, n. 62, art. 4-bis.

L. 92/2012, art. 1, paras. 34 to 36, are repealed: what they said is not in the text any more. In their place stand paras. 720
to 726-bis of art. 1 of L. 234/2021. They are modelled without quotation, except para. 726-bis: the text at hand gives the
present wording of that article until 31 December 2026 only.

COVERS L:1997:196 18
COVERS DM:1998:142 1-10
COVERS DL:2026:62 4-bis
LEFT OUT L:2012:92 1: paras. 34 to 36 on internships are repealed; the rest of the article is not on internships
LEFT OUT L:1997:196 18: principles for the regulation, which is used here; public funds; internships counted among the disabled to be hired
LEFT OUT DL:1996:510 9-bis: how employment is notified, and by whom, in other cases
LEFT OUT DM:1998:142 2: revocation of the regional authorization
LEFT OUT DM:1998:142 5, 6, 8, 9, 10: copies to the authorities, credits for study, foreigners, refunds, repeals

Not modelled: the rules of the regions, and the guidelines that para. 721 of L. 234/2021 asks the State and the regions to
agree on (allowance, longest time, numbers, share of interns to be hired). They are not in the sources. The decree of 1998 is
in the text without an end; how far regional rules have taken its place is not said there, so its limits are called `byDecree`.
Letter a of para. 721, which would have kept such internships for persons hard to include in society, was struck down in 2023.
D.L. 138/2011, art. 11 (six months, recent graduates only) was struck down in 2012 and is not used.
-/

namespace ItalianLaw.Labour.Internships

open ItalianLaw.Core

/-! ## The agreement -/

/-- Curricular if it serves to obtain a formally recognized title of study, extracurricular otherwise
    (L. 234/2021, art. 1, para. 720). -/
inductive Kind where
  | curricular | extracurricular
  deriving DecidableEq, Repr

/-- Who promotes the internship. A private body for profit is outside: a centre with an agreement or an accreditation is on the
    list without a word on profit, but the act admits only [L:1997:196 art. 18] «soggetti privati non aventi scopo di lucro».
    [DM:1998:142 art. 2] «agenzie per l'impiego», «universita' e istituti di istruzione universitaria statali e non statali»,
    «provveditorati agli studi», «istituzioni scolastiche statali e non statali che rilascino titoli di studio con valore
    legale», «centri pubblici o a partecipazione pubblica di formazione professionale e/o orientamento nonche' centri operanti in
    regime di convenzione con la regione o la provincia competente, ovvero accreditati», «comunita'
    terapeutiche, enti ausiliari e cooperative sociali purche' iscritti negli specifici albi regionali, ove esistenti»,
    «servizi di inserimento lavorativo per disabili» -/
inductive Promoter where
  | listed
  /-- [DM:1998:142 art. 2] «istituzioni formative private, non aventi scopo di lucro, diverse da quelle indicate in
      precedenza, sulla base di una specifica autorizzazione» -/
  | privateNonProfit (authorizedByRegion : Bool)
  | other
  deriving DecidableEq, Repr

def Promoter.admitted : Promoter → Bool
  | .listed => true
  | .privateNonProfit authorized => authorized
  | .other => false

/-- Papers of an internship. [DM:1998:142 art. 4] «I tirocini sono svolti sulla base di apposite convenzioni stipulate tra i
    soggetti promotori e i datori di lavoro pubblici e privati. Alla convenzione, che puo' riguardare piu' tirocini, deve essere
    allegato un progetto formativo e di orientamento per ciascun tirocinio, contenente: a) obiettivi e modalita' di svolgimento
    del tirocinio», «b) i nominativi del tutore incaricato dal soggetto promotore e del responsabile aziendale; c) gli estremi
    identificativi delle assicurazioni di cui all'articolo 3; d) la durata ed il periodo di svolgimento del tirocinio; e) il
    settore aziendale di inserimento» -/
structure Papers where
  /-- Between promoter and host; the text does not make the intern a party to it. -/
  agreement : Bool
  ownProject : Bool
  aims : Bool
  tutorAndCompanyContact : Bool
  insuranceDetails : Bool
  lengthAndPeriod : Bool
  sector : Bool
  deriving DecidableEq, Repr

/-- The papers have all that the decree asks for. It does not say what an internship without them is worth. -/
def Papers.complete (p : Papers) : Bool :=
  p.agreement && p.ownProject && p.aims && p.tutorAndCompanyContact && p.insuranceDetails && p.lengthAndPeriod && p.sector

/-- Two insurances, both by the promoter. [DM:1998:142 art. 3] «I soggetti promotori sono tenuti ad assicurare i tirocinanti
    contro gli infortuni sul lavoro presso l'Istituto nazionale per l'assicurazione contro gli infortuni sul lavoro (INAIL),
    nonche' presso idonea compagnia assicuratrice per la responsabilita' civile verso terzi.» -/
def insured (accidentsAtWork liabilityToThirdParties : Bool) : Bool := accidentsAtWork && liabilityToThirdParties

/-- Whether the host may take over the cost of the insurance against accidents. [DM:1998:142 art. 3] «Nel caso in cui i soggetti
    promotori delle iniziative di cui all'art. 1 siano le strutture pubbliche competenti in materia di collocamento» -/
def hostMayPayAccidentInsurance (promoterIsPublicPlacementOffice : Bool) : Bool := promoterIsPublicPlacementOffice

/-- An internship of the decree is for those who have left compulsory school. [DM:1998:142 art. 1] «soggetti che abbiano gia'
    assolto l'obbligo scolastico» -/
def regularStart (p : Promoter) (papers : Papers) (accidents liability compulsorySchoolDone : Bool) : Bool :=
  p.admitted && papers.complete && insured accidents liability && compulsorySchoolDone

/-! ## Length -/

/-- Kind of intern, by the letters of art. 7. -/
inductive Intern where
  /-- [DM:1998:142 art. 7] «studenti che frequentano la scuola secondaria» -/
  | secondaryStudent
  /-- [DM:1998:142 art. 7] «lavoratori inoccupati o disoccupati» -/
  | unemployed
  /-- [DM:1998:142 art. 7] «allievi degli istituti professionali di Stato, di corsi di formazione professionale, studenti
      frequentanti attivita' formative postdiploma o post laurea» -/
  | vocational
  /-- [DM:1998:142 art. 7] «studenti universitari, compresi coloro che frequentano corsi di diploma universitario, dottorati di
      ricerca e scuole o corsi di perfezionamento e specializzazione» -/
  | university
  /-- [DM:1998:142 art. 7] «persone svantaggiate ai sensi del comma 1 dell'articolo 4 della legge 8 novembre 1991, n. 381, con
      l'esclusione dei soggetti individuati al successivo punto f)» -/
  | disadvantaged
  /-- [DM:1998:142 art. 7] «soggetti portatori di handicap» -/
  | disabled
  deriving DecidableEq, Repr

/-- Longest time in months by the decree. [DM:1998:142 art. 7] «non superiore a quattro mesi», «non superiore a sei mesi», «non
    superiore a dodici mesi», «non superiore a ventiquattro mesi» -/
def Intern.monthsByDecree : Intern → Nat
  | .secondaryStudent => 4
  | .unemployed | .vocational => 6
  | .university | .disadvantaged => 12
  | .disabled => 24

/-- The decree stays within the act. [L:1997:196 art. 18] «in misura non superiore a dodici mesi, ovvero a ventiquattro mesi in
    caso di soggetti portatori di handicap» -/
theorem decree_within_act (i : Intern) : i.monthsByDecree ≤ if i = .disabled then 24 else 12 := by cases i <;> decide

/-- Whether an intern who has finished the course still belongs to letter c or d on `day`.
    [DM:1998:142 art. 7] «anche nei diciotto mesi successivi al completamento della formazione», «anche nei diciotto mesi
    successivi al termine degli studi» -/
def stillInLetter (i : Intern) (finished : Option Date) (day : Date) : Bool :=
  match finished with
  | none => true
  | some f => (i == .vocational || i == .university) && decide (day ≤ plainExpiry f (.months 18))

theorem eighteen_months :
    stillInLetter .university (some ⟨2026, 3, 20⟩) ⟨2027, 9, 20⟩ = true ∧
    stillInLetter .university (some ⟨2026, 3, 20⟩) ⟨2027, 9, 21⟩ = false := by decide

/-- Months that count, extensions included. [DM:1998:142 art. 7] «non si tiene conto degli eventuali periodi dedicati allo
    svolgimento del servizio militare o di quello civile, nonche' dei periodi di astensione obbligatoria per maternita'», «Le
    eventuali proroghe del tirocinio sono ammesse entro i limiti massimi di durata indicati nel presente articolo, ferme
    restando le procedure previste agli articoli 3, 4 e 5.» -/
def countedMonths (first extensions excluded : Nat) : Nat := first + extensions - excluded

/-- First day of the limit of twelve months for each group of firms. -/
def groupLimitFrom : Date := ⟨2026, 6, 28⟩

/-- Whether the length stands by these texts; the rules of the region may differ. `here`: counted months of this internship; `inGroup`: months of extracurricular internships of
    this person in the same group of firms, this one included. `none`: a disabled intern beyond twelve months in the group.
    The new limit has no exception for him, but leaves the other limits as they are, and the decree gives him twenty-four;
    the text does not say which of the two goes first. `none` too for an internship begun before the limit came into force.
    Reading adopted: the twelve months are counted for one intern, not for all interns of the group.
    [DL:2026:62 art. 4-bis] «La durata massima dei tirocini extracurriculari di cui ai commi da 720 a 726 non puo' eccedere il
    limite di dodici mesi complessivi per ciascun gruppo di imprese, fermi restando gli altri limiti previsti dalla
    legislazione vigente» -/
def lengthStands (k : Kind) (i : Intern) (here inGroup : Nat) (start : Date) : Option Bool :=
  if i.monthsByDecree < here then some false
  else if k = .extracurricular ∧ 12 < inGroup then
    if i = .disabled ∨ start < groupLimitFrom then none else some false
  else some true

/-- A second internship in another firm of the group does not start the count again. -/
theorem group_counts_together :
    lengthStands .extracurricular .unemployed 6 12 ⟨2026, 9, 1⟩ = some true ∧
    lengthStands .extracurricular .unemployed 6 13 ⟨2026, 9, 1⟩ = some false ∧
    lengthStands .curricular .university 6 13 ⟨2026, 9, 1⟩ = some true := by decide

theorem disabled_intern_open : lengthStands .extracurricular .disabled 18 18 ⟨2026, 9, 1⟩ = none := by decide

/-- What stands is always within the decree. -/
theorem stands_within_decree (k : Kind) (i : Intern) (h g : Nat) (s : Date) (ok : lengthStands k i h g s = some true) :
    h ≤ i.monthsByDecree := by
  unfold lengthStands at ok
  split at ok
  · cases ok
  · omega

/-! ## Numbers -/

/-- Most interns at one time by the decree, for a host with so many employees without a term; `none`: no letter speaks of the
    case. The tenth part is rounded down, since more interns would be above ten per cent.
    [DM:1998:142 art. 1] «a) aziende con non piu' di cinque dipendenti a tempo indeterminato, un tirocinante; b) con un numero di
    dipendenti a tempo indeterminato compreso tra sei e diciannove, non piu' di due tirocinanti contemporaneamente; c) con piu'
    di venti dipendenti a tempo indeterminato, tirocinanti in misura non superiore al dieci per cento dei suddetti dipendenti
    contemporaneamente» -/
def mostInterns (permanent : Nat) : Option Nat :=
  if permanent ≤ 5 then some 1
  else if permanent ≤ 19 then some 2
  else if permanent = 20 then none
  else some (permanent / 10)

/-- FINDING: a host with exactly twenty permanent employees is under no letter: b ends at nineteen, c begins above twenty. -/
theorem twenty_employees_forgotten (n : Nat) : mostInterns n = none ↔ n = 20 := by
  unfold mostInterns
  split
  · simp; omega
  · split
    · simp; omega
    · split <;> simp_all

/-- Outside that gap a larger host may never have fewer interns. -/
theorem numbers_grow (m n a b : Nat) (h : m ≤ n) (ha : mostInterns m = some a) (hb : mostInterns n = some b) : a ≤ b := by
  unfold mostInterns at ha hb
  split at ha <;> split at hb <;> (try split at ha) <;> (try split at hb) <;> (try split at ha) <;> (try split at hb) <;>
    simp_all <;> omega

/-! ## What it is not, and what follows from abuse -/

/-- Whether an internship is by itself an employment relation. [L:1997:196 art. 18] «dei rapporti, non costituenti rapporti di
    lavoro» [DM:1998:142 art. 1] «non costituiscono rapporti di lavoro». So also L. 234/2021, art. 1, para. 723, which adds that
    it may not be used to replace employees. -/
def isEmployment : Bool := false

/-- From when a court may recognize an employment relation if the internship was used fraudulently in place of employees, on the
    intern's request: from the ruling (L. 234/2021, art. 1, para. 723). `none`: fraud is not established or not asked for; for
    fraud not yet assessed too there is no day. -/
def employedFrom (fraud : Finding) (requested : Bool) (ruling : Date) : Option Date :=
  if fraud.isEstablished && requested then some ruling else none

/-- FINDING: by the words of para. 723 the months worked before the ruling are not turned into employment by it, however long
    they were. Whether general rules on subordinate work, such as art. 2094 of the Code, reach them, the paragraph does not
    say. -/
theorem past_months_not_converted (ruling day : Date) (h : day < ruling) (d : Date)
    (hd : employedFrom .established true ruling = some d) : day < d := by
  cases hd; exact h

/-- Criminal fine in cents for the host: 50 euros for each intern and each day (L. 234/2021, art. 1, para. 723). -/
def fraudFine (interns days : Nat) : Nat := euros 50 * interns * days

/-- Administrative fine for not paying the allowance: 1 000 to 6 000 euros by the gravity of the breach (L. 234/2021, art. 1,
    para. 722). The amount of the allowance is left to the guidelines of para. 721. -/
def allowanceFineInRange (fine : Nat) : Prop := euros 1000 ≤ fine ∧ fine ≤ euros 6000

instance (f : Nat) : Decidable (allowanceFineInRange f) := inferInstanceAs (Decidable (_ ∧ _))

/-- Last day on which the host may notify the internship to the employment office (L. 234/2021, art. 1, para. 724, refers to the
    rule for employment). [DL:1996:510 art. 9-bis] «entro il giorno antecedente a quello di instaurazione dei relativi
    rapporti», «La medesima procedura si applica ai tirocini di formazione e di orientamento» -/
def notifyBy (start : Date) : Date := start.addDays (-1)

theorem notify_the_day_before : notifyBy ⟨2027, 3, 1⟩ = ⟨2027, 2, 28⟩ := by decide

/-- Whether the act on safety at work treats the intern as a worker.
    [DLGS:2008:81 art. 2] «il soggetto beneficiario delle iniziative di tirocini formativi e di orientamento di cui all'articolo
    18 della legge 24 giugno 1997, n. 196». The duties are the host's, at his expense (L. 234/2021, art. 1, para. 725). -/
def safetyRulesApply : Bool := true

end ItalianLaw.Labour.Internships
