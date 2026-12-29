import ItalianLaw.Core.Terms
import ItalianLaw.Core.OpenTexture

/-!
# Cohabitation contracts

The *contratto di convivenza*, by which two persons who live together as a couple without marriage or civil union settle
the property side of their life: parties, form, contents, nullity, suspension, end and the law that applies. Text:
L. 76/2016, art. 1, paragraphs 36, 37 and 50 to 64.

    LEFT OUT L:2016:76 1: 1 to 35 on civil unions, 38 to 49 and 65 on rights without a contract, 55 on personal data, 66 to 69
    LEFT OUT L:1995:218 30-bis: the rules for a party with several nationalities, saved by its second paragraph
    LEFT OUT DPR:1989:223 7: how an entry in the population register is made
-/

namespace ItalianLaw.Family.CohabitationContracts

open ItalianLaw.Core

/-! ## Form -/

inductive Professional where
  | notary
  | lawyer
  deriving DecidableEq, Repr

inductive Form where
  | oral
  /-- Signed by the parties only. -/
  | plainWriting
  /-- Received by a notary. -/
  | publicDeed (conformityAttested : Bool)
  | authenticated (p : Professional) (conformityAttested : Bool)
  deriving DecidableEq, Repr

/-- Whether the form is kept, for the contract, a change of it and its end by agreement or withdrawal.
    [L:2016:76 art. 1] «Il contratto di cui al comma 50, le sue modifiche e la sua risoluzione sono redatti in forma
    scritta, a pena di nullita', con atto pubblico o scrittura privata con sottoscrizione autenticata da un notaio o da
    un avvocato che ne attestano la conformita' alle norme imperative e all'ordine pubblico.»
    Reading adopted: the nullity also strikes a writing without authentication, because the words after it say what the
    writing must be. `none`: the attestation is missing; whether the nullity extends to that is not said. -/
def formKept : Form → Option Bool
  | .oral | .plainWriting => some false
  | .publicDeed attested | .authenticated _ attested => if attested then some true else none

/-- Whether an act in this form can carry a transfer of rights in land that follows from the contract.
    [L:2016:76 art. 1] «Resta in ogni caso ferma la competenza del notaio per gli atti di trasferimento di diritti reali
    immobiliari comunque discendenti dal contratto di convivenza.» Necessary, not sufficient. -/
def notaryActed : Form → Bool
  | .publicDeed _ | .authenticated .notary _ => true
  | _ => false

/-- A lawyer can make the contract, and still not transfer the home under it. -/
theorem lawyer_makes_contract_not_transfer :
    formKept (.authenticated .lawyer true) = some true ∧ notaryActed (.authenticated .lawyer true) = false := ⟨rfl, rfl⟩

/-! ## Who can conclude it, and nullity -/

inductive Conviction where
  | none
  | notFinal
  | final
  deriving DecidableEq, Repr

/-- The two parties on the day of the contract; a field is true if it is so for either of them. -/
structure Parties where
  minor : Bool
  /-- Kinship, affinity or adoption between the two. -/
  related : Bool
  /-- Marriage or civil union, with each other or with another person. -/
  marriedOrInUnion : Bool
  otherContract : Bool
  interdicted : Bool
  /-- For the crime of art. 88 of the Civil Code. -/
  conviction : Conviction
  /-- Whether they are a couple in the sense of paragraph 36, joined stably by affection and mutual help. -/
  stableCouple : Finding
  deriving DecidableEq, Repr

/-- A ground of nullity that needs no assessment. -/
def Parties.barred (p : Parties) : Bool :=
  p.minor || p.related || p.marriedOrInUnion || p.otherContract || p.interdicted || p.conviction == .final

/-- Whether the contract is void for the persons who made it.
    [L:2016:76 art. 1] «due persone maggiorenni unite stabilmente da legami affettivi di coppia e di reciproca assistenza
    morale e materiale, non vincolate da rapporti di parentela, affinita' o adozione, da matrimonio o da un'unione
    civile.» «II contratto di convivenza e' affetto da nullita' insanabile che puo' essere fatta valere da chiunque vi
    abbia interesse se concluso: a) in presenza di un vincolo matrimoniale, di un'unione civile o di un altro contratto
    di convivenza; b) in violazione del comma 36; c) da persona minore di eta'; d) da persona interdetta giudizialmente;
    e) in caso di condanna per il delitto di cui all'articolo 88 del codice civile.»
    Whether they are a stable couple is for the court: «per l'accertamento della stabile convivenza si fa riferimento
    alla dichiarazione anagrafica». `none`: not assessed, or a conviction that is not yet final, of which letter e) does
    not say whether it is enough. -/
def Parties.void (p : Parties) : Option Bool :=
  if p.barred then some true
  else match p.stableCouple with
    | .denied => some true
    | .unassessed => none
    | .established => if p.conviction = .notFinal then none else some false

/-- Only a couple found to be one, with no bar of any kind, has a contract that surely stands. -/
theorem valid_iff (p : Parties) :
    p.void = some false ↔ p.barred = false ∧ p.stableCouple = .established ∧ p.conviction = .none := by
  obtain ⟨a, b, c, d, e, k, s⟩ := p
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases k <;> cases s <;> decide

/-- Who is still married, although separated, cannot conclude one: the bar is the marriage and ends only with it. -/
theorem married_never (p : Parties) (h : p.marriedOrInUnion = true) : p.void = some true := by
  simp [Parties.void, Parties.barred, h]

/-! ## Contents -/

inductive Clause where
  | residence
  /-- How each contributes to the needs of the life in common. -/
  | contributions
  | communityOfGoods
  /-- Another property matter of their life in common. -/
  | otherProperty
  /-- Anything that is not a property matter, such as fidelity. -/
  | personal
  /-- A term or a condition put on the contract. -/
  | termOrCondition
  deriving DecidableEq, Repr

inductive Standing where
  | stands
  /-- Taken as not written; the contract remains. -/
  | notWritten
  deriving DecidableEq, Repr

/-- What becomes of a clause.
    [L:2016:76 art. 1] «I conviventi di fatto possono disciplinare i rapporti patrimoniali relativi alla loro vita in
    comune con la sottoscrizione di un contratto di convivenza.» «Il contratto puo' contenere: a) l'indicazione della
    residenza; b) le modalita' di contribuzione alle necessita' della vita in comune, in relazione alle sostanze di
    ciascuno e alla capacita' di lavoro professionale o casalingo; c) il regime patrimoniale della comunione dei beni, di
    cui alla sezione III del capo VI del titolo VI del libro primo del codice civile.»
    [L:2016:76 art. 1] «Il contratto di convivenza non puo' essere sottoposto a termine o condizione. Nel caso in cui le
    parti inseriscano termini o condizioni, questi si hanno per non apposti.»
    `none`: the law does not say whether the list a) to c) is closed, nor what follows from a clause on
    personal matters. -/
def Clause.standing : Clause → Option Standing
  | .residence | .contributions | .communityOfGoods => some .stands
  | .termOrCondition => some .notWritten
  | .otherProperty | .personal => none

/-- Whether the regime of property can be changed.
    [L:2016:76 art. 1] «Il regime patrimoniale scelto nel contratto di convivenza puo' essere modificato in qualunque
    momento nel corso della convivenza con le modalita' di cui al comma 51.» `none`: also after the cohabitation, of
    which the paragraph does not speak. -/
def regimeChangeable (stillCohabiting : Bool) (f : Form) : Option Bool :=
  if stillCohabiting then formKept f else if formKept f = some false then some false else none

/-! ## Third persons and the population register -/

/-- Last day for the professional to send a copy to the municipality, from the day on which he received the deed or
    authenticated the signatures. [L:2016:76 art. 1] «Ai fini dell'opponibilita' ai terzi, il professionista che ha
    ricevuto l'atto in forma pubblica o che ne ha autenticato la sottoscrizione ai sensi del comma 51 deve provvedere
    entro i successivi dieci giorni a trasmetterne copia al comune di residenza dei conviventi per l'iscrizione
    all'anagrafe». What follows from a delay is not said. -/
def sendCopyBy (received : Date) : Date := plainExpiry received (.days 10)

/-- Whether the contract works against third persons. `none`: sent and not yet entered; the paragraph does not say
    which of the two steps counts. -/
def worksAgainstThirdPersons (sent entered : Bool) : Option Bool :=
  if entered then some true else if sent then none else some false

/-- What holds together persons who live in the same place, as the population register sees them. -/
inductive Tie where
  | affection
  /-- Religion, care, assistance, military service, punishment and the like. -/
  | institution
  deriving DecidableEq, Repr

inductive RegisterUnit where
  /-- *Famiglia anagrafica*, art. 4 of the regulation. -/
  | family
  /-- *Convivenza anagrafica*, art. 5. -/
  | communalLiving
  deriving DecidableEq, Repr

/-- [DPR:1989:223 art. 4] «un insieme di persone legate da vincoli di matrimonio, unione civile, parentela, affinita',
    adozione, tutela o da vincoli affettivi, coabitanti ed aventi dimora abituale nello stesso comune.»
    [DPR:1989:223 art. 5] «un insieme di persone normalmente coabitanti per motivi religiosi, di cura, di assistenza,
    militari, di pena e simili, aventi dimora abituale nello stesso comune.» -/
def Tie.unit : Tie → RegisterUnit
  | .affection => .family
  | .institution => .communalLiving

/-- FINDING: the reference to the population register is to the wrong article. The contract is to be entered
    [L:2016:76 art. 1] «ai sensi degli articoli 5 e 7 del regolamento», but art. 5 is about people who live
    together for religion, care, military service or punishment. A couple is a family under art. 4, to which
    paragraph 37 of the same law refers correctly. -/
theorem register_reference_misses_couples (t : Tie) : t.unit = .communalLiving ↔ t ≠ .affection := by
  cases t <;> decide

/-! ## Suspension -/

inductive Proceedings where
  /-- For judicial interdiction. `over`: no longer pending, without an interdiction. -/
  | interdiction (over : Bool)
  /-- Committal for trial or a precautionary measure for the crime of art. 88. -/
  | charge (acquitted : Bool)
  deriving DecidableEq, Repr

/-- Whether the effects of the contract are suspended.
    [L:2016:76 art. 1] «Gli effetti del contratto di convivenza restano sospesi in pendenza del procedimento di
    interdizione giudiziale o nel caso di rinvio a giudizio o di misura cautelare disposti per il delitto di cui
    all'articolo 88 del codice civile, fino a quando non sia pronunciata sentenza di proscioglimento.» -/
def suspended : Proceedings → Option Bool
  | .interdiction false => some true
  | .interdiction true => none
  | .charge acquitted => some !acquitted

/-- FINDING: the end of the suspension is written for criminal proceedings only. Those for interdiction do not end with a
    *sentenza di proscioglimento*; when they are over, the first words of paragraph 58 say that the effects
    return and the last that they wait for a judgment which cannot come. -/
theorem suspension_end_undecided (p : Proceedings) : suspended p = none ↔ p = .interdiction true := by
  rcases p with (_ | _) | (_ | _) <;> decide

/-! ## The end of the contract -/

inductive Event where
  | agreement (f : Form)
  /-- `homeIsWithdrawers`: the family home is at the exclusive disposal of the one who withdraws. `daysToLeave`: the
      time that the declaration gives the other to leave it. -/
  | withdrawal (f : Form) (homeIsWithdrawers : Bool) (daysToLeave : Option Nat)
  /-- Of the two with each other, or of one with another person. -/
  | marriageOrUnion
  | death
  /-- They no longer live together, and nothing else has happened. -/
  | cohabitationEnds
  deriving DecidableEq, Repr

/-- Whether the declaration of withdrawal gives enough time to leave the home.
    [L:2016:76 art. 1] «Nel caso in cui la casa familiare sia nella disponibilita' esclusiva del recedente, la
    dichiarazione di recesso, a pena di nullita', deve contenere il termine, non inferiore a novanta giorni, concesso al
    convivente per lasciare l'abitazione.» -/
def timeToLeaveGiven (homeIsWithdrawers : Bool) (daysToLeave : Option Nat) : Bool :=
  !homeIsWithdrawers || match daysToLeave with
    | some n => decide (90 ≤ n)
    | none => false

/-- Whether the event ends the contract.
    [L:2016:76 art. 1] «Il contratto di convivenza si risolve per: a) accordo delle parti; b) recesso unilaterale; c)
    matrimonio o unione civile tra i conviventi o tra un convivente ed altra persona; d) morte di uno dei contraenti.»
    «La risoluzione del contratto di convivenza per accordo delle parti o per recesso unilaterale deve essere redatta
    nelle forme di cui al comma 51.» `none`: the form is in doubt, see `formKept`. -/
def Event.endsContract : Event → Option Bool
  | .agreement f => formKept f
  | .withdrawal f home days => if timeToLeaveGiven home days then formKept f else some false
  | .marriageOrUnion | .death => some true
  | .cohabitationEnds => some false

/-- FINDING: by the letter the contract does not end with the cohabitation. Paragraph 59 does not name that
    case, so that a couple who part stay bound, community of goods included, until one of them withdraws in due form, marries or dies. -/
theorem separation_leaves_contract : Event.cohabitationEnds.endsContract = some false := rfl

/-- Withdrawing from the contract and turning the other out within 89 days is not possible, in whatever form. -/
theorem short_notice_voids_withdrawal (f : Form) (n : Nat) (h : n < 90) :
    (Event.withdrawal f true (some n)).endsContract = some false := by
  have : ¬ 90 ≤ n := by omega
  simp [Event.endsContract, timeToLeaveGiven, this]

/-- Whether a chosen community of goods is dissolved by the event.
    [L:2016:76 art. 1] «Qualora il contratto di convivenza preveda, a norma del comma 53, lettera c), il regime
    patrimoniale della comunione dei beni, la sua risoluzione determina lo scioglimento della comunione medesima e si
    applicano, in quanto compatibili, le disposizioni di cui alla sezione III del capo VI del titolo VI del libro primo
    del codice civile.» For the division see `PropertyRegime`; which provisions are compatible is not said. -/
def Event.dissolvesCommunity (e : Event) (chosen : Bool) : Option Bool :=
  if chosen then e.endsContract else some false

/-! ## Notices -/

inductive Person where
  /-- The professional who received or authenticated the agreement or withdrawal that ends the contract. -/
  | professionalOfEnding
  /-- The one who received or authenticated the contract. -/
  | professionalOfContract
  | otherParty
  | partyWhoMarried
  | survivorOrHeirs
  | populationRegister
  deriving DecidableEq, Repr

/-- Who must give notice, and to whom. No time limit and no effect of an omission is stated.
    [L:2016:76 art. 1] «Nel caso di recesso unilaterale da un contratto di convivenza il professionista che riceve o che
    autentica l'atto e' tenuto, oltre che agli adempimenti di cui al comma 52, a notificarne copia all'altro contraente
    all'indirizzo risultante dal contratto.» «il contraente che ha contratto matrimonio o unione civile deve notificare
    all'altro contraente, nonche' al professionista che ha ricevuto o autenticato il contratto di convivenza,
    l'estratto di matrimonio o di unione civile.» «il contraente superstite o gli eredi del contraente deceduto devono
    notificare al professionista che ha ricevuto o autenticato il contratto di convivenza l'estratto dell'atto di morte
    affinche' provveda ad annotare a margine del contratto di convivenza l'avvenuta risoluzione del contratto e a
    notificarlo all'anagrafe del comune di residenza.»
    The copy of paragraph 52 to the municipality is due for the end as for the contract, within `sendCopyBy`. -/
def Event.notices : Event → List (Person × Person)
  | .withdrawal .. => [(.professionalOfEnding, .otherParty), (.professionalOfEnding, .populationRegister)]
  | .marriageOrUnion => [(.partyWhoMarried, .otherParty), (.partyWhoMarried, .professionalOfContract)]
  | .death => [(.survivorOrHeirs, .professionalOfContract), (.professionalOfContract, .populationRegister)]
  | .agreement _ => [(.professionalOfEnding, .populationRegister)]
  | .cohabitationEnds => []

/-! ## Which law applies -/

inductive Law where
  | national (country : String)
  /-- Of the place where the cohabitation is mainly located. -/
  | place (country : String)
  deriving DecidableEq, Repr

/-- The law that applies to the contract; each party has one nationality.
    [L:1995:218 art. 30-bis] «Ai contratti di convivenza si applica la legge nazionale comune dei contraenti. Ai
    contraenti di diversa cittadinanza si applica la legge del luogo in cui la convivenza e' prevalentemente localizzata.» -/
def applicableLaw (first second mainPlace : String) : Law :=
  if first = second then .national first else .place mainPlace

/-- Two foreigners of one nationality who live in Italy are not under Italian law by this rule. -/
theorem residence_does_not_displace_nationality (c p : String) : applicableLaw c c p = .national c := by
  simp [applicableLaw]

/-! ## An example -/

/-- A contract authenticated by a lawyer on 1 June 2026 is to be sent by 11 June. The owner of the home who withdraws and
    gives 60 days achieves nothing, and with 90 days ends the contract. -/
theorem contract_example :
    sendCopyBy ⟨2026, 6, 1⟩ = ⟨2026, 6, 11⟩ ∧
    (Event.withdrawal (.authenticated .lawyer true) true (some 60)).endsContract = some false ∧
    (Event.withdrawal (.authenticated .lawyer true) true (some 90)).endsContract = some true := by decide +kernel

end ItalianLaw.Family.CohabitationContracts
