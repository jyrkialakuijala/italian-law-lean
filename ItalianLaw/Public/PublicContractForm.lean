import ItalianLaw.Public.Procurement
import ItalianLaw.Core.OpenTexture

/-!
# Form, award, guarantees and changes of public contracts

What an agreement with a public administration needs to stand: written electronic form, time of signing, choice of the
contractor below the European thresholds and rotation, final guarantee, clause on the revision of prices, changes without a new
tender. *Codice dei contratti pubblici* (D.Lgs. 36/2023), artt. 18, 48–50, 53, 55, 60, 117, 120. Thresholds, standstill, the
rates of the guarantees, the amount of the revision and the ceilings of the changes are in `Public/Procurement.lean` and are
used from there. Amounts are in cents, without VAT.

    COVERS DLGS:2023:36 18, 48-50, 53, 55, 60, 117, 120
    LEFT OUT DLGS:2023:36 18: the paragraphs on insurance and stamp duty (9, 10), and artt. 18 of the annexes
    LEFT OUT DLGS:2023:36 50: publicity, criteria of award, lists of operators, rules of public undertakings
    LEFT OUT DLGS:2023:36 60: how indices are formed and from which funds the revision is paid
    LEFT OUT DLGS:2023:36 117: use of the guarantee by the administration, insurance policies, model texts, groups of bidders
    LEFT OUT DLGS:2023:36 120: assignment of credits, publicity, reports to the anti-corruption authority, errors of design
-/

namespace ItalianLaw.Public.PublicContractForm

open ItalianLaw.Core ItalianLaw.Public ItalianLaw.Public.Procurement

/-! ## Form -/

inductive Form where
  | oral
  | paperOnly
  /-- Public administrative form, before the official of the administration, electronic. -/
  | administrative
  /-- Electronic deed of a notary. -/
  | notarial
  /-- Private writing in electronic form. -/
  | privateWriting
  /-- Exchange of letters according to commercial usage, also by certified mail. -/
  | exchangeOfLetters
  deriving DecidableEq, Repr

/-- Whether the form is one that the law allows.
    [DLGS:2023:36 art. 18] «Il contratto e' stipulato, a pena di nullita', in forma scritta», «in modalita' elettronica nel rispetto delle
    pertinenti disposizioni del codice dell'amministrazione digitale», «in forma pubblica amministrativa a cura dell'ufficiale
    rogante della stazione appaltante, con atto pubblico notarile informatico oppure mediante scrittura privata. In caso di
    procedura negoziata oppure per gli affidamenti diretti, il contratto puo' essere stipulato anche mediante corrispondenza secondo
    l'uso commerciale, consistente in un apposito scambio di lettere». A negotiated procedure without a call above the
    threshold (art. 76), or one for social services, is not represented in `Award`; there the letters would be enough too. -/
def Form.allowed (f : Form) (a : Award) : Bool :=
  match f with
  | .oral | .paperOnly => false
  | .administrative | .notarial | .privateWriting => true
  | .exchangeOfLetters => match a with
      | .direct | .negotiated _ => true
      | .european | .ownRules => false

/-- Whether the contract is void for its form; `none` if the text does not decide. Certain is the nullity of an oral contract. The
    threat of nullity stands right before the written form; whether it also covers the electronic mode and the kind of deed, named
    after it, is left open by the order of the words. [DLGS:2023:36 art. 18] «a pena di nullita', in forma scritta» -/
def Form.void (f : Form) (a : Award) : Option Bool :=
  if f = .oral then some true else if f.allowed a then some false else none

/-- No amount is so small, and no award so simple, that an oral contract would do. -/
theorem oral_always_void (a : Award) : Form.void .oral a = some true := rfl

/-- An exchange of letters is enough for every contract of a sub-central authority for services below the threshold, and not from the
    threshold on. -/
theorem letters_below_threshold (t amount : Nat) :
    Form.allowed .exchangeOfLetters (award t .suppliesServices amount) = true ↔ amount < t := by
  unfold award
  by_cases h : t ≤ amount
  · simp [h, Form.allowed]
  · simp only [h, ite_false]
    split <;> simp [Form.allowed] <;> omega

/-- The specifications and the bill of quantities named in the call are part of the contract even if it does not repeat them.
    [DLGS:2023:36 art. 18] «I capitolati e il computo metrico estimativo, richiamati nel bando o nell'invito, fanno parte integrante del
    contratto.» -/
def partOfContract (writtenInIt specificationNamedInCall : Bool) : Bool := writtenInIt || specificationNamedInCall

/-! ## Time of signing -/

/-- Last day of signing, from the day on which the award became effective.
    [DLGS:2023:36 art. 18] «fatto salvo l'esercizio dei poteri di autotutela, la stipula del contratto ha luogo entro i successivi sessanta
    giorni anche in pendenza di contenzioso», except «nel caso di un diverso termine previsto nel bando o nell'invito a offrire» or
    «nell'ipotesi di differimento concordato con l'aggiudicatario e motivato in base all'interesse della stazione appaltante o
    dell'ente concedente»
    [DLGS:2023:36 art. 55] «La stipulazione del contratto avviene entro trenta giorni dall'aggiudicazione.» For this one no other term is
    provided for; whether the exceptions of art. 18 hold for it too is not said, and `other` is not applied. -/
def signBy (belowThreshold : Bool) (awarded : Date) (other : Option Date) : Date :=
  if belowThreshold then signingDue true awarded else other.getD (signingDue false awarded)

/-- Whether the contract may be signed on `day`. `interimClaimPending`: a claim against the award with a request for interim measures
    was served, and the court has not yet decided on it.
    [DLGS:2023:36 art. 18] «Tale termine dilatorio non si applica nei casi»
    [DLGS:2023:36 art. 18] «Se e' proposto ricorso avverso l'aggiudicazione con contestuale domanda cautelare, il contratto non puo' essere
    stipulato dal momento della notificazione dell'istanza cautelare alla stazione appaltante o all'ente concedente fino alla
    pubblicazione del provvedimento cautelare di primo grado»
    [DLGS:2023:36 art. 55] «I termini dilatori previsti dall'articolo 18, commi 3 e 4, non si applicano agli affidamenti dei contratti di
    importo inferiore alle soglie di rilevanza europea» -/
def maySign (belowThreshold standstill : Bool) (lastNotice day : Date) (interimClaimPending : Bool) : Bool :=
  belowThreshold || (!interimClaimPending && (!standstill || decide (signingFrom lastNotice ≤ day)))

/-- FINDING: a pending request for interim measures stops the signing above the thresholds and never below them. -/
theorem interim_claim_stops_only_above (s : Bool) (n d : Date) :
    maySign false s n d true = false ∧ maySign true s n d true = true := by simp [maySign]

/-- Who may draw a consequence from a contract not signed in time, and which.
    [DLGS:2023:36 art. 18] «puo' farne constatare il silenzio inadempimento o, in alternativa, puo' sciogliersi da ogni vincolo mediante atto
    notificato. All'aggiudicatario non spetta alcun indennizzo, salvo il rimborso delle spese contrattuali.»
    [DLGS:2023:36 art. 18] «puo' costituire motivo di revoca dell'aggiudicazione», «costituisce violazione del dovere di buona fede» -/
inductive LateSigning where
  /-- Fault of the administration: the winner may leave, and gets only the costs of the contract. -/
  | winnerMayLeave
  /-- Fault of the winner: the award may be revoked. -/
  | awardMayBeRevoked
  | breachOfGoodFaith
  deriving DecidableEq, Repr

def lateSigning (byAdministration byWinner : Bool) : LateSigning :=
  if byAdministration then .winnerMayLeave else if byWinner then .awardMayBeRevoked else .breachOfGoodFaith

/-- Whether a contract that needs approval stands on `day`: a refusal in time undoes it, silence approves it.
    [DLGS:2023:36 art. 18] «Il contratto e' sottoposto alla condizione risolutiva dell'esito negativo della sua approvazione, laddove
    prevista, da effettuarsi entro trenta giorni dalla stipula. Decorso tale termine, il contratto si intende approvato.» -/
def undoneByRefusal (approvalRequired : Bool) (signed : Date) (refused : Option Date) : Bool :=
  approvalRequired && refused.any fun r => decide (r ≤ signed.addDays 30)

theorem silence_approves (a : Bool) (s : Date) : undoneByRefusal a s none = false := by simp [undoneByRefusal]

/-! ## Award below the thresholds -/

/-- Whether the simplified procedures may be used at all.
    [DLGS:2023:36 art. 48] «Quando per uno dei contratti di cui al comma 1 la stazione appaltante accerta l'esistenza di un interesse
    transfrontaliero certo, segue le procedure ordinarie»
    [DLGS:2023:36 art. 48] «si applicano, se non derogate dalla presente Parte, le disposizioni del codice» -/
def awardBelow (threshold : Nat) (o : Object) (amount : Nat) (crossBorderInterest : Bool) : Award :=
  if crossBorderInterest then .european else award threshold o amount

/-- Whether a contract may be given directly to a contractor of the administration's choice, without other offers.
    [DLGS:2023:36 art. 50] «anche senza consultazione di piu' operatori economici, assicurando che siano scelti soggetti in possesso di
    documentate esperienze pregresse idonee all'esecuzione delle prestazioni contrattuali» -/
def directAwardAllowed (threshold : Nat) (o : Object) (amount : Nat) (crossBorderInterest documentedExperience : Bool) : Bool :=
  documentedExperience && decide (awardBelow threshold o amount crossBorderInterest = .direct)

/-- For services the limit is 140,000 euros, one cent below included; for works 150,000. -/
theorem direct_award_limits :
    directAwardAllowed (euros 215000) .suppliesServices (euros 140000 - 1) false true = true ∧
    directAwardAllowed (euros 215000) .suppliesServices (euros 140000) false true = false ∧
    directAwardAllowed (euros 5382000) .works (euros 150000 - 1) false true = true ∧
    directAwardAllowed (euros 5382000) .works (euros 150000) false true = false := by decide

/-- Facts for the rule of rotation. -/
structure Rotation where
  /-- The contractor also holds the contract that is ending. -/
  outgoing : Bool
  /-- The two consecutive awards are for the same sector of goods, category of works or sector of services (and, if the administration
      divides awards into bands of value, in the same band). -/
  sameSector : Bool
  amount : NatCents
  award : Award
  /-- Market survey without a limit to the number of operators to be invited. -/
  openSurvey : Bool
  /-- Reasons stated: structure of the market, real lack of alternatives, good performance of the contract that ends. -/
  statedReasons : Bool

/-- Whether the award to this contractor is forbidden.
    [DLGS:2023:36 art. 49] «e' vietato l'affidamento o l'aggiudicazione di un appalto al contraente uscente nei casi in cui due consecutivi
    affidamenti abbiano a oggetto una commessa rientrante nello stesso settore merceologico, oppure nella stessa categoria di opere,
    oppure nello stesso settore di servizi»
    [DLGS:2023:36 art. 49] «il divieto di affidamento o di aggiudicazione si applica con riferimento a ciascuna fascia, fatto salvo quanto
    previsto dai commi 4, 5 e 6»
    [DLGS:2023:36 art. 49] «In casi motivati, con riferimento alla struttura del mercato e alla effettiva assenza di alternative, previa
    verifica dell'accurata esecuzione del precedente contratto nonche' della qualita' della prestazione resa»
    [DLGS:2023:36 art. 49] «non applicano il principio di rotazione quando l'indagine di mercato sia stata effettuata senza porre limiti al
    numero di operatori economici in possesso dei requisiti richiesti da invitare alla successiva procedura negoziata»
    [DLGS:2023:36 art. 49] «E' comunque consentito derogare all'applicazione del principio di rotazione per gli affidamenti diretti di
    importo inferiore a 5.000 euro.» What becomes of a contract made against the ban, the article does not say. -/
def Rotation.forbidden (r : Rotation) : Bool :=
  r.outgoing && r.sameSector && !r.statedReasons &&
    match r.award with
    | .direct => decide (euros 5000 ≤ r.amount)
    | .negotiated _ => !r.openSurvey
    | .european | .ownRules => false

/-- Changing the sector or the contractor ends the ban; a direct award of 5,000 euros is already under it. -/
theorem rotation_starts_at_five_thousand (n : NatCents) :
    Rotation.forbidden ⟨true, true, n, .direct, false, false⟩ = true ↔ euros 5000 ≤ n := by
  simp [Rotation.forbidden]

/-- What is due to a winner who began before signing and then got no contract.
    [DLGS:2023:36 art. 50] «nel caso di mancata stipulazione l'aggiudicatario ha diritto al rimborso delle spese sostenute per l'esecuzione dei
    lavori ordinati dal direttore dei lavori e, nel caso di servizi e forniture, per le prestazioni eseguite su ordine del direttore
    dell'esecuzione» -/
def dueWithoutContract (spentOnOrders _spentWithoutOrder : NatCents) : NatCents := spentOnOrders

/-! ## Guarantees -/

/-- Whether a provisional guarantee of `rate` may be asked for below the thresholds.
    [DLGS:2023:36 art. 53] «la stazione appaltante non richiede le garanzie provvisorie di cui all'articolo 106 salvo che, nelle procedure di
    cui alle lettere c), d) ed e) dello stesso comma 1 dell'articolo 50, in considerazione della tipologia e specificita' della
    singola procedura, ricorrano particolari esigenze che ne giustifichino la richiesta»
    [DLGS:2023:36 art. 53] «non puo' superare l'uno per cento dell'importo previsto nell'avviso o nell'invito» -/
def provisionalMayBeAsked (a : Award) (particularNeedsStated : Bool) (rate : BasisPoints) : Bool :=
  match a with
  | .negotiated _ => particularNeedsStated && decide (rate ≤ 100)
  | _ => false

inductive Setting where
  | belowThreshold
  | ordinary
  /-- The guarantee of an operator for the framework agreement itself. -/
  | framework
  deriving DecidableEq, Repr

/-- Final guarantee in per cent of the contract price (of the framework agreement for `framework`), before the reductions of art. 106(8). For
    `framework` it is the greatest one. `d`: discount in whole points.
    [DLGS:2023:36 art. 53] «Quando richiesta, la garanzia definitiva e' pari al 5 per cento dell'importo contrattuale.»
    [DLGS:2023:36 art. 53] «Alla garanzia provvisoria e definitiva non si applicano le riduzioni previste dall'articolo 106, comma 8, e gli
    aumenti previsti dall'articolo 117, comma 2.»
    [DLGS:2023:36 art. 117] «pari al 10 per cento dell'importo contrattuale», «nella misura massima del 2 per cento dell'importo dell'accordo
    quadro». Above the thresholds the reading of `finalGuarantee` is used. -/
def finalRate (s : Setting) (d : Nat) : Nat :=
  match s with
  | .belowThreshold => 5
  | .ordinary => finalGuarantee d
  | .framework => 2

/-- Below the thresholds the rate is half the lowest ordinary one, whatever the discount. -/
theorem below_is_at_most_half (d : Nat) : 2 * finalRate .belowThreshold d ≤ finalRate .ordinary d := by
  simp only [finalRate, finalGuarantee]; omega

/-- Whether the contract may be signed without a final guarantee.
    [DLGS:2023:36 art. 53] «In casi debitamente motivati e' facolta' della stazione appaltante non richiedere la garanzia definitiva»
    [DLGS:2023:36 art. 117] «ed e' subordinato ad un miglioramento del prezzo di aggiudicazione ovvero delle condizioni di esecuzione»
    [DLGS:2023:36 art. 117] «Per gli appalti da eseguirsi da operatori economici di comprovata solidita'», and some supplies: `solidOrSpecial`.
    [DLGS:2023:36 art. 117] «Negli appalti di lavori l'appaltatore puo' richiedere prima della stipulazione del contratto di sostituire la garanzia
    definitiva con l'applicazione di una ritenuta a valere sugli stati di avanzamento pari al 10 per cento degli stessi, ferme restando
    la garanzia fideiussoria costituita per l'erogazione dell'anticipazione e la garanzia da costituire per il pagamento della rata di
    saldo»: `worksRetention`, if the administration did not oppose it for stated reasons of risk. -/
def exemptFromFinal (belowThreshold reasonsStated solidOrSpecial betterTerms worksRetention : Bool) : Bool :=
  (belowThreshold && reasonsStated) || (reasonsStated && solidOrSpecial && betterTerms) || worksRetention

/-- A winner who gives no guarantee and is not exempt loses the award.
    [DLGS:2023:36 art. 117] «Fatto salvo quanto previsto dal comma 4, la mancata costituzione della garanzia di cui al comma 1 determina la
    decadenza dell'affidamento e l'acquisizione della garanzia provvisoria presentata in sede di offerta» -/
def awardLost (guaranteeGiven exempt : Bool) : Bool := !guaranteeGiven && !exempt

/-- What a surety must promise to be a final guarantee.
    [DLGS:2023:36 art. 117] «La garanzia prevede espressamente la rinuncia al beneficio della preventiva escussione del debitore principale, la
    rinuncia all'eccezione di cui all'articolo 1957, secondo comma, del codice civile, nonche' l'operativita' della garanzia medesima
    entro quindici giorni, a semplice richiesta scritta della stazione appaltante.» -/
structure Surety where
  waivesPriorEnforcement : Bool
  waivesArticle1957 : Bool
  /-- Days from the written request to payment. -/
  payableWithin : Nat
  onSimpleRequest : Bool
  deriving DecidableEq, Repr

def Surety.complete (s : Surety) : Bool :=
  s.waivesPriorEnforcement && s.waivesArticle1957 && decide (s.payableWithin ≤ 15) && s.onSimpleRequest

/-- A clause that changes the progressive release of the guarantee is void.
    [DLGS:2023:36 art. 117] «Lo svincolo e' automatico, senza necessita' di nulla osta del committente», «Tale automatismo si applica anche agli
    appalti di forniture e servizi. Sono nulle le pattuizioni contrarie o in deroga.» -/
def releaseClauseVoid (departsFromLaw : Bool) : Bool := departsFromLaw

/-- Part of the guarantee still held at `progress` per cent, whatever the contract says (`_agreed`). -/
def heldDespiteClause (initial progress : Nat) (_agreed : Option Nat) : Nat := guaranteeHeld initial progress

/-- Until when the rest of the guarantee lasts.
    [DLGS:2023:36 art. 117] «permane fino alla data di emissione del certificato di collaudo provvisorio o del certificato di regolare esecuzione,
    o comunque fino a dodici mesi dalla data di ultimazione dei lavori risultante dal relativo certificato».
    Reading adopted: the earlier of the two days; the other reading is that the guarantee lasts twelve months in any case.
    The damage beyond the guarantee stays owed: «salva comunque la risarcibilita' del maggior danno verso l'appaltatore». -/
def guaranteeEnds (completed : Date) (certificate : Option Date) : Date :=
  match certificate with
  | some c => Date.min c (completed.addMonths 12)
  | none => completed.addMonths 12

/-- Payment of the last instalment waits for a guarantee of the same amount and the legal interest on it.
    [DLGS:2023:36 art. 117] «Il pagamento della rata di saldo e' subordinato alla costituzione di una cauzione o di una garanzia fideiussoria
    bancaria o assicurativa pari all'importo della medesima rata di saldo maggiorato del tasso di interesse legale» -/
def lastInstalmentDue (instalment legalInterest guarantee : NatCents) : Bool := decide (instalment + legalInterest ≤ guarantee)

/-! ## The clause on the revision of prices -/

/-- Whether the tender documents must contain the clause.
    [DLGS:2023:36 art. 60] «e' obbligatorio l'inserimento delle clausole di revisione prezzi riferite alle prestazioni oggetto del contratto»
    [DLGS:2023:36 art. 60] «Le disposizioni di cui al comma 1 non si applicano agli appalti di servizi e forniture il cui prezzo e' determinato
    sulla base di una indicizzazione.» What holds if the clause is missing, the article does not say. -/
def revisionClauseRequired (o : Object) (priceIndexed : Bool) : Bool := decide (o = .works) || !priceIndexed

/-- Change of price under the clause, up or down, on what is still to be done, in millionths of `remaining`.
    [DLGS:2023:36 art. 60] «una variazione del costo dell'opera, in aumento o in diminuzione», «applicata alle prestazioni da eseguire»
    [DLGS:2023:36 art. 60] «resta ferma la facolta' di inserire nel contratto, oltre alle clausole di cui al comma 1, meccanismi ordinari di
    adeguamento del prezzo del contratto all'indice inflattivo convenzionalmente individuato tra le parti», and what they give «non e'
    considerato nel calcolo della variazione»: `ordinary`, hundredths of a per cent already granted that way, only for services and
    supplies. Reading adopted: that part is subtracted from the variation; the other reading is that the variation is measured as
    if it had not been granted, thus without subtraction (`ordinary := 0`). The text does not decide between them. -/
def revisedBy (o : Object) (variation : Int) (ordinary : Nat) : Int :=
  let v := if o = .works then variation.natAbs else variation.natAbs - (if 0 ≤ variation then ordinary else 0)
  if 0 ≤ variation then revision o v else -(revision o v : Int)

/-- Falling costs lower the price as much as rising ones raise it. -/
theorem revision_symmetric (o : Object) (n : Nat) (h : 0 < n) : revisedBy o (-(n : Int)) 0 = -revisedBy o n 0 := by
  have h1 : ¬ (0 : Int) ≤ -(n : Int) := by omega
  have h2 : (0 : Int) ≤ (n : Int) := by omega
  simp only [revisedBy, ite_eq_right h1, ite_eq_left h2, Int.natAbs_neg, Nat.sub_zero]

/-! ## Changes without a new tender -/

/-- Ground on which a running contract is changed. -/
inductive Change where
  /-- Foreseen in clear, precise and unequivocal clauses of the tender documents, options included. -/
  | foreseen
  /-- Supplementary works, services or supplies that a change of contractor makes impracticable, and very costly or troublesome. -/
  | supplementary (otherContractorImpracticable seriousTrouble : Bool)
  /-- Variation for circumstances that the administration could not foresee. -/
  | unforeseen
  /-- Another contractor in place of the first, in one of the cases of art. 120(1)(d). -/
  | newContractor (listedCase : Bool)
  /-- No reason stated; small in value. -/
  | small
  /-- One that is not substantial. -/
  | notSubstantial
  /-- Renegotiation, to restore the original balance (art. 9) or under a clause of the contract. -/
  | renegotiation
  deriving DecidableEq, Repr

/-- Money of the change. -/
structure Values where
  initial : NatCents
  increase : NatCents
  /-- Earlier changes and this one, for the test of the small change. -/
  allChanges : List NatCents
  threshold : NatCents
  object : Object

/-- Whether the change may be made without a new tender; `none` while the assessment that it rests on is missing.
    `structureUnchanged`: the structure of the contract and the economic operation behind it are unaltered. `substantial`: assessment under
    paragraph 6. The price of reference is the updated one if the contract has a clause on indices (paragraph 4).
    [DLGS:2023:36 art. 120] «Fermo quanto previsto dall'articolo 60 per le clausole di revisione dei prezzi, i contratti di appalto possono essere
    modificati senza una nuova procedura di affidamento nei casi seguenti, sempre che, nelle ipotesi previste dalle lettere a) e c),
    nonostante le modifiche, la struttura del contratto o dell'accordo quadro e l'operazione economica sottesa possano ritenersi
    inalterate»
    [DLGS:2023:36 art. 120] «a prescindere dal loro valore monetario, sono state previste in clausole chiare, precise e inequivocabili dei
    documenti di gara iniziali», «ove un cambiamento del contraente nel contempo: 1) risulti impraticabile per motivi economici o
    tecnici; 2) comporti per la stazione appaltante notevoli disagi o un sostanziale incremento dei costi», «circostanze imprevedibili da
    parte della stazione appaltante, fatti salvi gli ulteriori casi previsti nella legislazione di settore»
    [DLGS:2023:36 art. 120] «Nei casi di cui al comma 1, lettere b) e c), il contratto puo' essere modificato solo se l'eventuale aumento di
    prezzo non ecceda il 50 per cento del valore del contratto iniziale.»
    [DLGS:2023:36 art. 120] «se il valore della modifica e' al di sotto di entrambi i seguenti valori»
    [DLGS:2023:36 art. 120] «Sono sempre consentite, a prescindere dal loro valore, le modifiche non sostanziali.»
    [DLGS:2023:36 art. 120] «Il contratto e' sempre modificabile ai sensi dell'articolo 9 e nel rispetto delle clausole di rinegoziazione contenute
    nel contratto.» For small changes in a row the text allows two measures, `deMinimis` (their sum) and `deMinimisLiteral` (each by
    itself): where they differ the answer is `none`. -/
def Change.allowed (c : Change) (v : Values) (structureUnchanged substantial : Finding) : Option Bool :=
  let half : Bool := decide (2 * v.increase ≤ v.initial)
  match c with
  | .foreseen => structureUnchanged.decide true false
  | .supplementary a b => some (a && b && half)
  | .unforeseen => if half then structureUnchanged.decide true false else some false
  | .newContractor listed => some listed
  | .small =>
      let within : NatCents → Bool := fun c =>
        decide (c < v.threshold) && decide (100 * c < (if v.object = .works then 15 else 10) * v.initial)
      if !v.allChanges.all within then some false
      else if within v.allChanges.sum then structureUnchanged.decide true false
      else structureUnchanged.decide none (some false) |>.join
  | .notSubstantial => substantial.decide false true
  | .renegotiation => some true

/-- When a change is substantial in any case; the four conditions of paragraph 6.
    [DLGS:2023:36 art. 120] «In ogni caso, fatti salvi i commi 1 e 3, una modifica e' considerata sostanziale se si verificano una o piu' delle
    seguenti condizioni», «avrebbero consentito di ammettere candidati diversi», «la modifica cambia l'equilibrio economico del contratto o
    dell'accordo quadro a favore dell'aggiudicatario in modo non previsto nel contratto iniziale», «la modifica estende notevolmente
    l'ambito di applicazione del contratto», «un nuovo contraente sostituisce quello cui la stazione appaltante aveva inizialmente
    aggiudicato l'appalto in casi diversi da quelli previsti dal comma 1, lettera d)»
    If none is there, the general test is left to the court: «altera considerevolmente la struttura del contratto».
    Not modelled: the changes that paragraph 7 calls not substantial, «fermi restando i limiti derivanti dalle somme a disposizione del quadro
    economico e dalle previsioni di cui alle lettere a) b) e c) del comma 6». -/
def substantialChange (otherBidders balanceForContractor muchWider otherContractorUnlisted : Bool) (general : Finding) : Finding :=
  if otherBidders || balanceForContractor || muchWider || otherContractorUnlisted then .established else general

/-- An increase of more than half cannot rest on supplements or on unforeseen circumstances, however urgent; it can if it was foreseen in the
    tender documents. -/
theorem more_than_half (v : Values) (h : v.initial < 2 * v.increase) (a b : Bool) (s f : Finding) :
    (Change.supplementary a b).allowed v s f = some false ∧ Change.unforeseen.allowed v s f = some false ∧
    Change.foreseen.allowed v .established f = some true := by
  have : ¬ 2 * v.increase ≤ v.initial := Nat.not_le.mpr h
  simp [Change.allowed, this, Finding.decide]

/-- A change that moves the economic balance towards the contractor is not saved by calling it small in effect: it needs one of the other
    grounds. -/
theorem balance_shift_is_substantial (v : Values) (a c d : Bool) (g s : Finding) :
    Change.notSubstantial.allowed v s (substantialChange a true c d g) = some false := by
  cases a <;> rfl

/-- The increase or decrease up to a fifth that the administration may impose at the original conditions, if the tender documents say so.
    [DLGS:2023:36 art. 120] «Nei documenti di gara iniziali puo' essere stabilito che, qualora in corso di esecuzione si renda necessario un aumento o
    una diminuzione delle prestazioni fino a concorrenza del quinto dell'importo del contratto, la stazione appaltante possa imporre
    all'appaltatore l'esecuzione alle condizioni originariamente previste. In tal caso l'appaltatore non puo' fare valere il diritto alla
    risoluzione del contratto.» -/
def contractorBoundToFifth (inTenderDocuments necessary : Bool) (price change : NatCents) : Bool :=
  inTenderDocuments && necessary && decide (5 * change ≤ price)

/-- Whether a running contract may be extended in time with the same contractor.
    [DLGS:2023:36 art. 120] «Nel caso in cui nel bando e nei documenti di gara iniziali sia prevista un'opzione di proroga il contraente
    originario e' tenuto a eseguire le prestazioni contrattuali ai prezzi, patti e condizioni stabiliti nel contratto»
    [DLGS:2023:36 art. 120] «In casi eccezionali nei quali risultino oggettivi e insuperabili ritardi nella conclusione della procedura di
    affidamento del contratto, e' consentito, per il tempo strettamente necessario alla conclusione della procedura, prorogare il contratto
    con l'appaltatore uscente qualora l'interruzione delle prestazioni possa determinare situazioni di pericolo per persone, animali,
    cose, oppure per l'igiene pubblica, oppure nei casi in cui l'interruzione della prestazione dedotta nella gara determinerebbe un grave
    danno all'interesse pubblico» -/
def extensionAllowed (option tenderUnavoidablyLate dangerOrGraveHarm onlyUntilNewAward : Bool) : Bool :=
  option || (tenderUnavoidablyLate && dangerOrGraveHarm && onlyUntilNewAward)

/-- A change agreed without the authorization of the person in charge of the procedure (RUP) does not meet the rule, renegotiation apart.
    [DLGS:2023:36 art. 120] «Fatto salvo quanto previsto dal comma 8 per il caso di rinegoziazione, le modifiche e le varianti devono essere
    autorizzate dal RUP con le modalita' previste dall'ordinamento della stazione appaltante.» The effect of a missing authorization on
    the agreement is not stated. -/
def authorizationMet (c : Change) (authorized : Bool) : Bool := decide (c = .renegotiation) || authorized

/-- Without a clause on renegotiation the proposal comes within three months, and after a reasonable time the disadvantaged party can go to
    court.
    [DLGS:2023:36 art. 120] «Il RUP provvede a formulare la proposta di un nuovo accordo entro un termine non superiore a tre mesi. Nel caso in cui non
    si pervenga al nuovo accordo entro un termine ragionevole, la parte svantaggiata puo' agire in giudizio per ottenere l'adeguamento
    del contratto all'equilibrio originario, salva la responsabilita' per la violazione dell'obbligo di rinegoziazione.»
    The article does not say from which day the three months run. Reading adopted: from the request. -/
def proposalBy (requested : Date) : Date := requested.addMonths 3

end ItalianLaw.Public.PublicContractForm
