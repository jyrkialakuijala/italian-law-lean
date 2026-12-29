import ItalianLaw.Core.Money
import ItalianLaw.Public.AdministrativeJustice

/-!
# Public contracts

*Codice dei contratti pubblici* (D.Lgs. 36/2023) as corrected by D.Lgs. 209/2024: thresholds, choice of
procedure below them, standstill and its fit with the time for a claim, guarantees, subcontracting,
revision of prices, changes to a running contract, penalties. Amounts are in cents, without VAT. The special
sectors (artt. 141 and following) are not modelled.

    LEFT OUT DLGS:2023:36 50: qualification of the authority (artt. 62, 63), use of the procedures of Part IV for works above one million, criteria of award, public undertakings
    LEFT OUT DLGS:2023:36 18: deferral agreed with the winner or term set in the call, and the stop by an interim claim, are in Public/PublicContractForm
    LEFT OUT DLGS:2023:36 106: the guarantee does not concern contracts for design and safety plans and for support to the RUP (paragraph 11)
    LEFT OUT DLGS:2023:36 53: when a provisional guarantee may be asked for at all, and exemption from the final one, are in Public/PublicContractForm
    LEFT OUT DLGS:2023:36 117: framework agreements, retention instead of the guarantee, exemption, use of the guarantee and insurance; partly in Public/PublicContractForm
    LEFT OUT DLGS:2023:36 119: authorization, liability, payment and labour conditions of subcontractors, special regions, association in participation (paragraph 18)
    LEFT OUT DLGS:2023:36 60: price indices, prices already indexed and ordinary adjustment (in Public/PublicContractForm), funds that pay the revision
    LEFT OUT DLGS:2023:36 127, 128: how social and similar services are awarded, among them the negotiated procedure without a call of art. 76
    LEFT OUT DLGS:2023:36 120: grounds of the changes, new contractor, changes that are not substantial, renegotiation and authorization are in Public/PublicContractForm
-/

namespace ItalianLaw.Public.Procurement

open ItalianLaw.Core ItalianLaw.Public

/-! ## European thresholds and choice of procedure -/

inductive Buyer where
  /-- Central government authority of annex I to directive 2014/24/EU. For supplies of an authority in the
      field of defence that are not in annex III of the directive the threshold is that of `subCentral`. -/
  | central
  | subCentral
  deriving DecidableEq, Repr

inductive Object where
  | works
  /-- Supplies, services, engineering and design. -/
  | suppliesServices
  /-- Social and similar services of annex XIV to the directive. -/
  | socialServices
  deriving DecidableEq, Repr

/-- Thresholds of the ordinary sectors as printed in the code.
    [DLGS:2023:36 art. 14] «euro 5.382.000 per gli appalti pubblici di lavori e per le concessioni», «euro
    140.000 per gli appalti pubblici di forniture, di servizi e per i concorsi pubblici di progettazione
    aggiudicati dalle stazioni appaltanti che sono autorita' governative centrali», «euro 215.000 per gli
    appalti pubblici di forniture, di servizi e per i concorsi pubblici di progettazione aggiudicati da
    stazioni appaltanti sub-centrali», «euro 750.000 per gli appalti di servizi sociali e assimilati»

    The Commission resets them every two years without a change of this text («Le soglie di cui al presente
    articolo sono periodicamente rideterminate con provvedimento della Commissione europea»), so that the
    printed amounts may be out of date; the rules below take the threshold as an argument. -/
def printedThreshold (b : Buyer) : Object → Nat
  | .works => euros 5382000
  | .suppliesServices => match b with
      | .central => euros 140000
      | .subCentral => euros 215000
  | .socialServices => euros 750000

inductive Award where
  | direct
  /-- Negotiated without a call, after consulting at least so many operators. -/
  | negotiated (operators : Nat)
  /-- The procedures of the contracts of European relevance. -/
  | european
  /-- Rules of their own for social and similar services; art. 50 does not choose the procedure. -/
  | ownRules
  deriving DecidableEq, Repr

/-- Procedure by estimated amount.
    [DLGS:2023:36 art. 50] «affidamento diretto per lavori di importo inferiore a 150.000 euro»,
    «affidamento diretto dei servizi e forniture, ivi compresi i servizi di ingegneria e architettura e
    l'attivita' di progettazione, di importo inferiore a 140.000 euro», «previa consultazione di almeno
    cinque operatori economici, ove esistenti, individuati in base a indagini di mercato o tramite elenchi
    di operatori economici, per i lavori di importo pari o superiore a 150.000 euro e inferiore a 1
    milione di euro», «previa consultazione di almeno dieci operatori economici, ove esistenti, individuati
    in base a indagini di mercato o tramite elenchi di operatori economici, per lavori di importo pari o
    superiore a 1 milione di euro e fino alle soglie di cui all'articolo 14»

    The article opens with contracts «di importo inferiore alle soglie di cui all'articolo 14», so a
    contract exactly at the threshold is already European. Social and similar services do not follow this
    scale: from their threshold on [DLGS:2023:36 art. 127] «le stazioni appaltanti procedono
    alternativamente» with a call or a notice of their own, below it [DLGS:2023:36 art. 128] «si applicano i
    principi e i criteri di cui al comma 3 del presente articolo». Not modelled: the qualification of the
    contracting authority. -/
def award (threshold : Nat) (o : Object) (amount : Nat) : Award :=
  match o with
  | .socialServices => .ownRules
  | .works =>
      if threshold ≤ amount then .european
      else if amount < euros 150000 then .direct
      else if amount < euros 1000000 then .negotiated 5 else .negotiated 10
  | .suppliesServices =>
      if threshold ≤ amount then .european
      else if amount < euros 140000 then .direct else .negotiated 5

/-- Order of the procedures from the least to the most open; the numbers are only ranks. `none`: the
    procedure is not on this scale. -/
def Award.openness : Award → Option Nat
  | .direct => some 0
  | .negotiated n => some n
  | .european => some 1000
  | .ownRules => none

/-- A larger contract is never awarded in a less open way. -/
theorem openness_monotone (t : Nat) (o : Object) (x y a b : Nat) (h : x ≤ y)
    (ha : (award t o x).openness = some a) (hb : (award t o y).openness = some b) : a ≤ b := by
  revert ha hb
  unfold award
  cases o <;> simp only <;> repeat' split
  all_goals simp only [Award.openness, euros, Option.some.injEq, reduceCtorEq, false_implies] at *
  all_goals omega

/-- FINDING: with the amounts printed in the code, a central authority has no negotiated procedure for
    supplies and services. [DLGS:2023:36 art. 50] «di importo pari o superiore a 140.000 euro e fino alle
    soglie di cui all'articolo 14» is an empty range, because the threshold is the same 140,000 euros: from
    one cent to the next a ministry passes from an award without any comparison to a European tender. Two
    limits: the threshold can be reset without a change of the 140,000 of art. 50, and some supplies in the
    field of defence have the higher threshold (see `Buyer.central`). -/
theorem central_authority_has_no_middle (amount : Nat) :
    award (printedThreshold .central .suppliesServices) .suppliesServices amount = .direct ∨
    award (printedThreshold .central .suppliesServices) .suppliesServices amount = .european := by
  unfold award printedThreshold
  simp only
  by_cases h : euros 140000 ≤ amount
  · right; simp [h]
  · left
    have h' : amount < euros 140000 := Nat.lt_of_not_le h
    simp [h, h']

/-- A municipality has the middle range. -/
theorem sub_central_has_middle :
    award (printedThreshold .subCentral .suppliesServices) .suppliesServices (euros 180000)
      = .negotiated 5 := by decide

/-- Small lots that may leave the European regime although all lots together exceed the threshold.
    [DLGS:2023:36 art. 14] «quando l'importo stimato al netto dell'IVA del lotto sia inferiore a euro
    80.000 per le forniture o i servizi, oppure a euro 1.000.000 per i lavori, purche' l'importo cumulato
    dei lotti aggiudicati non superi il 20 per cento dell'importo complessivo di tutti i lotti» -/
def smallLots (o : Object) (chosen : List Nat) (allLots : Nat) : Prop :=
  (∀ l ∈ chosen, l < if o = .works then euros 1000000 else euros 80000) ∧ 5 * chosen.sum ≤ allLots

/-- At least four fifths of the project stay under the European rules, however it is cut. -/
theorem lots_keep_four_fifths (o : Object) (c : List Nat) (total : Nat) (h : smallLots o c total) :
    4 * total ≤ 5 * (total - c.sum) := by have := h.2; omega

/-! ## Standstill -/

/-- First day on which the contract may be signed above the thresholds. The day of sending is not counted.
    [DLGS:2023:36 art. 18] «Il contratto non puo' essere stipulato prima di trentadue giorni dall'invio
    dell'ultima delle comunicazioni del provvedimento di aggiudicazione.» -/
def signingFrom (lastNotice : Date) : Date := lastNotice.addDays 32

/-- Whether the standstill applies.
    [DLGS:2023:36 art. 18] «di procedura in cui e' stata presentata o ammessa una sola offerta e non sono
    state tempestivamente proposte impugnazioni del bando o della lettera di invito, o le impugnazioni
    sono gia' state respinte con decisione definitiva», «di appalti basati su un accordo quadro», «di
    appalti specifici basati su un sistema dinamico di acquisizione», «di contratti di importo inferiore
    alle soglie europee»; also [DLGS:2023:36 art. 55] «I termini dilatori previsti dall'articolo 18, commi 3 e
    4, non si applicano agli affidamenti dei contratti di importo inferiore alle soglie di rilevanza europea» -/
def standstillApplies (oneOfferUnchallenged framework dynamicSystem belowThreshold : Bool) : Bool :=
  !(oneOfferUnchallenged || framework || dynamicSystem || belowThreshold)

/-- FINDING: the standstill of 32 days no longer always covers the 30 days for a claim. The time for the
    claim is a procedural one: it stops in August and rolls over Saturdays and holidays; the standstill
    does neither. An award notified on 20 July 2026 can be challenged until 21 September, but the contract
    may be signed from 21 August. The same happens on ordinary days when the thirtieth is the Saturday
    before Easter: the claim is open until Tuesday 30 March 2027, the contract possible on the 29th.

    Art. 18 has no rule that extends the 32 days. A claim with an interim application, once served, stops the
    signing (art. 18(4)); it is the undecided bidder who loses. -/
theorem standstill_shorter_than_claim_time :
    AdministrativeJustice.procurementLastDay (.communicated ⟨2026, 7, 20⟩) = ⟨2026, 9, 21⟩ ∧
    signingFrom ⟨2026, 7, 20⟩ = ⟨2026, 8, 21⟩ ∧
    AdministrativeJustice.procurementLastDay (.communicated ⟨2027, 2, 25⟩) = ⟨2027, 3, 30⟩ ∧
    signingFrom ⟨2027, 2, 25⟩ = ⟨2027, 3, 29⟩ := by decide

/-- Latest day of signing. `awarded` is the day of the award below the thresholds, and above them the day on
    which it became effective ([DLGS:2023:36 art. 18] «Divenuta efficace l'aggiudicazione»). Another term in the
    call or an agreed deferral is in `PublicContractForm.signBy`. [DLGS:2023:36 art. 18] «la stipula del
    contratto ha luogo entro i successivi sessanta giorni anche in pendenza di contenzioso»; below the thresholds [DLGS:2023:36 art. 55] «La
    stipulazione del contratto avviene entro trenta giorni dall'aggiudicazione.» -/
def signingDue (belowThreshold : Bool) (awarded : Date) : Date :=
  awarded.addDays (if belowThreshold then 30 else 60)

/-- FINDING: below the thresholds the administration has to sign while the award can still be challenged.
    Whatever the day, the time for a claim that starts with the notice of the award, on that day or
    later, does not end before the last day for signing. -/
theorem below_threshold_signs_first (awarded noticed : Date) (h : Modern awarded)
    (valid : noticed.day ≤ 31) (k : awarded ≤ noticed) :
    signingDue true awarded ≤
      AdministrativeJustice.procurementLastDay (.communicated noticed) := by
  have k' : awarded.toEpochDays ≤ noticed.toEpochDays := k
  unfold Modern at h
  have e := toEpochDays_addDays awarded 30 (by omega)
  have c := judicialExpiry_covers true noticed 30 (by unfold Modern; omega) valid
  show (awarded.addDays 30).toEpochDays ≤ (judicialExpiry true noticed (.days 30)).toEpochDays
  omega

/-! ## Guarantees -/

/-- Provisional guarantee with the tender, in hundredths of a per cent of the value.
    [DLGS:2023:36 art. 106] «pari al 2 per cento del valore complessivo della procedura indicato nel bando
    o nell'invito», «ridurre l'importo sino all'1 per cento oppure incrementarlo sino al 4 per cento»; if a
    central purchasing body tenders for several authorities (`aggregated`), «nella misura massima del 2 per
    cento», without a lowest rate.
    [DLGS:2023:36 art. 53] «Quando e' richiesta la garanzia provvisoria, il relativo ammontare non puo'
    superare l'uno per cento dell'importo previsto nell'avviso o nell'invito» -/
def provisionalRateAllowed (belowThreshold aggregated : Bool) (rate : BasisPoints) : Prop :=
  if belowThreshold then rate ≤ 100 else if aggregated then rate ≤ 200 else 100 ≤ rate ∧ rate ≤ 400

/-- Reductions of a guarantee, above the thresholds only: below them
    [DLGS:2023:36 art. 53] «Alla garanzia provvisoria e definitiva non si applicano le riduzioni previste
    dall'articolo 106, comma 8, e gli aumenti previsti dall'articolo 117, comma 2.»
    [DLGS:2023:36 art. 106] «ridotto del 30 per cento per gli operatori economici ai quali sia
    rilasciata, […] la certificazione del sistema di qualita'», «Si applica la riduzione del 50 per cento,
    non cumulabile con quella di cui al primo periodo, nei confronti delle micro, delle piccole e delle
    medie imprese», «ridotto del 10 per cento, cumulabile con la riduzione di cui al primo e secondo
    periodo», «fino ad un importo massimo del 20 per cento, cumulabile» -/
structure Reductions where
  qualityCertified : Bool
  smallOrMedium : Bool
  digitalSurety : Bool
  /-- Per cent granted for other certificates, by the tender documents. -/
  otherPercent : Nat
  other_le : otherPercent ≤ 20

/-- What is left of 1,000,000 parts of the guarantee. [DLGS:2023:36 art. 106] «In caso di cumulo delle
    riduzioni, la riduzione successiva e' calcolata sull'importo che risulta dalla riduzione
    precedente.» The factors multiply, so that the order of the reductions does not matter. Reading adopted:
    a small enterprise with a quality certificate takes the larger of the two reductions that do not add up. -/
def Reductions.remaining (r : Reductions) : Nat :=
  (if r.smallOrMedium then 50 else if r.qualityCertified then 70 else 100) *
    (if r.digitalSurety then 90 else 100) * (100 - r.otherPercent)

/-- Whatever a bidder can show, at least 36 % of the guarantee remains. -/
theorem guarantee_never_vanishes (r : Reductions) : 360000 ≤ r.remaining := by
  have h := r.other_le
  unfold Reductions.remaining
  cases r.smallOrMedium <;> cases r.qualityCertified <;> cases r.digitalSurety <;> simp <;> omega

/-- For a small enterprise a quality certificate is worth nothing here. -/
theorem certificate_idle_for_small (r : Reductions) (h : r.smallOrMedium = true) (c : Bool) :
    { r with qualityCertified := c }.remaining = r.remaining := by
  simp [Reductions.remaining, h]

/-- FINDING: the provisional guarantee ends before it is needed. It secures the signing of the contract
    ([DLGS:2023:36 art. 106] «La garanzia copre la mancata aggiudicazione dopo la proposta di
    aggiudicazione e la mancata sottoscrizione del contratto»), but «La garanzia perde comunque efficacia
    alla scadenza del termine di trenta giorni dall'aggiudicazione», while above the thresholds, where the
    standstill applies, the contract cannot be signed before the 32nd day after the last notice of the award.
    By the letter it has then always lapsed before the winner can refuse to sign. The sentence stands in the
    paragraph on the release of the losers, and may be meant for them only; it does not say so. -/
theorem provisional_guarantee_lapses_first (awarded lastNotice : Date) (h : Modern awarded)
    (k : awarded ≤ lastNotice) : awarded.addDays 30 < signingFrom lastNotice := by
  have k' : awarded.toEpochDays ≤ lastNotice.toEpochDays := k
  unfold Modern at h
  have e := toEpochDays_addDays awarded 30 (by omega)
  have f := toEpochDays_addDays lastNotice 32 (by omega)
  show (awarded.addDays 30).toEpochDays < (lastNotice.addDays 32).toEpochDays
  omega

/-- Final guarantee in per cent of the contract price, for a discount of `d` whole points, above the thresholds
    and before the reductions of art. 106(8), which hold here too. In a tender of a central purchasing body the
    ten per cent are the greatest rate: [DLGS:2023:36 art. 117] «nella misura massima del 10 per cento».
    [DLGS:2023:36 art. 117] «pari al 10 per cento dell'importo contrattuale», «in caso di aggiudicazione con
    ribassi superiori al 10 per cento, la garanzia e' aumentata di tanti punti percentuali quanti sono
    quelli eccedenti il 10 per cento. Se il ribasso e' superiore al 20 per cento, l'aumento e' di due punti
    percentuali per ogni punto di ribasso superiore al 20 per cento.»

    Reading adopted: the increase of two points comes on top of the ten points earned between 10 and
    20 per cent. The other reading is `finalGuaranteeLiteral`; the text does not exclude it. -/
def finalGuarantee (d : Nat) : Nat :=
  10 + (min d 20 - 10) + 2 * (d - 20)

/-- The same by the letter: above 20 per cent the increase *is* two points for each point above 20. -/
def finalGuaranteeLiteral (d : Nat) : Nat :=
  if 20 < d then 10 + 2 * (d - 20) else 10 + (d - 10)

theorem finalGuarantee_monotone (c d : Nat) (h : c ≤ d) : finalGuarantee c ≤ finalGuarantee d := by
  unfold finalGuarantee; omega

/-- FINDING: read by the letter, the guarantee falls when the discount passes 20 per cent, from 20 to 12
    per cent of the price, and only at a discount of 30 per cent does it reach 30 per cent as the first
    rule would have asked: between 20 and 30 the more daring bid is secured less than by the rule for the
    prudent one. -/
theorem literal_guarantee_dips :
    finalGuaranteeLiteral 20 = 20 ∧ finalGuaranteeLiteral 21 = 12 ∧
    ∀ d, 20 < d → (finalGuaranteeLiteral d < 10 + (d - 10) ↔ d < 30) := by
  refine ⟨by decide, by decide, fun d h => ?_⟩
  simp only [finalGuaranteeLiteral, h, ite_true]; omega

/-- From a discount of 60 per cent on, the guarantee is as large as the price itself. -/
theorem guarantee_reaches_price (d : Nat) : 100 ≤ finalGuarantee d ↔ 60 ≤ d := by
  unfold finalGuarantee; omega

/-- Below the thresholds: [DLGS:2023:36 art. 53] «la garanzia definitiva e' pari al 5 per cento
    dell'importo contrattuale», without the increases. A discount of 30 per cent is secured eight times
    as heavily one cent further up. -/
theorem below_threshold_guarantee_is_flat : finalGuarantee 30 = 8 * 5 := by decide

/-- [DLGS:2023:36 art. 117] «e' progressivamente svincolata a misura dell'avanzamento dell'esecuzione, nel
    limite massimo dell'80 per cento dell'iniziale importo garantito»; `progress` in per cent. -/
def guaranteeHeld (initial progress : Nat) : Nat := initial - initial * min progress 80 / 100

theorem a_fifth_is_held (initial progress : Nat) : initial ≤ 5 * guaranteeHeld initial progress := by
  unfold guaranteeHeld
  have h : initial * min progress 80 ≤ initial * 80 := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  omega

/-! ## Abnormally low tenders -/

/-- Automatic exclusion.
    [DLGS:2023:36 art. 54] «con il criterio del prezzo piu' basso, di contratti di appalto di lavori o
    servizi di importo inferiore alle soglie di rilevanza europea che non presentano un interesse
    transfrontaliero certo», «qualora il numero delle offerte ammesse sia pari o superiore a cinque», «Il
    primo periodo non si applica agli affidamenti di cui all'articolo 50, comma 1, lettere a) e b).» It is a
    derogation, «in deroga a quanto previsto dall'articolo 110», which hears the bidder first. Not modelled:
    works below the threshold that are awarded by a procedure of Part IV instead. -/
structure LowTender where
  lowestPrice : Bool
  worksOrServices : Bool
  crossBorderInterest : Bool
  admitted : Nat
  award : Award

def LowTender.excludedAutomatically (t : LowTender) : Bool :=
  t.lowestPrice && t.worksOrServices && !t.crossBorderInterest && decide (5 ≤ t.admitted) &&
    (match t.award with | .negotiated _ => true | _ => false)

/-- Above the thresholds nobody is excluded unheard: the bidder explains the price within at most fifteen
    days. [DLGS:2023:36 art. 110] «richiedono per iscritto all'operatore economico le spiegazioni sul
    prezzo o sui costi proposti, assegnando a tal fine un termine non superiore a quindici giorni» -/
theorem european_tenders_are_heard (t : LowTender) (h : t.award = .european) :
    t.excludedAutomatically = false := by simp [LowTender.excludedAutomatically, h]

/-! ## Subcontracting -/

/-- Contracts that count as subcontracts of works because of their labour. The activities of art. 119(3) are never
    subcontracts and are not modelled.
    [DLGS:2023:36 art. 119] «se singolarmente di importo superiore al 2 per cento dell'importo delle
    prestazioni affidate o di importo superiore a 100.000 euro e qualora l'incidenza del costo della
    manodopera e del personale sia superiore al 50 per cento dell'importo del contratto da affidare» -/
def countsAsSubcontract (contract sub labour : Nat) : Prop :=
  (2 * contract < 100 * sub ∨ euros 100000 < sub) ∧ sub < 2 * labour

/-- The two amounts are alternatives, so only the lower one matters: up to a contract of five million
    euros the 2 per cent, above it the fixed amount. -/
theorem lower_amount_decides (contract sub labour : Nat) (h : sub < 2 * labour) :
    countsAsSubcontract contract sub labour ↔
      if contract ≤ euros 5000000 then 2 * contract < 100 * sub else euros 100000 < sub := by
  show (2 * contract < 100 * sub ∨ (10000000 : Nat) < sub) ∧ sub < 2 * labour ↔
    if contract ≤ (500000000 : Nat) then 2 * contract < 100 * sub else (10000000 : Nat) < sub
  by_cases k : contract ≤ 500000000
  · rw [ite_eq_left k]; omega
  · rw [ite_eq_right k]; omega

/-- Agreements that are void.
    [DLGS:2023:36 art. 119] «E' altresi' nullo l'accordo con cui a terzi sia affidata l'integrale
    esecuzione delle prestazioni o lavorazioni appaltate, nonche' la prevalente esecuzione delle
    lavorazioni relative alla categoria prevalente e dei contratti adalta intensita' di manodopera».
    Reading adopted: all amounts are at the prices of the main contract, since the article speaks of the works
    passed on and not of the price paid for them.
    Reading adopted: «prevalente» is more than half, and a labour-intensive contract may not be subcontracted
    for more than half. -/
def subcontractVoid (labourIntensive : Bool) (total subcontracted mainCategory mainSubcontracted : Nat) : Prop :=
  total ≤ subcontracted ∨ mainCategory < 2 * mainSubcontracted ∨
  (labourIntensive = true ∧ total < 2 * subcontracted)

/-- Share for small and medium enterprises, unless the bidder names another one for stated reasons.
    [DLGS:2023:36 art. 119] «in misura non inferiore al 20 per cento delle prestazioni subappaltabili» -/
def smallEnterpriseShareMet (subcontractable toSmall : Nat) : Prop := subcontractable ≤ 5 * toSmall

/-! ## Revision of prices -/

/-- Change of price owed when costs move by `v` hundredths of a per cent of the contract, up or down. It is
    [DLGS:2023:36 art. 60] «applicata alle prestazioni da eseguire».
    [DLGS:2023:36 art. 60] «superiore al 3 per cento dell'importo complessivo e operano nella misura del 90
    per cento del valore eccedente la variazione del 3 per cento», «superiore al 5 per cento dell'importo
    complessivo e operano nella misura dell'80 per cento del valore eccedente la variazione del 5 per
    cento». Exact, in millionths of the value of what is still to be done. -/
def revision (o : Object) (v : Nat) : Nat :=
  match o with
  | .works => 90 * (v - 300)
  | _ => 80 * (v - 500)

/-- The rule has no cliff: it starts from nothing at its threshold, grows with the costs, and always
    leaves part of the change with the party that suffers it. -/
theorem revision_is_gradual (o : Object) (v w : Nat) (h : v ≤ w) :
    revision o 300 = 0 ∧ revision o v ≤ revision o w ∧ revision o w ≤ 100 * w ∧
      (0 < w → revision o w < 100 * w) := by
  refine ⟨by cases o <;> rfl, ?_, ?_, ?_⟩ <;> cases o <;> unfold revision <;> dsimp only <;> omega

/-! ## Changes to a running contract -/

/-- Additional works and unforeseen variations.
    [DLGS:2023:36 art. 120] «solo se l'eventuale aumento di prezzo non ecceda il 50 per cento del valore
    del contratto iniziale. In caso di piu' modifiche successive, la limitazione si applica al valore di
    ciascuna modifica. Tali modifiche successive non eludono l'applicazione del codice.» The last sentence can
    be read as a ban on evasion, which is for the court, or as saying that such changes are no evasion. -/
def supplementsAllowed (initial : Nat) (changes : List Nat) : Prop := ∀ c ∈ changes, 2 * c ≤ initial

/-- FINDING: the ceiling of 50 per cent is no ceiling on the contract. Since it is applied to each change,
    the amounts alone never stop a series of them. What is left are the grounds of paragraph 1(b) and (c),
    needed for each change, and the sentence on evasion, if it is a ban. -/
theorem supplements_unbounded (initial target : Nat) (h : 2 ≤ initial) :
    ∃ changes, supplementsAllowed initial changes ∧ target ≤ changes.sum := by
  refine ⟨List.replicate target (initial / 2), ?_, ?_⟩
  · intro c hc
    rw [List.eq_of_mem_replicate hc]; omega
  · rw [List.sum_replicate_nat]
    exact Nat.le_mul_of_pos_right _ (by omega)

/-- Small changes without any reason (*de minimis*), the values of successive changes added up.
    [DLGS:2023:36 art. 120] «se il valore della modifica e' al di sotto di entrambi i seguenti valori: a)
    le soglie fissate all'articolo 14; b) il 10 per cento del valore iniziale del contratto per i contratti
    di servizi e forniture; il 15 per cento del valore iniziale del contratto per i contratti di lavori»

    For successive changes the article has a sentence of its own, «il valore e' accertato sulla base del valore
    complessivo del contratto al netto delle successive modifiche», which does not say plainly that they are
    added up. The other reading is `deMinimisLiteral`; neither is preferred here. -/
def deMinimis (threshold : Nat) (o : Object) (initial : Nat) (changes : List Nat) : Prop :=
  changes.sum < threshold ∧ 100 * changes.sum < (if o = .works then 15 else 10) * initial

/-- The same by the letter of the Italian text: [DLGS:2023:36 art. 120] looks at the value of each change against the
    contract «al netto delle successive modifiche», that is, against the initial value every time. -/
def deMinimisLiteral (threshold : Nat) (o : Object) (initial : Nat) (changes : List Nat) : Prop :=
  ∀ c ∈ changes, c < threshold ∧ 100 * c < (if o = .works then 15 else 10) * initial

theorem le_sum_of_mem (c : Nat) (l : List Nat) (h : c ∈ l) : c ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- FINDING: [DLGS:2023:36 art. 120] «in caso di piu' modifiche successive, il valore e' accertato sulla
    base del valore complessivo del contratto al netto delle successive modifiche» fixes the value of the
    contract, and does not say that the changes are added up. If they are not, every change is measured alone:
    what the sum allows this allows too, but it also lets a service contract of one million grow by eleven
    changes of nine per cent, 99 per cent in all (`literal_de_minimis_escapes`). -/
theorem literal_de_minimis_is_wider (t : Nat) (o : Object) (i : Nat) (l : List Nat)
    (h : deMinimis t o i l) : deMinimisLiteral t o i l := by
  intro c hc
  have := le_sum_of_mem c l hc
  exact ⟨by have := h.1; omega, by have := h.2; omega⟩

theorem literal_de_minimis_escapes :
    let changes := List.replicate 11 (euros 90000)
    deMinimisLiteral (euros 215000) .suppliesServices (euros 1000000) changes ∧
    ¬ deMinimis (euros 215000) .suppliesServices (euros 1000000) changes ∧
    100 * changes.sum = 99 * euros 1000000 := by
  refine ⟨?_, ?_, by decide⟩
  · intro c hc
    rw [List.eq_of_mem_replicate hc]; decide
  · intro h; exact absurd h.1 (by decide)

/-! ## Penalties for delay -/

/-- [DLGS:2023:36 art. 126] «in misura giornaliera compresa tra lo 0,5 per mille e l'1,5 per mille
    dell'ammontare netto contrattuale», «non possono comunque superare, complessivamente, il 10 per cento
    di detto ammontare netto contrattuale». `rate` in tenths of a per mille, result in the same unit. -/
def penalty (rate days : Nat) : Nat := min (rate * days) 1000

def penaltyRateAllowed (rate : Nat) : Prop := 5 ≤ rate ∧ rate ≤ 15

/-- The cap is reached after 67 days at the highest rate and after 200 at the lowest; from then on a
    longer delay costs no further penalty. -/
theorem penalty_cap (rate days : Nat) (h : penaltyRateAllowed rate) :
    (200 ≤ days → penalty rate days = 1000) ∧ (penalty rate days = 1000 → 67 ≤ days) := by
  obtain ⟨h1, h2⟩ := h
  unfold penalty
  constructor
  · intro d
    have : 5 * 200 ≤ rate * days := Nat.mul_le_mul h1 d
    omega
  · intro e
    have a : rate * days ≤ 15 * days := Nat.mul_le_mul_right _ h2
    omega

end ItalianLaw.Public.Procurement
