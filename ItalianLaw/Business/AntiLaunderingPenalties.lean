import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Crimes and fines for breaches of the rules against money laundering

What a breach of due diligence, records, reports, silence and abstention costs, by who commits it and how grave it is. D.Lgs.
21 November 2007, n. 231, artt. 55 to 62. The duties themselves: `CustomerDueDiligence.lean`, `EnhancedDueDiligence.lean`,
`SuspiciousTransactions.lean`. Fines about cash, cheques and anonymous accounts (artt. 63, 65, 68): `Civil/CashPayments.lean`.
A breach, a fine and a crime are different things: none of these articles says that a contract or an operation is void.

    COVERS DLGS:2007:231 55-62
    LEFT OUT DLGS:2007:231 55: paragraphs 6 and 7, confiscation of the tools of agents for money remittance
    LEFT OUT DLGS:2007:231 56, 57: criteria of gravity; whether a breach is grave, repeated, systematic or multiple is an input
    LEFT OUT DLGS:2007:231 58: the same criteria, and notes on fines of 2010 and 2011 for cash
    LEFT OUT DLGS:2007:231 59: which authority fines the members of control bodies
    LEFT OUT DLGS:2007:231 61: control by the Guardia di finanza, suspension of the agent's service, notices, who fines
    LEFT OUT DLGS:2007:231 62: which authority decides; fines for breaches of the regulation (EU) 2023/1113 under paragraph 7
    LEFT OUT DLGS:2007:231 18: only the duty to abstain in paragraph 3 is quoted; the rest is in CustomerDueDiligence
    LEFT OUT DLGS:2007:231 34-bis: only paragraph 12 on the fine of notaries is used
    LEFT OUT DLGS:2007:231 38: only the crime of paragraph 3-bis; the rest is on courts and in SuspiciousTransactions
    LEFT OUT DLGS:2007:231 67: criteria to measure a fine

Fines are pairs (least, greatest); a fixed fine has the same number twice. The text used is the one in force since 23 July 2026.
-/

namespace ItalianLaw.Business.AntiLaunderingPenalties

open ItalianLaw.Core

/-- Least and greatest fine. -/
abbrev FineRange := NatCents × NatCents

/-! ## Crimes -/

inductive Crime where
  /-- Who is bound to due diligence falsifies data on client, owner, executor, purpose or operation, or uses false ones when doing it.
      [DLGS:2007:231 art. 55] «falsifica i dati e le informazioni relative al cliente»
      [DLGS:2007:231 art. 55] «utilizza dati e informazioni falsi» -/
  | falseDueDiligence
  /-- Who is bound to keep records acquires or keeps false data, or uses fraudulent means against their correct storage.
      [DLGS:2007:231 art. 55] «acquisisce o conserva dati falsi o informazioni non veritiere» -/
  | falseRecords
  /-- Who is bound to give the data for due diligence, such as the client, gives false ones.
      [DLGS:2007:231 art. 55] «fornisce dati falsi o informazioni non veritiere» -/
  | falseDataGiven
  /-- Tells of a report against artt. 39(1) or 41(3).
      [DLGS:2007:231 art. 55] «viola il divieto di comunicazione di cui agli articoli 39, comma 1, e 41, comma 3» -/
  | tippingOff
  /-- Unduly reveals who made the report, or news of the report fit to let him be identified.
      [DLGS:2007:231 art. 38] «chiunque rivela indebitamente l'identita' del segnalante»
      [DLGS:2007:231 art. 38] «se le notizie rivelate sono idonee a consentire l'identificazione del segnalante» -/
  | reporterRevealed
  deriving DecidableEq, Repr

inductive Custody where
  | reclusione
  | arresto
  deriving DecidableEq, Repr

structure Punishment where
  custody : Custody
  /-- Least and greatest length in months. -/
  months : Nat × Nat
  /-- *Multa* or *ammenda*, if any. -/
  fine : Option FineRange
  deriving DecidableEq, Repr

/-- Punishment of the crime by itself; the last three give way where the fact is a graver crime.
    [DLGS:2007:231 art. 55] «e' punito con la reclusione da sei mesi a tre anni e con la multa da 10.000 euro a 30.000 euro»
    [DLGS:2007:231 art. 55] «Alla medesima pena soggiace»
    [DLGS:2007:231 art. 55] «Salvo che il fatto costituisca piu' grave reato, chiunque, essendovi tenuto, viola»
    [DLGS:2007:231 art. 55] «e' punito con l'arresto da sei mesi a un anno e con l'ammenda da 5.000 euro a 30.000 euro»
    [DLGS:2007:231 art. 38] «Salvo che il fatto costituisca piu' grave reato»
    [DLGS:2007:231 art. 38] «e' punito con la reclusione da due a sei anni» -/
def Crime.punishment : Crime → Punishment
  | .falseDueDiligence | .falseRecords | .falseDataGiven => ⟨.reclusione, (6, 36), some (euros 10000, euros 30000)⟩
  | .tippingOff => ⟨.arresto, (6, 12), some (euros 5000, euros 30000)⟩
  | .reporterRevealed => ⟨.reclusione, (24, 72), none⟩

/-- Revealing the reporter's name is punished harder than telling the client of the report: its least term is twice the greatest
    of the other. -/
theorem revealing_the_reporter_is_worse :
    Crime.reporterRevealed.punishment.months.1 = 2 * Crime.tippingOff.punishment.months.2 := by decide

/-! ## Fines on the bound entity -/

inductive Breach where
  /-- Identification data or information on client, owner, executor, purpose and nature not acquired and checked (art. 56(1)). -/
  | dueDiligence
  /-- Any other breach of due diligence, such as no constant control. -/
  | otherDueDiligence
  /-- Carried out an operation or a professional service where art. 42 orders to abstain (art. 56(3)); merely to open or to keep a
      relationship is not in the words of art. 56(3). `chapterOneToo`: the same conduct breaks the rules of chapter I of title II as
      well, because due diligence was not done before (art. 18(2)), or not completed in the thirty days after which art. 18(3) itself
      orders to abstain. -/
  | abstention (chapterOneToo : Bool)
  /-- Records not kept, or kept late (art. 57(1)). -/
  | records
  /-- A suspicious operation not reported (art. 58(1)). -/
  | report
  /-- Organization, procedures and internal controls (artt. 7, 15, 16). -/
  | organization
  deriving DecidableEq, Repr

inductive Offender where
  /-- Banking or financial intermediary (art. 3(2)). -/
  | intermediary
  /-- Auditor with engagements at entities of public interest or under the intermediate regime. -/
  | publicInterestAuditor
  /-- Carrier of cash and valuables with guards, under the supervision of the Bank of Italy (art. 3(5)(f)). -/
  | cashCarrier
  | other
  deriving DecidableEq, Repr

/-- Greatest fine for an intermediary; `turnover`: the total yearly turnover, if available and determinable.
    [DLGS:2007:231 art. 62] «si applica la sanzione amministrativa pecuniaria da 30.000 euro a 5.000.000 ovvero pari al dieci per cento
    del fatturato complessivo annuo, quando tale importo percentuale e' superiore a 5.000.000 di euro e il fatturato e' disponibile
    e determinabile»
    Reading adopted: ten per cent takes the place of the greatest fine. By the other reading the fine is then exactly ten per cent,
    and the authority has no range. -/
def greatestForIntermediary (turnover : Option NatCents) : NatCents :=
  max (euros 5000000) (applyBpsFloor (turnover.getD 0) 1000)

/-- Fine for a breach; `aggravated`: grave, repeated, systematic or multiple. `none`: these articles set no fine.
    [DLGS:2007:231 art. 56] «omettono di acquisire e verificare i dati identificativi e le informazioni sul cliente, sul titolare
    effettivo, sull'esecutore, sullo scopo e sulla natura del rapporto continuativo o della prestazione professionale si applica la
    sanzione amministrativa pecuniaria pari a 2.000 euro»
    [DLGS:2007:231 art. 56] «Fuori dei casi di cui al comma 1 e salvo quanto previsto dall'articolo 62, commi 1 e 5, nelle ipotesi di
    violazioni gravi, ripetute o sistematiche ovvero plurime, si applica la sanzione amministrativa pecuniaria da 2.500 euro a 50.000
    euro»
    [DLGS:2007:231 art. 56] «Le sanzioni di cui ai commi 1 e 2 si applicano ai soggetti obbligati che, in presenza o al verificarsi
    delle condizioni previste dall'articolo 42, compiono le operazioni o eseguono la prestazione professionale»
    [DLGS:2007:231 art. 57] «non effettuano, in tutto o in parte, la conservazione dei dati, dei documenti e delle informazioni ivi
    previsti o la effettuano tardivamente si applica la sanzione amministrativa pecuniaria pari a 2.000 euro»
    [DLGS:2007:231 art. 57] «salvo quanto previsto dall'articolo 62, commi 1 e 5»
    [DLGS:2007:231 art. 58] «Salvo che il fatto costituisca reato, ai soggetti obbligati che omettono di effettuare la segnalazione di
    operazioni sospette, si applica una sanzione amministrativa pecuniaria pari a 3.000 euro»
    [DLGS:2007:231 art. 58] «si applica la sanzione amministrativa pecuniaria da 30.000 euro a 300.000 euro»
    [DLGS:2007:231 art. 62] «violazioni gravi, ripetute o sistematiche ovvero plurime delle disposizioni di cui al Titolo II, Capi I,
    II e III, di quelle in materia di organizzazione, procedure e controlli interni di cui agli articoli 7, 15 e 16»
    [DLGS:2007:231 art. 62] «si applica la sanzione amministrativa pecuniaria da euro 3.000 a 1.000.000 di euro»
    [DLGS:2007:231 art. 62] «la Banca d'Italia irroga una sanzione amministrativa pecuniaria da 2.500 a 350.000 euro»
    [DLGS:2007:231 art. 62] «fino al triplo del massimo edittale ovvero fino al doppio dell'importo dei profitti»
    Reading adopted: a grave omission to identify, or to keep records, is fined by paragraph 2 of artt. 56 and 57. Read to the letter
    ([DLGS:2007:231 art. 56, 57] «Fuori dei casi di cui al comma 1») it would stay at 2 000 euros however grave; art. 58 has no such words.
    Chapters I, II and III of title II are due diligence, records and reports; abstention (art. 42) is chapter IV, so art. 62 does not
    name it, and applies only where chapter I is broken too.
    [DLGS:2007:231 art. 18] «i soggetti obbligati, si astengono ai sensi dell'articolo 42»
    For an aggravated breach of a carrier on organization the greatest fine may be tripled, or go to twice the profits, if
    they can be determined: here three times. -/
def Breach.fine (b : Breach) (who : Offender) (aggravated : Bool) (turnover : Option NatCents) : Option FineRange :=
  match b, aggravated with
  | .report, false => some (euros 3000, euros 3000)
  | .dueDiligence, false | .abstention _, false | .records, false => some (euros 2000, euros 2000)
  | .otherDueDiligence, false => none
  | .abstention false, true => some (euros 2500, euros 50000)
  | .organization, false => if who = .cashCarrier then some (euros 2500, euros 350000) else none
  | .organization, true => match who with
      | .intermediary => some (euros 30000, greatestForIntermediary turnover)
      | .publicInterestAuditor => some (euros 3000, euros 1000000)
      | .cashCarrier => some (euros 2500, 3 * euros 350000)
      | .other => none
  | b, true => match who with
      | .intermediary => some (euros 30000, greatestForIntermediary turnover)
      | .publicInterestAuditor => some (euros 3000, euros 1000000)
      | _ => if b = .report then some (euros 30000, euros 300000) else some (euros 2500, euros 50000)

/-- FINDING: a grave breach of art. 42 alone costs a bank at most 50 000 euros: an operation for a trust seated in a high-risk country,
    whose owner has been identified and checked. Art. 62(1) lists chapters I to III of title II and leaves out chapter IV, where art. 42
    stands. The usual case is another: who goes on because due diligence cannot be done breaks chapter I too, and risks 5 000 000 or
    more. -/
theorem abstention_is_cheap_for_a_bank (turnover : Option NatCents) :
    (Breach.abstention false).fine .intermediary true turnover = some (euros 2500, euros 50000) ∧
    ∃ most, (Breach.abstention true).fine .intermediary true turnover = some (euros 30000, most) ∧ euros 5000000 ≤ most :=
  ⟨rfl, _, rfl, Nat.le_max_left _ _⟩

/-- An auditor of entities of public interest risks for one grave failure to report a least fine of 3 000 euros, a tenth of that of
    an accountant, though the greatest is higher. -/
theorem auditor_and_accountant :
    Breach.report.fine .publicInterestAuditor true none = some (euros 3000, euros 1000000) ∧
    Breach.report.fine .other true none = some (euros 30000, euros 300000) := by decide

/-- The turnover counts only above 50 million euros. -/
theorem turnover_threshold (t : NatCents) :
    euros 5000000 < greatestForIntermediary (some t) → euros 50000000 < t := by
  unfold greatestForIntermediary applyBpsFloor euros
  dsimp only [NatCents, Option.getD]
  omega

/-- Fines of art. 56(1) or 57(1) reduced for lesser gravity: from two thirds off to one third off, rounded to the cent.
    [DLGS:2007:231 art. 67] «A fronte di violazioni ritenute di minore gravita', in applicazione dei criteri di cui al comma 1, la
    sanzione amministrativa pecuniaria prevista dagli articoli 56 comma 1 e 57 comma 1 puo' essere ridotta da un terzo a due terzi» -/
def reducedForLesserGravity (fine : NatCents) : FineRange := (fine - fine * 2 / 3, fine - fine / 3)

theorem reduced_example : reducedForLesserGravity (euros 2000) = (66667, 133334) := by decide

/-- What may be ordered in place of a fine, when the breach is of little harm or danger; for chapters I and II of title II and for
    organization, not for reports; only by the supervisory authorities, so not to those whom they do not supervise. The statement is
    open only when the breach has ended; the order is not said to fall away then.
    [DLGS:2007:231 art. 62] «le autorita' di vigilanza di settore, in alternativa»
    [DLGS:2007:231 art. 62] «caratterizzate da scarsa offensivita' o pericolosita'»
    [DLGS:2007:231 art. 62] «in alternativa alla sanzione amministrativa pecuniaria, hanno il potere di: a) applicare all'ente
    responsabile la sanzione consistente nell'ordine di eliminare le infrazioni e di astenersi dal ripeterle»
    [DLGS:2007:231 art. 62] «qualora l'infrazione contestata sia cessata, applicare all'ente responsabile la sanzione consistente in
    una dichiarazione pubblica» -/
inductive Alternative where
  | orderToStop
  | publicStatement
  deriving DecidableEq, Repr

def alternatives (b : Breach) (who : Offender) (littleHarm ended : Bool) : List Alternative :=
  if littleHarm && who != .other && (b == .dueDiligence || b == .otherDueDiligence || b == .records || b == .organization) then
    [.orderToStop] ++ if ended then [.publicStatement] else []
  else []

/-! ## Reports: advantage, absorption, staff, notaries -/

/-- Greatest fine for an aggravated failure to report that brought an economic advantage, where the fine is that of art. 58(2)
    (`Breach.fine` for others than intermediaries and auditors under art. 62); `advantage`: `none` if it cannot be
    determined.
    [DLGS:2007:231 art. 58] «e' elevato fino al doppio dell'ammontare del vantaggio medesimo, qualora detto vantaggio sia determinato
    o determinabile e, comunque, non sia inferiore a 450.000 euro; b) e' elevato fino ad un milione di euro, qualora il predetto
    vantaggio non sia determinato o determinabile»
    Reading adopted: the 450 000 euros are the least advantage, the subject of the clause; the other reading, a least amount of the
    raised fine, would need another subject. -/
def greatestWithAdvantage (advantage : Option NatCents) : NatCents :=
  match advantage with
  | none => euros 1000000
  | some a => if euros 450000 ≤ a then 2 * a else euros 300000

/-- FINDING: with the reading adopted, one cent of advantage raises the greatest fine from 300 000 to 900 000 euros, and an advantage
    known to be small is treated better than one that nobody can determine. -/
theorem advantage_cliff :
    greatestWithAdvantage (some (euros 450000 - 1)) = euros 300000 ∧
    greatestWithAdvantage (some (euros 450000)) = euros 900000 ∧
    greatestWithAdvantage none = euros 1000000 := by decide

/-- Whether the fines for due diligence and records are absorbed by that for the missing report.
    [DLGS:2007:231 art. 58] «da cui derivi, come conseguenza immediata e diretta, l'inosservanza dell'obbligo di segnalazione di
    operazione sospetta, si applicano unicamente le sanzioni previste dal presente articolo» -/
def onlyReportFine (missingReportFollowsDirectly : Bool) : Bool := missingReportFollowsDirectly

/-- Whether a person of the staff is fined as the entity is, for a report that was omitted: those who have to report inside or to
    forward the report, at intermediaries, at trust companies of art. 3(3)(a) and at audit firms.
    [DLGS:2007:231 art. 58] «tenuto alla comunicazione o alla segnalazione, ai sensi dell'articolo 36, commi 2 e 6 nonche' ai soggetti
    tenuti alla comunicazione o alla segnalazione ai sensi dell'articolo 37, comma 3, responsabili in via esclusiva o concorrente con
    l'ente presso cui operano, dell'omessa segnalazione» -/
def staffFined (boundToReportInside responsible : Bool) : Bool := boundToReportInside && responsible

/-- Fine of a notary for a failure to report when the duties towards the notaries' data base were correctly met and its indications
    fit the case; `excluded`: grave violations committed with intent, repeated or systematic ones. `none`: the special rule does not
    apply, see `Breach.fine`.
    [DLGS:2007:231 art. 34-bis] «Fatte salve le violazioni gravi, commesse dolosamente, ovvero ripetute o sistematiche»
    [DLGS:2007:231 art. 34-bis] «comporta l'applicazione della sanzione amministrativa pecuniaria nella misura minima prevista
    dall'articolo 58, comma 1» -/
def notaryFine (dutiesMetAndIndicationsFit excluded : Bool) : Option FineRange :=
  if dutiesMetAndIndicationsFit && !excluded then some (euros 3000, euros 3000) else none

/-- For a single ordinary breach the rule gives a notary nothing: art. 58(1) has one fixed amount, and its minimum is that amount.
    It helps only where a breach would be grave without intent, or multiple. -/
theorem notary_rule_empty_for_ordinary_breach : notaryFine true false = Breach.report.fine .other false none := rfl

/-! ## Other fines -/

inductive OtherBreach where
  /-- Order of the UIF to suspend a suspicious operation not carried out (art. 58(6)). -/
  | suspensionIgnored
  /-- Member of a control body omits a communication of art. 46 (art. 59). -/
  | controlBodySilent
  /-- Data or information asked by the UIF not given; or an inspection of the Ministry refused or misled (art. 60). -/
  | uifOrInspectorsNotInformed
  /-- Correspondent account with a shell bank (art. 62(6), for art. 25(3)). -/
  | shellBankAccount
  /-- No central contact point (art. 62(1), for artt. 43(3) and 45-bis). -/
  | noContactPoint
  /-- An intermediary does not obey the order to remove the breaches and not to repeat them (art. 62(1), for art. 62(4)(a)). -/
  | orderIgnored
  /-- Agent or affiliate does not do what art. 44 orders (art. 61(1)). -/
  | agentDuties
  /-- Suspension of the agent's service not observed (art. 61(8)). -/
  | agentSuspensionIgnored
  deriving DecidableEq, Repr

/-- Fine; `aggravated` matters only for agents.
    [DLGS:2007:231 art. 58] «omettono di dare esecuzione al provvedimento di sospensione dell'operazione sospetta, disposto dalla UIF ai
    sensi dell'articolo 6, comma 4, lettera c), si applica la sanzione amministrativa pecuniaria da 5.000 euro a 50.000 euro»
    [DLGS:2007:231 art. 59] «da 5.000 euro a 30.000 euro»
    [DLGS:2007:231 art. 60] «si applica la sanzione amministrativa pecuniaria da 5.000 euro a 50.000 euro»
    [DLGS:2007:231 art. 60] «si rifiutino di esibire documenti o comunque rifiutino di fornire notizie o forniscano notizie errate od
    incomplete»
    [DLGS:2007:231 art. 61] «che non eseguono gli adempimenti di cui all'articolo 44, si applica la sanzione amministrativa pecuniaria
    da 1.000 euro a 10.000 euro»
    [DLGS:2007:231 art. 61] «sono raddoppiate nel minimo e nel massimo edittali»
    [DLGS:2007:231 art. 61] «L'inosservanza del provvedimento di sospensione e' punita con la sanzione amministrativa pecuniaria da
    10.000 euro a 30.000 euro»
    [DLGS:2007:231 art. 62] «nonche' dell'inosservanza dell'ordine di cui al comma 4, lettera a), si applica»
    [DLGS:2007:231 art. 62] «La medesima sanzione si applica nel caso di mancata istituzione del punto di contatto centrale»
    [DLGS:2007:231 art. 62] «La violazione della prescrizione di cui all'articolo 25, comma 3, e' punita con la sanzione amministrativa
    pecuniaria da 10.000 euro a 200.000 euro» -/
def OtherBreach.fine (b : OtherBreach) (aggravated : Bool) (turnover : Option NatCents) : FineRange :=
  match b with
  | .suspensionIgnored | .uifOrInspectorsNotInformed => (euros 5000, euros 50000)
  | .controlBodySilent => (euros 5000, euros 30000)
  | .shellBankAccount => (euros 10000, euros 200000)
  | .noContactPoint | .orderIgnored => (euros 30000, greatestForIntermediary turnover)
  | .agentDuties => if aggravated then (euros 2000, euros 20000) else (euros 1000, euros 10000)
  | .agentSuspensionIgnored => (euros 10000, euros 30000)

/-- Fine of an institution that does not make the communications on its agents of art. 45; `daysLate`: `none` if never made.
    [DLGS:2007:231 art. 61] «si applica la sanzione pecuniaria di 4.500 euro. In caso di violazioni gravi, ripetute o sistematiche
    ovvero plurime, la sanzione e' triplicata. Se la comunicazione avviene nei trenta giorni successivi alla scadenza dei termini
    prescritti, la sanzione amministrativa pecuniaria e' ridotta di un terzo» -/
def agentListFine (aggravated : Bool) (daysLate : Option Nat) : NatCents :=
  let fine := if aggravated then 3 * euros 4500 else euros 4500
  if daysLate = some 0 then 0 else if daysLate.any (· ≤ 30) then fine - fine / 3 else fine

theorem agent_list_example :
    agentListFine false (some 30) = euros 3000 ∧ agentListFine false (some 31) = euros 4500 ∧
    agentListFine true none = euros 13500 := by decide

/-! ## Persons who direct or control -/

/-- Fine of who directs, administers or controls and, failing in his tasks, made the violations possible or eased them, or weighed
    considerably on the exposure to risk; `advantage` of the author, if it can be determined.
    [DLGS:2007:231 art. 62] «Fermo quanto disposto dal comma 1, si applica la sanzione amministrativa pecuniaria da 10.000 euro a
    5.000.000 di euro ai soggetti titolari di funzioni di amministrazione, direzione e controllo dell'intermediario»
    [DLGS:2007:231 art. 62] «Qualora il vantaggio ottenuto dall'autore della violazione sia superiore a 5.000.000 di euro, la sanzione
    amministrativa pecuniaria e' elevata fino al doppio dell'ammontare del vantaggio ottenuto»
    [DLGS:2007:231 art. 62] «La medesima sanzione si applica ai soggetti titolari di funzioni di amministrazione, direzione e controllo
    dell'ente» (auditors). `none`: for others these articles set no such fine. -/
def directorFine (firm : Offender) (advantage : Option NatCents) : Option FineRange :=
  match firm with
  | .intermediary => some (euros 10000, match advantage with
      | some a => if euros 5000000 < a then 2 * a else euros 5000000
      | none => euros 5000000)
  | .publicInterestAuditor => some (euros 3000, euros 1000000)
  | _ => none

/-- Months for which the authority may also bar such a person from the office, for intermediaries and those auditors.
    [DLGS:2007:231 art. 62] «per un periodo non inferiore a sei mesi e non superiore a tre anni» -/
def barMonths : Nat × Nat := (6, 36)

end ItalianLaw.Business.AntiLaunderingPenalties
