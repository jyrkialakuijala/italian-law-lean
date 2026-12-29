import ItalianLaw.Core.Money
import ItalianLaw.Core.OpenTexture

/-!
# Protection of persons who report breaches

D.Lgs. 10 March 2023, n. 24, artt. 16 to 22 (with artt. 2, 3 and 24): who is protected and when protection is lost, which acts are
retaliation, who proves it, what is void, waivers, freedom from liability, fines. The channels are in
Labour/Whistleblowing.lean.

Breach, nullity and fine are kept apart: art. 19 makes acts of retaliation void, art. 21 fines some breaches. The general
rules on dismissal are in Labour/Dismissal.lean. Waivers follow art. 22 and not the general six months of art. 2113 of the Civil Code
(Labour/Contracts.lean, Labour/Trial.lean).

    COVERS DLGS:2023:24 16-23, 25
    LEFT OUT DLGS:2023:24 2, 3, 24: only the definition of retaliation, the persons close to the reporter and the void dismissal are used
    LEFT OUT DLGS:2023:24 1: only the secrets of paragraph 3 are used
    LEFT OUT DLGS:2023:24 18: list of bodies that support reporters free of charge, and requests of courts to ANAC
    LEFT OUT DLGS:2023:24 19: how ANAC and the inspectorates work together, and the measures a court may take
    LEFT OUT DLGS:2023:24 23, 25: repeals and public finance
-/

namespace ItalianLaw.Labour.WhistleblowerProtection

open ItalianLaw.Core

/-! ## Protection of the reporter -/

structure Conduct where
  /-- When reporting he had good reason to believe the information true and within the decree. -/
  goodReason : Bool
  /-- The report or the disclosure followed the rules on channels and conditions (artt. 4 to 8, 15); a report to a body of the
      European Union, the conditions of art. 6. -/
  byTheRules : Bool
  anonymous : Bool
  /-- Identified afterwards, and hit by retaliation. -/
  laterIdentified : Bool
  /-- Found, even in first instance, criminally liable for defamation or calumny, or for the same offences committed with the
      complaint. -/
  convicted : Bool
  /-- Found liable in civil law on the same ground, even in first instance, and the degree of fault. -/
  civillyLiable : Fault
  /-- A complaint to the judicial authority or the Court of Auditors, not a report or a disclosure to the public. -/
  complaint : Bool
  deriving DecidableEq, Repr

/-- Whether art. 16(3) takes the protection away. [DLGS:2023:24 art. 16] «Salvo quanto previsto dall'articolo 20, quando e' accertata,
    anche con sentenza di primo grado, la responsabilita' penale della persona segnalante per i reati di diffamazione o di calunnia
    […] ovvero la sua responsabilita' civile, per lo stesso titolo, nei casi di dolo o colpa grave, le tutele di cui al presente
    capo non sono garantite e alla persona segnalante o denunciante e' irrogata una sanzione disciplinare.» -/
def Conduct.protectionLost (c : Conduct) : Bool := c.convicted || c.civillyLiable.atLeastGross

/-- [DLGS:2023:24 art. 16] «al momento della segnalazione o della denuncia all'autorita' giudiziaria o contabile o della divulgazione
    pubblica, la persona segnalante o denunciante aveva fondato motivo di ritenere che le informazioni sulle violazioni segnalate,
    divulgate pubblicamente o denunciate fossero vere e rientrassero nell'ambito oggettivo di cui all'articolo 1», «la segnalazione o
    divulgazione pubblica e' stata effettuata sulla base di quanto previsto dal capo II», «anche nei casi di segnalazione o denuncia
    all'autorita' giudiziaria o contabile o divulgazione pubblica anonime, se la persona segnalante e' stata successivamente
    identificata e ha subito ritorsioni». The motives have no place here: «I motivi che hanno indotto la persona a segnalare o
    denunciare o divulgare pubblicamente sono irrilevanti ai fini della sua protezione.» The second condition names only the report and
    the disclosure, so a complaint to the judicial authority needs no channel and no report before it. -/
def Conduct.isProtected (c : Conduct) : Bool :=
  c.goodReason && (c.complaint || c.byTheRules) && (!c.anonymous || c.laterIdentified) && !c.protectionLost

/-- A complaint to the judicial authority is protected without any report through a channel. -/
theorem complaint_needs_no_channel (c : Conduct) (hc : c.complaint = true) (hg : c.goodReason = true) (ha : c.anonymous = false)
    (hl : c.protectionLost = false) : c.isProtected = true := by
  simp [Conduct.isProtected, hc, hg, ha, hl]

/-- A report that merely proves unfounded stays protected; the disciplinary sanction of art. 16(3) needs a finding of liability, in civil
    law with gross negligence at least. -/
theorem unfounded_report_stays_protected :
    (Conduct.mk true true false false false .slight false).isProtected = true ∧
    (Conduct.mk true true false false false .gross false).isProtected = false := by decide

/-- Relation of the person who suffers the act to the report. -/
inductive Victim where
  | reporter
  | facilitator
  /-- Same workplace, stable bond of affection or kinship of this degree. -/
  | bondOrKin (degree : Nat)
  /-- Same workplace and a habitual, current relation. -/
  | colleague
  /-- An entity that he owns, for which he works, or that operates in the same work context. -/
  | relatedEntity
  /-- None of these, such as a relative who works elsewhere. -/
  | stranger
  deriving DecidableEq, Repr

/-- Who may suffer no retaliation. [DLGS:2023:24 art. 3] «ai facilitatori», «legate ad essi da uno stabile legame affettivo o di
    parentela entro il quarto grado», «che hanno con detta persona un rapporto abituale e corrente», «agli enti di proprieta' della
    persona segnalante […] o per i quali le stesse persone lavorano, nonche' agli enti che operano nel medesimo contesto lavorativo»
    [DLGS:2023:24 art. 17] «Gli enti o le persone di cui all'articolo 3 non possono subire alcuna ritorsione.»
    A bond of affection has degree 0. -/
def Victim.covered : Victim → Bool
  | .bondOrKin d => decide (d ≤ 4)
  | .stranger => false
  | _ => true

/-- Acts that are retaliation if done because of the report. [DLGS:2023:24 art. 17] «il licenziamento, la sospensione o misure
    equivalenti», «la retrocessione di grado o la mancata promozione», «il mutamento di funzioni, il cambiamento del luogo di lavoro, la
    riduzione dello stipendio, la modifica dell'orario di lavoro», «la sospensione della formazione o qualsiasi restrizione
    dell'accesso alla stessa», «le note di merito negative o le referenze negative», «l'adozione di misure disciplinari o di altra
    sanzione, anche pecuniaria», «la coercizione, l'intimidazione, le molestie o l'ostracismo», «la discriminazione o comunque il
    trattamento sfavorevole», «la mancata conversione di un contratto di lavoro a termine in un contratto di lavoro a tempo
    indeterminato, laddove il lavoratore avesse una legittima aspettativa a detta conversione», «il mancato rinnovo o la risoluzione
    anticipata di un contratto di lavoro a termine», «i danni, anche alla reputazione della persona, in particolare sui social
    media, o i pregiudizi economici o finanziari», «l'inserimento in elenchi impropri», «la conclusione anticipata o l'annullamento
    del contratto di fornitura di beni o servizi», «l'annullamento di una licenza o di un permesso», «la richiesta di sottoposizione
    ad accertamenti psichiatrici o medici». The list gives «talune fattispecie», so `another` act may be retaliation as well. -/
inductive Act where
  | dismissalOrSuspension | demotionOrNoPromotion | changeOfDutiesPlacePayOrHours | trainingRestricted | badReferences
  | disciplinarySanction | harassment | discrimination | noConversionDespiteExpectation | fixedTermNotRenewed | harmToReputationOrIncome
  | blacklisting | supplyContractEnded | licenceCancelled | medicalExamination | another
  deriving DecidableEq, Repr

/-- Whether an act against a covered person is retaliation. [DLGS:2023:24 art. 2] «qualsiasi comportamento, atto od omissione, anche solo
    tentato o minacciato, posto in essere in ragione della segnalazione, della denuncia all'autorita' giudiziaria o contabile o della
    divulgazione pubblica e che provoca o puo' provocare alla persona segnalante o alla persona che ha sporto la denuncia, in via
    diretta o indiretta, un danno ingiusto». The kind of act does not matter, nor whether it was carried out. The harm is that of the
    reporter, which may also be indirect: by an act against someone else. -/
def isRetaliation (_act : Act) (_carriedOut : Bool) (becauseOfReport unjustHarmPossible : Bool) : Bool :=
  becauseOfReport && unjustHarmPossible

/-- Who has to prove why an act was done, in court, before an authority or in a dispute out of court.
    [DLGS:2023:24 art. 17] «nei confronti delle persone di cui all'articolo 3, commi 1, 2, 3 e 4, si presume che gli stessi siano stati
    posti in essere a causa della segnalazione, della divulgazione pubblica o della denuncia all'autorita' giudiziaria o contabile.
    L'onere di provare che tali condotte o atti sono motivati da ragioni estranee […] e' a carico di colui che li ha posti in
    essere.»
    [DLGS:2023:24 art. 3] «Fermo quanto previsto nell'articolo 17, commi 2 e 3, le misure di protezione di cui al capo III, si applicano
    anche» to the others. Reading adopted: the presumption is the reporter's alone, since art. 17 does not name
    paragraph 5; the other reading would take the measures of protection to include it. -/
def presumedRetaliation : Victim → Bool
  | .reporter => true
  | _ => false

/-- What follows for the act, for a protected reporter or a person close to him. `retaliation`: whether the act was
    retaliation; `denied` stands for proved reasons that have nothing to do with the report.
    [DLGS:2023:24 art. 19] «Gli atti assunti in violazione dell'articolo 17 sono nulli.» `some true`: the act is void.
    `none` for retaliation through someone whom art. 3 does not name: he is not protected himself, but the reporter, who may suffer
    no retaliation, may be harmed [DLGS:2023:24 art. 2] «in via diretta o indiretta». -/
def actVoid (v : Victim) (retaliation : Finding) : Option Bool :=
  match retaliation with
    | .established => if v.covered then some true else none
    | .denied => some false
    | .unassessed => if presumedRetaliation v then some true else none

/-- With nothing proved, the act against the reporter falls; the same act against his colleague is undecided. -/
theorem burden_of_proof : actVoid .reporter .unassessed = some true ∧ actVoid .colleague .unassessed = none ∧
    Victim.colleague.covered = true := by decide

/-- Whether harm is presumed to be a consequence of the report in a claim for damages. The presumption is for [DLGS:2023:24 art. 17]
    «persone di cui all'articolo 3, commi 1, 2, 3 e 4», not for those near the reporter, who have to prove the link (see
    `presumedRetaliation`).
    [DLGS:2023:24 art. 17] «se tali persone dimostrano di aver effettuato, ai sensi del presente decreto, una segnalazione, una
    divulgazione pubblica o una denuncia all'autorita' giudiziaria o contabile e di aver subito un danno, si presume, salvo prova
    contraria, che il danno sia conseguenza di tale segnalazione» -/
def harmAttributed (v : Victim) (reportProved harmProved contraryProved : Bool) : Bool :=
  presumedRetaliation v && reportProved && harmProved && !contraryProved

/-- Whether someone may tell ANAC of retaliation that he believes he has suffered; a procedure may not forbid it.
    [DLGS:2023:24 art. 19] «Gli enti e le persone di cui all'articolo 3 possono comunicare all'ANAC le ritorsioni che ritengono di avere
    subito.» -/
def mayTellAnac (v : Victim) : Bool := v.covered

/-- A protected person dismissed because of the report is reinstated. [DLGS:2023:24 art. 19] «Le persone di cui all'articolo 3 che siano state
    licenziate a causa della segnalazione, della divulgazione pubblica o della denuncia all'autorita' giudiziaria o contabile hanno
    diritto a essere reintegrate nel posto di lavoro»
    [DLGS:2023:24 art. 24] «Il licenziamento determinato da ragioni di credo politico o fede religiosa, dall'appartenenza a un
    sindacato, dalla partecipazione ad attivita' sindacali o conseguente all'esercizio di un diritto ovvero alla segnalazione, alla
    denuncia all'autorita' giudiziaria o contabile o alla divulgazione pubblica […] e' nullo.» -/
def reinstated (v : Victim) (dismissedBecauseOfReport : Bool) : Bool := v.covered && dismissedBecauseOfReport

/-- Whether revealing secret, copyright or personal data, or harming a reputation, goes unpunished and without liability.
    [DLGS:2023:24 art. 20] «quando, al momento della rivelazione o diffusione, vi fossero fondati motivi per ritenere che la rivelazione
    o diffusione delle stesse informazioni fosse necessaria per svelare la violazione e la segnalazione, la divulgazione pubblica o la
    denuncia all'autorita' giudiziaria o contabile e' stata effettuata ai sensi dell'articolo 16», «e' esclusa altresi' ogni
    ulteriore responsabilita', anche di natura civile o amministrativa», but not for the secrets of art. 1(3): «coperte dall'obbligo di
    segreto, diverso da quello di cui all'articolo 1, comma 3»: [DLGS:2023:24 art. 1] «informazioni classificate», «segreto
    professionale forense e medico», «segretezza delle deliberazioni degli organi giurisdizionali». For other secrets a clause of
    confidentiality is therefore no defence against a report by the rules.
    `some false`: this article does not exclude liability. `none`: the reporter had good reasons to think the disclosure necessary, but
    it was not strictly so; paragraph 1 looks at the reasons, while by paragraph 4 [DLGS:2023:24 art. 20] «In ogni caso» liability stays
    for acts «che non sono strettamente necessari a rivelare la violazione». -/
def disclosureFree (secretOfArt1 thoughtNecessary underArt16 strictlyNecessary : Bool) : Option Bool :=
  if secretOfArt1 || !thoughtNecessary || !underArt16 then some false
  else if strictlyNecessary then some true else none

/-- How the information was obtained. [DLGS:2023:24 art. 20] «Salvo che il fatto costituisca reato, l'ente o la persona di cui
    all'articolo 3 non incorre in alcuna responsabilita', anche di natura civile o amministrativa, per l'acquisizione delle
    informazioni sulle violazioni o per l'accesso alle stesse.»; but «non e' esclusa per i comportamenti, gli atti o le omissioni non
    collegati alla segnalazione, alla denuncia all'autorita' giudiziaria o contabile o alla divulgazione pubblica o che non sono
    strettamente necessari a rivelare la violazione». -/
def acquisitionFree (crime linkedAndNecessary : Bool) : Bool := !crime && linkedAndNecessary

/-- Waiver of the rights of the decree, or settlement on them, wholly or in part.
    [DLGS:2023:24 art. 22] «Le rinunce e le transazioni, integrali o parziali, che hanno per oggetto i diritti e le tutele previsti dal
    presente decreto non sono valide, salvo che siano effettuate nelle forme e nei modi di cui all'articolo 2113, quarto comma, del
    codice civile.» That paragraph: [RD:1942:262 art. 2113] «Le disposizioni del presente
    articolo non si applicano alla conciliazione intervenuta». -/
def waiverValid (conciliationOfArt2113 : Bool) : Bool := conciliationOfArt2113

/-! ## Fines -/

inductive Offence where
  | retaliation
  /-- The report was hindered, or somebody tried to. -/
  | reportHindered
  | confidentialityBroken
  | noChannel
  | noProcedures
  /-- The procedures are not as artt. 4 and 5 want them. -/
  | proceduresNotCompliant
  | reportsNotExamined
  /-- The reporter in the case of art. 16(3). `convicted`: also in first instance, for defamation or calumny. -/
  | reporterLiable (convicted : Bool)
  deriving DecidableEq, Repr

/-- Fine of ANAC on the person responsible, least and greatest, in cents; `none`: no fine.
    [DLGS:2023:24 art. 21] «da 10.000 a 50.000 euro quando accerta che sono state commesse ritorsioni o quando accerta che la segnalazione
    e' stata ostacolata o che si e' tentato di ostacolarla o che e' stato violato l'obbligo di riservatezza di cui all'articolo 12»,
    «da 10.000 a 50.000 euro quando accerta che non sono stati istituiti canali di segnalazione, che non sono state adottate procedure
    per l'effettuazione e la gestione delle segnalazioni ovvero che l'adozione di tali procedure non e' conforme a quelle di cui agli
    articoli 4 e 5, nonche' quando accerta che non e' stata svolta l'attivita' di verifica e analisi delle segnalazioni ricevute»,
    «da 500 a 2.500 euro, nel caso di cui all'articolo 16, comma 3, salvo che la persona segnalante sia stata condannata, anche in
    primo grado, per i reati di diffamazione o di calunnia». Other liability stays: «Fermi restando gli altri profili di
    responsabilita'». -/
def fine : Offence → Option (NatCents × NatCents)
  | .reporterLiable convicted => if convicted then none else some (euros 500, euros 2500)
  | _ => some (euros 10000, euros 50000)

/-- The fine on a reporter is left for liability in civil law with intent or gross negligence. -/
theorem fine_on_reporter (c : Conduct) (h : c.protectionLost = true) :
    (fine (.reporterLiable c.convicted)).isSome = true → c.civillyLiable.atLeastGross = true := by
  cases hc : c.convicted <;> simp_all [fine, Conduct.protectionLost]

/-- An organisation of number 3) of art. 2(1)(q) (`Whistleblowing.Organisation.onlyModel`) must also provide for sanctions.
    [DLGS:2023:24 art. 21] «prevedono nel sistema disciplinare adottato ai sensi dell'articolo 6, comma 2, lettera e), del decreto n. 231
    del 2001, sanzioni nei confronti di coloro che accertano essere responsabili degli illeciti di cui al comma 1» -/
def disciplinarySystemCompliant (number3 sanctionsProvided : Bool) : Bool := !number3 || sanctionsProvided

end ItalianLaw.Labour.WhistleblowerProtection
