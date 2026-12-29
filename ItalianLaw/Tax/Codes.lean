import ItalianLaw.Core.Time

/-!
# The tax codes: which act governs a day or a tax period

Between 2024 and 2026 seven *testi unici* rewrote Italian tax law under art. 21 L. 111/2023. They have
been in force since their publication, but all of them *apply* only from 1 January 2027; until then the
old acts (D.P.R. 917/1986, D.P.R. 633/1972, D.Lgs. 346/1990, D.Lgs. 471 and 472/1997, D.Lgs. 74/2000
and others) govern. The seventh code, on assessment, does not fit: it repeals the old acts from its entry
into force and not from its application (`assessment_gap`). The tax modules quote the new codes, because the
old articles expire on 31 December 2026; where a module says that a rule also holds for 2026, the old article
was compared with the new one and has the same figures. The concordance used is `concordance` below.

LEFT OUT DLGS:2024:173 14, 101: art. 14 is quoted for its heading only (see `Penalties`); art. 101 par. 3 on references as in `resolve`
LEFT OUT DLGS:2024:174 99: par. 2 on references, as in `resolve`
LEFT OUT DLGS:2025:33 241: par. 2 on references, as in `resolve`
LEFT OUT DLGS:2025:123 133, 204: art. 133 is quoted for its heading only; art. 204 par. 2 on references, as in `resolve`
LEFT OUT DLGS:2026:10 34, 170: art. 34 is quoted for its heading only; art. 170 par. 3 on references, as in `resolve`
LEFT OUT DLGS:2026:141 367: par. 3 on references, as in `resolve`
LEFT OUT L:2000:212 3: the ban on retroactive tax rules and presumptions
LEFT OUT DLGS:2026:117 7, 85, 93: exceptions to the autonomy of each tax period (credits and losses carried over, separate taxation); art. 93 is quoted for its heading only
-/

namespace ItalianLaw.Tax.Codes

open ItalianLaw.Core

/-- The seven fields of the recodification. The code of tax justice (D.Lgs. 175/2024) is not covered. -/
inductive Field where
  | penalties | minorTaxes | collection | registrationAndGifts | valueAddedTax | income | assessment
  deriving DecidableEq, Repr

def Field.all : List Field :=
  [.penalties, .minorTaxes, .collection, .registrationAndGifts, .valueAddedTax, .income, .assessment]

theorem Field.mem_all (f : Field) : f ∈ Field.all := by cases f <;> decide

/-- The new code of the field, as `KIND:YEAR:NUMBER`. -/
def Field.newCode : Field → String
  | .penalties => "DLGS:2024:173"
  | .minorTaxes => "DLGS:2024:174"
  | .collection => "DLGS:2025:33"
  | .registrationAndGifts => "DLGS:2025:123"
  | .valueAddedTax => "DLGS:2026:10"
  | .income => "DLGS:2026:117"
  | .assessment => "DLGS:2026:141"

/-- The main act that the new code replaces; the lists of repeals are much longer. -/
def Field.oldAct : Field → String
  | .penalties => "DLGS:1997:472"
  | .minorTaxes => "DPR:1972:641"
  | .collection => "DPR:1973:602"
  | .registrationAndGifts => "DPR:1986:131"
  | .valueAddedTax => "DPR:1972:633"
  | .income => "DPR:1986:917"
  | .assessment => "DPR:1973:600"

/-- First day on which the approving decree was in force, from the date of the official text. -/
def Field.inForceSince : Field → Date
  | .penalties => ⟨2024, 11, 29⟩
  | .minorTaxes => ⟨2024, 11, 29⟩
  | .collection => ⟨2025, 3, 27⟩
  | .registrationAndGifts => ⟨2025, 8, 13⟩
  | .valueAddedTax => ⟨2026, 1, 31⟩
  | .income => ⟨2026, 7, 4⟩
  | .assessment => ⟨2026, 8, 7⟩

/-- First day of application of each code.
    [DLGS:2024:173 art. 102] «Le disposizioni del presente testo unico si applicano a decorrere dal 1° gennaio 2027.»
    [DLGS:2024:174 art. 100] «Le disposizioni del presente testo unico si applicano a decorrere dal 1° gennaio 2027.»
    [DLGS:2025:33 art. 243] «Le disposizioni del presente testo unico si applicano a decorrere dal 1° gennaio 2027.»
    [DLGS:2025:123 art. 205] «Le disposizioni del presente testo unico si applicano a decorrere dal 1° gennaio 2027.»
    [DLGS:2026:10 art. 171] «Le disposizioni del presente testo unico si applicano a decorrere dal 1° gennaio 2027.»
    [DLGS:2026:117 art. 377] «Le disposizioni del presente testo unico si applicano a decorrere dal 1° gennaio 2027.»
    [DLGS:2026:141 art. 368] «Le disposizioni del presente testo unico si applicano a decorrere dal 1° gennaio 2027.» -/
def Field.appliesFrom : Field → Date
  | .penalties | .minorTaxes | .collection | .registrationAndGifts | .valueAddedTax | .income
  | .assessment => ⟨2027, 1, 1⟩

/-- First day on which the old acts are repealed. Six codes tie it to their own date of application, the
    code on assessment to its entry into force.
    [DLGS:2024:173 art. 101] «A decorrere dalla data indicata all'articolo 102 sono abrogate le seguenti disposizioni»
    [DLGS:2024:174 art. 99] «Dalla data di cui all'articolo 100 sono abrogate le seguenti disposizioni»
    [DLGS:2025:33 art. 241] «A decorrere dalla data di cui all'articolo 243 sono abrogate le seguenti disposizioni»
    [DLGS:2025:123 art. 204] «A decorrere dalla data di cui all'articolo 205 sono abrogate le seguenti disposizioni»
    [DLGS:2026:10 art. 170] «A decorrere dalla data indicata dall'articolo 171, sono abrogate le seguenti disposizioni»
    [DLGS:2026:117 art. 376] «Dalla data di cui all'articolo 377 sono abrogate le seguenti disposizioni»
    [DLGS:2026:141 art. 367] «Alla data di entrata in vigore del presente testo unico sono abrogate le seguenti disposizioni» -/
def Field.oldRepealedFrom : Field → Date
  | .assessment => Field.assessment.inForceSince
  | f => f.appliesFrom

/-- The act that governs a day, as a dated rule: the old one until the new code applies. For the
    assessment this sets aside the early repeal of `assessment_gap`, as Normattiva does, which gives the
    articles of D.P.R. 600/1973 as in force to 31 December 2026. -/
def Field.versions (f : Field) : Versioned String where
  baseline := ⟨⟨1970, 1, 1⟩, f.oldAct, f.oldAct⟩
  amendments := [⟨f.appliesFrom, f.newCode, f.newCode⟩]

def Field.governing (f : Field) (d : Date) : String := ((f.versions).evalOn d).rule

/-- All of 2026 is governed by the old acts; for the assessment see the reservation at `Field.versions`. -/
theorem old_act_governs_before_2027 (f : Field) (d : Date) (h : d < ⟨2027, 1, 1⟩) :
    f.governing d = f.oldAct := by
  have : f.appliesFrom = ⟨2027, 1, 1⟩ := by cases f <;> rfl
  unfold Field.governing Field.versions
  rw [Versioned.evalOn_before_amendment _ _ _ (by simpa [this] using h)]

theorem new_code_governs_from_2027 (f : Field) (d : Date) (h : (⟨2027, 1, 1⟩ : Date) ≤ d) :
    f.governing d = f.newCode := by
  have : f.appliesFrom = ⟨2027, 1, 1⟩ := by cases f <;> rfl
  unfold Field.governing Field.versions
  rw [Versioned.evalOn_from_amendment _ _ _ (by simpa [this] using h)]

/-- In six fields there is no day without a law and no day with two: the old act is alive exactly while the new
    code does not yet apply, because the repeal is tied to the date of application. -/
theorem no_gap_no_overlap (f : Field) (d : Date) (h : f ≠ .assessment) :
    (d < f.oldRepealedFrom ∧ ¬ f.appliesFrom ≤ d) ∨ (¬ d < f.oldRepealedFrom ∧ f.appliesFrom ≤ d) := by
  have e : f.oldRepealedFrom = f.appliesFrom := by cases f <;> first | rfl | exact absurd rfl h
  rw [e]
  show (d.toEpochDays < f.appliesFrom.toEpochDays ∧ ¬ f.appliesFrom.toEpochDays ≤ d.toEpochDays) ∨
    (¬ d.toEpochDays < f.appliesFrom.toEpochDays ∧ f.appliesFrom.toEpochDays ≤ d.toEpochDays)
  omega

/-- FINDING: art. 367 D.Lgs. 141/2026 repeals the old rules on assessment, among them most of D.P.R. 600/1973,
    on the day on which the code enters into force, 7 August 2026, while art. 368 applies the code only from
    1 January 2027. By the letter the days between have neither. The six other codes avoid this by tying the
    repeal to the application. -/
theorem assessment_gap (d : Date) :
    (¬ d < Field.assessment.oldRepealedFrom ∧ ¬ Field.assessment.appliesFrom ≤ d) ↔
      (⟨2026, 8, 7⟩ : Date) ≤ d ∧ d < ⟨2027, 1, 1⟩ :=
  and_congr Int.not_lt Int.not_le

/-- In force and yet inapplicable: every code spent months or years as law that governed nothing. On the
    day of this writing, 28 December 2026, all seven are in that state. -/
theorem in_force_but_not_applied (f : Field) :
    f.inForceSince ≤ ⟨2026, 12, 28⟩ ∧ f.governing ⟨2026, 12, 28⟩ = f.oldAct := by
  cases f <;> decide

/-- The code of penalties was postponed at the last moment: the wording of its art. 102 that names 2027
    is in force since 31 December 2025. Normattiva still lists almost all of D.Lgs. 472/1997 and
    D.Lgs. 74/2000 as expired on that day, although the postponed art. 101 repeals them only from 2027.
    If the repeal had stood at `d₀`, the old acts would be dead for the days between. -/
def penaltiesOldActAlive (repealedFrom d : Date) : Bool := decide (d < repealedFrom)

theorem postponement_keeps_old_penalties_alive :
    penaltiesOldActAlive (Field.penalties.oldRepealedFrom) ⟨2026, 6, 30⟩ = true ∧
    penaltiesOldActAlive ⟨2026, 1, 1⟩ ⟨2026, 6, 30⟩ = false := by decide

/-! ## Tax periods -/

/-- A tax period: a calendar year for individuals, the financial year for companies.
    [DLGS:2026:117 art. 7] «L'imposta e' dovuta per anni solari, a ciascuno dei quali corrisponde un'obbligazione tributaria autonoma»
    [DLGS:2026:117 art. 85] «Il periodo di imposta e' costituito dall'esercizio o periodo di gestione della societa' o dell'ente» -/
structure TaxPeriod where
  first : Date
  last : Date
  deriving DecidableEq, Repr

def calendarYear (y : Int) : TaxPeriod := ⟨⟨y, 1, 1⟩, ⟨y, 12, 31⟩⟩

def TaxPeriod.straddles (p : TaxPeriod) (d : Date) : Prop := p.first < d ∧ d ≤ p.last

instance (p : TaxPeriod) (d : Date) : Decidable (p.straddles d) := inferInstanceAs (Decidable (_ ∧ _))

/-- Two readings of "apply from 1 January 2027" for a tax owed by period: the code in force on the
    first day of the period, or on the last. -/
def codeByFirstDay (p : TaxPeriod) : String := Field.income.governing p.first
def codeByLastDay (p : TaxPeriod) : String := Field.income.governing p.last

/-- The readings agree exactly when the period does not straddle 1 January 2027. -/
theorem readings_agree_iff (p : TaxPeriod) (h : p.first ≤ p.last) :
    codeByFirstDay p = codeByLastDay p ↔ ¬ p.straddles ⟨2027, 1, 1⟩ := by
  have key : ∀ d : Date, Field.income.governing d =
      if (⟨2027, 1, 1⟩ : Date) ≤ d then "DLGS:2026:117" else "DPR:1986:917" := by
    intro d
    split
    · next k => exact new_code_governs_from_2027 _ _ k
    · next k =>
        refine old_act_governs_before_2027 _ _ ?_
        exact Int.lt_of_not_ge k
  have h' : p.first.toEpochDays ≤ p.last.toEpochDays := h
  unfold codeByFirstDay codeByLastDay TaxPeriod.straddles
  rw [key, key]
  by_cases a : (⟨2027, 1, 1⟩ : Date) ≤ p.first
  · have a' : (⟨2027, 1, 1⟩ : Date).toEpochDays ≤ p.first.toEpochDays := a
    have b : (⟨2027, 1, 1⟩ : Date) ≤ p.last := Int.le_trans a' h'
    have c : ¬ p.first < (⟨2027, 1, 1⟩ : Date) := Int.not_lt.mpr a'
    simp [a, b, c]
  · have c : p.first < (⟨2027, 1, 1⟩ : Date) := Int.lt_of_not_ge a
    by_cases b : (⟨2027, 1, 1⟩ : Date) ≤ p.last <;> simp [a, b, c]

/-- Individuals never meet the problem: 2026 is wholly under the old code and 2027 wholly under the new. -/
theorem calendar_years_are_clean :
    ¬ (calendarYear 2026).straddles ⟨2027, 1, 1⟩ ∧ ¬ (calendarYear 2027).straddles ⟨2027, 1, 1⟩ ∧
    codeByLastDay (calendarYear 2026) = "DPR:1986:917" ∧
    codeByFirstDay (calendarYear 2027) = "DLGS:2026:117" := by decide

/-- FINDING: art. 377 D.Lgs. 117/2026 fixes a day, not a tax period, while the company tax is owed by
    periods that need not be calendar years. For a financial year from July 2026 to June 2027 the two
    readings name different codes, and neither art. 376 nor art. 377 has a transitional rule. The statute of
    the taxpayer favours the first day, for changes of periodic taxes:
    [L:2000:212 art. 3] «le modifiche introdotte si applicano solo a partire dal periodo d'imposta successivo a quello in corso alla data di entrata in vigore delle disposizioni che le prevedono»
    The words look to the entry into force and not to a later day of application, so they do not settle it. The
    figures used in `CorporateTax` are the same in both codes. -/
theorem straddling_year_has_two_answers :
    let p : TaxPeriod := ⟨⟨2026, 7, 1⟩, ⟨2027, 6, 30⟩⟩
    codeByFirstDay p = "DPR:1986:917" ∧ codeByLastDay p = "DLGS:2026:117" := by decide

/-! ## Concordance -/

/-- An old article and the one that replaces it. -/
structure Entry where
  oldAct : String
  oldArticle : String
  newAct : String
  newArticle : String
  deriving DecidableEq, Repr

private def tuir (o n : String) : Entry := ⟨"DPR:1986:917", o, "DLGS:2026:117", n⟩
private def vat (o n : String) : Entry := ⟨"DPR:1972:633", o, "DLGS:2026:10", n⟩
private def gift (o n : String) : Entry := ⟨"DLGS:1990:346", o, "DLGS:2025:123", n⟩
private def pen (a o n : String) : Entry := ⟨a, o, "DLGS:2024:173", n⟩

/-- The correspondences used by the tax modules, read from the headings of the new articles, for example
    [DLGS:2026:117 art. 93] «Riporto delle perdite (articolo 84 decreto del Presidente della Repubblica 22 dicembre 1986, n.917)»
    [DLGS:2026:10 art. 34] «Aliquote dell'imposta (articolo 16 decreto del Presidente della Repubblica 26 ottobre 1972, n. 633;»
    [DLGS:2025:123 art. 133] «Determinazione dell'imposta (articolo 56 decreto legislativo 31 ottobre 1990, n. 346)»
    [DLGS:2024:173 art. 14] «Ravvedimento (articolo 13 del decreto legislativo n. 472 del 1997)» -/
def concordance : List Entry :=
  [tuir "7" "7", tuir "11" "11", tuir "12" "12", tuir "13" "13", tuir "15" "14", tuir "16-ter" "18",
   tuir "76" "85", tuir "77" "86", tuir "84" "93", tuir "87" "96", tuir "89" "98", tuir "96" "105",
   vat "13" "27", vat "15" "29", vat "16" "34", vat "19" "56", vat "19-bis" "57", vat "19-bis2" "59",
   gift "1" "87", gift "3" "89", gift "7" "93", gift "25" "110", gift "31" "116", gift "37" "120",
   gift "56" "133", gift "57" "134",
   pen "DLGS:1997:472" "3" "2", pen "DLGS:1997:472" "7" "7", pen "DLGS:1997:472" "12" "13",
   pen "DLGS:1997:472" "13" "14", pen "DLGS:1997:471" "1" "27", pen "DLGS:1997:471" "13" "38",
   pen "DLGS:1990:346" "50" "47",
   pen "DLGS:2000:74" "2" "74", pen "DLGS:2000:74" "3" "75", pen "DLGS:2000:74" "4" "76",
   pen "DLGS:2000:74" "5" "77", pen "DLGS:2000:74" "10-bis" "82", pen "DLGS:2000:74" "10-ter" "83",
   pen "DLGS:2000:74" "10-quater" "84"]

/-- Where a reference to an old article points from 2027.
    [DLGS:2026:117 art. 376] «quando leggi, regolamenti, decreti, o altre norme o provvedimenti, fanno riferimento a disposizioni espressamente abrogate dal comma 1, il riferimento si intende alle corrispondenti disposizioni del presente testo unico, come riportate da ciascun articolo»
    The rule holds «Salvo che sia diversamente previsto dal presente testo unico e fuori dei casi di abrogazione per incompatibilita'».
    `none`: the article is not in the list used here. -/
def resolve (act article : String) (d : Date) : Option (String × String) :=
  if d < ⟨2027, 1, 1⟩ then some (act, article)
  else (concordance.find? fun e => e.oldAct == act && e.oldArticle == article).map
    fun e => (e.newAct, e.newArticle)

/-- The concordance is a one-to-one correspondence: no old article is listed twice, no new one either. -/
theorem concordance_one_to_one :
    (concordance.map fun e => (e.oldAct, e.oldArticle)).Nodup ∧
    (concordance.map fun e => (e.newAct, e.newArticle)).Nodup := by decide

/-- A reference kept in the old numbering changes its meaning overnight: "art. 84" of the income tax code
    is the loss carry-forward until 31 December 2026, and that rule is art. 93 afterwards. -/
theorem article_84_moves :
    resolve "DPR:1986:917" "84" ⟨2026, 12, 31⟩ = some ("DPR:1986:917", "84") ∧
    resolve "DPR:1986:917" "84" ⟨2027, 1, 1⟩ = some ("DLGS:2026:117", "93") := by decide

/-- The criminal tax offences leave their own decree and join the administrative penalties in one act;
    so does the penalty for an omitted inheritance return, which came from the inheritance code. -/
theorem penalties_gathered_from_four_acts :
    ((concordance.filter fun e => e.newAct == "DLGS:2024:173").map (·.oldAct)).eraseDups =
      ["DLGS:1997:472", "DLGS:1997:471", "DLGS:1990:346", "DLGS:2000:74"] := by decide

end ItalianLaw.Tax.Codes
