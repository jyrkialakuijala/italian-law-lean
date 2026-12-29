import ItalianLaw.Core.Time

/-!
# The catalogue of all acts in Normattiva: encoding

Every act is one natural number, readable in decimal: `NNNN KK MMDD S GGGGGGGG`, that is number (4),
kind (2), month and day of issue (4), status (1), day of publication in the *Gazzetta Ufficiale* (8).
The year of issue is that of the module (`ItalianLaw/Catalogue/YXXXX.lean`), which also holds the
editorial codes and titles, one line per act in the same order. `scripts/generate_catalogue.py` writes
these modules; the kernel checks the counts and the well-formedness stated in them.

An entry says that the act exists and how Normattiva classes it. It does not formalize its content.
-/

namespace ItalianLaw.Core.Catalogue

/-- Status as Normattiva classes it: *senza aggiornamenti*, *aggiornato*, *abrogato*. -/
inductive Status where
  | unamended | amended | repealed
  deriving DecidableEq, Repr

def number (e : Nat) : Nat := e / 1000000000000000
def kind (e : Nat) : Nat := e / 10000000000000 % 100
def month (e : Nat) : Nat := e / 100000000000 % 100
def day (e : Nat) : Nat := e / 1000000000 % 100
def statusDigit (e : Nat) : Nat := e / 100000000 % 10
/-- Day of publication as the number `YYYYMMDD`. -/
def published (e : Nat) : Nat := e % 100000000

def status (e : Nat) : Status :=
  match statusDigit e with
  | 1 => .unamended
  | 2 => .amended
  | _ => .repealed

/-- Day of issue as the number `YYYYMMDD`. -/
def issued (year e : Nat) : Nat := year * 10000 + month e * 100 + day e

/-- Days in a month, on natural numbers so that the kernel evaluates it fast. -/
def monthLength (year month : Nat) : Nat :=
  if month == 2 then
    if (year % 4 == 0 && year % 100 != 0) || year % 400 == 0 then 29 else 28
  else if month == 4 || month == 6 || month == 9 || month == 11 then 30
  else 31

def validDay (year month day : Nat) : Bool :=
  Nat.ble 1 month && Nat.ble month 12 && Nat.ble 1 day && Nat.ble day (monthLength year month)

/-- The issue date and the publication date exist, the kind is a known one, the status is 1, 2 or 3. -/
def wellFormed (year kinds e : Nat) : Bool :=
  validDay year (month e) (day e)
    && validDay (published e / 10000) (published e / 100 % 100) (published e % 100)
    && Nat.blt (kind e) kinds && Nat.ble 1 (statusDigit e) && Nat.ble (statusDigit e) 3

/-- Published before it was issued: impossible in law, so a defect of the source data. -/
def publishedTooEarly (year e : Nat) : Bool := Nat.blt (published e) (issued year e)

def countWhere (p : Nat → Bool) : List Nat → Nat → Nat
  | [], n => n
  | e :: es, n => countWhere p es (cond (p e) (n + 1) n)

/-- (acts, unamended, amended, repealed, published too early). -/
structure Counts where
  total : Nat
  unamended : Nat
  amended : Nat
  repealed : Nat
  tooEarly : Nat
  deriving DecidableEq, Repr

def Counts.add (a b : Counts) : Counts :=
  ⟨a.total + b.total, a.unamended + b.unamended, a.amended + b.amended, a.repealed + b.repealed,
   a.tooEarly + b.tooEarly⟩

def Counts.isCountOf (c : Counts) (year : Nat) (es : List Nat) : Bool :=
  Nat.beq (countWhere (fun _ => true) es 0) c.total
    && Nat.beq (countWhere (fun e => Nat.beq (statusDigit e) 1) es 0) c.unamended
    && Nat.beq (countWhere (fun e => Nat.beq (statusDigit e) 2) es 0) c.amended
    && Nat.beq (countWhere (fun e => Nat.beq (statusDigit e) 3) es 0) c.repealed
    && Nat.beq (countWhere (publishedTooEarly year) es 0) c.tooEarly

/-- Non-decreasing order: by number, then kind, then date. -/
def ordered : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble a b && ordered (b :: rest)

end ItalianLaw.Core.Catalogue
