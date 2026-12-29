import ItalianLaw.Civil.Insurance

/-!
# Life insurance

Beneficiaries and how they are named and revoked, creditors, unpaid premiums, change of profession and suicide. Text: Civil
Code, artt. 1919–1927. The general rules on insurance are in Civil/Insurance.lean; the insurance code adds a right to revoke
the proposal and to leave within thirty days, see Business/InsuranceContracts.lean.

    COVERS RD:1942:262 1919-1927
    LEFT OUT RD:1942:262 1919: the consent of a third person is in `Insurance.Foundations`, its proof in `Insurance.writtenProof`
    LEFT OUT RD:1942:262 1922: only the attempt on the life is used; not the revocation for ingratitude (art. 800)
    LEFT OUT RD:1942:262 1925: policies must rule surrender and reduction; nothing on the amount or on a policy that does not
-/

namespace ItalianLaw.Civil.LifeInsurance

open ItalianLaw.Core

/-! ## Beneficiaries -/

inductive Designation where
  | inContract
  /-- `communicated`: to the insurer. -/
  | declaration (written communicated : Bool)
  | will
  deriving DecidableEq, Repr

/-- Whether a beneficiary is validly designated, also if named only in general terms; the same forms serve to revoke.
    [RD:1942:262 art. 1920] «La designazione del beneficiario puo' essere fatta nel contratto di assicurazione, o con successiva
    dichiarazione scritta comunicata all'assicuratore, o per testamento; essa e' efficace anche se il beneficiario e'
    determinato solo genericamente.»
    [RD:1942:262 art. 1921] «La designazione del beneficiario e' revocabile con le forme con le quali puo' essere fatta a norma
    dell'articolo precedente.» -/
def Designation.valid : Designation → Bool
  | .inContract | .will => true
  | .declaration written communicated => written && communicated

/-- State of a designation. -/
structure Benefit where
  /-- The policyholder is dead (his heirs would revoke). -/
  policyholderDead : Bool
  eventHappened : Bool
  /-- The beneficiary has declared that he wants the benefit. -/
  accepted : Bool
  /-- The policyholder has waived revocation in writing. -/
  waivedInWriting : Bool
  deriving DecidableEq, Repr

/-- Whether the designation can still be revoked. Waiver and acceptance must be communicated to the insurer in writing.
    [RD:1942:262 art. 1921] «La revoca non puo' tuttavia farsi dagli eredi dopo la morte del contraente, ne' dopo che,
    verificatosi l'evento, il beneficiario ha dichiarato di voler profittare del beneficio. Se il contraente ha rinunziato per
    iscritto al potere di revoca, questa non ha effetto dopo che il beneficiario ha dichiarato al contraente di voler profittare
    del beneficio. La rinuncia del contraente e la dichiarazione del beneficiario devono essere comunicate per iscritto
    all'assicuratore.» -/
def Benefit.revocable (b : Benefit) : Bool :=
  !b.policyholderDead && !(b.accepted && (b.eventHappened || b.waivedInWriting))

/-- Before the event neither the waiver alone nor the acceptance alone makes the designation final. -/
theorem waiver_and_acceptance_needed (b : Benefit) (hd : b.policyholderDead = false) (he : b.eventHappened = false) :
    b.revocable = false ↔ b.accepted = true ∧ b.waivedInWriting = true := by
  cases ha : b.accepted <;> cases hw : b.waivedInWriting <;> simp [Benefit.revocable, hd, he, ha, hw]

/-- Whether the beneficiary keeps the benefit; an irrevocable designation is lost as well.
    [RD:1942:262 art. 1922] «La designazione del beneficiario, anche se irrevocabile, non ha effetto qualora il beneficiario
    attenti alla vita dell'assicurato.» -/
def keepsBenefit (attemptOnInsuredsLife _irrevocable : Bool) : Bool := !attemptOnInsuredsLife

/-! ## Creditors and unpaid premiums -/

/-- What the creditors of policyholder or beneficiary aim at. -/
inductive Target where
  /-- Sums owed by the insurer. -/
  | sums
  | premiumsPaid
  deriving DecidableEq, Repr

/-- Whether creditors can reach it; `revocationGranted`: the payment of the premiums was revoked as an act to their detriment.
    [RD:1942:262 art. 1923] «non possono essere sottoposte ad azione esecutiva o cautelare. Sono salve, rispetto ai premi pagati, le
    disposizioni relative alla revocazione degli atti compiuti in pregiudizio dei creditori e quelle relative alla collazione,
    all'imputazione e alla riduzione delle donazioni.» -/
def withinReachOfCreditors (revocationGranted : Bool) : Target → Bool
  | .sums => false
  | .premiumsPaid => revocationGranted

/-- Last day on which a premium after the first year can be paid; then the contract is dissolved by law. `inPolicy`: grace that the
    policy names, longer or shorter: art. 1924 is not among the protected ones.
    [RD:1942:262 art. 1924] «Se il contraente non paga i premi successivi nel termine di tolleranza previsto dalla polizza o, in
    mancanza, nel termine di venti giorni dalla scadenza, il contratto e' risoluto di diritto, e i premi pagati restano acquisiti
    all'assicuratore, salvo che sussistano le condizioni per il riscatto dell'assicurazione o per la riduzione della somma
    assicurata.» -/
def lifeDissolvedAfter (due : Date) (inPolicy : Option Nat) : Date := plainExpiry due (.days (inPolicy.getD 20))

/-- Last day on which the insurer can sue for the premium of the first year, or for each instalment of it.
    [RD:1942:262 art. 1924] «nel termine di sei mesi dal giorno in cui il premio e' scaduto. La disposizione si applica anche se il
    premio e' ripartito in piu' rate, fermo restando il disposto dei primi due commi dell'art. 1901» -/
def firstYearPremiumSuedBy (due : Date) : Date := plainExpiry due (.months 6)

/-! ## Suicide and change of profession -/

/-- Whether the sum is due after suicide; `suspensionEnded`: end of a suspension for unpaid premiums, if there was one; `agreed`:
    the policy covers it from the start.
    [RD:1942:262 art. 1927] «In caso di suicidio dell'assicurato, avvenuto prima che siano decorsi due anni dalla stipulazione del
    contratto, l'assicuratore non e' tenuto al pagamento delle somme assicurate, salvo patto contrario. L'assicuratore non e'
    nemmeno obbligato se, essendovi stata sospensione del contratto per mancato pagamento dei premi, non sono decorsi due anni dal
    giorno in cui la sospensione e' cessata.»
    Reading adopted: the contrary agreement serves for the second sentence too, which does not repeat the words. -/
def coversSuicide (concluded : Date) (suspensionEnded : Option Date) (agreed : Bool) (death : Date) : Bool :=
  agreed || decide (plainExpiry (suspensionEnded.getD concluded) (.years 2) < death)

/-- A suspension for unpaid premiums that ended in the tenth year opens a new period of two years. (By law only the unpaid first
    premium or its instalments suspend life cover, art. 1924; later ones do if the policy says so.) -/
theorem suspension_restarts_two_years :
    coversSuicide ⟨2015, 5, 1⟩ none false ⟨2026, 5, 1⟩ = true ∧
    coversSuicide ⟨2015, 5, 1⟩ (some ⟨2025, 6, 10⟩) false ⟨2026, 5, 1⟩ = false := by decide

/-- How a new profession of the insured weighs on the risk. -/
inductive NewProfession where
  | noHeavier
  | higherPremium
  | notInsurable
  deriving DecidableEq, Repr

/-- Sum due after a change of profession, as long as no new terms were settled (`goesOnAsChanged`). That nothing is due for a
    risk that the insurer would have refused follows from the first sentence turned round.
    [RD:1942:262 art. 1926] «non fanno cessare gli effetti dell'assicurazione, qualora non aggravino il rischio in modo tale che, se il
    nuovo stato di cose fosse esistito al tempo del contratto, l'assicuratore non avrebbe consentito l'assicurazione», «il
    pagamento della somma assicurata e' ridotto in proporzione del minor premio convenuto in confronto di quello che sarebbe
    stato stabilito» -/
def dueAfterNewProfession (n : NewProfession) (sum agreed proper : Nat) : NatCents :=
  match n with
  | .noHeavier => sum
  | .higherPremium => Insurance.reducedSum sum agreed proper
  | .notInsurable => 0

/-- Whether the contract goes on, as changed, after the insurer, told of the change, proposed a lower sum or a higher premium;
    `answer`: that of the insured in the next fifteen days, `none` if he is silent.
    [RD:1942:262 art. 1926] «Se l'assicurato da' notizia dei suddetti cambiamenti all'assicuratore, questi, entro quindici giorni, deve
    dichiarare», «Se l'assicurato dichiara di non accettare, il contratto e' risoluto, salvo il diritto dell'assicuratore al premio
    relativo al periodo di assicurazione in corso e salvo il diritto dell'assicurato al riscatto. Il silenzio dell'assicurato vale
    come adesione alla proposta dell'assicuratore.» -/
def goesOnAsChanged (answer : Option Bool) : Bool := answer.getD true

end ItalianLaw.Civil.LifeInsurance
