module

public import PsOpenArithmetic

/-!
Executable finite proof-certificate checking for the original PsTheory.
Certificate fields contain syntax and rule tags, not propositions or proofs.
Acceptance corresponds to the existing finite Hilbert derivations.
This stage does not establish a numeric encoding or a Computable/Primrec
classification of the checker, and it does not prove Ps completeness.
Lean compilation and kernel axiom inspection await the local verifier.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger
namespace PsCertificates

/-- Structural Boolean equality, with ordinary decidable Fin comparison. -/
def termEq {n : ℕ} : Term n → Term n → Bool
  | .zero, .zero => true
  | .var i, .var j => decide (i = j)
  | .succ t, .succ u => termEq t u
  | .add s t, .add u v => termEq s u && termEq t v
  | _, _ => false

theorem termEq_correct {n : ℕ} (t u : Term n) : termEq t u = true ↔ t = u := by
  induction t generalizing u <;> cases u <;> simp_all [termEq]

def formulaEq : {n : ℕ} → Original.Syntax n → Original.Syntax n → Bool
  | _, .eq s t, .eq u v => termEq s u && termEq t v
  | _, .neg A, .neg B => formulaEq A B
  | _, .conj A B, .conj C D => formulaEq A C && formulaEq B D
  | _, .disj A B, .disj C D => formulaEq A C && formulaEq B D
  | _, .imp A B, .imp C D => formulaEq A C && formulaEq B D
  | _, .iff A B, .iff C D => formulaEq A C && formulaEq B D
  | _, .ex A, .ex B => formulaEq A B
  | _, .all A, .all B => formulaEq A B
  | _, _, _ => false

theorem formulaEq_correct {n : ℕ} (A B : Original.Syntax n) :
    formulaEq A B = true ↔ A = B := by
  induction A <;> cases B <;> simp_all [formulaEq, termEq_correct]

theorem formulaEq_refl {n : ℕ} (A : Original.Syntax n) : formulaEq A A = true :=
  (formulaEq_correct A A).mpr rfl

/-- Decidable occurrence checking follows the original arithmetic definitions. -/
def termOccursB {n : ℕ} (i : Fin n) : Term n → Bool
  | .zero => false
  | .var j => decide (i = j)
  | .succ t => termOccursB i t
  | .add s t => termOccursB i s || termOccursB i t

theorem termOccursB_correct {n : ℕ} (i : Fin n) (t : Term n) :
    termOccursB i t = true ↔ PsArithmetic.termOccurs i t := by
  induction t <;> simp_all [termOccursB, PsArithmetic.termOccurs]

def freeOccursB : {n : ℕ} → Fin n → Original.Syntax n → Bool
  | _, i, .eq s t => termOccursB i s || termOccursB i t
  | _, i, .neg A => freeOccursB i A
  | _, i, .conj A B => freeOccursB i A || freeOccursB i B
  | _, i, .disj A B => freeOccursB i A || freeOccursB i B
  | _, i, .imp A B => freeOccursB i A || freeOccursB i B
  | _, i, .iff A B => freeOccursB i A || freeOccursB i B
  | _, i, .ex A => freeOccursB i.succ A
  | _, i, .all A => freeOccursB i.succ A

theorem freeOccursB_correct {n : ℕ} (i : Fin n) (A : Original.Syntax n) :
    freeOccursB i A = true ↔ PsArithmetic.freeOccurs i A := by
  induction A <;> simp_all [freeOccursB, PsArithmetic.freeOccurs, termOccursB_correct]

/-- Witness data for the seven existing logical schemes. -/
inductive LogicalWitness (n : ℕ) where
  | k (A B : Original.Syntax n)
  | s (A B C : Original.Syntax n)
  | classicalRule (A B : Original.Syntax n)
  | instantiate (A : Original.Syntax (n + 1)) (t : Term n)
  | freshImplication (A : Original.Syntax n) (B : Original.Syntax (n + 1))
  | equalityReflexivity
  | equalityReplacement (A : Original.Syntax (n + 1)) (i j : Fin n)

/-- Return exactly the expanded formula of the selected logical scheme. -/
def logicalFormula {n : ℕ} : LogicalWitness n → Original.Syntax n
  | .k A B => PsCalculus.expand (.imp A (.imp B A))
  | .s A B C => PsCalculus.expand (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))
  | .classicalRule A B => PsCalculus.expand (.imp (.imp (.neg A) (.neg B)) (.imp B A))
  | .instantiate A t => PsCalculus.expand (.imp (.all A) (PsArithmetic.instantiate A t))
  | .freshImplication A B => PsCalculus.expand
      (.imp (.all (.imp (PsLogic.liftFormula A) B)) (.imp A (.all B)))
  | .equalityReflexivity => PsCalculus.expand (.all (.eq (.var 0) (.var 0)))
  | .equalityReplacement A i j => PsCalculus.expand
      (.imp (.eq (.var i) (.var j))
        (.iff (PsArithmetic.instantiate A (.var i)) (PsArithmetic.instantiate A (.var j))))

theorem logicalFormula_axiom {n : ℕ} (w : LogicalWitness n) :
    PsCalculus.LogicalAxiom (logicalFormula w) := by
  cases w with
  | k A B => exact PsCalculus.LogicalAxiom.k A B
  | s A B C => exact PsCalculus.LogicalAxiom.s A B C
  | classicalRule A B => exact PsCalculus.LogicalAxiom.classicalRule A B
  | instantiate A t => exact PsCalculus.LogicalAxiom.instantiate A t
  | freshImplication A B => exact PsCalculus.LogicalAxiom.freshImplication A B
  | equalityReflexivity => exact PsCalculus.LogicalAxiom.equalityReflexivity
  | equalityReplacement A i j => exact PsCalculus.LogicalAxiom.equalityReplacement A i j

theorem logicalWitness_complete {n : ℕ} {A : Original.Syntax n}
    (h : PsCalculus.LogicalAxiom A) : ∃ w : LogicalWitness n, logicalFormula w = A := by
  cases h with
  | k A B => exact ⟨.k A B, rfl⟩
  | s A B C => exact ⟨.s A B C, rfl⟩
  | classicalRule A B => exact ⟨.classicalRule A B, rfl⟩
  | instantiate A t => exact ⟨.instantiate A t, rfl⟩
  | freshImplication A B => exact ⟨.freshImplication A B, rfl⟩
  | equalityReflexivity => exact ⟨.equalityReflexivity, rfl⟩
  | equalityReplacement A i j => exact ⟨.equalityReplacement A i j, rfl⟩

/-- P8 carries its body and parameter count, but no free-occurrence proof. -/
inductive ArithmeticWitness where
  | p1
  | p2
  | p3
  | p4
  | p5
  | p8 (n : ℕ) (A : Original.Syntax (n + 1))

def arithmeticFormula : ArithmeticWitness → Original.Syntax 0
  | .p1 => PsArithmetic.close PsArithmetic.p1
  | .p2 => PsArithmetic.close PsArithmetic.p2
  | .p3 => PsArithmetic.close PsArithmetic.p3
  | .p4 => PsArithmetic.close PsArithmetic.p4
  | .p5 => PsArithmetic.close PsArithmetic.p5
  | .p8 _ A => PsArithmetic.close (PsArithmetic.p8 A)

def arithmeticValid : ArithmeticWitness → Bool
  | .p8 _ A => freeOccursB 0 A
  | _ => true

theorem arithmeticWitness_sound (w : ArithmeticWitness) (h : arithmeticValid w = true) :
    PsArithmetic.NonlogicalAxiom (arithmeticFormula w) := by
  cases w with
  | p1 => exact PsArithmetic.NonlogicalAxiom.ofP1
  | p2 => exact PsArithmetic.NonlogicalAxiom.ofP2
  | p3 => exact PsArithmetic.NonlogicalAxiom.ofP3
  | p4 => exact PsArithmetic.NonlogicalAxiom.ofP4
  | p5 => exact PsArithmetic.NonlogicalAxiom.ofP5
  | p8 n A => exact PsArithmetic.NonlogicalAxiom.ofP8 A ((freeOccursB_correct 0 A).mp h)

theorem arithmeticWitness_complete {A : Original.Syntax 0}
    (h : PsArithmetic.NonlogicalAxiom A) :
    ∃ w : ArithmeticWitness, arithmeticValid w = true ∧ arithmeticFormula w = A := by
  cases h with
  | ofP1 => exact ⟨.p1, rfl, rfl⟩
  | ofP2 => exact ⟨.p2, rfl, rfl⟩
  | ofP3 => exact ⟨.p3, rfl, rfl⟩
  | ofP4 => exact ⟨.p4, rfl, rfl⟩
  | ofP5 => exact ⟨.p5, rfl, rfl⟩
  | @ofP8 n A hf => exact ⟨.p8 n A, (freeOccursB_correct 0 A).mpr hf, rfl⟩

/-- A finite annotated proof tree. Formula annotations on mp are checked,
not trusted. ug changes scope exactly as in PsCalculus.Derives. -/
inductive Certificate : ℕ → Type where
  | arithmetic {n : ℕ} (w : ArithmeticWitness) : Certificate n
  | logical {n : ℕ} (w : LogicalWitness n) : Certificate n
  | mp {n : ℕ} (A B : Original.Syntax n) (major minor : Certificate n) : Certificate n
  | ug {n : ℕ} (body : Certificate (n + 1)) : Certificate n

def resultMatches {n : ℕ} (result : Option (Original.Syntax n)) (A : Original.Syntax n) : Bool :=
  match result with
  | none => false
  | some B => formulaEq B A

theorem resultMatches_correct {n : ℕ} (result : Option (Original.Syntax n)) (A : Original.Syntax n) :
    resultMatches result A = true ↔ result = some A := by
  cases result <;> simp [resultMatches, formulaEq_correct]

/-- Failure is explicit. No semantic evaluation or classical decision
procedure is used by this structurally recursive checker. -/
def check : {n : ℕ} → Certificate n → Option (Original.Syntax n)
  | _, .arithmetic w =>
      if arithmeticValid w then some (PsCalculus.expand (PsCalculus.embedClosed (arithmeticFormula w)))
      else none
  | _, .logical w => some (logicalFormula w)
  | _, .mp A B major minor =>
      if resultMatches (check major) (.imp A B) && resultMatches (check minor) A then some B else none
  | _, .ug body => (check body).map Original.Syntax.all

/-- Check a certificate against an input formula after abbreviation expansion. -/
def verify {n : ℕ} (A : Original.Syntax n) (c : Certificate n) : Bool :=
  resultMatches (check c) (PsCalculus.expand A)

theorem verify_correct {n : ℕ} (A : Original.Syntax n) (c : Certificate n) :
    verify A c = true ↔ check c = some (PsCalculus.expand A) :=
  resultMatches_correct (check c) (PsCalculus.expand A)

/-- Every successful checker result is an actual finite syntactic derivation. -/
theorem check_sound : {n : ℕ} → (c : Certificate n) → {A : Original.Syntax n} →
    check c = some A → PsCalculus.Derives PsCalculus.PsTheory A
  | _, .arithmetic w, A, h => by
      simp only [check] at h
      split at h
      · next hv =>
          have he := Option.some.inj h
          rw [← he]
          exact PsCalculus.Derives.hypothesis _
            ⟨arithmeticFormula w, arithmeticWitness_sound w hv, rfl⟩
      · cases h
  | _, .logical w, A, h => by
      have he : logicalFormula w = A := Option.some.inj h
      rw [← he]
      exact PsCalculus.Derives.logical (logicalFormula_axiom w)
  | _, .mp B C major minor, A, h => by
      simp only [check] at h
      split at h
      · next hv =>
          have hm : check major = some (.imp B C) ∧ check minor = some B := by
            simpa only [Bool.and_eq_true, resultMatches_correct] using hv
          have he : C = A := Option.some.inj h
          rw [← he]
          exact PsCalculus.Derives.mp (check_sound major hm.1) (check_sound minor hm.2)
      · cases h
  | _, .ug body, A, h => by
      cases hb : check body with
      | none => simp [check, hb] at h
      | some B =>
          have hh : some (Original.Syntax.all B) = some A := by simpa only [check, hb, Option.map] using h
          have he : Original.Syntax.all B = A := Option.some.inj hh
          rw [← he]
          exact PsCalculus.Derives.ug (check_sound body hb)

/-- Every existing derivation can be represented by ordinary certificate data. -/
theorem check_complete {n : ℕ} {A : Original.Syntax n}
    (h : PsCalculus.Derives PsCalculus.PsTheory A) : ∃ c : Certificate n, check c = some A := by
  induction h with
  | hypothesis A hA =>
      rcases hA with ⟨B, hB, rfl⟩
      rcases arithmeticWitness_complete hB with ⟨w, hw, he⟩
      refine ⟨.arithmetic w, ?_⟩
      simp [check, hw, he]
  | logical hA =>
      rcases logicalWitness_complete hA with ⟨w, he⟩
      exact ⟨.logical w, congrArg some he⟩
  | @mp n A B hAB hA ihAB ihA =>
      rcases ihAB with ⟨major, hm⟩
      rcases ihA with ⟨minor, hn⟩
      refine ⟨.mp A B major minor, ?_⟩
      simp [check, hm, hn, resultMatches, formulaEq_refl]
  | ug hA ih =>
      rcases ih with ⟨body, hb⟩
      exact ⟨.ug body, by simp [check, hb]⟩

theorem verify_sound {n : ℕ} {A : Original.Syntax n} {c : Certificate n}
    (h : verify A c = true) : PsCalculus.Provable PsCalculus.PsTheory A :=
  check_sound c ((verify_correct A c).mp h)

theorem verify_complete {n : ℕ} {A : Original.Syntax n}
    (h : PsCalculus.Provable PsCalculus.PsTheory A) :
    ∃ c : Certificate n, verify A c = true := by
  rcases check_complete h with ⟨c, hc⟩
  exact ⟨c, (verify_correct A c).mpr hc⟩

theorem certificate_iff_provable {n : ℕ} (A : Original.Syntax n) :
    (∃ c : Certificate n, verify A c = true) ↔ PsCalculus.Provable PsCalculus.PsTheory A :=
  ⟨fun ⟨_, h⟩ => verify_sound h, verify_complete⟩

/-- This is completeness relative to the syntactic calculus, not completeness
of Ps for arithmetic truth. -/
theorem check_iff_derives {n : ℕ} (A : Original.Syntax n) :
    (∃ c : Certificate n, check c = some A) ↔ PsCalculus.Derives PsCalculus.PsTheory A :=
  ⟨fun ⟨c, h⟩ => check_sound c h, check_complete⟩

theorem certificate_standard_sound {n : ℕ} {A : Original.Syntax n} {c : Certificate n}
    (h : verify A c = true) : PsLogic.Valid A := PsCalculus.ps_sound (verify_sound h)

theorem accepted_result_core {n : ℕ} {c : Certificate n} {A : Original.Syntax n}
    (h : check c = some A) : PsCalculus.IsCore A := PsCalculus.derives_isCore (check_sound c h)

/-- The preceding presentation bridge transfers certificate existence to
native named provability, including scope zero. -/
theorem certificate_iff_named {n : ℕ} (A : Original.Syntax n) :
    (∃ c : Certificate n, verify A c = true) ↔
      PsNamed.NamedProvable PsNamed.NamedPsTheory (PsNamed.canonicalReify A) :=
  (certificate_iff_provable A).trans (PsOpenAxioms.ps_named_iff_all_scopes A)

theorem certificate_iff_openPs {n : ℕ} (A : Original.Syntax n) :
    (∃ c : Certificate n, verify A c = true) ↔ PsCalculus.Provable PsNamed.OpenPsTheory A :=
  (certificate_iff_provable A).trans (PsOpenAxioms.ps_open_iff_all_scopes A)

/-- Explicit finite size of the certificate tree. -/
def nodes : {n : ℕ} → Certificate n → ℕ
  | _, .arithmetic _ => 1
  | _, .logical _ => 1
  | _, .mp _ _ p q => 1 + nodes p + nodes q
  | _, .ug p => 1 + nodes p

theorem nodes_positive {n : ℕ} (c : Certificate n) : 0 < nodes c := by
  cases c <;> simp only [nodes] <;> omega

/-- Small executable examples exercise acceptance and rejection. -/
def reflexivityFormula (n : ℕ) : Original.Syntax n := .all (.eq (.var 0) (.var 0))

def reflexivityCertificate (n : ℕ) : Certificate n := .logical .equalityReflexivity

theorem reflexivity_accepted (n : ℕ) :
    verify (reflexivityFormula n) (reflexivityCertificate n) = true := by
  apply (verify_correct _ _).mpr
  rfl

def mpExample (n : ℕ) : Certificate n :=
  .mp (reflexivityFormula n) (.imp (reflexivityFormula n) (reflexivityFormula n))
    (.logical (.k (reflexivityFormula n) (reflexivityFormula n))) (reflexivityCertificate n)

theorem mp_example_accepted (n : ℕ) :
    verify (.imp (reflexivityFormula n) (reflexivityFormula n)) (mpExample n) = true := by
  apply (verify_correct _ _).mpr
  rfl

theorem closed_add_zero_accepted :
    verify (PsArithmetic.close PsArithmetic.p4) (Certificate.arithmetic (n := 0) .p4) = true := by
  apply (verify_correct _ _).mpr
  rfl

theorem vacuous_induction_rejected :
    check (Certificate.arithmetic (n := 0) (.p8 0 (.eq .zero .zero))) = none := rfl

theorem bound_only_induction_rejected :
    check (Certificate.arithmetic (n := 0) (.p8 0 (.all (.eq (.var 0) (.var 0))))) = none := rfl

theorem nonvacuous_induction_accepted :
    verify (PsArithmetic.close (PsArithmetic.p8 (Original.Syntax.eq (n := 1) (.var 0) .zero)))
      (Certificate.arithmetic (n := 0) (.p8 0 (.eq (.var 0) .zero))) = true := by
  apply (verify_correct _ _).mpr
  rfl

theorem wrong_major_rejected (n : ℕ) :
    check (Certificate.mp (reflexivityFormula n) (reflexivityFormula n)
      (reflexivityCertificate n) (reflexivityCertificate n)) = none := rfl

theorem wrong_minor_rejected (n : ℕ) :
    check (Certificate.mp (Original.Syntax.eq .zero .zero) (.imp (.eq .zero .zero) (.eq .zero .zero))
      (.logical (.k (.eq .zero .zero) (.eq .zero .zero))) (reflexivityCertificate n)) = none := rfl

theorem failure_propagates_through_ug :
    check (Certificate.ug (n := 0) (.arithmetic (.p8 0 (.eq .zero .zero)))) = none := rfl

theorem false_sentence_has_no_certificate :
    ¬ ∃ c : Certificate 0, verify (.eq (.succ .zero) .zero) c = true := by
  intro h
  exact PsCalculus.successor_zero_not_provable ((certificate_iff_provable _).mp h)

end PsCertificates
end YuTong.Presburger
