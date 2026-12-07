module

public import PsLogicalFoundations

/-!
Scoped Hilbert proof calculus following Yasuhara pp. 200, 223, 236.
The book's abbreviations are expanded before proving a formula. Derivations
are inductive proof trees, with only modus ponens and universal generalization
as inference constructors. Hypotheses denote global theory axioms.

This stage proves standard-Nat-model soundness and consistency for this
presentation. A two-way syntactic correspondence with the book's named-variable
presentation, first-order completeness, and Ps completeness are NOT claimed.
See README_PS_CALCULUS.md for the exact representation choices.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger
namespace PsCalculus

/-- Expand the abbreviations on p. 200 into equality, negation, implication,
and universal quantification. This is syntax, not a semantic proof oracle. -/
def expand : {n : ℕ} → Original.Syntax n → Original.Syntax n
  | _, .eq s t => .eq s t
  | _, .neg A => .neg (expand A)
  | _, .imp A B => .imp (expand A) (expand B)
  | _, .conj A B => .neg (.imp (expand A) (.neg (expand B)))
  | _, .disj A B => .imp (.neg (expand A)) (expand B)
  | _, .iff A B =>
      .neg (.imp (.imp (expand A) (expand B)) (.neg (.imp (expand B) (expand A))))
  | _, .ex A => .neg (.all (.neg (expand A)))
  | _, .all A => .all (expand A)

/-- The four primitive formula constructors of this presentation. -/
def IsCore : {n : ℕ} → Original.Syntax n → Prop
  | _, .eq _ _ => True
  | _, .neg A => IsCore A
  | _, .imp A B => IsCore A ∧ IsCore B
  | _, .all A => IsCore A
  | _, _ => False

theorem expand_isCore {n : ℕ} (A : Original.Syntax n) : IsCore (expand A) := by
  induction A <;> simp_all [expand, IsCore]

theorem expand_eval : {n : ℕ} → (A : Original.Syntax n) → (ρ : Env n) →
    (Original.eval (expand A) ρ ↔ Original.eval A ρ)
  | _, .eq _ _, _ => Iff.rfl
  | _, .neg A, ρ => not_congr (expand_eval A ρ)
  | _, .imp A B, ρ => by
      change (Original.eval (expand A) ρ → Original.eval (expand B) ρ) ↔ _
      constructor
      · intro h hA
        exact (expand_eval B ρ).mp (h ((expand_eval A ρ).mpr hA))
      · intro h hA
        exact (expand_eval B ρ).mpr (h ((expand_eval A ρ).mp hA))
  | _, .conj A B, ρ => by
      classical
      change (¬ (Original.eval (expand A) ρ → ¬ Original.eval (expand B) ρ)) ↔ _
      simp only [expand_eval A ρ, expand_eval B ρ]
      change (¬ (Original.eval A ρ → ¬ Original.eval B ρ)) ↔
        (Original.eval A ρ ∧ Original.eval B ρ)
      tauto
  | _, .disj A B, ρ => by
      classical
      change (¬ Original.eval (expand A) ρ → Original.eval (expand B) ρ) ↔ _
      simp only [expand_eval A ρ, expand_eval B ρ]
      change (¬ Original.eval A ρ → Original.eval B ρ) ↔
        (Original.eval A ρ ∨ Original.eval B ρ)
      tauto
  | _, .iff A B, ρ => by
      classical
      change (¬ ((Original.eval (expand A) ρ → Original.eval (expand B) ρ) →
        ¬ (Original.eval (expand B) ρ → Original.eval (expand A) ρ))) ↔ _
      simp only [expand_eval A ρ, expand_eval B ρ]
      change (¬ ((Original.eval A ρ → Original.eval B ρ) →
        ¬ (Original.eval B ρ → Original.eval A ρ))) ↔
        (Original.eval A ρ ↔ Original.eval B ρ)
      tauto
  | _, .ex A, ρ => by
      classical
      change (¬ ∀ x, ¬ Original.eval (expand A) (push x ρ)) ↔
        ∃ x, Original.eval A (push x ρ)
      simp only [expand_eval, not_forall, not_not]
  | _, .all A, ρ => forall_congr' (fun x => expand_eval A (push x ρ))

theorem expand_valid {n : ℕ} (A : Original.Syntax n) (h : PsLogic.Valid A) :
    PsLogic.Valid (expand A) := by
  intro ρ
  exact (expand_eval A ρ).mpr (h ρ)

/-- Five logical schemes from p. 223 and two equality schemes from p. 236.
For replacement, the distinguished placeholder selects the occurrences to
replace; other free variables remain parameters. Bound variables are scoped,
so instantiate cannot capture a parameter. -/
inductive LogicalAxiom : {n : ℕ} → Original.Syntax n → Prop where
  | k {n : ℕ} (A B : Original.Syntax n) :
      LogicalAxiom (expand (.imp A (.imp B A)))
  | s {n : ℕ} (A B C : Original.Syntax n) :
      LogicalAxiom (expand (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))))
  | classicalRule {n : ℕ} (A B : Original.Syntax n) :
      LogicalAxiom (expand (.imp (.imp (.neg A) (.neg B)) (.imp B A)))
  | instantiate {n : ℕ} (A : Original.Syntax (n + 1)) (t : Term n) :
      LogicalAxiom (expand (.imp (.all A) (PsArithmetic.instantiate A t)))
  | freshImplication {n : ℕ} (A : Original.Syntax n) (B : Original.Syntax (n + 1)) :
      LogicalAxiom (expand (.imp (.all (.imp (PsLogic.liftFormula A) B)) (.imp A (.all B))))
  | equalityReflexivity {n : ℕ} :
      LogicalAxiom (expand (Original.Syntax.all (n := n) (.eq (.var 0) (.var 0))))
  | equalityReplacement {n : ℕ} (A : Original.Syntax (n + 1)) (i j : Fin n) :
      LogicalAxiom (expand (.imp (.eq (.var i) (.var j))
        (.iff (PsArithmetic.instantiate A (.var i)) (PsArithmetic.instantiate A (.var j)))))

theorem logicalAxiom_valid {n : ℕ} {A : Original.Syntax n} (h : LogicalAxiom A) :
    PsLogic.Valid A := by
  cases h with
  | k A B => exact expand_valid _ (PsLogic.implication_K_valid A B)
  | s A B C => exact expand_valid _ (PsLogic.implication_S_valid A B C)
  | classicalRule A B => exact expand_valid _ (PsLogic.classical_contraposition_valid B A)
  | instantiate A t => exact expand_valid _ (PsLogic.forall_instantiation_valid A t)
  | freshImplication A B => exact expand_valid _ (PsLogic.forall_fresh_implication_valid A B)
  | equalityReflexivity =>
      apply expand_valid
      intro ρ x
      rfl
  | equalityReplacement A i j =>
      exact expand_valid _ (PsLogic.equality_substitution_valid A (.var i) (.var j))

theorem logicalAxiom_isCore {n : ℕ} {A : Original.Syntax n} (h : LogicalAxiom A) :
    IsCore A := by
  cases h <;> apply expand_isCore

/-- Theory axioms at every finite parameter scope. They are interpreted
globally, not merely at one assignment. -/
abbrev Theory := (n : ℕ) → Original.Syntax n → Prop

/-- Finite syntactic derivation trees. No constructor assumes semantic truth. -/
inductive Derives (Γ : Theory) : {n : ℕ} → Original.Syntax n → Prop where
  | hypothesis {n : ℕ} (A : Original.Syntax n) (h : Γ n A) : Derives Γ (expand A)
  | logical {n : ℕ} {A : Original.Syntax n} (h : LogicalAxiom A) : Derives Γ A
  | mp {n : ℕ} {A B : Original.Syntax n} :
      Derives Γ (.imp A B) → Derives Γ A → Derives Γ B
  | ug {n : ℕ} {A : Original.Syntax (n + 1)} : Derives Γ A → Derives Γ (.all A)

/-- Derivability of an input formula means derivability of its expansion. -/
def Provable (Γ : Theory) {n : ℕ} (A : Original.Syntax n) : Prop :=
  Derives Γ (expand A)

theorem derives_isCore {Γ : Theory} {n : ℕ} {A : Original.Syntax n}
    (h : Derives Γ A) : IsCore A := by
  induction h with
  | hypothesis A _ => exact expand_isCore A
  | logical h => exact logicalAxiom_isCore h
  | mp _ _ ihAB _ => exact ihAB.2
  | ug _ ih => exact ih

/-- Soundness with globally valid theory axioms; unrestricted ug is sound here. -/
theorem derives_sound {Γ : Theory}
    (hΓ : ∀ n A, Γ n A → PsLogic.Valid A)
    {n : ℕ} {A : Original.Syntax n} (h : Derives Γ A) : PsLogic.Valid A := by
  induction h with
  | hypothesis A hA => exact expand_valid A (hΓ _ A hA)
  | logical hA => exact logicalAxiom_valid hA
  | mp _ _ ihAB ihA => exact fun ρ => ihAB ρ (ihA ρ)
  | ug _ ih => exact PsLogic.valid_generalization _ ih

theorem provable_sound {Γ : Theory}
    (hΓ : ∀ n A, Γ n A → PsLogic.Valid A)
    {n : ℕ} {A : Original.Syntax n} (h : Provable Γ A) : PsLogic.Valid A := by
  intro ρ
  exact (expand_eval A ρ).mp (derives_sound hΓ h ρ)

theorem provable_hypothesis {Γ : Theory} {n : ℕ} (A : Original.Syntax n)
    (h : Γ n A) : Provable Γ A := Derives.hypothesis A h

theorem provable_mp {Γ : Theory} {n : ℕ} {A B : Original.Syntax n}
    (hAB : Provable Γ (.imp A B)) (hA : Provable Γ A) : Provable Γ B :=
  Derives.mp hAB hA

theorem provable_ug {Γ : Theory} {n : ℕ} {A : Original.Syntax (n + 1)}
    (h : Provable Γ A) : Provable Γ (.all A) := Derives.ug h

theorem derives_weaken {Γ Δ : Theory} (hsub : ∀ n A, Γ n A → Δ n A)
    {n : ℕ} {A : Original.Syntax n} (h : Derives Γ A) : Derives Δ A := by
  induction h with
  | hypothesis A hA => exact Derives.hypothesis A (hsub _ A hA)
  | logical hA => exact Derives.logical hA
  | mp _ _ ihAB ihA => exact Derives.mp ihAB ihA
  | ug _ ih => exact Derives.ug ih

theorem provable_weaken {Γ Δ : Theory} (hsub : ∀ n A, Γ n A → Δ n A)
    {n : ℕ} {A : Original.Syntax n} (h : Provable Γ A) : Provable Δ A :=
  derives_weaken hsub h

/-- The five-line proof of A implies A on p. 188, using only k, s, and mp. -/
theorem implication_identity (Γ : Theory) {n : ℕ} (A : Original.Syntax n) :
    Provable Γ (.imp A A) := by
  have hS := Derives.logical (Γ := Γ) (LogicalAxiom.s A (.imp A A) A)
  have hK₁ := Derives.logical (Γ := Γ) (LogicalAxiom.k A (.imp A A))
  have hK₂ := Derives.logical (Γ := Γ) (LogicalAxiom.k A A)
  exact Derives.mp (Derives.mp hS hK₁) hK₂

theorem provable_instantiation {Γ : Theory} {n : ℕ} (A : Original.Syntax (n + 1))
    (t : Term n) (h : Provable Γ (.all A)) :
    Provable Γ (PsArithmetic.instantiate A t) :=
  Derives.mp (Derives.logical (LogicalAxiom.instantiate A t)) h

/-- Term reflexivity is derived from quantified variable reflexivity, rather
than installed as an additional axiom scheme. -/
theorem term_reflexivity (Γ : Theory) {n : ℕ} (t : Term n) :
    Provable Γ (.eq t t) := by
  have h : Provable Γ (Original.Syntax.all (n := n) (.eq (.var 0) (.var 0))) :=
    Derives.logical (LogicalAxiom.equalityReflexivity (n := n))
  exact provable_instantiation (.eq (.var 0) (.var 0)) t h

/-- Embed a closed sentence in a parameter scope without adding dependence. -/
def embedClosed : {n : ℕ} → Original.Syntax 0 → Original.Syntax n
  | 0, A => A
  | n + 1, A => PsLogic.liftFormula (embedClosed (n := n) A)

theorem embedClosed_valid : {n : ℕ} → (A : Original.Syntax 0) →
    PsLogic.Valid A → PsLogic.Valid (embedClosed (n := n) A)
  | 0, _, h => h
  | n + 1, A, h => by
      change PsLogic.Valid (PsLogic.liftFormula (embedClosed (n := n) A))
      exact PsLogic.valid_substitution _ _ (embedClosed_valid (n := n) A h)

/-- The previously checked closed arithmetic axiom family, available in each
parameter scope. P5 retains its documented correction. -/
def PsTheory : Theory := fun n A =>
  ∃ B : Original.Syntax 0, PsArithmetic.NonlogicalAxiom B ∧ A = embedClosed (n := n) B

theorem psTheory_valid (n : ℕ) (A : Original.Syntax n) (h : PsTheory n A) :
    PsLogic.Valid A := by
  rcases h with ⟨B, hB, rfl⟩
  exact embedClosed_valid B (PsLogic.arithmetic_axiom_valid hB)

theorem arithmetic_axiom_provable {A : Original.Syntax 0}
    (h : PsArithmetic.NonlogicalAxiom A) : Provable PsTheory A := by
  exact provable_hypothesis A ⟨A, h, rfl⟩

theorem ps_sound {n : ℕ} {A : Original.Syntax n} (h : Provable PsTheory A) :
    PsLogic.Valid A := provable_sound psTheory_valid h

theorem ps_sentence_sound {A : Original.Syntax 0} (h : Provable PsTheory A) :
    Original.eval A emptyEnv := ps_sound h emptyEnv

theorem ps_consistent {n : ℕ} (A : Original.Syntax n) :
    ¬ (Provable PsTheory A ∧ Provable PsTheory (.neg A)) := by
  intro h
  exact ps_sound h.2 (fun _ => 0) (ps_sound h.1 (fun _ => 0))

/-- Explicit sample arithmetic theorem: the universally closed zero-addition axiom. -/
theorem closed_add_zero_provable :
    Provable PsTheory (PsArithmetic.close PsArithmetic.p4) :=
  arithmetic_axiom_provable PsArithmetic.NonlogicalAxiom.ofP4

/-- A concrete false sentence is not syntactically provable. -/
theorem successor_zero_not_provable :
    ¬ Provable PsTheory (Original.Syntax.eq (n := 0) (.succ .zero) .zero) := by
  intro h
  have hf : (0 : ℕ) + 1 = 0 := ps_sentence_sound h
  omega

/-- Refute the literal p. 186 display A implies (B implies C).
The p. 223 scheme and the p. 186 examples instead use C = A. -/
theorem printed_K_counterexample :
    ¬ Original.eval (Original.Syntax.imp (n := 0) (.eq .zero .zero)
      (.imp (.eq .zero .zero) (.eq (.succ .zero) .zero))) emptyEnv := by
  intro h
  have hf : (0 : ℕ) + 1 = 0 := h rfl rfl
  omega

end PsCalculus
end YuTong.Presburger
