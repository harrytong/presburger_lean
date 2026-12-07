module

public import PsArithmeticAxioms

/-!
Logical semantic foundations for the existing additive syntax.
These are proved laws and rules for natural-number semantics, not a claimed
transcription of Yasuhara's logical axioms or a definition of Ps derivability.
In particular, Entails is semantic consequence, not a syntactic proof relation.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger
namespace PsLogic

/-- Truth under every assignment in the standard natural-number model. -/
def Valid {n : ℕ} (A : Original.Syntax n) : Prop :=
  ∀ ρ : Env n, Original.eval A ρ

/-- Pointwise semantic consequence from a context of formulas. -/
def Entails {n : ℕ} (Γ : Original.Syntax n → Prop) (A : Original.Syntax n) : Prop :=
  ∀ ρ : Env n, (∀ B, Γ B → Original.eval B ρ) → Original.eval A ρ

/-- Add a fresh variable at zero; the formula does not depend on that variable. -/
def liftFormula {n : ℕ} (A : Original.Syntax n) : Original.Syntax (n + 1) :=
  PsArithmetic.subst (fun i : Fin n => Term.var i.succ) A

theorem liftFormula_eval {n : ℕ} (A : Original.Syntax n) (x : ℕ) (ρ : Env n) :
    Original.eval (liftFormula A) (push x ρ) ↔ Original.eval A ρ := by
  unfold liftFormula
  rw [PsArithmetic.subst_eval]
  rfl

/-- Every assumption is shifted before generalizing over a fresh variable. -/
def liftContext {n : ℕ} (Γ : Original.Syntax n → Prop) : Original.Syntax (n + 1) → Prop :=
  fun B => ∃ A, Γ A ∧ B = liftFormula A

theorem valid_entails {n : ℕ} (Γ : Original.Syntax n → Prop) (A : Original.Syntax n)
    (h : Valid A) : Entails Γ A := by
  intro ρ _
  exact h ρ

theorem entails_assumption {n : ℕ} (Γ : Original.Syntax n → Prop) (A : Original.Syntax n)
    (h : Γ A) : Entails Γ A := by
  intro ρ hΓ
  exact hΓ A h

theorem entails_weaken {n : ℕ} (Γ Δ : Original.Syntax n → Prop) (A : Original.Syntax n)
    (hsub : ∀ B, Γ B → Δ B) (h : Entails Γ A) : Entails Δ A := by
  intro ρ hΔ
  exact h ρ (fun B hB => hΔ B (hsub B hB))

theorem entails_modusPonens {n : ℕ} (Γ : Original.Syntax n → Prop) (A B : Original.Syntax n)
    (hab : Entails Γ (.imp A B)) (ha : Entails Γ A) : Entails Γ B := by
  intro ρ hΓ
  exact hab ρ hΓ (ha ρ hΓ)

theorem valid_substitution {n m : ℕ} (A : Original.Syntax n) (σ : Fin n → Term m)
    (h : Valid A) : Valid (PsArithmetic.subst σ A) := by
  intro ρ
  exact (PsArithmetic.subst_eval σ A ρ).mpr (h (fun i => (σ i).eval ρ))

/-- The fresh quantified variable is absent from every unshifted assumption. -/
theorem entails_generalization {n : ℕ} (Γ : Original.Syntax n → Prop)
    (A : Original.Syntax (n + 1)) (h : Entails (liftContext Γ) A) :
    Entails Γ (.all A) := by
  intro ρ hΓ
  change ∀ x, Original.eval A (push x ρ)
  intro x
  apply h (push x ρ)
  intro B hB
  rcases hB with ⟨C, hC, rfl⟩
  exact (liftFormula_eval C x ρ).mpr (hΓ C hC)

theorem valid_generalization {n : ℕ} (A : Original.Syntax (n + 1)) (h : Valid A) :
    Valid (.all A) := by
  intro ρ
  change ∀ x, Original.eval A (push x ρ)
  exact fun x => h (push x ρ)

theorem forall_instantiation_valid {n : ℕ} (A : Original.Syntax (n + 1)) (t : Term n) :
    Valid (.imp (.all A) (PsArithmetic.instantiate A t)) := by
  intro ρ
  change (∀ x, Original.eval A (push x ρ)) → Original.eval (PsArithmetic.instantiate A t) ρ
  intro h
  exact (PsArithmetic.instantiate_eval A t ρ).mpr (h (t.eval ρ))

theorem exists_introduction_valid {n : ℕ} (A : Original.Syntax (n + 1)) (t : Term n) :
    Valid (.imp (PsArithmetic.instantiate A t) (.ex A)) := by
  intro ρ h
  exact ⟨t.eval ρ, (PsArithmetic.instantiate_eval A t ρ).mp h⟩

theorem equality_reflexive_valid {n : ℕ} (t : Term n) : Valid (.eq t t) := by
  intro ρ
  rfl

theorem equality_substitution_valid {n : ℕ} (A : Original.Syntax (n + 1)) (s t : Term n) :
    Valid (.imp (.eq s t) (.iff (PsArithmetic.instantiate A s) (PsArithmetic.instantiate A t))) := by
  intro ρ h
  change s.eval ρ = t.eval ρ at h
  change Original.eval (PsArithmetic.instantiate A s) ρ ↔ Original.eval (PsArithmetic.instantiate A t) ρ
  rw [PsArithmetic.instantiate_eval, PsArithmetic.instantiate_eval, h]

theorem successor_congruence_valid {n : ℕ} (s t : Term n) :
    Valid (.imp (.eq s t) (.eq (.succ s) (.succ t))) := by
  intro ρ h
  exact congrArg (fun x : ℕ => x + 1) h

theorem addition_congruence_valid {n : ℕ} (s t u v : Term n) :
    Valid (.imp (.eq s t) (.imp (.eq u v) (.eq (.add s u) (.add t v)))) := by
  intro ρ hst huv
  change s.eval ρ = t.eval ρ at hst
  change u.eval ρ = v.eval ρ at huv
  change s.eval ρ + u.eval ρ = t.eval ρ + v.eval ρ
  rw [hst, huv]

/-- A propositional law, not yet designated as a textbook axiom. -/
theorem implication_K_valid {n : ℕ} (A B : Original.Syntax n) :
    Valid (.imp A (.imp B A)) := by
  intro ρ ha _
  exact ha

theorem implication_S_valid {n : ℕ} (A B C : Original.Syntax n) :
    Valid (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))) := by
  intro ρ h hAB hA
  exact h hA (hAB hA)

theorem classical_contraposition_valid {n : ℕ} (A B : Original.Syntax n) :
    Valid (.imp (.imp (.neg B) (.neg A)) (.imp A B)) := by
  classical
  intro ρ h hA
  by_contra hB
  exact h hB hA

theorem forall_distribution_valid {n : ℕ} (A B : Original.Syntax (n + 1)) :
    Valid (.imp (.all (.imp A B)) (.imp (.all A) (.all B))) := by
  intro ρ h hA x
  exact h x (hA x)

/-- Shifting A is the explicit variable-freshness condition. -/
theorem forall_fresh_implication_valid {n : ℕ} (A : Original.Syntax n)
    (B : Original.Syntax (n + 1)) :
    Valid (.imp (.all (.imp (liftFormula A) B)) (.imp A (.all B))) := by
  intro ρ h hA x
  exact h x ((liftFormula_eval A x ρ).mpr hA)

/-- Existential elimination likewise requires the conclusion to be fresh. -/
theorem exists_fresh_elimination_valid {n : ℕ} (A : Original.Syntax (n + 1))
    (B : Original.Syntax n) :
    Valid (.imp (.all (.imp A (liftFormula B))) (.imp (.ex A) B)) := by
  intro ρ h hA
  rcases hA with ⟨x, hx⟩
  exact (liftFormula_eval B x ρ).mp (h x hx)

theorem forall_congruence_valid {n : ℕ} (A B : Original.Syntax (n + 1))
    (h : Valid (.iff A B)) : Valid (.iff (.all A) (.all B)) := by
  intro ρ
  change (∀ x, Original.eval A (push x ρ)) ↔ ∀ x, Original.eval B (push x ρ)
  exact forall_congr' (fun x => h (push x ρ))

theorem exists_congruence_valid {n : ℕ} (A B : Original.Syntax (n + 1))
    (h : Valid (.iff A B)) : Valid (.iff (.ex A) (.ex B)) := by
  intro ρ
  change (∃ x, Original.eval A (push x ρ)) ↔ ∃ x, Original.eval B (push x ρ)
  exact exists_congr (fun x => h (push x ρ))

/-- A closed formula's truth at emptyEnv gives validity at every empty assignment. -/
theorem closed_truth_valid (A : Original.Syntax 0) (h : Original.eval A emptyEnv) :
    Valid A := by
  intro ρ
  have he : ρ = emptyEnv := by
    funext i
    exact Fin.elim0 i
  rw [he]
  exact h

theorem arithmetic_axiom_valid {A : Original.Syntax 0} (h : PsArithmetic.NonlogicalAxiom A) :
    Valid A := closed_truth_valid A (PsArithmetic.nonlogicalAxiom_valid h)

/-- Pointwise truth cannot be generalized without controlling free variables. -/
theorem pointwise_generalization_counterexample :
    Original.eval (Original.Syntax.eq (Term.var 0) Term.zero) (push 0 emptyEnv) ∧
      ¬ Original.eval (Original.Syntax.all (.eq (.var 0) .zero)) emptyEnv := by
  constructor
  · rfl
  · intro h
    have h1 : (1 : ℕ) = 0 := h 1
    omega

end PsLogic
end YuTong.Presburger
