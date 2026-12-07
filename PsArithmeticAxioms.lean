module

public import OriginalLanguage

/-!
Nonlogical arithmetic axioms for the additive Ps language.
Source: Yasuhara pp. 267-268, 276 and 285, read from supplied page images.
P5 uses the documented correction x + S(y) = S(x + y); the printed
x + S(x) variant is preserved separately and refuted in the standard model.
This module defines syntax and proves standard-model validity of the axioms.
It does not yet define a derivation calculus or prove Ps completeness.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger
namespace PsArithmetic

/-- Simultaneous replacement of the free variables of a term. -/
def substTerm {n m : ℕ} (σ : Fin n → Term m) : Term n → Term m
  | .zero => .zero
  | .var i => σ i
  | .succ t => .succ (substTerm σ t)
  | .add s t => .add (substTerm σ s) (substTerm σ t)

theorem substTerm_eval {n m : ℕ} (σ : Fin n → Term m) (t : Term n) (ρ : Env m) :
    (substTerm σ t).eval ρ = t.eval (fun i => (σ i).eval ρ) := by
  induction t with
  | zero => rfl
  | var i => rfl
  | succ t ih => simp only [substTerm, Term.eval, ih]
  | add s t ihs iht => simp only [substTerm, Term.eval, ihs, iht]

/-- Under a quantifier, keep the newly bound variable and shift replacements. -/
def liftSubst {n m : ℕ} (σ : Fin n → Term m) : Fin (n + 1) → Term (m + 1) :=
  Fin.cases (.var 0) (fun i => (σ i).rename Fin.succ)

theorem liftSubst_eval {n m : ℕ} (σ : Fin n → Term m) (x : ℕ) (ρ : Env m) :
    (fun i => (liftSubst σ i).eval (push x ρ)) =
      push x (fun i => (σ i).eval ρ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change ((σ j).rename Fin.succ).eval (push x ρ) = (σ j).eval ρ
    rw [Term.eval_rename]
    rfl

/-- Capture-avoiding substitution in the existing equality-only syntax. -/
def subst : {n m : ℕ} → (Fin n → Term m) → Original.Syntax n → Original.Syntax m
  | _, _, σ, .eq s t => .eq (substTerm σ s) (substTerm σ t)
  | _, _, σ, .neg p => .neg (subst σ p)
  | _, _, σ, .conj p q => .conj (subst σ p) (subst σ q)
  | _, _, σ, .disj p q => .disj (subst σ p) (subst σ q)
  | _, _, σ, .imp p q => .imp (subst σ p) (subst σ q)
  | _, _, σ, .iff p q => .iff (subst σ p) (subst σ q)
  | _, _, σ, .ex p => .ex (subst (liftSubst σ) p)
  | _, _, σ, .all p => .all (subst (liftSubst σ) p)

theorem subst_eval : {n m : ℕ} → (σ : Fin n → Term m) →
    (f : Original.Syntax n) → (ρ : Env m) →
    Original.eval (subst σ f) ρ ↔ Original.eval f (fun i => (σ i).eval ρ)
  | _, _, σ, .eq s t, ρ => by
      simp only [subst, Original.eval, substTerm_eval]
  | _, _, σ, .neg p, ρ => not_congr (subst_eval σ p ρ)
  | _, _, σ, .conj p q, ρ => and_congr (subst_eval σ p ρ) (subst_eval σ q ρ)
  | _, _, σ, .disj p q, ρ => or_congr (subst_eval σ p ρ) (subst_eval σ q ρ)
  | _, _, σ, .imp p q, ρ => by
      change (Original.eval (subst σ p) ρ → Original.eval (subst σ q) ρ) ↔ _
      constructor
      · intro h hp
        exact (subst_eval σ q ρ).mp (h ((subst_eval σ p ρ).mpr hp))
      · intro h hp
        exact (subst_eval σ q ρ).mpr (h ((subst_eval σ p ρ).mp hp))
  | _, _, σ, .iff p q, ρ => by
      change (Original.eval (subst σ p) ρ ↔ Original.eval (subst σ q) ρ) ↔ _
      constructor
      · intro h
        exact (subst_eval σ p ρ).symm.trans (h.trans (subst_eval σ q ρ))
      · intro h
        exact (subst_eval σ p ρ).trans (h.trans (subst_eval σ q ρ).symm)
  | _, _, σ, .ex p, ρ => by
      change (∃ x, Original.eval (subst (liftSubst σ) p) (push x ρ)) ↔
        ∃ x, Original.eval p (push x (fun i => (σ i).eval ρ))
      apply exists_congr
      intro x
      rw [subst_eval, liftSubst_eval]
  | _, _, σ, .all p, ρ => by
      change (∀ x, Original.eval (subst (liftSubst σ) p) (push x ρ)) ↔
        ∀ x, Original.eval p (push x (fun i => (σ i).eval ρ))
      apply forall_congr'
      intro x
      rw [subst_eval, liftSubst_eval]

/-- Replace distinguished variable zero by a term, retaining the parameters. -/
def instantiate {n : ℕ} (A : Original.Syntax (n + 1)) (t : Term n) : Original.Syntax n :=
  subst (Fin.cases t (fun i => Term.var i)) A

theorem instantiate_eval {n : ℕ} (A : Original.Syntax (n + 1)) (t : Term n) (ρ : Env n) :
    Original.eval (instantiate A t) ρ ↔ Original.eval A (push (t.eval ρ) ρ) := by
  unfold instantiate
  rw [subst_eval]
  have he : (fun i : Fin (n + 1) =>
      (Fin.cases (motive := fun _ => Term n) t (fun j => Term.var j) i).eval ρ) =
      push (t.eval ρ) ρ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [he]

/-- Substitute S(x) for the distinguished free variable x, leaving parameters fixed. -/
def successorInstance {n : ℕ} (A : Original.Syntax (n + 1)) : Original.Syntax (n + 1) :=
  subst (Fin.cases (.succ (.var 0)) (fun i => Term.var i.succ)) A

theorem successorInstance_eval {n : ℕ} (A : Original.Syntax (n + 1)) (x : ℕ) (ρ : Env n) :
    Original.eval (successorInstance A) (push x ρ) ↔
      Original.eval A (push (x + 1) ρ) := by
  unfold successorInstance
  rw [subst_eval]
  have he :
      (fun i : Fin (n + 1) =>
        (Fin.cases (motive := fun _ => Term (n + 1))
          (.succ (.var 0)) (fun j => Term.var j.succ) i).eval (push x ρ)) =
        push (x + 1) ρ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [he]

/-- All free parameters are universally closed; index zero is closed first. -/
def close : {n : ℕ} → Original.Syntax n → Original.Syntax 0
  | 0, f => f
  | _n + 1, f => close (Original.Syntax.all f)

theorem close_valid : {n : ℕ} → (f : Original.Syntax n) →
    (∀ ρ : Env n, Original.eval f ρ) → Original.eval (close f) emptyEnv
  | 0, _f, h => h emptyEnv
  | _ + 1, f, h => close_valid (.all f) (fun ρ x => h (push x ρ))

/-- P1, retained although it is an instance of equality congruence. -/
def p1 : Original.Syntax 2 :=
  .imp (.eq (.var 0) (.var 1)) (.eq (.succ (.var 0)) (.succ (.var 1)))

def p2 : Original.Syntax 2 :=
  .imp (.eq (.succ (.var 0)) (.succ (.var 1))) (.eq (.var 0) (.var 1))

def p3 : Original.Syntax 1 := .neg (.eq (.succ (.var 0)) .zero)

def p4 : Original.Syntax 1 := .eq (.add (.var 0) .zero) (.var 0)

/-- Corrected P5, matching Q5 on p. 276. -/
def p5 : Original.Syntax 2 :=
  .eq (.add (.var 0) (.succ (.var 1))) (.succ (.add (.var 0) (.var 1)))

/-- Literal P5 displayed on p. 268; it is not included in the axiom family. -/
def printedP5 : Original.Syntax 2 :=
  .eq (.add (.var 0) (.succ (.var 0))) (.succ (.add (.var 0) (.var 1)))

/-- First-order induction schema, allowing additional free parameters. -/
def p8 {n : ℕ} (A : Original.Syntax (n + 1)) : Original.Syntax n :=
  .imp (instantiate A .zero)
    (.imp (.all (.imp A (successorInstance A))) (.all A))

theorem p1_valid (ρ : Env 2) : Original.eval p1 ρ := by
  change ρ 0 = ρ 1 → ρ 0 + 1 = ρ 1 + 1
  intro h
  exact congrArg (fun x : ℕ => x + 1) h

theorem p2_valid (ρ : Env 2) : Original.eval p2 ρ := by
  change ρ 0 + 1 = ρ 1 + 1 → ρ 0 = ρ 1
  omega

theorem p3_valid (ρ : Env 1) : Original.eval p3 ρ := by
  change ¬ ρ 0 + 1 = 0
  omega

theorem p4_valid (ρ : Env 1) : Original.eval p4 ρ := by
  change ρ 0 + 0 = ρ 0
  exact Nat.add_zero (ρ 0)

theorem p5_valid (ρ : Env 2) : Original.eval p5 ρ := by
  change ρ 0 + (ρ 1 + 1) = (ρ 0 + ρ 1) + 1
  exact (Nat.add_assoc (ρ 0) (ρ 1) 1).symm

/-- At x=0 and y=1, literal P5 says 1=2. -/
theorem printedP5_counterexample :
    ¬ Original.eval printedP5 (push 0 (push 1 emptyEnv)) := by
  change ¬ (0 + (0 + 1) = (0 + 1) + 1)
  decide

theorem p8_valid {n : ℕ} (A : Original.Syntax (n + 1)) (ρ : Env n) :
    Original.eval (p8 A) ρ := by
  change Original.eval (instantiate A .zero) ρ →
    (∀ x, Original.eval A (push x ρ) → Original.eval (successorInstance A) (push x ρ)) →
    ∀ x, Original.eval A (push x ρ)
  intro hbase hstep x
  have hzero : Original.eval A (push 0 ρ) :=
    (instantiate_eval A .zero ρ).mp hbase
  induction x with
  | zero => exact hzero
  | succ x ih => exact (successorInstance_eval A x ρ).mp (hstep x ih)

/-- Occurrence of a variable in an additive term. -/
def termOccurs {n : ℕ} (i : Fin n) : Term n → Prop
  | .zero => False
  | .var j => i = j
  | .succ t => termOccurs i t
  | .add s t => termOccurs i s ∨ termOccurs i t

/-- Free occurrence, accounting for the fresh variable under each quantifier. -/
def freeOccurs : {n : ℕ} → Fin n → Original.Syntax n → Prop
  | _, i, .eq s t => termOccurs i s ∨ termOccurs i t
  | _, i, .neg p => freeOccurs i p
  | _, i, .conj p q => freeOccurs i p ∨ freeOccurs i q
  | _, i, .disj p q => freeOccurs i p ∨ freeOccurs i q
  | _, i, .imp p q => freeOccurs i p ∨ freeOccurs i q
  | _, i, .iff p q => freeOccurs i p ∨ freeOccurs i q
  | _, i, .ex p => freeOccurs i.succ p
  | _, i, .all p => freeOccurs i.succ p

/-- The universally closed nonlogical axiom family. P6 and P7 are absent.
The free-occurrence condition follows the wording of P8 on p. 268. -/
inductive NonlogicalAxiom : Original.Syntax 0 → Prop where
  | ofP1 : NonlogicalAxiom (close p1)
  | ofP2 : NonlogicalAxiom (close p2)
  | ofP3 : NonlogicalAxiom (close p3)
  | ofP4 : NonlogicalAxiom (close p4)
  | ofP5 : NonlogicalAxiom (close p5)
  | ofP8 {n : ℕ} (A : Original.Syntax (n + 1)) (hfree : freeOccurs 0 A) :
      NonlogicalAxiom (close (p8 A))

/-- Standard-model validity of the nonlogical axioms, not proof-system soundness. -/
theorem nonlogicalAxiom_valid {f : Original.Syntax 0} (h : NonlogicalAxiom f) :
    Original.eval f emptyEnv := by
  cases h with
  | ofP1 => exact close_valid p1 p1_valid
  | ofP2 => exact close_valid p2 p2_valid
  | ofP3 => exact close_valid p3 p3_valid
  | ofP4 => exact close_valid p4 p4_valid
  | ofP5 => exact close_valid p5 p5_valid
  | ofP8 A _ => exact close_valid (p8 A) (p8_valid A)

end PsArithmetic
end YuTong.Presburger
