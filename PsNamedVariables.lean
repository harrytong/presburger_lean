module

public import PsProofCalculus

/-!
Named-variable foundations for Yasuhara pp. 199-210.
Names are natural numbers; quantifiers explicitly name the variable they bind.
The standard-model semantics is independent of the scoped translation.
This module does not yet translate Hilbert derivations in either direction.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger
namespace PsNamed

inductive NTerm where
  | zero : NTerm
  | var : ℕ → NTerm
  | succ : NTerm → NTerm
  | add : NTerm → NTerm → NTerm

inductive NFormula where
  | eq : NTerm → NTerm → NFormula
  | neg : NFormula → NFormula
  | conj : NFormula → NFormula → NFormula
  | disj : NFormula → NFormula → NFormula
  | imp : NFormula → NFormula → NFormula
  | iff : NFormula → NFormula → NFormula
  | ex : ℕ → NFormula → NFormula
  | all : ℕ → NFormula → NFormula

abbrev Assignment := ℕ → ℕ

def update (ρ : Assignment) (x v : ℕ) : Assignment :=
  fun y => if y = x then v else ρ y

theorem update_same (ρ : Assignment) (x v : ℕ) : update ρ x v x = v := by
  simp [update]

theorem update_other (ρ : Assignment) (x y v : ℕ) (h : y ≠ x) :
    update ρ x v y = ρ y := by
  simp [update, h]

theorem update_shadow (ρ : Assignment) (x v w : ℕ) :
    update (update ρ x v) x w = update ρ x w := by
  funext y
  by_cases h : y = x <;> simp [update, h]

theorem update_commute (ρ : Assignment) (x y v w : ℕ) (h : x ≠ y) :
    update (update ρ x v) y w = update (update ρ y w) x v := by
  funext z
  by_cases hz : z = x
  · subst z
    simp [update, h]
  · by_cases hy : z = y <;> simp [update, hz, hy, Ne.symm h]

def termEval : NTerm → Assignment → ℕ
  | .zero, _ => 0
  | .var x, ρ => ρ x
  | .succ t, ρ => termEval t ρ + 1
  | .add s t, ρ => termEval s ρ + termEval t ρ

def eval : NFormula → Assignment → Prop
  | .eq s t, ρ => termEval s ρ = termEval t ρ
  | .neg A, ρ => ¬ eval A ρ
  | .conj A B, ρ => eval A ρ ∧ eval B ρ
  | .disj A B, ρ => eval A ρ ∨ eval B ρ
  | .imp A B, ρ => eval A ρ → eval B ρ
  | .iff A B, ρ => eval A ρ ↔ eval B ρ
  | .ex x A, ρ => ∃ v, eval A (update ρ x v)
  | .all x A, ρ => ∀ v, eval A (update ρ x v)

def occurs (x : ℕ) : NTerm → Prop
  | .zero => False
  | .var y => x = y
  | .succ t => occurs x t
  | .add s t => occurs x s ∨ occurs x t

def free (x : ℕ) : NFormula → Prop
  | .eq s t => occurs x s ∨ occurs x t
  | .neg A => free x A
  | .conj A B => free x A ∨ free x B
  | .disj A B => free x A ∨ free x B
  | .imp A B => free x A ∨ free x B
  | .iff A B => free x A ∨ free x B
  | .ex y A => x ≠ y ∧ free x A
  | .all y A => x ≠ y ∧ free x A

theorem termEval_congr (t : NTerm) (ρ σ : Assignment)
    (h : ∀ x, occurs x t → ρ x = σ x) : termEval t ρ = termEval t σ := by
  revert h
  induction t with
  | zero => intro _; rfl
  | var x => intro h; exact h x rfl
  | succ t ih => intro h; exact congrArg (fun v : ℕ => v + 1) (ih h)
  | add s t ihs iht =>
      intro h
      exact congrArg₂ (fun a b : ℕ => a + b)
        (ihs (fun x hx => h x (Or.inl hx))) (iht (fun x hx => h x (Or.inr hx)))

theorem eval_congr : (A : NFormula) → (ρ σ : Assignment) →
    (∀ x, free x A → ρ x = σ x) → (eval A ρ ↔ eval A σ)
  | .eq s t, ρ, σ, h => by
      change (termEval s ρ = termEval t ρ) ↔ (termEval s σ = termEval t σ)
      rw [termEval_congr s ρ σ (fun x hx => h x (Or.inl hx)),
        termEval_congr t ρ σ (fun x hx => h x (Or.inr hx))]
  | .neg A, ρ, σ, h => not_congr (eval_congr A ρ σ h)
  | .conj A B, ρ, σ, h => and_congr
      (eval_congr A ρ σ (fun x hx => h x (Or.inl hx)))
      (eval_congr B ρ σ (fun x hx => h x (Or.inr hx)))
  | .disj A B, ρ, σ, h => or_congr
      (eval_congr A ρ σ (fun x hx => h x (Or.inl hx)))
      (eval_congr B ρ σ (fun x hx => h x (Or.inr hx)))
  | .imp A B, ρ, σ, h => by
      change (eval A ρ → eval B ρ) ↔ (eval A σ → eval B σ)
      rw [eval_congr A ρ σ (fun x hx => h x (Or.inl hx)),
        eval_congr B ρ σ (fun x hx => h x (Or.inr hx))]
  | .iff A B, ρ, σ, h => by
      change (eval A ρ ↔ eval B ρ) ↔ (eval A σ ↔ eval B σ)
      rw [eval_congr A ρ σ (fun x hx => h x (Or.inl hx)),
        eval_congr B ρ σ (fun x hx => h x (Or.inr hx))]
  | .ex y A, ρ, σ, h => by
      apply exists_congr
      intro v
      apply eval_congr A
      intro x hx
      by_cases hxy : x = y
      · subst x
        simp [update]
      · simp only [update, ite_eq_right hxy]
        exact h x ⟨hxy, hx⟩
  | .all y A, ρ, σ, h => by
      apply forall_congr'
      intro v
      apply eval_congr A
      intro x hx
      by_cases hxy : x = y
      · subst x
        simp [update]
      · simp only [update, ite_eq_right hxy]
        exact h x ⟨hxy, hx⟩

theorem termEval_update (t : NTerm) (ρ : Assignment) (x v : ℕ)
    (h : ¬ occurs x t) : termEval t (update ρ x v) = termEval t ρ := by
  apply termEval_congr
  intro y hy
  have hyx : y ≠ x := by
    intro he
    subst y
    exact h hy
  exact update_other ρ x y v hyx

theorem eval_update (A : NFormula) (ρ : Assignment) (x v : ℕ)
    (h : ¬ free x A) : eval A (update ρ x v) ↔ eval A ρ := by
  apply eval_congr
  intro y hy
  have hyx : y ≠ x := by
    intro he
    subst y
    exact h hy
  exact update_other ρ x y v hyx

def termSubst (x : ℕ) (t : NTerm) : NTerm → NTerm
  | .zero => .zero
  | .var y => if y = x then t else .var y
  | .succ s => .succ (termSubst x t s)
  | .add s u => .add (termSubst x t s) (termSubst x t u)

/-- Literal free-occurrence substitution. The FreeFor predicate below is
required before using its usual semantic substitution law. -/
def subst (x : ℕ) (t : NTerm) : NFormula → NFormula
  | .eq s u => .eq (termSubst x t s) (termSubst x t u)
  | .neg A => .neg (subst x t A)
  | .conj A B => .conj (subst x t A) (subst x t B)
  | .disj A B => .disj (subst x t A) (subst x t B)
  | .imp A B => .imp (subst x t A) (subst x t B)
  | .iff A B => .iff (subst x t A) (subst x t B)
  | .ex y A => if y = x then .ex y A else .ex y (subst x t A)
  | .all y A => if y = x then .all y A else .all y (subst x t A)

/-- The p. 203 side condition: no free occurrence being replaced is below
a binder for a variable occurring in the replacement term. -/
def FreeFor (x : ℕ) (t : NTerm) : NFormula → Prop
  | .eq _ _ => True
  | .neg A => FreeFor x t A
  | .conj A B => FreeFor x t A ∧ FreeFor x t B
  | .disj A B => FreeFor x t A ∧ FreeFor x t B
  | .imp A B => FreeFor x t A ∧ FreeFor x t B
  | .iff A B => FreeFor x t A ∧ FreeFor x t B
  | .ex y A => if y = x then True else FreeFor x t A ∧ (free x A → ¬ occurs y t)
  | .all y A => if y = x then True else FreeFor x t A ∧ (free x A → ¬ occurs y t)

theorem termSubst_eval (x : ℕ) (t s : NTerm) (ρ : Assignment) :
    termEval (termSubst x t s) ρ = termEval s (update ρ x (termEval t ρ)) := by
  induction s with
  | zero => rfl
  | var y => by_cases h : y = x <;> simp [termSubst, termEval, update, h]
  | succ s ih => simp only [termSubst, termEval, ih]
  | add s u ihs ihu => simp only [termSubst, termEval, ihs, ihu]

/-- The quantified case of the substitution lemma, including vacuous substitution. -/
theorem substitution_under_binder (A : NFormula) (ρ : Assignment) (x y v : ℕ)
    (t : NTerm) (hxy : x ≠ y) (hfree : free x A → ¬ occurs y t) :
    eval A (update (update ρ y v) x (termEval t (update ρ y v))) ↔
      eval A (update (update ρ x (termEval t ρ)) y v) := by
  classical
  rw [update_commute ρ x y (termEval t ρ) v hxy]
  by_cases hx : free x A
  · rw [termEval_update t ρ y v (hfree hx)]
  · exact (eval_update A (update ρ y v) x _ hx).trans
      (eval_update A (update ρ y v) x _ hx).symm

theorem subst_eval : (x : ℕ) → (t : NTerm) → (A : NFormula) → (ρ : Assignment) →
    FreeFor x t A → (eval (subst x t A) ρ ↔ eval A (update ρ x (termEval t ρ)))
  | x, t, .eq s u, ρ, _ => by
      simp only [subst, eval, termSubst_eval]
  | x, t, .neg A, ρ, h => not_congr (subst_eval x t A ρ h)
  | x, t, .conj A B, ρ, h => and_congr
      (subst_eval x t A ρ h.1) (subst_eval x t B ρ h.2)
  | x, t, .disj A B, ρ, h => or_congr
      (subst_eval x t A ρ h.1) (subst_eval x t B ρ h.2)
  | x, t, .imp A B, ρ, h => by
      change (eval (subst x t A) ρ → eval (subst x t B) ρ) ↔
        (eval A (update ρ x (termEval t ρ)) → eval B (update ρ x (termEval t ρ)))
      rw [subst_eval x t A ρ h.1, subst_eval x t B ρ h.2]
  | x, t, .iff A B, ρ, h => by
      change (eval (subst x t A) ρ ↔ eval (subst x t B) ρ) ↔
        (eval A (update ρ x (termEval t ρ)) ↔ eval B (update ρ x (termEval t ρ)))
      rw [subst_eval x t A ρ h.1, subst_eval x t B ρ h.2]
  | x, t, .ex y A, ρ, h => by
      by_cases hyx : y = x
      · subst y
        simp [subst, eval, update_shadow]
      · have hb : FreeFor x t A ∧ (free x A → ¬ occurs y t) := by
          simpa only [FreeFor, ite_eq_right hyx] using h
        simp only [subst, ite_eq_right hyx, eval]
        apply exists_congr
        intro v
        exact (subst_eval x t A (update ρ y v) hb.1).trans
          (substitution_under_binder A ρ x y v t (Ne.symm hyx) hb.2)
  | x, t, .all y A, ρ, h => by
      by_cases hyx : y = x
      · subst y
        simp [subst, eval, update_shadow]
      · have hb : FreeFor x t A ∧ (free x A → ¬ occurs y t) := by
          simpa only [FreeFor, ite_eq_right hyx] using h
        simp only [subst, ite_eq_right hyx, eval]
        apply forall_congr'
        intro v
        exact (subst_eval x t A (update ρ y v) hb.1).trans
          (substitution_under_binder A ρ x y v t (Ne.symm hyx) hb.2)

/-- A named binder overrides that name and shifts all remaining parameters. -/
def bindIndex {n : ℕ} (f : ℕ → Fin n) (x : ℕ) : ℕ → Fin (n + 1) :=
  fun y => if y = x then 0 else (f y).succ

def toScopedTerm {n : ℕ} (f : ℕ → Fin n) : NTerm → Term n
  | .zero => .zero
  | .var x => .var (f x)
  | .succ t => .succ (toScopedTerm f t)
  | .add s t => .add (toScopedTerm f s) (toScopedTerm f t)

def toScoped : {n : ℕ} → (ℕ → Fin n) → NFormula → Original.Syntax n
  | _, f, .eq s t => .eq (toScopedTerm f s) (toScopedTerm f t)
  | _, f, .neg A => .neg (toScoped f A)
  | _, f, .conj A B => .conj (toScoped f A) (toScoped f B)
  | _, f, .disj A B => .disj (toScoped f A) (toScoped f B)
  | _, f, .imp A B => .imp (toScoped f A) (toScoped f B)
  | _, f, .iff A B => .iff (toScoped f A) (toScoped f B)
  | _, f, .ex x A => .ex (toScoped (bindIndex f x) A)
  | _, f, .all x A => .all (toScoped (bindIndex f x) A)

/-- The p. 200 abbreviations, now on the named-variable syntax. -/
def expand : NFormula → NFormula
  | .eq s t => .eq s t
  | .neg A => .neg (expand A)
  | .imp A B => .imp (expand A) (expand B)
  | .conj A B => .neg (.imp (expand A) (.neg (expand B)))
  | .disj A B => .imp (.neg (expand A)) (expand B)
  | .iff A B =>
      .neg (.imp (.imp (expand A) (expand B)) (.neg (.imp (expand B) (expand A))))
  | .ex x A => .neg (.all x (.neg (expand A)))
  | .all x A => .all x (expand A)

/-- A syntactic equality: translation commutes with abbreviation expansion. -/
theorem toScoped_expand : {n : ℕ} → (f : ℕ → Fin n) → (A : NFormula) →
    toScoped f (expand A) = PsCalculus.expand (toScoped f A)
  | _, _, .eq _ _ => rfl
  | _, f, .neg A => by
      simp only [expand, toScoped, PsCalculus.expand, toScoped_expand f A]
  | _, f, .conj A B => by
      simp only [expand, toScoped, PsCalculus.expand, toScoped_expand f A, toScoped_expand f B]
  | _, f, .disj A B => by
      simp only [expand, toScoped, PsCalculus.expand, toScoped_expand f A, toScoped_expand f B]
  | _, f, .imp A B => by
      simp only [expand, toScoped, PsCalculus.expand, toScoped_expand f A, toScoped_expand f B]
  | _, f, .iff A B => by
      simp only [expand, toScoped, PsCalculus.expand, toScoped_expand f A, toScoped_expand f B]
  | _, f, .ex x A => by
      simp only [expand, toScoped, PsCalculus.expand, toScoped_expand (bindIndex f x) A]
  | _, f, .all x A => by
      simp only [expand, toScoped, PsCalculus.expand, toScoped_expand (bindIndex f x) A]

theorem bindIndex_eval {n : ℕ} (f : ℕ → Fin n) (x v : ℕ) (ρ : Env n) :
    (fun y => push v ρ (bindIndex f x y)) = update (fun y => ρ (f y)) x v := by
  funext y
  by_cases h : y = x <;> simp [bindIndex, update, h, push_zero, push_succ]

theorem toScopedTerm_eval {n : ℕ} (f : ℕ → Fin n) (t : NTerm) (ρ : Env n) :
    (toScopedTerm f t).eval ρ = termEval t (fun x => ρ (f x)) := by
  induction t with
  | zero => rfl
  | var x => rfl
  | succ t ih => simp only [toScopedTerm, Term.eval, termEval, ih]
  | add s t ihs iht => simp only [toScopedTerm, Term.eval, termEval, ihs, iht]

theorem toScoped_eval : {n : ℕ} → (f : ℕ → Fin n) → (A : NFormula) → (ρ : Env n) →
    (Original.eval (toScoped f A) ρ ↔ eval A (fun x => ρ (f x)))
  | _, f, .eq s t, ρ => by simp only [toScoped, Original.eval, eval, toScopedTerm_eval]
  | _, f, .neg A, ρ => not_congr (toScoped_eval f A ρ)
  | _, f, .conj A B, ρ => and_congr (toScoped_eval f A ρ) (toScoped_eval f B ρ)
  | _, f, .disj A B, ρ => or_congr (toScoped_eval f A ρ) (toScoped_eval f B ρ)
  | _, f, .imp A B, ρ => by
      change (Original.eval (toScoped f A) ρ → Original.eval (toScoped f B) ρ) ↔ _
      constructor
      · intro h ha
        exact (toScoped_eval f B ρ).mp (h ((toScoped_eval f A ρ).mpr ha))
      · intro h ha
        exact (toScoped_eval f B ρ).mpr (h ((toScoped_eval f A ρ).mp ha))
  | _, f, .iff A B, ρ => by
      change (Original.eval (toScoped f A) ρ ↔ Original.eval (toScoped f B) ρ) ↔ _
      constructor
      · intro h
        exact (toScoped_eval f A ρ).symm.trans (h.trans (toScoped_eval f B ρ))
      · intro h
        exact (toScoped_eval f A ρ).trans (h.trans (toScoped_eval f B ρ).symm)
  | _, f, .ex x A, ρ => by
      change (∃ v, Original.eval (toScoped (bindIndex f x) A) (push v ρ)) ↔ _
      apply exists_congr
      intro v
      rw [toScoped_eval, bindIndex_eval]
  | _, f, .all x A, ρ => by
      change (∀ v, Original.eval (toScoped (bindIndex f x) A) (push v ρ)) ↔ _
      apply forall_congr'
      intro v
      rw [toScoped_eval, bindIndex_eval]

/-- Semantic compatibility of named substitution with translation. This is
not yet a syntactic equation between the two substitution operations. -/
theorem translated_substitution_eval {n : ℕ} (f : ℕ → Fin n) (A : NFormula)
    (x : ℕ) (t : NTerm) (ρ : Env n) (h : FreeFor x t A) :
    Original.eval (toScoped f (subst x t A)) ρ ↔
      eval A (update (fun y => ρ (f y)) x ((toScopedTerm f t).eval ρ)) := by
  rw [toScoped_eval, toScopedTerm_eval]
  exact subst_eval x t A (fun y => ρ (f y)) h

/-- Agreement with the existing capture-avoiding indexed substitution,
at the level of evaluation. No syntactic commutation theorem is asserted. -/
theorem substitution_translation_eval {n : ℕ} (f : ℕ → Fin n) (A : NFormula)
    (x : ℕ) (t : NTerm) (ρ : Env n) (h : FreeFor x t A) :
    Original.eval (toScoped f (subst x t A)) ρ ↔
      Original.eval (PsArithmetic.instantiate (toScoped (bindIndex f x) A)
        (toScopedTerm f t)) ρ := by
  have hr : Original.eval (PsArithmetic.instantiate (toScoped (bindIndex f x) A)
      (toScopedTerm f t)) ρ ↔
      eval A (update (fun y => ρ (f y)) x ((toScopedTerm f t).eval ρ)) := by
    rw [PsArithmetic.instantiate_eval, toScoped_eval, bindIndex_eval]
  exact (translated_substitution_eval f A x t ρ h).trans hr.symm

theorem toScopedTerm_congr {n : ℕ} (t : NTerm) (f g : ℕ → Fin n)
    (h : ∀ x, occurs x t → f x = g x) : toScopedTerm f t = toScopedTerm g t := by
  revert h
  induction t with
  | zero => intro _; rfl
  | var x => intro h; exact congrArg Term.var (h x rfl)
  | succ t ih => intro h; exact congrArg Term.succ (ih h)
  | add s t ihs iht =>
      intro h
      exact congrArg₂ Term.add (ihs (fun x hx => h x (Or.inl hx)))
        (iht (fun x hx => h x (Or.inr hx)))

/-- The translation is syntactically independent of the map on nonfree names. -/
theorem toScoped_congr : {n : ℕ} → (A : NFormula) → (f g : ℕ → Fin n) →
    (∀ x, free x A → f x = g x) → toScoped f A = toScoped g A
  | _, .eq s t, f, g, h => congrArg₂ Original.Syntax.eq
      (toScopedTerm_congr s f g (fun x hx => h x (Or.inl hx)))
      (toScopedTerm_congr t f g (fun x hx => h x (Or.inr hx)))
  | _, .neg A, f, g, h => congrArg Original.Syntax.neg (toScoped_congr A f g h)
  | _, .conj A B, f, g, h => congrArg₂ Original.Syntax.conj
      (toScoped_congr A f g (fun x hx => h x (Or.inl hx)))
      (toScoped_congr B f g (fun x hx => h x (Or.inr hx)))
  | _, .disj A B, f, g, h => congrArg₂ Original.Syntax.disj
      (toScoped_congr A f g (fun x hx => h x (Or.inl hx)))
      (toScoped_congr B f g (fun x hx => h x (Or.inr hx)))
  | _, .imp A B, f, g, h => congrArg₂ Original.Syntax.imp
      (toScoped_congr A f g (fun x hx => h x (Or.inl hx)))
      (toScoped_congr B f g (fun x hx => h x (Or.inr hx)))
  | _, .iff A B, f, g, h => congrArg₂ Original.Syntax.iff
      (toScoped_congr A f g (fun x hx => h x (Or.inl hx)))
      (toScoped_congr B f g (fun x hx => h x (Or.inr hx)))
  | _, .ex y A, f, g, h => by
      apply congrArg Original.Syntax.ex
      apply toScoped_congr A
      intro x hx
      by_cases hxy : x = y
      · subst x
        simp [bindIndex]
      · simp only [bindIndex, ite_eq_right hxy]
        exact congrArg Fin.succ (h x ⟨hxy, hx⟩)
  | _, .all y A, f, g, h => by
      apply congrArg Original.Syntax.all
      apply toScoped_congr A
      intro x hx
      by_cases hxy : x = y
      · subst x
        simp [bindIndex]
      · simp only [bindIndex, ite_eq_right hxy]
        exact congrArg Fin.succ (h x ⟨hxy, hx⟩)

/-- The named-variable universal-instantiation law with its p. 203 side condition. -/
theorem forall_instantiation_valid (x : ℕ) (A : NFormula) (t : NTerm)
    (h : FreeFor x t A) (ρ : Assignment) : eval (.imp (.all x A) (subst x t A)) ρ := by
  intro hA
  exact (subst_eval x t A ρ h).mpr (hA (termEval t ρ))

/-- All variable names occurring in a term are strictly below this bound. -/
def termBound : NTerm → ℕ
  | .zero => 0
  | .var x => x + 1
  | .succ t => termBound t
  | .add s t => max (termBound s) (termBound t)

/-- Includes binder names as well as names in terms; no fixed finite alphabet
is imposed on the source language. -/
def nameBound : NFormula → ℕ
  | .eq s t => max (termBound s) (termBound t)
  | .neg A => nameBound A
  | .conj A B => max (nameBound A) (nameBound B)
  | .disj A B => max (nameBound A) (nameBound B)
  | .imp A B => max (nameBound A) (nameBound B)
  | .iff A B => max (nameBound A) (nameBound B)
  | .ex x A => max (x + 1) (nameBound A)
  | .all x A => max (x + 1) (nameBound A)

theorem occurs_lt_termBound : (t : NTerm) → (x : ℕ) → occurs x t → x < termBound t
  | .zero, _, h => False.elim h
  | .var y, x, h => by
      change x = y at h
      subst x
      exact Nat.lt_succ_self y
  | .succ t, x, h => occurs_lt_termBound t x h
  | .add s t, x, h => by
      rcases h with hs | ht
      · exact Nat.lt_of_lt_of_le (occurs_lt_termBound s x hs) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (occurs_lt_termBound t x ht) (Nat.le_max_right _ _)

theorem free_lt_nameBound : (A : NFormula) → (x : ℕ) → free x A → x < nameBound A
  | .eq s t, x, h => by
      rcases h with hs | ht
      · exact Nat.lt_of_lt_of_le (occurs_lt_termBound s x hs) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (occurs_lt_termBound t x ht) (Nat.le_max_right _ _)
  | .neg A, x, h => free_lt_nameBound A x h
  | .conj A B, x, h => by
      rcases h with ha | hb
      · exact Nat.lt_of_lt_of_le (free_lt_nameBound A x ha) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (free_lt_nameBound B x hb) (Nat.le_max_right _ _)
  | .disj A B, x, h => by
      rcases h with ha | hb
      · exact Nat.lt_of_lt_of_le (free_lt_nameBound A x ha) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (free_lt_nameBound B x hb) (Nat.le_max_right _ _)
  | .imp A B, x, h => by
      rcases h with ha | hb
      · exact Nat.lt_of_lt_of_le (free_lt_nameBound A x ha) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (free_lt_nameBound B x hb) (Nat.le_max_right _ _)
  | .iff A B, x, h => by
      rcases h with ha | hb
      · exact Nat.lt_of_lt_of_le (free_lt_nameBound A x ha) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (free_lt_nameBound B x hb) (Nat.le_max_right _ _)
  | .ex y A, x, h =>
      Nat.lt_of_lt_of_le (free_lt_nameBound A x h.2) (Nat.le_max_right _ _)
  | .all y A, x, h =>
      Nat.lt_of_lt_of_le (free_lt_nameBound A x h.2) (Nat.le_max_right _ _)

/-- A total map with a nonempty target. The modulo fallback affects no free
name in A, as canonicalIndex_of_free proves. -/
def canonicalIndex (A : NFormula) (x : ℕ) : Fin (nameBound A + 1) :=
  ⟨x % (nameBound A + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem canonicalIndex_of_free (A : NFormula) (x : ℕ) (h : free x A) :
    (canonicalIndex A x).val = x := by
  exact Nat.mod_eq_of_lt (Nat.lt_trans (free_lt_nameBound A x h) (Nat.lt_succ_self _))

def compile (A : NFormula) : Original.Syntax (nameBound A + 1) :=
  toScoped (canonicalIndex A) A

theorem compile_eval (A : NFormula) (ρ : Assignment) :
    Original.eval (compile A) (fun i => ρ i.val) ↔ eval A ρ := by
  apply (toScoped_eval (canonicalIndex A) A (fun i => ρ i.val)).trans
  apply eval_congr
  intro x hx
  exact congrArg ρ (canonicalIndex_of_free A x hx)

theorem compile_valid_iff (A : NFormula) :
    PsLogic.Valid (compile A) ↔ ∀ ρ : Assignment, eval A ρ := by
  constructor
  · intro h ρ
    exact (compile_eval A ρ).mp (h (fun i => ρ i.val))
  · intro h ρ
    exact (toScoped_eval (canonicalIndex A) A ρ).mpr (h (fun x => ρ (canonicalIndex A x)))

/-- Universal closure in the indexed syntax is equivalent to validity at
every assignment. The reverse direction needs the decomposition of an Env. -/
theorem close_truth_iff_valid : {n : ℕ} → (A : Original.Syntax n) →
    (Original.eval (PsArithmetic.close A) emptyEnv ↔ PsLogic.Valid A)
  | 0, A => by
      constructor
      · exact PsLogic.closed_truth_valid A
      · intro h
        exact h emptyEnv
  | n + 1, A => by
      change Original.eval (PsArithmetic.close (.all A)) emptyEnv ↔ PsLogic.Valid A
      rw [close_truth_iff_valid (.all A)]
      constructor
      · intro h ρ
        have he : push (ρ 0) (fun i : Fin n => ρ i.succ) = ρ := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> rfl
        have hv := h (fun i : Fin n => ρ i.succ) (ρ 0)
        rw [he] at hv
        exact hv
      · intro h ρ v
        exact h (push v ρ)

/-- The universal closure of a named formula, translated to a closed indexed sentence. -/
def compileClosure (A : NFormula) : Original.Syntax 0 := PsArithmetic.close (compile A)

theorem compileClosure_eval (A : NFormula) :
    Original.eval (compileClosure A) emptyEnv ↔ ∀ ρ : Assignment, eval A ρ :=
  (close_truth_iff_valid (compile A)).trans (compile_valid_iff A)

theorem closed_compileClosure_eval (A : NFormula) (hclosed : ∀ x, ¬ free x A)
    (ρ : Assignment) : Original.eval (compileClosure A) emptyEnv ↔ eval A ρ := by
  rw [compileClosure_eval]
  constructor
  · intro h
    exact h ρ
  · intro h σ
    exact (eval_congr A ρ σ (fun x hx => False.elim (hclosed x hx))).mp h

/-- The existing proof calculus can now certify a named formula's truth via
its compiled closure. This is a soundness corollary, not completeness. -/
theorem provable_compileClosure_sound (A : NFormula)
    (h : PsCalculus.Provable PsCalculus.PsTheory (compileClosure A)) :
    ∀ ρ : Assignment, eval A ρ :=
  (compileClosure_eval A).mp (PsCalculus.ps_sentence_sound h)

/-- Rebinding a name overrides its earlier index, including under shadowing. -/
theorem bindIndex_shadow {n : ℕ} (f : ℕ → Fin n) (x : ℕ) :
    bindIndex (bindIndex f x) x x = 0 := by
  simp [bindIndex]

/-- Syntactic check: a repeated binder resolves the occurrence to the inner binder. -/
theorem shadowing_translation {n : ℕ} (f : ℕ → Fin n) (x : ℕ) :
    toScoped f (.all x (.ex x (.eq (.var x) .zero))) =
      Original.Syntax.all (.ex (.eq (.var 0) .zero)) := by
  simp [toScoped, toScopedTerm, bindIndex]

/-- Substitution of y for free x in forall y, x = y is forbidden. -/
theorem capture_not_freeFor :
    ¬ FreeFor 0 (.var 1) (.all 1 (.eq (.var 0) (.var 1))) := by
  simp [FreeFor, free, occurs]

/-- Without FreeFor, literal substitution can change meaning by capturing y. -/
theorem capture_changes_meaning :
    eval (subst 0 (.var 1) (.all 1 (.eq (.var 0) (.var 1)))) (fun _ => 0) ∧
      ¬ eval (.all 1 (.eq (.var 0) (.var 1))) (update (fun _ => 0) 0 0) := by
  constructor
  · simp [subst, termSubst, eval, termEval, update]
  · intro h
    have h1 := h 1
    norm_num [eval, termEval, update] at h1

/-- A binder for the substituted variable blocks replacement below that binder. -/
theorem substitution_stops_at_binder (x : ℕ) (t : NTerm) (A : NFormula) :
    subst x t (.all x A) = .all x A := by
  simp [subst]

end PsNamed
end YuTong.Presburger
