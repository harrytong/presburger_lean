module

public import PsNamedVariables

/-!
Syntactic substitution compatibility for the named-variable translation.
Source convention: Yasuhara pp. 202-203 (substitution and free-for), p. 223
(universal instantiation). All equalities below are equalities of syntax.
This module does not define or translate a complete named Hilbert calculus.
Lean compilation and kernel axiom inspection are pending.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger
namespace PsNamed

theorem toScopedTerm_rename {n m : ℕ} (f : ℕ → Fin n) (r : Fin n → Fin m)
    (t : NTerm) :
    (toScopedTerm f t).rename r = toScopedTerm (fun z => r (f z)) t := by
  induction t with
  | zero => rfl
  | var z => rfl
  | succ t ih => exact congrArg Term.succ ih
  | add s t ihs iht => exact congrArg₂ Term.add ihs iht

/-- A binder shifts a replacement term when its name does not occur in it. -/
theorem toScopedTerm_bind_fresh {n : ℕ} (g : ℕ → Fin n) (y : ℕ) (t : NTerm)
    (h : ¬ occurs y t) :
    (toScopedTerm g t).rename Fin.succ = toScopedTerm (bindIndex g y) t := by
  rw [toScopedTerm_rename]
  apply toScopedTerm_congr
  intro z hz
  have hzy : z ≠ y := by
    intro he
    subst z
    exact h hz
  simp [bindIndex, hzy]

/-- Simultaneous indexed substitution depends only on occurring named variables. -/
theorem substTerm_toScopedTerm {n m : ℕ} (t : NTerm) (f : ℕ → Fin n)
    (g : ℕ → Fin m) (σ : Fin n → Term m)
    (h : ∀ z, occurs z t → σ (f z) = .var (g z)) :
    PsArithmetic.substTerm σ (toScopedTerm f t) = toScopedTerm g t := by
  revert h
  induction t with
  | zero => intro _; rfl
  | var z => intro h; exact h z rfl
  | succ t ih => intro h; exact congrArg Term.succ (ih h)
  | add s t ihs iht =>
      intro h
      exact congrArg₂ Term.add
        (ihs (fun z hz => h z (Or.inl hz)))
        (iht (fun z hz => h z (Or.inr hz)))

theorem liftSubst_bind_agreement {n m : ℕ} (f : ℕ → Fin n) (g : ℕ → Fin m)
    (σ : Fin n → Term m) (y : ℕ) (A : NFormula)
    (h : ∀ z, free z (.all y A) → σ (f z) = .var (g z)) :
    ∀ z, free z A →
      PsArithmetic.liftSubst σ (bindIndex f y z) = .var (bindIndex g y z) := by
  intro z hz
  by_cases hzy : z = y
  · subst z
    simp [bindIndex, PsArithmetic.liftSubst]
  · simp only [bindIndex, ite_eq_right hzy]
    change (σ (f z)).rename Fin.succ = .var (g z).succ
    rw [h z ⟨hzy, hz⟩]
    rfl

/-- A purely syntactic substitution/translation law for unchanged free names. -/
theorem subst_toScoped : {n m : ℕ} → (A : NFormula) → (f : ℕ → Fin n) →
    (g : ℕ → Fin m) → (σ : Fin n → Term m) →
    (∀ z, free z A → σ (f z) = .var (g z)) →
    PsArithmetic.subst σ (toScoped f A) = toScoped g A
  | _, _, .eq s t, f, g, σ, h => congrArg₂ Original.Syntax.eq
      (substTerm_toScopedTerm s f g σ (fun z hz => h z (Or.inl hz)))
      (substTerm_toScopedTerm t f g σ (fun z hz => h z (Or.inr hz)))
  | _, _, .neg A, f, g, σ, h =>
      congrArg Original.Syntax.neg (subst_toScoped A f g σ h)
  | _, _, .conj A B, f, g, σ, h => congrArg₂ Original.Syntax.conj
      (subst_toScoped A f g σ (fun z hz => h z (Or.inl hz)))
      (subst_toScoped B f g σ (fun z hz => h z (Or.inr hz)))
  | _, _, .disj A B, f, g, σ, h => congrArg₂ Original.Syntax.disj
      (subst_toScoped A f g σ (fun z hz => h z (Or.inl hz)))
      (subst_toScoped B f g σ (fun z hz => h z (Or.inr hz)))
  | _, _, .imp A B, f, g, σ, h => congrArg₂ Original.Syntax.imp
      (subst_toScoped A f g σ (fun z hz => h z (Or.inl hz)))
      (subst_toScoped B f g σ (fun z hz => h z (Or.inr hz)))
  | _, _, .iff A B, f, g, σ, h => congrArg₂ Original.Syntax.iff
      (subst_toScoped A f g σ (fun z hz => h z (Or.inl hz)))
      (subst_toScoped B f g σ (fun z hz => h z (Or.inr hz)))
  | _, _, .ex y A, f, g, σ, h => congrArg Original.Syntax.ex
      (subst_toScoped A (bindIndex f y) (bindIndex g y) (PsArithmetic.liftSubst σ)
        (liftSubst_bind_agreement f g σ y A h))
  | _, _, .all y A, f, g, σ, h => congrArg Original.Syntax.all
      (subst_toScoped A (bindIndex f y) (bindIndex g y) (PsArithmetic.liftSubst σ)
        (liftSubst_bind_agreement f g σ y A h))

theorem toScopedTerm_termSubst {n m : ℕ} (s : NTerm) (x : ℕ) (t : NTerm)
    (f : ℕ → Fin n) (g : ℕ → Fin m) (σ : Fin n → Term m)
    (h : ∀ z, occurs z s →
      σ (f z) = if z = x then toScopedTerm g t else .var (g z)) :
    toScopedTerm g (termSubst x t s) = PsArithmetic.substTerm σ (toScopedTerm f s) := by
  revert h
  induction s with
  | zero => intro _; rfl
  | var z =>
      intro h
      have hz := h z rfl
      by_cases hzx : z = x
      · simpa [termSubst, toScopedTerm, PsArithmetic.substTerm, hzx] using hz.symm
      · simpa [termSubst, toScopedTerm, PsArithmetic.substTerm, hzx] using hz.symm
  | succ s ih => intro h; exact congrArg Term.succ (ih h)
  | add s u ihs ihu =>
      intro h
      exact congrArg₂ Term.add
        (ihs (fun z hz => h z (Or.inl hz)))
        (ihu (fun z hz => h z (Or.inr hz)))

/-- Lift the substitution agreement past a different binder. Freshness is
needed only if the replaced variable actually occurs free in the body. -/
theorem liftSubst_replacement_agreement {n m : ℕ}
    (f : ℕ → Fin n) (g : ℕ → Fin m) (σ : Fin n → Term m)
    (x y : ℕ) (t : NTerm) (A : NFormula) (hyx : y ≠ x)
    (hfree : free x A → ¬ occurs y t)
    (h : ∀ z, free z (.all y A) →
      σ (f z) = if z = x then toScopedTerm g t else .var (g z)) :
    ∀ z, free z A → PsArithmetic.liftSubst σ (bindIndex f y z) =
      if z = x then toScopedTerm (bindIndex g y) t else .var (bindIndex g y z) := by
  intro z hz
  by_cases hzy : z = y
  · subst z
    simp [bindIndex, PsArithmetic.liftSubst, hyx]
  · simp only [bindIndex, ite_eq_right hzy]
    change (σ (f z)).rename Fin.succ =
      if z = x then toScopedTerm (bindIndex g y) t else .var (g z).succ
    rw [h z ⟨hzy, hz⟩]
    by_cases hzx : z = x
    · subst z
      simpa using toScopedTerm_bind_fresh g y t (hfree hz)
    · simp [hzx, Term.rename]

/-- The generalized syntactic bridge. The source and target scopes may differ;
the indexed substitution is constrained only on free names of the formula. -/
theorem toScoped_subst_general : {n m : ℕ} → (A : NFormula) → (x : ℕ) →
    (t : NTerm) → (f : ℕ → Fin n) → (g : ℕ → Fin m) → (σ : Fin n → Term m) →
    FreeFor x t A →
    (∀ z, free z A → σ (f z) = if z = x then toScopedTerm g t else .var (g z)) →
    toScoped g (subst x t A) = PsArithmetic.subst σ (toScoped f A)
  | _, _, .eq s u, x, t, f, g, σ, _, h => congrArg₂ Original.Syntax.eq
      (toScopedTerm_termSubst s x t f g σ (fun z hz => h z (Or.inl hz)))
      (toScopedTerm_termSubst u x t f g σ (fun z hz => h z (Or.inr hz)))
  | _, _, .neg A, x, t, f, g, σ, hf, h =>
      congrArg Original.Syntax.neg (toScoped_subst_general A x t f g σ hf h)
  | _, _, .conj A B, x, t, f, g, σ, hf, h => congrArg₂ Original.Syntax.conj
      (toScoped_subst_general A x t f g σ hf.1 (fun z hz => h z (Or.inl hz)))
      (toScoped_subst_general B x t f g σ hf.2 (fun z hz => h z (Or.inr hz)))
  | _, _, .disj A B, x, t, f, g, σ, hf, h => congrArg₂ Original.Syntax.disj
      (toScoped_subst_general A x t f g σ hf.1 (fun z hz => h z (Or.inl hz)))
      (toScoped_subst_general B x t f g σ hf.2 (fun z hz => h z (Or.inr hz)))
  | _, _, .imp A B, x, t, f, g, σ, hf, h => congrArg₂ Original.Syntax.imp
      (toScoped_subst_general A x t f g σ hf.1 (fun z hz => h z (Or.inl hz)))
      (toScoped_subst_general B x t f g σ hf.2 (fun z hz => h z (Or.inr hz)))
  | _, _, .iff A B, x, t, f, g, σ, hf, h => congrArg₂ Original.Syntax.iff
      (toScoped_subst_general A x t f g σ hf.1 (fun z hz => h z (Or.inl hz)))
      (toScoped_subst_general B x t f g σ hf.2 (fun z hz => h z (Or.inr hz)))
  | _, _, .ex y A, x, t, f, g, σ, hf, h => by
      by_cases hyx : y = x
      · subst y
        rw [subst, ite_eq_left rfl]
        apply Eq.symm
        apply subst_toScoped
        intro z hz
        have hzx : z ≠ x := hz.1
        simpa only [ite_eq_right hzx] using h z hz
      · have hb : FreeFor x t A ∧ (free x A → ¬ occurs y t) := by
          simpa only [FreeFor, ite_eq_right hyx] using hf
        simp only [subst, ite_eq_right hyx, toScoped, PsArithmetic.subst]
        apply congrArg Original.Syntax.ex
        exact toScoped_subst_general A x t (bindIndex f y) (bindIndex g y)
          (PsArithmetic.liftSubst σ) hb.1
          (liftSubst_replacement_agreement f g σ x y t A hyx hb.2 h)
  | _, _, .all y A, x, t, f, g, σ, hf, h => by
      by_cases hyx : y = x
      · subst y
        rw [subst, ite_eq_left rfl]
        apply Eq.symm
        apply subst_toScoped
        intro z hz
        have hzx : z ≠ x := hz.1
        simpa only [ite_eq_right hzx] using h z hz
      · have hb : FreeFor x t A ∧ (free x A → ¬ occurs y t) := by
          simpa only [FreeFor, ite_eq_right hyx] using hf
        simp only [subst, ite_eq_right hyx, toScoped, PsArithmetic.subst]
        apply congrArg Original.Syntax.all
        exact toScoped_subst_general A x t (bindIndex f y) (bindIndex g y)
          (PsArithmetic.liftSubst σ) hb.1
          (liftSubst_replacement_agreement f g σ x y t A hyx hb.2 h)

/-- Main result: named free-for substitution is literally the indexed instance.
No evaluation, semantic equivalence, or injectivity assumption occurs here. -/
theorem substitution_translation_eq {n : ℕ} (f : ℕ → Fin n) (A : NFormula)
    (x : ℕ) (t : NTerm) (h : FreeFor x t A) :
    toScoped f (subst x t A) =
      PsArithmetic.instantiate (toScoped (bindIndex f x) A) (toScopedTerm f t) := by
  unfold PsArithmetic.instantiate
  apply toScoped_subst_general A x t (bindIndex f x) f _ h
  intro z _
  by_cases hzx : z = x <;> simp [bindIndex, hzx]

/-- Expansion preserves the syntactic equation needed by the Hilbert calculus. -/
theorem expanded_substitution_translation_eq {n : ℕ} (f : ℕ → Fin n)
    (A : NFormula) (x : ℕ) (t : NTerm) (h : FreeFor x t A) :
    toScoped f (expand (subst x t A)) =
      PsCalculus.expand
        (PsArithmetic.instantiate (toScoped (bindIndex f x) A) (toScopedTerm f t)) := by
  rw [toScoped_expand, substitution_translation_eq f A x t h]

/-- The translated named universal-instantiation scheme is an actual scoped
logical axiom, not merely a formula true in the standard model. -/
theorem translated_instantiation_axiom {n : ℕ} (f : ℕ → Fin n)
    (A : NFormula) (x : ℕ) (t : NTerm) (h : FreeFor x t A) :
    PsCalculus.LogicalAxiom
      (toScoped f (expand (.imp (.all x A) (subst x t A)))) := by
  rw [toScoped_expand]
  change PsCalculus.LogicalAxiom
    (PsCalculus.expand (.imp (.all (toScoped (bindIndex f x) A))
      (toScoped f (subst x t A))))
  rw [substitution_translation_eq f A x t h]
  exact PsCalculus.LogicalAxiom.instantiate _ _

theorem translated_instantiation_provable {n : ℕ} (Γ : PsCalculus.Theory)
    (f : ℕ → Fin n) (A : NFormula) (x : ℕ) (t : NTerm) (h : FreeFor x t A) :
    PsCalculus.Provable Γ (toScoped f (.imp (.all x A) (subst x t A))) := by
  unfold PsCalculus.Provable
  rw [← toScoped_expand]
  exact PsCalculus.Derives.logical (translated_instantiation_axiom f A x t h)

end PsNamed
end YuTong.Presburger
