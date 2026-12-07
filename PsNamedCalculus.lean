module

public import PsSyntacticSubstitution

/-!
A named Hilbert presentation and its forward translation into PsCalculus.
The five logical schemes and two inference rules follow Yasuhara p. 223.
Equality uses a placeholder presentation of selected occurrences (p. 236).
Theories are global axiom sets, as on p. 224, not local assumptions at one
assignment. Abbreviations are expanded before entering a derivation.
No reverse proof translation or Ps arithmetic-axiom correspondence is claimed.
Lean compilation and kernel axiom inspection are pending.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger
namespace PsNamed

/-- A binder for a nonfree name is exactly weakening of the indexed formula. -/
theorem toScoped_bind_fresh {n : ℕ} (f : ℕ → Fin n) (x : ℕ) (A : NFormula)
    (h : ¬ free x A) :
    toScoped (bindIndex f x) A = PsLogic.liftFormula (toScoped f A) := by
  symm
  unfold PsLogic.liftFormula
  apply subst_toScoped
  intro z hz
  have hzx : z ≠ x := by
    intro he
    subst z
    exact h hz
  simp [bindIndex, hzx]

theorem translated_k_axiom {n : ℕ} (f : ℕ → Fin n) (A B : NFormula) :
    PsCalculus.LogicalAxiom (toScoped f (expand (.imp A (.imp B A)))) := by
  rw [toScoped_expand]
  exact PsCalculus.LogicalAxiom.k (toScoped f A) (toScoped f B)

theorem translated_s_axiom {n : ℕ} (f : ℕ → Fin n) (A B C : NFormula) :
    PsCalculus.LogicalAxiom (toScoped f (expand
      (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))))) := by
  rw [toScoped_expand]
  exact PsCalculus.LogicalAxiom.s (toScoped f A) (toScoped f B) (toScoped f C)

theorem translated_classical_axiom {n : ℕ} (f : ℕ → Fin n) (A B : NFormula) :
    PsCalculus.LogicalAxiom
      (toScoped f (expand (.imp (.imp (.neg A) (.neg B)) (.imp B A)))) := by
  rw [toScoped_expand]
  exact PsCalculus.LogicalAxiom.classicalRule (toScoped f A) (toScoped f B)

theorem translated_fresh_implication_axiom {n : ℕ} (f : ℕ → Fin n)
    (x : ℕ) (A B : NFormula) (h : ¬ free x A) :
    PsCalculus.LogicalAxiom
      (toScoped f (expand (.imp (.all x (.imp A B)) (.imp A (.all x B))))) := by
  rw [toScoped_expand]
  change PsCalculus.LogicalAxiom (PsCalculus.expand
    (.imp (.all (.imp (toScoped (bindIndex f x) A) (toScoped (bindIndex f x) B)))
      (.imp (toScoped f A) (.all (toScoped (bindIndex f x) B)))))
  rw [toScoped_bind_fresh f x A h]
  exact PsCalculus.LogicalAxiom.freshImplication _ _

theorem translated_equality_reflexivity_axiom {n : ℕ} (f : ℕ → Fin n) (x : ℕ) :
    PsCalculus.LogicalAxiom (toScoped f (expand (.all x (.eq (.var x) (.var x))))) := by
  rw [toScoped_expand]
  simpa [toScoped, toScopedTerm, bindIndex] using
    (PsCalculus.LogicalAxiom.equalityReflexivity (n := n))

/-- Placeholder z marks the free occurrences selected for replacement.
Unselected occurrences of x or y can remain in the context C. -/
theorem translated_equality_replacement_axiom {n : ℕ} (f : ℕ → Fin n)
    (C : NFormula) (z x y : ℕ) (hx : FreeFor z (.var x) C)
    (hy : FreeFor z (.var y) C) :
    PsCalculus.LogicalAxiom (toScoped f (expand
      (.imp (.eq (.var x) (.var y))
        (.iff (subst z (.var x) C) (subst z (.var y) C))))) := by
  rw [toScoped_expand]
  change PsCalculus.LogicalAxiom (PsCalculus.expand
    (.imp (.eq (.var (f x)) (.var (f y)))
      (.iff (toScoped f (subst z (.var x) C)) (toScoped f (subst z (.var y) C)))))
  rw [substitution_translation_eq f C z (.var x) hx,
    substitution_translation_eq f C z (.var y) hy]
  exact PsCalculus.LogicalAxiom.equalityReplacement (toScoped (bindIndex f z) C) (f x) (f y)

/-- Expanded named logical schemes. These are syntactic constructors.
The equality context is an explicit presentation choice; coverage of every
textbook selective-replacement instance still needs its own theorem. -/
inductive NamedLogicalAxiom : NFormula → Prop where
  | k (A B : NFormula) : NamedLogicalAxiom (expand (.imp A (.imp B A)))
  | s (A B C : NFormula) : NamedLogicalAxiom
      (expand (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))))
  | classicalRule (A B : NFormula) :
      NamedLogicalAxiom (expand (.imp (.imp (.neg A) (.neg B)) (.imp B A)))
  | instantiate (x : ℕ) (A : NFormula) (t : NTerm) (h : FreeFor x t A) :
      NamedLogicalAxiom (expand (.imp (.all x A) (subst x t A)))
  | freshImplication (x : ℕ) (A B : NFormula) (h : ¬ free x A) :
      NamedLogicalAxiom (expand (.imp (.all x (.imp A B)) (.imp A (.all x B))))
  | equalityReflexivity (x : ℕ) :
      NamedLogicalAxiom (expand (.all x (.eq (.var x) (.var x))))
  | equalityReplacement (C : NFormula) (z x y : ℕ)
      (hx : FreeFor z (.var x) C) (hy : FreeFor z (.var y) C) :
      NamedLogicalAxiom (expand (.imp (.eq (.var x) (.var y))
        (.iff (subst z (.var x) C) (subst z (.var y) C))))

theorem namedLogicalAxiom_translate {n : ℕ} (f : ℕ → Fin n)
    {A : NFormula} (h : NamedLogicalAxiom A) :
    PsCalculus.LogicalAxiom (toScoped f A) := by
  cases h with
  | k A B => exact translated_k_axiom f A B
  | s A B C => exact translated_s_axiom f A B C
  | classicalRule A B => exact translated_classical_axiom f A B
  | instantiate x A t ht => exact translated_instantiation_axiom f A x t ht
  | freshImplication x A B hf => exact translated_fresh_implication_axiom f x A B hf
  | equalityReflexivity x => exact translated_equality_reflexivity_axiom f x
  | equalityReplacement C z x y hx hy =>
      exact translated_equality_replacement_axiom f C z x y hx hy

/-- Members are global theory axioms, whose universal closures are intended. -/
abbrev NamedTheory := NFormula → Prop

/-- Finite named proof trees, using only axiom inclusion, mp, and unrestricted
theory generalization. There is no constructor for semantic validity. -/
inductive NamedDerives (Γ : NamedTheory) : NFormula → Prop where
  | hypothesis (A : NFormula) (h : Γ A) : NamedDerives Γ (expand A)
  | logical {A : NFormula} (h : NamedLogicalAxiom A) : NamedDerives Γ A
  | mp {A B : NFormula} :
      NamedDerives Γ (.imp A B) → NamedDerives Γ A → NamedDerives Γ B
  | ug (x : ℕ) {A : NFormula} : NamedDerives Γ A → NamedDerives Γ (.all x A)

def NamedProvable (Γ : NamedTheory) (A : NFormula) : Prop := NamedDerives Γ (expand A)

theorem named_provable_hypothesis {Γ : NamedTheory} (A : NFormula) (h : Γ A) :
    NamedProvable Γ A := NamedDerives.hypothesis A h

theorem named_provable_mp {Γ : NamedTheory} {A B : NFormula}
    (hAB : NamedProvable Γ (.imp A B)) (hA : NamedProvable Γ A) :
    NamedProvable Γ B := NamedDerives.mp hAB hA

theorem named_provable_ug {Γ : NamedTheory} (x : ℕ) {A : NFormula}
    (h : NamedProvable Γ A) : NamedProvable Γ (.all x A) := NamedDerives.ug x h

/-- Forward translation for any target theory containing the translated axioms.
The induction hypothesis covers all scopes and all maps, including binder maps. -/
theorem namedDerives_translate {Γ : NamedTheory} {Δ : PsCalculus.Theory}
    (hΓ : ∀ (n : ℕ) (f : ℕ → Fin n) (A : NFormula), Γ A → Δ n (toScoped f A))
    {A : NFormula} (h : NamedDerives Γ A) :
    ∀ {n : ℕ} (f : ℕ → Fin n), PsCalculus.Derives Δ (toScoped f A) := by
  induction h with
  | hypothesis A hA =>
      intro n f
      rw [toScoped_expand]
      exact PsCalculus.Derives.hypothesis (toScoped f A) (hΓ n f A hA)
  | logical hA =>
      intro n f
      exact PsCalculus.Derives.logical (namedLogicalAxiom_translate f hA)
  | mp hAB hA ihAB ihA =>
      intro n f
      exact PsCalculus.Derives.mp (ihAB f) (ihA f)
  | ug x hA ih =>
      intro n f
      exact PsCalculus.Derives.ug (ih (bindIndex f x))

theorem namedProvable_translate {Γ : NamedTheory} {Δ : PsCalculus.Theory}
    (hΓ : ∀ (n : ℕ) (f : ℕ → Fin n) (A : NFormula), Γ A → Δ n (toScoped f A))
    {A : NFormula} (h : NamedProvable Γ A) {n : ℕ} (f : ℕ → Fin n) :
    PsCalculus.Provable Δ (toScoped f A) := by
  unfold PsCalculus.Provable
  rw [← toScoped_expand]
  exact namedDerives_translate hΓ h f

/-- The image of the named axiom set under all finite-scope translations.
This is not asserted to coincide with the previously defined PsTheory. -/
def TranslatedTheory (Γ : NamedTheory) : PsCalculus.Theory :=
  fun n B => ∃ A, Γ A ∧ ∃ f : ℕ → Fin n, toScoped f A = B

theorem translatedTheory_contains {Γ : NamedTheory} {n : ℕ}
    (f : ℕ → Fin n) (A : NFormula) (h : Γ A) :
    TranslatedTheory Γ n (toScoped f A) := ⟨A, h, f, rfl⟩

theorem namedProvable_translate_image {Γ : NamedTheory} {A : NFormula}
    (h : NamedProvable Γ A) {n : ℕ} (f : ℕ → Fin n) :
    PsCalculus.Provable (TranslatedTheory Γ) (toScoped f A) :=
  namedProvable_translate (fun _ g B hB => translatedTheory_contains g B hB) h f

theorem namedProvable_compile {Γ : NamedTheory} {A : NFormula}
    (h : NamedProvable Γ A) :
    PsCalculus.Provable (TranslatedTheory Γ) (compile A) :=
  namedProvable_translate_image h (canonicalIndex A)

/-- Closing a finite scope is repeated use of the syntactic ug rule. -/
theorem scoped_provable_close (Δ : PsCalculus.Theory) : {n : ℕ} →
    (A : Original.Syntax n) → PsCalculus.Provable Δ A →
    PsCalculus.Provable Δ (PsArithmetic.close A)
  | 0, _, h => h
  | _ + 1, A, h => scoped_provable_close Δ (.all A) (PsCalculus.provable_ug h)

theorem namedProvable_compileClosure {Γ : NamedTheory} {A : NFormula}
    (h : NamedProvable Γ A) :
    PsCalculus.Provable (TranslatedTheory Γ) (compileClosure A) :=
  scoped_provable_close (TranslatedTheory Γ) (compile A) (namedProvable_compile h)

theorem translatedTheory_valid {Γ : NamedTheory}
    (hΓ : ∀ A, Γ A → ∀ ρ : Assignment, eval A ρ) :
    ∀ n B, TranslatedTheory Γ n B → PsLogic.Valid B := by
  intro n B hB
  rcases hB with ⟨A, hA, f, rfl⟩
  intro ρ
  exact (toScoped_eval f A ρ).mpr (hΓ A hA (fun z => ρ (f z)))

/-- Standard-Nat soundness of this named presentation, via syntactic translation. -/
theorem named_provable_sound {Γ : NamedTheory}
    (hΓ : ∀ A, Γ A → ∀ ρ : Assignment, eval A ρ)
    {A : NFormula} (h : NamedProvable Γ A) : ∀ ρ : Assignment, eval A ρ := by
  apply (compile_valid_iff A).mp
  exact PsCalculus.provable_sound (translatedTheory_valid hΓ) (namedProvable_compile h)

theorem named_theory_consistent {Γ : NamedTheory}
    (hΓ : ∀ A, Γ A → ∀ ρ : Assignment, eval A ρ) (A : NFormula) :
    ¬ (NamedProvable Γ A ∧ NamedProvable Γ (.neg A)) := by
  intro h
  exact named_provable_sound hΓ h.2 (fun _ => 0)
    (named_provable_sound hΓ h.1 (fun _ => 0))

/-- The p. 188 identity derivation, constructed inside the named calculus. -/
theorem named_implication_identity (Γ : NamedTheory) (A : NFormula) :
    NamedProvable Γ (.imp A A) := by
  have hS := NamedDerives.logical (Γ := Γ) (NamedLogicalAxiom.s A (.imp A A) A)
  have hK₁ := NamedDerives.logical (Γ := Γ) (NamedLogicalAxiom.k A (.imp A A))
  have hK₂ := NamedDerives.logical (Γ := Γ) (NamedLogicalAxiom.k A A)
  exact NamedDerives.mp (NamedDerives.mp hS hK₁) hK₂

theorem named_universal_instantiation {Γ : NamedTheory} (x : ℕ)
    (A : NFormula) (t : NTerm) (ht : FreeFor x t A)
    (hA : NamedProvable Γ (.all x A)) : NamedProvable Γ (subst x t A) :=
  NamedDerives.mp (NamedDerives.logical (NamedLogicalAxiom.instantiate x A t ht)) hA

theorem termSubst_self (t : NTerm) (x : ℕ) : termSubst x (.var x) t = t := by
  induction t with
  | zero => rfl
  | var y =>
      by_cases hyx : y = x
      · subst y
        simp [termSubst]
      · simp [termSubst, hyx]
  | succ t ih => exact congrArg NTerm.succ ih
  | add s t ihs iht => exact congrArg₂ NTerm.add ihs iht

theorem subst_self (A : NFormula) (x : ℕ) : subst x (.var x) A = A := by
  induction A with
  | eq s t => simp only [subst, termSubst_self]
  | neg A ih => exact congrArg NFormula.neg ih
  | conj A B ihA ihB => exact congrArg₂ NFormula.conj ihA ihB
  | disj A B ihA ihB => exact congrArg₂ NFormula.disj ihA ihB
  | imp A B ihA ihB => exact congrArg₂ NFormula.imp ihA ihB
  | iff A B ihA ihB => exact congrArg₂ NFormula.iff ihA ihB
  | ex y A ih => simp [subst, ih]
  | all y A ih => simp [subst, ih]

theorem freeFor_self (A : NFormula) (x : ℕ) : FreeFor x (.var x) A := by
  induction A with
  | eq s t => trivial
  | neg A ih => exact ih
  | conj A B ihA ihB => exact ⟨ihA, ihB⟩
  | disj A B ihA ihB => exact ⟨ihA, ihB⟩
  | imp A B ihA ihB => exact ⟨ihA, ihB⟩
  | iff A B ihA ihB => exact ⟨ihA, ihB⟩
  | ex y A ih =>
      by_cases hyx : y = x <;> simp [FreeFor, occurs, hyx, ih]
  | all y A ih =>
      by_cases hyx : y = x <;> simp [FreeFor, occurs, hyx, ih]

/-- All free occurrences can be selected by using x itself as the placeholder. -/
theorem named_equality_all_occurrences (Γ : NamedTheory) (A : NFormula)
    (x y : ℕ) (hy : FreeFor x (.var y) A) :
    NamedProvable Γ (.imp (.eq (.var x) (.var y)) (.iff A (subst x (.var y) A))) := by
  have h := NamedDerives.logical (Γ := Γ)
    (NamedLogicalAxiom.equalityReplacement A x x y (freeFor_self A x) hy)
  simpa only [NamedProvable, subst_self] using h

/-- Only the first occurrence of name 2 is selected; the second stays fixed. -/
theorem named_equality_selected_example (Γ : NamedTheory) :
    NamedProvable Γ (.imp (.eq (.var 2) (.var 3))
      (.iff (.eq (.var 2) (.var 2)) (.eq (.var 3) (.var 2)))) := by
  exact NamedDerives.logical
    (NamedLogicalAxiom.equalityReplacement (.eq (.var 0) (.var 2)) 0 2 3
      (by trivial) (by trivial))

/-- A whole proof with nested reuse of the same bound name translates forward. -/
theorem named_generalized_identity (Γ : NamedTheory) (x : ℕ) (A : NFormula) :
    NamedProvable Γ (.all x (.all x (.imp A A))) :=
  named_provable_ug x (named_provable_ug x (named_implication_identity Γ A))

end PsNamed
end YuTong.Presburger
