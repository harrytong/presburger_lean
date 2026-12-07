module

public import PsScopedReification

/-!
Syntactic alpha-conversion for the named Hilbert calculus.
Fresh binder renaming and its closure under all formula constructors preserve
named provability. Auxiliary local proofs have only theorem inclusion,
assumption, and mp; no generalization rule is applied to local assumptions.
No semantic completeness principle or additional logical axiom is introduced.
Whole-proof reverse translation and reification normalization remain open.
Lean compilation and kernel axiom inspection are pending.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger
namespace PsNamed

theorem not_free_of_nameBound (A : NFormula) (y : ℕ) (hb : nameBound A ≤ y) :
    ¬ free y A := by
  intro h
  have hl := free_lt_nameBound A y h
  omega

theorem termSubst_inverse_fresh (s : NTerm) (x y : ℕ) (h : ¬ occurs y s) :
    termSubst y (.var x) (termSubst x (.var y) s) = s := by
  revert h
  induction s with
  | zero => intro _; rfl
  | var w =>
      intro h
      have hwy : w ≠ y := Ne.symm h
      by_cases hwx : w = x
      · subst w
        simp [termSubst]
      · simp [termSubst, hwx, hwy]
  | succ s ih => intro h; exact congrArg NTerm.succ (ih h)
  | add s t ihs iht =>
      intro h
      exact congrArg₂ NTerm.add (ihs (fun hs => h (Or.inl hs)))
        (iht (fun ht => h (Or.inr ht)))

theorem subst_inverse_fresh : (A : NFormula) → (x y : ℕ) → nameBound A ≤ y →
    subst y (.var x) (subst x (.var y) A) = A
  | .eq s t, x, y, hb => by
      have hs : ¬ occurs y s := by
        intro h
        have hl := occurs_lt_termBound s y h
        have hh : termBound s ≤ y := Nat.le_trans (Nat.le_max_left _ _) hb
        omega
      have ht : ¬ occurs y t := by
        intro h
        have hl := occurs_lt_termBound t y h
        have hh : termBound t ≤ y := Nat.le_trans (Nat.le_max_right _ _) hb
        omega
      exact congrArg₂ NFormula.eq (termSubst_inverse_fresh s x y hs) (termSubst_inverse_fresh t x y ht)
  | .neg A, x, y, hb => congrArg NFormula.neg (subst_inverse_fresh A x y hb)
  | .conj A B, x, y, hb => congrArg₂ NFormula.conj
      (subst_inverse_fresh A x y (Nat.le_trans (Nat.le_max_left _ _) hb))
      (subst_inverse_fresh B x y (Nat.le_trans (Nat.le_max_right _ _) hb))
  | .disj A B, x, y, hb => congrArg₂ NFormula.disj
      (subst_inverse_fresh A x y (Nat.le_trans (Nat.le_max_left _ _) hb))
      (subst_inverse_fresh B x y (Nat.le_trans (Nat.le_max_right _ _) hb))
  | .imp A B, x, y, hb => congrArg₂ NFormula.imp
      (subst_inverse_fresh A x y (Nat.le_trans (Nat.le_max_left _ _) hb))
      (subst_inverse_fresh B x y (Nat.le_trans (Nat.le_max_right _ _) hb))
  | .iff A B, x, y, hb => congrArg₂ NFormula.iff
      (subst_inverse_fresh A x y (Nat.le_trans (Nat.le_max_left _ _) hb))
      (subst_inverse_fresh B x y (Nat.le_trans (Nat.le_max_right _ _) hb))
  | .ex w A, x, y, hb => by
      have hwy : w ≠ y := by
        have hw : w + 1 ≤ y := Nat.le_trans (Nat.le_max_left _ _) hb
        omega
      by_cases hwx : w = x
      · rw [subst, ite_eq_left hwx]
        exact subst_of_not_free (.ex w A) y (.var x) (not_free_of_nameBound _ y hb)
      · rw [subst, ite_eq_right hwx, subst, ite_eq_right hwy]
        exact congrArg (NFormula.ex w)
          (subst_inverse_fresh A x y (Nat.le_trans (Nat.le_max_right _ _) hb))
  | .all w A, x, y, hb => by
      have hwy : w ≠ y := by
        have hw : w + 1 ≤ y := Nat.le_trans (Nat.le_max_left _ _) hb
        omega
      by_cases hwx : w = x
      · rw [subst, ite_eq_left hwx]
        exact subst_of_not_free (.all w A) y (.var x) (not_free_of_nameBound _ y hb)
      · rw [subst, ite_eq_right hwx, subst, ite_eq_right hwy]
        exact congrArg (NFormula.all w)
          (subst_inverse_fresh A x y (Nat.le_trans (Nat.le_max_right _ _) hb))

theorem freeFor_fresh_target : (A : NFormula) → (x y : ℕ) → nameBound A ≤ y →
    FreeFor x (.var y) A
  | .eq _ _, _, _, _ => True.intro
  | .neg A, x, y, hb => freeFor_fresh_target A x y hb
  | .conj A B, x, y, hb =>
      ⟨freeFor_fresh_target A x y (Nat.le_trans (Nat.le_max_left _ _) hb),
        freeFor_fresh_target B x y (Nat.le_trans (Nat.le_max_right _ _) hb)⟩
  | .disj A B, x, y, hb =>
      ⟨freeFor_fresh_target A x y (Nat.le_trans (Nat.le_max_left _ _) hb),
        freeFor_fresh_target B x y (Nat.le_trans (Nat.le_max_right _ _) hb)⟩
  | .imp A B, x, y, hb =>
      ⟨freeFor_fresh_target A x y (Nat.le_trans (Nat.le_max_left _ _) hb),
        freeFor_fresh_target B x y (Nat.le_trans (Nat.le_max_right _ _) hb)⟩
  | .iff A B, x, y, hb =>
      ⟨freeFor_fresh_target A x y (Nat.le_trans (Nat.le_max_left _ _) hb),
        freeFor_fresh_target B x y (Nat.le_trans (Nat.le_max_right _ _) hb)⟩
  | .ex w A, x, y, hb => by
      by_cases hwx : w = x
      · simp [FreeFor, hwx]
      · rw [FreeFor, ite_eq_right hwx]
        refine ⟨freeFor_fresh_target A x y (Nat.le_trans (Nat.le_max_right _ _) hb), ?_⟩
        intro _ he
        change w = y at he
        have hw : w + 1 ≤ y := Nat.le_trans (Nat.le_max_left _ _) hb
        omega
  | .all w A, x, y, hb => by
      by_cases hwx : w = x
      · simp [FreeFor, hwx]
      · rw [FreeFor, ite_eq_right hwx]
        refine ⟨freeFor_fresh_target A x y (Nat.le_trans (Nat.le_max_right _ _) hb), ?_⟩
        intro _ he
        change w = y at he
        have hw : w + 1 ≤ y := Nat.le_trans (Nat.le_max_left _ _) hb
        omega

theorem freeFor_inverse_fresh : (A : NFormula) → (x y : ℕ) → nameBound A ≤ y →
    FreeFor y (.var x) (subst x (.var y) A)
  | .eq _ _, _, _, _ => True.intro
  | .neg A, x, y, hb => freeFor_inverse_fresh A x y hb
  | .conj A B, x, y, hb =>
      ⟨freeFor_inverse_fresh A x y (Nat.le_trans (Nat.le_max_left _ _) hb),
        freeFor_inverse_fresh B x y (Nat.le_trans (Nat.le_max_right _ _) hb)⟩
  | .disj A B, x, y, hb =>
      ⟨freeFor_inverse_fresh A x y (Nat.le_trans (Nat.le_max_left _ _) hb),
        freeFor_inverse_fresh B x y (Nat.le_trans (Nat.le_max_right _ _) hb)⟩
  | .imp A B, x, y, hb =>
      ⟨freeFor_inverse_fresh A x y (Nat.le_trans (Nat.le_max_left _ _) hb),
        freeFor_inverse_fresh B x y (Nat.le_trans (Nat.le_max_right _ _) hb)⟩
  | .iff A B, x, y, hb =>
      ⟨freeFor_inverse_fresh A x y (Nat.le_trans (Nat.le_max_left _ _) hb),
        freeFor_inverse_fresh B x y (Nat.le_trans (Nat.le_max_right _ _) hb)⟩
  | .ex w A, x, y, hb => by
      have hwy : w ≠ y := by
        have hw : w + 1 ≤ y := Nat.le_trans (Nat.le_max_left _ _) hb
        omega
      by_cases hwx : w = x
      · rw [subst, ite_eq_left hwx]
        exact freeFor_of_not_free (.ex w A) y (.var x) (not_free_of_nameBound _ y hb)
      · rw [subst, ite_eq_right hwx, FreeFor, ite_eq_right hwy]
        exact ⟨freeFor_inverse_fresh A x y (Nat.le_trans (Nat.le_max_right _ _) hb),
          fun _ => hwx⟩
  | .all w A, x, y, hb => by
      have hwy : w ≠ y := by
        have hw : w + 1 ≤ y := Nat.le_trans (Nat.le_max_left _ _) hb
        omega
      by_cases hwx : w = x
      · rw [subst, ite_eq_left hwx]
        exact freeFor_of_not_free (.all w A) y (.var x) (not_free_of_nameBound _ y hb)
      · rw [subst, ite_eq_right hwx, FreeFor, ite_eq_right hwy]
        exact ⟨freeFor_inverse_fresh A x y (Nat.le_trans (Nat.le_max_right _ _) hb),
          fun _ => hwx⟩

theorem termSubst_removes_source (s : NTerm) (x y : ℕ) (hxy : x ≠ y) :
    ¬ occurs x (termSubst x (.var y) s) := by
  induction s with
  | zero => exact id
  | var w =>
      by_cases hw : w = x
      · subst w
        simp [termSubst, occurs, hxy]
      · simp [termSubst, occurs, hw, Ne.symm hw]
  | succ s ih => exact ih
  | add s t ihs iht =>
      intro h
      rcases h with h | h
      · exact ihs h
      · exact iht h

theorem subst_removes_source (A : NFormula) (x y : ℕ) (hxy : x ≠ y) :
    ¬ free x (subst x (.var y) A) := by
  induction A with
  | eq s t =>
      intro h
      rcases h with h | h
      · exact termSubst_removes_source s x y hxy h
      · exact termSubst_removes_source t x y hxy h
  | neg A ih => exact ih
  | conj A B ihA ihB =>
      intro h
      rcases h with h | h
      · exact ihA h
      · exact ihB h
  | disj A B ihA ihB =>
      intro h
      rcases h with h | h
      · exact ihA h
      · exact ihB h
  | imp A B ihA ihB =>
      intro h
      rcases h with h | h
      · exact ihA h
      · exact ihB h
  | iff A B ihA ihB =>
      intro h
      rcases h with h | h
      · exact ihA h
      · exact ihB h
  | ex w A ih =>
      by_cases hw : w = x
      · simp [subst, hw, free]
      · simp only [subst, ite_eq_right hw, free]
        exact fun h => ih h.2
  | all w A ih =>
      by_cases hw : w = x
      · simp [subst, hw, free]
      · simp only [subst, ite_eq_right hw, free]
        exact fun h => ih h.2

theorem named_K (Γ : NamedTheory) (A B : NFormula) :
    NamedProvable Γ (.imp A (.imp B A)) := NamedDerives.logical (NamedLogicalAxiom.k A B)

theorem named_S (Γ : NamedTheory) (A B C : NFormula) :
    NamedProvable Γ (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))) :=
  NamedDerives.logical (NamedLogicalAxiom.s A B C)

theorem named_classical (Γ : NamedTheory) (A B : NFormula) :
    NamedProvable Γ (.imp (.imp (.neg A) (.neg B)) (.imp B A)) :=
  NamedDerives.logical (NamedLogicalAxiom.classicalRule A B)

theorem named_imp_trans {Γ : NamedTheory} {A B C : NFormula}
    (hAB : NamedProvable Γ (.imp A B)) (hBC : NamedProvable Γ (.imp B C)) :
    NamedProvable Γ (.imp A C) :=
  named_provable_mp (named_provable_mp (named_S Γ A B C)
    (named_provable_mp (named_K Γ (.imp B C) A) hBC)) hAB

/-- Auxiliary propositional proofs from local assumptions. There is no ug
constructor: arbitrary open local assumptions cannot be generalized. -/
inductive LocalDerives (Γ : NamedTheory) (H : NFormula → Prop) : NFormula → Prop where
  | ofTheorem {A : NFormula} : NamedProvable Γ A → LocalDerives Γ H A
  | hypothesis {A : NFormula} : H A → LocalDerives Γ H A
  | mp {A B : NFormula} : LocalDerives Γ H (.imp A B) → LocalDerives Γ H A → LocalDerives Γ H B

def AddHyp (A : NFormula) (H : NFormula → Prop) : NFormula → Prop := fun B => B = A ∨ H B

theorem local_lift {Γ : NamedTheory} {H : NFormula → Prop} (A : NFormula)
    {B : NFormula} (h : LocalDerives Γ H B) : LocalDerives Γ H (.imp A B) :=
  LocalDerives.mp (LocalDerives.ofTheorem (named_K Γ B A)) h

/-- Deduction for the auxiliary mp-only system; valid for open assumptions. -/
theorem local_deduction {Γ : NamedTheory} {H : NFormula → Prop} {A B : NFormula}
    (h : LocalDerives Γ (AddHyp A H) B) : LocalDerives Γ H (.imp A B) := by
  induction h with
  | ofTheorem hB => exact local_lift A (LocalDerives.ofTheorem hB)
  | @hypothesis B hB =>
      rcases hB with he | hh
      · subst B
        exact LocalDerives.ofTheorem (named_implication_identity Γ A)
      · exact local_lift A (LocalDerives.hypothesis hh)
  | @mp B C hBC hB ihBC ihB =>
      exact LocalDerives.mp (LocalDerives.mp (LocalDerives.ofTheorem (named_S Γ A B C)) ihBC) ihB

theorem local_empty {Γ : NamedTheory} {A : NFormula}
    (h : LocalDerives Γ (fun _ => False) A) : NamedProvable Γ A := by
  induction h with
  | ofTheorem hA => exact hA
  | hypothesis hA => exact hA.elim
  | mp hAB hA ihAB ihA => exact named_provable_mp ihAB ihA

theorem named_explosion (Γ : NamedTheory) (A B : NFormula) :
    NamedProvable Γ (.imp (.neg A) (.imp A B)) := by
  apply local_empty
  apply local_deduction
  have hA : LocalDerives Γ (AddHyp (.neg A) (fun _ => False)) (.neg A) :=
    LocalDerives.hypothesis (Or.inl rfl)
  have hc := LocalDerives.mp (LocalDerives.ofTheorem (named_K Γ (.neg A) (.neg B))) hA
  exact LocalDerives.mp (LocalDerives.ofTheorem (named_classical Γ B A)) hc

theorem named_double_neg_elim (Γ : NamedTheory) (A : NFormula) :
    NamedProvable Γ (.imp (.neg (.neg A)) A) := by
  apply local_empty
  apply local_deduction
  have hA : LocalDerives Γ (AddHyp (.neg (.neg A)) (fun _ => False)) (.neg (.neg A)) :=
    LocalDerives.hypothesis (Or.inl rfl)
  have hc := LocalDerives.mp
    (LocalDerives.ofTheorem (named_explosion Γ (.neg A) (.neg (.neg (.neg A))))) hA
  have hd := LocalDerives.mp (LocalDerives.ofTheorem (named_classical Γ A (.neg (.neg A)))) hc
  exact LocalDerives.mp hd hA

theorem named_double_neg_intro (Γ : NamedTheory) (A : NFormula) :
    NamedProvable Γ (.imp A (.neg (.neg A))) :=
  named_provable_mp (named_classical Γ (.neg (.neg A)) A) (named_double_neg_elim Γ (.neg A))

theorem named_contraposition {Γ : NamedTheory} {A B : NFormula}
    (h : NamedProvable Γ (.imp A B)) : NamedProvable Γ (.imp (.neg B) (.neg A)) :=
  named_provable_mp (named_classical Γ (.neg A) (.neg B))
    (named_imp_trans (named_imp_trans (named_double_neg_elim Γ A) h) (named_double_neg_intro Γ B))

theorem named_imp_mono {Γ : NamedTheory} {A B C D : NFormula}
    (hCA : NamedProvable Γ (.imp C A)) (hBD : NamedProvable Γ (.imp B D)) :
    NamedProvable Γ (.imp (.imp A B) (.imp C D)) := by
  apply local_empty
  apply local_deduction
  apply local_deduction
  let H := AddHyp C (AddHyp (.imp A B) (fun _ => False))
  have hC : LocalDerives Γ H C := LocalDerives.hypothesis (Or.inl rfl)
  have hAB : LocalDerives Γ H (.imp A B) := LocalDerives.hypothesis (Or.inr (Or.inl rfl))
  exact LocalDerives.mp (LocalDerives.ofTheorem hBD)
    (LocalDerives.mp hAB (LocalDerives.mp (LocalDerives.ofTheorem hCA) hC))

theorem named_forall_consequent {Γ : NamedTheory} (x : ℕ) {A B : NFormula}
    (h : NamedProvable Γ (.imp A B)) (hf : ¬ free x A) :
    NamedProvable Γ (.imp A (.all x B)) :=
  named_provable_mp (NamedDerives.logical (NamedLogicalAxiom.freshImplication x A B hf))
    (named_provable_ug x h)

theorem named_all_mono {Γ : NamedTheory} (x : ℕ) {A B : NFormula}
    (h : NamedProvable Γ (.imp A B)) : NamedProvable Γ (.imp (.all x A) (.all x B)) := by
  have hi : NamedProvable Γ (.imp (.all x A) A) := by
    have ht := NamedDerives.logical (Γ := Γ) (NamedLogicalAxiom.instantiate x A (.var x) (freeFor_self A x))
    simpa only [NamedProvable, subst_self] using ht
  exact named_forall_consequent x (named_imp_trans hi h) (fun hf => hf.1 rfl)

/-- A pair of actual syntactic implication proofs, not semantic equivalence. -/
def NamedEquivalent (Γ : NamedTheory) (A B : NFormula) : Prop :=
  NamedProvable Γ (.imp A B) ∧ NamedProvable Γ (.imp B A)

theorem namedEquivalent_refl (Γ : NamedTheory) (A : NFormula) : NamedEquivalent Γ A A :=
  ⟨named_implication_identity Γ A, named_implication_identity Γ A⟩

theorem namedEquivalent_symm {Γ : NamedTheory} {A B : NFormula}
    (h : NamedEquivalent Γ A B) : NamedEquivalent Γ B A := ⟨h.2, h.1⟩

theorem namedEquivalent_trans {Γ : NamedTheory} {A B C : NFormula}
    (hAB : NamedEquivalent Γ A B) (hBC : NamedEquivalent Γ B C) : NamedEquivalent Γ A C :=
  ⟨named_imp_trans hAB.1 hBC.1, named_imp_trans hBC.2 hAB.2⟩

theorem namedEquivalent_neg {Γ : NamedTheory} {A B : NFormula}
    (h : NamedEquivalent Γ A B) : NamedEquivalent Γ (.neg A) (.neg B) :=
  ⟨named_contraposition h.2, named_contraposition h.1⟩

theorem namedEquivalent_imp {Γ : NamedTheory} {A A' B B' : NFormula}
    (hA : NamedEquivalent Γ A A') (hB : NamedEquivalent Γ B B') :
    NamedEquivalent Γ (.imp A B) (.imp A' B') :=
  ⟨named_imp_mono hA.2 hB.1, named_imp_mono hA.1 hB.2⟩

theorem namedEquivalent_all {Γ : NamedTheory} (x : ℕ) {A B : NFormula}
    (h : NamedEquivalent Γ A B) : NamedEquivalent Γ (.all x A) (.all x B) :=
  ⟨named_all_mono x h.1, named_all_mono x h.2⟩

theorem namedEquivalent_conj {Γ : NamedTheory} {A A' B B' : NFormula}
    (hA : NamedEquivalent Γ A A') (hB : NamedEquivalent Γ B B') :
    NamedEquivalent Γ (.conj A B) (.conj A' B') :=
  namedEquivalent_neg (namedEquivalent_imp hA (namedEquivalent_neg hB))

theorem namedEquivalent_disj {Γ : NamedTheory} {A A' B B' : NFormula}
    (hA : NamedEquivalent Γ A A') (hB : NamedEquivalent Γ B B') :
    NamedEquivalent Γ (.disj A B) (.disj A' B') :=
  namedEquivalent_imp (namedEquivalent_neg hA) hB

theorem namedEquivalent_iff {Γ : NamedTheory} {A A' B B' : NFormula}
    (hA : NamedEquivalent Γ A A') (hB : NamedEquivalent Γ B B') :
    NamedEquivalent Γ (.iff A B) (.iff A' B') :=
  namedEquivalent_conj (namedEquivalent_imp hA hB) (namedEquivalent_imp hB hA)

theorem namedEquivalent_ex {Γ : NamedTheory} (x : ℕ) {A B : NFormula}
    (h : NamedEquivalent Γ A B) : NamedEquivalent Γ (.ex x A) (.ex x B) :=
  namedEquivalent_neg (namedEquivalent_all x (namedEquivalent_neg h))

theorem named_all_alpha (Γ : NamedTheory) (A : NFormula) (x y : ℕ)
    (hxy : x ≠ y) (hb : nameBound A ≤ y) :
    NamedEquivalent Γ (.all x A) (.all y (subst x (.var y) A)) := by
  have hforward : NamedProvable Γ (.imp (.all x A) (subst x (.var y) A)) :=
    NamedDerives.logical (NamedLogicalAxiom.instantiate x A (.var y) (freeFor_fresh_target A x y hb))
  have hback : NamedProvable Γ (.imp (.all y (subst x (.var y) A)) A) := by
    have ht := NamedDerives.logical (Γ := Γ) (NamedLogicalAxiom.instantiate y
      (subst x (.var y) A) (.var x) (freeFor_inverse_fresh A x y hb))
    simpa only [NamedProvable, subst_inverse_fresh A x y hb] using ht
  exact ⟨named_forall_consequent y hforward (fun hf => not_free_of_nameBound A y hb hf.2),
    named_forall_consequent x hback (fun hf => subst_removes_source A x y hxy hf.2)⟩

theorem named_ex_alpha (Γ : NamedTheory) (A : NFormula) (x y : ℕ)
    (hxy : x ≠ y) (hb : nameBound A ≤ y) :
    NamedEquivalent Γ (.ex x A) (.ex y (subst x (.var y) A)) :=
  namedEquivalent_neg (named_all_alpha Γ (.neg A) x y hxy hb)

/-- Fresh alpha-conversion, closed under contexts, symmetry, and transitivity.
The relation is independent of Γ and of any provability predicate. -/
inductive FreshAlpha : NFormula → NFormula → Prop where
  | refl (A : NFormula) : FreshAlpha A A
  | symm {A B : NFormula} : FreshAlpha A B → FreshAlpha B A
  | trans {A B C : NFormula} : FreshAlpha A B → FreshAlpha B C → FreshAlpha A C
  | neg {A B : NFormula} : FreshAlpha A B → FreshAlpha (.neg A) (.neg B)
  | conj {A A' B B' : NFormula} : FreshAlpha A A' → FreshAlpha B B' →
      FreshAlpha (.conj A B) (.conj A' B')
  | disj {A A' B B' : NFormula} : FreshAlpha A A' → FreshAlpha B B' →
      FreshAlpha (.disj A B) (.disj A' B')
  | imp {A A' B B' : NFormula} : FreshAlpha A A' → FreshAlpha B B' →
      FreshAlpha (.imp A B) (.imp A' B')
  | iff {A A' B B' : NFormula} : FreshAlpha A A' → FreshAlpha B B' →
      FreshAlpha (.iff A B) (.iff A' B')
  | ex (x : ℕ) {A B : NFormula} : FreshAlpha A B → FreshAlpha (.ex x A) (.ex x B)
  | all (x : ℕ) {A B : NFormula} : FreshAlpha A B → FreshAlpha (.all x A) (.all x B)
  | rename_ex (A : NFormula) (x y : ℕ) : x ≠ y → nameBound A ≤ y →
      FreshAlpha (.ex x A) (.ex y (subst x (.var y) A))
  | rename_all (A : NFormula) (x y : ℕ) : x ≠ y → nameBound A ≤ y →
      FreshAlpha (.all x A) (.all y (subst x (.var y) A))

theorem freshAlpha_equivalent {A B : NFormula} (h : FreshAlpha A B) (Γ : NamedTheory) :
    NamedEquivalent Γ A B := by
  induction h with
  | refl A => exact namedEquivalent_refl Γ A
  | symm h ih => exact namedEquivalent_symm ih
  | trans hAB hBC ihAB ihBC => exact namedEquivalent_trans ihAB ihBC
  | neg h ih => exact namedEquivalent_neg ih
  | conj hA hB ihA ihB => exact namedEquivalent_conj ihA ihB
  | disj hA hB ihA ihB => exact namedEquivalent_disj ihA ihB
  | imp hA hB ihA ihB => exact namedEquivalent_imp ihA ihB
  | iff hA hB ihA ihB => exact namedEquivalent_iff ihA ihB
  | ex x h ih => exact namedEquivalent_ex x ih
  | all x h ih => exact namedEquivalent_all x ih
  | rename_ex A x y hxy hb => exact named_ex_alpha Γ A x y hxy hb
  | rename_all A x y hxy hb => exact named_all_alpha Γ A x y hxy hb

theorem freshAlpha_provable_iff {A B : NFormula} (h : FreshAlpha A B) (Γ : NamedTheory) :
    NamedProvable Γ A ↔ NamedProvable Γ B := by
  have he := freshAlpha_equivalent h Γ
  exact ⟨fun hA => named_provable_mp he.1 hA, fun hB => named_provable_mp he.2 hB⟩

/-- A canonical always-available fresh name; the old binder may be absent from A. -/
def freshBinder (A : NFormula) (x : ℕ) : ℕ := max (nameBound A) (x + 1)

theorem freshBinder_alpha (A : NFormula) (x : ℕ) :
    FreshAlpha (.all x A) (.all (freshBinder A x) (subst x (.var (freshBinder A x)) A)) := by
  apply FreshAlpha.rename_all
  · have hx : x + 1 ≤ freshBinder A x := Nat.le_max_right _ _
    omega
  · exact Nat.le_max_left _ _

/-- A binder can be renamed inside a negated implication, preserving proofs. -/
theorem alpha_under_negated_implication (Γ : NamedTheory) (A C : NFormula) (x : ℕ) :
    NamedProvable Γ (.neg (.imp (.all x A) C)) ↔
      NamedProvable Γ (.neg (.imp (.all (freshBinder A x)
        (subst x (.var (freshBinder A x)) A)) C)) :=
  freshAlpha_provable_iff (FreshAlpha.neg (FreshAlpha.imp (freshBinder_alpha A x) (FreshAlpha.refl C))) Γ

end PsNamed
end YuTong.Presburger
