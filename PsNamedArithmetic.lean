module

public import PsReverseTranslation

/-!
Native named arithmetic schemes for the corrected additive Ps presentation.
The definitions use named syntax directly, not an image of scoped axioms.
Actual scoped Ps proofs translate back without a compatibility hypothesis.
Forward translation here targets the explicitly defined open scoped schemes;
their derivability from the existing closed PsTheory remains a separate task.
Lean compilation and kernel axiom inspection are pending the local verifier.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger
namespace PsNamed

def namedP1 (x y : ℕ) : NFormula :=
  .imp (.eq (.var x) (.var y)) (.eq (.succ (.var x)) (.succ (.var y)))
def namedP2 (x y : ℕ) : NFormula :=
  .imp (.eq (.succ (.var x)) (.succ (.var y))) (.eq (.var x) (.var y))
def namedP3 (x : ℕ) : NFormula := .neg (.eq (.succ (.var x)) .zero)
def namedP4 (x : ℕ) : NFormula := .eq (.add (.var x) .zero) (.var x)
/-- Corrected P5, as in the previously audited scoped family. -/
def namedP5 (x y : ℕ) : NFormula :=
  .eq (.add (.var x) (.succ (.var y))) (.succ (.add (.var x) (.var y)))
def namedP8 (x : ℕ) (A : NFormula) : NFormula :=
  .imp (subst x .zero A)
    (.imp (.all x (.imp A (subst x (.succ (.var x)) A))) (.all x A))

/-- Open schemes, interpreted globally, with the source P8 free-occurrence
condition. No multiplication schemes P6 or P7 are present. -/
inductive NamedPsAxiom : NFormula → Prop where
  | ofP1 (x y : ℕ) : NamedPsAxiom (namedP1 x y)
  | ofP2 (x y : ℕ) : NamedPsAxiom (namedP2 x y)
  | ofP3 (x : ℕ) : NamedPsAxiom (namedP3 x)
  | ofP4 (x : ℕ) : NamedPsAxiom (namedP4 x)
  | ofP5 (x y : ℕ) : NamedPsAxiom (namedP5 x y)
  | ofP8 (x : ℕ) (A : NFormula) (hfree : free x A) : NamedPsAxiom (namedP8 x A)

def NamedPsTheory : NamedTheory := NamedPsAxiom

theorem freeFor_zero (A : NFormula) (x : ℕ) : FreeFor x .zero A := by
  induction A with
  | eq s t => trivial
  | neg A ih => exact ih
  | conj A B ihA ihB => exact ⟨ihA, ihB⟩
  | disj A B ihA ihB => exact ⟨ihA, ihB⟩
  | imp A B ihA ihB => exact ⟨ihA, ihB⟩
  | iff A B ihA ihB => exact ⟨ihA, ihB⟩
  | ex y A ih => by_cases hyx : y = x <;> simp [FreeFor, occurs, hyx, ih]
  | all y A ih => by_cases hyx : y = x <;> simp [FreeFor, occurs, hyx, ih]

theorem freeFor_successor_self (A : NFormula) (x : ℕ) :
    FreeFor x (.succ (.var x)) A := by
  induction A with
  | eq s t => trivial
  | neg A ih => exact ih
  | conj A B ihA ihB => exact ⟨ihA, ihB⟩
  | disj A B ihA ihB => exact ⟨ihA, ihB⟩
  | imp A B ihA ihB => exact ⟨ihA, ihB⟩
  | iff A B ihA ihB => exact ⟨ihA, ihB⟩
  | ex y A ih => by_cases hyx : y = x <;> simp [FreeFor, occurs, hyx, ih]
  | all y A ih => by_cases hyx : y = x <;> simp [FreeFor, occurs, hyx, ih]

theorem namedP8_valid (x : ℕ) (A : NFormula) (ρ : Assignment) : eval (namedP8 x A) ρ := by
  change eval (subst x .zero A) ρ →
    (∀ v, eval A (update ρ x v) → eval (subst x (.succ (.var x)) A) (update ρ x v)) →
    ∀ v, eval A (update ρ x v)
  intro hb hs v
  have hz : eval A (update ρ x 0) := (subst_eval x .zero A ρ (freeFor_zero A x)).mp hb
  induction v with
  | zero => exact hz
  | succ v ih =>
      have ht := (subst_eval x (.succ (.var x)) A (update ρ x v)
        (freeFor_successor_self A x)).mp (hs v ih)
      simpa only [termEval, update_same, update_shadow] using ht

theorem namedPsAxiom_valid {A : NFormula} (h : NamedPsAxiom A) (ρ : Assignment) : eval A ρ := by
  cases h with
  | ofP1 x y =>
      change ρ x = ρ y → ρ x + 1 = ρ y + 1
      exact fun he => congrArg (fun z : ℕ => z + 1) he
  | ofP2 x y =>
      change ρ x + 1 = ρ y + 1 → ρ x = ρ y
      omega
  | ofP3 x =>
      change ¬ ρ x + 1 = 0
      omega
  | ofP4 x => exact Nat.add_zero (ρ x)
  | ofP5 x y => exact (Nat.add_assoc (ρ x) (ρ y) 1).symm
  | ofP8 x A _ => exact namedP8_valid x A ρ

theorem namedPs_sound {A : NFormula} (h : NamedProvable NamedPsTheory A) :
    ∀ ρ : Assignment, eval A ρ :=
  named_provable_sound (fun _ hA ρ => namedPsAxiom_valid hA ρ) h

theorem namedPs_consistent (A : NFormula) :
    ¬ (NamedProvable NamedPsTheory A ∧ NamedProvable NamedPsTheory (.neg A)) :=
  named_theory_consistent (fun _ hA ρ => namedPsAxiom_valid hA ρ) A

/-- Free occurrence is retained by reification when binder names are fresh. -/
theorem reifyTerm_occurs_of_scoped {n : ℕ} (t : Term n) (names : Fin n → ℕ) (i : Fin n)
    (h : PsArithmetic.termOccurs i t) : occurs (names i) (reifyTerm names t) := by
  revert h
  induction t with
  | zero => intro h; exact h.elim
  | var j => intro h; change i = j at h; subst j; rfl
  | succ t ih => intro h; exact ih h
  | add t u iht ihu => intro h; exact h.elim (fun ht => Or.inl (iht ht)) (fun hu => Or.inr (ihu hu))

theorem reifyFormula_free_of_scoped : {n : ℕ} → (A : Original.Syntax n) → (k : ℕ) →
    (names : Fin n → ℕ) → NamesBelow names k → (i : Fin n) →
    PsArithmetic.freeOccurs i A → free (names i) (reifyFormula k names A)
  | _, .eq s t, _k, names, _hb, i, h => h.elim
      (fun hs => Or.inl (reifyTerm_occurs_of_scoped s names i hs))
      (fun ht => Or.inr (reifyTerm_occurs_of_scoped t names i ht))
  | _, .neg A, k, names, hb, i, h => reifyFormula_free_of_scoped A k names hb i h
  | _, .conj A B, k, names, hb, i, h => h.elim
      (fun ha => Or.inl (reifyFormula_free_of_scoped A k names hb i ha))
      (fun hb' => Or.inr (reifyFormula_free_of_scoped B k names hb i hb'))
  | _, .disj A B, k, names, hb, i, h => h.elim
      (fun ha => Or.inl (reifyFormula_free_of_scoped A k names hb i ha))
      (fun hb' => Or.inr (reifyFormula_free_of_scoped B k names hb i hb'))
  | _, .imp A B, k, names, hb, i, h => h.elim
      (fun ha => Or.inl (reifyFormula_free_of_scoped A k names hb i ha))
      (fun hb' => Or.inr (reifyFormula_free_of_scoped B k names hb i hb'))
  | _, .iff A B, k, names, hb, i, h => h.elim
      (fun ha => Or.inl (reifyFormula_free_of_scoped A k names hb i ha))
      (fun hb' => Or.inr (reifyFormula_free_of_scoped B k names hb i hb'))
  | _, .ex A, k, names, hb, i, h =>
      ⟨Nat.ne_of_lt (hb i), reifyFormula_free_of_scoped A (k + 1) (extendNames names k)
        (extendNames_below names k hb) i.succ h⟩
  | _, .all A, k, names, hb, i, h =>
      ⟨Nat.ne_of_lt (hb i), reifyFormula_free_of_scoped A (k + 1) (extendNames names k)
        (extendNames_below names k hb) i.succ h⟩

theorem reify_successorInstance {n : ℕ} (A : Original.Syntax (n + 1)) (k : ℕ)
    (names : Fin n → ℕ) (hb : NamesBelow names k) :
    reifyFormula (k + 1) (extendNames names k) (PsArithmetic.successorInstance A) =
      subst k (.succ (.var k)) (reifyFormula (k + 1) (extendNames names k) A) := by
  unfold PsArithmetic.successorInstance
  apply reifyFormula_subst_named A (k + 1) (extendNames names k) (extendNames names k)
    _ k (.succ (.var k)) (Nat.lt_succ_self k)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [reifyTerm, extendNames, termSubst]
  · have hj : names j ≠ k := Nat.ne_of_lt (hb j)
    simp [reifyTerm, extendNames, termSubst, hj]

theorem reify_p8_equivalent {n : ℕ} (Γ : NamedTheory) (A : Original.Syntax (n + 1))
    (k : ℕ) (names : Fin n → ℕ) (hb : NamesBelow names k) :
    NamedEquivalent Γ (namedP8 k (reifyFormula (k + 1) (extendNames names k) A))
      (reifyFormula k names (PsArithmetic.p8 A)) := by
  unfold namedP8 PsArithmetic.p8
  simp only [reifyFormula]
  rw [reify_successorInstance A k names hb]
  exact namedEquivalent_imp (reify_instantiate_equivalent Γ A .zero k names hb)
    (namedEquivalent_refl Γ _)

theorem reified_p8_namedPs {n : ℕ} (A : Original.Syntax (n + 1))
    (hfree : PsArithmetic.freeOccurs 0 A) (k : ℕ) (names : Fin n → ℕ)
    (hb : NamesBelow names k) : NamedProvable NamedPsTheory (reifyFormula k names (PsArithmetic.p8 A)) := by
  have hf : free k (reifyFormula (k + 1) (extendNames names k) A) :=
    reifyFormula_free_of_scoped A (k + 1) (extendNames names k)
      (extendNames_below names k hb) 0 hfree
  have hp := named_provable_hypothesis (Γ := NamedPsTheory) _ (NamedPsAxiom.ofP8 k _ hf)
  exact named_provable_mp (reify_p8_equivalent NamedPsTheory A k names hb).1 hp

/-- Closing an open formula uses only named universal generalization. -/
theorem reify_close_provable : {n : ℕ} → (Γ : NamedTheory) → (A : Original.Syntax n) →
    (∀ k names, NamesBelow names k → NamedProvable Γ (reifyFormula k names A)) →
    ∀ k (names : Fin 0 → ℕ), NamedProvable Γ (reifyFormula k names (PsArithmetic.close A))
  | 0, _Γ, _A, h, k, names => h k names (fun i => Fin.elim0 i)
  | _n + 1, Γ, A, h, k, names =>
      reify_close_provable Γ (.all A)
        (fun l ns hb => named_provable_ug l
          (h (l + 1) (extendNames ns l) (extendNames_below ns l hb))) k names

theorem closed_arithmetic_reify_namedPs {A : Original.Syntax 0}
    (h : PsArithmetic.NonlogicalAxiom A) (k : ℕ) (names : Fin 0 → ℕ) :
    NamedProvable NamedPsTheory (reifyFormula k names A) := by
  cases h with
  | ofP1 =>
      exact reify_close_provable NamedPsTheory PsArithmetic.p1
        (fun l ns hb => named_provable_hypothesis _ (NamedPsAxiom.ofP1 (ns 0) (ns 1))) k names
  | ofP2 =>
      exact reify_close_provable NamedPsTheory PsArithmetic.p2
        (fun l ns hb => named_provable_hypothesis _ (NamedPsAxiom.ofP2 (ns 0) (ns 1))) k names
  | ofP3 =>
      exact reify_close_provable NamedPsTheory PsArithmetic.p3
        (fun l ns hb => named_provable_hypothesis _ (NamedPsAxiom.ofP3 (ns 0))) k names
  | ofP4 =>
      exact reify_close_provable NamedPsTheory PsArithmetic.p4
        (fun l ns hb => named_provable_hypothesis _ (NamedPsAxiom.ofP4 (ns 0))) k names
  | ofP5 =>
      exact reify_close_provable NamedPsTheory PsArithmetic.p5
        (fun l ns hb => named_provable_hypothesis _ (NamedPsAxiom.ofP5 (ns 0) (ns 1))) k names
  | ofP8 A hf =>
      exact reify_close_provable NamedPsTheory (PsArithmetic.p8 A)
        (reified_p8_namedPs A hf) k names

/-- An environment equality for variables extends to arbitrary terms. -/
theorem reifyTerm_subst_names {n m : ℕ} (t : Term n) (src : Fin n → ℕ)
    (dst : Fin m → ℕ) (σ : Fin n → Term m)
    (h : ∀ i, reifyTerm dst (σ i) = .var (src i)) :
    reifyTerm dst (PsArithmetic.substTerm σ t) = reifyTerm src t := by
  induction t with
  | zero => rfl
  | var i => exact h i
  | succ t ih => exact congrArg NTerm.succ ih
  | add s t ihs iht => exact congrArg₂ NTerm.add ihs iht

theorem reify_liftSubst_names {n m : ℕ} (src : Fin n → ℕ) (dst : Fin m → ℕ)
    (σ : Fin n → Term m) (k : ℕ) (h : ∀ i, reifyTerm dst (σ i) = .var (src i)) :
    ∀ i, reifyTerm (extendNames dst k) (PsArithmetic.liftSubst σ i) =
      .var (extendNames src k i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change reifyTerm (extendNames dst k) ((σ j).rename Fin.succ) = .var (src j)
    rw [reifyTerm_shift]
    exact h j

theorem reifyFormula_subst_names : {n m : ℕ} → (A : Original.Syntax n) → (k : ℕ) →
    (src : Fin n → ℕ) → (dst : Fin m → ℕ) → (σ : Fin n → Term m) →
    (∀ i, reifyTerm dst (σ i) = .var (src i)) →
    reifyFormula k dst (PsArithmetic.subst σ A) = reifyFormula k src A
  | _, _, .eq s t, _k, src, dst, σ, h => congrArg₂ NFormula.eq
      (reifyTerm_subst_names s src dst σ h) (reifyTerm_subst_names t src dst σ h)
  | _, _, .neg A, k, src, dst, σ, h =>
      congrArg NFormula.neg (reifyFormula_subst_names A k src dst σ h)
  | _, _, .conj A B, k, src, dst, σ, h => congrArg₂ NFormula.conj
      (reifyFormula_subst_names A k src dst σ h) (reifyFormula_subst_names B k src dst σ h)
  | _, _, .disj A B, k, src, dst, σ, h => congrArg₂ NFormula.disj
      (reifyFormula_subst_names A k src dst σ h) (reifyFormula_subst_names B k src dst σ h)
  | _, _, .imp A B, k, src, dst, σ, h => congrArg₂ NFormula.imp
      (reifyFormula_subst_names A k src dst σ h) (reifyFormula_subst_names B k src dst σ h)
  | _, _, .iff A B, k, src, dst, σ, h => congrArg₂ NFormula.iff
      (reifyFormula_subst_names A k src dst σ h) (reifyFormula_subst_names B k src dst σ h)
  | _, _, .ex A, k, src, dst, σ, h => congrArg (NFormula.ex k)
      (reifyFormula_subst_names A (k + 1) (extendNames src k) (extendNames dst k)
        (PsArithmetic.liftSubst σ) (reify_liftSubst_names src dst σ k h))
  | _, _, .all A, k, src, dst, σ, h => congrArg (NFormula.all k)
      (reifyFormula_subst_names A (k + 1) (extendNames src k) (extendNames dst k)
        (PsArithmetic.liftSubst σ) (reify_liftSubst_names src dst σ k h))

theorem reify_lift_tail {n : ℕ} (A : Original.Syntax n) (k : ℕ) (names : Fin (n + 1) → ℕ) :
    reifyFormula k names (PsLogic.liftFormula A) = reifyFormula k (fun i => names i.succ) A :=
  reifyFormula_subst_names A k (fun i => names i.succ) names (fun i => .var i.succ) (fun _ => rfl)

theorem reify_embedClosed : {n : ℕ} → (A : Original.Syntax 0) → (k : ℕ) → (names : Fin n → ℕ) →
    reifyFormula k names (PsCalculus.embedClosed A) =
      reifyFormula k (fun i : Fin 0 => Fin.elim0 i) A
  | 0, A, k, names => by
      have he : names = (fun i : Fin 0 => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
      simp only [PsCalculus.embedClosed, he]
  | n + 1, A, k, names => by
      change reifyFormula k names (PsLogic.liftFormula (PsCalculus.embedClosed (n := n) A)) = _
      rw [reify_lift_tail, reify_embedClosed]

/-- The reverse theory-axiom obligation is discharged for the actual PsTheory. -/
theorem ps_reification_compatible : ReificationCompatible PsCalculus.PsTheory NamedPsTheory := by
  intro n A hA k names hb
  rcases hA with ⟨B, hB, rfl⟩
  rw [reify_embedClosed]
  exact closed_arithmetic_reify_namedPs hB k _

theorem ps_provable_named {n : ℕ} {A : Original.Syntax n}
    (h : PsCalculus.Provable PsCalculus.PsTheory A)
    (k : ℕ) (names : Fin n → ℕ) (hb : NamesBelow names k) :
    NamedProvable NamedPsTheory (reifyFormula k names A) :=
  scopedProvable_reify ps_reification_compatible h k names hb

theorem ps_provable_named_canonical {n : ℕ} {A : Original.Syntax n}
    (h : PsCalculus.Provable PsCalculus.PsTheory A) : NamedProvable NamedPsTheory (canonicalReify A) :=
  scopedProvable_canonicalReify ps_reification_compatible h

theorem ps_closed_provable_named {A : Original.Syntax 0}
    (h : PsCalculus.Provable PsCalculus.PsTheory A) : NamedProvable NamedPsTheory (canonicalReify A) :=
  ps_provable_named_canonical h

/-- Forward schema translation, retaining all parameters. -/
theorem named_successor_toScoped {n : ℕ} (f : ℕ → Fin n) (x : ℕ) (A : NFormula) :
    toScoped (bindIndex f x) (subst x (.succ (.var x)) A) =
      PsArithmetic.successorInstance (toScoped (bindIndex f x) A) := by
  unfold PsArithmetic.successorInstance
  apply toScoped_subst_general A x (.succ (.var x)) (bindIndex f x) (bindIndex f x) _
    (freeFor_successor_self A x)
  intro z hz
  by_cases hzx : z = x
  · subst z
    simp [bindIndex, toScopedTerm]
  · simp [bindIndex, hzx]

theorem namedP8_toScoped {n : ℕ} (f : ℕ → Fin n) (x : ℕ) (A : NFormula) :
    toScoped f (namedP8 x A) = PsArithmetic.p8 (toScoped (bindIndex f x) A) := by
  simp only [namedP8, PsArithmetic.p8, toScoped,
    substitution_translation_eq f A x .zero (freeFor_zero A x),
    named_successor_toScoped, toScopedTerm]

theorem scoped_occurs_of_named {n : ℕ} (t : NTerm) (f : ℕ → Fin n) (x : ℕ)
    (h : occurs x t) : PsArithmetic.termOccurs (f x) (toScopedTerm f t) := by
  revert h
  induction t with
  | zero => intro h; exact h.elim
  | var y => intro h; change x = y at h; subst y; rfl
  | succ t ih => intro h; exact ih h
  | add t u iht ihu => intro h; exact h.elim (fun ht => Or.inl (iht ht)) (fun hu => Or.inr (ihu hu))

theorem scoped_free_of_named : {n : ℕ} → (A : NFormula) → (f : ℕ → Fin n) → (x : ℕ) →
    free x A → PsArithmetic.freeOccurs (f x) (toScoped f A)
  | _, .eq s t, f, x, h => h.elim
      (fun hs => Or.inl (scoped_occurs_of_named s f x hs))
      (fun ht => Or.inr (scoped_occurs_of_named t f x ht))
  | _, .neg A, f, x, h => scoped_free_of_named A f x h
  | _, .conj A B, f, x, h => h.elim
      (fun ha => Or.inl (scoped_free_of_named A f x ha))
      (fun hb => Or.inr (scoped_free_of_named B f x hb))
  | _, .disj A B, f, x, h => h.elim
      (fun ha => Or.inl (scoped_free_of_named A f x ha))
      (fun hb => Or.inr (scoped_free_of_named B f x hb))
  | _, .imp A B, f, x, h => h.elim
      (fun ha => Or.inl (scoped_free_of_named A f x ha))
      (fun hb => Or.inr (scoped_free_of_named B f x hb))
  | _, .iff A B, f, x, h => h.elim
      (fun ha => Or.inl (scoped_free_of_named A f x ha))
      (fun hb => Or.inr (scoped_free_of_named B f x hb))
  | _, .ex y A, f, x, h => by
      have hr := scoped_free_of_named A (bindIndex f y) x h.2
      change PsArithmetic.freeOccurs (f x).succ (toScoped (bindIndex f y) A)
      simpa only [bindIndex, ite_eq_right h.1] using hr
  | _, .all y A, f, x, h => by
      have hr := scoped_free_of_named A (bindIndex f y) x h.2
      change PsArithmetic.freeOccurs (f x).succ (toScoped (bindIndex f y) A)
      simpa only [bindIndex, ite_eq_right h.1] using hr

/-- Open scoped presentation used only for the forward result below.
It is not identified with the existing universally closed PsTheory. -/
inductive OpenPsAxiom : {n : ℕ} → Original.Syntax n → Prop where
  | ofP1 {n : ℕ} (i j : Fin n) : OpenPsAxiom
      (.imp (.eq (.var i) (.var j)) (.eq (.succ (.var i)) (.succ (.var j))))
  | ofP2 {n : ℕ} (i j : Fin n) : OpenPsAxiom
      (.imp (.eq (.succ (.var i)) (.succ (.var j))) (.eq (.var i) (.var j)))
  | ofP3 {n : ℕ} (i : Fin n) : OpenPsAxiom (.neg (.eq (.succ (.var i)) .zero))
  | ofP4 {n : ℕ} (i : Fin n) : OpenPsAxiom (.eq (.add (.var i) .zero) (.var i))
  | ofP5 {n : ℕ} (i j : Fin n) : OpenPsAxiom
      (.eq (.add (.var i) (.succ (.var j))) (.succ (.add (.var i) (.var j))))
  | ofP8 {n : ℕ} (A : Original.Syntax (n + 1)) (hfree : PsArithmetic.freeOccurs 0 A) :
      OpenPsAxiom (PsArithmetic.p8 A)

def OpenPsTheory : PsCalculus.Theory := fun _ A => OpenPsAxiom A

theorem namedPsAxiom_toScoped {n : ℕ} (f : ℕ → Fin n) {A : NFormula}
    (h : NamedPsAxiom A) : OpenPsAxiom (toScoped f A) := by
  cases h with
  | ofP1 x y => exact OpenPsAxiom.ofP1 (f x) (f y)
  | ofP2 x y => exact OpenPsAxiom.ofP2 (f x) (f y)
  | ofP3 x => exact OpenPsAxiom.ofP3 (f x)
  | ofP4 x => exact OpenPsAxiom.ofP4 (f x)
  | ofP5 x y => exact OpenPsAxiom.ofP5 (f x) (f y)
  | ofP8 x A hf =>
      rw [namedP8_toScoped]
      apply OpenPsAxiom.ofP8
      have hr := scoped_free_of_named A (bindIndex f x) x hf
      have hx : bindIndex f x x = 0 := by simp [bindIndex]
      rw [hx] at hr
      exact hr

theorem namedPs_forward_open {n : ℕ} {A : NFormula}
    (h : NamedProvable NamedPsTheory A) (f : ℕ → Fin n) :
    PsCalculus.Provable OpenPsTheory (toScoped f A) :=
  namedProvable_translate (fun _ g _ hA => namedPsAxiom_toScoped g hA) h f

/-- Reverse compatibility also holds for the open scoped presentation. -/
theorem openPs_reification_compatible : ReificationCompatible OpenPsTheory NamedPsTheory := by
  intro n A hA k names hb
  cases hA with
  | ofP1 i j => exact named_provable_hypothesis _ (NamedPsAxiom.ofP1 (names i) (names j))
  | ofP2 i j => exact named_provable_hypothesis _ (NamedPsAxiom.ofP2 (names i) (names j))
  | ofP3 i => exact named_provable_hypothesis _ (NamedPsAxiom.ofP3 (names i))
  | ofP4 i => exact named_provable_hypothesis _ (NamedPsAxiom.ofP4 (names i))
  | ofP5 i j => exact named_provable_hypothesis _ (NamedPsAxiom.ofP5 (names i) (names j))
  | ofP8 A hf => exact reified_p8_namedPs A hf k names hb

/-- Concrete two-way correspondence for the open presentations, with no
remaining theory-axiom compatibility assumptions. -/
theorem openPs_named_iff_positive {n : ℕ} (A : Original.Syntax (n + 1)) :
    PsCalculus.Provable OpenPsTheory A ↔ NamedProvable NamedPsTheory (canonicalReify A) :=
  canonical_provable_iff_positive openPs_reification_compatible
    (fun _ f _ hA => namedPsAxiom_toScoped f hA) A

theorem openPs_closed_named_reverse {A : Original.Syntax 0}
    (h : PsCalculus.Provable OpenPsTheory A) : NamedProvable NamedPsTheory (canonicalReify A) :=
  scopedProvable_canonicalReify openPs_reification_compatible h

/-- Inclusion of the existing Ps presentation into the open presentation
at positive scopes follows through the two syntactic translations. -/
theorem ps_provable_open_positive {n : ℕ} {A : Original.Syntax (n + 1)}
    (h : PsCalculus.Provable PsCalculus.PsTheory A) : PsCalculus.Provable OpenPsTheory A :=
  (openPs_named_iff_positive A).mpr (ps_provable_named_canonical h)

end PsNamed
end YuTong.Presburger
