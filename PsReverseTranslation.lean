module

public import PsReificationCoherence

/-!
Reverse translation of finite scoped Hilbert derivations.
Scoped logical axioms yield proofs of their chosen named reifications.
Theory axioms require an explicit reification compatibility hypothesis.
Reverse translation includes scope zero; the two-way corollaries using the
existing total toScoped map require a left inverse, available at positive scopes.
Named Ps arithmetic-axiom correspondence and Ps completeness remain open.
Lean compilation and kernel axiom inspection are pending.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger
namespace PsNamed

theorem namesBelow_succ {n : ℕ} (names : Fin n → ℕ) (k : ℕ)
    (h : NamesBelow names k) : NamesBelow names (k + 1) :=
  fun i => Nat.lt_trans (h i) (Nat.lt_succ_self k)

/-- Reification cancels the index shift under a newly introduced variable. -/
theorem reifyTerm_shift {n : ℕ} (t : Term n) (names : Fin n → ℕ) (x : ℕ) :
    reifyTerm (extendNames names x) (t.rename Fin.succ) = reifyTerm names t := by
  induction t with
  | zero => rfl
  | var i => rfl
  | succ t ih => exact congrArg NTerm.succ ih
  | add s t ihs iht => exact congrArg₂ NTerm.add ihs iht

/-- A variablewise correspondence lifts to arbitrary terms. -/
theorem reifyTerm_subst_named {n m : ℕ} (s : Term n)
    (src : Fin n → ℕ) (dst : Fin m → ℕ) (σ : Fin n → Term m) (x : ℕ) (t : NTerm)
    (h : ∀ i, reifyTerm dst (σ i) = termSubst x t (.var (src i))) :
    reifyTerm dst (PsArithmetic.substTerm σ s) = termSubst x t (reifyTerm src s) := by
  induction s with
  | zero => rfl
  | var i => exact h i
  | succ s ih => exact congrArg NTerm.succ ih
  | add s u ihs ihu => exact congrArg₂ NTerm.add ihs ihu

theorem reify_liftSubst_correspondence {n m : ℕ}
    (src : Fin n → ℕ) (dst : Fin m → ℕ) (σ : Fin n → Term m) (k x : ℕ) (t : NTerm)
    (hx : x < k) (h : ∀ i, reifyTerm dst (σ i) = termSubst x t (.var (src i))) :
    ∀ i, reifyTerm (extendNames dst k) (PsArithmetic.liftSubst σ i) =
      termSubst x t (.var (extendNames src k i)) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hkx : k ≠ x := by omega
    simp [PsArithmetic.liftSubst, reifyTerm, extendNames, termSubst, hkx]
  · change reifyTerm (extendNames dst k) ((σ j).rename Fin.succ) =
      termSubst x t (.var (src j))
    rw [reifyTerm_shift]
    exact h j

/-- Raw syntactic substitution correspondence, with the source name below the
binder seed. Semantic use still requires the named free-for side condition. -/
theorem reifyFormula_subst_named : {n m : ℕ} → (A : Original.Syntax n) → (k : ℕ) →
    (src : Fin n → ℕ) → (dst : Fin m → ℕ) → (σ : Fin n → Term m) → (x : ℕ) → (t : NTerm) →
    x < k → (∀ i, reifyTerm dst (σ i) = termSubst x t (.var (src i))) →
    reifyFormula k dst (PsArithmetic.subst σ A) = subst x t (reifyFormula k src A)
  | _, _, .eq s u, k, src, dst, σ, x, t, hx, h => congrArg₂ NFormula.eq
      (reifyTerm_subst_named s src dst σ x t h) (reifyTerm_subst_named u src dst σ x t h)
  | _, _, .neg A, k, src, dst, σ, x, t, hx, h =>
      congrArg NFormula.neg (reifyFormula_subst_named A k src dst σ x t hx h)
  | _, _, .conj A B, k, src, dst, σ, x, t, hx, h => congrArg₂ NFormula.conj
      (reifyFormula_subst_named A k src dst σ x t hx h)
      (reifyFormula_subst_named B k src dst σ x t hx h)
  | _, _, .disj A B, k, src, dst, σ, x, t, hx, h => congrArg₂ NFormula.disj
      (reifyFormula_subst_named A k src dst σ x t hx h)
      (reifyFormula_subst_named B k src dst σ x t hx h)
  | _, _, .imp A B, k, src, dst, σ, x, t, hx, h => congrArg₂ NFormula.imp
      (reifyFormula_subst_named A k src dst σ x t hx h)
      (reifyFormula_subst_named B k src dst σ x t hx h)
  | _, _, .iff A B, k, src, dst, σ, x, t, hx, h => congrArg₂ NFormula.iff
      (reifyFormula_subst_named A k src dst σ x t hx h)
      (reifyFormula_subst_named B k src dst σ x t hx h)
  | _, _, .ex A, k, src, dst, σ, x, t, hx, h => by
      have hkx : k ≠ x := by omega
      change .ex k (reifyFormula (k + 1) (extendNames dst k)
        (PsArithmetic.subst (PsArithmetic.liftSubst σ) A)) =
        subst x t (.ex k (reifyFormula (k + 1) (extendNames src k) A))
      rw [subst, ite_eq_right hkx]
      exact congrArg (NFormula.ex k)
        (reifyFormula_subst_named A (k + 1) (extendNames src k) (extendNames dst k)
          (PsArithmetic.liftSubst σ) x t (by omega)
          (reify_liftSubst_correspondence src dst σ k x t hx h))
  | _, _, .all A, k, src, dst, σ, x, t, hx, h => by
      have hkx : k ≠ x := by omega
      change .all k (reifyFormula (k + 1) (extendNames dst k)
        (PsArithmetic.subst (PsArithmetic.liftSubst σ) A)) =
        subst x t (.all k (reifyFormula (k + 1) (extendNames src k) A))
      rw [subst, ite_eq_right hkx]
      exact congrArg (NFormula.all k)
        (reifyFormula_subst_named A (k + 1) (extendNames src k) (extendNames dst k)
          (PsArithmetic.liftSubst σ) x t (by omega)
          (reify_liftSubst_correspondence src dst σ k x t hx h))

theorem reifyFormula_instantiate {n : ℕ} (A : Original.Syntax (n + 1)) (t : Term n)
    (k : ℕ) (names : Fin n → ℕ) (hb : NamesBelow names k) :
    reifyFormula (k + 1) names (PsArithmetic.instantiate A t) =
      subst k (reifyTerm names t) (reifyFormula (k + 1) (extendNames names k) A) := by
  unfold PsArithmetic.instantiate
  apply reifyFormula_subst_named A (k + 1) (extendNames names k) names
    (Fin.cases t (fun i => Term.var i)) k (reifyTerm names t) (Nat.lt_succ_self k)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [extendNames, termSubst]
  · have hj : names j ≠ k := Nat.ne_of_lt (hb j)
    simp [extendNames, reifyTerm, termSubst, hj]

theorem reifyFormula_lift {n : ℕ} (A : Original.Syntax n) (k : ℕ) (names : Fin n → ℕ) :
    reifyFormula (k + 1) (extendNames names k) (PsLogic.liftFormula A) =
      reifyFormula (k + 1) names A := by
  have h := reifyFormula_subst_named A (k + 1) names (extendNames names k)
    (fun i : Fin n => Term.var i.succ) k (.var k) (Nat.lt_succ_self k)
    (fun i => (termSubst_self (.var (names i)) k).symm)
  simpa only [PsLogic.liftFormula, subst_self] using h

theorem reify_instantiation_freeFor {n : ℕ} (A : Original.Syntax (n + 1)) (t : Term n)
    (k : ℕ) (names : Fin n → ℕ) (hb : NamesBelow names k) :
    FreeFor k (reifyTerm names t) (reifyFormula (k + 1) (extendNames names k) A) :=
  reifyFormula_freeFor A (k + 1) (extendNames names k) k (reifyTerm names t)
    (Nat.lt_succ_self k)
    (fun z hz => Nat.lt_trans (reifyTerm_occurs_below names t k hb z hz) (Nat.lt_succ_self k))

/-- Instantiation uses seed k+1 internally, then coherence returns to seed k. -/
theorem reify_instantiate_equivalent {n : ℕ} (Γ : NamedTheory)
    (A : Original.Syntax (n + 1)) (t : Term n) (k : ℕ) (names : Fin n → ℕ)
    (hb : NamesBelow names k) :
    NamedEquivalent Γ
      (subst k (reifyTerm names t) (reifyFormula (k + 1) (extendNames names k) A))
      (reifyFormula k names (PsArithmetic.instantiate A t)) := by
  rw [← reifyFormula_instantiate A t k names hb]
  exact reifyFormula_namedEquivalent Γ (PsArithmetic.instantiate A t)
    (k + 1) k names (namesBelow_succ names k hb) hb

theorem reified_instantiation_provable {n : ℕ} (Γ : NamedTheory)
    (A : Original.Syntax (n + 1)) (t : Term n) (k : ℕ) (names : Fin n → ℕ)
    (hb : NamesBelow names k) :
    NamedProvable Γ (reifyFormula k names (.imp (.all A) (PsArithmetic.instantiate A t))) := by
  have hbase : NamedProvable Γ (.imp
      (.all k (reifyFormula (k + 1) (extendNames names k) A))
      (subst k (reifyTerm names t) (reifyFormula (k + 1) (extendNames names k) A))) :=
    NamedDerives.logical (NamedLogicalAxiom.instantiate k _ _
      (reify_instantiation_freeFor A t k names hb))
  exact named_imp_trans hbase (reify_instantiate_equivalent Γ A t k names hb).1

theorem reified_fresh_implication_provable {n : ℕ} (Γ : NamedTheory)
    (A : Original.Syntax n) (B : Original.Syntax (n + 1))
    (k : ℕ) (names : Fin n → ℕ) (hb : NamesBelow names k) :
    NamedProvable Γ (reifyFormula k names
      (.imp (.all (.imp (PsLogic.liftFormula A) B)) (.imp A (.all B)))) := by
  let C := reifyFormula (k + 1) names A
  let E := reifyFormula k names A
  let D := reifyFormula (k + 1) (extendNames names k) B
  have hf : ¬ free k C := by
    intro h
    obtain ⟨i, hi⟩ := reifyFormula_free A (k + 1) names k h
    have hil := hb i
    omega
  have hbase : NamedProvable Γ (.imp (.all k (.imp C D)) (.imp C (.all k D))) :=
    NamedDerives.logical (NamedLogicalAxiom.freshImplication k C D hf)
  have he : NamedProvable Γ (.imp E C) :=
    (reifyFormula_namedEquivalent Γ A k (k + 1) names hb (namesBelow_succ names k hb)).1
  have hresult := named_imp_trans hbase
    (named_imp_mono he (named_implication_identity Γ (.all k D)))
  change NamedProvable Γ (.imp
    (.all k (.imp (reifyFormula (k + 1) (extendNames names k) (PsLogic.liftFormula A)) D))
    (.imp E (.all k D)))
  rw [reifyFormula_lift]
  exact hresult

theorem reified_equality_replacement_provable {n : ℕ} (Γ : NamedTheory)
    (A : Original.Syntax (n + 1)) (i j : Fin n) (k : ℕ) (names : Fin n → ℕ)
    (hb : NamesBelow names k) :
    NamedProvable Γ (reifyFormula k names (.imp (.eq (.var i) (.var j))
      (.iff (PsArithmetic.instantiate A (.var i)) (PsArithmetic.instantiate A (.var j))))) := by
  let C := reifyFormula (k + 1) (extendNames names k) A
  let E := NFormula.eq (.var (names i)) (.var (names j))
  have hbase : NamedProvable Γ (.imp E
      (.iff (subst k (.var (names i)) C) (subst k (.var (names j)) C))) :=
    NamedDerives.logical (NamedLogicalAxiom.equalityReplacement C k (names i) (names j)
      (reify_instantiation_freeFor A (.var i) k names hb)
      (reify_instantiation_freeFor A (.var j) k names hb))
  have he := namedEquivalent_imp (namedEquivalent_refl Γ E)
    (namedEquivalent_iff (reify_instantiate_equivalent Γ A (.var i) k names hb)
      (reify_instantiate_equivalent Γ A (.var j) k names hb))
  exact named_provable_mp he.1 hbase

/-- Every scoped logical axiom has a proof of this particular reification.
The target is NamedDerives because the source logical axiom is already expanded. -/
theorem logicalAxiom_reify_derives {n : ℕ} {A : Original.Syntax n}
    (h : PsCalculus.LogicalAxiom A) (Γ : NamedTheory) (k : ℕ) (names : Fin n → ℕ)
    (hb : NamesBelow names k) : NamedDerives Γ (reifyFormula k names A) := by
  cases h with
  | k A B =>
      rw [reifyFormula_expand]
      exact named_K Γ (reifyFormula k names A) (reifyFormula k names B)
  | s A B C =>
      rw [reifyFormula_expand]
      exact named_S Γ (reifyFormula k names A) (reifyFormula k names B) (reifyFormula k names C)
  | classicalRule A B =>
      rw [reifyFormula_expand]
      exact named_classical Γ (reifyFormula k names A) (reifyFormula k names B)
  | instantiate A t =>
      rw [reifyFormula_expand]
      exact reified_instantiation_provable Γ A t k names hb
  | freshImplication A B =>
      rw [reifyFormula_expand]
      exact reified_fresh_implication_provable Γ A B k names hb
  | equalityReflexivity =>
      rw [reifyFormula_expand]
      exact NamedDerives.logical (NamedLogicalAxiom.equalityReflexivity k)
  | equalityReplacement A i j =>
      rw [reifyFormula_expand]
      exact reified_equality_replacement_provable Γ A i j k names hb

/-- Each scoped theory axiom must have a named proof at every fresh reification.
Logical axiom translation is proved above and is not assumed in this condition. -/
def ReificationCompatible (Δ : PsCalculus.Theory) (Γ : NamedTheory) : Prop :=
  ∀ (n : ℕ) (A : Original.Syntax n), Δ n A →
    ∀ (k : ℕ) (names : Fin n → ℕ), NamesBelow names k →
      NamedProvable Γ (reifyFormula k names A)

/-- Reverse translation of complete finite derivations, including scope zero. -/
theorem scopedDerives_reify {Δ : PsCalculus.Theory} {Γ : NamedTheory}
    (hΓ : ReificationCompatible Δ Γ) {n : ℕ} {A : Original.Syntax n}
    (h : PsCalculus.Derives Δ A) :
    ∀ (k : ℕ) (names : Fin n → ℕ), NamesBelow names k →
      NamedDerives Γ (reifyFormula k names A) := by
  induction h with
  | hypothesis A hA =>
      intro k names hb
      rw [reifyFormula_expand]
      exact hΓ _ A hA k names hb
  | logical hA =>
      intro k names hb
      exact logicalAxiom_reify_derives hA Γ k names hb
  | mp hAB hA ihAB ihA =>
      intro k names hb
      exact NamedDerives.mp (ihAB k names hb) (ihA k names hb)
  | ug hA ih =>
      intro k names hb
      exact NamedDerives.ug k (ih (k + 1) (extendNames names k) (extendNames_below names k hb))

theorem scopedProvable_reify {Δ : PsCalculus.Theory} {Γ : NamedTheory}
    (hΓ : ReificationCompatible Δ Γ) {n : ℕ} {A : Original.Syntax n}
    (h : PsCalculus.Provable Δ A) (k : ℕ) (names : Fin n → ℕ) (hb : NamesBelow names k) :
    NamedProvable Γ (reifyFormula k names A) := by
  have hr := scopedDerives_reify hΓ h k names hb
  rw [reifyFormula_expand] at hr
  exact hr

theorem scopedProvable_canonicalReify {Δ : PsCalculus.Theory} {Γ : NamedTheory}
    (hΓ : ReificationCompatible Δ Γ) {n : ℕ} {A : Original.Syntax n}
    (h : PsCalculus.Provable Δ A) : NamedProvable Γ (canonicalReify A) :=
  scopedProvable_reify hΓ h n (fun i => i.val) (fun i => i.isLt)

/-- A concrete named axiom image makes reverse compatibility automatic.
This image is not claimed to equal the book's named arithmetic axiom family. -/
def ReifiedTheory (Δ : PsCalculus.Theory) : NamedTheory := fun B =>
  ∃ (n : ℕ) (A : Original.Syntax n) (k : ℕ) (names : Fin n → ℕ),
    Δ n A ∧ NamesBelow names k ∧ B = reifyFormula k names A

theorem reifiedTheory_compatible (Δ : PsCalculus.Theory) :
    ReificationCompatible Δ (ReifiedTheory Δ) := by
  intro n A hA k names hb
  exact named_provable_hypothesis _ ⟨n, A, k, names, hA, hb, rfl⟩

theorem scopedProvable_reify_image {Δ : PsCalculus.Theory} {n : ℕ} {A : Original.Syntax n}
    (h : PsCalculus.Provable Δ A) (k : ℕ) (names : Fin n → ℕ) (hb : NamesBelow names k) :
    NamedProvable (ReifiedTheory Δ) (reifyFormula k names A) :=
  scopedProvable_reify (reifiedTheory_compatible Δ) h k names hb

/-- Two-way proof correspondence where an inverse name-to-index map is available.
Both directions state their theory-axiom compatibility requirements explicitly. -/
theorem scoped_named_provable_iff {Δ : PsCalculus.Theory} {Γ : NamedTheory}
    (hreverse : ReificationCompatible Δ Γ)
    (hforward : ∀ (m : ℕ) (f : ℕ → Fin m) (B : NFormula), Γ B → Δ m (toScoped f B))
    {n : ℕ} (A : Original.Syntax n) (k : ℕ) (names : Fin n → ℕ) (f : ℕ → Fin n)
    (hb : NamesBelow names k) (hi : ∀ i, f (names i) = i) :
    PsCalculus.Provable Δ A ↔ NamedProvable Γ (reifyFormula k names A) := by
  constructor
  · intro h
    exact scopedProvable_reify hreverse h k names hb
  · intro h
    have hr := namedProvable_translate hforward h f
    rw [reifyFormula_roundtrip A k names f hb hi] at hr
    exact hr

theorem canonical_provable_iff_positive {Δ : PsCalculus.Theory} {Γ : NamedTheory}
    (hreverse : ReificationCompatible Δ Γ)
    (hforward : ∀ (m : ℕ) (f : ℕ → Fin m) (B : NFormula), Γ B → Δ m (toScoped f B))
    {n : ℕ} (A : Original.Syntax (n + 1)) :
    PsCalculus.Provable Δ A ↔ NamedProvable Γ (canonicalReify A) :=
  scoped_named_provable_iff hreverse hforward A (n + 1) (fun i => i.val) (indexOfName n)
    (fun i => i.isLt) (indexOfName_val n)

/-- For pure logic, neither compatibility direction needs arithmetic assumptions. -/
theorem pure_logic_provable_iff_positive {n : ℕ} (A : Original.Syntax (n + 1)) :
    PsCalculus.Provable (fun _ _ => False) A ↔
      NamedProvable (fun _ => False) (canonicalReify A) := by
  apply canonical_provable_iff_positive
  · intro m B hB
    exact hB.elim
  · intro m f B hB
    exact hB.elim

theorem pure_logic_closed_reverse (A : Original.Syntax 0)
    (h : PsCalculus.Provable (fun _ _ => False) A) :
    NamedProvable (fun _ => False) (canonicalReify A) := by
  apply scopedProvable_canonicalReify (Δ := fun _ _ => False) (h := h)
  intro n B hB
  exact hB.elim

end PsNamed
end YuTong.Presburger
