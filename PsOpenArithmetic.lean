module

public import PsNamedArithmetic

/-!
Derive the open additive Ps schemes from the original universally closed
PsCalculus.PsTheory. Closure elimination uses only universal instantiation and syntax
identities; proof transport replaces theory leaves by finite derivations.
No semantic truth-to-proof rule or completeness assumption is introduced.
Lean compilation and kernel axiom inspection await the local verifier.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger
namespace PsOpenAxioms

/-- Term substitution by variables is the identity. -/
theorem substTerm_vars {n : ℕ} (t : Term n) : PsArithmetic.substTerm Term.var t = t := by
  induction t <;> simp_all [PsArithmetic.substTerm]

theorem substTerm_composition {n m l : ℕ} (τ : Fin m → Term l)
    (σ : Fin n → Term m) (t : Term n) :
    PsArithmetic.substTerm τ (PsArithmetic.substTerm σ t) = PsArithmetic.substTerm (fun i => PsArithmetic.substTerm τ (σ i)) t := by
  induction t <;> simp_all [PsArithmetic.substTerm]

theorem substTerm_after_rename {n m l : ℕ} (τ : Fin m → Term l)
    (r : Fin n → Fin m) (t : Term n) :
    PsArithmetic.substTerm τ (t.rename r) = PsArithmetic.substTerm (fun i => τ (r i)) t := by
  induction t <;> simp_all [PsArithmetic.substTerm, Term.rename]

theorem rename_after_substTerm {n m l : ℕ} (r : Fin m → Fin l)
    (σ : Fin n → Term m) (t : Term n) :
    (PsArithmetic.substTerm σ t).rename r = PsArithmetic.substTerm (fun i => (σ i).rename r) t := by
  induction t <;> simp_all [PsArithmetic.substTerm, Term.rename]

theorem liftSubst_vars (n : ℕ) :
    PsArithmetic.liftSubst (Term.var : Fin n → Term n) = Term.var := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem substTerm_shift_lift {n m : ℕ} (σ : Fin n → Term m) (t : Term n) :
    PsArithmetic.substTerm (PsArithmetic.liftSubst σ) (t.rename Fin.succ) = (PsArithmetic.substTerm σ t).rename Fin.succ := by
  rw [substTerm_after_rename]
  exact (rename_after_substTerm Fin.succ σ t).symm

theorem liftSubst_composition {n m l : ℕ} (τ : Fin m → Term l)
    (σ : Fin n → Term m) :
    (fun i => PsArithmetic.substTerm (PsArithmetic.liftSubst τ) (PsArithmetic.liftSubst σ i)) =
      PsArithmetic.liftSubst (fun i => PsArithmetic.substTerm τ (σ i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact substTerm_shift_lift τ (σ j)

/-- Syntactic identities, including quantifier bodies. -/
theorem subst_vars : {n : ℕ} → (A : Original.Syntax n) → PsArithmetic.subst Term.var A = A
  | _, .eq t u => congrArg₂ Original.Syntax.eq (substTerm_vars t) (substTerm_vars u)
  | _, .neg A => congrArg Original.Syntax.neg (subst_vars A)
  | _, .conj A B => congrArg₂ Original.Syntax.conj (subst_vars A) (subst_vars B)
  | _, .disj A B => congrArg₂ Original.Syntax.disj (subst_vars A) (subst_vars B)
  | _, .imp A B => congrArg₂ Original.Syntax.imp (subst_vars A) (subst_vars B)
  | _, .iff A B => congrArg₂ Original.Syntax.iff (subst_vars A) (subst_vars B)
  | _, .ex A => by
      simp only [PsArithmetic.subst, liftSubst_vars, subst_vars A]
  | _, .all A => by
      simp only [PsArithmetic.subst, liftSubst_vars, subst_vars A]

theorem subst_composition : {n m l : ℕ} → (τ : Fin m → Term l) →
    (σ : Fin n → Term m) → (A : Original.Syntax n) →
    PsArithmetic.subst τ (PsArithmetic.subst σ A) = PsArithmetic.subst (fun i => PsArithmetic.substTerm τ (σ i)) A
  | _, _, _, τ, σ, .eq t u => congrArg₂ Original.Syntax.eq
      (substTerm_composition τ σ t) (substTerm_composition τ σ u)
  | _, _, _, τ, σ, .neg A => congrArg Original.Syntax.neg (subst_composition τ σ A)
  | _, _, _, τ, σ, .conj A B => congrArg₂ Original.Syntax.conj
      (subst_composition τ σ A) (subst_composition τ σ B)
  | _, _, _, τ, σ, .disj A B => congrArg₂ Original.Syntax.disj
      (subst_composition τ σ A) (subst_composition τ σ B)
  | _, _, _, τ, σ, .imp A B => congrArg₂ Original.Syntax.imp
      (subst_composition τ σ A) (subst_composition τ σ B)
  | _, _, _, τ, σ, .iff A B => congrArg₂ Original.Syntax.iff
      (subst_composition τ σ A) (subst_composition τ σ B)
  | _, _, _, τ, σ, .ex A => by
      simp only [PsArithmetic.subst, subst_composition (PsArithmetic.liftSubst τ) (PsArithmetic.liftSubst σ) A,
        liftSubst_composition]
  | _, _, _, τ, σ, .all A => by
      simp only [PsArithmetic.subst, subst_composition (PsArithmetic.liftSubst τ) (PsArithmetic.liftSubst σ) A,
        liftSubst_composition]

/-- Instantiating the head after a lifted substitution reconstructs a
simultaneous substitution, without capturing parameters. -/
theorem instantiate_liftSubst {n m : ℕ} (A : Original.Syntax (n + 1))
    (σ : Fin n → Term m) (t : Term m) :
    PsArithmetic.instantiate (PsArithmetic.subst (PsArithmetic.liftSubst σ) A) t = PsArithmetic.subst (Fin.cases (motive := fun _ => Term m) t σ) A := by
  unfold PsArithmetic.instantiate
  rw [subst_composition]
  have he : (fun i => PsArithmetic.substTerm (Fin.cases (motive := fun _ => Term m) t (fun j => Term.var j)) (PsArithmetic.liftSubst σ i)) =
      Fin.cases (motive := fun _ => Term m) t σ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change PsArithmetic.substTerm (Fin.cases (motive := fun _ => Term m) t (fun j => Term.var j)) ((σ j).rename Fin.succ) = σ j
      rw [substTerm_after_rename]
      exact substTerm_vars (σ j)
  rw [he]

/-- The existing repeated-lift embedding agrees with the unique substitution
out of the empty scope. -/
theorem embedClosed_eq_subst : {n : ℕ} → (A : Original.Syntax 0) →
    PsCalculus.embedClosed (n := n) A = PsArithmetic.subst (fun i : Fin 0 => Fin.elim0 i) A
  | 0, A => by
      have he : (fun i : Fin 0 => (Fin.elim0 i : Term 0)) = Term.var :=
        funext (fun i => Fin.elim0 i)
      rw [he, subst_vars]
      rfl
  | n + 1, A => by
      change PsArithmetic.subst (fun j : Fin n => Term.var j.succ) (PsCalculus.embedClosed (n := n) A) = _
      rw [embedClosed_eq_subst (n := n) A, subst_composition]
      have he : (fun i : Fin 0 => PsArithmetic.substTerm (fun j : Fin n => Term.var j.succ)
          (Fin.elim0 i)) = (fun i : Fin 0 => (Fin.elim0 i : Term (n + 1))) :=
        funext (fun i => Fin.elim0 i)
      rw [he]

/-- Eliminate a full universal closure into ANY finite target scope, with
arbitrary term instances, including zero source/target scope. -/
theorem closure_instance : {n : ℕ} → (Γ : PsCalculus.Theory) → (A : Original.Syntax n) →
    {m : ℕ} → (σ : Fin n → Term m) →
    PsCalculus.Provable Γ (PsCalculus.embedClosed (n := m) (PsArithmetic.close A)) → PsCalculus.Provable Γ (PsArithmetic.subst σ A)
  | 0, Γ, A, m, σ, h => by
      have he : σ = (fun i : Fin 0 => (Fin.elim0 i : Term m)) :=
        funext (fun i => Fin.elim0 i)
      rw [he, ← embedClosed_eq_subst]
      exact h
  | n + 1, Γ, A, m, σ, h => by
      have hp : PsCalculus.Provable Γ (.all (PsArithmetic.subst (PsArithmetic.liftSubst (fun i => σ i.succ)) A)) :=
        closure_instance Γ (.all A) (fun i => σ i.succ) h
      have hi := PsCalculus.provable_instantiation (PsArithmetic.subst (PsArithmetic.liftSubst (fun i => σ i.succ)) A) (σ 0) hp
      rw [instantiate_liftSubst] at hi
      have he : Fin.cases (motive := fun _ => Term m) (σ 0) (fun i => σ i.succ) = σ := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      rw [he] at hi
      exact hi

/-- Every instance of a closed nonlogical axiom has a finite Ps proof. -/
theorem arithmetic_closure_instance {n m : ℕ} (A : Original.Syntax n)
    (hA : PsArithmetic.NonlogicalAxiom (PsArithmetic.close A)) (σ : Fin n → Term m) :
    PsCalculus.Provable PsCalculus.PsTheory (PsArithmetic.subst σ A) := by
  apply closure_instance PsCalculus.PsTheory A σ
  exact PsCalculus.provable_hypothesis _ ⟨PsArithmetic.close A, hA, rfl⟩

theorem arithmetic_open_provable {n : ℕ} (A : Original.Syntax n)
    (hA : PsArithmetic.NonlogicalAxiom (PsArithmetic.close A)) : PsCalculus.Provable PsCalculus.PsTheory A := by
  have h := arithmetic_closure_instance A hA (Term.var : Fin n → Term n)
  simpa only [subst_vars] using h

/-- P1-P5 may now be instantiated by arbitrary additive-language terms. -/
theorem p1_terms_provable {n : ℕ} (t u : Term n) :
    PsCalculus.Provable PsCalculus.PsTheory (.imp (.eq t u) (.eq (.succ t) (.succ u))) := by
  exact arithmetic_closure_instance PsArithmetic.p1 PsArithmetic.NonlogicalAxiom.ofP1 (Fin.cases t (fun _ => u))

theorem p2_terms_provable {n : ℕ} (t u : Term n) :
    PsCalculus.Provable PsCalculus.PsTheory (.imp (.eq (.succ t) (.succ u)) (.eq t u)) := by
  exact arithmetic_closure_instance PsArithmetic.p2 PsArithmetic.NonlogicalAxiom.ofP2 (Fin.cases t (fun _ => u))

theorem p3_term_provable {n : ℕ} (t : Term n) :
    PsCalculus.Provable PsCalculus.PsTheory (.neg (.eq (.succ t) .zero)) := by
  exact arithmetic_closure_instance PsArithmetic.p3 PsArithmetic.NonlogicalAxiom.ofP3 (fun _ => t)

theorem p4_term_provable {n : ℕ} (t : Term n) :
    PsCalculus.Provable PsCalculus.PsTheory (.eq (.add t .zero) t) := by
  exact arithmetic_closure_instance PsArithmetic.p4 PsArithmetic.NonlogicalAxiom.ofP4 (fun _ => t)

theorem p5_terms_provable {n : ℕ} (t u : Term n) :
    PsCalculus.Provable PsCalculus.PsTheory (.eq (.add t (.succ u)) (.succ (.add t u))) := by
  exact arithmetic_closure_instance PsArithmetic.p5 PsArithmetic.NonlogicalAxiom.ofP5 (Fin.cases t (fun _ => u))

theorem p8_open_provable {n : ℕ} (A : Original.Syntax (n + 1))
    (hf : PsArithmetic.freeOccurs 0 A) : PsCalculus.Provable PsCalculus.PsTheory (PsArithmetic.p8 A) :=
  arithmetic_open_provable (PsArithmetic.p8 A) (PsArithmetic.NonlogicalAxiom.ofP8 A hf)

/-- Discharge all six constructors of the open arithmetic family inside
exactly the original PsCalculus.PsTheory, without changing its axiom predicate. -/
theorem openPsAxiom_provable {n : ℕ} {A : Original.Syntax n}
    (h : PsNamed.OpenPsAxiom A) : PsCalculus.Provable PsCalculus.PsTheory A := by
  cases h with
  | ofP1 i j => exact p1_terms_provable (.var i) (.var j)
  | ofP2 i j => exact p2_terms_provable (.var i) (.var j)
  | ofP3 i => exact p3_term_provable (.var i)
  | ofP4 i => exact p4_term_provable (.var i)
  | ofP5 i j => exact p5_terms_provable (.var i) (.var j)
  | ofP8 A hf => exact p8_open_provable A hf

/-- Replace theory-axiom leaves by derivations; mp and ug are retained. -/
theorem derives_transport {Γ Δ : PsCalculus.Theory}
    (hΓ : ∀ n A, Γ n A → PsCalculus.Provable Δ A)
    {n : ℕ} {A : Original.Syntax n} (h : PsCalculus.Derives Γ A) : PsCalculus.Derives Δ A := by
  induction h with
  | hypothesis A hA => exact hΓ _ A hA
  | logical hA => exact PsCalculus.Derives.logical hA
  | mp _ _ ihAB ihA => exact PsCalculus.Derives.mp ihAB ihA
  | ug _ ih => exact PsCalculus.Derives.ug ih

theorem provable_transport {Γ Δ : PsCalculus.Theory}
    (hΓ : ∀ n A, Γ n A → PsCalculus.Provable Δ A)
    {n : ℕ} {A : Original.Syntax n} (h : PsCalculus.Provable Γ A) : PsCalculus.Provable Δ A :=
  derives_transport hΓ h

theorem openPs_to_ps {n : ℕ} {A : Original.Syntax n}
    (h : PsCalculus.Provable PsNamed.OpenPsTheory A) : PsCalculus.Provable PsCalculus.PsTheory A :=
  provable_transport (fun _ _ hA => openPsAxiom_provable hA) h

/-- Concrete forward named translation now lands in the original PsCalculus.PsTheory. -/
theorem namedPs_to_ps {n : ℕ} {A : PsNamed.NFormula}
    (h : PsNamed.NamedProvable PsNamed.NamedPsTheory A) (f : ℕ → Fin n) :
    PsCalculus.Provable PsCalculus.PsTheory (PsNamed.toScoped f A) :=
  openPs_to_ps (PsNamed.namedPs_forward_open h f)

theorem ps_open_iff_positive {n : ℕ} (A : Original.Syntax (n + 1)) :
    PsCalculus.Provable PsCalculus.PsTheory A ↔ PsCalculus.Provable PsNamed.OpenPsTheory A :=
  ⟨PsNamed.ps_provable_open_positive, openPs_to_ps⟩

/-- Canonical two-way correspondence with native named arithmetic at every
positive scope; no theory-compatibility assumptions remain. -/
theorem ps_named_iff_positive {n : ℕ} (A : Original.Syntax (n + 1)) :
    PsCalculus.Provable PsCalculus.PsTheory A ↔
      PsNamed.NamedProvable PsNamed.NamedPsTheory (PsNamed.canonicalReify A) :=
  (ps_open_iff_positive A).trans (PsNamed.openPs_named_iff_positive A)

/-- Noncanonical environments are supported when the forward map is a left
inverse of the chosen free names. This premise entails a positive scope. -/
theorem ps_named_iff {n : ℕ} (A : Original.Syntax n) (k : ℕ)
    (names : Fin n → ℕ) (f : ℕ → Fin n)
    (hb : PsNamed.NamesBelow names k) (hi : ∀ i, f (names i) = i) :
    PsCalculus.Provable PsCalculus.PsTheory A ↔
      PsNamed.NamedProvable PsNamed.NamedPsTheory (PsNamed.reifyFormula k names A) := by
  constructor
  · exact fun h => PsNamed.ps_provable_named h k names hb
  · intro h
    have ht := namedPs_to_ps h f
    rw [PsNamed.reifyFormula_roundtrip A k names f hb hi] at ht
    exact ht

/-- An unused head parameter disappears under instantiation. -/
theorem instantiate_liftFormula {n : ℕ} (A : Original.Syntax n) (t : Term n) :
    PsArithmetic.instantiate (PsLogic.liftFormula A) t = A := by
  unfold PsArithmetic.instantiate PsLogic.liftFormula
  rw [subst_composition]
  exact subst_vars A

/-- Global ug followed by instantiation removes a dummy parameter. -/
theorem provable_drop_unused {Γ : PsCalculus.Theory} {n : ℕ} (A : Original.Syntax n)
    (h : PsCalculus.Provable Γ (PsLogic.liftFormula A)) : PsCalculus.Provable Γ A := by
  have hi := PsCalculus.provable_instantiation (PsLogic.liftFormula A) .zero (PsCalculus.provable_ug h)
  simpa only [instantiate_liftFormula] using hi

/-- The one-parameter embedding of a sentence reifies to an alpha-equivalent
named sentence. No function from Nat to Fin 0 is required. -/
theorem canonical_embedClosed_provable_iff (Γ : PsNamed.NamedTheory)
    (A : Original.Syntax 0) :
    PsNamed.NamedProvable Γ (PsNamed.canonicalReify (PsCalculus.embedClosed (n := 1) A)) ↔
      PsNamed.NamedProvable Γ (PsNamed.canonicalReify A) := by
  unfold PsNamed.canonicalReify
  rw [PsNamed.reify_embedClosed]
  have he : (fun i : Fin 0 => (Fin.elim0 i : ℕ)) = (fun i : Fin 0 => i.val) :=
    funext (fun i => Fin.elim0 i)
  rw [he]
  exact PsNamed.closed_reify_provable_iff Γ A 1 0 (fun i => i.val)

/-- Closed-scope forward translation uses one dummy parameter, then removes
it by the two original inference rules and universal instantiation. -/
theorem ps_named_iff_closed (A : Original.Syntax 0) :
    PsCalculus.Provable PsCalculus.PsTheory A ↔
      PsNamed.NamedProvable PsNamed.NamedPsTheory (PsNamed.canonicalReify A) := by
  constructor
  · exact PsNamed.ps_closed_provable_named
  · intro h
    have hn := (canonical_embedClosed_provable_iff PsNamed.NamedPsTheory A).mpr h
    have hp := (ps_named_iff_positive (PsCalculus.embedClosed (n := 1) A)).mpr hn
    exact provable_drop_unused A hp

theorem openPs_named_iff_closed (A : Original.Syntax 0) :
    PsCalculus.Provable PsNamed.OpenPsTheory A ↔
      PsNamed.NamedProvable PsNamed.NamedPsTheory (PsNamed.canonicalReify A) := by
  constructor
  · exact PsNamed.openPs_closed_named_reverse
  · intro h
    have hn := (canonical_embedClosed_provable_iff PsNamed.NamedPsTheory A).mpr h
    have hp := (PsNamed.openPs_named_iff_positive (PsCalculus.embedClosed (n := 1) A)).mpr hn
    exact provable_drop_unused A hp

/-- Canonical correspondence at every finite scope, including zero. -/
theorem ps_named_iff_all_scopes {n : ℕ} (A : Original.Syntax n) :
    PsCalculus.Provable PsCalculus.PsTheory A ↔
      PsNamed.NamedProvable PsNamed.NamedPsTheory (PsNamed.canonicalReify A) := by
  cases n with
  | zero => exact ps_named_iff_closed A
  | succ n => exact ps_named_iff_positive A

theorem openPs_named_iff_all_scopes {n : ℕ} (A : Original.Syntax n) :
    PsCalculus.Provable PsNamed.OpenPsTheory A ↔
      PsNamed.NamedProvable PsNamed.NamedPsTheory (PsNamed.canonicalReify A) := by
  cases n with
  | zero => exact openPs_named_iff_closed A
  | succ n => exact PsNamed.openPs_named_iff_positive A

/-- The closed-axiom and open-axiom scoped presentations have exactly the same
provable formulas at every scope. Their axiom predicates remain distinct. -/
theorem ps_open_iff_all_scopes {n : ℕ} (A : Original.Syntax n) :
    PsCalculus.Provable PsCalculus.PsTheory A ↔ PsCalculus.Provable PsNamed.OpenPsTheory A :=
  (ps_named_iff_all_scopes A).trans (openPs_named_iff_all_scopes A).symm

/-- Closed induction is included in open-to-original proof transport. -/
theorem closed_induction_provable (A : Original.Syntax 1) (hf : PsArithmetic.freeOccurs 0 A) :
    PsCalculus.Provable PsCalculus.PsTheory (PsArithmetic.p8 A) := p8_open_provable A hf

/-- A closed term instance of P5 exercises target scope zero. -/
theorem closed_add_one_provable : PsCalculus.Provable PsCalculus.PsTheory
    (Original.Syntax.eq (n := 0) (.add (.succ .zero) (.succ .zero))
      (.succ (.add (.succ .zero) .zero))) :=
  p5_terms_provable (.succ .zero) .zero

end PsOpenAxioms
end YuTong.Presburger
