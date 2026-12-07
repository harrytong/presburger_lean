module

public import PsProofCertificates
public import YasuharaCompletion

/-!
Explicit derived rules for the original Ps Hilbert calculus. Local assumptions
are discharged by a syntactic deduction theorem; local generalization is not a
constructor. Every exported proof ends in the existing Provable relation.
No standard-Nat truth-to-proof rule or arithmetic completeness is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger
namespace PsDerivations

abbrev S (n : ℕ) := Original.Syntax n
abbrev P (Γ : PsCalculus.Theory) {n : ℕ} (A : S n) := PsCalculus.Provable Γ A
abbrev Ps {n : ℕ} (A : S n) := P PsCalculus.PsTheory A

/-- Temporary propositional assumptions. In particular there is no local ug. -/
inductive Local (Γ : PsCalculus.Theory) {n : ℕ} (Δ : List (S n)) : S n → Prop where
  | known {A : S n} : P Γ A → Local Γ Δ A
  | assumption {A : S n} : A ∈ Δ → Local Γ Δ A
  | mp {A B : S n} : Local Γ Δ (.imp A B) → Local Γ Δ A → Local Γ Δ B

theorem k (Γ : PsCalculus.Theory) {n : ℕ} (A B : S n) : P Γ (.imp A (.imp B A)) :=
  PsCalculus.Derives.logical (PsCalculus.LogicalAxiom.k A B)

theorem s (Γ : PsCalculus.Theory) {n : ℕ} (A B C : S n) :
    P Γ (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))) :=
  PsCalculus.Derives.logical (PsCalculus.LogicalAxiom.s A B C)

theorem classicalRule (Γ : PsCalculus.Theory) {n : ℕ} (A B : S n) :
    P Γ (.imp (.imp (.neg A) (.neg B)) (.imp B A)) :=
  PsCalculus.Derives.logical (PsCalculus.LogicalAxiom.classicalRule A B)

theorem Local.weaken {Γ : PsCalculus.Theory} {n : ℕ} {Δ Ξ : List (S n)}
    (hsub : ∀ A, A ∈ Δ → A ∈ Ξ) {A : S n} (h : Local Γ Δ A) : Local Γ Ξ A := by
  induction h with
  | known h => exact .known h
  | assumption h => exact .assumption (hsub _ h)
  | mp _ _ ih ihA => exact .mp ih ihA

theorem Local.push {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {A : S n}
    (h : Local Γ Δ A) (B : S n) : Local Γ (B :: Δ) A :=
  h.weaken (fun _ ha => List.mem_cons_of_mem B ha)

theorem Local.here {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} (A : S n) :
    Local Γ (A :: Δ) A := .assumption List.mem_cons_self

theorem Local.deduct {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {A B : S n}
    (h : Local Γ (A :: Δ) B) : Local Γ Δ (.imp A B) := by
  induction h with
  | known h => exact .mp (.known (k Γ _ A)) (.known h)
  | assumption h =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact .known (PsCalculus.implication_identity Γ _)
    · exact .mp (.known (k Γ _ A)) (.assumption hm)
  | mp _ _ ih ihA => exact .mp (.mp (.known (s Γ A _ _)) ih) ihA

theorem Local.close {Γ : PsCalculus.Theory} {n : ℕ} {A : S n}
    (h : Local Γ [] A) : P Γ A := by
  induction h with
  | known h => exact h
  | assumption h => cases h
  | mp _ _ ih ihA => exact PsCalculus.provable_mp ih ihA

theorem Local.convert {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {A B : S n}
    (h : Local Γ Δ A) (he : PsCalculus.expand A = PsCalculus.expand B) : Local Γ Δ B := by
  have hi : P Γ (.imp A B) := by
    change PsCalculus.Derives Γ (.imp (PsCalculus.expand A) (PsCalculus.expand B))
    rw [← he]
    exact PsCalculus.implication_identity Γ A
  exact .mp (.known hi) h

theorem Local.explode {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)}
    {A : S n} (hA : Local Γ Δ A) (hn : Local Γ Δ (.neg A)) (B : S n) : Local Γ Δ B :=
  .mp (.mp (.known (classicalRule Γ B A)) (.mp (.known (k Γ (.neg A) (.neg B))) hn)) hA

/-- Classical contradiction is compiled using K, S, the classical scheme and mp. -/
theorem Local.raa {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {A B : S n}
    (hB : Local Γ (.neg A :: Δ) B) (hn : Local Γ (.neg A :: Δ) (.neg B)) : Local Γ Δ A := by
  let T : S n := .imp A A
  have ht : Local Γ Δ T := .known (PsCalculus.implication_identity Γ A)
  have hnt : Local Γ Δ (.imp (.neg A) (.neg T)) := (hB.explode hn (.neg T)).deduct
  exact .mp (.mp (.known (classicalRule Γ A T)) hnt) ht

theorem Local.dne {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {A : S n}
    (h : Local Γ Δ (.neg (.neg A))) : Local Γ Δ A :=
  Local.raa (Local.here (.neg A)) (h.push (.neg A))

theorem Local.negIntro {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {A B : S n}
    (hB : Local Γ (A :: Δ) B) (hn : Local Γ (A :: Δ) (.neg B)) : Local Γ Δ (.neg A) := by
  have ha : Local Γ (.neg (.neg A) :: Δ) A := (Local.here (.neg (.neg A))).dne
  exact Local.raa (.mp (hB.deduct.push (.neg (.neg A))) ha)
    (.mp (hn.deduct.push (.neg (.neg A))) ha)

theorem Local.dni {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {A : S n}
    (h : Local Γ Δ A) : Local Γ Δ (.neg (.neg A)) :=
  Local.negIntro (h.push (.neg A)) (Local.here (.neg A))

theorem Local.andIntro {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {A B : S n}
    (ha : Local Γ Δ A) (hb : Local Γ Δ B) : Local Γ Δ (.conj A B) := by
  have hn : Local Γ Δ (.neg (.imp A (.neg B))) := Local.negIntro
    (hb.push (.imp A (.neg B))) (.mp (Local.here (.imp A (.neg B))) (ha.push (.imp A (.neg B))))
  exact hn.convert rfl

theorem Local.andLeft {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {A B : S n}
    (h : Local Γ Δ (.conj A B)) : Local Γ Δ A := by
  have hn : Local Γ Δ (.neg (.imp A (.neg B))) := h.convert rfl
  have hi : Local Γ (.neg A :: Δ) (.imp A (.neg B)) :=
    ((Local.here A).explode ((Local.here (.neg A)).push A) (.neg B)).deduct
  exact Local.raa hi (hn.push (.neg A))

theorem Local.andRight {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {A B : S n}
    (h : Local Γ Δ (.conj A B)) : Local Γ Δ B := by
  have hn : Local Γ Δ (.neg (.imp A (.neg B))) := h.convert rfl
  have hi : Local Γ (.neg B :: Δ) (.imp A (.neg B)) :=
    .mp (.known (k Γ (.neg B) A)) (Local.here (.neg B))
  exact Local.raa hi (hn.push (.neg B))

theorem Local.orLeft {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {A B : S n}
    (h : Local Γ Δ A) : Local Γ Δ (.disj A B) :=
  ((h.push (.neg A)).explode (Local.here (.neg A)) B).deduct.convert rfl

theorem Local.orRight {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {A B : S n}
    (h : Local Γ Δ B) : Local Γ Δ (.disj A B) :=
  (Local.mp (.known (k Γ B (.neg A))) h).convert rfl

theorem Local.orElim {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {A B C : S n}
    (h : Local Γ Δ (.disj A B)) (ha : Local Γ (A :: Δ) C)
    (hb : Local Γ (B :: Δ) C) : Local Γ Δ C := by
  have hnc : Local Γ (.neg C :: Δ) (.neg C) := Local.here _
  have hna : Local Γ (.neg C :: Δ) (.neg A) := Local.negIntro
    (.mp ((ha.deduct.push (.neg C)).push A) (Local.here A)) (hnc.push A)
  have hab : Local Γ Δ (.imp (.neg A) B) := h.convert rfl
  have hc : Local Γ (.neg C :: Δ) C :=
    .mp (hb.deduct.push (.neg C)) (.mp (hab.push (.neg C)) hna)
  exact Local.raa hc hnc

theorem Local.iffIntro {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {A B : S n}
    (hab : Local Γ Δ (.imp A B)) (hba : Local Γ Δ (.imp B A)) : Local Γ Δ (.iff A B) :=
  (hab.andIntro hba).convert rfl

theorem Local.iffForward {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {A B : S n}
    (h : Local Γ Δ (.iff A B)) : Local Γ Δ (.imp A B) := by
  have hc : Local Γ Δ (.conj (.imp A B) (.imp B A)) := h.convert rfl
  exact hc.andLeft

theorem Local.iffBackward {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {A B : S n}
    (h : Local Γ Δ (.iff A B)) : Local Γ Δ (.imp B A) := by
  have hc : Local Γ Δ (.conj (.imp A B) (.imp B A)) := h.convert rfl
  exact hc.andRight

theorem imp_trans {Γ : PsCalculus.Theory} {n : ℕ} {A B C : S n}
    (hab : P Γ (.imp A B)) (hbc : P Γ (.imp B C)) : P Γ (.imp A C) :=
  (Local.mp (.known hbc) (.mp (.known hab) (Local.here A))).deduct.close

theorem iff_intro {Γ : PsCalculus.Theory} {n : ℕ} {A B : S n}
    (hab : P Γ (.imp A B)) (hba : P Γ (.imp B A)) : P Γ (.iff A B) :=
  (Local.iffIntro (.known hab) (.known hba) : Local Γ [] _).close

theorem iff_forward {Γ : PsCalculus.Theory} {n : ℕ} {A B : S n}
    (h : P Γ (.iff A B)) : P Γ (.imp A B) :=
  (Local.iffForward (.known h) : Local Γ [] _).close

theorem iff_backward {Γ : PsCalculus.Theory} {n : ℕ} {A B : S n}
    (h : P Γ (.iff A B)) : P Γ (.imp B A) :=
  (Local.iffBackward (.known h) : Local Γ [] _).close

theorem iff_refl (Γ : PsCalculus.Theory) {n : ℕ} (A : S n) : P Γ (.iff A A) :=
  iff_intro (PsCalculus.implication_identity Γ A) (PsCalculus.implication_identity Γ A)

theorem iff_symm {Γ : PsCalculus.Theory} {n : ℕ} {A B : S n}
    (h : P Γ (.iff A B)) : P Γ (.iff B A) := iff_intro (iff_backward h) (iff_forward h)

theorem iff_trans {Γ : PsCalculus.Theory} {n : ℕ} {A B C : S n}
    (h : P Γ (.iff A B)) (j : P Γ (.iff B C)) : P Γ (.iff A C) :=
  iff_intro (imp_trans (iff_forward h) (iff_forward j)) (imp_trans (iff_backward j) (iff_backward h))

theorem contraposition {Γ : PsCalculus.Theory} {n : ℕ} {A B : S n}
    (h : P Γ (.imp A B)) : P Γ (.imp (.neg B) (.neg A)) := by
  have hb : Local Γ (A :: .neg B :: []) B := .mp (.known h) (Local.here A)
  exact (Local.negIntro hb ((Local.here (.neg B)).push A)).deduct.close

theorem neg_congr {Γ : PsCalculus.Theory} {n : ℕ} {A B : S n}
    (h : P Γ (.iff A B)) : P Γ (.iff (.neg A) (.neg B)) :=
  iff_intro (contraposition (iff_backward h)) (contraposition (iff_forward h))

theorem double_negation (Γ : PsCalculus.Theory) {n : ℕ} (A : S n) :
    P Γ (.iff (.neg (.neg A)) A) :=
  iff_intro ((Local.here (.neg (.neg A))).dne.deduct.close) ((Local.here A).dni.deduct.close)

theorem excluded_middle (Γ : PsCalculus.Theory) {n : ℕ} (A : S n) : P Γ (.disj A (.neg A)) :=
  PsCalculus.implication_identity Γ (.neg A)

theorem and_mono {Γ : PsCalculus.Theory} {n : ℕ} {A B C D : S n}
    (hac : P Γ (.imp A C)) (hbd : P Γ (.imp B D)) : P Γ (.imp (.conj A B) (.conj C D)) := by
  have h : Local Γ [.conj A B] (.conj A B) := Local.here _
  exact ((Local.mp (.known hac) h.andLeft).andIntro (.mp (.known hbd) h.andRight)).deduct.close

theorem and_congr {Γ : PsCalculus.Theory} {n : ℕ} {A B C D : S n}
    (h : P Γ (.iff A C)) (j : P Γ (.iff B D)) : P Γ (.iff (.conj A B) (.conj C D)) :=
  iff_intro (and_mono (iff_forward h) (iff_forward j)) (and_mono (iff_backward h) (iff_backward j))

theorem or_mono {Γ : PsCalculus.Theory} {n : ℕ} {A B C D : S n}
    (hac : P Γ (.imp A C)) (hbd : P Γ (.imp B D)) : P Γ (.imp (.disj A B) (.disj C D)) := by
  have h : Local Γ [.disj A B] (.disj A B) := Local.here _
  have ha : Local Γ (A :: [.disj A B]) (.disj C D) := (Local.mp (.known hac) (Local.here A)).orLeft
  have hb : Local Γ (B :: [.disj A B]) (.disj C D) := (Local.mp (.known hbd) (Local.here B)).orRight
  exact (h.orElim ha hb).deduct.close

theorem or_congr {Γ : PsCalculus.Theory} {n : ℕ} {A B C D : S n}
    (h : P Γ (.iff A C)) (j : P Γ (.iff B D)) : P Γ (.iff (.disj A B) (.disj C D)) :=
  iff_intro (or_mono (iff_forward h) (iff_forward j)) (or_mono (iff_backward h) (iff_backward j))

theorem imp_congr {Γ : PsCalculus.Theory} {n : ℕ} {A B C D : S n}
    (h : P Γ (.iff A C)) (j : P Γ (.iff B D)) : P Γ (.iff (.imp A B) (.imp C D)) := by
  have dir {X Y U V : S n} (hux : P Γ (.imp U X)) (hyv : P Γ (.imp Y V)) :
      P Γ (.imp (.imp X Y) (.imp U V)) := by
    have hu : Local Γ [U,.imp X Y] U := Local.here U
    have hi : Local Γ [U,.imp X Y] (.imp X Y) := (Local.here (.imp X Y)).push U
    exact (Local.mp (.known hyv) (.mp hi (.mp (.known hux) hu))).deduct.deduct.close
  exact iff_intro (dir (iff_backward h) (iff_forward j)) (dir (iff_forward h) (iff_backward j))

theorem iff_congr {Γ : PsCalculus.Theory} {n : ℕ} {A B C D : S n}
    (h : P Γ (.iff A C)) (j : P Γ (.iff B D)) : P Γ (.iff (.iff A B) (.iff C D)) := by
  exact and_congr (imp_congr h j) (imp_congr j h)

/-- Quantifier monotonicity uses instantiation, ug and fresh implication. -/
theorem lift_all_instance {n : ℕ} (A : S (n+1)) :
    PsArithmetic.instantiate (PsArithmetic.subst
      (PsArithmetic.liftSubst (fun i : Fin n => Term.var i.succ)) A) (.var 0) = A := by
  rw [PsOpenAxioms.instantiate_liftSubst]
  have he : Fin.cases (motive := fun _ => Term (n+1)) (.var 0) (fun i : Fin n => .var i.succ) = Term.var := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [he,PsOpenAxioms.subst_vars]

theorem all_mono {Γ : PsCalculus.Theory} {n : ℕ} {A B : S (n+1)}
    (h : P Γ (.imp A B)) : P Γ (.imp (.all A) (.all B)) := by
  have hi : P Γ (.imp (PsLogic.liftFormula (.all A)) A) := by
    have ht := PsCalculus.Derives.logical (Γ := Γ) (PsCalculus.LogicalAxiom.instantiate
      (PsArithmetic.subst (PsArithmetic.liftSubst (fun i : Fin n => Term.var i.succ)) A) (.var 0))
    change P Γ (.imp (PsLogic.liftFormula (.all A))
      (PsArithmetic.instantiate (PsArithmetic.subst
        (PsArithmetic.liftSubst (fun i : Fin n => Term.var i.succ)) A) (.var 0))) at ht
    simpa only [lift_all_instance] using ht
  have hg := PsCalculus.provable_ug (imp_trans hi h)
  exact PsCalculus.provable_mp
    (PsCalculus.Derives.logical (PsCalculus.LogicalAxiom.freshImplication (.all A) B)) hg

theorem all_congr {Γ : PsCalculus.Theory} {n : ℕ} {A B : S (n+1)}
    (h : P Γ (.iff A B)) : P Γ (.iff (.all A) (.all B)) :=
  iff_intro (all_mono (iff_forward h)) (all_mono (iff_backward h))

theorem ex_congr {Γ : PsCalculus.Theory} {n : ℕ} {A B : S (n+1)}
    (h : P Γ (.iff A B)) : P Γ (.iff (.ex A) (.ex B)) :=
  neg_congr (all_congr (neg_congr h))

/-- Quantifier duality is derivable, with abbreviations expanded by the calculus. -/
theorem all_not_exists_not (Γ : PsCalculus.Theory) {n : ℕ} (A : S (n+1)) :
    P Γ (.iff (.all A) (.neg (.ex (.neg A)))) := by
  exact iff_trans (iff_symm (double_negation Γ (.all A)))
    (neg_congr (neg_congr (all_congr (iff_symm (double_negation Γ A)))))

theorem not_exists_all_not (Γ : PsCalculus.Theory) {n : ℕ} (A : S (n+1)) :
    P Γ (.iff (.neg (.ex A)) (.all (.neg A))) := double_negation Γ (.all (.neg A))

/-- All propositional and quantified contexts preserve proved equivalence. -/
theorem context_congr {Γ : PsCalculus.Theory} : {n m : ℕ} → (c : Context n m) →
    (A B : Formula m) → P Γ (.iff (Original.expand A) (Original.expand B)) →
    P Γ (.iff (Original.expand (c.plug A)) (Original.expand (c.plug B)))
  | _, _, .hole, _, _, h => h
  | _, _, .neg c, A, B, h => neg_congr (context_congr c A B h)
  | _, _, .conjLeft c q, A, B, h => and_congr (context_congr c A B h) (iff_refl Γ (Original.expand q))
  | _, _, .conjRight p c, A, B, h => and_congr (iff_refl Γ (Original.expand p)) (context_congr c A B h)
  | _, _, .disjLeft c q, A, B, h => or_congr (context_congr c A B h) (iff_refl Γ (Original.expand q))
  | _, _, .disjRight p c, A, B, h => or_congr (iff_refl Γ (Original.expand p)) (context_congr c A B h)
  | _, _, .impLeft c q, A, B, h => imp_congr (context_congr c A B h) (iff_refl Γ (Original.expand q))
  | _, _, .impRight p c, A, B, h => imp_congr (iff_refl Γ (Original.expand p)) (context_congr c A B h)
  | _, _, .iffLeft c q, A, B, h => iff_congr (context_congr c A B h) (iff_refl Γ (Original.expand q))
  | _, _, .iffRight p c, A, B, h => iff_congr (iff_refl Γ (Original.expand p)) (context_congr c A B h)
  | _, _, .ex c, A, B, h => ex_congr (context_congr c A B h)
  | _, _, .all c, A, B, h => all_congr (context_congr c A B h)

/-- Simultaneous substitution after one distinguished instantiation. -/
theorem subst_instance {n m : ℕ} (σ : Fin n → Term m) (A : S (n+1)) (t : Term n) :
    PsArithmetic.subst σ (PsArithmetic.instantiate A t) =
      PsArithmetic.subst (Fin.cases (PsArithmetic.substTerm σ t) σ) A := by
  unfold PsArithmetic.instantiate
  rw [PsOpenAxioms.subst_composition]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem two_instances {Γ : PsCalculus.Theory} {n : ℕ} (A : S (n+2))
    (h : P Γ A) (s t : Term n) :
    P Γ (PsArithmetic.subst (Fin.cases t (Fin.cases s Term.var)) A) := by
  have h₁ := PsCalculus.provable_instantiation (.all A) s
    (PsCalculus.provable_ug (PsCalculus.provable_ug h))
  change P Γ (.all (PsArithmetic.subst (PsArithmetic.liftSubst (Fin.cases s Term.var)) A)) at h₁
  have h₂ := PsCalculus.provable_instantiation
    (PsArithmetic.subst (PsArithmetic.liftSubst (Fin.cases s Term.var)) A) t h₁
  rw [PsOpenAxioms.instantiate_liftSubst] at h₂
  exact h₂

def shiftTwo (n : ℕ) : Fin n → Term (n+2) := fun i => .var i.succ.succ

theorem replacement_drop_two {n : ℕ} (A : S (n+1)) (s t : Term n) (i : Fin (n+2)) :
    PsArithmetic.subst (Fin.cases t (Fin.cases s Term.var))
      (PsArithmetic.instantiate (PsArithmetic.subst (PsArithmetic.liftSubst (shiftTwo n)) A) (.var i)) =
    PsArithmetic.instantiate A ((Fin.cases t (Fin.cases s Term.var) : Fin (n+2) → Term n) i) := by
  rw [subst_instance,PsOpenAxioms.subst_composition]
  unfold PsArithmetic.instantiate
  congr 1
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> rfl

/-- Equality replacement for arbitrary terms, derived from the variable scheme. -/
theorem equality_replace (Γ : PsCalculus.Theory) {n : ℕ} (A : S (n+1)) (s t : Term n) :
    P Γ (.imp (.eq s t) (.iff (PsArithmetic.instantiate A s) (PsArithmetic.instantiate A t))) := by
  let C : S (n+3) := PsArithmetic.subst (PsArithmetic.liftSubst (shiftTwo n)) A
  let H : S (n+2) := .imp (.eq (.var 1) (.var 0))
    (.iff (PsArithmetic.instantiate C (.var 1)) (PsArithmetic.instantiate C (.var 0)))
  have h : P Γ H := PsCalculus.Derives.logical (PsCalculus.LogicalAxiom.equalityReplacement C 1 0)
  have hi := two_instances H h s t
  change P Γ (.imp (.eq s t) (.iff
    (PsArithmetic.subst (Fin.cases t (Fin.cases s Term.var))
      (PsArithmetic.instantiate (PsArithmetic.subst (PsArithmetic.liftSubst (shiftTwo n)) A) (.var 1)))
    (PsArithmetic.subst (Fin.cases t (Fin.cases s Term.var))
      (PsArithmetic.instantiate (PsArithmetic.subst (PsArithmetic.liftSubst (shiftTwo n)) A) (.var 0))))) at hi
  rw [replacement_drop_two,replacement_drop_two] at hi
  exact hi

def termInstance {n : ℕ} (T : Term (n+1)) (t : Term n) : Term n :=
  PsArithmetic.substTerm (Fin.cases t Term.var) T

theorem termInstance_lift {n : ℕ} (r t : Term n) : termInstance (r.rename Fin.succ) t = r := by
  unfold termInstance
  rw [PsOpenAxioms.substTerm_after_rename]
  exact PsOpenAxioms.substTerm_vars r

theorem instantiate_eq_left {n : ℕ} (r t : Term n) :
    PsArithmetic.instantiate (.eq (.var 0) (r.rename Fin.succ)) t = .eq t r := by
  change Original.Syntax.eq t (termInstance (r.rename Fin.succ) t) = _
  rw [termInstance_lift]

theorem instantiate_eq_right {n : ℕ} (r t : Term n) :
    PsArithmetic.instantiate (.eq (r.rename Fin.succ) (.var 0)) t = .eq r t := by
  change Original.Syntax.eq (termInstance (r.rename Fin.succ) t) t = _
  rw [termInstance_lift]

theorem equality_symmetry (Γ : PsCalculus.Theory) {n : ℕ} (s t : Term n) :
    P Γ (.imp (.eq s t) (.eq t s)) := by
  have hr := equality_replace Γ (.eq (.var 0) (s.rename Fin.succ)) s t
  rw [instantiate_eq_left,instantiate_eq_left] at hr
  have hi : Local Γ [.eq s t] (.iff (.eq s s) (.eq t s)) := .mp (.known hr) (Local.here _)
  exact (Local.mp hi.iffForward (.known (PsCalculus.term_reflexivity Γ s))).deduct.close

theorem eq_symm {Γ : PsCalculus.Theory} {n : ℕ} {s t : Term n} (h : P Γ (.eq s t)) : P Γ (.eq t s) :=
  PsCalculus.provable_mp (equality_symmetry Γ s t) h

theorem equality_transitivity (Γ : PsCalculus.Theory) {n : ℕ} (s t u : Term n) :
    P Γ (.imp (.eq s t) (.imp (.eq t u) (.eq s u))) := by
  have hr := equality_replace Γ (.eq (s.rename Fin.succ) (.var 0)) t u
  rw [instantiate_eq_right,instantiate_eq_right] at hr
  have hi : Local Γ [.eq t u,.eq s t] (.iff (.eq s t) (.eq s u)) := .mp (.known hr) (Local.here _)
  exact (Local.mp hi.iffForward ((Local.here (.eq s t)).push (.eq t u))).deduct.deduct.close

theorem eq_trans {Γ : PsCalculus.Theory} {n : ℕ} {s t u : Term n}
    (h : P Γ (.eq s t)) (j : P Γ (.eq t u)) : P Γ (.eq s u) :=
  PsCalculus.provable_mp (PsCalculus.provable_mp (equality_transitivity Γ s t u) h) j

theorem term_context_congr (Γ : PsCalculus.Theory) {n : ℕ} (T : Term (n+1)) (s t : Term n) :
    P Γ (.imp (.eq s t) (.eq (termInstance T s) (termInstance T t))) := by
  let r := termInstance T s
  have hr := equality_replace Γ (.eq (r.rename Fin.succ) T) s t
  have he (u : Term n) : PsArithmetic.instantiate (.eq (r.rename Fin.succ) T) u = .eq r (termInstance T u) := by
    change Original.Syntax.eq (termInstance (r.rename Fin.succ) u) (termInstance T u) = _
    rw [termInstance_lift]
  rw [he s,he t] at hr
  have hi : Local Γ [.eq s t] (.iff (.eq r r) (.eq r (termInstance T t))) := .mp (.known hr) (Local.here _)
  exact (Local.mp hi.iffForward (.known (PsCalculus.term_reflexivity Γ r))).deduct.close

theorem succ_congr {Γ : PsCalculus.Theory} {n : ℕ} {s t : Term n}
    (h : P Γ (.eq s t)) : P Γ (.eq (.succ s) (.succ t)) :=
  PsCalculus.provable_mp (term_context_congr Γ (.succ (.var 0)) s t) h

theorem add_right_congr {Γ : PsCalculus.Theory} {n : ℕ} {s t : Term n}
    (h : P Γ (.eq s t)) (u : Term n) : P Γ (.eq (.add s u) (.add t u)) := by
  have hi := PsCalculus.provable_mp (term_context_congr Γ (.add (.var 0) (u.rename Fin.succ)) s t) h
  change P Γ (.eq (.add s (termInstance (u.rename Fin.succ) s)) (.add t (termInstance (u.rename Fin.succ) t))) at hi
  simpa only [termInstance_lift] using hi

theorem add_left_congr {Γ : PsCalculus.Theory} {n : ℕ} {s t : Term n}
    (h : P Γ (.eq s t)) (u : Term n) : P Γ (.eq (.add u s) (.add u t)) := by
  have hi := PsCalculus.provable_mp (term_context_congr Γ (.add (u.rename Fin.succ) (.var 0)) s t) h
  change P Γ (.eq (.add (termInstance (u.rename Fin.succ) s) s) (.add (termInstance (u.rename Fin.succ) t) t)) at hi
  simpa only [termInstance_lift] using hi

theorem add_congr {Γ : PsCalculus.Theory} {n : ℕ} {s t u v : Term n}
    (h : P Γ (.eq s t)) (j : P Γ (.eq u v)) : P Γ (.eq (.add s u) (.add t v)) :=
  eq_trans (add_right_congr h u) (add_left_congr j t)

/-- P8 with the textbook free-occurrence condition discharged by x=x padding. -/
theorem induction_rule {n : ℕ} (A : S (n+1))
    (hzero : Ps (PsArithmetic.instantiate A .zero))
    (hstep : Ps (.imp A (PsArithmetic.successorInstance A))) : Ps (.all A) := by
  let C : S (n+1) := .conj A (.eq (.var 0) (.var 0))
  have hc : PsArithmetic.freeOccurs 0 C := Or.inr (Or.inl rfl)
  have hb : Ps (PsArithmetic.instantiate C .zero) :=
    (Local.andIntro (.known hzero) (.known (PsCalculus.term_reflexivity PsCalculus.PsTheory (.zero : Term n))) : Local _ [] _).close
  have hs : Ps (.imp C (PsArithmetic.successorInstance C)) := by
    have ha : Local PsCalculus.PsTheory [C] A := (Local.here C).andLeft
    have hsa := Local.mp (.known hstep) ha
    have hre : Local PsCalculus.PsTheory [C] (.eq (.succ (.var 0)) (.succ (.var 0))) :=
      .known (PsCalculus.term_reflexivity PsCalculus.PsTheory (.succ (.var 0) : Term (n+1)))
    exact (hsa.andIntro hre).deduct.close
  have hallC := PsCalculus.provable_mp
    (PsCalculus.provable_mp (PsOpenAxioms.p8_open_provable C hc) hb) (PsCalculus.provable_ug hs)
  have he : Ps (.imp C A) := (Local.andLeft (Local.here C)).deduct.close
  exact PsCalculus.provable_mp (all_mono he) hallC

/-- Every numeral addition is proved by a finite P4/P5 derivation. -/
theorem numeral_add (n a : ℕ) : (b : ℕ) →
    Ps (Original.Syntax.eq (n := n) (.add (Term.numeral a) (Term.numeral b)) (Term.numeral (a+b)))
  | 0 => PsOpenAxioms.p4_term_provable _
  | b+1 => eq_trans (PsOpenAxioms.p5_terms_provable _ _) (succ_congr (numeral_add n a b))

/-- Closed additive terms are provably equal to their numeral values. -/
theorem closed_term_numeral : (t : Term 0) → Ps (.eq t (Term.numeral (t.eval emptyEnv)))
  | .zero => PsCalculus.term_reflexivity _ _
  | .var i => Fin.elim0 i
  | .succ t => succ_congr (closed_term_numeral t)
  | .add s t => eq_trans (add_congr (closed_term_numeral s) (closed_term_numeral t))
      (numeral_add 0 (s.eval emptyEnv) (t.eval emptyEnv))

/-- A concrete equality proof is produced whenever the two closed values coincide. -/
theorem closed_eq_of_values (s t : Term 0) (h : s.eval emptyEnv = t.eval emptyEnv) : Ps (.eq s t) := by
  have hs := closed_term_numeral s
  have ht := closed_term_numeral t
  rw [h] at hs
  exact eq_trans hs (eq_symm ht)

theorem numeral_ne (n : ℕ) : (a b : ℕ) → a ≠ b →
    Ps (Original.Syntax.neg (n := n) (.eq (Term.numeral a) (Term.numeral b)))
  | 0,0,h => False.elim (h rfl)
  | a+1,0,_ => PsOpenAxioms.p3_term_provable (Term.numeral a)
  | 0,b+1,_ => PsCalculus.provable_mp
      (contraposition (equality_symmetry PsCalculus.PsTheory .zero (Term.numeral (b+1))))
      (PsOpenAxioms.p3_term_provable (Term.numeral b))
  | a+1,b+1,h => PsCalculus.provable_mp
      (contraposition (PsOpenAxioms.p2_terms_provable (Term.numeral a) (Term.numeral b)))
      (numeral_ne n a b (fun he => h (congrArg Nat.succ he)))

/-- Closed unequal terms have an actual Ps proof of their inequality. -/
theorem closed_ne_of_values (s t : Term 0) (h : s.eval emptyEnv ≠ t.eval emptyEnv) : Ps (.neg (.eq s t)) := by
  let a : Term 0 := Term.numeral (s.eval emptyEnv)
  let b : Term 0 := Term.numeral (t.eval emptyEnv)
  have hs : Ps (.eq s a) := closed_term_numeral s
  have ht : Ps (.eq t b) := closed_term_numeral t
  have hi : Ps (.imp (.eq s t) (.eq a b)) := by
    have hst : Local PsCalculus.PsTheory [.eq s t] (.eq s t) := Local.here _
    have hat : Local PsCalculus.PsTheory [.eq s t] (.eq a t) :=
      .mp (.mp (.known (equality_transitivity _ a s t)) (.known (eq_symm hs))) hst
    exact (Local.mp (.mp (.known (equality_transitivity _ a t b)) hat) (.known ht)).deduct.close
  exact PsCalculus.provable_mp (contraposition hi) (numeral_ne 0 _ _ h)

/-- Boolean distribution is proved for the exact ordered DNF representation. -/
def atomFormula {n : ℕ} (a : Yasuhara.PositiveAtom n) : S n := Original.expandAtom a.toAtom

def clauseFormula {n : ℕ} : Yasuhara.Clause n → S n
  | [] => .eq .zero .zero
  | a :: c => .conj (atomFormula a) (clauseFormula c)

def dnfFormula {n : ℕ} : Yasuhara.DNF n → S n
  | [] => .neg (.eq .zero .zero)
  | c :: d => .disj (clauseFormula c) (dnfFormula d)

theorem clauseFormula_render {n : ℕ} (c : Yasuhara.Clause n) :
    clauseFormula c = Original.expand (Yasuhara.Step5.guardsFormula c) := by
  induction c with
  | nil => rfl
  | cons a c ih => exact congrArg (Original.Syntax.conj (atomFormula a)) ih

theorem dnfFormula_render {n : ℕ} (d : Yasuhara.DNF n) :
    dnfFormula d = Original.expand (Yasuhara.Step9.render d) := by
  induction d with
  | nil => rfl
  | cons c d ih => exact congrArg₂ Original.Syntax.disj (clauseFormula_render c) ih

theorem Local.clauseIntro {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)}
    (c : Yasuhara.Clause n) (h : ∀ a, a ∈ c → Local Γ Δ (atomFormula a)) : Local Γ Δ (clauseFormula c) := by
  revert h
  induction c with
  | nil => intro _; exact .known (PsCalculus.term_reflexivity Γ .zero)
  | cons a c ih =>
    intro h
    exact (h a List.mem_cons_self).andIntro
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

theorem Local.clauseElim {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)}
    {c : Yasuhara.Clause n} (h : Local Γ Δ (clauseFormula c)) {a : Yasuhara.PositiveAtom n}
    (hm : a ∈ c) : Local Γ Δ (atomFormula a) := by
  revert h hm
  induction c with
  | nil => intro _ hm; cases hm
  | cons b c ih =>
    intro h hm
    rcases List.mem_cons.mp hm with he | hc
    · subst a; exact h.andLeft
    · exact ih h.andRight hc

theorem Local.dnfIntro {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)}
    {d : Yasuhara.DNF n} {c : Yasuhara.Clause n} (hm : c ∈ d)
    (h : Local Γ Δ (clauseFormula c)) : Local Γ Δ (dnfFormula d) := by
  revert hm
  induction d with
  | nil => intro hm; cases hm
  | cons b d ih =>
    intro hm
    rcases List.mem_cons.mp hm with he | hd
    · subst c; exact h.orLeft
    · exact (ih hd).orRight

theorem Local.dnfElim {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)}
    {d : Yasuhara.DNF n} {B : S n} (h : Local Γ Δ (dnfFormula d))
    (hc : ∀ c, c ∈ d → Local Γ Δ (.imp (clauseFormula c) B)) : Local Γ Δ B := by
  induction d generalizing Δ with
  | nil => exact (Local.known (PsCalculus.term_reflexivity Γ .zero)).explode h B
  | cons c d ih =>
    apply h.orElim
    · exact .mp ((hc c List.mem_cons_self).push (clauseFormula c)) (Local.here _)
    · exact ih (Local.here (dnfFormula d))
        (fun b hb => (hc b (List.mem_cons_of_mem c hb)).push (dnfFormula d))

theorem Local.dnfCases {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)}
    {d : Yasuhara.DNF n} {B : S n} (h : Local Γ Δ (dnfFormula d))
    (hc : ∀ c, c ∈ d → Local Γ (clauseFormula c :: Δ) B) : Local Γ Δ B :=
  h.dnfElim (fun c hm => (hc c hm).deduct)

theorem dnf_append (Γ : PsCalculus.Theory) {n : ℕ} (d e : Yasuhara.DNF n) :
    P Γ (.iff (dnfFormula (d ++ e)) (.disj (dnfFormula d) (dnfFormula e))) := by
  apply iff_intro
  · apply Local.close; apply Local.deduct
    apply (Local.here (dnfFormula (d ++ e))).dnfCases
    intro c hc
    rcases List.mem_append.mp hc with hd | he
    · exact (Local.dnfIntro hd (Local.here _)).orLeft
    · exact (Local.dnfIntro he (Local.here _)).orRight
  · apply Local.close; apply Local.deduct
    apply (Local.here (.disj (dnfFormula d) (dnfFormula e))).orElim
    · apply (Local.here (dnfFormula d)).dnfCases
      intro c hc
      exact Local.dnfIntro (List.mem_append.mpr (Or.inl hc)) (Local.here _)
    · apply (Local.here (dnfFormula e)).dnfCases
      intro c hc
      exact Local.dnfIntro (List.mem_append.mpr (Or.inr hc)) (Local.here _)

theorem dnf_distribute (Γ : PsCalculus.Theory) {n : ℕ} (d e : Yasuhara.DNF n) :
    P Γ (.iff (dnfFormula (Yasuhara.distribute d e)) (.conj (dnfFormula d) (dnfFormula e))) := by
  apply iff_intro
  · apply Local.close; apply Local.deduct
    apply (Local.here (dnfFormula (Yasuhara.distribute d e))).dnfCases
    intro r hr
    obtain ⟨c,hc,u,hu,he⟩ := (Yasuhara.Step9.distributed_membership d e r).mp hr
    subst r
    have hcu := Local.here (Γ := Γ) (Δ := [dnfFormula (Yasuhara.distribute d e)]) (clauseFormula (c ++ u))
    have hcl := Local.clauseIntro c (fun a ha => hcu.clauseElim (List.mem_append.mpr (Or.inl ha)))
    have hul := Local.clauseIntro u (fun a ha => hcu.clauseElim (List.mem_append.mpr (Or.inr ha)))
    exact (Local.dnfIntro hc hcl).andIntro (Local.dnfIntro hu hul)
  · apply Local.close; apply Local.deduct
    have h := Local.here (Γ := Γ) (Δ := []) (.conj (dnfFormula d) (dnfFormula e))
    apply h.andLeft.dnfCases
    intro c hc
    apply (h.andRight.push (clauseFormula c)).dnfCases
    intro u hu
    have hc' : Local Γ [clauseFormula u,clauseFormula c,.conj (dnfFormula d) (dnfFormula e)] (clauseFormula c) :=
      (Local.here (clauseFormula c)).push (clauseFormula u)
    have hu' : Local Γ [clauseFormula u,clauseFormula c,.conj (dnfFormula d) (dnfFormula e)] (clauseFormula u) := Local.here _
    have hr := Local.clauseIntro (c ++ u) (fun a ha => by
      rcases List.mem_append.mp ha with hca | hua
      · exact hc'.clauseElim hca
      · exact hu'.clauseElim hua)
    exact Local.dnfIntro ((Yasuhara.Step9.distributed_membership d e (c ++ u)).mpr ⟨c,hc,u,hu,rfl⟩) hr

theorem dnf_single_atom (Γ : PsCalculus.Theory) {n : ℕ} (a : Yasuhara.PositiveAtom n) :
    P Γ (.iff (dnfFormula [[a]]) (atomFormula a)) := by
  apply iff_intro
  · apply Local.close; apply Local.deduct
    apply (Local.here (dnfFormula [[a]])).dnfCases
    intro c hc
    have he : c = [a] := by simpa only [List.mem_singleton] using hc
    subst c
    exact (Local.here (clauseFormula [a])).andLeft
  · apply Local.close; apply Local.deduct
    apply Local.dnfIntro (List.mem_singleton_self [a])
    apply Local.clauseIntro
    intro b hb
    have he : b = a := by simpa only [List.mem_singleton] using hb
    subst b
    exact Local.here _

theorem dnf_top (Γ : PsCalculus.Theory) (n : ℕ) :
    P Γ (Original.Syntax.iff (n := n) (dnfFormula [[]]) (.eq .zero .zero)) := by
  apply iff_intro
  · exact (Local.known (PsCalculus.term_reflexivity Γ (.zero : Term n)) :
      Local Γ [dnfFormula [[]]] _).deduct.close
  · exact (Local.dnfIntro (List.mem_singleton_self []) (Local.here (.eq (.zero : Term n) .zero))).deduct.close

/-- Unconditional syntactic Ps derivation of the complete existing Step 9. -/
theorem step9_derivation (Γ : PsCalculus.Theory) {n : ℕ} (e : Yasuhara.Step8.Expr n) :
    P Γ (.iff (Original.expand (Yasuhara.Step9.render (Yasuhara.Step9.step9 e)))
      (Original.expand e.toFormula)) := by
  rw [← dnfFormula_render]
  induction e with
  | atom a => exact dnf_single_atom Γ a
  | top => exact dnf_top Γ n
  | bot => exact iff_refl Γ _
  | conj p q hp hq => exact iff_trans (dnf_distribute Γ _ _) (and_congr hp hq)
  | disj p q hp hq => exact iff_trans (dnf_append Γ _ _) (or_congr hp hq)

/-- Contextual replacement for Step 9, including contexts beneath binders. -/
theorem step9_context_derivation {n m : ℕ} (c : Context n m) (e : Yasuhara.Step8.Expr m) :
    Ps (.iff (Original.expand (c.plug (Yasuhara.Step9.render (Yasuhara.Step9.step9 e))))
      (Original.expand (c.plug e.toFormula))) :=
  context_congr c _ _ (step9_derivation PsCalculus.PsTheory e)

/-- Certificate existence is transferred only from an actual syntactic proof. -/
theorem certificate_of_derivation {n : ℕ} {A : S n} (h : Ps A) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify A c = true := PsCertificates.verify_complete h

theorem step9_certificate {n : ℕ} (e : Yasuhara.Step8.Expr n) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify
      (.iff (Original.expand (Yasuhara.Step9.render (Yasuhara.Step9.step9 e))) (Original.expand e.toFormula)) c = true :=
  certificate_of_derivation (step9_derivation PsCalculus.PsTheory e)

theorem closed_equality_certificate (s t : Term 0) (h : s.eval emptyEnv = t.eval emptyEnv) :
    ∃ c : PsCertificates.Certificate 0, PsCertificates.verify (.eq s t) c = true :=
  certificate_of_derivation (closed_eq_of_values s t h)

theorem closed_disequality_certificate (s t : Term 0) (h : s.eval emptyEnv ≠ t.eval emptyEnv) :
    ∃ c : PsCertificates.Certificate 0, PsCertificates.verify (.neg (.eq s t)) c = true :=
  certificate_of_derivation (closed_ne_of_values s t h)

theorem named_of_derivation {n : ℕ} {A : S n} (h : Ps A) :
    PsNamed.NamedProvable PsNamed.NamedPsTheory (PsNamed.canonicalReify A) :=
  (PsOpenAxioms.ps_named_iff_all_scopes A).mp h

theorem open_of_derivation {n : ℕ} {A : S n} (h : Ps A) : P PsNamed.OpenPsTheory A :=
  (PsOpenAxioms.ps_open_iff_all_scopes A).mp h

/-- Local equality reasoning still expands to the original logical schemes. -/
theorem Local.eqTrans {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {s t u : Term n}
    (h : Local Γ Δ (.eq s t)) (j : Local Γ Δ (.eq t u)) : Local Γ Δ (.eq s u) :=
  .mp (.mp (.known (equality_transitivity Γ s t u)) h) j

theorem Local.eqSymm {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {s t : Term n}
    (h : Local Γ Δ (.eq s t)) : Local Γ Δ (.eq t s) := .mp (.known (equality_symmetry Γ s t)) h

theorem Local.succCongr {Γ : PsCalculus.Theory} {n : ℕ} {Δ : List (S n)} {s t : Term n}
    (h : Local Γ Δ (.eq s t)) : Local Γ Δ (.eq (.succ s) (.succ t)) :=
  .mp (.known (term_context_congr Γ (.succ (.var 0)) s t)) h

theorem substTerm_lift_instance {n : ℕ} (s t : Term n) :
    PsArithmetic.substTerm (Fin.cases t Term.var) (s.rename Fin.succ) = s := termInstance_lift s t

theorem substTerm_lift_successor {n : ℕ} (s : Term n) :
    PsArithmetic.substTerm (Fin.cases (.succ (.var 0)) (fun i : Fin n => Term.var i.succ))
      (s.rename Fin.succ) = s.rename Fin.succ := by
  rw [PsOpenAxioms.substTerm_after_rename]
  induction s <;> simp_all [PsArithmetic.substTerm,Term.rename]

theorem zero_add {n : ℕ} (t : Term n) : Ps (.eq (.add .zero t) t) := by
  let A : S (n+1) := .eq (.add .zero (.var 0)) (.var 0)
  have hb : Ps (PsArithmetic.instantiate A .zero) := PsOpenAxioms.p4_term_provable .zero
  have hs : Ps (.imp A (PsArithmetic.successorInstance A)) := by
    have h : Local PsCalculus.PsTheory [A] (.eq (.add .zero (.var 0)) (.var 0)) := Local.here A
    exact ((Local.known (PsOpenAxioms.p5_terms_provable .zero (.var 0))).eqTrans h.succCongr).deduct.close
  exact PsCalculus.provable_instantiation A t (induction_rule A hb hs)

theorem succ_add {n : ℕ} (s t : Term n) : Ps (.eq (.add (.succ s) t) (.succ (.add s t))) := by
  let r := s.rename Fin.succ
  let A : S (n+1) := .eq (.add (.succ r) (.var 0)) (.succ (.add r (.var 0)))
  have hb₀ := eq_trans (PsOpenAxioms.p4_term_provable (.succ s)) (eq_symm (succ_congr (PsOpenAxioms.p4_term_provable s)))
  have hb : Ps (PsArithmetic.instantiate A .zero) := by
    simpa only [A,r,PsArithmetic.instantiate,PsArithmetic.subst,PsArithmetic.substTerm,
      substTerm_lift_instance, Fin.cases_zero] using hb₀
  have hs : Ps (.imp A (PsArithmetic.successorInstance A)) := by
    have h : Local PsCalculus.PsTheory [A] (.eq (.add (.succ r) (.var 0)) (.succ (.add r (.var 0)))) := Local.here A
    have h₁ := (Local.known (PsOpenAxioms.p5_terms_provable (.succ r) (.var 0))).eqTrans h.succCongr
    have h₂ := h₁.eqTrans (.known (eq_symm (succ_congr (PsOpenAxioms.p5_terms_provable r (.var 0)))))
    have hd := h₂.deduct.close
    simpa only [A,r,PsArithmetic.successorInstance,PsArithmetic.subst,PsArithmetic.substTerm,
      substTerm_lift_successor, Fin.cases_zero] using hd
  have hi := PsCalculus.provable_instantiation A t (induction_rule A hb hs)
  simpa only [A,r,PsArithmetic.instantiate,PsArithmetic.subst,PsArithmetic.substTerm,
    substTerm_lift_instance, Fin.cases_zero] using hi

theorem add_comm {n : ℕ} (s t : Term n) : Ps (.eq (.add s t) (.add t s)) := by
  let r := s.rename Fin.succ
  let A : S (n+1) := .eq (.add r (.var 0)) (.add (.var 0) r)
  have hb₀ := eq_trans (PsOpenAxioms.p4_term_provable s) (eq_symm (zero_add s))
  have hb : Ps (PsArithmetic.instantiate A .zero) := by
    simpa only [A,r,PsArithmetic.instantiate,PsArithmetic.subst,PsArithmetic.substTerm,
      substTerm_lift_instance, Fin.cases_zero] using hb₀
  have hs : Ps (.imp A (PsArithmetic.successorInstance A)) := by
    have h : Local PsCalculus.PsTheory [A] (.eq (.add r (.var 0)) (.add (.var 0) r)) := Local.here A
    have h₁ := (Local.known (PsOpenAxioms.p5_terms_provable r (.var 0))).eqTrans h.succCongr
    have h₂ := h₁.eqTrans (.known (eq_symm (succ_add (.var 0) r)))
    have hd := h₂.deduct.close
    simpa only [A,r,PsArithmetic.successorInstance,PsArithmetic.subst,PsArithmetic.substTerm,
      substTerm_lift_successor, Fin.cases_zero] using hd
  have hi := PsCalculus.provable_instantiation A t (induction_rule A hb hs)
  simpa only [A,r,PsArithmetic.instantiate,PsArithmetic.subst,PsArithmetic.substTerm,
    substTerm_lift_instance, Fin.cases_zero] using hi

theorem add_assoc {n : ℕ} (s t u : Term n) : Ps (.eq (.add (.add s t) u) (.add s (.add t u))) := by
  let r := s.rename Fin.succ
  let v := t.rename Fin.succ
  let A : S (n+1) := .eq (.add (.add r v) (.var 0)) (.add r (.add v (.var 0)))
  have hb₀ := eq_trans (PsOpenAxioms.p4_term_provable (.add s t))
    (eq_symm (add_left_congr (PsOpenAxioms.p4_term_provable t) s))
  have hb : Ps (PsArithmetic.instantiate A .zero) := by
    simpa only [A,r,v,PsArithmetic.instantiate,PsArithmetic.subst,PsArithmetic.substTerm,
      substTerm_lift_instance, Fin.cases_zero] using hb₀
  have hs : Ps (.imp A (PsArithmetic.successorInstance A)) := by
    have h : Local PsCalculus.PsTheory [A] (.eq (.add (.add r v) (.var 0)) (.add r (.add v (.var 0)))) := Local.here A
    have h₁ := (Local.known (PsOpenAxioms.p5_terms_provable (.add r v) (.var 0))).eqTrans h.succCongr
    have hr := eq_trans (add_left_congr (PsOpenAxioms.p5_terms_provable v (.var 0)) r)
      (PsOpenAxioms.p5_terms_provable r (.add v (.var 0)))
    have hd := (h₁.eqTrans (.known (eq_symm hr))).deduct.close
    simpa only [A,r,v,PsArithmetic.successorInstance,PsArithmetic.subst,PsArithmetic.substTerm,
      substTerm_lift_successor, Fin.cases_zero] using hd
  have hi := PsCalculus.provable_instantiation A u (induction_rule A hb hs)
  simpa only [A,r,v,PsArithmetic.instantiate,PsArithmetic.subst,PsArithmetic.substTerm,
    substTerm_lift_instance, Fin.cases_zero] using hi

theorem add_cancel_right {n : ℕ} (s t u : Term n) :
    Ps (.imp (.eq (.add s u) (.add t u)) (.eq s t)) := by
  let r := s.rename Fin.succ
  let v := t.rename Fin.succ
  let A : S (n+1) := .imp (.eq (.add r (.var 0)) (.add v (.var 0))) (.eq r v)
  have hb₀ : Ps (.imp (.eq (.add s .zero) (.add t .zero)) (.eq s t)) := by
    have h : Local PsCalculus.PsTheory [.eq (.add s .zero) (.add t .zero)] _ := Local.here _
    exact (((Local.known (eq_symm (PsOpenAxioms.p4_term_provable s))).eqTrans h).eqTrans
      (.known (PsOpenAxioms.p4_term_provable t))).deduct.close
  have hb : Ps (PsArithmetic.instantiate A .zero) := by
    simpa only [A,r,v,PsArithmetic.instantiate,PsArithmetic.subst,PsArithmetic.substTerm,
      substTerm_lift_instance, Fin.cases_zero] using hb₀
  have hs : Ps (.imp A (PsArithmetic.successorInstance A)) := by
    let E : S (n+1) := .eq (.add r (.succ (.var 0))) (.add v (.succ (.var 0)))
    have h : Local PsCalculus.PsTheory [E,A] E := Local.here _
    have hr := PsOpenAxioms.p5_terms_provable r (.var 0)
    have hv := PsOpenAxioms.p5_terms_provable v (.var 0)
    have he := ((Local.known (eq_symm hr)).eqTrans h).eqTrans (.known hv)
    have hc := Local.mp (.known (PsOpenAxioms.p2_terms_provable (.add r (.var 0)) (.add v (.var 0)))) he
    have hd := (Local.mp ((Local.here A).push E) hc).deduct.deduct.close
    simpa only [A,E,r,v,PsArithmetic.successorInstance,PsArithmetic.subst,PsArithmetic.substTerm,
      substTerm_lift_successor, Fin.cases_zero] using hd
  have hi := PsCalculus.provable_instantiation A u (induction_rule A hb hs)
  simpa only [A,r,v,PsArithmetic.instantiate,PsArithmetic.subst,PsArithmetic.substTerm,
    substTerm_lift_instance, Fin.cases_zero] using hi

theorem add_cancel_left {n : ℕ} (s t u : Term n) :
    Ps (.imp (.eq (.add u s) (.add u t)) (.eq s t)) := by
  have h : Local PsCalculus.PsTheory [.eq (.add u s) (.add u t)] _ := Local.here _
  have he := ((Local.known (add_comm s u)).eqTrans h).eqTrans (.known (add_comm u t))
  exact (Local.mp (.known (add_cancel_right s t u)) he).deduct.close

/-- Regression: nontrivial arithmetic equality produces a genuine proof. -/
theorem two_plus_three : Ps (Original.Syntax.eq (n := 0)
    (.add (Term.numeral 2) (Term.numeral 3)) (Term.numeral 5)) := numeral_add 0 2 3

theorem two_not_three : Ps (Original.Syntax.neg (n := 0) (.eq (Term.numeral 2) (Term.numeral 3))) :=
  numeral_ne 0 2 3 (by decide)

theorem scope_zero_context (e : Yasuhara.Step8.Expr 0) :
    ∃ c : PsCertificates.Certificate 0, PsCertificates.verify
      (.iff (Original.expand (Yasuhara.Step9.render (Yasuhara.Step9.step9 e))) (Original.expand e.toFormula)) c = true :=
  step9_certificate e


/-- The fresh-antecedent rule is used only after a complete proof, never a local hypothesis. -/
theorem fresh_rule {Γ : PsCalculus.Theory} {n : ℕ} (A : S n) (B : S (n+1))
    (h : P Γ (.imp (PsLogic.liftFormula A) B)) : P Γ (.imp A (.all B)) :=
  PsCalculus.provable_mp
    (PsCalculus.Derives.logical (PsCalculus.LogicalAxiom.freshImplication A B))
    (PsCalculus.provable_ug h)

theorem instantiate_imp (Γ : PsCalculus.Theory) {n : ℕ} (A : S (n+1)) (t : Term n) :
    P Γ (.imp (.all A) (PsArithmetic.instantiate A t)) :=
  PsCalculus.Derives.logical (PsCalculus.LogicalAxiom.instantiate A t)

theorem exists_intro (Γ : PsCalculus.Theory) {n : ℕ} (A : S (n+1)) (t : Term n) :
    P Γ (.imp (PsArithmetic.instantiate A t) (.ex A)) := by
  have h := contraposition (instantiate_imp Γ (.neg A) t)
  exact imp_trans (iff_backward (double_negation Γ (PsArithmetic.instantiate A t))) h

theorem exists_elim {Γ : PsCalculus.Theory} {n : ℕ} (A : S (n+1)) (B : S n)
    (h : P Γ (.imp A (PsLogic.liftFormula B))) : P Γ (.imp (.ex A) B) := by
  have hn : P Γ (.imp (PsLogic.liftFormula (.neg B)) (.neg A)) := contraposition h
  have hall := fresh_rule (.neg B) (.neg A) hn
  have hc : P Γ (.imp (.neg (.all (.neg A))) B) :=
    imp_trans (contraposition hall) (iff_forward (double_negation Γ B))
  exact hc

theorem ex_mono {Γ : PsCalculus.Theory} {n : ℕ} {A B : S (n+1)}
    (h : P Γ (.imp A B)) : P Γ (.imp (.ex A) (.ex B)) :=
  contraposition (all_mono (contraposition h))

theorem lift_all_elim (Γ : PsCalculus.Theory) {n : ℕ} (A : S (n+1)) :
    P Γ (.imp (PsLogic.liftFormula (.all A)) A) := by
  have h := instantiate_imp Γ
    (PsArithmetic.subst (PsArithmetic.liftSubst (fun i : Fin n => Term.var i.succ)) A) (.var 0)
  rw [lift_all_instance] at h
  exact h

theorem lift_exists_intro (Γ : PsCalculus.Theory) {n : ℕ} (A : S (n+1)) :
    P Γ (.imp A (PsLogic.liftFormula (.ex A))) := by
  have h := exists_intro Γ
    (PsArithmetic.subst (PsArithmetic.liftSubst (fun i : Fin n => Term.var i.succ)) A) (.var 0)
  rw [lift_all_instance] at h
  exact h

theorem all_conjunction (Γ : PsCalculus.Theory) {n : ℕ} (A B : S (n+1)) :
    P Γ (.iff (.all (.conj A B)) (.conj (.all A) (.all B))) := by
  have hleft : P Γ (.imp (.conj A B) A) := (Local.andLeft (Local.here (.conj A B))).deduct.close
  have hright : P Γ (.imp (.conj A B) B) := (Local.andRight (Local.here (.conj A B))).deduct.close
  apply iff_intro
  · have h := Local.here (Γ := Γ) (Δ := []) (.all (.conj A B))
    exact ((Local.mp (.known (all_mono hleft)) h).andIntro (.mp (.known (all_mono hright)) h)).deduct.close
  · apply fresh_rule
    have h := Local.here (Γ := Γ) (Δ := []) (PsLogic.liftFormula (.conj (.all A) (.all B)))
    exact ((Local.mp (.known (lift_all_elim Γ A)) h.andLeft).andIntro
      (.mp (.known (lift_all_elim Γ B)) h.andRight)).deduct.close

theorem exists_disjunction (Γ : PsCalculus.Theory) {n : ℕ} (A B : S (n+1)) :
    P Γ (.iff (.ex (.disj A B)) (.disj (.ex A) (.ex B))) := by
  apply iff_intro
  · apply exists_elim
    have h := Local.here (Γ := Γ) (Δ := []) (.disj A B)
    have ha : Local Γ [A,.disj A B] (PsLogic.liftFormula (.disj (.ex A) (.ex B))) :=
      (Local.mp (.known (lift_exists_intro Γ A)) (Local.here A)).orLeft
    have hb : Local Γ [B,.disj A B] (PsLogic.liftFormula (.disj (.ex A) (.ex B))) :=
      (Local.mp (.known (lift_exists_intro Γ B)) (Local.here B)).orRight
    exact (h.orElim ha hb).deduct.close
  · have ha : P Γ (.imp A (.disj A B)) := (Local.orLeft (B := B) (Local.here A)).deduct.close
    have hb : P Γ (.imp B (.disj A B)) := (Local.orRight (A := A) (Local.here B)).deduct.close
    have h := Local.here (Γ := Γ) (Δ := []) (.disj (.ex A) (.ex B))
    exact (h.orElim (.mp (.known (ex_mono ha)) (Local.here _))
      (.mp (.known (ex_mono hb)) (Local.here _))).deduct.close

theorem exists_guard (Γ : PsCalculus.Theory) {n : ℕ} (G : S n) (A : S (n+1)) :
    P Γ (.iff (.ex (.conj (PsLogic.liftFormula G) A)) (.conj G (.ex A))) := by
  let C : S (n+1) := .conj (PsLogic.liftFormula G) A
  have hg : P Γ (.imp C (PsLogic.liftFormula G)) := (Local.andLeft (Local.here C)).deduct.close
  have ha : P Γ (.imp C A) := (Local.andRight (Local.here C)).deduct.close
  apply iff_intro
  · have h := Local.here (Γ := Γ) (Δ := []) (.ex C)
    exact ((Local.mp (.known (exists_elim C G hg)) h).andIntro (.mp (.known (ex_mono ha)) h)).deduct.close
  · have hbody : P Γ (.imp A (PsLogic.liftFormula (.imp G (.ex C)))) := by
      have hga : Local Γ [PsLogic.liftFormula G,A] C :=
        (Local.here (PsLogic.liftFormula G)).andIntro ((Local.here A).push (PsLogic.liftFormula G))
      exact (Local.mp (.known (lift_exists_intro Γ C)) hga).deduct.deduct.close
    have he := exists_elim A (.imp G (.ex C)) hbody
    have h := Local.here (Γ := Γ) (Δ := []) (.conj G (.ex A))
    exact (Local.mp (.mp (.known he) h.andRight) h.andLeft).deduct.close

theorem exists_vacuous (Γ : PsCalculus.Theory) {n : ℕ} (A : S n) :
    P Γ (.iff (.ex (PsLogic.liftFormula A)) A) := by
  apply iff_intro
  · exact exists_elim _ _ (PsCalculus.implication_identity Γ _)
  · have h := exists_intro Γ (PsLogic.liftFormula A) .zero
    rw [PsOpenAxioms.instantiate_liftFormula] at h
    exact h

theorem all_vacuous (Γ : PsCalculus.Theory) {n : ℕ} (A : S n) :
    P Γ (.iff (.all (PsLogic.liftFormula A)) A) := by
  apply iff_intro
  · have h := instantiate_imp Γ (PsLogic.liftFormula A) .zero
    rw [PsOpenAxioms.instantiate_liftFormula] at h
    exact h
  · exact fresh_rule _ _ (PsCalculus.implication_identity Γ _)

/-- Explicit Boolean identities needed when pushing negations and distributing. -/
theorem neg_disjunction (Γ : PsCalculus.Theory) {n : ℕ} (A B : S n) :
    P Γ (.iff (.neg (.disj A B)) (.conj (.neg A) (.neg B))) := by
  apply iff_intro
  · have h := Local.here (Γ := Γ) (Δ := []) (.neg (.disj A B))
    have ha := Local.negIntro ((Local.here A).orLeft (B := B)) (h.push A)
    have hb := Local.negIntro ((Local.here B).orRight (A := A)) (h.push B)
    exact (ha.andIntro hb).deduct.close
  · have h := Local.here (Γ := Γ) (Δ := []) (.conj (.neg A) (.neg B))
    have hdis := Local.here (Γ := Γ) (Δ := [.conj (.neg A) (.neg B)]) (.disj A B)
    have ha : Local Γ [A,.disj A B,.conj (.neg A) (.neg B)] B :=
      (Local.here A).explode ((h.andLeft.push (.disj A B)).push A) B
    have hb : Local Γ [B,.disj A B,.conj (.neg A) (.neg B)] B := Local.here B
    exact (Local.negIntro (hdis.orElim ha hb) (h.andRight.push (.disj A B))).deduct.close

theorem neg_conjunction (Γ : PsCalculus.Theory) {n : ℕ} (A B : S n) :
    P Γ (.iff (.neg (.conj A B)) (.disj (.neg A) (.neg B))) := by
  apply iff_intro
  · have h := Local.here (Γ := Γ) (Δ := []) (.neg (.conj A B))
    have hna := Local.here (Γ := Γ) (Δ := [.neg (.conj A B)]) (.neg (.neg A))
    have hab := (hna.dne.push B).andIntro (Local.here B)
    have hnb := Local.negIntro hab ((h.push (.neg (.neg A))).push B)
    exact (hnb.deduct.convert rfl).deduct.close
  · have h := Local.here (Γ := Γ) (Δ := []) (.disj (.neg A) (.neg B))
    have hcon := Local.here (Γ := Γ) (Δ := [.disj (.neg A) (.neg B)]) (.conj A B)
    have hd := h.push (.conj A B)
    have ha : Local Γ [.neg A,.conj A B,.disj (.neg A) (.neg B)] (.neg B) :=
      (hcon.andLeft.push (.neg A)).explode (Local.here (.neg A)) (.neg B)
    have hb : Local Γ [.neg B,.conj A B,.disj (.neg A) (.neg B)] (.neg B) := Local.here _
    exact (Local.negIntro hcon.andRight (hd.orElim ha hb)).deduct.close

/-- A concrete numeral witness reduces an existential equality to closed arithmetic. -/
theorem equality_instance_of_value (s t : Term 1) (w : ℕ)
    (h : s.eval (push w emptyEnv) = t.eval (push w emptyEnv)) :
    Ps (PsArithmetic.instantiate (.eq s t) (Term.numeral w)) := by
  have he : Original.eval (PsArithmetic.instantiate (.eq s t) (Term.numeral w)) emptyEnv :=
    (PsArithmetic.instantiate_eval (.eq s t) (Term.numeral w) emptyEnv).mpr
      (by simpa only [Term.eval_numeral,Original.eval] using h)
  exact closed_eq_of_values (termInstance s (Term.numeral w)) (termInstance t (Term.numeral w)) he

theorem exists_equality_of_witness (s t : Term 1) (w : ℕ)
    (h : s.eval (push w emptyEnv) = t.eval (push w emptyEnv)) : Ps (.ex (.eq s t)) :=
  PsCalculus.provable_mp (exists_intro PsCalculus.PsTheory (.eq s t) (Term.numeral w))
    (equality_instance_of_value s t w h)

/-- Closed atomic truth is witnessed by numeral equations, not a completeness axiom. -/
theorem closed_atom_of_truth (a : Atom 0) (h : a.eval emptyEnv) : Ps (Original.expandAtom a) := by
  cases a with
  | eq s t => exact closed_eq_of_values s t h
  | lt s t =>
    have he := (Original.less_correct s t emptyEnv).mpr h
    obtain ⟨w,hw⟩ := he
    exact exists_equality_of_witness _ _ w hw
  | cong k hk s t =>
    have he := (Original.congruent_correct k s t emptyEnv).mpr h
    obtain ⟨w,hw⟩ := he
    let A : S 1 := .disj
      (.eq (Original.liftTerm s) (.add (Original.liftTerm t) (Term.scale k (.var 0))))
      (.eq (Original.liftTerm t) (.add (Original.liftTerm s) (Term.scale k (.var 0))))
    have hi : Ps (PsArithmetic.instantiate A (Term.numeral w)) := by
      rcases hw with hl | hr
      · exact (Local.orLeft (.known (equality_instance_of_value _ _ w hl)) : Local _ [] _).close
      · exact (Local.orRight (.known (equality_instance_of_value _ _ w hr)) : Local _ [] _).close
    exact PsCalculus.provable_mp (exists_intro PsCalculus.PsTheory A (Term.numeral w)) hi

theorem closed_positive_atom_of_truth (a : Yasuhara.PositiveAtom 0) (h : a.eval emptyEnv) :
    Ps (atomFormula a) := closed_atom_of_truth a.toAtom h

theorem closed_clause_of_truth (c : Yasuhara.Clause 0) (h : Yasuhara.clauseEval c emptyEnv) :
    Ps (clauseFormula c) :=
  (Local.clauseIntro c (fun a ha => .known (closed_positive_atom_of_truth a (h a ha))) : Local _ [] _).close

theorem closed_dnf_of_truth (d : Yasuhara.DNF 0) (h : Yasuhara.dnfEval d emptyEnv) : Ps (dnfFormula d) := by
  obtain ⟨c,hc,hv⟩ := h
  exact (Local.dnfIntro hc (.known (closed_clause_of_truth c hv)) : Local _ [] _).close

/-- The closed elementary base case of Exercise 14.35; no arbitrary sentence case. -/
theorem closed_elementary_of_truth (e : Elementary 0) (h : e.eval emptyEnv) :
    Ps (Original.expand (ComputabilityFoundation.YasuharaCompletion.elementaryFormula e)) := by
  revert h
  induction e with
  | atom a => intro h; exact closed_atom_of_truth a h
  | conj p q hp hq =>
    intro h
    exact (Local.andIntro (.known (hp h.1)) (.known (hq h.2)) : Local _ [] _).close
  | disj p q hp hq =>
    intro h
    rcases h with hl | hr
    · exact (Local.orLeft (.known (hp hl)) : Local _ [] _).close
    · exact (Local.orRight (.known (hq hr)) : Local _ [] _).close

theorem closed_elementary_iff (e : Elementary 0) :
    Ps (Original.expand (ComputabilityFoundation.YasuharaCompletion.elementaryFormula e)) ↔ e.eval emptyEnv := by
  constructor
  · intro h
    exact (ComputabilityFoundation.YasuharaCompletion.elementaryFormula_correct e emptyEnv).mp
      ((Original.expand_correct _ emptyEnv).mp (PsCalculus.ps_sentence_sound h))
  · exact closed_elementary_of_truth e

theorem closed_elementary_certificate (e : Elementary 0) (h : e.eval emptyEnv) :
    ∃ c : PsCertificates.Certificate 0, PsCertificates.verify
      (Original.expand (ComputabilityFoundation.YasuharaCompletion.elementaryFormula e)) c = true :=
  certificate_of_derivation (closed_elementary_of_truth e h)

/-- Regression: a closed strict-order abbreviation is proved using a numeral witness. -/
theorem two_less_five : Ps (Original.less (Term.numeral (n := 0) 2) (Term.numeral 5)) := by
  apply closed_atom_of_truth (Atom.lt (Term.numeral 2) (Term.numeral 5))
  simp [Atom.eval,Term.eval_numeral]

/-- Regression: closed congruence truth also produces a syntactic derivation. -/
theorem two_congruent_five : Ps (Original.congruent 3 (Term.numeral (n := 0) 2) (Term.numeral 5)) := by
  apply closed_atom_of_truth (Atom.cong 3 (by decide) (Term.numeral 2) (Term.numeral 5))
  simp [Atom.eval,Term.eval_numeral,Cong]

end PsDerivations
end YuTong.Presburger
