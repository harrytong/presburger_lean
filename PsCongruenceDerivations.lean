module

public import PsOrderDerivations

/-!
Internal Ps derivations for the original shared-witness congruence abbreviation.
All arithmetic reasoning below constructs proofs in PsCalculus.Provable.
Neither standard-Nat correctness nor a completeness principle supplies a proof.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger
namespace PsDerivations

/-- The two signed witness equations, before existential binding. -/
def congrAt {n : ℕ} (N : ℕ) (s t w : Term n) : S n :=
  .disj (.eq s (.add t (Term.scale N w))) (.eq t (.add s (Term.scale N w)))

def congrBody {n : ℕ} (N : ℕ) (s t : Term n) : S (n+1) :=
  congrAt N (Original.liftTerm s) (Original.liftTerm t) (.var 0)

theorem substTerm_scale {n m : ℕ} (σ : Fin n → Term m) (t : Term n) :
    (k : ℕ) → PsArithmetic.substTerm σ (Term.scale k t) = Term.scale k (PsArithmetic.substTerm σ t)
  | 0 => rfl
  | k+1 => by simp only [Term.scale,PsArithmetic.substTerm,substTerm_scale σ t k]

theorem rename_scale {n m : ℕ} (f : Fin n → Fin m) (t : Term n) :
    (k : ℕ) → (Term.scale k t).rename f = Term.scale k (t.rename f)
  | 0 => rfl
  | k+1 => by simp only [Term.scale,Term.rename,rename_scale f t k]

theorem subst_congrAt {n m : ℕ} (σ : Fin n → Term m) (N : ℕ) (s t w : Term n) :
    PsArithmetic.subst σ (congrAt N s t w) =
      congrAt N (PsArithmetic.substTerm σ s) (PsArithmetic.substTerm σ t) (PsArithmetic.substTerm σ w) := by
  simp only [congrAt,PsArithmetic.subst,PsArithmetic.substTerm,substTerm_scale]

theorem subst_congruent {n m : ℕ} (σ : Fin n → Term m) (N : ℕ) (s t : Term n) :
    PsArithmetic.subst σ (Original.congruent N s t) =
      Original.congruent N (PsArithmetic.substTerm σ s) (PsArithmetic.substTerm σ t) := by
  change Original.Syntax.ex (PsArithmetic.subst (PsArithmetic.liftSubst σ)
    (congrAt N (Original.liftTerm s) (Original.liftTerm t) (.var 0))) =
    Original.Syntax.ex (congrAt N (Original.liftTerm (PsArithmetic.substTerm σ s))
      (Original.liftTerm (PsArithmetic.substTerm σ t)) (.var 0))
  have hzero : PsArithmetic.substTerm (PsArithmetic.liftSubst σ) (.var 0) = .var 0 := rfl
  simpa only [substTerm_lift, hzero] using
    congrArg (fun A : S (m+1) => Original.Syntax.ex A)
      (subst_congrAt (PsArithmetic.liftSubst σ) N
        (Original.liftTerm s) (Original.liftTerm t) (.var 0))

theorem lift_congruent {n : ℕ} (N : ℕ) (s t : Term n) :
    PsLogic.liftFormula (Original.congruent N s t) =
      Original.congruent N (Original.liftTerm s) (Original.liftTerm t) := by
  simp only [PsLogic.liftFormula,subst_congruent,substTerm_varRename,Original.liftTerm]

theorem congrBody_instantiate {n : ℕ} (N : ℕ) (s t w : Term n) :
    PsArithmetic.instantiate (congrBody N s t) w = congrAt N s t w := by
  unfold PsArithmetic.instantiate congrBody
  rw [subst_congrAt]
  change congrAt N (termInstance (s.rename Fin.succ) w) (termInstance (t.rename Fin.succ) w) w = _
  rw [termInstance_lift,termInstance_lift]

theorem lifted_congrBody_instance {n : ℕ} (N : ℕ) (s t : Term n) (w : Term (n+1)) :
    PsArithmetic.instantiate
      (PsArithmetic.subst (PsArithmetic.liftSubst (fun i : Fin n => Term.var i.succ)) (congrBody N s t)) w =
      congrAt N (Original.liftTerm s) (Original.liftTerm t) w := by
  rw [PsOpenAxioms.instantiate_liftSubst]
  unfold congrBody
  rw [subst_congrAt]
  have he (u : Term n) :
      PsArithmetic.substTerm (Fin.cases w (fun i : Fin n => Term.var i.succ)) (Original.liftTerm u) =
        Original.liftTerm u := by
    unfold Original.liftTerm
    rw [PsOpenAxioms.substTerm_after_rename]
    exact substTerm_varRename Fin.succ u
  simp only [he,PsArithmetic.substTerm]
  rfl

theorem congruent_intro (N : ℕ) {n : ℕ} (s t w : Term n) :
    Ps (.imp (congrAt N s t w) (Original.congruent N s t)) := by
  have h := exists_intro PsCalculus.PsTheory (congrBody N s t) w
  rw [congrBody_instantiate] at h
  exact h

theorem Local.congrLeft {n : ℕ} {Δ : List (S n)} (N : ℕ) {s t : Term n}
    (w : Term n) (h : Local PsCalculus.PsTheory Δ (.eq s (.add t (Term.scale N w)))) :
    Local PsCalculus.PsTheory Δ (Original.congruent N s t) :=
  .mp (.known (congruent_intro N s t w)) h.orLeft

theorem Local.congrRight {n : ℕ} {Δ : List (S n)} (N : ℕ) {s t : Term n}
    (w : Term n) (h : Local PsCalculus.PsTheory Δ (.eq t (.add s (Term.scale N w)))) :
    Local PsCalculus.PsTheory Δ (Original.congruent N s t) :=
  .mp (.known (congruent_intro N s t w)) h.orRight

theorem congruent_refl {n : ℕ} (N : ℕ) (s : Term n) : Ps (Original.congruent N s s) := by
  have he := eq_symm (eq_trans (add_left_congr (scale_zero n N) s) (PsOpenAxioms.p4_term_provable s))
  exact (Local.congrLeft N .zero (.known he) : Local PsCalculus.PsTheory [] _).close

theorem disjunction_swap (Γ : PsCalculus.Theory) {n : ℕ} (A B : S n) :
    P Γ (.imp (.disj A B) (.disj B A)) := by
  have h : Local Γ [.disj A B] (.disj A B) := Local.here _
  exact (h.orElim (Local.here A).orRight (Local.here B).orLeft).deduct.close

theorem congruent_symmetry {n : ℕ} (N : ℕ) (s t : Term n) :
    Ps (.iff (Original.congruent N s t) (Original.congruent N t s)) :=
  ex_congr (iff_intro (disjunction_swap PsCalculus.PsTheory _ _) (disjunction_swap PsCalculus.PsTheory _ _))

theorem Local.congrSymm {n : ℕ} {Δ : List (S n)} {N : ℕ} {s t : Term n}
    (h : Local PsCalculus.PsTheory Δ (Original.congruent N s t)) :
    Local PsCalculus.PsTheory Δ (Original.congruent N t s) :=
  .mp (.known (iff_forward (congruent_symmetry N s t))) h

theorem instantiate_congruent_left {n : ℕ} (N : ℕ) (s t : Term n) :
    PsArithmetic.instantiate (Original.congruent N (.var 0) (Original.liftTerm t)) s = Original.congruent N s t := by
  unfold PsArithmetic.instantiate
  rw [subst_congruent]
  change Original.congruent N s (termInstance (t.rename Fin.succ) s) = _
  rw [termInstance_lift]

theorem instantiate_congruent_right {n : ℕ} (N : ℕ) (s t : Term n) :
    PsArithmetic.instantiate (Original.congruent N (Original.liftTerm s) (.var 0)) t = Original.congruent N s t := by
  unfold PsArithmetic.instantiate
  rw [subst_congruent]
  change Original.congruent N (termInstance (s.rename Fin.succ) t) t = _
  rw [termInstance_lift]

theorem congruent_left_replacement {n : ℕ} (N : ℕ) (s t u : Term n) :
    Ps (.imp (.eq s t) (.iff (Original.congruent N s u) (Original.congruent N t u))) := by
  have h := equality_replace PsCalculus.PsTheory (Original.congruent N (.var 0) (Original.liftTerm u)) s t
  rw [instantiate_congruent_left,instantiate_congruent_left] at h
  exact h

theorem congruent_right_replacement {n : ℕ} (N : ℕ) (s t u : Term n) :
    Ps (.imp (.eq s t) (.iff (Original.congruent N u s) (Original.congruent N u t))) := by
  have h := equality_replace PsCalculus.PsTheory (Original.congruent N (Original.liftTerm u) (.var 0)) s t
  rw [instantiate_congruent_right,instantiate_congruent_right] at h
  exact h

theorem congruent_left_congr {n : ℕ} (N : ℕ) {s t : Term n} (h : Ps (.eq s t)) (u : Term n) :
    Ps (.iff (Original.congruent N s u) (Original.congruent N t u)) :=
  PsCalculus.provable_mp (congruent_left_replacement N s t u) h

theorem congruent_right_congr {n : ℕ} (N : ℕ) {s t : Term n} (h : Ps (.eq s t)) (u : Term n) :
    Ps (.iff (Original.congruent N u s) (Original.congruent N u t)) :=
  PsCalculus.provable_mp (congruent_right_replacement N s t u) h

theorem congruent_congr {n : ℕ} (N : ℕ) {s t u v : Term n}
    (h : Ps (.eq s t)) (j : Ps (.eq u v)) : Ps (.iff (Original.congruent N s u) (Original.congruent N t v)) :=
  iff_trans (congruent_left_congr N h u) (congruent_right_congr N j t)

theorem Local.congrTransport {n : ℕ} {Δ : List (S n)} {N : ℕ} {s t u v : Term n}
    (h : Local PsCalculus.PsTheory Δ (Original.congruent N s t))
    (hs : Local PsCalculus.PsTheory Δ (.eq s u)) (ht : Local PsCalculus.PsTheory Δ (.eq t v)) :
    Local PsCalculus.PsTheory Δ (Original.congruent N u v) :=
  .mp (Local.mp (.known (congruent_right_replacement N t v u)) ht).iffForward
    (.mp (Local.mp (.known (congruent_left_replacement N s u t)) hs).iffForward h)

theorem equality_implies_congruent {n : ℕ} (N : ℕ) (s t : Term n) :
    Ps (.imp (.eq s t) (Original.congruent N s t)) := by
  have h : Local PsCalculus.PsTheory [.eq s t] (.eq s t) := Local.here _
  exact (Local.mp (Local.mp (.known (congruent_right_replacement N s t s)) h).iffForward
    (.known (congruent_refl N s))).deduct.close

/-- Translation invariance follows by cancellation of each signed witness equation. -/
theorem congruent_add_left {n : ℕ} (N : ℕ) (u s t : Term n) :
    Ps (.iff (Original.congruent N (.add u s) (.add u t)) (Original.congruent N s t)) := by
  apply ex_congr
  let a := Original.liftTerm u
  let b := Original.liftTerm s
  let c := Original.liftTerm t
  let z : Term (n+1) := Term.scale N (.var 0)
  have direction (r v : Term (n+1)) :
      Ps (.iff (.eq (.add a r) (.add (.add a v) z)) (.eq r (.add v z))) :=
    iff_trans (equation_congr (PsCalculus.term_reflexivity _ _) (add_assoc a v z))
      (addition_equation_cancel_left a r (.add v z))
  exact or_congr (direction b c) (direction c b)

theorem congruent_add_right {n : ℕ} (N : ℕ) (s t u : Term n) :
    Ps (.iff (Original.congruent N (.add s u) (.add t u)) (Original.congruent N s t)) :=
  iff_trans (congruent_congr N (add_comm s u) (add_comm t u)) (congruent_add_left N u s t)

theorem congruent_successors {n : ℕ} (N : ℕ) (s t : Term n) :
    Ps (.iff (Original.congruent N (.succ s) (.succ t)) (Original.congruent N s t)) := by
  apply ex_congr
  let a := Original.liftTerm s
  let b := Original.liftTerm t
  let z : Term (n+1) := Term.scale N (.var 0)
  have direction (r v : Term (n+1)) :
      Ps (.iff (.eq (.succ r) (.add (.succ v) z)) (.eq r (.add v z))) :=
    iff_trans (equation_congr (PsCalculus.term_reflexivity _ _) (succ_add v z))
      (successor_equation_cancel r (.add v z))
  exact or_congr (direction a b) (direction b a)

/-- Zero modulus is retained as the equality abbreviation, not rejected. -/
theorem congruent_zero {n : ℕ} (s t : Term n) : Ps (.iff (Original.congruent 0 s t) (.eq s t)) := by
  have hb : Ps (.iff (congrBody 0 s t) (PsLogic.liftFormula (.eq s t))) := by
    let a := Original.liftTerm s
    let b := Original.liftTerm t
    have h : Ps (.iff (congrBody 0 s t) (.disj (.eq a b) (.eq b a))) :=
      or_congr (equation_congr (PsCalculus.term_reflexivity _ _) (PsOpenAxioms.p4_term_provable b))
        (equation_congr (PsCalculus.term_reflexivity _ _) (PsOpenAxioms.p4_term_provable a))
    have hi : Ps (.iff (.disj (.eq a b) (.eq b a)) (.eq a b)) := by
      apply iff_intro
      · have hd : Local PsCalculus.PsTheory [.disj (.eq a b) (.eq b a)] (.disj (.eq a b) (.eq b a)) := Local.here _
        exact (hd.orElim (Local.here _) (Local.here (.eq b a)).eqSymm).deduct.close
      · exact (Local.here (.eq a b)).orLeft.deduct.close
    have he := iff_trans h hi
    simpa only [a,b,PsLogic.liftFormula,PsArithmetic.subst,substTerm_varRename,Original.liftTerm] using he
  exact iff_trans (ex_congr hb) (exists_vacuous PsCalculus.PsTheory (.eq s t))

/-- Scaling distributes over an arbitrary sum, preserving the existing scale syntax. -/
theorem scale_sum {n : ℕ} (s t : Term n) : (k : ℕ) →
    Ps (.eq (Term.scale k (.add s t)) (.add (Term.scale k s) (Term.scale k t)))
  | 0 => eq_symm (PsOpenAxioms.p4_term_provable .zero)
  | k+1 => eq_trans (add_right_congr (scale_sum s t k) (.add s t)) (add_shuffle _ _ s t)

theorem scale_product {n : ℕ} (t : Term n) (k : ℕ) : (N : ℕ) →
    Ps (.eq (Term.scale k (Term.scale N t)) (Term.scale (k*N) t))
  | 0 => scale_zero n k
  | N+1 => by
    have h := eq_trans (scale_sum (Term.scale N t) t k)
      (eq_trans (add_right_congr (scale_product t k N) (Term.scale k t))
        (eq_symm (scale_add t (k*N) k)))
    simpa only [Nat.mul_succ,Term.scale] using h

theorem Local.scaleCongr {n : ℕ} {Δ : List (S n)} {s t : Term n}
    (h : Local PsCalculus.PsTheory Δ (.eq s t)) : (k : ℕ) →
    Local PsCalculus.PsTheory Δ (.eq (Term.scale k s) (Term.scale k t))
  | 0 => .known (PsCalculus.term_reflexivity _ _)
  | k+1 => ((Local.scaleCongr h k).addRight s).eqTrans (h.addLeft (Term.scale k t))

theorem scale_positive_mono {n : ℕ} (k : ℕ) (hk : 0 < k) (s t : Term n) :
    Ps (.imp (Original.less s t) (Original.less (Term.scale k s) (Term.scale k t))) := by
  cases k with
  | zero => omega
  | succ k => exact scale_strict_mono s t k

/-- A positive fixed coefficient is cancellable inside a Ps equation. -/
theorem scale_equation_cancel {n : ℕ} (k : ℕ) (hk : 0 < k) (s t : Term n) :
    Ps (.iff (.eq (Term.scale k s) (Term.scale k t)) (.eq s t)) := by
  apply iff_intro
  · let H := Original.Syntax.eq (Term.scale k s) (Term.scale k t)
    have he : Local PsCalculus.PsTheory [H] H := Local.here _
    have hd : Local PsCalculus.PsTheory [H] (orderCases s t) := .known (order_cases s t)
    have ha : Local PsCalculus.PsTheory [.eq s t,H] (.eq s t) := Local.here _
    have hb : Local PsCalculus.PsTheory [.disj (Original.less s t) (Original.less t s),H] (.eq s t) := by
      apply (Local.here (.disj (Original.less s t) (Original.less t s))).orElim
      · have hlt : Local PsCalculus.PsTheory [Original.less s t,.disj (Original.less s t) (Original.less t s),H]
            (Original.less (Term.scale k s) (Term.scale k t)) :=
          .mp (.known (scale_positive_mono k hk s t)) (Local.here _)
        have he' := (he.push (.disj (Original.less s t) (Original.less t s))).push (Original.less s t)
        have hi := Local.mp (.known (less_right_replacement (Term.scale k t) (Term.scale k s) (Term.scale k s))) he'.eqSymm
        have hs := Local.mp hi.iffForward hlt
        exact hs.explode (.known (not_less_self (Term.scale k s))) _
      · have hlt : Local PsCalculus.PsTheory [Original.less t s,.disj (Original.less s t) (Original.less t s),H]
            (Original.less (Term.scale k t) (Term.scale k s)) :=
          .mp (.known (scale_positive_mono k hk t s)) (Local.here _)
        have he' := (he.push (.disj (Original.less s t) (Original.less t s))).push (Original.less t s)
        have hi := Local.mp (.known (less_right_replacement (Term.scale k s) (Term.scale k t) (Term.scale k t))) he'
        have hs := Local.mp hi.iffForward hlt
        exact hs.explode (.known (not_less_self (Term.scale k t))) _
    exact (hd.orElim ha hb).deduct.close
  · exact (Local.scaleCongr (Local.here (.eq s t)) k).deduct.close

/-- Forward common-modulus scaling is valid even at scale zero. -/
theorem congruent_scale_forward {n : ℕ} (k N : ℕ) (s t : Term n) :
    Ps (.imp (Original.congruent N s t)
      (Original.congruent (k*N) (Term.scale k s) (Term.scale k t))) := by
  apply ex_mono
  simp only [Original.liftTerm,rename_scale]
  let a := Original.liftTerm s
  let b := Original.liftTerm t
  let w : Term (n+1) := .var 0
  have direction (r v : Term (n+1)) :
      Ps (.imp (.eq r (.add v (Term.scale N w)))
        (.eq (Term.scale k r) (.add (Term.scale k v) (Term.scale (k*N) w)))) := by
    have h : Local PsCalculus.PsTheory [.eq r (.add v (Term.scale N w))] (.eq r (.add v (Term.scale N w))) := Local.here _
    have hi := eq_trans (scale_sum v (Term.scale N w) k)
      (add_left_congr (scale_product w k N) (Term.scale k v))
    exact ((h.scaleCongr k).eqTrans (.known hi)).deduct.close
  exact or_mono (direction a b) (direction b a)

/-- Positive scaling gives the exact equivalence used in common-modulus normalization. -/
theorem congruent_scale_cancel {n : ℕ} (k : ℕ) (hk : 0 < k) (N : ℕ) (s t : Term n) :
    Ps (.iff (Original.congruent (k*N) (Term.scale k s) (Term.scale k t)) (Original.congruent N s t)) := by
  apply ex_congr
  simp only [Original.liftTerm,rename_scale]
  let a := Original.liftTerm s
  let b := Original.liftTerm t
  let w : Term (n+1) := .var 0
  have direction (r v : Term (n+1)) :
      Ps (.iff (.eq (Term.scale k r) (.add (Term.scale k v) (Term.scale (k*N) w)))
        (.eq r (.add v (Term.scale N w)))) := by
    have hi := eq_trans (scale_sum v (Term.scale N w) k)
      (add_left_congr (scale_product w k N) (Term.scale k v))
    exact iff_trans (equation_congr (PsCalculus.term_reflexivity _ _) (eq_symm hi))
      (scale_equation_cancel k hk r (.add v (Term.scale N w)))
  exact or_congr (direction a b) (direction b a)

/-- An order witness is also a unit-modulus congruence witness. -/
theorem less_implies_congruent_one {n : ℕ} (s t : Term n) :
    Ps (.imp (Original.less s t) (Original.congruent 1 s t)) := by
  apply exists_map (lessBody s t) (congrBody 1 s t) (.succ (.var 0))
  rw [lifted_congrBody_instance]
  let a := Original.liftTerm s
  let b := Original.liftTerm t
  let w : Term (n+1) := .succ (.var 0)
  have h : Local PsCalculus.PsTheory [lessBody s t] (.eq (.add a w) b) := Local.here _
  have he := h.eqSymm.eqTrans (.known (eq_symm (add_left_congr (scale_one w) a)))
  exact he.orRight.deduct.close

/-- Unit congruence is a Ps theorem at arbitrary finite scope. -/
theorem congruent_one {n : ℕ} (s t : Term n) : Ps (Original.congruent 1 s t) := by
  have h : Local PsCalculus.PsTheory [] (orderCases s t) := .known (order_cases s t)
  have ha : Local PsCalculus.PsTheory [.eq s t] (Original.congruent 1 s t) :=
    .mp (.known (equality_implies_congruent 1 s t)) (Local.here _)
  have hb : Local PsCalculus.PsTheory [.disj (Original.less s t) (Original.less t s)] (Original.congruent 1 s t) := by
    have hd : Local PsCalculus.PsTheory [.disj (Original.less s t) (Original.less t s)]
        (.disj (Original.less s t) (Original.less t s)) := Local.here _
    have hl : Local PsCalculus.PsTheory [Original.less s t,.disj (Original.less s t) (Original.less t s)]
        (Original.congruent 1 s t) := .mp (.known (less_implies_congruent_one s t)) (Local.here _)
    have hr : Local PsCalculus.PsTheory [Original.less t s,.disj (Original.less s t) (Original.less t s)]
        (Original.congruent 1 s t) :=
      (Local.mp (.known (less_implies_congruent_one t s)) (Local.here _)).congrSymm
    exact hd.orElim hl hr
  exact (h.orElim ha hb).close

theorem congruent_multiples {n : ℕ} (N : ℕ) (s t : Term n) :
    Ps (Original.congruent N (Term.scale N s) (Term.scale N t)) := by
  have h := PsCalculus.provable_mp (congruent_scale_forward N 1 s t) (congruent_one s t)
  simpa only [Nat.mul_one] using h

/-- Equal values after adding two (possibly different) multiples suffice. -/
theorem balanced_equation_congruent {n : ℕ} (N : ℕ) (s t u v : Term n) :
    Ps (.imp (.eq (.add s (Term.scale N u)) (.add t (Term.scale N v))) (Original.congruent N s t)) := by
  let H := Original.Syntax.eq (.add s (Term.scale N u)) (.add t (Term.scale N v))
  have h : Local PsCalculus.PsTheory [H] H := Local.here _
  have hm : Ps (Original.congruent N (.add t (Term.scale N u)) (.add t (Term.scale N v))) :=
    PsCalculus.provable_mp (iff_backward (congruent_add_left N t _ _)) (congruent_multiples N u v)
  have hc : Local PsCalculus.PsTheory [H] (Original.congruent N (.add t (Term.scale N u)) (.add s (Term.scale N u))) :=
    (Local.known hm).congrTransport (.known (PsCalculus.term_reflexivity _ _)) h.eqSymm
  have hi := Local.mp (.known (iff_forward (congruent_add_right N t s (Term.scale N u)))) hc
  exact hi.congrSymm.deduct.close

theorem add_rotate {n : ℕ} (s t u : Term n) :
    Ps (.eq (.add (.add s t) u) (.add (.add s u) t)) :=
  eq_trans (add_assoc s t u) (eq_trans (add_left_congr (add_comm t u) s) (eq_symm (add_assoc s u t)))

/-- All four signed-witness combinations, without an integer-valued witness. -/
theorem congruent_witness_chain {n : ℕ} (N : ℕ) (s t v u w : Term n) :
    Ps (.imp (congrAt N s t u) (.imp (congrAt N t v w) (Original.congruent N s v))) := by
  let A := congrAt N s t u
  let B := congrAt N t v w
  let E := Original.Syntax.eq s (.add t (Term.scale N u))
  let F := Original.Syntax.eq t (.add s (Term.scale N u))
  let G := Original.Syntax.eq t (.add v (Term.scale N w))
  let H := Original.Syntax.eq v (.add t (Term.scale N w))
  have ha : Local PsCalculus.PsTheory [B,A] A := (Local.here A).push B
  have hb : Local PsCalculus.PsTheory [B,A] B := Local.here B
  have forward : Local PsCalculus.PsTheory [E,B,A] (Original.congruent N s v) := by
    have he : Local PsCalculus.PsTheory [E,B,A] E := Local.here E
    have hg : Local PsCalculus.PsTheory [G,E,B,A] (Original.congruent N s v) := by
      have h : Local PsCalculus.PsTheory [G,E,B,A] G := Local.here G
      have hi := (he.push G).eqTrans (h.addRight (Term.scale N u))
      have hj := eq_trans (add_assoc v (Term.scale N w) (Term.scale N u))
        (add_left_congr (eq_symm (scale_sum w u N)) v)
      exact (hi.eqTrans (.known hj)).congrLeft N (.add w u)
    have hh : Local PsCalculus.PsTheory [H,E,B,A] (Original.congruent N s v) := by
      have h : Local PsCalculus.PsTheory [H,E,B,A] H := Local.here H
      have hi := ((he.push H).addRight (Term.scale N w)).eqTrans
        ((Local.known (add_rotate t (Term.scale N u) (Term.scale N w))).eqTrans (h.eqSymm.addRight (Term.scale N u)))
      exact .mp (.known (balanced_equation_congruent N s v w u)) hi
    exact (hb.push E).orElim hg hh
  have backward : Local PsCalculus.PsTheory [F,B,A] (Original.congruent N s v) := by
    have hf : Local PsCalculus.PsTheory [F,B,A] F := Local.here F
    have hg : Local PsCalculus.PsTheory [G,F,B,A] (Original.congruent N s v) := by
      have h : Local PsCalculus.PsTheory [G,F,B,A] G := Local.here G
      exact .mp (.known (balanced_equation_congruent N s v u w)) ((hf.push G).eqSymm.eqTrans h)
    have hh : Local PsCalculus.PsTheory [H,F,B,A] (Original.congruent N s v) := by
      have h : Local PsCalculus.PsTheory [H,F,B,A] H := Local.here H
      have hi := h.eqTrans ((hf.push H).addRight (Term.scale N w))
      have hj := eq_trans (add_assoc s (Term.scale N u) (Term.scale N w))
        (add_left_congr (eq_symm (scale_sum u w N)) s)
      exact (hi.eqTrans (.known hj)).congrRight N (.add u w)
    exact (hb.push F).orElim hg hh
  exact (ha.orElim forward backward).deduct.deduct.close

/-- Permutation of two temporary antecedents is purely propositional. -/
theorem exchange_implications {Γ : PsCalculus.Theory} {n : ℕ} {A B C : S n}
    (h : P Γ (.imp A (.imp B C))) : P Γ (.imp B (.imp A C)) := by
  have ha : Local Γ [A,B] A := Local.here A
  have hb : Local Γ [A,B] B := (Local.here B).push A
  exact (Local.mp (.mp (.known h) ha) hb).deduct.deduct.close

/-- Existential elimination in the second antecedent keeps the first independent. -/
theorem exists_elim_second {n : ℕ} (A C : S n) (B : S (n+1))
    (h : Ps (.imp (PsLogic.liftFormula A) (.imp B (PsLogic.liftFormula C)))) :
    Ps (.imp A (.imp (.ex B) C)) :=
  exchange_implications (exists_elim B (.imp A C) (exchange_implications h))

/-- Transitivity retains both explicit natural-number witness binders. -/
theorem congruent_transitivity {n : ℕ} (N : ℕ) (s t v : Term n) :
    Ps (.imp (Original.congruent N s t) (.imp (Original.congruent N t v) (Original.congruent N s v))) := by
  apply exists_elim (congrBody N s t) (.imp (Original.congruent N t v) (Original.congruent N s v))
  change Ps (.imp (congrBody N s t) (.imp (PsLogic.liftFormula (Original.congruent N t v))
    (PsLogic.liftFormula (Original.congruent N s v))))
  rw [lift_congruent,lift_congruent]
  apply exists_elim_second (congrBody N s t)
    (Original.congruent N (Original.liftTerm s) (Original.liftTerm v))
    (congrBody N (Original.liftTerm t) (Original.liftTerm v))
  simp only [PsLogic.liftFormula,congrBody,subst_congrAt,subst_congruent,substTerm_varRename,PsArithmetic.substTerm]
  exact congruent_witness_chain N (Original.liftTerm (Original.liftTerm s))
    (Original.liftTerm (Original.liftTerm t)) (Original.liftTerm (Original.liftTerm v)) (.var 1) (.var 0)

theorem Local.congrTrans {n : ℕ} {Δ : List (S n)} {N : ℕ} {s t u : Term n}
    (h : Local PsCalculus.PsTheory Δ (Original.congruent N s t))
    (j : Local PsCalculus.PsTheory Δ (Original.congruent N t u)) :
    Local PsCalculus.PsTheory Δ (Original.congruent N s u) :=
  .mp (.mp (.known (congruent_transitivity N s t u)) h) j

theorem congruent_trans {n : ℕ} {N : ℕ} {s t u : Term n}
    (h : Ps (Original.congruent N s t)) (j : Ps (Original.congruent N t u)) :
    Ps (Original.congruent N s u) :=
  (Local.congrTrans (.known h) (.known j) : Local PsCalculus.PsTheory [] _).close

/-- Equivalent terms may replace either side of a congruence predicate. -/
theorem congruent_left_transport {n : ℕ} (N : ℕ) (s t u : Term n) :
    Ps (.imp (Original.congruent N s t) (.iff (Original.congruent N s u) (Original.congruent N t u))) := by
  let H := Original.congruent N s t
  have h : Local PsCalculus.PsTheory [H] H := Local.here _
  have hf : Local PsCalculus.PsTheory [Original.congruent N s u,H] (Original.congruent N t u) :=
    (h.congrSymm.push _).congrTrans (Local.here _)
  have hb : Local PsCalculus.PsTheory [Original.congruent N t u,H] (Original.congruent N s u) :=
    (h.push _).congrTrans (Local.here _)
  exact (Local.iffIntro hf.deduct hb.deduct).deduct.close

theorem congruent_right_transport {n : ℕ} (N : ℕ) (s t u : Term n) :
    Ps (.imp (Original.congruent N s t) (.iff (Original.congruent N u s) (Original.congruent N u t))) := by
  let H := Original.congruent N s t
  have h : Local PsCalculus.PsTheory [H] H := Local.here _
  have hf : Local PsCalculus.PsTheory [Original.congruent N u s,H] (Original.congruent N u t) :=
    (Local.here _).congrTrans (h.push _)
  have hb : Local PsCalculus.PsTheory [Original.congruent N u t,H] (Original.congruent N u s) :=
    (Local.here _).congrTrans (h.congrSymm.push _)
  exact (Local.iffIntro hf.deduct hb.deduct).deduct.close

theorem congruent_add_multiple {n : ℕ} (N : ℕ) (s w : Term n) :
    Ps (Original.congruent N (.add s (Term.scale N w)) s) :=
  (Local.congrLeft N w (.known (PsCalculus.term_reflexivity _ _)) : Local PsCalculus.PsTheory [] _).close

theorem congruent_period_left {n : ℕ} (N : ℕ) (s t w : Term n) :
    Ps (.iff (Original.congruent N (.add s (Term.scale N w)) t) (Original.congruent N s t)) :=
  PsCalculus.provable_mp (congruent_left_transport N (.add s (Term.scale N w)) s t) (congruent_add_multiple N s w)

theorem congruent_period_right {n : ℕ} (N : ℕ) (s t w : Term n) :
    Ps (.iff (Original.congruent N s (.add t (Term.scale N w))) (Original.congruent N s t)) :=
  PsCalculus.provable_mp (congruent_right_transport N (.add t (Term.scale N w)) t s) (congruent_add_multiple N t w)

theorem congruent_addition {n : ℕ} (N : ℕ) (s t u v : Term n) :
    Ps (.imp (Original.congruent N s t) (.imp (Original.congruent N u v)
      (Original.congruent N (.add s u) (.add t v)))) := by
  let A := Original.congruent N s t
  let B := Original.congruent N u v
  have h : Local PsCalculus.PsTheory [B,A] A := (Local.here A).push B
  have j : Local PsCalculus.PsTheory [B,A] B := Local.here B
  have hx := Local.mp (.known (iff_backward (congruent_add_right N s t u))) h
  have hy := Local.mp (.known (iff_backward (congruent_add_left N t u v))) j
  exact (hx.congrTrans hy).deduct.deduct.close

/-- The complementary residual is repeated addition, never truncated term subtraction. -/
theorem complement_term {n : ℕ} (N : ℕ) (hN : 0 < N) (r : Term n) :
    Ps (.eq (.add r (Term.scale (N-1) r)) (Term.scale N r)) := by
  have he : N-1+1 = N := by omega
  have h := add_comm r (Term.scale (N-1) r)
  change Ps (.eq (.add r (Term.scale (N-1) r)) (Term.scale (N-1+1) r)) at h
  rw [he] at h
  exact h

/-- Textbook residual movement, as an internal Ps equivalence. -/
theorem congruent_move_residual {n : ℕ} (N : ℕ) (hN : 0 < N) (u r s : Term n) :
    Ps (.iff (Original.congruent N (.add u r) s)
      (Original.congruent N u (.add s (Term.scale (N-1) r)))) := by
  let c := Term.scale (N-1) r
  have he := eq_trans (add_assoc u r c) (add_left_congr (complement_term N hN r) u)
  exact iff_trans (iff_symm (congruent_add_right N (.add u r) s c))
    (iff_trans (congruent_left_congr N he (.add s c)) (congruent_period_left N u (.add s c) r))

/-- Numeral multiplication is proved by repeated numeral addition. -/
theorem scale_numeral (n k : ℕ) (m : ℕ) :
    Ps (.eq (Term.scale k (Term.numeral (n := n) m)) (Term.numeral (k*m))) := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul, Term.scale, Term.numeral]
    exact PsCalculus.term_reflexivity PsCalculus.PsTheory (Term.zero : Term n)
  | succ k ih =>
    have h := eq_trans (add_right_congr ih (Term.numeral m)) (numeral_add n (k*m) m)
    simpa only [Nat.succ_mul,Term.scale] using h

theorem modulus_numeral_congruent_zero (n N : ℕ) :
    Ps (Original.congruent N (Term.numeral (n := n) N) .zero) := by
  have h := congruent_multiples N (Term.numeral (n := n) 1) .zero
  have he := congruent_congr N (scale_numeral n N 1) (scale_zero n N)
  have hi := PsCalculus.provable_mp (iff_forward he) h
  simpa only [Nat.mul_one] using hi

theorem substTerm_numeral {n m : ℕ} (σ : Fin n → Term m) : (k : ℕ) →
    PsArithmetic.substTerm σ (Term.numeral k) = Term.numeral k
  | 0 => rfl
  | k+1 => by simp only [Term.numeral,PsArithmetic.substTerm,substTerm_numeral σ k]

theorem rename_numeral {n m : ℕ} (f : Fin n → Fin m) : (k : ℕ) →
    (Term.numeral (n := n) k).rename f = Term.numeral k
  | 0 => rfl
  | k+1 => by simp only [Term.numeral,Term.rename,rename_numeral f k]

/-- Ordered residue alternatives, expressed in the already audited positive DNF. -/
def residueDNF {n : ℕ} (N : ℕ) (hN : 0 < N) (s : Term n) : Yasuhara.DNF n :=
  (List.range N).map (fun m => [.cong N hN s (Term.numeral m)])

def residueFormula {n : ℕ} (N : ℕ) (hN : 0 < N) (s : Term n) : S n :=
  dnfFormula (residueDNF N hN s)

theorem subst_residueFormula {n m : ℕ} (σ : Fin n → Term m) (N : ℕ) (hN : 0 < N) (s : Term n) :
    PsArithmetic.subst σ (residueFormula N hN s) = residueFormula N hN (PsArithmetic.substTerm σ s) := by
  have h (xs : List ℕ) :
      PsArithmetic.subst σ (dnfFormula (xs.map (fun j => [Yasuhara.PositiveAtom.cong N hN s (Term.numeral j)]))) =
      dnfFormula (xs.map (fun j => [Yasuhara.PositiveAtom.cong N hN (PsArithmetic.substTerm σ s) (Term.numeral j)])) := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      simp only [List.map_cons,dnfFormula,clauseFormula,atomFormula,Yasuhara.PositiveAtom.toAtom,
        Original.expandAtom,PsArithmetic.subst,subst_congruent,substTerm_numeral,PsArithmetic.substTerm,ih]
  exact h (List.range N)

theorem Local.residueIntro {n : ℕ} {Δ : List (S n)} (N : ℕ) (hN : 0 < N) (s : Term n)
    (m : ℕ) (hm : m < N) (h : Local PsCalculus.PsTheory Δ (Original.congruent N s (Term.numeral m))) :
    Local PsCalculus.PsTheory Δ (residueFormula N hN s) := by
  apply Local.dnfIntro (List.mem_map.mpr ⟨m,List.mem_range.mpr hm,rfl⟩)
  exact h.andIntro (.known (PsCalculus.term_reflexivity _ .zero))

/-- Successor rotates the last residue back to zero using an explicit modulus witness. -/
theorem residue_successor {n : ℕ} (N : ℕ) (hN : 0 < N) (s : Term n) :
    Ps (.imp (residueFormula N hN s) (residueFormula N hN (.succ s))) := by
  have hd : Local PsCalculus.PsTheory [residueFormula N hN s] (residueFormula N hN s) := Local.here _
  apply Local.close
  apply Local.deduct
  apply hd.dnfCases
  intro c hc
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hc
  have hm' : m < N := List.mem_range.mp hm
  have h : Local PsCalculus.PsTheory [clauseFormula [Yasuhara.PositiveAtom.cong N hN s (Term.numeral m)],residueFormula N hN s]
      (Original.congruent N s (Term.numeral m)) := (Local.here _).andLeft
  have hs := Local.mp (.known (iff_backward (congruent_successors N s (Term.numeral m)))) h
  by_cases he : m+1 < N
  · exact Local.residueIntro N hN (.succ s) (m+1) he hs
  · have hlast : m+1 = N := by omega
    have hz : Ps (Original.congruent N (.succ (Term.numeral (n := n) m)) .zero) := by
      change Ps (Original.congruent N (Term.numeral (m+1)) .zero)
      rw [hlast]
      exact modulus_numeral_congruent_zero n N
    exact Local.residueIntro N hN (.succ s) 0 hN (hs.congrTrans (.known hz))

/-- Induction proves existence of a bounded residue for every open term. -/
theorem congruent_residue_cover {n : ℕ} (N : ℕ) (hN : 0 < N) (s : Term n) :
    Ps (residueFormula N hN s) := by
  let A : S (n+1) := residueFormula N hN (.var 0)
  have hb : Ps (PsArithmetic.instantiate A .zero) := by
    change Ps (PsArithmetic.subst (Fin.cases .zero Term.var) (residueFormula N hN (.var 0)))
    rw [subst_residueFormula]
    exact (Local.residueIntro N hN (.zero : Term n) 0 hN (.known (congruent_refl N .zero)) :
      Local PsCalculus.PsTheory [] _).close
  have hs : Ps (.imp A (PsArithmetic.successorInstance A)) := by
    simpa only [A,PsArithmetic.successorInstance,PsArithmetic.subst,subst_residueFormula,PsArithmetic.substTerm,Fin.cases_zero]
      using residue_successor N hN (.var (0 : Fin (n+1)))
  have hi := PsCalculus.provable_instantiation A s (induction_rule A hb hs)
  simpa only [A,PsArithmetic.instantiate,subst_residueFormula,PsArithmetic.substTerm,Fin.cases_zero] using hi

/-- Exact ordered common-residue splitting, including the original clause padding. -/
theorem congruent_split_residues {n : ℕ} (N : ℕ) (hN : 0 < N) (u t : Term n) :
    Ps (.iff (Original.congruent N u t)
      (dnfFormula ((List.range N).map (fun m =>
        [Yasuhara.PositiveAtom.cong N hN t (Term.numeral m), .cong N hN u (Term.numeral m)])))) := by
  let d : Yasuhara.DNF n := (List.range N).map (fun m =>
    [Yasuhara.PositiveAtom.cong N hN t (Term.numeral m), .cong N hN u (Term.numeral m)])
  apply iff_intro
  · have h : Local PsCalculus.PsTheory [Original.congruent N u t] (Original.congruent N u t) := Local.here _
    have hd : Local PsCalculus.PsTheory [Original.congruent N u t] (residueFormula N hN t) :=
      .known (congruent_residue_cover N hN t)
    apply Local.close
    apply Local.deduct
    apply hd.dnfCases
    intro c hc
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hc
    have ht : Local PsCalculus.PsTheory
        [clauseFormula [Yasuhara.PositiveAtom.cong N hN t (Term.numeral m)],Original.congruent N u t]
        (Original.congruent N t (Term.numeral m)) := (Local.here _).andLeft
    have hu := (h.push _).congrTrans ht
    apply Local.dnfIntro (List.mem_map.mpr ⟨m,hm,rfl⟩)
    exact ht.andIntro (hu.andIntro (.known (PsCalculus.term_reflexivity _ .zero)))
  · have hd : Local PsCalculus.PsTheory [dnfFormula d] (dnfFormula d) := Local.here _
    apply Local.close
    apply Local.deduct
    apply hd.dnfCases
    intro c hc
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hc
    have h : Local PsCalculus.PsTheory
        [clauseFormula [Yasuhara.PositiveAtom.cong N hN t (Term.numeral m),.cong N hN u (Term.numeral m)],dnfFormula d]
        (clauseFormula [Yasuhara.PositiveAtom.cong N hN t (Term.numeral m),.cong N hN u (Term.numeral m)]) := Local.here _
    exact h.andRight.andLeft.congrTrans h.andLeft.congrSymm

/-- Actual Step 2 finite residue expansion, not a replacement DNF implementation. -/
theorem step2_split_congruence {n : ℕ} (k : ℕ) (hk : 0 < k) (N : ℕ) (hN : 0 < N) (t : Term n) :
    Ps (.iff (Original.congruent N (Term.scale k (.var 0)) (Yasuhara.Step2.lift t))
      (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step2.splitCongruence k hk N hN t)))) := by
  simpa only [Yasuhara.Step2.render,Yasuhara.Step2.splitCongruence,List.map_map,List.map_cons,List.map_nil,
    Function.comp_def,Yasuhara.Step2.NormalAtom.render,Yasuhara.Step2.lift,rename_numeral] using congruent_split_residues N hN
      (Term.scale k (.var (0 : Fin (n+1)))) (Yasuhara.Step2.lift t)

theorem step2_dependent_congruence {n : ℕ} (k : ℕ) (hk : 0 < k) (N : ℕ) (hN : 0 < N) (r s : Term n) :
    Ps (.iff (Original.congruent N (Yasuhara.Step2.weighted k r) (Yasuhara.Step2.lift s))
      (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step2.dependentCongruence k hk N hN r s)))) := by
  have h := congruent_move_residual N hN (Term.scale k (.var (0 : Fin (n+1))))
    (Yasuhara.Step2.lift r) (Yasuhara.Step2.lift s)
  have hi := step2_split_congruence k hk N hN (.add s (Term.scale (N-1) r))
  simp only [Yasuhara.Step2.lift,Term.rename,rename_scale] at hi
  exact iff_trans h hi

/-- Cancellation in all three coefficient cases, followed by the exact residue list. -/
theorem linear_congruence {n : ℕ} (N : ℕ) (hN : 0 < N) (a b : Paper.Linear n) :
    Ps (.iff (Original.congruent N (Yasuhara.Step2.weighted a.coefficient a.rest)
      (Yasuhara.Step2.weighted b.coefficient b.rest))
      (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step2.congruence N hN a b)))) := by
  unfold Yasuhara.Step2.congruence
  split
  · rename_i he
    have hi := congruent_add_left N (Term.scale b.coefficient (.var (0 : Fin (n+1))))
      (Yasuhara.Step2.lift a.rest) (Yasuhara.Step2.lift b.rest)
    rw [he]
    exact iff_trans hi (iff_symm (dnf_single_atom PsCalculus.PsTheory
      (.cong N hN (Yasuhara.Step2.lift a.rest) (Yasuhara.Step2.lift b.rest))))
  · split
    · rename_i hlt
      exact iff_trans (congruent_left_congr N
        (weighted_split a.coefficient b.coefficient a.rest (Nat.le_of_lt hlt)) _)
        (iff_trans (congruent_add_left N _ _ _) (step2_dependent_congruence _ _ N hN a.rest b.rest))
    · rename_i hnot
      have hle : a.coefficient ≤ b.coefficient := by omega
      exact iff_trans (congruent_symmetry N _ _)
        (iff_trans (congruent_left_congr N (weighted_split b.coefficient a.coefficient b.rest hle) _)
          (iff_trans (congruent_add_left N _ _ _) (step2_dependent_congruence _ _ N hN b.rest a.rest)))

/-- Complete existing Step 2 congruence atom processing. -/
theorem step2_congruence {n : ℕ} (N : ℕ) (hN : 0 < N) (s t : Term (n+1)) :
    Ps (.iff (Original.congruent N s t)
      (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step2.congruence N hN
        (Yasuhara.Step2.collect s) (Yasuhara.Step2.collect t))))) :=
  iff_trans (congruent_congr N (collect_reconstruct s) (collect_reconstruct t)) (linear_congruence N hN _ _)

theorem step2_atom_derivation {n : ℕ} (a : Yasuhara.PositiveAtom (n+1)) :
    Ps (.iff (atomFormula a) (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step2.atom a)))) := by
  cases a with
  | lt s t =>
    exact iff_trans (step2_order s t)
      (iff_symm (dnf_single_atom PsCalculus.PsTheory (Yasuhara.Step2.less (Yasuhara.Step2.collect s)
        (Yasuhara.Step2.collect t)).render))
  | cong N hN s t => exact step2_congruence N hN s t

/-- Rendering commutes exactly with the ordered Cartesian product of clauses. -/
theorem step2_render_distribute {n : ℕ} (d e : Yasuhara.Step2.DNF n) :
    Yasuhara.Step2.render (Yasuhara.Step2.distribute d e) =
      Yasuhara.distribute (Yasuhara.Step2.render d) (Yasuhara.Step2.render e) := by
  simp only [Yasuhara.Step2.render,Yasuhara.Step2.distribute,Yasuhara.distribute,
    List.map_flatMap,List.flatMap_map,List.map_map,List.map_append,Function.comp_def]

theorem step2_render_append {n : ℕ} (d e : Yasuhara.Step2.DNF n) :
    Yasuhara.Step2.render (d ++ e) = Yasuhara.Step2.render d ++ Yasuhara.Step2.render e :=
  by simp only [Yasuhara.Step2.render,List.map_append]

theorem step2_clause_derivation {n : ℕ} (c : Yasuhara.Clause (n+1)) :
    Ps (.iff (clauseFormula c) (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step2.clause c)))) := by
  induction c with
  | nil => exact iff_symm (dnf_top PsCalculus.PsTheory (n+1))
  | cons a c ih =>
    rw [Yasuhara.Step2.clause,step2_render_distribute]
    exact iff_trans (and_congr (step2_atom_derivation a) ih) (iff_symm (dnf_distribute PsCalculus.PsTheory _ _))

/-- Full Step 2: every input positive DNF, with exact order and duplicates. -/
theorem step2_derivation {n : ℕ} (d : Yasuhara.DNF (n+1)) :
    Ps (.iff (dnfFormula d) (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step2.step2 d)))) := by
  induction d with
  | nil => exact iff_refl PsCalculus.PsTheory _
  | cons c d ih =>
    change Ps (.iff (.disj (clauseFormula c) (dnfFormula d))
      (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step2.clause c ++ Yasuhara.Step2.step2 d))))
    rw [step2_render_append]
    exact iff_trans (or_congr (step2_clause_derivation c) ih) (iff_symm (dnf_append PsCalculus.PsTheory _ _))

/-- Existential replacement uses the same input and output scopes as the algorithm. -/
theorem step2_exists_derivation {n : ℕ} (d : Yasuhara.DNF (n+1)) :
    Ps (.iff (.ex (dnfFormula d)) (.ex (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step2.step2 d))))) :=
  ex_congr (step2_derivation d)

theorem step2_context_derivation {m n : ℕ} (c : Context m (n+1)) (d : Yasuhara.DNF (n+1)) :
    Ps (.iff (Original.expand (c.plug (Yasuhara.Step9.render d)))
      (Original.expand (c.plug (Yasuhara.Step9.render (Yasuhara.Step2.render (Yasuhara.Step2.step2 d)))))) := by
  apply context_congr
  rw [← dnfFormula_render,← dnfFormula_render]
  exact step2_derivation d

theorem step2_derivation_certificate {n : ℕ} (d : Yasuhara.DNF (n+1)) :
    ∃ c : PsCertificates.Certificate (n+1), PsCertificates.verify
      (.iff (dnfFormula d) (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step2.step2 d)))) c = true :=
  certificate_of_derivation (step2_derivation d)

theorem step2_exists_certificate {n : ℕ} (d : Yasuhara.DNF (n+1)) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify
      (.iff (.ex (dnfFormula d)) (.ex (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step2.step2 d))))) c = true :=
  certificate_of_derivation (step2_exists_derivation d)

theorem congruent_move_residual_context {m n : ℕ} (c : Context m n)
    (N : ℕ) (hN : 0 < N) (u r s : Term n) :
    Ps (.iff (Original.expand (c.plug (.atom (.cong N hN (.add u r) s))))
      (Original.expand (c.plug (.atom (.cong N hN u (.add s (Term.scale (N-1) r))))))) :=
  context_congr c _ _ (congruent_move_residual N hN u r s)

theorem congruent_scale_certificate {n : ℕ} (k : ℕ) (hk : 0 < k) (N : ℕ) (s t : Term n) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify
      (.iff (Original.congruent (k*N) (Term.scale k s) (Term.scale k t)) (Original.congruent N s t)) c = true :=
  certificate_of_derivation (congruent_scale_cancel k hk N s t)

/-- The output of the preceding order-fragment Step 1 proof may now enter full Step 2. -/
theorem steps12_orderOnly_derivation {n : ℕ} (q : QF (n+1)) (hq : OrderOnly q) :
    Ps (.iff (Original.expand (ComputabilityFoundation.qfToCore q))
      (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step2.step2 (Yasuhara.step1 q))))) :=
  iff_trans (step1_orderOnly q hq) (step2_derivation (Yasuhara.step1 q))

/-- Regression: scope zero after existential elimination still carries a Ps certificate. -/
theorem step2_scope_zero_certificate (d : Yasuhara.DNF 1) :
    ∃ c : PsCertificates.Certificate 0, PsCertificates.verify
      (.iff (.ex (dnfFormula d)) (.ex (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step2.step2 d))))) c = true :=
  step2_exists_certificate d

/-- Modulus one includes every open term and its complete ordered residue cover. -/
theorem modulus_one_residue_cover {n : ℕ} (s : Term n) : Ps (residueFormula 1 (by decide) s) :=
  congruent_residue_cover 1 (by decide) s

theorem zero_modulus_negation {n : ℕ} (s t : Term n) :
    Ps (.iff (.neg (Original.congruent 0 s t)) (.neg (.eq s t))) := neg_congr (congruent_zero s t)

/-- Common scaling is not cancelled when the multiplier is zero. -/
theorem zero_scale_congruence {n : ℕ} (N : ℕ) (s t : Term n) :
    Ps (Original.congruent (0*N) (Term.scale 0 s) (Term.scale 0 t)) := by
  simpa only [Nat.zero_mul,Term.scale] using congruent_refl 0 (Term.zero : Term n)

/-- A concrete cyclic residual uses the same coefficient N-1 as Step 2. -/
theorem modulus_three_residual {n : ℕ} (u r s : Term n) :
    Ps (.iff (Original.congruent 3 (.add u r) s) (Original.congruent 3 u (.add s (Term.scale 2 r)))) :=
  congruent_move_residual 3 (by decide) u r s

end PsDerivations
end YuTong.Presburger
