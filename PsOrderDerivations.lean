module

public import PsDerivations

/-!
Syntactic Ps proofs for additive normalization and strict-order processing.
The original strict-order abbreviation is retained, including its witness binder.
No semantic truth-to-proof oracle or completeness theorem is used.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger
namespace PsDerivations

/-- Equality of both sides transports an equation inside the original calculus. -/
theorem equation_congr {n : ℕ} {s t u v : Term n}
    (hs : Ps (.eq s t)) (hu : Ps (.eq u v)) : Ps (.iff (.eq s u) (.eq t v)) := by
  apply iff_intro
  · have h : Local PsCalculus.PsTheory [.eq s u] (.eq s u) := Local.here _
    exact (((Local.known (eq_symm hs)).eqTrans h).eqTrans (.known hu)).deduct.close
  · have h : Local PsCalculus.PsTheory [.eq t v] (.eq t v) := Local.here _
    exact (((Local.known hs).eqTrans h).eqTrans (.known (eq_symm hu))).deduct.close

theorem Local.addLeft {n : ℕ} {Δ : List (S n)} {s t : Term n}
    (h : Local PsCalculus.PsTheory Δ (.eq s t)) (u : Term n) :
    Local PsCalculus.PsTheory Δ (.eq (.add u s) (.add u t)) := by
  have hi := Local.mp (.known (term_context_congr PsCalculus.PsTheory
    (.add (u.rename Fin.succ) (.var 0)) s t)) h
  change Local _ Δ (.eq (.add (termInstance (u.rename Fin.succ) s) s)
    (.add (termInstance (u.rename Fin.succ) t) t)) at hi
  simpa only [termInstance_lift] using hi

theorem Local.addRight {n : ℕ} {Δ : List (S n)} {s t : Term n}
    (h : Local PsCalculus.PsTheory Δ (.eq s t)) (u : Term n) :
    Local PsCalculus.PsTheory Δ (.eq (.add s u) (.add t u)) := by
  have hi := Local.mp (.known (term_context_congr PsCalculus.PsTheory
    (.add (.var 0) (u.rename Fin.succ)) s t)) h
  change Local _ Δ (.eq (.add s (termInstance (u.rename Fin.succ) s))
    (.add t (termInstance (u.rename Fin.succ) t))) at hi
  simpa only [termInstance_lift] using hi

theorem addition_equation_cancel_left {n : ℕ} (u s t : Term n) :
    Ps (.iff (.eq (.add u s) (.add u t)) (.eq s t)) :=
  iff_intro (add_cancel_left s t u) ((Local.here (.eq s t)).addLeft u).deduct.close

theorem addition_equation_cancel_right {n : ℕ} (s t u : Term n) :
    Ps (.iff (.eq (.add s u) (.add t u)) (.eq s t)) :=
  iff_intro (add_cancel_right s t u) ((Local.here (.eq s t)).addRight u).deduct.close

theorem successor_equation_cancel {n : ℕ} (s t : Term n) :
    Ps (.iff (.eq (.succ s) (.succ t)) (.eq s t)) :=
  iff_intro (PsOpenAxioms.p2_terms_provable s t) (PsOpenAxioms.p1_terms_provable s t)

/-- A four-term rearrangement, built only from associativity and commutativity. -/
theorem add_shuffle {n : ℕ} (s t u v : Term n) :
    Ps (.eq (.add (.add s t) (.add u v)) (.add (.add s u) (.add t v))) := by
  have h₁ := add_assoc s t (.add u v)
  have h₂ := eq_trans h₁ (add_left_congr (eq_symm (add_assoc t u v)) s)
  have h₃ := eq_trans h₂ (add_left_congr (add_right_congr (add_comm t u) v) s)
  have h₄ := eq_trans h₃ (add_left_congr (add_assoc u t v) s)
  exact eq_trans h₄ (eq_symm (add_assoc s u (.add t v)))

theorem scale_congr {n : ℕ} {s t : Term n} (h : Ps (.eq s t)) :
    (k : ℕ) → Ps (.eq (Term.scale k s) (Term.scale k t))
  | 0 => PsCalculus.term_reflexivity _ _
  | k+1 => add_congr (scale_congr h k) h

theorem scale_one {n : ℕ} (t : Term n) : Ps (.eq (Term.scale 1 t) t) := zero_add t

theorem scale_zero (n : ℕ) : (k : ℕ) → Ps (.eq (Term.scale k (.zero : Term n)) .zero)
  | 0 => PsCalculus.term_reflexivity _ _
  | k+1 => eq_trans (add_right_congr (scale_zero n k) .zero) (PsOpenAxioms.p4_term_provable .zero)

theorem scale_add {n : ℕ} (t : Term n) (k : ℕ) : (m : ℕ) →
    Ps (.eq (Term.scale (k+m) t) (.add (Term.scale k t) (Term.scale m t)))
  | 0 => eq_symm (PsOpenAxioms.p4_term_provable _)
  | m+1 => eq_trans (add_right_congr (scale_add t k m) t) (add_assoc _ _ _)

theorem scale_difference {n : ℕ} (t : Term n) (k m : ℕ) (h : m ≤ k) :
    Ps (.eq (Term.scale k t) (.add (Term.scale m t) (Term.scale (k-m) t))) := by
  have hi := scale_add t m (k-m)
  have he : m + (k-m) = k := by omega
  rw [he] at hi
  exact hi

/-- Substitution commutes with lifting a parameter term beneath a binder. -/
theorem substTerm_lift {n m : ℕ} (σ : Fin n → Term m) (t : Term n) :
    PsArithmetic.substTerm (PsArithmetic.liftSubst σ) (Original.liftTerm t) =
      Original.liftTerm (PsArithmetic.substTerm σ t) := by
  induction t <;> simp_all [Original.liftTerm,Term.rename,PsArithmetic.substTerm,PsArithmetic.liftSubst]

theorem subst_less {n m : ℕ} (σ : Fin n → Term m) (s t : Term n) :
    PsArithmetic.subst σ (Original.less s t) =
      Original.less (PsArithmetic.substTerm σ s) (PsArithmetic.substTerm σ t) := by
  change Original.Syntax.ex (.eq
    (.add (PsArithmetic.substTerm (PsArithmetic.liftSubst σ) (Original.liftTerm s)) (.succ (.var 0)))
    (PsArithmetic.substTerm (PsArithmetic.liftSubst σ) (Original.liftTerm t))) = _
  simp only [substTerm_lift,Original.less]

theorem instantiate_less_left {n : ℕ} (s t : Term n) :
    PsArithmetic.instantiate (Original.less (.var 0) (Original.liftTerm t)) s = Original.less s t := by
  unfold PsArithmetic.instantiate
  rw [subst_less]
  change Original.less s (termInstance (t.rename Fin.succ) s) = _
  rw [termInstance_lift]

theorem instantiate_less_right {n : ℕ} (s t : Term n) :
    PsArithmetic.instantiate (Original.less (Original.liftTerm s) (.var 0)) t = Original.less s t := by
  unfold PsArithmetic.instantiate
  rw [subst_less]
  change Original.less (termInstance (s.rename Fin.succ) t) t = _
  rw [termInstance_lift]

theorem less_left_congr {n : ℕ} {s t : Term n} (h : Ps (.eq s t)) (u : Term n) :
    Ps (.iff (Original.less s u) (Original.less t u)) := by
  have hi := PsCalculus.provable_mp (equality_replace PsCalculus.PsTheory
    (Original.less (.var 0) (Original.liftTerm u)) s t) h
  rw [instantiate_less_left,instantiate_less_left] at hi
  exact hi

theorem less_right_congr {n : ℕ} {s t : Term n} (h : Ps (.eq s t)) (u : Term n) :
    Ps (.iff (Original.less u s) (Original.less u t)) := by
  have hi := PsCalculus.provable_mp (equality_replace PsCalculus.PsTheory
    (Original.less (Original.liftTerm u) (.var 0)) s t) h
  rw [instantiate_less_right,instantiate_less_right] at hi
  exact hi

theorem less_congr {n : ℕ} {s t u v : Term n} (h : Ps (.eq s t)) (j : Ps (.eq u v)) :
    Ps (.iff (Original.less s u) (Original.less t v)) :=
  iff_trans (less_left_congr h u) (less_right_congr j t)

/-- The exact witness body of the original strict-order abbreviation. -/
def lessBody {n : ℕ} (s t : Term n) : S (n+1) :=
  .eq (.add (Original.liftTerm s) (.succ (.var 0))) (Original.liftTerm t)

theorem lessBody_instantiate {n : ℕ} (s t w : Term n) :
    PsArithmetic.instantiate (lessBody s t) w = .eq (.add s (.succ w)) t := by
  change Original.Syntax.eq (.add (termInstance (s.rename Fin.succ) w) (.succ w))
    (termInstance (t.rename Fin.succ) w) = _
  rw [termInstance_lift,termInstance_lift]

theorem less_of_witness {n : ℕ} (s t w : Term n) (h : Ps (.eq (.add s (.succ w)) t)) :
    Ps (Original.less s t) := by
  have hi := exists_intro PsCalculus.PsTheory (lessBody s t) w
  rw [lessBody_instantiate] at hi
  exact PsCalculus.provable_mp hi h

theorem less_successor {n : ℕ} (s : Term n) : Ps (Original.less s (.succ s)) :=
  less_of_witness s (.succ s) .zero
    (eq_trans (PsOpenAxioms.p5_terms_provable s .zero) (succ_congr (PsOpenAxioms.p4_term_provable s)))

theorem zero_less_successor {n : ℕ} (t : Term n) : Ps (Original.less .zero (.succ t)) :=
  less_of_witness .zero (.succ t) t (zero_add (.succ t))

/-- Negating an existential follows from a complete proof of the negated body. -/
theorem not_exists_of_body {n : ℕ} (A : S (n+1)) (h : Ps (.neg A)) : Ps (.neg (.ex A)) := by
  have hall := PsCalculus.provable_ug h
  have hd : Ps (.neg (.neg (.all (.neg A)))) :=
    PsCalculus.provable_mp (iff_backward (double_negation PsCalculus.PsTheory (.all (.neg A)))) hall
  exact hd

theorem not_less_zero {n : ℕ} (s : Term n) : Ps (.neg (Original.less s .zero)) := by
  apply not_exists_of_body (lessBody s .zero)
  let r := Original.liftTerm s
  have h : Local PsCalculus.PsTheory [lessBody s .zero] (.eq (.add r (.succ (.var 0))) .zero) := Local.here _
  have he := (Local.known (eq_symm (PsOpenAxioms.p5_terms_provable r (.var 0)))).eqTrans h
  exact (Local.negIntro he (.known (PsOpenAxioms.p3_term_provable (.add r (.var 0))))).close

theorem not_less_self {n : ℕ} (s : Term n) : Ps (.neg (Original.less s s)) := by
  apply not_exists_of_body (lessBody s s)
  let r := Original.liftTerm s
  have h : Local PsCalculus.PsTheory [lessBody s s] (.eq (.add r (.succ (.var 0))) r) := Local.here _
  have he := h.eqTrans (.known (eq_symm (PsOpenAxioms.p4_term_provable r)))
  have hz := Local.mp (.known (add_cancel_left (.succ (.var 0)) .zero r)) he
  exact (Local.negIntro hz (.known (PsOpenAxioms.p3_term_provable (.var 0)))).close

theorem less_add_left {n : ℕ} (u s t : Term n) :
    Ps (.iff (Original.less (.add u s) (.add u t)) (Original.less s t)) := by
  apply ex_congr
  let a := Original.liftTerm u
  let b := Original.liftTerm s
  let c := Original.liftTerm t
  have he := equation_congr (add_assoc a b (.succ (.var 0)))
    (PsCalculus.term_reflexivity PsCalculus.PsTheory (.add a c))
  exact iff_trans he (addition_equation_cancel_left a (.add b (.succ (.var 0))) c)

theorem less_add_right {n : ℕ} (s t u : Term n) :
    Ps (.iff (Original.less (.add s u) (.add t u)) (Original.less s t)) :=
  iff_trans (less_congr (add_comm s u) (add_comm t u)) (less_add_left u s t)

theorem less_successor_successor {n : ℕ} (s t : Term n) :
    Ps (.iff (Original.less (.succ s) (.succ t)) (Original.less s t)) := by
  apply ex_congr
  let a := Original.liftTerm s
  let b := Original.liftTerm t
  have he := equation_congr (succ_add a (.succ (.var 0)))
    (PsCalculus.term_reflexivity PsCalculus.PsTheory (.succ b))
  exact iff_trans he (successor_equation_cancel (.add a (.succ (.var 0))) b)

/-- Structural term collection, proving equality to the exact Step 2 term. -/
theorem collect_reconstruct {n : ℕ} (t : Term (n+1)) :
    Ps (.eq t (Yasuhara.Step2.weighted (Yasuhara.Step2.collect t).coefficient
      (Yasuhara.Step2.collect t).rest)) := by
  induction t with
  | zero => exact eq_symm (PsOpenAxioms.p4_term_provable .zero)
  | var i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact eq_symm (eq_trans (PsOpenAxioms.p4_term_provable (.add .zero (.var 0))) (zero_add (.var 0)))
    · exact eq_symm (zero_add (.var j.succ))
  | succ t ih =>
    exact eq_trans (succ_congr ih) (eq_symm (PsOpenAxioms.p5_terms_provable
      (Term.scale (Yasuhara.Step2.collect t).coefficient (.var 0))
      (Yasuhara.Step2.lift (Yasuhara.Step2.collect t).rest)))
  | add s t hs ht =>
    let a := Yasuhara.Step2.collect s
    let b := Yasuhara.Step2.collect t
    let x : Term (n+1) := .var 0
    let r := Yasuhara.Step2.lift a.rest
    let v := Yasuhara.Step2.lift b.rest
    have h₁ := eq_symm (add_shuffle (Term.scale a.coefficient x) (Term.scale b.coefficient x) r v)
    have h₂ := add_right_congr (eq_symm (scale_add x a.coefficient b.coefficient)) (.add r v)
    exact eq_trans (add_congr hs ht) (eq_trans h₁ h₂)

/-- Split a known numeric coefficient while keeping the exact residual syntax. -/
theorem weighted_split {n : ℕ} (k m : ℕ) (r : Term n) (h : m ≤ k) :
    Ps (.eq (Yasuhara.Step2.weighted k r)
      (.add (Term.scale m (.var 0)) (Yasuhara.Step2.weighted (k-m) r))) :=
  eq_trans (add_right_congr (scale_difference (.var 0) k m h) (Yasuhara.Step2.lift r))
    (add_assoc _ _ _)

/-- Every branch of the actual Step 2 strict-order cancellation function. -/
theorem linear_less {n : ℕ} (a b : Paper.Linear n) :
    Ps (.iff
      (Original.less (Yasuhara.Step2.weighted a.coefficient a.rest) (Yasuhara.Step2.weighted b.coefficient b.rest))
      (atomFormula (Yasuhara.Step2.less a b).render)) := by
  unfold Yasuhara.Step2.less
  split
  · rename_i he
    change Ps (.iff (Original.less _ _) (Original.less (Yasuhara.Step2.lift a.rest) (Yasuhara.Step2.lift b.rest)))
    rw [he]
    exact less_add_left _ _ _
  · split
    · rename_i hlt
      change Ps (.iff (Original.less _ _) (Original.less (Yasuhara.Step2.weighted (a.coefficient-b.coefficient) a.rest)
        (Yasuhara.Step2.lift b.rest)))
      exact iff_trans (less_left_congr (weighted_split a.coefficient b.coefficient a.rest (Nat.le_of_lt hlt)) _)
        (less_add_left _ _ _)
    · rename_i hnot
      have hle : a.coefficient ≤ b.coefficient := by omega
      change Ps (.iff (Original.less _ _) (Original.less (Yasuhara.Step2.lift a.rest)
        (Yasuhara.Step2.weighted (b.coefficient-a.coefficient) b.rest)))
      exact iff_trans (less_right_congr (weighted_split b.coefficient a.coefficient b.rest hle) _)
        (less_add_left _ _ _)

/-- Exact strict-order atom processing by the existing Step 2 implementation. -/
theorem step2_order {n : ℕ} (s t : Term (n+1)) :
    Ps (.iff (Original.less s t)
      (atomFormula (Yasuhara.Step2.less (Yasuhara.Step2.collect s) (Yasuhara.Step2.collect t)).render)) :=
  iff_trans (less_congr (collect_reconstruct s) (collect_reconstruct t)) (linear_less _ _)

theorem step2_order_exists {n : ℕ} (s t : Term (n+1)) :
    Ps (.iff (.ex (Original.less s t))
      (.ex (atomFormula (Yasuhara.Step2.less (Yasuhara.Step2.collect s) (Yasuhara.Step2.collect t)).render))) :=
  ex_congr (step2_order s t)

theorem step2_order_certificate {n : ℕ} (s t : Term (n+1)) :
    ∃ c : PsCertificates.Certificate (n+1), PsCertificates.verify
      (.iff (Original.less s t)
        (atomFormula (Yasuhara.Step2.less (Yasuhara.Step2.collect s) (Yasuhara.Step2.collect t)).render)) c = true :=
  certificate_of_derivation (step2_order s t)

/-- Context replacement includes both the eliminated binder and outer binders. -/
theorem step2_order_context {m n : ℕ} (c : Context m (n+1)) (s t : Term (n+1)) :
    Ps (.iff (Original.expand (c.plug (.atom (.lt s t))))
      (Original.expand (c.plug (.atom (Yasuhara.Step2.less (Yasuhara.Step2.collect s)
        (Yasuhara.Step2.collect t)).render.toAtom)))) :=
  context_congr c _ _ (step2_order s t)

/-- A variable-valued substitution is exactly the existing term renamer. -/
theorem substTerm_varRename {n m : ℕ} (f : Fin n → Fin m) (t : Term n) :
    PsArithmetic.substTerm (fun i => Term.var (f i)) t = t.rename f := by
  induction t <;> simp_all [PsArithmetic.substTerm,Term.rename]

theorem lift_less {n : ℕ} (s t : Term n) :
    PsLogic.liftFormula (Original.less s t) = Original.less (Original.liftTerm s) (Original.liftTerm t) := by
  unfold PsLogic.liftFormula
  simp only [subst_less,substTerm_varRename,Original.liftTerm]

theorem less_left_replacement {n : ℕ} (s t u : Term n) :
    Ps (.imp (.eq s t) (.iff (Original.less s u) (Original.less t u))) := by
  have hi := equality_replace PsCalculus.PsTheory (Original.less (.var 0) (Original.liftTerm u)) s t
  rw [instantiate_less_left,instantiate_less_left] at hi
  exact hi

theorem less_right_replacement {n : ℕ} (s t u : Term n) :
    Ps (.imp (.eq s t) (.iff (Original.less u s) (Original.less u t))) := by
  have hi := equality_replace PsCalculus.PsTheory (Original.less (Original.liftTerm u) (.var 0)) s t
  rw [instantiate_less_right,instantiate_less_right] at hi
  exact hi

/-- Explicit witness transformation beneath one existential binder. -/
theorem exists_map {n : ℕ} (A B : S (n+1)) (w : Term (n+1))
    (h : Ps (.imp A (PsArithmetic.instantiate
      (PsArithmetic.subst (PsArithmetic.liftSubst (fun i : Fin n => Term.var i.succ)) B) w))) :
    Ps (.imp (.ex A) (.ex B)) := by
  apply exists_elim A (.ex B)
  exact imp_trans h (exists_intro PsCalculus.PsTheory
    (PsArithmetic.subst (PsArithmetic.liftSubst (fun i : Fin n => Term.var i.succ)) B) w)

theorem lifted_lessBody_instance {n : ℕ} (s t : Term n) (w : Term (n+1)) :
    PsArithmetic.instantiate
      (PsArithmetic.subst (PsArithmetic.liftSubst (fun i : Fin n => Term.var i.succ)) (lessBody s t)) w =
      .eq (.add (Original.liftTerm s) (.succ w)) (Original.liftTerm t) := by
  rw [PsOpenAxioms.instantiate_liftSubst]
  simp only [lessBody,PsArithmetic.subst,PsArithmetic.substTerm]
  have he (u : Term n) :
      PsArithmetic.substTerm (Fin.cases w (fun i : Fin n => Term.var i.succ)) (Original.liftTerm u) = Original.liftTerm u := by
    unfold Original.liftTerm
    rw [PsOpenAxioms.substTerm_after_rename]
    exact substTerm_varRename Fin.succ u
  simp only [he]
  rfl

/-- Removing a nonnegative summand from the lower side uses witness u+x. -/
theorem less_drop_add {n : ℕ} (s u t : Term n) :
    Ps (.imp (Original.less (.add s u) t) (Original.less s t)) := by
  apply exists_map (lessBody (.add s u) t) (lessBody s t)
    (.add (Original.liftTerm u) (.var 0))
  rw [lifted_lessBody_instance]
  let a := Original.liftTerm s
  let b := Original.liftTerm u
  let c := Original.liftTerm t
  have h : Local PsCalculus.PsTheory [lessBody (.add s u) t] (.eq (.add (.add a b) (.succ (.var 0))) c) := Local.here _
  have he := eq_trans (add_assoc a b (.succ (.var 0)))
    (add_left_congr (PsOpenAxioms.p5_terms_provable b (.var 0)) a)
  exact ((Local.known (eq_symm he)).eqTrans h).deduct.close

/-- Adding a nonnegative summand on the upper side uses witness x+u. -/
theorem less_extend_add {n : ℕ} (s t u : Term n) :
    Ps (.imp (Original.less s t) (Original.less s (.add t u))) := by
  apply exists_map (lessBody s t) (lessBody s (.add t u))
    (.add (.var 0) (Original.liftTerm u))
  rw [lifted_lessBody_instance]
  let a := Original.liftTerm s
  let b := Original.liftTerm t
  let c := Original.liftTerm u
  have h : Local PsCalculus.PsTheory [lessBody s t] (.eq (.add a (.succ (.var 0))) b) := Local.here _
  have he := eq_trans (add_assoc a (.succ (.var 0)) c) (add_left_congr (succ_add (.var 0) c) a)
  exact ((Local.known (eq_symm he)).eqTrans (h.addRight c)).deduct.close

/-- Strict-order transitivity derived from existential witnesses and cancellation. -/
theorem less_transitivity {n : ℕ} (r s t : Term n) :
    Ps (.imp (Original.less r s) (.imp (Original.less s t) (Original.less r t))) := by
  apply exists_elim (lessBody r s) (.imp (Original.less s t) (Original.less r t))
  change Ps (.imp (lessBody r s) (.imp (PsLogic.liftFormula (Original.less s t))
    (PsLogic.liftFormula (Original.less r t))))
  rw [lift_less,lift_less]
  let a := Original.liftTerm r
  let b := Original.liftTerm s
  let c := Original.liftTerm t
  let L := Original.less b c
  have h : Local PsCalculus.PsTheory [L,lessBody r s] (.eq (.add a (.succ (.var 0))) b) :=
    (Local.here (lessBody r s)).push L
  have hi := Local.mp (.known (less_left_replacement (.add a (.succ (.var 0))) b c)) h
  have hj := Local.mp hi.iffBackward (Local.here L)
  exact (Local.mp (.known (less_drop_add a (.succ (.var 0)) c)) hj).deduct.deduct.close

theorem less_trans {n : ℕ} {r s t : Term n} (h : Ps (Original.less r s)) (j : Ps (Original.less s t)) :
    Ps (Original.less r t) := PsCalculus.provable_mp (PsCalculus.provable_mp (less_transitivity r s t) h) j

theorem less_asymmetric {n : ℕ} (s t : Term n) :
    Ps (.imp (Original.less s t) (.neg (Original.less t s))) := by
  have h : Local PsCalculus.PsTheory [Original.less t s,Original.less s t] (Original.less s s) :=
    .mp (.mp (.known (less_transitivity s t s)) ((Local.here (Original.less s t)).push (Original.less t s))) (Local.here _)
  exact (Local.negIntro h (.known (not_less_self s))).deduct.close

theorem less_not_equal {n : ℕ} (s t : Term n) :
    Ps (.imp (Original.less s t) (.neg (.eq s t))) := by
  have h : Local PsCalculus.PsTheory [.eq s t,Original.less s t] (.eq s t) := Local.here _
  have he := Local.mp (.known (less_right_replacement s t s)) h
  have hi := Local.mp he.iffBackward ((Local.here (Original.less s t)).push (.eq s t))
  exact (Local.negIntro hi (.known (not_less_self s))).deduct.close

/-- Fixed positive coefficients preserve strict order, proved by addition. -/
theorem scale_strict_mono {n : ℕ} (s t : Term n) : (k : ℕ) →
    Ps (.imp (Original.less s t) (Original.less (Term.scale (k+1) s) (Term.scale (k+1) t)))
  | 0 => imp_trans (PsCalculus.implication_identity _ (Original.less s t))
      (iff_backward (less_congr (scale_one s) (scale_one t)))
  | k+1 => by
    let L := Original.less s t
    let a := Term.scale (k+1) s
    let b := Term.scale (k+1) t
    have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) L
    have hi := Local.mp (.known (scale_strict_mono s t k)) h
    have hx := Local.mp (.known (iff_backward (less_add_right a b s))) hi
    have hy := Local.mp (.known (iff_backward (less_add_left b s t))) h
    exact (Local.mp (.mp (.known (less_transitivity (.add a s) (.add b s) (.add b t))) hx) hy).deduct.close

/-- Regression: Step 2 at zero remaining scope still yields an internal proof. -/
theorem step2_order_scope_zero (s t : Term 1) :
    ∃ c : PsCertificates.Certificate 0, PsCertificates.verify
      (.iff (.ex (Original.less s t))
        (.ex (atomFormula (Yasuhara.Step2.less (Yasuhara.Step2.collect s) (Yasuhara.Step2.collect t)).render))) c = true :=
  certificate_of_derivation (step2_order_exists s t)

/-- Adding any natural is either equality or strict increase, by P8 on the addend. -/
theorem addition_dichotomy {n : ℕ} (s t : Term n) :
    Ps (.disj (.eq (.add s t) s) (Original.less s (.add s t))) := by
  let r := Original.liftTerm s
  let A : S (n+1) := .disj (.eq (.add r (.var 0)) r) (Original.less r (.add r (.var 0)))
  have hb₀ : Ps (.disj (.eq (.add s .zero) s) (Original.less s (.add s .zero))) :=
    (Local.orLeft (.known (PsOpenAxioms.p4_term_provable s)) : Local _ [] _).close
  have hb : Ps (PsArithmetic.instantiate A .zero) := by
    simpa only [A,r,PsArithmetic.instantiate,PsArithmetic.subst,subst_less,PsArithmetic.substTerm,
      Original.liftTerm,substTerm_lift_instance, Fin.cases_zero] using hb₀
  have hlt := less_of_witness r (.add r (.succ (.var 0))) (.var 0)
    (PsCalculus.term_reflexivity PsCalculus.PsTheory (.add r (.succ (.var 0))))
  have hs₀ : Ps (.imp A (.disj (.eq (.add r (.succ (.var 0))) r)
      (Original.less r (.add r (.succ (.var 0)))))) :=
    (Local.orRight (.known hlt) : Local PsCalculus.PsTheory [A] _).deduct.close
  have hs : Ps (.imp A (PsArithmetic.successorInstance A)) := by
    simpa only [A,r,PsArithmetic.successorInstance,PsArithmetic.subst,subst_less,PsArithmetic.substTerm,
      Original.liftTerm,substTerm_lift_successor, Fin.cases_zero] using hs₀
  have hi := PsCalculus.provable_instantiation A t (induction_rule A hb hs)
  simpa only [A,r,PsArithmetic.instantiate,PsArithmetic.subst,subst_less,PsArithmetic.substTerm,
    Original.liftTerm,substTerm_lift_instance, Fin.cases_zero] using hi

/-- The upper successor bound means equality or a strict bound. -/
theorem less_upper_successor {n : ℕ} (s t : Term n) :
    Ps (.iff (Original.less s (.succ t)) (.disj (.eq s t) (Original.less s t))) := by
  apply iff_intro
  · apply exists_elim (lessBody s (.succ t)) (.disj (.eq s t) (Original.less s t))
    change Ps (.imp (lessBody s (.succ t)) (.disj
      (.eq (PsArithmetic.substTerm (fun i : Fin n => Term.var i.succ) s)
        (PsArithmetic.substTerm (fun i : Fin n => Term.var i.succ) t))
      (PsLogic.liftFormula (Original.less s t))))
    simp only [substTerm_varRename, lift_less]
    let a := Original.liftTerm s
    let b := Original.liftTerm t
    let w : Term (n+1) := .var 0
    let H := lessBody s (.succ t)
    have h : Local PsCalculus.PsTheory [H] (.eq (.add a (.succ w)) (.succ b)) := Local.here H
    have he := Local.mp (.known (PsOpenAxioms.p2_terms_provable (.add a w) b))
      ((Local.known (eq_symm (PsOpenAxioms.p5_terms_provable a w))).eqTrans h)
    have hd : Local PsCalculus.PsTheory [H] (.disj (.eq (.add a w) a) (Original.less a (.add a w))) :=
      .known (addition_dichotomy a w)
    have hl : Local PsCalculus.PsTheory [.eq (.add a w) a,H] (.disj (.eq a b) (Original.less a b)) :=
      ((Local.here (.eq (.add a w) a)).eqSymm.eqTrans (he.push (.eq (.add a w) a))).orLeft
    have hr : Local PsCalculus.PsTheory [Original.less a (.add a w),H] (.disj (.eq a b) (Original.less a b)) := by
      have hi := Local.mp (.known (less_right_replacement (.add a w) b a)) (he.push (Original.less a (.add a w)))
      exact (Local.mp hi.iffForward (Local.here _)).orRight
    exact (hd.orElim hl hr).deduct.close
  · have hd := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) (.disj (.eq s t) (Original.less s t))
    have hl : Local PsCalculus.PsTheory [.eq s t,.disj (.eq s t) (Original.less s t)] (Original.less s (.succ t)) := by
      have he : Local PsCalculus.PsTheory [.eq s t,.disj (.eq s t) (Original.less s t)]
          (.eq (.succ s) (.succ t)) := (Local.here (.eq s t)).succCongr
      have hi := Local.mp (.known (less_right_replacement (.succ s) (.succ t) s)) he
      exact Local.mp hi.iffForward (.known (less_successor s))
    have hr : Local PsCalculus.PsTheory [Original.less s t,.disj (.eq s t) (Original.less s t)] (Original.less s (.succ t)) :=
      .mp (.mp (.known (less_transitivity s t (.succ t))) (Local.here _)) (.known (less_successor t))
    exact (hd.orElim hl hr).deduct.close

/-- The equality replacement in Yasuhara Step 1(a), proved inside Ps. -/
theorem equality_less_bounds {n : ℕ} (s t : Term n) :
    Ps (.iff (.eq s t) (.conj (Original.less s (.succ t)) (Original.less t (.succ s)))) := by
  apply iff_intro
  · have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) (.eq s t)
    have hl := Local.mp (.known (iff_backward (less_upper_successor s t))) h.orLeft
    have hr := Local.mp (.known (iff_backward (less_upper_successor t s))) h.eqSymm.orLeft
    exact (hl.andIntro hr).deduct.close
  · let H := Original.Syntax.conj (Original.less s (.succ t)) (Original.less t (.succ s))
    have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) H
    have hd := Local.mp (.known (iff_forward (less_upper_successor s t))) h.andLeft
    have he := Local.mp (.known (iff_forward (less_upper_successor t s))) h.andRight
    have hl : Local PsCalculus.PsTheory [.eq s t,H] (.eq s t) := Local.here _
    have hr : Local PsCalculus.PsTheory [Original.less s t,H] (.eq s t) := by
      apply (he.push (Original.less s t)).orElim
      · exact (Local.here (.eq t s)).eqSymm
      · have hst : Local PsCalculus.PsTheory [Original.less t s,Original.less s t,H] (Original.less s t) :=
          (Local.here (Original.less s t)).push (Original.less t s)
        have hnot := Local.mp (.known (less_asymmetric s t)) hst
        exact (Local.here (Original.less t s)).explode hnot (.eq s t)
    exact (hd.orElim hl hr).deduct.close

/-- Agreement with the exact two-atom DNF returned by the existing literal function. -/
theorem step1_equality_literal {n : ℕ} (s t : Term n) :
    Ps (.iff (.eq s t) (dnfFormula (Yasuhara.literal (.eq s t) false))) := by
  let e : Yasuhara.Step8.Expr n := .conj (.atom (.lt s (.succ t))) (.atom (.lt t (.succ s)))
  have hd := step9_derivation PsCalculus.PsTheory e
  rw [← dnfFormula_render] at hd
  change Ps (.iff (dnfFormula (Yasuhara.literal (.eq s t) false))
    (.conj (Original.less s (.succ t)) (Original.less t (.succ s)))) at hd
  exact iff_trans (equality_less_bounds s t) (iff_symm hd)

theorem step1_equality_certificate {n : ℕ} (s t : Term n) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify
      (.iff (.eq s t) (dnfFormula (Yasuhara.literal (.eq s t) false))) c = true :=
  certificate_of_derivation (step1_equality_literal s t)

theorem step1_equality_context {m n : ℕ} (c : Context m n) (s t : Term n) :
    Ps (.iff (Original.expand (c.plug (.atom (.eq s t))))
      (Original.expand (c.plug (Yasuhara.Step9.render (Yasuhara.literal (.eq s t) false))))) := by
  apply context_congr
  rw [← dnfFormula_render]
  exact step1_equality_literal s t

/-- A witnessed sum equation yields equality or a strict bound. -/
theorem sum_equation_cases {n : ℕ} (s w t : Term n) :
    Ps (.imp (.eq (.add s w) t) (.disj (.eq s t) (Original.less s t))) := by
  let H := Original.Syntax.eq (.add s w) t
  have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) H
  have hd : Local PsCalculus.PsTheory [H] (.disj (.eq (.add s w) s) (Original.less s (.add s w))) :=
    .known (addition_dichotomy s w)
  have hl : Local PsCalculus.PsTheory [.eq (.add s w) s,H] (.disj (.eq s t) (Original.less s t)) :=
    ((Local.here (.eq (.add s w) s)).eqSymm.eqTrans (h.push (.eq (.add s w) s))).orLeft
  have hr : Local PsCalculus.PsTheory [Original.less s (.add s w),H] (.disj (.eq s t) (Original.less s t)) := by
    have hi := Local.mp (.known (less_right_replacement (.add s w) t s)) (h.push (Original.less s (.add s w)))
    exact (Local.mp hi.iffForward (Local.here _)).orRight
  exact (hd.orElim hl hr).deduct.close

/-- Discreteness at the lower bound: s<t means succ(s)=t or succ(s)<t. -/
theorem less_lower_successor {n : ℕ} (s t : Term n) :
    Ps (.iff (Original.less s t) (.disj (.eq (.succ s) t) (Original.less (.succ s) t))) := by
  apply iff_intro
  · apply exists_elim (lessBody s t) (.disj (.eq (.succ s) t) (Original.less (.succ s) t))
    change Ps (.imp (lessBody s t) (.disj
      (.eq (PsArithmetic.substTerm (fun i : Fin n => Term.var i.succ) (.succ s))
        (PsArithmetic.substTerm (fun i : Fin n => Term.var i.succ) t))
      (PsLogic.liftFormula (Original.less (.succ s) t))))
    simp only [substTerm_varRename, lift_less]
    let a := Original.liftTerm s
    let b := Original.liftTerm t
    let w : Term (n+1) := .var 0
    have h : Local PsCalculus.PsTheory [lessBody s t] (.eq (.add a (.succ w)) b) := Local.here _
    have he := eq_trans (succ_add a w) (eq_symm (PsOpenAxioms.p5_terms_provable a w))
    have hi := (Local.known he).eqTrans h
    exact (Local.mp (.known (sum_equation_cases (.succ a) w b)) hi).deduct.close
  · let D := Original.Syntax.disj (.eq (.succ s) t) (Original.less (.succ s) t)
    have hd := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) D
    have hl : Local PsCalculus.PsTheory [.eq (.succ s) t,D] (Original.less s t) := by
      have he : Local PsCalculus.PsTheory [.eq (.succ s) t,D]
          (.iff (Original.less s (.succ s)) (Original.less s t)) :=
        Local.mp (.known (less_right_replacement (.succ s) t s)) (Local.here _)
      exact Local.mp he.iffForward (.known (less_successor s))
    have hr : Local PsCalculus.PsTheory [Original.less (.succ s) t,D] (Original.less s t) :=
      .mp (.mp (.known (less_transitivity s (.succ s) t)) (.known (less_successor s))) (Local.here _)
    exact (hd.orElim hl hr).deduct.close

def orderCases {n : ℕ} (s t : Term n) : S n :=
  .disj (.eq s t) (.disj (Original.less s t) (Original.less t s))

theorem order_cases_zero {n : ℕ} (s : Term n) : Ps (orderCases s .zero) := by
  have he := equation_congr (zero_add s) (PsCalculus.term_reflexivity PsCalculus.PsTheory (.zero : Term n))
  have hl := less_right_congr (zero_add s) .zero
  have hd : Local PsCalculus.PsTheory [] (.disj (.eq s .zero) (Original.less .zero s)) :=
    .known (PsCalculus.provable_mp (iff_forward (or_congr he hl)) (addition_dichotomy .zero s))
  have ha : Local PsCalculus.PsTheory [.eq s .zero] (orderCases s .zero) := (Local.here _).orLeft
  have hb : Local PsCalculus.PsTheory [Original.less .zero s] (orderCases s .zero) := (Local.here _).orRight.orRight
  exact (hd.orElim ha hb).close

theorem order_cases_successor {n : ℕ} (s t : Term n) :
    Ps (.imp (orderCases s t) (orderCases s (.succ t))) := by
  let H := orderCases s t
  have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) H
  have ha : Local PsCalculus.PsTheory [.eq s t,H] (orderCases s (.succ t)) := by
    have hl : Local PsCalculus.PsTheory [.eq s t,H] (Original.less s (.succ t)) :=
      Local.mp (.known (iff_backward (less_upper_successor s t))) (Local.here (.eq s t)).orLeft
    exact hl.orLeft.orRight
  have hb : Local PsCalculus.PsTheory [.disj (Original.less s t) (Original.less t s),H] (orderCases s (.succ t)) := by
    apply (Local.here (.disj (Original.less s t) (Original.less t s))).orElim
    · have hl : Local PsCalculus.PsTheory
          [Original.less s t,.disj (Original.less s t) (Original.less t s),H] (Original.less s (.succ t)) :=
        Local.mp (.mp (.known (less_transitivity s t (.succ t))) (Local.here (Original.less s t)))
        (.known (less_successor t))
      exact hl.orLeft.orRight
    · have hd : Local PsCalculus.PsTheory
          [Original.less t s,.disj (Original.less s t) (Original.less t s),H]
          (.disj (.eq (.succ t) s) (Original.less (.succ t) s)) :=
        Local.mp (.known (iff_forward (less_lower_successor t s))) (Local.here (Original.less t s))
      apply hd.orElim
      · exact (Local.here (.eq (.succ t) s)).eqSymm.orLeft
      · exact (Local.here (Original.less (.succ t) s)).orRight.orRight
  exact (h.orElim ha hb).deduct.close

/-- Total discrete order follows from the existing Ps induction scheme. -/
theorem order_cases {n : ℕ} (s t : Term n) : Ps (orderCases s t) := by
  let r := Original.liftTerm s
  let A : S (n+1) := orderCases r (.var 0)
  have hb : Ps (PsArithmetic.instantiate A .zero) := by
    simpa only [A,r,orderCases,PsArithmetic.instantiate,PsArithmetic.subst,subst_less,PsArithmetic.substTerm,
      Original.liftTerm,substTerm_lift_instance, Fin.cases_zero] using order_cases_zero s
  have hs : Ps (.imp A (PsArithmetic.successorInstance A)) := by
    simpa only [A,r,orderCases,PsArithmetic.successorInstance,PsArithmetic.subst,subst_less,PsArithmetic.substTerm,
      Original.liftTerm,substTerm_lift_successor, Fin.cases_zero] using order_cases_successor r (.var 0)
  have hi := PsCalculus.provable_instantiation A t (induction_rule A hb hs)
  simpa only [A,r,orderCases,PsArithmetic.instantiate,PsArithmetic.subst,subst_less,PsArithmetic.substTerm,
    Original.liftTerm,substTerm_lift_instance, Fin.cases_zero] using hi

/-- The disequality replacement in Step 1(a). -/
theorem disequality_less_cases {n : ℕ} (s t : Term n) :
    Ps (.iff (.neg (.eq s t)) (.disj (Original.less s t) (Original.less t s))) := by
  apply iff_intro
  · have hn := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) (.neg (.eq s t))
    have hd : Local PsCalculus.PsTheory [.neg (.eq s t)] (orderCases s t) := .known (order_cases s t)
    have hl : Local PsCalculus.PsTheory [.eq s t,.neg (.eq s t)] (.disj (Original.less s t) (Original.less t s)) :=
      (Local.here (.eq s t)).explode (hn.push (.eq s t)) _
    exact (hd.orElim hl (Local.here _)).deduct.close
  · let D := Original.Syntax.disj (Original.less s t) (Original.less t s)
    have hd := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) D
    have hl : Local PsCalculus.PsTheory [Original.less s t,D] (.neg (.eq s t)) :=
      .mp (.known (less_not_equal s t)) (Local.here _)
    have hr : Local PsCalculus.PsTheory [Original.less t s,D] (.neg (.eq s t)) :=
      .mp (.known (contraposition (equality_symmetry PsCalculus.PsTheory s t)))
        (.mp (.known (less_not_equal t s)) (Local.here _))
    exact (hd.orElim hl hr).deduct.close

/-- The negated strict-order replacement in Step 1(a). -/
theorem not_less_upper_successor {n : ℕ} (s t : Term n) :
    Ps (.iff (.neg (Original.less s t)) (Original.less t (.succ s))) := by
  apply iff_intro
  · let H := Original.Syntax.neg (Original.less s t)
    have hn := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) H
    have hd : Local PsCalculus.PsTheory [H] (orderCases s t) := .known (order_cases s t)
    have hl : Local PsCalculus.PsTheory [.eq s t,H] (Original.less t (.succ s)) :=
      .mp (.known (iff_backward (less_upper_successor t s))) (Local.here (.eq s t)).eqSymm.orLeft
    have hr : Local PsCalculus.PsTheory [.disj (Original.less s t) (Original.less t s),H] (Original.less t (.succ s)) := by
      apply (Local.here (.disj (Original.less s t) (Original.less t s))).orElim
      · exact (Local.here (Original.less s t)).explode
          ((hn.push (.disj (Original.less s t) (Original.less t s))).push (Original.less s t)) _
      · exact .mp (.known (iff_backward (less_upper_successor t s))) (Local.here (Original.less t s)).orRight
    exact (hd.orElim hl hr).deduct.close
  · let H := Original.less t (.succ s)
    have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) H
    have hd := Local.mp (.known (iff_forward (less_upper_successor t s))) h
    have hl : Local PsCalculus.PsTheory [.eq t s,H] (.neg (Original.less s t)) := by
      have he : Local PsCalculus.PsTheory [.eq t s,H]
          (.iff (Original.less s t) (Original.less s s)) :=
        Local.mp (.known (less_right_replacement t s s)) (Local.here (.eq t s))
      have hc : Local PsCalculus.PsTheory [Original.less s t,.eq t s,H] (Original.less s t) :=
        Local.here (Original.less s t)
      have hself := Local.mp (he.iffForward.push (Original.less s t)) hc
      exact Local.negIntro hself (.known (not_less_self s))
    have hr : Local PsCalculus.PsTheory [Original.less t s,H] (.neg (Original.less s t)) :=
      .mp (.known (less_asymmetric t s)) (Local.here _)
    exact (hd.orElim hl hr).deduct.close

theorem step1_disequality_literal {n : ℕ} (s t : Term n) :
    Ps (.iff (.neg (.eq s t)) (dnfFormula (Yasuhara.literal (.eq s t) true))) := by
  let e : Yasuhara.Step8.Expr n := .disj (.atom (.lt s t)) (.atom (.lt t s))
  have hd := step9_derivation PsCalculus.PsTheory e
  rw [← dnfFormula_render] at hd
  change Ps (.iff (dnfFormula (Yasuhara.literal (.eq s t) true))
    (.disj (Original.less s t) (Original.less t s))) at hd
  exact iff_trans (disequality_less_cases s t) (iff_symm hd)

theorem step1_negative_order_literal {n : ℕ} (s t : Term n) :
    Ps (.iff (.neg (Original.less s t)) (dnfFormula (Yasuhara.literal (.lt s t) true))) :=
  iff_trans (not_less_upper_successor s t) (iff_symm (dnf_single_atom PsCalculus.PsTheory (.lt t (.succ s))))

theorem step1_positive_order_literal {n : ℕ} (s t : Term n) :
    Ps (.iff (Original.less s t) (dnfFormula (Yasuhara.literal (.lt s t) false))) :=
  iff_symm (dnf_single_atom PsCalculus.PsTheory (.lt s t))

theorem step1_positive_congruence_literal {n : ℕ} (k : ℕ) (hk : 0 < k) (s t : Term n) :
    Ps (.iff (Original.congruent k s t) (dnfFormula (Yasuhara.literal (.cong k hk s t) false))) :=
  iff_symm (dnf_single_atom PsCalculus.PsTheory (.cong k hk s t))

/-- Every equality/order literal polarity uses the exact existing Step 1 output. -/
theorem step1_equality_polarity {n : ℕ} (s t : Term n) (b : Bool) :
    Ps (.iff (if b then .neg (.eq s t) else .eq s t) (dnfFormula (Yasuhara.literal (.eq s t) b))) := by
  cases b
  · exact step1_equality_literal s t
  · exact step1_disequality_literal s t

theorem step1_order_polarity {n : ℕ} (s t : Term n) (b : Bool) :
    Ps (.iff (if b then .neg (Original.less s t) else Original.less s t)
      (dnfFormula (Yasuhara.literal (.lt s t) b))) := by
  cases b
  · exact step1_positive_order_literal s t
  · exact step1_negative_order_literal s t

theorem step1_order_certificate {n : ℕ} (s t : Term n) (b : Bool) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify
      (.iff (if b then .neg (Original.less s t) else Original.less s t)
        (dnfFormula (Yasuhara.literal (.lt s t) b))) c = true :=
  certificate_of_derivation (step1_order_polarity s t b)

/-- The equality/order fragment; congruence-complement proofs are not assumed. -/
def OrderOnly {n : ℕ} : QF n → Prop
  | .atom (.eq _ _) => True
  | .atom (.lt _ _) => True
  | .atom (.cong _ _ _ _) => False
  | .top => True
  | .bot => True
  | .neg p => OrderOnly p
  | .conj p q => OrderOnly p ∧ OrderOnly q
  | .disj p q => OrderOnly p ∧ OrderOnly q

/-- The entire existing polarity normalizer is derived on the equality/order fragment. -/
theorem normalize_orderOnly {n : ℕ} (q : QF n) (b : Bool) (hq : OrderOnly q) :
    Ps (.iff
      (if b then .neg (Original.expand (ComputabilityFoundation.qfToCore q))
       else Original.expand (ComputabilityFoundation.qfToCore q))
      (dnfFormula (Yasuhara.normalize q b))) := by
  revert hq
  induction q generalizing b with
  | atom a =>
    intro hq
    cases a with
    | eq s t => exact step1_equality_polarity s t b
    | lt s t => exact step1_order_polarity s t b
    | cong k hk s t => exact False.elim hq
  | top =>
    intro _
    cases b
    · exact iff_symm (dnf_top PsCalculus.PsTheory n)
    · exact iff_refl PsCalculus.PsTheory _
  | bot =>
    intro _
    cases b
    · exact iff_refl PsCalculus.PsTheory _
    · exact iff_trans (double_negation PsCalculus.PsTheory (.eq (.zero : Term n) .zero))
        (iff_symm (dnf_top PsCalculus.PsTheory n))
  | neg p ih =>
    intro hq
    cases b
    · exact ih true hq
    · exact iff_trans (double_negation PsCalculus.PsTheory (Original.expand (ComputabilityFoundation.qfToCore p)))
        (ih false hq)
  | conj p q hp hq' =>
    intro hq
    cases b
    · exact iff_trans (and_congr (hp false hq.1) (hq' false hq.2))
        (iff_symm (dnf_distribute PsCalculus.PsTheory _ _))
    · exact iff_trans (neg_conjunction PsCalculus.PsTheory _ _)
        (iff_trans (or_congr (hp true hq.1) (hq' true hq.2)) (iff_symm (dnf_append PsCalculus.PsTheory _ _)))
  | disj p q hp hq' =>
    intro hq
    cases b
    · exact iff_trans (or_congr (hp false hq.1) (hq' false hq.2))
        (iff_symm (dnf_append PsCalculus.PsTheory _ _))
    · exact iff_trans (neg_disjunction PsCalculus.PsTheory _ _)
        (iff_trans (and_congr (hp true hq.1) (hq' true hq.2)) (iff_symm (dnf_distribute PsCalculus.PsTheory _ _)))

theorem step1_orderOnly {n : ℕ} (q : QF n) (hq : OrderOnly q) :
    Ps (.iff (Original.expand (ComputabilityFoundation.qfToCore q)) (dnfFormula (Yasuhara.step1 q))) :=
  normalize_orderOnly q false hq

theorem step1_orderOnly_exists {n : ℕ} (q : QF (n+1)) (hq : OrderOnly q) :
    Ps (.iff (.ex (Original.expand (ComputabilityFoundation.qfToCore q))) (.ex (dnfFormula (Yasuhara.step1 q)))) :=
  ex_congr (step1_orderOnly q hq)

theorem step1_orderOnly_context {m n : ℕ} (c : Context m n) (q : QF n) (hq : OrderOnly q) :
    Ps (.iff (Original.expand (c.plug (ComputabilityFoundation.qfToCore q)))
      (Original.expand (c.plug (Yasuhara.Step9.render (Yasuhara.step1 q))))) := by
  apply context_congr
  rw [← dnfFormula_render]
  exact step1_orderOnly q hq

theorem step1_orderOnly_certificate {n : ℕ} (q : QF n) (b : Bool) (hq : OrderOnly q) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify
      (.iff (if b then .neg (Original.expand (ComputabilityFoundation.qfToCore q))
        else Original.expand (ComputabilityFoundation.qfToCore q))
        (dnfFormula (Yasuhara.normalize q b))) c = true :=
  certificate_of_derivation (normalize_orderOnly q b hq)

/-- Scope-zero regression with nested negation and repeated order atoms. -/
theorem orderOnly_nested_zero :
    Ps (.iff
      (Original.expand (ComputabilityFoundation.qfToCore
        (QF.neg (QF.conj (.neg (.atom (.eq (.zero : Term 0) .zero)))
          (.disj (.atom (.lt .zero (.succ .zero))) (.atom (.lt .zero (.succ .zero))))))))
      (dnfFormula (Yasuhara.step1
        (.neg (.conj (.neg (.atom (.eq (.zero : Term 0) .zero)))
          (.disj (.atom (.lt .zero (.succ .zero))) (.atom (.lt .zero (.succ .zero))))))))) :=
  step1_orderOnly _ ⟨True.intro,True.intro,True.intro⟩

end PsDerivations
end YuTong.Presburger
