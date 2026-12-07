module

public import PsCongruenceDerivations

/-!
Unrestricted Step 1 derivations in the original Ps calculus. A nonzero bounded
residue cannot be a multiple of its modulus. Complementary residuals supply
all shifted residue cases, so negated congruence is derived without a semantic
truth-to-proof principle. The original ordered literal DNF is retained.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger
namespace PsDerivations

/-- A fixed numeral inequality is derived using its explicit difference witness. -/
theorem numeral_less (n a b : ℕ) (h : a < b) :
    Ps (Original.less (Term.numeral (n := n) a) (Term.numeral b)) := by
  have hw : a + (b-a-1+1) = b := by omega
  have he := numeral_add n a (b-a-1+1)
  rw [hw] at he
  exact less_of_witness (Term.numeral a) (Term.numeral b) (Term.numeral (b-a-1)) he

theorem Local.lessTrans {n : ℕ} {Δ : List (S n)} {s t u : Term n}
    (h : Local PsCalculus.PsTheory Δ (Original.less s t))
    (j : Local PsCalculus.PsTheory Δ (Original.less t u)) :
    Local PsCalculus.PsTheory Δ (Original.less s u) :=
  .mp (.mp (.known (less_transitivity s t u)) h) j

theorem Local.lessTransport {n : ℕ} {Δ : List (S n)} {s t u v : Term n}
    (h : Local PsCalculus.PsTheory Δ (Original.less s t))
    (hs : Local PsCalculus.PsTheory Δ (.eq s u))
    (ht : Local PsCalculus.PsTheory Δ (.eq t v)) :
    Local PsCalculus.PsTheory Δ (Original.less u v) := by
  have h₁ := Local.mp (.known (less_left_replacement s u t)) hs
  have h₂ := Local.mp (.known (less_right_replacement t v u)) ht
  exact Local.mp h₂.iffForward (Local.mp h₁.iffForward h)

/-- A positive witness makes its N-fold multiple greater than every j<N. -/
theorem small_less_positive_multiple {n : ℕ} (N j : ℕ) (hN : 0 < N) (hj : j < N)
    (w : Term n) : Ps (.imp (Original.less .zero w)
      (Original.less (Term.numeral j) (Term.scale N w))) := by
  let H := Original.less .zero w
  have hd : Local PsCalculus.PsTheory [H]
      (.disj (.eq (Term.numeral 1) w) (Original.less (Term.numeral 1) w)) :=
    .mp (.known (iff_forward (less_lower_successor .zero w))) (Local.here H)
  have hone : Ps (.eq (Term.scale N (Term.numeral (n := n) 1)) (Term.numeral N)) := by
    simpa only [Nat.mul_one] using scale_numeral n N 1
  have he : Local PsCalculus.PsTheory [.eq (Term.numeral 1) w,H]
      (Original.less (Term.numeral j) (Term.scale N w)) := by
    have hw : Local PsCalculus.PsTheory [.eq (Term.numeral 1) w,H]
        (.eq (Term.numeral N) (Term.scale N w)) :=
      (Local.known (eq_symm hone)).eqTrans ((Local.here (.eq (Term.numeral 1) w)).scaleCongr N)
    exact (Local.known (numeral_less n j N hj)).lessTransport
      (.known (PsCalculus.term_reflexivity _ _)) hw
  have hl : Local PsCalculus.PsTheory [Original.less (Term.numeral 1) w,H]
      (Original.less (Term.numeral j) (Term.scale N w)) := by
    have hw : Local PsCalculus.PsTheory [Original.less (Term.numeral 1) w,H]
        (Original.less (Term.scale N (Term.numeral 1)) (Term.scale N w)) :=
      .mp (.known (scale_positive_mono N hN (Term.numeral 1) w)) (Local.here _)
    have hn := hw.lessTransport (.known hone) (.known (PsCalculus.term_reflexivity _ _))
    exact (Local.known (numeral_less n j N hj)).lessTrans hn
  exact (hd.orElim he hl).deduct.close

/-- A bounded nonzero numeral cannot equal any natural-number multiple of N. -/
theorem small_not_multiple {n : ℕ} (N j : ℕ) (hN : 0 < N) (hj : 0 < j) (hjN : j < N)
    (w : Term n) : Ps (.neg (.eq (Term.scale N w) (Term.numeral j))) := by
  let E : S n := .eq (Term.scale N w) (Term.numeral j)
  let B : S n := .eq .zero (Term.numeral j)
  have hE : Local PsCalculus.PsTheory [E] E := Local.here E
  have hd : Local PsCalculus.PsTheory [E] (orderCases w .zero) := .known (order_cases_zero w)
  have he : Local PsCalculus.PsTheory [.eq w .zero,E] B := by
    have hz : Local PsCalculus.PsTheory [.eq w .zero,E] (.eq (Term.scale N w) .zero) :=
      ((Local.here (.eq w .zero)).scaleCongr N).eqTrans (.known (scale_zero n N))
    exact hz.eqSymm.eqTrans (hE.push (.eq w .zero))
  have hl : Local PsCalculus.PsTheory [.disj (Original.less w .zero) (Original.less .zero w),E] B := by
    apply (Local.here (.disj (Original.less w .zero) (Original.less .zero w))).orElim
    · exact (Local.here (Original.less w .zero)).explode (.known (not_less_zero w)) B
    · have hp : Local PsCalculus.PsTheory
          [Original.less .zero w,.disj (Original.less w .zero) (Original.less .zero w),E]
          (Original.less (Term.numeral j) (Term.scale N w)) :=
        .mp (.known (small_less_positive_multiple N j hN hjN w)) (Local.here _)
      have hn := Local.mp (.known (less_not_equal (Term.numeral j) (Term.scale N w))) hp
      have hx := ((hE.push (.disj (Original.less w .zero) (Original.less .zero w))).push
        (Original.less .zero w)).eqSymm
      exact hx.explode hn B
  exact (Local.negIntro (hd.orElim he hl) (.known (numeral_ne n 0 j (by omega)))).close

/-- No natural witness proves 0 congruent to a nonzero residue below N. -/
theorem not_congruent_zero_small {n : ℕ} (N j : ℕ) (hN : 0 < N) (hj : 0 < j) (hjN : j < N) :
    Ps (.neg (Original.congruent N (.zero : Term n) (Term.numeral j))) := by
  apply not_exists_of_body (congrBody N .zero (Term.numeral j))
  change Ps (.neg (congrAt N .zero (Original.liftTerm (Term.numeral j)) (.var 0)))
  simp only [Original.liftTerm, rename_numeral]
  let w : Term (n+1) := .var 0
  let a : Term (n+1) := Term.numeral j
  let z : Term (n+1) := .zero
  let E : S (n+1) := .eq z (.add a (Term.scale N w))
  let F : S (n+1) := .eq a (.add z (Term.scale N w))
  have hE : Local PsCalculus.PsTheory [E] E := Local.here E
  have hl : Local PsCalculus.PsTheory [E] (Original.less z (.add a (Term.scale N w))) :=
    .mp (.known (less_extend_add z a (Term.scale N w))) (.known (numeral_less (n+1) 0 j hj))
  have hnE : Ps (.neg E) :=
    (Local.negIntro hE (.mp (.known (less_not_equal z (.add a (Term.scale N w)))) hl)).close
  have hF : Local PsCalculus.PsTheory [F] F := Local.here F
  have hx : Local PsCalculus.PsTheory [F] (.eq (Term.scale N w) a) :=
    (hF.eqTrans (.known (zero_add (Term.scale N w)))).eqSymm
  have hnF : Ps (.neg F) :=
    (Local.negIntro hx (.known (small_not_multiple N j hN hj hjN w))).close
  exact PsCalculus.provable_mp (iff_backward (neg_disjunction PsCalculus.PsTheory E F))
    ((Local.known hnE).andIntro (.known hnF) : Local PsCalculus.PsTheory [] _).close

/-- Positive shifts shorter than N are distinct modulo N, even with open parameters. -/
theorem not_congruent_short_shift {n : ℕ} (N j : ℕ) (hN : 0 < N) (hj : 0 < j) (hjN : j < N)
    (t : Term n) : Ps (.neg (Original.congruent N t (.add t (Term.numeral j)))) := by
  have he := iff_trans
    (congruent_left_congr N (eq_symm (PsOpenAxioms.p4_term_provable t)) (.add t (Term.numeral j)))
    (congruent_add_left N t .zero (Term.numeral j))
  exact PsCalculus.provable_mp (iff_backward (neg_congr he)) (not_congruent_zero_small N j hN hj hjN)

/-- Two congruences differing by a nonzero bounded shift contradict each other. -/
theorem shifted_congruence_excludes_original {n : ℕ} (N j : ℕ)
    (hN : 0 < N) (hj : 0 < j) (hjN : j < N) (s t : Term n) :
    Ps (.imp (Original.congruent N s (.add t (Term.numeral j))) (.neg (Original.congruent N s t))) := by
  let A := Original.congruent N s (.add t (Term.numeral j))
  let B := Original.congruent N s t
  have h : Local PsCalculus.PsTheory [B,A] (Original.congruent N t (.add t (Term.numeral j))) :=
    (Local.here B).congrSymm.congrTrans ((Local.here A).push B)
  exact (Local.negIntro h (.known (not_congruent_short_shift N j hN hj hjN t))).deduct.close

/-- A residue for s+(N-1)t gives the corresponding shifted residue for s relative to t. -/
theorem complementary_residue_shift {n : ℕ} (N : ℕ) (hN : 0 < N)
    (s t : Term n) (j : ℕ) :
    Ps (.imp (Original.congruent N (.add s (Term.scale (N-1) t)) (Term.numeral j))
      (Original.congruent N s (.add t (Term.numeral j)))) := by
  let r := Term.scale (N-1) t
  let A := Original.congruent N (.add s r) (Term.numeral j)
  have h : Local PsCalculus.PsTheory [A]
      (Original.congruent N (.add (.add s r) t) (.add (Term.numeral j) t)) :=
    .mp (.known (iff_backward (congruent_add_right N (.add s r) (Term.numeral j) t))) (Local.here A)
  have he := eq_trans (add_assoc s r t)
    (add_left_congr (eq_trans (add_comm r t) (complement_term N hN t)) s)
  have h' := h.congrTransport (.known he) (.known (add_comm (Term.numeral j) t))
  exact (Local.mp (.known (iff_forward (congruent_period_left N s (.add t (Term.numeral j)) t))) h').deduct.close

/-- Insert exactly the offset j into the original range-(N-1) ordered expansion. -/
theorem Local.negativeCongruenceIntro {n : ℕ} {Δ : List (S n)} (N : ℕ) (hN : 0 < N)
    (s t : Term n) (j : ℕ) (hj : 0 < j) (hjN : j < N)
    (h : Local PsCalculus.PsTheory Δ (Original.congruent N s (.add t (Term.numeral j)))) :
    Local PsCalculus.PsTheory Δ (dnfFormula (Yasuhara.negativeCongruence N hN s t)) := by
  have he : j-1+1 = j := by omega
  apply Local.dnfIntro (c := [Yasuhara.PositiveAtom.cong N hN s (.add t (Term.numeral j))])
  · apply List.mem_map.mpr
    refine ⟨j-1, List.mem_range.mpr (by omega), ?_⟩
    rw [he]
  · exact h.andIntro (.known (PsCalculus.term_reflexivity _ .zero))

/-- Full negated-congruence literal replacement, including modulus one. -/
theorem step1_negative_congruence_literal {n : ℕ} (N : ℕ) (hN : 0 < N) (s t : Term n) :
    Ps (.iff (.neg (Original.congruent N s t))
      (dnfFormula (Yasuhara.negativeCongruence N hN s t))) := by
  apply iff_intro
  · let A := Original.congruent N s t
    let u := Term.add s (Term.scale (N-1) t)
    have hd : Local PsCalculus.PsTheory [.neg A] (residueFormula N hN u) :=
      .known (congruent_residue_cover N hN u)
    apply Local.close
    apply Local.deduct
    apply hd.dnfCases
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    have hjN : j < N := List.mem_range.mp hj
    let C := clauseFormula [Yasuhara.PositiveAtom.cong N hN u (Term.numeral j)]
    have hr : Local PsCalculus.PsTheory [C,.neg A] (Original.congruent N u (Term.numeral j)) :=
      (Local.here C).andLeft
    have hs := Local.mp (.known (complementary_residue_shift N hN s t j)) hr
    by_cases hz : j = 0
    · subst j
      have hA : Local PsCalculus.PsTheory [C,.neg A] A :=
        .mp (.known (iff_forward (congruent_right_congr N (PsOpenAxioms.p4_term_provable t) s))) hs
      exact hA.explode ((Local.here (.neg A)).push C) _
    · exact Local.negativeCongruenceIntro N hN s t j (by omega) hjN hs
  · let D := dnfFormula (Yasuhara.negativeCongruence N hN s t)
    have hd : Local PsCalculus.PsTheory [D] D := Local.here D
    apply Local.close
    apply Local.deduct
    apply hd.dnfCases
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    have hjN : j+1 < N := by have := List.mem_range.mp hj; omega
    have h : Local PsCalculus.PsTheory
        [clauseFormula [Yasuhara.PositiveAtom.cong N hN s (.add t (Term.numeral (j+1)))],D]
        (Original.congruent N s (.add t (Term.numeral (j+1)))) := (Local.here _).andLeft
    exact Local.mp (.known (shifted_congruence_excludes_original N (j+1) hN (by omega) hjN s t)) h

theorem step1_congruence_polarity {n : ℕ} (N : ℕ) (hN : 0 < N) (s t : Term n) (b : Bool) :
    Ps (.iff (if b then .neg (Original.congruent N s t) else Original.congruent N s t)
      (dnfFormula (Yasuhara.literal (.cong N hN s t) b))) := by
  cases b with
  | false => exact step1_positive_congruence_literal N hN s t
  | true => exact step1_negative_congruence_literal N hN s t

/-- Every atom and either polarity, with the exact existing literal replacement. -/
theorem step1_literal_derivation {n : ℕ} (a : Atom n) (b : Bool) :
    Ps (.iff (if b then .neg (Original.expandAtom a) else Original.expandAtom a)
      (dnfFormula (Yasuhara.literal a b))) := by
  cases a with
  | eq s t => exact step1_equality_polarity s t b
  | lt s t => exact step1_order_polarity s t b
  | cong N hN s t => exact step1_congruence_polarity N hN s t b

/-- The unrestricted existing Step 1 normalizer, jointly for both polarities. -/
theorem normalize_derivation {n : ℕ} (q : QF n) (b : Bool) :
    Ps (.iff
      (if b then .neg (Original.expand (ComputabilityFoundation.qfToCore q))
       else Original.expand (ComputabilityFoundation.qfToCore q))
      (dnfFormula (Yasuhara.normalize q b))) := by
  induction q generalizing b with
  | atom a => exact step1_literal_derivation a b
  | top =>
    cases b
    · exact iff_symm (dnf_top PsCalculus.PsTheory n)
    · exact iff_refl PsCalculus.PsTheory _
  | bot =>
    cases b
    · exact iff_refl PsCalculus.PsTheory _
    · exact iff_trans (double_negation PsCalculus.PsTheory (.eq (.zero : Term n) .zero))
        (iff_symm (dnf_top PsCalculus.PsTheory n))
  | neg p ih =>
    cases b
    · exact ih true
    · exact iff_trans (double_negation PsCalculus.PsTheory (Original.expand (ComputabilityFoundation.qfToCore p)))
        (ih false)
  | conj p q hp hq' =>
    cases b
    · exact iff_trans (and_congr (hp false) (hq' false))
        (iff_symm (dnf_distribute PsCalculus.PsTheory _ _))
    · exact iff_trans (neg_conjunction PsCalculus.PsTheory _ _)
        (iff_trans (or_congr (hp true) (hq' true)) (iff_symm (dnf_append PsCalculus.PsTheory _ _)))
  | disj p q hp hq' =>
    cases b
    · exact iff_trans (or_congr (hp false) (hq' false))
        (iff_symm (dnf_append PsCalculus.PsTheory _ _))
    · exact iff_trans (neg_disjunction PsCalculus.PsTheory _ _)
        (iff_trans (and_congr (hp true) (hq' true)) (iff_symm (dnf_distribute PsCalculus.PsTheory _ _)))

theorem step1_derivation {n : ℕ} (q : QF n) :
    Ps (.iff (Original.expand (ComputabilityFoundation.qfToCore q)) (dnfFormula (Yasuhara.step1 q))) :=
  normalize_derivation q false

theorem step1_exists_derivation {n : ℕ} (q : QF (n+1)) :
    Ps (.iff (.ex (Original.expand (ComputabilityFoundation.qfToCore q)))
      (.ex (dnfFormula (Yasuhara.step1 q)))) :=
  ex_congr (step1_derivation q)

theorem step1_context_derivation {m n : ℕ} (c : Context m n) (q : QF n) :
    Ps (.iff (Original.expand (c.plug (ComputabilityFoundation.qfToCore q)))
      (Original.expand (c.plug (Yasuhara.Step9.render (Yasuhara.step1 q))))) := by
  apply context_congr
  rw [← dnfFormula_render]
  exact step1_derivation q

theorem step1_derivation_certificate {n : ℕ} (q : QF n) (b : Bool) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify
      (.iff (if b then .neg (Original.expand (ComputabilityFoundation.qfToCore q))
        else Original.expand (ComputabilityFoundation.qfToCore q))
        (dnfFormula (Yasuhara.normalize q b))) c = true :=
  certificate_of_derivation (normalize_derivation q b)

/-- Composition of the complete original Steps 1 and 2, without fragment restrictions. -/
theorem steps12_derivation {n : ℕ} (q : QF (n+1)) :
    Ps (.iff (Original.expand (ComputabilityFoundation.qfToCore q))
      (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step2.step2 (Yasuhara.step1 q))))) :=
  iff_trans (step1_derivation q) (step2_derivation (Yasuhara.step1 q))

theorem steps12_exists_derivation {n : ℕ} (q : QF (n+1)) :
    Ps (.iff (.ex (Original.expand (ComputabilityFoundation.qfToCore q)))
      (.ex (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step2.step2 (Yasuhara.step1 q)))))) :=
  ex_congr (steps12_derivation q)

theorem steps12_context_derivation {m n : ℕ} (c : Context m (n+1)) (q : QF (n+1)) :
    Ps (.iff (Original.expand (c.plug (ComputabilityFoundation.qfToCore q)))
      (Original.expand (c.plug (Yasuhara.Step9.render
        (Yasuhara.Step2.render (Yasuhara.Step2.step2 (Yasuhara.step1 q))))))) := by
  apply context_congr
  rw [← dnfFormula_render]
  exact steps12_derivation q

theorem steps12_derivation_certificate {n : ℕ} (q : QF (n+1)) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify
      (.iff (.ex (Original.expand (ComputabilityFoundation.qfToCore q)))
        (.ex (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step2.step2 (Yasuhara.step1 q)))))) c = true :=
  certificate_of_derivation (steps12_exists_derivation q)

/-- Distinct bounded numeric residues represent incompatible congruence classes. -/
theorem not_congruent_increasing_residues (n N a b : ℕ)
    (hN : 0 < N) (hab : a < b) (hb : b < N) :
    Ps (.neg (Original.congruent N (Term.numeral (n := n) a) (Term.numeral b))) := by
  have hd : 0 < b-a := by omega
  have hdN : b-a < N := by omega
  have hs := not_congruent_short_shift N (b-a) hN hd hdN (Term.numeral (n := n) a)
  have he : Ps (.eq (.add (Term.numeral (n := n) a) (Term.numeral (b-a))) (Term.numeral b)) := by
    have h := numeral_add n a (b-a)
    have heq : a + (b-a) = b := by omega
    simpa only [heq] using h
  exact PsCalculus.provable_mp (iff_forward (neg_congr (congruent_right_congr N he (Term.numeral a)))) hs

theorem not_congruent_distinct_residues (n N a b : ℕ)
    (hN : 0 < N) (ha : a < N) (hb : b < N) (hne : a ≠ b) :
    Ps (.neg (Original.congruent N (Term.numeral (n := n) a) (Term.numeral b))) := by
  by_cases hab : a < b
  · exact not_congruent_increasing_residues n N a b hN hab hb
  · have hba : b < a := by omega
    exact PsCalculus.provable_mp
      (iff_backward (neg_congr (congruent_symmetry N (Term.numeral a) (Term.numeral b))))
      (not_congruent_increasing_residues n N b a hN hba ha)

/-- Equal bounded residues are the only compatible pair. -/
theorem bounded_residue_uniqueness {n : ℕ} (N a b : ℕ) (hN : 0 < N)
    (ha : a < N) (hb : b < N) (s : Term n) :
    Ps (.imp (Original.congruent N s (Term.numeral a))
      (.imp (Original.congruent N s (Term.numeral b)) (.eq (Term.numeral a) (Term.numeral b)))) := by
  by_cases he : a = b
  · subst b
    exact (Local.known (PsCalculus.term_reflexivity PsCalculus.PsTheory (Term.numeral a)) :
      Local PsCalculus.PsTheory
        [Original.congruent N s (Term.numeral a), Original.congruent N s (Term.numeral a)] _).deduct.deduct.close
  · let A := Original.congruent N s (Term.numeral a)
    let B := Original.congruent N s (Term.numeral b)
    have h : Local PsCalculus.PsTheory [B,A]
        (Original.congruent N (Term.numeral a) (Term.numeral b)) :=
      ((Local.here A).push B).congrSymm.congrTrans (Local.here B)
    exact (h.explode (.known (not_congruent_distinct_residues n N a b hN ha hb he)) _).deduct.deduct.close

/-- Modulus one has an empty complement, including open terms. -/
theorem negative_congruence_one_derivation {n : ℕ} (s t : Term n) :
    Ps (.iff (.neg (Original.congruent 1 s t)) (dnfFormula ([] : Yasuhara.DNF n))) := by
  simpa only [Yasuhara.negativeCongruence_one] using
    step1_negative_congruence_literal 1 (by decide) s t

/-- Both nonzero offsets are retained for modulus three, in the original order. -/
theorem negative_congruence_three_derivation {n : ℕ} (s t : Term n) :
    Ps (.iff (.neg (Original.congruent 3 s t))
      (dnfFormula [[Yasuhara.PositiveAtom.cong 3 (by decide) s (.add t (Term.numeral 1))],
        [Yasuhara.PositiveAtom.cong 3 (by decide) s (.add t (Term.numeral 2))]])) := by
  simpa only [Yasuhara.negativeCongruence_three] using
    step1_negative_congruence_literal 3 (by decide) s t

theorem normalization_scope_zero (q : QF 0) (b : Bool) :
    Ps (.iff (if b then .neg (Original.expand (ComputabilityFoundation.qfToCore q))
      else Original.expand (ComputabilityFoundation.qfToCore q))
      (dnfFormula (Yasuhara.normalize q b))) := normalize_derivation q b

/-- Regressions exercise negative congruence under both De Morgan branches. -/
theorem normalization_negated_conjunction {n : ℕ} (p q : QF n) :
    Ps (.iff (.neg (Original.expand (ComputabilityFoundation.qfToCore (QF.conj p q))))
      (dnfFormula (Yasuhara.normalize p true ++ Yasuhara.normalize q true))) :=
  normalize_derivation (QF.conj p q) true

theorem normalization_negated_disjunction {n : ℕ} (p q : QF n) :
    Ps (.iff (.neg (Original.expand (ComputabilityFoundation.qfToCore (QF.disj p q))))
      (dnfFormula (Yasuhara.distribute (Yasuhara.normalize p true) (Yasuhara.normalize q true)))) :=
  normalize_derivation (QF.disj p q) true

theorem normalization_double_negation {n : ℕ} (q : QF n) :
    Ps (.iff (Original.expand (ComputabilityFoundation.qfToCore (QF.neg (QF.neg q))))
      (dnfFormula (Yasuhara.step1 q))) := normalize_derivation (QF.neg (QF.neg q)) false

/-- The negated congruence body remains valid when placed under an existential binder. -/
theorem negative_congruence_scope_zero_certificate (N : ℕ) (hN : 0 < N) (s t : Term 1) :
    ∃ c : PsCertificates.Certificate 0, PsCertificates.verify
      (.iff (.ex (.neg (Original.congruent N s t)))
        (.ex (dnfFormula (Yasuhara.negativeCongruence N hN s t)))) c = true :=
  certificate_of_derivation (ex_congr (step1_negative_congruence_literal N hN s t))

end PsDerivations
end YuTong.Presburger
