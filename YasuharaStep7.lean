module

public import YasuharaStep6

/-!
# Explicit Yasuhara Step 7 (p. 292)

Scale the bounds by the congruence coefficient k and set y=k*K*x.
The multiplication image is retained, then absorbed into a finite disjunction
of unit-coefficient congruences with bounded residues. This is an explicit
residue refinement of the book's compressed change of variable, not a claim
that unrestricted renaming is sound or that a single minimal period is used.
No existential is eliminated here and no complete eliminator is invoked.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Yasuhara.Step7

theorem congruence_multiply (N a b k : ℕ) (h : Cong N a b) :
    Cong N (k * a) (k * b) := by
  unfold Cong at h ⊢
  calc
    (k * a) % N = (k % N * (a % N)) % N := Nat.mul_mod _ _ _
    _ = (k % N * (b % N)) % N := by rw [h]
    _ = (k * b) % N := (Nat.mul_mod _ _ _).symm

/-- A scaled residue forces the new variable into the multiplication image. -/
theorem scaled_residue_image (L N y i : ℕ) (hL : 0 < L) :
    Cong (L * N) y (L * i) ↔ ∃ x, y = L * x ∧ Cong N x i := by
  constructor
  · intro h
    have hz : Cong L y 0 := by
      have hh := Paper.congruence_of_dvd (dvd_mul_right L N) h
      simpa [Cong, Nat.mul_mod] using hh
    obtain ⟨x, hx⟩ := (Step6.congruence_zero_image L y).mp hz
    refine ⟨x, hx, ?_⟩
    apply (Paper.congruence_scale L N x i hL).mp
    simpa only [hx] using h
  · rintro ⟨x, rfl, hx⟩
    exact (Paper.congruence_scale L N x i hL).mpr hx

def factor {n : ℕ} (c : Step6.Core n) : ℕ :=
  c.congruence.coefficient * c.coefficient

theorem factor_pos {n : ℕ} (c : Step6.Core n) : 0 < factor c :=
  Nat.mul_pos c.congruence.coefficient_pos c.positive

def period {n : ℕ} (c : Step6.Core n) : ℕ := factor c * c.congruence.modulus

theorem period_pos {n : ℕ} (c : Step6.Core n) : 0 < period c :=
  Nat.mul_pos (factor_pos c) c.congruence.modulus_pos

theorem scaled_value {n : ℕ} (c : Step6.Core n) (x : ℕ) (ρ : Env n) :
    factor c * x + c.congruence.coefficient * c.residual.eval ρ =
      c.congruence.coefficient * (c.coefficient * x + c.residual.eval ρ) := by
  dsimp [factor]
  ring

theorem scaled_upper {n : ℕ} (c : Step6.Core n) (x : ℕ) (ρ : Env n) :
    (factor c * x + c.congruence.coefficient * c.residual.eval ρ <
      c.congruence.coefficient * c.upper.eval ρ) ↔
      c.coefficient * x + c.residual.eval ρ < c.upper.eval ρ := by
  rw [scaled_value]
  exact mul_lt_mul_iff_of_pos_left c.congruence.coefficient_pos

theorem scaled_lower {n : ℕ} (c : Step6.Core n) (x : ℕ) (ρ : Env n) :
    (c.congruence.coefficient * c.lower.eval ρ <
      factor c * x + c.congruence.coefficient * c.residual.eval ρ) ↔
      c.lower.eval ρ < c.coefficient * x + c.residual.eval ρ := by
  rw [scaled_value]
  exact mul_lt_mul_iff_of_pos_left c.congruence.coefficient_pos

/-- The scaled congruence displayed in Step 7, before changing variables. -/
theorem printed_congruence {n : ℕ} (c : Step6.Core n) (x : ℕ) :
    Cong (c.coefficient * c.congruence.modulus) (factor c * x)
      (c.coefficient * c.congruence.residue) ↔ c.congruence.eval x := by
  have he : factor c * x = c.coefficient * (c.congruence.coefficient * x) := by
    dsimp [factor]
    ring
  rw [he]
  exact Paper.congruence_scale c.coefficient c.congruence.modulus
    (c.congruence.coefficient * x) c.congruence.residue c.positive

/-- The printed scaled body, with the necessary image condition made explicit. -/
def imageBody {n : ℕ} (c : Step6.Core n) (y : ℕ) (ρ : Env n) : Prop :=
  y + c.congruence.coefficient * c.residual.eval ρ < c.congruence.coefficient * c.upper.eval ρ ∧
  c.congruence.coefficient * c.lower.eval ρ < y + c.congruence.coefficient * c.residual.eval ρ ∧
  Cong (c.coefficient * c.congruence.modulus) y (c.coefficient * c.congruence.residue) ∧
  Cong (factor c) y 0

theorem imageBody_on_image {n : ℕ} (c : Step6.Core n) (x : ℕ) (ρ : Env n) :
    imageBody c (factor c * x) ρ ↔ c.eval x ρ := by
  have hz : Cong (factor c) (factor c * x) 0 :=
    (Step6.congruence_zero_image _ _).mpr ⟨x, rfl⟩
  change (_ ∧ _ ∧ _ ∧ _) ↔
    (c.coefficient * x + c.residual.eval ρ < c.upper.eval ρ ∧
      c.lower.eval ρ < c.coefficient * x + c.residual.eval ρ ∧ c.congruence.eval x)
  simp only [scaled_upper, scaled_lower, printed_congruence, hz, and_true]

theorem imageBody_exists_correct {n : ℕ} (c : Step6.Core n) (ρ : Env n) :
    (∃ y, imageBody c y ρ) ↔ ∃ x, c.eval x ρ := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := (Step6.congruence_zero_image _ _).mp hy.2.2.2
    refine ⟨x, (imageBody_on_image c x ρ).mp ?_⟩
    simpa only [hx] using hy
  · rintro ⟨x, hx⟩
    exact ⟨factor c * x, (imageBody_on_image c x ρ).mpr hx⟩

/-- Step 8 input: coefficient one, positive modulus, bounded residue, both bounds. -/
structure Core (n : ℕ) where
  modulus : ℕ
  modulus_pos : 0 < modulus
  residue : ℕ
  residue_lt : residue < modulus
  residual : Term n
  upper : Term n
  lower : Term n

namespace Core

def eval {n : ℕ} (c : Core n) (y : ℕ) (ρ : Env n) : Prop :=
  y + c.residual.eval ρ < c.upper.eval ρ ∧
    c.lower.eval ρ < y + c.residual.eval ρ ∧ Cong c.modulus y c.residue

def toStep6 {n : ℕ} (c : Core n) : Step6.Core n :=
  ⟨1, by decide, c.residual, c.upper, c.lower,
    ⟨1, by decide, c.modulus, c.modulus_pos, c.residue⟩⟩

theorem toStep6_correct {n : ℕ} (c : Core n) (y : ℕ) (ρ : Env n) :
    c.toStep6.eval y ρ ↔ c.eval y ρ := by
  simp [toStep6, Step6.Core.eval, Step6.Core.toBody, Step5.Body.eval, Step5.Body.value,
    Step4.boundEval, Step3.optionalEval, Step3.Constraint.eval, eval]

theorem toStep6_bounded {n : ℕ} (c : Core n) : c.toStep6.congruence.Bounded := c.residue_lt

theorem bound_coefficient_one {n : ℕ} (c : Core n) : c.toStep6.coefficient = 1 := rfl

theorem congruence_coefficient_one {n : ℕ} (c : Core n) :
    c.toStep6.congruence.coefficient = 1 := rfl

end Core

def candidate {n : ℕ} (c : Step6.Core n) (i : Fin c.congruence.modulus) : Core n :=
  ⟨period c, period_pos c, factor c * i.val,
    (mul_lt_mul_iff_of_pos_left (factor_pos c)).mpr i.isLt,
    Term.scale c.congruence.coefficient c.residual,
    Term.scale c.congruence.coefficient c.upper,
    Term.scale c.congruence.coefficient c.lower⟩

theorem candidate_on_image {n : ℕ} (c : Step6.Core n) (i : Fin c.congruence.modulus)
    (x : ℕ) (ρ : Env n) :
    (candidate c i).eval (factor c * x) ρ ↔
      (c.coefficient * x + c.residual.eval ρ < c.upper.eval ρ ∧
        c.lower.eval ρ < c.coefficient * x + c.residual.eval ρ ∧ Cong c.congruence.modulus x i.val) := by
  simp only [candidate, Core.eval, Term.eval_scale, period, scaled_upper, scaled_lower,
    Paper.congruence_scale (factor c) c.congruence.modulus x i.val (factor_pos c)]

theorem candidate_image {n : ℕ} (c : Step6.Core n) (i : Fin c.congruence.modulus)
    (y : ℕ) (ρ : Env n) (h : (candidate c i).eval y ρ) :
    ∃ x, y = factor c * x := by
  have hc : Cong (factor c * c.congruence.modulus) y (factor c * i.val) := h.2.2
  obtain ⟨x, hx, _⟩ := (scaled_residue_image _ _ _ _ (factor_pos c)).mp hc
  exact ⟨x, hx⟩

/-- Finite refinement absorbs the image condition into each unit congruence. -/
theorem residue_refinement {n : ℕ} (c : Step6.Core n) (y : ℕ) (ρ : Env n) :
    (∃ i : Fin c.congruence.modulus, c.congruence.eval i.val ∧ (candidate c i).eval y ρ) ↔
      imageBody c y ρ := by
  constructor
  · rintro ⟨i, hi, hy⟩
    obtain ⟨x, hx⟩ := candidate_image c i y ρ hy
    have hh : (candidate c i).eval (factor c * x) ρ := by simpa only [hx] using hy
    obtain ⟨hu, hl, hr⟩ := (candidate_on_image c i x ρ).mp hh
    have hc : c.congruence.eval x :=
      (congruence_multiply _ _ _ c.congruence.coefficient hr).trans hi
    have he := (imageBody_on_image c x ρ).mpr ⟨hu, hl, hc⟩
    simpa only [hx] using he
  · intro hy
    obtain ⟨x, hx⟩ := (Step6.congruence_zero_image _ _).mp hy.2.2.2
    have hh : imageBody c (factor c * x) ρ := by simpa only [hx] using hy
    have he := (imageBody_on_image c x ρ).mp hh
    change (_ ∧ _ ∧ c.congruence.eval x) at he
    let i : Fin c.congruence.modulus := ⟨x % c.congruence.modulus,
      Nat.mod_lt x c.congruence.modulus_pos⟩
    have hi : c.congruence.eval i.val :=
      (Step3.reduce_argument c.congruence.modulus c.congruence.coefficient
        c.congruence.residue x).mpr he.2.2
    have hr : Cong c.congruence.modulus x i.val := by
      dsimp [i]
      simp only [Cong, Nat.mod_mod]
    refine ⟨i, hi, ?_⟩
    have hc := (candidate_on_image c i x ρ).mpr ⟨he.1, he.2.1, hr⟩
    simpa only [hx] using hc

def residues {n : ℕ} (c : Step6.Core n) : List (Fin c.congruence.modulus) :=
  (List.finRange c.congruence.modulus).filter (fun i =>
    decide (Cong c.congruence.modulus (c.congruence.coefficient * i.val) c.congruence.residue))

theorem mem_residues {n : ℕ} (c : Step6.Core n) (i : Fin c.congruence.modulus) :
    i ∈ residues c ↔ c.congruence.eval i.val := by
  simp [residues, Step3.Constraint.eval]

def normalizeCore {n : ℕ} (c : Step6.Core n) : List (Core n) :=
  (residues c).map (candidate c)

theorem mem_normalizeCore {n : ℕ} (c : Step6.Core n) (d : Core n) :
    d ∈ normalizeCore c ↔
      ∃ i : Fin c.congruence.modulus, c.congruence.eval i.val ∧ candidate c i = d := by
  simp only [normalizeCore, List.mem_map, mem_residues]

theorem normalizeCore_pointwise {n : ℕ} (c : Step6.Core n) (y : ℕ) (ρ : Env n) :
    (∃ d ∈ normalizeCore c, d.eval y ρ) ↔ imageBody c y ρ := by
  constructor
  · rintro ⟨d, hd, he⟩
    obtain ⟨i, hi, rfl⟩ := (mem_normalizeCore c d).mp hd
    exact (residue_refinement c y ρ).mp ⟨i, hi, he⟩
  · intro h
    obtain ⟨i, hi, he⟩ := (residue_refinement c y ρ).mpr h
    exact ⟨candidate c i, (mem_normalizeCore c _).mpr ⟨i, hi, rfl⟩, he⟩

theorem normalizeCore_correct {n : ℕ} (c : Step6.Core n) (ρ : Env n) :
    (∃ d ∈ normalizeCore c, ∃ y, d.eval y ρ) ↔ ∃ x, c.eval x ρ := by
  constructor
  · rintro ⟨d, hd, y, hy⟩
    exact (imageBody_exists_correct c ρ).mp
      ⟨y, (normalizeCore_pointwise c y ρ).mp ⟨d, hd, hy⟩⟩
  · intro h
    obtain ⟨y, hy⟩ := (imageBody_exists_correct c ρ).mpr h
    obtain ⟨d, hd, he⟩ := (normalizeCore_pointwise c y ρ).mpr hy
    exact ⟨d, hd, y, he⟩

structure Branch (n : ℕ) where
  guards : Yasuhara.Clause n
  core : Core n

namespace Branch

def eval {n : ℕ} (b : Branch n) (ρ : Env n) : Prop :=
  Yasuhara.clauseEval b.guards ρ ∧ ∃ y, b.core.eval y ρ

def toStep6 {n : ℕ} (b : Branch n) : Step6.Branch n := ⟨b.guards, b.core.toStep6⟩

theorem toStep6_correct {n : ℕ} (b : Branch n) (ρ : Env n) :
    b.toStep6.eval ρ ↔ b.eval ρ := by
  change (Yasuhara.clauseEval b.guards ρ ∧ ∃ y, b.core.toStep6.eval y ρ) ↔
    (Yasuhara.clauseEval b.guards ρ ∧ ∃ y, b.core.eval y ρ)
  simp only [Core.toStep6_correct]

end Branch

structure Output (n : ℕ) where
  pending : List (Branch n)
  independent : Yasuhara.DNF n

namespace Output

def eval {n : ℕ} (o : Output n) (ρ : Env n) : Prop :=
  (∃ b ∈ o.pending, b.eval ρ) ∨ Yasuhara.dnfEval o.independent ρ

def toStep6 {n : ℕ} (o : Output n) : Step6.Output n :=
  ⟨o.pending.map Branch.toStep6, o.independent⟩

theorem toStep6_correct {n : ℕ} (o : Output n) (ρ : Env n) :
    o.toStep6.eval ρ ↔ o.eval ρ := by
  simp [toStep6, Step6.Output.eval, eval, Branch.toStep6_correct]

theorem toStep6_bounded {n : ℕ} (o : Output n) : o.toStep6.Bounded := by
  intro b hb
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
  exact Core.toStep6_bounded c.core

end Output

def processBranch {n : ℕ} (b : Step6.Branch n) : List (Branch n) :=
  (normalizeCore b.core).map (fun c => ⟨b.guards, c⟩)

theorem mem_processBranch {n : ℕ} (b : Step6.Branch n) (d : Branch n) :
    d ∈ processBranch b ↔
      ∃ c ∈ normalizeCore b.core, (⟨b.guards, c⟩ : Branch n) = d := by
  simp only [processBranch, List.mem_map]

theorem processBranch_correct {n : ℕ} (b : Step6.Branch n) (ρ : Env n) :
    (∃ d ∈ processBranch b, d.eval ρ) ↔ b.eval ρ := by
  constructor
  · rintro ⟨d, hd, hg, y, hy⟩
    obtain ⟨c, hc, rfl⟩ := (mem_processBranch b d).mp hd
    exact ⟨hg, (normalizeCore_correct b.core ρ).mp ⟨c, hc, y, hy⟩⟩
  · rintro ⟨hg, hx⟩
    obtain ⟨c, hc, y, hy⟩ := (normalizeCore_correct b.core ρ).mpr hx
    exact ⟨⟨b.guards, c⟩, (mem_processBranch b _).mpr ⟨c, hc, rfl⟩, hg, y, hy⟩

theorem processBranch_guards {n : ℕ} (b : Step6.Branch n) (d : Branch n)
    (h : d ∈ processBranch b) : d.guards = b.guards := by
  obtain ⟨c, _, rfl⟩ := (mem_processBranch b d).mp h
  rfl

def step7 {n : ℕ} (o : Step6.Output n) : Output n :=
  ⟨o.pending.flatMap processBranch, o.independent⟩

theorem pending_correct {n : ℕ} (o : Step6.Output n) (ρ : Env n) :
    (∃ d ∈ (step7 o).pending, d.eval ρ) ↔ ∃ b ∈ o.pending, b.eval ρ := by
  constructor
  · rintro ⟨d, hd, he⟩
    obtain ⟨b, hb, hd⟩ := List.mem_flatMap.mp hd
    exact ⟨b, hb, (processBranch_correct b ρ).mp ⟨d, hd, he⟩⟩
  · rintro ⟨b, hb, he⟩
    obtain ⟨d, hd, he⟩ := (processBranch_correct b ρ).mpr he
    exact ⟨d, List.mem_flatMap.mpr ⟨b, hb, hd⟩, he⟩

theorem independent_unchanged {n : ℕ} (o : Step6.Output n) :
    (step7 o).independent = o.independent := rfl

theorem step7_correct {n : ℕ} (o : Step6.Output n) (ρ : Env n) :
    (step7 o).eval ρ ↔ o.eval ρ := by
  exact or_congr (pending_correct o ρ) Iff.rfl

theorem pending_provenance {n : ℕ} (o : Step6.Output n) (d : Branch n)
    (h : d ∈ (step7 o).pending) :
    ∃ b ∈ o.pending, d.guards = b.guards ∧ d.core ∈ normalizeCore b.core := by
  obtain ⟨b, hb, hd⟩ := List.mem_flatMap.mp h
  obtain ⟨c, hc, rfl⟩ := (mem_processBranch b d).mp hd
  exact ⟨b, hb, rfl, hc⟩

def render {n : ℕ} (o : Output n) : Formula n := Step6.render o.toStep6

theorem render_correct {n : ℕ} (o : Output n) (ρ : Env n) :
    (render o).eval ρ ↔ o.eval ρ :=
  (Step6.render_correct o.toStep6 ρ).trans (Output.toStep6_correct o ρ)

theorem render_quantifiers {n : ℕ} (o : Output n) :
    (render o).quantifierCount = o.pending.length := by
  simpa [render, Output.toStep6] using Step6.render_quantifiers o.toStep6

def firstSeven {n : ℕ} (q : QF (n + 1)) : Output n := step7 (Step6.firstSix q)

theorem firstSeven_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (firstSeven q).eval ρ ↔ ∃ x, q.eval (push x ρ) :=
  (step7_correct (Step6.firstSix q) ρ).trans (Step6.firstSix_correct q ρ)

theorem firstSeven_render_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (render (firstSeven q)).eval ρ ↔ ∃ x, q.eval (push x ρ) :=
  (render_correct (firstSeven q) ρ).trans (firstSeven_correct q ρ)

theorem firstSeven_closed_correct (q : QF 1) :
    (render (firstSeven q)).eval emptyEnv ↔ ∃ x, q.eval (push x emptyEnv) :=
  firstSeven_render_correct q emptyEnv

theorem firstSeven_bounded {n : ℕ} (q : QF (n + 1)) : (firstSeven q).toStep6.Bounded :=
  Output.toStep6_bounded _

theorem firstSeven_full_shape {n : ℕ} (q : QF (n + 1)) :
    (firstSeven q).toStep6.toStep5.WellFormed := Step6.Output.full_shape _

theorem zero_residue_image (L N y : ℕ) (hL : 0 < L) (h : Cong (L * N) y 0) :
    ∃ x, y = L * x := by
  have hh : Cong (L * N) y (L * 0) := by simpa using h
  obtain ⟨x, hx, _⟩ := (scaled_residue_image L N y 0 hL).mp hh
  exact ⟨x, hx⟩

theorem image_restriction_counterexample :
    Cong 3 1 1 ∧ ¬ Cong (2 * 3) 1 (2 * 1) := by decide

theorem unrestricted_scaled_counterexample :
    (∃ y : ℕ, Cong 3 y 1 ∧ 0 < y ∧ y < 2) ∧
      ¬ (∃ x : ℕ, Cong 3 (2 * x) 1 ∧ 0 < x ∧ x < 1) := by
  constructor
  · exact ⟨1, by decide, by decide, by decide⟩
  · omega

theorem multiple_residues_example :
    (Cong 4 (2 * 0) 0 ∧ Cong 4 (2 * 2) 0) ∧ ¬ Cong 4 (2 * 1) 0 := by decide

theorem inconsistent_residues_example (x : ℕ) : ¬ Cong 4 (2 * x) 1 := by
  intro h
  have hh : Cong 2 (2 * x) 1 := Paper.congruence_of_dvd (by decide : 2 ∣ 4) h
  simp [Cong] at hh

theorem modulus_one_example {n : ℕ} :
    (normalizeCore (⟨1, by decide, .zero, .succ .zero, .zero,
      ⟨1, by decide, 1, by decide, 0⟩⟩ : Step6.Core n)).length = 1 := rfl

theorem two_residue_branches {n : ℕ} :
    (normalizeCore (⟨1, by decide, .zero, .succ .zero, .zero,
      ⟨2, by decide, 4, by decide, 0⟩⟩ : Step6.Core n)).length = 2 := by
  simp only [normalizeCore, List.length_map]
  change ((List.finRange 4).filter (fun i => decide (Cong 4 (2 * i.val) 0))).length = 2
  decide

theorem rejected_congruence_example {n : ℕ} :
    normalizeCore (⟨1, by decide, .zero, .succ .zero, .zero,
      ⟨2, by decide, 4, by decide, 1⟩⟩ : Step6.Core n) = [] := by
  have h : residues (⟨1, by decide, .zero, .succ .zero, .zero,
      ⟨2, by decide, 4, by decide, 1⟩⟩ : Step6.Core n) = [] := by
    change (List.finRange 4).filter (fun i => decide (Cong 4 (2 * i.val) 1)) = []
    decide
  simp only [normalizeCore, h, List.map_nil]

end YuTong.Presburger.Yasuhara.Step7
