module

public import YasuharaStep5

/-!
# Explicit Yasuhara Step 6 (p. 292, Exercise 14.34)

Handle each missing-constraint case. Surviving cores have both strict bounds
and a congruence. Guards remain attached to their originating branch.
Congruence solvability uses Step 3's verified finite residue test; the separate
gcd-divisibility characterization is not asserted here. No complete eliminator
is invoked. The change of variable in the no-congruence case retains its image.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Yasuhara.Step6

theorem add_multiple_mod (N a q : ℕ) : (a + N * q) % N = a % N := by
  have hz : (N * q) % N = 0 := by
    rw [Nat.mul_mod]
    simp
  calc
    (a + N * q) % N = (a % N + (N * q) % N) % N := Nat.add_mod _ _ _
    _ = a % N := by rw [hz, Nat.add_zero, Nat.mod_mod]

theorem congruence_periodic (c : Step3.Constraint) (x q : ℕ) :
    c.eval (x + c.modulus * q) ↔ c.eval x := by
  have he : c.coefficient * (x + c.modulus * q) =
      c.coefficient * x + c.modulus * (c.coefficient * q) := by ring
  simp only [Step3.Constraint.eval, Cong, he, add_multiple_mod]

theorem lower_congruence (c : Step3.Constraint) (K r s : ℕ) (hK : 0 < K) :
    (∃ x, r < K * x + s ∧ c.eval x) ↔ ∃ x, c.eval x := by
  constructor
  · rintro ⟨x, _, hc⟩
    exact ⟨x, hc⟩
  · rintro ⟨a, ha⟩
    let x := a + c.modulus * (r + 1)
    have hN : r + 1 ≤ c.modulus * (r + 1) := by
      calc
        r + 1 = 1 * (r + 1) := by simp
        _ ≤ c.modulus * (r + 1) := Nat.mul_le_mul_right _ c.modulus_pos
    have hx : r < x := by dsimp [x]; omega
    have hm : x ≤ K * x := by
      calc
        x = 1 * x := by simp
        _ ≤ K * x := Nat.mul_le_mul_right _ hK
    exact ⟨x, by omega, (congruence_periodic c a (r + 1)).mpr ha⟩

theorem shifted_upper (K s t x : ℕ) :
    (K * x + (s + 1) < t + 1 ∧ 0 < K * x + (s + 1)) ↔ K * x + s < t := by omega

theorem unit_interval (r s t : ℕ) :
    (∃ x, x + s < t ∧ r < x + s) ↔ r + 1 < t ∧ s < t := by
  constructor
  · rintro ⟨x, hu, hl⟩
    exact (YuTong.Presburger.step6_unit_interval r s t).mp ⟨x, hl, hu⟩
  · intro h
    obtain ⟨x, hl, hu⟩ := (YuTong.Presburger.step6_unit_interval r s t).mpr h
    exact ⟨x, hu, hl⟩

/-- Congruence to zero specifies exactly the multiplication image. -/
theorem congruence_zero_image (K y : ℕ) : Cong K y 0 ↔ ∃ x, y = K * x := by
  constructor
  · intro h
    have hm : y % K = 0 := by simpa only [Cong, Nat.zero_mod] using h
    have hd := Nat.mod_add_div y K
    refine ⟨y / K, ?_⟩
    rw [hm, Nat.zero_add] at hd
    exact hd.symm
  · rintro ⟨x, rfl⟩
    unfold Cong
    rw [Nat.mul_mod]
    simp

theorem image_interval (K r s t : ℕ) :
    (∃ y, y + s < t ∧ r < y + s ∧ Cong K y 0) ↔
      ∃ x, K * x + s < t ∧ r < K * x + s := by
  constructor
  · rintro ⟨y, hu, hl, hc⟩
    obtain ⟨x, rfl⟩ := (congruence_zero_image K y).mp hc
    exact ⟨x, hu, hl⟩
  · rintro ⟨x, hu, hl⟩
    exact ⟨K * x, hu, hl, (congruence_zero_image K (K * x)).mpr ⟨x, rfl⟩⟩

/-- Every surviving existential has all three constraints. -/
structure Core (n : ℕ) where
  coefficient : ℕ
  positive : 0 < coefficient
  residual : Term n
  upper : Term n
  lower : Term n
  congruence : Step3.Constraint

namespace Core

def toBody {n : ℕ} (c : Core n) : Step5.Body n :=
  ⟨c.coefficient, c.positive, c.residual, some c.upper, some c.lower, some c.congruence⟩

def eval {n : ℕ} (c : Core n) (x : ℕ) (ρ : Env n) : Prop := c.toBody.eval x ρ

theorem full_shape {n : ℕ} (c : Core n) : c.toBody.hasConstraints = true := rfl

end Core

inductive Result (n : ℕ) where
  | discharged : Yasuhara.DNF n → Result n
  | pending : Core n → Result n

namespace Result

def eval {n : ℕ} : Result n → Env n → Prop
  | .discharged d, ρ => Yasuhara.dnfEval d ρ
  | .pending c, ρ => ∃ x, c.eval x ρ

def Bounded {n : ℕ} : Result n → Prop
  | .discharged _ => True
  | .pending c => c.congruence.Bounded

end Result

def testCongruence {n : ℕ} (c : Step3.Constraint) : Yasuhara.DNF n :=
  if Step3.solvable c.modulus c.coefficient c.residue then [[]] else []

theorem testCongruence_correct {n : ℕ} (c : Step3.Constraint) (ρ : Env n) :
    Yasuhara.dnfEval (testCongruence c) ρ ↔ ∃ x, c.eval x := by
  have h := Step3.solvable_correct c.modulus c.coefficient c.residue c.modulus_pos
  change _ ↔ ∃ x, Cong c.modulus (c.coefficient * x) c.residue
  cases he : Step3.solvable c.modulus c.coefficient c.residue <;>
    simp [testCongruence, he] at h ⊢ <;> tauto

def keepCore {n : ℕ} (b : Step5.Body n) (u l : Term n) (c : Step3.Constraint) : Core n :=
  ⟨b.coefficient, b.positive, b.residual, u, l, c⟩

def shiftCore {n : ℕ} (b : Step5.Body n) (u : Term n) (c : Step3.Constraint) : Core n :=
  ⟨b.coefficient, b.positive, .succ b.residual, .succ u, .zero, c⟩

def imageCore {n : ℕ} (b : Step5.Body n) (u l : Term n) : Core n :=
  ⟨1, by decide, b.residual, u, l, ⟨1, by decide, b.coefficient, b.positive, 0⟩⟩

theorem shiftCore_correct {n : ℕ} (b : Step5.Body n) (u : Term n)
    (c : Step3.Constraint) (ρ : Env n) :
    (∃ x, (shiftCore b u c).eval x ρ) ↔
      ∃ x, b.coefficient * x + b.residual.eval ρ < u.eval ρ ∧ c.eval x := by
  change (∃ x, b.coefficient * x + (b.residual.eval ρ + 1) < u.eval ρ + 1 ∧
    0 < b.coefficient * x + (b.residual.eval ρ + 1) ∧ c.eval x) ↔ _
  constructor
  · rintro ⟨x, hu, hl, hc⟩
    exact ⟨x, (shifted_upper _ _ _ _).mp ⟨hu, hl⟩, hc⟩
  · rintro ⟨x, hu, hc⟩
    obtain ⟨hu, hl⟩ := (shifted_upper _ _ _ _).mpr hu
    exact ⟨x, hu, hl, hc⟩

theorem imageCore_correct {n : ℕ} (b : Step5.Body n) (u l : Term n) (ρ : Env n) :
    (∃ x, (imageCore b u l).eval x ρ) ↔
      ∃ x, b.coefficient * x + b.residual.eval ρ < u.eval ρ ∧
        l.eval ρ < b.coefficient * x + b.residual.eval ρ := by
  simpa [imageCore, Core.eval, Core.toBody, Step5.Body.eval, Step5.Body.value,
    Step4.boundEval, Step3.optionalEval, Step3.Constraint.eval] using
    image_interval b.coefficient (l.eval ρ) (b.residual.eval ρ) (u.eval ρ)

/-- Includes the empty-body case so this function is total on arbitrary inputs. -/
def normalize {n : ℕ} (b : Step5.Body n) : Result n :=
  match b.upper, b.lower, b.congruence with
  | none, none, none => .discharged [[]]
  | some u, none, none => .discharged [[.lt b.residual u]]
  | none, some _, none => .discharged [[]]
  | none, none, some c => .discharged (testCongruence c)
  | none, some _, some c => .discharged (testCongruence c)
  | some u, none, some c => .pending (shiftCore b u c)
  | some u, some l, none =>
    if b.coefficient = 1 then .discharged [[.lt (.succ l) u, .lt b.residual u]]
    else .pending (imageCore b u l)
  | some u, some l, some c => .pending (keepCore b u l c)

theorem normalize_correct {n : ℕ} (b : Step5.Body n) (ρ : Env n) :
    (normalize b).eval ρ ↔ ∃ x, b.eval x ρ := by
  rcases b with ⟨K, hK, s, u, l, c⟩
  cases u with
  | none =>
    cases l with
    | none =>
      cases c with
      | none => simp [normalize, Result.eval, Step5.Body.eval, Step4.boundEval, Step3.optionalEval]
      | some c =>
        simpa [normalize, Result.eval, Step5.Body.eval, Step4.boundEval, Step3.optionalEval] using
          testCongruence_correct c ρ
    | some l =>
      cases c with
      | none =>
        have h := YuTong.Presburger.step6_lower K (l.eval ρ) (s.eval ρ) hK
        simpa [normalize, Result.eval, Step5.Body.eval, Step5.Body.value,
          Step4.boundEval, Step3.optionalEval] using (show True ↔ ∃ x, l.eval ρ < K * x + s.eval ρ from
            ⟨fun _ => h, fun _ => True.intro⟩)
      | some c =>
        have h := (testCongruence_correct c ρ).trans
          (lower_congruence c K (l.eval ρ) (s.eval ρ) hK).symm
        simpa [normalize, Result.eval, Step5.Body.eval, Step5.Body.value,
          Step4.boundEval, Step3.optionalEval] using h
  | some u =>
    cases l with
    | none =>
      cases c with
      | none =>
        simpa [normalize, Result.eval, Yasuhara.dnfEval, Yasuhara.clauseEval,
          PositiveAtom.eval, PositiveAtom.toAtom, Atom.eval,
          Step5.Body.eval, Step5.Body.value, Step4.boundEval, Step3.optionalEval] using
          (YuTong.Presburger.step6_upper K (s.eval ρ) (u.eval ρ)).symm
      | some c =>
        simpa [normalize, Result.eval, Step5.Body.eval, Step5.Body.value,
          Step4.boundEval, Step3.optionalEval] using
          shiftCore_correct (⟨K, hK, s, some u, none, some c⟩ : Step5.Body n) u c ρ
    | some l =>
      cases c with
      | none =>
        by_cases h : K = 1
        · simpa [normalize, h, Result.eval, Yasuhara.dnfEval, Yasuhara.clauseEval,
            PositiveAtom.eval, PositiveAtom.toAtom, Atom.eval, Term.eval,
            Step5.Body.eval, Step5.Body.value, Step4.boundEval, Step3.optionalEval] using
            (unit_interval (l.eval ρ) (s.eval ρ) (u.eval ρ)).symm
        · simpa [normalize, h, Result.eval, Step5.Body.eval, Step5.Body.value,
            Step4.boundEval, Step3.optionalEval] using
            imageCore_correct (⟨K, hK, s, some u, some l, none⟩ : Step5.Body n) u l ρ
      | some c =>
        rfl

theorem normalize_bounded {n : ℕ} (b : Step5.Body n)
    (hb : Step3.optionalBounded b.congruence) : (normalize b).Bounded := by
  rcases b with ⟨K, hK, s, u, l, c⟩
  by_cases h : K = 1
  all_goals
    cases u <;> cases l <;> cases c <;>
      simp_all [normalize, Result.Bounded, keepCore, shiftCore, imageCore,
        Step3.Constraint.Bounded, Step3.optionalBounded]

/-- Attach the original guards to a surviving full core. -/
structure Branch (n : ℕ) where
  guards : Yasuhara.Clause n
  core : Core n

namespace Branch

def toStep5 {n : ℕ} (b : Branch n) : Step5.Branch n := ⟨b.guards, b.core.toBody⟩

def eval {n : ℕ} (b : Branch n) (ρ : Env n) : Prop := b.toStep5.eval ρ

end Branch

structure Output (n : ℕ) where
  pending : List (Branch n)
  independent : Yasuhara.DNF n

namespace Output

def toStep5 {n : ℕ} (o : Output n) : Step5.Output n :=
  ⟨o.pending.map Branch.toStep5, o.independent⟩

def eval {n : ℕ} (o : Output n) (ρ : Env n) : Prop :=
  (∃ b ∈ o.pending, b.eval ρ) ∨ Yasuhara.dnfEval o.independent ρ

def Bounded {n : ℕ} (o : Output n) : Prop := ∀ b ∈ o.pending, b.core.congruence.Bounded

theorem toStep5_correct {n : ℕ} (o : Output n) (ρ : Env n) :
    o.toStep5.eval ρ ↔ o.eval ρ := by
  simp [toStep5, Step5.Output.eval, eval, Branch.eval]

theorem full_shape {n : ℕ} (o : Output n) : o.toStep5.WellFormed := by
  intro b hb
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
  exact Core.full_shape c.core

def merge {n : ℕ} (a b : Output n) : Output n :=
  ⟨a.pending ++ b.pending, a.independent ++ b.independent⟩

theorem merge_correct {n : ℕ} (a b : Output n) (ρ : Env n) :
    (merge a b).eval ρ ↔ a.eval ρ ∨ b.eval ρ := by
  constructor
  · rintro (⟨c, hc, he⟩ | hi)
    · rcases List.mem_append.mp hc with ha | hb
      · exact Or.inl (Or.inl ⟨c, ha, he⟩)
      · exact Or.inr (Or.inl ⟨c, hb, he⟩)
    · rcases (Yasuhara.dnfEval_append a.independent b.independent ρ).mp hi with ha | hb
      · exact Or.inl (Or.inr ha)
      · exact Or.inr (Or.inr hb)
  · rintro ((⟨c, hc, he⟩ | ha) | (⟨c, hc, he⟩ | hb))
    · exact Or.inl ⟨c, List.mem_append.mpr (Or.inl hc), he⟩
    · exact Or.inr ((Yasuhara.dnfEval_append a.independent b.independent ρ).mpr (Or.inl ha))
    · exact Or.inl ⟨c, List.mem_append.mpr (Or.inr hc), he⟩
    · exact Or.inr ((Yasuhara.dnfEval_append a.independent b.independent ρ).mpr (Or.inr hb))

theorem merge_bounded {n : ℕ} (a b : Output n) (ha : a.Bounded) (hb : b.Bounded) :
    (merge a b).Bounded := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact ha c hc
  · exact hb c hc

end Output

def attach {n : ℕ} (gs : Yasuhara.Clause n) : Result n → Output n
  | .discharged d => ⟨[], d.map (fun g => gs ++ g)⟩
  | .pending c => ⟨[⟨gs, c⟩], []⟩

theorem attach_correct {n : ℕ} (gs : Yasuhara.Clause n) (r : Result n) (ρ : Env n) :
    (attach gs r).eval ρ ↔ Yasuhara.clauseEval gs ρ ∧ r.eval ρ := by
  cases r with
  | discharged d =>
    have hm : Yasuhara.dnfEval (d.map (fun g => gs ++ g)) ρ ↔
        Yasuhara.clauseEval gs ρ ∧ Yasuhara.dnfEval d ρ := by
      constructor
      · rintro ⟨g, hg, he⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
        obtain ⟨hs, ha'⟩ := (Yasuhara.clauseEval_append gs a ρ).mp he
        exact ⟨hs, a, ha, ha'⟩
      · rintro ⟨hs, a, ha, he⟩
        exact ⟨gs ++ a, List.mem_map.mpr ⟨a, ha, rfl⟩,
          (Yasuhara.clauseEval_append gs a ρ).mpr ⟨hs, he⟩⟩
    simpa [attach, Output.eval, Result.eval] using hm
  | pending c =>
    simp [attach, Output.eval, Result.eval, Branch.eval, Branch.toStep5, Step5.Branch.eval, Core.eval]

theorem attach_bounded {n : ℕ} (gs : Yasuhara.Clause n) (r : Result n) (h : r.Bounded) :
    (attach gs r).Bounded := by
  cases r with
  | discharged d => simp [attach, Output.Bounded]
  | pending c => simpa [attach, Output.Bounded, Result.Bounded] using h

def processBranch {n : ℕ} (b : Step5.Branch n) : Output n := attach b.guards (normalize b.body)

theorem processBranch_correct {n : ℕ} (b : Step5.Branch n) (ρ : Env n) :
    (processBranch b).eval ρ ↔ b.eval ρ := by
  change (attach b.guards (normalize b.body)).eval ρ ↔
    Yasuhara.clauseEval b.guards ρ ∧ ∃ x, b.body.eval x ρ
  rw [attach_correct, normalize_correct]

theorem processBranch_bounded {n : ℕ} (b : Step5.Branch n)
    (h : Step3.optionalBounded b.body.congruence) : (processBranch b).Bounded :=
  attach_bounded b.guards (normalize b.body) (normalize_bounded b.body h)

def processBranches {n : ℕ} : List (Step5.Branch n) → Output n
  | [] => ⟨[], []⟩
  | b :: bs => Output.merge (processBranch b) (processBranches bs)

theorem processBranches_correct {n : ℕ} (bs : List (Step5.Branch n)) (ρ : Env n) :
    (processBranches bs).eval ρ ↔ ∃ b ∈ bs, b.eval ρ := by
  induction bs with
  | nil => simp [processBranches, Output.eval, Yasuhara.dnfEval]
  | cons b bs ih => simp [processBranches, Output.merge_correct, processBranch_correct, ih]

theorem processBranches_bounded {n : ℕ} (bs : List (Step5.Branch n))
    (h : ∀ b ∈ bs, Step3.optionalBounded b.body.congruence) : (processBranches bs).Bounded := by
  induction bs with
  | nil => simp [processBranches, Output.Bounded]
  | cons b bs ih =>
    exact Output.merge_bounded _ _ (processBranch_bounded b (h b (by simp)))
      (ih (fun c hc => h c (List.mem_cons_of_mem b hc)))

def step6 {n : ℕ} (o : Step5.Output n) : Output n :=
  Output.merge (processBranches o.pending) ⟨[], o.independent⟩

theorem step6_correct {n : ℕ} (o : Step5.Output n) (ρ : Env n) :
    (step6 o).eval ρ ↔ o.eval ρ := by
  rw [step6, Output.merge_correct, processBranches_correct]
  simp [Output.eval, Step5.Output.eval]

theorem step6_bounded {n : ℕ} (o : Step5.Output n) (h : o.Bounded) : (step6 o).Bounded :=
  Output.merge_bounded _ _ (processBranches_bounded o.pending h) (by simp [Output.Bounded])

def render {n : ℕ} (o : Output n) : Formula n := o.toStep5.render

theorem render_correct {n : ℕ} (o : Output n) (ρ : Env n) :
    (render o).eval ρ ↔ o.eval ρ :=
  (Step5.Output.render_correct o.toStep5 ρ).trans (Output.toStep5_correct o ρ)

theorem render_quantifiers {n : ℕ} (o : Output n) :
    (render o).quantifierCount = o.pending.length := by
  simpa [render, Output.toStep5] using Step5.Output.render_quantifiers o.toStep5

def firstSix {n : ℕ} (q : QF (n + 1)) : Output n := step6 (Step5.firstFive q)

theorem firstSix_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (firstSix q).eval ρ ↔ ∃ x, q.eval (push x ρ) :=
  (step6_correct (Step5.firstFive q) ρ).trans (Step5.firstFive_correct q ρ)

theorem firstSix_render_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (render (firstSix q)).eval ρ ↔ ∃ x, q.eval (push x ρ) :=
  (render_correct (firstSix q) ρ).trans (firstSix_correct q ρ)

theorem firstSix_closed_correct (q : QF 1) :
    (render (firstSix q)).eval emptyEnv ↔ ∃ x, q.eval (push x emptyEnv) :=
  firstSix_render_correct q emptyEnv

theorem firstSix_bounded {n : ℕ} (q : QF (n + 1)) : (firstSix q).Bounded :=
  step6_bounded (Step5.firstFive q) (Step5.firstFive_bounded q)

theorem firstSix_full_shape {n : ℕ} (q : QF (n + 1)) : (firstSix q).toStep5.WellFormed :=
  Output.full_shape _

theorem empty_body {n : ℕ} :
    normalize (⟨1, by decide, .zero, none, none, none⟩ : Step5.Body n) = .discharged [[]] := rfl

theorem impossible_congruence {n : ℕ} :
    testCongruence (n := n) ⟨2, by decide, 4, by decide, 1⟩ = [] := rfl

theorem modulus_one {n : ℕ} :
    testCongruence (n := n) ⟨1, by decide, 1, by decide, 0⟩ = [[]] := rfl

theorem zero_upper_has_no_witness (K s : ℕ) : ¬ ∃ x, K * x + s < 0 := by omega

theorem zero_coefficient_lower_counterexample : ¬ ∃ x : ℕ, 0 < 0 * x + 0 := by simp

theorem image_condition_counterexample :
    (∃ y : ℕ, 0 < y ∧ y < 2) ∧ ¬ (∃ x : ℕ, 0 < 2 * x ∧ 2 * x < 2) := by
  constructor
  · exact ⟨1, by decide, by decide⟩
  · omega

end YuTong.Presburger.Yasuhara.Step6
