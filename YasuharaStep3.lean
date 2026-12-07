module

public import YasuharaStep2

/-!
# Explicit Yasuhara Step 3

Congruence systems reduce by common-modulus scaling and subtractive Euclidean
coefficient reduction. A bounded residue test decides solvability of the final
constraint. Products are used as common multiples, not necessarily lcms.
Bounds are scaled and shifted to one common coefficient AND residual term.
This implements Step 3's intermediate output, without eliminating x.
No existing quantifier eliminator is invoked. Semantic proofs only.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Yasuhara.Step3

/-- A numeric congruence with positive coefficient and modulus. -/
structure Constraint where
  coefficient : ℕ
  coefficient_pos : 0 < coefficient
  modulus : ℕ
  modulus_pos : 0 < modulus
  residue : ℕ

namespace Constraint

def eval (c : Constraint) (x : ℕ) : Prop := Cong c.modulus (c.coefficient * x) c.residue

def Bounded (c : Constraint) : Prop := c.residue < c.modulus

def unitConstraint : Constraint := ⟨1, by decide, 1, by decide, 0⟩

@[simp] theorem unitConstraint_correct (x : ℕ) : unitConstraint.eval x := by
  change (1 * x) % 1 = 0 % 1
  simp only [Nat.mod_one]

end Constraint

def resultEval : Option Constraint → ℕ → Prop
  | none, _ => False
  | some c, x => c.eval x

def rawEval (N : ℕ) : Option (ℕ × ℕ) → ℕ → Prop
  | none, _ => False
  | some p, x => Cong N (p.1 * x) p.2

/-- Change only the congruent summand, without recursively simplifying add_mod. -/
theorem replace_summand (N u v w : ℕ) (h : Cong N v w) :
    Cong N (u + v) (u + w) := by
  simpa only [Nat.add_comm u v, Nat.add_comm u w] using Step2.cong_add N v w u h

theorem subtract_coefficient (N a b r s x : ℕ) (hN : 0 < N) (hab : b ≤ a) :
    (Cong N (a * x) r ∧ Cong N (b * x) s) ↔
      (Cong N ((a - b) * x) (r + (N - 1) * s) ∧ Cong N (b * x) s) := by
  have he : a * x = (a - b) * x + b * x := by
    calc
      a * x = ((a - b) + b) * x := by rw [Nat.sub_add_cancel hab]
      _ = (a - b) * x + b * x := by ring
  constructor
  · rintro ⟨ha, hb⟩
    have hs := replace_summand N ((a - b) * x) (b * x) s hb
    have ht : Cong N ((a - b) * x + s) r := by
      rw [he] at ha
      exact hs.symm.trans ha
    exact ⟨(Step2.move_residual N ((a - b) * x) s r hN).mp ht, hb⟩
  · rintro ⟨ha, hb⟩
    have ht := (Step2.move_residual N ((a - b) * x) s r hN).mpr ha
    have hs := replace_summand N ((a - b) * x) (b * x) s hb
    refine ⟨?_, hb⟩
    rw [he]
    exact hs.trans ht

/-- Fuel bounds the sum of the two coefficients; each subtraction decreases it. -/
def reducePair : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _, _, _, _ => none
  | fuel + 1, N, a, r, b, s =>
    if a = 0 then
      if Cong N 0 r then some (b, s) else none
    else if b = 0 then
      if Cong N 0 s then some (a, r) else none
    else if b ≤ a then
      reducePair fuel N (a - b) (r + (N - 1) * s) b s
    else reducePair fuel N a r (b - a) (s + (N - 1) * r)

theorem reducePair_correct (fuel N : ℕ) (hN : 0 < N) (a r b s x : ℕ)
    (hf : a + b < fuel) :
    rawEval N (reducePair fuel N a r b s) x ↔
      Cong N (a * x) r ∧ Cong N (b * x) s := by
  induction fuel generalizing a r b s with
  | zero => omega
  | succ fuel ih =>
    by_cases ha : a = 0
    · subst a
      by_cases hr : Cong N 0 r
      · simp [reducePair, hr, rawEval]
      · simp [reducePair, hr, rawEval]
    · by_cases hb : b = 0
      · subst b
        by_cases hs : Cong N 0 s
        · simp [reducePair, ha, hs, rawEval]
        · simp [reducePair, ha, hs, rawEval]
      · by_cases hab : b ≤ a
        · rw [reducePair, ite_eq_right ha, ite_eq_right hb, ite_eq_left hab]
          exact (ih (a - b) (r + (N - 1) * s) b s (by omega)).trans
            (subtract_coefficient N a b r s x hN hab).symm
        · rw [reducePair, ite_eq_right ha, ite_eq_right hb, ite_eq_right hab]
          have hh := subtract_coefficient N b a s r x hN (by omega)
          have hi := ih a r (b - a) (s + (N - 1) * r) (by omega)
          exact hi.trans (by simpa only [and_comm] using hh.symm)

/-- Every solution has a representative below the positive modulus. -/
theorem reduce_argument (N k m x : ℕ) :
    Cong N (k * (x % N)) m ↔ Cong N (k * x) m := by
  unfold Cong
  have he : (k * (x % N)) % N = (k * x) % N := by
    calc
      (k * (x % N)) % N = (k % N * ((x % N) % N)) % N := Nat.mul_mod _ _ _
      _ = (k % N * (x % N)) % N := by rw [Nat.mod_mod]
      _ = (k * x) % N := (Nat.mul_mod _ _ _).symm
  rw [he]

def solvable (N k m : ℕ) : Bool :=
  (List.range N).any (fun x => decide (Cong N (k * x) m))

theorem solvable_correct (N k m : ℕ) (hN : 0 < N) :
    solvable N k m = true ↔ ∃ x, Cong N (k * x) m := by
  have he : solvable N k m = true ↔ ∃ x ∈ List.range N, Cong N (k * x) m := by
    simp [solvable]
  rw [he]
  constructor
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x % N, List.mem_range.mpr (Nat.mod_lt x hN), (reduce_argument N k m x).mpr hx⟩

/-- Normalize the residue and reject precisely the unsolvable raw constraints.
The zero-coefficient case is handled explicitly, without a hidden positivity assumption. -/
def finish (N : ℕ) (hN : 0 < N) : Option (ℕ × ℕ) → Option Constraint
  | none => none
  | some (0, m) => if Cong N 0 m then some Constraint.unitConstraint else none
  | some (k + 1, m) =>
    if solvable N (k + 1) m then some ⟨k + 1, by omega, N, hN, m % N⟩ else none

theorem finish_correct (N : ℕ) (hN : 0 < N) (p : Option (ℕ × ℕ)) (x : ℕ) :
    resultEval (finish N hN p) x ↔ rawEval N p x := by
  cases p with
  | none => rfl
  | some p =>
    rcases p with ⟨k, m⟩
    cases k with
    | zero =>
      by_cases h : Cong N 0 m <;> simp [finish, h, resultEval, rawEval]
    | succ k =>
      by_cases h : solvable N (k + 1) m = true
      · simp [finish, h, resultEval, rawEval, Constraint.eval, Cong]
      · have hn : ¬ Cong N ((k + 1) * x) m := by
          intro hx
          exact h ((solvable_correct N (k + 1) m hN).mpr ⟨x, hx⟩)
        simp [finish, h, resultEval, rawEval, hn]

theorem finish_bounded (N : ℕ) (hN : 0 < N) (p : Option (ℕ × ℕ))
    (c : Constraint) (hc : finish N hN p = some c) : c.Bounded := by
  cases p with
  | none => simp [finish] at hc
  | some p =>
    rcases p with ⟨k, m⟩
    cases k with
    | zero =>
      by_cases h : Cong N 0 m
      · simp [finish, h] at hc
        subst c
        change (0 : ℕ) < 1
        exact Nat.zero_lt_succ 0
      · simp [finish, h] at hc
    | succ k =>
      by_cases h : solvable N (k + 1) m = true
      · simp [finish, h] at hc
        subst c
        exact Nat.mod_lt m hN
      · simp [finish, h] at hc

theorem finish_has_solution (N : ℕ) (hN : 0 < N) (p : Option (ℕ × ℕ))
    (c : Constraint) (hc : finish N hN p = some c) : ∃ x, c.eval x := by
  cases p with
  | none => simp [finish] at hc
  | some p =>
    rcases p with ⟨k, m⟩
    cases k with
    | zero =>
      by_cases h : Cong N 0 m
      · simp [finish, h] at hc
        subst c
        exact ⟨0, Constraint.unitConstraint_correct 0⟩
      · simp [finish, h] at hc
    | succ k =>
      by_cases h : solvable N (k + 1) m = true
      · obtain ⟨x, hx⟩ := (solvable_correct N (k + 1) m hN).mp h
        have he := (finish_correct N hN (some (k + 1, m)) x).mpr hx
        rw [hc] at he
        exact ⟨x, he⟩
      · simp [finish, h] at hc

def pairRaw (c d : Constraint) : Option (ℕ × ℕ) :=
  let a := d.modulus * c.coefficient
  let b := c.modulus * d.coefficient
  reducePair (a + b + 1) (c.modulus * d.modulus)
    a (d.modulus * c.residue) b (c.modulus * d.residue)

theorem pairRaw_correct (c d : Constraint) (x : ℕ) :
    rawEval (c.modulus * d.modulus) (pairRaw c d) x ↔ c.eval x ∧ d.eval x := by
  unfold pairRaw
  rw [reducePair_correct _ _ (Nat.mul_pos c.modulus_pos d.modulus_pos) _ _ _ _ _ (by omega)]
  have hc := Paper.congruence_scale d.modulus c.modulus
    (c.coefficient * x) c.residue d.modulus_pos
  have hd := Paper.congruence_scale c.modulus d.modulus
    (d.coefficient * x) d.residue c.modulus_pos
  change (Cong (c.modulus * d.modulus) ((d.modulus * c.coefficient) * x)
      (d.modulus * c.residue) ∧
    Cong (c.modulus * d.modulus) ((c.modulus * d.coefficient) * x)
      (c.modulus * d.residue)) ↔ _
  simpa only [Constraint.eval, Nat.mul_assoc, Nat.mul_comm d.modulus c.modulus] using and_congr hc hd

def combine (c d : Constraint) : Option Constraint :=
  finish (c.modulus * d.modulus) (Nat.mul_pos c.modulus_pos d.modulus_pos) (pairRaw c d)

theorem combine_correct (c d : Constraint) (x : ℕ) :
    resultEval (combine c d) x ↔ c.eval x ∧ d.eval x :=
  (finish_correct _ _ _ x).trans (pairRaw_correct c d x)

theorem combine_bounded (c d e : Constraint) (he : combine c d = some e) : e.Bounded :=
  finish_bounded _ _ _ e he

theorem combine_has_solution (c d e : Constraint) (he : combine c d = some e) :
    ∃ x, e.eval x := finish_has_solution _ _ _ e he

def solve : List Constraint → Option Constraint
  | [] => some Constraint.unitConstraint
  | c :: cs => (solve cs).bind (fun d => combine c d)

theorem solve_correct (cs : List Constraint) (x : ℕ) :
    resultEval (solve cs) x ↔ ∀ c ∈ cs, c.eval x := by
  induction cs with
  | nil => simp [solve, resultEval]
  | cons c cs ih =>
    cases hs : solve cs with
    | none =>
      have hn : ¬ (∀ d ∈ cs, d.eval x) := by
        intro h
        have hh := ih.mpr h
        simp [hs, resultEval] at hh
      simp [solve, hs, resultEval, hn]
    | some d =>
      have hi : d.eval x ↔ ∀ e ∈ cs, e.eval x := by simpa [hs, resultEval] using ih
      simp [solve, hs, combine_correct, hi]

theorem solve_bounded (cs : List Constraint) (c : Constraint) (hc : solve cs = some c) :
    c.Bounded := by
  cases cs with
  | nil =>
    simp [solve] at hc
    subst c
    change (0 : ℕ) < 1
    exact Nat.zero_lt_succ 0
  | cons d ds =>
    cases hs : solve ds with
    | none => simp [solve, hs] at hc
    | some e =>
      simp only [solve, hs, Option.bind_some] at hc
      exact combine_bounded d e c hc

theorem solve_has_solution (cs : List Constraint) (c : Constraint) (hc : solve cs = some c) :
    ∃ x, c.eval x := by
  cases cs with
  | nil =>
    simp [solve] at hc
    subst c
    exact ⟨0, Constraint.unitConstraint_correct 0⟩
  | cons d ds =>
    cases hs : solve ds with
    | none => simp [solve, hs] at hc
    | some e =>
      simp only [solve, hs, Option.bind_some] at hc
      exact combine_has_solution d e c hc

theorem solve_none_iff (cs : List Constraint) :
    solve cs = none ↔ ¬ ∃ x, ∀ c ∈ cs, c.eval x := by
  constructor
  · intro hs
    rintro ⟨x, hx⟩
    have hh := (solve_correct cs x).mpr hx
    simp [hs, resultEval] at hh
  · intro hn
    cases hs : solve cs with
    | none => rfl
    | some c =>
      obtain ⟨x, hx⟩ := solve_has_solution cs c hs
      have hh : resultEval (solve cs) x := by simpa [hs, resultEval] using hx
      exact False.elim (hn ⟨x, (solve_correct cs x).mp hh⟩)

/-- A common coefficient and residual serve all upper AND lower bounds. -/
structure Bounds (n : ℕ) where
  coefficient : ℕ
  positive : 0 < coefficient
  residual : Term n
  uppers : List (Term n)
  lowers : List (Term n)

namespace Bounds

def value {n : ℕ} (b : Bounds n) (x : ℕ) (ρ : Env n) : ℕ :=
  b.coefficient * x + b.residual.eval ρ

def eval {n : ℕ} (b : Bounds n) (x : ℕ) (ρ : Env n) : Prop :=
  (∀ t ∈ b.uppers, b.value x ρ < t.eval ρ) ∧
  (∀ t ∈ b.lowers, t.eval ρ < b.value x ρ)

def empty {n : ℕ} : Bounds n := ⟨1, by decide, .zero, [], []⟩

@[simp] theorem empty_correct {n : ℕ} (x : ℕ) (ρ : Env n) :
    (empty : Bounds n).eval x ρ := by simp [empty, eval]

end Bounds

def raiseTarget {n : ℕ} (b : Bounds n) (k : ℕ) (r t : Term n) : Term n :=
  .add (Term.scale k t) (Term.scale b.coefficient r)

def freshTarget {n : ℕ} (b : Bounds n) (k : ℕ) (_r s : Term n) : Term n :=
  .add (Term.scale b.coefficient s) (Term.scale k b.residual)

def enlarge {n : ℕ} (b : Bounds n) (k : ℕ) (hk : 0 < k) (r : Term n) : Bounds n :=
  ⟨k * b.coefficient, Nat.mul_pos hk b.positive,
    .add (Term.scale k b.residual) (Term.scale b.coefficient r),
    b.uppers.map (raiseTarget b k r), b.lowers.map (raiseTarget b k r)⟩

theorem enlarge_value_old {n : ℕ} (b : Bounds n) (k : ℕ) (hk : 0 < k)
    (r : Term n) (x : ℕ) (ρ : Env n) :
    (enlarge b k hk r).value x ρ = k * b.value x ρ + b.coefficient * r.eval ρ := by
  simp only [enlarge, Bounds.value, Term.eval, Term.eval_scale]
  ring

theorem enlarge_value_new {n : ℕ} (b : Bounds n) (k : ℕ) (hk : 0 < k)
    (r : Term n) (x : ℕ) (ρ : Env n) :
    (enlarge b k hk r).value x ρ =
      b.coefficient * (k * x + r.eval ρ) + k * b.residual.eval ρ := by
  simp only [enlarge, Bounds.value, Term.eval, Term.eval_scale]
  ring

theorem raised_upper {n : ℕ} (b : Bounds n) (k : ℕ) (hk : 0 < k)
    (r t : Term n) (x : ℕ) (ρ : Env n) :
    (enlarge b k hk r).value x ρ < (raiseTarget b k r t).eval ρ ↔
      b.value x ρ < t.eval ρ := by
  rw [enlarge_value_old]
  simp only [raiseTarget, Term.eval, Term.eval_scale]
  have h := (mul_lt_mul_iff_of_pos_left hk : k * b.value x ρ < k * t.eval ρ ↔ b.value x ρ < t.eval ρ)
  omega

theorem raised_lower {n : ℕ} (b : Bounds n) (k : ℕ) (hk : 0 < k)
    (r t : Term n) (x : ℕ) (ρ : Env n) :
    (raiseTarget b k r t).eval ρ < (enlarge b k hk r).value x ρ ↔
      t.eval ρ < b.value x ρ := by
  rw [enlarge_value_old]
  simp only [raiseTarget, Term.eval, Term.eval_scale]
  have h := (mul_lt_mul_iff_of_pos_left hk : k * t.eval ρ < k * b.value x ρ ↔ t.eval ρ < b.value x ρ)
  omega

theorem fresh_upper {n : ℕ} (b : Bounds n) (k : ℕ) (hk : 0 < k)
    (r s : Term n) (x : ℕ) (ρ : Env n) :
    (enlarge b k hk r).value x ρ < (freshTarget b k r s).eval ρ ↔
      k * x + r.eval ρ < s.eval ρ := by
  rw [enlarge_value_new]
  simp only [freshTarget, Term.eval, Term.eval_scale]
  have h := (mul_lt_mul_iff_of_pos_left b.positive :
    b.coefficient * (k * x + r.eval ρ) < b.coefficient * s.eval ρ ↔ k * x + r.eval ρ < s.eval ρ)
  omega

theorem fresh_lower {n : ℕ} (b : Bounds n) (k : ℕ) (hk : 0 < k)
    (r s : Term n) (x : ℕ) (ρ : Env n) :
    (freshTarget b k r s).eval ρ < (enlarge b k hk r).value x ρ ↔
      s.eval ρ < k * x + r.eval ρ := by
  rw [enlarge_value_new]
  simp only [freshTarget, Term.eval, Term.eval_scale]
  have h := (mul_lt_mul_iff_of_pos_left b.positive :
    b.coefficient * s.eval ρ < b.coefficient * (k * x + r.eval ρ) ↔ s.eval ρ < k * x + r.eval ρ)
  omega

theorem enlarge_correct {n : ℕ} (b : Bounds n) (k : ℕ) (hk : 0 < k)
    (r : Term n) (x : ℕ) (ρ : Env n) :
    (enlarge b k hk r).eval x ρ ↔ b.eval x ρ := by
  change ((∀ t ∈ b.uppers.map (raiseTarget b k r), (enlarge b k hk r).value x ρ < t.eval ρ) ∧
    (∀ t ∈ b.lowers.map (raiseTarget b k r), t.eval ρ < (enlarge b k hk r).value x ρ)) ↔ _
  constructor
  · rintro ⟨hu, hl⟩
    constructor
    · intro t ht
      exact (raised_upper b k hk r t x ρ).mp
        (hu _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
    · intro t ht
      exact (raised_lower b k hk r t x ρ).mp
        (hl _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
  · rintro ⟨hu, hl⟩
    constructor
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      exact (raised_upper b k hk r s x ρ).mpr (hu s hs)
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      exact (raised_lower b k hk r s x ρ).mpr (hl s hs)

def insertBound {n : ℕ} (b : Bounds n) (lower : Bool) (k : ℕ) (hk : 0 < k)
    (r s : Term n) : Bounds n :=
  let e := enlarge b k hk r
  if lower then { e with lowers := freshTarget b k r s :: e.lowers }
  else { e with uppers := freshTarget b k r s :: e.uppers }

theorem insertBound_correct {n : ℕ} (b : Bounds n) (lower : Bool)
    (k : ℕ) (hk : 0 < k) (r s : Term n) (x : ℕ) (ρ : Env n) :
    (insertBound b lower k hk r s).eval x ρ ↔
      b.eval x ρ ∧ (if lower then s.eval ρ < k * x + r.eval ρ
        else k * x + r.eval ρ < s.eval ρ) := by
  have hu := fresh_upper b k hk r s x ρ
  have hl := fresh_lower b k hk r s x ρ
  have he := enlarge_correct b k hk r x ρ
  cases lower <;>
    simp [insertBound, Bounds.eval, Bounds.value] at hu hl he ⊢ <;> tauto

/-- Partition a clause before congruence solving; guards are never discarded. -/
structure Prepared (n : ℕ) where
  guards : List (PositiveAtom n)
  bounds : Bounds n
  congruences : List Constraint

namespace Prepared

def eval {n : ℕ} (p : Prepared n) (x : ℕ) (ρ : Env n) : Prop :=
  Yasuhara.clauseEval p.guards ρ ∧ p.bounds.eval x ρ ∧
    ∀ c ∈ p.congruences, c.eval x

def empty {n : ℕ} : Prepared n := ⟨[], Bounds.empty, []⟩

end Prepared

def insert {n : ℕ} (a : Step2.NormalAtom n) (p : Prepared n) : Prepared n :=
  match a with
  | .guard g => { p with guards := g :: p.guards }
  | .upper k hk r s => { p with bounds := insertBound p.bounds false k hk r s }
  | .lower k hk r s => { p with bounds := insertBound p.bounds true k hk s r }
  | .residue k hk N hN m => { p with congruences := ⟨k, hk, N, hN, m⟩ :: p.congruences }

theorem insert_correct {n : ℕ} (a : Step2.NormalAtom n) (p : Prepared n)
    (x : ℕ) (ρ : Env n) :
    (insert a p).eval x ρ ↔ a.eval x ρ ∧ p.eval x ρ := by
  cases a <;>
    simp [insert, Prepared.eval, Step2.NormalAtom.eval, Constraint.eval, insertBound_correct] <;> tauto

def prepare {n : ℕ} : Step2.Clause n → Prepared n
  | [] => Prepared.empty
  | a :: cs => insert a (prepare cs)

theorem prepare_correct {n : ℕ} (cs : Step2.Clause n) (x : ℕ) (ρ : Env n) :
    (prepare cs).eval x ρ ↔ Step2.clauseEval cs x ρ := by
  induction cs with
  | nil => simp [prepare, Prepared.empty, Prepared.eval]
  | cons a cs ih => rw [prepare, insert_correct, ih, Step2.clauseEval_cons]

structure Clause (n : ℕ) where
  guards : List (PositiveAtom n)
  bounds : Bounds n
  congruence : Option Constraint

/-- Here none means no congruence was present, rather than an inconsistent system. -/
def optionalEval : Option Constraint → ℕ → Prop
  | none, _ => True
  | some c, x => c.eval x

def optionalBounded : Option Constraint → Prop
  | none => True
  | some c => c.Bounded

namespace Clause

def eval {n : ℕ} (c : Clause n) (x : ℕ) (ρ : Env n) : Prop :=
  Yasuhara.clauseEval c.guards ρ ∧ c.bounds.eval x ρ ∧ optionalEval c.congruence x

end Clause

def clauseResultEval {n : ℕ} : Option (Clause n) → ℕ → Env n → Prop
  | none, _, _ => False
  | some c, x, ρ => c.eval x ρ

def finishClause {n : ℕ} (p : Prepared n) : Option (Clause n) :=
  match p.congruences with
  | [] => some ⟨p.guards, p.bounds, none⟩
  | c :: cs => (solve (c :: cs)).map (fun e => ⟨p.guards, p.bounds, some e⟩)

theorem finishClause_correct {n : ℕ} (p : Prepared n) (x : ℕ) (ρ : Env n) :
    clauseResultEval (finishClause p) x ρ ↔ p.eval x ρ := by
  cases hl : p.congruences with
  | nil => simp [finishClause, hl, clauseResultEval, Clause.eval, optionalEval, Prepared.eval]
  | cons c cs =>
    have hs := solve_correct (c :: cs) x
    cases h : solve (c :: cs) with
    | none =>
      have hn : ¬ (∀ d ∈ c :: cs, d.eval x) := by
        intro hh
        have he := hs.mpr hh
        simp [h, resultEval] at he
      simp only [finishClause, hl, h, Option.map_none, clauseResultEval, Prepared.eval]
      tauto
    | some e =>
      have he : e.eval x ↔ ∀ d ∈ c :: cs, d.eval x := by
        simpa [h, resultEval] using hs
      simp [finishClause, hl, h, clauseResultEval, Clause.eval, optionalEval, Prepared.eval, he]

def clause {n : ℕ} (c : Step2.Clause n) : Option (Clause n) := finishClause (prepare c)

theorem clause_correct {n : ℕ} (c : Step2.Clause n) (x : ℕ) (ρ : Env n) :
    clauseResultEval (clause c) x ρ ↔ Step2.clauseEval c x ρ :=
  (finishClause_correct (prepare c) x ρ).trans (prepare_correct c x ρ)

theorem clause_rejected {n : ℕ} (c : Step2.Clause n) (hc : clause c = none)
    (x : ℕ) (ρ : Env n) : ¬ Step2.clauseEval c x ρ := by
  intro h
  have hh := (clause_correct c x ρ).mpr h
  simp [hc, clauseResultEval] at hh

theorem clause_bounded {n : ℕ} (c : Step2.Clause n) (d : Clause n)
    (hd : clause c = some d) : optionalBounded d.congruence := by
  cases hl : (prepare c).congruences with
  | nil =>
    simp [clause, finishClause, hl] at hd
    subst d
    trivial
  | cons e es =>
    cases hs : solve (e :: es) with
    | none => simp [clause, finishClause, hl, hs] at hd
    | some f =>
      simp [clause, finishClause, hl, hs] at hd
      subst d
      exact solve_bounded (e :: es) f hs

abbrev DNF (n : ℕ) := List (Clause n)

def dnfEval {n : ℕ} (d : DNF n) (x : ℕ) (ρ : Env n) : Prop := ∃ c ∈ d, c.eval x ρ

def step3 {n : ℕ} (d : Step2.DNF n) : DNF n := d.filterMap clause

theorem step3_correct {n : ℕ} (d : Step2.DNF n) (x : ℕ) (ρ : Env n) :
    dnfEval (step3 d) x ρ ↔ Step2.dnfEval d x ρ := by
  constructor
  · rintro ⟨c, hc, hv⟩
    obtain ⟨b, hb, he⟩ := List.mem_filterMap.mp hc
    have hh : clauseResultEval (clause b) x ρ := by simpa [he, clauseResultEval] using hv
    exact ⟨b, hb, (clause_correct b x ρ).mp hh⟩
  · rintro ⟨b, hb, hv⟩
    have hh := (clause_correct b x ρ).mpr hv
    cases he : clause b with
    | none => simp [he, clauseResultEval] at hh
    | some c =>
      exact ⟨c, List.mem_filterMap.mpr ⟨b, hb, he⟩, by simpa [he, clauseResultEval] using hh⟩

theorem step3_bounded {n : ℕ} (d : Step2.DNF n) (c : Clause n) (hc : c ∈ step3 d) :
    optionalBounded c.congruence := by
  obtain ⟨b, _, he⟩ := List.mem_filterMap.mp hc
  exact clause_bounded b c he

def renderConstraint {n : ℕ} : Option Constraint → Step2.Clause n
  | none => []
  | some c => [.residue c.coefficient c.coefficient_pos c.modulus c.modulus_pos c.residue]

theorem renderConstraint_correct {n : ℕ} (c : Option Constraint) (x : ℕ) (ρ : Env n) :
    Step2.clauseEval (renderConstraint c) x ρ ↔ optionalEval c x := by
  cases c <;> simp [renderConstraint, optionalEval, Step2.clauseEval,
    Step2.NormalAtom.eval, Constraint.eval]

/-- Render the common-expression output back into the Step 2 grammar. -/
def renderClause {n : ℕ} (c : Clause n) : Step2.Clause n :=
  c.guards.map Step2.NormalAtom.guard ++
    c.bounds.uppers.map (fun t => .upper c.bounds.coefficient c.bounds.positive c.bounds.residual t) ++
    c.bounds.lowers.map (fun t => .lower c.bounds.coefficient c.bounds.positive t c.bounds.residual) ++
    renderConstraint c.congruence

theorem renderClause_correct {n : ℕ} (c : Clause n) (x : ℕ) (ρ : Env n) :
    Step2.clauseEval (renderClause c) x ρ ↔ c.eval x ρ := by
  simp only [renderClause, Step2.clauseEval_append, renderConstraint_correct]
  simp [Step2.clauseEval, Step2.NormalAtom.eval, Clause.eval, Yasuhara.clauseEval,
    Bounds.eval, Bounds.value, and_assoc]

def render {n : ℕ} (d : DNF n) : Step2.DNF n := d.map renderClause

theorem render_correct {n : ℕ} (d : DNF n) (x : ℕ) (ρ : Env n) :
    Step2.dnfEval (render d) x ρ ↔ dnfEval d x ρ := by
  simp [render, Step2.dnfEval, dnfEval, renderClause_correct]

def firstThree {n : ℕ} (q : QF (n + 1)) : DNF n := step3 (Step2.firstTwo q)

theorem firstThree_correct {n : ℕ} (q : QF (n + 1)) (x : ℕ) (ρ : Env n) :
    dnfEval (firstThree q) x ρ ↔ q.eval (push x ρ) :=
  (step3_correct (Step2.firstTwo q) x ρ).trans (Step2.firstTwo_correct q x ρ)

theorem firstThree_exists_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (∃ x, dnfEval (firstThree q) x ρ) ↔ ∃ x, q.eval (push x ρ) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (firstThree_correct q x ρ).mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (firstThree_correct q x ρ).mpr hx⟩

theorem firstThree_closed_exists_correct (q : QF 1) :
    (∃ x, dnfEval (firstThree q) x emptyEnv) ↔ ∃ x, q.eval (push x emptyEnv) :=
  firstThree_exists_correct q emptyEnv

theorem incompatible_parities :
    solve [⟨1, by decide, 2, by decide, 0⟩, ⟨1, by decide, 2, by decide, 1⟩] = none := rfl

theorem noncoprime_unsolvable :
    solve [⟨2, by decide, 4, by decide, 1⟩] = none := rfl

theorem compatible_noncoprime :
    (solve [⟨2, by decide, 4, by decide, 2⟩, ⟨3, by decide, 6, by decide, 3⟩]).isSome = true := rfl

theorem empty_system : solve [] = some Constraint.unitConstraint := rfl

theorem empty_dnf {n : ℕ} : step3 ([] : Step2.DNF n) = [] := rfl

theorem empty_clause_keeps_absence {n : ℕ} :
    (clause ([] : Step2.Clause n)).map (fun c => c.congruence) = some none := rfl

end YuTong.Presburger.Yasuhara.Step3
