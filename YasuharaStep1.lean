module

public import Presburger

/-!
# Yasuhara's nine-step procedure: Step 1

Book p. 289, Step 1 and Exercises 14.23–14.24.
The input is the quantifier-free body at the current elimination site.
Output is an explicit list of conjunctions of positive strict-order/congruence
atoms. Negated congruence is expanded immediately using shifts 1,...,k-1.
Empty conjunction/disjunction denote true/false; in particular k=1 gives false.
This is a new staged construction, not a call to Paper.eliminate or toElementary.
Semantic correctness only: Ps derivations and Steps 2–9 remain separate.
Lean compilation and the configured axiom audit are required before acceptance.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

namespace YuTong.Presburger.Yasuhara

/-- The output grammar of Step 1 cannot express equality or negation. -/
inductive PositiveAtom (n : ℕ) where
  | lt : Term n → Term n → PositiveAtom n
  | cong : (k : ℕ) → 0 < k → Term n → Term n → PositiveAtom n

namespace PositiveAtom

def toAtom {n : ℕ} : PositiveAtom n → Atom n
  | .lt s t => .lt s t
  | .cong k hk s t => .cong k hk s t

def eval {n : ℕ} (a : PositiveAtom n) (ρ : Env n) : Prop := a.toAtom.eval ρ

theorem toAtom_paperSyntax {n : ℕ} (a : PositiveAtom n) :
    (Elementary.atom a.toAtom).PaperSyntax := by
  cases a <;> trivial

end PositiveAtom

abbrev Clause (n : ℕ) := List (PositiveAtom n)
abbrev DNF (n : ℕ) := List (Clause n)

def clauseEval {n : ℕ} (c : Clause n) (ρ : Env n) : Prop :=
  ∀ a ∈ c, a.eval ρ

def dnfEval {n : ℕ} (d : DNF n) (ρ : Env n) : Prop :=
  ∃ c ∈ d, clauseEval c ρ

@[simp] theorem clauseEval_nil {n : ℕ} (ρ : Env n) : clauseEval [] ρ := by
  simp [clauseEval]

@[simp] theorem clauseEval_cons {n : ℕ} (a : PositiveAtom n) (c : Clause n) (ρ : Env n) :
    clauseEval (a :: c) ρ ↔ a.eval ρ ∧ clauseEval c ρ := by
  simp [clauseEval]

@[simp] theorem clauseEval_append {n : ℕ} (c d : Clause n) (ρ : Env n) :
    clauseEval (c ++ d) ρ ↔ clauseEval c ρ ∧ clauseEval d ρ := by
  constructor
  · intro h
    constructor
    · intro a ha
      exact h a (List.mem_append.mpr (Or.inl ha))
    · intro a ha
      exact h a (List.mem_append.mpr (Or.inr ha))
  · rintro ⟨hc, hd⟩ a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hc a ha
    · exact hd a ha

@[simp] theorem dnfEval_nil {n : ℕ} (ρ : Env n) : ¬ dnfEval [] ρ := by
  simp [dnfEval]

@[simp] theorem dnfEval_true {n : ℕ} (ρ : Env n) : dnfEval [[]] ρ := by
  simp [dnfEval]

@[simp] theorem dnfEval_single {n : ℕ} (a : PositiveAtom n) (ρ : Env n) :
    dnfEval [[a]] ρ ↔ a.eval ρ := by
  simp [dnfEval]

@[simp] theorem dnfEval_append {n : ℕ} (d e : DNF n) (ρ : Env n) :
    dnfEval (d ++ e) ρ ↔ dnfEval d ρ ∨ dnfEval e ρ := by
  simp [dnfEval, List.mem_append, or_and_right, exists_or]

/-- Cartesian distribution, preserving every conjunct from both operands. -/
def distribute {n : ℕ} (d e : DNF n) : DNF n :=
  d.flatMap (fun c => e.map (fun b => c ++ b))

theorem distribute_correct {n : ℕ} (d e : DNF n) (ρ : Env n) :
    dnfEval (distribute d e) ρ ↔ dnfEval d ρ ∧ dnfEval e ρ := by
  constructor
  · rintro ⟨c, hc, hv⟩
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hva, hvb⟩ := (clauseEval_append a b ρ).mp hv
    exact ⟨⟨a, ha, hva⟩, ⟨b, hb, hvb⟩⟩
  · rintro ⟨⟨a, ha, hva⟩, ⟨b, hb, hvb⟩⟩
    refine ⟨a ++ b, ?_, (clauseEval_append a b ρ).mpr ⟨hva, hvb⟩⟩
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

/-- A positive shift smaller than the modulus cannot preserve a residue. -/
theorem shifted_residue_ne (k b j : ℕ) (hk : 0 < k) (hj : 0 < j) (hjk : j < k) :
    (b + j) % k ≠ b % k := by
  have hb : b % k < k := Nat.mod_lt b hk
  have he : (b + j) % k = (b % k + j) % k := by simp [Nat.add_mod]
  rw [he]
  by_cases hsum : b % k + j < k
  · rw [Nat.mod_eq_of_lt hsum]
    omega
  · have hr : b % k + j - k < k := by omega
    have hs : b % k + j = k + (b % k + j - k) := by omega
    rw [hs]
    have hm : (k + (b % k + j - k)) % k = b % k + j - k := by
      simp [Nat.mod_eq_of_lt hr]
    rw [hm]
    omega

/-- The one-sided shifted-residue expansion used by historical Step 1(a). -/
theorem not_cong_iff_shift (k a b : ℕ) (hk : 0 < k) :
    ¬ Cong k a b ↔ ∃ j : ℕ, 0 < j ∧ j < k ∧ Cong k a (b + j) := by
  have ha : a % k < k := Nat.mod_lt a hk
  have hb : b % k < k := Nat.mod_lt b hk
  constructor
  · intro h
    change a % k ≠ b % k at h
    by_cases hlt : b % k < a % k
    · have hj : 0 < a % k - b % k := by omega
      have hjk : a % k - b % k < k := by omega
      refine ⟨a % k - b % k, hj, hjk, ?_⟩
      unfold Cong
      have hs : b % k + (a % k - b % k) = a % k := by omega
      calc
        a % k = (b % k + (a % k - b % k)) % k := by rw [hs, Nat.mod_eq_of_lt ha]
        _ = (b + (a % k - b % k)) % k := by simp [Nat.add_mod]
    · have hj : 0 < k + a % k - b % k := by omega
      have hjk : k + a % k - b % k < k := by omega
      refine ⟨k + a % k - b % k, hj, hjk, ?_⟩
      unfold Cong
      have hs : b % k + (k + a % k - b % k) = k + a % k := by omega
      calc
        a % k = (b % k + (k + a % k - b % k)) % k := by
          rw [hs]
          simp
        _ = (b + (k + a % k - b % k)) % k := by simp [Nat.add_mod]
  · rintro ⟨j, hj, hjk, hs⟩ h
    exact shifted_residue_ne k b j hk hj hjk (hs.symm.trans h)

/-- Shift indices are j+1 for j in range(k-1), hence precisely 1,...,k-1. -/
def negativeCongruence {n : ℕ} (k : ℕ) (hk : 0 < k) (s t : Term n) : DNF n :=
  (List.range (k - 1)).map (fun j =>
    [PositiveAtom.cong k hk s (.add t (Term.numeral (j + 1)))])

theorem negativeCongruence_correct {n : ℕ} (k : ℕ) (hk : 0 < k)
    (s t : Term n) (ρ : Env n) :
    dnfEval (negativeCongruence k hk s t) ρ ↔ ¬ Cong k (s.eval ρ) (t.eval ρ) := by
  have he : dnfEval (negativeCongruence k hk s t) ρ ↔
      ∃ j : ℕ, j < k - 1 ∧ Cong k (s.eval ρ) (t.eval ρ + (j + 1)) := by
    simp [negativeCongruence, dnfEval, clauseEval, PositiveAtom.eval,
      PositiveAtom.toAtom, Atom.eval, Term.eval]
  rw [he, not_cong_iff_shift k (s.eval ρ) (t.eval ρ) hk]
  constructor
  · rintro ⟨j, hj, hv⟩
    exact ⟨j + 1, by omega, by omega, hv⟩
  · rintro ⟨j, hj, hjk, hv⟩
    refine ⟨j - 1, by omega, ?_⟩
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using hv

/-- Each literal is replaced before Boolean distribution, as in Step 1(a). -/
def literal {n : ℕ} (a : Atom n) (negated : Bool) : DNF n :=
  match a with
  | .eq s t =>
    if negated then [[.lt s t], [.lt t s]]
    else [[.lt s (.succ t), .lt t (.succ s)]]
  | .lt s t => if negated then [[.lt t (.succ s)]] else [[.lt s t]]
  | .cong k hk s t =>
    if negated then negativeCongruence k hk s t else [[.cong k hk s t]]

theorem literal_correct {n : ℕ} (a : Atom n) (negated : Bool) (ρ : Env n) :
    dnfEval (literal a negated) ρ ↔ if negated then ¬ a.eval ρ else a.eval ρ := by
  cases a with
  | eq s t =>
    cases negated with
    | false =>
      simpa [literal, dnfEval, clauseEval, PositiveAtom.eval, PositiveAtom.toAtom,
        Atom.eval, Term.eval] using (YuTong.Presburger.step1_eq (s.eval ρ) (t.eval ρ)).symm
    | true =>
      simp [literal, dnfEval, clauseEval, PositiveAtom.eval,
        PositiveAtom.toAtom, Atom.eval]
  | lt s t =>
    cases negated with
    | false =>
      simp [literal, PositiveAtom.eval, PositiveAtom.toAtom, Atom.eval]
    | true =>
      simp [literal, dnfEval, clauseEval, PositiveAtom.eval, PositiveAtom.toAtom,
        Atom.eval, Term.eval]
  | cong k hk s t =>
    cases negated <;>
      simp [literal, negativeCongruence_correct, PositiveAtom.eval,
        PositiveAtom.toAtom, Atom.eval]

/-- Polarity recursion pushes arbitrary Boolean negations to their literals. -/
def normalize {n : ℕ} : QF n → Bool → DNF n
  | .atom a, negated => literal a negated
  | .top, negated => if negated then [] else [[]]
  | .bot, negated => if negated then [[]] else []
  | .neg p, negated => normalize p (!negated)
  | .conj p q, negated =>
    if negated then normalize p true ++ normalize q true
    else distribute (normalize p false) (normalize q false)
  | .disj p q, negated =>
    if negated then distribute (normalize p true) (normalize q true)
    else normalize p false ++ normalize q false

theorem normalize_correct {n : ℕ} (q : QF n) (negated : Bool) (ρ : Env n) :
    dnfEval (normalize q negated) ρ ↔ if negated then ¬ q.eval ρ else q.eval ρ := by
  classical
  induction q generalizing negated with
  | atom a => exact literal_correct a negated ρ
  | top => cases negated <;> simp [normalize, QF.eval]
  | bot => cases negated <;> simp [normalize, QF.eval]
  | neg p ih =>
    cases negated with
    | false => simpa [normalize, QF.eval] using ih true
    | true => simpa [normalize, QF.eval] using ih false
  | conj p q ihp ihq =>
    cases negated with
    | false => simp [normalize, distribute_correct, QF.eval, ihp, ihq]
    | true =>
      change dnfEval (normalize p true ++ normalize q true) ρ ↔
        ¬ (p.eval ρ ∧ q.eval ρ)
      rw [dnfEval_append, ihp, ihq]
      change (¬ p.eval ρ ∨ ¬ q.eval ρ) ↔ ¬ (p.eval ρ ∧ q.eval ρ)
      tauto
  | disj p q ihp ihq =>
    cases negated <;> simp [normalize, distribute_correct, QF.eval, ihp, ihq]

/-- The explicit output B' of historical Step 1. -/
def step1 {n : ℕ} (q : QF n) : DNF n := normalize q false

theorem step1_correct {n : ℕ} (q : QF n) (ρ : Env n) :
    dnfEval (step1 q) ρ ↔ q.eval ρ := by
  simpa [step1] using normalize_correct q false ρ

/-- Reuse existing syntax at the interface without calling its eliminator. -/
def clauseQF {n : ℕ} (c : Clause n) : QF n :=
  Paper.allQF (c.map (fun a => QF.atom a.toAtom))

def dnfQF {n : ℕ} (d : DNF n) : QF n := Paper.anyQF (d.map clauseQF)

theorem clauseQF_correct {n : ℕ} (c : Clause n) (ρ : Env n) :
    (clauseQF c).eval ρ ↔ clauseEval c ρ := by
  simp [clauseQF, clauseEval, PositiveAtom.eval, QF.eval]

theorem dnfQF_correct {n : ℕ} (d : DNF n) (ρ : Env n) :
    (dnfQF d).eval ρ ↔ dnfEval d ρ := by
  simp [dnfQF, dnfEval, clauseQF_correct]

/-- An explicit no-equality/no-negation predicate for the rendered formula. -/
def PositiveQF {n : ℕ} : QF n → Prop
  | .atom (.eq _ _) => False
  | .atom (.lt _ _) => True
  | .atom (.cong _ _ _ _) => True
  | .top => True
  | .bot => True
  | .neg _ => False
  | .conj p q => PositiveQF p ∧ PositiveQF q
  | .disj p q => PositiveQF p ∧ PositiveQF q

theorem clauseQF_positive {n : ℕ} (c : Clause n) : PositiveQF (clauseQF c) := by
  induction c with
  | nil => trivial
  | cons a c ih =>
    change PositiveQF (.atom a.toAtom) ∧ PositiveQF (clauseQF c)
    refine ⟨?_, ih⟩
    cases a <;> trivial

theorem dnfQF_positive {n : ℕ} (d : DNF n) : PositiveQF (dnfQF d) := by
  induction d with
  | nil => trivial
  | cons c d ih => exact ⟨clauseQF_positive c, ih⟩

theorem step1_shape {n : ℕ} (q : QF n) : PositiveQF (dnfQF (step1 q)) :=
  dnfQF_positive (step1 q)

theorem step1_render_correct {n : ℕ} (q : QF n) (ρ : Env n) :
    (dnfQF (step1 q)).eval ρ ↔ q.eval ρ :=
  (dnfQF_correct (step1 q) ρ).trans (step1_correct q ρ)

/-- Step 1 preserves the existential subproblem; it does not remove its binder. -/
theorem step1_exists_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (∃ x : ℕ, dnfEval (step1 q) (push x ρ)) ↔ ∃ x : ℕ, q.eval (push x ρ) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (step1_correct q (push x ρ)).mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (step1_correct q (push x ρ)).mpr hx⟩

/-- Closed input is covered without introducing an artificial free variable. -/
theorem step1_closed_correct (q : QF 0) :
    dnfEval (step1 q) emptyEnv ↔ q.eval emptyEnv := step1_correct q emptyEnv

/-- Definitional regression checks for the output, including degenerate moduli. -/
theorem negativeCongruence_one {n : ℕ} (s t : Term n) :
    negativeCongruence 1 (by decide) s t = [] := rfl

theorem negativeCongruence_two {n : ℕ} (s t : Term n) :
    negativeCongruence 2 (by decide) s t =
      [[.cong 2 (by decide) s (.add t (Term.numeral 1))]] := rfl

theorem negativeCongruence_three {n : ℕ} (s t : Term n) :
    negativeCongruence 3 (by decide) s t =
      [[.cong 3 (by decide) s (.add t (Term.numeral 1))],
       [.cong 3 (by decide) s (.add t (Term.numeral 2))]] := rfl

theorem step1_equality {n : ℕ} (s t : Term n) :
    step1 (.atom (.eq s t)) = [[.lt s (.succ t), .lt t (.succ s)]] := rfl

theorem step1_disequality {n : ℕ} (s t : Term n) :
    step1 (.neg (.atom (.eq s t))) = [[.lt s t], [.lt t s]] := rfl

theorem step1_negated_lt {n : ℕ} (s t : Term n) :
    step1 (.neg (.atom (.lt s t))) = [[.lt t (.succ s)]] := rfl

theorem step1_double_negation {n : ℕ} (q : QF n) :
    step1 (.neg (.neg q)) = step1 q := rfl

theorem step1_top {n : ℕ} : step1 (QF.top : QF n) = [[]] := rfl

theorem step1_bot {n : ℕ} : step1 (QF.bot : QF n) = [] := rfl

/-- The desktop scan of p. 289 prints k+1. Including the shift k invalidates
the asserted complement: here congruence is true and its purported negation
would also be true. This tests that displayed endpoint, not the intended method. -/
theorem printed_step1_endpoint_counterexample :
    ¬ ((¬ Cong 2 0 0) ↔
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 + 1 ∧ Cong 2 0 (0 + j)) := by
  intro h
  have hr : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 + 1 ∧ Cong 2 0 (0 + j) :=
    ⟨2, by decide, by decide, by norm_num [Cong]⟩
  exact (h.mpr hr) rfl

end YuTong.Presburger.Yasuhara
