module

public import YasuharaStep1

/-!
# Explicit Yasuhara Step 2 (pp. 289–290, Exercises 14.25–14.29)

Collect the distinguished variable (index zero), cancel coefficients, move
congruence residuals, split residues, and redistribute conjunctions into DNF.
Independent guards live in scope n, so cannot mention the eliminated variable.
Dependent coefficients and moduli carry strict positivity proofs.
No elimination algorithm is called. Paper.linearize is reused as the existing
structural term collector, with its already proved evaluation equation.
Semantic correctness only; no Ps derivation or computability classification.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

namespace YuTong.Presburger.Yasuhara.Step2

/-- The existing structural collector realizes Step 2(a) exactly. -/
def collect {n : ℕ} (t : Term (n + 1)) : Paper.Linear n := Paper.linearize t

theorem collect_correct {n : ℕ} (t : Term (n + 1)) (x : ℕ) (ρ : Env n) :
    (collect t).coefficient * x + (collect t).rest.eval ρ = t.eval (push x ρ) :=
  Paper.linearize_correct t x ρ

/-- Embed an x-free term, shifting every free index past index zero. -/
def lift {n : ℕ} (t : Term n) : Term (n + 1) := t.rename Fin.succ

@[simp] theorem lift_correct {n : ℕ} (t : Term n) (x : ℕ) (ρ : Env n) :
    (lift t).eval (push x ρ) = t.eval ρ := by
  simpa [lift] using Term.eval_rename Fin.succ t (push x ρ)

def weighted {n : ℕ} (k : ℕ) (r : Term n) : Term (n + 1) :=
  .add (Term.scale k (.var 0)) (lift r)

@[simp] theorem weighted_correct {n : ℕ} (k : ℕ) (r : Term n)
    (x : ℕ) (ρ : Env n) :
    (weighted k r).eval (push x ρ) = k * x + r.eval ρ := by
  simp [weighted, Term.eval]

theorem collect_reconstruct {n : ℕ} (t : Term (n + 1)) (x : ℕ) (ρ : Env n) :
    (weighted (collect t).coefficient (collect t).rest).eval (push x ρ) =
      t.eval (push x ρ) := by
  rw [weighted_correct, collect_correct]

/-- The three dependent forms of Ex. 14.28, plus independent guards. -/
inductive NormalAtom (n : ℕ) where
  | guard : PositiveAtom n → NormalAtom n
  | upper : (k : ℕ) → 0 < k → Term n → Term n → NormalAtom n
  | lower : (k : ℕ) → 0 < k → Term n → Term n → NormalAtom n
  | residue : (k : ℕ) → 0 < k → (N : ℕ) → 0 < N → ℕ → NormalAtom n

namespace NormalAtom

def eval {n : ℕ} : NormalAtom n → ℕ → Env n → Prop
  | .guard a, _, ρ => a.eval ρ
  | .upper k _ r s, x, ρ => k * x + r.eval ρ < s.eval ρ
  | .lower k _ r s, x, ρ => r.eval ρ < k * x + s.eval ρ
  | .residue k _ N _ m, x, _ => Cong N (k * x) m

/-- A residue constant is always chosen below its modulus by our constructor. -/
def Bounded {n : ℕ} : NormalAtom n → Prop
  | .residue _ _ N _ m => m < N
  | _ => True

def render {n : ℕ} : NormalAtom n → PositiveAtom (n + 1)
  | .guard (.lt r s) => .lt (lift r) (lift s)
  | .guard (.cong N hN r s) => .cong N hN (lift r) (lift s)
  | .upper k _ r s => .lt (weighted k r) (lift s)
  | .lower k _ r s => .lt (lift r) (weighted k s)
  | .residue k _ N hN m => .cong N hN (Term.scale k (.var 0)) (Term.numeral m)

theorem render_correct {n : ℕ} (a : NormalAtom n) (x : ℕ) (ρ : Env n) :
    a.render.eval (push x ρ) ↔ a.eval x ρ := by
  cases a with
  | guard a =>
    cases a <;> simp [render, eval, PositiveAtom.eval, PositiveAtom.toAtom, Atom.eval]
  | upper k hk r s =>
    simp [render, eval, PositiveAtom.eval, PositiveAtom.toAtom, Atom.eval]
  | lower k hk r s =>
    simp [render, eval, PositiveAtom.eval, PositiveAtom.toAtom, Atom.eval]
  | residue k hk N hN m =>
    simp [render, eval, PositiveAtom.eval, PositiveAtom.toAtom, Atom.eval, Term.eval]

end NormalAtom

abbrev Clause (n : ℕ) := List (NormalAtom n)
abbrev DNF (n : ℕ) := List (Clause n)

def clauseEval {n : ℕ} (c : Clause n) (x : ℕ) (ρ : Env n) : Prop :=
  ∀ a ∈ c, a.eval x ρ

def dnfEval {n : ℕ} (d : DNF n) (x : ℕ) (ρ : Env n) : Prop :=
  ∃ c ∈ d, clauseEval c x ρ

def Bounded {n : ℕ} (d : DNF n) : Prop := ∀ c ∈ d, ∀ a ∈ c, a.Bounded

@[simp] theorem clauseEval_nil {n : ℕ} (x : ℕ) (ρ : Env n) :
    clauseEval [] x ρ := by simp [clauseEval]

@[simp] theorem clauseEval_cons {n : ℕ} (a : NormalAtom n) (c : Clause n)
    (x : ℕ) (ρ : Env n) :
    clauseEval (a :: c) x ρ ↔ a.eval x ρ ∧ clauseEval c x ρ := by
  simp [clauseEval]

@[simp] theorem clauseEval_append {n : ℕ} (c d : Clause n) (x : ℕ) (ρ : Env n) :
    clauseEval (c ++ d) x ρ ↔ clauseEval c x ρ ∧ clauseEval d x ρ := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (List.mem_append.mpr (Or.inl ha)),
      fun a ha => h a (List.mem_append.mpr (Or.inr ha))⟩
  · rintro ⟨hc, hd⟩ a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hc a ha
    · exact hd a ha

@[simp] theorem dnfEval_single {n : ℕ} (a : NormalAtom n) (x : ℕ) (ρ : Env n) :
    dnfEval [[a]] x ρ ↔ a.eval x ρ := by simp [dnfEval, clauseEval]

def distribute {n : ℕ} (d e : DNF n) : DNF n :=
  d.flatMap (fun c => e.map (fun b => c ++ b))

theorem distribute_correct {n : ℕ} (d e : DNF n) (x : ℕ) (ρ : Env n) :
    dnfEval (distribute d e) x ρ ↔ dnfEval d x ρ ∧ dnfEval e x ρ := by
  constructor
  · rintro ⟨c, hc, hv⟩
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hva, hvb⟩ := (clauseEval_append a b x ρ).mp hv
    exact ⟨⟨a, ha, hva⟩, ⟨b, hb, hvb⟩⟩
  · rintro ⟨⟨a, ha, hva⟩, ⟨b, hb, hvb⟩⟩
    refine ⟨a ++ b, ?_, (clauseEval_append a b x ρ).mpr ⟨hva, hvb⟩⟩
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

theorem distribute_bounded {n : ℕ} (d e : DNF n) (hd : Bounded d) (he : Bounded e) :
    Bounded (distribute d e) := by
  intro c hc a ha
  obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hc
  rcases List.mem_append.mp ha with ha | ha
  · exact hd b hb a ha
  · exact he b' hb' a ha

/-- Step 2(b): equality of coefficients yields an independent guard. -/
def less {n : ℕ} (a b : Paper.Linear n) : NormalAtom n :=
  if he : a.coefficient = b.coefficient then .guard (.lt a.rest b.rest)
  else if h : b.coefficient < a.coefficient then
    .upper (a.coefficient - b.coefficient) (by omega) a.rest b.rest
  else .lower (b.coefficient - a.coefficient) (by omega) a.rest b.rest

theorem less_correct {n : ℕ} (a b : Paper.Linear n) (x : ℕ) (ρ : Env n) :
    (less a b).eval x ρ ↔ a.value x ρ < b.value x ρ := by
  unfold less
  split
  · rename_i he
    simp [NormalAtom.eval, PositiveAtom.eval, PositiveAtom.toAtom, Atom.eval,
      Paper.Linear.value, he]
  · split
    · rename_i h
      exact (step2_greater a.coefficient b.coefficient x (a.rest.eval ρ)
        (b.rest.eval ρ) (by omega)).symm
    · rename_i h
      exact (step2_less a.coefficient b.coefficient x (a.rest.eval ρ)
        (b.rest.eval ρ) (by omega)).symm

theorem less_bounded {n : ℕ} (a b : Paper.Linear n) : (less a b).Bounded := by
  unfold less
  split
  · trivial
  · split <;> trivial

/-- Adding the same natural number preserves congruence. -/
theorem cong_add (N a b c : ℕ) (h : Cong N a b) : Cong N (a + c) (b + c) := by
  unfold Cong at h ⊢
  calc
    (a + c) % N = (a % N + c % N) % N := Nat.add_mod a c N
    _ = (b % N + c % N) % N := congrArg (fun z : ℕ => (z + c % N) % N) h
    _ = (b + c) % N := (Nat.add_mod b c N).symm

theorem complement_sum (N r : ℕ) (hN : 0 < N) : r + (N - 1) * r = N * r := by
  have h : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
  calc
    r + (N - 1) * r = (N - 1 + 1) * r := by ring
    _ = N * r := by rw [h]

theorem add_complement_mod (N a r : ℕ) (hN : 0 < N) :
    (a + r + (N - 1) * r) % N = a % N := by
  rw [Nat.add_assoc, complement_sum N r hN]
  simp [Nat.add_mod]

theorem cong_cancel (N a b c : ℕ) (hN : 0 < N) :
    Cong N (a + c) (b + c) ↔ Cong N a b := by
  constructor
  · intro h
    have hh := cong_add N (a + c) (b + c) ((N - 1) * c) h
    change (a + c + (N - 1) * c) % N = (b + c + (N - 1) * c) % N at hh
    change a % N = b % N
    simpa only [add_complement_mod N a c hN, add_complement_mod N b c hN] using hh
  · exact cong_add N a b c

/-- Step 2(c): no truncated subtraction of residual terms is used. -/
theorem move_residual (N u r s : ℕ) (hN : 0 < N) :
    Cong N (u + r) s ↔ Cong N u (s + (N - 1) * r) := by
  constructor
  · intro h
    have hh := cong_add N (u + r) s ((N - 1) * r) h
    change (u + r + (N - 1) * r) % N = (s + (N - 1) * r) % N at hh
    change u % N = (s + (N - 1) * r) % N
    simpa only [add_complement_mod N u r hN] using hh
  · intro h
    have hh := cong_add N u (s + (N - 1) * r) r h
    have he : s + (N - 1) * r + r = s + r + (N - 1) * r := by omega
    change (u + r) % N = (s + (N - 1) * r + r) % N at hh
    rw [he, add_complement_mod N s r hN] at hh
    exact hh

theorem congruence_greater (N a b x r s : ℕ) (hN : 0 < N) (h : b ≤ a) :
    Cong N (a * x + r) (b * x + s) ↔ Cong N ((a - b) * x + r) s := by
  have he : a * x + r = ((a - b) * x + r) + b * x := by
    calc
      a * x + r = ((a - b) + b) * x + r := by rw [Nat.sub_add_cancel h]
      _ = ((a - b) * x + r) + b * x := by ring
  rw [he, Nat.add_comm (b * x) s]
  exact cong_cancel N ((a - b) * x + r) s (b * x) hN

theorem congruence_less (N a b x r s : ℕ) (hN : 0 < N) (h : a ≤ b) :
    Cong N (a * x + r) (b * x + s) ↔ Cong N ((b - a) * x + s) r := by
  have hs : Cong N (a * x + r) (b * x + s) ↔
      Cong N (b * x + s) (a * x + r) := eq_comm
  exact hs.trans (congruence_greater N b a x s r hN h)

theorem split_residues (N u t : ℕ) (hN : 0 < N) :
    (∃ m ∈ List.range N, Cong N t m ∧ Cong N u m) ↔ Cong N u t := by
  constructor
  · rintro ⟨m, _, ht, hu⟩
    exact hu.trans ht.symm
  · intro h
    refine ⟨t % N, List.mem_range.mpr (Nat.mod_lt t hN), ?_, ?_⟩
    · exact (Nat.mod_mod t N).symm
    · exact h.trans (Nat.mod_mod t N).symm

/-- Immediate finite residue splitting; the guard remains in its own clause. -/
def splitCongruence {n : ℕ} (k : ℕ) (hk : 0 < k) (N : ℕ) (hN : 0 < N)
    (t : Term n) : DNF n :=
  (List.range N).map (fun m =>
    [.guard (.cong N hN t (Term.numeral m)), .residue k hk N hN m])

theorem splitCongruence_correct {n : ℕ} (k : ℕ) (hk : 0 < k)
    (N : ℕ) (hN : 0 < N) (t : Term n) (x : ℕ) (ρ : Env n) :
    dnfEval (splitCongruence k hk N hN t) x ρ ↔ Cong N (k * x) (t.eval ρ) := by
  have he : dnfEval (splitCongruence k hk N hN t) x ρ ↔
      ∃ m ∈ List.range N, Cong N (t.eval ρ) m ∧ Cong N (k * x) m := by
    simp [splitCongruence, dnfEval, clauseEval, NormalAtom.eval,
      PositiveAtom.eval, PositiveAtom.toAtom, Atom.eval]
  exact he.trans (split_residues N (k * x) (t.eval ρ) hN)

theorem splitCongruence_bounded {n : ℕ} (k : ℕ) (hk : 0 < k)
    (N : ℕ) (hN : 0 < N) (t : Term n) : Bounded (splitCongruence k hk N hN t) := by
  intro c hc a ha
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc
  rcases List.mem_cons.mp ha with ha | ha
  · subst a
    trivial
  · have he := List.mem_singleton.mp ha
    subst a
    exact List.mem_range.mp hm

def dependentCongruence {n : ℕ} (k : ℕ) (hk : 0 < k)
    (N : ℕ) (hN : 0 < N) (r s : Term n) : DNF n :=
  splitCongruence k hk N hN (.add s (Term.scale (N - 1) r))

theorem dependentCongruence_correct {n : ℕ} (k : ℕ) (hk : 0 < k)
    (N : ℕ) (hN : 0 < N) (r s : Term n) (x : ℕ) (ρ : Env n) :
    dnfEval (dependentCongruence k hk N hN r s) x ρ ↔
      Cong N (k * x + r.eval ρ) (s.eval ρ) := by
  unfold dependentCongruence
  rw [splitCongruence_correct]
  simpa only [Term.eval, Term.eval_scale] using
    (move_residual N (k * x) (r.eval ρ) (s.eval ρ) hN).symm

/-- Cancel x on both sides before applying the book's one-sided form. -/
def congruence {n : ℕ} (N : ℕ) (hN : 0 < N) (a b : Paper.Linear n) : DNF n :=
  if he : a.coefficient = b.coefficient then [[.guard (.cong N hN a.rest b.rest)]]
  else if h : b.coefficient < a.coefficient then
    dependentCongruence (a.coefficient - b.coefficient) (by omega) N hN a.rest b.rest
  else dependentCongruence (b.coefficient - a.coefficient) (by omega) N hN b.rest a.rest

theorem congruence_correct {n : ℕ} (N : ℕ) (hN : 0 < N)
    (a b : Paper.Linear n) (x : ℕ) (ρ : Env n) :
    dnfEval (congruence N hN a b) x ρ ↔ Cong N (a.value x ρ) (b.value x ρ) := by
  unfold congruence
  split
  · rename_i he
    rw [dnfEval_single]
    change Cong N (a.rest.eval ρ) (b.rest.eval ρ) ↔
      Cong N (a.coefficient * x + a.rest.eval ρ) (b.coefficient * x + b.rest.eval ρ)
    rw [he, Nat.add_comm (b.coefficient * x) (a.rest.eval ρ),
      Nat.add_comm (b.coefficient * x) (b.rest.eval ρ)]
    exact (cong_cancel N (a.rest.eval ρ) (b.rest.eval ρ) (b.coefficient * x) hN).symm
  · split
    · rename_i h
      rw [dependentCongruence_correct]
      exact (congruence_greater N a.coefficient b.coefficient x
        (a.rest.eval ρ) (b.rest.eval ρ) hN (by omega)).symm
    · rename_i h
      rw [dependentCongruence_correct]
      exact (congruence_less N a.coefficient b.coefficient x
        (a.rest.eval ρ) (b.rest.eval ρ) hN (by omega)).symm

theorem congruence_bounded {n : ℕ} (N : ℕ) (hN : 0 < N)
    (a b : Paper.Linear n) : Bounded (congruence N hN a b) := by
  unfold congruence
  split
  · simp [Bounded, NormalAtom.Bounded]
  · split <;> exact splitCongruence_bounded _ _ _ _ _

def atom {n : ℕ} : PositiveAtom (n + 1) → DNF n
  | .lt s t => [[less (collect s) (collect t)]]
  | .cong N hN s t => congruence N hN (collect s) (collect t)

theorem atom_correct {n : ℕ} (a : PositiveAtom (n + 1)) (x : ℕ) (ρ : Env n) :
    dnfEval (atom a) x ρ ↔ a.eval (push x ρ) := by
  cases a with
  | lt s t =>
    change dnfEval [[less (collect s) (collect t)]] x ρ ↔
      s.eval (push x ρ) < t.eval (push x ρ)
    rw [dnfEval_single, less_correct]
    simp only [Paper.Linear.value, collect_correct]
  | cong N hN s t =>
    change dnfEval (congruence N hN (collect s) (collect t)) x ρ ↔
      Cong N (s.eval (push x ρ)) (t.eval (push x ρ))
    rw [congruence_correct]
    simp only [Paper.Linear.value, collect_correct]

theorem atom_bounded {n : ℕ} (a : PositiveAtom (n + 1)) : Bounded (atom a) := by
  cases a with
  | lt s t => simpa [atom, Bounded] using less_bounded (collect s) (collect t)
  | cong N hN s t => exact congruence_bounded N hN (collect s) (collect t)

/-- Step 2(d): distribute all residue choices, retaining every independent guard. -/
def clause {n : ℕ} : Yasuhara.Clause (n + 1) → DNF n
  | [] => [[]]
  | a :: c => distribute (atom a) (clause c)

theorem clause_correct {n : ℕ} (c : Yasuhara.Clause (n + 1)) (x : ℕ) (ρ : Env n) :
    dnfEval (clause c) x ρ ↔ Yasuhara.clauseEval c (push x ρ) := by
  induction c with
  | nil => simp [clause, dnfEval, clauseEval]
  | cons a c ih =>
    rw [clause, distribute_correct, atom_correct, ih, Yasuhara.clauseEval_cons]

theorem clause_bounded {n : ℕ} (c : Yasuhara.Clause (n + 1)) : Bounded (clause c) := by
  induction c with
  | nil => simp [clause, Bounded]
  | cons a c ih => exact distribute_bounded (atom a) (clause c) (atom_bounded a) ih

def step2 {n : ℕ} (d : Yasuhara.DNF (n + 1)) : DNF n := d.flatMap clause

theorem step2_correct {n : ℕ} (d : Yasuhara.DNF (n + 1)) (x : ℕ) (ρ : Env n) :
    dnfEval (step2 d) x ρ ↔ Yasuhara.dnfEval d (push x ρ) := by
  constructor
  · rintro ⟨c, hc, hv⟩
    obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
    exact ⟨b, hb, (clause_correct b x ρ).mp ⟨c, hc, hv⟩⟩
  · rintro ⟨b, hb, hv⟩
    obtain ⟨c, hc, hv⟩ := (clause_correct b x ρ).mpr hv
    exact ⟨c, List.mem_flatMap.mpr ⟨b, hb, hc⟩, hv⟩

theorem step2_bounded {n : ℕ} (d : Yasuhara.DNF (n + 1)) : Bounded (step2 d) := by
  intro c hc a ha
  obtain ⟨b, _, hc⟩ := List.mem_flatMap.mp hc
  exact clause_bounded b c hc a ha

def render {n : ℕ} (d : DNF n) : Yasuhara.DNF (n + 1) :=
  d.map (fun c => c.map NormalAtom.render)

theorem render_correct {n : ℕ} (d : DNF n) (x : ℕ) (ρ : Env n) :
    Yasuhara.dnfEval (render d) (push x ρ) ↔ dnfEval d x ρ := by
  simp [render, Yasuhara.dnfEval, Yasuhara.clauseEval, dnfEval, clauseEval,
    NormalAtom.render_correct]

theorem step2_render_correct {n : ℕ} (d : Yasuhara.DNF (n + 1))
    (x : ℕ) (ρ : Env n) :
    Yasuhara.dnfEval (render (step2 d)) (push x ρ) ↔
      Yasuhara.dnfEval d (push x ρ) :=
  (render_correct (step2 d) x ρ).trans (step2_correct d x ρ)

theorem step2_positive {n : ℕ} (d : Yasuhara.DNF (n + 1)) :
    PositiveQF (dnfQF (render (step2 d))) := dnfQF_positive _

/-- The composed first two stages still preserve a quantified body. -/
def firstTwo {n : ℕ} (q : QF (n + 1)) : DNF n := step2 (step1 q)

theorem firstTwo_correct {n : ℕ} (q : QF (n + 1)) (x : ℕ) (ρ : Env n) :
    dnfEval (firstTwo q) x ρ ↔ q.eval (push x ρ) :=
  (step2_correct (step1 q) x ρ).trans (step1_correct q (push x ρ))

theorem firstTwo_bounded {n : ℕ} (q : QF (n + 1)) : Bounded (firstTwo q) :=
  step2_bounded (step1 q)

theorem firstTwo_exists_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (∃ x, dnfEval (firstTwo q) x ρ) ↔ ∃ x, q.eval (push x ρ) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (firstTwo_correct q x ρ).mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (firstTwo_correct q x ρ).mpr hx⟩

/-- Scope zero here means no parameters remain besides the distinguished x. -/
theorem firstTwo_closed_exists_correct (q : QF 1) :
    (∃ x, dnfEval (firstTwo q) x emptyEnv) ↔ ∃ x, q.eval (push x emptyEnv) :=
  firstTwo_exists_correct q emptyEnv

theorem collect_variable {n : ℕ} : collect (Term.var (0 : Fin (n + 1))) =
    (⟨1, .zero⟩ : Paper.Linear n) := rfl

theorem collect_parameter {n : ℕ} (i : Fin n) : collect (Term.var i.succ) =
    (⟨0, .var i⟩ : Paper.Linear n) := rfl

theorem collect_repeated {n : ℕ} :
    (collect (Term.add (.var (0 : Fin (n + 1))) (.succ (.var 0)))).coefficient = 2 := rfl

theorem equal_coefficients_guard {n : ℕ} (k : ℕ) (r s : Term n) :
    less ⟨k, r⟩ ⟨k, s⟩ = .guard (.lt r s) := by simp [less]

theorem equal_congruence_coefficients_guard {n : ℕ} (N : ℕ) (hN : 0 < N)
    (k : ℕ) (r s : Term n) :
    congruence N hN ⟨k, r⟩ ⟨k, s⟩ = [[.guard (.cong N hN r s)]] := by
  simp [congruence]

theorem split_modulus_one {n : ℕ} (k : ℕ) (hk : 0 < k) (t : Term n) :
    splitCongruence k hk 1 (by decide) t =
      [[.guard (.cong 1 (by decide) t (Term.numeral 0)),
        .residue k hk 1 (by decide) 0]] := rfl

theorem split_modulus_two {n : ℕ} (k : ℕ) (hk : 0 < k) (t : Term n) :
    splitCongruence k hk 2 (by decide) t =
      [[.guard (.cong 2 (by decide) t (Term.numeral 0)), .residue k hk 2 (by decide) 0],
       [.guard (.cong 2 (by decide) t (Term.numeral 1)), .residue k hk 2 (by decide) 1]] := rfl

theorem step2_empty {n : ℕ} : step2 ([] : Yasuhara.DNF (n + 1)) = [] := rfl

theorem step2_true {n : ℕ} : step2 ([[]] : Yasuhara.DNF (n + 1)) = [[]] := rfl

/-- Dropping the right residual changes truth even in the increasing branch. -/
theorem dropped_right_residual_counterexample :
    (0 * 0 + 1 < 1 * 0 + 2) ∧ ¬ (1 < (1 - 0) * (0 : ℕ)) := by decide

end YuTong.Presburger.Yasuhara.Step2
