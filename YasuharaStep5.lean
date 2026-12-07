module

public import YasuharaStep4

/-!
# Explicit Yasuhara Step 5 (p. 291, Exercise 14.33)

Distribute existence over the finite DNF. Factor each clause's x-independent
guards outside its own existential; never drop or mix guards between branches.
Clauses with no dependent constraints go into an independent positive DNF.
The remaining guarded branches contain one to three optional constraints.
Rendering constructs an actual Formula, with exactly one existential for each
pending branch. No missing-constraint solving or quantifier elimination is done.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Yasuhara.Step5

/-- Exercise 14.33's three possible dependent constraints, without guards. -/
structure Body (n : ℕ) where
  coefficient : ℕ
  positive : 0 < coefficient
  residual : Term n
  upper : Option (Term n)
  lower : Option (Term n)
  congruence : Option Step3.Constraint

namespace Body

def value {n : ℕ} (b : Body n) (x : ℕ) (ρ : Env n) : ℕ :=
  b.coefficient * x + b.residual.eval ρ

def eval {n : ℕ} (b : Body n) (x : ℕ) (ρ : Env n) : Prop :=
  Step4.boundEval false b.upper (b.value x ρ) ρ ∧
    Step4.boundEval true b.lower (b.value x ρ) ρ ∧ Step3.optionalEval b.congruence x

/-- Structural presence, not a semantic test for dependence or satisfiability. -/
def hasConstraints {n : ℕ} (b : Body n) : Bool :=
  match b.upper, b.lower, b.congruence with
  | none, none, none => false
  | _, _, _ => true

theorem hasConstraints_false_iff {n : ℕ} (b : Body n) :
    b.hasConstraints = false ↔ b.upper = none ∧ b.lower = none ∧ b.congruence = none := by
  rcases b with ⟨k, hk, r, u, l, c⟩
  cases u <;> cases l <;> cases c <;> simp [hasConstraints]

theorem empty_eval {n : ℕ} (b : Body n) (h : b.hasConstraints = false)
    (x : ℕ) (ρ : Env n) : b.eval x ρ := by
  obtain ⟨hu, hl, hc⟩ := (hasConstraints_false_iff b).mp h
  simp [eval, hu, hl, hc, Step4.boundEval, Step3.optionalEval]

def ofClause {n : ℕ} (c : Step4.Clause n) : Body n :=
  ⟨c.coefficient, c.positive, c.residual, c.upper, c.lower, c.congruence⟩

theorem ofClause_correct {n : ℕ} (c : Step4.Clause n) (x : ℕ) (ρ : Env n) :
    c.eval x ρ ↔ Yasuhara.clauseEval c.guards ρ ∧ (ofClause c).eval x ρ := Iff.rfl

def toStep4 {n : ℕ} (b : Body n) : Step4.Clause n :=
  ⟨[], b.coefficient, b.positive, b.residual, b.upper, b.lower, b.congruence⟩

theorem toStep4_correct {n : ℕ} (b : Body n) (x : ℕ) (ρ : Env n) :
    b.toStep4.eval x ρ ↔ b.eval x ρ := by
  simp [toStep4, Step4.Clause.eval, Step4.Clause.value, eval, value]

theorem ofClause_toStep4 {n : ℕ} (b : Body n) : ofClause b.toStep4 = b := by
  cases b
  rfl

end Body

/-- The guard belongs to this existential branch, not to the disjunction globally. -/
structure Branch (n : ℕ) where
  guards : List (PositiveAtom n)
  body : Body n

namespace Branch

def eval {n : ℕ} (b : Branch n) (ρ : Env n) : Prop :=
  Yasuhara.clauseEval b.guards ρ ∧ ∃ x, b.body.eval x ρ

def ofClause {n : ℕ} (c : Step4.Clause n) : Branch n := ⟨c.guards, Body.ofClause c⟩

theorem ofClause_correct {n : ℕ} (c : Step4.Clause n) (ρ : Env n) :
    (ofClause c).eval ρ ↔ ∃ x, c.eval x ρ := by
  constructor
  · rintro ⟨hg, x, hx⟩
    exact ⟨x, (Body.ofClause_correct c x ρ).mpr ⟨hg, hx⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨hg, hb⟩ := (Body.ofClause_correct c x ρ).mp hx
    exact ⟨hg, x, hb⟩

end Branch

/-- A separate DNF for fully independent clauses, plus guarded existentials. -/
structure Output (n : ℕ) where
  pending : List (Branch n)
  independent : Yasuhara.DNF n

namespace Output

def eval {n : ℕ} (o : Output n) (ρ : Env n) : Prop :=
  (∃ b ∈ o.pending, b.eval ρ) ∨ Yasuhara.dnfEval o.independent ρ

def WellFormed {n : ℕ} (o : Output n) : Prop :=
  ∀ b ∈ o.pending, b.body.hasConstraints = true

def Bounded {n : ℕ} (o : Output n) : Prop :=
  ∀ b ∈ o.pending, Step3.optionalBounded b.body.congruence

end Output

def pendingOf {n : ℕ} (c : Step4.Clause n) : Option (Branch n) :=
  if (Body.ofClause c).hasConstraints then some (Branch.ofClause c) else none

def independentOf {n : ℕ} (c : Step4.Clause n) : Option (Yasuhara.Clause n) :=
  if (Body.ofClause c).hasConstraints then none else some c.guards

theorem pendingOf_some {n : ℕ} (c : Step4.Clause n) (b : Branch n) :
    pendingOf c = some b ↔ (Body.ofClause c).hasConstraints = true ∧ Branch.ofClause c = b := by
  cases h : (Body.ofClause c).hasConstraints <;> simp [pendingOf, h]

theorem independentOf_some {n : ℕ} (c : Step4.Clause n) (g : Yasuhara.Clause n) :
    independentOf c = some g ↔ (Body.ofClause c).hasConstraints = false ∧ c.guards = g := by
  cases h : (Body.ofClause c).hasConstraints <;> simp [independentOf, h]

/-- Two stable finite filters; each source clause enters exactly one list. -/
def step5 {n : ℕ} (d : Step4.DNF n) : Output n :=
  ⟨d.filterMap pendingOf, d.filterMap independentOf⟩

theorem mem_pending {n : ℕ} (d : Step4.DNF n) (b : Branch n) :
    b ∈ (step5 d).pending ↔ ∃ c ∈ d,
      (Body.ofClause c).hasConstraints = true ∧ Branch.ofClause c = b := by
  simp only [step5, List.mem_filterMap, pendingOf_some]

theorem mem_independent {n : ℕ} (d : Step4.DNF n) (g : Yasuhara.Clause n) :
    g ∈ (step5 d).independent ↔ ∃ c ∈ d,
      (Body.ofClause c).hasConstraints = false ∧ c.guards = g := by
  simp only [step5, List.mem_filterMap, independentOf_some]

/-- Only the empty dependent body is discharged, using Nat's witness zero. -/
theorem independent_correct {n : ℕ} (c : Step4.Clause n)
    (h : (Body.ofClause c).hasConstraints = false) (ρ : Env n) :
    Yasuhara.clauseEval c.guards ρ ↔ ∃ x, c.eval x ρ := by
  constructor
  · intro hg
    exact ⟨0, (Body.ofClause_correct c 0 ρ).mpr ⟨hg, Body.empty_eval _ h 0 ρ⟩⟩
  · rintro ⟨x, hx⟩
    exact ((Body.ofClause_correct c x ρ).mp hx).1

theorem step5_correct {n : ℕ} (d : Step4.DNF n) (ρ : Env n) :
    (step5 d).eval ρ ↔ ∃ x, Step4.dnfEval d x ρ := by
  constructor
  · intro h
    rcases h with ⟨b, hb, hv⟩ | ⟨g, hg, hv⟩
    · obtain ⟨c, hc, _, rfl⟩ := (mem_pending d b).mp hb
      obtain ⟨x, hx⟩ := (Branch.ofClause_correct c ρ).mp hv
      exact ⟨x, c, hc, hx⟩
    · obtain ⟨c, hc, he, rfl⟩ := (mem_independent d g).mp hg
      obtain ⟨x, hx⟩ := (independent_correct c he ρ).mp hv
      exact ⟨x, c, hc, hx⟩
  · rintro ⟨x, c, hc, hv⟩
    cases he : (Body.ofClause c).hasConstraints with
    | true =>
      exact Or.inl ⟨Branch.ofClause c, (mem_pending d _).mpr ⟨c, hc, he, rfl⟩,
        (Branch.ofClause_correct c ρ).mpr ⟨x, hv⟩⟩
    | false =>
      exact Or.inr ⟨c.guards, (mem_independent d _).mpr ⟨c, hc, he, rfl⟩,
        (independent_correct c he ρ).mpr ⟨x, hv⟩⟩

theorem step5_wellFormed {n : ℕ} (d : Step4.DNF n) : (step5 d).WellFormed := by
  intro b hb
  obtain ⟨c, _, hh, rfl⟩ := (mem_pending d b).mp hb
  exact hh

theorem step5_bounded {n : ℕ} (d : Step4.DNF n)
    (h : ∀ c ∈ d, Step3.optionalBounded c.congruence) : (step5 d).Bounded := by
  intro b hb
  obtain ⟨c, hc, _, rfl⟩ := (mem_pending d b).mp hb
  exact h c hc

/-- Each pending branch retains precisely the original data and guards. -/
theorem pending_provenance {n : ℕ} (d : Step4.DNF n) (b : Branch n)
    (hb : b ∈ (step5 d).pending) :
    ∃ c ∈ d, b.guards = c.guards ∧ b.body.coefficient = c.coefficient ∧
      b.body.residual = c.residual ∧ b.body.upper = c.upper ∧
      b.body.lower = c.lower ∧ b.body.congruence = c.congruence := by
  obtain ⟨c, hc, _, rfl⟩ := (mem_pending d b).mp hb
  exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem independent_provenance {n : ℕ} (d : Step4.DNF n) (g : Yasuhara.Clause n)
    (hg : g ∈ (step5 d).independent) :
    ∃ c ∈ d, c.guards = g ∧ c.upper = none ∧ c.lower = none ∧ c.congruence = none := by
  obtain ⟨c, hc, he, hcg⟩ := (mem_independent d g).mp hg
  obtain ⟨hu, hl, hr⟩ := (Body.hasConstraints_false_iff (Body.ofClause c)).mp he
  exact ⟨c, hc, hcg, hu, hl, hr⟩

/-- Each clause is routed once, even if the same clause occurs repeatedly. -/
theorem partition_length {n : ℕ} (d : Step4.DNF n) :
    (step5 d).pending.length + (step5 d).independent.length = d.length := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    cases he : (Body.ofClause c).hasConstraints <;>
      simp [step5, pendingOf, independentOf, he] at ih ⊢ <;> omega

/-- Render a positive conjunction directly into the existing formula syntax. -/
def guardsFormula {n : ℕ} : Yasuhara.Clause n → Formula n
  | [] => .top
  | a :: gs => .conj (.atom a.toAtom) (guardsFormula gs)

theorem guardsFormula_correct {n : ℕ} (g : Yasuhara.Clause n) (ρ : Env n) :
    (guardsFormula g).eval ρ ↔ Yasuhara.clauseEval g ρ := by
  induction g with
  | nil => simp [guardsFormula, Formula.eval]
  | cons a gs ih =>
    simp only [guardsFormula, Formula.eval, Yasuhara.clauseEval_cons, PositiveAtom.eval, ih]

theorem guardsFormula_quantifiers {n : ℕ} (g : Yasuhara.Clause n) :
    (guardsFormula g).quantifierCount = 0 := by
  induction g with
  | nil => rfl
  | cons a gs ih => simp [guardsFormula, Formula.quantifierCount, ih]

def independentFormula {n : ℕ} : Yasuhara.DNF n → Formula n
  | [] => .bot
  | g :: gs => .disj (guardsFormula g) (independentFormula gs)

theorem independentFormula_correct {n : ℕ} (d : Yasuhara.DNF n) (ρ : Env n) :
    (independentFormula d).eval ρ ↔ Yasuhara.dnfEval d ρ := by
  induction d with
  | nil => simp [independentFormula, Formula.eval, Yasuhara.dnfEval]
  | cons g gs ih =>
    simp [independentFormula, Formula.eval, guardsFormula_correct, ih, Yasuhara.dnfEval]

theorem independentFormula_quantifiers {n : ℕ} (d : Yasuhara.DNF n) :
    (independentFormula d).quantifierCount = 0 := by
  induction d with
  | nil => rfl
  | cons g gs ih => simp [independentFormula, Formula.quantifierCount, guardsFormula_quantifiers, ih]

namespace Body

def render {n : ℕ} (b : Body n) : Formula (n + 1) :=
  guardsFormula ((Step4.renderClause b.toStep4).map Step2.NormalAtom.render)

theorem render_correct {n : ℕ} (b : Body n) (x : ℕ) (ρ : Env n) :
    b.render.eval (push x ρ) ↔ b.eval x ρ := by
  rw [render, guardsFormula_correct]
  have h : Yasuhara.clauseEval ((Step4.renderClause b.toStep4).map Step2.NormalAtom.render)
      (push x ρ) ↔ Step2.clauseEval (Step4.renderClause b.toStep4) x ρ := by
    simp [Yasuhara.clauseEval, Step2.clauseEval, Step2.NormalAtom.render_correct]
  exact h.trans ((Step4.renderClause_correct b.toStep4 x ρ).trans (toStep4_correct b x ρ))

theorem render_quantifiers {n : ℕ} (b : Body n) : b.render.quantifierCount = 0 :=
  guardsFormula_quantifiers _

end Body

namespace Branch

def render {n : ℕ} (b : Branch n) : Formula n :=
  .conj (guardsFormula b.guards) (.ex b.body.render)

theorem render_correct {n : ℕ} (b : Branch n) (ρ : Env n) :
    b.render.eval ρ ↔ b.eval ρ := by
  simp [render, Formula.eval, guardsFormula_correct, Body.render_correct, eval]

theorem render_quantifiers {n : ℕ} (b : Branch n) : b.render.quantifierCount = 1 := by
  simp [render, Formula.quantifierCount, guardsFormula_quantifiers, Body.render_quantifiers]

end Branch

def pendingFormula {n : ℕ} : List (Branch n) → Formula n
  | [] => .bot
  | b :: bs => .disj b.render (pendingFormula bs)

theorem pendingFormula_correct {n : ℕ} (bs : List (Branch n)) (ρ : Env n) :
    (pendingFormula bs).eval ρ ↔ ∃ b ∈ bs, b.eval ρ := by
  induction bs with
  | nil => simp [pendingFormula, Formula.eval]
  | cons b bs ih => simp [pendingFormula, Formula.eval, Branch.render_correct, ih]

theorem pendingFormula_quantifiers {n : ℕ} (bs : List (Branch n)) :
    (pendingFormula bs).quantifierCount = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [pendingFormula, Formula.quantifierCount, Branch.render_quantifiers, ih, Nat.add_comm]

namespace Output

def render {n : ℕ} (o : Output n) : Formula n :=
  .disj (pendingFormula o.pending) (independentFormula o.independent)

theorem render_correct {n : ℕ} (o : Output n) (ρ : Env n) :
    o.render.eval ρ ↔ o.eval ρ := by
  simp only [render, Formula.eval, pendingFormula_correct, independentFormula_correct, eval]

theorem render_quantifiers {n : ℕ} (o : Output n) :
    o.render.quantifierCount = o.pending.length := by
  simp [render, Formula.quantifierCount, pendingFormula_quantifiers, independentFormula_quantifiers]

end Output

theorem step5_render_correct {n : ℕ} (d : Step4.DNF n) (ρ : Env n) :
    (step5 d).render.eval ρ ↔ ∃ x, Step4.dnfEval d x ρ :=
  (Output.render_correct (step5 d) ρ).trans (step5_correct d ρ)

def firstFive {n : ℕ} (q : QF (n + 1)) : Output n := step5 (Step4.firstFour q)

theorem firstFive_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (firstFive q).eval ρ ↔ ∃ x, q.eval (push x ρ) :=
  (step5_correct (Step4.firstFour q) ρ).trans (Step4.firstFour_exists_correct q ρ)

theorem firstFive_render_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (firstFive q).render.eval ρ ↔ ∃ x, q.eval (push x ρ) :=
  (Output.render_correct (firstFive q) ρ).trans (firstFive_correct q ρ)

theorem firstFive_closed_correct (q : QF 1) :
    (firstFive q).render.eval emptyEnv ↔ ∃ x, q.eval (push x emptyEnv) :=
  firstFive_render_correct q emptyEnv

theorem firstFive_wellFormed {n : ℕ} (q : QF (n + 1)) : (firstFive q).WellFormed :=
  step5_wellFormed (Step4.firstFour q)

theorem firstFive_bounded {n : ℕ} (q : QF (n + 1)) : (firstFive q).Bounded :=
  step5_bounded (Step4.firstFour q) (Step4.firstFour_bounded q)

theorem empty_dnf {n : ℕ} : step5 ([] : Step4.DNF n) = ⟨[], []⟩ := rfl

theorem empty_clause_independent {n : ℕ} :
    step5 [(⟨[], 1, by decide, .zero, none, none, none⟩ : Step4.Clause n)] = ⟨[], [[]]⟩ := rfl

theorem guard_only_clause {n : ℕ} (gs : Yasuhara.Clause n) :
    step5 [(⟨gs, 1, by decide, .zero, none, none, none⟩ : Step4.Clause n)] = ⟨[], [gs]⟩ := rfl

theorem upper_only_pending {n : ℕ} (t : Term n) :
    (step5 [(⟨[], 1, by decide, .zero, some t, none, none⟩ : Step4.Clause n)]).pending.length = 1 := rfl

theorem congruence_only_pending {n : ℕ} (c : Step3.Constraint) :
    (step5 [(⟨[], 1, by decide, .zero, none, none, some c⟩ : Step4.Clause n)]).pending.length = 1 := rfl

/-- Combining guards from different branches would change the formula's truth. -/
theorem guard_mixing_counterexample :
    ¬ (((False ∧ ∃ _x : ℕ, True) ∨ (True ∧ ∃ _x : ℕ, False)) ↔
      ((False ∨ True) ∧ ∃ _x : ℕ, True ∨ False)) := by simp

end YuTong.Presburger.Yasuhara.Step5
