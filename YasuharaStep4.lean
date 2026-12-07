module

public import YasuharaStep3

/-!
# Explicit Yasuhara Step 4

Book p. 291, Exercise 14.31 and Step 4 / Exercise 14.32.
The upper-target guard follows Exercise 14.31: t_j < S(t_i).
Step 4's repeated display reverses these indices; a counterexample is below.
Enumerate every candidate minimum upper and maximum lower target, with
positive guards expressing the required non-strict comparisons. Cartesian
distribution yields DNF with at most one bound in each direction. Ties remain
as separate branches. Empty lists preserve absence instead of becoming false.
This is a syntactic construction independent of the assignment. It does not
eliminate the existential quantifier or invoke an existing eliminator.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Yasuhara.Step4

/-- Finite nonempty lists have a minimum under every numeric evaluation. -/
theorem minimum_exists {α : Type} (f : α → ℕ) (ts : List α) (hne : ts ≠ []) :
    ∃ t ∈ ts, ∀ s ∈ ts, f t ≤ f s := by
  induction ts with
  | nil => exact False.elim (hne rfl)
  | cons a ts ih =>
    by_cases ht : ts = []
    · subst ts
      exact ⟨a, by simp, by simp⟩
    · obtain ⟨b, hb, hmin⟩ := ih ht
      by_cases hab : f a ≤ f b
      · refine ⟨a, by simp, ?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with hs | hs
        · subst s
          exact Nat.le_refl _
        · exact Nat.le_trans hab (hmin s hs)
      · refine ⟨b, List.mem_cons_of_mem a hb, ?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with hs | hs
        · subst s
          omega
        · exact hmin s hs

/-- Finite nonempty lists have a maximum under every numeric evaluation. -/
theorem maximum_exists {α : Type} (f : α → ℕ) (ts : List α) (hne : ts ≠ []) :
    ∃ t ∈ ts, ∀ s ∈ ts, f s ≤ f t := by
  induction ts with
  | nil => exact False.elim (hne rfl)
  | cons a ts ih =>
    by_cases ht : ts = []
    · subst ts
      exact ⟨a, by simp, by simp⟩
    · obtain ⟨b, hb, hmax⟩ := ih ht
      by_cases hab : f b ≤ f a
      · refine ⟨a, by simp, ?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with hs | hs
        · subst s
          exact Nat.le_refl _
        · exact Nat.le_trans (hmax s hs) hab
      · refine ⟨b, List.mem_cons_of_mem a hb, ?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with hs | hs
        · subst s
          omega
        · exact hmax s hs

/-- In the existing positive grammar, a ≤ b is written a < S(b). -/
def comparison {n : ℕ} (lower : Bool) (candidate other : Term n) : PositiveAtom n :=
  if lower then .lt other (.succ candidate) else .lt candidate (.succ other)

theorem comparison_correct {n : ℕ} (lower : Bool) (t s : Term n) (ρ : Env n) :
    (comparison lower t s).eval ρ ↔
      if lower then s.eval ρ ≤ t.eval ρ else t.eval ρ ≤ s.eval ρ := by
  cases lower <;>
    simp [comparison, PositiveAtom.eval, PositiveAtom.toAtom, Atom.eval, Term.eval]

def comparisonGuards {n : ℕ} (lower : Bool) (ts : List (Term n)) (t : Term n) :
    List (PositiveAtom n) := ts.map (comparison lower t)

theorem comparisonGuards_correct {n : ℕ} (lower : Bool) (ts : List (Term n))
    (t : Term n) (ρ : Env n) :
    Yasuhara.clauseEval (comparisonGuards lower ts t) ρ ↔
      ∀ s ∈ ts, if lower then s.eval ρ ≤ t.eval ρ else t.eval ρ ≤ s.eval ρ := by
  constructor
  · intro h s hs
    exact (comparison_correct lower t s ρ).mp
      (h _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
  · intro h a ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    exact (comparison_correct lower t s ρ).mpr (h s hs)

def boundEval {n : ℕ} (lower : Bool) : Option (Term n) → ℕ → Env n → Prop
  | none, _, _ => True
  | some t, v, ρ => if lower then t.eval ρ < v else v < t.eval ρ

structure Selection (n : ℕ) where
  guards : List (PositiveAtom n)
  target : Option (Term n)

namespace Selection

def eval {n : ℕ} (s : Selection n) (lower : Bool) (v : ℕ) (ρ : Env n) : Prop :=
  Yasuhara.clauseEval s.guards ρ ∧ boundEval lower s.target v ρ

end Selection

def candidate {n : ℕ} (lower : Bool) (ts : List (Term n)) (t : Term n) : Selection n :=
  ⟨comparisonGuards lower ts t, some t⟩

theorem candidate_correct {n : ℕ} (lower : Bool) (ts : List (Term n))
    (t : Term n) (v : ℕ) (ρ : Env n) :
    (candidate lower ts t).eval lower v ρ ↔
      (∀ s ∈ ts, if lower then s.eval ρ ≤ t.eval ρ else t.eval ρ ≤ s.eval ρ) ∧
        (if lower then t.eval ρ < v else v < t.eval ρ) := by
  simp only [candidate, Selection.eval, comparisonGuards_correct, boundEval]

/-- Enumerate syntactic candidates, not the minimum at a particular assignment. -/
def select {n : ℕ} (lower : Bool) : List (Term n) → List (Selection n)
  | [] => [⟨[], none⟩]
  | t :: ts => (t :: ts).map (candidate lower (t :: ts))

theorem candidate_mem {n : ℕ} (lower : Bool) (ts : List (Term n))
    (t : Term n) (ht : t ∈ ts) : candidate lower ts t ∈ select lower ts := by
  cases ts with
  | nil => simp at ht
  | cons a ts => exact List.mem_map.mpr ⟨t, ht, rfl⟩

theorem select_correct {n : ℕ} (lower : Bool) (ts : List (Term n)) (v : ℕ) (ρ : Env n) :
    (∃ s ∈ select lower ts, s.eval lower v ρ) ↔
      ∀ t ∈ ts, if lower then t.eval ρ < v else v < t.eval ρ := by
  cases ts with
  | nil => simp [select, Selection.eval, boundEval]
  | cons a ts =>
    constructor
    · rintro ⟨s, hs, hv⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      obtain ⟨hg, hb⟩ := (candidate_correct lower (a :: ts) t v ρ).mp hv
      intro u hu
      have htu := hg u hu
      cases lower <;> simp at htu hb ⊢ <;> omega
    · intro h
      cases lower with
      | false =>
        obtain ⟨t, ht, hm⟩ := minimum_exists (fun t : Term n => t.eval ρ) (a :: ts) (by simp)
        refine ⟨candidate false (a :: ts) t, candidate_mem false (a :: ts) t ht, ?_⟩
        exact (candidate_correct false (a :: ts) t v ρ).mpr ⟨hm, h t ht⟩
      | true =>
        obtain ⟨t, ht, hm⟩ := maximum_exists (fun t : Term n => t.eval ρ) (a :: ts) (by simp)
        refine ⟨candidate true (a :: ts) t, candidate_mem true (a :: ts) t ht, ?_⟩
        exact (candidate_correct true (a :: ts) t v ρ).mpr ⟨hm, h t ht⟩

/-- None occurs exactly for an absent input direction. -/
theorem select_absence {n : ℕ} (lower : Bool) (ts : List (Term n))
    (s : Selection n) (hs : s ∈ select lower ts) : s.target = none ↔ ts = [] := by
  cases ts with
  | nil =>
    simp only [select, List.mem_singleton] at hs
    subst s
    simp
  | cons a ts =>
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
    simp [candidate]

theorem select_target_mem {n : ℕ} (lower : Bool) (ts : List (Term n))
    (s : Selection n) (hs : s ∈ select lower ts) (t : Term n) (ht : s.target = some t) :
    t ∈ ts := by
  cases ts with
  | nil =>
    simp only [select, List.mem_singleton] at hs
    subst s
    cases ht
  | cons a ts =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
    have he : u = t := Option.some.inj ht
    simpa only [he] using hu

/-- Every extremal candidate remains available, including all ties. -/
theorem extremum_branch {n : ℕ} (lower : Bool) (ts : List (Term n))
    (t : Term n) (ht : t ∈ ts) (v : ℕ) (ρ : Env n)
    (hg : ∀ s ∈ ts, if lower then s.eval ρ ≤ t.eval ρ else t.eval ρ ≤ s.eval ρ)
    (hb : if lower then t.eval ρ < v else v < t.eval ρ) :
    ∃ s ∈ select lower ts, s.target = some t ∧ s.eval lower v ρ :=
  ⟨candidate lower ts t, candidate_mem lower ts t ht, rfl,
    (candidate_correct lower ts t v ρ).mpr ⟨hg, hb⟩⟩

structure Clause (n : ℕ) where
  guards : List (PositiveAtom n)
  coefficient : ℕ
  positive : 0 < coefficient
  residual : Term n
  upper : Option (Term n)
  lower : Option (Term n)
  congruence : Option Step3.Constraint

namespace Clause

def value {n : ℕ} (c : Clause n) (x : ℕ) (ρ : Env n) : ℕ :=
  c.coefficient * x + c.residual.eval ρ

def eval {n : ℕ} (c : Clause n) (x : ℕ) (ρ : Env n) : Prop :=
  Yasuhara.clauseEval c.guards ρ ∧ boundEval false c.upper (c.value x ρ) ρ ∧
    boundEval true c.lower (c.value x ρ) ρ ∧ Step3.optionalEval c.congruence x

end Clause

abbrev DNF (n : ℕ) := List (Clause n)

def dnfEval {n : ℕ} (d : DNF n) (x : ℕ) (ρ : Env n) : Prop := ∃ c ∈ d, c.eval x ρ

def makeClause {n : ℕ} (c : Step3.Clause n) (u l : Selection n) : Clause n :=
  ⟨c.guards ++ u.guards ++ l.guards, c.bounds.coefficient, c.bounds.positive,
    c.bounds.residual, u.target, l.target, c.congruence⟩

theorem makeClause_correct {n : ℕ} (c : Step3.Clause n) (u l : Selection n)
    (x : ℕ) (ρ : Env n) :
    (makeClause c u l).eval x ρ ↔ Yasuhara.clauseEval c.guards ρ ∧
      u.eval false (c.bounds.value x ρ) ρ ∧ l.eval true (c.bounds.value x ρ) ρ ∧
      Step3.optionalEval c.congruence x := by
  simp only [makeClause, Clause.eval, Clause.value, Step3.Bounds.value,
    Yasuhara.clauseEval_append, Selection.eval]
  tauto

def clause {n : ℕ} (c : Step3.Clause n) : DNF n :=
  (select false c.bounds.uppers).flatMap (fun u =>
    (select true c.bounds.lowers).map (makeClause c u))

theorem mem_clause {n : ℕ} (c : Step3.Clause n) (d : Clause n) :
    d ∈ clause c ↔ ∃ u ∈ select false c.bounds.uppers,
      ∃ l ∈ select true c.bounds.lowers, makeClause c u l = d := by
  constructor
  · intro hd
    obtain ⟨u, hu, hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨l, hl, he⟩ := List.mem_map.mp hd
    exact ⟨u, hu, l, hl, he⟩
  · rintro ⟨u, hu, l, hl, he⟩
    exact List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨l, hl, he⟩⟩

theorem clause_correct {n : ℕ} (c : Step3.Clause n) (x : ℕ) (ρ : Env n) :
    dnfEval (clause c) x ρ ↔ c.eval x ρ := by
  constructor
  · rintro ⟨d, hd, hv⟩
    obtain ⟨u, hu, l, hl, rfl⟩ := (mem_clause c d).mp hd
    obtain ⟨hg, huv, hlv, hc⟩ := (makeClause_correct c u l x ρ).mp hv
    exact ⟨hg, ⟨(select_correct false c.bounds.uppers (c.bounds.value x ρ) ρ).mp ⟨u, hu, huv⟩,
      (select_correct true c.bounds.lowers (c.bounds.value x ρ) ρ).mp ⟨l, hl, hlv⟩⟩, hc⟩
  · rintro ⟨hg, ⟨hu, hl⟩, hc⟩
    obtain ⟨u, hum, huv⟩ := (select_correct false c.bounds.uppers (c.bounds.value x ρ) ρ).mpr hu
    obtain ⟨l, hlm, hlv⟩ := (select_correct true c.bounds.lowers (c.bounds.value x ρ) ρ).mpr hl
    exact ⟨makeClause c u l, (mem_clause c _).mpr ⟨u, hum, l, hlm, rfl⟩,
      (makeClause_correct c u l x ρ).mpr ⟨hg, huv, hlv, hc⟩⟩

theorem clause_preserves_data {n : ℕ} (c : Step3.Clause n) (d : Clause n)
    (hd : d ∈ clause c) :
    d.coefficient = c.bounds.coefficient ∧ d.residual = c.bounds.residual ∧
      d.congruence = c.congruence := by
  obtain ⟨u, _, l, _, rfl⟩ := (mem_clause c d).mp hd
  exact ⟨rfl, rfl, rfl⟩

theorem clause_preserves_guards {n : ℕ} (c : Step3.Clause n) (d : Clause n)
    (hd : d ∈ clause c) (g : PositiveAtom n) (hg : g ∈ c.guards) : g ∈ d.guards := by
  obtain ⟨u, _, l, _, rfl⟩ := (mem_clause c d).mp hd
  simp only [makeClause, List.mem_append]
  tauto

theorem clause_absence {n : ℕ} (c : Step3.Clause n) (d : Clause n)
    (hd : d ∈ clause c) :
    (d.upper = none ↔ c.bounds.uppers = []) ∧ (d.lower = none ↔ c.bounds.lowers = []) := by
  obtain ⟨u, hu, l, hl, rfl⟩ := (mem_clause c d).mp hd
  exact ⟨select_absence false c.bounds.uppers u hu, select_absence true c.bounds.lowers l hl⟩

theorem clause_targets {n : ℕ} (c : Step3.Clause n) (d : Clause n)
    (hd : d ∈ clause c) :
    (∀ t, d.upper = some t → t ∈ c.bounds.uppers) ∧
      (∀ t, d.lower = some t → t ∈ c.bounds.lowers) := by
  obtain ⟨u, hu, l, hl, rfl⟩ := (mem_clause c d).mp hd
  exact ⟨fun t ht => select_target_mem false c.bounds.uppers u hu t ht,
    fun t ht => select_target_mem true c.bounds.lowers l hl t ht⟩

def step4 {n : ℕ} (d : Step3.DNF n) : DNF n := d.flatMap clause

theorem step4_correct {n : ℕ} (d : Step3.DNF n) (x : ℕ) (ρ : Env n) :
    dnfEval (step4 d) x ρ ↔ Step3.dnfEval d x ρ := by
  constructor
  · rintro ⟨c, hc, hv⟩
    obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
    exact ⟨b, hb, (clause_correct b x ρ).mp ⟨c, hc, hv⟩⟩
  · rintro ⟨b, hb, hv⟩
    obtain ⟨c, hc, hv⟩ := (clause_correct b x ρ).mpr hv
    exact ⟨c, List.mem_flatMap.mpr ⟨b, hb, hc⟩, hv⟩

theorem step4_bounded {n : ℕ} (d : Step3.DNF n)
    (h : ∀ c ∈ d, Step3.optionalBounded c.congruence) (c : Clause n) (hc : c ∈ step4 d) :
    Step3.optionalBounded c.congruence := by
  obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
  rw [(clause_preserves_data b c hc).2.2]
  exact h b hb

def targets {n : ℕ} : Option (Term n) → List (Term n)
  | none => []
  | some t => [t]

theorem targets_length {n : ℕ} (t : Option (Term n)) : (targets t).length ≤ 1 := by
  cases t <;> simp [targets]

theorem targets_correct {n : ℕ} (lower : Bool) (t : Option (Term n)) (v : ℕ) (ρ : Env n) :
    (∀ s ∈ targets t, if lower then s.eval ρ < v else v < s.eval ρ) ↔
      boundEval lower t v ρ := by
  cases t <;> simp [targets, boundEval]

/-- Return the selected bounds to the previous stage's representation. -/
def toStep3 {n : ℕ} (c : Clause n) : Step3.Clause n :=
  ⟨c.guards, ⟨c.coefficient, c.positive, c.residual, targets c.upper, targets c.lower⟩,
    c.congruence⟩

theorem toStep3_correct {n : ℕ} (c : Clause n) (x : ℕ) (ρ : Env n) :
    (toStep3 c).eval x ρ ↔ c.eval x ρ := by
  have hu := targets_correct false c.upper (c.value x ρ) ρ
  have hl := targets_correct true c.lower (c.value x ρ) ρ
  change (Yasuhara.clauseEval c.guards ρ ∧
    ((∀ s ∈ targets c.upper, c.value x ρ < s.eval ρ) ∧
     (∀ s ∈ targets c.lower, s.eval ρ < c.value x ρ)) ∧ Step3.optionalEval c.congruence x) ↔ _
  change (∀ s ∈ targets c.upper, c.value x ρ < s.eval ρ) ↔ boundEval false c.upper (c.value x ρ) ρ at hu
  change (∀ s ∈ targets c.lower, s.eval ρ < c.value x ρ) ↔ boundEval true c.lower (c.value x ρ) ρ at hl
  rw [hu, hl]
  simp only [Clause.eval, and_assoc]

theorem toStep3_shape {n : ℕ} (c : Clause n) :
    (toStep3 c).bounds.uppers.length ≤ 1 ∧ (toStep3 c).bounds.lowers.length ≤ 1 :=
  ⟨targets_length c.upper, targets_length c.lower⟩

def renderClause {n : ℕ} (c : Clause n) : Step2.Clause n := Step3.renderClause (toStep3 c)

theorem renderClause_correct {n : ℕ} (c : Clause n) (x : ℕ) (ρ : Env n) :
    Step2.clauseEval (renderClause c) x ρ ↔ c.eval x ρ :=
  (Step3.renderClause_correct (toStep3 c) x ρ).trans (toStep3_correct c x ρ)

def render {n : ℕ} (d : DNF n) : Step2.DNF n := d.map renderClause

theorem render_correct {n : ℕ} (d : DNF n) (x : ℕ) (ρ : Env n) :
    Step2.dnfEval (render d) x ρ ↔ dnfEval d x ρ := by
  simp [render, Step2.dnfEval, dnfEval, renderClause_correct]

def firstFour {n : ℕ} (q : QF (n + 1)) : DNF n := step4 (Step3.firstThree q)

theorem firstFour_correct {n : ℕ} (q : QF (n + 1)) (x : ℕ) (ρ : Env n) :
    dnfEval (firstFour q) x ρ ↔ q.eval (push x ρ) :=
  (step4_correct (Step3.firstThree q) x ρ).trans (Step3.firstThree_correct q x ρ)

theorem firstFour_bounded {n : ℕ} (q : QF (n + 1)) (c : Clause n) (hc : c ∈ firstFour q) :
    Step3.optionalBounded c.congruence :=
  step4_bounded (Step3.firstThree q) (Step3.step3_bounded (Step2.firstTwo q)) c hc

theorem firstFour_exists_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (∃ x, dnfEval (firstFour q) x ρ) ↔ ∃ x, q.eval (push x ρ) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (firstFour_correct q x ρ).mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (firstFour_correct q x ρ).mpr hx⟩

theorem firstFour_closed_exists_correct (q : QF 1) :
    (∃ x, dnfEval (firstFour q) x emptyEnv) ↔ ∃ x, q.eval (push x emptyEnv) :=
  firstFour_exists_correct q emptyEnv

theorem empty_dnf {n : ℕ} : step4 ([] : Step3.DNF n) = [] := rfl

theorem empty_selection {n : ℕ} (lower : Bool) :
    select lower ([] : List (Term n)) = [⟨[], none⟩] := rfl

theorem singleton_selection {n : ℕ} (lower : Bool) (t : Term n) :
    select lower [t] = [candidate lower [t] t] := rfl

theorem tied_candidates_kept {n : ℕ} (lower : Bool) (t : Term n) :
    select lower [t, t] = [candidate lower [t, t] t, candidate lower [t, t] t] := rfl

theorem empty_clause_keeps_absence {n : ℕ} :
    (clause (⟨[], Step3.Bounds.empty, none⟩ : Step3.Clause n)).map
      (fun c => (c.upper, c.lower, c.congruence)) = [(none, none, none)] := rfl

/-- v=2, targets 1 and 3: the printed maximum-upper guard admits a false clause. -/
theorem printed_upper_direction_counterexample :
    ¬ (((2 : ℕ) < 1 ∧ 2 < 3) ↔
      (((1 : ℕ) < 1 + 1 ∧ 3 < 1 + 1) ∧ 2 < 1) ∨
      (((1 : ℕ) < 3 + 1 ∧ 3 < 3 + 1) ∧ 2 < 3)) := by decide

end YuTong.Presburger.Yasuhara.Step4
