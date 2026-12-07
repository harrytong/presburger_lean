module

public import YasuharaStep7

/-!
# Explicit Yasuhara Step 8 (pp. 292–293)

Construct the corrected finite residue-window formula on each Step 7 core.
Offsets are 1,...,N; the upper test is r+j<t, not the printed s+j<t.
Output is a positive Boolean expression over the remaining variables.
The base arithmetic Step 8 lemma is reused; no complete eliminator is invoked.
DNF reconstruction, context replacement, and iteration remain separate stages.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Yasuhara.Step8

/-- Positive extended syntax; no equality, negation, or quantifier constructor. -/
inductive Expr (n : ℕ) where
  | atom : PositiveAtom n → Expr n
  | top : Expr n
  | bot : Expr n
  | conj : Expr n → Expr n → Expr n
  | disj : Expr n → Expr n → Expr n

namespace Expr

def eval {n : ℕ} : Expr n → Env n → Prop
  | .atom a, ρ => a.eval ρ
  | .top, _ => True
  | .bot, _ => False
  | .conj p q, ρ => eval p ρ ∧ eval q ρ
  | .disj p q, ρ => eval p ρ ∨ eval q ρ

def toQF {n : ℕ} : Expr n → QF n
  | .atom a => .atom a.toAtom
  | .top => .top
  | .bot => .bot
  | .conj p q => .conj (toQF p) (toQF q)
  | .disj p q => .disj (toQF p) (toQF q)

theorem toQF_correct {n : ℕ} (e : Expr n) (ρ : Env n) :
    e.toQF.eval ρ ↔ e.eval ρ := by
  induction e with
  | atom a => rfl
  | top => rfl
  | bot => rfl
  | conj p q hp hq => exact and_congr hp hq
  | disj p q hp hq => exact or_congr hp hq

def toFormula {n : ℕ} : Expr n → Formula n
  | .atom a => .atom a.toAtom
  | .top => .top
  | .bot => .bot
  | .conj p q => .conj (toFormula p) (toFormula q)
  | .disj p q => .disj (toFormula p) (toFormula q)

theorem toFormula_correct {n : ℕ} (e : Expr n) (ρ : Env n) :
    e.toFormula.eval ρ ↔ e.eval ρ := by
  induction e with
  | atom a => rfl
  | top => rfl
  | bot => rfl
  | conj p q hp hq => exact and_congr hp hq
  | disj p q hp hq => exact or_congr hp hq

theorem toFormula_quantifiers {n : ℕ} (e : Expr n) :
    e.toFormula.quantifierCount = 0 := by
  induction e with
  | atom a => rfl
  | top => rfl
  | bot => rfl
  | conj p q hp hq => simp only [toFormula, Formula.quantifierCount, hp, hq, Nat.zero_add]
  | disj p q hp hq => simp only [toFormula, Formula.quantifierCount, hp, hq, Nat.zero_add]

/-- Finite disjunction, with false as its empty case. -/
def any {n : ℕ} : List (Expr n) → Expr n
  | [] => .bot
  | p :: ps => .disj p (any ps)

theorem any_correct {n : ℕ} (es : List (Expr n)) (ρ : Env n) :
    (any es).eval ρ ↔ ∃ e ∈ es, e.eval ρ := by
  induction es with
  | nil => simp [any, eval]
  | cons e es ih => simp [any, eval, ih]

theorem any_map_correct {n : ℕ} {α : Type} (xs : List α)
    (f : α → Expr n) (ρ : Env n) :
    (any (xs.map f)).eval ρ ↔ ∃ x ∈ xs, (f x).eval ρ := by
  rw [any_correct]
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact ⟨x, hx, hv⟩
  · rintro ⟨x, hx, hv⟩
    exact ⟨f x, List.mem_map.mpr ⟨x, hx, rfl⟩, hv⟩

theorem any_finRange_correct {n N : ℕ} (f : Fin N → Expr n) (ρ : Env n) :
    (any ((List.finRange N).map f)).eval ρ ↔ ∃ i : Fin N, (f i).eval ρ := by
  simp [any_map_correct]

def ofClause {n : ℕ} : Yasuhara.Clause n → Expr n
  | [] => .top
  | a :: gs => .conj (.atom a) (ofClause gs)

theorem ofClause_correct {n : ℕ} (gs : Yasuhara.Clause n) (ρ : Env n) :
    (ofClause gs).eval ρ ↔ clauseEval gs ρ := by
  induction gs with
  | nil => simp [ofClause, eval]
  | cons a gs ih => simp only [ofClause, eval, clauseEval_cons, ih]

def ofDNF {n : ℕ} (d : Yasuhara.DNF n) : Expr n := any (d.map ofClause)

theorem ofDNF_correct {n : ℕ} (d : Yasuhara.DNF n) (ρ : Env n) :
    (ofDNF d).eval ρ ↔ dnfEval d ρ := by
  simp only [ofDNF, any_map_correct, ofClause_correct, dnfEval]

/-- Evaluation of finite output syntax, not search over quantified witnesses. -/
def check {n : ℕ} (e : Expr n) (ρ : Env n) : Bool := e.toQF.check ρ

theorem check_correct {n : ℕ} (e : Expr n) (ρ : Env n) :
    e.check ρ = true ↔ e.eval ρ :=
  (QF.check_correct e.toQF ρ).trans (toQF_correct e ρ)

end Expr

def offsetTerm {n N : ℕ} (i : Fin N) : Term n := Term.numeral (i.val + 1)

theorem offsetTerm_eval {n N : ℕ} (i : Fin N) (ρ : Env n) :
    (offsetTerm i).eval ρ = i.val + 1 := Term.eval_numeral _ _

theorem offset_bounds {N : ℕ} (i : Fin N) : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ N := by
  have h := i.isLt
  omega

/-- Every integer offset from 1 through N occurs, including the endpoint N. -/
theorem offset_coverage {N j : ℕ} (hj : 1 ≤ j) (hN : j ≤ N) :
    ∃ i : Fin N, i.val + 1 = j := by
  refine ⟨⟨j - 1, by omega⟩, ?_⟩
  dsimp
  omega

def smallCase {n : ℕ} (c : Step7.Core n) : Expr n :=
  .conj (.atom (.lt c.lower c.residual))
    (.atom (.lt (.add c.residual (Term.numeral c.residue)) c.upper))

def windowCase {n : ℕ} (c : Step7.Core n) (i : Fin c.modulus) : Expr n :=
  .conj (.atom (.lt c.residual (.succ c.lower)))
    (.conj (.atom (.lt (.add c.lower (offsetTerm i)) c.upper))
      (.atom (.cong c.modulus c.modulus_pos (.add c.lower (offsetTerm i))
        (.add c.residual (Term.numeral c.residue)))))

theorem smallCase_correct {n : ℕ} (c : Step7.Core n) (ρ : Env n) :
    (smallCase c).eval ρ ↔
      c.lower.eval ρ < c.residual.eval ρ ∧ c.residual.eval ρ + c.residue < c.upper.eval ρ := by
  simp [smallCase, Expr.eval, PositiveAtom.eval, PositiveAtom.toAtom, Atom.eval,
    Term.eval, Term.eval_numeral]

theorem windowCase_correct {n : ℕ} (c : Step7.Core n) (i : Fin c.modulus) (ρ : Env n) :
    (windowCase c i).eval ρ ↔
      c.residual.eval ρ ≤ c.lower.eval ρ ∧
        c.lower.eval ρ + (i.val + 1) < c.upper.eval ρ ∧
        Cong c.modulus (c.lower.eval ρ + (i.val + 1)) (c.residual.eval ρ + c.residue) := by
  have hs : c.residual.eval ρ < c.lower.eval ρ + 1 ↔
      c.residual.eval ρ ≤ c.lower.eval ρ := by omega
  simp only [windowCase, Expr.eval, PositiveAtom.eval, PositiveAtom.toAtom, Atom.eval,
    Term.eval, offsetTerm_eval, Term.eval_numeral, hs]

theorem window_exists_correct {n : ℕ} (c : Step7.Core n) (ρ : Env n) :
    (∃ i : Fin c.modulus, (windowCase c i).eval ρ) ↔
      c.residual.eval ρ ≤ c.lower.eval ρ ∧
        ∃ i : Fin c.modulus, c.lower.eval ρ + (i.val + 1) < c.upper.eval ρ ∧
          Cong c.modulus (c.lower.eval ρ + (i.val + 1)) (c.residual.eval ρ + c.residue) := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨hs, hu, hc⟩ := (windowCase_correct c i ρ).mp hi
    exact ⟨hs, i, hu, hc⟩
  · rintro ⟨hs, i, hu, hc⟩
    exact ⟨i, (windowCase_correct c i ρ).mpr ⟨hs, hu, hc⟩⟩

def eliminateCore {n : ℕ} (c : Step7.Core n) : Expr n :=
  .disj (smallCase c) (Expr.any ((List.finRange c.modulus).map (windowCase c)))

theorem core_normal {n : ℕ} (c : Step7.Core n) (ρ : Env n) :
    Normal c.modulus c.residue (c.lower.eval ρ) (c.residual.eval ρ) (c.upper.eval ρ) ↔
      ∃ y, c.eval y ρ := by
  constructor
  · rintro ⟨y, hc, hl, hu⟩
    exact ⟨y, hu, hl, hc⟩
  · rintro ⟨y, hu, hl, hc⟩
    exact ⟨y, hc, hl, hu⟩

theorem eliminateCore_window {n : ℕ} (c : Step7.Core n) (ρ : Env n) :
    (eliminateCore c).eval ρ ↔
      correctedStep8 c.modulus c.residue (c.lower.eval ρ) (c.residual.eval ρ) (c.upper.eval ρ) := by
  exact or_congr (smallCase_correct c ρ)
    ((Expr.any_finRange_correct (windowCase c) ρ).trans (window_exists_correct c ρ))

theorem eliminateCore_correct {n : ℕ} (c : Step7.Core n) (ρ : Env n) :
    (eliminateCore c).eval ρ ↔ ∃ y, c.eval y ρ :=
  (eliminateCore_window c ρ).trans
    ((YuTong.Presburger.step8_correct c.modulus c.residue (c.lower.eval ρ)
      (c.residual.eval ρ) (c.upper.eval ρ) c.modulus_pos c.residue_lt).symm.trans
        (core_normal c ρ))

theorem eliminateCore_quantifiers {n : ℕ} (c : Step7.Core n) :
    (eliminateCore c).toFormula.quantifierCount = 0 := Expr.toFormula_quantifiers _

def processBranch {n : ℕ} (b : Step7.Branch n) : Expr n :=
  .conj (Expr.ofClause b.guards) (eliminateCore b.core)

theorem processBranch_correct {n : ℕ} (b : Step7.Branch n) (ρ : Env n) :
    (processBranch b).eval ρ ↔ b.eval ρ :=
  and_congr (Expr.ofClause_correct b.guards ρ) (eliminateCore_correct b.core ρ)

theorem processBranch_guards {n : ℕ} (b : Step7.Branch n) :
    processBranch b = .conj (Expr.ofClause b.guards) (eliminateCore b.core) := rfl

theorem false_guard_rejects {n : ℕ} (b : Step7.Branch n) (ρ : Env n)
    (h : ¬ clauseEval b.guards ρ) : ¬ (processBranch b).eval ρ := by
  intro hb
  exact h ((processBranch_correct b ρ).mp hb).1

def step8 {n : ℕ} (o : Step7.Output n) : Expr n :=
  .disj (Expr.any (o.pending.map processBranch)) (Expr.ofDNF o.independent)

theorem pending_correct {n : ℕ} (o : Step7.Output n) (ρ : Env n) :
    (Expr.any (o.pending.map processBranch)).eval ρ ↔ ∃ b ∈ o.pending, b.eval ρ := by
  simp only [Expr.any_map_correct, processBranch_correct]

theorem step8_correct {n : ℕ} (o : Step7.Output n) (ρ : Env n) :
    (step8 o).eval ρ ↔ o.eval ρ :=
  or_congr (pending_correct o ρ) (Expr.ofDNF_correct o.independent ρ)

theorem independent_only {n : ℕ} (d : Yasuhara.DNF n) (ρ : Env n) :
    (step8 (⟨[], d⟩ : Step7.Output n)).eval ρ ↔ dnfEval d ρ := by
  simp [step8, Expr.any, Expr.eval, Expr.ofDNF_correct]

def render {n : ℕ} (e : Expr n) : Formula n := e.toFormula

theorem render_correct {n : ℕ} (e : Expr n) (ρ : Env n) :
    (render e).eval ρ ↔ e.eval ρ := Expr.toFormula_correct e ρ

theorem render_quantifiers {n : ℕ} (e : Expr n) :
    (render e).quantifierCount = 0 := Expr.toFormula_quantifiers e

theorem rendered_step8_correct {n : ℕ} (o : Step7.Output n) (ρ : Env n) :
    (render (step8 o)).eval ρ ↔ (Step7.render o).eval ρ :=
  (render_correct _ ρ).trans ((step8_correct o ρ).trans (Step7.render_correct o ρ).symm)

def firstEight {n : ℕ} (q : QF (n + 1)) : Expr n := step8 (Step7.firstSeven q)

theorem firstEight_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (firstEight q).eval ρ ↔ ∃ x, q.eval (push x ρ) :=
  (step8_correct (Step7.firstSeven q) ρ).trans (Step7.firstSeven_correct q ρ)

theorem firstEight_render_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (render (firstEight q)).eval ρ ↔ ∃ x, q.eval (push x ρ) :=
  (render_correct _ ρ).trans (firstEight_correct q ρ)

theorem firstEight_closed_correct (q : QF 1) :
    (render (firstEight q)).eval emptyEnv ↔ ∃ x, q.eval (push x emptyEnv) :=
  firstEight_render_correct q emptyEnv

theorem firstEight_quantifiers {n : ℕ} (q : QF (n + 1)) :
    (render (firstEight q)).quantifierCount = 0 := render_quantifiers _

theorem firstEight_check_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (firstEight q).check ρ = true ↔ ∃ x, q.eval (push x ρ) :=
  (Expr.check_correct _ ρ).trans (firstEight_correct q ρ)

/-- The printed upper test accepts an interval containing no natural number. -/
theorem printed_upper_counterexample :
    Printed.step8 2 0 5 0 6 2 ∧ ¬ Normal 2 0 5 0 6 := by
  obtain ⟨hp, hn⟩ := Printed.step8_counterexample
  exact ⟨hp, hn⟩

theorem corrected_empty_interval : ¬ correctedStep8 2 0 5 0 6 := by
  intro h
  have hx := (YuTong.Presburger.step8_correct 2 0 5 0 6 (by decide) (by decide)).mpr h
  exact printed_upper_counterexample.2 hx

theorem endpoint_offset_example : correctedStep8 3 0 0 0 4 := by
  exact Or.inr ⟨by decide, ⟨2, by decide⟩, by decide, by decide⟩

theorem strict_upper_example : ¬ Normal 3 0 0 0 3 := by
  rintro ⟨x, hc, hl, hu⟩
  change x % 3 = 0 % 3 at hc
  have hx : x < 3 := by omega
  rw [Nat.mod_eq_of_lt hx] at hc
  omega

theorem zero_witness_example : Normal 2 0 0 1 2 := by
  exact ⟨0, by decide, by decide, by decide⟩

theorem unit_modulus_example : correctedStep8 1 0 3 0 5 := by
  exact Or.inr ⟨by decide, ⟨0, by decide⟩, by decide, by decide⟩

theorem bounded_residue_needed : Normal 2 2 0 1 2 ∧ ¬ correctedStep8 2 2 0 1 2 := by
  constructor
  · exact ⟨0, by decide, by decide, by decide⟩
  · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> omega

theorem zero_core_check {n : ℕ} (ρ : Env n) :
    (eliminateCore (⟨2, by decide, 0, by decide, .succ .zero,
      .succ (.succ .zero), .zero⟩ : Step7.Core n)).check ρ = true := by
  rw [Expr.check_correct, eliminateCore_correct]
  refine ⟨0, ?_⟩
  change (0 + 1 < 2 ∧ 0 < 0 + 1 ∧ Cong 2 0 0)
  decide

theorem endpoint_core_check {n : ℕ} (ρ : Env n) :
    (eliminateCore (⟨3, by decide, 0, by decide, .zero,
      Term.numeral 4, .zero⟩ : Step7.Core n)).check ρ = true := by
  rw [Expr.check_correct, eliminateCore_correct]
  refine ⟨3, ?_⟩
  change (3 + 0 < 4 ∧ 0 < 3 + 0 ∧ Cong 3 3 0)
  decide

theorem empty_core_rejected {n : ℕ} (ρ : Env n) :
    ¬ (eliminateCore (⟨2, by decide, 0, by decide, .zero,
      Term.numeral 6, Term.numeral 5⟩ : Step7.Core n)).eval ρ := by
  intro h
  obtain ⟨y, hu, hl, _⟩ := (eliminateCore_correct _ ρ).mp h
  change y + 0 < 6 at hu
  change 5 < y + 0 at hl
  omega

end YuTong.Presburger.Yasuhara.Step8
