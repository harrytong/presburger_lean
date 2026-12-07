module

public import YasuharaStep8

/-!
# Explicit Yasuhara Step 9 (p. 293)

Rebuild positive DNF by structural Boolean distribution. Connect the nine
stages to the original QF existential body and replace that occurrence in
any well-scoped one-hole context. One such replacement removes exactly one
explicit quantifier. The driver selecting and repeating replacements, the
historical preprocessing, and internal Ps derivations are not supplied here.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Yasuhara.Step9

/-- Ordinary distribution on Step 8's positive expression tree. -/
def step9 {n : ℕ} : Step8.Expr n → Yasuhara.DNF n
  | .atom a => [[a]]
  | .top => [[]]
  | .bot => []
  | .conj p q => Yasuhara.distribute (step9 p) (step9 q)
  | .disj p q => step9 p ++ step9 q

theorem step9_correct {n : ℕ} (e : Step8.Expr n) (ρ : Env n) :
    dnfEval (step9 e) ρ ↔ e.eval ρ := by
  induction e with
  | atom a => exact dnfEval_single a ρ
  | top => simp [step9, Step8.Expr.eval]
  | bot => simp [step9, Step8.Expr.eval]
  | conj p q hp hq => exact (distribute_correct _ _ ρ).trans (and_congr hp hq)
  | disj p q hp hq => exact (dnfEval_append _ _ ρ).trans (or_congr hp hq)

theorem step9_ofClause {n : ℕ} (gs : Yasuhara.Clause n) :
    step9 (Step8.Expr.ofClause gs) = [gs] := by
  induction gs with
  | nil => rfl
  | cons a gs ih => simp [Step8.Expr.ofClause, step9, ih, distribute]

theorem step9_any {n : ℕ} (es : List (Step8.Expr n)) :
    step9 (Step8.Expr.any es) = es.flatMap step9 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [Step8.Expr.any, step9, ih]

theorem step9_ofDNF {n : ℕ} (d : Yasuhara.DNF n) :
    step9 (Step8.Expr.ofDNF d) = d := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    change step9 (Step8.Expr.ofClause c) ++ step9 (Step8.Expr.ofDNF d) = c :: d
    simp only [step9_ofClause, ih, List.cons_append, List.nil_append]

theorem distributed_membership {n : ℕ} (a b : Yasuhara.DNF n) (c : Yasuhara.Clause n) :
    c ∈ distribute a b ↔ ∃ x ∈ a, ∃ y ∈ b, x ++ y = c := by
  constructor
  · intro h
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    exact ⟨x, hx, y, hy, he⟩
  · rintro ⟨x, hx, y, hy, he⟩
    exact List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, he⟩⟩

/-- Distribution copies the complete guard prefix onto every core alternative. -/
theorem branch_distribution {n : ℕ} (b : Step7.Branch n) :
    step9 (Step8.processBranch b) =
      (step9 (Step8.eliminateCore b.core)).map (fun c => b.guards ++ c) := by
  simp [Step8.processBranch, step9, step9_ofClause, distribute]

theorem branch_guard_provenance {n : ℕ} (b : Step7.Branch n) (c : Yasuhara.Clause n)
    (h : c ∈ step9 (Step8.processBranch b)) :
    ∃ d ∈ step9 (Step8.eliminateCore b.core), c = b.guards ++ d := by
  rw [branch_distribution] at h
  obtain ⟨d, hd, he⟩ := List.mem_map.mp h
  exact ⟨d, hd, he.symm⟩

theorem output_distribution {n : ℕ} (o : Step7.Output n) :
    step9 (Step8.step8 o) =
      (o.pending.map Step8.processBranch).flatMap step9 ++ o.independent := by
  change step9 (Step8.Expr.any (o.pending.map Step8.processBranch)) ++
    step9 (Step8.Expr.ofDNF o.independent) = _
  rw [step9_any, step9_ofDNF]

theorem output_provenance {n : ℕ} (o : Step7.Output n) (c : Yasuhara.Clause n)
    (h : c ∈ step9 (Step8.step8 o)) :
    c ∈ o.independent ∨
      ∃ b ∈ o.pending, ∃ d ∈ step9 (Step8.eliminateCore b.core), c = b.guards ++ d := by
  rw [output_distribution] at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
    obtain ⟨d, hd, hcd⟩ := branch_guard_provenance b c hc
    exact Or.inr ⟨b, hb, d, hd, hcd⟩
  · exact Or.inl h

/-- Render a DNF with explicit disjunctions of conjunctions. -/
def render {n : ℕ} (d : Yasuhara.DNF n) : Formula n := Step5.independentFormula d

theorem render_correct {n : ℕ} (d : Yasuhara.DNF n) (ρ : Env n) :
    (render d).eval ρ ↔ dnfEval d ρ := Step5.independentFormula_correct d ρ

theorem render_quantifiers {n : ℕ} (d : Yasuhara.DNF n) :
    (render d).quantifierCount = 0 := Step5.independentFormula_quantifiers d

theorem render_step9_correct {n : ℕ} (e : Step8.Expr n) (ρ : Env n) :
    (render (step9 e)).eval ρ ↔ (Step8.render e).eval ρ :=
  (render_correct _ ρ).trans ((step9_correct e ρ).trans (Step8.render_correct e ρ).symm)

theorem step9_positive {n : ℕ} (e : Step8.Expr n) :
    PositiveQF (dnfQF (step9 e)) := dnfQF_positive _

/-- One complete nine-stage pass, for a selected QF existential body. -/
def firstNine {n : ℕ} (q : QF (n + 1)) : Yasuhara.DNF n := step9 (Step8.firstEight q)

theorem firstNine_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    dnfEval (firstNine q) ρ ↔ ∃ x, q.eval (push x ρ) :=
  (step9_correct (Step8.firstEight q) ρ).trans (Step8.firstEight_correct q ρ)

theorem firstNine_render_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (render (firstNine q)).eval ρ ↔ ∃ x, q.eval (push x ρ) :=
  (render_correct _ ρ).trans (firstNine_correct q ρ)

theorem firstNine_quantifiers {n : ℕ} (q : QF (n + 1)) :
    (render (firstNine q)).quantifierCount = 0 := render_quantifiers _

theorem firstNine_positive {n : ℕ} (q : QF (n + 1)) :
    PositiveQF (dnfQF (firstNine q)) := dnfQF_positive _

def eliminateQF {n : ℕ} (q : QF (n + 1)) : QF n := dnfQF (firstNine q)

theorem eliminateQF_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (eliminateQF q).eval ρ ↔ ∃ x, q.eval (push x ρ) :=
  (dnfQF_correct _ ρ).trans (firstNine_correct q ρ)

theorem eliminateQF_positive {n : ℕ} (q : QF (n + 1)) :
    PositiveQF (eliminateQF q) := firstNine_positive q

/-- Supplies the one-variable interface; does not invoke a recursive driver. -/
def nineStepEliminator : ExistentialEliminator where
  eliminate := eliminateQF
  correct := eliminateQF_correct

theorem nineStepEliminator_eq {n : ℕ} (q : QF (n + 1)) :
    nineStepEliminator.eliminate q = dnfQF (firstNine q) := rfl

theorem eliminateQF_check_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (eliminateQF q).check ρ = true ↔ ∃ x, q.eval (push x ρ) :=
  (QF.check_correct _ ρ).trans (eliminateQF_correct q ρ)

theorem closed_check_correct (q : QF 1) :
    (eliminateQF q).check emptyEnv = true ↔ ∃ x, q.eval (push x emptyEnv) :=
  eliminateQF_check_correct q emptyEnv

/-- Structural embedding of the original QF body, including its negations. -/
def embedQF {n : ℕ} : QF n → Formula n
  | .atom a => .atom a
  | .top => .top
  | .bot => .bot
  | .neg p => .neg (embedQF p)
  | .conj p q => .conj (embedQF p) (embedQF q)
  | .disj p q => .disj (embedQF p) (embedQF q)

theorem embedQF_correct {n : ℕ} (q : QF n) (ρ : Env n) :
    (embedQF q).eval ρ ↔ q.eval ρ := by
  induction q with
  | atom a => rfl
  | top => rfl
  | bot => rfl
  | neg p hp => exact not_congr hp
  | conj p q hp hq => exact and_congr hp hq
  | disj p q hp hq => exact or_congr hp hq

theorem embedQF_quantifiers {n : ℕ} (q : QF n) :
    (embedQF q).quantifierCount = 0 := by
  induction q with
  | atom a => rfl
  | top => rfl
  | bot => rfl
  | neg p hp => exact hp
  | conj p q hp hq => simp only [embedQF, Formula.quantifierCount, hp, hq, Nat.zero_add]
  | disj p q hp hq => simp only [embedQF, Formula.quantifierCount, hp, hq, Nat.zero_add]

theorem local_equivalence {n : ℕ} (q : QF (n + 1)) :
    Formula.Equiv (.ex (embedQF q)) (render (firstNine q)) := by
  intro ρ
  exact (exists_congr (fun x => embedQF_correct q (push x ρ))).trans
    (firstNine_render_correct q ρ).symm

/-- Replace one selected occurrence, with scope tracked by the existing context. -/
def replace {n m : ℕ} (c : Context n m) (q : QF (m + 1)) : Formula n :=
  c.plug (render (firstNine q))

theorem replace_correct {n m : ℕ} (c : Context n m) (q : QF (m + 1)) :
    Formula.Equiv (replace c q) (c.plug (.ex (embedQF q))) :=
  Context.preserves_equiv c (Formula.equiv_symm (local_equivalence q))

theorem replace_closed_correct {m : ℕ} (c : Context 0 m) (q : QF (m + 1)) :
    TrueInN (replace c q) ↔ TrueInN (c.plug (.ex (embedQF q))) :=
  replace_correct c q emptyEnv

/-- Explicit quantifiers outside the selected hole, including sibling formulas. -/
def contextQuantifiers : {n m : ℕ} → Context n m → ℕ
  | _, _, .hole => 0
  | _, _, .neg c => contextQuantifiers c
  | _, _, .conjLeft c r => contextQuantifiers c + r.quantifierCount
  | _, _, .conjRight r c => r.quantifierCount + contextQuantifiers c
  | _, _, .disjLeft c r => contextQuantifiers c + r.quantifierCount
  | _, _, .disjRight r c => r.quantifierCount + contextQuantifiers c
  | _, _, .impLeft c r => contextQuantifiers c + r.quantifierCount
  | _, _, .impRight r c => r.quantifierCount + contextQuantifiers c
  | _, _, .iffLeft c r => contextQuantifiers c + r.quantifierCount
  | _, _, .iffRight r c => r.quantifierCount + contextQuantifiers c
  | _, _, .ex c => 1 + contextQuantifiers c
  | _, _, .all c => 1 + contextQuantifiers c

theorem plug_quantifiers : {n m : ℕ} → (c : Context n m) → (p : Formula m) →
    (c.plug p).quantifierCount = contextQuantifiers c + p.quantifierCount
  | _, _, .hole, p => by simp [Context.plug, contextQuantifiers]
  | _, _, .neg c, p => plug_quantifiers c p
  | _, _, .conjLeft c r, p => by
    simp only [Context.plug, Formula.quantifierCount, contextQuantifiers,
      plug_quantifiers c p, Nat.add_comm, Nat.add_left_comm]
  | _, _, .conjRight r c, p => by
    simp only [Context.plug, Formula.quantifierCount, contextQuantifiers,
      plug_quantifiers c p, Nat.add_assoc]
  | _, _, .disjLeft c r, p => by
    simp only [Context.plug, Formula.quantifierCount, contextQuantifiers,
      plug_quantifiers c p, Nat.add_comm, Nat.add_left_comm]
  | _, _, .disjRight r c, p => by
    simp only [Context.plug, Formula.quantifierCount, contextQuantifiers,
      plug_quantifiers c p, Nat.add_assoc]
  | _, _, .impLeft c r, p => by
    simp only [Context.plug, Formula.quantifierCount, contextQuantifiers,
      plug_quantifiers c p, Nat.add_comm, Nat.add_left_comm]
  | _, _, .impRight r c, p => by
    simp only [Context.plug, Formula.quantifierCount, contextQuantifiers,
      plug_quantifiers c p, Nat.add_assoc]
  | _, _, .iffLeft c r, p => by
    simp only [Context.plug, Formula.quantifierCount, contextQuantifiers,
      plug_quantifiers c p, Nat.add_comm, Nat.add_left_comm]
  | _, _, .iffRight r c, p => by
    simp only [Context.plug, Formula.quantifierCount, contextQuantifiers,
      plug_quantifiers c p, Nat.add_assoc]
  | _, _, .ex c, p => by
    simp only [Context.plug, Formula.quantifierCount, contextQuantifiers,
      plug_quantifiers c p, Nat.add_assoc]
  | _, _, .all c, p => by
    simp only [Context.plug, Formula.quantifierCount, contextQuantifiers,
      plug_quantifiers c p, Nat.add_assoc]

theorem replace_quantifiers {n m : ℕ} (c : Context n m) (q : QF (m + 1)) :
    (replace c q).quantifierCount + 1 = (c.plug (.ex (embedQF q))).quantifierCount := by
  simp only [replace, plug_quantifiers, render_quantifiers, Formula.quantifierCount,
    embedQF_quantifiers, Nat.add_zero]

theorem replace_decreases {n m : ℕ} (c : Context n m) (q : QF (m + 1)) :
    (replace c q).quantifierCount < (c.plug (.ex (embedQF q))).quantifierCount := by
  have h := replace_quantifiers c q
  omega

theorem under_two_binders (q : QF 3) :
    TrueInN (replace (Context.all (Context.neg (Context.ex Context.hole))) q) ↔
      TrueInN (.all (.neg (.ex (.ex (embedQF q))))) :=
  replace_closed_correct (Context.all (Context.neg (Context.ex Context.hole))) q

theorem negated_replacement {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (replace (Context.neg Context.hole) q).eval ρ ↔ ¬ ∃ x, q.eval (push x ρ) :=
  not_congr (firstNine_render_correct q ρ)

theorem empty_disjunction {n : ℕ} : step9 (Step8.Expr.bot : Step8.Expr n) = [] := rfl

theorem empty_conjunction {n : ℕ} : step9 (Step8.Expr.top : Step8.Expr n) = [[]] := rfl

theorem distribute_four {n : ℕ} (a b c d : PositiveAtom n) :
    step9 (.conj (.disj (.atom a) (.atom b)) (.disj (.atom c) (.atom d))) =
      [[a, c], [a, d], [b, c], [b, d]] := rfl

theorem duplicate_branches_retained {n : ℕ} (a : PositiveAtom n) :
    step9 (.disj (.atom a) (.atom a)) = [[a], [a]] := rfl

theorem false_conjunct {n : ℕ} (e : Step8.Expr n) : step9 (.conj .bot e) = [] := rfl

theorem true_conjunct {n : ℕ} (e : Step8.Expr n) : step9 (.conj .top e) = step9 e := by
  simp [step9, distribute]

theorem closed_false_body : ¬ dnfEval (firstNine (QF.bot : QF 1)) emptyEnv := by
  rw [firstNine_correct]
  simp [QF.eval]

theorem closed_true_body : dnfEval (firstNine (QF.top : QF 1)) emptyEnv := by
  apply (firstNine_correct _ _).mpr
  exact ⟨0, trivial⟩

end YuTong.Presburger.Yasuhara.Step9
