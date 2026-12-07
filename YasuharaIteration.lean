module

public import YasuharaStep9

/-!
# Iterating the explicit Yasuhara construction

Select the leftmost innermost explicit quantifier. Its body is converted by
Boolean operations alone to QF; the selected binder is removed by Steps 1-9.
Universals use not-exists-not. Proof-carrying progress supplies semantic
preservation and an exact decrease of one in the explicit quantifier count.
Well-founded iteration yields QF, positive DNF, and a closed Boolean decision
function. This is a direct traversal, not the book's prenex preprocessing.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Yasuhara.Iteration

/-- The four binary connectives share the same traversal policy. -/
inductive Binary where
  | conj | disj | imp | iff

def Binary.formula {n : ℕ} : Binary → Formula n → Formula n → Formula n
  | .conj, p, q => .conj p q
  | .disj, p, q => .disj p q
  | .imp, p, q => .imp p q
  | .iff, p, q => .iff p q

/-- Boolean expansion only; neither argument contains explicit quantifiers. -/
def Binary.qf {n : ℕ} : Binary → QF n → QF n → QF n
  | .conj, p, q => .conj p q
  | .disj, p, q => .disj p q
  | .imp, p, q => .disj (.neg p) q
  | .iff, p, q => .disj (.conj p q) (.conj (.neg p) (.neg q))

theorem Binary.quantifiers {n : ℕ} (op : Binary) (p q : Formula n) :
    (op.formula p q).quantifierCount = p.quantifierCount + q.quantifierCount := by
  cases op <;> rfl

theorem Binary.congr {n : ℕ} (op : Binary) {p p' q q' : Formula n}
    (hp : Formula.Equiv p p') (hq : Formula.Equiv q q') :
    Formula.Equiv (op.formula p q) (op.formula p' q') := by
  cases op with
  | conj => exact Formula.conj_congr hp hq
  | disj => exact Formula.disj_congr hp hq
  | imp => exact Formula.imp_congr hp hq
  | iff => exact Formula.iff_congr hp hq

theorem Binary.qf_correct {n : ℕ} (op : Binary) (a b : QF n) (p q : Formula n)
    (hp : ∀ ρ, a.eval ρ ↔ p.eval ρ) (hq : ∀ ρ, b.eval ρ ↔ q.eval ρ)
    (ρ : Env n) : (op.qf a b).eval ρ ↔ (op.formula p q).eval ρ := by
  classical
  have ha := hp ρ
  have hb := hq ρ
  cases op <;> simp only [Binary.qf, Binary.formula, QF.eval, Formula.eval] <;> tauto

/-- A scan either finishes Boolean conversion or removes exactly one binder. -/
inductive Progress {n : ℕ} (f : Formula n) where
  | done (q : QF n) (correct : ∀ ρ, q.eval ρ ↔ f.eval ρ)
      (zero : f.quantifierCount = 0)
  | reduced (g : Formula n) (correct : Formula.Equiv g f)
      (drop : g.quantifierCount + 1 = f.quantifierCount)

def underNeg {n : ℕ} (p : Formula n) : Progress p → Progress (.neg p)
  | .done q h hz => .done (.neg q) (fun ρ => not_congr (h ρ)) hz
  | .reduced g h hd => .reduced (.neg g) (Formula.neg_congr h) hd

/-- The right scan is delayed: a reduction on the left leaves the right intact. -/
def combine {n : ℕ} (op : Binary) (p q : Formula n)
    (left : Progress p) (right : Unit → Progress q) : Progress (op.formula p q) :=
  match left with
  | .reduced g h hd =>
    .reduced (op.formula g q) (op.congr h (Formula.equiv_refl q)) (by
      simp only [Binary.quantifiers]
      omega)
  | .done a ha hza =>
    match right () with
    | .reduced g h hd =>
      .reduced (op.formula p g) (op.congr (Formula.equiv_refl p) h) (by
        simp only [Binary.quantifiers]
        omega)
    | .done b hb hzb =>
      .done (op.qf a b) (op.qf_correct a b p q ha hb) (by
        rw [Binary.quantifiers, hza, hzb])

theorem existential_body_correct {n : ℕ} (p : Formula (n + 1)) (q : QF (n + 1))
    (h : ∀ ρ, q.eval ρ ↔ p.eval ρ) :
    Formula.Equiv (Step9.embedQF (Step9.eliminateQF q)) (.ex p) := by
  intro ρ
  exact (Step9.embedQF_correct _ ρ).trans
    ((Step9.eliminateQF_correct q ρ).trans (exists_congr (fun x => h (push x ρ))))

theorem universal_body_correct {n : ℕ} (p : Formula (n + 1)) (q : QF (n + 1))
    (h : ∀ ρ, q.eval ρ ↔ p.eval ρ) :
    Formula.Equiv (Step9.embedQF (.neg (Step9.eliminateQF (.neg q)))) (.all p) := by
  classical
  intro ρ
  rw [Step9.embedQF_correct]
  change (¬ (Step9.eliminateQF (.neg q)).eval ρ) ↔ ∀ x, p.eval (push x ρ)
  rw [Step9.eliminateQF_correct]
  change (¬ ∃ x, ¬ q.eval (push x ρ)) ↔ ∀ x, p.eval (push x ρ)
  constructor
  · intro hn x
    by_contra hp
    exact hn ⟨x, fun hq => hp ((h (push x ρ)).mp hq)⟩
  · intro hp hn
    obtain ⟨x, hx⟩ := hn
    exact hx ((h (push x ρ)).mpr (hp x))

def underEx {n : ℕ} (p : Formula (n + 1)) : Progress p → Progress (.ex p)
  | .done q h hz =>
    .reduced (Step9.embedQF (Step9.eliminateQF q)) (existential_body_correct p q h) (by
      simp only [Step9.embedQF_quantifiers, Formula.quantifierCount, hz])
  | .reduced g h hd => .reduced (.ex g) (Formula.ex_congr h) (by
      simp only [Formula.quantifierCount]
      omega)

def underAll {n : ℕ} (p : Formula (n + 1)) : Progress p → Progress (.all p)
  | .done q h hz =>
    .reduced (Step9.embedQF (.neg (Step9.eliminateQF (.neg q))))
      (universal_body_correct p q h) (by
        simp only [Step9.embedQF_quantifiers, Formula.quantifierCount, hz])
  | .reduced g h hd => .reduced (.all g) (Formula.all_congr h) (by
      simp only [Formula.quantifierCount]
      omega)

/-- Structural selection: descendants first, left siblings before right siblings. -/
def advance : {n : ℕ} → (f : Formula n) → Progress f
  | _, .atom a => .done (.atom a) (fun _ => Iff.rfl) rfl
  | _, .top => .done .top (fun _ => Iff.rfl) rfl
  | _, .bot => .done .bot (fun _ => Iff.rfl) rfl
  | _, .neg p => underNeg p (advance p)
  | _, .conj p q => combine .conj p q (advance p) (fun _ => advance q)
  | _, .disj p q => combine .disj p q (advance p) (fun _ => advance q)
  | _, .imp p q => combine .imp p q (advance p) (fun _ => advance q)
  | _, .iff p q => combine .iff p q (advance p) (fun _ => advance q)
  | _, .ex p => underEx p (advance p)
  | _, .all p => underAll p (advance p)

/-- Inspect a single reduction without exposing its proof fields. -/
def nextReduction {n : ℕ} (f : Formula n) : Option (Formula n) :=
  match advance f with
  | .done _ _ _ => none
  | .reduced g _ _ => some g

theorem next_none_iff {n : ℕ} (f : Formula n) :
    nextReduction f = none ↔ f.quantifierCount = 0 := by
  unfold nextReduction
  cases advance f with
  | done q hc hz => simp [hz]
  | reduced g hc hd =>
    have hn : f.quantifierCount ≠ 0 := by omega
    simp [hn]

theorem next_some_correct {n : ℕ} (f g : Formula n) (h : nextReduction f = some g) :
    Formula.Equiv g f := by
  unfold nextReduction at h
  cases ha : advance f with
  | done q hc hz => simp [ha] at h
  | reduced g' hc hd =>
    have he : g' = g := Option.some.inj (by simpa only [ha] using h)
    subst g
    exact hc

theorem next_some_quantifiers {n : ℕ} (f g : Formula n) (h : nextReduction f = some g) :
    g.quantifierCount + 1 = f.quantifierCount := by
  unfold nextReduction at h
  cases ha : advance f with
  | done q hc hz => simp [ha] at h
  | reduced g' hc hd =>
    have he : g' = g := Option.some.inj (by simpa only [ha] using h)
    subst g
    exact hd

theorem next_decreases {n : ℕ} (f g : Formula n) (h : nextReduction f = some g) :
    g.quantifierCount < f.quantifierCount := by
  have hd := next_some_quantifiers f g h
  omega

theorem next_exists_iff {n : ℕ} (f : Formula n) :
    (∃ g, nextReduction f = some g) ↔ 0 < f.quantifierCount := by
  constructor
  · rintro ⟨g, hg⟩
    have hd := next_some_quantifiers f g hg
    omega
  · intro hp
    cases he : nextReduction f with
    | none =>
      have hz := (next_none_iff f).mp he
      omega
    | some g => exact ⟨g, rfl⟩

/-- Transport the selected reduction through negation. -/
theorem next_neg {n : ℕ} (p g : Formula n) (h : nextReduction p = some g) :
    nextReduction (.neg p) = some (.neg g) := by
  unfold nextReduction at h ⊢
  cases he : advance p with
  | done q hc hz => simp [he] at h
  | reduced g' hc hd =>
    have hg : g' = g := Option.some.inj (by simpa only [he] using h)
    subst g
    simp only [advance, he, underNeg]

theorem next_conj_left {n : ℕ} (p q g : Formula n) (h : nextReduction p = some g) :
    nextReduction (.conj p q) = some (.conj g q) := by
  unfold nextReduction at h ⊢
  cases he : advance p with
  | done a hc hz => simp [he] at h
  | reduced g' hc hd =>
    have hg : g' = g := Option.some.inj (by simpa only [he] using h)
    subst g
    simp only [advance, he, combine, Binary.formula]

theorem next_ex_descendant {n : ℕ} (p g : Formula (n + 1)) (h : nextReduction p = some g) :
    nextReduction (.ex p) = some (.ex g) := by
  unfold nextReduction at h ⊢
  cases he : advance p with
  | done a hc hz => simp [he] at h
  | reduced g' hc hd =>
    have hg : g' = g := Option.some.inj (by simpa only [he] using h)
    subst g
    simp only [advance, he, underEx]

theorem next_all_descendant {n : ℕ} (p g : Formula (n + 1)) (h : nextReduction p = some g) :
    nextReduction (.all p) = some (.all g) := by
  unfold nextReduction at h ⊢
  cases he : advance p with
  | done a hc hz => simp [he] at h
  | reduced g' hc hd =>
    have hg : g' = g := Option.some.inj (by simpa only [he] using h)
    subst g
    simp only [advance, he, underAll]

/-- The completed run retains its output, truth proof, and pass count. -/
structure Completed {n : ℕ} (f : Formula n) where
  qf : QF n
  correct : ∀ ρ, qf.eval ρ ↔ f.eval ρ
  passes : ℕ
  passes_eq : passes = f.quantifierCount

/-- Termination uses the exact count proof supplied by the selected reduction. -/
def finish {n : ℕ} (f : Formula n) : Completed f :=
  match advance f with
  | .done q hc hz => ⟨q, hc, 0, hz.symm⟩
  | .reduced g hc hd =>
    let out := finish g
    ⟨out.qf, fun ρ => (out.correct ρ).trans (hc ρ), out.passes + 1, by
      rw [out.passes_eq]
      exact hd⟩
  termination_by f.quantifierCount
  decreasing_by omega

def eliminate {n : ℕ} (f : Formula n) : QF n := (finish f).qf

theorem eliminate_correct {n : ℕ} (f : Formula n) (ρ : Env n) :
    (eliminate f).eval ρ ↔ f.eval ρ := (finish f).correct ρ

def passCount {n : ℕ} (f : Formula n) : ℕ := (finish f).passes

theorem passCount_eq {n : ℕ} (f : Formula n) :
    passCount f = f.quantifierCount := (finish f).passes_eq

theorem passCount_next {n : ℕ} (f g : Formula n) (h : nextReduction f = some g) :
    passCount g + 1 = passCount f := by
  simpa only [passCount_eq] using next_some_quantifiers f g h

theorem passCount_embedQF {n : ℕ} (q : QF n) :
    passCount (Step9.embedQF q) = 0 := by
  rw [passCount_eq, Step9.embedQF_quantifiers]

def render {n : ℕ} (f : Formula n) : Formula n := Step9.embedQF (eliminate f)

theorem render_correct {n : ℕ} (f : Formula n) : Formula.Equiv (render f) f :=
  fun ρ => (Step9.embedQF_correct _ ρ).trans (eliminate_correct f ρ)

theorem render_quantifiers {n : ℕ} (f : Formula n) :
    (render f).quantifierCount = 0 := Step9.embedQF_quantifiers _

theorem render_finished {n : ℕ} (f : Formula n) : nextReduction (render f) = none :=
  (next_none_iff _).mpr (render_quantifiers f)

theorem render_context_correct {n m : ℕ} (c : Context n m) (f : Formula m) :
    Formula.Equiv (c.plug (render f)) (c.plug f) :=
  c.preserves_equiv (render_correct f)

/-- Remove Boolean negations/equalities remaining outside eliminated binders. -/
def positiveDNF {n : ℕ} (f : Formula n) : Yasuhara.DNF n := step1 (eliminate f)

theorem positiveDNF_correct {n : ℕ} (f : Formula n) (ρ : Env n) :
    dnfEval (positiveDNF f) ρ ↔ f.eval ρ :=
  (step1_correct (eliminate f) ρ).trans (eliminate_correct f ρ)

theorem positiveDNF_shape {n : ℕ} (f : Formula n) :
    PositiveQF (dnfQF (positiveDNF f)) := dnfQF_positive _

def positiveRender {n : ℕ} (f : Formula n) : Formula n := Step9.render (positiveDNF f)

theorem positiveRender_correct {n : ℕ} (f : Formula n) :
    Formula.Equiv (positiveRender f) f :=
  fun ρ => (Step9.render_correct _ ρ).trans (positiveDNF_correct f ρ)

theorem positiveRender_quantifiers {n : ℕ} (f : Formula n) :
    (positiveRender f).quantifierCount = 0 := Step9.render_quantifiers _

/-- A total Boolean evaluator of arbitrary formulas at a supplied assignment. -/
def check {n : ℕ} (f : Formula n) (ρ : Env n) : Bool := (eliminate f).check ρ

theorem check_correct {n : ℕ} (f : Formula n) (ρ : Env n) :
    check f ρ = true ↔ f.eval ρ :=
  (QF.check_correct (eliminate f) ρ).trans (eliminate_correct f ρ)

theorem check_false_iff {n : ℕ} (f : Formula n) (ρ : Env n) :
    check f ρ = false ↔ ¬ f.eval ρ := by
  rw [← check_correct f ρ]
  cases check f ρ <;> simp

def decideFormula {n : ℕ} (f : Formula n) (ρ : Env n) : Decidable (f.eval ρ) :=
  match (eliminate f).evalDecidable ρ with
  | isTrue h => isTrue ((eliminate_correct f ρ).mp h)
  | isFalse h => isFalse (fun hf => h ((eliminate_correct f ρ).mpr hf))

def checkSentence (f : Sentence) : Bool := check f emptyEnv

theorem checkSentence_correct (f : Sentence) :
    checkSentence f = true ↔ TrueInN f := check_correct f emptyEnv

theorem checkSentence_false_iff (f : Sentence) :
    checkSentence f = false ↔ ¬ TrueInN f := check_false_iff f emptyEnv

def decideSentence (f : Sentence) : Decidable (TrueInN f) := decideFormula f emptyEnv

theorem positive_check_correct {n : ℕ} (f : Formula n) (ρ : Env n) :
    (dnfQF (positiveDNF f)).check ρ = true ↔ f.eval ρ :=
  (QF.check_correct _ ρ).trans ((dnfQF_correct _ ρ).trans (positiveDNF_correct f ρ))

/-! Scope-zero and alternating-quantifier regressions. These use unbounded Nat
semantics, not finite-domain testing. The check equalities follow by correctness;
they are not assertions about elapsed evaluation time. -/

def unboundedSuccessor : Sentence :=
  .all (.ex (.atom (.lt (.var 1) (.var 0))))

theorem unboundedSuccessor_true : TrueInN unboundedSuccessor := by
  change ∀ x : ℕ, ∃ y : ℕ, x < y
  intro x
  exact ⟨x + 1, Nat.lt_succ_self x⟩

theorem unboundedSuccessor_check : checkSentence unboundedSuccessor = true :=
  (checkSentence_correct _).mpr unboundedSuccessor_true

theorem unboundedSuccessor_passes : passCount unboundedSuccessor = 2 := by
  rw [passCount_eq]
  rfl

def uniformUpperBound : Sentence :=
  .ex (.all (.atom (.lt (.var 0) (.var 1))))

theorem uniformUpperBound_false : ¬ TrueInN uniformUpperBound := by
  change ¬ ∃ y : ℕ, ∀ x : ℕ, x < y
  rintro ⟨y, hy⟩
  exact (Nat.lt_irrefl y) (hy y)

theorem uniformUpperBound_check : checkSentence uniformUpperBound = false :=
  (checkSentence_false_iff _).mpr uniformUpperBound_false

def equalityWitness : Sentence :=
  .all (.ex (.atom (.eq (.var 0) (.var 1))))

theorem equalityWitness_check : checkSentence equalityWitness = true := by
  apply (checkSentence_correct _).mpr
  change ∀ x : ℕ, ∃ y : ℕ, y = x
  intro x
  exact ⟨x, rfl⟩

def noNegativeNatural : Sentence := .neg (.ex (.atom (.lt (.var 0) .zero)))

theorem noNegativeNatural_check : checkSentence noNegativeNatural = true := by
  apply (checkSentence_correct _).mpr
  change ¬ ∃ x : ℕ, x < 0
  simp

theorem implication_regression :
    checkSentence (.imp (.ex (.top : Formula 1)) (.all (.bot : Formula 1))) = false := by
  apply (checkSentence_false_iff _).mpr
  change ¬ ((∃ _ : ℕ, True) → ∀ _ : ℕ, False)
  intro h
  exact h ⟨0, trivial⟩ 0

theorem iff_regression :
    checkSentence (.iff (.ex (.top : Formula 1)) (.all (.top : Formula 1))) = true := by
  apply (checkSentence_correct _).mpr
  change (∃ _ : ℕ, True) ↔ ∀ _ : ℕ, True
  simp

theorem open_successor_regression (ρ : Env 1) :
    check (.ex (.atom (.lt (.var 1) (.var 0))) : Formula 1) ρ = true := by
  apply (check_correct _ ρ).mpr
  change ∃ y : ℕ, ρ 0 < y
  exact ⟨ρ 0 + 1, Nat.lt_succ_self (ρ 0)⟩

theorem no_binders_regression {n : ℕ} :
    nextReduction (.iff (.top : Formula n) .bot) = none :=
  (next_none_iff _).mpr rfl

end YuTong.Presburger.Yasuhara.Iteration
