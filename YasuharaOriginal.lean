module

public import OriginalLanguage
public import YasuharaIteration

/-!
# Original-language interface for the explicit Yasuhara route

The input has equality as its only predicate. Reuse the proved toCore bridge,
then call the explicit nine-step iteration. Output is available as QF, positive
DNF, and the historical elementary grammar. Expansion back to the original
language preserves truth but can reintroduce abbreviation quantifiers.
Universal closure supplies validity decisions for open original formulas.
No checker or complete eliminator from the alternative route is called.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Yasuhara.OriginalRoute

/-- Count the explicit binders of the equality-only input syntax. -/
def syntaxQuantifiers : {n : ℕ} → Original.Syntax n → ℕ
  | _, .eq _ _ => 0
  | _, .neg p => syntaxQuantifiers p
  | _, .conj p q => syntaxQuantifiers p + syntaxQuantifiers q
  | _, .disj p q => syntaxQuantifiers p + syntaxQuantifiers q
  | _, .imp p q => syntaxQuantifiers p + syntaxQuantifiers q
  | _, .iff p q => syntaxQuantifiers p + syntaxQuantifiers q
  | _, .ex p => 1 + syntaxQuantifiers p
  | _, .all p => 1 + syntaxQuantifiers p

theorem toCore_quantifiers {n : ℕ} (f : Original.Syntax n) :
    (Original.toCore f).quantifierCount = syntaxQuantifiers f := by
  induction f <;> simp_all [Original.toCore, Formula.quantifierCount, syntaxQuantifiers]

def eliminate {n : ℕ} (f : Original.Syntax n) : QF n :=
  Iteration.eliminate (Original.toCore f)

theorem eliminate_correct {n : ℕ} (f : Original.Syntax n) (ρ : Env n) :
    (eliminate f).eval ρ ↔ Original.eval f ρ :=
  (Iteration.eliminate_correct (Original.toCore f) ρ).trans (Original.toCore_correct f ρ)

theorem elimination_passes {n : ℕ} (f : Original.Syntax n) :
    Iteration.passCount (Original.toCore f) = syntaxQuantifiers f := by
  rw [Iteration.passCount_eq, toCore_quantifiers]

def positiveDNF {n : ℕ} (f : Original.Syntax n) : Yasuhara.DNF n :=
  Iteration.positiveDNF (Original.toCore f)

theorem positiveDNF_correct {n : ℕ} (f : Original.Syntax n) (ρ : Env n) :
    dnfEval (positiveDNF f) ρ ↔ Original.eval f ρ :=
  (Iteration.positiveDNF_correct (Original.toCore f) ρ).trans (Original.toCore_correct f ρ)

theorem positiveDNF_shape {n : ℕ} (f : Original.Syntax n) :
    PositiveQF (dnfQF (positiveDNF f)) := dnfQF_positive _

def render {n : ℕ} (f : Original.Syntax n) : Formula n := Step9.render (positiveDNF f)

theorem render_correct {n : ℕ} (f : Original.Syntax n) (ρ : Env n) :
    (render f).eval ρ ↔ Original.eval f ρ :=
  (Step9.render_correct _ ρ).trans (positiveDNF_correct f ρ)

theorem render_quantifiers {n : ℕ} (f : Original.Syntax n) :
    (render f).quantifierCount = 0 := Step9.render_quantifiers _

theorem render_context_correct {n m : ℕ} (c : Context n m) (f : Original.Syntax m) :
    Formula.Equiv (c.plug (render f)) (c.plug (Original.toCore f)) := by
  apply c.preserves_equiv
  intro ρ
  exact (render_correct f ρ).trans (Original.toCore_correct f ρ).symm

/-! The elementary grammar has no top/bottom constructors. Use 0<1 and 0<0
for empty conjunctions/disjunctions, retaining only strict order and congruence. -/

def clauseElementary {n : ℕ} : Yasuhara.Clause n → Elementary n
  | [] => .atom (.lt .zero (.succ .zero))
  | a :: cs => .conj (.atom a.toAtom) (clauseElementary cs)

theorem clauseElementary_correct {n : ℕ} (c : Yasuhara.Clause n) (ρ : Env n) :
    (clauseElementary c).eval ρ ↔ clauseEval c ρ := by
  induction c with
  | nil => simp [clauseElementary, Elementary.eval, Atom.eval, Term.eval]
  | cons a cs ih =>
    simp only [clauseElementary, Elementary.eval, clauseEval_cons]
    exact and_congr Iff.rfl ih

theorem clauseElementary_shape {n : ℕ} (c : Yasuhara.Clause n) :
    (clauseElementary c).PaperSyntax := by
  induction c with
  | nil => trivial
  | cons a cs ih =>
    refine ⟨?_, ih⟩
    cases a <;> trivial

def dnfElementary {n : ℕ} : Yasuhara.DNF n → Elementary n
  | [] => .atom (.lt .zero .zero)
  | c :: cs => .disj (clauseElementary c) (dnfElementary cs)

theorem dnfElementary_correct {n : ℕ} (d : Yasuhara.DNF n) (ρ : Env n) :
    (dnfElementary d).eval ρ ↔ dnfEval d ρ := by
  induction d with
  | nil => simp [dnfElementary, Elementary.eval, Atom.eval, Term.eval]
  | cons c cs ih =>
    simp [dnfElementary, Elementary.eval, clauseElementary_correct, ih, dnfEval]

theorem dnfElementary_shape {n : ℕ} (d : Yasuhara.DNF n) :
    (dnfElementary d).PaperSyntax := by
  induction d with
  | nil => trivial
  | cons c cs ih => exact ⟨clauseElementary_shape c, ih⟩

def elementary {n : ℕ} (f : Original.Syntax n) : Elementary n :=
  dnfElementary (positiveDNF f)

theorem elementary_correct {n : ℕ} (f : Original.Syntax n) (ρ : Env n) :
    (elementary f).eval ρ ↔ Original.eval f ρ :=
  (dnfElementary_correct _ ρ).trans (positiveDNF_correct f ρ)

theorem elementary_shape {n : ℕ} (f : Original.Syntax n) :
    (elementary f).PaperSyntax := dnfElementary_shape _

theorem elementary_check_correct {n : ℕ} (f : Original.Syntax n) (ρ : Env n) :
    (elementary f).check ρ = true ↔ Original.eval f ρ :=
  (Elementary.check_correct _ ρ).trans (elementary_correct f ρ)

/-! Original-language output: truth equivalence, not literal quantifier freedom. -/

def expanded {n : ℕ} (f : Original.Syntax n) : Original.Syntax n :=
  Original.expand (render f)

theorem expanded_correct {n : ℕ} (f : Original.Syntax n) (ρ : Env n) :
    Original.eval (expanded f) ρ ↔ Original.eval f ρ :=
  (Original.expand_correct (render f) ρ).trans (render_correct f ρ)

theorem expanded_toCore_correct {n : ℕ} (f : Original.Syntax n) :
    Formula.Equiv (Original.toCore (expanded f)) (Original.toCore f) :=
  fun ρ => (Original.toCore_correct (expanded f) ρ).trans
    ((expanded_correct f ρ).trans (Original.toCore_correct f ρ).symm)

theorem expanded_positive_atom_count {n : ℕ} (a : PositiveAtom n) :
    syntaxQuantifiers (Original.expandAtom a.toAtom) = 1 := by
  cases a <;> rfl

theorem expanded_clause_count {n : ℕ} (c : Yasuhara.Clause n) :
    syntaxQuantifiers (Original.expand (Step5.guardsFormula c)) = c.length := by
  induction c with
  | nil => rfl
  | cons a cs ih =>
    change syntaxQuantifiers (Original.expandAtom a.toAtom) +
      syntaxQuantifiers (Original.expand (Step5.guardsFormula cs)) = cs.length + 1
    rw [expanded_positive_atom_count, ih]
    omega

theorem expanded_dnf_count {n : ℕ} (d : Yasuhara.DNF n) :
    syntaxQuantifiers (Original.expand (Step9.render d)) = (d.map List.length).sum := by
  induction d with
  | nil => rfl
  | cons c cs ih =>
    change syntaxQuantifiers (Original.expand (Step5.guardsFormula c)) +
      syntaxQuantifiers (Original.expand (Step9.render cs)) = _
    rw [expanded_clause_count, ih]
    simp only [List.map_cons, List.sum_cons]

theorem expanded_quantifiers {n : ℕ} (f : Original.Syntax n) :
    syntaxQuantifiers (expanded f) = ((positiveDNF f).map List.length).sum :=
  expanded_dnf_count _

/-! The actual checker uses only the explicit iteration implementation. -/

def check {n : ℕ} (f : Original.Syntax n) (ρ : Env n) : Bool :=
  Iteration.check (Original.toCore f) ρ

theorem check_correct {n : ℕ} (f : Original.Syntax n) (ρ : Env n) :
    check f ρ = true ↔ Original.eval f ρ :=
  (Iteration.check_correct (Original.toCore f) ρ).trans (Original.toCore_correct f ρ)

theorem check_false_iff {n : ℕ} (f : Original.Syntax n) (ρ : Env n) :
    check f ρ = false ↔ ¬ Original.eval f ρ :=
  (Iteration.check_false_iff (Original.toCore f) ρ).trans
    (not_congr (Original.toCore_correct f ρ))

def decideFormula {n : ℕ} (f : Original.Syntax n) (ρ : Env n) :
    Decidable (Original.eval f ρ) :=
  match Iteration.decideFormula (Original.toCore f) ρ with
  | isTrue h => isTrue ((Original.toCore_correct f ρ).mp h)
  | isFalse h => isFalse (fun hf => h ((Original.toCore_correct f ρ).mpr hf))

def checkSentence (f : Original.Syntax 0) : Bool := check f emptyEnv

theorem checkSentence_correct (f : Original.Syntax 0) :
    checkSentence f = true ↔ Original.eval f emptyEnv := check_correct f emptyEnv

theorem checkSentence_false_iff (f : Original.Syntax 0) :
    checkSentence f = false ↔ ¬ Original.eval f emptyEnv := check_false_iff f emptyEnv

def decideSentence (f : Original.Syntax 0) : Decidable (Original.eval f emptyEnv) :=
  decideFormula f emptyEnv

theorem checkExpanded_correct {n : ℕ} (f : Formula n) (ρ : Env n) :
    check (Original.expand f) ρ = true ↔ f.eval ρ :=
  (check_correct (Original.expand f) ρ).trans (Original.expand_correct f ρ)

theorem check_elementary_agree {n : ℕ} (f : Original.Syntax n) (ρ : Env n) :
    check f ρ = (elementary f).check ρ := by
  have h := (check_correct f ρ).trans (elementary_check_correct f ρ).symm
  cases hc : check f ρ <;> cases he : (elementary f).check ρ <;> simp_all

/-! Canonical universal closure: its outermost binders close the surviving
parameters. All input scopes, including zero, are handled constructively. -/

def universalClose : {n : ℕ} → Original.Syntax n → Original.Syntax 0
  | 0, f => f
  | n + 1, f => universalClose (n := n) (.all f)

theorem push_head_tail {n : ℕ} (ρ : Env (n + 1)) :
    push (ρ 0) (fun i => ρ i.succ) = ρ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem universalClose_correct : {n : ℕ} → (f : Original.Syntax n) →
    Original.eval (universalClose f) emptyEnv ↔ ∀ ρ, Original.eval f ρ
  | 0, f => by
    constructor
    · intro h ρ
      have he : ρ = emptyEnv := by
        funext i
        exact Fin.elim0 i
      simpa only [universalClose, he] using h
    · intro h
      exact h emptyEnv
  | n + 1, f => by
    change Original.eval (universalClose (.all f)) emptyEnv ↔ ∀ ρ, Original.eval f ρ
    rw [universalClose_correct (n := n) (.all f)]
    change (∀ ρ : Env n, ∀ x : ℕ, Original.eval f (push x ρ)) ↔ ∀ ρ, Original.eval f ρ
    constructor
    · intro h ρ
      simpa only [push_head_tail] using h (fun i => ρ i.succ) (ρ 0)
    · intro h ρ x
      exact h (push x ρ)

theorem universalClose_quantifiers : {n : ℕ} → (f : Original.Syntax n) →
    syntaxQuantifiers (universalClose f) = n + syntaxQuantifiers f
  | 0, f => by simp [universalClose]
  | n + 1, f => by
    change syntaxQuantifiers (universalClose (.all f)) = n + 1 + syntaxQuantifiers f
    rw [universalClose_quantifiers (n := n) (.all f)]
    simp only [syntaxQuantifiers, Nat.add_assoc]

def checkValid {n : ℕ} (f : Original.Syntax n) : Bool := checkSentence (universalClose f)

theorem checkValid_correct {n : ℕ} (f : Original.Syntax n) :
    checkValid f = true ↔ ∀ ρ, Original.eval f ρ :=
  (checkSentence_correct _).trans (universalClose_correct f)

theorem checkValid_false_iff {n : ℕ} (f : Original.Syntax n) :
    checkValid f = false ↔ ∃ ρ, ¬ Original.eval f ρ := by
  classical
  change checkSentence (universalClose f) = false ↔ _
  rw [checkSentence_false_iff, universalClose_correct]
  exact not_forall

theorem checkValid_closed (f : Original.Syntax 0) : checkValid f = checkSentence f := rfl

theorem closure_passes {n : ℕ} (f : Original.Syntax n) :
    Iteration.passCount (Original.toCore (universalClose f)) = n + syntaxQuantifiers f := by
  rw [elimination_passes, universalClose_quantifiers]

/-! Regressions for equality-only input and abbreviation scope. They establish
Nat truth through the correctness interface, not performance benchmarks. -/

theorem equality_reflexive_check {n : ℕ} (t : Term n) (ρ : Env n) :
    check (.eq t t) ρ = true := (check_correct _ ρ).mpr rfl

theorem equality_reflexive_valid {n : ℕ} (t : Term n) :
    checkValid (.eq t t) = true := (checkValid_correct _).mpr (fun _ => rfl)

theorem successor_not_zero_check {n : ℕ} (t : Term n) (ρ : Env n) :
    check (.eq (.succ t) .zero) ρ = false := by
  apply (check_false_iff _ ρ).mpr
  change t.eval ρ + 1 ≠ 0
  omega

theorem less_check_correct {n : ℕ} (s t : Term n) (ρ : Env n) :
    check (Original.less s t) ρ = true ↔ s.eval ρ < t.eval ρ :=
  (check_correct _ ρ).trans (Original.less_correct s t ρ)

theorem congruent_check_correct {n : ℕ} (k : ℕ) (s t : Term n) (ρ : Env n) :
    check (Original.congruent k s t) ρ = true ↔ Cong k (s.eval ρ) (t.eval ρ) :=
  (check_correct _ ρ).trans (Original.congruent_correct k s t ρ)

theorem zero_modulus_check_correct {n : ℕ} (s t : Term n) (ρ : Env n) :
    check (Original.congruent 0 s t) ρ = true ↔ s.eval ρ = t.eval ρ := by
  simpa only [Cong, Nat.mod_zero] using congruent_check_correct 0 s t ρ

theorem zero_not_less_zero_check :
    checkSentence (Original.less (.zero : Term 0) .zero) = false :=
  (checkSentence_false_iff _).mpr Original.zero_not_less_zero

theorem captureExample_check : checkSentence Original.captureExample = true :=
  (checkSentence_correct _).mpr Original.captureExample_true

theorem captureExample_passes :
    Iteration.passCount (Original.toCore Original.captureExample) = 3 := by
  rw [elimination_passes]
  rfl

def equalityWitness : Original.Syntax 0 := .all (.ex (.eq (.var 0) (.var 1)))

theorem equalityWitness_check : checkSentence equalityWitness = true := by
  apply (checkSentence_correct _).mpr
  change ∀ x : ℕ, ∃ y : ℕ, y = x
  intro x
  exact ⟨x, rfl⟩

theorem empty_clause_elementary {n : ℕ} (ρ : Env n) :
    (dnfElementary ([[]] : Yasuhara.DNF n)).eval ρ := by
  apply (dnfElementary_correct _ ρ).mpr
  simp

theorem empty_dnf_elementary {n : ℕ} (ρ : Env n) :
    ¬ (dnfElementary ([] : Yasuhara.DNF n)).eval ρ := by
  rw [dnfElementary_correct]
  simp

theorem single_atom_expansion_count {n : ℕ} (a : PositiveAtom n) :
    syntaxQuantifiers (Original.expand (Step9.render [[a]])) = 1 := by
  rw [expanded_dnf_count]
  rfl

end YuTong.Presburger.Yasuhara.OriginalRoute
