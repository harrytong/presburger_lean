module

public import PsGraphComparison

/-! Check Ps certificates with graph-valued conclusions. MP annotations refer
to literal core syntax. External targets and axiom inputs admit abbreviations.
A generalization adds one cell above its child's root. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker

abbrev Root := Heap × ℕ

inductive Represents {n : ℕ} : Option Root → Option (Original.Syntax n) → Prop where
  | failure : Represents none none
  | success {g : Root} {A : Original.Syntax n} (h : Denotes g.1 g.2 A) :
      Represents (some g) (some A)

def coreSyntax : {n : ℕ} → Original.Syntax n → Bool
  | _, .eq _ _ => true
  | _, .neg A => coreSyntax A
  | _, .all A => coreSyntax A
  | _, .imp A B => coreSyntax A && coreSyntax B
  | _, _ => false

theorem coreSyntax_correct {n : ℕ} (A : Original.Syntax n) :
    coreSyntax A = true ↔ PsCalculus.IsCore A := by
  induction A <;> simp_all [coreSyntax, PsCalculus.IsCore]

theorem expand_core {n : ℕ} (A : Original.Syntax n) :
    PsCalculus.IsCore A → PsCalculus.expand A = A := by
  induction A with
  | eq s t => intro _; rfl
  | neg A ih => intro h; exact congrArg Original.Syntax.neg (ih h)
  | all A ih => intro h; exact congrArg Original.Syntax.all (ih h)
  | imp A B ihA ihB =>
    intro h
    change PsCalculus.IsCore A ∧ PsCalculus.IsCore B at h
    change Original.Syntax.imp (PsCalculus.expand A) (PsCalculus.expand B) = _
    rw [ihA h.1, ihB h.2]
  | conj _ _ _ _ | disj _ _ _ _ | iff _ _ _ _ | ex _ _ => intro h; exact False.elim h

theorem denotation_core {h : Heap} {i n : ℕ} {A : Original.Syntax n}
    (hx : Denotes h i A) : PsCalculus.IsCore A := by
  induction hx <;> simp_all [PsCalculus.IsCore]

def compareResult (result : Option Root) (target : Root) : Bool :=
  match result with
  | none => false
  | some g => GraphComparison.compareRoots g target

theorem compareResult_correct {n : ℕ} {r : Option Root} {v : Option (Original.Syntax n)}
    {t : Root} {A : Original.Syntax n} (hr : Represents r v) (ht : Denotes t.1 t.2 A) :
    compareResult r t = resultMatches v A := by
  cases hr with
  | failure => rfl
  | @success g B h =>
    have he : GraphComparison.compareRoots g t = true ↔ formulaEq B A = true :=
      (GraphComparison.table_correct g.1 t.1 h ht).trans (formulaEq_correct B A).symm
    change GraphComparison.compareRoots g t = formulaEq B A
    cases h₁ : GraphComparison.compareRoots g t <;> cases h₂ : formulaEq B A <;> simp_all

def matchAnnotation {n : ℕ} (r : Option Root) (A : Original.Syntax n) : Bool :=
  if coreSyntax A then compareResult r (graph A) else false

theorem annotation_correct {n : ℕ} {r : Option Root} {v : Option (Original.Syntax n)}
    (hr : Represents r v) (A : Original.Syntax n) :
    matchAnnotation r A = resultMatches v A := by
  by_cases hc : coreSyntax A = true
  · have ha := (graph_spec A).1
    rw [expand_core A ((coreSyntax_correct A).mp hc)] at ha
    simpa only [matchAnnotation, ite_eq_left hc] using compareResult_correct (t := graph A) hr ha
  · simp only [matchAnnotation, ite_eq_right hc]
    cases hr with
    | failure => rfl
    | @success g B hb =>
      cases hm : resultMatches (some B) A with
      | false => rfl
      | true =>
        have eqBA : B = A := Option.some.inj ((resultMatches_correct _ _).mp hm)
        exact False.elim (hc ((coreSyntax_correct A).mpr (eqBA ▸ denotation_core hb)))

def generalizeRoot (g : Root) : Root := (.all g.2 :: g.1, g.1.length)

theorem generalize_correct {n : ℕ} {r : Option Root} {v : Option (Original.Syntax (n+1))}
    (hr : Represents r v) :
    Represents (r.map generalizeRoot) (v.map Original.Syntax.all) := by
  cases hr with
  | failure => exact Represents.failure
  | success h => exact Represents.success (Denotes.all h)

def checkGraph : {n : ℕ} → Certificate n → Option Root
  | n, .arithmetic w =>
    if arithmeticValid w then some (graph (PsCalculus.embedClosed (n := n) (arithmeticFormula w)))
    else none
  | _, .logical w => some (graph (schemeInput w))
  | _, .ug p => (checkGraph p).map generalizeRoot
  | _, .mp A B major minor =>
    if matchAnnotation (checkGraph major) (.imp A B) && matchAnnotation (checkGraph minor) A
    then some (graph B) else none

theorem checkGraph_correct {n : ℕ} (c : Certificate n) :
    Represents (checkGraph c) (check c) := by
  induction c with
  | arithmetic w =>
    cases hv : arithmeticValid w <;> simp [checkGraph, check, hv]
    · exact Represents.failure
    · exact Represents.success (graph_spec _).1
  | logical w =>
    simp only [checkGraph, check, ← scheme_correct]
    exact Represents.success (graph_spec _).1
  | ug p ih => exact generalize_correct ih
  | mp A B p q hp hq =>
    simp only [checkGraph, check, annotation_correct hp, annotation_correct hq]
    by_cases h : (resultMatches (check p) (.imp A B) && resultMatches (check q) A) = true
    · simp only [ite_eq_left h]
      have hm : check p = some (.imp A B) ∧ check q = some A := by
        simpa only [Bool.and_eq_true, resultMatches_correct] using h
      have hc : PsCalculus.IsCore A ∧ PsCalculus.IsCore B := accepted_result_core hm.1
      exact Represents.success (by simpa only [expand_core B hc.2] using (graph_spec B).1)
    · simpa only [ite_eq_right h] using (Represents.failure (n := _))

def prepare (n f : ℕ) : Option Root := (Numeric.formulaDecode n f).map graph

def probe (n : ℕ) (prepared : Option Root) (k : ℕ) : Bool :=
  match prepared with
  | none => false
  | some t => compareResult ((Numeric.decode n k).bind checkGraph) t

theorem probe_correct (n f k : ℕ) :
    probe n (prepare n f) k = ProofSearch.accept (n,f) k := by
  cases hf : Numeric.formulaDecode n f with
  | none => simp [prepare, probe, ProofSearch.accept, Numeric.verifyCode, hf]
  | some A =>
    cases hd : Numeric.decode n k with
    | none =>
      simp [prepare, probe, ProofSearch.accept, Numeric.verifyCode, Numeric.checkCode,
        hf, hd, compareResult, resultMatches]
    | some c =>
      simpa only [prepare, probe, ProofSearch.accept, Numeric.verifyCode, Numeric.checkCode,
        hf, hd, Option.map, Option.bind] using
        (compareResult_correct (t := graph A) (checkGraph_correct c) (graph_spec A).1)

theorem typed_answer {n : ℕ} (A : Original.Syntax n) (c : Certificate n) :
    compareResult (checkGraph c) (graph A) = PsCertificates.verify A c :=
  compareResult_correct (t := graph A) (checkGraph_correct c) (graph_spec A).1

def bounded (n f b : ℕ) : Option ℕ :=
  let target := prepare n f
  SearchCosts.run (probe n target) (2^b) (SearchCosts.start b)

theorem bounded_correct (n f b : ℕ) : bounded n f b =
    SearchCosts.run (ProofSearch.accept (n,f)) (2^b) (SearchCosts.start b) := by
  have he : probe n (prepare n f) = ProofSearch.accept (n,f) := funext (probe_correct n f)
  exact congrArg (fun test => SearchCosts.run test (2^b) (SearchCosts.start b)) he

theorem bounded_least (n f b k : ℕ) : bounded n f b = some k ↔
    k < 2^b ∧ k ∈ ProofSearch.search (n,f) := by
  rw [bounded_correct]
  exact SearchCosts.simulator_agreement (n,f) b k

theorem budget_valid {n : ℕ} (A : Original.Syntax n) (L : ℕ)
    (hL : (Encoding.encodeFormula A).length ≤ L) :
    (∃ k, bounded n (Numeric.formulaCode A) (Bounds.bits (n,L)) = some k) ↔
      ∀ ρ : Env n, Original.eval A ρ := by
  simp only [bounded_correct]
  exact SearchCosts.budget_decides A L hL

end YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker
