module

public import PsGraphChecker

/-! Comparison-table events in a short-circuit graph certificate checker.
An event contains the two actual roots. Its charges are Boolean table entries
and association-list key comparisons. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs

abbrev Event := Root × Root
abbrev Events := List Event
abbrev Outcome := Option Root × Events

def stage : Option Root → Option Root → Bool × Events
  | some g, some t => (GraphComparison.compareRoots g t, [(g,t)])
  | _, _ => (false, [])

def annotation {n : ℕ} (A : Original.Syntax n) : Option Root :=
  if coreSyntax A then some (graph A) else none

theorem stage_target (r : Option Root) (t : Root) :
    (stage r (some t)).1 = compareResult r t := by cases r <;> rfl

theorem stage_annotation {n : ℕ} (r : Option Root) (A : Original.Syntax n) :
    (stage r (annotation A)).1 = matchAnnotation r A := by
  cases h : coreSyntax A <;> cases r <;> simp [stage, annotation, matchAnnotation, compareResult, h]

theorem stage_length (r t : Option Root) : (stage r t).2.length ≤ 1 := by
  cases r <;> cases t <;> simp [stage]

theorem stage_hit (r t : Option Root) (h : (stage r t).1 = true) :
    r.isSome = true ∧ (stage r t).2.length = 1 := by
  cases r <;> cases t <;> simp_all [stage]

/-- Only a successful major annotation check forces the minor premise. -/
def combine {n : ℕ} (A B : Original.Syntax n) (major : Outcome) (minor : Unit → Outcome) : Outcome :=
  let m := stage major.1 (annotation (.imp A B))
  if m.1 then
    let q := minor ()
    let s := stage q.1 (annotation A)
    (if s.1 then some (graph B) else none, major.2 ++ m.2 ++ q.2 ++ s.2)
  else (none, major.2 ++ m.2)

def walk : {n : ℕ} → Certificate n → Outcome
  | n, .arithmetic w => (checkGraph (n := n) (.arithmetic w), [])
  | _, .logical w => (checkGraph (.logical w), [])
  | _, .ug p =>
    let v := walk p
    (v.1.map generalizeRoot, v.2)
  | _, .mp A B p q => combine A B (walk p) (fun _ => walk q)

theorem walk_answer {n : ℕ} (c : Certificate n) : (walk c).1 = checkGraph c := by
  induction c with
  | arithmetic w => rfl
  | logical w => rfl
  | ug p ih => simp only [walk, checkGraph, ih]
  | mp A B p q hp hq =>
    cases hm : matchAnnotation (checkGraph p) (.imp A B) <;>
      simp [walk, combine, checkGraph, stage_annotation, hp, hq, hm]

def Counted (v : Outcome) (m : ℕ) : Prop :=
  v.2.length ≤ 2*m ∧ (v.1.isSome = true → v.2.length = 2*m)

theorem combine_count {n : ℕ} (A B : Original.Syntax n) (p : Outcome) (q : Unit → Outcome)
    (i j : ℕ) (hp : Counted p i) (hq : Counted (q ()) j) :
    Counted (combine A B p q) (i+j+1) := by
  obtain ⟨pu, pe⟩ := hp
  obtain ⟨qu, qe⟩ := hq
  let m := stage p.1 (annotation (.imp A B))
  let s := stage (q ()).1 (annotation A)
  have mu : m.2.length ≤ 1 := stage_length _ _
  have su : s.2.length ≤ 1 := stage_length _ _
  cases hm : m.1 with
  | false =>
    have hv : combine A B p q = (none, p.2 ++ m.2) := by
      have hd : (stage p.1 (annotation (.imp A B))).1 = false := hm
      simp [combine, hd, m]
    rw [hv]
    constructor
    · change (p.2 ++ m.2).length ≤ 2*(i+j+1)
      rw [List.length_append]
      omega
    · intro impossible
      cases impossible
  | true =>
    obtain ⟨ph, ml⟩ := stage_hit p.1 (annotation (.imp A B)) hm
    have plen := pe ph
    change m.2.length = 1 at ml
    have hv : combine A B p q =
        (if s.1 then some (graph B) else none, p.2 ++ m.2 ++ (q ()).2 ++ s.2) := by
      have hd : (stage p.1 (annotation (.imp A B))).1 = true := hm
      simp [combine, hd, m, s]
    rw [hv]
    change (p.2 ++ m.2 ++ (q ()).2 ++ s.2).length ≤ 2*(i+j+1) ∧
      ((if s.1 then some (graph B) else none).isSome = true →
        (p.2 ++ m.2 ++ (q ()).2 ++ s.2).length = 2*(i+j+1))
    simp only [List.length_append]
    constructor
    · omega
    · cases hs : s.1 with
      | false => simp
      | true =>
        obtain ⟨qh, sl⟩ := stage_hit (q ()).1 (annotation A) hs
        change s.2.length = 1 at sl
        have qlen := qe qh
        intro _
        omega

theorem walk_count {n : ℕ} (c : Certificate n) :
    Counted (walk c) (Bounds.mpCount c) := by
  induction c with
  | arithmetic w => simp [Counted, walk, Bounds.mpCount]
  | logical w => simp [Counted, walk, Bounds.mpCount]
  | mp A B p q hp hq => exact combine_count A B (walk p) (fun _ => walk q) _ _ hp hq
  | ug p ih =>
    obtain ⟨hu, he⟩ := ih
    refine ⟨hu, ?_⟩
    change ((walk p).1.map generalizeRoot).isSome = true → _
    intro h
    apply he
    cases hr : (walk p).1 <;> simp_all

def finish (v : Outcome) (t : Root) : Bool × Events :=
  let last := stage v.1 (some t)
  (last.1, v.2 ++ last.2)

def observe (n : ℕ) (t : Option Root) (k : ℕ) : Bool × Events :=
  match t with
  | none => (false, [])
  | some g =>
    match Numeric.decode n k with
    | none => (false, [])
    | some c => finish (walk c) g

theorem observe_answer (n f k : ℕ) :
    (observe n (prepare n f) k).1 = ProofSearch.accept (n,f) k := by
  rw [← probe_correct n f k]
  cases ht : prepare n f with
  | none => rfl
  | some t =>
    cases hd : Numeric.decode n k <;>
      simp [observe, probe, hd, finish, stage_target, walk_answer, compareResult]

theorem typed_counts {n : ℕ} (c : Certificate n) (t : Root) :
    (finish (walk c) t).2.length ≤ 2*Bounds.mpCount c + 1 ∧
    ((finish (walk c) t).1 = true → (finish (walk c) t).2.length = 2*Bounds.mpCount c + 1) := by
  obtain ⟨hu, he⟩ := walk_count c
  have hl := stage_length (walk c).1 (some t)
  simp only [finish, List.length_append]
  constructor
  · omega
  · intro h
    obtain ⟨hs, hlen⟩ := stage_hit (walk c).1 (some t) h
    rw [he hs, hlen]

def entries (e : Event) : ℕ :=
  GraphComparison.pairs (GraphComparison.buildTable e.2.1 e.1.1).2

def keys (e : Event) : ℕ :=
  GraphComparison.tableChecks e.2.1 e.1.1 +
    GraphComparison.accessChecks (GraphComparison.buildTable e.2.1 e.1.1).2 e.1.2 e.2.2

def total (w : Event → ℕ) : Events → ℕ
  | [] => 0
  | e :: es => w e + total w es

theorem entries_exact (e : Event) : entries e = e.1.1.length * e.2.1.length :=
  GraphComparison.pairs_exact _ _

theorem keys_bound (e : Event) :
    keys e ≤ e.1.1.length * (e.2.1.length * (2*(e.1.1.length + e.2.1.length))) +
      (e.1.1.length + e.2.1.length) :=
  GraphComparison.comparison_key_bound e.1 e.2

theorem totals_bound (es : Events) (W : ℕ)
    (hw : ∀ e ∈ es, e.1.1.length ≤ W ∧ e.2.1.length ≤ W) :
    total entries es ≤ es.length * (W*W) ∧
    total keys es ≤ es.length * (W*(W*(2*(W+W))) + (W+W)) := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    obtain ⟨hl, hr⟩ := hw e List.mem_cons_self
    have tail := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have hs := Nat.add_le_add hl hr
    have hk := (keys_bound e).trans (Nat.add_le_add
      (Nat.mul_le_mul hl (Nat.mul_le_mul hr (Nat.mul_le_mul_left 2 hs))) hs)
    have he := (entries_exact e).le.trans (Nat.mul_le_mul hl hr)
    constructor
    · simpa only [total, List.length_cons, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add he tail.1
    · simpa only [total, List.length_cons, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hk tail.2

theorem checker_work_bound {n : ℕ} (c : Certificate n) (t : Root) (W : ℕ)
    (hw : ∀ e ∈ (finish (walk c) t).2, e.1.1.length ≤ W ∧ e.2.1.length ≤ W) :
    total entries (finish (walk c) t).2 ≤ (2*Bounds.mpCount c+1)*(W*W) ∧
    total keys (finish (walk c) t).2 ≤
      (2*Bounds.mpCount c+1)*(W*(W*(2*(W+W))) + (W+W)) := by
  have hn := (typed_counts c t).1
  obtain ⟨he, hk⟩ := totals_bound _ W hw
  exact ⟨he.trans (Nat.mul_le_mul_right _ hn), hk.trans (Nat.mul_le_mul_right _ hn)⟩

/-- All comparison tables encountered during the fixed-width search, in probe order. -/
def scan (n : ℕ) (t : Option Root) : ℕ → SearchCosts.Tape → Option ℕ × Events
  | 0, _ => (none, [])
  | fuel+1, tape =>
    let v := observe n t (SearchCosts.value tape)
    if v.1 then (some (SearchCosts.value tape), v.2)
    else if SearchCosts.full tape then (none, v.2)
    else
      let tail := scan n t fuel (SearchCosts.bump tape)
      (tail.1, v.2 ++ tail.2)

theorem scan_answer (n f fuel : ℕ) (tape : SearchCosts.Tape) :
    (scan n (prepare n f) fuel tape).1 = SearchCosts.run (ProofSearch.accept (n,f)) fuel tape := by
  induction fuel generalizing tape with
  | zero => rfl
  | succ fuel ih =>
    cases ha : ProofSearch.accept (n,f) (SearchCosts.value tape) <;>
      cases hf : SearchCosts.full tape <;> simp [scan, SearchCosts.run, observe_answer, ha, hf, ih]

theorem search_least (n f b k : ℕ) :
    (scan n (prepare n f) (2^b) (SearchCosts.start b)).1 = some k ↔
      k < 2^b ∧ k ∈ ProofSearch.search (n,f) := by
  rw [scan_answer]
  exact SearchCosts.simulator_agreement (n,f) b k

theorem packed_counts {n : ℕ} (A : Original.Syntax n) (c : Certificate n) :
    (observe n (prepare n (Numeric.formulaCode A)) (Numeric.encode c)).2.length ≤
      2*Bounds.mpCount c + 1 ∧
    (PsCertificates.verify A c = true →
      (observe n (prepare n (Numeric.formulaCode A)) (Numeric.encode c)).2.length =
        2*Bounds.mpCount c + 1) := by
  have hh := typed_counts c (graph A)
  have ha : (finish (walk c) (graph A)).1 = PsCertificates.verify A c := by
    simp only [finish, stage_target, walk_answer, typed_answer]
  rw [ha] at hh
  simpa [observe, prepare, Numeric.formulaDecode_code, Numeric.decode_encode] using hh

theorem k_trace (n k : ℕ) :
    let A := ComparisonCosts.target n k
    (observe n (prepare n (Numeric.formulaCode A))
      (Numeric.encode (ComparisonCosts.witness n k))).2 = [(graph A, graph A)] := by
  dsimp only
  simp only [observe, prepare, Numeric.formulaDecode_code, Numeric.decode_encode, Option.map]; rfl

theorem k_entries (n k : ℕ) :
    let A := ComparisonCosts.target n k
    total entries (observe n (prepare n (Numeric.formulaCode A))
      (Numeric.encode (ComparisonCosts.witness n k))).2 = (6*k+5)^2 := by
  dsimp only
  rw [k_trace]
  simp only [total, Nat.add_zero, entries_exact, (target_profile n k).1, pow_two]

end YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs
