module

public import PsGraphKeyLowerBound

/-! Dense expansion-graph comparison. The cost unit is an attempted array
element lookup, including a lookup returning the default. Appends, payload
comparisons, index arithmetic and allocation have separate costs. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense

abbrev Matrix := Array (Array Bool)

def readAt {α : Type} (fallback : α) (xs : Array α) (i : ℕ) : α := xs[i]?.getD fallback

theorem read_push {α : Type} (d x : α) (xs : Array α) (i : ℕ) :
    readAt d (xs.push x) i = if i = xs.size then x else readAt d xs i := by
  by_cases h : i = xs.size <;> simp [readAt, Array.getElem?_push, h]

def lookup (tab : Matrix) (i j : ℕ) : Bool := readAt false (readAt #[] tab i) j

def testCell (prev : ℕ → ℕ → Bool) : Cell → Cell → Bool × ℕ
  | .neg i, .neg j | .all i, .all j => (prev i j, 2)
  | .imp i u, .imp j v => if prev i j then (prev u v, 4) else (false, 2)
  | x, y => (GraphComparison.cellTest prev x y, 0)

theorem test_answer (prev : ℕ → ℕ → Bool) (x y : Cell) :
    (testCell prev x y).1 = GraphComparison.cellTest prev x y := by
  cases x <;> cases y <;> simp only [testCell, GraphComparison.cellTest]; split <;> simp_all

theorem test_limit (prev : ℕ → ℕ → Bool) (x y : Cell) : (testCell prev x y).2 ≤ 4 := by
  cases x <;> cases y <;> simp only [testCell] <;> first | omega | split <;> omega

def make (f : Cell → Bool × ℕ) : Heap → Array Bool × ℕ
  | [] => (#[], 0)
  | c :: cs =>
    let tail := make f cs
    let val := f c
    (tail.1.push val.1, tail.2 + val.2)

theorem make_size (f : Cell → Bool × ℕ) (h : Heap) : (make f h).1.size = h.length := by
  induction h <;> simp_all [make]

theorem make_read (f : Cell → Bool × ℕ) (h : Heap) (i : ℕ) :
    readAt false (make f h).1 i =
      GraphComparison.fetch false i (GraphComparison.makeRow (fun c => (f c).1) h).2 := by
  induction h with
  | nil => simp [make, readAt, GraphComparison.makeRow, GraphComparison.fetch]
  | cons c cs ih =>
    simp only [make, read_push, make_size, GraphComparison.makeRow, GraphComparison.fetch,
      GraphComparison.row_address, ih]

def fill (right : Heap) : Heap → Matrix × ℕ
  | [] => (#[], 0)
  | c :: cs =>
    let prev := fill right cs
    let row := make (testCell (lookup prev.1) c) right
    (prev.1.push row.1, prev.2 + row.2)

theorem fill_size (right left : Heap) : (fill right left).1.size = left.length := by
  induction left <;> simp_all [fill]

theorem lookup_push (tab : Matrix) (r : Array Bool) (i j : ℕ) :
    lookup (tab.push r) i j = if i = tab.size then readAt false r j else lookup tab i j := by
  by_cases hi : i = tab.size <;> simp [lookup, read_push, hi]

theorem list_lookup_step (right : Heap) (c : Cell) (cs : Heap) (i j : ℕ) :
    GraphComparison.entry (GraphComparison.buildTable right (c::cs)).2 i j =
      if i = cs.length then
        GraphComparison.fetch false j (GraphComparison.makeRow
          (GraphComparison.cellTest (GraphComparison.entry (GraphComparison.buildTable right cs).2) c) right).2
      else GraphComparison.entry (GraphComparison.buildTable right cs).2 i j := by
  by_cases hi : i = cs.length <;>
    simp [GraphComparison.entry, GraphComparison.buildTable, GraphComparison.fetch,
      (GraphComparison.table_size cs right).1, hi]

theorem lookup_correct (right left : Heap) :
    lookup (fill right left).1 = GraphComparison.entry (GraphComparison.buildTable right left).2 := by
  induction left with
  | nil => funext i j; simp [lookup, fill, readAt, GraphComparison.entry, GraphComparison.buildTable, GraphComparison.fetch]
  | cons c cs ih =>
    funext i j
    change lookup ((fill right cs).1.push (make (testCell (lookup (fill right cs).1) c) right).1) i j = _
    simp only [lookup_push, fill_size, list_lookup_step, make_read, test_answer, ih]

def compare (a b : Root) : Bool × ℕ :=
  let tab := fill b.1 a.1
  (lookup tab.1 a.2 b.2, tab.2+2)

theorem compare_answer (a b : Root) : (compare a b).1 = GraphComparison.compareRoots a b :=
  congrFun (congrFun (lookup_correct b.1 a.1) a.2) b.2

theorem make_limit (prev : ℕ → ℕ → Bool) (c : Cell) (right : Heap) :
    (make (testCell prev c) right).2 ≤ right.length*4 := by
  induction right with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    simpa only [make, List.length_cons, Nat.succ_mul] using Nat.add_le_add ih (test_limit prev c d)

theorem fill_limit (right left : Heap) : (fill right left).2 ≤ left.length*(right.length*4) := by
  induction left with
  | nil => simp [fill]
  | cons c cs ih =>
    simpa only [fill, List.length_cons, Nat.succ_mul] using
      Nat.add_le_add ih (make_limit (lookup (fill right cs).1) c right)

def reads (e : Event) : ℕ := (compare e.1 e.2).2

theorem event_limit (e : Event) : reads e ≤ 4*entries e+2 := by
  rw [entries_exact]
  change (fill e.2.1 e.1.1).2 + 2 ≤ _
  calc
    _ ≤ e.1.1.length*(e.2.1.length*4)+2 := Nat.add_le_add_right (fill_limit _ _) 2
    _ = _ := by ring

def pair : Option Root → Option Root → Bool × ℕ
  | some g, some t => compare g t
  | _, _ => (false, 0)

def tally {α : Type} (v : α × Events) : α × ℕ := (v.1, total reads v.2)

theorem pair_correct (r t : Option Root) : pair r t = tally (stage r t) := by
  cases r with
  | none => cases t <;> rfl
  | some g =>
    cases t with
    | none => rfl
    | some t =>
      apply Prod.ext
      · exact compare_answer g t
      · simp [pair, tally, stage, total, reads]

def checked : {n : ℕ} → Certificate n → Option Root × ℕ
  | n, .arithmetic w => (checkGraph (n := n) (.arithmetic w), 0)
  | _, .logical w => (checkGraph (.logical w), 0)
  | _, .ug p =>
    let v := checked p
    (v.1.map generalizeRoot, v.2)
  | _, .mp A B p q =>
    let v := checked p
    let m := pair v.1 (annotation (.imp A B))
    if m.1 then
      let u := checked q
      let s := pair u.1 (annotation A)
      (if s.1 then some (graph B) else none, v.2 + m.2 + u.2 + s.2)
    else (none, v.2 + m.2)

theorem checked_correct {n : ℕ} (c : Certificate n) : checked c = tally (walk c) := by
  induction c with
  | arithmetic w => rfl
  | logical w => rfl
  | ug p ih => simp only [checked, walk, ih, tally]
  | mp A B p q hp hq =>
    cases h : (stage (walk p).1 (annotation (.imp A B))).1 <;>
      simp [checked, walk, combine, hp, hq, pair_correct, tally, h, total_append_events, Nat.add_assoc]

def candidate (n : ℕ) (t : Option Root) (k : ℕ) : Bool × ℕ :=
  match t with
  | none => (false, 0)
  | some g =>
    match Numeric.decode n k with
    | none => (false, 0)
    | some c =>
      let v := checked c
      let last := pair v.1 (some g)
      (last.1, v.2 + last.2)

theorem candidate_correct (n : ℕ) (t : Option Root) (k : ℕ) :
    candidate n t k = tally (observe n t k) := by
  cases t with
  | none => rfl
  | some g =>
    cases hd : Numeric.decode n k <;>
      simp [candidate, observe, hd, checked_correct, pair_correct, tally, finish, total_append_events, total]

theorem numeric_answer (n f k : ℕ) : (candidate n (prepare n f) k).1 = ProofSearch.accept (n,f) k := by
  rw [candidate_correct]
  exact observe_answer n f k

theorem bounded_least_dense (n f b k : ℕ) :
    SearchCosts.run (fun j => (candidate n (prepare n f) j).1) (2^b) (SearchCosts.start b) = some k ↔
    k < 2^b ∧ k ∈ ProofSearch.search (n,f) := by
  simp only [numeric_answer]
  exact SearchCosts.simulator_agreement (n,f) b k

theorem trace_limit (es : Events) : total reads es ≤ 4*total entries es + 2*es.length := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    have hh := event_limit e
    simp only [total, List.length_cons]
    omega

theorem certificate_limit {n : ℕ} (A : Original.Syntax n) (c : Certificate n) :
    (candidate n (prepare n (Numeric.formulaCode A)) (Numeric.encode c)).2 ≤
      (inputMass (@width) c A)^2 + 2*(2*Bounds.mpCount c+1) := by
  have h := trace_limit (finish (walk c) (graph A)).2
  have he := (typed_polynomial c A).1
  have hn := (typed_counts c (graph A)).1
  have cap := h.trans (Nat.add_le_add he (Nat.mul_le_mul_left 2 hn))
  simpa only [candidate_correct, tally, observe, prepare, Numeric.formulaDecode_code,
    Numeric.decode_encode, Option.map] using cap

theorem atom_make {m n : ℕ} (s t : Term m) (u v : Term n) (prev : ℕ → ℕ → Bool) (e : ℕ) :
    (make (testCell prev (.atom s t)) (KeyLowerBound.ladder u v e)).2 = 0 := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [KeyLowerBound.ladder, make, testCell, ih, Nat.add_zero]

theorem all_make {n : ℕ} (u v : Term n) (prev : ℕ → ℕ → Bool) (i e : ℕ) :
    (make (testCell prev (.all i)) (KeyLowerBound.ladder u v e)).2 = 2*e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [KeyLowerBound.ladder, make, testCell, ih, Nat.mul_succ]

theorem ladder_fill {m n : ℕ} (s t : Term m) (u v : Term n) (d e : ℕ) :
    (fill (KeyLowerBound.ladder u v e) (KeyLowerBound.ladder s t d)).2 = d*(2*e) := by
  induction d with
  | zero => simp only [KeyLowerBound.ladder, fill, atom_make, Nat.zero_add, Nat.zero_mul]
  | succ d ih =>
    change (fill (KeyLowerBound.ladder u v e) (KeyLowerBound.ladder s t d)).2 +
      (make (testCell (lookup (fill (KeyLowerBound.ladder u v e) (KeyLowerBound.ladder s t d)).1) (.all d))
        (KeyLowerBound.ladder u v e)).2 = _
    rw [ih, all_make]
    exact (Nat.succ_mul d (2*e)).symm

theorem family_reads (n k : ℕ) :
    let A := KeyLowerBound.sentenceAt n k
    let c := KeyLowerBound.certificateAt n k
    (candidate n (prepare n (Numeric.formulaCode A)) (Numeric.encode c)).2 = 2*((k+1)^2+1) := by
  dsimp only
  rw [candidate_correct]
  change total reads (observe n (prepare n (Numeric.formulaCode (KeyLowerBound.sentenceAt n k)))
    (Numeric.encode (KeyLowerBound.certificateAt n k))).2 = _
  rw [KeyLowerBound.family_probe]
  obtain ⟨m,s,t,hh⟩ := KeyLowerBound.heap_shape n k
  simp only [total, Nat.add_zero, reads, compare, hh, ladder_fill]
  ring

end YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense
