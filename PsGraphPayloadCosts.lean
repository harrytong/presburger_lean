module

public import PsDenseGraphChecker

/-! Dense graph equality with encoded term fields. Preparation emits the token
words once per input heap for each reached table. A token test compares two
nonempty list heads. Word lengths below specify output volume. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload

abbrev Word := List Encoding.Token

def scan : Word → Word → Bool × Nat
  | [], [] => (true, 0)
  | x :: xs, y :: ys =>
    if x = y then
      let rest := scan xs ys
      (rest.1, rest.2 + 1)
    else (false, 1)
  | _, _ => (false, 0)

theorem scan_answer (xs ys : Word) : (scan xs ys).1 = decide (xs = ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [scan]
  | cons x xs ih =>
    cases ys with
    | nil => simp [scan]
    | cons y ys => by_cases h : x = y <;> simp [scan, h, ih]

theorem scan_limits (xs ys : Word) :
    (scan xs ys).2 ≤ xs.length ∧ (scan xs ys).2 ≤ ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [scan]
  | cons x xs ih =>
    cases ys with
    | nil => simp [scan]
    | cons y ys =>
      by_cases h : x = y
      · obtain ⟨hl, hr⟩ := ih ys
        exact ⟨by simpa [scan, h] using Nat.succ_le_succ hl,
               by simpa [scan, h] using Nat.succ_le_succ hr⟩
      · simp [scan, h]

theorem scan_self (xs : Word) : scan xs xs = (true, xs.length) := by
  induction xs <;> simp_all [scan]

def fields (a b c d : Word) : Bool × Nat :=
  let lhsResult := scan a c
  if lhsResult.1 then
    let rhsResult := scan b d
    (rhsResult.1, lhsResult.2 + rhsResult.2)
  else (false, lhsResult.2)

theorem fields_answer (a b c d : Word) :
    (fields a b c d).1 = decide (a = c ∧ b = d) := by
  by_cases h : a = c <;> simp [fields, scan_answer, h]

theorem fields_limits (a b c d : Word) :
    (fields a b c d).2 ≤ a.length + b.length ∧
    (fields a b c d).2 ≤ c.length + d.length := by
  obtain ⟨ha, hc⟩ := scan_limits a c
  obtain ⟨hb, hd⟩ := scan_limits b d
  cases h : (scan a c).1 <;> simp only [fields, h, Bool.false_eq_true, ite_false, ite_true] <;> omega

inductive Stored where
  | atom (left right : Word)
  | neg (i : Nat)
  | imp (i j : Nat)
  | all (i : Nat)

def store : Cell → Stored
  | .atom a b => .atom (Encoding.encodeTerm a) (Encoding.encodeTerm b)
  | .neg i => .neg i
  | .imp i j => .imp i j
  | .all i => .all i

def atomWeight : Stored → Nat
  | .atom _ _ => 1
  | _ => 0

def wordLength : Stored → Nat
  | .atom a b => a.length + b.length
  | _ => 0

def mass (weight : Stored → Nat) : List Stored → Nat
  | [] => 0
  | x :: xs => mass weight xs + weight x

def test (prev : Nat → Nat → Bool) : Stored → Stored → Bool × Nat
  | .atom a b, .atom c d => fields a b c d
  | .all i, .all j | .neg i, .neg j => (prev i j, 0)
  | .imp i u, .imp j v => (prev i j && prev u v, 0)
  | _, _ => (false, 0)

theorem test_agrees (prev : Nat → Nat → Bool) (x y : Cell) :
    (test prev (store x) (store y)).1 = (Dense.testCell prev x y).1 := by
  rw [Dense.test_answer]
  cases x <;> cases y <;> simp [store, test, GraphComparison.cellTest, fields_answer]

theorem test_limits (prev : Nat → Nat → Bool) (x y : Stored) :
    (test prev x y).2 ≤ wordLength x * atomWeight y ∧
    (test prev x y).2 ≤ atomWeight x * wordLength y := by
  cases x <;> cases y <;> simp [test, wordLength, atomWeight, fields_limits]

def row (f : Stored → Bool × Nat) : List Stored → Array Bool × Nat
  | [] => (#[], 0)
  | d :: ds =>
    let tail := row f ds
    let result := f d
    (tail.1.push result.1, tail.2 + result.2)

def table (right : List Stored) : List Stored → Matrix × Nat
  | [] => (#[], 0)
  | c :: cs =>
    let tail := table right cs
    let next := row (test (lookup tail.1) c) right
    (tail.1.push next.1, tail.2 + next.2)

theorem row_agrees (f : Stored → Bool × Nat) (g : Cell → Bool × Nat)
    (agree : ∀ d, (f (store d)).1 = (g d).1) (ds : Heap) :
    (row f (ds.map store)).1 = (Dense.make g ds).1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change ((row f (ds.map store)).1.push (f (store d)).1) =
      ((Dense.make g ds).1.push (g d).1)
    rw [ih, agree d]

theorem table_agrees (left right : Heap) :
    (table (right.map store) (left.map store)).1 = (Dense.fill right left).1 := by
  induction left with
  | nil => rfl
  | cons c cs ih =>
    change (table (right.map store) (cs.map store)).1.push
      (row (test (lookup (table (right.map store) (cs.map store)).1) (store c)) (right.map store)).1 =
      (Dense.fill right cs).1.push (Dense.make (Dense.testCell (lookup (Dense.fill right cs).1) c) right).1
    rw [ih]
    exact congrArg (fun r => (Dense.fill right cs).1.push r)
      (row_agrees _ _ (test_agrees (lookup (Dense.fill right cs).1) c) right)

theorem row_limit (f : Stored → Bool × Nat) (v : Stored → Nat) (k : Nat)
    (bound : ∀ y, (f y).2 ≤ k * v y) (ys : List Stored) :
    (row f ys).2 ≤ k * mass v ys := by
  induction ys with
  | nil => simp [row, mass]
  | cons y ys ih => simpa only [row, mass, Nat.mul_add] using Nat.add_le_add ih (bound y)

theorem table_limit (u v : Stored → Nat)
    (bound : ∀ (prev : Nat → Nat → Bool) x y, (test prev x y).2 ≤ u x * v y)
    (left right : List Stored) :
    (table right left).2 ≤ mass u left * mass v right := by
  induction left with
  | nil => simp [table, mass]
  | cons x xs ih =>
    simpa only [table, mass, Nat.add_mul] using Nat.add_le_add ih
      (row_limit _ v (u x) (bound (lookup (table right xs).1) x) right)

def compare (a b : Root) : Bool × Nat :=
  let tab := table (b.1.map store) (a.1.map store)
  (lookup tab.1 a.2 b.2, tab.2)

theorem compare_answer (a b : Root) : (compare a b).1 = GraphComparison.compareRoots a b := by
  simpa only [compare, Dense.compare, table_agrees] using Dense.compare_answer a b

def tests (e : Event) : Nat := (compare e.1 e.2).2

def tokens (h : Heap) : Nat := mass wordLength (h.map store)

def atoms (h : Heap) : Nat := mass atomWeight (h.map store)

def limit (e : Event) : Nat :=
  min (tokens e.1.1 * atoms e.2.1) (atoms e.1.1 * tokens e.2.1)

theorem event_limit (e : Event) : tests e ≤ limit e := by
  apply le_min
  · exact table_limit wordLength atomWeight (fun p x y => (test_limits p x y).1) _ _
  · exact table_limit atomWeight wordLength (fun p x y => (test_limits p x y).2) _ _

/-- Per table, the two prepared heaps emit this many term tokens in total. -/
def emitted (e : Event) : Nat := tokens e.1.1 + tokens e.2.1

def emittedByCell : Cell → Nat
  | .atom a b => (Encoding.encodeTerm a).length + (Encoding.encodeTerm b).length
  | _ => 0

theorem heap_emissions (h : Heap) : tokens h = (h.map emittedByCell).sum := by
  induction h with
  | nil => rfl
  | cons c cs ih =>
    change tokens cs + wordLength (store c) = emittedByCell c + (cs.map emittedByCell).sum
    rw [ih, Nat.add_comm]
    cases c <;> rfl

def pair : Option Root → Option Root → Bool × ℕ
  | some g, some t => compare g t
  | _, _ => (false, 0)

def tally {α : Type} (v : α × Events) : α × ℕ := (v.1, total tests v.2)

theorem pair_correct (r t : Option Root) : pair r t = tally (stage r t) := by
  cases r with
  | none => cases t <;> rfl
  | some g =>
    cases t with
    | none => rfl
    | some t =>
      apply Prod.ext
      · exact compare_answer g t
      · simp [pair, tally, stage, total, tests]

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

theorem bounded_least_payload (n f b k : ℕ) :
    SearchCosts.run (fun j => (candidate n (prepare n f) j).1) (2^b) (SearchCosts.start b) = some k ↔
    k < 2^b ∧ k ∈ ProofSearch.search (n,f) := by
  simp only [numeric_answer]
  exact SearchCosts.simulator_agreement (n,f) b k

theorem trace_limit (es : Events) : total tests es ≤ total limit es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih => exact Nat.add_le_add (event_limit e) ih

theorem packed_limit (n f k : Nat) :
    (candidate n (prepare n f) k).2 ≤ total limit (observe n (prepare n f) k).2 := by
  rw [candidate_correct]
  exact trace_limit _

def copies (x : Cell) : Nat → Heap
  | 0 => []
  | k+1 => x :: copies x k

theorem identical_row {n : Nat} (s t : Term n) (prev : Nat → Nat → Bool) (count : Nat) :
    (row (test prev (store (.atom s t))) ((copies (.atom s t) count).map store)).2 =
      count * emittedByCell (.atom s t) := by
  induction count with
  | zero => simp [copies, row]
  | succ k ih =>
    change (row (test prev (store (.atom s t))) ((copies (.atom s t) k).map store)).2 +
      (test prev (store (.atom s t)) (store (.atom s t))).2 = _
    rw [ih, Nat.succ_mul]
    simp [store, test, fields, scan_self, emittedByCell]

theorem identical_table {n : Nat} (s t : Term n) (m k : Nat) :
    (table ((copies (.atom s t) k).map store) ((copies (.atom s t) m).map store)).2 =
      m * (k * emittedByCell (.atom s t)) := by
  induction m with
  | zero => simp [copies, table]
  | succ m ih =>
    simp only [copies, List.map_cons, table, ih, identical_row, Nat.succ_mul]

theorem copies_mass (w : Stored → Nat) (x : Cell) (k : Nat) :
    mass w ((copies x k).map store) = k * w (store x) := by
  induction k <;> simp_all [copies, mass, Nat.succ_mul]

theorem sharp_bound {n : Nat} (s t : Term n) (m k i j : Nat) :
    let event : Event := ((copies (.atom s t) m, i), (copies (.atom s t) k, j))
    tests event = limit event ∧ emitted event = (m+k) * emittedByCell (.atom s t) := by
  dsimp only
  simp [tests, compare, identical_table, limit, tokens, atoms, emitted, copies_mass,
    wordLength, store, atomWeight, emittedByCell, Nat.add_mul,
    Nat.mul_left_comm, Nat.mul_comm]

end YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload
