module

public import PsExpansionCosts

/-! Heap address generation for the scope-indexed expansion machine.
The scan meter counts one visit for each existing cons cell when assigning
an address. The alternative builder threads the next unused address. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.HeapCosts

def stepAt (next : ℕ) : {g j : List ℕ} → Op g j → Heap → Refs g → Heap × Refs j
  | _,_,.atom a b,h,r => (.atom a b :: h,.push next r)
  | _,_,.neg,h,.push i r => (.neg i :: h,.push next r)
  | _,_,.imp,h,.push j (.push i r) => (.imp i j :: h,.push next r)
  | _,_,.all,h,.push i r => (.all i :: h,.push next r)
  | _,_,.swap,h,.push j (.push i r) => (h,.push i (.push j r))
  | _,_,.copyPair,h,.push j (.push i r) => (h,.push i (.push j (.push j (.push i r))))
  | _,_,.rotate,h,.push i (.push j (.push k r)) => (h,.push j (.push k (.push i r)))

/-- Result and number of inspected cons cells of a structural list-length scan. -/
def lengthScan : Heap → ℕ × ℕ
  | [] => (0,0)
  | _::h => let v := lengthScan h; (v.1+1,v.2+1)

theorem lengthScan_eq (h : Heap) : lengthScan h = (h.length,h.length) := by
  induction h with
  | nil => rfl
  | cons c h ih => simp only [lengthScan, ih, List.length_cons]

def meteredOp {g j : List ℕ} (op : Op g j) (h : Heap) (r : Refs g) : ℕ × (Heap × Refs j) :=
  if opNodes op = 0 then (0,stepAt 0 op h r)
  else let v := lengthScan h; (v.2,stepAt v.1 op h r)

theorem op_spec : ∀ {g j : List ℕ} (op : Op g j) (h : Heap) (r : Refs g),
    stepAt h.length op h r = buildOp op h r ∧
    (buildOp op h r).1.length = h.length + opNodes op ∧
    meteredOp op h r = (h.length * opNodes op,buildOp op h r)
  | _,_,.atom a b,h,r => by simp [meteredOp, opNodes, lengthScan_eq, stepAt, buildOp]
  | _,_,.neg,h,.push i r => by simp [meteredOp, opNodes, lengthScan_eq, stepAt, buildOp]
  | _,_,.imp,h,.push j (.push i r) => by simp [meteredOp, opNodes, lengthScan_eq, stepAt, buildOp]
  | _,_,.all,h,.push i r => by simp [meteredOp, opNodes, lengthScan_eq, stepAt, buildOp]
  | _,_,.swap,h,.push j (.push i r) => by simp [meteredOp, opNodes, stepAt, buildOp]
  | _,_,.copyPair,h,.push j (.push i r) => by simp [meteredOp, opNodes, stepAt, buildOp]
  | _,_,.rotate,h,.push i (.push j (.push k r)) => by simp [meteredOp, opNodes, stepAt, buildOp]

theorem build_length {g j : List ℕ} (p : Program g j) :
    ∀ (h : Heap) (r : Refs g), (build p h r).1.length = h.length + emitted p := by
  induction p with
  | one op => intro h r; exact (op_spec op h r).2.1
  | seq a b ia ib =>
    intro h r
    simp only [build, emitted, ib, ia, Nat.add_assoc]

def cached : {g j : List ℕ} → Program g j → ℕ → Heap → Refs g → ℕ × (Heap × Refs j)
  | _,_,.one op,next,h,r => (next + opNodes op,stepAt next op h r)
  | _,_,.seq a b,next,h,r =>
    let v := cached a next h r
    cached b v.1 v.2.1 v.2.2

theorem cached_eq {g j : List ℕ} (p : Program g j) :
    ∀ (h : Heap) (r : Refs g),
      cached p h.length h r = ((build p h r).1.length,build p h r) := by
  induction p with
  | one op =>
    intro h r
    simp only [cached, build, (op_spec op h r).1, (op_spec op h r).2.1]
  | seq a b ia ib => intro h r; simp only [cached, ia, ib, build]

theorem cached_final_address {g j : List ℕ} (p : Program g j) (h : Heap) (r : Refs g) :
    (cached p h.length h r).1 = h.length + emitted p := by
  rw [cached_eq, build_length]

def metered : {g j : List ℕ} → Program g j → Heap → Refs g → ℕ × (Heap × Refs j)
  | _,_,.one op,h,r => meteredOp op h r
  | _,_,.seq a b,h,r =>
    let u := metered a h r
    let v := metered b u.2.1 u.2.2
    (u.1+v.1,v.2)

def triangle : ℕ → ℕ
  | 0 => 0
  | k+1 => triangle k+k

theorem triangle_add (a b : ℕ) :
    triangle (a+b) = triangle a + triangle b + a*b := by
  induction b with
  | zero => simp [triangle]
  | succ b ih =>
    change triangle (a + b) + (a + b) = triangle a + (triangle b + b) + a * (b + 1)
    rw [ih]
    ring

theorem triangle_op {g j : List ℕ} (op : Op g j) : triangle (opNodes op) = 0 := by
  cases op <;> rfl

theorem metered_exact {g j : List ℕ} (p : Program g j) :
    ∀ (h : Heap) (r : Refs g),
      metered p h r = (h.length * emitted p + triangle (emitted p),build p h r) := by
  induction p with
  | one op =>
    intro h r
    simpa only [metered, build, emitted, triangle_op, Nat.add_zero] using (op_spec op h r).2.2
  | seq a b ia ib =>
    intro h r
    simp only [metered, ia, ib, build_length, emitted, triangle_add, build]
    congr 1
    ring

def cachedGraph {n : ℕ} (A : Original.Syntax n) : Heap × ℕ :=
  let v := (cached (compile A []) 0 [] .nil).2
  (v.1,rootIndex v.2)

theorem cachedGraph_eq {n : ℕ} (A : Original.Syntax n) : cachedGraph A = graph A := by
  have h := cached_eq (compile A []) [] .nil
  change cached (compile A []) 0 [] .nil = _ at h
  simp only [cachedGraph, h, graph]

theorem cached_denotes {n : ℕ} (A : Original.Syntax n) :
    Denotes (cachedGraph A).1 (cachedGraph A).2 (PsCalculus.expand A) := by
  rw [cachedGraph_eq]
  exact (graph_spec A).1

def addressVisits {n : ℕ} (A : Original.Syntax n) : ℕ :=
  (metered (compile A []) [] .nil).1

theorem visits_eq {n : ℕ} (A : Original.Syntax n) :
    addressVisits A = triangle (graph A).1.length := by
  simp only [addressVisits, metered_exact, List.length_nil, Nat.zero_mul, Nat.zero_add, (graph_spec A).2]

theorem triangle_double (k : ℕ) : 2 * triangle k + k = k*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [triangle]
    nlinarith only [ih]

theorem token_bound {n : ℕ} (A : Original.Syntax n) :
    2 * addressVisits A + (graph A).1.length ≤ (5*(Encoding.encodeFormula A).length)^2 := by
  rw [visits_eq, triangle_double, pow_two]
  exact Nat.mul_le_mul (graph_linear A).2 (graph_linear A).2

theorem target_visits (n k : ℕ) :
    addressVisits (ComparisonCosts.target n k) = 18*k*k + 27*k + 10 := by
  rw [visits_eq, (target_profile n k).1]
  have h := triangle_double (6*k+5)
  nlinarith only [h]

/-- Two fresh builds, one for the logical K leaf and one for its target. -/
theorem witness_pair_visits (n k : ℕ) :
    addressVisits (schemeInput (.k (ComparisonCosts.base n) (ComparisonCosts.nested n k))) +
      addressVisits (ComparisonCosts.target n k) = 36*k*k + 54*k + 20 := by
  change addressVisits (ComparisonCosts.target n k) + addressVisits (ComparisonCosts.target n k) = _
  rw [target_visits]
  ring

end YuTong.Presburger.PsCertificates.ExpansionCosts.HeapCosts
