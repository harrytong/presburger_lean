module

public import PsGraphPolynomialBounds

/-! Exact key comparisons for chains of universal generalizations. Heaps store
the newest address first. At two binder cells the left predecessor is at the
head of its table, while the right predecessor can lie deep in the row. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.KeyLowerBound

def ladder {m : ℕ} (s t : Term m) : ℕ → Heap
  | 0 => [.atom s t]
  | k+1 => .all k :: ladder s t k

theorem ladder_length {m : ℕ} (s t : Term m) (k : ℕ) :
    (ladder s t k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [ladder, List.length_cons, ih]

theorem row_distance (f : Cell → Bool) (h : Heap) (j : ℕ) (hj : j < h.length) :
    GraphComparison.keyChecks j (GraphComparison.makeRow f h).2 + j = h.length := by
  induction h with
  | nil => cases hj
  | cons c cs ih =>
    by_cases he : j = cs.length
    · subst j
      simp [GraphComparison.makeRow, GraphComparison.row_address, GraphComparison.keyChecks, Nat.add_comm]
    · have ht : j < cs.length := by simp only [List.length_cons] at hj; omega
      have hh := ih ht
      simp only [GraphComparison.makeRow, GraphComparison.row_address, GraphComparison.keyChecks, ite_eq_right he, List.length_cons]
      omega

theorem head_access (right : Heap) (c : Cell) (cs : Heap) (j : ℕ) (hj : j < right.length) :
    GraphComparison.accessChecks (GraphComparison.buildTable right (c::cs)).2 cs.length j + j = right.length+1 := by
  let f := GraphComparison.cellTest (GraphComparison.entry (GraphComparison.buildTable right cs).2) c
  have hrow := row_distance f right j hj
  have he : GraphComparison.accessChecks (GraphComparison.buildTable right (c::cs)).2 cs.length j =
      1 + GraphComparison.keyChecks j (GraphComparison.makeRow f right).2 := by
    simp [GraphComparison.accessChecks, GraphComparison.buildTable, (GraphComparison.table_size cs right).1, GraphComparison.keyChecks, GraphComparison.fetch, f]
  rw [he]
  omega

theorem ladder_access {m : ℕ} (s t : Term m) (right : Heap) (i j : ℕ) (hj : j < right.length) :
    GraphComparison.accessChecks (GraphComparison.buildTable right (ladder s t i)).2 i j + j = right.length+1 := by
  cases i with
  | zero => exact head_access right (.atom s t) [] j hj
  | succ i =>
    simpa only [ladder_length, ladder] using head_access right (.all i) (ladder s t i) j hj

theorem atom_row {m n : ℕ} (s t : Term m) (u v : Term n) (tab : GraphComparison.Table) (k : ℕ) :
    GraphComparison.rowChecks tab (.atom s t) (ladder u v k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [ladder, GraphComparison.rowChecks, GraphComparison.tested, Nat.zero_add] using ih

/-- Summing the first k predecessor-column searches in one fixed table. -/
theorem binder_row {n : ℕ} (u v : Term n) (tab : GraphComparison.Table) (i C k : ℕ)
    (hits : ∀ j < k, GraphComparison.accessChecks tab i j + j = C) :
    2 * GraphComparison.rowChecks tab (.all i) (ladder u v k) + k*k = k*(2*C+1) := by
  induction k with
  | zero => simp [ladder, GraphComparison.rowChecks, GraphComparison.tested]
  | succ k ih =>
    have hprev := ih (fun j hj => hits j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    have hlast := hits k (Nat.lt_succ_self k)
    change 2*(GraphComparison.accessChecks tab i k + GraphComparison.rowChecks tab (.all i) (ladder u v k)) +
      (k+1)*(k+1) = (k+1)*(2*C+1)
    nlinarith only [hprev, hlast]

theorem full_binder_row {m n : ℕ} (s t : Term m) (u v : Term n) (i k : ℕ) :
    let tab := (GraphComparison.buildTable (ladder u v k) (ladder s t i)).2
    2 * GraphComparison.rowChecks tab (.all i) (ladder u v k) = k*(k+5) := by
  dsimp only
  let right := ladder u v k
  let tab := (GraphComparison.buildTable right (ladder s t i)).2
  have h : ∀ j < k, GraphComparison.accessChecks tab i j + j = k+2 := by
    intro j hj
    have hlen : right.length = k+1 := ladder_length u v k
    have hkey := ladder_access s t right i j (by omega)
    change GraphComparison.accessChecks tab i j + j = right.length+1 at hkey
    omega
  have hr := binder_row u v tab i (k+2) k h
  change 2 * GraphComparison.rowChecks tab (.all i) (ladder u v k) = _
  nlinarith only [hr]

theorem table_exact {m n : ℕ} (s t : Term m) (u v : Term n) (d e : ℕ) :
    2 * GraphComparison.tableChecks (ladder u v e) (ladder s t d) = d*(e*(e+5)) := by
  induction d with
  | zero => simp only [ladder, GraphComparison.tableChecks, atom_row, Nat.zero_add, Nat.mul_zero, Nat.zero_mul]
  | succ d ih =>
    have hr := full_binder_row s t u v d e
    change 2*(GraphComparison.tableChecks (ladder u v e) (ladder s t d) +
      GraphComparison.rowChecks (GraphComparison.buildTable (ladder u v e) (ladder s t d)).2 (.all d) (ladder u v e)) = _
    rw [Nat.mul_add, ih, hr, Nat.succ_mul]

theorem root_exact {m n : ℕ} (s t : Term m) (u v : Term n) (d e : ℕ) :
    GraphComparison.accessChecks (GraphComparison.buildTable (ladder u v e) (ladder s t d)).2 d e = 2 := by
  have hh := ladder_access s t (ladder u v e) d e (by rw [ladder_length]; omega)
  rw [ladder_length] at hh
  omega

theorem event_exact {m n : ℕ} (s t : Term m) (u v : Term n) (d e : ℕ) :
    2*keys ((ladder s t d,d), (ladder u v e,e)) = d*(e*(e+5))+4 := by
  change 2*(GraphComparison.tableChecks (ladder u v e) (ladder s t d) +
    GraphComparison.accessChecks (GraphComparison.buildTable (ladder u v e) (ladder s t d)).2 d e) = _
  rw [Nat.mul_add, table_exact, root_exact]

def sentenceAt : (n k : ℕ) → Original.Syntax n
  | _, 0 => schemeInput .equalityReflexivity
  | n, k+1 => .all (sentenceAt (n+1) k)

def certificateAt : (n k : ℕ) → Certificate n
  | _, 0 => .logical .equalityReflexivity
  | n, k+1 => .ug (certificateAt (n+1) k)

theorem graph_all {n : ℕ} (A : Original.Syntax (n+1)) :
    graph (.all A) = generalizeRoot (graph A) := by
  cases hb : build (compile A []) [] .nil with
  | mk h r =>
    cases r with
    | push i tail =>
      cases tail
      simp only [graph, compile, build, hb, buildOp, rootIndex, generalizeRoot]

theorem heap_shape (n k : ℕ) :
    ∃ m, ∃ s t : Term m, graph (sentenceAt n k) = (ladder s t (k+1),k+1) := by
  induction k generalizing n with
  | zero => exact ⟨n+1,.var 0,.var 0,rfl⟩
  | succ k ih =>
    obtain ⟨m,s,t,hh⟩ := ih (n+1)
    refine ⟨m,s,t,?_⟩
    change graph (.all (sentenceAt (n+1) k)) = _
    rw [graph_all, hh]
    change (Cell.all (k+1) :: ladder s t (k+1), (ladder s t (k+1)).length) = _
    rw [ladder_length]; rfl

theorem walk_family (n k : ℕ) :
    walk (certificateAt n k) = (some (graph (sentenceAt n k)), []) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [certificateAt, sentenceAt, walk, ih, Option.map, graph_all]

theorem family_probe (n k : ℕ) :
    let A := sentenceAt n k
    observe n (prepare n (Numeric.formulaCode A)) (Numeric.encode (certificateAt n k)) =
      (true, [(graph A,graph A)]) := by
  dsimp only
  have ok := (GraphComparison.expansion_correct (sentenceAt n k) (sentenceAt n k)).mpr rfl
  change GraphComparison.compareRoots (graph (sentenceAt n k)) (graph (sentenceAt n k)) = true at ok
  simp [observe, prepare, Numeric.formulaDecode_code, Numeric.decode_encode, walk_family, finish, stage, ok]

theorem family_keys (n k : ℕ) :
    let A := sentenceAt n k
    let es := (observe n (prepare n (Numeric.formulaCode A)) (Numeric.encode (certificateAt n k))).2
    2*total keys es = (k+1)*((k+1)*((k+1)+5))+4 := by
  dsimp only
  rw [family_probe]
  obtain ⟨m,s,t,hh⟩ := heap_shape n k
  simp only [hh, total, Nat.add_zero]
  exact event_exact s t s t (k+1) (k+1)

theorem family_entries (n k : ℕ) :
    let A := sentenceAt n k
    total entries (observe n (prepare n (Numeric.formulaCode A))
      (Numeric.encode (certificateAt n k))).2 = (k+2)^2 := by
  dsimp only
  rw [family_probe]
  obtain ⟨m,s,t,hh⟩ := heap_shape n k
  simp only [total, Nat.add_zero, entries_exact, hh, ladder_length, pow_two]

theorem family_sizes (n k : ℕ) :
    (Encoding.encodeFormula (sentenceAt n k)).length = k+6 ∧
    (Numeric.encodeList (certificateAt n k)).length = k+2 := by
  induction k generalizing n with
  | zero =>
    constructor
    · simp [sentenceAt, schemeInput, Encoding.encodeFormula, Encoding.encodeTerm, Encoding.encodeIndex]
    · rfl
  | succ k ih =>
    obtain ⟨hf, hc⟩ := ih (n+1)
    simp only [sentenceAt, certificateAt, Encoding.encodeFormula, Numeric.encodeList,
      List.length_cons, hf, hc]
    exact And.intro True.intro True.intro

theorem body_width (n k : ℕ) :
    bodyMass (@width) (certificateAt n k) = width (sentenceAt n k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change bodyMass (@width) (certificateAt (n+1) k) + 1 = width (sentenceAt (n+1) k) + 1
    rw [ih]

theorem family_mass (n k : ℕ) :
    inputMass (@width) (certificateAt n k) (sentenceAt n k) = 2*(k+2) := by
  obtain ⟨m,s,t,hh⟩ := heap_shape n k
  have hw := graph_width (sentenceAt n k)
  rw [hh] at hw
  change (ladder s t (k+1)).length = width (sentenceAt n k) at hw
  rw [ladder_length] at hw
  change bodyMass (@width) (certificateAt n k) + width (sentenceAt n k) = _
  rw [body_width]
  omega

/-- The polynomial upper bound has the correct cubic order for this lookup implementation. -/
theorem cubic_lower (n k : ℕ) :
    let A := sentenceAt n k
    let S := inputMass (@width) (certificateAt n k) A
    let es := (observe n (prepare n (Numeric.formulaCode A)) (Numeric.encode (certificateAt n k))).2
    S^3 ≤ 16*total keys es := by
  dsimp only
  rw [family_mass]
  have hh := family_keys n k
  dsimp only at hh
  nlinarith only [hh, Nat.zero_le (k*k), Nat.zero_le k]

end YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.KeyLowerBound
