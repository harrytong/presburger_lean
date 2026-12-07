module

public import PsAddressReadout

/-! Reference operations in the list-based expansion builder. A read inspects
one input stack slot, a push constructs one output stack slot, and a link is
one child-address field in a new heap cell. The unexamined stack tail is shared.
Term payloads at equality leaves are outside this reference count. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.ReferenceCosts

structure Counts where
  reads : ℕ
  pushes : ℕ
  links : ℕ

def appendCounts (a b : Counts) : Counts :=
  ⟨a.reads + b.reads, a.pushes + b.pushes, a.links + b.links⟩

/-- Charges follow the patterns and constructors of buildOp, including the
four explicit pushes that implement copyPair. -/
def operation : {g j : List ℕ} → Op g j → Counts
  | _, _, .atom _ _ => ⟨0, 1, 0⟩
  | _, _, .neg => ⟨1, 1, 1⟩
  | _, _, .all => ⟨1, 1, 1⟩
  | _, _, .imp => ⟨2, 1, 2⟩
  | _, _, .swap => ⟨2, 2, 0⟩
  | _, _, .copyPair => ⟨2, 4, 0⟩
  | _, _, .rotate => ⟨3, 3, 0⟩

def count : {g j : List ℕ} → Program g j → Counts
  | _, _, .one op => operation op
  | _, _, .seq a b => appendCounts (count a) (count b)

def metered : {g j : List ℕ} → Program g j → Heap → Refs g → (Heap × Refs j) × Counts
  | _, _, .one op, h, r => (buildOp op h r, operation op)
  | _, _, .seq a b, h, r =>
    let u := metered a h r
    let v := metered b u.1.1 u.1.2
    (v.1, appendCounts u.2 v.2)

theorem metered_exact {g j : List ℕ} (p : Program g j) :
    ∀ h r, metered p h r = (build p h r, count p) := by
  induction p with
  | one op => intros; rfl
  | seq a b ia ib => intro h r; simp only [metered, ia, ib, build, count]

def childFields : Cell → ℕ
  | .atom _ _ => 0
  | .neg _ => 1
  | .all _ => 1
  | .imp _ _ => 2

def heapLinks : Heap → ℕ
  | [] => 0
  | c :: h => childFields c + heapLinks h

theorem operation_links : ∀ {g j : List ℕ} (op : Op g j) (h : Heap) (r : Refs g),
    heapLinks (buildOp op h r).1 = (operation op).links + heapLinks h
  | _, _, .atom _ _, _, _ => rfl
  | _, _, .neg, _, .push _ _ => rfl
  | _, _, .all, _, .push _ _ => rfl
  | _, _, .imp, _, .push _ (.push _ _) => rfl
  | _, _, .swap, h, .push _ (.push _ _) => by simp [buildOp, operation]
  | _, _, .copyPair, h, .push _ (.push _ _) => by simp [buildOp, operation]
  | _, _, .rotate, h, .push _ (.push _ (.push _ _)) => by simp [buildOp, operation]

theorem build_links {g j : List ℕ} (p : Program g j) :
    ∀ h r, heapLinks (build p h r).1 = (count p).links + heapLinks h := by
  induction p with
  | one op => exact operation_links op
  | seq a b ia ib =>
    intro h r
    simp only [build, ib, ia, count, appendCounts]
    omega

theorem stack_balance {g j : List ℕ} (p : Program g j) :
    g.length + (count p).pushes = j.length + (count p).reads := by
  induction p with
  | one op => cases op <;> simp only [count, operation, List.length_cons]
  | seq a b ia ib => simp only [count, appendCounts]; omega

theorem program_bounds {g j : List ℕ} (p : Program g j) :
    (count p).reads ≤ 3 * instructions p ∧ (count p).links ≤ 2 * emitted p := by
  induction p with
  | one op => cases op <;> simp only [count, operation, instructions, emitted, opNodes] <;> decide
  | seq a b ia ib =>
    rcases ia with ⟨ha, ea⟩
    rcases ib with ⟨hb, eb⟩
    simp only [count, appendCounts, instructions, emitted]
    constructor <;> omega

def profile {n : ℕ} (A : Original.Syntax n) : Counts := count (compile A [])

theorem fresh_balance {n : ℕ} (A : Original.Syntax n) :
    (profile A).pushes = (profile A).reads + 1 := by
  have h := stack_balance (compile A [])
  change 0 + (profile A).pushes = 1 + (profile A).reads at h
  omega

theorem fresh_links {n : ℕ} (A : Original.Syntax n) :
    heapLinks (graph A).1 = (profile A).links := by
  simpa only [graph, profile, heapLinks, Nat.add_zero] using build_links (compile A []) [] .nil

theorem token_limits {n : ℕ} (A : Original.Syntax n) :
    (profile A).reads ≤ 24 * (Encoding.encodeFormula A).length ∧
    (profile A).pushes ≤ 24 * (Encoding.encodeFormula A).length + 1 ∧
    (profile A).links ≤ 10 * (Encoding.encodeFormula A).length := by
  obtain ⟨hr, hl⟩ := program_bounds (compile A [])
  obtain ⟨he, hi⟩ := token_bounds A []
  have hp := fresh_balance A
  unfold profile at hp ⊢
  exact ⟨by omega, by omega, by omega⟩

theorem readout_output {g j : List ℕ} (p : Program g j) (t : HeapCosts.AddressBits.Tape)
    (h : Heap) (r : Refs g) (ht : SearchCosts.value t = h.length) :
    (HeapCosts.AddressBits.Readout.observed p t h r).1.output = (metered p h r).1 := by
  rw [HeapCosts.AddressBits.Readout.observed_agrees, metered_exact]
  exact (HeapCosts.AddressBits.run_spec p t h r ht).1

theorem nested_counts (n k : ℕ) : ∀ g,
    count (compile (ComparisonCosts.nested n k) g) = ⟨15*k, 15*k+1, 8*k⟩ := by
  induction k with
  | zero => intro g; rfl
  | succ k ih =>
    intro g
    simp only [ComparisonCosts.nested, ComparisonCosts.base, compile, joinBlock, count, ih,
      operation, appendCounts]
    congr 1

theorem target_counts (n k : ℕ) :
    profile (ComparisonCosts.target n k) = ⟨15*k+4, 15*k+5, 8*k+4⟩ := by
  simp only [profile, ComparisonCosts.target, ComparisonCosts.base, compile, joinBlock, count,
    nested_counts, operation, appendCounts]
  congr 1 <;> omega

/-- Unit-weight sum of structural events for one fresh K-target graph. -/
theorem target_combined (n k : ℕ) :
    let A := ComparisonCosts.target n k
    HeapCosts.AddressBits.Readout.reads A + (HeapCosts.AddressBits.fresh A).visits +
      (profile A).reads + (profile A).pushes + heapLinks (graph A).1 +
      2^(HeapCosts.AddressBits.Readout.width A) + SearchCosts.ones (HeapCosts.AddressBits.fresh A).bits =
      (6*k+5) * HeapCosts.AddressBits.Readout.width A + 50*k+24 := by
  dsimp only
  have h := HeapCosts.AddressBits.Readout.fresh_reads_and_writes (ComparisonCosts.target n k)
  rw [(target_profile n k).1] at h
  rw [fresh_links, target_counts]
  dsimp only
  omega

end YuTong.Presburger.PsCertificates.ExpansionCosts.ReferenceCosts
