module

public import PresburgerSearchSuffixRow

/-! A reverse pass on the original input. On entry the input head is at the
cut, the work head is at the blank guard, and the suffix slots are present.
The left side of the guard holds the unary subtree balance. The right side
holds dense four-cell slots. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow

def step (q : Fin 23) (s : TapeMachine.InputSymbol) (v : Option Bool) :
    TapeMachine.Action 23 :=
  match q.val with
  | 0 => .move 1 v .left .stay
  | 1 =>
    match s with
    | .token t =>
      match degree t with
      | 0 => .move 2 v .stay .left
      | 2 => .move 3 v .stay .left
      | _ => .move 5 v .stay .stay
    | .leftEnd => .move 5 v .stay .stay
    | _ => .halt false
  | 2 => if v.isSome then .move 2 v .stay .left else .move 4 (some false) .stay .right
  | 3 => if v.isSome then .move 3 v .stay .left else .move 6 v .stay .right
  | 4 => if v.isSome then .move 4 v .stay .right else .move 5 v .stay .stay
  | 5 =>
    match s with
    | .token .ex | .token .all => .move 7 v .stay .left
    | .leftEnd => .move 11 v .stay .right
    | _ => if quota s = 0 then .move 1 v .left .stay else .move 11 v .stay .right
  | 6 => if v.isSome then .move 4 none .stay .right else .move 5 v .stay .stay
  | 7 => .move (if v.isSome then 9 else 8) v .stay .right
  | 8 => .move 10 v .stay .right
  | 9 => .move 11 v .stay .right
  | 10 | 11 =>
    if v.isSome then .move q v .stay .right
    else .move (if s = .leftEnd ∨ quota s = 4 then 16 else 20)
      (some (decide (q.val = 10))) .stay .right
  | 12 =>
    if v.isSome then .move 12 v .stay .left
    else if s = .leftEnd then .move 21 v .stay .left else .move 1 v .left .stay
  | 14 => .move 12 (some false) .stay .left
  | 15 => .move 14 (some false) .stay .right
  | 16 => .move 15 (some false) .stay .right
  | 17 => .move 16 (some false) .stay .right
  | 18 => .move 17 (some false) .stay .right
  | 19 => .move 18 (some false) .stay .right
  | 20 => .move 19 (some false) .stay .right
  | 21 => if v.isSome then .move 21 v .stay .left else .move 22 v .stay .right
  | 22 => if v.isSome then .move 22 none .stay .right else .halt true
  | _ => .halt false

def writer : TapeMachine.Program where
  states := 23
  start := 0
  transition := step

def headers (t : Tok) (k : Nat) : List Bool :=
  match t with
  | .ex | .all => [decide (k = 0), false]
  | .neg => [false]
  | .conj | .disj | .imp | .iff => [false, false]
  | _ => []

theorem header_spec (t : Tok) (k : Nat) : headers t k = (stamp t k).reverse := by
  cases t <;> rfl

def collectReverse : Word → Nat → List Bool → Nat × List Bool
  | [], k, acc => (k, acc)
  | t::ts, k, acc => collectReverse ts (advance t k) (acc ++ headers t k)

theorem collect_join (a b : Word) (k : Nat) (acc : List Bool) :
    collectReverse (a ++ b) k acc =
      let r := collectReverse a k acc
      collectReverse b r.1 r.2 := by
  induction a generalizing k acc with
  | nil => rfl
  | cons t ts ih => exact ih (advance t k) (acc ++ headers t k)

theorem collect_prefix (pre : Word) (k : Nat) (acc : List Bool) :
    collectReverse pre.reverse k acc = (balance pre k, acc ++ earlier pre k) := by
  induction pre with
  | nil => simp [collectReverse,balance,earlier,sweep]
  | cons t ts ih =>
    rw [List.reverse_cons,collect_join,ih]
    simp only [collectReverse,balance,earlier_cons,header_spec,List.append_assoc]

theorem at_cut (pre post : Word) :
    (collectReverse pre.reverse 0 (later post)).2 ++ [false] =
      rowAt (pre ++ post) pre.length := by
  simp only [collect_prefix, row_at_cut, cutRow]

theorem binder_probe (s : TapeMachine.InputSymbol) (k : Nat) :
    step 7 s (if k=0 then none else some false) =
      .move (if k=0 then 8 else 9) (if k=0 then none else some false) .stay .right := by
  cases k <;> rfl

abbrev State := Fin 23
abbrev On (q : State) : Sum State Bool := .inl q
abbrev WalkHere (w : Word) (cap : Nat) := FrameStack.Route writer w cap

theorem walk_one {w : Word} {cap p x y : Nat} (q r : State) (m u : Memory)
    (bit : Option Bool) (dw : TapeMachine.Motion)
    (rule : step q (TapeMachine.scanInput w p) (m x) = .move r bit .stay dw)
    (dst : TapeMachine.shift x dw = y) (fit : p ≤ w.length+1) (space : y+1 ≤ cap)
    (put : SearchCounter.put m x bit = u) :
    WalkHere w cap (On q) p x m (On r) p y u := by
  intro t h room old
  refine ⟨1,max h (y+1),le_max_right _ _,max_le old space,?_⟩
  let start : TapeMachine.Config writer.states := atCell (On q) p x t h m
  have move : travelRun writer w 1 start = TapeMachine.perform w start (.move r bit .stay dw) :=
    congrArg (TapeMachine.perform w start) rule
  refine move.trans ?_
  change atCell (n:=writer.states) (On r) (min p (w.length+1)) (TapeMachine.shift x dw)
      (t+1) (max h (TapeMachine.shift x dw+1)) (SearchCounter.put m x bit) =
    atCell (n:=writer.states) (On r) p y (t+1) (max h (y+1)) u
  rw [min_eq_left fit,dst,put]

/-- The temporary count occupies [lo,g). Header cells beyond the guard
belong to the caller and are carried by base. -/
def counted (base : Memory) (lo g : Nat) : Memory := fun i =>
  if (lo ≤ i) ∧ (i < g) then some false else base i

theorem erase_one (base : Memory) (lo g : Nat) (inside : lo < g) (free : base lo = none) :
    SearchCounter.put (counted base lo g) lo none = counted base (lo+1) g := by
  funext i
  by_cases atCell' : i = lo
  · subst i
    simp only [counted, inside, and_true]
    simp [SearchCounter.put, free]
  · have same : ((lo ≤ i) ∧ (i < g)) ↔ ((lo+1 ≤ i) ∧ (i < g)) := by omega
    simp only [SearchCounter.put,ite_eq_right atCell',counted,propext same]

theorem scan_left {w : Word} {cap : Nat} (p a n : Nat) (m : Memory)
    (fit : p ≤ w.length+1) (space : a+n+1 ≤ cap)
    (full : ∀ i, (a < i) → (i ≤ a+n) → (m i).isSome = true) :
    WalkHere w cap (On 21) p (a+n) m (On 21) p a m := by
  induction n with
  | zero =>
    intro t h low old
    exact ⟨0,h,low,old,rfl⟩
  | succ n ih =>
    have first := walk_one (w:=w) (cap:=cap) (p:=p) (x:=a+(n+1)) (y:=a+n)
      21 21 m m (m (a+(n+1))) .left
      (by change (if (m (a+(n+1))).isSome then _ else _) = _
          rw [full _ (by omega) le_rfl]; rfl)
      (by change a+(n+1)-1 = a+n; omega) fit (by omega) (SearchCounter.put_read _ _)
    exact FrameStack.follow first (ih (by omega) (fun i lo hi => full i lo (by omega)))

theorem clear_count {w : Word} {cap : Nat} (p n : Nat) (base : Memory) :
    ∀ (lo g : Nat), lo+n = g → p ≤ w.length+1 → g+1 ≤ cap →
    (∀ i, (lo ≤ i) → (i ≤ g) → base i = none) →
    WalkHere w cap (On 22) p lo (counted base lo g) (.inr true) p g base := by
  induction n with
  | zero =>
    intro lo g eqn fit space free
    change lo=g at eqn
    subst lo
    have empty : counted base g g = base := by
      funext i
      simp [counted,show ¬((g ≤ i) ∧ (i < g)) by omega]
    rw [empty]
    intro t h low old
    refine ⟨1,h,low,old,?_⟩
    rw [travel_one]
    change TapeMachine.perform w _ (step 22 (TapeMachine.scanInput w p) (base g)) = _
    rw [free g le_rfl le_rfl]; rfl
  | succ n ih =>
    intro lo g eqn fit space free
    have less : lo < g := by omega
    have liveCell : counted base lo g lo = some false := by simp [counted,less]
    have first := walk_one (w:=w) (cap:=cap) (p:=p) (x:=lo) (y:=lo+1) 22 22
      (counted base lo g) (counted base (lo+1) g) none .right
      (by rw [liveCell]; rfl) rfl fit (by omega)
      (erase_one _ _ _ less (free lo le_rfl less.le))
    exact FrameStack.follow first (ih (lo+1) g (by omega) fit space
      (fun i low hi => free i (by omega) hi))

theorem cleanup {w : Word} {cap : Nat} (p a n : Nat) (base : Memory)
    (fit : p ≤ w.length+1) (space : a+n+2 ≤ cap)
    (free : ∀ i, (a ≤ i) → (i ≤ a+n+1) → base i = none) :
    WalkHere w cap (On 21) p (a+n) (counted base (a+1) (a+n+1))
      (.inr true) p (a+n+1) base := by
  let m := counted base (a+1) (a+n+1)
  have walk := scan_left (w:=w) (cap:=cap) p a n m fit (by omega) (by
    intro i lo hi
    have cell : m i = some false := by
      simp [m,counted,show a+1 ≤ i by omega,show i < a+n+1 by omega]
    rw [cell]; rfl)
  have edge : m a = none := by simp [m,counted,free a le_rfl (by omega)]
  have turn := walk_one (w:=w) (cap:=cap) (p:=p) (x:=a) (y:=a+1)
    21 22 m m (m a) .right (by rw [edge]; rfl) rfl fit (by omega) (SearchCounter.put_read _ _)
  exact FrameStack.follow walk (FrameStack.follow turn (clear_count (w:=w) (cap:=cap)
    p n base (a+1) (a+n+1) (by omega) fit space (fun i lo hi => free i (by omega) hi)))

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow
