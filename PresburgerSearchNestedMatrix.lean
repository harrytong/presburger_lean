module

public import PresburgerSearchMatrixBinder

/-! Two input-selected quantifiers around an interpreted Boolean matrix. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix

/-- The arithmetic accumulator begins at c. The Boolean stack starts one
cell to the right of the marked separator. -/
structure MatrixArea (w : TapeMachine.Word) (m : Memory) (c bits s cap d : Nat) : Prop where
  apart : marker 3 c (bits+w.length+1)+w.length+1 < s
  space : s+1+3*d+1 ≤ cap
  zeros : SearchCounter.Field m (c+1) (List.replicate (bits+w.length+1) false)
  tag : m s=some true
  free : ∀ i, c+(bits+w.length+1) < i → i ≤ s+1+3*d → i ≠ s → m i=none

theorem area_agree {w : TapeMachine.Word} {base m : Memory} {c bits s cap d : Nat}
    (area : MatrixArea w base c bits s cap d) (same : ∀ i, c ≤ i → m i=base i) :
    MatrixArea w m c bits s cap d := by
  have low := marker_lower 3 c (bits+w.length+1)
  have sep := area.apart
  exact ⟨area.apart,area.space,
    SearchCounter.field_agree base m _ (c+1) (fun i hi => same i (by omega)) area.zeros,
    (same s (by omega)).trans area.tag,
    fun i lo hi ne => (same i (by omega)).trans (area.free i lo hi ne)⟩

/-- Body contract of the innermost counter, including the binder's polarity. -/
theorem matrix_spec (w : TapeMachine.Word) (base : Memory) (g k pos bits s cap : Nat)
    (older : List (List Bool)) (t : Tree (older.length+1)) (want : Bool)
    (parents : OlderAt base g older) (parentWidths : ∀ i : Fin older.length, (bitsAt older i.val).length ≤ bits)
    (size : k ≤ bits) (seen : TapeMachine.scanInput w pos=.token (binderToken want))
    (fit : pos+1 ≤ w.length+1) (rr : Reads w (pos+1) (tokens t))
    (area : MatrixArea w base (g+1+k) bits s cap (depth t)) :
    BodySpec (normalize body) w (fun v => norm want (value (push v (envOf older)) t)) base g k pos cap := by
  let c := g+1+k
  let width := bits+w.length+1
  let last := s+1+3*depth t
  let test := fun v => value (push v (envOf older)) t
  have startFit : pos ≤ w.length+1 := by omega
  obtain ⟨apart,space,zeros,tag,free⟩ := area
  change marker 3 c width+w.length+1 < s at apart
  change last+1 ≤ cap at space
  change ∀ i, c+width < i → i ≤ last → i ≠ s → base i=none at free
  change SearchCounter.Field base (c+1) (List.replicate width false) at zeros
  have low := marker_lower 3 c width
  intro bs m clock peak len ext guardCell field room bound
  have layout := candidate_layout older bs parents ext guardCell field
  have widths : ∀ i : Fin (older.length+1), (bitsAt (bs::older) i.val).length ≤ bits := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change bs.length ≤ bits; omega
    · exact parentWidths j
  have same (i : Nat) (hi : c ≤ i) : m i=base i := ext i (Or.inr hi)
  have z' := SearchCounter.field_agree base m (List.replicate width false) (c+1)
    (fun i hi => same i (by omega)) zeros
  have call := body_call layout w t want pos bits s cap seen fit rr widths
  dsimp only at call
  rw [len] at call
  have clean := call apart space z' ((same s (by omega)).trans tag)
    (fun i lo hi ne => (same i (by change g+1+k+width < i at lo; change g+1+k ≤ i; omega)).trans (free i lo hi ne))
  obtain ⟨n,h,_,hi,out⟩ := normalize_call body w cap pos g m (test (SearchCounter.number bs)) want startFit seen clean clock peak room bound
  have grow := WordAdder.OperandStage.EqualityReader.peak_monotone (normalize body) w n (beginAt (normalize body) pos g clock peak m)
  change travelRun (normalize body) w n (beginAt (normalize body) pos g clock peak m)=_ at out
  rw [out] at grow
  exact ⟨n,h,grow,hi,out⟩

def dynamic (p : TapeMachine.Program) := normalize (binder (normalize p) true)

/-- The same finite control implements both polarities, read at the token. -/
theorem dynamic_run (p : TapeMachine.Program) (w : TapeMachine.Word) (test : Nat → Bool)
    (base : Memory) (g k pos tm pk cap : Nat) (want : Bool)
    (seen : TapeMachine.scanInput w pos=.token (binderToken want))
    (startFit : pos ≤ w.length+1) (small : g+k+2 ≤ cap)
    (spec : BodySpec (normalize p) w (fun x => norm want (test x)) base g k pos cap)
    (gate : base g=none) (zero : SearchCounter.Field base (g+1) (List.replicate k false))
    (home : g+1 ≤ pk) (old : pk ≤ cap) :
    ∃ ticks high u, high ≤ cap ∧ Outside u base g k ∧
      travelRun (dynamic p) w ticks (beginAt (dynamic p) pos g tm pk base)=
        atCell (.inr (quantify want k test)) pos g (tm+ticks) high u := by
  let loop := binder (normalize p) true
  obtain ⟨n,h,u,b,hi,ext,out,found⟩ := from_zero (normalize p) true w _ base g k pos tm pk cap startFit small spec gate zero home old
  have lifted := mapped_run loop (normalize loop) (writerState 2)
    (fun a => .inl (simState loop.states (if a then (1 : Fin 2) else 0)))
    (fun r sym v => by simp only [normalize,writerState,dite_eq_left r.isLt]) w n (beginAt loop pos g tm pk base)
    startFit home (congrArg TapeMachine.Config.clock out)
  change travelRun loop w n (beginAt loop pos g tm pk base)=_ at out
  rw [out] at lifted
  let r := simState loop.states (if b then (1 : Fin 2) else 0)
  have far : ¬ r.val < loop.states := by change ¬ loop.states+_ < loop.states; omega
  have bitEq : decide (r.val=loop.states+1)=b := by cases b <;> simp [r,simState]
  have stop : TapeMachine.tick (normalize loop) w (atCell (.inl r) pos g (tm+n) h u)=
      atCell (.inr (norm want b)) pos g (tm+n+1) h u := by
    change TapeMachine.perform w _ ((normalize loop).transition r (TapeMachine.scanInput w pos) (u g))=_
    simp only [normalize,dite_eq_right far,bitEq,seen]
    cases want <;> cases b <;> rfl
  have answer : norm want b=quantify want k test := by
    have result := scan_verdict true b (fun x => norm want (test x)) k found
    cases want with
    | true => exact result
    | false => exact congrArg Bool.not result
  refine ⟨n+1,h,u,hi,ext,?_⟩
  rw [← answer]
  change travelRun (normalize loop) w (n+1) (beginAt (normalize loop) pos g tm pk base)=_
  have first : travelRun (normalize loop) w n (beginAt (normalize loop) pos g tm pk base)=
      atCell (.inl r) pos g (tm+n) h u := lifted
  exact (travel_add (normalize loop) w n 1 (beginAt (normalize loop) pos g tm pk base)).trans
    ((congrArg (TapeMachine.tick (normalize loop) w) first).trans stop)

/-- Search at the second token and clean the child field while the outer
assignment is still live. The rewind starts at the child token. -/
def innerService := normalize (childService (normalize body) true)
def outerBody := sequence advance (keep innerService rewind)
def pairMachine := dynamic outerBody

theorem restored_child (w : TapeMachine.Word) (m : Memory) (g k pos cap : Nat)
    (bs : List Bool) (test : Nat → Bool) (inner : Bool)
    (seen : TapeMachine.scanInput w pos=.token (binderToken inner)) (fit : pos ≤ w.length+1)
    (guardCell : m g=none) (field : SearchCounter.Field m (g+1) bs)
    (space : g+bs.length+1+k+2 ≤ cap)
    (zeros : SearchCounter.Field m (g+bs.length+1+1) (List.replicate k false))
    (spec : BodySpec (normalize body) w (fun y => norm inner (test y)) m (g+bs.length+1) k pos cap) :
    Call innerService w cap g m pos pos (quantify inner k test) := by
  let raw := childService (normalize body) true
  let pred := fun y => norm inner (test y)
  have run : Call raw w cap g m pos pos (quantify true k pred) := by
    intro tm pk room old
    have endCell := field_end m (g+1) bs field
    obtain ⟨n,h,mon,hi,doneRun⟩ := child_call (normalize body) true w pred m g k pos tm pk cap bs
      fit guardCell field room old space (by simpa only [show g+bs.length+1=g+1+bs.length by omega] using endCell) zeros spec
    exact ⟨n,h,room.trans mon,hi,doneRun⟩
  have decoded := normalize_call raw w cap pos g m (quantify true k pred) inner fit seen run
  have answer : norm inner (quantify true k pred)=quantify inner k test := by
    cases inner <;> rfl
  rw [answer] at decoded
  exact decoded

theorem at_parent (w : TapeMachine.Word) (m : Memory) (g pos cap : Nat) (outer ans : Bool)
    (seen : TapeMachine.scanInput w pos=.token (binderToken outer)) (fit : pos+1 ≤ w.length+1)
    (child : Call innerService w cap g m (pos+1) (pos+1) ans) :
    Call outerBody w cap g m pos pos ans := by
  have home : pos ≤ w.length+1 := by omega
  have front : Segment advance w cap pos g m (pos+1) g m :=
    scan_segment (Through.last (stop:=fun _ => true) (binderToken outer) rfl) w cap pos g m ⟨seen,fit,trivial⟩
  have back : Segment rewind w cap (pos+1) g m pos g m :=
    rewind_segment w [] pos g cap m outer seen fit trivial (by intro a ha; cases ha)
  exact start_then home front (hold_then (p:=innerService) fit fit
    (show Route innerService w cap (.inl innerService.start) (pos+1) g m (.inr ans) (pos+1) g m from child) back)

def pairValue {n : Nat} (env : Env n) (t : Tree ((n+1)+1)) (outer inner : Bool) (h k : Nat) :=
  quantify outer h (fun x => quantify inner k (fun y => value (push y (push x env)) t))

/-- Consecutive input quantifiers, including alternation and references to older
assignments. Both counters start at zero. Only the outer candidate may survive. -/
theorem encoded_pair (w : TapeMachine.Word) (base : Memory) (g h k pos bits s tm pk cap : Nat)
    (older : List (List Bool)) (t : Tree ((older.length+1)+1)) (outer inner : Bool)
    (parents : OlderAt base g older)
    (parentWidths : ∀ i : Fin older.length, (bitsAt older i.val).length ≤ bits)
    (hSize : h ≤ bits) (kSize : k ≤ bits)
    (rr : Reads w pos (binderToken outer :: binderToken inner :: tokens t))
    (gate : base g=none) (zero : SearchCounter.Field base (g+1) (List.replicate h false))
    (childZero : SearchCounter.Field base (g+h+1+1) (List.replicate k false))
    (area : MatrixArea w base (g+h+1+1+k) bits s cap (depth t))
    (home : g+1 ≤ pk) (old : pk ≤ cap) :
    ∃ ticks high u, high ≤ cap ∧ Outside u base g h ∧
      travelRun pairMachine w ticks (beginAt pairMachine pos g tm pk base)=
        atCell (.inr (pairValue (envOf older) t outer inner h k)) pos g (tm+ticks) high u := by
  obtain ⟨outerToken,fit,innerToken,fit2,matrixRead⟩ := rr
  let test := fun x => quantify inner k (fun y => value (push y (push x (envOf older))) t)
  let c := g+h+1+1+k
  have low := marker_lower 3 c (bits+w.length+1)
  have apart := area.apart
  change marker 3 c (bits+w.length+1)+w.length+1 < s at apart
  have bound := area.space
  have croom : c+1 ≤ cap := by omega
  have workspace : g+h+1+k+2 ≤ cap := by dsimp only [c] at croom; omega
  have startFit : pos ≤ w.length+1 := by omega
  refine dynamic_run outerBody w test base g h pos tm pk cap outer outerToken startFit (by omega) ?_ gate zero home old
  intro bs m clock peak len ext guardCell field room limit
  have layout := candidate_layout older bs parents ext guardCell field
  have atChild : OlderAt m (g+h+1) (bs::older) :=
    ⟨g,layout,by rw [len]⟩
  have widths : ∀ i : Fin (bs::older).length, (bitsAt (bs::older) i.val).length ≤ bits := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change bs.length ≤ bits; omega
    · exact parentWidths j
  have childArea := area_agree (m:=m) area (fun i hi => ext i (Or.inr (by omega)))
  have childSpec := matrix_spec w m (g+h+1) k (pos+1) bits s cap (bs::older) t inner atChild widths
    kSize innerToken fit2 matrixRead childArea
  rw [env_cons] at childSpec
  have childField := SearchCounter.field_agree base m (List.replicate k false) (g+h+1+1)
    (fun i hi => ext i (Or.inr (by omega))) childZero
  have run := restored_child w m g k (pos+1) cap bs
    (fun y => value (push y (push (SearchCounter.number bs) (envOf older))) t) inner
    innerToken fit guardCell field (by simpa only [len] using workspace)
    (by simpa only [len] using childField) (by simpa only [len] using childSpec)
  have returned := at_parent w m g pos cap outer (test (SearchCounter.number bs)) outerToken fit run
  obtain ⟨n,hp,_,hi,out⟩ := normalize_call outerBody w cap pos g m (test (SearchCounter.number bs)) outer
    startFit outerToken returned clock peak room limit
  have grow := WordAdder.OperandStage.EqualityReader.peak_monotone (normalize outerBody) w n
    (beginAt (normalize outerBody) pos g clock peak m)
  change travelRun (normalize outerBody) w n (beginAt (normalize outerBody) pos g clock peak m)=_ at out
  rw [out] at grow
  exact ⟨n,hp,grow,hi,out⟩

def bindSyntax {n : Nat} (want : Bool) (b : Original.Syntax (n+1)) : Original.Syntax n :=
  if want then .ex b else .all b

theorem width_step {n : Nat} (env : Env n) (b : Original.Syntax (n+1)) (want : Bool) (L d : Nat) :
    WitnessSearch.evaluate (WitnessProjection.Boundary.Growth.WitnessBits.key L)
      (bindSyntax want b) env (SearchCounter.ceiling L d) =
    quantify want (SearchCounter.depthWidth L (d+1)) (fun x =>
      WitnessSearch.evaluate (WitnessProjection.Boundary.Growth.WitnessBits.key L) b
        (push x env) (SearchCounter.ceiling L (d+1))) := by
  cases want <;> simp only [bindSyntax,Bool.false_eq_true,ite_false,ite_true,WitnessSearch.evaluate,
    SearchCounter.next_ceiling,quantify] <;> rfl

theorem pair_witness_value {n : Nat} (env : Env n) (t : Tree ((n+1)+1)) (outer inner : Bool) (L d : Nat) :
    WitnessSearch.evaluate (WitnessProjection.Boundary.Growth.WitnessBits.key L)
      (bindSyntax outer (bindSyntax inner (original t))) env (SearchCounter.ceiling L d) =
    pairValue env t outer inner (SearchCounter.depthWidth L (d+1)) (SearchCounter.depthWidth L (d+1+1)) := by
  rw [width_step]
  simp only [width_step,matrix_value,pairValue]

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix
