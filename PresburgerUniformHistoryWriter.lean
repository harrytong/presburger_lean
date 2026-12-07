module

public import PresburgerHistoryPrefixWriter

/-! A single finite-control writer emits the unpadded history reduction at every
input length. A program-selected row first scans the input and generates its work
symbol guard. Only moving actions need a head scan and the three-case tape update. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter

def updatePart (n : Nat) (old v : Option Bool) : Template :=
  binary .conj (symbolPart old) (literalFormula (s:=n+5) (.conj
    (trackDelta (occupied old) (occupied v) (slot 2) (slot 4) (slot 0))
    (trackDelta (payload old) (payload v) (slot 1) (slot 3) (slot 0))))

theorem update_word (k n : Nat) (old v : Option Bool) :
    render (k+2) (updatePart n old v) = Encoding.encodeFormula (guarded k n old v) := by
  change Encoding.Token.conj :: (render (k+2) (symbolPart old) ++ _) = _
  rw [symbol_render k (n+2) old]; rfl

def writePart (n : Nat) (v : Option Bool) : Template :=
  binary .disj (updatePart n none v)
    (binary .disj (updatePart n (some false) v) (updatePart n (some true) v))

theorem write_word (k n : Nat) (v : Option Bool) :
    render (k+2) (writePart n v) = Encoding.encodeFormula (writeFormula k n v) := by
  simp only [writeFormula,Encoding.encodeFormula,← update_word]; rfl

def movePart (n : Nat) (v : Option Bool) (d : TapeMachine.Motion) : Template :=
  binary .conj (writePart (n+1) v) (literalFormula (s:=n+6) (maskFormula d (slot 0) (slot 5)))

def segmentPart (n : Nat) (v : Option Bool) (d : TapeMachine.Motion) : Template :=
  binary .conj (movePart (n+1) v d) (literalFormula (s:=n+7) (Original.less (slot 5) (slot 6)))

theorem move_word (k n : Nat) (v : Option Bool) (d : TapeMachine.Motion) :
    render (k+2) (movePart n v d) = Encoding.encodeFormula (moveFormula k n v d) := by
  simp only [moveFormula,Encoding.encodeFormula,← write_word]; rfl

theorem segment_word (k n : Nat) (v : Option Bool) (d : TapeMachine.Motion) :
    render (k+2) (segmentPart n v d) = Encoding.encodeFormula (segmentFormula k n v d) := by
  simp only [segmentFormula,Encoding.encodeFormula,← move_word]; rfl

def segmentCall (n : Nat) (v : Option Bool) (d : TapeMachine.Motion) : Template :=
  .cat (.fixed (front 14 (Dispatch.PackedTick.segmentAt n 0 v d))) (segmentPart (n+11) v d)

theorem segment_call_word (k n : Nat) (v : Option Bool) (d : TapeMachine.Motion) :
    render (k+2) (segmentCall n v d) = Encoding.encodeFormula (Dispatch.PackedTick.segmentAt n k v d) := by
  change front 14 (Dispatch.PackedTick.segmentAt n 0 v d) ++ render (k+2) (segmentPart (n+11) v d) = _
  rw [segment_word]; exact front_rest 14 (Dispatch.PackedTick.segmentAt n k v d)

def beforePass (a : Table) (tail : Schedule) : Schedule := ⟨a :: tail.passes,tail.last⟩

theorem before_word (a : Table) (tail : Schedule) (w : TapeMachine.Word) :
    words (beforePass a tail).last w (beforePass a tail).passes =
      stream a w ++ words tail.last w tail.passes := rfl

def actionSchedule {q : Nat} (c n : Nat) : TapeMachine.Action q → Schedule → Schedule
  | .halt b, tail =>
    prependPass (Encoding.encodeFormula (Dispatch.PackedTick.actionBody [] 0 n (TapeMachine.Action.halt (q:=q) b))) tail
  | .move s v di dw, tail =>
    beforePass (frame (movePrefix n s.val) [] (headTable di)) (compile (c+2) (segmentCall n v dw) tail)

theorem action_output {q : Nat} (c n : Nat) (act : TapeMachine.Action q) (tail : Schedule) (w : TapeMachine.Word) :
    words (actionSchedule c n act tail).last w (actionSchedule c n act tail).passes =
      Encoding.encodeFormula (Dispatch.PackedTick.actionBody w (w.length+c) n act) ++
        words tail.last w tail.passes := by
  cases act with
  | halt b => exact prepend_word _ w tail
  | move s v di dw =>
    rw [← action_word (q:=q) w (w.length+c) n (.move s v di dw)]
    simp only [actionSchedule,before_word,compile_word,← Nat.add_assoc w.length c 2,
      segment_call_word,actionPass,frame_stream,List.append_nil,List.append_assoc]

/-- One input scan for the guard. Compile its symbol test before the selected action. -/
def guardedRow (p : TapeMachine.Program) (c n : Nat) (r : Dispatch.Key p.states) (tail : Schedule) : Schedule :=
  beforePass (frame ([.disj] ++ guardPrefix (n+6) r) [] (observedTable r.2.1))
    (compile (c+2) (symbolPart r.2.2) (actionSchedule c n (Dispatch.actionAt p r) tail))

theorem guarded_row_output (p : TapeMachine.Program) (c n : Nat) (r : Dispatch.Key p.states)
    (tail : Schedule) (w : TapeMachine.Word) :
    words (guardedRow p c n r tail).last w (guardedRow p c n r tail).passes =
      Encoding.Token.disj :: (Encoding.encodeFormula (row p w (w.length+c) n r) ++
        words tail.last w tail.passes) := by
  simp only [guardedRow,before_word,compile_word,← Nat.add_assoc w.length c 2,
    symbol_render (w.length+c) ((n+6)+2),action_output,← RowWriter.row_word p w (w.length+c) n r,
    rowTables,guardPass,frame_stream,action_word,List.append_nil,List.cons_append,List.nil_append,List.append_assoc]

def alternativesSchedule (p : TapeMachine.Program) (c n : Nat) :
    List (Dispatch.Key p.states) → Schedule → Schedule
  | [],tail => prependPass [.neg,.eq,.zero,.zero] tail
  | r::rs,tail => guardedRow p c n r (alternativesSchedule p c n rs tail)

theorem alternatives_output (p : TapeMachine.Program) (c n : Nat) (rs : List (Dispatch.Key p.states))
    (tail : Schedule) (w : TapeMachine.Word) :
    words (alternativesSchedule p c n rs tail).last w (alternativesSchedule p c n rs tail).passes =
      Encoding.encodeFormula (Dispatch.alternatives (row p w (w.length+c) n) rs) ++
        words tail.last w tail.passes := by
  induction rs with
  | nil => exact prepend_word _ w tail
  | cons r rs ih =>
    simp only [alternativesSchedule,guarded_row_output,ih,Dispatch.alternatives,
      Encoding.encodeFormula,List.cons_append,List.append_assoc]

def uniformTick (p : TapeMachine.Program) (c n : Nat) : Schedule :=
  prependPass (header p n) (alternativesSchedule p c n (Dispatch.keys p.states)
    ⟨[],DispatchWriter.literal (terminalWord p n)⟩)

theorem uniform_tick_output (p : TapeMachine.Program) (c n : Nat) (w : TapeMachine.Word) :
    words (uniformTick p c n).last w (uniformTick p c n).passes =
      Encoding.encodeFormula (Dispatch.PackedTick.formula p w (w.length+c) n) := by
  simp only [uniformTick,prepend_word,alternatives_output,words,literal_stream,header,terminalWord,
    Dispatch.PackedTick.formula,dispatch_rows,Encoding.encodeFormula,List.cons_append,List.nil_append,List.append_assoc]

def symbolCost : Option Bool → Nat
  | none => 12
  | some _ => 24

theorem symbol_cost (a : Option Bool) : occurrences (symbolPart a) = symbolCost a := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

theorem segment_cost (n : Nat) (v : Option Bool) (d : TapeMachine.Motion) :
    occurrences (segmentCall n v d) = 60 := rfl

def actionCost {q : Nat} : TapeMachine.Action q → Nat
  | .halt _ => 0
  | .move _ _ _ _ => 61

theorem action_count {q : Nat} (c n : Nat) (act : TapeMachine.Action q) (tail : Schedule) :
    (actionSchedule c n act tail).passes.length = actionCost act + tail.passes.length := by
  cases act with
  | halt b => simp only [actionSchedule,prepend_count,actionCost,Nat.zero_add]
  | move s v di dw =>
    simp only [actionSchedule,beforePass,List.length_cons,compile_count,segment_cost,actionCost]; omega

def rowCost (p : TapeMachine.Program) (r : Dispatch.Key p.states) :=
  1+symbolCost r.2.2+actionCost (Dispatch.actionAt p r)

def totalCost (p : TapeMachine.Program) : List (Dispatch.Key p.states) → Nat
  | [] => 0
  | r::rs => rowCost p r + totalCost p rs

theorem alternatives_count (p : TapeMachine.Program) (c n : Nat) (rs : List (Dispatch.Key p.states)) (tail : Schedule) :
    (alternativesSchedule p c n rs tail).passes.length = totalCost p rs + tail.passes.length := by
  induction rs with
  | nil => simp only [alternativesSchedule,prepend_count,totalCost,Nat.zero_add]
  | cons r rs ih =>
    simp only [alternativesSchedule,guardedRow,beforePass,List.length_cons,compile_count,
      action_count,symbol_cost,ih,totalCost,rowCost]; omega

def uniformHistory (p : TapeMachine.Program) (c : Nat) (b neg : Bool) : Schedule :=
  headerSchedule p c b neg (uniformTick p (c+1) 0)

theorem history_output (p : TapeMachine.Program) (c : Nat) (b neg : Bool) (w : TapeMachine.Word) :
    words (uniformHistory p c b neg).last w (uniformHistory p c b neg).passes =
      Encoding.encodeFormula (sentence p w (w.length+c) b neg) := by
  exact finish_sentence p c b neg w (uniformTick p (c+1) 0) (by
    simpa only [Nat.add_assoc] using uniform_tick_output p (c+1) 0 w)

def historyCost (p : TapeMachine.Program) := 593 + totalCost p (Dispatch.keys p.states)

theorem history_count (p : TapeMachine.Program) (c : Nat) (b neg : Bool) :
    (uniformHistory p c b neg).passes.length = historyCost p := by
  simp only [uniformHistory,header_rewinds,uniformTick,prepend_count,alternatives_count,
    List.length_nil,Nat.add_zero,historyCost]

theorem uniform_run (p : TapeMachine.Program) (c : Nat) (b neg : Bool) (w : TapeMachine.Word) :
    let code := Encoding.encodeFormula (sentence p w (w.length+c) b neg)
    let t := ticksFor (historyCost p) w.length code.length
    TapeMachine.after (program (uniformHistory p c b neg)) w t = view (.inr true) (w.length+1) (bits code) t := by
  simpa only [duration_exact,history_output,history_count,ticksFor] using schedule_run (uniformHistory p c b neg) w

theorem uniform_halts (p : TapeMachine.Program) (c : Nat) (b neg : Bool) (w : TapeMachine.Word) :
    let S := (Encoding.encodeFormula (sentence p w (w.length+c) b neg)).length
    TapeMachine.Halts (program (uniformHistory p c b neg)) w true (ticksFor (historyCost p) w.length S) (4*S+1) := by
  dsimp only
  unfold TapeMachine.Halts
  have h := uniform_run p c b neg w
  dsimp only at h
  rw [h]
  exact ⟨rfl,rfl,congrArg (· + 1) (bits_length _)⟩

/-- The machine depends only on the simulated program and the choice of complement. -/
def reductionWriter (p : TapeMachine.Program) (neg : Bool) : TapeMachine.Program :=
  program (uniformHistory p (p.states+2) true neg)

theorem reduction_run (p : TapeMachine.Program) (neg : Bool) (w : TapeMachine.Word) :
    let code := Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.query p w neg)
    let t := ticksFor (historyCost p) w.length code.length
    TapeMachine.after (reductionWriter p neg) w t = view (.inr true) (w.length+1) (bits code) t :=
  uniform_run p (p.states+2) true neg w

theorem reduction_time_bound (p : TapeMachine.Program) (neg : Bool) (w : TapeMachine.Word) :
    ticksFor (historyCost p) w.length (Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.query p w neg)).length ≤
      ticksFor (historyCost p) w.length (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.outputLength p w.length) := by
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left 4 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.query_bound p w neg)) _) _) _

theorem affine_time_bound (p : TapeMachine.Program) (neg : Bool) (w : TapeMachine.Word) :
    ticksFor (historyCost p) w.length (Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.query p w neg)).length ≤
      (4*Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.slope p + 2*historyCost p + 1)*w.length +
        (4*Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.intercept p + 3*historyCost p + 2) := by
  apply (reduction_time_bound p neg w).trans
  unfold ticksFor Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.outputLength
  exact le_of_eq (by ring)

theorem reduction_correct (p : TapeMachine.Program) (neg : Bool) (w : TapeMachine.Word) :
    ∃ A : Original.Syntax 0,
      (let t := ticksFor (historyCost p) w.length (Encoding.encodeFormula A).length
       TapeMachine.after (reductionWriter p neg) w t = view (.inr true) (w.length+1) (bits (Encoding.encodeFormula A)) t) ∧
      (Original.eval A emptyEnv ↔ Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.sourceAnswer p w neg) :=
  ⟨Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.query p w neg,reduction_run p neg w,Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.query_correct p w neg⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter
