module

public import PresburgerAddressWriter

/-! Uniform tape writers for rectangular cells, register fields and full row readings.
A fragment can be scheduled before an arbitrary continuation. Literal prefixes use
the next scheduled pass. Only the arithmetic and indexed queries add rewinds. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter

inductive Fragment where
  | arithmetic : Template → Fragment
  | indexed : Query → Fragment
  | cat : Fragment → Fragment → Fragment

def spell (k : Nat) : Fragment → TapeMachine.Word
  | .arithmetic a => render k a
  | .indexed q => layoutWord k (layoutFor q)
  | .cat a b => spell k a ++ spell k b

def passesNeeded : Fragment → Nat
  | .arithmetic a => occurrences a
  | .indexed q => rewinds q
  | .cat a b => passesNeeded a + passesNeeded b

def emit (c : Nat) : Fragment → Schedule → Schedule
  | .arithmetic a, tail => compile c a tail
  | .indexed q, tail => assemble (layoutFor q) c tail
  | .cat a b, tail => emit c a (emit c b tail)

theorem emit_word (c : Nat) (f : Fragment) (w : TapeMachine.Word) (tail : Schedule) :
    words (emit c f tail).last w (emit c f tail).passes =
      spell (w.length+c) f ++ words tail.last w tail.passes := by
  induction f generalizing tail with
  | arithmetic a => exact compile_word c a w tail
  | indexed q => exact assemble_word (layoutFor q) c tail w
  | cat a b ha hb =>
    change words (emit c a (emit c b tail)).last w (emit c a (emit c b tail)).passes =
      (spell (w.length+c) a ++ spell (w.length+c) b) ++ words tail.last w tail.passes
    rw [ha,hb,List.append_assoc]

theorem emit_count (c : Nat) (f : Fragment) (tail : Schedule) :
    (emit c f tail).passes.length = passesNeeded f + tail.passes.length := by
  induction f generalizing tail with
  | arithmetic a => exact compile_count c a tail
  | indexed q => simp only [emit,passesNeeded,assemble_count,rewinds_exact]
  | cat a b ha hb =>
    change (emit c a (emit c b tail)).passes.length =
      (passesNeeded a + passesNeeded b) + tail.passes.length
    rw [ha,hb,Nat.add_assoc]

def ahead (u : TapeMachine.Word) (f : Fragment) : Fragment := .cat (.arithmetic (.fixed u)) f
def pair (t : Encoding.Token) (a b : Fragment) : Fragment := ahead [t] (.cat a b)

theorem ahead_word (k : Nat) (u : TapeMachine.Word) (f : Fragment) :
    spell k (ahead u f) = u ++ spell k f := rfl

theorem pair_word (k : Nat) (t : Encoding.Token) (a b : Fragment) :
    spell k (pair t a b) = t :: (spell k a ++ spell k b) := rfl

def locationPart : Template :=
  binary .conj (literalFormula (s:=5) (Original.less (slot 1) (slot 3)))
    (binary .conj (literalFormula (s:=5) (Original.less (slot 2) (slot 4)))
      (tag .ex (binary .conj (plugPart (s:=6) (indexAt 2) (indexAt 5) (indexAt 0) .mulWord)
        (literalFormula (s:=6) (.eq (slot 1) (.add (slot 0) (slot 3)))))))

theorem location_word (k n : Nat) :
    render k locationPart = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.location k n) := by
  simp only [Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.location,mulRef,Encoding.encodeFormula,plug_tokens,← mul_render]; rfl

def cellShell (binders : TapeMachine.Word) (q : Query) : Fragment :=
  ahead [.ex,.conj] (.cat (.arithmetic locationPart) (ahead binders (.indexed q)))

def bitCellPart : Fragment := cellShell
  (bindPrefix (indexAt (s:=6) 5) ++ bindPrefix (indexAt (s:=7) 1)) .trackBit

def symbolCellPart (a : Option Bool) : Fragment := cellShell
  (bindPrefix (indexAt (s:=7) 5) ++ bindPrefix (indexAt (s:=8) 7)) (.symbol a)

theorem bit_cell_word (k n : Nat) :
    spell k bitCellPart = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.bitCell k n) := by
  change ([.ex,.conj] : TapeMachine.Word) ++ (render k locationPart ++ ((bindPrefix (indexAt (s:=6) 5) ++ bindPrefix (indexAt (s:=7) 1)) ++ layoutWord k bitLayout)) = _
  rw [location_word k (n+1),indexed_bit_word k (n+6)]
  simp only [Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.bitCell,Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.atCell,Encoding.encodeFormula,bind_word,List.cons_append,
    List.nil_append,List.append_assoc]; rfl

theorem symbol_cell_word (k n : Nat) (a : Option Bool) :
    spell k (symbolCellPart a) = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.symbolCell k n a) := by
  change ([.ex,.conj] : TapeMachine.Word) ++ (render k locationPart ++ ((bindPrefix (indexAt (s:=7) 5) ++ bindPrefix (indexAt (s:=8) 7)) ++ layoutWord k (symbolLayout a))) = _
  rw [location_word k (n+2),indexed_symbol_word k (n+6) a]
  simp only [Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.symbolCell,Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.atCell,Encoding.encodeFormula,bind_word,List.cons_append,
    List.nil_append,List.append_assoc]; rfl

def fieldPart (n : Nat) (i j : Fin (n+9)) : Fragment :=
  ahead (front 10 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.fieldAt 0 n i j)) bitCellPart

theorem field_word (k n : Nat) (i j : Fin (n+9)) :
    spell k (fieldPart n i j) = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.fieldAt k n i j) := by
  unfold fieldPart
  rw [ahead_word,bit_cell_word k (n+9)]
  exact front_rest 10 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.fieldAt k n i j)

def registersPart (n : Nat) : Fragment :=
  pair .conj (fieldPart n (indexAt 6) (indexAt 3))
    (pair .conj (fieldPart n (indexAt 7) (indexAt 4)) (fieldPart n (indexAt 8) (indexAt 5)))

theorem registers_word (k n : Nat) :
    spell k (registersPart n) = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.query k n) := by
  simp only [registersPart,pair_word,field_word,Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.query,Encoding.encodeFormula]

theorem track_word (k n : Nat) :
    spell k (.indexed .trackBit) = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.indexedBit k n) :=
  indexed_bit_word k n

theorem head_mask_word (k n : Nat) :
    spell k (.indexed .addressOf) = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.address k n) :=
  address_word k n

def localBitPart (n : Nat) : Fragment :=
  ahead (front 4 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.localBit 0 n)) (.indexed .trackBit)

theorem localBit_word (k n : Nat) :
    spell k (localBitPart n) = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.localBit k n) := by
  unfold localBitPart
  rw [ahead_word,track_word k (n+7)]
  exact front_rest 4 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.localBit k n)

def historyBitPart (n : Nat) : Fragment :=
  ahead (front 10 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.historyBit 0 n)) (bitCellPart)

theorem historyBit_word (k n : Nat) :
    spell k (historyBitPart n) = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.historyBit k n) := by
  unfold historyBitPart
  rw [ahead_word,bit_cell_word k (n+7)]
  exact front_rest 10 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.historyBit k n)

def slicePart (n : Nat) : Fragment :=
  ahead (front 3 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.slice 0 n)) (pair .iff (localBitPart n) (historyBitPart n))

theorem slice_word (k n : Nat) :
    spell k (slicePart n) = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.slice k n) := by
  unfold slicePart
  rw [ahead_word,pair_word,localBit_word,historyBit_word]
  exact front_rest 3 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.slice k n)

def readRegsPart (n : Nat) : Fragment :=
  ahead (front 18 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.readRegs 0 n)) (registersPart (n+15))

theorem readRegs_word (k n : Nat) :
    spell k (readRegsPart n) = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.readRegs k n) := by
  unfold readRegsPart
  rw [ahead_word,registers_word]
  exact front_rest 18 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.readRegs k n)

def readMaskPart (n : Nat) : Fragment :=
  ahead (front 4 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.readMask 0 n)) (.indexed .addressOf)

theorem readMask_word (k n : Nat) :
    spell k (readMaskPart n) = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.readMask k n) := by
  unfold readMaskPart
  rw [ahead_word,head_mask_word k (n+15)]
  exact front_rest 4 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.readMask k n)

def presencePart (n : Nat) : Fragment :=
  ahead (front 12 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.presenceRow 0 n)) (slicePart (n+14))

theorem presence_word (k n : Nat) :
    spell k (presencePart n) = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.presenceRow k n) := by
  unfold presencePart
  rw [ahead_word,slice_word]
  exact front_rest 12 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.presenceRow k n)

def dataTrackPart (n : Nat) : Fragment :=
  ahead (front 12 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.dataRow 0 n)) (slicePart (n+14))

theorem dataTrack_word (k n : Nat) :
    spell k (dataTrackPart n) = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.dataRow k n) := by
  unfold dataTrackPart
  rw [ahead_word,slice_word]
  exact front_rest 12 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.dataRow k n)

def rowPart (n : Nat) : Fragment :=
  pair .conj (ahead [.ex] (pair .conj (readRegsPart n) (readMaskPart n)))
    (pair .conj (presencePart n) (dataTrackPart n))

theorem row_word (k n : Nat) :
    spell k (rowPart n) = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.rowTest k n) := by
  simp only [rowPart,pair_word,ahead_word,readRegs_word,readMask_word,presence_word,
    dataTrack_word,Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.rowTest,Encoding.encodeFormula,List.cons_append,List.nil_append]

theorem cell_counts (b : Bool) : passesNeeded bitCellPart = 26 ∧
    passesNeeded (symbolCellPart none) = 26 ∧ passesNeeded (symbolCellPart (some b)) = 38 := by
  cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem configuration_counts (n : Nat) : passesNeeded (registersPart n) = 78 ∧
    passesNeeded (slicePart n) = 51 ∧ passesNeeded (rowPart n) = 193 :=
  ⟨rfl,rfl,rfl⟩

def scheduleFor (c : Nat) (f : Fragment) := emit c f ⟨[],emptyPass⟩

def ticksFor (r L S : Nat) := 4*S+r*(2*L+3)+L+2

theorem fragment_run (c : Nat) (f : Fragment) (w : TapeMachine.Word) :
    let code := spell (w.length+c) f
    let t := ticksFor (passesNeeded f) w.length code.length
    TapeMachine.after (program (scheduleFor c f)) w t =
      view (.inr true) (w.length+1) (bits code) t := by
  have hw : words (scheduleFor c f).last w (scheduleFor c f).passes = spell (w.length+c) f := by
    simp only [scheduleFor,emit_word,words,empty_stream,List.append_nil]
  have hc : (scheduleFor c f).passes.length = passesNeeded f := by
    simp only [scheduleFor,emit_count,List.length_nil,Nat.add_zero]
  simpa only [duration_exact,hw,hc,ticksFor] using schedule_run (scheduleFor c f) w

def rowTokens (c L : Nat) := 44387*(L+c)+106482

theorem row_run (c n : Nat) (w : TapeMachine.Word) :
    let t := ticksFor 193 w.length (rowTokens c w.length)
    TapeMachine.after (program (scheduleFor c (rowPart n))) w t =
      view (.inr true) (w.length+1) (bits (Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.rowTest (w.length+c) n))) t := by
  have h := fragment_run c (rowPart n) w
  dsimp only at h
  simpa only [(configuration_counts n).2.2,row_word,Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.row_length,rowTokens] using h

theorem row_halts (c n : Nat) (w : TapeMachine.Word) :
    TapeMachine.Halts (program (scheduleFor c (rowPart n))) w true
      (ticksFor 193 w.length (rowTokens c w.length)) (4*rowTokens c w.length+1) := by
  unfold TapeMachine.Halts
  have run := row_run c n w
  dsimp only at run
  rw [run]
  refine ⟨rfl,rfl,?_⟩
  change (bits (Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.rowTest (w.length+c) n))).length+1 = _
  rw [bits_length,Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.row_length]; rfl

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter
