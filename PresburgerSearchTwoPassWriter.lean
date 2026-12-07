module

public import PresburgerSearchWholeWord

/-! Produce the contiguous bits of the compact search word from a blank tape.
The right-to-left input pass preserves the prefix and its output cursor. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal.MatrixJoin.MatrixFrames.OccurrenceAlignment.WholeWord.TwoPassWriter

def rewindInput : TapeMachine.Program where
  states := 1
  start := 0
  transition _ s v := if s = .leftEnd then .halt true else .move 0 v .left .stay

/-- At distance p from the left endmarker, make p left moves and one halt
transition. Neither the work head, the tape, nor the high-water mark changes. -/
theorem rewind_ticks (w : Word) (p x tm pk : Nat) (m : Memory)
    (fit : p ≤ w.length+1) (room : x+1 ≤ pk) :
    travelRun rewindInput w (p+1) (beginAt rewindInput p x tm pk m) =
      atCell (.inr true) 0 x (tm+(p+1)) pk m := by
  induction p generalizing tm with
  | zero => rw [travel_one]; rfl
  | succ p ih =>
    have away := VariableHandoff.left_of_input w (p+1) (Nat.zero_lt_succ p)
    have step : travelRun rewindInput w 1 (beginAt rewindInput (p+1) x tm pk m) =
        beginAt rewindInput p x (tm+1) pk m := by
      rw [travel_one]
      change TapeMachine.perform w _ (rewindInput.transition rewindInput.start
        (TapeMachine.scanInput w (p+1)) (m x)) = _
      rw [show rewindInput.transition rewindInput.start (TapeMachine.scanInput w (p+1)) (m x) =
          .move rewindInput.start (m x) .left .stay by simp [rewindInput, away]]
      change atCell (.inl rewindInput.start) (min p (w.length+1)) x (tm+1)
        (max pk (x+1)) (SearchCounter.put m x (m x)) =
        atCell (.inl rewindInput.start) p x (tm+1) pk m
      rw [min_eq_left (by omega : p ≤ w.length+1), max_eq_left room, SearchCounter.put_read]
    calc
      _ = travelRun rewindInput w (p+1) (beginAt rewindInput p x (tm+1) pk m) := by
        rw [show (p+1)+1 = 1+(p+1) by omega, travel_add, step]
      _ = atCell (.inr true) 0 x ((tm+1)+(p+1)) pk m := ih (tm := tm+1) (by omega)
      _ = _ := by rw [show (tm+1)+(p+1) = tm+((p+1)+1) by omega]

theorem rewind_service (w : Word) (p x cap : Nat) (m : Memory) (fit : p ≤ w.length+1) :
    Service rewindInput w cap p x m 0 x m := by
  intro tm pk lo hi
  exact ⟨p+1, pk, lo, hi, rewind_ticks w p x tm pk m fit lo⟩

/-- Express the matrix writer's deposit operation in the prefix writer's
canonical representation of a contiguous bit string followed by blanks. -/
theorem extend_image (pre bs : List Bool) :
    deposit (ScanWriter.image pre) pre.length bs = ScanWriter.image (pre ++ bs) := by
  induction bs generalizing pre with
  | nil => simp only [deposit, List.append_nil]
  | cons b bs ih =>
    have put : SearchCounter.put (ScanWriter.image pre) pre.length (some b) =
        ScanWriter.image (pre ++ [b]) := ScanWriter.image_write pre b
    change deposit (SearchCounter.put (ScanWriter.image pre) pre.length (some b))
      (pre.length+1) bs = _
    rw [put]
    simpa only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      List.cons_append, List.nil_append] using ih (pre ++ [b])

theorem blank_image (bs : List Bool) :
    deposit (fun _ => none) 0 bs = ScanWriter.image bs :=
  extend_image [] bs

def matrixPass := sequence rewindInput MatrixTraversal.writer
def producer := sequence PrefixWriter.writer matrixPass

theorem prefix_config (w : Word) :
    let bs := ScanWriter.bits (prefixWord w)
    let t := PrefixWriter.writeTime w
    travelRun PrefixWriter.writer w t (beginAt PrefixWriter.writer 0 0 0 1 (fun _ => none)) =
      atCell (.inr true) (w.length+1) bs.length (0+t) (bs.length+1) (ScanWriter.image bs) := by
  intro bs t
  change travelRun PrefixWriter.writer w t (TapeMachine.initial PrefixWriter.writer) = _
  rw [initial_run, Nat.zero_add]
  exact PrefixWriter.physical_prefix w

theorem total_bits (a : Original.Syntax 0) :
    let w := Encoding.encodeFormula a
    (ScanWriter.bits (prefixWord w)).length + (ScanWriter.bits (emittedMatrix a)).length =
      (ScanWriter.bits (searchWord w)).length := by
  intro w
  have same := congrArg (fun u : Word => (ScanWriter.bits u).length) (closed_word a)
  simpa only [ScanWriter.bits_append, List.length_append] using same

theorem second_pass (a : Original.Syntax 0) (cap : Nat) :
    let w := Encoding.encodeFormula a
    let pb := ScanWriter.bits (prefixWord w)
    let out := ScanWriter.bits (searchWord w)
    globalBound out.length w.length ≤ cap →
    Service matrixPass w cap (w.length+1) pb.length (ScanWriter.image pb)
      (w.length+1) out.length (ScanWriter.image out) := by
  intro w pb out bound
  let mb := ScanWriter.bits (emittedMatrix a)
  have size : pb.length + mb.length = out.length := total_bits a
  have room : globalBound ((0+pb.length)+mb.length) w.length ≤ cap := by
    simpa only [Nat.zero_add, size] using bound
  have run := writes_search_word a (fun _ => none) 0 cap room (by intro _ _ _; rfl)
  change Service MatrixTraversal.writer w cap 0 (0+pb.length) (deposit (fun _ => none) 0 pb)
    (w.length+1) ((0+pb.length)+mb.length) (deposit (fun _ => none) 0 out) at run
  apply join_service (le_refl (w.length+1)) (rewind_service w (w.length+1) pb.length cap
    (ScanWriter.image pb) (le_refl _))
  simpa only [Nat.zero_add, size, blank_image] using run

/-- Run both passes, from the machine's standard initial configuration. -/
theorem produce (a : Original.Syntax 0) :
    let w := Encoding.encodeFormula a
    let out := ScanWriter.bits (searchWord w)
    ∃ t pk, out.length+1 ≤ pk ∧ pk ≤ globalBound out.length w.length ∧
      TapeMachine.after producer w t =
        atCell (.inr true) (w.length+1) out.length t pk (ScanWriter.image out) := by
  intro w out
  let pb := ScanWriter.bits (prefixWord w)
  let time := PrefixWriter.writeTime w
  let cap := globalBound out.length w.length
  have size : pb.length + (ScanWriter.bits (emittedMatrix a)).length = out.length := total_bits a
  have startFit : pb.length+1 ≤ cap := by unfold cap globalBound; omega
  obtain ⟨d,pk,lo,hi,rest⟩ := second_pass a cap (le_refl cap) (0+time)
    (pb.length+1) (le_refl _) startFit
  have first := prefix_config w
  have linked := RootHandoff.link_verdict PrefixWriter.writer matrixPass w
    (Nat.zero_le (w.length+1)) (le_refl 1) first rest
  change travelRun producer w (time+d) (TapeMachine.initial producer) =
    atCell (.inr true) (w.length+1) out.length (0+(time+d)) pk (ScanWriter.image out) at linked
  rw [initial_run, Nat.zero_add] at linked
  exact ⟨time+d, pk, lo, hi, linked⟩

/-- A peak bound for the raw producer that depends only on the source length. -/
def rawBound (L : Nat) := globalBound (4*(nodeBound L*(nodeBound L+1))) L

theorem raw_cap (w : Word) :
    globalBound (ScanWriter.bits (searchWord w)).length w.length ≤ rawBound w.length := by
  have size := Nat.mul_le_mul_left 4 (PrefixWriter.output_length w)
  simp only [ScanWriter.bits_length, rawBound, globalBound]
  omega

theorem decoded_production (w : Word) (a : Original.Syntax 0) (valid : Encoding.decode 0 w = some a) :
    let out := ScanWriter.bits (searchWord w)
    ∃ t pk, out.length+1 ≤ pk ∧ pk ≤ rawBound w.length ∧
      TapeMachine.after producer w t =
        atCell (.inr true) (w.length+1) out.length t pk (ScanWriter.image out) := by
  rw [← Encoding.decode_sound 0 w a valid]
  obtain ⟨t,pk,lo,hi,run⟩ := produce a
  exact ⟨t,pk,lo,hi.trans (raw_cap _),run⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal.MatrixJoin.MatrixFrames.OccurrenceAlignment.WholeWord.TwoPassWriter
