module

public import PresburgerSearchMarkedImage

/-! Theorem 4 for the concrete tape machine obtained by validating the input,
producing the marked compact word, and running the search reader. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal.MatrixJoin.MatrixFrames.OccurrenceAlignment.WholeWord.TwoPassWriter.MarkedImage.SearchTheorem4

def decider : TapeMachine.Program := ValidatedPipeline.checked MarkedImage.markedProducer

/-- Totality, truth of the answer, and peak space on every input word. -/
theorem decide_word (w : TapeMachine.Word) :
    ∃ t peak b, TapeMachine.Halts decider w b t peak ∧
      peak ≤ totalCap w.length ∧ (b = true ↔ SourceTrue w) :=
  checked_total MarkedImage.markedProducer MarkedImage.produces_compact w

/-- Rejection during validation has the sharper linear workspace bound. -/
theorem reject_malformed (w : TapeMachine.Word) (bad : ¬ Encoding.WellFormed 0 w) :
    ∃ t peak, TapeMachine.Halts decider w false t peak ∧ peak ≤ w.length + 2 :=
  reject_invalid (withReader MarkedImage.markedProducer nodeMachine) w bad

theorem correct_on_sentences : TapeMachine.CorrectOnSentences decider :=
  checked_correct MarkedImage.markedProducer MarkedImage.produces_compact

/-- Correctness and the explicit bound hold for the same run. Length counts
tokens of the original sentence before any conversion or marking. -/
theorem sentence_space (f : Original.Syntax 0) :
    let w := Encoding.encodeFormula f
    ∃ t peak b, TapeMachine.Halts decider w b t peak ∧
      (b = true ↔ Original.eval f emptyEnv) ∧ peak ≤ 2^(2^(132*w.length)) := by
  intro w
  have positive : 0 < (Encoding.encodeFormula f).length := by
    cases f <;> simp [Encoding.encodeFormula]
  obtain ⟨t,peak,b,run,lim,truth⟩ := decide_word w
  exact ⟨t,peak,b,run,truth.trans (encoded_truth f),lim.trans (cap_tower w.length positive)⟩

/-- The essay's formalized upper-bound statement for the tape model, with
the concrete producer discharging the last construction hypothesis. -/
theorem theorem4 : Theorem4Claim TapeMachine.model :=
  theorem4_of_producer MarkedImage.markedProducer MarkedImage.produces_compact

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal.MatrixJoin.MatrixFrames.OccurrenceAlignment.WholeWord.TwoPassWriter.MarkedImage.SearchTheorem4
