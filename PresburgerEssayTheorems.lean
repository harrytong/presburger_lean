module

public import Presburger
public import YasuharaCompletion
public import PresburgerTheorem3
public import PresburgerSearchTheorem4

/-! The four numbered theorems of Yu Tong's essay, in paper order.
The second endpoint uses the original-language historical construction.
The two complexity endpoints use the same concrete tape-machine model. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace YuTong.Presburger.Essay

/-- The Boolean checker decides truth of a closed elementary formula. -/
theorem theorem1 (e : Elementary 0) :
    e.check emptyEnv = true ↔ e.eval emptyEnv :=
  YuTong.Presburger.theorem1_correct e

/-- The historical decision procedure recognizes exactly the codes of true
sentences and is primitive recursive on natural-number inputs. -/
theorem theorem2 :
    ∃ check : ℕ → Bool, Primrec check ∧
      ∀ k, check k = true ↔ ComputabilityFoundation.YasuharaTruth.TrueSentenceCode k :=
  ComputabilityFoundation.YasuharaCompletion.historical_truth_primitive_recursive

/-- Every correct tape decider satisfies the essay's time lower bound. -/
theorem theorem3 : Complexity.Theorem3Claim Complexity.TapeMachine.model :=
  Complexity.theorem3_tape

/-- There exists a correct tape decider within the essay's space upper bound. -/
theorem theorem4 : Complexity.Theorem4Claim Complexity.TapeMachine.model :=
  YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal.MatrixJoin.MatrixFrames.OccurrenceAlignment.WholeWord.TwoPassWriter.MarkedImage.SearchTheorem4.theorem4

end YuTong.Presburger.Essay
