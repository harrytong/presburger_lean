module

public import PresburgerSearchOccurrenceAlignment

/-! Identify the word deposited by the physical matrix traversal with the
compact conversion consumed by the search machine. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal.MatrixJoin.MatrixFrames.OccurrenceAlignment.WholeWord

/-- The tokens after a child specify exactly the right-binder offset
used when rendering its parent. -/
theorem one_offset {n m : Nat} (a : Original.Syntax n) (f : Fin n → Fin m)
    (t : Term m) (tail : Word) :
    suffixCount tail + (keys (certify a f t)).length =
      suffixCount (Encoding.encodeFormula a ++ tail) := by
  rw [certified_key_count]
  simp only [suffixCount, PrefixWriter.scan_append, List.length_append]
  omega

theorem two_offsets {n m : Nat} (a b : Original.Syntax n) (f : Fin n → Fin m)
    (s t : Term m) (tail : Word) :
    suffixCount tail + ((keys (certify a f s)).length + (keys (certify b f t)).length) =
      suffixCount (Encoding.encodeFormula a ++ (Encoding.encodeFormula b ++ tail)) := by
  simp only [certified_key_count, suffixCount, PrefixWriter.scan_append, List.length_append]
  omega

/-- Keep the converter's environment and the unconsumed source suffix general
so the induction hypotheses apply to both operands and under both binders. -/
def Agreement (w : Word) {n : Nat} (a : Original.Syntax n) : Prop :=
  ∀ {m : Nat} (f : Fin n → Fin m) (t : Term m) (ρ : Env m) (ss : List Side) (tail : Word),
    Visit w a ss tail → Aligned ss (Encoding.encodeFormula a ++ tail) f t ρ →
    matrixFrom w a ss tail = originalAt (certify a f t) (suffixCount tail) ρ

private theorem matched_header {n m : Nat} (k : HeadKind) (ss : List Side) (post : Word)
    (f : Fin n → Fin m) (t : Term m) (ρ : Env m)
    (aligned : Aligned ss (headToken k :: post) f t ρ) :
    outputWord k ss post = headerWord k (flagTokens ρ t) (suffixCount post) := by
  unfold outputWord
  rw [aligned.1]

theorem neg_agreement {n : Nat} (w : Word) (a : Original.Syntax n)
    (ih : Agreement w a) : Agreement w (.neg a) := by
  intro m f t ρ ss tail visit aligned
  let post := Encoding.encodeFormula a ++ tail
  have head := matched_header .negation ss post f t ρ aligned
  have child := ih _ _ _ _ _ (Visit.neg visit) (neg_aligned ss post f t ρ aligned)
  change outputWord .negation ss post ++ matrixFrom w a (.underNeg :: ss) tail =
    originalAt (unaryFrame t (certify a (fun i => (f i).succ) (.var 0))) (suffixCount tail) ρ
  rw [head, child]; simp only [neg_frame_tokens, one_offset, post]

theorem quant_agreement {n : Nat} (want : Bool) (w : Word) (a : Original.Syntax (n+1))
    (ih : Agreement w a) : Agreement w (bindSyntax want a) := by
  intro m f t ρ ss tail visit aligned
  let post := Encoding.encodeFormula a ++ tail
  have code : Encoding.encodeFormula (bindSyntax want a) = binderToken want :: Encoding.encodeFormula a := by
    cases want <;> rfl
  have here : Aligned ss (binderToken want :: post) f t ρ := by
    simpa only [code, List.cons_append, post] using aligned
  have head := matched_header (.quant want) ss post f t ρ (by
    simpa only [show headToken (.quant want) = binderToken want by cases want <;> rfl] using here)
  have child := ih _ _ _ _ _ (Visit.quant want visit) (quant_aligned want ss post f t ρ here)
  have traverse : matrixFrom w (bindSyntax want a) =
      unaryWord (.quant want) (.quant want) a (matrixFrom w a) := by cases want <;> rfl
  have convert : certify (bindSyntax want a) f t =
      choiceFrame want t (certify a (underChoice f) (t.rename twice)) := by cases want <;> rfl
  rw [traverse, convert]
  change outputWord (.quant want) ss post ++ matrixFrom w a (.quant want :: ss) tail = _
  rw [head, child]; simp only [choice_frame_tokens, one_offset, post]

theorem binary_agreement {n : Nat} (op : Op) (w : Word) (a b : Original.Syntax n)
    (ia : Agreement w a) (ib : Agreement w b) : Agreement w (op.apply a b) := by
  intro m f t ρ ss tail visit aligned
  let rest := Encoding.encodeFormula b ++ tail
  let post := Encoding.encodeFormula a ++ rest
  have code : Encoding.encodeFormula (op.apply a b) =
      op.token :: (Encoding.encodeFormula a ++ Encoding.encodeFormula b) := by cases op <;> rfl
  have here : Aligned ss (op.token :: post) f t ρ := by
    simpa only [code, List.cons_append, List.append_assoc, post, rest] using aligned
  have head := matched_header (.binary op) ss post f t ρ (by
    simpa only [show headToken (.binary op) = op.token by cases op <;> rfl] using here)
  have left := ia _ _ _ _ _ (Visit.left op visit) (left_aligned op ss post f t ρ here)
  have right := ib _ _ _ _ _ (Visit.right op visit) (right_aligned op a ss rest f t ρ here)
  have traverse : matrixFrom w (op.apply a b) =
      binaryWord op a b (matrixFrom w a) (matrixFrom w b) := by cases op <;> rfl
  have convert : certify (op.apply a b) f t = binaryFrame op t
      (certify a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ))
      (certify b (fun i => twice (f i)) (.var 0)) := by cases op <;> rfl
  rw [traverse, convert]
  change outputWord (.binary op) ss post ++
    (matrixFrom w a (.onLeft op :: ss) rest ++ matrixFrom w b (.onRight op a :: ss) tail) = _
  rw [head, left, right]; simp only [binary_frame_tokens, two_offsets, one_offset, post, rest]

theorem subtree_agreement (w : Word) {n : Nat} (a : Original.Syntax n) : Agreement w a := by
  induction a with
  | eq s t =>
    intro m f tag ρ ss tail visit aligned
    exact aligned_leaf w s t ss tail f tag (suffixCount tail) ρ visit aligned
  | neg a ih => exact neg_agreement w a ih
  | ex a ih => exact quant_agreement true w a ih
  | all a ih => exact quant_agreement false w a ih
  | conj a b ia ib => exact binary_agreement .conj w a b ia ib
  | disj a b ia ib => exact binary_agreement .disj w a b ia ib
  | imp a b ia ib => exact binary_agreement .imp w a b ia ib
  | iff a b ia ib => exact binary_agreement .iff w a b ia ib

theorem closed_matrix (a : Original.Syntax 0) :
    emittedMatrix a = originalAt (underRoot a) 0 (outerRanks (keys (underRoot a)).length) := by
  let w := Encoding.encodeFormula a
  let ρ : Env 1 := outerRanks (keys (underRoot a)).length
  exact subtree_agreement w a Fin.elim0 .zero ρ [] [] (Visit.top a rfl)
    (root_aligned (Encoding.encodeFormula a ++ []) ρ)

/-- The physical traversal and the compact converter agree on every closed
source formula, token for token, including the initial search prefix. -/
theorem closed_word (a : Original.Syntax 0) :
    prefixWord (Encoding.encodeFormula a) ++ emittedMatrix a = searchWord (Encoding.encodeFormula a) :=
  (traversal_word_iff a).2 (closed_matrix a)

theorem decoded_word (w : Word) (a : Original.Syntax 0) (valid : Encoding.decode 0 w = some a) :
    prefixWord w ++ emittedMatrix a = searchWord w := by
  rw [← Encoding.decode_sound 0 w a valid]
  exact closed_word a

/-- Starting just past the written prefix, the matrix writer leaves the
bits of the exact search input on the work tape. -/
theorem writes_search_word (a : Original.Syntax 0) (base : Memory) (start cap : Nat) :
    let w := Encoding.encodeFormula a
    let prefixBits := ScanWriter.bits (prefixWord w)
    let x := start + prefixBits.length
    let bs := ScanWriter.bits (emittedMatrix a)
    globalBound (x+bs.length) w.length ≤ cap →
    (∀ z, x ≤ z → z < globalBound (x+bs.length) w.length → base z = none) →
    Service MatrixTraversal.writer w cap 0 x (deposit base start prefixBits)
      (w.length+1) (x+bs.length) (deposit base start (ScanWriter.bits (searchWord w))) := by
  intro w prefixBits x bs room clear
  have word : prefixWord w ++ emittedMatrix a = searchWord w := closed_word a
  rw [← word]
  exact after_prefix a base start cap room clear

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal.MatrixJoin.MatrixFrames.OccurrenceAlignment.WholeWord
