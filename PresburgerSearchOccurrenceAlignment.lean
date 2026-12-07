module

public import PresburgerSearchMatrixFrames

/-! The writer's physical cut row and inherited flag follow the converter's
environment on descent through the source formula. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal.MatrixJoin.MatrixFrames.OccurrenceAlignment

/-- Crossing inactive slots adds their physical length to every index. -/
theorem skip_inactive (xs ys : List Bool) (i : Nat) (quiet : liveCount xs = 0) :
    slotIndex (xs ++ ys) i = xs.length + slotIndex ys i := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    cases b with
    | false =>
      have q : liveCount xs = 0 := by simpa [liveCount] using quiet
      change slotIndex (xs ++ ys) i + 1 = (xs.length + 1) + slotIndex ys i
      rw [ih q]; omega
    | true => simp [liveCount] at quiet

theorem cut_index (pre post : Word) (i : Nat) :
    slotIndex (cutRow pre post) i =
      suffixCount post + slotIndex (earlier pre 0 ++ [false]) i := by
  unfold cutRow
  rw [List.append_assoc, skip_inactive _ _ _ (later_inactive post)]
  simp [later, suffixCount]

private theorem suffix_add (a b : Word) :
    suffixCount (a ++ b) = suffixCount a + suffixCount b := by
  simp only [suffixCount, PrefixWriter.scan_append, List.length_append]

/-- A chunk that closes no enclosing node and has no live source binder
can move across the cut without changing a variable's final index. -/
theorem move_cut (pre chunkWord post : Word) (i : Nat)
    (balance0 : balance chunkWord 0 = 0) (quiet : activeSlots chunkWord 0 = 0) :
    slotIndex (cutRow (pre ++ chunkWord) post) i =
      slotIndex (cutRow pre (chunkWord ++ post)) i := by
  simp only [cut_index, earlier_append, balance0, List.append_assoc, suffix_add]
  rw [skip_inactive _ _ _ quiet, earlier_length]
  unfold suffixCount
  omega

theorem binary_right_cut {n : Nat} (op : Op) (a : Original.Syntax n)
    (pre post : Word) (i : Nat) :
    slotIndex (cutRow (pre ++ (op.token :: Encoding.encodeFormula a)) post) i =
      slotIndex (cutRow pre (op.token :: (Encoding.encodeFormula a ++ post))) i := by
  apply move_cut pre (op.token :: Encoding.encodeFormula a) post i
  · simp only [balance, (formula_span a).1]
    cases op <;> rfl
  · have zeroGain : gain op.token = 0 := by cases op <;> rfl
    simp only [active_cons, zeroGain, ite_self, Nat.add_zero, (sound_formula a).1]

private theorem child_quant_row (want : Bool) (pre post : Word) :
    cutRow (pre ++ [binderToken want]) post =
      later post ++ (true :: false :: (earlier pre 0 ++ [false])) := by
  simpa [show earlier [] 0 = [] from rfl, balance] using (binder_cut pre [] post want)

private theorem binder_count (want : Bool) (post : Word) :
    suffixCount (binderToken want :: post) = 2 + suffixCount post := by
  rw [count_cons]; cases want <;> rfl

theorem quant_new_index (want : Bool) (pre post : Word) :
    slotIndex (cutRow (pre ++ [binderToken want]) post) 0 = suffixCount post := by
  rw [child_quant_row, skip_inactive _ _ _ (later_inactive post)]
  simp [slotIndex, later, suffixCount]

theorem quant_old_index (want : Bool) (pre post : Word) (i : Nat) :
    slotIndex (cutRow (pre ++ [binderToken want]) post) (i+1) =
      slotIndex (cutRow pre (binderToken want :: post)) i := by
  rw [child_quant_row, skip_inactive _ _ _ (later_inactive post), cut_index, binder_count]
  change (later post).length + (slotIndex (earlier pre 0 ++ [false]) i + 1 + 1) =
    2 + suffixCount post + slotIndex (earlier pre 0 ++ [false]) i
  simp only [later, List.length_replicate, suffixCount]
  omega

/-- At this source cut, both the written flag and each in-scope variable
refer to the positions assigned by the converter's current environment. -/
def Aligned {n m : Nat} (ss : List Side) (post : Word)
    (f : Fin n → Fin m) (t : Term m) (ρ : Env m) : Prop :=
  flagWord (resolve ss post) = flagTokens ρ t ∧
    ∀ i, slotIndex (cutRow (before ss) post) i.val = ρ (f i)

theorem root_aligned (post : Word) (ρ : Env 1) :
    Aligned [] post (Fin.elim0 : Fin 0 → Fin 1) .zero ρ :=
  ⟨rfl, fun i => Fin.elim0 i⟩

theorem neg_aligned {n m : Nat} (ss : List Side) (post : Word)
    (f : Fin n → Fin m) (t : Term m) (ρ : Env m)
    (h : Aligned ss (.neg :: post) f t ρ) :
    Aligned (.underNeg :: ss) post (fun i => (f i).succ) (.var 0)
      (push (suffixCount post) ρ) := by
  refine ⟨rfl, ?_⟩
  intro i
  exact (move_cut (before ss) [.neg] post i.val rfl rfl).trans (h.2 i)

theorem left_aligned {n m : Nat} (op : Op) (ss : List Side) (post : Word)
    (f : Fin n → Fin m) (t : Term m) (ρ : Env m)
    (h : Aligned ss (op.token :: post) f t ρ) :
    let d := suffixCount post
    Aligned (.onLeft op :: ss) post (fun i => twice (f i))
      (.var (0 : Fin (m+1)).succ) (push d (push (d+1) ρ)) := by
  refine ⟨rfl, ?_⟩
  intro i
  have balance0 : balance [op.token] 0 = 0 := by cases op <;> rfl
  have quiet : activeSlots [op.token] 0 = 0 := by cases op <;> rfl
  exact (move_cut (before ss) [op.token] post i.val balance0 quiet).trans (h.2 i)

theorem right_aligned {n m : Nat} (op : Op) (a : Original.Syntax n) (ss : List Side)
    (post : Word) (f : Fin n → Fin m) (t : Term m) (ρ : Env m)
    (h : Aligned ss (op.token :: (Encoding.encodeFormula a ++ post)) f t ρ) :
    let d := suffixCount (Encoding.encodeFormula a ++ post)
    Aligned (.onRight op a :: ss) post (fun i => twice (f i))
      (.var 0) (push d (push (d+1) ρ)) := by
  refine ⟨rfl, ?_⟩
  intro i
  exact (binary_right_cut op a (before ss) post i.val).trans (h.2 i)

theorem quant_aligned {n m : Nat} (want : Bool) (ss : List Side) (post : Word)
    (f : Fin n → Fin m) (t : Term m) (ρ : Env m)
    (h : Aligned ss (binderToken want :: post) f t ρ) :
    let d := suffixCount post
    Aligned (.quant want :: ss) post (underChoice f) (t.rename twice)
      (push d (push (d+1) ρ)) := by
  constructor
  · change flagWord (resolve ss (binderToken want :: post)) =
      flagTokens (push (suffixCount post) (push (suffixCount post + 1) ρ)) (t.rename twice)
    simpa only [flagTokens, term_word_rename, twice, push_succ] using h.1
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact quant_new_index want (before ss) post
    · exact (quant_old_index want (before ss) post j.val).trans (h.2 j)

/-- Discharge both hypotheses of the verified leaf equation at the actual
offset in the entire input word. -/
theorem aligned_leaf {n m : Nat} (w : Word) (a b : Term n) (ss : List Side) (tail : Word)
    (f : Fin n → Fin m) (t : Term m) (k : Nat) (ρ : Env m)
    (visit : Visit w (.eq a b) ss tail)
    (h : Aligned ss (Encoding.encodeFormula (.eq a b) ++ tail) f t ρ) :
    leafWord w a b ss tail = originalAt (certify (.eq a b) f t) k ρ := by
  apply leaf_matches w a b ss tail f t k ρ h.1
  intro i
  rw [visit_split visit, row_at_cut]
  exact h.2 i

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal.MatrixJoin.MatrixFrames.OccurrenceAlignment
