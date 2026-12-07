module

public import PresburgerSearchMatrixJoin

/-! Converter matrix equations with the same token headers used by the
physical traversal. The child matrices can have arbitrary quantifier prefixes. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal.MatrixJoin.MatrixFrames

open Yasuhara.Preprocessing

def flagTokens {n : Nat} (ρ : Env n) (t : Term n) : TapeMachine.Word :=
  .eq :: (termWordAt ρ t ++ [.zero])

def equalityTokens {n : Nat} (ρ : Env n) (a b : Term n) : TapeMachine.Word :=
  .eq :: (termWordAt ρ a ++ termWordAt ρ b)

/-- The converter's trailing offset is precisely what the suffix scan counts. -/
theorem certified_key_count {n m : Nat} (a : Original.Syntax n)
    (f : Fin n → Fin m) (t : Term m) :
    (keys (certify a f t)).length = suffixCount (Encoding.encodeFormula a) :=
  congrArg List.length (scan_certify a f t)

theorem row_term_word {n : Nat} (row : List Bool) (t : Term n) :
    termWord row t = termWordAt (fun i => slotIndex row i.val) t := by
  induction t <;> simp_all only [termWord, termWordAt]

theorem row_equality_word {n : Nat} (row : List Bool) (a b : Term n) :
    atomWord row a b = equalityTokens (fun i => slotIndex row i.val) a b := by
  simp only [atomWord, equalityTokens, row_term_word]

/-- A certified equality expands into both directions of the equivalence
between its inherited flag and the renamed equality. -/
theorem certified_equality_word {n m : Nat} (a b : Term n) (f : Fin n → Fin m)
    (t : Term m) (k : Nat) (ρ : Env m) :
    originalAt (certify (.eq a b) f t) k ρ =
      equivalenceWord (flagTokens ρ t) (equalityTokens (fun i => ρ (f i)) a b) := by
  simp [originalAt, certify, Compact.flag, Original.toCore, prenex, combine,
    combineMatrix, Join.qf, Prenex.negate, matrixAt, qfWordAt, term_word_rename,
    termWordAt, equivalenceWord, flagTokens, equalityTokens, List.append_assoc]

/-- These two occurrence facts are exactly what the equality leaf consumes. -/
theorem leaf_matches {n m : Nat} (w : Word) (a b : Term n) (ss : List Side) (tail : Word)
    (f : Fin n → Fin m) (t : Term m) (k : Nat) (ρ : Env m)
    (tag : flagWord (resolve ss (Encoding.encodeFormula (.eq a b) ++ tail)) = flagTokens ρ t)
    (ranks : ∀ i : Fin n, slotIndex (rowAt w (before ss).length) i.val = ρ (f i)) :
    leafWord w a b ss tail = originalAt (certify (.eq a b) f t) k ρ := by
  unfold leafWord
  rw [tag, row_equality_word, certified_equality_word]
  rw [show (fun i : Fin n => slotIndex (rowAt w (before ss).length) i.val) =
    (fun i => ρ (f i)) from funext ranks]

/-- At the closed equality root the flag is zero and the rank premise has
empty domain. This gives whole-word agreement for arbitrary closed terms. -/
theorem closed_equality_output (a b : Term 0) :
    let f := Original.Syntax.eq a b
    prefixWord (Encoding.encodeFormula f) ++ emittedMatrix f =
      searchWord (Encoding.encodeFormula f) := by
  let f := Original.Syntax.eq a b
  apply (traversal_word_iff f).2
  exact leaf_matches (Encoding.encodeFormula f) a b [] [] (Fin.elim0 : Fin 0 → Fin 1)
    .zero 0 (outerRanks (keys (underRoot f)).length) rfl (fun i => Fin.elim0 i)

private theorem local_pattern (h : HeadKind) (d : Nat) :
    localWord h d = words d (pattern (localForm h)) :=
  (pattern_normalized (localForm h) d).symm

def negHead {n : Nat} (t : Term n) : Original.Syntax (n+1) :=
  .iff (Compact.flag (t.rename Fin.succ)) (.neg (Compact.flag (.var 0)))

def choiceGuard {n : Nat} (want : Bool) (t : Term n) : Original.Syntax (n+1+1) :=
  let tag := Compact.flag (t.rename twice)
  .neg (.disj (if want then .neg tag else tag)
    (.eq (.var 0) (.var (0 : Fin (n+1)).succ)))

/-- Normalize the small binder-free parts only. Keeping the two recursive
operands opaque allows the frame equations to apply to quantified children. -/
local macro "render_header" : tactic =>
  `(tactic| (simp [negHead, binaryHead, choiceGuard, originalAt, Original.toCore,
    prenex, combine, combineMatrix, Join.qf, Prenex.negate, matrixAt, qfWordAt,
    Compact.flag, Op.apply, term_word_rename, termWordAt, twice, push_succ,
    push_zero, flagTokens, headerWord, equivalenceWord, local_pattern, localForm,
    pattern, words, pieceWord, addressWord, List.append_assoc] <;> rfl))

theorem neg_header {n : Nat} (t : Term n) (d : Nat) (ρ : Env n) (rest : Word) :
    .conj :: (originalAt (negHead t) d (push d ρ) ++ rest) =
      headerWord .negation (flagTokens ρ t) d ++ rest := by
  render_header

theorem binary_header {n : Nat} (op : Op) (t : Term n) (d : Nat) (ρ : Env n) (rest : Word) :
    .conj :: (originalAt (binaryHead op t) d (push d (push (d+1) ρ)) ++ (.conj :: rest)) =
      headerWord (.binary op) (flagTokens ρ t) d ++ rest := by
  cases op <;> render_header

theorem quant_header {n : Nat} (want : Bool) (t : Term n) (d : Nat) (ρ : Env n) (rest : Word) :
    .disj :: (originalAt (choiceGuard want t) d (push d (push (d+1) ρ)) ++ rest) =
      headerWord (.quant want) (flagTokens ρ t) d ++ rest := by
  cases want <;> render_header

theorem neg_frame_tokens {n : Nat} (t : Term n) (a : Original.Syntax (n+1))
    (k : Nat) (ρ : Env n) :
    let d := k + (keys a).length
    originalAt (unaryFrame t a) k ρ =
      headerWord .negation (flagTokens ρ t) d ++ originalAt a k (push d ρ) := by
  let body := Original.Syntax.conj (negHead t) a
  have size : keys body = keys a := by
    simpa only [show keys (negHead t) = [] from rfl, List.nil_append] using (conj_keys (negHead t) a)
  change originalAt body k (push (k + (keys body).length) ρ) = _
  rw [size]
  dsimp only [body]
  rw [original_at_conj]; exact neg_header t _ ρ _

theorem binary_frame_tokens {n : Nat} (op : Op) (t : Term n)
    (a b : Original.Syntax (n+1+1)) (k : Nat) (ρ : Env n) :
    let d := k + ((keys a).length + (keys b).length)
    let flags := push d (push (d+1) ρ)
    originalAt (binaryFrame op t a b) k ρ =
      headerWord (.binary op) (flagTokens ρ t) d ++
        (originalAt a (k + (keys b).length) flags ++ originalAt b k flags) := by
  dsimp only
  rw [binary_frame_word]; exact binary_header op t _ ρ _

theorem choice_frame_tokens {n : Nat} (want : Bool) (t : Term n)
    (a : Original.Syntax (n+1+1)) (k : Nat) (ρ : Env n) :
    let d := k + (keys a).length
    originalAt (choiceFrame want t a) k ρ =
      headerWord (.quant want) (flagTokens ρ t) d ++ originalAt a k (push d (push (d+1) ρ)) := by
  let body := Original.Syntax.disj (choiceGuard want t) a
  have size : keys body = keys a := by
    change spine (combine .disj (prenex (Original.toCore (choiceGuard want t)))
      (prenex (Original.toCore a))) = keys a
    rw [spine_join]; cases want <;> rfl
  change originalAt body k (push (k + (keys body).length)
    (push (k + ((keys body).length + 1)) ρ)) = _
  rw [size, ← Nat.add_assoc k (keys a).length 1]
  dsimp only [body]
  rw [original_at_disj]; exact quant_header want t _ ρ _

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal.MatrixJoin.MatrixFrames
