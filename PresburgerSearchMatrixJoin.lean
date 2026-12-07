module

public import PresburgerSearchMatrixTraversal

/-! Token-level matrix composition under prenex conversion. An environment
assigns each free variable its final de Bruijn index in the output matrix.
The trailing count records binders from subtrees to the right. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal.MatrixJoin

open Yasuhara.Preprocessing

def termWordAt {n : Nat} (ρ : Env n) : Term n → TapeMachine.Word
  | .zero => [.zero]
  | .var i => .var :: Encoding.encodeIndex (ρ i)
  | .succ t => .succ :: termWordAt ρ t
  | .add a b => .add :: (termWordAt ρ a ++ termWordAt ρ b)

theorem term_word_rename {n m : Nat} (f : Fin n → Fin m) (ρ : Env m) (t : Term n) :
    termWordAt ρ (t.rename f) = termWordAt (fun i => ρ (f i)) t := by
  induction t <;> simp_all only [Term.rename, termWordAt]

theorem term_word_val {n : Nat} (t : Term n) :
    termWordAt Fin.val t = Encoding.encodeTerm t := by
  induction t <;> simp_all only [termWordAt, Encoding.encodeTerm]

/-- Render the original signature. The packing theorem below requires
`allowedMatrix`, which excludes the two extended arithmetic atoms. -/
def qfWordAt {n : Nat} (ρ : Env n) : QF n → TapeMachine.Word
  | .atom (.eq s t) => .eq :: (termWordAt ρ s ++ termWordAt ρ t)
  | .atom (.lt _ _) | .atom (.cong _ _ _ _) => []
  | .top => [.eq, .zero, .zero]
  | .bot => [.neg, .eq, .zero, .zero]
  | .neg a => .neg :: qfWordAt ρ a
  | .conj a b => .conj :: (qfWordAt ρ a ++ qfWordAt ρ b)
  | .disj a b => .disj :: (qfWordAt ρ a ++ qfWordAt ρ b)

theorem qf_word_rename {n m : Nat} (f : Fin n → Fin m) (ρ : Env m) (a : QF n) :
    qfWordAt ρ (renameQF f a) = qfWordAt (fun i => ρ (f i)) a := by
  induction a with
  | atom s => cases s <;> simp only [renameQF, renameAtom, qfWordAt, term_word_rename]
  | top | bot => rfl
  | neg a ih => exact congrArg (List.cons _) ih
  | conj a b ia ib | disj a b ia ib => simp only [renameQF, qfWordAt, ia, ib]

theorem qf_word_pack {n : Nat} (a : QF n) (ok : allowedMatrix a) :
    qfWordAt Fin.val a = tokens (packMatrix a ok) := by
  induction a with
  | atom s =>
    cases s with
    | eq s t =>
      change Encoding.Token.eq :: (termWordAt Fin.val s ++ termWordAt Fin.val t) =
        .eq :: (Encoding.encodeTerm s ++ Encoding.encodeTerm t)
      rw [term_word_val, term_word_val]
    | lt _ _ => exact False.elim ok
    | cong _ _ _ _ => exact False.elim ok
  | top | bot => rfl
  | neg a ih => exact congrArg (List.cons _) (ih ok)
  | conj a b ia ib | disj a b ia ib =>
    simp only [qfWordAt, packMatrix, tokens, ia ok.1, ib ok.2]; rfl

def matrixAt : {n : Nat} → Prenex n → Nat → Env n → TapeMachine.Word
  | _, .matrix q, _, ρ => qfWordAt ρ q
  | _, .ex p, k, ρ => matrixAt p k (push (k + (spine p).length) ρ)
  | _, .all p, k, ρ => matrixAt p k (push (k + (spine p).length) ρ)

theorem matrix_at_rename : {n m : Nat} → (f : Fin n → Fin m) → (p : Prenex n) →
    (k : Nat) → (ρ : Env m) → matrixAt (p.rename f) k ρ = matrixAt p k (fun i => ρ (f i))
  | _, _, f, .matrix a, _, ρ => qf_word_rename f ρ a
  | _, _, f, .ex p, k, ρ => by
    simp only [Prenex.rename, matrixAt, spine_rename]
    rw [matrix_at_rename (liftMap f) p, push_liftMap]
  | _, _, f, .all p, k, ρ => by
    simp only [Prenex.rename, matrixAt, spine_rename]
    rw [matrix_at_rename (liftMap f) p, push_liftMap]

def joinToken : Join → Encoding.Token
  | .conj => .conj
  | .disj => .disj

theorem matrix_at_combine_matrix (op : Join) : {n : Nat} → (a : QF n) → (b : Prenex n) →
    (k : Nat) → (ρ : Env n) →
    matrixAt (combineMatrix op a b) k ρ = joinToken op :: (qfWordAt ρ a ++ matrixAt b k ρ)
  | _, a, .matrix b, _, _ => by cases op <;> rfl
  | _, a, .ex b, k, ρ => by
    simp only [combineMatrix, matrixAt, spine_matrix]
    rw [matrix_at_combine_matrix op (renameQF Fin.succ a) b, qf_word_rename]; rfl
  | _, a, .all b, k, ρ => by
    simp only [combineMatrix, matrixAt, spine_matrix]
    rw [matrix_at_combine_matrix op (renameQF Fin.succ a) b, qf_word_rename]; rfl

/-- Left binders precede right binders in the prefix. Consequently every
binder local to the left matrix acquires the extra right-prefix offset. -/
theorem matrix_at_combine (op : Join) : {n : Nat} → (a b : Prenex n) → (k : Nat) → (ρ : Env n) →
    matrixAt (combine op a b) k ρ =
      joinToken op :: (matrixAt a (k + (spine b).length) ρ ++ matrixAt b k ρ)
  | _, .matrix a, b, k, ρ => matrix_at_combine_matrix op a b k ρ
  | _, .ex a, b, k, ρ => by
    simp only [combine, matrixAt, spine_join, List.length_append, spine_rename]
    rw [matrix_at_combine op a (b.rename Fin.succ), spine_rename, matrix_at_rename]
    have shift : k + ((spine a).length + (spine b).length) =
        k + (spine b).length + (spine a).length := by omega
    simp only [shift, push_succ]
  | _, .all a, b, k, ρ => by
    simp only [combine, matrixAt, spine_join, List.length_append, spine_rename]
    rw [matrix_at_combine op a (b.rename Fin.succ), spine_rename, matrix_at_rename]
    have shift : k + ((spine a).length + (spine b).length) =
        k + (spine b).length + (spine a).length := by omega
    simp only [shift, push_succ]

def outerRanks {n : Nat} (k : Nat) : Env n := fun i => k + i.val

theorem push_outer_ranks {n : Nat} (k : Nat) :
    push k (outerRanks (n := n) (k+1)) = outerRanks k := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change k = k + 0
    omega
  · change k + 1 + j.val = k + (j.val + 1)
    omega

theorem matrix_at_pack : {n : Nat} → (p : Prenex n) → (ok : allowedPrefix p) →
    matrixAt p 0 (outerRanks (spine p).length) = matrixWord (packPrefix p ok)
  | n, .matrix a, ok => by
    change qfWordAt (outerRanks 0) a = tokens (packMatrix a ok)
    have h : outerRanks (n := n) 0 = (Fin.val : Fin n → Nat) := by
      funext i
      exact Nat.zero_add i.val
    rw [h]
    exact qf_word_pack a ok
  | _, .ex p, ok => by
    simpa only [matrixAt, spine, List.length_cons, Nat.zero_add, push_outer_ranks,
      packPrefix, matrixWord] using (show matrixAt p 0 (outerRanks (spine p).length) =
      matrixWord (packPrefix p ok) from matrix_at_pack p ok)
  | _, .all p, ok => by
    simpa only [matrixAt, spine, List.length_cons, Nat.zero_add, push_outer_ranks,
      packPrefix, matrixWord] using (matrix_at_pack p ok)

def originalAt {n : Nat} (a : Original.Syntax n) (k : Nat) (ρ : Env n) :=
  matrixAt (prenex (Original.toCore a)) k ρ

theorem original_at_conj {n : Nat} (a b : Original.Syntax n) (k : Nat) (ρ : Env n) :
    originalAt (.conj a b) k ρ =
      .conj :: (originalAt a (k + (keys b).length) ρ ++ originalAt b k ρ) :=
  matrix_at_combine .conj (prenex (Original.toCore a)) (prenex (Original.toCore b)) k ρ

theorem original_at_disj {n : Nat} (a b : Original.Syntax n) (k : Nat) (ρ : Env n) :
    originalAt (.disj a b) k ρ =
      .disj :: (originalAt a (k + (keys b).length) ρ ++ originalAt b k ρ) :=
  matrix_at_combine .disj (prenex (Original.toCore a)) (prenex (Original.toCore b)) k ρ

theorem conj_keys {n : Nat} (a b : Original.Syntax n) :
    keys (.conj a b) = keys a ++ keys b :=
  spine_join .conj (prenex (Original.toCore a)) (prenex (Original.toCore b))

/-- The local flag constraint of the compact binary constructor, before its
two recursive operands are attached. -/
def binaryHead {n : Nat} (op : Op) (t : Term n) : Original.Syntax (n+1+1) :=
  .iff (Compact.flag (t.rename twice))
    (op.apply (Compact.flag (.var (0 : Fin (n+1)).succ)) (Compact.flag (.var 0)))

theorem binary_head_keys {n : Nat} (op : Op) (t : Term n) :
    keys (binaryHead op t) = [] := by cases op <;> rfl

/-- Exact matrix of a compact binary frame with arbitrary quantified children.
The two flags sit immediately outside all binders contributed by the children. -/
theorem binary_frame_word {n : Nat} (op : Op) (t : Term n) (a b : Original.Syntax (n+1+1))
    (k : Nat) (ρ : Env n) :
    let d := k + ((keys a).length + (keys b).length)
    let flags := push d (push (d+1) ρ)
    originalAt (binaryFrame op t a b) k ρ =
      .conj :: (originalAt (binaryHead op t) d flags ++
        (.conj :: (originalAt a (k + (keys b).length) flags ++ originalAt b k flags))) := by
  let body := Original.Syntax.conj (binaryHead op t) (.conj a b)
  have size : (keys body).length = (keys a).length + (keys b).length := by
    simp only [body, conj_keys, binary_head_keys, List.nil_append, List.length_append]
  change originalAt body k (push (k + (keys body).length)
    (push (k + ((keys body).length + 1)) ρ)) = _
  rw [size, ← Nat.add_assoc k ((keys a).length + (keys b).length) 1]
  dsimp only [body]
  rw [original_at_conj, original_at_conj a b, conj_keys a b, List.length_append]

theorem normalized_matrix_word {n : Nat} (a : Original.Syntax n) :
    matrixWord (normalized a) = originalAt a 0 (outerRanks (keys a).length) :=
  (matrix_at_pack (prenex (Original.toCore a)) (original_signature a)).symm

/-- A word equation on the same compact conversion used as input to search. -/
theorem search_word_at (w : TapeMachine.Word) (a : Original.Syntax 0)
    (valid : Encoding.decode 0 w = some a) :
    searchWord w = prefixWord w ++ originalAt (underRoot a) 0 (outerRanks (keys (underRoot a)).length) := by
  rw [converted_split w a valid, normalized_matrix_word]

/-- Cancel the verified prefix on the actual traversal output. This reduces
the whole-word identification to one equality on the closed source matrix. -/
theorem traversal_word_iff (f : Original.Syntax 0) :
    let w := Encoding.encodeFormula f
    prefixWord w ++ emittedMatrix f = searchWord w ↔
      emittedMatrix f = originalAt (underRoot f) 0 (outerRanks (keys (underRoot f)).length) := by
  intro w
  have valid : Encoding.decode 0 w = some f := Encoding.decode_encode f
  rw [search_word_at w f valid]
  simp

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal.MatrixJoin
