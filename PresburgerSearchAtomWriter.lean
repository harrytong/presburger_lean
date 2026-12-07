module

public import PresburgerSearchPrefixWriter

/-! Physical production of the complete compact word for a closed equality
or one binder over an equality. Two input passes reuse a forward work head.
The atom-copy lemma also covers arbitrary open terms under a doubled index map. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter

def zeroTest : TapeMachine.Word := [.eq,.zero,.zero]

def beforeAtom : TapeMachine.Word := [.conj,.disj,.neg,.eq,.zero,.zero]

def guardBlock (want : Bool) : TapeMachine.Word :=
  [.ex,.all,.disj,.neg,.disj] ++ (if want then [.neg] else []) ++
    zeroTest ++ [.eq,.var,.indexEnd,.var,.indexStep,.indexEnd]

def clause (atom : TapeMachine.Word) : TapeMachine.Word :=
  beforeAtom ++ atom ++ [.disj,.neg] ++ atom ++ zeroTest

/-- The guard of a single source binder refers to the two innermost
target binders. The most recent source variable has target index zero. -/
def chunk (first : Bool) : Encoding.Token → TapeMachine.Word
  | .ex => if first then guardBlock true else []
  | .all => if first then guardBlock false else []
  | .eq => if first then beforeAtom ++ [.eq] else [.eq]
  | .indexStep => [.indexStep,.indexStep]
  | t => [t]

def collect (first : Bool) : TapeMachine.Word → TapeMachine.Word
  | [] => []
  | t::ts => chunk first t ++ collect first ts

def material (w : TapeMachine.Word) : TapeMachine.Word :=
  [.ex] ++ collect true w ++ [.disj,.neg] ++ collect false w ++ zeroTest

theorem collect_append (first : Bool) (a b : TapeMachine.Word) :
    collect first (a++b) = collect first a ++ collect first b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp only [List.cons_append,collect,ih,List.append_assoc]

theorem collect_index (first : Bool) (j : Nat) :
    collect first (Encoding.encodeIndex j) = Encoding.encodeIndex (2*j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1)=2*j+1+1 by omega]
    exact congrArg (fun rest => Encoding.Token.indexStep :: .indexStep :: rest) ih

/-- Every opening of a source binder inserts a candidate and a choice variable. -/
def Doubles {n m : Nat} (f : Fin n → Fin m) := ∀ i, (f i).val = 2*i.val

theorem under_choice_doubles {n m : Nat} (f : Fin n → Fin m) (h : Doubles f) :
    Doubles (underChoice f) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change (f j).val+1+1 = 2*(j.val+1)
    have e := h j
    omega

theorem collect_term {n m : Nat} (first : Bool) (f : Fin n → Fin m) (h : Doubles f) (a : Term n) :
    collect first (Encoding.encodeTerm a) = Encoding.encodeTerm (a.rename f) := by
  induction a with
  | zero => rfl
  | var i =>
    change Encoding.Token.var :: collect first (Encoding.encodeIndex i.val) =
      Encoding.Token.var :: Encoding.encodeIndex (f i).val
    rw [collect_index,h i]
  | succ a ih => exact congrArg (List.cons Encoding.Token.succ) ih
  | add a b ia ib =>
    change Encoding.Token.add :: collect first (Encoding.encodeTerm a ++ Encoding.encodeTerm b) =
      Encoding.Token.add :: (Encoding.encodeTerm (a.rename f) ++ Encoding.encodeTerm (b.rename f))
    rw [collect_append,ia,ib]

def atomWord {n : Nat} (a b : Term n) := Encoding.encodeFormula (.eq a b)

theorem pass_atom {n m : Nat} (first : Bool) (f : Fin n → Fin m) (h : Doubles f) (a b : Term n) :
    collect first (atomWord a b) =
      (if first then beforeAtom else []) ++ atomWord (a.rename f) (b.rename f) := by
  cases first <;>
    simp [atomWord,Encoding.encodeFormula,collect,chunk,collect_append,
      collect_term true f h,collect_term false f h,List.append_assoc]

theorem atom_material {n m : Nat} (a b : Term n) (f : Fin n → Fin m) (h : Doubles f) :
    material (atomWord a b) = Encoding.Token.ex :: clause (atomWord (a.rename f) (b.rename f)) := by
  unfold material
  rw [pass_atom true f h,pass_atom false f h]
  simp [clause,List.append_assoc]

theorem binder_material {n m : Nat} (want : Bool) (a b : Term n) (f : Fin n → Fin m) (h : Doubles f) :
    material (binderToken want :: atomWord a b) =
      Encoding.Token.ex :: (guardBlock want ++ clause (atomWord (a.rename f) (b.rename f))) := by
  change [.ex] ++ (chunk true (binderToken want) ++ collect true (atomWord a b)) ++ [.disj,.neg] ++
    (chunk false (binderToken want) ++ collect false (atomWord a b)) ++ zeroTest = _
  rw [pass_atom true f h,pass_atom false f h]
  cases want <;> simp [binderToken,chunk,clause,List.append_assoc]

def atomTree {n : Nat} (a b : Term n) : Tree n :=
  .binary .conj (.binary .disj (.neg (.atom .zero .zero)) (.atom a b))
    (.binary .disj (.neg (.atom a b)) (.atom .zero .zero))

theorem atom_tokens {n : Nat} (a b : Term n) : tokens (atomTree a b) = clause (atomWord a b) := by
  simp [atomTree,tokens,Op.token,Encoding.encodeFormula,Encoding.encodeTerm,
    clause,beforeAtom,atomWord,zeroTest,List.append_assoc]

def boundTree (want : Bool) (a b : Term 3) : Tree 3 :=
  let bit : Tree 3 := .atom .zero .zero
  let same : Tree 3 := .atom (.var 0) (.var 1)
  .binary .disj (.neg (.binary .disj (if want then .neg bit else bit) same)) (atomTree a b)

theorem bound_tokens (want : Bool) (a b : Term 3) :
    Encoding.Token.ex :: .all :: tokens (boundTree want a b) = guardBlock want ++ clause (atomWord a b) := by
  cases want <;> simp [boundTree,tokens,Op.token,Encoding.encodeFormula,
    Encoding.encodeTerm,Encoding.encodeIndex,guardBlock,atomTree,clause,beforeAtom,atomWord,zeroTest,List.append_assoc]

def rootMap : Fin 0 → Fin 1 := Fin.elim0

theorem root_doubles : Doubles rootMap := fun i => Fin.elim0 i

theorem ground_output (a b : Term 0) : material (atomWord a b) = searchWord (atomWord a b) := by
  let x := a.rename rootMap
  let y := b.rename rootMap
  have norm : searchWord (atomWord a b) = Encoding.Token.ex :: tokens (atomTree x y) := by
    rw [atomWord,searchWord,Encoding.decode_encode]; rfl
  rw [norm,atom_tokens]
  exact atom_material a b rootMap root_doubles

def singleWord (want : Bool) (a b : Term 1) := binderToken want :: atomWord a b

theorem single_output (want : Bool) (a b : Term 1) :
    material (singleWord want a b) = searchWord (singleWord want a b) := by
  let f := underChoice rootMap
  let x := a.rename f
  let y := b.rename f
  have double : Doubles f := under_choice_doubles rootMap root_doubles
  have norm : searchWord (singleWord want a b) =
      Encoding.Token.ex :: .ex :: .all :: tokens (boundTree want x y) := by
    have enc : singleWord want a b = Encoding.encodeFormula (bindSyntax want (.eq a b)) := by
      cases want <;> rfl
    rw [enc,searchWord,Encoding.decode_encode]
    cases want <;> rfl
  rw [norm,bound_tokens]
  exact binder_material want a b f double

def symbols (first : Bool) : TapeMachine.InputSymbol → TapeMachine.Word
  | .leftEnd => if first then [.ex] else [.disj,.neg]
  | .rightEnd => if first then [] else zeroTest
  | .token t => chunk first t

def tableFor (first : Bool) : BlockWriter.Table where
  word := symbols first
  cap := 60
  bound := by
    intro s
    cases s with
    | token t => cases first <;> cases t <;> decide
    | leftEnd => cases first <;> decide
    | rightEnd => cases first <;> decide

def passes : DispatchWriter.Schedule := ⟨[tableFor true],tableFor false⟩
def producer := DispatchWriter.program passes

theorem producer_states : producer.states=124 := rfl

theorem suffix_render (first : Bool) (w : TapeMachine.Word) :
    BlockWriter.suffixWord (tableFor first) w = collect first w ++ symbols first .rightEnd := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    change chunk first t ++ BlockWriter.suffixWord (tableFor first) w = _
    rw [ih]
    simp only [collect,List.append_assoc]

theorem written_word (w : TapeMachine.Word) :
    DispatchWriter.words passes.last w passes.passes = material w := by
  change (symbols true .leftEnd ++ BlockWriter.suffixWord (tableFor true) w) ++
    (symbols false .leftEnd ++ BlockWriter.suffixWord (tableFor false) w) = _
  simp [suffix_render,symbols,material,List.append_assoc]

def writerTime (w : TapeMachine.Word) := 4*(material w).length+3*w.length+5

theorem produce (w : TapeMachine.Word) :
    TapeMachine.after producer w (writerTime w) = TwoPass.view (.inr true) (w.length+1)
      (ScanWriter.bits (material w)) (writerTime w) := by
  have time := DispatchWriter.duration_exact passes.last w passes.passes
  rw [written_word] at time
  change DispatchWriter.duration passes.last w passes.passes =
    4*(material w).length+1*(2*w.length+3)+w.length+2 at time
  have e : DispatchWriter.duration passes.last w passes.passes=writerTime w := by
    rw [time]; unfold writerTime; omega
  simpa only [e,written_word,producer] using DispatchWriter.schedule_run passes w

theorem produce_halts (w : TapeMachine.Word) :
    TapeMachine.Halts producer w true (writerTime w) (4*(material w).length+1) := by
  unfold TapeMachine.Halts
  rw [produce]
  exact ⟨rfl,rfl,congrArg (·+1) (ScanWriter.bits_length (material w))⟩

theorem collected_length (w : TapeMachine.Word) :
    (collect true w).length + (collect false w).length ≤ 15*w.length := by
  induction w with
  | nil => decide
  | cons t w ih =>
    have cap : (chunk true t).length + (chunk false t).length ≤ 15 := by
      cases t <;> decide
    simp only [collect,List.length_append,List.length_cons]
    omega

theorem material_length (w : TapeMachine.Word) : (material w).length ≤ 15*w.length+6 := by
  have h := collected_length w
  simp only [material,zeroTest,List.length_append,List.length_cons,List.length_nil]
  omega

theorem writer_bounds (w : TapeMachine.Word) :
    writerTime w ≤ 63*w.length+29 ∧ 4*(material w).length+1 ≤ 60*w.length+25 := by
  have h := material_length w
  unfold writerTime
  constructor <;> omega

def Supported (w : TapeMachine.Word) : Prop :=
  (∃ (a b : Term 0), w=atomWord a b) ∨ (∃ (want : Bool) (a b : Term 1), w=singleWord want a b)

theorem complete_image {w : TapeMachine.Word} (h : Supported w) : material w=searchWord w := by
  rcases h with ⟨a,b,rfl⟩ | ⟨want,a,b,rfl⟩
  · exact ground_output a b
  · exact single_output want a b

def decider := OutputLink.pipeline producer nodeMachine

theorem original_run (w : TapeMachine.Word) (h : Supported w) :
    let S := nodeBound w.length
    ∃ t peak b, TapeMachine.Halts decider w b t peak ∧
      peak ≤ 2*(4*(S*(S+1))+1+budget S) ∧ (b=true ↔ SourceTrue w) := by
  have imageRun := produce w
  rw [complete_image h] at imageRun
  exact linked_search producer w (writerTime w) (w.length+1)
    (MarkedWriter.schedule_forward passes) imageRun

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter
