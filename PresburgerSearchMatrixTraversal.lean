module

public import PresburgerSearchAtomicTemplate

/-! Input-driven physical traversal of a closed formula in prefix notation. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal

def again (n : Nat) : Bool → Sum (Fin (n+1)) Bool
  | true => .inl 0
  | false => .inr false

def poll (p : TapeMachine.Program) (s : TapeMachine.InputSymbol) (v : Option Bool) :
    TapeMachine.Action (p.states+1) :=
  match s with
  | .leftEnd => .move 0 v .right .stay
  | .rightEnd => .halt true
  | .token _ => .move p.start.succ v .stay .stay

def loop (p : TapeMachine.Program) : TapeMachine.Program where
  states := p.states+1
  start := 0
  transition q s v := Fin.cases (poll p s v)
    (fun r => branchAction Fin.succ (again p.states) v (p.transition r s v)) q

theorem node_rule (p : TapeMachine.Program) (q : Fin p.states) (s : TapeMachine.InputSymbol) (v : Option Bool) :
    (loop p).transition q.succ s v = branchAction Fin.succ (again p.states) v (p.transition q s v) := by
  rfl

private theorem poll_rule (p : TapeMachine.Program) (s : TapeMachine.InputSymbol) (v : Option Bool) :
    (loop p).transition (loop p).start s v = poll p s v := rfl

def writer := loop nodeWriter
theorem writer_states : writer.states = 3883 := rfl

abbrev Control (p : TapeMachine.Program) := Sum (Fin (p.states+1)) Bool
abbrev checkState (p : TapeMachine.Program) : Control p := .inl (loop p).start

private theorem poll_move (p : TapeMachine.Program) (w : Word) (ip dst x cap : Nat) (m : Memory)
    (q : Fin (p.states+1)) (d : TapeMachine.Motion)
    (rule : poll p (TapeMachine.scanInput w ip) (m x) = .move q (m x) d .stay)
    (shift : TapeMachine.shift ip d=dst) (fit : dst ≤ w.length+1) :
    FrameStack.Route (loop p) w cap (checkState p) ip x m (.inl q) dst x m := by
  intro tm pk lo hi
  refine ⟨1,pk,lo,hi,?_⟩
  rw [travel_one]
  change TapeMachine.perform w _ ((loop p).transition (loop p).start (TapeMachine.scanInput w ip) (m x)) = _
  rw [poll_rule,rule]
  change atCell _ (min (TapeMachine.shift ip d) (w.length+1)) x (tm+1) (max pk (x+1))
    (SearchCounter.put m x (m x)) = _
  rw [shift,min_eq_left fit,max_eq_left lo,SearchCounter.put_read]

theorem from_origin (p : TapeMachine.Program) (w : Word) (cap x : Nat) (m : Memory) :
    FrameStack.Route (loop p) w cap (checkState p) 0 x m (checkState p) 1 x m :=
  poll_move p w 0 1 x cap m (loop p).start .right rfl rfl (by omega)

theorem at_end (p : TapeMachine.Program) (w : Word) (cap x : Nat) (m : Memory) :
    FrameStack.Route (loop p) w cap (checkState p) (w.length+1) x m (.inr true) (w.length+1) x m := by
  intro tm pk lo hi
  refine ⟨1,pk,lo,hi,?_⟩
  rw [travel_one]
  change TapeMachine.perform w _ ((loop p).transition (loop p).start (TapeMachine.scanInput w (w.length+1)) (m x)) = _
  have endSym : TapeMachine.scanInput w (w.length+1) = .rightEnd := by simp [TapeMachine.scanInput]
  rw [poll_rule,endSym]; rfl

theorem one_call (p : TapeMachine.Program) (w : Word) (ip dst x y cap : Nat) (m u : Memory) (t : Tok)
    (fit : ip ≤ w.length+1) (seen : TapeMachine.scanInput w ip = .token t)
    (body : Service p w cap ip x m dst y u) :
    FrameStack.Route (loop p) w cap (checkState p) ip x m (checkState p) dst y u := by
  have enter := poll_move p w ip ip x cap m p.start.succ .stay (by rw [seen]; rfl) rfl fit
  apply FrameStack.follow enter
  intro tm pk lo hi
  obtain ⟨n,h,low,old,run⟩ := body tm pk lo hi
  have lifted := mapped_run p (loop p) Fin.succ (again p.states) (node_rule p) w n
    (beginAt p ip x tm pk m) fit lo (congrArg TapeMachine.Config.clock run)
  exact ⟨n,h,low,old,lifted.trans (congrArg (mapped Fin.succ (again p.states)) run)⟩

/-- One or more node calls, starting and ending at the endmarker test. -/
def Span (w : Word) (ip dst : Nat) (out : Word) : Prop :=
  ∀ (x cap : Nat) (m : Memory),
    globalBound (x+(ScanWriter.bits out).length) w.length ≤ cap →
    (∀ z, x ≤ z → z < globalBound (x+(ScanWriter.bits out).length) w.length → m z=none) →
    FrameStack.Route writer w cap (checkState nodeWriter) ip x m (checkState nodeWriter) dst
      (x+(ScanWriter.bits out).length) (deposit m x (ScanWriter.bits out))

private theorem lift_node (w out : Word) (ip dst : Nat) (t : Tok)
    (fit : ip ≤ w.length+1) (seen : TapeMachine.scanInput w ip = .token t)
    (body : Appends nodeWriter w ip dst out) : Span w ip dst out := by
  intro x cap m space clear
  exact one_call _ _ _ _ _ _ _ _ _ t fit seen (body x cap m space clear)

theorem span_append {w a b : Word} {ip mid dst : Nat} (first : Span w ip mid a) (rest : Span w mid dst b) :
    Span w ip dst (a++b) := by
  intro x cap m space clear
  let u := ScanWriter.bits a
  let v := ScanWriter.bits b
  have split : ScanWriter.bits (a++b) = u++v := ScanWriter.bits_append _ _
  rw [split,List.length_append,← Nat.add_assoc x u.length v.length] at space clear ⊢
  have small : globalBound (x+u.length) w.length ≤ globalBound (x+u.length+v.length) w.length := by
    unfold globalBound; omega
  have run := first x cap m (small.trans space) (fun z lo hi => clear z lo (lt_of_lt_of_le hi small))
  have more := rest (x+u.length) cap (deposit m x u) space (by
    intro z lo hi
    exact (deposit_out m x z u (Or.inr lo)).trans (clear z (by omega) hi))
  rw [deposit_append]
  exact FrameStack.follow run more

def ipAt (ss : List Side) := (before ss).length+1
abbrev WordsAt := List Side → Word → Word

def leafWord (w : Word) {n : Nat} (a b : Term n) (ss : List Side) (tail : Word) : Word :=
  let tag := flagWord (resolve ss (Encoding.encodeFormula (.eq a b)++tail))
  equivalenceWord tag (atomWord (rowAt w (before ss).length) a b)

def unaryWord {n : Nat} (k : HeadKind) (side : Side) (a : Original.Syntax n)
    (child : WordsAt) (ss : List Side) (tail : Word) : Word :=
  outputWord k ss (Encoding.encodeFormula a++tail) ++ child (side::ss) tail

def binaryWord {n : Nat} (op : Op) (a b : Original.Syntax n) (left right : WordsAt)
    (ss : List Side) (tail : Word) : Word :=
  let afterLeft := Encoding.encodeFormula b++tail
  outputWord (.binary op) ss (Encoding.encodeFormula a++afterLeft) ++
    (left (.onLeft op::ss) afterLeft ++ right (.onRight op a::ss) tail)

def matrixFrom (w : Word) : {n : Nat} → Original.Syntax n → WordsAt
  | _, .eq a b => leafWord w a b
  | _, .neg a => unaryWord .negation .underNeg a (matrixFrom w a)
  | _, .ex a => unaryWord (.quant true) (.quant true) a (matrixFrom w a)
  | _, .all a => unaryWord (.quant false) (.quant false) a (matrixFrom w a)
  | _, .conj a b => binaryWord .conj a b (matrixFrom w a) (matrixFrom w b)
  | _, .disj a b => binaryWord .disj a b (matrixFrom w a) (matrixFrom w b)
  | _, .imp a b => binaryWord .imp a b (matrixFrom w a) (matrixFrom w b)
  | _, .iff a b => binaryWord .iff a b (matrixFrom w a) (matrixFrom w b)

def Complete (f : Original.Syntax 0) {n : Nat} (a : Original.Syntax n) (parts : WordsAt) : Prop :=
  ∀ ss tail, Visit (Encoding.encodeFormula f) a ss tail →
    Span (Encoding.encodeFormula f) (ipAt ss) (ipAt ss+(Encoding.encodeFormula a).length) (parts ss tail)

private theorem header_span (k : HeadKind) (ss : List Side) (post w : Word)
    (split : w=before ss++(headToken k::post)) :
    Span w (ipAt ss) (ipAt ss+1) (outputWord k ss post) := by
  subst w
  have read := reads_segment [headToken k] post (before ss)
  exact lift_node (before ss++(headToken k::post)) (outputWord k ss post) (ipAt ss) (ipAt ss+1) (headToken k) ((Nat.le_succ (ipAt ss)).trans read.2.1)
    read.1 (node_at_header k ss post)

private theorem leaf_complete (f : Original.Syntax 0) {n : Nat} (a b : Term n) :
    Complete f (.eq a b) (leafWord (Encoding.encodeFormula f) a b) := by
  intro ss tail visit
  let w := Encoding.encodeFormula f
  let ins := Encoding.encodeFormula (.eq a b)
  have src : w=before ss++(ins++tail) := visit_split visit
  have read : Reads w (ipAt ss) ins := by rw [src]; exact reads_segment ins tail (before ss)
  have seen : TapeMachine.scanInput w (ipAt ss) = .token .eq := read.1
  have fit : ipAt ss ≤ w.length+1 := (Nat.le_succ (ipAt ss)).trans read.2.1
  exact lift_node w _ _ _ .eq fit seen (node_at_atom f a b ss tail visit)

private theorem unary_complete (f : Original.Syntax 0) {m n : Nat}
    (parent : Original.Syntax m) (a : Original.Syntax n) (k : HeadKind) (side : Side) (parts : WordsAt)
    (code : Encoding.encodeFormula parent = headToken k :: Encoding.encodeFormula a)
    (header : chunk side = [headToken k])
    (descend : ∀ ss tail, Visit (Encoding.encodeFormula f) parent ss tail →
      Visit (Encoding.encodeFormula f) a (side::ss) tail)
    (child : Complete f a parts) : Complete f parent (unaryWord k side a parts) := by
  intro ss tail visit
  let w := Encoding.encodeFormula f
  have split : w=before ss++(headToken k::(Encoding.encodeFormula a++tail)) := by
    simpa only [code,List.cons_append] using visit_split visit
  have head := header_span k ss _ w split
  have body := child (side::ss) tail (descend ss tail visit)
  have next : ipAt (side::ss)=ipAt ss+1 := by simp [ipAt,before,header]
  rw [next] at body
  have done := span_append head body
  have dst : ipAt ss+1+(Encoding.encodeFormula a).length = ipAt ss+(Encoding.encodeFormula parent).length := by
    rw [code,List.length_cons]; omega
  rw [dst] at done
  exact done

private theorem binary_complete (f : Original.Syntax 0) {n : Nat} (op : Op) (a b : Original.Syntax n)
    (left right : WordsAt) (ha : Complete f a left) (hb : Complete f b right) :
    Complete f (op.apply a b) (binaryWord op a b left right) := by
  intro ss tail visit
  let w := Encoding.encodeFormula f
  let aa := Encoding.encodeFormula a
  let bb := Encoding.encodeFormula b
  have code : Encoding.encodeFormula (op.apply a b) = headToken (.binary op)::(aa++bb) := by cases op <;> rfl
  have split : w=before ss++(headToken (.binary op)::(aa++(bb++tail))) := by
    simpa only [code,List.cons_append,List.append_assoc] using visit_split visit
  have head := header_span (.binary op) ss _ w split
  have l := ha (.onLeft op::ss) (bb++tail) (Visit.left op visit)
  have r := hb (.onRight op a::ss) tail (Visit.right op visit)
  have next : ipAt (.onLeft op::ss) = ipAt ss+1 := by simp [ipAt,before,chunk]
  have mid : ipAt (.onRight op a::ss) = ipAt ss+1+aa.length := by
    simp only [ipAt,before,chunk,List.length_append,List.length_cons,aa]; omega
  rw [next] at l
  rw [mid] at r
  have done := span_append head (span_append l r)
  have dst : ipAt ss+1+aa.length+bb.length = ipAt ss+(Encoding.encodeFormula (op.apply a b)).length := by
    rw [code,List.length_cons,List.length_append]; omega
  change Span w (ipAt ss) (ipAt ss+1+aa.length+bb.length) (binaryWord op a b left right ss tail) at done
  rw [dst] at done
  exact done

theorem subtree_run (f : Original.Syntax 0) {n : Nat} (a : Original.Syntax n) :
    Complete f a (matrixFrom (Encoding.encodeFormula f) a) := by
  induction a with
  | eq a b => exact leaf_complete f a b
  | neg a ih =>
    exact unary_complete f (.neg a) a .negation .underNeg _ rfl rfl (fun _ _ v => Visit.neg v) ih
  | ex a ih =>
    exact unary_complete f (.ex a) a (.quant true) (.quant true) _ rfl rfl (fun _ _ v => Visit.quant true v) ih
  | all a ih =>
    exact unary_complete f (.all a) a (.quant false) (.quant false) _ rfl rfl (fun _ _ v => Visit.quant false v) ih
  | conj a b ha hb => exact binary_complete f .conj a b _ _ ha hb
  | disj a b ha hb => exact binary_complete f .disj a b _ _ ha hb
  | imp a b ha hb => exact binary_complete f .imp a b _ _ ha hb
  | iff a b ha hb => exact binary_complete f .iff a b _ _ ha hb

def emittedMatrix (f : Original.Syntax 0) : Word := matrixFrom (Encoding.encodeFormula f) f [] []

theorem root_run (f : Original.Syntax 0) :
    let w := Encoding.encodeFormula f
    Appends writer w 1 (w.length+1) (emittedMatrix f) := by
  intro w x cap m space clear
  have ready := subtree_run f f [] [] (Visit.top f rfl)
  change Span w 1 (1+w.length) (emittedMatrix f) at ready
  rw [Nat.add_comm 1 w.length] at ready
  have body := ready x cap m space clear
  exact FrameStack.follow body (at_end nodeWriter w cap _ _)

/-- An end-to-end matrix append starting with the physical input head
at the left endmarker and the work head at any suitable output cursor. -/
theorem matrix_run (f : Original.Syntax 0) :
    let w := Encoding.encodeFormula f
    Appends writer w 0 (w.length+1) (emittedMatrix f) := by
  intro w x cap m space clear
  exact FrameStack.follow (from_origin nodeWriter w cap x m) (root_run f x cap m space clear)

theorem append_after (f : Original.Syntax 0) (prior : List Bool) (base : Memory) (start cap : Nat) :
    let w := Encoding.encodeFormula f
    let x := start+prior.length
    let bs := ScanWriter.bits (emittedMatrix f)
    globalBound (x+bs.length) w.length ≤ cap →
    (∀ z, x ≤ z → z < globalBound (x+bs.length) w.length → base z=none) →
    Service writer w cap 0 x (deposit base start prior) (w.length+1) (x+bs.length)
      (deposit base start (prior++bs)) := by
  intro w x bs space clear
  rw [deposit_append]
  exact matrix_run f x cap (deposit base start prior) space
    (fun z lo hi => (deposit_out base start z prior (Or.inr lo)).trans (clear z lo hi))

/-- Specialize the append contract to the existing compact prefix. -/
theorem after_prefix (f : Original.Syntax 0) (base : Memory) (start cap : Nat) :
    let w := Encoding.encodeFormula f
    let prefixBits := ScanWriter.bits (prefixWord w)
    let x := start+prefixBits.length
    let bs := ScanWriter.bits (emittedMatrix f)
    globalBound (x+bs.length) w.length ≤ cap →
    (∀ z, x ≤ z → z < globalBound (x+bs.length) w.length → base z=none) →
    Service writer w cap 0 x (deposit base start prefixBits) (w.length+1) (x+bs.length)
      (deposit base start (ScanWriter.bits (prefixWord w++emittedMatrix f))) := by
  intro w prefixBits x bs space clear
  rw [ScanWriter.bits_append]
  exact append_after f prefixBits base start cap space clear


theorem decoded_run (w : Word) (f : Original.Syntax 0) (valid : Encoding.decode 0 w=some f) :
    Appends writer w 0 (w.length+1) (emittedMatrix f) := by
  rw [← Encoding.decode_sound 0 w f valid]
  exact matrix_run f

theorem blank_run (f : Original.Syntax 0) :
    let w := Encoding.encodeFormula f
    let bs := ScanWriter.bits (emittedMatrix f)
    ∃ ticks peak, bs.length+1 ≤ peak ∧ peak ≤ globalBound bs.length w.length ∧
      travelRun writer w ticks (TapeMachine.initial writer) =
        atCell (.inr true) (w.length+1) bs.length ticks peak (deposit (fun _ => none) 0 bs) := by
  intro w bs
  let cap := globalBound bs.length w.length
  have space : globalBound (0+bs.length) w.length ≤ cap := by simpa only [Nat.zero_add] using (le_refl cap)
  have service := matrix_run f 0 cap (fun _ => none) space (by intro _ _ _; rfl)
  have room : 1 ≤ cap := by unfold cap globalBound; omega
  obtain ⟨ticks,pk,lo,hi,run⟩ := service 0 1 (by decide) room
  refine ⟨ticks,pk,?_,hi,?_⟩
  · simpa only [Nat.zero_add] using lo
  · let finalCfg (addr clock : Nat) : TapeMachine.Config writer.states :=
      atCell (.inr true) (w.length+1) addr clock pk (deposit (fun _ => none) 0 bs)
    have finish : finalCfg (0+bs.length) (0+ticks) = finalCfg bs.length ticks := by
      rw [Nat.zero_add bs.length, Nat.zero_add ticks]
    exact run.trans finish

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal
