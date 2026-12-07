module

public import PresburgerSearchConstructorHeader

/-! Physical emission of the normalized equivalence at an equality occurrence. -/

set_option backward.privateInPublic true
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate

def operandSymbol : TapeMachine.InputSymbol → Bool
  | .token .zero | .token .succ | .token .add | .token .var
  | .token .indexStep | .token .indexEnd => true
  | _ => false

def direction (forward : Bool) : TapeMachine.Motion := if forward then .right else .left

/-- Leave the boundary first, so a sibling equality immediately after an
atom cannot be mistaken for that atom's own initial equality. -/
def shuttle (forward : Bool) : TapeMachine.Program where
  states := 2
  start := 0
  transition q sym v :=
    if (decide (q.val = 0) || operandSymbol sym) then .move 1 v (direction forward) .stay else .halt true

private abbrev Leg (forward : Bool) (w : Word) (cap x : Nat) (m : Memory) (q : Fin 2)
    (ip : Nat) (r : Fin 2) (dst : Nat) :=
  FrameStack.Route (shuttle forward) w cap (.inl q) ip x m (.inl r) dst x m

private theorem move (forward : Bool) (w : Word) (cap x : Nat) (m : Memory) (q : Fin 2) (ip dst : Nat)
    (rule : (shuttle forward).transition q (TapeMachine.scanInput w ip) (m x) =
      .move (1 : Fin 2) (m x) (direction forward) .stay)
    (shift : TapeMachine.shift ip (direction forward) = dst) (fit : dst ≤ w.length+1) :
    Leg forward w cap x m q ip 1 dst := by
  intro tm pk low old
  refine ⟨1,pk,low,old,?_⟩
  rw [travel_one]
  change TapeMachine.perform w _ ((shuttle forward).transition q (TapeMachine.scanInput w ip) (m x)) = _
  rw [rule]
  change atCell _ (min (TapeMachine.shift ip (direction forward)) (w.length+1)) x
    (tm+1) (max pk (x+1)) (SearchCounter.put m x (m x)) = _
  rw [shift,min_eq_left fit,max_eq_left low,SearchCounter.put_read]

private theorem halt (forward : Bool) (w : Word) (cap x pos : Nat) (m : Memory)
    (stop : operandSymbol (TapeMachine.scanInput w pos) = false) :
    FrameStack.Route (shuttle forward) w cap (.inl (1 : Fin 2)) pos x m (.inr true) pos x m := by
  intro tm pk lo hi
  refine ⟨1,pk,lo,hi,?_⟩
  rw [travel_one]
  change TapeMachine.perform w _ ((shuttle forward).transition (1 : Fin 2) (TapeMachine.scanInput w pos) (m x)) = _
  simp [shuttle,stop,TapeMachine.perform,atCell]

private theorem cross_terms (w : Word) (cap x : Nat) (m : Memory) (xs : Word) (p : Nat)
    (read : Reads w (p+1) xs) (quiet : ∀ t ∈ xs, operandSymbol (.token t)=true) :
    Leg true w cap x m 1 (p+1) 1 (p+xs.length+1) ∧
    Leg false w cap x m 1 (p+xs.length) 1 p := by
  induction xs generalizing p with
  | nil =>
    constructor <;> intro tm pk lo hi <;> exact ⟨0,pk,lo,hi,rfl⟩
  | cons t ts ih =>
    obtain ⟨seen,fit,tail⟩ := read
    have active : operandSymbol (TapeMachine.scanInput w (p+1)) = true := by rw [seen]; exact quiet t (by simp)
    have right := move true w cap x m 1 (p+1) (p+1+1) (by simp [shuttle,active]) rfl fit
    have left := move false w cap x m 1 (p+1) p (by simp [shuttle,active]) rfl (by omega)
    obtain ⟨go,back⟩ := ih (p+1) tail (fun tok h => quiet tok (List.mem_cons_of_mem _ h))
    have dist : p+(t::ts).length = p+1+ts.length := by rw [List.length_cons]; omega
    rw [dist]
    exact ⟨FrameStack.follow right go,FrameStack.follow back left⟩

private theorem index_quiet (j : Nat) : ∀ t ∈ Encoding.encodeIndex j, operandSymbol (.token t)=true := by
  induction j with
  | zero => intro t h; simp [Encoding.encodeIndex] at h; subst t; rfl
  | succ j ih =>
    intro t h
    change t ∈ Encoding.Token.indexStep :: Encoding.encodeIndex j at h
    rcases List.mem_cons.mp h with same | tail
    · subst t; rfl
    · exact ih t tail

theorem term_quiet {n : Nat} (a : Term n) : ∀ t ∈ Encoding.encodeTerm a, operandSymbol (.token t)=true := by
  induction a with
  | zero => intro t h; simp [Encoding.encodeTerm] at h; subst t; rfl
  | var i =>
    intro t h
    rcases List.mem_cons.mp h with same | tail
    · subst t; rfl
    · exact index_quiet i.val t tail
  | succ a ih =>
    intro t h
    rcases List.mem_cons.mp h with same | tail
    · subst t; rfl
    · exact ih t tail
  | add a b ha hb =>
    intro t h
    rcases List.mem_cons.mp h with same | tail
    · subst t; rfl
    · rcases List.mem_append.mp tail with h | h
      · exact ha t h
      · exact hb t h

def nextStop : Word → Bool
  | [] => true
  | t::_ => !(operandSymbol (.token t))

theorem next_stop_encoded {n : Nat} (f : Original.Syntax n) (tail : Word) :
    nextStop (Encoding.encodeFormula f++tail)=true := by cases f <;> rfl

theorem visited_tail {w : Word} {n : Nat} {a : Original.Syntax n} {ss : List Side} {tail : Word}
    (visit : Visit w a ss tail) : nextStop tail=true := by
  induction visit with
  | top => rfl
  | neg _ ih => exact ih
  | quant _ _ ih => exact ih
  | left op v ih => exact next_stop_encoded _ _
  | right op v ih => exact ih

private theorem stop_at (pre tail : Word) (good : nextStop tail=true) :
    operandSymbol (TapeMachine.scanInput (pre++tail) (pre.length+1))=false := by
  cases tail with
  | nil => simp [TapeMachine.scanInput,operandSymbol]
  | cons t ts =>
    have seen : TapeMachine.scanInput (pre++(t::ts)) (pre.length+1) = .token t := (reads_segment [t] ts pre).1
    rw [seen]
    cases t <;> first | rfl | cases good

private theorem boundary_of_stop (sym : TapeMachine.InputSymbol) (quiet : operandSymbol sym=false) :
    boundary sym=true := by
  cases sym with
  | leftEnd => rfl
  | rightEnd => rfl
  | token t => cases t <;> first | rfl | cases quiet

theorem shuttle_atom {n : Nat} (a b : Term n) (w pre tail : Word) (cap x : Nat) (m : Memory)
    (src : w=pre++(Encoding.encodeFormula (.eq a b)++tail)) (good : nextStop tail=true) :
    let ip := pre.length+1
    let dst := ip+(Encoding.encodeFormula (.eq a b)).length
    Service (shuttle true) w cap ip x m dst x m ∧ Service (shuttle false) w cap dst x m ip x m := by
  intro ip dst
  let xs := Encoding.encodeTerm a ++ Encoding.encodeTerm b
  let atom := Encoding.encodeFormula (.eq a b)
  have src' : w=(pre++atom)++tail := by simpa only [List.append_assoc,atom] using src
  have pos : dst=(pre++atom).length+1 := by
    change pre.length+1+atom.length = (pre++atom).length+1
    rw [List.length_append]; omega
  have lastPos : dst=ip+xs.length+1 := by
    change ip+(xs.length+1)=ip+xs.length+1
    omega
  have read : Reads w ip (.eq::xs) := by rw [src]; exact reads_segment atom tail pre
  have goodEnd : operandSymbol (TapeMachine.scanInput w dst)=false := by rw [src',pos]; exact stop_at _ _ good
  have goodHead : operandSymbol (TapeMachine.scanInput w ip)=false := by rw [read.1]; rfl
  have legal : dst ≤ w.length+1 := by rw [pos,src']; simp only [List.length_append]; omega
  have right := move true w cap x m 0 ip (ip+1) rfl rfl read.2.1
  have left := move false w cap x m 0 dst (ip+xs.length) rfl (by rw [lastPos]; rfl) (by omega)
  obtain ⟨fwd,rev⟩ := cross_terms w cap x m xs ip read.2.2 (by
    intro t h
    rcases List.mem_append.mp h with h | h
    · exact term_quiet a t h
    · exact term_quiet b t h)
  rw [← lastPos] at fwd
  exact ⟨FrameStack.follow right (FrameStack.follow fwd (halt true w cap x dst m goodEnd)),
    FrameStack.follow left (FrameStack.follow rev (halt false w cap x ip m goodHead))⟩

/-- A word appender with arbitrary incoming peak and a local scratch interval
above the output cursor. The interval is independent of the caller's cap. -/
def Appends (p : TapeMachine.Program) (w : Word) (ip dst : Nat) (out : Word) : Prop :=
  ∀ (x cap : Nat) (m : Memory),
    globalBound (x+(ScanWriter.bits out).length) w.length ≤ cap →
    (∀ z, x ≤ z → z < globalBound (x+(ScanWriter.bits out).length) w.length → m z=none) →
    Service p w cap ip x m dst (x+(ScanWriter.bits out).length) (deposit m x (ScanWriter.bits out))

theorem join_appenders {p q : TapeMachine.Program} {w a b : Word} {ip mid dst : Nat}
    (fit : ip ≤ w.length+1) (one : Appends p w ip mid a) (two : Appends q w mid dst b) :
    Appends (sequence p q) w ip dst (a++b) := by
  intro x cap m space clear
  let u := ScanWriter.bits a
  let v := ScanWriter.bits b
  have split : ScanWriter.bits (a++b) = u++v := ScanWriter.bits_append _ _
  rw [split,List.length_append,← Nat.add_assoc x u.length v.length] at space clear ⊢
  have small : globalBound (x+u.length) w.length ≤ globalBound (x+u.length+v.length) w.length := by
    unfold globalBound; omega
  have run := one x cap m (small.trans space) (fun z lo hi => clear z lo (lt_of_lt_of_le hi small))
  have more := two (x+u.length) cap (deposit m x u) space (by
    intro z lo hi
    exact (deposit_out m x z u (Or.inr lo)).trans (clear z (by omega) hi))
  rw [deposit_append]
  exact join_service fit run more

private theorem literal_spec (t : Tok) (w : Word) (ip : Nat) (fit : ip ≤ w.length+1) :
    Appends (literal t) w ip ip [t] := by
  intro x cap m space _
  have size : (ScanWriter.bits [t]).length=4 := ScanWriter.bits_length _
  have bitsEq : ScanWriter.bits [t] = ScanWriter.nibble t := List.append_nil _
  rw [size, bitsEq]
  exact literal_run t w ip x cap m fit (by unfold globalBound at space; omega)

inductive Fragment where
  | token (t : Tok)
  | flag
  | equality

def schedule : List Fragment := [.token .conj,.token .disj,.token .neg,.flag,.equality,
  .token .disj,.token .neg,.equality,.flag]

def singleProgram : Fragment → TapeMachine.Program
  | .token t => literal t
  | .flag => ChildReturn.writer
  | .equality => sequence RenamedAtom.writer (shuttle false)

def writePieces : List Fragment → TapeMachine.Program
  | [] => shuttle true
  | i::rest => sequence (singleProgram i) (writePieces rest)

def fragmentWord (tag atom : Word) : Fragment → Word
  | .token t => [t]
  | .flag => tag
  | .equality => atom

def piecesWord (tag atom : Word) : List Fragment → Word
  | [] => []
  | i::rest => fragmentWord tag atom i ++ piecesWord tag atom rest

theorem equivalence_tokens (tag atom : Word) :
    piecesWord tag atom schedule = equivalenceWord tag atom := by
  simp [schedule,piecesWord,fragmentWord,equivalenceWord,List.append_assoc]

def writer := writePieces schedule
theorem writer_states : writer.states=523 := rfl

private theorem pieces_run (ls : List Fragment) (w tag atom : Word) (ip dst : Nat)
    (fit : ip ≤ w.length+1)
    (flagRun : Appends ChildReturn.writer w ip ip tag)
    (atomRun : Appends (sequence RenamedAtom.writer (shuttle false)) w ip ip atom)
    (endRun : Appends (shuttle true) w ip dst []) :
    Appends (writePieces ls) w ip dst (piecesWord tag atom ls) := by
  induction ls with
  | nil => exact endRun
  | cons i rest ih =>
    refine join_appenders (p:=singleProgram i) (a:=fragmentWord tag atom i) (b:=piecesWord tag atom rest) fit ?_ ih
    cases i with
    | token t => exact literal_spec t w ip fit
    | flag => exact flagRun
    | equality => exact atomRun

/-- At a typed equality occurrence the writer emits both implications and
ends just after the two source terms. -/
theorem write_at_atom (f : Original.Syntax 0) {n : Nat} (a b : Term n) (ss : List Side) (tail : Word)
    (visit : Visit (Encoding.encodeFormula f) (.eq a b) ss tail) :
    let w := Encoding.encodeFormula f
    let pre := before ss
    let ip := pre.length+1
    let ins := Encoding.encodeFormula (.eq a b)
    let tag := flagWord (resolve ss (ins++tail))
    let atom := atomWord (rowAt w pre.length) a b
    Appends writer w ip (ip+ins.length) (equivalenceWord tag atom) := by
  intro w pre ip ins tag atom
  let dst := ip+ins.length
  have src : w=pre++(ins++tail) := visit_split visit
  have word : w=(pre++ins)++tail := by simpa only [List.append_assoc] using src
  have pos : dst=(pre++ins).length+1 := by change pre.length+1+ins.length=(pre++ins).length+1; rw [List.length_append]; omega
  have fit : ip ≤ w.length+1 := by change pre.length+1 ≤ w.length+1; rw [src]; simp only [List.length_append]; omega
  have stop : boundary (TapeMachine.scanInput w dst)=true := by
    apply boundary_of_stop
    rw [word,pos]
    exact stop_at _ _ (visited_tail visit)
  have flagRun : Appends ChildReturn.writer w ip ip tag := by
    intro x cap m space clear
    have small : globalBound x w.length ≤ globalBound (x+(ScanWriter.bits tag).length) w.length := by unfold globalBound; omega
    exact ChildReturn.write_at_child visit x cap m (small.trans space)
      (fun z lo hi => clear z lo (lt_of_lt_of_le hi small))
  have atomRun : Appends (sequence RenamedAtom.writer (shuttle false)) w ip ip atom := by
    intro x cap m space clear
    let d := (ScanWriter.bits atom).length
    let localCap := x+d+10*w.length+10
    have room : localCap < globalBound (x+d) w.length := by unfold localCap globalBound; omega
    have entryRoom : x+1 ≤ localCap := by unfold localCap; omega
    have lift := RenamedAtom.larger_cap entryRoom
      (room.le.trans space) (RenamedAtom.append_atom f a b pre tail x localCap m src stop le_rfl
        (fun z lo hi => clear z lo (lt_of_le_of_lt hi room)))
    have back := (shuttle_atom a b w pre tail cap (x+d) (deposit m x (ScanWriter.bits atom)) src (visited_tail visit)).2
    exact join_service fit lift back
  have endRun : Appends (shuttle true) w ip dst [] := by
    intro x cap m _ _
    exact (shuttle_atom a b w pre tail cap x m src (visited_tail visit)).1
  rw [← equivalence_tokens]
  exact pieces_run schedule w tag atom ip dst fit flagRun atomRun endRun

/-- Express the leaf with the capture-avoiding term renaming represented
by this occurrence row. -/
theorem renamed_leaf {n k : Nat} (row : List Bool) (rho : Fin n → Fin k) (rep : Represents row rho)
    (tag : Word) (a b : Term n) :
    equivalenceWord tag (atomWord row a b) =
    equivalenceWord tag (Encoding.encodeFormula (.eq (Term.rename rho a) (Term.rename rho b))) :=
  congrArg (equivalenceWord tag) (atom_rename row rho rep a b)

def nodeWriter := choose (observe .eq) writer ConstructorHeader.writer

theorem node_states : nodeWriter.states = 3882 := rfl

private theorem select_node {p : TapeMachine.Program} {w out : Word} {ip dst : Nat} (fit : ip ≤ w.length+1)
    (client : (if TapeMachine.scanInput w ip = .token .eq then writer else ConstructorHeader.writer) = p)
    (body : Appends p w ip dst out) : Appends nodeWriter w ip dst out := by
  intro x cap m space clear
  let yes := decide (TapeMachine.scanInput w ip = .token .eq)
  have test : FrameStack.Route (observe .eq) w cap (.inl (observe .eq).start) ip x m (.inr yes) ip x m := by
    intro tm pk lo hi
    exact ⟨1,pk,lo,hi,by rw [travel_one]; rfl⟩
  apply choose_run (observe .eq) writer ConstructorHeader.writer fit fit test
  have chosen : (if yes then writer else ConstructorHeader.writer) = p := by
    by_cases hit : TapeMachine.scanInput w ip = .token .eq <;> simpa [yes,hit] using client
  rw [chosen]
  exact body x cap m space clear

theorem node_at_atom (f : Original.Syntax 0) {n : Nat} (a b : Term n) (ss : List Side) (tail : Word)
    (visit : Visit (Encoding.encodeFormula f) (.eq a b) ss tail) :
    let w := Encoding.encodeFormula f
    let ip := (before ss).length+1
    let ins := Encoding.encodeFormula (.eq a b)
    let tag := flagWord (resolve ss (ins++tail))
    let atom := atomWord (rowAt w (before ss).length) a b
    Appends nodeWriter w ip (ip+ins.length) (equivalenceWord tag atom) := by
  intro w ip ins tag atom
  have read : Reads w ip ins := by rw [show w=before ss++(ins++tail) from visit_split visit]; exact reads_segment _ _ _
  have seen : TapeMachine.scanInput w ip = .token .eq := read.1
  have bounds : ip+1 ≤ w.length+1 := read.2.1
  exact select_node (by omega) (by simp [seen]) (write_at_atom f a b ss tail visit)

theorem node_at_header (k : HeadKind) (ss : List Side) (post : Word) :
    let w := before ss ++ (headToken k :: post)
    let ip := (before ss).length+1
    Appends nodeWriter w ip (ip+1) (outputWord k ss post) := by
  intro w ip
  have read : Reads w ip [headToken k] := reads_segment [headToken k] post (before ss)
  have bounds := read.2.1
  have different : headToken k ≠ .eq := by
    cases k with
    | negation => decide
    | quant b => cases b <;> decide
    | binary op => cases op <;> decide
  have no : TapeMachine.scanInput w ip ≠ .token .eq := by rw [read.1]; simpa using different
  refine select_node (by omega) (ite_eq_right no) ?_
  intro x cap m room clear
  exact header_run k ss post x cap m room clear

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate
