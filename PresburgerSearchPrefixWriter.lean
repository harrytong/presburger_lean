module

public import PresburgerSearchNodeSpace

/-! A physical first pass of compact prenex conversion, and the handoff from an
ordinary forward bit writer to a simulated search on its complete output. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.OutputLink

def pipeline (producer reader : TapeMachine.Program) : TapeMachine.Program :=
  sequence (MarkedWriter.machine producer) (Controller.machine reader)

def startTime (ticks : Nat) (w : TapeMachine.Word) := ticks + 4*w.length + 3

theorem entry (producer reader : TapeMachine.Program) (src w : TapeMachine.Word) (ticks pos : Nat)
    (forward : ∀ q s v, MarkedWriter.forward (producer.transition q s v))
    (written : TapeMachine.after producer src ticks = view (.inr true) pos (bits w) ticks) :
    let a := MarkedWriter.machine producer
    let start := startTime ticks w
    TapeMachine.after (pipeline producer reader) src start = liftConfig (simState a.states)
      (snapshot reader w (TapeMachine.initial reader) pos start (highWater reader w 0)) := by
  let a := MarkedWriter.machine producer
  let start := startTime ticks w
  have prep := MarkedWriter.completed producer forward src ticks pos (bits w) written
  rw [bits_length] at prep
  have addr : 2*(4*w.length)+2 = 2*workBase w.length := by unfold workBase; omega
  rw [addr,show 4*w.length+1=workBase w.length from rfl] at prep
  have clock : (TapeMachine.after a src start).clock=start := congrArg TapeMachine.Config.clock prep
  have enter := writer_prefix a (Controller.machine reader) src start clock
  rw [show TapeMachine.after a src start = MarkedWriter.snap (.inr true) pos (2*workBase w.length)
    start (marked 0 (workBase w.length) (image (bits w))) from prep] at enter
  let ctl : Sum (Fin (a.states+capacity reader.states)) Bool :=
    .inl (simState a.states (Controller.machine reader).start)
  change TapeMachine.after (pipeline producer reader) src start =
    atCell ctl pos (2*workBase w.length) start (2*workBase w.length+1)
      (marked 0 (workBase w.length) (splitMemory w (fun _ => none)))
  have mem : splitMemory w (fun _ => none) = image (bits w) := initial_image w
  rw [mem]
  exact enter

theorem run_image (producer reader : TapeMachine.Program) (src w : TapeMachine.Word) (ticks pos steps : Nat)
    (forward : ∀ q s v, MarkedWriter.forward (producer.transition q s v))
    (written : TapeMachine.after producer src ticks = view (.inr true) pos (bits w) ticks) :
    let start := startTime ticks w
    let total := start+elapsed reader w steps
    TapeMachine.after (pipeline producer reader) src total =
      liftConfig (simState (MarkedWriter.machine producer).states)
        (snapshot reader w (TapeMachine.after reader w steps) pos total (highWater reader w steps)) := by
  let start := startTime ticks w
  have inside := (TapeMachine.after_within producer src ticks).1
  rw [written] at inside
  have path := run_correct reader w src pos start steps inside
  have whole := suffix (MarkedWriter.machine producer) reader src start (elapsed reader w steps)
    (snapshot reader w (TapeMachine.initial reader) pos start (highWater reader w 0))
    (entry producer reader src w ticks pos forward written)
  exact whole.trans (congrArg (liftConfig (simState (MarkedWriter.machine producer).states)) path)

theorem halts_image (producer reader : TapeMachine.Program) (src w : TapeMachine.Word) (ticks pos t s : Nat)
    (ans : Bool) (forward : ∀ q sym v, MarkedWriter.forward (producer.transition q sym v))
    (written : TapeMachine.after producer src ticks = view (.inr true) pos (bits w) ticks)
    (h : TapeMachine.Halts reader w ans t s) :
    ∃ time peak, TapeMachine.Halts (pipeline producer reader) src ans time peak ∧
      time ≤ startTime ticks w+t*(4*(workBase w.length+s)+45) ∧ peak ≤ 2*(workBase w.length+s) := by
  have hc : (TapeMachine.after reader w t).control=.inr ans := h.1
  have hs : (TapeMachine.after reader w t).peak=s := h.2.2
  have space (i : Nat) (hi : i ≤ t) : (TapeMachine.after reader w i).workPos+1 ≤ s := by
    rw [← hs]
    exact TapeMachine.head_below_peak reader w t i hi
  let total := startTime ticks w+elapsed reader w t
  let pk := highWater reader w t
  refine ⟨total,pk,?_,Nat.add_le_add_left (elapsed_bound reader w t s space) _,peak_bound reader w t s space⟩
  have path := run_image producer reader src w ticks pos t forward written
  change TapeMachine.after (pipeline producer reader) src total =
    liftConfig (simState (MarkedWriter.machine producer).states) (snapshot reader w (TapeMachine.after reader w t) pos total pk) at path
  unfold TapeMachine.Halts
  rw [path]
  refine ⟨?_,rfl,rfl⟩
  change ((TapeMachine.after reader w t).control.map
    (fun q => packReg (ready q (decide ((TapeMachine.after reader w t).inputPos=0)))) id).map
      (simState (MarkedWriter.machine producer).states) id = .inr ans
  rw [hc]; rfl

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.OutputLink

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter


def emitToken : Encoding.Token → TapeMachine.Word
  | .neg => [.ex]
  | .conj | .disj | .imp | .iff => [.ex,.ex]
  | .ex | .all => [.ex,.all]
  | _ => []

def scan : TapeMachine.Word → TapeMachine.Word
  | [] => []
  | t::ts => emitToken t ++ scan ts

def prefixWord (w : TapeMachine.Word) : TapeMachine.Word := .ex :: scan w

theorem scan_append (a b : TapeMachine.Word) : scan (a++b)=scan a ++ scan b := by
  induction a with
  | nil => rfl
  | cons t xs ih => simp only [List.cons_append,scan,ih,List.append_assoc]

theorem index_empty (i : Nat) : scan (Encoding.encodeIndex i)=[] := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem term_empty {n : Nat} (a : Term n) : scan (Encoding.encodeTerm a)=[] := by
  induction a <;> simp_all [Encoding.encodeTerm,scan,emitToken,index_empty,scan_append]

def spine : {n : Nat} → Yasuhara.Preprocessing.Prenex n → TapeMachine.Word
  | _, .matrix _ => []
  | _, .ex a => .ex :: spine a
  | _, .all a => .all :: spine a

theorem spine_rename : {n m : Nat} → (f : Fin n → Fin m) → (a : Yasuhara.Preprocessing.Prenex n) → spine (a.rename f)=spine a
  | _, _, _, .matrix _ => rfl
  | _, _, f, .ex a => congrArg (List.cons _) (spine_rename (Yasuhara.Preprocessing.liftMap f) a)
  | _, _, f, .all a => congrArg (List.cons _) (spine_rename (Yasuhara.Preprocessing.liftMap f) a)

theorem spine_matrix (op : Yasuhara.Preprocessing.Join) : {n : Nat} → (a : QF n) → (b : Yasuhara.Preprocessing.Prenex n) →
    spine (Yasuhara.Preprocessing.combineMatrix op a b)=spine b
  | _, _, .matrix _ => rfl
  | _, a, .ex b => congrArg (List.cons _) (spine_matrix op (Yasuhara.Preprocessing.renameQF Fin.succ a) b)
  | _, a, .all b => congrArg (List.cons _) (spine_matrix op (Yasuhara.Preprocessing.renameQF Fin.succ a) b)

theorem spine_join (op : Yasuhara.Preprocessing.Join) : {n : Nat} → (a b : Yasuhara.Preprocessing.Prenex n) →
    spine (Yasuhara.Preprocessing.combine op a b)=spine a ++ spine b
  | _, .matrix a, b => spine_matrix op a b
  | _, .ex a, b => by
    change _ :: spine (Yasuhara.Preprocessing.combine op a (b.rename Fin.succ)) = _ :: (spine a ++ spine b)
    rw [spine_join op a (b.rename Fin.succ),spine_rename]
  | _, .all a, b => by
    change _ :: spine (Yasuhara.Preprocessing.combine op a (b.rename Fin.succ)) = _ :: (spine a ++ spine b)
    rw [spine_join op a (b.rename Fin.succ),spine_rename]

def keys {n : Nat} (a : Original.Syntax n) := spine (Yasuhara.Preprocessing.prenex (Original.toCore a))

theorem unary_keys {n : Nat} (flagTerm : Term n) (a : Original.Syntax (n+1)) :
    keys (unaryFrame flagTerm a) = .ex :: keys a := by
  change Encoding.Token.ex :: spine (Yasuhara.Preprocessing.combineMatrix .conj _ (Yasuhara.Preprocessing.prenex (Original.toCore a))) = _
  simp only [spine_matrix,keys]

theorem binary_keys {n : Nat} (op : Op) (flagTerm : Term n) (a b : Original.Syntax (n+1+1)) :
    keys (binaryFrame op flagTerm a b) = .ex :: .ex :: (keys a ++ keys b) := by
  cases op <;>
    change Encoding.Token.ex :: .ex :: spine (Yasuhara.Preprocessing.combineMatrix .conj _ (Yasuhara.Preprocessing.combine .conj
      (Yasuhara.Preprocessing.prenex (Original.toCore a)) (Yasuhara.Preprocessing.prenex (Original.toCore b)))) = _ <;>
    simp only [spine_matrix,spine_join,keys]

theorem choice_keys {n : Nat} (want : Bool) (flagTerm : Term n) (a : Original.Syntax (n+1+1)) :
    keys (choiceFrame want flagTerm a) = .ex :: .all :: keys a := by
  cases want <;>
    change Encoding.Token.ex :: .all :: spine (Yasuhara.Preprocessing.combineMatrix .disj _ (Yasuhara.Preprocessing.prenex (Original.toCore a))) = _ <;>
    simp only [spine_matrix,keys]

theorem scan_certify {n : Nat} (a : Original.Syntax n) :
    ∀ {m : Nat} (f : Fin n → Fin m) (t : Term m),
      keys (certify a f t) = scan (Encoding.encodeFormula a) := by
  induction a with
  | eq s t =>
    intro m f u
    change [] = scan (.eq :: (Encoding.encodeTerm s ++ Encoding.encodeTerm t))
    simp [scan,emitToken,scan_append,term_empty]
  | neg a ih =>
    intro m f t
    simp only [certify,unary_keys,Encoding.encodeFormula,scan,emitToken,List.cons_append,List.nil_append,ih]
  | conj a b ia ib | disj a b ia ib | imp a b ia ib | iff a b ia ib =>
    intro m f t
    simp only [certify,binary_keys,Encoding.encodeFormula,scan,emitToken,scan_append,List.cons_append,List.nil_append,ia,ib]
  | ex a ih | all a ih =>
    intro m f t
    simp only [certify,choice_keys,Encoding.encodeFormula,scan,emitToken,List.cons_append,List.nil_append,ih]

def matrixWord : {r n : Nat} → Suffix r n → TapeMachine.Word
  | _, _, .matrix t => tokens t
  | _, _, .more _ t => matrixWord t

theorem matrix_plain_word {r n : Nat} (t : Suffix r n) : Plain (matrixWord t) := by
  induction t with
  | matrix tree => exact matrix_plain tree
  | more _ _ ih => exact ih

theorem pack_split : {n : Nat} → (a : Yasuhara.Preprocessing.Prenex n) → (h : allowedPrefix a) →
    stream (packPrefix a h) = spine a ++ matrixWord (packPrefix a h)
  | _, .matrix _, _ => rfl
  | _, .ex a, h => congrArg (List.cons Encoding.Token.ex) (pack_split a h)
  | _, .all a, h => congrArg (List.cons Encoding.Token.all) (pack_split a h)

theorem converted_split (w : TapeMachine.Word) (a : Original.Syntax 0) (valid : Encoding.decode 0 w=some a) :
    searchWord w = prefixWord w ++ matrixWord (normalized (underRoot a)) := by
  have part := pack_split (Yasuhara.Preprocessing.prenex (Original.toCore (underRoot a))) (original_signature (underRoot a))
  change stream (normalized (underRoot a)) = keys (underRoot a) ++ matrixWord (normalized (underRoot a)) at part
  have key := scan_certify a (Fin.elim0 : Fin 0 → Fin 1) (.zero : Term 1)
  change keys (underRoot a) = scan (Encoding.encodeFormula a) at key
  rw [Encoding.decode_sound 0 w a valid] at key
  rw [key] at part
  unfold searchWord
  rw [valid]
  exact congrArg (List.cons Encoding.Token.ex) part

def blocks : TapeMachine.InputSymbol → TapeMachine.Word
  | .leftEnd => [.ex]
  | .token t => emitToken t
  | .rightEnd => []

def prefixTable : BlockWriter.Table where
  word := blocks
  cap := 8
  bound := by
    intro sym
    cases sym with
    | token t => cases t <;> decide
    | leftEnd => decide
    | rightEnd => decide

def writer := BlockWriter.program prefixTable

theorem writer_states : writer.states=9 := rfl

theorem block_scan (w : TapeMachine.Word) : BlockWriter.suffixWord prefixTable w = scan w := by
  induction w with
  | nil => rfl
  | cons t xs ih => exact congrArg (emitToken t ++ ·) ih

theorem block_word (w : TapeMachine.Word) : BlockWriter.stream prefixTable w = prefixWord w :=
  congrArg (List.cons Encoding.Token.ex) (block_scan w)

def writeTime (w : TapeMachine.Word) := 4*(prefixWord w).length+w.length+2

theorem physical_prefix (w : TapeMachine.Word) :
    TapeMachine.after writer w (writeTime w) =
      BlockWriter.finished prefixTable (w.length+1) (ScanWriter.bits (prefixWord w)) (writeTime w) := by
  have run := BlockWriter.writer_run prefixTable w
  have emitted : BlockWriter.emitted prefixTable w = ScanWriter.bits (prefixWord w) :=
    congrArg ScanWriter.bits (block_word w)
  have time : BlockWriter.ticks prefixTable w = writeTime w := by
    unfold BlockWriter.ticks writeTime
    rw [emitted,ScanWriter.bits_length]
  rw [← time]
  exact run.trans (congrArg
    (fun out => BlockWriter.finished prefixTable (w.length+1) out (BlockWriter.ticks prefixTable w))
    emitted)

theorem scan_length (w : TapeMachine.Word) : (scan w).length ≤ 2*w.length := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons t xs ih =>
    have h : (emitToken t).length ≤ 2 := by cases t <;> decide
    simp only [scan,List.length_append,List.length_cons,Nat.mul_succ]
    omega

theorem writer_bounds (w : TapeMachine.Word) :
    let cells := 4*(prefixWord w).length+1
    TapeMachine.Halts writer w true (writeTime w) cells ∧ cells ≤ 8*w.length+5 ∧ writeTime w ≤ 9*w.length+6 := by
  have h := scan_length w
  have run := physical_prefix w
  refine ⟨?_,?_,?_⟩
  · unfold TapeMachine.Halts
    rw [run]
    exact ⟨rfl,rfl,congrArg (·+1) (ScanWriter.bits_length (prefixWord w))⟩
  · simp only [prefixWord,List.length_cons]; omega
  · simp only [prefixWord,writeTime,List.length_cons]; omega

theorem writer_forward (q : Fin writer.states) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    MarkedWriter.forward (writer.transition q sym v) := by
  change MarkedWriter.forward ((BlockWriter.program prefixTable).transition q sym v)
  simp only [BlockWriter.program]
  cases h : (BlockWriter.block prefixTable sym).drop q.val with
  | nil => by_cases e : sym = .rightEnd <;> simp [e,MarkedWriter.forward]
  | cons b rest => exact fun h => by cases h

/-- This physical handoff already runs with the concrete prefix pass. A later
pass must append the matrix before launching the arithmetic search. -/
theorem prefix_handoff (reader : TapeMachine.Program) (w : TapeMachine.Word) (steps : Nat) :
    let out := prefixWord w
    let start := OutputLink.startTime (writeTime w) out
    let stop := start + PhysicalRun.elapsed reader out steps
    TapeMachine.after (OutputLink.pipeline writer reader) w stop =
      Controller.liftConfig (PhysicalRun.simState (MarkedWriter.machine writer).states)
        (PhysicalRun.snapshot reader out (TapeMachine.after reader out steps) (w.length+1) stop
          (PhysicalRun.highWater reader out steps)) :=
  OutputLink.run_image writer reader w (prefixWord w) (writeTime w) (w.length+1) steps
    writer_forward (physical_prefix w)

theorem output_length (w : TapeMachine.Word) :
    (searchWord w).length ≤ nodeBound w.length*(nodeBound w.length+1) := by
  have closed : ∃ a : Original.Syntax 0, Encoding.encodeFormula a=searchWord w := by
    cases hd : Encoding.decode 0 w with
    | none =>
      refine ⟨bindSyntax true (syntaxOf (.matrix rejected)),?_⟩
      simpa only [searchWord,hd] using encoded_input true (.matrix rejected)
    | some a =>
      refine ⟨bindSyntax true (syntaxOf (normalized (underRoot a))),?_⟩
      simpa only [searchWord,hd] using encoded_input true (normalized (underRoot a))
  obtain ⟨a,ha⟩ := closed
  have h := source_nodes w
  rw [← ha,nodes_formula] at h
  have length := formula_tokens a (nodeBound w.length) (by simpa only [Nat.zero_add] using h)
  rw [← ha]
  exact length.trans (Nat.mul_le_mul_right _ h)

/-- An ordinary forward writer may use arbitrary input motion. Its work tape
must end with precisely the four-bit image of the full converted word. -/
theorem linked_search (producer : TapeMachine.Program) (w : TapeMachine.Word) (ticks pos : Nat)
    (forward : ∀ q sym v, MarkedWriter.forward (producer.transition q sym v))
    (written : TapeMachine.after producer w ticks =
      TwoPass.view (.inr true) pos (ScanWriter.bits (searchWord w)) ticks) :
    let S := nodeBound w.length
    ∃ t peak b, TapeMachine.Halts (OutputLink.pipeline producer nodeMachine) w b t peak ∧
      peak ≤ 2*(4*(S*(S+1))+1+budget S) ∧ (b=true ↔ SourceTrue w) := by
  obtain ⟨t,s,b,run,bound,ok⟩ := converted_run w
  obtain ⟨time,peak,physical,_,space⟩ := OutputLink.halts_image producer nodeMachine w (searchWord w)
    ticks pos t s b forward written run
  have len := output_length w
  unfold workBase at space
  exact ⟨time,peak,b,physical,by omega,ok⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter
