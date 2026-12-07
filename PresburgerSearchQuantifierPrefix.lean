module

public import PresburgerSearchNestedMatrix

/-! Interpretation of a nonempty prenex prefix at a specified length. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix

def childProgram (p : TapeMachine.Program) := normalize (childService (normalize p) true)
def frameProgram (p : TapeMachine.Program) := sequence advance (keep (childProgram p) rewind)

def service : Nat → TapeMachine.Program
  | 0 => body
  | n+1 => frameProgram (service n)

/-- The parameter is the number of binders after the first. -/
def machineFor (n : Nat) := dynamic (service n)

theorem frame_size (p : TapeMachine.Program) : (frameProgram p).states=p.states+26 := by
  change 2+((2+(p.states+2+4+10)+2)+2*2)=p.states+26
  omega

theorem machine_size (n : Nat) : (machineFor n).states=search.states+26*n := by
  have size : (service n).states=body.states+26*n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [service,frame_size,ih,Nat.mul_succ]; omega
  change (service n).states+2+4+2=(body.states+2+4+2)+26*n
  rw [size]; omega

theorem run_child (p : TapeMachine.Program) (w : TapeMachine.Word) (m : Memory) (g k pos cap : Nat)
    (bs : List Bool) (test : Nat → Bool) (inner : Bool)
    (seen : TapeMachine.scanInput w pos=.token (binderToken inner)) (fit : pos ≤ w.length+1)
    (guardCell : m g=none) (field : SearchCounter.Field m (g+1) bs)
    (space : g+bs.length+1+k+2 ≤ cap)
    (zeros : SearchCounter.Field m (g+bs.length+1+1) (List.replicate k false))
    (spec : BodySpec (normalize p) w (fun y => norm inner (test y)) m (g+bs.length+1) k pos cap) :
    Call (childProgram p) w cap g m pos pos (quantify inner k test) := by
  let raw := childService (normalize p) true
  let pred := fun y => norm inner (test y)
  have run : Call raw w cap g m pos pos (quantify true k pred) := by
    intro tm pk room old
    have endCell := field_end m (g+1) bs field
    obtain ⟨n,h,mon,hi,doneRun⟩ := child_call (normalize p) true w pred m g k pos tm pk cap bs
      fit guardCell field room old space (by simpa only [show g+bs.length+1=g+1+bs.length by omega] using endCell) zeros spec
    exact ⟨n,h,room.trans mon,hi,doneRun⟩
  have decoded := normalize_call raw w cap pos g m (quantify true k pred) inner fit seen run
  have answer : norm inner (quantify true k pred)=quantify inner k test := by
    cases inner <;> rfl
  rw [answer] at decoded
  exact decoded

theorem run_frame (p : TapeMachine.Program) (w : TapeMachine.Word) (m : Memory) (g pos cap : Nat) (outer ans : Bool)
    (seen : TapeMachine.scanInput w pos=.token (binderToken outer)) (fit : pos+1 ≤ w.length+1)
    (child : Call (childProgram p) w cap g m (pos+1) (pos+1) ans) :
    Call (frameProgram p) w cap g m pos pos ans := by
  have home : pos ≤ w.length+1 := by omega
  have front : Segment advance w cap pos g m (pos+1) g m :=
    scan_segment (Through.last (stop:=fun _ => true) (binderToken outer) rfl) w cap pos g m ⟨seen,fit,trivial⟩
  have back : Segment rewind w cap (pos+1) g m pos g m :=
    rewind_segment w [] pos g cap m outer seen fit trivial (by intro a ha; cases ha)
  exact start_then home front (hold_then (p:=(childProgram p)) fit fit
    (show Route (childProgram p) w cap (.inl (childProgram p).start) (pos+1) g m (.inr ans) (pos+1) g m from child) back)

/-- A matrix scoped under the full prefix. The indices record the remaining
quantifier count and the number of assignments already in scope. -/
inductive Suffix : Nat → Nat → Type where
  | matrix {n : Nat} (t : Tree n) : Suffix 0 n
  | more {r n : Nat} (want : Bool) (rest : Suffix r (n+1)) : Suffix (r+1) n

def syntaxOf : {r n : Nat} → Suffix r n → Original.Syntax n
  | _, _, .matrix t => original t
  | _, _, .more want rest => bindSyntax want (syntaxOf rest)

def stream : {r n : Nat} → Suffix r n → TapeMachine.Word
  | _, _, .matrix t => tokens t
  | _, _, .more want rest => binderToken want :: stream rest

theorem encoded_stream {r n : Nat} (t : Suffix r n) : Encoding.encodeFormula (syntaxOf t)=stream t := by
  induction t with
  | matrix t => exact original_tokens t
  | more want rest ih =>
    cases want <;> exact congrArg (List.cons _) ih

def interpret (width : Nat → Nat) : {r n : Nat} → Suffix r n → Env n → Nat → Bool
  | _, _, .matrix t, env, _ => value env t
  | _, _, .more want rest, env, d =>
    quantify want (width (d+1)) (fun v => interpret width rest (push v env) (d+1))

theorem witness_interpret {r n : Nat} (t : Suffix r n) (env : Env n) (L d : Nat) :
    WitnessSearch.evaluate (WitnessProjection.Boundary.Growth.WitnessBits.key L)
      (syntaxOf t) env (SearchCounter.ceiling L d)=interpret (SearchCounter.depthWidth L) t env d := by
  revert env d
  induction t with
  | matrix t =>
    intro env d
    exact matrix_value t env _ _
  | more want rest ih =>
    intro env d
    simp only [syntaxOf,width_step,interpret,ih]

/-- Starting at the next free delimiter, each remaining binder gets its
own zero field. The arithmetic and Boolean workspace follows the last one. -/
def Ready (w : TapeMachine.Word) (m : Memory) (bits s cap : Nat) (width : Nat → Nat) :
    {r n : Nat} → Suffix r n → Nat → Nat → Prop
  | _, _, .matrix t, c, _ => MatrixArea w m c bits s cap (depth t)
  | _, _, .more _ rest, c, d =>
    let k := width (d+1)
    k ≤ bits ∧ c+k+2 ≤ cap ∧ SearchCounter.Field m (c+1) (List.replicate k false) ∧
      Ready w m bits s cap width rest (c+1+k) (d+1)

theorem ready_room {r n : Nat} {w : TapeMachine.Word} {m : Memory} {bits s cap c d : Nat}
    {width : Nat → Nat} (t : Suffix r n) (ready : Ready w m bits s cap width t c d) : c+1 ≤ cap := by
  cases t with
  | matrix t =>
    change MatrixArea w m c bits s cap (depth t) at ready
    have sep := ready.apart
    have last := ready.space
    have bound := marker_lower 3 c (bits+w.length+1)
    omega
  | more want rest =>
    have bound : c+width (d+1)+2 ≤ cap := ready.2.1
    omega

theorem ready_agree {r n : Nat} {w : TapeMachine.Word} {base m : Memory} {bits s cap : Nat}
    {width : Nat → Nat} (t : Suffix r n) (c d : Nat) (ready : Ready w base bits s cap width t c d)
    (same : ∀ i, c ≤ i → m i=base i) : Ready w m bits s cap width t c d := by
  induction t generalizing c d with
  | matrix t => exact area_agree ready same
  | more want rest ih =>
    obtain ⟨small,space,field,tail⟩ := ready
    exact ⟨small,space,SearchCounter.field_agree base m _ (c+1) (fun i hi => same i (by omega)) field,
      ih (c+1+width (d+1)) (d+1) tail (fun i hi => same i (by omega))⟩

/-- Inductively establish the restoring body contract at every delimiter. -/
theorem prefix_spec (r : Nat) (w : TapeMachine.Word) (bits s cap : Nat) (width : Nat → Nat) :
    ∀ (older : List (List Bool)) (t : Suffix r (older.length+1)) (base : Memory)
      (g h pos d : Nat) (want : Bool),
      OlderAt base g older → (∀ i : Fin older.length, (bitsAt older i.val).length ≤ bits) →
      h ≤ bits → Reads w pos (binderToken want :: stream t) →
      Ready w base bits s cap width t (g+1+h) d →
      BodySpec (normalize (service r)) w
        (fun v => norm want (interpret width t (push v (envOf older)) d)) base g h pos cap := by
  induction r with
  | zero =>
    intro older t base g h pos d want parents widths small rr ready
    cases t with
    | matrix t =>
      exact matrix_spec w base g h pos bits s cap older t want parents widths small rr.1 rr.2.1 rr.2.2 ready
  | succ r ih =>
    intro older t base g h pos d want parents widths small rr ready
    cases t with
    | more child rest =>
      let c := g+1+h
      let k := width (d+1)
      obtain ⟨childSmall,space,field0,area⟩ := ready
      change c+k+2 ≤ cap at space
      change SearchCounter.Field base (c+1) (List.replicate k false) at field0
      change Ready w base bits s cap width rest (c+1+k) (d+1) at area
      obtain ⟨seen,fit,tailRead⟩ := rr
      change Reads w (pos+1) (binderToken child :: stream rest) at tailRead
      intro bs m tm pk len ext gate field room bound
      have same (i : Nat) (hi : c ≤ i) : m i=base i := ext i (Or.inr hi)
      have lay := candidate_layout older bs parents ext gate field
      have addr : g+bs.length+1=c := by dsimp only [c]; omega
      have newParents : OlderAt m c (bs::older) := ⟨g,lay,addr.symm⟩
      have newWidths : ∀ i : Fin (bs::older).length, (bitsAt (bs::older) i.val).length ≤ bits := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · change bs.length ≤ bits; omega
        · exact widths j
      have zero := SearchCounter.field_agree base m _ (c+1) (fun i hi => same i (by omega)) field0
      have sub := ih (bs::older) rest m c k (pos+1) (d+1) child newParents newWidths childSmall tailRead
        (ready_agree rest _ _ area (fun i hi => same i (by omega)))
      rw [env_cons] at sub
      let test := fun y => interpret width rest (push y (push (SearchCounter.number bs) (envOf older))) (d+1)
      have call := run_child (service r) w m g k (pos+1) cap bs test child tailRead.1 fit gate field
        (by simpa only [addr] using space) (by simpa only [addr] using zero) (by simpa only [addr] using sub)
      have back := run_frame (service r) w m g pos cap want (quantify child k test) seen fit call
      obtain ⟨ticks,high,_,hi,out⟩ := normalize_call (frameProgram (service r)) w cap pos g m
        (quantify child k test) want (by omega) seen back tm pk room bound
      let prog := normalize (frameProgram (service r))
      change travelRun prog w ticks (beginAt prog pos g tm pk m)=_ at out
      have grow := WordAdder.OperandStage.EqualityReader.peak_monotone prog w ticks (beginAt prog pos g tm pk m)
      rw [out] at grow
      exact ⟨ticks,high,grow,hi,out⟩

/-- With witness widths the physical exit verdict is the original bounded
evaluator at the enclosing ceiling. Only the first candidate may change. -/
theorem run_prefix {r : Nat} (w : TapeMachine.Word) (older : List (List Bool))
    (t : Suffix r (older.length+1)) (want : Bool) (base : Memory)
    (g pos bits s cap L d tm pk : Nat)
    (parents : OlderAt base g older) (widths : ∀ i : Fin older.length, (bitsAt older i.val).length ≤ bits)
    (read : Reads w pos (Encoding.encodeFormula (bindSyntax want (syntaxOf t))))
    (gate : base g=none) (home : g+1 ≤ pk) (old : pk ≤ cap) :
    let h := SearchCounter.depthWidth L (d+1)
    h ≤ bits → SearchCounter.Field base (g+1) (List.replicate h false) →
    Ready w base bits s cap (SearchCounter.depthWidth L) t (g+1+h) (d+1) →
    ∃ ticks high u, high ≤ cap ∧ Outside u base g h ∧
      travelRun (machineFor r) w ticks (beginAt (machineFor r) pos g tm pk base)=
        atCell (.inr (WitnessSearch.evaluate (WitnessProjection.Boundary.Growth.WitnessBits.key L)
          (bindSyntax want (syntaxOf t)) (envOf older) (SearchCounter.ceiling L d))) pos g (tm+ticks) high u := by
  dsimp only
  intro small zero ready
  have code : Encoding.encodeFormula (bindSyntax want (syntaxOf t))=binderToken want :: stream t := by
    cases want <;> exact congrArg (List.cons _) (encoded_stream t)
  rw [code] at read
  have space := ready_room t ready
  have spec := prefix_spec r w bits s cap (SearchCounter.depthWidth L) older t base g _ pos (d+1) want
    parents widths small read ready
  have fit : pos+1 ≤ w.length+1 := read.2.1
  simp only [width_step,witness_interpret]
  exact dynamic_run (service r) w _ base g _ pos tm pk cap want read.1
    (by omega) (by omega) spec gate zero home old

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix
