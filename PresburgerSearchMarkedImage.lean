module

public import PresburgerSearchTwoPassWriter

/-! Run the two-pass converter on interleaved payload cells. The marker at
zero distinguishes a clamped left move from an ordinary two-cell left move. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal.MatrixJoin.MatrixFrames.OccurrenceAlignment.WholeWord.TwoPassWriter.MarkedImage

open HeadShuttle

def countStates (n : Nat) := n+(n+(n+7))
abbrev Reg (n : Nat) := Fin (countStates n)
def mainReg {n : Nat} (q : Fin n) : Reg n := Fin.castAdd (n+(n+7)) q
def rightReg {n : Nat} (q : Fin n) : Reg n :=
  Fin.natAdd n (Fin.castAdd (n+7) q)
def leftReg {n : Nat} (q : Fin n) : Reg n :=
  Fin.natAdd n (Fin.natAdd n (Fin.castAdd 7 q))
def auxReg (n : Nat) (q : Fin 7) : Reg n :=
  Fin.natAdd n (Fin.natAdd n (Fin.natAdd n q))

def waiting (n : Nat) (b : Bool) := auxReg n (if b then 2 else 1)
def painting (n : Nat) (b : Bool) := auxReg n (if b then 4 else 3)
def stopping (n : Nat) (b : Bool) := auxReg n (if b then 6 else 5)

def translate {n : Nat} (cell : Option Bool) : TapeMachine.Action n → TapeMachine.Action (countStates n)
  | .halt b => .move (waiting n b) cell .stay .stay
  | .move r v di .stay => .move (mainReg r) v di .stay
  | .move r v di .right => .move (rightReg r) v di .right
  | .move r v di .left => .move (leftReg r) v di .left

def leftMotion (v : Option Bool) : TapeMachine.Motion := if v = some false then .right else .left

def auxAction (p : TapeMachine.Program) (v : Option Bool) (q : Fin 7) :
    TapeMachine.Action (countStates p.states) :=
  match q.val with
  | 0 => .move (mainReg p.start) (some false) .stay .right
  | 1 => .move (painting p.states false) v .stay .right
  | 2 => .move (painting p.states true) v .stay .right
  | 3 => .move (stopping p.states false) (some true) .stay .stay
  | 4 => .move (stopping p.states true) (some true) .stay .stay
  | 5 => .halt false
  | _ => .halt true

def action (p : TapeMachine.Program) (s : TapeMachine.InputSymbol) (v : Option Bool) :
    Reg p.states → TapeMachine.Action (countStates p.states) :=
  Fin.addCases (fun q => translate v (p.transition q s v))
    (Fin.addCases (fun q => .move (mainReg q) v .stay .right)
      (Fin.addCases (fun q => .move (mainReg q) v .stay (leftMotion v)) (auxAction p v)))

def machine (p : TapeMachine.Program) : TapeMachine.Program where
  states := countStates p.states
  start := auxReg p.states 0
  transition q s v := action p s v q

private theorem main_action (p : TapeMachine.Program) (q : Fin p.states) (s : TapeMachine.InputSymbol) (v : Option Bool) :
    action p s v (mainReg q) = translate v (p.transition q s v) := by simp [action, mainReg]
private theorem right_action (p : TapeMachine.Program) (q : Fin p.states) (s : TapeMachine.InputSymbol) (v : Option Bool) :
    action p s v (rightReg q) = .move (mainReg q) v .stay .right := by simp [action, rightReg]
private theorem left_action (p : TapeMachine.Program) (q : Fin p.states) (s : TapeMachine.InputSymbol) (v : Option Bool) :
    action p s v (leftReg q) = .move (mainReg q) v .stay (leftMotion v) := by simp [action, leftReg]
private theorem aux_action (p : TapeMachine.Program) (q : Fin 7) (s : TapeMachine.InputSymbol) (v : Option Bool) :
    action p s v (auxReg p.states q) = auxAction p v q := by simp [action, auxReg]

/-- Reach a physical configuration with its clock intact and an explicit
upper bound on its actual high-water mark. -/
def Here (p : TapeMachine.Program) (w : Word) (cap : Nat) (q : Sum (Reg p.states) Bool)
    (pos x : Nat) (m : Memory) : Prop :=
  ∃ t h, h ≤ cap ∧ TapeMachine.after (machine p) w t = atCell q pos x t h m

private theorem widen {p : TapeMachine.Program} {w : Word} {c d pos x : Nat}
    {q : Sum (Reg p.states) Bool} {m : Memory} (run : Here p w c q pos x m) (le : c ≤ d) :
    Here p w d q pos x m := by
  obtain ⟨t,h,lim,eqn⟩ := run
  exact ⟨t,h,lim.trans le,eqn⟩

private theorem move {p : TapeMachine.Program} {w : Word} {cap pos x : Nat} {m : Memory}
    {q r : Reg p.states} {di dw : TapeMachine.Motion} {v : Option Bool}
    (run : Here p w cap (.inl q) pos x m)
    (rule : action p (TapeMachine.scanInput w pos) (m x) q = .move r v di dw)
    (room : TapeMachine.shift x dw + 1 ≤ cap) :
    Here p w cap (.inl r) (min (TapeMachine.shift pos di) (w.length+1))
      (TapeMachine.shift x dw) (store m x v) := by
  obtain ⟨t,h,lim,eqn⟩ := run
  refine ⟨t+1,max h (TapeMachine.shift x dw+1),max_le lim room,?_⟩
  rw [TapeMachine.after,eqn]
  change TapeMachine.perform w _ (action p (TapeMachine.scanInput w pos) (m x) q) = _
  rw [rule]
  rfl

private theorem halt_here {p : TapeMachine.Program} {w : Word} {cap pos x : Nat} {m : Memory}
    {q : Reg p.states} {b : Bool} (run : Here p w cap (.inl q) pos x m)
    (rule : action p (TapeMachine.scanInput w pos) (m x) q = .halt b) :
    Here p w cap (.inr b) pos x m := by
  obtain ⟨t,h,lim,eqn⟩ := run
  refine ⟨t+1,h,lim,?_⟩
  rw [TapeMachine.after,eqn]
  change TapeMachine.perform w _ (action p (TapeMachine.scanInput w pos) (m x) q) = _
  rw [rule]
  rfl

private theorem store_read (m : Memory) (x : Nat) : store m x (m x) = m :=
  keep_cell m x

def payloadPos (x : Nat) := 2*x+1
def dir (right : Bool) : TapeMachine.Motion := if right then .right else .left
def gapReg {n : Nat} (right : Bool) (q : Fin n) := if right then rightReg q else leftReg q
def gapMotion (right : Bool) (v : Option Bool) : TapeMachine.Motion := if right then .right else leftMotion v

theorem gap_destination (right : Bool) (m : Memory) (x : Nat) :
    let d := dir right
    let g := TapeMachine.shift (payloadPos x) d
    TapeMachine.shift g (gapMotion right (MarkedWriter.spread m g)) =
      payloadPos (TapeMachine.shift x d) := by
  cases right with
  | true =>
    simp [dir,gapMotion,payloadPos,TapeMachine.shift]
    omega
  | false =>
    cases x with
    | zero => rfl
    | succ x =>
      have g : TapeMachine.shift (payloadPos (x+1)) (dir false) = 2*(x+1) := by
        simp [payloadPos,dir,TapeMachine.shift]
      have empty : MarkedWriter.spread m (2*(x+1)) = none := by
        simp [MarkedWriter.spread, show (2*(x+1))%2=0 by omega, show 2*(x+1) ≠ 0 by omega]
      dsimp only
      rw [g,empty]
      simp [payloadPos,dir,gapMotion,leftMotion,TapeMachine.shift]
      omega

private theorem intermediate_room (right : Bool) (x pk : Nat) (room : x+1 ≤ pk) :
    TapeMachine.shift (payloadPos x) (dir right) + 1 ≤ 2*max pk (TapeMachine.shift x (dir right)+1) := by
  cases right <;> simp [dir,payloadPos,TapeMachine.shift] <;> omega

private theorem stride {p : TapeMachine.Program} {w : Word} {q r : Fin p.states}
    (right : Bool) (pos x pk : Nat) (m : Memory) (v : Option Bool) (di : TapeMachine.Motion)
    (room : x+1 ≤ pk)
    (run : Here p w (2*pk) (.inl (mainReg q)) pos (payloadPos x) (MarkedWriter.spread m))
    (sel : p.transition q (TapeMachine.scanInput w pos) (m x) = .move r v di (dir right)) :
    let y := TapeMachine.shift x (dir right)
    Here p w (2*max pk (y+1)) (.inl (mainReg r)) (min (TapeMachine.shift pos di) (w.length+1))
      (payloadPos y) (MarkedWriter.spread (store m x v)) := by
  let y := TapeMachine.shift x (dir right)
  let g := TapeMachine.shift (payloadPos x) (dir right)
  let pos' := min (TapeMachine.shift pos di) (w.length+1)
  let cap := 2*max pk (y+1)
  let mem := MarkedWriter.spread (store m x v)
  have old : 2*pk ≤ cap := by dsimp [cap]; omega
  have mid : g+1 ≤ cap := intermediate_room right x pk room
  have last : payloadPos y + 1 ≤ cap := by dsimp [payloadPos,cap]; omega
  have firstRule : action p (TapeMachine.scanInput w pos) (MarkedWriter.spread m (payloadPos x)) (mainReg q) =
      .move (gapReg right r) v di (dir right) := by
    rw [main_action,show MarkedWriter.spread m (payloadPos x) = m x from MarkedWriter.odd_read m x,sel]
    cases right <;> rfl
  have first := move (widen run old) firstRule mid
  change Here p w cap (.inl (gapReg right r)) pos' g (store (MarkedWriter.spread m) (2*x+1) v) at first
  rw [MarkedWriter.odd_write] at first
  have rule : action p (TapeMachine.scanInput w pos') (mem g) (gapReg right r) =
      .move (mainReg r) (mem g) .stay (gapMotion right (mem g)) := by
    cases right with
    | false => exact left_action _ _ _ _
    | true => exact right_action _ _ _ _
  have dst : TapeMachine.shift g (gapMotion right (mem g)) = payloadPos y :=
    gap_destination right (store m x v) x
  have middle : Here p w cap (.inl (gapReg right r)) pos' g mem := first
  have next := move middle rule (show TapeMachine.shift g (gapMotion right (mem g)) + 1 ≤ cap by
    rw [dst]; exact last)
  have fit : pos' ≤ w.length+1 := min_le_right _ _
  change Here p w cap (.inl (mainReg r)) (min pos' (w.length+1))
    (TapeMachine.shift g (gapMotion right (mem g))) (store mem g (mem g)) at next
  rw [min_eq_left fit,dst,store_read] at next
  exact next

def control {n : Nat} : Sum (Fin n) Bool → Reg n
  | .inl q => mainReg q
  | .inr b => waiting n b

def Represents (p : TapeMachine.Program) (w : Word) (c : TapeMachine.Config p.states) : Prop :=
  Here p w (2*c.peak) (.inl (control c.control)) c.inputPos (payloadPos c.workPos) (MarkedWriter.spread c.tape)

theorem initial_representation (p : TapeMachine.Program) (w : Word) :
    Represents p w (TapeMachine.initial p) := by
  let m : Memory := fun _ => none
  have start : Here p w 2 (.inl (auxReg p.states 0)) 0 0 m := ⟨0,1,by decide,rfl⟩
  have rule : action p (TapeMachine.scanInput w 0) (m 0) (auxReg p.states 0) =
      .move (mainReg p.start) (some false) .stay .right := aux_action p 0 _ _
  have next := move start rule (by decide)
  change Here p w 2 (.inl (mainReg p.start)) 0 1 (MarkedWriter.spread m)
  simpa only [TapeMachine.shift,min_eq_left (Nat.zero_le _),MarkedWriter.blank_start,m] using next

theorem action_representation (p : TapeMachine.Program) (w : Word) (q : Fin p.states)
    (pos x tm pk : Nat) (m : Memory) (act : TapeMachine.Action p.states)
    (sel : p.transition q (TapeMachine.scanInput w pos) (m x) = act)
    (fit : pos ≤ w.length+1) (room : x+1 ≤ pk)
    (run : Represents p w ⟨.inl q,pos,x,m,tm,pk⟩) :
    Represents p w (TapeMachine.perform w (⟨.inl q,pos,x,m,tm,pk⟩ : TapeMachine.Config p.states) act) := by
  change Here p w (2*pk) (.inl (mainReg q)) pos (payloadPos x) (MarkedWriter.spread m) at run
  have rule : action p (TapeMachine.scanInput w pos) (MarkedWriter.spread m (payloadPos x)) (mainReg q) =
      translate (MarkedWriter.spread m (payloadPos x)) act := by
    rw [main_action,show MarkedWriter.spread m (payloadPos x) = m x from MarkedWriter.odd_read m x,sel]
  have space : payloadPos x + 1 ≤ 2*pk := by unfold payloadPos; omega
  cases act with
  | halt b =>
    change action p (TapeMachine.scanInput w pos) (MarkedWriter.spread m (payloadPos x)) (mainReg q) =
      TapeMachine.Action.move (waiting p.states b) (MarkedWriter.spread m (payloadPos x)) .stay .stay at rule
    have step := move (di := .stay) (dw := .stay) run rule space
    change Here p w (2*pk) (.inl (waiting p.states b)) pos (payloadPos x) (MarkedWriter.spread m)
    simpa only [TapeMachine.shift,min_eq_left fit,store_read] using step
  | move r v di dw =>
    cases dw with
    | left => exact stride false pos x pk m v di room run sel
    | right => exact stride true pos x pk m v di room run sel
    | stay =>
      change action p (TapeMachine.scanInput w pos) (MarkedWriter.spread m (payloadPos x)) (mainReg q) =
        TapeMachine.Action.move (mainReg r) v di .stay at rule
      have step := move (di := di) (dw := .stay) run rule space
      change Here p w (2*max pk (x+1)) (.inl (mainReg r)) (min (TapeMachine.shift pos di) (w.length+1))
        (payloadPos x) (MarkedWriter.spread (store m x v))
      simpa only [TapeMachine.shift,max_eq_left room,payloadPos,MarkedWriter.odd_write] using step

theorem simulation (p : TapeMachine.Program) (w : Word) (t : Nat) :
    Represents p w (TapeMachine.after p w t) := by
  induction t with
  | zero => exact initial_representation p w
  | succ t ih =>
    have fit := (TapeMachine.after_within p w t).1
    have room := (TapeMachine.after_within p w t).2.1
    change Represents p w (TapeMachine.tick p w (TapeMachine.after p w t))
    generalize e : TapeMachine.after p w t = c at ih fit room ⊢
    obtain ⟨ctl,pos,x,m,tm,pk⟩ := c
    cases ctl with
    | inr b => exact ih
    | inl q => exact action_representation p w q pos x tm pk m _ rfl fit room ih

theorem marked_finish (p : TapeMachine.Program) (w : Word) (b : Bool) (pos x pk : Nat) (m : Memory)
    (fit : pos ≤ w.length+1) (room : x+1 ≤ pk)
    (run : Here p w (2*pk) (.inl (waiting p.states b)) pos (payloadPos x) (MarkedWriter.spread m)) :
    Here p w (2*pk+1) (.inr b) pos (2*x+2) (HeadShuttle.marked 0 (x+1) m) := by
  let a := payloadPos x
  let mem := MarkedWriter.spread m
  have space : 2*x+2+1 ≤ 2*pk+1 := by omega
  have firstRule : action p (TapeMachine.scanInput w pos) (mem a) (waiting p.states b) =
      .move (painting p.states b) (mem a) .stay .right := by cases b <;> exact aux_action p _ _ _
  have first := move (widen run (Nat.le_succ (2*pk))) firstRule
    (show TapeMachine.shift a .right + 1 ≤ 2*pk+1 by dsimp [a,payloadPos,TapeMachine.shift]; omega)
  have address : TapeMachine.shift a .right = 2*x+2 := rfl
  have onGap : Here p w (2*pk+1) (.inl (painting p.states b)) pos (2*x+2) mem := by
    change Here p w (2*pk+1) (.inl (painting p.states b)) (min pos (w.length+1))
      (TapeMachine.shift a .right) (store mem a (mem a)) at first
    simpa only [min_eq_left fit,address,store_read] using first
  have paintRule : action p (TapeMachine.scanInput w pos) (mem (2*x+2)) (painting p.states b) =
      .move (stopping p.states b) (some true) .stay .stay := by cases b <;> exact aux_action p _ _ _
  have second := move onGap paintRule space
  have painted : Here p w (2*pk+1) (.inl (stopping p.states b)) pos (2*x+2) (HeadShuttle.marked 0 (x+1) m) := by
    simpa only [TapeMachine.shift,min_eq_left fit,mem,MarkedWriter.paint_work] using second
  have stopRule : action p (TapeMachine.scanInput w pos) (HeadShuttle.marked 0 (x+1) m (2*x+2)) (stopping p.states b) =
      .halt b := by cases b <;> exact aux_action p _ _ _
  exact halt_here painted stopRule

def markedProducer := machine TwoPassWriter.producer

theorem marked_output (w : Word) (a : Original.Syntax 0) (valid : Encoding.decode 0 w = some a) :
    ∃ t h, ImageReady markedProducer w (searchWord w) t (w.length+1) h ∧ h ≤ 2*rawBound w.length+1 := by
  obtain ⟨t,pk,room,lim,raw⟩ := decoded_production w a valid
  let dst := searchWord w
  let bs := ScanWriter.bits dst
  have sim := simulation TwoPassWriter.producer w t
  rw [raw] at sim
  have ready : Here TwoPassWriter.producer w (2*pk) (.inl (waiting TwoPassWriter.producer.states true))
      (w.length+1) (payloadPos bs.length) (MarkedWriter.spread (ScanWriter.image bs)) := sim
  obtain ⟨k,h,small,run⟩ := marked_finish TwoPassWriter.producer w true (w.length+1) bs.length pk
    (ScanWriter.image bs) (le_refl _) room ready
  have base : bs.length+1 = workBase dst.length := by
    simp only [bs,ScanWriter.bits_length,workBase]
  have addr : 2*bs.length+2 = 2*workBase dst.length := by omega
  change TapeMachine.after markedProducer w k = atCell (.inr true) (w.length+1) (2*bs.length+2)
    k h (HeadShuttle.marked 0 (bs.length+1) (ScanWriter.image bs)) at run
  rw [addr,base,← show splitMemory dst (fun _ => none) = ScanWriter.image bs from initial_image dst] at run
  exact ⟨k,h,run,by omega⟩

theorem marked_cap (L : Nat) : 2*rawBound L+1 ≤ searchCap L := by
  let S := nodeBound L
  have five : 5 ≤ S := le_max_left _ _
  have scale : 60*L+1 ≤ S := le_max_right _ _
  have tower : 1 ≤ (2:Nat)^(2^(2*S+8)) := Nat.succ_le_of_lt (by positivity)
  change 2*(4*(S*(S+1)) + 10*L + 20)+1 ≤
    2*(4*(S*(S+1))+1+(5*2^(2^(2*S+8))+3*S+4))
  omega

/-- Supply the marked tape and the peak bound required by the existing
validated search pipeline on every well-formed closed input. -/
theorem produces_compact : ProducesCompact markedProducer := by
  intro w valid
  obtain ⟨a,eqn⟩ := valid
  have decoded : Encoding.decode 0 w = some a := by
    rw [← eqn]
    exact Encoding.decode_encode a
  obtain ⟨k,h,ready,lim⟩ := marked_output w a decoded
  exact ⟨k,w.length+1,h,ready,lim.trans (marked_cap w.length)⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader.AtomicTemplate.MatrixTraversal.MatrixJoin.MatrixFrames.OccurrenceAlignment.WholeWord.TwoPassWriter.MarkedImage
