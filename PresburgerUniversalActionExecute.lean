module

public import PresburgerUniversalActionRead

/-! Interpret a selected row with one fixed program. The physical input is the
description; the marked work tape carries the simulated input and work memory.
Entry requires the physical work head on its marker, and the logical left-end
bit in the entry control. The logical next state stays on the description tape. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute

/-- Finite instruction register. The jump target is the unary field on the
physical input, so no simulated state number is compiled into this table. -/
def instructions : TapeMachine.Program where
  states := 41
  start := 0
  transition q _ _ := match fields q with
    | some (v,di,dw) => .move q v di dw
    | none => .halt false

theorem instruction_move (v : Option Bool) (di dw : TapeMachine.Motion)
    (s : TapeMachine.InputSymbol) (old : Option Bool) :
    instructions.transition (moveState v di dw) s old = .move (moveState v di dw) v di dw := by
  cases v with
  | none => cases di <;> cases dw <;> rfl
  | some b => cases b <;> cases di <;> cases dw <;> rfl

abbrev TotalState := Fin (82 + capacity 41)

def bodyState (k : Fin (capacity 41)) : TotalState := simState 82 k

def frontState (l : Bool) (q : ReadState) : TotalState :=
  writerState (capacity 41) (appendDigit q (bitCode l))

def routeState (l : Bool) (q : ReadState) : TotalState :=
  if q.val < 14 then frontState l q else bodyState (packReg (ready q l))

def frontCode (k : Fin 82) (sym : TapeMachine.InputSymbol) (cell : Option Bool) :=
  let pair := splitDigit (n:=41) 2 (by decide) k
  liftAction (routeState (decide (pair.2.val=1))) (decodeCode pair.1 sym cell)

def program : TapeMachine.Program where
  states := 82 + capacity 41
  start := frontState true 0
  transition k sym cell :=
    if h : k.val < 82 then
      frontCode ⟨k.val,h⟩ sym cell
    else
      let u : Fin (capacity 41) := ⟨k.val-82,by have := k.isLt; omega⟩
      liftAction bodyState ((machine instructions).transition u sym cell)

theorem front_rule (l : Bool) (q : ReadState) (sym : TapeMachine.InputSymbol) (cell : Option Bool) :
    program.transition (frontState l q) sym cell =
      liftAction (routeState l) (decodeCode q sym cell) := by
  have fit := (appendDigit q (bitCode l)).isLt
  unfold program
  dsimp only
  rw [dite_eq_left (show (frontState l q).val<82 from fit)]
  change frontCode (appendDigit q (bitCode l)) sym cell = _
  simp only [frontCode,split_append,bit_inverse]

theorem body_rule (q : Fin (capacity 41)) (sym : TapeMachine.InputSymbol) (cell : Option Bool) :
    program.transition (bodyState q) sym cell =
      liftAction bodyState ((machine instructions).transition q sym cell) := by
  have miss : ¬(bodyState q).val < 82 := by change ¬82+q.val<82; omega
  unfold program
  dsimp only
  rw [dite_eq_right miss]
  let u : Fin (capacity 41) := ⟨(bodyState q).val-82,by
    have h := (bodyState q).isLt
    omega⟩
  have same : u=q := Fin.ext (by change 82+q.val-82=q.val; omega)
  change liftAction bodyState ((machine instructions).transition u sym cell) = _
  rw [same]

def steps (src : TapeMachine.Word) : Nat → TapeMachine.Config (82+capacity 41) →
    TapeMachine.Config (82+capacity 41)
  | 0,c => c
  | t+1,c => steps src t (TapeMachine.tick program src c)

theorem steps_add (src : TapeMachine.Word) (a b : Nat) (c : TapeMachine.Config (82+capacity 41)) :
    steps src (a+b) c = steps src b (steps src a c) := by
  induction a generalizing c with
  | zero => simp only [Nat.zero_add,steps]
  | succ a ih => simpa only [Nat.succ_add,steps] using ih (TapeMachine.tick program src c)

theorem front_tick (src : TapeMachine.Word) (l : Bool) (q : ReadState) (live : q.val<14)
    (pos x tm pk : Nat) (m : Memory) :
    let c := atCell (.inl q) pos x tm pk m
    TapeMachine.tick program src (liftConfig (routeState l) c) =
      liftConfig (routeState l) (TapeMachine.tick readerProgram src c) := by
  let c := atCell (.inl q) pos x tm pk m
  change TapeMachine.perform src (liftConfig (routeState l) c)
    (program.transition (routeState l q) (TapeMachine.scanInput src pos) (m x)) = _
  rw [show routeState l q=frontState l q from ite_eq_left live,front_rule]
  exact lift_perform (routeState l) src c _

theorem body_tick (src : TapeMachine.Word) (c : TapeMachine.Config (capacity 41)) :
    TapeMachine.tick program src (liftConfig bodyState c) =
      liftConfig bodyState (TapeMachine.tick (machine instructions) src c) := by
  rcases c with ⟨ctl,pos,x,m,tm,pk⟩
  cases ctl with
  | inr b => rfl
  | inl q =>
    let c := atCell (.inl q) pos x tm pk m
    change TapeMachine.perform src (liftConfig bodyState c)
      (program.transition (bodyState q) (TapeMachine.scanInput src pos) (m x)) = _
    rw [body_rule]
    exact lift_perform bodyState src c _

theorem body_steps (src : TapeMachine.Word) (t : Nat) (c : TapeMachine.Config (capacity 41)) :
    steps src t (liftConfig bodyState c) = liftConfig bodyState (run instructions src t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    change steps src t (TapeMachine.tick program src (liftConfig bodyState c)) = _
    rw [body_tick]
    exact ih _

def entryFrame (l : Bool) (pos x tm pk : Nat) (m : Memory) :=
  liftConfig (routeState l) (atCell (.inl (0 : ReadState)) pos x tm pk m)

theorem halt_row {n : Nat} (b l : Bool) (src : TapeMachine.Word) (m : Memory) (pos x tm pk : Nat)
    (row : Reads src pos (actionWord (.halt b : TapeMachine.Action n))) :
    steps src 1 (entryFrame l pos x tm pk m) = atCell (.inr b) pos x (tm+1) pk m := by
  have step := front_tick src l 0 (by decide) pos x tm pk m
  exact step.trans (congrArg (liftConfig (routeState l)) (read_halt (n:=n) b src m pos x tm pk row))

theorem tag_tick (src : TapeMachine.Word) (m : Memory) (l : Bool) (q u : ReadState) (live : q.val<14)
    (pos x tm pk : Nat) (tok : Encoding.Token) (seen : TapeMachine.scanInput src pos=.token tok)
    (act : decodeCode q (.token tok) (m x)=advance u (m x)) (fit : pos+1 ≤ src.length+1) (room : x+1≤pk) :
    TapeMachine.tick program src (liftConfig (routeState l) (atCell (.inl q) pos x tm pk m)) =
      liftConfig (routeState l) (atCell (.inl u) (pos+1) x (tm+1) pk m) :=
  (front_tick src l q live pos x tm pk m).trans
    (congrArg (liftConfig (routeState l)) (advance_tick src m q u pos x tm pk tok seen act fit room))

theorem decode_entry {n : Nat} (next : Fin n) (v : Option Bool) (di dw : TapeMachine.Motion)
    (src : TapeMachine.Word) (m : Memory) (l : Bool) (pos x tm pk : Nat)
    (row : Reads src pos (actionWord (.move next v di dw))) (room : x+1≤pk) :
    steps src 4 (entryFrame l pos x tm pk m) =
      liftConfig bodyState (frame (ready (moveState v di dw) l) (pos+4) x (tm+4) pk m) ∧
      Reads src (pos+4) (Encoding.encodeIndex next.val) := by
  obtain ⟨s0,f0,s1,f1,s2,f2,s3,f3,tail⟩ := row
  refine ⟨?_,tail⟩
  have hw : (writeState v).val<14 := by
    cases v with | none => decide | some b => cases b <;> decide
  have hi : (inputState v di).val<14 := by
    cases v with | none => cases di <;> decide | some b => cases b <;> cases di <;> decide
  have hm : ¬(moveState v di dw).val<14 := by
    cases v with
    | none => cases di <;> cases dw <;> decide
    | some b => cases b <;> cases di <;> cases dw <;> decide
  have t0 := tag_tick src m l 0 1 (by decide) pos x tm pk .add s0 rfl f0 room
  have t1 := tag_tick src m l 1 (writeState v) (by decide) (pos+1) x (tm+1) pk _
    s1 (write_tag v (m x)) f1 room
  have t2 := tag_tick src m l (writeState v) (inputState v di) hw (pos+2) x (tm+2) pk _
    s2 (input_tag v (m x) di) f2 room
  have t3 := tag_tick src m l (inputState v di) (moveState v di dw) hi (pos+3) x (tm+3) pk _
    s3 (work_tag v (m x) di dw) f3 room
  have two := (congrArg (TapeMachine.tick program src) t0).trans t1
  have three := (congrArg (TapeMachine.tick program src) two).trans t2
  have four := (congrArg (TapeMachine.tick program src) three).trans t3
  have route : routeState l (moveState v di dw) = bodyState (packReg (ready (moveState v di dw) l)) :=
    ite_eq_right hm
  exact four.trans (congrArg (fun q : TotalState => atCell (.inl q) (pos+4) x (tm+4) pk m) route)

def cycleCost (w : TapeMachine.Word) (i j : Nat) (di dw : TapeMachine.Motion) :=
  4 + MoveCycle.moveTicks w i j di dw

theorem cost_bound (w : TapeMachine.Word) (i j : Nat) (di dw : TapeMachine.Motion) :
    cycleCost w i j di dw ≤ 4*(workBase w.length+j)+49 := by
  have h := MoveCycle.moveTicks_le w i j di dw
  unfold cycleCost
  omega

/-- Execute the selected encoded move, including both head boundaries. The
physical source head at exit is the pointer to the jump target for later use. -/
theorem move_row {n : Nat} (next : Fin n) (v : Option Bool) (di dw : TapeMachine.Motion)
    (src w : TapeMachine.Word) (work : Memory) (pos i j tm pk : Nat)
    (row : Reads src pos (actionWord (.move next v di dw))) (fit : i≤w.length+1)
    (room : 2*(workBase w.length+j)+1≤pk) :
    let b := workBase w.length+j
    let i' := MarkerMove.inputNext w.length i di
    let b' := workBase w.length+TapeMachine.shift j dw
    let mem := marked (MarkerMove.anchor i) b (splitMemory w work)
    let mem' := marked (MarkerMove.anchor i') b' (splitMemory w (store work j v))
    steps src (cycleCost w i j di dw) (entryFrame (decide (i=0)) pos (2*b) tm pk mem) =
      liftConfig bodyState (frame (ready (moveState v di dw) (decide (i'=0)))
        (pos+4) (2*b') (tm+cycleCost w i j di dw) (max (max pk (2*b+2)) (2*b'+1)) mem') ∧
      Reads src (pos+4) (Encoding.encodeIndex next.val) := by
  dsimp only
  let b := workBase w.length+j
  let mem := marked (MarkerMove.anchor i) b (splitMemory w work)
  obtain ⟨enter,field⟩ := decode_entry next v di dw src mem (decide (i=0)) pos (2*b) tm pk row room
  have hp : pos+4 ≤ src.length+1 := row.2.2.2.2.2.2.2.1
  have moved := MoveCycle.move_cycle instructions w src (moveState v di dw) (moveState v di dw)
    work i j (pos+4) (tm+4) pk v di dw
    fit hp room (instruction_move v di dw _ _)
  dsimp only at moved
  refine ⟨?_,field⟩
  let ticks := MoveCycle.moveTicks w i j di dw
  let start := entryFrame (decide (i=0)) pos (2*b) tm pk mem
  let decoded := frame (ready (moveState v di dw) (decide (i=0))) (pos+4) (2*b) (tm+4) pk mem
  have decode := congrArg (steps src ticks) enter
  have simulate := body_steps src ticks decoded
  rw [Nat.add_assoc tm 4 (MoveCycle.moveTicks w i j di dw)] at moved
  exact (steps_add src 4 ticks start).trans
    (decode.trans (simulate.trans (congrArg (liftConfig bodyState) moved)))

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute
