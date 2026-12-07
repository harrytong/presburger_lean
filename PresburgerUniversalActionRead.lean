module

public import PresburgerUniversalRowRank

/-! Physical decoding at the opcode selected by the universal row scanner.
A move leaves its three finite fields in live control and the input head on
the unary next-state field. That field can have any length. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader

abbrev ReadState := Fin 41

def slot (i : Nat) : ReadState := ⟨i % 41, Nat.mod_lt _ (by decide)⟩

def motionDigit : TapeMachine.Motion → Nat
  | .left => 0
  | .stay => 1
  | .right => 2

def writeState (v : Option Bool) := slot (2 + RankWriter.workNumber v)

def inputState (v : Option Bool) (di : TapeMachine.Motion) :=
  slot (5 + 3 * RankWriter.workNumber v + motionDigit di)

def moveState (v : Option Bool) (di dw : TapeMachine.Motion) :=
  slot (14 + 9 * RankWriter.workNumber v + 3 * motionDigit di + motionDigit dw)

/-- The three fields of the instruction are available to a finite continuation. -/
def fields (q : ReadState) : Option (Option Bool × TapeMachine.Motion × TapeMachine.Motion) :=
  if q.val < 14 then none else
    let t := q.val - 14
    let motion : Nat → TapeMachine.Motion := fun (d : Nat) => match d with
      | 0 => TapeMachine.Motion.left | 1 => .stay | _ => .right
    let v : Option Bool := match t / 9 with
      | 0 => none | 1 => some false | _ => some true
    some (v, motion ((t / 3) % 3), motion (t % 3))

theorem fields_move (v : Option Bool) (di dw : TapeMachine.Motion) :
    fields (moveState v di dw) = some (v,di,dw) := by
  cases v with
  | none => cases di <;> cases dw <;> rfl
  | some b => cases b <;> cases di <;> cases dw <;> rfl

def advance (q : ReadState) (cell : Option Bool) : TapeMachine.Action 41 :=
  .move q cell .right .stay

def decodeCode (q : ReadState) (sym : TapeMachine.InputSymbol) (cell : Option Bool) :
    TapeMachine.Action 41 :=
  if q.val = 0 then
    match sym with
    | .token .zero => .halt false
    | .token .var => .halt true
    | .token .add => advance 1 cell
    | _ => .halt false
  else if q.val < 14 then
    let base := 3*q.val - 1
    match sym with
    | .token .zero => advance (slot base) cell
    | .token .var => advance (slot (base+1)) cell
    | .token .succ => advance (slot (base+2)) cell
    | _ => .halt false
  else .halt false

def readerProgram : TapeMachine.Program := ⟨41,0,decodeCode⟩

def readerRun (w : TapeMachine.Word) : Nat → TapeMachine.Config 41 → TapeMachine.Config 41
  | 0,c => c
  | n+1,c => readerRun w n (TapeMachine.tick readerProgram w c)

theorem write_tag (v cell : Option Bool) :
    decodeCode 1 (.token (workTag v)) cell = advance (writeState v) cell := by
  cases v with
  | none => rfl
  | some b => cases b <;> rfl

theorem input_tag (v cell : Option Bool) (di : TapeMachine.Motion) :
    decodeCode (writeState v) (.token (motionTag di)) cell = advance (inputState v di) cell := by
  cases v with
  | none => cases di <;> rfl
  | some b => cases b <;> cases di <;> rfl

theorem work_tag (v cell : Option Bool) (di dw : TapeMachine.Motion) :
    decodeCode (inputState v di) (.token (motionTag dw)) cell = advance (moveState v di dw) cell := by
  cases v with
  | none => cases di <;> cases dw <;> rfl
  | some b => cases b <;> cases di <;> cases dw <;> rfl

theorem advance_tick (w : TapeMachine.Word) (m : Memory) (q u : ReadState)
    (pos x tm pk : Nat) (tok : Encoding.Token)
    (seen : TapeMachine.scanInput w pos = .token tok)
    (act : decodeCode q (.token tok) (m x) = advance u (m x))
    (fit : pos+1 ≤ w.length+1) (room : x+1 ≤ pk) :
    TapeMachine.tick readerProgram w (atCell (.inl q) pos x tm pk m) =
      atCell (.inl u) (pos+1) x (tm+1) pk m := by
  change TapeMachine.perform w (atCell (.inl q) pos x tm pk m)
    (decodeCode q (TapeMachine.scanInput w pos) (m x)) = _
  rw [seen,act]
  change atCell (.inl u) (min (pos+1) (w.length+1)) x (tm+1) (max pk (x+1))
    (fun j => if j=x then m x else m j) = _
  rw [min_eq_left fit,max_eq_left room,keep_cell]

theorem read_halt {n : Nat} (b : Bool) (w : TapeMachine.Word) (m : Memory) (pos x tm pk : Nat)
    (row : Reads w pos (actionWord (.halt b : TapeMachine.Action n))) :
    readerRun w 1 (atCell (.inl 0) pos x tm pk m) = atCell (.inr b) pos x (tm+1) pk m := by
  change TapeMachine.perform w (atCell (.inl (0 : ReadState)) pos x tm pk m)
    (decodeCode 0 (TapeMachine.scanInput w pos) (m x)) = _
  cases b <;> rw [row.1] <;> rfl

theorem read_move {n : Nat} (next : Fin n) (v : Option Bool) (di dw : TapeMachine.Motion)
    (w : TapeMachine.Word) (m : Memory) (pos x tm pk : Nat)
    (row : Reads w pos (actionWord (.move next v di dw))) (room : x+1 ≤ pk) :
    readerRun w 4 (atCell (.inl 0) pos x tm pk m) =
      atCell (.inl (moveState v di dw)) (pos+4) x (tm+4) pk m ∧
    Reads w (pos+4) (Encoding.encodeIndex next.val) := by
  obtain ⟨s0,f0,s1,f1,s2,f2,s3,f3,tail⟩ := row
  refine ⟨?_,tail⟩
  have h0 := advance_tick w m 0 1 pos x tm pk .add s0 rfl f0 room
  have h1 := advance_tick w m 1 (writeState v) (pos+1) x (tm+1) pk (workTag v) s1
    (write_tag v (m x)) f1 room
  have h2 := advance_tick w m (writeState v) (inputState v di) (pos+2) x (tm+2) pk
    (motionTag di) s2 (input_tag v (m x) di) f2 room
  have h3 := advance_tick w m (inputState v di) (moveState v di dw) (pos+3) x (tm+3) pk
    (motionTag dw) s3 (work_tag v (m x) di dw) f3 room
  have two := (congrArg (TapeMachine.tick readerProgram w) h0).trans h1
  have three := (congrArg (TapeMachine.tick readerProgram w) two).trans h2
  exact (congrArg (TapeMachine.tick readerProgram w) three).trans h3

def decodedRow {n : Nat} (act : TapeMachine.Action n) (w : TapeMachine.Word) (m : Memory)
    (pos x tm pk : Nat) : Prop :=
  match act with
  | .halt b => readerRun w 1 (atCell (.inl 0) pos x tm pk m) = atCell (.inr b) pos x (tm+1) pk m
  | .move next v di dw =>
    readerRun w 4 (atCell (.inl 0) pos x tm pk m) =
      atCell (.inl (moveState v di dw)) (pos+4) x (tm+4) pk m ∧
    Reads w (pos+4) (Encoding.encodeIndex next.val)

theorem decode_row_of_reads {n : Nat} (act : TapeMachine.Action n) (w : TapeMachine.Word)
    (m : Memory) (pos x tm pk : Nat) (room : x+1 ≤ pk) :
    Reads w pos (actionWord act) → decodedRow act w m pos x tm pk := by
  cases act with
  | halt b => exact read_halt (n:=n) b w m pos x tm pk
  | move next v di dw => exact fun row => read_move next v di dw w m pos x tm pk row room

theorem selected_row (p : TapeMachine.Program) (pre post : List (Dispatch.Key p.states))
    (key : Dispatch.Key p.states) (keys : Dispatch.keys p.states = pre ++ key :: post)
    (pad : TapeMachine.Word) (m : Memory) (x tm pk : Nat) (room : x+1 ≤ pk) :
    decodedRow (tableOf p key) (description p ++ pad) m ((skipped p pre).length+1) x tm pk := by
  have row : Reads (description p ++ pad) ((skipped p pre).length+1) (actionWord (tableOf p key)) := by
    rw [layout_word p pre post key keys pad]
    exact reads_segment _ _ _
  exact decode_row_of_reads _ _ _ _ _ _ _ room row

/-- The two routines meet at the same physical tape, addresses, clock and peak.
The decoder is entered at its start control at the scanner's successful halt. -/
theorem seek_then_decode (p : TapeMachine.Program) (s : Fin p.states)
    (a : TapeMachine.InputSymbol) (v : Option Bool) (pad : TapeMachine.Word)
    (m : Memory) (g tm pk : Nat) :
    let r := RankWriter.rowRank s a v
    let tape := RankWriter.resultTape m g r
    let high := max pk (g+1+r+1)
    let w := description p ++ pad
    ∃ off, walkRun w (off+2) (atCell (.inl scanner.start) 0 (g+1) tm high tape) =
        atCell (.inr true) (off+1) (g+1+r) (tm+(off+2)) high tape ∧
      decodedRow (p.transition s a v) w tape (off+1) (g+1+r) (tm+(off+2)) high := by
  obtain ⟨pre,post,keys,_,scan⟩ := RankWriter.search_rank p s a v pad m g tm pk
  refine ⟨(skipped p pre).length,scan,?_⟩
  exact selected_row p pre post (s,a,v) keys pad _ _ _ _ (Nat.le_max_right _ _)

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader
