module

public import PresburgerExactLengthWriter

/-! Read the token image left on the work tape by the exact-length reduction.
A binary decision tree in finite control reads one work cell per tick. Node 1
is its root, node 0 denotes the right endmarker, and nodes 16 through 31 are
the leaves. The logical left endmarker is determined by input position zero. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput

def child (q : Fin 32) (b : Bool) : Fin 32 :=
  ⟨(2*q.val + (if b then 1 else 0)) % 32, Nat.mod_lt _ (by decide)⟩

def leaf (a b c d : Bool) : Fin 32 := child (child (child (child 1 a) b) c) d

def result (q : Fin 32) : Option TapeMachine.InputSymbol :=
  match q.val with
  | 0 => some .rightEnd
  | 16 => some (.token .zero)
  | 24 => some (.token .var)
  | 20 => some (.token .indexStep)
  | 28 => some (.token .indexEnd)
  | 18 => some (.token .succ)
  | 26 => some (.token .add)
  | 22 => some (.token .eq)
  | 30 => some (.token .neg)
  | 17 => some (.token .conj)
  | 25 => some (.token .disj)
  | 21 => some (.token .imp)
  | 29 => some (.token .iff)
  | 19 => some (.token .ex)
  | 27 => some (.token .all)
  | _ => none

def blockResult (m : Nat → Option Bool) : Option TapeMachine.InputSymbol :=
  match m 0 with
  | none => some .rightEnd
  | some a => do
    let b ← m 1
    let c ← m 2
    let d ← m 3
    result (leaf a b c d)

def window (m : Nat → Option Bool) (j : Nat) : Nat → Option Bool := fun h => m (4*j+h)

def observe (m : Nat → Option Bool) : Nat → Option TapeMachine.InputSymbol
  | 0 => some .leftEnd
  | j+1 => blockResult (window m j)

theorem token_result (t : Encoding.Token) :
    let x := (ComputabilityFoundation.tokenToFin t).val
    result (leaf (x.testBit 0) (x.testBit 1) (x.testBit 2) (x.testBit 3)) = some (.token t) := by
  cases t <;> decide

theorem invalid_leaves : result 23 = none ∧ result 31 = none := by decide

theorem first_block (t : Encoding.Token) (tail : TapeMachine.Word) :
    blockResult (window (image (bits (t::tail))) 0) = some (.token t) := token_result t

theorem next_window (t : Encoding.Token) (tail : TapeMachine.Word) (j : Nat) :
    window (image (bits (t::tail))) (j+1) = window (image (bits tail)) j := by
  funext i
  unfold window
  rw [show 4*(j+1)+i = (4*j+i)+4 by omega]
  rfl

theorem image_scan (w : TapeMachine.Word) (i : Nat) :
    observe (image (bits w)) i = some (TapeMachine.scanInput w i) := by
  cases i with
  | zero => rfl
  | succ j =>
    induction w generalizing j with
    | nil => simp [observe,blockResult,window,bits,image,TapeMachine.scanInput]
    | cons t tail ih =>
      cases j with
      | zero => exact first_block t tail
      | succ j =>
        change blockResult (window (image (bits (t::tail))) (j+1)) = _
        rw [next_window]
        simpa [observe,TapeMachine.scanInput] using ih j

/-- Each reading transition writes back the bit it saw. The physical source
input head stays still. A truncated nonempty nibble takes the rejecting halt. -/
def reader : TapeMachine.Program where
  states := 32
  start := 1
  transition q _ cell :=
    if 0 < q.val ∧ q.val < 16 then
      match cell with
      | some b => .move (child q b) (some b) .stay .right
      | none => if q.val = 1 then .move 0 none .stay .stay else .halt false
    else .halt (result q).isSome

def station (q : Fin 32) (pos addr time peak : Nat) (m : Nat → Option Bool) :
    TapeMachine.Config reader.states := ⟨.inl q,pos,addr,m,time,peak⟩

def runFrom (src : TapeMachine.Word) (c : TapeMachine.Config reader.states) :
    Nat → TapeMachine.Config reader.states
  | 0 => c
  | n+1 => TapeMachine.tick reader src (runFrom src c n)

theorem keep_cell (m : Nat → Option Bool) (addr : Nat) :
    (fun i => if i=addr then m addr else m i) = m := by
  funext i
  by_cases h : i=addr
  · subst i; simp
  · simp only [ite_eq_right h]

theorem read_bit (src : TapeMachine.Word) (m : Nat → Option Bool) (q : Fin 32)
    (pos addr time peak : Nat) (b : Bool) (live : 0 < q.val ∧ q.val < 16)
    (inputFit : pos ≤ src.length+1) (spaceFit : addr+2 ≤ peak) (cell : m addr = some b) :
    TapeMachine.tick reader src (station q pos addr time peak m) =
      station (child q b) pos (addr+1) (time+1) peak m := by
  have same : (fun i => if i=addr then some b else m i) = m := by
    simpa only [cell] using keep_cell m addr
  simp only [TapeMachine.tick,station,reader,ite_eq_left live,cell,TapeMachine.perform,TapeMachine.shift,
    min_eq_left inputFit,max_eq_left spaceFit]
  exact congrArg (station (child q b) pos (addr+1) (time+1) peak) same

theorem root_blank (src : TapeMachine.Word) (m : Nat → Option Bool) (pos addr time peak : Nat)
    (inputFit : pos ≤ src.length+1) (spaceFit : addr+1 ≤ peak) (cell : m addr = none) :
    TapeMachine.tick reader src (station 1 pos addr time peak m) = station 0 pos addr (time+1) peak m := by
  have same : (fun i => if i=addr then none else m i) = m := by
    simpa only [cell] using keep_cell m addr
  have blankAction (symbol : TapeMachine.InputSymbol) :
      reader.transition (1 : Fin 32) symbol none =
        TapeMachine.Action.move (0 : Fin 32) none .stay .stay := rfl
  change TapeMachine.perform src (station 1 pos addr time peak m)
    (reader.transition (1 : Fin 32) (TapeMachine.scanInput src pos) (m addr)) = _
  rw [cell,blankAction]
  simp only [TapeMachine.perform,station,TapeMachine.shift,min_eq_left inputFit,max_eq_left spaceFit]
  exact congrArg (station 0 pos addr (time+1) peak) same

theorem read_four (src : TapeMachine.Word) (m : Nat → Option Bool) (pos addr time peak : Nat)
    (a b c d : Bool) (inputFit : pos ≤ src.length+1) (spaceFit : addr+5 ≤ peak)
    (h0 : m addr = some a) (h1 : m (addr+1) = some b)
    (h2 : m (addr+2) = some c) (h3 : m (addr+3) = some d) :
    runFrom src (station 1 pos addr time peak m) 4 =
      station (leaf a b c d) pos (addr+4) (time+4) peak m := by
  have l0 : 0 < (1 : Fin 32).val ∧ (1 : Fin 32).val < 16 := by decide
  have l1 : 0 < (child 1 a).val ∧ (child 1 a).val < 16 := by cases a <;> decide
  have l2 : 0 < (child (child 1 a) b).val ∧ (child (child 1 a) b).val < 16 := by
    cases a <;> cases b <;> decide
  have l3 : 0 < (child (child (child 1 a) b) c).val ∧ (child (child (child 1 a) b) c).val < 16 := by
    cases a <;> cases b <;> cases c <;> decide
  simp only [runFrom]
  rw [read_bit src m 1 pos addr time peak a l0 inputFit (by omega) h0,
    read_bit src m _ pos (addr+1) (time+1) peak b l1 inputFit (by omega) h1,
    read_bit src m _ pos (addr+2) (time+2) peak c l2 inputFit (by omega) h2,
    read_bit src m _ pos (addr+3) (time+3) peak d l3 inputFit (by omega) h3]; rfl

theorem image_skip (u v : List Bool) (i : Nat) : image (u++v) (u.length+i) = image v i := by
  induction u with
  | nil => simp only [List.nil_append,List.length_nil,Nat.zero_add]
  | cons x xs ih =>
    simpa only [List.cons_append,List.length_cons,Nat.succ_add,image] using ih

/-- For any split at a token boundary, four real ticks give its code in
control and leave the work head at the beginning of the following block. -/
theorem read_token (src pre tail : TapeMachine.Word) (t : Encoding.Token) (pos time peak : Nat)
    (inputFit : pos ≤ src.length+1) (spaceFit : 4*pre.length+5 ≤ peak) :
    let m := image (bits (pre ++ t::tail))
    ∃ q : Fin 32, result q = some (.token t) ∧
      runFrom src (station 1 pos (4*pre.length) time peak m) 4 =
        station q pos (4*pre.length+4) (time+4) peak m := by
  dsimp only
  let x := (ComputabilityFoundation.tokenToFin t).val
  refine ⟨leaf (x.testBit 0) (x.testBit 1) (x.testBit 2) (x.testBit 3),token_result t,?_⟩
  have get (i : Nat) : image (bits (pre ++ t::tail)) (4*pre.length+i) = image (bits (t::tail)) i := by
    rw [bits_append,← bits_length pre,image_skip]
  apply read_four _ _ _ _ _ _ _ _ _ _ inputFit spaceFit
  · exact get 0
  · exact get 1
  · exact get 2
  · exact get 3

theorem read_end (src w : TapeMachine.Word) (pos time peak : Nat)
    (inputFit : pos ≤ src.length+1) (spaceFit : 4*w.length+1 ≤ peak) :
    let m := image (bits w)
    TapeMachine.tick reader src (station 1 pos (4*w.length) time peak m) =
      station 0 pos (4*w.length) (time+1) peak m := by
  dsimp only
  apply root_blank _ _ _ _ _ _ inputFit spaceFit
  rw [← bits_length w]
  exact image_end _

/-- Name the tape projection while the program and time are abstract. -/
def runTape (p : TapeMachine.Program) (src : TapeMachine.Word) (time : Nat) :
    Nat → Option Bool :=
  (TapeMachine.after p src time).tape

theorem tape_of_run (p : TapeMachine.Program) (src : TapeMachine.Word)
    (time pos : Nat) (out : List Bool)
    (h : TapeMachine.after p src time = view (.inr true) pos out time) :
    runTape p src time = image out :=
  congrArg (fun c : TapeMachine.Config p.states => c.tape) h

/-- The physical work tape of the exact-length writer at its finish time. -/
def writtenTape (p : TapeMachine.Program) (neg : Bool) (src : TapeMachine.Word) :
    Nat → Option Bool :=
  runTape (program (exactSchedule p neg)) src (exactTime p src.length)

/-- Unfold the writer at function type, before any input or clock is supplied. -/
theorem writtenTape_def :
    writtenTape = (fun p neg src =>
      runTape (program (exactSchedule p neg)) src (exactTime p src.length)) := rfl

theorem writer_image (p : TapeMachine.Program) (neg : Bool) (src : TapeMachine.Word) :
    writtenTape p neg src = image (bits (Encoding.encodeFormula (targetSentence p neg src))) :=
  Eq.trans (congrFun (congrFun (congrFun writtenTape_def p) neg) src)
    (tape_of_run (program (exactSchedule p neg)) src (exactTime p src.length) (src.length+1)
      (bits (Encoding.encodeFormula (targetSentence p neg src))) (exact_run p neg src))

theorem written_token (p : TapeMachine.Program) (neg : Bool) (src pre tail : TapeMachine.Word)
    (t : Encoding.Token) (splitWord : Encoding.encodeFormula (targetSentence p neg src) = pre ++ t::tail) :
    let peak := 4*(Encoding.encodeFormula (targetSentence p neg src)).length+1
    let time := exactTime p src.length
    let m := writtenTape p neg src
    ∃ q : Fin 32, result q = some (.token t) ∧
      runFrom src (station 1 (src.length+1) (4*pre.length) time peak m) 4 =
        station q (src.length+1) (4*pre.length+4) (time+4) peak m := by
  dsimp only
  rw [writer_image,splitWord]
  exact read_token src pre tail t _ _ _ (Nat.le_refl _) (by
    simp only [List.length_append,List.length_cons]; omega)

theorem written_end (p : TapeMachine.Program) (neg : Bool) (src : TapeMachine.Word) :
    let N := (Encoding.encodeFormula (targetSentence p neg src)).length
    let m := writtenTape p neg src
    let time := exactTime p src.length
    TapeMachine.tick reader src (station 1 (src.length+1) (4*N) time (4*N+1) m) =
      station 0 (src.length+1) (4*N) (time+1) (4*N+1) m := by
  dsimp only
  rw [writer_image]
  exact read_end src _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)

theorem written_scan (p : TapeMachine.Program) (neg : Bool) (src : TapeMachine.Word) (i : Nat) :
    observe (writtenTape p neg src) i =
      some (TapeMachine.scanInput (Encoding.encodeFormula (targetSentence p neg src)) i) := by
  rw [writer_image,image_scan]

def selectAction (p : TapeMachine.Program) (q : Fin p.states) (m : Nat → Option Bool)
    (i : Nat) (work : Option Bool) : Option (TapeMachine.Action p.states) :=
  (observe m i).map (fun s => p.transition q s work)

theorem written_action (p decider : TapeMachine.Program) (neg : Bool) (src : TapeMachine.Word)
    (q : Fin decider.states) (i : Nat) (work : Option Bool) :
    selectAction decider q (writtenTape p neg src) i work =
      some (decider.transition q (TapeMachine.scanInput (Encoding.encodeFormula (targetSentence p neg src)) i) work) := by
  exact congrArg (fun observation : Option TapeMachine.InputSymbol =>
    observation.map (fun symbol => decider.transition q symbol work)) (written_scan p neg src i)

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput
