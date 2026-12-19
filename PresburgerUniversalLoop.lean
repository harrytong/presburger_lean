module

public import PresburgerUniversalFrontier

/-! A fixed one-work-tape interpreter with a return edge. A move register
executes the decoded instruction and enters register zero, where the same
controller senses the next pair. The source head retains the unary state field.
A halt at a row opcode remains an ordinary terminal verdict. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.UniversalDispatch.Sense.Frontier.Loop

def engine : TapeMachine.Program where
  states := 41
  start := 0
  transition q _ _ := match fields q with
    | some (v,di,dw) => .move 0 v di dw
    | none => .halt true

def core := machine engine

theorem moving (v : Option Bool) (di dw : TapeMachine.Motion)
    (sym : TapeMachine.InputSymbol) (old : Option Bool) :
    engine.transition (moveState v di dw) sym old = .move (0 : ReadState) v di dw := by
  cases v with
  | none => cases di <;> cases dw <;> rfl
  | some b => cases b <;> cases di <;> cases dw <;> rfl

theorem idle (sym : TapeMachine.InputSymbol) (old : Option Bool) :
    engine.transition (0 : ReadState) sym old = .halt true := rfl

theorem core_run (src : TapeMachine.Word) (t : Nat) (c : TapeMachine.Config (capacity 41)) :
    travelRun core src t c = run engine src t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => exact ih _

def tail := sequence scanner (sequence refiller (sequence cleaner readerProgram))

def route (sym : TapeMachine.InputSymbol) (v : Option Bool) :=
  sequence seeker (sequence (builder sym v) tail)

def span := (route .leftEnd none).states

theorem span_pos : 0<span := lt_of_le_of_lt (Nat.zero_le _) (route .leftEnd none).start.isLt

def observed (key : Fin core.states) := unpackReg (n:=41) key

def branchFor (key : Fin core.states) :=
  let r := observed key
  route ((decoded r.symbol).getD .leftEnd) r.saved

def routes : Bank core.states span := ⟨fun k => (branchFor k).start,fun k => (branchFor k).transition⟩

def openMachine := connect core span_pos routes

def inCore (q : Fin core.states) := writerState (core.states*span) q

def readSlot (q : ReadState) : Fin span :=
  simState seeker.states (simState RankWriter.writer.states (simState scanner.states
    (simState refiller.states (simState cleaner.states q))))

def offset := seeker.states+RankWriter.writer.states+scanner.states+refiller.states+cleaner.states

theorem slot_value (q : ReadState) : (readSlot q).val=offset+q.val := by
  simp only [readSlot,offset,simState,Nat.add_assoc]

/-- Only a reader that has already decoded all three fields takes the back edge. -/
def onStop (key : Fin core.states) (s : Fin span) (cell : Option Bool) (ans : Bool) :
    TapeMachine.Action openMachine.states :=
  if offset+14 ≤ s.val then
    let q := slot (s.val-offset)
    .move (inCore (packReg (ready q (observed key).leftEnd))) cell .stay .stay
  else .halt ans

def routeStop (s : Fin openMachine.states) (cell : Option Bool) (ans : Bool) :
    TapeMachine.Action openMachine.states :=
  if h : s.val<core.states then .halt ans else
    let z : Fin (core.states*span) := ⟨s.val-core.states,by have b := s.isLt; change s.val<core.states+core.states*span at b; omega⟩
    let k := splitDigit span span_pos z
    onStop k.1 k.2 cell ans

theorem stop_in_bank (k : Fin core.states) (s : Fin span) (cell : Option Bool) (ans : Bool) :
    routeStop (bankState k s) cell ans=onStop k s cell ans := by
  let z := appendDigit k s
  have miss : ¬(bankState k s).val<core.states := by change ¬core.states+z.val<core.states; omega
  unfold routeStop
  rw [dite_eq_right miss]
  have sub : (⟨(bankState k s).val-core.states,by
    have b := (bankState k s).isLt
    change (bankState k s).val<core.states+core.states*span at b
    omega⟩ : Fin (core.states*span))=z := Fin.ext (by change core.states+z.val-core.states=z.val; omega)
  simp only [sub,show splitDigit span span_pos z=(k,s) from split_append span_pos k s]

def redirect (p : TapeMachine.Program)
    (stop : Fin p.states → Option Bool → Bool → TapeMachine.Action p.states) : TapeMachine.Program :=
  {p with transition := fun q sym v => match p.transition q sym v with
    | .halt ans => stop q v ans
    | .move u z di dw => .move u z di dw}

def interpreter := redirect openMachine routeStop
def fromBlank := Boot.attach interpreter

/-- Redirecting terminal instructions agrees on every prefix ending in live control. -/
theorem redirect_live (p : TapeMachine.Program)
    (stop : Fin p.states → Option Bool → Bool → TapeMachine.Action p.states)
    (src : TapeMachine.Word) (t : Nat) (c e : TapeMachine.Config p.states)
    (live : ∃ q, e.control=.inl q) (path : travelRun p src t c=e) :
    travelRun (redirect p stop) src t c=e := by
  induction t generalizing c with
  | zero => exact path
  | succ t ih =>
    rcases c with ⟨ctl,pos,x,m,tm,pk⟩
    cases ctl with
    | inr ans =>
      change travelRun p src (t+1) (atCell (.inr ans) pos x tm pk m)=e at path
      rw [stopped_run] at path
      obtain ⟨q,h⟩ := live
      rw [←path] at h
      cases h
    | inl q =>
      let c := atCell (.inl q) pos x tm pk m
      let sym := TapeMachine.scanInput src pos
      change travelRun p src t (TapeMachine.perform src c (p.transition q sym (m x)))=e at path
      cases act : p.transition q sym (m x) with
      | halt ans =>
        rw [act] at path
        change travelRun p src t (atCell (.inr ans) pos x (tm+1) pk m)=e at path
        rw [stopped_run] at path
        obtain ⟨q,h⟩ := live
        rw [←path] at h
        cases h
      | move u z di dw =>
        rw [act] at path
        change travelRun (redirect p stop) src t (TapeMachine.perform src c
          ((redirect p stop).transition q sym (m x)))=_
        simp only [redirect,act]
        exact ih _ path

theorem branch_reader (key : Fin core.states) (q : ReadState) (sym : TapeMachine.InputSymbol)
    (cell : Option Bool) :
    openMachine.transition (bankState key (readSlot q)) sym cell =
      liftAction (bankState key) (liftAction (simState seeker.states)
        (liftAction (simState RankWriter.writer.states) (liftAction (simState scanner.states)
          (liftAction (simState refiller.states) (liftAction (simState cleaner.states) (decodeCode q sym cell)))))) := by
  change (connect core span_pos routes).transition (bankState key (readSlot q)) sym cell=_
  rw [connect_back]
  let r := observed key
  change liftAction (bankState key)
    ((route ((decoded r.symbol).getD .leftEnd) r.saved).transition (readSlot q) sym cell)=_
  let stage := builder ((decoded r.symbol).getD .leftEnd) r.saved
  let j := simState scanner.states (simState refiller.states (simState cleaner.states q))
  have throughBuilder :
      (sequence stage tail).transition (simState RankWriter.writer.states j) sym cell =
        liftAction (simState RankWriter.writer.states) (tail.transition j sym cell) :=
    sim_dispatch stage tail j sym cell
  change liftAction (bankState key) ((sequence seeker (sequence stage tail)).transition
    (simState seeker.states (simState RankWriter.writer.states j)) sym cell) = _
  let inner := sequence cleaner readerProgram
  let middle := sequence refiller inner
  let u := simState cleaner.states q
  let v := simState refiller.states u
  have h₁ := sim_dispatch cleaner readerProgram q sym cell
  have h₂ := (sim_dispatch refiller inner u sym cell).trans
    (congrArg (liftAction (simState refiller.states)) h₁)
  have h₃ := (sim_dispatch scanner middle v sym cell).trans
    (congrArg (liftAction (simState scanner.states)) h₂)
  have h₄ := throughBuilder.trans (congrArg (liftAction (simState RankWriter.writer.states)) h₃)
  have h₅ := (sim_dispatch seeker (sequence stage tail) (simState RankWriter.writer.states j) sym cell).trans
    (congrArg (liftAction (simState seeker.states)) h₄)
  exact congrArg (liftAction (bankState key)) h₅

theorem terminal_rule (key : Fin core.states) (q : ReadState) (sym : TapeMachine.InputSymbol)
    (cell : Option Bool) (ans : Bool) (act : decodeCode q sym cell=.halt ans) :
    interpreter.transition (bankState key (readSlot q)) sym cell=onStop key (readSlot q) cell ans := by
  have stop : openMachine.transition (bankState key (readSlot q)) sym cell=.halt ans := by
    rw [branch_reader,act]; rfl
  simpa only [interpreter,redirect,stop] using stop_in_bank key (readSlot q) cell ans

theorem exit_move (key : Fin core.states) (v : Option Bool) (di dw : TapeMachine.Motion)
    (sym : TapeMachine.InputSymbol) (cell : Option Bool) :
    interpreter.transition (bankState key (readSlot (moveState v di dw))) sym cell =
      .move (inCore (packReg (ready (moveState v di dw) (observed key).leftEnd))) cell .stay .stay := by
  let q := moveState v di dw
  have hi : 14≤q.val := by
    change 14≤(moveState v di dw).val
    cases v with
    | none => cases di <;> cases dw <;> decide
    | some b => cases b <;> cases di <;> cases dw <;> decide
  have no : decodeCode q sym cell=.halt false := by
    simp only [decodeCode,ite_eq_right (show q.val≠0 by omega),ite_eq_right (show ¬q.val<14 by omega)]
  have back : slot q.val=q := Fin.ext (Nat.mod_eq_of_lt q.isLt)
  refine (terminal_rule key q sym cell false no).trans ?_
  have indexEq := slot_value q
  have enough : offset+14 ≤ (readSlot q).val := by omega
  have index : (readSlot q).val-offset = q.val := by omega
  let resumeAt (state : ReadState) : TapeMachine.Action openMachine.states :=
    .move (inCore (packReg (ready state (observed key).leftEnd))) cell .stay .stay
  have chosen : onStop key (readSlot q) cell false =
      resumeAt (slot ((readSlot q).val-offset)) := ite_eq_left enough
  have decodedSlot : slot ((readSlot q).val-offset) = q := (congrArg slot index).trans back
  exact chosen.trans (congrArg resumeAt decodedSlot)

-- A separate theorem lets external checkers use the equality without
-- re-inferring the local case split inside the interpreter transition.
theorem decodeCode_halt_token (ans : Bool) (cell : Option Bool) :
    decodeCode 0 (.token (if ans then Encoding.Token.var else Encoding.Token.zero)) cell =
      .halt ans := by
  cases ans <;> rfl

theorem exit_halt (key : Fin core.states) (ans : Bool) (cell : Option Bool) :
    interpreter.transition (bankState key (readSlot 0))
      (.token (if ans then Encoding.Token.var else Encoding.Token.zero)) cell=.halt ans := by
  let sym := TapeMachine.InputSymbol.token (if ans then Encoding.Token.var else Encoding.Token.zero)
  have done : onStop key (readSlot 0) cell ans=.halt ans := ite_eq_right
    (show ¬offset+14≤(readSlot 0).val by
      have h := slot_value (0 : ReadState)
      change (readSlot 0).val=offset+0 at h
      omega)
  exact (terminal_rule key 0 sym cell ans (decodeCode_halt_token ans cell)).trans done

def coreFrame (q : ReadState) (l : Bool) (pos x tm pk : Nat) (m : Memory) :=
  liftConfig inCore (frame (ready q l) pos x tm pk m)

-- A read can advance the input head while leaving the work head and tape unchanged.
theorem tick_preserve_work (p : TapeMachine.Program) (q u : Fin p.states)
    (src : TapeMachine.Word) (pos x tm pk : Nat) (m : Memory)
    (sym : TapeMachine.InputSymbol) (d : TapeMachine.Motion)
    (seen : TapeMachine.scanInput src pos = sym)
    (step : p.transition q sym (m x) = .move u (m x) d .stay)
    (hp : TapeMachine.shift pos d ≤ src.length+1) (room : x+1 ≤ pk) :
    TapeMachine.tick p src (atCell (.inl q) pos x tm pk m) =
      atCell (.inl u) (TapeMachine.shift pos d) x (tm+1) pk m := by
  change TapeMachine.perform src (atCell (.inl q) pos x tm pk m)
    (p.transition q (TapeMachine.scanInput src pos) (m x)) = _
  rw [seen, step]
  change atCell (.inl u) (min (TapeMachine.shift pos d) (src.length+1)) x (tm+1)
    (max pk (x+1)) (store m x (m x)) = _
  rw [min_eq_left hp, max_eq_left room, show store m x (m x) = m from keep_cell m x]

/-- The back edge runs the decoded move on the tagged tape and enters register
zero, the shared sensing entry, at the actual next unary state pointer. -/
theorem move_to_sense (key : Fin core.states) (v : Option Bool) (di dw : TapeMachine.Motion)
    (src w : TapeMachine.Word) (work : Memory) (i j pos f tm pk : Nat)
    (flag : (observed key).leftEnd=decide (i=0)) (fit : i≤w.length+1)
    (hp : pos ≤ src.length+1) (far : workBase w.length+j<f) (room : 2*(f+1)≤pk) :
    let b := workBase w.length+j
    let i' := MarkerMove.inputNext w.length i di
    let b' := workBase w.length+TapeMachine.shift j dw
    let m := marked (MarkerMove.anchor i) b (splitMemory w work)
    let m' := marked (MarkerMove.anchor i') b' (splitMemory w (store work j v))
    let dt := MoveCycle.moveTicks w i j di dw
    travelRun interpreter src (1+dt)
      (atCell (.inl (bankState key (readSlot (moveState v di dw)))) pos (2*b) tm pk (tagged m (f+1))) =
      coreFrame 0 (decide (i'=0)) pos (2*b') (tm+1+dt) pk (tagged m' (f+1)) := by
  let b := workBase w.length+j
  let i' := MarkerMove.inputNext w.length i di
  let b' := workBase w.length+TapeMachine.shift j dw
  let m := marked (MarkerMove.anchor i) b (splitMemory w work)
  let m' := marked (MarkerMove.anchor i') b' (splitMemory w (store work j v))
  let q := moveState v di dw
  let l := decide (i=0)
  let dt := MoveCycle.moveTicks w i j di dw
  let newL := decide (i'=0)
  let start := frame (ready q l) pos (2*b) (tm+1) (2*b+1) m
  let hi := max (max (2*b+1) (2*b+2)) (2*b'+1)
  let finish := frame (ready (0 : ReadState) newL) pos (2*b') (tm+1+dt) hi m'
  have ordinary : travelRun core src dt start=finish :=
    (core_run src dt start).trans (MoveCycle.move_cycle engine w src q (0 : ReadState) work i j pos (tm+1) (2*b+1)
      v di dw fit hp (Nat.le_refl _) (moving v di dw _ _))
  have cap : (travelRun core src dt start).peak≤2*(f+1) := by
    rw [ordinary]; change hi≤2*(f+1)
    have near := shifted_le j dw
    dsimp only [hi,b,b']; omega
  have shield := (overlay_run core src dt start (f+1) pk (Nat.le_refl _) cap room).trans
    (congrArg (overlay (f+1) pk) ordinary)
  have front := live_prefix core span_pos routes src dt (overlay (f+1) pk start)
    (overlay (f+1) pk finish) ⟨packReg (ready (0 : ReadState) newL),rfl⟩ shield
  have same := redirect_live openMachine routeStop src dt
    (liftConfig inCore (overlay (f+1) pk start)) (liftConfig inCore (overlay (f+1) pk finish))
    ⟨inCore (packReg (ready (0 : ReadState) newL)),rfl⟩ front
  let mem := tagged m (f+1)
  let slotQ := bankState key (readSlot q)
  have enter : TapeMachine.tick interpreter src (atCell (.inl slotQ) pos (2*b) tm pk mem) =
      coreFrame q l pos (2*b) (tm+1) pk mem := by
    have step : interpreter.transition slotQ (TapeMachine.scanInput src pos) (mem (2*b)) =
        .move (inCore (packReg (ready q l))) (mem (2*b)) .stay .stay := by
      simpa only [flag] using exit_move key v di dw (TapeMachine.scanInput src pos) (mem (2*b))
    exact tick_preserve_work interpreter slotQ (inCore (packReg (ready q l))) src pos
      (2*b) tm pk mem (TapeMachine.scanInput src pos) .stay rfl step hp
      (show 2*b+1 ≤ pk by dsimp only [b]; omega)
  let initial := atCell (.inl slotQ) pos (2*b) tm pk mem
  have first := (travel_one interpreter src initial).trans enter
  exact (travel_add interpreter src 1 dt initial).trans
    ((congrArg (travelRun interpreter src dt) first).trans same)

theorem sense_register (w src : TapeMachine.Word) (work : Memory) (i j pos tm : Nat)
    (fit : i≤w.length+1) (hp : pos ≤ src.length+1) :
    let a := MarkerMove.anchor i
    let b := workBase w.length+j
    let m := marked a b (splitMemory w work)
    let l := decide (i=0)
    let sym := TapeMachine.scanInput w i
    let t := readTime a b sym
    ∃ r : Reg 41, decoded r.symbol=some sym ∧ r.saved=work j ∧ r.leftEnd=l ∧
      (∀ u, core.transition (packReg r) u (m (2*b))=.halt true) ∧
      travelRun core src t (frame (ready (0 : ReadState) l) pos (2*b) tm (2*b+1) m) =
        frame r pos (2*b) (tm+t) (2*b+2) m := by
  let a := MarkerMove.anchor i
  let b := workBase w.length+j
  let mem := splitMemory w work
  let m := marked a b mem
  let l := decide (i=0)
  let sym := TapeMachine.scanInput w i
  let x := a+HaltCycle.stride sym
  let pre := 2+2*(b-a)+1+symbolTicks sym
  let base := seeking (0 : ReadState) l (work j) 2
  have fits : x≤b := HaltCycle.reader_fits w i j fit
  obtain ⟨s,ok,selectedOp,path⟩ := HaltCycle.fetch_position engine w src (0 : ReadState) work
    i j pos tm (2*b+1) fit hp (Nat.le_refl _)
  let reg := reading base s
  let dest := HaltCycle.phaseReg reg 10
  have oldPeak : max (2*b+1) (2*b+2)=2*b+2 := max_eq_right (by omega)
  change run engine src pre (frame (ready (0 : ReadState) l) pos (2*b) tm (2*b+1) m) =
    frame reg pos (2*x) (tm+pre) (max (2*b+1) (2*b+2)) m at path
  rw [oldPeak] at path
  have enter : run engine src 1 (frame reg pos (2*x) (tm+pre) (2*b+2) m) =
      frame dest pos (2*x) (tm+pre+1) (2*b+2) m := by
    change TapeMachine.tick (machine engine) src (frame reg pos (2*x) (tm+pre) (2*b+2) m) = _
    refine Controller.advance engine src reg dest pos (2*x) (2*x) (tm+pre) (2*b+2) m .stay
      ?_ rfl hp (by omega)
    change control engine (reading base s) _ = _
    have op : engine.transition base.state (TapeMachine.scanInput w i) base.saved=.halt true :=
      idle (TapeMachine.scanInput w i) base.saved
    have readRule (p : TapeMachine.Program) (r : Reg p.states) (state : Fin 66)
        (cell : Option Bool) (token : TapeMachine.InputSymbol)
        (symbol : decoded state = some token) (halt : p.transition r.state token r.saved = .halt true) :
        control p (reading r state) cell = go (HaltCycle.phaseReg (reading r state) 10) cell .stay := by
      have rule := reader_dispatch p r state cell
      simp only [symbol,halt] at rule
      exact rule
    exact readRule engine base s _ _ ok op
  have back := HaltCycle.return_sweep engine src reg mem a b pos (2*b+2) (b-x) x (tm+pre+1)
    hp (by omega) (by omega)
  have seen : selected engine reg=.halt true := selectedOp
  have sep : b≠a := by dsimp only [a,b,MarkerMove.anchor,workBase]; omega
  have hit : m (2*b)=some true := by
    change marked a b mem (2*b)=some true
    rw [marker_cell]; simp [flag,sep]
  refine ⟨dest,ok,rfl,rfl,?_,?_⟩
  · intro u
    have haltRule (p : TapeMachine.Program) (r : Reg p.states) (cell : Option Bool)
        (marker : cell = some true) (chosen : selected p r = .halt true) :
        control p (HaltCycle.phaseReg r 10) cell = .halt true := by
      have rule := HaltCycle.return_rule p r cell
      rw [ite_eq_left marker, chosen] at rule
      exact rule
    exact (Controller.dispatch engine dest u (m (2*b))).trans
      (haltRule engine reg (m (2*b)) hit seen)
  · have result := HaltCycle.join_run engine src pre (1+2*(b-x)) path
        (HaltCycle.join_run engine src 1 (2*(b-x)) enter back)
    have clockEq : (tm+pre+1)+2*(b-x) = tm+(pre+(1+2*(b-x))) := by omega
    exact (core_run src (pre+(1+2*(b-x))) (frame (ready (0 : ReadState) l) pos (2*b) tm (2*b+1) m)).trans
      (result.trans (congrArg (fun time => frame dest pos (2*b) time (2*b+2) m) clockEq))


theorem sense_entry (w src : TapeMachine.Word) (work : Memory) (i j d pos tm pk : Nat)
    (fit : i≤w.length+1) (hp : pos ≤ src.length+1) (reserve : 2*(workBase w.length+j+d+1)+1≤pk) :
    let a := MarkerMove.anchor i
    let b := workBase w.length+j
    let m := tagged (marked a b (splitMemory w work)) (b+d+1)
    let l := decide (i=0)
    let sym := TapeMachine.scanInput w i
    let ticks := HaltCycle.haltCost a b sym
    ∃ key : Fin core.states, (observed key).leftEnd=l ∧ branch routes key=route sym (work j) ∧
      travelRun interpreter src ticks (coreFrame 0 l pos (2*b) tm pk m) =
        liftConfig (bankState key) (beginAt (branch routes key) pos (2*b) (tm+ticks) pk m) := by
  let a := MarkerMove.anchor i
  let b := workBase w.length+j
  let f := b+d+1
  let raw := marked a b (splitMemory w work)
  let m := tagged raw f
  let l := decide (i=0)
  let sym := TapeMachine.scanInput w i
  let t := readTime a b sym
  let smallStart := frame (ready (0 : ReadState) l) pos (2*b) tm (2*b+1) raw
  change 2*f+1≤pk at reserve
  obtain ⟨r,ok,value,flagEq,halted,path⟩ := sense_register w src work i j pos tm fit hp
  let key := packReg r
  let smallEnd := frame r pos (2*b) (tm+t) (2*b+2) raw
  change travelRun core src t smallStart=smallEnd at path
  have far : 2*b+2≤2*f := by dsimp only [f]; omega
  have cap : (travelRun core src t smallStart).peak≤2*f := by rw [path]; exact far
  have protect := (overlay_run core src t smallStart f pk (Nat.le_refl _) cap
    (by omega)).trans (congrArg (overlay f pk) path)
  let start := atCell (.inl (inCore (packReg (ready (0 : ReadState) l)))) pos (2*b) tm pk m
  let endCfg := atCell (.inl key) pos (2*b) (tm+t) pk m
  have first : travelRun openMachine src t start =
      liftConfig (writerState (core.states*span)) endCfg :=
    live_prefix core span_pos routes src t (overlay f pk smallStart) endCfg ⟨key,rfl⟩ protect
  have same : m (2*b)=raw (2*b) := ite_eq_right (show 2*b≠2*f by omega)
  have stop : core.transition key (TapeMachine.scanInput src pos) (m (2*b))=.halt true := by
    rw [same]; exact halted _
  have last := jump_tick core span_pos routes key src pos (2*b) (tm+t) pk m hp (by omega) stop
  have fits := HaltCycle.reader_fits w i j fit
  have clock : t+1=HaltCycle.haltCost a b sym := read_clock a b sym fits
  have entry : travelRun openMachine src (t+1) start =
      liftConfig (bankState key) (beginAt (branch routes key) pos (2*b) (tm+(t+1)) pk m) := by
    have path := (travel_add openMachine src t 1 start).trans
      ((congrArg (travelRun openMachine src 1) first).trans last)
    exact path.trans (congrArg (fun ct => liftConfig (bankState key)
      (beginAt (branch routes key) pos (2*b) ct pk m)) (Nat.add_assoc tm t 1))
  rw [clock] at entry
  have eqReg : observed key=r := reg_inverse r
  refine ⟨key,(congrArg (fun reg : Reg 41 => reg.leftEnd) eqReg).trans flagEq,?_,?_⟩
  · change branchFor key=route sym (work j)
    simp only [branchFor,eqReg,ok,Option.getD,value,sym]
  · exact redirect_live openMachine routeStop src _ start
      (liftConfig (bankState key) (beginAt (branch routes key) pos (2*b)
        (tm+HaltCycle.haltCost a b sym) pk m)) ⟨_,rfl⟩ entry

def readerConfig (c : TapeMachine.Config 41) := liftConfig readSlot c

/-- From sensing's branch entry to the opcode on the advanced tagged tape. -/
theorem fetch (p : TapeMachine.Program) (s : Fin p.states) (sym : TapeMachine.InputSymbol)
    (v : Option Bool) (pad : TapeMachine.Word) (payload : Memory) (a b d pos tm pk : Nat)
    (sep : a<b) (field : Reads (description p ++ pad) pos (Encoding.encodeIndex s.val))
    (blank : ∀ x, 2*(b+d+1)≤x → marked a b payload x=none)
    (room : 2*(b+d+1)+1≤pk) :
    let src := description p ++ pad
    let f := b+d+1
    let g := 2*f
    let r := RankWriter.rowRank s sym v
    let raw := marked a b payload
    let high := max pk (g+1+r+1)
    let hi := max high (g+3)
    let t := seekTime (d+1)
    let u := RankWriter.buildTime r (pos+s.val)
    ∃ pre post, Dispatch.keys p.states=pre++(s,sym,v)::post ∧ pre.length=r ∧
      ∀ extra : Nat, let off := (skipped p pre).length
        let z := off+2
        let h := refillTime r
        let k := returnCost 0 (d+1)
        travelRun (route sym v) src (t+(u+(z+(h+(k+extra)))))
          (beginAt (route sym v) pos (2*b) tm pk (tagged raw f)) =
          readerConfig (travelRun readerProgram src extra
            (beginAt readerProgram (off+1) (2*b) (((((tm+t)+u)+z)+h)+k) hi (tagged raw (f+1)))) := by
  let src := description p ++ pad
  let f := b+d+1
  let g := 2*f
  let r := RankWriter.rowRank s sym v
  let raw := marked a b payload
  let high := max pk (g+1+r+1)
  let hi := max high (g+3)
  let t := seekTime (d+1)
  let u := RankWriter.buildTime r (pos+s.val)
  let stage := builder sym v
  let last := sequence cleaner readerProgram
  let mid := sequence refiller last
  let tape := RankWriter.resultTape raw g r
  let residual := tagged (RankWriter.resultTape raw g 0) (f+1)
  let newMem := tagged raw (f+1)
  let h := refillTime r
  let k := returnCost 0 (d+1)
  have hp : pos ≤ src.length+1 :=
    (Nat.le_add_right pos s.val).trans (RankWriter.field_end src s.val pos field).2
  have seek := seek_frontier src payload a b d pos tm pk hp room (blank g (Nat.le_refl _))
  have build := build_at s sym v src raw pos g (tm+t) pk room field
  obtain ⟨pre,post,keys,len,scan⟩ := RankWriter.search_rank p s sym v pad raw g ((tm+t)+u) pk
  let off := (skipped p pre).length
  let z := off+2
  have fits : off+1 ≤ src.length+1 := by
    apply Nat.succ_le_succ
    change (skipped p pre).length≤(description p ++ pad).length
    rw [layout_word p pre post (s,sym,v) keys pad,List.length_append]
    exact Nat.le_add_right _ _
  have top : g+1+r+1≤high := Nat.le_max_right _ _
  have first : travelRun scanner src z (beginAt scanner 0 (g+1) ((tm+t)+u) high tape) =
      atCell (.inr true) (off+1) (g+1+r) (((tm+t)+u)+z) high tape := (scan_agrees _ _ _).trans scan
  refine ⟨pre,post,keys,len,?_⟩
  intro extra
  have p₁ := timed_handoff seeker (sequence stage tail) src pos (2*b) tm pk pos g pk t
    (u+(z+(h+(k+extra)))) (tagged raw f) raw true hp (by omega) seek
  have p₂ := timed_handoff stage tail src pos g (tm+t) pk 0 (g+1) high u (z+(h+(k+extra)))
    raw tape true hp room build
  have p₃ := timed_handoff scanner mid src 0 (g+1) ((tm+t)+u) high (off+1) (g+1+r) high z
    (h+(k+extra)) tape tape true (Nat.zero_le _) (by omega) first
  let ct := ((tm+t)+u)+z
  have p₄ := timed_handoff refiller last src (off+1) (g+1+r) ct high (off+1) (g+1) hi h
    (k+extra) tape residual true fits top (refill_run src raw f (off+1) r ct high blank fits top)
  have enough : g+2≤hi := by dsimp only [hi]; omega
  have p₅ := timed_handoff cleaner readerProgram src (off+1) (g+1) (ct+h) hi (off+1) (2*b) hi k extra
    residual newMem true fits enough (return_tagged src payload a b d (off+1) (ct+h) hi sep fits blank enough)
  have join := p₁.trans (congrArg (liftConfig (simState seeker.states))
    (p₂.trans (congrArg (liftConfig (simState stage.states))
    (p₃.trans (congrArg (liftConfig (simState scanner.states))
    (p₄.trans (congrArg (liftConfig (simState refiller.states)) p₅)))))))
  -- Distribute the five control embeddings even when the reader has halted.
  let c := travelRun readerProgram src extra (beginAt readerProgram (off+1) (2*b) ((ct+h)+k) hi newMem)
  have embedEq : liftConfig (simState seeker.states) (liftConfig (simState stage.states)
      (liftConfig (simState scanner.states) (liftConfig (simState refiller.states) (liftConfig (simState cleaner.states) c)))) =
      readerConfig c := by
    rcases c with ⟨ctl,ip,wp,mem,clock,peak⟩
    cases ctl <;> rfl
  exact join.trans embedEq

def fetchTicks (a b gap r fieldEnd off : Nat) (sym : TapeMachine.InputSymbol) :=
  HaltCycle.haltCost a b sym + seekTime gap + RankWriter.buildTime r fieldEnd +
    (off+2) + refillTime r + returnCost 0 gap

/-- A whole fetch in the linked interpreter from the sensing entry on the
unary state field. The time includes the scan, cleanup and advanced tag. -/
theorem sensed_opcode (p : TapeMachine.Program) (s : Fin p.states) (pad w : TapeMachine.Word)
    (work : Memory) (i j d pos tm pk : Nat) (fit : i≤w.length+1)
    (field : Reads (description p ++ pad) pos (Encoding.encodeIndex s.val))
    (room : 2*(workBase w.length+j+d+1)+1≤pk)
    (blank : ∀ x, 2*(workBase w.length+j+d+1)≤x →
      marked (MarkerMove.anchor i) (workBase w.length+j) (splitMemory w work) x=none) :
    let src := description p ++ pad
    let a := MarkerMove.anchor i
    let b := workBase w.length+j
    let f := b+d+1
    let m := marked a b (splitMemory w work)
    let sym := TapeMachine.scanInput w i
    let r := RankWriter.rowRank s sym (work j)
    let hi := max (max pk (2*f+1+r+1)) (2*f+3)
    let l := decide (i=0)
    ∃ key : Fin core.states, ∃ off : Nat, (observed key).leftEnd=l ∧ off ≤ src.length ∧
      Reads src (off+1) (actionWord (p.transition s sym (work j))) ∧
      let dt := fetchTicks a b (d+1) r (pos+s.val) off sym
      travelRun interpreter src dt (coreFrame 0 l pos (2*b) tm pk (tagged m f)) =
        atCell (.inl (bankState key (readSlot 0))) (off+1) (2*b) (tm+dt) hi (tagged m (f+1)) := by
  let src := description p ++ pad
  let a := MarkerMove.anchor i
  let b := workBase w.length+j
  let f := b+d+1
  let m := marked a b (splitMemory w work)
  let sym := TapeMachine.scanInput w i
  let r := RankWriter.rowRank s sym (work j)
  let l := decide (i=0)
  let sense := HaltCycle.haltCost a b sym
  let t := seekTime (d+1)
  let u := RankWriter.buildTime r (pos+s.val)
  let hi := max (max pk (2*f+1+r+1)) (2*f+3)
  have hp : pos ≤ src.length+1 :=
    (Nat.le_add_right pos s.val).trans (RankWriter.field_end src s.val pos field).2
  have sep : a<b := by dsimp only [a,b,MarkerMove.anchor,workBase]; omega
  obtain ⟨key,flag,choice,entry⟩ := sense_entry w src work i j d pos tm pk fit hp room
  obtain ⟨pre,post,keys,len,path⟩ := fetch p s sym (work j) pad (splitMemory w work) a b d
    pos (tm+sense) pk sep field blank room
  let off := (skipped p pre).length
  let back := t+(u+((off+2)+(refillTime r+returnCost 0 (d+1))))
  let dest := atCell (.inl (readSlot 0)) (off+1) (2*b) ((tm+sense)+back) hi (tagged m (f+1))
  have result : travelRun (route sym (work j)) src back
      (beginAt (route sym (work j)) pos (2*b) (tm+sense) pk (tagged m f))=dest := by
    have h := path 0
    let z := off+2
    let htime := refillTime r
    let k := returnCost 0 (d+1)
    have clk : tm+sense+t+u+z+htime+k=(tm+sense)+back := by
      dsimp only [back,z,htime,k]; omega
    change travelRun (route sym (work j)) src back _ =
      atCell (.inl (readSlot 0)) (off+1) (2*b) ((((((tm+sense)+t)+u)+z)+htime)+k) hi (tagged m (f+1)) at h
    rw [clk] at h
    exact h
  have replay (x y : TapeMachine.Program) (eqn : x=y) :
      HEq (travelRun x src back (beginAt x pos (2*b) (tm+sense) pk (tagged m f)))
          (travelRun y src back (beginAt y pos (2*b) (tm+sense) pk (tagged m f))) := by
    cases eqn; rfl
  have eqPath : travelRun (branch routes key) src back
      (beginAt (branch routes key) pos (2*b) (tm+sense) pk (tagged m f))=
      travelRun (route sym (work j)) src back (beginAt (route sym (work j)) pos (2*b) (tm+sense) pk (tagged m f)) :=
    eq_of_heq (replay _ _ choice)
  have bankPath : travelRun (branch routes key) src back
      (beginAt (branch routes key) pos (2*b) (tm+sense) pk (tagged m f))=dest :=
    eqPath.trans result
  have openPath := (branch_run core span_pos routes key src back _).trans
    (congrArg (liftConfig (bankState key)) bankPath)
  have last := redirect_live openMachine routeStop src back
    (liftConfig (bankState key) (beginAt (branch routes key) pos (2*b) (tm+sense) pk (tagged m f)))
    (liftConfig (bankState key) dest) ⟨bankState key (readSlot 0),rfl⟩ openPath
  have word : Reads src (off+1) (actionWord (tableOf p (s,sym,work j))) := by
    change Reads (description p ++ pad) _ _
    rw [layout_word p pre post (s,sym,work j) keys pad]
    exact reads_segment _ _ _
  have offFit : off ≤ src.length := by
    change (skipped p pre).length≤(description p ++ pad).length
    rw [layout_word p pre post (s,sym,work j) keys pad,List.length_append]
    exact Nat.le_add_right _ _
  refine ⟨key,off,flag,offFit,word,?_⟩
  let dt := fetchTicks a b (d+1) r (pos+s.val) off sym
  have cost : dt=sense+back := by dsimp only [dt,fetchTicks,sense,back,t,u]; omega
  change travelRun interpreter src dt (coreFrame 0 l pos (2*b) tm pk (tagged m f)) =
    atCell (.inl (bankState key (readSlot 0))) (off+1) (2*b) (tm+dt) hi (tagged m (f+1))
  rw [cost]
  have pathRun := (travel_add interpreter src sense back (coreFrame 0 l pos (2*b) tm pk (tagged m f))).trans
    ((congrArg (travelRun interpreter src back) entry).trans last)
  exact pathRun.trans (congrArg (fun ct => atCell (.inl (bankState key (readSlot 0))) (off+1) (2*b) ct hi
    (tagged m (f+1))) (Nat.add_assoc tm sense back))

theorem reader_move_tick (key : Fin core.states) (q u : ReadState) (sym : TapeMachine.InputSymbol)
    (v : Option Bool) (step : decodeCode q sym v=advance u v) :
    interpreter.transition (bankState key (readSlot q)) sym v =
      .move (bankState key (readSlot u)) v .right .stay := by
  have action : openMachine.transition (bankState key (readSlot q)) sym v =
      .move (bankState key (readSlot u)) v .right .stay := by
    rw [branch_reader,step]; rfl
  simp only [interpreter,redirect,action]

theorem read_tick (key : Fin core.states) (src : TapeMachine.Word) (q u : ReadState)
    (pos x tm pk : Nat) (m : Memory) (tok : Encoding.Token)
    (seen : TapeMachine.scanInput src pos=.token tok)
    (step : decodeCode q (.token tok) (m x)=advance u (m x))
    (hp : pos+1 ≤ src.length+1) (room : x+1≤pk) :
    TapeMachine.tick interpreter src (atCell (.inl (bankState key (readSlot q))) pos x tm pk m) =
      atCell (.inl (bankState key (readSlot u))) (pos+1) x (tm+1) pk m := by
  exact tick_preserve_work interpreter (bankState key (readSlot q)) (bankState key (readSlot u))
    src pos x tm pk m (.token tok) .right seen (reader_move_tick key q u _ _ step) hp room

theorem moving_opcode {n : Nat} (target : Fin n) (key : Fin core.states) (v : Option Bool)
    (di dw : TapeMachine.Motion) (src w : TapeMachine.Word) (work : Memory) (i j pos f tm pk : Nat)
    (row : Reads src pos (actionWord (.move target v di dw)))
    (flag : (observed key).leftEnd=decide (i=0)) (fit : i≤w.length+1)
    (far : workBase w.length+j<f) (room : 2*(f+1)≤pk) :
    let b := workBase w.length+j
    let i' := MarkerMove.inputNext w.length i di
    let b' := workBase w.length+TapeMachine.shift j dw
    let m := marked (MarkerMove.anchor i) b (splitMemory w work)
    let m' := marked (MarkerMove.anchor i') b' (splitMemory w (store work j v))
    let dt := 5+MoveCycle.moveTicks w i j di dw
    travelRun interpreter src dt
      (atCell (.inl (bankState key (readSlot 0))) pos (2*b) tm pk (tagged m (f+1))) =
      coreFrame 0 (decide (i'=0)) (pos+4) (2*b') (tm+dt) pk (tagged m' (f+1)) ∧
      Reads src (pos+4) (Encoding.encodeIndex target.val) := by
  obtain ⟨s0,f0,s1,f1,s2,f2,s3,f3,field⟩ := row
  let b := workBase w.length+j
  let mem := tagged (marked (MarkerMove.anchor i) b (splitMemory w work)) (f+1)
  have enough : 2*b+1≤pk := by dsimp only [b]; omega
  have t0 := read_tick key src 0 1 pos (2*b) tm pk mem .add s0 rfl f0 enough
  have t1 := read_tick key src 1 (writeState v) (pos+1) (2*b) (tm+1) pk mem _ s1
    (write_tag v _) f1 enough
  have t2 := read_tick key src (writeState v) (inputState v di) (pos+2) (2*b) (tm+2) pk mem _ s2
    (input_tag v _ di) f2 enough
  have t3 := read_tick key src (inputState v di) (moveState v di dw) (pos+3) (2*b) (tm+3) pk mem _ s3
    (work_tag v (mem (2*b)) di dw) f3 enough
  have decode : travelRun interpreter src 4 (atCell (.inl (bankState key (readSlot 0))) pos (2*b) tm pk mem) =
      atCell (.inl (bankState key (readSlot (moveState v di dw)))) (pos+4) (2*b) (tm+4) pk mem := by
    let tick := TapeMachine.tick interpreter src
    have two := (congrArg tick t0).trans t1
    have three := (congrArg tick two).trans t2
    exact (congrArg tick three).trans t3
  have close := move_to_sense key v di dw src w work i j (pos+4) f (tm+4) pk flag fit f3 far room
  refine ⟨?_,field⟩
  dsimp only at close ⊢
  let u := MoveCycle.moveTicks w i j di dw
  let i' := MarkerMove.inputNext w.length i di
  let b' := workBase w.length+TapeMachine.shift j dw
  let initial := atCell (.inl (bankState key (readSlot 0))) pos (2*b) tm pk mem
  have path := (travel_add interpreter src 4 (1+u) initial).trans
    ((congrArg (travelRun interpreter src (1+u)) decode).trans close)
  have lengthEq : 4+(1+u) = 5+u := by omega
  have clockEq : tm+4+1+u = tm+(5+u) := by omega
  change travelRun interpreter src (4+(1+u)) initial =
    coreFrame 0 (decide (i'=0)) (pos+4) (2*b') (tm+4+1+u) pk
      (tagged (marked (MarkerMove.anchor i') b' (splitMemory w (store work j v))) (f+1)) at path
  rw [lengthEq,clockEq] at path
  exact path

theorem halting_opcode_scan {n : Nat} (ans : Bool) (src : TapeMachine.Word) (pos : Nat)
    (row : Reads src pos (actionWord (.halt ans : TapeMachine.Action n))) :
    TapeMachine.scanInput src pos = .token (if ans then Encoding.Token.var else Encoding.Token.zero) := by
  cases ans <;> exact row.1

-- Prove the one-step computation while the transition function is abstract.
theorem travel_one_halt_of_scan (p : TapeMachine.Program) (q : Fin p.states) (ans : Bool)
    (src : TapeMachine.Word) (pos x tm pk : Nat) (m : Memory) (sym : TapeMachine.InputSymbol)
    (seen : TapeMachine.scanInput src pos = sym) (stop : p.transition q sym (m x) = .halt ans) :
    travelRun p src 1 (atCell (.inl q) pos x tm pk m) =
      atCell (.inr ans) pos x (tm+1) pk m := by
  change TapeMachine.perform src (atCell (.inl q) pos x tm pk m)
    (p.transition q (TapeMachine.scanInput src pos) (m x)) = _
  rw [seen, stop]
  rfl

theorem halting_opcode {n : Nat} (key : Fin core.states) (ans : Bool) (src : TapeMachine.Word)
    (pos x tm pk : Nat) (m : Memory) (row : Reads src pos (actionWord (.halt ans : TapeMachine.Action n))) :
    travelRun interpreter src 1 (atCell (.inl (bankState key (readSlot 0))) pos x tm pk m) =
      atCell (.inr ans) pos x (tm+1) pk m := by
  exact travel_one_halt_of_scan interpreter (bankState key (readSlot 0)) ans src pos x tm pk m
    (.token (if ans then Encoding.Token.var else Encoding.Token.zero))
    (halting_opcode_scan (n := n) ans src pos row) (exit_halt key ans (m x))

theorem initialized_loop (p : TapeMachine.Program) (pad : TapeMachine.Word) (extra : Nat) :
    let w := description p ++ pad
    let b := workBase w.length
    let t := Boot.setupTime w.length p.states
    TapeMachine.after fromBlank w (t+extra) =
      Boot.inside (travelRun interpreter w extra
        (coreFrame 0 true (p.states+2) (2*b) t (2*(b+1)+1) (Boot.initialized w))) :=
  Boot.start_run interpreter (description p ++ pad) p.states extra (Boot.header_fields p pad).1

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.UniversalDispatch.Sense.Frontier.Loop
