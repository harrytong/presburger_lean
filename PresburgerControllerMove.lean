module

public import PresburgerControllerHalt

/-! Returning control from a physical service on its last clocked tick, and
the work-tape half of a moving instruction on the marked split tape. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.MoveCycle

/-- Map a service control to a live controller register. A service verdict
selects the continuation. All machine fields other than control are copied. -/
def handoff {k n : Nat} (inside : Fin k → Reg n) (exit : Bool → Reg n)
    (c : TapeMachine.Config k) : TapeMachine.Config (capacity n) :=
  let r := match c.control with | .inl u => inside u | .inr ans => exit ans
  frame r c.inputPos c.workPos c.clock c.peak c.tape

theorem service_tick (p : TapeMachine.Program) (src : TapeMachine.Word) {k : Nat}
    (entry : Fin k) (code : Service k) (inside : Fin k → Reg p.states) (exit : Bool → Reg p.states)
    (rule : ∀ u v, control p (inside u) v =
      resume inside (fun ans => go (exit ans) v .stay) (code u v))
    (u : Fin k) (pos x time peak : Nat) (mem : Memory)
    (hp : pos ≤ src.length+1) (room : x+1 ≤ peak) :
    let c := atCell (.inl u) pos x time peak mem
    run p src 1 (handoff inside exit c) =
      handoff inside exit (TapeMachine.tick (device entry code) src c) := by
  let c := atCell (.inl u) pos x time peak mem
  change TapeMachine.perform src (frame (inside u) pos x time peak mem)
    ((machine p).transition (packReg (inside u)) (TapeMachine.scanInput src pos) (mem x)) =
    handoff inside exit (TapeMachine.perform src c (code u (mem x)))
  rw [dispatch,rule]
  cases act : code u (mem x) with
  | move next data di dw => rfl
  | halt ans =>
    change frame (exit ans) (min pos (src.length+1)) x (time+1)
      (max peak (x+1)) (fun j => if j=x then mem x else mem j) = _
    rw [min_eq_left hp,max_eq_left room,keep_cell]; rfl

/-- On a path whose clock advances on every tick, replace the service's halt
instruction by a stationary jump in the same tick. -/
theorem service_run (p : TapeMachine.Program) (src : TapeMachine.Word) {k : Nat}
    (entry : Fin k) (code : Service k) (inside : Fin k → Reg p.states) (exit : Bool → Reg p.states)
    (rule : ∀ u v, control p (inside u) v =
      resume inside (fun ans => go (exit ans) v .stay) (code u v))
    (steps : Nat) (c : TapeMachine.Config k)
    (hp : c.inputPos ≤ src.length+1) (room : c.workPos+1 ≤ c.peak)
    (clock : (execute entry code src steps c).clock=c.clock+steps) :
    run p src steps (handoff inside exit c) = handoff inside exit (execute entry code src steps c) := by
  induction steps generalizing c with
  | zero => rfl
  | succ steps ih =>
    rcases c with ⟨ctl,pos,x,mem,time,peak⟩
    cases ctl with
    | inr ans =>
      change (execute entry code src (steps+1) (atCell (.inr ans) pos x time peak mem)).clock =
        time+(steps+1) at clock
      rw [terminal_run] at clock
      change time=time+(steps+1) at clock
      omega
    | inl u =>
      let c := atCell (.inl u) pos x time peak mem
      let next := TapeMachine.tick (device entry code) src c
      have safe : next.inputPos ≤ src.length+1 ∧ next.workPos+1 ≤ next.peak ∧ next.clock=time+1 := by
        change (TapeMachine.perform src c (code u (mem x))).inputPos ≤ src.length+1 ∧
          (TapeMachine.perform src c (code u (mem x))).workPos+1 ≤
            (TapeMachine.perform src c (code u (mem x))).peak ∧
          (TapeMachine.perform src c (code u (mem x))).clock=time+1
        cases code u (mem x) with
        | halt ans => exact ⟨hp,room,rfl⟩
        | move nxt v di dw => exact ⟨min_le_right _ _,le_max_right _ _,rfl⟩
      have later : (execute entry code src steps next).clock=next.clock+steps := by
        change (execute entry code src steps next).clock=time+(steps+1) at clock
        rw [safe.2.2,clock]; omega
      have first := service_tick p src entry code inside exit rule u pos x time peak mem hp room
      change run p src (steps+1) (handoff inside exit c) =
        handoff inside exit (execute entry code src steps next)
      rw [Nat.add_comm steps 1,run_add p src 1 steps]
      exact (congrArg (run p src steps) first).trans (ih next safe.1 safe.2.1 later)

/-- The standalone marker mover counts ticks from the end of a run.
The embedded service counts them from the beginning. -/
theorem mover_execute (tag : Bool) (d : TapeMachine.Motion) (src : TapeMachine.Word)
    (c : TapeMachine.Config 11) (t : Nat) :
    execute (MarkerMove.phase 10) (MarkerMove.command tag d) src t c =
      MarkerMove.runMove tag d src c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [chain t 1 c,ih]; rfl

def workReg {n : Nat} (r : Reg n) (u : Fin 11) : Reg n := {r with pc := 13, micro := u}

theorem work_rule (p : TapeMachine.Program) (r : Reg p.states) (q : Fin p.states)
    (data : Option Bool) (di dw : TapeMachine.Motion)
    (act : selected p r = .move q data di dw) (u : Fin 11) (v : Option Bool) :
    control p (workReg r u) v = resume (workReg r) (fun _ => go (ready q r.leftEnd) v .stay)
      (MarkerMove.command true (localMotion r.atOrigin dw) u v) := by
  change (match selected p r with
    | .halt ans => TapeMachine.Action.halt ans
    | .move next _ _ dir =>
      resume (workReg r) (fun _ => go (ready next r.leftEnd) v .stay)
        (MarkerMove.command true (localMotion r.atOrigin dir) u v)) = _
  rw [act]

theorem work_relocate (p : TapeMachine.Program) (src : TapeMachine.Word) (r : Reg p.states)
    (q : Fin p.states) (data : Option Bool) (di dw : TapeMachine.Motion) (m : Memory)
    (N a j pos time peak : Nat) (act : selected p r = .move q data di dw)
    (origin : r.atOrigin=decide (j=0)) (sep : a<workBase N) (hp : pos ≤ src.length+1)
    (room : 2*(workBase N+j)+1≤peak) :
    let b := workBase N+j
    let dest := workBase N+TapeMachine.shift j dw
    let dir := localMotion (decide (j=0)) dw
    let ticks := MarkerMove.cost true dir
    run p src ticks (frame (workReg r (MarkerMove.phase 10)) pos (2*b) time peak (marked a b m)) =
      frame (ready q r.leftEnd) pos (2*dest) (time+ticks) (max peak (2*dest+1)) (marked a dest m) := by
  let dir := localMotion (decide (j=0)) dw
  let b := workBase N+j
  let dest := workBase N+TapeMachine.shift j dw
  let ticks := MarkerMove.cost true dir
  let c := MarkerMove.cfg (.inl (MarkerMove.phase 10)) pos (2*b) time peak (marked a b m)
  let finish := MarkerMove.cfg (.inr true) pos (2*dest) (time+ticks) (max peak (2*dest+1)) (marked a dest m)
  have path : execute (MarkerMove.phase 10) (MarkerMove.command true dir) src ticks c = finish :=
    (mover_execute true dir src c ticks).trans (MarkerMove.work_marker src m N a j pos time peak dw sep hp room)
  have rule (u : Fin 11) (v : Option Bool) := work_rule p r q data di dw act u v
  have embed := service_run p src (MarkerMove.phase 10) (MarkerMove.command true dir)
    (workReg r) (fun _ => ready q r.leftEnd)
    (fun u v => by simpa only [origin,dir] using rule u v) ticks c hp room
    (congrArg TapeMachine.Config.clock path)
  rw [path] at embed
  exact embed

/-- Ticks from the work-origin probe's return at slot zero to the next ready control. -/
def workTicks (j : Nat) (dw : TapeMachine.Motion) : Nat :=
  2*j+2+MarkerMove.cost true (localMotion (decide (j=0)) dw)

/-- The input marker already represents the updated logical input position
and the origin probe has supplied its answer. Finish a moving instruction,
including the work write, relocation, and return to ready control. -/
theorem work_finish (p : TapeMachine.Program) (w src : TapeMachine.Word) (r : Reg p.states)
    (q : Fin p.states) (data : Option Bool) (di dw : TapeMachine.Motion) (work : Memory)
    (a j pos time peak : Nat) (act : selected p r = .move q data di dw)
    (origin : r.atOrigin=decide (j=0)) (sep : a<workBase w.length) (hp : pos ≤ src.length+1)
    (room : 2*(workBase w.length+j)+2≤peak) :
    let base := workBase w.length
    let b := base+j
    let dest := base+TapeMachine.shift j dw
    let mem := marked a b (splitMemory w work)
    run p src (workTicks j dw) (frame (HaltCycle.phaseReg r 10) pos (2*base) time peak mem) =
      frame (ready q r.leftEnd) pos (2*dest) (time+workTicks j dw) (max peak (2*dest+1))
        (marked a dest (splitMemory w (store work j data))) := by
  let base := workBase w.length
  let b := base+j
  let dest := base+TapeMachine.shift j dw
  let mem := marked a b (splitMemory w work)
  let updated := splitMemory w (store work j data)
  let t := 2*j
  let h := MarkerMove.cost true (localMotion (decide (j=0)) dw)
  have space : 2*b+2≤peak := room
  have hit : mem (2*b)=some true := by
    have hne : b≠a := by change a<base at sep; dsimp only [b]; omega
    unfold mem
    rw [marker_cell]
    simp [flag,hne]
  have sweep := HaltCycle.return_sweep p src r (splitMemory w work) a b pos peak j base time hp (by omega) rfl
  have enter := advance p src (HaltCycle.phaseReg r 10) (HaltCycle.phaseReg r 12) pos (2*b) (2*b+1)
    (time+t) peak mem .right (by rw [HaltCycle.return_rule,ite_eq_left hit,act]) rfl hp space
  have write := commit_write p src w r work a j pos (time+t+1) peak q data di dw act hp room
  have pair : run p src 2 (frame (HaltCycle.phaseReg r 10) pos (2*b) (time+t) peak mem) =
      frame (workReg r (MarkerMove.phase 10)) pos (2*b) (time+t+2) peak (marked a b updated) := by
    rw [run_two,enter]
    exact write
  have finish := work_relocate p src r q data di dw updated w.length a j pos (time+t+2) peak
    act origin sep hp (by change 2*b+1≤peak; omega)
  have path := HaltCycle.join_run p src (t+2) h (HaltCycle.join_run p src t 2 sweep pair) finish
  change run p src (t+2+h) (frame (HaltCycle.phaseReg r 10) pos (2*base) time peak mem) =
    frame (ready q r.leftEnd) pos (2*dest) (time+(t+2+h)) (max peak (2*dest+1)) (marked a dest updated)
  have clock : time+t+2+h=time+(t+2+h) := by omega
  change run p src (t+2+h) _ =
    frame (ready q r.leftEnd) pos (2*dest) (time+t+2+h) (max peak (2*dest+1)) (marked a dest updated) at path
  exact path.trans (congrArg (fun ct => frame (ready q r.leftEnd) pos (2*dest) ct
    (max peak (2*dest+1)) (marked a dest updated)) clock)

def probeReg {n k : Nat} (r : Reg n) (pc : Fin 16) (u : Fin k) : Reg n :=
  {r with pc := pc, micro := small (by decide) u.val}

def inputReg {n : Nat} (r : Reg n) (u : Fin 11) : Reg n := {r with pc := 8, micro := u}

def anchored {n : Nat} (r : Reg n) (first : Bool) : Reg n :=
  {r with pc := 8, firstAnchor := first, micro := MarkerMove.phase 10}

def shifted {n : Nat} (r : Reg n) (sym : TapeMachine.InputSymbol) (di : TapeMachine.Motion) : Reg n :=
  {r with pc := 9, micro := 0, leftEnd := nextLeft sym r.firstAnchor di}

def located {n : Nat} (r : Reg n) (origin : Bool) : Reg n :=
  {r with pc := 10, micro := 2, atOrigin := origin}

theorem anchor_rule (p : TapeMachine.Program) (r : Reg p.states) (u : Fin 5) (v : Option Bool) :
    control p (probeReg r 7 u) v =
      resume (probeReg r 7) (fun ans => go (anchored r ans) v .stay) (anchorCode u v) := by
  cases v with
  | none => fin_cases u <;> rfl
  | some bit => cases bit <;> fin_cases u <;> rfl

theorem origin_rule (p : TapeMachine.Program) (r : Reg p.states) (u : Fin 3) (v : Option Bool) :
    control p (probeReg r 9 u) v =
      resume (probeReg r 9) (fun ans => go (located r ans) v .stay) (originCode u v) := by
  cases v with
  | none => fin_cases u <;> rfl
  | some bit => cases bit <;> fin_cases u <;> rfl

theorem input_rule (p : TapeMachine.Program) (r : Reg p.states) (q : Fin p.states)
    (data : Option Bool) (sym : TapeMachine.InputSymbol) (di dw : TapeMachine.Motion)
    (act : selected p r = .move q data di dw) (ok : decoded r.symbol=some sym)
    (u : Fin 11) (v : Option Bool) :
    control p (inputReg r u) v = resume (inputReg r)
      (fun _ => go (shifted r sym di) v .stay)
      (MarkerMove.command false (effectiveInput sym r.firstAnchor di) u v) := by
  change (match selected p r with
    | .halt ans => TapeMachine.Action.halt ans
    | .move _ _ dir _ =>
      resume (inputReg r) (fun _ => go (shifted r ((decoded r.symbol).getD .leftEnd) dir) v .stay)
        (MarkerMove.command false (effectiveInput ((decoded r.symbol).getD .leftEnd) r.firstAnchor dir) u v)) = _
  simp only [act,ok]; rfl

theorem anchor_service (p : TapeMachine.Program) (src : TapeMachine.Word) (r : Reg p.states)
    (m : Memory) (a b pos time peak : Nat) (hp : pos ≤ src.length+1) (room : 2*a+1≤peak) :
    let ticks := if a=0 then 3 else 5
    let mem := marked a b m
    run p src ticks (frame (probeReg r 7 (0 : Fin 5)) pos (2*a) time peak mem) =
      frame (anchored r (decide (a=0))) pos (2*a) (time+ticks) peak mem := by
  let ticks := if a=0 then 3 else 5
  let c := atCell (.inl (0 : Fin 5)) pos (2*a) time peak (marked a b m)
  let finish := atCell (n := 5) (.inr (decide (a=0))) pos (2*a) (time+ticks) peak (marked a b m)
  have path : execute 0 anchorCode src ticks c=finish := anchor_probe src m a b pos time peak hp room
  have result := service_run p src (0 : Fin 5) anchorCode (probeReg r 7) (anchored r)
    (anchor_rule p r) ticks c hp room (congrArg TapeMachine.Config.clock path)
  rw [path] at result
  exact result

theorem input_service (p : TapeMachine.Program) (src w : TapeMachine.Word) (r : Reg p.states)
    (q : Fin p.states) (data : Option Bool) (di dw : TapeMachine.Motion) (m : Memory)
    (i j pos time peak : Nat) (act : selected p r = .move q data di dw)
    (ok : decoded r.symbol=some (TapeMachine.scanInput w i)) (fit : i≤w.length+1)
    (first : r.firstAnchor=decide (MarkerMove.anchor i=0)) (hp : pos ≤ src.length+1)
    (room : 2*MarkerMove.anchor i+1≤peak) :
    let a := MarkerMove.anchor i
    let dest := MarkerMove.anchor (MarkerMove.inputNext w.length i di)
    let b := workBase w.length+j
    let dir := MarkerMove.direction a dest
    let ticks := MarkerMove.cost false dir
    run p src ticks (frame (inputReg r (MarkerMove.phase 10)) pos (2*a) time peak (marked a b m)) =
      frame (shifted r (TapeMachine.scanInput w i) di) pos (2*dest) (time+ticks)
        (max peak (2*dest+1)) (marked dest b m) := by
  let a := MarkerMove.anchor i
  let dest := MarkerMove.anchor (MarkerMove.inputNext w.length i di)
  let b := workBase w.length+j
  let sym := TapeMachine.scanInput w i
  let dir := MarkerMove.direction a dest
  let ticks := MarkerMove.cost false dir
  let c := MarkerMove.cfg (.inl (MarkerMove.phase 10)) pos (2*a) time peak (marked a b m)
  let finish := MarkerMove.cfg (.inr true) pos (2*dest) (time+ticks) (max peak (2*dest+1)) (marked dest b m)
  have effective : effectiveInput sym r.firstAnchor di=dir := by
    rw [first]
    exact (boundary_control w i di fit).1
  have path : execute (MarkerMove.phase 10) (MarkerMove.command false dir) src ticks c=finish :=
    (mover_execute false dir src c ticks).trans (MarkerMove.input_marker src m w.length i j pos time peak di fit hp room)
  have result := service_run p src (MarkerMove.phase 10) (MarkerMove.command false dir)
    (inputReg r) (fun _ => shifted r sym di)
    (fun u v => by simpa only [effective] using input_rule p r q data sym di dw act ok u v)
    ticks c hp room (congrArg TapeMachine.Config.clock path)
  rw [path] at result
  exact result

theorem origin_service (p : TapeMachine.Program) (w src : TapeMachine.Word) (r : Reg p.states)
    (work : Memory) (a j pos time peak : Nat) (ha : a≤4*w.length) (hp : pos ≤ src.length+1)
    (room : 2*workBase w.length+1≤peak) :
    let b := workBase w.length+j
    let mem := marked a b (splitMemory w work)
    let ticks := 2*(4*w.length-a)+3
    run p src ticks (frame (probeReg r 9 (0 : Fin 3)) pos (2*a) time peak mem) =
      frame (located r (decide (j=0))) pos (2*workBase w.length) (time+ticks) peak mem := by
  let ticks := 2*(4*w.length-a)+3
  let mem := marked a (workBase w.length+j) (splitMemory w work)
  let c := atCell (.inl (0 : Fin 3)) pos (2*a) time peak mem
  let finish := atCell (n := 3) (.inr (decide (j=0))) pos (2*workBase w.length) (time+ticks) peak mem
  have path : execute 0 originCode src ticks c=finish := work_origin src w work a j pos time peak ha hp room
  have result := service_run p src (0 : Fin 3) originCode (probeReg r 9) (located r)
    (origin_rule p r) ticks c hp (by change 2*a+1≤peak; unfold workBase at room; omega)
    (congrArg TapeMachine.Config.clock path)
  rw [path] at result
  exact result

/-- Return from the decoded position to the input marker through even slots. -/
theorem restore_anchor (p : TapeMachine.Program) (src : TapeMachine.Word) (r : Reg p.states)
    (m : Memory) (a b pos peak d time : Nat) (hp : pos ≤ src.length+1)
    (room : 2*(a+d)+1≤peak) :
    let mem := marked a b m
    run p src (2*d) (frame (HaltCycle.phaseReg r 5) pos (2*(a+d)) time peak mem) =
      frame (HaltCycle.phaseReg r 5) pos (2*a) (time+2*d) peak mem := by
  dsimp only
  let mem := marked a b m
  induction d generalizing time with
  | zero => simp only [Nat.mul_zero,Nat.add_zero,run,execute]
  | succ d ih =>
    let x := a+d
    have miss : mem (2*(x+1)) ≠ some false := before_input a b (x+1) m (by dsimp only [x]; omega)
    have fst := advance p src (HaltCycle.phaseReg r 5) (HaltCycle.phaseReg r 6) pos (2*(x+1)) (2*x+1) time peak mem
      .left (ite_eq_right miss) (by change 2*(x+1)-1=2*x+1; omega) hp (by dsimp only [x]; omega)
    have snd := advance p src (HaltCycle.phaseReg r 6) (HaltCycle.phaseReg r 5) pos (2*x+1) (2*x) (time+1) peak mem
      .left rfl (by change 2*x+1-1=2*x; omega) hp (by dsimp only [x]; omega)
    have pair : run p src 2 (frame (HaltCycle.phaseReg r 5) pos (2*(x+1)) time peak mem) =
        frame (HaltCycle.phaseReg r 5) pos (2*x) (time+2) peak mem := by rw [run_two,fst,snd]
    have rest : run p src (2*d) (frame (HaltCycle.phaseReg r 5) pos (2*x) (time+2) peak mem) =
        frame (HaltCycle.phaseReg r 5) pos (2*a) (time+2+2*d) peak mem := by
      apply ih (time := time+2)
      omega
    have position : a+(d+1)=x+1 := by dsimp only [x]; omega
    rw [show 2*(d+1)=2+2*d by omega,run_add p src 2 (2*d),position]
    change run p src (2*d) (run p src 2 (frame (HaltCycle.phaseReg r 5) pos (2*(x+1)) time peak mem)) = _
    rw [pair]
    exact rest.trans (congrArg (fun ct => frame (HaltCycle.phaseReg r 5) pos (2*a) ct peak mem)
      (Nat.add_assoc time 2 (2*d)))

def moveTicks (w : TapeMachine.Word) (i j : Nat) (di dw : TapeMachine.Motion) : Nat :=
  let a := MarkerMove.anchor i
  let b := workBase w.length+j
  let dest := MarkerMove.anchor (MarkerMove.inputNext w.length i di)
  let sym := TapeMachine.scanInput w i
  let fetch := 2+2*(b-a)+1+symbolTicks sym
  fetch+1+2*HaltCycle.stride sym+1+(if a=0 then 3 else 5)+
    MarkerMove.cost false (MarkerMove.direction a dest)+(2*(4*w.length-dest)+3)+workTicks j dw

theorem move_cycle (p : TapeMachine.Program) (w src : TapeMachine.Word) (q next : Fin p.states)
    (work : Memory) (i j pos time peak : Nat) (data : Option Bool) (di dw : TapeMachine.Motion)
    (fit : i≤w.length+1) (hp : pos ≤ src.length+1) (room : 2*(workBase w.length+j)+1≤peak)
    (act : p.transition q (TapeMachine.scanInput w i) (work j)=.move next data di dw) :
    let a := MarkerMove.anchor i
    let b := workBase w.length+j
    let i' := MarkerMove.inputNext w.length i di
    let a' := MarkerMove.anchor i'
    let b' := workBase w.length+TapeMachine.shift j dw
    let ticks := moveTicks w i j di dw
    run p src ticks (frame (ready q (decide (i=0))) pos (2*b) time peak (marked a b (splitMemory w work))) =
      frame (ready next (decide (i'=0))) pos (2*b') (time+ticks) (max (max peak (2*b+2)) (2*b'+1))
        (marked a' b' (splitMemory w (store work j data))) := by
  let a := MarkerMove.anchor i
  let base := workBase w.length
  let b := base+j
  let i' := MarkerMove.inputNext w.length i di
  let a' := MarkerMove.anchor i'
  let b' := base+TapeMachine.shift j dw
  let m := splitMemory w work
  let mem := marked a b m
  let sym := TapeMachine.scanInput w i
  let l := decide (i=0)
  let first := decide (a=0)
  let u := HaltCycle.stride sym
  let pk := max peak (2*b+2)
  let t := 2+2*(b-a)+1+symbolTicks sym
  let probe := if a=0 then 3 else 5
  let im := MarkerMove.cost false (MarkerMove.direction a a')
  let orig := 2*(4*w.length-a')+3
  let wf := workTicks j dw
  have fit' : i'≤w.length+1 := min_le_right _ _
  have before : a'≤4*w.length := by dsimp only [a',MarkerMove.anchor]; omega
  have sep : a'<base := by dsimp only [base,workBase]; omega
  have base_le : base≤b := by dsimp only [b]; omega
  have decodeFit : a+u≤b := HaltCycle.reader_fits w i j fit
  have enough : 2*b+2≤pk := le_max_right _ _
  let r := seeking q l (work j) 2
  obtain ⟨s,ok,select,h0⟩ := HaltCycle.fetch_position p w src q work i j pos time peak fit hp room
  let r4 := reading r s
  let r8 := anchored r4 first
  let r9 := shifted r8 sym di
  let r10 := located r9 (decide (j=0))
  change run p src t (frame (ready q l) pos (2*b) time peak mem) =
    frame r4 pos (2*(a+u)) (time+t) pk mem at h0
  have sel : selected p r4=.move next data di dw := select.trans act
  have one_tick (c : TapeMachine.Config (capacity p.states)) :
      run p src 1 c = TapeMachine.tick (machine p) src c := rfl
  have h1 : run p src 1 (frame r4 pos (2*(a+u)) (time+t) pk mem) =
      frame (HaltCycle.phaseReg r4 5) pos (2*(a+u)) (time+t+1) pk mem := by
    rw [one_tick]
    apply advance p src r4 (HaltCycle.phaseReg r4 5) pos (2*(a+u)) (2*(a+u)) (time+t) pk mem .stay
    · have branch : p.transition r.state sym r.saved=.move next data di dw := act
      have decodedSym : decoded s=some sym := ok
      change control p (reading r s) (mem (2*(a+u))) = _
      simp only [reader_dispatch,decodedSym,branch,HaltCycle.phaseReg,r4]
    · rfl
    · exact hp
    · omega
  let tm1 := time+t+1
  have h2 := restore_anchor p src r4 m a b pos pk u tm1 hp (by omega)
  let tm2 := tm1+2*u
  have hit : mem (2*a)=some false := by
    unfold mem
    rw [marker_cell]
    simp [flag]
  have h3 : run p src 1 (frame (HaltCycle.phaseReg r4 5) pos (2*a) tm2 pk mem) =
      frame (probeReg r4 7 (0 : Fin 5)) pos (2*a) (tm2+1) pk mem := by
    rw [one_tick]
    exact advance p src (HaltCycle.phaseReg r4 5) (probeReg r4 7 (0 : Fin 5)) pos (2*a) (2*a) tm2 pk mem .stay (ite_eq_left hit) rfl hp (by omega)
  let tm3 := tm2+1
  have h4 := anchor_service p src r4 m a b pos tm3 pk hp (by omega)
  let tm4 := tm3+probe
  have h5 := input_service p src w r8 next data di dw m i j pos tm4 pk sel ok fit rfl hp (by omega)
  have stable : max pk (2*a'+1)=pk := max_eq_left (by omega)
  change run p src im (frame r8 pos (2*a) tm4 pk mem) =
    frame r9 pos (2*a') (tm4+im) (max pk (2*a'+1)) (marked a' b m) at h5
  rw [stable] at h5
  let tm5 := tm4+im
  have h6 := origin_service p w src r9 work a' j pos tm5 pk before hp (by change 2*base+1≤pk; omega)
  let tm6 := tm5+orig
  have h7 := work_finish p w src r10 next data di dw work a' j pos tm6 pk sel rfl sep hp enough
  have path1 := HaltCycle.join_run p src t 1 h0 h1
  have path2 := HaltCycle.join_run p src (t+1) (2*u) path1 h2
  have path3 := HaltCycle.join_run p src (t+1+2*u) 1 path2 h3
  have path4 := HaltCycle.join_run p src (t+1+2*u+1) probe path3 h4
  have path5 := HaltCycle.join_run p src (t+1+2*u+1+probe) im path4 h5
  have path6 := HaltCycle.join_run p src (t+1+2*u+1+probe+im) orig path5 h6
  have path7 := HaltCycle.join_run p src (t+1+2*u+1+probe+im+orig) wf path6 h7
  have leftFlag : r10.leftEnd=decide (i'=0) := (boundary_control w i di fit).2
  have clock : tm6+wf=time+moveTicks w i j di dw := by
    change time+t+1+2*u+1+probe+im+orig+wf =
      time+(t+1+2*u+1+probe+im+orig+wf)
    omega
  change run p src (moveTicks w i j di dw) (frame (ready q l) pos (2*b) time peak mem) =
    frame (ready next r10.leftEnd) pos (2*b') (tm6+wf) (max pk (2*b'+1))
      (marked a' b' (splitMemory w (store work j data))) at path7
  rw [leftFlag,clock] at path7
  exact path7

/-- A single cycle costs at most four times the logical work-marker address
plus a constant, independently of the transition table. -/
theorem moveTicks_le (w : TapeMachine.Word) (i j : Nat) (di dw : TapeMachine.Motion) :
    moveTicks w i j di dw ≤ 4*(workBase w.length+j)+45 := by
  let sym := TapeMachine.scanInput w i
  let a := MarkerMove.anchor i
  let a' := MarkerMove.anchor (MarkerMove.inputNext w.length i di)
  have hs : symbolTicks sym≤8 := by cases sym <;> simp [symbolTicks]
  have hu : HaltCycle.stride sym≤4 := by cases sym <;> simp [HaltCycle.stride]
  have ha : (if a=0 then 3 else 5 : Nat)≤5 := by split <;> decide
  have costI (d : TapeMachine.Motion) : MarkerMove.cost false d≤10 := by cases d <;> decide
  have costW (d : TapeMachine.Motion) : MarkerMove.cost true d≤4 := by cases d <;> decide
  have hi := costI (MarkerMove.direction a a')
  have hw := costW (localMotion (decide (j=0)) dw)
  change 2+2*(4*w.length+1+j-a)+1+symbolTicks sym+1+2*HaltCycle.stride sym+1+
    (if a=0 then 3 else 5)+MarkerMove.cost false (MarkerMove.direction a a')+
    (2*(4*w.length-a')+3)+(2*j+2+MarkerMove.cost true (localMotion (decide (j=0)) dw)) ≤
    4*(4*w.length+1+j)+45
  omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.MoveCycle
