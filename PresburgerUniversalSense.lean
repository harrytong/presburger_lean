module

public import PresburgerUniversalDispatch

/-! Sense both symbols on the physical marked tape and select a dispatch
continuation using the saved finite register at the work marker. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.UniversalDispatch.Sense

/-- Add a distant scratch tag and retain the incoming physical high-water mark. -/
def overlay {n : Nat} (f pk : Nat) (c : TapeMachine.Config n) : TapeMachine.Config n :=
  {c with tape := tagged c.tape f, peak := pk}

theorem tick_space (p : TapeMachine.Program) (src : TapeMachine.Word) (c : TapeMachine.Config p.states)
    (valid : c.workPos+1≤c.peak) :
    let u := TapeMachine.tick p src c
    c.peak≤u.peak ∧ u.workPos+1≤u.peak := by
  cases h : c.control with
  | inr ans => simpa only [TapeMachine.tick,h] using And.intro (Nat.le_refl c.peak) valid
  | inl q =>
    simp only [TapeMachine.tick,h]
    cases p.transition q (TapeMachine.scanInput src c.inputPos) (c.tape c.workPos) with
    | halt ans => exact ⟨Nat.le_refl _,valid⟩
    | move next z di dw => exact ⟨Nat.le_max_left _ _,Nat.le_max_right _ _⟩

theorem run_space (p : TapeMachine.Program) (src : TapeMachine.Word) (t : Nat)
    (c : TapeMachine.Config p.states) (valid : c.workPos+1≤c.peak) :
    c.peak≤(travelRun p src t c).peak := by
  induction t generalizing c with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have h := tick_space p src c valid
    exact Nat.le_trans h.1 (ih _ h.2)

theorem tag_store (m : Memory) (f x : Nat) (v : Option Bool) (apart : x≠2*f) :
    store (tagged m f) x v = tagged (store m x v) f := by
  funext y
  by_cases h : y=x
  · subst y; simp [tagged,store,apart]
  · simp [tagged,store,h]

theorem overlay_tick (p : TapeMachine.Program) (src : TapeMachine.Word) (c : TapeMachine.Config p.states)
    (f pk : Nat) (apart : c.workPos<2*f) (limit : (TapeMachine.tick p src c).peak≤pk) :
    TapeMachine.tick p src (overlay f pk c) = overlay f pk (TapeMachine.tick p src c) := by
  rcases c with ⟨ctl,pos,x,m,tm,old⟩
  cases ctl with
  | inr ans => rfl
  | inl q =>
    let c := atCell (.inl q) pos x tm old m
    let op := p.transition q (TapeMachine.scanInput src pos) (m x)
    have ne : x≠2*f := Nat.ne_of_lt apart
    have same : tagged m f x=m x := ite_eq_right ne
    change TapeMachine.perform src (overlay f pk c)
      (p.transition q (TapeMachine.scanInput src pos) (tagged m f x)) =
      overlay f pk (TapeMachine.perform src c op)
    rw [same]
    change TapeMachine.perform src (overlay f pk c) op = overlay f pk (TapeMachine.perform src c op)
    change (TapeMachine.perform src c op).peak≤pk at limit
    revert limit
    cases op with
    | halt ans => intro _; rfl
    | move next v di dw =>
      intro limit
      change max old (TapeMachine.shift x dw+1) ≤ pk at limit
      have room : TapeMachine.shift x dw+1≤pk := (Nat.le_max_right old _).trans limit
      let pos' := min (TapeMachine.shift pos di) (src.length+1)
      let x' := TapeMachine.shift x dw
      change atCell (.inl next) pos' x' (tm+1) (max pk (TapeMachine.shift x dw+1)) (store (tagged m f) x v) =
        atCell (.inl next) pos' x' (tm+1) pk (tagged (store m x v) f)
      rw [max_eq_left room,tag_store m f x v ne]

theorem overlay_run (p : TapeMachine.Program) (src : TapeMachine.Word) (t : Nat)
    (c : TapeMachine.Config p.states) (f pk : Nat) (valid : c.workPos+1≤c.peak)
    (limit : (travelRun p src t c).peak≤2*f) (reserve : 2*f≤pk) :
    travelRun p src t (overlay f pk c) = overlay f pk (travelRun p src t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    let u := TapeMachine.tick p src c
    have bounds := tick_space p src c valid
    change (travelRun p src t u).peak≤2*f at limit
    have cap : u.peak≤2*f := (run_space p src t u bounds.2).trans limit
    have old : c.peak≤2*f := bounds.1.trans cap
    change travelRun p src t (TapeMachine.tick p src (overlay f pk c)) = _
    rw [overlay_tick p src c f pk (by omega) (cap.trans reserve)]
    exact ih u bounds.2 limit

/-- A one-state simulated program takes the controller's read-and-return path. -/
def probe : TapeMachine.Program := ⟨1,(0 : Fin 1),fun _ _ _ => .halt true⟩

def sensor := machine probe

def readTime (a b : Nat) (sym : TapeMachine.InputSymbol) :=
  (2+2*(b-a)+1+symbolTicks sym)+(1+2*(b-(a+HaltCycle.stride sym)))

theorem read_clock (a b : Nat) (sym : TapeMachine.InputSymbol) (fits : a+HaltCycle.stride sym≤b) :
    readTime a b sym+1=HaltCycle.haltCost a b sym := by
  simpa only [readTime,Nat.add_assoc] using HaltCycle.cost_sum a b sym fits

theorem sensor_run_eq (src : TapeMachine.Word) (t : Nat) (c : TapeMachine.Config sensor.states) :
    travelRun sensor src t c = run probe src t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => exact ih _

/-- Reach the last live register; it retains both observed symbols. -/
theorem register_run (w src : TapeMachine.Word) (work : Memory) (i j pos tm : Nat)
    (fit : i≤w.length+1) (hp : pos ≤ src.length+1) :
    let a := MarkerMove.anchor i
    let b := workBase w.length+j
    let m := marked a b (splitMemory w work)
    let l := decide (i=0)
    let sym := TapeMachine.scanInput w i
    let t := readTime a b sym
    ∃ r : Reg 1, decoded r.symbol=some sym ∧ r.saved=work j ∧ r.leftEnd=l ∧
      (∀ u, sensor.transition (packReg r) u (m (2*b))=.halt true) ∧
      travelRun sensor src t (frame (ready (0 : Fin 1) l) pos (2*b) tm (2*b+1) m) =
        frame r pos (2*b) (tm+t) (2*b+2) m := by
  let a := MarkerMove.anchor i
  let b := workBase w.length+j
  let mem := splitMemory w work
  let m := marked a b mem
  let l := decide (i=0)
  let sym := TapeMachine.scanInput w i
  let x := a+HaltCycle.stride sym
  let pre := 2+2*(b-a)+1+symbolTicks sym
  let base := seeking (0 : Fin 1) l (work j) 2
  have fits : x≤b := HaltCycle.reader_fits w i j fit
  obtain ⟨s,ok,selectedOp,path⟩ := HaltCycle.fetch_position probe w src (0 : Fin 1) work
    i j pos tm (2*b+1) fit hp (Nat.le_refl _)
  let reg := reading base s
  let dest := HaltCycle.phaseReg reg 10
  have oldPeak : max (2*b+1) (2*b+2)=2*b+2 := max_eq_right (by omega)
  change run probe src pre (frame (ready (0 : Fin 1) l) pos (2*b) tm (2*b+1) m) =
    frame reg pos (2*x) (tm+pre) (max (2*b+1) (2*b+2)) m at path
  rw [oldPeak] at path
  have enter : run probe src 1 (frame reg pos (2*x) (tm+pre) (2*b+2) m) =
      frame dest pos (2*x) (tm+pre+1) (2*b+2) m := by
    change TapeMachine.tick (machine probe) src (frame reg pos (2*x) (tm+pre) (2*b+2) m) = _
    refine Controller.advance probe src reg dest pos (2*x) (2*x) (tm+pre) (2*b+2) m .stay
      ?_ rfl hp (by omega)
    change control probe (reading base s) _ = _
    simp only [reader_dispatch,ok,probe,dest,HaltCycle.phaseReg,reg]
  have back := HaltCycle.return_sweep probe src reg mem a b pos (2*b+2) (b-x) x (tm+pre+1)
    hp (by omega) (by omega)
  have seen : selected probe reg=.halt true := selectedOp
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
    exact (Controller.dispatch probe dest u (m (2*b))).trans
      (haltRule probe reg (m (2*b)) hit seen)
  · have result := HaltCycle.join_run probe src pre (1+2*(b-x)) path
        (HaltCycle.join_run probe src 1 (2*(b-x)) enter back)
    have clockEq : (tm+pre+1)+2*(b-x) = tm+(pre+(1+2*(b-x))) := by omega
    exact (sensor_run_eq src (pre+(1+2*(b-x))) (frame (ready (0 : Fin 1) l) pos (2*b) tm (2*b+1) m)).trans
      (result.trans (congrArg (fun time => frame dest pos (2*b) time (2*b+2) m) clockEq))

/-- A finite register selects a copy of an equal-width continuation program.
The bank decoder uses quotient and remainder only on finite control indices. -/
structure Bank (k n : Nat) where
  start : Fin k → Fin n
  code : Fin k → Fin n → TapeMachine.InputSymbol → Option Bool → TapeMachine.Action n

def bankState {k n : Nat} (key : Fin k) (q : Fin n) : Fin (k+k*n) :=
  simState k (appendDigit key q)

def connectAction {k n : Nat} (bank : Bank k n) (q : Fin k) (cell : Option Bool) :
    TapeMachine.Action k → TapeMachine.Action (k+k*n)
  | .move u v di dw => .move (writerState (k*n) u) v di dw
  | .halt _ => .move (bankState q (bank.start q)) cell .stay .stay

def connect (p : TapeMachine.Program) {n : Nat} (hn : 0<n) (bank : Bank p.states n) :
    TapeMachine.Program where
  states := p.states+p.states*n
  start := writerState (p.states*n) p.start
  transition z sym v :=
    if h : z.val<p.states then
      let q : Fin p.states := ⟨z.val,h⟩
      connectAction bank q v (p.transition q sym v)
    else
      let rest : Fin (p.states*n) := ⟨z.val-p.states,by have h' := z.isLt; omega⟩
      let pair := splitDigit (n:=p.states) n hn rest
      liftAction (bankState pair.1) (bank.code pair.1 pair.2 sym v)

theorem connect_front (p : TapeMachine.Program) {n : Nat} (hn : 0<n) (bank : Bank p.states n)
    (q : Fin p.states) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (connect p hn bank).transition (writerState (p.states*n) q) sym v =
      connectAction bank q v (p.transition q sym v) := by
  simp only [connect,writerState,dite_eq_left q.isLt]

theorem connect_back (p : TapeMachine.Program) {n : Nat} (hn : 0<n) (bank : Bank p.states n)
    (key : Fin p.states) (q : Fin n) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (connect p hn bank).transition (bankState key q) sym v =
      liftAction (bankState key) (bank.code key q sym v) := by
  let u := appendDigit key q
  have miss : ¬(bankState key q).val<p.states := by change ¬p.states+u.val<p.states; omega
  unfold connect
  dsimp only
  rw [dite_eq_right miss]
  let z : Fin (p.states*n) := ⟨(bankState key q).val-p.states,by
    have h := (bankState key q).isLt
    omega⟩
  have eqn : z=u := Fin.ext (by change p.states+u.val-p.states=u.val; omega)
  change liftAction (bankState (splitDigit n hn z).1)
    (bank.code (splitDigit n hn z).1 (splitDigit n hn z).2 sym v) = _
  rw [eqn,show splitDigit n hn u=(key,q) from split_append hn key q]

/-- Embed the prefix up to any live endpoint. No halt transition occurs in it. -/
theorem live_prefix (p : TapeMachine.Program) {n : Nat} (hn : 0<n) (bank : Bank p.states n)
    (src : TapeMachine.Word) (t : Nat) (c e : TapeMachine.Config p.states)
    (live : ∃ q, e.control=.inl q) (path : travelRun p src t c=e) :
    travelRun (connect p hn bank) src t (liftConfig (writerState (p.states*n)) c) =
      liftConfig (writerState (p.states*n)) e := by
  let ι := writerState (n:=p.states) (p.states*n)
  induction t generalizing c with
  | zero => exact congrArg (liftConfig ι) path
  | succ t ih =>
    rcases c with ⟨ctl,pos,x,m,tm,pk⟩
    cases ctl with
    | inr ans =>
      change travelRun p src (t+1) (atCell (.inr ans) pos x tm pk m)=e at path
      rw [stopped_run] at path
      obtain ⟨q,hq⟩ := live
      rw [←path] at hq
      cases hq
    | inl q =>
      let c := atCell (.inl q) pos x tm pk m
      let sym := TapeMachine.scanInput src pos
      change travelRun p src t (TapeMachine.perform src c (p.transition q sym (m x)))=e at path
      cases act : p.transition q sym (m x) with
      | halt ans =>
        rw [act] at path
        change travelRun p src t (atCell (.inr ans) pos x (tm+1) pk m)=e at path
        rw [stopped_run] at path
        obtain ⟨q',h⟩ := live
        rw [←path] at h
        cases h
      | move u z di dw =>
        rw [act] at path
        change travelRun (connect p hn bank) src t (TapeMachine.perform src (liftConfig ι c)
          ((connect p hn bank).transition (writerState (p.states*n) q) sym (m x))) = _
        rw [connect_front,act]
        have one := lift_perform ι src c (.move u z di dw)
        change TapeMachine.perform src (liftConfig ι c) (.move (ι u) z di dw) = _ at one
        change travelRun (connect p hn bank) src t
          (TapeMachine.perform src (liftConfig ι c) (.move (ι u) z di dw)) = _
        exact (congrArg (travelRun (connect p hn bank) src t) one).trans (ih _ path)

theorem jump_tick (p : TapeMachine.Program) {n : Nat} (hn : 0<n) (bank : Bank p.states n)
    (q : Fin p.states) (src : TapeMachine.Word) (pos x tm pk : Nat) (m : Memory)
    (fit : pos ≤ src.length+1) (room : x+1≤pk)
    (act : p.transition q (TapeMachine.scanInput src pos) (m x)=.halt true) :
    TapeMachine.tick (connect p hn bank) src
      (liftConfig (writerState (p.states*n)) (atCell (.inl q) pos x tm pk m)) =
      liftConfig (bankState q) (atCell (.inl (bank.start q)) pos x (tm+1) pk m) := by
  change TapeMachine.perform src _ ((connect p hn bank).transition (writerState (p.states*n) q)
    (TapeMachine.scanInput src pos) (m x)) = _
  rw [connect_front,act]
  change atCell (.inl (bankState q (bank.start q))) (min pos (src.length+1)) x (tm+1)
    (max pk (x+1)) (store m x (m x)) = atCell (.inl (bankState q (bank.start q))) pos x (tm+1) pk m
  rw [min_eq_left fit,max_eq_left room,show store m x (m x)=m from keep_cell _ _]

def branch {k n : Nat} (bank : Bank k n) (key : Fin k) : TapeMachine.Program :=
  ⟨n,bank.start key,bank.code key⟩

theorem branch_tick (p : TapeMachine.Program) {n : Nat} (hn : 0<n) (bank : Bank p.states n)
    (key : Fin p.states) (src : TapeMachine.Word) (c : TapeMachine.Config n) :
    TapeMachine.tick (connect p hn bank) src (liftConfig (bankState key) c) =
      liftConfig (bankState key) (TapeMachine.tick (branch bank key) src c) := by
  rcases c with ⟨ctl,pos,x,m,tm,pk⟩
  cases ctl with
  | inr ans => rfl
  | inl q =>
    let c := atCell (.inl q) pos x tm pk m
    change TapeMachine.perform src (liftConfig (bankState key) c)
      ((connect p hn bank).transition (bankState key q) (TapeMachine.scanInput src pos) (m x)) =
      liftConfig (bankState key) (TapeMachine.perform src c (bank.code key q (TapeMachine.scanInput src pos) (m x)))
    rw [connect_back,lift_perform]

theorem branch_run (p : TapeMachine.Program) {n : Nat} (hn : 0<n) (bank : Bank p.states n)
    (key : Fin p.states) (src : TapeMachine.Word) (t : Nat) (c : TapeMachine.Config n) :
    travelRun (connect p hn bank) src t (liftConfig (bankState key) c) =
      liftConfig (bankState key) (travelRun (branch bank key) src t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    change travelRun (connect p hn bank) src t
      (TapeMachine.tick (connect p hn bank) src (liftConfig (bankState key) c)) = _
    rw [branch_tick]
    exact ih _

def width := (dispatch .leftEnd none true).states

theorem width_pos : 0<width := lt_of_le_of_lt (Nat.zero_le _) (dispatch .leftEnd none true).start.isLt

def choose (key : Fin sensor.states) : TapeMachine.Program :=
  let r := unpackReg (n:=1) key
  dispatch ((decoded r.symbol).getD .leftEnd) r.saved r.leftEnd

def branches : Bank sensor.states width :=
  ⟨fun q => (choose q).start,fun q => (choose q).transition⟩

def sensingMachine := connect sensor width_pos branches

def initialControl (l : Bool) : Fin sensingMachine.states :=
  writerState (sensor.states*width) (packReg (ready (0 : Fin 1) l))

theorem standard_entry : sensingMachine.start=initialControl true := rfl

theorem choice_eq (r : Reg 1) (sym : TapeMachine.InputSymbol) (v : Option Bool) (l : Bool)
    (ok : decoded r.symbol=some sym) (value : r.saved=v) (flagEq : r.leftEnd=l) :
    branch branches (packReg r)=dispatch sym v l := by
  subst v
  subst l
  let selectReg (u : Reg 1) := dispatch ((decoded u.symbol).getD .leftEnd) u.saved u.leftEnd
  have symbolEq : (decoded r.symbol).getD .leftEnd = sym :=
    congrArg (fun z : Option TapeMachine.InputSymbol => z.getD .leftEnd) ok
  exact (congrArg selectReg (reg_inverse r)).trans
    (congrArg (fun observed => dispatch observed r.saved r.leftEnd) symbolEq)

/-- One fixed finite transition table senses both symbols, routes to the
corresponding dispatcher, and simulates any number of its physical ticks. -/
theorem sensed_dispatch (w src : TapeMachine.Word) (work : Memory) (i j d pos tm pk : Nat)
    (fit : i≤w.length+1) (hp : pos ≤ src.length+1)
    (reserve : 2*(workBase w.length+j+d+1)+1≤pk) :
    let a := MarkerMove.anchor i
    let b := workBase w.length+j
    let m := tagged (marked a b (splitMemory w work)) (b+d+1)
    let l := decide (i=0)
    let sym := TapeMachine.scanInput w i
    let ticks := HaltCycle.haltCost a b sym
    ∃ key : Fin sensor.states, ∀ extra : Nat,
      travelRun sensingMachine src (ticks+extra) (atCell (.inl (initialControl l)) pos (2*b) tm pk m) =
        liftConfig (bankState key) (travelRun (dispatch sym (work j) l) src extra
          (beginAt (dispatch sym (work j) l) pos (2*b) (tm+ticks) pk m)) := by
  let a := MarkerMove.anchor i
  let b := workBase w.length+j
  let f := b+d+1
  let raw := marked a b (splitMemory w work)
  let m := tagged raw f
  let l := decide (i=0)
  let sym := TapeMachine.scanInput w i
  let t := readTime a b sym
  let smallStart := frame (ready (0 : Fin 1) l) pos (2*b) tm (2*b+1) raw
  change 2*f+1≤pk at reserve
  obtain ⟨r,ok,value,flagEq,halted,path⟩ := register_run w src work i j pos tm fit hp
  let key := packReg r
  let smallEnd := frame r pos (2*b) (tm+t) (2*b+2) raw
  change travelRun sensor src t smallStart=smallEnd at path
  have far : 2*b+2≤2*f := by dsimp only [f]; omega
  have cap : (travelRun sensor src t smallStart).peak≤2*f := by rw [path]; exact far
  have protect := (overlay_run sensor src t smallStart f pk (Nat.le_refl _) cap
    (by omega)).trans (congrArg (overlay f pk) path)
  let start := atCell (.inl (initialControl l)) pos (2*b) tm pk m
  let endCfg := atCell (.inl key) pos (2*b) (tm+t) pk m
  have first : travelRun sensingMachine src t start =
      liftConfig (writerState (sensor.states*width)) endCfg :=
    live_prefix sensor width_pos branches src t (overlay f pk smallStart) endCfg ⟨key,rfl⟩ protect
  have same : m (2*b)=raw (2*b) := ite_eq_right (show 2*b≠2*f by omega)
  have stop : sensor.transition key (TapeMachine.scanInput src pos) (m (2*b))=.halt true := by
    rw [same]; exact halted _
  have last := jump_tick sensor width_pos branches key src pos (2*b) (tm+t) pk m hp (by omega) stop
  have fits := HaltCycle.reader_fits w i j fit
  have clock : t+1=HaltCycle.haltCost a b sym := read_clock a b sym fits
  have entry : travelRun sensingMachine src (t+1) start =
      liftConfig (bankState key) (beginAt (branch branches key) pos (2*b) (tm+(t+1)) pk m) := by
    have path := (travel_add sensingMachine src t 1 start).trans
      ((congrArg (travelRun sensingMachine src 1) first).trans last)
    exact path.trans (congrArg (fun ct => liftConfig (bankState key)
      (beginAt (branch branches key) pos (2*b) ct pk m)) (Nat.add_assoc tm t 1))
  rw [clock] at entry
  refine ⟨key,?_⟩
  intro extra
  have route := branch_run sensor width_pos branches key src extra
    (beginAt (branch branches key) pos (2*b) (tm+HaltCycle.haltCost a b sym) pk m)
  -- A run returns a configuration indexed by its program's state count.
  have replay (u v : TapeMachine.Program) (h : u=v) :
      HEq (travelRun u src extra (beginAt u pos (2*b) (tm+HaltCycle.haltCost a b sym) pk m))
          (travelRun v src extra (beginAt v pos (2*b) (tm+HaltCycle.haltCost a b sym) pk m)) := by
    cases h
    rfl
  have finish : travelRun (branch branches key) src extra
      (beginAt (branch branches key) pos (2*b) (tm+HaltCycle.haltCost a b sym) pk m) =
      travelRun (dispatch sym (work j) l) src extra
        (beginAt (dispatch sym (work j) l) pos (2*b) (tm+HaltCycle.haltCost a b sym) pk m) :=
    eq_of_heq (replay (branch branches key) (dispatch sym (work j) l)
      (choice_eq r sym (work j) l ok value flagEq))
  change travelRun sensingMachine src (HaltCycle.haltCost a b sym+extra) start = _
  have sensed := (travel_add sensingMachine src (HaltCycle.haltCost a b sym) extra start).trans
    (congrArg (travelRun sensingMachine src extra) entry)
  exact sensed.trans (route.trans (congrArg (liftConfig (bankState key)) finish))
/-- Dispatch on the actual observations, with the code head initially on a
unary state field. The simulated input w can itself be the padded description. -/
theorem sensed_row (p : TapeMachine.Program) (s : Fin p.states) (pad w : TapeMachine.Word)
    (work : Memory) (i j d pos tm pk : Nat) (fit : i≤w.length+1)
    (field : Reads (description p ++ pad) pos (Encoding.encodeIndex s.val))
    (reserve : 2*(workBase w.length+j+d+1)+1≤pk)
    (blank : ∀ x, 2*(workBase w.length+j+d+1)≤x →
      marked (MarkerMove.anchor i) (workBase w.length+j) (splitMemory w work) x=none) :
    let src := description p ++ pad
    let a := MarkerMove.anchor i
    let b := workBase w.length+j
    let f := b+d+1
    let m := marked a b (splitMemory w work)
    let sym := TapeMachine.scanInput w i
    let r := RankWriter.rowRank s sym (work j)
    let sense := HaltCycle.haltCost a b sym
    let seek := seekTime (d+1)
    let build := RankWriter.buildTime r (pos+s.val)
    let high := max pk (2*f+1+r+1)
    let l := decide (i=0)
    ∃ key : Fin sensor.states, ∃ pre post,
      Dispatch.keys p.states=pre++(s,sym,work j)::post ∧ pre.length=r ∧
      ∀ extra : Nat, let off := (skipped p pre).length
        let back := off+2+returnCost r (d+1)
        travelRun sensingMachine src (sense+(seek+(build+(back+extra))))
          (atCell (.inl (initialControl l)) pos (2*b) tm pk (tagged m f)) =
          liftConfig (bankState key) (embed (steps src extra
            (entryFrame l (off+1) (2*b) ((((tm+sense)+seek)+build)+back) high m))) := by
  let src := description p ++ pad
  let a := MarkerMove.anchor i
  let b := workBase w.length+j
  let sym := TapeMachine.scanInput w i
  let sense := HaltCycle.haltCost a b sym
  let r := RankWriter.rowRank s sym (work j)
  have hp : pos ≤ src.length+1 := by
    have last := (RankWriter.field_end src s.val pos field).2
    omega
  have sep : a<b := by dsimp only [a,b,MarkerMove.anchor,workBase]; omega
  obtain ⟨key,first⟩ := sensed_dispatch w src work i j d pos tm pk fit hp reserve
  obtain ⟨pre,post,keys,len,second⟩ := dispatch_run p s sym (work j) pad (splitMemory w work)
    a b d pos (tm+sense) pk (decide (i=0)) sep field blank reserve
  refine ⟨key,pre,post,keys,len,?_⟩
  intro extra
  let back := (skipped p pre).length+2+returnCost r (d+1)
  let tailTime := seekTime (d+1)+(RankWriter.buildTime r (pos+s.val)+(back+extra))
  exact (first tailTime).trans (congrArg (liftConfig (bankState key)) (second extra))

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.UniversalDispatch.Sense
