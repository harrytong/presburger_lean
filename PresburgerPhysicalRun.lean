module

public import PresburgerControllerMove

/-! Physical execution of a complete marked simulation. The initializer and the
controller share one work tape and one finite control. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun

def snapshot (p : TapeMachine.Program) (w : TapeMachine.Word) (c : TapeMachine.Config p.states)
    (pos time peak : Nat) : TapeMachine.Config (capacity p.states) :=
  let b := workBase w.length+c.workPos
  let ctl := c.control.map (fun q => packReg (ready q (decide (c.inputPos=0)))) id
  atCell ctl pos (2*b) time peak (marked (MarkerMove.anchor c.inputPos) b (splitMemory w c.tape))

def actionDuration {n : Nat} (w : TapeMachine.Word) (i j : Nat) : TapeMachine.Action n → Nat
  | .halt _ => HaltCycle.haltCost (MarkerMove.anchor i) (workBase w.length+j) (TapeMachine.scanInput w i)
  | .move _ _ di dw => MoveCycle.moveTicks w i j di dw

def duration (p : TapeMachine.Program) (w : TapeMachine.Word) (c : TapeMachine.Config p.states) : Nat :=
  match c.control with
  | .inr _ => 0
  | .inl q => actionDuration w c.inputPos c.workPos
      (p.transition q (TapeMachine.scanInput w c.inputPos) (c.tape c.workPos))

def updatedPeak (p : TapeMachine.Program) (w : TapeMachine.Word) (c : TapeMachine.Config p.states)
    (pk : Nat) : Nat :=
  match c.control with
  | .inr _ => pk
  | .inl _ => max (max pk (2*(workBase w.length+c.workPos)+2))
                  (2*(workBase w.length+(TapeMachine.tick p w c).workPos)+1)

theorem cycle (p : TapeMachine.Program) (w src : TapeMachine.Word) (c : TapeMachine.Config p.states)
    (pos time pk : Nat) (fit : c.inputPos ≤ w.length+1) (hp : pos ≤ src.length+1)
    (room : 2*(workBase w.length+c.workPos)+1 ≤ pk) :
    run p src (duration p w c) (snapshot p w c pos time pk) =
      snapshot p w (TapeMachine.tick p w c) pos (time+duration p w c) (updatedPeak p w c pk) := by
  rcases c with ⟨ctl,i,j,m,clock,space⟩
  cases ctl with
  | inr ans => rfl
  | inl q =>
    let c := (⟨Sum.inl q,i,j,m,clock,space⟩ : TapeMachine.Config p.states)
    let sym := TapeMachine.scanInput w i
    let b := workBase w.length+j
    cases act : p.transition q sym (m j) with
    | halt ans =>
      have h := HaltCycle.halt_cycle p w src q m i j pos time pk ans fit hp room act
      have hpk : max (max pk (2*b+2)) (2*b+1)=max pk (2*b+2) := by omega
      have dur : duration p w c = HaltCycle.haltCost (MarkerMove.anchor i) b sym := by
        change actionDuration w i j (p.transition q sym (m j)) = _
        exact congrArg (actionDuration w i j) act
      have tick : TapeMachine.tick p w c = TapeMachine.perform w c (.halt ans) :=
        congrArg (TapeMachine.perform w c) act
      have peakEq : updatedPeak p w c pk=max pk (2*b+2) := by
        change max (max pk (2*b+2)) (2*(workBase w.length+(TapeMachine.tick p w c).workPos)+1)=_
        rw [tick]
        exact hpk
      change run p src (duration p w c) (snapshot p w c pos time pk) =
        snapshot p w (TapeMachine.tick p w c) pos (time+duration p w c) (updatedPeak p w c pk)
      rw [dur,peakEq,tick]
      exact h
    | move next data di dw =>
      have h := MoveCycle.move_cycle p w src q next m i j pos time pk data di dw fit hp room act
      have dur : duration p w c = MoveCycle.moveTicks w i j di dw := by
        change actionDuration w i j (p.transition q sym (m j)) = _
        exact congrArg (actionDuration w i j) act
      have tick : TapeMachine.tick p w c = TapeMachine.perform w c (.move next data di dw) :=
        congrArg (TapeMachine.perform w c) act
      have peakEq : updatedPeak p w c pk =
          max (max pk (2*b+2)) (2*(workBase w.length+TapeMachine.shift j dw)+1) := by
        change max (max pk (2*b+2)) (2*(workBase w.length+(TapeMachine.tick p w c).workPos)+1)=_
        exact congrArg (fun z : TapeMachine.Config p.states =>
          max (max pk (2*b+2)) (2*(workBase w.length+z.workPos)+1)) tick
      change run p src (duration p w c) (snapshot p w c pos time pk) =
        snapshot p w (TapeMachine.tick p w c) pos (time+duration p w c) (updatedPeak p w c pk)
      rw [dur,peakEq,tick]
      exact h

theorem duration_le (p : TapeMachine.Program) (w : TapeMachine.Word) (c : TapeMachine.Config p.states) :
    duration p w c ≤ 4*(workBase w.length+c.workPos)+45 := by
  have action_bound (act : TapeMachine.Action p.states) :
      actionDuration w c.inputPos c.workPos act ≤ 4*(workBase w.length+c.workPos)+45 := by
    cases act with
    | move next data di dw => exact MoveCycle.moveTicks_le w c.inputPos c.workPos di dw
    | halt ans =>
      let a := MarkerMove.anchor c.inputPos
      let b := workBase w.length+c.workPos
      have travel : 4*(b-a) ≤ 4*b := Nat.mul_le_mul_left 4 (Nat.sub_le b a)
      have leftCost : 4*(b-a)+6 ≤ 4*b+45 :=
        Nat.add_le_add travel (by decide : (6 : Nat) ≤ 45)
      have otherCost : 4*(b-a)+5 ≤ 4*b+45 :=
        Nat.add_le_add travel (by decide : (5 : Nat) ≤ 45)
      change HaltCycle.haltCost a b (TapeMachine.scanInput w c.inputPos) ≤ 4*b+45
      cases TapeMachine.scanInput w c.inputPos with
      | leftEnd => exact leftCost
      | token _ => exact otherCost
      | rightEnd => exact otherCost
  unfold duration
  cases hc : c.control with
  | inr _ => exact Nat.zero_le _
  | inl q => exact action_bound (p.transition q (TapeMachine.scanInput w c.inputPos) (c.tape c.workPos))

def elapsed (p : TapeMachine.Program) (w : TapeMachine.Word) : Nat → Nat
  | 0 => 0
  | t+1 => elapsed p w t + duration p w (TapeMachine.after p w t)

def highWater (p : TapeMachine.Program) (w : TapeMachine.Word) : Nat → Nat
  | 0 => 2*workBase w.length+1
  | t+1 => updatedPeak p w (TapeMachine.after p w t) (highWater p w t)

theorem peak_room (p : TapeMachine.Program) (w : TapeMachine.Word) (t : Nat) :
    2*(workBase w.length+(TapeMachine.after p w t).workPos)+1 ≤ highWater p w t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    let c := TapeMachine.after p w t
    change 2*(workBase w.length+(TapeMachine.tick p w c).workPos)+1 ≤ updatedPeak p w c (highWater p w t)
    cases hc : c.control with
    | inl q => simpa only [updatedPeak,hc] using
        (le_max_right (max (highWater p w t) (2*(workBase w.length+c.workPos)+2))
          (2*(workBase w.length+(TapeMachine.tick p w c).workPos)+1))
    | inr ans => simpa only [updatedPeak,TapeMachine.tick,hc] using ih

theorem run_correct (p : TapeMachine.Program) (w src : TapeMachine.Word) (pos time t : Nat)
    (hp : pos ≤ src.length+1) :
    run p src (elapsed p w t) (snapshot p w (TapeMachine.initial p) pos time (highWater p w 0)) =
      snapshot p w (TapeMachine.after p w t) pos (time+elapsed p w t) (highWater p w t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let c := TapeMachine.after p w t
    let ticks := duration p w c
    have step := cycle p w src c pos (time+elapsed p w t) (highWater p w t)
      (TapeMachine.after_within p w t).1 hp (peak_room p w t)
    have joined := HaltCycle.join_run p src (elapsed p w t) ticks ih step
    exact joined.trans (congrArg (fun ct => snapshot p w (TapeMachine.tick p w c) pos ct
      (updatedPeak p w c (highWater p w t))) (Nat.add_assoc time (elapsed p w t) ticks))

theorem elapsed_bound (p : TapeMachine.Program) (w : TapeMachine.Word) (t s : Nat)
    (space : ∀ i ≤ t, (TapeMachine.after p w i).workPos+1 ≤ s) :
    elapsed p w t ≤ t*(4*(workBase w.length+s)+45) := by
  induction t with
  | zero => simp only [elapsed,Nat.zero_mul,Nat.le_refl]
  | succ t ih =>
    have prev := ih (fun i hi => space i (by omega))
    have head := space t (by omega)
    have step := duration_le p w (TapeMachine.after p w t)
    rw [elapsed,Nat.succ_mul]
    omega

theorem peak_bound (p : TapeMachine.Program) (w : TapeMachine.Word) (t s : Nat)
    (space : ∀ i ≤ t, (TapeMachine.after p w i).workPos+1 ≤ s) :
    highWater p w t ≤ 2*(workBase w.length+s) := by
  induction t with
  | zero =>
    have first := space 0 (Nat.le_refl _)
    change 0+1 ≤ s at first
    change 2*workBase w.length+1 ≤ 2*(workBase w.length+s)
    omega
  | succ t ih =>
    let c := TapeMachine.after p w t
    have prev := ih (fun i hi => space i (by omega))
    have old := space t (by omega)
    have newPos := space (t+1) (Nat.le_refl _)
    change c.workPos+1 ≤ s at old
    change (TapeMachine.tick p w c).workPos+1 ≤ s at newPos
    change updatedPeak p w c (highWater p w t) ≤ 2*(workBase w.length+s)
    cases hc : c.control <;> simp only [updatedPeak,hc] <;> omega

/-- Disjoint state ranges for the marked writer and its successor. -/
def writerState {n : Nat} (k : Nat) (q : Fin n) : Fin (n+k) :=
  ⟨q.val,by have h := q.isLt; omega⟩

def simState (n : Nat) {k : Nat} (q : Fin k) : Fin (n+k) :=
  ⟨n+q.val,by have h := q.isLt; omega⟩

def writerAction (a b : TapeMachine.Program) (v : Option Bool) :
    TapeMachine.Action a.states → TapeMachine.Action (a.states+b.states)
  | .move q data di dw => .move (writerState b.states q) data di dw
  | .halt _ => .move (simState a.states b.start) v .stay .stay

def sequence (a b : TapeMachine.Program) : TapeMachine.Program where
  states := a.states+b.states
  start := writerState b.states a.start
  transition q sym v :=
    if h : q.val<a.states then writerAction a b v (a.transition ⟨q.val,h⟩ sym v)
    else liftAction (simState a.states)
      (b.transition ⟨q.val-a.states,by have bound := q.isLt; omega⟩ sym v)

theorem writer_dispatch (a b : TapeMachine.Program) (q : Fin a.states)
    (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (sequence a b).transition (writerState b.states q) sym v =
      writerAction a b v (a.transition q sym v) := by
  simp only [sequence,writerState,dite_eq_left q.isLt]

theorem sim_dispatch (a b : TapeMachine.Program) (q : Fin b.states)
    (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (sequence a b).transition (simState a.states q) sym v =
      liftAction (simState a.states) (b.transition q sym v) := by
  have h : ¬a.states+q.val<a.states := by omega
  let sub : Fin b.states := ⟨a.states+q.val-a.states,by have hq:=q.isLt; omega⟩
  have same : sub=q := Fin.ext (by change a.states+q.val-a.states=q.val; omega)
  unfold sequence
  dsimp only
  rw [dite_eq_right (show ¬(simState a.states q).val<a.states from h)]
  change liftAction (simState a.states) (b.transition sub sym v) = _
  rw [same]

def writerConfig (a b : TapeMachine.Program) (c : TapeMachine.Config a.states) :
    TapeMachine.Config (a.states+b.states) :=
  let q := match c.control with
    | .inl q => writerState b.states q
    | .inr _ => simState a.states b.start
  atCell (.inl q) c.inputPos c.workPos c.clock c.peak c.tape

theorem writer_tick (a b : TapeMachine.Program) (src : TapeMachine.Word) (q : Fin a.states)
    (pos x time pk : Nat) (m : Memory) (hp : pos ≤ src.length+1) (space : x+1 ≤ pk) :
    let c := atCell (.inl q) pos x time pk m
    TapeMachine.tick (sequence a b) src (writerConfig a b c) = writerConfig a b (TapeMachine.tick a src c) := by
  let c := atCell (.inl q) pos x time pk m
  change TapeMachine.perform src (writerConfig a b c)
    ((sequence a b).transition (writerState b.states q) (TapeMachine.scanInput src pos) (m x)) =
    writerConfig a b (TapeMachine.perform src c (a.transition q (TapeMachine.scanInput src pos) (m x)))
  rw [writer_dispatch]
  cases a.transition q (TapeMachine.scanInput src pos) (m x) with
  | move next data di dw => rfl
  | halt ans =>
    change atCell (.inl (simState a.states b.start)) (min pos (src.length+1)) x (time+1)
      (max pk (x+1)) (fun j => if j=x then m x else m j) =
      atCell (.inl (simState a.states b.start)) pos x (time+1) pk m
    rw [min_eq_left hp,max_eq_left space,keep_cell]

theorem clock_bound (p : TapeMachine.Program) (w : TapeMachine.Word) (t : Nat) :
    (TapeMachine.after p w t).clock ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    cases hc : (TapeMachine.after p w t).control with
    | inl q => rw [TapeMachine.clock_advance p w t q hc]; omega
    | inr ans => rw [TapeMachine.terminal_fixed p w t 1 ans hc]; omega

theorem writer_prefix (a b : TapeMachine.Program) (src : TapeMachine.Word) (t : Nat)
    (liveTime : (TapeMachine.after a src t).clock=t) :
    TapeMachine.after (sequence a b) src t = writerConfig a b (TapeMachine.after a src t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases hc : (TapeMachine.after a src t).control with
    | inr ans =>
      have fixed := TapeMachine.terminal_fixed a src t 1 ans hc
      rw [fixed] at liveTime
      have bound := clock_bound a src t
      omega
    | inl q =>
      have prev := ih (TapeMachine.live_clock a src t q hc)
      have fit := TapeMachine.after_within a src t
      change TapeMachine.tick (sequence a b) src (TapeMachine.after (sequence a b) src t) =
        writerConfig a b (TapeMachine.tick a src (TapeMachine.after a src t))
      rw [prev]
      generalize he : TapeMachine.after a src t = c at hc fit ⊢
      rcases c with ⟨ctl,pos,x,m,tm,pk⟩
      change ctl=.inl q at hc
      subst ctl
      exact writer_tick a b src q pos x tm pk m fit.1 fit.2.1

theorem sim_tick (a b : TapeMachine.Program) (src : TapeMachine.Word) (c : TapeMachine.Config b.states) :
    TapeMachine.tick (sequence a b) src (liftConfig (simState a.states) c) =
      liftConfig (simState a.states) (TapeMachine.tick b src c) := by
  rcases c with ⟨ctl,pos,x,m,tm,pk⟩
  cases ctl with
  | inr ans => rfl
  | inl q =>
    let c := atCell (.inl q) pos x tm pk m
    change TapeMachine.perform src (liftConfig (simState a.states) c)
      ((sequence a b).transition (simState a.states q) (TapeMachine.scanInput src pos) (m x)) =
      liftConfig (simState a.states) (TapeMachine.perform src c (b.transition q (TapeMachine.scanInput src pos) (m x)))
    rw [sim_dispatch,lift_perform]

theorem suffix (a p : TapeMachine.Program) (src : TapeMachine.Word) (start ticks : Nat)
    (c : TapeMachine.Config (capacity p.states))
    (entry : TapeMachine.after (sequence a (machine p)) src start=liftConfig (simState a.states) c) :
    TapeMachine.after (sequence a (machine p)) src (start+ticks) =
      liftConfig (simState a.states) (run p src ticks c) := by
  induction ticks with
  | zero => exact entry
  | succ ticks ih =>
    have advance := congrArg (TapeMachine.tick (sequence a (machine p)) src) ih
    have lifted := sim_tick a (machine p) src (run p src ticks c)
    have last := congrArg (liftConfig (simState a.states)) (run_add p src ticks 1 c).symm
    exact advance.trans (lifted.trans last)

def combined (source decider : TapeMachine.Program) (neg : Bool) : TapeMachine.Program :=
  sequence (MarkedWriter.initializer source neg) (machine decider)

def encodedWord (source : TapeMachine.Program) (neg : Bool) (src : TapeMachine.Word) : TapeMachine.Word :=
  Encoding.encodeFormula (targetSentence source neg src)

theorem combined_entry (source p : TapeMachine.Program) (neg : Bool) (src : TapeMachine.Word) :
    let a := MarkedWriter.initializer source neg
    let w := encodedWord source neg src
    let start := MarkedWriter.prepTime source src.length
    TapeMachine.after (combined source p neg) src start = liftConfig (simState a.states)
      (snapshot p w (TapeMachine.initial p) (src.length+1) start (highWater p w 0)) := by
  let a := MarkedWriter.initializer source neg
  let w := encodedWord source neg src
  let start := MarkedWriter.prepTime source src.length
  have prepared : TapeMachine.after a src start =
      MarkedWriter.snap (.inr true) (src.length+1) (2*workBase w.length) start
        (marked 0 (workBase w.length) (image (bits w))) := MarkedWriter.prepared source neg src
  have clock : (TapeMachine.after a src start).clock=start := congrArg TapeMachine.Config.clock prepared
  have enter := writer_prefix a (machine p) src start clock
  rw [prepared] at enter
  have mem : splitMemory w (fun _ => none)=image (bits w) := initial_image w
  let ctl : Sum (Fin (a.states+capacity p.states)) Bool := .inl (simState a.states (machine p).start)
  change TapeMachine.after (combined source p neg) src start =
    atCell ctl (src.length+1) (2*workBase w.length) start (2*workBase w.length+1)
      (marked 0 (workBase w.length) (splitMemory w (fun _ => none)))
  rw [mem]
  exact enter

theorem combined_run (source p : TapeMachine.Program) (neg : Bool) (src : TapeMachine.Word) (t : Nat) :
    let a := MarkedWriter.initializer source neg
    let w := encodedWord source neg src
    let start := MarkedWriter.prepTime source src.length
    let total := start+elapsed p w t
    TapeMachine.after (combined source p neg) src total =
      liftConfig (simState a.states) (snapshot p w (TapeMachine.after p w t) (src.length+1) total (highWater p w t)) := by
  let a := MarkedWriter.initializer source neg
  let w := encodedWord source neg src
  let start := MarkedWriter.prepTime source src.length
  have path := run_correct p w src (src.length+1) start t (Nat.le_refl _)
  have whole := suffix a p src start (elapsed p w t)
    (snapshot p w (TapeMachine.initial p) (src.length+1) start (highWater p w 0)) (combined_entry source p neg src)
  exact whole.trans (congrArg (liftConfig (simState a.states)) path)

theorem combined_halts (source p : TapeMachine.Program) (neg : Bool) (src : TapeMachine.Word)
    (ans : Bool) (t s : Nat) (h : TapeMachine.Halts p (encodedWord source neg src) ans t s) :
    let w := encodedWord source neg src
    let start := MarkedWriter.prepTime source src.length
    ∃ time space, TapeMachine.Halts (combined source p neg) src ans time space ∧
      time ≤ start+t*(4*(workBase w.length+s)+45) ∧ space ≤ 2*(workBase w.length+s) := by
  let w := encodedWord source neg src
  let a := MarkedWriter.initializer source neg
  let start := MarkedWriter.prepTime source src.length
  let total := start+elapsed p w t
  let pk := highWater p w t
  have hc : (TapeMachine.after p w t).control=.inr ans := h.1
  have hs : (TapeMachine.after p w t).peak=s := h.2.2
  have space (i : Nat) (hi : i ≤ t) : (TapeMachine.after p w i).workPos+1 ≤ s := by
    rw [←hs]
    exact TapeMachine.head_below_peak p w t i hi
  refine ⟨total,pk,?_,Nat.add_le_add_left (elapsed_bound p w t s space) start,peak_bound p w t s space⟩
  have path := combined_run source p neg src t
  change TapeMachine.after (combined source p neg) src total =
    liftConfig (simState a.states) (snapshot p w (TapeMachine.after p w t) (src.length+1) total pk) at path
  unfold TapeMachine.Halts
  rw [path]
  refine ⟨?_,rfl,rfl⟩
  change ((TapeMachine.after p w t).control.map
    (fun q => packReg (ready q (decide ((TapeMachine.after p w t).inputPos=0)))) id).map (simState a.states) id = .inr ans
  simp [hc]
/-- A decider guarantee at the exact padded length gives a time bound for a
single machine starting on the source word, including writing and simulation. -/
theorem bounded_reduction (source p : TapeMachine.Program) (neg : Bool) (src : TapeMachine.Word)
    (T : Nat) (correct : TapeMachine.CorrectOnSentences p)
    (fast : ∀ A : Original.Syntax 0, (Encoding.encodeFormula A).length =
      Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.outputLength source src.length →
      ∃ ans t s, TapeMachine.Halts p (Encoding.encodeFormula A) ans t s ∧ t ≤ T) :
    let N := Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.outputLength source src.length
    ∃ ans time space, TapeMachine.Halts (combined source p neg) src ans time space ∧
      (ans=true ↔ Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.sourceAnswer source src neg) ∧
      time ≤ MarkedWriter.prepTime source src.length+T*(4*(workBase N+(T+1))+45) ∧
      space ≤ 2*(workBase N+(T+1)) := by
  let A := targetSentence source neg src
  let w := encodedWord source neg src
  obtain ⟨ans,t,s,out,ht⟩ := fast A (exact_length source neg src)
  have hn := exact_length source neg src
  change w.length=_ at hn
  have hs : s ≤ T+1 := by
    have bound := (TapeMachine.after_within p w t).2.2
    have timeEq : (TapeMachine.after p w t).clock=t := out.2.1
    have spaceEq : (TapeMachine.after p w t).peak=s := out.2.2
    omega
  obtain ⟨time,space,h,bt,bs⟩ := combined_halts source p neg src ans t s out
  change time ≤ MarkedWriter.prepTime source src.length+t*(4*(workBase w.length+s)+45) at bt
  change space ≤ 2*(workBase w.length+s) at bs
  rw [hn] at bt bs
  refine ⟨ans,time,space,h,(correct.2 A ans t s out).trans
    (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.reduction_correct source src neg _),?_,?_⟩
  · exact bt.trans (Nat.add_le_add_left (Nat.mul_le_mul ht (by omega)) _)
  · omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun
