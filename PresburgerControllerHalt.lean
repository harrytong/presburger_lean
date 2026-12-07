module

public import PresburgerPhysicalController

/-! Complete halt cycles of the physical controller, including travel from the
decoded symbol back to the marked work cell. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.HaltCycle

/-- Logical marker slots traversed by the physical decoder. -/
def stride : TapeMachine.InputSymbol → Nat
  | .leftEnd => 0
  | .rightEnd => 1
  | .token _ => 4

theorem reader_position (src w : TapeMachine.Word) (work : Memory) (i j pos time peak : Nat)
    (fit : i ≤ w.length+1) (hp : pos ≤ src.length+1) (room : 2*(workBase w.length+j)+1 ≤ peak) :
    let a := MarkerMove.anchor i
    let m := marked a (workBase w.length+j) (splitMemory w work)
    let entry := entryState (decide (i=0))
    let sym := TapeMachine.scanInput w i
    ∃ q : Fin 66, decoded q = some sym ∧
      execute entry symbolCode src (symbolTicks sym) (atCell (.inl entry) pos (2*a) time peak m) =
        atCell (.inl q) pos (2*(a+stride sym)) (time+symbolTicks sym) peak m := by
  dsimp only
  cases i with
  | zero =>
    refine ⟨65,?_⟩
    apply left_end src _ pos time peak hp
    omega
  | succ r =>
    obtain ⟨pre,tail,he,hr⟩ := split_at w r (by omega)
    subst w
    subst r
    cases tail with
    | nil =>
      have hs : TapeMachine.scanInput pre (pre.length+1) = .rightEnd := by
        simpa only [List.append_nil] using scan_suffix pre []
      simp only [List.append_nil] at room ⊢
      rw [hs]
      refine ⟨boundaryState 0,?_⟩
      apply delimiter src pre work j pos time peak hp
      unfold workBase at room
      omega
    | cons t tail =>
      have hs : TapeMachine.scanInput (pre++t::tail) (pre.length+1) = .token t := scan_suffix pre (t::tail)
      rw [hs]
      obtain ⟨q,hq,run⟩ := token src pre tail t work j pos time peak hp (by
        simp only [workBase,List.length_append,List.length_cons] at room
        omega)
      exact ⟨q,hq,run⟩

theorem fetch_position (p : TapeMachine.Program) (w src : TapeMachine.Word) (q : Fin p.states)
    (work : Memory) (i j pos time peak : Nat) (fit : i ≤ w.length+1) (hp : pos ≤ src.length+1)
    (room : 2*(workBase w.length+j)+1 ≤ peak) :
    let a := MarkerMove.anchor i
    let b := workBase w.length+j
    let l := decide (i=0)
    let mem := marked a b (splitMemory w work)
    let sym := TapeMachine.scanInput w i
    let ticks := 2+2*(b-a)+1+symbolTicks sym
    ∃ s : Fin 66, decoded s = some sym ∧
      selected p (reading (seeking q l (work j) 2) s) = p.transition q sym (work j) ∧
      run p src ticks (frame (ready q l) pos (2*b) time peak mem) =
        frame (reading (seeking q l (work j) 2) s) pos (2*(a+stride sym)) (time+ticks) (max peak (2*b+2)) mem := by
  let a := MarkerMove.anchor i
  let b := workBase w.length+j
  let l := decide (i=0)
  let r := seeking q l (work j) 2
  let ι := fun s => packReg (reading r s)
  let mem := marked a b (splitMemory w work)
  let sym := TapeMachine.scanInput w i
  let pk := max peak (2*b+2)
  have space : 2*b+2 ≤ pk := le_max_right _ _
  let t := 2+2*(b-a)+1
  have first := acquire p src w q work i j pos time peak fit hp room
  dsimp only at first
  let addr := 2*(a+stride sym)
  obtain ⟨s,ok,path⟩ := reader_position src w work i j pos (time+t) pk fit hp (by change 2*b+1 ≤ pk; omega)
  have embed (u : Fin 66) (v : Option Bool) (next : Fin 66) (z : Option Bool) (di dw : TapeMachine.Motion)
      (act : symbolCode u v = .move next z di dw) :
      control p (unpackReg (ι u)) v = .move (ι next) z di dw := by
    dsimp only [ι]
    rw [reg_inverse]
    exact embedded_read_move p r u next v z di dw act
  have second := live_path (entryState l) symbolCode (packReg (ready p.start true))
    (fun k v => control p (unpackReg k) v) ι src embed (symbolTicks sym)
    (atCell (.inl (entryState l)) pos (2*a) (time+t) pk mem)
    (atCell (.inl s) pos addr (time+t+symbolTicks sym) pk mem) ⟨s,rfl⟩ path
  refine ⟨s,ok,selected_correct p w (reading r s) i ok,?_⟩
  change run p src (t+symbolTicks sym) (frame (ready q l) pos (2*b) time peak mem) = _
  rw [run_add p src t (symbolTicks sym),first]
  change run p src (symbolTicks sym)
    (frame (reading r (entryState l)) pos (2*a) (time+t) pk mem) =
    frame (reading r s) pos addr (time+(t+symbolTicks sym)) pk mem
  change run p src (symbolTicks sym)
    (frame (reading r (entryState l)) pos (2*a) (time+t) pk mem) =
    frame (reading r s) pos addr ((time+t)+symbolTicks sym) pk mem at second
  exact second.trans (congrArg (fun ct => frame (reading r s) pos addr ct pk mem)
    (Nat.add_assoc time t (symbolTicks sym)))

theorem reader_fits (w : TapeMachine.Word) (i j : Nat) (fit : i ≤ w.length+1) :
    MarkerMove.anchor i + stride (TapeMachine.scanInput w i) ≤ workBase w.length+j := by
  have ends := scan_ends w i fit
  cases hs : TapeMachine.scanInput w i with
  | leftEnd => simp only [MarkerMove.anchor,workBase,stride]; omega
  | rightEnd => simp only [MarkerMove.anchor,workBase,stride]; omega
  | token t =>
    have hl : i ≠ 0 := by
      intro h
      have clash := hs.symm.trans (ends.1.mpr h)
      cases clash
    have hr : i ≠ w.length+1 := by
      intro h
      have clash := hs.symm.trans (ends.2.mpr h)
      cases clash
    simp only [MarkerMove.anchor,workBase,stride]
    omega

def phaseReg {n : Nat} (r : Reg n) (pc : Fin 16) : Reg n := {r with pc := pc}

theorem return_rule (p : TapeMachine.Program) (r : Reg p.states) (cell : Option Bool) :
    control p (phaseReg r 10) cell =
      (if cell=some true then
         match selected p r with
         | .halt ans => .halt ans
         | .move .. => go (phaseReg r 12) cell .right
       else go (phaseReg r 11) cell .right) := rfl

/-- Traverse the even marker slots. Odd payloads can have any value. -/
theorem return_sweep (p : TapeMachine.Program) (src : TapeMachine.Word) (r : Reg p.states)
    (m : Memory) (a b pos peak d x time : Nat) (hp : pos ≤ src.length+1)
    (room : 2*b+1 ≤ peak) (dest : x+d=b) :
    run p src (2*d) (frame (phaseReg r 10) pos (2*x) time peak (marked a b m)) =
      frame (phaseReg r 10) pos (2*b) (time+2*d) peak (marked a b m) := by
  let mem := marked a b m
  induction d generalizing x time with
  | zero =>
    have h : x=b := by omega
    simp only [h,Nat.mul_zero,Nat.add_zero,run,execute]
  | succ d ih =>
    have miss := before_work a b x m (by omega)
    have first := advance p src (phaseReg r 10) (phaseReg r 11) pos (2*x) (2*x+1) time peak mem
      .right (by rw [return_rule,ite_eq_right (show mem (2*x) ≠ some true from miss)]) rfl hp (by omega)
    have second := advance p src (phaseReg r 11) (phaseReg r 10) pos (2*x+1) (2*(x+1)) (time+1) peak mem
      .right rfl (by change 2*x+1+1=2*(x+1); omega) hp (by omega)
    have pair : run p src 2 (frame (phaseReg r 10) pos (2*x) time peak mem) =
        frame (phaseReg r 10) pos (2*(x+1)) (time+2) peak mem := by
      rw [run_two,first,second]
    have rest := ih (x := x+1) (time := time+2) (by omega)
    rw [show 2*(d+1)=2+2*d by omega,run_add p src 2 (2*d)]
    change run p src (2*d) (run p src 2 (frame (phaseReg r 10) pos (2*x) time peak mem)) = _
    rw [pair]
    exact rest.trans (congrArg (fun ct => frame (phaseReg r 10) pos (2*b) ct peak mem)
      (Nat.add_assoc time 2 (2*d)))

theorem join_run (p : TapeMachine.Program) (src : TapeMachine.Word) (s t : Nat)
    {c d e : TapeMachine.Config (capacity p.states)} (first : run p src s c=d)
    (second : run p src t d=e) : run p src (s+t) c=e := by
  rw [run_add,first,second]

theorem halt_at_marker (p : TapeMachine.Program) (src : TapeMachine.Word) (r : Reg p.states)
    (m : Memory) (a b pos time peak : Nat) (ans : Bool) (sep : a<b)
    (act : selected p r = .halt ans) :
    run p src 1 (frame (phaseReg r 10) pos (2*b) time peak (marked a b m)) =
      atCell (.inr ans) pos (2*b) (time+1) peak (marked a b m) := by
  let mem := marked a b m
  have hit : mem (2*b) = some true := by
    unfold mem
    rw [marker_cell]
    simp [flag,show b ≠ a by omega]
  change TapeMachine.perform src (frame (phaseReg r 10) pos (2*b) time peak mem)
    ((machine p).transition (packReg (phaseReg r 10)) (TapeMachine.scanInput src pos) (mem (2*b))) = _
  rw [dispatch,return_rule,ite_eq_left hit,act]; rfl

theorem halt_after_dispatch (p : TapeMachine.Program) (src : TapeMachine.Word) (r : Reg p.states)
    (s : Fin 66) (sym : TapeMachine.InputSymbol) (m : Memory) (a b x pos time peak : Nat)
    (ans : Bool) (ok : decoded s = some sym) (act : p.transition r.state sym r.saved = .halt ans)
    (hp : pos ≤ src.length+1) (sep : a<b) (fit : x≤b) (room : 2*b+1≤peak) :
    run p src (1+2*(b-x)+1) (frame (reading r s) pos (2*x) time peak (marked a b m)) =
      atCell (.inr ans) pos (2*b) (time+(1+2*(b-x)+1)) peak (marked a b m) := by
  let mem := marked a b m
  let reg := reading r s
  have enter : run p src 1 (frame reg pos (2*x) time peak mem) =
      frame (phaseReg reg 10) pos (2*x) (time+1) peak mem := by
    change TapeMachine.tick (machine p) src (frame reg pos (2*x) time peak mem) = _
    apply advance p src reg (phaseReg reg 10) pos (2*x) (2*x) time peak mem .stay
    · change control p (reading r s) _ = _
      simp only [reader_dispatch,ok,act,phaseReg,reg]
    · rfl
    · exact hp
    · omega
  have route : selected p reg = .halt ans := by
    change (match decoded s with
      | some sym => p.transition r.state sym r.saved
      | none => TapeMachine.Action.halt false) = _
    rw [ok]
    exact act
  have travel := return_sweep p src reg m a b pos peak (b-x) x (time+1) hp room (by omega)
  have stop := halt_at_marker p src reg m a b pos (time+1+2*(b-x)) peak ans sep route
  have path := join_run p src (1+2*(b-x)) 1 (join_run p src 1 (2*(b-x)) enter travel) stop
  have clock : time+1+2*(b-x)+1 = time+(1+2*(b-x)+1) := by omega
  rw [clock] at path
  exact path

def haltCost (a b : Nat) (sym : TapeMachine.InputSymbol) : Nat :=
  4*(b-a) + (match sym with | .leftEnd => 6 | _ => 5)

theorem cost_sum (a b : Nat) (sym : TapeMachine.InputSymbol) (fit : a+stride sym ≤ b) :
    (2+2*(b-a)+1+symbolTicks sym)+(1+2*(b-(a+stride sym))+1)=haltCost a b sym := by
  cases sym <;> simp only [stride,haltCost,symbolTicks] at * <;> omega

/-- From a ready physical configuration, either selected halt verdict is returned
at the work marker with the original tape and the exact physical clock and peak. -/
theorem halt_cycle (p : TapeMachine.Program) (w src : TapeMachine.Word) (q : Fin p.states)
    (work : Memory) (i j pos time peak : Nat) (ans : Bool) (fit : i ≤ w.length+1)
    (hp : pos ≤ src.length+1) (room : 2*(workBase w.length+j)+1 ≤ peak)
    (act : p.transition q (TapeMachine.scanInput w i) (work j) = .halt ans) :
    let a := MarkerMove.anchor i
    let b := workBase w.length+j
    let mem := marked a b (splitMemory w work)
    let ticks := haltCost a b (TapeMachine.scanInput w i)
    run p src ticks (frame (ready q (decide (i=0))) pos (2*b) time peak mem) =
      atCell (.inr ans) pos (2*b) (time+ticks) (max peak (2*b+2)) mem := by
  let a := MarkerMove.anchor i
  let b := workBase w.length+j
  let l := decide (i=0)
  let sym := TapeMachine.scanInput w i
  let x := a+stride sym
  let m := splitMemory w work
  let mem := marked a b m
  let r := seeking q l (work j) 2
  let pre := 2+2*(b-a)+1+symbolTicks sym
  let tail := 1+2*(b-x)+1
  let pk := max peak (2*b+2)
  have sep : a<b := by dsimp only [a,b,MarkerMove.anchor,workBase]; omega
  have endFit : x≤b := reader_fits w i j fit
  have space : 2*b+2 ≤ pk := le_max_right _ _
  obtain ⟨s,hs,_,first⟩ := fetch_position p w src q work i j pos time peak fit hp room
  change run p src pre (frame (ready q l) pos (2*b) time peak mem) =
    frame (reading r s) pos (2*x) (time+pre) pk mem at first
  have last := halt_after_dispatch p src r s sym m a b x pos (time+pre) pk ans hs act hp sep endFit (by omega)
  have path := join_run p src pre tail first last
  have count : pre+tail=haltCost a b sym := cost_sum a b sym endFit
  change run p src (pre+tail) (frame (ready q l) pos (2*b) time peak mem) =
    atCell (.inr ans) pos (2*b) ((time+pre)+tail) pk mem at path
  rw [Nat.add_assoc time pre tail,count] at path
  exact path

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.HaltCycle
