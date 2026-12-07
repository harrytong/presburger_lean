module

public import PresburgerUniversalActionExecute

/-! Reclaim the rank counter and return to the work marker of the executor.
The counter guard is at an even address in unused space beyond the marked work
head. Once the guard has been erased, odd payloads are crossed without testing
them. Only even marker cells are tested on the return. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn

def travelRun (p : TapeMachine.Program) (src : TapeMachine.Word) :
    Nat → TapeMachine.Config p.states → TapeMachine.Config p.states
  | 0,c => c
  | t+1,c => travelRun p src t (TapeMachine.tick p src c)

theorem travel_add (p : TapeMachine.Program) (src : TapeMachine.Word) (u v : Nat)
    (c : TapeMachine.Config p.states) :
    travelRun p src (u+v) c = travelRun p src v (travelRun p src u c) := by
  induction u generalizing c with
  | zero => simp only [Nat.zero_add,travelRun]
  | succ u ih => simpa only [Nat.succ_add,travelRun] using ih (TapeMachine.tick p src c)

theorem travel_one (p : TapeMachine.Program) (src : TapeMachine.Word)
    (c : TapeMachine.Config p.states) : travelRun p src 1 c = TapeMachine.tick p src c := rfl

theorem travel_two (p : TapeMachine.Program) (src : TapeMachine.Word)
    (c : TapeMachine.Config p.states) :
    travelRun p src 2 c = TapeMachine.tick p src (TapeMachine.tick p src c) := rfl

private theorem join_travel (p : TapeMachine.Program) (src : TapeMachine.Word) (u v : Nat)
    {a b c : TapeMachine.Config p.states} (first : travelRun p src u a = b)
    (second : travelRun p src v b = c) : travelRun p src (u+v) a = c :=
  (travel_add p src u v a).trans ((congrArg (travelRun p src v) first).trans second)

def cleanCode (q : Fin 3) (v : Option Bool) : TapeMachine.Action 3 :=
  match q.val with
  | 0 => .move (if v=some false then 1 else 0) none .stay .left
  | 1 => .move 2 v .stay .left
  | _ => if v=some true then .halt true else .move 1 v .stay .left

def cleaner : TapeMachine.Program := device (0 : Fin 3) cleanCode

def paint (m : Memory) (g : Nat) : Nat → Memory
  | 0 => store m g (some false)
  | r+1 => store (paint m g r) (g+1+r) (some true)

theorem paint_eq (m : Memory) (g r : Nat) :
    paint m g r = RankWriter.marks (store m g (some false)) (g+1) r := by
  induction r with
  | zero => exact (RankWriter.marks_zero _ _).symm
  | succ r ih =>
    change store (paint m g r) (g+1+r) (some true) = _
    rw [ih,RankWriter.marks_succ]

theorem frontier (m : Memory) (g r : Nat) : paint m g r (g+1+r)=m (g+1+r) := by
  rw [paint_eq]
  simp only [RankWriter.marks,ite_eq_right (show ¬(g+1≤g+1+r ∧ g+1+r<g+1+r) by omega),
    store,ite_eq_right (show g+1+r≠g by omega)]

theorem result_eq (m : Memory) (g r : Nat) (blank : m (g+1+r)=none) :
    RankWriter.resultTape m g r = paint m g r := by
  have cell := (frontier m g r).trans blank
  unfold RankWriter.resultTape
  rw [←paint_eq,←cell]
  exact keep_cell _ _

theorem undo (m : Memory) (x : Nat) (v : Option Bool) :
    store (store m x v) x (m x) = m := by
  funext j
  by_cases eq : j=x
  · subst j; simp [store]
  · simp [store,eq]

/-- An exact single tick while moving left from a positive physical address. -/
theorem left_tick (src : TapeMachine.Word) (q u : Fin 3) (m m' : Memory)
    (pos x tm pk : Nat) (v : Option Bool)
    (act : cleanCode q (m (x+1))=.move u v .stay .left)
    (memory : store m (x+1) v=m') (fit : pos ≤ src.length+1) (room : x+1≤pk) :
    TapeMachine.tick cleaner src (atCell (.inl q) pos (x+1) tm pk m) =
      atCell (.inl u) pos x (tm+1) pk m' := by
  change TapeMachine.perform src (atCell (.inl q) pos (x+1) tm pk m) (cleanCode q (m (x+1))) = _
  rw [act]
  change atCell (.inl u) (min pos (src.length+1)) x (tm+1) (max pk (x+1)) (store m (x+1) v) = _
  rw [min_eq_left fit,max_eq_left room,memory]

theorem erase_marks (src : TapeMachine.Word) (m : Memory) (g pos pk r tm : Nat)
    (blank : ∀ x, g≤x → m x=none) (fit : pos ≤ src.length+1) (room : g+r+1≤pk) :
    travelRun cleaner src r (atCell (.inl (0 : Fin 3)) pos (g+r) tm pk (paint m g r)) =
      atCell (.inl (0 : Fin 3)) pos g (tm+r) pk (paint m g 0) := by
  induction r generalizing tm with
  | zero => rfl
  | succ r ih =>
    let x := g+r
    have addr : g+1+r=x+1 := by dsimp only [x]; omega
    have old : paint m g r (x+1)=none := by rw [←addr,frontier]; exact blank _ (by omega)
    have visible : paint m g (r+1) (x+1)=some true := by
      simp only [paint,addr,store,ite_true]
    have restore : store (paint m g (r+1)) (x+1) none=paint m g r := by
      change store (store (paint m g r) (g+1+r) (some true)) (x+1) none=_
      rw [addr,←old]
      exact undo _ _ _
    have step := left_tick src 0 0 (paint m g (r+1)) (paint m g r)
      pos x tm pk none (by simpa only [visible] using (show cleanCode 0 (some true) = .move 0 none .stay .left from rfl)) restore fit (by dsimp only [x]; omega)
    have rest := ih (tm+1) (by omega)
    have path := (congrArg (travelRun cleaner src r) step).trans rest
    exact path.trans (congrArg (fun ct => atCell (.inl (0 : Fin 3)) pos g ct pk (paint m g 0))
      (show tm+1+r=tm+(r+1) by omega))

theorem sweep (src : TapeMachine.Word) (payload : Memory) (a b pos pk d tm : Nat)
    (sep : a<b) (fit : pos ≤ src.length+1) (room : 2*(b+d)+1≤pk) :
    let m := marked a b payload
    travelRun cleaner src (2*d+1) (atCell (.inl (2 : Fin 3)) pos (2*(b+d)) tm pk m) =
      atCell (.inr true) pos (2*b) (tm+(2*d+1)) pk m := by
  let m := marked a b payload
  induction d generalizing tm with
  | zero =>
    have hit : m (2*b)=some true := by
      change marked a b payload (2*b)=some true
      rw [marker_cell]; simp [flag,show b≠a by omega]
    change TapeMachine.perform src (atCell (.inl (2 : Fin 3)) pos (2*b) tm pk m)
      (cleanCode 2 (m (2*b))) = _
    exact congrArg (fun v => TapeMachine.perform src (atCell (.inl (2 : Fin 3)) pos (2*b) tm pk m)
      (cleanCode 2 v)) hit
  | succ d ih =>
    let x := 2*(b+d)
    have addr : 2*(b+(d+1))=x+1+1 := by dsimp only [x]; omega
    have miss : m (x+1+1)≠some true := by
      rw [←addr]
      exact before_work a b (b+(d+1)) payload (by omega)
    have s1 := left_tick src 2 1 m m pos (x+1) tm pk (m (x+1+1))
      (by change (if m (x+1+1)=some true then TapeMachine.Action.halt true else .move (1 : Fin 3) (m (x+1+1)) .stay .left) = _; rw [ite_eq_right miss])
      (keep_cell _ _) fit (by omega)
    have s2 := left_tick src 1 2 m m pos x (tm+1) pk (m (x+1))
      rfl (keep_cell _ _) fit (by omega)
    have rest := ih (tm+1+1) (by dsimp only [x] at addr; omega)
    dsimp only at rest ⊢
    have pair := (congrArg (TapeMachine.tick cleaner src) s1).trans s2
    have path := join_travel cleaner src 2 (2*d+1) pair rest
    rw [addr,show 2*(d+1)+1=2+(2*d+1) by omega]
    exact path.trans (congrArg (fun ct => atCell (n:=3) (.inr true) pos (2*b) ct pk m)
      (show tm+1+1+(2*d+1) = tm+(2+(2*d+1)) by omega))

def returnCost (r gap : Nat) := r+2*gap+2

/-- The guard is one or more marker slots beyond the work marker. -/
theorem clean_return (src : TapeMachine.Word) (payload : Memory) (a b d r pos tm pk : Nat)
    (sep : a<b) (fit : pos ≤ src.length+1)
    (blank : ∀ x, 2*(b+d+1)≤x → marked a b payload x=none)
    (room : 2*(b+d+1)+1+r+1≤pk) :
    let g := 2*(b+d+1)
    let m := marked a b payload
    travelRun cleaner src (returnCost r (d+1))
      (atCell (.inl (0 : Fin 3)) pos (g+1+r) tm pk (RankWriter.resultTape m g r)) =
      atCell (.inr true) pos (2*b) (tm+returnCost r (d+1)) pk m := by
  let g := 2*(b+d+1)
  let m := marked a b payload
  let x := 2*(b+d)
  have geom : g=x+1+1 := by dsimp only [g,x]; omega
  have endAddr : g+1+r=g+r+1 := by omega
  have blankEnd : m (g+1+r)=none := blank _ (by omega)
  have cleanEnd : paint m g r (g+r+1)=none := by rw [←endAddr,frontier]; exact blankEnd
  have first := left_tick src 0 0 (paint m g r) (paint m g r) pos (g+r) tm pk none
    (by simpa only [cleanEnd] using (show cleanCode 0 (none) = .move 0 none .stay .left from rfl)) (by rw [←cleanEnd]; exact keep_cell _ _) fit (by dsimp only [g]; omega)
  have er := erase_marks src m g pos pk r (tm+1) blank fit (by dsimp only [g]; omega)
  have guardVal : paint m g 0 (x+1+1)=some false := by
    change store m g (some false) (x+1+1)=some false
    rw [←geom]; simp [store]
  have eraseGuard : store (paint m g 0) (x+1+1) none=m := by
    rw [←geom,←show m g=none from blank _ (Nat.le_refl _)]
    exact undo _ _ _
  have guardStep := left_tick src 0 1 (paint m g 0) m pos (x+1) (tm+1+r) pk none
    (by simpa only [guardVal] using (show cleanCode 0 (some false) = .move 1 none .stay .left from rfl)) eraseGuard fit (by dsimp only [g] at geom; omega)
  have cross := left_tick src 1 2 m m pos x (tm+1+r+1) pk (m (x+1))
    rfl (keep_cell _ _) fit (by dsimp only [g] at geom; omega)
  have search := sweep src payload a b pos pk d (tm+1+r+1+1) sep fit (by dsimp only [g] at geom; omega)
  dsimp only at search
  change travelRun cleaner src (returnCost r (d+1)) (atCell (.inl (0 : Fin 3)) pos (g+1+r) tm pk
    (RankWriter.resultTape m g r)) = _
  rw [result_eq m g r blankEnd,endAddr]
  have costEq : returnCost r (d+1) = 1+(r+(2+(2*d+1))) := by unfold returnCost; omega
  conv_lhs => rw [costEq]
  have guardAt : TapeMachine.tick cleaner src (atCell (.inl (0 : Fin 3)) pos g (tm+1+r) pk (paint m g 0)) =
      atCell (.inl (1 : Fin 3)) pos (x+1) (tm+1+r+1) pk m := by
    exact (congrArg (fun head => TapeMachine.tick cleaner src
      (atCell (.inl (0 : Fin 3)) pos head (tm+1+r) pk (paint m g 0))) geom).trans guardStep
  let guardConfig := atCell (.inl (0 : Fin 3)) pos g (tm+1+r) pk (paint m g 0)
  have pair := (travel_two cleaner src guardConfig).trans
    ((congrArg (TapeMachine.tick cleaner src) guardAt).trans cross)
  have swept := join_travel cleaner src 2 (2*d+1) pair search
  have erased := join_travel cleaner src r (2+(2*d+1)) er swept
  let endConfig := atCell (.inl (0 : Fin 3)) pos (g+r+1) tm pk (paint m g r)
  have startRun := (travel_one cleaner src endConfig).trans first
  have path := join_travel cleaner src 1 (r+(2+(2*d+1))) startRun erased
  exact path.trans (congrArg (fun ct => atCell (n:=3) (.inr true) pos (2*b) ct pk m)
    (show tm+1+r+1+1+(2*d+1) = tm+returnCost r (d+1) by omega))

/-- An upper bound on the used logical work cells supplies a blank scratch
suffix on the physical marked tape. -/
theorem blank_suffix (w : TapeMachine.Word) (work : Memory) (a j S : Nat)
    (anchorFit : a<workBase w.length) (workFit : j<S)
    (unused : ∀ z, S≤z → work z=none) (x : Nat) (hx : 2*(workBase w.length+S)≤x) :
    marked a (workBase w.length+j) (splitMemory w work) x=none := by
  let k := x/2
  have bound : workBase w.length+S≤k := by dsimp only [k]; omega
  by_cases even : x%2=0
  · have eqn : x=2*k := by dsimp only [k]; omega
    rw [eqn,marker_cell]
    simp only [flag,ite_eq_right (show k≠a by omega),ite_eq_right (show k≠workBase w.length+j by omega)]
  · have eqn : x=2*k+1 := by dsimp only [k]; omega
    rw [eqn,payload_cell]
    change joinTape (workBase w.length) (image (bits w)) work k=none
    rw [joinTape,ite_eq_right (show ¬k<workBase w.length by omega)]
    exact unused _ (by omega)

theorem stopped_run (p : TapeMachine.Program) (src : TapeMachine.Word) (t : Nat)
    (b : Bool) (pos x tm pk : Nat) (m : Memory) :
    travelRun p src t (atCell (n:=p.states) (.inr b) pos x tm pk m) =
      atCell (.inr b) pos x tm pk m := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- Embedding a service that runs to its first halt spends that final tick
entering the next program with the same heads, memory, peak and clock. -/
theorem prefix_run (p k : TapeMachine.Program) (src : TapeMachine.Word)
    (t : Nat) (c : TapeMachine.Config p.states) (fit : c.inputPos ≤ src.length+1)
    (room : c.workPos+1≤c.peak) (clock : (travelRun p src t c).clock=c.clock+t) :
    travelRun (sequence p k) src t (writerConfig p k c) =
      writerConfig p k (travelRun p src t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rcases c with ⟨ctl,pos,x,m,tm,pk⟩
    cases ctl with
    | inr b =>
      change (travelRun p src (t+1) (atCell (.inr b) pos x tm pk m)).clock=tm+(t+1) at clock
      rw [stopped_run] at clock
      change tm=tm+(t+1) at clock
      omega
    | inl q =>
      let c := atCell (.inl q) pos x tm pk m
      let u := TapeMachine.tick p src c
      have safe : u.inputPos ≤ src.length+1 ∧ u.workPos+1≤u.peak ∧ u.clock=tm+1 := by
        let act := p.transition q (TapeMachine.scanInput src pos) (m x)
        change (TapeMachine.perform src c act).inputPos ≤ src.length+1 ∧
          (TapeMachine.perform src c act).workPos+1≤(TapeMachine.perform src c act).peak ∧
          (TapeMachine.perform src c act).clock=tm+1
        cases act with
        | halt b => exact ⟨fit,room,rfl⟩
        | move r v di dw => exact ⟨min_le_right _ _,le_max_right _ _,rfl⟩
      have later : (travelRun p src t u).clock=u.clock+t := by
        change (travelRun p src t u).clock=tm+(t+1) at clock
        rw [clock,safe.2.2]; omega
      have first := writer_tick p k src q pos x tm pk m fit room
      exact (congrArg (travelRun (sequence p k) src t) first).trans (ih u safe.1 safe.2.1 later)

theorem suffix_run (p k : TapeMachine.Program) (src : TapeMachine.Word) (t : Nat)
    (c : TapeMachine.Config k.states) :
    travelRun (sequence p k) src t (liftConfig (simState p.states) c) =
      liftConfig (simState p.states) (travelRun k src t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    change travelRun (sequence p k) src t (TapeMachine.tick (sequence p k) src _) = _
    rw [sim_tick]
    exact ih _

/-- Changing a program's designated start has no effect on a tick from an
already supplied configuration. Keep the transition table abstract here. -/
def withEntry (p : TapeMachine.Program) (q : Fin p.states) : TapeMachine.Program :=
  {p with start := q}

theorem entry_tick (p : TapeMachine.Program) (q : Fin p.states) (src : TapeMachine.Word)
    (c : TapeMachine.Config p.states) :
    TapeMachine.tick (withEntry p q) src c = TapeMachine.tick p src c := by
  rcases c with ⟨ctl, pos, x, m, tm, pk⟩
  cases ctl <;> rfl

theorem entry_run (p : TapeMachine.Program) (q : Fin p.states) (src : TapeMachine.Word)
    (t : Nat) (c : TapeMachine.Config p.states) :
    travelRun (withEntry p q) src t c = travelRun p src t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simpa only [travelRun,entry_tick] using ih (TapeMachine.tick p src c)

def executor (l : Bool) : TapeMachine.Program := withEntry program (frontState l 0)

def pipeline (l : Bool) := sequence scanner (sequence cleaner (executor l))

def installed (c : TapeMachine.Config program.states) :=
  liftConfig (simState scanner.states) (liftConfig (simState cleaner.states) c)

theorem scan_agrees (src : TapeMachine.Word) (t : Nat) (c : TapeMachine.Config 8) :
    travelRun scanner src t c = walkRun src t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => exact ih _

theorem executor_agrees (l : Bool) (src : TapeMachine.Word) (t : Nat) (c : TapeMachine.Config program.states) :
    travelRun (executor l) src t c = steps src t c := by
  refine (entry_run program (frontState l 0) src t c).trans ?_
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simpa only [travelRun,steps] using ih (TapeMachine.tick program src c)

/-- Start a program at specified physical head positions and clock. -/
def beginAt (p : TapeMachine.Program) (pos x tm pk : Nat) (m : Memory) : TapeMachine.Config p.states :=
  atCell (.inl p.start) pos x tm pk m

/-- Compose one timed halt with any suffix. The program parameters stay
abstract while Lean checks the two control-state embeddings. -/
theorem timed_handoff (p k : TapeMachine.Program) (src : TapeMachine.Word)
    (pos x tm pk pos' x' pk' ticks extra : Nat) (m m' : Memory) (b : Bool)
    (fit : pos ≤ src.length+1) (room : x+1≤pk)
    (halted : travelRun p src ticks (beginAt p pos x tm pk m) =
      atCell (.inr b) pos' x' (tm+ticks) pk' m') :
    travelRun (sequence p k) src (ticks+extra) (beginAt (sequence p k) pos x tm pk m) =
      liftConfig (simState p.states) (travelRun k src extra (beginAt k pos' x' (tm+ticks) pk' m')) := by
  let c := beginAt p pos x tm pk m
  have clk : (travelRun p src ticks c).clock=c.clock+ticks :=
    congrArg TapeMachine.Config.clock halted
  let next := beginAt k pos' x' (tm+ticks) pk' m'
  have firstRun : travelRun (sequence p k) src ticks (writerConfig p k c) =
      liftConfig (simState p.states) next :=
    (prefix_run p k src ticks c fit room clk).trans (congrArg (writerConfig p k) halted)
  exact join_travel (sequence p k) src ticks extra firstRun (suffix_run p k src extra next)

/-- Link the selected row search and the cleanup before exposing the concrete
executor's transition function. -/
theorem after_two_services (p k e : TapeMachine.Program) (src : TapeMachine.Word)
    (x tm pk pos y z u v extra : Nat) (m m' : Memory)
    (room : x+1≤pk) (fit : pos ≤ src.length+1) (room' : y+1≤pk)
    (first : travelRun p src u (beginAt p 0 x tm pk m) = atCell (.inr true) pos y (tm+u) pk m)
    (second : travelRun k src v (beginAt k pos y (tm+u) pk m) =
      atCell (.inr true) pos z ((tm+u)+v) pk m') :
    travelRun (sequence p (sequence k e)) src ((u+v)+extra)
      (beginAt (sequence p (sequence k e)) 0 x tm pk m) =
      liftConfig (simState p.states) (liftConfig (simState k.states)
        (travelRun e src extra (beginAt e pos z (tm+(u+v)) pk m'))) := by
  have h1 := timed_handoff p (sequence k e) src 0 x tm pk pos y pk u (v+extra) m m true
    (Nat.zero_le _) room first
  have h2 := timed_handoff k e src pos y (tm+u) pk pos z pk v extra m m' true fit room' second
  have path := h1.trans (congrArg (liftConfig (simState p.states)) h2)
  have durationEq := congrArg
    (fun t => travelRun (sequence p (sequence k e)) src t (beginAt (sequence p (sequence k e)) 0 x tm pk m))
    (Nat.add_assoc u v extra)
  have clockEq := congrArg (fun time => liftConfig (simState p.states) (liftConfig (simState k.states)
    (travelRun e src extra (beginAt e pos z time pk m')))) (Nat.add_assoc tm u v)
  exact durationEq.trans (path.trans clockEq)

theorem executor_start (l : Bool) (pos x tm pk : Nat) (m : Memory) :
    beginAt (executor l) pos x tm pk m = entryFrame l pos x tm pk m := rfl

/-- From a prepared counter, select the row, erase the scratch interval and
enter the verified executor at the original work marker on the selected opcode.
An arbitrary number of subsequent executor ticks is included. -/
theorem run_selected (p : TapeMachine.Program) (s : Fin p.states) (sym : TapeMachine.InputSymbol)
    (v : Option Bool) (pad : TapeMachine.Word) (payload : Memory) (a b d tm pk : Nat)
    (l : Bool) (sep : a<b) (blank : ∀ x, 2*(b+d+1)≤x → marked a b payload x=none) :
    let r := RankWriter.rowRank s sym v
    let g := 2*(b+d+1)
    let m := marked a b payload
    let tape := RankWriter.resultTape m g r
    let high := max pk (g+1+r+1)
    let w := description p ++ pad
    ∃ pre post, Dispatch.keys p.states=pre++(s,sym,v)::post ∧ pre.length=r ∧
      ∀ extra : Nat, let off := (skipped p pre).length
        let ticks := off+2+returnCost r (d+1)
        travelRun (pipeline l) w (ticks+extra)
          (atCell (.inl (pipeline l).start) 0 (g+1) tm high tape) =
          installed (steps w extra (entryFrame l (off+1) (2*b) (tm+ticks) high m)) := by
  let r := RankWriter.rowRank s sym v
  let g := 2*(b+d+1)
  let m := marked a b payload
  let tape := RankWriter.resultTape m g r
  let high := max pk (g+1+r+1)
  let w := description p ++ pad
  obtain ⟨pre,post,keys,lengthEq,scan⟩ := RankWriter.search_rank p s sym v pad m g tm pk
  let off := (skipped p pre).length
  let u := off+2
  let vtime := returnCost r (d+1)
  have first : travelRun scanner w u (beginAt scanner 0 (g+1) tm high tape) =
      atCell (.inr true) (off+1) (g+1+r) (tm+u) high tape :=
    (scan_agrees _ _ _).trans scan
  have fits : off+1≤w.length+1 := by
    apply Nat.succ_le_succ
    change (skipped p pre).length ≤ (description p ++ pad).length
    rw [layout_word p pre post (s,sym,v) keys pad,List.length_append]
    exact Nat.le_add_right _ _
  have top : g+1+r+1≤high := Nat.le_max_right _ _
  have second : travelRun cleaner w vtime (beginAt cleaner (off+1) (g+1+r) (tm+u) high tape) =
      atCell (.inr true) (off+1) (2*b) ((tm+u)+vtime) high m :=
    clean_return w payload a b d r (off+1) (tm+u) high sep fits blank top
  refine ⟨pre,post,keys,lengthEq,?_⟩
  intro extra
  have route := after_two_services scanner cleaner (executor l) w (g+1) tm high (off+1)
    (g+1+r) (2*b) u vtime extra tape m (by omega) fits top first second
  -- Keep the rewrite inside the small, explicit suffix equality.
  have endRun : travelRun (executor l) w extra (beginAt (executor l) (off+1) (2*b) (tm+(u+vtime)) high m) =
      steps w extra (entryFrame l (off+1) (2*b) (tm+(u+vtime)) high m) :=
    (executor_agrees l w extra _).trans
      (congrArg (steps w extra) (executor_start l (off+1) (2*b) (tm+(u+vtime)) high m))
  exact route.trans (congrArg installed endRun)

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn
