module

public import PresburgerUniversalInit

/-! Advance the scratch frontier by one logical slot during reclamation.
The scanner leaves the source head at the opcode and the work head on the
counter terminator. Drain the counter, install the next tag, and reuse the
zero-rank cleaner to return to the executor. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.UniversalDispatch.Sense.Frontier

def refillCode (q : Fin 4) (v : Option Bool) : TapeMachine.Action 4 :=
  match q.val with
  | 0 => if v = some false then .move 1 v .stay .right else .move 0 none .stay .left
  | 1 => .move 2 v .stay .right
  | 2 => .move 3 (some true) .stay .left
  | _ => .halt true

def refiller := device (0 : Fin 4) refillCode

theorem drain_left (src : TapeMachine.Word) (q u : Fin 4) (m m' : Memory)
    (pos x tm pk : Nat) (v : Option Bool)
    (act : refillCode q (m (x+1))=.move u v .stay .left)
    (memory : store m (x+1) v=m') (fit : pos ≤ src.length+1) (room : x+1≤pk) :
    TapeMachine.tick refiller src (atCell (.inl q) pos (x+1) tm pk m) =
      atCell (.inl u) pos x (tm+1) pk m' := by
  change TapeMachine.perform src (atCell (.inl q) pos (x+1) tm pk m) (refillCode q (m (x+1))) = _
  rw [act]
  change atCell (.inl u) (min pos (src.length+1)) x (tm+1) (max pk (x+1)) (store m (x+1) v) = _
  rw [min_eq_left fit,max_eq_left room,memory]

theorem drain_marks (src : TapeMachine.Word) (m : Memory) (g pos pk r tm : Nat)
    (blank : ∀ x, g≤x → m x=none) (fit : pos ≤ src.length+1) (room : g+r+1≤pk) :
    travelRun refiller src r (atCell (.inl (0 : Fin 4)) pos (g+r) tm pk (paint m g r)) =
      atCell (.inl (0 : Fin 4)) pos g (tm+r) pk (paint m g 0) := by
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
    have step := drain_left src 0 0 (paint m g (r+1)) (paint m g r)
      pos x tm pk none (by rw [visible]; rfl) restore fit (by dsimp only [x]; omega)
    change travelRun refiller src r (TapeMachine.tick refiller src
      (atCell (.inl (0 : Fin 4)) pos (x+1) tm pk (paint m g (r+1)))) = _
    have rest := ih (tm+1) (by omega)
    have path := (congrArg (travelRun refiller src r) step).trans rest
    exact path.trans (congrArg (fun ct => atCell (.inl (0 : Fin 4)) pos g ct pk (paint m g 0))
      (show tm+1+r=tm+(r+1) by omega))

theorem refill_right (src : TapeMachine.Word) (q u : Fin 4) (m : Memory)
    (pos x tm pk : Nat) (fit : pos ≤ src.length+1)
    (act : refillCode q (m x) = .move u (m x) .stay .right) :
    TapeMachine.tick refiller src (atCell (.inl q) pos x tm pk m) =
      atCell (.inl u) pos (x+1) (tm+1) (max pk (x+2)) m := by
  change TapeMachine.perform src (atCell (.inl q) pos x tm pk m) (refillCode q (m x)) = _
  rw [act]
  change atCell (.inl u) (min pos (src.length+1)) (x+1) (tm+1) (max pk (x+2)) (store m x (m x)) = _
  rw [min_eq_left fit,show store m x (m x)=m from keep_cell _ _]

theorem tag_from_guard (src : TapeMachine.Word) (m : Memory) (f pos tm pk : Nat)
    (fit : pos ≤ src.length+1) (room : 2*f+2 ≤ pk) (guardCell : m (2*f)=some false) :
    travelRun refiller src 4 (atCell (.inl (0 : Fin 4)) pos (2*f) tm pk m) =
      atCell (.inr true) pos (2*f+1) (tm+4) (max pk (2*f+3)) (tagged m (f+1)) := by
  let g := 2*f
  let high := max pk (g+3)
  have a := refill_right src 0 1 m pos g tm pk fit
    (by change refillCode 0 (m (2*f)) = _; rw [guardCell]; rfl)
  rw [max_eq_left room] at a
  have b := refill_right src 1 2 m pos (g+1) (tm+1) pk fit rfl
  have put : store m (g+1+1) (some true)=tagged m (f+1) := by
    unfold tagged
    rw [show g+1+1=2*(f+1) by dsimp only [g]; omega]
  have c := drain_left src 2 3 m (tagged m (f+1)) pos (g+1) (tm+2) high (some true)
    rfl put fit (by dsimp only [high]; omega)
  have halt : TapeMachine.tick refiller src
      (atCell (.inl (3 : Fin 4)) pos (g+1) (tm+3) high (tagged m (f+1))) =
      atCell (.inr true) pos (g+1) (tm+4) high (tagged m (f+1)) := rfl
  change TapeMachine.tick refiller src (TapeMachine.tick refiller src
    (TapeMachine.tick refiller src (TapeMachine.tick refiller src
      (atCell (.inl (0 : Fin 4)) pos g tm pk m)))) = _
  let tick := TapeMachine.tick refiller src
  have two := (congrArg tick a).trans b
  have three := (congrArg tick two).trans c
  exact (congrArg tick three).trans halt

def refillTime (r : Nat) := 1+r+4

theorem refill_run (src : TapeMachine.Word) (m : Memory) (f pos r tm pk : Nat)
    (blank : ∀ x, 2*f≤x → m x=none) (fit : pos ≤ src.length+1) (room : 2*f+1+r+1≤pk) :
    let g := 2*f
    travelRun refiller src (refillTime r) (beginAt refiller pos (g+1+r) tm pk (RankWriter.resultTape m g r)) =
      atCell (.inr true) pos (g+1) (tm+refillTime r) (max pk (g+3))
        (tagged (RankWriter.resultTape m g 0) (f+1)) := by
  let g := 2*f
  have endAddr : g+1+r=g+r+1 := by omega
  have lastCell : paint m g r (g+r+1)=none := by
    rw [←endAddr,frontier]; exact blank _ (by dsimp only [g]; omega)
  have first := drain_left src 0 0 (paint m g r) (paint m g r) pos (g+r) tm pk none
    (by rw [lastCell]; rfl) (by rw [←lastCell]; exact keep_cell _ _) fit (by dsimp only [g]; omega)
  have er := drain_marks src m g pos pk r (tm+1) blank fit (by dsimp only [g]; omega)
  have guardCell : paint m g 0 (2*f)=some false := by simp [paint,store,g]
  have tag := tag_from_guard src (paint m g 0) f pos (tm+1+r) pk fit (by omega) guardCell
  change travelRun refiller src (refillTime r) (atCell (.inl (0 : Fin 4)) pos (g+1+r) tm pk
    (RankWriter.resultTape m g r)) = _
  rw [result_eq m g r (blank _ (by dsimp only [g]; omega)),
    result_eq m g 0 (blank _ (by dsimp only [g]; omega)),endAddr]
  let start := atCell (.inl (0 : Fin 4)) pos (g+r+1) tm pk (paint m g r)
  have one := (travel_one refiller src start).trans first
  have drained := (travel_add refiller src 1 r start).trans
    ((congrArg (travelRun refiller src r) one).trans er)
  have path := (travel_add refiller src (1+r) 4 start).trans
    ((congrArg (travelRun refiller src 4) drained).trans tag)
  exact path.trans (congrArg (fun ct => atCell (n:=4) (.inr true) pos (g+1) ct (max pk (g+3))
    (tagged (paint m g 0) (f+1))) (show (tm+1+r)+4 = tm+refillTime r by unfold refillTime; omega))

/-- With rank zero the cleaner only visits addresses below the new tag. -/
theorem return_tagged (src : TapeMachine.Word) (payload : Memory) (a b d pos tm pk : Nat)
    (sep : a<b) (fit : pos ≤ src.length+1) (blank : ∀ x, 2*(b+d+1)≤x → marked a b payload x=none)
    (room : 2*(b+d+1)+2≤pk) :
    let f := b+d+1
    let m := marked a b payload
    travelRun cleaner src (returnCost 0 (d+1))
      (beginAt cleaner pos (2*f+1) tm pk (tagged (RankWriter.resultTape m (2*f) 0) (f+1))) =
      atCell (.inr true) pos (2*b) (tm+returnCost 0 (d+1)) pk (tagged m (f+1)) := by
  let f := b+d+1
  let m := marked a b payload
  let t := returnCost 0 (d+1)
  let base := beginAt cleaner pos (2*f+1) tm (2*f+2) (RankWriter.resultTape m (2*f) 0)
  have route : travelRun cleaner src t base =
      atCell (.inr true) pos (2*b) (tm+t) (2*f+2) m :=
    clean_return src payload a b d 0 pos tm (2*f+2) sep fit blank (Nat.le_refl _)
  have cap : (travelRun cleaner src t base).peak≤2*(f+1) := by
    rw [route]; change 2*f+2≤2*(f+1); omega
  have protectedRun := overlay_run cleaner src t base (f+1) pk (Nat.le_refl _) cap
    (by dsimp only [f]; omega)
  rw [route] at protectedRun
  exact protectedRun

def service (l : Bool) := sequence refiller (sequence cleaner (executor l))

def inExecutor (c : TapeMachine.Config program.states) :=
  liftConfig (simState refiller.states) (liftConfig (simState cleaner.states) c)

/-- From the row scanner's exit, restore a fresh frontier and execute any
number of ticks beginning on the selected opcode. -/
theorem service_run (src : TapeMachine.Word) (payload : Memory) (a b d r pos tm pk : Nat)
    (l : Bool) (sep : a<b) (fit : pos ≤ src.length+1)
    (blank : ∀ x, 2*(b+d+1)≤x → marked a b payload x=none)
    (room : 2*(b+d+1)+1+r+1≤pk) (extra : Nat) :
    let f := b+d+1
    let m := marked a b payload
    let t := refillTime r
    let u := returnCost 0 (d+1)
    let hi := max pk (2*f+3)
    travelRun (service l) src (t+(u+extra))
      (beginAt (service l) pos (2*f+1+r) tm pk (RankWriter.resultTape m (2*f) r)) =
      inExecutor (steps src extra (entryFrame l pos (2*b) ((tm+t)+u) hi (tagged m (f+1)))) := by
  let f := b+d+1
  let g := 2*f
  let m := marked a b payload
  let t := refillTime r
  let u := returnCost 0 (d+1)
  let hi := max pk (g+3)
  let mid := tagged (RankWriter.resultTape m g 0) (f+1)
  have h₁ := timed_handoff refiller (sequence cleaner (executor l)) src pos (g+1+r) tm pk
    pos (g+1) hi t (u+extra) (RankWriter.resultTape m g r) mid true fit room
    (refill_run src m f pos r tm pk blank fit room)
  have h₂ := timed_handoff cleaner (executor l) src pos (g+1) (tm+t) hi pos (2*b) hi u extra
    mid (tagged m (f+1)) true fit (by dsimp only [hi]; omega)
    (return_tagged src payload a b d pos (tm+t) hi sep fit blank (by dsimp only [hi,g,f]; omega))
  have endRun : travelRun (executor l) src extra
      (beginAt (executor l) pos (2*b) ((tm+t)+u) hi (tagged m (f+1))) =
      steps src extra (entryFrame l pos (2*b) ((tm+t)+u) hi (tagged m (f+1))) :=
    (executor_agrees l src extra _).trans (congrArg (steps src extra) (executor_start l _ _ _ _ _))
  exact h₁.trans (congrArg (liftConfig (simState refiller.states))
    (h₂.trans (congrArg (liftConfig (simState cleaner.states)) endRun)))

theorem cleanup_cost (r h : Nat) : refillTime r + returnCost 0 h = returnCost r h + 5 := by
  unfold refillTime returnCost
  omega

def lookup (l : Bool) := sequence scanner (service l)

def afterLookup (c : TapeMachine.Config program.states) :=
  liftConfig (simState scanner.states) (inExecutor c)

theorem lookup_run (p : TapeMachine.Program) (s : Fin p.states) (sym : TapeMachine.InputSymbol)
    (v : Option Bool) (pad : TapeMachine.Word) (payload : Memory) (a b d tm pk : Nat)
    (l : Bool) (sep : a<b) (blank : ∀ x, 2*(b+d+1)≤x → marked a b payload x=none) :
    let r := RankWriter.rowRank s sym v
    let f := b+d+1
    let g := 2*f
    let m := marked a b payload
    let tape := RankWriter.resultTape m g r
    let high := max pk (g+1+r+1)
    let src := description p ++ pad
    ∃ pre post, Dispatch.keys p.states=pre++(s,sym,v)::post ∧ pre.length=r ∧
      ∀ extra : Nat, let off := (skipped p pre).length
        let u := off+2
        let t := refillTime r
        let z := returnCost 0 (d+1)
        travelRun (lookup l) src (u+(t+(z+extra))) (beginAt (lookup l) 0 (g+1) tm high tape) =
          afterLookup (steps src extra (entryFrame l (off+1) (2*b) (((tm+u)+t)+z)
            (max high (g+3)) (tagged m (f+1)))) := by
  let r := RankWriter.rowRank s sym v
  let f := b+d+1
  let g := 2*f
  let m := marked a b payload
  let tape := RankWriter.resultTape m g r
  let high := max pk (g+1+r+1)
  let src := description p ++ pad
  obtain ⟨pre,post,keys,len,scan⟩ := RankWriter.search_rank p s sym v pad m g tm pk
  let off := (skipped p pre).length
  have fit : off+1 ≤ src.length+1 := by
    apply Nat.succ_le_succ
    change (skipped p pre).length≤(description p ++ pad).length
    rw [layout_word p pre post (s,sym,v) keys pad,List.length_append]
    exact Nat.le_add_right _ _
  have first : travelRun scanner src (off+2) (beginAt scanner 0 (g+1) tm high tape) =
      atCell (.inr true) (off+1) (g+1+r) (tm+(off+2)) high tape :=
    (scan_agrees _ _ _).trans scan
  have room : g+1+r+1≤high := Nat.le_max_right _ _
  refine ⟨pre,post,keys,len,?_⟩
  intro extra
  have scanPart := timed_handoff scanner (service l) src 0 (g+1) tm high (off+1) (g+1+r) high
    (off+2) (refillTime r+(returnCost 0 (d+1)+extra)) tape tape true (Nat.zero_le _) (by omega) first
  have rest := service_run src payload a b d r (off+1) (tm+(off+2)) high l sep fit blank room extra
  exact scanPart.trans (congrArg (liftConfig (simState scanner.states)) rest)

theorem shifted_le (j : Nat) (dw : TapeMachine.Motion) : TapeMachine.shift j dw≤j+1 := by
  cases dw <;> simp only [TapeMachine.shift] <;> omega

/-- The executor keeps the new tag through the moving exit, including when
the logical work head advances to the former frontier. -/
theorem tagged_move {n : Nat} (next : Fin n) (v : Option Bool) (di dw : TapeMachine.Motion)
    (src w : TapeMachine.Word) (work : Memory) (pos i j f tm pk : Nat)
    (row : Reads src pos (actionWord (.move next v di dw))) (fit : i≤w.length+1)
    (beyond : workBase w.length+j<f) (room : 2*(f+1)≤pk) :
    let b := workBase w.length+j
    let i' := MarkerMove.inputNext w.length i di
    let b' := workBase w.length+TapeMachine.shift j dw
    let mem := marked (MarkerMove.anchor i) b (splitMemory w work)
    let mem' := marked (MarkerMove.anchor i') b' (splitMemory w (store work j v))
    let dt := cycleCost w i j di dw
    steps src dt (entryFrame (decide (i=0)) pos (2*b) tm pk (tagged mem (f+1))) =
      liftConfig bodyState (frame (ready (moveState v di dw) (decide (i'=0)))
        (pos+4) (2*b') (tm+dt) pk (tagged mem' (f+1))) ∧
      Reads src (pos+4) (Encoding.encodeIndex next.val) := by
  let b := workBase w.length+j
  let i' := MarkerMove.inputNext w.length i di
  let b' := workBase w.length+TapeMachine.shift j dw
  let l := decide (i=0)
  let mem := marked (MarkerMove.anchor i) b (splitMemory w work)
  let mem' := marked (MarkerMove.anchor i') b' (splitMemory w (store work j v))
  let dt := cycleCost w i j di dw
  let small := entryFrame l pos (2*b) tm (2*b+1) mem
  let high := max (max (2*b+1) (2*b+2)) (2*b'+1)
  let dest := liftConfig bodyState (frame (ready (moveState v di dw) (decide (i'=0)))
    (pos+4) (2*b') (tm+dt) high mem')
  obtain ⟨move,field⟩ := move_row next v di dw src w work pos i j tm (2*b+1) row fit (Nat.le_refl _)
  have plain : travelRun (executor l) src dt small=dest := (executor_agrees l src dt small).trans move
  have cap : (travelRun (executor l) src dt small).peak≤2*(f+1) := by
    rw [plain]
    change high≤2*(f+1)
    have near := shifted_le j dw
    dsimp only [high,b,b']
    omega
  have hold := overlay_run (executor l) src dt small (f+1) pk (Nat.le_refl _) cap room
  rw [plain] at hold
  refine ⟨?_,field⟩
  exact (executor_agrees l src dt (overlay (f+1) pk small)).symm.trans hold

/-- Express the next blank suffix in exactly the form the next lookup uses. -/
theorem next_scratch (w : TapeMachine.Word) (work : Memory) (i j S : Nat)
    (v : Option Bool) (di dw : TapeMachine.Motion) (inside : j<S)
    (unused : ∀ z, S≤z → work z=none) :
    let i' := MarkerMove.inputNext w.length i di
    let j' := TapeMachine.shift j dw
    j'<S+1 ∧ ∀ x, 2*(workBase w.length+(S+1))≤x →
      marked (MarkerMove.anchor i') (workBase w.length+j') (splitMemory w (store work j v)) x=none := by
  have near := shifted_le j dw
  have fits : TapeMachine.shift j dw<S+1 := by omega
  refine ⟨fits,?_⟩
  have inputFit : MarkerMove.anchor (MarkerMove.inputNext w.length i di)<workBase w.length := by
    have bounded : MarkerMove.inputNext w.length i di≤w.length+1 := min_le_right _ _
    unfold MarkerMove.anchor workBase
    omega
  have unused' : ∀ z, S+1≤z → store work j v z=none := by
    intro z hz
    change (if z=j then v else work z)=none
    rw [ite_eq_right (show z≠j by omega)]
    exact unused z (by omega)
  exact blank_suffix w (store work j v) _ _ (S+1) inputFit fits unused'

/-- Run the existing seeker on the tape at the moving exit. Its caller
supplies the opcode's jump-field position and the peak from cleanup. -/
theorem seek_after_move (src w : TapeMachine.Word) (work : Memory) (i j S : Nat)
    (v : Option Bool) (di dw : TapeMachine.Motion) (pos tm pk : Nat) (inside : j<S)
    (unused : ∀ z, S≤z → work z=none) (fit : pos ≤ src.length+1)
    (room : 2*(workBase w.length+(S+1))+1≤pk) :
    let i' := MarkerMove.inputNext w.length i di
    let j' := TapeMachine.shift j dw
    let b' := workBase w.length+j'
    let f' := workBase w.length+(S+1)
    let m := marked (MarkerMove.anchor i') b' (splitMemory w (store work j v))
    travelRun seeker src (seekTime (f'-b')) (beginAt seeker pos (2*b') tm pk (tagged m f')) =
      atCell (.inr true) pos (2*f') (tm+seekTime (f'-b')) pk m := by
  let j' := TapeMachine.shift j dw
  let b' := workBase w.length+j'
  let f' := workBase w.length+(S+1)
  let d := S-j'
  have h := next_scratch w work i j S v di dw inside unused
  have within : j'<S+1 := h.1
  have idx : b'+d+1=f' := by dsimp only [b',d,f']; omega
  have gap : d+1=f'-b' := by omega
  have bound : 2*(b'+d+1)+1≤pk := by rw [idx]; exact room
  have empty := h.2 (2*f') (Nat.le_refl _)
  have stop := seek_frontier src (splitMemory w (store work j v))
    (MarkerMove.anchor (MarkerMove.inputNext w.length i di)) b' d pos tm pk fit bound
    (by rw [idx]; exact empty)
  dsimp only at stop
  simpa only [idx,gap] using stop

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.UniversalDispatch.Sense.Frontier
