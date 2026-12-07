module

public import PresburgerHeadShuttle

/-! Relocate a head marker on the interleaved tape used by the shuttle.
The effective direction is supplied by the caller. The work marker moves
one logical cell and the input marker moves one four-bit token. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkerMove

def pairTape (workTag : Bool) (x other : Nat) (m : Memory) : Memory :=
  if workTag then marked other x m else marked x other m

theorem transfer (tag : Bool) (x y other : Nat) (m : Memory)
    (oldFree : x ≠ other) (newFree : y ≠ other) :
    store (store (pairTape tag x other m) (2*x) none) (2*y) (some tag) =
      pairTape tag y other m := by
  funext i
  let j := i/2
  by_cases parity : i%2=0
  · have hi : i=2*j := by dsimp [j]; omega
    rw [hi]
    cases tag <;> simp only [pairTape,Bool.false_eq_true,ite_false,ite_true,store,marker_cell,flag]
      <;> split_ifs <;> first | rfl | omega
  · have hi : i=2*j+1 := by dsimp [j]; omega
    have hx : 2*j+1 ≠ 2*x := by omega
    have hy : 2*j+1 ≠ 2*y := by omega
    rw [hi]
    cases tag <;> simp only [pairTape,Bool.false_eq_true,ite_false,ite_true,store,ite_eq_right hx,ite_eq_right hy,payload_cell]

def stride (tag : Bool) : Nat := if tag then 1 else 4
def hops (tag : Bool) : Nat := 2*stride tag

theorem hops_range (tag : Bool) : 1 ≤ hops tag ∧ hops tag ≤ 8 := by cases tag <;> decide

def phase (n : Nat) : Fin 11 := ⟨n%11,Nat.mod_lt _ (by decide)⟩

def command (tag : Bool) (d : TapeMachine.Motion) (q : Fin 11) (cell : Option Bool) : TapeMachine.Action 11 :=
  if q.val = 10 then
    if d = .stay then .halt true else .move (phase (hops tag)) none .stay d
  else if q.val = 0 then .halt true
  else if q.val = 1 then .move (phase 0) (some tag) .stay .stay
  else .move (phase (q.val-1)) cell .stay d

def mover (tag : Bool) (d : TapeMachine.Motion) : TapeMachine.Program where
  states := 11
  start := phase 10
  transition q _ cell := command tag d q cell

def cfg (ctl : Sum (Fin 11) Bool) (pos addr time peak : Nat) (m : Memory) : TapeMachine.Config 11 :=
  ⟨ctl,pos,addr,m,time,peak⟩

def runMove (tag : Bool) (d : TapeMachine.Motion) (src : TapeMachine.Word) (c : TapeMachine.Config 11) :
    Nat → TapeMachine.Config 11
  | 0 => c
  | n+1 => TapeMachine.tick (mover tag d) src (runMove tag d src c n)

/-- Physical position reached by n successive moves in one direction. -/
def travel (x : Nat) (d : TapeMachine.Motion) (n : Nat) : Nat :=
  match d with
  | .left => x-n
  | .stay => x
  | .right => x+n

theorem travel_next (x n : Nat) (d : TapeMachine.Motion) :
    TapeMachine.shift (travel x d n) d = travel x d (n+1) := by
  cases d <;> simp only [travel,TapeMachine.shift] <;> omega

theorem travel_peak (x peak n : Nat) (d : TapeMachine.Motion) (h : x+1 ≤ peak) :
    max (max peak (travel x d n+1)) (travel x d (n+1)+1) =
      max peak (travel x d (n+1)+1) := by
  cases d <;> simp only [travel] <;> omega

theorem one_move (tag : Bool) (d : TapeMachine.Motion) (src : TapeMachine.Word)
    (q r : Fin 11) (pos x time peak : Nat) (m : Memory) (v : Option Bool) (dir : TapeMachine.Motion)
    (hr : command tag d q (m x) = .move r v .stay dir) (hp : pos ≤ src.length+1) :
    TapeMachine.tick (mover tag d) src (cfg (.inl q) pos x time peak m) =
      cfg (.inl r) pos (TapeMachine.shift x dir) (time+1)
        (max peak (TapeMachine.shift x dir+1)) (store m x v) := by
  change TapeMachine.perform src (cfg (.inl q) pos x time peak m) (command tag d q (m x)) = _
  rw [hr]
  change cfg (.inl r) (min pos (src.length+1)) (TapeMachine.shift x dir) (time+1)
    (max peak (TapeMachine.shift x dir+1)) (store m x v) = _
  rw [min_eq_left hp]

theorem one_halt (tag : Bool) (d : TapeMachine.Motion) (src : TapeMachine.Word)
    (q : Fin 11) (pos x time peak : Nat) (m : Memory) (h : command tag d q (m x) = .halt true) :
    TapeMachine.tick (mover tag d) src (cfg (.inl q) pos x time peak m) =
      cfg (.inr true) pos x (time+1) peak m :=
  congrArg (TapeMachine.perform src (cfg (.inl q) pos x time peak m)) h

theorem pass_command (tag : Bool) (d : TapeMachine.Motion) (n : Nat) (cell : Option Bool)
    (lo : 1<n) (hi : n ≤ 8) :
    command tag d (phase n) cell = .move (phase (n-1)) cell .stay d := by
  have val : (phase n).val = n := Nat.mod_eq_of_lt (by omega)
  simp only [command,val,ite_eq_right (show n≠10 by omega),ite_eq_right (show n≠0 by omega),
    ite_eq_right (show n≠1 by omega)]

/-- After erasing the old marker, all intervening cells are copied in place. -/
theorem crossing_run (tag : Bool) (d : TapeMachine.Motion) (src : TapeMachine.Word)
    (m : Memory) (pos x time peak k : Nat) (moving : d ≠ .stay)
    (hp : pos ≤ src.length+1) (initialFit : x+1 ≤ peak) (bound : k+1 ≤ hops tag) :
    runMove tag d src (cfg (.inl (phase 10)) pos x time peak m) (k+1) =
      cfg (.inl (phase (hops tag-k))) pos (travel x d (k+1)) (time+(k+1))
        (max peak (travel x d (k+1)+1)) (store m x none) := by
  induction k with
  | zero =>
    have h : command tag d (phase 10) (m x) = .move (phase (hops tag)) none .stay d := ite_eq_right moving
    have first : TapeMachine.shift x d = travel x d 1 := by cases d <;> rfl
    have step := one_move tag d src (phase 10) (phase (hops tag)) pos x time peak m none d h hp
    change @Eq (TapeMachine.Config 11) _ _ at step
    rw [first] at step
    exact step
  | succ k ih =>
    have prev := ih (by omega)
    let i := k+1
    let mem := store m x none
    have nr : 1 < hops tag-k := by omega
    have cap := (hops_range tag).2
    have hcmd := pass_command tag d (hops tag-k) (mem (travel x d i)) nr (by omega)
    have step := one_move tag d src (phase (hops tag-k)) (phase ((hops tag-k)-1))
      pos (travel x d i) (time+i) (max peak (travel x d i+1)) mem
      (mem (travel x d i)) d hcmd hp
    have same : store mem (travel x d i) (mem (travel x d i)) = mem := keep_cell _ _
    change TapeMachine.tick (mover tag d) src (runMove tag d src _ (k+1)) = _
    rw [prev]
    change @Eq (TapeMachine.Config 11) _ _ at step
    simp only [travel_next,travel_peak x peak i d initialFit,same,
      show (hops tag-k)-1 = hops tag-(k+1) by omega] at step
    exact step

def cost (tag : Bool) (d : TapeMachine.Motion) : Nat :=
  if d = .stay then 1 else hops tag+2

theorem service_costs :
    cost true .left = 4 ∧ cost true .right = 4 ∧ cost true .stay = 1 ∧
    cost false .left = 10 ∧ cost false .right = 10 ∧ cost false .stay = 1 := by decide

theorem moving_run (tag : Bool) (d : TapeMachine.Motion) (src : TapeMachine.Word) (m : Memory)
    (pos x time peak : Nat) (moving : d ≠ .stay) (hp : pos ≤ src.length+1) (fit : x+1 ≤ peak) :
    let y := travel x d (hops tag)
    runMove tag d src (cfg (.inl (phase 10)) pos x time peak m) (hops tag+2) =
      cfg (.inr true) pos y (time+(hops tag+2)) (max peak (y+1))
        (store (store m x none) y (some tag)) := by
  dsimp only
  let n := hops tag
  have positive : 1 ≤ n := (hops_range tag).1
  have arrival := crossing_run tag d src m pos x time peak (n-1) moving hp fit (by omega)
  have last : n-1+1=n := by omega
  have state : hops tag-(n-1)=1 := by change n-(n-1)=1; omega
  rw [last,state] at arrival
  let y := travel x d n
  let mem := store m x none
  let pk := max peak (y+1)
  have ins := one_move tag d src (phase 1) (phase 0) pos y (time+n) pk mem (some tag) .stay rfl hp
  have doneTick := one_halt tag d src (phase 0) pos y (time+n+1) pk (store mem y (some tag)) rfl
  have room : y+1 ≤ pk := le_max_right _ _
  have ins' : TapeMachine.tick (mover tag d) src (cfg (.inl (phase 1)) pos y (time+n) pk mem) =
      cfg (.inl (phase 0)) pos y (time+n+1) pk (store mem y (some tag)) := by
    simpa only [TapeMachine.shift,max_eq_left room] using ins
  change TapeMachine.tick (mover tag d) src (TapeMachine.tick (mover tag d) src
    (runMove tag d src _ n)) = _
  rw [arrival,ins']; exact doneTick

theorem stationary_run (tag : Bool) (src : TapeMachine.Word) (m : Memory)
    (pos x time peak : Nat) :
    runMove tag .stay src (cfg (.inl (phase 10)) pos x time peak m) 1 =
      cfg (.inr true) pos x (time+1) peak m :=
  one_halt tag .stay src (phase 10) pos x time peak m rfl

theorem double_travel (tag : Bool) (x : Nat) (d : TapeMachine.Motion) :
    travel (2*x) d (hops tag) = 2*travel x d (stride tag) := by
  cases tag <;> cases d <;> simp only [travel,hops,stride,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem relocate (tag : Bool) (d : TapeMachine.Motion) (src : TapeMachine.Word) (m : Memory)
    (x other pos time peak : Nat) (hp : pos ≤ src.length+1) (fit : 2*x+1 ≤ peak)
    (oldFree : x ≠ other) (newFree : travel x d (stride tag) ≠ other) :
    let y := travel x d (stride tag)
    runMove tag d src (cfg (.inl (phase 10)) pos (2*x) time peak (pairTape tag x other m))
        (cost tag d) =
      cfg (.inr true) pos (2*y) (time+cost tag d) (max peak (2*y+1)) (pairTape tag y other m) := by
  dsimp only
  by_cases held : d = .stay
  · subst d
    have stopped := stationary_run tag src (pairTape tag x other m) pos (2*x) time peak
    exact stopped.trans (congrArg
      (fun pk => cfg (.inr true) pos (2*x) (time+1) pk (pairTape tag x other m))
      (max_eq_left fit).symm)
  · have h := moving_run tag d src (pairTape tag x other m) pos (2*x) time peak held hp fit
    dsimp only at h
    simpa only [cost,ite_eq_right held,double_travel,transfer tag x _ other m oldFree newFree] using h

/-- Address of the first bit of an input token; position zero is the logical left endmarker.
The left endmarker and position one share an address and need a separate control flag. -/
def anchor (i : Nat) : Nat := 4*(i-1)

def inputNext (N i : Nat) (d : TapeMachine.Motion) : Nat :=
  min (TapeMachine.shift i d) (N+1)

def direction (x y : Nat) : TapeMachine.Motion :=
  if x=y then .stay else if x<y then .right else .left

theorem direction_travel (x y s : Nat) (nearby : x=y ∨ x+s=y ∨ y+s=x) :
    travel x (direction x y) s = y := by
  unfold direction
  split_ifs <;> simp only [travel] <;> rcases nearby with h | h | h <;> omega

theorem input_distance (N i : Nat) (d : TapeMachine.Motion) (valid : i ≤ N+1) :
    anchor i = anchor (inputNext N i d) ∨
    anchor i+4 = anchor (inputNext N i d) ∨ anchor (inputNext N i d)+4 = anchor i := by
  cases d <;> simp only [anchor,inputNext,TapeMachine.shift] <;> omega

theorem input_marker (src : TapeMachine.Word) (m : Memory) (N i j pos time peak : Nat)
    (d : TapeMachine.Motion) (valid : i ≤ N+1) (hp : pos ≤ src.length+1) (fit : 2*anchor i+1 ≤ peak) :
    let a := anchor i
    let y := anchor (inputNext N i d)
    let b := workBase N+j
    let e := direction a y
    runMove false e src (cfg (.inl (phase 10)) pos (2*a) time peak (marked a b m)) (cost false e) =
      cfg (.inr true) pos (2*y) (time+cost false e) (max peak (2*y+1)) (marked y b m) := by
  dsimp only
  have dest := direction_travel _ _ _ (input_distance N i d valid)
  have atMost : inputNext N i d ≤ N+1 := min_le_right _ _
  have h0 : anchor i ≠ workBase N+j := by unfold anchor workBase; omega
  have h1 : anchor (inputNext N i d) ≠ workBase N+j := by unfold anchor workBase; omega
  have h := relocate false (direction (anchor i) (anchor (inputNext N i d))) src m
    (anchor i) (workBase N+j) pos time peak hp fit h0 (by change travel _ _ 4 ≠ _; rw [dest]; exact h1)
  dsimp only at h
  simpa only [pairTape,stride,Bool.false_eq_true,ite_false,dest] using h

theorem work_marker (src : TapeMachine.Word) (m : Memory) (N a j pos time peak : Nat)
    (d : TapeMachine.Motion) (sep : a < workBase N) (hp : pos ≤ src.length+1)
    (fit : 2*(workBase N+j)+1 ≤ peak) :
    let x := workBase N+j
    let y := workBase N+TapeMachine.shift j d
    let e := localMotion (decide (j=0)) d
    runMove true e src (cfg (.inl (phase 10)) pos (2*x) time peak (marked a x m)) (cost true e) =
      cfg (.inr true) pos (2*y) (time+cost true e) (max peak (2*y+1)) (marked a y m) := by
  dsimp only
  let e := localMotion (decide (j=0)) d
  have dest : travel (workBase N+j) e 1 = workBase N+TapeMachine.shift j d := by
    have eqShift : travel (workBase N+j) e 1 = TapeMachine.shift (workBase N+j) e := by cases e <;> rfl
    exact eqShift.trans (physical_shift (workBase N) j d)
  have h := relocate true e src m (workBase N+j) a pos time peak hp fit (by omega)
    (by change travel _ _ 1 ≠ _; rw [dest]; omega)
  dsimp only at h
  simpa only [pairTape,stride,ite_true,dest] using h

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkerMove
