module

public import PresburgerSplitTape

/-! A finite-control round trip between two marked cells of the split layout.
Even physical addresses carry markers and odd addresses carry the original
ternary payload. The machine starts on the work marker, tests the input
payload against a fixed symbol, and brings the answer back to the work marker. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle

def flag (a b j : Nat) : Option Bool :=
  if j = a then some false else if j = b then some true else none

def marked (a b : Nat) (payload : Memory) : Memory := fun i =>
  if i % 2 = 0 then flag a b (i/2) else payload (i/2)

theorem marker_cell (a b j : Nat) (m : Memory) : marked a b m (2*j) = flag a b j := by
  simp only [marked,ite_eq_left (show (2*j)%2 = 0 by omega),show 2*j/2 = j by omega]

theorem payload_cell (a b j : Nat) (m : Memory) : marked a b m (2*j+1) = m j := by
  simp only [marked,ite_eq_right (show ¬ (2*j+1)%2 = 0 by omega),show (2*j+1)/2 = j by omega]

theorem before_input (a b j : Nat) (m : Memory) (h : j ≠ a) :
    marked a b m (2*j) ≠ some false := by
  rw [marker_cell]
  unfold flag
  rw [ite_eq_right h]
  split <;> decide

theorem before_work (a b j : Nat) (m : Memory) (h : j ≠ b) :
    marked a b m (2*j) ≠ some true := by
  rw [marker_cell]
  unfold flag
  rw [ite_eq_right h]
  split <;> decide

def returning (answer : Bool) : Fin 7 := if answer then 5 else 3
def crossing (answer : Bool) : Fin 7 := if answer then 6 else 4

def route (want : Option Bool) (q : Fin 7) (cell : Option Bool) : TapeMachine.Action 7 :=
  match q.val with
  | 0 => if cell = some false then .move 2 cell .stay .right else .move 1 cell .stay .left
  | 1 => .move 0 cell .stay .left
  | 2 => .move (returning (decide (cell = want))) cell .stay .right
  | 3 => if cell = some true then .halt false else .move 4 cell .stay .right
  | 4 => .move 3 cell .stay .right
  | 5 => if cell = some true then .halt true else .move 6 cell .stay .right
  | _ => .move 5 cell .stay .right

def shuttle (want : Option Bool) : TapeMachine.Program where
  states := 7
  start := 0
  transition q _ cell := route want q cell

def point (ctl : Sum (Fin 7) Bool) (pos addr time peak : Nat) (m : Memory) : TapeMachine.Config 7 :=
  ⟨ctl,pos,addr,m,time,peak⟩

def ticks (want : Option Bool) (src : TapeMachine.Word) : Nat → TapeMachine.Config 7 → TapeMachine.Config 7
  | 0,c => c
  | n+1,c => ticks want src n (TapeMachine.tick (shuttle want) src c)

theorem ticks_add (want : Option Bool) (src : TapeMachine.Word) (n u : Nat) (c : TapeMachine.Config 7) :
    ticks want src (n+u) c = ticks want src u (ticks want src n c) := by
  induction n generalizing c with
  | zero => simp only [Nat.zero_add,ticks]
  | succ n ih => simpa only [Nat.succ_add,ticks] using ih (TapeMachine.tick (shuttle want) src c)

theorem join_ticks {want : Option Bool} {src : TapeMachine.Word} {n u : Nat}
    {c d e : TapeMachine.Config 7} (h : ticks want src n c = d) (g : ticks want src u d = e) :
    ticks want src (n+u) c = e := by rw [ticks_add,h,g]

theorem move_tick (want : Option Bool) (src : TapeMachine.Word) (m : Memory) (q r : Fin 7)
    (pos x y time peak : Nat) (d : TapeMachine.Motion)
    (hr : route want q (m x) = .move r (m x) .stay d)
    (shifted : TapeMachine.shift x d = y) (hp : pos ≤ src.length+1) (room : y+1 ≤ peak) :
    TapeMachine.tick (shuttle want) src (point (.inl q) pos x time peak m) =
      point (.inl r) pos y (time+1) peak m := by
  change TapeMachine.perform src (point (.inl q) pos x time peak m) (route want q (m x)) = _
  rw [hr]
  change point (.inl r) (min pos (src.length+1)) (TapeMachine.shift x d) (time+1)
    (max peak (TapeMachine.shift x d+1)) (fun i => if i=x then m x else m i) = _
  rw [shifted,min_eq_left hp,max_eq_left room,keep_cell]

theorem left_pair (want : Option Bool) (src : TapeMachine.Word) (m : Memory)
    (pos j time peak : Nat) (miss : m (2*(j+1)) ≠ some false)
    (hp : pos ≤ src.length+1) (room : 2*(j+1)+1 ≤ peak) :
    ticks want src 2 (point (.inl 0) pos (2*(j+1)) time peak m) =
      point (.inl 0) pos (2*j) (time+2) peak m := by
  have first := move_tick want src m 0 1 pos (2*(j+1)) (2*j+1) time peak .left
    (ite_eq_right miss) (by change 2*(j+1)-1 = 2*j+1; omega) hp (by omega)
  change TapeMachine.tick (shuttle want) src (TapeMachine.tick (shuttle want) src _) = _
  rw [first]
  exact move_tick want src m 1 0 pos (2*j+1) (2*j) (time+1) peak .left rfl
    (by change 2*j+1-1 = 2*j; omega) hp (by omega)

theorem right_pair (want : Option Bool) (src : TapeMachine.Word) (m : Memory) (answer : Bool)
    (pos j time peak : Nat) (miss : m (2*j) ≠ some true)
    (hp : pos ≤ src.length+1) (room : 2*(j+1)+1 ≤ peak) :
    ticks want src 2 (point (.inl (returning answer)) pos (2*j) time peak m) =
      point (.inl (returning answer)) pos (2*(j+1)) (time+2) peak m := by
  have hr : route want (returning answer) (m (2*j)) =
      .move (crossing answer) (m (2*j)) .stay .right := by cases answer <;> exact ite_eq_right miss
  have first := move_tick want src m _ _ pos (2*j) (2*j+1) time peak .right hr rfl hp (by omega)
  change TapeMachine.tick (shuttle want) src (TapeMachine.tick (shuttle want) src _) = _
  rw [first]
  apply move_tick want src m _ _ pos (2*j+1) (2*(j+1)) (time+1) peak .right
  · cases answer <;> rfl
  · change 2*j+1+1 = 2*(j+1)
    omega
  · exact hp
  · exact room

theorem outward (want : Option Bool) (src : TapeMachine.Word) (m : Memory)
    (a b pos peak d time : Nat) (hp : pos ≤ src.length+1) (room : 2*(a+d)+1 ≤ peak) :
    ticks want src (2*d) (point (.inl 0) pos (2*(a+d)) time peak (marked a b m)) =
      point (.inl 0) pos (2*a) (time+2*d) peak (marked a b m) := by
  induction d generalizing time with
  | zero => simp only [Nat.mul_zero,Nat.add_zero,ticks]
  | succ d ih =>
    have h := left_pair want src (marked a b m) pos (a+d) time peak
      (before_input a b (a+d+1) m (by omega)) hp (by omega)
    have g : ticks want src (2*d)
        (point (.inl 0) pos (2*(a+d)) (time+2) peak (marked a b m)) =
        point (.inl 0) pos (2*a) (time+2+2*d) peak (marked a b m) := by
      apply ih; omega
    have clockEq : time+2*(d+1) = time+2+2*d := by omega
    have stepsEq : 2*(d+1) = 2+2*d := by omega
    rw [clockEq, stepsEq]
    exact join_ticks (n := 2) (u := 2*d) h g

theorem inward (want : Option Bool) (src : TapeMachine.Word) (m : Memory) (answer : Bool)
    (a b pos peak d j time : Nat) (finish : j+d=b) (hp : pos ≤ src.length+1) (room : 2*b+1 ≤ peak) :
    ticks want src (2*d) (point (.inl (returning answer)) pos (2*j) time peak (marked a b m)) =
      point (.inl (returning answer)) pos (2*b) (time+2*d) peak (marked a b m) := by
  induction d generalizing j time with
  | zero =>
    have he : j=b := by omega
    simp only [Nat.mul_zero,Nat.add_zero,ticks,he]
  | succ d ih =>
    have h := right_pair want src (marked a b m) answer pos j time peak
      (before_work a b j m (by omega)) hp (by omega)
    have g : ticks want src (2*d)
        (point (.inl (returning answer)) pos (2*(j+1)) (time+2) peak (marked a b m)) =
        point (.inl (returning answer)) pos (2*b) (time+2+2*d) peak (marked a b m) := by
      apply ih; omega
    have total := join_ticks h g
    simpa only [show 2+2*d = 2*(d+1) by omega,
      show time+2+2*d = time+2*(d+1) by omega] using total

theorem sample_pair (want : Option Bool) (src : TapeMachine.Word) (m : Memory)
    (a b pos time peak : Nat) (hp : pos ≤ src.length+1) (room : 2*(a+1)+1 ≤ peak) :
    ticks want src 2 (point (.inl 0) pos (2*a) time peak (marked a b m)) =
      point (.inl (returning (decide (m a = want)))) pos (2*(a+1)) (time+2) peak (marked a b m) := by
  let mem := marked a b m
  have tag : mem (2*a) = some false := by rw [show mem (2*a) = flag a b a from marker_cell a b a m]; simp [flag]
  have hr : route want 0 (mem (2*a)) = .move 2 (mem (2*a)) .stay .right := ite_eq_left tag
  have first := move_tick want src mem 0 2 pos (2*a) (2*a+1) time peak .right hr rfl hp (by omega)
  change TapeMachine.tick (shuttle want) src (TapeMachine.tick (shuttle want) src _) = _
  rw [first]
  have payload : mem (2*a+1) = m a := payload_cell a b a m
  apply move_tick want src mem 2 _ pos (2*a+1) (2*(a+1)) (time+1) peak .right
  · exact congrArg (fun v => TapeMachine.Action.move (returning (decide (v = want)))
      (mem (2*a+1)) .stay .right) payload
  · change 2*a+1+1 = 2*(a+1)
    omega
  · exact hp
  · exact room

theorem stop_tick (want : Option Bool) (src : TapeMachine.Word) (m : Memory) (ans : Bool)
    (pos j time peak : Nat) (hit : m j = some true) :
    ticks want src 1 (point (.inl (returning ans)) pos j time peak m) =
      point (.inr ans) pos j (time+1) peak m := by
  have hr : route want (returning ans) (m j) = .halt ans := by cases ans <;> exact ite_eq_left hit
  change TapeMachine.perform src (point (.inl (returning ans)) pos j time peak m)
    (route want (returning ans) (m j)) = _
  exact congrArg (TapeMachine.perform src (point (.inl (returning ans)) pos j time peak m)) hr

theorem round_trip (want : Option Bool) (src : TapeMachine.Word) (m : Memory)
    (a b pos time peak : Nat) (order : a<b) (hp : pos ≤ src.length+1) (room : 2*b+1 ≤ peak) :
    ticks want src (4*(b-a)+1) (point (.inl 0) pos (2*b) time peak (marked a b m)) =
      point (.inr (decide (m a = want))) pos (2*b) (time+(4*(b-a)+1)) peak (marked a b m) := by
  let d := b-a
  have ab : a+d=b := by dsimp [d]; omega
  have h := outward want src m a b pos peak d time hp (by omega)
  rw [ab] at h
  have g := sample_pair want src m a b pos (time+2*d) peak hp (by omega)
  have r := inward want src m (decide (m a = want)) a b pos peak (d-1) (a+1)
    (time+2*d+2) (by omega) hp room
  have tag : marked a b m (2*b) = some true := by
    rw [marker_cell]
    simp [flag,show b ≠ a by omega]
  have f := stop_tick want src (marked a b m) (decide (m a = want)) pos (2*b)
    (time+2*d+2+2*(d-1)) peak tag
  have total := join_ticks (join_ticks (join_ticks h g) r) f
  have len : 2*d+2+2*(d-1)+1 = 4*(b-a)+1 := by dsimp [d]; omega
  have clock : time+2*d+2+2*(d-1)+1 = time+(4*(b-a)+1) := by dsimp [d]; omega
  simpa only [len,clock] using total

/-- Fetch a bit of a prefix token from simulated work cell j. -/
theorem split_fetch (want : Option Bool) (src w : TapeMachine.Word) (work : Memory)
    (i h j pos time peak : Nat) (inside : i<w.length) (bit : h<4)
    (hp : pos ≤ src.length+1) (room : 2*(workBase w.length+j)+1 ≤ peak) :
    let a := 4*i+h
    let b := workBase w.length+j
    let mem := joinTape (workBase w.length) (image (bits w)) work
    ticks want src (4*(b-a)+1) (point (.inl 0) pos (2*b) time peak (marked a b mem)) =
      point (.inr (decide (image (bits w) a = want))) pos (2*b)
        (time+(4*(b-a)+1)) peak (marked a b mem) := by
  dsimp only
  have hlt : 4*i+h < workBase w.length := by unfold workBase; omega
  have read : joinTape (workBase w.length) (image (bits w)) work (4*i+h) =
      image (bits w) (4*i+h) := ite_eq_left hlt
  simpa only [read] using round_trip want src
    (joinTape (workBase w.length) (image (bits w)) work) (4*i+h) (workBase w.length+j)
    pos time peak (by omega) hp room

/-- The same shuttle tests the blank delimiter, including on the empty word. -/
theorem delimiter_fetch (src w : TapeMachine.Word) (work : Memory)
    (j pos time peak : Nat) (hp : pos ≤ src.length+1) (room : 2*(workBase w.length+j)+1 ≤ peak) :
    let a := 4*w.length
    let b := workBase w.length+j
    let mem := joinTape (workBase w.length) (image (bits w)) work
    ticks none src (4*(b-a)+1) (point (.inl 0) pos (2*b) time peak (marked a b mem)) =
      point (.inr true) pos (2*b) (time+(4*(b-a)+1)) peak (marked a b mem) := by
  dsimp only
  have hlt : 4*w.length < workBase w.length := by unfold workBase; omega
  have blank : joinTape (workBase w.length) (image (bits w)) work (4*w.length) = none := by
    calc
      _ = image (bits w) (4*w.length) := ite_eq_left hlt
      _ = none := by simpa only [bits_length] using image_end (bits w)
  have trip := round_trip none src
    (joinTape (workBase w.length) (image (bits w)) work) (4*w.length) (workBase w.length+j)
    pos time peak (by omega) hp room
  have answer : decide (joinTape (workBase w.length) (image (bits w)) work (4*w.length) = none) = true := by
    simp [blank]
  rw [answer] at trip
  exact trip

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle
