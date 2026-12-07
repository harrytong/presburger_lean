module

public import PresburgerMarkedRead

/-! A finite controller on the interleaved work tape. Each physical transition
reads just its current cell. The logical machine starts a cycle on its work
marker with its control and logical left-end flag in registers. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller

structure Reg (n : Nat) where
  state : Fin n
  leftEnd : Bool
  firstAnchor : Bool
  atOrigin : Bool
  saved : Option Bool
  symbol : Fin 66
  micro : Fin 11
  pc : Fin 16

def bitCode : Bool → Fin 2
  | false => 0
  | true => 1

def cellCode : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

def uncell (v : Nat) : Option Bool := if v=0 then none else some (decide (v=2))

theorem cell_inverse (v : Option Bool) : uncell (cellCode v).val = v := by
  cases v with
  | none => rfl
  | some b => cases b <;> rfl

theorem bit_inverse (b : Bool) : decide ((bitCode b).val=1) = b := by cases b <;> rfl

/-- Mixed-radix encoding. The number of controller states depends only on
the simulated program. No tape address or input length is a control field. -/
def capacity (n : Nat) := n*2*2*2*3*66*11*16

/-- Append a single field. The tableau address lemmas already prove the
bounds and decoding equations for this row-major numbering. -/
def appendDigit {n k : Nat} (high : Fin n) (low : Fin k) : Fin (n*k) :=
  ⟨Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.indexOf k high.val low.val,
   Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.index_lt_area
     n k high.val low.val high.isLt low.isLt⟩

def splitDigit {n : Nat} (k : Nat) (hk : 0<k) (x : Fin (n*k)) : Fin n × Fin k :=
  (⟨x.val/k,by
    have bound := x.isLt
    have eqn := Nat.mod_add_div x.val k
    by_contra hn
    have h := Nat.mul_le_mul_left k (show n ≤ x.val/k by omega)
    have swapped : x.val < k*n := lt_of_lt_of_eq bound (Nat.mul_comm n k)
    omega⟩,⟨x.val%k,Nat.mod_lt _ hk⟩)

theorem split_append {n k : Nat} (hk : 0<k) (high : Fin n) (low : Fin k) :
    splitDigit k hk (appendDigit high low) = (high,low) := by
  apply Prod.ext
  · exact Fin.ext (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.index_div
      k high.val low.val low.isLt)
  · exact Fin.ext (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.index_mod
      k high.val low.val low.isLt)

@[irreducible] def packReg {n : Nat} (r : Reg n) : Fin (capacity n) :=
  let left := appendDigit r.state (bitCode r.leftEnd)
  let first := appendDigit left (bitCode r.firstAnchor)
  let origin := appendDigit first (bitCode r.atOrigin)
  let cell := appendDigit origin (cellCode r.saved)
  let sym := appendDigit cell r.symbol
  appendDigit (appendDigit sym r.micro) r.pc

@[irreducible] def unpackReg {n : Nat} (x : Fin (capacity n)) : Reg n :=
  let pc := splitDigit (n := n*2*2*2*3*66*11) 16 (by decide) x
  let micro := splitDigit (n := n*2*2*2*3*66) 11 (by decide) pc.1
  let sym := splitDigit (n := n*2*2*2*3) 66 (by decide) micro.1
  let cell := splitDigit (n := n*2*2*2) 3 (by decide) sym.1
  let origin := splitDigit (n := n*2*2) 2 (by decide) cell.1
  let first := splitDigit (n := n*2) 2 (by decide) origin.1
  let left := splitDigit (n := n) 2 (by decide) first.1
  ⟨left.1,decide (left.2.val=1),decide (first.2.val=1),decide (origin.2.val=1),
    uncell cell.2.val,sym.2,micro.2,pc.2⟩

theorem reg_inverse {n : Nat} (r : Reg n) : unpackReg (packReg r) = r := by
  cases r
  delta unpackReg packReg
  simp only [split_append,bit_inverse,cell_inverse]

def ready {n : Nat} (q : Fin n) (left : Bool) : Reg n := ⟨q,left,false,false,none,1,0,0⟩

def effectiveInput (sym : TapeMachine.InputSymbol) (first : Bool) : TapeMachine.Motion → TapeMachine.Motion
  | .stay => .stay
  | .left => if first then .stay else .left
  | .right => match sym with | .token _ => .right | _ => .stay

def nextLeft (sym : TapeMachine.InputSymbol) (first : Bool) : TapeMachine.Motion → Bool
  | .left => first
  | .stay => decide (sym = .leftEnd)
  | .right => false

theorem scan_ends (w : TapeMachine.Word) (i : Nat) (h : i ≤ w.length+1) :
    (TapeMachine.scanInput w i = .leftEnd ↔ i=0) ∧
    (TapeMachine.scanInput w i = .rightEnd ↔ i=w.length+1) := by
  cases i with
  | zero => simp [TapeMachine.scanInput]
  | succ k =>
    obtain ⟨pre,tail,hw,hk⟩ := split_at w k (by omega)
    subst w
    subst k
    rw [scan_suffix]
    cases tail <;> simp [List.length_append]

theorem boundary_control (w : TapeMachine.Word) (i : Nat) (d : TapeMachine.Motion)
    (fit : i ≤ w.length+1) :
    let sym := TapeMachine.scanInput w i
    let first := decide (MarkerMove.anchor i=0)
    effectiveInput sym first d = MarkerMove.direction (MarkerMove.anchor i)
      (MarkerMove.anchor (MarkerMove.inputNext w.length i d)) ∧
    nextLeft sym first d = decide (MarkerMove.inputNext w.length i d=0) := by
  dsimp only
  have ends := scan_ends w i fit
  have same {x y : Nat} (h : x = y) : TapeMachine.Motion.stay = MarkerMove.direction x y := by
    simp only [MarkerMove.direction,ite_eq_left h]
  have back {x y : Nat} (h : y < x) : TapeMachine.Motion.left = MarkerMove.direction x y := by
    simp only [MarkerMove.direction,ite_eq_right (show x ≠ y by omega),ite_eq_right (show ¬x < y by omega)]
  have ahead {x y : Nat} (h : x < y) : TapeMachine.Motion.right = MarkerMove.direction x y := by
    simp only [MarkerMove.direction,ite_eq_right (show x ≠ y by omega),ite_eq_left h]
  have yes {j : Nat} (h : j = 0) : true = decide (j = 0) := by simp [h]
  have no {j : Nat} (h : j ≠ 0) : false = decide (j = 0) := by simp [h]
  cases hs : TapeMachine.scanInput w i with
  | leftEnd =>
    have hi := ends.1.mp hs
    subst i
    cases d <;> simp [effectiveInput,nextLeft,MarkerMove.direction,MarkerMove.anchor,
      MarkerMove.inputNext,TapeMachine.shift]
  | rightEnd =>
    have hi := ends.2.mp hs
    by_cases firstPos : i ≤ 1
    · have hz : MarkerMove.anchor i = 0 := by unfold MarkerMove.anchor; omega
      have flag : decide (MarkerMove.anchor i = 0) = true := by simp [hz]
      rw [flag]
      cases d with
      | left =>
        refine ⟨same ?_, yes ?_⟩ <;>
          simp only [MarkerMove.anchor,MarkerMove.inputNext,TapeMachine.shift] <;> omega
      | stay =>
        refine ⟨same ?_, no ?_⟩ <;>
          simp only [MarkerMove.anchor,MarkerMove.inputNext,TapeMachine.shift] <;> omega
      | right =>
        refine ⟨same ?_, no ?_⟩ <;>
          simp only [MarkerMove.anchor,MarkerMove.inputNext,TapeMachine.shift] <;> omega
    · have hz : MarkerMove.anchor i ≠ 0 := by unfold MarkerMove.anchor; omega
      have flag : decide (MarkerMove.anchor i = 0) = false := by simp [hz]
      rw [flag]
      cases d with
      | left =>
        refine ⟨back ?_, no ?_⟩ <;>
          simp only [MarkerMove.anchor,MarkerMove.inputNext,TapeMachine.shift] <;> omega
      | stay =>
        refine ⟨same ?_, no ?_⟩ <;>
          simp only [MarkerMove.anchor,MarkerMove.inputNext,TapeMachine.shift] <;> omega
      | right =>
        refine ⟨same ?_, no ?_⟩ <;>
          simp only [MarkerMove.anchor,MarkerMove.inputNext,TapeMachine.shift] <;> omega
  | token t =>
    have hl : i ≠ 0 := by
      intro hz
      have hh := hs.symm.trans (ends.1.mpr hz)
      cases hh
    have hr : i ≠ w.length+1 := by
      intro hz
      have hh := hs.symm.trans (ends.2.mpr hz)
      cases hh
    by_cases firstPos : i ≤ 1
    · have hz : MarkerMove.anchor i = 0 := by unfold MarkerMove.anchor; omega
      have flag : decide (MarkerMove.anchor i = 0) = true := by simp [hz]
      rw [flag]
      cases d with
      | left =>
        refine ⟨same ?_, yes ?_⟩ <;>
          simp only [MarkerMove.anchor,MarkerMove.inputNext,TapeMachine.shift] <;> omega
      | stay =>
        refine ⟨same ?_, no ?_⟩ <;>
          simp only [MarkerMove.anchor,MarkerMove.inputNext,TapeMachine.shift] <;> omega
      | right =>
        refine ⟨ahead ?_, no ?_⟩ <;>
          simp only [MarkerMove.anchor,MarkerMove.inputNext,TapeMachine.shift] <;> omega
    · have hz : MarkerMove.anchor i ≠ 0 := by unfold MarkerMove.anchor; omega
      have flag : decide (MarkerMove.anchor i = 0) = false := by simp [hz]
      rw [flag]
      cases d with
      | left =>
        refine ⟨back ?_, no ?_⟩ <;>
          simp only [MarkerMove.anchor,MarkerMove.inputNext,TapeMachine.shift] <;> omega
      | stay =>
        refine ⟨same ?_, no ?_⟩ <;>
          simp only [MarkerMove.anchor,MarkerMove.inputNext,TapeMachine.shift] <;> omega
      | right =>
        refine ⟨ahead ?_, no ?_⟩ <;>
          simp only [MarkerMove.anchor,MarkerMove.inputNext,TapeMachine.shift] <;> omega

def go {n : Nat} (r : Reg n) (v : Option Bool) (d : TapeMachine.Motion) : TapeMachine.Action (capacity n) :=
  .move (packReg r) v .stay d

/-- Replace a routine's halt by its continuation and embed its moving states
in the controller. Every service used here holds the physical input head. -/
def resume {n k : Nat} (inside : Fin k → Reg n) (exit : Bool → TapeMachine.Action (capacity n)) :
    TapeMachine.Action k → TapeMachine.Action (capacity n)
  | .halt b => exit b
  | .move q v di dw => .move (packReg (inside q)) v di dw

def small {n : Nat} (h : 0<n) (i : Nat) : Fin n := ⟨i%n,Nat.mod_lt _ h⟩

def selected (p : TapeMachine.Program) (r : Reg p.states) : TapeMachine.Action p.states :=
  match decoded r.symbol with
  | some sym => p.transition r.state sym r.saved
  | none => .halt false

/-- The program counter indexes the following services. 0–4 acquire the two
symbols. 5–8 restore and move the input marker. 9 tests work origin. 10–13
return to the work marker, write its payload, and move it. -/
def control (p : TapeMachine.Program) (r : Reg p.states) (v : Option Bool) :
    TapeMachine.Action (capacity p.states) :=
  let advance := fun (pc : Fin 16) (d : TapeMachine.Motion) => go {r with pc := pc} v d
  let sym := (decoded r.symbol).getD .leftEnd
  match r.pc.val with
  | 0 => advance 1 .right
  | 1 => go {r with saved := v, pc := 2} v .left
  | 2 => if v = some false then go {r with pc := 4, symbol := entryState r.leftEnd} v .stay
         else advance 3 .left
  | 3 => advance 2 .left
  | 4 => match decoded r.symbol with
    | none => resume (fun u => {r with symbol := u}) (fun _ => .halt false) (symbolCode r.symbol v)
    | some s => match p.transition r.state s r.saved with
      | .halt _ => advance 10 .stay
      | .move .. => advance 5 .stay
  | 5 => if v = some false then go {r with pc := 7, micro := 0} v .stay else advance 6 .left
  | 6 => advance 5 .left
  | 7 => resume (fun u => {r with micro := small (by decide) u.val})
      (fun first => go {r with pc := 8, firstAnchor := first, micro := MarkerMove.phase 10} v .stay)
      (anchorCode (small (by decide) r.micro.val) v)
  | 8 => match selected p r with
    | .halt b => .halt b
    | .move _ _ di _ =>
      resume (fun u => {r with micro := u})
        (fun _ => go {r with pc := 9, micro := 0, leftEnd := nextLeft sym r.firstAnchor di} v .stay)
        (MarkerMove.command false (effectiveInput sym r.firstAnchor di) r.micro v)
  | 9 => resume (fun u => {r with micro := small (by decide) u.val})
      (fun origin => go {r with pc := 10, atOrigin := origin} v .stay)
      (originCode (small (by decide) r.micro.val) v)
  | 10 => if v = some true then
            match selected p r with
            | .halt b => .halt b
            | .move .. => advance 12 .right
          else advance 11 .right
  | 11 => advance 10 .right
  | 12 => match selected p r with
    | .halt b => .halt b
    | .move _ data _ _ => go {r with pc := 13, micro := MarkerMove.phase 10} data .left
  | 13 => match selected p r with
    | .halt b => .halt b
    | .move q _ _ dw =>
      resume (fun u => {r with micro := u}) (fun _ => go (ready q r.leftEnd) v .stay)
        (MarkerMove.command true (localMotion r.atOrigin dw) r.micro v)
  | _ => .halt false

def machine (p : TapeMachine.Program) : TapeMachine.Program where
  states := capacity p.states
  start := packReg (ready p.start true)
  transition s _ v := control p (unpackReg s) v

theorem dispatch (p : TapeMachine.Program) (r : Reg p.states) (input : TapeMachine.InputSymbol)
    (v : Option Bool) : (machine p).transition (packReg r) input v = control p r v := by
  simp only [machine,reg_inverse]

theorem selected_correct (p : TapeMachine.Program) (w : TapeMachine.Word)
    (r : Reg p.states) (i : Nat) (sym : decoded r.symbol = some (TapeMachine.scanInput w i)) :
    selected p r = p.transition r.state (TapeMachine.scanInput w i) r.saved := by
  simp only [selected,sym]

/-- The write at an odd payload cell changes exactly the selected logical cell. -/
theorem odd_store (a b x : Nat) (m : Memory) (v : Option Bool) :
    store (marked a b m) (2*x+1) v = marked a b (store m x v) := by
  funext i
  by_cases even : i%2=0
  · have hi : i=2*(i/2) := by omega
    generalize i/2 = j at hi
    rw [hi]
    simp only [store,ite_eq_right (show 2*j≠2*x+1 by omega),marker_cell]
  · have hi : i=2*(i/2)+1 := by omega
    generalize i/2 = j at hi
    rw [hi]
    simp only [store,payload_cell]
    by_cases h : j=x
    · subst j; simp
    · simp [h]

theorem write_layout (w : TapeMachine.Word) (work : Memory) (a j : Nat) (v : Option Bool) :
    let b := workBase w.length+j
    store (marked a b (splitMemory w work)) (2*b+1) v =
      marked a b (splitMemory w (store work j v)) := by
  dsimp only
  rw [odd_store]
  exact congrArg (marked a (workBase w.length+j)) (store_work _ _ _ _ _)

/-- Ordinary physical ticks from a controller snapshot. -/
def run (p : TapeMachine.Program) (src : TapeMachine.Word) :=
  execute (packReg (ready p.start true)) (fun s v => control p (unpackReg s) v) src

theorem run_two (p : TapeMachine.Program) (src : TapeMachine.Word) (c : TapeMachine.Config (capacity p.states)) :
    run p src 2 c = TapeMachine.tick (machine p) src (TapeMachine.tick (machine p) src c) := rfl

theorem run_add (p : TapeMachine.Program) (src : TapeMachine.Word) (s t : Nat)
    (c : TapeMachine.Config (capacity p.states)) : run p src (s+t) c = run p src t (run p src s c) :=
  chain s t c

def frame {n : Nat} (r : Reg n) (pos x time peak : Nat) (mem : Memory) :
    TapeMachine.Config (capacity n) := atCell (.inl (packReg r)) pos x time peak mem

/-- At the write phase a single controller tick commits the chosen ternary
payload and returns the head to the even work marker. -/
theorem commit_write (p : TapeMachine.Program) (src w : TapeMachine.Word) (r : Reg p.states)
    (work : Memory) (a j pos time peak : Nat) (q : Fin p.states) (data : Option Bool)
    (di dw : TapeMachine.Motion) (act : selected p r = .move q data di dw)
    (hp : pos ≤ src.length+1) (space : 2*(workBase w.length+j)+2 ≤ peak) :
    let b := workBase w.length+j
    TapeMachine.tick (machine p) src (frame {r with pc := 12} pos (2*b+1) time peak
      (marked a b (splitMemory w work))) =
      frame {r with pc := 13, micro := MarkerMove.phase 10} pos (2*b) (time+1) peak
        (marked a b (splitMemory w (store work j data))) := by
  let b := workBase w.length+j
  let mem := marked a b (splitMemory w work)
  let nxt := {r with pc := 13, micro := MarkerMove.phase 10}
  have rule (cell : Option Bool) : control p {r with pc := 12} cell = go nxt data .left := by
    change (match selected p r with
      | .halt ans => TapeMachine.Action.halt ans
      | .move _ z _ _ => go nxt z .left) = _
    rw [act]
  change TapeMachine.perform src (frame {r with pc := 12} pos (2*b+1) time peak mem)
    ((machine p).transition (packReg {r with pc := 12}) (TapeMachine.scanInput src pos) (mem (2*b+1))) = _
  rw [dispatch,rule]
  change frame nxt (min pos (src.length+1)) (2*b+1-1) (time+1)
    (max peak (2*b+1-1+1)) (store mem (2*b+1) data) = _
  have hpeak : 2*b+1 ≤ peak := by change 2*b+2 ≤ peak at space; omega
  rw [min_eq_left hp,show 2*b+1-1=2*b by omega,max_eq_left hpeak]
  exact congrArg (frame nxt pos (2*b) (time+1) peak) (write_layout w work a j data)

theorem advance (p : TapeMachine.Program) (src : TapeMachine.Word) (r s : Reg p.states)
    (pos x y time peak : Nat) (mem : Memory) (d : TapeMachine.Motion)
    (action : control p r (mem x) = go s (mem x) d)
    (hs : TapeMachine.shift x d = y) (hp : pos ≤ src.length+1) (room : y+1 ≤ peak) :
    TapeMachine.tick (machine p) src (frame r pos x time peak mem) =
      frame s pos y (time+1) peak mem := by
  change TapeMachine.perform src (frame r pos x time peak mem)
    ((machine p).transition (packReg r) (TapeMachine.scanInput src pos) (mem x)) = _
  rw [dispatch,action]
  change frame s (min pos (src.length+1)) (TapeMachine.shift x d) (time+1)
    (max peak (TapeMachine.shift x d+1)) (fun i => if i=x then mem x else mem i) = _
  rw [hs,min_eq_left hp,max_eq_left room,keep_cell]

theorem advance_peak (p : TapeMachine.Program) (src : TapeMachine.Word) (r s : Reg p.states)
    (pos x y time peak : Nat) (mem : Memory) (d : TapeMachine.Motion)
    (action : control p r (mem x) = go s (mem x) d)
    (hs : TapeMachine.shift x d = y) (hp : pos ≤ src.length+1) :
    TapeMachine.tick (machine p) src (frame r pos x time peak mem) =
      frame s pos y (time+1) (max peak (y+1)) mem := by
  change TapeMachine.perform src (frame r pos x time peak mem)
    ((machine p).transition (packReg r) (TapeMachine.scanInput src pos) (mem x)) = _
  rw [dispatch,action]
  change atCell (.inl (packReg s)) (min pos (src.length+1)) (TapeMachine.shift x d) (time+1)
    (max peak (TapeMachine.shift x d+1)) (fun i => if i=x then mem x else mem i) = _
  rw [hs,min_eq_left hp,keep_cell]; rfl

def seeking {n : Nat} (q : Fin n) (l : Bool) (v : Option Bool) (pc : Fin 16) : Reg n :=
  {(ready q l) with pc := pc, saved := v}

theorem seek_left (p : TapeMachine.Program) (src : TapeMachine.Word) (q : Fin p.states)
    (l : Bool) (v : Option Bool) (m : Memory) (a b pos peak d time : Nat)
    (hp : pos ≤ src.length+1) (room : 2*(a+d)+1 ≤ peak) :
    let mem := marked a b m
    run p src (2*d) (frame (seeking q l v 2) pos (2*(a+d)) time peak mem) =
      frame (seeking q l v 2) pos (2*a) (time+2*d) peak mem := by
  dsimp only
  let mem := marked a b m
  induction d generalizing time with
  | zero => simp only [Nat.mul_zero,Nat.add_zero,run,execute]
  | succ d ih =>
    let x := a+d
    have miss : mem (2*(x+1)) ≠ some false := before_input a b (x+1) m (by dsimp [x]; omega)
    have fst := advance p src (seeking q l v 2) (seeking q l v 3) pos (2*(x+1)) (2*x+1) time peak mem
      .left (ite_eq_right miss) (by change 2*(x+1)-1=2*x+1; omega) hp (by dsimp [x]; omega)
    have snd := advance p src (seeking q l v 3) (seeking q l v 2) pos (2*x+1) (2*x) (time+1) peak mem
      .left rfl (by change 2*x+1-1=2*x; omega) hp (by dsimp [x]; omega)
    have two : run p src 2 (frame (seeking q l v 2) pos (2*(x+1)) time peak mem) =
        frame (seeking q l v 2) pos (2*x) (time+2) peak mem := by
      rw [run_two,fst,snd]
    have rest := ih (time := time+2) (by omega)
    have position : a+(d+1) = x+1 := by dsimp only [x]; omega
    rw [show 2*(d+1)=2+2*d by omega,run_add p src 2 (2*d),position]
    change run p src (2*d) (run p src 2
      (frame (seeking q l v 2) pos (2*(x+1)) time peak mem)) = _
    rw [two]
    exact rest.trans (congrArg (fun t => frame (seeking q l v 2) pos (2*a) t peak mem)
      (Nat.add_assoc time 2 (2*d)))

def reading {n : Nat} (r : Reg n) (s : Fin 66) := {r with pc := 4, symbol := s}

theorem acquire (p : TapeMachine.Program) (src w : TapeMachine.Word) (q : Fin p.states)
    (work : Memory) (i j pos time peak : Nat) (fit : i ≤ w.length+1) (hp : pos ≤ src.length+1)
    (room : 2*(workBase w.length+j)+1 ≤ peak) :
    let a := MarkerMove.anchor i
    let b := workBase w.length+j
    let l := decide (i=0)
    let mem := marked a b (splitMemory w work)
    run p src (2+2*(b-a)+1) (frame (ready q l) pos (2*b) time peak mem) =
      frame (reading (seeking q l (work j) 2) (entryState l)) pos (2*a)
        (time+(2+2*(b-a)+1)) (max peak (2*b+2)) mem := by
  let a := MarkerMove.anchor i
  let b := workBase w.length+j
  let l := decide (i=0)
  let mem := marked a b (splitMemory w work)
  have sep : a<b := by dsimp [a,b,MarkerMove.anchor,workBase]; omega
  let pk := max peak (2*b+2)
  have room' : 2*b+2 ≤ pk := le_max_right _ _
  have workCell : mem (2*b+1) = work j := by
    unfold mem
    rw [payload_cell]
    exact read_work _ _ _ _
  have tag : mem (2*a) = some false := by
    unfold mem
    rw [marker_cell]; simp [flag]
  have fst := advance_peak p src (ready q l) ({(ready q l) with pc := 1}) pos (2*b) (2*b+1)
    time peak mem .right rfl rfl hp
  have snd := advance p src ({(ready q l) with pc := 1}) (seeking q l (work j) 2)
    pos (2*b+1) (2*b) (time+1) pk mem .left (by rw [workCell]; rfl)
    (by change 2*b+1-1=2*b; omega) hp (room.trans (le_max_left _ _))
  have two : run p src 2 (frame (ready q l) pos (2*b) time peak mem) =
      frame (seeking q l (work j) 2) pos (2*b) (time+2) pk mem := by
    rw [run_two,fst,snd]
  have travel := seek_left p src q l (work j) (splitMemory w work) a b pos pk (b-a)
    (time+2) hp (by omega)
  dsimp only at travel
  rw [show a+(b-a)=b by omega] at travel
  have enter := advance p src (seeking q l (work j) 2)
    (reading (seeking q l (work j) 2) (entryState l)) pos (2*a) (2*a) (time+2+2*(b-a)) pk mem
    .stay (by simp [control,seeking,reading,ready,tag]) rfl hp (by omega)
  change run p src (2+2*(b-a)+1) (frame (ready q l) pos (2*b) time peak mem) = _
  rw [run_add p src (2+2*(b-a)) 1,run_add p src 2 (2*(b-a)),two,travel]
  have clockEq : time+2+2*(b-a)+1 = time+(2+2*(b-a)+1) := by omega
  exact enter.trans (congrArg
    (fun t => frame (reading (seeking q l (work j) 2) (entryState l)) pos (2*a) t pk mem)
    clockEq)

def liftConfig {n k : Nat} (ι : Fin k → Fin n) (c : TapeMachine.Config k) : TapeMachine.Config n :=
  ⟨c.control.map ι id,c.inputPos,c.workPos,c.tape,c.clock,c.peak⟩

def liftAction {n k : Nat} (ι : Fin k → Fin n) : TapeMachine.Action k → TapeMachine.Action n
  | .halt b => .halt b
  | .move s v di dw => .move (ι s) v di dw

theorem lift_perform {n k : Nat} (ι : Fin k → Fin n) (src : TapeMachine.Word)
    (c : TapeMachine.Config k) (act : TapeMachine.Action k) :
    TapeMachine.perform src (liftConfig ι c) (liftAction ι act) =
      liftConfig ι (TapeMachine.perform src c act) := by cases act <;> rfl

def stopped {k : Nat} : TapeMachine.Action k → Bool
  | .halt _ => true
  | .move .. => false

theorem internal_empty (u : Fin 32) (h : 0<u.val ∧ u.val<16) : result u = none := by
  obtain ⟨i,bound⟩ := u
  change (0 < i ∧ i < 16) at h
  obtain ⟨lo,hi⟩ := h
  interval_cases i <;> rfl

theorem decoded_stops : ∀ (q : Fin 66) (v : Option Bool),
    (decoded q).isSome = true → stopped (symbolCode q v) = true := by
  intro q v h
  by_cases low : q.val < 32
  · let u : Fin 32 := ⟨q.val,low⟩
    have hd : (result u).isSome = true := by
      simpa only [decoded,dite_eq_left low,u] using h
    have inactive : ¬(0 < q.val ∧ q.val < 16) := by
      intro live
      rw [internal_empty u live] at hd
      cases hd
    simp only [symbolCode,dite_eq_left low,ite_eq_right inactive,stopped]
  · by_cases last : q.val = 65
    · simp only [symbolCode,dite_eq_right low,dite_eq_right (show ¬q.val<64 by omega),
        ite_eq_right (show q.val≠64 by omega),stopped]
    · have impossible : (none : Option TapeMachine.InputSymbol).isSome = true := by
        simpa only [decoded,dite_eq_right low,ite_eq_right last] using h
      cases impossible

theorem reader_dispatch (p : TapeMachine.Program) (r : Reg p.states) (s : Fin 66) (v : Option Bool) :
    control p (reading r s) v =
      match decoded s with
      | none => resume (fun u => reading r u) (fun _ => .halt false) (symbolCode s v)
      | some sym => match p.transition r.state sym r.saved with
        | .halt _ => go {(reading r s) with pc := 10} v .stay
        | .move .. => go {(reading r s) with pc := 5} v .stay := rfl

theorem embedded_read_move (p : TapeMachine.Program) (r : Reg p.states) (s t : Fin 66)
    (v z : Option Bool) (di dw : TapeMachine.Motion) (h : symbolCode s v = .move t z di dw) :
    control p (reading r s) v = .move (packReg (reading r t)) z di dw := by
  cases hs : decoded s with
  | none =>
    rw [reader_dispatch,hs]
    simp only [h,resume]
  | some sym =>
    have stop := decoded_stops s v (by rw [hs]; rfl)
    rw [h] at stop
    cases stop

theorem terminal_run {n : Nat} (entry : Fin n) (code : Service n) (src : TapeMachine.Word)
    (b : Bool) (pos addr time peak : Nat) (mem : Memory) (t : Nat) :
    execute entry code src t (atCell (.inr b) pos addr time peak mem) =
      atCell (.inr b) pos addr time peak mem := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- A service path ending in live control consists entirely of moving
instructions. Such paths embed exactly, even when the enclosing controller
replaces the service's eventual halt by a new instruction. -/
theorem live_path {k n : Nat} (entry : Fin k) (code : Service k) (outer : Fin n) (body : Service n)
    (ι : Fin k → Fin n) (src : TapeMachine.Word)
    (commute : ∀ q v t z di dw, code q v = .move t z di dw →
      body (ι q) v = .move (ι t) z di dw)
    (ticks : Nat) (c e : TapeMachine.Config k) (live : ∃ q, e.control = .inl q)
    (path : execute entry code src ticks c = e) :
    execute outer body src ticks (liftConfig ι c) = liftConfig ι e := by
  induction ticks generalizing c with
  | zero => exact congrArg (liftConfig ι) path
  | succ t ih =>
    rcases c with ⟨ctl,pos,x,mem,time,peak⟩
    cases ctl with
    | inr b =>
      change execute entry code src (t+1) (atCell (.inr b) pos x time peak mem) = e at path
      rw [terminal_run] at path
      obtain ⟨q,hq⟩ := live
      rw [←path] at hq
      cases hq
    | inl q =>
      let c := atCell (.inl q) pos x time peak mem
      cases act : code q (mem x) with
      | halt b =>
        change execute entry code src t (TapeMachine.perform src c (code q (mem x))) = e at path
        rw [act] at path
        change execute entry code src t (atCell (.inr b) pos x (time+1) peak mem) = e at path
        rw [terminal_run] at path
        obtain ⟨q',hq⟩ := live
        rw [←path] at hq
        cases hq
      | move t' z di dw =>
        change execute entry code src t (TapeMachine.perform src c (code q (mem x))) = e at path
        rw [act] at path
        change execute outer body src t (TapeMachine.perform src (liftConfig ι c)
          (body (ι q) (mem x))) = _
        rw [commute q (mem x) t' z di dw act]
        have hp := lift_perform ι src c (.move t' z di dw)
        change TapeMachine.perform src (liftConfig ι c) (.move (ι t') z di dw) = _ at hp
        rw [hp]
        exact ih _ path

theorem fetch_action (p : TapeMachine.Program) (w src : TapeMachine.Word) (q : Fin p.states)
    (work : Memory) (i j pos time peak : Nat) (fit : i ≤ w.length+1) (hp : pos ≤ src.length+1)
    (room : 2*(workBase w.length+j)+1 ≤ peak) :
    let a := MarkerMove.anchor i
    let b := workBase w.length+j
    let l := decide (i=0)
    let mem := marked a b (splitMemory w work)
    let sym := TapeMachine.scanInput w i
    let ticks := 2+2*(b-a)+1+symbolTicks sym
    ∃ s : Fin 66, ∃ addr : Nat, decoded s = some sym ∧
      selected p (reading (seeking q l (work j) 2) s) = p.transition q sym (work j) ∧
      run p src ticks (frame (ready q l) pos (2*b) time peak mem) =
        frame (reading (seeking q l (work j) 2) s) pos addr (time+ticks) (max peak (2*b+2)) mem := by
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
  obtain ⟨s,addr,ok,path⟩ := input_symbol src w work i j pos (time+t) pk fit hp (by change 2*b+1 ≤ pk; omega)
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
  refine ⟨s,addr,ok,selected_correct p w (reading r s) i ok,?_⟩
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
end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller
