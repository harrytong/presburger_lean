module

public import PresburgerMarkedWriter

/-! Read a complete symbol from the marked split tape. The same controller
can enter with its saved left-end flag. Separate physical probes supply the
first-anchor test and the simulated work-origin test needed for head moves. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead

abbrev Service (n : Nat) := Fin n → Option Bool → TapeMachine.Action n

def device {n : Nat} (entry : Fin n) (code : Service n) : TapeMachine.Program where
  states := n
  start := entry
  transition q _ v := code q v

def atCell {n : Nat} (ctl : Sum (Fin n) Bool) (pos addr time peak : Nat) (m : Memory) :
    TapeMachine.Config n := ⟨ctl,pos,addr,m,time,peak⟩

def execute {n : Nat} (entry : Fin n) (code : Service n) (src : TapeMachine.Word) :
    Nat → TapeMachine.Config n → TapeMachine.Config n
  | 0, c => c
  | k+1, c => execute entry code src k (TapeMachine.tick (device entry code) src c)

theorem execute_two {n : Nat} (entry : Fin n) (code : Service n) (src : TapeMachine.Word)
    (c : TapeMachine.Config n) :
    execute entry code src 2 c = TapeMachine.tick (device entry code) src
      (TapeMachine.tick (device entry code) src c) := rfl

theorem chain {n : Nat} {entry : Fin n} {code : Service n} {src : TapeMachine.Word}
    (s t : Nat) (c : TapeMachine.Config n) :
    execute entry code src (s+t) c = execute entry code src t (execute entry code src s c) := by
  induction s generalizing c with
  | zero => simp only [Nat.zero_add,execute]
  | succ s ih => simpa only [Nat.succ_add,execute] using ih (TapeMachine.tick (device entry code) src c)

private theorem step_then {n : Nat} {entry : Fin n} {code : Service n} {src : TapeMachine.Word}
    (k : Nat) {c d e : TapeMachine.Config n}
    (first : TapeMachine.tick (device entry code) src c = d)
    (rest : execute entry code src k d = e) : execute entry code src (k+1) c = e :=
  (congrArg (execute entry code src k) first).trans rest

private theorem join_runs {n : Nat} {entry : Fin n} {code : Service n} {src : TapeMachine.Word}
    (s t : Nat) {c d e : TapeMachine.Config n}
    (first : execute entry code src s c = d) (rest : execute entry code src t d = e) :
    execute entry code src (s+t) c = e :=
  (chain (entry := entry) (code := code) (src := src) s t c).trans
    ((congrArg (execute entry code src t) first).trans rest)

theorem move {n : Nat} (entry : Fin n) (code : Service n) (src : TapeMachine.Word)
    (m : Memory) (q r : Fin n) (pos x y time peak : Nat) (d : TapeMachine.Motion)
    (action : code q (m x) = .move r (m x) .stay d)
    (shifted : TapeMachine.shift x d = y) (hp : pos ≤ src.length+1) (room : y+1 ≤ peak) :
    TapeMachine.tick (device entry code) src (atCell (.inl q) pos x time peak m) =
      atCell (.inl r) pos y (time+1) peak m := by
  change TapeMachine.perform src (atCell (.inl q) pos x time peak m) (code q (m x)) = _
  rw [action]
  change atCell (.inl r) (min pos (src.length+1)) (TapeMachine.shift x d) (time+1)
    (max peak (TapeMachine.shift x d+1)) (fun i => if i=x then m x else m i) = _
  rw [shifted,min_eq_left hp,max_eq_left room,keep_cell]

def boundaryState (q : Fin 32) : Fin 66 := ⟨q.val,by have := q.isLt; omega⟩
def sampleState (q : Fin 32) : Fin 66 := ⟨32+q.val,by have := q.isLt; omega⟩

def symbolCode (s : Fin 66) (v : Option Bool) : TapeMachine.Action 66 :=
  if h : s.val < 32 then
    let q : Fin 32 := ⟨s.val,h⟩
    if 0 < q.val ∧ q.val < 16 then .move (sampleState q) v .stay .right
    else .halt (result q).isSome
  else if h' : s.val < 64 then
    let q : Fin 32 := ⟨s.val-32,by omega⟩
    match v with
    | some b => .move (boundaryState (child q b)) v .stay .right
    | none => if q.val = 1 then .move (boundaryState 0) none .stay .right else .halt false
  else if s.val = 64 then .move 65 v .stay .stay else .halt true

def entryState (leftEnd : Bool) : Fin 66 := if leftEnd then 64 else boundaryState 1

def decoded (s : Fin 66) : Option TapeMachine.InputSymbol :=
  if h : s.val < 32 then result ⟨s.val,h⟩ else if s.val = 65 then some .leftEnd else none

theorem decoded_boundary (q : Fin 32) : decoded (boundaryState q) = result q := by
  simp [decoded,boundaryState,q.isLt]

theorem begin_bit (q : Fin 32) (v : Option Bool) (h : 0 < q.val ∧ q.val < 16) :
    symbolCode (boundaryState q) v = .move (sampleState q) v .stay .right := by
  simp [symbolCode,boundaryState,q.isLt,h]

theorem sample_bit (q : Fin 32) (b : Bool) :
    symbolCode (sampleState q) (some b) =
      .move (boundaryState (child q b)) (some b) .stay .right := by
  have h := q.isLt
  simp [symbolCode,sampleState,show ¬32+q.val<32 by omega,
    show 32+q.val<64 by omega,show 32+q.val-32=q.val by omega]

theorem bit_pair (src : TapeMachine.Word) (m : Memory) (q : Fin 32)
    (pos x time peak : Nat) (b : Bool) (h : 0 < q.val ∧ q.val < 16)
    (hp : pos ≤ src.length+1) (room : 2*(x+1)+1 ≤ peak) (bit : m (2*x+1) = some b) :
    execute (entryState false) symbolCode src 2 (atCell (.inl (boundaryState q)) pos (2*x) time peak m) =
      atCell (.inl (boundaryState (child q b))) pos (2*(x+1)) (time+2) peak m := by
  have fst := move (entryState false) symbolCode src m _ _ pos (2*x) (2*x+1) time peak
    .right (begin_bit q _ h) rfl hp (by omega)
  have action : symbolCode (sampleState q) (m (2*x+1)) =
      .move (boundaryState (child q b)) (m (2*x+1)) .stay .right := by
    simpa only [bit] using sample_bit q b
  have snd := move (entryState false) symbolCode src m (sampleState q) (boundaryState (child q b))
    pos (2*x+1) (2*(x+1)) (time+1) peak .right action
    (by change 2*x+1+1 = 2*(x+1); omega) hp room
  exact step_then (entry := entryState false) (code := symbolCode) (src := src) 1 fst snd

theorem four_pairs (src : TapeMachine.Word) (m : Memory) (pos x time peak : Nat)
    (a b c d : Bool) (hp : pos ≤ src.length+1) (room : 2*(x+4)+1 ≤ peak)
    (h0 : m (2*x+1) = some a) (h1 : m (2*(x+1)+1) = some b)
    (h2 : m (2*(x+2)+1) = some c) (h3 : m (2*(x+3)+1) = some d) :
    execute (entryState false) symbolCode src 8 (atCell (.inl (boundaryState 1)) pos (2*x) time peak m) =
      atCell (.inl (boundaryState (leaf a b c d))) pos (2*(x+4)) (time+8) peak m := by
  have s0 := bit_pair src m 1 pos x time peak a (by decide) hp (by omega) h0
  have s1 := bit_pair src m (child 1 a) pos (x+1) (time+2) peak b
    (by cases a <;> decide) hp (by omega) h1
  have s2 := bit_pair src m (child (child 1 a) b) pos (x+2) (time+4) peak c
    (by cases a <;> cases b <;> decide) hp (by omega) h2
  have s3 := bit_pair src m (child (child (child 1 a) b) c) pos (x+3) (time+6) peak d
    (by cases a <;> cases b <;> cases c <;> decide) hp (by omega) h3
  rw [chain 2 6,s0,chain 2 4,s1,chain 2 2,s2]
  exact s3

def splitMemory (w : TapeMachine.Word) (work : Memory) : Memory :=
  joinTape (workBase w.length) (image (bits w)) work

theorem input_payload (w : TapeMachine.Word) (work : Memory) (i : Nat) (h : i ≤ 4*w.length) :
    splitMemory w work i = image (bits w) i := by
  exact ite_eq_left (show i < workBase w.length by unfold workBase; omega)

theorem token (src pre tail : TapeMachine.Word) (t : Encoding.Token) (work : Memory)
    (j pos time peak : Nat) (hp : pos ≤ src.length+1) (room : 2*(4*pre.length+4)+1 ≤ peak) :
    let w := pre ++ t :: tail
    let x := 4*pre.length
    let m := marked x (workBase w.length+j) (splitMemory w work)
    ∃ q : Fin 66, decoded q = some (.token t) ∧
      execute (entryState false) symbolCode src 8 (atCell (.inl (entryState false)) pos (2*x) time peak m) =
        atCell (.inl q) pos (2*(x+4)) (time+8) peak m := by
  dsimp only
  let z := (ComputabilityFoundation.tokenToFin t).val
  refine ⟨boundaryState (leaf (z.testBit 0) (z.testBit 1) (z.testBit 2) (z.testBit 3)),?_,?_⟩
  · rw [decoded_boundary]; exact token_result t
  have get (i : Nat) (hi : i<4) : marked (4*pre.length) (workBase (pre ++ t::tail).length+j)
      (splitMemory (pre ++ t::tail) work) (2*(4*pre.length+i)+1) = image (bits (t::tail)) i := by
    rw [payload_cell,input_payload _ _ _ (by simp only [List.length_append,List.length_cons]; omega),
      bits_append,← bits_length pre,image_skip]
  exact four_pairs src _ pos _ time peak _ _ _ _ hp room
    (get 0 (by decide)) (get 1 (by decide)) (get 2 (by decide)) (get 3 (by decide))

theorem delimiter (src w : TapeMachine.Word) (work : Memory) (j pos time peak : Nat)
    (hp : pos ≤ src.length+1) (room : 2*(4*w.length+1)+1 ≤ peak) :
    let x := 4*w.length
    let m := marked x (workBase w.length+j) (splitMemory w work)
    decoded (boundaryState 0) = some .rightEnd ∧
      execute (entryState false) symbolCode src 2 (atCell (.inl (entryState false)) pos (2*x) time peak m) =
        atCell (.inl (boundaryState 0)) pos (2*(x+1)) (time+2) peak m := by
  dsimp only
  refine ⟨rfl,?_⟩
  let x := 4*w.length
  let m := marked x (workBase w.length+j) (splitMemory w work)
  have blank : m (2*x+1) = none := by
    unfold m
    rw [payload_cell,input_payload _ _ _ (Nat.le_refl _)]
    simpa only [x,bits_length] using image_end (bits w)
  have fst := move (entryState false) symbolCode src m (boundaryState 1) _ pos (2*x) (2*x+1)
    time peak .right (begin_bit 1 _ (by decide)) rfl hp (by change 2*(4*w.length)+1+1 ≤ peak; omega)
  change execute (entryState false) symbolCode src 2
    (atCell (.inl (boundaryState 1)) pos (2*x) time peak m) =
    atCell (.inl (boundaryState 0)) pos (2*(x+1)) (time+2) peak m
  have action : symbolCode (sampleState 1) (m (2*x+1)) =
      .move (boundaryState 0) (m (2*x+1)) .stay .right := by
    simpa only [blank] using (show symbolCode (sampleState 1) none =
      .move (boundaryState 0) none .stay .right from rfl)
  have snd := move (entryState false) symbolCode src m (sampleState 1) (boundaryState 0)
    pos (2*x+1) (2*(x+1)) (time+1) peak .right action
    (by change 2*x+1+1 = 2*(x+1); omega) hp room
  exact step_then (entry := entryState false) (code := symbolCode) (src := src) 1 fst snd

theorem left_end (src : TapeMachine.Word) (m : Memory) (pos time peak : Nat)
    (hp : pos ≤ src.length+1) (room : 1 ≤ peak) :
    decoded 65 = some .leftEnd ∧
      execute (entryState true) symbolCode src 1 (atCell (.inl (entryState true)) pos 0 time peak m) =
        atCell (.inl 65) pos 0 (time+1) peak m := by
  refine ⟨rfl,?_⟩
  exact move (entryState true) symbolCode src m (entryState true) (65 : Fin 66) pos 0 0 time peak .stay rfl rfl hp room

def symbolTicks : TapeMachine.InputSymbol → Nat
  | .leftEnd => 1
  | .rightEnd => 2
  | .token _ => 8

theorem split_at (w : TapeMachine.Word) (r : Nat) (h : r ≤ w.length) :
    ∃ pre tail : TapeMachine.Word, w=pre++tail ∧ r=pre.length := by
  induction w generalizing r with
  | nil =>
    have hr : r=0 := by simpa using h
    exact ⟨[],[],rfl,hr⟩
  | cons t w ih =>
    cases r with
    | zero => exact ⟨[],t::w,rfl,rfl⟩
    | succ r =>
      obtain ⟨pre,tail,eqn,len⟩ := ih r (by simp only [List.length_cons] at h; omega)
      exact ⟨t::pre,tail,congrArg (List.cons t) eqn,congrArg Nat.succ len⟩

/-- Every reachable logical input position returns the ordinary scanner's
symbol in finite control. The saved flag is needed only at logical zero. -/
theorem input_symbol (src w : TapeMachine.Word) (work : Memory) (i j pos time peak : Nat)
    (fit : i ≤ w.length+1) (hp : pos ≤ src.length+1) (room : 2*(workBase w.length+j)+1 ≤ peak) :
    let a := MarkerMove.anchor i
    let m := marked a (workBase w.length+j) (splitMemory w work)
    let entry := entryState (decide (i=0))
    let sym := TapeMachine.scanInput w i
    ∃ q : Fin 66, ∃ addr : Nat, decoded q = some sym ∧
      execute entry symbolCode src (symbolTicks sym) (atCell (.inl entry) pos (2*a) time peak m) =
        atCell (.inl q) pos addr (time+symbolTicks sym) peak m := by
  dsimp only
  cases i with
  | zero =>
    refine ⟨65,0,?_⟩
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
      refine ⟨boundaryState 0,2*(4*pre.length+1),?_⟩
      apply delimiter src pre work j pos time peak hp
      unfold workBase at room
      omega
    | cons t tail =>
      have hs : TapeMachine.scanInput (pre++t::tail) (pre.length+1) = .token t := scan_suffix pre (t::tail)
      rw [hs]
      obtain ⟨q,hq,run⟩ := token src pre tail t work j pos time peak hp (by
        simp only [workBase,List.length_append,List.length_cons] at room
        omega)
      exact ⟨q,2*(4*pre.length+4),hq,run⟩

theorem halt {n : Nat} (entry : Fin n) (code : Service n) (src : TapeMachine.Word)
    (m : Memory) (q : Fin n) (pos x time peak : Nat) (v : Bool) (h : code q (m x) = .halt v) :
    TapeMachine.tick (device entry code) src (atCell (.inl q) pos x time peak m) =
      atCell (.inr v) pos x (time+1) peak m := by
  change TapeMachine.perform src (atCell (.inl q) pos x time peak m) (code q (m x)) = _
  exact congrArg (TapeMachine.perform src (atCell (.inl q) pos x time peak m)) h

/-- Two left moves leave the head at zero there. At a positive anchor they
land on a different even marker cell. Return to the original anchor. -/
def anchorCode (q : Fin 5) (v : Option Bool) : TapeMachine.Action 5 :=
  match q.val with
  | 0 => .move 1 v .stay .left
  | 1 => .move 2 v .stay .left
  | 2 => if v = some false then .halt true else .move 3 v .stay .right
  | 3 => .move 4 v .stay .right
  | _ => .halt false

theorem anchor_probe (src : TapeMachine.Word) (m : Memory) (a b pos time peak : Nat)
    (hp : pos ≤ src.length+1) (room : 2*a+1 ≤ peak) :
    let cost := if a=0 then 3 else 5
    execute 0 anchorCode src cost (atCell (.inl 0) pos (2*a) time peak (marked a b m)) =
      atCell (.inr (decide (a=0))) pos (2*a) (time+cost) peak (marked a b m) := by
  cases a with
  | zero =>
    let mem := marked 0 b m
    have tag : mem 0 = some false := by
      change marked 0 b m (2*0) = _
      rw [marker_cell]; simp [flag]
    have u := move 0 anchorCode src mem 0 1 pos 0 0 time peak .left rfl rfl hp room
    have v := move 0 anchorCode src mem 1 2 pos 0 0 (time+1) peak .left rfl rfl hp room
    have found : anchorCode 2 (mem 0) = .halt true := congrArg (anchorCode 2) tag
    have z := halt 0 anchorCode src mem 2 pos 0 (time+2) peak true found
    change execute 0 anchorCode src 3 (atCell (.inl 0) pos 0 time peak mem) =
      atCell (.inr true) pos 0 (time+3) peak mem
    exact step_then 2 u (step_then 1 v z)
  | succ j =>
    let mem := marked (j+1) b m
    have miss : mem (2*j) ≠ some false := before_input _ _ _ _ (by omega)
    have u := move 0 anchorCode src mem 0 1 pos (2*(j+1)) (2*j+1) time peak .left rfl
      (by change 2*(j+1)-1=2*j+1; omega) hp (by omega)
    have v := move 0 anchorCode src mem 1 2 pos (2*j+1) (2*j) (time+1) peak .left rfl
      (by change 2*j+1-1=2*j; omega) hp (by omega)
    have x := move 0 anchorCode src mem 2 3 pos (2*j) (2*j+1) (time+2) peak .right
      (ite_eq_right miss) rfl hp (by omega)
    have y := move 0 anchorCode src mem 3 4 pos (2*j+1) (2*(j+1)) (time+3) peak .right rfl
      (by change 2*j+1+1=2*(j+1); omega) hp room
    have z := halt 0 anchorCode src mem 4 pos (2*(j+1)) (time+4) peak false rfl
    exact step_then 4 u (step_then 3 v (step_then 2 x (step_then 1 y z)))

theorem first_anchor (i : Nat) : MarkerMove.anchor i = 0 ↔ i ≤ 1 := by
  unfold MarkerMove.anchor
  omega

/-- Scan odd payloads up to the input delimiter. The even cell immediately
after it is the marker slot of simulated work cell zero. -/
def originCode (q : Fin 3) (v : Option Bool) : TapeMachine.Action 3 :=
  match q.val with
  | 0 => .move 1 v .stay .right
  | 1 => .move (if v.isSome then 0 else 2) v .stay .right
  | _ => .halt (decide (v = some true))

theorem payload_pair (src : TapeMachine.Word) (m : Memory) (pos x time peak : Nat)
    (hp : pos ≤ src.length+1) (room : 2*(x+1)+1 ≤ peak) :
    execute 0 originCode src 2 (atCell (.inl 0) pos (2*x) time peak m) =
      atCell (.inl (if (m (2*x+1)).isSome then 0 else 2)) pos (2*(x+1)) (time+2) peak m := by
  have u := move 0 originCode src m 0 1 pos (2*x) (2*x+1) time peak .right rfl rfl hp (by omega)
  refine step_then 1 u ?_
  exact move 0 originCode src m 1 (if (m (2*x+1)).isSome then 0 else 2)
    pos (2*x+1) (2*(x+1)) (time+1) peak .right rfl
    (by change 2*x+1+1=2*(x+1); omega) hp room

theorem cross_payloads (src : TapeMachine.Word) (m : Memory) (pos stop peak d x time : Nat)
    (finish : x+d=stop) (hp : pos ≤ src.length+1) (room : 2*stop+1 ≤ peak)
    (present : ∀ i, x ≤ i → i < stop → (m (2*i+1)).isSome = true) :
    execute 0 originCode src (2*d) (atCell (.inl 0) pos (2*x) time peak m) =
      atCell (.inl 0) pos (2*stop) (time+2*d) peak m := by
  induction d generalizing x time with
  | zero =>
    have hx : x=stop := by omega
    simp only [Nat.mul_zero,Nat.add_zero,execute,hx]
  | succ d ih =>
    have fst := payload_pair src m pos x time peak hp (by omega)
    rw [present x (by omega) (by omega)] at fst
    have rest := ih (x+1) (time+2) (by omega) (fun i hi hstop => present i (by omega) hstop)
    have clockEq : time+2*(d+1) = time+2+2*d := by omega
    have stepsEq : 2*(d+1) = 2+2*d := by omega
    rw [clockEq, stepsEq]
    exact join_runs 2 (2*d) fst rest

theorem image_present (bs : List Bool) (i : Nat) (hi : i < bs.length) :
    (image bs i).isSome = true := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi)

theorem work_origin (src w : TapeMachine.Word) (work : Memory) (a j pos time peak : Nat)
    (ha : a ≤ 4*w.length) (hp : pos ≤ src.length+1) (room : 2*(workBase w.length)+1 ≤ peak) :
    let stop := 4*w.length
    let mem := marked a (workBase w.length+j) (splitMemory w work)
    let cost := 2*(stop-a)+3
    execute 0 originCode src cost (atCell (.inl 0) pos (2*a) time peak mem) =
      atCell (.inr (decide (j=0))) pos (2*(workBase w.length)) (time+cost) peak mem := by
  let stop := 4*w.length
  let base := workBase w.length
  let mem := marked a (base+j) (splitMemory w work)
  have base_eq : base=stop+1 := rfl
  have ha' : a ≤ stop := ha
  have room' : 2*base+1 ≤ peak := room
  have reach := cross_payloads src mem pos stop peak (stop-a) a time (by omega) hp (by omega)
    (by
      intro i _ hi
      change (marked a (base+j) (splitMemory w work) (2*i+1)).isSome = true
      rw [payload_cell,input_payload _ _ _ (by change i ≤ stop; omega)]
      apply image_present
      simpa only [bits_length] using hi)
  have blank : mem (2*stop+1)=none := by
    unfold mem
    rw [payload_cell,input_payload _ _ _ (Nat.le_refl _)]
    simpa only [bits_length,stop] using image_end (bits w)
  have lastPair := payload_pair src mem pos stop (time+2*(stop-a)) peak hp (by omega)
  simp only [blank] at lastPair
  have tag : (decide (mem (2*base)=some true)) = decide (j=0) := by
    change decide (marked a (base+j) (splitMemory w work) (2*base) = some true) = _
    rw [marker_cell]
    by_cases h : j=0
    · subst j; simp [flag,show base≠a by omega]
    · simp [flag,show base≠a by omega,h]
  have doneTick := halt 0 originCode src mem 2 pos (2*base) (time+2*(stop-a)+2) peak
    (decide (j=0)) (congrArg TapeMachine.Action.halt tag)
  change execute 0 originCode src (2*(stop-a)+3) (atCell (.inl 0) pos (2*a) time peak mem) = _
  exact join_runs (2*(stop-a)) 3 reach (join_runs 2 1 lastPair doneTick)

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead
