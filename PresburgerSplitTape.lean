module

public import PresburgerWrittenInput

/-! Store the encoded decider input and its mutable work cells on the same
physical tape. The step relation below is a macro semantics: its input read
and work update can address different tape cells in one logical step. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape

abbrev Memory := Nat → Option Bool

/-- Cell 4*N is the blank right endmarker. Work cell zero follows it. -/
def workBase (N : Nat) : Nat := 4*N+1

def joinTape (base : Nat) (input work : Memory) : Memory := fun i =>
  if i < base then input i else work (i-base)

def inputPart (base : Nat) (tape : Memory) : Memory := fun i =>
  if i < base then tape i else none

def store (tape : Memory) (atCell : Nat) (v : Option Bool) : Memory := fun i =>
  if i = atCell then v else tape i

theorem offset_cancel (base j : Nat) : base+j-base = j := by omega

theorem read_work (base j : Nat) (input work : Memory) :
    joinTape base input work (base+j) = work j := by
  simp only [joinTape,ite_eq_right (show ¬ base+j < base by omega),offset_cancel]

theorem store_work (base j : Nat) (input work : Memory) (v : Option Bool) :
    store (joinTape base input work) (base+j) v = joinTape base input (store work j v) := by
  funext i
  by_cases hi : i < base
  · simp only [store,joinTape,ite_eq_left hi,ite_eq_right (show i ≠ base+j by omega)]
  · have h : i = base+j ↔ i-base = j := by omega
    simp only [store,joinTape,ite_eq_right hi,h]

theorem image_past (bs : List Bool) (i : Nat) (h : bs.length ≤ i) : image bs i = none := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    cases i with
    | zero => simp at h
    | succ i =>
      exact ih i (by simpa only [List.length_cons,Nat.succ_le_succ_iff] using h)

theorem image_outside (w : TapeMachine.Word) (i : Nat) (h : ¬ i < workBase w.length) :
    image (bits w) i = none := by
  apply image_past
  rw [bits_length]
  unfold workBase at h
  omega

theorem prefix_image (w : TapeMachine.Word) (work : Memory) :
    inputPart (workBase w.length) (joinTape (workBase w.length) (image (bits w)) work) =
      image (bits w) := by
  funext i
  by_cases h : i < workBase w.length
  · simp only [inputPart,joinTape,ite_eq_left h]
  · simp only [inputPart,ite_eq_right h,image_outside w i h]

theorem initial_image (w : TapeMachine.Word) :
    joinTape (workBase w.length) (image (bits w)) (fun _ => none) = image (bits w) := by
  funext i
  by_cases h : i < workBase w.length
  · simp only [joinTape,ite_eq_left h]
  · simp only [joinTape,ite_eq_right h,image_outside w i h]

/-- Input position and clock are logical. Work position and peak use physical
addresses, counting the entire input prefix and its delimiter. -/
def layout {q : Nat} (w : TapeMachine.Word) (c : TapeMachine.Config q) : TapeMachine.Config q :=
  { c with workPos := workBase w.length+c.workPos,
           tape := joinTape (workBase w.length) (image (bits w)) c.tape,
           peak := workBase w.length+c.peak }

def workShift (base i : Nat) (d : TapeMachine.Motion) : Nat :=
  base + TapeMachine.shift (i-base) d

theorem move_work (base j : Nat) (d : TapeMachine.Motion) :
    workShift base (base+j) d = base+TapeMachine.shift j d := by
  simp only [workShift,offset_cancel]

theorem peak_offset (base a b : Nat) : max (base+a) (base+b+1) = base+max a (b+1) := by
  by_cases h : a ≤ b+1
  · exact (max_eq_right (show base+a ≤ base+b+1 by omega)).trans
      (congrArg (fun x => base+x) (max_eq_right h)).symm
  · rw [max_eq_left (show base+b+1 ≤ base+a by omega),max_eq_left (show b+1 ≤ a by omega)]

/-- The caller supplies the result of the work-origin test. -/
def localMotion (origin : Bool) (d : TapeMachine.Motion) : TapeMachine.Motion :=
  match origin,d with
  | true,.left => .stay
  | _,e => e

theorem physical_shift (base j : Nat) (d : TapeMachine.Motion) :
    TapeMachine.shift (base+j) (localMotion (decide (j=0)) d) =
      base+TapeMachine.shift j d := by
  cases j <;> cases d <;> simp [localMotion,TapeMachine.shift]; omega

def workInstruction (v : Option Bool) (d : TapeMachine.Motion) : TapeMachine.Program where
  states := 1
  start := 0
  transition _ _ _ := .move 0 v .stay d

def serviceConfig (pos addr time peak : Nat) (mem : Memory) : TapeMachine.Config 1 :=
  ⟨.inl 0,pos,addr,mem,time,peak⟩

/-- Once the instruction and origin flag are available, the actual write and
work-head move take one ordinary tick from the addressed work cell. -/
theorem physical_write (src : TapeMachine.Word) (base j pos time s : Nat)
    (hp : pos ≤ src.length+1) (input work : Memory) (v : Option Bool) (d : TapeMachine.Motion) :
    TapeMachine.tick (workInstruction v (localMotion (decide (j=0)) d)) src
        (serviceConfig pos (base+j) time (base+s) (joinTape base input work)) =
      serviceConfig pos (base+TapeMachine.shift j d) (time+1)
        (base+max s (TapeMachine.shift j d+1)) (joinTape base input (store work j v)) := by
  have mem : (fun i => if i = base+j then v else joinTape base input work i) =
      joinTape base input (store work j v) := store_work base j input work v
  change serviceConfig (min pos (src.length+1))
      (TapeMachine.shift (base+j) (localMotion (decide (j=0)) d)) (time+1)
      (max (base+s) (TapeMachine.shift (base+j) (localMotion (decide (j=0)) d)+1))
      (fun i => if i = base+j then v else joinTape base input work i) = _
  simp only [min_eq_left hp,physical_shift,peak_offset,mem]

def applyAction {q : Nat} (N : Nat) (c : TapeMachine.Config q) :
    TapeMachine.Action q → TapeMachine.Config q
  | .halt b => { c with control := .inr b, clock := c.clock+1 }
  | .move next v di dw =>
    let j := workShift (workBase N) c.workPos dw
    { control := .inl next, inputPos := min (TapeMachine.shift c.inputPos di) (N+1),
      workPos := j, tape := store c.tape c.workPos v, clock := c.clock+1,
      peak := max c.peak (j+1) }

theorem apply_layout {q : Nat} (w : TapeMachine.Word) (c : TapeMachine.Config q)
    (act : TapeMachine.Action q) :
    applyAction w.length (layout w c) act = layout w (TapeMachine.perform w c act) := by
  cases act with
  | halt b => rfl
  | move next v di dw =>
    simp only [applyAction,layout,TapeMachine.perform,move_work,store_work,peak_offset]; rfl

def step (p : TapeMachine.Program) (N : Nat) (c : TapeMachine.Config p.states) :
    Option (TapeMachine.Config p.states) :=
  match c.control with
  | .inr _ => some c
  | .inl q =>
    (selectAction p q (inputPart (workBase N) c.tape) c.inputPos (c.tape c.workPos)).map
      (applyAction N c)

theorem step_layout (p : TapeMachine.Program) (w : TapeMachine.Word) (c : TapeMachine.Config p.states) :
    step p w.length (layout w c) = some (layout w (TapeMachine.tick p w c)) := by
  cases hc : c.control with
  | inr b => simp only [step,TapeMachine.tick,layout,hc]
  | inl q =>
    have ht : selectAction p q (inputPart (workBase w.length) (layout w c).tape)
        c.inputPos ((layout w c).tape (layout w c).workPos) =
        some (p.transition q (TapeMachine.scanInput w c.inputPos) (c.tape c.workPos)) := by
      simp only [layout,selectAction,prefix_image,image_scan,read_work]; rfl
    unfold step
    change (match c.control with
      | .inr _ => some (layout w c)
      | .inl j => (selectAction p j (inputPart (workBase w.length) (layout w c).tape)
          c.inputPos ((layout w c).tape (layout w c).workPos)).map (applyAction w.length (layout w c))) = _
    simp only [hc,ht,TapeMachine.tick]
    exact congrArg some (apply_layout w c
      (p.transition q (TapeMachine.scanInput w c.inputPos) (c.tape c.workPos)))

def start (p : TapeMachine.Program) (N : Nat) (input : Memory) : TapeMachine.Config p.states :=
  ⟨.inl p.start,0,workBase N,input,0,workBase N+1⟩

theorem start_layout (p : TapeMachine.Program) (w : TapeMachine.Word) :
    start p w.length (image (bits w)) = layout w (TapeMachine.initial p) := by
  simp only [start,layout,TapeMachine.initial,Nat.add_zero,initial_image]

def run (p : TapeMachine.Program) (N : Nat) (input : Memory) : Nat → Option (TapeMachine.Config p.states)
  | 0 => some (start p N input)
  | t+1 => (run p N input t).bind (step p N)

theorem run_layout (p : TapeMachine.Program) (w : TapeMachine.Word) (t : Nat) :
    run p w.length (image (bits w)) t = some (layout w (TapeMachine.after p w t)) := by
  induction t with
  | zero => exact congrArg some (start_layout p w)
  | succ t ih =>
    change (run p w.length (image (bits w)) t).bind (step p w.length) = _
    rw [ih]
    exact step_layout p w (TapeMachine.after p w t)

def Stops (p : TapeMachine.Program) (N : Nat) (input : Memory) (b : Bool) (t peak : Nat) : Prop :=
  ∃ c, run p N input t = some c ∧ c.control = .inr b ∧ c.clock = t ∧ c.peak = peak

theorem stops_iff (p : TapeMachine.Program) (w : TapeMachine.Word) (b : Bool) (t s : Nat) :
    Stops p w.length (image (bits w)) b t (workBase w.length+s) ↔ TapeMachine.Halts p w b t s := by
  unfold Stops
  rw [run_layout]
  constructor
  · rintro ⟨c,he,hb,ht,hs⟩
    cases he
    exact ⟨hb,ht,Nat.add_left_cancel hs⟩
  · rintro ⟨hb,ht,hs⟩
    exact ⟨_,rfl,hb,ht,congrArg (workBase w.length + ·) hs⟩

/-- Start the logical simulation with the actual final tape of the audited writer. -/
theorem written_stops (source decider : TapeMachine.Program) (neg : Bool) (src : TapeMachine.Word)
    (b : Bool) (t s : Nat) :
    let w := Encoding.encodeFormula (targetSentence source neg src)
    Stops decider w.length (writtenTape source neg src) b t (workBase w.length+s) ↔
      TapeMachine.Halts decider w b t s := by
  dsimp only
  rw [writer_image]
  exact stops_iff decider _ b t s

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape
