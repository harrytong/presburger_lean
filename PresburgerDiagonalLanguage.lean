module

public import PresburgerHardnessTransfer

/-! Padded descriptions of finite transition tables and bounded self-interpretation.
The semantic interpreter below uses Lean's machine semantics. Realizing its fast
simulations on one physical work tape is a separate construction. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal

def motionTag : TapeMachine.Motion → Encoding.Token
  | .left => .zero
  | .stay => .var
  | .right => .succ

def readMotion : Encoding.Token → Option TapeMachine.Motion
  | .zero => some .left
  | .var => some .stay
  | .succ => some .right
  | _ => none

def workTag : Option Bool → Encoding.Token
  | none => .zero
  | some false => .var
  | some true => .succ

def readWork : Encoding.Token → Option (Option Bool)
  | .zero => some none
  | .var => some (some false)
  | .succ => some (some true)
  | _ => none

theorem motion_roundtrip (d : TapeMachine.Motion) : readMotion (motionTag d) = some d := by
  cases d <;> rfl

theorem work_roundtrip (v : Option Bool) : readWork (workTag v) = some v := by
  cases v with
  | none => rfl
  | some b => cases b <;> rfl

def actionWord {n : Nat} : TapeMachine.Action n → TapeMachine.Word
  | .halt false => [.zero]
  | .halt true => [.var]
  | .move q v di dw => .add :: workTag v :: motionTag di :: motionTag dw :: Encoding.encodeIndex q.val

def readAction (n : Nat) : TapeMachine.Word → Option (TapeMachine.Action n × TapeMachine.Word)
  | .zero :: rest => some (.halt false, rest)
  | .var :: rest => some (.halt true, rest)
  | .add :: z :: x :: y :: rest => do
    let v ← readWork z
    let di ← readMotion x
    let dw ← readMotion y
    let (i, tail) ← Encoding.readIndex rest
    if h : i < n then pure (.move ⟨i,h⟩ v di dw,tail) else none
  | _ => none

theorem action_roundtrip {n : Nat} (a : TapeMachine.Action n) (tail : TapeMachine.Word) :
    readAction n (actionWord a ++ tail) = some (a,tail) := by
  cases a with
  | halt b => cases b <;> rfl
  | move q v di dw =>
    simp [actionWord,readAction,work_roundtrip,motion_roundtrip,Encoding.readIndex_encode,q.isLt]

abbrev Rows (n : Nat) := Dispatch.Key n → TapeMachine.Action n

def rowsWord {n : Nat} (f : Rows n) : List (Dispatch.Key n) → TapeMachine.Word
  | [] => []
  | k::ks => actionWord (f k) ++ rowsWord f ks

def readRows {n : Nat} : List (Dispatch.Key n) → TapeMachine.Word → Option (Rows n × TapeMachine.Word)
  | [], w => some ((fun _ => .halt false),w)
  | k::ks, w =>
    match readAction n w with
    | none => none
    | some (a,tail) =>
      match readRows ks tail with
      | none => none
      | some (f,rest) => some ((fun j => if j=k then a else f j),rest)

def restrictRows {n : Nat} (f : Rows n) (ks : List (Dispatch.Key n)) : Rows n :=
  fun j => if j ∈ ks then f j else .halt false

theorem rows_roundtrip {n : Nat} (f : Rows n) (ks : List (Dispatch.Key n)) (tail : TapeMachine.Word) :
    readRows ks (rowsWord f ks ++ tail) = some (restrictRows f ks,tail) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have update : (fun j => if j=k then f k else restrictRows f ks j) = restrictRows f (k::ks) := by
      funext j
      by_cases h : j=k
      · subst j
        simp [restrictRows]
      · simp [restrictRows,List.mem_cons,h]
    simp only [rowsWord,List.append_assoc,readRows,action_roundtrip,ih,update]

def tableOf (p : TapeMachine.Program) : Rows p.states :=
  fun k => p.transition k.1 k.2.1 k.2.2

def fromTable (n : Nat) (start : Fin n) (f : Rows n) : TapeMachine.Program :=
  ⟨n,start,fun q s v => f (q,s,v)⟩

theorem all_rows (p : TapeMachine.Program) :
    restrictRows (tableOf p) (Dispatch.keys p.states) = tableOf p := by
  funext k
  exact ite_eq_left (Dispatch.keys_complete k)

def description (p : TapeMachine.Program) : TapeMachine.Word :=
  Encoding.encodeIndex p.states ++ (Encoding.encodeIndex p.start.val ++
    rowsWord (tableOf p) (Dispatch.keys p.states))

def readProgram (w : TapeMachine.Word) : Option (TapeMachine.Program × TapeMachine.Word) :=
  match Encoding.readIndex w with
  | none => none
  | some (n,tail) =>
    match Encoding.readIndex tail with
    | none => none
    | some (s,rest) =>
      if h : s < n then
        match readRows (Dispatch.keys n) rest with
        | none => none
        | some (f,pad) => some (fromTable n ⟨s,h⟩ f,pad)
      else none

theorem program_roundtrip (p : TapeMachine.Program) (pad : TapeMachine.Word) :
    readProgram (description p ++ pad) = some (p,pad) := by
  simp only [description,List.append_assoc,readProgram,Encoding.readIndex_encode,
    dite_eq_left p.start.isLt,rows_roundtrip,all_rows]
  rfl

def testWord (p : TapeMachine.Program) (L : Nat) : TapeMachine.Word :=
  description p ++ List.replicate (L-(description p).length) .zero

theorem test_length (p : TapeMachine.Program) (L : Nat) (fit : (description p).length ≤ L) :
    (testWord p L).length = L := by
  simp only [testWord,List.length_append,List.length_replicate]
  omega

/-- The simulated input is the entire word, including its program description and padding. -/
def interpret (w : TapeMachine.Word) (fuel : Nat) : Option Bool :=
  match readProgram w with
  | none => none
  | some (p,_) =>
    match (TapeMachine.after p w fuel).control with
    | .inl _ => none
    | .inr b => some b

theorem interpret_halt (p : TapeMachine.Program) (pad : TapeMachine.Word) (fuel t s : Nat)
    (b : Bool) (h : TapeMachine.Halts p (description p ++ pad) b t s) (fast : t≤fuel) :
    interpret (description p ++ pad) fuel = some b := by
  let w := description p ++ pad
  have ctl : (TapeMachine.after p w t).control = .inr b := h.1
  have same := TapeMachine.terminal_fixed p w t (fuel-t) b ctl
  rw [show t+(fuel-t)=fuel by omega] at same
  simp only [interpret,program_roundtrip]
  change (match (TapeMachine.after p w fuel).control with
    | .inl _ => none | .inr v => some v) = some b
  rw [same,ctl]

def language (w : TapeMachine.Word) : Prop := interpret w (radix (w.length/2)) ≠ some true

/-- A decider attempting an answer within the clock contradicts its own verdict. -/
theorem diagonal_slow (m : TapeMachine.Program) (solves : DecidesWords m language)
    (L : Nat) (fit : (description m).length ≤ L) (b : Bool) (t s : Nat)
    (run : TapeMachine.Halts m (testWord m L) b t s) : radix (L/2) < t := by
  let w := testWord m L
  have len : w.length=L := test_length m L fit
  obtain ⟨a,u,v,other,right⟩ := solves w
  have ab : a=b := (TapeMachine.deterministic other run).1
  subst a
  by_contra hn
  have fast : t ≤ radix (w.length/2) := by rw [len]; omega
  have seen : interpret w (radix (w.length/2)) = some b := interpret_halt m _ _ t s b run fast
  change b=true ↔ interpret w (radix (w.length/2)) ≠ some true at right
  rw [seen] at right
  cases b <;> simp at right

theorem hard_at_every_length (m : TapeMachine.Program) (solves : DecidesWords m language)
    (L : Nat) (fit : (description m).length ≤ L) :
    ∃ w : TapeMachine.Word, w.length=L ∧
      ∀ b t s, TapeMachine.Halts m w b t s → radix (L/2)<t :=
  ⟨testWord m L,test_length m L fit,diagonal_slow m solves L fit⟩

/-- It suffices to simulate fast halts on padded self-descriptions. The physical
interpreter may take a program-dependent minimum input length to meet its time bound. -/
def SimulatesFast (u : TapeMachine.Program) : Prop :=
  ∀ m : TapeMachine.Program, ∃ cutoff : Nat, ∀ L : Nat, cutoff ≤ L →
    ∀ b t s, TapeMachine.Halts m (testWord m L) b t s → t ≤ radix (L/2) →
      ∃ time space, TapeMachine.Halts u (testWord m L) b time space ∧
        time < radix (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.level u L)

theorem sourceHard_of_simulator (u : TapeMachine.Program) (sim : SimulatesFast u) : SourceHard u true := by
  intro m solves
  obtain ⟨cut,faithful⟩ := sim m
  refine ⟨max cut (description m).length, ?_⟩
  intro L large
  have enough := (Nat.le_max_right cut (description m).length).trans large
  let w := testWord m L
  have len : w.length=L := test_length m L enough
  refine ⟨w,len,?_⟩
  intro b t s h
  by_contra hn
  have fast : t≤radix (L/2) := by omega
  obtain ⟨time,space,simRun,within⟩ := faithful L ((Nat.le_max_left _ _).trans large) b t s h fast
  obtain ⟨a,i,j,actual,right⟩ := solves w
  have ab : a=b := (TapeMachine.deterministic actual h).1
  subst a
  change b=true ↔ ¬ Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.AcceptsBefore u w (radix (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.level u w.length)) at right
  rw [len] at right
  cases b with
  | true =>
    exact (right.mp rfl) ⟨time,within,space,simRun⟩
  | false =>
    have noAccept : ¬ Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.AcceptsBefore u w (radix (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.level u L)) := by
      rintro ⟨z,_,s',hz⟩
      have bad : false=true := (TapeMachine.deterministic simRun hz).1
      cases bad
    have bad : false = true := right.mpr noAccept
    cases bad

theorem theorem3_of_simulator (u : TapeMachine.Program) (sim : SimulatesFast u) :
    Theorem3Claim TapeMachine.model :=
  theorem3_of_sourceHard u true (sourceHard_of_simulator u sim)

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal
