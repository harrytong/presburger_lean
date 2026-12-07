module

public import PresburgerSearchValidatedPipeline

/-! A local matrix writer. A prepared rank table has one four-cell slot
per target binder, innermost first. A true header marks a source binder in
scope. The writer consumes one source index step per true header it skips,
but emits one target step per slot. Traversed headers are disposable. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter

inductive Piece where
  | header | step | stop

def symbol : Piece → Encoding.Token
  | .header => .var
  | .step => .indexStep
  | .stop => .indexEnd

def lowBit : Piece → Bool
  | .header | .stop => true
  | .step => false

def secondBit : Piece → Bool
  | .header => false
  | .step | .stop => true

def packed (s : Piece) : List Bool := [lowBit s,secondBit s,false,false]

theorem packed_eq (s : Piece) : packed s=ScanWriter.nibble (symbol s) := by cases s <;> rfl

def phaseA : Piece → Fin 12
  | .header => 1 | .step => 5 | .stop => 8
def phaseB : Piece → Fin 12
  | .header => 2 | .step => 6 | .stop => 9
def phaseC : Piece → Fin 12
  | .header => 3 | .step => 7 | .stop => 10
def resumeAt : Piece → Fin 12
  | .header | .step => 4 | .stop => 11

def emitFirst (s : Piece) (d : TapeMachine.Motion) : TapeMachine.Action 12 :=
  .move (phaseA s) (some (lowBit s)) d .right

def rankWriter : TapeMachine.Program where
  states := 12
  start := 0
  transition q sym cell :=
    match q.val with
    | 0 => if sym = .token .var then emitFirst .header .right else .halt false
    | 1 => .move 2 (some false) .stay .right
    | 2 => .move 3 (some false) .stay .right
    | 3 => .move 4 (some false) .stay .right
    | 4 =>
      match cell with
      | none => .halt false
      | some false => emitFirst .step .stay
      | some true =>
        match sym with
        | .token .indexStep => emitFirst .step .right
        | .token .indexEnd => emitFirst .stop .right
        | _ => .halt false
    | 5 => .move 6 (some true) .stay .right
    | 6 => .move 7 (some false) .stay .right
    | 7 => .move 4 (some false) .stay .right
    | 8 => .move 9 (some true) .stay .right
    | 9 => .move 10 (some false) .stay .right
    | 10 => .move 11 (some false) .stay .right
    | _ => .halt true

def stateAt (q : Sum (Fin 12) Bool) (pos x time oldPeak : Nat) (m : Memory) :=
  atCell q pos x time (max oldPeak (x+1)) m

theorem write_bit (w : TapeMachine.Word) (q r : Fin 12) (p dst x t h : Nat) (m : Memory)
    (v : Bool) (d : TapeMachine.Motion)
    (rule : rankWriter.transition q (TapeMachine.scanInput w p) (m x)=.move r (some v) d .right)
    (ip : TapeMachine.shift p d=dst) (fit : dst≤w.length+1) :
    TapeMachine.tick rankWriter w (stateAt (.inl q) p x t h m) =
      stateAt (.inl r) dst (x+1) (t+1) h (SearchCounter.put m x (some v)) := by
  change TapeMachine.perform w _ (rankWriter.transition q (TapeMachine.scanInput w p) (m x)) = _
  rw [rule]
  change atCell (.inl r) (min (TapeMachine.shift p d) (w.length+1)) (x+1) (t+1)
      (max (max h (x+1)) (x+1+1)) (SearchCounter.put m x (some v)) =
    atCell (.inl r) dst (x+1) (t+1) (max h (x+1+1)) (SearchCounter.put m x (some v))
  rw [ip,min_eq_left fit,max_assoc,max_eq_right (Nat.le_succ (x+1))]

theorem emit_piece (w : TapeMachine.Word) (s : Piece) (q : Fin 12) (p dst x t h : Nat) (m : Memory)
    (d : TapeMachine.Motion) (first : rankWriter.transition q (TapeMachine.scanInput w p) (m x)=emitFirst s d)
    (ip : TapeMachine.shift p d=dst) (fit : dst≤w.length+1) :
    travelRun rankWriter w 4 (stateAt (.inl q) p x t h m) =
      stateAt (.inl (resumeAt s)) dst (x+4) (t+4) h (fillWord m x (packed s)) := by
  let u := SearchCounter.put m x (some (lowBit s))
  let v := SearchCounter.put u (x+1) (some (secondBit s))
  let z := SearchCounter.put v (x+2) (some false)
  have a := write_bit w q (phaseA s) p dst x t h m (lowBit s) d first ip fit
  have b := write_bit w (phaseA s) (phaseB s) dst dst (x+1) (t+1) h u (secondBit s) .stay
    (by cases s <;> rfl) rfl fit
  have c := write_bit w (phaseB s) (phaseC s) dst dst (x+2) (t+2) h v false .stay
    (by cases s <;> rfl) rfl fit
  have e := write_bit w (phaseC s) (resumeAt s) dst dst (x+3) (t+3) h z false .stay
    (by cases s <;> rfl) rfl fit
  change TapeMachine.tick rankWriter w (TapeMachine.tick rankWriter w (TapeMachine.tick rankWriter w
    (TapeMachine.tick rankWriter w (stateAt (.inl q) p x t h m)))) = _
  rw [a,b,c,e]; rfl

def Tags (m : Memory) (x : Nat) : List Bool → Prop
  | [] => True
  | b::bs => m x=some b ∧ Tags m (x+4) bs

def liveCount : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+liveCount bs

def stepBits : Nat → List Bool
  | 0 => []
  | j+1 => packed .step ++ stepBits j

theorem step_length (j : Nat) : (stepBits j).length=4*j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [stepBits,List.length_append,ih]; change 4+4*j=4*(j+1); omega

theorem index_bits (j : Nat) :
    ScanWriter.bits (Encoding.encodeIndex j) = stepBits j ++ packed .stop := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change packed .step ++ ScanWriter.bits (Encoding.encodeIndex j) =
      (packed .step ++ stepBits j) ++ packed .stop
    rw [ih,List.append_assoc]

theorem fill_join (m : Memory) (x : Nat) (a b : List Bool) :
    fillWord m x (a++b) = fillWord (fillWord m x a) (x+a.length) b := by
  induction a generalizing m x with
  | nil => rfl
  | cons v vs ih =>
    change fillWord (SearchCounter.put m x (some v)) (x+1) (vs++b) = _
    simpa only [List.length_cons,fillWord,Nat.add_assoc,Nat.add_comm 1 vs.length] using
      ih (SearchCounter.put m x (some v)) (x+1)

theorem tags_agree (m u : Memory) (xs : List Bool) (x : Nat)
    (same : ∀ (i : Nat), (x ≤ i) → u i = m i) (old : Tags m x xs) : Tags u x xs := by
  induction xs generalizing x with
  | nil => trivial
  | cons b bs ih =>
    exact ⟨(same x le_rfl).trans old.1,ih (x+4) (fun i hi => same i (by omega)) old.2⟩

theorem tags_after (m : Memory) (s : Piece) (x : Nat) (xs : List Bool)
    (tags : Tags m (x+4) xs) : Tags (fillWord m x (packed s)) (x+4) xs := by
  exact tags_agree m (fillWord m x (packed s)) xs (x+4)
    (fun i hi => fill_outside (packed s) m x i (Or.inr hi)) tags

theorem skip_slots (w : TapeMachine.Word) (xs : List Bool) (rem : Nat) :
    ∀ (p x t h : Nat) (m : Memory), p≤w.length+1 → Tags m x xs →
    Reads w p (Encoding.encodeIndex (liveCount xs+rem)) →
    (travelRun rankWriter w (4*xs.length) (stateAt (.inl 4) p x t h m) =
      stateAt (.inl 4) (p+liveCount xs) (x+4*xs.length) (t+4*xs.length) h
        (fillWord m x (stepBits xs.length))) ∧
      Reads w (p+liveCount xs) (Encoding.encodeIndex rem) := by
  induction xs with
  | nil =>
    intro p x t h m _ _ rr
    constructor
    · rfl
    · simpa only [liveCount,Nat.zero_add,Nat.add_zero] using rr
  | cons b bs ih =>
    intro p x t h m fit tags rr
    let inc : Nat := if b then 1 else 0
    let d : TapeMachine.Motion := if b then .right else .stay
    have parts : TapeMachine.shift p d=p+inc ∧ p+inc≤w.length+1 ∧
        rankWriter.transition (4 : Fin 12) (TapeMachine.scanInput w p) (m x)=emitFirst .step d ∧
        Reads w (p+inc) (Encoding.encodeIndex (liveCount bs+rem)) := by
      have cell := tags.1
      cases b with
      | false =>
        change Reads w p (Encoding.encodeIndex (0+liveCount bs+rem)) at rr
        rw [Nat.zero_add] at rr
        exact ⟨rfl,fit,by rw [cell]; rfl,rr⟩
      | true =>
        have eqn : liveCount (true::bs)+rem = (liveCount bs+rem)+1 := by
          change 1+liveCount bs+rem=_; omega
        rw [eqn] at rr
        exact ⟨rfl,rr.2.1,by rw [cell,rr.1]; rfl,rr.2.2⟩
    obtain ⟨ip,fit',rule,rr'⟩ := parts
    have head := emit_piece w .step 4 p (p+inc) x t h m d rule ip fit'
    obtain ⟨tail,rest⟩ := ih (p+inc) (x+4) (t+4) h (fillWord m x (packed .step))
      fit' (tags_after m .step x bs tags.2) rr'
    have joined := (travel_add rankWriter w 4 (4*bs.length) (stateAt (.inl 4) p x t h m)).trans
      ((congrArg (travelRun rankWriter w (4*bs.length)) head).trans tail)
    have cnt : liveCount (b::bs)=inc+liveCount bs := rfl
    have cost : 4*(b::bs).length=4+4*bs.length := by simp only [List.length_cons]; omega
    constructor
    · have data : fillWord m x (stepBits (b::bs).length) =
          fillWord (fillWord m x (packed .step)) (x+4) (stepBits bs.length) :=
        fill_join m x (packed .step) (stepBits bs.length)
      rw [cost,cnt,data,← Nat.add_assoc p inc (liveCount bs),
        ← Nat.add_assoc x 4 (4*bs.length),← Nat.add_assoc t 4 (4*bs.length)]
      exact joined
    · simpa only [cnt,Nat.add_assoc] using rest

def prefixBits (j : Nat) := packed .header ++ stepBits j
def used (j : Nat) := 4+4*j

theorem prefix_length (j : Nat) : (prefixBits j).length=used j := by
  simp only [prefixBits,List.length_append,step_length,used]; rfl

theorem enter_row (w : TapeMachine.Word) (xs : List Bool) (rem p x t h : Nat) (m : Memory)
    (rr : Reads w p (.var :: Encoding.encodeIndex (liveCount xs+rem)))
    (row : Tags m (x+4) xs) :
    travelRun rankWriter w (used xs.length) (stateAt (.inl 0) p x t h m) =
      stateAt (.inl 4) (p+1+liveCount xs) (x+used xs.length) (t+used xs.length) h
        (fillWord m x (prefixBits xs.length)) ∧
      Reads w (p+1+liveCount xs) (Encoding.encodeIndex rem) := by
  have start := emit_piece w .header 0 p (p+1) x t h m .right
    (by rw [rr.1]; rfl) rfl rr.2.1
  obtain ⟨tail,rest⟩ := skip_slots w xs rem (p+1) (x+4) (t+4) h
    (fillWord m x (packed .header)) rr.2.1 (tags_after m .header x xs row) rr.2.2
  have joined := (travel_add rankWriter w 4 (4*xs.length) (stateAt (.inl 0) p x t h m)).trans
    ((congrArg (travelRun rankWriter w (4*xs.length)) start).trans tail)
  refine ⟨?_,rest⟩
  have data : fillWord m x (prefixBits xs.length) =
      fillWord (fillWord m x (packed .header)) (x+4) (stepBits xs.length) :=
    fill_join m x (packed .header) (stepBits xs.length)
  unfold used
  rw [data,← Nat.add_assoc x 4 (4*xs.length),← Nat.add_assoc t 4 (4*xs.length)]
  exact joined

theorem split_tags (m : Memory) (before afterSlots : List Bool) (x : Nat)
    (row : Tags m x (before++afterSlots)) : Tags m x before ∧ Tags m (x+4*before.length) afterSlots := by
  induction before generalizing x with
  | nil => exact ⟨True.intro,row⟩
  | cons b bs ih =>
    obtain ⟨front,back⟩ := ih (x+4) row.2
    exact ⟨⟨row.1,front⟩,by
      simpa only [List.length_cons,show x+4*(bs.length+1)=x+4+4*bs.length by omega] using back⟩

def AtRank (slots : List Bool) (i j : Nat) : Prop :=
  ∃ before afterSlots, slots=before++true::afterSlots ∧ liveCount before=i ∧ before.length=j

theorem found_variable (w : TapeMachine.Word) (slots : List Bool) (i j p x t h : Nat) (m : Memory)
    (rank : AtRank slots i j) (row : Tags m (x+4) slots)
    (input : Reads w p (.var :: Encoding.encodeIndex i)) :
    let size := used j+4
    travelRun rankWriter w (size+1) (stateAt (.inl 0) p x t h m) =
      stateAt (.inr true) (p+1+i+1) (x+size) (t+size+1) h
        (fillWord m x (ScanWriter.bits (.var :: Encoding.encodeIndex j))) := by
  obtain ⟨xs,ys,rfl,rfl,rfl⟩ := rank
  obtain ⟨front,back⟩ := split_tags m xs (true::ys) (x+4) row
  let k := used xs.length
  let v := fillWord m x (prefixBits xs.length)
  let ip := p+1+liveCount xs
  have edge : m (x+k)=some true := by
    have cell := back.1
    simpa only [k,used,Nat.add_assoc] using cell
  have cell : v (x+k)=some true := by
    refine (fill_outside (prefixBits xs.length) m x (x+k) (Or.inr ?_)).trans edge
    rw [prefix_length]
  obtain ⟨head,rest⟩ := enter_row w xs 0 p x t h m input front
  have endToken : TapeMachine.scanInput w ip = .token .indexEnd := rest.1
  have writeEnd := emit_piece w .stop 4 ip (ip+1) (x+k) (t+k) h v .right
    (by rw [cell,endToken]; rfl) rfl rest.2.1
  have both := (travel_add rankWriter w k 4 (stateAt (.inl 0) p x t h m)).trans
    ((congrArg (travelRun rankWriter w 4) head).trans writeEnd)
  have finish := travel_add rankWriter w (k+4) 1 (stateAt (.inl 0) p x t h m)
  rw [both] at finish
  have data : ScanWriter.bits (.var :: Encoding.encodeIndex xs.length) =
      prefixBits xs.length ++ packed .stop := by
    change packed .header ++ ScanWriter.bits (Encoding.encodeIndex xs.length) = _
    simp only [index_bits,prefixBits,List.append_assoc]
  rw [data,fill_join,prefix_length]
  change travelRun rankWriter w (k+4+1) _ = _
  refine finish.trans ?_
  change stateAt (.inr true) (ip+1) (x+k+4) (t+k+4+1) h (fillWord v (x+k) (packed .stop)) =
    stateAt (.inr true) (ip+1) (x+(k+4)) (t+(k+4)+1) h (fillWord v (x+k) (packed .stop))
  simp only [Nat.add_assoc]

/-- A blank header after the last slot rejects an out-of-range source index. -/
theorem missing_variable (w : TapeMachine.Word) (slots : List Bool) (rem p x t h : Nat) (m : Memory)
    (row : Tags m (x+4) slots) (edge : m (x+used slots.length)=none)
    (input : Reads w p (.var :: Encoding.encodeIndex (liveCount slots+rem))) :
    let k := used slots.length
    travelRun rankWriter w (k+1) (stateAt (.inl 0) p x t h m) =
      stateAt (.inr false) (p+1+liveCount slots) (x+k) (t+k+1) h
        (fillWord m x (prefixBits slots.length)) := by
  let k := used slots.length
  let v := fillWord m x (prefixBits slots.length)
  have cell : v (x+k)=none := by
    refine (fill_outside (prefixBits slots.length) m x (x+k) (Or.inr ?_)).trans edge
    rw [prefix_length]
  obtain ⟨head,_⟩ := enter_row w slots rem p x t h m input row
  change travelRun rankWriter w (k+1) (stateAt (.inl 0) p x t h m) =
    stateAt (.inr false) (p+1+liveCount slots) (x+k) (t+k+1) h v
  have splitRun := travel_add rankWriter w k 1 (stateAt (.inl 0) p x t h m)
  rw [head] at splitRun
  refine splitRun.trans ?_
  change TapeMachine.perform w (stateAt (.inl 4) (p+1+liveCount slots) (x+k) (t+k) h v)
    (rankWriter.transition (4 : Fin 12) (TapeMachine.scanInput w (p+1+liveCount slots)) (v (x+k))) = _
  rw [cell]; rfl

def Represents {n m : Nat} (slots : List Bool) (f : Fin n → Fin m) :=
  ∀ i, AtRank slots i.val (f i).val

theorem pad_rank (gap slots : List Bool) (i j : Nat) (empty : liveCount gap=0)
    (rank : AtRank slots i j) : AtRank (gap++slots) i (gap.length+j) := by
  obtain ⟨xs,ys,rfl,rfl,rfl⟩ := rank
  have count : ∀ (as' bs' : List Bool), liveCount (as'++bs')=liveCount as'+liveCount bs' := by
    intro as' bs'
    induction as' with
    | nil => simp [liveCount]
    | cons b bs ih => simp only [List.cons_append,liveCount,ih,Nat.add_assoc]
  exact ⟨gap++xs,ys,(List.append_assoc _ _ _).symm,by rw [count,empty,Nat.zero_add],by simp only [List.length_append]⟩

theorem pad_one {n m : Nat} (slots : List Bool) (f : Fin n → Fin m) (mapOK : Represents slots f) :
    Represents (false::slots) (fun i => (f i).succ) := by
  intro i
  change AtRank (false::slots) i.val ((f i).val+1)
  have rank := pad_rank [false] slots i.val (f i).val rfl (mapOK i)
  change AtRank (false::slots) i.val (1+(f i).val) at rank
  simpa only [Nat.add_comm 1 (f i).val] using rank

def shifted {m : Nat} (gap : Nat) (i : Fin m) : Fin (m+gap) :=
  ⟨gap+i.val,by have lo := i.isLt; omega⟩

theorem gap_slots {n m : Nat} (gap : Nat) (slots : List Bool) (f : Fin n → Fin m)
    (mapOK : Represents slots f) :
    Represents (List.replicate gap false ++ slots) (fun i => shifted gap (f i)) := by
  have noLive : liveCount (List.replicate gap false)=0 := by
    induction gap with
    | zero => rfl
    | succ k ih =>
      change 0+liveCount (List.replicate k false)=0
      simpa only [Nat.zero_add] using ih
  intro i
  change AtRank _ i.val (gap+(f i).val)
  simpa only [List.length_replicate] using
    pad_rank (List.replicate gap false) slots i.val (f i).val noLive (mapOK i)

theorem choice_slots {n m : Nat} (slots : List Bool) (f : Fin n → Fin m) (mapOK : Represents slots f) :
    Represents (true::false::slots) (underChoice f) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨[],false::slots,rfl,rfl,rfl⟩
  · obtain ⟨xs,ys,word,src,dst⟩ := mapOK j
    refine ⟨true::false::xs,ys,?_,?_,?_⟩
    · rw [word]; rfl
    · change 1+(0+liveCount xs)=j.val+1
      omega
    · change (xs.length+1)+1=((f j).val+1)+1
      rw [dst]

theorem renamed_variable {n m : Nat} (slots : List Bool) (f : Fin n → Fin m) (mapOK : Represents slots f)
    (i : Fin n) (w : TapeMachine.Word) (p x t h : Nat) (mem : Memory)
    (row : Tags mem (x+4) slots) (input : Reads w p (Encoding.encodeTerm (.var i))) :
    let out := Encoding.encodeTerm (Term.rename f (.var i))
    let size := (ScanWriter.bits out).length
    travelRun rankWriter w (size+1) (stateAt (.inl 0) p x t h mem) =
      stateAt (.inr true) (p+1+i.val+1) (x+size) (t+size+1) h
        (fillWord mem x (ScanWriter.bits out)) := by
  have len : (ScanWriter.bits (.var :: Encoding.encodeIndex (f i).val)).length=used (f i).val+4 := by
    change (packed .header ++ ScanWriter.bits (Encoding.encodeIndex (f i).val)).length=_
    rw [index_bits,List.length_append,List.length_append,step_length]
    change 4+(4*(f i).val+4)=(4+4*(f i).val)+4
    omega
  change travelRun rankWriter w ((ScanWriter.bits (.var :: Encoding.encodeIndex (f i).val)).length+1) _ =
    stateAt _ _ (x+(ScanWriter.bits (.var :: Encoding.encodeIndex (f i).val)).length)
      (t+(ScanWriter.bits (.var :: Encoding.encodeIndex (f i).val)).length+1) _ _
  rw [len]
  exact found_variable w slots i.val (f i).val p x t h mem (mapOK i) row input

theorem rank_budget (w : TapeMachine.Word) (slots : List Bool) (i j : Nat)
    (rank : AtRank slots i j) (size : slots.length ≤ (prefixWord w).length) :
    used j+4 ≤ 8*w.length+8 := by
  obtain ⟨xs,ys,word,_,dst⟩ := rank
  have lim := PrefixWriter.scan_length w
  rw [word] at size
  simp only [List.length_append,List.length_cons,PrefixWriter.prefixWord] at size
  unfold used
  omega

theorem output_exterior (m : Memory) (x j addr : Nat)
    (outside : addr<x ∨ x+(used j+4)≤addr) :
    fillWord m x (ScanWriter.bits (.var :: Encoding.encodeIndex j)) addr=m addr := by
  apply fill_outside
  have length : (ScanWriter.bits (.var :: Encoding.encodeIndex j)).length=used j+4 := by
    change (packed .header ++ ScanWriter.bits (Encoding.encodeIndex j)).length=_
    rw [index_bits,List.length_append,List.length_append,step_length]
    change 4+(4*j+4)=(4+4*j)+4
    omega
  simpa only [length] using outside

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter
