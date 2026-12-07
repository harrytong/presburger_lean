module

public import PresburgerSearchBooleanStack

/-! Route open equalities between the Boolean continuation stack and the arithmetic accumulator. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf

abbrev Local := Fin 12

def bank (p : TapeMachine.Program) := writerState (n:=12) p.states

def homeState (answer : Bool) (phase : Fin 4) : Local :=
  ⟨(if answer then 8 else 4)+phase.val,by have h := phase.isLt; cases answer <;> simp <;> omega⟩

def resume (p : TapeMachine.Program) (answer : Bool) : Sum (Fin (12+p.states)) Bool :=
  .inl (bank p (homeState answer 0))

def code (p : TapeMachine.Program) (q : Local) (v : Option Bool) : TapeMachine.Action (12+p.states) :=
  let move := fun (r : Local) (cell : Option Bool) (dir : TapeMachine.Motion) =>
    TapeMachine.Action.move (bank p r) cell .stay dir
  match q.val with
  | 0 => move 1 v .left
  | 1 => if v.isSome then move 1 v .left else move 2 (some true) .left
  | 2 => if v.isSome then move 3 v .stay else move 2 v .left
  | 3 => if v.isSome then move 3 v .left else .move (simState 12 p.start) v .stay .stay
  | _ =>
    let b := decide (8 ≤ q.val)
    match q.val%4 with
    | 0 => move (homeState b 1) v .right
    | 1 => move (homeState b (if v.isSome then 1 else 2)) v .right
    | 2 => if v.isSome then move (homeState b 3) none .right else move (homeState b 2) v .right
    | _ => if v.isSome then move (homeState b 3) v .right else .halt b

def adapter (p : TapeMachine.Program) : TapeMachine.Program where
  states := 12+p.states
  start := bank p 0
  transition q sym v :=
    if h : q.val < 12 then code p ⟨q.val,h⟩ v
    else branchAction (simState 12) (resume p) v (p.transition ⟨q.val-12,by have hq := q.isLt; omega⟩ sym v)

theorem local_rule (p : TapeMachine.Program) (q : Local) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (adapter p).transition (bank p q) sym v=code p q v := by
  simp only [adapter,bank,writerState,dite_eq_left q.isLt]

theorem body_rule (p : TapeMachine.Program) (q : Fin p.states) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (adapter p).transition (simState 12 q) sym v=branchAction (simState 12) (resume p) v (p.transition q sym v) := by
  have far : ¬ (simState 12 q).val < 12 := by change ¬ 12+q.val < 12; omega
  let sub : Fin p.states := ⟨12+q.val-12,by have h := q.isLt; omega⟩
  have eqn : sub=q := Fin.ext (by change 12+q.val-12=q.val; omega)
  simp only [adapter,dite_eq_right far]
  change branchAction _ _ v (p.transition sub sym v)=_
  rw [eqn]

/-- Positions below the first frame retain the prepared arithmetic layout.
Between the first frame and the cursor every cell is a written digit. -/
theorem frame_cells {base m : Memory} {root x : Nat} (s : Stack base root x m) :
    (∀ i, i < root → m i=base i) ∧ (∀ i, root ≤ i → i < x → ∃ b, m i=some b) := by
  induction s with
  | empty => exact ⟨fun _ _ => rfl,fun i lo hi => False.elim (by omega)⟩
  | @push x m older f ih =>
    have low := (above older).1
    have before (i : Nat) (h : i < x) : frame m x f i=m i := by
      simp [frame,SearchCounter.put,show i ≠ x+2 by omega,show i ≠ x+1 by omega,show i ≠ x by omega]
    refine ⟨fun i h => (before i (by omega)).trans (ih.1 i h),?_⟩
    intro i lo hi
    by_cases earlier : i < x
    · rw [before i earlier]
      exact ih.2 i lo earlier
    · have atDigit : i=x ∨ i=x+1 ∨ i=x+2 := by omega
      rcases atDigit with h | h | h <;> subst i <;> simp [frame,SearchCounter.put]

structure Corridor (m : Memory) (c k s x : Nat) : Prop where
  width : 0 < k
  separated : c+k+1 < s
  cursor : s < x
  guardCell : m c=none
  digits : ∀ i, c < i → i ≤ c+k → ∃ b, m i=some b
  gap : ∀ i, c+k < i → i < s → m i=none
  sentinel : m s=none
  frames : ∀ i, s < i → i < x → ∃ b, m i=some b
  emptyTop : m x=none

def marked (m : Memory) (s : Nat) := SearchCounter.put m s (some true)

theorem to_accumulator (p : TapeMachine.Program) (w : TapeMachine.Word) (pos cap c k s x : Nat) (m : Memory)
    (layout : Corridor m c k s x) (fit : pos ≤ w.length+1) (space : x+1 ≤ cap) :
    Walk (adapter p) w pos cap (.inl (adapter p).start) x m (.inl (simState 12 p.start)) c (marked m s) := by
  obtain ⟨hk,apart,cursor,gate,digits,gap,sep,frames,top⟩ := layout
  let u := marked m s
  have left (i : Nat) (hi : i < s) : u i=m i := ite_eq_right (by omega)
  have a := readStep (p:=adapter p) (cap:=cap) fit (bank p 0) (bank p 1) x (x-1) m .left
    (by rw [local_rule]; rfl) rfl (by omega)
  have b := sweepBack (p:=adapter p) (cap:=cap) fit (bank p 1) s (x-1) m (by omega) (by omega) (by
    intro i lo hi
    obtain ⟨v,cell⟩ := frames i lo (by omega)
    rw [local_rule,cell]; rfl)
  have d := putStep (p:=adapter p) (cap:=cap) fit (bank p 1) (bank p 2) s (s-1) m u (some true) .left
    (by rw [local_rule,sep]; rfl) rfl rfl (by omega)
  have e := sweepBack (p:=adapter p) (cap:=cap) fit (bank p 2) (c+k) (s-1) u (by omega) (by omega) (by
    intro i lo hi
    rw [local_rule,left i (by omega),gap i lo (by omega)]; rfl)
  obtain ⟨v,last⟩ := digits (c+k) (by omega) le_rfl
  have f := readStep (p:=adapter p) (cap:=cap) fit (bank p 2) (bank p 3) (c+k) (c+k) u .stay
    (by rw [local_rule,left (c+k) (by omega),last]; rfl) rfl (by omega)
  have j := sweepBack (p:=adapter p) (cap:=cap) fit (bank p 3) c (c+k) u (by omega) (by omega) (by
    intro i lo hi
    obtain ⟨v,cell⟩ := digits i lo hi
    rw [local_rule,left i (by omega),cell]; rfl)
  have enter := readStep (p:=adapter p) (cap:=cap) fit (bank p 3) (simState 12 p.start) c c u .stay
    (by rw [local_rule,left c (by omega),gate]; rfl) rfl (by omega)
  exact join a (join b (join d (join e (join f (join j enter)))))

theorem from_accumulator (p : TapeMachine.Program) (ans : Bool) (w : TapeMachine.Word) (pos cap c k s x : Nat)
    (m : Memory) (layout : Corridor m c k s x) (fit : pos ≤ w.length+1) (space : x+1 ≤ cap) :
    Walk (adapter p) w pos cap (resume p ans) c (marked m s) (.inr ans) x m := by
  obtain ⟨hk,apart,cursor,gate,digits,gap,sep,frames,top⟩ := layout
  let q := fun (j : Fin 4) => bank p (homeState ans j)
  let u := marked m s
  have left (i : Nat) (hi : i < s) : u i=m i := ite_eq_right (by omega)
  have flag : u s=some true := ite_eq_left rfl
  have a := readStep (p:=adapter p) (cap:=cap) fit (q 0) (q 1) c (c+1) u .right
    (by dsimp only [q]; rw [local_rule]; cases ans <;> rfl) rfl (by omega)
  have b := sweepWrite (p:=adapter p) (cap:=cap) fit (q 1) (c+1) (c+k+1) u u (by omega) (by omega)
    (fun _ _ => rfl) (by
      intro i lo hi
      obtain ⟨v,cell⟩ := digits i (by omega) (by omega)
      dsimp only [q]; rw [local_rule,left i (by omega),cell]; cases ans <;> rfl)
  have d := readStep (p:=adapter p) (cap:=cap) fit (q 1) (q 2) (c+k+1) (c+k+2) u .right
    (by dsimp only [q]; rw [local_rule,left (c+k+1) apart,gap (c+k+1) (by omega) apart]; cases ans <;> rfl) rfl (by omega)
  have e := sweepWrite (p:=adapter p) (cap:=cap) fit (q 2) (c+k+2) s u u (by omega) (by omega)
    (fun _ _ => rfl) (by
      intro i lo hi
      dsimp only [q]; rw [local_rule,left i hi,gap i (by omega) hi]; cases ans <;> rfl)
  have erase : SearchCounter.put u s none=m := unmark m s sep
  have f := putStep (p:=adapter p) (cap:=cap) fit (q 2) (q 3) s (s+1) u m none .right
    (by dsimp only [q]; rw [local_rule,flag]; cases ans <;> rfl) rfl erase (by omega)
  have j := sweepWrite (p:=adapter p) (cap:=cap) fit (q 3) (s+1) x m m (by omega) space
    (fun _ _ => rfl) (by
      intro i lo hi
      obtain ⟨v,cell⟩ := frames i (by omega) hi
      dsimp only [q]; rw [local_rule,cell]; cases ans <;> rfl)
  have stop : Walk (adapter p) w pos cap (.inl (q 3)) x m (.inr ans) x m := by
    intro tm pk room old
    refine ⟨1,pk,room,old,?_⟩
    rw [travel_one]
    change TapeMachine.perform w (atCell (.inl (q 3)) pos x tm pk m)
      ((adapter p).transition (q 3) (TapeMachine.scanInput w pos) (m x))=_
    dsimp only [q]; rw [local_rule,top]; cases ans <;> rfl
  exact join a (join b (join d (join e (join f (join j stop)))))

theorem route_call (p : TapeMachine.Program) (w : TapeMachine.Word) (pos dst cap c k s x : Nat)
    (m : Memory) (ans : Bool) (layout : Corridor m c k s x) (fit : pos ≤ w.length+1)
    (endFit : dst ≤ w.length+1) (space : x+1 ≤ cap)
    (body : Call p w cap c (marked m s) pos dst ans) : Call (adapter p) w cap x m pos dst ans := by
  have go := to_accumulator p w pos cap c k s x m layout fit space
  have call := embed (p:=p) (host:=adapter p) (simState 12) (resume p) (body_rule p) fit body
  have back := from_accumulator p ans w dst cap c k s x m layout endFit space
  exact follow (p:=adapter p) (w:=w) (cap:=cap) (q:=.inl (adapter p).start) (r:=.inl (simState 12 p.start))
    (s:=.inr ans) (pos:=pos) (mid:=pos) (dst:=dst) (x:=x) (y:=c) (z:=x) (m:=m) (u:=marked m s) (v:=m)
    go (follow (p:=adapter p) (r:=resume p ans) (mid:=dst) (y:=c) (u:=marked m s) call back)

def evaluator := machine (adapter atomMachine)

theorem state_count : evaluator.states=51+(12+atomMachine.states) := rfl

/-- Each equality is evaluated on the actual binding stack. The temporary sentinel is
outside the region used by arithmetic and the Boolean frames are restored on return. -/
theorem prepared_formula {base : Memory} {g : Nat} {vs : List (List Bool)} (lay : Bindings base g vs)
    (w : TapeMachine.Word) (t : Tree vs.length) (pos bits L H s tm pk : Nat)
    (vars : ∀ i : Fin vs.length, (bitsAt vs i.val).length ≤ bits)
    (bounds : ∀ (a b : Term vs.length) (j : Nat), Reads w j (Encoding.encodeFormula (.eq a b)) →
      (Encoding.encodeTerm a).length ≤ L ∧ (Encoding.encodeTerm b).length ≤ L ∧ max (rise a) (rise b) ≤ H)
    (read : Reads w pos (Encoding.encodeFormula (original t))) (fit : pos ≤ w.length+1) :
    let c := nearGuard g vs
    let k := bits+L+1
    let endCell := s+1+3*depth t
    marker 3 c k+H+1 < s →
    SearchCounter.Field base (c+1) (List.replicate k false) →
    (∀ i, c+k < i → i ≤ endCell → base i=none) → s+2 ≤ pk →
    ∃ ticks high ans, (ans=true ↔ Original.eval (original t) (envOf vs)) ∧ high ≤ max pk (endCell+1) ∧
      travelRun evaluator w ticks (beginAt evaluator pos (s+1) tm pk base)=
        atCell (.inr ans) (pos+(Encoding.encodeFormula (original t)).length) (s+1) (tm+ticks) high base := by
  dsimp only
  intro apart zeros free room
  let c := nearGuard g vs
  let k := bits+L+1
  let P := marker 3 c k
  let endCell := s+1+3*depth t
  let cap := max pk (endCell+1)
  have ceiling : endCell+1 ≤ cap := le_max_right _ _
  have endLe : s+1 ≤ endCell := by dsimp only [endCell]; omega
  change P+H+1 < s at apart
  change SearchCounter.Field base (c+1) (List.replicate k false) at zeros
  change ∀ i, c+k < i → i ≤ endCell → base i=none at free
  have low : c+1+k+2 ≤ P := marker_lower 3 c k
  have right : c+k+1 < s := by omega
  have rootGate : base s=none := free s (by omega) (by omega)
  rw [original_tokens] at read ⊢
  have leaf (a b : Term vs.length) (j x : Nat) (m : Memory) (stack : Stack base (s+1) x m)
      (inRange : x ≤ endCell) (rr : Reads w j (Encoding.encodeFormula (.eq a b))) :
      Call (adapter atomMachine) w cap x m j (j+(Encoding.encodeFormula (.eq a b)).length)
        (decide (a.eval (envOf vs)=b.eval (envOf vs))) := by
    have lower := (above stack).1
    have prefixEq := (frame_cells stack).1
    have equal (i : Nat) (hi : i < s) : marked m s i=base i :=
      (ite_eq_right (by omega) : marked m s i=m i).trans (prefixEq i (by omega))
    have gate : base c=none := youngest_end lay
    have l' : Bindings (marked m s) g vs := bindings_agree lay (fun i hi =>
      equal i (by change i ≤ c at hi; omega))
    have z' := field_prefix base (marked m s) (List.replicate k false) (c+1)
      (fun i hi => equal i (by simp only [List.length_replicate] at hi; omega)) zeros
    have layout : Corridor m c k s x := by
      refine ⟨by dsimp only [k]; omega,right,by omega,(prefixEq c (by omega)).trans gate,?_,?_,
        (prefixEq s (by omega)).trans rootGate,?_,((above stack).2 x le_rfl).trans (free x (by omega) inRange)⟩
      · intro i lo hi
        have digit := zero_digit base k (c+1) (i-(c+1)) zeros (by omega)
        rw [show c+1+(i-(c+1))=i by omega] at digit
        exact ⟨false,(prefixEq i (by omega)).trans digit⟩
      · intro i lo hi
        exact (prefixEq i (by omega)).trans (free i lo (by omega))
      · intro i lo hi
        exact (frame_cells stack).2 i (by omega) hi
    have jFit : j+1 ≤ w.length+1 := rr.2.1
    have dstFit := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ j (by omega) rr
    obtain ⟨sizeA,sizeB,height⟩ := bounds a b j rr
    apply route_call atomMachine w j _ cap c k s x m _ layout (by omega) dstFit (by omega)
    intro clock peak home old
    obtain ⟨n,z,ans,ok,bound,run⟩ := length_bounded_atom l' w a b j bits L clock peak rr vars sizeA sizeB z'
      (fun i lo hi => (equal i (by change i ≤ P+max (rise a) (rise b)+1 at hi; omega)).trans
        (free i (by change c+1+k < i at lo; omega)
          (by change i ≤ P+max (rise a) (rise b)+1 at hi; omega))) home
    have flag : ans=decide (a.eval (envOf vs)=b.eval (envOf vs)) := by
      change (ans=true ↔ a.eval (envOf vs)=b.eval (envOf vs)) at ok
      cases ans <;> simp_all
    have valid := run_room atomMachine w n (beginAt atomMachine j c clock peak (marked m s)) home
    rw [run] at valid
    change z ≤ max peak (P+max (rise a) (rise b)+2) at bound
    rw [flag] at run
    exact ⟨n,z,valid,bound.trans (max_le old (by omega)),run⟩
  obtain ⟨n,z,b,hi,ok,run⟩ := uniform_boolean (adapter atomMachine) (envOf vs) w base s cap t pos read
    rootGate fit (fun i lo hi => free i (by omega) (by change i < endCell at hi; omega)) ceiling leaf
    tm pk room (le_max_left _ _)
  exact ⟨n,z,b,ok,hi,run⟩

theorem read_sizes {n : Nat} (w : TapeMachine.Word) (a b : Term n) (j : Nat)
    (rr : Reads w j (Encoding.encodeFormula (.eq a b))) :
    (Encoding.encodeTerm a).length ≤ w.length ∧ (Encoding.encodeTerm b).length ≤ w.length ∧
      max (rise a) (rise b) ≤ w.length := by
  have fit : j+1 ≤ w.length+1 := rr.2.1
  have last := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ j (by omega) rr
  simp only [Encoding.encodeFormula,List.length_cons,List.length_append] at last
  have small (t : Term n) : rise t < (Encoding.encodeTerm t).length :=
    WordAdder.OperandStage.EqualityReader.SyntaxSkip.span_size (WordAdder.OperandStage.EqualityReader.SyntaxSkip.term_span t)
  have ha := small a
  have hb := small b
  exact ⟨by omega,by omega,max_le (by omega) (by omega)⟩

/-- The input length alone determines sufficient arithmetic width and separation.
The machine table is independent of the source, the chosen widths, and Boolean depth. -/
theorem evaluate_qf {base : Memory} {g : Nat} {vs : List (List Bool)} (lay : Bindings base g vs)
    (w : TapeMachine.Word) (t : Tree vs.length) (pos bits tm pk : Nat)
    (vars : ∀ i : Fin vs.length, (bitsAt vs i.val).length ≤ bits)
    (read : Reads w pos (Encoding.encodeFormula (original t))) (fit : pos ≤ w.length+1) :
    let c := nearGuard g vs
    let k := bits+w.length+1
    let s := marker 3 c k+w.length+2
    let x := s+1
    let endCell := x+3*depth t
    SearchCounter.Field base (c+1) (List.replicate k false) →
    (∀ i, c+k < i → i ≤ endCell → base i=none) → x+1 ≤ pk →
    ∃ ticks high ans, (ans=true ↔ Original.eval (original t) (envOf vs)) ∧ high ≤ max pk (endCell+1) ∧
      travelRun evaluator w ticks (beginAt evaluator pos x tm pk base)=
        atCell (.inr ans) (pos+(Encoding.encodeFormula (original t)).length) x (tm+ticks) high base := by
  dsimp only
  exact prepared_formula lay w t pos bits w.length w.length (marker 3 (nearGuard g vs) (bits+w.length+1)+w.length+2)
    tm pk vars (read_sizes w) read fit (by omega)

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf
