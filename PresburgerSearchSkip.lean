module

public import PresburgerSearchCompare

/-! Navigate original prefix syntax with the input head. A temporary mark
at the work guard delimits a unary counter represented by head distance.
The scanner consumes one complete encoding and restores the guard. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.WordAdder.OperandStage.EqualityReader.SyntaxSkip

/-- Each outstanding subtree occupies one unit of head distance. Unary
index steps leave the distance unchanged and the index terminator closes it. -/
def motion : Encoding.Token → TapeMachine.Motion
  | .zero | .indexEnd => .left
  | .add | .eq | .conj | .disj | .imp | .iff => .right
  | .var | .indexStep | .succ | .neg | .ex | .all => .stay

def scanCode (q : Fin 3) (sym : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 3 :=
  match q.val with
  | 0 => .move 1 (some true) .stay .right
  | 1 => if v=some true then .move 2 none .stay .stay
         else match sym with
           | .token t => .move 1 v .right (motion t)
           | _ => .halt false
  | _ => .halt true

def skipper : TapeMachine.Program := ⟨3,0,scanCode⟩

/-- A span has h additional pending children at the busiest token. -/
inductive Span : TapeMachine.Word → Nat → Prop where
  | leaf (t : Encoding.Token) (rule : motion t = .left) : Span [t] 0
  | unary (t : Encoding.Token) (xs : TapeMachine.Word) (h : Nat) (rule : motion t = .stay)
      (child : Span xs h) : Span (t::xs) h
  | binary (t : Encoding.Token) (xs ys : TapeMachine.Word) (h k : Nat) (rule : motion t = .right)
      (first : Span xs h) (second : Span ys k) : Span (t::(xs++ys)) (max (h+1) k)

theorem span_size {xs : TapeMachine.Word} {h : Nat} (s : Span xs h) : h < xs.length := by
  induction s with
  | leaf => exact Nat.zero_lt_succ 0
  | unary t xs h rule child ih => simp only [List.length_cons]; omega
  | binary t xs ys h k rule a b ha hb =>
    simp only [List.length_cons,List.length_append]
    omega

def termRise {n : Nat} : Term n → Nat
  | .zero | .var _ => 0
  | .succ t => termRise t
  | .add a b => max (termRise a+1) (termRise b)

def formulaRise : {n : Nat} → Original.Syntax n → Nat
  | _, .eq a b => max (termRise a+1) (termRise b)
  | _, .neg p => formulaRise p
  | _, .conj p q | _, .disj p q | _, .imp p q | _, .iff p q => max (formulaRise p+1) (formulaRise q)
  | _, .ex p | _, .all p => formulaRise p

theorem index_span (i : Nat) : Span (Encoding.encodeIndex i) 0 := by
  induction i with
  | zero => exact Span.leaf .indexEnd rfl
  | succ i ih => exact Span.unary .indexStep _ _ rfl ih

theorem term_span {n : Nat} (a : Term n) : Span (Encoding.encodeTerm a) (termRise a) := by
  induction a with
  | zero => exact Span.leaf .zero rfl
  | var i => exact Span.unary .var _ _ rfl (index_span i.val)
  | succ a ih => exact Span.unary .succ _ _ rfl ih
  | add a b ha hb => exact Span.binary .add _ _ _ _ rfl ha hb

theorem formula_span {n : Nat} (p : Original.Syntax n) : Span (Encoding.encodeFormula p) (formulaRise p) := by
  induction p with
  | eq a b => exact Span.binary .eq _ _ _ _ rfl (term_span a) (term_span b)
  | neg p ih => exact Span.unary .neg _ _ rfl ih
  | conj p q hp hq => exact Span.binary .conj _ _ _ _ rfl hp hq
  | disj p q hp hq => exact Span.binary .disj _ _ _ _ rfl hp hq
  | imp p q hp hq => exact Span.binary .imp _ _ _ _ rfl hp hq
  | iff p q hp hq => exact Span.binary .iff _ _ _ _ rfl hp hq
  | ex p ih => exact Span.unary .ex _ _ rfl ih
  | all p ih => exact Span.unary .all _ _ rfl ih

theorem split_reads (w xs ys : TapeMachine.Word) (pos : Nat) (h : Reads w pos (xs++ys)) :
    Reads w pos xs ∧ Reads w (pos+xs.length) ys := by
  induction xs generalizing pos with
  | nil => exact ⟨trivial,h⟩
  | cons t xs ih =>
    obtain ⟨seen,fit,more⟩ := h
    obtain ⟨leftSide,rightSide⟩ := ih (pos+1) more
    refine ⟨⟨seen,fit,leftSide⟩,?_⟩
    simpa only [List.length_cons,show pos+1+xs.length=pos+(xs.length+1) by omega] using rightSide

theorem end_fits (w xs : TapeMachine.Word) (pos : Nat) (fit : pos ≤ w.length+1)
    (h : Reads w pos xs) : pos+xs.length ≤ w.length+1 := by
  induction xs generalizing pos with
  | nil => exact fit
  | cons t xs ih =>
    obtain ⟨_,step,tailRead⟩ := h
    have bound := ih (pos+1) step tailRead
    simp only [List.length_cons]
    omega

theorem consume (w : TapeMachine.Word) (m : Memory) (pos x y tm pk : Nat)
    (t : Encoding.Token) (seen : TapeMachine.scanInput w pos = .token t)
    (fit : pos+1 ≤ w.length+1) (clear : m x ≠ some true) (dest : TapeMachine.shift x (motion t)=y) :
    TapeMachine.tick skipper w (atCell (.inl (1 : Fin 3)) pos x tm pk m) =
      atCell (.inl (1 : Fin 3)) (pos+1) y (tm+1) (max pk (y+1)) m := by
  change TapeMachine.perform w (atCell (.inl (1 : Fin 3)) pos x tm pk m)
    (scanCode 1 (TapeMachine.scanInput w pos) (m x))=_
  have op : scanCode 1 (TapeMachine.scanInput w pos) (m x) = .move 1 (m x) .right (motion t) := by
    rw [seen]
    simp [scanCode,clear]
  rw [op]
  change atCell (.inl (1 : Fin 3)) (min (pos+1) (w.length+1)) (TapeMachine.shift x (motion t))
    (tm+1) (max pk (TapeMachine.shift x (motion t)+1)) (SearchCounter.put m x (m x))=_
  rw [dest,SearchCounter.put_read,min_eq_left fit]

/-- Scan while above the sentinel. A subtree starts with one pending unit
and finishes with that unit removed. The highest visited offset is exact. -/
theorem traverse {xs : TapeMachine.Word} {h : Nat} (shape : Span xs h)
    (w : TapeMachine.Word) (m : Memory) (pos x tm pk : Nat) (reads : Reads w pos xs)
    (clear : ∀ i, x < i → i ≤ x+1+h → m i ≠ some true) (room : x+2 ≤ pk) :
    travelRun skipper w xs.length (atCell (.inl (1 : Fin 3)) pos (x+1) tm pk m) =
      atCell (.inl (1 : Fin 3)) (pos+xs.length) x (tm+xs.length) (max pk (x+1+h+1)) m := by
  induction shape generalizing pos x tm pk with
  | leaf t rule =>
    have one := consume w m pos (x+1) x tm pk t reads.1 reads.2.1 (clear _ (by omega) (by omega))
      (by rw [rule]; rfl)
    rw [show ([t] : TapeMachine.Word).length = 1 by rfl,
        max_eq_left (show x+1+0+1 ≤ pk by omega)]
    rw [max_eq_left (show x+1 ≤ pk by omega)] at one
    exact single (p:=skipper) (w:=w) one
  | unary t xs h rule child ih =>
    obtain ⟨seen,fit,tailRead⟩ := reads
    have one := consume w m pos (x+1) (x+1) tm pk t seen fit (clear _ (by omega) (by omega))
      (by rw [rule]; rfl)
    rw [max_eq_left room] at one
    have rest := ih (pos+1) x (tm+1) pk tailRead clear room
    have path := join_runs (single one) rest
    simp only [List.length_cons]
    simpa only [show 1+xs.length=xs.length+1 by omega,
      show pos+1+xs.length=pos+(xs.length+1) by omega,
      show tm+1+xs.length=tm+(xs.length+1) by omega] using path
  | binary t xs ys h k rule leftTree rightTree il ir =>
    obtain ⟨seen,fit,more⟩ := reads
    obtain ⟨leftRead,rightRead⟩ := split_reads w xs ys (pos+1) more
    have one := consume w m pos (x+1) (x+2) tm pk t seen fit (clear _ (by omega) (by omega))
      (by rw [rule]; rfl)
    have leftSide := il (pos+1) (x+1) (tm+1) (max pk (x+3)) leftRead
      (fun i lo hi => clear i (by omega) (by omega)) (le_max_right _ _)
    let midPeak := max (max pk (x+3)) (x+1+1+h+1)
    have rightSide := ir (pos+1+xs.length) x (tm+1+xs.length) midPeak rightRead
      (fun i lo hi => clear i lo (by omega))
      (room.trans ((le_max_left _ _).trans (le_max_left _ _)))
    have path := join_runs (join_runs (single one) leftSide) rightSide
    have ticks : 1+xs.length+ys.length=(xs.length+ys.length)+1 := by omega
    have ip : pos+1+xs.length+ys.length=pos+(xs.length+ys.length+1) := by omega
    have clock : tm+1+xs.length+ys.length=tm+(xs.length+ys.length+1) := by omega
    have peak : max midPeak (x+1+k+1)=max pk (x+1+max (h+1) k+1) := by
      dsimp only [midPeak]; omega
    rw [ticks,ip,clock,peak] at path
    simpa only [List.length_cons,List.length_append] using path

/-- Only the guard is written, once to install the mark and once to erase
it. Other visited scratch cells may contain blanks or zero bits. -/
theorem skip_span {xs : TapeMachine.Word} {h : Nat} (shape : Span xs h)
    (w : TapeMachine.Word) (m : Memory) (pos g tm pk : Nat)
    (reads : Reads w pos xs) (fit : pos ≤ w.length+1) (guardCell : m g=none)
    (scratch : ∀ i, g < i → i ≤ g+1+h → m i ≠ some true) :
    travelRun skipper w (xs.length+3) (beginAt skipper pos g tm pk m) =
      atCell (.inr true) (pos+xs.length) g (tm+(xs.length+3)) (max pk (g+1+h+1)) m := by
  let tag := SearchCounter.put m g (some true)
  have setMark : TapeMachine.tick skipper w (beginAt skipper pos g tm pk m) =
      atCell (.inl (1 : Fin 3)) pos (g+1) (tm+1) (max pk (g+2)) tag := by
    change atCell (.inl (1 : Fin 3)) (min pos (w.length+1)) (g+1) (tm+1) (max pk (g+2)) tag=_
    rw [min_eq_left fit]
  have pass := traverse shape w tag pos g (tm+1) (max pk (g+2)) reads (by
    intro i lo hi
    exact fun eqn => scratch i lo hi ((ite_eq_right (by omega : i ≠ g) : tag i=m i).symm.trans eqn))
    (le_max_right _ _)
  let high := max pk (g+1+h+1)
  have highEq : max (max pk (g+2)) (g+1+h+1)=high := by dsimp only [high]; omega
  rw [highEq] at pass
  have restore : SearchCounter.put tag g none=m := by
    funext i
    by_cases eqn : i=g
    · subst i; simp [SearchCounter.put,guardCell]
    · simp [SearchCounter.put,tag,eqn]
  have finishPos := end_fits w xs pos fit reads
  let afterTime := tm+1+xs.length
  have dropMark : TapeMachine.tick skipper w
      (atCell (.inl (1 : Fin 3)) (pos+xs.length) g afterTime high tag) =
      atCell (.inl (2 : Fin 3)) (pos+xs.length) g (afterTime+1) high m := by
    have atGuard : tag g=some true := by simp [tag,SearchCounter.put]
    have act : scanCode 1 (TapeMachine.scanInput w (pos+xs.length)) (tag g) =
        .move 2 none .stay .stay := by rw [atGuard]; rfl
    change TapeMachine.perform w _ (scanCode 1 (TapeMachine.scanInput w (pos+xs.length)) (tag g))=_
    rw [act]
    change atCell (.inl (2 : Fin 3)) (min (pos+xs.length) (w.length+1)) g (afterTime+1)
      (max high (g+1)) (SearchCounter.put tag g none)=_
    rw [min_eq_left finishPos,max_eq_left (show g+1 ≤ high by dsimp only [high]; omega),restore]
  have halt : TapeMachine.tick skipper w
      (atCell (.inl (2 : Fin 3)) (pos+xs.length) g (afterTime+1) high m) =
      atCell (.inr true) (pos+xs.length) g (afterTime+1+1) high m := rfl
  have path := join_runs (join_runs (join_runs (single setMark) pass) (single dropMark)) (single halt)
  rw [show 1+xs.length+1+1=xs.length+3 by omega,
    show afterTime+1+1=tm+(xs.length+3) by dsimp only [afterTime]; omega] at path
  exact path

/-- A service linked after the skip starts on the first token of the
suffix (or the right endmarker when the suffix is empty). -/
theorem skip_into {xs : TapeMachine.Word} {h : Nat} (shape : Span xs h)
    (p : TapeMachine.Program) (w : TapeMachine.Word) (m : Memory) (pos g tm pk extra : Nat)
    (reads : Reads w pos xs) (fit : pos ≤ w.length+1) (room : g+1 ≤ pk) (guardCell : m g=none)
    (scratch : ∀ i, g < i → i ≤ g+1+h → m i ≠ some true) :
    travelRun (sequence skipper p) w ((xs.length+3)+extra)
      (beginAt (sequence skipper p) pos g tm pk m) =
      liftConfig (simState skipper.states) (travelRun p w extra
        (beginAt p (pos+xs.length) g (tm+(xs.length+3)) (max pk (g+1+h+1)) m)) :=
  timed_handoff skipper p w pos g tm pk (pos+xs.length) g _ (xs.length+3) extra m m true fit room
    (skip_span shape w m pos g tm pk reads fit guardCell scratch)

theorem skip_term {n : Nat} (a : Term n) (pre suffix : TapeMachine.Word)
    (m : Memory) (g tm pk : Nat) (guardCell : m g=none)
    (scratch : ∀ i, g < i → i ≤ g+1+termRise a → m i ≠ some true) :
    let xs := Encoding.encodeTerm a
    let w := pre++(xs++suffix)
    let pos := pre.length+1
    travelRun skipper w (xs.length+3) (beginAt skipper pos g tm pk m) =
      atCell (.inr true) (pos+xs.length) g (tm+(xs.length+3)) (max pk (g+1+termRise a+1)) m := by
  exact skip_span (term_span a) _ m _ g tm pk (reads_segment _ _ _) (by simp only [List.length_append]; omega)
    guardCell scratch

theorem skip_formula {n : Nat} (p : Original.Syntax n) (pre suffix : TapeMachine.Word)
    (m : Memory) (g tm pk : Nat) (guardCell : m g=none)
    (scratch : ∀ i, g < i → i ≤ g+1+formulaRise p → m i ≠ some true) :
    let xs := Encoding.encodeFormula p
    let w := pre++(xs++suffix)
    let pos := pre.length+1
    travelRun skipper w (xs.length+3) (beginAt skipper pos g tm pk m) =
      atCell (.inr true) (pos+xs.length) g (tm+(xs.length+3)) (max pk (g+1+formulaRise p+1)) m := by
  exact skip_span (formula_span p) _ m _ g tm pk (reads_segment _ _ _) (by simp only [List.length_append]; omega)
    guardCell scratch

/-- From the first operand token of an encoded equality, the suffix
service starts on the right operand with both operand encodings intact. -/
theorem equality_right {n : Nat} (a b : Term n) (p : TapeMachine.Program)
    (pre pad : TapeMachine.Word) (m : Memory) (g tm pk extra : Nat)
    (room : g+1 ≤ pk) (guardCell : m g=none)
    (scratch : ∀ i, g < i → i ≤ g+1+termRise a → m i ≠ some true) :
    let w := pre++(Encoding.encodeFormula (.eq a b)++pad)
    let x := pre.length+2
    let l := (Encoding.encodeTerm a).length
    Reads w (x+l) (Encoding.encodeTerm b) ∧
      travelRun (sequence skipper p) w (l+3+extra) (beginAt (sequence skipper p) x g tm pk m) =
        liftConfig (simState skipper.states) (travelRun p w extra
          (beginAt p (x+l) g (tm+(l+3)) (max pk (g+1+termRise a+1)) m)) := by
  let w := pre++(Encoding.encodeFormula (.eq a b)++pad)
  have whole := reads_segment (Encoding.encodeFormula (.eq a b)) pad pre
  change Reads w (pre.length+1) (.eq::(Encoding.encodeTerm a++Encoding.encodeTerm b)) at whole
  obtain ⟨leftRead,rightRead⟩ := split_reads w (Encoding.encodeTerm a) (Encoding.encodeTerm b)
    (pre.length+2) whole.2.2
  exact ⟨rightRead,skip_into (term_span a) p w m (pre.length+2) g tm pk extra leftRead whole.2.1
    room guardCell scratch⟩

/-- Two physically linked skips can reuse the same marked scratch interval. -/
theorem skip_pair {xs ys : TapeMachine.Word} {h k : Nat} (a : Span xs h) (b : Span ys k)
    (w : TapeMachine.Word) (m : Memory) (pos g tm pk : Nat) (reads : Reads w pos (xs++ys))
    (fit : pos ≤ w.length+1) (room : g+1 ≤ pk) (guardCell : m g=none)
    (scratch : ∀ i, g < i → i ≤ g+1+max h k → m i ≠ some true) :
    let elapsed := (xs.length+3)+(ys.length+3)
    travelRun (sequence skipper skipper) w elapsed (beginAt (sequence skipper skipper) pos g tm pk m) =
      atCell (.inr true) (pos+(xs.length+ys.length)) g (tm+elapsed) (max pk (g+1+max h k+1)) m := by
  obtain ⟨one,two⟩ := split_reads w xs ys pos reads
  let firstPeak := max pk (g+1+h+1)
  have second := skip_span b w m (pos+xs.length) g (tm+(xs.length+3)) firstPeak two
    (end_fits w xs pos fit one) guardCell (fun i lo hi => scratch i lo (by omega))
  have run := skip_into a skipper w m pos g tm pk (ys.length+3) one fit room guardCell
    (fun i lo hi => scratch i lo (by omega))
  rw [second] at run
  change travelRun (sequence skipper skipper) w ((xs.length+3)+(ys.length+3))
      (beginAt (sequence skipper skipper) pos g tm pk m) =
    atCell (.inr true) (pos+xs.length+ys.length) g ((tm+(xs.length+3))+(ys.length+3))
      (max firstPeak (g+1+k+1)) m at run
  have high : max firstPeak (g+1+k+1) = max pk (g+1+max h k+1) := by dsimp only [firstPeak]; omega
  rw [Nat.add_assoc pos xs.length ys.length,Nat.add_assoc tm (xs.length+3) (ys.length+3),high] at run
  exact run

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.WordAdder.OperandStage.EqualityReader.SyntaxSkip
