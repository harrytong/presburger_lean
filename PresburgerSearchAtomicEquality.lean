module

public import PresburgerSearchTermMarker

/-! Interpret both operands of an original equality in the same physical accumulator. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality

/-- State 0 reads the high bit. States 1 and 2 remember whether all inspected
digits have the required pattern. State 3 enters from the right delimiter. -/
def nextDigit (test : Bool) (q : Fin 4) (b : Bool) : Fin 4 :=
  if !test then 1 else if q=0 then (if b then 2 else 1)
  else if q=1 ∧ b=true then 1 else 2

def writeDigit (test : Bool) (q : Fin 4) (b : Bool) : Bool :=
  if test || decide (q=0) then false else !b

def rewriteCode (test : Bool) (q : Fin 4) (v : Option Bool) : TapeMachine.Action 4 :=
  if q=3 then .move 0 v .stay .left else
    match v with
    | none => .halt (decide (q=1))
    | some b => .move (nextDigit test q b) (some (writeDigit test q b)) .stay .left

def rewind (test : Bool) := device (3 : Fin 4) (rewriteCode test)

def foldDigits (test : Bool) : List Bool → Fin 4 × List Bool
  | [] => (0,[])
  | b::xs =>
    let r := foldDigits test xs
    (nextDigit test r.1 b, writeDigit test r.1 b :: r.2)

theorem fold_state (test : Bool) (xs : List Bool) : (foldDigits test xs).1 ≠ 3 := by
  cases xs with
  | nil =>
    change (0 : Fin 4) ≠ 3
    decide
  | cons b xs =>
    change nextDigit test (foldDigits test xs).1 b ≠ 3
    unfold nextDigit
    split_ifs <;> decide

theorem fold_length (test : Bool) (xs : List Bool) : (foldDigits test xs).2.length=xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg Nat.succ ih

theorem before_word (m : Memory) (x i : Nat) (xs : List Bool) (v : Option Bool) (hi : i < x) :
    SearchCounter.put (fillWord m x xs) i v=fillWord (SearchCounter.put m i v) x xs := by
  funext j
  by_cases eqn : j=i
  · subst j
    rw [fill_outside xs (SearchCounter.put m i v) x i (Or.inl hi)]
    simp [SearchCounter.put]
  · exact (ite_eq_right eqn : SearchCounter.put (fillWord m x xs) i v j=fillWord m x xs j).trans
      (fill_agree_at xs m (SearchCounter.put m i v) x j (Or.inl (by simp [SearchCounter.put,eqn])))

theorem rewrite_digits (test : Bool) (w : TapeMachine.Word) (pos cap : Nat)
    (fit : pos ≤ w.length+1) (xs : List Bool) (c : Nat) (base : Memory)
    (space : c+xs.length+1 ≤ cap) :
    Walk (rewind test) w pos cap (.inl (0 : Fin 4)) (c+xs.length) (fillWord base (c+1) xs)
      (.inl (foldDigits test xs).1) c (fillWord base (c+1) (foldDigits test xs).2) := by
  induction xs generalizing c base with
  | nil => exact still _ _ _ _ _ _ _
  | cons b xs ih =>
    simp only [List.length_cons] at space ⊢
    let u := SearchCounter.put base (c+1) (some b)
    let q := (foldDigits test xs).1
    let ys := (foldDigits test xs).2
    let v := some (writeDigit test q b)
    let dirty := fillWord u (c+1+1) ys
    have rest := ih (c+1) u (by omega)
    have cell : dirty (c+1)=some b := (fill_outside ys u (c+1+1) (c+1) (Or.inl (by omega))).trans (ite_eq_left rfl)
    have same : SearchCounter.put u (c+1) v=SearchCounter.put base (c+1) v := by
      funext j
      by_cases e : j=c+1 <;> simp [u,SearchCounter.put,e]
    have update : SearchCounter.put dirty (c+1) v=fillWord (SearchCounter.put base (c+1) v) (c+1+1) ys := by
      rw [show dirty=fillWord u (c+1+1) ys by rfl,before_word u _ _ ys v (by omega),same]
    have regular : q ≠ 3 := fold_state test xs
    have action : rewriteCode test q (some b) =
        TapeMachine.Action.move (nextDigit test q b) v .stay .left := by
      unfold rewriteCode
      exact ite_eq_right regular
    have step := putStep (p:=rewind test) (cap:=cap) fit q (nextDigit test q b) (c+1) c
      dirty _ v .left ((congrArg (rewriteCode test q) cell).trans action) rfl update (by omega)
    rw [show c+(xs.length+1)=c+1+xs.length by omega]
    exact join rest step

/-- Both passes start and finish at the accumulator guard. The test pass carries
its verdict across the clearing of every result bit. -/
def sweep (test : Bool) := sequence walker (rewind test)

theorem sweep_run (test : Bool) (w : TapeMachine.Word) (pos c tm pk : Nat)
    (base : Memory) (xs : List Bool) (fit : pos ≤ w.length+1) (room : c+1 ≤ pk)
    (gate : base c=none) (edge : base (c+1+xs.length)=none) :
    let cap := max pk (c+1+xs.length+1)
    ∃ ticks high, c+1 ≤ high ∧ high ≤ cap ∧
      travelRun (sweep test) w ticks (beginAt (sweep test) pos c tm pk (fillWord base (c+1) xs))=
        atCell (.inr (decide ((foldDigits test xs).1=1))) pos c (tm+ticks) high
          (fillWord base (c+1) (foldDigits test xs).2) := by
  let cap := max pk (c+1+xs.length+1)
  have space : c+1+xs.length+1 ≤ cap := le_max_right _ _
  let raw := fillWord base (c+1) xs
  let ys := (foldDigits test xs).2
  let result := fillWord base (c+1) ys
  let q := (foldDigits test xs).1
  obtain ⟨a,h,home,hi,cross⟩ := forward_segment w pos c cap raw xs fit (fill_field xs base _ edge) space
    tm pk room (le_max_left _ _)
  have start := readStep (p:=rewind test) (cap:=cap) fit (3 : Fin 4) (0 : Fin 4)
    (c+1+xs.length) (c+xs.length) raw .left rfl (by change c+1+xs.length-1=c+xs.length; omega) (by omega)
  have work := join start (rewrite_digits test w pos cap fit xs c base (by omega))
  have empty : result c=none := (fill_outside ys base _ c (Or.inl (by omega))).trans gate
  have regular : q ≠ 3 := fold_state test xs
  have stop : Walk (rewind test) w pos cap (.inl q) c result (.inr (decide (q=1))) c result := by
    intro t peak lo small
    refine ⟨1,peak,lo,small,?_⟩
    rw [travel_one]
    change TapeMachine.perform w _ (rewriteCode test q (result c))=_
    rw [empty]
    simp only [rewriteCode,ite_eq_right regular]; rfl
  obtain ⟨b,z,lo,bound,back⟩ := join work stop (tm+a) h home hi
  have linked := timed_handoff walker (rewind test) w pos c tm pk pos (c+1+xs.length)
    h a b raw raw true fit room cross
  change travelRun (rewind test) w b (beginAt (rewind test) pos (c+1+xs.length) (tm+a) h raw)=_ at back
  rw [back] at linked
  refine ⟨a+b,z,lo,bound,?_⟩
  rw [← Nat.add_assoc tm a b]
  exact linked

def accept (lo : List Bool) (high : Bool) : Bool := !high && lo.all id

theorem bias_bits (lo : List Bool) (high : Bool) :
    foldDigits false (lo++[high])=((1 : Fin 4),lo.map Bool.not ++ [false]) := by
  induction lo with
  | nil => cases high <;> rfl
  | cons b xs ih =>
    simp only [List.cons_append,foldDigits,ih,List.map_cons]
    cases b <;> rfl

theorem match_bits (lo : List Bool) (high : Bool) :
    foldDigits true (lo++[high])=((if accept lo high then 1 else 2 : Fin 4),
      List.replicate (lo.length+1) false) := by
  induction lo with
  | nil => cases high <;> rfl
  | cons b xs ih =>
    have rep : List.replicate (xs.length+1+1) false=false :: List.replicate (xs.length+1) false := by
      rw [List.replicate_succ]
    simp only [List.cons_append,foldDigits,ih,List.length_cons,rep]
    cases high <;> cases b <;> cases h : xs.all id <;>
      simp [accept,h,nextDigit,writeDigit,List.all_cons]

theorem split_top (xs : List Bool) (n : Nat) (len : xs.length=n+1) :
    ∃ lo : List Bool, ∃ high : Bool, xs=lo++[high] ∧ lo.length=n := by
  induction xs generalizing n with
  | nil => simp at len
  | cons b xs ih =>
    cases n with
    | zero =>
      have empty : xs=[] := by cases xs <;> simp_all
      subst xs
      exact ⟨[],b,rfl,rfl⟩
    | succ n =>
      obtain ⟨lo,h,e,size⟩ := ih n (by simp only [List.length_cons] at len; omega)
      exact ⟨b::lo,h,by rw [e]; rfl,congrArg Nat.succ size⟩

theorem high_value (lo : List Bool) (h : Bool) :
    SearchCounter.number (lo++[h])=SearchCounter.number lo+(if h then 2^lo.length else 0) := by
  induction lo with
  | nil => cases h <;> rfl
  | cons b lo ih =>
    cases h <;> cases b <;> simp [SearchCounter.number,pow_succ] at ih ⊢ <;> omega

theorem complement_balance (lo : List Bool) :
    SearchCounter.number (lo.map Bool.not)+SearchCounter.number lo+1=2^lo.length := by
  induction lo with
  | nil => rfl
  | cons b lo ih =>
    cases b <;> simp [SearchCounter.number,pow_succ] <;> omega

theorem all_high (lo : List Bool) : lo.all id=true ↔ SearchCounter.number lo+1=2^lo.length := by
  induction lo with
  | nil => decide
  | cons b xs ih =>
    have small := SearchCounter.number_lt xs
    cases b <;> simp [List.all_cons,SearchCounter.number,pow_succ,ih] <;> omega

theorem bias_value (xs : List Bool) (n : Nat) (len : xs.length=n+1)
    (fits : SearchCounter.number xs < 2^n) :
    (foldDigits false xs).1=1 ∧ SearchCounter.number (foldDigits false xs).2+SearchCounter.number xs+1=2^n := by
  obtain ⟨lo,h,rfl,size⟩ := split_top xs n len
  rw [high_value] at fits
  have off : h=false := by cases h <;> simp_all
  subst h
  rw [bias_bits]
  refine ⟨rfl,?_⟩
  change SearchCounter.number (lo.map Bool.not ++ [false])+SearchCounter.number (lo++[false])+1=2^n
  simpa [high_value,size] using complement_balance lo

theorem match_value (xs : List Bool) (n : Nat) (len : xs.length=n+1) :
    (decide ((foldDigits true xs).1=1)=true ↔ SearchCounter.number xs+1=2^n) ∧
      (foldDigits true xs).2=List.replicate (n+1) false := by
  obtain ⟨lo,h,rfl,size⟩ := split_top xs n len
  rw [match_bits]
  have bound := SearchCounter.number_lt lo
  refine ⟨?_,by simp [size]⟩
  have ones := all_high lo
  cases h <;> cases bits : lo.all id <;>
    simp [accept,bits,high_value,size] at ones ⊢ <;> omega

/-- The same accumulator serves both operands. One spare high bit distinguishes
the two orders when the values differ. -/
def atomMachine := sequence (sequence (sequence (sequence (scanner (fun _ => true)) service)
  (sweep false)) service) (sweep true)

theorem evaluate_atom {base : Memory} {g : Nat} {vs : List (List Bool)} (lay : Bindings base g vs)
    (w : TapeMachine.Word) (a b : Term vs.length) (pos n tm pk : Nat)
    (read : Reads w pos (Encoding.encodeFormula (.eq a b)))
    (width : ∀ i : Fin vs.length, (bitsAt vs i.val).length < n+1)
    (fitsA : a.eval (envOf vs) < 2^n) (fitsB : b.eval (envOf vs) < 2^n) :
    let c := nearGuard g vs
    let k := n+1
    let P := marker 3 c k
    let h := max (rise a) (rise b)
    SearchCounter.Field base (c+1) (List.replicate k false) →
    (∀ i, c+1+k < i → i ≤ P+h+1 → base i=none) → c+1 ≤ pk →
    ∃ ticks high ans, (ans=true ↔ Original.eval (.eq a b) (envOf vs)) ∧
      high ≤ max pk (P+h+2) ∧
      travelRun atomMachine w ticks (beginAt atomMachine pos c tm pk base)=
        atCell (.inr ans) (pos+(Encoding.encodeFormula (.eq a b)).length) c (tm+ticks) high base := by
  dsimp only
  intro zero free room
  let c := nearGuard g vs
  let k := n+1
  let P := marker 3 c k
  let h := max (rise a) (rise b)
  let cap := max pk (P+h+2)
  let q := pos+1+(Encoding.encodeTerm a).length
  let dst := q+(Encoding.encodeTerm b).length
  let zeros := List.replicate k false
  change SearchCounter.Field base (c+1) zeros at zero
  change ∀ i, c+1+k < i → i ≤ P+h+1 → base i=none at free
  change c+1 ≤ pk at room
  have low : c+1+k+2 ≤ P := marker_lower 3 c k
  have H : P+h+2 ≤ cap := le_max_right _ _
  have ha : rise a ≤ h := le_max_left _ _
  have hb : rise b ≤ h := le_max_right _ _
  have gate : base c=none := youngest_end lay
  have edge : base (c+1+k)=none := by simpa only [zeros,List.length_replicate] using field_end _ _ _ zero
  have reset : fillWord base (c+1) zeros=base :=
    (set_digit_field zeros base base c zero (field_end _ _ _ zero) (fun _ _ => rfl)).symm
  have len0 : zeros.length=k := by simp [zeros]
  have num0 : SearchCounter.number zeros=0 := SearchCounter.FieldInit.zeros_value k
  obtain ⟨seen,pFit,rest⟩ := read
  have fit : pos ≤ w.length+1 := by omega
  obtain ⟨readA,readB⟩ := WordAdder.OperandStage.EqualityReader.SyntaxSkip.split_reads w
    (Encoding.encodeTerm a) (Encoding.encodeTerm b) (pos+1) rest
  have qFit := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ _ pFit readA
  have dstFit := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ _ qFit readB
  have first := scanner_run (Through.last (stop:=fun _ => true) .eq rfl) w pos c tm pk base
    (show Reads w pos [.eq] from ⟨seen,pFit,trivial⟩) room
  have safe0 : SearchCounter.number zeros+a.eval (envOf vs) < 2^k := by
    rw [num0,Nat.zero_add]
    change _ < 2^(n+1)
    rw [pow_succ]
    omega
  obtain ⟨ta,pa,xs,lx,vx,ba,ra⟩ := evaluate_from_blank lay w a (pos+1) k (tm+2) pk zeros
    len0 (by dsimp [k]; omega) width readA pFit safe0 zero
    (fun i lo hi => free i lo (by change i ≤ P+rise a+1 at hi; omega)) room
  rw [reset] at ra
  rw [num0,Nat.zero_add] at vx
  have leftRun := link_runs _ _ w fit room first ra
  change pa ≤ max pk (P+rise a+2) at ba
  have paCap : pa ≤ cap := ba.trans (max_le (le_max_left _ _) (by omega))
  have afterA := run_room service w ta (beginAt service (pos+1) c (tm+2) pk base) room
  rw [ra] at afterA
  have bias := bias_value xs n lx (by rw [vx]; exact fitsA)
  obtain ⟨tu,pu,homeU,bu,ru⟩ := sweep_run false w q c (tm+(2+ta)) pa base xs qFit afterA gate
    (by simpa only [lx] using edge)
  rw [bias.1] at ru
  have biasRun := link_runs _ _ w fit room leftRun ru
  let initial := (foldDigits false xs).2
  have linit : initial.length=k := (fold_length false xs).trans lx
  have balance : SearchCounter.number initial+a.eval (envOf vs)+1=2^n := by
    simpa only [initial,← vx] using bias.2
  have safeB : SearchCounter.number initial+b.eval (envOf vs) < 2^k := by
    change _ < 2^(n+1)
    rw [pow_succ]
    omega
  have puCap : pu ≤ cap := bu.trans (max_le paCap (by rw [lx]; omega))
  obtain ⟨tb,pb,ys,ly,vy,bb,rb⟩ := evaluate_from_blank lay w b q k (tm+(2+ta+tu)) pu initial
    linit (by dsimp [k]; omega) width readB qFit safeB zero
    (fun i lo hi => free i lo (by change i ≤ P+rise b+1 at hi; omega)) homeU
  have operands := link_runs _ _ w fit room biasRun rb
  change pb ≤ max pu (P+rise b+2) at bb
  have pbCap : pb ≤ cap := bb.trans (max_le puCap (by omega))
  have afterB := run_room service w tb (beginAt service q c (tm+(2+ta+tu)) pu (fillWord base (c+1) initial)) homeU
  rw [rb] at afterB
  obtain ⟨tc,pc,_,bc,rc⟩ := sweep_run true w dst c (tm+(2+ta+tu+tb)) pb base ys dstFit afterB gate
    (by simpa only [ly] using edge)
  have answer := match_value ys n ly
  have clean : fillWord base (c+1) (foldDigits true ys).2=base := by rw [answer.2]; exact reset
  rw [clean] at rc
  let prefixMachine := sequence (sequence (sequence (scanner (fun _ => true)) service) (sweep false)) service
  have linked := timed_handoff prefixMachine (sweep true) w pos c tm pk dst c pb (2+ta+tu+tb) tc
    base (fillWord base (c+1) ys) true fit room operands
  rw [rc] at linked
  have endSpace : c+1+ys.length+1 ≤ cap := by
    calc
      c+1+ys.length+1 = c+1+k+1 := by rw [ly]
      _ ≤ c+1+k+2 := Nat.le_succ _
      _ ≤ P := low
      _ ≤ P+h+2 := by omega
      _ ≤ cap := H
  have finalPeak : pc ≤ cap := bc.trans (max_le pbCap endSpace)
  refine ⟨2+ta+tu+tb+tc,pc,decide ((foldDigits true ys).1=1),?_,finalPeak,?_⟩
  · change _ ↔ a.eval (envOf vs)=b.eval (envOf vs)
    rw [answer.1]
    omega
  · have endAt : pos+(Encoding.encodeFormula (.eq a b)).length=dst := by
      simp only [Encoding.encodeFormula,List.length_cons,List.length_append,dst,q]
      omega
    rw [endAt,← Nat.add_assoc tm (2+ta+tu+tb) tc]
    exact linked

/-- A syntactic choice of width discharges both operand-value hypotheses. -/
theorem operand_bounds {vs : List (List Bool)} (a b : Term vs.length) (bits L : Nat)
    (vars : ∀ i : Fin vs.length, (bitsAt vs i.val).length ≤ bits)
    (la : (Encoding.encodeTerm a).length ≤ L) (lb : (Encoding.encodeTerm b).length ≤ L) :
    a.eval (envOf vs) < 2^(bits+L) ∧ b.eval (envOf vs) < 2^(bits+L) :=
  ⟨WordAdder.term_fits a (fun i => bitsAt vs i.val) bits L vars la,
    WordAdder.term_fits b (fun i => bitsAt vs i.val) bits L vars lb⟩

theorem length_bounded_atom {base : Memory} {g : Nat} {vs : List (List Bool)}
    (lay : Bindings base g vs) (w : TapeMachine.Word) (a b : Term vs.length)
    (pos bits L tm pk : Nat) (read : Reads w pos (Encoding.encodeFormula (.eq a b)))
    (vars : ∀ i : Fin vs.length, (bitsAt vs i.val).length ≤ bits)
    (la : (Encoding.encodeTerm a).length ≤ L) (lb : (Encoding.encodeTerm b).length ≤ L) :
    let c := nearGuard g vs
    let k := bits+L+1
    let P := marker 3 c k
    let h := max (rise a) (rise b)
    SearchCounter.Field base (c+1) (List.replicate k false) →
    (∀ i, c+1+k < i → i ≤ P+h+1 → base i=none) → c+1 ≤ pk →
    ∃ ticks high ans, (ans=true ↔ Original.eval (.eq a b) (envOf vs)) ∧
      high ≤ max pk (P+h+2) ∧
      travelRun atomMachine w ticks (beginAt atomMachine pos c tm pk base)=
        atCell (.inr ans) (pos+(Encoding.encodeFormula (.eq a b)).length) c (tm+ticks) high base := by
  have vals := operand_bounds a b bits L vars la lb
  exact evaluate_atom lay w a b pos (bits+L) tm pk read
    (fun i => (vars i).trans_lt (by omega)) vals.1 vals.2

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality
