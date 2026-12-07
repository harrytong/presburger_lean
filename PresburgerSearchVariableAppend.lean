module

public import PresburgerSearchVariableHandoff

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend

/-! A cursor marks the end of the output while the occurrence service uses the
clear cells on its right. After the rank write, erase the unused row suffix.
Shuttle one bit at a time from the remaining word to the cursor. -/

def seed : TapeMachine.Program where
  states := 2
  start := 0
  transition q _ _ := if q.val = 0 then .move 1 (some true) .stay .right else .halt true

def look (b : Bool) : Fin 13 := if b then 5 else 4
def shuttle (b more : Bool) : Fin 13 :=
  if more then (if b then 7 else 6) else (if b then 9 else 8)

def transfer (q : Fin 13) (v : Option Bool) : TapeMachine.Action 13 :=
  match q.val with
  | 0 => if v.isSome then .move 0 none .stay .right else .move 1 v .stay .left
  | 1 => if v.isSome then .move 2 v .stay .stay else .move 1 v .stay .left
  | 2 => if v.isSome then .move 2 v .stay .left else .move 3 v .stay .right
  | 3 => match v with
         | none => .halt false
         | some b => .move (look b) none .stay .right
  | 4 => .move (shuttle false v.isSome) v .stay .left
  | 5 => .move (shuttle true v.isSome) v .stay .left
  | 6 | 7 | 8 | 9 =>
    if v.isSome then .move (if q.val < 8 then 10 else 12)
      (some (decide (q.val = 7 ∨ q.val = 9))) .stay .right
    else .move q v .stay .left
  | 10 => .move 11 (some true) .stay .right
  | 11 => if v.isSome then .move 3 v .stay .stay else .move 11 v .stay .right
  | _ => .halt true

theorem look_action (b : Bool) (v : Option Bool) :
    transfer (look b) v = .move (shuttle b v.isSome) v .stay .left := by
  cases b <;> rfl

def compactor : TapeMachine.Program where
  states := 13
  start := 0
  transition q _ v := transfer q v

def writer := sequence seed (sequence VariableHandoff.machine compactor)

theorem writer_states : writer.states = 89 := rfl

abbrev Path (w : Word) (p cap : Nat) (q : Fin 13) (x : Nat) (m : Memory)
    (r : Fin 13) (y : Nat) (u : Memory) :=
  FrameStack.Route compactor w cap (.inl q) p x m (.inl r) p y u

theorem step {w : Word} {p cap : Nat} (fit : p ≤ w.length+1) (q r : Fin 13)
    (x y : Nat) (m u : Memory) (v : Option Bool) (dw : TapeMachine.Motion)
    (rule : transfer q (m x) = .move r v .stay dw) (wp : TapeMachine.shift x dw = y)
    (space : y+1 ≤ cap) (write : SearchCounter.put m x v = u) : Path w p cap q x m r y u := by
  intro t h room old
  refine ⟨1,max h (y+1),le_max_right _ _,max_le old space,?_⟩
  let start : TapeMachine.Config compactor.states := atCell (.inl q) p x t h m
  have tick : travelRun compactor w 1 start = TapeMachine.perform w start (.move r v .stay dw) :=
    congrArg (TapeMachine.perform w start) rule
  refine tick.trans ?_
  change atCell (n:=compactor.states) (.inl r) (min p (w.length+1)) (TapeMachine.shift x dw)
      (t+1) (max h (TapeMachine.shift x dw+1)) (SearchCounter.put m x v) =
    atCell (n:=compactor.states) (.inl r) p y (t+1) (max h (y+1)) u
  rw [min_eq_left fit, wp, write]

theorem pass {w : Word} {p cap : Nat} (fit : p ≤ w.length+1) (q r : Fin 13)
    (x y : Nat) (m : Memory) (dw : TapeMachine.Motion)
    (rule : transfer q (m x) = .move r (m x) .stay dw) (wp : TapeMachine.shift x dw = y)
    (space : y+1 ≤ cap) : Path w p cap q x m r y m :=
  step fit q r x y m m _ dw rule wp space (SearchCounter.put_read _ _)

theorem idle {w : Word} {p cap : Nat} (q : Fin 13) (x : Nat) (m : Memory) :
    Path w p cap q x m q x m := by
  intro t h room old
  exact ⟨0,h,room,old,rfl⟩

theorem walk_left {w : Word} {p cap : Nat} (fit : p ≤ w.length+1) (q : Fin 13)
    (m : Memory) (lo hi : Nat) (ord : lo ≤ hi) (space : hi+1 ≤ cap)
    (rule : ∀ z, lo < z → z ≤ hi → transfer q (m z) = .move q (m z) .stay .left) :
    Path w p cap q hi m q lo m := by
  induction hi with
  | zero => have e : lo = 0 := by omega
            subst lo; exact idle _ _ _
  | succ hi ih =>
    by_cases e : lo = hi+1
    · subst lo; exact idle _ _ _
    · exact FrameStack.follow (pass fit q q (hi+1) hi m .left (rule _ (by omega) le_rfl) rfl (by omega))
        (ih (by omega) (by omega) (fun z a b => rule z a (by omega)))

theorem walk_right {w : Word} {p cap : Nat} (fit : p ≤ w.length+1) (q : Fin 13)
    (m : Memory) (lo hi : Nat) (ord : lo ≤ hi) (space : hi+1 ≤ cap)
    (rule : ∀ z, lo ≤ z → z < hi → transfer q (m z) = .move q (m z) .stay .right) :
    Path w p cap q lo m q hi m := by
  induction hi with
  | zero => have e : lo = 0 := by omega
            subst lo; exact idle _ _ _
  | succ hi ih =>
    by_cases e : lo = hi+1
    · subst lo; exact idle _ _ _
    · exact FrameStack.follow (ih (by omega) (by omega) (fun z a b => rule z a (by omega)))
        (pass fit q q hi (hi+1) m .right (rule _ (by omega) (by omega)) rfl space)

theorem put_before (m : Memory) (d s : Nat) (v : Option Bool) (bs : List Bool) (lt : d < s) :
    deposit (SearchCounter.put m d v) s bs = SearchCounter.put (deposit m s bs) d v := by
  induction bs generalizing m s with
  | nil => rfl
  | cons b bs ih =>
    simp only [deposit,put_swap m d s v (some b) (by omega)]
    exact ih _ _ (by omega)

theorem first_bit (m : Memory) (s : Nat) (b : Bool) (bs : List Bool) :
    deposit m s (b::bs) s = some b := by
  rw [deposit,deposit_out (SearchCounter.put m s (some b)) (s+1) s bs (Or.inl (by omega))]
  simp [SearchCounter.put]

theorem same_bit (m u : Memory) (s z : Nat) (bs : List Bool)
    (lo : s ≤ z) (hi : z < s+bs.length) : deposit m s bs z = deposit u s bs z := by
  induction bs generalizing m u s with
  | nil => simp at hi; omega
  | cons b bs ih =>
    by_cases e : z = s
    · subst z; simp only [first_bit]
    · simp only [List.length_cons] at hi
      exact ih _ _ _ (by omega) (by omega)

theorem fill_deposit (m : Memory) (s : Nat) (bs : List Bool) : fillWord m s bs = deposit m s bs := by
  induction bs generalizing m s with
  | nil => rfl
  | cons b bs ih => exact ih _ _

/-- Erase a contiguous row tail, with equality of the whole resulting tape. -/
theorem erase_tail {w : Word} {p cap : Nat} (fit : p ≤ w.length+1) (y n : Nat) (m clean : Memory)
    (space : y+n+1 ≤ cap)
    (outside : ∀ z, z < y ∨ y+n ≤ z → m z = clean z)
    (dirty : ∀ z, y ≤ z → z < y+n → (m z).isSome = true)
    (clear : ∀ z, y ≤ z → z < y+n → clean z = none) :
    Path w p cap 0 y m 0 (y+n) clean := by
  induction n generalizing m y with
  | zero =>
    have e : m = clean := funext (fun z => outside z (by omega))
    subst m; exact idle _ _ _
  | succ n ih =>
    let u := SearchCounter.put m y none
    have one : Path w p cap 0 y m 0 (y+1) u :=
      step fit 0 0 y (y+1) m u none .right (by simp [transfer,dirty y le_rfl (by omega)]) rfl (by omega) rfl
    have rest : Path w p cap 0 (y+1) u 0 (y+1+n) clean := by
      apply ih (y:=y+1) (m:=u) (by omega)
      · intro z hz
        by_cases e : z = y
        · subst z; simp [u,SearchCounter.put,clear y le_rfl (by omega)]
        · simpa only [u,SearchCounter.put,ite_eq_right e] using outside z (by omega)
      · intro z lo hi
        simpa only [u,SearchCounter.put,ite_eq_right (show z ≠ y by omega)] using dirty z (by omega) (by omega)
      · intro z lo hi
        exact clear z (by omega) (by omega)
    simpa only [show y+1+n = y+(n+1) by omega] using FrameStack.follow one rest

theorem halt_copy {w : Word} {p cap : Nat} (d : Nat) (m : Memory) :
    FrameStack.Route compactor w cap (.inl (12 : Fin 13)) p d m (.inr true) p d m := by
  intro t h lo hi
  exact ⟨1,h,lo,hi,by rw [travel_one]; rfl⟩

def hasTail (bs : List Bool) : Bool := !bs.isEmpty
def cursorTape (m : Memory) (d s : Nat) (bits : List Bool) :=
  deposit (SearchCounter.put m d (some true)) s bits

theorem move_bit {w : Word} {p cap : Nat} (fit : p ≤ w.length+1)
    (d s : Nat) (m : Memory) (b : Bool) (bs : List Bool)
    (apart : d+2 ≤ s) (space : s+bs.length+2 ≤ cap)
    (clear : ∀ z, d ≤ z → z ≤ s+1+bs.length → m z = none) :
    Path w p cap 3 s (cursorTape m d s (b::bs)) (if hasTail bs then 10 else 12)
      (d+1) (deposit (SearchCounter.put m d (some b)) (s+1) bs) := by
  let mark := SearchCounter.put m d (some true)
  let u := deposit mark (s+1) bs
  have free : ∀ z, d < z → z ≤ s → u z = none := by
    intro z low high
    rw [show u z = mark z from deposit_out _ _ _ _ (Or.inl (by omega))]
    simp [mark,SearchCounter.put,show z ≠ d by omega,clear z (by omega) (by omega)]
  have flag : u d = some true := by
    rw [show u d = mark d from deposit_out _ _ _ _ (Or.inl (by omega))]
    simp [mark,SearchCounter.put]
  have next : (u (s+1)).isSome = hasTail bs := by
    cases bs with
    | nil => simp [u,deposit,mark,SearchCounter.put,show s+1 ≠ d by omega,clear (s+1) (by omega) (by simp),hasTail]
    | cons c cs => rw [show u (s+1) = some c from first_bit _ _ _ _]; rfl
  have wipe : SearchCounter.put (cursorTape m d s (b::bs)) s none = u := by
    change SearchCounter.put (deposit (SearchCounter.put mark s (some b)) (s+1) bs) s none = u
    rw [put_before mark s (s+1) (some b) bs (by omega),put_twice]
    change SearchCounter.put u s none = u
    simpa only [free s (by omega) le_rfl] using SearchCounter.put_read u s
  have read := step (cap:=cap) fit 3 (look b) s (s+1) (cursorTape m d s (b::bs)) u none .right
    (by change transfer 3 (deposit mark s (b::bs) s) = _; rw [first_bit]; rfl) rfl (by omega) wipe
  have inspect := pass (cap:=cap) fit (look b) (shuttle b (hasTail bs)) (s+1) s u .left
    (by rw [look_action,next]) rfl (by omega)
  have seek := walk_left (cap:=cap) fit (shuttle b (hasTail bs)) u d s (by omega) (by omega) (by
    intro z lo hi
    rw [free z lo hi]
    cases b <;> cases hasTail bs <;> rfl)
  have write : SearchCounter.put u d (some b) = deposit (SearchCounter.put m d (some b)) (s+1) bs := by
    change SearchCounter.put (deposit (SearchCounter.put m d (some true)) (s+1) bs) d _ = _
    rw [put_before m d (s+1) (some true) bs (by omega),put_twice,put_before m d (s+1) (some b) bs (by omega)]
  have deliver := step (cap:=cap) fit (shuttle b (hasTail bs)) (if hasTail bs then 10 else 12) d (d+1) u _
    (some b) .right (by rw [flag]; cases b <;> cases hasTail bs <;> rfl) rfl (by omega) write
  exact FrameStack.follow read (FrameStack.follow inspect (FrameStack.follow seek deliver))

theorem copy_word {w : Word} {p cap : Nat} (fit : p ≤ w.length+1) (d s : Nat)
    (m : Memory) (b : Bool) (bs : List Bool) (apart : d+2 ≤ s) (space : s+bs.length+2 ≤ cap)
    (clear : ∀ z, d ≤ z → z ≤ s+1+bs.length → m z = none) :
    FrameStack.Route compactor w cap (.inl (3 : Fin 13)) p s (cursorTape m d s (b::bs))
      (.inr true) p (d+(b::bs).length) (deposit m d (b::bs)) := by
  induction bs generalizing d s m b with
  | nil =>
    exact FrameStack.follow (move_bit fit d s m b [] apart space clear) (halt_copy _ _)
  | cons c cs ih =>
    let m' := SearchCounter.put m d (some b)
    let u := deposit m' (s+1) (c::cs)
    let v := cursorTape m' (d+1) (s+1) (c::cs)
    have size : (c::cs).length = cs.length+1 := rfl
    have first : Path w p cap 3 s (cursorTape m d s (b::c::cs)) 10 (d+1) u :=
      move_bit fit d s m b (c::cs) apart space clear
    have flag := step (cap:=cap) fit 10 11 (d+1) (d+2) u v (some true) .right rfl rfl (by omega)
      (put_before m' (d+1) (s+1) (some true) (c::cs) (by omega)).symm
    have right := walk_right (cap:=cap) fit 11 v (d+2) (s+1) (by omega) (by omega) (by
      intro z lo hi
      have original : m z = none := clear z (by omega) (by omega)
      have atZ : v z = none := by
        change deposit _ _ _ z = none
        rw [deposit_out _ _ _ _ (Or.inl hi)]
        simp [m',SearchCounter.put,show z ≠ d+1 by omega,show z ≠ d by omega,original]
      rw [atZ]; rfl)
    have start := pass (cap:=cap) fit 11 3 (s+1) (s+1) v .stay (by
      have atS : v (s+1) = some c := first_bit _ _ _ _
      rw [atS]; rfl) rfl (by omega)
    have rest := ih (d+1) (s+1) m' c (by omega) (by omega) (by
      intro z lo hi
      simp [m',SearchCounter.put,show z ≠ d by omega,clear z (by omega) (by omega)])
    have addr : d+1+(c::cs).length = d+(b::c::cs).length := by simp only [List.length_cons]; omega
    rw [addr] at rest
    exact FrameStack.follow first (FrameStack.follow flag (FrameStack.follow right (FrameStack.follow start rest)))

/-- Beginning at the end of the payload, discard any occupied cells up to
the blank at r. Enter the bit shuttle at the first payload bit. -/
theorem compact_run {w : Word} {p cap : Nat} (fit : p ≤ w.length+1) (d s r : Nat)
    (m dirty : Memory) (bs : List Bool) (positive : 0 < bs.length)
    (apart : d+2 ≤ s) (ends : s+bs.length ≤ r) (space : r+1 ≤ cap)
    (clear : ∀ z, d ≤ z → z ≤ r → m z = none)
    (outside : ∀ z, z < s+bs.length ∨ r ≤ z → dirty z = cursorTape m d s bs z)
    (tail : ∀ z, s+bs.length ≤ z → z < r → (dirty z).isSome = true) :
    Service compactor w cap p (s+bs.length) dirty p (d+bs.length) (deposit m d bs) := by
  let y := s+bs.length
  let clean := cursorTape m d s bs
  have sy : s < y := by dsimp [y]; omega
  have yr : y ≤ r := ends
  have empty : ∀ z, y ≤ z → z ≤ r → clean z = none := by
    intro z lo hi
    change deposit _ s bs z = none
    rw [deposit_out _ _ _ _ (Or.inr lo)]
    simp [SearchCounter.put,show z ≠ d by omega,clear z (by omega) hi]
  have occupied : ∀ z, s ≤ z → z < y → (clean z).isSome = true :=
    fun z lo hi => deposit_full _ _ _ _ lo hi
  have sweep := erase_tail (cap:=cap) fit y (r-y) dirty clean (by omega)
    (fun z hz => outside z (by change z < y ∨ r ≤ z; omega))
    (fun z lo hi => tail z lo (by omega)) (fun z lo hi => empty z lo (by omega))
  rw [show y+(r-y) = r by omega] at sweep
  have turn := pass (cap:=cap) fit 0 1 r (r-1) clean .left (by rw [empty r yr le_rfl]; rfl) rfl (by omega)
  have back := walk_left (cap:=cap) fit 1 clean (y-1) (r-1) (by omega) (by omega) (by
    intro z lo hi; rw [empty z (by omega) (by omega)]; rfl)
  have lastBit := pass (cap:=cap) fit 1 2 (y-1) (y-1) clean .stay
    (by simp [transfer,occupied (y-1) (by omega) (by omega)]) rfl (by omega)
  have rewind := walk_left (cap:=cap) fit 2 clean (s-1) (y-1) (by omega) (by omega) (by
    intro z lo hi; simp [transfer,occupied z (by omega) (by omega)])
  have gap : clean (s-1) = none := by
    change deposit _ s bs (s-1) = none
    rw [deposit_out _ _ _ _ (Or.inl (by omega))]
    simp [SearchCounter.put,show s-1 ≠ d by omega,clear (s-1) (by omega) (by omega)]
  have enter := pass (cap:=cap) fit 2 3 (s-1) s clean .right (by rw [gap]; rfl)
    (by change s-1+1 = s; omega) (by omega)
  apply FrameStack.follow sweep
  apply FrameStack.follow turn
  apply FrameStack.follow back
  apply FrameStack.follow lastBit
  apply FrameStack.follow rewind
  apply FrameStack.follow enter
  cases bs with
  | nil => simp at positive
  | cons b bs =>
    simp only [List.length_cons] at ends
    exact copy_word fit d s m b bs apart (by omega) (fun z lo hi => clear z lo (by omega))

theorem seed_run {w : Word} {p cap : Nat} (a : Nat) (m : Memory)
    (fit : p ≤ w.length+1) (space : a+2 ≤ cap) :
    Service seed w cap p a m p (a+1) (SearchCounter.put m a (some true)) := by
  let u := SearchCounter.put m a (some true)
  have first : FrameStack.Route seed w cap (.inl seed.start) p a m (.inl (1 : Fin 2)) p (a+1) u := by
    intro t h lo hi
    refine ⟨1,max h (a+2),le_max_right _ _,max_le hi space,?_⟩
    rw [travel_one]
    change atCell _ (min p (w.length+1)) (a+1) (t+1) (max h (a+2)) u = _
    rw [min_eq_left fit]
  apply FrameStack.follow first
  intro t h lo hi
  exact ⟨1,h,lo,hi,by rw [travel_one]; rfl⟩

def variableBits (j : Nat) := ScanWriter.bits (.var :: Encoding.encodeIndex j)

theorem variable_size (j : Nat) : (variableBits j).length = used j+4 := by
  change (packed .header ++ ScanWriter.bits (Encoding.encodeIndex j)).length=_
  rw [index_bits,List.length_append,List.length_append,step_length]
  change 4+(4*j+4)=(4+4*j)+4
  omega

theorem index_size (i : Nat) : (Encoding.encodeIndex i).length = i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => change (Encoding.encodeIndex i).length+1 = i+1+1; rw [ih]

def budget (a c L : Nat) := guardPos (a+1) c L+8*L+6

theorem budget_length (w : Word) (a c : Nat) (fit : c ≤ w.length+1) :
    budget a c w.length ≤ a+10*w.length+10 := by
  have h := cap_length w (a+1) c fit
  unfold budget
  omega

/-- Append on arbitrary exterior memory, keeping the original input and the
already-written output. Only the cells occupied by the new encoding change. -/
theorem append_variable (formula : Original.Syntax 0) (pre tail : Word) (i a : Nat) (base : Memory)
    (source : Encoding.encodeFormula formula = pre++((Encoding.Token.var::Encoding.encodeIndex i)++tail)) :
    let w := Encoding.encodeFormula formula
    let c := pre.length+1
    let cap := budget a c w.length
    (∀ z, a ≤ z → z ≤ cap → base z = none) →
    ∃ j, AtRank (rowAt w pre.length) i j ∧
      Service writer w cap c a base (c+1+i+1) (a+(variableBits j).length) (deposit base a (variableBits j)) := by
  dsimp only
  let w := Encoding.encodeFormula formula
  let c := pre.length+1
  let g := guardPos (a+1) c w.length
  let cap := budget a c w.length
  let s := g-3
  let mark := SearchCounter.put base a (some true)
  let slots := rowAt w pre.length
  let r := g+1+(pack slots).length
  change (∀ z, a ≤ z → z ≤ cap → base z = none) → ∃ j, AtRank slots i j ∧
    Service writer w cap c a base (c+1+i+1) (a+(variableBits j).length) (deposit base a (variableBits j))
  intro clear
  have len : w.length = pre.length+(1+(i+1)+tail.length) := by
    change (Encoding.encodeFormula formula).length = _
    rw [source]; simp only [List.length_append,List.length_cons,index_size]; omega
  have fit : c ≤ w.length+1 := by dsimp [c]; omega
  have dstFit : c+1+i+1 ≤ w.length+1 := by dsimp [c]; omega
  have dims : g = a+1+c+w.length+2 := rfl
  have capEq : cap = g+8*w.length+6 := rfl
  have firstPos : 0 < c := by dsimp [c]; omega
  have gap : a+2 ≤ s := by dsimp [s]; omega
  have align : s+4 = g+1 := by dsimp [s]; omega
  have num : slots.length = (PrefixWriter.scan w).length+1 := by
    change (cutRow (w.take pre.length) (w.drop pre.length)).length = _
    rw [cut_length,List.take_append_drop]; rfl
  have rowSize : (pack slots).length = 4*slots.length := pack_length _
  have rEq : r = g+1+(pack slots).length := rfl
  have sr : r+1 ≤ cap := by have h := PrefixWriter.scan_length w; omega
  have start := seed_run (cap:=cap) a base fit (by omega)
  obtain ⟨j,rank,_,body⟩ := closed_occurrence formula pre tail i (a+1) mark source (by
    intro z lo hi
    simp [mark,SearchCounter.put,show z ≠ a by omega,clear z (by omega) hi])
  let bs := variableBits j
  have sizes : bs.length = used j+4 := variable_size j
  have count : bs.length = 4+4*j+4 := sizes
  have ranked : j+1 ≤ slots.length := by
    obtain ⟨left,right,hrow,_,hj⟩ := rank
    change slots = left++true::right at hrow
    rw [hrow,List.length_append,List.length_cons]; omega
  have endpoint : s+bs.length ≤ r := by omega
  let dirty := deposit (rowTape mark g w pre.length) s bs
  have hand : Service VariableHandoff.machine w cap c (a+1) mark (c+1+i+1) (s+bs.length) dirty := by
    change Service VariableHandoff.machine w cap c (a+1) mark (c+1+i+1) (s+(used j+4))
      (fillWord (rowTape mark g w pre.length) s bs) at body
    simpa only [sizes,dirty,fill_deposit] using body
  refine ⟨j,rank,join_service (p:=seed) (q:=sequence VariableHandoff.machine compactor) fit start
    (join_service (p:=VariableHandoff.machine) (q:=compactor) fit hand ?_)⟩
  apply compact_run dstFit a s r base dirty bs (by omega) gap endpoint sr
    (fun z lo hi => clear z lo (by omega))
  · intro z hz
    change deposit (deposit mark (g+1) (pack slots)) s bs z = deposit mark s bs z
    by_cases inside : s ≤ z ∧ z < s+bs.length
    · exact same_bit _ _ _ _ _ inside.1 inside.2
    · have out : z < s ∨ s+bs.length ≤ z := by omega
      rw [deposit_out (deposit mark (g+1) (pack slots)) s z bs out,deposit_out mark s z bs out]
      exact deposit_out _ _ _ _ (by omega)
  · intro z lo hi
    change (deposit (deposit mark (g+1) (pack slots)) s bs z).isSome = true
    rw [deposit_out _ _ _ _ (Or.inr lo)]
    exact deposit_full _ _ _ _ (by omega) (by omega)

/-- An existing packed output prefix can be supplied directly and the same
layout is available to the next append. -/
theorem append_after (formula : Original.Syntax 0) (pre tail : Word) (i first : Nat) (base : Memory)
    (prior : List Bool)
    (source : Encoding.encodeFormula formula = pre++((Encoding.Token.var::Encoding.encodeIndex i)++tail)) :
    let w := Encoding.encodeFormula formula
    let c := pre.length+1
    let a := first+prior.length
    let cap := budget a c w.length
    (∀ z, a ≤ z → z ≤ cap → base z = none) →
    ∃ j, AtRank (rowAt w pre.length) i j ∧
      Service writer w cap c a (deposit base first prior) (c+1+i+1) (a+(variableBits j).length)
        (deposit base first (prior++variableBits j)) := by
  dsimp only
  intro clear
  obtain ⟨j,rank,run⟩ := append_variable formula pre tail i (first+prior.length) (deposit base first prior) source
    (fun z lo hi => (deposit_out base first z prior (Or.inr lo)).trans (clear z lo hi))
  exact ⟨j,rank,by rw [deposit_append]; exact run⟩

theorem bounded_append (formula : Original.Syntax 0) (pre tail : Word) (i a : Nat) (base : Memory)
    (source : Encoding.encodeFormula formula = pre++((Encoding.Token.var::Encoding.encodeIndex i)++tail)) :
    let w := Encoding.encodeFormula formula
    let c := pre.length+1
    (∀ z, a ≤ z → z ≤ budget a c w.length → base z = none) →
    ∃ j t h, AtRank (rowAt w pre.length) i j ∧ h ≤ a+10*w.length+10 ∧
      travelRun writer w t (beginAt writer c a 0 (a+1) base) =
        atCell (.inr true) (c+1+i+1) (a+(variableBits j).length) t h (deposit base a (variableBits j)) := by
  dsimp only
  intro clear
  let w := Encoding.encodeFormula formula
  let c := pre.length+1
  have fit : c ≤ w.length+1 := by
    change pre.length+1 ≤ (Encoding.encodeFormula formula).length+1
    rw [source]; simp only [List.length_append]; omega
  obtain ⟨j,rank,service⟩ := append_variable formula pre tail i a base source clear
  have space : a+1 ≤ budget a c w.length := by unfold budget guardPos; omega
  obtain ⟨t,h,_,small,run⟩ := service 0 (a+1) le_rfl space
  refine ⟨j,t,h,rank,small.trans (budget_length w a c fit),?_⟩
  exact run.trans (congrArg (fun clock => atCell (n:=writer.states) (.inr true)
    (c+1+i+1) (a+(variableBits j).length) clock h (deposit base a (variableBits j))) (Nat.zero_add t))

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend
