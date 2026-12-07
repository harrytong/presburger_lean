module

public import PresburgerSearchEarlierRow

/-! Operational correctness of the backward pass on an arbitrary token prefix. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical

def deposit (m : Memory) (x : Nat) : List Bool → Memory
  | [] => m
  | b :: bs => deposit (SearchCounter.put m x (some b)) (x+1) bs

theorem deposit_append (m : Memory) (x : Nat) (a b : List Bool) :
    deposit m x (a++b) = deposit (deposit m x a) (x+a.length) b := by
  induction a generalizing m x with
  | nil => rfl
  | cons v vs ih =>
    simpa only [List.cons_append, deposit,List.length_cons,show x+1+vs.length = x+(vs.length+1) by omega] using
      ih (SearchCounter.put m x (some v)) (x+1)

theorem deposit_out (m : Memory) (x i : Nat) (bs : List Bool)
    (outside : i < x ∨ x+bs.length ≤ i) : deposit m x bs i = m i := by
  induction bs generalizing m x with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at outside
    rw [deposit,ih _ _ (by omega)]
    simp [SearchCounter.put,show i ≠ x by omega]

theorem deposit_full (m : Memory) (x i : Nat) (bs : List Bool)
    (lo : x ≤ i) (hi : i < x+bs.length) : (deposit m x bs i).isSome = true := by
  induction bs generalizing m x with
  | nil => simp at hi; omega
  | cons b bs ih =>
    simp only [List.length_cons] at hi
    by_cases eqn : i = x
    · subst i
      rw [deposit,deposit_out _ _ _ _ (Or.inl (by omega))]
      simp [SearchCounter.put]
    · exact ih _ _ (by omega) (by omega)

def pack : List Bool → List Bool
  | [] => []
  | b::bs => [b,false,false,false] ++ pack bs

theorem pack_append (xs ys : List Bool) : pack (xs++ys) = pack xs++pack ys := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,pack,ih,List.append_assoc]

theorem pack_length (xs : List Bool) : (pack xs).length = 4*xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    change (pack bs).length+1+1+1+1 = 4*(bs.length+1)
    omega

def image (base : Memory) (g k : Nat) (bits : List Bool) :=
  counted (deposit base (g+1) bits) (g-k) g

theorem image_left (base : Memory) (g k i : Nat) (bs : List Bool) (le : i ≤ g) :
    image base g k bs i = if (g-k ≤ i ∧ i < g) then some false else base i := by
  simp only [image,counted,deposit_out base (g+1) i bs (Or.inl (by omega))]

theorem image_full (base : Memory) (g k i : Nat) (bs : List Bool)
    (lo : g < i) (hi : i ≤ g+bs.length) : (image base g k bs i).isSome = true := by
  simp only [image,counted,ite_eq_right (show ¬(g-k ≤ i ∧ i < g) by omega)]
  exact deposit_full _ _ _ _ (by omega) (by omega)

theorem image_edge (base : Memory) (g k : Nat) (bs : List Bool) :
    image base g k bs (g+bs.length+1) = base (g+bs.length+1) := by
  have outside : ¬(g-k ≤ g+bs.length+1 ∧ g+bs.length+1 < g) := by omega
  simp only [image,counted,ite_eq_right outside,deposit_out base (g+1) (g+bs.length+1) bs (Or.inr (by omega))]

theorem image_snoc (base : Memory) (g k : Nat) (bs : List Bool) (b : Bool) :
    SearchCounter.put (image base g k bs) (g+bs.length+1) (some b) = image base g k (bs++[b]) := by
  funext i
  have align : g+1+bs.length = g+bs.length+1 := by omega
  simp only [image,deposit_append,deposit,align,counted,SearchCounter.put]
  by_cases e : i = g+bs.length+1
  · subst i
    have outside : ¬(g-k ≤ g+bs.length+1 ∧ g+bs.length+1 < g) := by omega
    simp only [ite_eq_right outside]
  · simp [e]

theorem push_cell (m : Memory) (a g : Nat) (h : a < g) :
    SearchCounter.put (counted m (a+1) g) a (some false) = counted m a g := by
  funext i
  by_cases e : i = a
  · subst i; simp [SearchCounter.put,counted,h]
  · have eqn : (a+1 ≤ i ∧ i < g) ↔ (a ≤ i ∧ i < g) := by omega
    simp only [SearchCounter.put,ite_eq_right e,counted,propext eqn]

theorem keep_move {w : Word} {cap : Nat} (p dst x y : Nat) (q r : State) (m : Memory)
    (di dw : TapeMachine.Motion)
    (rule : step q (TapeMachine.scanInput w p) (m x) = .move r (m x) di dw)
    (ip : TapeMachine.shift p di = dst) (wp : TapeMachine.shift x dw = y)
    (fit : dst ≤ w.length+1) (space : y+1 ≤ cap) :
    WalkHere w cap (On q) p x m (On r) dst y m := by
  intro tm pk room old
  refine ⟨1,max pk (y+1),le_max_right _ _,max_le old space,?_⟩
  let start : TapeMachine.Config writer.states := atCell (On q) p x tm pk m
  have move : travelRun writer w 1 start = TapeMachine.perform w start (.move r (m x) di dw) :=
    congrArg (TapeMachine.perform w start) rule
  have posEq : min (TapeMachine.shift p di) (w.length+1) = dst :=
    (congrArg (fun i : Nat => min i (w.length+1)) ip).trans (min_eq_left fit)
  refine move.trans ?_
  change atCell (n:=writer.states) (On r) (min (TapeMachine.shift p di) (w.length+1))
      (TapeMachine.shift x dw) (tm+1) (max pk (TapeMachine.shift x dw+1)) (SearchCounter.put m x (m x)) =
    atCell (n:=writer.states) (On r) dst y (tm+1) (max pk (y+1)) m
  rw [posEq,wp,SearchCounter.put_read]

theorem march_right {w : Word} {cap : Nat} (q : State) (p a b : Nat) (m : Memory)
    (order : a ≤ b) (fit : p ≤ w.length+1) (space : b+1 ≤ cap)
    (rule : ∀ i, a ≤ i → i < b → step q (TapeMachine.scanInput w p) (m i) = .move q (m i) .stay .right) :
    WalkHere w cap (On q) p a m (On q) p b m := by
  have iterate : ∀ n : Nat, a+n+1 ≤ cap →
      (∀ i, a ≤ i → i < a+n →
        step q (TapeMachine.scanInput w p) (m i) = .move q (m i) .stay .right) →
      WalkHere w cap (On q) p a m (On q) p (a+n) m := by
    intro n
    induction n with
    | zero =>
      intro _ _ t h lo hi
      exact ⟨0,h,lo,hi,rfl⟩
    | succ n ih =>
      intro bound moveAt
      have prior := ih (by omega) (fun i lo hi => moveAt i lo (by omega))
      exact FrameStack.follow prior (keep_move p p (a+n) (a+(n+1)) q q m .stay .right
        (moveAt _ (by omega) (by omega)) rfl rfl fit bound)
  obtain ⟨n,rfl⟩ : ∃ n : Nat, b = a+n := ⟨b-a,by omega⟩
  exact iterate n space rule

theorem march_left {w : Word} {cap : Nat} (q : State) (p a b : Nat) (m : Memory)
    (order : a ≤ b) (fit : p ≤ w.length+1) (space : b+1 ≤ cap)
    (rule : ∀ i, a < i → i ≤ b → step q (TapeMachine.scanInput w p) (m i) = .move q (m i) .stay .left) :
    WalkHere w cap (On q) p b m (On q) p a m := by
  have iterate : ∀ n : Nat, a+n+1 ≤ cap →
      (∀ i, a < i → i ≤ a+n →
        step q (TapeMachine.scanInput w p) (m i) = .move q (m i) .stay .left) →
      WalkHere w cap (On q) p (a+n) m (On q) p a m := by
    intro n
    induction n with
    | zero =>
      intro _ _ t h lo hi
      exact ⟨0,h,lo,hi,rfl⟩
    | succ n ih =>
      intro bound moveAt
      have one := keep_move (w:=w) (cap:=cap) p p (a+(n+1)) (a+n) q q m .stay .left
        (moveAt _ (by omega) le_rfl) rfl (by change a+(n+1)-1 = a+n; omega) fit (by omega)
      exact FrameStack.follow one (ih (by omega) (fun i lo hi => moveAt i lo (by omega)))
  obtain ⟨n,rfl⟩ : ∃ n : Nat, b = a+n := ⟨b-a,by omega⟩
  exact iterate n space rule

/-- State 4 travels back through the unary register to the blank guard. -/
theorem back_to_guard {w : Word} {cap : Nat} (p a g : Nat) (base : Memory)
    (fit : p ≤ w.length+1) (space : g+1 ≤ cap) (le : a ≤ g) (empty : base g = none) :
    WalkHere w cap (On 4) p a (counted base a g) (On 5) p g (counted base a g) := by
  let m := counted base a g
  have walk := march_right (w:=w) (cap:=cap) 4 p a g m le fit space (by
    intro i low high
    have cell : m i = some false := by simp [m,counted,low,high]
    rw [cell]; rfl)
  have edge : m g = none := by simp [m,counted,empty]
  exact FrameStack.follow walk (keep_move p p g g 4 5 m .stay .stay
    (by rw [edge]; rfl) rfl rfl fit space)

/-- The complete counter phase, including saturating deletion from an empty register. -/
theorem balance_phase {w : Word} {cap : Nat} (p g k : Nat) (tok : Tok) (base : Memory)
    (seen : TapeMachine.scanInput w p = .token tok) (fit : p ≤ w.length+1)
    (room : k+1 ≤ g) (space : g+1 ≤ cap)
    (free : ∀ i, g-k-1 ≤ i → i ≤ g → base i = none) :
    WalkHere w cap (On 1) p g (counted base (g-k) g)
      (On 5) p g (counted base (g-advance tok k) g) := by
  let a := g-k-1
  let m := counted base (g-k) g
  have splitAt : g-k = a+1 := by dsimp [a]; omega
  have ag : a < g := by dsimp [a]; omega
  have vacant : m a = none := by
    simp [m,counted,splitAt,free a le_rfl ag.le]
  have guardCell : m g = none := by simp [m,counted,free g (by omega) le_rfl]
  have degreeCases : degree tok = 0 ∨ degree tok = 2 ∨ degree tok = 1 := by cases tok <;> decide
  rcases degreeCases with leaf|binary|unary
  · let q : State := 2
    have start := keep_move (w:=w) (cap:=cap) p p g (g-1) 1 q m .stay .left
      (by rw [seen]; cases tok <;> first | rfl | simp [degree] at leaf) rfl rfl fit (by omega)
    have walk := march_left (w:=w) (cap:=cap) q p a (g-1) m (by omega) fit (by omega) (by
      intro i lo hi
      have cell : m i = some false := by simp [m,counted,show g-k ≤ i by omega,show i < g by omega]
      rw [cell]; rfl)
    have upd : SearchCounter.put m a (some false) = counted base a g := by
      simpa only [m,splitAt] using push_cell base a g ag
    have turn := walk_one (w:=w) (cap:=cap) (p:=p) (x:=a) (y:=a+1) q 4 m
      (counted base a g) (some false) .right (by rw [vacant]; rfl) rfl fit (by omega) upd
    /- The newly written mark is behind the head. -/
    have ret := march_right (w:=w) (cap:=cap) 4 p (a+1) g (counted base a g)
      (by omega) fit space (by
        intro i lo hi
        have cell : counted base a g i = some false := by simp [counted,show a ≤ i by omega,hi]
        rw [cell]; rfl)
    have edge : counted base a g g = none := by simp [counted,free g (by omega) le_rfl]
    have done_ := keep_move (w:=w) (cap:=cap) p p g g 4 5 (counted base a g) .stay .stay
      (by rw [edge]; rfl) rfl rfl fit space
    have dest : g-advance tok k = a := by change g-advance tok k = g-k-1; simp only [advance,leaf]; omega
    rw [dest]
    exact FrameStack.follow start (FrameStack.follow walk (FrameStack.follow turn (FrameStack.follow ret done_)))
  · have start := keep_move (w:=w) (cap:=cap) p p g (g-1) 1 3 m .stay .left
      (by rw [seen]; cases tok <;> first | rfl | simp [degree] at binary) rfl rfl fit (by omega)
    have walk := march_left (w:=w) (cap:=cap) 3 p a (g-1) m (by omega) fit (by omega) (by
      intro i lo hi
      have cell : m i = some false := by simp [m,counted,show g-k ≤ i by omega,show i < g by omega]
      rw [cell]; rfl)
    have turn := keep_move (w:=w) (cap:=cap) p p a (a+1) 3 6 m .stay .right
      (by rw [vacant]; rfl) rfl rfl fit (by omega)
    have path := FrameStack.follow start (FrameStack.follow walk turn)
    by_cases zero : k = 0
    · subst k
      have eqn : a+1 = g := by dsimp [a]; omega
      rw [eqn] at path
      have nextCount : advance tok 0 = 0 := by simp [advance, binary]
      rw [nextCount]
      exact FrameStack.follow path
        (keep_move p p g g 6 5 m .stay .stay (by rw [guardCell]; rfl) rfl rfl fit space)
    · have inside : a+1 < g := by omega
      have cell : m (a+1) = some false := by simp [m,counted,splitAt,inside]
      have upd : SearchCounter.put m (a+1) none = counted base (a+1+1) g := by
        simpa only [m,splitAt] using erase_one base (a+1) g inside (free _ (by omega) inside.le)
      have erase := walk_one (w:=w) (cap:=cap) (p:=p) (x:=a+1) (y:=a+1+1) 6 4 m
        (counted base (a+1+1) g) none .right (by rw [cell]; rfl) rfl fit (by omega) upd
      have pred : k-1+1 = k := Nat.sub_add_cancel (by omega)
      have full : g-k+k = g := Nat.sub_add_cancel (by omega)
      have shorter : g-(k-1)+(k-1) = g := Nat.sub_add_cancel (by omega)
      have atPred : advance tok k = k-1 := by simp only [advance,binary]
      have dest : g-advance tok k = a+1+1 := by
        rw [atPred]
        calc
          g-(k-1) = (g-k)+1 := by omega
          _ = a+1+1 := congrArg (fun x : Nat => x+1) splitAt
      rw [dest]
      exact FrameStack.follow path (FrameStack.follow erase (back_to_guard _ _ _ _ fit space
        (by omega) (free _ (by omega) le_rfl)))
  · have nop := keep_move (w:=w) (cap:=cap) p p g g 1 5 m .stay .stay
      (by rw [seen]; cases tok <;> first | rfl | simp [degree] at unary) rfl rfl fit space
    simpa only [advance,unary] using nop

/-- States 14 through 20 finish the emitted block with one to seven zero bits. -/
theorem write_tail {w : Word} {cap : Nat} (p g k : Nat) (base : Memory)
    (fit : p ≤ w.length+1) (n : Nat) :
    ∀ (bs : List Bool) (hn : n < 7) (_space : g+bs.length+n+2 ≤ cap),
    WalkHere w cap (On ⟨14+n,by omega⟩) p (g+bs.length+1) (image base g k bs)
      (On 12) p (g+bs.length+n) (image base g k (bs++List.replicate (n+1) false)) := by
  induction n with
  | zero =>
    intro bs hn space
    exact walk_one (w:=w) (cap:=cap) (p:=p) (x:=g+bs.length+1) (y:=g+bs.length) 14 12
      _ _ (some false) .left rfl rfl fit (by omega) (image_snoc base g k bs false)
  | succ n ih =>
    intro bs hn space
    let r : State := ⟨14+n,by omega⟩
    have rule : step (⟨14+(n+1),by omega⟩ : State) (TapeMachine.scanInput w p)
        (image base g k bs (g+bs.length+1)) = .move r (some false) .stay .right := by
      have lim : n ≤ 5 := by omega
      interval_cases n <;> rfl
    have first := walk_one (w:=w) (cap:=cap) (p:=p) (x:=g+bs.length+1)
      (y:=g+bs.length+1+1) _ r _ _ (some false) .right rule rfl fit (by omega)
      (image_snoc base g k bs false)
    have tail := ih (bs++[false]) (by omega) (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
    have align : g+(bs++[false]).length = g+bs.length+1 := by simp [Nat.add_assoc]
    rw [align] at tail
    simpa only [List.append_assoc,List.singleton_append,List.replicate_succ,
      show g+bs.length+1+n = g+bs.length+(n+1) by omega] using FrameStack.follow first tail

/-- Append one four-cell slot or two adjacent slots and walk back to the guard. -/
theorem emit_block {w : Word} {cap : Nat} (p g k : Nat) (base : Memory) (bs : List Bool)
    (flag : Bool) (n : Nat) (kind : n = 2 ∨ n = 6) (fit : p ≤ w.length+1)
    (space : g+bs.length+(n+2)+1 ≤ cap) (edge : base (g+bs.length+1) = none)
    (select : (if TapeMachine.scanInput w p = .leftEnd ∨ quota (TapeMachine.scanInput w p) = 4
      then (16 : State) else 20) = ⟨14+n,by omega⟩) :
    WalkHere w cap (On (if flag then 10 else 11)) p (g+1) (image base g k bs)
      (On 12) p g (image base g k (bs++(flag::List.replicate (n+1) false))) := by
  let m := image base g k bs
  let q : State := if flag then 10 else 11
  have walk := march_right (w:=w) (cap:=cap) q p (g+1) (g+bs.length+1) m
    (by omega) fit (by omega) (by
      intro i lo hi
      have present := image_full base g k i bs (by omega) (by omega)
      change (m i).isSome = true at present
      cases flag <;> change (if (m i).isSome then _ else _) = _ <;> rw [present] <;> rfl)
  have vacant : m (g+bs.length+1) = none := (image_edge base g k bs).trans edge
  have rule : step q (TapeMachine.scanInput w p) (m (g+bs.length+1)) = .move (⟨14+n,by omega⟩ : State) (some flag) .stay .right := by
    rw [vacant]
    rw [← select]
    cases flag <;> rfl
  have first := walk_one (w:=w) (cap:=cap) (p:=p) (x:=g+bs.length+1)
    (y:=g+bs.length+1+1) q _ m _ (some flag) .right rule rfl fit (by omega)
    (image_snoc base g k bs flag)
  have align : g+(bs++[flag]).length = g+bs.length+1 := by simp [Nat.add_assoc]
  have tail := write_tail (w:=w) (cap:=cap) p g k base fit n (bs++[flag]) (by omega) (by rw [align]; omega)
  rw [align] at tail
  let out := bs++(flag::List.replicate (n+1) false)
  have alignBits : (bs++[flag])++List.replicate (n+1) false = out := by simp [out,List.append_assoc]
  rw [alignBits] at tail
  have len : out.length = bs.length+(n+2) := by simp [out]
  have ret := march_left (w:=w) (cap:=cap) 12 p g (g+bs.length+1+n) (image base g k out)
    (by omega) fit (by omega) (by
      intro i lo hi
      have present := image_full base g k i out lo (by omega)
      change (if (image base g k out i).isSome then _ else _) = _
      rw [present]; rfl)
  exact FrameStack.follow walk (FrameStack.follow first (FrameStack.follow tail ret))

theorem binder_entry {w : Word} {cap : Nat} (p g k : Nat) (base : Memory) (bs : List Bool)
    (seen : TapeMachine.scanInput w p = .token .ex ∨ TapeMachine.scanInput w p = .token .all)
    (room : 0 < g) (fit : p ≤ w.length+1) (space : g+2 ≤ cap) (left : base (g-1) = none) :
    WalkHere w cap (On 5) p g (image base g k bs)
      (On (if decide (k = 0) then 10 else 11)) p (g+1) (image base g k bs) := by
  let m := image base g k bs
  have start := keep_move (w:=w) (cap:=cap) p p g (g-1) 5 7 m .stay .left
    (by rcases seen with e|e <;> rw [e] <;> rfl) rfl rfl fit (by omega)
  have cell : m (g-1) = (if k = 0 then none else some false) := by
    change image base g k bs (g-1) = _
    rw [image_left base g k (g-1) bs (by omega)]
    by_cases e : k = 0
    · simp [e,show ¬(g ≤ g-1) by omega,left]
    · simp [e,show g-k ≤ g-1 by omega,show g-1 < g by omega]
  have probe := keep_move (w:=w) (cap:=cap) p p (g-1) g 7 (if k = 0 then 8 else 9) m .stay .right
    (by rw [cell]; exact binder_probe _ _) rfl (by change g-1+1 = g; omega) fit (by omega)
  have forward := keep_move (w:=w) (cap:=cap) p p g (g+1) (if k = 0 then 8 else 9)
    (if decide (k = 0) then 10 else 11) m .stay .right
    (by cases k <;> rfl) rfl rfl fit space
  exact FrameStack.follow start (FrameStack.follow probe forward)

abbrev blockSize (t : Tok) := quota (.token t)
private theorem header_cost (t : Tok) (k : Nat) : (pack (headers t k)).length = blockSize t := by
  cases t <;> rfl

/-- From dispatch to the previous input position. The two binder tags encode
whether the updated register is empty. Binders have degree one. -/
theorem emit_token {w : Word} {cap : Nat} (p g k : Nat) (base : Memory) (bs : List Bool) (tok : Tok)
    (seen : TapeMachine.scanInput w (p+1) = .token tok) (fit : p+1 ≤ w.length+1)
    (room : 0 < g) (space : g+bs.length+blockSize tok+1 ≤ cap)
    (guardCell : base g = none) (left : base (g-1) = none) (edge : base (g+bs.length+1) = none) :
    WalkHere w cap (On 5) (p+1) g (image base g k bs) (On 1) p g
      (image base g k (bs++pack (headers tok k))) := by
  let m := image base g k bs
  by_cases skip : blockSize tok = 0
  · have empty : pack (headers tok k) = [] := by
      have h := (header_cost tok k).trans skip
      cases e : pack (headers tok k) with
      | nil => rfl
      | cons a xs => rw [e] at h; simp at h
    rw [empty,List.append_nil]
    refine keep_move (w:=w) (cap:=cap) (p+1) p g g 5 1 m .left .stay ?_ rfl rfl (by omega) (by omega)
    rw [seen]
    cases tok <;> first | rfl | simp [blockSize,quota] at skip
  · let flag := decide (k = 0) && (match tok with | .ex | .all => true | _ => false)
    let n := blockSize tok-2
    have alternatives : blockSize tok = 4 ∨ blockSize tok = 8 := by
      cases tok <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (skip rfl)
    have count : blockSize tok = n+2 := by dsimp [n]; omega
    have kind : n = 2 ∨ n = 6 := by omega
    have start : WalkHere w cap (On 5) (p+1) g m (On (if flag then 10 else 11)) (p+1) (g+1) m := by
      by_cases binder : tok = .ex ∨ tok = .all
      · have path := binder_entry (w:=w) (cap:=cap) (p+1) g k base bs
          (by rcases binder with e|e <;> subst tok <;> simp [seen]) room fit (by omega) left
        rcases binder with e|e <;> subst tok <;> simpa [flag,m] using path
      · have flagOff : flag = false := by
          cases tok <;> simp_all [flag]
        rw [flagOff]
        refine keep_move (w:=w) (cap:=cap) (p+1) (p+1) g (g+1) 5 11 m .stay .right ?_ rfl rfl fit (by omega)
        rw [seen]
        cases tok <;> first | rfl | exact False.elim (skip rfl) | exact False.elim (binder (Or.inl rfl)) | exact False.elim (binder (Or.inr rfl))
    have select : (if TapeMachine.scanInput w (p+1) = .leftEnd ∨ quota (TapeMachine.scanInput w (p+1)) = 4
        then (16 : State) else 20) = ⟨14+n,by omega⟩ := by
      rw [seen]
      change (if TapeMachine.InputSymbol.token tok = .leftEnd ∨ blockSize tok = 4 then _ else _) = _
      rcases alternatives with e|e <;> simp [e,n]
    have write := emit_block (w:=w) (cap:=cap) (p+1) g k base bs flag n kind fit (by omega) edge select
    have bits : pack (headers tok k) = flag::List.replicate (n+1) false := by
      cases tok <;> first | exact False.elim (skip rfl) | (cases k <;> rfl)
    rw [← bits] at write
    let u := image base g k (bs++pack (headers tok k))
    have empty : u g = none := by
      change image _ _ _ _ _ = _
      rw [image_left _ _ _ _ _ le_rfl]; simp [guardCell]
    have finish := keep_move (w:=w) (cap:=cap) (p+1) p g g 12 1 u .left .stay
      (by rw [empty,seen]; rfl) rfl rfl (by omega) (by omega)
    exact FrameStack.follow start (FrameStack.follow write finish)

theorem balance_le (xs : Word) (k : Nat) : balance xs k ≤ k+xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons t ts ih =>
    have single (u : Nat) : advance t u ≤ u+1 := by
      cases t <;> first
        | exact Nat.le_refl _
        | exact Nat.le_succ _
        | exact Nat.le_trans (Nat.sub_le u 1) (Nat.le_succ u)
    change advance t (balance ts k) ≤ k+(ts.length+1)
    have bound := single (balance ts k)
    omega

theorem earlier_bits (xs : Word) (k : Nat) : (pack (earlier xs k)).length = width xs := by
  rw [pack_length,earlier_length]; rfl

theorem scan_prefix {w : Word} {cap : Nat} (pre : Word) (p g k : Nat)
    (base : Memory) (bs : List Bool) (rr : Reads w (p+1) pre)
    (room : k+pre.length+1 ≤ g) (space : g+bs.length+width pre+1 ≤ cap)
    (free : ∀ i, g-(k+pre.length+1) ≤ i → i ≤ g+bs.length+width pre+1 → base i = none) :
    WalkHere w cap (On 1) (p+pre.length) g (image base g k bs)
      (On 1) p g (image base g (balance pre k) (bs++pack (earlier pre k))) := by
  induction pre generalizing p with
  | nil =>
    simpa only [List.length_nil,Nat.add_zero,balance,show pack (earlier [] k) = [] by rfl,List.append_nil]
      using (show WalkHere w cap (On 1) p g (image base g k bs) (On 1) p g (image base g k bs) by
        intro t h lo hi; exact ⟨0,h,lo,hi,rfl⟩)
  | cons tok xs ih =>
    simp only [List.length_cons,width_cons] at room space free
    have tail := ih (p+1) rr.2.2 (by omega) (by omega)
      (fun i lo hi => free i (by omega) (by omega))
    let b := balance xs k
    let out := bs++pack (earlier xs k)
    have len : out.length = bs.length+width xs := by simp only [out,List.length_append,earlier_bits]
    have small : b ≤ k+xs.length := balance_le xs k
    have fit : p+1 ≤ w.length+1 := by have h := rr.2.1; omega
    have cost : blockSize tok = quota (.token tok) := rfl
    have stage := balance_phase (w:=w) (cap:=cap) (p+1) g b tok (deposit base (g+1) out)
      rr.1 fit (by omega) (by omega) (by
        intro i lo hi
        rw [deposit_out _ _ _ _ (Or.inl (by omega))]
        exact free i (by omega) (by omega))
    have emit := emit_token (w:=w) (cap:=cap) p g (advance tok b) base out tok
      rr.1 fit (by omega) (by omega) (free _ (by omega) (by omega))
      (free _ (by omega) (by omega)) (free _ (by omega) (by omega))
    have stable : headers tok (advance tok b) = headers tok b := by cases tok <;> rfl
    rw [stable] at emit
    have steps := FrameStack.follow tail (FrameStack.follow stage emit)
    simpa only [List.length_cons,show p+1+xs.length = p+(xs.length+1) by omega,balance,
      earlier_cons,← header_spec,pack_append,List.append_assoc,b,out] using steps

theorem finish_row {w : Word} {cap : Nat} (g k : Nat) (base : Memory) (bs : List Bool)
    (room : k+1 ≤ g) (space : g+bs.length+5 ≤ cap)
    (free : ∀ i, g-k-1 ≤ i → i ≤ g+bs.length+1 → base i = none) :
    WalkHere w cap (On 1) 0 g (image base g k bs) (.inr true) 0 g
      (deposit base (g+1) (bs++pack [false])) := by
  let m := image base g k bs
  have fit : 0 ≤ w.length+1 := Nat.zero_le _
  have start := keep_move (w:=w) (cap:=cap) 0 0 g g 1 5 m .stay .stay rfl rfl rfl fit (by omega)
  have enter := keep_move (w:=w) (cap:=cap) 0 0 g (g+1) 5 11 m .stay .right rfl rfl rfl fit (by omega)
  have write := emit_block (w:=w) (cap:=cap) 0 g k base bs false 2 (Or.inl rfl) fit
    (by omega) (free _ (by omega) le_rfl) (by rfl)
  let endBits := bs++pack [false]
  let finalTape := deposit base (g+1) endBits
  let u := counted finalTape (g-k) g
  have clear : ∀ i, g-k-1 ≤ i → i ≤ g → finalTape i = none := by
    intro i lo hi
    change deposit _ _ _ _ = _
    rw [deposit_out _ _ _ _ (Or.inl (by omega))]
    exact free i lo (by omega)
  have vacant : u g = none := by simp [u,counted,clear g (by omega) le_rfl]
  have turn := keep_move (w:=w) (cap:=cap) 0 0 g (g-1) 12 21 u .stay .left
    (by rw [vacant]; rfl) rfl rfl fit (by omega)
  let a := g-k-1
  have e₁ : a+1 = g-k := by dsimp [a]; omega
  have e₂ : a+k = g-1 := by dsimp [a]; omega
  have e₃ : a+k+1 = g := by dsimp [a]; omega
  have clean := cleanup (w:=w) (cap:=cap) 0 a k finalTape fit (by omega)
    (fun i lo hi => clear i lo (by omega))
  rw [e₃,e₂,e₁] at clean
  exact FrameStack.follow start (FrameStack.follow enter (FrameStack.follow write (FrameStack.follow turn clean)))

theorem false_snoc (n : Nat) :
    List.replicate (n+1) false = List.replicate n false++[false] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons false) ih

theorem deposit_false (base : Memory) (g n : Nat) :
    deposit base (g+1) (List.replicate n false) = resultTape base g (g+n) := by
  induction n with
  | zero =>
    funext i
    change base i = (if g < i ∧ i ≤ g then some false else base i)
    exact (ite_eq_right (show ¬(g < i ∧ i ≤ g) by omega)).symm
  | succ n ih =>
    rw [false_snoc,deposit_append,ih]
    simp only [List.length_replicate,deposit]
    funext i
    by_cases e : i = g+1+n
    · subst i; simp [SearchCounter.put,resultTape,show g < g+1+n by omega,show g+1+n ≤ g+(n+1) by omega]
    · have same : (g < i ∧ i ≤ g+n) ↔ (g < i ∧ i ≤ g+(n+1)) := by omega
      simp only [SearchCounter.put,ite_eq_right e,resultTape,propext same]

theorem pack_false (n : Nat) : pack (List.replicate n false) = List.replicate (4*n) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,pack,ih,show 4*(n+1) = 4*n+4 by omega]; rfl

/-- A suffix-prepared tape suffices. The output equation specifies every cell
and the returned input and work head positions. -/
theorem reverse_run (pre post : Word) (base : Memory) (g cap : Nat)
    (room : pre.length+1 ≤ g) (space : g+width post+width pre+5 ≤ cap)
    (free : ∀ i, g-(pre.length+1) ≤ i → i ≤ g+width post+width pre+1 → base i = none) :
    WalkHere (pre++post) cap (On 0) (pre.length+1) g (resultTape base g (g+width post))
      (.inr true) 0 g (deposit base (g+1) (pack (rowAt (pre++post) pre.length))) := by
  let w := pre++post
  let bs := pack (later post)
  have len : bs.length = width post := by simp only [bs,later,pack_length,List.length_replicate,width]
  have seed : image base g 0 bs = resultTape base g (g+width post) := by
    have plain : counted (deposit base (g+1) bs) (g-0) g = deposit base (g+1) bs := by
      funext i; simp [counted,show ¬(g ≤ i ∧ i < g) by omega]
    change counted _ _ _ = _
    rw [plain]
    simpa only [bs,later,pack_false,width] using deposit_false base g (width post)
  have start := keep_move (w:=w) (cap:=cap) (pre.length+1) pre.length g g 0 1 (image base g 0 bs)
    .left .stay rfl rfl rfl (by simp only [w,List.length_append]; omega) (by omega)
  have rr : Reads w (0+1) pre := by
    simpa [w] using reads_segment pre post ([] : Word)
  have scan := scan_prefix (w:=w) (cap:=cap) pre 0 g 0 base bs rr (by omega) (by omega)
    (fun i lo hi => free i (by omega) (by omega))
  have bound := balance_le pre 0
  let out := bs++pack (earlier pre 0)
  have endLen : out.length = width post+width pre := by simp only [out,List.length_append,len,earlier_bits]
  have finish := finish_row (w:=w) (cap:=cap) g (balance pre 0) base out (by omega) (by omega)
    (fun i lo hi => free i (by omega) (by omega))
  rw [Nat.zero_add] at scan
  have allSteps := FrameStack.follow start (FrameStack.follow scan finish)
  simpa only [seed,row_at_cut,cutRow,pack_append,bs,out,w] using allSteps

/-- These are exactly the four-cell headers consumed by the rank writer. -/
theorem packed_tags (slots : List Bool) (base : Memory) (x : Nat) :
    Tags (deposit base x (pack slots)) x slots := by
  induction slots generalizing base x with
  | nil => trivial
  | cons b bs ih =>
    let m := SearchCounter.put (SearchCounter.put (SearchCounter.put
      (SearchCounter.put base x (some b)) (x+1) (some false)) (x+2) (some false)) (x+3) (some false)
    change deposit m (x+4) (pack bs) x = some b ∧ Tags (deposit m (x+4) (pack bs)) (x+4) bs
    constructor
    · rw [deposit_out _ _ _ _ (Or.inl (by omega))]
      simp [m,SearchCounter.put]
    · exact ih m (x+4)

theorem two_pass_row (pre post : Word) :
    let w := pre++post
    let g := w.length+1
    let cap := 9*w.length+6
    let seed := resultTape PrenexShape.blank g (g+width post)
    SuffixRow.Path w cap (SuffixRow.live 0) (pre.length+1) g PrenexShape.blank
      (.inr true) (pre.length+1) g seed ∧
    WalkHere w cap (On 0) (pre.length+1) g seed (.inr true) 0 g
      (deposit PrenexShape.blank (g+1) (pack (rowAt w pre.length))) := by
  dsimp only
  have preBound := PrefixWriter.scan_length pre
  have postBound := PrefixWriter.scan_length post
  constructor
  · apply suffix_roundtrip
    · simp only [List.length_append]; omega
    · simp only [List.length_append,width]; omega
    · intro i lo hi; rfl
  · apply reverse_run
    · simp only [List.length_append]; omega
    · simp only [List.length_append,width]; omega
    · intro i lo hi; rfl
end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical
