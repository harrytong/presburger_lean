module

public import PresburgerSearchEarlierRowRun

/-! Save the position of a source variable, construct its occurrence row,
recover both heads, and emit its renamed index. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff

abbrev R := Fin 13

def action (finish : Bool) (q : R) (s : TapeMachine.InputSymbol) (v : Option Bool) :
    TapeMachine.Action 13 :=
  match q.val with
  | 0 => .move 1 (some false) .left .right
  | 1 => if s = .leftEnd then .move 2 (some true) .right .right else .move 1 v .left .right
  | 2 => if s = .rightEnd then .move 3 v .stay .right else .move 2 v .right .right
  | 3 => .move 4 (some false) .left .stay
  | 4 => if s = .leftEnd then .move 5 v .stay .stay else .move 4 v .left .stay
  | 5 => .move 6 v .stay .left
  | 6 => if v.isSome then .move 7 (if finish then none else v) .right .left else .move 6 v .stay .left
  | 7 => if v.isSome then .move 8 (if finish then none else v) .stay .right else .move 7 v .right .left
  | 8 =>
      if (if finish then v.isSome else decide (v = some false)) then
        if finish then .move 9 v .stay .left else .move 12 none .stay .stay
      else .move 8 v .stay .right
  | 9 => .move 10 v .stay .left
  | 10 => .move 11 v .stay .left
  | 11 => .move 12 v .stay .left
  | _ => .halt true

def aux (finish : Bool) : TapeMachine.Program where
  states := 13
  start := if finish then 5 else 0
  transition := action finish

abbrev Leg (f : Bool) (w : Word) (cap : Nat) := FrameStack.Route (aux f) w cap
abbrev running (q : R) : Sum R Bool := .inl q

theorem move {f : Bool} {w : Word} {cap : Nat} (q r : R) (p x dst y : Nat) (m u : Memory)
    (v : Option Bool) (di dw : TapeMachine.Motion)
    (rule : action f q (TapeMachine.scanInput w p) (m x) = .move r v di dw)
    (ip : TapeMachine.shift p di = dst) (wp : TapeMachine.shift x dw = y)
    (fit : dst ≤ w.length+1) (space : y+1 ≤ cap) (write : SearchCounter.put m x v = u) :
    Leg f w cap (running q) p x m (running r) dst y u := by
  intro tm pk room old
  refine ⟨1,max pk (y+1),le_max_right _ _,max_le old space,?_⟩
  let start : TapeMachine.Config (aux f).states := atCell (running q) p x tm pk m
  have tick : travelRun (aux f) w 1 start = TapeMachine.perform w start (.move r v di dw) :=
    congrArg (TapeMachine.perform w start) rule
  have posEq : min (TapeMachine.shift p di) (w.length+1) = dst :=
    (congrArg (fun i : Nat => min i (w.length+1)) ip).trans (min_eq_left fit)
  refine tick.trans ?_
  change atCell (n:=(aux f).states) (running r) (min (TapeMachine.shift p di) (w.length+1))
      (TapeMachine.shift x dw) (tm+1) (max pk (TapeMachine.shift x dw+1)) (SearchCounter.put m x v) =
    atCell (n:=(aux f).states) (running r) dst y (tm+1) (max pk (y+1)) u
  rw [posEq, wp, write]

theorem carry {f : Bool} {w : Word} {cap : Nat} (q r : R) (p x dst y : Nat) (m : Memory)
    (di dw : TapeMachine.Motion)
    (rule : action f q (TapeMachine.scanInput w p) (m x) = .move r (m x) di dw)
    (ip : TapeMachine.shift p di = dst) (wp : TapeMachine.shift x dw = y)
    (fit : dst ≤ w.length+1) (space : y+1 ≤ cap) :
    Leg f w cap (running q) p x m (running r) dst y m :=
  move q r p x dst y m m _ di dw rule ip wp fit space (SearchCounter.put_read _ _)

theorem sweep_cells {f : Bool} {w : Word} {cap : Nat} (q : R) (m : Memory)
    (ip head : Nat → Nat) (n : Nat)
    (tick : ∀ i, i < n → Leg f w cap (running q) (ip i) (head i) m
      (running q) (ip (i+1)) (head (i+1)) m) :
    Leg f w cap (running q) (ip 0) (head 0) m (running q) (ip n) (head n) m := by
  induction n with
  | zero => intro tm pk room old; exact ⟨0,pk,room,old,rfl⟩
  | succ n ih => exact FrameStack.follow (ih (fun i h => tick i (by omega))) (tick n (by omega))

theorem put_twice (m : Memory) (i : Nat) (a b : Option Bool) :
    SearchCounter.put (SearchCounter.put m i a) i b = SearchCounter.put m i b := by
  funext j
  by_cases eqn : j = i <;> simp [SearchCounter.put,eqn]

theorem put_swap (m : Memory) (i j : Nat) (a b : Option Bool) (apart : i ≠ j) :
    SearchCounter.put (SearchCounter.put m i a) j b = SearchCounter.put (SearchCounter.put m j b) i a := by
  funext z
  by_cases hi : z = i <;> by_cases hj : z = j <;> simp_all [SearchCounter.put]

def markedTape (m : Memory) (a b : Nat) :=
  SearchCounter.put (SearchCounter.put m a (some false)) b (some true)

theorem mark_else (m : Memory) (a b j : Nat) (ha : j ≠ a) (hb : j ≠ b) :
    markedTape m a b j = m j := by simp [markedTape,SearchCounter.put,ha,hb]

theorem mark_comm (m : Memory) (a b j : Nat) (v : Option Bool) (ha : a ≠ j) (hb : b ≠ j) :
    SearchCounter.put (markedTape m a b) j v = markedTape (SearchCounter.put m j v) a b := by
  unfold markedTape
  rw [put_swap _ b j _ _ hb,put_swap m a j _ _ ha]

theorem deposit_marks (m : Memory) (a b x : Nat) (bits : List Bool) (ha : a < x) (hb : b < x) :
    deposit (markedTape m a b) x bits = markedTape (deposit m x bits) a b := by
  induction bits generalizing x m with
  | nil => rfl
  | cons v vs ih =>
    change deposit (SearchCounter.put (markedTape m a b) x (some v)) (x+1) vs =
      markedTape (deposit (SearchCounter.put m x (some v)) (x+1) vs) a b
    rw [mark_comm m a b x (some v) (by omega) (by omega)]
    apply ih <;> omega

theorem left_of_input (w : Word) (p : Nat) (h : 0 < p) : TapeMachine.scanInput w p ≠ .leftEnd := by
  cases p with
  | zero => omega
  | succ j => cases e : w[j]? <;> simp [TapeMachine.scanInput,e]

theorem within_input (w : Word) (i : Nat) (h : i < w.length) :
    TapeMachine.scanInput w (i+1) ≠ .rightEnd := by
  simp [TapeMachine.scanInput,List.getElem?_eq_getElem h]

theorem stop_aux {f : Bool} {w : Word} {cap : Nat} (p x : Nat) (m : Memory) :
    Leg f w cap (running 12) p x m (.inr true) p x m := by
  intro t h lo hi
  exact ⟨1,h,lo,hi,by rw [travel_one]; rfl⟩

/-- The distance between the two marks is the original input position. -/
theorem replay {w : Word} {cap : Nat} (f : Bool) (a b g z : Nat) (m : Memory)
    (ab : a < b) (bg : b < g) (gz : g ≤ z)
    (fit : b-a ≤ w.length+1) (space : z+1 ≤ cap)
    (clear : ∀ i, a ≤ i → i < z → m i = none)
    (stop : if f then (m z).isSome = true else m z = some false) :
    Leg f w cap (running 5) 0 g (markedTape m a b) (.inr true) (b-a)
      (if f then z-4 else z) (if f then m else SearchCounter.put (markedTape m a b) z none) := by
  let flag := SearchCounter.put m a (some false)
  let both := markedTape m a b
  let u := if f then flag else both
  let v := if f then m else both
  have first := carry (f:=f) (w:=w) (cap:=cap) 5 6 0 g 0 (g-1) both .stay .left
    rfl rfl rfl (by omega) (by omega)
  have seek := sweep_cells (f:=f) (w:=w) (cap:=cap) 6 both (fun _ => 0) (fun i => g-1-i)
    (g-1-b) (by
      intro i hi
      have cell : both (g-1-i) = none := (mark_else m a b (g-1-i) (by omega) (by omega)).trans
        (clear _ (by omega) (by omega))
      refine carry (f:=f) (w:=w) (cap:=cap) 6 6 0 (g-1-i) 0 (g-1-(i+1)) both .stay .left ?_ rfl ?_ (by omega) (by omega)
      · rw [cell]; rfl
      · change g-1-i-1 = g-1-(i+1); omega)
  have seek' : Leg f w cap (running 6) 0 (g-1) both (running 6) 0 b both := by
    simpa only [Nat.sub_zero,show g-1-(g-1-b) = b by omega] using seek
  have mb : both b = some true := by simp [both,markedTape,SearchCounter.put]
  have dropB : SearchCounter.put both b (if f then none else both b) = u := by
    cases f with
    | false => exact SearchCounter.put_read _ _
    | true =>
      change SearchCounter.put (SearchCounter.put flag b (some true)) b none = flag
      rw [put_twice]
      have h : flag b = none := by simp [flag,SearchCounter.put,show b ≠ a by omega,clear b (by omega) (by omega)]
      simpa only [h] using SearchCounter.put_read flag b
  have turn := move (f:=f) (w:=w) (cap:=cap) 6 7 0 b 1 (b-1) both u (if f then none else both b) .right .left
    (by rw [mb]; rfl) rfl rfl (by omega) (by omega) dropB
  have count := sweep_cells (f:=f) (w:=w) (cap:=cap) 7 u (fun i => 1+i) (fun i => b-1-i)
    (b-1-a) (by
      intro i hi
      have neither : b-1-i ≠ a := by omega
      have below : b-1-i ≠ b := by omega
      have free := clear (b-1-i) (by omega) (by omega)
      have cell : u (b-1-i) = none := by cases f <;> simp [u,both,markedTape,flag,SearchCounter.put,neither,below,free]
      refine carry (f:=f) (w:=w) (cap:=cap) 7 7 (1+i) (b-1-i) (1+(i+1)) (b-1-(i+1)) u
        .right .left ?_ ?_ ?_ (by omega) (by omega)
      · rw [cell]; rfl
      · change 1+i+1 = 1+(i+1); omega
      · change b-1-i-1 = b-1-(i+1); omega)
  have count' : Leg f w cap (running 7) 1 (b-1) u (running 7) (b-a) a u := by
    simpa only [Nat.sub_zero,Nat.add_zero,show 1+(b-1-a) = b-a by omega,
      show b-1-(b-1-a) = a by omega] using count
  have ua : u a = some false := by cases f <;> simp [u,flag,both,markedTape,SearchCounter.put,show a ≠ b by omega]
  have dropA : SearchCounter.put u a (if f then none else u a) = v := by
    cases f with
    | false => exact SearchCounter.put_read _ _
    | true =>
      change SearchCounter.put (SearchCounter.put m a (some false)) a none = m
      rw [put_twice]
      simpa only [clear a le_rfl (by omega)] using SearchCounter.put_read m a
  have startRight := move (f:=f) (w:=w) (cap:=cap) 7 8 (b-a) a (b-a) (a+1) u v (if f then none else u a) .stay .right
    (by rw [ua]; rfl) rfl rfl fit (by omega) dropA
  have right := sweep_cells (f:=f) (w:=w) (cap:=cap) 8 v (fun _ => b-a) (fun i => a+1+i)
    (z-(a+1)) (by
      intro i hi
      let j := a+1+i
      have ja : j ≠ a := by dsimp [j]; omega
      have free : m j = none := clear j (by dsimp [j]; omega) (by dsimp [j]; omega)
      refine carry (f:=f) (w:=w) (cap:=cap) 8 8 (b-a) j (b-a) (a+1+(i+1)) v
        .stay .right ?_ rfl rfl fit (by omega)
      change action f 8 _ (v j) = .move 8 (v j) .stay .right
      cases f with
      | true =>
        change action true 8 _ (m j) = .move 8 (m j) .stay .right
        rw [free]; rfl
      | false =>
        by_cases jb : j = b
        · have t : both j = some true := by simpa only [jb] using mb
          change action false 8 _ (both j) = .move 8 (both j) .stay .right
          rw [t]; rfl
        · have t : both j = none := (mark_else m a b j ja jb).trans free
          change action false 8 _ (both j) = .move 8 (both j) .stay .right
          rw [t]; rfl)
  have right' : Leg f w cap (running 8) (b-a) (a+1) v (running 8) (b-a) z v := by
    simpa only [Nat.add_zero,show a+1+(z-(a+1)) = z by omega] using right
  have route := FrameStack.follow first (FrameStack.follow seek' (FrameStack.follow turn
    (FrameStack.follow count' (FrameStack.follow startRight right'))))
  cases f with
  | false =>
    have cell : both z = some false := (mark_else m a b z (by omega) (by omega)).trans stop
    have exitStep := move (f:=false) (w:=w) (cap:=cap) 8 12 (b-a) z (b-a) z both
      (SearchCounter.put both z none) none .stay .stay (by rw [cell]; rfl) rfl rfl fit space rfl
    exact FrameStack.follow route (FrameStack.follow exitStep (stop_aux (b-a) z _))
  | true =>
    have exitStep := carry (f:=true) (w:=w) (cap:=cap) 8 9 (b-a) z (b-a) (z-1) m .stay .left
      (by cases h : m z with
          | none => simp [h] at stop
          | some bit => rfl) rfl rfl fit (by omega)
    have back (q r : R) (x y : Nat) (s : x-1 = y) (h : y+1 ≤ cap)
        (rule : action true q (TapeMachine.scanInput w (b-a)) (m x) = .move r (m x) .stay .left) :=
      carry (f:=true) (w:=w) (cap:=cap) q r (b-a) x (b-a) y m .stay .left rule rfl s fit h
    exact FrameStack.follow route (FrameStack.follow exitStep
      (FrameStack.follow (back 9 10 (z-1) (z-2) (by omega) (by omega) rfl)
      (FrameStack.follow (back 10 11 (z-2) (z-3) (by omega) (by omega) rfl)
      (FrameStack.follow (back 11 12 (z-3) (z-4) (by omega) (by omega) rfl)
        (stop_aux (b-a) (z-4) m)))))

def guardPos (a c len : Nat) := a+c+len+2

theorem record_cut (w : Word) (a p cap : Nat) (base : Memory)
    (fit : p+1 ≤ w.length+1) (space : guardPos a (p+1) w.length+1 ≤ cap)
    (clear : ∀ i, a ≤ i → i ≤ guardPos a (p+1) w.length → base i = none) :
    Leg false w cap (running 0) (p+1) a base (.inr true) (p+1)
      (guardPos a (p+1) w.length) (markedTape base a (a+(p+1))) := by
  let b := a+(p+1)
  let g := guardPos a (p+1) w.length
  let flag := SearchCounter.put base a (some false)
  let both := markedTape base a b
  let scene := SearchCounter.put base g (some false)
  have ab : a < b := by dsimp [b]; omega
  have layout : g = b+w.length+2 := rfl
  change g+1 ≤ cap at space
  change ∀ i, a ≤ i → i ≤ g → base i = none at clear
  have writeA := move (f:=false) (w:=w) (cap:=cap) 0 1 (p+1) a p (a+1)
    base flag (some false) .left .right rfl rfl rfl (by omega) (by omega) rfl
  have measure := sweep_cells (f:=false) (w:=w) (cap:=cap) 1 flag (fun i => p-i)
    (fun i => a+1+i) p (by
      intro i hi
      refine carry (f:=false) (w:=w) (cap:=cap) 1 1 (p-i) (a+1+i) (p-(i+1)) (a+1+(i+1)) flag
        .left .right ?_ ?_ rfl (by omega) (by dsimp [b] at layout; omega)
      · change (if TapeMachine.scanInput w (p-i) = .leftEnd then _ else _) = _
        rw [ite_eq_right (left_of_input w _ (by omega))]
      · change p-i-1 = p-(i+1); omega)
  have measure' : Leg false w cap (running 1) p (a+1) flag (running 1) 0 b flag := by
    simpa only [Nat.sub_zero,Nat.sub_self,Nat.add_zero,show a+1+p = b by dsimp [b]; omega] using measure
  have writeB := move (f:=false) (w:=w) (cap:=cap) 1 2 0 b 1 (b+1) flag both
    (some true) .right .right rfl rfl rfl (by omega) (by omega) rfl
  have forward := sweep_cells (f:=false) (w:=w) (cap:=cap) 2 both (fun i => i+1)
    (fun i => b+1+i) w.length (by
      intro i hi
      refine carry (f:=false) (w:=w) (cap:=cap) 2 2 (i+1) (b+1+i) ((i+1)+1) (b+1+(i+1)) both
        .right .right ?_ rfl rfl (by omega) (by omega)
      change (if TapeMachine.scanInput w (i+1) = .rightEnd then _ else _) = _
      rw [ite_eq_right (within_input w i hi)])
  have forward' : Leg false w cap (running 2) 1 (b+1) both (running 2) (w.length+1) (g-1) both := by
    simpa only [Nat.add_zero,show b+1+w.length = g-1 by omega] using forward
  have endSym : TapeMachine.scanInput w (w.length+1) = .rightEnd := by simp [TapeMachine.scanInput]
  have atGuard := carry (f:=false) (w:=w) (cap:=cap) 2 3 (w.length+1) (g-1) (w.length+1) g both
    .stay .right (by rw [endSym]; rfl) rfl (by change g-1+1 = g; omega) le_rfl space
  have paint := move (f:=false) (w:=w) (cap:=cap) 3 4 (w.length+1) g w.length g both
    (markedTape scene a b) (some false) .left .stay rfl rfl rfl (by omega) space
    (mark_comm base a b g _ (by omega) (by omega))
  have rewind := sweep_cells (f:=false) (w:=w) (cap:=cap) 4 (markedTape scene a b)
    (fun i => w.length-i) (fun _ => g) w.length (by
      intro i hi
      refine carry (f:=false) (w:=w) (cap:=cap) 4 4 (w.length-i) g (w.length-(i+1)) g (markedTape scene a b)
        .left .stay ?_ ?_ rfl (by omega) space
      · change (if TapeMachine.scanInput w (w.length-i) = .leftEnd then _ else _) = _
        rw [ite_eq_right (left_of_input w _ (by omega))]
      · change w.length-i-1 = w.length-(i+1); omega)
  have rewind' : Leg false w cap (running 4) w.length g (markedTape scene a b)
      (running 4) 0 g (markedTape scene a b) := by
    simpa only [Nat.sub_zero,Nat.sub_self] using rewind
  have home := carry (f:=false) (w:=w) (cap:=cap) 4 5 0 g 0 g (markedTape scene a b) .stay .stay
    rfl rfl rfl (by omega) space
  have cut : b-a = p+1 := by dsimp [b]; omega
  have readBack := replay (w:=w) (cap:=cap) false a b g g scene ab (by omega) le_rfl
    (by omega) space (by
      intro i lo hi
      simp [scene,SearchCounter.put,show i ≠ g by omega,clear i lo hi.le])
    (by change scene g = some false; simp [scene,SearchCounter.put])
  have clearG : both g = none := (mark_else base a b g (by omega) (by omega)).trans
    (clear g (by omega) le_rfl)
  have remove : SearchCounter.put (markedTape scene a b) g none = both := by
    change SearchCounter.put (markedTape (SearchCounter.put base g (some false)) a b) g none = both
    rw [← mark_comm base a b g (some false) (by omega) (by omega),put_twice]
    simpa only [clearG] using SearchCounter.put_read both g
  change Leg false w cap (running 5) 0 g (markedTape scene a b) (.inr true) (b-a) g
    (SearchCounter.put (markedTape scene a b) g none) at readBack
  rw [cut,remove] at readBack
  exact FrameStack.follow writeA (FrameStack.follow measure' (FrameStack.follow writeB
    (FrameStack.follow forward' (FrameStack.follow atGuard (FrameStack.follow paint
    (FrameStack.follow rewind' (FrameStack.follow home readBack)))))))

/-- Compose two restoring or writing services at their actual configurations. -/
abbrev Service (p : TapeMachine.Program) (w : Word) (cap ip x : Nat) (m : Memory)
    (dst y : Nat) (u : Memory) :=
  FrameStack.Route p w cap (.inl p.start) ip x m (.inr true) dst y u

theorem join_service {p q : TapeMachine.Program} {w : Word} {cap ip x mid y dst z : Nat}
    {m u v : Memory} (fit : ip ≤ w.length+1)
    (first : Service p w cap ip x m mid y u) (second : Service q w cap mid y u dst z v) :
    Service (sequence p q) w cap ip x m dst z v := by
  intro t h room old
  obtain ⟨s,h₁,low₁,hi₁,r₁⟩ := first t h room old
  obtain ⟨d,h₂,low₂,hi₂,r₂⟩ := second (t+s) h₁ low₁ hi₁
  exact ⟨s+d,h₂,low₂,hi₂,RootHandoff.link_verdict p q w fit room r₁ r₂⟩

def rowService := sequence (aux false) (sequence SuffixRow.service (sequence EarlierRow.writer (aux true)))
def machine := sequence rowService rankWriter

theorem machine_states : machine.states = 74 := rfl

def rowTape (base : Memory) (g : Nat) (w : Word) (off : Nat) :=
  deposit base (g+1) (pack (rowAt w off))

theorem first_slot (pre post : Word) (base : Memory) (g : Nat) :
    (rowTape base g (pre++post) pre.length (g+1)).isSome = true := by
  have cost : 0 < (pack (rowAt (pre++post) pre.length)).length := by
    rw [pack_length,row_at_cut]
    simp only [cutRow,List.length_append,List.length_cons,List.length_nil]
    omega
  exact deposit_full _ _ _ _ le_rfl (by omega)

/-- Start at the cut with an empty scratch interval. Finish at the same
input position with the heads and packed tags ready for the rank writer. -/
theorem construct_row (pre post : Word) (a : Nat) (base : Memory) :
    let w := pre++post
    let c := pre.length+1
    let g := guardPos a c w.length
    let cap := g+8*w.length+6
    (∀ i, a ≤ i → i ≤ cap → base i = none) →
    Service rowService w cap c a base c (g-3) (rowTape base g w pre.length) := by
  dsimp only
  let w := pre++post
  let c := pre.length+1
  let b := a+c
  let g := guardPos a c w.length
  let cap := g+8*w.length+6
  let both := markedTape base a b
  let out := rowTape base g w pre.length
  change (∀ i, a ≤ i → i ≤ cap → base i = none) → Service rowService w cap c a base c (g-3) out
  intro clear
  have len : w.length = pre.length+post.length := List.length_append
  have layout : g = b+w.length+2 := rfl
  have ab : a < b := by dsimp [b,c]; omega
  have fit : c ≤ w.length+1 := by dsimp [c]; omega
  have space : g+width post+width pre+5 ≤ cap := by
    have h₁ := PrefixWriter.scan_length pre
    have h₂ := PrefixWriter.scan_length post
    dsimp [width,cap]; omega
  have vacant : ∀ i, b < i → i ≤ cap → both i = none := by
    intro i lo hi
    exact (mark_else base a b i (by omega) (by omega)).trans (clear _ (by omega) hi)
  have init := record_cut w a pre.length cap base fit (by change g+1 ≤ cap; omega) (fun i lo hi => clear i lo (by change i ≤ g at hi; omega))
  have left := suffix_roundtrip pre post both g cap (by omega) (by omega)
    (fun i lo hi => vacant i (by omega) (by omega))
  have right := reverse_run pre post both g cap (by omega) space
    (fun i lo hi => vacant i (by omega) (by omega))
  have composeTape : deposit both (g+1) (pack (rowAt w pre.length)) = markedTape out a b :=
    deposit_marks base a b (g+1) _ (by omega) (by omega)
  change WalkHere w cap (On 0) c g (resultTape both g (g+width post)) (.inr true) 0 g
    (deposit both (g+1) (pack (rowAt w pre.length))) at right
  rw [composeTape] at right
  have restore := replay (w:=w) (cap:=cap) true a b g (g+1) out ab (by omega) (by omega)
    (by dsimp [b]; omega) (by omega) (by
      intro i lo hi
      change deposit _ _ _ i = _
      rw [deposit_out _ _ _ _ (Or.inl hi)]
      exact clear i lo (by omega)) (first_slot pre post base g)
  have cut : b-a = c := by dsimp [b]; omega
  change Leg true w cap (running 5) 0 g (markedTape out a b) (.inr true) (b-a) (g+1-4) out at restore
  rw [cut,show g+1-4 = g-3 by omega] at restore
  exact join_service fit (p:=aux false) (q:=sequence SuffixRow.service (sequence EarlierRow.writer (aux true))) init
    (join_service fit (p:=SuffixRow.service) (q:=sequence EarlierRow.writer (aux true)) left
      (join_service fit (p:=EarlierRow.writer) (q:=aux true) right restore))

/-- On a closed encoding the rank exists. The service reads the original
unary index and writes its renamed encoding over the packed row. -/
theorem closed_occurrence (formula : Original.Syntax 0) (pre tail : Word) (i a : Nat) (base : Memory)
    (source : Encoding.encodeFormula formula = pre++((Encoding.Token.var::Encoding.encodeIndex i)++tail)) :
    let w := Encoding.encodeFormula formula
    let c := pre.length+1
    let g := guardPos a c w.length
    let cap := g+8*w.length+6
    let x := g-3
    let row := rowTape base g w pre.length
    (∀ j, a ≤ j → j ≤ cap → base j = none) →
    ∃ j, AtRank (rowAt w pre.length) i j ∧ used j+4 ≤ 8*w.length+8 ∧
      Service machine w cap c a base (c+1+i+1) (x+(used j+4))
        (fillWord row x (ScanWriter.bits (.var::Encoding.encodeIndex j))) := by
  dsimp only
  let post := (Encoding.Token.var::Encoding.encodeIndex i)++tail
  let w := Encoding.encodeFormula formula
  let c := pre.length+1
  let g := guardPos a c w.length
  let cap := g+8*w.length+6
  let x := g-3
  let row := rowTape base g w pre.length
  change (∀ j, a ≤ j → j ≤ cap → base j = none) →
    ∃ j, AtRank (rowAt w pre.length) i j ∧ used j+4 ≤ 8*w.length+8 ∧
      Service machine w cap c a base (c+1+i+1) (x+(used j+4)) (fillWord row x (ScanWriter.bits (.var::Encoding.encodeIndex j)))
  intro clear
  have word : w = pre++post := source
  have fit : c ≤ w.length+1 := by rw [word]; simp only [List.length_append,c]; omega
  have gpos : 3 ≤ g := by dsimp [g,guardPos,c]; omega
  have addr : x+4 = g+1 := by dsimp [x]; omega
  have tags : Tags row (x+4) (rowAt w pre.length) := by rw [addr]; exact packed_tags _ _ _
  obtain ⟨j,rank,cost,_⟩ := closed_variable_write formula pre tail i x 0 0 row source tags
  have rr : Reads w c (.var::Encoding.encodeIndex i) := by rw [word]; exact reads_segment _ tail pre
  have prep : Service rowService w cap c a base c x row := by
    change Service rowService w (guardPos a c w.length+8*w.length+6) c a base c
      (guardPos a c w.length-3) (rowTape base (guardPos a c w.length) w pre.length)
    rw [word]
    apply construct_row pre post a base
    change ∀ z, a ≤ z → z ≤ guardPos a c (pre++post).length+8*(pre++post).length+6 → base z = none
    rw [← word]
    exact clear
  refine ⟨j,rank,cost,join_service (p:=rowService) (q:=rankWriter) fit prep ?_⟩
  intro tm pk room old
  let size := used j+4
  have limit : x+size+1 ≤ cap := by
    change used j+4 ≤ 8*w.length+8 at cost
    dsimp [x,size,cap]; omega
  refine ⟨size+1,max pk (x+size+1),le_max_right _ _,max_le old limit,?_⟩
  have written := found_variable w (rowAt w pre.length) i j c x tm pk row rank tags rr
  let output := fillWord row x (ScanWriter.bits (.var::Encoding.encodeIndex j))
  have startEq : stateAt (.inl 0) c x tm pk row =
      atCell (n:=rankWriter.states) (.inl rankWriter.start) c x tm pk row :=
    congrArg (fun peak => atCell (n:=rankWriter.states) (.inl rankWriter.start) c x tm peak row)
      (max_eq_left room)
  have endEq : stateAt (.inr true) (c+1+i+1) (x+size) (tm+size+1) pk output =
      atCell (n:=rankWriter.states) (.inr true) (c+1+i+1) (x+size)
        (tm+(size+1)) (max pk (x+size+1)) output :=
    congrArg (fun clock => atCell (n:=rankWriter.states) (.inr true) (c+1+i+1) (x+size)
      clock (max pk (x+size+1)) output) (Nat.add_assoc tm size 1)
  exact (congrArg (travelRun rankWriter w (size+1)) startEq.symm).trans (written.trans endEq)

theorem cap_length (w : Word) (a c : Nat) (inside : c ≤ w.length+1) :
    guardPos a c w.length+8*w.length+6 ≤ a+10*w.length+9 := by unfold guardPos; omega
/-- Blank scratch specialization with no supplied row, marks, or rank. The
input head starts at the variable and the work head starts at zero. -/
theorem blank_variable (formula : Original.Syntax 0) (pre tail : Word) (i : Nat)
    (source : Encoding.encodeFormula formula = pre++((Encoding.Token.var::Encoding.encodeIndex i)++tail)) :
    let w := Encoding.encodeFormula formula
    let c := pre.length+1
    let g := guardPos 0 c w.length
    let x := g-3
    ∃ j t h, AtRank (rowAt w pre.length) i j ∧ h ≤ 10*w.length+9 ∧
      travelRun machine w t (beginAt machine c 0 0 1 PrenexShape.blank) =
        atCell (.inr true) (c+1+i+1) (x+(used j+4)) t h
          (fillWord (rowTape PrenexShape.blank g w pre.length) x (ScanWriter.bits (.var::Encoding.encodeIndex j))) := by
  let w := Encoding.encodeFormula formula
  let c := pre.length+1
  have fit : c ≤ w.length+1 := by
    change pre.length+1 ≤ (Encoding.encodeFormula formula).length+1
    rw [source]; simp only [List.length_append]; omega
  have budget := cap_length w 0 c fit
  obtain ⟨j,rank,_,service⟩ := closed_occurrence formula pre tail i 0 PrenexShape.blank source
    (fun _ _ _ => rfl)
  obtain ⟨t,h,_,small,run⟩ := service 0 1 (by decide) (by
    change 1 ≤ guardPos 0 c w.length+8*w.length+6
    omega)
  refine ⟨j,t,h,rank,?_,?_⟩
  · simpa only [Nat.zero_add] using small.trans budget
  · let g := guardPos 0 c w.length
    let x := g-3
    let output := fillWord (rowTape PrenexShape.blank g w pre.length) x
      (ScanWriter.bits (.var::Encoding.encodeIndex j))
    exact run.trans (congrArg (fun clock => atCell (n:=machine.states) (.inr true)
      (c+1+i+1) (x+(used j+4)) clock h output) (Nat.zero_add t))

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff
