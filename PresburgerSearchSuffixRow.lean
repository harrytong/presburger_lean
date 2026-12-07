module

public import PresburgerSearchOccurrenceRow

/-! Materialize the inactive suffix of a binder row from the input cut.
The center separates a temporary unary count on the left from four-cell
slots on the right. The count recovers the input cut during cleanup. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow

abbrev Reg := Fin 13

def quota (s : TapeMachine.InputSymbol) : Nat :=
  match s with
  | .token .neg => 4
  | .token .conj | .token .disj | .token .imp | .token .iff | .token .ex | .token .all => 8
  | _ => 0

def width (w : Word) := 4*(PrefixWriter.scan w).length

theorem width_cons (tok : Tok) (xs : Word) :
    width (tok::xs)=quota (.token tok)+width xs := by
  cases tok <;> simp [width,PrefixWriter.scan,emitToken,quota] <;> omega

def service : TapeMachine.Program where
  states := 13
  start := 0
  transition q s cell := match q.val with
    | 0 => .move 1 (some true) .stay .left
    | 1 =>
      match s with
      | .rightEnd => .move 4 cell .stay .right
      | .token _ => if quota s=0 then .move 1 (some false) .right .left
                    else .move 2 (some false) .stay .right
      | _ => .halt false
    | 2 =>
      if cell.isSome then .move 2 cell .stay .right
      else .move (if quota s=4 then 7 else 11) (some false) .stay .right
    | 3 => if cell.isSome then .move 3 cell .stay .left else .move 1 cell .right .stay
    | 4 =>
      match cell with
      | some false => .move 4 none .left .right
      | some true => .move 12 none .stay .stay
      | none => .halt false
    | 5 => .move 3 (some false) .stay .left
    | 6 => .move 5 (some false) .stay .right
    | 7 => .move 6 (some false) .stay .right
    | 8 => .move 7 (some false) .stay .right
    | 9 => .move 8 (some false) .stay .right
    | 10 => .move 9 (some false) .stay .right
    | 11 => .move 10 (some false) .stay .right
    | _ => .halt true

def band (base : Memory) (g l r : Nat) : Memory := fun i =>
  if i=g then some true else if (l ≤ i) ∧ (i ≤ r) then some false else base i

def resultTape (base : Memory) (g r : Nat) : Memory := fun i =>
  if (g < i) ∧ (i ≤ r) then some false else base i

theorem left_write (base : Memory) (g j r : Nat) (lo : j < g) (hi : g ≤ r) :
    SearchCounter.put (band base g (j+1) r) j (some false)=band base g j r := by
  funext i
  by_cases atHead : i = j
  · subst i
    simp [SearchCounter.put, band, Nat.ne_of_lt lo, show j ≤ r by omega]
  · have bounds : (j + 1 ≤ i ∧ i ≤ r) ↔ (j ≤ i ∧ i ≤ r) := by omega
    simp only [SearchCounter.put, ite_eq_right atHead, band, propext bounds]

theorem right_write (base : Memory) (g l r : Nat) (lo : l ≤ g) (hi : g ≤ r) :
    SearchCounter.put (band base g l r) (r+1) (some false)=band base g l (r+1) := by
  funext i
  by_cases atHead : i = r + 1
  · subst i
    simp [SearchCounter.put, band, show r + 1 ≠ g by omega, show l ≤ r + 1 by omega]
  · have bounds : (l ≤ i ∧ i ≤ r) ↔ (l ≤ i ∧ i ≤ r + 1) := by omega
    simp only [SearchCounter.put, ite_eq_right atHead, band, propext bounds]

theorem left_erase (base : Memory) (g j r : Nat) (lo : j < g) (empty : base j=none) :
    SearchCounter.put (band base g j r) j none=band base g (j+1) r := by
  funext i
  by_cases atHead : i = j
  · subst i
    simp [SearchCounter.put, band, Nat.ne_of_lt lo, empty]
  · have bounds : (j ≤ i ∧ i ≤ r) ↔ (j + 1 ≤ i ∧ i ≤ r) := by omega
    simp only [SearchCounter.put, ite_eq_right atHead, band, propext bounds]

theorem init_band (base : Memory) (g : Nat) :
    SearchCounter.put base g (some true)=band base g g g := by
  funext i
  by_cases atGuard : i = g
  · subst i
    simp [SearchCounter.put, band]
  · have outside : ¬(g ≤ i ∧ i ≤ g) := by omega
    simp [SearchCounter.put, band, atGuard, outside]

theorem finish_band (base : Memory) (g r : Nat) (empty : base g=none) :
    SearchCounter.put (band base g g r) g none=resultTape base g r := by
  funext i
  by_cases atGuard : i = g
  · subst i
    simp [SearchCounter.put, resultTape, empty]
  · have bounds : (g ≤ i ∧ i ≤ r) ↔ (g < i ∧ i ≤ r) := by omega
    simp only [SearchCounter.put, ite_eq_right atGuard, band, resultTape, propext bounds]

theorem occupied (base : Memory) (g l r i : Nat) (lo : l ≤ i) (hi : i ≤ r) :
    ((band base g l r) i).isSome=true := by
  by_cases e : i=g <;> simp [band,e,lo,hi]

abbrev Path (w : Word) (cap : Nat) := FrameStack.Route service w cap
abbrev live (q : Reg) : Sum Reg Bool := .inl q

theorem go {w : Word} {cap : Nat} (q r : Reg) (p x i y : Nat) (m u : Memory) (v : Option Bool)
    (di dw : TapeMachine.Motion)
    (act : service.transition q (TapeMachine.scanInput w p) (m x)=.move r v di dw)
    (ip : TapeMachine.shift p di=i) (wp : TapeMachine.shift x dw=y)
    (fit : i ≤ w.length+1) (space : y+1 ≤ cap) (put : SearchCounter.put m x v=u) :
    Path w cap (live q) p x m (live r) i y u := by
  intro tm pk room old
  refine ⟨1,max pk (y+1),le_max_right _ _,max_le old space,?_⟩
  let start : TapeMachine.Config service.states := atCell (live q) p x tm pk m
  have move : travelRun service w 1 start = TapeMachine.perform w start (.move r v di dw) :=
    congrArg (TapeMachine.perform w start) act
  have posEq : min (TapeMachine.shift p di) (w.length+1) = i :=
    (congrArg (fun j : Nat => min j (w.length+1)) ip).trans (min_eq_left fit)
  refine move.trans ?_
  change atCell (n:=service.states) (live r) (min (TapeMachine.shift p di) (w.length+1))
      (TapeMachine.shift x dw) (tm+1) (max pk (TapeMachine.shift x dw+1)) (SearchCounter.put m x v) =
    atCell (n:=service.states) (live r) i y (tm+1) (max pk (y+1)) u
  rw [posEq,wp,put]

theorem keep {w : Word} {cap : Nat} (q r : Reg) (p x i y : Nat) (m : Memory) (di dw : TapeMachine.Motion)
    (act : service.transition q (TapeMachine.scanInput w p) (m x)=.move r (m x) di dw)
    (ip : TapeMachine.shift p di=i) (wp : TapeMachine.shift x dw=y)
    (fit : i ≤ w.length+1) (space : y+1 ≤ cap) :
    Path w cap (live q) p x m (live r) i y m :=
  go q r p x i y m m (m x) di dw act ip wp fit space (SearchCounter.put_read _ _)

theorem idle {w : Word} {cap p x : Nat} (q : Reg) (m : Memory) :
    Path w cap (live q) p x m (live q) p x m := by
  intro t h lo hi
  exact ⟨0,h,lo,hi,rfl⟩

theorem seek {w : Word} {cap : Nat} (p x n : Nat) (m : Memory) (fit : p ≤ w.length+1)
    (space : x+n+1 ≤ cap) (full : ∀ j, x ≤ j → j < x+n → (m j).isSome=true) :
    Path w cap (live 2) p x m (live 2) p (x+n) m := by
  induction n generalizing x with
  | zero => exact idle 2 m
  | succ n ih =>
    have one := keep (w:=w) (cap:=cap) 2 2 p x p (x+1) m .stay .right
      (by change (if (m x).isSome then _ else _)=_; rw [full x le_rfl (by omega)]; rfl)
      rfl rfl fit (by omega)
    have tail := ih (x+1) (by omega) (fun j lo hi => full j (by omega) (by omega))
    exact FrameStack.follow one (by simpa only [show x+1+n=x+(n+1) by omega] using tail)

theorem back {w : Word} {cap : Nat} (p x n : Nat) (m : Memory) (fit : p ≤ w.length+1)
    (space : x+n+1 ≤ cap) (full : ∀ j, x < j → j ≤ x+n → (m j).isSome=true) :
    Path w cap (live 3) p (x+n) m (live 3) p x m := by
  induction n with
  | zero => exact idle 3 m
  | succ n ih =>
    have one := keep (w:=w) (cap:=cap) 3 3 p (x+(n+1)) p (x+n) m .stay .left
      (by change (if (m (x+(n+1))).isSome then _ else _)=_; rw [full (x+(n+1)) (by omega) le_rfl]; rfl)
      rfl (by change (x+(n+1))-1=x+n; omega) fit (by omega)
    exact FrameStack.follow one (ih (by omega) (fun j lo hi => full j lo (by omega)))

/-- Finish a fixed run of one through seven zero writes. -/
theorem zeros {w : Word} {cap : Nat} (p g l r : Nat) (base : Memory) (n : Nat)
    (hn : n < 7) (lo : l ≤ g) (hi : g ≤ r) (fit : p ≤ w.length+1) (space : r+n+2 ≤ cap) :
    Path w cap (live ⟨5+n,by omega⟩) p (r+1) (band base g l r)
      (live 3) p (r+n) (band base g l (r+(n+1))) := by
  induction n generalizing r with
  | zero =>
    exact go 5 3 p (r+1) p r _ _ (some false) .stay .left rfl rfl rfl fit (by omega)
      (right_write base g l r lo hi)
  | succ n ih =>
    let q : Reg := ⟨5+n,by omega⟩
    have step : service.transition (⟨5+(n+1),by omega⟩ : Reg) (TapeMachine.scanInput w p)
        (band base g l r (r+1)) = .move q (some false) .stay .right := by
      have lim : n ≤ 5 := by omega
      interval_cases n <;> rfl
    have one := go (w:=w) (cap:=cap) _ q p (r+1) p (r+1+1) _ _ (some false) .stay .right
      step rfl rfl fit (by omega) (right_write base g l r lo hi)
    have tail := ih (r+1) (by omega) (by omega) (by omega)
    exact FrameStack.follow one (by simpa only [show r+1+n=r+(n+1) by omega,show r+1+(n+1)=r+((n+1)+1) by omega] using tail)

theorem block_run {w : Word} {cap : Nat} (p g l r n : Nat) (base : Memory) (tok : Tok)
    (seen : TapeMachine.scanInput w p=.token tok) (count : quota (.token tok)=n+2)
    (kind : n=2 ∨ n=6) (lo : l ≤ g) (hi : g ≤ r) (blankNext : base (r+1)=none)
    (fit : p ≤ w.length+1) (space : r+(n+2)+1 ≤ cap) :
    Path w cap (live 2) p (r+1) (band base g l r)
      (live 3) p (r+(n+1)) (band base g l (r+(n+2))) := by
  have hn : n < 7 := by omega
  have empty : band base g l r (r+1)=none := by
    simp [band,show r+1 ≠ g by omega,blankNext]
  let q : Reg := ⟨5+n,by omega⟩
  have rule : service.transition (2 : Reg) (TapeMachine.scanInput w p) (band base g l r (r+1)) =
      .move q (some false) .stay .right := by
    rw [seen,empty]
    change TapeMachine.Action.move (if quota (.token tok)=4 then (7 : Reg) else 11) (some false) .stay .right =
      TapeMachine.Action.move q (some false) .stay .right
    rcases kind with h|h <;> subst n <;> rw [count] <;> rfl
  have one := go (w:=w) (cap:=cap) 2 q p (r+1) p (r+1+1) _ _ (some false) .stay .right
    rule rfl rfl fit (by omega) (right_write base g l r lo hi)
  have tail := zeros (w:=w) (cap:=cap) p g l (r+1) base n hn lo (by omega) fit (by omega)
  exact FrameStack.follow one (by
    simpa only [show r+1+n=r+(n+1) by omega,show r+1+(n+1)=r+(n+2) by omega] using tail)

theorem one_token {w : Word} {cap : Nat} (p g j r : Nat) (base : Memory) (tok : Tok)
    (seen : TapeMachine.scanInput w p=.token tok) (fit : p+1 ≤ w.length+1)
    (pos : 0 < j) (lo : j < g) (hi : g ≤ r) (before : base (j-1)=none) (afterCell : quota (.token tok) ≠ 0 → base (r+1)=none)
    (space : r+quota (.token tok)+1 ≤ cap) :
    Path w cap (live 1) p j (band base g (j+1) r)
      (live 1) (p+1) (j-1) (band base g j (r+quota (.token tok))) := by
  have dispatch : service.transition (1 : Reg) (TapeMachine.scanInput w p) (band base g (j+1) r j) =
      (if quota (.token tok) = 0 then TapeMachine.Action.move (1 : Reg) (some false) .right .left
       else .move 2 (some false) .stay .right) :=
    congrArg (fun sym => service.transition (1 : Reg) sym (band base g (j+1) r j)) seen
  by_cases skip : quota (.token tok)=0
  · rw [skip,Nat.add_zero]
    exact go 1 1 p j (p+1) (j-1) _ _ (some false) .right .left
      (dispatch.trans (ite_eq_left skip))
      rfl rfl fit (by omega) (left_write base g j r lo hi)
  · have kind : quota (.token tok)=4 ∨ quota (.token tok)=8 := by
      cases tok <;> simp_all [quota]
    let n := quota (.token tok)-2
    have count : quota (.token tok)=n+2 := by dsimp [n]; omega
    have first := go (w:=w) (cap:=cap) 1 2 p j p (j+1) _ _ (some false) .stay .right
      (dispatch.trans (ite_eq_right skip))
      rfl rfl (by omega) (by omega) (left_write base g j r lo hi)
    have seekEnd : j + 1 + (r - j) = r + 1 := by omega
    have seekRight := seek (w:=w) (cap:=cap) p (j+1) (r-j) (band base g j r) (by omega)
      (by rw [seekEnd]; omega) (by
        intro i fromHead toEdge
        rw [seekEnd] at toEdge
        exact occupied base g j r i (by omega) (by omega))
    rw [seekEnd] at seekRight
    have write := block_run (w:=w) (cap:=cap) p g j r n base tok seen count (by omega)
      (by omega) hi (afterCell skip) (by omega) (by omega)
    let u := band base g j (r+(n+2))
    have backEnd : j - 1 + ((r + (n+1)) - (j-1)) = r + (n+1) := by omega
    have retreat := back (w:=w) (cap:=cap) p (j-1) ((r+(n+1))-(j-1)) u (by omega)
      (by rw [backEnd]; omega) (by
        intro i fromHead toEdge
        rw [backEnd] at toEdge
        exact occupied base g j (r+(n+2)) i (by omega) (by omega))
    rw [backEnd] at retreat
    have cell : u (j-1)=none := by
      simp [u,band,show j-1 ≠ g by omega,show ¬j ≤ j-1 by omega,before]
    have resume := keep (w:=w) (cap:=cap) 3 1 p (j-1) (p+1) (j-1) u .right .stay
      (by rw [cell]; rfl) rfl rfl fit (by omega)
    rw [count]
    exact FrameStack.follow first (FrameStack.follow seekRight (FrameStack.follow write
      (FrameStack.follow retreat resume)))

theorem scan_tokens {w : Word} {cap : Nat} (rest : Word) (base : Memory) (g : Nat) :
    ∀ (p j r : Nat), Reads w p rest → (rest.length ≤ j) → (j < g) → (g ≤ r) →
    (∀ (i : Nat), (j-rest.length ≤ i) → (i ≤ r+width rest) → base i=none) →
    r+width rest+1 ≤ cap →
    Path w cap (live 1) p j (band base g (j+1) r)
      (live 1) (p+rest.length) (j-rest.length) (band base g (j-rest.length+1) (r+width rest)) := by
  induction rest with
  | nil => intro p j r _ _ _ _ _ _; exact idle 1 _
  | cons tok xs ih =>
    intro p j r rr leftRoom lo hi clear space
    simp only [width_cons,List.length_cons] at leftRoom clear space ⊢
    let inc := quota (.token tok)
    have one := one_token (w:=w) (cap:=cap) p g j r base tok rr.1 rr.2.1 (by omega) lo hi
      (clear _ (by omega) (by omega)) (fun hn => clear _ (by omega) (by omega)) (by omega)
    have tail := ih (p+1) (j-1) (r+inc) rr.2.2 (by omega) (by omega) (by omega)
      (fun i a b => clear i (by omega) (by change i ≤ (r + quota (.token tok)) + width xs at b; omega)) (by change (r + quota (.token tok)) + width xs + 1 ≤ cap; omega)
    have a : j-1+1=j := by omega
    have b : j-1-xs.length=j-(xs.length+1) := by omega
    have c : p+1+xs.length=p+(xs.length+1) := by omega
    rw [a] at tail
    simpa only [b,c,inc,Nat.add_assoc] using FrameStack.follow one tail

theorem unwind {w : Word} {cap : Nat} (k : Nat) (base : Memory) (g r : Nat) :
    ∀ (i dst : Nat), i+k=g → (0 < i) → (g ≤ r) → (r+1 ≤ cap) → (dst+k ≤ w.length+1) →
      (∀ (j : Nat), (i ≤ j) → (j ≤ g) → base j=none) →
      Path w cap (live 4) (dst+k) i (band base g i r) (live 12) dst g (resultTape base g r) := by
  induction k with
  | zero =>
    intro i dst eqn _ _ space fit clear
    change i=g at eqn
    subst i
    exact go 4 12 dst g dst g _ _ none .stay .stay
      (by rw [show band base g g r g=some true by simp [band]]; rfl)
      rfl rfl fit (by omega) (finish_band _ _ _ (clear g le_rfl le_rfl))
  | succ k ih =>
    intro i dst align pos hi space fit clear
    have lt : i < g := by omega
    have cell : band base g i r i=some false := by simp [band,show i ≠ g by omega,show i ≤ r by omega]
    have first := go (w:=w) (cap:=cap) 4 4 (dst+(k+1)) i (dst+k) (i+1) (band base g i r) (band base g (i+1) r) none .left .right
      (by rw [cell]; rfl) (by change (dst+(k+1))-1=dst+k; omega) rfl (by omega) (by omega)
      (left_erase base g i r lt (clear i le_rfl lt.le))
    exact FrameStack.follow first (ih (i+1) dst (by omega) (by omega) hi space (by omega)
      (fun j a b => clear j (by omega) b))

theorem finish {w : Word} {cap p g : Nat} (m : Memory) :
    Path w cap (live 12) p g m (.inr true) p g m := by
  intro t h lo hi
  exact ⟨1,h,lo,hi,by rw [travel_one]; rfl⟩

/-- The input and work heads return to their entry positions. The extra cell
reserved on the left is the empty cursor for the last scanning iteration. -/
theorem suffix_roundtrip (pre post : Word) (base : Memory) (g cap : Nat)
    (room : post.length+1 ≤ g) (budget : g+width post+1 ≤ cap)
    (clear : ∀ (i : Nat), (g-1-post.length ≤ i) → (i ≤ g+width post) → base i=none) :
    let w := pre++post
    Path w cap (live 0) (pre.length+1) g base (.inr true) (pre.length+1) g
      (resultTape base g (g+width post)) := by
  let w := pre++post
  let p := pre.length+1
  change Path w cap (live 0) p g base (.inr true) p g _
  have len : w.length=pre.length+post.length := by simp [w]
  have endPos : p+post.length=w.length+1 := by change pre.length+1+post.length=w.length+1; omega
  have read : Reads w p post := by
    simpa only [List.append_nil] using reads_segment post [] pre
  have fit : p ≤ w.length+1 := by omega
  have enter := go (w:=w) (cap:=cap) 0 1 p g p (g-1) base _ (some true) .stay .left
    rfl rfl rfl fit (by omega) (init_band base g)
  have body := scan_tokens (w:=w) (cap:=cap) post base g p (g-1) g read (by omega) (by omega)
    le_rfl clear budget
  have a : g-1+1=g := by omega
  rw [a] at body
  let i := g-1-post.length+1
  let r := g+width post
  have align : i+post.length=g := by dsimp [i]; omega
  have endSym : TapeMachine.scanInput w (p+post.length)=.rightEnd := by
    rw [endPos]; simp [TapeMachine.scanInput]
  have startBack := keep (w:=w) (cap:=cap) 1 4 (p+post.length) (g-1-post.length)
    (p+post.length) i (band base g i r) .stay .right (by rw [endSym]; rfl)
    rfl rfl (by omega) (by dsimp [i]; omega)
  have restore := unwind (w:=w) (cap:=cap) post.length base g r i p align (by dsimp [i]; omega)
    (by dsimp [r]; omega) budget (by omega) (fun j lo hi => clear j (by dsimp [i] at lo; omega) (by omega))
  exact FrameStack.follow enter (FrameStack.follow body
    (FrameStack.follow startBack (FrameStack.follow restore (finish _))))

theorem false_tags (base : Memory) (g r x n : Nat) (lo : g < x) (hi : x+4*n ≤ r+4) :
    Tags (resultTape base g r) x (List.replicate n false) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    change resultTape base g r x=some false ∧ Tags _ (x+4) (List.replicate n false)
    exact ⟨by simp [resultTape,lo,show x ≤ r by omega],ih (x+4) (by omega) (by omega)⟩

theorem prepared_suffix (pre post : Word) (base : Memory) (g cap : Nat)
    (room : post.length+1 ≤ g) (budget : g+width post+1 ≤ cap)
    (clear : ∀ (i : Nat), (g-1-post.length ≤ i) → (i ≤ g+width post) → base i=none) :
    let u := resultTape base g (g+width post)
    Path (pre++post) cap (live 0) (pre.length+1) g base (.inr true) (pre.length+1) g u ∧
      Tags u (g+1) (later post) ∧ width post ≤ 8*post.length ∧
      (∀ (j : Nat), ((j ≤ g) ∨ (g+width post < j)) → u j=base j) := by
  refine ⟨suffix_roundtrip pre post base g cap room budget clear,?_,?_,?_⟩
  · exact false_tags base g (g+width post) (g+1) (PrefixWriter.scan post).length
      (by omega) (by unfold width; omega)
  · unfold width; have lim := PrefixWriter.scan_length post; omega
  · intro j outside; simp [resultTape,show ¬(g < j ∧ j ≤ g+width post) by omega]

theorem append_tags (m : Memory) (xs ys : List Bool) (x : Nat) (left : Tags m x xs)
    (right : Tags m (x+4*xs.length) ys) : Tags m x (xs++ys) := by
  induction xs generalizing x with
  | nil => exact right
  | cons b bs ih =>
    refine ⟨left.1,ih (x+4) left.2 ?_⟩
    simpa only [List.length_cons,show x+4*(bs.length+1)=x+4+4*bs.length by omega] using right

/-- If a previous stage prepared the earlier slots immediately beyond the
new segment, the rank writer can use the whole row at its ordinary address. -/
theorem complete_headers (pre post : Word) (base : Memory) (x : Nat)
    (backTags : Tags base (x+4+width post) (earlier pre 0 ++ [false])) :
    Tags (resultTape base (x+3) (x+3+width post)) (x+4) (rowAt (pre++post) pre.length) := by
  let u := resultTape base (x+3) (x+3+width post)
  have front : Tags u (x+4) (later post) :=
    false_tags base (x+3) (x+3+width post) (x+4) (PrefixWriter.scan post).length
      (by omega) (by unfold width; omega)
  have back : Tags u (x+4+width post) (earlier pre 0 ++ [false]) := by
    refine tags_agree base u _ _ ?_ backTags
    intro i hi
    have outside : ¬ (x+3 < i ∧ i ≤ x+3+width post) := by omega
    simp only [u, resultTape, ite_eq_right outside]
  have aligned : Tags u (x+4+4*(later post).length) (earlier pre 0 ++ [false]) := by
    simpa only [later, List.length_replicate, width] using back
  simpa only [row_at_cut, cutRow, List.append_assoc, u] using
    append_tags u (later post) (earlier pre 0 ++ [false]) (x+4) front aligned

/-- The row producer returns at the guard. The second run starts three
cells left, at the ordinary rank-writer entry. -/
theorem variable_service (pre tail : Word) (base : Memory) (x cap i j : Nat) :
    let post := (Encoding.Token.var :: Encoding.encodeIndex i) ++ tail
    let w := pre++post
    let g := x+3
    let u := resultTape base g (g+width post)
    post.length+1 ≤ g → g+width post+1 ≤ cap →
    (∀ (a : Nat), (g-1-post.length ≤ a) → (a ≤ g+width post) → base a=none) →
    Tags base (x+4+width post) (earlier pre 0 ++ [false]) →
    AtRank (rowAt w pre.length) i j →
    Path w cap (live 0) (pre.length+1) g base (.inr true) (pre.length+1) g u ∧
      ∀ t h, travelRun rankWriter w (used j+4+1)
        (stateAt (.inl 0) (pre.length+1) x t h u) =
        stateAt (.inr true) (pre.length+1+1+i+1) (x+(used j+4)) (t+(used j+4)+1) h
          (fillWord u x (ScanWriter.bits (.var::Encoding.encodeIndex j))) := by
  dsimp only
  intro room budget clear backTags rank
  refine ⟨suffix_roundtrip _ _ _ _ _ room budget clear,?_⟩
  intro t h
  exact found_variable _ _ i j _ x t h _ rank (complete_headers _ _ base x backTags)
    (reads_segment (.var::Encoding.encodeIndex i) tail pre)

theorem blank_suffix (pre post : Word) :
    let L := (pre++post).length
    let g := L+1
    Path (pre++post) (9*L+2) (live 0) (pre.length+1) g PrenexShape.blank
      (.inr true) (pre.length+1) g (resultTape PrenexShape.blank g (g+width post)) := by
  have lim := PrefixWriter.scan_length post
  apply suffix_roundtrip
  · simp only [List.length_append]; omega
  · simp only [List.length_append,width]; omega
  · intro _ _ _; rfl

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow
