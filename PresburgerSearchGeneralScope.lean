module

public import PresburgerSearchGeneralShape

/-! Physical scope checking after general shape validation. One work cell is
reserved at the left. A true frame represents a binder and a false frame a
pending right child. A variable counts only true frames on its leftward tour. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope

abbrev State := Fin 7
def nodeAction (s : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 7 :=
  match s with
  | .token .ex | .token .all => .move 1 (some true) .right .right
  | .token .eq | .token .add | .token .conj | .token .disj | .token .imp | .token .iff =>
    .move 1 (some false) .right .right
  | .token .neg | .token .succ => .move 1 v .right .stay
  | .token .zero => .move 4 v .right .stay
  | .token .var => .move 2 v .right .left
  | _ => .halt false

def engine : TapeMachine.Program where
  states := 7
  start := 0
  transition q s v := match q.val with
    | 0 => .move 1 v .right .right
    | 1 => nodeAction s v
    | 2 => match v with
      | none => .halt false
      | some false => .move 2 v .stay .left
      | some true => match s with
        | .token .indexStep => .move 2 v .right .left
        | .token .indexEnd => .move 3 v .right .right
        | _ => .halt false
    | 3 => match v with
      | none => .move 4 v .stay .stay
      | some _ => .move 3 v .stay .right
    | 4 => .move 5 v .stay .left
    | 5 => match v with
      | some true => .move 4 none .stay .stay
      | some false => .move 1 none .stay .stay
      | none => if s=.rightEnd then .move 6 none .left .stay else .halt false
    | _ => if s=.leftEnd then .halt true else .move 6 v .left .stay

def validator := GeneralShape.shapeGuard engine

theorem validator_states : validator.states=16 := rfl

def frameTape (fs : List Bool) : Memory
  | 0 => none
  | j+1 => PrenexShape.cells fs j

def top (fs : List Bool) := fs.length+1
def active : List Bool → Nat
  | [] => 0
  | true::fs => active fs+1
  | false::fs => active fs

theorem free_top (fs : List Bool) : frameTape fs (top fs)=none :=
  free_tail fs fs.length le_rfl

theorem frame_push (fs : List Bool) (b : Bool) :
    SearchCounter.put (frameTape fs) (top fs) (some b)=frameTape (b::fs) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [frameTape,top,PrenexShape.cells,SearchCounter.put]

theorem frame_pop (fs : List Bool) (b : Bool) :
    SearchCounter.put (frameTape (b::fs)) (top fs) none=frameTape fs := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    have erased := congrFun (erase_top b fs) i
    simpa only [frameTape,top,SearchCounter.put,Nat.succ.injEq] using erased

def Layers (m : Memory) : List Bool → Prop
  | [] => m 0=none
  | b::fs => m (top fs)=some b ∧ Layers m fs

theorem layers_copy (m u : Memory) (fs : List Bool)
    (same : ∀ i, i ≤ fs.length → u i=m i) (h : Layers m fs) : Layers u fs := by
  induction fs with
  | nil => exact (same 0 le_rfl).trans h
  | cons b fs ih =>
    exact ⟨(same (top fs) le_rfl).trans h.1,ih (fun i hi => same i (Nat.le_succ_of_le hi)) h.2⟩

theorem frame_layers (fs : List Bool) : Layers (frameTape fs) fs := by
  induction fs with
  | nil => rfl
  | cons b fs ih =>
    rw [← frame_push fs b]
    refine ⟨ite_eq_left rfl,layers_copy _ _ fs ?_ ih⟩
    intro i hi
    exact ite_eq_right (show i ≠ top fs by unfold top; omega)

theorem inside_cells (m : Memory) (fs : List Bool) (h : Layers m fs)
    (i : Nat) (pos : 0 < i) (hi : i ≤ fs.length) : ∃ b, m i=some b := by
  induction fs with
  | nil => simp at hi; omega
  | cons b fs ih =>
    by_cases e : i=top fs
    · exact ⟨b,by rw [e]; exact h.1⟩
    · exact ih h.2 (by simp only [List.length_cons] at hi; unfold top at e; omega)

abbrev Path (w : TapeMachine.Word) := FrameStack.Route engine w (w.length+2)
abbrev liveState (q : State) : Sum State Bool := .inl q
def Failed (w : TapeMachine.Word) (q : State) (p x : Nat) (m : Memory) : Prop :=
  ∃ i y u, Path w (liveState q) p x m (.inr false) i y u

def Ends (w : TapeMachine.Word) (q : State) (p x : Nat) (m : Memory)
    (ok : Bool) (dst y : Nat) (u : Memory) : Prop :=
  if ok then Path w (liveState q) p x m (liveState 4) dst y u else Failed w q p x m

theorem before_end {w : TapeMachine.Word} {q r : State} {p x i y dst z : Nat} {m u v : Memory} {ok : Bool}
    (a : Path w (liveState q) p x m (liveState r) i y u) (b : Ends w r i y u ok dst z v) :
    Ends w q p x m ok dst z v := by
  cases ok with
  | true => exact FrameStack.follow a b
  | false =>
    obtain ⟨j,k,t,tail⟩ := b
    exact ⟨j,k,t,FrameStack.follow a tail⟩

theorem go {w : TapeMachine.Word} (q r : State) (p x i y : Nat) (m u : Memory) (v : Option Bool)
    (di dw : TapeMachine.Motion)
    (act : engine.transition q (TapeMachine.scanInput w p) (m x)=.move r v di dw)
    (ip : TapeMachine.shift p di=i) (wp : TapeMachine.shift x dw=y)
    (fit : i ≤ w.length+1) (space : y+1 ≤ w.length+2) (put : SearchCounter.put m x v=u) :
    Path w (liveState q) p x m (liveState r) i y u := by
  intro tm pk room old
  refine ⟨1,max pk (y+1),le_max_right _ _,max_le old space,?_⟩
  let start : TapeMachine.Config engine.states := atCell (liveState q) p x tm pk m
  have move : travelRun engine w 1 start = TapeMachine.perform w start (.move r v di dw) :=
    congrArg (TapeMachine.perform w start) act
  have posEq : min (TapeMachine.shift p di) (w.length+1) = i :=
    (congrArg (fun j : Nat => min j (w.length+1)) ip).trans (min_eq_left fit)
  refine move.trans ?_
  change atCell (n:=engine.states) (liveState r) (min (TapeMachine.shift p di) (w.length+1))
      (TapeMachine.shift x dw) (tm+1) (max pk (TapeMachine.shift x dw+1)) (SearchCounter.put m x v) =
    atCell (n:=engine.states) (liveState r) i y (tm+1) (max pk (y+1)) u
  rw [posEq,wp,put]

theorem preserve {w : TapeMachine.Word} (q r : State) (p x i y : Nat) (m : Memory) (di dw : TapeMachine.Motion)
    (act : engine.transition q (TapeMachine.scanInput w p) (m x)=.move r (m x) di dw)
    (ip : TapeMachine.shift p di=i) (wp : TapeMachine.shift x dw=y)
    (fit : i ≤ w.length+1) (space : y+1 ≤ w.length+2) :
    Path w (liveState q) p x m (liveState r) i y m :=
  go q r p x i y m m (m x) di dw act ip wp fit space (SearchCounter.put_read _ _)

theorem halt_here {w : TapeMachine.Word} (q : State) (p x : Nat) (m : Memory) (b : Bool)
    (act : engine.transition q (TapeMachine.scanInput w p) (m x)=.halt b) :
    Path w (liveState q) p x m (.inr b) p x m := by
  intro tm pk room old
  exact ⟨1,pk,room,old,by rw [travel_one]; change TapeMachine.perform w _ (engine.transition q (TapeMachine.scanInput w p) (m x))=_; rw [act]; rfl⟩

theorem return_top (w : TapeMachine.Word) (p x n : Nat) (m : Memory)
    (fit : p ≤ w.length+1) (space : x+n+1 ≤ w.length+2) (edge : m (x+n)=none)
    (bits : ∀ i, x ≤ i → i < x+n → ∃ b, m i=some b) :
    Path w (liveState 3) p x m (liveState 4) p (x+n) m := by
  induction n generalizing x with
  | zero =>
    exact preserve 3 4 p x p x m .stay .stay (by rw [show m x=none from edge]; rfl) rfl rfl fit space
  | succ n ih =>
    obtain ⟨b,cell⟩ := bits x le_rfl (by omega)
    have first := preserve (w:=w) 3 3 p x p (x+1) m .stay .right (by rw [cell]; rfl) rfl rfl fit (by omega)
    have addr : x+1+n=x+(n+1) := by omega
    have tail := ih (x+1) (by omega) (by simpa only [addr] using edge)
      (fun i lo hi => bits i (by omega) (by omega))
    exact FrameStack.follow first (by simpa only [addr] using tail)

theorem seek_index (w : TapeMachine.Word) (m : Memory) (T : Nat)
    (room : T+1 ≤ w.length+2) (edge : m T=none)
    (bits : ∀ i, 0 < i → i < T → ∃ b, m i=some b)
    (fs : List Bool) : ∀ j p, Layers m fs → fs.length < T → Reads w p (Encoding.encodeIndex j) →
      Ends w 2 p fs.length m (decide (j < active fs)) (p+(Encoding.encodeIndex j).length) T m := by
  induction fs with
  | nil =>
    intro j p empty _ _
    have bad := halt_here (w:=w) 2 p 0 m false (by rw [show m 0=none from empty]; rfl)
    have miss : decide (j < active [])=false := by simp [active]
    rw [miss]
    exact (show Failed w 2 p 0 m from ⟨p,0,m,bad⟩)
  | cons b fs ih =>
    intro j p layout bound read
    have cell := layout.1
    change m (fs.length+1)=some b at cell
    simp only [List.length_cons] at bound ⊢
    cases b with
    | false =>
      have fit : p ≤ w.length+1 := by cases j <;> have h := read.2.1 <;> omega
      have left := preserve (w:=w) 2 2 p (fs.length+1) p fs.length m .stay .left (by rw [cell]; rfl)
        rfl rfl fit (by omega)
      exact before_end left (ih j p layout.2 (by omega) read)
    | true =>
      cases j with
      | succ j =>
        have next := preserve (w:=w) 2 2 p (fs.length+1) (p+1) fs.length m .right .left
          (by rw [cell,read.1]; rfl) rfl rfl read.2.1 (by omega)
        have tail := ih j (p+1) layout.2 (by omega) read.2.2
        have same : p+1+(Encoding.encodeIndex j).length=p+(Encoding.encodeIndex (j+1)).length := by
          simp only [Encoding.encodeIndex,List.length_cons]; omega
        simpa only [active,Nat.succ_lt_succ_iff,same] using before_end next tail
      | zero =>
        have fit := read.2.1
        have first := preserve (w:=w) 2 3 p (fs.length+1) (p+1) (fs.length+2) m .right .right
          (by rw [cell,read.1]; rfl) rfl rfl fit (by omega)
        let x := fs.length+2
        have addr : x+(T-x)=T := by dsimp [x]; omega
        have tail := return_top w (p+1) x (T-x) m fit (by omega) (by simpa only [addr] using edge)
          (fun i lo hi => bits i (by dsimp [x] at lo; omega) (by omega))
        rw [addr] at tail
        have path := FrameStack.follow first tail
        simpa [active,Encoding.encodeIndex,Ends] using path

def Checks (word : TapeMachine.Word) (test : Nat → Bool) : Prop :=
  ∀ (w : TapeMachine.Word) (p : Nat) (fs : List Bool), Reads w p word →
    fs.length+word.length+2 ≤ w.length+2 →
    Ends w 1 p (top fs) (frameTape fs) (test (active fs)) (p+word.length) (top fs) (frameTape fs)

theorem reads_end (w word : TapeMachine.Word) (p : Nat) (fit : p ≤ w.length+1) (r : Reads w p word) :
    p+word.length ≤ w.length+1 := by
  induction word generalizing p with
  | nil => exact fit
  | cons t ts ih =>
    have lim := ih (p+1) r.2.1 r.2.2
    simp only [List.length_cons]; omega

theorem zero_checks : Checks [.zero] (fun _ => true) := by
  intro w p fs r space
  exact preserve 1 4 p (top fs) (p+1) (top fs) _ .right .stay
    (by rw [r.1]; rfl) rfl rfl r.2.1 (by unfold top; simp at space; omega)

theorem var_checks (j : Nat) : Checks (.var :: Encoding.encodeIndex j) (fun d => decide (j<d)) := by
  intro w p fs r space
  have room : top fs+1 ≤ w.length+2 := by unfold top; simp only [List.length_cons] at space; omega
  have start := preserve (w:=w) 1 2 p (top fs) (p+1) fs.length (frameTape fs) .right .left
    (by rw [r.1]; rfl) rfl rfl r.2.1 (by unfold top at room; omega)
  have tour := seek_index w (frameTape fs) (top fs) room (free_top fs)
    (fun i lo hi => inside_cells _ fs (frame_layers fs) i lo (by unfold top at hi; omega))
    fs j (p+1) (frame_layers fs) (Nat.lt_succ_self _) r.2.2
  have dst : p+1+(Encoding.encodeIndex j).length=p+(.var :: Encoding.encodeIndex j).length := by
    simp only [List.length_cons]; omega
  simpa only [dst] using before_end start tour

theorem plain_checks (tok : Encoding.Token) (word : TapeMachine.Word) (test : Nat → Bool)
    (action : ∀ v, nodeAction (.token tok) v=.move 1 v .right .stay)
    (child : Checks word test) : Checks (tok::word) test := by
  intro w p fs r space
  simp only [List.length_cons] at space ⊢
  have step := preserve (w:=w) 1 1 p (top fs) (p+1) (top fs) (frameTape fs) .right .stay
    (by rw [r.1]; exact action _) rfl rfl r.2.1 (by unfold top; omega)
  have tail := child w (p+1) fs r.2.2 (by omega)
  simpa only [show p+1+word.length=p+(word.length+1) by omega] using before_end step tail

theorem push_frame (w : TapeMachine.Word) (p : Nat) (fs : List Bool) (b : Bool) (tok : Encoding.Token)
    (act : ∀ v, nodeAction (.token tok) v=.move 1 (some b) .right .right)
    (seen : TapeMachine.scanInput w p=.token tok) (fit : p+1 ≤ w.length+1) (room : top fs+2 ≤ w.length+2) :
    Path w (liveState 1) p (top fs) (frameTape fs) (liveState 1) (p+1) (top (b::fs)) (frameTape (b::fs)) :=
  go 1 1 p (top fs) (p+1) (top (b::fs)) _ _ (some b) .right .right
    (by rw [seen]; exact act _) rfl rfl fit room (frame_push fs b)

theorem pop_frame (w : TapeMachine.Word) (p : Nat) (fs : List Bool) (b : Bool)
    (fit : p ≤ w.length+1) (room : top fs+1 ≤ w.length+2) :
    Path w (liveState 4) p (top (b::fs)) (frameTape (b::fs))
      (liveState (if b then 4 else 1)) p (top fs) (frameTape fs) := by
  have one := preserve (w:=w) 4 5 p (top (b::fs)) p (top fs) (frameTape (b::fs)) .stay .left
    rfl rfl rfl fit room
  have cell := (frame_layers (b::fs)).1
  have two := go (w:=w) 5 (if b then 4 else 1) p (top fs) p (top fs) (frameTape (b::fs)) (frameTape fs) none .stay .stay
    (by rw [cell]; cases b <;> rfl) rfl rfl fit room (frame_pop fs b)
  exact FrameStack.follow one two

theorem binder_checks (tok : Encoding.Token) (word : TapeMachine.Word) (test : Nat → Bool)
    (act : ∀ v, nodeAction (.token tok) v=.move 1 (some true) .right .right)
    (child : Checks word test) : Checks (tok::word) (fun n => test (n+1)) := by
  intro w p fs read space
  simp only [List.length_cons] at space ⊢
  have room : top fs+2 ≤ w.length+2 := by unfold top; omega
  have first := push_frame w p fs true tok act read.1 read.2.1 room
  have body := child w (p+1) (true::fs) read.2.2 (by simp only [List.length_cons]; omega)
  change Ends w 1 (p+1) _ _ (test (active fs+1)) _ _ _ at body
  have last := pop_frame w (p+1+word.length) fs true (reads_end w word _ read.2.1 read.2.2) (by omega)
  have addr : p+1+word.length=p+(word.length+1) := by omega
  cases h : test (active fs+1) with
  | true =>
    simp only [h] at body
    have childPath : Path w (liveState 1) (p+1) (top (true::fs)) (frameTape (true::fs))
        (liveState 4) (p+1+word.length) (top (true::fs)) (frameTape (true::fs)) := body
    have trip : Path w (liveState 1) p (top fs) (frameTape fs)
        (liveState 4) (p+1+word.length) (top fs) (frameTape fs) :=
      FrameStack.follow first (FrameStack.follow childPath last)
    rw [addr] at trip
    exact trip
  | false =>
    simp only [h] at body
    obtain ⟨i,y,u,bad⟩ := body
    exact ⟨i,y,u,FrameStack.follow first bad⟩

theorem pair_checks (tok : Encoding.Token) (a b : TapeMachine.Word) (f g : Nat → Bool)
    (act : ∀ v, nodeAction (.token tok) v=.move 1 (some false) .right .right)
    (left : Checks a f) (right : Checks b g) : Checks (tok::(a++b)) (fun d => f d && g d) := by
  intro w p fs read space
  simp only [List.length_cons,List.length_append] at space ⊢
  obtain ⟨ra,rb⟩ := WordAdder.OperandStage.EqualityReader.SyntaxSkip.split_reads w a b (p+1) read.2.2
  have room : top fs+2 ≤ w.length+2 := by unfold top; omega
  have one := push_frame w p fs false tok act read.1 read.2.1 room
  have lhs := left w (p+1) (false::fs) ra (by simp only [List.length_cons]; omega)
  change Ends w 1 (p+1) _ _ (f (active fs)) _ _ _ at lhs
  cases h : f (active fs) with
  | false =>
    simp only [h] at lhs
    obtain ⟨i,y,u,bad⟩ := lhs
    exact ⟨i,y,u,FrameStack.follow one bad⟩
  | true =>
    simp only [h] at lhs
    have pop := pop_frame w (p+1+a.length) fs false (reads_end w a _ read.2.1 ra) (by omega)
    have tail := right w (p+1+a.length) fs rb (by omega)
    have path := before_end (FrameStack.follow one (FrameStack.follow lhs pop)) tail
    simpa only [Bool.true_and,show p+1+a.length+b.length=p+(a.length+b.length+1) by omega] using path

def fitsTerm {n : Nat} : Term n → Nat → Bool
  | .zero,_ => true
  | .var i,d => decide (i.val<d)
  | .succ t,d => fitsTerm t d
  | .add a b,d => fitsTerm a d && fitsTerm b d

def fitsFormula {n : Nat} : Original.Syntax n → Nat → Bool
  | .eq a b,d => fitsTerm a d && fitsTerm b d
  | .neg a,d => fitsFormula a d
  | .conj a b,d | .disj a b,d | .imp a b,d | .iff a b,d => fitsFormula a d && fitsFormula b d
  | .ex a,d | .all a,d => fitsFormula a (d+1)

theorem term_checks {n : Nat} (a : Term n) : Checks (Encoding.encodeTerm a) (fitsTerm a) := by
  induction a with
  | zero => exact zero_checks
  | var i => exact var_checks i.val
  | succ a ih => exact plain_checks .succ _ _ (fun _ => rfl) ih
  | add a b ha hb => exact pair_checks .add _ _ _ _ (fun _ => rfl) ha hb

theorem formula_checks {n : Nat} (a : Original.Syntax n) :
    Checks (Encoding.encodeFormula a) (fitsFormula a) := by
  induction a with
  | eq a b => exact pair_checks .eq _ _ _ _ (fun _ => rfl) (term_checks a) (term_checks b)
  | neg a ih => exact plain_checks .neg _ _ (fun _ => rfl) ih
  | conj a b ha hb => exact pair_checks .conj _ _ _ _ (fun _ => rfl) ha hb
  | disj a b ha hb => exact pair_checks .disj _ _ _ _ (fun _ => rfl) ha hb
  | imp a b ha hb => exact pair_checks .imp _ _ _ _ (fun _ => rfl) ha hb
  | iff a b ha hb => exact pair_checks .iff _ _ _ _ (fun _ => rfl) ha hb
  | ex a ih => exact binder_checks .ex _ _ (fun _ => rfl) ih
  | all a ih => exact binder_checks .all _ _ (fun _ => rfl) ih

theorem term_arity {n : Nat} (a : Term n) : fitsTerm a n=true := by
  induction a with
  | var i => simp [fitsTerm,i.isLt]
  | zero => rfl
  | succ a ih => exact ih
  | add a b ha hb => simp [fitsTerm,ha,hb]

theorem formula_arity {n : Nat} (a : Original.Syntax n) : fitsFormula a n=true := by
  induction a <;> simp_all [fitsFormula,term_arity]

theorem term_retype {n : Nat} (a : Term n) (d : Nat) (ok : fitsTerm a d=true) :
    ∃ b : Term d, Encoding.encodeTerm b=Encoding.encodeTerm a := by
  induction a with
  | zero => exact ⟨.zero,rfl⟩
  | var i => exact ⟨.var ⟨i.val,of_decide_eq_true ok⟩,rfl⟩
  | succ a ih =>
    obtain ⟨u,h⟩ := ih ok
    exact ⟨.succ u,congrArg (List.cons Encoding.Token.succ) h⟩
  | add a b ha hb =>
    have both : fitsTerm a d=true ∧ fitsTerm b d=true := by simpa only [fitsTerm,fitsFormula,Bool.and_eq_true] using ok
    obtain ⟨l,r⟩ := both
    obtain ⟨u,hu⟩ := ha l
    obtain ⟨v,hv⟩ := hb r
    exact ⟨.add u v,by simp only [Encoding.encodeTerm,hu,hv]⟩

theorem formula_retype {n : Nat} (a : Original.Syntax n) : ∀ d, fitsFormula a d=true →
    ∃ b : Original.Syntax d, Encoding.encodeFormula b=Encoding.encodeFormula a := by
  induction a with
  | eq a b =>
    intro d ok
    have both : fitsTerm a d=true ∧ fitsTerm b d=true := by simpa only [fitsTerm,fitsFormula,Bool.and_eq_true] using ok
    obtain ⟨l,r⟩ := both
    obtain ⟨u,hu⟩ := term_retype a d l
    obtain ⟨v,hv⟩ := term_retype b d r
    exact ⟨.eq u v,by simp only [Encoding.encodeFormula,hu,hv]⟩
  | neg a ih =>
    intro d ok
    obtain ⟨u,hu⟩ := ih d ok
    exact ⟨.neg u,congrArg (List.cons Encoding.Token.neg) hu⟩
  | ex a ih =>
    intro d ok
    obtain ⟨u,hu⟩ := ih (d+1) ok
    exact ⟨.ex u,congrArg (List.cons Encoding.Token.ex) hu⟩
  | all a ih =>
    intro d ok
    obtain ⟨u,hu⟩ := ih (d+1) ok
    exact ⟨.all u,congrArg (List.cons Encoding.Token.all) hu⟩
  | conj a b ha hb =>
    intro d ok
    have both : fitsFormula a d=true ∧ fitsFormula b d=true := by simpa only [fitsFormula,Bool.and_eq_true] using ok
    obtain ⟨l,r⟩ := both
    obtain ⟨u,hu⟩ := ha d l
    obtain ⟨v,hv⟩ := hb d r
    exact ⟨.conj u v,by simp only [Encoding.encodeFormula,hu,hv]⟩
  | disj a b ha hb =>
    intro d ok
    have both : fitsFormula a d=true ∧ fitsFormula b d=true := by simpa only [fitsFormula,Bool.and_eq_true] using ok
    obtain ⟨l,r⟩ := both
    obtain ⟨u,hu⟩ := ha d l
    obtain ⟨v,hv⟩ := hb d r
    exact ⟨.disj u v,by simp only [Encoding.encodeFormula,hu,hv]⟩
  | imp a b ha hb =>
    intro d ok
    have both : fitsFormula a d=true ∧ fitsFormula b d=true := by simpa only [fitsFormula,Bool.and_eq_true] using ok
    obtain ⟨l,r⟩ := both
    obtain ⟨u,hu⟩ := ha d l
    obtain ⟨v,hv⟩ := hb d r
    exact ⟨.imp u v,by simp only [Encoding.encodeFormula,hu,hv]⟩
  | iff a b ha hb =>
    intro d ok
    have both : fitsFormula a d=true ∧ fitsFormula b d=true := by simpa only [fitsFormula,Bool.and_eq_true] using ok
    obtain ⟨l,r⟩ := both
    obtain ⟨u,hu⟩ := ha d l
    obtain ⟨v,hv⟩ := hb d r
    exact ⟨.iff u v,by simp only [Encoding.encodeFormula,hu,hv]⟩

theorem rewind_clean (w : TapeMachine.Word) (p : Nat) (fit : p ≤ w.length+1) :
    Path w (liveState 6) p 0 (frameTape []) (.inr true) 0 0 (frameTape []) := by
  induction p with
  | zero => exact halt_here 6 0 0 _ true rfl
  | succ p ih =>
    have away : TapeMachine.scanInput w (p+1) ≠ .leftEnd := by
      change (match w[p]? with | some t => TapeMachine.InputSymbol.token t | none => .rightEnd) ≠ _
      cases w[p]? <;> intro e <;> cases e
    have step := preserve (w:=w) 6 6 (p+1) 0 p 0 (frameTape []) .left .stay (ite_eq_right away)
      rfl rfl (by omega) (by omega)
    exact FrameStack.follow step (ih (by omega))

theorem finish_root (w : TapeMachine.Word) :
    Path w (liveState 4) (w.length+1) 1 (frameTape []) (.inr true) 0 0 (frameTape []) := by
  have step := preserve (w:=w) 4 5 (w.length+1) 1 (w.length+1) 0 (frameTape []) .stay .left
    rfl rfl rfl le_rfl (by omega)
  have edge : TapeMachine.scanInput w (w.length+1)=.rightEnd := by simp [TapeMachine.scanInput]
  have turn := preserve (w:=w) 5 6 (w.length+1) 0 w.length 0 (frameTape []) .left .stay
    (by rw [edge]; rfl) rfl rfl (by omega) (by omega)
  exact FrameStack.follow step (FrameStack.follow turn (rewind_clean w w.length (by omega)))

theorem empty_tape : frameTape []=PrenexShape.blank := by
  funext i; cases i <;> rfl

theorem root_run {n : Nat} (a : Original.Syntax n) :
    let w := Encoding.encodeFormula a
    let answer := fitsFormula a 0
    ∃ t h i x u, h ≤ w.length+2 ∧ (answer=true → i=0 ∧ x=0 ∧ u=PrenexShape.blank) ∧
      TapeMachine.after engine w t=atCell (.inr answer) i x t h u := by
  let w := Encoding.encodeFormula a
  have read : Reads w 1 w := by
    simpa only [List.nil_append,List.append_nil,List.length_nil] using reads_segment w [] []
  have first := preserve (w:=w) 0 1 0 0 1 1 (frameTape []) .right .right rfl rfl rfl (by omega) (by omega)
  have body := formula_checks a w 1 [] read (by change 0+w.length+2 ≤ w.length+2; omega)
  change Ends w 1 1 1 (frameTape []) (fitsFormula a 0) (1+w.length) 1 (frameTape []) at body
  dsimp only
  cases ans : fitsFormula a 0 with
  | false =>
    rw [ans] at body
    obtain ⟨i,x,u,bad⟩ := body
    obtain ⟨t,h,_,small,run⟩ := FrameStack.follow first bad 0 1 le_rfl (by omega)
    rw [empty_tape] at run
    change travelRun engine w t (TapeMachine.initial engine)=_ at run
    rw [initial_run,Nat.zero_add] at run
    exact ⟨t,h,i,x,u,small,by simp,run⟩
  | true =>
    rw [ans] at body
    have tail := finish_root w
    rw [Nat.add_comm 1 w.length] at body
    obtain ⟨t,h,_,small,run⟩ := FrameStack.follow first (FrameStack.follow body tail) 0 1 le_rfl (by omega)
    rw [empty_tape] at run
    change travelRun engine w t (TapeMachine.initial engine)=_ at run
    rw [initial_run,Nat.zero_add] at run
    exact ⟨t,h,0,0,PrenexShape.blank,small,fun _ => ⟨rfl,rfl,rfl⟩,run⟩

theorem on_encoding {n : Nat} (a : Original.Syntax n) :
    ∃ time peak, TapeMachine.Halts validator (Encoding.encodeFormula a) (fitsFormula a 0) time peak ∧
      peak ≤ (Encoding.encodeFormula a).length+2 := by
  obtain ⟨d,z,i,x,u,lim,_,run⟩ := root_run a
  have body : TapeMachine.Halts engine (Encoding.encodeFormula a) (fitsFormula a 0) d z := by
    unfold TapeMachine.Halts
    rw [run]
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨t,h,small,joined⟩ := GeneralShape.guard_accept engine _ (encoded_shape a) d z _ body
  exact ⟨t+d,max h z,joined,max_le (by omega) lim⟩

/-- On the original word, halts with exactly the closed-syntax verdict. -/
theorem validate_closed (w : TapeMachine.Word) :
    ∃ t h ans, TapeMachine.Halts validator w ans t h ∧ h ≤ w.length+2 ∧
      (ans=true ↔ Encoding.WellFormed 0 w) := by
  by_cases shaped : ∃ n, Encoding.WellFormed n w
  · obtain ⟨n,a,word⟩ := shaped
    obtain ⟨t,h,run,lim⟩ := on_encoding a
    rw [word] at run lim
    refine ⟨t,h,fitsFormula a 0,run,lim,?_⟩
    constructor
    · intro ok
      obtain ⟨b,hb⟩ := formula_retype a 0 ok
      exact ⟨b,hb.trans word⟩
    · rintro ⟨b,hb⟩
      obtain ⟨u,k,other,_⟩ := on_encoding b
      rw [formula_arity b,hb] at other
      exact (TapeMachine.deterministic run other).1
  · obtain ⟨t,h,run,lim⟩ := malformed_rejected engine w shaped
    exact ⟨t,h,false,run,by omega,by
      constructor
      · intro e; cases e
      · intro ok; exact False.elim (shaped ⟨0,ok⟩)⟩

/-- A caller can reuse the standard initial configuration after validating
a closed word. Clock and peak record the cost of both real passes. -/
theorem restored_closed (w : TapeMachine.Word) (valid : Encoding.WellFormed 0 w) :
    ∃ t h, h ≤ w.length+2 ∧ TapeMachine.after validator w t =
      atCell (.inr true) 0 0 t h PrenexShape.blank := by
  obtain ⟨a,word⟩ := valid
  have ok : shape w=true := by simpa only [word] using encoded_shape a
  obtain ⟨d,z,i,x,u,lim,home,body⟩ := root_run a
  rw [formula_arity a] at body home
  obtain ⟨rfl,rfl,rfl⟩ := home rfl
  rw [word] at body lim
  obtain ⟨t,h,i,y,m,small,home,run⟩ := GeneralShape.guard_entry engine w
  obtain ⟨rfl,rfl,rfl⟩ := home ok
  rw [ok] at run
  have safe := run_room (GeneralShape.shapeGuard engine) w t (TapeMachine.initial (GeneralShape.shapeGuard engine)) (le_refl 1)
  rw [run] at safe
  have one : 1 ≤ h := safe
  let first := offset t h (TapeMachine.initial engine)
  have start : mapped (simState 9) (Sum.inr : Bool → Sum (Fin (9+engine.states)) Bool) first =
      atCell (GeneralShape.onResult engine true) 0 0 t h PrenexShape.blank := by
    change atCell (GeneralShape.onResult engine true) 0 0 (t+0) (max h 1) PrenexShape.blank =
      atCell (GeneralShape.onResult engine true) 0 0 t h PrenexShape.blank
    rw [Nat.add_zero,max_eq_left one]
  have tailRun : travelRun engine w d first=offset t h (TapeMachine.after engine w d) := by
    rw [show first=offset t h (TapeMachine.initial engine) from rfl,offset_run,initial_run]
  have timing : (travelRun engine w d first).clock=first.clock+d := by
    rw [tailRun,body]; rfl
  have lifted := mapped_run engine (GeneralShape.shapeGuard engine) (simState 9) Sum.inr (GeneralShape.client_rule engine)
    w d first (Nat.zero_le _) (show 1 ≤ max h 1 from le_max_right _ _) timing
  let embed : TapeMachine.Config engine.states → TapeMachine.Config validator.states :=
    mapped (simState 9) Sum.inr
  have handoff : travelRun validator w t (TapeMachine.initial validator) = embed first :=
    run.trans start.symm
  have restored : travelRun engine w d first =
      offset t h (atCell (n:=engine.states) (.inr true) 0 0 d z PrenexShape.blank) :=
    tailRun.trans (congrArg (offset t h) body)
  have service : travelRun validator w d (embed first) =
      atCell (.inr true) 0 0 (t+d) (max h z) PrenexShape.blank :=
    lifted.trans (congrArg embed restored)
  refine ⟨t+d,max h z,max_le (by omega) lim,?_⟩
  exact (initial_run validator w (t+d)).symm.trans
    ((travel_add validator w t d (TapeMachine.initial validator)).trans
      ((congrArg (travelRun validator w d) handoff).trans service))

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope
