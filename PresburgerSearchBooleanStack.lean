module

public import PresburgerSearchBoolean

/-! Input-driven Boolean control with three work bits per pending connective. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack

abbrev Reg := Fin 51

def bv (b : Bool) : Nat := if b then 1 else 0
def bit (n j : Nat) : Bool := decide ((n/2^j)%2=1)
def modeOf (n : Nat) : Mode := ⟨n%8,by omega⟩
def midWrite (f : Mode) : Reg := ⟨1+f.val,by have h := f.isLt; omega⟩
def hiWrite (f : Mode) : Reg := ⟨9+f.val,by have h := f.isLt; omega⟩
def returned (b : Bool) : Reg := if b then 18 else 17
def readHi (b : Bool) : Reg := if b then 20 else 19
def readMid (b hi : Bool) : Reg := ⟨21+2*bv b+bv hi,by cases b <;> cases hi <;> decide⟩
def readLow (b hi mid : Bool) : Reg := ⟨25+4*bv b+2*bv hi+bv mid,by cases b <;> cases hi <;> cases mid <;> decide⟩
def finished (b : Bool) : Reg := if b then 34 else 33
def handle (f : Mode) (b : Bool) : Reg := ⟨35+2*f.val+bv b,by have h := f.isLt; cases b <;> simp [bv] <;> omega⟩
def threeBits (hi mid lo : Bool) := modeOf (4*bv hi+2*bv mid+bv lo)

def frame (m : Memory) (x : Nat) (f : Mode) : Memory :=
  SearchCounter.put (SearchCounter.put (SearchCounter.put m x (some (bit f.val 0)))
    (x+1) (some (bit f.val 1))) (x+2) (some (bit f.val 2))

def beginFrame (f : Mode) (di : TapeMachine.Motion) : TapeMachine.Action 51 :=
  .move (midWrite f) (some (bit f.val 0)) di .right

def controller (q : Reg) (sym : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 51 :=
  let j := q.val
  if j=0 then
    match sym with
    | .token .neg => beginFrame 3 .right
    | .token .conj => beginFrame 4 .right
    | .token .disj => beginFrame 5 .right
    | .token .imp => beginFrame 6 .right
    | .token .iff => beginFrame 7 .right
    | _ => .halt false
  else if j<9 then
    let f := modeOf (j-1)
    .move (hiWrite f) (some (bit f.val 1)) .stay .right
  else if j<17 then .move 0 (some (bit (j-9) 2)) .stay .right
  else if j<19 then .move (readHi (decide (j=18))) v .stay .left
  else if j<21 then
    let b := decide (j=20)
    match v with
    | none => .move (finished b) none .stay .right
    | some hi => .move (readMid b hi) none .stay .left
  else if j<25 then
    match v with
    | some mid => .move (readLow (bit (j-21) 1) (bit (j-21) 0) mid) none .stay .left
    | none => .halt false
  else if j<33 then
    match v with
    | some lo => .move (handle (threeBits (bit (j-25) 1) (bit (j-25) 0) lo) (bit (j-25) 2)) none .stay .stay
    | none => .halt false
  else if j<35 then .halt (decide (j=34))
  else
    let b := bit (j-35) 0
    match (j-35)/2 with
    | 0 => .move (returned false) v .stay .stay
    | 1 => .move (returned true) v .stay .stay
    | 2 => .move (returned b) v .stay .stay
    | 3 => .move (returned (!b)) v .stay .stay
    | 4 => beginFrame (rightMode .conj b) .stay
    | 5 => beginFrame (rightMode .disj b) .stay
    | 6 => beginFrame (rightMode .imp b) .stay
    | _ => beginFrame (rightMode .iff b) .stay

def localState (p : TapeMachine.Program) := writerState (n:=51) p.states
def leafExit (p : TapeMachine.Program) (b : Bool) : Sum (Fin (51+p.states)) Bool := .inl (localState p (returned b))

def front (p : TapeMachine.Program) (q : Reg) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    TapeMachine.Action (51+p.states) :=
  if q.val=0 ∧ sym=.token .eq then .move (simState 51 p.start) v .stay .stay
  else liftAction (localState p) (controller q sym v)

def machine (p : TapeMachine.Program) : TapeMachine.Program where
  states := 51+p.states
  start := localState p 0
  transition q sym v :=
    if h : q.val < 51 then front p ⟨q.val,h⟩ sym v
    else branchAction (simState 51) (leafExit p) v
      (p.transition ⟨q.val-51,by have hq := q.isLt; omega⟩ sym v)

theorem front_rule (p : TapeMachine.Program) (q : Reg) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (machine p).transition (localState p q) sym v=front p q sym v := by
  simp only [machine,localState,writerState,dite_eq_left q.isLt]

theorem leaf_rule' (p : TapeMachine.Program) (q : Fin p.states) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (machine p).transition (simState 51 q) sym v=
      branchAction (simState 51) (leafExit p) v (p.transition q sym v) := by
  have far : ¬ (simState 51 q).val < 51 := by change ¬ 51+q.val < 51; omega
  let sub : Fin p.states := ⟨51+q.val-51,by have h := q.isLt; omega⟩
  have eqn : sub=q := Fin.ext (by change 51+q.val-51=q.val; omega)
  simp only [machine,dite_eq_right far]
  change branchAction _ _ v (p.transition sub sym v)=_
  rw [eqn]

def Route (p : TapeMachine.Program) (w : TapeMachine.Word) (cap : Nat)
    (q : Sum (Fin p.states) Bool) (pos x : Nat) (m : Memory)
    (r : Sum (Fin p.states) Bool) (dst y : Nat) (u : Memory) : Prop :=
  ∀ tm pk, x+1 ≤ pk → pk ≤ cap → ∃ t high, y+1 ≤ high ∧ high ≤ cap ∧
    travelRun p w t (atCell q pos x tm pk m)=atCell r dst y (tm+t) high u

abbrev live (p : TapeMachine.Program) (q : Reg) : Sum (Fin (machine p).states) Bool := .inl (localState p q)

theorem follow {p : TapeMachine.Program} {w : TapeMachine.Word} {cap pos mid dst x y z : Nat}
    {m u v : Memory} {q r s : Sum (Fin p.states) Bool}
    (a : Route p w cap q pos x m r mid y u) (b : Route p w cap r mid y u s dst z v) :
    Route p w cap q pos x m s dst z v := by
  intro tm pk home old
  obtain ⟨t,h,lo,hi,one⟩ := a tm pk home old
  obtain ⟨n,h',lo',hi',two⟩ := b (tm+t) h lo hi
  exact ⟨t+n,h',lo',hi',by rw [travel_add,one,two,Nat.add_assoc]⟩

theorem step {p : TapeMachine.Program} {w : TapeMachine.Word} {pos dst x y cap : Nat}
    (q r : Reg) (m u : Memory) (v : Option Bool) (di dw : TapeMachine.Motion)
    (rule : front p q (TapeMachine.scanInput w pos) (m x)=.move (localState p r) v di dw)
    (ip : TapeMachine.shift pos di=dst) (fit : dst ≤ w.length+1)
    (wp : TapeMachine.shift x dw=y) (write : SearchCounter.put m x v=u) (space : y+1 ≤ cap) :
    Route (machine p) w cap (live p q) pos x m (live p r) dst y u := by
  intro tm pk _ old
  refine ⟨1,max pk (y+1),le_max_right _ _,max_le old space,?_⟩
  let start : TapeMachine.Config (machine p).states := atCell (live p q) pos x tm pk m
  have action := (front_rule p q (TapeMachine.scanInput w pos) (m x)).trans rule
  have move : travelRun (machine p) w 1 start =
      TapeMachine.perform w start (.move (localState p r) v di dw) :=
    congrArg (TapeMachine.perform w start) action
  have posEq : min (TapeMachine.shift pos di) (w.length+1) = dst :=
    (congrArg (fun i : Nat => min i (w.length+1)) ip).trans (min_eq_left fit)
  refine move.trans ?_
  change atCell (n:=(machine p).states) (live p r) (min (TapeMachine.shift pos di) (w.length+1))
      (TapeMachine.shift x dw) (tm+1) (max pk (TapeMachine.shift x dw+1)) (SearchCounter.put m x v) =
    atCell (n:=(machine p).states) (live p r) dst y (tm+1) (max pk (y+1)) u
  rw [posEq,wp,write]

theorem push_frame {p : TapeMachine.Program} {w : TapeMachine.Word} {cap pos dst x : Nat}
    (q : Reg) (f : Mode) (m : Memory) (dir : TapeMachine.Motion)
    (rule : front p q (TapeMachine.scanInput w pos) (m x)=
      .move (localState p (midWrite f)) (some (bit f.val 0)) dir .right)
    (ip : TapeMachine.shift pos dir=dst) (fit : dst ≤ w.length+1) (space : x+4 ≤ cap) :
    Route (machine p) w cap (live p q) pos x m (live p 0) dst (x+3) (frame m x f) := by
  let u := SearchCounter.put m x (some (bit f.val 0))
  let v := SearchCounter.put u (x+1) (some (bit f.val 1))
  have a := step (p:=p) (w:=w) (pos:=pos) (x:=x) (y:=x+1) (cap:=cap) q (midWrite f) m u _ dir .right rule ip fit rfl rfl (by omega)
  have b := step (p:=p) (w:=w) (pos:=dst) (x:=x+1) (y:=x+2) (cap:=cap) (midWrite f) (hiWrite f) u v
    (some (bit f.val 1)) .stay .right (by fin_cases f <;> rfl) rfl fit rfl rfl (by omega : x+2+1 ≤ cap)
  have d := step (p:=p) (w:=w) (pos:=dst) (x:=x+2) (y:=x+3) (cap:=cap) (hiWrite f) (0 : Reg) v (frame m x f)
    (some (bit f.val 2)) .stay .right (by fin_cases f <;> rfl) rfl fit rfl rfl (by omega : x+3+1 ≤ cap)
  exact follow a (follow b d)

theorem pop_frame (p : TapeMachine.Program) (w : TapeMachine.Word) (pos cap x : Nat) (m : Memory)
    (f : Mode) (b : Bool) (fit : pos ≤ w.length+1) (blank : ∀ j < 3, m (x+j)=none) (space : x+4 ≤ cap) :
    Route (machine p) w cap (live p (returned b)) pos (x+3) (frame m x f)
      (live p (handle f b)) pos x m := by
  let lo := bit f.val 0
  let mid := bit f.val 1
  let hi := bit f.val 2
  let u := SearchCounter.put m x (some lo)
  let v := SearchCounter.put u (x+1) (some mid)
  let a := SearchCounter.put v (x+2) (some hi)
  have top : a (x+2)=some hi := ite_eq_left rfl
  have middle : v (x+1)=some mid := ite_eq_left rfl
  have bottom : u x=some lo := ite_eq_left rfl
  have blank2 : v (x+2)=none := by
    simpa [v,u,SearchCounter.put,show x+2 ≠ x+1 by omega,show x+2 ≠ x by omega] using blank 2 (by decide)
  have blank1 : u (x+1)=none := by
    simpa [u,SearchCounter.put,show x+1 ≠ x by omega] using blank 1 (by decide)
  have blank0 : m x=none := by simpa using blank 0 (by decide)
  have one := step (p:=p) (w:=w) (pos:=pos) (x:=x+3) (y:=x+2) (cap:=cap) (returned b) (readHi b) a a (a (x+3)) .stay .left
    (by cases b <;> rfl) rfl fit rfl (SearchCounter.put_read _ _) (by omega)
  have two := step (p:=p) (w:=w) (pos:=pos) (x:=x+2) (y:=x+1) (cap:=cap) (readHi b) (readMid b hi)
    a v none .stay .left (by rw [top]; cases b <;> rfl) rfl fit rfl
    (by simpa only [blank2] using overwrite_restore v (x+2) (some hi)) (by omega)
  have three := step (p:=p) (w:=w) (pos:=pos) (x:=x+1) (y:=x) (cap:=cap) (readMid b hi) (readLow b hi mid)
    v u none .stay .left (by rw [middle]; cases b <;> cases h : hi <;> rfl) rfl fit rfl
    (by simpa only [blank1] using overwrite_restore u (x+1) (some mid)) (by omega)
  have four := step (p:=p) (w:=w) (pos:=pos) (x:=x) (y:=x) (cap:=cap) (readLow b hi mid) (handle f b)
    u m none .stay .stay (by rw [bottom]; dsimp only [hi,mid,lo]; fin_cases f <;> cases b <;> rfl) rfl fit rfl
    (by simpa only [blank0] using overwrite_restore m x (some lo)) (by omega)
  exact follow one (follow two (follow three four))

/-- Reachable frame images. The root delimiter is immediately to the left of the first frame. -/
inductive Stack (base : Memory) (root : Nat) : Nat → Memory → Prop where
  | empty : Stack base root root base
  | push {x m} (older : Stack base root x m) (f : Mode) : Stack base root (x+3) (frame m x f)

theorem above {base m : Memory} {root x : Nat} (s : Stack base root x m) :
    root ≤ x ∧ ∀ i, x ≤ i → m i=base i := by
  induction s with
  | empty => exact ⟨le_rfl,fun _ _ => rfl⟩
  | @push x m older f ih =>
    refine ⟨ih.1.trans (by omega),?_⟩
    intro i hi
    simpa [frame,SearchCounter.put,show i ≠ x+2 by omega,show i ≠ x+1 by omega,
      show i ≠ x by omega] using ih.2 i (by omega)

theorem visit_leaf (p : TapeMachine.Program) (w : TapeMachine.Word) (cap pos dst x : Nat)
    (m : Memory) (b : Bool) (seen : TapeMachine.scanInput w pos=.token .eq) (fit : pos ≤ w.length+1)
    (body : Call p w cap x m pos dst b) :
    Route (machine p) w cap (live p 0) pos x m (live p (returned b)) dst x m := by
  intro tm pk room old
  obtain ⟨n,h,lo,hi,run⟩ := body (tm+1) pk room old
  have first : TapeMachine.tick (machine p) w (atCell (live p 0) pos x tm pk m)=
      atCell (.inl (simState 51 p.start)) pos x (tm+1) pk m := by
    change TapeMachine.perform w (atCell (live p 0) pos x tm pk m) ((machine p).transition (localState p 0) (TapeMachine.scanInput w pos) (m x))=_
    rw [front_rule,seen]
    change atCell (.inl (simState 51 p.start)) (min pos (w.length+1)) x (tm+1)
      (max pk (x+1)) (SearchCounter.put m x (m x))=_
    rw [min_eq_left fit,max_eq_left room,SearchCounter.put_read]
  have replay := mapped_run p (machine p) (simState 51) (leafExit p) (leaf_rule' p)
    w n (beginAt p pos x (tm+1) pk m) fit room (congrArg TapeMachine.Config.clock run)
  change travelRun p w n (beginAt p pos x (tm+1) pk m)=_ at run
  rw [run] at replay
  refine ⟨1+n,h,lo,hi,?_⟩
  rw [travel_add,travel_one,first,← Nat.add_assoc tm 1 n]
  exact replay

def finishBit (f : Mode) (b : Bool) : Bool :=
  match f.val with | 0 => false | 1 => true | 2 => b | _ => !b

theorem finish_right (op : Op) (a b : Bool) : finishBit (rightMode op a) b=op.truth a b := by
  cases op <;> cases a <;> cases b <;> rfl

theorem unary_return (p : TapeMachine.Program) (w : TapeMachine.Word) (pos cap x : Nat)
    (m : Memory) (f : Mode) (b : Bool) (small : f.val < 4) (fit : pos ≤ w.length+1) (space : x+1 ≤ cap) :
    Route (machine p) w cap (live p (handle f b)) pos x m (live p (returned (finishBit f b))) pos x m := by
  apply step (p:=p) (w:=w) (v:=m x) (di:=.stay) (dw:=.stay)
  · fin_cases f <;> cases b <;> first | rfl | (exfalso; revert small; decide)
  · rfl
  · exact fit
  · rfl
  · exact SearchCounter.put_read _ _
  · exact space

theorem interpreted {n : Nat} (p : TapeMachine.Program) (env : Env n) (w : TapeMachine.Word)
    (base : Memory) (root ceiling cap : Nat)
    (free : ∀ i, root ≤ i → i < ceiling → base i=none)
    (leaf : ∀ (a b : Term n) (pos x : Nat) (m : Memory), Stack base root x m → x ≤ ceiling →
      Reads w pos (Encoding.encodeFormula (.eq a b)) →
      Call p w cap x m pos (pos+(Encoding.encodeFormula (.eq a b)).length) (decide (a.eval env=b.eval env)))
    (space : ceiling+1 ≤ cap) (t : Tree n) (pos x : Nat) (m : Memory)
    (s : Stack base root x m) (limit : x+3*depth t ≤ ceiling) (read : Reads w pos (tokens t)) :
    Route (machine p) w cap (live p 0) pos x m (live p (returned (value env t))) (pos+(tokens t).length) x m := by
  induction t generalizing pos x m with
  | atom a b =>
    have fit : pos+1 ≤ w.length+1 := read.2.1
    exact visit_leaf p w cap pos _ x m _ read.1 (by omega) (leaf a b pos x m s (by omega) read)
  | neg t ih =>
    change x+3*(depth t+1) ≤ ceiling at limit
    have sz : x+4 ≤ cap := by omega
    have childFit : pos+1 ≤ w.length+1 := read.2.1
    have seen : TapeMachine.scanInput w pos=.token .neg := read.1
    let f : Mode := 3
    have start := push_frame (p:=p) (w:=w) (pos:=pos) (x:=x) (cap:=cap) (0 : Reg) f m .right
      (by rw [seen]; rfl) rfl childFit sz
    have sub := ih (pos+1) (x+3) (frame m x f) (.push s f) (by omega) read.2.2
    let dst := pos+1+(tokens t).length
    have fit : dst ≤ w.length+1 := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ _ childFit read.2.2
    have rootLe := (above s).1
    have clean (j : Nat) (hj : j < 3) : m (x+j)=none :=
      ((above s).2 _ (by omega)).trans (free _ (by omega) (by omega))
    have pop := pop_frame p w dst cap x m f (value env t) fit clean sz
    have done := unary_return p w dst cap x m f (value env t) (by change 3 < 4; decide) fit (by omega)
    have path := follow start (follow sub (follow pop done))
    have atEnd : pos+(tokens (.neg t)).length=dst := by simp only [tokens,List.length_cons,dst]; omega
    rw [atEnd]
    exact path
  | binary op a b ia ib =>
    change x+3*(max (depth a) (depth b)+1) ≤ ceiling at limit
    have da : depth a ≤ max (depth a) (depth b) := le_max_left _ _
    have db : depth b ≤ max (depth a) (depth b) := le_max_right _ _
    have sz : x+4 ≤ cap := by omega
    have childFit : pos+1 ≤ w.length+1 := read.2.1
    have seen : TapeMachine.scanInput w pos=.token op.token := read.1
    obtain ⟨ra,rb⟩ := WordAdder.OperandStage.EqualityReader.SyntaxSkip.split_reads w (tokens a) (tokens b) (pos+1) read.2.2
    let mid := pos+1+(tokens a).length
    let dst := mid+(tokens b).length
    have midFit : mid ≤ w.length+1 := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ _ childFit ra
    have fit : dst ≤ w.length+1 := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ _ midFit rb
    let v := value env a
    let z := value env b
    let f := rightMode op v
    have rootLe := (above s).1
    have clean (j : Nat) (hj : j < 3) : m (x+j)=none :=
      ((above s).2 _ (by omega)).trans (free _ (by omega) (by omega))
    have start := push_frame (p:=p) (w:=w) (pos:=pos) (x:=x) (cap:=cap) (0 : Reg) op.leftMode m .right
      (by rw [seen]; cases op <;> rfl) rfl childFit sz
    have first := ia (pos+1) (x+3) _ (.push s op.leftMode) (by omega) ra
    have pop := pop_frame p w mid cap x m op.leftMode v midFit clean sz
    have swap := push_frame (p:=p) (w:=w) (pos:=mid) (x:=x) (cap:=cap) (handle op.leftMode v) f m .stay
      (by dsimp only [f]; cases op <;> cases v <;> rfl) rfl midFit sz
    have second := ib mid (x+3) _ (.push s f) (by omega) rb
    have last := pop_frame p w dst cap x m f z fit clean sz
    have small : f.val < 4 := by dsimp only [f]; cases op <;> cases v <;> decide
    have done := unary_return p w dst cap x m f z small fit (by omega)
    change Route _ _ _ _ _ _ _ (live p (returned (finishBit (rightMode op v) z))) _ _ _ at done
    rw [finish_right] at done
    have path := follow start (follow first (follow pop (follow swap (follow second (follow last done)))))
    have atEnd : pos+(tokens (.binary op a b)).length=dst := by
      simp only [tokens,List.length_cons,List.length_append,dst,mid]; omega
    rw [atEnd]
    exact path

theorem root_return (p : TapeMachine.Program) (w : TapeMachine.Word) (pos cap g : Nat) (m : Memory)
    (b : Bool) (fit : pos ≤ w.length+1) (gate : m g=none) (space : g+2 ≤ cap) :
    Route (machine p) w cap (live p (returned b)) pos (g+1) m (.inr b) pos (g+1) m := by
  have a := step (p:=p) (w:=w) (pos:=pos) (x:=g+1) (y:=g) (cap:=cap) (returned b) (readHi b)
    m m (m (g+1)) .stay .left (by cases b <;> rfl) rfl fit rfl (SearchCounter.put_read _ _) (by omega)
  have d := step (p:=p) (w:=w) (pos:=pos) (x:=g) (y:=g+1) (cap:=cap) (readHi b) (finished b)
    m m (m g) .stay .right (by rw [gate]; cases b <;> rfl) rfl fit rfl (SearchCounter.put_read _ _) space
  have stop : Route (machine p) w cap (live p (finished b)) pos (g+1) m (.inr b) pos (g+1) m := by
    intro tm pk room old
    refine ⟨1,pk,room,old,?_⟩
    rw [travel_one]
    change TapeMachine.perform w _ ((machine p).transition (localState p (finished b)) _ _)=_
    rw [front_rule]
    cases b <;> rfl
  exact follow a (follow d stop)

/-- The control table is independent of the Boolean depth. The leaf service
is called at the first free stack cell and must return there on the same tape. -/
theorem uniform_boolean {n : Nat} (p : TapeMachine.Program) (env : Env n) (w : TapeMachine.Word)
    (base : Memory) (g cap : Nat) (t : Tree n) (pos : Nat) (read : Reads w pos (tokens t))
    (gate : base g=none) (fit : pos ≤ w.length+1) :
    let root := g+1
    let ceiling := root+3*depth t
    (∀ i, root ≤ i → i < ceiling → base i=none) → ceiling+1 ≤ cap →
    (∀ (a b : Term n) (j x : Nat) (m : Memory), Stack base root x m → x ≤ ceiling →
      Reads w j (Encoding.encodeFormula (.eq a b)) →
      Call p w cap x m j (j+(Encoding.encodeFormula (.eq a b)).length) (decide (a.eval env=b.eval env))) →
    ∀ tm pk, root+1 ≤ pk → pk ≤ cap → ∃ ticks high ans, high ≤ cap ∧
      (ans=true ↔ Original.eval (original t) env) ∧
      travelRun (machine p) w ticks (beginAt (machine p) pos root tm pk base)=
        atCell (.inr ans) (pos+(tokens t).length) root (tm+ticks) high base := by
  dsimp only
  intro free space leaf tm pk room old
  have sub := interpreted p env w base (g+1) (g+1+3*depth t) cap free leaf space t pos (g+1) base .empty le_rfl read
  have endFit := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ _ fit read
  have stop := root_return p w _ cap g base (value env t) endFit gate (by omega)
  obtain ⟨ticks,high,_,upper,run⟩ := follow sub stop tm pk room old
  exact ⟨ticks,high,value env t,upper,value_correct env t,run⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack
