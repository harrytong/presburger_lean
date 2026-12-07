module

public import PresburgerSearchAtomicEquality

/-! Boolean control for prefix formulas under a supplied nesting bound. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl

inductive Op where
  | conj | disj | imp | iff
  deriving DecidableEq, Repr

def Op.token : Op → Encoding.Token
  | .conj => .conj | .disj => .disj | .imp => .imp | .iff => .iff

def Op.apply (op : Op) {n : Nat} (a b : Original.Syntax n) : Original.Syntax n :=
  match op with
  | .conj => .conj a b | .disj => .disj a b | .imp => .imp a b | .iff => .iff a b

def Op.truth (op : Op) (a b : Bool) : Bool :=
  match op with
  | .conj => a && b | .disj => a || b | .imp => !a || b | .iff => a == b

abbrev Mode := Fin 8

def Op.leftMode : Op → Mode
  | .conj => 4 | .disj => 5 | .imp => 6 | .iff => 7

/-- Modes 0 through 3 return false, true, the operand, or its negation. -/
def rightMode (op : Op) (a : Bool) : Mode :=
  match op with
  | .conj => if a then 2 else 0
  | .disj => if a then 1 else 2
  | .imp => if a then 2 else 1
  | .iff => if a then 2 else 3

abbrev States (leaf child : TapeMachine.Program) := Fin (1+leaf.states+8*child.states)

def entry (leaf child : TapeMachine.Program) : States leaf child := ⟨0,by omega⟩

def leafState (leaf child : TapeMachine.Program) (q : Fin leaf.states) : States leaf child :=
  ⟨1+q.val,by have h := q.isLt; omega⟩

def childState (leaf child : TapeMachine.Program) (mode : Mode) (q : Fin child.states) : States leaf child :=
  ⟨1+leaf.states+8*q.val+mode.val,by have h := q.isLt; have k := mode.isLt; omega⟩

def resumeAt (leaf child : TapeMachine.Program) (mode : Mode) (b : Bool) : Sum (States leaf child) Bool :=
  match mode.val with
  | 0 => .inr false
  | 1 => .inr true
  | 2 => .inr b
  | 3 => .inr (!b)
  | 4 => .inl (childState leaf child (rightMode .conj b) child.start)
  | 5 => .inl (childState leaf child (rightMode .disj b) child.start)
  | 6 => .inl (childState leaf child (rightMode .imp b) child.start)
  | _ => .inl (childState leaf child (rightMode .iff b) child.start)

theorem resume_left (leaf child : TapeMachine.Program) (op : Op) (a : Bool) :
    resumeAt leaf child op.leftMode a=.inl (childState leaf child (rightMode op a) child.start) := by
  cases op <;> rfl

theorem resume_right (leaf child : TapeMachine.Program) (op : Op) (a b : Bool) :
    resumeAt leaf child (rightMode op a) b=.inr (op.truth a b) := by
  cases op <;> cases a <;> cases b <;> rfl

def dispatch (leaf child : TapeMachine.Program) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    TapeMachine.Action (1+leaf.states+8*child.states) :=
  let call := fun m => TapeMachine.Action.move (childState leaf child m child.start) v .right .stay
  match sym with
  | .token .eq => .move (leafState leaf child leaf.start) v .stay .stay
  | .token .neg => call 3
  | .token .conj => call 4 | .token .disj => call 5 | .token .imp => call 6 | .token .iff => call 7
  | _ => .halt false

def layer (leaf child : TapeMachine.Program) : TapeMachine.Program where
  states := 1+leaf.states+8*child.states
  start := entry leaf child
  transition q sym v :=
    if zero : q.val=0 then dispatch leaf child sym v
    else if inLeaf : q.val < 1+leaf.states then
      branchAction (leafState leaf child) Sum.inr v (leaf.transition ⟨q.val-1,by omega⟩ sym v)
    else
      let offset := q.val-(1+leaf.states)
      let mode : Mode := ⟨offset%8,by omega⟩
      let sub : Fin child.states := ⟨offset/8,by have bound := q.isLt; dsimp [offset]; omega⟩
      branchAction (childState leaf child mode) (resumeAt leaf child mode) v (child.transition sub sym v)

theorem leaf_rule (leaf child : TapeMachine.Program) (q : Fin leaf.states) (sym : TapeMachine.InputSymbol)
    (v : Option Bool) : (layer leaf child).transition (leafState leaf child q) sym v=
      branchAction (leafState leaf child) Sum.inr v (leaf.transition q sym v) := by
  have h := q.isLt
  have nz : (leafState leaf child q).val ≠ 0 := by change 1+q.val ≠ 0; omega
  have inside : (leafState leaf child q).val < 1+leaf.states := by change 1+q.val < _; omega
  let sub : Fin leaf.states := ⟨1+q.val-1,by omega⟩
  have eqn : sub=q := Fin.ext (by change 1+q.val-1=q.val; omega)
  simp only [layer,dite_eq_right nz,dite_eq_left inside]
  change branchAction (leafState leaf child) Sum.inr v (leaf.transition sub sym v)=_
  rw [eqn]

theorem child_rule (leaf child : TapeMachine.Program) (m : Mode) (q : Fin child.states)
    (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (layer leaf child).transition (childState leaf child m q) sym v=
      branchAction (childState leaf child m) (resumeAt leaf child m) v (child.transition q sym v) := by
  let addr := 1+leaf.states+8*q.val+m.val
  let off := addr-(1+leaf.states)
  have nz : (childState leaf child m q).val ≠ 0 := by change addr ≠ 0; dsimp [addr]; omega
  have beyond : ¬ (childState leaf child m q).val < 1+leaf.states := by change ¬ addr < _; dsimp [addr]; omega
  let decoded : Mode := ⟨off%8,by omega⟩
  let sub : Fin child.states := ⟨off/8,by have h := q.isLt; have h' := m.isLt; dsimp [off,addr]; omega⟩
  have dm : decoded=m := Fin.ext (by change off%8=m.val; have h := m.isLt; dsimp [off,addr]; omega)
  have dq : sub=q := Fin.ext (by change off/8=q.val; have h := m.isLt; dsimp [off,addr]; omega)
  simp only [layer,dite_eq_right nz,dite_eq_right beyond]
  change branchAction (childState leaf child decoded) (resumeAt leaf child decoded) v (child.transition sub sym v)=_
  rw [dm,dq]

/-- This path preserves the work head and all tape cells at service boundaries. -/
def Path (p : TapeMachine.Program) (w : TapeMachine.Word) (cap c : Nat) (m : Memory)
    (q : Sum (Fin p.states) Bool) (pos : Nat) (r : Sum (Fin p.states) Bool) (dst : Nat) : Prop :=
  ∀ tm pk, c+1 ≤ pk → pk ≤ cap → ∃ t high, c+1 ≤ high ∧ high ≤ cap ∧
    travelRun p w t (atCell q pos c tm pk m)=atCell r dst c (tm+t) high m

abbrev Call (p : TapeMachine.Program) (w : TapeMachine.Word) (cap c : Nat) (m : Memory)
    (pos dst : Nat) (ans : Bool) := Path p w cap c m (.inl p.start) pos (.inr ans) dst

theorem chain {p : TapeMachine.Program} {w : TapeMachine.Word} {cap c pos mid dst : Nat} {m : Memory}
    {q r s : Sum (Fin p.states) Bool} (first : Path p w cap c m q pos r mid)
    (second : Path p w cap c m r mid s dst) : Path p w cap c m q pos s dst := by
  intro tm pk room old
  obtain ⟨a,h,lo,hi,one⟩ := first tm pk room old
  obtain ⟨b,z,last,bound,two⟩ := second (tm+a) h lo hi
  exact ⟨a+b,z,last,bound,by rw [travel_add,one,two,Nat.add_assoc]⟩

theorem embed {p host : TapeMachine.Program} {w : TapeMachine.Word} {cap c pos dst : Nat}
    {m : Memory} {ans : Bool} (bank : Fin p.states → Fin host.states)
    (exit : Bool → Sum (Fin host.states) Bool)
    (rule : ∀ q sym v, host.transition (bank q) sym v=branchAction bank exit v (p.transition q sym v))
    (fit : pos ≤ w.length+1) (body : Call p w cap c m pos dst ans) :
    Path host w cap c m (.inl (bank p.start)) pos (exit ans) dst := by
  intro tm pk room old
  obtain ⟨t,h,lo,hi,run⟩ := body tm pk room old
  have lifted := mapped_run p host bank exit rule w t (beginAt p pos c tm pk m) fit room
    (congrArg TapeMachine.Config.clock run)
  change travelRun p w t (beginAt p pos c tm pk m)=_ at run
  rw [run] at lifted
  exact ⟨t,h,lo,hi,lifted⟩

theorem enter {leaf child : TapeMachine.Program} {w : TapeMachine.Word} {cap c pos dst : Nat}
    {tok : Encoding.Token} (m : Memory) (q : States leaf child) (dir : TapeMachine.Motion)
    (seen : TapeMachine.scanInput w pos=.token tok) (edge : TapeMachine.shift pos dir=dst)
    (fit : dst ≤ w.length+1) (rule : dispatch leaf child (.token tok) (m c)=.move q (m c) dir .stay) :
    Path (layer leaf child) w cap c m (.inl (entry leaf child)) pos (.inl q) dst := by
  intro tm pk room old
  refine ⟨1,pk,room,old,?_⟩
  let start : TapeMachine.Config (layer leaf child).states :=
    atCell (.inl (entry leaf child)) pos c tm pk m
  have action := (congrArg (fun sym => dispatch leaf child sym (m c)) seen).trans rule
  have step : travelRun (layer leaf child) w 1 start =
      TapeMachine.perform w start (.move q (m c) dir .stay) :=
    congrArg (TapeMachine.perform w start) action
  have posEq : min (TapeMachine.shift pos dir) (w.length+1) = dst :=
    (congrArg (fun i : Nat => min i (w.length+1)) edge).trans (min_eq_left fit)
  refine step.trans ?_
  change atCell (n:=(layer leaf child).states) (.inl q)
    (min (TapeMachine.shift pos dir) (w.length+1)) c (tm+1) (max pk (c+1))
    (SearchCounter.put m c (m c)) = atCell (n:=(layer leaf child).states) (.inl q) dst c (tm+1) pk m
  rw [posEq,max_eq_left room,SearchCounter.put_read m c]

theorem leaf_call {leaf child : TapeMachine.Program} {w : TapeMachine.Word} {cap c pos dst : Nat}
    {m : Memory} {b : Bool} (seen : TapeMachine.scanInput w pos=.token .eq) (fit : pos ≤ w.length+1)
    (body : Call leaf w cap c m pos dst b) : Call (layer leaf child) w cap c m pos dst b :=
  chain (enter (leaf:=leaf) (child:=child) (cap:=cap) (c:=c) m (leafState leaf child leaf.start) .stay seen rfl fit rfl)
    (embed (host:=layer leaf child) (leafState leaf child) Sum.inr (leaf_rule leaf child) fit body)

theorem neg_call {leaf child : TapeMachine.Program} {w : TapeMachine.Word} {cap c pos dst : Nat}
    {m : Memory} {b : Bool} (seen : TapeMachine.scanInput w pos=.token .neg) (fit : pos+1 ≤ w.length+1)
    (body : Call child w cap c m (pos+1) dst b) : Call (layer leaf child) w cap c m pos dst (!b) :=
  chain (enter (leaf:=leaf) (child:=child) (cap:=cap) (c:=c) m (childState leaf child 3 child.start) .right seen rfl fit rfl)
    (embed (host:=layer leaf child) (childState leaf child 3) (resumeAt leaf child 3) (child_rule leaf child 3) fit body)

theorem binary_call {leaf child : TapeMachine.Program} {w : TapeMachine.Word} {cap c pos mid dst : Nat}
    {m : Memory} {a b : Bool} (op : Op) (seen : TapeMachine.scanInput w pos=.token op.token)
    (fit : pos+1 ≤ w.length+1) (midFit : mid ≤ w.length+1)
    (lhs : Call child w cap c m (pos+1) mid a) (rhs : Call child w cap c m mid dst b) :
    Call (layer leaf child) w cap c m pos dst (op.truth a b) := by
  have start := enter (leaf:=leaf) (child:=child) (cap:=cap) (c:=c) m
    (childState leaf child op.leftMode child.start) .right seen rfl fit (by cases op <;> rfl)
  have first := embed (host:=layer leaf child) (childState leaf child op.leftMode) (resumeAt leaf child op.leftMode)
    (child_rule leaf child op.leftMode) fit lhs
  have second := embed (host:=layer leaf child) (childState leaf child (rightMode op a))
    (resumeAt leaf child (rightMode op a)) (child_rule leaf child (rightMode op a)) midFit rhs
  rw [resume_left] at first
  rw [resume_right] at second
  exact chain start (chain first second)

inductive Tree (n : Nat) where
  | atom (a b : Term n)
  | neg (p : Tree n)
  | binary (op : Op) (p q : Tree n)

def original {n : Nat} : Tree n → Original.Syntax n
  | .atom a b => .eq a b
  | .neg p => .neg (original p)
  | .binary op p q => op.apply (original p) (original q)

/-- Every original formula with zero quantifiers is covered by the controller grammar. -/
theorem covers_quantifier_free {n : Nat} (f : Original.Syntax n) :
    Yasuhara.OriginalRoute.syntaxQuantifiers f=0 → ∃ p : Tree n, original p=f := by
  induction f with
  | eq a b => intro _; exact ⟨.atom a b,rfl⟩
  | neg f ih =>
    intro free
    obtain ⟨p,hp⟩ := ih free
    exact ⟨.neg p,congrArg Original.Syntax.neg hp⟩
  | conj f g hf hg =>
    intro free
    change Yasuhara.OriginalRoute.syntaxQuantifiers f+Yasuhara.OriginalRoute.syntaxQuantifiers g=0 at free
    obtain ⟨p,hp⟩ := hf (by omega)
    obtain ⟨q,hq⟩ := hg (by omega)
    exact ⟨.binary .conj p q,by change Original.Syntax.conj (original p) (original q)=_; rw [hp,hq]⟩
  | disj f g hf hg =>
    intro free
    change Yasuhara.OriginalRoute.syntaxQuantifiers f+Yasuhara.OriginalRoute.syntaxQuantifiers g=0 at free
    obtain ⟨p,hp⟩ := hf (by omega)
    obtain ⟨q,hq⟩ := hg (by omega)
    exact ⟨.binary .disj p q,by change Original.Syntax.disj (original p) (original q)=_; rw [hp,hq]⟩
  | imp f g hf hg =>
    intro free
    change Yasuhara.OriginalRoute.syntaxQuantifiers f+Yasuhara.OriginalRoute.syntaxQuantifiers g=0 at free
    obtain ⟨p,hp⟩ := hf (by omega)
    obtain ⟨q,hq⟩ := hg (by omega)
    exact ⟨.binary .imp p q,by change Original.Syntax.imp (original p) (original q)=_; rw [hp,hq]⟩
  | iff f g hf hg =>
    intro free
    change Yasuhara.OriginalRoute.syntaxQuantifiers f+Yasuhara.OriginalRoute.syntaxQuantifiers g=0 at free
    obtain ⟨p,hp⟩ := hf (by omega)
    obtain ⟨q,hq⟩ := hg (by omega)
    exact ⟨.binary .iff p q,by change Original.Syntax.iff (original p) (original q)=_; rw [hp,hq]⟩
  | ex f _ | all f _ =>
    intro free
    change 1+Yasuhara.OriginalRoute.syntaxQuantifiers f=0 at free
    omega

def tokens {n : Nat} : Tree n → TapeMachine.Word
  | .atom a b => Encoding.encodeFormula (.eq a b)
  | .neg p => .neg :: tokens p
  | .binary op p q => op.token :: (tokens p ++ tokens q)

theorem original_tokens {n : Nat} (p : Tree n) : Encoding.encodeFormula (original p)=tokens p := by
  induction p with
  | atom => rfl
  | neg p ih => exact congrArg (List.cons Encoding.Token.neg) ih
  | binary op p q hp hq => cases op <;> simp only [original,Op.apply,Encoding.encodeFormula,tokens,Op.token,hp,hq]

def value {n : Nat} (env : Env n) : Tree n → Bool
  | .atom a b => decide (a.eval env=b.eval env)
  | .neg p => !(value env p)
  | .binary op p q => op.truth (value env p) (value env q)

theorem value_correct {n : Nat} (env : Env n) (p : Tree n) : value env p=true ↔ Original.eval (original p) env := by
  induction p with
  | atom => simp [value,original,Original.eval]
  | neg p ih =>
    cases e : value env p <;> simp [value,original,Original.eval,e] at ih ⊢ <;> tauto
  | binary op p q hp hq =>
    cases e : value env p <;> cases f : value env q <;> cases op <;>
      simp [value,original,Original.eval,Op.apply,Op.truth,e,f] at hp hq ⊢ <;> tauto

def depth {n : Nat} : Tree n → Nat
  | .atom _ _ => 0
  | .neg p => depth p+1
  | .binary _ p q => max (depth p) (depth q)+1

def largest {n : Nat} (measure : Term n → Nat) : Tree n → Nat
  | .atom a b => max (measure a) (measure b)
  | .neg p => largest measure p
  | .binary _ p q => max (largest measure p) (largest measure q)

def bounded (leaf : TapeMachine.Program) : Nat → TapeMachine.Program
  | 0 => leaf
  | d+1 => layer leaf (bounded leaf d)

theorem state_recurrence (leaf : TapeMachine.Program) (d : Nat) :
    (bounded leaf (d+1)).states=1+leaf.states+8*(bounded leaf d).states := rfl

/-- The controller is uniform over all inputs within the selected depth bound. -/
theorem traverse {n : Nat} (leaf : TapeMachine.Program) (env : Env n)
    (w : TapeMachine.Word) (cap c L H : Nat) (m : Memory)
    (leafCall : ∀ (a b : Term n) (pos : Nat),
      max (Encoding.encodeTerm a).length (Encoding.encodeTerm b).length ≤ L → max (rise a) (rise b) ≤ H →
      Reads w pos (Encoding.encodeFormula (.eq a b)) →
      Call leaf w cap c m pos (pos+(Encoding.encodeFormula (.eq a b)).length) (decide (a.eval env=b.eval env)))
    (d : Nat) (p : Tree n) (pos : Nat) (limit : depth p ≤ d)
    (size : largest (fun t => (Encoding.encodeTerm t).length) p ≤ L) (height : largest rise p ≤ H)
    (read : Reads w pos (tokens p)) :
    Call (bounded leaf d) w cap c m pos (pos+(tokens p).length) (value env p) := by
  induction d generalizing p pos with
  | zero =>
    cases p with
    | atom a b => exact leafCall a b pos size height read
    | neg p => change depth p+1 ≤ 0 at limit; omega
    | binary op p q => change max (depth p) (depth q)+1 ≤ 0 at limit; omega
  | succ d ih =>
    cases p with
    | atom a b =>
      have seen : TapeMachine.scanInput w pos=.token .eq := read.1
      have fit : pos+1 ≤ w.length+1 := read.2.1
      exact leaf_call seen (by omega) (leafCall a b pos size height read)
    | neg p =>
      have sub := ih p (pos+1) (by change depth p+1 ≤ d+1 at limit; omega) size height read.2.2
      have combined := neg_call (leaf:=leaf) read.1 read.2.1 sub
      have endPos : pos+(tokens (.neg p)).length = pos+1+(tokens p).length := by
        change pos+((tokens p).length+1) = _
        omega
      rw [endPos]
      exact combined
    | binary op p q =>
      change max (depth p) (depth q)+1 ≤ d+1 at limit
      obtain ⟨lp,lq⟩ := max_le_iff.mp (Nat.le_of_succ_le_succ limit)
      change max (largest (fun t => (Encoding.encodeTerm t).length) p) (largest (fun t => (Encoding.encodeTerm t).length) q) ≤ L at size
      change max (largest rise p) (largest rise q) ≤ H at height
      obtain ⟨sp,sq⟩ := max_le_iff.mp size
      obtain ⟨hp,hq⟩ := max_le_iff.mp height
      have fit : pos+1 ≤ w.length+1 := read.2.1
      obtain ⟨rp,rq⟩ := WordAdder.OperandStage.EqualityReader.SyntaxSkip.split_reads w (tokens p) (tokens q) (pos+1) read.2.2
      have left := ih p (pos+1) lp sp hp rp
      have right := ih q (pos+1+(tokens p).length) lq sq hq rq
      have midFit := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ _ fit rp
      have combined := binary_call (leaf:=leaf) op read.1 fit midFit left right
      have endPos : pos+(tokens (.binary op p q)).length =
          pos+1+(tokens p).length+(tokens q).length := by
        change pos+((tokens p ++ tokens q).length+1) = _
        rw [List.length_append]
        omega
      rw [endPos]
      exact combined

theorem evaluate_boolean {base : Memory} {g : Nat} {vs : List (List Bool)} (lay : Bindings base g vs)
    (w : TapeMachine.Word) (p : Tree vs.length) (d pos bits L tm pk : Nat) (limit : depth p ≤ d)
    (vars : ∀ i : Fin vs.length, (bitsAt vs i.val).length ≤ bits)
    (size : largest (fun t => (Encoding.encodeTerm t).length) p ≤ L)
    (read : Reads w pos (Encoding.encodeFormula (original p))) :
    let c := nearGuard g vs
    let k := bits+L+1
    let P := marker 3 c k
    let H := largest rise p
    SearchCounter.Field base (c+1) (List.replicate k false) →
    (∀ i, c+1+k < i → i ≤ P+H+1 → base i=none) → c+1 ≤ pk →
    ∃ ticks high ans, (ans=true ↔ Original.eval (original p) (envOf vs)) ∧
      high ≤ max pk (P+H+2) ∧
      travelRun (bounded atomMachine d) w ticks (beginAt (bounded atomMachine d) pos c tm pk base)=
        atCell (.inr ans) (pos+(Encoding.encodeFormula (original p)).length) c (tm+ticks) high base := by
  dsimp only
  intro zero free room
  let c := nearGuard g vs
  let k := bits+L+1
  let P := marker 3 c k
  let H := largest rise p
  let cap := max pk (P+H+2)
  have space : P+H+2 ≤ cap := le_max_right _ _
  change ∀ i, c+1+k < i → i ≤ P+H+1 → base i=none at free
  rw [original_tokens] at read ⊢
  have body (a b : Term vs.length) (start : Nat)
      (sz : max (Encoding.encodeTerm a).length (Encoding.encodeTerm b).length ≤ L)
      (ht : max (rise a) (rise b) ≤ H) (rr : Reads w start (Encoding.encodeFormula (.eq a b))) :
      Call atomMachine w cap c base start (start+(Encoding.encodeFormula (.eq a b)).length)
        (decide (a.eval (envOf vs)=b.eval (envOf vs))) := by
    intro clock peak home small
    obtain ⟨t,z,ans,ok,bound,run⟩ := length_bounded_atom lay w a b start bits L clock peak rr vars
      (max_le_iff.mp sz).1 (max_le_iff.mp sz).2 zero (fun i lo hi =>
        free i lo (by change i ≤ P+max (rise a) (rise b)+1 at hi; omega)) home
    have flag : ans=decide (a.eval (envOf vs)=b.eval (envOf vs)) := by
      change (ans=true ↔ a.eval (envOf vs)=b.eval (envOf vs)) at ok
      cases ans <;> simp_all
    have valid := run_room atomMachine w t (beginAt atomMachine start c clock peak base) home
    rw [run] at valid
    have bound' : z ≤ max peak (P+max (rise a) (rise b)+2) := bound
    rw [flag] at run
    exact ⟨t,z,valid,bound'.trans (max_le small (by omega)),run⟩
  obtain ⟨t,z,_,hi,run⟩ := traverse atomMachine (envOf vs) w cap c L H base body d p pos limit size le_rfl read
    tm pk room (le_max_left _ _)
  exact ⟨t,z,value (envOf vs) p,value_correct (envOf vs) p,hi,run⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl
