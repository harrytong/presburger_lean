module

public import PresburgerSearchOperand

/-! Physical evaluation of maximal chains of successors over a zero or indexed variable. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor

abbrev Control := Fin 42

def loadState (q : Fin load.states) : Control := ⟨4+q.val, by
  have h : q.val < 32 := q.isLt
  omega⟩

def zeroState (q : Fin walker.states) : Control := ⟨36+q.val, by
  have h : q.val < 2 := q.isLt
  omega⟩

def incState (q : Fin 4) : Control := ⟨38+q.val, by have h := q.isLt; omega⟩

def leafExit (_ : Bool) : Sum Control Bool := .inl (1 : Control)
def incExit (b : Bool) : Sum Control Bool := if b then .inl (2 : Control) else .inr false

/-- Forward scan, leaf return, backward scan, and successful stop use states 0 to 3. -/
def evaluator : TapeMachine.Program where
  states := 42
  start := 0
  transition q sym v :=
    if h : q.val < 4 then
      match q.val with
      | 0 => match sym with
        | .token .succ => .move 0 v .right .stay
        | .token .var => .move (loadState load.start) v .stay .stay
        | .token .zero => .move (zeroState walker.start) v .stay .stay
        | _ => .halt false
      | 1 => .move 2 v .left .stay
      | 2 => if sym = .token .succ then .move (incState 0) v .left .stay
             else .move 3 v .right .stay
      | _ => .halt true
    else if hl : q.val < 36 then
      let r : Fin load.states := ⟨q.val-4, by change q.val-4 < 32; omega⟩
      branchAction loadState leafExit v (load.transition r sym v)
    else if hz : q.val < 38 then
      let r : Fin walker.states := ⟨q.val-36, by change q.val-36 < 2; omega⟩
      branchAction zeroState leafExit v (walker.transition r sym v)
    else
      let r : Fin 4 := ⟨q.val-38, by have hb := q.isLt; omega⟩
      branchAction incState incExit v (SearchCounter.code r v)

theorem load_rule (q : Fin load.states) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    evaluator.transition (loadState q) sym v = branchAction loadState leafExit v (load.transition q sym v) := by
  change Fin 32 at q
  fin_cases q <;> rfl

theorem zero_rule (q : Fin walker.states) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    evaluator.transition (zeroState q) sym v = branchAction zeroState leafExit v (walker.transition q sym v) := by
  change Fin 2 at q
  fin_cases q <;> rfl

theorem inc_rule (q : Fin 4) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    evaluator.transition (incState q) sym v =
      branchAction incState incExit v (SearchCounter.machine.transition q sym v) := by
  change Fin 4 at q
  fin_cases q <;> rfl

/-- One control tick which moves only the source head. -/
theorem source_step (w : TapeMachine.Word) (q r : Control) (p p' x tm pk : Nat) (m : Memory)
    (dir : TapeMachine.Motion) (edge : TapeMachine.shift p dir=p')
    (fit : p' ≤ w.length+1) (room : x+1 ≤ pk)
    (rule : evaluator.transition q (TapeMachine.scanInput w p) (m x)=.move r (m x) dir .stay) :
    travelRun evaluator w 1 (atCell (.inl q) p x tm pk m) =
      atCell (.inl r) p' x (tm+1) pk m := by
  change TapeMachine.perform w (atCell (.inl q) p x tm pk m)
    (evaluator.transition q (TapeMachine.scanInput w p) (m x)) = _
  rw [rule]
  change atCell (.inl r) (min (TapeMachine.shift p dir) (w.length+1)) x
    (tm+1) (max pk (x+1)) (fun k => if k=x then m x else m k) = _
  rw [edge,min_eq_left fit,max_eq_left room,keep_cell]

/-- Description of the tokens between a preceding source position and the leaf. -/
def Prefix (w : TapeMachine.Word) (p n : Nat) : Prop :=
  ∀ j < n, TapeMachine.scanInput w (p+1+j) = .token .succ

theorem scan_prefix (w : TapeMachine.Word) (p n g tm pk : Nat) (m : Memory)
    (seen : Prefix w p n) (fit : p+1+n ≤ w.length+1) (room : g+1 ≤ pk) :
    travelRun evaluator w n (beginAt evaluator (p+1) g tm pk m) =
      atCell (.inl (0 : Control)) (p+1+n) g (tm+n) pk m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [travel_add evaluator w n 1,ih (fun j hj => seen j (by omega)) (by omega)]
    exact source_step w 0 0 (p+1+n) _ g (tm+n) pk m .right rfl fit room
      (by rw [seen n (by omega)]; rfl)

theorem counter_pass (w : TapeMachine.Word) (p c tm pk : Nat) (m : Memory) (bs : List Bool)
    (fit : p ≤ w.length+1) (room : c+1 ≤ pk) (blank : m c=none)
    (field : SearchCounter.Field m (c+1) bs) (yes : SearchCounter.more bs=true) :
    let t := 2*SearchCounter.trailing bs+3
    let high := max pk (c+SearchCounter.trailing bs+2)
    ∃ u, travelRun evaluator w t (atCell (.inl (incState 0)) p c tm pk m) =
      atCell (.inl (2 : Control)) p c (tm+t) high u ∧
      SearchCounter.Field u (c+1) (SearchCounter.successor bs) ∧ Outside u m c bs.length := by
  obtain ⟨u,run,out,ext⟩ := SearchCounter.counter_cycle w bs m c p tm pk fit blank field
  rw [← counter_agrees] at run
  have h := mapped_run SearchCounter.machine evaluator incState incExit inc_rule w _
    (beginAt SearchCounter.machine p c tm pk m) fit room (congrArg TapeMachine.Config.clock run)
  change travelRun evaluator w _ _ = mapped incState incExit
    (travelRun SearchCounter.machine w _ (SearchCounter.frame (.inl SearchCounter.machine.start) p c tm pk m)) at h
  rw [run,yes] at h
  exact ⟨u,h,out,ext⟩

/-- Unwind exactly the maximal prefix. Each successful carry returns to state two. -/
theorem unwind (w : TapeMachine.Word) (p c cap n : Nat)
    (stop : TapeMachine.scanInput w p ≠ .token .succ) (seen : Prefix w p n)
    (fit : p+1+n ≤ w.length+1) (bs : List Bool) (m : Memory) (tm pk : Nat)
    (blank : m c=none) (field : SearchCounter.Field m (c+1) bs)
    (room : c+1 ≤ pk) (old : pk ≤ cap) (space : c+bs.length+2 ≤ cap)
    (fits : SearchCounter.number bs+n < 2^bs.length) :
    ∃ t high u, ∃ out : List Bool, high ≤ cap ∧ Outside u m c bs.length ∧
      out.length=bs.length ∧ SearchCounter.number out=SearchCounter.number bs+n ∧
      SearchCounter.Field u (c+1) out ∧
      travelRun evaluator w t (atCell (.inl (2 : Control)) (p+n) c tm pk m) =
        atCell (.inr true) (p+1) c (tm+t) high u := by
  induction n generalizing bs m tm pk with
  | zero =>
    have tick := source_step w 2 3 p (p+1) c tm pk m .right rfl fit room
      (by
        change (if TapeMachine.scanInput w p = .token .succ then
          TapeMachine.Action.move (incState 0) (m c) .left .stay else .move 3 (m c) .right .stay) =
            TapeMachine.Action.move (3 : Control) (m c) .right .stay
        exact ite_eq_right stop)
    refine ⟨2,pk,m,bs,old,fun _ _ => rfl,rfl,rfl,field,?_⟩
    exact congrArg (TapeMachine.tick evaluator w) tick
  | succ n ih =>
    have token : TapeMachine.scanInput w (p+(n+1)) = .token .succ := by
      rw [show p+(n+1)=p+1+n by omega]
      exact seen n (by omega)
    have step := source_step w 2 (incState 0) (p+(n+1)) (p+n) c tm pk m .left
      (by simp only [TapeMachine.shift]; omega) (by omega) room
      (by rw [token]; rfl)
    have yes : SearchCounter.more bs=true := (SearchCounter.more_iff bs).2 (by omega)
    let cost := 2*SearchCounter.trailing bs+3
    let high := max pk (c+SearchCounter.trailing bs+2)
    obtain ⟨v,add,field',ext⟩ := counter_pass w (p+n) c (tm+1) pk m bs (by omega) room blank field yes
    have len := SearchCounter.successor_length bs
    have val := (SearchCounter.increment_value bs).1 yes
    have highBound : high ≤ cap := max_le old (by have le := SearchCounter.trailing_le bs; omega)
    obtain ⟨t,z,u,out,small,fixed,size,num,doneField,run⟩ :=
      ih (fun j hj => seen j (by omega)) (by omega) (SearchCounter.successor bs) v (tm+1+cost) high
        ((ext c (Or.inl (by omega))).trans blank) field' (room.trans (le_max_left _ _))
        highBound (by simpa only [len] using space) (by rw [len,val]; omega)
    refine ⟨1+cost+t,z,u,out,small,?_,size.trans len,by omega,doneField,?_⟩
    · intro i hi
      exact (fixed i (by simpa only [len] using hi)).trans (ext i hi)
    · let start := atCell (.inl (2 : Control)) (p+(n+1)) c tm pk m
      have counted := (travel_add evaluator w 1 cost start).trans
        ((congrArg (travelRun evaluator w cost) step).trans add)
      have path := (travel_add evaluator w (1+cost) t start).trans
        ((congrArg (travelRun evaluator w t) counted).trans run)
      exact path.trans (congrArg (fun clock => atCell (n:=evaluator.states) (.inr true) (p+1) c clock z u)
        (show (tm+1+cost)+t = tm+(1+cost+t) by omega))

/-- Contract of the front-end branch at the first non-successor token. -/
def LeafResult (w : TapeMachine.Word) (pos g c h value : Nat) (m : Memory) : Prop :=
  ∀ tm pk, g+1 ≤ pk → ∃ t high u, ∃ bs : List Bool,
    c+1 ≤ high ∧ high ≤ max pk (c+h+2) ∧ Outside u m c h ∧
    bs.length=h ∧ SearchCounter.number bs=value ∧ SearchCounter.Field u (c+1) bs ∧
    travelRun evaluator w t (atCell (.inl (0 : Control)) pos g tm pk m) =
      atCell (.inl (1 : Control)) pos c (tm+t) high u

theorem leaf_handoff (part : TapeMachine.Program) (live : Fin part.states → Control)
    (rule : ∀ q sym v, evaluator.transition (live q) sym v =
      branchAction live leafExit v (part.transition q sym v))
    (w : TapeMachine.Word) (pos g c tm pk t high : Nat) (m u : Memory)
    (fit : pos ≤ w.length+1) (room : g+1 ≤ pk)
    (select : evaluator.transition (0 : Control) (TapeMachine.scanInput w pos) (m g) =
      .move (live part.start) (m g) .stay .stay)
    (run : travelRun part w t (beginAt part pos g (tm+1) pk m) =
      atCell (.inr true) pos c (tm+1+t) high u) :
    travelRun evaluator w (1+t) (atCell (.inl (0 : Control)) pos g tm pk m) =
      atCell (.inl (1 : Control)) pos c (tm+(1+t)) high u := by
  have enter := source_step w 0 (live part.start) pos pos g tm pk m .stay rfl fit room select
  have embedded := mapped_run part evaluator live leafExit rule w t (beginAt part pos g (tm+1) pk m)
    fit room (congrArg TapeMachine.Config.clock run)
  rw [run] at embedded
  rw [travel_add evaluator w 1 t,enter,← Nat.add_assoc]
  exact embedded

theorem zero_leaf {m : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs)
    (w : TapeMachine.Word) (pos h : Nat) (token : TapeMachine.scanInput w pos = .token .zero)
    (fit : pos ≤ w.length+1) :
    let c := g+1+(bitsAt vs 0).length
    SearchCounter.Field m (c+1) (List.replicate h false) → LeafResult w pos g c h 0 m := by
  let bs := bitsAt vs 0
  let c := g+1+bs.length
  dsimp only
  intro zeros tm pk room
  have cross := cross_field w m pos g (tm+1) pk bs fit (active_shape layout).2
  have addr : g+bs.length+1=c := by dsimp [c]; omega
  have peak : g+bs.length+2=c+1 := by dsimp [c]; omega
  rw [peak] at cross
  rw [addr] at cross
  have run := leaf_handoff walker zeroState zero_rule w pos g c tm pk _ _ m m fit room
    (by rw [token]; rfl) cross
  refine ⟨_,_,m,List.replicate h false,le_max_right _ _,?_,fun _ _ => rfl,
    by simp only [List.length_replicate],SearchCounter.FieldInit.zeros_value h,zeros,run⟩
  change max pk (c+1) ≤ max pk (c+h+2)
  exact max_le_max_left _ (by omega)

theorem variable_leaf {m : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs)
    (w : TapeMachine.Word) (pos i h : Nat) (valid : i < vs.length)
    (tokens : Reads w pos (.var :: Encoding.encodeIndex i)) :
    let c := g+1+(bitsAt vs 0).length
    (bitsAt vs i).length < h → SearchCounter.Field m (c+1) (List.replicate h false) →
      LeafResult w pos g c h (SearchCounter.number (bitsAt vs i)) m := by
  let c := g+1+(bitsAt vs 0).length
  dsimp only
  intro size zeros tm pk room
  obtain ⟨t,high,lo,hi,loaded,field,ext⟩ :=
    load_operand layout w i pos h (tm+1) pk valid tokens room size zeros
  have fit : pos ≤ w.length+1 := by have le := tokens.2.1; omega
  have run := leaf_handoff load loadState load_rule w pos g c tm pk t high m _ fit room
    (by rw [tokens.1]; rfl) loaded
  have facts := WordAdder.extend_word (bitsAt vs i) h (Nat.le_of_lt size)
  refine ⟨_,high,_,_,lo,?_,ext,facts.1,facts.2,field,run⟩
  have eqn : c+1+h+1=c+h+2 := by omega
  change high ≤ max pk (c+1+h+1) at hi
  rwa [eqn] at hi

/-- Source position p is the endmarker or preceding non-successor token. The
leaf hypotheses are supplied by zero_leaf and variable_leaf. The result is
in the allocated field and the source head is back at the first term token. -/
theorem eval_chain (w : TapeMachine.Word) (p n g c h value tm pk : Nat) (m : Memory)
    (boundary : TapeMachine.scanInput w p ≠ .token .succ) (seen : Prefix w p n)
    (fit : p+1+n ≤ w.length+1) (room : g+1 ≤ pk) (blank : m c=none)
    (leaf : LeafResult w (p+1+n) g c h value m) (safe : value+n < 2^h) :
    ∃ t high u, ∃ out : List Bool, high ≤ max pk (c+h+2) ∧ Outside u m c h ∧
      out.length=h ∧ SearchCounter.number out=value+n ∧ SearchCounter.Field u (c+1) out ∧
      travelRun evaluator w t (beginAt evaluator (p+1) g tm pk m) =
        atCell (.inr true) (p+1) c (tm+t) high u := by
  have scan := scan_prefix w p n g tm pk m seen fit room
  obtain ⟨a,ha,v,bs,lo,hi,ext,len,num,field,prepared⟩ := leaf (tm+n) pk room
  have back := source_step w 1 2 (p+1+n) (p+n) c (tm+n+a) ha v .left
    (by simp only [TapeMachine.shift]; omega) (by omega) lo (by rfl)
  obtain ⟨b,hb,u,out,small,fixed,size,val,ready,run⟩ :=
    unwind w p c (max pk (c+h+2)) n boundary seen fit bs v (tm+n+a+1) ha
      ((ext c (Or.inl (by omega))).trans blank) field lo hi
      (by rw [len]; exact le_max_right _ _) (by simpa only [len,num] using safe)
  refine ⟨n+a+1+b,hb,u,out,small,?_,size.trans len,by simpa only [num] using val,ready,?_⟩
  · intro i condition
    exact (fixed i (by simpa only [len] using condition)).trans (ext i condition)
  · let start := beginAt evaluator (p+1) g tm pk m
    have leafRun := (travel_add evaluator w n a start).trans
      ((congrArg (travelRun evaluator w a) scan).trans prepared)
    have returnRun := (travel_add evaluator w (n+a) 1 start).trans
      ((congrArg (travelRun evaluator w 1) leafRun).trans back)
    have path := (travel_add evaluator w (n+a+1) b start).trans
      ((congrArg (travelRun evaluator w b) returnRun).trans run)
    exact path.trans (congrArg (fun clock => atCell (n:=evaluator.states) (.inr true) (p+1) c clock hb u)
      (show (tm+n+a+1)+b = tm+(n+a+1+b) by omega))
def chainTerm {arity : Nat} (leaf : Term arity) : Nat → Term arity
  | 0 => leaf
  | n+1 => .succ (chainTerm leaf n)

theorem chain_value {arity : Nat} (leaf : Term arity) (env : Env arity) (n : Nat) :
    (chainTerm leaf n).eval env = leaf.eval env + n := by
  induction n with
  | zero => rfl
  | succ n ih => change (chainTerm leaf n).eval env + 1 = _; rw [ih]; rfl

theorem chain_reads {arity : Nat} (w : TapeMachine.Word) (leaf : Term arity) (n p : Nat)
    (read : Reads w (p+1) (Encoding.encodeTerm (chainTerm leaf n))) :
    Prefix w p n ∧ Reads w (p+1+n) (Encoding.encodeTerm leaf) := by
  induction n generalizing p with
  | zero => exact ⟨fun j hj => False.elim (Nat.not_lt_zero j hj),read⟩
  | succ n ih =>
    obtain ⟨first,_,tail⟩ := read
    obtain ⟨seen,rest⟩ := ih (p+1) tail
    constructor
    · intro j hj
      cases j with
      | zero => exact first
      | succ j =>
        have addr : p+1+(j+1)=p+1+1+j := by omega
        rw [addr]
        exact seen j (by omega)
    · rwa [show p+1+(n+1)=p+1+1+n by omega]

def atomTerm {arity : Nat} : Option (Fin arity) → Term arity
  | none => .zero
  | some i => .var i

/-- A single fixed transition table interprets the actual original encoding.
The inactive slot must be wider than the selected variable, and wide enough
for the mathematical result. Only its digit cells may change. -/
theorem encoded_chain {m : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs)
    (w : TapeMachine.Word) (index : Option (Fin vs.length)) (n p h tm pk : Nat)
    (read : Reads w (p+1) (Encoding.encodeTerm (chainTerm (atomTerm index) n)))
    (boundary : TapeMachine.scanInput w p ≠ .token .succ) (room : g+1 ≤ pk)
    (width : ∀ i, index=some i → (bitsAt vs i.val).length < h) :
    let c := g+1+(bitsAt vs 0).length
    let env : Env vs.length := fun i => SearchCounter.number (bitsAt vs i.val)
    let ans := (chainTerm (atomTerm index) n).eval env
    SearchCounter.Field m (c+1) (List.replicate h false) → ans < 2^h →
    ∃ t high u, ∃ out : List Bool, high ≤ max pk (c+h+2) ∧ Outside u m c h ∧
      out.length=h ∧ SearchCounter.number out=ans ∧ SearchCounter.Field u (c+1) out ∧
      travelRun evaluator w t (beginAt evaluator (p+1) g tm pk m) =
        atCell (.inr true) (p+1) c (tm+t) high u := by
  let c := g+1+(bitsAt vs 0).length
  let env : Env vs.length := fun i => SearchCounter.number (bitsAt vs i.val)
  dsimp only
  intro zeros safe
  obtain ⟨seen,leafRead⟩ := chain_reads w (atomTerm index) n p read
  have guardCell : m c=none := field_end m (g+1) _ (active_shape layout).2
  have fit : p+1+n ≤ w.length+1 := by
    cases index with
    | none => have le := leafRead.2.1; omega
    | some i => have le := leafRead.2.1; omega
  have doneLeaf : LeafResult w (p+1+n) g c h ((atomTerm index).eval env) m := by
    cases index with
    | none => exact zero_leaf layout w _ h leafRead.1 fit zeros
    | some i => exact variable_leaf layout w _ i.val h i.isLt leafRead (width i rfl) zeros
  have eqn := chain_value (atomTerm index) env n
  change (chainTerm (atomTerm index) n).eval env < 2^h at safe
  rw [eqn] at safe
  obtain ⟨t, high, u, out, peak, exterior, width_eq, value_eq, field, run⟩ :=
    eval_chain w p n g c h ((atomTerm index).eval env) tm pk m
      boundary seen fit room guardCell doneLeaf safe
  exact ⟨t, high, u, out, peak, exterior, width_eq, value_eq.trans eqn.symm, field, run⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor
