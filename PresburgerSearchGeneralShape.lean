module

public import PresburgerSearchAtomWriter

/-! Recognize an entire original formula on the source tape. Quantifiers have
the same operand sort and arity as negation. The substitution happens only
while the checker reads a token. A successful guard restarts its client on
the original word, with both heads at zero and blank work tape. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape

def unaryView : Encoding.Token → Encoding.Token
  | .ex | .all => .neg
  | t => t

def wordView (w : TapeMachine.Word) := w.map unaryView

def symbolView : TapeMachine.InputSymbol → TapeMachine.InputSymbol
  | .token t => .token (unaryView t)
  | .leftEnd => .leftEnd
  | .rightEnd => .rightEnd

def shape (w : TapeMachine.Word) := PrenexShape.accepts (wordView w) .formula []

theorem index_view (i : Nat) : wordView (Encoding.encodeIndex i)=Encoding.encodeIndex i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (List.cons Encoding.Token.indexStep) ih

theorem term_view {n : Nat} (a : Term n) : wordView (Encoding.encodeTerm a)=Encoding.encodeTerm a := by
  induction a with
  | zero => rfl
  | var i => exact congrArg (List.cons Encoding.Token.var) (index_view i.val)
  | succ a ih => exact congrArg (List.cons Encoding.Token.succ) ih
  | add a b ha hb => simp only [wordView] at ha hb ⊢; simp [Encoding.encodeTerm,List.map_append,unaryView,ha,hb]

theorem view_binary {n : Nat} (op : Op) (a b : Original.Syntax n) :
    wordView (Encoding.encodeFormula (op.apply a b)) =
      op.token :: (wordView (Encoding.encodeFormula a) ++ wordView (Encoding.encodeFormula b)) := by
  cases op <;> simp [wordView,Op.apply,Op.token,Encoding.encodeFormula,unaryView,List.map_append]

theorem binary_accepts (op : Op) (a b : TapeMachine.Word)
    (left : ∀ ts bs, accepts (a++ts) .formula bs=remaining bs ts)
    (right : ∀ ts bs, accepts (b++ts) .formula bs=remaining bs ts) (ts : TapeMachine.Word) (bs : List Bool) :
    accepts ((op.token :: (a++b))++ts) .formula bs=remaining bs ts := by
  have dispatch : command .formula op.token = .save false .formula := by cases op <;> rfl
  simp only [List.cons_append,List.append_assoc,accepts,dispatch]
  rw [left]
  exact right ts bs

theorem formula_accepts {n : Nat} (a : Original.Syntax n) : ∀ ts bs,
    accepts (wordView (Encoding.encodeFormula a)++ts) .formula bs=remaining bs ts := by
  induction a with
  | eq a b =>
    intro ts bs
    have word : wordView (Encoding.encodeFormula (.eq a b)) = tokens (Tree.atom a b) := by
      change Encoding.Token.eq :: (Encoding.encodeTerm a ++ Encoding.encodeTerm b).map unaryView =
        Encoding.Token.eq :: (Encoding.encodeTerm a ++ Encoding.encodeTerm b)
      rw [List.map_append]
      change Encoding.Token.eq :: (wordView (Encoding.encodeTerm a) ++ wordView (Encoding.encodeTerm b)) = _
      rw [term_view,term_view]
    rw [word]
    exact tree_accepts (.atom a b) ts bs
  | neg a ih => intro ts bs; exact ih ts bs
  | ex a ih => intro ts bs; exact ih ts bs
  | all a ih => intro ts bs; exact ih ts bs
  | conj a b ha hb =>
    intro ts bs
    change accepts (wordView (Encoding.encodeFormula (Op.apply .conj a b))++ts) .formula bs=_
    rw [view_binary]
    exact binary_accepts .conj _ _ ha hb ts bs
  | disj a b ha hb =>
    intro ts bs
    change accepts (wordView (Encoding.encodeFormula (Op.apply .disj a b))++ts) .formula bs=_
    rw [view_binary]
    exact binary_accepts .disj _ _ ha hb ts bs
  | imp a b ha hb =>
    intro ts bs
    change accepts (wordView (Encoding.encodeFormula (Op.apply .imp a b))++ts) .formula bs=_
    rw [view_binary]
    exact binary_accepts .imp _ _ ha hb ts bs
  | iff a b ha hb =>
    intro ts bs
    change accepts (wordView (Encoding.encodeFormula (Op.apply .iff a b))++ts) .formula bs=_
    rw [view_binary]
    exact binary_accepts .iff _ _ ha hb ts bs

theorem encoded_shape {n : Nat} (a : Original.Syntax n) : shape (Encoding.encodeFormula a)=true := by
  have ok := formula_accepts a [] []
  rw [List.append_nil] at ok
  exact ok

/-- Each pending right operand retains its own ambient arity. Returning
from a quantified left operand therefore restores the right operand's arity. -/
def Pending : List (Bool × Nat) → TapeMachine.Word → Prop
  | [], w => w=[]
  | (true,n)::ss, w => ∃ (a : Term n) (z : TapeMachine.Word), w=Encoding.encodeTerm a ++ z ∧ Pending ss z
  | (false,n)::ss, w => ∃ (a : Original.Syntax n) (z : TapeMachine.Word), w=Encoding.encodeFormula a ++ z ∧ Pending ss z

def Wide (base : Nat) : List (Bool × Nat) → Prop
  | [] => True
  | s::ss => base ≤ s.2 ∧ Wide base ss

theorem make_binary (n : Nat) (op : Op) (ss : List (Bool × Nat)) (w : TapeMachine.Word)
    (args : Pending ((false,n)::(false,n)::ss) w) : Pending ((false,n)::ss) (op.token::w) := by
  obtain ⟨a,v,ha,next⟩ := args
  obtain ⟨b,z,hb,done⟩ := next
  exact ⟨op.apply a b,z,by cases op <;> simp [Op.apply,Op.token,Encoding.encodeFormula,ha,hb,List.append_assoc],done⟩

theorem reconstruct_word (B : Nat) (w : TapeMachine.Word) : w.length ≤ B →
    ∀ (ss : List (Bool × Nat)) (n : Nat), B ≤ n → Wide B ss →
    (accepts (wordView w) .term (ss.map Prod.fst)=true → Pending ((true,n)::ss) w) ∧
    (accepts (wordView w) .formula (ss.map Prod.fst)=true → Pending ((false,n)::ss) w) ∧
    (accepts (wordView w) .index (ss.map Prod.fst)=true →
      ∃ (j : Nat) (z : TapeMachine.Word), j < w.length ∧ w=Encoding.encodeIndex j ++ z ∧ Pending ss z) := by
  induction w with
  | nil => intro _ ss n _ _; simp [wordView,accepts]
  | cons tok ts ih =>
    intro lim ss n hn hs
    simp only [List.length_cons] at lim
    have ihTail := ih (by omega)
    have resume (sh : remaining (ss.map Prod.fst) (wordView ts)=true) : Pending ss ts := by
      cases ss with
      | nil =>
        change ts=[]
        cases ts with
        | nil => rfl
        | cons a as => cases sh
      | cons s ss =>
        obtain ⟨b,j⟩ := s
        cases b with
        | false => exact (ihTail ss j hs.1 hs.2).2.1 sh
        | true => exact (ihTail ss j hs.1 hs.2).1 sh
    refine ⟨?_,?_,?_⟩
    · intro sh
      cases tok with
      | zero => exact ⟨.zero,ts,rfl,resume sh⟩
      | var =>
        obtain ⟨j,z,hj,word,done⟩ := (ihTail ss n hn hs).2.2 sh
        exact ⟨.var ⟨j,by omega⟩,z,by simp [Encoding.encodeTerm,word],done⟩
      | succ =>
        obtain ⟨a,z,word,done⟩ := (ihTail ss n hn hs).1 sh
        exact ⟨.succ a,z,by simp [Encoding.encodeTerm,word],done⟩
      | add =>
        obtain ⟨a,v,ha,next⟩ := (ihTail ((true,n)::ss) n hn ⟨hn,hs⟩).1 sh
        obtain ⟨b,z,hb,done⟩ := next
        exact ⟨.add a b,z,by simp [Encoding.encodeTerm,ha,hb,List.append_assoc],done⟩
      | indexStep | indexEnd | eq | neg | conj | disj | imp | iff | ex | all =>
        simp [wordView,unaryView,accepts,command] at sh
    · intro sh
      cases tok with
      | eq =>
        obtain ⟨a,v,ha,next⟩ := (ihTail ((true,n)::ss) n hn ⟨hn,hs⟩).1 sh
        obtain ⟨b,z,hb,done⟩ := next
        exact ⟨.eq a b,z,by simp [Encoding.encodeFormula,ha,hb,List.append_assoc],done⟩
      | neg =>
        obtain ⟨a,z,word,done⟩ := (ihTail ss n hn hs).2.1 sh
        exact ⟨.neg a,z,by simp [Encoding.encodeFormula,word],done⟩
      | ex =>
        obtain ⟨a,z,word,done⟩ := (ihTail ss (n+1) (by omega) hs).2.1 sh
        exact ⟨.ex a,z,by simp [Encoding.encodeFormula,word],done⟩
      | all =>
        obtain ⟨a,z,word,done⟩ := (ihTail ss (n+1) (by omega) hs).2.1 sh
        exact ⟨.all a,z,by simp [Encoding.encodeFormula,word],done⟩
      | conj => exact make_binary n .conj ss ts ((ihTail ((false,n)::ss) n hn ⟨hn,hs⟩).2.1 sh)
      | disj => exact make_binary n .disj ss ts ((ihTail ((false,n)::ss) n hn ⟨hn,hs⟩).2.1 sh)
      | imp => exact make_binary n .imp ss ts ((ihTail ((false,n)::ss) n hn ⟨hn,hs⟩).2.1 sh)
      | iff => exact make_binary n .iff ss ts ((ihTail ((false,n)::ss) n hn ⟨hn,hs⟩).2.1 sh)
      | zero | var | succ | add | indexStep | indexEnd =>
        simp [wordView,unaryView,accepts,command,formulaCommand] at sh
    · intro sh
      cases tok with
      | indexEnd => exact ⟨0,ts,Nat.zero_lt_succ _,rfl,resume sh⟩
      | indexStep =>
        obtain ⟨j,z,hj,word,done⟩ := (ihTail ss n hn hs).2.2 sh
        exact ⟨j+1,z,Nat.succ_lt_succ hj,by simp [Encoding.encodeIndex,word],done⟩
      | zero | var | succ | add | eq | neg | conj | disj | imp | iff | ex | all =>
        simp [wordView,unaryView,accepts,command] at sh

theorem shape_iff (w : TapeMachine.Word) : shape w=true ↔ Encoding.WellFormed w.length w := by
  constructor
  · intro yes
    obtain ⟨a,z,word,done⟩ := (reconstruct_word w.length w le_rfl [] w.length le_rfl trivial).2.1 yes
    have empty : z=[] := done
    exact ⟨a,by simpa [empty] using word.symm⟩
  · rintro ⟨a,word⟩
    simpa only [word] using encoded_shape a

theorem any_arity (w : TapeMachine.Word) : shape w=true ↔ ∃ n, Encoding.WellFormed n w := by
  constructor
  · intro yes; exact ⟨w.length,(shape_iff w).mp yes⟩
  · rintro ⟨n,a,rfl⟩; exact encoded_shape a

def reader : TapeMachine.Program where
  states := 8
  start := stateOf .formula
  transition q s v := PrenexShape.checker.transition q (symbolView s) v

theorem lookup_view (w : TapeMachine.Word) (j : Nat) :
    (wordView w)[j]? = (w[j]?).map unaryView := by
  induction w generalizing j with
  | nil => cases j <;> rfl
  | cons t ts ih => cases j with
    | zero => rfl
    | succ j => exact ih j

theorem scan_view (w : TapeMachine.Word) (i : Nat) :
    symbolView (TapeMachine.scanInput w i)=TapeMachine.scanInput (wordView w) i := by
  cases i with
  | zero => rfl
  | succ j =>
    change symbolView (match w[j]? with | some t => .token t | none => .rightEnd) =
      (match (wordView w)[j]? with | some t => .token t | none => .rightEnd)
    rw [lookup_view]
    cases w[j]? <;> rfl

theorem tick_view (w : TapeMachine.Word) (c : TapeMachine.Config 8) :
    TapeMachine.tick reader w c=TapeMachine.tick PrenexShape.checker (wordView w) c := by
  rcases c with ⟨control,pos,x,m,tm,pk⟩
  cases control with
  | inr b => rfl
  | inl q =>
    change TapeMachine.perform w _ (PrenexShape.checker.transition q (symbolView (TapeMachine.scanInput w pos)) (m x)) =
      TapeMachine.perform (wordView w) _ (PrenexShape.checker.transition q (TapeMachine.scanInput (wordView w) pos) (m x))
    rw [scan_view]
    cases PrenexShape.checker.transition q (TapeMachine.scanInput (wordView w) pos) (m x) <;>
      simp [TapeMachine.perform,wordView]

theorem run_view (w : TapeMachine.Word) (t : Nat) (c : TapeMachine.Config 8) :
    travelRun reader w t c=travelRun PrenexShape.checker (wordView w) t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    change travelRun reader w t (TapeMachine.tick reader w c) =
      travelRun PrenexShape.checker (wordView w) t (TapeMachine.tick PrenexShape.checker (wordView w) c)
    rw [tick_view]
    exact ih _

def machine : TapeMachine.Program where
  states := 9
  start := 8
  transition q s v :=
    if h : q.val < 8 then
      branchAction (writerState 1) Sum.inr v (reader.transition ⟨q.val,h⟩ s v)
    else .move (writerState 1 reader.start) v .right .stay

theorem reader_rule (q : Fin 8) (s : TapeMachine.InputSymbol) (v : Option Bool) :
    machine.transition (writerState 1 q) s v=branchAction (writerState 1) Sum.inr v (reader.transition q s v) := by
  rcases q with ⟨j,hj⟩
  simp only [machine,writerState,dite_eq_left hj]; rfl

theorem machine_total (w : TapeMachine.Word) :
    ∃ t h ip y m, h ≤ w.length+1 ∧ (shape w=true → ip=0 ∧ y=0 ∧ m=PrenexShape.blank) ∧
      TapeMachine.after machine w t=atCell (.inr (shape w)) ip y t h m := by
  let v := wordView w
  have size : v.length=w.length := by simp [v,wordView]
  have read : Reads v 1 v := by
    simpa only [List.nil_append,List.append_nil,List.length_nil] using reads_segment v [] []
  have body := PrenexShape.parse_run v (w.length+1) v 1 .formula [] read (by omega) (by simp [size])
  obtain ⟨t,h,ip,y,m,lim,home,run⟩ := body 1 1 le_rfl (by omega)
  let c : TapeMachine.Config 8 := atCell (.inl reader.start) 1 0 1 1 PrenexShape.blank
  have sim : travelRun reader w t c=atCell (.inr (shape w)) ip y (1+t) h m := by
    rw [run_view]
    exact run
  have clk : (travelRun reader w t c).clock=c.clock+t := congrArg TapeMachine.Config.clock sim
  have mappedRun := mapped_run reader machine (writerState 1) Sum.inr reader_rule w t c
    (show c.inputPos ≤ w.length+1 by change 1 ≤ w.length+1; omega) (le_refl 1) clk
  rw [sim] at mappedRun
  have enter : TapeMachine.tick machine w (TapeMachine.initial machine) =
      mapped (writerState 1) (Sum.inr : Bool → Sum (Fin 9) Bool) c := by
    have one : min 1 (w.length+1)=1 := min_eq_left (by omega)
    change atCell (Sum.inl (writerState 1 reader.start)) (min 1 (w.length+1)) 0 1 1 (SearchCounter.put PrenexShape.blank 0 none) =
      atCell (Sum.inl (writerState 1 reader.start)) 1 0 1 1 PrenexShape.blank
    rw [one,show SearchCounter.put PrenexShape.blank 0 none=PrenexShape.blank from SearchCounter.put_read _ _]
  refine ⟨1+t,h,ip,y,m,lim,home,?_⟩
  rw [← initial_run,travel_add,travel_one,enter]
  exact mappedRun

def onResult (p : TapeMachine.Program) : Bool → Sum (Fin (9+p.states)) Bool
  | false => .inr false
  | true => .inl (simState 9 p.start)

def shapeGuard (p : TapeMachine.Program) : TapeMachine.Program where
  states := 9+p.states
  start := writerState p.states machine.start
  transition q sym v :=
    if h : q.val < 9 then
      branchAction (writerState p.states) (onResult p) v (machine.transition ⟨q.val,h⟩ sym v)
    else
      let u : Fin p.states := ⟨q.val-9,by have bound := q.isLt; omega⟩
      branchAction (simState 9) Sum.inr v (p.transition u sym v)

theorem gate_rule (p : TapeMachine.Program) (q : Fin 9) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (shapeGuard p).transition (writerState p.states q) sym v =
      branchAction (writerState p.states) (onResult p) v (machine.transition q sym v) := by
  rcases q with ⟨j,hj⟩
  simp only [shapeGuard,writerState,dite_eq_left hj]; rfl

theorem client_rule (p : TapeMachine.Program) (q : Fin p.states) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (shapeGuard p).transition (simState 9 q) sym v =
      branchAction (simState 9) Sum.inr v (p.transition q sym v) := by
  have miss : ¬ (simState 9 q).val < 9 := by change ¬ 9+q.val < 9; omega
  let u : Fin p.states := ⟨9+q.val-9,by have lim := q.isLt; omega⟩
  have same : u=q := Fin.ext (by change 9+q.val-9=q.val; omega)
  unfold shapeGuard
  dsimp only
  rw [dite_eq_right miss]
  change branchAction _ _ v (p.transition u sym v)=_
  rw [same]

theorem guard_entry (p : TapeMachine.Program) (w : TapeMachine.Word) :
    ∃ t h ip y m, h ≤ w.length+1 ∧ (shape w=true → ip=0 ∧ y=0 ∧ m=PrenexShape.blank) ∧
      travelRun (shapeGuard p) w t (TapeMachine.initial (shapeGuard p)) =
        atCell (onResult p (shape w)) ip y t h m := by
  obtain ⟨t,h,ip,y,m,small,home,run⟩ := machine_total w
  rw [← initial_run] at run
  have clock : (travelRun machine w t (TapeMachine.initial machine)).clock=0+t := by
    rw [run,Nat.zero_add]; rfl
  have both := mapped_run machine (shapeGuard p) (writerState p.states) (onResult p) (gate_rule p)
    w t (TapeMachine.initial machine) (Nat.zero_le _) (le_refl 1) clock
  rw [run] at both
  exact ⟨t,h,ip,y,m,small,home,both⟩

theorem guard_reject (p : TapeMachine.Program) (w : TapeMachine.Word) (bad : shape w=false) :
    ∃ t h, TapeMachine.Halts (shapeGuard p) w false t h ∧ h ≤ w.length+1 := by
  obtain ⟨t,h,ip,y,m,lim,_,run⟩ := guard_entry p w
  rw [initial_run,bad] at run
  refine ⟨t,h,?_,lim⟩
  unfold TapeMachine.Halts
  rw [run]
  exact ⟨rfl,rfl,rfl⟩

theorem guard_accept (p : TapeMachine.Program) (w : TapeMachine.Word) (ok : shape w=true)
    (d z : Nat) (ans : Bool) (body : TapeMachine.Halts p w ans d z) :
    ∃ t h, h ≤ w.length+1 ∧ TapeMachine.Halts (shapeGuard p) w ans (t+d) (max h z) := by
  obtain ⟨t,h,i,y,m,small,home,run⟩ := guard_entry p w
  obtain ⟨rfl,rfl,rfl⟩ := home ok
  rw [ok] at run
  have safe := run_room (shapeGuard p) w t (TapeMachine.initial (shapeGuard p)) (le_refl 1)
  rw [run] at safe
  have one : 1 ≤ h := safe
  let first := offset t h (TapeMachine.initial p)
  have start : mapped (simState 9) (Sum.inr : Bool → Sum (Fin (9+p.states)) Bool) first =
      atCell (onResult p true) 0 0 t h PrenexShape.blank := by
    change atCell (onResult p true) 0 0 (t+0) (max h 1) PrenexShape.blank =
      atCell (onResult p true) 0 0 t h PrenexShape.blank
    rw [Nat.add_zero,max_eq_left one]
  have tailRun : travelRun p w d first=offset t h (TapeMachine.after p w d) := by
    rw [show first=offset t h (TapeMachine.initial p) from rfl,offset_run,initial_run]
  obtain ⟨control,clock,peak⟩ := body
  have timing : (travelRun p w d first).clock=first.clock+d := by
    rw [tailRun]
    change t+(TapeMachine.after p w d).clock=(t+0)+d
    simp only [clock,Nat.add_zero]
  have lifted := mapped_run p (shapeGuard p) (simState 9) Sum.inr (client_rule p)
    w d first (Nat.zero_le _) (show 1 ≤ max h 1 from le_max_right _ _) timing
  let embed : TapeMachine.Config p.states → TapeMachine.Config (shapeGuard p).states :=
    mapped (simState 9) Sum.inr
  have handoff : travelRun (shapeGuard p) w t (TapeMachine.initial (shapeGuard p)) = embed first :=
    run.trans start.symm
  have service : travelRun (shapeGuard p) w d (embed first) =
      embed (offset t h (TapeMachine.after p w d)) :=
    lifted.trans (congrArg embed tailRun)
  have combined := travel_add (shapeGuard p) w t d (TapeMachine.initial (shapeGuard p))
  have finish : TapeMachine.after (shapeGuard p) w (t+d) =
      embed (offset t h (TapeMachine.after p w d)) :=
    (initial_run (shapeGuard p) w (t+d)).symm.trans
      (combined.trans ((congrArg (travelRun (shapeGuard p) w d) handoff).trans service))
  have terminal (c : TapeMachine.Config p.states) (hc : c.control = .inr ans) :
      (embed (offset t h c)).control = .inr ans := by
    rcases c with ⟨ctl,pos,x,tape,tm,pk⟩
    obtain rfl : ctl = Sum.inr ans := hc
    rfl
  refine ⟨t,h,small,?_,?_,?_⟩
  · exact (congrArg TapeMachine.Config.control finish).trans (terminal (TapeMachine.after p w d) control)
  · exact (congrArg TapeMachine.Config.clock finish).trans (congrArg (fun n : Nat => t+n) clock)
  · exact (congrArg TapeMachine.Config.peak finish).trans (congrArg (max h) peak)

theorem malformed_rejected (p : TapeMachine.Program) (w : TapeMachine.Word)
    (bad : ¬ ∃ n, Encoding.WellFormed n w) :
    ∃ time peak, TapeMachine.Halts (shapeGuard p) w false time peak ∧ peak ≤ w.length+1 := by
  apply guard_reject
  cases h : shape w with
  | false => rfl
  | true => exact False.elim (bad ((any_arity w).mp h))

theorem supported_shape (w : TapeMachine.Word) (supported : Supported w) : shape w=true := by
  rcases supported with ⟨a,b,rfl⟩ | ⟨want,a,b,rfl⟩
  · exact encoded_shape (Original.Syntax.eq a b)
  · cases want with
    | false => exact encoded_shape (Original.Syntax.all (.eq a b))
    | true => exact encoded_shape (Original.Syntax.ex (.eq a b))

theorem guarded_atoms (w : TapeMachine.Word) (supported : Supported w) :
    let S := nodeBound w.length
    ∃ t peak b, TapeMachine.Halts (shapeGuard AtomWriter.decider) w b t peak ∧
      peak ≤ max (w.length+1) (2*(4*(S*(S+1))+1+budget S)) ∧ (b=true ↔ SourceTrue w) := by
  obtain ⟨t,z,b,body,space,truth⟩ := original_run w supported
  obtain ⟨d,h,small,run⟩ := guard_accept AtomWriter.decider w (supported_shape w supported) t z b body
  exact ⟨d+t,max h z,b,run,max_le_max small space,truth⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape
