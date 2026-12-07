module

public import PresburgerSearchRootHandoff

/-! A restoring syntax check for a nonempty prenex prefix and its matrix. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape

inductive Phase where
  | firstBinder | binders | formula | term | index
  deriving DecidableEq, Repr

inductive Command where
  | invalid | advance (phase : Phase) | save (termSlot : Bool) (phase : Phase) | finish
  deriving DecidableEq, Repr

def formulaCommand : Encoding.Token → Command
  | .eq => .save true .term
  | .neg => .advance .formula
  | .conj | .disj | .imp | .iff => .save false .formula
  | _ => .invalid

def command : Phase → Encoding.Token → Command
  | .firstBinder,.ex | .firstBinder,.all => .advance .binders
  | .firstBinder,_ => .invalid
  | .binders,.ex | .binders,.all => .advance .binders
  | .binders,t | .formula,t => formulaCommand t
  | .term,.zero => .finish
  | .term,.var => .advance .index
  | .term,.succ => .advance .term
  | .term,.add => .save true .term
  | .term,_ => .invalid
  | .index,.indexEnd => .finish
  | .index,.indexStep => .advance .index
  | .index,_ => .invalid

def slotPhase (b : Bool) : Phase := if b then .term else .formula

/-- One list entry records the sort of each pending right operand. -/
def accepts : TapeMachine.Word → Phase → List Bool → Bool
  | [],_,_ => false
  | t::ts,phase,stack =>
    match command phase t with
    | .invalid => false
    | .advance next => accepts ts next stack
    | .save b next => accepts ts next (b::stack)
    | .finish => match stack with
      | [] => ts.isEmpty
      | b::bs => accepts ts (slotPhase b) bs

def remaining (stack : List Bool) (ts : TapeMachine.Word) :=
  match stack with
  | [] => ts.isEmpty
  | b::bs => accepts ts (slotPhase b) bs

theorem index_accepts (i : Nat) (ts : TapeMachine.Word) (bs : List Bool) :
    accepts (Encoding.encodeIndex i ++ ts) .index bs=remaining bs ts := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem term_accepts {n : Nat} (a : Term n) : ∀ ts bs,
    accepts (Encoding.encodeTerm a ++ ts) .term bs=remaining bs ts := by
  induction a with
  | zero => intro ts bs; rfl
  | var i => intro ts bs; exact index_accepts i.val ts bs
  | succ a ih => intro ts bs; exact ih ts bs
  | add a b ha hb =>
    intro ts bs
    simp only [Encoding.encodeTerm,List.cons_append,List.append_assoc]
    change accepts (Encoding.encodeTerm a ++ (Encoding.encodeTerm b ++ ts)) .term (true::bs)=_
    rw [ha]
    exact hb ts bs

theorem tree_accepts {n : Nat} (a : Tree n) : ∀ ts bs,
    accepts (tokens a ++ ts) .formula bs=remaining bs ts := by
  induction a with
  | atom a b =>
    intro ts bs
    simp only [tokens,Encoding.encodeFormula,List.cons_append,List.append_assoc]
    change accepts (Encoding.encodeTerm a ++ (Encoding.encodeTerm b ++ ts)) .term (true::bs)=_
    rw [term_accepts]; exact term_accepts b ts bs
  | neg a ih => intro ts bs; exact ih ts bs
  | binary op a b ha hb =>
    intro ts bs
    simp only [tokens,List.cons_append,List.append_assoc]
    have dispatch : command .formula op.token = .save false .formula := by cases op <;> rfl
    simp only [accepts,dispatch]
    rw [ha]; exact hb ts bs

theorem after_binders {r n : Nat} (t : Suffix r n) :
    accepts (stream t) .binders []=true := by
  induction t with
  | matrix tree =>
    have yes := tree_accepts tree [] []
    simp only [List.append_nil] at yes
    cases tree with
    | atom a b => exact yes
    | neg a => exact yes
    | binary op a b => cases op <;> exact yes
  | more want rest ih => cases want <;> exact ih

theorem encoded_accepts {r : Nat} (want : Bool) (t : Suffix r 1) :
    accepts (Encoding.encodeFormula (bindSyntax want (syntaxOf t))) .firstBinder []=true := by
  rw [encoded_input]
  cases want <;> exact after_binders t

def stateOf : Phase → Fin 8
  | .firstBinder => 1 | .binders => 2 | .formula => 3 | .term => 4 | .index => 5

def tokenAction (phase : Phase) (sym : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 8 :=
  match sym with
  | .token tok => match command phase tok with
    | .invalid => .halt false
    | .advance next => .move (stateOf next) v .right .stay
    | .save b next => .move (stateOf next) (some b) .right .right
    | .finish => .move 6 v .right .left
  | _ => .halt false

def checker : TapeMachine.Program where
  states := 8
  start := 0
  transition q sym v := match q.val with
    | 0 => .move 1 v .right .stay
    | 1 => tokenAction .firstBinder sym v
    | 2 => tokenAction .binders sym v
    | 3 => tokenAction .formula sym v
    | 4 => tokenAction .term sym v
    | 5 => tokenAction .index sym v
    | 6 => match v with
      | some b => .move (stateOf (slotPhase b)) none .stay .stay
      | none => if sym = .rightEnd then .move 7 none .left .stay else .halt false
    | _ => if sym = .leftEnd then .halt true else .move 7 v .left .stay

theorem token_rule (phase : Phase) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    checker.transition (stateOf phase) sym v=tokenAction phase sym v := by cases phase <;> rfl

def blank : Memory := fun _ => none
def cells : List Bool → Memory
  | [] => blank
  | b::bs => SearchCounter.put (cells bs) bs.length (some b)

theorem free_tail (bs : List Bool) (i : Nat) (h : bs.length ≤ i) : cells bs i=none := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at h
    have away : i ≠ bs.length := by omega
    change (if i=bs.length then some b else cells bs i)=none
    rw [ite_eq_right away]
    exact ih (by omega)

theorem erase_top (b : Bool) (bs : List Bool) :
    SearchCounter.put (cells (b::bs)) bs.length none=cells bs := by
  funext i
  by_cases eqn : i=bs.length
  · subst i
    calc
      SearchCounter.put (cells (b::bs)) bs.length none bs.length = none := ite_eq_left rfl
      _ = cells bs bs.length := (free_tail bs bs.length le_rfl).symm
  · simp [cells,SearchCounter.put,eqn]

/-- Acceptance restores the two heads and the entire blank tape. Rejection
only promises a halt and the common work-space bound. -/
def Stops (w : TapeMachine.Word) (cap : Nat) (q : Fin 8) (pos x : Nat) (m : Memory) (ans : Bool) : Prop :=
  ∀ tm pk, x+1 ≤ pk → pk ≤ cap → ∃ t h ip y u, h ≤ cap ∧
    (ans=true → ip=0 ∧ y=0 ∧ u=blank) ∧
    travelRun checker w t (atCell (.inl q) pos x tm pk m)=atCell (.inr ans) ip y (tm+t) h u

theorem stop_now (w : TapeMachine.Word) (cap : Nat) (q : Fin 8) (p x : Nat) (m : Memory) (b : Bool)
    (rule : checker.transition q (TapeMachine.scanInput w p) (m x)=.halt b)
    (home : b=true → p=0 ∧ x=0 ∧ m=blank) : Stops w cap q p x m b := by
  intro tm pk _ old
  refine ⟨1,pk,p,x,m,old,home,?_⟩
  rw [travel_one]
  change TapeMachine.perform w _ (checker.transition q (TapeMachine.scanInput w p) (m x))=_
  rw [rule]; rfl

theorem take_step (w : TapeMachine.Word) (cap : Nat) (q r : Fin 8) (p x dst y : Nat)
    (m u : Memory) (v : Option Bool) (di dw : TapeMachine.Motion) (ans : Bool)
    (rule : checker.transition q (TapeMachine.scanInput w p) (m x)=.move r v di dw)
    (ip : TapeMachine.shift p di=dst) (wp : TapeMachine.shift x dw=y)
    (fit : dst ≤ w.length+1) (space : y+1 ≤ cap) (write : SearchCounter.put m x v=u)
    (rest : Stops w cap r dst y u ans) : Stops w cap q p x m ans := by
  intro tm pk room old
  let high := max pk (y+1)
  obtain ⟨t,h,i,z,out,lim,home,run⟩ := rest (tm+1) high (le_max_right _ _) (max_le old space)
  have tick : TapeMachine.tick checker w (atCell (.inl q) p x tm pk m)=atCell (.inl r) dst y (tm+1) high u := by
    change TapeMachine.perform w _ (checker.transition q (TapeMachine.scanInput w p) (m x))=_
    rw [rule]
    change atCell (.inl r) (min (TapeMachine.shift p di) (w.length+1)) (TapeMachine.shift x dw)
      (tm+1) (max pk (TapeMachine.shift x dw+1)) (SearchCounter.put m x v)=_
    rw [ip,wp,min_eq_left fit,write]
  refine ⟨1+t,h,i,z,out,lim,home,?_⟩
  rw [← Nat.add_assoc tm 1 t]
  exact (travel_add checker w 1 t _).trans
    ((congrArg (travelRun checker w t) tick).trans run)

theorem return_home (w : TapeMachine.Word) (cap p : Nat) (fit : p ≤ w.length+1) (space : 1 ≤ cap) :
    Stops w cap 7 p 0 blank true := by
  induction p with
  | zero => exact stop_now w cap 7 0 0 blank true rfl (fun _ => ⟨rfl,rfl,rfl⟩)
  | succ p ih =>
    have away : TapeMachine.scanInput w (p+1) ≠ .leftEnd := by
      change (match w[p]? with | some t => TapeMachine.InputSymbol.token t | none => .rightEnd) ≠ _
      cases e : w[p]? <;> intro he <;> cases he
    refine take_step w cap 7 7 (p+1) 0 p 0 blank blank (blank 0) .left .stay true
      ?_ rfl rfl (by omega) space (SearchCounter.put_read _ _) (ih (by omega))
    exact ite_eq_right away

theorem parse_run (w : TapeMachine.Word) (cap : Nat) (ts : TapeMachine.Word) :
    ∀ (p : Nat) (phase : Phase) (bs : List Bool),
    Reads w p ts → p+ts.length=w.length+1 → bs.length+ts.length+1 ≤ cap →
    Stops w cap (stateOf phase) p bs.length (cells bs) (accepts ts phase bs) := by
  induction ts with
  | nil =>
    intro p phase bs _ ending _
    have ep : p=w.length+1 := by simpa using ending
    subst p
    have endSym : TapeMachine.scanInput w (w.length+1)=.rightEnd := by simp [TapeMachine.scanInput]
    exact stop_now w cap _ _ _ _ false (by rw [token_rule,endSym]; rfl) (by simp)
  | cons tok ts ih =>
    intro p phase bs read ending space
    obtain ⟨seen,fit,tail⟩ := read
    simp only [List.length_cons] at ending space
    have tailEnd : (p+1)+ts.length=w.length+1 := by omega
    let action : Command → TapeMachine.Action 8
      | .invalid => .halt false
      | .advance next => .move (stateOf next) (cells bs bs.length) .right .stay
      | .save b next => .move (stateOf next) (some b) .right .right
      | .finish => .move 6 (cells bs bs.length) .right .left
    have dispatch (c : Command) (h : command phase tok = c) :
        checker.transition (stateOf phase) (TapeMachine.scanInput w p) (cells bs bs.length) = action c := by
      have atToken : tokenAction phase (TapeMachine.scanInput w p) (cells bs bs.length) =
          tokenAction phase (.token tok) (cells bs bs.length) :=
        congrArg (fun sym => tokenAction phase sym (cells bs bs.length)) seen
      have decoded : tokenAction phase (.token tok) (cells bs bs.length) = action c :=
        congrArg action h
      exact (token_rule phase _ _).trans (atToken.trans decoded)
    cases e : command phase tok with
    | invalid =>
      simp only [accepts,e]
      exact stop_now w cap _ _ _ _ false (dispatch _ e) (by simp)
    | advance next =>
      simp only [accepts,e]
      refine take_step w cap _ (stateOf next) p bs.length (p+1) bs.length _ _ ((cells bs) bs.length)
        .right .stay _ ?_ rfl rfl fit (by omega) (SearchCounter.put_read _ _) (ih _ _ bs tail tailEnd (by omega))
      exact dispatch _ e
    | save b next =>
      simp only [accepts,e]
      refine take_step w cap _ (stateOf next) p bs.length (p+1) (bs.length+1) (cells bs) (cells (b::bs))
        (some b) .right .right _ ?_ rfl rfl fit (by omega) rfl
        (ih _ _ (b::bs) tail tailEnd (by simp only [List.length_cons]; omega))
      exact dispatch _ e
    | finish =>
      change Stops w cap (stateOf phase) p bs.length (cells bs) (accepts (tok::ts) phase bs)
      have val : accepts (tok::ts) phase bs=remaining bs ts := by cases bs <;> simp only [accepts,e,remaining]
      rw [val]
      refine take_step w cap _ 6 p bs.length (p+1) (bs.length-1) (cells bs) (cells bs)
        ((cells bs) bs.length) .right .left _ ?_ rfl rfl fit (by omega) (SearchCounter.put_read _ _) ?_
      · exact dispatch _ e
      · cases bs with
        | cons b bs =>
          have top : cells (b::bs) bs.length=some b := ite_eq_left rfl
          refine take_step w cap 6 (stateOf (slotPhase b)) (p+1) bs.length (p+1) bs.length
            (cells (b::bs)) (cells bs) none .stay .stay _ ?_ rfl rfl fit
            (by simp only [List.length_cons] at space; omega) (erase_top b bs)
            (ih _ _ bs tail tailEnd (by simp only [List.length_cons] at space; omega))
          rw [top]; rfl
        | nil =>
          cases ts with
          | nil =>
            have endPos : p+1=w.length+1 := by simpa using tailEnd
            have sym : TapeMachine.scanInput w (p+1)=.rightEnd := by rw [endPos]; simp [TapeMachine.scanInput]
            refine take_step w cap 6 7 (p+1) 0 p 0 blank blank none .left .stay true
              ?_ rfl rfl (by omega) (by simp only [List.length_nil] at space; omega) (SearchCounter.put_read _ _)
              (return_home w cap p (by omega) (by simp only [List.length_nil] at space; omega))
            rw [sym]; rfl
          | cons t us =>
            exact stop_now w cap 6 (p+1) 0 blank false (by rw [tail.1]; rfl) (by simp)

/-- The recognizer halts on every finite token word. A successful pass can
hand off at the standard input and work origins with clean scratch. -/
theorem shape_total (w : TapeMachine.Word) :
    ∃ t h ip y m, h ≤ w.length+1 ∧
      (accepts w .firstBinder []=true → ip=0 ∧ y=0 ∧ m=blank) ∧
      TapeMachine.after checker w t=atCell (.inr (accepts w .firstBinder [])) ip y t h m := by
  have rr : Reads w 1 w := by
    simpa only [List.nil_append,List.append_nil,List.length_nil] using reads_segment w [] []
  have body := parse_run w (w.length+1) w 1 .firstBinder [] rr (by omega) (by simp)
  have start := take_step w (w.length+1) 0 (stateOf .firstBinder) 0 0 1 0 blank blank none .right .stay
    _ rfl rfl rfl (by omega) (by omega) (SearchCounter.put_read _ _) body
  obtain ⟨t,h,ip,y,m,lim,home,run⟩ := start 0 1 (le_refl _) (by omega)
  change travelRun checker w t (TapeMachine.initial checker)=_ at run
  rw [initial_run,Nat.zero_add] at run
  exact ⟨t,h,ip,y,m,lim,home,run⟩

def onShape (p : TapeMachine.Program) : Bool → Sum (Fin (8+p.states)) Bool
  | false => .inr false
  | true => .inl (simState 8 p.start)

def guardWith (p : TapeMachine.Program) : TapeMachine.Program where
  states := 8+p.states
  start := writerState p.states (0 : Fin 8)
  transition q sym v :=
    if h : q.val < 8 then
      branchAction (writerState p.states) (onShape p) v (checker.transition ⟨q.val,h⟩ sym v)
    else
      let u : Fin p.states := ⟨q.val-8,by have bound := q.isLt; omega⟩
      branchAction (simState 8) Sum.inr v (p.transition u sym v)

theorem check_rule (p : TapeMachine.Program) (q : Fin 8) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (guardWith p).transition (writerState p.states q) sym v =
      branchAction (writerState p.states) (onShape p) v (checker.transition q sym v) := by
  rcases q with ⟨j,hj⟩
  simp only [guardWith,writerState,dite_eq_left hj]; rfl

theorem service_rule (p : TapeMachine.Program) (q : Fin p.states) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (guardWith p).transition (simState 8 q) sym v =
      branchAction (simState 8) Sum.inr v (p.transition q sym v) := by
  have miss : ¬ (simState 8 q).val < 8 := by change ¬ 8+q.val < 8; omega
  let u : Fin p.states := ⟨8+q.val-8,by have lim := q.isLt; omega⟩
  have same : u=q := Fin.ext (by change 8+q.val-8=q.val; omega)
  unfold guardWith
  dsimp only
  rw [dite_eq_right miss]
  change branchAction _ _ v (p.transition u sym v)=_
  rw [same]

theorem guard_pass (p : TapeMachine.Program) (w : TapeMachine.Word) :
    ∃ t h ip y m, h ≤ w.length+1 ∧ (accepts w .firstBinder []=true → ip=0 ∧ y=0 ∧ m=blank) ∧
      travelRun (guardWith p) w t (TapeMachine.initial (guardWith p)) =
        atCell (onShape p (accepts w .firstBinder [])) ip y t h m := by
  obtain ⟨t,h,ip,y,m,small,home,run⟩ := shape_total w
  rw [← initial_run] at run
  have clock : (travelRun checker w t (TapeMachine.initial checker)).clock=0+t := by
    rw [run,Nat.zero_add]; rfl
  have both := mapped_run checker (guardWith p) (writerState p.states) (onShape p) (check_rule p)
    w t (TapeMachine.initial checker) (Nat.zero_le _) (le_refl 1) clock
  rw [run] at both
  exact ⟨t,h,ip,y,m,small,home,both⟩

theorem guard_reject (p : TapeMachine.Program) (w : TapeMachine.Word) (bad : accepts w .firstBinder []=false) :
    ∃ t h, TapeMachine.Halts (guardWith p) w false t h ∧ h ≤ w.length+1 := by
  obtain ⟨t,h,ip,y,m,lim,_,run⟩ := guard_pass p w
  rw [initial_run,bad] at run
  refine ⟨t,h,?_,lim⟩
  unfold TapeMachine.Halts
  rw [run]
  exact ⟨rfl,rfl,rfl⟩

/-- Offset an independent computation by the clock and peak spent on validation. -/
def offset {k : Nat} (time high : Nat) (c : TapeMachine.Config k) : TapeMachine.Config k :=
  { c with clock := time+c.clock, peak := max high c.peak }

theorem offset_step (p : TapeMachine.Program) (w : TapeMachine.Word) (time high : Nat) (c : TapeMachine.Config p.states) :
    TapeMachine.tick p w (offset time high c)=offset time high (TapeMachine.tick p w c) := by
  rcases c with ⟨ctl,pos,x,m,tm,pk⟩
  cases ctl with
  | inr b => rfl
  | inl q =>
    simp only [TapeMachine.tick,offset]
    cases p.transition q (TapeMachine.scanInput w pos) (m x) <;>
      simp only [TapeMachine.perform,Nat.add_assoc,max_assoc]

theorem offset_run (p : TapeMachine.Program) (w : TapeMachine.Word) (time high n : Nat) (c : TapeMachine.Config p.states) :
    travelRun p w n (offset time high c)=offset time high (travelRun p w n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    change travelRun p w n (TapeMachine.tick p w (offset time high c)) =
      offset time high (travelRun p w n (TapeMachine.tick p w c))
    rw [offset_step]
    exact ih (TapeMachine.tick p w c)

theorem guard_accept (p : TapeMachine.Program) (w : TapeMachine.Word) (ok : accepts w .firstBinder []=true)
    (d z : Nat) (ans : Bool) (body : TapeMachine.Halts p w ans d z) :
    ∃ t h, h ≤ w.length+1 ∧ TapeMachine.Halts (guardWith p) w ans (t+d) (max h z) := by
  obtain ⟨t,h,i,y,m,small,home,run⟩ := guard_pass p w
  obtain ⟨rfl,rfl,rfl⟩ := home ok
  rw [ok] at run
  have safe := run_room (guardWith p) w t (TapeMachine.initial (guardWith p)) (le_refl 1)
  rw [run] at safe
  have one : 1 ≤ h := safe
  let first := offset t h (TapeMachine.initial p)
  have start : mapped (simState 8) (Sum.inr : Bool → Sum (Fin (8+p.states)) Bool) first =
      atCell (onShape p true) 0 0 t h blank := by
    change atCell (onShape p true) 0 0 (t+0) (max h 1) blank =
      atCell (onShape p true) 0 0 t h blank
    rw [Nat.add_zero,max_eq_left one]
  have tailRun : travelRun p w d first=offset t h (TapeMachine.after p w d) := by
    rw [show first=offset t h (TapeMachine.initial p) from rfl,offset_run,initial_run]
  obtain ⟨control,clock,peak⟩ := body
  have timing : (travelRun p w d first).clock=first.clock+d := by
    rw [tailRun]
    change t+(TapeMachine.after p w d).clock=(t+0)+d
    simp only [clock,Nat.add_zero]
  have lifted := mapped_run p (guardWith p) (simState 8) Sum.inr (service_rule p)
    w d first (Nat.zero_le _) (show 1 ≤ max h 1 from le_max_right _ _) timing
  let embed : TapeMachine.Config p.states → TapeMachine.Config (guardWith p).states :=
    mapped (simState 8) Sum.inr
  have handoff : travelRun (guardWith p) w t (TapeMachine.initial (guardWith p)) = embed first :=
    run.trans start.symm
  have service : travelRun (guardWith p) w d (embed first) =
      embed (offset t h (TapeMachine.after p w d)) :=
    lifted.trans (congrArg embed tailRun)
  have combined := travel_add (guardWith p) w t d (TapeMachine.initial (guardWith p))
  have finish : TapeMachine.after (guardWith p) w (t+d) =
      embed (offset t h (TapeMachine.after p w d)) :=
    (initial_run (guardWith p) w (t+d)).symm.trans
      (combined.trans ((congrArg (travelRun (guardWith p) w d) handoff).trans service))
  have terminal (c : TapeMachine.Config p.states) (hc : c.control = .inr ans) :
      (embed (offset t h c)).control = .inr ans := by
    rcases c with ⟨ctl,pos,x,tape,tm,pk⟩
    obtain rfl : ctl = Sum.inr ans := hc
    rfl
  refine ⟨t,h,small,?_,?_,?_⟩
  · exact (congrArg TapeMachine.Config.control finish).trans (terminal (TapeMachine.after p w d) control)
  · exact (congrArg TapeMachine.Config.clock finish).trans (congrArg (fun n : Nat => t+n) clock)
  · exact (congrArg TapeMachine.Config.peak finish).trans (congrArg (max h) peak)

theorem guarded_prenex {r : Nat} (want : Bool) (t : Suffix r 1) :
    let A := bindSyntax want (syntaxOf t)
    let w := Encoding.encodeFormula A
    ∃ time peak ans, TapeMachine.Halts (guardWith prenexMachine) w ans time peak ∧
      (ans=true ↔ Original.eval A emptyEnv) ∧ peak ≤ 5*2^(2^(2*w.length+8))+3*w.length+4 := by
  dsimp only
  obtain ⟨d,z,ans,body,truth,small⟩ := encoded_prenex want t
  obtain ⟨a,h,hi,run⟩ := guard_accept prenexMachine _ (encoded_accepts want t) d z ans body
  exact ⟨a+d,max h z,ans,run,truth,max_le (by omega) small⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape
