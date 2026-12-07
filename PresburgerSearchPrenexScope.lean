module

public import PresburgerSearchPrenexShape

/-! A restoring variable-scope pass for input with a prenex quantifier prefix. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope

def binderBit : Encoding.Token → Bool
  | .ex | .all => true
  | _ => false

/-- On a shaped matrix each run of indexStep tokens is a unary index.
The remaining budget must be positive even when the terminator is read. -/
def scan (B : Nat) : TapeMachine.Word → Nat → Bool
  | [], r => decide (0 < r)
  | t::ts, r => if r=0 then false else
      scan B ts (if t = .indexStep then r-1 else B)

def countFrom : TapeMachine.Word → Nat → Bool
  | [], B => scan B [] B
  | t::ts, B => if binderBit t then countFrom ts (B+1) else scan B (t::ts) B

theorem scan_index (B i : Nat) (tail : TapeMachine.Word) : ∀ r,
    scan B (Encoding.encodeIndex i ++ tail) r = (decide (i < r) && scan B tail B) := by
  induction i with
  | zero => intro r; cases r <;> simp [Encoding.encodeIndex,scan]
  | succ i ih => intro r; cases r <;> simp [Encoding.encodeIndex,scan,ih]

def termNeed {n : Nat} : Term n → Nat
  | .zero => 0
  | .var i => i.val+1
  | .succ a => termNeed a
  | .add a b => max (termNeed a) (termNeed b)

def matrixNeed {n : Nat} : Tree n → Nat
  | .atom a b => max (termNeed a) (termNeed b)
  | .neg a => matrixNeed a
  | .binary _ a b => max (matrixNeed a) (matrixNeed b)

theorem term_scan {n : Nat} (a : Term n) (B : Nat) (pos : 0 < B) : ∀ tail,
    scan B (Encoding.encodeTerm a ++ tail) B = (decide (termNeed a ≤ B) && scan B tail B) := by
  have nz : B ≠ 0 := by omega
  induction a with
  | zero => intro tail; simp [Encoding.encodeTerm,termNeed,scan,nz]
  | var i =>
    intro tail
    change (if B=0 then false else scan B (Encoding.encodeIndex i.val ++ tail) B) = _
    rw [ite_eq_right nz]
    exact scan_index B i.val tail B
  | succ a ih =>
    intro tail
    change (if B=0 then false else scan B (Encoding.encodeTerm a ++ tail) B) = _
    rw [ite_eq_right nz]
    exact ih tail
  | add a b ha hb =>
    intro tail
    by_cases left : termNeed a ≤ B <;> by_cases right : termNeed b ≤ B <;>
      simp [Encoding.encodeTerm,termNeed,scan,nz,List.append_assoc,ha,hb,max_le_iff,left,right]

theorem matrix_scan {n : Nat} (a : Tree n) (B : Nat) (pos : 0 < B) : ∀ tail,
    scan B (tokens a ++ tail) B = (decide (matrixNeed a ≤ B) && scan B tail B) := by
  have nz : B ≠ 0 := by omega
  induction a with
  | atom a b =>
    intro tail
    by_cases left : termNeed a ≤ B <;> by_cases right : termNeed b ≤ B <;>
      simp [tokens,Encoding.encodeFormula,matrixNeed,scan,nz,List.append_assoc,
        term_scan a B pos,term_scan b B pos,max_le_iff,left,right]
  | neg a ih =>
    intro tail
    change (if B=0 then false else scan B (tokens a ++ tail) B) = _
    rw [ite_eq_right nz]
    exact ih tail
  | binary op a b ha hb =>
    intro tail
    cases op <;> by_cases left : matrixNeed a ≤ B <;> by_cases right : matrixNeed b ≤ B <;>
      simp [tokens,Op.token,matrixNeed,scan,nz,List.append_assoc,ha,hb,max_le_iff,left,right]

theorem term_fits {n : Nat} (a : Term n) : termNeed a ≤ n := by
  induction a with
  | zero => exact Nat.zero_le _
  | var i => exact i.isLt
  | succ a ih => exact ih
  | add a b ha hb => exact max_le ha hb

theorem matrix_fits {n : Nat} (a : Tree n) : matrixNeed a ≤ n := by
  induction a with
  | atom a b => exact max_le (term_fits a) (term_fits b)
  | neg a ih => exact ih
  | binary op a b ha hb => exact max_le ha hb

theorem enter_matrix {n : Nat} (a : Tree n) (B : Nat) :
    countFrom (tokens a) B = scan B (tokens a) B := by
  cases a with
  | atom a b => rfl
  | neg a => rfl
  | binary op a b => cases op <;> rfl

theorem count_prefix (qs : List Bool) (w : TapeMachine.Word) (B : Nat) :
    countFrom (qs.map binderToken ++ w) B=countFrom w (B+qs.length) := by
  induction qs generalizing B with
  | nil => rfl
  | cons q qs ih =>
    change countFrom (binderToken q :: (qs.map binderToken ++ w)) B=_
    have step : countFrom (binderToken q :: (qs.map binderToken ++ w)) B=
        countFrom (qs.map binderToken ++ w) (B+1) := by cases q <;> rfl
    rw [step,ih]
    exact congrArg (countFrom w) (by simp only [List.length_cons]; omega)

/-- On a matrix encoded at any ambient arity, the physical prefix supplies
the actual scope. This includes matrices with indices beyond that prefix. -/
theorem prefix_scope {n : Nat} (qs : List Bool) (a : Tree n) (pos : 0 < qs.length) :
    countFrom (qs.map binderToken ++ tokens a) 0 = decide (matrixNeed a ≤ qs.length) := by
  rw [count_prefix,Nat.zero_add,enter_matrix]
  simpa [scan,pos] using matrix_scan a qs.length pos []

theorem suffix_scope {r n : Nat} (s : Suffix r n) : 0 < n → countFrom (stream s) n=true := by
  induction s with
  | matrix a =>
    intro pos
    rw [stream,enter_matrix]
    simpa [scan,pos,matrix_fits a] using matrix_scan a _ pos []
  | more want rest ih =>
    intro pos
    cases want <;> exact ih (by omega)

theorem encoded_scope {r : Nat} (want : Bool) (s : Suffix r 1) :
    countFrom (Encoding.encodeFormula (bindSyntax want (syntaxOf s))) 0=true := by
  rw [encoded_input]
  cases want <;> exact suffix_scope s (by decide)

def marks (B : Nat) : Memory := fun j => if 0 < j ∧ j ≤ B then some true else none

theorem marks_write (B : Nat) :
    SearchCounter.put (marks B) (B+1) (some true)=marks (B+1) := by
  funext j
  by_cases h : j=B+1
  · subst j; simp [SearchCounter.put,marks]
  · have eqv : j ≤ B+1 ↔ j ≤ B := by omega
    simp [SearchCounter.put,marks,h,eqv]

theorem marks_erase (B : Nat) :
    SearchCounter.put (marks (B+1)) (B+1) none=marks B := by
  funext j
  by_cases h : j=B+1
  · subst j; simp [SearchCounter.put,marks]
  · have eqv : j ≤ B+1 ↔ j ≤ B := by omega
    simp [SearchCounter.put,marks,h,eqv]

def sweepQ (ending : Bool) : Fin 7 := if ending then 5 else 3
def resumeQ (ending : Bool) : Fin 7 := if ending then 4 else 2
def sweep (ending : Bool) (v : Option Bool) : TapeMachine.Action 7 :=
  if v.isSome then .move (sweepQ ending) v .stay .right
  else .move (resumeQ ending) v .stay .left

def scopeMachine : TapeMachine.Program where
  states := 7
  start := 0
  transition q sym v := match q.val with
    | 0 => .move 1 v .right .right
    | 1 => match sym with
      | .token tok => if binderBit tok then .move 1 (some true) .right .right else .move 2 v .stay .left
      | _ => .move 2 v .stay .left
    | 2 =>
      if v.isSome then
        match sym with
        | .token tok => if tok = .indexStep then .move 2 v .right .left else .move 3 v .right .right
        | .rightEnd => .move 5 v .stay .right
        | _ => .halt false
      else .halt false
    | 3 => sweep false v
    | 4 => if v.isSome then .move 4 none .stay .left else .move 6 v .stay .stay
    | 5 => sweep true v
    | _ => if sym = .leftEnd then .halt true else .move 6 v .left .stay

/-- Acceptance restores the two heads and the entire blank tape. Rejection
only promises a halt and the common work-space bound. -/
def Stops (w : TapeMachine.Word) (cap : Nat) (q : Fin 7) (pos x : Nat) (m : Memory) (ans : Bool) : Prop :=
  ∀ tm pk, x+1 ≤ pk → pk ≤ cap → ∃ t h ip y u, h ≤ cap ∧
    (ans=true → ip=0 ∧ y=0 ∧ u=blank) ∧
    travelRun scopeMachine w t (atCell (.inl q) pos x tm pk m)=atCell (.inr ans) ip y (tm+t) h u

theorem stop_now (w : TapeMachine.Word) (cap : Nat) (q : Fin 7) (p x : Nat) (m : Memory) (b : Bool)
    (rule : scopeMachine.transition q (TapeMachine.scanInput w p) (m x)=.halt b)
    (home : b=true → p=0 ∧ x=0 ∧ m=blank) : Stops w cap q p x m b := by
  intro tm pk _ old
  refine ⟨1,pk,p,x,m,old,home,?_⟩
  rw [travel_one]
  change TapeMachine.perform w _ (scopeMachine.transition q (TapeMachine.scanInput w p) (m x))=_
  rw [rule]; rfl

theorem take_step (w : TapeMachine.Word) (cap : Nat) (q r : Fin 7) (p x dst y : Nat)
    (m u : Memory) (v : Option Bool) (di dw : TapeMachine.Motion) (ans : Bool)
    (rule : scopeMachine.transition q (TapeMachine.scanInput w p) (m x)=.move r v di dw)
    (ip : TapeMachine.shift p di=dst) (wp : TapeMachine.shift x dw=y)
    (fit : dst ≤ w.length+1) (space : y+1 ≤ cap) (write : SearchCounter.put m x v=u)
    (rest : Stops w cap r dst y u ans) : Stops w cap q p x m ans := by
  intro tm pk room old
  let high := max pk (y+1)
  obtain ⟨t,h,i,z,out,lim,home,run⟩ := rest (tm+1) high (le_max_right _ _) (max_le old space)
  have tick : TapeMachine.tick scopeMachine w (atCell (.inl q) p x tm pk m)=atCell (.inl r) dst y (tm+1) high u := by
    change TapeMachine.perform w _ (scopeMachine.transition q (TapeMachine.scanInput w p) (m x))=_
    rw [rule]
    change atCell (.inl r) (min (TapeMachine.shift p di) (w.length+1)) (TapeMachine.shift x dw)
      (tm+1) (max pk (TapeMachine.shift x dw+1)) (SearchCounter.put m x v)=_
    rw [ip,wp,min_eq_left fit,write]
  refine ⟨1+t,h,i,z,out,lim,home,?_⟩
  rw [← Nat.add_assoc tm 1 t]
  exact (travel_add scopeMachine w 1 t _).trans
    ((congrArg (travelRun scopeMachine w t) tick).trans run)

theorem return_home (w : TapeMachine.Word) (cap p : Nat) (fit : p ≤ w.length+1) (space : 1 ≤ cap) :
    Stops w cap 6 p 0 blank true := by
  induction p with
  | zero => exact stop_now w cap 6 0 0 blank true rfl (fun _ => ⟨rfl,rfl,rfl⟩)
  | succ p ih =>
    have away : TapeMachine.scanInput w (p+1) ≠ .leftEnd := by
      change (match w[p]? with | some t => TapeMachine.InputSymbol.token t | none => .rightEnd) ≠ _
      cases e : w[p]? <;> intro he <;> cases he
    refine take_step w cap 6 6 (p+1) 0 p 0 blank blank (blank 0) .left .stay true
      ?_ rfl rfl (by omega) space (SearchCounter.put_read _ _) (ih (by omega))
    exact ite_eq_right away

theorem marks_zero : marks 0=blank := by
  funext i
  have impossible : ¬ (0 < i ∧ i ≤ 0) := by omega
  change (if 0 < i ∧ i ≤ 0 then some true else none)=none
  exact ite_eq_right impossible

theorem clear_marks (w : TapeMachine.Word) (pos cap B : Nat)
    (fit : pos ≤ w.length+1) (space : B+2 ≤ cap) :
    Stops w cap 4 pos B (marks B) true := by
  induction B with
  | zero =>
    rw [marks_zero]
    exact take_step w cap 4 6 pos 0 pos 0 blank blank none .stay .stay true
      rfl rfl rfl fit (by omega) (SearchCounter.put_read _ _) (return_home w cap pos fit (by omega))
  | succ B ih =>
    have cell : marks (B+1) (B+1)=some true := by simp [marks]
    refine take_step w cap 4 4 pos (B+1) pos B _ _ none .stay .left true
      ?_ rfl rfl fit (by omega) (marks_erase B) (ih (by omega))
    rw [cell]; rfl

theorem sweep_rule (ending : Bool) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    scopeMachine.transition (sweepQ ending) sym v=sweep ending v := by cases ending <;> rfl

theorem restore_top (w : TapeMachine.Word) (pos cap B : Nat) (ending ans : Bool)
    (fit : pos ≤ w.length+1) (space : B+2 ≤ cap)
    (next : Stops w cap (resumeQ ending) pos B (marks B) ans) (gap x : Nat)
    (distance : x+gap=B+1) (positive : 0 < x) :
    Stops w cap (sweepQ ending) pos x (marks B) ans := by
  induction gap generalizing x with
  | zero =>
    have endPos : x=B+1 := by omega
    subst x
    have cell : marks B (B+1)=none := by simp [marks]
    refine take_step w cap _ _ pos (B+1) pos B _ _ (marks B (B+1)) .stay .left ans
      ?_ rfl rfl fit (by omega) (SearchCounter.put_read _ _) next
    rw [sweep_rule,cell]; rfl
  | succ n ih =>
    have within : x ≤ B := by omega
    have cell : marks B x=some true := by simp [marks,positive,within]
    refine take_step w cap _ _ pos x pos (x+1) _ _ (marks B x) .stay .right ans
      ?_ rfl rfl fit (by omega) (SearchCounter.put_read _ _) (ih (x+1) (by omega) (by omega))
    rw [sweep_rule,cell]; rfl

theorem matrix_run (w : TapeMachine.Word) (B cap : Nat) (space : B+2 ≤ cap) (ts : TapeMachine.Word) :
    ∀ p r, r ≤ B → Reads w p ts → p+ts.length=w.length+1 →
    Stops w cap 2 p r (marks B) (scan B ts r) := by
  induction ts with
  | nil =>
    intro p r within _ ending
    have ep : p=w.length+1 := by simpa using ending
    have seen : TapeMachine.scanInput w p=.rightEnd := by rw [ep]; simp [TapeMachine.scanInput]
    by_cases zr : r=0
    · subst r
      have cell : marks B 0=none := by simp [marks]
      exact stop_now w cap 2 p 0 _ false (by rw [cell]; rfl) (by simp)
    · have positive : 0 < r := by omega
      have cell : marks B r=some true := by simp [marks,positive,within]
      have yes : scan B [] r=true := by simp [scan,positive]
      rw [yes]
      have next := restore_top w p cap B true true ep.le space (clear_marks w p cap B ep.le space)
        (B-r) (r+1) (by omega) (by omega)
      refine take_step w cap 2 5 p r p (r+1) _ _ (marks B r) .stay .right true
        ?_ rfl rfl ep.le (by omega) (SearchCounter.put_read _ _) next
      rw [seen,cell]; rfl
  | cons tok ts ih =>
    intro p r within read ending
    obtain ⟨seen,fit,tail⟩ := read
    simp only [List.length_cons] at ending
    have tailEnd : (p+1)+ts.length=w.length+1 := by omega
    by_cases zr : r=0
    · subst r
      have cell : marks B 0=none := by simp [marks]
      change Stops w cap 2 p 0 (marks B) false
      exact stop_now w cap 2 p 0 (marks B) false (by rw [cell]; rfl) (by simp)
    · have positive : 0 < r := by omega
      have cell : marks B r=some true := by simp [marks,positive,within]
      by_cases step : tok=.indexStep
      · simp only [scan,ite_eq_right zr,ite_eq_left step]
        refine take_step w cap 2 2 p r (p+1) (r-1) _ _ (marks B r) .right .left _
          ?_ rfl rfl fit (by omega) (SearchCounter.put_read _ _) (ih _ _ (by omega) tail tailEnd)
        rw [seen,cell,step]; rfl
      · simp only [scan,ite_eq_right zr,ite_eq_right step]
        have next := restore_top w (p+1) cap B false (scan B ts B) fit space (ih _ B le_rfl tail tailEnd)
          (B-r) (r+1) (by omega) (by omega)
        refine take_step w cap 2 3 p r (p+1) (r+1) _ _ (marks B r) .right .right _
          ?_ rfl rfl fit (by omega) (SearchCounter.put_read _ _) next
        rw [seen,cell]
        cases tok <;> first | rfl | exact False.elim (step rfl)

theorem prefix_run (w : TapeMachine.Word) (cap : Nat) (ts : TapeMachine.Word) :
    ∀ p B, Reads w p ts → p+ts.length=w.length+1 → B+ts.length+2 ≤ cap →
    Stops w cap 1 p (B+1) (marks B) (countFrom ts B) := by
  induction ts with
  | nil =>
    intro p B read ending space
    have ep : p=w.length+1 := by simpa using ending
    have seen : TapeMachine.scanInput w p=.rightEnd := by rw [ep]; simp [TapeMachine.scanInput]
    refine take_step w cap 1 2 p (B+1) p B _ _ (marks B (B+1)) .stay .left _
      ?_ rfl rfl ep.le (by omega) (SearchCounter.put_read _ _)
      (matrix_run w B cap (by simpa using space) [] p B le_rfl read ending)
    rw [seen]; rfl
  | cons tok ts ih =>
    intro p B read ending space
    obtain ⟨seen,fit,tail⟩ := read
    have budget : B+(ts.length+1)+2 ≤ cap := space
    have tailEnd : (p+1)+ts.length=w.length+1 := by
      simp only [List.length_cons] at ending
      omega
    cases h : binderBit tok with
    | true =>
      simp only [countFrom,h,ite_true]
      refine take_step w cap 1 1 p (B+1) (p+1) ((B+1)+1) _ _ (some true) .right .right _
        ?_ rfl rfl fit (by omega) (marks_write B) (ih _ _ tail tailEnd (by omega))
      rw [seen]
      cases tok <;> first | rfl | cases h
    | false =>
      simp only [countFrom,h,Bool.false_eq_true,ite_false]
      refine take_step w cap 1 2 p (B+1) p B _ _ (marks B (B+1)) .stay .left _
        ?_ rfl rfl (by omega) (by omega) (SearchCounter.put_read _ _)
        (matrix_run w B cap (by omega) (tok::ts) p B le_rfl ⟨seen,fit,tail⟩ ending)
      rw [seen]
      cases tok <;> first | rfl | cases h

theorem scope_total (w : TapeMachine.Word) :
    ∃ t h ip y m, h ≤ w.length+2 ∧
      (countFrom w 0=true → ip=0 ∧ y=0 ∧ m=blank) ∧
      TapeMachine.after scopeMachine w t=atCell (.inr (countFrom w 0)) ip y t h m := by
  have rr : Reads w 1 w := by
    simpa only [List.nil_append,List.append_nil,List.length_nil] using reads_segment w [] []
  have body := prefix_run w (w.length+2) w 1 0 rr (by omega) (by omega)
  rw [marks_zero] at body
  have start := take_step w (w.length+2) 0 1 0 0 1 1 blank blank none .right .right
    _ rfl rfl rfl (by omega) (by omega) (SearchCounter.put_read _ _) body
  obtain ⟨t,h,ip,y,m,lim,home,run⟩ := start 0 1 (le_refl _) (by omega)
  change travelRun scopeMachine w t (TapeMachine.initial scopeMachine)=_ at run
  rw [initial_run,Nat.zero_add] at run
  exact ⟨t,h,ip,y,m,lim,home,run⟩

def onScope (p : TapeMachine.Program) : Bool → Sum (Fin (7+p.states)) Bool
  | false => .inr false
  | true => .inl (simState 7 p.start)

def scopeGuard (p : TapeMachine.Program) : TapeMachine.Program where
  states := 7+p.states
  start := writerState p.states (0 : Fin 7)
  transition q sym v :=
    if h : q.val < 7 then
      branchAction (writerState p.states) (onScope p) v (scopeMachine.transition ⟨q.val,h⟩ sym v)
    else
      let u : Fin p.states := ⟨q.val-7,by have bound := q.isLt; omega⟩
      branchAction (simState 7) Sum.inr v (p.transition u sym v)

theorem scope_rule (p : TapeMachine.Program) (q : Fin 7) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (scopeGuard p).transition (writerState p.states q) sym v =
      branchAction (writerState p.states) (onScope p) v (scopeMachine.transition q sym v) := by
  rcases q with ⟨j,hj⟩
  simp only [scopeGuard,writerState,dite_eq_left hj]; rfl

theorem scope_service_rule (p : TapeMachine.Program) (q : Fin p.states) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (scopeGuard p).transition (simState 7 q) sym v =
      branchAction (simState 7) Sum.inr v (p.transition q sym v) := by
  have miss : ¬ (simState 7 q).val < 7 := by change ¬ 7+q.val < 7; omega
  let u : Fin p.states := ⟨7+q.val-7,by have lim := q.isLt; omega⟩
  have same : u=q := Fin.ext (by change 7+q.val-7=q.val; omega)
  unfold scopeGuard
  dsimp only
  rw [dite_eq_right miss]
  change branchAction _ _ v (p.transition u sym v)=_
  rw [same]

theorem scope_pass (p : TapeMachine.Program) (w : TapeMachine.Word) :
    ∃ t h ip y m, h ≤ w.length+2 ∧ (countFrom w 0=true → ip=0 ∧ y=0 ∧ m=blank) ∧
      travelRun (scopeGuard p) w t (TapeMachine.initial (scopeGuard p)) =
        atCell (onScope p (countFrom w 0)) ip y t h m := by
  obtain ⟨t,h,ip,y,m,small,home,run⟩ := scope_total w
  rw [← initial_run] at run
  have clock : (travelRun scopeMachine w t (TapeMachine.initial scopeMachine)).clock=0+t := by
    rw [run,Nat.zero_add]; rfl
  have both := mapped_run scopeMachine (scopeGuard p) (writerState p.states) (onScope p) (scope_rule p)
    w t (TapeMachine.initial scopeMachine) (Nat.zero_le _) (le_refl 1) clock
  rw [run] at both
  exact ⟨t,h,ip,y,m,small,home,both⟩

theorem scope_reject (p : TapeMachine.Program) (w : TapeMachine.Word) (bad : countFrom w 0=false) :
    ∃ t h, TapeMachine.Halts (scopeGuard p) w false t h ∧ h ≤ w.length+2 := by
  obtain ⟨t,h,ip,y,m,lim,_,run⟩ := scope_pass p w
  rw [initial_run,bad] at run
  refine ⟨t,h,?_,lim⟩
  unfold TapeMachine.Halts
  rw [run]
  exact ⟨rfl,rfl,rfl⟩

theorem scope_accept (p : TapeMachine.Program) (w : TapeMachine.Word) (ok : countFrom w 0=true)
    (d z : Nat) (ans : Bool) (body : TapeMachine.Halts p w ans d z) :
    ∃ t h, h ≤ w.length+2 ∧ TapeMachine.Halts (scopeGuard p) w ans (t+d) (max h z) := by
  obtain ⟨t,h,i,y,m,small,home,run⟩ := scope_pass p w
  obtain ⟨rfl,rfl,rfl⟩ := home ok
  rw [ok] at run
  have safe := run_room (scopeGuard p) w t (TapeMachine.initial (scopeGuard p)) (le_refl 1)
  rw [run] at safe
  have one : 1 ≤ h := safe
  let first := offset t h (TapeMachine.initial p)
  have start : mapped (simState 7) (Sum.inr : Bool → Sum (Fin (7+p.states)) Bool) first =
      atCell (onScope p true) 0 0 t h blank := by
    change atCell (onScope p true) 0 0 (t+0) (max h 1) blank =
      atCell (onScope p true) 0 0 t h blank
    rw [Nat.add_zero,max_eq_left one]
  have tailRun : travelRun p w d first=offset t h (TapeMachine.after p w d) := by
    rw [show first=offset t h (TapeMachine.initial p) from rfl,offset_run,initial_run]
  obtain ⟨control,clock,peak⟩ := body
  have timing : (travelRun p w d first).clock=first.clock+d := by
    rw [tailRun]
    change t+(TapeMachine.after p w d).clock=(t+0)+d
    simp only [clock,Nat.add_zero]
  have lifted := mapped_run p (scopeGuard p) (simState 7) Sum.inr (scope_service_rule p)
    w d first (Nat.zero_le _) (show 1 ≤ max h 1 from le_max_right _ _) timing
  let embed : TapeMachine.Config p.states → TapeMachine.Config (scopeGuard p).states :=
    mapped (simState 7) Sum.inr
  have handoff : travelRun (scopeGuard p) w t (TapeMachine.initial (scopeGuard p)) = embed first :=
    run.trans start.symm
  have service : travelRun (scopeGuard p) w d (embed first) =
      embed (offset t h (TapeMachine.after p w d)) :=
    lifted.trans (congrArg embed tailRun)
  have combined := travel_add (scopeGuard p) w t d (TapeMachine.initial (scopeGuard p))
  have finish : TapeMachine.after (scopeGuard p) w (t+d) =
      embed (offset t h (TapeMachine.after p w d)) :=
    (initial_run (scopeGuard p) w (t+d)).symm.trans
      (combined.trans ((congrArg (travelRun (scopeGuard p) w d) handoff).trans service))
  have terminal (c : TapeMachine.Config p.states) (hc : c.control = .inr ans) :
      (embed (offset t h c)).control = .inr ans := by
    rcases c with ⟨ctl,pos,x,tape,tm,pk⟩
    obtain rfl : ctl = Sum.inr ans := hc
    rfl
  refine ⟨t,h,small,?_,?_,?_⟩
  · exact (congrArg TapeMachine.Config.control finish).trans (terminal (TapeMachine.after p w d) control)
  · exact (congrArg TapeMachine.Config.clock finish).trans (congrArg (fun n : Nat => t+n) clock)
  · exact (congrArg TapeMachine.Config.peak finish).trans (congrArg (max h) peak)

def validated (p : TapeMachine.Program) := PrenexShape.guardWith (scopeGuard p)

theorem validation_reject (p : TapeMachine.Program) (w : TapeMachine.Word)
    (invalid : (accepts w .firstBinder [] && countFrom w 0)=false) :
    ∃ t h, TapeMachine.Halts (validated p) w false t h ∧ h ≤ w.length+2 := by
  cases shape : accepts w .firstBinder [] with
  | false =>
    obtain ⟨t,h,run,small⟩ := PrenexShape.guard_reject (scopeGuard p) w shape
    exact ⟨t,h,run,by omega⟩
  | true =>
    have bad : countFrom w 0=false := by simpa [shape] using invalid
    obtain ⟨d,z,run,small⟩ := scope_reject p w bad
    obtain ⟨t,h,lim,joined⟩ := PrenexShape.guard_accept (scopeGuard p) w shape d z false run
    exact ⟨t+d,max h z,joined,max_le (by omega) small⟩

theorem validated_prenex {r : Nat} (want : Bool) (s : Suffix r 1) :
    let A := bindSyntax want (syntaxOf s)
    let w := Encoding.encodeFormula A
    ∃ time peak ans, TapeMachine.Halts (validated prenexMachine) w ans time peak ∧
      (ans=true ↔ Original.eval A emptyEnv) ∧ peak ≤ 5*2^(2^(2*w.length+8))+3*w.length+4 := by
  dsimp only
  obtain ⟨d,z,b,run,truth,small⟩ := encoded_prenex want s
  obtain ⟨a,h,lim,checked⟩ := scope_accept prenexMachine _ (encoded_scope want s) d z b run
  obtain ⟨t,k,bound,linked⟩ := PrenexShape.guard_accept _ _ (encoded_accepts want s) (a+d) (max h z) b checked
  exact ⟨t+(a+d),max k (max h z),b,linked,truth,max_le (by omega) (max_le (by omega) small)⟩

/-- Consume precisely the typed objects pending on the shape stack. -/
def HasTail (n : Nat) : List Bool → TapeMachine.Word → Prop
  | [], w => w=[]
  | true::slots, w => ∃ (a : Term n) (rest : TapeMachine.Word), w=Encoding.encodeTerm a ++ rest ∧ HasTail n slots rest
  | false::slots, w => ∃ (a : Tree n) (rest : TapeMachine.Word), w=tokens a ++ rest ∧ HasTail n slots rest

theorem take_binary {n : Nat} (op : Op) (slots : List Bool) (w : TapeMachine.Word)
    (pair : HasTail n (false::false::slots) w) : HasTail n (false::slots) (op.token::w) := by
  obtain ⟨a,v,ha,next⟩ := pair
  obtain ⟨b,z,hb,done⟩ := next
  exact ⟨.binary op a b,z,by simp [tokens,ha,hb,List.append_assoc],done⟩

theorem scan_next (B : Nat) (ts : TapeMachine.Word) (r : Nat) (tok : Encoding.Token)
    (ordinary : tok ≠ .indexStep) (yes : scan B (tok::ts) r=true) : scan B ts B=true := by
  cases r with
  | zero => simp [scan] at yes
  | succ r => simpa [scan,ordinary] using yes

theorem reconstruct (B : Nat) (w : TapeMachine.Word) : ∀ slots,
    (accepts w .term slots=true → scan B w B=true → HasTail B (true::slots) w) ∧
    (accepts w .formula slots=true → scan B w B=true → HasTail B (false::slots) w) ∧
    (∀ r, accepts w .index slots=true → scan B w r=true →
      ∃ i rest, i < r ∧ w=Encoding.encodeIndex i ++ rest ∧ HasTail B slots rest) := by
  induction w with
  | nil =>
    intro slots
    simp [accepts]
  | cons tok ts ih =>
    intro slots
    have resume (sh : remaining slots ts=true) (sc : scan B ts B=true) : HasTail B slots ts := by
      cases slots with
      | nil =>
        change ts=[]
        change ts.isEmpty=true at sh
        cases ts with
        | nil => rfl
        | cons t ts => cases sh
      | cons b bs =>
        cases b with
        | false => exact (ih bs).2.1 sh sc
        | true => exact (ih bs).1 sh sc
    refine ⟨?_,?_,?_⟩
    · intro sh sc
      cases tok with
      | zero =>
        exact ⟨.zero,ts,rfl,resume sh (scan_next B ts B .zero (by decide) sc)⟩
      | var =>
        obtain ⟨i,z,lt,word,rest⟩ := (ih slots).2.2 B sh (scan_next B ts B .var (by decide) sc)
        exact ⟨.var ⟨i,lt⟩,z,by simp [Encoding.encodeTerm,word],rest⟩
      | succ =>
        obtain ⟨a,z,word,rest⟩ := (ih slots).1 sh (scan_next B ts B .succ (by decide) sc)
        exact ⟨.succ a,z,by simp [Encoding.encodeTerm,word],rest⟩
      | add =>
        obtain ⟨a,v,ha,next⟩ := (ih (true::slots)).1 sh (scan_next B ts B .add (by decide) sc)
        obtain ⟨b,z,hb,done⟩ := next
        exact ⟨.add a b,z,by simp [Encoding.encodeTerm,ha,hb,List.append_assoc],done⟩
      | indexStep | indexEnd | eq | neg | conj | disj | imp | iff | ex | all =>
        simp [accepts,command] at sh
    · intro sh sc
      cases tok with
      | eq =>
        obtain ⟨a,v,ha,next⟩ := (ih (true::slots)).1 sh (scan_next B ts B .eq (by decide) sc)
        obtain ⟨b,z,hb,done⟩ := next
        exact ⟨.atom a b,z,by simp [tokens,Encoding.encodeFormula,ha,hb,List.append_assoc],done⟩
      | neg =>
        obtain ⟨a,z,word,rest⟩ := (ih slots).2.1 sh (scan_next B ts B .neg (by decide) sc)
        exact ⟨.neg a,z,by simp [tokens,word],rest⟩
      | conj => exact take_binary .conj slots ts ((ih (false::slots)).2.1 sh (scan_next B ts B .conj (by decide) sc))
      | disj => exact take_binary .disj slots ts ((ih (false::slots)).2.1 sh (scan_next B ts B .disj (by decide) sc))
      | imp => exact take_binary .imp slots ts ((ih (false::slots)).2.1 sh (scan_next B ts B .imp (by decide) sc))
      | iff => exact take_binary .iff slots ts ((ih (false::slots)).2.1 sh (scan_next B ts B .iff (by decide) sc))
      | zero | var | indexStep | indexEnd | succ | add | ex | all =>
        simp [accepts,command,formulaCommand] at sh
    · intro r sh sc
      cases r with
      | zero => simp [scan] at sc
      | succ r =>
        cases tok with
        | indexStep =>
          have down : scan B ts r=true := by simpa [scan] using sc
          obtain ⟨i,z,lt,word,done⟩ := (ih slots).2.2 r sh down
          exact ⟨i+1,z,by omega,by simp [Encoding.encodeIndex,word],done⟩
        | indexEnd => exact ⟨0,ts,by omega,rfl,resume sh (scan_next B ts (r+1) .indexEnd (by decide) sc)⟩
        | zero | var | succ | add | eq | neg | conj | disj | imp | iff | ex | all =>
          simp [accepts,command] at sh

/-- Reconstruct the dependent suffix used by the existing search. -/
theorem build_suffix (w : TapeMachine.Word) (n : Nat)
    (sh : accepts w .binders []=true) (sc : countFrom w n=true) :
    ∃ (r : Nat) (s : Suffix r n), w=stream s := by
  induction w generalizing n with
  | nil => simp [accepts] at sh
  | cons tok ts ih =>
    by_cases bound : binderBit tok=true
    · have head : ∃ b, tok=binderToken b := by
        cases tok <;> first | exact ⟨true,rfl⟩ | exact ⟨false,rfl⟩ | simp [binderBit] at bound
      obtain ⟨b,rfl⟩ := head
      have ss : accepts ts .binders []=true := by cases b <;> exact sh
      have cc : countFrom ts (n+1)=true := by cases b <;> exact sc
      obtain ⟨r,s,word⟩ := ih (n+1) ss cc
      exact ⟨r+1,.more b s,congrArg (List.cons (binderToken b)) word⟩
    · have ss : accepts (tok::ts) .formula []=true := by
        cases tok <;> first | exact sh | simp [binderBit] at bound
      have cc : scan n (tok::ts) n=true := by simpa only [countFrom,ite_eq_right bound] using sc
      obtain ⟨a,z,word,done⟩ := (reconstruct n (tok::ts) []).2.1 ss cc
      have hz : z=[] := done
      exact ⟨0,.matrix a,by simpa [hz,stream] using word⟩

def WellFormed (w : TapeMachine.Word) : Prop :=
  ∃ (b : Bool) (r : Nat) (s : Suffix r 1), w=Encoding.encodeFormula (bindSyntax b (syntaxOf s))

theorem validation_iff (w : TapeMachine.Word) :
    (accepts w .firstBinder [] && countFrom w 0)=true ↔ WellFormed w := by
  constructor
  · intro yes
    have both : accepts w .firstBinder []=true ∧ countFrom w 0=true := by simpa only [Bool.and_eq_true] using yes
    obtain ⟨sh,sc⟩ := both
    cases w with
    | nil => simp [accepts] at sh
    | cons tok ts =>
      have head : ∃ b, tok=binderToken b := by
        cases tok <;> first | exact ⟨true,rfl⟩ | exact ⟨false,rfl⟩ | simp [accepts,command] at sh
      obtain ⟨b,rfl⟩ := head
      have ss : accepts ts .binders []=true := by cases b <;> exact sh
      have cc : countFrom ts 1=true := by cases b <;> exact sc
      obtain ⟨r,s,word⟩ := build_suffix ts 1 ss cc
      exact ⟨b,r,s,by rw [encoded_input]; exact congrArg (List.cons (binderToken b)) word⟩
  · rintro ⟨b,r,s,rfl⟩
    simp only [encoded_accepts,encoded_scope,Bool.true_and]

/-- Total decision of the true, nonempty closed prenex fragment on all token
words. Every word outside the fragment is rejected before search. -/
theorem decide_fragment (w : TapeMachine.Word) :
    ∃ time peak ans, TapeMachine.Halts (validated prenexMachine) w ans time peak ∧
      peak ≤ 5*2^(2^(2*w.length+8))+3*w.length+4 ∧
      (ans=true ↔ ∃ (b : Bool) (r : Nat) (s : Suffix r 1),
        w=Encoding.encodeFormula (bindSyntax b (syntaxOf s)) ∧ Original.eval (bindSyntax b (syntaxOf s)) emptyEnv) := by
  by_cases good : WellFormed w
  · obtain ⟨b,r,s,rfl⟩ := good
    obtain ⟨t,h,ans,run,truth,space⟩ := validated_prenex b s
    refine ⟨t,h,ans,run,space,?_⟩
    constructor
    · intro yes
      exact ⟨b,r,s,rfl,truth.mp yes⟩
    · rintro ⟨v,d,u,word,holds⟩
      have same : bindSyntax b (syntaxOf s)=bindSyntax v (syntaxOf u) :=
        Encoding.encodeFormula_injective word
      apply truth.mpr
      exact (congrArg (fun f => Original.eval f emptyEnv) same).mpr holds
  · have bad : (accepts w .firstBinder [] && countFrom w 0)=false := by
      cases h : (accepts w .firstBinder [] && countFrom w 0) with
      | false => rfl
      | true => exact False.elim (good ((validation_iff w).mp h))
    obtain ⟨t,h,run,small⟩ := validation_reject prenexMachine w bad
    refine ⟨t,h,false,run,by omega,?_⟩
    constructor
    · intro impossible; cases impossible
    · rintro ⟨b,r,s,word,_⟩
      exact False.elim (good ⟨b,r,s,word⟩)

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope
