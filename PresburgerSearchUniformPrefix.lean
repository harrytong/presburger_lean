module

public import PresburgerSearchQuantifierPrefix

/-! Input-driven search for nonempty maximal quantifier prefixes. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix

abbrev Register := Fin 25
def reg (p : TapeMachine.Program) := writerState (n:=25) p.states
def report (b : Bool) : Register := if b then 3 else 2
def returning (b : Bool) : Register := if b then 5 else 4
def finish (b : Bool) : Register := if b then 8 else 7
def exitTo (p : TapeMachine.Program) (r : Register) : Sum (Fin (25+p.states)) Bool := .inl (reg p r)

def walkBank (p : TapeMachine.Program) (r : Fin 2) := reg p (⟨9+r.val,by have h := r.isLt; omega⟩ : Register)
def countBank (p : TapeMachine.Program) (r : Fin 4) := reg p (⟨11+r.val,by have h := r.isLt; omega⟩ : Register)
def cleanBank (p : TapeMachine.Program) (r : Fin 10) := reg p (⟨15+r.val,by have h := r.isLt; omega⟩ : Register)

def counterExit (p : TapeMachine.Program) (b : Bool) := exitTo p (if b then 0 else 6)
def leafExit' (p : TapeMachine.Program) (b : Bool) := exitTo p (report b)

def dispatchTable (p : TapeMachine.Program) (r : Register) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    TapeMachine.Action (25+p.states) :=
  let go := fun (s : Register) (di : TapeMachine.Motion) => TapeMachine.Action.move (reg p s) v di .stay
  let verdict := fun (b : Bool) =>
    if polarity sym b then go (returning b) .left else go 11 .stay
  let ascend := fun (b : Bool) =>
    if isBinder sym then TapeMachine.Action.move (cleanBank p (slotFor b 0)) v .stay .stay
    else go (finish b) .right
  match r.val with
  | 0 => go 1 .right
  | 1 => if isBinder sym then go 9 .stay else .move (simState 25 p.start) v .left .stay
  | 2 => verdict false
  | 3 => verdict true
  | 4 => ascend false
  | 5 => ascend true
  | 6 => go (returning (polarity sym false)) .left
  | 7 => .halt false
  | 8 => .halt true
  | 9 => branchAction (walkBank p) (fun _ => exitTo p 0) v (walker.transition (0 : Fin 2) sym v)
  | 10 => branchAction (walkBank p) (fun _ => exitTo p 0) v (walker.transition (1 : Fin 2) sym v)
  | 11 => branchAction (countBank p) (counterExit p) v (SearchCounter.machine.transition (0 : Fin 4) sym v)
  | 12 => branchAction (countBank p) (counterExit p) v (SearchCounter.machine.transition (1 : Fin 4) sym v)
  | 13 => branchAction (countBank p) (counterExit p) v (SearchCounter.machine.transition (2 : Fin 4) sym v)
  | 14 => branchAction (countBank p) (counterExit p) v (SearchCounter.machine.transition (3 : Fin 4) sym v)
  | 15 => branchAction (cleanBank p) (leafExit' p) v (cleanerProgram.transition (0 : Fin 10) sym v)
  | 16 => branchAction (cleanBank p) (leafExit' p) v (cleanerProgram.transition (1 : Fin 10) sym v)
  | 17 => branchAction (cleanBank p) (leafExit' p) v (cleanerProgram.transition (2 : Fin 10) sym v)
  | 18 => branchAction (cleanBank p) (leafExit' p) v (cleanerProgram.transition (3 : Fin 10) sym v)
  | 19 => branchAction (cleanBank p) (leafExit' p) v (cleanerProgram.transition (4 : Fin 10) sym v)
  | 20 => branchAction (cleanBank p) (leafExit' p) v (cleanerProgram.transition (5 : Fin 10) sym v)
  | 21 => branchAction (cleanBank p) (leafExit' p) v (cleanerProgram.transition (6 : Fin 10) sym v)
  | 22 => branchAction (cleanBank p) (leafExit' p) v (cleanerProgram.transition (7 : Fin 10) sym v)
  | 23 => branchAction (cleanBank p) (leafExit' p) v (cleanerProgram.transition (8 : Fin 10) sym v)
  | _ => branchAction (cleanBank p) (leafExit' p) v (cleanerProgram.transition (9 : Fin 10) sym v)

def controller (p : TapeMachine.Program) : TapeMachine.Program where
  states := 25+p.states
  start := reg p 0
  transition q sym v :=
    if h : q.val < 25 then dispatchTable p ⟨q.val,h⟩ sym v
    else branchAction (simState 25) (leafExit' p) v (p.transition ⟨q.val-25,by have lim := q.isLt; omega⟩ sym v)

def machine := controller body
theorem state_count : machine.states=25+body.states := rfl

theorem reg_rule (p : TapeMachine.Program) (r : Register) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (controller p).transition (reg p r) sym v=dispatchTable p r sym v := by
  simp only [controller,reg,writerState,dite_eq_left r.isLt]

theorem matrix_rule (p : TapeMachine.Program) (q : Fin p.states) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (controller p).transition (simState 25 q) sym v=branchAction (simState 25) (leafExit' p) v (p.transition q sym v) := by
  have far : ¬ (simState 25 q).val < 25 := by change ¬ 25+q.val < 25; omega
  let u : Fin p.states := ⟨25+q.val-25,by have h := q.isLt; omega⟩
  have eqn : u=q := Fin.ext (by change 25+q.val-25=q.val; omega)
  simp only [controller,dite_eq_right far]
  change branchAction _ _ v (p.transition u sym v)=_
  rw [eqn]

theorem walk_rule (p : TapeMachine.Program) (r : Fin 2) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (controller p).transition (walkBank p r) sym v=branchAction (walkBank p) (fun _ => exitTo p 0) v (walker.transition r sym v) := by
  unfold walkBank at *
  rw [reg_rule]
  fin_cases r <;> rfl

theorem count_rule (p : TapeMachine.Program) (r : Fin 4) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (controller p).transition (countBank p r) sym v=branchAction (countBank p) (counterExit p) v (SearchCounter.machine.transition r sym v) := by
  unfold countBank at *
  rw [reg_rule]
  fin_cases r <;> rfl

theorem clean_rule (p : TapeMachine.Program) (r : Fin 10) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (controller p).transition (cleanBank p r) sym v=branchAction (cleanBank p) (leafExit' p) v (cleanerProgram.transition r sym v) := by
  unfold cleanBank at *
  rw [reg_rule]
  fin_cases r <;> rfl

abbrev pc (r : Register) := exitTo body r

theorem hop (w : TapeMachine.Word) (cap pos dst x : Nat) (m : Memory) (r : Register)
    (z : Fin machine.states) (di : TapeMachine.Motion)
    (rule : dispatchTable body r (TapeMachine.scanInput w pos) (m x)=.move z (m x) di .stay)
    (addr : TapeMachine.shift pos di=dst) (fit : dst ≤ w.length+1) :
    Route machine w cap (pc r) pos x m (.inl z) dst x m := by
  intro tm pk room old
  refine ⟨1,pk,room,old,?_⟩
  rw [travel_one]
  change TapeMachine.perform w _ ((controller body).transition (reg body r) (TapeMachine.scanInput w pos) (m x))=_
  rw [reg_rule,rule]
  change atCell (.inl z) (min (TapeMachine.shift pos di) (w.length+1)) x (tm+1) (max pk (x+1))
    (SearchCounter.put m x (m x))=_
  rw [addr,min_eq_left fit,max_eq_left room,SearchCounter.put_read]

theorem inspect_next (w : TapeMachine.Word) (cap pos x : Nat) (m : Memory) (fit : pos+1 ≤ w.length+1) :
    Route machine w cap (pc 0) pos x m (pc 1) (pos+1) x m :=
  hop w cap pos _ x m 0 _ .right rfl rfl fit

theorem matrix_head {n : Nat} (w : TapeMachine.Word) (pos : Nat) (t : Tree n)
    (read : Reads w pos (tokens t)) : isBinder (TapeMachine.scanInput w pos)=false := by
  cases t with
  | atom a b =>
    have e : TapeMachine.scanInput w pos=.token .eq := read.1
    rw [e]; rfl
  | neg a =>
    have e : TapeMachine.scanInput w pos=.token .neg := read.1
    rw [e]; rfl
  | binary op a b =>
    have e : TapeMachine.scanInput w pos=.token op.token := read.1
    rw [e]; cases op <;> rfl

theorem leaf_path (w : TapeMachine.Word) (cap pos x : Nat) (m : Memory) (ans : Bool)
    (fit : pos+1 ≤ w.length+1) (leaf : isBinder (TapeMachine.scanInput w (pos+1))=false)
    (call : Call body w cap x m pos pos ans) :
    Route machine w cap (pc 0) pos x m (pc (report ans)) pos x m := by
  have startFit : pos ≤ w.length+1 := by omega
  have one := hop w cap (pos+1) pos x m 1 (simState 25 body.start) .left (by
    change (if isBinder (TapeMachine.scanInput w (pos+1)) then
      TapeMachine.Action.move (reg body 9) (m x) .stay .stay
      else TapeMachine.Action.move (simState 25 body.start) (m x) .left .stay)=_
    rw [leaf]; rfl) rfl startFit
  have run := lift_route (host:=machine) (a:=body) (simState 25) (leafExit' body) (matrix_rule body) startFit
    (show Route body w cap _ pos x m (.inr ans) pos x m from call)
  exact follow (inspect_next w cap pos x m fit) (follow one run)

theorem enter_child (w : TapeMachine.Word) (cap pos g : Nat) (m : Memory) (bs : List Bool) (child : Bool)
    (fit : pos+1 ≤ w.length+1) (seen : TapeMachine.scanInput w (pos+1)=.token (binderToken child))
    (field : SearchCounter.Field m (g+1) bs) (space : g+1+bs.length+1 ≤ cap) :
    Route machine w cap (pc 0) pos g m (pc 0) (pos+1) (g+1+bs.length) m := by
  have one := hop w cap (pos+1) (pos+1) g m 1 (walkBank body walker.start) .stay
    (by rw [seen]; cases child <;> rfl) rfl fit
  have walk := forward_segment w (pos+1) g cap m bs fit field space
  have sub := lift_route (host:=machine) (a:=walker) (walkBank body) (fun _ => pc 0) (walk_rule body) fit
    (show Route walker w cap _ (pos+1) g m (.inr true) (pos+1) (g+1+bs.length) m from walk)
  exact follow (inspect_next w cap pos g m fit) (follow one sub)

theorem clean_child (w : TapeMachine.Word) (cap pos g : Nat) (base dirty : Memory)
    (parent bits : List Bool) (want ans : Bool)
    (seen : TapeMachine.scanInput w pos=.token (binderToken want)) (fit : pos ≤ w.length+1)
    (gate : base g=none) (field : SearchCounter.Field base (g+1) parent) :
    let c := g+parent.length+1
    Outside dirty base c bits.length → SearchCounter.Field base (c+1) (List.replicate bits.length false) →
    SearchCounter.Field dirty (c+1) bits → c+bits.length+2 ≤ cap →
    Route machine w cap (pc (returning ans)) pos c dirty (pc (report ans)) pos g base := by
  dsimp only
  intro ext zeros digits space
  let c := g+parent.length+1
  have one := hop w cap pos pos c dirty (returning ans) (cleanBank body (slotFor ans 0)) .stay
    (by rw [seen]; cases want <;> cases ans <;> rfl) rfl fit
  apply follow one
  intro tm pk room old
  have run := cleanup ans w base dirty g pos tm pk parent bits fit gate field ext zeros digits room
  let initial := atCell (n:=10) (.inl (slotFor ans 0)) pos c tm pk dirty
  let cost := 2*bits.length+parent.length+5
  have linked := mapped_run cleanerProgram machine (cleanBank body) (leafExit' body) (clean_rule body)
    w cost initial fit room (congrArg TapeMachine.Config.clock run)
  change travelRun cleanerProgram w cost initial=_ at run
  rw [run] at linked
  refine ⟨cost,max pk (c+bits.length+2),?_,max_le old space,linked⟩
  exact (show g+1 ≤ pk by dsimp only [c] at room; omega).trans (le_max_left _ _)

theorem advance_counter (w : TapeMachine.Word) (pos g cap : Nat) (bs : List Bool) (m : Memory)
    (fit : pos ≤ w.length+1) (gate : m g=none) (field : SearchCounter.Field m (g+1) bs)
    (space : g+bs.length+2 ≤ cap) :
    Route machine w cap (pc 11) pos g m (counterExit body (SearchCounter.more bs)) pos g
      (fillWord m (g+1) (SearchCounter.successor bs)) := by
  intro tm pk room old
  obtain ⟨u,run,out,ext⟩ := SearchCounter.counter_cycle w bs m g pos tm pk fit gate field
  rw [← counter_agrees] at run
  have linked := mapped_run SearchCounter.machine machine (countBank body) (counterExit body) (count_rule body)
    w _ (beginAt SearchCounter.machine pos g tm pk m) fit room (congrArg TapeMachine.Config.clock run)
  change travelRun machine w _ _=mapped (countBank body) (counterExit body)
    (travelRun SearchCounter.machine w _ (SearchCounter.frame (.inl SearchCounter.machine.start) pos g tm pk m)) at linked
  rw [run] at linked
  have len := SearchCounter.successor_length bs
  have canon := set_digit_field (SearchCounter.successor bs) m u g out
    (by rw [len]; exact field_end m _ bs field) (by simpa only [len,Outside] using ext)
  refine ⟨2*SearchCounter.trailing bs+3,max pk (g+SearchCounter.trailing bs+2),room.trans (le_max_left _ _),
    max_le old (by have lim := SearchCounter.trailing_le bs; omega),?_⟩
  rw [canon] at linked
  exact linked

/-- Contract at the entry and verdict registers for one candidate. -/
def Candidate (w : TapeMachine.Word) (cap pos g k : Nat) (base : Memory) (test : Nat → Bool) : Prop :=
  ∀ (bs : List Bool) (m : Memory), bs.length=k → Outside m base g k → m g=none →
    SearchCounter.Field m (g+1) bs →
    Route machine w cap (pc 0) pos g m (pc (report (test (SearchCounter.number bs)))) pos g m

theorem miss_rule (p : TapeMachine.Program) (want b : Bool) (v : Option Bool) (ne : b ≠ want) :
    dispatchTable p (report b) (.token (binderToken want)) v =
      TapeMachine.Action.move (reg p 11) v .stay .stay := by
  cases b <;> cases want <;> first | rfl | exact False.elim (ne rfl)

theorem enumerate_field (w : TapeMachine.Word) (prev g k cap : Nat) (base : Memory) (test : Nat → Bool)
    (want : Bool) (seen : TapeMachine.scanInput w (prev+1)=.token (binderToken want))
    (fit : prev+1 ≤ w.length+1) (space : g+k+2 ≤ cap)
    (step : Candidate w cap (prev+1) g k base test) (fuel : Nat) :
    ∀ (bs : List Bool) (m : Memory), bs.length=k → SearchCounter.number bs+(fuel+1)=2^k →
      Outside m base g k → m g=none → SearchCounter.Field m (g+1) bs →
      ∃ u bits ans, Outside u base g k ∧ (bits : List Bool).length=k ∧ SearchCounter.Field u (g+1) bits ∧
        (ans=want ↔ Hit want test (SearchCounter.number bs) (2^k)) ∧
        Route machine w cap (pc 0) (prev+1) g m (pc (returning ans)) prev g u := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro bs m len left ext gate field
    let b := test (SearchCounter.number bs)
    have call := step bs m len ext gate field
    have backFit : prev ≤ w.length+1 := by omega
    by_cases hit : b=want
    · have one := hop w cap (prev+1) prev g m (report b) (reg body (returning want)) .left
        (by rw [seen,hit]; cases want <;> rfl) rfl backFit
      exact ⟨m,bs,want,ext,len,field,iff_of_true rfl ⟨_,le_rfl,by omega,hit⟩,follow call one⟩
    · have one := hop w cap (prev+1) (prev+1) g m (report b) (reg body 11) .stay
        (by rw [seen]; exact miss_rule body want b (m g) hit)
        rfl fit
      have count := advance_counter w (prev+1) g cap bs m fit gate field (by omega)
      let next := SearchCounter.successor bs
      let u := fillWord m (g+1) next
      have size : next.length=k := (SearchCounter.successor_length bs).trans len
      have digits : SearchCounter.Field u (g+1) next := fill_field next m _ (by rw [size,← len]; exact field_end m _ bs field)
      have fixed : Outside u base g k := fun i hi =>
        (fill_outside next m (g+1) i (by simpa only [size] using hi)).trans (ext i hi)
      have guardCell : u g=none := (fill_outside next m (g+1) g (Or.inl (by omega))).trans gate
      cases more : SearchCounter.more bs with
      | false =>
        rw [more] at count
        have stop := hop w cap (prev+1) prev g u 6 (reg body (returning (!want))) .left
          (by rw [seen]; cases want <;> rfl) rfl backFit
        have atEnd := ((SearchCounter.increment_value bs).2 more).1
        rw [len] at atEnd
        have noHit : ¬ Hit want test (SearchCounter.number bs) (2^k) := by
          rintro ⟨x,lo,lt,yes⟩
          have lastIndex : x = SearchCounter.number bs := by omega
          rw [lastIndex] at yes
          exact hit yes
        exact ⟨u,next,!want,fixed,size,digits,iff_of_false (by cases want <;> decide) noHit,
          follow call (follow one (follow count stop))⟩
      | true =>
        rw [more] at count
        have lt := (SearchCounter.more_iff bs).mp more
        rw [len] at lt
        have inc : SearchCounter.number next=SearchCounter.number bs+1 := (SearchCounter.increment_value bs).1 more
        obtain ⟨u',bits,ans,keep,width,shape,found,run⟩ := ih (fuel-1) (by omega) next u size (by omega)
          fixed guardCell digits
        rw [inc] at found
        exact ⟨u',bits,ans,keep,width,shape,found.trans (skip_miss want test _ _ hit),
          follow call (follow one (follow count run))⟩

theorem enumerate_zero (w : TapeMachine.Word) (prev g k cap : Nat) (base : Memory) (test : Nat → Bool)
    (want : Bool) (seen : TapeMachine.scanInput w (prev+1)=.token (binderToken want))
    (fit : prev+1 ≤ w.length+1) (space : g+k+2 ≤ cap)
    (step : Candidate w cap (prev+1) g k base test) (gate : base g=none)
    (zero : SearchCounter.Field base (g+1) (List.replicate k false)) :
    ∃ u bits, Outside u base g k ∧ (bits : List Bool).length=k ∧ SearchCounter.Field u (g+1) bits ∧
      Route machine w cap (pc 0) (prev+1) g base (pc (returning (quantify want k test))) prev g u := by
  have positive : 0 < (2:Nat)^k := by positivity
  obtain ⟨u,bits,ans,keep,len,shape,found,run⟩ := enumerate_field w prev g k cap base test want seen fit space
    step (2^k-1) (List.replicate k false) base (by simp) (by rw [SearchCounter.FieldInit.zeros_value]; omega)
    (fun _ _ => rfl) gate zero
  have result : ans=quantify want k test := scan_verdict want ans test k
    (by simpa only [Hit,SearchCounter.FieldInit.zeros_value,Nat.zero_le,true_and] using found)
  rw [result] at run
  exact ⟨u,bits,keep,len,shape,run⟩

theorem prefix_body (r : Nat) (w : TapeMachine.Word) (bits s cap : Nat) (width : Nat → Nat) :
    ∀ (older : List (List Bool)) (t : Suffix r (older.length+1)) (base : Memory)
      (g h pos d : Nat) (want : Bool),
      OlderAt base g older → (∀ i : Fin older.length, (bitsAt older i.val).length ≤ bits) →
      h ≤ bits → Reads w pos (binderToken want :: stream t) →
      Ready w base bits s cap width t (g+1+h) d →
      Candidate w cap pos g h base (fun v => interpret width t (push v (envOf older)) d) := by
  induction r with
  | zero =>
    intro older t base g h pos d want parents widths small rr ready
    cases t with
    | matrix t =>
      change MatrixArea w base (g+1+h) bits s cap (depth t) at ready
      intro bs m len ext gate field
      have lay := candidate_layout older bs parents ext gate field
      have sizes : ∀ i : Fin (older.length+1), (bitsAt (bs::older) i.val).length ≤ bits := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · change bs.length ≤ bits; omega
        · exact widths j
      have area := area_agree (m:=m) ready (fun i hi => ext i (Or.inr hi))
      have read : Reads w (pos+1) (tokens t) := rr.2.2
      have call := body_call lay w t want pos bits s cap rr.1 rr.2.1 read sizes
      dsimp only at call
      rw [len] at call
      exact leaf_path w cap pos g m _ rr.2.1 (matrix_head w _ t read)
        (call area.apart area.space area.zeros area.tag area.free)
  | succ r ih =>
    intro older t base g h pos d want parents widths small rr ready
    cases t with
    | more child rest =>
      let c := g+1+h
      let k := width (d+1)
      obtain ⟨childSmall,space,field0,area⟩ := ready
      change c+k+2 ≤ cap at space
      change SearchCounter.Field base (c+1) (List.replicate k false) at field0
      change Ready w base bits s cap width rest (c+1+k) (d+1) at area
      obtain ⟨seen,fit,tailRead⟩ := rr
      change Reads w (pos+1) (binderToken child :: stream rest) at tailRead
      intro bs m len ext gate field
      have same (i : Nat) (hi : c ≤ i) : m i=base i := ext i (Or.inr hi)
      have layout := candidate_layout older bs parents ext gate field
      have addr : g+bs.length+1=c := by dsimp only [c]; omega
      have parents' : OlderAt m c (bs::older) := ⟨g,layout,addr.symm⟩
      have widths' : ∀ i : Fin (bs::older).length, (bitsAt (bs::older) i.val).length ≤ bits := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · change bs.length ≤ bits; omega
        · exact widths j
      have zero := SearchCounter.field_agree base m _ (c+1) (fun i hi => same i (by omega)) field0
      have sub := ih (bs::older) rest m c k (pos+1) (d+1) child parents' widths' childSmall tailRead
        (ready_agree rest _ _ area (fun i hi => same i (by omega)))
      rw [env_cons] at sub
      let test := fun y => interpret width rest (push y (push (SearchCounter.number bs) (envOf older))) (d+1)
      have blank := field_end m (g+1) bs field
      have cross := enter_child w cap pos g m bs child fit tailRead.1 field (by dsimp only [c] at space; omega)
      rw [len] at cross
      obtain ⟨dirty,digits,keep,sz,shape,run⟩ := enumerate_zero w pos c k cap m test child tailRead.1 fit space
        sub (by simpa only [len] using blank) zero
      have back := clean_child w cap pos g m dirty bs digits want (quantify child k test) seen (by omega) gate field
      dsimp only at back
      rw [addr,sz] at back
      exact follow cross (follow run (back keep zero shape space))

theorem root_exit (w : TapeMachine.Word) (prev g cap : Nat) (m : Memory) (ans : Bool)
    (boundary : isBinder (TapeMachine.scanInput w prev)=false) (fit : prev+1 ≤ w.length+1) :
    Route machine w cap (pc (returning ans)) prev g m (.inr ans) (prev+1) g m := by
  have go := hop w cap prev (prev+1) g m (returning ans) (reg body (finish ans)) .right
    (by
      cases ans <;>
        change (if isBinder (TapeMachine.scanInput w prev) then TapeMachine.Action.move _ (m g) .stay .stay
          else TapeMachine.Action.move _ (m g) .right .stay)=_ <;>
        rw [boundary] <;> rfl) rfl fit
  apply follow go
  intro tm pk room old
  exact ⟨1,pk,room,old,by
    rw [travel_one]
    change TapeMachine.perform w _ ((controller body).transition (reg body (finish ans)) _ _)=_
    rw [reg_rule]
    cases ans <;> rfl⟩

/-- The preceding source symbol distinguishes the enclosing context from a
parent binder. At the start of a whole word the left endmarker provides it. -/
theorem run_uniform {r : Nat} (w : TapeMachine.Word) (older : List (List Bool))
    (t : Suffix r (older.length+1)) (want : Bool) (base : Memory) (width : Nat → Nat)
    (g prev bits s cap h d tm pk : Nat)
    (parents : OlderAt base g older) (widths : ∀ i : Fin older.length, (bitsAt older i.val).length ≤ bits)
    (boundary : isBinder (TapeMachine.scanInput w prev)=false)
    (read : Reads w (prev+1) (binderToken want :: stream t))
    (small : h ≤ bits) (gate : base g=none) (zero : SearchCounter.Field base (g+1) (List.replicate h false))
    (ready : Ready w base bits s cap width t (g+1+h) d) (room : g+1 ≤ pk) (old : pk ≤ cap) :
    ∃ ticks high u, high ≤ cap ∧ Outside u base g h ∧
      travelRun machine w ticks (beginAt machine (prev+1) g tm pk base)=
        atCell (.inr (quantify want h (fun v => interpret width t (push v (envOf older)) d)))
          (prev+1) g (tm+ticks) high u := by
  have step := prefix_body r w bits s cap width older t base g h (prev+1) d want parents widths small read ready
  have space := ready_room t ready
  have inside : prev+1+1 ≤ w.length+1 := read.2.1
  have fit : prev+1 ≤ w.length+1 := by omega
  obtain ⟨u,bs,ext,_,_,run⟩ := enumerate_zero w prev g h cap base _ want read.1 fit (by omega) step gate zero
  obtain ⟨ticks,high,_,bound,out⟩ := follow run (root_exit w prev g cap u _ boundary fit) tm pk room old
  exact ⟨ticks,high,u,bound,ext,out⟩

theorem witness_prefix {r : Nat} (w : TapeMachine.Word) (older : List (List Bool))
    (t : Suffix r (older.length+1)) (want : Bool) (base : Memory) (g prev bits s cap L d tm pk : Nat)
    (parents : OlderAt base g older) (widths : ∀ i : Fin older.length, (bitsAt older i.val).length ≤ bits)
    (boundary : isBinder (TapeMachine.scanInput w prev)=false)
    (read : Reads w (prev+1) (Encoding.encodeFormula (bindSyntax want (syntaxOf t))))
    (gate : base g=none) (room : g+1 ≤ pk) (old : pk ≤ cap) :
    let h := SearchCounter.depthWidth L (d+1)
    h ≤ bits → SearchCounter.Field base (g+1) (List.replicate h false) →
    Ready w base bits s cap (SearchCounter.depthWidth L) t (g+1+h) (d+1) →
    ∃ ticks high u, high ≤ cap ∧ Outside u base g h ∧
      travelRun machine w ticks (beginAt machine (prev+1) g tm pk base)=
        atCell (.inr (WitnessSearch.evaluate (WitnessProjection.Boundary.Growth.WitnessBits.key L)
          (bindSyntax want (syntaxOf t)) (envOf older) (SearchCounter.ceiling L d))) (prev+1) g (tm+ticks) high u := by
  dsimp only
  intro small zero ready
  have code : Encoding.encodeFormula (bindSyntax want (syntaxOf t))=binderToken want :: stream t := by
    cases want <;> exact congrArg (List.cons _) (encoded_stream t)
  rw [code] at read
  simp only [width_step,witness_interpret]
  exact run_uniform w older t want base (SearchCounter.depthWidth L) g prev bits s cap _ (d+1) tm pk
    parents widths boundary read small gate zero ready room old

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix
