module

public import PresburgerSearchBooleanRoute

/-! Bounded quantification over a quantifier-free body on a prepared tape. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch

def binderToken (want : Bool) : Encoding.Token := if want then .ex else .all

def isBinder : TapeMachine.InputSymbol → Bool
  | .token .ex | .token .all => true
  | _ => false

def Plain (xs : TapeMachine.Word) := ∀ t ∈ xs, isBinder (.token t)=false

theorem index_plain (i : Nat) : Plain (Encoding.encodeIndex i) := by
  induction i with
  | zero => simp [Plain,Encoding.encodeIndex,isBinder]
  | succ i ih => simpa [Plain,Encoding.encodeIndex,isBinder] using ih

theorem term_plain {n : Nat} (t : Term n) : Plain (Encoding.encodeTerm t) := by
  induction t with
  | zero => simp [Plain,Encoding.encodeTerm,isBinder]
  | var i => simpa [Plain,Encoding.encodeTerm,isBinder] using index_plain i.val
  | succ t ih => simpa [Plain,Encoding.encodeTerm,isBinder] using ih
  | add a b ia ib =>
    intro tok mem
    simp only [Encoding.encodeTerm,List.mem_cons,List.mem_append] at mem
    rcases mem with rfl | ha | hb
    · rfl
    · exact ia _ ha
    · exact ib _ hb

theorem matrix_plain {n : Nat} (t : Tree n) : Plain (tokens t) := by
  induction t with
  | atom a b =>
    intro tok mem
    simp only [tokens,Encoding.encodeFormula,List.mem_cons,List.mem_append] at mem
    rcases mem with rfl | ha | hb
    · rfl
    · exact term_plain a _ ha
    · exact term_plain b _ hb
  | neg t ih => simpa [Plain,tokens,isBinder] using ih
  | binary op a b ia ib =>
    intro tok mem
    simp only [tokens,List.mem_cons,List.mem_append] at mem
    rcases mem with rfl | ha | hb
    · cases op <;> rfl
    · exact ia _ ha
    · exact ib _ hb

/-- Begin one cell past the matrix. Step left before looking for its binder,
so a quantifier in the following input cannot terminate the scan early. -/
def rewind : TapeMachine.Program := ⟨2,0,fun q sym v =>
  if q.val=0 then .move 1 v .left .stay
  else if isBinder sym then .halt true else .move 1 v .left .stay⟩

theorem rewind_one (w : TapeMachine.Word) (p x cap : Nat) (m : Memory) (q : Fin 2)
    (fit : p ≤ w.length+1)
    (rule : rewind.transition q (TapeMachine.scanInput w (p+1)) (m x)=.move (1 : Fin 2) (m x) .left .stay) :
    Route rewind w cap (.inl q) (p+1) x m (.inl (1 : Fin 2)) p x m := by
  intro tm pk home old
  refine ⟨1,pk,home,old,?_⟩
  let start : TapeMachine.Config rewind.states := atCell (.inl q) (p+1) x tm pk m
  have move : travelRun rewind w 1 start =
      TapeMachine.perform w start (.move (1 : Fin 2) (m x) .left .stay) :=
    congrArg (TapeMachine.perform w start) rule
  refine move.trans ?_
  change atCell (n:=rewind.states) (.inl (1 : Fin 2)) (min p (w.length+1)) x (tm+1)
    (max pk (x+1)) (SearchCounter.put m x (m x)) =
    atCell (n:=rewind.states) (.inl (1 : Fin 2)) p x (tm+1) pk m
  rw [min_eq_left fit,max_eq_left home,SearchCounter.put_read m x]

theorem rewind_word (w xs : TapeMachine.Word) (x cap : Nat) (m : Memory) (p : Nat)
    (plain : Plain xs) (rr : Reads w (p+1) xs) :
    Route rewind w cap (.inl (1 : Fin 2)) (p+xs.length) x m (.inl (1 : Fin 2)) p x m := by
  induction xs generalizing p with
  | nil => exact fun tm pk home old => ⟨0,pk,home,old,rfl⟩
  | cons a xs ih =>
    obtain ⟨seen,fit,more⟩ := rr
    have sub := ih (p+1) (fun t ht => plain t (List.mem_cons_of_mem _ ht)) more
    have tag := plain a (List.mem_cons_self ..)
    have one := rewind_one w p x cap m 1 (by omega) (by
      change (if isBinder (TapeMachine.scanInput w (p+1)) then TapeMachine.Action.halt true
        else TapeMachine.Action.move (1 : Fin 2) (m x) .left .stay)=_
      rw [seen,tag]; rfl)
    simpa only [List.length_cons,show p+1+xs.length=p+(xs.length+1) by omega] using follow sub one

theorem rewind_segment (w xs : TapeMachine.Word) (p x cap : Nat) (m : Memory) (want : Bool)
    (seen : TapeMachine.scanInput w p=.token (binderToken want))
    (fit : p+1 ≤ w.length+1) (rr : Reads w (p+1) xs) (plain : Plain xs) :
    Segment rewind w cap (p+1+xs.length) x m p x m := by
  have endFit := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w xs (p+1) fit rr
  have one := rewind_one w (p+xs.length) x cap m 0 (by omega) rfl
  have sub := rewind_word w xs x cap m p plain rr
  have stop := haltStep (p:=rewind) (w:=w) (pos:=p) (cap:=cap) (1 : Fin 2) x m (by rw [seen]; cases want <;> rfl)
  rw [show p+1+xs.length=p+xs.length+1 by omega]
  exact follow one (follow sub (show Route rewind w cap _ p x m (.inr true) p x m from stop))

def tagger (v : Option Bool) := device (0 : Fin 3) (fun q cell =>
  match q.val with
  | 0 => .move 1 cell .stay .left
  | 1 => .move 2 v .stay .right
  | _ => .halt true)

theorem tag_segment (w : TapeMachine.Word) (pos s cap : Nat) (m : Memory) (v : Option Bool)
    (fit : pos ≤ w.length+1) (space : s+2 ≤ cap) :
    Segment (tagger v) w cap pos (s+1) m pos (s+1) (SearchCounter.put m s v) := by
  have a := readStep (p:=tagger v) (cap:=cap) fit (0 : Fin 3) (1 : Fin 3) (s+1) s m .left rfl rfl (by omega)
  have b := putStep (p:=tagger v) (cap:=cap) fit (1 : Fin 3) (2 : Fin 3) s (s+1) m _ v .right rfl rfl rfl space
  exact join a (join b (haltStep (p:=tagger v) (2 : Fin 3) _ _ rfl))

/-- Embed a complete run and preserve its time, tape and head positions. -/
theorem lift_route {a host : TapeMachine.Program} (bankFn : Fin a.states → Fin host.states)
    (exitFn : Bool → Sum (Fin host.states) Bool)
    (rule : ∀ q sym v, host.transition (bankFn q) sym v=branchAction bankFn exitFn v (a.transition q sym v))
    {w : TapeMachine.Word} {cap i x j y : Nat} {m u : Memory} {b : Bool} (fit : i ≤ w.length+1)
    (run : Route a w cap (.inl a.start) i x m (.inr b) j y u) :
    Route host w cap (.inl (bankFn a.start)) i x m (exitFn b) j y u := by
  intro tm pk room old
  obtain ⟨t,h,lo,hi,rr⟩ := run tm pk room old
  have lifted := mapped_run a host bankFn exitFn rule w t (beginAt a i x tm pk m) fit room
    (congrArg TapeMachine.Config.clock rr)
  change travelRun a w t (beginAt a i x tm pk m)=_ at rr
  rw [rr] at lifted
  exact ⟨t,h,lo,hi,lifted⟩

/-- The suffix restores the heads. Its two state banks remember the body's answer. -/
def lane {n : Nat} (b : Bool) (r : Fin n) : Fin (2*n) :=
  ⟨2*r.val+bv b,by
    have h := r.isLt
    have hb : bv b < 2 := by cases b <;> decide
    omega⟩

def cleanupBank (p q : TapeMachine.Program) (b : Bool) (r : Fin q.states) :=
  simState p.states (lane b r)

def keep (p q : TapeMachine.Program) : TapeMachine.Program where
  states := p.states+2*q.states
  start := writerState (2*q.states) p.start
  transition r sym v :=
    if h : r.val < p.states then
      branchAction (writerState (2*q.states)) (fun b => .inl (cleanupBank p q b q.start)) v
        (p.transition ⟨r.val,h⟩ sym v)
    else
      let j := r.val-p.states
      let b := decide (j%2=1)
      branchAction (cleanupBank p q b) (fun _ => .inr b) v
        (q.transition ⟨j/2,by have hr := r.isLt; dsimp only [j]; omega⟩ sym v)

theorem keep_main (p q : TapeMachine.Program) (r : Fin p.states) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (keep p q).transition (writerState (2*q.states) r) sym v =
    branchAction (writerState (2*q.states)) (fun b => .inl (cleanupBank p q b q.start)) v (p.transition r sym v) := by
  simp only [keep,writerState,dite_eq_left r.isLt]

theorem keep_suffix (p q : TapeMachine.Program) (b : Bool) (r : Fin q.states) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (keep p q).transition (cleanupBank p q b r) sym v=
      branchAction (cleanupBank p q b) (fun _ => .inr b) v (q.transition r sym v) := by
  let j := (cleanupBank p q b r).val-p.states
  have addr : j=2*r.val+bv b := by change p.states+(2*r.val+bv b)-p.states=_; omega
  have far : ¬ (cleanupBank p q b r).val < p.states := by change ¬ p.states+(2*r.val+bv b) < p.states; omega
  have flag : decide (j%2=1)=b := by
    cases b with
    | false =>
      have h : j%2=0 := by change j=2*r.val+0 at addr; omega
      rw [h]; decide
    | true =>
      have h : j%2=1 := by change j=2*r.val+1 at addr; omega
      rw [h]; decide
  have bitBound : bv b < 2 := by cases b <;> decide
  have quotient : j/2 = r.val := by omega
  let sub : Fin q.states := ⟨j/2, by rw [quotient]; exact r.isLt⟩
  have eqn : sub=r := Fin.ext quotient
  simp only [keep,dite_eq_right far]
  change branchAction (cleanupBank p q (decide (j%2=1))) (fun _ => .inr (decide (j%2=1))) v (q.transition sub sym v)=_
  rw [flag,eqn]

def polarity (sym : TapeMachine.InputSymbol) (b : Bool) : Bool :=
  if sym=.token .all then !b else b

def normalize (p : TapeMachine.Program) : TapeMachine.Program where
  states := p.states+2
  start := writerState 2 p.start
  transition r sym v :=
    if h : r.val < p.states then
      branchAction (writerState 2) (fun b => .inl (simState p.states (if b then (1 : Fin 2) else 0))) v
        (p.transition ⟨r.val,h⟩ sym v)
    else .halt (polarity sym (decide (r.val=p.states+1)))

def norm (want b : Bool) := if want then b else !b

theorem normalize_call (p : TapeMachine.Program) (w : TapeMachine.Word) (cap pos x : Nat)
    (m : Memory) (b want : Bool) (fit : pos ≤ w.length+1)
    (seen : TapeMachine.scanInput w pos=.token (binderToken want)) (call : Call p w cap x m pos pos b) :
    Call (normalize p) w cap x m pos pos (norm want b) := by
  let exitFn := fun (a : Bool) => Sum.inl (β:=Bool) (simState p.states (if a then (1 : Fin 2) else 0))
  have main := lift_route (host:=normalize p) (a:=p) (writerState 2) exitFn
    (fun r sym v => by simp only [normalize,writerState,dite_eq_left r.isLt,exitFn]) fit
    (show Route p w cap (.inl p.start) pos x m (.inr b) pos x m from call)
  have stop : Route (normalize p) w cap (exitFn b) pos x m (.inr (norm want b)) pos x m := by
    intro tm pk room old
    refine ⟨1,pk,room,old,?_⟩
    rw [travel_one]
    let r := simState p.states (if b then (1 : Fin 2) else 0)
    have far : ¬ r.val < p.states := by change ¬ p.states+_ < p.states; omega
    have bitEq : decide (r.val=p.states+1)=b := by
      cases b <;> simp [r,simState]
    change TapeMachine.perform w (atCell (exitFn b) pos x tm pk m)
      ((normalize p).transition r (TapeMachine.scanInput w pos) (m x))=_
    simp only [normalize,dite_eq_right far,bitEq,seen]
    cases want <;> cases b <;> rfl
  exact follow main stop

def advance := scanner (fun _ => true)
def launch := sequence advance (sequence walker (sequence (shuttle .right) (tagger none)))
def restoreHeads := sequence (tagger (some true)) (sequence (shuttle .left) (sequence backField rewind))
def body := sequence launch (keep evaluator restoreHeads)
def search := normalize (binder (normalize body) true)

theorem start_then {a b : TapeMachine.Program} {w : TapeMachine.Word} {cap pos x mid y dst z : Nat}
    {m u v : Memory} {ans : Bool} (fit : pos ≤ w.length+1)
    (one : Segment a w cap pos x m mid y u)
    (two : Route b w cap (.inl b.start) mid y u (.inr ans) dst z v) :
    Route (sequence a b) w cap (.inl (sequence a b).start) pos x m (.inr ans) dst z v := by
  intro tm pk room old
  obtain ⟨t,h,lo,hi,first⟩ := one tm pk room old
  obtain ⟨n,h',lo',hi',second⟩ := two (tm+t) h lo hi
  have linked := timed_handoff a b w pos x tm pk mid y h t n m u true fit room first
  change travelRun b w n (beginAt b mid y (tm+t) h u)=_ at second
  rw [second] at linked
  refine ⟨t+n,h',lo',hi',?_⟩
  rw [← Nat.add_assoc tm t n]
  exact linked

theorem hold_then {p q : TapeMachine.Program} {w : TapeMachine.Word} {cap pos x dst y back z : Nat}
    {m u v : Memory} {b : Bool} (fit : pos ≤ w.length+1) (endFit : dst ≤ w.length+1)
    (run : Route p w cap (.inl p.start) pos x m (.inr b) dst y u)
    (undo : Segment q w cap dst y u back z v) :
    Route (keep p q) w cap (.inl (keep p q).start) pos x m (.inr b) back z v := by
  have main := lift_route (a:=p) (host:=keep p q) (writerState (2*q.states))
    (fun b => .inl (cleanupBank p q b q.start)) (keep_main p q) fit run
  have tailRun := lift_route (a:=q) (host:=keep p q) (cleanupBank p q b) (fun _ => .inr b)
    (keep_suffix p q b) endFit (show Route q w cap (.inl q.start) dst y u (.inr true) back z v from undo)
  exact follow main tailRun

theorem env_cons (bs : List Bool) (older : List (List Bool)) :
    envOf (bs::older)=push (SearchCounter.number bs) (envOf older) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- One pass for the current candidate. The search loop can call it repeatedly,
also when a sibling quantifier begins immediately after the matrix. -/
theorem body_call {m : Memory} {g : Nat} {bs : List Bool} {older : List (List Bool)}
    (lay : Bindings m g (bs::older)) (w : TapeMachine.Word) (t : Tree (older.length+1))
    (want : Bool) (pos bits s cap : Nat) (seen : TapeMachine.scanInput w pos=.token (binderToken want))
    (fit : pos+1 ≤ w.length+1) (rr : Reads w (pos+1) (tokens t))
    (width : ∀ i : Fin (older.length+1), (bitsAt (bs::older) i.val).length ≤ bits) :
    let c := g+1+bs.length
    let k := bits+w.length+1
    let last := s+1+3*depth t
    marker 3 c k+w.length+1 < s → last+1 ≤ cap →
    SearchCounter.Field m (c+1) (List.replicate k false) → m s=some true →
    (∀ i, c+k < i → i ≤ last → i ≠ s → m i=none) →
    Call body w cap g m pos pos (value (push (SearchCounter.number bs) (envOf older)) t) := by
  dsimp only
  intro apart space zero tag free
  let c := g+1+bs.length
  let k := bits+w.length+1
  let last := s+1+3*depth t
  let plain := SearchCounter.put m s none
  let dst := pos+1+(tokens t).length
  change marker 3 c k+w.length+1 < s at apart
  change last+1 ≤ cap at space
  change SearchCounter.Field m (c+1) (List.replicate k false) at zero
  change ∀ i, c+k < i → i ≤ last → i ≠ s → m i=none at free
  have low := marker_lower 3 c k
  have sroom : s+2 ≤ cap := by dsimp only [last] at space; omega
  have rangeEnd : s+1 ≤ last := by dsimp only [last]; omega
  have ht : 0 < k := by dsimp only [k]; omega
  have eqLeft (i : Nat) (hi : i < s) : plain i=m i := ite_eq_right (by omega)
  have undo : SearchCounter.put plain s (some true)=m := by
    simpa only [tag] using overwrite_restore m s none
  have gate : m c=none := youngest_end lay
  obtain ⟨guardCell,field⟩ := top_field lay bs older rfl
  have track : Track m c k s 0 := by
    refine ⟨ht,by omega,gate,?_,?_,?_,?_⟩
    · intro i lo hi
      have bit := zero_digit m k (c+1) (i-(c+1)) zero (by omega)
      exact ⟨false,by simpa only [show c+1+(i-(c+1))=i by omega] using bit⟩
    · intro i lo hi
      exact free i lo (by omega) (by omega)
    · intro i lo hi
      have e : i = s := by omega
      exact ⟨true, by simpa only [e] using tag⟩
    · change m (s+1)=none
      exact free _ (by omega) rangeEnd (by omega)
  have startFit : pos ≤ w.length+1 := by omega
  have endFit : dst ≤ w.length+1 := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ (pos+1) fit rr
  have start : Segment advance w cap pos g m (pos+1) g m :=
    scan_segment (Through.last (stop:=fun _ => true) (binderToken want) rfl) w cap pos g m ⟨seen,fit,trivial⟩
  have croom : c+1 ≤ cap := by omega
  have enter := forward_segment w (pos+1) g cap m bs fit field croom
  have go := outward w (pos+1) cap c k s 0 m track fit (by omega)
  have clear := tag_segment w (pos+1) s cap m none fit sroom
  have beginRun : Segment launch w cap pos g m (pos+1) (s+1) plain :=
    compose_segments startFit start (compose_segments fit enter (compose_segments fit go clear))
  have write := tag_segment w dst s cap plain (some true) endFit sroom
  rw [undo] at write
  have leave := inward w dst cap c k s 0 m track endFit (by omega)
  have cross := back_segment w dst g cap m bs endFit guardCell field croom
  have rewindRun := rewind_segment w (tokens t) pos g cap m want seen fit rr (matrix_plain t)
  have finish : Segment restoreHeads w cap dst (s+1) plain pos g m :=
    compose_segments endFit write (compose_segments endFit leave (compose_segments endFit cross rewindRun))
  have layout : Bindings plain g (bs::older) := bindings_agree lay (fun i hi =>
    eqLeft i (by change i ≤ c at hi; omega))
  have z' := field_prefix m plain (List.replicate k false) (c+1)
    (fun i hi => eqLeft i (by simp only [List.length_replicate] at hi; omega)) zero
  have blank (i : Nat) (lo : c+k < i) (hi : i ≤ last) : plain i=none := by
    by_cases e : i=s
    · subst i; exact ite_eq_left rfl
    · exact (ite_eq_right e : plain i=m i).trans (free i lo hi e)
  have enc : Reads w (pos+1) (Encoding.encodeFormula (original t)) := by rwa [original_tokens]
  have run : Route evaluator w cap (.inl evaluator.start) (pos+1) (s+1) plain
      (.inr (value (envOf (bs::older)) t)) dst (s+1) plain := by
    intro tm pk room old
    obtain ⟨n,h,ans,ok,bound,out⟩ := prepared_formula layout w t (pos+1) bits w.length w.length s tm pk width
      (read_sizes w) enc fit apart z' blank room
    rw [original_tokens] at out
    have flag : ans=value (envOf (bs::older)) t := by
      have agree := ok.trans (value_correct (envOf (bs::older)) t).symm
      cases ans <;> cases hval : value (envOf (bs::older)) t <;> simp_all
    rw [flag] at out
    have valid := run_room evaluator w n (beginAt evaluator (pos+1) (s+1) tm pk plain) room
    rw [out] at valid
    exact ⟨n,h,valid,bound.trans (max_le old space),out⟩
  have result := start_then startFit beginRun (hold_then fit endFit run finish)
  rw [env_cons] at result
  exact result

/-- The candidate may be the first binding or the next field after an older binding. -/
def OlderAt (base : Memory) (g : Nat) : List (List Bool) → Prop
  | [] => True
  | b::vs => ∃ a, Bindings base a (b::vs) ∧ g=a+b.length+1

theorem candidate_layout {base m : Memory} {g k : Nat} (older : List (List Bool)) (bs : List Bool)
    (parents : OlderAt base g older) (outside : Outside m base g k) (gate : m g=none)
    (field : SearchCounter.Field m (g+1) bs) : Bindings m g (bs::older) := by
  cases older with
  | nil => exact .first _ _ gate field
  | cons b rest =>
    obtain ⟨a,parent,addr⟩ := parents
    subst g
    have same := bindings_agree (u:=m) parent (fun i hi => outside i (Or.inl (by change i ≤ a+1+b.length at hi; omega)))
    exact .push same bs field

theorem quantified_matrix (w : TapeMachine.Word) (base : Memory) (g k pos bits s tm pk cap : Nat)
    (older : List (List Bool)) (t : Tree (older.length+1)) (want : Bool)
    (parents : OlderAt base g older) (parentWidths : ∀ i : Fin older.length, (bitsAt older i.val).length ≤ bits)
    (size : k ≤ bits) (seen : TapeMachine.scanInput w pos=.token (binderToken want))
    (fit : pos+1 ≤ w.length+1) (rr : Reads w (pos+1) (tokens t))
    (gate : base g=none) (zero : SearchCounter.Field base (g+1) (List.replicate k false))
    (home : g+1 ≤ pk) (old : pk ≤ cap) :
    let c := g+1+k
    let width := bits+w.length+1
    let last := s+1+3*depth t
    marker 3 c width+w.length+1 < s → last+1 ≤ cap →
    SearchCounter.Field base (c+1) (List.replicate width false) → base s=some true →
    (∀ i, c+width < i → i ≤ last → i ≠ s → base i=none) →
    ∃ ticks high u ans, high ≤ cap ∧ Outside u base g k ∧
      (ans=want ↔ ∃ v < 2^k, value (push v (envOf older)) t=want) ∧
      travelRun search w ticks (beginAt search pos g tm pk base)=atCell (.inr ans) pos g (tm+ticks) high u := by
  dsimp only
  intro apart space zeros tag free
  let c := g+1+k
  let width := bits+w.length+1
  let last := s+1+3*depth t
  change marker 3 c width+w.length+1 < s at apart
  change last+1 ≤ cap at space
  change SearchCounter.Field base (c+1) (List.replicate width false) at zeros
  change ∀ i, c+width < i → i ≤ last → i ≠ s → base i=none at free
  let test := fun v => value (push v (envOf older)) t
  have startFit : pos ≤ w.length+1 := by omega
  have low := marker_lower 3 c width
  have rootRoom : s+2 ≤ cap := by dsimp only [last] at space; omega
  have croom : c+1 ≤ cap := by omega
  have small : g+k+2 ≤ cap := by dsimp only [c] at croom; omega
  have spec : BodySpec (normalize body) w (fun v => norm want (test v)) base g k pos cap := by
    intro bs m clock peak len ext guardCell field room bound
    have layout := candidate_layout older bs parents ext guardCell field
    have widths : ∀ i : Fin (older.length+1), (bitsAt (bs::older) i.val).length ≤ bits := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change bs.length ≤ bits; omega
      · exact parentWidths j
    have same (i : Nat) (hi : c ≤ i) : m i=base i := ext i (Or.inr hi)
    have z' := SearchCounter.field_agree base m (List.replicate width false) (c+1)
      (fun i hi => same i (by omega)) zeros
    have call := body_call layout w t want pos bits s cap seen fit rr widths
    dsimp only at call
    rw [len] at call
    have clean := call apart space z' ((same s (by omega)).trans tag)
      (fun i lo hi ne => (same i (by change g+1+k+width < i at lo; change g+1+k ≤ i; omega)).trans (free i lo hi ne))
    obtain ⟨n,h,_,hi,out⟩ := normalize_call body w cap pos g m (test (SearchCounter.number bs)) want startFit seen clean clock peak room bound
    have grow := WordAdder.OperandStage.EqualityReader.peak_monotone (normalize body) w n (beginAt (normalize body) pos g clock peak m)
    change travelRun (normalize body) w n (beginAt (normalize body) pos g clock peak m)=_ at out
    rw [out] at grow
    exact ⟨n,h,grow,hi,out⟩
  let loop := binder (normalize body) true
  obtain ⟨n,h,u,b,hi,ext,out,found⟩ := from_zero (normalize body) true w _ base g k pos tm pk cap startFit small spec gate zero home old
  have lifted := mapped_run loop (normalize loop) (writerState 2)
    (fun a => .inl (simState loop.states (if a then (1 : Fin 2) else 0)))
    (fun r sym v => by simp only [normalize,writerState,dite_eq_left r.isLt]) w n (beginAt loop pos g tm pk base)
    startFit home (congrArg TapeMachine.Config.clock out)
  change travelRun loop w n (beginAt loop pos g tm pk base)=_ at out
  rw [out] at lifted
  let r := simState loop.states (if b then (1 : Fin 2) else 0)
  have far : ¬ r.val < loop.states := by change ¬ loop.states+_ < loop.states; omega
  have bitEq : decide (r.val=loop.states+1)=b := by cases b <;> simp [r,simState]
  have stop : TapeMachine.tick (normalize loop) w (atCell (.inl r) pos g (tm+n) h u)=
      atCell (.inr (norm want b)) pos g (tm+n+1) h u := by
    change TapeMachine.perform w _ ((normalize loop).transition r (TapeMachine.scanInput w pos) (u g))=_
    simp only [normalize,dite_eq_right far,bitEq,seen]
    cases want <;> cases b <;> rfl
  refine ⟨n+1,h,u,norm want b,hi,ext,?_,?_⟩
  · cases want <;> cases b <;> simpa [norm,test] using found
  · change travelRun (normalize loop) w (n+1) (beginAt (normalize loop) pos g tm pk base)=_
    have first : travelRun (normalize loop) w n (beginAt (normalize loop) pos g tm pk base)=
        atCell (.inl r) pos g (tm+n) h u := lifted
    exact (travel_add (normalize loop) w n 1 (beginAt (normalize loop) pos g tm pk base)).trans
      ((congrArg (TapeMachine.tick (normalize loop) w) first).trans stop)

theorem matrix_value {n : Nat} (t : Tree n) (env : Env n) (K B : Nat) :
    WitnessSearch.evaluate K (original t) env B=value env t := by
  induction t with
  | atom a b => rfl
  | neg t ih => simp only [original,WitnessSearch.evaluate,value,ih]
  | binary op a b ia ib =>
    have eqBits (x y : Bool) : decide (x = y) = (x == y) := by
      cases x <;> cases y <;> rfl
    cases op <;>
      simp only [original,Op.apply,WitnessSearch.evaluate,value,Op.truth,ia,ib,eqBits]

/-- At the audited witness width the search criterion gives exactly the
bounded evaluator's answer for the original quantified expression. -/
theorem witness_width_verdict {n : Nat} (t : Tree (n+1)) (env : Env n) (L d : Nat)
    (want ans : Bool)
    (found : ans=want ↔ ∃ x < 2^SearchCounter.depthWidth L (d+1), value (push x env) t=want) :
    ans=WitnessSearch.evaluate (WitnessProjection.Boundary.Growth.WitnessBits.key L)
      (if want then .ex (original t) else .all (original t)) env (SearchCounter.ceiling L d) := by
  let K := WitnessProjection.Boundary.Growth.WitnessBits.key L
  let next := SearchCounter.ceiling L (d+1)
  have advanceBound : WitnessSearch.nextBound K (SearchCounter.ceiling L d)=next := SearchCounter.next_ceiling L d
  have answer := scan_verdict want ans (fun x => value (push x env) t) (SearchCounter.depthWidth L (d+1)) found
  cases want with
  | false =>
    change ans=WitnessSearch.every (fun x => WitnessSearch.evaluate K (original t) (push x env)
      (WitnessSearch.nextBound K (SearchCounter.ceiling L d))) (WitnessSearch.nextBound K (SearchCounter.ceiling L d))
    simp only [advanceBound,matrix_value]
    exact answer
  | true =>
    change ans=WitnessBase.scan (fun x => WitnessSearch.evaluate K (original t) (push x env)
      (WitnessSearch.nextBound K (SearchCounter.ceiling L d))) (WitnessSearch.nextBound K (SearchCounter.ceiling L d))
    simp only [advanceBound,matrix_value]
    exact answer

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch
