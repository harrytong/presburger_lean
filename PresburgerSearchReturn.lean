module

public import PresburgerSearchStack

/-! Use a complete child quantifier search as a tape-restoring service of
its enclosing binder. Both truth values take a linear cleanup path. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn

/-- The counter always leaves a delimited field of the same width, also
when a decisive body verdict ends the search before overflow. -/
theorem final_field (p : TapeMachine.Program) (want : Bool) (w : TapeMachine.Word)
    (test : Nat → Bool) (base : Memory) (s k pos cap : Nat) (fit : pos ≤ w.length+1)
    (space : s+k+2 ≤ cap) (spec : BodySpec p w test base s k pos cap) (fuel : Nat) :
    ∀ (bs : List Bool) (m : Memory) (tm pk : Nat), bs.length=k →
    SearchCounter.number bs+(fuel+1)=2^k → Outside m base s k → m s=none →
    SearchCounter.Field m (s+1) bs → s+1 ≤ pk → pk ≤ cap →
    ∃ t high : Nat, ∃ u : Memory, ∃ ans : Bool, ∃ bits : List Bool, pk ≤ high ∧ high ≤ cap ∧ Outside u base s k ∧
      bits.length=k ∧ SearchCounter.Field u (s+1) bits ∧
      travelRun (binder p want) w t (beginAt (binder p want) pos s tm pk m) =
        atCell (.inr ans) pos s (tm+t) high u ∧
      (ans=want ↔ Hit want test (SearchCounter.number bs) (2^k)) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro bs m tm pk len left outside guardCell field room bound
    obtain ⟨t,h,grow,small,body⟩ := spec bs m tm pk len outside guardCell field room bound
    have a := on_body p want _ w pos s tm pk t h m fit room body
    by_cases hit : test (SearchCounter.number bs)=want
    · rw [bodyExit,ite_eq_left hit] at a
      exact ⟨t,h,m,want,bs,grow,small,outside,len,field,a,
        iff_of_true rfl ⟨_,le_rfl,by omega,hit⟩⟩
    · rw [bodyExit,ite_eq_right hit] at a
      obtain ⟨u,b,out,ext⟩ := on_counter p want w bs m pos s (tm+t) h fit (room.trans grow) guardCell field
      let cost := 2*SearchCounter.trailing bs+3
      let high := max h (s+SearchCounter.trailing bs+2)
      have bigger : h ≤ high := le_max_left _ _
      have cap' : high ≤ cap := max_le small (by have lim := SearchCounter.trailing_le bs; omega)
      have outlen := (SearchCounter.successor_length bs).trans len
      have fixed : Outside u base s k := fun i hi =>
        (ext i (by simpa only [len] using hi)).trans (outside i hi)
      cases again : SearchCounter.more bs with
      | false =>
        have top := ((SearchCounter.increment_value bs).2 again).1
        rw [len] at top
        have noHit : ¬ Hit want test (SearchCounter.number bs) (2^k) := by
          rintro ⟨x,lo,lt,yes⟩
          exact hit ((show x=SearchCounter.number bs by omega) ▸ yes)
        rw [again,countExit] at b
        refine ⟨t+cost,high,u,!want,SearchCounter.successor bs,grow.trans bigger,cap',fixed,
          outlen,out,?_,iff_of_false (by cases want <;> decide) noHit⟩
        rw [travel_add (binder p want) w t cost,a]
        change travelRun (binder p want) w cost _ = atCell (.inr (!want)) pos s ((tm+t)+cost) high u at b
        rwa [Nat.add_assoc tm t cost] at b
      | true =>
        have lt := (SearchCounter.more_iff bs).mp again
        rw [len] at lt
        have number := (SearchCounter.increment_value bs).1 again
        rw [again,countExit] at b
        obtain ⟨v,z,mem,ans,bits,grow',small',ext',width',shape,run,result⟩ := ih (fuel-1)
          (by omega) (SearchCounter.successor bs) u (tm+t+cost) high outlen (by omega) fixed
          ((ext s (Or.inl (by omega))).trans guardCell) out ((room.trans grow).trans bigger) cap'
        rw [number] at result
        refine ⟨(t+cost)+v,z,mem,ans,bits,(grow.trans bigger).trans grow',small',ext',width',shape,?_,
          result.trans (skip_miss want test _ _ hit)⟩
        let host := binder p want
        let start := beginAt host pos s tm pk m
        have cycleRun := (travel_add host w t cost start).trans
          ((congrArg (travelRun host w cost) a).trans b)
        have path := (travel_add host w (t+cost) v start).trans
          ((congrArg (travelRun host w v) cycleRun).trans run)
        exact path.trans (congrArg (fun elapsed => atCell (n:=(binder p want).states)
          (.inr ans) pos s elapsed z mem) (by omega : (tm+t+cost)+v=tm+((t+cost)+v)))

def slotFor (ans : Bool) (j : Fin 5) : Fin 10 :=
  if ans then ⟨5+j.val,by have h:=j.isLt; omega⟩ else ⟨j.val,by have h:=j.isLt; omega⟩

def cleanAction (ans : Bool) (j : Nat) (v : Option Bool) : TapeMachine.Action 10 :=
  match j with
  | 0 => .move (slotFor ans 1) v .stay .right
  | 1 => if v.isSome then .move (slotFor ans 1) v .stay .right
         else .move (slotFor ans 2) v .stay .stay
  | 2 => .move (slotFor ans 3) v .stay .left
  | 3 => match v with
    | some _ => .move (slotFor ans 3) (some false) .stay .left
    | none => .move (slotFor ans 4) none .stay .left
  | _ => if v.isSome then .move (slotFor ans 4) v .stay .left else .halt ans

def cleanTable (q : Fin 10) (v : Option Bool) : TapeMachine.Action 10 :=
  if q.val < 5 then cleanAction false q.val v else cleanAction true (q.val-5) v

def cleanerProgram := device (0 : Fin 10) cleanTable

def across (ans : Bool) (q : Fin 2) := slotFor ans (if q=0 then 0 else 1)

theorem walker_rule (ans : Bool) (q : Fin 2) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    cleanerProgram.transition (across ans q) sym v =
      branchAction (across ans) (fun _ => .inl (slotFor ans 2)) v (walker.transition q sym v) := by
  fin_cases q <;> cases ans <;> cases v <;> rfl

theorem clean_step (w : TapeMachine.Word) (pos x y tm pk : Nat) (m u : Memory)
    (q r : Fin 10) (v : Option Bool) (d : TapeMachine.Motion)
    (op : cleanTable q (m x) = .move r v .stay d) (dest : TapeMachine.shift x d=y)
    (mem : SearchCounter.put m x v=u) (fit : pos ≤ w.length+1) (room : y+1 ≤ pk) :
    TapeMachine.tick cleanerProgram w (atCell (.inl q) pos x tm pk m) =
      atCell (.inl r) pos y (tm+1) pk u := by
  change TapeMachine.perform w (atCell (.inl q) pos x tm pk m) (cleanTable q (m x)) = _
  rw [op]
  change atCell (.inl r) (min pos (w.length+1)) (TapeMachine.shift x d) (tm+1)
    (max pk (TapeMachine.shift x d+1)) (SearchCounter.put m x v) = _
  rw [dest,mem,min_eq_left fit,max_eq_left room]

/-- At offset j the cells to the right of the cursor are already restored. -/
def splice (base dirty : Memory) (edge : Nat) : Memory := fun i =>
  if i ≤ edge then dirty i else base i

theorem splice_step (base dirty : Memory) (x : Nat) :
    SearchCounter.put (splice base dirty (x+1)) (x+1) (base (x+1)) = splice base dirty x := by
  funext i
  by_cases eqn : i=x+1
  · subst i; simp [SearchCounter.put,splice]
  · have same : i ≤ x+1 ↔ i ≤ x := by omega
    simp only [SearchCounter.put,ite_eq_right eqn,splice,same]

theorem descend (w : TapeMachine.Word) (q : Fin 10) (pos g pk : Nat) (m : Nat → Memory)
    (n : Nat) (one : ∀ j < n, ∀ time, TapeMachine.tick cleanerProgram w
      (atCell (.inl q) pos (g+(j+1)) time pk (m (j+1))) =
        atCell (.inl q) pos (g+j) (time+1) pk (m j)) (tm : Nat) :
    travelRun cleanerProgram w n (atCell (.inl q) pos (g+n) tm pk (m n)) =
      atCell (.inl q) pos g (tm+n) pk (m 0) := by
  induction n generalizing tm with
  | zero => rfl
  | succ n ih =>
    change travelRun cleanerProgram w n (TapeMachine.tick cleanerProgram w (atCell (.inl q) pos (g+(n+1)) tm pk (m (n+1)))) = _
    rw [one n (by omega)]
    have tail := ih (fun j hj => one j (by omega)) (tm+1)
    exact tail.trans (congrArg (fun elapsed => atCell (.inl q) pos g elapsed pk (m 0))
      (show (tm+1)+n=tm+(n+1) by omega))

theorem join_runs {p : TapeMachine.Program} {w : TapeMachine.Word} {t u : Nat}
    {a b c : TapeMachine.Config p.states} (first : travelRun p w t a=b)
    (second : travelRun p w u b=c) : travelRun p w (t+u) a=c := by
  rw [travel_add p w t u,first,second]

theorem single {p : TapeMachine.Program} {w : TapeMachine.Word} {a b : TapeMachine.Config p.states}
    (step : TapeMachine.tick p w a=b) : travelRun p w 1 a=b := step

theorem field_end (m : Memory) (a : Nat) (bs : List Bool)
    (hf : SearchCounter.Field m a bs) : m (a+bs.length)=none := by
  induction bs generalizing a with
  | nil => exact hf
  | cons b bs ih =>
    simpa only [List.length_cons,show a+1+bs.length=a+(bs.length+1) by omega] using ih (a+1) hf.2

theorem cleanup (ans : Bool) (w : TapeMachine.Word) (base dirty : Memory)
    (g pos tm pk : Nat) (parent bits : List Bool)
    (fit : pos ≤ w.length+1) (guardCell : base g=none)
    (parentField : SearchCounter.Field base (g+1) parent) :
    let s := g+parent.length+1
    let k := bits.length
    Outside dirty base s k → SearchCounter.Field base (s+1) (List.replicate k false) →
    SearchCounter.Field dirty (s+1) bits → s+1 ≤ pk →
    travelRun cleanerProgram w (2*k+parent.length+5)
        (atCell (.inl (slotFor ans 0)) pos s tm pk dirty) =
      atCell (.inr ans) pos g (tm+(2*k+parent.length+5)) (max pk (s+k+2)) base := by
  let h := parent.length
  let s := g+h+1
  let k := bits.length
  let high := max pk (s+k+2)
  dsimp only
  intro fixed zeros field room
  have cap : s+k+2 ≤ high := le_max_right _ _
  have cross := cross_field w dirty pos s tm pk bits fit field
  have prefixRun := mapped_run walker cleanerProgram (across ans) (fun _ => .inl (slotFor ans 2))
    (walker_rule ans) w (k+2) (beginAt walker pos s tm pk dirty) fit room
    (congrArg TapeMachine.Config.clock cross)
  change travelRun walker w (k+2) (beginAt walker pos s tm pk dirty) = _ at cross
  rw [cross] at prefixRun
  change travelRun cleanerProgram w (k+2) (atCell (.inl (slotFor ans 0)) pos s tm pk dirty) =
    atCell (.inl (slotFor ans 2)) pos (s+k+1) (tm+(k+2)) high dirty at prefixRun
  let mem := fun j => splice base dirty (s+j)
  have startMem : mem k=dirty := by
    funext i
    by_cases hi : i ≤ s+k
    · simp [mem,splice,hi]
    · change (if i ≤ s+k then dirty i else base i) = dirty i
      rw [ite_eq_right hi]
      exact (fixed i (Or.inr (by omega))).symm
  have endMem : mem 0=base := by
    funext i
    by_cases hi : i ≤ s
    · change (if i ≤ s then dirty i else base i) = base i
      rw [ite_eq_left hi]
      exact fixed i (Or.inl (by omega))
    · exact ite_eq_right (show ¬ i ≤ s+0 from hi)
  have down := clean_step w pos (s+k+1) (s+k) (tm+(k+2)) high dirty dirty (slotFor ans 2)
    (slotFor ans 3) (dirty (s+k+1)) .left (by cases ans <;> rfl)
    (by change s+k+1-1=s+k; omega) (SearchCounter.put_read _ _) fit (by omega)
  have clear := descend w (slotFor ans 3) pos s high mem k (by
    intro j hj time
    let x := s+(j+1)
    have live := SearchCounter.field_inside dirty bits (s+1) j field hj
    have atPos : mem (j+1) x=dirty x := ite_eq_left (le_refl _)
    have old : ∃ b, dirty x=some b := by
      cases e : dirty x with
      | none =>
        exfalso
        apply live
        simpa only [x,show s+(j+1)=s+1+j by omega] using e
      | some b => exact ⟨b,rfl⟩
    obtain ⟨b,val⟩ := old
    have z := zero_digit base k (s+1) j zeros hj
    have zx : base x=some false := by simpa only [x,show s+(j+1)=s+1+j by omega] using z
    apply clean_step w pos x (s+j) time high (mem (j+1)) (mem j) _ _ (some false) .left
    · rw [atPos,val]; cases ans <;> rfl
    · change s+(j+1)-1=s+j; omega
    · rw [← zx]
      exact splice_step base dirty (s+j)
    · exact fit
    · omega) ((tm+(k+2))+1)
  rw [startMem,endMem] at clear
  have sep := field_end base (g+1) parent parentField
  have parentStop : g+1+parent.length=s := by dsimp only [s,h]; omega
  rw [parentStop] at sep
  let t := (tm+(k+2)+1)+k
  have back := clean_step w pos s (g+h) t high base base (slotFor ans 3) (slotFor ans 4) (base s)
    .left (by rw [sep]; cases ans <;> rfl) (by change g+h+1-1=g+h; omega)
    (SearchCounter.put_read _ _) fit (by change s ≤ high; omega)
  have walk := descend w (slotFor ans 4) pos g high (fun _ => base) h (by
    intro j hj time
    have cell := SearchCounter.field_inside base parent (g+1) j parentField hj
    apply clean_step w pos (g+(j+1)) (g+j) time high base base _ _ (base (g+(j+1))) .left
    · cases e : base (g+(j+1)) with
      | none => exact False.elim (cell (by simpa only [show g+(j+1)=g+1+j by omega] using e))
      | some b => cases ans <;> rfl
    · change g+(j+1)-1=g+j; omega
    · exact SearchCounter.put_read _ _
    · exact fit
    · dsimp only [s] at cap; omega) (t+1)
  have stop : TapeMachine.tick cleanerProgram w (atCell (.inl (slotFor ans 4)) pos g (t+1+h) high base) =
      atCell (.inr ans) pos g (t+1+h+1) high base := by
    change TapeMachine.perform w _ (cleanTable (slotFor ans 4) (base g)) = _
    rw [guardCell]; cases ans <;> rfl
  change travelRun cleanerProgram w (2*k+h+5) (atCell (.inl (slotFor ans 0)) pos s tm pk dirty) =
    atCell (.inr ans) pos g (tm+(2*k+h+5)) high base
  have path := join_runs (join_runs (join_runs (join_runs (join_runs prefixRun (single down))
    clear) (single back)) walk) (single stop)
  have fuel : k+2+1+k+1+h+1=2*k+h+5 := by omega
  change travelRun cleanerProgram w (k+2+1+k+1+h+1) _ =
    atCell (.inr ans) pos g (t+1+h+1) high base at path
  have clock : t+1+h+1=tm+(2*k+h+5) := by dsimp only [t]; omega
  rw [fuel,clock] at path
  exact path

/-- Replace either halt of the child search by a jump into cleanup.
The successful and exhausted paths both carry their original verdict. -/
def routed (p : TapeMachine.Program) : TapeMachine.Program where
  states := p.states+10
  start := writerState 10 p.start
  transition q sym v :=
    if h : q.val < p.states then
      branchAction (writerState 10) (fun b => .inl (simState p.states (slotFor b 0))) v
        (p.transition ⟨q.val,h⟩ sym v)
    else
      let z : Fin 10 := ⟨q.val-p.states,by have lim := q.isLt; omega⟩
      branchAction (simState p.states) (fun b => .inr b) v (cleanTable z v)

theorem search_rule (p : TapeMachine.Program) (q : Fin p.states) (sym : TapeMachine.InputSymbol)
    (v : Option Bool) : (routed p).transition (writerState 10 q) sym v =
      branchAction (writerState 10) (fun b => .inl (simState p.states (slotFor b 0))) v
        (p.transition q sym v) := by
  simp only [routed,writerState,dite_eq_left q.isLt]

theorem return_rule (p : TapeMachine.Program) (q : Fin 10) (sym : TapeMachine.InputSymbol)
    (v : Option Bool) : (routed p).transition (simState p.states q) sym v =
      branchAction (simState p.states) (fun b => .inr b) v (cleanerProgram.transition q sym v) := by
  have miss : ¬ p.states+q.val < p.states := by omega
  let u : Fin 10 := ⟨p.states+q.val-p.states,by have h := q.isLt; omega⟩
  have eqn : u=q := Fin.ext (by change p.states+q.val-p.states=q.val; omega)
  unfold routed
  dsimp only
  rw [dite_eq_right (show ¬ (simState p.states q).val < p.states from miss)]
  change branchAction _ _ v (cleanTable u v) = _
  rw [eqn]; rfl

def childService (p : TapeMachine.Program) (want : Bool) := sequence walker (routed (binder p want))

def quantify (want : Bool) (k : Nat) (test : Nat → Bool) :=
  if want then WitnessBase.scan test (2^k-1) else WitnessSearch.every test (2^k-1)

theorem child_call (p : TapeMachine.Program) (want : Bool) (w : TapeMachine.Word)
    (test : Nat → Bool) (base : Memory) (g k pos tm pk cap : Nat) (parent : List Bool)
    (fit : pos ≤ w.length+1) (guardCell : base g=none)
    (parentField : SearchCounter.Field base (g+1) parent) (room : g+1 ≤ pk) (bound : pk ≤ cap) :
    let s := g+parent.length+1
    s+k+2 ≤ cap → base s=none → SearchCounter.Field base (s+1) (List.replicate k false) →
    BodySpec p w test base s k pos cap →
    ∃ t high, pk ≤ high ∧ high ≤ cap ∧
      travelRun (childService p want) w t (beginAt (childService p want) pos g tm pk base) =
        atCell (.inr (quantify want k test)) pos g (tm+t) high base := by
  let s := g+parent.length+1
  let u := parent.length+2
  let pk1 := max pk (s+1)
  dsimp only
  intro space blank zeros spec
  change s+k+2 ≤ cap at space
  have room1 : s+1 ≤ pk1 := le_max_right _ _
  have bound1 : pk1 ≤ cap := max_le bound (by omega)
  have powPos : 0 < (2:Nat)^k := by positivity
  obtain ⟨v,h,dirty,ans,bits,mon,small,ext,len,shape,run,hit⟩ :=
    final_field p want w test base s k pos cap fit space spec (2^k-1) (List.replicate k false)
      base (tm+u) pk1 (by simp only [List.length_replicate]) (by rw [SearchCounter.FieldInit.zeros_value]; omega)
      (fun _ _ => rfl) blank zeros room1 bound1
  have verdict : ans=quantify want k test := scan_verdict want ans test k
    (by simpa only [Hit,SearchCounter.FieldInit.zeros_value,Nat.zero_le,true_and] using hit)
  let inner := binder p want
  let host := routed inner
  have first := mapped_run inner host (writerState 10)
    (fun b => .inl (simState inner.states (slotFor b 0))) (search_rule inner) w v
    (beginAt inner pos s (tm+u) pk1 base) fit room1 (congrArg TapeMachine.Config.clock run)
  change travelRun inner w v (beginAt inner pos s (tm+u) pk1 base) = _ at run
  rw [run] at first
  change travelRun host w v (beginAt host pos s (tm+u) pk1 base) =
    atCell (.inl (simState inner.states (slotFor ans 0))) pos s (tm+u+v) h dirty at first
  have clean := cleanup ans w base dirty g pos (tm+u+v) h parent bits fit guardCell parentField
  dsimp only at clean
  rw [len] at clean
  have done' := clean ext zeros shape (room1.trans mon)
  let cost := 2*k+parent.length+5
  let high := max h (s+k+2)
  let c := atCell (.inl (slotFor ans 0)) pos s (tm+u+v) h dirty
  change travelRun cleanerProgram w cost c = atCell (.inr ans) pos g ((tm+u+v)+cost) high base at done'
  have last := mapped_run cleanerProgram host (simState inner.states) (fun b => .inr b)
    (return_rule inner) w cost c fit (room1.trans mon) (congrArg TapeMachine.Config.clock done')
  rw [done'] at last
  change travelRun host w cost (atCell (.inl (simState inner.states (slotFor ans 0))) pos s
    (tm+u+v) h dirty) = atCell (.inr ans) pos g ((tm+u+v)+cost) high base at last
  have combined := join_runs first last
  have parentRun := cross_field w base pos g tm pk parent fit parentField
  have hand := timed_handoff walker host w pos g tm pk pos s pk1 u (v+cost) base base true fit room parentRun
  rw [combined] at hand
  refine ⟨u+(v+cost),high,(le_max_left pk (s+1)).trans (mon.trans (le_max_left _ _)),
    max_le small space,?_⟩
  change travelRun (childService p want) w (u+(v+cost)) _ =
    atCell (.inr ans) pos g ((tm+u+v)+cost) high base at hand
  have clockEq : ((tm+u+v)+cost) = tm+(u+(v+cost)) := by omega
  exact hand.trans ((congrArg
    (fun elapsed => atCell (n:=(childService p want).states) (.inr ans) pos g elapsed high base)
    clockEq).trans (congrArg
      (fun b => atCell (n:=(childService p want).states) (.inr b) pos g (tm+(u+(v+cost))) high base)
      verdict))

/-- A body indexed by both the parent and child assignments can be quantified
over the child and reused by the ordinary binder at the parent delimiter. -/
theorem nested_body (p : TapeMachine.Program) (want : Bool) (w : TapeMachine.Word)
    (test : Nat → Nat → Bool) (base : Memory) (g h k pos cap : Nat) (fit : pos ≤ w.length+1)
    (space : g+h+1+k+2 ≤ cap)
    (zeros : SearchCounter.Field base (g+h+1+1) (List.replicate k false))
    (services : ∀ (bs : List Bool) (m : Memory), bs.length=h → Outside m base g h →
      m g=none → SearchCounter.Field m (g+1) bs →
        BodySpec p w (test (SearchCounter.number bs)) m (g+h+1) k pos cap) :
    BodySpec (childService p want) w (fun x => quantify want k (test x)) base g h pos cap := by
  intro bs m tm pk len out guardCell field room bound
  have run := child_call p want w (test (SearchCounter.number bs)) m g k pos tm pk cap bs
    fit guardCell field room bound
  dsimp only at run
  rw [len] at run
  have blank := field_end m (g+1) bs field
  have child := SearchCounter.field_agree base m (List.replicate k false) (g+h+1+1)
    (fun i hi => out i (Or.inr (by omega))) zeros
  exact run space (by simpa only [len,show g+1+h=g+h+1 by omega] using blank) child
    (services bs m len out guardCell field)

/-- Use the two adjacent fields of an allocated stack to run two bounded
quantifiers. The inner body may depend on both assignments. -/
theorem stack_pair (p : TapeMachine.Program) (outer inner : Bool) (w : TapeMachine.Word)
    (test : Nat → Nat → Bool) (base : Memory) (d g k pos tm pk cap : Nat)
    (stack : Stack base (d+1) g k) (fit : pos ≤ w.length+1)
    (space : g+k+1+2*k+2 ≤ cap) (room : g+1 ≤ pk) (bound : pk ≤ cap)
    (services : ∀ (bs : List Bool) (m : Memory), bs.length=k → Outside m base g k →
      m g=none → SearchCounter.Field m (g+1) bs →
        BodySpec p w (test (SearchCounter.number bs)) m (g+k+1) (2*k) pos cap) :
    ∃ t high u ans, high ≤ cap ∧ Outside u base g k ∧
      travelRun (binder (childService p inner) outer) w t
        (beginAt (binder (childService p inner) outer) pos g tm pk base) =
          atCell (.inr ans) pos g (tm+t) high u ∧
      ans=quantify outer k (fun x => quantify inner (2*k) (test x)) := by
  have child := stack_at base 0 d (g+k+1) (2*k) (Nat.zero_le _) stack.2
  simp only [lastGuard,pow_zero,Nat.mul_one] at child
  have body := nested_body p inner w test base g k (2*k) pos cap fit space child.2 services
  obtain ⟨t,high,u,ans,small,ext,run,hit⟩ := from_zero (childService p inner) outer w
    (fun x => quantify inner (2*k) (test x)) base g k pos tm pk cap fit (by omega)
    body stack.1.1 stack.1.2 room bound
  exact ⟨t,high,u,ans,small,ext,run,scan_verdict outer ans _ k hit⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn
