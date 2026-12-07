module

public import PresburgerSearchWidth

/-! A physical bounded quantifier loop. Both services return on their last
clocked instruction. Body success short-circuits; a mismatch invokes the
binary counter. Overflow returns the exhausted quantifier verdict. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder

def branchAction {n k : Nat} (live : Fin k → Fin n) (exit : Bool → Sum (Fin n) Bool)
    (cell : Option Bool) : TapeMachine.Action k → TapeMachine.Action n
  | .move u v di dw => .move (live u) v di dw
  | .halt ans => match exit ans with
    | .inl q => .move q cell .stay .stay
    | .inr b => .halt b

def mapped {n k : Nat} (live : Fin k → Fin n) (exit : Bool → Sum (Fin n) Bool)
    (c : TapeMachine.Config k) : TapeMachine.Config n :=
  atCell (match c.control with | .inl q => .inl (live q) | .inr b => exit b)
    c.inputPos c.workPos c.clock c.peak c.tape

def bodyExit (body : TapeMachine.Program) (want b : Bool) : Sum (Fin (body.states+4)) Bool :=
  if b=want then .inr want else .inl (simState body.states (0 : Fin 4))

def countExit (body : TapeMachine.Program) (want b : Bool) : Sum (Fin (body.states+4)) Bool :=
  if b then .inl (writerState 4 body.start) else .inr (!want)

def binder (body : TapeMachine.Program) (want : Bool) : TapeMachine.Program where
  states := body.states+4
  start := writerState 4 body.start
  transition q sym v :=
    if h : q.val < body.states then
      branchAction (writerState 4) (bodyExit body want) v (body.transition ⟨q.val,h⟩ sym v)
    else
      let u : Fin 4 := ⟨q.val-body.states,by have lim := q.isLt; omega⟩
      branchAction (simState body.states) (countExit body want) v (SearchCounter.code u v)

theorem body_rule (p : TapeMachine.Program) (want : Bool) (q : Fin p.states)
    (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (binder p want).transition (writerState 4 q) sym v =
      branchAction (writerState 4) (bodyExit p want) v (p.transition q sym v) := by
  simp only [binder,writerState,dite_eq_left q.isLt]

theorem counter_rule (p : TapeMachine.Program) (want : Bool) (q : Fin 4)
    (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (binder p want).transition (simState p.states q) sym v =
      branchAction (simState p.states) (countExit p want) v
        (SearchCounter.machine.transition q sym v) := by
  have miss : ¬ p.states+q.val < p.states := by omega
  let u : Fin 4 := ⟨p.states+q.val-p.states,by have h := q.isLt; omega⟩
  have eqn : u=q := Fin.ext (by change p.states+q.val-p.states=q.val; omega)
  unfold binder
  dsimp only
  rw [dite_eq_right (show ¬ (simState p.states q).val < p.states from miss)]
  change branchAction _ _ v (SearchCounter.code u v) = _
  rw [eqn]; rfl

theorem mapped_step (p host : TapeMachine.Program) (live : Fin p.states → Fin host.states)
    (exit : Bool → Sum (Fin host.states) Bool)
    (rule : ∀ q sym v, host.transition (live q) sym v = branchAction live exit v (p.transition q sym v))
    (w : TapeMachine.Word) (q : Fin p.states) (pos x tm pk : Nat) (m : Memory)
    (fit : pos ≤ w.length+1) (room : x+1 ≤ pk) :
    let c := atCell (.inl q) pos x tm pk m
    TapeMachine.tick host w (mapped live exit c) = mapped live exit (TapeMachine.tick p w c) := by
  let c := atCell (.inl q) pos x tm pk m
  change TapeMachine.perform w (mapped live exit c)
    (host.transition (live q) (TapeMachine.scanInput w pos) (m x)) =
    mapped live exit (TapeMachine.perform w c (p.transition q (TapeMachine.scanInput w pos) (m x)))
  rw [rule]
  cases p.transition q (TapeMachine.scanInput w pos) (m x) with
  | move u v di dw => rfl
  | halt ans =>
    cases he : exit ans with
    | inr b => simp only [branchAction,he,mapped,TapeMachine.perform,c,atCell]
    | inl u =>
      simp only [branchAction,he,mapped,TapeMachine.perform,c,atCell,TapeMachine.shift,
        min_eq_left fit,max_eq_left room,keep_cell]

theorem mapped_run (p host : TapeMachine.Program) (live : Fin p.states → Fin host.states)
    (exit : Bool → Sum (Fin host.states) Bool)
    (rule : ∀ q sym v, host.transition (live q) sym v = branchAction live exit v (p.transition q sym v))
    (w : TapeMachine.Word) (t : Nat) (c : TapeMachine.Config p.states)
    (fit : c.inputPos ≤ w.length+1) (room : c.workPos+1 ≤ c.peak)
    (clock : (travelRun p w t c).clock = c.clock+t) :
    travelRun host w t (mapped live exit c) = mapped live exit (travelRun p w t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rcases c with ⟨ctl,pos,x,m,tm,pk⟩
    cases ctl with
    | inr b =>
      change (travelRun p w (t+1) (atCell (.inr b) pos x tm pk m)).clock=tm+(t+1) at clock
      rw [stopped_run] at clock
      change tm=tm+(t+1) at clock
      omega
    | inl q =>
      let c := atCell (.inl q) pos x tm pk m
      let u := TapeMachine.tick p w c
      have safe : u.inputPos ≤ w.length+1 ∧ u.workPos+1 ≤ u.peak ∧ u.clock=tm+1 := by
        let op := p.transition q (TapeMachine.scanInput w pos) (m x)
        change (TapeMachine.perform w c op).inputPos ≤ w.length+1 ∧
          (TapeMachine.perform w c op).workPos+1 ≤ (TapeMachine.perform w c op).peak ∧
          (TapeMachine.perform w c op).clock=tm+1
        cases op with
        | halt b => exact ⟨fit,room,rfl⟩
        | move z v di dw => exact ⟨min_le_right _ _,le_max_right _ _,rfl⟩
      have later : (travelRun p w t u).clock=u.clock+t := by
        change (travelRun p w t u).clock=tm+(t+1) at clock
        rw [clock,safe.2.2]; omega
      change travelRun host w t (TapeMachine.tick host w (mapped live exit c)) =
        mapped live exit (travelRun p w t u)
      rw [mapped_step p host live exit rule w q pos x tm pk m fit room]
      exact ih u safe.1 safe.2.1 later

theorem on_body (p : TapeMachine.Program) (want ans : Bool) (w : TapeMachine.Word)
    (pos g tm pk t high : Nat) (m : Memory) (fit : pos ≤ w.length+1) (room : g+1 ≤ pk)
    (body : travelRun p w t (beginAt p pos g tm pk m) = atCell (.inr ans) pos g (tm+t) high m) :
    travelRun (binder p want) w t (beginAt (binder p want) pos g tm pk m) =
      atCell (bodyExit p want ans) pos g (tm+t) high m := by
  have h := mapped_run p (binder p want) (writerState 4) (bodyExit p want) (body_rule p want)
    w t (beginAt p pos g tm pk m) fit room (congrArg TapeMachine.Config.clock body)
  rw [body] at h
  exact h

theorem counter_agrees (w : TapeMachine.Word) (t : Nat) (c : TapeMachine.Config 4) :
    travelRun SearchCounter.machine w t c = SearchCounter.run w t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => exact ih _

theorem on_counter (p : TapeMachine.Program) (want : Bool) (w : TapeMachine.Word)
    (bs : List Bool) (m : Memory) (pos g tm pk : Nat) (fit : pos ≤ w.length+1)
    (room : g+1 ≤ pk) (guardCell : m g=none) (field : SearchCounter.Field m (g+1) bs) :
    let cost := 2*SearchCounter.trailing bs+3
    let high := max pk (g+SearchCounter.trailing bs+2)
    ∃ u : Memory, travelRun (binder p want) w cost
        (atCell (.inl (simState p.states (0 : Fin 4))) pos g tm pk m) =
        atCell (countExit p want (SearchCounter.more bs)) pos g (tm+cost) high u ∧
      SearchCounter.Field u (g+1) (SearchCounter.successor bs) ∧
      ∀ i, i < g+1 ∨ g+1+bs.length ≤ i → u i=m i := by
  obtain ⟨u,run,out,ext⟩ := SearchCounter.counter_cycle w bs m g pos tm pk fit guardCell field
  rw [← counter_agrees] at run
  have h := mapped_run SearchCounter.machine (binder p want) (simState p.states) (countExit p want)
    (counter_rule p want) w _ (beginAt SearchCounter.machine pos g tm pk m) fit room
    (congrArg TapeMachine.Config.clock run)
  change travelRun (binder p want) w _ _ =
    mapped _ _ (travelRun SearchCounter.machine w _ (SearchCounter.frame (.inl SearchCounter.machine.start) pos g tm pk m)) at h
  rw [run] at h
  exact ⟨u,h,out,ext⟩

/-- External data may contain prior binder assignments or saved syntax.
The body may use scratch space during a call and restores its tape on return. -/
def Outside (m base : Memory) (g k : Nat) : Prop :=
  ∀ i, i < g+1 ∨ g+1+k ≤ i → m i=base i

def BodySpec (p : TapeMachine.Program) (w : TapeMachine.Word) (test : Nat → Bool)
    (base : Memory) (g k pos cap : Nat) : Prop :=
  ∀ (bs : List Bool) (m : Memory) (tm pk : Nat), bs.length=k → Outside m base g k →
    m g=none → SearchCounter.Field m (g+1) bs → g+1 ≤ pk → pk ≤ cap →
    ∃ t high, pk ≤ high ∧ high ≤ cap ∧ travelRun p w t (beginAt p pos g tm pk m) =
      atCell (.inr (test (SearchCounter.number bs))) pos g (tm+t) high m

def Hit (want : Bool) (test : Nat → Bool) (lo top : Nat) : Prop :=
  ∃ i, lo ≤ i ∧ i < top ∧ test i=want

theorem skip_miss (want : Bool) (test : Nat → Bool) (x top : Nat) (miss : test x ≠ want) :
    Hit want test (x+1) top ↔ Hit want test x top := by
  constructor
  · rintro ⟨i,h,lt,b⟩
    exact ⟨i,by omega,lt,b⟩
  · rintro ⟨i,h,lt,b⟩
    have ne : i ≠ x := fun eqn => miss (eqn ▸ b)
    exact ⟨i,by omega,lt,b⟩

/-- Induct on the number of candidates still to try. Fuel is used only
in the proof. The machine detects the last candidate by physical overflow. -/
theorem search_suffix (p : TapeMachine.Program) (want : Bool) (w : TapeMachine.Word)
    (test : Nat → Bool) (base : Memory) (g k pos cap : Nat) (fit : pos ≤ w.length+1)
    (space : g+k+2 ≤ cap) (spec : BodySpec p w test base g k pos cap) (fuel : Nat) :
    ∀ (bs : List Bool) (m : Memory) (tm pk : Nat), bs.length=k →
    SearchCounter.number bs+(fuel+1)=2^k → Outside m base g k → m g=none →
    SearchCounter.Field m (g+1) bs → g+1 ≤ pk → pk ≤ cap →
    ∃ t high u ans, high ≤ cap ∧ Outside u base g k ∧
      travelRun (binder p want) w t (beginAt (binder p want) pos g tm pk m) =
        atCell (.inr ans) pos g (tm+t) high u ∧
      (ans=want ↔ Hit want test (SearchCounter.number bs) (2^k)) := by
  induction fuel with
  | zero =>
    intro bs m tm pk len last clean guardCell field room bound
    obtain ⟨t,h,grow,small,call⟩ := spec bs m tm pk len clean guardCell field room bound
    have a := on_body p want _ w pos g tm pk t h m fit room call
    by_cases hit : test (SearchCounter.number bs)=want
    · rw [bodyExit,ite_eq_left hit] at a
      exact ⟨t,h,m,want,small,clean,a,iff_of_true rfl ⟨_,le_rfl,by omega,hit⟩⟩
    · rw [bodyExit,ite_eq_right hit] at a
      obtain ⟨u,b,out,ext⟩ := on_counter p want w bs m pos g (tm+t) h fit (room.trans grow) guardCell field
      have done' : SearchCounter.more bs=false := by
        cases e : SearchCounter.more bs with
        | false => rfl
        | true => have lt := (SearchCounter.more_iff bs).mp e; rw [len] at lt; omega
      rw [done',countExit] at b
      let cost := 2*SearchCounter.trailing bs+3
      let high := max h (g+SearchCounter.trailing bs+2)
      have cap' : high ≤ cap := max_le small (by have le := SearchCounter.trailing_le bs; omega)
      have outside : Outside u base g k := fun i hi =>
        (ext i (by simpa only [len] using hi)).trans (clean i hi)
      have noHit : ¬ Hit want test (SearchCounter.number bs) (2^k) := by
        rintro ⟨i,lo,lt,yes⟩
        have same : i=SearchCounter.number bs := by omega
        exact hit (same ▸ yes)
      refine ⟨t+cost,high,u,!want,cap',outside,?_,iff_of_false (by cases want <;> decide) noHit⟩
      rw [travel_add (binder p want) w t cost,a]
      change travelRun (binder p want) w cost _ = atCell (.inr (!want)) pos g ((tm+t)+cost) high u at b
      rwa [Nat.add_assoc tm t cost] at b
  | succ fuel ih =>
    intro bs m tm pk len left clean guardCell field room bound
    obtain ⟨t,h,grow,small,call⟩ := spec bs m tm pk len clean guardCell field room bound
    have a := on_body p want _ w pos g tm pk t h m fit room call
    by_cases hit : test (SearchCounter.number bs)=want
    · rw [bodyExit,ite_eq_left hit] at a
      exact ⟨t,h,m,want,small,clean,a,iff_of_true rfl ⟨_,le_rfl,by omega,hit⟩⟩
    · rw [bodyExit,ite_eq_right hit] at a
      obtain ⟨u,b,out,ext⟩ := on_counter p want w bs m pos g (tm+t) h fit (room.trans grow) guardCell field
      have again : SearchCounter.more bs=true := (SearchCounter.more_iff bs).mpr (by rw [len]; omega)
      rw [again,countExit] at b
      let cost := 2*SearchCounter.trailing bs+3
      let high := max h (g+SearchCounter.trailing bs+2)
      have cap' : high ≤ cap := max_le small (by have le := SearchCounter.trailing_le bs; omega)
      have outside : Outside u base g k := fun i hi =>
        (ext i (by simpa only [len] using hi)).trans (clean i hi)
      have nextVal := (SearchCounter.increment_value bs).1 again
      obtain ⟨v,z,mem,ans,small',clean',run,res⟩ :=
        ih (SearchCounter.successor bs) u ((tm+t)+cost) high ((SearchCounter.successor_length bs).trans len)
          (by omega) outside ((ext g (Or.inl (by omega))).trans guardCell) out
          ((room.trans grow).trans (le_max_left _ _)) cap'
      rw [nextVal] at res
      refine ⟨(t+cost)+v,z,mem,ans,small',clean',?_,res.trans (skip_miss want test _ _ hit)⟩
      let host := binder p want
      let start := beginAt host pos g tm pk m
      have cycleRun := (travel_add host w t cost start).trans
        ((congrArg (travelRun host w cost) a).trans b)
      have path := (travel_add host w (t+cost) v start).trans
        ((congrArg (travelRun host w v) cycleRun).trans run)
      exact path.trans (congrArg (fun elapsed => atCell (n:=(binder p want).states) (.inr ans) pos g elapsed z mem) (by omega :
        (tm+t+cost)+v = tm+((t+cost)+v)))

theorem from_zero (p : TapeMachine.Program) (want : Bool) (w : TapeMachine.Word)
    (test : Nat → Bool) (m : Memory) (g k pos tm pk cap : Nat) (fit : pos ≤ w.length+1)
    (space : g+k+2 ≤ cap) (spec : BodySpec p w test m g k pos cap) (blank : m g=none)
    (field : SearchCounter.Field m (g+1) (List.replicate k false)) (room : g+1 ≤ pk) (bound : pk ≤ cap) :
    ∃ t high u ans, high ≤ cap ∧ Outside u m g k ∧
      travelRun (binder p want) w t (beginAt (binder p want) pos g tm pk m) =
        atCell (.inr ans) pos g (tm+t) high u ∧
      (ans=want ↔ ∃ x < 2^k, test x=want) := by
  have posPow : 0 < (2 : Nat)^k := by positivity
  obtain ⟨t,h,u,ans,small,ext,run,out⟩ := search_suffix p want w test m g k pos cap fit space spec
    (2^k-1) (List.replicate k false) m tm pk (by simp only [List.length_replicate])
    (by rw [SearchCounter.FieldInit.zeros_value]; omega) (fun _ _ => rfl) blank field room bound
  refine ⟨t,h,u,ans,small,ext,run,?_⟩
  simpa only [Hit,SearchCounter.FieldInit.zeros_value,Nat.zero_le,true_and] using out

/-- Equality with the semantic existential or universal test at an inclusive
cutoff. Universal search looks for the first false body verdict. -/
theorem scan_verdict (want ans : Bool) (test : Nat → Bool) (k : Nat)
    (result : ans=want ↔ ∃ x < 2^k, test x=want) :
    ans = if want then WitnessBase.scan test (2^k-1) else WitnessSearch.every test (2^k-1) := by
  have positive : 0 < (2 : Nat)^k := by positivity
  cases want with
  | true =>
    change ans = WitnessBase.scan test (2^k-1)
    have yes : ans=true ↔ WitnessBase.scan test (2^k-1)=true := by
      rw [result,WitnessBase.scan_correct]
      constructor <;> rintro ⟨x,h,v⟩ <;> exact ⟨x,by omega,v⟩
    cases ans <;> cases h : WitnessBase.scan test (2^k-1) <;> simp_all
  | false =>
    change ans = WitnessSearch.every test (2^k-1)
    have yes : ans=true ↔ WitnessSearch.every test (2^k-1)=true := by
      rw [WitnessSearch.every_correct]
      constructor
      · intro ha x hx
        cases e : test x with
        | true => rfl
        | false =>
          have no := result.mpr ⟨x,by omega,e⟩
          simp [ha] at no
      · intro allTrue
        cases e : ans with
        | true => rfl
        | false =>
          obtain ⟨x,lt,bad⟩ := result.mp e
          have good := allTrue x (by omega)
          simp [good] at bad
    cases ans <;> cases h : WitnessSearch.every test (2^k-1) <;> simp_all

/-- Instantiate the physical loop at the width for binder depth d+1. The
supplied body service is called with the child parameter bound at that depth. -/
theorem at_depth {n : Nat} (A : Original.Syntax (n+1)) (ρ : Env n)
    (p : TapeMachine.Program) (want : Bool) (w : TapeMachine.Word)
    (L d : Nat) (m : Memory) (g pos tm pk cap : Nat)
    (fit : pos ≤ w.length+1) (room : g+1 ≤ pk) (bound : pk ≤ cap) :
    let key := WitnessProjection.Boundary.Growth.WitnessBits.key L
    let k := SearchCounter.depthWidth L (d+1)
    let test := fun x => WitnessSearch.evaluate key A (push x ρ) (SearchCounter.ceiling L (d+1))
    g+k+2 ≤ cap → BodySpec p w test m g k pos cap → m g=none →
    SearchCounter.Field m (g+1) (List.replicate k false) →
    ∃ t high u, high ≤ cap ∧ Outside u m g k ∧
      travelRun (binder p want) w t (beginAt (binder p want) pos g tm pk m) =
        atCell (.inr (WitnessSearch.evaluate key (if want then .ex A else .all A)
          ρ (SearchCounter.ceiling L d))) pos g (tm+t) high u := by
  let key := WitnessProjection.Boundary.Growth.WitnessBits.key L
  let k := SearchCounter.depthWidth L (d+1)
  let test := fun x => WitnessSearch.evaluate key A (push x ρ) (SearchCounter.ceiling L (d+1))
  dsimp only
  intro space spec guardCell field
  obtain ⟨t,h,u,ans,small,ext,run,out⟩ :=
    from_zero p want w test m g k pos tm pk cap fit space spec guardCell field room bound
  have res := scan_verdict want ans test k out
  have eqn : ans = WitnessSearch.evaluate key (if want then .ex A else .all A) ρ
      (SearchCounter.ceiling L d) := by
    have next := SearchCounter.next_ceiling L d
    change WitnessSearch.nextBound key (SearchCounter.ceiling L d) = SearchCounter.ceiling L (d+1) at next
    cases want with
    | false =>
      change ans = WitnessSearch.every (fun x => WitnessSearch.evaluate key A (push x ρ)
        (WitnessSearch.nextBound key (SearchCounter.ceiling L d))) (WitnessSearch.nextBound key (SearchCounter.ceiling L d))
      rw [next]
      exact res
    | true =>
      change ans = WitnessBase.scan (fun x => WitnessSearch.evaluate key A (push x ρ)
        (WitnessSearch.nextBound key (SearchCounter.ceiling L d))) (WitnessSearch.nextBound key (SearchCounter.ceiling L d))
      rw [next]
      exact res
  exact ⟨t,h,u,small,ext,by rw [← eqn]; exact run⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder
