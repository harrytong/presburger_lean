module

public import PresburgerSearchStage

/-! Compare the two words on a staged row, erase that scratch row, and
return the verdict at the original operand delimiter on the original tape. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.WordAdder.OperandStage.EqualityReader

abbrev EqState := Fin 14

def phase (ok : Bool) (j : Fin 7) : EqState :=
  if ok then ⟨7+j.val,by have h := j.isLt; omega⟩ else ⟨j.val,by have h := j.isLt; omega⟩

def inspectSecond (ok a : Bool) (v : Option Bool) : TapeMachine.Action 14 :=
  match v with
  | none => .halt false
  | some b => .move (phase (ok && (a == b)) 0) v .stay .right

def operation (ok : Bool) (j : Nat) (v : Option Bool) : TapeMachine.Action 14 :=
  match j with
  | 0 => match v with
    | none => .move (phase ok 3) none .stay .left
    | some a => .move (phase ok (if a then 2 else 1)) v .stay .right
  | 1 => inspectSecond ok false v
  | 2 => inspectSecond ok true v
  | 3 => if v.isSome then .move (phase ok 3) none .stay .left
         else .move (phase ok 4) v .stay .left
  | 4 => .move (phase ok 5) v .stay .left
  | 5 => .move (phase ok (if v.isSome then 5 else 6)) v .stay .left
  | _ => if v.isSome then .move (phase ok 6) v .stay .left else .halt ok

def table (q : EqState) (v : Option Bool) : TapeMachine.Action 14 :=
  if q.val < 7 then operation false q.val v else operation true (q.val-7) v

def compareRow := device (phase true 0) table

def verdict : Bool → List Column → Bool
  | ok, [] => ok
  | ok, (a,b)::ps => verdict (ok && (a == b)) ps

theorem verdict_zip (xs ys : List Bool) (same : xs.length=ys.length) (ok : Bool) :
    verdict ok (xs.zip ys)=true ↔ ok=true ∧ xs=ys := by
  induction xs generalizing ys ok with
  | nil => cases ys with
    | nil => simp [verdict]
    | cons b ys => simp at same
  | cons a xs ih =>
    cases ys with
    | nil => simp at same
    | cons b ys =>
      change verdict (ok && (a == b)) (xs.zip ys)=true ↔ _
      rw [ih (ys:=ys) (ok:=ok && (a == b)) (by simpa using same)]
      simp only [Bool.and_eq_true,beq_iff_eq,List.cons.injEq,and_assoc]

theorem move_tick (w : TapeMachine.Word) (pos x y tm pk : Nat) (m u : Memory)
    (q r : EqState) (v : Option Bool) (d : TapeMachine.Motion)
    (op : table q (m x) = .move r v .stay d) (dest : TapeMachine.shift x d=y)
    (write : SearchCounter.put m x v=u) (fit : pos ≤ w.length+1) :
    TapeMachine.tick compareRow w (atCell (.inl q) pos x tm pk m) =
      atCell (.inl r) pos y (tm+1) (max pk (y+1)) u := by
  change TapeMachine.perform w (atCell (.inl q) pos x tm pk m) (table q (m x)) = _
  rw [op]
  change atCell (.inl r) (min pos (w.length+1)) (TapeMachine.shift x d) (tm+1)
    (max pk (TapeMachine.shift x d+1)) (SearchCounter.put m x v) = _
  rw [dest,write,min_eq_left fit]

theorem left_tick (w : TapeMachine.Word) (pos x tm pk : Nat) (m u : Memory)
    (q r : EqState) (v : Option Bool)
    (op : table q (m (x+1)) = .move r v .stay .left)
    (write : SearchCounter.put m (x+1) v=u) (fit : pos ≤ w.length+1) (room : x+1 ≤ pk) :
    TapeMachine.tick compareRow w (atCell (.inl q) pos (x+1) tm pk m) =
      atCell (.inl r) pos x (tm+1) pk u := by
  have h := move_tick w pos (x+1) x tm pk m u q r v .left op rfl write fit
  rwa [max_eq_left room] at h

theorem read_pairs (w : TapeMachine.Word) (pos : Nat) (fit : pos ≤ w.length+1)
    (ps : List Column) (m : Memory) (x tm pk : Nat) (ok : Bool)
    (field : SearchCounter.Field m x (weave ps)) (room : x+1 ≤ pk) :
    travelRun compareRow w (2*ps.length) (atCell (.inl (phase ok 0)) pos x tm pk m) =
      atCell (.inl (phase (verdict ok ps) 0)) pos (x+2*ps.length) (tm+2*ps.length)
        (max pk (x+2*ps.length+1)) m := by
  induction ps generalizing x tm pk ok with
  | nil =>
    change atCell (.inl (phase ok 0)) pos x tm pk m =
      atCell (.inl (phase ok 0)) pos x tm (max pk (x+1)) m
    rw [max_eq_left room]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    let matchesSoFar := ok && (a == b)
    let saved := phase ok (if a then 2 else 1)
    have first := move_tick w pos x (x+1) tm pk m m (phase ok 0) saved (m x) .right
      (by rw [field.1]; cases ok <;> cases a <;> rfl) rfl (SearchCounter.put_read _ _) fit
    have second := move_tick w pos (x+1) (x+2) (tm+1) (max pk (x+2)) m m saved (phase matchesSoFar 0)
      (m (x+1)) .right (by rw [field.2.1]; cases ok <;> cases a <;> cases b <;> rfl)
      rfl (SearchCounter.put_read _ _) fit
    rw [max_assoc,max_eq_right (show x+2 ≤ x+2+1 by omega)] at second
    have tailRun := ih (x+2) (tm+2) (max pk (x+3)) matchesSoFar field.2.2 (le_max_right _ _)
    simp only [List.length_cons]
    conv_lhs => rw [show 2*(ps.length+1)=2+2*ps.length by omega]
    let start := atCell (.inl (phase ok 0)) pos x tm pk m
    have pair := (travel_two compareRow w start).trans
      ((congrArg (TapeMachine.tick compareRow w) first).trans second)
    have path := (travel_add compareRow w 2 (2*ps.length) start).trans
      ((congrArg (travelRun compareRow w (2*ps.length)) pair).trans tailRun)
    have address : x+2+2*ps.length=x+2*(ps.length+1) := by omega
    have clock : tm+2+2*ps.length=tm+2*(ps.length+1) := by omega
    have peak : max (max pk (x+3)) (x+2*(ps.length+1)+1) = max pk (x+2*(ps.length+1)+1) :=
      (max_assoc pk (x+3) _).trans
        (congrArg (max pk) (max_eq_right (show x+3 ≤ x+2*(ps.length+1)+1 by omega)))
    rw [address,clock,peak] at path
    exact path

theorem retreat_steps (w : TapeMachine.Word) (q : EqState) (pos g pk : Nat) (mem : Nat → Memory)
    (n : Nat) (one : ∀ j < n, ∀ time, TapeMachine.tick compareRow w
      (atCell (.inl q) pos (g+(j+1)) time pk (mem (j+1))) =
        atCell (.inl q) pos (g+j) (time+1) pk (mem j)) (tm : Nat) :
    travelRun compareRow w n (atCell (.inl q) pos (g+n) tm pk (mem n)) =
      atCell (.inl q) pos g (tm+n) pk (mem 0) := by
  induction n generalizing tm with
  | zero => rfl
  | succ n ih =>
    change travelRun compareRow w n (TapeMachine.tick compareRow w
      (atCell (.inl q) pos (g+(n+1)) tm pk (mem (n+1)))) = _
    rw [one n (by omega)]
    have tailRun := ih (fun j hj => one j (by omega)) (tm+1)
    exact tailRun.trans (congrArg (fun clock => atCell (.inl q) pos g clock pk (mem 0))
      (show (tm+1)+n=tm+(n+1) by omega))

theorem wipe_row (w : TapeMachine.Word) (ok : Bool) (pos g tm pk : Nat)
    (m dirty : Memory) (bits : List Bool) (fit : pos ≤ w.length+1)
    (field : SearchCounter.Field dirty (g+1) bits)
    (fixed : ∀ i, i ≤ g ∨ g+bits.length < i → dirty i=m i)
    (blank : ∀ i, g < i → i ≤ g+bits.length → m i=none)
    (room : g+bits.length+1 ≤ pk) :
    travelRun compareRow w bits.length (atCell (.inl (phase ok 3)) pos (g+bits.length) tm pk dirty) =
      atCell (.inl (phase ok 3)) pos g (tm+bits.length) pk m := by
  let mem := fun j => splice m dirty (g+j)
  have startMem : mem bits.length=dirty := by
    funext i
    by_cases h : i ≤ g+bits.length
    · exact ite_eq_left h
    · exact (ite_eq_right h : mem bits.length i=m i).trans (fixed i (Or.inr (by omega))).symm
  have endMem : mem 0=m := by
    funext i
    by_cases h : i ≤ g
    · exact (ite_eq_left h : mem 0 i=dirty i).trans (fixed i (Or.inl h))
    · exact ite_eq_right h
  have path := retreat_steps w (phase ok 3) pos g pk mem bits.length (by
    intro j hj time
    let x := g+(j+1)
    have live := SearchCounter.field_inside dirty bits (g+1) j field hj
    have hit : ∃ b, dirty x=some b := by
      cases e : dirty x with
      | some b => exact ⟨b,rfl⟩
      | none => exact False.elim (live (by simpa only [x,show g+(j+1)=g+1+j by omega] using e))
    obtain ⟨b,hb⟩ := hit
    have seen : mem (j+1) x=some b := (ite_eq_left (le_refl _) : mem (j+1) x=dirty x).trans hb
    have old := blank x (by dsimp [x]; omega) (by dsimp [x]; omega)
    apply left_tick w pos (g+j) time pk (mem (j+1)) (mem j) (phase ok 3) (phase ok 3) none
    · change table (phase ok 3) (mem (j+1) x)=_
      rw [seen]; cases ok <;> rfl
    · rw [← old]; exact splice_step m dirty (g+j)
    · exact fit
    · omega) tm
  rwa [startMem,endMem] at path

theorem cross_back (w : TapeMachine.Word) (pos g tm pk : Nat) (q : EqState)
    (m : Memory) (bs : List Bool) (fit : pos ≤ w.length+1)
    (field : SearchCounter.Field m (g+1) bs) (room : g+bs.length+1 ≤ pk)
    (act : ∀ b : Bool, table q (some b)=.move q (some b) .stay .left) :
    travelRun compareRow w bs.length (atCell (.inl q) pos (g+bs.length) tm pk m) =
      atCell (.inl q) pos g (tm+bs.length) pk m := by
  refine retreat_steps w q pos g pk (fun _ => m) bs.length ?_ tm
  intro j hj time
  have live := SearchCounter.field_inside m bs (g+1) j field hj
  obtain ⟨b,h⟩ := has_bit live
  have seen : m (g+j+1)=some b := by simpa only [show g+j+1=g+1+j by omega] using h
  exact left_tick w pos (g+j) time pk m m q q (m (g+j+1))
    (by rw [seen]; exact act b) (SearchCounter.put_read _ _) fit (by omega)

theorem weave_size (ps : List Column) : (weave ps).length=2*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [weave,List.length_cons,ih]; omega

/-- At row entry, k pairs are ready. Returning erases all 2*k scratch
digits, crosses both source words and halts on the original left blank. -/
theorem compare_return (w : TapeMachine.Word) (m dirty : Memory) (xs ys : List Bool)
    (g s r pos tm pk : Nat) (fit : pos ≤ w.length+1) (same : xs.length=ys.length)
    (leftEnd : g+xs.length+1=s) (rightEnd : s+ys.length+1=r)
    (guardCell : m g=none) (leftWord : SearchCounter.Field m (g+1) xs)
    (rightWord : SearchCounter.Field m (s+1) ys)
    (field : SearchCounter.Field dirty (r+2) (weave (xs.zip ys)))
    (fresh : ∀ i, r < i → i ≤ r+2+2*xs.length → m i=none)
    (fixed : ∀ i, i < r+2 ∨ r+2+2*xs.length ≤ i → dirty i=m i)
    (room : r+2+1 ≤ pk) :
    travelRun compareRow w (6*xs.length+5) (beginAt compareRow pos (r+2) tm pk dirty) =
      atCell (.inr (verdict true (xs.zip ys))) pos g (tm+(6*xs.length+5))
        (max pk (r+2+2*xs.length+1)) m := by
  let ps := xs.zip ys
  let bits := weave ps
  let ok := verdict true ps
  let d := 2*xs.length
  let hi := max pk (r+2+d+1)
  have lim : r+2+d+1 ≤ hi := le_max_right _ _
  have plen : ps.length=xs.length := (zip_words xs ys same).2.2
  have blen : bits.length=d := (weave_size ps).trans (congrArg (fun j : Nat => 2*j) plen)
  have scan := read_pairs w pos fit ps dirty (r+2) tm pk true field room
  rw [plen] at scan
  change travelRun compareRow w d (beginAt compareRow pos (r+2) tm pk dirty) =
    atCell (.inl (phase ok 0)) pos (r+2+d) (tm+d) hi dirty at scan
  have edge := field_end dirty (r+2) bits field
  rw [blen] at edge
  have turn := left_tick w pos (r+1+d) (tm+d) hi dirty dirty (phase ok 0) (phase ok 3)
    (dirty (r+1+d+1)) (by
      rw [show r+1+d+1=r+2+d by omega,edge]; cases ok <;> rfl)
    (SearchCounter.put_read _ _) fit (by omega)
  rw [show r+1+d+1=r+2+d by omega] at turn
  have clean := wipe_row w ok pos (r+1) (tm+d+1) hi m dirty bits fit field
    (by intro i h; apply fixed; rw [blen] at h; dsimp only [d] at h; omega)
    (by intro i lo top
        rw [blen] at top
        change i ≤ r+1+2*xs.length at top
        apply fresh <;> omega)
    (by rw [blen]; omega)
  rw [blen] at clean
  let u := tm+d+1+d
  have spare := fresh (r+1) (by omega) (by omega)
  have gap := left_tick w pos r u hi m m (phase ok 3) (phase ok 4) (m (r+1))
    (by rw [spare]; cases ok <;> rfl) (SearchCounter.put_read _ _) fit (by omega)
  have intoRight := left_tick w pos (s+ys.length) (u+1) hi m m (phase ok 4) (phase ok 5)
    (m (s+ys.length+1)) (by cases ok <;> rfl) (SearchCounter.put_read _ _) fit (by omega)
  rw [rightEnd] at intoRight
  have backRight := cross_back w pos s (u+2) hi (phase ok 5) m ys fit rightWord (by omega)
    (by intro b; cases ok <;> rfl)
  have mid := field_end m (g+1) xs leftWord
  rw [show g+1+xs.length=s by omega] at mid
  have intoLeft := left_tick w pos (g+xs.length) (u+2+ys.length) hi m m (phase ok 5) (phase ok 6)
    (m (g+xs.length+1)) (by rw [leftEnd,mid]; cases ok <;> rfl)
    (SearchCounter.put_read _ _) fit (by omega)
  rw [leftEnd] at intoLeft
  have backLeft := cross_back w pos g (u+2+ys.length+1) hi (phase ok 6) m xs fit leftWord
    (by omega) (by intro b; cases ok <;> rfl)
  let stopTime := u+2+ys.length+1+xs.length
  have halt : TapeMachine.tick compareRow w (atCell (.inl (phase ok 6)) pos g stopTime hi m) =
      atCell (.inr ok) pos g (stopTime+1) hi m := by
    change TapeMachine.perform w _ (table (phase ok 6) (m g))=_
    rw [guardCell]; cases ok <;> rfl
  have run := join_runs (join_runs (join_runs (join_runs (join_runs (join_runs (join_runs
    (join_runs scan (single turn)) clean) (single gap)) (single intoRight)) backRight)
    (single intoLeft)) backLeft) (single halt)
  change travelRun compareRow w (d+1+d+1+1+ys.length+1+xs.length+1) _ =
    atCell (.inr ok) pos g (stopTime+1) hi m at run
  have cost : d+1+d+1+1+ys.length+1+xs.length+1=6*xs.length+5 := by dsimp only [d]; omega
  have clock : stopTime+1=tm+(6*xs.length+5) := by dsimp only [stopTime,u,d]; omega
  rw [cost,clock] at run
  exact run

theorem peak_monotone (p : TapeMachine.Program) (w : TapeMachine.Word) (t : Nat)
    (c : TapeMachine.Config p.states) : c.peak ≤ (travelRun p w t c).peak := by
  induction t generalizing c with
  | zero => exact le_rfl
  | succ t ih =>
    have one : c.peak ≤ (TapeMachine.tick p w c).peak := by
      cases h : c.control with
      | inr ans => simp only [TapeMachine.tick,h,le_refl]
      | inl q =>
        simp only [TapeMachine.tick,h]
        cases p.transition q (TapeMachine.scanInput w c.inputPos) (c.tape c.workPos) with
        | halt ans => exact le_rfl
        | move u v di dw => exact le_max_left _ _
    exact one.trans (ih (TapeMachine.tick p w c))

def equalityService := sequence stager compareRow

/-- The linked service is callable on adjacent operand fields. Its
postcondition names the original tape and the two incoming head positions. -/
theorem physical_equality (w : TapeMachine.Word) (m : Memory) (xs ys : List Bool)
    (g pos tm pk : Nat) (fit : pos ≤ w.length+1) (same : xs.length=ys.length)
    (room : g+1 ≤ pk) (guardCell : m g=none) :
    let s := g+xs.length+1
    let r := s+ys.length+1
    SearchCounter.Field m (g+1) xs → SearchCounter.Field m (s+1) ys →
    (∀ i, r < i → i ≤ r+2+2*xs.length → m i=none) →
    ∃ t ans, (ans=true ↔ xs=ys) ∧
      travelRun equalityService w t (beginAt equalityService pos g tm pk m) =
        atCell (.inr ans) pos g (tm+t) (max pk (r+2+2*xs.length+1)) m := by
  let s := g+xs.length+1
  let r := s+ys.length+1
  let edge := r+2+2*xs.length+1
  let staged := resultTape m (r+2) xs ys
  let ans := verdict true (xs.zip ys)
  dsimp only
  intro leftWord rightWord fresh
  obtain ⟨t,h,baseRoom,bound,prep,field,fixed⟩ := stage_words w m xs ys g pos tm pk fit room same
    leftWord rightWord fresh
  have afterStage := compare_return w m staged xs ys g s r pos (tm+t) h fit same rfl rfl
    guardCell leftWord rightWord field fresh fixed baseRoom
  let cost := 6*xs.length+5
  have linked := timed_handoff stager compareRow w pos g tm pk pos (r+2) h t cost m staged true fit room prep
  rw [afterStage] at linked
  change travelRun equalityService w (t+cost) (beginAt equalityService pos g tm pk m) =
    atCell (.inr ans) pos g ((tm+t)+cost) (max h edge) m at linked
  have grow : pk ≤ h := by
    have hpeak := peak_monotone stager w t (beginAt stager pos g tm pk m)
    rw [prep] at hpeak
    exact hpeak
  have pkEq : max h edge = max pk edge := le_antisymm
    (max_le bound (le_max_right _ _)) (max_le (grow.trans (le_max_left _ _)) (le_max_right _ _))
  rw [pkEq,Nat.add_assoc tm t cost] at linked
  have spec := verdict_zip xs ys same true
  exact ⟨t+cost,ans,⟨fun h => (spec.mp h).2, fun e => spec.mpr ⟨rfl,e⟩⟩,linked⟩

/-- Original-language equality, given the two evaluated term words in
the adjacent fields. The width uses the assignment bound and token lengths. -/
theorem term_atom {n : Nat} (a b : Term n) (env : Fin n → List Bool) (bits L : Nat)
    (vars : ∀ i, (env i).length ≤ bits) (la : (Encoding.encodeTerm a).length ≤ L)
    (lb : (Encoding.encodeTerm b).length ≤ L)
    (w : TapeMachine.Word) (m : Memory) (g pos tm pk : Nat) (fit : pos ≤ w.length+1)
    (room : g+1 ≤ pk) (guardCell : m g=none) :
    let k := bits+L
    let s := g+k+1
    let r := s+k+1
    SearchCounter.Field m (g+1) (evalWord k env a) → SearchCounter.Field m (s+1) (evalWord k env b) →
    (∀ i, r < i → i ≤ r+2+2*k → m i=none) →
    ∃ t ans, (ans=true ↔ Original.eval (.eq a b) (fun i => SearchCounter.number (env i))) ∧
      travelRun equalityService w t (beginAt equalityService pos g tm pk m) =
        atCell (.inr ans) pos g (tm+t) (max pk (r+2+2*k+1)) m := by
  let k := bits+L
  have wide (i : Fin n) : (env i).length ≤ k := (vars i).trans (by dsimp only [k]; omega)
  have lenA := (eval_word k env a wide (term_fits a env bits L vars la)).1
  have lenB := (eval_word k env b wide (term_fits b env bits L vars lb)).1
  dsimp only
  intro leftWord rightWord fresh
  have call := physical_equality w m (evalWord k env a) (evalWord k env b) g pos tm pk fit
    (lenA.trans lenB.symm) room guardCell
  dsimp only at call
  rw [lenA,lenB] at call
  obtain ⟨t,ans,test,run⟩ := call leftWord rightWord fresh
  have spec := word_equality a b env bits L vars la lb
  rw [beq_iff_eq] at spec
  exact ⟨t,ans,test.trans spec,run⟩

/-- Compare a binder's changing candidate with one adjacent fixed word.
The caller may reuse the same dirty candidate tape after every verdict. -/
theorem equality_body (w : TapeMachine.Word) (base : Memory) (ys : List Bool)
    (g k pos cap : Nat) (width : ys.length=k) (fit : pos ≤ w.length+1) :
    let s := g+k+1
    let r := s+k+1
    SearchCounter.Field base (s+1) ys →
    (∀ i, r < i → i ≤ r+2+2*k → base i=none) → r+2+2*k+1 ≤ cap →
    BodySpec equalityService w (fun v => decide (v=SearchCounter.number ys)) base g k pos cap := by
  let s := g+k+1
  let r := s+k+1
  dsimp only
  intro fieldY fresh space bs m tm pk len outside guardCell fieldX room bound
  have keep (i : Nat) (hi : s ≤ i) : m i=base i := outside i (Or.inr (by dsimp only [s] at hi; omega))
  have rightWord := SearchCounter.field_agree base m ys (s+1)
    (fun i hi => keep i (by omega)) fieldY
  have call := physical_equality w m bs ys g pos tm pk fit (len.trans width.symm) room guardCell
  dsimp only at call
  rw [len,width] at call
  obtain ⟨t,ans,test,run⟩ := call fieldX rightWord
    (fun i lo hi => (keep i (by change r < i at lo; dsimp only [r] at lo; omega)).trans (fresh i lo hi))
  have flag : ans=decide (SearchCounter.number bs=SearchCounter.number ys) := by
    by_cases eqn : SearchCounter.number bs=SearchCounter.number ys
    · simpa [eqn] using test.mpr (number_injective _ _ (len.trans width.symm) eqn)
    · have no : ans ≠ true := fun h => eqn (congrArg SearchCounter.number (test.mp h))
      have diff : decide (SearchCounter.number bs=SearchCounter.number ys)=false := by simp [eqn]
      rw [diff]
      cases ans with
      | false => rfl
      | true => exact False.elim (no rfl)
  rw [flag] at run
  exact ⟨t,_,le_max_left _ _,max_le bound space,run⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.WordAdder.OperandStage.EqualityReader
