module

public import PresburgerSearchSuccessor

/-! Evaluate closed additive terms from the original prefix syntax into a binary accumulator. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum

abbrev State := Fin 17

def bankState' (q : Fin 4) : State := ⟨13+q.val, by have h := q.isLt; omega⟩

def bankExit (b : Bool) : Sum State Bool := if b then .inl 10 else .inr false

/-- The result field runs from c+1 to d-1. At token entry the work head is at
the blank d. Consecutive ones after d count right operands still to be read. -/
def code (q : State) (sym : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 17 :=
  match q.val with
  | 0 => .move 1 v .stay .right
  | 1 => if v.isSome then .move 1 v .stay .right else .move 2 v .stay .stay
  | 2 => match sym with
    | .token .zero => .move 5 v .right .right
    | .token .add => .move 3 v .right .right
    | .token .succ => .move 9 v .right .left
    | _ => .halt false
  | 3 => if v.isSome then .move 3 v .stay .right else .move 4 (some true) .stay .left
  | 4 => if v.isSome then .move 4 v .stay .left else .move 2 v .stay .stay
  | 5 => if v.isSome then .move 6 v .stay .right else .move 8 v .stay .left
  | 6 => if v.isSome then .move 6 v .stay .right else .move 7 v .stay .left
  | 7 => .move 4 none .stay .left
  | 8 => .move 12 v .stay .left
  | 9 => if v.isSome then .move 9 v .stay .left else .move 13 v .stay .stay
  | 10 => .move 11 v .stay .right
  | 11 => if v.isSome then .move 11 v .stay .right else .move 2 v .stay .stay
  | 12 => if v.isSome then .move 12 v .stay .left else .halt true
  | _ => branchAction bankState' bankExit v (SearchCounter.code ⟨q.val-13,by have h := q.isLt; omega⟩ v)

def machine : TapeMachine.Program := ⟨17,0,code⟩

theorem bank_rule (q : Fin 4) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    machine.transition (bankState' q) sym v =
      branchAction bankState' bankExit v (SearchCounter.machine.transition q sym v) := by
  fin_cases q <;> rfl

def Route (w : TapeMachine.Word) (cap : Nat) (q : Sum State Bool) (pos x : Nat) (m : Memory)
    (r : Sum State Bool) (dst y : Nat) (u : Memory) : Prop :=
  ∀ tm pk, x+1 ≤ pk → pk ≤ cap → ∃ t high, y+1 ≤ high ∧ high ≤ cap ∧
    travelRun machine w t (atCell q pos x tm pk m)=atCell r dst y (tm+t) high u

theorem samePosition {w : TapeMachine.Word} {cap p x y : Nat} {q r : Sum State Bool} {m u : Memory}
    (path : Walk machine w p cap q x m r y u) : Route w cap q p x m r p y u := path

theorem thenRoute {w : TapeMachine.Word} {cap p p' p'' x y z : Nat}
    {q r s : Sum State Bool} {m u v : Memory}
    (a : Route w cap q p x m r p' y u) (b : Route w cap r p' y u s p'' z v) :
    Route w cap q p x m s p'' z v := by
  intro tm pk lo hi
  obtain ⟨t,h,l,k,one⟩ := a tm pk lo hi
  obtain ⟨n,z',l',k',two⟩ := b (tm+t) h l k
  refine ⟨t+n,z',l',k',?_⟩
  have path := (travel_add machine w t n (atCell q p x tm pk m)).trans
    ((congrArg (travelRun machine w n) one).trans two)
  exact path.trans (congrArg (fun clock => atCell s p'' z clock z' v) (Nat.add_assoc tm t n))

theorem tokenStep {w : TapeMachine.Word} {cap pos : Nat} (x y : Nat) (m : Memory)
    (r : State) (dw : TapeMachine.Motion) (fit : pos+1 ≤ w.length+1) (bound : y+1 ≤ cap)
    (dest : TapeMachine.shift x dw=y)
    (act : code 2 (TapeMachine.scanInput w pos) (m x)=.move r (m x) .right dw) :
    Route w cap (.inl 2) pos x m (.inl r) (pos+1) y m := by
  intro tm pk _ old
  refine ⟨1,max pk (y+1),le_max_right _ _,max_le old bound,?_⟩
  change TapeMachine.perform w (atCell (.inl (2 : State)) pos x tm pk m)
    (code 2 (TapeMachine.scanInput w pos) (m x))=_
  rw [act]
  change atCell (.inl r) (min (pos+1) (w.length+1)) (TapeMachine.shift x dw)
    (tm+1) (max pk (TapeMachine.shift x dw+1)) (SearchCounter.put m x (m x))=_
  rw [min_eq_left fit,dest,SearchCounter.put_read]

def pile (m : Memory) (d n : Nat) : Memory :=
  fun i => if d < i ∧ i ≤ d+n then some true else m i

theorem pile_empty (m : Memory) (d : Nat) : pile m d 0=m := by
  funext i
  exact ite_eq_right (by omega)

theorem push_cell (m : Memory) (d n : Nat) :
    SearchCounter.put (pile m d n) (d+n+1) (some true)=pile m d (n+1) := by
  funext i
  by_cases e : i=d+n+1
  · subst i; simp [SearchCounter.put,pile,Nat.add_assoc]
  · have same : (d < i ∧ i ≤ d+(n+1)) ↔ (d < i ∧ i ≤ d+n) := by omega
    simp only [SearchCounter.put,ite_eq_right e,pile,same]

theorem pop_cell (m : Memory) (d n : Nat) (blank : m (d+n+1)=none) :
    SearchCounter.put (pile m d (n+1)) (d+n+1) none=pile m d n := by
  rw [← push_cell m d n]
  apply unmark
  exact (ite_eq_right (by omega) : pile m d n (d+n+1)=m (d+n+1)).trans blank

theorem back_home (w : TapeMachine.Word) (pos cap d n : Nat) (m : Memory)
    (fit : pos ≤ w.length+1) (room : d+n+1 ≤ cap) (gate : m d=none)
    (bits : ∀ i, d < i → i ≤ d+n → m i=some true) :
    Walk machine w pos cap (.inl (4 : State)) (d+n) m (.inl (2 : State)) d m := by
  have a := sweepBack (p:=machine) (cap:=cap) fit (4 : State) d (d+n) m (by omega) room
    (by intro i lo hi; rw [bits i lo hi]; rfl)
  exact join a (readStep (p:=machine) (cap:=cap) fit (4 : State) (2 : State) d d m .stay (by rw [gate]; rfl) rfl (by omega))

theorem push_mark (w : TapeMachine.Word) (pos cap d n : Nat) (m : Memory)
    (fit : pos ≤ w.length+1) (room : d+n+2 ≤ cap) (gate : m d=none)
    (fresh : m (d+n+1)=none) :
    Walk machine w pos cap (.inl (3 : State)) (d+1) (pile m d n)
      (.inl (2 : State)) d (pile m d (n+1)) := by
  let u := pile m d n
  let v := pile m d (n+1)
  let top := d+n+1
  have empty : u top=none := (ite_eq_right (by dsimp [top]; omega) : u top=m top).trans fresh
  have through := sweepWrite (p:=machine) (cap:=cap) fit (3 : State) (d+1) top u u
    (by dsimp [top]; omega) room (fun _ _ => rfl) (by
      intro i lo hi
      have bit : u i=some true := ite_eq_left (by dsimp [top] at hi; omega)
      rw [bit]; rfl)
  have push := putStep (p:=machine) (cap:=cap) fit (3 : State) (4 : State) top (d+n) u v (some true) .left
    (by rw [empty]; rfl) (by dsimp [top,TapeMachine.shift]) (push_cell m d n) (by omega)
  have back := back_home w pos cap d n v fit (by omega)
    ((ite_eq_right (by omega) : v d=m d).trans gate) (fun i lo hi => ite_eq_left (by omega))
  exact join through (join push back)

theorem pop_mark (w : TapeMachine.Word) (pos cap d n : Nat) (m : Memory)
    (fit : pos ≤ w.length+1) (room : d+n+3 ≤ cap) (gate : m d=none)
    (fresh : ∀ i, d < i → i ≤ d+n+2 → m i=none) :
    Walk machine w pos cap (.inl (5 : State)) (d+1) (pile m d (n+1))
      (.inl (2 : State)) d (pile m d n) := by
  let u := pile m d (n+1)
  let v := pile m d n
  let top := d+n+1
  have first : u (d+1)=some true := ite_eq_left (by omega)
  have empty : u (top+1)=none := (ite_eq_right (by dsimp [top]; omega) : u (top+1)=m (top+1)).trans
    (fresh (top+1) (by dsimp [top]; omega) (by dsimp [top]; omega))
  have enter := readStep (p:=machine) (cap:=cap) fit (5 : State) (6 : State) (d+1) (d+2) u .right
    (by rw [first]; rfl) rfl (by omega)
  have through := sweepWrite (p:=machine) (cap:=cap) fit (6 : State) (d+2) (top+1) u u
    (by dsimp [top]; omega) (by dsimp [top]; omega) (fun _ _ => rfl) (by
      intro i lo hi
      have bit : u i=some true := ite_eq_left (by dsimp [top] at hi; omega)
      rw [bit]; rfl)
  have turn := readStep (p:=machine) (cap:=cap) fit (6 : State) (7 : State) (top+1) top u .left
    (by rw [empty]; rfl) rfl (by dsimp [top]; omega)
  have pop := putStep (p:=machine) (cap:=cap) fit (7 : State) (4 : State) top (d+n) u v none .left
    rfl (by dsimp [top,TapeMachine.shift])
    (pop_cell m d n (fresh _ (by omega) (by omega))) (by omega)
  have back := back_home w pos cap d n v fit (by omega)
    ((ite_eq_right (by omega) : v d=m d).trans gate) (fun i lo hi => ite_eq_left ⟨lo,hi⟩)
  exact join enter (join through (join turn (join pop back)))

/-- Cross the digits rightward, stopping at the first blank. -/
theorem cross_right (w : TapeMachine.Word) (pos cap c : Nat) (bs : List Bool) (m : Memory)
    (q : State) (which : q=1 ∨ q=11) (fit : pos ≤ w.length+1)
    (field : SearchCounter.Field m (c+1) bs) (lim : c+1+bs.length+1 ≤ cap) :
    Walk machine w pos cap (.inl q) (c+1) m (.inl (2 : State)) (c+1+bs.length) m := by
  let d := c+1+bs.length
  have a := sweepWrite (p:=machine) (cap:=cap) fit q (c+1) d m m (by dsimp [d]; omega)
    lim (fun _ _ => rfl) (by
      intro i lo hi
      obtain ⟨b,hb⟩ := inside field i lo hi
      rcases which with rfl | rfl <;> rw [hb] <;> rfl)
  have b := readStep (p:=machine) (cap:=cap) fit q (2 : State) d d m .stay (by
    have e : m d=none := field_end m (c+1) bs field
    rcases which with rfl | rfl <;> rw [e] <;> rfl) rfl lim
  exact join a b

theorem cross_left (w : TapeMachine.Word) (pos cap c : Nat) (bs : List Bool) (m : Memory)
    (q : State) (which : q=9 ∨ q=12) (fit : pos ≤ w.length+1)
    (field : SearchCounter.Field m (c+1) bs) (lim : c+bs.length+1 ≤ cap) :
    Walk machine w pos cap (.inl q) (c+bs.length) m (.inl q) c m := by
  apply sweepBack (p:=machine) (cap:=cap) fit q c (c+bs.length) m (by omega) lim
  intro i lo hi
  obtain ⟨b,hb⟩ := inside field i (by omega) (by omega)
  rcases which with rfl | rfl <;> rw [hb] <;> rfl

theorem field_same_inside (bs : List Bool) (m u : Memory) (a i : Nat)
    (hm : SearchCounter.Field m a bs) (hu : SearchCounter.Field u a bs)
    (lo : a ≤ i) (hi : i < a+bs.length) : m i=u i := by
  induction bs generalizing a with
  | nil => simp only [List.length_nil,Nat.add_zero] at hi; omega
  | cons b bs ih =>
    by_cases e : i=a
    · subst i; exact hm.1.trans hu.1.symm
    · simp only [List.length_cons] at hi
      exact ih (a+1) hm.2 hu.2 (by omega) (by omega)

theorem set_digit_field (bs : List Bool) (m u : Memory) (c : Nat)
    (fu : SearchCounter.Field u (c+1) bs) (edge : m (c+1+bs.length)=none)
    (ext : Outside u m c bs.length) : u=fillWord m (c+1) bs := by
  funext i
  by_cases h : i < c+1 ∨ c+1+bs.length ≤ i
  · exact (ext i h).trans (fill_outside bs m (c+1) i h).symm
  · exact field_same_inside bs u _ _ i fu (fill_field bs m _ edge) (by omega) (by omega)

/-- The counter bank writes a canonical successor word and returns to the
left delimiter. This is the successful, in-range continuation. -/
theorem increment (w : TapeMachine.Word) (pos cap c : Nat) (bs : List Bool) (m : Memory)
    (fit : pos ≤ w.length+1) (gate : m c=none) (field : SearchCounter.Field m (c+1) bs)
    (yes : SearchCounter.more bs=true) (bound : c+bs.length+2 ≤ cap) :
    Walk machine w pos cap (.inl (13 : State)) c m (.inl (10 : State)) c
      (fillWord m (c+1) (SearchCounter.successor bs)) := by
  intro tm pk lo hi
  obtain ⟨u,run,out,ext⟩ := SearchCounter.counter_cycle w bs m c pos tm pk fit gate field
  rw [← counter_agrees] at run
  have path := mapped_run SearchCounter.machine machine bankState' bankExit bank_rule w _
    (beginAt SearchCounter.machine pos c tm pk m) fit lo (congrArg TapeMachine.Config.clock run)
  change travelRun machine w _ _=mapped bankState' bankExit
    (travelRun SearchCounter.machine w _ (SearchCounter.frame (.inl SearchCounter.machine.start) pos c tm pk m)) at path
  rw [run,yes] at path
  have len := SearchCounter.successor_length bs
  have canon := set_digit_field (SearchCounter.successor bs) m u c out
    (by rw [len]; exact field_end m _ bs field) (by simpa only [len,Outside] using ext)
  refine ⟨2*SearchCounter.trailing bs+3,max pk (c+SearchCounter.trailing bs+2),
    lo.trans (le_max_left _ _),max_le hi (by have le := SearchCounter.trailing_le bs; omega),?_⟩
  rw [canon] at path
  exact path

theorem filled_pile (bs : List Bool) (m : Memory) (c d n : Nat) (before : c+1+bs.length ≤ d) :
    fillWord (pile m d n) (c+1) bs = pile (fillWord m (c+1) bs) d n := by
  funext i
  by_cases h : d < i ∧ i ≤ d+n
  · have ext : i < c+1 ∨ c+1+bs.length ≤ i := Or.inr (by omega)
    calc
      fillWord (pile m d n) (c+1) bs i = pile m d n i := fill_outside bs _ _ i ext
      _ = some true := ite_eq_left h
      _ = pile (fillWord m (c+1) bs) d n i := (ite_eq_left h).symm
  · change fillWord (pile m d n) (c+1) bs i = (if d < i ∧ i ≤ d+n then some true else _)
    rw [ite_eq_right h]
    exact fill_agree_at bs _ _ (c+1) i (Or.inl (ite_eq_right h))

theorem add_one (w : TapeMachine.Word) (pos cap c n : Nat) (bs : List Bool) (m : Memory)
    (fit : pos ≤ w.length+1) (gate : m c=none) (field : SearchCounter.Field m (c+1) bs)
    (yes : SearchCounter.more bs=true) (bound : c+bs.length+2 ≤ cap) :
    let d := c+1+bs.length
    Walk machine w pos cap (.inl (9 : State)) (c+bs.length) (pile m d n) (.inl (2 : State)) d
      (pile (fillWord m (c+1) (SearchCounter.successor bs)) d n) := by
  let d := c+1+bs.length
  let u := pile m d n
  let bits := SearchCounter.successor bs
  let v := fillWord u (c+1) bits
  have len : bits.length=bs.length := SearchCounter.successor_length bs
  have uf : SearchCounter.Field u (c+1) bs :=
    field_prefix m u bs _ (fun i hi => ite_eq_right (by change i ≤ d at hi; omega)) field
  have blank : u c=none := (ite_eq_right (by dsimp [d]; omega) : u c=m c).trans gate
  have a := cross_left w pos cap c bs u 9 (Or.inl rfl) fit uf (by omega)
  have b := readStep (p:=machine) (cap:=cap) fit (9 : State) (13 : State) c c u .stay (by rw [blank]; rfl) rfl (by omega)
  have inc := increment w pos cap c bs u fit blank uf yes bound
  have f : SearchCounter.Field v (c+1) bits := fill_field bits u _ (by rw [len]; exact field_end u _ bs uf)
  have e := readStep (p:=machine) (cap:=cap) fit (10 : State) (11 : State) c (c+1) v .right rfl rfl (by omega)
  have ret := cross_right w pos cap c bits v 11 (Or.inr rfl) fit f (by rw [len]; omega)
  rw [len] at ret
  have linked := join a (join b (join inc (join e ret)))
  have tape : v=pile (fillWord m (c+1) bits) d n := filled_pile bits m c d n (by dsimp [d]; omega)
  change Walk machine w pos cap (.inl (9 : State)) (c+bs.length) u (.inl (2 : State)) d v at linked
  rw [tape] at linked
  exact linked

def value (t : Term 0) := t.eval Fin.elim0

/-- Stop just before the final zero's stack pop. A caller with another
pending operand handles this pop. The outer caller handles the empty stack. -/
theorem visit (w : TapeMachine.Word) (c cap : Nat) (t : Term 0) (pos n : Nat)
    (bs : List Bool) (m : Memory) (read : Reads w pos (Encoding.encodeTerm t))
    (field : SearchCounter.Field m (c+1) bs) (gate : m c=none)
    (safe : SearchCounter.number bs+value t < 2^bs.length) :
    let d := c+1+bs.length
    let rise := WordAdder.OperandStage.EqualityReader.SyntaxSkip.termRise t
    d+n+rise+2 ≤ cap → (∀ i, d < i → i ≤ d+n+rise+1 → m i=none) →
    ∃ u : Memory, ∃ out : List Bool, out.length=bs.length ∧
      SearchCounter.number out=SearchCounter.number bs+value t ∧
      SearchCounter.Field u (c+1) out ∧ Outside u m c bs.length ∧
      Route w cap (.inl 2) pos d (pile m d n)
        (.inl 5) (pos+(Encoding.encodeTerm t).length) (d+1) (pile u d n) := by
  induction t generalizing pos n bs m with
  | var i => exact Fin.elim0 i
  | zero =>
    dsimp only
    intro space fresh
    let d := c+1+bs.length
    have step := tokenStep (w:=w) (pos:=pos) (cap:=cap) d (d+1) (pile m d n) 5 .right read.2.1
      (by change d+n+0+2 ≤ cap at space; omega) rfl (by rw [read.1]; rfl)
    exact ⟨m,bs,rfl,rfl,field,fun _ _ => rfl,step⟩
  | succ t ih =>
    dsimp only
    intro space fresh
    let d := c+1+bs.length
    let rise := WordAdder.OperandStage.EqualityReader.SyntaxSkip.termRise t
    change d+n+rise+2 ≤ cap at space
    change ∀ i, d < i → i ≤ d+n+rise+1 → m i=none at fresh
    obtain ⟨tok,fit,rest⟩ := read
    change SearchCounter.number bs+(value t+1) < 2^bs.length at safe
    have yes := (SearchCounter.more_iff bs).2 (by omega)
    let bits := SearchCounter.successor bs
    let u := fillWord m (c+1) bits
    have len : bits.length=bs.length := SearchCounter.successor_length bs
    have val : SearchCounter.number bits=SearchCounter.number bs+1 := (SearchCounter.increment_value bs).1 yes
    have ext : Outside u m c bs.length := fun i hi => fill_outside bits m _ i (by simpa only [len] using hi)
    have field' : SearchCounter.Field u (c+1) bits := fill_field bits m _ (by rw [len]; exact field_end m _ bs field)
    have room : c+bs.length+2 ≤ cap := by dsimp only [d] at space; omega
    have step := tokenStep (w:=w) (pos:=pos) (cap:=cap) d (c+bs.length) (pile m d n) 9 .left fit
      (by omega)
      (by dsimp [d,TapeMachine.shift]; omega) (by rw [tok]; rfl)
    have inc := add_one w (pos+1) cap c n bs m fit gate field yes room
    obtain ⟨v,out,size,num,f,ex,tailRun⟩ := ih (pos+1) n bits u rest field'
      ((ext c (Or.inl (by omega))).trans gate) (by rw [val,len]; omega)
      (by
        change c+1+bits.length+n+rise+2 ≤ cap
        rw [len]
        exact space) (by
        intro i lo hi
        rw [len] at lo hi
        exact (ext i (Or.inr (by omega))).trans (fresh i lo hi))
    rw [len] at tailRun
    have path := thenRoute step (thenRoute (samePosition inc) tailRun)
    refine ⟨v,out,size.trans len,by change SearchCounter.number out=SearchCounter.number bs+(value t+1); omega,
      f,fun i hi => (ex i (by simpa only [len] using hi)).trans (ext i hi),?_⟩
    have addr : pos+1+(Encoding.encodeTerm t).length=pos+((Encoding.encodeTerm t).length+1) := by omega
    change Route w cap (.inl 2) pos d (pile m d n) (.inl 5)
      (pos+((Encoding.encodeTerm t).length+1)) (d+1) (pile v d n)
    rw [← addr]
    exact path
  | add a b ia ib =>
    dsimp only
    intro space fresh
    let d := c+1+bs.length
    let la := (Encoding.encodeTerm a).length
    let lb := (Encoding.encodeTerm b).length
    let ra := WordAdder.OperandStage.EqualityReader.SyntaxSkip.termRise a
    let rb := WordAdder.OperandStage.EqualityReader.SyntaxSkip.termRise b
    change d+n+max (ra+1) rb+2 ≤ cap at space
    change ∀ i, d < i → i ≤ d+n+max (ra+1) rb+1 → m i=none at fresh
    change SearchCounter.number bs+(value a+value b) < 2^bs.length at safe
    obtain ⟨tok,fit,both⟩ := read
    obtain ⟨first,second⟩ := WordAdder.OperandStage.EqualityReader.SyntaxSkip.split_reads w
      (Encoding.encodeTerm a) (Encoding.encodeTerm b) (pos+1) both
    have rightFit := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ (pos+1) fit first
    have gateD : m d=none := field_end m _ bs field
    have step := tokenStep (w:=w) (pos:=pos) (cap:=cap) d (d+1) (pile m d n) 3 .right fit (by omega) rfl (by rw [tok]; rfl)
    have push := push_mark w (pos+1) cap d n m fit (by omega) gateD (fresh _ (by omega) (by omega))
    obtain ⟨u,middle,len,num,uf,ext,leftRun⟩ := ia (pos+1) (n+1) bs m first field gate (by omega)
      (by change d+(n+1)+ra+2 ≤ cap; omega) (fun i lo hi => fresh i lo (by change i ≤ d+(n+1)+ra+1 at hi; omega))
    have midGate : u d=none := (ext d (Or.inr (show c+1+bs.length ≤ d from le_rfl))).trans gateD
    have pop := pop_mark w (pos+1+la) cap d n u rightFit (by omega) midGate
      (fun i lo hi => (ext i (Or.inr (by dsimp [d] at lo; omega))).trans (fresh i lo (by omega)))
    obtain ⟨v,out,len',num',vf,ex,rightRun⟩ := ib (pos+1+la) n middle u second uf
      ((ext c (Or.inl (by omega))).trans gate) (by rw [num,len]; omega)
      (by rw [len]; change d+n+rb+2 ≤ cap; omega) (by
        intro i lo hi
        rw [len] at lo hi
        exact (ext i (Or.inr (by omega))).trans (fresh i lo (by change i ≤ d+n+rb+1 at hi; omega)))
    rw [len] at rightRun
    have path := thenRoute step (thenRoute (samePosition push) (thenRoute leftRun (thenRoute (samePosition pop) rightRun)))
    refine ⟨v,out,len'.trans len,by change SearchCounter.number out=SearchCounter.number bs+(value a+value b); omega,
      vf,fun i hi => (ex i (by simpa only [len] using hi)).trans (ext i hi),?_⟩
    have addr : pos+1+la+lb=pos+((la+lb)+1) := by omega
    simp only [Encoding.encodeTerm,List.length_cons,List.length_append]
    change Route w cap (.inl 2) pos d (pile m d n) (.inl 5) (pos+((la+lb)+1)) (d+1) (pile v d n)
    rw [← addr]
    exact path

theorem finish (w : TapeMachine.Word) (pos c cap : Nat) (bs : List Bool) (m : Memory)
    (fit : pos ≤ w.length+1) (field : SearchCounter.Field m (c+1) bs)
    (gate : m c=none) (empty : m (c+1+bs.length+1)=none) (lim : c+1+bs.length+2 ≤ cap) :
    Walk machine w pos cap (.inl (5 : State)) (c+1+bs.length+1) m (.inr true) c m := by
  let d := c+1+bs.length
  have a := readStep (p:=machine) (cap:=cap) fit (5 : State) (8 : State) (d+1) d m .left
    (by rw [show m (d+1)=none from empty]; rfl) rfl (by dsimp [d]; omega)
  have b := readStep (p:=machine) (cap:=cap) fit (8 : State) (12 : State) d (c+bs.length) m .left rfl
    (by dsimp [d,TapeMachine.shift]; omega) (by omega)
  have v := cross_left w pos cap c bs m 12 (Or.inr rfl) fit field (by omega)
  exact join a (join b (join v (haltStep (p:=machine) (w:=w) (pos:=pos) (cap:=cap) (12 : State) c m (by rw [gate]; rfl))))

/-- Starting at the result guard, add the value of one encoded ground term
and stop immediately after that term. The complete exterior is restored. -/
theorem accumulate (w : TapeMachine.Word) (pos c tm pk : Nat) (t : Term 0)
    (bs : List Bool) (m : Memory) (read : Reads w pos (Encoding.encodeTerm t))
    (fit : pos ≤ w.length+1) (room : c+1 ≤ pk) (field : SearchCounter.Field m (c+1) bs)
    (gate : m c=none) (safe : SearchCounter.number bs+value t < 2^bs.length) :
    let d := c+1+bs.length
    let h := WordAdder.OperandStage.EqualityReader.SyntaxSkip.termRise t
    (∀ i, d < i → i ≤ d+h+1 → m i=none) →
    ∃ ticks high u, ∃ out : List Bool, high ≤ max pk (d+h+2) ∧ Outside u m c bs.length ∧
      out.length=bs.length ∧ SearchCounter.number out=SearchCounter.number bs+value t ∧
      SearchCounter.Field u (c+1) out ∧
      travelRun machine w ticks (beginAt machine pos c tm pk m)=
        atCell (.inr true) (pos+(Encoding.encodeTerm t).length) c (tm+ticks) high u := by
  let d := c+1+bs.length
  let h := WordAdder.OperandStage.EqualityReader.SyntaxSkip.termRise t
  let cap := max pk (d+h+2)
  have space : d+h+2 ≤ cap := le_max_right _ _
  dsimp only
  intro fresh
  have first := readStep (p:=machine) (cap:=cap) fit (0 : State) (1 : State) c (c+1) m .right rfl rfl (by dsimp [d] at space; omega)
  have walk := cross_right w pos cap c bs m 1 (Or.inl rfl) fit field (by change d+1 ≤ cap; omega)
  obtain ⟨u,out,len,num,f,ext,path⟩ := visit w c cap t pos 0 bs m read field gate safe space fresh
  simp only [pile_empty] at path
  have endFit := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ pos fit read
  have ret := finish w _ c cap out u endFit f ((ext c (Or.inl (by omega))).trans gate)
    (by rw [len]; exact (ext _ (Or.inr (by omega))).trans (fresh _ (by omega) (by omega)))
    (by rw [len]; change d+2 ≤ cap; omega)
  rw [len] at ret
  have route := thenRoute (samePosition (join first walk)) (thenRoute path (samePosition ret))
  obtain ⟨ticks,high,_,bound,run⟩ := route tm pk room (le_max_left _ _)
  exact ⟨ticks,high,u,out,bound,ext,len,num,f,run⟩

/-- Zero initialization yields the ordinary semantics of every term of arity zero. -/
theorem ground_value (w : TapeMachine.Word) (pos c k tm pk : Nat) (t : Term 0)
    (m : Memory) (read : Reads w pos (Encoding.encodeTerm t)) (fit : pos ≤ w.length+1)
    (room : c+1 ≤ pk) (field : SearchCounter.Field m (c+1) (List.replicate k false))
    (gate : m c=none) (safe : t.eval Fin.elim0 < 2^k)
    (blank : ∀ i, c+1+k < i → i ≤ c+1+k+WordAdder.OperandStage.EqualityReader.SyntaxSkip.termRise t+1 → m i=none) :
    ∃ ticks high u, ∃ out : List Bool, high ≤ max pk (c+1+k+WordAdder.OperandStage.EqualityReader.SyntaxSkip.termRise t+2) ∧
      Outside u m c k ∧ out.length=k ∧ SearchCounter.number out=t.eval Fin.elim0 ∧
      SearchCounter.Field u (c+1) out ∧ travelRun machine w ticks (beginAt machine pos c tm pk m)=
        atCell (.inr true) (pos+(Encoding.encodeTerm t).length) c (tm+ticks) high u := by
  simpa only [SearchCounter.FieldInit.zeros_value,List.length_replicate,Nat.zero_add,value] using
    accumulate w pos c tm pk t (List.replicate k false) m read fit room field gate
      (by simpa only [SearchCounter.FieldInit.zeros_value,List.length_replicate,Nat.zero_add,value] using safe)
      (by simpa only [List.length_replicate] using blank)

theorem value_lt_tokens (t : Term 0) : value t < (Encoding.encodeTerm t).length := by
  induction t with
  | var i => exact Fin.elim0 i
  | zero => decide
  | succ a ih =>
    change value a+1 < (Encoding.Token.succ :: Encoding.encodeTerm a).length
    simp only [List.length_cons]
    omega
  | add a b ia ib =>
    change value a+value b < (Encoding.Token.add :: (Encoding.encodeTerm a ++ Encoding.encodeTerm b)).length
    simp only [List.length_cons,List.length_append]
    omega

/-- A length bound discharges the numeric fit and scratch hypotheses.
The scratch allowance is measured in original tokens. -/
theorem length_budget (w : TapeMachine.Word) (t : Term 0) (pos c k tm pk : Nat)
    (m : Memory) (read : Reads w pos (Encoding.encodeTerm t)) (fit : pos ≤ w.length+1)
    (room : c+1 ≤ pk) (field : SearchCounter.Field m (c+1) (List.replicate k false))
    (gate : m c=none) (capacity : (Encoding.encodeTerm t).length ≤ 2^k)
    (free : ∀ i, c+1+k < i → i ≤ c+1+k+(Encoding.encodeTerm t).length → m i=none) :
    ∃ ticks high u, ∃ out : List Bool, high ≤ max pk (c+k+(Encoding.encodeTerm t).length+2) ∧
      Outside u m c k ∧ out.length=k ∧ SearchCounter.number out=value t ∧
      SearchCounter.Field u (c+1) out ∧ travelRun machine w ticks (beginAt machine pos c tm pk m)=
        atCell (.inr true) (pos+(Encoding.encodeTerm t).length) c (tm+ticks) high u := by
  have rise := WordAdder.OperandStage.EqualityReader.SyntaxSkip.span_size
    (WordAdder.OperandStage.EqualityReader.SyntaxSkip.term_span t)
  obtain ⟨ticks,high,u,out,small,ext,len,num,field',run⟩ := ground_value w pos c k tm pk t m read fit room field gate
    ((value_lt_tokens t).trans_le capacity) (fun i lo hi => free i lo (by omega))
  exact ⟨ticks,high,u,out,small.trans (max_le_max_left _ (by omega)),ext,len,num,field',run⟩

/-- A linked service can use the updated accumulator at the next source token. -/
theorem accumulate_into (service : TapeMachine.Program) (w : TapeMachine.Word) (pos c tm pk : Nat)
    (t : Term 0) (bs : List Bool) (m : Memory) (read : Reads w pos (Encoding.encodeTerm t))
    (fit : pos ≤ w.length+1) (room : c+1 ≤ pk) (field : SearchCounter.Field m (c+1) bs)
    (gate : m c=none) (safe : SearchCounter.number bs+value t < 2^bs.length)
    (free : ∀ i, c+1+bs.length < i →
      i ≤ c+1+bs.length+WordAdder.OperandStage.EqualityReader.SyntaxSkip.termRise t+1 → m i=none) :
    ∃ ticks high u, ∃ out : List Bool, high ≤ max pk (c+1+bs.length+WordAdder.OperandStage.EqualityReader.SyntaxSkip.termRise t+2) ∧
      Outside u m c bs.length ∧ out.length=bs.length ∧ SearchCounter.number out=SearchCounter.number bs+value t ∧
      SearchCounter.Field u (c+1) out ∧ ∀ extra,
      travelRun (sequence machine service) w (ticks+extra) (beginAt (sequence machine service) pos c tm pk m) =
        liftConfig (simState machine.states) (travelRun service w extra
          (beginAt service (pos+(Encoding.encodeTerm t).length) c (tm+ticks) high u)) := by
  obtain ⟨ticks,high,u,out,bound,ext,len,num,field',run⟩ :=
    accumulate w pos c tm pk t bs m read fit room field gate safe free
  exact ⟨ticks,high,u,out,bound,ext,len,num,field',fun extra =>
    timed_handoff machine service w pos c tm pk _ c high ticks extra m u true fit room run⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum
