module

public import PresburgerSearchAdder

/-! Stage two adjacent binary words in alternating cells of a fresh row.
The same shuttle copies either lane, crossing one intervening delimited
field, which is empty on the second pass. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.WordAdder.OperandStage

abbrev Cursor := Fin 20

def bank (b : Bool) (j : Fin 8) : Cursor :=
  if b then ⟨10+j.val,by have h:=j.isLt; omega⟩ else ⟨2+j.val,by have h:=j.isLt; omega⟩

def ferry (b : Bool) (j : Nat) (v : Option Bool) : TapeMachine.Action 20 :=
  match j with
  | 0 => .move (bank b (if v.isSome then 0 else 1)) v .stay .right
  | 1 => .move (bank b (if v.isSome then 1 else 2)) v .stay .right
  | 2 => .move (bank b 3) v .stay .right
  | 3 => if v.isSome then .move (bank b 2) v .stay .right
         else .move (bank b 4) (some b) .stay .left
  | 4 => .move (bank b 5) v .stay .left
  | 5 => .move (bank b (if v.isSome then 4 else 6)) v .stay .left
  | 6 => .move (bank b (if v.isSome then 6 else 7)) v .stay .left
  | _ => if v.isSome then .move (bank b 7) v .stay .left
         else .move 1 (some b) .stay .right

def transferCode (finish : Bool) (q : Cursor) (v : Option Bool) : TapeMachine.Action 20 :=
  if q=0 then .move 1 v .stay .right
  else if q=1 then match v with
    | some b => .move (bank b 0) none .stay .right
    | none => if finish then .move 18 none .stay .right else .halt true
  else if q.val<10 then ferry false (q.val-2) v
  else if q.val<18 then ferry true (q.val-10) v
  else if q=18 then .move 19 v .stay .right else .halt true

def transfer (finish : Bool) := device (0 : Cursor) (transferCode finish)

def ink : Memory → Nat → List Bool → Memory
  | m, _, [] => m
  | m, x, b::bs => ink (SearchCounter.put m x (some b)) (x+2) bs

theorem ink_elsewhere (bs : List Bool) (m : Memory) (x i : Nat)
    (miss : ∀ j < bs.length, i ≠ x+2*j) : ink m x bs i=m i := by
  induction bs generalizing m x with
  | nil => rfl
  | cons b bs ih =>
    have fresh := miss 0 (by simp)
    have later (j : Nat) (hj : j < bs.length) : i ≠ x+2+2*j := by
      have h := miss (j+1) (by simp only [List.length_cons]; omega)
      omega
    exact (ih _ (x+2) later).trans (ite_eq_right (by simpa using fresh))

def Lane (m : Memory) : Nat → List Bool → Prop
  | _, [] => True
  | x, b::bs => m x=some b ∧ Lane m (x+2) bs

theorem ink_lane (bs : List Bool) (m : Memory) (x : Nat) : Lane (ink m x bs) x bs := by
  induction bs generalizing m x with
  | nil => trivial
  | cons b bs ih =>
    let u := SearchCounter.put m x (some b)
    have head := ink_elsewhere bs u (x+2) x (by intro j hj; omega)
    exact ⟨head.trans (by simp [u,SearchCounter.put]),ih u (x+2)⟩

def Trip (f : Bool) (w : TapeMachine.Word) (pos cap : Nat)
    (q : Sum Cursor Bool) (x : Nat) (m : Memory) (r : Sum Cursor Bool) (y : Nat) (u : Memory) : Prop :=
  ∀ tm pk, x+1 ≤ pk → pk ≤ cap → ∃ t high, y+1 ≤ high ∧ high ≤ cap ∧
    travelRun (transfer f) w t (atCell q pos x tm pk m)=atCell r pos y (tm+t) high u

theorem compose {f : Bool} {w : TapeMachine.Word} {pos cap x y z : Nat}
    {a b c : Sum Cursor Bool} {m u v : Memory} (h : Trip f w pos cap a x m b y u)
    (j : Trip f w pos cap b y u c z v) : Trip f w pos cap a x m c z v := by
  intro tm pk room old
  obtain ⟨t,k,lo,hi,p⟩ := h tm pk room old
  obtain ⟨s,h',lo',hi',q⟩ := j (tm+t) k lo hi
  refine ⟨t+s,h',lo',hi',?_⟩
  have path := (travel_add (transfer f) w t s (atCell a pos x tm pk m)).trans
    ((congrArg (travelRun (transfer f) w s) p).trans q)
  exact path.trans (congrArg (fun clock => atCell c pos z clock h' v) (Nat.add_assoc tm t s))

theorem stationary (f : Bool) (w : TapeMachine.Word) (pos cap : Nat) (q : Cursor) (x : Nat) (m : Memory) :
    Trip f w pos cap (.inl q) x m (.inl q) x m := by
  intro tm pk room old
  exact ⟨0,pk,room,old,rfl⟩

theorem step {f : Bool} {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (q r : Cursor) (x y : Nat) (m u : Memory) (v : Option Bool) (dir : TapeMachine.Motion)
    (act : transferCode f q (m x)=.move r v .stay dir) (dest : TapeMachine.shift x dir=y)
    (write : SearchCounter.put m x v=u) (room : y+1 ≤ cap) :
    Trip f w pos cap (.inl q) x m (.inl r) y u := by
  intro tm pk _ old
  refine ⟨1,max pk (y+1),le_max_right _ _,max_le old room,?_⟩
  rw [travel_one]
  change TapeMachine.perform w (atCell (.inl q) pos x tm pk m) (transferCode f q (m x))=_
  rw [act]
  change atCell (.inl r) (min pos (w.length+1)) (TapeMachine.shift x dir) (tm+1)
    (max pk (TapeMachine.shift x dir+1)) (SearchCounter.put m x v)=_
  rw [dest,write,min_eq_left fit]

theorem stride {f : Bool} {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (q r : Cursor) (x y : Nat) (m : Memory) (dir : TapeMachine.Motion)
    (act : transferCode f q (m x)=.move r (m x) .stay dir) (dest : TapeMachine.shift x dir=y)
    (room : y+1 ≤ cap) : Trip f w pos cap (.inl q) x m (.inl r) y m :=
  step fit q r x y m m (m x) dir act dest (SearchCounter.put_read _ _) room

theorem repeat_moves {f : Bool} {w : TapeMachine.Word} {pos cap : Nat} (q : Cursor)
    (m : Memory) (atPos : Nat → Nat) (n : Nat)
    (one : ∀ j < n, Trip f w pos cap (.inl q) (atPos j) m (.inl q) (atPos (j+1)) m) :
    Trip f w pos cap (.inl q) (atPos 0) m (.inl q) (atPos n) m := by
  induction n with
  | zero => exact stationary _ _ _ _ _ _ _
  | succ n ih => exact compose (ih (fun j hj => one j (by omega))) (one n (by omega))

theorem walk_right {f : Bool} {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (q : Cursor) (m : Memory) (a b : Nat) (order : a ≤ b) (room : b+1 ≤ cap)
    (act : ∀ i, a ≤ i → i < b → transferCode f q (m i)=.move q (m i) .stay .right) :
    Trip f w pos cap (.inl q) a m (.inl q) b m := by
  have path := repeat_moves q m (fun j => a+j) (b-a) (fun j hj =>
    stride (cap:=cap) fit q q (a+j) (a+(j+1)) m .right (act _ (by omega) (by omega))
      (by change a+j+1=a+(j+1); omega) (by omega))
  simpa only [Nat.add_zero,show a+(b-a)=b by omega] using path

theorem walk_left {f : Bool} {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (q : Cursor) (m : Memory) (a b : Nat) (order : a ≤ b) (room : b+1 ≤ cap)
    (act : ∀ i, a < i → i ≤ b → transferCode f q (m i)=.move q (m i) .stay .left) :
    Trip f w pos cap (.inl q) b m (.inl q) a m := by
  have path := repeat_moves q m (fun j => b-j) (b-a) (fun j hj =>
    stride (cap:=cap) fit q q (b-j) (b-(j+1)) m .left (act _ (by omega) (by omega))
      (by change b-j-1=b-(j+1); omega) (by omega))
  simpa only [Nat.sub_zero,show b-(b-a)=a by omega] using path

theorem has_bit {v : Option Bool} (h : v ≠ none) : ∃ b, v=some b := by
  cases v with
  | none => exact False.elim (h rfl)
  | some b => exact ⟨b,rfl⟩

theorem copy_one {f : Bool} {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (m : Memory) (x s z n : Nat) (b : Bool) (before : x<s) (gap : s<z) (old : m x=some b)
    (src : ∀ i, x < i → i < s → m i ≠ none) (sep : m s=none)
    (middle : ∀ i, s < i → i < z → m i ≠ none) (gate : m z=none)
    (used : ∀ j < n, m (z+2+2*j) ≠ none) (blank : m (z+2+2*n)=none)
    (room : z+2+2*n+1 ≤ cap) :
    Trip f w pos cap (.inl 1) x m (.inl 1) (x+1) (SearchCounter.put m (z+2+2*n) (some b)) := by
  let y := z+2+2*n
  let hole := SearchCounter.put m x none
  let u := SearchCounter.put m y (some b)
  let v := SearchCounter.put hole y (some b)
  have he (i : Nat) (ne : i ≠ x) : hole i=m i := ite_eq_right ne
  have ve (i : Nat) (nx : i ≠ x) (ny : i ≠ y) : v i=m i := (ite_eq_right ny : v i=hole i).trans (he i nx)
  have hs := (he s (by omega)).trans sep
  have hz := (he z (by omega)).trans gate
  have hy := (he y (by dsimp [y]; omega)).trans blank
  have vs := (ve s (by omega) (by dsimp [y]; omega)).trans sep
  have vz := (ve z (by omega) (by dsimp [y]; omega)).trans gate
  have vx : v x=none := by simp [v,hole,SearchCounter.put,show x ≠ y by dsimp [y]; omega]
  have pickup := step (f:=f) (cap:=cap) fit 1 (bank b 0) x (x+1) m hole none .right
    (by rw [old]; rfl) rfl rfl (by omega)
  have outA := walk_right (f:=f) (cap:=cap) fit (bank b 0) hole (x+1) s (by omega) (by omega) (by
    intro i lo hi
    obtain ⟨bit,h⟩ := has_bit (src i (by omega) hi)
    rw [he i (by omega),h]; cases b <;> rfl)
  have passS := stride (f:=f) (cap:=cap) fit (bank b 0) (bank b 1) s (s+1) hole .right
    (by rw [hs]; cases b <;> rfl) rfl (by omega)
  have outB := walk_right (f:=f) (cap:=cap) fit (bank b 1) hole (s+1) z (by omega) (by omega) (by
    intro i lo hi
    obtain ⟨bit,h⟩ := has_bit (middle i (by omega) hi)
    rw [he i (by omega),h]; cases b <;> rfl)
  have passZ := stride (f:=f) (cap:=cap) fit (bank b 1) (bank b 2) z (z+1) hole .right
    (by rw [hz]; cases b <;> rfl) rfl (by omega)
  have laneStart := stride (f:=f) (cap:=cap) fit (bank b 2) (bank b 3) (z+1) (z+2) hole .right
    (by cases b <;> rfl) rfl (by omega)
  have scan := repeat_moves (f:=f) (w:=w) (pos:=pos) (cap:=cap) (bank b 3) hole (fun j => z+2+2*j) n (by
    intro j hj
    let a := z+2+2*j
    obtain ⟨bit,h⟩ := has_bit (used j hj)
    have hit : hole a=some bit := (he a (by dsimp [a]; omega)).trans h
    have one := stride (f:=f) (cap:=cap) fit (bank b 3) (bank b 2) a (a+1) hole .right
      (by rw [hit]; cases b <;> rfl) rfl (by dsimp [a]; omega)
    exact compose one (stride fit (bank b 2) (bank b 3) (a+1) (z+2+2*(j+1)) hole .right
      (by cases b <;> rfl) (by change a+1+1=_; dsimp [a]; omega) (by omega)))
  have deposit := step (f:=f) (cap:=cap) fit (bank b 3) (bank b 4) y (y-1) hole v (some b) .left
    (by rw [hy]; cases b <;> rfl) rfl rfl (by dsimp [y]; omega)
  have turn := stride (f:=f) (cap:=cap) fit (bank b 4) (bank b 5) (y-1) (z+2*n) v .left
    (by cases b <;> rfl) (by change y-1-1=_; dsimp [y]; omega) (by omega)
  have retreat := repeat_moves (f:=f) (w:=w) (pos:=pos) (cap:=cap) (bank b 5) v (fun j => z+2*(n-j)) n (by
    intro j hj
    let a := z+2*(n-j)
    have loc : a=z+2+2*(n-j-1) := by dsimp [a]; omega
    obtain ⟨bit,h⟩ := has_bit (used (n-j-1) (by omega))
    have hit : v a=some bit := by
      rw [ve a (by dsimp [a]; omega) (by dsimp [a,y]; omega),loc,h]
    have one := stride (f:=f) (cap:=cap) fit (bank b 5) (bank b 4) a (a-1) v .left
      (by rw [hit]; cases b <;> rfl) rfl (by dsimp [a]; omega)
    exact compose one (stride fit (bank b 4) (bank b 5) (a-1) (z+2*(n-(j+1))) v .left
      (by cases b <;> rfl) (by change a-1-1=_; dsimp [a]; omega) (by omega)))
  simp only [Nat.sub_zero,Nat.sub_self,Nat.mul_zero,Nat.add_zero] at retreat
  have leaveZ := stride (f:=f) (cap:=cap) fit (bank b 5) (bank b 6) z (z-1) v .left
    (by rw [vz]; cases b <;> rfl) rfl (by omega)
  have backB := walk_left (f:=f) (cap:=cap) fit (bank b 6) v s (z-1) (by omega) (by omega) (by
    intro i lo hi
    obtain ⟨bit,h⟩ := has_bit (middle i lo (by omega))
    rw [ve i (by omega) (by dsimp [y]; omega),h]; cases b <;> rfl)
  have leaveS := stride (f:=f) (cap:=cap) fit (bank b 6) (bank b 7) s (s-1) v .left
    (by rw [vs]; cases b <;> rfl) rfl (by omega)
  have backA := walk_left (f:=f) (cap:=cap) fit (bank b 7) v x (s-1) (by omega) (by omega) (by
    intro i lo hi
    obtain ⟨bit,h⟩ := has_bit (src i lo (by omega))
    rw [ve i (by omega) (by dsimp [y]; omega),h]; cases b <;> rfl)
  have restore : SearchCounter.put v x (some b)=u := by
    have ne : x ≠ y := by dsimp [y]; omega
    change SearchCounter.put (SearchCounter.put (SearchCounter.put m x none) y (some b)) x (some b)=_
    rw [commute_put m x y none (some b) ne]
    have val : u x=some b := (ite_eq_right ne : u x=m x).trans old
    change SearchCounter.put (SearchCounter.put u x none) x (some b)=u
    rw [← val]
    exact restore_put u x
  have last := step (f:=f) (cap:=cap) fit (bank b 7) 1 x (x+1) v u (some b) .right
    (by rw [vx]; cases b <;> rfl) rfl restore (by omega)
  have outward := compose pickup (compose outA (compose passS (compose outB passZ)))
  have lane := compose laneStart (compose scan (compose deposit (compose turn retreat)))
  have inward := compose leaveZ (compose backB (compose leaveS (compose backA last)))
  exact compose outward (compose lane inward)

theorem copy_rest {f : Bool} {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (s z : Nat) (gap : s < z) (bs : List Bool) :
    ∀ (m : Memory) (x n : Nat), x+bs.length=s → SearchCounter.Field m x bs →
    (∀ (i : Nat), (s < i) → (i < z) → m i ≠ none) → m z=none → (∀ (j : Nat), j < n → m (z+2+2*j) ≠ none) →
    (∀ (j : Nat), j < bs.length → m (z+2+2*(n+j))=none) → z+2*(n+bs.length)+1 ≤ cap →
    Trip f w pos cap (.inl 1) x m (.inl 1) s (ink m (z+2+2*n) bs) := by
  induction bs with
  | nil =>
    intro m x n edge _ _ _ _ _ _
    change x=s at edge
    subst x
    exact stationary _ _ _ _ _ _ _
  | cons b bs ih =>
    intro m x n edge field middle gate used free room
    simp only [List.length_cons] at edge free room
    let y := z+2+2*n
    let u := SearchCounter.put m y (some b)
    have sep := field_end m x (b::bs) field
    simp only [List.length_cons] at sep
    rw [edge] at sep
    have source (i : Nat) (lo : x < i) (hi : i < s) : m i ≠ none := by
      have inside := SearchCounter.field_inside m bs (x+1) (i-(x+1)) field.2 (by omega)
      rwa [show x+1+(i-(x+1))=i by omega] at inside
    have part := copy_one (f:=f) (cap:=cap) fit m x s z n b (by omega) gap field.1 source sep middle gate
      used (by simpa only [Nat.add_zero] using free 0 (Nat.zero_lt_succ _)) (by omega)
    have tailField := field_prefix m u bs (x+1)
      (fun i hi => ite_eq_right (show i ≠ y by dsimp [y]; omega)) field.2
    have early (i : Nat) (hi : i ≤ z) : u i=m i := ite_eq_right (by dsimp [y]; omega)
    have rest := ih u (x+1) (n+1) (by omega) tailField
      (fun i lo hi => by rw [early i (by omega)]; exact middle i lo hi)
      ((early z le_rfl).trans gate)
      (by intro j hj
          by_cases eqn : j=n
          · subst j; simp [u,y,SearchCounter.put]
          · have ne : z+2+2*j ≠ y := by dsimp [y]; omega
            exact fun h => used j (by omega) ((ite_eq_right ne : u (z+2+2*j)=m (z+2+2*j)).symm.trans h))
      (by intro j hj
          have ne : z+2+2*(n+1+j) ≠ y := by dsimp [y]; omega
          rw [show u (z+2+2*(n+1+j))=m (z+2+2*(n+1+j)) from ite_eq_right ne]
          simpa only [show n+1+j=n+(j+1) by omega] using free (j+1) (by omega))
      (by omega)
    have loc : z+2+2*n+2=z+2+2*(n+1) := by omega
    change Trip f w pos cap (.inl 1) x m (.inl 1) s (ink u (z+2+2*n+2) bs)
    rw [loc]
    exact compose part rest

def endHead (f : Bool) (s : Nat) := if f then s+2 else s

theorem finish_pass (f : Bool) (w : TapeMachine.Word) (m : Memory) (s pos cap : Nat)
    (fit : pos ≤ w.length+1) (sep : m s=none) (space : s+3 ≤ cap) :
    Trip f w pos cap (.inl 1) s m (.inr true) (endHead f s) m := by
  cases f with
  | false =>
    intro tm pk room old
    refine ⟨1,pk,room,old,?_⟩
    rw [travel_one]
    change TapeMachine.perform w _ (transferCode false 1 (m s))=_
    rw [sep]; rfl
  | true =>
    have a := stride (f:=true) (cap:=cap) fit 1 18 s (s+1) m .right
      (by rw [sep]; rfl) rfl (by omega)
    have b := stride (f:=true) (cap:=cap) fit 18 19 (s+1) (s+2) m .right rfl rfl space
    have stop : Trip true w pos cap (.inl 19) (s+2) m (.inr true) (s+2) m := by
      intro tm pk room old
      exact ⟨1,pk,room,old,rfl⟩
    exact compose a (compose b stop)

theorem pass_run (f : Bool) (w : TapeMachine.Word) (m : Memory) (g s z pos cap : Nat) (bs : List Bool)
    (fit : pos ≤ w.length+1) (endAt : g+1+bs.length=s) (gap : s < z)
    (field : SearchCounter.Field m (g+1) bs) (middle : ∀ (i : Nat), (s < i) → (i < z) → m i ≠ none)
    (gate : m z=none) (free : ∀ j < bs.length, m (z+2+2*j)=none)
    (space : z+2*bs.length+1 ≤ cap) (exitSpace : s+3 ≤ cap) :
    Trip f w pos cap (.inl 0) g m (.inr true) (endHead f s) (ink m (z+2) bs) := by
  have a := stride (f:=f) (cap:=cap) fit 0 1 g (g+1) m .right rfl rfl (by omega)
  have b := copy_rest (f:=f) (cap:=cap) fit s z gap bs m (g+1) 0 endAt field middle gate
    (by intro j hj; omega) (by simpa only [Nat.zero_add] using free) (by simpa only [Nat.zero_add] using space)
  simp only [Nat.mul_zero,Nat.add_zero] at b
  have sep := field_end m (g+1) bs field
  rw [endAt] at sep
  have keep := ink_elsewhere bs m (z+2) s (by intro j hj; omega)
  exact compose a (compose b (finish_pass f w _ s pos cap fit (keep.trans sep) exitSpace))

theorem other_lane (xs bs : List Bool) (m : Memory) (x : Nat)
    (ready : Lane m x xs) : Lane (ink m (x+1) bs) x xs := by
  have liftLane (ys : List Bool) (a : Nat) (u : Memory)
      (atBits : ∀ j < ys.length, u (a+2*j)=m (a+2*j)) (h : Lane m a ys) : Lane u a ys := by
    induction ys generalizing a with
    | nil => trivial
    | cons b ys ih =>
      have first := atBits 0 (by simp)
      simp only [Nat.mul_zero,Nat.add_zero] at first
      refine ⟨first.trans h.1,ih (a+2) ?_ h.2⟩
      intro j hj
      have eqn := atBits (j+1) (by simp only [List.length_cons]; omega)
      simpa only [show a+2+2*j=a+2*(j+1) by omega] using eqn
  exact liftLane xs x _ (fun j _ => ink_elsewhere bs m (x+1) (x+2*j) (by intro h hh; omega)) ready

theorem paired_field (xs ys : List Bool) (m : Memory) (x : Nat) (same : xs.length=ys.length)
    (a : Lane m x xs) (b : Lane m (x+1) ys) (stop : m (x+2*xs.length)=none) :
    SearchCounter.Field m x (weave (xs.zip ys)) := by
  induction xs generalizing ys x with
  | nil =>
    cases ys with
    | nil => exact stop
    | cons y ys => simp at same
  | cons digit xs ih =>
    cases ys with
    | nil => simp at same
    | cons bit ys =>
      refine ⟨a.1,b.1,ih ys (x+2) (by simpa using same) a.2 b.2 ?_⟩
      simpa only [List.length_cons,show x+2* (xs.length+1)=x+2+2*xs.length by omega] using stop

def stager := sequence (transfer false) (transfer true)

def resultTape (m : Memory) (base : Nat) (xs ys : List Bool) := ink (ink m base xs) (base+1) ys

/-- The right delimiter of the second word is followed by one spare blank
and then the fresh row. After both passes the head is on its first digit. -/
theorem stage_words (w : TapeMachine.Word) (m : Memory) (xs ys : List Bool) (g pos tm pk : Nat)
    (fit : pos ≤ w.length+1) (room : g+1 ≤ pk) (same : xs.length=ys.length) :
    let s := g+xs.length+1
    let r := s+ys.length+1
    let base := r+2
    SearchCounter.Field m (g+1) xs → SearchCounter.Field m (s+1) ys →
    (∀ (i : Nat), (r < i) → (i ≤ base+2*xs.length) → m i=none) →
    ∃ t high, base+1 ≤ high ∧ high ≤ max pk (base+2*xs.length+1) ∧
      travelRun stager w t (beginAt stager pos g tm pk m) =
        atCell (.inr true) pos base (tm+t) high (resultTape m base xs ys) ∧
      SearchCounter.Field (resultTape m base xs ys) base (weave (xs.zip ys)) ∧
      ∀ i, i < base ∨ base+2*xs.length ≤ i → resultTape m base xs ys i=m i := by
  let s := g+xs.length+1
  let r := s+ys.length+1
  let base := r+2
  let cap := max pk (base+2*xs.length+1)
  have limit : base+2*xs.length+1 ≤ cap := le_max_right _ _
  dsimp only
  intro fieldA fieldB fresh
  change SearchCounter.Field m (s+1) ys at fieldB
  change ∀ (i : Nat), (r < i) → (i ≤ base+2*xs.length) → m i=none at fresh
  have addr : s+1+ys.length=r := by dsimp [r]; omega
  have gate := field_end m (s+1) ys fieldB
  rw [addr] at gate
  have mid (i : Nat) (lo : s < i) (hi : i < r) : m i ≠ none := by
    have h := SearchCounter.field_inside m ys (s+1) (i-(s+1)) fieldB (by dsimp [r] at hi; omega)
    rwa [show s+1+(i-(s+1))=i by omega] at h
  have order : s < r := by dsimp [r]; omega
  have capR : r+2+2*xs.length+1 ≤ cap := limit
  let u := ink m base xs
  have passA := pass_run false w m g s r pos cap xs fit (by dsimp [s]; omega) order fieldA mid gate
    (by intro j hj; apply fresh <;> omega) (by omega) (by omega)
  obtain ⟨ta,ha,homeA,boundA,runA⟩ := passA tm pk room (le_max_left _ _)
  change travelRun (transfer false) w ta (beginAt (transfer false) pos g tm pk m) =
    atCell (.inr true) pos s (tm+ta) ha u at runA
  change s+1 ≤ ha at homeA
  have oldB := field_prefix m u ys (s+1)
    (fun i hi => ink_elsewhere xs m base i (by intro j hj; dsimp [base]; omega)) fieldB
  have spare := (ink_elsewhere xs m base (r+1) (by intro j hj; dsimp [base]; omega)).trans
    (fresh (r+1) (by omega) (by dsimp [base]; omega))
  have freeB (j : Nat) (hj : j < ys.length) : u (r+1+2+2*j)=none := by
    have untouched := ink_elsewhere xs m base (r+1+2+2*j) (by intro k hk; dsimp [base]; omega)
    exact untouched.trans (fresh _ (by omega) (by dsimp [base]; omega))
  have passB := pass_run true w u s r (r+1) pos cap ys fit addr (by omega) oldB
    (by intro i lo hi; omega) spare freeB (by omega) (by omega)
  obtain ⟨tb,hb,homeB,boundB,runB⟩ := passB (tm+ta) ha homeA boundA
  let out := resultTape m base xs ys
  change travelRun (transfer true) w tb (beginAt (transfer true) pos s (tm+ta) ha u) =
    atCell (.inr true) pos base (tm+ta+tb) hb out at runB
  have linked := timed_handoff (transfer false) (transfer true) w pos g tm pk pos s ha ta tb m u true fit room runA
  rw [runB] at linked
  have exterior' (i : Nat) (hi : i < base ∨ base+2*xs.length ≤ i) : out i=m i :=
    (ink_elsewhere ys u (base+1) i (by intro j hj; omega)).trans
      (ink_elsewhere xs m base i (by intro j hj; omega))
  have tailBlank := (exterior' _ (Or.inr le_rfl)).trans
    (fresh (base+2*xs.length) (by dsimp [base]; omega) le_rfl)
  have field := paired_field xs ys out base same (other_lane xs ys u base (ink_lane xs m base))
    (ink_lane ys u (base+1)) tailBlank
  refine ⟨ta+tb,hb,homeB,boundB,?_,field,exterior'⟩
  change travelRun stager w (ta+tb) (beginAt stager pos g tm pk m) =
    atCell (.inr true) pos base (tm+ta+tb) hb out at linked
  rw [Nat.add_assoc tm ta tb] at linked
  exact linked

def stageAdder := sequence stager adder

/-- Physical addition from ordinary adjacent source fields with no
pre-interleaved operand. The Boolean halt flag is the output carry. -/
theorem stage_add (w : TapeMachine.Word) (m : Memory) (xs ys : List Bool) (g pos tm pk : Nat)
    (fit : pos ≤ w.length+1) (room : g+1 ≤ pk) (same : xs.length=ys.length) :
    let s := g+xs.length+1
    let r := s+ys.length+1
    let base := r+2
    let ps := xs.zip ys
    SearchCounter.Field m (g+1) xs → SearchCounter.Field m (s+1) ys →
    (∀ (i : Nat), (r < i) → (i ≤ base+2*xs.length) → m i=none) →
    ∃ t high u, high ≤ max pk (base+2*xs.length+1) ∧
      travelRun stageAdder w t (beginAt stageAdder pos g tm pk m) =
        atCell (.inr (carryOut false ps)) pos (base+2*xs.length) (tm+t) high u ∧
      SearchCounter.Field u base (weave (resultRow false ps)) ∧
      ∀ i, i < base ∨ base+2*xs.length ≤ i → u i=m i := by
  let s := g+xs.length+1
  let r := s+ys.length+1
  let base := r+2
  let ps := xs.zip ys
  let staged := resultTape m base xs ys
  dsimp only
  intro a b free
  obtain ⟨t,h,home,bound,prep,field,fixed⟩ := stage_words w m xs ys g pos tm pk fit room same a b free
  have len : ps.length=xs.length := (zip_words xs ys same).2.2
  have sumRun := add_run w pos fit ps staged base (tm+t) h false field home
  rw [len] at sumRun
  change travelRun adder w (2*xs.length+1) (beginAt adder pos base (tm+t) h staged)=_ at sumRun
  have link := timed_handoff stager adder w pos g tm pk pos base h t (2*xs.length+1) m staged true fit room prep
  rw [sumRun] at link
  refine ⟨t+(2*xs.length+1),max h (base+2*xs.length+1),writeRow staged base false ps,
    max_le bound (le_max_right _ _),?_,written_field ps staged base false field,?_⟩
  · change travelRun stageAdder w (t+(2*xs.length+1)) (beginAt stageAdder pos g tm pk m) =
      atCell (.inr (carryOut false ps)) pos (base+2*xs.length) ((tm+t)+(2*xs.length+1))
        (max h (base+2*xs.length+1)) (writeRow staged base false ps) at link
    rw [Nat.add_assoc tm t (2*xs.length+1)] at link
    exact link
  · intro i hi
    exact (exterior ps staged base false i (by simpa only [len] using hi)).trans (fixed i hi)

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.WordAdder.OperandStage
