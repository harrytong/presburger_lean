module

public import PresburgerSearchBinder

/-! Allocate the next active binder field on the same tape. Each old digit
is temporarily made blank and retained in finite control while two zero
digits are appended beyond the shared delimiter. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack

abbrev S := Fin 12

def phase (b : Bool) (k : Fin 5) : S :=
  if b then ⟨7+k.val,by have h:=k.isLt; omega⟩ else ⟨2+k.val,by have h:=k.isLt; omega⟩

def shuttle (b : Bool) (k : Nat) (v : Option Bool) : TapeMachine.Action 12 :=
  match k with
  | 0 => .move (phase b (if v.isSome then 0 else 1)) v .stay .right
  | 1 => if v.isSome then .move (phase b 1) v .stay .right
         else .move (phase b 2) (some false) .stay .right
  | 2 => .move (phase b 3) (some false) .stay .left
  | 3 => .move (phase b (if v.isSome then 3 else 4)) v .stay .left
  | _ => if v.isSome then .move (phase b 4) v .stay .left
         else .move 1 (some b) .stay .right

def pushCode (q : S) (v : Option Bool) : TapeMachine.Action 12 :=
  if q=0 then .move 1 v .stay .right
  else if q=1 then match v with
    | some b => .move (phase b 0) none .stay .right
    | none => .halt true
  else if q.val < 7 then shuttle false (q.val-2) v else shuttle true (q.val-7) v

def pusher := device (0 : S) pushCode

def Trace (w : TapeMachine.Word) (pos cap : Nat) (q : Sum S Bool) (x : Nat) (m : Memory)
    (r : Sum S Bool) (y : Nat) (u : Memory) : Prop :=
  ∀ tm pk, pk ≤ cap → ∃ t high, high ≤ cap ∧
    travelRun pusher w t (atCell q pos x tm pk m) = atCell r pos y (tm+t) high u

theorem chain_trace {w : TapeMachine.Word} {pos cap : Nat} {q r z : Sum S Bool}
    {x y a : Nat} {m v u : Memory} (h : Trace w pos cap q x m r y v)
    (k : Trace w pos cap r y v z a u) : Trace w pos cap q x m z a u := by
  intro tm pk hp
  obtain ⟨t,p,b,first⟩ := h tm pk hp
  obtain ⟨s,high,hs,last⟩ := k (tm+t) p b
  refine ⟨t+s,high,hs,?_⟩
  have path := (travel_add pusher w t s (atCell q pos x tm pk m)).trans
    ((congrArg (travelRun pusher w s) first).trans last)
  exact path.trans (congrArg (fun clock => atCell z pos a clock high u) (Nat.add_assoc tm t s))

theorem write_one {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (q r : S) (x y : Nat) (m u : Memory) (v : Option Bool) (d : TapeMachine.Motion)
    (op : pushCode q (m x) = .move r v .stay d) (dest : TapeMachine.shift x d=y)
    (mem : SearchCounter.put m x v=u) (room : y+1 ≤ cap) :
    Trace w pos cap (.inl q) x m (.inl r) y u := by
  intro tm pk h
  refine ⟨1,max pk (y+1),max_le h room,?_⟩
  rw [travel_one]
  change TapeMachine.perform w (atCell (.inl q) pos x tm pk m) (pushCode q (m x)) = _
  rw [op]
  change atCell (.inl r) (min pos (w.length+1)) (TapeMachine.shift x d) (tm+1)
    (max pk (TapeMachine.shift x d+1)) (SearchCounter.put m x v) = _
  rw [dest,mem,min_eq_left fit]

theorem walk_one {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (q r : S) (x y : Nat) (m : Memory) (d : TapeMachine.Motion)
    (op : pushCode q (m x) = .move r (m x) .stay d) (dest : TapeMachine.shift x d=y)
    (room : y+1 ≤ cap) : Trace w pos cap (.inl q) x m (.inl r) y m :=
  write_one fit q r x y m m (m x) d op dest (SearchCounter.put_read _ _) room

theorem walk_many {w : TapeMachine.Word} {pos cap : Nat} (q : S) (m : Memory)
    (loc : Nat → Nat) (n : Nat)
    (step : ∀ i < n, Trace w pos cap (.inl q) (loc i) m (.inl q) (loc (i+1)) m) :
    Trace w pos cap (.inl q) (loc 0) m (.inl q) (loc n) m := by
  induction n with
  | zero => intro tm pk h; exact ⟨0,pk,h,rfl⟩
  | succ n ih => exact chain_trace (ih (fun i hi => step i (by omega))) (step n (by omega))

theorem sweep_right {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (q : S) (lo hi : Nat) (m : Memory) (order : lo ≤ hi) (room : hi+1 ≤ cap)
    (act : ∀ x, lo ≤ x → x < hi → pushCode q (m x) = .move q (m x) .stay .right) :
    Trace w pos cap (.inl q) lo m (.inl q) hi m := by
  have path := walk_many (w:=w) (pos:=pos) (cap:=cap) q m (fun j => lo+j) (hi-lo)
    (fun j hj => walk_one fit q q (lo+j) (lo+(j+1)) m .right (act _ (by omega) (by omega))
      (by change lo+j+1=lo+(j+1); omega) (by omega))
  simpa only [Nat.add_zero,show lo+(hi-lo)=hi by omega] using path

theorem sweep_left {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (q : S) (lo hi : Nat) (m : Memory) (order : lo ≤ hi) (room : hi+1 ≤ cap)
    (act : ∀ x, lo < x → x ≤ hi → pushCode q (m x) = .move q (m x) .stay .left) :
    Trace w pos cap (.inl q) hi m (.inl q) lo m := by
  have path := walk_many (w:=w) (pos:=pos) (cap:=cap) q m (fun j => hi-j) (hi-lo)
    (fun j hj => walk_one fit q q (hi-j) (hi-(j+1)) m .left (act _ (by omega) (by omega))
      (by change hi-j-1=hi-(j+1); omega) (by omega))
  simpa only [Nat.sub_zero,show hi-(hi-lo)=lo by omega] using path

/-- Paint exactly the allocated child digits. Delimiters and all exterior
addresses are read from the original memory. -/
def filled (m : Memory) (s n : Nat) : Memory :=
  fun i => if s < i ∧ i ≤ s+n then some false else m i

theorem filled_succ (m : Memory) (s n : Nat) :
    SearchCounter.put (filled m s n) (s+n+1) (some false) = filled m s (n+1) := by
  funext i
  by_cases h : i=s+n+1
  · subst i; simp [SearchCounter.put,filled,Nat.add_assoc]
  · have equivalent : (s < i ∧ i ≤ s+(n+1)) ↔ (s < i ∧ i ≤ s+n) := by omega
    simp only [SearchCounter.put,ite_eq_right h,filled,equivalent]

theorem commute_put (m : Memory) (i j : Nat) (a b : Option Bool) (ne : i ≠ j) :
    SearchCounter.put (SearchCounter.put m i a) j b =
      SearchCounter.put (SearchCounter.put m j b) i a := by
  funext z
  by_cases h : z=i
  · subst z; simp [SearchCounter.put,ne]
  · simp [SearchCounter.put,h]

theorem restore_put (m : Memory) (i : Nat) :
    SearchCounter.put (SearchCounter.put m i none) i (m i)=m := by
  funext z
  by_cases h : z=i <;> simp [SearchCounter.put,h]

/-- One parent digit is erased, remembered in the state, and restored
before the head advances. The child prefix grows by exactly two cells. -/
theorem copy_digit {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (m : Memory) (x s n : Nat) (b : Bool) (xs : x < s) (old : m x = some b)
    (digits : ∀ i, x < i → i < s → m i ≠ none) (sep : m s=none)
    (free : m (s+n+1)=none) (room : s+n+3 ≤ cap) :
    Trace w pos cap (.inl 1) x (filled m s n) (.inl 1) (x+1) (filled m s (n+2)) := by
  let hole (k : Nat) := SearchCounter.put (filled m s k) x none
  have original (k : Nat) : filled m s k x=some b := by
    simp [filled,show ¬s < x by omega,old]
  have middle (k i : Nat) (hx : x < i) (hs : i < s) : ∃ v, hole k i=some v := by
    have eqn : hole k i=m i := by simp [hole,SearchCounter.put,filled,show i ≠ x by omega,show ¬s < i by omega]
    rw [eqn]
    cases e : m i with
    | none => exact False.elim (digits i hx hs e)
    | some v => exact ⟨v,rfl⟩
  have separator (k : Nat) : hole k s=none := by simp [hole,SearchCounter.put,filled,show s ≠ x by omega,sep]
  have zeroAt (k i : Nat) (hs : s < i) (hk : i ≤ s+k) : hole k i=some false := by
    simp [hole,SearchCounter.put,filled,show i ≠ x by omega,hs,hk]
  have appendZero (k : Nat) : SearchCounter.put (hole k) (s+k+1) (some false)=hole (k+1) := by
    unfold hole
    rw [commute_put _ x (s+k+1) _ _ (by omega),filled_succ]
  have start := write_one (cap:=cap) fit 1 (phase b 0) x (x+1) (filled m s n) (hole n) none .right
    (by rw [original]; rfl) rfl rfl (by omega)
  have forward := sweep_right (cap:=cap) fit (phase b 0) (x+1) s (hole n) (by omega) (by omega)
    (by intro i lo hi; obtain ⟨v,h⟩ := middle n i (by omega) hi; rw [h]; cases b <;> rfl)
  have cross := walk_one (cap:=cap) fit (phase b 0) (phase b 1) s (s+1) (hole n) .right
    (by rw [separator]; cases b <;> rfl) rfl (by omega)
  have child := sweep_right (cap:=cap) fit (phase b 1) (s+1) (s+n+1) (hole n) (by omega) (by omega)
    (by intro i lo hi; rw [zeroAt n i (by omega) (by omega)]; cases b <;> rfl)
  have edge : hole n (s+n+1)=none := by
    simp [hole,SearchCounter.put,filled,show s+n+1 ≠ x by omega,show ¬(s+n+1 ≤ s+n) by omega,free]
  have first := write_one (cap:=cap) fit (phase b 1) (phase b 2) (s+n+1) (s+n+2)
    (hole n) (hole (n+1)) (some false) .right (by rw [edge]; cases b <;> rfl)
    rfl (appendZero n) (by omega)
  have second := write_one (cap:=cap) fit (phase b 2) (phase b 3) (s+n+2) (s+n+1)
    (hole (n+1)) (hole (n+2)) (some false) .left (by cases b <;> rfl)
    (by change s+n+2-1=s+n+1; omega) (by simpa only [Nat.add_assoc] using appendZero (n+1)) (by omega)
  have back := sweep_left (cap:=cap) fit (phase b 3) s (s+n+1) (hole (n+2)) (by omega) (by omega)
    (by intro i lo hi; rw [zeroAt (n+2) i lo (by omega)]; cases b <;> rfl)
  have crossBack := walk_one (cap:=cap) fit (phase b 3) (phase b 4) s (s-1) (hole (n+2)) .left
    (by rw [separator]; cases b <;> rfl) rfl (by omega)
  have home := sweep_left (cap:=cap) fit (phase b 4) x (s-1) (hole (n+2)) (by omega) (by omega)
    (by intro i lo hi; obtain ⟨v,h⟩ := middle (n+2) i lo (by omega); rw [h]; cases b <;> rfl)
  have marker : hole (n+2) x=none := by simp [hole,SearchCounter.put]
  have restore := write_one (cap:=cap) fit (phase b 4) 1 x (x+1) (hole (n+2)) (filled m s (n+2))
    (some b) .right (by rw [marker]; cases b <;> rfl) rfl
    (by rw [← original (n+2)]; exact restore_put _ _) (by omega)
  exact chain_trace start (chain_trace forward (chain_trace cross (chain_trace child
    (chain_trace first (chain_trace second (chain_trace back (chain_trace crossBack (chain_trace home restore))))))))

theorem copy_tail {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (m : Memory) (s : Nat) (sep : m s=none) (remaining : Nat) :
    ∀ x n, x+remaining=s → (∀ i, x ≤ i → i < s → m i ≠ none) →
      (∀ i, s+n < i → i ≤ s+(n+2*remaining) → m i=none) → s+(n+2*remaining)+1 ≤ cap →
      Trace w pos cap (.inl 1) x (filled m s n) (.inr true) s (filled m s (n+2*remaining)) := by
  induction remaining with
  | zero =>
    intro x n edge _ _ _
    simp only [Nat.add_zero] at edge
    subst x
    simp only [Nat.mul_zero,Nat.add_zero]
    intro tm pk hp
    refine ⟨1,pk,hp,?_⟩
    rw [travel_one]
    change TapeMachine.perform w (atCell (.inl (1 : S)) pos s tm pk (filled m s n)) (pushCode 1 (filled m s n s)) = _
    rw [show filled m s n s=none by simp [filled,sep]]; rfl
  | succ r ih =>
    intro x n edge digits free room
    have xs : x < s := by omega
    obtain ⟨b,hb⟩ : ∃ b, m x=some b := by
      cases h : m x with
      | none => exact False.elim (digits x (le_refl _) xs h)
      | some b => exact ⟨b,rfl⟩
    have start := copy_digit (cap:=cap) fit m x s n b xs hb (fun i hx hi => digits i (by omega) hi)
      sep (free _ (by omega) (by omega)) (by omega)
    have same : (n+2)+2*r=n+2*(r+1) := by omega
    have rest := ih (x+1) (n+2) (by omega) (fun i hx hi => digits i (by omega) hi)
      (fun i hx hi => free i (by omega) (by omega)) (by omega)
    rw [same] at rest
    exact chain_trace start rest

theorem push_field (w : TapeMachine.Word) (m : Memory) (g pos tm pk : Nat) (bs : List Bool)
    (fit : pos ≤ w.length+1) (parent : SearchCounter.Field m (g+1) bs)
    (free : ∀ i, g+bs.length+1 < i → i ≤ g+bs.length+1+2*bs.length+1 → m i=none) :
    let s := g+bs.length+1
    let u := filled m s (2*bs.length)
    ∃ t high, high ≤ max pk (s+2*bs.length+1) ∧
      travelRun pusher w t (beginAt pusher pos g tm pk m) = atCell (.inr true) pos s (tm+t) high u ∧
      u s=none ∧ SearchCounter.Field u (s+1) (List.replicate (2*bs.length) false) ∧
      ∀ i, i ≤ s ∨ s+2*bs.length < i → u i=m i := by
  let k := bs.length
  let s := g+k+1
  let cap := max pk (s+2*k+1)
  have room : s+2*k+1 ≤ cap := le_max_right _ _
  have endCell (a : Nat) (bits : List Bool) (h : SearchCounter.Field m a bits) : m (a+bits.length)=none := by
    induction bits generalizing a with
    | nil => exact h
    | cons b bs ih =>
      have last := ih (a+1) h.2
      simpa only [List.length_cons,show a+1+bs.length=a+(bs.length+1) by omega] using last
  have sep : m s=none := by
    have z := endCell (g+1) bs parent
    simpa only [s,k,show g+1+bs.length=g+bs.length+1 by omega] using z
  have start := walk_one (cap:=cap) fit 0 1 g (g+1) m .right rfl rfl (by dsimp only [s] at room; omega)
  have tail := copy_tail (cap:=cap) fit m s sep k (g+1) 0 (by dsimp only [s]; omega)
    (fun i lo hi => by
      have h := SearchCounter.field_inside m bs (g+1) (i-(g+1)) parent
        (by change i < g+bs.length+1 at hi; omega)
      rwa [show (g+1)+(i-(g+1))=i by omega] at h)
    (fun i lo hi => free i (by change s < i; simpa only [Nat.zero_add] using lo)
      (by simp only [Nat.zero_add] at hi; exact hi.trans (Nat.le_succ _)))
    (by simpa only [Nat.zero_add] using room)
  have clean : filled m s 0=m := by
    funext i; simp [filled,show ¬(s < i ∧ i ≤ s) by omega]
  simp only [Nat.zero_add,clean] at tail
  obtain ⟨t,high,bound,run⟩ := chain_trace start tail tm pk (le_max_left _ _)
  have output := SearchCounter.FieldInit.slots_field (filled m s (2*k)) s (2*k) (by
    intro j hj
    by_cases lt : j < 2*k
    · simp [filled,lt,show s < s+j+1 by omega,show s+j+1 ≤ s+2*k by omega]
    · have eqn : j=2*k := by omega
      subst j
      have blank := free (s+2*k+1) (by change s < s+2*k+1; omega) (le_refl _)
      simp [filled,show ¬(s+2*k+1 ≤ s+2*k) by omega,blank])
  have delimiter : filled m s (2*k) s = none := by
    calc
      filled m s (2*k) s = m s := ite_eq_right (fun h => (Nat.lt_irrefl s) h.1)
      _ = none := sep
  exact ⟨t,high,bound,run,delimiter,output,fun i hi =>
    ite_eq_right (show ¬(s < i ∧ i ≤ s+2*k) by omega)⟩

/-- One token drives one append. After the last token the work head is
at the left delimiter of the deepest field and the source head is at zero. -/
def stackMachine : TapeMachine.Program where
  states := 13
  start := 0
  transition q sym v :=
    if q.val=0 then
      match sym with
      | .leftEnd => .halt true
      | .rightEnd => .move 0 v .left .stay
      | .token _ => .move (simState 1 pusher.start) v .left .stay
    else
      let z : S := ⟨q.val-1,by have h := q.isLt; omega⟩
      branchAction (simState 1) (fun _ => .inl (0 : Fin 13)) v (pushCode z v)

theorem stack_rule (q : S) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    stackMachine.transition (simState 1 q) sym v =
      branchAction (simState 1) (fun _ => .inl (0 : Fin 13)) v (pusher.transition q sym v) := by
  let z : S := ⟨1+q.val-1,by have h := q.isLt; omega⟩
  have eqn : z=q := Fin.ext (by change 1+q.val-1=q.val; omega)
  unfold stackMachine
  dsimp only
  rw [ite_eq_right (show (simState 1 q).val ≠ 0 by change 1+q.val ≠ 0; omega)]
  change branchAction _ _ v (pushCode z v) = _
  rw [eqn]; rfl

theorem poll_move (w : TapeMachine.Word) (m : Memory) (i g tm pk : Nat) (q : Fin 13)
    (fit : i ≤ w.length+1)
    (op : stackMachine.transition (0 : Fin 13) (TapeMachine.scanInput w (i+1)) (m g) =
      .move q (m g) .left .stay) :
    travelRun stackMachine w 1 (beginAt stackMachine (i+1) g tm pk m) =
      atCell (.inl q) i g (tm+1) (max pk (g+1)) m := by
  rw [travel_one]
  change TapeMachine.perform w (atCell (.inl (0 : Fin 13)) (i+1) g tm pk m)
    (stackMachine.transition (0 : Fin 13) (TapeMachine.scanInput w (i+1)) (m g)) = _
  rw [op]
  change atCell (.inl q) (min i (w.length+1)) g (tm+1) (max pk (g+1)) (SearchCounter.put m g (m g)) = _
  rw [min_eq_left fit,SearchCounter.put_read]

def lastGuard : Nat → Nat → Nat → Nat
  | 0,g,_ => g
  | d+1,g,k => lastGuard d (g+k+1) (2*k)

def stackPeak : Nat → Nat → Nat → Nat
  | 0,g,k => g+k+1
  | d+1,g,k => stackPeak d (g+k+1) (2*k)

def Stack (m : Memory) : Nat → Nat → Nat → Prop
  | 0,g,k => m g=none ∧ SearchCounter.Field m (g+1) (List.replicate k false)
  | d+1,g,k => (m g=none ∧ SearchCounter.Field m (g+1) (List.replicate k false)) ∧
      Stack m d (g+k+1) (2*k)

theorem stack_at (m : Memory) (j d g k : Nat) (hj : j ≤ d) (stack : Stack m d g k) :
    let s := lastGuard j g k
    m s=none ∧ SearchCounter.Field m (s+1) (List.replicate (k*2^j) false) := by
  induction j generalizing d g k with
  | zero =>
    cases d with
    | zero => simpa only [Stack,lastGuard,pow_zero,Nat.mul_one] using stack
    | succ d => simpa only [lastGuard,pow_zero,Nat.mul_one] using stack.1
  | succ j ih =>
    cases d with
    | zero => omega
    | succ d =>
      have sub := ih d (g+k+1) (2*k) (by omega) stack.2
      have eqn : (2*k)*2^j=k*2^(j+1) := by rw [pow_succ]; ring
      simpa only [lastGuard,eqn] using sub

theorem peak_room (d g k : Nat) : g+k+1 ≤ stackPeak d g k := by
  induction d generalizing g k with
  | zero => exact le_rfl
  | succ d ih =>
    have h := ih (g+k+1) (2*k)
    change g+k+1 ≤ stackPeak d (g+k+1) (2*k)
    omega

theorem field_prefix (m u : Memory) (bs : List Bool) (x : Nat)
    (eqn : ∀ i ≤ x+bs.length, u i=m i) (field : SearchCounter.Field m x bs) :
    SearchCounter.Field u x bs := by
  induction bs generalizing x with
  | nil => exact (eqn x (by simp)).trans field
  | cons b bs ih =>
    refine ⟨(eqn x (by simp)).trans field.1,ih (x+1) ?_ field.2⟩
    intro i hi
    apply eqn
    simp only [List.length_cons]
    omega

theorem stack_run (w : TapeMachine.Word) (d : Nat) (fit : d ≤ w.length) :
    ∀ (g k tm pk cap : Nat) (m : Memory), pk ≤ cap → stackPeak d g k ≤ cap →
    m g=none → SearchCounter.Field m (g+1) (List.replicate k false) →
    (∀ i, g+k < i → m i=none) →
    ∃ t high u, high ≤ cap ∧
      travelRun stackMachine w t (beginAt stackMachine d g tm pk m) =
        atCell (.inr true) 0 (lastGuard d g k) (tm+t) high u ∧ Stack u d g k ∧
      ∀ i ≤ g, u i=m i := by
  induction d with
  | zero =>
    intro g k tm pk cap m hp _ guardCell field _
    exact ⟨1,pk,m,hp,rfl,⟨guardCell,field⟩,fun _ _ => rfl⟩
  | succ d ih =>
    intro g k tm pk cap m old space guardCell field free
    let s := g+k+1
    let nextMem := filled m s (2*k)
    have innerRoom : stackPeak d s (2*k) ≤ cap := space
    have enough := (peak_room d s (2*k)).trans innerRoom
    have headRoom : g+1 ≤ cap := by dsimp only [s] at enough; omega
    have token : d < w.length := by omega
    have scanned : TapeMachine.scanInput w (d+1) = .token w[d] := by
      simp [TapeMachine.scanInput,List.getElem?_eq_getElem token]
    have enter := poll_move w m d g tm pk (simState 1 pusher.start) (by omega)
      (by rw [scanned]; rfl)
    obtain ⟨t,h,small,call,sep,child,ext⟩ := push_field w m g d (tm+1) (max pk (g+1))
      (List.replicate k false) (by omega) field (fun i lo _ => free i (by simp only [List.length_replicate] at lo; omega))
    simp only [List.length_replicate] at small call sep child ext
    change h ≤ max (max pk (g+1)) (s+2*k+1) at small
    have highBound := small.trans (max_le (max_le old headRoom) enough)
    have embedded := mapped_run pusher stackMachine (simState 1) (fun _ => .inl (0 : Fin 13))
      stack_rule w t (beginAt pusher d g (tm+1) (max pk (g+1)) m) (by change d ≤ w.length+1; omega)
      (le_max_right _ _) (congrArg TapeMachine.Config.clock call)
    rw [call] at embedded
    change travelRun stackMachine w t (atCell (.inl (simState 1 pusher.start)) d g (tm+1)
      (max pk (g+1)) m) = beginAt stackMachine d s ((tm+1)+t) h nextMem at embedded
    have safe : ∀ i, s+2*k < i → nextMem i=none := by
      intro i hi
      exact (ext i (Or.inr hi)).trans (free i (by dsimp only [s] at hi; omega))
    obtain ⟨v,z,u,hz,run,built,prefixEq⟩ := ih (by omega) s (2*k) ((tm+1)+t) h cap nextMem
      highBound innerRoom sep child safe
    have prior (i : Nat) (hi : i ≤ s) : u i=m i := (prefixEq i hi).trans (ext i (Or.inl hi))
    have head : g ≤ s := by dsimp only [s]; omega
    refine ⟨(1+t)+v,z,u,hz,?_,⟨⟨(prior g head).trans guardCell,
      field_prefix m u _ _ (fun i hi => prior i (by simp only [List.length_replicate] at hi; dsimp only [s]; omega)) field⟩,
      built⟩,fun i hi => prior i (hi.trans head)⟩
    let start := beginAt stackMachine (d+1) g tm pk m
    have pushed := (travel_add stackMachine w 1 t start).trans
      ((congrArg (travelRun stackMachine w t) enter).trans embedded)
    have path := (travel_add stackMachine w (1+t) v start).trans
      ((congrArg (travelRun stackMachine w v) pushed).trans run)
    exact path.trans (congrArg (fun clock => atCell (n:=13) (.inr true) 0 (lastGuard d s (2*k)) clock z u)
      (show ((tm+1)+t)+v = tm+((1+t)+v) by omega))

def stackBuilder := sequence builder stackMachine

/-- The input length controls the number of pushes. The spare last field
allows uniform initialization even for the empty input. -/
theorem from_blank_stack (w : TapeMachine.Word) :
    let K := 2*w.length+6
    let g := (K+1)+2^K+1
    let k := fieldWidth w.length
    ∃ t high u, high ≤ stackPeak w.length g k ∧ Stack u w.length g k ∧
      TapeMachine.after stackBuilder w t =
        atCell (.inr true) 0 (lastGuard w.length g k) t high u := by
  let K := 2*w.length+6
  let g := (K+1)+2^K+1
  let k := fieldWidth w.length
  let cap := stackPeak w.length g k
  obtain ⟨t,pk,m,hpk,boot,_,_,guardCell,field,free⟩ := build_width w
  have highBound : pk ≤ cap := hpk.trans (peak_room w.length g k)
  have headRoom : g+1 ≤ cap := (Nat.succ_le_succ (Nat.le_add_right g k)).trans (peak_room w.length g k)
  have endSym : TapeMachine.scanInput w (w.length+1)=.rightEnd := by simp [TapeMachine.scanInput]
  have first := poll_move w m w.length g t pk (0 : Fin 13) (by omega) (by rw [endSym]; rfl)
  obtain ⟨v,z,u,hz,path,stack,_⟩ := stack_run w w.length le_rfl g k (t+1) (max pk (g+1))
    cap m (max_le highBound headRoom) le_rfl guardCell field free
  have full : travelRun stackMachine w (1+v) (beginAt stackMachine (w.length+1) g t pk m) =
      atCell (.inr true) 0 (lastGuard w.length g k) (t+(1+v)) z u := by
    rw [travel_add stackMachine w 1 v,first]
    change travelRun stackMachine w v (beginAt stackMachine w.length g (t+1) (max pk (g+1)) m) = _
    simpa only [Nat.add_assoc] using path
  have start : travelRun builder w t (beginAt builder 0 0 0 1 (fun _ => none)) =
      atCell (.inr true) (w.length+1) g (0+t) pk m := by
    change travelRun builder w t (TapeMachine.initial builder) = _
    rw [initial_run,Nat.zero_add]
    exact boot
  have linked := timed_handoff builder stackMachine w 0 0 0 1 (w.length+1) g pk t (1+v)
    (fun _ => none) m true (Nat.zero_le _) (Nat.le_refl _) start
  simp only [Nat.zero_add] at linked
  rw [full] at linked
  change travelRun stackBuilder w (t+(1+v)) (TapeMachine.initial stackBuilder) =
    atCell (.inr true) 0 (lastGuard w.length g k) (t+(1+v)) z u at linked
  rw [initial_run] at linked
  exact ⟨t+(1+v),z,u,hz,stack,linked⟩

/-- Exact address accounting, counting the initially scanned work cell. -/
theorem stack_peak_sum (d g k : Nat) :
    stackPeak d g k + k = g + k*2^(d+1) + (d+1) := by
  induction d generalizing g k with
  | zero => simp [stackPeak]; omega
  | succ d ih =>
    change stackPeak d (g+k+1) (2*k)+k = _
    have h := ih (g+k+1) (2*k)
    rw [pow_succ (2 : Nat) (d+1)]
    nlinarith only [h]

/-- The whole geometric stack, including the allocator scratch prefix,
fits a double exponential with a linear exponent parameter. -/
theorem layout_space (L : Nat) :
    let K := 2*L+6
    let g := (K+1)+2^K+1
    stackPeak L g (fieldWidth L) ≤ 2^(2^(2*L+8)) := by
  let K := 2*L+6
  let N := (2 : Nat)^K
  let W := (2 : Nat)^N
  let g := (K+1)+N+1
  change stackPeak L g W ≤ 2^(2^(2*L+8))
  have kN : K ≤ N := WitnessProjection.Boundary.Growth.WitnessBits.self_le_pow K
  have nW : N ≤ W := WitnessProjection.Boundary.Growth.WitnessBits.self_le_pow N
  have lN : L+1 ≤ N := (show L+1 ≤ K by dsimp only [K]; omega).trans kN
  have factor : (2 : Nat)^(L+1) ≤ W := WitnessProjection.Boundary.Growth.WitnessBits.pow_mono _ _ lN
  have mul := Nat.mul_le_mul_left W factor
  have guardBound : g ≤ 2*W+2 := by
    change (K+1)+N+1 ≤ 2*W+2
    have kw := kN.trans nW
    omega
  have size : stackPeak L g W ≤ W*W+3*W+2 := by
    calc
      stackPeak L g W ≤ stackPeak L g W + W := Nat.le_add_right _ _
      _ = g + W*2^(L+1) + (L+1) := stack_peak_sum L g W
      _ ≤ (2*W+2) + W*W + W := Nat.add_le_add (Nat.add_le_add guardBound mul) (lN.trans nW)
      _ = W*W+3*W+2 := by ring
  have four : 4 ≤ W := (show 4 ≤ K by dsimp only [K]; omega).trans (kN.trans nW)
  have poly : W*W+3*W+2 ≤ W^4 := by
    let z := W-4
    have e : W=z+4 := by dsimp only [z]; omega
    rw [e]
    ring_nf; omega
  have tower : W^4 = (2 : Nat)^(2^(2*L+8)) := by
    calc
      W^4 = (2 : Nat)^((2^K)*4) := (pow_mul (2 : Nat) (2^K) 4).symm
      _ = 2^(2^(2*L+8)) := congrArg (fun e : Nat => (2 : Nat)^e) (pow_add (2 : Nat) K 2).symm
  exact (size.trans poly).trans (le_of_eq tower)

/-- One stage of the semantic interpretation of the geometric layout.
The parent's parameters fit in a bits. The child searches b bits whenever
b covers those a bits plus the projection multiplier's bit count. -/
theorem range_enough (L a b m : Nat) (params : m+1 ≤ 2^a)
    (width : WitnessProjection.Boundary.Growth.WitnessBits.keyBits L+a ≤ b) :
    WitnessSearch.nextBound (WitnessProjection.Boundary.Growth.WitnessBits.key L) m < 2^b := by
  have h := Nat.mul_le_mul_left (WitnessProjection.Boundary.Growth.WitnessBits.key L) params
  change 2^(WitnessProjection.Boundary.Growth.WitnessBits.keyBits L)*(m+1) ≤
    2^(WitnessProjection.Boundary.Growth.WitnessBits.keyBits L)*2^a at h
  rw [← pow_add] at h
  have bound := h.trans (WitnessProjection.Boundary.Growth.WitnessBits.pow_mono _ _ width)
  have positive : 0 < (2 : Nat)^(WitnessProjection.Boundary.Growth.WitnessBits.keyBits L)*(m+1) :=
    Nat.mul_pos (by positivity) (Nat.zero_lt_succ _)
  change 2^(WitnessProjection.Boundary.Growth.WitnessBits.keyBits L)*(m+1)-1 < 2^b
  exact (Nat.sub_lt positive (by decide : 0 < 1)).trans_le bound

theorem first_width (L : Nat) (nonempty : 1 ≤ L) :
    WitnessProjection.Boundary.Growth.WitnessBits.keyBits L ≤ fieldWidth L := by
  have h := Nat.mul_le_mul_left (WitnessProjection.Boundary.Growth.WitnessBits.keyBits L) nonempty
  rw [Nat.mul_one] at h
  exact h.trans (WitnessProjection.Boundary.Growth.WitnessBits.bit_count L)

theorem child_width (L k : Nat) (wide : WitnessProjection.Boundary.Growth.WitnessBits.keyBits L ≤ k) :
    WitnessProjection.Boundary.Growth.WitnessBits.keyBits L+k ≤ 2*k := by omega

/-- The binder over any sufficiently wide physical field returns the
unbounded quantifier verdict when the called body is correct on that field. -/
theorem stack_binder {n : Nat} (A : Original.Syntax (n+1)) (ρ : Env n)
    (w : TapeMachine.Word) (body : TapeMachine.Program) (want : Bool) (test : Nat → Bool)
    (base : Memory) (L m g a b pos tm pk cap : Nat)
    (len : (Encoding.encodeFormula A).length ≤ L) (arity : n ≤ L) (env : ∀ i, ρ i ≤ m)
    (params : m+1 ≤ 2^a) (width : WitnessProjection.Boundary.Growth.WitnessBits.keyBits L+a ≤ b)
    (truth : ∀ x < 2^b, test x=true ↔ Original.eval A (push x ρ))
    (fit : pos ≤ w.length+1) (space : g+b+2 ≤ cap) (spec : BodySpec body w test base g b pos cap)
    (guardCell : base g=none) (field : SearchCounter.Field base (g+1) (List.replicate b false))
    (room : g+1 ≤ pk) (old : pk ≤ cap) :
    ∃ t high u ans, high ≤ cap ∧ Outside u base g b ∧
      travelRun (binder body want) w t (beginAt (binder body want) pos g tm pk base) =
        atCell (.inr ans) pos g (tm+t) high u ∧
      (ans=true ↔ Original.eval (if want then .ex A else .all A) ρ) := by
  obtain ⟨t,h,u,ans,small,ext,run,verdict⟩ := from_zero body want w test base g b pos tm pk cap
    fit space spec guardCell field room old
  have ranges := WitnessProjection.Boundary.Growth.WitnessBits.body_ranges A ρ m L len arity env
  have bound := range_enough L a b m params width
  refine ⟨t,h,u,ans,small,ext,run,?_⟩
  cases want with
  | true =>
    change ans=true ↔ ∃ x, Original.eval A (push x ρ)
    constructor
    · intro ha
      obtain ⟨x,hx,yes⟩ := verdict.mp ha
      exact ⟨x,(truth x hx).mp yes⟩
    · intro yes
      obtain ⟨x,hx,v⟩ := ranges.1.mp yes
      exact verdict.mpr ⟨x,hx.trans_lt bound,(truth x (hx.trans_lt bound)).mpr v⟩
  | false =>
    change ans=true ↔ ∀ x, Original.eval A (push x ρ)
    constructor
    · intro ha
      apply ranges.2.mpr
      intro x hx
      have lt := hx.trans_lt bound
      apply (truth x lt).mp
      cases e : test x with
      | true => rfl
      | false =>
        have bad := verdict.mpr ⟨x,lt,e⟩
        simp [ha] at bad
    · intro allValues
      cases e : ans with
      | true => rfl
      | false =>
        obtain ⟨x,lt,miss⟩ := verdict.mp e
        have good := (truth x lt).mpr (allValues x)
        simp [good] at miss

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack
