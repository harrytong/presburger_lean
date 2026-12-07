module

public import PresburgerSearchCounter

/-! Expand a binary countdown to a zero-filled field on the same work tape.
The countdown is implemented by incrementing a reverse-order clock to overflow.
The shared blank separates its least significant bit from the growing output. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.SearchCounter.FieldInit

abbrev Q := Fin 17

def scan (again : Bool) : Q := if again then 2 else 3
def seek (again : Bool) : Q := if again then 4 else 5
def home (again : Bool) : Q := if again then 6 else 7

def table (q : Q) (v : Option Bool) : TapeMachine.Action 17 :=
  if q=0 then .move 1 v .stay .left
  else if q=1 then
    match v with
    | some true => .move 1 (some false) .stay .left
    | some false => .move (scan true) (some true) .stay .right
    | none => .move (scan false) none .stay .right
  else if q=2 ∨ q=3 then
    .move (if v.isSome then q else seek (decide (q=2))) v .stay .right
  else if q=4 ∨ q=5 then
    if v.isSome then .move q v .stay .right
    else .move (home (decide (q=4))) (some false) .stay .left
  else if v.isSome then .move q v .stay .left
  else if q=6 then .move 0 none .stay .stay else .halt true

def transition (q : Q) (symbol : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 17 :=
  if q.val<8 then table q v
  else if q=8 then .move 9 v .right .right
  else if h : q.val<15 then .move ⟨q.val+1,by omega⟩ (some false) .stay .right
  else if q=15 then
    match symbol with
    | .token _ => .move 16 (some false) .stay .right
    | _ => .move 0 v .stay .stay
  else .move 15 (some false) .right .right

def allocator : TapeMachine.Program := ⟨17,8,transition⟩

structure Site where
  ctrl : Sum Q Bool
  addr : Nat
  mem : Memory

def actual (a : Site) (pos tm pk : Nat) : TapeMachine.Config 17 :=
  ⟨a.ctrl,pos,a.addr,a.mem,tm,pk⟩

def steps (w : TapeMachine.Word) : Nat → TapeMachine.Config 17 → TapeMachine.Config 17
  | 0,c => c
  | n+1,c => steps w n (TapeMachine.tick allocator w c)

theorem steps_add (w : TapeMachine.Word) (a b : Nat) (c : TapeMachine.Config 17) :
    steps w (a+b) c = steps w b (steps w a c) := by
  induction a generalizing c with
  | zero => simp [steps]
  | succ a ih => rw [Nat.succ_add]; exact ih _

/-- Uniformity in the incoming peak allows paths to be joined with no space
reservation on the actual tape. Each path counts its actual elapsed ticks. -/
def Path (w : TapeMachine.Word) (pos cap : Nat) (a b : Site) : Prop :=
  ∀ tm pk, pk ≤ cap → ∃ ticks peak, peak ≤ cap ∧
    steps w ticks (actual a pos tm pk) = actual b pos (tm+ticks) peak

theorem join {w : TapeMachine.Word} {pos cap : Nat} {a b c : Site}
    (first : Path w pos cap a b) (second : Path w pos cap b c) : Path w pos cap a c := by
  intro tm pk hp
  obtain ⟨i,k,hk,p⟩ := first tm pk hp
  obtain ⟨j,z,hz,q⟩ := second (tm+i) k hk
  exact ⟨i+j,z,hz,by rw [steps_add,p,q,Nat.add_assoc]⟩

theorem write_step {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (m : Memory) (q r : Q) (x y : Nat) (v : Option Bool) (d : TapeMachine.Motion)
    (op : transition q (TapeMachine.scanInput w pos) (m x) = .move r v .stay d) (shift : TapeMachine.shift x d = y)
    (room : y+1 ≤ cap) :
    Path w pos cap ⟨.inl q,x,m⟩ ⟨.inl r,y,put m x v⟩ := by
  intro tm pk hp
  refine ⟨1,max pk (y+1),max_le hp room,?_⟩
  change TapeMachine.perform w (actual ⟨.inl q,x,m⟩ pos tm pk) (transition q (TapeMachine.scanInput w pos) (m x)) = _
  rw [op]
  change actual ⟨.inl r,TapeMachine.shift x d,put m x v⟩ (min pos (w.length+1))
    (tm+1) (max pk (TapeMachine.shift x d+1)) = _
  rw [min_eq_left fit,shift]

theorem walk_step {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (m : Memory) (q r : Q) (x y : Nat) (d : TapeMachine.Motion)
    (op : transition q (TapeMachine.scanInput w pos) (m x) = .move r (m x) .stay d) (shift : TapeMachine.shift x d = y)
    (room : y+1 ≤ cap) : Path w pos cap ⟨.inl q,x,m⟩ ⟨.inl r,y,m⟩ := by
  simpa only [put_read] using write_step (cap:=cap) fit m q r x y (m x) d op shift room

def Clock (m : Memory) (g : Nat) : List Bool → Prop
  | [] => m g = none
  | b :: bs => m (g+bs.length+1) = some b ∧ Clock m g bs

theorem clock_agree (m u : Memory) (g : Nat) (bs : List Bool) (h : Clock m g bs)
    (eqn : ∀ i, g ≤ i → i ≤ g+bs.length → u i=m i) : Clock u g bs := by
  induction bs with
  | nil => exact (eqn g (by omega) (by simp)).trans h
  | cons b bs ih =>
    have endEq := eqn (g+bs.length+1) (by omega) (by simp)
    exact ⟨endEq.trans h.1,ih h.2 (fun i lo hi => eqn i lo (by simp; omega))⟩

theorem carry {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1) (g : Nat)
    (bs : List Bool) : ∀ m : Memory, Clock m g bs → g+bs.length+2 ≤ cap →
    ∃ u : Memory, Path w pos cap ⟨.inl 1,g+bs.length,m⟩
      ⟨.inl (scan (more bs)),g+bs.length+1,u⟩ ∧ Clock u g (successor bs) ∧
      ∀ i, i ≤ g ∨ g+bs.length < i → u i=m i := by
  induction bs with
  | nil =>
    intro m h room
    have blank : m g=none := h
    refine ⟨m,?_,h,fun _ _ => rfl⟩
    exact walk_step (cap:=cap) fit m 1 (scan false) g (g+1) .right (by rw [blank]; rfl) rfl room
  | cons b bs ih =>
    intro m h room
    let x := g+bs.length+1
    have atBit : m x=some b := h.1
    have size : g+(b::bs).length = x := by simp only [x,List.length_cons]; omega
    have inside : x+2 ≤ cap := by rw [size] at room; omega
    cases b with
    | false =>
      let u := put m x (some true)
      refine ⟨u,?_,⟨by simp [u,put,x],?_⟩,?_⟩
      · rw [size]
        exact write_step (cap:=cap) fit m 1 (scan true) x (x+1) (some true) .right (by rw [atBit]; rfl) rfl inside
      · exact clock_agree m u g bs h.2 (fun i _ hi => by simp [u,put,show i ≠ x by dsimp [x]; omega])
      · intro i out
        rw [size] at out
        simp [u,put,show i ≠ x by dsimp [x] at *; omega]
    | true =>
      let u := put m x (some false)
      have first := write_step (cap:=cap) fit m 1 1 x (g+bs.length) (some false) .left
        (by rw [atBit]; rfl) (by simp [x,TapeMachine.shift]) (by dsimp [x] at inside; omega)
      have tail := clock_agree m u g bs h.2 (fun i _ hi => by simp [u,put,show i ≠ x by dsimp [x]; omega])
      obtain ⟨v,body,clock,ext⟩ := ih u tail (by dsimp [x] at inside; omega)
      have saved : v x=some false := (ext x (Or.inr (by dsimp [x]; omega))).trans (by simp [u,put])
      have last := walk_step (cap:=cap) fit v (scan (more bs)) (scan (more bs)) x (x+1) .right
        (by rw [saved]; cases more bs <;> rfl) rfl inside
      refine ⟨v,?_,⟨?_,clock⟩,?_⟩
      · rw [size]
        exact join first (join body last)
      · simpa only [successor_length] using saved
      · intro i out
        rw [size] at out
        rw [ext i (by dsimp [x] at out; omega)]
        simp [u,put,show i ≠ x by dsimp [x] at *; omega]

/-- The output is scanned from the left and the new digit is written at its
right edge. The head then returns to the shared delimiter. -/
theorem append_digit {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (a : Bool) (m : Memory) (n : Nat) : ∀ s : Nat,
    (∀ i < n, m (s+i+1)=some false) → m (s+n+1)=none → s+n+2 ≤ cap →
    Path w pos cap ⟨.inl (seek a),s+1,m⟩
      ⟨.inl (home a),s,put m (s+n+1) (some false)⟩ := by
  induction n with
  | zero =>
    intro s _ blank room
    exact write_step (cap:=cap) fit m (seek a) (home a) (s+1) s (some false) .left
      (by simp only [Nat.add_zero] at blank; rw [blank]; cases a <;> rfl)
      (by simp [TapeMachine.shift]) (by omega)
  | succ n ih =>
    intro s filled blank room
    have low : m (s+1)=some false := filled 0 (by omega)
    have edge : (s+1)+n+1 = s+(n+1)+1 := by omega
    have first := walk_step (cap:=cap) fit m (seek a) (seek a) (s+1) (s+1+1) .right
      (by rw [low]; cases a <;> rfl) rfl (by omega)
    have inner := ih (s+1) (fun i hi => by
      have hit := filled (i+1) (by omega)
      simpa only [show s+1+i+1 = s+(i+1)+1 by omega] using hit)
      (by rw [edge]; exact blank) (by omega)
    rw [edge] at inner
    let u := put m (s+(n+1)+1) (some false)
    have low' : u (s+1)=some false := by simp [u,put,low]
    have last := walk_step (cap:=cap) fit u (home a) (home a) (s+1) s .left
      (by rw [low']; cases a <;> rfl) (by simp [TapeMachine.shift]) (by omega)
    exact join first (join inner last)

def Slots (m : Memory) (s n total : Nat) : Prop :=
  ∀ i ≤ total, m (s+i+1) = if i<n then some false else none

theorem slots_field (m : Memory) (s n : Nat) (h : Slots m s n n) :
    Field m (s+1) (List.replicate n false) := by
  induction n generalizing s with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    rw [List.replicate_succ]
    refine ⟨by simpa using h 0 (by omega),ih (s+1) ?_⟩
    intro i hi
    have hit := h (i+1) (by omega)
    simpa only [show s+1+i+1 = s+(i+1)+1 by omega,show i+1<n+1 ↔ i<n by omega] using hit

def exitCtrl (again : Bool) : Sum Q Bool := if again then .inl 0 else .inr true

theorem exit_step {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (m : Memory) (s : Nat) (blank : m s=none) (again : Bool) (room : s+1 ≤ cap) :
    Path w pos cap ⟨.inl (home again),s,m⟩ ⟨exitCtrl again,s,m⟩ := by
  cases again with
  | true => exact walk_step (cap:=cap) fit m (home true) 0 s s .stay (by rw [blank]; rfl) rfl room
  | false =>
    intro tm pk hpk
    refine ⟨1,pk,hpk,?_⟩
    change TapeMachine.perform w (actual ⟨.inl (home false),s,m⟩ pos tm pk) (transition (home false) (TapeMachine.scanInput w pos) (m s)) = _
    rw [blank]; rfl

theorem one_pass {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (m : Memory) (g s n total : Nat) (bs : List Bool)
    (edge : g+bs.length+1=s) (clock : Clock m g bs) (blank : m s=none)
    (slots : Slots m s n total) (lt : n<total) (room : s+total+1 ≤ cap) :
    ∃ u : Memory, Path w pos cap ⟨.inl 0,s,m⟩ ⟨exitCtrl (more bs),s,u⟩ ∧
      Clock u g (successor bs) ∧ u s=none ∧ Slots u s (n+1) total ∧
      ∀ i, i ≤ g ∨ s+total < i → u i=m i := by
  have first := walk_step (cap:=cap) fit m 0 1 s (g+bs.length) .left rfl
    (by simp [TapeMachine.shift]; omega) (by omega)
  obtain ⟨v,body,clock',ext⟩ := carry (cap:=cap) fit g bs m clock (by omega)
  rw [edge] at body
  have sep : v s=none := (ext s (by omega)).trans blank
  have old : Slots v s n total := by
    intro i hi
    rw [ext (s+i+1) (by omega),slots i hi]
  have cross := walk_step (cap:=cap) fit v (scan (more bs)) (seek (more bs)) s (s+1) .right
    (by rw [sep]; cases more bs <;> rfl) rfl (by omega)
  have fill := append_digit (cap:=cap) fit (more bs) v n s
    (fun i hi => by simpa [hi] using old i (by omega))
    (by simpa using old n (by omega)) (by omega)
  let u := put v (s+n+1) (some false)
  have blank' : u s=none := by simp [u,put,show s ≠ s+n+1 by omega,sep]
  have finish := exit_step (cap:=cap) fit u s blank' (more bs) (by omega)
  refine ⟨u,join first (join body (join cross (join fill finish))),?_,blank',?_,?_⟩
  · exact clock_agree v u g (successor bs) clock' (fun i _ hi => by
      rw [successor_length] at hi
      simp [u,put,show i ≠ s+n+1 by omega])
  · intro i hi
    by_cases eqn : i=n
    · subst i; simp [u,put]
    · have ne : s+i+1 ≠ s+n+1 := by omega
      have cond : i<n+1 ↔ i<n := by omega
      simp only [u,put,ite_eq_right ne,old i hi,cond]
  · intro i outside
    have ne : i ≠ s+n+1 := by omega
    simp only [u,put,ite_eq_right ne]
    exact ext i (by omega)

theorem zero_list (bs : List Bool) (z : number bs=0) : bs=List.replicate bs.length false := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | true => simp [number] at z
    | false =>
      have tail : number bs=0 := by change 2*number bs=0 at z; omega
      simp only [List.length_cons,List.replicate_succ]
      exact congrArg (List.cons false) (ih tail)

theorem zeros_value (n : Nat) : number (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,number,ih]

/-- The fuel is used in the proof only. The finite table detects completion
by overflow. The output may start with a nonempty zero prefix. -/
theorem finish_field {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (g s total k : Nat) (room : s+total+1 ≤ cap) :
    ∀ (bs : List Bool) (n : Nat) (m : Memory),
      g+bs.length+1=s → number bs+(k+1)=2^bs.length → n+(k+1)=total →
      Clock m g bs → m s=none → Slots m s n total →
      ∃ u : Memory, Path w pos cap ⟨.inl 0,s,m⟩ ⟨.inr true,s,u⟩ ∧
        Clock u g (List.replicate bs.length false) ∧ u s=none ∧ Slots u s total total ∧
        ∀ i, i ≤ g ∨ s+total < i → u i=m i := by
  induction k with
  | zero =>
    intro bs n m edge last count cl sep slots
    obtain ⟨u,path,clock,blank,full,ext⟩ := one_pass (cap:=cap) fit m g s n total bs edge cl sep slots (by omega) room
    have done : more bs=false := by
      cases h : more bs with
      | false => rfl
      | true => have hlt := (more_iff bs).mp h; omega
    have z := ((increment_value bs).2 done).2
    have reset := zero_list (successor bs) z
    rw [successor_length] at reset
    rw [reset] at clock
    have eqn : n+1=total := by omega
    rw [eqn] at full
    rw [done] at path
    exact ⟨u,path,clock,blank,full,ext⟩
  | succ k ih =>
    intro bs n m edge last count cl sep slots
    obtain ⟨v,path,clock,blank,full,ext⟩ := one_pass (cap:=cap) fit m g s n total bs edge cl sep slots (by omega) room
    have more' := (more_iff bs).mpr (by omega : number bs+1 < 2^bs.length)
    have number' := (increment_value bs).1 more'
    rw [more'] at path
    obtain ⟨u,later,reset,blank',full',ext'⟩ := ih (successor bs) (n+1) v
      (by simpa only [successor_length] using edge)
      (by rw [successor_length,number']; omega) (by omega) clock blank full
    rw [successor_length] at reset
    exact ⟨u,join path later,reset,blank',full',fun i hi => (ext' i hi).trans (ext i hi)⟩

/-- A supplied zero clock of K cells produces a 2^K-bit counter on the right.
No machine state or transition depends on K. The caller may keep arbitrary
data beyond the reserved interval. Both heads are at their handoff positions. -/
theorem allocate (w : TapeMachine.Word) (K g pos tm pk : Nat) (m : Memory)
    (fit : pos ≤ w.length+1) (clock : Clock m g (List.replicate K false))
    (blank : m (g+K+1)=none)
    (free : ∀ i ≤ 2^K, m (g+K+1+i+1)=none) :
    let s := g+K+1
    ∃ ticks peak u, peak ≤ max pk (s+2^K+1) ∧
      steps w ticks (actual ⟨.inl 0,s,m⟩ pos tm pk) =
        actual ⟨.inr true,s,u⟩ pos (tm+ticks) peak ∧
      Clock u g (List.replicate K false) ∧ u s=none ∧
      Field u (s+1) (List.replicate (2^K) false) ∧
      ∀ i, i ≤ g ∨ s+2^K < i → u i=m i := by
  let s := g+K+1
  let total := 2^K
  have positive : 0<total := by dsimp [total]; positivity
  have slots : Slots m s 0 total := by intro i hi; simpa using free i hi
  have init := finish_field (w:=w) (cap:=max pk (s+total+1)) fit g s total (total-1)
    (le_max_right _ _) (List.replicate K false) 0 m
    (by simp [s]) (by rw [zeros_value,List.length_replicate]; change 0+(total-1+1)=total; omega)
    (by omega) clock blank slots
  obtain ⟨u,path,reset,leftCell,full,ext⟩ := init
  rw [List.length_replicate] at reset
  obtain ⟨k,peak,hp,res⟩ := path tm pk (le_max_left _ _)
  exact ⟨k,peak,u,hp,res,reset,leftCell,slots_field u s total full,ext⟩

/-- Canonical memory while the bootstrap writes the clock. -/
def stripe (h : Nat) : Memory := fun i => if 0 < i ∧ i ≤ h then some false else none

theorem stripe_extend (h : Nat) : put (stripe h) (h+1) (some false)=stripe (h+1) := by
  funext i
  by_cases e : i=h+1
  · subst i; simp [put,stripe]
  · have c : (0 < i ∧ i ≤ h+1) ↔ (0 < i ∧ i ≤ h) := by omega
    simp only [put,ite_eq_right e,stripe,c]

theorem stripe_clock (h n : Nat) (le : n≤h) : Clock (stripe h) 0 (List.replicate n false) := by
  induction n with
  | zero =>
    change stripe h 0 = none
    exact ite_eq_right (by omega : ¬ (0 < (0 : Nat) ∧ 0 ≤ h))
  | succ n ih =>
    rw [List.replicate_succ]
    constructor
    · simp only [List.length_replicate,Nat.zero_add]
      exact ite_eq_left ⟨Nat.zero_lt_succ n,le⟩
    · exact ih (by omega)

def seedFrame (q : Q) (pos h : Nat) : TapeMachine.Config 17 :=
  actual ⟨.inl q,h+1,stripe h⟩ pos (h+1) (h+2)

theorem seed_digit (w : TapeMachine.Word) (q r : Q) (pos next h : Nat) (di : TapeMachine.Motion)
    (op : transition q (TapeMachine.scanInput w pos) ((stripe h) (h+1)) =
      .move r (some false) di .right)
    (input : TapeMachine.shift pos di=next) (fit : next≤w.length+1) :
    TapeMachine.tick allocator w (seedFrame q pos h)=seedFrame r next (h+1) := by
  change TapeMachine.perform w (seedFrame q pos h)
    (transition q (TapeMachine.scanInput w pos) ((stripe h) (h+1))) = _
  rw [op]
  change actual ⟨.inl r,h+1+1,put (stripe h) (h+1) (some false)⟩
    (min (TapeMachine.shift pos di) (w.length+1)) (h+1+1) (max (h+2) (h+1+1+1)) = _
  rw [input,min_eq_left fit,stripe_extend,max_eq_right (by omega : h+2≤h+1+1+1)]; rfl

theorem start_seed (w : TapeMachine.Word) :
    steps w 7 (TapeMachine.initial allocator) = seedFrame 15 1 6 := by
  have fit : 1≤w.length+1 := by omega
  have first : TapeMachine.tick allocator w (TapeMachine.initial allocator) = seedFrame 9 1 0 := by
    have empty : stripe 0 = fun _ => none := by
      funext i
      have outside : ¬ (0 < i ∧ i ≤ 0) := fun h => (Nat.not_le_of_lt h.1) h.2
      exact ite_eq_right outside
    change actual ⟨.inl 9,1,put (fun _ => none) 0 none⟩ (min 1 (w.length+1)) 1 2 =
      actual ⟨.inl 9,1,stripe 0⟩ 1 1 2
    have unchanged : put (fun _ => none) 0 none = ((fun _ => none) : Memory) :=
      put_read (fun _ => none) 0
    simp only [min_eq_left fit,empty,unchanged]
  have tick (q r : Q) (h : Nat)
      (op : transition q (TapeMachine.scanInput w 1) ((stripe h) (h+1)) =
        .move r (some false) .stay .right) :=
    seed_digit w q r 1 1 h .stay op rfl fit
  simp only [steps,first,tick 9 10 0 rfl,tick 10 11 1 rfl,tick 11 12 2 rfl,
    tick 12 13 3 rfl,tick 13 14 4 rfl,tick 14 15 5 rfl]

theorem token_prefix (w : TapeMachine.Word) (n : Nat) (le : n≤w.length) :
    steps w (2*n) (seedFrame 15 1 6) = seedFrame 15 (n+1) (2*n+6) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt : n<w.length := by omega
    have scanned : TapeMachine.scanInput w (n+1) = .token w[n] := by
      simp [TapeMachine.scanInput,List.getElem?_eq_getElem lt]
    let h := 2*n+6
    have fst := seed_digit w 15 16 (n+1) (n+1) h .stay
      (by rw [scanned]; rfl) rfl (by omega)
    have snd := seed_digit w 16 15 (n+1) (n+1+1) (h+1) .right rfl rfl (by omega)
    rw [show 2*(n+1)=2*n+2 by omega,steps_add,ih (by omega)]
    change TapeMachine.tick allocator w (TapeMachine.tick allocator w (seedFrame 15 (n+1) h)) = _
    exact (congrArg (TapeMachine.tick allocator w) fst).trans snd

theorem seed_complete (w : TapeMachine.Word) :
    let K := 2*w.length+6
    steps w ((7+2*w.length)+1) (TapeMachine.initial allocator) =
      actual ⟨.inl 0,K+1,stripe K⟩ (w.length+1) (K+2) (K+2) := by
  let K := 2*w.length+6
  have symbol : TapeMachine.scanInput w (w.length+1)=.rightEnd := by simp [TapeMachine.scanInput]
  have seedRun : steps w (7+2*w.length) (TapeMachine.initial allocator) =
      seedFrame 15 (w.length+1) K := by
    calc
      _ = steps w (2*w.length) (steps w 7 (TapeMachine.initial allocator)) :=
        steps_add w 7 (2*w.length) _
      _ = steps w (2*w.length) (seedFrame 15 1 6) :=
        congrArg (steps w (2*w.length)) (start_seed w)
      _ = _ := token_prefix w w.length (Nat.le_refl _)
  refine ((steps_add w (7+2*w.length) 1 (TapeMachine.initial allocator)).trans
    (congrArg (steps w 1) seedRun)).trans ?_
  change TapeMachine.perform w (seedFrame 15 (w.length+1) K)
      (transition 15 (TapeMachine.scanInput w (w.length+1)) ((stripe K) (K+1))) = _
  rw [symbol]
  change actual ⟨.inl 0,K+1,put (stripe K) (K+1) ((stripe K) (K+1))⟩
    (min (w.length+1) (w.length+1)) (K+1+1) (max (K+2) (K+1+1)) = _
  rw [put_read,min_self,max_self]

theorem steps_initial (w : TapeMachine.Word) (n : Nat) :
    steps w n (TapeMachine.initial allocator) = TapeMachine.after allocator w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (steps_add w n 1 (TapeMachine.initial allocator)).trans
      (congrArg (TapeMachine.tick allocator w) ih)

/-- The physical input length determines the field width; initialization
begins with the model's standard completely blank work tape. -/
theorem from_blank (w : TapeMachine.Word) :
    let K := 2*w.length+6
    let s := K+1
    ∃ ticks peak u, peak ≤ s+2^K+1 ∧
      TapeMachine.after allocator w ticks = actual ⟨.inr true,s,u⟩ (w.length+1) ticks peak ∧
      Clock u 0 (List.replicate K false) ∧ u s=none ∧
      Field u (s+1) (List.replicate (2^K) false) ∧
      (∀ i, s + 2^K < i → u i=none) := by
  let K := 2*w.length+6
  let s := K+1
  let t := (7+2*w.length)+1
  have pre : steps w t (TapeMachine.initial allocator) =
      actual ⟨.inl 0,s,stripe K⟩ (w.length+1) t (K+2) := by
    have time : t=K+2 := by dsimp [t,K]; omega
    calc
      _ = actual ⟨.inl 0,s,stripe K⟩ (w.length+1) (K+2) (K+2) := seed_complete w
      _ = _ := by rw [time]
  have leftCell : stripe K s=none := by simp [s,stripe]
  have free : ∀ i ≤ 2^K, stripe K (s+i+1)=none := by
    intro i _; simp [stripe,s,show ¬ (K+1+i+1 ≤ K) by omega]
  obtain ⟨j,pk,u,bound,exec,clk,sep,field,ext⟩ := allocate w K 0 (w.length+1) t (K+2)
    (stripe K) (Nat.le_refl _) (stripe_clock K K (Nat.le_refl _)) (by simpa using leftCell)
    (by simpa using free)
  simp only [Nat.zero_add] at bound exec sep field ext
  change pk ≤ max (K+2) (s+2^K+1) at bound
  have enough : K+2 ≤ s+2^K+1 :=
    Nat.succ_le_succ (Nat.le_add_right s (2^K))
  rw [max_eq_right enough] at bound
  refine ⟨t+j,pk,u,bound,?_,clk,sep,field,?_⟩
  · refine (steps_initial w (t+j)).symm.trans ?_
    exact (steps_add w t j (TapeMachine.initial allocator)).trans
      ((congrArg (steps w j) pre).trans exec)
  · intro i hi
    change s + 2^K < i at hi
    have past : K < i := lt_of_le_of_lt
      ((Nat.le_succ K).trans (Nat.le_add_right s (2^K))) hi
    have outside : ¬ (0 < i ∧ i ≤ K) := fun h => (Nat.not_le_of_lt past) h.2
    exact (ext i (Or.inr hi)).trans (ite_eq_right outside)

/-- Direct interface test between the two physical programs. The second run
starts from the actual returned memory and the same heads, clock and peak. -/
theorem first_candidate (w : TapeMachine.Word) :
    let K := 2*w.length+6
    let s := K+1
    ∃ ticks peak u v,
      TapeMachine.after allocator w ticks = actual ⟨.inr true,s,u⟩ (w.length+1) ticks peak ∧
      run w 3 (frame (.inl machine.start) (w.length+1) s ticks peak u) =
        frame (.inr true) (w.length+1) s (ticks+3) (max peak (s+2)) v ∧
      Field v (s+1) (true :: List.replicate (2^K-1) false) ∧
      max peak (s+2) ≤ s+2^K+1 := by
  let K := 2*w.length+6
  let s := K+1
  obtain ⟨ticks,pk,u,bound,boot,_,sep,field,_⟩ := from_blank w
  have positive : 0 < (2 : Nat)^K := by positivity
  have headField : Field u (s+1) (false :: List.replicate (2^K-1) false) := by
    change Field u (s+1) (List.replicate (2^K) false) at field
    have split : List.replicate (2^K) false = false :: List.replicate (2^K-1) false := by
      calc
        _ = List.replicate ((2^K-1)+1) false := congrArg (fun n => List.replicate n false) (by omega : (2 : Nat)^K = (2^K-1)+1)
        _ = _ := by rw [List.replicate_succ]
    rw [split] at field
    exact field
  obtain ⟨v,step,out,_⟩ := counter_cycle w (false :: List.replicate (2^K-1) false) u s
    (w.length+1) ticks pk (Nat.le_refl _) sep headField
  change pk ≤ s+2^K+1 at bound
  have room : s+2 ≤ s+2^K+1 :=
    Nat.succ_le_succ (Nat.add_le_add_left (show 1 ≤ (2 : Nat)^K from positive) s)
  exact ⟨ticks,pk,u,v,boot,step,out,max_le bound room⟩

end YuTong.Presburger.Complexity.SearchCounter.FieldInit
