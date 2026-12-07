module

public import PresburgerWitnessBits
public import PresburgerMachineModel

/-! A fixed-width binary counter for the quantified search. The low bit
is the cell after a blank left delimiter. A second blank ends the field. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace YuTong.Presburger.Complexity.SearchCounter

abbrev Memory := Nat → Option Bool
abbrev State := Fin 4
abbrev Config := TapeMachine.Config 4

def number : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * number bs
  | true :: bs => 2 * number bs + 1

def successor : List Bool → List Bool
  | [] => []
  | false :: bs => true :: bs
  | true :: bs => false :: successor bs

def more : List Bool → Bool
  | [] => false
  | false :: _ => true
  | true :: bs => more bs

def trailing : List Bool → Nat
  | true :: bs => trailing bs + 1
  | _ => 0

theorem successor_length (bs : List Bool) : (successor bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [successor,ih]

theorem trailing_le (bs : List Bool) : trailing bs ≤ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [trailing]; omega

theorem number_lt (bs : List Bool) : number bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp only [number,List.length_cons,pow_succ] <;> omega

theorem increment_value (bs : List Bool) :
    (more bs = true → number (successor bs) = number bs+1) ∧
    (more bs = false → number bs+1 = 2^bs.length ∧ number (successor bs) = 0) := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b with
    | false => simp [more,successor,number]
    | true =>
      simp only [more,successor,number,List.length_cons,pow_succ]
      constructor
      · intro h; have z := ih.1 h; omega
      · intro h; obtain ⟨top,zero⟩ := ih.2 h; constructor <;> omega

def digits : Nat → Nat → List Bool
  | 0, _ => []
  | w+1, x => decide (x%2 = 1) :: digits w (x/2)

theorem digits_length (w x : Nat) : (digits w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [digits,ih]

theorem digits_number (w x : Nat) (fit : x < 2^w) : number (digits w x) = x := by
  induction w generalizing x with
  | zero => change 0 = x; simp only [pow_zero] at fit; omega
  | succ w ih =>
    rw [pow_succ] at fit
    have tail := ih (x/2) (by omega)
    by_cases odd : x%2 = 1 <;> simp [digits,odd,number,tail] <;> omega

def Field (m : Memory) : Nat → List Bool → Prop
  | x, [] => m x = none
  | x, b :: bs => m x = some b ∧ Field m (x+1) bs

theorem field_agree (m u : Memory) (bs : List Bool) (x : Nat)
    (agree : ∀ i, x ≤ i → u i = m i) (h : Field m x bs) : Field u x bs := by
  induction bs generalizing x with
  | nil => change u x = none; exact (agree x (by omega)).trans h
  | cons b bs ih =>
    exact ⟨(agree x (by omega)).trans h.1,ih (x+1) (fun i hi => agree i (by omega)) h.2⟩

theorem field_inside (m : Memory) (bs : List Bool) (x i : Nat)
    (h : Field m x bs) (lt : i < bs.length) : m (x+i) ≠ none := by
  induction bs generalizing x i with
  | nil => simp at lt
  | cons b bs ih =>
    cases i with
    | zero => simpa only [Nat.add_zero,h.1] using (show some b ≠ (none : Option Bool) by intro e; cases e)
    | succ i =>
      have z := ih (x+1) i h.2 (by simpa using lt)
      simpa only [Nat.add_assoc,Nat.add_comm 1 i,Nat.succ_eq_add_one] using z

def put (m : Memory) (x : Nat) (v : Option Bool) : Memory :=
  fun i => if i=x then v else m i

theorem put_read (m : Memory) (x : Nat) : put m x (m x) = m := by
  funext i
  by_cases h : i=x <;> simp [put,h]

def back (moreValues : Bool) : State := if moreValues then 2 else 3

def code (q : State) (v : Option Bool) : TapeMachine.Action 4 :=
  if q=0 then .move 1 v .stay .right
  else if q=1 then
    match v with
    | some true => .move 1 (some false) .stay .right
    | some false => .move (back true) (some true) .stay .left
    | none => .move (back false) none .stay .left
  else
    match v with
    | some _ => .move q v .stay .left
    | none => .halt (decide (q=2))

def machine : TapeMachine.Program := ⟨4,0,fun q _ v => code q v⟩

def frame (q : Sum State Bool) (pos x t pk : Nat) (m : Memory) : Config :=
  ⟨q,pos,x,m,t,pk⟩

def run (w : TapeMachine.Word) : Nat → Config → Config
  | 0, c => c
  | k+1, c => run w k (TapeMachine.tick machine w c)

theorem run_add (w : TapeMachine.Word) (a b : Nat) (c : Config) :
    run w (a+b) c = run w b (run w a c) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (TapeMachine.tick machine w c)

theorem move_tick (w : TapeMachine.Word) (m : Memory) (q u : State)
    (pos x y t pk : Nat) (v : Option Bool) (d : TapeMachine.Motion)
    (instruction : code q (m x) = .move u v .stay d) (step : TapeMachine.shift x d = y)
    (fit : pos ≤ w.length+1) :
    TapeMachine.tick machine w (frame (.inl q) pos x t pk m) =
      frame (.inl u) pos y (t+1) (max pk (y+1)) (put m x v) := by
  change TapeMachine.perform w (frame (.inl q) pos x t pk m) (code q (m x)) = _
  rw [instruction]
  change frame (.inl u) (min pos (w.length+1)) (TapeMachine.shift x d) (t+1)
    (max pk (TapeMachine.shift x d+1)) (put m x v) = _
  rw [min_eq_left fit,step]

theorem carry_run (w : TapeMachine.Word) (bs : List Bool) (pos : Nat) (fit : pos ≤ w.length+1) :
    ∀ (g t pk : Nat) (m : Memory), g+2 ≤ pk → Field m (g+1) bs →
    ∃ u : Memory,
      run w (trailing bs+1) (frame (.inl 1) pos (g+1) t pk m) =
        frame (.inl (back (more bs))) pos (g+trailing bs) (t+(trailing bs+1))
          (max pk (g+trailing bs+2)) u ∧
      Field u (g+1) (successor bs) ∧
      ∀ i, i < g+1 ∨ g+1+bs.length ≤ i → u i = m i := by
  induction bs with
  | nil =>
    intro g t pk m room field
    have blank : m (g+1) = none := field
    have h := move_tick w m 1 (back false) pos (g+1) g t pk (m (g+1)) .left
      (by rw [blank]; rfl) (by simp [TapeMachine.shift]) fit
    refine ⟨m,?_,field,fun _ _ => rfl⟩
    change @Eq Config _ _ at h
    simpa [run,trailing,more,put_read,max_eq_left room,max_eq_left (show g+1 ≤ pk by omega)] using h
  | cons b bs ih =>
    intro g t pk m room field
    cases b with
    | false =>
      let u := put m (g+1) (some true)
      have h := move_tick w m 1 (back true) pos (g+1) g t pk (some true) .left
        (by rw [field.1]; rfl) (by simp [TapeMachine.shift]) fit
      refine ⟨u,?_,⟨by simp [u,put],?_⟩,?_⟩
      · change @Eq Config _ _ at h
        simpa [run,trailing,more,u,max_eq_left room,max_eq_left (show g+1 ≤ pk by omega)] using h
      · exact field_agree m u bs (g+1+1) (fun i hi => by simp [u,put,show i ≠ g+1 by omega]) field.2
      · intro i out
        simp only [List.length_cons] at out
        simp [u,put,show i ≠ g+1 by omega]
    | true =>
      let u := put m (g+1) (some false)
      let nextPeak := max pk (g+1+2)
      have h := move_tick w m 1 1 pos (g+1) (g+1+1) t pk (some false) .right
        (by rw [field.1]; rfl) rfl fit
      have next : Field u (g+1+1) bs := field_agree m u bs _ (fun i hi => by
        simp [u,put,show i ≠ g+1 by omega]) field.2
      obtain ⟨v,path,done,ext⟩ := ih (g+1) (t+1) nextPeak u (le_max_right _ _) next
      refine ⟨v,?_,⟨?_,done⟩,?_⟩
      · change run w (trailing bs+1) (TapeMachine.tick machine w (frame (.inl 1) pos (g+1) t pk m)) = _
        rw [h]
        have head : g+1+trailing bs = g+(trailing bs+1) := by omega
        have time : t+1+(trailing bs+1) = t+((trailing bs+1)+1) := by omega
        have peak : max nextPeak (g+1+trailing bs+2) = max pk (g+(trailing bs+1)+2) := by
          dsimp [nextPeak]; omega
        rw [peak,head,time] at path
        exact path
      · rw [ext (g+1) (Or.inl (by omega))]
        simp [u,put]
      · intro i out
        simp only [List.length_cons] at out
        rw [ext i (by omega)]
        simp [u,put,show i ≠ g+1 by omega]

theorem rewind_run (w : TapeMachine.Word) (m : Memory) (ans : Bool) (g pos : Nat)
    (fit : pos ≤ w.length+1) (guardCell : m g = none) (k : Nat) :
    ∀ (t pk : Nat), g+k+1 ≤ pk → (∀ i < k, m (g+i+1) ≠ none) →
    run w (k+1) (frame (.inl (back ans)) pos (g+k) t pk m) =
      frame (.inr ans) pos g (t+(k+1)) pk m := by
  induction k with
  | zero =>
    intro t pk _ _
    change TapeMachine.perform w (frame (.inl (back ans)) pos g t pk m) (code (back ans) (m g)) = _
    rw [guardCell]
    cases ans <;> rfl
  | succ k ih =>
    intro t pk room live
    have cell := live k (by omega)
    have action : code (back ans) (m (g+k+1)) =
        .move (back ans) (m (g+k+1)) .stay .left := by
      cases h : m (g+k+1) with
      | none => exact False.elim (cell h)
      | some b => cases ans <;> rfl
    have step := move_tick w m _ _ pos (g+k+1) (g+k) t pk _ .left action
      (by simp [TapeMachine.shift]) fit
    have bound : g+k+1 ≤ pk := by omega
    rw [put_read,max_eq_left bound] at step
    have tail := ih (t+1) pk bound (fun i hi => live i (by omega))
    have head : g+(k+1) = g+k+1 := by omega
    change run w (k+1) (TapeMachine.tick machine w (frame (.inl (back ans)) pos (g+(k+1)) t pk m)) = _
    rw [head,step]
    have time : t+1+(k+1) = t+((k+1)+1) := by omega
    rw [time] at tail
    exact tail

/-- Both tape regions outside the digit field, including both delimiters,
are preserved. The bool verdict tells the caller whether to try another value. -/
theorem counter_cycle (w : TapeMachine.Word) (bs : List Bool) (m : Memory) (g pos t pk : Nat)
    (fit : pos ≤ w.length+1) (leftCell : m g = none) (field : Field m (g+1) bs) :
    ∃ u : Memory,
      run w (2*trailing bs+3) (frame (.inl machine.start) pos g t pk m) =
        frame (.inr (more bs)) pos g (t+(2*trailing bs+3)) (max pk (g+trailing bs+2)) u ∧
      Field u (g+1) (successor bs) ∧
      ∀ i, i < g+1 ∨ g+1+bs.length ≤ i → u i = m i := by
  let k := trailing bs
  let pk' := max pk (g+2)
  let high := max pk (g+k+2)
  have start := move_tick w m 0 1 pos g (g+1) t pk (m g) .right rfl rfl fit
  rw [put_read] at start
  obtain ⟨u,carry,done,ext⟩ := carry_run w bs pos fit g (t+1) pk' m (le_max_right _ _) field
  have highEq : max pk' (g+k+2) = high := by dsimp [pk',high]; omega
  change run w (k+1) (frame (.inl 1) pos (g+1) (t+1) pk' m) =
    frame (.inl (back (more bs))) pos (g+k) (t+1+(k+1)) (max pk' (g+k+2)) u at carry
  rw [highEq] at carry
  have leftNew : u g = none := (ext g (Or.inl (by omega))).trans leftCell
  have enough : g+k+1 ≤ high := by dsimp [high]; omega
  have live (i : Nat) (hi : i < k) : u (g+i+1) ≠ none := by
    have lt : i < (successor bs).length := by
      rw [successor_length]
      exact hi.trans_le (trailing_le bs)
    have cell := field_inside u (successor bs) (g+1) i done lt
    simpa only [show g+1+i = g+i+1 by omega] using cell
  have last := rewind_run w u (more bs) g pos fit leftNew k (t+1+(k+1)) high enough live
  refine ⟨u,?_,done,ext⟩
  have count : 2*k+3 = ((k+1)+(k+1))+1 := by omega
  change run w (2*k+3) (frame (.inl 0) pos g t pk m) =
    frame (.inr (more bs)) pos g (t+(2*k+3)) high u
  rw [count]
  change run w ((k+1)+(k+1)) (TapeMachine.tick machine w (frame (.inl 0) pos g t pk m)) = _
  rw [start,run_add w (k+1) (k+1),carry]
  have tm : t+1+(k+1)+(k+1) = t+(((k+1)+(k+1))+1) := by omega
  rw [tm] at last
  exact last

theorem counter_space (bs : List Bool) (g pk : Nat) :
    max pk (g+trailing bs+2) ≤ max pk (g+bs.length+2) := by
  have h := trailing_le bs
  omega


theorem more_iff (bs : List Bool) : more bs = true ↔ number bs+1 < 2^bs.length := by
  constructor
  · intro h
    have fit := number_lt (successor bs)
    rwa [successor_length,(increment_value bs).1 h] at fit
  · intro h
    cases yes : more bs with
    | true => rfl
    | false =>
      have top := ((increment_value bs).2 yes).1
      omega

def depthWidth (L d : Nat) := WitnessProjection.Boundary.Growth.WitnessBits.keyBits L*d

def ceiling (L d : Nat) := 2^(depthWidth L d)-1

theorem initial_ceiling (L : Nat) : ceiling L 0 = 0 := by simp [ceiling,depthWidth]

theorem next_ceiling (L d : Nat) :
    WitnessSearch.nextBound (WitnessProjection.Boundary.Growth.WitnessBits.key L) (ceiling L d) = ceiling L (d+1) := by
  have pos : 0 < (2 : Nat)^(depthWidth L d) := by positivity
  have restore : ceiling L d + 1 = 2^(depthWidth L d) := by unfold ceiling; omega
  unfold WitnessSearch.nextBound
  rw [restore]
  change 2^(WitnessProjection.Boundary.Growth.WitnessBits.keyBits L)*2^(depthWidth L d)-1 = 2^(WitnessProjection.Boundary.Growth.WitnessBits.keyBits L*(d+1))-1
  rw [← pow_add,show WitnessProjection.Boundary.Growth.WitnessBits.keyBits L*(d+1) = WitnessProjection.Boundary.Growth.WitnessBits.keyBits L + depthWidth L d by unfold depthWidth; ring]

theorem verdict_at_depth (L d x : Nat) (fit : x ≤ ceiling L d) :
    more (digits (depthWidth L d) x) = true ↔ x < ceiling L d := by
  have pos : 0 < (2 : Nat)^(depthWidth L d) := by positivity
  unfold ceiling at fit ⊢
  rw [more_iff,digits_length,digits_number _ _ (by omega : x < 2^(depthWidth L d))]
  omega

theorem search_digits (A : Original.Syntax 0) (L x : Nat) (len : (Encoding.encodeFormula A).length = L)
    (candidate : x ≤ WitnessSearch.largest (WitnessProjection.Boundary.Growth.WitnessBits.key L) A 0) :
    let width := WitnessProjection.Boundary.Growth.WitnessBits.keyBits L * L
    (digits width x).length = width ∧ number (digits width x) = x ∧ width ≤ 2^(2^(2*L+6)) := by
  have limit := WitnessSearch.candidate_bits A (WitnessProjection.Boundary.Growth.WitnessBits.key L) 0 0 (WitnessProjection.Boundary.Growth.WitnessBits.keyBits L)
    (by unfold WitnessProjection.Boundary.Growth.WitnessBits.key; positivity) (by decide) (Nat.le_refl _)
  rw [len,Nat.zero_add] at limit
  exact ⟨digits_length _ _,digits_number _ _ (candidate.trans_lt limit),WitnessProjection.Boundary.Growth.WitnessBits.bit_count L⟩

end YuTong.Presburger.Complexity.SearchCounter
