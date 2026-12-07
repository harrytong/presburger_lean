module

public import PresburgerMarkerMove

/-! Write interleaved payload cells directly from blank tape. Slot zero is
the input marker. The final two transitions paint the work marker and halt. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedWriter

def spread (m : Memory) : Memory := fun i =>
  if i%2=0 then (if i=0 then some false else none) else m (i/2)

theorem odd_read (m : Memory) (x : Nat) : spread m (2*x+1) = m x := by
  simp only [spread,ite_eq_right (show ¬ (2*x+1)%2=0 by omega),show (2*x+1)/2=x by omega]

theorem odd_write (m : Memory) (x : Nat) (v : Option Bool) :
    store (spread m) (2*x+1) v = spread (store m x v) := by
  funext i
  by_cases he : i%2=0
  · simp only [store,spread,ite_eq_left he,ite_eq_right (show i≠2*x+1 by omega)]
  · have h : i=2*x+1 ↔ i/2=x := by omega
    simp only [store,spread,ite_eq_right he,h]

theorem blank_start :
    store (fun _ => none) 0 (some false) = spread (fun _ => none) := by
  funext i
  by_cases h : i=0
  · subst i; rfl
  · by_cases he : i%2=0 <;> simp [store,spread,h,he]

theorem paint_work (m : Memory) (x : Nat) :
    store (spread m) (2*x+2) (some true) = marked 0 (x+1) m := by
  funext i
  by_cases he : i%2=0
  · have h0 : i=0 ↔ i/2=0 := by omega
    have h1 : i=2*x+2 ↔ i/2=x+1 := by omega
    simp only [store,spread,marked,flag,ite_eq_left he,h0,h1]
    split_ifs <;> first | rfl | omega
  · simp only [store,spread,marked,ite_eq_right he,ite_eq_right (show i≠2*x+2 by omega)]

def total (n : Nat) := n+n+5
def mainState {n : Nat} (q : Fin n) : Fin (total n) := ⟨q.val,by have h := q.isLt; unfold total; omega⟩
def gapState {n : Nat} (q : Fin n) : Fin (total n) := ⟨n+q.val,by have h := q.isLt; unfold total; omega⟩
def extra (n : Nat) (i : Fin 5) : Fin (total n) := ⟨n+n+i.val,by have h := i.isLt; unfold total; omega⟩
def paint (n : Nat) (b : Bool) := extra n (if b then 2 else 1)
def finish (n : Nat) (b : Bool) := extra n (if b then 4 else 3)

def adapt {n : Nat} (cell : Option Bool) : TapeMachine.Action n → TapeMachine.Action (total n)
  | .halt b => .move (paint n b) cell .stay .right
  | .move q v di .stay => .move (mainState q) v di .stay
  | .move q v di .right => .move (gapState q) v di .right
  | .move _ _ _ .left => .halt false

def service (p : TapeMachine.Program) (i : Nat) : TapeMachine.Action (total p.states) :=
  match i with
  | 0 => .move (mainState p.start) (some false) .stay .right
  | 1 => .move (finish p.states false) (some true) .stay .stay
  | 2 => .move (finish p.states true) (some true) .stay .stay
  | 3 => .halt false
  | _ => .halt true

def dispatch (p : TapeMachine.Program) (k : Fin (total p.states))
    (s : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action (total p.states) :=
  if h : k.val < p.states then adapt v (p.transition ⟨k.val,h⟩ s v)
  else if h' : k.val < p.states+p.states then
    .move (mainState (n:=p.states) ⟨k.val-p.states,by omega⟩) v .stay .right
  else service p (k.val-(p.states+p.states))

def machine (p : TapeMachine.Program) : TapeMachine.Program where
  states := total p.states
  start := extra p.states 0
  transition := dispatch p

theorem main_dispatch (p : TapeMachine.Program) (q : Fin p.states) (s : TapeMachine.InputSymbol)
    (v : Option Bool) : dispatch p (mainState q) s v = adapt v (p.transition q s v) := by
  unfold dispatch
  split
  · rfl
  · rename_i outside
    exact False.elim (outside q.isLt)

theorem gap_dispatch (p : TapeMachine.Program) (q : Fin p.states) (s : TapeMachine.InputSymbol)
    (v : Option Bool) : dispatch p (gapState q) s v = .move (mainState q) v .stay .right := by
  have hq := q.isLt
  have hn : ¬ p.states+q.val < p.states := by omega
  have hy : p.states+q.val < p.states+p.states := by omega
  have eqIndex : (⟨p.states+q.val-p.states,by omega⟩ : Fin p.states) = q := by
    apply Fin.ext
    change p.states+q.val-p.states = q.val
    omega
  simp only [dispatch,gapState,dite_eq_right hn,dite_eq_left hy,eqIndex]

theorem extra_dispatch (p : TapeMachine.Program) (i : Fin 5) (s : TapeMachine.InputSymbol)
    (v : Option Bool) : dispatch p (extra p.states i) s v = service p i.val := by
  have hn : ¬ p.states+p.states+i.val < p.states := by omega
  have hn' : ¬ p.states+p.states+i.val < p.states+p.states := by omega
  simp only [dispatch,extra,dite_eq_right hn,dite_eq_right hn',show p.states+p.states+i.val-(p.states+p.states)=i.val by omega]

def forward {n : Nat} : TapeMachine.Action n → Prop
  | .halt _ => True
  | .move _ _ _ d => d ≠ .left

theorem branch_forward (s : Schedule) (pass : Fin (count s)) (j : Nat) (a : TapeMachine.InputSymbol) :
    forward (branch s pass j a) := by
  unfold branch
  split <;> (try split_ifs) <;> simp [forward]

theorem schedule_forward (s : Schedule) (q : Fin (program s).states) (a : TapeMachine.InputSymbol)
    (v : Option Bool) : forward ((program s).transition q a v) := by
  change forward (if (unpack s q).2 < span s then branch s (unpack s q).1 (unpack s q).2 a
    else if a = .leftEnd then .move (label s (unpack s q).1 0) none .stay .stay
    else .move (label s (unpack s q).1 (span s)) none .left .stay)
  split
  · apply branch_forward
  · split <;> simp [forward]

def snap {n : Nat} (ctl : Sum (Fin n) Bool) (pos addr clock : Nat) (m : Memory) : TapeMachine.Config n :=
  ⟨ctl,pos,addr,m,clock,addr+1⟩

theorem advance (p : TapeMachine.Program) (w : TapeMachine.Word) (q r : Fin (total p.states))
    (pos x time : Nat) (m : Memory) (v : Option Bool) (di dw : TapeMachine.Motion)
    (action : dispatch p q (TapeMachine.scanInput w pos) (m x) = .move r v di dw)
    (mon : x ≤ TapeMachine.shift x dw)
    (start : TapeMachine.after (machine p) w time = snap (.inl q) pos x time m) :
    TapeMachine.after (machine p) w (time+1) =
      snap (.inl r) (min (TapeMachine.shift pos di) (w.length+1)) (TapeMachine.shift x dw)
        (time+1) (store m x v) := by
  rw [TapeMachine.after,start]
  change TapeMachine.perform w (snap (.inl q) pos x time m)
    (dispatch p q (TapeMachine.scanInput w pos) (m x)) = _
  rw [action]
  change (⟨_,_,_,_,_,max (x+1) (TapeMachine.shift x dw+1)⟩ : TapeMachine.Config (total p.states)) = _
  rw [max_eq_right (Nat.succ_le_succ mon)]; rfl

theorem stop (p : TapeMachine.Program) (w : TapeMachine.Word) (q : Fin (total p.states))
    (pos x time : Nat) (m : Memory) (b : Bool)
    (action : dispatch p q (TapeMachine.scanInput w pos) (m x) = .halt b)
    (start : TapeMachine.after (machine p) w time = snap (.inl q) pos x time m) :
    TapeMachine.after (machine p) w (time+1) = snap (.inr b) pos x (time+1) m := by
  rw [TapeMachine.after,start]
  exact congrArg (TapeMachine.perform w (snap (.inl q) pos x time m)) action

def Represents (p : TapeMachine.Program) (w : TapeMachine.Word) (c : TapeMachine.Config p.states) : Prop :=
  match c.control with
  | .inl q =>
    let t := c.clock+c.workPos+1
    TapeMachine.after (machine p) w t =
      snap (.inl (mainState q)) c.inputPos (2*c.workPos+1) t (spread c.tape)
  | .inr b =>
    let t := c.clock+c.workPos+3
    TapeMachine.after (machine p) w t =
      snap (.inr b) c.inputPos (2*c.workPos+2) t (marked 0 (c.workPos+1) c.tape)

theorem initial_rep (p : TapeMachine.Program) (w : TapeMachine.Word) : Represents p w (TapeMachine.initial p) := by
  let m : Memory := fun _ => none
  have init : TapeMachine.after (machine p) w 0 = snap (.inl (extra p.states 0)) 0 0 0 m := rfl
  have go := advance p w (extra p.states 0) (mainState p.start) 0 0 0 m (some false) .stay .right
    (extra_dispatch p 0 _ _) (by decide) init
  change TapeMachine.after (machine p) w 1 = snap (.inl (mainState p.start)) 0 1 1 (spread m)
  simpa only [TapeMachine.shift,min_eq_left (Nat.zero_le _),blank_start,m] using go

theorem action_rep (p : TapeMachine.Program) (w : TapeMachine.Word) (q : Fin p.states)
    (pos x tm pk : Nat) (m : Memory) (act : TapeMachine.Action p.states)
    (selected : p.transition q (TapeMachine.scanInput w pos) (m x) = act)
    (allowed : forward act) (inside : pos ≤ w.length+1)
    (start : Represents p w ⟨.inl q,pos,x,m,tm,pk⟩) :
    Represents p w (TapeMachine.perform w (⟨.inl q,pos,x,m,tm,pk⟩ : TapeMachine.Config p.states) act) := by
  let t := tm+x+1
  let addr := 2*x+1
  change TapeMachine.after (machine p) w t = snap (.inl (mainState q)) pos addr t (spread m) at start
  have actAt : dispatch p (mainState q) (TapeMachine.scanInput w pos) (spread m addr) =
      adapt (spread m addr) act := by rw [main_dispatch,show spread m addr = m x from odd_read m x,selected]
  cases act with
  | halt b =>
    let mem := spread m
    have first := advance p w (mainState q) (paint p.states b) pos addr t mem (mem addr) .stay .right
      actAt (Nat.le_succ _) start
    have same : store mem addr (mem addr) = mem := keep_cell _ _
    simp only [TapeMachine.shift,min_eq_left inside,same] at first
    have hpnt : dispatch p (paint p.states b) (TapeMachine.scanInput w pos) (mem (addr+1)) =
        .move (finish p.states b) (some true) .stay .stay := by
      cases b <;> exact extra_dispatch p _ _ _
    have second := advance p w _ _ pos (addr+1) (t+1) mem (some true) .stay .stay hpnt (Nat.le_refl _) first
    simp only [TapeMachine.shift,min_eq_left inside] at second
    have hf : dispatch p (finish p.states b) (TapeMachine.scanInput w pos)
        (store mem (addr+1) (some true) (addr+1)) = .halt b := by
      cases b <;> exact extra_dispatch p _ _ _
    have result := stop p w _ pos (addr+1) (t+1+1) _ b hf second
    change TapeMachine.after (machine p) w (tm+1+x+3) =
      snap (.inr b) pos (2*x+2) (tm+1+x+3) (marked 0 (x+1) m)
    have ht : t+1+1+1=tm+1+x+3 := by dsimp [t]; omega
    have painted : store mem (addr+1) (some true) = marked 0 (x+1) m := paint_work m x
    simpa only [ht,painted,addr] using result
  | move next v di dw =>
    let pos' := min (TapeMachine.shift pos di) (w.length+1)
    have ip : pos' ≤ w.length+1 := min_le_right _ _
    cases dw with
    | left => exact False.elim (allowed rfl)
    | stay =>
      have h := advance p w _ _ pos addr t (spread m) v di .stay actAt (Nat.le_refl _) start
      change TapeMachine.after (machine p) w (tm+1+x+1) =
        snap (.inl (mainState next)) pos' (2*x+1) (tm+1+x+1) (spread (store m x v))
      change TapeMachine.after (machine p) w (t+1) =
        snap (.inl (mainState next)) pos' (2*x+1) (t+1) (store (spread m) (2*x+1) v) at h
      have clockEq : t+1 = tm+1+x+1 := by dsimp [t]; omega
      rw [odd_write, clockEq] at h
      exact h
    | right =>
      have first := advance p w _ _ pos addr t (spread m) v di .right actAt (Nat.le_succ _) start
      let mem := spread (store m x v)
      change TapeMachine.after (machine p) w (t+1) = snap (.inl (gapState next)) pos' (addr+1)
        (t+1) (store (spread m) (2*x+1) v) at first
      rw [odd_write] at first
      have h := advance p w (gapState next) (mainState next) pos' (addr+1) (t+1) mem (mem (addr+1))
        .stay .right (gap_dispatch _ _ _ _) (Nat.le_succ _) first
      have same : store mem (addr+1) (mem (addr+1)) = mem := keep_cell _ _
      have ht : t+1+1=tm+1+(x+1)+1 := by dsimp [t]; omega
      have hx : addr+1+1=2*(x+1)+1 := by dsimp [addr]; omega
      change TapeMachine.after (machine p) w (tm+1+(x+1)+1) =
        snap (.inl (mainState next)) pos' (2*(x+1)+1) (tm+1+(x+1)+1) mem
      simpa only [TapeMachine.shift,min_eq_left ip,same,ht,hx] using h

theorem simulation (p : TapeMachine.Program)
    (ok : ∀ q s v, forward (p.transition q s v)) (w : TapeMachine.Word) (t : Nat) :
    Represents p w (TapeMachine.after p w t) := by
  induction t with
  | zero => exact initial_rep p w
  | succ t ih =>
    have fit := (TapeMachine.after_within p w t).1
    change Represents p w (TapeMachine.tick p w (TapeMachine.after p w t))
    generalize he : TapeMachine.after p w t = c at ih fit ⊢
    obtain ⟨ctl,pos,x,m,tm,pk⟩ := c
    cases ctl with
    | inr b => exact ih
    | inl q =>
      exact action_rep p w q pos x tm pk m _ rfl (ok q _ _) fit ih

theorem completed (p : TapeMachine.Program) (ok : ∀ q s v, forward (p.transition q s v))
    (w : TapeMachine.Word) (t pos : Nat) (bs : List Bool)
    (h : TapeMachine.after p w t = view (.inr true) pos bs t) :
    TapeMachine.after (machine p) w (t+bs.length+3) =
      snap (.inr true) pos (2*bs.length+2) (t+bs.length+3) (marked 0 (bs.length+1) (image bs)) := by
  have result := simulation p ok w t
  rw [h] at result
  exact result

def prepTime (p : TapeMachine.Program) (L : Nat) :=
  exactTime p L + 4*Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.outputLength p L + 3

def initializer (p : TapeMachine.Program) (neg : Bool) := machine (program (exactSchedule p neg))

theorem prepared (p : TapeMachine.Program) (neg : Bool) (src : TapeMachine.Word) :
    let w := Encoding.encodeFormula (targetSentence p neg src)
    TapeMachine.after (initializer p neg) src (prepTime p src.length) =
      snap (.inr true) (src.length+1) (2*workBase w.length) (prepTime p src.length)
        (marked 0 (workBase w.length) (image (bits w))) := by
  dsimp only
  have h := completed (program (exactSchedule p neg)) (schedule_forward _) src
    (exactTime p src.length) (src.length+1) (bits (Encoding.encodeFormula (targetSentence p neg src)))
    (exact_run p neg src)
  simp only [bits_length] at h
  have posEq (n : Nat) : 2*(4*n)+2 = 2*workBase n := by unfold workBase; omega
  have timeEq : exactTime p src.length + 4*(Encoding.encodeFormula (targetSentence p neg src)).length + 3 =
      prepTime p src.length := congrArg (fun n => exactTime p src.length+4*n+3) (exact_length p neg src)
  simpa only [posEq,timeEq,initializer,workBase] using h

theorem prepared_halts (p : TapeMachine.Program) (neg : Bool) (src : TapeMachine.Word) :
    TapeMachine.Halts (initializer p neg) src true (prepTime p src.length)
      (8*(Encoding.encodeFormula (targetSentence p neg src)).length+3) := by
  have h := prepared p neg src
  dsimp only at h
  unfold TapeMachine.Halts
  rw [h]
  refine ⟨rfl,rfl,?_⟩
  change 2*workBase _+1 = _
  unfold workBase
  omega

theorem prep_affine (p : TapeMachine.Program) (L : Nat) :
    prepTime p L =
      (8*Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.slope p + 2*(historyCost p+1) + 1)*L +
      (8*Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.intercept p + 3*(historyCost p+1) + 5) := by
  unfold prepTime
  rw [time_affine]
  unfold Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.outputLength
  ring

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedWriter
