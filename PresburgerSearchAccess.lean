module

public import PresburgerSearchSkip

/-! Physical access to a unary-indexed binder and a streaming observer of its binary digits. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess


abbrev AddressState := Fin 3

def addressCode (q : AddressState) (sym : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 3 :=
  match q.val with
  | 0 => match sym with
    | .token .var => .move 1 v .right .stay
    | _ => .halt false
  | 1 => match sym with
    | .token .indexStep => .move 2 v .right .left
    | .token .indexEnd => .halt true
    | _ => .halt false
  | _ => if v.isSome then .move 2 v .stay .left else .move 1 v .stay .stay

def locator : TapeMachine.Program := ⟨3,0,addressCode⟩

def AddressPath (w : TapeMachine.Word) (m : Memory) (cap ticks : Nat)
    (q : Sum AddressState Bool) (i x : Nat) (r : Sum AddressState Bool) (j y : Nat) : Prop :=
  ∀ tm pk, pk ≤ cap → ∃ high, pk ≤ high ∧ high ≤ cap ∧
    travelRun locator w ticks (atCell q i x tm pk m) = atCell r j y (tm+ticks) high m

theorem append_address {w : TapeMachine.Word} {m : Memory} {cap t u : Nat}
    {q r s : Sum AddressState Bool} {i x j y k z : Nat}
    (a : AddressPath w m cap t q i x r j y) (b : AddressPath w m cap u r j y s k z) :
    AddressPath w m cap (t+u) q i x s k z := by
  intro tm pk hp
  obtain ⟨h,lo,hi,first⟩ := a tm pk hp
  obtain ⟨v,grow,small,last⟩ := b (tm+t) h hi
  refine ⟨v,lo.trans grow,small,?_⟩
  have path := (travel_add locator w t u (atCell q i x tm pk m)).trans
    ((congrArg (travelRun locator w u) first).trans last)
  exact path.trans (congrArg (fun clock => atCell s k z clock v m) (Nat.add_assoc tm t u))

theorem address_step {w : TapeMachine.Word} {m : Memory} {cap : Nat}
    (q r : AddressState) (i x j y : Nat) (di dw : TapeMachine.Motion)
    (action : addressCode q (TapeMachine.scanInput w i) (m x) = .move r (m x) di dw)
    (input : TapeMachine.shift i di=j) (work : TapeMachine.shift x dw=y)
    (fit : j ≤ w.length+1) (room : y+1 ≤ cap) :
    AddressPath w m cap 1 (.inl q) i x (.inl r) j y := by
  intro tm pk hp
  refine ⟨max pk (y+1),le_max_left _ _,max_le hp room,?_⟩
  rw [travel_one]
  change TapeMachine.perform w (atCell (.inl q) i x tm pk m) (addressCode q (TapeMachine.scanInput w i) (m x)) = _
  rw [action]
  change atCell (.inl r) (min (TapeMachine.shift i di) (w.length+1)) (TapeMachine.shift x dw)
    (tm+1) (max pk (TapeMachine.shift x dw+1)) (SearchCounter.put m x (m x)) = _
  rw [input,work,min_eq_left fit,SearchCounter.put_read]

theorem address_idle (w : TapeMachine.Word) (m : Memory) (cap : Nat) (q : AddressState) (pos x : Nat) :
    AddressPath w m cap 0 (.inl q) pos x (.inl q) pos x := by
  intro tm pk hp
  exact ⟨pk,le_rfl,hp,rfl⟩

/-- Traverse the occupied cells from high address to low, starting just
left of the right delimiter. The length argument may be zero. -/
theorem cross_left (w : TapeMachine.Word) (m : Memory) (cap pos g : Nat) (q : AddressState)
    (bs : List Bool) (field : SearchCounter.Field m (g+1) bs) (fit : pos ≤ w.length+1)
    (op : ∀ b : Bool, addressCode q (TapeMachine.scanInput w pos) (some b) = .move q (some b) .stay .left)
    (n : Nat) (bound : n ≤ bs.length) (room : g+n+1 ≤ cap) :
    AddressPath w m cap n (.inl q) pos (g+n) (.inl q) pos g := by
  induction n with
  | zero => exact address_idle w m cap q pos g
  | succ n ih =>
    have existsBit : ∃ b, m (g+(n+1))=some b := by
      cases e : m (g+(n+1)) with
      | some b => exact ⟨b,rfl⟩
      | none =>
        exact False.elim ((SearchCounter.field_inside m bs (g+1) n field (by omega))
          (by simpa only [show g+(n+1)=g+1+n by omega] using e))
    obtain ⟨b,bit⟩ := existsBit
    have one := address_step (w:=w) (m:=m) (cap:=cap) q q pos (g+(n+1)) pos (g+n) .stay .left
      (by rw [bit]; exact op b) rfl (by change g+(n+1)-1=g+n; omega) fit (by omega)
    simpa only [Nat.one_add] using append_address one (ih (by omega) (by omega))

theorem cross_parent (w : TapeMachine.Word) (m : Memory) (cap pos g : Nat) (bs : List Bool)
    (step : TapeMachine.scanInput w pos=.token .indexStep) (fit : pos+1 ≤ w.length+1)
    (blank : m g=none) (field : SearchCounter.Field m (g+1) bs) (room : g+bs.length+2 ≤ cap) :
    AddressPath w m cap (bs.length+2) (.inl 1) pos (g+bs.length+1) (.inl 1) (pos+1) g := by
  have a := address_step (w:=w) (m:=m) (cap:=cap) 1 2 pos (g+bs.length+1) (pos+1) (g+bs.length)
    .right .left (by rw [step]; rfl) rfl (by change g+bs.length+1-1=g+bs.length; omega) fit (by omega)
  have b := cross_left w m cap (pos+1) g 2 bs field fit (by intro v; rfl) bs.length le_rfl (by omega)
  have c := address_step (w:=w) (m:=m) (cap:=cap) 2 1 (pos+1) g (pos+1) g .stay .stay
    (by rw [blank]; rfl) rfl rfl fit (by omega)
  simpa only [show 1+bs.length+1=bs.length+2 by omega] using append_address (append_address a b) c


theorem at_guard (w : TapeMachine.Word) (m : Memory) (cap pos g : Nat)
    (sym : TapeMachine.scanInput w pos = .token .indexEnd) :
    AddressPath w m cap 1 (.inl 1) pos g (.inr true) pos g := by
  intro tm pk hp
  refine ⟨pk,le_rfl,hp,?_⟩
  rw [travel_one]
  change TapeMachine.perform w (atCell (.inl 1) pos g tm pk m)
    (addressCode 1 (TapeMachine.scanInput w pos) (m g)) = _
  rw [sym]; rfl

/-- The difference between the hop count and the unary index is the physical distance. -/
theorem follow_index {m : Memory} {g : Nat} {values : List (List Bool)}
    (layout : Bindings m g values) (w : TapeMachine.Word) (cap : Nat) :
    ∀ i pos, i < values.length → Reads w pos (Encoding.encodeIndex i) → g+1 ≤ cap →
      ∃ target, target ≤ g ∧ target + hops values i = g+i ∧ m target = none ∧
        SearchCounter.Field m (target+1) (bitsAt values i) ∧
        AddressPath w m cap (hops values i+1) (.inl 1) pos g (.inr true) (pos+i) target := by
  induction layout with
  | first g bs blank field =>
    intro i pos valid reads room
    cases i with
    | zero => exact ⟨g,le_rfl,rfl,blank,field,at_guard w m cap pos g reads.1⟩
    | succ i => simp only [List.length_cons,List.length_nil] at valid; omega
  | @push g bs older parent child field ih =>
    intro i pos valid reads room
    have top := top_field parent bs older rfl
    cases i with
    | zero =>
      have edge := field_end m (g+1) bs top.2
      rw [show g+1+bs.length=g+bs.length+1 by omega] at edge
      exact ⟨_,le_rfl,rfl,edge,field,at_guard w m cap pos _ reads.1⟩
    | succ i =>
      obtain ⟨sym,fit,rest⟩ := reads
      have outward := cross_parent w m cap pos g bs sym fit top.1 top.2 room
      obtain ⟨target,le,dist,blank,digits,tail⟩ := ih i (pos+1)
        (by simp only [List.length_cons] at valid ⊢; omega) rest (by omega)
      refine ⟨target,by omega,?_,blank,digits,?_⟩
      · simp only [hops]; omega
      · simpa only [hops,Nat.add_assoc,show pos+(1+i)=pos+(i+1) by omega] using
          append_address outward tail

theorem locate_variable {m : Memory} {g : Nat} {values : List (List Bool)}
    (layout : Bindings m g values) (w : TapeMachine.Word) (i pos tm pk : Nat)
    (valid : i < values.length) (reads : Reads w pos (.var :: Encoding.encodeIndex i))
    (room : g+1 ≤ pk) :
    ∃ target, target ≤ g ∧ target + hops values i = g+i ∧ m target = none ∧
      SearchCounter.Field m (target+1) (bitsAt values i) ∧
      travelRun locator w (hops values i+2) (beginAt locator pos g tm pk m) =
        atCell (.inr true) (pos+1+i) target (tm+(hops values i+2)) pk m := by
  obtain ⟨sym,fit,rest⟩ := reads
  obtain ⟨target,le,dist,blank,digits,tail⟩ := follow_index layout w pk i (pos+1) valid rest room
  have start := address_step (w:=w) (m:=m) (cap:=pk) 0 1 pos g (pos+1) g .right .stay
    (by rw [sym]; rfl) rfl rfl fit room
  obtain ⟨high,lo,hi,run⟩ := (append_address start tail) tm pk le_rfl
  have eqPeak : high=pk := Nat.le_antisymm hi lo
  refine ⟨target,le,dist,blank,digits,?_⟩
  let h := hops values i
  change travelRun locator w (1+(h+1)) (beginAt locator pos g tm pk m) =
    atCell (.inr true) (pos+1+i) target (tm+(1+(h+1))) high m at run
  have cost : 1+(h+1)=h+2 := by omega
  rw [cost,eqPeak] at run
  exact run

theorem indexed_service {m : Memory} {g : Nat} {values : List (List Bool)}
    (layout : Bindings m g values) (p : TapeMachine.Program) (w : TapeMachine.Word)
    (i pos tm pk : Nat) (valid : i < values.length)
    (reads : Reads w pos (.var :: Encoding.encodeIndex i)) (room : g+1 ≤ pk) :
    ∃ target, target ≤ g ∧ target + hops values i = g+i ∧ m target = none ∧
      SearchCounter.Field m (target+1) (bitsAt values i) ∧ ∀ extra,
      travelRun (sequence locator p) w (hops values i+2+extra)
        (beginAt (sequence locator p) pos g tm pk m) =
      liftConfig (simState locator.states) (travelRun p w extra
        (beginAt p (pos+1+i) target (tm+(hops values i+2)) pk m)) := by
  obtain ⟨target,le,dist,blank,digits,run⟩ := locate_variable layout w i pos tm pk valid reads room
  refine ⟨target,le,dist,blank,digits,fun extra => ?_⟩
  exact timed_handoff locator p w pos g tm pk (pos+1+i) target pk _ extra m m true
    (by have h:=reads.2.1; omega) room run

/-- An n-state digit automaton gets one additional control for entering the field. -/
def observer {n : Nat} (initial : Fin n) (advanceDigit : Fin n → Bool → Fin n)
    (accept : Fin n → Bool) : TapeMachine.Program where
  states := n+1
  start := Fin.last n
  transition q _ v :=
    if h : q.val < n then
      let s : Fin n := ⟨q.val,h⟩
      match v with
      | none => .halt (accept s)
      | some b => .move (advanceDigit s b).castSucc v .stay .right
    else .move initial.castSucc v .stay .right

theorem observer_digits {n : Nat} (initial : Fin n) (delta : Fin n → Bool → Fin n)
    (accept : Fin n → Bool) (w : TapeMachine.Word) (m : Memory) (pos : Nat)
    (fit : pos ≤ w.length+1) (bs : List Bool) (x tm pk : Nat) (s : Fin n)
    (field : SearchCounter.Field m x bs) (room : x+1 ≤ pk) :
    travelRun (observer initial delta accept) w (bs.length+1)
      (atCell (.inl s.castSucc) pos x tm pk m) =
    atCell (.inr (accept (bs.foldl delta s))) pos (x+bs.length) (tm+(bs.length+1))
      (max pk (x+bs.length+1)) m := by
  induction bs generalizing x tm pk s with
  | nil =>
    change m x=none at field
    simp only [List.length_nil,List.foldl_nil,Nat.add_zero,max_eq_left room]
    rw [travel_one]
    change TapeMachine.perform w (atCell (.inl s.castSucc) pos x tm pk m)
      ((observer initial delta accept).transition s.castSucc (TapeMachine.scanInput w pos) (m x)) = _
    simp [observer,field,s.isLt,TapeMachine.perform,atCell]
  | cons b bs ih =>
    let p := observer initial delta accept
    have action : p.transition s.castSucc (TapeMachine.scanInput w pos) (m x) =
        .move (delta s b).castSucc (m x) .stay .right := by
      simp [p,observer,s.isLt,field.1]
    have step : travelRun p w 1 (atCell (.inl s.castSucc) pos x tm pk m) =
        atCell (.inl (delta s b).castSucc) pos (x+1) (tm+1) (max pk (x+2)) m := by
      rw [travel_one]
      change TapeMachine.perform w (atCell (.inl s.castSucc) pos x tm pk m) (p.transition s.castSucc (TapeMachine.scanInput w pos) (m x)) = _
      rw [action]
      change atCell (.inl (delta s b).castSucc) (min pos (w.length+1)) (x+1) (tm+1) (max pk (x+2))
        (SearchCounter.put m x (m x)) = _
      rw [min_eq_left fit,SearchCounter.put_read]
    have tail := ih (x+1) (tm+1) (max pk (x+2)) (delta s b) field.2 (le_max_right _ _)
    have path := (travel_add p w 1 (bs.length+1)
      (atCell (.inl s.castSucc) pos x tm pk m)).trans
      ((congrArg (travelRun p w (bs.length+1)) step).trans tail)
    have cap : max (max pk (x+2)) (x+1+bs.length+1) = max pk (x+(bs.length+1)+1) := by omega
    have addr : x+1+bs.length=x+(bs.length+1) := by omega
    have clock : tm+1+(bs.length+1)=tm+(bs.length+1+1) := by omega
    have fuel : 1+(bs.length+1)=bs.length+1+1 := by omega
    rw [cap,addr,clock,fuel] at path
    exact path

theorem observe_field {n : Nat} (initial : Fin n) (delta : Fin n → Bool → Fin n)
    (accept : Fin n → Bool) (w : TapeMachine.Word) (m : Memory) (pos g tm pk : Nat)
    (fit : pos ≤ w.length+1) (bs : List Bool) (field : SearchCounter.Field m (g+1) bs) :
    travelRun (observer initial delta accept) w (bs.length+2)
      (beginAt (observer initial delta accept) pos g tm pk m) =
    atCell (.inr (accept (bs.foldl delta initial))) pos (g+1+bs.length)
      (tm+(bs.length+2)) (max pk (g+1+bs.length+1)) m := by
  let p := observer initial delta accept
  have step : travelRun p w 1 (beginAt p pos g tm pk m) =
      atCell (.inl initial.castSucc) pos (g+1) (tm+1) (max pk (g+2)) m := by
    rw [travel_one]
    change TapeMachine.perform w (beginAt p pos g tm pk m) (p.transition (Fin.last n) (TapeMachine.scanInput w pos) (m g)) = _
    have action : p.transition (Fin.last n) (TapeMachine.scanInput w pos) (m g) =
        .move initial.castSucc (m g) .stay .right := by simp [p,observer]
    rw [action]
    change atCell (.inl initial.castSucc) (min pos (w.length+1)) (g+1) (tm+1) (max pk (g+2))
      (SearchCounter.put m g (m g)) = _
    rw [min_eq_left fit,SearchCounter.put_read]
  have tail := observer_digits initial delta accept w m pos fit bs (g+1) (tm+1)
    (max pk (g+2)) initial field (le_max_right _ _)
  have path := (travel_add p w 1 (bs.length+1) (beginAt p pos g tm pk m)).trans
    ((congrArg (travelRun p w (bs.length+1)) step).trans tail)
  have cap : max (max pk (g+2)) (g+1+bs.length+1) = max pk (g+1+bs.length+1) := by omega
  have clock : tm+1+(bs.length+1)=tm+(bs.length+2) := by omega
  have fuel : 1+(bs.length+1)=bs.length+2 := by omega
  rw [cap,clock,fuel] at path
  exact path

theorem index_fits (w : TapeMachine.Word) (i pos : Nat)
    (h : Reads w pos (Encoding.encodeIndex i)) : pos+i ≤ w.length+1 := by
  induction i generalizing pos with
  | zero => have fit := h.2.1; omega
  | succ i ih =>
    have fit := ih (pos+1) h.2.2
    omega

theorem observe_variable {n : Nat} (initial : Fin n) (delta : Fin n → Bool → Fin n)
    (accept : Fin n → Bool) {m : Memory} {g : Nat} {values : List (List Bool)}
    (layout : Bindings m g values) (w : TapeMachine.Word) (i pos tm pk : Nat)
    (valid : i < values.length) (reads : Reads w pos (.var :: Encoding.encodeIndex i))
    (room : g+1 ≤ pk) :
    ∃ target, target+hops values i=g+i ∧
      travelRun (sequence locator (observer initial delta accept)) w
        (hops values i+2+((bitsAt values i).length+2))
        (beginAt (sequence locator (observer initial delta accept)) pos g tm pk m) =
      atCell (.inr (accept ((bitsAt values i).foldl delta initial))) (pos+1+i)
        (target+1+(bitsAt values i).length)
        (tm+(hops values i+2)+((bitsAt values i).length+2))
        (max pk (target+1+(bitsAt values i).length+1)) m := by
  obtain ⟨target,_,dist,_,field,go⟩ :=
    indexed_service layout (observer initial delta accept) w i pos tm pk valid reads room
  refine ⟨target,dist,?_⟩
  rw [go,observe_field initial delta accept w m _ target _ pk (index_fits w i (pos+1) reads.2.2)
    (bitsAt values i) field]; rfl

/-- A consumer for a fixed digit position. Countdown states are 0 through j.
The two remaining states remember the answer for the rest of the stream. -/
def latched (j : Nat) (b : Bool) : Fin (j+3) :=
  if b then ⟨j+2,by omega⟩ else ⟨j+1,by omega⟩

def countdown (j : Nat) (s : Fin (j+3)) (b : Bool) : Fin (j+3) :=
  if s.val > j then s
  else if s.val = 0 then latched j b
  else ⟨s.val-1,by have h:=s.isLt; omega⟩

def digitAccept (j : Nat) (s : Fin (j+3)) : Bool := decide (s.val = j+2)

theorem latch_stable (j : Nat) (b : Bool) (bs : List Bool) :
    bs.foldl (countdown j) (latched j b) = latched j b := by
  induction bs with
  | nil => rfl
  | cons v bs ih =>
    have beyond : (latched j b).val > j := by cases b <;> simp [latched]
    have fixed : countdown j (latched j b) v = latched j b := ite_eq_left beyond
    rw [List.foldl_cons,fixed,ih]

theorem digit_fold (j : Nat) (bs : List Bool) (k : Nat) (hk : k ≤ j) :
    digitAccept j (bs.foldl (countdown j) ⟨k,by omega⟩) = (bs[k]?).getD false := by
  induction bs generalizing k with
  | nil => simp [digitAccept,show k ≠ j+2 by omega]
  | cons b bs ih =>
    cases k with
    | zero =>
      have first : countdown j ⟨0,by omega⟩ b = latched j b := by simp [countdown]
      simp only [List.foldl_cons,first,latch_stable]
      cases b <;> simp [digitAccept,latched]
    | succ k =>
      have dec : countdown j ⟨k+1,by omega⟩ b = ⟨k,by omega⟩ := by
        apply Fin.ext
        simp [countdown,show ¬ (k+1 > j) by omega]
      rw [List.foldl_cons,dec,ih k (by omega)]; simp

/-- Binary digits beyond the selected field read as zero. The address resolver is
uniform in the binder index. The digit position is a parameter of the consumer. -/
theorem read_indexed_bit (j : Nat) {m : Memory} {g : Nat} {values : List (List Bool)}
    (layout : Bindings m g values) (w : TapeMachine.Word) (i pos tm pk : Nat)
    (valid : i < values.length) (reads : Reads w pos (.var :: Encoding.encodeIndex i))
    (room : g+1 ≤ pk) :
    let p := observer (⟨j,by omega⟩ : Fin (j+3)) (countdown j) (digitAccept j)
    ∃ target, target+hops values i=g+i ∧
      travelRun (sequence locator p) w (hops values i+2+((bitsAt values i).length+2))
        (beginAt (sequence locator p) pos g tm pk m) =
      atCell (.inr (((bitsAt values i)[j]?).getD false)) (pos+1+i)
        (target+1+(bitsAt values i).length)
        (tm+(hops values i+2)+((bitsAt values i).length+2))
        (max pk (target+1+(bitsAt values i).length+1)) m := by
  simpa only [digit_fold j (bitsAt values i) j le_rfl] using
    observe_variable (⟨j,by omega⟩ : Fin (j+3)) (countdown j) (digitAccept j)
      layout w i pos tm pk valid reads room

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess
