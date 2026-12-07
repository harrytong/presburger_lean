module

public import PresburgerSearchAccumulate

/-! A fixed interpreter for original prefix terms with indexed variables. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm

def travelCode (dir : TapeMachine.Motion) (q : Fin 4) (v : Option Bool) : TapeMachine.Action 4 :=
  match q.val with
  | 0 => .move 1 v .stay dir
  | 1 => .move (if v.isSome then 1 else 2) v .stay dir
  | 2 => .move (if v.isSome then 3 else 2) v .stay dir
  | _ => if v.isSome then .move 3 v .stay dir else .halt true

def shuttle (dir : TapeMachine.Motion) := device (0 : Fin 4) (travelCode dir)

/-- The false cell at P is permanent. The n true cells above it are pending right operands. -/
structure Track (m : Memory) (c k P n : Nat) : Prop where
  positive : 0 < k
  apart : c+1+k < P
  guardCell : m c=none
  digits : ∀ i, c < i → i ≤ c+k → ∃ b, m i=some b
  gap : ∀ i, c+k < i → i < P → m i=none
  stack : ∀ i, P ≤ i → i ≤ P+n → ∃ b, m i=some b
  top : m (P+n+1)=none

theorem outward (w : TapeMachine.Word) (pos cap c k P n : Nat) (m : Memory)
    (track : Track m c k P n) (fit : pos ≤ w.length+1) (space : P+n+2 ≤ cap) :
    Segment (shuttle .right) w cap pos c m pos (P+n+1) m := by
  obtain ⟨hk,sep,gate,digits,gap,stack,top⟩ := track
  let p := shuttle .right
  have first := readStep (p:=p) (cap:=cap) fit (0 : Fin 4) (1 : Fin 4) c (c+1) m .right rfl rfl (by omega)
  have a := sweepWrite (p:=p) (cap:=cap) fit (1 : Fin 4) (c+1) (c+k+1) m m (by omega) (by omega)
    (fun _ _ => rfl) (by intro i lo hi; obtain ⟨b,h⟩ := digits i (by omega) (by omega); rw [h]; rfl)
  have b := readStep (p:=p) (cap:=cap) fit (1 : Fin 4) (2 : Fin 4) (c+k+1) (c+k+2) m .right
    (by rw [gap _ (by omega) (by omega)]; rfl) rfl (by omega)
  have z := sweepWrite (p:=p) (cap:=cap) fit (2 : Fin 4) (c+k+2) P m m (by omega) (by omega)
    (fun _ _ => rfl) (by intro i lo hi; rw [gap i (by omega) hi]; rfl)
  obtain ⟨bit,hp⟩ := stack P le_rfl (by omega)
  have e := readStep (p:=p) (cap:=cap) fit (2 : Fin 4) (3 : Fin 4) P (P+1) m .right
    (by rw [hp]; rfl) rfl (by omega)
  have f := sweepWrite (p:=p) (cap:=cap) fit (3 : Fin 4) (P+1) (P+n+1) m m (by omega) (by omega)
    (fun _ _ => rfl) (by intro i lo hi; obtain ⟨v,h⟩ := stack i (by omega) (by omega); rw [h]; rfl)
  exact join first (join a (join b (join z (join e (join f
    (haltStep (p:=p) (w:=w) (pos:=pos) (cap:=cap) (3 : Fin 4) _ m (by rw [top]; rfl)))))))

theorem inward (w : TapeMachine.Word) (pos cap c k P n : Nat) (m : Memory)
    (track : Track m c k P n) (fit : pos ≤ w.length+1) (space : P+n+2 ≤ cap) :
    Segment (shuttle .left) w cap pos (P+n+1) m pos c m := by
  obtain ⟨hk,sep,gate,digits,gap,stack,top⟩ := track
  let p := shuttle .left
  have first := readStep (p:=p) (cap:=cap) fit (0 : Fin 4) (1 : Fin 4) (P+n+1) (P+n) m .left rfl rfl (by omega)
  have a := sweepBack (p:=p) (cap:=cap) fit (1 : Fin 4) (P-1) (P+n) m (by omega) (by omega)
    (by intro i lo hi; obtain ⟨b,h⟩ := stack i (by omega) hi; rw [h]; rfl)
  have b := readStep (p:=p) (cap:=cap) fit (1 : Fin 4) (2 : Fin 4) (P-1) (P-2) m .left
    (by rw [gap _ (by omega) (by omega)]; rfl) (by change P-1-1=P-2; omega) (by omega)
  have z := sweepBack (p:=p) (cap:=cap) fit (2 : Fin 4) (c+k) (P-2) m (by omega) (by omega)
    (by intro i lo hi; rw [gap i lo (by omega)]; rfl)
  obtain ⟨bit,hv⟩ := digits (c+k) (by omega) le_rfl
  have e := readStep (p:=p) (cap:=cap) fit (2 : Fin 4) (3 : Fin 4) (c+k) (c+k-1) m .left
    (by rw [hv]; rfl) rfl (by omega)
  have f := sweepBack (p:=p) (cap:=cap) fit (3 : Fin 4) c (c+k-1) m (by omega) (by omega)
    (by intro i lo hi; obtain ⟨b,h⟩ := digits i lo (by omega); rw [h]; rfl)
  exact join first (join a (join b (join z (join e (join f
    (haltStep (p:=p) (w:=w) (pos:=pos) (cap:=cap) (3 : Fin 4) _ m (by rw [gate]; rfl)))))))

def imageTape (base : Memory) (c P n : Nat) (bs : List Bool) : Memory :=
  fillWord (pile base P n) (c+1) bs

abbrev rise {n : Nat} (t : Term n) := WordAdder.OperandStage.EqualityReader.SyntaxSkip.termRise t

/-- The separator lies beyond the space used by one variable update. -/
structure Layout (base : Memory) (c k P h : Nat) : Prop where
  positive : 0 < k
  space : rowStart c k+2*k+1 < P
  zero : SearchCounter.Field base (c+1) (List.replicate k false)
  gate : base c=none
  gap : ∀ i, c+1+k < i → i < P → base i=none
  marker : base P=some false
  blank : ∀ i, P < i → i ≤ P+h+1 → base i=none


theorem track_at (base : Memory) (c k P h n : Nat) (L : Layout base c k P h)
    (bs : List Bool) (len : bs.length=k) (depth : n ≤ h) : Track (imageTape base c P n bs) c k P n := by
  have bound := L.space
  unfold rowStart at bound
  have sep : base (c+1+k)=none := by simpa only [List.length_replicate] using field_end base (c+1) _ L.zero
  have exterior (i : Nat) (away : i ≤ c ∨ c+k < i) : imageTape base c P n bs i=pile base P n i :=
    fill_outside bs _ (c+1) i (by omega)
  have f := fill_field bs (pile base P n) (c+1) (by
    rw [len]; exact (ite_eq_right (by omega) : pile base P n (c+1+k)=base (c+1+k)).trans sep)
  refine ⟨L.positive,by omega,(exterior c (Or.inl le_rfl)).trans ((ite_eq_right (by omega) : pile base P n c=base c).trans L.gate),
    fun i lo hi => inside f i (by omega) (by omega),?_,?_,?_⟩
  · intro i lo hi
    rw [exterior i (by omega),show pile base P n i=base i from ite_eq_right (by omega)]
    by_cases eqn : i=c+1+k
    · simpa only [eqn] using sep
    · exact L.gap i (by omega) hi
  · intro i lo hi
    rw [exterior i (by omega)]
    by_cases eqn : i=P
    · subst i
      exact ⟨false,(ite_eq_right (by omega) : pile base P n P=base P).trans L.marker⟩
    · exact ⟨true,ite_eq_left (by omega)⟩
  · exact (exterior (P+n+1) (Or.inr (by omega))).trans ((ite_eq_right (by omega) :
      pile base P n (P+n+1)=base (P+n+1)).trans (L.blank _ (by omega) (by omega)))

def variablePart := sequence (shuttle .left) (sequence accumulate (shuttle .right))
def successorPart := sequence (shuttle .left) (sequence (scanner (fun _ => true))
  (sequence SearchCounter.machine (shuttle .right)))

abbrev Control := Fin 223
def succBank (q : Fin successorPart.states) : Control :=
  ⟨4+q.val,by have h : q.val < 14 := q.isLt; omega⟩
def varBank (q : Fin variablePart.states) : Control :=
  ⟨18+q.val,by have h : q.val < 205 := q.isLt; omega⟩
def afterSucc (_ : Bool) : Sum Control Bool := .inl 0
def afterVar (_ : Bool) : Sum Control Bool := .inl 1

def engine : TapeMachine.Program where
  states := 223
  start := 0
  transition q sym v :=
    if h : q.val < 4 then
      match q.val with
      | 0 => match sym with
        | .token .zero => .move 1 v .right .stay
        | .token .add => .move 0 (some true) .right .right
        | .token .succ => .move (succBank successorPart.start) v .stay .stay
        | .token .var => .move (varBank variablePart.start) v .stay .stay
        | _ => .halt false
      | 1 => .move 2 v .stay .left
      | 2 => if v=some true then .move 0 none .stay .stay else .move 3 v .stay .right
      | _ => .halt true
    else if hs : q.val < 18 then
      branchAction succBank afterSucc v (successorPart.transition ⟨q.val-4,by change q.val-4 < 14; omega⟩ sym v)
    else branchAction varBank afterVar v (variablePart.transition
      ⟨q.val-18,by change q.val-18 < 205; have hq := q.isLt; omega⟩ sym v)

def interpreter := sequence (shuttle .right) (sequence engine (shuttle .left))

theorem state_counts : successorPart.states=14 ∧ variablePart.states=205 ∧ interpreter.states=231 :=
  ⟨rfl,rfl,rfl⟩

theorem succ_rule (q : Fin successorPart.states) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    engine.transition (succBank q) sym v=branchAction succBank afterSucc v (successorPart.transition q sym v) := by
  let sub : Fin successorPart.states := ⟨4+q.val-4,by have ht := q.isLt; omega⟩
  have eqn : sub=q := Fin.ext (by change 4+q.val-4=q.val; omega)
  have ht : q.val < 14 := q.isLt
  unfold engine
  dsimp only
  rw [dite_eq_right (show ¬ (succBank q).val < 4 by change ¬ 4+q.val < 4; omega),
    dite_eq_left (show (succBank q).val < 18 by change 4+q.val < 18; omega)]
  change branchAction succBank afterSucc v (successorPart.transition sub sym v)=_
  rw [eqn]

theorem var_rule (q : Fin variablePart.states) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    engine.transition (varBank q) sym v=branchAction varBank afterVar v (variablePart.transition q sym v) := by
  let sub : Fin variablePart.states := ⟨18+q.val-18,by have ht := q.isLt; omega⟩
  have eqn : sub=q := Fin.ext (by change 18+q.val-18=q.val; omega)
  unfold engine
  dsimp only
  rw [dite_eq_right (show ¬ (varBank q).val < 4 by change ¬ 18+q.val < 4; omega),
    dite_eq_right (show ¬ (varBank q).val < 18 by change ¬ 18+q.val < 18; omega)]
  change branchAction varBank afterVar v (variablePart.transition sub sym v)=_
  rw [eqn]

def PathRun (w : TapeMachine.Word) (cap : Nat) (q : Sum Control Bool) (p x : Nat) (m : Memory)
    (r : Sum Control Bool) (dst y : Nat) (u : Memory) : Prop :=
  ∀ tm pk, x+1 ≤ pk → pk ≤ cap → ∃ t high, y+1 ≤ high ∧ high ≤ cap ∧
    travelRun engine w t (atCell q p x tm pk m)=atCell r dst y (tm+t) high u

theorem append_run {w : TapeMachine.Word} {cap p p' p'' x y z : Nat} {q r s : Sum Control Bool}
    {m u v : Memory} (a : PathRun w cap q p x m r p' y u) (b : PathRun w cap r p' y u s p'' z v) :
    PathRun w cap q p x m s p'' z v := by
  intro tm pk lo hi
  obtain ⟨t,h,l,k,one⟩ := a tm pk lo hi
  obtain ⟨n,h',l',k',two⟩ := b (tm+t) h l k
  refine ⟨t+n,h',l',k',?_⟩
  have path := (travel_add engine w t n (atCell q p x tm pk m)).trans
    ((congrArg (travelRun engine w n) one).trans two)
  exact path.trans (congrArg (fun clock => atCell s p'' z clock h' v) (Nat.add_assoc tm t n))

theorem token_move {w : TapeMachine.Word} {cap p x y : Nat} (q r : Control)
    (m u : Memory) (v : Option Bool) (dw : TapeMachine.Motion) (fit : p+1 ≤ w.length+1)
    (bound : y+1 ≤ cap) (dest : TapeMachine.shift x dw=y) (write : SearchCounter.put m x v=u)
    (rule : engine.transition q (TapeMachine.scanInput w p) (m x)=.move r v .right dw) :
    PathRun w cap (.inl q) p x m (.inl r) (p+1) y u := by
  intro tm pk _ old
  refine ⟨1,max pk (y+1),le_max_right _ _,max_le old bound,?_⟩
  rw [travel_one]
  change TapeMachine.perform w (atCell (.inl q) p x tm pk m)
    (engine.transition q (TapeMachine.scanInput w p) (m x))=_
  rw [rule]
  change atCell (.inl r) (min (p+1) (w.length+1)) (TapeMachine.shift x dw) (tm+1)
    (max pk (TapeMachine.shift x dw+1)) (SearchCounter.put m x v)=_
  rw [dest,write,min_eq_left fit]

theorem call_part (part : TapeMachine.Program) (bank : Fin part.states → Control) (exit : Bool → Sum Control Bool)
    (rule : ∀ q sym v, engine.transition (bank q) sym v=branchAction bank exit v (part.transition q sym v))
    (w : TapeMachine.Word) (cap p x dst y : Nat) (m u : Memory) (fit : p ≤ w.length+1)
    (select : engine.transition (0 : Control) (TapeMachine.scanInput w p) (m x)=
      .move (bank part.start) (m x) .stay .stay)
    (body : Segment part w cap p x m dst y u) :
    PathRun w cap (.inl 0) p x m (exit true) dst y u := by
  intro tm pk room old
  obtain ⟨v,z,lo,hi,run⟩ := body (tm+1) pk room old
  have first : TapeMachine.tick engine w (atCell (.inl (0 : Control)) p x tm pk m) =
      atCell (.inl (bank part.start)) p x (tm+1) pk m := by
    change TapeMachine.perform w _ (engine.transition (0 : Control) (TapeMachine.scanInput w p) (m x))=_
    rw [select]
    change atCell (.inl (bank part.start)) (min p (w.length+1)) x (tm+1) (max pk (x+1)) (SearchCounter.put m x (m x))=_
    rw [min_eq_left fit,max_eq_left room,SearchCounter.put_read]
  have linked := mapped_run part engine bank exit rule w v (beginAt part p x (tm+1) pk m) fit room
    (congrArg TapeMachine.Config.clock run)
  rw [run] at linked
  refine ⟨1+v,z,lo,hi,?_⟩
  have bodyRun : travelRun engine w v (atCell (.inl (bank part.start)) p x (tm+1) pk m) =
      atCell (exit true) dst y ((tm+1)+v) z u := linked
  have path := (travel_add engine w 1 v (atCell (.inl (0 : Control)) p x tm pk m)).trans
    ((congrArg (travelRun engine w v) first).trans bodyRun)
  exact path.trans (congrArg (fun clock => atCell (exit true) dst y clock z u) (Nat.add_assoc tm 1 v))

theorem bump (w : TapeMachine.Word) (pos cap c : Nat) (base : Memory) (bs : List Bool)
    (fit : pos ≤ w.length+1) (gate : base c=none) (edge : base (c+1+bs.length)=none)
    (yes : SearchCounter.more bs=true) (space : c+bs.length+2 ≤ cap) :
    Segment SearchCounter.machine w cap pos c (fillWord base (c+1) bs) pos c
      (fillWord base (c+1) (SearchCounter.successor bs)) := by
  let m := fillWord base (c+1) bs
  have ext (i : Nat) (h : i < c+1 ∨ c+1+bs.length ≤ i) : m i=base i := fill_outside bs base _ i h
  intro tm pk room old
  obtain ⟨u,run,out,keep⟩ := SearchCounter.counter_cycle w bs m c pos tm pk fit
    ((ext c (Or.inl (by omega))).trans gate) (fill_field bs base _ edge)
  have len := SearchCounter.successor_length bs
  have canon := set_digit_field (SearchCounter.successor bs) base u c out
    (by rw [len]; exact edge) (by intro i h; rw [len] at h; exact (keep i h).trans (ext i h))
  rw [← counter_agrees,yes,canon] at run
  exact ⟨2*SearchCounter.trailing bs+3,max pk (c+SearchCounter.trailing bs+2),
    room.trans (le_max_left _ _),max_le old (by have := SearchCounter.trailing_le bs; omega),run⟩

theorem pile_zeroField (base : Memory) (c k P h n : Nat) (L : Layout base c k P h) :
    SearchCounter.Field (pile base P n) (c+1) (List.replicate k false) := by
  have bound := L.space
  unfold rowStart at bound
  exact field_prefix base _ _ _ (fun i hi => ite_eq_right (by simp only [List.length_replicate] at hi; omega)) L.zero

theorem variable_part {base : Memory} {g : Nat} {vs : List (List Bool)} (lay : Bindings base g vs)
    (w : TapeMachine.Word) (k P h n pos cap : Nat) (bs : List Bool) (i : Fin vs.length)
    (L : Layout base (nearGuard g vs) k P h) (len : bs.length=k) (depth : n ≤ h)
    (width : (bitsAt vs i.val).length < k) (read : Reads w pos (varTokens i.val))
    (space : P+n+2 ≤ cap) :
    let c := nearGuard g vs
    Segment variablePart w cap pos (P+n+1) (imageTape base c P n bs)
      (pos+(varTokens i.val).length) (P+n+1) (imageTape base c P n (word (bitsAt vs i.val) bs)) := by
  let c := nearGuard g vs
  have bound := L.space
  change rowStart c k+2*k+1 < P at bound
  have gap := L.gap
  have fit : pos ≤ w.length+1 := by have := read.2.1; omega
  have after := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ pos fit read
  have low := bindings_agree (u:=pile base P n) lay (by
    intro j hj; change j ≤ c at hj; unfold rowStart at bound; exact ite_eq_right (by omega))
  have useVar := variable_run low w i bs pos cap read (by omega)
    (by rw [len]; exact pile_zeroField base c k P h n L)
    (by rw [len]; intro j lo hi
        have below : j < P := lt_of_le_of_lt hi L.space
        have untouched : pile base P n j=base j := ite_eq_right (by omega)
        exact untouched.trans (gap j lo below))
    (by rw [len]
        exact (Nat.succ_le_of_lt L.space).trans (by omega : P ≤ cap))
  have resultLen := (word_length (bitsAt vs i.val) bs (by omega)).trans len
  exact compose_segments fit (inward w pos cap c k P n _ (track_at base c k P h n L bs len depth) fit space)
    (compose_segments fit useVar (outward w _ cap c k P n _ (track_at base c k P h n L _ resultLen depth) after space))

theorem successor_part (base : Memory) (w : TapeMachine.Word) (c k P h n pos cap : Nat) (bs : List Bool)
    (L : Layout base c k P h) (len : bs.length=k) (depth : n ≤ h) (read : Reads w pos [.succ])
    (yes : SearchCounter.more bs=true) (space : P+n+2 ≤ cap) :
    Segment successorPart w cap pos (P+n+1) (imageTape base c P n bs)
      (pos+1) (P+n+1) (imageTape base c P n (SearchCounter.successor bs)) := by
  have bound := L.space
  unfold rowStart at bound
  have fit := read.2.1
  have startFit : pos ≤ w.length+1 := by omega
  have zero := pile_zeroField base c k P h n L
  have edge : pile base P n (c+1+bs.length)=none := by
    simpa only [len,List.length_replicate] using field_end _ (c+1) _ zero
  have count := bump w (pos+1) cap c (pile base P n) bs fit
    ((ite_eq_right (by omega) : pile base P n c=base c).trans L.gate) edge yes (by omega)
  have pass := scan_segment (Through.last (stop:=fun _ => true) .succ rfl) w cap pos c
    (imageTape base c P n bs) read
  exact compose_segments startFit (inward w pos cap c k P n _ (track_at base c k P h n L bs len depth) startFit space)
    (compose_segments startFit pass (compose_segments fit count (outward w (pos+1) cap c k P n _
      (track_at base c k P h n L _ ((SearchCounter.successor_length bs).trans len) depth) fit space)))

theorem image_as_pile (base : Memory) (c P n : Nat) (bs : List Bool) (lo : c+1+bs.length ≤ P) :
    imageTape base c P n bs=pile (fillWord base (c+1) bs) P n := filled_pile bs base c P n lo

theorem push_image (base : Memory) (c P n : Nat) (bs : List Bool) (lo : c+1+bs.length ≤ P) :
    SearchCounter.put (imageTape base c P n bs) (P+n+1) (some true)=imageTape base c P (n+1) bs := by
  rw [image_as_pile base c P n bs lo,image_as_pile base c P (n+1) bs lo]
  exact push_cell _ P n

theorem pop_image (w : TapeMachine.Word) (pos cap c k P h n : Nat) (base : Memory) (bs : List Bool)
    (L : Layout base c k P h) (len : bs.length=k) (depth : n+1 ≤ h)
    (fit : pos ≤ w.length+1) (space : P+n+3 ≤ cap) :
    PathRun w cap (.inl 1) pos (P+(n+1)+1) (imageTape base c P (n+1) bs)
      (.inl 0) pos (P+n+1) (imageTape base c P n bs) := by
  have bound := L.space
  unfold rowStart at bound
  let m := imageTape base c P (n+1) bs
  have prev : m (P+n+1)=some true :=
    (fill_outside bs (pile base P (n+1)) (c+1) (P+n+1) (Or.inr (by omega))).trans
      (ite_eq_left (by omega) : pile base P (n+1) (P+n+1)=some true)
  have one := readStep (p:=engine) (cap:=cap) fit (1 : Control) (2 : Control)
    (P+(n+1)+1) (P+n+1) m .left rfl (by change P+(n+1)+1-1=P+n+1; omega) (by omega)
  have erase : SearchCounter.put m (P+n+1) none=imageTape base c P n bs := by
    rw [show m=pile (fillWord base (c+1) bs) P (n+1) from image_as_pile _ _ _ _ _ (by omega),
      image_as_pile base c P n bs (by omega)]
    exact pop_cell _ P n ((fill_outside bs base (c+1) _ (by omega)).trans (L.blank _ (by omega) (by omega)))
  exact join one (putStep (p:=engine) (cap:=cap) fit (2 : Control) (0 : Control) _ _ m _ none .stay
    (by rw [prev]; rfl) rfl erase (by omega))

def envOf (vs : List (List Bool)) : Env vs.length := fun i => SearchCounter.number (bitsAt vs i.val)

/-- At the final leaf, state one still owes the caller one completion. The enclosing
addition consumes it before dispatching the right operand. -/
theorem visit_term {base : Memory} {g : Nat} {vs : List (List Bool)} (lay : Bindings base g vs)
    (w : TapeMachine.Word) (k P h cap : Nat) (L : Layout base (nearGuard g vs) k P h)
    (width : ∀ i : Fin vs.length, (bitsAt vs i.val).length < k) (space : P+h+2 ≤ cap)
    (t : Term vs.length) (pos n : Nat) (bs : List Bool) (len : bs.length=k)
    (read : Reads w pos (Encoding.encodeTerm t)) (depth : n+rise t ≤ h)
    (safe : SearchCounter.number bs+t.eval (envOf vs) < 2^k) :
    ∃ out : List Bool, out.length=k ∧ SearchCounter.number out=SearchCounter.number bs+t.eval (envOf vs) ∧
      PathRun w cap (.inl 0) pos (P+n+1) (imageTape base (nearGuard g vs) P n bs)
        (.inl 1) (pos+(Encoding.encodeTerm t).length) (P+n+1) (imageTape base (nearGuard g vs) P n out) := by
  let c := nearGuard g vs
  induction t generalizing pos n bs with
  | zero =>
    change n+0 ≤ h at depth
    exact ⟨bs,len,by change _=_+0; omega,token_move (cap:=cap) (0 : Control) (1 : Control)
      _ _ _ .stay read.2.1 (by omega) rfl (SearchCounter.put_read _ _) (by rw [read.1]; rfl)⟩
  | var i =>
    change n+0 ≤ h at depth
    have v := variable_part lay w k P h n pos cap bs i L len (by omega) (width i) read (by omega)
    have fit : pos ≤ w.length+1 := by have := read.2.1; omega
    have linked := call_part variablePart varBank afterVar var_rule w cap pos (P+n+1) _ _ _ _ fit
      (by rw [read.1]; rfl) v
    refine ⟨word (bitsAt vs i.val) bs,(word_length _ _ (by have := width i; omega)).trans len,?_,linked⟩
    apply word_value _ _ (by have := width i; omega)
    rw [len]; exact safe
  | succ t ih =>
    change SearchCounter.number bs+(t.eval (envOf vs)+1) < 2^k at safe
    change n+rise t ≤ h at depth
    have yes := (SearchCounter.more_iff bs).2 (by rw [len]; omega)
    have inc := successor_part base w c k P h n pos cap bs L len (by omega)
      (show Reads w pos [.succ] from ⟨read.1,read.2.1,trivial⟩) yes (by omega)
    have fit : pos ≤ w.length+1 := by have := read.2.1; omega
    have step := call_part successorPart succBank afterSucc succ_rule w cap pos (P+n+1) _ _ _ _ fit
      (by rw [read.1]; rfl) inc
    have num := (SearchCounter.increment_value bs).1 yes
    obtain ⟨out,hk,hv,path⟩ := ih (pos+1) n (SearchCounter.successor bs)
      ((SearchCounter.successor_length bs).trans len) read.2.2 depth (by omega)
    refine ⟨out,hk,by change _=SearchCounter.number bs+(t.eval (envOf vs)+1); omega,?_⟩
    have eqn : pos+(Encoding.encodeTerm (.succ t)).length=pos+1+(Encoding.encodeTerm t).length := by
      change pos+((Encoding.encodeTerm t).length+1)=_; omega
    rw [eqn]; exact append_run step path
  | add a b ia ib =>
    change n+max (rise a+1) (rise b) ≤ h at depth
    change SearchCounter.number bs+(a.eval (envOf vs)+b.eval (envOf vs)) < 2^k at safe
    let la := (Encoding.encodeTerm a).length
    let lb := (Encoding.encodeTerm b).length
    obtain ⟨tok,fit,rest⟩ := read
    obtain ⟨ra,rb⟩ := WordAdder.OperandStage.EqualityReader.SyntaxSkip.split_reads w
      (Encoding.encodeTerm a) (Encoding.encodeTerm b) (pos+1) rest
    have midFit := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ (pos+1) fit ra
    have layoutSpace := L.space
    change rowStart c k+2*k+1 < P at layoutSpace
    unfold rowStart at layoutSpace
    have first := token_move (w:=w) (cap:=cap) (p:=pos) (x:=P+n+1) (y:=P+(n+1)+1)
      (0 : Control) (0 : Control) _ _ (some true) .right fit (by omega)
      (by change P+n+1+1=P+(n+1)+1; omega) (push_image base c P n bs (by omega))
      (by rw [tok]; rfl)
    obtain ⟨left,ll,lv,lr⟩ := ia (pos+1) (n+1) bs len ra (by omega) (by omega)
    have pop := pop_image w (pos+1+la) cap c k P h n base left L ll (by omega) midFit (by omega)
    obtain ⟨out,ol,ov,orr⟩ := ib (pos+1+la) n left ll rb (by omega) (by omega)
    have eqn : pos+(Encoding.encodeTerm (.add a b)).length=pos+1+la+lb := by
      simp only [Encoding.encodeTerm,List.length_cons,List.length_append,la,lb]; omega
    refine ⟨out,ol,by change _=SearchCounter.number bs+(a.eval (envOf vs)+b.eval (envOf vs)); omega,?_⟩
    rw [eqn]
    exact append_run first (append_run lr (append_run pop orr))

theorem evaluate {base : Memory} {g : Nat} {vs : List (List Bool)} (lay : Bindings base g vs)
    (w : TapeMachine.Word) (t : Term vs.length) (pos k P tm pk : Nat) (bs : List Bool)
    (L : Layout base (nearGuard g vs) k P (rise t)) (len : bs.length=k)
    (width : ∀ i : Fin vs.length, (bitsAt vs i.val).length < k) (read : Reads w pos (Encoding.encodeTerm t))
    (fit : pos ≤ w.length+1) (room : nearGuard g vs+1 ≤ pk)
    (safe : SearchCounter.number bs+t.eval (envOf vs) < 2^k) :
    let c := nearGuard g vs
    ∃ ticks high, ∃ out : List Bool, out.length=k ∧ SearchCounter.number out=SearchCounter.number bs+t.eval (envOf vs) ∧
      high ≤ max pk (P+rise t+2) ∧ travelRun interpreter w ticks (beginAt interpreter pos c tm pk (fillWord base (c+1) bs))=
        atCell (.inr true) (pos+(Encoding.encodeTerm t).length) c (tm+ticks) high (fillWord base (c+1) out) := by
  let c := nearGuard g vs
  let cap := max pk (P+rise t+2)
  let dst := pos+(Encoding.encodeTerm t).length
  have space : P+rise t+2 ≤ cap := le_max_right _ _
  obtain ⟨out,sz,num,path⟩ := visit_term lay w k P (rise t) cap L width space t pos 0 bs len read (by omega) safe
  have endFit := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ pos fit read
  let u := imageTape base c P 0 out
  have tr := track_at base c k P (rise t) 0 L out sz (by omega)
  have bound := L.space
  change rowStart c k+2*k+1 < P at bound
  unfold rowStart at bound
  have mark : u P=some false :=
    (fill_outside out _ (c+1) P (by omega)).trans ((ite_eq_right (by omega) : pile base P 0 P=base P).trans L.marker)
  have one := readStep (p:=engine) (cap:=cap) endFit (1 : Control) (2 : Control) (P+1) P u .left rfl rfl (by omega)
  have two := readStep (p:=engine) (cap:=cap) endFit (2 : Control) (3 : Control) P (P+1) u .right
    (by rw [mark]; rfl) rfl (by omega)
  have last := haltStep (p:=engine) (w:=w) (pos:=dst) (cap:=cap) (3 : Control) (P+1) u rfl
  have stop : PathRun w cap (.inl 1) dst (P+1) u (.inr true) dst (P+1) u := join one (join two last)
  have core : Segment engine w cap pos (P+1) (imageTape base c P 0 bs) dst (P+1) u := append_run path stop
  have enter := outward w pos cap c k P 0 _ (track_at base c k P _ 0 L bs len (by omega)) fit (by omega)
  have back := inward w dst cap c k P 0 u tr endFit (by omega)
  have whole : Segment interpreter w cap pos c (imageTape base c P 0 bs)
      dst c (imageTape base c P 0 out) :=
    compose_segments fit enter (compose_segments fit core back)
  have emptyImage (digits : List Bool) :
      imageTape base c P 0 digits = fillWord base (c+1) digits :=
    congrArg (fun m => fillWord m (c+1) digits) (pile_empty base P)
  rw [emptyImage bs,emptyImage out] at whole
  obtain ⟨ticks,high,_,hi,run⟩ := whole tm pk room (le_max_left _ _)
  exact ⟨ticks,high,out,sz,num,hi,run⟩

/-- Start with the zero accumulator already present in the layout. The encoded term
length bounds the extra pending slots, independently of the assignment values. -/
theorem evaluate_zero {base : Memory} {g : Nat} {vs : List (List Bool)} (lay : Bindings base g vs)
    (w : TapeMachine.Word) (t : Term vs.length) (pos k P tm pk : Nat)
    (L : Layout base (nearGuard g vs) k P (rise t))
    (width : ∀ i : Fin vs.length, (bitsAt vs i.val).length < k) (read : Reads w pos (Encoding.encodeTerm t))
    (fit : pos ≤ w.length+1) (room : nearGuard g vs+1 ≤ pk) (safe : t.eval (envOf vs) < 2^k) :
    let c := nearGuard g vs
    ∃ ticks high, ∃ out : List Bool, out.length=k ∧ SearchCounter.number out=t.eval (envOf vs) ∧
      high ≤ max pk (P+(Encoding.encodeTerm t).length+1) ∧
      travelRun interpreter w ticks (beginAt interpreter pos c tm pk base)=
        atCell (.inr true) (pos+(Encoding.encodeTerm t).length) c (tm+ticks) high (fillWord base (c+1) out) := by
  let c := nearGuard g vs
  let zeros := List.replicate k false
  have identical : fillWord base (c+1) zeros=base :=
    (set_digit_field zeros base base c L.zero (field_end base (c+1) zeros L.zero) (fun _ _ => rfl)).symm
  have value0 : SearchCounter.number zeros=0 := SearchCounter.FieldInit.zeros_value k
  obtain ⟨ticks,high,out,len,val,peak,run⟩ := evaluate lay w t pos k P tm pk zeros L
    (by simp only [zeros,List.length_replicate]) width read fit room (by rw [value0,Nat.zero_add]; exact safe)
  have height := WordAdder.OperandStage.EqualityReader.SyntaxSkip.span_size
    (WordAdder.OperandStage.EqualityReader.SyntaxSkip.term_span t)
  change rise t < (Encoding.encodeTerm t).length at height
  rw [identical] at run
  exact ⟨ticks,high,out,len,by simpa only [value0,Nat.zero_add] using val,
    peak.trans (max_le_max_left _ (by omega)),run⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm
