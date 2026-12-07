module

public import PresburgerSearchInheritedFlag

/-! Append an inherited flag and return to the source occurrence. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn

/-- Rewind the input with the work head at the end of the staged payload.
Then cross the occupied payload, stopping on the blank just to its left. -/
def rewind : TapeMachine.Program where
  states := 2
  start := 0
  transition q s v :=
    if q.val = 0 then
      if s = .leftEnd then .move 1 v .stay .left else .move 0 v .left .stay
    else
      if v.isSome then .move 1 v .stay .left else .halt true

abbrev Leg (w : Word) (cap : Nat) (q : Fin 2) (p x : Nat) (m : Memory)
    (r : Fin 2) (dst y : Nat) :=
  FrameStack.Route rewind w cap (.inl q) p x m (.inl r) dst y m

private theorem walk {w : Word} {cap : Nat} (q r : Fin 2) (p x dst y : Nat) (m : Memory)
    (di dw : TapeMachine.Motion)
    (rule : rewind.transition q (TapeMachine.scanInput w p) (m x) = .move r (m x) di dw)
    (ip : TapeMachine.shift p di = dst) (wp : TapeMachine.shift x dw = y)
    (fit : dst ≤ w.length+1) (space : y+1 ≤ cap) : Leg w cap q p x m r dst y := by
  intro t h lo hi
  refine ⟨1,max h (y+1),le_max_right _ _,max_le hi space,?_⟩
  rw [travel_one]
  change TapeMachine.perform w _ (rewind.transition q (TapeMachine.scanInput w p) (m x)) = _
  rw [rule]
  change atCell _ (min (TapeMachine.shift p di) (w.length+1)) (TapeMachine.shift x dw)
    (t+1) (max h (TapeMachine.shift x dw+1)) (SearchCounter.put m x (m x)) = _
  rw [ip,wp,min_eq_left fit,SearchCounter.put_read]

private theorem back_input (w : Word) (p x cap : Nat) (m : Memory)
    (fit : p ≤ w.length+1) (space : x+1 ≤ cap) : Leg w cap 0 p x m 0 0 x := by
  induction p with
  | zero => intro t h lo hi; exact ⟨0,h,lo,hi,rfl⟩
  | succ p ih =>
    have seen := VariableHandoff.left_of_input w (p+1) (Nat.zero_lt_succ p)
    have first := walk (w:=w) (cap:=cap) 0 0 (p+1) x p x m .left .stay
      (by simp [rewind,seen]) rfl rfl (by omega) space
    exact FrameStack.follow first (ih (by omega))

private theorem back_bits (w : Word) (lo hi cap : Nat) (m : Memory) (ord : lo ≤ hi)
    (space : hi+1 ≤ cap) (full : ∀ j, lo < j → j ≤ hi → (m j).isSome=true) :
    Leg w cap 1 0 hi m 1 0 lo := by
  induction hi with
  | zero =>
    have eqn : lo = 0 := by omega
    subst lo
    intro t h low old; exact ⟨0,h,low,old,rfl⟩
  | succ k ih =>
    by_cases eqn : lo = k+1
    · subst lo
      intro t h low old; exact ⟨0,h,low,old,rfl⟩
    · have cell := full (k+1) (by omega) le_rfl
      have first := walk (w:=w) (cap:=cap) 1 1 0 (k+1) 0 k m .stay .left
        (by simp [rewind,cell]) rfl rfl (Nat.zero_le _) (by omega)
      exact FrameStack.follow first (ih (by omega) (by omega) (fun j a b => full j a (by omega)))

theorem rewind_run (w : Word) (p s d cap : Nat) (m : Memory)
    (fit : p ≤ w.length+1) (guardPosPositive : 0 < s) (positive : 0 < d) (space : s+d+1 ≤ cap)
    (full : ∀ i, s ≤ i → i < s+d → (m i).isSome=true) (blank : m (s-1)=none) :
    Service rewind w cap p (s+d) m 0 (s-1) m := by
  have home := back_input w p (s+d) cap m fit space
  have turn := walk (w:=w) (cap:=cap) 0 1 0 (s+d) 0 (s+d-1) m .stay .left
    rfl rfl rfl (Nat.zero_le _) (by omega)
  have cross := back_bits w (s-1) (s+d-1) cap m (by omega) (by omega)
    (fun i lo hi => full i (by omega) (by omega))
  apply FrameStack.follow home
  apply FrameStack.follow turn
  apply FrameStack.follow cross
  intro t h low old
  refine ⟨1,h,low,old,?_⟩
  rw [travel_one]
  change TapeMachine.perform w _ (rewind.transition (1 : Fin 2) _ (m (s-1))) = _
  rw [blank]
  rfl

/-- Replay finishes four cells before the payload. Enter the existing bit
copier at its forward scan, which stops at the first occupied cell. -/
def copyStage : TapeMachine.Program where
  states := 13
  start := (11 : Fin 13)
  transition := VariableAppend.compactor.transition

private theorem copy_ticks (w : Word) (n : Nat) (c : TapeMachine.Config 13) :
    travelRun copyStage w n c = travelRun VariableAppend.compactor w n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have same : TapeMachine.tick copyStage w c = TapeMachine.tick VariableAppend.compactor w c := by
      cases h : c.control <;> simp only [TapeMachine.tick,h] <;> rfl
    exact (congrArg (travelRun copyStage w n) same).trans (ih _)

theorem copy_staged (w : Word) (p a s cap : Nat) (base : Memory) (bs : List Bool)
    (fit : p ≤ w.length+1) (gap : a+5 ≤ s) (positive : 0 < bs.length) (space : s+bs.length+1 ≤ cap)
    (clear : ∀ z, a ≤ z → z ≤ s+bs.length → base z=none) :
    Service copyStage w cap p (s-4) (cursorTape base a s bs) p (a+bs.length) (deposit base a bs) := by
  cases bs with
  | nil => simp at positive
  | cons b bs =>
    let data := cursorTape base a s (b::bs)
    have sz : (b::bs).length=bs.length+1 := rfl
    have scan := VariableAppend.walk_right (w:=w) (cap:=cap) fit 11 data (s-4) s
      (by omega) (by omega) (by
        intro z lo hi
        have outside := deposit_out (SearchCounter.put base a (some true)) s z (b::bs) (Or.inl hi)
        have empty : data z = none := outside.trans (by
          simp [SearchCounter.put,show z ≠ a by omega,clear z (by omega) (by omega)])
        rw [empty]; rfl)
    have first : data s = some b := VariableAppend.first_bit _ _ _ _
    have enter := VariableAppend.pass (w:=w) (cap:=cap) fit 11 3 s s data .stay
      (by rw [first]; rfl) rfl (by omega)
    have copy := VariableAppend.copy_word (w:=w) (cap:=cap) fit a s base b bs
      (by omega) (by omega) (fun z lo hi => clear z lo (by omega))
    have path := FrameStack.follow scan (FrameStack.follow enter copy)
    intro t h low old
    obtain ⟨n,pk,lo,hi,run⟩ := path t h low old
    exact ⟨n,pk,lo,hi,(copy_ticks w n (atCell (.inl (11 : Fin 13)) p (s-4) t h data)).trans run⟩

def stage (a c L : Nat) := guardPos (a+1) c L
def saved (base : Memory) (a c : Nat) := markedTape (SearchCounter.put base a (some true)) (a+1) (a+1+c)

def finishReturn := sequence rewind (sequence (aux true) copyStage)
def wrapWriter (client : TapeMachine.Program) :=
  sequence (sequence VariableAppend.seed (aux false)) (sequence client finishReturn)
def writer := wrapWriter inheritedWriter

theorem writer_states : writer.states = 152 := rfl

/-- Record the starting input coordinate, allow the client to halt at any
legal input coordinate, and append its nonempty staged bit string at a.
The two position markers and the destination marker are all reclaimed. -/
theorem wrap_run (client : TapeMachine.Program) (w : Word) (off dst a cap : Nat) (base : Memory) (bs : List Bool)
    (inside : off < w.length) (dstFit : dst ≤ w.length+1) (positive : 0 < bs.length) :
    let c := off+1
    let s := stage a c w.length
    let tape := saved base a c
    s+bs.length+1 ≤ cap →
    (∀ z, a ≤ z → z ≤ s+bs.length → base z=none) →
    Service client w cap c s tape dst (s+bs.length) (deposit tape s bs) →
    Service (wrapWriter client) w cap c a base c (a+bs.length) (deposit base a bs) := by
  intro c s tape space clear body
  let b := a+1+c
  let mark := SearchCounter.put base a (some true)
  let data := cursorTape base a s bs
  let dirty := markedTape data (a+1) b
  have coord : c=off+1 := rfl
  have dims : s=b+w.length+2 := rfl
  have dist : b=a+1+c := rfl
  have gap : a+5 ≤ s := by omega
  have fit : c ≤ w.length+1 := by omega
  have init := VariableAppend.seed_run (w:=w) (cap:=cap) a base fit (by omega)
  have save := record_cut w (a+1) off cap mark fit (by change s+1 ≤ cap; omega) (by
    intro z lo hi
    change z ≤ s at hi
    simp [mark,SearchCounter.put,show z ≠ a by omega,clear z (by omega) (by omega)])
  have setup : Service (sequence VariableAppend.seed (aux false)) w cap c a base c s tape :=
    join_service fit init save
  have written : deposit tape s bs = dirty :=
    deposit_marks mark (a+1) b s bs (by omega) (by omega)
  rw [written] at body
  have gapClear (z : Nat) (lo : a+1 ≤ z) (hi : z < s) : data z = none := by
    change deposit mark s bs z = none
    rw [deposit_out mark s z bs (Or.inl hi)]
    simp [mark,SearchCounter.put,show z ≠ a by omega,clear z (by omega) (by omega)]
  have full (z : Nat) (lo : s ≤ z) (hi : z < s+bs.length) : (dirty z).isSome=true := by
    change (markedTape data (a+1) b z).isSome=true
    rw [mark_else data (a+1) b z (by omega) (by omega)]
    exact deposit_full mark s z bs lo hi
  have guardCell : dirty (s-1) = none :=
    (mark_else data (a+1) b (s-1) (by omega) (by omega)).trans (gapClear _ (by omega) (by omega))
  have back := rewind_run w dst s bs.length cap dirty dstFit (by omega) positive space full guardCell
  have atStart : (data s).isSome=true := deposit_full mark s s bs le_rfl (by omega)
  have play := replay (w:=w) (cap:=cap) true (a+1) b (s-1) s data
    (by omega) (by omega) (by omega) (by omega) (by omega) gapClear atStart
  change Service (aux true) w cap 0 (s-1) dirty (b-(a+1)) (s-4) data at play
  rw [show b-(a+1)=c by omega] at play
  have copy := copy_staged w c a s cap base bs fit gap positive space clear
  have endRun : Service finishReturn w cap dst (s+bs.length) dirty c (a+bs.length) (deposit base a bs) :=
    join_service dstFit back (join_service (Nat.zero_le _) play copy)
  exact join_service fit setup (join_service fit body endRun)

def localBound (a off L d : Nat) := stage a (off+1) L + max off d + 1
def globalBound (a L : Nat) := a + 10*L + 20

theorem bits_positive (f : SourceFlag) : 0 < (ScanWriter.bits (flagWord f)).length := by
  cases f with
  | root => decide
  | slot pre owner post older =>
    rw [ScanWriter.bits_length]
    simp [flagWord,addressWord,List.length_append]

private theorem legal_owner (w : Word) (f : SourceFlag) (valid : Spec w f) : place f ≤ w.length+1 := by
  cases f with
  | root => exact Nat.zero_le _
  | slot pre tok post b =>
    obtain ⟨eqn,_,_⟩ := valid
    change pre.length+1 ≤ w.length+1
    rw [eqn,List.length_append]; omega

theorem restored_at_cut (ss : List Side) (ts : Word) (a cap : Nat) (base : Memory)
    (present : 0 < ts.length) :
    let w := before ss++ts
    let off := (before ss).length
    let bs := ScanWriter.bits (flagWord (resolve ss ts))
    let need := localBound a off w.length bs.length
    need ≤ cap → (∀ z, a ≤ z → z < need → base z=none) →
    Service writer w cap (off+1) a base (off+1) (a+bs.length) (deposit base a bs) := by
  intro w off bs need room clear
  let c := off+1
  let s := stage a c w.length
  let tape := saved base a c
  have size : w.length = off+ts.length := List.length_append
  have inside : off < w.length := by omega
  have dims : s=a+1+c+w.length+2 := rfl
  have cost : need = s+max off bs.length+1 := rfl
  have scanRoom := le_max_left off bs.length
  have bitRoom := le_max_right off bs.length
  have vacant (i : Nat) (lo : s ≤ i) (hi : i < need) : tape i = none := by
    change markedTape (SearchCounter.put base a (some true)) (a+1) (a+1+c) i = none
    rw [mark_else _ _ _ i (by omega) (by omega)]
    simp [SearchCounter.put,show i ≠ a by omega,clear i (by omega) hi]
  have body := append_inherited ss ts s cap tape (by change s+max off bs.length+1 ≤ cap; omega)
    (by intro j hj; apply vacant <;> omega)
    (by intro j lo hi; apply vacant j lo; change j < s+bs.length at hi; omega)
  have payloadRoom : s+bs.length+1 ≤ need :=
    Nat.add_le_add_right (Nat.add_le_add_left bitRoom s) 1
  have clearPayload (z : Nat) (lo : a ≤ z) (hi : z ≤ s+bs.length) : base z = none :=
    clear z lo (lt_of_lt_of_le (Nat.lt_succ_of_le hi) payloadRoom)
  exact wrap_run inheritedWriter w off (place (resolve ss ts)) a cap base bs inside
    (legal_owner _ _ (resolved_slot ss ts)) (bits_positive _) (payloadRoom.trans room)
    clearPayload body

theorem local_bound (ss : List Side) (ts : Word) (a : Nat) (present : 0 < ts.length) :
    let w := before ss++ts
    let off := (before ss).length
    let d := (ScanWriter.bits (flagWord (resolve ss ts))).length
    localBound a off w.length d ≤ globalBound a w.length := by
  intro w off d
  have size : w.length = off+ts.length := List.length_append
  have out := emitted_size w _ (resolved_slot ss ts)
  change d ≤ 8*w.length+16 at out
  unfold localBound stage guardPos globalBound
  omega

theorem write_at_child {w : Word} {n : Nat} {f : Original.Syntax n} {ss : List Side} {tail : Word}
    (v : Visit w f ss tail) (a cap : Nat) (base : Memory) :
    let ts := Encoding.encodeFormula f++tail
    let bs := ScanWriter.bits (flagWord (resolve ss ts))
    let c := (before ss).length+1
    globalBound a w.length ≤ cap →
    (∀ z, a ≤ z → z < globalBound a w.length → base z=none) →
    Service writer w cap c a base c (a+bs.length) (deposit base a bs) := by
  intro ts bs c room clear
  have nonzero : 0 < (Encoding.encodeFormula f).length := by cases f <;> exact Nat.zero_lt_succ _
  have present : 0 < ts.length := by change 0 < (Encoding.encodeFormula f++tail).length; rw [List.length_append]; omega
  have split : w = before ss++ts := visit_split v
  rw [split] at room clear ⊢
  have lim := local_bound ss ts a present
  exact restored_at_cut ss ts a cap base present (lim.trans room)
    (fun z lo hi => clear z lo (lt_of_lt_of_le hi lim))

theorem append_after {w : Word} {n : Nat} {f : Original.Syntax n} {ss : List Side} {tail : Word}
    (v : Visit w f ss tail) (start cap : Nat) (base : Memory) (prior : List Bool) :
    let a := start+prior.length
    let bs := ScanWriter.bits (flagWord (resolve ss (Encoding.encodeFormula f++tail)))
    let c := (before ss).length+1
    globalBound a w.length ≤ cap →
    (∀ z, a ≤ z → z < globalBound a w.length → base z=none) →
    Service writer w cap c a (deposit base start prior) c (a+bs.length)
      (deposit base start (prior++bs)) := by
  intro a bs c room clear
  rw [deposit_append]
  exact write_at_child v a cap (deposit base start prior) room
    (fun z lo hi => (deposit_out base start z prior (Or.inr lo)).trans (clear z lo hi))

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn
