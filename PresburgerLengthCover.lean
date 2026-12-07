module

public import PresburgerPhysicalRun

/-! A finite family of padded reductions reaching every target length from the intercept onwards. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover

def stride (p : TapeMachine.Program) := Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.slope p
def offset (p : TapeMachine.Program) := Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.intercept p

theorem stride_pos (p : TapeMachine.Program) : 0 < stride p := by
  unfold stride Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.slope
  omega

def lengthAt (p : TapeMachine.Program) (r L : Nat) :=
  stride p * L + (offset p + r)

/-- The quotient chooses a source length, and the remainder chooses one member of the family. -/
theorem cover (p : TapeMachine.Program) (N : Nat) (large : offset p ≤ N) :
    ∃ r : Fin (stride p), lengthAt p r.val ((N-offset p)/stride p) = N := by
  let d := N-offset p
  refine ⟨⟨d % stride p, Nat.mod_lt _ (stride_pos p)⟩, ?_⟩
  have parts := Nat.mod_add_div d (stride p)
  change stride p * (d / stride p) + (offset p + d % stride p) = N
  have rotate (x y z : Nat) : x + (y + z) = (z + x) + y :=
    ((Nat.add_assoc x y z).symm.trans (Nat.add_comm (x+y) z)).trans
      (Nat.add_assoc z x y).symm
  calc
    _ = (d % stride p + stride p * (d / stride p)) + offset p :=
      rotate (stride p * (d / stride p)) (offset p) (d % stride p)
    _ = d + offset p := congrArg (fun k => k + offset p) parts
    _ = N := Nat.sub_add_cancel large

def schedule (p : TapeMachine.Program) (neg : Bool) (r : Nat) : Schedule :=
  padded (baseSchedule p neg) (stride p) (offset p+r)

theorem fits_offset (p : TapeMachine.Program) (neg : Bool) (r : Nat) :
    Fits (baseSchedule p neg) (stride p) (offset p+r) := by
  intro w
  have h := reduction_fits p neg w
  change (output (baseSchedule p neg) w).length ≤ stride p*w.length+offset p at h
  omega

def sentence (p : TapeMachine.Program) (neg : Bool) (r : Nat) (src : TapeMachine.Word) :=
  Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.reduction p src neg (lengthAt p r src.length)

theorem word_eq (p : TapeMachine.Program) (neg : Bool) (r : Nat) (src : TapeMachine.Word) :
    output (schedule p neg r) src = Encoding.encodeFormula (sentence p neg r src) := by
  rw [schedule,padded_output _ _ _ (fits_offset p neg r),base_word]
  exact (quantify_word (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.query p src neg) _ 0).symm

theorem word_length (p : TapeMachine.Program) (neg : Bool) (r : Nat) (src : TapeMachine.Word) :
    (Encoding.encodeFormula (sentence p neg r src)).length = lengthAt p r src.length := by
  apply Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.reduction_length
  change stride p * src.length + offset p ≤ stride p * src.length + (offset p+r)
  omega

theorem rewinds (p : TapeMachine.Program) (neg : Bool) (r : Nat) :
    (schedule p neg r).passes.length = historyCost p + 1 := by
  simp only [schedule, padded, beforePass, List.length_cons, baseSchedule, history_count]

def writeTime (p : TapeMachine.Program) (r L : Nat) :=
  ticksFor (historyCost p+1) L (lengthAt p r L)

theorem written (p : TapeMachine.Program) (neg : Bool) (r : Nat) (src : TapeMachine.Word) :
    TapeMachine.after (DispatchWriter.program (schedule p neg r)) src (writeTime p r src.length) =
      view (.inr true) (src.length+1) (bits (Encoding.encodeFormula (sentence p neg r src)))
        (writeTime p r src.length) := by
  have h := word_eq p neg r src
  unfold output at h
  simpa only [duration_exact,h,word_length,rewinds,writeTime,ticksFor] using
    schedule_run (schedule p neg r) src

def prep (p : TapeMachine.Program) (r L : Nat) :=
  writeTime p r L + 4*lengthAt p r L + 3

theorem prep_cost (p : TapeMachine.Program) (r L : Nat) :
    prep p r L = MarkedWriter.prepTime p L + 8*r := by
  unfold prep writeTime lengthAt stride offset MarkedWriter.prepTime exactTime ticksFor Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.outputLength
  ring

def initializer (p : TapeMachine.Program) (neg : Bool) (r : Nat) :=
  MarkedWriter.machine (DispatchWriter.program (schedule p neg r))

theorem prepared (p : TapeMachine.Program) (neg : Bool) (r : Nat) (src : TapeMachine.Word) :
    let w := Encoding.encodeFormula (sentence p neg r src)
    TapeMachine.after (initializer p neg r) src (prep p r src.length) =
      MarkedWriter.snap (.inr true) (src.length+1) (2*workBase w.length) (prep p r src.length)
        (marked 0 (workBase w.length) (image (bits w))) := by
  dsimp only
  have h := MarkedWriter.completed (DispatchWriter.program (schedule p neg r)) (MarkedWriter.schedule_forward _) src
    (writeTime p r src.length) (src.length+1) (bits (Encoding.encodeFormula (sentence p neg r src)))
    (written p neg r src)
  simp only [bits_length] at h
  have posEq (n : Nat) : 2*(4*n)+2 = 2*workBase n := by unfold workBase; omega
  have timeEq : writeTime p r src.length + 4*(Encoding.encodeFormula (sentence p neg r src)).length + 3 =
      prep p r src.length := congrArg (fun n => writeTime p r src.length+4*n+3) (word_length p neg r src)
  simpa only [posEq,timeEq,initializer,workBase] using h

def combined (source decider : TapeMachine.Program) (neg : Bool) (r : Nat) : TapeMachine.Program :=
  sequence (initializer source neg r) (machine decider)

def encodedWord (source : TapeMachine.Program) (neg : Bool) (r : Nat) (src : TapeMachine.Word) : TapeMachine.Word :=
  Encoding.encodeFormula (sentence source neg r src)

theorem combined_entry (source p : TapeMachine.Program) (neg : Bool) (r : Nat) (src : TapeMachine.Word) :
    let a := initializer source neg r
    let w := encodedWord source neg r src
    let start := prep source r src.length
    TapeMachine.after (combined source p neg r) src start = liftConfig (simState a.states)
      (snapshot p w (TapeMachine.initial p) (src.length+1) start (highWater p w 0)) := by
  let a := initializer source neg r
  let w := encodedWord source neg r src
  let start := prep source r src.length
  have initialTape : TapeMachine.after a src start =
      MarkedWriter.snap (.inr true) (src.length+1) (2*workBase w.length) start
        (marked 0 (workBase w.length) (image (bits w))) := prepared source neg r src
  have clock : (TapeMachine.after a src start).clock=start := congrArg TapeMachine.Config.clock initialTape
  have enter := writer_prefix a (machine p) src start clock
  rw [initialTape] at enter
  have mem : splitMemory w (fun _ => none)=image (bits w) := initial_image w
  let ctl : Sum (Fin (a.states+capacity p.states)) Bool := .inl (simState a.states (machine p).start)
  change TapeMachine.after (combined source p neg r) src start =
    atCell ctl (src.length+1) (2*workBase w.length) start (2*workBase w.length+1)
      (marked 0 (workBase w.length) (splitMemory w (fun _ => none)))
  rw [mem]
  exact enter

theorem combined_run (source p : TapeMachine.Program) (neg : Bool) (r : Nat) (src : TapeMachine.Word) (t : Nat) :
    let a := initializer source neg r
    let w := encodedWord source neg r src
    let start := prep source r src.length
    let total := start+elapsed p w t
    TapeMachine.after (combined source p neg r) src total =
      liftConfig (simState a.states) (snapshot p w (TapeMachine.after p w t) (src.length+1) total (highWater p w t)) := by
  let a := initializer source neg r
  let w := encodedWord source neg r src
  let start := prep source r src.length
  have path := run_correct p w src (src.length+1) start t (Nat.le_refl _)
  have whole := suffix a p src start (elapsed p w t)
    (snapshot p w (TapeMachine.initial p) (src.length+1) start (highWater p w 0)) (combined_entry source p neg r src)
  exact whole.trans (congrArg (liftConfig (simState a.states)) path)

theorem combined_halts (source p : TapeMachine.Program) (neg : Bool) (r : Nat) (src : TapeMachine.Word)
    (ans : Bool) (t s : Nat) (h : TapeMachine.Halts p (encodedWord source neg r src) ans t s) :
    let w := encodedWord source neg r src
    let start := prep source r src.length
    ∃ time space, TapeMachine.Halts (combined source p neg r) src ans time space ∧
      time ≤ start+t*(4*(workBase w.length+s)+45) ∧ space≤2*(workBase w.length+s) := by
  let w := encodedWord source neg r src
  let a := initializer source neg r
  let start := prep source r src.length
  let total := start+elapsed p w t
  let pk := highWater p w t
  have hc : (TapeMachine.after p w t).control=.inr ans := h.1
  have hs : (TapeMachine.after p w t).peak=s := h.2.2
  have space (i : Nat) (hi : i ≤ t) : (TapeMachine.after p w i).workPos+1 ≤ s := by
    rw [←hs]
    exact TapeMachine.head_below_peak p w t i hi
  refine ⟨total,pk,?_,Nat.add_le_add_left (elapsed_bound p w t s space) start,peak_bound p w t s space⟩
  have path := combined_run source p neg r src t
  change TapeMachine.after (combined source p neg r) src total =
    liftConfig (simState a.states) (snapshot p w (TapeMachine.after p w t) (src.length+1) total pk) at path
  unfold TapeMachine.Halts
  rw [path]
  refine ⟨?_,rfl,rfl⟩
  change ((TapeMachine.after p w t).control.map
    (fun q => packReg (ready q (decide ((TapeMachine.after p w t).inputPos=0)))) id).map (simState a.states) id = .inr ans
  simp [hc]
/-- A decider guarantee at the exact padded length gives a time bound for a
single machine starting on the source word, including writing and simulation. -/
theorem bounded_reduction (source p : TapeMachine.Program) (neg : Bool) (r : Nat) (src : TapeMachine.Word)
    (T : Nat) (correct : TapeMachine.CorrectOnSentences p)
    (fast : ∀ A : Original.Syntax 0, (Encoding.encodeFormula A).length =
      lengthAt source r src.length →
      ∃ ans t s, TapeMachine.Halts p (Encoding.encodeFormula A) ans t s ∧ t≤T) :
    let N := lengthAt source r src.length
    ∃ ans time space, TapeMachine.Halts (combined source p neg r) src ans time space ∧
      (ans=true ↔ Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.sourceAnswer source src neg) ∧
      time≤prep source r src.length+T*(4*(workBase N+(T+1))+45) ∧
      space≤2*(workBase N+(T+1)) := by
  let A := sentence source neg r src
  let w := encodedWord source neg r src
  obtain ⟨ans,t,s,out,ht⟩ := fast A (word_length source neg r src)
  have hn := word_length source neg r src
  change w.length=_ at hn
  have hs : s≤T+1 := by
    have bound := (TapeMachine.after_within p w t).2.2
    have timeEq : (TapeMachine.after p w t).clock=t := out.2.1
    have spaceEq : (TapeMachine.after p w t).peak=s := out.2.2
    omega
  obtain ⟨time,space,h,bt,bs⟩ := combined_halts source p neg r src ans t s out
  change time≤prep source r src.length+t*(4*(workBase w.length+s)+45) at bt
  change space≤2*(workBase w.length+s) at bs
  rw [hn] at bt bs
  refine ⟨ans,time,space,h,(correct.2 A ans t s out).trans
    (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.reduction_correct source src neg _),?_,?_⟩
  · exact bt.trans (Nat.add_le_add_left (Nat.mul_le_mul ht (by omega)) _)
  · omega


/-- For a fixed source program the family is indexed by Fin (stride source).
Its member depends on the target length, and works for every word of the quotient length. -/
theorem every_length (source p : TapeMachine.Program) (neg : Bool) (N T : Nat)
    (large : offset source ≤ N) (correct : TapeMachine.CorrectOnSentences p)
    (fast : ∀ A : Original.Syntax 0, (Encoding.encodeFormula A).length = N →
      ∃ ans t s, TapeMachine.Halts p (Encoding.encodeFormula A) ans t s ∧ t ≤ T) :
    ∃ r : Fin (stride source), ∀ src : TapeMachine.Word, src.length = (N-offset source)/stride source →
      (Encoding.encodeFormula (sentence source neg r.val src)).length = N ∧
      ∃ ans time space, TapeMachine.Halts (combined source p neg r.val) src ans time space ∧
        (ans=true ↔ Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.sourceAnswer source src neg) ∧
        time ≤ prep source r.val src.length + T*(4*(workBase N+(T+1))+45) ∧
        space ≤ 2*(workBase N+(T+1)) := by
  obtain ⟨r,hr⟩ := cover source N large
  refine ⟨r, ?_⟩
  intro src hs
  have hn : lengthAt source r.val src.length = N :=
    (congrArg (lengthAt source r.val) hs).trans hr
  refine ⟨(word_length source neg r.val src).trans hn, ?_⟩
  have result := bounded_reduction source p neg r.val src T correct
    (fun A hA => fast A (hA.trans hn))
  dsimp only at result
  rw [hn] at result
  exact result

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover
