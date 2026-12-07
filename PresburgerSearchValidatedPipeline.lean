module

public import PresburgerSearchGeneralScope

/-! Restore and hand off from closed-formula validation. A bidirectional
preprocessor may use scratch before delivering a marked compact input. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline

def onClosed (p : TapeMachine.Program) : Bool → Sum (Fin (16+p.states)) Bool
  | false => .inr false
  | true => .inl (simState 16 p.start)

def closedGuard (p : TapeMachine.Program) : TapeMachine.Program where
  states := 16+p.states
  start := writerState p.states validator.start
  transition q sym v :=
    if h : q.val < 16 then
      branchAction (writerState p.states) (onClosed p) v (validator.transition ⟨q.val,h⟩ sym v)
    else
      let u : Fin p.states := ⟨q.val-16,by have bound := q.isLt; omega⟩
      branchAction (simState 16) Sum.inr v (p.transition u sym v)

theorem validator_rule (p : TapeMachine.Program) (q : Fin 16) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (closedGuard p).transition (writerState p.states q) sym v =
      branchAction (writerState p.states) (onClosed p) v (validator.transition q sym v) := by
  rcases q with ⟨j,hj⟩
  simp only [closedGuard,writerState,dite_eq_left hj]; rfl

theorem body_rule (p : TapeMachine.Program) (q : Fin p.states) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (closedGuard p).transition (simState 16 q) sym v =
      branchAction (simState 16) Sum.inr v (p.transition q sym v) := by
  have miss : ¬ (simState 16 q).val < 16 := by change ¬ 16+q.val < 16; omega
  let u : Fin p.states := ⟨16+q.val-16,by have lim := q.isLt; omega⟩
  have same : u=q := Fin.ext (by change 16+q.val-16=q.val; omega)
  unfold closedGuard
  dsimp only
  rw [dite_eq_right miss]
  change branchAction _ _ v (p.transition u sym v)=_
  rw [same]

theorem validator_image (p : TapeMachine.Program) (w : TapeMachine.Word) (t : Nat)
    (clock : (TapeMachine.after validator w t).clock=t) :
    travelRun (closedGuard p) w t (TapeMachine.initial (closedGuard p)) =
      mapped (writerState p.states) (onClosed p) (TapeMachine.after validator w t) := by
  have timing : (travelRun validator w t (TapeMachine.initial validator)).clock=0+t := by
    simpa only [initial_run,Nat.zero_add] using clock
  have run := mapped_run validator (closedGuard p) (writerState p.states) (onClosed p)
    (validator_rule p) w t (TapeMachine.initial validator) (Nat.zero_le _) (le_refl 1) timing
  rw [← initial_run validator w t]
  exact run

theorem reject_invalid (p : TapeMachine.Program) (w : TapeMachine.Word)
    (bad : ¬ Encoding.WellFormed 0 w) :
    ∃ t h, TapeMachine.Halts (closedGuard p) w false t h ∧ h ≤ w.length+2 := by
  obtain ⟨t,h,b,halt,lim,truth⟩ := validate_closed w
  have no : b=false := by
    cases b with
    | false => rfl
    | true => exact False.elim (bad (truth.mp rfl))
  subst b
  obtain ⟨ctl,clock,peak⟩ := halt
  have run := validator_image p w t clock
  rw [initial_run] at run
  have rejected (c : TapeMachine.Config validator.states) (hc : c.control = .inr false) :
      (mapped (writerState p.states) (onClosed p) c).control = .inr false := by
    rcases c with ⟨state,pos,x,m,tm,pk⟩
    obtain rfl : state = Sum.inr false := hc
    rfl
  refine ⟨t,h,?_,lim⟩
  refine ⟨?_,?_,?_⟩
  · exact (congrArg TapeMachine.Config.control run).trans (rejected (TapeMachine.after validator w t) ctl)
  · exact (congrArg TapeMachine.Config.clock run).trans clock
  · exact (congrArg TapeMachine.Config.peak run).trans peak

theorem accept_client (p : TapeMachine.Program) (w : TapeMachine.Word) (valid : Encoding.WellFormed 0 w)
    (d z : Nat) (ans : Bool) (body : TapeMachine.Halts p w ans d z) :
    ∃ t h, h ≤ w.length+2 ∧ TapeMachine.Halts (closedGuard p) w ans (t+d) (max h z) := by
  obtain ⟨t,h,small,clean⟩ := restored_closed w valid
  have run := validator_image p w t (congrArg TapeMachine.Config.clock clean)
  rw [clean] at run
  change travelRun (closedGuard p) w t (TapeMachine.initial (closedGuard p)) =
    atCell (onClosed p true) 0 0 t h PrenexShape.blank at run
  have safe := run_room (closedGuard p) w t (TapeMachine.initial (closedGuard p)) (le_refl 1)
  rw [run] at safe
  have one : 1 ≤ h := safe
  let first := offset t h (TapeMachine.initial p)
  have start : mapped (simState 16) (Sum.inr : Bool → Sum (Fin (16+p.states)) Bool) first =
      atCell (onClosed p true) 0 0 t h PrenexShape.blank := by
    change atCell (onClosed p true) 0 0 (t+0) (max h 1) PrenexShape.blank =
      atCell (onClosed p true) 0 0 t h PrenexShape.blank
    rw [Nat.add_zero,max_eq_left one]
  have tailRun : travelRun p w d first=offset t h (TapeMachine.after p w d) := by
    rw [show first=offset t h (TapeMachine.initial p) from rfl,offset_run,initial_run]
  obtain ⟨control,clock,peak⟩ := body
  have timing : (travelRun p w d first).clock=first.clock+d := by
    rw [tailRun]
    change t+(TapeMachine.after p w d).clock=(t+0)+d
    simp only [clock,Nat.add_zero]
  have lifted := mapped_run p (closedGuard p) (simState 16) Sum.inr (body_rule p)
    w d first (Nat.zero_le _) (show 1 ≤ max h 1 from le_max_right _ _) timing
  let embed : TapeMachine.Config p.states → TapeMachine.Config (closedGuard p).states :=
    mapped (simState 16) Sum.inr
  have handoff : travelRun (closedGuard p) w t (TapeMachine.initial (closedGuard p)) = embed first :=
    run.trans start.symm
  have service : travelRun (closedGuard p) w d (embed first) =
      embed (offset t h (TapeMachine.after p w d)) :=
    lifted.trans (congrArg embed tailRun)
  have combined := travel_add (closedGuard p) w t d (TapeMachine.initial (closedGuard p))
  have finish : TapeMachine.after (closedGuard p) w (t+d) =
      embed (offset t h (TapeMachine.after p w d)) :=
    (initial_run (closedGuard p) w (t+d)).symm.trans
      (combined.trans ((congrArg (travelRun (closedGuard p) w d) handoff).trans service))
  have terminal (c : TapeMachine.Config p.states) (hc : c.control = .inr ans) :
      (embed (offset t h c)).control = .inr ans := by
    rcases c with ⟨ctl,pos,x,tape,tm,pk⟩
    obtain rfl : ctl = Sum.inr ans := hc
    rfl
  refine ⟨t,h,small,?_,?_,?_⟩
  · exact (congrArg TapeMachine.Config.control finish).trans (terminal (TapeMachine.after p w d) control)
  · exact (congrArg TapeMachine.Config.clock finish).trans (congrArg (fun n : Nat => t+n) clock)
  · exact (congrArg TapeMachine.Config.peak finish).trans (congrArg (max h) peak)

/-- The preprocessor has erased scratch and installed the two physical head markers.
Its incoming high-water mark is kept separately from the final head address. -/
def ImageReady (a : TapeMachine.Program) (src dst : TapeMachine.Word) (time pos high : Nat) : Prop :=
  TapeMachine.after a src time = atCell (.inr true) pos (2*workBase dst.length) time high
    (HeadShuttle.marked 0 (workBase dst.length) (splitMemory dst (fun _ => none)))

def withReader (a reader : TapeMachine.Program) := PhysicalRun.sequence a (Controller.machine reader)

theorem offset_controller (p : TapeMachine.Program) (src : TapeMachine.Word) (high n : Nat)
    (c : TapeMachine.Config (Controller.capacity p.states)) :
    Controller.run p src n (offset 0 high c) = offset 0 high (Controller.run p src n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    change Controller.run p src n (TapeMachine.tick (Controller.machine p) src (offset 0 high c)) =
      offset 0 high (Controller.run p src n (TapeMachine.tick (Controller.machine p) src c))
    have step := offset_step (Controller.machine p) src 0 high c
    exact (congrArg (Controller.run p src n) step).trans (ih (TapeMachine.tick (Controller.machine p) src c))

theorem image_handoff (a p : TapeMachine.Program) (src dst : TapeMachine.Word)
    (k pos h steps : Nat) (ready : ImageReady a src dst k pos h) :
    let time := k+PhysicalRun.elapsed p dst steps
    TapeMachine.after (withReader a p) src time =
      Controller.liftConfig (simState a.states)
        (offset 0 h (PhysicalRun.snapshot p dst (TapeMachine.after p dst steps) pos time
          (PhysicalRun.highWater p dst steps))) := by
  unfold ImageReady at ready
  have room := TapeMachine.after_within a src k
  rw [ready] at room
  have inside : pos ≤ src.length+1 := room.1
  have touched : 2*workBase dst.length+1 ≤ h := room.2.1
  have enter := PhysicalRun.writer_prefix a (Controller.machine p) src k (congrArg TapeMachine.Config.clock ready)
  rw [ready] at enter
  let first := PhysicalRun.snapshot p dst (TapeMachine.initial p) pos k (PhysicalRun.highWater p dst 0)
  have start : TapeMachine.after (withReader a p) src k =
      Controller.liftConfig (simState a.states) (offset 0 h first) := by
    change TapeMachine.after (withReader a p) src k = atCell
      (.inl (simState a.states (Controller.machine p).start)) pos (2*workBase dst.length) (0+k)
      (max h (2*workBase dst.length+1)) (HeadShuttle.marked 0 (workBase dst.length) (splitMemory dst (fun _ => none)))
    rw [Nat.zero_add,max_eq_left touched]
    exact enter
  have run := PhysicalRun.suffix a p src k (PhysicalRun.elapsed p dst steps) (offset 0 h first) start
  rw [offset_controller] at run
  have path := PhysicalRun.run_correct p dst src pos k steps inside
  change Controller.run p src (PhysicalRun.elapsed p dst steps) first = _ at path
  rw [path] at run
  exact run

theorem image_cost (a p : TapeMachine.Program) (src dst : TapeMachine.Word)
    (k pos h steps z : Nat) (b : Bool) (ready : ImageReady a src dst k pos h)
    (halt : TapeMachine.Halts p dst b steps z) :
    ∃ t peak, TapeMachine.Halts (withReader a p) src b t peak ∧
      peak ≤ max h (2*(workBase dst.length+z)) := by
  have space (i : Nat) (hi : i ≤ steps) : (TapeMachine.after p dst i).workPos+1 ≤ z := by
    rw [← halt.2.2]
    exact TapeMachine.head_below_peak p dst steps i hi
  let total := k+PhysicalRun.elapsed p dst steps
  let used := PhysicalRun.highWater p dst steps
  have run := image_handoff a p src dst k pos h steps ready
  refine ⟨total,max h used,?_,max_le_max_left h (PhysicalRun.peak_bound p dst steps z space)⟩
  unfold TapeMachine.Halts
  change TapeMachine.after (withReader a p) src total = _ at run
  rw [run]
  refine ⟨?_,Nat.zero_add _,rfl⟩
  change ((TapeMachine.after p dst steps).control.map
    (fun q => packReg (Controller.ready q (decide ((TapeMachine.after p dst steps).inputPos=0)))) id).map
    (simState a.states) id = .inr b
  rw [halt.1]; rfl

def searchCap (L : Nat) :=
  let S := nodeBound L
  2*(4*(S*(S+1))+1+budget S)

def totalCap (L : Nat) := max (L+2) (searchCap L)

def checked (a : TapeMachine.Program) := closedGuard (withReader a nodeMachine)

theorem checked_valid (a : TapeMachine.Program) (w : TapeMachine.Word)
    (valid : Encoding.WellFormed 0 w) (k pos h : Nat)
    (ready : ImageReady a w (searchWord w) k pos h) (scratch : h ≤ searchCap w.length) :
    ∃ t peak b, TapeMachine.Halts (checked a) w b t peak ∧
      peak ≤ totalCap w.length ∧ (b=true ↔ SourceTrue w) := by
  obtain ⟨d,z,b,logical,space,truth⟩ := converted_run w
  obtain ⟨e,v,body,used⟩ := image_cost a nodeMachine w (searchWord w) k pos h d z b ready logical
  obtain ⟨t,high,lim,run⟩ := accept_client _ w valid e v b body
  have len := output_length w
  have sim : 2*(workBase (searchWord w).length+z) ≤ searchCap w.length := by
    change 2*(4*(searchWord w).length+1+z) ≤
      2*(4*(nodeBound w.length*(nodeBound w.length+1))+1+budget (nodeBound w.length))
    omega
  exact ⟨t+e,max high v,b,run,max_le_max lim (used.trans (max_le scratch sim)),truth⟩

/-- Only closed words reach the converter. The readiness condition permits
arbitrary input and work-head motion before the handoff. -/
def ProducesCompact (a : TapeMachine.Program) : Prop :=
  ∀ w, Encoding.WellFormed 0 w → ∃ k pos h, ImageReady a w (searchWord w) k pos h ∧ h ≤ searchCap w.length

theorem checked_total (a : TapeMachine.Program) (writes : ProducesCompact a) (w : TapeMachine.Word) :
    ∃ t peak b, TapeMachine.Halts (checked a) w b t peak ∧
      peak ≤ totalCap w.length ∧ (b=true ↔ SourceTrue w) := by
  by_cases valid : Encoding.WellFormed 0 w
  · obtain ⟨k,pos,h,ready,lim⟩ := writes w valid
    exact checked_valid a w valid k pos h ready lim
  · obtain ⟨t,h,run,lim⟩ := reject_invalid (withReader a nodeMachine) w valid
    refine ⟨t,h,false,run,lim.trans (le_max_left _ _),?_⟩
    constructor
    · intro e; cases e
    · rintro ⟨f,hf,_⟩; exact False.elim (valid ⟨f,hf⟩)

theorem supported_closed (w : TapeMachine.Word) (hp : Supported w) : Encoding.WellFormed 0 w := by
  rcases hp with ⟨a,b,rfl⟩ | ⟨want,a,b,rfl⟩
  · exact ⟨.eq a b,rfl⟩
  · cases want with
    | false => exact ⟨.all (.eq a b),rfl⟩
    | true => exact ⟨.ex (.eq a b),rfl⟩

theorem atom_image (w : TapeMachine.Word) (hp : Supported w) :
    let dst := searchWord w
    let k := writerTime w+4*dst.length+3
    let h := 2*workBase dst.length+1
    ImageReady (MarkedWriter.machine AtomWriter.producer) w dst k (w.length+1) h ∧ h ≤ searchCap w.length := by
  let dst := searchWord w
  have raw := AtomWriter.produce w
  rw [complete_image hp] at raw
  have written := MarkedWriter.completed AtomWriter.producer (MarkedWriter.schedule_forward passes)
    w (writerTime w) (w.length+1) (ScanWriter.bits dst) raw
  rw [ScanWriter.bits_length] at written
  have addr : 2*(4*dst.length)+2 = 2*workBase dst.length := by unfold workBase; omega
  rw [addr] at written
  constructor
  · change TapeMachine.after _ _ _ = atCell _ _ _ _ _ (HeadShuttle.marked 0 (workBase dst.length)
      (splitMemory dst (fun _ => none)))
    have mem : splitMemory dst (fun _ => none) = ScanWriter.image (ScanWriter.bits dst) := initial_image dst
    rw [mem]
    exact written
  · have len := output_length w
    change 2*(4*(searchWord w).length+1)+1 ≤ 2*(4*(nodeBound w.length*(nodeBound w.length+1))+1+budget (nodeBound w.length))
    have spare : 1 ≤ budget (nodeBound w.length) := by unfold budget; omega
    omega

theorem checked_atoms (w : TapeMachine.Word) (hp : Supported w) :
    ∃ t peak b, TapeMachine.Halts (checked (MarkedWriter.machine AtomWriter.producer)) w b t peak ∧
      peak ≤ totalCap w.length ∧ (b=true ↔ SourceTrue w) := by
  have image := atom_image w hp
  exact checked_valid _ w (supported_closed w hp) _ _ _ image.1 image.2

/-- Absorb the image, validator, simulation factor and additive terms before
casting the natural power tower into the real-valued bound in the essay. -/
theorem cap_tower (L : Nat) (positive : 0<L) : totalCap L ≤ 2^(2^(132*L)) := by
  let S := nodeBound L
  let E := (2:Nat)^(2*S+8)
  let D := (2:Nat)^E
  have scaleS : S=60*L+1 := by
    change max 5 (60*L+1)=60*L+1
    exact max_eq_right (by omega)
  have term : S*(S+1) ≤ D := by
    have small := width_covers_word S
    change S*(S+1)+1 ≤ (2:Nat)^(2^(2*S+6)) at small
    have h := WitnessProjection.Boundary.Growth.WitnessBits.pow_mono (2*S+6) (2*S+8) (by omega)
    exact (Nat.le_succ _).trans (small.trans (WitnessProjection.Boundary.Growth.WitnessBits.pow_mono _ _ h))
  have sD : S ≤ D := by
    have enough := Nat.mul_le_mul_left S (show 1 ≤ S+1 by omega)
    rw [Nat.mul_one] at enough
    exact enough.trans term
  have minE : 5 ≤ E := by
    have base := WitnessProjection.Boundary.Growth.WitnessBits.self_le_pow (2*S+8)
    change 5 ≤ (2:Nat)^(2*S+8)
    omega
  have upper : totalCap L ≤ 32*D := by
    change max (L+2) (2*(4*(S*(S+1))+1+(5*D+3*S+4))) ≤ 32*D
    apply max_le <;> omega
  have logBound : E+5 ≤ (2:Nat)^(2*S+9) := by
    rw [show 2*S+9=(2*S+8)+1 by omega,pow_succ]
    change E+5 ≤ E*2
    omega
  calc
    totalCap L ≤ 32*D := upper
    _ = (2:Nat)^(E+5) := by rw [pow_add]; change 32*D=D*32; exact Nat.mul_comm _ _
    _ ≤ (2:Nat)^(2^(2*S+9)) := WitnessProjection.Boundary.Growth.WitnessBits.pow_mono _ _ logBound
    _ ≤ _ := WitnessProjection.Boundary.Growth.WitnessBits.pow_mono _ _
      (WitnessProjection.Boundary.Growth.WitnessBits.pow_mono _ _ (by omega))

theorem cap_real (L : Nat) (positive : 0<L) : (totalCap L : ℝ) ≤ doubleExp 132 L := by
  have natPower (n : Nat) : Real.rpow 2 (n:ℝ) = ((2^n : Nat):ℝ) := by
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    exact Real.rpow_natCast (2:ℝ) n
  have exponent : (132:ℝ)*(L:ℝ) = ((132*L : Nat):ℝ) := by simp only [Nat.cast_mul,Nat.cast_ofNat]
  rw [doubleExp,exponent,natPower,natPower]
  exact_mod_cast cap_tower L positive

theorem encoded_truth (f : Original.Syntax 0) :
    SourceTrue (Encoding.encodeFormula f) ↔ Original.eval f emptyEnv := by
  constructor
  · rintro ⟨a,e,yes⟩
    have same : a=f := Encoding.encodeFormula_injective e
    exact same ▸ yes
  · intro yes; exact ⟨f,rfl,yes⟩

theorem checked_correct (a : TapeMachine.Program) (writes : ProducesCompact a) :
    TapeMachine.CorrectOnSentences (checked a) := by
  constructor
  · intro f
    obtain ⟨t,h,b,run,_,_⟩ := checked_total a writes (Encoding.encodeFormula f)
    exact ⟨b,t,h,run⟩
  · intro f b t h run
    obtain ⟨u,z,v,other,_,truth⟩ := checked_total a writes (Encoding.encodeFormula f)
    rw [(TapeMachine.deterministic run other).1]
    exact truth.trans (encoded_truth f)

/-- A sufficient physical converter contract for the exact upper-bound claim.
No converter witness for all closed formulas is assumed globally. -/
theorem theorem4_of_producer (a : TapeMachine.Program) (writes : ProducesCompact a) :
    Theorem4Claim TapeMachine.model := by
  apply TapeMachine.upper_statement_iff.mpr
  refine ⟨132,by norm_num,checked a,checked_correct a writes,?_⟩
  intro f
  let w := Encoding.encodeFormula f
  have nonempty (g : Original.Syntax 0) : 0 < (Encoding.encodeFormula g).length := by
    cases g <;> simp [Encoding.encodeFormula]
  have pos : 0<w.length := nonempty f
  obtain ⟨t,h,b,run,lim,_⟩ := checked_total a writes w
  exact ⟨b,t,h,run,(show (h:ℝ) ≤ (totalCap w.length:ℝ) by exact_mod_cast lim).trans (cap_real w.length pos)⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline
