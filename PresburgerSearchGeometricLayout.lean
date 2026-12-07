module

public import PresburgerSearchUniformPrefix

/-! Physical preparation of geometrically sized fields for a closed prenex input. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout

/-- The prefix length is measured by rewinding from the right endmarker across
the quantifier-free matrix. Each token back to the left endmarker pays for one
doubling, including the final accumulator. -/
def allocate := sequence MatrixSearch.rewind stackMachine

def prepareTail := sequence allocate (place 4 (some true))

def initializer := sequence builder prepareTail

def rootGuard (L : Nat) := (2*L+6+1)+2^(2*L+6)+1

theorem last_edge (d g k : Nat) :
    stackPeak d g k = lastGuard d g k + k*2^d+1 := by
  induction d generalizing g k with
  | zero => simp [stackPeak,lastGuard]
  | succ d ih =>
    have step : (2*k)*2^d = k*2^(d+1) := by rw [pow_succ]; ring
    simpa only [stackPeak,lastGuard,step] using ih (g+k+1) (2*k)

theorem peak_depth_mono (a b g k : Nat) (le : a ≤ b) :
    stackPeak a g k ≤ stackPeak b g k := by
  have ha := stack_peak_sum a g k
  have hb := stack_peak_sum b g k
  have mul := Nat.mul_le_mul_left k
    (WitnessProjection.Boundary.Growth.WitnessBits.pow_mono (a+1) (b+1) (by omega))
  omega

theorem stamp_address (c k : Nat) :
    marker 4 c k = marker 3 c k + k+1 ∧ marker 4 c k = c+5*k+7 := by
  constructor <;> simp only [marker] <;> omega

/-- A visited-cell bound constrains writes even if an intermediate operation
temporarily marks cells and later restores them. -/
theorem tick_frame (p : TapeMachine.Program) (w : TapeMachine.Word) (cfg : TapeMachine.Config p.states) :
    cfg.peak ≤ (TapeMachine.tick p w cfg).peak ∧
    ∀ i, i ≠ cfg.workPos → (TapeMachine.tick p w cfg).tape i=cfg.tape i := by
  cases live : cfg.control with
  | inr _ => simp [TapeMachine.tick,live]
  | inl q =>
    simp only [TapeMachine.tick,live]
    cases p.transition q (TapeMachine.scanInput w cfg.inputPos) (cfg.tape cfg.workPos) with
    | halt b => exact ⟨le_rfl,fun _ _ => rfl⟩
    | move r v di dw => exact ⟨le_max_left _ _,fun i ne => ite_eq_right ne⟩

theorem run_frame (p : TapeMachine.Program) (w : TapeMachine.Word) (t : Nat) (cfg : TapeMachine.Config p.states)
    (room : cfg.workPos+1 ≤ cfg.peak) :
    cfg.peak ≤ (travelRun p w t cfg).peak ∧
    ∀ i, (travelRun p w t cfg).peak ≤ i → (travelRun p w t cfg).tape i=cfg.tape i := by
  induction t generalizing cfg with
  | zero => exact ⟨le_rfl,fun _ _ => rfl⟩
  | succ t ih =>
    let next := TapeMachine.tick p w cfg
    have nextRoom : next.workPos+1 ≤ next.peak := run_room p w 1 cfg room
    obtain ⟨mono,unchanged⟩ := ih next nextRoom
    obtain ⟨step,write⟩ := tick_frame p w cfg
    have up : cfg.peak ≤ (travelRun p w t next).peak := step.trans mono
    exact ⟨up,fun i hi => (unchanged i hi).trans (write i (by
      have bound := up.trans hi
      omega))⟩

theorem stack_agrees (m u : Memory) (d g k : Nat) (st : SearchStack.Stack m d g k)
    (same : ∀ i ≤ stackPeak d g k, u i=m i) : SearchStack.Stack u d g k := by
  induction d generalizing g k with
  | zero =>
    have bound : g+k+1 ≤ stackPeak 0 g k := le_rfl
    exact ⟨(same g (by omega)).trans st.1,field_prefix m u (List.replicate k false) (g+1) (fun i hi =>
      same i (by simp only [List.length_replicate] at hi; omega)) st.2⟩
  | succ d ih =>
    have bound := peak_room (d+1) g k
    exact ⟨⟨(same g (by omega)).trans st.1.1,field_prefix m u (List.replicate k false) (g+1) (fun i hi =>
      same i (by simp only [List.length_replicate] at hi; omega)) st.1.2⟩,
      ih (g+k+1) (2*k) st.2 same⟩

/-- Starting after the encoded matrix, build precisely B further fields,
where B is the position of its binder. The suffix after the final field is blank. -/
theorem allocate_run (w xs : TapeMachine.Word) (B g W tm pk : Nat) (m : Memory) (want : Bool)
    (seen : TapeMachine.scanInput w B=.token (binderToken want)) (fit : B ≤ w.length)
    (code : Reads w (B+1) xs) (plain : Plain xs) (ending : B+xs.length=w.length)
    (gate : m g=none) (zero : SearchCounter.Field m (g+1) (List.replicate W false))
    (free : ∀ i, g+W < i → m i=none) (room : g+1 ≤ pk) (old : pk ≤ stackPeak B g W) :
    ∃ t h u, h ≤ stackPeak B g W ∧ SearchStack.Stack u B g W ∧
      (∀ i, stackPeak B g W ≤ i → u i=none) ∧
      travelRun allocate w t (beginAt allocate (w.length+1) g tm pk m)=
        atCell (.inr true) 0 (lastGuard B g W) (tm+t) h u := by
  let cap := stackPeak B g W
  have rew := rewind_segment w xs B g cap m want seen (by omega) code plain
  rw [show B+1+xs.length=w.length+1 by omega] at rew
  obtain ⟨a,h,home,small,one⟩ := rew tm pk room old
  obtain ⟨b,z,u,hz,built,st,_⟩ := stack_run w B fit g W (tm+a) h cap m small le_rfl gate zero free
  have ext := (run_frame stackMachine w b (beginAt stackMachine B g (tm+a) h m) home).2
  rw [built] at ext
  have lim := peak_room B g W
  refine ⟨a+b,z,u,hz,st,?_,link_runs _ _ w (le_refl _) room one built⟩
  intro i hi
  have low : z ≤ i := hz.trans hi
  exact (ext i low).trans (free i (by omega))

/-- Reserve the matrix workspace and mark the Boolean stack separator.
The fifth copy-width interval leaves room for a whole input word of scratch. -/
theorem tail_run (w xs : TapeMachine.Word) (B g W tm pk depthBound : Nat) (m : Memory) (want : Bool)
    (seen : TapeMachine.scanInput w B=.token (binderToken want)) (fit : B ≤ w.length)
    (code : Reads w (B+1) xs) (plain : Plain xs) (ending : B+xs.length=w.length)
    (gate : m g=none) (zero : SearchCounter.Field m (g+1) (List.replicate W false))
    (free : ∀ i, g+W < i → m i=none) (room : g+1 ≤ pk) (old : pk ≤ stackPeak B g W)
    (wide : w.length+1 ≤ W*2^B) :
    let c := lastGuard B g W
    let k := W*2^B
    let s := marker 4 c k
    ∃ t h u, h ≤ s+1 ∧ SearchStack.Stack u B g W ∧
      MatrixArea w u c (k-(w.length+1)) s (s+2+3*depthBound) depthBound ∧
      travelRun prepareTail w t (beginAt prepareTail (w.length+1) g tm pk m)=
        atCell (.inr true) 0 c (tm+t) h u := by
  dsimp only
  let c := lastGuard B g W
  let k := W*2^B
  let s := marker 4 c k
  have edge : stackPeak B g W=c+k+1 := last_edge B g W
  have addBack : k-(w.length+1)+w.length+1=k := by change w.length+1 ≤ k at wide; omega
  have gap := (stamp_address c k).1
  have low := marker_lower 3 c k
  have before : stackPeak B g W < s := by dsimp only [s]; omega
  obtain ⟨a,h,v,small,st,empty,one⟩ := allocate_run w xs B g W tm pk m want seen fit code plain
    ending gate zero free room old
  have head := run_room allocate w a (beginAt allocate (w.length+1) g tm pk m) room
  rw [one] at head
  have home : c+1 ≤ h := head
  obtain ⟨delim,digits⟩ := stack_at v B B g W le_rfl st
  have op := place_run w 0 (s+1) (by omega) (some true) 4 c v (List.replicate k false)
    delim digits
  simp only [List.length_replicate] at op
  obtain ⟨b,z,_,hz,two⟩ := op (fun i lo _ => empty i (by omega)) le_rfl
    (tm+a) h home (by omega)
  let u := SearchCounter.put v s (some true)
  have same (i : Nat) (hi : i ≤ stackPeak B g W) : u i=v i := ite_eq_right (by omega)
  have marked := stack_agrees v u B g W st same
  have finalDigits := (stack_at u B B g W le_rfl marked).2
  refine ⟨a+b,z,u,hz,marked,?_,link_runs _ _ w (le_refl _) room one two⟩
  change MatrixArea w u c (k-(w.length+1)) s (s+2+3*depthBound) depthBound
  constructor
  · rw [addBack]
    change marker 3 c k+w.length+1 < marker 4 c k
    change w.length+1 ≤ k at wide
    omega
  · omega
  · rw [addBack]
    exact finalDigits
  · exact ite_eq_left rfl
  · intro i lo _ ne
    rw [addBack] at lo
    exact (show u i=v i from ite_eq_right ne).trans (empty i (by omega))

theorem width_room (L : Nat) : L+1 ≤ fieldWidth L := by
  have a := WitnessProjection.Boundary.Growth.WitnessBits.self_le_pow (2*L+6)
  have b := WitnessProjection.Boundary.Growth.WitnessBits.self_le_pow (2^(2*L+6))
  change L+1 ≤ 2^(2^(2*L+6))
  omega

/-- A fixed initializer from the standard blank configuration for a complete
nonempty prenex input. At exit the work head is at the accumulator guard. -/
theorem from_blank (before : List Bool) (last : Bool) (matrix : Tree (before.length+1)) :
    let pre := before.map binderToken
    let w := pre ++ (binderToken last :: tokens matrix)
    let B := before.length+1
    let g := rootGuard w.length
    let W := fieldWidth w.length
    let c := lastGuard B g W
    let k := W*2^B
    let s := marker 4 c k
    ∃ t h u, h ≤ s+1 ∧ SearchStack.Stack u B g W ∧
      MatrixArea w u c (k-(w.length+1)) s (s+2+3*depth matrix) (depth matrix) ∧
      TapeMachine.after initializer w t=atCell (.inr true) 0 c t h u := by
  let pre := before.map binderToken
  let xs := tokens matrix
  let w := pre ++ (binderToken last :: xs)
  let B := before.length+1
  let g := rootGuard w.length
  let W := fieldWidth w.length
  have hpre : pre.length=before.length := by simp [pre]
  have endPos : B+xs.length=w.length := by
    simp only [w,List.length_append,List.length_cons,hpre,B]; omega
  have fit : B ≤ w.length := by omega
  have read := reads_segment (binderToken last :: xs) [] pre
  simp only [List.append_nil,hpre] at read
  have seen : TapeMachine.scanInput w B=.token (binderToken last) := read.1
  have code : Reads w (B+1) xs := read.2.2
  obtain ⟨a,h,m,small,first,_,_,gate,field,empty⟩ := build_width w
  have boot : travelRun builder w a (beginAt builder 0 0 0 1 (fun _ => none)) =
      atCell (.inr true) (w.length+1) g (0+a) h m := by
    change travelRun builder w a (TapeMachine.initial builder)=_
    rw [initial_run,Nat.zero_add]
    exact first
  have home := run_room builder w a (beginAt builder 0 0 0 1 (fun _ => none)) (le_refl 1)
  rw [boot] at home
  have old : h ≤ stackPeak B g W := small.trans (peak_room B g W)
  have factor : 1 ≤ (2:Nat)^B := Nat.succ_le_of_lt (by positivity)
  have width : w.length+1 ≤ W*2^B :=
    (width_room w.length).trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left W factor)
  obtain ⟨b,z,u,hz,st,area,run⟩ := tail_run w xs B g W (0+a) h (depth matrix) m last seen fit code
    (matrix_plain matrix) endPos gate field empty home old width
  have linked := link_runs builder prepareTail w (by omega : 0 ≤ w.length+1) (le_refl 1) boot run
  change travelRun initializer w (a+b) (TapeMachine.initial initializer)=_ at linked
  rw [initial_run,Nat.zero_add] at linked
  exact ⟨a+b,z,u,hz,st,area,linked⟩

theorem preparation_space (L B : Nat) (fits : B ≤ L) :
    let g := rootGuard L
    let W := fieldWidth L
    marker 4 (lastGuard B g W) (W*2^B)+1 ≤ 5*2^(2^(2*L+8))+3 := by
  dsimp only
  have upper := (peak_depth_mono B L (rootGuard L) (fieldWidth L) fits).trans (layout_space L)
  rw [last_edge] at upper
  rw [(stamp_address _ _).2]
  omega

def geometric (W d : Nat) := W*2^d

theorem geometric_succ (W d : Nat) : geometric W (d+1)=2*geometric W d := by
  unfold geometric
  rw [pow_succ]
  ring

/-- Local projection at one binder. The recursive interpreter must be correct
on every candidate in the physical field, including values above the minimal
witness bound which an alternating outer quantifier might encounter. -/
theorem quantifier_truth {n : Nat} (A : Original.Syntax (n+1)) (env : Env n)
    (want : Bool) (test : Nat → Bool) (L a b : Nat)
    (len : (Encoding.encodeFormula A).length ≤ L) (arity : n ≤ L)
    (params : ∀ i, env i < 2^a)
    (width : WitnessProjection.Boundary.Growth.WitnessBits.keyBits L+a ≤ b)
    (bodyTruth : ∀ x < 2^b, test x=true ↔ Original.eval A (push x env)) :
    quantify want b test=true ↔ Original.eval (bindSyntax want A) env := by
  have pa : 0 < (2:Nat)^a := by positivity
  have pb : 0 < (2:Nat)^b := by positivity
  let m := (2:Nat)^a-1
  have small : ∀ i, env i ≤ m := fun i => by have hi := params i; dsimp only [m]; omega
  have cover := range_enough L a b m (by dsimp only [m]; omega) width
  have ranges := WitnessProjection.Boundary.Growth.WitnessBits.body_ranges A env m L len arity small
  cases want with
  | true =>
    change WitnessBase.scan test (2^b-1)=true ↔ ∃ x, Original.eval A (push x env)
    rw [WitnessBase.scan_correct]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,(bodyTruth x (by omega)).mp h⟩
    · intro yes
      obtain ⟨x,hx,h⟩ := ranges.1.mp yes
      have fit := hx.trans_lt cover
      exact ⟨x,by omega,(bodyTruth x fit).mpr h⟩
  | false =>
    change WitnessSearch.every test (2^b-1)=true ↔ ∀ x, Original.eval A (push x env)
    rw [WitnessSearch.every_correct]
    constructor
    · intro ok
      apply ranges.2.mpr
      intro x hx
      have fit := hx.trans_lt cover
      exact (bodyTruth x fit).mp (ok x (by omega))
    · intro ok x hx
      exact (bodyTruth x (by omega)).mpr (ok x)

theorem widened_body {r n : Nat} (t : Suffix r n) (W L : Nat)
    (size : n+(stream t).length ≤ L) :
    ∀ (env : Env n) (d : Nat),
    WitnessProjection.Boundary.Growth.WitnessBits.keyBits L ≤ geometric W d →
    (∀ i, env i < 2^(geometric W d)) →
    (interpret (geometric W) t env d=true ↔ Original.eval (syntaxOf t) env) := by
  induction t with
  | matrix tree => intro env d _ _; exact value_correct env tree
  | @more r n want rest ih =>
    intro env d wide params
    have len : n+((stream rest).length+1) ≤ L := size
    have nextSize : (n+1)+(stream rest).length ≤ L := by omega
    have next := geometric_succ W d
    have width := child_width L (geometric W d) wide
    have monotone := WitnessProjection.Boundary.Growth.WitnessBits.pow_mono
      (geometric W d) (geometric W (d+1)) (by omega)
    apply quantifier_truth (syntaxOf rest) env want _ L (geometric W d) (geometric W (d+1))
      (by rw [encoded_stream]; omega) (by omega) params (by omega)
    intro x hx
    apply ih nextSize (push x env) (d+1) (by omega)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hx
    · exact (params j).trans_le monotone

theorem closed_truth {r : Nat} (t : Suffix r 1) (want : Bool) (L : Nat)
    (size : (stream t).length+1 ≤ L) :
    quantify want (fieldWidth L) (fun x => interpret (geometric (fieldWidth L)) t
      (push x emptyEnv) 0)=true ↔ Original.eval (bindSyntax want (syntaxOf t)) emptyEnv := by
  have wide := first_width L (by omega)
  apply quantifier_truth (syntaxOf t) emptyEnv want _ L 0 (fieldWidth L)
    (by rw [encoded_stream]; omega) (Nat.zero_le _) (fun i => Fin.elim0 i) (by omega)
  intro x hx
  apply widened_body t _ L (by omega) _ 0 (by simpa only [geometric,pow_zero,Nat.mul_one] using wide)
  intro i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  simpa only [push_zero,geometric,pow_zero,Nat.mul_one] using hx

def matrixDepth : {r n : Nat} → Suffix r n → Nat
  | _,_,.matrix tree => depth tree
  | _,_,.more _ rest => matrixDepth rest

/-- Convert physical allocator fields to the input-driven controller's
recursive precondition. The last doubled field belongs to the matrix. -/
theorem stack_ready {r n : Nat} (t : Suffix r n) (w : TapeMachine.Word) (m : Memory)
    (W bits s cap : Nat) : ∀ c d,
    SearchStack.Stack m r c (geometric W (d+1)) →
    stackPeak r c (geometric W (d+1)) ≤ cap →
    (∀ j < r, geometric W (d+1+j) ≤ bits) →
    MatrixArea w m (lastGuard r c (geometric W (d+1))) bits s cap (matrixDepth t) →
    Ready w m bits s cap (geometric W) t c d := by
  induction t with
  | matrix tree => intro c d _ _ _ area; exact area
  | @more r n want rest ih =>
    intro c d st space widths area
    let k := geometric W (d+1)
    have next : geometric W ((d+1)+1)=2*k := geometric_succ W (d+1)
    have lim : stackPeak r (c+k+1) (2*k) ≤ cap := space
    have childRoom := (peak_room r (c+k+1) (2*k)).trans lim
    have child : Ready w m bits s cap (geometric W) rest (c+k+1) (d+1) := by
      apply ih (c+k+1) (d+1)
      · rw [next]; exact st.2
      · rw [next]; exact lim
      · intro j hj
        have val := widths (j+1) (by omega)
        rw [show (d+1)+1+j=d+1+(j+1) by omega]
        exact val
      · rw [next]; exact area
    exact ⟨widths 0 (by omega),by change c+k+2 ≤ cap; omega,st.1.2,by
      change Ready w m bits s cap (geometric W) rest (c+1+k) (d+1)
      simpa only [show c+1+k=c+k+1 by omega] using child⟩

theorem binder_width_fits (W L j B : Nat) (big : L+1 ≤ W) (lt : j < B) :
    geometric W j ≤ W*2^B-(L+1) := by
  have one : 1 ≤ (2:Nat)^j := Nat.succ_le_of_lt (by positivity)
  have seed : W ≤ geometric W j := by simpa only [geometric,Nat.mul_one] using Nat.mul_le_mul_left W one
  have step := geometric_succ W j
  have limit := Nat.mul_le_mul_left W
    (WitnessProjection.Boundary.Growth.WitnessBits.pow_mono (j+1) B (by omega))
  change geometric W (j+1) ≤ W*2^B at limit
  omega

/-- At the root guard the existing uniform machine can use the physical
initializer's field layout and decide ordinary unbounded truth. -/
theorem search_at_root {r : Nat} (t : Suffix r 1) (want : Bool) (w : TapeMachine.Word)
    (m : Memory) (g s cap tm pk : Nat)
    (read : Reads w 1 (binderToken want :: stream t))
    (size : (stream t).length+1 ≤ w.length) (room : g+1 ≤ pk) (old : pk ≤ cap) :
    let W := fieldWidth w.length
    let B := r+1
    let k := W*2^B
    let c := lastGuard B g W
    let bits := k-(w.length+1)
    SearchStack.Stack m B g W → MatrixArea w m c bits s cap (matrixDepth t) →
    ∃ ticks high u ans, high ≤ cap ∧ Outside u m g W ∧
      travelRun UniformPrefix.machine w ticks (beginAt UniformPrefix.machine 1 g tm pk m) =
        atCell (.inr ans) 1 g (tm+ticks) high u ∧
      (ans=true ↔ Original.eval (bindSyntax want (syntaxOf t)) emptyEnv) := by
  dsimp only
  intro st area
  let W := fieldWidth w.length
  let k := W*2^(r+1)
  let bits := k-(w.length+1)
  let c := lastGuard (r+1) g W
  have baseWidth := width_room w.length
  have posPow : 1 ≤ (2:Nat)^(r+1) := Nat.succ_le_of_lt (by positivity)
  have enough : W ≤ k := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left W posPow
  have exactWidth : bits+w.length+1=k := by
    change w.length+1 ≤ W at baseWidth
    dsimp only [bits]; omega
  have sep : marker 3 c (bits+w.length+1)+w.length+1 < s := area.apart
  rw [exactWidth] at sep
  have low := marker_lower 3 c k
  have budget := area.space
  have edge : stackPeak (r+1) g W=c+k+1 := last_edge _ _ _
  have stackBound : stackPeak (r+1) g W ≤ cap := by omega
  have first : geometric W (0+1)=2*W := by simp [geometric,Nat.mul_comm]
  have ready : Ready w m bits s cap (geometric W) t (g+W+1) 0 := by
    apply stack_ready
    · rw [first]; exact st.2
    · rw [first]; exact stackBound
    · intro j hj
      exact binder_width_fits W w.length _ (r+1) baseWidth (by omega)
    · rw [first]; exact area
  have rootSize : W ≤ bits := by
    simpa only [geometric,pow_zero,Nat.mul_one] using
      binder_width_fits W w.length 0 (r+1) baseWidth (Nat.zero_lt_succ _)
  rw [show g+W+1=g+1+W by omega] at ready
  obtain ⟨ticks,high,u,bound,ext,run⟩ := run_uniform w [] t want m (geometric W) g 0 bits s cap W 0 tm pk
    trivial (fun i => Fin.elim0 i) rfl read rootSize st.1.1 st.1.2 ready room old
  have env : envOf []=emptyEnv := by funext i; exact Fin.elim0 i
  rw [env] at run
  exact ⟨ticks,high,u,_,bound,ext,run,closed_truth t want w.length size⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout
