module

public import PresburgerSearchField
public import PresburgerUniversalRankReturn

/-! Build the doubly exponential candidate field by running the verified
allocator twice. Its first output doubles as the second pass's binary clock.
A two-state scanner travels between the two delimiters of that clock. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth

def scanCode (q : Fin 2) (v : Option Bool) : TapeMachine.Action 2 :=
  if q = 0 ∨ v.isSome then .move 1 v .stay .right else .halt true

def walker : TapeMachine.Program := device (0 : Fin 2) scanCode

def expander : TapeMachine.Program :=
  withEntry SearchCounter.FieldInit.allocator (0 : Fin 17)

def secondPass : TapeMachine.Program := sequence walker expander

def builder : TapeMachine.Program := sequence SearchCounter.FieldInit.allocator secondPass

theorem right_tick (w : TapeMachine.Word) (m : Memory) (q : Fin 2)
    (pos x tm pk : Nat) (fit : pos ≤ w.length+1)
    (step : scanCode q (m x) = .move 1 (m x) .stay .right) :
    TapeMachine.tick walker w (atCell (.inl q) pos x tm pk m) =
      atCell (.inl (1 : Fin 2)) pos (x+1) (tm+1) (max pk (x+2)) m := by
  change TapeMachine.perform w (atCell (.inl q) pos x tm pk m) (scanCode q (m x)) = _
  rw [step]
  change atCell (.inl (1 : Fin 2)) (min pos (w.length+1)) (x+1) (tm+1)
    (max pk (x+2)) (SearchCounter.put m x (m x)) = _
  rw [min_eq_left fit,SearchCounter.put_read]

theorem scan_field (w : TapeMachine.Word) (m : Memory) (pos : Nat) (fit : pos ≤ w.length+1)
    (bs : List Bool) (x tm pk : Nat) (h : SearchCounter.Field m x bs) (room : x+1 ≤ pk) :
    travelRun walker w (bs.length+1) (atCell (.inl (1 : Fin 2)) pos x tm pk m) =
      atCell (.inr true) pos (x+bs.length) (tm+(bs.length+1)) (max pk (x+bs.length+1)) m := by
  induction bs generalizing x tm pk with
  | nil =>
    have blank : m x = none := h
    simp only [List.length_nil,Nat.add_zero,max_eq_left room]
    change TapeMachine.perform w (atCell (.inl (1 : Fin 2)) pos x tm pk m) (scanCode 1 (m x)) = _
    exact congrArg (fun v => TapeMachine.perform w (atCell (.inl (1 : Fin 2)) pos x tm pk m)
      (scanCode 1 v)) blank
  | cons b bs ih =>
    have digit : m x = some b := h.1
    have step : scanCode 1 (m x) = .move 1 (m x) .stay .right := by simpa only [digit] using (show scanCode 1 (some b) = .move 1 (some b) .stay .right from rfl)
    have next := right_tick w m 1 pos x tm pk fit step
    have rest := ih (x+1) (tm+1) (max pk (x+2)) h.2 (le_max_right _ _)
    have path := (congrArg (travelRun walker w (bs.length+1)) next).trans rest
    have addr : x+1+bs.length = x+(bs.length+1) := by omega
    rw [addr,max_assoc,max_eq_right (show x+2 ≤ x+(bs.length+1)+1 by omega),
      show tm+1+(bs.length+1) = tm+(bs.length+1+1) by omega] at path
    exact path

theorem cross_field (w : TapeMachine.Word) (m : Memory) (pos g tm pk : Nat)
    (bs : List Bool) (fit : pos ≤ w.length+1) (h : SearchCounter.Field m (g+1) bs) :
    travelRun walker w (bs.length+2) (beginAt walker pos g tm pk m) =
      atCell (.inr true) pos (g+bs.length+1) (tm+(bs.length+2)) (max pk (g+bs.length+2)) m := by
  have first := right_tick w m 0 pos g tm pk fit (by simp [scanCode])
  have rest := scan_field w m pos fit bs (g+1) (tm+1) (max pk (g+2)) h (le_max_right _ _)
  have path := (congrArg (travelRun walker w (bs.length+1)) first).trans rest
  have addr : g+1+bs.length = g+bs.length+1 := by omega
  rw [addr,max_assoc,max_eq_right (show g+2 ≤ g+bs.length+1+1 by omega),
    show tm+1+(bs.length+1) = tm+(bs.length+2) by omega] at path
  exact path

theorem zero_digit (m : Memory) (n x j : Nat)
    (field : SearchCounter.Field m x (List.replicate n false)) (lt : j<n) :
    m (x+j) = some false := by
  induction n generalizing x j with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ] at field
    cases j with
    | zero => exact field.1
    | succ j =>
      have tail := ih (x+1) j field.2 (by omega)
      rwa [show x+1+j = x+(j+1) by omega] at tail

theorem zero_clock (m : Memory) (g n : Nat) (blank : m g = none)
    (digit : ∀ j < n, m (g+1+j) = some false) :
    SearchCounter.FieldInit.Clock m g (List.replicate n false) := by
  induction n with
  | zero => exact blank
  | succ n ih =>
    rw [List.replicate_succ]
    constructor
    · have last := digit n (Nat.lt_succ_self n)
      rw [List.length_replicate,show g+n+1 = g+1+n by omega]
      exact last
    · exact ih (fun j hj => digit j (by omega))

theorem allocator_agrees (w : TapeMachine.Word) (n : Nat) (c : TapeMachine.Config 17) :
    travelRun SearchCounter.FieldInit.allocator w n c = SearchCounter.FieldInit.steps w n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (TapeMachine.tick SearchCounter.FieldInit.allocator w c)

theorem expander_agrees (w : TapeMachine.Word) (n : Nat) (c : TapeMachine.Config 17) :
    travelRun expander w n c = SearchCounter.FieldInit.steps w n c := by
  exact (entry_run SearchCounter.FieldInit.allocator (0 : Fin 17) w n c).trans (allocator_agrees w n c)

theorem initial_run (p : TapeMachine.Program) (w : TapeMachine.Word) (n : Nat) :
    travelRun p w n (TapeMachine.initial p) = TapeMachine.after p w n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (travel_add p w n 1 (TapeMachine.initial p)).trans (congrArg (TapeMachine.tick p w) ih)

/-- Come in from the left of a zero field. Its right delimiter becomes the
left delimiter of the new candidate. The two phases share the actual tape. -/
theorem expand_again (w : TapeMachine.Word) (m : Memory) (n g pos tm pk : Nat)
    (fit : pos ≤ w.length+1) (room : g+1 ≤ pk) (blank : m g = none)
    (field : SearchCounter.Field m (g+1) (List.replicate n false))
    (free : ∀ i, g+n < i → m i = none) :
    let r := g+n+1
    ∃ t high u, high ≤ max pk (r+2^n+1) ∧
      travelRun secondPass w t (beginAt secondPass pos g tm pk m) =
        atCell (.inr true) pos r (tm+t) high u ∧
      SearchCounter.FieldInit.Clock u g (List.replicate n false) ∧ u r = none ∧
      SearchCounter.Field u (r+1) (List.replicate (2^n) false) ∧
      ∀ i, i ≤ g ∨ r+2^n < i → u i = m i := by
  let r := g+n+1
  let walkPeak := max pk (r+1)
  have cross := cross_field w m pos g tm pk (List.replicate n false) fit field
  simp only [List.length_replicate] at cross
  change travelRun walker w (n+2) (beginAt walker pos g tm pk m) =
    atCell (.inr true) pos r (tm+(n+2)) walkPeak m at cross
  have clock := zero_clock m g n blank (fun j hj => zero_digit m n (g+1) j field hj)
  obtain ⟨t,high,u,bound,finish,reset,sep,out,ext⟩ :=
    SearchCounter.FieldInit.allocate w n g pos (tm+(n+2)) walkPeak m fit clock
      (free r (Nat.lt_succ_self _)) (fun i _ => free _ (by omega))
  have doneRun : travelRun expander w t (beginAt expander pos r (tm+(n+2)) walkPeak m) =
      atCell (.inr true) pos r ((tm+(n+2))+t) high u := by
    exact (expander_agrees w t (beginAt expander pos r (tm+(n+2)) walkPeak m)).trans finish
  have joined := timed_handoff walker expander w pos g tm pk pos r walkPeak (n+2) t m m true fit room cross
  have completed : travelRun secondPass w (n+2+t) (beginAt secondPass pos g tm pk m) =
      atCell (.inr true) pos r ((tm+(n+2))+t) high u :=
    joined.trans (congrArg (liftConfig (simState walker.states)) doneRun)
  rw [Nat.add_assoc tm (n+2) t] at completed
  have cap : r+1 ≤ r+2^n+1 := Nat.succ_le_succ (Nat.le_add_right r _)
  change high ≤ max (max pk (r+1)) (r+2^n+1) at bound
  rw [max_assoc,max_eq_right cap] at bound
  exact ⟨n+2+t,high,u,bound,completed,reset,sep,out,ext⟩

def fieldWidth (L : Nat) : Nat := 2^(2^(2*L+6))

/-- One fixed program starts from the standard blank configuration. Both
clock fields reset, the final candidate is zero and its right suffix is blank. -/
theorem build_width (w : TapeMachine.Word) :
    let K := 2*w.length+6
    let n := 2^K
    let g := K+1
    let r := g+n+1
    ∃ ticks peak u, peak ≤ r+fieldWidth w.length+1 ∧
      TapeMachine.after builder w ticks =
        atCell (.inr true) (w.length+1) r ticks peak u ∧
      SearchCounter.FieldInit.Clock u 0 (List.replicate K false) ∧
      SearchCounter.FieldInit.Clock u g (List.replicate n false) ∧ u r = none ∧
      SearchCounter.Field u (r+1) (List.replicate (fieldWidth w.length) false) ∧
      ∀ i, r+fieldWidth w.length < i → u i = none := by
  let K := 2*w.length+6
  let n := (2 : Nat)^K
  let g := K+1
  let r := g+n+1
  obtain ⟨t,pk,m,pkBound,boot,seed,guard,field,free⟩ := SearchCounter.FieldInit.from_blank w
  have room := (TapeMachine.after_within SearchCounter.FieldInit.allocator w t).2.1
  rw [boot] at room
  change g+1 ≤ pk at room
  obtain ⟨v,high,u,bound,finish,reset,sep,out,ext⟩ :=
    expand_again w m n g (w.length+1) t pk (Nat.le_refl _) room guard field free
  have first : travelRun SearchCounter.FieldInit.allocator w t
      (beginAt SearchCounter.FieldInit.allocator 0 0 0 1 (fun _ => none)) =
      atCell (.inr true) (w.length+1) g (0+t) pk m := by
    rw [Nat.zero_add]
    change travelRun SearchCounter.FieldInit.allocator w t (TapeMachine.initial _) = _
    rw [initial_run]
    exact boot
  have joined := timed_handoff SearchCounter.FieldInit.allocator secondPass w 0 0 0 1
    (w.length+1) g pk t v (fun _ => none) m true (Nat.zero_le _) (Nat.le_refl _) first
  simp only [Nat.zero_add] at joined
  rw [finish] at joined
  change travelRun builder w (t+v) (TapeMachine.initial builder) =
    atCell (.inr true) (w.length+1) r (t+v) high u at joined
  rw [initial_run] at joined
  change pk ≤ r at pkBound
  change high ≤ max pk (r+2^n+1) at bound
  rw [max_eq_right (pkBound.trans ((Nat.le_add_right r (2^n)).trans (Nat.le_succ _)))] at bound
  have seed' := SearchCounter.FieldInit.clock_agree m u 0 (List.replicate K false) seed
    (fun i _ hi => ext i (Or.inl (by simp only [List.length_replicate,Nat.zero_add] at hi; exact hi.trans (Nat.le_succ K))))
  refine ⟨t+v,high,u,bound,joined,seed',reset,sep,out,?_⟩
  intro i hi
  change r+2^n < i at hi
  exact (ext i (Or.inr hi)).trans (free i (lt_trans (Nat.lt_succ_self (g+n))
    (lt_of_le_of_lt (Nat.le_add_right r _) hi)))

/-- Install any next program on the last allocation tick. Its input includes
the actual returned tape, clock, peak and both head positions. -/
theorem start_service (w : TapeMachine.Word) (next : TapeMachine.Program) :
    let K := 2*w.length+6
    let r := (K+1)+2^K+1
    ∃ ticks peak u, peak ≤ r+fieldWidth w.length+1 ∧ u r = none ∧
      SearchCounter.Field u (r+1) (List.replicate (fieldWidth w.length) false) ∧
      ∀ extra, TapeMachine.after (sequence builder next) w (ticks+extra) =
        liftConfig (simState builder.states)
          (travelRun next w extra (beginAt next (w.length+1) r ticks peak u)) := by
  let K := 2*w.length+6
  let r := (K+1)+2^K+1
  obtain ⟨ticks,peak,u,bound,built,_,_,sep,out,_⟩ := build_width w
  refine ⟨ticks,peak,u,bound,sep,out,?_⟩
  intro extra
  have ready : travelRun builder w ticks (beginAt builder 0 0 0 1 (fun _ => none)) =
      atCell (.inr true) (w.length+1) r (0+ticks) peak u := by
    rw [Nat.zero_add]
    change travelRun builder w ticks (TapeMachine.initial builder) = _
    rw [initial_run]
    exact built
  have handoff := timed_handoff builder next w 0 0 0 1 (w.length+1) r peak ticks extra
    (fun _ => none) u true (Nat.zero_le _) (Nat.le_refl _) ready
  rw [Nat.zero_add] at handoff
  exact (initial_run (sequence builder next) w (ticks+extra)).symm.trans handoff

/-- Every value required by the nested search has an exact binary
representation in the initialized width; each binder retains its own cutoff. -/
theorem candidate_fits (A : Original.Syntax 0) (L x : Nat)
    (len : (Encoding.encodeFormula A).length = L)
    (candidate : x ≤ WitnessSearch.largest (WitnessProjection.Boundary.Growth.WitnessBits.key L) A 0) :
    (SearchCounter.digits (fieldWidth L) x).length = fieldWidth L ∧
    SearchCounter.number (SearchCounter.digits (fieldWidth L) x) = x := by
  exact ⟨SearchCounter.digits_length _ _, SearchCounter.digits_number _ _
    (candidate.trans_lt (WitnessProjection.Boundary.Growth.WitnessBits.sentence_search A L len).2)⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth
