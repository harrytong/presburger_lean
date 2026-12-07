module

public import PresburgerUniversalRankReturn

/-! Locate a marked blank frontier and dispatch from a unary state field.
The frontier marker is temporary. The argument to the correctness theorem
includes both the marker and blank space from that point onward. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.UniversalDispatch

/-- Skip the starting marker, ignore odd payloads, and test even slots.
A hit clears the temporary marker before handing off at the same address. -/
def seekCode (q : Fin 4) (v : Option Bool) : TapeMachine.Action 4 :=
  match q.val with
  | 0 => .move 1 v .stay .right
  | 1 => .move 2 v .stay .right
  | 2 => if v=some true then .move 3 none .stay .stay else .move 1 v .stay .right
  | _ => .halt true

def seeker := device (0 : Fin 4) seekCode

def tagged (m : Memory) (f : Nat) := store m (2*f) (some true)

theorem right_step (src : TapeMachine.Word) (m : Memory) (q u : Fin 4)
    (pos x tm pk : Nat) (fit : pos ≤ src.length+1) (room : x+1+1≤pk)
    (goRight : seekCode q (m x)=.move u (m x) .stay .right) :
    TapeMachine.tick seeker src (atCell (.inl q) pos x tm pk m) =
      atCell (.inl u) pos (x+1) (tm+1) pk m := by
  change TapeMachine.perform src (atCell (.inl q) pos x tm pk m) (seekCode q (m x)) = _
  rw [goRight]
  change atCell (.inl u) (min pos (src.length+1)) (x+1) (tm+1)
    (max pk (x+1+1)) (store m x (m x)) = _
  rw [min_eq_left fit,max_eq_left room,show store m x (m x)=m from keep_cell _ _]

theorem cross_slot (src : TapeMachine.Word) (m : Memory) (q : Fin 4)
    (pos x tm pk : Nat) (fit : pos ≤ src.length+1) (room : 2*(x+1)+1≤pk)
    (act : seekCode q (m (2*x))=.move 1 (m (2*x)) .stay .right) :
    travelRun seeker src 2 (atCell (.inl q) pos (2*x) tm pk m) =
      atCell (.inl (2 : Fin 4)) pos (2*(x+1)) (tm+2) pk m := by
  have first := right_step src m q 1 pos (2*x) tm pk fit (by omega) act
  have second := right_step src m 1 2 pos (2*x+1) (tm+1) pk fit (by omega) rfl
  have pair := (congrArg (TapeMachine.tick seeker src) first).trans second
  exact pair.trans (congrArg (fun addr => atCell (.inl (2 : Fin 4)) pos addr (tm+2) pk m)
    (show 2*x+1+1 = 2*(x+1) by omega))

theorem consume_tag (src : TapeMachine.Word) (m : Memory) (pos f tm pk : Nat)
    (fit : pos ≤ src.length+1) (room : 2*f+1≤pk) (empty : m (2*f)=none) :
    travelRun seeker src 2 (atCell (.inl (2 : Fin 4)) pos (2*f) tm pk (tagged m f)) =
      atCell (.inr true) pos (2*f) (tm+2) pk m := by
  let t := tagged m f
  have hit : t (2*f)=some true := by simp [t,tagged,store]
  have erase : store t (2*f) none=m := by
    change store (store m (2*f) (some true)) (2*f) none=m
    rw [←empty]
    exact undo _ _ _
  have tick : TapeMachine.tick seeker src (atCell (.inl (2 : Fin 4)) pos (2*f) tm pk t) =
      atCell (.inl (3 : Fin 4)) pos (2*f) (tm+1) pk m := by
    change TapeMachine.perform src _ (seekCode 2 (t (2*f))) = _
    rw [hit]
    change atCell (.inl (3 : Fin 4)) (min pos (src.length+1)) (2*f) (tm+1)
      (max pk (2*f+1)) (store t (2*f) none) = _
    rw [min_eq_left fit,max_eq_left room,erase]
  exact congrArg (TapeMachine.tick seeker src) tick

theorem search_slots (src : TapeMachine.Word) (payload : Memory) (a b f pos pk : Nat)
    (fit : pos ≤ src.length+1) (room : 2*f+1≤pk) (empty : marked a b payload (2*f)=none)
    (k x tm : Nat) (beyond : b<x) (dist : x+k=f) :
    travelRun seeker src (2*k+2)
      (atCell (.inl (2 : Fin 4)) pos (2*x) tm pk (tagged (marked a b payload) f)) =
      atCell (.inr true) pos (2*f) (tm+(2*k+2)) pk (marked a b payload) := by
  induction k generalizing x tm with
  | zero =>
    have hx : x=f := by omega
    subst x
    exact consume_tag src _ pos f tm pk fit room empty
  | succ k ih =>
    let t := tagged (marked a b payload) f
    have miss : t (2*x) ≠ some true := by
      change (if 2*x=2*f then some true else marked a b payload (2*x)) ≠ some true
      rw [ite_eq_right (show 2*x≠2*f by omega)]
      exact before_work a b x payload (by omega)
    have act : seekCode 2 (t (2*x))=.move 1 (t (2*x)) .stay .right := by
      change (if t (2*x)=some true then TapeMachine.Action.move (3 : Fin 4) none .stay .stay
        else .move (1 : Fin 4) (t (2*x)) .stay .right) = _
      rw [ite_eq_right miss]
    have pair := cross_slot src t 2 pos x tm pk fit (by omega) act
    have rest := ih (x+1) (tm+2) (by omega) (by omega)
    rw [show 2*(k+1)+2=2+(2*k+2) by omega]
    rw [Nat.add_assoc tm 2 (2*k+2)] at rest
    exact (travel_add seeker src 2 (2*k+2) (atCell (.inl (2 : Fin 4)) pos (2*x) tm pk t)).trans
      ((congrArg (travelRun seeker src (2*k+2)) pair).trans rest)

def seekTime (gap : Nat) := 2*gap+2

theorem seek_frontier (src : TapeMachine.Word) (payload : Memory) (a b d pos tm pk : Nat)
    (fit : pos ≤ src.length+1) (room : 2*(b+d+1)+1≤pk)
    (empty : marked a b payload (2*(b+d+1))=none) :
    let f := b+d+1
    let m := marked a b payload
    travelRun seeker src (seekTime (d+1)) (beginAt seeker pos (2*b) tm pk (tagged m f)) =
      atCell (.inr true) pos (2*f) (tm+seekTime (d+1)) pk m := by
  let f := b+d+1
  let m := marked a b payload
  have pair := cross_slot src (tagged m f) 0 pos b tm pk fit (by omega) rfl
  have rest := search_slots src payload a b f pos pk fit room empty d (b+1) (tm+2) (by omega)
    (by dsimp only [f]; omega)
  change travelRun seeker src (seekTime (d+1)) (atCell (.inl (0 : Fin 4)) pos (2*b) tm pk (tagged m f)) = _
  rw [show seekTime (d+1)=2+(2*d+2) by unfold seekTime; omega]
  rw [Nat.add_assoc tm 2 (2*d+2)] at rest
  exact (travel_add seeker src 2 (2*d+2) (atCell (.inl (0 : Fin 4)) pos (2*b) tm pk (tagged m f))).trans
    ((congrArg (travelRun seeker src (2*d+2)) pair).trans rest)

def builder (sym : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Program :=
  withEntry RankWriter.writer (RankWriter.entry sym v)

theorem writer_agrees (w : TapeMachine.Word) (t : Nat) (c : TapeMachine.Config 98) :
    travelRun RankWriter.writer w t c = RankWriter.runWriter w t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => exact ih _

theorem build_at {n : Nat} (s : Fin n) (sym : TapeMachine.InputSymbol) (v : Option Bool)
    (w : TapeMachine.Word) (m : Memory) (pos g tm pk : Nat) (room : g+1≤pk)
    (field : Reads w pos (Encoding.encodeIndex s.val)) :
    let r := RankWriter.rowRank s sym v
    let ticks := RankWriter.buildTime r (pos+s.val)
    travelRun (builder sym v) w ticks (beginAt (builder sym v) pos g tm pk m) =
      atCell (.inr true) 0 (g+1) (tm+ticks) (max pk (g+1+r+1)) (RankWriter.resultTape m g r) := by
  let ticks := RankWriter.buildTime (RankWriter.rowRank s sym v) (pos+s.val)
  let c := beginAt (builder sym v) pos g tm pk m
  exact (entry_run RankWriter.writer (RankWriter.entry sym v) w ticks c).trans
    ((writer_agrees w ticks c).trans (RankWriter.build_rank s sym v w m pos g tm pk room field))

def dispatch (sym : TapeMachine.InputSymbol) (v : Option Bool) (leftEnd : Bool) :=
  sequence seeker (sequence (builder sym v) (pipeline leftEnd))

def embed (c : TapeMachine.Config program.states) :=
  liftConfig (simState seeker.states) (liftConfig (simState RankWriter.writer.states) (installed c))

/-- Seek the scratch frontier, build the rank, scan the actual padded program,
and restore the original memory at the selected opcode. Any executor suffix
can follow, including a full moving cycle. -/
theorem dispatch_run (p : TapeMachine.Program) (s : Fin p.states) (sym : TapeMachine.InputSymbol)
    (v : Option Bool) (pad : TapeMachine.Word) (payload : Memory) (a b d pos tm pk : Nat)
    (leftEnd : Bool) (sep : a<b)
    (field : Reads (description p ++ pad) pos (Encoding.encodeIndex s.val))
    (blank : ∀ x, 2*(b+d+1)≤x → marked a b payload x=none)
    (room : 2*(b+d+1)+1≤pk) :
    let src := description p ++ pad
    let f := b+d+1
    let m := marked a b payload
    let r := RankWriter.rowRank s sym v
    let t₁ := seekTime (d+1)
    let t₂ := RankWriter.buildTime r (pos+s.val)
    let high := max pk (2*f+1+r+1)
    ∃ pre post, Dispatch.keys p.states=pre++(s,sym,v)::post ∧ pre.length=r ∧
      ∀ extra : Nat, let off := (skipped p pre).length
        let t₃ := off+2+returnCost r (d+1)
        travelRun (dispatch sym v leftEnd) src (t₁+(t₂+(t₃+extra)))
          (beginAt (dispatch sym v leftEnd) pos (2*b) tm pk (tagged m f)) =
          embed (steps src extra (entryFrame leftEnd (off+1) (2*b) (((tm+t₁)+t₂)+t₃) high m)) := by
  let src := description p ++ pad
  let f := b+d+1
  let g := 2*f
  let r := RankWriter.rowRank s sym v
  let m := marked a b payload
  let t₁ := seekTime (d+1)
  let t₂ := RankWriter.buildTime r (pos+s.val)
  let high := max pk (g+1+r+1)
  let stage := builder sym v
  let tailProg := pipeline leftEnd
  have fit : pos ≤ src.length+1 := by
    have h := (RankWriter.field_end src s.val pos field).2
    omega
  have seek := seek_frontier src payload a b d pos tm pk fit room (blank g (Nat.le_refl _))
  have build := build_at s sym v src m pos g (tm+t₁) pk room field
  obtain ⟨pre,post,keys,len,route⟩ :=
    run_selected p s sym v pad payload a b d ((tm+t₁)+t₂) pk leftEnd sep blank
  refine ⟨pre,post,keys,len,?_⟩
  intro extra
  let off := (skipped p pre).length
  let t₃ := off+2+returnCost r (d+1)
  let rest := t₃+extra
  have h1 := timed_handoff seeker (sequence stage tailProg) src pos (2*b) tm pk pos g pk
    t₁ (t₂+rest) (tagged m f) m true fit (by omega) seek
  have h2 := timed_handoff stage tailProg src pos g (tm+t₁) pk 0 (g+1) high
    t₂ rest m (RankWriter.resultTape m g r) true fit room build
  have h3 : travelRun tailProg src rest
      (beginAt tailProg 0 (g+1) ((tm+t₁)+t₂) high (RankWriter.resultTape m g r)) =
      installed (steps src extra (entryFrame leftEnd (off+1) (2*b) (((tm+t₁)+t₂)+t₃) high m)) :=
    route extra
  exact h1.trans (congrArg (liftConfig (simState seeker.states))
    (h2.trans (congrArg (liftConfig (simState stage.states)) h3)))

theorem row_count_le_tokens {n : Nat} (table : Rows n) (ks : List (Dispatch.Key n)) :
    ks.length ≤ (rowsWord table ks).length := by
  induction ks with
  | nil => exact Nat.le_refl 0
  | cons k ks ih =>
    have nonempty : 0 < (actionWord (table k)).length := by
      cases table k with
      | halt answer => cases answer <;> exact Nat.zero_lt_succ 0
      | move next v di dw => exact Nat.zero_lt_succ _
    simp only [rowsWord,List.length_append,List.length_cons]
    omega

/-- Uniform overhead up to executor entry. The length includes all padding.
The gap is measured in logical marker slots. -/
theorem dispatch_time_le (p : TapeMachine.Program) (s : Fin p.states) (sym : TapeMachine.InputSymbol)
    (v : Option Bool) (pad : TapeMachine.Word) (pos gap : Nat)
    (pre post : List (Dispatch.Key p.states))
    (keys : Dispatch.keys p.states=pre++(s,sym,v)::post)
    (field : Reads (description p ++ pad) pos (Encoding.encodeIndex s.val))
    (rankEq : pre.length=RankWriter.rowRank s sym v) :
    let r := RankWriter.rowRank s sym v
    let off := (skipped p pre).length
    seekTime gap + (RankWriter.buildTime r (pos+s.val) + (off+2+returnCost r gap)) ≤
      5*(description p ++ pad).length + 4*gap + 11 := by
  have fieldFit := (RankWriter.field_end _ s.val pos field).2
  have rankFit : RankWriter.rowRank s sym v ≤ (skipped p pre).length := by
    rw [←rankEq]
    have count := row_count_le_tokens (tableOf p) pre
    simp only [skipped,List.length_append]
    omega
  have offFit : (skipped p pre).length ≤ (description p ++ pad).length := by
    rw [layout_word p pre post (s,sym,v) keys pad,List.length_append]
    exact Nat.le_add_right _ _
  dsimp only [seekTime,RankWriter.buildTime,returnCost]
  omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.UniversalDispatch
