module

public import PresburgerDispatchWriter

/-! A writer for the whole closed, unpadded tableau sentence at a fixed level.
The input-dependent packed tick occurs at the end of the prefix word. All tokens
before it can therefore be emitted at the first left endmarker. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter

/-- Follow the last child through the four constructors surrounding the tick.
Return the tokens preceding that child; stop at an unsupported constructor. -/
def front : Nat → {n : Nat} → Original.Syntax n → TapeMachine.Word
  | 0, _, _ => []
  | d+1, _, .ex a => .ex :: front d a
  | d+1, _, .all a => .all :: front d a
  | d+1, _, .conj a b => .conj :: (Encoding.encodeFormula a ++ front d b)
  | d+1, _, .imp a b => .imp :: (Encoding.encodeFormula a ++ front d b)
  | _+1, _, _ => []

def restWord : Nat → {n : Nat} → Original.Syntax n → TapeMachine.Word
  | 0, _, a => Encoding.encodeFormula a
  | d+1, _, .ex a => restWord d a
  | d+1, _, .all a => restWord d a
  | d+1, _, .conj _ b => restWord d b
  | d+1, _, .imp _ b => restWord d b
  | _+1, _, a => Encoding.encodeFormula a

theorem front_rest (d : Nat) {n : Nat} (a : Original.Syntax n) :
    front d a ++ restWord d a = Encoding.encodeFormula a := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    cases a <;> simp only [front,restWord,List.cons_append,List.nil_append,
      List.append_assoc,ih,Encoding.encodeFormula]

/-- Eight closing binders and three conjunctions, followed by seventeen body
constructors (including ten universal binders) and four pair-test constructors. -/
def historyDepth : Nat := 8+3+17+4

def historyPrefix (p : TapeMachine.Program) (k : Nat) (b : Bool) : TapeMachine.Word :=
  front historyDepth (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.historySentence p [] k b)

theorem front_fixed (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) (b : Bool) :
    front historyDepth (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.historySentence p w k b) = historyPrefix p k b := by
  rfl

theorem rest_tick (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) (b : Bool) :
    restWord historyDepth (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.historySentence p w k b) =
      Encoding.encodeFormula (Dispatch.PackedTick.formula p w (k+1) 0) := by
  exact Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.pad_word (show 11 ≤ 21 by decide) (Dispatch.PackedTick.formula p w (k+1) 0)

theorem history_word (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) (b : Bool) :
    historyPrefix p k b ++ Encoding.encodeFormula (Dispatch.PackedTick.formula p w (k+1) 0) =
      Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.historySentence p w k b) := by
  have h := front_rest historyDepth (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.historySentence p w k b)
  rw [front_fixed,rest_tick] at h
  exact h

theorem prefix_length (p : TapeMachine.Program) (k : Nat) (b : Bool) :
    (historyPrefix p k b).length =
      3*(44387*(k+1)+106482)+1233+p.start.val+
      Dispatch.PackedTick.controlCode (q:=p.states) (.inr b)+(3095*k+7034) := by
  have h := congrArg List.length (history_word p [] k b)
  rw [List.length_append,Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.sentence_overhead,Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.body_length] at h
  omega

/-- Insert a literal word in the first pass, including for a single-pass schedule. -/
def prependPass (s : TapeMachine.Word) : Schedule → Schedule
  | ⟨[],z⟩ => ⟨[],frame s [] z⟩
  | ⟨a::xs,z⟩ => ⟨frame s [] a :: xs,z⟩

theorem prepend_word (s w : TapeMachine.Word) (sch : Schedule) :
    words (prependPass s sch).last w (prependPass s sch).passes =
      s ++ words sch.last w sch.passes := by
  rcases sch with ⟨xs,z⟩
  cases xs <;> simp only [prependPass,words,frame_stream,List.append_nil,List.append_assoc]

theorem prepend_count (s : TapeMachine.Word) (sch : Schedule) :
    (prependPass s sch).passes.length = sch.passes.length := by
  rcases sch with ⟨xs,z⟩
  cases xs <;> rfl

/-- The answer b specifies which halt to encode. The independent flag c
chooses whether the writer emits a leading negation. -/
def sentence (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) (b c : Bool) :
    Original.Syntax 0 :=
  if c then .neg (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.historySentence p w k b) else Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.historySentence p w k b

def sign (c : Bool) : TapeMachine.Word := if c then [.neg] else []

theorem sentence_word (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) (b c : Bool) :
    sign c ++ Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.historySentence p w k b) =
      Encoding.encodeFormula (sentence p w k b c) := by
  cases c <;> rfl

def schedule (p : TapeMachine.Program) (k : Nat) (b c : Bool) : Schedule :=
  prependPass (sign c ++ historyPrefix p k b) (tickSchedule p (k+1) 0)

theorem output_word (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) (b c : Bool) :
    words (schedule p k b c).last w (schedule p k b c).passes =
      Encoding.encodeFormula (sentence p w k b c) := by
  unfold schedule
  rw [prepend_word,tick_word,List.append_assoc,history_word,sentence_word]

theorem rewind_count (p : TapeMachine.Program) (k : Nat) (b c : Bool) :
    (schedule p k b c).passes.length = 96*p.states+1 := by
  unfold schedule
  rw [prepend_count,pass_count]

def elapsed (q L S : Nat) := 4*S + (96*q+1)*(2*L+3) + L+2

theorem writer_run (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) (b c : Bool) :
    let code := Encoding.encodeFormula (sentence p w k b c)
    let t := elapsed p.states w.length code.length
    TapeMachine.after (program (schedule p k b c)) w t =
      view (.inr true) (w.length+1) (bits code) t := by
  simpa only [duration_exact,output_word,rewind_count,elapsed] using schedule_run (schedule p k b c) w

theorem writer_halts (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) (b c : Bool) :
    let S := (Encoding.encodeFormula (sentence p w k b c)).length
    TapeMachine.Halts (program (schedule p k b c)) w true (elapsed p.states w.length S) (4*S+1) := by
  dsimp only
  unfold TapeMachine.Halts
  have run := writer_run p w k b c
  dsimp only at run
  rw [run]
  exact ⟨rfl,rfl,congrArg (· + 1) (bits_length _)⟩

theorem sentence_correct (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) (b c : Bool)
    (fit : p.states+2 ≤ radix k) :
    let H := ∃ t < radix k, ∃ s ≤ radix k, TapeMachine.Halts p w b t s
    Original.eval (sentence p w k b c) emptyEnv ↔ (if c then ¬ H else H) := by
  have h := Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.history_correct p w k b fit
  cases c with
  | false => exact h
  | true => exact not_congr h

/-- A length-indexed family realizing the unpadded query from the reduction. -/
def queryProgram (p : TapeMachine.Program) (L : Nat) (c : Bool) : TapeMachine.Program :=
  program (schedule p (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.level p L) true c)

theorem query_run (p : TapeMachine.Program) (L : Nat) (c : Bool) (w : TapeMachine.Word)
    (hL : w.length = L) :
    let code := Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.query p w c)
    let t := elapsed p.states L code.length
    TapeMachine.after (queryProgram p L c) w t = view (.inr true) (L+1) (bits code) t := by
  subst L
  exact writer_run p w (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.level p w.length) true c

theorem query_time_bound (p : TapeMachine.Program) (w : TapeMachine.Word) (c : Bool) :
    elapsed p.states w.length (Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.query p w c)).length ≤
      elapsed p.states w.length (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.outputLength p w.length) := by
  unfold elapsed
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.query_bound p w c)) _) _) _

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter
