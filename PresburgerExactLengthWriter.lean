module

public import PresburgerUniformHistoryWriter

/-! One preliminary pass emits the unused universal quantifiers in the original
exact-length reduction. On each input token, the pass emits the difference between
the prescribed slope and the total length written for that token by the later
passes. The left endmarker supplies the constant part of the difference. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter

def output (s : Schedule) (w : TapeMachine.Word) : TapeMachine.Word :=
  words s.last w s.passes

def tokenWeight (z : Table) (t : Encoding.Token) : List Table → Nat
  | [] => (z.word (.token t)).length
  | a::xs => (a.word (.token t)).length + tokenWeight z t xs

def weightOf (s : Schedule) (t : Encoding.Token) := tokenWeight s.last t s.passes

theorem stream_cons_length (a : Table) (t : Encoding.Token) (w : TapeMachine.Word) :
    (stream a (t::w)).length = (a.word (.token t)).length + (stream a w).length := by
  simp only [stream,suffixWord,List.length_append]; omega

theorem words_cons_length (z : Table) (xs : List Table) (t : Encoding.Token) (w : TapeMachine.Word) :
    (words z (t::w) xs).length = tokenWeight z t xs + (words z w xs).length := by
  induction xs with
  | nil => exact stream_cons_length z t w
  | cons a xs ih =>
    simp only [words,tokenWeight,List.length_append,stream_cons_length,ih]; omega

theorem output_cons (s : Schedule) (t : Encoding.Token) (w : TapeMachine.Word) :
    (output s (t::w)).length = weightOf s t + (output s w).length :=
  words_cons_length s.last s.passes t w

theorem repeated_length (s : Schedule) (t : Encoding.Token) (m : Nat) :
    (output s (List.replicate m t)).length = weightOf s t * m + (output s []).length := by
  induction m with
  | zero => simp only [List.replicate_zero,Nat.mul_zero,Nat.zero_add]
  | succ m ih =>
    rw [List.replicate_succ,output_cons,ih,Nat.mul_succ]; omega

def Fits (s : Schedule) (a b : Nat) : Prop :=
  ∀ w : TapeMachine.Word, (output s w).length ≤ a*w.length+b

theorem constant_fits (s : Schedule) (a b : Nat) (bound : Fits s a b) :
    (output s []).length ≤ b := by
  simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add] using bound []

/-- A coefficient larger than the slope already violates the bound on b+1 copies. -/
theorem weight_fits (s : Schedule) (a b : Nat) (bound : Fits s a b) (t : Encoding.Token) :
    weightOf s t ≤ a := by
  by_contra hn
  have bad : a+1 ≤ weightOf s t := by omega
  have lo := Nat.mul_le_mul_right (b+1) bad
  have hi := bound (List.replicate (b+1) t)
  rw [repeated_length,List.length_replicate] at hi
  rw [Nat.add_mul,Nat.one_mul] at lo
  omega

def fill (d : Nat) : TapeMachine.Word := List.replicate d Encoding.Token.all

theorem fill_append (x y : Nat) : fill x ++ fill y = fill (x+y) := by
  simp only [fill,List.replicate_add]

theorem quantify_word (A : Original.Syntax 0) (d n : Nat) :
    Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.quantify A d n) = fill d ++ Encoding.encodeFormula A := by
  induction d generalizing n with
  | zero => exact Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.pad_word (Nat.zero_le n) A
  | succ d ih =>
    simp only [Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.quantify,Encoding.encodeFormula,ih,fill,List.replicate_succ,List.cons_append]

def padChunk (s : Schedule) (a b : Nat) : TapeMachine.InputSymbol → TapeMachine.Word
  | .leftEnd => fill (b-(output s []).length)
  | .token t => fill (a-weightOf s t)
  | .rightEnd => []

def paddingPass (s : Schedule) (a b : Nat) : Table where
  word := padChunk s a b
  cap := 4*(a+b)
  bound := by
    intro sym
    cases sym <;> simp only [padChunk,bits_length,fill,List.length_replicate,List.length_nil] <;> omega

def variableGap (s : Schedule) (a : Nat) : TapeMachine.Word → Nat
  | [] => 0
  | t::w => (a-weightOf s t) + variableGap s a w

theorem padding_suffix (s : Schedule) (a b : Nat) (w : TapeMachine.Word) :
    suffixWord (paddingPass s a b) w = fill (variableGap s a w) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    change fill (a-weightOf s t) ++ suffixWord (paddingPass s a b) w =
      fill ((a-weightOf s t)+variableGap s a w)
    rw [ih,fill_append]

def gap (s : Schedule) (a b : Nat) (w : TapeMachine.Word) :=
  (b-(output s []).length) + variableGap s a w

theorem padding_stream (s : Schedule) (a b : Nat) (w : TapeMachine.Word) :
    stream (paddingPass s a b) w = fill (gap s a b w) := by
  change fill (b-(output s []).length) ++ suffixWord (paddingPass s a b) w = _
  rw [padding_suffix,fill_append]; rfl

theorem balance (s : Schedule) (a b : Nat) (bound : Fits s a b) (w : TapeMachine.Word) :
    gap s a b w + (output s w).length = a*w.length+b := by
  have base := constant_fits s a b bound
  induction w with
  | nil => simp only [gap,variableGap,List.length_nil,Nat.mul_zero,Nat.add_zero,Nat.zero_add]; omega
  | cons t w ih =>
    have hw := weight_fits s a b bound t
    simp only [gap,variableGap,output_cons,List.length_cons,Nat.mul_succ] at ih ⊢
    omega

def padded (s : Schedule) (a b : Nat) : Schedule := beforePass (paddingPass s a b) s

theorem padded_output (s : Schedule) (a b : Nat) (bound : Fits s a b) (w : TapeMachine.Word) :
    output (padded s a b) w = fill (a*w.length+b-(output s w).length) ++ output s w := by
  have h := balance s a b bound w
  have hg : gap s a b w = a*w.length+b-(output s w).length := by omega
  change stream (paddingPass s a b) w ++ output s w = _
  rw [padding_stream,hg]

def baseSchedule (p : TapeMachine.Program) (neg : Bool) := uniformHistory p (p.states+2) true neg

theorem base_word (p : TapeMachine.Program) (neg : Bool) (w : TapeMachine.Word) :
    output (baseSchedule p neg) w = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.query p w neg) :=
  history_output p (p.states+2) true neg w

theorem reduction_fits (p : TapeMachine.Program) (neg : Bool) :
    Fits (baseSchedule p neg) (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.slope p) (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.intercept p) := by
  intro w
  rw [base_word]
  exact Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.query_bound p w neg

def exactSchedule (p : TapeMachine.Program) (neg : Bool) : Schedule :=
  padded (baseSchedule p neg) (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.slope p) (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.intercept p)

def targetSentence (p : TapeMachine.Program) (neg : Bool) (w : TapeMachine.Word) :=
  Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.reduction p w neg (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.outputLength p w.length)

theorem exact_word (p : TapeMachine.Program) (neg : Bool) (w : TapeMachine.Word) :
    output (exactSchedule p neg) w = Encoding.encodeFormula (targetSentence p neg w) := by
  rw [exactSchedule,padded_output _ _ _ (reduction_fits p neg),base_word]
  exact (quantify_word (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.query p w neg) _ 0).symm

theorem exact_length (p : TapeMachine.Program) (neg : Bool) (w : TapeMachine.Word) :
    (Encoding.encodeFormula (targetSentence p neg w)).length = Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.outputLength p w.length :=
  Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.reduction_length p w neg _ (Nat.le_refl _)

theorem exact_rewinds (p : TapeMachine.Program) (neg : Bool) :
    (exactSchedule p neg).passes.length = historyCost p+1 := by
  change (baseSchedule p neg).passes.length+1 = _
  exact congrArg (· + 1) (history_count p (p.states+2) true neg)

def exactTime (p : TapeMachine.Program) (L : Nat) :=
  ticksFor (historyCost p+1) L (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.outputLength p L)

theorem exact_run (p : TapeMachine.Program) (neg : Bool) (w : TapeMachine.Word) :
    TapeMachine.after (program (exactSchedule p neg)) w (exactTime p w.length) =
      view (.inr true) (w.length+1) (bits (Encoding.encodeFormula (targetSentence p neg w)))
        (exactTime p w.length) := by
  have word := exact_word p neg w
  unfold output at word
  simpa only [duration_exact,word,exact_length,exact_rewinds,exactTime,ticksFor] using
    schedule_run (exactSchedule p neg) w

theorem exact_halts (p : TapeMachine.Program) (neg : Bool) (w : TapeMachine.Word) :
    TapeMachine.Halts (program (exactSchedule p neg)) w true (exactTime p w.length)
      (4*Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.outputLength p w.length+1) := by
  unfold TapeMachine.Halts
  rw [exact_run]
  refine ⟨rfl,rfl,?_⟩
  change (bits (Encoding.encodeFormula (targetSentence p neg w))).length+1 = _
  rw [bits_length,exact_length]

theorem time_affine (p : TapeMachine.Program) (L : Nat) :
    exactTime p L =
      (4*Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.slope p + 2*(historyCost p+1) + 1)*L +
        (4*Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.intercept p + 3*(historyCost p+1) + 2) := by
  unfold exactTime ticksFor Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.outputLength
  ring

theorem exact_reduction (p : TapeMachine.Program) (neg : Bool) (w : TapeMachine.Word) :
    ∃ A : Original.Syntax 0,
      TapeMachine.after (program (exactSchedule p neg)) w (exactTime p w.length) =
        view (.inr true) (w.length+1) (bits (Encoding.encodeFormula A)) (exactTime p w.length) ∧
      (Encoding.encodeFormula A).length = Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.outputLength p w.length ∧
      (Original.eval A emptyEnv ↔ Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.sourceAnswer p w neg) :=
  ⟨targetSentence p neg w,exact_run p neg w,exact_length p neg w,Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.reduction_correct p w neg _⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter
