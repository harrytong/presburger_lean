module

public import PresburgerTableauWriter

/-! Emit the portion of the closed history sentence preceding its packed tick.
The outer dimension and exclusive mask use the input-dependent level. The three
row tests use the successor level for the square tableau. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter

def literal (w : TapeMachine.Word) : Fragment := .arithmetic (.fixed w)

def closingPart : Fragment :=
  ahead ([.ex,.ex,.ex,.ex,.ex,.ex,.ex,.ex,.conj] ++ bindPrefix (indexAt (s:=8) 2))
    (.cat (.arithmetic dimensionPart)
      (ahead ([.conj] ++ bindPrefix (indexAt (s:=8) 1))
        (.cat (.indexed .mask)
          (literal ([.conj] ++ Encoding.encodeFormula (Original.less (slot (s:=8) 0) (slot 2)))))))

def closingContext (k : Nat) (f : Original.Syntax 8) : Original.Syntax 0 :=
  Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.closeWords (.conj (Dispatch.PackedTick.bindAt (indexAt 2) (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.dimension k 8))
    (.conj (Dispatch.PackedTick.bindAt (indexAt 1) (Dispatch.PackedTick.PowerRun.ClosedRun.maskLimit k 8))
      (.conj (Original.less (slot 0) (slot 2)) f)))

theorem closing_word (k : Nat) (f : Original.Syntax 8) :
    spell k closingPart ++ Encoding.encodeFormula f = Encoding.encodeFormula (closingContext k f) := by
  simp only [closingPart,ahead_word,literal,spell,render,closingContext,Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.closeWords,
    Encoding.encodeFormula,bind_word,List.cons_append,List.nil_append,List.append_assoc,
    layoutFor,mask_word k 8,dimension_render k 8]

def oneRowPart : Fragment := ahead (front 28 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.oneRow 0 0)) (rowPart 0)

theorem oneRow_word (k : Nat) :
    spell k oneRowPart = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.oneRow k 0) := by
  have h := front_rest 28 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.oneRow k 0)
  change front 28 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.oneRow 0 0) ++ Encoding.encodeFormula
    (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.pad (show 14 ≤ 14+14 by decide) (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.rowTest k 0)) = _ at h
  rw [Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.pad_word] at h
  exact (ahead_word k _ _).trans ((congrArg (_ ++ ·) (row_word k 0)).trans h)

def leftRowPart : Fragment := ahead (front 28 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.leftRow 0 0)) (rowPart 0)

theorem leftRow_word (k : Nat) :
    spell k leftRowPart = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.leftRow k 0) := by
  have h := front_rest 28 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.leftRow k 0)
  change front 28 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.leftRow 0 0) ++ Encoding.encodeFormula
    (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.pad (show 14 ≤ 21+14 by decide) (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.rowTest k 0)) = _ at h
  rw [Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.pad_word] at h
  exact (ahead_word k _ _).trans ((congrArg (_ ++ ·) (row_word k 0)).trans h)

def rightRowPart : Fragment := ahead (front 28 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.rightRow 0 0)) (rowPart 0)

theorem rightRow_word (k : Nat) :
    spell k rightRowPart = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.rightRow k 0) := by
  have h := front_rest 28 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.rightRow k 0)
  change front 28 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.rightRow 0 0) ++ Encoding.encodeFormula
    (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.pad (show 14 ≤ 21+14 by decide) (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.rowTest k 0)) = _ at h
  rw [Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.pad_word] at h
  exact (ahead_word k _ _).trans ((congrArg (_ ++ ·) (row_word k 0)).trans h)


def guards (p : TapeMachine.Program) (b : Bool) (f : Original.Syntax 21) : Original.Syntax 21 :=
  .conj (.imp (.eq (slot 12) .zero) (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.startTest p 0))
    (.conj (.imp (.eq (slot 12) (slot 13)) (.eq (slot 4)
      (Term.numeral (Dispatch.PackedTick.controlCode (q:=p.states) (.inr b)))))
      (.imp (.eq (slot 11) (.succ (slot 12))) f))

def pairOpening (p : TapeMachine.Program) (b : Bool) : Fragment :=
  ahead [.imp] (.cat (pair .conj leftRowPart rightRowPart)
    (literal (front 3 (guards p b (.eq .zero .zero)))))

theorem guards_word (p : TapeMachine.Program) (b : Bool) (f : Original.Syntax 21) :
    front 3 (guards p b (.eq .zero .zero)) ++ Encoding.encodeFormula f =
      Encoding.encodeFormula (guards p b f) := front_rest 3 (guards p b f)

theorem pair_opening_word (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) (b : Bool) :
    spell k (pairOpening p b) ++ Encoding.encodeFormula (Dispatch.PackedTick.formula p w k 0) =
      Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.pairTest p w k 0 b) := by
  let f := Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.pad (show 11 ≤ 21 by decide) (Dispatch.PackedTick.formula p w k 0)
  have hf : Encoding.encodeFormula (Dispatch.PackedTick.formula p w k 0) = Encoding.encodeFormula f :=
    (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.pad_word _ _).symm
  change _ = Encoding.encodeFormula (Original.Syntax.imp (.conj (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.leftRow k 0) (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.rightRow k 0))
    (guards p b f))
  rw [hf]
  simp only [pairOpening,ahead_word,pair_word,leftRow_word,rightRow_word,literal,spell,render,
    Encoding.encodeFormula,List.cons_append,List.nil_append,List.append_assoc,guards_word]

def existsReading (f : Original.Syntax 14) : Original.Syntax 8 :=
  .all (.imp (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.leAt (indexAt 0) (indexAt 1)) (Dispatch.PackedTick.PowerRun.exMid f))

def allReadings (f : Original.Syntax 21) : Original.Syntax 8 :=
  .all (.all (.imp (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.leAt (indexAt 1) (indexAt 2)) (.imp (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.leAt (indexAt 0) (indexAt 2))
    (Dispatch.PackedTick.bindAt (indexAt 3) (Dispatch.PackedTick.PowerRun.allPairs f)))))

theorem exists_opening (f : Original.Syntax 14) :
    front 7 (existsReading (.eq .zero .zero)) ++ Encoding.encodeFormula f =
      Encoding.encodeFormula (existsReading f) := front_rest 7 (existsReading f)

theorem all_opening (f : Original.Syntax 21) :
    front 16 (allReadings (.eq .zero .zero)) ++ Encoding.encodeFormula f =
      Encoding.encodeFormula (allReadings f) := front_rest 16 (allReadings f)

def bodyOpening (p : TapeMachine.Program) (b : Bool) : Fragment :=
  ahead [.conj] (.cat (ahead (front 7 (existsReading (.eq .zero .zero))) oneRowPart)
    (ahead (front 16 (allReadings (.eq .zero .zero))) (pairOpening p b)))

theorem body_opening_word (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) (b : Bool) :
    spell k (bodyOpening p b) ++ Encoding.encodeFormula (Dispatch.PackedTick.formula p w k 0) =
      Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.body p w k 0 b) := by
  change _ = Encoding.encodeFormula (Original.Syntax.conj (existsReading (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.oneRow k 0))
    (allReadings (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.pairTest p w k 0 b)))
  simp only [bodyOpening,ahead_word,spell,oneRow_word,Encoding.encodeFormula,
    List.cons_append,List.nil_append,exists_opening,List.append_assoc,pair_opening_word,all_opening]

/-- The continuation begins at the first token of the packed tick. -/
def headerSchedule (p : TapeMachine.Program) (c : Nat) (b neg : Bool) (tail : Schedule) : Schedule :=
  prependPass (sign neg) (emit c closingPart (emit (c+1) (bodyOpening p b) tail))

theorem header_identity (p : TapeMachine.Program) (k : Nat) (b : Bool) :
    spell k closingPart ++ spell (k+1) (bodyOpening p b) = historyPrefix p k b := by
  let tick := Encoding.encodeFormula (Dispatch.PackedTick.formula p [] (k+1) 0)
  have h : (spell k closingPart ++ spell (k+1) (bodyOpening p b)) ++ tick =
      historyPrefix p k b ++ tick := by
    unfold tick
    rw [List.append_assoc,body_opening_word,closing_word,history_word]; rfl
  exact List.append_cancel_right h

theorem header_output (p : TapeMachine.Program) (c : Nat) (b neg : Bool) (tail : Schedule)
    (w : TapeMachine.Word) :
    words (headerSchedule p c b neg tail).last w (headerSchedule p c b neg tail).passes =
      sign neg ++ (historyPrefix p (w.length+c) b ++ words tail.last w tail.passes) := by
  unfold headerSchedule
  rw [prepend_word,emit_word,emit_word,← Nat.add_assoc w.length c 1,
    ← List.append_assoc (spell (w.length+c) closingPart),header_identity]

theorem header_counts (p : TapeMachine.Program) (b : Bool) :
    passesNeeded closingPart = 14 ∧ passesNeeded (bodyOpening p b) = 579 := ⟨rfl,rfl⟩

theorem header_rewinds (p : TapeMachine.Program) (c : Nat) (b neg : Bool) (tail : Schedule) :
    (headerSchedule p c b neg tail).passes.length = 593 + tail.passes.length := by
  simp only [headerSchedule,prepend_count,emit_count,(header_counts p b).1,(header_counts p b).2]
  omega

def headerOnly (p : TapeMachine.Program) (c : Nat) (b neg : Bool) : Schedule :=
  headerSchedule p c b neg ⟨[],emptyPass⟩

def headerTokens (p : TapeMachine.Program) (k : Nat) (b neg : Bool) :=
  (sign neg).length + (3*(44387*(k+1)+106482)+1233+p.start.val+
    Dispatch.PackedTick.controlCode (q:=p.states) (.inr b)+(3095*k+7034))

theorem header_length (p : TapeMachine.Program) (k : Nat) (b neg : Bool) :
    (sign neg ++ historyPrefix p k b).length = headerTokens p k b neg := by
  rw [List.length_append,prefix_length]; rfl

theorem header_run (p : TapeMachine.Program) (c : Nat) (b neg : Bool) (w : TapeMachine.Word) :
    let t := ticksFor 593 w.length (headerTokens p (w.length+c) b neg)
    TapeMachine.after (program (headerOnly p c b neg)) w t =
      view (.inr true) (w.length+1) (bits (sign neg ++ historyPrefix p (w.length+c) b)) t := by
  have hw : words (headerOnly p c b neg).last w (headerOnly p c b neg).passes =
      sign neg ++ historyPrefix p (w.length+c) b := by
    simp only [headerOnly,header_output,words,empty_stream,List.append_nil]
  have hc : (headerOnly p c b neg).passes.length = 593 := by
    simp only [headerOnly,header_rewinds,List.length_nil,Nat.add_zero]
  simpa only [duration_exact,hw,hc,header_length,ticksFor] using schedule_run (headerOnly p c b neg) w

theorem header_halts (p : TapeMachine.Program) (c : Nat) (b neg : Bool) (w : TapeMachine.Word) :
    let S := headerTokens p (w.length+c) b neg
    TapeMachine.Halts (program (headerOnly p c b neg)) w true (ticksFor 593 w.length S) (4*S+1) := by
  dsimp only
  unfold TapeMachine.Halts
  have h := header_run p c b neg w
  dsimp only at h
  rw [h]
  refine ⟨rfl,rfl,?_⟩
  change (bits (sign neg ++ historyPrefix p (w.length+c) b)).length+1 = _
  rw [bits_length,header_length]

theorem finish_sentence (p : TapeMachine.Program) (c : Nat) (b neg : Bool) (w : TapeMachine.Word)
    (tail : Schedule) (ht : words tail.last w tail.passes =
      Encoding.encodeFormula (Dispatch.PackedTick.formula p w ((w.length+c)+1) 0)) :
    words (headerSchedule p c b neg tail).last w (headerSchedule p c b neg tail).passes =
      Encoding.encodeFormula (sentence p w (w.length+c) b neg) := by
  rw [header_output,ht,history_word,sentence_word]

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter
