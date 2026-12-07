module

public import PresburgerLevelWriter

/-! Uniform finite-control writers for recursive mask and address queries.
The first input pass emits a fixed opening and one composition layer per token.
The remaining arithmetic template is generated at the two-level capacity offset. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter

def copies (u : TapeMachine.Word) : Nat → TapeMachine.Word
  | 0 => []
  | d+1 => u ++ copies u d

structure Layout where
  opening : TapeMachine.Word
  layerWord : TapeMachine.Word
  body : Template

def layoutWord (k : Nat) (a : Layout) :=
  a.opening ++ (copies a.layerWord k ++ render (k+2) a.body)

def chunk (a : Layout) (c : Nat) : TapeMachine.InputSymbol → TapeMachine.Word
  | .leftEnd => a.opening
  | .token _ => a.layerWord
  | .rightEnd => copies a.layerWord c

def firstPass (a : Layout) (c : Nat) : Table where
  word := chunk a c
  cap := max (bits a.opening).length
    (max (bits a.layerWord).length (bits (copies a.layerWord c)).length)
  bound := by
    intro s
    cases s <;> simp only [chunk]
    all_goals first
      | exact le_max_left _ _
      | exact le_trans (le_max_left _ _) (le_max_right _ _)
      | exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem layers_tail (a : Layout) (c : Nat) (w : TapeMachine.Word) :
    suffixWord (firstPass a c) w = copies a.layerWord (w.length+c) := by
  induction w with
  | nil => simp only [suffixWord,firstPass,chunk,List.length_nil,Nat.zero_add]
  | cons t w ih =>
    have h : (t::w).length+c = (w.length+c)+1 := by simp only [List.length_cons]; omega
    change a.layerWord ++ suffixWord (firstPass a c) w = _
    rw [h,copies,ih]

theorem first_word (a : Layout) (c : Nat) (w : TapeMachine.Word) :
    stream (firstPass a c) w = a.opening ++ copies a.layerWord (w.length+c) :=
  congrArg (a.opening ++ ·) (layers_tail a c w)

/-- Retain a supplied continuation so this writer can be used inside a larger sentence. -/
def assemble (a : Layout) (c : Nat) (tail : Schedule) : Schedule :=
  let arith := compile (c+2) a.body tail
  ⟨firstPass a c :: arith.passes,arith.last⟩

theorem assemble_word (a : Layout) (c : Nat) (tail : Schedule) (w : TapeMachine.Word) :
    words (assemble a c tail).last w (assemble a c tail).passes =
      layoutWord (w.length+c) a ++ words tail.last w tail.passes := by
  change stream (firstPass a c) w ++ words (compile (c+2) a.body tail).last w
    (compile (c+2) a.body tail).passes = _
  rw [first_word,compile_word]
  simp only [layoutWord,List.append_assoc,Nat.add_assoc]

theorem assemble_count (a : Layout) (c : Nat) (tail : Schedule) :
    (assemble a c tail).passes.length = (occurrences a.body+1)+tail.passes.length := by
  simp only [assemble,List.length_cons,compile_count]
  omega

def squarePart : Template := plugPart (s:=2) (indexAt 0) (indexAt 0) (indexAt 1) correctedPart

def digitPart : Template := tag .ex (binary .conj
  (plugPart (s:=5) (indexAt 2) (indexAt 2) (indexAt 0) correctedPart)
  (literalFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.digitCases 0)))

theorem square_render (k n : Nat) :
    render (k+2) squarePart = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.squareFormula k n) := by
  simp only [Dispatch.PackedTick.PowerRun.ClosedRun.squareFormula,productAt,plug_tokens,← corrected_render]; rfl

theorem digit_render (k n : Nat) :
    render (k+2) digitPart = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.digit k n) := by
  simp only [Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.digit,productAt,plug_tokens,← corrected_render,Encoding.encodeFormula]; rfl

def squareLayer := front 4 (Dispatch.PackedTick.PowerRun.ClosedRun.powerFormula 0 1 0)
def addressLayer := front 7 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.blockFormula 0 1 0)

theorem square_layer_word (n : Nat) (f : Original.Syntax (n+5)) :
    squareLayer ++ Encoding.encodeFormula f = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.twice n f) :=
  front_rest 4 (Dispatch.PackedTick.PowerRun.ClosedRun.twice n f)

theorem address_layer_word (n : Nat) (f : Original.Syntax (n+10)) :
    addressLayer ++ Encoding.encodeFormula f = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.joinDigits n f) :=
  front_rest 7 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.joinDigits n f)

theorem layer_lengths : squareLayer.length = 40 ∧ addressLayer.length = 114 := by
  have s := congrArg List.length (square_layer_word 0 (Dispatch.PackedTick.PowerRun.ClosedRun.squareFormula 0 3))
  have j := congrArg List.length (address_layer_word 0 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.digit 0 6))
  rw [List.length_append,Dispatch.PackedTick.PowerRun.ClosedRun.twice_length] at s
  rw [List.length_append,Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.join_length] at j
  constructor <;> omega

theorem power_word (k h n : Nat) :
    copies squareLayer h ++ render (k+2) squarePart = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.powerFormula k h n) := by
  induction h generalizing n with
  | zero => exact square_render k n
  | succ h ih =>
    change (squareLayer ++ copies squareLayer h) ++ render (k+2) squarePart = _
    rw [List.append_assoc,ih (n+3)]; exact square_layer_word n _

theorem block_word (k h n : Nat) :
    copies addressLayer h ++ render (k+2) digitPart = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.blockFormula k h n) := by
  induction h generalizing n with
  | zero => exact digit_render k n
  | succ h ih =>
    change (addressLayer ++ copies addressLayer h) ++ render (k+2) digitPart = _
    rw [List.append_assoc,ih (n+6)]; exact address_layer_word n _

def maskLayout : Layout := ⟨front 2 (Dispatch.PackedTick.PowerRun.ClosedRun.maskLimit 0 0),squareLayer,squarePart⟩
def addressLayout : Layout := ⟨front 4 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.address 0 0),addressLayer,digitPart⟩

theorem mask_word (k n : Nat) :
    layoutWord k maskLayout = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.maskLimit k n) := by
  change front 2 (Dispatch.PackedTick.PowerRun.ClosedRun.maskLimit 0 0) ++ (copies squareLayer k ++ render (k+2) squarePart) = _
  rw [power_word k k n]; exact front_rest 2 (Dispatch.PackedTick.PowerRun.ClosedRun.maskLimit k n)

theorem address_word (k n : Nat) :
    layoutWord k addressLayout = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.address k n) := by
  change front 4 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.address 0 0) ++ (copies addressLayer k ++ render (k+2) digitPart) = _
  rw [block_word k k n]; exact front_rest 4 (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.address k n)

def bitPart : Template :=
  tag .ex (tag .ex (tag .ex (tag .ex
    (binary .conj (literalFormula (s:=6) (.eq (slot 2) (.succ (.add (slot 3) (slot 3)))))
      (binary .conj (literalFormula (s:=6) (Original.less (slot 0) (slot 4)))
        (binary .conj (plugPart (s:=6) (indexAt 4) (indexAt 2) (indexAt 1) correctedPart)
          (literalFormula (s:=6) (.eq (slot 5) (.add (slot 0) (slot 1))))))))))

theorem bit_render (k n : Nat) :
    render (k+2) bitPart = Encoding.encodeFormula (bitFormula k n) := by
  simp only [bitFormula,productAt,plug_tokens,← corrected_render,Encoding.encodeFormula]; rfl

def slotsPart {s : Nat} (u m : Fin s) : Template :=
  .cat (.fixed (front 4 (bitAtSlots 0 u m))) bitPart

theorem slots_render {s : Nat} (k : Nat) (u m : Fin s) :
    render (k+2) (slotsPart u m) = Encoding.encodeFormula (bitAtSlots k u m) := by
  change front 4 (bitAtSlots 0 u m) ++ render (k+2) bitPart = _
  rw [bit_render k s]; exact front_rest 4 (bitAtSlots k u m)

def symbolPart (a : Option Bool) : Template :=
  let present := slotsPart (s:=3) (indexAt 2) (indexAt 0)
  match a with
  | none => tag .neg present
  | some false => binary .conj present (tag .neg bitPart)
  | some true => binary .conj present bitPart

theorem symbol_render (k n : Nat) (a : Option Bool) :
    render (k+2) (symbolPart a) = Encoding.encodeFormula (symbolFormula k n a) := by
  cases a with
  | none => simp only [symbolFormula,Encoding.encodeFormula,← slots_render]; rfl
  | some b =>
    cases b <;> simp only [symbolFormula,Encoding.encodeFormula,← slots_render,← bit_render] <;> rfl

def surround (before : TapeMachine.Word) (a : Layout) (afterPart : Template) : Layout :=
  ⟨before ++ a.opening,a.layerWord,.cat a.body afterPart⟩

theorem surround_word (k : Nat) (before : TapeMachine.Word) (a : Layout) (t : Template) :
    layoutWord k (surround before a t) = before ++ (layoutWord k a ++ render (k+2) t) := by
  simp only [surround,layoutWord,render,List.append_assoc]

def bitLayout : Layout := surround ([.ex,.conj] ++ bindPrefix (indexAt (s:=3) 1))
  addressLayout (slotsPart (s:=3) (indexAt 2) (indexAt 0))

def symbolLayout (a : Option Bool) : Layout := surround ([.ex,.conj] ++ bindPrefix (indexAt (s:=4) 3))
  addressLayout (symbolPart a)

theorem indexed_bit_word (k n : Nat) :
    layoutWord k bitLayout = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.indexedBit k n) := by
  unfold bitLayout
  rw [surround_word,address_word k (n+2)]
  simp only [Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.indexedBit,Encoding.encodeFormula,bind_word,← slots_render,List.cons_append,List.nil_append,List.append_assoc]; rfl

theorem indexed_symbol_word (k n : Nat) (a : Option Bool) :
    layoutWord k (symbolLayout a) = Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.indexedSymbol k n a) := by
  unfold symbolLayout
  rw [surround_word,address_word k (n+3),symbol_render k (n+1)]
  simp only [Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.indexedSymbol,Encoding.encodeFormula,bind_word,List.cons_append,List.nil_append,List.append_assoc]; rfl

inductive Query where
  | mask
  | addressOf
  | trackBit
  | symbol : Option Bool → Query

def arity : Query → Nat
  | .mask => 1
  | .addressOf | .trackBit => 2
  | .symbol _ => 3

def sourceFormula (k n : Nat) : (r : Query) → Original.Syntax (n+arity r)
  | .mask => Dispatch.PackedTick.PowerRun.ClosedRun.maskLimit k n
  | .addressOf => Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.address k n
  | .trackBit => Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.indexedBit k n
  | .symbol a => Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.indexedSymbol k n a

def layoutFor : Query → Layout
  | .mask => maskLayout
  | .addressOf => addressLayout
  | .trackBit => bitLayout
  | .symbol a => symbolLayout a

theorem source_word (r : Query) (k n : Nat) :
    layoutWord k (layoutFor r) = Encoding.encodeFormula (sourceFormula k n r) := by
  cases r with
  | mask => exact mask_word k n
  | addressOf => exact address_word k n
  | trackBit => exact indexed_bit_word k n
  | symbol a => exact indexed_symbol_word k n a

def rewinds : Query → Nat
  | .mask | .addressOf => 13
  | .trackBit | .symbol none => 25
  | .symbol (some _) => 37

theorem rewinds_exact (r : Query) : occurrences (layoutFor r).body+1 = rewinds r := by
  cases r with
  | mask => rfl
  | addressOf => rfl
  | trackBit => rfl
  | symbol a =>
    cases a with
    | none => rfl
    | some b => cases b <;> rfl

def tokens (k : Nat) : Query → Nat
  | .mask => 2860*k+6924
  | .addressOf => 2934*k+6986
  | .trackBit => 5754*k+13994
  | .symbol none => 5754*k+13997
  | .symbol (some false) => 8574*k+20974
  | .symbol (some true) => 8574*k+20973

theorem tokens_exact (r : Query) (k n : Nat) :
    (Encoding.encodeFormula (sourceFormula k n r)).length = tokens k r := by
  cases r with
  | mask => exact Dispatch.PackedTick.PowerRun.ClosedRun.maskLimit_length k n
  | addressOf => exact Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.address_length k n
  | trackBit => exact Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.indexedBit_length k n
  | symbol a =>
    change (Encoding.encodeFormula (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.indexedSymbol k n a)).length = _
    rw [Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.indexedSymbol_length,symbol_length]
    cases a with
    | none => change (2820*k+6998)+(2934*k+6999) = 5754*k+13997; omega
    | some b =>
      cases b
      · change (5640*k+13975)+(2934*k+6999) = 8574*k+20974
        omega
      · change (5640*k+13974)+(2934*k+6999) = 8574*k+20973
        omega

def writerSchedule (r : Query) (c : Nat) := assemble (layoutFor r) c ⟨[],emptyPass⟩
def writerTime (r : Query) (c L : Nat) := 4*tokens (L+c) r + rewinds r*(2*L+3)+L+2

theorem writer_run (r : Query) (c n : Nat) (w : TapeMachine.Word) :
    TapeMachine.after (program (writerSchedule r c)) w (writerTime r c w.length) =
      view (.inr true) (w.length+1) (bits (Encoding.encodeFormula (sourceFormula (w.length+c) n r)))
        (writerTime r c w.length) := by
  have hw : words (writerSchedule r c).last w (writerSchedule r c).passes =
      Encoding.encodeFormula (sourceFormula (w.length+c) n r) := by
    simp only [writerSchedule,assemble_word,words,empty_stream,List.append_nil,source_word r (w.length+c) n]
  have hc : (writerSchedule r c).passes.length = rewinds r := by
    simp only [writerSchedule,assemble_count,rewinds_exact,List.length_nil,Nat.add_zero]
  simpa only [duration_exact,hw,hc,tokens_exact,writerTime] using schedule_run (writerSchedule r c) w

theorem writer_halts (r : Query) (c : Nat) (w : TapeMachine.Word) :
    TapeMachine.Halts (program (writerSchedule r c)) w true (writerTime r c w.length)
      (4*tokens (w.length+c) r+1) := by
  unfold TapeMachine.Halts
  rw [writer_run r c 0 w]
  refine ⟨rfl,rfl,?_⟩
  change (bits (Encoding.encodeFormula (sourceFormula (w.length+c) 0 r))).length+1 = _
  rw [bits_length,tokens_exact]

theorem tape_read_writer (c n len : Nat) (w : TapeMachine.Word) (ρ : Env n)
    (t : Nat → Option Bool) (j : Nat) (a : Option Bool) (hlen : len ≤ radix (w.length+c)) (hj : j < len) :
    ∃ A : Original.Syntax (n+3),
      TapeMachine.after (program (writerSchedule (.symbol a) c)) w (writerTime (.symbol a) c w.length) =
        view (.inr true) (w.length+1) (bits (Encoding.encodeFormula A)) (writerTime (.symbol a) c w.length) ∧
      (Original.eval A (push (track len payload t) (push (track len occupied t) (push j ρ))) ↔ t j=a) := by
  exact ⟨Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.indexedSymbol (w.length+c) n a,writer_run (.symbol a) c n w,
    Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.read_symbol (w.length+c) n len ρ t j hlen hj a⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter
