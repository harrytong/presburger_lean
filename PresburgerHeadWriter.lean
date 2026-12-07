module

public import PresburgerScanWriter

/-! A finite block table writes one token word per scanned input symbol. The
head-position compiler emits the unary endmarker numeral during the input pass. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter

structure Table where
  word : TapeMachine.InputSymbol → TapeMachine.Word
  cap : Nat
  bound : ∀ s, (bits (word s)).length ≤ cap

def suffixWord (a : Table) : TapeMachine.Word → TapeMachine.Word
  | [] => a.word .rightEnd
  | t::ts => a.word (.token t) ++ suffixWord a ts

def stream (a : Table) (w : TapeMachine.Word) := a.word .leftEnd ++ suffixWord a w

def block (a : Table) (s : TapeMachine.InputSymbol) := bits (a.word s)

def phase (a : Table) (j : Nat) : Fin (a.cap+1) :=
  ⟨j%(a.cap+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

/-- The phase is the offset in the current chunk. Exhaustion of a nonfinal
chunk advances the input head; exhaustion at the right marker halts. -/
def program (a : Table) : TapeMachine.Program where
  states := a.cap+1
  start := phase a 0
  transition q s _ :=
    match (block a s).drop q.val with
    | b::_ => .move (phase a (q.val+1)) (some b) .stay .right
    | [] => if s = .rightEnd then .halt true else .move (phase a 0) none .right .stay

def live (a : Table) (j pos : Nat) (out : List Bool) (time : Nat) : TapeMachine.Config (a.cap+1) :=
  ⟨.inl (phase a j),pos,out.length,image out,time,out.length+1⟩

theorem bit_tick (a : Table) (s : TapeMachine.InputSymbol) (w : TapeMachine.Word) (j pos time : Nat) (out rest : List Bool)
    (b : Bool) (hj : j < a.cap+1) (hp : pos ≤ w.length+1) (hs : TapeMachine.scanInput w pos = s)
    (hr : (block a s).drop j = b::rest) :
    TapeMachine.tick (program a) w (live a j pos out time) = live a (j+1) pos (out++[b]) (time+1) := by
  have hv : (phase a j).val = j := Nat.mod_eq_of_lt hj
  simp only [TapeMachine.tick,live,program,hs,hv,hr,TapeMachine.perform,TapeMachine.shift,min_eq_left hp,
    List.length_append,List.length_cons,List.length_nil,
    max_eq_right (Nat.le_succ (out.length+1))]
  exact congrArg
    (fun tape => (⟨.inl (phase a (j+1)), pos, out.length+1, tape, time+1,
      (out.length+1).succ⟩ : TapeMachine.Config (a.cap+1)))
    (image_write out b)

theorem emit_rest (a : Table) (s : TapeMachine.InputSymbol) (w : TapeMachine.Word) (pos : Nat)
    (hp : pos ≤ w.length+1) (hs : TapeMachine.scanInput w pos = s) (rest : List Bool) :
    ∀ (j time : Nat) (out : List Bool), j+rest.length ≤ a.cap →
      (block a s).drop j = rest → TapeMachine.after (program a) w time = live a j pos out time →
      TapeMachine.after (program a) w (time+rest.length) =
        live a (j+rest.length) pos (out++rest) (time+rest.length) := by
  induction rest with
  | nil => intro j time out _ _ h; simpa using h
  | cons b rest ih =>
    intro j time out cap hr start
    have hj : j+1+rest.length ≤ a.cap := by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using cap
    have next : TapeMachine.after (program a) w (time+1) = live a (j+1) pos (out++[b]) (time+1) :=
      (congrArg (TapeMachine.tick (program a) w) start).trans
        (bit_tick a s w j pos time out rest b (by omega) hp hs hr)
    have tailEq : (block a s).drop (j+1) = rest :=
      (drop_next _ _).trans (congrArg List.tail hr)
    have result := ih (j+1) (time+1) (out++[b]) hj tailEq next
    simpa only [List.length_cons,List.append_assoc,List.cons_append,List.nil_append,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using result

theorem emit_block (a : Table) (s : TapeMachine.InputSymbol) (w : TapeMachine.Word) (pos time : Nat) (out : List Bool)
    (hp : pos ≤ w.length+1) (hs : TapeMachine.scanInput w pos = s)
    (start : TapeMachine.after (program a) w time = live a 0 pos out time) :
    TapeMachine.after (program a) w (time+(block a s).length) =
      live a (block a s).length pos (out++block a s) (time+(block a s).length) := by
  simpa only [Nat.zero_add] using
    emit_rest a s w pos hp hs (block a s) 0 time out (by simpa only [Nat.zero_add, block] using a.bound s) rfl start

theorem advance_block (a : Table) (s : TapeMachine.InputSymbol) (w : TapeMachine.Word) (pos time : Nat) (out : List Bool)
    (hs : TapeMachine.scanInput w pos = s) (hn : s ≠ .rightEnd) (hp : pos+1 ≤ w.length+1)
    (start : TapeMachine.after (program a) w time = live a 0 pos out time) :
    TapeMachine.after (program a) w (time+(block a s).length+1) =
      live a 0 (pos+1) (out++block a s) (time+(block a s).length+1) := by
  have endRow := emit_block a s w pos time out (by omega) hs start
  have hv : (phase a (block a s).length).val = (block a s).length :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (a.bound s))
  rw [TapeMachine.after,endRow]
  simp only [TapeMachine.tick,live,program,hs,hv,drop_end,ite_eq_right hn,TapeMachine.perform,TapeMachine.shift,min_eq_left hp,
    max_self]
  exact congrArg
    (fun tape => { live a 0 (pos+1) (out++block a s) (time+(block a s).length+1) with tape := tape })
    (image_blank (out++block a s))

def cost (a : Table) (w : TapeMachine.Word) := (bits (suffixWord a w)).length+w.length+1

def finished (a : Table) (pos : Nat) (out : List Bool) (time : Nat) : TapeMachine.Config (a.cap+1) :=
  ⟨.inr true,pos,out.length,image out,time,out.length+1⟩

theorem emit_suffix (a : Table) (w : TapeMachine.Word) : ∀ (pre : TapeMachine.Word) (time : Nat) (out : List Bool),
    TapeMachine.after (program a) (pre++w) time = live a 0 (pre.length+1) out time →
    TapeMachine.after (program a) (pre++w) (time+cost a w) =
      finished a ((pre++w).length+1) (out++bits (suffixWord a w)) (time+cost a w) := by
  induction w with
  | nil =>
    intro pre time out start
    simp only [List.append_nil] at start ⊢
    have hs : TapeMachine.scanInput pre (pre.length+1) = .rightEnd := by simpa using scan_suffix pre []
    have last := emit_block a .rightEnd pre (pre.length+1) time out (Nat.le_refl _) hs start
    have hv : (phase a (block a .rightEnd).length).val = (block a .rightEnd).length :=
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (a.bound .rightEnd))
    have ht : time+cost a [] = time+(block a .rightEnd).length+1 := by
      simp [cost,suffixWord,block,Nat.add_assoc]
    rw [ht,TapeMachine.after,last]
    simp only [TapeMachine.tick,live,program,hs,hv,drop_end,ite_true,TapeMachine.perform,finished,
      suffixWord]
    simp only [block]
  | cons t ts ih =>
    intro pre time out start
    let w := pre++(t::ts)
    let len := (block a (.token t)).length
    have hp : pre.length+1+1 ≤ w.length+1 := by
      change pre.length+1+1 ≤ (pre++(t::ts)).length+1
      simp only [List.length_append,List.length_cons]
      omega
    have step := advance_block a (.token t) w (pre.length+1) time out (scan_suffix pre (t::ts))
      (by intro h; cases h) hp start
    have he : (pre++[t])++ts = w := by simp [w,List.append_assoc]
    have jp : (pre++[t]).length+1 = pre.length+1+1 := by simp
    have start' : TapeMachine.after (program a) ((pre++[t])++ts) (time+len+1) =
        live a 0 ((pre++[t]).length+1) (out++block a (.token t)) (time+len+1) := by
      rw [he,jp]
      exact step
    have last := ih (pre++[t]) (time+len+1) (out++block a (.token t)) start'
    have duration : time+len+1+cost a ts = time+cost a (t::ts) := by
      simp only [cost,suffixWord,bits_append,List.length_append,List.length_cons,len,block]
      omega
    rw [he,duration] at last
    simpa only [w,suffixWord,bits_append,block,List.append_assoc] using last

def emitted (a : Table) (w : TapeMachine.Word) := bits (stream a w)

def ticks (a : Table) (w : TapeMachine.Word) := (emitted a w).length+w.length+2

theorem writer_run (a : Table) (w : TapeMachine.Word) :
    TapeMachine.after (program a) w (ticks a w) = finished a (w.length+1) (emitted a w) (ticks a w) := by
  have init : TapeMachine.after (program a) w 0 = live a 0 0 [] 0 := rfl
  have step := advance_block a .leftEnd w 0 0 [] rfl (by decide) (by omega) init
  have next : TapeMachine.after (program a) ([]++w) ((block a .leftEnd).length+1) =
      live a 0 (([] : TapeMachine.Word).length+1) (block a .leftEnd) ((block a .leftEnd).length+1) := by
    simpa using step
  have last := emit_suffix a w [] _ _ next
  have duration : (block a .leftEnd).length+1+cost a w = ticks a w := by
    simp only [ticks,emitted,stream,bits_append,List.length_append,cost,block]
    omega
  rw [duration] at last
  simpa only [List.nil_append,emitted,stream,bits_append,block] using last

theorem writer_halts (a : Table) (w : TapeMachine.Word) :
    TapeMachine.Halts (program a) w true (ticks a w) ((emitted a w).length+1) := by
  unfold TapeMachine.Halts
  rw [writer_run]
  exact ⟨rfl,rfl,rfl⟩


/-- Tokens through the first successor of the right-end position. -/
def headerWord : TapeMachine.Word :=
  [.ex,.ex,.conj,.eq,.var,.indexStep,.indexEnd,.succ]

def tailWord (n : Nat) (d : TapeMachine.Motion) : TapeMachine.Word :=
  .conj :: (Encoding.encodeFormula (shiftFormula (s:=n+4) d (slot 2) (slot 0)) ++
    Encoding.encodeFormula (clipFormula (s:=n+4) (slot 0) (slot 1) (slot 3)))

theorem tail_scope (n : Nat) (d : TapeMachine.Motion) : tailWord n d = tailWord 0 d := by
  cases d <;> rfl

def headChunk (d : TapeMachine.Motion) : TapeMachine.InputSymbol → TapeMachine.Word
  | .leftEnd => headerWord
  | .token _ => [.succ]
  | .rightEnd => .zero :: tailWord 0 d

def overhead : TapeMachine.Motion → Nat
  | .left => 77
  | .stay => 64
  | .right => 65

theorem end_size (d : TapeMachine.Motion) :
    (headChunk d .rightEnd).length + headerWord.length = overhead d := by
  cases d <;> rfl

def headTable (d : TapeMachine.Motion) : Table where
  word := headChunk d
  cap := 4*(headChunk d .rightEnd).length
  bound := by
    intro s
    rw [bits_length]
    cases s with
    | rightEnd => exact Nat.le_refl _
    | leftEnd => cases d <;> decide
    | token t =>
      change 4 ≤ 4*(headChunk d .rightEnd).length
      cases d <;> decide

theorem head_states (d : TapeMachine.Motion) :
    (program (headTable d)).states = match d with
      | .left => 277 | .stay => 225 | .right => 229 := by
  cases d <;> rfl

theorem numeral_tail (d : TapeMachine.Motion) (w : TapeMachine.Word) (n : Nat) :
    Encoding.encodeTerm (Term.numeral (n:=n) w.length) ++ tailWord 0 d =
      suffixWord (headTable d) w := by
  induction w with
  | nil => rfl
  | cons t ts ih => exact congrArg (List.cons Encoding.Token.succ) ih

theorem head_word (d : TapeMachine.Motion) (w : TapeMachine.Word) (n : Nat) :
    Encoding.encodeFormula (headFormula w n d) = stream (headTable d) w := by
  change headerWord ++ (Encoding.encodeTerm (Term.numeral (n:=n+4) w.length) ++ tailWord n d) =
    headerWord ++ suffixWord (headTable d) w
  rw [tail_scope n d,numeral_tail]

theorem head_ticks (d : TapeMachine.Motion) (w : TapeMachine.Word) :
    ticks (headTable d) w = 5*w.length + 4*overhead d + 2 := by
  unfold ticks emitted
  rw [bits_length,← head_word d w 0,head_length]
  cases d <;> simp only [overhead] <;> omega

theorem head_run (d : TapeMachine.Motion) (w : TapeMachine.Word) (n : Nat) :
    TapeMachine.after (program (headTable d)) w (5*w.length+4*overhead d+2) =
      finished (headTable d) (w.length+1) (bits (Encoding.encodeFormula (headFormula w n d)))
        (5*w.length+4*overhead d+2) := by
  simpa only [head_ticks,emitted,head_word] using writer_run (headTable d) w

theorem head_halts (d : TapeMachine.Motion) (w : TapeMachine.Word) :
    TapeMachine.Halts (program (headTable d)) w true
      (5*w.length+4*overhead d+2) (4*(w.length+overhead d)+1) := by
  have h := writer_halts (headTable d) w
  rw [head_ticks,emitted,bits_length,← head_word d w 0,head_length] at h
  cases d <;> exact h

theorem input_word (a : TapeMachine.InputSymbol) (d : TapeMachine.Motion)
    (w : TapeMachine.Word) (n : Nat) :
    Encoding.encodeFormula (inputFormula w n a d) =
      .conj :: ((ScanWriter.chunk a .leftEnd ++ ScanWriter.suffixWord a w) ++ stream (headTable d) w) := by
  simp only [inputFormula,Encoding.encodeFormula,ScanWriter.scan_word,head_word]

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter
