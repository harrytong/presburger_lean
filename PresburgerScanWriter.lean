module

public import PresburgerHistoryReduction

/-! A finite-control writer for the input-observation subformula of the history
reduction. It consumes the source word itself, including both endmarkers. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter

def nodeWord (hit : Bool) : TapeMachine.Word :=
  (if hit then [.disj,.eq,.var,.indexEnd,.zero] else []) ++
    [.ex,.conj,.eq,.var,.indexStep,.indexEnd,.succ,.var,.indexEnd]

theorem node_word (hit : Bool) (n : Nat) (tail : Original.Syntax (n+2)) :
    Encoding.encodeFormula (scanNode n hit tail) = nodeWord hit ++ Encoding.encodeFormula tail := by
  cases hit <;> rfl

def chunk (a : TapeMachine.InputSymbol) : TapeMachine.InputSymbol → TapeMachine.Word
  | .rightEnd => if a = .rightEnd then [.eq,.zero,.zero] else [.neg,.eq,.zero,.zero]
  | .leftEnd => nodeWord (decide (TapeMachine.InputSymbol.leftEnd = a))
  | .token t => nodeWord (decide (TapeMachine.InputSymbol.token t = a))

def suffixWord (a : TapeMachine.InputSymbol) : TapeMachine.Word → TapeMachine.Word
  | [] => chunk a .rightEnd
  | t::ts => chunk a (.token t) ++ suffixWord a ts

theorem suffix_word (a : TapeMachine.InputSymbol) (w : TapeMachine.Word) (n : Nat) :
    Encoding.encodeFormula (suffixScan a w n) = suffixWord a w := by
  induction w generalizing n with
  | nil => by_cases h : a = .rightEnd <;> simp [suffixScan,suffixWord,chunk,h,Encoding.encodeFormula,Encoding.encodeTerm]
  | cons t ts ih => exact (node_word _ _ _).trans (congrArg (chunk a (.token t) ++ ·) (ih (n+1)))

theorem scan_word (a : TapeMachine.InputSymbol) (w : TapeMachine.Word) (n : Nat) :
    Encoding.encodeFormula (scanFormula w a n) = chunk a .leftEnd ++ suffixWord a w :=
  (node_word _ _ _).trans (congrArg (chunk a .leftEnd ++ ·) (suffix_word a w (n+1)))

def nibble (t : Encoding.Token) : List Bool :=
  let v := (ComputabilityFoundation.tokenToFin t).val
  [v.testBit 0,v.testBit 1,v.testBit 2,v.testBit 3]

theorem nibble_injective : Function.Injective nibble := by
  intro x y
  cases x <;> cases y <;> decide

def bits : TapeMachine.Word → List Bool
  | [] => []
  | t::ts => nibble t ++ bits ts

theorem bits_append (u v : TapeMachine.Word) : bits (u++v) = bits u ++ bits v := by
  induction u with
  | nil => rfl
  | cons t u ih => simp only [List.cons_append,bits,ih,List.append_assoc]

theorem bits_length (w : TapeMachine.Word) : (bits w).length = 4*w.length := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    simp only [bits,List.length_append,ih,List.length_cons,Nat.mul_succ]
    change 4 + 4*ts.length = 4*ts.length + 4
    omega

def block (a s : TapeMachine.InputSymbol) := bits (chunk a s)

theorem block_fits (a s : TapeMachine.InputSymbol) : (block a s).length ≤ 56 := by
  rw [block,bits_length]
  cases s with
  | leftEnd => simp only [chunk,nodeWord]; split <;> decide
  | token t => simp only [chunk,nodeWord]; split <;> decide
  | rightEnd => simp only [chunk]; split <;> decide

/-- A work tape with a contiguous binary word starting at address zero. -/
def image : List Bool → Nat → Option Bool
  | [], _ => none
  | b::_, 0 => some b
  | _::bs, i+1 => image bs i

theorem image_end (bs : List Bool) : image bs bs.length = none := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact ih

theorem image_write (out : List Bool) (b : Bool) :
    (fun i => if i = out.length then some b else image out i) = image (out++[b]) := by
  funext i
  induction out generalizing i with
  | nil => cases i <;> rfl
  | cons a out ih =>
    cases i with
    | zero => rfl
    | succ i => simpa only [List.length_cons,List.cons_append,image,Nat.succ.injEq] using ih i

theorem image_blank (out : List Bool) :
    (fun i => if i = out.length then none else image out i) = image out := by
  funext i
  by_cases h : i = out.length
  · subst i
    simp [image_end]
  · simp only [ite_eq_right h]

def phase (j : Nat) : Fin 57 := ⟨j%57,Nat.mod_lt _ (by decide)⟩

/-- The phase is the offset in the current chunk. Exhaustion of a nonfinal
chunk advances the input head; exhaustion at the right marker halts. -/
def program (a : TapeMachine.InputSymbol) : TapeMachine.Program where
  states := 57
  start := phase 0
  transition q s _ :=
    match (block a s).drop q.val with
    | b::_ => .move (phase (q.val+1)) (some b) .stay .right
    | [] => if s = .rightEnd then .halt true else .move (phase 0) none .right .stay

def live (j pos : Nat) (out : List Bool) (time : Nat) : TapeMachine.Config 57 :=
  ⟨.inl (phase j),pos,out.length,image out,time,out.length+1⟩

theorem drop_next (xs : List Bool) (j : Nat) : xs.drop (j+1) = (xs.drop j).tail := by
  induction j generalizing xs with
  | zero => cases xs <;> rfl
  | succ j ih => cases xs with
    | nil => rfl
    | cons x xs => exact ih xs

theorem drop_end (xs : List Bool) : xs.drop xs.length = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem bit_tick (a s : TapeMachine.InputSymbol) (w : TapeMachine.Word) (j pos time : Nat) (out rest : List Bool)
    (b : Bool) (hj : j < 57) (hp : pos ≤ w.length+1) (hs : TapeMachine.scanInput w pos = s)
    (hr : (block a s).drop j = b::rest) :
    TapeMachine.tick (program a) w (live j pos out time) = live (j+1) pos (out++[b]) (time+1) := by
  have hv : (phase j).val = j := Nat.mod_eq_of_lt hj
  simp only [TapeMachine.tick,live,program,hs,hv,hr,TapeMachine.perform,TapeMachine.shift,min_eq_left hp,
    List.length_append,List.length_cons,List.length_nil,
    max_eq_right (Nat.le_succ (out.length+1))]
  exact congrArg
    (fun tape => (⟨.inl (phase (j+1)), pos, out.length+1, tape, time+1,
      (out.length+1).succ⟩ : TapeMachine.Config 57))
    (image_write out b)

theorem emit_rest (a s : TapeMachine.InputSymbol) (w : TapeMachine.Word) (pos : Nat)
    (hp : pos ≤ w.length+1) (hs : TapeMachine.scanInput w pos = s) (rest : List Bool) :
    ∀ (j time : Nat) (out : List Bool), j+rest.length ≤ 56 →
      (block a s).drop j = rest → TapeMachine.after (program a) w time = live j pos out time →
      TapeMachine.after (program a) w (time+rest.length) =
        live (j+rest.length) pos (out++rest) (time+rest.length) := by
  induction rest with
  | nil => intro j time out _ _ h; simpa using h
  | cons b rest ih =>
    intro j time out cap hr start
    have hj : j+1+rest.length ≤ 56 := by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using cap
    have next : TapeMachine.after (program a) w (time+1) = live (j+1) pos (out++[b]) (time+1) :=
      (congrArg (TapeMachine.tick (program a) w) start).trans
        (bit_tick a s w j pos time out rest b (by omega) hp hs hr)
    have tailEq : (block a s).drop (j+1) = rest :=
      (drop_next _ _).trans (congrArg List.tail hr)
    have result := ih (j+1) (time+1) (out++[b]) hj tailEq next
    simpa only [List.length_cons,List.append_assoc,List.cons_append,List.nil_append,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using result

theorem emit_block (a s : TapeMachine.InputSymbol) (w : TapeMachine.Word) (pos time : Nat) (out : List Bool)
    (hp : pos ≤ w.length+1) (hs : TapeMachine.scanInput w pos = s)
    (start : TapeMachine.after (program a) w time = live 0 pos out time) :
    TapeMachine.after (program a) w (time+(block a s).length) =
      live (block a s).length pos (out++block a s) (time+(block a s).length) := by
  simpa only [Nat.zero_add] using
    emit_rest a s w pos hp hs (block a s) 0 time out (by simpa using block_fits a s) rfl start

theorem advance_block (a s : TapeMachine.InputSymbol) (w : TapeMachine.Word) (pos time : Nat) (out : List Bool)
    (hs : TapeMachine.scanInput w pos = s) (hn : s ≠ .rightEnd) (hp : pos+1 ≤ w.length+1)
    (start : TapeMachine.after (program a) w time = live 0 pos out time) :
    TapeMachine.after (program a) w (time+(block a s).length+1) =
      live 0 (pos+1) (out++block a s) (time+(block a s).length+1) := by
  have endRow := emit_block a s w pos time out (by omega) hs start
  have hv : (phase (block a s).length).val = (block a s).length :=
    Nat.mod_eq_of_lt (by have := block_fits a s; omega)
  rw [TapeMachine.after,endRow]
  simp only [TapeMachine.tick,live,program,hs,hv,drop_end,ite_eq_right hn,TapeMachine.perform,TapeMachine.shift,min_eq_left hp,
    max_self]
  exact congrArg
    (fun tape => { live 0 (pos+1) (out++block a s) (time+(block a s).length+1) with tape := tape })
    (image_blank (out++block a s))

def cost (a : TapeMachine.InputSymbol) (w : TapeMachine.Word) := (bits (suffixWord a w)).length+w.length+1

def finished (pos : Nat) (out : List Bool) (time : Nat) : TapeMachine.Config 57 :=
  ⟨.inr true,pos,out.length,image out,time,out.length+1⟩

theorem scan_suffix (pre w : TapeMachine.Word) : TapeMachine.scanInput (pre++w) (pre.length+1) =
    match w with | [] => .rightEnd | t::_ => .token t := by
  let readSymbol : Option Encoding.Token → TapeMachine.InputSymbol := fun token =>
    match token with
    | some t => .token t
    | none => .rightEnd
  have h : (pre++w)[pre.length]? = w[0]? := by
    induction pre with
    | nil => rfl
    | cons t pre ih => exact ih
  change readSymbol ((pre++w)[pre.length]?) = _
  exact (congrArg readSymbol h).trans (by cases w <;> rfl)

theorem emit_suffix (a : TapeMachine.InputSymbol) (w : TapeMachine.Word) : ∀ (pre : TapeMachine.Word) (time : Nat) (out : List Bool),
    TapeMachine.after (program a) (pre++w) time = live 0 (pre.length+1) out time →
    TapeMachine.after (program a) (pre++w) (time+cost a w) =
      finished ((pre++w).length+1) (out++bits (suffixWord a w)) (time+cost a w) := by
  induction w with
  | nil =>
    intro pre time out start
    simp only [List.append_nil] at start ⊢
    have hs : TapeMachine.scanInput pre (pre.length+1) = .rightEnd := by simpa using scan_suffix pre []
    have last := emit_block a .rightEnd pre (pre.length+1) time out (Nat.le_refl _) hs start
    have hv : (phase (block a .rightEnd).length).val = (block a .rightEnd).length :=
      Nat.mod_eq_of_lt (by have := block_fits a TapeMachine.InputSymbol.rightEnd; omega)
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
        live 0 ((pre++[t]).length+1) (out++block a (.token t)) (time+len+1) := by
      rw [he,jp]
      exact step
    have last := ih (pre++[t]) (time+len+1) (out++block a (.token t)) start'
    have duration : time+len+1+cost a ts = time+cost a (t::ts) := by
      simp only [cost,suffixWord,bits_append,List.length_append,List.length_cons,len,block]
      omega
    rw [he,duration] at last
    simpa only [w,suffixWord,bits_append,block,List.append_assoc] using last

def emitted (a : TapeMachine.InputSymbol) (w : TapeMachine.Word) := bits (Encoding.encodeFormula (scanFormula w a 0))

def ticks (a : TapeMachine.InputSymbol) (w : TapeMachine.Word) := (emitted a w).length+w.length+2

theorem writer_run (a : TapeMachine.InputSymbol) (w : TapeMachine.Word) :
    TapeMachine.after (program a) w (ticks a w) = finished (w.length+1) (emitted a w) (ticks a w) := by
  have init : TapeMachine.after (program a) w 0 = live 0 0 [] 0 := rfl
  have step := advance_block a .leftEnd w 0 0 [] rfl (by decide) (by omega) init
  have next : TapeMachine.after (program a) ([]++w) ((block a .leftEnd).length+1) =
      live 0 (([] : TapeMachine.Word).length+1) (block a .leftEnd) ((block a .leftEnd).length+1) := by
    simpa using step
  have last := emit_suffix a w [] _ _ next
  have duration : (block a .leftEnd).length+1+cost a w = ticks a w := by
    simp only [ticks,emitted,scan_word,bits_append,List.length_append,cost,block]
    omega
  rw [duration] at last
  simpa only [List.nil_append,emitted,scan_word,bits_append,block] using last

theorem writer_halts (a : TapeMachine.InputSymbol) (w : TapeMachine.Word) :
    TapeMachine.Halts (program a) w true (ticks a w) ((emitted a w).length+1) := by
  unfold TapeMachine.Halts
  rw [writer_run]
  exact ⟨rfl,rfl,rfl⟩

theorem writer_bound (a : TapeMachine.InputSymbol) (w : TapeMachine.Word) : ticks a w ≤ 57*w.length+74 := by
  have h := scan_bound w a 0
  unfold ticks emitted
  rw [bits_length]
  omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter
