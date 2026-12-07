module

public import PresburgerHeadWriter

/-! Two bounded block tables share one append-only output tape. The first pass
moves left on finishing its final block. A rewind state walks to the left marker
and starts the second pass without disturbing the output. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass

structure Tables where
  first : Table
  second : Table

def table (p : Tables) : Bool → Table
  | false => p.first
  | true => p.second

def span (p : Tables) := max p.first.cap p.second.cap + 1

theorem fits (p : Tables) (pass : Bool) (s : TapeMachine.InputSymbol) :
    (block (table p pass) s).length < span p := by
  cases pass with
  | false => exact Nat.lt_succ_of_le ((p.first.bound s).trans (le_max_left _ _))
  | true => exact Nat.lt_succ_of_le ((p.second.bound s).trans (le_max_right _ _))

def state (p : Tables) (pass : Bool) (j : Nat) : Fin (2*span p+1) :=
  let r := j % span p
  ⟨(if pass then span p else 0)+r, by
    have h : r < span p := Nat.mod_lt _ (Nat.zero_lt_succ _)
    cases pass <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.zero_add] <;> omega⟩

def rewind (p : Tables) : Fin (2*span p+1) := ⟨2*span p,Nat.lt_succ_self _⟩

def decode (p : Tables) (q : Fin (2*span p+1)) : Option (Bool × Nat) :=
  if q.val < span p then some (false,q.val)
  else if q.val < 2*span p then some (true,q.val-span p) else none

theorem decode_state (p : Tables) (pass : Bool) (j : Nat) (h : j < span p) :
    decode p (state p pass j) = some (pass,j) := by
  have h₁ : ¬ span p+j < span p := by omega
  have h₂ : span p+j < 2*span p := by omega
  have h₃ : span p+j-span p = j := by omega
  cases pass <;> simp only [decode,state,Bool.false_eq_true,ite_false,ite_true,Nat.zero_add,
    Nat.mod_eq_of_lt h,ite_eq_left h,ite_eq_right h₁,ite_eq_left h₂,h₃]

theorem decode_rewind (p : Tables) : decode p (rewind p) = none := by
  have h : ¬ 2*span p < span p := by omega
  simp [decode,rewind,h]

def branch (p : Tables) (pass : Bool) (j : Nat) (s : TapeMachine.InputSymbol) :
    TapeMachine.Action (2*span p+1) :=
  match (block (table p pass) s).drop j with
  | b::_ => .move (state p pass (j+1)) (some b) .stay .right
  | [] => if s = .rightEnd then
            (if pass then .halt true else .move (rewind p) none .left .stay)
          else .move (state p pass 0) none .right .stay

def program (p : Tables) : TapeMachine.Program where
  states := 2*span p+1
  start := state p false 0
  transition q s _ :=
    match decode p q with
    | some (pass,j) => branch p pass j s
    | none => if s = .leftEnd then .move (state p true 0) none .stay .stay
              else .move (rewind p) none .left .stay

def view {q : Nat} (c : Sum (Fin q) Bool) (pos : Nat) (out : List Bool) (time : Nat) :
    TapeMachine.Config q := ⟨c,pos,out.length,image out,time,out.length+1⟩

private theorem blank_step_config {q : Nat} (c : Sum (Fin q) Bool) (pos : Nat)
    (out : List Bool) (time : Nat) :
    (⟨c, pos, out.length, fun i => if i = out.length then none else image out i,
      time, out.length+1⟩ : TapeMachine.Config q) = view c pos out time :=
  congrArg (fun tape => (⟨c, pos, out.length, tape, time, out.length+1⟩ : TapeMachine.Config q))
    (image_blank out)

def writing (p : Tables) (pass : Bool) (j pos : Nat) (out : List Bool) (time : Nat) :=
  view (.inl (state p pass j)) pos out time

def endPass (p : Tables) (pass : Bool) (L : Nat) (out : List Bool) (time : Nat) :=
  if pass then view (q:=2*span p+1) (.inr true) (L+1) out time
  else view (.inl (rewind p)) L out time

theorem bit_tick (p : Tables) (pass : Bool) (s : TapeMachine.InputSymbol) (w : TapeMachine.Word)
    (j pos time : Nat) (out rest : List Bool) (b : Bool) (hj : j < span p)
    (hp : pos ≤ w.length+1) (hs : TapeMachine.scanInput w pos = s)
    (hr : (block (table p pass) s).drop j = b::rest) :
    TapeMachine.tick (program p) w (writing p pass j pos out time) =
      writing p pass (j+1) pos (out++[b]) (time+1) := by
  simp only [TapeMachine.tick,writing,view,program,hs,decode_state p pass j hj,branch,hr,
    TapeMachine.perform,TapeMachine.shift,min_eq_left hp,List.length_append,
    List.length_cons,List.length_nil,max_eq_right (Nat.le_succ (out.length+1))]
  exact congrArg
    (fun tape => (⟨.inl (state p pass (j+1)), pos, out.length+1, tape, time+1,
      (out.length+1).succ⟩ : TapeMachine.Config (2*span p+1)))
    (image_write out b)

theorem emit_rest (p : Tables) (pass : Bool) (s : TapeMachine.InputSymbol) (w : TapeMachine.Word)
    (pos : Nat) (hp : pos ≤ w.length+1) (hs : TapeMachine.scanInput w pos = s) (rest : List Bool) :
    ∀ (j time : Nat) (out : List Bool), j+rest.length < span p →
      (block (table p pass) s).drop j = rest →
      TapeMachine.after (program p) w time = writing p pass j pos out time →
      TapeMachine.after (program p) w (time+rest.length) =
        writing p pass (j+rest.length) pos (out++rest) (time+rest.length) := by
  induction rest with
  | nil => intro j time out _ _ h; simpa using h
  | cons b rest ih =>
    intro j time out cap hr start
    have hj : j+1+rest.length < span p := by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using cap
    have next : TapeMachine.after (program p) w (time+1) = writing p pass (j+1) pos (out++[b]) (time+1) :=
      (congrArg (TapeMachine.tick (program p) w) start).trans
        (bit_tick p pass s w j pos time out rest b (by omega) hp hs hr)
    have tailEq : (block (table p pass) s).drop (j+1) = rest :=
      (drop_next _ _).trans (congrArg List.tail hr)
    have result := ih (j+1) (time+1) (out++[b]) hj tailEq next
    simpa only [List.length_cons,List.append_assoc,List.cons_append,List.nil_append,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using result

theorem emit_block (p : Tables) (pass : Bool) (s : TapeMachine.InputSymbol) (w : TapeMachine.Word)
    (pos time : Nat) (out : List Bool) (hp : pos ≤ w.length+1) (hs : TapeMachine.scanInput w pos = s)
    (start : TapeMachine.after (program p) w time = writing p pass 0 pos out time) :
    TapeMachine.after (program p) w (time+(block (table p pass) s).length) =
      writing p pass (block (table p pass) s).length pos (out++block (table p pass) s)
        (time+(block (table p pass) s).length) := by
  simpa only [Nat.zero_add] using
    emit_rest p pass s w pos hp hs (block (table p pass) s) 0 time out (by simpa using fits p pass s) rfl start

theorem advance_block (p : Tables) (pass : Bool) (s : TapeMachine.InputSymbol) (w : TapeMachine.Word)
    (pos time : Nat) (out : List Bool) (hs : TapeMachine.scanInput w pos = s)
    (hn : s ≠ .rightEnd) (hp : pos+1 ≤ w.length+1)
    (start : TapeMachine.after (program p) w time = writing p pass 0 pos out time) :
    TapeMachine.after (program p) w (time+(block (table p pass) s).length+1) =
      writing p pass 0 (pos+1) (out++block (table p pass) s) (time+(block (table p pass) s).length+1) := by
  have h := emit_block p pass s w pos time out (by omega) hs start
  rw [TapeMachine.after,h]
  simp only [TapeMachine.tick,writing,view,program,hs,decode_state _ _ _ (fits p pass s),
    branch,drop_end,ite_eq_right hn,TapeMachine.perform,TapeMachine.shift,min_eq_left hp,max_self]
  exact blank_step_config (.inl (state p pass 0)) (pos+1) (out++block (table p pass) s)
    (time+(block (table p pass) s).length+1)

theorem emit_suffix (p : Tables) (pass : Bool) (w : TapeMachine.Word) :
    ∀ (pre : TapeMachine.Word) (time : Nat) (out : List Bool),
      TapeMachine.after (program p) (pre++w) time = writing p pass 0 (pre.length+1) out time →
      TapeMachine.after (program p) (pre++w) (time+cost (table p pass) w) =
        endPass p pass (pre++w).length (out++bits (suffixWord (table p pass) w)) (time+cost (table p pass) w) := by
  induction w with
  | nil =>
    intro pre time out start
    simp only [List.append_nil] at start ⊢
    have hs : TapeMachine.scanInput pre (pre.length+1) = .rightEnd := by simpa using scan_suffix pre []
    have last := emit_block p pass .rightEnd pre (pre.length+1) time out (Nat.le_refl _) hs start
    have ht : time+cost (table p pass) [] = time+(block (table p pass) .rightEnd).length+1 := by
      simp [cost,suffixWord,block,Nat.add_assoc]
    rw [ht,TapeMachine.after,last]
    have hd := decode_state p pass _ (fits p pass .rightEnd)
    cases pass <;>
      simp only [TapeMachine.tick,writing,view,program,hs,hd,
        branch,drop_end,ite_true,Bool.false_eq_true,ite_false,TapeMachine.perform,
        TapeMachine.shift,Nat.add_sub_cancel,min_eq_left (Nat.le_succ pre.length),max_self,
        endPass,suffixWord] <;> simp only [block]
    exact blank_step_config (.inl (rewind p)) pre.length (out++block (table p false) .rightEnd)
      (time+(block (table p false) .rightEnd).length+1)
  | cons t ts ih =>
    intro pre time out start
    let w := pre++(t::ts)
    let len := (block (table p pass) (.token t)).length
    have hp : pre.length+1+1 ≤ w.length+1 := by
      change pre.length+1+1 ≤ (pre++(t::ts)).length+1
      simp only [List.length_append,List.length_cons]
      omega
    have step := advance_block p pass (.token t) w (pre.length+1) time out (scan_suffix pre (t::ts))
      (by intro h; cases h) hp start
    have he : (pre++[t])++ts = w := by simp [w,List.append_assoc]
    have jp : (pre++[t]).length+1 = pre.length+1+1 := by simp
    have start' : TapeMachine.after (program p) ((pre++[t])++ts) (time+len+1) =
        writing p pass 0 ((pre++[t]).length+1) (out++block (table p pass) (.token t)) (time+len+1) := by
      rw [he,jp]
      exact step
    have last := ih (pre++[t]) (time+len+1) (out++block (table p pass) (.token t)) start'
    have duration : time+len+1+cost (table p pass) ts = time+cost (table p pass) (t::ts) := by
      simp only [cost,suffixWord,bits_append,List.length_append,List.length_cons,len,block]
      omega
    rw [he,duration] at last
    simpa only [w,suffixWord,bits_append,block,List.append_assoc] using last

theorem run_pass (p : Tables) (pass : Bool) (w : TapeMachine.Word) (time : Nat) (out : List Bool)
    (start : TapeMachine.after (program p) w time = writing p pass 0 0 out time) :
    TapeMachine.after (program p) w (time+ticks (table p pass) w) =
      endPass p pass w.length (out++emitted (table p pass) w) (time+ticks (table p pass) w) := by
  let bs := block (table p pass) .leftEnd
  have first := advance_block p pass .leftEnd w 0 time out rfl (by decide) (by omega) start
  have next : TapeMachine.after (program p) ([]++w) (time+bs.length+1) =
      writing p pass 0 (([] : TapeMachine.Word).length+1) (out++bs) (time+bs.length+1) := by
    simpa only [List.nil_append,List.length_nil] using first
  have last := emit_suffix p pass w [] _ _ next
  have duration : time+bs.length+1+cost (table p pass) w = time+ticks (table p pass) w := by
    simp only [bs,block,cost,ticks,emitted,stream,bits_append,List.length_append]
    omega
  rw [duration] at last
  simpa only [bs,block,emitted,stream,List.nil_append,List.append_assoc,bits_append] using last

theorem succ_symbol (w : TapeMachine.Word) (i : Nat) : TapeMachine.scanInput w (i+1) ≠ .leftEnd := by
  change (match w[i]? with
    | some t => TapeMachine.InputSymbol.token t | none => TapeMachine.InputSymbol.rightEnd) ≠ _
  cases h : w[i]? <;> intro he <;> cases he

theorem rewind_run (p : Tables) (w : TapeMachine.Word) (i : Nat) (hi : i ≤ w.length) :
    ∀ (time : Nat) (out : List Bool),
      TapeMachine.after (program p) w time = view (.inl (rewind p)) i out time →
      TapeMachine.after (program p) w (time+i+1) = writing p true 0 0 out (time+i+1) := by
  induction i with
  | zero =>
    intro time out h
    rw [Nat.add_zero,TapeMachine.after,h]
    simp only [TapeMachine.tick,view,program,decode_rewind,TapeMachine.scanInput,
      ite_true,TapeMachine.perform,TapeMachine.shift,min_eq_left (Nat.zero_le _),max_self,writing]
    exact blank_step_config (.inl (state p true 0)) 0 out (time+1)
  | succ i ih =>
    intro time out h
    have hp : i ≤ w.length+1 := by omega
    have next : TapeMachine.after (program p) w (time+1) = view (.inl (rewind p)) i out (time+1) := by
      rw [TapeMachine.after,h]
      simp only [TapeMachine.tick,view,program,decode_rewind,ite_eq_right (succ_symbol w i),
        TapeMachine.perform,TapeMachine.shift,Nat.add_sub_cancel,min_eq_left hp,max_self]
      exact blank_step_config (.inl (rewind p)) i out (time+1)
    have r := ih (by omega) (time+1) out next
    simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using r

def combinedTime (p : Tables) (w : TapeMachine.Word) :=
  ticks p.first w + w.length + 1 + ticks p.second w

theorem combined_run (p : Tables) (w : TapeMachine.Word) :
    TapeMachine.after (program p) w (combinedTime p w) =
      view (.inr true) (w.length+1) (emitted p.first w ++ emitted p.second w) (combinedTime p w) := by
  have init : TapeMachine.after (program p) w 0 = writing p false 0 0 [] 0 := rfl
  have first : TapeMachine.after (program p) w (ticks p.first w) =
      view (.inl (rewind p)) w.length (emitted p.first w) (ticks p.first w) := by
    simpa only [table,endPass,Bool.false_eq_true,ite_false,List.nil_append,Nat.zero_add] using
      run_pass p false w 0 [] init
  have rewound := rewind_run p w w.length (Nat.le_refl _) _ _ first
  exact run_pass p true w _ _ rewound

def scanPrefix (a : TapeMachine.InputSymbol) : TapeMachine.InputSymbol → TapeMachine.Word
  | .leftEnd => .conj :: ScanWriter.chunk a .leftEnd
  | s => ScanWriter.chunk a s

def scanTable (a : TapeMachine.InputSymbol) : Table where
  word := scanPrefix a
  cap := 60
  bound := by
    intro s
    have h := ScanWriter.block_fits a s
    unfold ScanWriter.block at h
    rw [bits_length] at h ⊢
    cases s <;> simp only [scanPrefix,List.length_cons] <;> omega

def tablesFor (a : TapeMachine.InputSymbol) (d : TapeMachine.Motion) : Tables :=
  ⟨scanTable a,headTable d⟩

theorem scan_tail (a : TapeMachine.InputSymbol) (w : TapeMachine.Word) :
    suffixWord (scanTable a) w = ScanWriter.suffixWord a w := by
  induction w with
  | nil => rfl
  | cons t ts ih => exact congrArg (ScanWriter.chunk a (.token t) ++ ·) ih

theorem output_word (a : TapeMachine.InputSymbol) (d : TapeMachine.Motion) (w : TapeMachine.Word) (n : Nat) :
    stream (scanTable a) w ++ stream (headTable d) w = Encoding.encodeFormula (inputFormula w n a d) := by
  rw [input_word]
  change ((Encoding.Token.conj :: ScanWriter.chunk a .leftEnd) ++ suffixWord (scanTable a) w) ++ _ = _
  simp only [scan_tail,List.cons_append]

theorem work_time (p : Tables) (w : TapeMachine.Word) :
    combinedTime p w = 4*(stream p.first w ++ stream p.second w).length+3*w.length+5 := by
  simp only [combinedTime,ticks,emitted,bits_length,List.length_append]
  omega

theorem input_run (a : TapeMachine.InputSymbol) (d : TapeMachine.Motion) (w : TapeMachine.Word) (n : Nat) :
    TapeMachine.after (program (tablesFor a d)) w
        (4*(Encoding.encodeFormula (inputFormula w n a d)).length+3*w.length+5) =
      view (.inr true) (w.length+1) (bits (Encoding.encodeFormula (inputFormula w n a d)))
        (4*(Encoding.encodeFormula (inputFormula w n a d)).length+3*w.length+5) := by
  have hw : stream (tablesFor a d).first w ++ stream (tablesFor a d).second w =
      Encoding.encodeFormula (inputFormula w n a d) := output_word a d w n
  have ht := work_time (tablesFor a d) w
  rw [hw] at ht
  have run := combined_run (tablesFor a d) w
  rw [ht] at run
  simpa only [emitted,← bits_append,hw] using run

theorem input_halts (a : TapeMachine.InputSymbol) (d : TapeMachine.Motion) (w : TapeMachine.Word) (n : Nat) :
    TapeMachine.Halts (program (tablesFor a d)) w true
      (4*(Encoding.encodeFormula (inputFormula w n a d)).length+3*w.length+5)
      (4*(Encoding.encodeFormula (inputFormula w n a d)).length+1) := by
  unfold TapeMachine.Halts
  rw [input_run a d w n]
  exact ⟨rfl,rfl,congrArg (· + 1) (bits_length _)⟩

theorem input_time_bound (a : TapeMachine.InputSymbol) (d : TapeMachine.Motion) (w : TapeMachine.Word) (n : Nat) :
    4*(Encoding.encodeFormula (inputFormula w n a d)).length+3*w.length+5 ≤ 63*w.length+389 := by
  have h := input_bound w n a d
  omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass
