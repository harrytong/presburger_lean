module

public import PresburgerRowWriter

/-! A finite list of block passes compiled to one machine. The pass index counts
down. Each nonfinal pass rewinds to the left marker before the next pass writes.
The specialization emits the complete one-tick formula at a fixed level. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter

def lookup (last : Table) : List Table → Nat → Table
  | [], _ => last
  | a::xs, i => if i = xs.length+1 then a else lookup last xs i

def largest (last : Table) : List Table → Nat
  | [] => last.cap
  | a::xs => max a.cap (largest last xs)

theorem lookup_cap (last : Table) (xs : List Table) (i : Nat) :
    (lookup last xs i).cap ≤ largest last xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    simp only [lookup,largest]
    split
    · exact le_max_left _ _
    · exact ih.trans (le_max_right _ _)

structure Schedule where
  passes : List Table
  last : Table

def count (p : Schedule) := p.passes.length+1
def span (p : Schedule) := largest p.last p.passes+1
def width (p : Schedule) := span p+1
def table (p : Schedule) (i : Fin (count p)) := lookup p.last p.passes i.val

theorem fits (p : Schedule) (i : Fin (count p)) (s : TapeMachine.InputSymbol) :
    (block (table p i) s).length < span p :=
  Nat.lt_succ_of_le (((table p i).bound s).trans (lookup_cap p.last p.passes i.val))

def label (p : Schedule) (i : Fin (count p)) (j : Nat) : Fin (count p * width p) :=
  let x := Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.indexOf (width p) i.val j
  ⟨x % (count p * width p),Nat.mod_lt _ (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))⟩

def unpack (p : Schedule) (q : Fin (count p * width p)) : Fin (count p) × Nat :=
  (⟨(q.val / width p) % count p, Nat.mod_lt _ (Nat.zero_lt_succ _)⟩, q.val % width p)

theorem unpack_label (p : Schedule) (i : Fin (count p)) (j : Nat) (h : j < width p) :
    unpack p (label p i j) = (i,j) := by
  have ha := Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.index_lt_area
    (count p) (width p) i.val j i.isLt h
  have hd := Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.index_div (width p) i.val j h
  have hm := Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.index_mod (width p) i.val j h
  simp only [unpack,label,Nat.mod_eq_of_lt ha,hd,hm,Nat.mod_eq_of_lt i.isLt]

def previous {m : Nat} (i : Fin m) : Fin m := ⟨i.val-1,lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

def startPass (p : Schedule) : Fin (count p) := ⟨p.passes.length,Nat.lt_succ_self _⟩

def branch (p : Schedule) (pass : Fin (count p)) (j : Nat) (s : TapeMachine.InputSymbol) :
    TapeMachine.Action (count p * width p) :=
  match (block (table p pass) s).drop j with
  | b::_ => .move (label p pass (j+1)) (some b) .stay .right
  | [] => if s = .rightEnd then
            (if pass.val = 0 then .halt true else .move (label p (previous pass) (span p)) none .left .stay)
          else .move (label p pass 0) none .right .stay

def program (p : Schedule) : TapeMachine.Program where
  states := count p * width p
  start := label p (startPass p) 0
  transition q s _ :=
    let (i,j) := unpack p q
    if j < span p then branch p i j s
    else if s = .leftEnd then .move (label p i 0) none .stay .stay
         else .move (label p i (span p)) none .left .stay

private theorem blank_step_view {q : Nat} (c : Sum (Fin q) Bool) (pos : Nat)
    (out : List Bool) (time : Nat) :
    (⟨c, pos, out.length, fun i => if i = out.length then none else image out i,
      time, out.length+1⟩ : TapeMachine.Config q) = view c pos out time :=
  congrArg (fun tape => (⟨c, pos, out.length, tape, time, out.length+1⟩ : TapeMachine.Config q))
    (image_blank out)

def writing (p : Schedule) (pass : Fin (count p)) (j pos : Nat) (out : List Bool) (time : Nat) :=
  view (.inl (label p pass j)) pos out time

def endPass (p : Schedule) (pass : Fin (count p)) (L : Nat) (out : List Bool) (time : Nat) :=
  if pass.val = 0 then view (q:=count p*width p) (.inr true) (L+1) out time
  else view (.inl (label p (previous pass) (span p))) L out time

theorem bit_tick (p : Schedule) (pass : Fin (count p)) (s : TapeMachine.InputSymbol) (w : TapeMachine.Word)
    (j pos time : Nat) (out rest : List Bool) (b : Bool) (hj : j < span p)
    (hp : pos ≤ w.length+1) (hs : TapeMachine.scanInput w pos = s)
    (hr : (block (table p pass) s).drop j = b::rest) :
    TapeMachine.tick (program p) w (writing p pass j pos out time) =
      writing p pass (j+1) pos (out++[b]) (time+1) := by
  simp only [TapeMachine.tick,writing,view,program,hs,unpack_label p pass j (lt_trans hj (Nat.lt_succ_self _)),ite_eq_left hj,branch,hr,
    TapeMachine.perform,TapeMachine.shift,min_eq_left hp,List.length_append,
    List.length_cons,List.length_nil,max_eq_right (Nat.le_succ (out.length+1))]
  exact congrArg
    (fun tape => (⟨.inl (label p pass (j+1)), pos, out.length+1, tape, time+1,
      (out.length+1).succ⟩ : TapeMachine.Config (count p * width p)))
    (image_write out b)

theorem emit_rest (p : Schedule) (pass : Fin (count p)) (s : TapeMachine.InputSymbol) (w : TapeMachine.Word)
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

theorem emit_block (p : Schedule) (pass : Fin (count p)) (s : TapeMachine.InputSymbol) (w : TapeMachine.Word)
    (pos time : Nat) (out : List Bool) (hp : pos ≤ w.length+1) (hs : TapeMachine.scanInput w pos = s)
    (start : TapeMachine.after (program p) w time = writing p pass 0 pos out time) :
    TapeMachine.after (program p) w (time+(block (table p pass) s).length) =
      writing p pass (block (table p pass) s).length pos (out++block (table p pass) s)
        (time+(block (table p pass) s).length) := by
  simpa only [Nat.zero_add] using
    emit_rest p pass s w pos hp hs (block (table p pass) s) 0 time out (by simpa using fits p pass s) rfl start

theorem advance_block (p : Schedule) (pass : Fin (count p)) (s : TapeMachine.InputSymbol) (w : TapeMachine.Word)
    (pos time : Nat) (out : List Bool) (hs : TapeMachine.scanInput w pos = s)
    (hn : s ≠ .rightEnd) (hp : pos+1 ≤ w.length+1)
    (start : TapeMachine.after (program p) w time = writing p pass 0 pos out time) :
    TapeMachine.after (program p) w (time+(block (table p pass) s).length+1) =
      writing p pass 0 (pos+1) (out++block (table p pass) s) (time+(block (table p pass) s).length+1) := by
  have h := emit_block p pass s w pos time out (by omega) hs start
  rw [TapeMachine.after,h]
  simp only [TapeMachine.tick,writing,view,program,hs,unpack_label p pass _ (lt_trans (fits p pass s) (Nat.lt_succ_self _)),ite_eq_left (fits p pass s),
    branch,drop_end,ite_eq_right hn,TapeMachine.perform,TapeMachine.shift,min_eq_left hp,max_self]
  exact blank_step_view (.inl (label p pass 0)) (pos+1) (out++block (table p pass) s)
    (time+(block (table p pass) s).length+1)

theorem emit_suffix (p : Schedule) (pass : Fin (count p)) (w : TapeMachine.Word) :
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
    have hf := fits p pass TapeMachine.InputSymbol.rightEnd
    have hd := unpack_label p pass _ (lt_trans hf (Nat.lt_succ_self _))
    by_cases hz : pass.val = 0 <;>
      simp only [TapeMachine.tick,writing,view,program,hs,hd,ite_eq_left hf,branch,drop_end,
        ite_true,hz,ite_false,TapeMachine.perform,TapeMachine.shift,
        Nat.add_sub_cancel,min_eq_left (Nat.le_succ pre.length),max_self,
        endPass,suffixWord] <;> simp only [block]
    exact blank_step_view (.inl (label p (previous pass) (span p))) pre.length
      (out++block (table p pass) .rightEnd) (time+(block (table p pass) .rightEnd).length+1)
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

theorem run_pass (p : Schedule) (pass : Fin (count p)) (w : TapeMachine.Word) (time : Nat) (out : List Bool)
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

theorem rewind_run (p : Schedule) (pass : Fin (count p)) (w : TapeMachine.Word) (i : Nat) (hi : i ≤ w.length) :
    ∀ (time : Nat) (out : List Bool),
      TapeMachine.after (program p) w time = view (.inl (label p pass (span p))) i out time →
      TapeMachine.after (program p) w (time+i+1) = writing p pass 0 0 out (time+i+1) := by
  induction i with
  | zero =>
    intro time out h
    rw [Nat.add_zero,TapeMachine.after,h]
    simp only [TapeMachine.tick,view,program,unpack_label p pass (span p) (Nat.lt_succ_self _),ite_eq_right (lt_irrefl (span p)),TapeMachine.scanInput_zero,
      ite_true,TapeMachine.perform,TapeMachine.shift,min_eq_left (Nat.zero_le _),max_self,writing]
    exact blank_step_view (.inl (label p pass 0)) 0 out (time+1)
  | succ i ih =>
    intro time out h
    have hp : i ≤ w.length+1 := by omega
    have next : TapeMachine.after (program p) w (time+1) = view (.inl (label p pass (span p))) i out (time+1) := by
      rw [TapeMachine.after,h]
      simp only [TapeMachine.tick,view,program,unpack_label p pass (span p) (Nat.lt_succ_self _),ite_eq_right (lt_irrefl (span p)),ite_eq_right (succ_symbol w i),
        TapeMachine.perform,TapeMachine.shift,Nat.add_sub_cancel,min_eq_left hp,max_self]
      exact blank_step_view (.inl (label p pass (span p))) i out (time+1)
    have r := ih (by omega) (time+1) out next
    simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using r

def words (last : Table) (w : TapeMachine.Word) : List Table → TapeMachine.Word
  | [] => stream last w
  | a::xs => stream a w ++ words last w xs

def duration (last : Table) (w : TapeMachine.Word) : List Table → Nat
  | [] => ticks last w
  | a::xs => ticks a w + w.length+1 + duration last w xs

theorem duration_exact (last : Table) (w : TapeMachine.Word) (xs : List Table) :
    duration last w xs =
      4*(words last w xs).length + xs.length*(2*w.length+3) + w.length+2 := by
  induction xs with
  | nil =>
    simp only [duration,words,ticks,emitted,bits_length,List.length_nil,Nat.zero_mul,Nat.add_zero]
  | cons a xs ih =>
    simp only [duration,words,ih,ticks,emitted,bits_length,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem run_remaining (p : Schedule) (w : TapeMachine.Word) (xs : List Table) :
    ∀ (h : xs.length < count p),
      (∀ j, j ≤ xs.length → lookup p.last p.passes j = lookup p.last xs j) →
      ∀ (time : Nat) (out : List Bool),
        TapeMachine.after (program p) w time = writing p ⟨xs.length,h⟩ 0 0 out time →
        TapeMachine.after (program p) w (time + duration p.last w xs) =
          view (.inr true) (w.length+1) (out++bits (words p.last w xs)) (time+duration p.last w xs) := by
  induction xs with
  | nil =>
    intro h agree time out start
    let i : Fin (count p) := ⟨0,h⟩
    have ht : table p i = p.last := agree 0 (Nat.le_refl _)
    have last := run_pass p i w time out start
    rw [ht] at last
    change TapeMachine.after (program p) w (time + ticks p.last w) =
      view (q := count p * width p) (.inr true) (w.length+1) (out ++ emitted p.last w)
        (time + ticks p.last w)
    exact last
  | cons a xs ih =>
    intro h agree time out start
    let i : Fin (count p) := ⟨xs.length+1,h⟩
    have ht : table p i = a := calc
      _ = lookup p.last (a::xs) (xs.length+1) := agree _ (Nat.le_refl _)
      _ = a := by
        change (if xs.length+1 = xs.length+1 then a else lookup p.last xs (xs.length+1)) = a
        exact ite_eq_left rfl
    have first := run_pass p i w time out start
    rw [ht] at first
    have hn : i.val ≠ 0 := Nat.succ_ne_zero _
    simp only [endPass,ite_eq_right hn] at first
    have rewind := rewind_run p (previous i) w w.length (Nat.le_refl _) _ _ first
    have hc : xs.length < count p := lt_trans (Nat.lt_succ_self _) h
    have hi : previous i = ⟨xs.length,hc⟩ := by
      apply Fin.ext
      exact Nat.add_sub_cancel xs.length 1
    rw [hi] at rewind
    have agree' : ∀ j, j ≤ xs.length → lookup p.last p.passes j = lookup p.last xs j := by
      intro j hj
      calc
        _ = lookup p.last (a::xs) j := agree j (hj.trans (Nat.le_succ _))
        _ = _ := by simp only [lookup,ite_eq_right (show j ≠ xs.length+1 by omega)]
    have last := ih hc agree' _ _ rewind
    simpa only [duration,words,emitted,bits_append,List.append_assoc,Nat.add_assoc] using last

theorem schedule_run (p : Schedule) (w : TapeMachine.Word) :
    TapeMachine.after (program p) w (duration p.last w p.passes) =
      view (.inr true) (w.length+1) (bits (words p.last w p.passes)) (duration p.last w p.passes) := by
  have h : p.passes.length < count p := Nat.lt_succ_self _
  have start : TapeMachine.after (program p) w 0 = writing p ⟨p.passes.length,h⟩ 0 0 [] 0 := rfl
  simpa only [Nat.zero_add,List.nil_append] using run_remaining p w p.passes h (fun _ _ => rfl) 0 [] start

def literal (s : TapeMachine.Word) : Table := frame s [] emptyPass

theorem literal_stream (s w : TapeMachine.Word) : stream (literal s) w = s := by
  simp only [literal,frame_stream,empty_stream,List.append_nil]

def header (p : TapeMachine.Program) (n : Nat) : TapeMachine.Word :=
  [.disj,.conj] ++ Encoding.encodeFormula (Dispatch.PackedTick.running n p.states)

def terminalWord (p : TapeMachine.Program) (n : Nat) : TapeMachine.Word :=
  Encoding.encodeFormula (.conj (Dispatch.PackedTick.terminal n p.states) (Dispatch.PackedTick.stationary n))

def rowPasses (p : TapeMachine.Program) (k n : Nat) : List (Dispatch.Key p.states) → List Table
  | [] => []
  | r::rs => frame [.disj] [] (rowTables p k n r).first :: (rowTables p k n r).second :: rowPasses p k n rs

def tickSchedule (p : TapeMachine.Program) (k n : Nat) : Schedule :=
  ⟨literal (header p n) :: rowPasses p k n (Dispatch.keys p.states),
    literal ([.neg,.eq,.zero,.zero] ++ terminalWord p n)⟩

theorem rowPasses_length (p : TapeMachine.Program) (k n : Nat) (rs : List (Dispatch.Key p.states)) :
    (rowPasses p k n rs).length = 2*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [rowPasses,List.length_cons,ih]
    omega

theorem pass_count (p : TapeMachine.Program) (k n : Nat) :
    (tickSchedule p k n).passes.length = 96*p.states+1 := by
  simp only [tickSchedule,List.length_cons,rowPasses_length,Dispatch.keys_length]
  omega

theorem rows_word (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat)
    (z : TapeMachine.Word) (rs : List (Dispatch.Key p.states)) :
    words (literal ([.neg,.eq,.zero,.zero]++z)) w (rowPasses p k n rs) =
      Encoding.encodeFormula (Dispatch.alternatives (row p w k n) rs) ++ z := by
  induction rs with
  | nil =>
    simp only [rowPasses,words,literal_stream,Dispatch.alternatives,Encoding.encodeFormula,Encoding.encodeTerm,
      List.cons_append,List.nil_append]
  | cons r rs ih =>
    calc
      _ = Encoding.Token.disj :: ((stream (rowTables p k n r).first w ++ stream (rowTables p k n r).second w) ++
            words (literal ([.neg,.eq,.zero,.zero]++z)) w (rowPasses p k n rs)) := by
          simp only [rowPasses,words,frame_stream,List.append_nil,List.cons_append,List.nil_append,List.append_assoc]
      _ = _ := by
          rw [row_word p w k n r,ih]
          simp only [Dispatch.alternatives,Encoding.encodeFormula,List.cons_append,List.append_assoc]

theorem tick_word (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) :
    words (tickSchedule p k n).last w (tickSchedule p k n).passes =
      Encoding.encodeFormula (Dispatch.PackedTick.formula p w k n) := by
  change stream (literal (header p n)) w ++
    words (literal ([.neg,.eq,.zero,.zero] ++ terminalWord p n)) w (rowPasses p k n (Dispatch.keys p.states)) = _
  rw [literal_stream,rows_word]
  simp only [header,terminalWord,Dispatch.PackedTick.formula,dispatch_rows,Encoding.encodeFormula,
    List.cons_append,List.nil_append,List.append_assoc]

def tickTime (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) : Nat :=
  4*(Encoding.encodeFormula (Dispatch.PackedTick.formula p w k n)).length +
    (96*p.states+1)*(2*w.length+3) + w.length+2

theorem tick_run (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) :
    TapeMachine.after (program (tickSchedule p k n)) w (tickTime p w k n) =
      view (.inr true) (w.length+1) (bits (Encoding.encodeFormula (Dispatch.PackedTick.formula p w k n)))
        (tickTime p w k n) := by
  have h := schedule_run (tickSchedule p k n) w
  simpa only [duration_exact,tick_word,pass_count,tickTime] using h

theorem tick_halts (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) :
    TapeMachine.Halts (program (tickSchedule p k n)) w true (tickTime p w k n)
      (4*(Encoding.encodeFormula (Dispatch.PackedTick.formula p w k n)).length+1) := by
  unfold TapeMachine.Halts
  rw [tick_run]
  exact ⟨rfl,rfl,congrArg (· + 1) (bits_length _)⟩

theorem tick_time_bound (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) :
    tickTime p w k n ≤
      4*(3*p.states+128 + (p.states*48)*(1+(2*p.states+15*w.length+19740*k+49415))) +
        (96*p.states+1)*(2*w.length+3) + w.length+2 := by
  unfold tickTime
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Dispatch.PackedTick.formula_bound p w k n)) _) _) _

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter
