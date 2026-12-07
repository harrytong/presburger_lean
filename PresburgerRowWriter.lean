module

public import PresburgerInputWriter

/-! A writer for each actual guard/action row in the packed tick formula.
The program, level, ambient scope, and row are fixed before the input is read. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter

def frameWord (before after : TapeMachine.Word) (a : Table) : TapeMachine.InputSymbol → TapeMachine.Word
  | .leftEnd => before ++ a.word .leftEnd
  | .rightEnd => a.word .rightEnd ++ after
  | .token t => a.word (.token t)

def frame (before after : TapeMachine.Word) (a : Table) : Table where
  word := frameWord before after a
  cap := (bits before).length + a.cap + (bits after).length
  bound := by
    intro s
    have h := a.bound s
    cases s <;> simp only [frameWord,bits_append,List.length_append] <;> omega

theorem frame_tail (before after : TapeMachine.Word) (a : Table) (w : TapeMachine.Word) :
    suffixWord (frame before after a) w = suffixWord a w ++ after := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    change a.word (.token t) ++ suffixWord (frame before after a) ts =
      (a.word (.token t) ++ suffixWord a ts) ++ after
    rw [ih,List.append_assoc]

theorem frame_stream (before after : TapeMachine.Word) (a : Table) (w : TapeMachine.Word) :
    stream (frame before after a) w = before ++ stream a w ++ after := by
  change (before ++ a.word .leftEnd) ++ suffixWord (frame before after a) w = _
  simp only [frame_tail,stream,List.append_assoc]

def emptyPass : Table where
  word := fun _ => []
  cap := 0
  bound := fun _ => Nat.le_refl 0

theorem empty_tail (w : TapeMachine.Word) : suffixWord emptyPass w = [] := by
  induction w with
  | nil => rfl
  | cons t ts ih => exact ih

theorem empty_stream (w : TapeMachine.Word) : stream emptyPass w = [] := empty_tail w

def observedTable (a : TapeMachine.InputSymbol) : Table where
  word := ScanWriter.chunk a
  cap := 56
  bound := ScanWriter.block_fits a

theorem observed_tail (a : TapeMachine.InputSymbol) (w : TapeMachine.Word) :
    suffixWord (observedTable a) w = ScanWriter.suffixWord a w := by
  induction w with
  | nil => rfl
  | cons t ts ih => exact congrArg (ScanWriter.chunk a (.token t) ++ ·) ih

theorem observed_word (a : TapeMachine.InputSymbol) (w : TapeMachine.Word) (n : Nat) :
    stream (observedTable a) w = Encoding.encodeFormula (scanFormula w a n) := by
  rw [ScanWriter.scan_word]
  exact congrArg (ScanWriter.chunk a .leftEnd ++ ·) (observed_tail a w)

/-- The initial conjunction belongs to the whole row. The remaining prefix
checks the old control and binds the input head for the scan formula. -/
def guardPrefix {q : Nat} (n : Nat) (r : Dispatch.Key q) : TapeMachine.Word :=
  [.conj,.conj] ++ Encoding.encodeFormula (.eq (slot (s:=n+5) 4) (Term.numeral r.1.val)) ++
    [.conj,.ex,.conj] ++ Encoding.encodeFormula (.eq (slot (s:=n+6) 0) (slot 4))

def guardPass {q : Nat} (k n : Nat) (r : Dispatch.Key q) : Table :=
  frame (guardPrefix n r) (Encoding.encodeFormula (symbolFormula k (n+2) r.2.2))
    (observedTable r.2.1)

theorem guard_word {q : Nat} (w : TapeMachine.Word) (k n : Nat) (r : Dispatch.Key q) :
    stream (guardPass k n r) w = Encoding.Token.conj :: Encoding.encodeFormula (Dispatch.rowGuard w k n r) := by
  unfold guardPass
  rw [frame_stream,observed_word r.2.1 w (n+5)]
  simp only [guardPrefix,Dispatch.rowGuard,Dispatch.scanGuard,Encoding.encodeFormula,
    List.cons_append,List.nil_append,List.append_assoc]

def bindPrefix {s : Nat} (i : Fin s) : TapeMachine.Word :=
  [.ex,.conj] ++ Encoding.encodeFormula (.eq (slot (s:=s+1) 0) (.var i.succ))

theorem bind_word {s : Nat} (i : Fin s) (body : Original.Syntax (s+1)) :
    Encoding.encodeFormula (Dispatch.PackedTick.bindAt i body) = bindPrefix i ++ Encoding.encodeFormula body := by
  simp only [Dispatch.PackedTick.bindAt,bindPrefix,Encoding.encodeFormula,List.cons_append,List.nil_append]

def movePrefix (n z : Nat) : TapeMachine.Word :=
  [.conj] ++ Encoding.encodeFormula (Dispatch.PackedTick.nextControl n z) ++ [.conj] ++
    bindPrefix (indexAt (s:=n+11) 6) ++ bindPrefix (indexAt (s:=n+12) 4)

def actionPass {q : Nat} (k n : Nat) : TapeMachine.Action q → Table
  | .halt b => frame (Encoding.encodeFormula (Dispatch.PackedTick.actionBody [] k n (TapeMachine.Action.halt (q:=q) b))) [] emptyPass
  | .move s v di dw => frame (movePrefix n s.val)
      (Encoding.encodeFormula (Dispatch.PackedTick.segmentAt n k v dw)) (headTable di)

theorem action_word {q : Nat} (w : TapeMachine.Word) (k n : Nat) (act : TapeMachine.Action q) :
    stream (actionPass k n act) w = Encoding.encodeFormula (Dispatch.PackedTick.actionBody w k n act) := by
  cases act with
  | halt b =>
    simp only [actionPass,frame_stream,empty_stream,List.append_nil,Dispatch.PackedTick.actionBody]
  | move s v di dw =>
    simp only [actionPass,frame_stream,movePrefix,Dispatch.PackedTick.actionBody,Dispatch.PackedTick.headAt,
      Encoding.encodeFormula,bind_word,head_word,List.cons_append,List.nil_append,List.append_assoc]

def row (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) (r : Dispatch.Key p.states) :
    Original.Syntax (n+11) :=
  .conj (Dispatch.rowGuard w k (n+6) r) (Dispatch.PackedTick.actionBody w k n (Dispatch.actionAt p r))

theorem dispatch_rows (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) :
    Dispatch.dispatch p w k (n+6) (Dispatch.PackedTick.actionBody w k n) =
      Dispatch.alternatives (row p w k n) (Dispatch.keys p.states) := rfl

def rowTables (p : TapeMachine.Program) (k n : Nat) (r : Dispatch.Key p.states) : Tables :=
  ⟨guardPass k (n+6) r,actionPass k n (Dispatch.actionAt p r)⟩

theorem row_word (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) (r : Dispatch.Key p.states) :
    stream (rowTables p k n r).first w ++ stream (rowTables p k n r).second w =
      Encoding.encodeFormula (row p w k n r) := by
  simp only [rowTables,guard_word,action_word,row,Encoding.encodeFormula,List.cons_append]

theorem row_correct (p : TapeMachine.Program) (w : TapeMachine.Word) (k n len : Nat)
    (ρ : Env n) (c : TapeMachine.Config p.states) (s : Fin p.states) (hc : c.control = .inl s)
    (y : Dispatch.PackedTick.Snapshot) (r : Dispatch.Key p.states)
    (hl : len ≤ radix k) (hi : c.workPos < len) :
    Original.eval (row p w k n r) (Dispatch.PackedTick.args ρ (2^len) (Dispatch.PackedTick.snapshot len c) y) ↔
      Dispatch.observed w s c = r ∧ y = Dispatch.PackedTick.snapshot len (TapeMachine.tick p w c) ∧
        (TapeMachine.tick p w c).workPos < len := by
  let e := Dispatch.PackedTick.outputArgs ρ (2^len) y
  have he : Dispatch.PackedTick.args ρ (2^len) (Dispatch.PackedTick.snapshot len c) y =
      Dispatch.configArgs e len s c := by
    have hs : (Dispatch.PackedTick.snapshot len c).ctrl = s.val := by
      simp [Dispatch.PackedTick.snapshot,hc,Dispatch.PackedTick.controlCode]
    unfold Dispatch.PackedTick.args Dispatch.configArgs
    rw [hs]; rfl
  have hgEquiv := Dispatch.rowGuard_correct w k len e s c hl hi r
  rw [← he] at hgEquiv
  have action := Dispatch.PackedTick.actionBody_correct ρ w k len c y (Dispatch.actionAt p r) hl hi
  have step : TapeMachine.tick p w c = TapeMachine.perform w c (Dispatch.actionAt p (Dispatch.observed w s c)) := by
    rw [TapeMachine.tick,hc]; rfl
  simp only [row,Original.eval]
  constructor
  · rintro ⟨hg,ha⟩
    have key := hgEquiv.mp hg
    have move := action.mp ha
    refine ⟨key,?_⟩
    rw [step,key]
    exact move
  · rintro ⟨key,hm⟩
    rw [step,key] at hm
    exact ⟨hgEquiv.mpr key,action.mpr hm⟩

theorem row_run (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) (r : Dispatch.Key p.states) :
    TapeMachine.after (program (rowTables p k n r)) w
        (4*(Encoding.encodeFormula (row p w k n r)).length+3*w.length+5) =
      view (.inr true) (w.length+1) (bits (Encoding.encodeFormula (row p w k n r)))
        (4*(Encoding.encodeFormula (row p w k n r)).length+3*w.length+5) := by
  have hw := row_word p w k n r
  have ht := work_time (rowTables p k n r) w
  rw [hw] at ht
  have run := combined_run (rowTables p k n r) w
  rw [ht] at run
  simpa only [emitted,← bits_append,hw] using run

theorem row_halts (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) (r : Dispatch.Key p.states) :
    TapeMachine.Halts (program (rowTables p k n r)) w true
      (4*(Encoding.encodeFormula (row p w k n r)).length+3*w.length+5)
      (4*(Encoding.encodeFormula (row p w k n r)).length+1) := by
  unfold TapeMachine.Halts
  rw [row_run p w k n r]
  exact ⟨rfl,rfl,congrArg (· + 1) (bits_length _)⟩

theorem row_bound (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) (r : Dispatch.Key p.states) :
    (Encoding.encodeFormula (row p w k n r)).length ≤ 2*p.states+15*w.length+19740*k+49415 := by
  have hg := Dispatch.rowGuard_bound w k (n+6) r
  have hb := Dispatch.PackedTick.actionBody_bound w k n (Dispatch.actionAt p r)
  simp only [row,Encoding.encodeFormula,List.length_cons,List.length_append]
  omega

theorem row_time_bound (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) (r : Dispatch.Key p.states) :
    4*(Encoding.encodeFormula (row p w k n r)).length+3*w.length+5 ≤
      8*p.states+63*w.length+78960*k+197665 := by
  have h := row_bound p w k n r
  omega

theorem frame_cap (before after : TapeMachine.Word) (a : Table) (extra : Nat)
    (h : a.cap ≤ 4*(stream a []).length+extra) :
    (frame before after a).cap ≤ 4*(stream (frame before after a) []).length+extra := by
  rw [frame_stream]
  change (bits before).length+a.cap+(bits after).length ≤ _
  simp only [bits_length,List.length_append]
  omega

theorem guard_cap {q : Nat} (k n : Nat) (r : Dispatch.Key q) :
    (guardPass k n r).cap ≤ 4*(stream (guardPass k n r) []).length+56 := by
  apply frame_cap
  change 56 ≤ 4*(stream (observedTable r.2.1) []).length+56
  omega

theorem action_cap {q : Nat} (k n : Nat) (act : TapeMachine.Action q) :
    (actionPass k n act).cap ≤ 4*(stream (actionPass k n act) []).length := by
  suffices h : (actionPass k n act).cap ≤ 4*(stream (actionPass k n act) []).length+0 from h
  cases act with
  | halt b => apply frame_cap; exact Nat.zero_le _
  | move s v di dw =>
    apply frame_cap
    change 4*(headChunk di .rightEnd).length ≤
      4*(headChunk di .leftEnd ++ headChunk di .rightEnd).length+0
    rw [List.length_append]
    omega

theorem state_bound (p : TapeMachine.Program) (k n : Nat) (r : Dispatch.Key p.states) :
    (program (rowTables p k n r)).states ≤ 16*p.states+157920*k+395435 := by
  let a := guardPass k (n+6) r
  let b := actionPass k n (Dispatch.actionAt p r)
  have ha : a.cap ≤ 4*(stream a []).length+56 := guard_cap k (n+6) r
  have hb : b.cap ≤ 4*(stream b []).length := action_cap k n _
  have hs : (stream a []).length+(stream b []).length ≤ 2*p.states+19740*k+49415 := by
    have he := congrArg List.length (row_word p [] k n r)
    change (stream a [] ++ stream b []).length = _ at he
    rw [List.length_append] at he
    rw [he]
    simpa only [List.length_nil,Nat.mul_zero,Nat.add_zero] using row_bound p [] k n r
  have hm : max a.cap b.cap ≤ 4*((stream a []).length+(stream b []).length)+56 :=
    max_le (by omega) (by omega)
  change 2*(max a.cap b.cap+1)+1 ≤ _
  omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter
