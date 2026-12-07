module

public import PresburgerWorkMove

/-! Input observations and head motion for a fixed read-only word. The scan
compiler spends one predecessor binder per input token. The joint formula
checks the input observation and both tape-head updates for a specified move. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove


def scanNode (n : Nat) (hit : Bool) (tail : Original.Syntax (n+2)) : Original.Syntax (n+1) :=
  let later : Original.Syntax (n+1) :=
    .ex (.conj (.eq (slot 1) (.succ (slot 0))) tail)
  if hit then .disj (.eq (slot 0) .zero) later else later

theorem node_zero (n : Nat) (hit : Bool) (tail : Original.Syntax (n+2)) (ρ : Env n) :
    Original.eval (scanNode n hit tail) (push 0 ρ) ↔ hit = true := by
  have hn : ¬ ∃ j : Nat, 0 = j+1 ∧ Original.eval tail (push j (push 0 ρ)) := by
    rintro ⟨j,h,_⟩
    omega
  cases hit with
  | false =>
    change (∃ j : Nat, 0 = j+1 ∧ Original.eval tail (push j (push 0 ρ))) ↔ false = true
    constructor
    · intro h
      exact (hn h).elim
    · intro h
      cases h
  | true =>
    constructor
    · intro _
      rfl
    · intro _
      exact Or.inl rfl

theorem node_succ (n i : Nat) (hit : Bool) (tail : Original.Syntax (n+2)) (ρ : Env n) :
    Original.eval (scanNode n hit tail) (push (i+1) ρ) ↔
      Original.eval tail (push i (push (i+1) ρ)) := by
  let P := fun j => Original.eval tail (push j (push (i+1) ρ))
  have h : (∃ j : Nat, i+1 = j+1 ∧ P j) ↔ P i := by
    constructor
    · rintro ⟨j,hj,hp⟩
      have he : j = i := by omega
      exact he ▸ hp
    · exact fun hp => ⟨i,rfl,hp⟩
  cases hit with
  | false => exact h
  | true =>
    change (Nat.succ i = 0 ∨ ∃ j : Nat, i+1 = j+1 ∧ P j) ↔ P i
    simp only [Nat.succ_ne_zero,false_or,h]

def suffixScan (a : TapeMachine.InputSymbol) : TapeMachine.Word → (n : Nat) → Original.Syntax (n+1)
  | [], _ => if a = .rightEnd then .eq .zero .zero else .neg (.eq .zero .zero)
  | t::ts, n => scanNode n (decide (TapeMachine.InputSymbol.token t = a)) (suffixScan a ts (n+1))

def suffixValue (w : TapeMachine.Word) (i : Nat) : TapeMachine.InputSymbol :=
  match w[i]? with
  | none => .rightEnd
  | some t => .token t

theorem suffix_correct (a : TapeMachine.InputSymbol) (w : TapeMachine.Word) : ∀ (n i : Nat) (ρ : Env n),
    Original.eval (suffixScan a w n) (push i ρ) ↔ suffixValue w i = a := by
  induction w with
  | nil =>
    intro n i ρ
    cases a <;> simp [suffixScan,suffixValue,Original.eval,Term.eval]
  | cons t ts ih =>
    intro n i ρ
    cases i with
    | zero =>
      rw [suffixScan,node_zero]
      simp [suffixValue]
    | succ i =>
      rw [suffixScan,node_succ]
      simpa [suffixValue] using ih (n+1) i (push (i+1) ρ)

def scanFormula (w : TapeMachine.Word) (a : TapeMachine.InputSymbol) (n : Nat) : Original.Syntax (n+1) :=
  scanNode n (decide (TapeMachine.InputSymbol.leftEnd = a)) (suffixScan a w (n+1))

theorem scan_correct (w : TapeMachine.Word) (a : TapeMachine.InputSymbol) (n i : Nat) (ρ : Env n) :
    Original.eval (scanFormula w a n) (push i ρ) ↔ TapeMachine.scanInput w i = a := by
  cases i with
  | zero =>
    rw [scanFormula,node_zero]
    simp [TapeMachine.scanInput]
  | succ i =>
    have hscan : TapeMachine.scanInput w (i+1) = suffixValue w i := by
      cases h : w[i]? <;> simp only [TapeMachine.scanInput,suffixValue,h]
    rw [scanFormula,node_succ,hscan]
    exact suffix_correct a w (n+1) i (push (i+1) ρ)

theorem node_length (n : Nat) (hit : Bool) (tail : Original.Syntax (n+2)) :
    (Encoding.encodeFormula (scanNode n hit tail)).length =
      (Encoding.encodeFormula tail).length + (if hit then 14 else 9) := by
  cases hit <;> simp [scanNode,Encoding.encodeFormula,Encoding.encodeTerm,slot,
    TapeMachine.index_length,List.length_append] <;> omega

theorem suffix_bound (a : TapeMachine.InputSymbol) (w : TapeMachine.Word) : ∀ n : Nat,
    (Encoding.encodeFormula (suffixScan a w n)).length ≤ 14*w.length+4 := by
  induction w with
  | nil =>
    intro n
    cases a <;> simp [suffixScan,Encoding.encodeFormula,Encoding.encodeTerm]
  | cons t ts ih =>
    intro n
    have h := ih (n+1)
    rw [suffixScan,node_length,List.length_cons]
    split <;> omega

theorem scan_bound (w : TapeMachine.Word) (a : TapeMachine.InputSymbol) (n : Nat) :
    (Encoding.encodeFormula (scanFormula w a n)).length ≤ 14*w.length+18 := by
  have h := suffix_bound a w (n+1)
  rw [scanFormula,node_length]
  split <;> omega

def shiftFormula {s : Nat} (dir : TapeMachine.Motion) (x y : Term s) : Original.Syntax s :=
  match dir with
  | .left => .disj (.conj (.eq x .zero) (.eq y .zero)) (.eq x (.succ y))
  | .stay => .eq y x
  | .right => .eq y (.succ x)

theorem shift_eval {s : Nat} (dir : TapeMachine.Motion) (x y : Term s) (ρ : Env s) :
    Original.eval (shiftFormula dir x y) ρ ↔ y.eval ρ = TapeMachine.shift (x.eval ρ) dir := by
  cases dir <;> simp only [shiftFormula,Original.eval,Term.eval,TapeMachine.shift]; omega

def clipFormula {s : Nat} (raw cap y : Term s) : Original.Syntax s :=
  let overflow := Original.less cap raw
  .disj (.conj (.neg overflow) (.eq y raw)) (.conj overflow (.eq y cap))

theorem clip_eval {s : Nat} (raw cap y : Term s) (ρ : Env s) :
    Original.eval (clipFormula raw cap y) ρ ↔ y.eval ρ = min (raw.eval ρ) (cap.eval ρ) := by
  simp only [clipFormula,Original.eval,Original.less_correct]
  by_cases h : cap.eval ρ < raw.eval ρ
  · simp [h,min_eq_right (Nat.le_of_lt h)]
  · simp [h,min_eq_left (show raw.eval ρ ≤ cap.eval ρ by omega)]

/-- From innermost out, the four slots are raw position, right marker, old head, new head. -/
def headFormula (w : TapeMachine.Word) (n : Nat) (dir : TapeMachine.Motion) : Original.Syntax (n+2) :=
  let body : Original.Syntax (n+4) :=
    .conj (.eq (slot 1) (Term.numeral (w.length+1)))
      (.conj (shiftFormula dir (slot 2) (slot 0)) (clipFormula (slot 0) (slot 1) (slot 3)))
  .ex (.ex body)

theorem head_correct (w : TapeMachine.Word) (n : Nat) (dir : TapeMachine.Motion) (ρ : Env n) (x y : Nat) :
    Original.eval (headFormula w n dir) (push x (push y ρ)) ↔
      y = min (TapeMachine.shift x dir) (w.length+1) := by
  simp only [headFormula,Original.eval,shift_eval,clip_eval,Term.eval_numeral]
  change (∃ cap raw : Nat, cap = w.length+1 ∧ raw = TapeMachine.shift x dir ∧ y = min raw cap) ↔ _
  constructor
  · rintro ⟨cap,raw,rfl,rfl,h⟩
    exact h
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

def inputFormula (w : TapeMachine.Word) (n : Nat) (a : TapeMachine.InputSymbol) (dir : TapeMachine.Motion) : Original.Syntax (n+2) :=
  .conj (scanFormula w a (n+1)) (headFormula w n dir)

theorem input_correct (w : TapeMachine.Word) (n : Nat) (a : TapeMachine.InputSymbol) (dir : TapeMachine.Motion)
    (ρ : Env n) (x y : Nat) :
    Original.eval (inputFormula w n a dir) (push x (push y ρ)) ↔
      TapeMachine.scanInput w x = a ∧ y = min (TapeMachine.shift x dir) (w.length+1) :=
  and_congr (scan_correct w a (n+1) x (push y ρ)) (head_correct w n dir ρ x y)

theorem numeral_tokens (s z : Nat) : (Encoding.encodeTerm (Term.numeral (n:=s) z)).length = z+1 := by
  induction z with
  | zero => rfl
  | succ z ih => simp [Term.numeral,Encoding.encodeTerm,ih]

theorem head_length (w : TapeMachine.Word) (n : Nat) (dir : TapeMachine.Motion) :
    (Encoding.encodeFormula (headFormula w n dir)).length =
      w.length + (match dir with | .left => 77 | .stay => 64 | .right => 65) := by
  have hmod : 2 % (n + 2 + 1 + 1 + 1) = 2 := Nat.mod_eq_of_lt (by omega)
  cases dir <;> simp [headFormula,clipFormula,shiftFormula,numeral_tokens,Original.less,
    Original.liftTerm,Term.rename,slot,Encoding.encodeFormula,Encoding.encodeTerm,
    TapeMachine.index_length,List.length_append] <;> omega

theorem input_bound (w : TapeMachine.Word) (n : Nat) (a : TapeMachine.InputSymbol) (dir : TapeMachine.Motion) :
    (Encoding.encodeFormula (inputFormula w n a dir)).length ≤ 15*w.length+96 := by
  have h := scan_bound w a (n+1)
  cases dir <;> simp [inputFormula,Encoding.encodeFormula,head_length,List.length_append] <;> omega

/-- Bind the two input positions stored beyond the seven packed work arguments. -/
def inputAt {s : Nat} (w : TapeMachine.Word) (a : TapeMachine.InputSymbol) (dir : TapeMachine.Motion) (newPos oldPos : Fin s) :
    Original.Syntax s :=
  .ex (.ex (.conj (.eq (slot 1) (.var newPos.succ.succ))
    (.conj (.eq (slot 0) (.var oldPos.succ.succ)) (inputFormula w s a dir))))

theorem inputAt_correct {s : Nat} (w : TapeMachine.Word) (a : TapeMachine.InputSymbol) (dir : TapeMachine.Motion)
    (u x : Fin s) (ρ : Env s) :
    Original.eval (inputAt w a dir u x) ρ ↔
      TapeMachine.scanInput w (ρ x) = a ∧ ρ u = min (TapeMachine.shift (ρ x) dir) (w.length+1) := by
  simp only [inputAt,Original.eval,input_correct]
  change (∃ v j : Nat, v = ρ u ∧ j = ρ x ∧ TapeMachine.scanInput w j = a ∧
    v = min (TapeMachine.shift j dir) (w.length+1)) ↔ _
  constructor
  · rintro ⟨v,j,rfl,rfl,h⟩
    exact h
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

def jointFormula (w : TapeMachine.Word) (k n : Nat) (a : TapeMachine.InputSymbol) (v : Option Bool) (di dw : TapeMachine.Motion) :
    Original.Syntax (n+9) :=
  .conj (segmentFormula k (n+2) v dw) (inputAt w a di (indexAt 8) (indexAt 7))

theorem joint_correct (w : TapeMachine.Word) (k n len q : Nat) (ρ : Env n) (c : TapeMachine.Config q) (next : Fin q)
    (a : TapeMachine.InputSymbol) (v : Option Bool) (di dw : TapeMachine.Motion) (hlen : len ≤ radix k)
    (hi : c.workPos < len) (p' d' u y : Nat) :
    let out := TapeMachine.perform w c (.move next v di dw)
    let e := segmentEnv (push c.inputPos (push y ρ)) len c.tape c.workPos p' d' u
    Original.eval (jointFormula w k n a v di dw) e ↔
      (Output len out p' d' u ∧ out.workPos < len) ∧ TapeMachine.scanInput w c.inputPos = a ∧ y = out.inputPos := by
  let e := segmentEnv (push c.inputPos (push y ρ)) len c.tape c.workPos p' d' u
  have hu : e (indexAt 8) = y := rfl
  have hx : e (indexAt 7) = c.inputPos := rfl
  have hin := inputAt_correct w a di (indexAt (s:=n+9) 8) (indexAt (s:=n+9) 7) e
  rw [hu,hx] at hin
  exact and_congr (segment_correct k (n+2) len q (push c.inputPos (push y ρ)) w c next v
    di dw hlen hi p' d' u) hin

theorem inputAt_length {s : Nat} (w : TapeMachine.Word) (a : TapeMachine.InputSymbol) (dir : TapeMachine.Motion) (u x : Fin s) :
    (Encoding.encodeFormula (inputAt w a dir u x)).length =
      (Encoding.encodeFormula (inputFormula w s a dir)).length + 19 + u.val + x.val := by
  simp [inputAt,Encoding.encodeFormula,Encoding.encodeTerm,slot,TapeMachine.index_length,
    Fin.val_succ,List.length_append]; omega

theorem joint_bound (w : TapeMachine.Word) (k n : Nat) (a : TapeMachine.InputSymbol) (v : Option Bool) (di dw : TapeMachine.Motion) :
    (Encoding.encodeFormula (jointFormula w k n a v di dw)).length ≤
      (Encoding.encodeFormula (segmentFormula k (n+2) v dw)).length + 15*w.length+131 := by
  have h := input_bound w (n+9) a di
  simp [jointFormula,Encoding.encodeFormula,inputAt_length,indexAt,List.length_append]; omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove
