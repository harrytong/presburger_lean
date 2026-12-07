module

public import PresburgerTapeWrite

/-! The work-tape part of a moving transition. The unguarded formula may
return the first mask beyond the segment. The segment guard requires that
the new position can be scanned in the same packed segment. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove

def MaskStep : TapeMachine.Motion → Nat → Nat → Prop
  | .left, x, y => (x = 1 ∧ y = 1) ∨ x = y+y
  | .stay, x, y => y = x
  | .right, x, y => y = x+x

def maskFormula {s : Nat} (dir : TapeMachine.Motion) (x y : Term s) : Original.Syntax s :=
  match dir with
  | .left => .disj (.conj (.eq x (.succ .zero)) (.eq y (.succ .zero))) (.eq x (.add y y))
  | .stay => .eq y x
  | .right => .eq y (.add x x)

theorem mask_eval {s : Nat} (dir : TapeMachine.Motion) (x y : Term s) (ρ : Env s) :
    Original.eval (maskFormula dir x y) ρ ↔ MaskStep dir (x.eval ρ) (y.eval ρ) := by
  cases dir <;> rfl

theorem mask_step_correct (dir : TapeMachine.Motion) (i y : Nat) :
    MaskStep dir (2^i) y ↔ y = 2^(TapeMachine.shift i dir) := by
  cases dir with
  | stay => rfl
  | right =>
    change y = 2^i+2^i ↔ y = 2^(i+1)
    rw [pow_succ]
    omega
  | left =>
    cases i with
    | zero =>
      change ((1 = 1 ∧ y = 1) ∨ 1 = y+y) ↔ y = 1
      omega
    | succ i =>
      change (((2:Nat)^(i+1) = 1 ∧ y = 1) ∨ 2^(i+1) = y+y) ↔ y = 2^i
      have hp : 0 < (2:Nat)^i := by positivity
      rw [pow_succ]
      omega

theorem mask_in_segment (i len : Nat) : (2:Nat)^i < 2^len ↔ i < len := by
  constructor
  · intro h
    by_contra! hle
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hle)) h
  · exact Nat.pow_lt_pow_right (by decide : 1 < (2:Nat))

/-- The new head mask is slot 5. The other slots follow the write convention. -/
def moveFormula (k n : Nat) (v : Option Bool) (dir : TapeMachine.Motion) :
    Original.Syntax (n+6) :=
  .conj (writeFormula k (n+1) v) (maskFormula dir (slot 0) (slot 5))

def moveEnv {n : Nat} (ρ : Env n) (p d m p' d' u : Nat) : Env (n+6) :=
  writeEnv (push u ρ) p d m p' d'

theorem move_eval (k n : Nat) (v : Option Bool) (dir : TapeMachine.Motion)
    (ρ : Env n) (p d m p' d' u : Nat) :
    Original.eval (moveFormula k n v dir) (moveEnv ρ p d m p' d' u) ↔
      Original.eval (writeFormula k (n+1) v) (writeEnv (push u ρ) p d m p' d') ∧
      MaskStep dir m u := by
  let e := moveEnv ρ p d m p' d' u
  have hx : (slot (s:=n+6) 0 (by omega)).eval e = m := rfl
  have hy : (slot (s:=n+6) 5 (by omega)).eval e = u := rfl
  change Original.eval (moveFormula k n v dir) e ↔
    Original.eval (writeFormula k (n+1) v) e ∧ MaskStep dir m u
  simp only [moveFormula,Original.eval,mask_eval,hx,hy]

def Output {q : Nat} (len : Nat) (c : TapeMachine.Config q) (p' d' u : Nat) : Prop :=
  (p' = track len occupied c.tape ∧ d' = track len payload c.tape) ∧ u = 2^c.workPos

theorem perform_move_correct (k n len q : Nat) (ρ : Env n) (w : TapeMachine.Word)
    (c : TapeMachine.Config q) (next : Fin q) (v : Option Bool) (di dw : TapeMachine.Motion)
    (hlen : len ≤ radix k) (hi : c.workPos < len) (p' d' u : Nat) :
    Original.eval (moveFormula k n v dw)
      (moveEnv ρ (track len occupied c.tape) (track len payload c.tape) (2^c.workPos) p' d' u) ↔
      Output len (TapeMachine.perform w c (.move next v di dw)) p' d' u := by
  have hwrite := perform_write_correct k (n+1) len q (push u ρ) w c next v di dw hlen hi p' d'
  exact (move_eval k n v dw ρ (track len occupied c.tape) (track len payload c.tape)
    (2^c.workPos) p' d' u).trans (and_congr hwrite (mask_step_correct dw c.workPos u))

/-- Slot 6 supplies the exclusive mask limit. -/
def segmentFormula (k n : Nat) (v : Option Bool) (dir : TapeMachine.Motion) :
    Original.Syntax (n+7) :=
  .conj (moveFormula k (n+1) v dir) (Original.less (slot 5) (slot 6))

def segmentEnv {n : Nat} (ρ : Env n) (len : Nat) (t : Nat → Option Bool)
    (i p' d' u : Nat) : Env (n+7) :=
  moveEnv (push (2^len) ρ) (track len occupied t) (track len payload t) (2^i) p' d' u

theorem segment_eval (k n len : Nat) (ρ : Env n) (t : Nat → Option Bool)
    (i p' d' u : Nat) (v : Option Bool) (dir : TapeMachine.Motion) :
    Original.eval (segmentFormula k n v dir) (segmentEnv ρ len t i p' d' u) ↔
      Original.eval (moveFormula k (n+1) v dir) (segmentEnv ρ len t i p' d' u) ∧
      u < 2^len := by
  let e := segmentEnv ρ len t i p' d' u
  have hu : (slot (s:=n+7) 5 (by omega)).eval e = u := rfl
  have hl : (slot (s:=n+7) 6 (by omega)).eval e = 2^len := rfl
  change Original.eval (segmentFormula k n v dir) e ↔
    Original.eval (moveFormula k (n+1) v dir) e ∧ u < 2^len
  simp only [segmentFormula,Original.eval,Original.less_correct,hu,hl]

theorem output_in_segment {q : Nat} (len : Nat) (out : TapeMachine.Config q) (p' d' u : Nat) :
    (Output len out p' d' u ∧ u < 2^len) ↔ (Output len out p' d' u ∧ out.workPos < len) := by
  constructor
  · rintro ⟨ho,hu⟩
    have he : u = 2^out.workPos := ho.2
    exact ⟨ho,(mask_in_segment out.workPos len).mp (he ▸ hu)⟩
  · rintro ⟨ho,hpos⟩
    have he : u = 2^out.workPos := ho.2
    exact ⟨ho,he.symm ▸ (mask_in_segment out.workPos len).mpr hpos⟩

theorem segment_correct (k n len q : Nat) (ρ : Env n) (w : TapeMachine.Word)
    (c : TapeMachine.Config q) (next : Fin q) (v : Option Bool) (di dw : TapeMachine.Motion)
    (hlen : len ≤ radix k) (hi : c.workPos < len) (p' d' u : Nat) :
    let out := TapeMachine.perform w c (.move next v di dw)
    Original.eval (segmentFormula k n v dw) (segmentEnv ρ len c.tape c.workPos p' d' u) ↔
      Output len out p' d' u ∧ out.workPos < len := by
  have hm := perform_move_correct k (n+1) len q (push (2^len) ρ) w c next v di dw hlen hi p' d' u
  exact (segment_eval k n len ρ c.tape c.workPos p' d' u v dw).trans
    ((and_congr hm (Iff.rfl : (u < 2^len) ↔ (u < 2^len))).trans
      (output_in_segment len (TapeMachine.perform w c (.move next v di dw)) p' d' u))

theorem outputs_exist_iff (k n len q : Nat) (ρ : Env n) (w : TapeMachine.Word)
    (c : TapeMachine.Config q) (next : Fin q) (v : Option Bool) (di dw : TapeMachine.Motion)
    (hlen : len ≤ radix k) (hi : c.workPos < len) :
    (∃ p' d' u : Nat, Original.eval (segmentFormula k n v dw)
      (segmentEnv ρ len c.tape c.workPos p' d' u)) ↔ TapeMachine.shift c.workPos dw < len := by
  let out := TapeMachine.perform w c (.move next v di dw)
  constructor
  · rintro ⟨p',d',u,h⟩
    exact ((segment_correct k n len q ρ w c next v di dw hlen hi p' d' u).mp h).2
  · intro hpos
    refine ⟨track len occupied out.tape,track len payload out.tape,2^out.workPos,?_⟩
    exact (segment_correct k n len q ρ w c next v di dw hlen hi _ _ _).mpr
      ⟨⟨⟨rfl,rfl⟩,rfl⟩,hpos⟩

theorem right_edge_rejected (k n len q : Nat) (ρ : Env n) (w : TapeMachine.Word)
    (c : TapeMachine.Config q) (next : Fin q) (v : Option Bool) (di : TapeMachine.Motion)
    (hlen : len ≤ radix k) (hedge : c.workPos+1 = len) :
    ¬ ∃ p' d' u : Nat, Original.eval (segmentFormula k n v .right)
      (segmentEnv ρ len c.tape c.workPos p' d' u) := by
  intro h
  have hout := (outputs_exist_iff k n len q ρ w c next v di .right hlen (by omega)).mp h
  change c.workPos+1 < len at hout
  omega

theorem read_moved_head (k n len q : Nat) (ρ : Env n) (w : TapeMachine.Word)
    (c : TapeMachine.Config q) (next : Fin q) (v a : Option Bool) (di dw : TapeMachine.Motion)
    (hlen : len ≤ radix k) (hi : c.workPos < len) (p' d' u : Nat)
    (h : Original.eval (segmentFormula k n v dw) (segmentEnv ρ len c.tape c.workPos p' d' u)) :
    let out := TapeMachine.perform w c (.move next v di dw)
    Original.eval (symbolFormula k n a) (push u (push d' (push p' ρ))) ↔ out.tape out.workPos = a := by
  let out := TapeMachine.perform w c (.move next v di dw)
  have hout : Output len out p' d' u ∧ out.workPos < len :=
    (segment_correct k n len q ρ w c next v di dw hlen hi p' d' u).mp h
  obtain ⟨⟨⟨hp,hd⟩,hu⟩,hj⟩ := hout
  subst p'
  subst d'
  subst u
  exact symbol_correct k n len ρ out.tape out.workPos hlen hj a

def motionTokens : TapeMachine.Motion → Nat
  | .left => 35
  | .stay => 10
  | .right => 13

theorem move_length (k n : Nat) (v : Option Bool) (dir : TapeMachine.Motion) :
    (Encoding.encodeFormula (moveFormula k n v dir)).length =
      (Encoding.encodeFormula (writeFormula k (n+1) v)).length + 1 + motionTokens dir := by
  cases dir <;> simp [moveFormula,maskFormula,motionTokens,slot,Encoding.encodeFormula,
    Encoding.encodeTerm,TapeMachine.index_length,List.length_append]

theorem segment_length (k n : Nat) (v : Option Bool) (dir : TapeMachine.Motion) :
    (Encoding.encodeFormula (segmentFormula k n v dir)).length =
      (14100*k + (if v = some false then 35021 else 35024)) + motionTokens dir + 25 := by
  simp [segmentFormula,move_length,write_length,Original.less,Original.liftTerm,Term.rename,
    slot,Encoding.encodeFormula,Encoding.encodeTerm,TapeMachine.index_length,
    List.length_append]; omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove
