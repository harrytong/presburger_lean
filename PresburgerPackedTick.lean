module

public import PresburgerTransitionTable

/-! One bounded machine tick on a packed work segment. The ten configuration
fields describe two consecutive snapshots. The eleventh input is the exclusive
work-mask limit. The control encoding reserves q and q+1 for the two answers.
Clock and peak are observational counters and do not enter transition selection. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick

structure Snapshot where
  ctrl : Nat
  pos : Nat
  presence : Nat
  dataWord : Nat
  mask : Nat

def controlCode {q : Nat} : Sum (Fin q) Bool → Nat
  | .inl s => s.val
  | .inr false => q
  | .inr true => q+1

def snapshot {q : Nat} (len : Nat) (c : TapeMachine.Config q) : Snapshot :=
  ⟨controlCode c.control,c.inputPos,track len occupied c.tape,track len payload c.tape,2^c.workPos⟩

def outputArgs {n : Nat} (ρ : Env n) (lim : Nat) (y : Snapshot) : Env (n+6) :=
  push y.ctrl (push y.pos (push y.presence (push y.dataWord (push y.mask (push lim ρ)))))

def args {n : Nat} (ρ : Env n) (lim : Nat) (x y : Snapshot) : Env (n+11) :=
  push x.mask (push x.dataWord (push x.presence (push x.pos (push x.ctrl (outputArgs ρ lim y)))))

theorem snapshot_eq (x y : Snapshot) :
    (y.ctrl=x.ctrl ∧ y.pos=x.pos ∧ (y.presence=x.presence ∧ y.dataWord=x.dataWord) ∧ y.mask=x.mask) ↔ y=x := by
  cases x
  cases y
  simp [and_assoc]

/-- Bind one existing slot as the new innermost variable of a subformula. -/
def bindAt {s : Nat} (i : Fin s) (body : Original.Syntax (s+1)) : Original.Syntax s :=
  .ex (.conj (.eq (slot 0) (.var i.succ)) body)

theorem bindAt_eval {s : Nat} (i : Fin s) (body : Original.Syntax (s+1)) (ρ : Env s) :
    Original.eval (bindAt i body) ρ ↔ Original.eval body (push (ρ i) ρ) := by
  change (∃ v : Nat, v=ρ i ∧ Original.eval body (push v ρ)) ↔ _
  constructor
  · rintro ⟨v,rfl,h⟩
    exact h
  · exact fun h => ⟨_,rfl,h⟩

def segmentAt (n k : Nat) (v : Option Bool) (dw : TapeMachine.Motion) : Original.Syntax (n+11) :=
  bindAt (indexAt 10) <| bindAt (indexAt 10) <| bindAt (indexAt 9) <|
  bindAt (indexAt 11) <| bindAt (indexAt 6) <| bindAt (indexAt 6) <|
  bindAt (indexAt 6) (segmentFormula k (n+11) v dw)

theorem segmentAt_correct {n q : Nat} (ρ : Env n) (w : TapeMachine.Word) (k len : Nat)
    (c : TapeMachine.Config q) (y : Snapshot) (s : Fin q) (v : Option Bool) (di dw : TapeMachine.Motion)
    (hl : len ≤ radix k) (hi : c.workPos < len) :
    let out := TapeMachine.perform w c (.move s v di dw)
    Original.eval (segmentAt n k v dw) (args ρ (2^len) (snapshot len c) y) ↔
      Output len out y.presence y.dataWord y.mask ∧ out.workPos < len := by
  let e := args ρ (2^len) (snapshot len c) y
  simp only [segmentAt,bindAt_eval]
  exact segment_correct k (n+11) len q e w c s v di dw hl hi y.presence y.dataWord y.mask

def headAt (n : Nat) (w : TapeMachine.Word) (di : TapeMachine.Motion) : Original.Syntax (n+11) :=
  bindAt (indexAt 6) (bindAt (indexAt 4) (headFormula w (n+11) di))

theorem headAt_correct {n : Nat} (ρ : Env n) (w : TapeMachine.Word) (di : TapeMachine.Motion)
    (lim : Nat) (x y : Snapshot) :
    Original.eval (headAt n w di) (args ρ lim x y) ↔ y.pos = min (TapeMachine.shift x.pos di) (w.length+1) := by
  simp only [headAt,bindAt_eval]
  exact head_correct w (n+11) di (args ρ lim x y) x.pos y.pos

def nextControl (n z : Nat) : Original.Syntax (n+11) := .eq (slot 5) (Term.numeral z)

theorem nextControl_eval {n : Nat} (ρ : Env n) (lim z : Nat) (x y : Snapshot) :
    Original.eval (nextControl n z) (args ρ lim x y) ↔ y.ctrl=z := by
  change (y.ctrl = (Term.numeral z).eval (args ρ lim x y)) ↔ _
  rw [Term.eval_numeral]

def frozenFields (n : Nat) : Original.Syntax (n+11) :=
  .conj (.eq (slot 6) (slot 3))
    (.conj (.conj (.eq (slot 7) (slot 2)) (.eq (slot 8) (slot 1))) (.eq (slot 9) (slot 0)))

theorem frozenFields_eval {n : Nat} (ρ : Env n) (lim : Nat) (x y : Snapshot) :
    Original.eval (frozenFields n) (args ρ lim x y) ↔
      y.pos=x.pos ∧ (y.presence=x.presence ∧ y.dataWord=x.dataWord) ∧ y.mask=x.mask := Iff.rfl

def actionBody {q : Nat} (w : TapeMachine.Word) (k n : Nat) : TapeMachine.Action q → Original.Syntax (n+11)
  | .halt b => .conj (nextControl n (controlCode (q:=q) (.inr b))) (frozenFields n)
  | .move s v di dw => .conj (nextControl n s.val) (.conj (headAt n w di) (segmentAt n k v dw))

theorem actionBody_correct {n q : Nat} (ρ : Env n) (w : TapeMachine.Word) (k len : Nat)
    (c : TapeMachine.Config q) (y : Snapshot) (a : TapeMachine.Action q) (hl : len ≤ radix k)
    (hi : c.workPos < len) :
    let out := TapeMachine.perform w c a
    Original.eval (actionBody w k n a) (args ρ (2^len) (snapshot len c) y) ↔
      y=snapshot len out ∧ out.workPos < len := by
  cases a with
  | halt b =>
    let out := TapeMachine.perform w c (.halt b)
    have h := and_congr (nextControl_eval ρ (2^len) (controlCode (q:=q) (.inr b)) (snapshot len c) y)
      (frozenFields_eval ρ (2^len) (snapshot len c) y)
    have he := h.trans (snapshot_eq (snapshot len out) y)
    exact he.trans ⟨fun hy => ⟨hy,hi⟩,fun hy => hy.1⟩
  | move s v di dw =>
    let out := TapeMachine.perform w c (.move s v di dw)
    have h := and_congr (nextControl_eval ρ (2^len) s.val (snapshot len c) y)
      (and_congr (headAt_correct ρ w di (2^len) (snapshot len c) y)
        (segmentAt_correct ρ w k len c y s v di dw hl hi))
    refine h.trans ?_
    constructor
    · rintro ⟨hs,hp,ho,hfit⟩
      exact ⟨(snapshot_eq (snapshot len out) y).mp ⟨hs,hp,ho⟩,hfit⟩
    · rintro ⟨he,hfit⟩
      obtain ⟨hs,hp,ho⟩ := (snapshot_eq (snapshot len out) y).mpr he
      exact ⟨hs,hp,ho,hfit⟩

def running (n q : Nat) : Original.Syntax (n+11) :=
  .ex (.eq (.add (slot 5) (.succ (slot 0))) (Term.numeral q))

def terminal (n q : Nat) : Original.Syntax (n+11) :=
  .disj (.eq (slot 4) (Term.numeral q)) (.eq (slot 4) (Term.numeral (q+1)))

def stationary (n : Nat) : Original.Syntax (n+11) :=
  .conj (.eq (slot 5) (slot 4)) (frozenFields n)

def formula (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) : Original.Syntax (n+11) :=
  .disj (.conj (running n p.states) (dispatch p w k (n+6) (actionBody w k n)))
    (.conj (terminal n p.states) (stationary n))

theorem cases_eval {n : Nat} (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat)
    (ρ : Env n) (lim : Nat) (x y : Snapshot) :
    Original.eval (formula p w k n) (args ρ lim x y) ↔
      (x.ctrl < p.states ∧ Original.eval (dispatch p w k (n+6) (actionBody w k n)) (args ρ lim x y)) ∨
      ((x.ctrl=p.states ∨ x.ctrl=p.states+1) ∧ y=x) := by
  let e := args ρ lim x y
  have hr : Original.eval (running n p.states) e ↔ x.ctrl < p.states := by
    change (∃ j : Nat, x.ctrl+(j+1) = (Term.numeral p.states).eval (push j e)) ↔ _
    simp only [Term.eval_numeral]
    exact strictLess_correct _ _
  have ht : Original.eval (terminal n p.states) e ↔ (x.ctrl=p.states ∨ x.ctrl=p.states+1) := by
    simp only [terminal,Original.eval,Term.eval_numeral]; rfl
  have hf : Original.eval (stationary n) e ↔ y=x :=
    (and_congr (Iff.rfl : (y.ctrl=x.ctrl) ↔ _) (frozenFields_eval ρ lim x y)).trans (snapshot_eq x y)
  exact or_congr (and_congr hr Iff.rfl) (and_congr ht hf)

theorem formula_correct {n : Nat} (p : TapeMachine.Program) (w : TapeMachine.Word) (k len : Nat)
    (ρ : Env n) (c : TapeMachine.Config p.states) (y : Snapshot)
    (hl : len ≤ radix k) (hi : c.workPos < len) :
    Original.eval (formula p w k n) (args ρ (2^len) (snapshot len c) y) ↔
      y=snapshot len (TapeMachine.tick p w c) ∧ (TapeMachine.tick p w c).workPos < len := by
  rw [cases_eval]
  cases hc : c.control with
  | inl s =>
    have hcode : (snapshot len c).ctrl = s.val := by simp [snapshot,hc,controlCode]
    have he : args ρ (2^len) (snapshot len c) y = configArgs (outputArgs ρ (2^len) y) len s c := by
      unfold args configArgs
      rw [hcode]; rfl
    have hd := dispatch_correct p w k len (outputArgs ρ (2^len) y) s c hl hi (actionBody w k n)
    rw [← he] at hd
    have hb := actionBody_correct ρ w k len c y (actionAt p (observed w s c)) hl hi
    have hstep : TapeMachine.tick p w c = TapeMachine.perform w c (actionAt p (observed w s c)) := by
      rw [TapeMachine.tick,hc]; rfl
    have hs := s.isLt
    have hn : s.val ≠ p.states := by omega
    have hn' : s.val ≠ p.states+1 := by omega
    simp only [hcode,hs,hn,hn',true_and,false_and,or_false,hstep]
    exact hd.trans hb
  | inr b =>
    have hstep : TapeMachine.tick p w c = c := by simp [TapeMachine.tick,hc]
    have hr : ¬ (snapshot len c).ctrl < p.states := by
      cases b <;> simp [snapshot,hc,controlCode]
    have ht : (snapshot len c).ctrl=p.states ∨ (snapshot len c).ctrl=p.states+1 := by
      cases b <;> simp [snapshot,hc,controlCode]
    simp only [hr,ht,hstep,hi,false_and,false_or,true_and,and_true]

theorem successor_exists {n : Nat} (p : TapeMachine.Program) (w : TapeMachine.Word) (k len : Nat)
    (ρ : Env n) (c : TapeMachine.Config p.states) (hl : len ≤ radix k) (hi : c.workPos < len) :
    (∃ y, Original.eval (formula p w k n) (args ρ (2^len) (snapshot len c) y)) ↔
      (TapeMachine.tick p w c).workPos < len := by
  constructor
  · rintro ⟨y,hy⟩
    exact ((formula_correct p w k len ρ c y hl hi).mp hy).2
  · intro h
    exact ⟨_,(formula_correct p w k len ρ c _ hl hi).mpr ⟨rfl,h⟩⟩

theorem bindAt_length {s : Nat} (i : Fin s) (body : Original.Syntax (s+1)) :
    (Encoding.encodeFormula (bindAt i body)).length = (Encoding.encodeFormula body).length + i.val + 8 := by
  simp [bindAt,Encoding.encodeFormula,Encoding.encodeTerm,slot,TapeMachine.index_length,
    Fin.val_succ,List.length_append]; omega

theorem segmentAt_bound (n k : Nat) (v : Option Bool) (dw : TapeMachine.Motion) :
    (Encoding.encodeFormula (segmentAt n k v dw)).length ≤ 14100*k+35198 := by
  have hv : (if v = some false then 35021 else 35024 : Nat) ≤ 35024 := by split <;> decide
  have hm : motionTokens dw ≤ 35 := by cases dw <;> decide
  simp only [segmentAt,bindAt_length,indexAt,segment_length]
  omega

theorem headAt_bound (n : Nat) (w : TapeMachine.Word) (di : TapeMachine.Motion) :
    (Encoding.encodeFormula (headAt n w di)).length ≤ w.length+103 := by
  cases di <;> simp [headAt,bindAt_length,indexAt,head_length]

theorem nextControl_length (n z : Nat) :
    (Encoding.encodeFormula (nextControl n z)).length = z+9 := by
  simp [nextControl,Encoding.encodeFormula,numeral_tokens,slot,Encoding.encodeTerm,
    TapeMachine.index_length,List.length_append]; omega

theorem frozenFields_length (n : Nat) : (Encoding.encodeFormula (frozenFields n)).length = 59 := by rfl

theorem actionBody_bound {q : Nat} (w : TapeMachine.Word) (k n : Nat) (a : TapeMachine.Action q) :
    (Encoding.encodeFormula (actionBody w k n a)).length ≤ q+w.length+14100*k+35400 := by
  cases a with
  | halt b =>
    cases b <;> simp only [actionBody,controlCode,Encoding.encodeFormula,List.length_cons,List.length_append,
      nextControl_length,frozenFields_length] <;> omega
  | move s v di dw =>
    have hs := s.isLt
    have hh := headAt_bound n w di
    have hw := segmentAt_bound n k v dw
    simp only [actionBody,Encoding.encodeFormula,List.length_cons,List.length_append,nextControl_length]
    omega

theorem table_bound (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) :
    (Encoding.encodeFormula (dispatch p w k (n+6) (actionBody w k n))).length ≤
      4 + (p.states*48) * (1 + (2*p.states+15*w.length+19740*k+49415)) := by
  unfold dispatch
  rw [← keys_length p.states]
  apply alternatives_bound
  intro r
  have hg := rowGuard_bound w k (n+6) r
  have hb := actionBody_bound w k n (actionAt p r)
  simp only [Encoding.encodeFormula,List.length_cons,List.length_append]
  omega

theorem formula_bound (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) :
    (Encoding.encodeFormula (formula p w k n)).length ≤
      3*p.states+128 + (p.states*48) * (1 + (2*p.states+15*w.length+19740*k+49415)) := by
  have ht := table_bound p w k n
  simp only [formula,running,terminal,stationary,Encoding.encodeFormula,List.length_cons,
    List.length_append,numeral_tokens,slot,Encoding.encodeTerm,TapeMachine.index_length,frozenFields_length]
  omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick
