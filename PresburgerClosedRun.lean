module

public import PresburgerPackedRun

/-! Supply the exclusive mask limit inside a closed sentence. Starting at 2,
a chain of 2^k squarings ends at 2^(radix k). A selector tests the two halves
of the chain with one occurrence of the shorter arithmetic formula. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick.PowerRun.ClosedRun

def squareFormula (k n : Nat) : Original.Syntax (n+2) :=
  productAt k (indexAt 0) (indexAt 0) (indexAt 1)

theorem le_power (x e : Nat) (hx : 0 < x) (he : 0 < e) : x ≤ x^e := by
  have h := Nat.pow_le_pow_right hx (show 1 ≤ e from he)
  simpa only [pow_one] using h

theorem square_eval (k n : Nat) (ρ : Env n) (x z : Nat) (hx : 0 < x) :
    Original.eval (squareFormula k n) (push x (push z ρ)) ↔
      z < primeLCM (radix (k+2)) ∧ z=x^(radix 0) := by
  unfold squareFormula
  rw [productAt_correct]
  change (x < primeLCM (radix (k+2)) ∧ x < primeLCM (radix (k+2)) ∧
    z < primeLCM (radix (k+2)) ∧ x*x=z) ↔ z < primeLCM (radix (k+2)) ∧ z=x^2
  constructor
  · rintro ⟨_,_,hz,he⟩
    exact ⟨hz,by simpa only [pow_two] using he.symm⟩
  · rintro ⟨hz,rfl⟩
    have hs := lt_of_le_of_lt (le_power x 2 hx (by decide)) hz
    exact ⟨hs,hs,hz,(pow_two x).symm⟩

/-- Innermost first: selected start, selected end, midpoint, original start, original end. -/
def pairGuard (n : Nat) : Original.Syntax (n+5) :=
  .disj (.conj (.eq (slot 0) (slot 3)) (.eq (slot 1) (slot 2)))
    (.conj (.eq (slot 0) (slot 2)) (.eq (slot 1) (slot 4)))

def twice (n : Nat) (child : Original.Syntax (n+5)) : Original.Syntax (n+2) :=
  .ex (.all (.all (.imp (pairGuard n) child)))

theorem twice_eval (n : Nat) (child : Original.Syntax (n+5)) (ρ : Env n) (x z : Nat) :
    Original.eval (twice n child) (push x (push z ρ)) ↔ ∃ m : Nat,
      Original.eval child (push x (push m (push m (push x (push z ρ))))) ∧
      Original.eval child (push m (push z (push m (push x (push z ρ))))) := by
  change (∃ m : Nat, ∀ v u : Nat, ((u=x ∧ v=m) ∨ (u=m ∧ v=z)) →
    Original.eval child (push u (push v (push m (push x (push z ρ)))))) ↔ _
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,h m x (Or.inl ⟨rfl,rfl⟩),h z m (Or.inr ⟨rfl,rfl⟩)⟩
  · rintro ⟨m,hl,hr⟩
    refine ⟨m,?_⟩
    intro v u hp
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hl
    · exact hr

def powerFormula (k : Nat) : (h n : Nat) → Original.Syntax (n+2)
  | 0, n => squareFormula k n
  | h+1, n => twice n (powerFormula k h (n+3))

theorem power_step (x h : Nat) : x^(radix (h+1)) = (x^(radix h))^(radix h) := by
  rw [radix_step,pow_mul]

theorem power_eval (k h : Nat) : ∀ (n : Nat) (ρ : Env n) (x z : Nat), 0 < x →
    (Original.eval (powerFormula k h n) (push x (push z ρ)) ↔
      z < primeLCM (radix (k+2)) ∧ z=x^(radix h)) := by
  induction h with
  | zero => exact square_eval k
  | succ h ih =>
    intro n ρ x z hx
    rw [powerFormula,twice_eval,power_step]
    constructor
    · rintro ⟨m,hl,hr⟩
      obtain ⟨_,hm⟩ := (ih (n+3) _ x m hx).mp hl
      subst m
      exact (ih (n+3) _ (x^(radix h)) z (pow_pos hx _)).mp hr
    · rintro ⟨hz,he⟩
      let m := x^(radix h)
      have hm : 0 < m := pow_pos hx _
      have hfit : m < primeLCM (radix (k+2)) :=
        lt_of_le_of_lt (le_power m (radix h) hm (radix_positive h)) (he ▸ hz)
      refine ⟨m,?_,?_⟩
      · exact (ih (n+3) _ x m hx).mpr ⟨hfit,rfl⟩
      · exact (ih (n+3) _ m z hm).mpr ⟨hz,he⟩

theorem mask_fits (k : Nat) : 2^(radix k) < primeLCM (radix (k+2)) := by
  have hp := radix_positive k
  have he : radix k < 2*radix k := by omega
  exact (Nat.pow_lt_pow_right (by decide : 1 < (2:Nat)) he).trans_le (Capacity.modulus_lower k)

def maskLimit (k n : Nat) : Original.Syntax (n+1) :=
  .ex (.conj (.eq (slot 0) (.succ (.succ .zero))) (powerFormula k k n))

theorem maskLimit_correct (k n : Nat) (ρ : Env n) (lim : Nat) :
    Original.eval (maskLimit k n) (push lim ρ) ↔ lim=2^(radix k) := by
  change (∃ x : Nat, x=2 ∧ Original.eval (powerFormula k k n) (push x (push lim ρ))) ↔ _
  constructor
  · rintro ⟨x,rfl,h⟩
    exact ((power_eval k k n ρ 2 lim (by decide)).mp h).2
  · rintro rfl
    exact ⟨2,rfl,(power_eval k k n ρ 2 _ (by decide)).mpr ⟨mask_fits k,rfl⟩⟩

def sentence (p : TapeMachine.Program) (w : TapeMachine.Word) (k d : Nat) (b : Bool) :
    Original.Syntax 0 := .ex (.conj (maskLimit k 0) (haltQuery p w k d 0 b))

theorem sentence_correct (p : TapeMachine.Program) (w : TapeMachine.Word) (k d : Nat) (b : Bool) :
    Original.eval (sentence p w k d b) emptyEnv ↔
      ∃ t ≤ 2^d, ∃ space ≤ radix k, TapeMachine.Halts p w b t space := by
  change (∃ lim : Nat, Original.eval (maskLimit k 0) (push lim emptyEnv) ∧
    Original.eval (haltQuery p w k d 0 b) (push lim emptyEnv)) ↔ _
  have hh := haltQuery_correct p w k (radix k) d b emptyEnv (radix_positive k) (Nat.le_refl _)
  constructor
  · rintro ⟨lim,hm,hr⟩
    obtain rfl := (maskLimit_correct k 0 emptyEnv lim).mp hm
    exact hh.mp hr
  · intro h
    exact ⟨_,(maskLimit_correct k 0 emptyEnv _).mpr rfl,hh.mpr h⟩

theorem time_only (p : TapeMachine.Program) (w : TapeMachine.Word) (k d : Nat) (b : Bool)
    (hcap : 2^d+1 ≤ radix k) :
    Original.eval (sentence p w k d b) emptyEnv ↔
      ∃ t ≤ 2^d, ∃ space, TapeMachine.Halts p w b t space := by
  rw [sentence_correct]
  constructor
  · rintro ⟨t,ht,space,_,h⟩
    exact ⟨t,ht,space,h⟩
  · rintro ⟨t,ht,space,h⟩
    have hp := (TapeMachine.space_time h).2
    exact ⟨t,ht,space,by omega,h⟩

theorem square_length (k n : Nat) :
    (Encoding.encodeFormula (squareFormula k n)).length = 2820*k+6916 := by
  simp only [squareFormula,productAt,plug_length,indexAt,Capacity.capacity_length]

theorem guard_length (n : Nat) : (Encoding.encodeFormula (pairGuard n)).length = 36 := by rfl

theorem twice_length (n : Nat) (child : Original.Syntax (n+5)) :
    (Encoding.encodeFormula (twice n child)).length = (Encoding.encodeFormula child).length+40 := by
  simp only [twice,Encoding.encodeFormula,List.length_cons,List.length_append,guard_length]
  omega

/-- Keep induction on lengths independent of normalization of the compiled syntax. -/
theorem length_sequence (L : Nat → Nat → Nat) (A : Nat) (base : ∀ n, L 0 n=A)
    (step : ∀ h n, L (h+1) n=L h (n+3)+40) : ∀ h n, L h n=A+40*h := by
  intro h
  induction h with
  | zero => intro n; simpa only [Nat.mul_zero,Nat.add_zero] using base n
  | succ h ih =>
    intro n
    rw [step,ih,Nat.mul_succ,Nat.add_assoc]

theorem power_length (k h n : Nat) :
    (Encoding.encodeFormula (powerFormula k h n)).length = 2820*k+6916+40*h := by
  refine length_sequence (fun depth scope => (Encoding.encodeFormula (powerFormula k depth scope)).length)
    (2820*k+6916) ?_ ?_ h n
  · intro s
    exact square_length k s
  · intro i s
    exact twice_length s (powerFormula k i (s+3))

theorem maskLimit_length (k n : Nat) :
    (Encoding.encodeFormula (maskLimit k n)).length = 2860*k+6924 := by
  simp only [maskLimit,Encoding.encodeFormula,Encoding.encodeTerm,slot,TapeMachine.index_length,
    List.length_cons,List.length_nil,List.length_append,power_length]
  omega

theorem sentence_length (p : TapeMachine.Program) (w : TapeMachine.Word) (k d : Nat) (b : Bool) :
    (Encoding.encodeFormula (sentence p w k d b)).length =
      (Encoding.encodeFormula (haltQuery p w k d 0 b)).length + (2860*k+6926) := by
  simp only [sentence,Encoding.encodeFormula,List.length_cons,List.length_append,maskLimit_length]
  omega

theorem input_bound (p : TapeMachine.Program) (w : TapeMachine.Word) (k d : Nat) (b : Bool) :
    TapeMachine.model.length (Original.toCore (sentence p w k d b)) ≤
      tickBudget p w k + 583*d + 2*p.states + 56 + (2860*k+6926) := by
  rw [TapeMachine.original_length,sentence_length]
  exact Nat.add_le_add_right (haltQuery_bound p w k d 0 b) _

theorem decider_answer (tester p : TapeMachine.Program) (w : TapeMachine.Word) (k d : Nat)
    (b verdict : Bool) (time space : Nat) (hc : Correct TapeMachine.model tester)
    (ht : TapeMachine.Halts tester (Encoding.encodeFormula (sentence p w k d b)) verdict time space) :
    verdict=true ↔ ∃ t ≤ 2^d, ∃ s ≤ radix k, TapeMachine.Halts p w b t s :=
  (((TapeMachine.correct_iff tester).mp hc).2 (sentence p w k d b) verdict time space ht).trans
    (sentence_correct p w k d b)

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick.PowerRun.ClosedRun
