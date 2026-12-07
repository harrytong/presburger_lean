module

public import PresburgerClosedRun

/-! Compute a mask from a variable cell number. A binary digit extends the
index by j = 2*i + digit and the mask by squaring and optional doubling.
A single recursive occurrence checks both halves of a block of digits. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit

def regs {n : Nat} (ρ : Env n) (i x j y : Nat) : Env (n+4) :=
  push i (push x (push j (push y ρ)))

def cap (k : Nat) := primeLCM (radix (k+2))

def digitCases (n : Nat) : Original.Syntax (n+5) :=
  .disj (.conj (.eq (slot 3) (.add (slot 1) (slot 1))) (.eq (slot 4) (slot 0)))
    (.conj (.eq (slot 3) (.succ (.add (slot 1) (slot 1)))) (.eq (slot 4) (.add (slot 0) (slot 0))))

def digit (k n : Nat) : Original.Syntax (n+4) :=
  .ex (.conj (productAt k (indexAt 2) (indexAt 2) (indexAt 0)) (digitCases n))

theorem digit_eval (k n : Nat) (ρ : Env n) (i x j y : Nat) :
    Original.eval (digit k n) (regs ρ i x j y) ↔
      x < cap k ∧ x*x < cap k ∧ ((j=i+i ∧ y=x*x) ∨ (j=i+i+1 ∧ y=x*x+x*x)) := by
  simp only [digit,Original.eval,productAt_correct]
  change (∃ t : Nat, (x < cap k ∧ x < cap k ∧ t < cap k ∧ x*x=t) ∧
    ((j=i+i ∧ y=t) ∨ (j=i+i+1 ∧ y=t+t))) ↔ _
  constructor
  · rintro ⟨t,⟨hx,_,ht,he⟩,h⟩
    subst t
    exact ⟨hx,ht,h⟩
  · rintro ⟨hx,ht,h⟩
    exact ⟨x*x,⟨hx,hx,ht,rfl⟩,h⟩

theorem odd_power (i : Nat) : (2:Nat)^(i+i+1)=2^i*2^i+(2^i*2^i) := by
  rw [pow_succ,pow_add,Nat.mul_two]

theorem digit_sound (k n : Nat) (ρ : Env n) (i j y : Nat)
    (h : Original.eval (digit k n) (regs ρ i (2^i) j y)) : j/2=i ∧ y=2^j := by
  rcases ((digit_eval k n ρ i (2^i) j y).mp h).2.2 with ⟨rfl,hy⟩ | ⟨rfl,hy⟩
  · exact ⟨by omega,by simpa only [pow_add] using hy⟩
  · exact ⟨by omega,by simpa only [odd_power] using hy⟩

theorem digit_complete (k n : Nat) (ρ : Env n) (i j : Nat) (h : j/2=i) (hc : 2^j < cap k) :
    Original.eval (digit k n) (regs ρ i (2^i) j (2^j)) := by
  apply (digit_eval k n ρ i (2^i) j (2^j)).mpr
  have mono (a : Nat) (ha : a ≤ j) : 2^a < cap k :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) ha) hc
  have hsq : 2^i*2^i < cap k := by
    rw [← pow_add]
    exact mono (i+i) (by omega)
  refine ⟨mono i (by omega),hsq,?_⟩
  rcases (show j=i+i ∨ j=i+i+1 by omega) with he | he
  · exact Or.inl ⟨he,by rw [he,pow_add]⟩
  · exact Or.inr ⟨he,by rw [he,odd_power]⟩

/-- Slots 0..3 hold the selected endpoints, 4..5 the midpoint, and 6..9 the outer endpoints. -/
def halfGuard (n : Nat) : Original.Syntax (n+10) :=
  .disj (.conj (.conj (.eq (slot 0) (slot 6)) (.eq (slot 1) (slot 7)))
               (.conj (.eq (slot 2) (slot 4)) (.eq (slot 3) (slot 5))))
        (.conj (.conj (.eq (slot 0) (slot 4)) (.eq (slot 1) (slot 5)))
               (.conj (.eq (slot 2) (slot 8)) (.eq (slot 3) (slot 9))))

def joinDigits (n : Nat) (F : Original.Syntax (n+10)) : Original.Syntax (n+4) :=
  .ex (.ex (.all (.all (.all (.all (.imp (halfGuard n) F))))))

theorem join_eval (n : Nat) (F : Original.Syntax (n+10)) (ρ : Env n) (i x j y : Nat) :
    Original.eval (joinDigits n F) (regs ρ i x j y) ↔ ∃ m z : Nat,
      let base := push m (push z (regs ρ i x j y))
      Original.eval F (regs base i x m z) ∧ Original.eval F (regs base m z j y) := by
  change (∃ z m : Nat, ∀ b v a u : Nat,
    (((u=i ∧ a=x) ∧ (v=m ∧ b=z)) ∨ ((u=m ∧ a=z) ∧ (v=j ∧ b=y))) →
    Original.eval F (regs (push m (push z (regs ρ i x j y))) u a v b)) ↔ _
  constructor
  · rintro ⟨z,m,H⟩
    exact ⟨m,z,H z m x i (Or.inl ⟨⟨rfl,rfl⟩,rfl,rfl⟩),
      H y j z m (Or.inr ⟨⟨rfl,rfl⟩,rfl,rfl⟩)⟩
  · rintro ⟨m,z,hl,hr⟩
    refine ⟨z,m,?_⟩
    intro b v a u hp
    rcases hp with ⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩
    · exact hl
    · exact hr

def blockFormula (k : Nat) : (h n : Nat) → Original.Syntax (n+4)
  | 0, n => digit k n
  | h+1, n => joinDigits n (blockFormula k h (n+6))

theorem split_index (j h : Nat) : j/radix (h+1) = (j/radix h)/radix h := by
  rw [radix_step,Nat.div_div_eq_div_mul]

theorem block_sound (k h : Nat) : ∀ (n : Nat) (ρ : Env n) (i j y : Nat),
    Original.eval (blockFormula k h n) (regs ρ i (2^i) j y) → j/radix h=i ∧ y=2^j := by
  induction h with
  | zero => exact digit_sound k
  | succ h ih =>
    intro n ρ i j y H
    rw [blockFormula,join_eval] at H
    obtain ⟨m,z,hl,hr⟩ := H
    obtain ⟨hm,hz⟩ := ih (n+6) _ i m z hl
    subst z
    obtain ⟨hj,hy⟩ := ih (n+6) _ m j y hr
    exact ⟨by rw [split_index,hj,hm],hy⟩

theorem block_complete (k h : Nat) : ∀ (n : Nat) (ρ : Env n) (i j : Nat),
    j/radix h=i → 2^j < cap k → Original.eval (blockFormula k h n) (regs ρ i (2^i) j (2^j)) := by
  induction h with
  | zero => exact digit_complete k
  | succ h ih =>
    intro n ρ i j H hc
    rw [blockFormula,join_eval]
    let m := j/radix h
    have hm : m/radix h=i := (split_index j h).symm.trans H
    have hmc : 2^m < cap k :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (Nat.div_le_self j (radix h))) hc
    exact ⟨m,2^m,ih (n+6) _ i m hm hmc,ih (n+6) _ m j rfl hc⟩

def address (k n : Nat) : Original.Syntax (n+2) :=
  .ex (.ex (.conj (.eq (slot 0) .zero) (.conj (.eq (slot 1) (.succ .zero)) (blockFormula k k n))))

theorem address_correct (k n : Nat) (ρ : Env n) (j y : Nat) :
    Original.eval (address k n) (push j (push y ρ)) ↔ j < radix k ∧ y=2^j := by
  change (∃ x i : Nat, i=0 ∧ x=1 ∧ Original.eval (blockFormula k k n) (regs ρ i x j y)) ↔ _
  constructor
  · rintro ⟨x,i,rfl,rfl,H⟩
    obtain ⟨hj,hy⟩ := block_sound k k n ρ 0 j y H
    have hr := Nat.mod_lt j (radix_positive k)
    have he := Nat.mod_add_div j (radix k)
    rw [hj,Nat.mul_zero,Nat.add_zero] at he
    exact ⟨by omega,hy⟩
  · rintro ⟨hj,rfl⟩
    have hc : 2^j < cap k := lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (Nat.le_of_lt hj)) (mask_fits k)
    exact ⟨1,0,rfl,rfl,block_complete k k n ρ 0 j (Nat.div_eq_of_lt hj) hc⟩

/-- Innermost free slot is the requested position, followed by the packed word. -/
def indexedBit (k n : Nat) : Original.Syntax (n+2) :=
  .ex (.conj (bindAt (indexAt 1) (address k (n+2))) (bitAtSlots k (indexAt 2) (indexAt 0)))

theorem indexedBit_eval (k n : Nat) (ρ : Env n) (j word : Nat) :
    Original.eval (indexedBit k n) (push j (push word ρ)) ↔
      j < radix k ∧ Original.eval (bitFormula k (n+3)) (push (2^j) (push word (push (2^j) (push j (push word ρ))))) := by
  simp only [indexedBit,Original.eval,bindAt_eval,bitAtSlots_correct]
  change (∃ y : Nat, Original.eval (address k (n+2)) (push j (push y (push j (push word ρ)))) ∧
    Original.eval (bitFormula k (n+3)) (push y (push word (push y (push j (push word ρ)))))) ↔ _
  constructor
  · rintro ⟨y,ha,hb⟩
    obtain ⟨hj,rfl⟩ := (address_correct k (n+2) (push j (push word ρ)) j y).mp ha
    exact ⟨hj,hb⟩
  · rintro ⟨hj,hb⟩
    exact ⟨_,(address_correct k (n+2) (push j (push word ρ)) j _).mpr ⟨hj,rfl⟩,hb⟩

theorem read_track (k n len : Nat) (ρ : Env n) (f : Nat → Bool) (j : Nat)
    (hlen : len ≤ radix k) (hj : j < len) :
    Original.eval (indexedBit k n) (push j (push (pack len f) ρ)) ↔ f j=true := by
  rw [indexedBit_eval]
  have hcap := lt_of_lt_of_le hj hlen
  simp only [hcap,true_and]
  exact track_correct k (n+3) len (push (2^j) (push j (push (pack len f) ρ))) f j hlen hj

/-- The old layout for the work-symbol reader, with an index below the two tracks. -/
def indexedSymbol (k n : Nat) (a : Option Bool) : Original.Syntax (n+3) :=
  .ex (.conj (bindAt (indexAt 3) (address k (n+3))) (symbolFormula k (n+1) a))

theorem indexedSymbol_eval (k n : Nat) (ρ : Env n) (j p d : Nat) (a : Option Bool) :
    Original.eval (indexedSymbol k n a) (push d (push p (push j ρ))) ↔
      j < radix k ∧ Original.eval (symbolFormula k (n+1) a) (push (2^j) (push d (push p (push j ρ)))) := by
  let tail := push d (push p (push j ρ))
  simp only [indexedSymbol,Original.eval,bindAt_eval]
  change (∃ y : Nat, Original.eval (address k (n+3)) (push j (push y tail)) ∧
    Original.eval (symbolFormula k (n+1) a) (push y tail)) ↔ _
  constructor
  · rintro ⟨y,ha,hs⟩
    obtain ⟨hj,rfl⟩ := (address_correct k (n+3) tail j y).mp ha
    exact ⟨hj,hs⟩
  · rintro ⟨hj,hs⟩
    exact ⟨_,(address_correct k (n+3) tail j _).mpr ⟨hj,rfl⟩,hs⟩

theorem read_symbol (k n len : Nat) (ρ : Env n) (t : Nat → Option Bool) (j : Nat)
    (hlen : len ≤ radix k) (hj : j < len) (a : Option Bool) :
    Original.eval (indexedSymbol k n a)
      (push (track len payload t) (push (track len occupied t) (push j ρ))) ↔ t j=a := by
  rw [indexedSymbol_eval]
  have hcap := lt_of_lt_of_le hj hlen
  simp only [hcap,true_and]
  exact symbol_correct k (n+1) len (push j ρ) t j hlen hj a

theorem outside_rejected (k n : Nat) (ρ : Env n) (j p d : Nat)
    (hj : radix k ≤ j) (a : Option Bool) :
    ¬ Original.eval (indexedSymbol k n a) (push d (push p (push j ρ))) := by
  intro H
  exact (not_lt_of_ge hj) ((indexedSymbol_eval k n ρ j p d a).mp H).1

theorem digit_length (k n : Nat) : (Encoding.encodeFormula (digit k n)).length = 2820*k+6972 := by
  have hb : (Encoding.encodeFormula (digitCases n)).length = 51 := by rfl
  simp only [digit,Encoding.encodeFormula,List.length_append,List.length_cons,hb,
    productAt,plug_length,indexAt,Capacity.capacity_length]

theorem join_length (n : Nat) (F : Original.Syntax (n+10)) :
    (Encoding.encodeFormula (joinDigits n F)).length = (Encoding.encodeFormula F).length+114 := by
  have hg : (Encoding.encodeFormula (halfGuard n)).length = 107 := by rfl
  simp only [joinDigits,Encoding.encodeFormula,List.length_append,List.length_cons,hg]; omega

theorem length_recurrence (L : Nat → Nat → Nat) (A : Nat) (base : ∀ n, L 0 n=A)
    (step : ∀ h n, L (h+1) n=L h (n+6)+114) : ∀ h n, L h n=A+114*h := by
  intro h
  induction h with
  | zero => intro n; simpa only [Nat.mul_zero,Nat.add_zero] using base n
  | succ h ih =>
    intro n
    rw [step,ih,Nat.mul_succ,Nat.add_assoc]

theorem block_length (k h n : Nat) :
    (Encoding.encodeFormula (blockFormula k h n)).length = 2820*k+6972+114*h := by
  exact length_recurrence (fun i s => (Encoding.encodeFormula (blockFormula k i s)).length)
    (2820*k+6972) (digit_length k) (fun i s => join_length s (blockFormula k i (s+6))) h n

theorem address_length (k n : Nat) : (Encoding.encodeFormula (address k n)).length = 2934*k+6986 := by
  simp only [address,Encoding.encodeFormula,Encoding.encodeTerm,slot,TapeMachine.index_length,
    List.length_cons,List.length_nil,List.length_append,block_length]; omega

theorem indexedBit_length (k n : Nat) : (Encoding.encodeFormula (indexedBit k n)).length = 5754*k+13994 := by
  simp only [indexedBit,Encoding.encodeFormula,List.length_cons,List.length_append,
    bindAt_length,address_length,bitAtSlots_length,indexAt]; omega

theorem indexedSymbol_length (k n : Nat) (a : Option Bool) :
    (Encoding.encodeFormula (indexedSymbol k n a)).length =
      (Encoding.encodeFormula (symbolFormula k (n+1) a)).length + (2934*k+6999) := by
  simp only [indexedSymbol,Encoding.encodeFormula,List.length_cons,List.length_append,bindAt_length,
    address_length,indexAt]; omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit
