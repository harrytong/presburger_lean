module

public import PresburgerCorrectedProduct

/-! A quantitative range for the corrected multiplication formula.
The proof compares a central binomial coefficient with a power of the lcm of
the small primes. All sizes and bounds are natural numbers. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.Capacity

theorem central_lower (n : Nat) : 2^n ≤ n.centralBinom := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : 2*n.centralBinom ≤ (n+1).centralBinom := by
      by_contra! h
      have hh := Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos n)
      rw [Nat.succ_mul_centralBinom_succ] at hh
      nlinarith [Nat.zero_le (n*n.centralBinom)]
    rw [pow_succ]
    omega

/-- If the prime cutoff exceeds 2n, the lcm contains every prime in the
central coefficient. An e-fold power supplies all multiplicities when 2n≤2^e. -/
theorem central_dvd (n cutoff e : Nat) (hn : 0<n) (hc : 2*n<cutoff) (hw : 2*n≤2^e) :
    n.centralBinom ∣ (primeLCM cutoff)^e := by
  have hpos : 0 < (primeLCM cutoff)^e := pow_pos (primeLCM_pos cutoff) e
  apply (Nat.factorization_prime_le_iff_dvd (Nat.centralBinom_ne_zero n) hpos.ne').mp
  intro p hp
  by_cases hzero : n.centralBinom.factorization p = 0
  · simp [hzero]
  have hle := Nat.le_two_mul_of_factorization_centralBinom_pos (Nat.pos_of_ne_zero hzero)
  have hpd : p ∣ primeLCM cutoff := (primeLCM_dvd_iff cutoff _).mp (dvd_refl _) p hp (lt_of_le_of_lt hle hc)
  have hpow : p ^ (n.centralBinom.factorization p) ≤ 2*n := by
    change p ^ ((2*n).choose n).factorization p ≤ 2*n
    exact Nat.pow_factorization_choose_le (by omega)
  have htwo : (2:Nat) ^ (n.centralBinom.factorization p) ≤ p ^ (n.centralBinom.factorization p) := by
    gcongr; exact hp.two_le
  have hex : n.centralBinom.factorization p ≤ e := by
    by_contra! h
    have hh := Nat.pow_lt_pow_right (by decide : 1 < (2:Nat)) h
    exact (not_lt_of_ge (htwo.trans (hpow.trans hw))) hh
  exact (hp.pow_dvd_iff_le_factorization hpos.ne').mp
    (dvd_trans (pow_dvd_pow p hex) (pow_dvd_pow_of_dvd hpd e))

theorem central_envelope (n cutoff e : Nat) (hn : 0<n) (hc : 2*n<cutoff) (hw : 2*n≤2^e) :
    2^n ≤ (primeLCM cutoff)^e :=
  (central_lower n).trans (Nat.le_of_dvd (pow_pos (primeLCM_pos cutoff) e) (central_dvd n cutoff e hn hc hw))

theorem lcm_mono {a b : Nat} (hab : a≤b) : primeLCM a ≤ primeLCM b := by
  apply Nat.le_of_dvd (primeLCM_pos b)
  apply (primeLCM_dvd_iff a _).mpr
  intro p hp hpa
  exact (primeLCM_dvd_iff b _).mp (dvd_refl _) p hp (lt_of_lt_of_le hpa hab)

theorem four_mul_le_power (B : Nat) (h : 4≤B) : 4*B ≤ 2^B := by
  obtain ⟨d,rfl⟩ : ∃ d : Nat, B=4+d := ⟨B-4,by omega⟩
  clear h
  induction d with
  | zero => decide
  | succ d ih =>
    change 4*((4+d)+1) ≤ 2^((4+d)+1)
    rw [pow_succ]
    omega

theorem quartic_capacity (B : Nat) (hB : 2≤B) :
    2^(2*B) ≤ primeLCM (B^4) := by
  by_cases hbig : 4≤B
  · have hBpos : 0 < B := by omega
    let n := (2*B)*(2*B)
    have hs : 16 ≤ B*B := by
      simpa using (Nat.mul_le_mul hbig hbig)
    have hc : 2*n < B^4 := by
      dsimp [n]
      have hmul := Nat.mul_le_mul_right (B*B) hs
      nlinarith
    have hw : 2*n ≤ 2^(2*B) := by
      have h := four_mul_le_power B hbig
      have hsq := Nat.mul_le_mul h h
      calc
        2*n ≤ (2^B)*(2^B) := by dsimp [n]; nlinarith
        _ = 2^(2*B) := by rw [two_mul B,pow_add]
    have H := central_envelope n (B^4) (2*B) (by dsimp [n]; positivity) hc hw
    have hpow : ((2:Nat)^(2*B))^(2*B) ≤ (primeLCM (B^4))^(2*B) := by
      rw [← pow_mul]
      exact H
    by_contra! h
    exact (not_lt_of_ge hpow) (Nat.pow_lt_pow_left h (by omega : 2*B ≠ 0))
  · have h₁ : (2:Nat)^(2*B) ≤ 2^6 := by
      apply Nat.pow_le_pow_right (by decide : 0 < (2:Nat))
      omega
    have h₂ : 2^6 ≤ primeLCM 16 := by decide
    have h₃ : 16 ≤ B^4 := by
      calc
        16 = (2:Nat)^4 := by decide
        _ ≤ _ := by gcongr
    exact h₁.trans (h₂.trans (lcm_mono h₃))

theorem radix_at_least_two (k : Nat) : 2 ≤ radix k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [radix_step]
    have h := Nat.mul_le_mul ih ih
    omega

theorem radix_fourth (k : Nat) : radix (k+2) = (radix k)^4 := by
  rw [radix_step (k+1),radix_step k]
  ring

theorem modulus_lower (k : Nat) :
    2^(2*radix k) ≤ primeLCM (radix (k+2)) := by
  rw [radix_fourth]
  exact quartic_capacity _ (radix_at_least_two k)

theorem factorial_upper (B : Nat) : B.factorial ≤ B^B := by
  induction B with
  | zero => decide
  | succ B ih =>
    rw [Nat.factorial_succ,pow_succ]
    have h : B^B ≤ (B+1)^B := by gcongr; omega
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (B+1) (ih.trans h)

theorem primeLCM_upper (B : Nat) : primeLCM B ≤ 2^(B*B) := by
  have hbase : B ≤ 2^B := by
    induction B with
    | zero => decide
    | succ B ih =>
      rw [pow_succ]
      have hpos : 0 < (2:Nat)^B := by positivity
      omega
  have hd : primeLCM B ∣ B.factorial :=
    (primeLCM_dvd_iff B _).mpr (fun p hp hlt => Nat.dvd_factorial hp.pos (Nat.le_of_lt hlt))
  calc
    primeLCM B ≤ B.factorial := Nat.le_of_dvd (Nat.factorial_pos B) hd
    _ ≤ B^B := factorial_upper B
    _ ≤ ((2:Nat)^B)^B := by gcongr
    _ = 2^(B*B) := (pow_mul _ _ _).symm

theorem modulus_upper (k : Nat) : primeLCM (radix k) ≤ 2^(radix (k+1)) := by
  rw [radix_step]
  exact primeLCM_upper _

/-- Both unsigned operands can occupy the full stated bit width. There is no
assumption about z or an external assumption that their product fits. -/
theorem full_width_product (k n : Nat) (ρ : Env n) (x y z : Nat)
    (hx : x<2^(radix k)) (hy : y<2^(radix k)) :
    Original.eval (formula (k+2) n) (push z (push y (push x ρ))) ↔ x*y=z := by
  let W : Nat := 2^(radix k)
  have hw : 0 < W := by dsimp [W]; positivity
  have hcap : W*W ≤ primeLCM (radix (k+2)) := by
    simpa only [W,two_mul,pow_add] using modulus_lower k
  have hW : W ≤ W*W := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left W (show 1≤W by omega)
  have hsmall : x*y < W*W := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_right y (Nat.le_of_lt hx))
      (Nat.mul_lt_mul_of_pos_left hy hw)
  rw [formula_correct]
  constructor
  · exact fun H => H.2.2.2
  · rintro rfl
    exact ⟨lt_of_lt_of_le hx (hW.trans hcap),lt_of_lt_of_le hy (hW.trans hcap),
      lt_of_lt_of_le hsmall hcap,rfl⟩

theorem capacity_length (k n : Nat) :
    (Encoding.encodeFormula (formula (k+2) n)).length = 2820*k+6882 := by
  rw [formula_length]
  omega

/-- A closed sentence whose sole existential witness is the prime modulus. -/
def witnessSentence (k : Nat) : Original.Syntax 0 := .ex (leastFormula (k+2) 0)

theorem witness_value (k g : Nat) :
    Original.eval (leastFormula (k+2) 0) (push g emptyEnv) ↔
      g = primeLCM (radix (k+2)) :=
  (least_correct (k+2) 0 emptyEnv g).trans (least_value (k+2) g)

theorem witness_sentence_true (k : Nat) : Original.eval (witnessSentence k) emptyEnv :=
  ⟨primeLCM (radix (k+2)), (witness_value k _).mpr rfl⟩

theorem every_witness_large (k g : Nat)
    (h : Original.eval (leastFormula (k+2) 0) (push g emptyEnv)) :
    2^(2*radix k) ≤ g := by
  rw [(witness_value k g).mp h]
  exact modulus_lower k

theorem witness_input_length (k : Nat) :
    TapeMachine.model.length (Original.toCore (witnessSentence k)) = 1410*k+3262 := by
  rw [TapeMachine.original_length]
  simp [witnessSentence,Encoding.encodeFormula,least_length]; omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.Capacity
