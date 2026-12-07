module

public import PresburgerShortMultiplication

/-! Original-language predicates for the primes below 2^(2^k) and their least
positive common multiple. The latter bounds an interval on which the prime
residues separate natural numbers. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes

/-- The argument in the first slot must fit the preceding multiplication range. -/
def inRange (k n : Nat) : Original.Syntax (n+1) :=
  call k (n+1) (slot 3) .zero .zero

theorem range_correct (k n : Nat) (ρ : Env n) (x : Nat) :
    Original.eval (inRange k n) (push x ρ) ↔ x < radix k := by
  simp only [inRange,call,triple,Original.eval,product_correct]
  change (∃ i j l : Nat, (i=x ∧ j=0 ∧ l=0) ∧ Product k i j l) ↔ _
  rw [bind_triple]
  simp [Product]

/-- The three outer variables in introduction order are x, d and q. -/
def factorCall (k n : Nat) : Original.Syntax (n+3) :=
  call k (n+3) (slot 4) (slot 3) (slot 5)

theorem factor_correct (k n : Nat) (ρ : Env n) (x d q : Nat) :
    Original.eval (factorCall k n) (push q (push d (push x ρ))) ↔ Product k d q x := by
  simp only [factorCall,call,triple,Original.eval,product_correct]
  exact bind_triple (Product k) d q x

/-- The explicit lower bound excludes both zero and one. -/
def primeFormula (k n : Nat) : Original.Syntax (n+1) :=
  .conj (inRange k n)
    (.conj (.ex (.eq (slot 1) (.succ (.succ (slot 0)))))
      (.all (.all (.imp (factorCall k n)
        (.disj (.eq (slot 1) (.succ .zero)) (.eq (slot 1) (slot 2)))))))

theorem prime_correct (k n : Nat) (ρ : Env n) (x : Nat) :
    Original.eval (primeFormula k n) (push x ρ) ↔ Pn k x := by
  simp only [primeFormula,Original.eval,range_correct,factor_correct]
  change (x < radix k ∧ (∃ a : Nat, x = (a+1)+1) ∧
    ∀ d q : Nat, Product k d q x → d=1 ∨ d=x) ↔ Pn k x
  constructor
  · rintro ⟨hx,⟨a,ha⟩,H⟩
    refine ⟨hx,Nat.prime_def_lt.mpr ⟨by omega,?_⟩⟩
    intro d hd hdvd
    obtain ⟨q,hq⟩ := hdvd
    exact (H d q ⟨lt_trans hd hx,hq.symm⟩).resolve_right (ne_of_lt hd)
  · rintro ⟨hx,hp⟩
    have h₂ := hp.two_le
    refine ⟨hx,⟨x-2,by omega⟩,?_⟩
    intro d q H
    exact hp.eq_one_or_self_of_dvd d ⟨q,H.2.symm⟩

def Common (k x : Nat) : Prop := 0<x ∧ ∀ p : Nat, Pn k p → p ∣ x

def commonFormula (k n : Nat) : Original.Syntax (n+1) :=
  .conj (.neg (.eq (slot 0) .zero))
    (.all (.imp (primeFormula k (n+1)) (.ex (factorCall k n))))

theorem common_correct (k n : Nat) (ρ : Env n) (x : Nat) :
    Original.eval (commonFormula k n) (push x ρ) ↔ Common k x := by
  simp only [commonFormula,Original.eval,prime_correct,factor_correct]
  change (x≠0 ∧ ∀ p : Nat, Pn k p → ∃ q : Nat, Product k p q x) ↔ Common k x
  constructor
  · rintro ⟨hx,H⟩
    refine ⟨by omega,?_⟩
    intro p hp
    obtain ⟨q,hq⟩ := H p hp
    exact ⟨q,hq.2.symm⟩
  · rintro ⟨hx,H⟩
    refine ⟨by omega,?_⟩
    intro p hp
    obtain ⟨q,hq⟩ := H p hp
    exact ⟨q,hp.1,hq.symm⟩

def leastFormula (k n : Nat) : Original.Syntax (n+1) :=
  .conj (commonFormula k n) (.all (.imp (commonFormula k (n+1))
    (.ex (.eq (.add (slot 2) (slot 0)) (slot 1)))))

theorem common_iff (k x : Nat) :
    Common k x ↔ 0<x ∧ ∀ p : Nat, Nat.Prime p → p<radix k → p ∣ x := by
  constructor
  · rintro ⟨hx,H⟩
    exact ⟨hx,fun p hp hlt => H p ⟨hlt,hp⟩⟩
  · rintro ⟨hx,H⟩
    exact ⟨hx,fun p hp => H p hp.2 hp.1⟩

theorem least_correct (k n : Nat) (ρ : Env n) (x : Nat) :
    Original.eval (leastFormula k n) (push x ρ) ↔ Gn k x := by
  simp only [leastFormula,Original.eval,common_correct]
  change (Common k x ∧ ∀ y : Nat, Common k y → ∃ t : Nat, x+t=y) ↔ _
  simp only [common_iff]
  constructor
  · rintro ⟨⟨hx,H⟩,hmin⟩
    refine ⟨hx,H,?_⟩
    intro y hy h
    obtain ⟨t,ht⟩ := hmin y ⟨hy,h⟩
    omega
  · rintro ⟨hx,H,hmin⟩
    refine ⟨⟨hx,H⟩,?_⟩
    rintro y ⟨hy,h⟩
    have hle := hmin y hy h
    exact ⟨y-x,by omega⟩

/-- Fold the lcm over primes strictly below B, starting with one. -/
def primeLCM : Nat → Nat
  | 0 => 1
  | B+1 => if B.Prime then Nat.lcm (primeLCM B) B else primeLCM B

theorem primeLCM_pos (B : Nat) : 0 < primeLCM B := by
  induction B with
  | zero => decide
  | succ B ih =>
    by_cases hp : B.Prime
    · simpa only [primeLCM,ite_eq_left hp] using Nat.lcm_pos ih hp.pos
    · simpa only [primeLCM,ite_eq_right hp] using ih

theorem primeLCM_dvd_iff (B x : Nat) :
    primeLCM B ∣ x ↔ ∀ p : Nat, p.Prime → p<B → p ∣ x := by
  induction B with
  | zero => simp [primeLCM]
  | succ B ih =>
    by_cases hp : B.Prime
    · rw [primeLCM,ite_eq_left hp]
      constructor
      · intro H p hprime hlt
        rcases (show p<B ∨ p=B by omega) with h | rfl
        · exact ih.mp (dvd_trans (Nat.dvd_lcm_left _ _) H) p hprime h
        · exact dvd_trans (Nat.dvd_lcm_right _ _) H
      · intro H
        exact Nat.lcm_dvd (ih.mpr (fun p h hlt => H p h (by omega))) (H B hp (by omega))
    · rw [primeLCM,ite_eq_right hp,ih]
      constructor
      · intro H p h hlt
        have hne : p≠B := fun e => hp (e ▸ h)
        exact H p h (by omega)
      · exact fun H p h hlt => H p h (by omega)

theorem least_value (k x : Nat) : Gn k x ↔ x = primeLCM (radix k) := by
  let B := radix k
  have hpos := primeLCM_pos B
  have Hall := (primeLCM_dvd_iff B (primeLCM B)).mp (dvd_refl _)
  constructor
  · rintro ⟨hx,H,hmin⟩
    exact Nat.le_antisymm (hmin _ hpos Hall) (Nat.le_of_dvd hx ((primeLCM_dvd_iff B x).mpr H))
  · intro he
    subst x
    refine ⟨hpos,Hall,?_⟩
    intro y hy h
    exact Nat.le_of_dvd hy ((primeLCM_dvd_iff B y).mpr h)

theorem exists_unique_least (k n : Nat) (ρ : Env n) :
    ∃! x : Nat, Original.eval (leastFormula k n) (push x ρ) := by
  refine ⟨primeLCM (radix k),(least_correct k n ρ _).mpr ((least_value k _).mpr rfl),?_⟩
  exact fun x hx => (least_value k x).mp ((least_correct k n ρ x).mp hx)

/-- Congruent numbers have a truncated difference divisible by the modulus. -/
theorem dvd_gap (p a b : Nat) (h : a%p=b%p) : p ∣ a-b := by
  obtain ⟨t,ht | ht⟩ := (Original.congruent_witness p a b).mpr h
  · exact ⟨t,by omega⟩
  · have hz : a-b=0 := by omega
    simp [hz]

theorem residues_separate (k g a b : Nat) (hg : Gn k g) (ha : a<g) (hb : b<g) :
    (∀ p : Nat, Pn k p → a%p=b%p) ↔ a=b := by
  have gap (u v : Nat) (hu : u<g) (eqs : ∀ p : Nat, Pn k p → u%p=v%p) : u≤v := by
    have hd : primeLCM (radix k) ∣ u-v :=
      (primeLCM_dvd_iff _ _).mpr (fun p hp hlt => dvd_gap p u v (eqs p ⟨hlt,hp⟩))
    rw [← (least_value k g).mp hg] at hd
    by_contra! h
    have hpos : 0<u-v := by omega
    have hle := Nat.le_of_dvd hpos hd
    omega
  constructor
  · intro H
    exact Nat.le_antisymm (gap a b ha H) (gap b a hb (fun p hp => (H p hp).symm))
  · rintro rfl p hp
    rfl

/-- Modular multiplication recovers the ordinary product when the product and
the candidate are both inside the separating interval. -/
theorem product_residues (k g x y z : Nat) (hg : Gn k g) (hxy : x*y<g) (hz : z<g) :
    (∀ p : Nat, Pn k p → ((x%p)*(y%p))%p=z%p) ↔ x*y=z := by
  simpa only [← Nat.mul_mod] using (residues_separate k g (x*y) z hg hxy hz)

theorem empty_prime_range : Gn 0 1 := (least_value 0 1).mpr (by decide)

/-- The residues agree at every small prime while the ordinary product is six.
All three inputs lie below the common modulus. -/
theorem product_wrap_example :
    Gn 1 6 ∧ (2<6 ∧ 3<6 ∧ 0<6) ∧
    (∀ p : Nat, Pn 1 p → ((2%p)*(3%p))%p=0%p) ∧ (2:Nat)*3≠0 := by
  refine ⟨(least_value 1 6).mpr (by decide),by decide,?_,by decide⟩
  intro p hp
  have hlow := hp.2.two_le
  have hhigh : p<4 := hp.1
  rcases (show p=2 ∨ p=3 by omega) with rfl | rfl <;> decide

theorem range_length (k n : Nat) :
    (Encoding.encodeFormula (inRange k n)).length = 235*k+51 := by
  simp [inRange,call_length,product_length,slot,Encoding.encodeTerm,TapeMachine.index_length]

theorem factor_length (k n : Nat) :
    (Encoding.encodeFormula (factorCall k n)).length = 235*k+62 := by
  simp [factorCall,call_length,product_length,slot,Encoding.encodeTerm,TapeMachine.index_length]

theorem prime_length (k n : Nat) :
    (Encoding.encodeFormula (primeFormula k n)).length = 470*k+142 := by
  simp [primeFormula,Encoding.encodeFormula,range_length,factor_length,slot,
    Encoding.encodeTerm,TapeMachine.index_length,List.length_append]; omega

theorem common_length (k n : Nat) :
    (Encoding.encodeFormula (commonFormula k n)).length = 705*k+213 := by
  simp [commonFormula,Encoding.encodeFormula,prime_length,factor_length,slot,
    Encoding.encodeTerm,TapeMachine.index_length,List.length_append]; omega

theorem least_length (k n : Nat) :
    (Encoding.encodeFormula (leastFormula k n)).length = 1410*k+441 := by
  simp [leastFormula,Encoding.encodeFormula,common_length,slot,
    Encoding.encodeTerm,TapeMachine.index_length,List.length_append]; omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes
