module

public import PresburgerWitnessBase

/-! Bounded representatives for one free variable of an arbitrarily nested
original formula. The bounds are computed on its Yasuhara elimination output. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.WitnessPeriod

def width {n : Nat} : QF n → Nat
  | .atom (.eq s t) | .atom (.lt s t) => max (Encoding.termSize s) (Encoding.termSize t)
  | .atom (.cong _ _ _ _) | .top | .bot => 0
  | .neg p => width p
  | .conj p q | .disj p q => max (width p) (width q)

def period {n : Nat} : QF n → Nat
  | .atom (.cong k _ _ _) => k
  | .atom (.eq _ _) | .atom (.lt _ _) | .top | .bot => 1
  | .neg p => period p
  | .conj p q | .disj p q => Nat.lcm (period p) (period q)

theorem period_pos {n : Nat} (q : QF n) : 0 < period q := by
  induction q with
  | atom a => cases a <;> first | assumption | exact Nat.zero_lt_one
  | top | bot => exact Nat.zero_lt_one
  | neg _ ih => exact ih
  | conj _ _ ih jh | disj _ _ ih jh => exact Nat.lcm_pos ih jh

theorem affine_lt_tail (a b p q x : Nat) (hp : p < x) (hq : q < x) :
    a*x+p < b*x+q ↔ a < b ∨ (a = b ∧ p < q) := by
  rcases lt_trichotomy a b with h | h | h
  · have sep := WitnessBase.separated a b p q x h hp
    exact ⟨fun _ => Or.inl h, fun _ => sep⟩
  · subst b
    omega
  · have sep := WitnessBase.separated b a q p x h hq
    omega

theorem lt_agrees {n : Nat} (s t : Term (n+1)) (ρ : Env n) (m W x y : Nat)
    (bounded : ∀ i : Fin n, ρ i ≤ m)
    (hs : Encoding.termSize s ≤ W) (ht : Encoding.termSize t ≤ W)
    (hx : W*(m+1) < x) (hy : W*(m+1) < y) :
    s.eval (push x ρ) < t.eval (push x ρ) ↔ s.eval (push y ρ) < t.eval (push y ρ) := by
  have sp := (WitnessBase.intercept_bound s ρ m bounded).trans (Nat.mul_le_mul_right (m+1) hs)
  have tp := (WitnessBase.intercept_bound t ρ m bounded).trans (Nat.mul_le_mul_right (m+1) ht)
  rw [← Paper.linearize_correct s x ρ, ← Paper.linearize_correct t x ρ,
      ← Paper.linearize_correct s y ρ, ← Paper.linearize_correct t y ρ]
  unfold Paper.Linear.value
  exact (affine_lt_tail _ _ _ _ x (lt_of_le_of_lt sp hx) (lt_of_le_of_lt tp hx)).trans
    (affine_lt_tail _ _ _ _ y (lt_of_le_of_lt sp hy) (lt_of_le_of_lt tp hy)).symm

theorem term_residue {n : Nat} (t : Term (n+1)) (ρ : Env n) (k x y : Nat)
    (h : Cong k x y) : t.eval (push x ρ) % k = t.eval (push y ρ) % k := by
  rw [← Paper.linearize_correct t x ρ, ← Paper.linearize_correct t y ρ]
  change x % k = y % k at h
  simp [Paper.Linear.value, Nat.add_mod, Nat.mul_mod, h]

/-- Above the comparison threshold, the residue class determines truth. -/
theorem tail_agrees {n : Nat} (q : QF (n+1)) (ρ : Env n) (m W D x y : Nat)
    (bounded : ∀ i : Fin n, ρ i ≤ m) (hx : W*(m+1) < x) (hy : W*(m+1) < y)
    (same : Cong D x y) :
    width q ≤ W → period q ∣ D → (q.eval (push x ρ) ↔ q.eval (push y ρ)) := by
  induction q with
  | atom a =>
    intro size divides
    cases a with
    | eq s t =>
      change max (Encoding.termSize s) (Encoding.termSize t) ≤ W at size
      exact WitnessBase.atomic_tail s t ρ m W x y bounded
        ((Nat.le_max_left _ _).trans size) ((Nat.le_max_right _ _).trans size) hx hy
    | lt s t =>
      change max (Encoding.termSize s) (Encoding.termSize t) ≤ W at size
      exact lt_agrees s t ρ m W x y bounded
        ((Nat.le_max_left _ _).trans size) ((Nat.le_max_right _ _).trans size) hx hy
    | cong k hk s t =>
      change k ∣ D at divides
      have h := Paper.congruence_of_dvd divides same
      change (s.eval (push x ρ) % k = t.eval (push x ρ) % k) ↔
        (s.eval (push y ρ) % k = t.eval (push y ρ) % k)
      rw [term_residue s ρ k x y h, term_residue t ρ k x y h]
  | top | bot => intro _ _; exact Iff.rfl
  | neg p ih => intro size divides; exact not_congr (ih size divides)
  | conj p q ih jh | disj p q ih jh =>
    intro size divides
    change max (width p) (width q) ≤ W at size
    change Nat.lcm (period p) (period q) ∣ D at divides
    have hp := ih ((Nat.le_max_left _ _).trans size)
      (dvd_trans (Nat.dvd_lcm_left _ _) divides)
    have hq := jh ((Nat.le_max_right _ _).trans size)
      (dvd_trans (Nat.dvd_lcm_right _ _) divides)
    first | exact and_congr hp hq | exact or_congr hp hq

/-- Keep the initial segment and fold the tail into its first full period. -/
def representative (T D x : Nat) : Nat :=
  if x ≤ T then x else (T+1) + (x-(T+1)) % D

theorem representative_le (T D x : Nat) (positive : 0 < D) :
    representative T D x ≤ T+D := by
  unfold representative
  split
  · omega
  · have h := Nat.mod_lt (x-(T+1)) positive
    omega

theorem representative_residue (T D x : Nat) : Cong D (representative T D x) x := by
  unfold representative Cong
  split
  · rfl
  · rename_i large
    have reconstruct : T+1+(x-(T+1)) = x := by omega
    calc
      ((T+1)+(x-(T+1)) % D) % D = ((T+1)+(x-(T+1))) % D := by
        simp only [Nat.add_mod (T+1) ((x-(T+1)) % D) D,
          Nat.add_mod (T+1) (x-(T+1)) D, Nat.mod_mod]
      _ = x % D := congrArg (fun v => v % D) reconstruct

theorem qf_representative {n : Nat} (q : QF (n+1)) (ρ : Env n) (m x : Nat)
    (bounded : ∀ i : Fin n, ρ i ≤ m) :
    q.eval (push x ρ) ↔
      q.eval (push (representative (width q*(m+1)) (period q) x) ρ) := by
  let T := width q*(m+1)
  by_cases small : x ≤ T
  · change q.eval (push x ρ) ↔ q.eval (push (representative T (period q) x) ρ)
    rw [representative, ite_eq_left small]
  · have beyond : T < representative T (period q) x := by
      rw [representative, ite_eq_right small]
      omega
    exact tail_agrees q ρ m (width q) (period q) x _ bounded (lt_of_not_ge small) beyond
      (Eq.symm (representative_residue T (period q) x)) (Nat.le_refl _) (dvd_refl _)

def bound {n : Nat} (A : Original.Syntax (n+1)) (m : Nat) : Nat :=
  let q := Yasuhara.OriginalRoute.eliminate A
  width q*(m+1) + period q

theorem bounded_representative {n : Nat} (A : Original.Syntax (n+1)) (ρ : Env n) (m x : Nat)
    (bounded : ∀ i : Fin n, ρ i ≤ m) :
    ∃ y ≤ bound A m, (Original.eval A (push x ρ) ↔ Original.eval A (push y ρ)) := by
  let q := Yasuhara.OriginalRoute.eliminate A
  let y := representative (width q*(m+1)) (period q) x
  refine ⟨y, representative_le _ _ _ (period_pos q), ?_⟩
  exact (Yasuhara.OriginalRoute.eliminate_correct A (push x ρ)).symm.trans
    ((qf_representative q ρ m x bounded).trans
      (Yasuhara.OriginalRoute.eliminate_correct A (push y ρ)))

theorem exists_bounded {n : Nat} (A : Original.Syntax (n+1)) (ρ : Env n) (m : Nat)
    (bounded : ∀ i : Fin n, ρ i ≤ m) :
    Original.eval (.ex A) ρ ↔ ∃ x ≤ bound A m, Original.eval A (push x ρ) := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨y,hy,agree⟩ := bounded_representative A ρ m x bounded
    exact ⟨y,hy,agree.mp h⟩
  · rintro ⟨x,_,h⟩
    exact ⟨x,h⟩

theorem forall_bounded {n : Nat} (A : Original.Syntax (n+1)) (ρ : Env n) (m : Nat)
    (bounded : ∀ i : Fin n, ρ i ≤ m) :
    Original.eval (.all A) ρ ↔ ∀ x ≤ bound A m, Original.eval A (push x ρ) := by
  constructor
  · intro h x _
    exact h x
  · intro h x
    obtain ⟨y,hy,agree⟩ := bounded_representative A ρ m x bounded
    exact agree.mpr (h y hy)

end YuTong.Presburger.Complexity.WitnessPeriod
