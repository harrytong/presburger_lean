module

public import FormulaEncoding
public import YasuharaOriginal

/-! Base case for bounded witnesses in the original language.
With the older variables fixed, each term is affine in the newest variable.
Past both constant terms an equality depends only on its two slopes and
constant terms. This gives one representative for the whole remaining tail. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.WitnessBase

def cutoff {n : Nat} (A : Original.Syntax n) (m : Nat) :=
  (Encoding.encodeFormula A).length * (m+1) + 1

theorem term_bound {n : Nat} (t : Term n) (ρ : Env n) (m : Nat)
    (bounded : ∀ i : Fin n, ρ i ≤ m) : t.eval ρ ≤ Encoding.termSize t*(m+1) := by
  induction t with
  | zero => exact Nat.zero_le _
  | var i =>
    change ρ i≤1*(m+1)
    simpa only [Nat.one_mul] using (bounded i).trans (Nat.le_succ m)
  | succ t ih =>
    simp only [Term.eval,Encoding.termSize,Nat.add_mul,Nat.one_mul]
    omega
  | add s t hs ht =>
    simp only [Term.eval,Encoding.termSize,Nat.add_mul,Nat.one_mul]
    omega

theorem intercept_bound {n : Nat} (t : Term (n+1)) (ρ : Env n) (m : Nat)
    (bounded : ∀ i : Fin n, ρ i ≤ m) :
    (Paper.linearize t).rest.eval ρ ≤ Encoding.termSize t*(m+1) := by
  have allFit : ∀ i : Fin (n+1), push 0 ρ i ≤ m := Fin.cases (Nat.zero_le m) (fun j => bounded j)
  have h := term_bound t (push 0 ρ) m allFit
  rw [← Paper.linearize_correct t 0 ρ] at h
  simpa only [Paper.Linear.value,Nat.mul_zero,Nat.zero_add] using h

theorem separated (a b p q x : Nat) (slopes : a<b) (small : p<x) :
    a*x+p < b*x+q := by
  have le := Nat.mul_le_mul_right x (show a+1≤b by omega)
  rw [Nat.succ_mul] at le
  omega

theorem affine_tail (a b p q x : Nat) (hp : p<x) (hq : q<x) :
    a*x+p=b*x+q ↔ a=b ∧ p=q := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | hab | hba
    · exact False.elim ((Nat.ne_of_lt (separated a b p q x hab hp)) h)
    · subst b
      exact ⟨rfl,Nat.add_left_cancel h⟩
    · exact False.elim ((Nat.ne_of_lt (separated b a q p x hba hq)) h.symm)
  · rintro ⟨rfl,rfl⟩
    rfl

theorem atomic_tail {n : Nat} (s t : Term (n+1)) (ρ : Env n) (m L x y : Nat)
    (bounded : ∀ i : Fin n, ρ i ≤ m) (hs : Encoding.termSize s≤L) (ht : Encoding.termSize t≤L)
    (hx : L*(m+1)<x) (hy : L*(m+1)<y) :
    s.eval (push x ρ)=t.eval (push x ρ) ↔ s.eval (push y ρ)=t.eval (push y ρ) := by
  have sp := (intercept_bound s ρ m bounded).trans (Nat.mul_le_mul_right (m+1) hs)
  have tp := (intercept_bound t ρ m bounded).trans (Nat.mul_le_mul_right (m+1) ht)
  rw [← Paper.linearize_correct s x ρ,← Paper.linearize_correct t x ρ,
      ← Paper.linearize_correct s y ρ,← Paper.linearize_correct t y ρ]
  unfold Paper.Linear.value
  exact (affine_tail _ _ _ _ x (lt_of_le_of_lt sp hx) (lt_of_le_of_lt tp hx)).trans
    (affine_tail _ _ _ _ y (lt_of_le_of_lt sp hy) (lt_of_le_of_lt tp hy)).symm

/-- Lift agreement on small equalities through all original Boolean connectives. -/
theorem matrix_congr {n : Nat} (A : Original.Syntax n) (L : Nat) :
    ∀ (ρ σ : Env n), Yasuhara.OriginalRoute.syntaxQuantifiers A=0 →
      Encoding.formulaSize A≤L →
      (∀ s t : Term n, Encoding.termSize s≤L → Encoding.termSize t≤L →
        (s.eval ρ=t.eval ρ ↔ s.eval σ=t.eval σ)) →
      (Original.eval A ρ ↔ Original.eval A σ) := by
  induction A with
  | eq s t =>
    intro ρ σ _ size agree
    simp only [Encoding.formulaSize] at size
    exact agree s t (by omega) (by omega)
  | neg p ih =>
    intro ρ σ free size agree
    simp only [Encoding.formulaSize] at size
    exact not_congr (ih ρ σ free (by omega) agree)
  | conj p q ip iq | disj p q ip iq | imp p q ip iq | iff p q ip iq =>
    intro ρ σ free size agree
    simp only [Yasuhara.OriginalRoute.syntaxQuantifiers] at free
    simp only [Encoding.formulaSize] at size
    have left := ip ρ σ (by omega) (by omega) agree
    have right := iq ρ σ (by omega) (by omega) agree
    simp only [Original.eval]
    tauto
  | ex p _ | all p _ =>
    intro ρ σ free
    simp only [Yasuhara.OriginalRoute.syntaxQuantifiers] at free
    omega

theorem clamp_correct {n : Nat} (A : Original.Syntax (n+1)) (ρ : Env n) (m x : Nat)
    (free : Yasuhara.OriginalRoute.syntaxQuantifiers A=0) (bounded : ∀ i : Fin n, ρ i ≤ m) :
    Original.eval A (push x ρ) ↔ Original.eval A (push (min x (cutoff A m)) ρ) := by
  by_cases h : x≤cutoff A m
  · rw [min_eq_left h]
  · rw [min_eq_right (Nat.le_of_lt (lt_of_not_ge h))]
    apply matrix_congr A (Encoding.encodeFormula A).length _ _ free (Encoding.formulaSize_le_length A)
    intro s t hs ht
    apply atomic_tail s t ρ m _ x (cutoff A m) bounded hs ht
    · unfold cutoff at h
      omega
    · exact Nat.lt_succ_self _

theorem exists_bounded {n : Nat} (A : Original.Syntax (n+1)) (ρ : Env n) (m : Nat)
    (free : Yasuhara.OriginalRoute.syntaxQuantifiers A=0) (bounded : ∀ i : Fin n, ρ i ≤ m) :
    Original.eval (.ex A) ρ ↔ ∃ x≤cutoff A m, Original.eval A (push x ρ) := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨min x (cutoff A m),min_le_right _ _,(clamp_correct A ρ m x free bounded).mp hx⟩
  · rintro ⟨x,_,hx⟩
    exact ⟨x,hx⟩

theorem forall_bounded {n : Nat} (A : Original.Syntax (n+1)) (ρ : Env n) (m : Nat)
    (free : Yasuhara.OriginalRoute.syntaxQuantifiers A=0) (bounded : ∀ i : Fin n, ρ i ≤ m) :
    Original.eval (.all A) ρ ↔ ∀ x≤cutoff A m, Original.eval A (push x ρ) := by
  constructor
  · intro h x _
    exact h x
  · intro h x
    exact (clamp_correct A ρ m x free bounded).mpr (h _ (min_le_right _ _))

/-- The term language allows unary numerals of any size even with no parameters.
A uniform base bound therefore has to account for the matrix size. -/
theorem numeral_witness (B : Nat) :
    ∃ A : Original.Syntax 1, Yasuhara.OriginalRoute.syntaxQuantifiers A=0 ∧
      Original.eval (.ex A) emptyEnv ∧ ∀ x≤B, ¬ Original.eval A (push x emptyEnv) := by
  let A : Original.Syntax 1 := .eq (.var 0) (Term.numeral (B+1))
  have atValue (x : Nat) : Original.eval A (push x emptyEnv) ↔ x=B+1 := by
    simp only [A,Original.eval,Term.eval,Term.eval_numeral,push_zero]
  refine ⟨A,rfl,⟨B+1,(atValue _).mpr rfl⟩,?_⟩
  intro x hx yes
  have eqn := (atValue x).mp yes
  omega

/-- Inclusive downward scan. The endpoint zero is tested as well. -/
def scan (test : Nat → Bool) : Nat → Bool
  | 0 => test 0
  | k+1 => if test (k+1) then true else scan test k

theorem scan_correct (test : Nat → Bool) (k : Nat) :
    scan test k=true ↔ ∃ x≤k, test x=true := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    cases last : test (k+1) with
    | true =>
      constructor
      · intro _; exact ⟨k+1,Nat.le_refl _,last⟩
      · intro _; simp [scan,last]
    | false =>
      simp only [scan,last,Bool.false_eq_true,ite_false]
      rw [ih]
      constructor
      · rintro ⟨x,hx,yes⟩
        exact ⟨x,by omega,yes⟩
      · rintro ⟨x,hx,yes⟩
        have ne : x≠k+1 := by intro eqn; rw [eqn,last] at yes; contradiction
        exact ⟨x,by omega,yes⟩

/-- Evaluate syntax with all quantified variables restricted to 0 through B. -/
def evalWithin (B : Nat) : {n : Nat} → Original.Syntax n → Env n → Bool
  | _, .eq s t, ρ => decide (s.eval ρ=t.eval ρ)
  | _, .neg p, ρ => !(evalWithin B p ρ)
  | _, .conj p q, ρ => evalWithin B p ρ && evalWithin B q ρ
  | _, .disj p q, ρ => evalWithin B p ρ || evalWithin B q ρ
  | _, .imp p q, ρ => !(evalWithin B p ρ) || evalWithin B q ρ
  | _, .iff p q, ρ => decide (evalWithin B p ρ=evalWithin B q ρ)
  | _, .ex p, ρ => scan (fun x => evalWithin B p (push x ρ)) B
  | _, .all p, ρ => !(scan (fun x => !(evalWithin B p (push x ρ))) B)

theorem eval_matrix (B : Nat) {n : Nat} (A : Original.Syntax n) :
    ∀ ρ : Env n, Yasuhara.OriginalRoute.syntaxQuantifiers A=0 →
      (evalWithin B A ρ=true ↔ Original.eval A ρ) := by
  induction A with
  | eq s t => intro ρ _; simp [evalWithin,Original.eval]
  | neg p ih =>
    intro ρ free
    have hp := ih ρ free
    change (!(evalWithin B p ρ))=true ↔ ¬ Original.eval p ρ
    cases h : evalWithin B p ρ <;> simp [h] at hp ⊢ <;> tauto
  | conj p q ip iq | disj p q ip iq | imp p q ip iq | iff p q ip iq =>
    intro ρ free
    simp only [Yasuhara.OriginalRoute.syntaxQuantifiers] at free
    have hp := ip ρ (by omega)
    have hq := iq ρ (by omega)
    simp only [evalWithin,Original.eval]
    cases h : evalWithin B p ρ <;> cases g : evalWithin B q ρ <;>
      simp [h,g] at hp hq ⊢ <;> tauto
  | ex p _ | all p _ =>
    intro ρ free
    simp only [Yasuhara.OriginalRoute.syntaxQuantifiers] at free
    omega

theorem check_exists {n : Nat} (A : Original.Syntax (n+1)) (ρ : Env n) (m : Nat)
    (free : Yasuhara.OriginalRoute.syntaxQuantifiers A=0) (bounded : ∀ i : Fin n, ρ i ≤ m) :
    evalWithin (cutoff A m) (.ex A) ρ=true ↔ Original.eval (.ex A) ρ := by
  rw [exists_bounded A ρ m free bounded]
  change scan _ (cutoff A m)=true ↔ _
  rw [scan_correct]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hx,(eval_matrix _ A _ free).mp h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hx,(eval_matrix _ A _ free).mpr h⟩

theorem check_forall {n : Nat} (A : Original.Syntax (n+1)) (ρ : Env n) (m : Nat)
    (free : Yasuhara.OriginalRoute.syntaxQuantifiers A=0) (bounded : ∀ i : Fin n, ρ i ≤ m) :
    evalWithin (cutoff A m) (.all A) ρ=true ↔ Original.eval (.all A) ρ := by
  let B := cutoff A m
  let bad := fun x => !(evalWithin B A (push x ρ))
  have counter : scan bad B=true ↔ ∃ x≤B, ¬ Original.eval A (push x ρ) := by
    rw [scan_correct]
    apply exists_congr
    intro x
    apply and_congr Iff.rfl
    have hp := eval_matrix B A (push x ρ) free
    change (!(evalWithin B A (push x ρ)))=true ↔ ¬ Original.eval A (push x ρ)
    cases h : evalWithin B A (push x ρ) <;> simp [h] at hp ⊢ <;> tauto
  rw [forall_bounded A ρ m free bounded]
  change (!(scan bad B))=true ↔ ∀ x≤B, Original.eval A (push x ρ)
  constructor
  · intro yes x hx
    by_contra no
    have found := counter.mpr ⟨x,hx,no⟩
    simp [found] at yes
  · intro allHold
    cases found : scan bad B with
    | false => rfl
    | true =>
      obtain ⟨x,hx,no⟩ := counter.mp found
      exact False.elim (no (allHold x hx))

end YuTong.Presburger.Complexity.WitnessBase
