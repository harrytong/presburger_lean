module

public import PresburgerWitnessSearch

/-! Quantitative projection of an equality-guarded quantifier.
Signed rows describe affine expressions over natural variable assignments.
The extra coordinate at none is the constant term. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.WitnessProjection

abbrev Row (n : Nat) := Option (Fin n) → Int

def value {n : Nat} (f : Row n) (ρ : Env n) : Int :=
  f none + Finset.univ.sum (fun i : Fin n => f (some i) * (ρ i : Int))

def mix {n : Nat} (a b : Int) (f g : Row n) : Row n :=
  fun i => a*f i + b*g i

theorem value_mix {n : Nat} (a b : Int) (f g : Row n) (ρ : Env n) :
    value (mix a b f g) ρ = a*value f ρ + b*value g ρ := by
  simp only [value,mix,add_mul,mul_add,mul_assoc,Finset.mul_sum,Finset.sum_add_distrib]
  ring

def unitRow {n : Nat} (j : Option (Fin n)) : Row n :=
  fun i => if i = j then 1 else 0

theorem value_one {n : Nat} (ρ : Env n) : value (unitRow none) ρ = 1 := by
  simp [value,unitRow]

theorem value_variable {n : Nat} (j : Fin n) (ρ : Env n) :
    value (unitRow (some j)) ρ = (ρ j : Int) := by
  simp [value,unitRow,ite_mul]

def termRow {n : Nat} : Term n → Row n
  | .zero => fun _ => 0
  | .var j => unitRow (some j)
  | .succ s => mix 1 1 (termRow s) (unitRow none)
  | .add s t => mix 1 1 (termRow s) (termRow t)

theorem termRow_correct {n : Nat} (s : Term n) (ρ : Env n) :
    value (termRow s) ρ = (s.eval ρ : Int) := by
  induction s with
  | zero => simp [termRow,value,Term.eval]
  | var j => exact value_variable j ρ
  | succ s ih => simp [termRow,value_mix,value_one,Term.eval,ih]
  | add s t ih jh => simp [termRow,value_mix,Term.eval,ih,jh]

def Fits {n : Nat} (H : Int) (f : Row n) : Prop := ∀ i, |f i| ≤ H

theorem mix_fits {n : Nat} (a b U V : Int) (f g : Row n)
    (hf : Fits U f) (hg : Fits V g) : Fits (abs a * U + abs b * V) (mix a b f g) := by
  intro i
  calc
    abs (a * f i + b * g i) ≤ abs (a * f i) + abs (b * g i) := abs_add_le _ _
    _ = abs a * abs (f i) + abs b * abs (g i) := by simp only [abs_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hf i) (abs_nonneg a))
      (mul_le_mul_of_nonneg_left (hg i) (abs_nonneg b))

theorem unit_fits {n : Nat} (j : Option (Fin n)) : Fits 1 (unitRow j) := by
  intro i
  by_cases h : i = j <;> simp [unitRow,h]

theorem termRow_fits {n : Nat} (s : Term n) : Fits (Encoding.termSize s : Int) (termRow s) := by
  induction s with
  | zero => intro i; simp [termRow,Encoding.termSize]
  | var j => exact unit_fits (some j)
  | succ s ih =>
    intro i
    have h := mix_fits 1 1 _ _ _ _ ih (unit_fits (n := n) none) i
    simp only [abs_one,one_mul] at h
    change |mix 1 1 (termRow s) (unitRow none) i| ≤ ((1+Encoding.termSize s : Nat) : Int)
    omega
  | add s t ih jh =>
    intro i
    have h := mix_fits 1 1 _ _ _ _ ih jh i
    simp only [abs_one,one_mul] at h
    change |mix 1 1 (termRow s) (termRow t) i| ≤
      ((1+Encoding.termSize s+Encoding.termSize t : Nat) : Int)
    omega

def equalityRow {n : Nat} (s t : Term n) : Row n := mix 1 (-1) (termRow s) (termRow t)

theorem equalityRow_correct {n : Nat} (s t : Term n) (ρ : Env n) :
    value (equalityRow s t) ρ = 0 ↔ Original.eval (.eq s t) ρ := by
  simp only [equalityRow,value_mix,termRow_correct,Original.eval]
  omega

theorem equalityRow_length {n : Nat} (s t : Term n) :
    Fits ((Encoding.encodeFormula (.eq s t)).length : Int) (equalityRow s t) := by
  intro i
  have h := mix_fits 1 (-1) _ _ _ _ (termRow_fits s) (termRow_fits t) i
  have len := Encoding.formulaSize_le_length (Original.Syntax.eq s t)
  simp only [Encoding.formulaSize] at len
  change |mix 1 (-1) (termRow s) (termRow t) i| ≤ _
  norm_num only [abs_neg,abs_one,one_mul] at h
  omega

def dropHead {n : Nat} (f : Row (n+1)) : Row n :=
  fun i => f (i.map Fin.succ)

theorem value_split {n : Nat} (f : Row (n+1)) (x : Nat) (ρ : Env n) :
    value f (push x ρ) = f (some 0)*(x : Int) + value (dropHead f) ρ := by
  unfold value
  rw [Fin.sum_univ_succ (fun i : Fin (n+1) => f (some i) * (push x ρ i : Int))]
  simp only [dropHead,Option.map,push_zero,push_succ]
  ring

/-- Substitute h*x = value g and multiply the entire row by h. -/
def project {n : Nat} (h : Nat) (g : Row n) (f : Row (n+1)) : Row n :=
  mix (h : Int) (f (some 0)) (dropHead f) g

theorem project_value {n : Nat} (h x : Nat) (g : Row n) (f : Row (n+1)) (ρ : Env n)
    (pivot : (h : Int)*(x : Int) = value g ρ) :
    value (project h g f) ρ = (h : Int)*value f (push x ρ) := by
  rw [project,value_mix,value_split,← pivot]
  ring

inductive Test where
  | eqZero | negative | divides (k : Nat)
  deriving DecidableEq

def Test.holds : Test → Int → Prop
  | .eqZero, z => z = 0
  | .negative, z => z < 0
  | .divides k, z => (k : Int) ∣ z

def Test.scale (h : Nat) : Test → Test
  | .divides k => .divides (h*k)
  | .eqZero => .eqZero
  | .negative => .negative

theorem scale_correct (t : Test) (h : Nat) (z : Int) (hh : 0 < h) :
    (t.scale h).holds ((h : Int)*z) ↔ t.holds z := by
  have pos : (0 : Int) < h := by exact_mod_cast hh
  cases t with
  | eqZero =>
    change (h : Int) * z = 0 ↔ z = 0
    constructor
    · intro hz
      exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt pos)
    · rintro rfl
      exact mul_zero _
  | negative =>
    change (h : Int)*z < 0 ↔ z < 0
    simpa only [mul_zero] using (mul_lt_mul_iff_of_pos_left pos : (h : Int)*z < (h : Int)*0 ↔ z < 0)
  | divides k =>
    change ((h*k : Nat) : Int) ∣ (h : Int)*z ↔ (k : Int) ∣ z
    rw [Nat.cast_mul]
    constructor
    · rintro ⟨w,hw⟩
      refine ⟨w,?_⟩
      rw [mul_assoc] at hw
      exact mul_left_cancel₀ (ne_of_gt pos) hw
    · rintro ⟨w,rfl⟩
      exact ⟨w,(mul_assoc _ _ _).symm⟩

/-- Conjunction and negation suffice for arbitrary Boolean combinations. -/
inductive Matrix (n : Nat) where
  | atom (t : Test) (f : Row n)
  | neg (p : Matrix n)
  | conj (p q : Matrix n)

def Matrix.holds {n : Nat} : Matrix n → Env n → Prop
  | .atom t f, ρ => t.holds (value f ρ)
  | .neg p, ρ => ¬ p.holds ρ
  | .conj p q, ρ => p.holds ρ ∧ q.holds ρ

def substitute {n : Nat} (h : Nat) (g : Row n) : Matrix (n+1) → Matrix n
  | .atom t f => .atom (t.scale h) (project h g f)
  | .neg p => .neg (substitute h g p)
  | .conj p q => .conj (substitute h g p) (substitute h g q)

theorem substitute_correct {n : Nat} (p : Matrix (n+1)) (h x : Nat) (g : Row n)
    (ρ : Env n) (hh : 0 < h) (pivot : (h : Int)*(x : Int) = value g ρ) :
    (substitute h g p).holds ρ ↔ p.holds (push x ρ) := by
  induction p with
  | atom t f =>
    change (t.scale h).holds (value (project h g f) ρ) ↔ _
    rw [project_value h x g f ρ pivot]
    exact scale_correct t h _ hh
  | neg p ih => exact not_congr ih
  | conj p q ih jh => exact and_congr ih jh

def guarded {n : Nat} (h : Nat) (g : Row n) (p : Matrix (n+1)) : Matrix n :=
  .conj (.neg (.atom .negative g)) (.conj (.atom (.divides h) g) (substitute h g p))

theorem guarded_correct {n : Nat} (p : Matrix (n+1)) (h : Nat) (g : Row n)
    (ρ : Env n) (hh : 0 < h) : (guarded h g p).holds ρ ↔
      ∃ x : Nat, (h : Int)*(x : Int) = value g ρ ∧ p.holds (push x ρ) := by
  change (¬ value g ρ < 0) ∧ ((h : Int) ∣ value g ρ) ∧ (substitute h g p).holds ρ ↔ _
  have pos : (0 : Int) < h := by exact_mod_cast hh
  constructor
  · rintro ⟨nonneg,⟨w,hw⟩,ok⟩
    have hw0 : 0 ≤ w := by
      by_contra! neg
      have bad := mul_neg_of_pos_of_neg pos neg
      rw [← hw] at bad
      exact nonneg bad
    have wc : (w.toNat : Int) = w := by omega
    have pivot : (h : Int)*(w.toNat : Int) = value g ρ := by rw [wc,← hw]
    exact ⟨w.toNat,pivot,(substitute_correct p h w.toNat g ρ hh pivot).mp ok⟩
  · rintro ⟨x,pivot,ok⟩
    refine ⟨?_,⟨(x : Int),pivot.symm⟩,(substitute_correct p h x g ρ hh pivot).mpr ok⟩
    rw [← pivot]
    exact not_lt.mpr (mul_nonneg pos.le (by positivity))

/-- A single elimination bound applies to every projected row, independently
of how many times it occurs in the matrix. -/
theorem project_fits {n : Nat} (H h : Nat) (g : Row n) (f : Row (n+1))
    (den : h ≤ H) (hf : Fits (H : Int) f) (hg : Fits (H : Int) g) :
    Fits ((2*H^2 : Nat) : Int) (project h g f) := by
  have tailFit : Fits (H : Int) (dropHead f) := fun i => hf (i.map Fin.succ)
  intro i
  have bound := mix_fits (h : Int) (f (some 0)) _ _ _ _ tailFit hg i
  have dh : (h : Int) ≤ (H : Int) := by exact_mod_cast den
  have nonneg : (0 : Int) ≤ H := by positivity
  have t1 := mul_le_mul_of_nonneg_right dh nonneg
  have t2 := mul_le_mul_of_nonneg_right (hf (some 0)) nonneg
  rw [abs_of_nonneg (show (0 : Int) ≤ h by positivity)] at bound
  change |mix (h : Int) (f (some 0)) (dropHead f) g i| ≤ _
  calc
    _ ≤ _ := bound
    _ ≤ (H : Int)*(H : Int) + (H : Int)*(H : Int) := add_le_add t1 t2
    _ = ((2*H^2 : Nat) : Int) := by push_cast; ring

theorem modulus_dvd {D k h H : Nat} (modulus : k ∣ D) (hh : 0 < h) (den : h ≤ H) :
    h*k ∣ H.factorial*D :=
  by
    obtain ⟨a,ha⟩ := Nat.dvd_factorial hh den
    obtain ⟨b,hb⟩ := modulus
    refine ⟨a*b,?_⟩
    rw [ha,hb]
    ring

/-- The budget D is a common multiple of all moduli in a matrix. -/
def Test.covered (D : Nat) : Test → Prop
  | .divides k => k ∣ D
  | .eqZero | .negative => True

def Matrix.bounded {n : Nat} (H D : Nat) : Matrix n → Prop
  | .atom t f => Fits (H : Int) f ∧ t.covered D
  | .neg p => p.bounded H D
  | .conj p q => p.bounded H D ∧ q.bounded H D

theorem substitute_bounded {n H D h : Nat} (p : Matrix (n+1)) (g : Row n)
    (hh : 0 < h) (den : h ≤ H) (hg : Fits (H : Int) g) :
    p.bounded H D → (substitute h g p).bounded (2*H^2) (H.factorial*D) := by
  induction p with
  | atom t f =>
    rintro ⟨hf,ht⟩
    refine ⟨project_fits H h g f den hf hg,?_⟩
    cases t with
    | eqZero | negative => trivial
    | divides k => exact modulus_dvd ht hh den
  | neg p ih => exact ih
  | conj p q ih jh => rintro ⟨hp,hq⟩; exact ⟨ih hp,jh hq⟩

theorem guarded_bounded {n H D h : Nat} (p : Matrix (n+1)) (g : Row n)
    (hh : 0 < h) (den : h ≤ H) (hg : Fits (H : Int) g) (hp : p.bounded H D) :
    (guarded h g p).bounded (2*H^2) (H.factorial*D) := by
  have hH : 1 ≤ H := le_trans (show 1 ≤ h from hh) den
  have sz : H ≤ 2*H^2 := by
    have hs := Nat.mul_le_mul_left H hH
    simp only [Nat.mul_one] at hs
    rw [pow_two]
    omega
  have guardFit : Fits ((2*H^2 : Nat) : Int) g := by
    intro i
    exact (hg i).trans (by exact_mod_cast sz)
  have hd : h*1 ∣ H.factorial*D := modulus_dvd (one_dvd D) hh den
  exact ⟨⟨guardFit,True.intro⟩,⟨guardFit,by simpa only [Test.covered, Nat.mul_one] using hd⟩,
    substitute_bounded p g hh den hg hp⟩

/-- An instance stated in the original equality-only language. -/
theorem original_pivot {n : Nat} (h : Nat) (hh : 0 < h) (t : Term n)
    (s u : Term (n+1)) (ρ : Env n) :
    Original.eval (.ex (.conj (.eq (Term.scale h (.var 0)) (Original.liftTerm t))
      (.eq s u))) ρ ↔
      (guarded h (termRow t) (.atom .eqZero (equalityRow s u))).holds ρ := by
  rw [guarded_correct _ _ _ _ hh]
  apply exists_congr
  intro x
  change (Term.scale h (.var 0)).eval (push x ρ) = (Original.liftTerm t).eval (push x ρ) ∧
    Original.eval (.eq s u) (push x ρ) ↔
    (h : Int)*(x : Int) = value (termRow t) ρ ∧ value (equalityRow s u) (push x ρ) = 0
  rw [Term.eval_scale,Original.liftTerm_correct,termRow_correct,equalityRow_correct]
  have equiv : h*x = t.eval ρ ↔ (h : Int)*(x : Int) = (t.eval ρ : Int) := by
    constructor <;> intro eqn <;> exact_mod_cast eqn
  exact and_congr equiv Iff.rfl

def heightAfter (L : Nat) : Nat → Nat
  | 0 => L
  | d+1 => 2*(heightAfter L d)^2

theorem height_closed (L d : Nat) : 2 * heightAfter L d = (2*L)^(2^d) := by
  induction d with
  | zero => simp [heightAfter]
  | succ d ih =>
    calc
      2 * heightAfter L (d+1) = (2*heightAfter L d)^2 := by rw [heightAfter]; ring
      _ = ((2*L)^(2^d))^2 := by rw [ih]
      _ = (2*L)^(2^(d+1)) := by rw [← pow_mul,pow_succ 2 d]

end YuTong.Presburger.Complexity.WitnessProjection
