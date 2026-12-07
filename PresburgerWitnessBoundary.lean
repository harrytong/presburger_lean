module

public import PresburgerWitnessProjection

/-! One unrestricted projection on signed affine matrices. Subtracting a
common period from a least witness either leaves the natural domain or changes
a comparison. Its row then supplies an equality pivot with a bounded offset. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.WitnessProjection.Boundary

def period {n : Nat} : Matrix n → Nat
  | .atom (.divides (k+1)) _ => k+1
  | .atom _ _ => 1
  | .neg p => period p
  | .conj p q => Nat.lcm (period p) (period q)

theorem period_pos {n : Nat} (p : Matrix n) : 0 < period p := by
  induction p with
  | atom t f =>
    cases t with
    | eqZero | negative => exact Nat.zero_lt_one
    | divides k => cases k <;> exact Nat.zero_lt_succ _
  | neg _ ih => exact ih
  | conj _ _ ih jh => exact Nat.lcm_pos ih jh

def comparisons {n : Nat} : Matrix n → List (Row n)
  | .atom (.divides (_+1)) _ => []
  | .atom _ f => [f]
  | .neg p => comparisons p
  | .conj p q => comparisons p ++ comparisons q

def denominator {n : Nat} (f : Row (n+1)) := (abs (f (some 0))).toNat

theorem denominator_cast {n : Nat} (f : Row (n+1)) :
    (denominator f : Int) = abs (f (some 0)) := by
  unfold denominator
  have h := abs_nonneg (f (some 0))
  omega

def Hit {n : Nat} (D x : Nat) (f : Row (n+1)) (ρ : Env n) : Prop :=
  f (some 0) ≠ 0 ∧ abs (value f (push x ρ)) ≤ abs (f (some 0)) * (D : Int)

theorem row_step {n : Nat} (f : Row (n+1)) (ρ : Env n) (y D : Nat) :
    value f (push (y+D) ρ) = value f (push y ρ) + f (some 0)*(D : Int) := by
  rw [value_split,value_split]
  push_cast
  ring

theorem sign_stable (z δ : Int) (outside : abs δ < abs (z+δ)) :
    ((z+δ = 0) ↔ z = 0) ∧ ((z+δ < 0) ↔ z < 0) := by
  have lo := neg_abs_le δ
  have hi := le_abs_self δ
  by_cases h : 0 ≤ z+δ
  · rw [abs_of_nonneg h] at outside
    have nonneg := abs_nonneg δ
    constructor <;> omega
  · rw [abs_of_neg (by omega : z+δ < 0)] at outside
    have nonneg := abs_nonneg δ
    constructor <;> omega

theorem comparison_stable {n : Nat} (f : Row (n+1)) (ρ : Env n) (y D : Nat)
    (miss : ¬ Hit D (y+D) f ρ) :
    (value f (push (y+D) ρ) = 0 ↔ value f (push y ρ) = 0) ∧
    (value f (push (y+D) ρ) < 0 ↔ value f (push y ρ) < 0) := by
  by_cases flat : f (some 0) = 0
  · rw [row_step f ρ y D,flat,zero_mul,add_zero]
    exact ⟨Iff.rfl,Iff.rfl⟩
  · have outside : abs (f (some 0)) * (D : Int) < abs (value f (push (y+D) ρ)) :=
      lt_of_not_ge (fun near => miss ⟨flat,near⟩)
    rw [row_step f ρ y D] at outside ⊢
    apply sign_stable
    simpa only [abs_mul,abs_of_nonneg (show (0 : Int) ≤ D by positivity)] using outside

theorem residue_stable {n : Nat} (f : Row (n+1)) (ρ : Env n) (y D k : Nat) (hd : k ∣ D) :
    ((k : Int) ∣ value f (push (y+D) ρ)) ↔ ((k : Int) ∣ value f (push y ρ)) := by
  obtain ⟨m,hm⟩ := hd
  have shift : (k : Int) ∣ f (some 0)*(D : Int) := by
    refine ⟨f (some 0)*(m : Int),?_⟩
    rw [hm,Nat.cast_mul]
    ring
  rw [row_step f ρ y D]
  constructor
  · intro hit
    have sub := dvd_sub hit shift
    simpa using sub
  · intro hit
    exact dvd_add hit shift

theorem matrix_stable {n : Nat} (p : Matrix (n+1)) (ρ : Env n) (y D : Nat) :
    period p ∣ D → (∀ f ∈ comparisons p, ¬ Hit D (y+D) f ρ) →
    (p.holds (push (y+D) ρ) ↔ p.holds (push y ρ)) := by
  induction p with
  | atom t f =>
    intro divides misses
    cases t with
    | eqZero => exact (comparison_stable f ρ y D (misses f (by simp [comparisons]))).1
    | negative => exact (comparison_stable f ρ y D (misses f (by simp [comparisons]))).2
    | divides k =>
      cases k with
      | zero =>
        have he := (comparison_stable f ρ y D (misses f (by simp [comparisons]))).1
        simpa only [Matrix.holds,Test.holds,Nat.cast_zero,zero_dvd_iff] using he
      | succ k => exact residue_stable f ρ y D (k+1) divides
  | neg p ih => intro h miss; exact not_congr (ih h miss)
  | conj p q ip iq =>
    intro h miss
    change Nat.lcm (period p) (period q) ∣ D at h
    change ∀ f ∈ comparisons p ++ comparisons q, ¬ Hit D (y+D) f ρ at miss
    exact and_congr (ip (dvd_trans (Nat.dvd_lcm_left _ _) h)
      (fun f hf => miss f (List.mem_append.mpr (Or.inl hf))))
      (iq (dvd_trans (Nat.dvd_lcm_right _ _) h)
      (fun f hf => miss f (List.mem_append.mpr (Or.inr hf))))

theorem least_boundary {n : Nat} (p : Matrix (n+1)) (ρ : Env n) (D : Nat)
    (positive : 0 < D) (covers : period p ∣ D) (yes : ∃ x, p.holds (push x ρ)) :
    ∃ x, p.holds (push x ρ) ∧ (x < D ∨ ∃ f ∈ comparisons p, Hit D x f ρ) := by
  classical
  let x := Nat.find yes
  have hx : p.holds (push x ρ) := Nat.find_spec yes
  refine ⟨x,hx,?_⟩
  by_cases small : x < D
  · exact Or.inl small
  · right
    by_contra absent
    let y := x-D
    have back : y+D = x := Nat.sub_add_cancel (Nat.le_of_not_gt small)
    have before : y < x := by dsimp [y]; omega
    have stable := matrix_stable p ρ y D covers (by
      intro f member hit
      rw [back] at hit
      exact absent ⟨f,member,hit⟩)
    rw [back] at stable
    exact (Nat.find_min yes before) (stable.mp hx)

/-- Signed offsets include both endpoints and zero. -/
def offsets (B : Nat) : List Int :=
  (List.range (B+1)).flatMap (fun (j : Nat) => [(j : Int), -(j : Int)])

theorem mem_offsets (e : Int) (B : Nat) : e ∈ offsets B ↔ abs e ≤ (B : Int) := by
  simp only [offsets,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
  change (∃ j : Nat, j < B+1 ∧ (e = (j : Int) ∨ e = -(j : Int))) ↔ abs e ≤ (B : Int)
  constructor
  · rintro ⟨j,hj,which⟩
    have pos : (0 : Int) ≤ (j : Int) := by positivity
    have fit : (j : Int) ≤ (B : Int) := by omega
    rcases which with he | he
    · rw [he,abs_of_nonneg pos]
      exact fit
    · rw [he,abs_neg,abs_of_nonneg pos]
      exact fit
  · intro he
    by_cases pos : 0 ≤ e
    · rw [abs_of_nonneg pos] at he
      have castBack : (e.toNat : Int) = e := by omega
      have inRange : e.toNat < B+1 := by omega
      exact ⟨e.toNat,inRange,Or.inl castBack.symm⟩
    · rw [abs_of_neg (by omega : e < 0)] at he
      have castBack : ((-e).toNat : Int) = -e := by omega
      have inRange : (-e).toNat < B+1 := by omega
      exact ⟨(-e).toNat,inRange,Or.inr (by rw [castBack,neg_neg])⟩

def orientation {n : Nat} (f : Row (n+1)) : Int := if 0 < f (some 0) then -1 else 1

def numerator {n : Nat} (f : Row (n+1)) (e : Int) : Row n :=
  mix (orientation f) e (dropHead f) (unitRow none)

theorem hit_pivot {n : Nat} (f : Row (n+1)) (ρ : Env n) (x D : Nat) (hit : Hit D x f ρ) :
    0 < denominator f ∧ ∃ e ∈ offsets (denominator f * D),
      (denominator f : Int)*(x : Int) = value (numerator f e) ρ := by
  obtain ⟨nz,near⟩ := hit
  have mag := denominator_cast f
  have positive := abs_pos.mpr nz
  refine ⟨by omega,?_⟩
  have fit : abs (value f (push x ρ)) ≤ ((denominator f * D : Nat) : Int) := by
    simpa only [Nat.cast_mul,mag] using near
  by_cases up : 0 < f (some 0)
  · refine ⟨value f (push x ρ),(mem_offsets _ _).mpr fit,?_⟩
    rw [numerator,value_mix,value_one,orientation,ite_eq_left up,value_split,mag,abs_of_pos up]
    ring
  · refine ⟨-value f (push x ρ),(mem_offsets _ _).mpr (by simpa only [abs_neg] using fit),?_⟩
    rw [numerator,value_mix,value_one,orientation,ite_eq_right up,value_split,mag,abs_of_nonpos (by omega : f (some 0) ≤ 0)]
    ring

def alternatives {n : Nat} : List (Matrix n) → Matrix n
  | [] => .atom .negative (fun _ => 0)
  | p :: ps => .neg (.conj (.neg p) (.neg (alternatives ps)))

theorem alternatives_correct {n : Nat} (ps : List (Matrix n)) (ρ : Env n) :
    (alternatives ps).holds ρ ↔ ∃ p ∈ ps, p.holds ρ := by
  classical
  induction ps with
  | nil => simp [alternatives,Matrix.holds,Test.holds,value]
  | cons p ps ih =>
    simp only [alternatives,Matrix.holds,List.mem_cons]
    rw [show (¬ (¬ p.holds ρ ∧ ¬ (alternatives ps).holds ρ)) ↔
      (p.holds ρ ∨ (alternatives ps).holds ρ) by tauto,ih]
    constructor
    · rintro (hp | ⟨q,hq,h⟩)
      · exact ⟨p,Or.inl rfl,hp⟩
      · exact ⟨q,Or.inr hq,h⟩
    · rintro ⟨q,rfl | hq,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q,hq,h⟩

def constantRow {n : Nat} (c : Nat) : Row n := mix (c : Int) 0 (unitRow none) (unitRow none)

theorem constant_value {n : Nat} (c : Nat) (ρ : Env n) : value (constantRow c) ρ = (c : Int) := by
  simp [constantRow,value_mix,value_one]

def rowChoices {n : Nat} (p : Matrix (n+1)) (D : Nat) (f : Row (n+1)) : List (Matrix n) :=
  if denominator f = 0 then [] else
    (offsets (denominator f * D)).map (fun e => guarded (denominator f) (numerator f e) p)

def eliminateAt {n : Nat} (D : Nat) (p : Matrix (n+1)) : Matrix n :=
  alternatives (((List.range D).map (fun j => guarded 1 (constantRow j) p)) ++
    (comparisons p).flatMap (rowChoices p D))

theorem eliminateAt_correct {n : Nat} (p : Matrix (n+1)) (D : Nat) (ρ : Env n)
    (hd : 0 < D) (covers : period p ∣ D) :
    (eliminateAt D p).holds ρ ↔ ∃ x, p.holds (push x ρ) := by
  rw [eliminateAt,alternatives_correct]
  constructor
  · rintro ⟨q,hq,ok⟩
    rcases List.mem_append.mp hq with base | via
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp base
      obtain ⟨x,_,hx⟩ := (guarded_correct p 1 (constantRow j) ρ (by decide)).mp ok
      exact ⟨x,hx⟩
    · obtain ⟨f,_,choice⟩ := List.mem_flatMap.mp via
      unfold rowChoices at choice
      split at choice
      · simp at choice
      · rename_i nonzero
        obtain ⟨e,_,rfl⟩ := List.mem_map.mp choice
        obtain ⟨x,_,hx⟩ := (guarded_correct p (denominator f) (numerator f e) ρ (by omega)).mp ok
        exact ⟨x,hx⟩
  · intro yes
    obtain ⟨x,hx,small | ⟨f,hf,hit⟩⟩ := least_boundary p ρ D hd covers yes
    · refine ⟨guarded 1 (constantRow x) p,List.mem_append.mpr (Or.inl ?_),?_⟩
      · exact List.mem_map.mpr ⟨x,List.mem_range.mpr small,rfl⟩
      · exact (guarded_correct _ _ _ _ (by decide : 0 < (1 : Nat))).mpr
          ⟨x,by simp [constant_value],hx⟩
    · obtain ⟨positive,e,mem,eqn⟩ := hit_pivot f ρ x D hit
      refine ⟨guarded (denominator f) (numerator f e) p,List.mem_append.mpr (Or.inr ?_),?_⟩
      · apply List.mem_flatMap.mpr
        refine ⟨f,hf,?_⟩
        simp only [rowChoices,ite_eq_right (Nat.ne_of_gt positive)]
        exact List.mem_map.mpr ⟨e,mem,rfl⟩
      · exact (guarded_correct _ _ _ _ positive).mpr ⟨x,eqn,hx⟩

def eliminate {n : Nat} (p : Matrix (n+1)) : Matrix n := eliminateAt (period p) p

theorem eliminate_correct {n : Nat} (p : Matrix (n+1)) (ρ : Env n) :
    (eliminate p).holds ρ ↔ ∃ x, p.holds (push x ρ) :=
  eliminateAt_correct p _ ρ (period_pos p) (dvd_refl _)

theorem universal_correct {n : Nat} (p : Matrix (n+1)) (ρ : Env n) :
    (Matrix.neg (eliminate (.neg p))).holds ρ ↔ ∀ x, p.holds (push x ρ) := by
  classical
  change (¬ (eliminate (.neg p)).holds ρ) ↔ _
  rw [eliminate_correct]
  change (¬ ∃ x : Nat, ¬ p.holds (push x ρ)) ↔ _
  simp

theorem numerator_variable {n : Nat} (f : Row (n+1)) (e : Int) (i : Fin n) :
    abs (numerator f e (some i)) = abs (f (some i.succ)) := by
  by_cases pos : 0 < f (some 0) <;>
    simp [numerator,mix,unitRow,dropHead,orientation,pos]

theorem numerator_constant {n : Nat} (f : Row (n+1)) (D : Nat) (e : Int)
    (he : e ∈ offsets (denominator f * D)) :
    abs (numerator f e none) ≤ abs (f none) + abs (f (some 0))*(D : Int) := by
  have bound := (mem_offsets e _).mp he
  rw [Nat.cast_mul,denominator_cast] at bound
  have sign : abs (orientation f) = 1 := by
    by_cases pos : 0 < f (some 0) <;> simp [orientation,pos]
  change abs (orientation f * f none + e * 1) ≤ _
  rw [mul_one]
  calc
    _ ≤ abs (orientation f * f none) + abs e := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul,sign,one_mul]; exact add_le_add (le_refl _) bound

/-- The residue offset contributes only to the constant. -/
theorem projected_variable_bound {n : Nat} (f t : Row (n+1)) (e : Int) (i : Fin n)
    (H : Int) (hf : ∀ j, abs (f (some j)) ≤ H) (ht : ∀ j, abs (t (some j)) ≤ H) :
    abs (project (denominator f) (numerator f e) t (some i)) ≤ 2*H^2 := by
  change abs ((denominator f : Int)*t (some i.succ) +
    t (some 0)*numerator f e (some i)) ≤ _
  have nonneg := (abs_nonneg (f (some 0))).trans (hf 0)
  calc
    _ ≤ abs ((denominator f : Int)*t (some i.succ)) +
        abs (t (some 0)*numerator f e (some i)) := abs_add_le _ _
    _ = abs (f (some 0))*abs (t (some i.succ)) +
        abs (t (some 0))*abs (f (some i.succ)) := by
      simp only [abs_mul,denominator_cast,abs_abs,numerator_variable]
    _ ≤ H*H+H*H := add_le_add
      (mul_le_mul (hf 0) (ht i.succ) (abs_nonneg _) nonneg)
      (mul_le_mul (ht 0) (hf i.succ) (abs_nonneg _) nonneg)
    _ = 2*H^2 := by ring

theorem projected_constant_bound {n : Nat} (f t : Row (n+1)) (e : Int) (D : Nat)
    (he : e ∈ offsets (denominator f * D)) (H C : Int)
    (hf : abs (f (some 0)) ≤ H) (ht : abs (t (some 0)) ≤ H)
    (fc : abs (f none) ≤ C) (tc : abs (t none) ≤ C) :
    abs (project (denominator f) (numerator f e) t none) ≤ H*C + H*(C+H*(D : Int)) := by
  have hH := (abs_nonneg _).trans hf
  have lim := (numerator_constant f D e he).trans
    (add_le_add fc (mul_le_mul_of_nonneg_right hf (show (0 : Int) ≤ D by positivity)))
  change abs ((denominator f : Int)*t none + t (some 0)*numerator f e none) ≤ _
  calc
    _ ≤ abs ((denominator f : Int)*t none) + abs (t (some 0)*numerator f e none) := abs_add_le _ _
    _ = abs (f (some 0))*abs (t none) + abs (t (some 0))*abs (numerator f e none) := by
      simp only [abs_mul,denominator_cast,abs_abs]
    _ ≤ _ := add_le_add (mul_le_mul hf tc (abs_nonneg _) hH)
      (mul_le_mul ht lim (abs_nonneg _) hH)

end YuTong.Presburger.Complexity.WitnessProjection.Boundary
