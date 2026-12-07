module

public import PresburgerWitnessBoundary

/-! A coefficient bound, a constant bound, and a common multiple of all
positive moduli for every intermediate signed matrix of the boundary route. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.WitnessProjection.Boundary.Growth

structure Budget where
  coeff : Nat
  offset : Nat
  modulus : Nat
  deriving Repr, DecidableEq

def advance (b : Budget) : Budget :=
  ⟨2*b.coeff^2, b.coeff*b.offset + b.coeff*(b.offset+b.coeff*b.modulus),
    b.coeff.factorial*b.modulus⟩

def Valid (b : Budget) : Prop := 0 < b.coeff ∧ 0 < b.modulus

def RowFits {n : Nat} (b : Budget) (f : Row n) : Prop :=
  (∀ i : Fin n, abs (f (some i)) ≤ (b.coeff : Int)) ∧ abs (f none) ≤ (b.offset : Int)

def modSize : Test → Nat
  | .divides (k+1) => k+1
  | _ => 1

def Within {n : Nat} (b : Budget) : Matrix n → Prop
  | .atom t f => RowFits b f ∧ modSize t ∣ b.modulus
  | .neg p => Within b p
  | .conj p q => Within b p ∧ Within b q

theorem advance_valid (b : Budget) (v : Valid b) : Valid (advance b) := by
  obtain ⟨h,d⟩ := v
  change 0 < 2*b.coeff^2 ∧ 0 < b.coeff.factorial*b.modulus
  exact ⟨by positivity,Nat.mul_pos (Nat.factorial_pos _) d⟩

theorem advance_room (b : Budget) (v : Valid b) :
    b.coeff ≤ (advance b).coeff ∧ b.offset+b.coeff*b.modulus ≤ (advance b).offset ∧
    b.modulus ≤ b.coeff*b.modulus := by
  have h : 1 ≤ b.coeff := v.1
  have sq := Nat.mul_le_mul_left b.coeff h
  have off := Nat.mul_le_mul_right (b.offset+b.coeff*b.modulus) h
  have gap := Nat.mul_le_mul_right b.modulus h
  simp only [Nat.mul_one] at sq
  simp only [Nat.one_mul] at off gap
  change b.coeff ≤ 2*b.coeff^2 ∧ b.offset+b.coeff*b.modulus ≤
    b.coeff*b.offset+b.coeff*(b.offset+b.coeff*b.modulus) ∧ _
  rw [pow_two]
  omega

theorem period_fits {n : Nat} (b : Budget) (p : Matrix n) :
    Within b p → period p ∣ b.modulus := by
  induction p with
  | atom t f =>
    intro h
    cases t with
    | eqZero | negative => exact one_dvd _
    | divides k => cases k <;> exact h.2
  | neg p ih => exact ih
  | conj p q ip iq => intro h; exact Nat.lcm_dvd (ip h.1) (iq h.2)

theorem comparison_fits {n : Nat} (b : Budget) (p : Matrix n) (f : Row n) :
    Within b p → f ∈ comparisons p → RowFits b f := by
  induction p with
  | atom t g =>
    intro h mem
    cases t with
    | eqZero | negative =>
      have eqn : f = g := by simpa [comparisons] using mem
      exact eqn.symm ▸ h.1
    | divides k =>
      cases k with
      | zero =>
        have eqn : f = g := by simpa [comparisons] using mem
        exact eqn.symm ▸ h.1
      | succ k => simp [comparisons] at mem
  | neg p ih => exact ih
  | conj p q ip iq =>
    intro h mem
    rcases List.mem_append.mp mem with hm | hm
    · exact ip h.1 hm
    · exact iq h.2 hm

theorem modSize_pos_eq (h : Nat) (hh : 0 < h) : modSize (.divides h) = h := by
  cases h with
  | zero => omega
  | succ h => rfl

theorem scale_mod (b : Budget) (t : Test) (h : Nat) (hh : 0 < h) (den : h ≤ b.coeff)
    (old : modSize t ∣ b.modulus) : modSize (t.scale h) ∣ (advance b).modulus := by
  cases t with
  | eqZero | negative => exact one_dvd _
  | divides k =>
    cases k with
    | zero => simp [Test.scale,modSize]
    | succ k =>
      change modSize (.divides (h*(k+1))) ∣ _
      rw [modSize_pos_eq _ (Nat.mul_pos hh (Nat.zero_lt_succ k))]
      exact modulus_dvd (D := b.modulus) (k := k+1) old hh den

theorem guarded_fits {n : Nat} (b : Budget) (p : Matrix (n+1)) (g : Row n) (h : Nat)
    (hh : 0 < h) (den : h ≤ b.coeff) (guardFit : RowFits (advance b) g)
    (rows : ∀ t : Row (n+1), RowFits b t → RowFits (advance b) (project h g t))
    (hp : Within b p) : Within (advance b) (guarded h g p) := by
  have sub (q : Matrix (n+1)) : Within b q → Within (advance b) (substitute h g q) := by
    induction q with
    | atom t f => intro hf; exact ⟨rows f hf.1,scale_mod b t h hh den hf.2⟩
    | neg q ih => exact ih
    | conj q s iq is' => intro hs; exact ⟨iq hs.1,is' hs.2⟩
  have hd : modSize (.divides h) ∣ (advance b).modulus := by
    rw [modSize_pos_eq _ hh]
    simpa only [advance,Nat.mul_one] using
      (modulus_dvd (D := b.modulus) (k := 1) (one_dvd _) hh den)
  exact ⟨⟨guardFit,one_dvd _⟩,⟨guardFit,hd⟩,sub p hp⟩

theorem boundary_branch {n : Nat} (b : Budget) (p : Matrix (n+1)) (f : Row (n+1))
    (d : Nat) (e : Int) (v : Valid b) (dd : d ≤ b.modulus) (hp : Within b p)
    (hf : RowFits b f) (pos : 0 < denominator f) (he : e ∈ offsets (denominator f*d)) :
    Within (advance b) (guarded (denominator f) (numerator f e) p) := by
  have denZ : (denominator f : Int) ≤ (b.coeff : Int) := by rw [denominator_cast]; exact hf.1 0
  have den : denominator f ≤ b.coeff := by exact_mod_cast denZ
  obtain ⟨growth,cRoom,_⟩ := advance_room b v
  have gh : (b.coeff : Int) ≤ ((advance b).coeff : Int) := by exact_mod_cast growth
  have gc : (b.offset : Int) + b.coeff*(b.modulus : Int) ≤ ((advance b).offset : Int) := by
    exact_mod_cast cRoom
  have dz : (d : Int) ≤ (b.modulus : Int) := by exact_mod_cast dd
  have hd : abs (f (some 0))*(d : Int) ≤ (b.coeff : Int)*(b.modulus : Int) :=
    mul_le_mul (hf.1 0) dz (by positivity) (by positivity)
  refine guarded_fits b p _ _ pos den ?_ ?_ hp
  · constructor
    · intro i
      rw [numerator_variable]
      exact (hf.1 i.succ).trans gh
    · exact (numerator_constant f d e he).trans ((add_le_add hf.2 hd).trans gc)
  · intro t ht
    constructor
    · intro i
      have h := projected_variable_bound f t e i (b.coeff : Int) hf.1 ht.1
      simpa only [advance,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h
    · have h := projected_constant_bound f t e d he (b.coeff : Int) (b.offset : Int)
          (hf.1 0) (ht.1 0) hf.2 ht.2
      have liftD := mul_le_mul_of_nonneg_left dz (show (0 : Int) ≤ b.coeff by positivity)
      have liftC := mul_le_mul_of_nonneg_left (add_le_add (le_refl (b.offset : Int)) liftD)
        (show (0 : Int) ≤ b.coeff by positivity)
      apply h.trans
      change _ ≤ ((b.coeff*b.offset+b.coeff*(b.offset+b.coeff*b.modulus) : Nat) : Int)
      push_cast
      exact add_le_add (le_refl _) liftC

theorem small_branch {n : Nat} (b : Budget) (p : Matrix (n+1)) (j : Nat)
    (v : Valid b) (hj : j ≤ b.modulus) (hp : Within b p) :
    Within (advance b) (guarded 1 (constantRow j) p) := by
  obtain ⟨growth,room,gap⟩ := advance_room b v
  have cut : j ≤ (advance b).offset := by omega
  have cj : (j : Int) ≤ ((advance b).offset : Int) := by exact_mod_cast cut
  have gh : (b.coeff : Int) ≤ ((advance b).coeff : Int) := by exact_mod_cast growth
  have gc : (b.offset : Int) + b.coeff*(b.modulus : Int) ≤ ((advance b).offset : Int) := by
    exact_mod_cast room
  have dj : (j : Int) ≤ (b.modulus : Int) := by exact_mod_cast hj
  have eqvar (i : Fin n) : constantRow j (some i) = 0 := by simp [constantRow,mix,unitRow]
  have eqc : constantRow j (none : Option (Fin n)) = (j : Int) := by simp [constantRow,mix,unitRow]
  refine guarded_fits b p _ _ (by decide : 0 < (1 : Nat)) v.1 ?_ ?_ hp
  · constructor
    · intro i
      rw [eqvar,abs_zero]
      positivity
    · simpa only [eqc,abs_of_nonneg (show (0 : Int) ≤ j by positivity)] using cj
  · intro t ht
    constructor
    · intro i
      change abs ((1 : Int)*t (some i.succ) + t (some 0)*constantRow j (some i)) ≤ _
      simpa only [eqvar,mul_zero,one_mul,add_zero] using (ht.1 i.succ).trans gh
    · change abs ((1 : Int)*t none + t (some 0)*constantRow j (none : Option (Fin n))) ≤ _
      rw [eqc,one_mul]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg (show (0 : Int) ≤ j by positivity)]
      exact (add_le_add ht.2 (mul_le_mul (ht.1 0) dj (by positivity)
        (show (0 : Int) ≤ b.coeff by positivity))).trans gc

theorem alternatives_fit {n : Nat} (b : Budget) (xs : List (Matrix n)) :
    (∀ q ∈ xs, Within b q) → Within b (alternatives xs) := by
  induction xs with
  | nil =>
    intro _
    refine ⟨⟨?_,?_⟩,one_dvd _⟩
    · intro i; change abs (0 : Int) ≤ (b.coeff : Int); simp
    · change abs (0 : Int) ≤ (b.offset : Int); simp
  | cons q qs ih =>
    intro ok
    exact ⟨ok q (by simp),ih (fun t ht => ok t (List.mem_cons_of_mem q ht))⟩

theorem eliminate_fits {n : Nat} (b : Budget) (p : Matrix (n+1))
    (v : Valid b) (hp : Within b p) : Within (advance b) (eliminate p) := by
  let d := period p
  have dd : d ≤ b.modulus := Nat.le_of_dvd v.2 (period_fits b p hp)
  unfold eliminate eliminateAt
  apply alternatives_fit
  intro q member
  rcases List.mem_append.mp member with small | boundary
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp small
    exact small_branch b p j v ((Nat.le_of_lt (List.mem_range.mp hj)).trans dd) hp
  · obtain ⟨f,mem,branch⟩ := List.mem_flatMap.mp boundary
    unfold rowChoices at branch
    split at branch
    · simp at branch
    · rename_i hn
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp branch
      exact boundary_branch b p f d e v dd hp (comparison_fits b p f hp mem) (by omega) he

def after (b : Budget) : Nat → Budget
  | 0 => b
  | t+1 => advance (after b t)

theorem after_valid (b : Budget) (v : Valid b) (t : Nat) : Valid (after b t) := by
  induction t with
  | zero => exact v
  | succ t ih => exact advance_valid _ ih

theorem after_height (b : Budget) (t : Nat) :
    2*(after b t).coeff = (2*b.coeff)^(2^t) := by
  have same : (after b t).coeff = heightAfter b.coeff t := by
    induction t with
    | zero => rfl
    | succ t ih => simp only [after,advance,heightAfter,ih]
  rw [same]
  exact height_closed _ _

def seed (L : Nat) : Budget := ⟨L+1,L,1⟩

theorem seed_valid (L : Nat) : Valid (seed L) :=
  ⟨Nat.zero_lt_succ _,Nat.zero_lt_one⟩

theorem seed_room (L d : Nat) :
    L ≤ (after (seed L) d).coeff ∧ L ≤ (after (seed L) d).offset := by
  induction d with
  | zero => exact ⟨Nat.le_succ _,Nat.le_refl _⟩
  | succ d ih =>
    have room := advance_room _ (after_valid (seed L) (seed_valid L) d)
    change L ≤ (advance (after (seed L) d)).coeff ∧ L ≤ (advance (after (seed L) d)).offset
    exact ⟨ih.1.trans room.1,ih.2.trans ((Nat.le_add_right _ _).trans room.2.1)⟩

def impliesM {n : Nat} (p q : Matrix n) : Matrix n := .neg (.conj p (.neg q))

def matrixOf : {n : Nat} → Original.Syntax n → Matrix n
  | _, .eq s t => .atom .eqZero (equalityRow s t)
  | _, .neg p => .neg (matrixOf p)
  | _, .conj p q => .conj (matrixOf p) (matrixOf q)
  | _, .disj p q => impliesM (.neg (matrixOf p)) (matrixOf q)
  | _, .imp p q => impliesM (matrixOf p) (matrixOf q)
  | _, .iff p q => .conj (impliesM (matrixOf p) (matrixOf q)) (impliesM (matrixOf q) (matrixOf p))
  | _, .ex p => eliminate (matrixOf p)
  | _, .all p => .neg (eliminate (.neg (matrixOf p)))

theorem matrixOf_correct {n : Nat} (A : Original.Syntax n) :
    ∀ ρ : Env n, (matrixOf A).holds ρ ↔ Original.eval A ρ := by
  classical
  induction A with
  | eq s t => exact equalityRow_correct s t
  | neg p ih => intro ρ; exact not_congr (ih ρ)
  | conj p q ip iq => intro ρ; exact and_congr (ip ρ) (iq ρ)
  | disj p q ip iq | imp p q ip iq | iff p q ip iq =>
    intro ρ
    simp only [matrixOf,impliesM,Matrix.holds,Original.eval,ip ρ,iq ρ]
    tauto
  | ex p ih =>
    intro ρ
    exact (eliminate_correct (matrixOf p) ρ).trans (exists_congr (fun x => ih (push x ρ)))
  | all p ih =>
    intro ρ
    exact (universal_correct (matrixOf p) ρ).trans (forall_congr' (fun x => ih (push x ρ)))

/-- The same starting budget works for every subformula of the input.
Boolean branches share a depth budget; a binder advances it once. -/
theorem matrixOf_fits {n : Nat} (A : Original.Syntax n) (L : Nat) :
    ∀ d, (Encoding.encodeFormula A).length ≤ L → WitnessSearch.depth A ≤ d →
      Within (after (seed L) d) (matrixOf A) := by
  induction A with
  | eq s t =>
    intro d len _
    have row := equalityRow_length s t
    obtain ⟨h,c⟩ := seed_room L d
    have coeff : ((Encoding.encodeFormula (.eq s t)).length : Int) ≤
        ((after (seed L) d).coeff : Int) := by exact_mod_cast len.trans h
    have offset : ((Encoding.encodeFormula (.eq s t)).length : Int) ≤
        ((after (seed L) d).offset : Int) := by exact_mod_cast len.trans c
    exact ⟨⟨fun i => (row (some i)).trans coeff,(row none).trans offset⟩,one_dvd _⟩
  | neg p ih =>
    intro d len dep
    simp only [Encoding.encodeFormula,List.length_cons] at len
    exact ih d (by omega) dep
  | conj p q ip iq | disj p q ip iq | imp p q ip iq | iff p q ip iq =>
    intro d len dep
    simp only [Encoding.encodeFormula,List.length_cons,List.length_append] at len
    change max (WitnessSearch.depth p) (WitnessSearch.depth q) ≤ d at dep
    have hp := ip d (by omega) ((Nat.le_max_left _ _).trans dep)
    have hq := iq d (by omega) ((Nat.le_max_right _ _).trans dep)
    simp only [matrixOf,impliesM,Within]
    tauto
  | ex p ih | all p ih =>
    intro d len dep
    change WitnessSearch.depth p + 1 ≤ d at dep
    simp only [Encoding.encodeFormula,List.length_cons] at len
    cases d with
    | zero => omega
    | succ d =>
      have hp := ih d (by omega) (by omega)
      have valid := after_valid (seed L) (seed_valid L) d
      first
      | exact eliminate_fits _ (matrixOf p) valid hp
      | exact eliminate_fits _ (.neg (matrixOf p)) valid hp

theorem source_budget {n : Nat} (A : Original.Syntax n) :
    Within (after (seed (Encoding.encodeFormula A).length) (WitnessSearch.depth A)) (matrixOf A) :=
  matrixOf_fits A _ _ (Nat.le_refl _) (Nat.le_refl _)

theorem source_length_budget {n : Nat} (A : Original.Syntax n) :
    Within (after (seed (Encoding.encodeFormula A).length) (Encoding.encodeFormula A).length) (matrixOf A) :=
  matrixOf_fits A _ _ (Nat.le_refl _)
    ((WitnessSearch.depth_le_size A).trans (Encoding.formulaSize_le_length A))

end YuTong.Presburger.Complexity.WitnessProjection.Boundary.Growth
