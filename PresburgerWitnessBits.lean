module

public import PresburgerWitnessGrowth

/-! Binary space for quantified values in the original-language finite search. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

namespace YuTong.Presburger.Complexity.WitnessProjection.Boundary.Growth.WitnessBits

theorem self_le_pow (x : Nat) : x ≤ 2^x := by
  induction x with
  | zero => decide
  | succ x ih =>
    rw [pow_succ]
    have h : 0 < (2 : Nat)^x := by positivity
    omega

theorem pow_mono (a b : Nat) (h : a ≤ b) : (2 : Nat)^a ≤ 2^b :=
  Nat.pow_le_pow_right (by decide) h

def heightCap (L : Nat) := 2^((L+2)*2^L)
def fee (L : Nat) := 4*(heightCap L)^2
def width (L d : Nat) := heightCap L + L + 1 + d*fee L
def keyBits (L : Nat) := 2*width L L + 3
def key (L : Nat) := 2^(keyBits L)

theorem length_room (L : Nat) : L+2 ≤ heightCap L := by
  have h := Nat.mul_le_mul_left (L+2) (show 0 < (2 : Nat)^L by positivity)
  rw [Nat.mul_one] at h
  exact (self_le_pow _).trans (pow_mono _ _ h)

theorem height_room (L d : Nat) (hd : d ≤ L) :
    (after (seed L) d).coeff ≤ heightCap L := by
  have h := after_height (seed L) d
  change 2*(after (seed L) d).coeff = (2*(L+1))^(2^d) at h
  have base : 2*(L+1) ≤ 2^(L+2) := by
    have t := self_le_pow (L+1)
    rw [show L+2 = (L+1)+1 by omega,pow_succ]
    omega
  have bound : (2*(L+1))^(2^d) ≤ (2^(L+2))^(2^d) := by gcongr
  rw [← pow_mul] at bound
  have expBound := Nat.mul_le_mul_left (L+2) (pow_mono _ _ hd)
  have z := bound.trans (pow_mono _ _ expBound)
  change (after (seed L) d).coeff ≤ 2^((L+2)*2^L)
  omega

theorem factorial_bits (x : Nat) : x.factorial ≤ 2^(x*x) := by
  induction x with
  | zero => decide
  | succ x ih =>
    rw [Nat.factorial_succ]
    calc
      (x+1)*x.factorial ≤ 2^(x+1)*2^(x*x) := Nat.mul_le_mul (self_le_pow _) ih
      _ = 2^((x+1)+x*x) := (pow_add _ _ _).symm
      _ ≤ 2^((x+1)*(x+1)) := pow_mono _ _ (by nlinarith)

theorem budget_bits (L d : Nat) (hd : d ≤ L) :
    (after (seed L) d).offset ≤ 2^(width L d) ∧
    (after (seed L) d).modulus ≤ 2^(width L d) := by
  induction d with
  | zero =>
    change L ≤ 2^(width L 0) ∧ 1 ≤ 2^(width L 0)
    exact ⟨(self_le_pow _).trans (pow_mono _ _ (by unfold width; omega)),by change 0 < (2 : Nat)^(width L 0); positivity⟩
  | succ d ih =>
    let b := after (seed L) d
    let H := heightCap L
    let U := 2^(width L d)
    have hc : b.coeff ≤ H := height_room L d (by omega)
    obtain ⟨co,mo⟩ := ih (by omega)
    change b.offset ≤ U at co
    change b.modulus ≤ U at mo
    have pos : 1 ≤ H := by have := length_room L; dsimp [H]; omega
    have hh : H ≤ H*H := by simpa using Nat.mul_le_mul_left H pos
    have scale : 2*H+H*H ≤ 2^(fee L) := by
      apply (self_le_pow _).trans
      apply pow_mono
      change 2*H+H*H ≤ 4*H^2
      rw [pow_two]
      omega
    have fact : b.coeff.factorial ≤ 2^(fee L) := by
      apply (factorial_bits _).trans
      apply pow_mono
      have z := Nat.mul_le_mul hc hc
      change b.coeff*b.coeff ≤ 4*H^2
      rw [pow_two]
      omega
    have step : 2^(fee L)*U = 2^(width L (d+1)) := by
      dsimp [U]
      rw [← pow_add]
      congr 1
      unfold width
      ring
    constructor
    · change b.coeff*b.offset + b.coeff*(b.offset+b.coeff*b.modulus) ≤ _
      calc
        _ ≤ H*U + H*(U+H*U) := by gcongr
        _ = (2*H+H*H)*U := by ring
        _ ≤ 2^(fee L)*U := Nat.mul_le_mul_right U scale
        _ = _ := step
    · exact (Nat.mul_le_mul fact mo).trans (le_of_eq step)

def cutoff (b : Budget) (n m : Nat) := b.offset + b.coeff*b.modulus + n*(b.coeff*m)

theorem hit_bound {n : Nat} (b : Budget) (f : Row (n+1)) (ρ : Env n) (m x : Nat)
    (hf : RowFits b f) (params : ∀ i, ρ i ≤ m) (hit : Hit b.modulus x f ρ) :
    x ≤ cutoff b n m := by
  obtain ⟨positive,e,offset,pivot⟩ := hit_pivot f ρ x b.modulus hit
  let g := numerator f e
  have constantBound : g none ≤ (b.offset : Int) + b.coeff*(b.modulus : Int) :=
    (le_abs_self _).trans ((numerator_constant f b.modulus e offset).trans
      (add_le_add hf.2 (mul_le_mul_of_nonneg_right (hf.1 0) (by positivity))))
  have term (i : Fin n) : g (some i)*(ρ i : Int) ≤ (b.coeff : Int)*(m : Int) := by
    have coeff : g (some i) ≤ (b.coeff : Int) := (le_abs_self _).trans
      ((numerator_variable f e i).le.trans (hf.1 i.succ))
    exact mul_le_mul coeff (by exact_mod_cast params i) (by positivity) (by positivity)
  have tail : Finset.univ.sum (fun i : Fin n => g (some i)*(ρ i : Int)) ≤
      Finset.univ.sum (fun _ : Fin n => (b.coeff : Int)*(m : Int)) :=
    Finset.sum_le_sum (fun i _ => term i)
  have sumBound : value g ρ ≤ (cutoff b n m : Int) := by
    unfold value cutoff
    push_cast
    apply add_le_add constantBound
    simpa [nsmul_eq_mul] using tail
  have first : x ≤ denominator f*x := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right x (show 1 ≤ denominator f from positive)
  have final : ((denominator f*x : Nat) : Int) ≤ (cutoff b n m : Int) := by
    rw [Nat.cast_mul,pivot]
    exact sumBound
  exact first.trans (by exact_mod_cast final)

theorem small_witness {n : Nat} (b : Budget) (p : Matrix (n+1)) (ρ : Env n) (m : Nat)
    (valid : Valid b) (hp : Within b p) (params : ∀ i, ρ i ≤ m) :
    (∃ x, p.holds (push x ρ)) → ∃ x ≤ cutoff b n m, p.holds (push x ρ) := by
  intro yes
  obtain ⟨x,hx,small | ⟨f,mem,hit⟩⟩ := least_boundary p ρ b.modulus valid.2
    (period_fits b p hp) yes
  · have h := Nat.mul_le_mul_right b.modulus (show 1 ≤ b.coeff from valid.1)
    simp only [Nat.one_mul] at h
    exact ⟨x,by unfold cutoff; omega,hx⟩
  · exact ⟨x,hit_bound b f ρ m x (comparison_fits b p f hp mem) params hit,hx⟩

theorem cutoff_room (L n m : Nat) (hn : n ≤ L) :
    cutoff (after (seed L) L) n m ≤ WitnessSearch.nextBound (key L) m := by
  let b := after (seed L) L
  let U := 2^(width L L)
  have hL := length_room L
  have hW : heightCap L ≤ width L L := by unfold width; omega
  have hU : heightCap L ≤ U := (self_le_pow _).trans (pow_mono _ _ hW)
  have co : b.coeff ≤ U := (height_room L L (Nat.le_refl _)).trans hU
  obtain ⟨off,modu⟩ := budget_bits L L (Nat.le_refl _)
  change b.offset ≤ U at off
  change b.modulus ≤ U at modu
  have arity : n ≤ U := by omega
  have size : key L = 8*(U*U) := by
    dsimp [key,keyBits,U]
    rw [pow_add,show 2*width L L = width L L + width L L by omega,pow_add]
    ring
  have one : 1 ≤ U := by change 0 < (2 : Nat)^(width L L); positivity
  have sq : U ≤ U*U := by simpa using Nat.mul_le_mul_left U one
  have big : 1 ≤ U*U := one.trans sq
  have z : cutoff b n m ≤ U+U*U+U*(U*m) := by unfold cutoff; gcongr
  change cutoff b n m ≤ key L*(m+1)-1
  rw [size]
  rw [← Nat.mul_assoc U U m] at z
  have finish : U+U*U+(U*U)*m < 8*(U*U)*(m+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc 8]
    omega
  omega

theorem body_ranges {n : Nat} (p : Original.Syntax (n+1)) (ρ : Env n) (m L : Nat)
    (lengthFit : (Encoding.encodeFormula p).length ≤ L) (arity : n ≤ L)
    (params : ∀ i, ρ i ≤ m) :
    ((∃ x, Original.eval p (push x ρ)) ↔
      ∃ x ≤ WitnessSearch.nextBound (key L) m, Original.eval p (push x ρ)) ∧
    ((∀ x, Original.eval p (push x ρ)) ↔
      ∀ x ≤ WitnessSearch.nextBound (key L) m, Original.eval p (push x ρ)) := by
  classical
  let b := after (seed L) L
  let q := matrixOf p
  have depth := (WitnessSearch.depth_le_size p).trans (Encoding.formulaSize_le_length p)
  have fit : Within b q := matrixOf_fits p L L lengthFit (depth.trans lengthFit)
  have valid := after_valid (seed L) (seed_valid L) L
  have room := cutoff_room L n m arity
  constructor
  · constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,hy,yes⟩ := small_witness b q ρ m valid fit params
        ⟨x,(matrixOf_correct p _).mpr hx⟩
      exact ⟨y,hy.trans room,(matrixOf_correct p _).mp yes⟩
    · rintro ⟨x,_,hx⟩; exact ⟨x,hx⟩
  · constructor
    · intro allValues x _; exact allValues x
    · intro bounded x
      by_contra bad
      have no : (Matrix.neg q).holds (push x ρ) := fun yes => bad ((matrixOf_correct p _).mp yes)
      obtain ⟨y,hy,miss⟩ := small_witness b (.neg q) ρ m valid fit params ⟨x,no⟩
      exact miss ((matrixOf_correct p _).mpr (bounded y (hy.trans room)))

/-- One multiplier for all subformulas. A binder adds one environment entry and
removes one token, so the same L covers the whole recursion on a sentence. -/
theorem evaluate_correct {n : Nat} (A : Original.Syntax n) (L : Nat) :
    ∀ (ρ : Env n) (m : Nat), n+(Encoding.encodeFormula A).length ≤ L →
    (∀ i, ρ i ≤ m) → (WitnessSearch.evaluate (key L) A ρ m = true ↔ Original.eval A ρ) := by
  induction A with
  | eq s t => intro ρ m _ _; simp [WitnessSearch.evaluate,Original.eval]
  | neg p ih =>
    intro ρ m len old
    simp only [Encoding.encodeFormula,List.length_cons] at len
    have hp := ih ρ m (by omega) old
    change (!(WitnessSearch.evaluate (key L) p ρ m)) = true ↔ ¬ Original.eval p ρ
    cases h : WitnessSearch.evaluate (key L) p ρ m <;> simp [h] at hp ⊢ <;> tauto
  | conj p q ip iq | disj p q ip iq | imp p q ip iq | iff p q ip iq =>
    intro ρ m len old
    simp only [Encoding.encodeFormula,List.length_cons,List.length_append] at len
    have hp := ip ρ m (by omega) old
    have hq := iq ρ m (by omega) old
    simp only [WitnessSearch.evaluate,Original.eval]
    cases h : WitnessSearch.evaluate (key L) p ρ m <;>
      cases g : WitnessSearch.evaluate (key L) q ρ m <;> simp [h,g] at hp hq ⊢ <;> tauto
  | ex p ih =>
    intro ρ m len old
    simp only [Encoding.encodeFormula,List.length_cons] at len
    have range := (body_ranges p ρ m L (by omega) (by omega) old).1
    have grow := WitnessSearch.old_le_next (key L) m (by unfold key; positivity)
    change WitnessBase.scan _ (WitnessSearch.nextBound (key L) m) = true ↔ _
    rw [WitnessBase.scan_correct]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,(ih _ _ (by omega) (WitnessSearch.push_bounded ρ x _ _ old grow hx)).mp h⟩
    · intro yes
      obtain ⟨x,hx,h⟩ := range.mp yes
      exact ⟨x,hx,(ih _ _ (by omega) (WitnessSearch.push_bounded ρ x _ _ old grow hx)).mpr h⟩
  | all p ih =>
    intro ρ m len old
    simp only [Encoding.encodeFormula,List.length_cons] at len
    have range := (body_ranges p ρ m L (by omega) (by omega) old).2
    have grow := WitnessSearch.old_le_next (key L) m (by unfold key; positivity)
    change WitnessSearch.every _ (WitnessSearch.nextBound (key L) m) = true ↔ _
    rw [WitnessSearch.every_correct]
    constructor
    · intro yes
      apply range.mpr
      intro x hx
      exact (ih _ _ (by omega) (WitnessSearch.push_bounded ρ x _ _ old grow hx)).mp (yes x hx)
    · intro yes x hx
      exact (ih _ _ (by omega) (WitnessSearch.push_bounded ρ x _ _ old grow hx)).mpr
        (range.mp yes x hx)

theorem bit_count (L : Nat) : keyBits L * L ≤ 2^(2^(2*L+6)) := by
  let H := heightCap L
  have h : L+2 ≤ H := length_room L
  have lin : L ≤ H := by omega
  have bound : keyBits L * L ≤ (2*(H+H+1+H*(4*H^2))+3)*H := by
    unfold keyBits width fee
    change (2*(H+L+1+L*(4*H^2))+3)*L ≤ _
    gcongr
  have poly : (2*(H+H+1+H*(4*H^2))+3)*H ≤ H^16 := by
    let t := H-2
    have ht : H = t+2 := by dsimp [t]; omega
    rw [ht]
    ring_nf
    omega
  have expBound : ((L+2)*2^L)*16 ≤ 2^(2*L+6) := by
    calc
      _ ≤ (2^(L+2)*2^L)*2^4 := Nat.mul_le_mul_right 16
        (Nat.mul_le_mul_right (2^L) (self_le_pow (L+2)))
      _ = _ := by
        rw [← pow_add,← pow_add]
        congr 1
        omega
  apply (bound.trans poly).trans
  change (2^((L+2)*2^L))^16 ≤ _
  rw [← pow_mul]
  exact pow_mono _ _ expBound

theorem sentence_search (A : Original.Syntax 0) (L : Nat) (len : (Encoding.encodeFormula A).length = L) :
    (WitnessSearch.evaluate (key L) A emptyEnv 0 = true ↔ Original.eval A emptyEnv) ∧
    WitnessSearch.largest (key L) A 0 < 2^(2^(2^(2*L+6))) := by
  constructor
  · exact evaluate_correct A L _ _ (by omega) (fun i => Fin.elim0 i)
  · have bound := WitnessSearch.candidate_bits A (key L) 0 0 (keyBits L)
        (by unfold key; positivity) (by decide) (Nat.le_refl _)
    rw [len,Nat.zero_add] at bound
    exact bound.trans_le (pow_mono _ _ (bit_count L))

end YuTong.Presburger.Complexity.WitnessProjection.Boundary.Growth.WitnessBits
