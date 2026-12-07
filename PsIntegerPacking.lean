module

public import PsProofWordCosts

/-! Arithmetic size and square counts for the project's existing list packing.
A square is a single natural-number multiplication with equal operands.
This measure records neither a machine multiplication algorithm nor elapsed time. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction.Formulas.Prefix.Packing

def step (a t : Nat) : Nat :=
  if a < t then t*t+a+1 else a*a+a+t+1

theorem step_pair (a t : Nat) : step a t = Nat.succ (Nat.pair a t) := by
  by_cases h : a < t <;> simp [step, Nat.pair, h, Nat.succ_eq_add_one]

theorem pack_cons (a : Nat) (xs : List Nat) :
    Numeric.packFields (a :: xs) = step a (Numeric.packFields xs) := (step_pair _ _).symm

def metered {α : Type} (digit : α → Nat) : List α → Nat × Nat
  | [] => (0,0)
  | a :: xs =>
    let t := metered digit xs
    (step (digit a) t.1, t.2+1)

theorem metered_spec {α : Type} [Encodable α] (xs : List α) :
    metered Encodable.encode xs = (Encodable.encode xs, xs.length) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (step (Encodable.encode a) (metered Encodable.encode xs).1,
      (metered Encodable.encode xs).2+1) = (Nat.succ (Nat.pair (Encodable.encode a)
      (Encodable.encode xs)), xs.length+1)
    rw [ih, step_pair]

theorem nat_meter (xs : List Nat) : metered id xs = (Numeric.packFields xs,xs.length) :=
  metered_spec xs

theorem step_mono {a b s t : Nat} (hab : a ≤ b) (hst : s ≤ t) : step a s ≤ step b t := by
  have left : Nat.pair a s ≤ Nat.pair b s := by
    rcases lt_or_eq_of_le hab with h | h
    · exact (Nat.pair_lt_pair_left s h).le
    · rw [h]
  have right : Nat.pair b s ≤ Nat.pair b t := by
    rcases lt_or_eq_of_le hst with h | h
    · exact (Nat.pair_lt_pair_right b h).le
    · rw [h]
  simpa only [step_pair] using Nat.succ_le_succ (left.trans right)

theorem operand_bounds (a t : Nat) : a^2 < step a t ∧ t^2 < step a t := by
  by_cases h : a < t
  · have hs := Nat.mul_le_mul h.le h.le
    simp only [step, ite_eq_left h, pow_two]
    omega
  · have ht : t ≤ a := by omega
    have hs := Nat.mul_le_mul ht ht
    simp only [step, ite_eq_right h, pow_two]
    omega

theorem step_cap {a t z : Nat} (ha : a+2 ≤ z) (ht : t+2 ≤ z) :
    step a t + 2 ≤ z^2 := by
  let b := max a t
  have hm : b+2 ≤ z := by dsimp [b]; omega
  have he : step b b = b*b+b+b+1 := by simp [step]
  have hh := step_mono (le_max_left a t) (le_max_right a t)
  change step a t ≤ step b b at hh
  rw [he] at hh
  calc
    step a t + 2 ≤ (b+2)^2 := by nlinarith only [hh, Nat.zero_le b]
    _ ≤ z^2 := by simpa only [pow_two] using Nat.mul_le_mul hm hm

def repeated (K : Nat) : Nat → Nat
  | 0 => 0
  | w+1 => step K (repeated K w)

theorem pack_replicate (K w : Nat) : Numeric.packFields (List.replicate w K) = repeated K w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [List.replicate_succ, pack_cons, ih, repeated]

theorem extremes (K : Nat) (xs : List Nat) (h : ∀ a ∈ xs, a ≤ K) :
    repeated 0 xs.length ≤ Numeric.packFields xs ∧ Numeric.packFields xs ≤ repeated K xs.length := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons a xs ih =>
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, repeated, pack_cons]
    exact ⟨step_mono (Nat.zero_le _) ht.1,step_mono (h a List.mem_cons_self) ht.2⟩

theorem repeated_field {a K : Nat} (W : Nat) (ha : a ∈ List.replicate W K) : a = K := by
  induction W with
  | zero => simp at ha
  | succ W ih =>
    rw [List.replicate_succ] at ha
    exact (List.mem_cons.mp ha).elim id ih

theorem exact_budget (K W b : Nat) :
    (∀ xs : List Nat, xs.length = W → (∀ a ∈ xs, a ≤ K) → Numeric.packFields xs < 2^b) ↔
      repeated K W < 2^b := by
  constructor
  · intro h
    rw [← pack_replicate]
    apply h (List.replicate W K) (by simp)
    intro a ha
    exact (repeated_field W ha).le
  · intro h xs hw hK
    have hu := (extremes K xs hK).2
    rw [hw] at hu
    exact hu.trans_lt h

theorem double_power (a w : Nat) : a^(2^(w+1)) = (a^(2^w))^2 := by
  rw [pow_succ (2:Nat) w, pow_mul]

theorem square_mono {a b : Nat} (h : a ≤ b) : a^2 ≤ b^2 := by
  simpa only [pow_two] using Nat.mul_le_mul h h

theorem bounded_fields (K : Nat) (xs : List Nat) (h : ∀ a ∈ xs, a ≤ K) :
    Numeric.packFields xs + 2 ≤ (K+2)^(2^xs.length) := by
  induction xs with
  | nil => change 0+2 ≤ (K+2)^(2^0); simp
  | cons a xs ih =>
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    have hpos : 0 < (2:Nat)^xs.length := by positivity
    have hz : K+2 ≤ (K+2)^(2^xs.length) := by
      calc
        K+2 = (K+2)^1 := by simp
        _ ≤ _ := by gcongr; omega
    rw [List.length_cons, double_power, pack_cons]
    exact step_cap (by omega) ht

theorem prefix_amplifies (pre tail : List Nat) :
    (Numeric.packFields tail)^(2^pre.length) ≤ Numeric.packFields (pre ++ tail) := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    rw [List.length_cons, double_power, List.cons_append, pack_cons]
    exact (square_mono ih).trans (operand_bounds a _).2.le

theorem field_position (pre : List Nat) (a : Nat) (tail : List Nat) :
    a^(2^(pre.length+1)) ≤ Numeric.packFields (pre ++ (a :: tail)) := by
  have h := (operand_bounds a (Numeric.packFields tail)).1.le
  rw [← pack_cons] at h
  calc
    a^(2^(pre.length+1)) = (a^2)^(2^pre.length) := by
      rw [pow_succ (2:Nat) pre.length, Nat.mul_comm (2^pre.length) 2, pow_mul]
    _ ≤ (Numeric.packFields (a :: tail))^(2^pre.length) := by gcongr
    _ ≤ _ := prefix_amplifies pre (a :: tail)

theorem repeated_lower (k : Nat) : (2:Nat)^(2^k) ≤ repeated 0 (k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [double_power]
    exact (square_mono ih).trans (operand_bounds 0 (repeated 0 (k+2))).2.le

theorem zero_minimum (xs : List Nat) : repeated 0 xs.length ≤ Numeric.packFields xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [pack_cons]
    exact step_mono (Nat.zero_le a) ih

theorem certificate_lower {n : Nat} (c : Certificate n) :
    (2:Nat)^(2^(5*Bounds.mpCount c + ugCount c)) ≤ Numeric.encode c := by
  have hm := zero_minimum (Numeric.encodeList c)
  rw [length_shape] at hm
  exact (repeated_lower _).trans hm

def packSyntax {n : Nat} (A : Original.Syntax n) : Nat × Nat :=
  metered Encodable.encode (formulaOnto A []).1

theorem syntax_spec {n : Nat} (A : Original.Syntax n) :
    packSyntax A = (Numeric.formulaCode A,wordSize A) := by
  simp only [packSyntax, onto_formula_spec, List.append_nil, metered_spec, Numeric.formulaCode,
    ComputabilityFoundation.pack, wordSize]

def digits : List Field → List Nat × Nat
  | [] => ([],0)
  | .number a :: fs =>
    let v := digits fs
    (a :: v.1,v.2)
  | .formula A :: fs =>
    let v := digits fs
    let a := packSyntax A
    (a.1 :: v.1,a.2+v.2)

theorem digits_spec (fs : List Field) :
    digits fs = (fs.map fieldCode,fieldMass (@wordSize) fs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [digits,syntax_spec,fieldCode,fieldMass,ih]

def witnessPack (fs : List Field) : Nat × Nat :=
  let d := digits fs
  let v := metered id d.1
  (v.1,d.2+v.2)

theorem witness_spec (fs : List Field) :
    witnessPack fs = (Numeric.packFields (fs.map fieldCode),fieldMass (@wordSize) fs + fs.length) := by
  simp [witnessPack,digits_spec,nat_meter]

def witnessFields : {n : Nat} → Certificate n → Nat
  | _, .arithmetic w => (arithmeticSlots w).length
  | _, .logical w => (logicalSlots w).length
  | _, .ug p => witnessFields p
  | _, .mp _ _ p q => witnessFields p + witnessFields q

def prepareWords : {n : Nat} → Certificate n → List Nat → List Nat × Nat
  | _, .arithmetic w, tail =>
    let a := witnessPack (arithmeticSlots w)
    (0 :: a.1 :: tail,a.2)
  | _, .logical w, tail =>
    let a := witnessPack (logicalSlots w)
    (1 :: a.1 :: tail,a.2)
  | _, .ug p, tail =>
    let a := prepareWords p tail
    (3 :: a.1,a.2)
  | _, .mp A B p q, tail =>
    let a := packSyntax A
    let b := packSyntax B
    let r := prepareWords q tail
    let l := prepareWords p r.1
    (2 :: a.1 :: b.1 :: l.1,a.2+b.2+l.2+r.2)

theorem words_spec {n : Nat} (c : Certificate n) (tail : List Nat) :
    prepareWords c tail = (Numeric.encodeList c ++ tail, fieldTotal (@wordSize) c + witnessFields c) := by
  induction c generalizing tail with
  | arithmetic w =>
    simp [prepareWords, witness_spec, arithmetic_codes, Numeric.arithmeticCode, Numeric.encodeList,
      fieldTotal,witnessFields]
  | logical w =>
    simp [prepareWords, witness_spec, logical_codes, Numeric.logicalCode, Numeric.encodeList,
      fieldTotal,witnessFields]
  | ug p ih => simp [prepareWords, Numeric.encodeList, ih, fieldTotal, witnessFields]
  | mp A B p q hp hq =>
    simp [prepareWords,syntax_spec,hp,hq,Numeric.encodeList,fieldTotal,witnessFields,
      List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

def packCertificate {n : Nat} (c : Certificate n) : Nat × Nat :=
  let w := prepareWords c []
  let v := metered id w.1
  (v.1,w.2+v.2)

theorem certificate_spec {n : Nat} (c : Certificate n) :
    packCertificate c = (Numeric.encode c,
      fieldTotal (@wordSize) c + witnessFields c + (Numeric.encodeList c).length) := by
  simp only [packCertificate, words_spec, List.append_nil, nat_meter, Numeric.encode]

theorem roundtrip {n : Nat} (c : Certificate n) : Numeric.decode n (packCertificate c).1 = some c := by
  rw [certificate_spec]
  exact Numeric.decode_encode c

theorem verifier {n : Nat} (A : Original.Syntax n) (c : Certificate n) :
    ProofSearch.accept (n,(packSyntax A).1) (packCertificate c).1 = PsCertificates.verify A c := by
  rw [syntax_spec,certificate_spec]
  exact Numeric.verifyCode_on_encodings A c

/-- These are codes of the previously checked sequence of universal generalizations. -/
def ugCode : Nat → Nat
  | 0 => 986051
  | k+1 => (ugCode k)^2 + 4

theorem ug_large (k : Nat) : 3 < ugCode k := by
  cases k with
  | zero => decide
  | succ k => change 3 < (ugCode k)^2+4; omega

theorem family_code (n k : Nat) : Numeric.encode (KeyLowerBound.certificateAt n k) = ugCode k := by
  induction k generalizing n with
  | zero =>
    change Numeric.packFields [1, Numeric.packFields [5]] = 986051
    have emptyCode : Numeric.packFields [] = 0 := rfl
    have fieldCode : step 5 0 = 31 := by norm_num [step]
    have tailCode : step 31 0 = 993 := by norm_num [step]
    have rootCode : step 1 993 = 986051 := by norm_num [step]
    simp only [pack_cons, emptyCode, fieldCode, tailCode, rootCode]
  | succ k ih =>
    change Numeric.packFields (3 :: Numeric.encodeList (KeyLowerBound.certificateAt (n+1) k)) = _
    rw [pack_cons]
    change step 3 (Numeric.encode (KeyLowerBound.certificateAt (n+1) k)) = (ugCode k)^2 + 4
    rw [ih]
    simp only [step,ite_eq_left (ug_large k),pow_two]

theorem ug_interval (k : Nat) :
    986051^(2^k) ≤ ugCode k ∧ ugCode k+1 ≤ 986052^(2^k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨lo,hi⟩ := ih
    rw [double_power, double_power]
    constructor
    · exact (square_mono lo).trans (by change (ugCode k)^2 ≤ (ugCode k)^2+4; omega)
    · have h := ug_large k
      calc
        ugCode (k+1)+1 ≤ (ugCode k+1)^2 := by
          change (ugCode k)^2+4+1 ≤ (ugCode k+1)^2
          nlinarith only [h]
        _ ≤ _ := square_mono hi

theorem family_squares (n k : Nat) :
    (packCertificate (KeyLowerBound.certificateAt n k)).2 = k+3 := by
  have hf : ∀ j s, fieldTotal (@wordSize) (KeyLowerBound.certificateAt s j) = 0 ∧
      witnessFields (KeyLowerBound.certificateAt s j) = 1 := by
    intro j
    induction j with
    | zero => intro s; exact ⟨rfl,rfl⟩
    | succ j ih => intro s; exact ih (s+1)
  obtain ⟨ht,hw⟩ := hf k n
  simp only [certificate_spec,ht,hw,(KeyLowerBound.family_sizes n k).2]
  omega

theorem family_bit_budget (n k : Nat) :
    let c := KeyLowerBound.certificateAt n k
    let A := KeyLowerBound.sentenceAt n k
    ProofSearch.accept (n,Numeric.formulaCode A) (Numeric.encode c) = true ∧
      (Numeric.encodeList c).length = k+2 ∧
      2^(19*2^k) ≤ Numeric.encode c ∧ Numeric.encode c < 2^(20*2^k) := by
  dsimp only
  refine ⟨?_,(KeyLowerBound.family_sizes n k).2,?_⟩
  · rw [← observe_answer, KeyLowerBound.family_probe]
  · rw [family_code]
    obtain ⟨lo,hi⟩ := ug_interval k
    have a : (2:Nat)^19 ≤ 986051 := by decide
    have b : 986052 ≤ (2:Nat)^20 := by decide
    rw [pow_mul, pow_mul]
    constructor
    · exact (show ((2:Nat)^19)^(2^k) ≤ 986051^(2^k) by gcongr).trans lo
    · have ht : ugCode k+1 ≤ ((2:Nat)^20)^(2^k) :=
        hi.trans (show 986052^(2^k) ≤ ((2:Nat)^20)^(2^k) by gcongr)
      omega

end YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction.Formulas.Prefix.Packing
