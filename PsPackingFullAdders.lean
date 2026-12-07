module

public import PsPackingBitProducts

/-! Serial schoolbook multiplication. A row combines one multiplier bit with every
multiplicand bit. Each interior cell forms a bit product and passes one carry to
the next cell. The first row starts with an empty accumulator and emits its partial
product directly. Counts model bit products and full-adder calls. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction.Formulas.Prefix.Packing.Schoolbook.Serial

def bitVal (b : Bool) : Nat := if b then 1 else 0

def low (a : Nat) : Bool := decide (a%2 = 1)

theorem split_bit (a : Nat) : 2*(a/2) + bitVal (low a) = a := by
  by_cases h : a%2 = 1 <;> simp [low, bitVal, h] <;> omega

def fullAdder (a b carry : Bool) : Bool × Bool :=
  let prop := a != b
  (prop != carry, (a && b) || (prop && carry))

theorem fullAdder_spec (a b c : Bool) :
    bitVal (fullAdder a b c).1 + 2*bitVal (fullAdder a b c).2 =
      bitVal a + bitVal b + bitVal c := by
  cases a <;> cases b <;> cases c <;> decide

theorem value_cons (b : Bool) (ys : List Bool) :
    SearchCosts.value (b :: ys) = 2*SearchCosts.value ys + bitVal b := by
  cases b <;> simp [SearchCosts.value, bitVal]

theorem masked_value (x y : Bool) (ys : List Bool) :
    (if x then SearchCosts.value (y :: ys) else 0) =
      2*(if x then SearchCosts.value ys else 0) + bitVal (x && y) := by
  cases x <;> simp [value_cons,bitVal]

/-- The high carry is returned at the end of the row. The second component counts
cells that each form one partial product and execute one full adder. -/
def row (x : Bool) : List Bool → Nat → Bool → Nat × Nat
  | [], _, carry => (bitVal carry,0)
  | y :: ys, a, carry =>
    let digits := fullAdder (low a) (x && y) carry
    let rest := row x ys (a/2) digits.2
    (2*rest.1 + bitVal digits.1, rest.2+1)

theorem row_spec (x : Bool) (ys : List Bool) (a : Nat) (c : Bool)
    (ha : a < 2^ys.length) :
    row x ys a c = (a + (if x then SearchCosts.value ys else 0) + bitVal c, ys.length) := by
  induction ys generalizing a c with
  | nil =>
    have hz : a = 0 := by change a < 1 at ha; omega
    subst a
    cases x <;> simp [row,SearchCosts.value]
  | cons y ys ih =>
    have half : a/2 < 2^ys.length := by
      simp only [List.length_cons,pow_succ] at ha
      omega
    let digits := fullAdder (low a) (x && y) c
    let tailValue := if x then SearchCosts.value ys else 0
    have hd : bitVal digits.1 + 2*bitVal digits.2 =
        bitVal (low a) + bitVal (x && y) + bitVal c := fullAdder_spec _ _ _
    have valueStep : 2*(a/2 + tailValue + bitVal digits.2) + bitVal digits.1 =
        a + (2*tailValue + bitVal (x && y)) + bitVal c := by
      calc
        _ = 2*(a/2) + 2*tailValue + (bitVal digits.1 + 2*bitVal digits.2) := by ring
        _ = 2*(a/2) + 2*tailValue + (bitVal (low a) + bitVal (x && y) + bitVal c) := by rw [hd]
        _ = (2*(a/2) + bitVal (low a)) + (2*tailValue + bitVal (x && y)) + bitVal c := by ring
        _ = _ := by rw [split_bit a]
    change (2*(row x ys (a/2) digits.2).1 + bitVal digits.1,
      (row x ys (a/2) digits.2).2 + 1) = _
    rw [ih (a/2) digits.2 half, masked_value x y ys]
    exact congrArg (fun z : Nat => (z, ys.length + 1)) valueStep

/-- Process low multiplier bits first. Each step emits the low bit of the row
sum and forwards the high part to the next row. -/
def scan : List Bool → List Bool → Nat → Nat × Nat
  | [], _, a => (a,0)
  | x :: xs, ys, a =>
    let r := row x ys a false
    let t := scan xs ys (r.1/2)
    (2*t.1 + r.1%2, t.2+r.2)

theorem combine_low (v m s : Nat) :
    2*(v*m+s/2) + s%2 = 2*(v*m)+s := by omega

theorem weighted_cons (x : Bool) (xs : List Bool) (m : Nat) :
    SearchCosts.value (x :: xs) * m = 2*(SearchCosts.value xs*m) + (if x then m else 0) := by
  cases x <;> simp [SearchCosts.value,Nat.add_mul,Nat.mul_assoc]

theorem scan_spec (xs ys : List Bool) (a : Nat) (ha : a < 2^ys.length) :
    scan xs ys a = (SearchCosts.value xs * SearchCosts.value ys + a, xs.length * ys.length) := by
  induction xs generalizing a with
  | nil => simp [scan,SearchCosts.value]
  | cons x xs ih =>
    let v := if x then SearchCosts.value ys else 0
    have hv : v < 2^ys.length := by
      cases x with
      | false => change 0 < 2^ys.length; positivity
      | true => exact SearchCosts.value_bound ys
    have ht : (a+v)/2 < 2^ys.length := by omega
    have hr : row x ys a false = (a+v,ys.length) := by
      have h := row_spec x ys a false ha
      change row x ys a false = (a+v+0,ys.length) at h
      simpa only [Nat.add_zero] using h
    simp only [scan,hr,ih _ ht,combine_low]
    simp only [weighted_cons,List.length_cons,Nat.add_mul,one_mul,v,
      Nat.add_assoc,Nat.add_comm]

structure Run where
  number : Nat
  products : Nat
  adders : Nat

def multiply : List Bool → List Bool → Run
  | [], _ => ⟨0,0,0⟩
  | x :: xs, ys =>
    let r := partialRow x ys
    let t := scan xs ys (r.1/2)
    ⟨2*t.1+r.1%2, t.2+r.2, t.2⟩

theorem multiply_spec (xs ys : List Bool) :
    multiply xs ys = ⟨SearchCosts.value xs * SearchCosts.value ys, xs.length * ys.length,
      (xs.length-1) * ys.length⟩ := by
  cases xs with
  | nil => simp [multiply,SearchCosts.value]
  | cons x xs =>
    let v := if x then SearchCosts.value ys else 0
    have hv : v < 2^ys.length := by
      cases x with
      | false => change 0 < 2^ys.length; positivity
      | true => exact SearchCosts.value_bound ys
    have ht : v/2 < 2^ys.length := by omega
    have hr : partialRow x ys = (v, ys.length) := partialRow_spec x ys
    simp only [multiply,hr,scan_spec xs ys (v/2) ht,combine_low,weighted_cons,List.length_cons,
      Nat.add_sub_cancel,Nat.add_mul,one_mul,v]

def square (a : Nat) : Run := multiply (bits a) (bits a)

def squareAdders (a : Nat) : Nat := (bitCount a - 1) * bitCount a

theorem square_spec (a : Nat) :
    square a = ⟨a*a,(bitCount a)^2,squareAdders a⟩ := by
  have h : SearchCosts.value (bits a) = a := bitsAux_value a a (Nat.le_refl _)
  simp only [square,multiply_spec,h,bitCount,squareAdders,pow_two]

theorem square_saving (a : Nat) : squareAdders a + bitCount a = (bitCount a)^2 := by
  unfold squareAdders
  cases bitCount a with
  | zero => decide
  | succ w => simp only [Nat.succ_sub_one,pow_two,Nat.succ_mul]

def packingStep (a t : Nat) : Nat × Nat :=
  let r := square (max a t)
  (if a < t then r.number+a+1 else r.number+a+t+1, r.adders)

theorem packingStep_spec (a t : Nat) : packingStep a t = (step a t,squareAdders (max a t)) := by
  by_cases h : a < t
  · simp [packingStep,square_spec,step,h,max_eq_right h.le]
  · have ht : t ≤ a := by omega
    simp [packingStep,square_spec,step,h,max_eq_left ht]

def packRows {α : Type} (digit : α → Nat) : List α → Nat × Nat
  | [] => (0,0)
  | a :: xs =>
    let t := packRows digit xs
    let r := packingStep (digit a) t.1
    (r.1,t.2+r.2)

def listAdders {α : Type} [Encodable α] : List α → Nat
  | [] => 0
  | a :: xs => listAdders xs + squareAdders (max (Encodable.encode a) (Encodable.encode xs))

theorem packRows_spec {α : Type} [Encodable α] (xs : List α) :
    packRows Encodable.encode xs = (Encodable.encode xs, listAdders xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [packRows, ih, packingStep_spec, listAdders, step_pair]
    rfl

theorem natRows_spec (xs : List Nat) : packRows id xs = (Numeric.packFields xs,listAdders xs) :=
  packRows_spec xs

theorem listAdders_cons (a : Nat) (xs : List Nat) : listAdders (a :: xs) =
    listAdders xs + squareAdders (max a (Numeric.packFields xs)) := rfl

def formulaAdders {n : Nat} (A : Original.Syntax n) : Nat := listAdders (Encoding.encodeFormula A)

def encodeFormulaRows {n : Nat} (A : Original.Syntax n) : Nat × Nat :=
  packRows Encodable.encode (formulaOnto A []).1

theorem encodeFormulaRows_spec {n : Nat} (A : Original.Syntax n) :
    encodeFormulaRows A = (Numeric.formulaCode A, formulaAdders A) := by
  simp only [encodeFormulaRows, onto_formula_spec, List.append_nil, packRows_spec, Numeric.formulaCode,
    ComputabilityFoundation.pack, formulaAdders]

def fieldRows : List Field → List Nat × Nat
  | [] => ([],0)
  | .number a :: fs =>
    let v := fieldRows fs
    (a :: v.1,v.2)
  | .formula A :: fs =>
    let v := fieldRows fs
    let a := encodeFormulaRows A
    (a.1 :: v.1,a.2+v.2)

theorem fieldRows_spec (fs : List Field) :
    fieldRows fs = (fs.map fieldCode,fieldMass (@formulaAdders) fs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [fieldRows,encodeFormulaRows_spec,fieldCode,fieldMass,ih]

def encodeWitnessRows (fs : List Field) : Nat × Nat :=
  let d := fieldRows fs
  let v := packRows id d.1
  (v.1,d.2+v.2)

theorem encodeWitnessRows_spec (fs : List Field) :
    encodeWitnessRows fs = (Numeric.packFields (fs.map fieldCode),fieldMass (@formulaAdders) fs + listAdders (fs.map fieldCode)) := by
  simp [encodeWitnessRows,fieldRows_spec,natRows_spec]

def witnessAdders : {n : Nat} → Certificate n → Nat
  | _, .arithmetic w => listAdders ((arithmeticSlots w).map fieldCode)
  | _, .logical w => listAdders ((logicalSlots w).map fieldCode)
  | _, .ug p => witnessAdders p
  | _, .mp _ _ p q => witnessAdders p + witnessAdders q

def prefixRows : {n : Nat} → Certificate n → List Nat → List Nat × Nat
  | _, .arithmetic w, tail =>
    let a := encodeWitnessRows (arithmeticSlots w)
    (0 :: a.1 :: tail,a.2)
  | _, .logical w, tail =>
    let a := encodeWitnessRows (logicalSlots w)
    (1 :: a.1 :: tail,a.2)
  | _, .ug p, tail =>
    let a := prefixRows p tail
    (3 :: a.1,a.2)
  | _, .mp A B p q, tail =>
    let a := encodeFormulaRows A
    let b := encodeFormulaRows B
    let r := prefixRows q tail
    let l := prefixRows p r.1
    (2 :: a.1 :: b.1 :: l.1,a.2+b.2+l.2+r.2)

theorem prefixRows_spec {n : Nat} (c : Certificate n) (tail : List Nat) :
    prefixRows c tail = (Numeric.encodeList c ++ tail, fieldTotal (@formulaAdders) c + witnessAdders c) := by
  induction c generalizing tail with
  | arithmetic w =>
    simp [prefixRows, encodeWitnessRows_spec, arithmetic_codes, Numeric.arithmeticCode, Numeric.encodeList,
      fieldTotal,witnessAdders]
  | logical w =>
    simp [prefixRows, encodeWitnessRows_spec, logical_codes, Numeric.logicalCode, Numeric.encodeList,
      fieldTotal,witnessAdders]
  | ug p ih => simp [prefixRows, Numeric.encodeList, ih, fieldTotal, witnessAdders]
  | mp A B p q hp hq =>
    simp [prefixRows,encodeFormulaRows_spec,hp,hq,Numeric.encodeList,fieldTotal,witnessAdders,
      List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

def encodeProofRows {n : Nat} (c : Certificate n) : Nat × Nat :=
  let w := prefixRows c []
  let v := packRows id w.1
  (v.1,w.2+v.2)

theorem encodeProofRows_spec {n : Nat} (c : Certificate n) :
    encodeProofRows c = (Numeric.encode c,
      fieldTotal (@formulaAdders) c + witnessAdders c + listAdders (Numeric.encodeList c)) := by
  simp only [encodeProofRows, prefixRows_spec, List.append_nil, natRows_spec, Numeric.encode]

theorem decode_rows {n : Nat} (c : Certificate n) : Numeric.decode n (encodeProofRows c).1 = some c := by
  rw [encodeProofRows_spec]
  exact Numeric.decode_encode c

theorem verify_rows {n : Nat} (A : Original.Syntax n) (c : Certificate n) :
    ProofSearch.accept (n,(encodeFormulaRows A).1) (encodeProofRows c).1 = PsCertificates.verify A c := by
  rw [encodeFormulaRows_spec,encodeProofRows_spec]
  exact Numeric.verifyCode_on_encodings A c

theorem list_adders_le {α : Type} [Encodable α] (xs : List α) :
    listAdders xs ≤ listProducts xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have h := square_saving (max (Encodable.encode a) (Encodable.encode xs))
    simp only [listAdders,listProducts]
    omega

theorem field_adders_le (fs : List Field) :
    fieldMass (@formulaAdders) fs ≤ fieldMass (@formulaProducts) fs := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    cases f with
    | number a => exact ih
    | formula A => exact Nat.add_le_add (list_adders_le (Encoding.encodeFormula A)) ih

theorem nested_adders_le {n : Nat} (c : Certificate n) :
    fieldTotal (@formulaAdders) c ≤ fieldTotal (@formulaProducts) c ∧
      witnessAdders c ≤ witnessProducts c := by
  induction c with
  | arithmetic w => exact ⟨field_adders_le _,list_adders_le _⟩
  | logical w => exact ⟨field_adders_le _,list_adders_le _⟩
  | ug p ih => exact ih
  | mp A B p q hp hq =>
    have hab := Nat.add_le_add (list_adders_le (Encoding.encodeFormula A))
      (list_adders_le (Encoding.encodeFormula B))
    exact ⟨Nat.add_le_add (Nat.add_le_add hab hp.1) hq.1, Nat.add_le_add hp.2 hq.2⟩

theorem certificate_adders_le {n : Nat} (c : Certificate n) :
    (encodeProofRows c).2 ≤ (encodeCertificate c).2 := by
  obtain ⟨hf,hw⟩ := nested_adders_le c
  rw [encodeProofRows_spec,encodeCertificate_spec]
  exact Nat.add_le_add (Nat.add_le_add hf hw) (list_adders_le _)

def familyAdders : Nat → Nat
  | 0 => 116
  | k+1 => familyAdders k + squareAdders (ugCode k)

theorem base_adders :
    listAdders ([5] : List Nat) + listAdders [1, Numeric.packFields [5]] = 116 := by
  have emptyCode : Numeric.packFields [] = 0 := rfl
  have first : step 5 0 = 31 := by norm_num [step]
  have second : step 31 0 = 993 := by norm_num [step]
  have widths : bitCount 5 = 3 ∧ bitCount 31 = 5 ∧ bitCount 993 = 10 := by decide
  have maxZero (x : Nat) : max x 0 = x := max_eq_left (Nat.zero_le _)
  simp only [pack_cons, emptyCode, first, second, listAdders_cons, maxZero,
    (show max 1 993 = 993 by decide), squareAdders, widths.1, widths.2.1, widths.2.2]
  rfl

theorem familyAdders_exact (n k : Nat) :
    (encodeProofRows (KeyLowerBound.certificateAt n k)).2 = familyAdders k := by
  rw [encodeProofRows_spec]
  induction k generalizing n with
  | zero =>
    change 0 + listAdders ([5] : List Nat) + listAdders [1, Numeric.packFields [5]] = 116
    simpa only [Nat.zero_add] using base_adders
  | succ k ih =>
    let c := KeyLowerBound.certificateAt (n+1) k
    change fieldTotal (@formulaAdders) c + witnessAdders c +
      listAdders (3 :: Numeric.encodeList c) = familyAdders k + squareAdders (ugCode k)
    have hc : Numeric.packFields (Numeric.encodeList c) = ugCode k := family_code (n+1) k
    have prev : fieldTotal (@formulaAdders) c + witnessAdders c +
        listAdders (Numeric.encodeList c) = familyAdders k := ih (n+1)
    rw [listAdders_cons, hc, max_eq_right (ug_large k).le, ← Nat.add_assoc, prev]

/-- Bit products in the initial rows, which bypass the adder. -/
def initialRowProducts : Nat → Nat
  | 0 => 18
  | k+1 => initialRowProducts k + bitCount (ugCode k)

theorem family_counts (k : Nat) :
    familyAdders k + initialRowProducts k = familyProducts k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hs := square_saving (ugCode k)
    simp only [familyAdders,initialRowProducts,familyProducts]
    omega

theorem initialRow_bounds (k : Nat) :
    19*2^k+k ≤ initialRowProducts k+1 ∧ initialRowProducts k+2 ≤ 20*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨lo,hi⟩ := family_width k
    simp only [initialRowProducts,pow_succ]
    omega

theorem accepted_counts (n k : Nat) :
    let c := KeyLowerBound.certificateAt n k
    let A := KeyLowerBound.sentenceAt n k
    ProofSearch.accept (n,Numeric.formulaCode A) (encodeProofRows c).1 = true ∧
      (encodeProofRows c).2 + initialRowProducts k = (encodeCertificate c).2 ∧
      19*2^k+k ≤ initialRowProducts k+1 ∧ initialRowProducts k+2 ≤ 20*2^k := by
  dsimp only
  refine ⟨?_, ?_, initialRow_bounds k⟩
  · rw [encodeProofRows_spec]
    exact (family_bit_budget n k).1
  · rw [familyAdders_exact,familyProducts_exact,family_counts]

end YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction.Formulas.Prefix.Packing.Schoolbook.Serial
