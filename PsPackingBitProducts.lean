module

public import PsIntegerPacking

/-! Bit-pair products in rectangular binary schoolbook multiplication for Ps list packing.
The empty bit word represents zero. The charge counts one Boolean product for each position
in the rectangle, including zero digits. Shifts, additions and conversions have no charge. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction.Formulas.Prefix.Packing.Schoolbook

def bitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | f+1, n => if n = 0 then [] else decide (n%2 = 1) :: bitsAux f (n/2)

def bits (n : Nat) : List Bool := bitsAux n n

def bitCount (n : Nat) : Nat := (bits n).length

theorem bitsAux_value (f n : Nat) (h : n ≤ f) : SearchCosts.value (bitsAux f n) = n := by
  induction f generalizing n with
  | zero => change 0 = n; omega
  | succ f ih =>
    by_cases hz : n = 0
    · subst n; rfl
    · have half : n/2 ≤ f := by omega
      by_cases ho : n%2 = 1 <;>
        simp [bitsAux, hz, ho, SearchCosts.value, ih _ half] <;> omega

theorem bitsAux_fits (f n b : Nat) (h : n ≤ f) :
    (bitsAux f n).length ≤ b ↔ n < 2^b := by
  induction f generalizing n b with
  | zero =>
    have hz : n = 0 := by omega
    subst n
    change 0 ≤ b ↔ 0 < 2^b
    exact ⟨fun _ => by positivity, fun _ => Nat.zero_le _⟩
  | succ f ih =>
    by_cases hz : n = 0
    · subst n
      change 0 ≤ b ↔ 0 < 2^b
      exact ⟨fun _ => by positivity, fun _ => Nat.zero_le _⟩
    · have half : n/2 ≤ f := by omega
      cases b with
      | zero => simp [bitsAux, hz]
      | succ b =>
        have tail := ih (n/2) b half
        simp only [bitsAux, ite_eq_right hz, List.length_cons, pow_succ]
        omega

theorem bitCount_fits (n b : Nat) : bitCount n ≤ b ↔ n < 2^b :=
  bitsAux_fits n n b (Nat.le_refl _)

def partialRow (x : Bool) : List Bool → Nat × Nat
  | [] => (0,0)
  | y :: ys =>
    let r := partialRow x ys
    (2*r.1 + (if x && y then 1 else 0), r.2+1)

theorem partialRow_spec (x : Bool) (ys : List Bool) :
    partialRow x ys = (if x then SearchCosts.value ys else 0, ys.length) := by
  induction ys with
  | nil => cases x <;> rfl
  | cons y ys ih => cases x <;> cases y <;> simp_all [partialRow, SearchCosts.value]

def productRows : List Bool → List Bool → Nat × Nat
  | [], _ => (0,0)
  | x :: xs, ys =>
    let row := partialRow x ys
    let tail := productRows xs ys
    (2*tail.1 + row.1, tail.2+row.2)

theorem productRows_spec (xs ys : List Bool) :
    productRows xs ys = (SearchCosts.value xs * SearchCosts.value ys, xs.length * ys.length) := by
  induction xs with
  | nil => simp [productRows, SearchCosts.value]
  | cons x xs ih =>
    cases x <;> simp [productRows, partialRow_spec, ih, SearchCosts.value, Nat.add_mul,
      Nat.mul_assoc]

def squareBits (x : Nat) : Nat × Nat :=
  let word := bits x
  productRows word word

theorem squareBits_spec (x : Nat) : squareBits x = (x*x, (bitCount x)^2) := by
  have hv : SearchCosts.value (bits x) = x := bitsAux_value x x (Nat.le_refl _)
  simp only [squareBits, productRows_spec, hv, bitCount, pow_two]

def packStep (a t : Nat) : Nat × Nat :=
  let sq := squareBits (max a t)
  (if a < t then sq.1+a+1 else sq.1+a+t+1, sq.2)

theorem packStep_spec (a t : Nat) : packStep a t = (step a t, (bitCount (max a t))^2) := by
  by_cases h : a < t
  · simp [packStep, squareBits_spec, step, h, max_eq_right h.le]
  · have ht : t ≤ a := by omega
    simp [packStep, squareBits_spec, step, h, max_eq_left ht]

def packBits {α : Type} (digit : α → Nat) : List α → Nat × Nat
  | [] => (0,0)
  | a :: xs =>
    let t := packBits digit xs
    let r := packStep (digit a) t.1
    (r.1,t.2+r.2)

def listProducts {α : Type} [Encodable α] : List α → Nat
  | [] => 0
  | a :: xs => listProducts xs + (bitCount (max (Encodable.encode a) (Encodable.encode xs)))^2

theorem packBits_spec {α : Type} [Encodable α] (xs : List α) :
    packBits Encodable.encode xs = (Encodable.encode xs, listProducts xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [packBits, ih, packStep_spec, listProducts, step_pair]
    rfl

theorem natPack_spec (xs : List Nat) : packBits id xs = (Numeric.packFields xs,listProducts xs) :=
  packBits_spec xs

theorem natProducts_cons (a : Nat) (xs : List Nat) : listProducts (a :: xs) =
    listProducts xs + (bitCount (max a (Numeric.packFields xs)))^2 := rfl

def formulaProducts {n : Nat} (A : Original.Syntax n) : Nat := listProducts (Encoding.encodeFormula A)

def encodeSyntax {n : Nat} (A : Original.Syntax n) : Nat × Nat :=
  packBits Encodable.encode (formulaOnto A []).1

theorem encodeSyntax_spec {n : Nat} (A : Original.Syntax n) :
    encodeSyntax A = (Numeric.formulaCode A, formulaProducts A) := by
  simp only [encodeSyntax, onto_formula_spec, List.append_nil, packBits_spec, Numeric.formulaCode,
    ComputabilityFoundation.pack, formulaProducts]

def fieldDigits : List Field → List Nat × Nat
  | [] => ([],0)
  | .number a :: fs =>
    let v := fieldDigits fs
    (a :: v.1,v.2)
  | .formula A :: fs =>
    let v := fieldDigits fs
    let a := encodeSyntax A
    (a.1 :: v.1,a.2+v.2)

theorem fieldDigits_spec (fs : List Field) :
    fieldDigits fs = (fs.map fieldCode,fieldMass (@formulaProducts) fs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [fieldDigits,encodeSyntax_spec,fieldCode,fieldMass,ih]

def encodeWitness (fs : List Field) : Nat × Nat :=
  let d := fieldDigits fs
  let v := packBits id d.1
  (v.1,d.2+v.2)

theorem encodeWitness_spec (fs : List Field) :
    encodeWitness fs = (Numeric.packFields (fs.map fieldCode),fieldMass (@formulaProducts) fs + listProducts (fs.map fieldCode)) := by
  simp [encodeWitness,fieldDigits_spec,natPack_spec]

def witnessProducts : {n : Nat} → Certificate n → Nat
  | _, .arithmetic w => listProducts ((arithmeticSlots w).map fieldCode)
  | _, .logical w => listProducts ((logicalSlots w).map fieldCode)
  | _, .ug p => witnessProducts p
  | _, .mp _ _ p q => witnessProducts p + witnessProducts q

def proofPrefix : {n : Nat} → Certificate n → List Nat → List Nat × Nat
  | _, .arithmetic w, tail =>
    let a := encodeWitness (arithmeticSlots w)
    (0 :: a.1 :: tail,a.2)
  | _, .logical w, tail =>
    let a := encodeWitness (logicalSlots w)
    (1 :: a.1 :: tail,a.2)
  | _, .ug p, tail =>
    let a := proofPrefix p tail
    (3 :: a.1,a.2)
  | _, .mp A B p q, tail =>
    let a := encodeSyntax A
    let b := encodeSyntax B
    let r := proofPrefix q tail
    let l := proofPrefix p r.1
    (2 :: a.1 :: b.1 :: l.1,a.2+b.2+l.2+r.2)

theorem proofPrefix_spec {n : Nat} (c : Certificate n) (tail : List Nat) :
    proofPrefix c tail = (Numeric.encodeList c ++ tail, fieldTotal (@formulaProducts) c + witnessProducts c) := by
  induction c generalizing tail with
  | arithmetic w =>
    simp [proofPrefix, encodeWitness_spec, arithmetic_codes, Numeric.arithmeticCode, Numeric.encodeList,
      fieldTotal,witnessProducts]
  | logical w =>
    simp [proofPrefix, encodeWitness_spec, logical_codes, Numeric.logicalCode, Numeric.encodeList,
      fieldTotal,witnessProducts]
  | ug p ih => simp [proofPrefix, Numeric.encodeList, ih, fieldTotal, witnessProducts]
  | mp A B p q hp hq =>
    simp [proofPrefix,encodeSyntax_spec,hp,hq,Numeric.encodeList,fieldTotal,witnessProducts,
      List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

def encodeCertificate {n : Nat} (c : Certificate n) : Nat × Nat :=
  let w := proofPrefix c []
  let v := packBits id w.1
  (v.1,w.2+v.2)

theorem encodeCertificate_spec {n : Nat} (c : Certificate n) :
    encodeCertificate c = (Numeric.encode c,
      fieldTotal (@formulaProducts) c + witnessProducts c + listProducts (Numeric.encodeList c)) := by
  simp only [encodeCertificate, proofPrefix_spec, List.append_nil, natPack_spec, Numeric.encode]

theorem decode_certificate {n : Nat} (c : Certificate n) : Numeric.decode n (encodeCertificate c).1 = some c := by
  rw [encodeCertificate_spec]
  exact Numeric.decode_encode c

theorem accept_certificate {n : Nat} (A : Original.Syntax n) (c : Certificate n) :
    ProofSearch.accept (n,(encodeSyntax A).1) (encodeCertificate c).1 = PsCertificates.verify A c := by
  rw [encodeSyntax_spec,encodeCertificate_spec]
  exact Numeric.verifyCode_on_encodings A c

/-- Aggregate bit-pair products for the previously accepted generalization certificates. -/
def familyProducts : Nat → Nat
  | 0 => 134
  | k+1 => familyProducts k + (bitCount (ugCode k))^2

theorem base_products :
    listProducts ([5] : List Nat) + listProducts [1, Numeric.packFields [5]] = 134 := by
  have emptyCode : Numeric.packFields [] = 0 := rfl
  have first : step 5 0 = 31 := by norm_num [step]
  have second : step 31 0 = 993 := by norm_num [step]
  have widths : bitCount 5 = 3 ∧ bitCount 31 = 5 ∧ bitCount 993 = 10 := by decide
  have maxZero (x : Nat) : max x 0 = x := max_eq_left (Nat.zero_le _)
  simp only [pack_cons, emptyCode, first, second, natProducts_cons, maxZero,
    (show max 1 993 = 993 by decide), widths.1, widths.2.1, widths.2.2]
  rfl

theorem familyProducts_exact (n k : Nat) :
    (encodeCertificate (KeyLowerBound.certificateAt n k)).2 = familyProducts k := by
  rw [encodeCertificate_spec]
  induction k generalizing n with
  | zero =>
    change 0 + listProducts ([5] : List Nat) + listProducts [1, Numeric.packFields [5]] = 134
    simpa only [Nat.zero_add] using base_products
  | succ k ih =>
    let c := KeyLowerBound.certificateAt (n+1) k
    change fieldTotal (@formulaProducts) c + witnessProducts c +
      listProducts (3 :: Numeric.encodeList c) = familyProducts k + (bitCount (ugCode k))^2
    have hc : Numeric.packFields (Numeric.encodeList c) = ugCode k := family_code (n+1) k
    have prev : fieldTotal (@formulaProducts) c + witnessProducts c +
        listProducts (Numeric.encodeList c) = familyProducts k := ih (n+1)
    rw [natProducts_cons, hc, max_eq_right (ug_large k).le, ← Nat.add_assoc, prev]

theorem family_width (k : Nat) :
    19*2^k < bitCount (ugCode k) ∧ bitCount (ugCode k) ≤ 20*2^k := by
  have h := (family_bit_budget 0 k).2.2
  rw [family_code] at h
  refine ⟨?_, (bitCount_fits _ _).mpr h.2⟩
  by_contra! hh
  exact (Nat.not_lt_of_ge h.1) ((bitCount_fits _ _).mp hh)

def geomFour : Nat → Nat
  | 0 => 0
  | k+1 => geomFour k + 4^k

theorem geomFour_exact (k : Nat) : 3*geomFour k+1 = 4^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [geomFour, pow_succ]
    omega

theorem power_square (k : Nat) : ((2:Nat)^k)^2 = 4^k := by
  rw [pow_two, ← mul_pow, (show (2 : Nat) * 2 = 4 by decide)]

theorem family_increment_bounds (k : Nat) :
    361*4^k ≤ (bitCount (ugCode k))^2 ∧ (bitCount (ugCode k))^2 ≤ 400*4^k := by
  obtain ⟨hl,hu⟩ := family_width k
  have lower := square_mono hl.le
  have upper := square_mono hu
  rw [mul_pow, power_square] at lower upper
  exact ⟨lower,upper⟩

theorem family_total_bounds (k : Nat) :
    134+361*geomFour k ≤ familyProducts k ∧ familyProducts k ≤ 134+400*geomFour k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨lo,hi⟩ := family_increment_bounds k
    simp only [familyProducts,geomFour]
    omega

theorem accepted_family_cost (n k : Nat) :
    let c := KeyLowerBound.certificateAt n k
    let A := KeyLowerBound.sentenceAt n k
    let tests := (encodeCertificate c).2
    ProofSearch.accept (n,Numeric.formulaCode A) (encodeCertificate c).1 = true ∧
      (packCertificate c).2 = k+3 ∧ 361*4^k+41 ≤ 3*tests ∧ 3*tests ≤ 400*4^k+2 := by
  dsimp only
  refine ⟨?_, family_squares n k, ?_⟩
  · rw [encodeCertificate_spec]
    exact (family_bit_budget n k).1
  · rw [familyProducts_exact]
    have hg := geomFour_exact k
    obtain ⟨lo,hi⟩ := family_total_bounds k
    omega

end YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction.Formulas.Prefix.Packing.Schoolbook
