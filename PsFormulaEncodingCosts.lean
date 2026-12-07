module

public import PsTermEncodingCosts

/-! Counts constructed formula and term token cons cells. Numeric packing and
the separate list of numeric proof words have their own cost measures. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction.Formulas

def tagWord (tag : Encoding.Token) (body : Word × Nat) : Word × Nat :=
  (tag :: body.1, body.2+1)

def appendWords (tag : Encoding.Token) (a b : Word × Nat) : Word × Nat :=
  let joined := copyAppend a.1 b.1
  (tag :: joined.1, a.2+b.2+joined.2+1)

def directFormula : {n : Nat} → Original.Syntax n → Word × Nat
  | _, .eq a b => appendWords .eq (direct a) (direct b)
  | _, .neg a => tagWord .neg (directFormula a)
  | _, .conj a b => appendWords .conj (directFormula a) (directFormula b)
  | _, .disj a b => appendWords .disj (directFormula a) (directFormula b)
  | _, .imp a b => appendWords .imp (directFormula a) (directFormula b)
  | _, .iff a b => appendWords .iff (directFormula a) (directFormula b)
  | _, .ex a => tagWord .ex (directFormula a)
  | _, .all a => tagWord .all (directFormula a)

def formulaOnto : {n : Nat} → Original.Syntax n → Word → Word × Nat
  | _, .eq a b, tail =>
    let right := onto b tail
    let left := onto a right.1
    (.eq :: left.1, left.2+right.2+1)
  | _, .neg a, tail => tagWord .neg (formulaOnto a tail)
  | _, .conj a b, tail =>
    let right := formulaOnto b tail
    let left := formulaOnto a right.1
    (.conj :: left.1, left.2+right.2+1)
  | _, .disj a b, tail =>
    let right := formulaOnto b tail
    let left := formulaOnto a right.1
    (.disj :: left.1, left.2+right.2+1)
  | _, .imp a b, tail =>
    let right := formulaOnto b tail
    let left := formulaOnto a right.1
    (.imp :: left.1, left.2+right.2+1)
  | _, .iff a b, tail =>
    let right := formulaOnto b tail
    let left := formulaOnto a right.1
    (.iff :: left.1, left.2+right.2+1)
  | _, .ex a, tail => tagWord .ex (formulaOnto a tail)
  | _, .all a, tail => tagWord .all (formulaOnto a tail)

def formulaCopies : {n : Nat} → Original.Syntax n → Nat
  | _, .eq a b => appendCopies a + appendCopies b + (Encoding.encodeTerm a).length
  | _, .neg a => formulaCopies a
  | _, .ex a => formulaCopies a
  | _, .all a => formulaCopies a
  | _, .conj a b | _, .disj a b | _, .imp a b | _, .iff a b =>
    formulaCopies a + formulaCopies b + (Encoding.encodeFormula a).length

theorem direct_formula_spec {n : Nat} (A : Original.Syntax n) :
    directFormula A = (Encoding.encodeFormula A, (Encoding.encodeFormula A).length + formulaCopies A) := by
  induction A <;> simp_all [directFormula, formulaCopies, Encoding.encodeFormula, appendWords,
    tagWord, direct_spec, copyAppend_spec, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]

theorem onto_formula_spec {n : Nat} (A : Original.Syntax n) (tail : Word) :
    formulaOnto A tail = (Encoding.encodeFormula A ++ tail, (Encoding.encodeFormula A).length) := by
  induction A generalizing tail <;>
    simp_all [formulaOnto, Encoding.encodeFormula, tagWord, onto_spec, List.append_assoc]

theorem parse_suffix {n : Nat} (A : Original.Syntax n) (tail : Word) (fuel : Nat)
    (enough : Encoding.formulaSize A ≤ fuel) :
    Encoding.parseFormula fuel n (formulaOnto A tail).1 = some (A, tail) := by
  rw [onto_formula_spec]
  exact Encoding.parseFormula_encode A fuel tail enough

def WithinBound (w : Word) (c : Nat) : Prop :=
  0 < w.length ∧ 4*c ≤ (w.length-1)^2

theorem term_bound {n : Nat} (t : Term n) : WithinBound (Encoding.encodeTerm t) (appendCopies t) := by
  constructor
  · rw [token_length]; omega
  · have h := length_only_budget t
    omega

theorem unary_bound (tag : Encoding.Token) {w : Word} {c : Nat} (h : WithinBound w c) :
    WithinBound (tag :: w) c := by
  obtain ⟨_, hc⟩ := h
  constructor
  · simp
  · have hl : (tag :: w).length - 1 = w.length := by simp
    rw [hl]
    exact hc.trans (by gcongr; omega)

theorem join_inequality (l r p q : Nat) (hl : 0 < l) (hr : 0 < r)
    (hp : 4*p ≤ (l-1)^2) (hq : 4*q ≤ (r-1)^2) :
    4*(p+q+l) ≤ (l+r)^2 := by
  cases l with
  | zero => omega
  | succ l =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [Nat.succ_sub_one] at hp hq
      calc
        4*(p+q+(l+1)) = (4*p+4*q)+4*(l+1) := by ring
        _ ≤ (l^2+r^2)+4*(l+1) := Nat.add_le_add_right (Nat.add_le_add hp hq) _
        _ ≤ (l^2+r^2)+4*(l+1)+2*r*(l+2) := Nat.le_add_right _ _
        _ = ((l+1)+(r+1))^2 := by ring

theorem binary_bound (tag : Encoding.Token) {a b : Word} {p q : Nat}
    (ha : WithinBound a p) (hb : WithinBound b q) :
    WithinBound (tag :: (a ++ b)) (p+q+a.length) := by
  constructor
  · simp
  · simpa using join_inequality a.length b.length p q ha.1 hb.1 ha.2 hb.2

theorem formula_bound {n : Nat} (A : Original.Syntax n) :
    WithinBound (Encoding.encodeFormula A) (formulaCopies A) := by
  induction A with
  | eq s t => exact binary_bound .eq (term_bound s) (term_bound t)
  | neg a ih => exact unary_bound .neg ih
  | conj a b ih jh => exact binary_bound .conj ih jh
  | disj a b ih jh => exact binary_bound .disj ih jh
  | imp a b ih jh => exact binary_bound .imp ih jh
  | iff a b ih jh => exact binary_bound .iff ih jh
  | ex a ih => exact unary_bound .ex ih
  | all a ih => exact unary_bound .all ih

theorem formula_length_limit {n : Nat} (A : Original.Syntax n) :
    formulaCopies A ≤ ((Encoding.encodeFormula A).length-1)^2 / 4 := by
  have h := (formula_bound A).2
  omega

theorem equality_attains (n k : Nat) :
    ∃ t : Term n, (Encoding.encodeFormula (.eq t .zero)).length = k+3 ∧
      formulaCopies (.eq t .zero) = (k+2)^2 / 4 := by
  obtain ⟨t, ht, hc⟩ := sharp_each_length n (k+1) (Nat.zero_lt_succ _)
  have hc' : appendCopies t = k^2 / 4 := by simpa using hc
  refine ⟨t, ?_, ?_⟩
  · simp [Encoding.encodeFormula, Encoding.encodeTerm, ht]
  · simp only [formulaCopies, appendCopies, ht, hc', Nat.add_zero]
    have he : (k+2)^2 = k^2 + 4*(k+1) := by ring
    omega

theorem exact_worst {n L c : Nat} (hL : 3 ≤ L) :
    (∀ A : Original.Syntax n, (Encoding.encodeFormula A).length = L → formulaCopies A ≤ c) ↔
      (L-1)^2 / 4 ≤ c := by
  constructor
  · intro h
    obtain ⟨t, ht, hc⟩ := equality_attains n (L-3)
    have he : L-3+3 = L := by omega
    have hk : L-3+2 = L-1 := by omega
    have hd := h (.eq t .zero) (ht.trans he)
    rwa [hc, hk] at hd
  · intro h A ha
    have hb := formula_length_limit A
    rw [ha] at hb
    exact hb.trans h

def packFormula {n : Nat} (m : Method) (A : Original.Syntax n) : Nat × Nat :=
  let v := match m with
    | .append => directFormula A
    | .suffix => formulaOnto A []
  (ComputabilityFoundation.pack v.1, v.2)

theorem pack_formula_spec {n : Nat} (m : Method) (A : Original.Syntax n) :
    packFormula m A = (Numeric.formulaCode A,
      (Encoding.encodeFormula A).length + surcharge m (formulaCopies A)) := by
  cases m <;> simp [packFormula, Numeric.formulaCode, direct_formula_spec, onto_formula_spec, surcharge]

/-- Formulas in witness fields may have a different scope from the conclusion. -/
inductive Field where
  | number (v : Nat)
  | formula {n : Nat} (A : Original.Syntax n)

def encodeFields (m : Method) : List Field → List Nat × Nat
  | [] => ([], 0)
  | .number k :: fs =>
    let v := encodeFields m fs
    (k :: v.1, v.2)
  | .formula A :: fs =>
    let x := packFormula m A
    let v := encodeFields m fs
    (x.1 :: v.1, x.2+v.2)

def fieldMass (w : {n : Nat} → Original.Syntax n → Nat) : List Field → Nat
  | [] => 0
  | .number _ :: fs => fieldMass w fs
  | .formula A :: fs => w A + fieldMass w fs

def fieldCode : Field → Nat
  | .number k => k
  | .formula A => Numeric.formulaCode A

def wordSize {n : Nat} (A : Original.Syntax n) : Nat := (Encoding.encodeFormula A).length

theorem fields_spec (m : Method) (fs : List Field) :
    encodeFields m fs = (fs.map fieldCode, fieldMass (@wordSize) fs +
      surcharge m (fieldMass (@formulaCopies) fs)) := by
  induction fs with
  | nil => cases m <;> rfl
  | cons f fs ih =>
    cases f <;> cases m <;>
      simp_all [encodeFields, pack_formula_spec, fieldCode, fieldMass, wordSize, surcharge,
        Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

def logicalSlots {n : Nat} : LogicalWitness n → List Field
  | .k a b => [.number 0, .formula a, .formula b]
  | .s a b c => [.number 1, .formula a, .formula b, .formula c]
  | .classicalRule a b => [.number 2, .formula a, .formula b]
  | .instantiate a t => [.number 3, .formula a, .formula (.eq t .zero)]
  | .freshImplication a b => [.number 4, .formula a, .formula b]
  | .equalityReflexivity => [.number 5]
  | .equalityReplacement a i j => [.number 6, .formula a, .number i.val, .number j.val]

def arithmeticSlots : ArithmeticWitness → List Field
  | .p1 => [.number 0]
  | .p2 => [.number 1]
  | .p3 => [.number 2]
  | .p4 => [.number 3]
  | .p5 => [.number 4]
  | .p8 n a => [.number 5, .number n, .formula a]

theorem logical_codes {n : Nat} (w : LogicalWitness n) :
    (logicalSlots w).map fieldCode = Numeric.logicalFields w := by cases w <;> rfl

theorem arithmetic_codes (w : ArithmeticWitness) :
    (arithmeticSlots w).map fieldCode = Numeric.arithmeticFields w := by cases w <;> rfl

def fieldTotal (weight : {n : Nat} → Original.Syntax n → Nat) : {n : Nat} → Certificate n → Nat
  | _, .arithmetic w => fieldMass weight (arithmeticSlots w)
  | _, .logical w => fieldMass weight (logicalSlots w)
  | _, .ug p => fieldTotal weight p
  | _, .mp a b p q => weight a + weight b + fieldTotal weight p + fieldTotal weight q

def proofWords (m : Method) : {n : Nat} → Certificate n → List Nat × Nat
  | _, .arithmetic w =>
    let fs := encodeFields m (arithmeticSlots w)
    ([0, Numeric.packFields fs.1], fs.2)
  | _, .logical w =>
    let fs := encodeFields m (logicalSlots w)
    ([1, Numeric.packFields fs.1], fs.2)
  | _, .ug p =>
    let u := proofWords m p
    (3 :: u.1, u.2)
  | _, .mp a b p q =>
    let x := packFormula m a
    let y := packFormula m b
    let l := proofWords m p
    let r := proofWords m q
    (2 :: x.1 :: y.1 :: (l.1 ++ r.1), x.2+y.2+l.2+r.2)

theorem proof_words_spec {n : Nat} (m : Method) (c : Certificate n) :
    proofWords m c = (Numeric.encodeList c,
      fieldTotal (@wordSize) c + surcharge m (fieldTotal (@formulaCopies) c)) := by
  induction c with
  | arithmetic w =>
    simp [proofWords, Numeric.encodeList, fields_spec, arithmetic_codes, Numeric.arithmeticCode, fieldTotal]
  | logical w =>
    simp [proofWords, Numeric.encodeList, fields_spec, logical_codes, Numeric.logicalCode, fieldTotal]
  | ug p ih => simp only [proofWords, Numeric.encodeList, ih, fieldTotal]
  | mp A B p q hp hq =>
    cases m <;> simp_all [proofWords, Numeric.encodeList, pack_formula_spec, fieldTotal, wordSize,
      surcharge, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def packedProof {n : Nat} (m : Method) (c : Certificate n) : Nat × Nat :=
  let v := proofWords m c
  (Numeric.packFields v.1, v.2)

theorem packed_spec {n : Nat} (m : Method) (c : Certificate n) :
    packedProof m c = (Numeric.encode c,
      fieldTotal (@wordSize) c + surcharge m (fieldTotal (@formulaCopies) c)) := by
  simp [packedProof, proof_words_spec, Numeric.encode]

theorem canonical_decode {n : Nat} (m : Method) (c : Certificate n) :
    Numeric.decode n (packedProof m c).1 = some c := by
  rw [packed_spec]
  exact Numeric.decode_encode c

theorem proof_saving {n : Nat} (c : Certificate n) :
    (packedProof .append c).2 = (packedProof .suffix c).2 + fieldTotal (@formulaCopies) c := by
  simp [packed_spec, surcharge]

theorem checker_answer {n : Nat} (A : Original.Syntax n) (c : Certificate n) (m : Method) :
    ProofSearch.accept (n, (packFormula m A).1) (packedProof m c).1 =
      ProofSearch.accept (n, Numeric.formulaCode A) (Numeric.encode c) := by
  rw [pack_formula_spec, packed_spec]

end YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction.Formulas
