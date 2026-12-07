module

public import PsProofCertificates
public import ComputabilityFoundation

/-!
Explicit natural-number codes for finite Ps certificates. Syntax fields use
the existing token encoding. Rule tags, scopes, and proof trees are ordinary
data. Decoding is total, with length-bounded recursion and canonicality checks.
This module proves correspondence with the existing calculus, not completeness
for arithmetic truth. Computable/Primrec classification of the whole checker
and complexity bounds remain separate obligations. Awaiting local Lean audit.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace YuTong.Presburger
namespace PsCertificates
namespace Numeric

/-- The existing finite-alphabet formula encoding, packed as a natural. -/
def formulaCode {n : ℕ} (A : Original.Syntax n) : ℕ :=
  ComputabilityFoundation.pack (Encoding.encodeFormula A)

def formulaDecode (n k : ℕ) : Option (Original.Syntax n) :=
  (ComputabilityFoundation.unpack k).bind (Encoding.decode n)

theorem formulaDecode_code {n : ℕ} (A : Original.Syntax n) :
    formulaDecode n (formulaCode A) = some A := by
  simp [formulaDecode, formulaCode, ComputabilityFoundation.unpack_pack, Encoding.decode_encode]

/-- Terms are stored using the formula wrapper t = 0. -/
def termCode {n : ℕ} (t : Term n) : ℕ := formulaCode (.eq t .zero)

def termDecode (n k : ℕ) : Option (Term n) := do
  let A ← formulaDecode n k
  match A with
  | .eq t .zero => some t
  | _ => none

theorem termDecode_code {n : ℕ} (t : Term n) :
    termDecode n (termCode t) = some t := by
  simp [termDecode, termCode, formulaDecode_code]

def finDecode (n k : ℕ) : Option (Fin n) :=
  if h : k < n then some ⟨k, h⟩ else none

theorem finDecode_val {n : ℕ} (i : Fin n) : finDecode n i.val = some i := by
  simp [finDecode, i.isLt]

/-- Explicit witness tags 0 through 6, followed by their fields. -/
def logicalFields {n : ℕ} : LogicalWitness n → List ℕ
  | .k A B => [0, formulaCode A, formulaCode B]
  | .s A B C => [1, formulaCode A, formulaCode B, formulaCode C]
  | .classicalRule A B => [2, formulaCode A, formulaCode B]
  | .instantiate A t => [3, formulaCode A, termCode t]
  | .freshImplication A B => [4, formulaCode A, formulaCode B]
  | .equalityReflexivity => [5]
  | .equalityReplacement A i j => [6, formulaCode A, i.val, j.val]

def logicalFromFields (n : ℕ) : List ℕ → Option (LogicalWitness n)
  | [0, a, b] => do
      let A ← formulaDecode n a
      let B ← formulaDecode n b
      pure (.k A B)
  | [1, a, b, c] => do
      let A ← formulaDecode n a
      let B ← formulaDecode n b
      let C ← formulaDecode n c
      pure (.s A B C)
  | [2, a, b] => do
      let A ← formulaDecode n a
      let B ← formulaDecode n b
      pure (.classicalRule A B)
  | [3, a, t] => do
      let A ← formulaDecode (n + 1) a
      let u ← termDecode n t
      pure (.instantiate A u)
  | [4, a, b] => do
      let A ← formulaDecode n a
      let B ← formulaDecode (n + 1) b
      pure (.freshImplication A B)
  | [5] => some .equalityReflexivity
  | [6, a, i, j] => do
      let A ← formulaDecode (n + 1) a
      let x ← finDecode n i
      let y ← finDecode n j
      pure (.equalityReplacement A x y)
  | _ => none

theorem logicalFromFields_fields {n : ℕ} (w : LogicalWitness n) :
    logicalFromFields n (logicalFields w) = some w := by
  cases w <;> simp [logicalFields, logicalFromFields, formulaDecode_code,
    termDecode_code, finDecode_val]

def arithmeticFields : ArithmeticWitness → List ℕ
  | .p1 => [0]
  | .p2 => [1]
  | .p3 => [2]
  | .p4 => [3]
  | .p5 => [4]
  | .p8 n A => [5, n, formulaCode A]

def arithmeticFromFields : List ℕ → Option ArithmeticWitness
  | [0] => some .p1
  | [1] => some .p2
  | [2] => some .p3
  | [3] => some .p4
  | [4] => some .p5
  | [5, n, a] => do
      let A ← formulaDecode (n + 1) a
      pure (.p8 n A)
  | _ => none

theorem arithmeticFromFields_fields (w : ArithmeticWitness) :
    arithmeticFromFields (arithmeticFields w) = some w := by
  cases w <;> simp [arithmeticFields, arithmeticFromFields, formulaDecode_code]

def packFields (xs : List ℕ) : ℕ := Encodable.encode xs

def unpackFields (k : ℕ) : Option (List ℕ) := Encodable.decode k

theorem unpackFields_pack (xs : List ℕ) : unpackFields (packFields xs) = some xs :=
  Encodable.encodek xs

theorem packFields_injective : Function.Injective packFields := by
  intro xs ys h
  have he := congrArg unpackFields h
  simpa only [unpackFields_pack, Option.some.injEq] using he

/-- These classify only the list packing operations, not the proof checker. -/
theorem packFields_primrec : Primrec packFields := Primrec.encode

theorem unpackFields_primrec : Primrec unpackFields := Primrec.decode

def logicalCode {n : ℕ} (w : LogicalWitness n) : ℕ := packFields (logicalFields w)

def logicalDecode (n k : ℕ) : Option (LogicalWitness n) :=
  (unpackFields k).bind (logicalFromFields n)

theorem logicalDecode_code {n : ℕ} (w : LogicalWitness n) :
    logicalDecode n (logicalCode w) = some w := by
  simp [logicalDecode, logicalCode, unpackFields_pack, logicalFromFields_fields]

def arithmeticCode (w : ArithmeticWitness) : ℕ := packFields (arithmeticFields w)

def arithmeticDecode (k : ℕ) : Option ArithmeticWitness :=
  (unpackFields k).bind arithmeticFromFields

theorem arithmeticDecode_code (w : ArithmeticWitness) :
    arithmeticDecode (arithmeticCode w) = some w := by
  simp [arithmeticDecode, arithmeticCode, unpackFields_pack, arithmeticFromFields_fields]

/-- Prefix encoding of a proof tree: 0 arithmetic, 1 logical, 2 mp, 3 ug. -/
def encodeList : {n : ℕ} → Certificate n → List ℕ
  | _, .arithmetic w => [0, arithmeticCode w]
  | _, .logical w => [1, logicalCode w]
  | _, .mp A B p q => 2 :: formulaCode A :: formulaCode B :: (encodeList p ++ encodeList q)
  | _, .ug p => 3 :: encodeList p

/-- Fuel is a recursion-depth budget. Every tree node uses at least one word. -/
def parse : ℕ → (n : ℕ) → List ℕ → Option (Certificate n × List ℕ)
  | 0, _, _ => none
  | fuel + 1, n, xs =>
    match xs with
    | 0 :: w :: rest => do
        let a ← arithmeticDecode w
        pure (.arithmetic a, rest)
    | 1 :: w :: rest => do
        let a ← logicalDecode n w
        pure (.logical a, rest)
    | 2 :: a :: b :: rest => do
        let A ← formulaDecode n a
        let B ← formulaDecode n b
        let (p, tail) ← parse fuel n rest
        let (q, tail') ← parse fuel n tail
        pure (.mp A B p q, tail')
    | 3 :: rest => do
        let (p, tail) ← parse fuel (n + 1) rest
        pure (.ug p, tail)
    | _ => none

theorem nodes_le_length {n : ℕ} (c : Certificate n) :
    nodes c ≤ (encodeList c).length := by
  induction c <;> simp_all [nodes, encodeList] <;> omega

/-- Arbitrary suffixes are preserved by parsing an encoded tree. -/
theorem parse_encode {n : ℕ} (c : Certificate n) (fuel : ℕ) (rest : List ℕ)
    (hf : nodes c ≤ fuel) :
    parse fuel n (encodeList c ++ rest) = some (c, rest) := by
  induction c generalizing fuel rest with
  | arithmetic w =>
      cases fuel with
      | zero => simp [nodes] at hf
      | succ fuel => simp [encodeList, parse, arithmeticDecode_code]
  | logical w =>
      cases fuel with
      | zero => simp [nodes] at hf
      | succ fuel => simp [encodeList, parse, logicalDecode_code]
  | mp A B p q ihp ihq =>
      cases fuel with
      | zero => simp [nodes] at hf
      | succ fuel =>
          have hp : nodes p ≤ fuel := by simp only [nodes] at hf; omega
          have hq : nodes q ≤ fuel := by simp only [nodes] at hf; omega
          simp [encodeList, parse, List.append_assoc, formulaDecode_code,
            ihp fuel (encodeList q ++ rest) hp, ihq fuel rest hq]
  | ug p ih =>
      cases fuel with
      | zero => simp [nodes] at hf
      | succ fuel =>
          have hp : nodes p ≤ fuel := by simp only [nodes] at hf; omega
          simp [encodeList, parse, ih fuel rest hp]

/-- Require both complete consumption and exact canonical re-encoding. -/
def decodeList (n : ℕ) (xs : List ℕ) : Option (Certificate n) :=
  match parse xs.length n xs with
  | some (c, []) => if encodeList c = xs then some c else none
  | _ => none

theorem decodeList_encode {n : ℕ} (c : Certificate n) :
    decodeList n (encodeList c) = some c := by
  have h := parse_encode c (encodeList c).length [] (nodes_le_length c)
  simp only [List.append_nil] at h
  simp [decodeList, h]

theorem decodeList_sound (n : ℕ) (xs : List ℕ) (c : Certificate n)
    (h : decodeList n xs = some c) : encodeList c = xs := by
  cases hp : parse xs.length n xs with
  | none => simp [decodeList, hp] at h
  | some p =>
      rcases p with ⟨d, rest⟩
      cases rest with
      | nil =>
          by_cases he : encodeList d = xs
          · have hd : d = c := by simpa [decodeList, hp, he] using h
            subst c
            exact he
          · simp [decodeList, hp, he] at h
      | cons x rest => simp [decodeList, hp] at h

theorem encodeList_injective (n : ℕ) : Function.Injective (@encodeList n) := by
  intro c d h
  have he := congrArg (decodeList n) h
  simpa only [decodeList_encode, Option.some.injEq] using he

def encode {n : ℕ} (c : Certificate n) : ℕ := packFields (encodeList c)

/-- Scope is an explicit input; ug increases it inside the decoder. -/
def decode (n k : ℕ) : Option (Certificate n) := do
  let xs ← unpackFields k
  let c ← decodeList n xs
  if encode c = k then some c else none

theorem decode_encode {n : ℕ} (c : Certificate n) : decode n (encode c) = some c := by
  simp [decode, encode, unpackFields_pack, decodeList_encode]

theorem decode_sound (n k : ℕ) (c : Certificate n)
    (h : decode n k = some c) : encode c = k := by
  cases hx : unpackFields k with
  | none => simp [decode, hx] at h
  | some xs =>
      cases hd : decodeList n xs with
      | none => simp [decode, hx, hd] at h
      | some d =>
          by_cases he : encode d = k
          · have hc : d = c := by simpa [decode, hx, hd, he] using h
            subst c
            exact he
          · simp [decode, hx, hd, he] at h

theorem encode_injective (n : ℕ) : Function.Injective (@encode n) := by
  intro c d h
  have he := congrArg (decode n) h
  simpa only [decode_encode, Option.some.injEq] using he

theorem decode_some_iff (n k : ℕ) (c : Certificate n) :
    decode n k = some c ↔ encode c = k := by
  constructor
  · exact decode_sound n k c
  · intro h
    rw [← h]
    exact decode_encode c

def wellFormed (n k : ℕ) : Bool := (decode n k).isSome

theorem wellFormed_correct (n k : ℕ) :
    wellFormed n k = true ↔ ∃ c : Certificate n, encode c = k := by
  cases hd : decode n k with
  | none =>
      simp only [wellFormed, hd, Option.isSome]
      constructor
      · intro h; cases h
      · rintro ⟨c, hc⟩
        have he := (decode_some_iff n k c).mpr hc
        rw [hd] at he
        cases he
  | some c =>
      have hc := decode_sound n k c hd
      simp [wellFormed, hd, show ∃ d : Certificate n, encode d = k from ⟨c, hc⟩]

/-- Numeric certificate input, with typed syntax output. -/
def checkCode (n k : ℕ) : Option (Original.Syntax n) :=
  (decode n k).bind PsCertificates.check

theorem checkCode_encode {n : ℕ} (c : Certificate n) :
    checkCode n (encode c) = PsCertificates.check c := by
  simp [checkCode, decode_encode]

theorem checkCode_sound {n k : ℕ} {A : Original.Syntax n}
    (h : checkCode n k = some A) : PsCalculus.Derives PsCalculus.PsTheory A := by
  cases hd : decode n k with
  | none => simp [checkCode, hd] at h
  | some c =>
      exact PsCertificates.check_sound c (by simpa [checkCode, hd] using h)

theorem checkCode_complete {n : ℕ} {A : Original.Syntax n}
    (h : PsCalculus.Derives PsCalculus.PsTheory A) : ∃ k, checkCode n k = some A := by
  rcases PsCertificates.check_complete h with ⟨c, hc⟩
  exact ⟨encode c, (checkCode_encode c).trans hc⟩

/-- Both inputs and the Boolean output are numeric data; invalid syntax fails. -/
def verifyCode (n formulaNumber proofNumber : ℕ) : Bool :=
  match formulaDecode n formulaNumber with
  | none => false
  | some A => resultMatches (checkCode n proofNumber) (PsCalculus.expand A)

theorem verifyCode_on_formula {n : ℕ} (A : Original.Syntax n) (k : ℕ) :
    verifyCode n (formulaCode A) k = true ↔
      checkCode n k = some (PsCalculus.expand A) := by
  simp [verifyCode, formulaDecode_code, resultMatches_correct]

theorem verifyCode_on_encodings {n : ℕ} (A : Original.Syntax n) (c : Certificate n) :
    verifyCode n (formulaCode A) (encode c) = PsCertificates.verify A c := by
  simp [verifyCode, formulaDecode_code, checkCode_encode, PsCertificates.verify]

theorem numeric_iff_provable {n : ℕ} (A : Original.Syntax n) :
    (∃ k, verifyCode n (formulaCode A) k = true) ↔
      PsCalculus.Provable PsCalculus.PsTheory A := by
  constructor
  · rintro ⟨k, hk⟩
    exact checkCode_sound ((verifyCode_on_formula A k).mp hk)
  · intro h
    rcases checkCode_complete h with ⟨k, hk⟩
    exact ⟨k, (verifyCode_on_formula A k).mpr hk⟩

theorem numeric_iff_named {n : ℕ} (A : Original.Syntax n) :
    (∃ k, verifyCode n (formulaCode A) k = true) ↔
      PsNamed.NamedProvable PsNamed.NamedPsTheory (PsNamed.canonicalReify A) :=
  (numeric_iff_provable A).trans (PsOpenAxioms.ps_named_iff_all_scopes A)

theorem numeric_iff_openPs {n : ℕ} (A : Original.Syntax n) :
    (∃ k, verifyCode n (formulaCode A) k = true) ↔
      PsCalculus.Provable PsNamed.OpenPsTheory A :=
  (numeric_iff_provable A).trans (PsOpenAxioms.ps_open_iff_all_scopes A)

theorem numeric_standard_sound {n k : ℕ} {A : Original.Syntax n}
    (h : verifyCode n (formulaCode A) k = true) : PsLogic.Valid A :=
  PsCalculus.ps_sound ((numeric_iff_provable A).mp ⟨k, h⟩)

theorem malformed_certificate_rejected (n f k : ℕ) (h : decode n k = none) :
    verifyCode n f k = false := by
  cases hf : formulaDecode n f <;> simp [verifyCode, hf, checkCode, h, resultMatches]

theorem malformed_formula_rejected (n f k : ℕ) (h : formulaDecode n f = none) :
    verifyCode n f k = false := by simp [verifyCode, h]

theorem empty_list_rejected (n : ℕ) : decodeList n [] = none := rfl

theorem unknown_tag_rejected (n : ℕ) : decodeList n [4] = none := rfl

theorem truncated_arithmetic_rejected (n : ℕ) : decodeList n [0] = none := rfl

theorem trailing_data_rejected (n : ℕ) :
    decodeList n ([1, logicalCode (LogicalWitness.equalityReflexivity (n := n))] ++ [4]) = none := by
  simp [decodeList, parse, logicalDecode_code]

theorem out_of_scope_index_rejected (n : ℕ) : finDecode n n = none := by
  simp [finDecode]

theorem numeric_reflexivity_accepted (n : ℕ) :
    verifyCode n (formulaCode (reflexivityFormula n)) (encode (reflexivityCertificate n)) = true := by
  rw [verifyCode_on_encodings]
  exact reflexivity_accepted n

theorem numeric_mp_accepted (n : ℕ) :
    verifyCode n (formulaCode (.imp (reflexivityFormula n) (reflexivityFormula n)))
      (encode (mpExample n)) = true := by
  rw [verifyCode_on_encodings]
  exact mp_example_accepted n

theorem numeric_vacuous_induction_rejected :
    checkCode 0 (encode (Certificate.arithmetic (n := 0) (.p8 0 (.eq .zero .zero)))) = none := by
  rw [checkCode_encode]
  exact vacuous_induction_rejected

theorem false_sentence_has_no_numeric_certificate :
    ¬ ∃ k, verifyCode 0 (formulaCode (n := 0) (.eq (.succ .zero) .zero)) k = true := by
  intro h
  exact PsCalculus.successor_zero_not_provable ((numeric_iff_provable _).mp h)

end Numeric
end PsCertificates
end YuTong.Presburger
