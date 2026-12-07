module

public import FormulaEncoding

/-!
Computability foundation for the alternative Presburger algorithm.

This module uses Mathlib's Primrec and Computable, not a substitute notion
defined in terms of arbitrary Lean execution. The primitive-recursion proofs
below cover token/list coding and the existing unary variable-index encoder.
The final natural-number checker has a semantic correctness theorem, but its
computability is NOT proved here. Parser and elimination computability remain
separate work. This source awaits compilation against the pinned toolchain.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.ComputabilityFoundation

def tokenToFin : Encoding.Token → Fin 14
  | .zero => 0
  | .var => 1
  | .indexStep => 2
  | .indexEnd => 3
  | .succ => 4
  | .add => 5
  | .eq => 6
  | .neg => 7
  | .conj => 8
  | .disj => 9
  | .imp => 10
  | .iff => 11
  | .ex => 12
  | .all => 13

def tokenFromFin (i : Fin 14) : Encoding.Token :=
  match i.val with
  | 0 => .zero
  | 1 => .var
  | 2 => .indexStep
  | 3 => .indexEnd
  | 4 => .succ
  | 5 => .add
  | 6 => .eq
  | 7 => .neg
  | 8 => .conj
  | 9 => .disj
  | 10 => .imp
  | 11 => .iff
  | 12 => .ex
  | _ => .all

theorem tokenFromFin_toFin (t : Encoding.Token) :
    tokenFromFin (tokenToFin t) = t := by
  cases t <;> rfl

theorem tokenToFin_fromFin (i : Fin 14) :
    tokenToFin (tokenFromFin i) = i := by
  fin_cases i <;> rfl

def tokenEquiv : Encoding.Token ≃ Fin 14 where
  toFun := tokenToFin
  invFun := tokenFromFin
  left_inv := tokenFromFin_toFin
  right_inv := tokenToFin_fromFin

/-- A fixed, finite coding; no truth predicate is built into this instance. -/
instance tokenPrimcodable : Primcodable Encoding.Token :=
  Primcodable.ofEquiv (Fin 14) tokenEquiv

def pack (code : List Encoding.Token) : ℕ := Encodable.encode code

def unpack (number : ℕ) : Option (List Encoding.Token) :=
  Encodable.decode number

theorem unpack_pack (code : List Encoding.Token) :
    unpack (pack code) = some code := by
  exact Encodable.encodek code

theorem pack_injective : Function.Injective pack := by
  intro a b h
  have hd := congrArg unpack h
  simpa only [unpack_pack, Option.some.injEq] using hd

theorem pack_primrec : Primrec pack := by
  exact Primrec.encode

theorem unpack_primrec : Primrec unpack := by
  exact Primrec.decode

theorem pack_computable : Computable pack := pack_primrec.to_comp

theorem unpack_computable : Computable unpack := unpack_primrec.to_comp

theorem tokenListLength_primrec :
    Primrec (List.length : List Encoding.Token → ℕ) := by
  exact Primrec.list_length

theorem tokenListAppend_primrec :
    Primrec₂ (List.append : List Encoding.Token → List Encoding.Token → List Encoding.Token) := by
  exact Primrec.list_append

/-- Expose exactly the primitive recursion performed by the existing encoder. -/
theorem encodeIndex_eq_rec (i : ℕ) :
    Encoding.encodeIndex i =
      Nat.rec ([Encoding.Token.indexEnd])
        (fun _ rest => Encoding.Token.indexStep :: rest) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change Encoding.Token.indexStep :: Encoding.encodeIndex i =
      Encoding.Token.indexStep :: Nat.rec ([Encoding.Token.indexEnd])
        (fun _ rest => Encoding.Token.indexStep :: rest) i
    rw [ih]

/-- This is a computability result about a function in FormulaEncoding.lean. -/
theorem encodeIndex_primrec : Primrec Encoding.encodeIndex := by
  have hstep : Primrec₂ (fun (_ : ℕ) (rest : List Encoding.Token) =>
      Encoding.Token.indexStep :: rest) := by
    exact Primrec.list_cons.comp (Primrec.const Encoding.Token.indexStep) Primrec.snd
  have hrec : Primrec (fun i : ℕ =>
      Nat.rec (motive := fun _ => List Encoding.Token) [Encoding.Token.indexEnd]
        (fun _ rest => Encoding.Token.indexStep :: rest) i) :=
    Primrec.nat_rec₁ [Encoding.Token.indexEnd] hstep
  exact hrec.of_eq (fun i => (encodeIndex_eq_rec i).symm)

theorem encodeIndex_computable : Computable Encoding.encodeIndex :=
  encodeIndex_primrec.to_comp

def packIndex (i : ℕ) : ℕ := pack (Encoding.encodeIndex i)

theorem packIndex_primrec : Primrec packIndex := by
  exact pack_primrec.comp encodeIndex_primrec

theorem packIndex_computable : Computable packIndex := packIndex_primrec.to_comp

theorem unpack_packIndex (i : ℕ) :
    unpack (packIndex i) = some (Encoding.encodeIndex i) := by
  exact unpack_pack (Encoding.encodeIndex i)

/-- Semantic wrapper only: computability of checkEncoded remains to be proved. -/
def checkNumber (number : ℕ) : Bool :=
  match unpack number with
  | none => false
  | some code => if pack code = number then Encoding.checkEncoded code else false

/-- Truth is specified independently of the Boolean checker. -/
def NumberTrue (number : ℕ) : Prop :=
  ∃ code : List Encoding.Token,
    pack code = number ∧ Encoding.EncodedTrue code

theorem checkNumber_correct (number : ℕ) :
    checkNumber number = true ↔ NumberTrue number := by
  constructor
  · intro h
    cases hd : unpack number with
    | none => simp [checkNumber, hd] at h
    | some code =>
      by_cases hp : pack code = number
      · have hc : Encoding.checkEncoded code = true := by
          simpa [checkNumber, hd, hp] using h
        exact ⟨code, hp, (Encoding.checkEncoded_correct code).mp hc⟩
      · simp [checkNumber, hd, hp] at h
  · rintro ⟨code, hp, ht⟩
    subst number
    simpa [checkNumber, unpack_pack] using (Encoding.checkEncoded_correct code).mpr ht

theorem checkNumber_on_encoding (f : Original.Syntax 0) :
    checkNumber (pack (Encoding.encodeFormula f)) = Original.checkSentence f := by
  simp [checkNumber, unpack_pack, Encoding.checkEncoded_on_encoding]

theorem checkNumber_sentence_correct (f : Original.Syntax 0) :
    checkNumber (pack (Encoding.encodeFormula f)) = true ↔
      Original.eval f emptyEnv := by
  rw [checkNumber_on_encoding]
  exact Original.checkSentence_correct f

/-- A named future goal, not a theorem or an assumption used above. -/
def RemainingCheckerComputability : Prop := Computable Encoding.checkEncoded

end YuTong.Presburger.ComputabilityFoundation
