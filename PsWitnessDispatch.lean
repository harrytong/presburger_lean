module

public import PsAxiomConstruction

/-!
Primitive-recursive dispatch from the EXISTING packed axiom-witness codes.
Exact field counts are checked before the fixed-arity constructor is called.
All-input correspondence includes malformed lists, unknown tags, invalid
syntax and indices, and the P8 free-occurrence side condition. This module
does not yet classify traversal of whole certificate trees.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

namespace YuTong.Presburger
namespace PsCertificates
namespace WitnessDispatch

/-- Padding is used only behind an exact-length guard. -/
def headField (xs : List ℕ) : ℕ := List.casesOn xs 0 (fun a _ => a)

theorem headField_primrec : Primrec headField := by
  have hs : Primrec₂ (fun (_ : List ℕ) (p : ℕ × List ℕ) => p.1) :=
    Primrec.fst.comp Primrec.snd
  exact Primrec.list_casesOn Primrec.id (Primrec.const 0) hs

def field1 (xs : List ℕ) : ℕ := headField xs.tail
def field2 (xs : List ℕ) : ℕ := headField xs.tail.tail
def field3 (xs : List ℕ) : ℕ := headField xs.tail.tail.tail

theorem field1_primrec : Primrec field1 := headField_primrec.comp Primrec.list_tail
theorem field2_primrec : Primrec field2 := field1_primrec.comp Primrec.list_tail
theorem field3_primrec : Primrec field3 := field2_primrec.comp Primrec.list_tail

/-- Total field count, including the tag; zero denotes an unknown tag. -/
def logicalArity (tag : ℕ) : ℕ :=
  if tag = 0 then 3 else
  if tag = 1 then 4 else
  if tag = 2 then 3 else
  if tag = 3 then 3 else
  if tag = 4 then 3 else
  if tag = 5 then 1 else
  if tag = 6 then 4 else
  0

theorem logicalArity_primrec : Primrec logicalArity :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
    (Primrec.const 3) (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
    (Primrec.const 4) (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2))
    (Primrec.const 3) (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 3))
    (Primrec.const 3) (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 4))
    (Primrec.const 3) (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 5))
    (Primrec.const 1) (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 6))
    (Primrec.const 4) (Primrec.const 0)))))))

/-- Validate the original list format, then adapt to the constructor interface. -/
def logicalLayout (xs : List ℕ) : Option (AxiomConstruction.LogicalArgs) :=
  if xs.length = logicalArity (headField xs) then
    if logicalArity (headField xs) = 0 then none else some (headField xs, (field1 xs, (field2 xs, field3 xs)))
  else none

theorem logicalLayout_primrec : Primrec logicalLayout :=
  Primrec.ite (Primrec.eq.comp Primrec.list_length (logicalArity_primrec.comp headField_primrec))
    (Primrec.ite (Primrec.eq.comp (logicalArity_primrec.comp headField_primrec) (Primrec.const 0))
      (Primrec.const none) (Primrec.option_some.comp (headField_primrec.pair (field1_primrec.pair (field2_primrec.pair field3_primrec)))))
    (Primrec.const none)

/-- Total field count, including the tag; zero denotes an unknown tag. -/
def arithmeticArity (tag : ℕ) : ℕ :=
  if tag = 0 then 1 else
  if tag = 1 then 1 else
  if tag = 2 then 1 else
  if tag = 3 then 1 else
  if tag = 4 then 1 else
  if tag = 5 then 3 else
  0

theorem arithmeticArity_primrec : Primrec arithmeticArity :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
    (Primrec.const 1) (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
    (Primrec.const 1) (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2))
    (Primrec.const 1) (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 3))
    (Primrec.const 1) (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 4))
    (Primrec.const 1) (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 5))
    (Primrec.const 3) (Primrec.const 0))))))

/-- Validate the original list format, then adapt to the constructor interface. -/
def arithmeticLayout (xs : List ℕ) : Option (ℕ × (ℕ × ℕ)) :=
  if xs.length = arithmeticArity (headField xs) then
    if arithmeticArity (headField xs) = 0 then none else some (headField xs, (field1 xs, field2 xs))
  else none

theorem arithmeticLayout_primrec : Primrec arithmeticLayout :=
  Primrec.ite (Primrec.eq.comp Primrec.list_length (arithmeticArity_primrec.comp headField_primrec))
    (Primrec.ite (Primrec.eq.comp (arithmeticArity_primrec.comp headField_primrec) (Primrec.const 0))
      (Primrec.const none) (Primrec.option_some.comp (headField_primrec.pair (field1_primrec.pair field2_primrec))))
    (Primrec.const none)

/-- This identity is about all lists, not just lists produced by an encoder. -/
theorem logicalFromFields_layout (n : ℕ) (xs : List ℕ) :
    (logicalLayout xs).bind (AxiomConstruction.logicalWitnessAt n) =
      Numeric.logicalFromFields n xs := by
  rcases xs with _ | ⟨tag, xs⟩
  · rfl
  rcases tag with _ | (_ | (_ | (_ | (_ | (_ | (_ | tag))))))
  all_goals
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    all_goals
      simp [logicalLayout, logicalArity, headField, field1, field2, field3,
        Numeric.logicalFromFields, AxiomConstruction.logicalWitnessAt]

theorem arithmeticFromFields_layout (xs : List ℕ) :
    (arithmeticLayout xs).bind AxiomConstruction.arithmeticWitnessAt =
      Numeric.arithmeticFromFields xs := by
  have hmap {α β : Type} (f : α → β) (o : Option α) :
      o.map f = o.bind (fun a => some (f a)) := by
    cases o <;> rfl
  rcases xs with _ | ⟨tag, xs⟩
  · rfl
  rcases tag with _ | (_ | (_ | (_ | (_ | (_ | tag)))))
  all_goals
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    all_goals
      simp [arithmeticLayout, arithmeticArity, headField, field1, field2,
        Numeric.arithmeticFromFields, AxiomConstruction.arithmeticWitnessAt, hmap]

theorem logicalLayout_fields {n : ℕ} (w : LogicalWitness n) :
    logicalLayout (Numeric.logicalFields w) = some (AxiomConstruction.logicalArgs w) := by
  cases w <;> rfl

theorem arithmeticLayout_fields (w : ArithmeticWitness) :
    arithmeticLayout (Numeric.arithmeticFields w) = some (AxiomConstruction.arithmeticArgs w) := by
  cases w <;> rfl

def logicalFieldsNumber (n : ℕ) (xs : List ℕ) : Option ℕ :=
  (logicalLayout xs).bind (AxiomConstruction.logicalNumber n)

theorem logicalFieldsNumber_primrec : Primrec₂ logicalFieldsNumber := by
  have hs : Primrec₂ (fun (p : ℕ × List ℕ) (args : AxiomConstruction.LogicalArgs) =>
      AxiomConstruction.logicalNumber p.1 args) :=
    AxiomConstruction.logicalNumber_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind (logicalLayout_primrec.comp Primrec.snd) hs

def arithmeticFieldsNumber (scope : ℕ) (xs : List ℕ) : Option ℕ :=
  (arithmeticLayout xs).bind (AxiomConstruction.arithmeticNumber scope)

theorem arithmeticFieldsNumber_primrec : Primrec₂ arithmeticFieldsNumber := by
  have hs : Primrec₂ (fun (p : ℕ × List ℕ) (args : ℕ × (ℕ × ℕ)) =>
      AxiomConstruction.arithmeticNumber p.1 args) :=
    AxiomConstruction.arithmeticNumber_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind (arithmeticLayout_primrec.comp Primrec.snd) hs

theorem logicalFieldsNumber_eq (n : ℕ) (xs : List ℕ) :
    logicalFieldsNumber n xs = (Numeric.logicalFromFields n xs).map
      (fun w => Numeric.formulaCode (logicalFormula w)) := by
  rw [logicalFieldsNumber, ← logicalFromFields_layout]
  cases logicalLayout xs with
  | none => rfl
  | some p => exact AxiomConstruction.logicalNumber_eq n p

theorem arithmeticFieldsNumber_eq (scope : ℕ) (xs : List ℕ) :
    arithmeticFieldsNumber scope xs = (Numeric.arithmeticFromFields xs).bind
      (fun w => (check (Certificate.arithmetic (n := scope) w)).map Numeric.formulaCode) := by
  rw [arithmeticFieldsNumber, ← arithmeticFromFields_layout]
  cases arithmeticLayout xs with
  | none => rfl
  | some p => exact AxiomConstruction.arithmeticNumber_eq scope p

/-- The existing packed witness code, with scope supplied separately. -/
def logicalPacked (n k : ℕ) : Option ℕ :=
  (Numeric.unpackFields k).bind (logicalFieldsNumber n)

theorem logicalPacked_primrec : Primrec₂ logicalPacked := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (xs : List ℕ) => logicalFieldsNumber p.1 xs) :=
    logicalFieldsNumber_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind (Numeric.unpackFields_primrec.comp Primrec.snd) hs

/-- Arithmetic decoding is scope independent; construction embeds into scope. -/
def arithmeticPacked (scope k : ℕ) : Option ℕ :=
  (Numeric.unpackFields k).bind (arithmeticFieldsNumber scope)

theorem arithmeticPacked_primrec : Primrec₂ arithmeticPacked := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (xs : List ℕ) => arithmeticFieldsNumber p.1 xs) :=
    arithmeticFieldsNumber_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind (Numeric.unpackFields_primrec.comp Primrec.snd) hs

theorem logicalPacked_eq (n k : ℕ) :
    logicalPacked n k = (Numeric.logicalDecode n k).map
      (fun w => Numeric.formulaCode (logicalFormula w)) := by
  unfold logicalPacked Numeric.logicalDecode
  cases Numeric.unpackFields k with
  | none => rfl
  | some xs => exact logicalFieldsNumber_eq n xs

theorem arithmeticPacked_eq (scope k : ℕ) :
    arithmeticPacked scope k = (Numeric.arithmeticDecode k).bind
      (fun w => (check (Certificate.arithmetic (n := scope) w)).map Numeric.formulaCode) := by
  unfold arithmeticPacked Numeric.arithmeticDecode
  cases Numeric.unpackFields k with
  | none => rfl
  | some xs => exact arithmeticFieldsNumber_eq scope xs

theorem logicalPacked_check (n k : ℕ) :
    logicalPacked n k = (Numeric.logicalDecode n k).bind
      (fun w => (check (Certificate.logical w)).map Numeric.formulaCode) := by
  rw [logicalPacked_eq]
  cases Numeric.logicalDecode n k <;> rfl

theorem logicalPacked_code {n : ℕ} (w : LogicalWitness n) :
    logicalPacked n (Numeric.logicalCode w) = some (Numeric.formulaCode (logicalFormula w)) := by
  rw [logicalPacked_eq, Numeric.logicalDecode_code]
  rfl

theorem arithmeticPacked_code (scope : ℕ) (w : ArithmeticWitness) :
    arithmeticPacked scope (Numeric.arithmeticCode w) =
      (check (Certificate.arithmetic (n := scope) w)).map Numeric.formulaCode := by
  rw [arithmeticPacked_eq, Numeric.arithmeticDecode_code]
  rfl

theorem logicalPacked_pack (n : ℕ) (xs : List ℕ) :
    logicalPacked n (Numeric.packFields xs) = logicalFieldsNumber n xs := by
  rw [logicalPacked, Numeric.unpackFields_pack]
  rfl

theorem arithmeticPacked_pack (scope : ℕ) (xs : List ℕ) :
    arithmeticPacked scope (Numeric.packFields xs) = arithmeticFieldsNumber scope xs := by
  rw [arithmeticPacked, Numeric.unpackFields_pack]
  rfl

theorem logicalPacked_computable : Computable₂ logicalPacked := logicalPacked_primrec.to_comp
theorem arithmeticPacked_computable : Computable₂ arithmeticPacked := arithmeticPacked_primrec.to_comp

/-- Success characterizes an original decoded witness and its exact result. -/
theorem logicalPacked_some_iff (n k result : ℕ) :
    logicalPacked n k = some result ↔ ∃ w : LogicalWitness n,
      Numeric.logicalDecode n k = some w ∧ Numeric.formulaCode (logicalFormula w) = result := by
  rw [logicalPacked_eq]
  cases Numeric.logicalDecode n k <;> simp

theorem arithmeticPacked_some_iff (scope k result : ℕ) :
    arithmeticPacked scope k = some result ↔ ∃ w : ArithmeticWitness,
      Numeric.arithmeticDecode k = some w ∧ ∃ A : Original.Syntax scope,
        check (Certificate.arithmetic w) = some A ∧ Numeric.formulaCode A = result := by
  rw [arithmeticPacked_eq]
  cases Numeric.arithmeticDecode k with
  | none => simp
  | some w =>
      cases hc : check (Certificate.arithmetic (n := scope) w) <;> simp [hc]

theorem logicalPacked_sound (n k result : ℕ) (h : logicalPacked n k = some result) :
    ∃ A : Original.Syntax n, Numeric.formulaCode A = result ∧ PsCalculus.LogicalAxiom A := by
  obtain ⟨w, _, he⟩ := (logicalPacked_some_iff n k result).mp h
  exact ⟨logicalFormula w, he, logicalFormula_axiom w⟩

theorem arithmeticPacked_sound (scope k result : ℕ)
    (h : arithmeticPacked scope k = some result) :
    ∃ A : Original.Syntax scope, Numeric.formulaCode A = result ∧
      PsCalculus.Derives PsCalculus.PsTheory A := by
  obtain ⟨w, _, A, hc, he⟩ := (arithmeticPacked_some_iff scope k result).mp h
  exact ⟨A, he, check_sound _ hc⟩

theorem logicalPacked_is_axiom {n : ℕ} (k : ℕ) (A : Original.Syntax n)
    (h : logicalPacked n k = some (Numeric.formulaCode A)) : PsCalculus.LogicalAxiom A := by
  obtain ⟨B, he, hb⟩ := logicalPacked_sound n k (Numeric.formulaCode A) h
  have hab : B = A := Computation.formulaCode_injective n he
  simpa only [hab] using hb

theorem arithmeticPacked_derives {n : ℕ} (k : ℕ) (A : Original.Syntax n)
    (h : arithmeticPacked n k = some (Numeric.formulaCode A)) :
    PsCalculus.Derives PsCalculus.PsTheory A := by
  obtain ⟨B, he, hb⟩ := arithmeticPacked_sound n k (Numeric.formulaCode A) h
  have hab : B = A := Computation.formulaCode_injective n he
  simpa only [hab] using hb

theorem arithmeticPacked_standard_sound {n : ℕ} (k : ℕ) (A : Original.Syntax n)
    (h : arithmeticPacked n k = some (Numeric.formulaCode A)) : PsLogic.Valid A :=
  PsCalculus.derives_sound PsCalculus.psTheory_valid (arithmeticPacked_derives k A h)

theorem logicalPacked_decode_failure (n k : ℕ) (h : Numeric.logicalDecode n k = none) :
    logicalPacked n k = none := by rw [logicalPacked_eq, h]; rfl

theorem arithmeticPacked_decode_failure (scope k : ℕ) (h : Numeric.arithmeticDecode k = none) :
    arithmeticPacked scope k = none := by rw [arithmeticPacked_eq, h]; rfl

theorem logicalPacked_unpack_failure (n k : ℕ) (h : Numeric.unpackFields k = none) :
    logicalPacked n k = none := by rw [logicalPacked, h]; rfl

theorem arithmeticPacked_unpack_failure (scope k : ℕ) (h : Numeric.unpackFields k = none) :
    arithmeticPacked scope k = none := by rw [arithmeticPacked, h]; rfl

theorem logicalFieldsNumber_bad_length (n : ℕ) (xs : List ℕ)
    (h : xs.length ≠ logicalArity (headField xs)) : logicalFieldsNumber n xs = none := by
  simp [logicalFieldsNumber, logicalLayout, h]

theorem arithmeticFieldsNumber_bad_length (scope : ℕ) (xs : List ℕ)
    (h : xs.length ≠ arithmeticArity (headField xs)) : arithmeticFieldsNumber scope xs = none := by
  simp [arithmeticFieldsNumber, arithmeticLayout, h]

theorem logicalPacked_bad_length (n : ℕ) (xs : List ℕ)
    (h : xs.length ≠ logicalArity (headField xs)) : logicalPacked n (Numeric.packFields xs) = none := by
  rw [logicalPacked_pack]
  exact logicalFieldsNumber_bad_length n xs h

theorem arithmeticPacked_bad_length (scope : ℕ) (xs : List ℕ)
    (h : xs.length ≠ arithmeticArity (headField xs)) : arithmeticPacked scope (Numeric.packFields xs) = none := by
  rw [arithmeticPacked_pack]
  exact arithmeticFieldsNumber_bad_length scope xs h

theorem logicalArity_unknown (tag : ℕ) (h : 7 ≤ tag) : logicalArity tag = 0 := by
  have h0 : tag ≠ 0 := by omega
  have h1 : tag ≠ 1 := by omega
  have h2 : tag ≠ 2 := by omega
  have h3 : tag ≠ 3 := by omega
  have h4 : tag ≠ 4 := by omega
  have h5 : tag ≠ 5 := by omega
  have h6 : tag ≠ 6 := by omega
  simp [logicalArity, h0, h1, h2, h3, h4, h5, h6]

theorem logicalPacked_unknown (scope tag : ℕ) (xs : List ℕ) (h : 7 ≤ tag) :
    logicalPacked scope (Numeric.packFields (tag :: xs)) = none := by
  rw [logicalPacked_pack]
  simp [logicalFieldsNumber, logicalLayout, headField, logicalArity_unknown tag h]

theorem arithmeticArity_unknown (tag : ℕ) (h : 6 ≤ tag) : arithmeticArity tag = 0 := by
  have h0 : tag ≠ 0 := by omega
  have h1 : tag ≠ 1 := by omega
  have h2 : tag ≠ 2 := by omega
  have h3 : tag ≠ 3 := by omega
  have h4 : tag ≠ 4 := by omega
  have h5 : tag ≠ 5 := by omega
  simp [arithmeticArity, h0, h1, h2, h3, h4, h5]

theorem arithmeticPacked_unknown (scope tag : ℕ) (xs : List ℕ) (h : 6 ≤ tag) :
    arithmeticPacked scope (Numeric.packFields (tag :: xs)) = none := by
  rw [arithmeticPacked_pack]
  simp [arithmeticFieldsNumber, arithmeticLayout, headField, arithmeticArity_unknown tag h]

/-- Missing fields are rejected, even when a padded tuple would be accepted. -/
theorem logical_missing_fields (n : ℕ) : logicalPacked n (Numeric.packFields [0]) = none := by
  rw [logicalPacked_pack]
  rfl

theorem reflexivity_extra_field (n a : ℕ) : logicalPacked n (Numeric.packFields [5, a]) = none := by
  rw [logicalPacked_pack]
  rfl

theorem arithmetic_extra_field (scope a : ℕ) : arithmeticPacked scope (Numeric.packFields [0, a]) = none := by
  rw [arithmeticPacked_pack]
  rfl

theorem p8_missing_body (scope n : ℕ) : arithmeticPacked scope (Numeric.packFields [5, n]) = none := by
  rw [arithmeticPacked_pack]
  rfl

theorem logical_empty (n : ℕ) : logicalPacked n (Numeric.packFields []) = none := by
  rw [logicalPacked_pack]
  rfl

theorem arithmetic_empty (scope : ℕ) : arithmeticPacked scope (Numeric.packFields []) = none := by
  rw [arithmeticPacked_pack]
  rfl

theorem logicalPacked_reflexivity (n : ℕ) :
    logicalPacked n (Numeric.packFields [5]) = some AxiomConstruction.reflexivityNumber := by
  rw [logicalPacked_pack]
  rfl

theorem replacement_zero_scope (a i j : ℕ) :
    logicalPacked 0 (Numeric.packFields [6, a, i, j]) = none := by
  rw [logicalPacked_pack]
  change AxiomConstruction.replacementNumber 0 (a, (i, j)) = none
  exact AxiomConstruction.replacementNumber_zero_scope a i j

theorem replacement_invalid_left (n a i j : ℕ) (h : n ≤ i) :
    logicalPacked n (Numeric.packFields [6, a, i, j]) = none := by
  rw [logicalPacked_pack]
  change AxiomConstruction.replacementNumber n (a, (i, j)) = none
  exact AxiomConstruction.replacementNumber_invalid_left n a i j h

theorem replacement_invalid_right (n a i j : ℕ) (h : n ≤ j) :
    logicalPacked n (Numeric.packFields [6, a, i, j]) = none := by
  rw [logicalPacked_pack]
  change AxiomConstruction.replacementNumber n (a, (i, j)) = none
  exact AxiomConstruction.replacementNumber_invalid_right n a i j h

theorem p8_invalid_syntax (scope n a : ℕ) (h : Numeric.formulaDecode (n + 1) a = none) :
    arithmeticPacked scope (Numeric.packFields [5, n, a]) = none := by
  rw [arithmeticPacked_pack]
  change AxiomConstruction.p8Number scope (n, a) = none
  exact AxiomConstruction.p8Number_invalid scope n a h

theorem p8_vacuous (scope n : ℕ) (A : Original.Syntax (n + 1))
    (h : ¬ PsArithmetic.freeOccurs 0 A) :
    arithmeticPacked scope (Numeric.arithmeticCode (.p8 n A)) = none := by
  change arithmeticPacked scope (Numeric.packFields [5, n, Numeric.formulaCode A]) = none
  rw [arithmeticPacked_pack]
  change AxiomConstruction.p8Number scope (n, Numeric.formulaCode A) = none
  exact AxiomConstruction.p8Number_rejects_vacuous scope n A h

theorem p8_accepted (scope n : ℕ) (A : Original.Syntax (n + 1))
    (h : PsArithmetic.freeOccurs 0 A) :
    arithmeticPacked scope (Numeric.arithmeticCode (.p8 n A)) = some
      (Numeric.formulaCode (PsCalculus.expand
        (PsCalculus.embedClosed (n := scope) (arithmeticFormula (.p8 n A))))) := by
  have hv : arithmeticValid (.p8 n A) = true := (freeOccursB_correct 0 A).mpr h
  rw [arithmeticPacked_code]
  simp [check, hv]

end WitnessDispatch
end PsCertificates
end YuTong.Presburger
