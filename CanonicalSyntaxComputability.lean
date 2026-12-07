module

public import UniformFormulaParser

/-!
Canonical syntax validation: full input consumption, re-encoding equality,
and primitive recursiveness of the existing Encoding.valid function.
Numeric validation additionally checks the canonical natural-number encoding.
This is syntax validation, not a computability proof for the truth checker.
Draft awaiting Lean compilation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace YuTong.Presburger.ComputabilityFoundation

/-- Exactly one complete formula, with the original token encoding. -/
def canonicalValid (n : ℕ) (code : TermTokens) : Bool :=
  if parseFormulaFromInput n code = some (code, []) then true else false

theorem canonicalValid_primrec : Primrec₂ canonicalValid := by
  have htarget : Primrec (fun p : ℕ × TermTokens => some (p.2, ([] : TermTokens))) :=
    Primrec.option_some.comp (Primrec.snd.pair (Primrec.const ([] : TermTokens)))
  exact Primrec.ite (Primrec.eq.comp parseFormulaFromInput_primrec htarget)
    (Primrec.const true) (Primrec.const false)

/-- The new Boolean check equals the already defined validator on all inputs. -/
theorem canonicalValid_eq_valid (n : ℕ) (code : TermTokens) :
    canonicalValid n code = Encoding.valid n code := by
  cases hp : Encoding.parseFormula (code.length + 1) n code with
  | none =>
    simp [canonicalValid, parseFormulaFromInput_correct, hp, Encoding.valid, Encoding.decode]
  | some p =>
    rcases p with ⟨f, rest⟩
    cases rest with
    | nil =>
      by_cases he : Encoding.encodeFormula f = code <;>
        simp [canonicalValid, parseFormulaFromInput_correct, hp, encodeFormulaPair,
          Encoding.valid, Encoding.decode, he]
    | cons t rest =>
      simp [canonicalValid, parseFormulaFromInput_correct, hp, encodeFormulaPair,
        Encoding.valid, Encoding.decode]

theorem valid_primrec : Primrec₂ Encoding.valid := by
  exact Primrec.of_eq canonicalValid_primrec
    (fun p : ℕ × TermTokens => canonicalValid_eq_valid p.1 p.2)

theorem valid_computable : Computable₂ Encoding.valid := valid_primrec.to_comp

theorem canonicalValid_correct (n : ℕ) (code : TermTokens) :
    canonicalValid n code = true ↔ Encoding.WellFormed n code := by
  rw [canonicalValid_eq_valid]
  exact Encoding.valid_correct n code

theorem canonicalValid_on_encoding {n : ℕ} (f : Original.Syntax n) :
    canonicalValid n (Encoding.encodeFormula f) = true :=
  (canonicalValid_correct n (Encoding.encodeFormula f)).mpr ⟨f, rfl⟩

/-- A decoder with token-valued output, avoiding an assumed coding instance
for the dependent scoped syntax type. -/
def canonicalDecodeTokens (n : ℕ) (code : TermTokens) : Option TermTokens :=
  if canonicalValid n code = true then some code else none

theorem canonicalDecodeTokens_primrec : Primrec₂ canonicalDecodeTokens := by
  exact Primrec.ite (Primrec.eq.comp canonicalValid_primrec (Primrec.const true))
    (Primrec.option_some.comp Primrec.snd) (Primrec.const none)

theorem canonicalDecodeTokens_computable : Computable₂ canonicalDecodeTokens :=
  canonicalDecodeTokens_primrec.to_comp

/-- Exact agreement with the encoded output of the original canonical decoder. -/
theorem canonicalDecodeTokens_eq_decode (n : ℕ) (code : TermTokens) :
    canonicalDecodeTokens n code =
      (Encoding.decode n code).map Encoding.encodeFormula := by
  cases hd : Encoding.decode n code with
  | none =>
    simp [canonicalDecodeTokens, canonicalValid_eq_valid, Encoding.valid, hd]
  | some f =>
    have he := Encoding.decode_sound n code f hd
    simp [canonicalDecodeTokens, canonicalValid_eq_valid, Encoding.valid, hd, he]

theorem encodedDecode_primrec :
    Primrec (fun p : ℕ × TermTokens =>
      (Encoding.decode p.1 p.2).map Encoding.encodeFormula) := by
  exact Primrec.of_eq canonicalDecodeTokens_primrec
    (fun p : ℕ × TermTokens => canonicalDecodeTokens_eq_decode p.1 p.2)

theorem canonicalDecodeTokens_on_encoding {n : ℕ} (f : Original.Syntax n) :
    canonicalDecodeTokens n (Encoding.encodeFormula f) = some (Encoding.encodeFormula f) := by
  simp [canonicalDecodeTokens, canonicalValid_on_encoding]

theorem canonicalDecodeTokens_some_iff (n : ℕ) (code output : TermTokens) :
    canonicalDecodeTokens n code = some output ↔
      code = output ∧ Encoding.WellFormed n code := by
  by_cases hv : canonicalValid n code = true
  · have hw := (canonicalValid_correct n code).mp hv
    simp [canonicalDecodeTokens, hv, hw]
  · have hw : ¬ Encoding.WellFormed n code := by
      intro h
      exact hv ((canonicalValid_correct n code).mpr h)
    simp [canonicalDecodeTokens, hv, hw]

/-- Numeric validation accepts only exact pack encodings of well-formed strings. -/
def validNumber (n number : ℕ) : Bool :=
  match unpack number with
  | none => false
  | some code => if pack code = number then canonicalValid n code else false

def NumberWellFormed (n number : ℕ) : Prop :=
  ∃ code : TermTokens, pack code = number ∧ Encoding.WellFormed n code

theorem validNumber_primrec : Primrec₂ validNumber := by
  have ho : Primrec (fun p : ℕ × ℕ => unpack p.2) := unpack_primrec.comp Primrec.snd
  have hg : Primrec₂ (fun (p : ℕ × ℕ) (code : TermTokens) =>
      if pack code = p.2 then canonicalValid p.1 code else false) := by
    exact Primrec.ite
      (Primrec.eq.comp (pack_primrec.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (canonicalValid_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const false)
  have hcases := Primrec.option_casesOn ho (Primrec.const false) hg
  exact Primrec.of_eq hcases (fun p : ℕ × ℕ => by
    cases h : unpack p.2 <;> simp [validNumber, h])

theorem validNumber_computable : Computable₂ validNumber := validNumber_primrec.to_comp

theorem validNumber_correct (n number : ℕ) :
    validNumber n number = true ↔ NumberWellFormed n number := by
  constructor
  · intro h
    cases hd : unpack number with
    | none => simp [validNumber, hd] at h
    | some code =>
      by_cases hp : pack code = number
      · have hv : canonicalValid n code = true := by simpa [validNumber, hd, hp] using h
        exact ⟨code, hp, (canonicalValid_correct n code).mp hv⟩
      · simp [validNumber, hd, hp] at h
  · rintro ⟨code, hp, hw⟩
    subst number
    have hv := (canonicalValid_correct n code).mpr hw
    simp [validNumber, unpack_pack, hv]

theorem validNumber_on_pack (n : ℕ) (code : TermTokens) :
    validNumber n (pack code) = Encoding.valid n code := by
  simp [validNumber, unpack_pack, canonicalValid_eq_valid]

theorem validNumber_on_encoding {n : ℕ} (f : Original.Syntax n) :
    validNumber n (pack (Encoding.encodeFormula f)) = true := by
  simp [validNumber, unpack_pack, canonicalValid_on_encoding]

/-- A direct numeric characterization of membership in the scoped syntax. -/
theorem numberWellFormed_iff (n number : ℕ) :
    NumberWellFormed n number ↔
      ∃ f : Original.Syntax n, pack (Encoding.encodeFormula f) = number := by
  constructor
  · rintro ⟨code, hp, f, hf⟩
    exact ⟨f, by rw [hf]; exact hp⟩
  · rintro ⟨f, hf⟩
    exact ⟨Encoding.encodeFormula f, hf, f, rfl⟩

end YuTong.Presburger.ComputabilityFoundation
