module

public import TruthCheckerComputability

/-!
Final statement of semantic Presburger decidability for the chosen encoding.
This is a corollary of the existing alternative algorithm, not a new algorithm.
Truth is defined using Original.eval, independently of the Boolean checker.
No assertion about derivability in Ps or the historical nine steps is made.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.ComputabilityFoundation
namespace DecidabilityCapstone

/-- The already established numeric encoding of closed original-language syntax. -/
def sentenceCode (f : Original.Syntax 0) : ℕ := pack (Encoding.encodeFormula f)

theorem sentenceCode_injective : Function.Injective sentenceCode := by
  intro f g h
  exact Encoding.encodeFormula_injective (pack_injective h)

theorem sentenceCode_primrec : Primrec sentenceCode :=
  syntax_numeric_encode_primrec 0

/-- A semantic set of numbers, defined without invoking any decision procedure. -/
def TrueSentenceCode (number : ℕ) : Prop :=
  ∃ f : Original.Syntax 0, sentenceCode f = number ∧ Original.eval f emptyEnv

theorem trueSentenceCode_iff_numberTrue (number : ℕ) :
    TrueSentenceCode number ↔ NumberTrue number := by
  constructor
  · rintro ⟨f, hf, ht⟩
    exact ⟨Encoding.encodeFormula f, hf, f, rfl, ht⟩
  · rintro ⟨code, hc, f, hf, ht⟩
    refine ⟨f, ?_, ht⟩
    exact (congrArg pack hf).trans hc

/-- Acceptance of any number means that it encodes a true sentence. -/
theorem checkNumber_accepts_iff (number : ℕ) :
    checkNumber number = true ↔ TrueSentenceCode number :=
  (checkNumber_correct number).trans (trueSentenceCode_iff_numberTrue number).symm

theorem checkNumber_rejects_iff (number : ℕ) :
    checkNumber number = false ↔ ¬ TrueSentenceCode number := by
  constructor
  · intro hf ht
    have hh := (checkNumber_accepts_iff number).mpr ht
    rw [hf] at hh
    cases hh
  · intro hn
    cases hc : checkNumber number with
    | false => rfl
    | true => exact False.elim (hn ((checkNumber_accepts_iff number).mp hc))

/-- Noncodes are rejected; the complement of the truth set also includes false sentences. -/
theorem malformed_number_rejected (number : ℕ)
    (h : ¬ ∃ f : Original.Syntax 0, sentenceCode f = number) :
    checkNumber number = false := by
  apply (checkNumber_rejects_iff number).mpr
  rintro ⟨f, hf, _⟩
  exact h ⟨f, hf⟩

/-- On a sentence's code the answer refers to that very sentence. -/
theorem sentence_accepts_iff (f : Original.Syntax 0) :
    checkNumber (sentenceCode f) = true ↔ Original.eval f emptyEnv :=
  checkNumber_sentence_correct f

theorem trueSentenceCode_on_encoding (f : Original.Syntax 0) :
    TrueSentenceCode (sentenceCode f) ↔ Original.eval f emptyEnv :=
  (checkNumber_accepts_iff (sentenceCode f)).symm.trans (sentence_accepts_iff f)

theorem sentence_rejects_iff (f : Original.Syntax 0) :
    checkNumber (sentenceCode f) = false ↔ ¬ Original.eval f emptyEnv := by
  constructor
  · intro hf ht
    exact (checkNumber_rejects_iff (sentenceCode f)).mp hf
      ((trueSentenceCode_on_encoding f).mpr ht)
  · intro hn
    apply (checkNumber_rejects_iff (sentenceCode f)).mpr
    intro ht
    exact hn ((trueSentenceCode_on_encoding f).mp ht)

/-- A primitive-recursive Boolean characteristic function of the semantic truth set. -/
theorem semantic_truth_has_primitive_recursive_decider :
    ∃ d : ℕ → Bool, Primrec d ∧
      ∀ number, d number = true ↔
        ∃ f : Original.Syntax 0, sentenceCode f = number ∧ Original.eval f emptyEnv :=
  ⟨checkNumber, TruthChecker.checkNumber_primrec, checkNumber_accepts_iff⟩

/-- The recursive-set conclusion, using Mathlib's standard computability notion.
Classical decidability is used only to present the predicate indicator. Its
computability is proved by equality with the existing primitive-recursive checker. -/
theorem trueSentenceCodes_recursive : ComputablePred TrueSentenceCode := by
  classical
  have h : Primrec (fun number => decide (TrueSentenceCode number)) := by
    apply Primrec.of_eq TruthChecker.checkNumber_primrec
    intro number
    apply TruthChecker.bool_eq_of_true_iff
    simpa only [decide_eq_true_eq] using checkNumber_accepts_iff number
  exact ⟨inferInstance, h.to_comp⟩

/-- End-to-end certificate for the alternative algorithm and this encoding.
This expresses the semantic content corresponding to Yasuhara Theorem 14.12,
not the separate Ps axiomatic completeness result (Theorem 14.13). -/
theorem presburger_semantic_decidability :
    Function.Injective sentenceCode ∧
    Primrec sentenceCode ∧
    Primrec checkNumber ∧
    ComputablePred TrueSentenceCode ∧
    (∀ number, checkNumber number = true ↔
      ∃ f : Original.Syntax 0, sentenceCode f = number ∧ Original.eval f emptyEnv) ∧
    (∀ f : Original.Syntax 0,
      checkNumber (sentenceCode f) = true ↔ Original.eval f emptyEnv) :=
  ⟨sentenceCode_injective, sentenceCode_primrec, TruthChecker.checkNumber_primrec,
    trueSentenceCodes_recursive, checkNumber_accepts_iff, sentence_accepts_iff⟩

end DecidabilityCapstone
end YuTong.Presburger.ComputabilityFoundation
