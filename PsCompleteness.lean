module

public import PsStep8Derivations

/-!
Completeness of the original Ps calculus for standard natural-number arithmetic.
The forward construction takes the historical preprocessing and nine-step route.
After reduction to a true closed positive DNF, its finite syntactic proof and
the Ps proof of the reduction yield a proof of the input sentence.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.PsDerivations.Completeness

/-- Yasuhara's historical route, followed by the final positive DNF rendering. -/
theorem sentence_complete (A : Original.Syntax 0) (h : Original.eval A emptyEnv) :
    PsCalculus.Provable PsCalculus.PsTheory A := by
  let q := Yasuhara.Preprocessing.eliminate (Original.toCore A)
  have hq : q.eval emptyEnv :=
    (Yasuhara.Preprocessing.eliminate_correct (Original.toCore A) emptyEnv).mpr
      ((Original.toCore_correct A emptyEnv).mpr h)
  have hd := closed_dnf_of_truth (Yasuhara.step1 q) ((Yasuhara.step1_correct q emptyEnv).mpr hq)
  have hn := step1_derivation q
  rw [← Driver.embedCore q] at hn
  have he : Ps (.iff A (dnfFormula (Yasuhara.step1 q))) :=
    iff_trans (Historical.originalHistorical A) hn
  exact PsCalculus.provable_mp (iff_backward he) hd

theorem sentence_iff (A : Original.Syntax 0) :
    Ps A ↔ Original.eval A emptyEnv :=
  ⟨PsCalculus.ps_sentence_sound, sentence_complete A⟩

theorem sentence_refutation_iff (A : Original.Syntax 0) :
    Ps (.neg A) ↔ ¬ Original.eval A emptyEnv := sentence_iff (.neg A)

/-- Exactly one side of each closed sentence is derivable. -/
theorem sentence_dichotomy (A : Original.Syntax 0) :
    (Ps A ∨ Ps (.neg A)) ∧ ¬ (Ps A ∧ Ps (.neg A)) := by
  refine ⟨?_, PsCalculus.ps_consistent A⟩
  cases hc : Yasuhara.OriginalRoute.checkSentence A with
  | true => exact Or.inl (sentence_complete A ((Yasuhara.OriginalRoute.checkSentence_correct A).mp hc))
  | false => exact Or.inr ((sentence_refutation_iff A).mpr ((Yasuhara.OriginalRoute.checkSentence_false_iff A).mp hc))

/-- Transport a closed derivation to an arbitrary parameter scope by the
audited correspondence with named Ps. The sentence has no free names. -/
theorem embed_closed_proof (n : ℕ) {A : Original.Syntax 0} (h : Ps A) :
    Ps (PsCalculus.embedClosed (n := n) A) := by
  apply (PsOpenAxioms.ps_named_iff_all_scopes _).mpr
  unfold PsNamed.canonicalReify
  rw [PsNamed.reify_embedClosed]
  exact PsNamed.ps_provable_named h n (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)

theorem closure_iff {n : ℕ} (A : Original.Syntax n) : Ps (PsArithmetic.close A) ↔ Ps A := by
  constructor
  · intro h
    have hp := PsOpenAxioms.closure_instance PsCalculus.PsTheory A (Term.var : Fin n → Term n)
      (embed_closed_proof n h)
    simpa only [PsOpenAxioms.subst_vars] using hp
  · exact PsNamed.scoped_provable_close PsCalculus.PsTheory A

theorem valid_complete {n : ℕ} (A : Original.Syntax n) (h : ∀ ρ : Env n, Original.eval A ρ) :
    PsCalculus.Provable PsCalculus.PsTheory A :=
  (closure_iff A).mp (sentence_complete _ (PsArithmetic.close_valid A h))

theorem provable_iff_valid {n : ℕ} (A : Original.Syntax n) : Ps A ↔ ∀ ρ : Env n, Original.eval A ρ :=
  ⟨PsCalculus.ps_sound, valid_complete A⟩

theorem certificate_iff_valid {n : ℕ} (A : Original.Syntax n) :
    (∃ c : PsCertificates.Certificate n, PsCertificates.verify A c = true) ↔ ∀ ρ, Original.eval A ρ :=
  (PsCertificates.certificate_iff_provable A).trans (provable_iff_valid A)

theorem sentence_certificate_iff (A : Original.Syntax 0) :
    (∃ c : PsCertificates.Certificate 0, PsCertificates.verify A c = true) ↔ Original.eval A emptyEnv :=
  (PsCertificates.certificate_iff_provable A).trans (sentence_iff A)

theorem named_iff_valid {n : ℕ} (A : Original.Syntax n) :
    PsNamed.NamedProvable PsNamed.NamedPsTheory (PsNamed.canonicalReify A) ↔ ∀ ρ, Original.eval A ρ :=
  (PsOpenAxioms.ps_named_iff_all_scopes A).symm.trans (provable_iff_valid A)

theorem open_presentation_iff_valid {n : ℕ} (A : Original.Syntax n) :
    PsCalculus.Provable PsNamed.OpenPsTheory A ↔ ∀ ρ, Original.eval A ρ :=
  (PsOpenAxioms.ps_open_iff_all_scopes A).symm.trans (provable_iff_valid A)

theorem checkSentence_iff_provable (A : Original.Syntax 0) :
    Yasuhara.OriginalRoute.checkSentence A = true ↔ Ps A :=
  (Yasuhara.OriginalRoute.checkSentence_correct A).trans (sentence_iff A).symm

theorem checkSentence_false_iff_refutable (A : Original.Syntax 0) :
    Yasuhara.OriginalRoute.checkSentence A = false ↔ Ps (.neg A) :=
  (Yasuhara.OriginalRoute.checkSentence_false_iff A).trans (sentence_refutation_iff A).symm

theorem historical_check_iff_provable (A : Original.Syntax 0) :
    Yasuhara.Preprocessing.checkOriginal A = true ↔ Ps A :=
  (Yasuhara.Preprocessing.checkOriginal_correct A).trans (sentence_iff A).symm

theorem checkValid_iff_provable {n : ℕ} (A : Original.Syntax n) :
    Yasuhara.OriginalRoute.checkValid A = true ↔ Ps A :=
  (Yasuhara.OriginalRoute.checkValid_correct A).trans (provable_iff_valid A).symm

def decideProvable {n : ℕ} (A : Original.Syntax n) : Decidable (Ps A) :=
  match h : Yasuhara.OriginalRoute.checkValid A with
  | true => isTrue ((checkValid_iff_provable A).mp h)
  | false => isFalse (fun hp => Bool.noConfusion (h.symm.trans ((checkValid_iff_provable A).mpr hp)))

/-- A target code belongs to this set precisely when it codes a Ps theorem.
The predicate is defined using the object calculus itself. -/
def ProvableCode (p : ℕ × ℕ) : Prop :=
  ∃ A : Original.Syntax p.1, Encodable.encode A = p.2 ∧ PsCalculus.Provable PsCalculus.PsTheory A

theorem validCode_iff_provableCode (p : ℕ × ℕ) :
    ComputabilityFoundation.YasuharaValidity.ValidCode p ↔ ProvableCode p := by
  constructor
  · rintro ⟨A, hcode, hv⟩
    exact ⟨A, hcode, valid_complete A hv⟩
  · rintro ⟨A, hcode, hp⟩
    exact ⟨A, hcode, PsCalculus.ps_sound hp⟩

theorem numeric_characteristic (n code : ℕ) :
    ComputabilityFoundation.YasuharaValidity.checkValidityNumber n code = true ↔ ProvableCode (n, code) :=
  (ComputabilityFoundation.YasuharaValidity.checkValidityNumber_correct n code).trans
    (validCode_iff_provableCode _)

theorem provable_codes_primrec :
    ∃ f : ℕ → ℕ → Bool, Primrec₂ f ∧ ∀ n code, f n code = true ↔ ProvableCode (n, code) :=
  ⟨ComputabilityFoundation.YasuharaValidity.checkValidityNumber,
    ComputabilityFoundation.YasuharaValidity.checkValidityNumber_primrec, numeric_characteristic⟩

theorem provable_codes_recursive : ComputablePred ProvableCode := by
  have he : ComputabilityFoundation.YasuharaValidity.ValidCode = ProvableCode :=
    funext (fun p => propext (validCode_iff_provableCode p))
  rw [← he]
  exact ComputabilityFoundation.YasuharaValidity.validCodes_recursive

/-- Specialization to the ordinary set of closed theorem codes. -/
def SentenceTheoremCode (code : ℕ) : Prop := ProvableCode (0, code)

theorem trueCode_iff_sentenceTheoremCode (code : ℕ) :
    ComputabilityFoundation.YasuharaTruth.TrueSentenceCode code ↔ SentenceTheoremCode code := by
  constructor
  · rintro ⟨A, hc, ht⟩
    exact ⟨A, hc, sentence_complete A ht⟩
  · rintro ⟨A, hc, hp⟩
    exact ⟨A, hc, PsCalculus.ps_sentence_sound hp⟩

theorem sentence_theorem_codes_recursive : ComputablePred SentenceTheoremCode := by
  have he : ComputabilityFoundation.YasuharaTruth.TrueSentenceCode = SentenceTheoremCode :=
    funext (fun code => propext (trueCode_iff_sentenceTheoremCode code))
  rw [← he]
  exact ComputabilityFoundation.YasuharaTruth.trueSentenceCodes_recursive

/-- A one-variable formula can have both a satisfying assignment and a
counterexample, so the sentence dichotomy must use scope zero. -/
theorem free_zero_example :
    let A : Original.Syntax 1 := .eq (.var 0) .zero
    ¬ Ps A ∧ ¬ Ps (.neg A) := by
  constructor
  · intro h
    have e := PsCalculus.ps_sound h (fun _ => 1)
    change (1 : ℕ) = 0 at e
    exact Nat.noConfusion e
  · intro h
    exact PsCalculus.ps_sound h (fun _ => 0) rfl

theorem alternating_sentence_example : Ps Yasuhara.OriginalRoute.equalityWitness :=
  (checkSentence_iff_provable _).mp Yasuhara.OriginalRoute.equalityWitness_check

end YuTong.Presburger.PsDerivations.Completeness
