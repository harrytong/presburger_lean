module

public import YasuharaTruthComputability
public import YasuharaPreprocessing

/-!
Primitive-recursive universal closure and validity through the existing Yasuhara
sentence checker. Scope and the numeric formula code are both inputs to the
uniform interface. Canonical guards distinguish malformed syntax from a valid
formula that has a counterexample.

The final section transfers primitive recursiveness to the historical Boolean
checker by exact equality. It does not classify the intermediate prenex or
existential-normal-form transformations, or their running times.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaValidity

/-- The same universal prefix used by OriginalRoute.universalClose. -/
def closeTokens (code : TermTokens) (n : ℕ) : TermTokens :=
  Nat.rec (motive := fun _ => TermTokens) code (fun _ rest => .all :: rest) n

theorem closeTokens_primrec : Primrec₂ closeTokens := by
  have hs : Primrec₂ (fun (_ : TermTokens) (p : ℕ × TermTokens) =>
      Encoding.Token.all :: p.2) :=
    Primrec.list_cons.comp (Primrec.const Encoding.Token.all) (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec Primrec.id hs

theorem closeTokens_all (code : TermTokens) (n : ℕ) :
    closeTokens (.all :: code) n = .all :: closeTokens code n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons Encoding.Token.all) ih

theorem closeTokens_encode : {n : ℕ} → (f : Original.Syntax n) →
    closeTokens (Encoding.encodeFormula f) n =
      Encoding.encodeFormula (Yasuhara.OriginalRoute.universalClose f)
  | 0, f => rfl
  | n + 1, f => by
    change Encoding.Token.all :: closeTokens (Encoding.encodeFormula f) n = _
    rw [← closeTokens_all]
    exact closeTokens_encode (Original.Syntax.all f)

theorem universalClose_primrec (n : ℕ) :
    Primrec (@Yasuhara.OriginalRoute.universalClose n) := by
  apply syntax_primrec_of_encoded
  exact (closeTokens_primrec.comp (syntax_token_encode_primrec n)
    (Primrec.const n)).of_eq (fun f => closeTokens_encode f)

/-- Classifies the existing validity function, without replacing its definition. -/
theorem checkValid_primrec (n : ℕ) : Primrec (@Yasuhara.OriginalRoute.checkValid n) :=
  YasuharaTruth.originalCheckSentence_primrec.comp (universalClose_primrec n)

theorem checkValid_computable (n : ℕ) : Computable (@Yasuhara.OriginalRoute.checkValid n) :=
  (checkValid_primrec n).to_comp

theorem validNumber_iff_encoding (n code : ℕ) :
    validNumber n code = true ↔ ∃ f : Original.Syntax n, Encodable.encode f = code := by
  rw [validNumber_correct]
  constructor
  · rintro ⟨tokens, hp, f, hf⟩
    refine ⟨f, ?_⟩
    change pack (Encoding.encodeFormula f) = code
    rw [hf]
    exact hp
  · rintro ⟨f, hf⟩
    exact ⟨Encoding.encodeFormula f, hf, f, rfl⟩

theorem syntaxTokens_encode {n : ℕ} (f : Original.Syntax n) :
    syntaxDecodeTokenNumber n (Encodable.encode f) = some (Encoding.encodeFormula f) := by
  change (unpack (pack (Encoding.encodeFormula f))).bind (canonicalDecodeTokens n) = _
  rw [unpack_pack]
  exact canonicalDecodeTokens_on_encoding f

/-- Enforce the outer numeric round-trip as well as the scoped syntax check. -/
def guardedTokens (n code : ℕ) : Option TermTokens :=
  if validNumber n code = true then syntaxDecodeTokenNumber n code else none

theorem guardedTokens_primrec : Primrec₂ guardedTokens :=
  Primrec.ite (Primrec.eq.comp validNumber_primrec (Primrec.const true))
    syntaxDecodeTokenNumber_primrec (Primrec.const none)

theorem guardedTokens_encode {n : ℕ} (f : Original.Syntax n) :
    guardedTokens n (Encodable.encode f) = some (Encoding.encodeFormula f) := by
  have hv := (validNumber_iff_encoding n (Encodable.encode f)).mpr ⟨f, rfl⟩
  simp only [guardedTokens, hv, ite_true, syntaxTokens_encode]

theorem guardedTokens_sound (n code : ℕ) (tokens : TermTokens)
    (h : guardedTokens n code = some tokens) :
    ∃ f : Original.Syntax n, Encodable.encode f = code ∧ Encoding.encodeFormula f = tokens := by
  by_cases hv : validNumber n code = true
  · obtain ⟨f, hf⟩ := (validNumber_iff_encoding n code).mp hv
    refine ⟨f, hf, ?_⟩
    rw [← hf, guardedTokens_encode] at h
    exact Option.some.inj h
  · simp [guardedTokens, hv] at h

theorem guardedTokens_none_iff (n code : ℕ) :
    guardedTokens n code = none ↔ ¬ ∃ f : Original.Syntax n, Encodable.encode f = code := by
  constructor
  · intro h ⟨f, hf⟩
    rw [← hf, guardedTokens_encode] at h
    cases h
  · intro h
    have hv : ¬ validNumber n code = true := fun hv => h ((validNumber_iff_encoding n code).mp hv)
    simp [guardedTokens, hv]

def closeNumber (n code : ℕ) : Option ℕ :=
  (guardedTokens n code).map (fun tokens => pack (closeTokens tokens n))

theorem closeNumber_primrec : Primrec₂ closeNumber := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (tokens : TermTokens) => pack (closeTokens tokens p.1)) :=
    pack_primrec.comp (closeTokens_primrec.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
  exact Primrec.option_map guardedTokens_primrec hs

theorem closeNumber_encode {n : ℕ} (f : Original.Syntax n) :
    closeNumber n (Encodable.encode f) =
      some (Encodable.encode (Yasuhara.OriginalRoute.universalClose f)) := by
  unfold closeNumber
  rw [guardedTokens_encode]
  change some (pack (closeTokens (Encoding.encodeFormula f) n)) =
    some (pack (Encoding.encodeFormula (Yasuhara.OriginalRoute.universalClose f)))
  exact congrArg (fun tokens : TermTokens => some (pack tokens)) (closeTokens_encode f)

theorem closeNumber_sound (n code result : ℕ) (h : closeNumber n code = some result) :
    ∃ f : Original.Syntax n, Encodable.encode f = code ∧
      result = Encodable.encode (Yasuhara.OriginalRoute.universalClose f) := by
  cases ht : guardedTokens n code with
  | none => simp [closeNumber, ht] at h
  | some tokens =>
    obtain ⟨f, hf, _⟩ := guardedTokens_sound n code tokens ht
    refine ⟨f, hf, ?_⟩
    rw [← hf, closeNumber_encode] at h
    exact (Option.some.inj h).symm

/-- Uses universal closure followed by the actual explicit-route sentence checker. -/
def validityNumber (n code : ℕ) : Option Bool :=
  (closeNumber n code).bind YasuharaTruth.originalNumber

theorem validityNumber_primrec : Primrec₂ validityNumber :=
  Primrec.option_bind closeNumber_primrec (YasuharaTruth.originalNumber_primrec.comp Primrec.snd)

theorem validityNumber_computable : Computable₂ validityNumber := validityNumber_primrec.to_comp

theorem validityNumber_encode {n : ℕ} (f : Original.Syntax n) :
    validityNumber n (Encodable.encode f) = some (Yasuhara.OriginalRoute.checkValid f) := by
  unfold validityNumber
  rw [closeNumber_encode]
  exact YasuharaTruth.originalNumber_encode (Yasuhara.OriginalRoute.universalClose f)

theorem validityNumber_sound (n code : ℕ) (b : Bool) (h : validityNumber n code = some b) :
    ∃ f : Original.Syntax n, Encodable.encode f = code ∧ b = Yasuhara.OriginalRoute.checkValid f := by
  cases hc : closeNumber n code with
  | none => simp [validityNumber, hc] at h
  | some closed =>
    obtain ⟨f, hf, _⟩ := closeNumber_sound n code closed hc
    refine ⟨f, hf, ?_⟩
    rw [← hf, validityNumber_encode] at h
    exact (Option.some.inj h).symm

theorem validityNumber_exists_iff (n code : ℕ) :
    (∃ b, validityNumber n code = some b) ↔ ∃ f : Original.Syntax n, Encodable.encode f = code := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨f, hf, _⟩ := validityNumber_sound n code b hb
    exact ⟨f, hf⟩
  · rintro ⟨f, rfl⟩
    exact ⟨_, validityNumber_encode f⟩

theorem validityNumber_none_iff (n code : ℕ) :
    validityNumber n code = none ↔ ¬ ∃ f : Original.Syntax n, Encodable.encode f = code := by
  constructor
  · intro h ⟨f, hf⟩
    rw [← hf, validityNumber_encode] at h
    cases h
  · intro h
    cases hb : validityNumber n code with
    | none => rfl
    | some b => exact False.elim (h ((validityNumber_exists_iff n code).mp ⟨b, hb⟩))

theorem validityNumber_true_iff (n code : ℕ) :
    validityNumber n code = some true ↔
      ∃ f : Original.Syntax n, Encodable.encode f = code ∧ ∀ ρ, Original.eval f ρ := by
  constructor
  · intro h
    obtain ⟨f, hf, hb⟩ := validityNumber_sound n code true h
    exact ⟨f, hf, (Yasuhara.OriginalRoute.checkValid_correct f).mp hb.symm⟩
  · rintro ⟨f, rfl, hf⟩
    rw [validityNumber_encode, (Yasuhara.OriginalRoute.checkValid_correct f).mpr hf]

theorem validityNumber_false_iff (n code : ℕ) :
    validityNumber n code = some false ↔
      ∃ f : Original.Syntax n, Encodable.encode f = code ∧ ∃ ρ, ¬ Original.eval f ρ := by
  constructor
  · intro h
    obtain ⟨f, hf, hb⟩ := validityNumber_sound n code false h
    exact ⟨f, hf, (Yasuhara.OriginalRoute.checkValid_false_iff f).mp hb.symm⟩
  · rintro ⟨f, rfl, hf⟩
    rw [validityNumber_encode, (Yasuhara.OriginalRoute.checkValid_false_iff f).mpr hf]

def checkValidityNumber (n code : ℕ) : Bool := YasuharaTruth.accept (validityNumber n code)

theorem checkValidityNumber_primrec : Primrec₂ checkValidityNumber :=
  YasuharaTruth.accept_primrec.comp validityNumber_primrec

/-- Defined by Nat semantics over all environments, not by a checker. -/
def ValidCode (p : ℕ × ℕ) : Prop :=
  ∃ f : Original.Syntax p.1, Encodable.encode f = p.2 ∧ ∀ ρ, Original.eval f ρ

theorem checkValidityNumber_correct (n code : ℕ) :
    checkValidityNumber n code = true ↔ ValidCode (n, code) :=
  (YasuharaTruth.accept_true_iff _).trans (validityNumber_true_iff n code)

theorem validCodes_recursive : ComputablePred ValidCode := by
  classical
  have h : Primrec (fun p : ℕ × ℕ => decide (ValidCode p)) := by
    apply Primrec.of_eq checkValidityNumber_primrec
    intro p
    apply YasuharaTruth.bool_eq_of_true_iff
    simpa only [decide_eq_true_eq] using checkValidityNumber_correct p.1 p.2
  exact ⟨inferInstance, h.to_comp⟩

theorem uniform_validity_decidability :
    Primrec₂ validityNumber ∧ Primrec₂ checkValidityNumber ∧
      (∀ n code, checkValidityNumber n code = true ↔ ValidCode (n, code)) ∧
      ComputablePred ValidCode :=
  ⟨validityNumber_primrec, checkValidityNumber_primrec, checkValidityNumber_correct, validCodes_recursive⟩

theorem validityNumber_scope_zero (code : ℕ) :
    validityNumber 0 code = YasuharaTruth.originalNumber code := by
  by_cases hc : ∃ f : Original.Syntax 0, Encodable.encode f = code
  · obtain ⟨f, rfl⟩ := hc
    simp only [validityNumber_encode, YasuharaTruth.originalNumber_encode,
      Yasuhara.OriginalRoute.checkValid_closed]
  · rw [(validityNumber_none_iff 0 code).mpr hc, (YasuharaTruth.originalNumber_none_iff code).mpr hc]

/-- Observable equality of the two existing closed historical-route functions. -/
theorem historical_check_agrees (f : Original.Syntax 0) :
    Yasuhara.Preprocessing.checkOriginal f = Yasuhara.OriginalRoute.checkSentence f :=
  YasuharaTruth.bool_eq_of_true_iff _ _
    ((Yasuhara.Preprocessing.checkOriginal_correct f).trans
      (Yasuhara.OriginalRoute.checkSentence_correct f).symm)

/-- Extensional classification; no computability assumption on preprocess. -/
theorem historical_check_primrec : Primrec Yasuhara.Preprocessing.checkOriginal :=
  YasuharaTruth.originalCheckSentence_primrec.of_eq (fun f => (historical_check_agrees f).symm)

theorem historical_check_computable : Computable Yasuhara.Preprocessing.checkOriginal :=
  historical_check_primrec.to_comp

def historicalNumber (code : ℕ) : Option Bool :=
  (YasuharaUniformBranches.canonical (α := Original.Syntax 0) code).map
    Yasuhara.Preprocessing.checkOriginal

theorem historicalNumber_primrec : Primrec historicalNumber :=
  (Primrec.option_map₁ historical_check_primrec).comp YasuharaUniformBranches.canonical_primrec

theorem historicalNumber_agrees (code : ℕ) :
    historicalNumber code = YasuharaTruth.originalNumber code := by
  rw [YasuharaTruth.originalNumber_spec]
  unfold historicalNumber
  cases YasuharaUniformBranches.canonical (α := Original.Syntax 0) code with
  | none => rfl
  | some f => exact congrArg some (historical_check_agrees f)

theorem historicalNumber_encode (f : Original.Syntax 0) :
    historicalNumber (Encodable.encode f) = some (Yasuhara.Preprocessing.checkOriginal f) := by
  unfold historicalNumber
  rw [YasuharaUniformBranches.canonical_encode]
  rfl

theorem historicalNumber_true_iff (code : ℕ) :
    historicalNumber code = some true ↔ YasuharaTruth.TrueSentenceCode code := by
  rw [historicalNumber_agrees]
  exact YasuharaTruth.originalNumber_true_iff code

theorem historicalNumber_false_iff (code : ℕ) :
    historicalNumber code = some false ↔
      ∃ f : Original.Syntax 0, Encodable.encode f = code ∧ ¬ Original.eval f emptyEnv := by
  rw [historicalNumber_agrees]
  exact YasuharaTruth.originalNumber_false_iff code

theorem historicalNumber_none_iff (code : ℕ) :
    historicalNumber code = none ↔ ¬ ∃ f : Original.Syntax 0, Encodable.encode f = code := by
  rw [historicalNumber_agrees]
  exact YasuharaTruth.originalNumber_none_iff code

/-! Regressions over unbounded Nat semantics and capture-sensitive syntax. -/

theorem reflexive_valid {n : ℕ} (t : Term n) :
    validityNumber n (Encodable.encode (Original.Syntax.eq t t)) = some true := by
  rw [validityNumber_encode, Yasuhara.OriginalRoute.equality_reflexive_valid]

theorem successor_zero_not_valid {n : ℕ} (t : Term n) :
    validityNumber n (Encodable.encode (Original.Syntax.eq (.succ t) .zero)) = some false := by
  rw [validityNumber_encode]
  have h : Yasuhara.OriginalRoute.checkValid (.eq (.succ t) .zero) = false := by
    apply (Yasuhara.OriginalRoute.checkValid_false_iff _).mpr
    refine ⟨fun _ => 0, ?_⟩
    change t.eval (fun _ => 0) + 1 ≠ 0
    omega
  rw [h]

/-- x=0 is satisfiable, but is not valid: x=1 is a counterexample. -/
theorem satisfiable_not_valid :
    validityNumber 1 (Encodable.encode (Original.Syntax.eq (.var 0) .zero : Original.Syntax 1)) =
      some false := by
  rw [validityNumber_encode]
  have h : Yasuhara.OriginalRoute.checkValid (.eq (.var 0) .zero : Original.Syntax 1) = false := by
    apply (Yasuhara.OriginalRoute.checkValid_false_iff _).mpr
    refine ⟨fun _ => 1, ?_⟩
    change ¬ (1 : ℕ) = 0
    omega
  rw [h]

/-- An inner existential keeps index zero; closure binds the parameter at one. -/
theorem closure_preserves_inner_binder :
    Yasuhara.OriginalRoute.universalClose
      (.ex (.eq (.var 0) (.var 1)) : Original.Syntax 1) =
    (.all (.ex (.eq (.var 0) (.var 1))) : Original.Syntax 0) := rfl

theorem parameter_witness_valid :
    validityNumber 1 (Encodable.encode (.ex (.eq (.var 0) (.var 1)) : Original.Syntax 1)) =
      some true := by
  rw [validityNumber_encode]
  have h : Yasuhara.OriginalRoute.checkValid (.ex (.eq (.var 0) (.var 1)) : Original.Syntax 1) = true := by
    apply (Yasuhara.OriginalRoute.checkValid_correct _).mpr
    intro ρ
    change ∃ x : ℕ, x = ρ 0
    exact ⟨ρ 0, rfl⟩
  rw [h]

theorem extra_unused_parameter_valid :
    validityNumber 2 (Encodable.encode (.eq (.var 1) (.var 1) : Original.Syntax 2)) = some true :=
  reflexive_valid (.var 1)

theorem historical_capture_true :
    historicalNumber (Encodable.encode Original.captureExample) = some true := by
  rw [historicalNumber_agrees, YasuharaTruth.originalNumber_encode,
    Yasuhara.OriginalRoute.captureExample_check]

theorem invalid_code_rejected (n code : ℕ)
    (h : ¬ ∃ f : Original.Syntax n, Encodable.encode f = code) :
    checkValidityNumber n code = false := by
  unfold checkValidityNumber
  rw [(validityNumber_none_iff n code).mpr h]
  rfl

end YuTong.Presburger.ComputabilityFoundation.YasuharaValidity
