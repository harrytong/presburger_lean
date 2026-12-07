module

public import YasuharaUniformFinish
public import YasuharaOriginal

/-!
Closed truth decisions through the explicit Yasuhara nine-step route.
Evaluate its final positive DNF, then transfer Boolean equality to the existing
sentence checkers. Numeric interfaces retain canonical input guards and make
invalid input distinct from false truth before forming total characteristic functions.
No alternative eliminator or alternative truth checker is invoked.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaTruth

/-- Closed additive terms evaluate to their number of successor tokens. -/
def weight (tag : Encoding.Token) : ℕ := if tag = .succ then 1 else 0

theorem weight_primrec : Primrec weight :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const Encoding.Token.succ))
    (Primrec.const 1) (Primrec.const 0)

def succCount (code : TermTokens) : ℕ := code.foldr (fun tag count => weight tag + count) 0

theorem succCount_primrec : Primrec succCount := by
  have hs : Primrec₂ (fun (_ : TermTokens) (p : Encoding.Token × ℕ) => weight p.1 + p.2) :=
    Primrec.nat_add.comp (weight_primrec.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const 0) hs

theorem succCount_append (s t : TermTokens) : succCount (s ++ t) = succCount s + succCount t := by
  induction s with
  | nil => simp [succCount]
  | cons tag s ih =>
    change weight tag + succCount (s ++ t) = (weight tag + succCount s) + succCount t
    rw [ih, Nat.add_assoc]

theorem succCount_encode (t : Term 0) : succCount (Encoding.encodeTerm t) = t.eval emptyEnv := by
  induction t with
  | zero => rfl
  | var i => exact Fin.elim0 i
  | succ t ih =>
    change 1 + succCount (Encoding.encodeTerm t) = t.eval emptyEnv + 1
    rw [ih, Nat.add_comm]
  | add s t hs ht =>
    change 0 + succCount (Encoding.encodeTerm s ++ Encoding.encodeTerm t) = s.eval emptyEnv + t.eval emptyEnv
    rw [Nat.zero_add, succCount_append, hs, ht]

theorem closedTerm_eval_primrec : Primrec (fun t : Term 0 => t.eval emptyEnv) :=
  Primrec.of_eq (succCount_primrec.comp (term_token_encode_primrec 0)) succCount_encode

def eqBool (a b : ℕ) : Bool := if a = b then true else false
def ltBool (a b : ℕ) : Bool := if a < b then true else false

theorem eqBool_primrec : Primrec₂ eqBool :=
  Primrec.ite Primrec.eq (Primrec.const true) (Primrec.const false)

theorem ltBool_primrec : Primrec₂ ltBool :=
  Primrec.ite Primrec.nat_lt (Primrec.const true) (Primrec.const false)

def lessFields (p : Term 0 × Term 0) : Bool := ltBool (p.1.eval emptyEnv) (p.2.eval emptyEnv)

def congruenceFields (p : PositiveCoefficient × Term 0 × Term 0) : Bool :=
  eqBool (p.2.1.eval emptyEnv % p.1.val) (p.2.2.eval emptyEnv % p.1.val)

theorem lessFields_primrec : Primrec lessFields :=
  ltBool_primrec.comp (closedTerm_eval_primrec.comp Primrec.fst) (closedTerm_eval_primrec.comp Primrec.snd)

theorem congruenceFields_primrec : Primrec congruenceFields := by
  have hk : Primrec (fun p : PositiveCoefficient × Term 0 × Term 0 => p.1.val) :=
    positiveCoefficient_value_primrec.comp Primrec.fst
  exact eqBool_primrec.comp
    (Primrec.nat_mod.comp (closedTerm_eval_primrec.comp (Primrec.fst.comp Primrec.snd)) hk)
    (Primrec.nat_mod.comp (closedTerm_eval_primrec.comp (Primrec.snd.comp Primrec.snd)) hk)

def atomCheck (a : Yasuhara.PositiveAtom 0) : Bool :=
  Sum.elim lessFields congruenceFields (YasuharaLiterals.positiveEquiv 0 a)

theorem atomCheck_primrec : Primrec atomCheck :=
  (YasuharaIterationBranches.sumElim_primrec _ _ lessFields_primrec congruenceFields_primrec).comp
    (YasuharaLiterals.positive_fields_primrec 0)

theorem atomCheck_correct (a : Yasuhara.PositiveAtom 0) :
    atomCheck a = true ↔ a.eval emptyEnv := by
  cases a <;> simp [atomCheck, YasuharaLiterals.positiveEquiv, lessFields, congruenceFields,
    ltBool, eqBool, Yasuhara.PositiveAtom.eval, Yasuhara.PositiveAtom.toAtom, Atom.eval, Cong]

theorem or_primrec : Primrec₂ Bool.or := by
  have h : Primrec (fun p : Bool × Bool => if p.1 = true then true else p.2) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) (Primrec.const true) Primrec.snd
  exact Primrec.of_eq h (fun p => by cases p with | mk a b => cases a <;> rfl)

def clauseCheck (c : Yasuhara.Clause 0) : Bool := c.foldr (fun a b => atomCheck a && b) true

def dnfCheck (d : Yasuhara.DNF 0) : Bool := d.foldr (fun c b => clauseCheck c || b) false

theorem clauseCheck_primrec : Primrec clauseCheck := by
  have hs : Primrec₂ (fun (_ : Yasuhara.Clause 0) (p : Yasuhara.PositiveAtom 0 × Bool) => atomCheck p.1 && p.2) :=
    boolAnd_primrec.comp (atomCheck_primrec.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const true) hs

theorem dnfCheck_primrec : Primrec dnfCheck := by
  have hs : Primrec₂ (fun (_ : Yasuhara.DNF 0) (p : Yasuhara.Clause 0 × Bool) => clauseCheck p.1 || p.2) :=
    or_primrec.comp (clauseCheck_primrec.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const false) hs

theorem clauseCheck_correct (c : Yasuhara.Clause 0) :
    clauseCheck c = true ↔ Yasuhara.clauseEval c emptyEnv := by
  induction c with
  | nil => simp [clauseCheck, Yasuhara.clauseEval]
  | cons a c ih =>
    change (atomCheck a && clauseCheck c) = true ↔ _
    simp [Yasuhara.clauseEval_cons, atomCheck_correct, ih]

theorem dnfCheck_correct (d : Yasuhara.DNF 0) :
    dnfCheck d = true ↔ Yasuhara.dnfEval d emptyEnv := by
  induction d with
  | nil => simp [dnfCheck, Yasuhara.dnfEval]
  | cons c d ih =>
    change (clauseCheck c || dnfCheck d) = true ↔ _
    simp [Yasuhara.dnfEval, clauseCheck_correct, ih]

theorem bool_eq_of_true_iff (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-- The actual evaluation path uses the final positive DNF of the explicit route. -/
def sentenceViaDNF (f : Sentence) : Bool := dnfCheck (Yasuhara.Iteration.positiveDNF f)

theorem sentenceViaDNF_primrec : Primrec sentenceViaDNF :=
  dnfCheck_primrec.comp (YasuharaUniformFinish.positiveDNF_primrec 0)

theorem sentenceViaDNF_correct (f : Sentence) : sentenceViaDNF f = true ↔ TrueInN f :=
  (dnfCheck_correct _).trans (Yasuhara.Iteration.positiveDNF_correct f emptyEnv)

theorem sentenceViaDNF_eq_existing (f : Sentence) : sentenceViaDNF f = Yasuhara.Iteration.checkSentence f :=
  bool_eq_of_true_iff _ _ ((sentenceViaDNF_correct f).trans (Yasuhara.Iteration.checkSentence_correct f).symm)

theorem checkSentence_primrec : Primrec Yasuhara.Iteration.checkSentence :=
  Primrec.of_eq sentenceViaDNF_primrec sentenceViaDNF_eq_existing

theorem checkSentence_computable : Computable Yasuhara.Iteration.checkSentence := checkSentence_primrec.to_comp

def evaluateDNFNumber (code : ℕ) : Option Bool := (YasuharaLiterals.unpackDNF 0 code).map dnfCheck

theorem evaluateDNFNumber_primrec : Primrec evaluateDNFNumber :=
  (Primrec.option_map₁ dnfCheck_primrec).comp (YasuharaLiterals.unpackDNF_primrec 0)

theorem evaluateDNFNumber_encode (d : Yasuhara.DNF 0) :
    evaluateDNFNumber (YasuharaLiterals.packDNF d) = some (dnfCheck d) := by
  unfold evaluateDNFNumber
  rw [YasuharaLiterals.unpack_packDNF]
  rfl

/-- None means invalid input; some false means a valid false sentence. -/
def closedNumber (code : ℕ) : Option Bool :=
  (YasuharaUniformFinish.positiveNumber 0 code).bind evaluateDNFNumber

theorem closedNumber_primrec : Primrec closedNumber :=
  Primrec.option_bind (YasuharaUniformFinish.positiveNumber_primrec.comp (Primrec.const 0) Primrec.id)
    (evaluateDNFNumber_primrec.comp Primrec.snd)

theorem closedNumber_encode (f : Sentence) :
    closedNumber (Encodable.encode f) = some (Yasuhara.Iteration.checkSentence f) := by
  unfold closedNumber
  rw [YasuharaUniformFinish.positiveNumber_encode]
  change evaluateDNFNumber (YasuharaLiterals.packDNF (Yasuhara.Iteration.positiveDNF f)) = _
  rw [evaluateDNFNumber_encode]
  exact congrArg some (sentenceViaDNF_eq_existing f)

theorem closedNumber_sound (code : ℕ) (b : Bool) (h : closedNumber code = some b) :
    ∃ f : Sentence, Encodable.encode f = code ∧ b = Yasuhara.Iteration.checkSentence f := by
  cases hp : YasuharaUniformFinish.positiveNumber 0 code with
  | none => simp [closedNumber,hp] at h
  | some out =>
    obtain ⟨f,hf,_⟩ := YasuharaUniformFinish.positiveNumber_sound 0 code out hp
    refine ⟨f,hf,?_⟩
    rw [← hf,closedNumber_encode] at h
    exact (Option.some.inj h).symm

theorem closedNumber_exists_iff (code : ℕ) :
    (∃ b, closedNumber code = some b) ↔ ∃ f : Sentence, Encodable.encode f = code := by
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨f,hf,_⟩ := closedNumber_sound code b h
    exact ⟨f,hf⟩
  · rintro ⟨f,rfl⟩
    exact ⟨_,closedNumber_encode f⟩

theorem closedNumber_none_iff (code : ℕ) :
    closedNumber code = none ↔ ¬ ∃ f : Sentence, Encodable.encode f = code := by
  constructor
  · intro h ⟨f,hf⟩
    have he := closedNumber_encode f
    rw [hf,h] at he
    cases he
  · intro h
    cases he : closedNumber code with
    | none => rfl
    | some b => exact False.elim (h ((closedNumber_exists_iff code).mp ⟨b,he⟩))

theorem closedNumber_semantics (code : ℕ) (b : Bool) (h : closedNumber code = some b) :
    ∃ f : Sentence, Encodable.encode f = code ∧ (b = true ↔ TrueInN f) := by
  obtain ⟨f,hf,hb⟩ := closedNumber_sound code b h
  refine ⟨f,hf,?_⟩
  rw [hb]
  exact Yasuhara.Iteration.checkSentence_correct f

/-- Existing equality-only syntax is translated by the already verified toCore. -/
theorem originalCheckSentence_primrec : Primrec Yasuhara.OriginalRoute.checkSentence :=
  checkSentence_primrec.comp (toCore_primrec 0)

theorem originalCheckSentence_computable : Computable Yasuhara.OriginalRoute.checkSentence :=
  originalCheckSentence_primrec.to_comp

def originalCoreNumber (code : ℕ) : Option ℕ :=
  (YasuharaUniformBranches.canonical (α := Original.Syntax 0) code).map
    (fun f => Encodable.encode (Original.toCore f))

theorem originalCoreNumber_primrec : Primrec originalCoreNumber :=
  (Primrec.option_map₁ (Primrec.encode.comp (toCore_primrec 0))).comp
    YasuharaUniformBranches.canonical_primrec

theorem originalCoreNumber_encode (f : Original.Syntax 0) :
    originalCoreNumber (Encodable.encode f) = some (Encodable.encode (Original.toCore f)) := by
  unfold originalCoreNumber
  rw [YasuharaUniformBranches.canonical_encode]
  rfl

def originalNumber (code : ℕ) : Option Bool := (originalCoreNumber code).bind closedNumber

theorem originalNumber_primrec : Primrec originalNumber :=
  Primrec.option_bind originalCoreNumber_primrec (closedNumber_primrec.comp Primrec.snd)

theorem originalNumber_encode (f : Original.Syntax 0) :
    originalNumber (Encodable.encode f) = some (Yasuhara.OriginalRoute.checkSentence f) := by
  unfold originalNumber
  rw [originalCoreNumber_encode]
  exact closedNumber_encode (Original.toCore f)

/-- All-input correspondence uses an explicit canonical decoder. -/
theorem originalNumber_spec (code : ℕ) :
    originalNumber code = (YasuharaUniformBranches.canonical (α := Original.Syntax 0) code).map
      Yasuhara.OriginalRoute.checkSentence := by
  unfold originalNumber originalCoreNumber
  cases hd : YasuharaUniformBranches.canonical (α := Original.Syntax 0) code with
  | none => rfl
  | some f =>
    change closedNumber (Encodable.encode (Original.toCore f)) = _
    exact closedNumber_encode (Original.toCore f)

theorem originalNumber_sound (code : ℕ) (b : Bool) (h : originalNumber code = some b) :
    ∃ f : Original.Syntax 0, Encodable.encode f = code ∧ b = Yasuhara.OriginalRoute.checkSentence f := by
  rw [originalNumber_spec] at h
  cases hd : YasuharaUniformBranches.canonical (α := Original.Syntax 0) code with
  | none => simp [hd] at h
  | some f =>
    refine ⟨f,YasuharaUniformBranches.canonical_sound code f hd,?_⟩
    rw [hd] at h
    change some (Yasuhara.OriginalRoute.checkSentence f) = some b at h
    exact (Option.some.inj h).symm

theorem originalNumber_exists_iff (code : ℕ) :
    (∃ b, originalNumber code = some b) ↔ ∃ f : Original.Syntax 0, Encodable.encode f = code := by
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨f,hf,_⟩ := originalNumber_sound code b h
    exact ⟨f,hf⟩
  · rintro ⟨f,rfl⟩
    exact ⟨_,originalNumber_encode f⟩

theorem originalNumber_none_iff (code : ℕ) :
    originalNumber code = none ↔ ¬ ∃ f : Original.Syntax 0, Encodable.encode f = code := by
  constructor
  · intro h ⟨f,hf⟩
    have he := originalNumber_encode f
    rw [hf,h] at he
    cases he
  · intro h
    cases he : originalNumber code with
    | none => rfl
    | some b => exact False.elim (h ((originalNumber_exists_iff code).mp ⟨b,he⟩))

theorem originalNumber_true_iff (code : ℕ) :
    originalNumber code = some true ↔
      ∃ f : Original.Syntax 0, Encodable.encode f = code ∧ Original.eval f emptyEnv := by
  constructor
  · intro h
    obtain ⟨f,hf,hb⟩ := originalNumber_sound code true h
    exact ⟨f,hf,(Yasuhara.OriginalRoute.checkSentence_correct f).mp hb.symm⟩
  · rintro ⟨f,rfl,hf⟩
    rw [originalNumber_encode,(Yasuhara.OriginalRoute.checkSentence_correct f).mpr hf]

theorem originalNumber_false_iff (code : ℕ) :
    originalNumber code = some false ↔
      ∃ f : Original.Syntax 0, Encodable.encode f = code ∧ ¬ Original.eval f emptyEnv := by
  constructor
  · intro h
    obtain ⟨f,hf,hb⟩ := originalNumber_sound code false h
    exact ⟨f,hf,(Yasuhara.OriginalRoute.checkSentence_false_iff f).mp hb.symm⟩
  · rintro ⟨f,rfl,hf⟩
    rw [originalNumber_encode,(Yasuhara.OriginalRoute.checkSentence_false_iff f).mpr hf]

/-- A total characteristic function rejects both invalid codes and false sentences. -/
def accept (o : Option Bool) : Bool := o.getD false

theorem accept_primrec : Primrec accept := by
  have hs : Primrec₂ (fun (_ : Option Bool) (b : Bool) => b) := Primrec.snd
  have h := Primrec.option_casesOn Primrec.id (Primrec.const false) hs
  exact Primrec.of_eq h (fun o => by cases o <;> rfl)

theorem accept_true_iff (o : Option Bool) : accept o = true ↔ o = some true := by
  cases o with
  | none => simp [accept]
  | some b => cases b <;> simp [accept]

def checkNumber (code : ℕ) : Bool := accept (originalNumber code)

theorem checkNumber_primrec : Primrec checkNumber := accept_primrec.comp originalNumber_primrec

theorem checkNumber_computable : Computable checkNumber := checkNumber_primrec.to_comp

/-- Reuse the original sentence encoding, unchanged. -/
def sentenceCode (f : Original.Syntax 0) : ℕ := pack (Encoding.encodeFormula f)

theorem sentenceCode_eq_encode (f : Original.Syntax 0) : sentenceCode f = Encodable.encode f := rfl

theorem sentenceCode_injective : Function.Injective sentenceCode := by
  intro f g h
  exact Encodable.encode_injective h

theorem sentenceCode_primrec : Primrec sentenceCode := syntax_numeric_encode_primrec 0

/-- Independent semantic specification; no checker occurs in this definition. -/
def TrueSentenceCode (code : ℕ) : Prop :=
  ∃ f : Original.Syntax 0, sentenceCode f = code ∧ Original.eval f emptyEnv

theorem checkNumber_correct (code : ℕ) : checkNumber code = true ↔ TrueSentenceCode code :=
  (accept_true_iff _).trans (originalNumber_true_iff code)

theorem checkNumber_false_iff (code : ℕ) : checkNumber code = false ↔ ¬ TrueSentenceCode code := by
  rw [← checkNumber_correct code]
  cases checkNumber code <;> simp

theorem checkNumber_encode (f : Original.Syntax 0) :
    checkNumber (sentenceCode f) = Yasuhara.OriginalRoute.checkSentence f := by
  unfold checkNumber
  rw [sentenceCode_eq_encode,originalNumber_encode]
  rfl

theorem sentence_truth_iff (f : Original.Syntax 0) :
    checkNumber (sentenceCode f) = true ↔ Original.eval f emptyEnv := by
  rw [checkNumber_encode]
  exact Yasuhara.OriginalRoute.checkSentence_correct f

theorem sentence_false_iff (f : Original.Syntax 0) :
    checkNumber (sentenceCode f) = false ↔ ¬ Original.eval f emptyEnv := by
  rw [checkNumber_encode]
  exact Yasuhara.OriginalRoute.checkSentence_false_iff f

theorem trueSentenceCode_on_encoding (f : Original.Syntax 0) :
    TrueSentenceCode (sentenceCode f) ↔ Original.eval f emptyEnv :=
  (checkNumber_correct _).symm.trans (sentence_truth_iff f)

theorem malformed_rejected (code : ℕ) (h : ¬ ∃ f : Original.Syntax 0, sentenceCode f = code) :
    checkNumber code = false := by
  apply (checkNumber_false_iff code).mpr
  rintro ⟨f,hf,_⟩
  exact h ⟨f,hf⟩

theorem original_decode_failure (code : ℕ) (h : Encodable.decode (α := Original.Syntax 0) code = none) :
    originalNumber code = none := by
  apply (originalNumber_none_iff code).mpr
  rintro ⟨f,hf⟩
  rw [← hf,Encodable.encodek] at h
  cases h

theorem semantic_truth_has_primitive_recursive_decider :
    ∃ d : ℕ → Bool, Primrec d ∧ ∀ code,
      d code = true ↔ ∃ f : Original.Syntax 0, sentenceCode f = code ∧ Original.eval f emptyEnv :=
  ⟨checkNumber,checkNumber_primrec,checkNumber_correct⟩

theorem trueSentenceCodes_recursive : ComputablePred TrueSentenceCode := by
  classical
  have h : Primrec (fun code => decide (TrueSentenceCode code)) := by
    apply Primrec.of_eq checkNumber_primrec
    intro code
    apply bool_eq_of_true_iff
    simpa only [decide_eq_true_eq] using checkNumber_correct code
  exact ⟨inferInstance,h.to_comp⟩

/-- Semantic Presburger decidability via the explicit route, not Ps completeness. -/
theorem presburger_semantic_decidability :
    Function.Injective sentenceCode ∧ Primrec sentenceCode ∧ Primrec checkNumber ∧
      (∀ code, checkNumber code = true ↔ TrueSentenceCode code) ∧
      ComputablePred TrueSentenceCode :=
  ⟨sentenceCode_injective,sentenceCode_primrec,checkNumber_primrec,checkNumber_correct,trueSentenceCodes_recursive⟩

/-! Targeted closed regressions. -/
theorem empty_clause_true : clauseCheck [] = true := rfl

theorem empty_dnf_false : dnfCheck [] = false := rfl

theorem true_dnf_true : dnfCheck [[]] = true := rfl

theorem invalid_option_false : accept none = false := rfl

theorem false_option_false : accept (some false) = false := rfl

theorem true_option_true : accept (some true) = true := rfl

theorem zero_less_zero_false : atomCheck (.lt .zero .zero) = false := rfl

theorem zero_less_one_true : atomCheck (.lt .zero (.succ .zero)) = true := rfl

theorem modulus_one_true (s t : Term 0) : atomCheck (.cong 1 (by omega) s t) = true := by
  apply (atomCheck_correct _).mpr
  simp [Yasuhara.PositiveAtom.eval,Yasuhara.PositiveAtom.toAtom,Atom.eval,Cong,Nat.mod_one]

theorem closed_top_true : closedNumber (Encodable.encode (Formula.top : Sentence)) = some true := by
  rw [closedNumber_encode]
  have h : Yasuhara.Iteration.checkSentence (.top : Sentence) = true :=
    (Yasuhara.Iteration.checkSentence_correct _).mpr trivial
  rw [h]

theorem closed_bottom_false : closedNumber (Encodable.encode (Formula.bot : Sentence)) = some false := by
  rw [closedNumber_encode]
  have h : Yasuhara.Iteration.checkSentence (.bot : Sentence) = false :=
    (Yasuhara.Iteration.checkSentence_false_iff _).mpr (by intro h; exact h)
  rw [h]

theorem unbounded_successor_true :
    closedNumber (Encodable.encode Yasuhara.Iteration.unboundedSuccessor) = some true := by
  rw [closedNumber_encode,Yasuhara.Iteration.unboundedSuccessor_check]

theorem uniform_upper_bound_false :
    closedNumber (Encodable.encode Yasuhara.Iteration.uniformUpperBound) = some false := by
  rw [closedNumber_encode,Yasuhara.Iteration.uniformUpperBound_check]

theorem original_capture_true : checkNumber (sentenceCode Original.captureExample) = true := by
  rw [checkNumber_encode,Yasuhara.OriginalRoute.captureExample_check]

theorem original_zero_modulus (s t : Term 0) :
    checkNumber (sentenceCode (Original.congruent 0 s t)) = true ↔ s.eval emptyEnv = t.eval emptyEnv := by
  rw [checkNumber_encode]
  exact Yasuhara.OriginalRoute.zero_modulus_check_correct s t emptyEnv

theorem original_false_sentence :
    originalNumber (sentenceCode (Original.less (.zero : Term 0) .zero)) = some false := by
  rw [sentenceCode_eq_encode,originalNumber_encode,Yasuhara.OriginalRoute.zero_not_less_zero_check]

end YuTong.Presburger.ComputabilityFoundation.YasuharaTruth
