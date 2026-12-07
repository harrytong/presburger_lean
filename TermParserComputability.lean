module

public import IndexParserComputability

/-!
Stage 3a: exact token-valued term parsing, and primitive recursiveness for
each FIXED fuel and scope bound. The uniform theorem with fuel and scope as
inputs is not proved here. No Primcodable instance for Term is assumed.
The auxiliary parser is proved equal to the encoded output of parseTerm on
every input, including malformed input. This draft awaits compilation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.ComputabilityFoundation

abbrev TermTokens := List Encoding.Token

abbrev TermTokenPair := TermTokens × TermTokens

abbrev TermTokenResult := Option TermTokenPair

def encodeTermPair {n : ℕ} (p : Term n × TermTokens) : TermTokenPair :=
  (Encoding.encodeTerm p.1, p.2)

def variableTokens (p : IndexPair) : TermTokenPair :=
  (Encoding.Token.var :: Encoding.encodeIndex p.1, p.2)

theorem variableTokens_primrec : Primrec variableTokens := by
  exact (Primrec.list_cons.comp (Primrec.const Encoding.Token.var)
    (encodeIndex_primrec.comp Primrec.fst)).pair Primrec.snd

def successorTokens (p : TermTokenPair) : TermTokenPair :=
  (Encoding.Token.succ :: p.1, p.2)

theorem successorTokens_primrec : Primrec successorTokens := by
  exact (Primrec.list_cons.comp (Primrec.const Encoding.Token.succ)
    Primrec.fst).pair Primrec.snd

def additionTokens (p : TermTokenPair × TermTokenPair) : TermTokenPair :=
  (Encoding.Token.add :: (p.1.1 ++ p.2.1), p.2.2)

theorem additionTokens_primrec : Primrec additionTokens := by
  exact (Primrec.list_cons.comp (Primrec.const Encoding.Token.add)
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.snd)

def parseAdditionTokens (rec : TermTokens → TermTokenResult)
    (code : TermTokens) : TermTokenResult :=
  (rec code).bind (fun p => (rec p.2).map (fun q => additionTokens (p, q)))

theorem parseAdditionTokens_primrec (rec : TermTokens → TermTokenResult)
    (hr : Primrec rec) : Primrec (parseAdditionTokens rec) := by
  have hsecond : Primrec (fun p : TermTokenPair =>
      (rec p.2).map (fun q => additionTokens (p, q))) :=
    Primrec.option_map (hr.comp Primrec.snd) additionTokens_primrec
  have hg : Primrec₂ (fun (_ : TermTokens) (p : TermTokenPair) =>
      (rec p.2).map (fun q => additionTokens (p, q))) :=
    hsecond.comp Primrec.snd
  exact Primrec.option_bind hr hg

def termHeadStep (rec : TermTokens → TermTokenResult) (n : ℕ)
    (p : Encoding.Token × TermTokens) : TermTokenResult :=
  if p.1 = Encoding.Token.zero then some ([Encoding.Token.zero], p.2)
  else if p.1 = Encoding.Token.var then (readScopedIndex n p.2).map variableTokens
  else if p.1 = Encoding.Token.succ then (rec p.2).map successorTokens
  else if p.1 = Encoding.Token.add then parseAdditionTokens rec p.2
  else none

theorem termHeadStep_primrec (rec : TermTokens → TermTokenResult) (n : ℕ)
    (hr : Primrec rec) : Primrec (termHeadStep rec n) := by
  have ht : Primrec (fun p : Encoding.Token × TermTokens => p.1) := Primrec.fst
  have htail : Primrec (fun p : Encoding.Token × TermTokens => p.2) := Primrec.snd
  have hz : Primrec (fun p : Encoding.Token × TermTokens =>
      some ([Encoding.Token.zero], p.2)) :=
    Primrec.option_some.comp ((Primrec.const [Encoding.Token.zero]).pair htail)
  have hv : Primrec (fun p : Encoding.Token × TermTokens =>
      (readScopedIndex n p.2).map variableTokens) :=
    (Primrec.option_map₁ variableTokens_primrec).comp
      (readScopedIndex_primrec.comp (Primrec.const n) htail)
  have hs : Primrec (fun p : Encoding.Token × TermTokens =>
      (rec p.2).map successorTokens) :=
    (Primrec.option_map₁ successorTokens_primrec).comp (hr.comp htail)
  have ha : Primrec (fun p : Encoding.Token × TermTokens =>
      parseAdditionTokens rec p.2) := (parseAdditionTokens_primrec rec hr).comp htail
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.zero)) hz
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.var)) hv
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.succ)) hs
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.add)) ha
          (Primrec.const none))))

def termParseStep (rec : TermTokens → TermTokenResult) (n : ℕ)
    (code : TermTokens) : TermTokenResult :=
  List.casesOn code none (fun t rest => termHeadStep rec n (t, rest))

theorem termParseStep_primrec (rec : TermTokens → TermTokenResult) (n : ℕ)
    (hr : Primrec rec) : Primrec (termParseStep rec n) := by
  have hs : Primrec₂ (fun (_ : TermTokens) (p : Encoding.Token × TermTokens) =>
      termHeadStep rec n p) := (termHeadStep_primrec rec n hr).comp Primrec.snd
  exact Primrec.list_casesOn Primrec.id (Primrec.const (none : TermTokenResult)) hs

def parseTermTokens : ℕ → ℕ → TermTokens → TermTokenResult
  | 0, _, _ => none
  | fuel + 1, n, code => termParseStep (parseTermTokens fuel n) n code

/-- Non-uniform result: fuel and scope are fixed parameters in the conclusion. -/
theorem parseTermTokens_fixed_primrec (fuel n : ℕ) :
    Primrec (parseTermTokens fuel n) := by
  induction fuel with
  | zero => exact Primrec.const (none : TermTokenResult)
  | succ fuel ih => exact termParseStep_primrec (parseTermTokens fuel n) n ih

theorem parseTermTokens_fixed_computable (fuel n : ℕ) :
    Computable (parseTermTokens fuel n) := (parseTermTokens_fixed_primrec fuel n).to_comp

/-- Exact correspondence with the original scoped parser, for every fuel/input. -/
theorem parseTermTokens_correct (fuel n : ℕ) (code : TermTokens) :
    parseTermTokens fuel n code =
      (Encoding.parseTerm fuel n code).map encodeTermPair := by
  induction fuel generalizing code with
  | zero => rfl
  | succ fuel ih =>
    cases code with
    | nil => rfl
    | cons t tail =>
      cases t with
      | zero => rfl
      | var =>
        cases hd : Encoding.readIndex tail with
        | none =>
          simp [parseTermTokens, termParseStep, termHeadStep,
            readScopedIndex, Encoding.parseTerm, hd]
        | some p =>
          rcases p with ⟨i, rest⟩
          by_cases hi : i < n <;>
            simp [parseTermTokens, termParseStep, termHeadStep, readScopedIndex,
              Encoding.parseTerm, hd, hi, variableTokens, encodeTermPair, Encoding.encodeTerm]
      | succ =>
        cases hd : Encoding.parseTerm fuel n tail with
        | none =>
          simp [parseTermTokens, termParseStep, termHeadStep, ih,
            Encoding.parseTerm, hd]
        | some p =>
          rcases p with ⟨s, rest⟩
          simp [parseTermTokens, termParseStep, termHeadStep, ih,
            Encoding.parseTerm, hd, successorTokens, encodeTermPair, Encoding.encodeTerm]
      | add =>
        cases hs : Encoding.parseTerm fuel n tail with
        | none =>
          simp [parseTermTokens, termParseStep, termHeadStep, parseAdditionTokens,
            ih, Encoding.parseTerm, hs]
        | some p =>
          rcases p with ⟨s, rest⟩
          cases ht : Encoding.parseTerm fuel n rest with
          | none =>
            simp [parseTermTokens, termParseStep, termHeadStep, parseAdditionTokens,
              ih, Encoding.parseTerm, hs, ht, encodeTermPair]
          | some q =>
            rcases q with ⟨t, suffix⟩
            simp [parseTermTokens, termParseStep, termHeadStep, parseAdditionTokens,
              ih, Encoding.parseTerm, hs, ht, encodeTermPair, additionTokens, Encoding.encodeTerm]
      | indexStep | indexEnd | eq | neg | conj | disj | imp | iff | ex | all => rfl

theorem parseTermTokens_none_iff (fuel n : ℕ) (code : TermTokens) :
    parseTermTokens fuel n code = none ↔ Encoding.parseTerm fuel n code = none := by
  rw [parseTermTokens_correct]
  cases Encoding.parseTerm fuel n code <;> simp

theorem parseTermTokens_encode {n : ℕ} (t : Term n) (fuel : ℕ) (rest : TermTokens)
    (hf : Encoding.termSize t ≤ fuel) :
    parseTermTokens fuel n (Encoding.encodeTerm t ++ rest) =
      some (Encoding.encodeTerm t, rest) := by
  rw [parseTermTokens_correct, Encoding.parseTerm_encode t fuel rest hf]
  rfl

/-- Term encoding loses no information at any fixed scope. -/
theorem encodeTerm_injective {n : ℕ} :
    Function.Injective (Encoding.encodeTerm (n := n)) := by
  intro s t h
  let fuel := Encoding.termSize s + Encoding.termSize t
  have hs : Encoding.parseTerm fuel n (Encoding.encodeTerm s) = some (s, []) := by
    simpa using Encoding.parseTerm_encode s fuel [] (by dsimp [fuel]; omega)
  have ht : Encoding.parseTerm fuel n (Encoding.encodeTerm t) = some (t, []) := by
    simpa using Encoding.parseTerm_encode t fuel [] (by dsimp [fuel]; omega)
  rw [h, ht] at hs
  exact (congrArg Prod.fst (Option.some.inj hs)).symm

/-- The earlier parser's encoded output has a direct primitive-recursion proof
for every fixed fuel and scope; no coding instance for Term is presupposed. -/
theorem encodedParseTerm_fixed_primrec (fuel n : ℕ) :
    Primrec (fun code : TermTokens =>
      (Encoding.parseTerm fuel n code).map encodeTermPair) := by
  exact (parseTermTokens_fixed_primrec fuel n).of_eq (parseTermTokens_correct fuel n)

def parsePackedTerm (fuel n number : ℕ) : TermTokenResult :=
  (unpack number).bind (parseTermTokens fuel n)

theorem parsePackedTerm_fixed_primrec (fuel n : ℕ) :
    Primrec (parsePackedTerm fuel n) := by
  exact (Primrec.option_bind₁ (parseTermTokens_fixed_primrec fuel n)).comp unpack_primrec

theorem parsePackedTerm_pack (fuel n : ℕ) (code : TermTokens) :
    parsePackedTerm fuel n (pack code) =
      (Encoding.parseTerm fuel n code).map encodeTermPair := by
  simp only [parsePackedTerm, unpack_pack, Option.bind_some]
  exact parseTermTokens_correct fuel n code

/-- Future goal only: this definition is not a theorem or an assumed premise. -/
def RemainingUniformTermParserComputability : Prop :=
  Computable (fun p : ℕ × ℕ × TermTokens => parseTermTokens p.1 p.2.1 p.2.2)

end YuTong.Presburger.ComputabilityFoundation
