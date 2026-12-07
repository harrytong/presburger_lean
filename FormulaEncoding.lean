module

public import OriginalLanguage

/-!
Finite-alphabet encodings of the original equality-only language.


The alphabet is finite, variables use unary indices, and the scoped decoder
rejects references outside the current environment. A re-encoding check makes
acceptance canonical. No claim of formal Turing-machine computability is made
by this module; that remains a separate theorem to construct.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Encoding

inductive Token where
  | zero | var | indexStep | indexEnd | succ | add
  | eq | neg | conj | disj | imp | iff | ex | all
  deriving DecidableEq, Repr

def alphabet : List Token :=
  [.zero, .var, .indexStep, .indexEnd, .succ, .add,
   .eq, .neg, .conj, .disj, .imp, .iff, .ex, .all]

theorem alphabet_complete (t : Token) : t ∈ alphabet := by
  cases t <;> decide

def encodeIndex : ℕ → List Token
  | 0 => [.indexEnd]
  | i + 1 => .indexStep :: encodeIndex i

def readIndex : List Token → Option (ℕ × List Token)
  | .indexEnd :: rest => some (0, rest)
  | .indexStep :: rest => do
      let (i, tail) ← readIndex rest
      pure (i + 1, tail)
  | _ => none

theorem readIndex_encode (i : ℕ) (rest : List Token) :
    readIndex (encodeIndex i ++ rest) = some (i, rest) := by
  induction i with
  | zero => rfl
  | succ i ih => simp [encodeIndex, readIndex, ih]

def encodeTerm {n : ℕ} : Term n → List Token
  | .zero => [.zero]
  | .var i => .var :: encodeIndex i.val
  | .succ t => .succ :: encodeTerm t
  | .add s t => .add :: (encodeTerm s ++ encodeTerm t)

def termSize {n : ℕ} : Term n → ℕ
  | .zero => 1
  | .var _ => 1
  | .succ t => 1 + termSize t
  | .add s t => 1 + termSize s + termSize t

/-- Fuel bounds recursive syntax depth; it is derived from input length. -/
def parseTerm : ℕ → (n : ℕ) → List Token → Option (Term n × List Token)
  | 0, _, _ => none
  | fuel + 1, n, code =>
    match code with
    | .zero :: rest => some (.zero, rest)
    | .var :: rest => do
        let (i, tail) ← readIndex rest
        if h : i < n then pure (.var ⟨i, h⟩, tail) else none
    | .succ :: rest => do
        let (t, tail) ← parseTerm fuel n rest
        pure (.succ t, tail)
    | .add :: rest => do
        let (s, tail) ← parseTerm fuel n rest
        let (t, tail') ← parseTerm fuel n tail
        pure (.add s t, tail')
    | _ => none

theorem termSize_le_length {n : ℕ} (t : Term n) :
    termSize t ≤ (encodeTerm t).length := by
  induction t with
  | zero => exact Nat.le_refl 1
  | var i => simp [termSize, encodeTerm]
  | succ t ih => simp only [termSize, encodeTerm, List.length_cons]; omega
  | add s t ihs iht =>
    simp only [termSize, encodeTerm, List.length_cons, List.length_append]
    omega

theorem parseTerm_encode {n : ℕ} (t : Term n) (fuel : ℕ) (rest : List Token)
    (hf : termSize t ≤ fuel) :
    parseTerm fuel n (encodeTerm t ++ rest) = some (t, rest) := by
  induction t generalizing fuel rest with
  | zero =>
    cases fuel with
    | zero => simp [termSize] at hf
    | succ fuel => rfl
  | var i =>
    cases fuel with
    | zero => simp [termSize] at hf
    | succ fuel =>
      simp [encodeTerm, parseTerm, readIndex_encode, i.isLt]
  | succ t ih =>
    cases fuel with
    | zero => simp [termSize] at hf
    | succ fuel =>
      have ht : termSize t ≤ fuel := by simp only [termSize] at hf; omega
      simp [encodeTerm, parseTerm, ih fuel rest ht]
  | add s t ihs iht =>
    cases fuel with
    | zero => simp [termSize] at hf
    | succ fuel =>
      have hs : termSize s ≤ fuel := by simp only [termSize] at hf; omega
      have ht : termSize t ≤ fuel := by simp only [termSize] at hf; omega
      simp [encodeTerm, parseTerm, List.append_assoc,
        ihs fuel (encodeTerm t ++ rest) hs, iht fuel rest ht]

def encodeFormula : {n : ℕ} → Original.Syntax n → List Token
  | _, .eq s t => .eq :: (encodeTerm s ++ encodeTerm t)
  | _, .neg p => .neg :: encodeFormula p
  | _, .conj p q => .conj :: (encodeFormula p ++ encodeFormula q)
  | _, .disj p q => .disj :: (encodeFormula p ++ encodeFormula q)
  | _, .imp p q => .imp :: (encodeFormula p ++ encodeFormula q)
  | _, .iff p q => .iff :: (encodeFormula p ++ encodeFormula q)
  | _, .ex p => .ex :: encodeFormula p
  | _, .all p => .all :: encodeFormula p

def formulaSize : {n : ℕ} → Original.Syntax n → ℕ
  | _, .eq s t => 1 + termSize s + termSize t
  | _, .neg p => 1 + formulaSize p
  | _, .conj p q => 1 + formulaSize p + formulaSize q
  | _, .disj p q => 1 + formulaSize p + formulaSize q
  | _, .imp p q => 1 + formulaSize p + formulaSize q
  | _, .iff p q => 1 + formulaSize p + formulaSize q
  | _, .ex p => 1 + formulaSize p
  | _, .all p => 1 + formulaSize p

def parseFormula : ℕ → (n : ℕ) → List Token → Option (Original.Syntax n × List Token)
  | 0, _, _ => none
  | fuel + 1, n, code =>
    match code with
    | .eq :: rest => do
        let (s, tail) ← parseTerm fuel n rest
        let (t, tail') ← parseTerm fuel n tail
        pure (.eq s t, tail')
    | .neg :: rest => do
        let (p, tail) ← parseFormula fuel n rest
        pure (.neg p, tail)
    | .conj :: rest => do
        let (p, tail) ← parseFormula fuel n rest
        let (q, tail') ← parseFormula fuel n tail
        pure (.conj p q, tail')
    | .disj :: rest => do
        let (p, tail) ← parseFormula fuel n rest
        let (q, tail') ← parseFormula fuel n tail
        pure (.disj p q, tail')
    | .imp :: rest => do
        let (p, tail) ← parseFormula fuel n rest
        let (q, tail') ← parseFormula fuel n tail
        pure (.imp p q, tail')
    | .iff :: rest => do
        let (p, tail) ← parseFormula fuel n rest
        let (q, tail') ← parseFormula fuel n tail
        pure (.iff p q, tail')
    | .ex :: rest => do
        let (p, tail) ← parseFormula fuel (n + 1) rest
        pure (.ex p, tail)
    | .all :: rest => do
        let (p, tail) ← parseFormula fuel (n + 1) rest
        pure (.all p, tail)
    | _ => none

theorem formulaSize_le_length {n : ℕ} (f : Original.Syntax n) :
    formulaSize f ≤ (encodeFormula f).length := by
  induction f with
  | eq s t =>
    have hs := termSize_le_length s
    have ht := termSize_le_length t
    simp only [formulaSize, encodeFormula, List.length_cons, List.length_append]
    omega
  | neg p ih => simp only [formulaSize, encodeFormula, List.length_cons]; omega
  | conj p q ihp ihq =>
    simp only [formulaSize, encodeFormula, List.length_cons, List.length_append]; omega
  | disj p q ihp ihq =>
    simp only [formulaSize, encodeFormula, List.length_cons, List.length_append]; omega
  | imp p q ihp ihq =>
    simp only [formulaSize, encodeFormula, List.length_cons, List.length_append]; omega
  | iff p q ihp ihq =>
    simp only [formulaSize, encodeFormula, List.length_cons, List.length_append]; omega
  | ex p ih => simp only [formulaSize, encodeFormula, List.length_cons]; omega
  | all p ih => simp only [formulaSize, encodeFormula, List.length_cons]; omega

theorem parseFormula_encode {n : ℕ} (f : Original.Syntax n) (fuel : ℕ) (rest : List Token)
    (hf : formulaSize f ≤ fuel) :
    parseFormula fuel n (encodeFormula f ++ rest) = some (f, rest) := by
  induction f generalizing fuel rest with
  | eq s t =>
    cases fuel with
    | zero => simp [formulaSize] at hf
    | succ fuel =>
      have hs : termSize s ≤ fuel := by simp only [formulaSize] at hf; omega
      have ht : termSize t ≤ fuel := by simp only [formulaSize] at hf; omega
      simp [encodeFormula, parseFormula, List.append_assoc,
        parseTerm_encode s fuel (encodeTerm t ++ rest) hs, parseTerm_encode t fuel rest ht]
  | neg p ih =>
    cases fuel with
    | zero => simp [formulaSize] at hf
    | succ fuel =>
      have hp : formulaSize p ≤ fuel := by simp only [formulaSize] at hf; omega
      simp [encodeFormula, parseFormula, ih fuel rest hp]
  | conj p q ihp ihq =>
    cases fuel with
    | zero => simp [formulaSize] at hf
    | succ fuel =>
      have hp : formulaSize p ≤ fuel := by simp only [formulaSize] at hf; omega
      have hq : formulaSize q ≤ fuel := by simp only [formulaSize] at hf; omega
      simp [encodeFormula, parseFormula, List.append_assoc,
        ihp fuel (encodeFormula q ++ rest) hp, ihq fuel rest hq]
  | disj p q ihp ihq =>
    cases fuel with
    | zero => simp [formulaSize] at hf
    | succ fuel =>
      have hp : formulaSize p ≤ fuel := by simp only [formulaSize] at hf; omega
      have hq : formulaSize q ≤ fuel := by simp only [formulaSize] at hf; omega
      simp [encodeFormula, parseFormula, List.append_assoc,
        ihp fuel (encodeFormula q ++ rest) hp, ihq fuel rest hq]
  | imp p q ihp ihq =>
    cases fuel with
    | zero => simp [formulaSize] at hf
    | succ fuel =>
      have hp : formulaSize p ≤ fuel := by simp only [formulaSize] at hf; omega
      have hq : formulaSize q ≤ fuel := by simp only [formulaSize] at hf; omega
      simp [encodeFormula, parseFormula, List.append_assoc,
        ihp fuel (encodeFormula q ++ rest) hp, ihq fuel rest hq]
  | iff p q ihp ihq =>
    cases fuel with
    | zero => simp [formulaSize] at hf
    | succ fuel =>
      have hp : formulaSize p ≤ fuel := by simp only [formulaSize] at hf; omega
      have hq : formulaSize q ≤ fuel := by simp only [formulaSize] at hf; omega
      simp [encodeFormula, parseFormula, List.append_assoc,
        ihp fuel (encodeFormula q ++ rest) hp, ihq fuel rest hq]
  | ex p ih =>
    cases fuel with
    | zero => simp [formulaSize] at hf
    | succ fuel =>
      have hp : formulaSize p ≤ fuel := by simp only [formulaSize] at hf; omega
      simp [encodeFormula, parseFormula, ih fuel rest hp]
  | all p ih =>
    cases fuel with
    | zero => simp [formulaSize] at hf
    | succ fuel =>
      have hp : formulaSize p ≤ fuel := by simp only [formulaSize] at hf; omega
      simp [encodeFormula, parseFormula, ih fuel rest hp]

/-- Scope-aware canonical decoding; leftover tokens and failed checks reject. -/
def decode (n : ℕ) (code : List Token) : Option (Original.Syntax n) :=
  match parseFormula (code.length + 1) n code with
  | some (f, []) => if encodeFormula f = code then some f else none
  | _ => none

theorem decode_encode {n : ℕ} (f : Original.Syntax n) :
    decode n (encodeFormula f) = some f := by
  have hf : formulaSize f ≤ (encodeFormula f).length + 1 :=
    Nat.le_trans (formulaSize_le_length f) (Nat.le_succ _)
  have hp := parseFormula_encode f ((encodeFormula f).length + 1) [] hf
  simp only [List.append_nil] at hp
  simp [decode, hp]

theorem decode_sound (n : ℕ) (code : List Token) (f : Original.Syntax n)
    (h : decode n code = some f) : encodeFormula f = code := by
  cases hp : parseFormula (code.length + 1) n code with
  | none => simp [decode, hp] at h
  | some result =>
    rcases result with ⟨g, rest⟩
    cases rest with
    | nil =>
      by_cases hg : encodeFormula g = code
      · have heq : g = f := by simpa [decode, hp, hg] using h
        subst f
        exact hg
      · simp [decode, hp, hg] at h
    | cons t rest => simp [decode, hp] at h

theorem encodeFormula_injective {n : ℕ} :
    Function.Injective (encodeFormula (n := n)) := by
  intro f g h
  have hd := congrArg (decode n) h
  simpa only [decode_encode, Option.some.injEq] using hd

def WellFormed (n : ℕ) (code : List Token) : Prop :=
  ∃ f : Original.Syntax n, encodeFormula f = code

theorem decode_none_iff (n : ℕ) (code : List Token) :
    decode n code = none ↔ ¬ WellFormed n code := by
  constructor
  · intro h
    rintro ⟨f, hf⟩
    have hd : decode n code = some f := by rw [← hf]; exact decode_encode f
    rw [h] at hd
    cases hd
  · intro h
    cases hd : decode n code with
    | none => rfl
    | some f => exact False.elim (h ⟨f, decode_sound n code f hd⟩)

def valid (n : ℕ) (code : List Token) : Bool :=
  match decode n code with
  | none => false
  | some _ => true

theorem valid_correct (n : ℕ) (code : List Token) :
    valid n code = true ↔ WellFormed n code := by
  cases hd : decode n code with
  | none =>
    have hn := (decode_none_iff n code).mp hd
    simp [valid, hd, hn]
  | some f =>
    have hw : WellFormed n code := ⟨f, decode_sound n code f hd⟩
    simp [valid, hd, hw]

/-- Invalid strings are rejected (false); use valid 0 to distinguish them
from well-formed sentences that are false in the natural numbers. -/
def checkEncoded (code : List Token) : Bool :=
  match decode 0 code with
  | none => false
  | some f => Original.checkSentence f

/-- Independent specification: the string encodes a semantically true sentence. -/
def EncodedTrue (code : List Token) : Prop :=
  ∃ f : Original.Syntax 0, encodeFormula f = code ∧ Original.eval f emptyEnv

theorem checkEncoded_on_encoding (f : Original.Syntax 0) :
    checkEncoded (encodeFormula f) = Original.checkSentence f := by
  simp [checkEncoded, decode_encode]

theorem checkEncoded_correct (code : List Token) :
    checkEncoded code = true ↔ EncodedTrue code := by
  cases hd : decode 0 code with
  | none =>
    constructor
    · intro h
      simp [checkEncoded, hd] at h
    · rintro ⟨f, hf, _⟩
      have hdf : decode 0 code = some f := by rw [← hf]; exact decode_encode f
      rw [hd] at hdf
      cases hdf
  | some f =>
    constructor
    · intro h
      have hc : Original.checkSentence f = true := by simpa [checkEncoded, hd] using h
      exact ⟨f, decode_sound 0 code f hd, (Original.checkSentence_correct f).mp hc⟩
    · rintro ⟨g, hg, htrue⟩
      have hdf := decode_sound 0 code f hd
      have hfg : f = g := encodeFormula_injective (hdf.trans hg.symm)
      subst g
      simpa [checkEncoded, hd] using (Original.checkSentence_correct f).mpr htrue

theorem invalid_rejected (code : List Token) (h : ¬ WellFormed 0 code) :
    checkEncoded code = false := by
  have hd := (decode_none_iff 0 code).mpr h
  simp [checkEncoded, hd]

/-! Concrete malformed-input and binder-scope regression proofs. -/

theorem empty_rejected : decode 0 [] = none := rfl

theorem truncated_rejected : decode 0 [.neg] = none := rfl

theorem unbound_variable_rejected :
    decode 0 [.eq, .var, .indexEnd, .zero] = none := rfl

theorem trailing_token_rejected :
    decode 0 [.eq, .zero, .zero, .zero] = none := rfl

theorem bound_variable_accepted :
    decode 0 [.all, .eq, .var, .indexEnd, .var, .indexEnd] =
      some (Original.Syntax.all (.eq (.var 0) (.var 0))) := rfl

end YuTong.Presburger.Encoding
