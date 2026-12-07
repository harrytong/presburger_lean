module

public import ScopedSyntaxComputability

/-!
An injective token encoding for the complete working Formula language,
and primitive recursiveness of the original-to-core translation on codes.
 This module does not assume a
Primcodable Formula instance or prove computability of the full solver.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace YuTong.Presburger.CoreTranslation

abbrev Tokens := List Encoding.Token

/-- indexStep is an escape at formula boundaries, never an original formula tag.
Its following tag distinguishes order, congruence, top, and bottom. -/
def encodeAtom {n : ℕ} : Atom n → Tokens
  | .eq s t => .eq :: (Encoding.encodeTerm s ++ Encoding.encodeTerm t)
  | .lt s t => .indexStep :: .eq :: (Encoding.encodeTerm s ++ Encoding.encodeTerm t)
  | .cong k _ s t => .indexStep :: .var ::
      (Encoding.encodeIndex k ++ Encoding.encodeTerm s ++ Encoding.encodeTerm t)

def atomSize {n : ℕ} : Atom n → ℕ
  | .eq s t => 1 + Encoding.termSize s + Encoding.termSize t
  | .lt s t => 1 + Encoding.termSize s + Encoding.termSize t
  | .cong _ _ s t => 1 + Encoding.termSize s + Encoding.termSize t

def encodeCore : {n : ℕ} → Formula n → Tokens
  | _, .atom a => encodeAtom a
  | _, .top => [.indexStep, .zero]
  | _, .bot => [.indexStep, .succ]
  | _, .neg p => .neg :: encodeCore p
  | _, .conj p q => .conj :: (encodeCore p ++ encodeCore q)
  | _, .disj p q => .disj :: (encodeCore p ++ encodeCore q)
  | _, .imp p q => .imp :: (encodeCore p ++ encodeCore q)
  | _, .iff p q => .iff :: (encodeCore p ++ encodeCore q)
  | _, .ex p => .ex :: encodeCore p
  | _, .all p => .all :: encodeCore p

def coreSize : {n : ℕ} → Formula n → ℕ
  | _, .atom a => atomSize a
  | _, .top => 1
  | _, .bot => 1
  | _, .neg p => 1 + coreSize p
  | _, .conj p q => 1 + coreSize p + coreSize q
  | _, .disj p q => 1 + coreSize p + coreSize q
  | _, .imp p q => 1 + coreSize p + coreSize q
  | _, .iff p q => 1 + coreSize p + coreSize q
  | _, .ex p => 1 + coreSize p
  | _, .all p => 1 + coreSize p

/-- This typed parser is used to prove injectivity of the chosen code.
Its primitive recursiveness is not claimed by this module. -/
def parseCore : ℕ → (n : ℕ) → Tokens → Option (Formula n × Tokens)
  | 0, _, _ => none
  | fuel + 1, n, code =>
    match code with
    | .eq :: rest => do
        let (s, tail) ← Encoding.parseTerm fuel n rest
        let (t, tail') ← Encoding.parseTerm fuel n tail
        pure (.atom (.eq s t), tail')
    | .indexStep :: .zero :: rest => some (.top, rest)
    | .indexStep :: .succ :: rest => some (.bot, rest)
    | .indexStep :: .eq :: rest => do
        let (s, tail) ← Encoding.parseTerm fuel n rest
        let (t, tail') ← Encoding.parseTerm fuel n tail
        pure (.atom (.lt s t), tail')
    | .indexStep :: .var :: rest => do
        let (k, tail) ← Encoding.readIndex rest
        if hk : 0 < k then do
          let (s, tail') ← Encoding.parseTerm fuel n tail
          let (t, tail'') ← Encoding.parseTerm fuel n tail'
          pure (.atom (.cong k hk s t), tail'')
        else none
    | .neg :: rest => do
        let (p, tail) ← parseCore fuel n rest
        pure (.neg p, tail)
    | .conj :: rest => do
        let (p, tail) ← parseCore fuel n rest
        let (q, tail') ← parseCore fuel n tail
        pure (.conj p q, tail')
    | .disj :: rest => do
        let (p, tail) ← parseCore fuel n rest
        let (q, tail') ← parseCore fuel n tail
        pure (.disj p q, tail')
    | .imp :: rest => do
        let (p, tail) ← parseCore fuel n rest
        let (q, tail') ← parseCore fuel n tail
        pure (.imp p q, tail')
    | .iff :: rest => do
        let (p, tail) ← parseCore fuel n rest
        let (q, tail') ← parseCore fuel n tail
        pure (.iff p q, tail')
    | .ex :: rest => do
        let (p, tail) ← parseCore fuel (n + 1) rest
        pure (.ex p, tail)
    | .all :: rest => do
        let (p, tail) ← parseCore fuel (n + 1) rest
        pure (.all p, tail)
    | _ => none

theorem atomSize_le_length {n : ℕ} (a : Atom n) :
    atomSize a ≤ (encodeAtom a).length := by
  cases a with
  | eq s t =>
    have hs := Encoding.termSize_le_length s
    have ht := Encoding.termSize_le_length t
    simp only [atomSize, encodeAtom, List.length_cons, List.length_append]
    omega
  | lt s t =>
    have hs := Encoding.termSize_le_length s
    have ht := Encoding.termSize_le_length t
    simp only [atomSize, encodeAtom, List.length_cons, List.length_append]
    omega
  | cong k hk s t =>
    have hs := Encoding.termSize_le_length s
    have ht := Encoding.termSize_le_length t
    simp only [atomSize, encodeAtom, List.length_cons, List.length_append]
    omega

theorem coreSize_le_length {n : ℕ} (f : Formula n) :
    coreSize f ≤ (encodeCore f).length := by
  induction f with
  | atom a => exact atomSize_le_length a
  | top => change 1 ≤ 2; decide
  | bot => change 1 ≤ 2; decide
  | neg p ih => simp only [coreSize, encodeCore, List.length_cons]; omega
  | conj p q ihp ihq =>
    simp only [coreSize, encodeCore, List.length_cons, List.length_append]; omega
  | disj p q ihp ihq =>
    simp only [coreSize, encodeCore, List.length_cons, List.length_append]; omega
  | imp p q ihp ihq =>
    simp only [coreSize, encodeCore, List.length_cons, List.length_append]; omega
  | iff p q ihp ihq =>
    simp only [coreSize, encodeCore, List.length_cons, List.length_append]; omega
  | ex p ih => simp only [coreSize, encodeCore, List.length_cons]; omega
  | all p ih => simp only [coreSize, encodeCore, List.length_cons]; omega

theorem parseCore_atom_encode {n : ℕ} (a : Atom n) (fuel : ℕ) (rest : Tokens)
    (hf : atomSize a ≤ fuel) :
    parseCore fuel n (encodeAtom a ++ rest) = some (.atom a, rest) := by
  cases fuel with
  | zero => cases a <;> simp [atomSize] at hf
  | succ fuel =>
    cases a with
    | eq s t =>
      have hs : Encoding.termSize s ≤ fuel := by simp only [atomSize] at hf; omega
      have ht : Encoding.termSize t ≤ fuel := by simp only [atomSize] at hf; omega
      simp [encodeAtom, parseCore, List.append_assoc,
        Encoding.parseTerm_encode s fuel (Encoding.encodeTerm t ++ rest) hs,
        Encoding.parseTerm_encode t fuel rest ht]
    | lt s t =>
      have hs : Encoding.termSize s ≤ fuel := by simp only [atomSize] at hf; omega
      have ht : Encoding.termSize t ≤ fuel := by simp only [atomSize] at hf; omega
      simp [encodeAtom, parseCore, List.append_assoc,
        Encoding.parseTerm_encode s fuel (Encoding.encodeTerm t ++ rest) hs,
        Encoding.parseTerm_encode t fuel rest ht]
    | cong k hk s t =>
      have hs : Encoding.termSize s ≤ fuel := by simp only [atomSize] at hf; omega
      have ht : Encoding.termSize t ≤ fuel := by simp only [atomSize] at hf; omega
      simp [encodeAtom, parseCore, List.append_assoc, Encoding.readIndex_encode, hk,
        Encoding.parseTerm_encode s fuel (Encoding.encodeTerm t ++ rest) hs,
        Encoding.parseTerm_encode t fuel rest ht]

theorem parseCore_encode {n : ℕ} (f : Formula n) (fuel : ℕ) (rest : Tokens)
    (hf : coreSize f ≤ fuel) :
    parseCore fuel n (encodeCore f ++ rest) = some (f, rest) := by
  induction f generalizing fuel rest with
  | atom a => exact parseCore_atom_encode a fuel rest hf
  | top =>
    cases fuel with
    | zero => simp [coreSize] at hf
    | succ fuel => rfl
  | bot =>
    cases fuel with
    | zero => simp [coreSize] at hf
    | succ fuel => rfl
  | neg p ih =>
    cases fuel with
    | zero => simp [coreSize] at hf
    | succ fuel =>
      have hp : coreSize p ≤ fuel := by simp only [coreSize] at hf; omega
      simp [encodeCore, parseCore, ih fuel rest hp]
  | conj p q ihp ihq =>
    cases fuel with
    | zero => simp [coreSize] at hf
    | succ fuel =>
      have hp : coreSize p ≤ fuel := by simp only [coreSize] at hf; omega
      have hq : coreSize q ≤ fuel := by simp only [coreSize] at hf; omega
      simp [encodeCore, parseCore, List.append_assoc,
        ihp fuel (encodeCore q ++ rest) hp, ihq fuel rest hq]
  | disj p q ihp ihq =>
    cases fuel with
    | zero => simp [coreSize] at hf
    | succ fuel =>
      have hp : coreSize p ≤ fuel := by simp only [coreSize] at hf; omega
      have hq : coreSize q ≤ fuel := by simp only [coreSize] at hf; omega
      simp [encodeCore, parseCore, List.append_assoc,
        ihp fuel (encodeCore q ++ rest) hp, ihq fuel rest hq]
  | imp p q ihp ihq =>
    cases fuel with
    | zero => simp [coreSize] at hf
    | succ fuel =>
      have hp : coreSize p ≤ fuel := by simp only [coreSize] at hf; omega
      have hq : coreSize q ≤ fuel := by simp only [coreSize] at hf; omega
      simp [encodeCore, parseCore, List.append_assoc,
        ihp fuel (encodeCore q ++ rest) hp, ihq fuel rest hq]
  | iff p q ihp ihq =>
    cases fuel with
    | zero => simp [coreSize] at hf
    | succ fuel =>
      have hp : coreSize p ≤ fuel := by simp only [coreSize] at hf; omega
      have hq : coreSize q ≤ fuel := by simp only [coreSize] at hf; omega
      simp [encodeCore, parseCore, List.append_assoc,
        ihp fuel (encodeCore q ++ rest) hp, ihq fuel rest hq]
  | ex p ih =>
    cases fuel with
    | zero => simp [coreSize] at hf
    | succ fuel =>
      have hp : coreSize p ≤ fuel := by simp only [coreSize] at hf; omega
      simp [encodeCore, parseCore, ih fuel rest hp]
  | all p ih =>
    cases fuel with
    | zero => simp [coreSize] at hf
    | succ fuel =>
      have hp : coreSize p ≤ fuel := by simp only [coreSize] at hf; omega
      simp [encodeCore, parseCore, ih fuel rest hp]

/-- Scope-aware canonical decoding; leftover tokens and failed checks reject. -/
def decodeCore (n : ℕ) (code : Tokens) : Option (Formula n) :=
  match parseCore (code.length + 1) n code with
  | some (f, []) => if encodeCore f = code then some f else none
  | _ => none

theorem decodeCore_encode {n : ℕ} (f : Formula n) :
    decodeCore n (encodeCore f) = some f := by
  have hf : coreSize f ≤ (encodeCore f).length + 1 :=
    Nat.le_trans (coreSize_le_length f) (Nat.le_succ _)
  have hp := parseCore_encode f ((encodeCore f).length + 1) [] hf
  simp only [List.append_nil] at hp
  simp [decodeCore, hp]

theorem decodeCore_sound (n : ℕ) (code : Tokens) (f : Formula n)
    (h : decodeCore n code = some f) : encodeCore f = code := by
  cases hp : parseCore (code.length + 1) n code with
  | none => simp [decodeCore, hp] at h
  | some result =>
    rcases result with ⟨g, rest⟩
    cases rest with
    | nil =>
      by_cases hg : encodeCore g = code
      · have heq : g = f := by simpa [decodeCore, hp, hg] using h
        subst f
        exact hg
      · simp [decodeCore, hp, hg] at h
    | cons t rest => simp [decodeCore, hp] at h

theorem encodeCore_injective {n : ℕ} :
    Function.Injective (encodeCore (n := n)) := by
  intro f g h
  have hd := congrArg (decodeCore n) h
  simpa only [decodeCore_encode, Option.some.injEq] using hd

/-- A round-tripping code for all core formulas. This is Encodable only:
no primitive-recursive decoding assumption is introduced. -/
instance coreEncodable (n : ℕ) : Encodable (Formula n) where
  encode f := ComputabilityFoundation.pack (encodeCore f)
  decode number := (ComputabilityFoundation.unpack number).bind (decodeCore n)
  encodek f := by simp [ComputabilityFoundation.unpack_pack, decodeCore_encode]

theorem core_encode_eq {n : ℕ} (f : Formula n) :
    Encodable.encode f = ComputabilityFoundation.pack (encodeCore f) := rfl

/-- Exact structural agreement, not merely semantic equivalence. -/
theorem encodeCore_toCore : {n : ℕ} → (f : Original.Syntax n) →
    encodeCore (Original.toCore f) = Encoding.encodeFormula f
  | _, .eq s t => rfl
  | _, .neg p => by simp only [Original.toCore, encodeCore, Encoding.encodeFormula, encodeCore_toCore p]
  | _, .conj p q => by simp only [Original.toCore, encodeCore, Encoding.encodeFormula, encodeCore_toCore p, encodeCore_toCore q]
  | _, .disj p q => by simp only [Original.toCore, encodeCore, Encoding.encodeFormula, encodeCore_toCore p, encodeCore_toCore q]
  | _, .imp p q => by simp only [Original.toCore, encodeCore, Encoding.encodeFormula, encodeCore_toCore p, encodeCore_toCore q]
  | _, .iff p q => by simp only [Original.toCore, encodeCore, Encoding.encodeFormula, encodeCore_toCore p, encodeCore_toCore q]
  | _, .ex p => by simp only [Original.toCore, encodeCore, Encoding.encodeFormula, encodeCore_toCore p]
  | _, .all p => by simp only [Original.toCore, encodeCore, Encoding.encodeFormula, encodeCore_toCore p]

theorem decodeCore_original {n : ℕ} (f : Original.Syntax n) :
    decodeCore n (Encoding.encodeFormula f) = some (Original.toCore f) := by
  rw [← encodeCore_toCore f]
  exact decodeCore_encode (Original.toCore f)

/-- Reuse checked input validation: the target encoding agrees on this fragment. -/
def translateTokens (n : ℕ) (code : Tokens) : Option Tokens :=
  ComputabilityFoundation.canonicalDecodeTokens n code

theorem translateTokens_primrec : Primrec₂ translateTokens :=
  ComputabilityFoundation.canonicalDecodeTokens_primrec

theorem translateTokens_computable : Computable₂ translateTokens :=
  translateTokens_primrec.to_comp

theorem translateTokens_exact (n : ℕ) (code : Tokens) :
    translateTokens n code =
      (Encoding.decode n code).map (fun f => encodeCore (Original.toCore f)) := by
  change ComputabilityFoundation.canonicalDecodeTokens n code = _
  rw [ComputabilityFoundation.canonicalDecodeTokens_eq_decode]
  cases Encoding.decode n code with
  | none => rfl
  | some f => simp only [Option.map_some, encodeCore_toCore]

theorem translateTokens_on_encoding {n : ℕ} (f : Original.Syntax n) :
    translateTokens n (Encoding.encodeFormula f) = some (encodeCore (Original.toCore f)) := by
  rw [translateTokens_exact, Encoding.decode_encode]
  rfl

/-- Actual translation followed by the target encoder is primitive recursive. -/
theorem encoded_toCore_primrec (n : ℕ) :
    Primrec (fun f : Original.Syntax n => encodeCore (Original.toCore f)) := by
  exact Primrec.of_eq (ComputabilityFoundation.syntax_token_encode_primrec n)
    (fun f => (encodeCore_toCore f).symm)

theorem encoded_toCore_computable (n : ℕ) :
    Computable (fun f : Original.Syntax n => encodeCore (Original.toCore f)) :=
  (encoded_toCore_primrec n).to_comp

theorem translateTokens_some_iff (n : ℕ) (code output : Tokens) :
    translateTokens n code = some output ↔
      ∃ f : Original.Syntax n, Encoding.decode n code = some f ∧
        output = encodeCore (Original.toCore f) := by
  rw [translateTokens_exact]
  cases hd : Encoding.decode n code with
  | none => simp
  | some f => simp [eq_comm]

/-- Every successful translation decodes to the exact core tree and preserves meaning. -/
theorem translateTokens_correct (n : ℕ) (code output : Tokens)
    (h : translateTokens n code = some output) :
    ∃ f : Original.Syntax n, Encoding.encodeFormula f = code ∧
      decodeCore n output = some (Original.toCore f) ∧
      ∀ ρ : Env n, (Original.toCore f).eval ρ ↔ Original.eval f ρ := by
  rcases (translateTokens_some_iff n code output).mp h with ⟨f, hf, he⟩
  subst output
  exact ⟨f, Encoding.decode_sound n code f hf,
    decodeCore_encode (Original.toCore f), Original.toCore_correct f⟩

theorem translateTokens_invalid (n : ℕ) (code : Tokens)
    (h : ¬ Encoding.WellFormed n code) : translateTokens n code = none := by
  rw [translateTokens_exact, (Encoding.decode_none_iff n code).mpr h]
  rfl

/-- Numeric output encoding, still for the same exact translation. -/
theorem numeric_toCore_primrec (n : ℕ) :
    Primrec (fun f : Original.Syntax n =>
      ComputabilityFoundation.pack (encodeCore (Original.toCore f))) :=
  ComputabilityFoundation.pack_primrec.comp (encoded_toCore_primrec n)

/-- Two examples outside the original equality-only fragment. -/
theorem top_roundtrip : decodeCore 0 (encodeCore (Formula.top : Formula 0)) = some .top :=
  decodeCore_encode .top

theorem congruence_roundtrip :
    decodeCore 0 (encodeCore (.atom (.cong 3 (by decide) .zero .zero) : Formula 0)) =
      some (.atom (.cong 3 (by decide) .zero .zero)) :=
  decodeCore_encode _

end YuTong.Presburger.CoreTranslation
