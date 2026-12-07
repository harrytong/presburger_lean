module

public import YasuharaUniformNormalization
public import YasuharaStep2Computability

/-!
Linearization with fuel, variable scope, and input tokens all varying.
The result carries a coefficient and remainder-term tokens, rather than a
scope-indexed output type. Exact agreement with Paper.linearize is proved.
This isolates the token collector from earlier alternative elimination imports.
The rest of this module builds the unchanged explicit Yasuhara Step 2.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaUniformStep2

abbrev LinearCodeValue := ℕ × TermTokens
abbrev LinearCodePair := LinearCodeValue × TermTokens
abbrev LinearCodeResult := Option LinearCodePair

def encodeLinearValue {n : ℕ} (a : Paper.Linear n) : LinearCodeValue :=
  (a.coefficient, Encoding.encodeTerm a.rest)

def linearCodeParsed (n : ℕ) (p : Term (n + 1) × TermTokens) : LinearCodePair :=
  (encodeLinearValue (Paper.linearize p.1), p.2)

def linearCodeVariable (p : IndexPair) : LinearCodePair :=
  if p.1 = 0 then ((1, [Encoding.Token.zero]), p.2)
  else ((0, Encoding.Token.var :: Encoding.encodeIndex (p.1 - 1)), p.2)

theorem linearCodeVariable_primrec : Primrec linearCodeVariable := by
  have hv : Primrec (fun p : IndexPair =>
      Encoding.Token.var :: Encoding.encodeIndex (p.1 - 1)) :=
    Primrec.list_cons.comp (Primrec.const Encoding.Token.var)
      (encodeIndex_primrec.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)))
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    ((Primrec.const (1, [Encoding.Token.zero])).pair Primrec.snd)
    (((Primrec.const 0).pair hv).pair Primrec.snd)

theorem linearCodeVariable_correct (n : ℕ) (i : Fin (n + 1)) (tail : TermTokens) :
    linearCodeVariable (i.val, tail) = linearCodeParsed n (Term.var i, tail) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [linearCodeVariable, linearCodeParsed, encodeLinearValue, Paper.linearize, Encoding.encodeTerm]
  · simp [linearCodeVariable, linearCodeParsed, encodeLinearValue, Paper.linearize,
      Encoding.encodeTerm, Fin.val_succ]

def linearCodeSuccessor (p : LinearCodePair) : LinearCodePair :=
  ((p.1.1, Encoding.Token.succ :: p.1.2), p.2)

def linearCodeAddition (p : LinearCodePair × LinearCodePair) : LinearCodePair :=
  ((p.1.1.1 + p.2.1.1, Encoding.Token.add :: (p.1.1.2 ++ p.2.1.2)), p.2.2)

theorem linearCodeSuccessor_primrec : Primrec linearCodeSuccessor :=
  ((Primrec.fst.comp Primrec.fst).pair
    (Primrec.list_cons.comp (Primrec.const Encoding.Token.succ) (Primrec.snd.comp Primrec.fst))).pair Primrec.snd

theorem linearCodeAddition_primrec : Primrec linearCodeAddition := by
  have hl : Primrec (fun p : LinearCodePair × LinearCodePair => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hr : Primrec (fun p : LinearCodePair × LinearCodePair => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  exact ((Primrec.nat_add.comp (Primrec.fst.comp hl) (Primrec.fst.comp hr)).pair
    (Primrec.list_cons.comp (Primrec.const Encoding.Token.add)
      (Primrec.list_append.comp (Primrec.snd.comp hl) (Primrec.snd.comp hr)))).pair
        (Primrec.snd.comp Primrec.snd)

def parseLinearCodeAddition (rec : TermTokens → LinearCodeResult) (code : TermTokens) : LinearCodeResult :=
  (rec code).bind (fun p => (rec p.2).map (fun q => linearCodeAddition (p, q)))

theorem parseLinearCodeAddition_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → TermTokens → LinearCodeResult) (hr : Primrec₂ rec) :
    Primrec₂ (fun a code => parseLinearCodeAddition (rec a) code) := by
  have hsecond : Primrec (fun p : α × LinearCodePair =>
      (rec p.1 p.2.2).map (fun q => linearCodeAddition (p.2, q))) :=
    Primrec.option_map (hr.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (linearCodeAddition_primrec.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have hg : Primrec₂ (fun (p : α × TermTokens) (r : LinearCodePair) =>
      (rec p.1 r.2).map (fun q => linearCodeAddition (r, q))) :=
    hsecond.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.option_bind hr hg

def linearCodeHeadStep (rec : TermTokens → LinearCodeResult) (n : ℕ)
    (p : Encoding.Token × TermTokens) : LinearCodeResult :=
  if p.1 = .zero then some ((0, [Encoding.Token.zero]), p.2)
  else if p.1 = .var then (readScopedIndex (n + 1) p.2).map linearCodeVariable
  else if p.1 = .succ then (rec p.2).map linearCodeSuccessor
  else if p.1 = .add then parseLinearCodeAddition rec p.2
  else none

def linearCodeStep (rec : TermTokens → LinearCodeResult) (n : ℕ)
    (code : TermTokens) : LinearCodeResult :=
  List.casesOn code none (fun tag tail => linearCodeHeadStep rec n (tag, tail))

def parseLinearCode : ℕ → ℕ → TermTokens → LinearCodeResult
  | 0, _, _ => none
  | fuel + 1, n, code => linearCodeStep (parseLinearCode fuel n) n code

theorem linearCodeHeadStep_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → TermTokens → LinearCodeResult) (scope : α → ℕ)
    (hr : Primrec₂ rec) (hn : Primrec scope) :
    Primrec₂ (fun a p => linearCodeHeadStep (rec a) (scope a) p) := by
  have ht : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hz : Primrec (fun p : α × (Encoding.Token × TermTokens) =>
      some ((0, [Encoding.Token.zero]), p.2.2)) :=
    Primrec.option_some.comp ((Primrec.const (0, [Encoding.Token.zero])).pair hc)
  have hv : Primrec (fun p : α × (Encoding.Token × TermTokens) =>
      (readScopedIndex (scope p.1 + 1) p.2.2).map linearCodeVariable) :=
    (Primrec.option_map₁ linearCodeVariable_primrec).comp
      (readScopedIndex_primrec.comp (Primrec.succ.comp (hn.comp Primrec.fst)) hc)
  have hs : Primrec (fun p : α × (Encoding.Token × TermTokens) =>
      (rec p.1 p.2.2).map linearCodeSuccessor) :=
    (Primrec.option_map₁ linearCodeSuccessor_primrec).comp (hr.comp Primrec.fst hc)
  have ha : Primrec (fun p : α × (Encoding.Token × TermTokens) =>
      parseLinearCodeAddition (rec p.1) p.2.2) :=
    (parseLinearCodeAddition_parameterized_primrec rec hr).comp Primrec.fst hc
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.zero)) hz
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.var)) hv
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.succ)) hs
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.add)) ha (Primrec.const none))))

theorem linearCodeStep_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → TermTokens → LinearCodeResult) (scope : α → ℕ)
    (hr : Primrec₂ rec) (hn : Primrec scope) :
    Primrec₂ (fun a code => linearCodeStep (rec a) (scope a) code) :=
  Primrec.list_casesOn Primrec.snd (Primrec.const (none : LinearCodeResult))
    ((linearCodeHeadStep_parameterized_primrec rec scope hr hn).comp
      (Primrec.fst.comp Primrec.fst) Primrec.snd)

/-- Exact output agreement, including rejection and unconsumed suffixes. -/
theorem parseLinearCode_correct (fuel n : ℕ) (code : TermTokens) :
    parseLinearCode fuel n code =
      (Encoding.parseTerm fuel (n + 1) code).map (linearCodeParsed n) := by
  induction fuel generalizing code with
  | zero => rfl
  | succ fuel ih =>
    cases code with
    | nil => rfl
    | cons tag tail =>
      cases tag with
      | zero => rfl
      | var =>
        cases hd : Encoding.readIndex tail with
        | none =>
          simp [parseLinearCode, linearCodeStep, linearCodeHeadStep, readScopedIndex, Encoding.parseTerm, hd]
        | some p =>
          rcases p with ⟨i, rest⟩
          by_cases hi : i ≤ n
          · have hv := linearCodeVariable_correct n (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (n + 1)) rest
            simpa [parseLinearCode, linearCodeStep, linearCodeHeadStep, readScopedIndex,
              Encoding.parseTerm, hd, hi] using congrArg some hv
          · simp [parseLinearCode, linearCodeStep, linearCodeHeadStep, readScopedIndex,
              Encoding.parseTerm, hd, hi]
      | succ =>
        cases hd : Encoding.parseTerm fuel (n + 1) tail with
        | none => simp [parseLinearCode, linearCodeStep, linearCodeHeadStep, ih, Encoding.parseTerm, hd]
        | some p =>
          rcases p with ⟨t, rest⟩
          simp [parseLinearCode, linearCodeStep, linearCodeHeadStep, ih, Encoding.parseTerm,
            hd, linearCodeSuccessor, linearCodeParsed, encodeLinearValue, Paper.linearize,
            Paper.Linear.plusOne, Encoding.encodeTerm]
      | add =>
        cases hs : Encoding.parseTerm fuel (n + 1) tail with
        | none =>
          simp [parseLinearCode, linearCodeStep, linearCodeHeadStep, parseLinearCodeAddition,
            ih, Encoding.parseTerm, hs]
        | some p =>
          rcases p with ⟨s, middle⟩
          cases ht : Encoding.parseTerm fuel (n + 1) middle with
          | none =>
            simp [parseLinearCode, linearCodeStep, linearCodeHeadStep, parseLinearCodeAddition,
              ih, Encoding.parseTerm, hs, ht, linearCodeParsed]
          | some q =>
            rcases q with ⟨t, rest⟩
            simp [parseLinearCode, linearCodeStep, linearCodeHeadStep, parseLinearCodeAddition,
              ih, Encoding.parseTerm, hs, ht, linearCodeAddition, linearCodeParsed,
              encodeLinearValue, Paper.linearize, Encoding.encodeTerm]
      | indexStep | indexEnd | eq | neg | conj | disj | imp | iff | ex | all => rfl

theorem parseLinearCode_suffix (fuel n : ℕ) (code : TermTokens) (a : LinearCodeValue) (rest : TermTokens)
    (h : parseLinearCode fuel n code = some (a, rest)) : TokenSuffix rest code := by
  rw [parseLinearCode_correct] at h
  cases hd : Encoding.parseTerm fuel (n + 1) code with
  | none => simp [hd] at h
  | some p =>
    rcases p with ⟨t, tail⟩
    have hp : (encodeLinearValue (Paper.linearize t), tail) = (a, rest) := by
      simpa [hd, linearCodeParsed] using h
    have hr : tail = rest := congrArg Prod.snd hp
    subst rest
    have he : parseTermTokens fuel (n + 1) code = some (Encoding.encodeTerm t, tail) := by
      rw [parseTermTokens_correct, hd]
      rfl
    exact parseTermTokens_suffix fuel (n + 1) code (Encoding.encodeTerm t) tail he

abbrev LinearCodeTable := List (TermTokens × LinearCodeResult)

def linearCodeLookup (table : LinearCodeTable) (code : TermTokens) : LinearCodeResult :=
  table.foldr (fun p answer => if p.1 = code then p.2 else answer) none

theorem linearCodeLookup_primrec : Primrec₂ linearCodeLookup := by
  have hs : Primrec₂ (fun (a : LinearCodeTable × TermTokens)
      (p : (TermTokens × LinearCodeResult) × LinearCodeResult) =>
        if p.1.1 = a.2 then p.1.2 else p.2) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const (none : LinearCodeResult)) hs

theorem linearCodeLookup_map (codes : List TermTokens) (f : TermTokens → LinearCodeResult)
    (code : TermTokens) (h : code ∈ codes) :
    linearCodeLookup (codes.map (fun s => (s, f s))) code = f code := by
  induction codes generalizing code with
  | nil => simp at h
  | cons s codes ih =>
    by_cases hs : s = code
    · subst s
      simp [linearCodeLookup]
    · have hc : code ∈ codes := by
        rcases List.mem_cons.mp h with he | hm
        · exact False.elim (hs he.symm)
        · exact hm
      simpa [linearCodeLookup, hs] using ih code hc

def linearCodeTableUpdate (p : ℕ × TermTokens) (table : LinearCodeTable) : LinearCodeTable :=
  (tokenSuffixes p.2).map (fun code => (code, linearCodeStep (linearCodeLookup table) p.1 code))

theorem linearCodeTableUpdate_primrec : Primrec₂ linearCodeTableUpdate := by
  have hl : Primrec₂ (fun (a : (ℕ × TermTokens) × LinearCodeTable) code => linearCodeLookup a.2 code) :=
    linearCodeLookup_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hn : Primrec (fun a : (ℕ × TermTokens) × LinearCodeTable => a.1.1) := Primrec.fst.comp Primrec.fst
  have hs := linearCodeStep_parameterized_primrec
    (fun (a : (ℕ × TermTokens) × LinearCodeTable) code => linearCodeLookup a.2 code)
    (fun a => a.1.1) hl hn
  exact Primrec.list_map (tokenSuffixes_primrec.comp (Primrec.snd.comp Primrec.fst)) (Primrec.snd.pair hs)

def linearCodeTable (fuel n : ℕ) (root : TermTokens) : LinearCodeTable :=
  Nat.rec (motive := fun _ => LinearCodeTable) []
    (fun _ table => linearCodeTableUpdate (n, root) table) fuel

theorem linearCodeTable_primrec :
    Primrec₂ (fun (p : ℕ × TermTokens) fuel => linearCodeTable fuel p.1 p.2) := by
  have hs : Primrec₂ (fun (p : ℕ × TermTokens) (r : ℕ × LinearCodeTable) =>
      linearCodeTableUpdate p r.2) :=
    linearCodeTableUpdate_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec (Primrec.const ([] : LinearCodeTable)) hs

theorem linearCodeStep_table_correct (fuel n : ℕ) (root : TermTokens) (table : LinearCodeTable)
    (hlookup : ∀ code, TokenSuffix code root → linearCodeLookup table code = parseLinearCode fuel n code)
    (code : TermTokens) (hcode : TokenSuffix code root) :
    linearCodeStep (linearCodeLookup table) n code = parseLinearCode (fuel + 1) n code := by
  change linearCodeStep (linearCodeLookup table) n code = linearCodeStep (parseLinearCode fuel n) n code
  cases code with
  | nil => rfl
  | cons tag tail =>
    have htail : TokenSuffix tail root := tokenSuffix_trans (tokenSuffix_tail tag tail) hcode
    cases tag with
    | succ =>
      change (linearCodeLookup table tail).map linearCodeSuccessor =
        (parseLinearCode fuel n tail).map linearCodeSuccessor
      rw [hlookup tail htail]
    | add =>
      change parseLinearCodeAddition (linearCodeLookup table) tail =
        parseLinearCodeAddition (parseLinearCode fuel n) tail
      unfold parseLinearCodeAddition
      rw [hlookup tail htail]
      cases hd : parseLinearCode fuel n tail with
      | none => rfl
      | some p =>
        have hrest : TokenSuffix p.2 root :=
          tokenSuffix_trans (parseLinearCode_suffix fuel n tail p.1 p.2 hd) htail
        change (linearCodeLookup table p.2).map (fun q => linearCodeAddition (p, q)) =
          (parseLinearCode fuel n p.2).map (fun q => linearCodeAddition (p, q))
        rw [hlookup p.2 hrest]
    | zero | var | indexStep | indexEnd | eq | neg | conj | disj | imp | iff | ex | all => rfl

theorem linearCodeTable_correct (fuel n : ℕ) (root code : TermTokens) (hcode : TokenSuffix code root) :
    linearCodeLookup (linearCodeTable fuel n root) code = parseLinearCode fuel n code := by
  induction fuel generalizing code with
  | zero => rfl
  | succ fuel ih =>
    change linearCodeLookup (linearCodeTableUpdate (n, root) (linearCodeTable fuel n root)) code = _
    unfold linearCodeTableUpdate
    rw [linearCodeLookup_map _ _ code (tokenSuffixes_complete hcode)]
    apply linearCodeStep_table_correct fuel n root (linearCodeTable fuel n root)
    · intro suffix hs
      exact ih suffix hs
    · exact hcode

def uniformLinearCodeParser (p : ℕ × ℕ × TermTokens) : LinearCodeResult :=
  linearCodeLookup (linearCodeTable p.1 p.2.1 p.2.2) p.2.2

theorem uniformLinearCodeParser_primrec : Primrec uniformLinearCodeParser :=
  linearCodeLookup_primrec.comp (linearCodeTable_primrec.comp Primrec.snd Primrec.fst)
    (Primrec.snd.comp Primrec.snd)

theorem uniformLinearCodeParser_correct (p : ℕ × ℕ × TermTokens) :
    uniformLinearCodeParser p = parseLinearCode p.1 p.2.1 p.2.2 :=
  linearCodeTable_correct p.1 p.2.1 p.2.2 p.2.2 (tokenSuffix_refl p.2.2)

theorem parseLinearCode_uniform_primrec :
    Primrec (fun p : ℕ × ℕ × TermTokens => parseLinearCode p.1 p.2.1 p.2.2) :=
  Primrec.of_eq uniformLinearCodeParser_primrec uniformLinearCodeParser_correct

theorem parseLinearCode_encode {n : ℕ} (t : Term (n + 1)) (fuel : ℕ) (rest : TermTokens)
    (hf : Encoding.termSize t ≤ fuel) :
    parseLinearCode fuel n (Encoding.encodeTerm t ++ rest) =
      some (encodeLinearValue (Paper.linearize t), rest) := by
  rw [parseLinearCode_correct, Encoding.parseTerm_encode t fuel rest hf]
  rfl

/-- Input-derived fuel and canonical validation; no external bound is assumed. -/
def linearCodeFromInput (n : ℕ) (code : TermTokens) : Option LinearCodeValue :=
  if termCanonicalValid (n + 1) code = true then
    (parseLinearCode (code.length + 1) n code).map Prod.fst
  else none

theorem linearCodeFromInput_primrec : Primrec₂ linearCodeFromInput := by
  have hp : Primrec (fun p : ℕ × TermTokens => parseLinearCode (p.2.length + 1) p.1 p.2) :=
    parseLinearCode_uniform_primrec.comp
      ((Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)).pair Primrec.id)
  have hv : Primrec (fun p : ℕ × TermTokens => termCanonicalValid (p.1 + 1) p.2) :=
    termCanonicalValid_primrec.comp (Primrec.succ.comp Primrec.fst) Primrec.snd
  exact Primrec.ite (Primrec.eq.comp hv (Primrec.const true))
    ((Primrec.option_map₁ (Primrec.fst : Primrec (fun p : LinearCodePair => p.1))).comp hp)
    (Primrec.const none)

theorem linearCodeFromInput_encode {n : ℕ} (t : Term (n + 1)) :
    linearCodeFromInput n (Encoding.encodeTerm t) = some (encodeLinearValue (Paper.linearize t)) := by
  have hv : termCanonicalValid (n + 1) (Encoding.encodeTerm t) = true := by
    rw [termCanonicalValid_eq_valid]
    simp [termValid, decodeTerm_encode]
  have hf : Encoding.termSize t ≤ (Encoding.encodeTerm t).length + 1 :=
    Nat.le_trans (Encoding.termSize_le_length t) (Nat.le_succ _)
  have hp := parseLinearCode_encode t ((Encoding.encodeTerm t).length + 1) [] hf
  simp only [List.append_nil] at hp
  simp [linearCodeFromInput, hv, hp]

/-- Agreement also covers every malformed input, including trailing tokens. -/
theorem linearCodeFromInput_correct (n : ℕ) (code : TermTokens) :
    linearCodeFromInput n code =
      (decodeTerm (n + 1) code).map (fun t => encodeLinearValue (Paper.linearize t)) := by
  cases hd : decodeTerm (n + 1) code with
  | none => simp [linearCodeFromInput, termCanonicalValid_eq_valid, termValid, hd]
  | some t =>
    have he := decodeTerm_sound (n + 1) code t hd
    rw [← he]
    exact linearCodeFromInput_encode t

/-- This theorem is uniform in both the scope and the encoded term. -/
theorem encodedLinearize_uniform_primrec :
    Primrec (fun p : ℕ × TermTokens =>
      (decodeTerm (p.1 + 1) p.2).map (fun t => encodeLinearValue (Paper.linearize t))) :=
  Primrec.of_eq linearCodeFromInput_primrec (fun p => linearCodeFromInput_correct p.1 p.2)

theorem linearCodeFromInput_computable : Computable₂ linearCodeFromInput :=
  linearCodeFromInput_primrec.to_comp

/-- Accepted output reconstructs exactly the existing remainder term. -/
theorem linearCodeFromInput_sound (n : ℕ) (code : TermTokens) (a : LinearCodeValue)
    (h : linearCodeFromInput n code = some a) :
    ∃ t : Term (n + 1), decodeTerm (n + 1) code = some t ∧
      a = encodeLinearValue (Paper.linearize t) := by
  rw [linearCodeFromInput_correct] at h
  cases hd : decodeTerm (n + 1) code with
  | none => simp [hd] at h
  | some t =>
    have he : encodeLinearValue (Paper.linearize t) = a := by simpa [hd] using h
    exact ⟨t, rfl, he.symm⟩

/-- The accepted numeric coefficient and remainder have the old semantics. -/
theorem linearCodeFromInput_semantics (n : ℕ) (code : TermTokens) (a : LinearCodeValue)
    (h : linearCodeFromInput n code = some a) :
    ∃ t : Term (n + 1), ∃ r : Term n,
      decodeTerm (n + 1) code = some t ∧ Encoding.encodeTerm r = a.2 ∧
      ∀ (x : ℕ) (ρ : Env n), a.1 * x + r.eval ρ = t.eval (push x ρ) := by
  obtain ⟨t, ht, ha⟩ := linearCodeFromInput_sound n code a h
  refine ⟨t, (Paper.linearize t).rest, ht, ?_, ?_⟩
  · rw [ha]
    rfl
  · intro x ρ
    rw [ha]
    exact Paper.linearize_correct t x ρ


abbrev BoundCode := PositiveCoefficient × TermTokens × TermTokens
abbrev ResidueCode := PositiveCoefficient × PositiveCoefficient × ℕ
abbrev NormalCode := YasuharaUniformLiterals.PositiveCode ⊕ (BoundCode ⊕ (BoundCode ⊕ ResidueCode))
abbrev NormalDNF := List (List NormalCode)

/-- Name the existing instances so nested callback products reuse them. -/
instance normalCodePrimcodable : Primcodable NormalCode := inferInstance
instance normalClausePrimcodable : Primcodable (List NormalCode) := inferInstance
instance normalDNFPrimcodable : Primcodable NormalDNF := inferInstance

def normalCode {n : ℕ} : Yasuhara.Step2.NormalAtom n → NormalCode
  | .guard a => .inl (YasuharaUniformLiterals.positiveCode a)
  | .upper k hk r s => .inr (.inl (⟨k,hk⟩,Encoding.encodeTerm r,Encoding.encodeTerm s))
  | .lower k hk r s => .inr (.inr (.inl (⟨k,hk⟩,Encoding.encodeTerm r,Encoding.encodeTerm s)))
  | .residue k hk N hN m => .inr (.inr (.inr (⟨k,hk⟩,⟨N,hN⟩,m)))

def outputCode {n : ℕ} (d : Yasuhara.Step2.DNF n) : NormalDNF := d.map (List.map normalCode)

theorem normalCode_encode {n : ℕ} (a : Yasuhara.Step2.NormalAtom n) :
    Encodable.encode (normalCode a) = Encodable.encode a := by
  cases a with
  | guard a => cases a <;> rfl
  | upper k hk r s => rfl
  | lower k hk r s => rfl
  | residue k hk N hN m => rfl

theorem outputCode_encode {n : ℕ} (d : Yasuhara.Step2.DNF n) :
    Encodable.encode (outputCode d) = YasuharaStep2Computability.packNormalDNF d :=
  YasuharaUniformLiterals.listCode_encode (List.map normalCode)
    (fun c => YasuharaUniformLiterals.listCode_encode normalCode normalCode_encode c) d

theorem outputCode_append {n : ℕ} (d e : Yasuhara.Step2.DNF n) :
    outputCode (d ++ e) = outputCode d ++ outputCode e := by
  simp only [outputCode,List.map_append]

def scaleCode (k : ℕ) (t : TermTokens) : TermTokens :=
  Nat.rec [.zero] (fun _ r => YasuharaUniformLiterals.addCode r t) k

theorem scaleCode_primrec : Primrec₂ scaleCode := by
  have hs : Primrec₂ (fun (t : TermTokens) (r : ℕ × TermTokens) =>
      YasuharaUniformLiterals.addCode r.2 t) :=
    YasuharaUniformLiterals.addCode_primrec.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  have h : Primrec₂ (fun (t : TermTokens) k => scaleCode k t) :=
    Primrec.nat_rec (Primrec.const [Encoding.Token.zero]) hs
  exact h.comp Primrec.snd Primrec.fst

theorem scaleCode_encode {n : ℕ} (k : ℕ) (t : Term n) :
    scaleCode k (Encoding.encodeTerm t) = Encoding.encodeTerm (Term.scale k t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change YasuharaUniformLiterals.addCode (scaleCode k (Encoding.encodeTerm t)) (Encoding.encodeTerm t) =
      YasuharaUniformLiterals.addCode (Encoding.encodeTerm (Term.scale k t)) (Encoding.encodeTerm t)
    exact congrArg (fun r => YasuharaUniformLiterals.addCode r (Encoding.encodeTerm t)) ih

def lessCode (a b : LinearCodeValue) : NormalCode :=
  if a.1 = b.1 then .inl (.inl (a.2,b.2))
  else if b.1 < a.1 then .inr (.inl (positiveGap b.1 a.1,a.2,b.2))
  else .inr (.inr (.inl (positiveGap a.1 b.1,a.2,b.2)))

theorem lessCode_primrec : Primrec₂ lessCode := by
  have ha : Primrec (fun p : LinearCodeValue × LinearCodeValue => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : LinearCodeValue × LinearCodeValue => p.2.1) := Primrec.fst.comp Primrec.snd
  have hr : Primrec (fun p : LinearCodeValue × LinearCodeValue => (p.1.2,p.2.2)) :=
    (Primrec.snd.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd)
  exact Primrec.ite (Primrec.eq.comp ha hb) (sumLeft_primrec.comp (sumLeft_primrec.comp hr))
    (Primrec.ite (Primrec.nat_lt.comp hb ha)
      (sumRight_primrec.comp (sumLeft_primrec.comp ((positiveGap_primrec.comp hb ha).pair hr)))
      (sumRight_primrec.comp (sumRight_primrec.comp (sumLeft_primrec.comp ((positiveGap_primrec.comp ha hb).pair hr)))))

theorem lessCode_exact {n : ℕ} (a b : Paper.Linear n) :
    lessCode (encodeLinearValue a) (encodeLinearValue b) = normalCode (Yasuhara.Step2.less a b) := by
  rw [← YasuharaStep2Computability.lessData_eq n a b]
  by_cases he : a.coefficient = b.coefficient
  · simp [lessCode,encodeLinearValue,YasuharaStep2Computability.lessData,he,normalCode,
      YasuharaUniformLiterals.positiveCode]
  · by_cases hg : b.coefficient < a.coefficient <;>
      simp [lessCode,encodeLinearValue,YasuharaStep2Computability.lessData,he,hg,
        YasuharaStep2Computability.normalEquiv,normalCode]

abbrev SplitCode := PositiveCoefficient × PositiveCoefficient × TermTokens

def splitCode (p : SplitCode) : NormalDNF :=
  (List.range p.2.1.val).map (fun m =>
    [Sum.inl (Sum.inr (p.2.1,p.2.2,YasuharaUniformLiterals.numeralCode m)),
     Sum.inr (Sum.inr (Sum.inr (p.1,p.2.1,m)))])

theorem splitCode_primrec : Primrec splitCode := by
  have hN : Primrec (fun p : SplitCode => p.2.1.val) :=
    positiveCoefficient_value_primrec.comp (Primrec.fst.comp Primrec.snd)
  have hg : Primrec₂ (fun (p : SplitCode) m =>
      (Sum.inl (Sum.inr (p.2.1,p.2.2,YasuharaUniformLiterals.numeralCode m)) : NormalCode)) :=
    sumLeft_primrec.comp (sumRight_primrec.comp
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair
          (YasuharaUniformLiterals.numeralCode_primrec.comp Primrec.snd))))
  have hr : Primrec₂ (fun (p : SplitCode) m =>
      (Sum.inr (Sum.inr (Sum.inr (p.1,p.2.1,m))) : NormalCode)) :=
    sumRight_primrec.comp (sumRight_primrec.comp (sumRight_primrec.comp
      ((Primrec.fst.comp Primrec.fst).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))))
  exact Primrec.list_map (Primrec.list_range.comp hN)
    (Primrec.list_cons.comp hg (YasuharaLiterals.singleton_primrec.comp hr))

theorem splitCode_exact {n : ℕ} (k N : PositiveCoefficient) (t : Term n) :
    splitCode (k,N,Encoding.encodeTerm t) =
      outputCode (Yasuhara.Step2.splitCongruence k.val k.property N.val N.property t) := by
  simp only [splitCode,outputCode,Yasuhara.Step2.splitCongruence,List.map_map]
  apply congrArg (fun f : ℕ → List NormalCode => (List.range N.val).map f)
  funext m
  simp [normalCode,YasuharaUniformLiterals.positiveCode,YasuharaUniformLiterals.numeralCode_encode n m]

abbrev DependentCode := PositiveCoefficient × PositiveCoefficient × TermTokens × TermTokens

def dependentCode (p : DependentCode) : NormalDNF :=
  splitCode (p.1,p.2.1,YasuharaUniformLiterals.addCode p.2.2.2 (scaleCode (p.2.1.val-1) p.2.2.1))

theorem dependentCode_primrec : Primrec dependentCode := by
  have hn : Primrec (fun p : DependentCode => p.2.1.val) :=
    positiveCoefficient_value_primrec.comp (Primrec.fst.comp Primrec.snd)
  have hr : Primrec (fun p : DependentCode => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec (fun p : DependentCode => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact splitCode_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
    (YasuharaUniformLiterals.addCode_primrec.comp hs (scaleCode_primrec.comp
      (Primrec.nat_sub.comp hn (Primrec.const 1)) hr))))

theorem dependentCode_exact {n : ℕ} (k N : PositiveCoefficient) (r s : Term n) :
    dependentCode (k,N,Encoding.encodeTerm r,Encoding.encodeTerm s) =
      outputCode (Yasuhara.Step2.dependentCongruence k.val k.property N.val N.property r s) := by
  unfold dependentCode
  rw [scaleCode_encode]
  exact splitCode_exact k N (.add s (Term.scale (N.val-1) r))

abbrev CongruenceCode := PositiveCoefficient × LinearCodeValue × LinearCodeValue

def congruenceCode (p : CongruenceCode) : NormalDNF :=
  if p.2.1.1 = p.2.2.1 then [[.inl (.inr (p.1,p.2.1.2,p.2.2.2))]]
  else if p.2.2.1 < p.2.1.1 then
    dependentCode (positiveGap p.2.2.1 p.2.1.1,p.1,p.2.1.2,p.2.2.2)
  else dependentCode (positiveGap p.2.1.1 p.2.2.1,p.1,p.2.2.2,p.2.1.2)

theorem congruenceCode_primrec : Primrec congruenceCode := by
  have ha : Primrec (fun p : CongruenceCode => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hb : Primrec (fun p : CongruenceCode => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr : Primrec (fun p : CongruenceCode => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hs : Primrec (fun p : CongruenceCode => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hg : Primrec (fun p : CongruenceCode => ([[Sum.inl (Sum.inr (p.1,p.2.1.2,p.2.2.2))]] : NormalDNF)) :=
    YasuharaLiterals.singleton_primrec.comp (YasuharaLiterals.singleton_primrec.comp
      (sumLeft_primrec.comp (sumRight_primrec.comp (Primrec.fst.pair (hr.pair hs)))))
  exact Primrec.ite (Primrec.eq.comp ha hb) hg
    (Primrec.ite (Primrec.nat_lt.comp hb ha)
      (dependentCode_primrec.comp ((positiveGap_primrec.comp hb ha).pair (Primrec.fst.pair (hr.pair hs))))
      (dependentCode_primrec.comp ((positiveGap_primrec.comp ha hb).pair (Primrec.fst.pair (hs.pair hr)))))

theorem congruenceCode_exact {n : ℕ} (N : PositiveCoefficient) (a b : Paper.Linear n) :
    congruenceCode (N,encodeLinearValue a,encodeLinearValue b) =
      outputCode (Yasuhara.Step2.congruence N.val N.property a b) := by
  rw [← YasuharaStep2Computability.congruenceData_eq n (N,a,b)]
  by_cases he : a.coefficient = b.coefficient
  · simp [congruenceCode,encodeLinearValue,YasuharaStep2Computability.congruenceData,he,
      outputCode,normalCode,YasuharaUniformLiterals.positiveCode]
  · by_cases hg : b.coefficient < a.coefficient <;>
      simp only [congruenceCode,encodeLinearValue,YasuharaStep2Computability.congruenceData,he,hg,
        ite_false,ite_true,YasuharaStep2Computability.dependentFields] <;>
      exact dependentCode_exact _ _ _ _

/-- Both terms are fully validated at input scope n+1. -/
def collectPair (n : ℕ) (p : YasuharaUniformLiterals.PairCode) : Option (LinearCodeValue × LinearCodeValue) :=
  (linearCodeFromInput n p.1).bind (fun a => (linearCodeFromInput n p.2).map (fun b => (a,b)))

theorem collectPair_primrec : Primrec₂ collectPair := by
  have hs : Primrec₂ (fun (p : ℕ × YasuharaUniformLiterals.PairCode) (a : LinearCodeValue) =>
      (linearCodeFromInput p.1 p.2.2).map (fun b => (a,b))) :=
    Primrec.option_map (linearCodeFromInput_primrec.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.option_bind (linearCodeFromInput_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) hs

theorem collectPair_correct (n : ℕ) (p : YasuharaUniformLiterals.PairCode) :
    collectPair n p = (YasuharaUniformLiterals.restorePair (n+1) p).map
      (fun st => (encodeLinearValue (Yasuhara.Step2.collect st.1),encodeLinearValue (Yasuhara.Step2.collect st.2))) := by
  unfold collectPair YasuharaUniformLiterals.restorePair
  rw [linearCodeFromInput_correct,linearCodeFromInput_correct]
  cases decodeTerm (n+1) p.1 <;> cases decodeTerm (n+1) p.2 <;> rfl

def lessRun (n : ℕ) (p : YasuharaUniformLiterals.PairCode) : Option NormalDNF :=
  (collectPair n p).map (fun ab => [[lessCode ab.1 ab.2]])

def congRun (n : ℕ) (p : YasuharaUniformLiterals.CongCode) : Option NormalDNF :=
  (collectPair n p.2).map (fun ab => congruenceCode (p.1,ab.1,ab.2))

def atomRun (n : ℕ) : YasuharaUniformLiterals.PositiveCode → Option NormalDNF :=
  Sum.elim (lessRun n) (congRun n)

theorem lessRun_primrec : Primrec₂ lessRun :=
  (Primrec.option_map₁ (YasuharaLiterals.singleton_primrec.comp
    (YasuharaLiterals.singleton_primrec.comp lessCode_primrec))).comp collectPair_primrec

theorem congRun_primrec : Primrec₂ congRun :=
  Primrec.option_map (collectPair_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
    (congruenceCode_primrec.comp ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))

theorem atomRun_primrec : Primrec₂ atomRun :=
  YasuharaUniformLiterals.scopeSum_primrec _ _ lessRun_primrec congRun_primrec

/-- Typed restoration is used only in specifications, never as a uniform computability premise. -/
def restorePositive (n : ℕ) : YasuharaUniformLiterals.PositiveCode → Option (Yasuhara.PositiveAtom n) :=
  Sum.elim (fun p => (YasuharaUniformLiterals.restorePair n p).map (fun st => .lt st.1 st.2))
    (fun c => (YasuharaUniformLiterals.restorePair n c.2).map (fun st => .cong c.1.val c.1.property st.1 st.2))

theorem restorePositive_encode {n : ℕ} (a : Yasuhara.PositiveAtom n) :
    restorePositive n (YasuharaUniformLiterals.positiveCode a) = some a := by
  cases a <;> simp [restorePositive,YasuharaUniformLiterals.positiveCode,YasuharaUniformLiterals.restorePair_encode]

theorem restorePositive_sound (n : ℕ) (p : YasuharaUniformLiterals.PositiveCode)
    (a : Yasuhara.PositiveAtom n) (h : restorePositive n p = some a) :
    YasuharaUniformLiterals.positiveCode a = p := by
  rcases p with p | c
  · change (YasuharaUniformLiterals.restorePair n p).map (fun st => Yasuhara.PositiveAtom.lt st.1 st.2) = some a at h
    cases hd : YasuharaUniformLiterals.restorePair n p with
    | none => simp [hd] at h
    | some st =>
      have he : Yasuhara.PositiveAtom.lt st.1 st.2 = a := by simpa [hd] using h
      rw [← he]
      exact congrArg Sum.inl (YasuharaUniformLiterals.restorePair_sound n p st hd)
  · change (YasuharaUniformLiterals.restorePair n c.2).map
      (fun st => Yasuhara.PositiveAtom.cong c.1.val c.1.property st.1 st.2) = some a at h
    cases hd : YasuharaUniformLiterals.restorePair n c.2 with
    | none => simp [hd] at h
    | some st =>
      have he : Yasuhara.PositiveAtom.cong c.1.val c.1.property st.1 st.2 = a := by simpa [hd] using h
      rw [← he]
      exact congrArg (fun p => Sum.inr (c.1,p)) (YasuharaUniformLiterals.restorePair_sound n c.2 st hd)

theorem atomRun_correct (n : ℕ) (p : YasuharaUniformLiterals.PositiveCode) :
    atomRun n p = (restorePositive (n+1) p).map (fun a => outputCode (Yasuhara.Step2.atom a)) := by
  rcases p with p | c
  · change (collectPair n p).map (fun ab => [[lessCode ab.1 ab.2]]) = _
    rw [collectPair_correct]
    cases hd : YasuharaUniformLiterals.restorePair (n+1) p with
    | none => simp [restorePositive,hd]
    | some st =>
      simp [restorePositive,hd,Yasuhara.Step2.atom,lessCode_exact,outputCode]
  · change (collectPair n c.2).map (fun ab => congruenceCode (c.1,ab.1,ab.2)) = _
    rw [collectPair_correct]
    cases hd : YasuharaUniformLiterals.restorePair (n+1) c.2 with
    | none => simp [restorePositive,hd]
    | some st =>
      simp [restorePositive,hd,Yasuhara.Step2.atom,congruenceCode_exact]

theorem atomRun_encode {n : ℕ} (a : Yasuhara.PositiveAtom (n+1)) :
    atomRun n (YasuharaUniformLiterals.positiveCode a) = some (outputCode (Yasuhara.Step2.atom a)) := by
  rw [atomRun_correct,restorePositive_encode]; rfl

def distributeCode (d e : NormalDNF) : NormalDNF :=
  d.foldr (fun c acc => e.map (fun b => c ++ b) ++ acc) []

theorem distributeCode_primrec : Primrec₂ distributeCode := by
  have hrow : Primrec₂ (fun (p : (NormalDNF × NormalDNF) × (List NormalCode × NormalDNF))
      (b : List NormalCode) => p.2.1 ++ b) :=
    Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hm : Primrec (fun p : (NormalDNF × NormalDNF) × (List NormalCode × NormalDNF) =>
      p.1.2.map (fun b => p.2.1 ++ b)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst) hrow
  have hs : Primrec₂ (fun (p : NormalDNF × NormalDNF) (v : List NormalCode × NormalDNF) =>
      p.2.map (fun b => v.1 ++ b) ++ v.2) :=
    Primrec.list_append.comp hm (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const []) hs

theorem distributeCode_exact {n : ℕ} (d e : Yasuhara.Step2.DNF n) :
    distributeCode (outputCode d) (outputCode e) = outputCode (Yasuhara.Step2.distribute d e) := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    change (e.map (List.map normalCode)).map (fun b => c.map normalCode ++ b) ++
      distributeCode (outputCode d) (outputCode e) =
      (e.map (fun b => c ++ b) ++ Yasuhara.Step2.distribute d e).map (List.map normalCode)
    rw [ih]
    simp only [outputCode,List.map_append,List.map_map,Function.comp_def]

/-- Right folds retain the precise Cartesian and clause ordering. -/
def clauseRun (n : ℕ) (c : List YasuharaUniformLiterals.PositiveCode) : Option NormalDNF :=
  c.foldr (fun a acc => (atomRun n a).bind (fun d => acc.map (distributeCode d))) (some [[]])

def dnfRun (n : ℕ) (d : YasuharaUniformLiterals.DNFCode) : Option NormalDNF :=
  d.foldr (fun c acc => (clauseRun n c).bind (fun e => acc.map (fun f => e ++ f))) (some [])

theorem clauseRun_primrec : Primrec₂ clauseRun := by
  have hs : Primrec₂ (fun (p : ℕ × List YasuharaUniformLiterals.PositiveCode)
      (r : YasuharaUniformLiterals.PositiveCode × Option NormalDNF) =>
      (atomRun p.1 r.1).bind (fun d => r.2.map (distributeCode d))) := by
    have hm : Primrec₂ (fun (a : (ℕ × List YasuharaUniformLiterals.PositiveCode) ×
        (YasuharaUniformLiterals.PositiveCode × Option NormalDNF)) (d : NormalDNF) =>
        a.2.2.map (distributeCode d)) :=
      Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (distributeCode_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    exact Primrec.option_bind (atomRun_primrec.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)) hm
  exact Primrec.list_foldr Primrec.snd (Primrec.const (some [[]])) hs

theorem dnfRun_primrec : Primrec₂ dnfRun := by
  have hs : Primrec₂ (fun (p : ℕ × YasuharaUniformLiterals.DNFCode)
      (r : List YasuharaUniformLiterals.PositiveCode × Option NormalDNF) =>
      (clauseRun p.1 r.1).bind (fun e => r.2.map (fun f => e ++ f))) := by
    have hm : Primrec₂ (fun (a : (ℕ × YasuharaUniformLiterals.DNFCode) ×
        (List YasuharaUniformLiterals.PositiveCode × Option NormalDNF)) (e : NormalDNF) =>
        a.2.2.map (fun f => e ++ f)) :=
      Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    exact Primrec.option_bind (clauseRun_primrec.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)) hm
  exact Primrec.list_foldr Primrec.snd (Primrec.const (some [])) hs

/-- A purely logical list-restoration specification. -/
def restoreList {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: xs => (f a).bind (fun b => (restoreList f xs).map (fun ys => b :: ys))

theorem restoreList_encode {α β : Type} (f : α → Option β) (g : β → α)
    (h : ∀ b, f (g b) = some b) (xs : List β) : restoreList f (xs.map g) = some xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [restoreList,h,ih]

theorem restoreList_sound {α β : Type} (f : α → Option β) (g : β → α)
    (hf : ∀ a b, f a = some b → g b = a) (xs : List α) (ys : List β)
    (h : restoreList f xs = some ys) : ys.map g = xs := by
  induction xs generalizing ys with
  | nil => have he : [] = ys := Option.some.inj h; subst ys; rfl
  | cons a xs ih =>
    cases ha : f a with
    | none => simp [restoreList,ha] at h
    | some b =>
      cases ht : restoreList f xs with
      | none => simp [restoreList,ha,ht] at h
      | some bs =>
        have he : b :: bs = ys := by simpa [restoreList,ha,ht] using h
        rw [← he,List.map_cons,hf a b ha,ih bs ht]

def restoreClause (n : ℕ) := restoreList (restorePositive n)
def restoreDNF (n : ℕ) := restoreList (restoreClause n)

theorem restoreClause_encode {n : ℕ} (c : Yasuhara.Clause n) :
    restoreClause n (c.map YasuharaUniformLiterals.positiveCode) = some c :=
  restoreList_encode _ _ restorePositive_encode c

theorem restoreDNF_encode {n : ℕ} (d : Yasuhara.DNF n) :
    restoreDNF n (YasuharaUniformLiterals.dnfCode d) = some d :=
  restoreList_encode _ _ restoreClause_encode d

theorem restoreDNF_sound (n : ℕ) (d : YasuharaUniformLiterals.DNFCode) (e : Yasuhara.DNF n)
    (h : restoreDNF n d = some e) : YasuharaUniformLiterals.dnfCode e = d :=
  restoreList_sound _ _ (fun c cs hc => restoreList_sound _ _ (restorePositive_sound n) c cs hc) d e h

theorem clauseRun_correct (n : ℕ) (c : List YasuharaUniformLiterals.PositiveCode) :
    clauseRun n c = (restoreClause (n+1) c).map (fun xs => outputCode (Yasuhara.Step2.clause xs)) := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    simp only [clauseRun,List.foldr_cons]
    change (atomRun n a).bind (fun d => (clauseRun n c).map (distributeCode d)) =
      ((restorePositive (n+1) a).bind (fun b => (restoreClause (n+1) c).map (fun bs => b :: bs))).map
        (fun xs => outputCode (Yasuhara.Step2.clause xs))
    rw [atomRun_correct,ih]
    cases restorePositive (n+1) a <;> cases restoreClause (n+1) c <;>
      simp [Yasuhara.Step2.clause,distributeCode_exact]

theorem dnfRun_correct (n : ℕ) (d : YasuharaUniformLiterals.DNFCode) :
    dnfRun n d = (restoreDNF (n+1) d).map (fun xs => outputCode (Yasuhara.Step2.step2 xs)) := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    simp only [dnfRun,List.foldr_cons]
    change (clauseRun n c).bind (fun e => (dnfRun n d).map (fun f => e ++ f)) =
      ((restoreClause (n+1) c).bind (fun cs => (restoreDNF (n+1) d).map (fun ds => cs :: ds))).map
        (fun xs => outputCode (Yasuhara.Step2.step2 xs))
    rw [clauseRun_correct,ih]
    cases restoreClause (n+1) c <;> cases restoreDNF (n+1) d <;>
      simp [Yasuhara.Step2.step2,outputCode_append]

theorem dnfRun_encode {n : ℕ} (d : Yasuhara.DNF (n+1)) :
    dnfRun n (YasuharaUniformLiterals.dnfCode d) = some (outputCode (Yasuhara.Step2.step2 d)) := by
  rw [dnfRun_correct,restoreDNF_encode]; rfl

/-- Canonical raw fields use exactly the existing positive-DNF code. -/
def canonicalDNF (code : ℕ) : Option YasuharaUniformLiterals.DNFCode :=
  (Encodable.decode code).bind (fun d => if Encodable.encode d = code then some d else none)

theorem canonicalDNF_primrec : Primrec canonicalDNF := by
  have hs : Primrec₂ (fun (code : ℕ) (d : YasuharaUniformLiterals.DNFCode) =>
      if Encodable.encode d = code then some d else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.option_bind Primrec.decode hs

theorem canonicalDNF_encode {n : ℕ} (d : Yasuhara.DNF n) :
    canonicalDNF (YasuharaLiterals.packDNF d) = some (YasuharaUniformLiterals.dnfCode d) := by
  rw [← YasuharaUniformLiterals.dnfCode_encode]
  simp [canonicalDNF,Encodable.encodek]

theorem canonicalDNF_sound (code : ℕ) (d : YasuharaUniformLiterals.DNFCode)
    (h : canonicalDNF code = some d) : Encodable.encode d = code := by
  cases hd : Encodable.decode (α := YasuharaUniformLiterals.DNFCode) code with
  | none => simp [canonicalDNF,hd] at h
  | some e =>
    by_cases he : Encodable.encode e = code
    · have hx : e = d := by simpa [canonicalDNF,hd,he] using h
      simpa only [hx] using he
    · simp [canonicalDNF,hd,he] at h

def step2Number (n code : ℕ) : Option ℕ :=
  (canonicalDNF code).bind (fun d => (dnfRun n d).map Encodable.encode)

theorem step2Number_primrec : Primrec₂ step2Number := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : YasuharaUniformLiterals.DNFCode) =>
      (dnfRun p.1 d).map Encodable.encode) :=
    (Primrec.option_map₁ Primrec.encode).comp
      (dnfRun_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_bind (canonicalDNF_primrec.comp Primrec.snd) hs

theorem step2Number_computable : Computable₂ step2Number := step2Number_primrec.to_comp

theorem step2Number_encode {n : ℕ} (d : Yasuhara.DNF (n+1)) :
    step2Number n (YasuharaLiterals.packDNF d) =
      some (YasuharaStep2Computability.packNormalDNF (Yasuhara.Step2.step2 d)) := by
  simp [step2Number,canonicalDNF_encode,dnfRun_encode,outputCode_encode]

theorem step2Number_decode {n : ℕ} (d : Yasuhara.DNF (n+1)) :
    (step2Number n (YasuharaLiterals.packDNF d)).bind (YasuharaStep2Computability.unpackNormalDNF n) =
      some (Yasuhara.Step2.step2 d) := by
  rw [step2Number_encode]
  exact YasuharaStep2Computability.unpack_packNormalDNF _

theorem step2Number_legacy_on_encode {n : ℕ} (d : Yasuhara.DNF (n+1)) :
    step2Number n (YasuharaLiterals.packDNF d) =
      YasuharaStep2Computability.step2Number n (YasuharaLiterals.packDNF d) := by
  rw [step2Number_encode,YasuharaStep2Computability.step2Number_encode]

theorem step2Number_sound (n code out : ℕ) (h : step2Number n code = some out) :
    ∃ d : Yasuhara.DNF (n+1), YasuharaLiterals.packDNF d = code ∧
      out = YasuharaStep2Computability.packNormalDNF (Yasuhara.Step2.step2 d) := by
  cases hc : canonicalDNF code with
  | none => simp [step2Number,hc] at h
  | some raw =>
    have hr : (dnfRun n raw).map Encodable.encode = some out := by simpa [step2Number,hc] using h
    rw [dnfRun_correct] at hr
    cases hd : restoreDNF (n+1) raw with
    | none => simp [hd] at hr
    | some d =>
      have ho : Encodable.encode (outputCode (Yasuhara.Step2.step2 d)) = out := by simpa [hd] using hr
      refine ⟨d,?_,?_⟩
      · rw [← YasuharaUniformLiterals.dnfCode_encode,restoreDNF_sound (n+1) raw d hd]
        exact canonicalDNF_sound code raw hc
      · rw [outputCode_encode] at ho
        exact ho.symm

theorem step2Number_accepts_iff (n code : ℕ) :
    (∃ out, step2Number n code = some out) ↔ ∃ d : Yasuhara.DNF (n+1), YasuharaLiterals.packDNF d = code := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨d,hd,_⟩ := step2Number_sound n code out h
    exact ⟨d,hd⟩
  · rintro ⟨d,rfl⟩
    exact ⟨_,step2Number_encode d⟩

theorem step2Number_reject (n code : ℕ) (h : YasuharaLiterals.unpackDNF (n+1) code = none) :
    step2Number n code = none := by
  cases hs : step2Number n code with
  | none => rfl
  | some out =>
    obtain ⟨d,hd,_⟩ := step2Number_sound n code out hs
    rw [← hd,YasuharaLiterals.unpack_packDNF] at h
    cases h

theorem step2Number_semantics (n code out : ℕ) (h : step2Number n code = some out)
    (x : ℕ) (ρ : Env n) :
    ∃ d : Yasuhara.DNF (n+1), ∃ e : Yasuhara.Step2.DNF n,
      YasuharaLiterals.unpackDNF (n+1) code = some d ∧
      YasuharaStep2Computability.unpackNormalDNF n out = some e ∧
      Yasuhara.Step2.Bounded e ∧ (Yasuhara.Step2.dnfEval e x ρ ↔ Yasuhara.dnfEval d (push x ρ)) := by
  obtain ⟨d,hd,ho⟩ := step2Number_sound n code out h
  refine ⟨d,Yasuhara.Step2.step2 d,?_,?_,Yasuhara.Step2.step2_bounded d,Yasuhara.Step2.step2_correct d x ρ⟩
  · rw [← hd]; exact YasuharaLiterals.unpack_packDNF _
  · rw [ho]; exact YasuharaStep2Computability.unpack_packNormalDNF _

/-- This composition is exact on every numeric input, including rejection. -/
def firstTwoNumber (n code : ℕ) : Option ℕ :=
  (YasuharaUniformNormalization.step1Number (n+1) code).bind (step2Number n)

theorem firstTwoNumber_primrec : Primrec₂ firstTwoNumber := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : ℕ) => step2Number p.1 d) :=
    step2Number_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind
    (YasuharaUniformNormalization.step1Number_primrec.comp (Primrec.succ.comp Primrec.fst) Primrec.snd) hs

theorem firstTwoNumber_computable : Computable₂ firstTwoNumber := firstTwoNumber_primrec.to_comp

theorem firstTwoNumber_pipeline (n code : ℕ) :
    (YasuharaUniformNormalization.step1Number (n+1) code).bind (step2Number n) = firstTwoNumber n code := rfl

theorem firstTwoNumber_encode {n : ℕ} (q : QF (n+1)) :
    firstTwoNumber n (Encodable.encode q) =
      some (YasuharaStep2Computability.packNormalDNF (Yasuhara.Step2.firstTwo q)) := by
  unfold firstTwoNumber
  rw [YasuharaUniformNormalization.step1Number_encode]
  exact step2Number_encode (Yasuhara.step1 q)

theorem firstTwoNumber_decode {n : ℕ} (q : QF (n+1)) :
    (firstTwoNumber n (Encodable.encode q)).bind (YasuharaStep2Computability.unpackNormalDNF n) =
      some (Yasuhara.Step2.firstTwo q) := by
  rw [firstTwoNumber_encode]
  exact YasuharaStep2Computability.unpack_packNormalDNF _

theorem firstTwoNumber_legacy_on_encode {n : ℕ} (q : QF (n+1)) :
    firstTwoNumber n (Encodable.encode q) = YasuharaStep2Computability.firstTwoNumber n (Encodable.encode q) := by
  rw [firstTwoNumber_encode,YasuharaStep2Computability.firstTwoNumber_encode]

theorem firstTwoNumber_sound (n code out : ℕ) (h : firstTwoNumber n code = some out) :
    ∃ q : QF (n+1), Encodable.encode q = code ∧
      out = YasuharaStep2Computability.packNormalDNF (Yasuhara.Step2.firstTwo q) := by
  cases hs : YasuharaUniformNormalization.step1Number (n+1) code with
  | none => simp [firstTwoNumber,hs] at h
  | some d =>
    obtain ⟨q,hq,_⟩ := YasuharaUniformNormalization.normalizeNumber_sound (n+1) code d false hs
    refine ⟨q,hq,?_⟩
    rw [← hq,firstTwoNumber_encode] at h
    exact (Option.some.inj h).symm

theorem firstTwoNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n+1)) code = none) :
    firstTwoNumber n code = none := by
  unfold firstTwoNumber YasuharaUniformNormalization.step1Number
  rw [YasuharaUniformNormalization.normalizeNumber_reject (n+1) code false h]; rfl

theorem firstTwoNumber_semantics (n code out : ℕ) (h : firstTwoNumber n code = some out)
    (x : ℕ) (ρ : Env n) :
    ∃ q : QF (n+1), ∃ d : Yasuhara.Step2.DNF n,
      Encodable.decode code = some q ∧ YasuharaStep2Computability.unpackNormalDNF n out = some d ∧
      Yasuhara.Step2.Bounded d ∧ (Yasuhara.Step2.dnfEval d x ρ ↔ q.eval (push x ρ)) := by
  obtain ⟨q,hq,ho⟩ := firstTwoNumber_sound n code out h
  refine ⟨q,Yasuhara.Step2.firstTwo q,?_,?_,Yasuhara.Step2.firstTwo_bounded q,Yasuhara.Step2.firstTwo_correct q x ρ⟩
  · rw [← hq]; exact Encodable.encodek q
  · rw [ho]; exact YasuharaStep2Computability.unpack_packNormalDNF _

theorem firstTwoNumber_exists {n : ℕ} (q : QF (n+1)) (ρ : Env n) :
    (∃ x, Yasuhara.Step2.dnfEval (Yasuhara.Step2.firstTwo q) x ρ) ↔ ∃ x, q.eval (push x ρ) :=
  Yasuhara.Step2.firstTwo_exists_correct q ρ

theorem empty_regression (n : ℕ) :
    (firstTwoNumber n (Encodable.encode (QF.bot : QF (n+1)))).bind
      (YasuharaStep2Computability.unpackNormalDNF n) = some [] := by
  rw [firstTwoNumber_decode]; rfl

theorem true_regression (n : ℕ) :
    (firstTwoNumber n (Encodable.encode (QF.top : QF (n+1)))).bind
      (YasuharaStep2Computability.unpackNormalDNF n) = some [[]] := by
  rw [firstTwoNumber_decode]; rfl

theorem scope_zero_regression :
    (step2Number 0 (YasuharaLiterals.packDNF ([[Yasuhara.PositiveAtom.lt (Term.var 0) (Term.var 0)]] : Yasuhara.DNF 1))).bind
      (YasuharaStep2Computability.unpackNormalDNF 0) = some [[Yasuhara.Step2.NormalAtom.guard (.lt .zero .zero)]] := by
  rw [step2Number_decode]; rfl

theorem modulus_one_regression {n : ℕ} (k : PositiveCoefficient) (t : Term n) :
    splitCode (k,⟨1,by decide⟩,Encoding.encodeTerm t) =
      outputCode [[Yasuhara.Step2.NormalAtom.guard (.cong 1 (by decide) t (Term.numeral 0)),
        Yasuhara.Step2.NormalAtom.residue k.val k.property 1 (by decide) 0]] := by
  exact splitCode_exact k ⟨1,by decide⟩ t

end YuTong.Presburger.ComputabilityFoundation.YasuharaUniformStep2
