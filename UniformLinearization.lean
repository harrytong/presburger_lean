module

public import UniformScopeComputability

/-!
Linearization with fuel, variable scope, and input tokens all varying.
The result carries a coefficient and remainder-term tokens, rather than a
scope-indexed output type. Exact agreement with Paper.linearize is proved.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

namespace YuTong.Presburger.ComputabilityFoundation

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

end YuTong.Presburger.ComputabilityFoundation
