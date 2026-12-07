module

public import EliminationPrimitives

/-!
Primitive recursiveness of the existing Paper.linearize function.
A finite table computes a linearized term and its unconsumed suffix.
Exact syntax-tree equality is proved before transferring computability.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace YuTong.Presburger.ComputabilityFoundation

abbrev LinearPair (n : ℕ) := Paper.Linear n × TermTokens
abbrev LinearResult (n : ℕ) := Option (LinearPair n)

/-- Index zero is the eliminated variable. Other indices shift down by one. -/
def linearVariable (n : ℕ) (p : IndexPair) : LinearResult n :=
  if p.1 = 0 then some (⟨1, .zero⟩, p.2)
  else (decodeTerm n (.var :: Encoding.encodeIndex (p.1 - 1))).map
    (fun t => (⟨0, t⟩, p.2))

theorem linearVariable_primrec (n : ℕ) : Primrec (linearVariable n) := by
  have hz : Primrec (fun p : IndexPair => some ((⟨1, .zero⟩ : Paper.Linear n), p.2)) :=
    Primrec.option_some.comp ((Primrec.const (⟨1, .zero⟩ : Paper.Linear n)).pair Primrec.snd)
  have hd : Primrec (fun p : IndexPair => decodeTerm n (.var :: Encoding.encodeIndex (p.1 - 1))) :=
    (term_token_decode_primrec n).comp (Primrec.list_cons.comp (Primrec.const Encoding.Token.var)
      (encodeIndex_primrec.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))))
  have hm : Primrec₂ (fun (p : IndexPair) (t : Term n) => ((⟨0, t⟩ : Paper.Linear n), p.2)) :=
    ((linear_mk_primrec n).comp (Primrec.const 0) Primrec.snd).pair
      (Primrec.snd.comp Primrec.fst)
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) hz
    (Primrec.option_map hd hm)

theorem linearVariable_correct (n : ℕ) (i : Fin (n + 1)) (tail : TermTokens) :
    linearVariable n (i.val, tail) = some (Paper.linearize (.var i), tail) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [linearVariable, Paper.linearize]
  · have hv := decodeTerm_encode (Term.var j)
    simp only [Encoding.encodeTerm] at hv
    simp [linearVariable, Paper.linearize, Fin.val_succ, hv]

def linearSuccessor (n : ℕ) (p : LinearPair n) : LinearPair n :=
  (p.1.plusOne, p.2)

def linearAddition (n : ℕ) (p : LinearPair n × LinearPair n) : LinearPair n :=
  (⟨p.1.1.coefficient + p.2.1.coefficient, .add p.1.1.rest p.2.1.rest⟩, p.2.2)

theorem linearSuccessor_primrec (n : ℕ) : Primrec (linearSuccessor n) :=
  ((linear_plusOne_primrec n).comp Primrec.fst).pair Primrec.snd

theorem linearAddition_primrec (n : ℕ) : Primrec (linearAddition n) := by
  have hl : Primrec (fun p : LinearPair n × LinearPair n => p.1.1) := Primrec.fst.comp Primrec.fst
  have hr : Primrec (fun p : LinearPair n × LinearPair n => p.2.1) := Primrec.fst.comp Primrec.snd
  exact ((linear_mk_primrec n).comp
    (Primrec.nat_add.comp ((linear_coefficient_primrec n).comp hl) ((linear_coefficient_primrec n).comp hr))
    ((term_add_primrec n).comp ((linear_rest_primrec n).comp hl) ((linear_rest_primrec n).comp hr))).pair
      (Primrec.snd.comp Primrec.snd)

def parseLinearAddition (n : ℕ) (rec : TermTokens → LinearResult n)
    (code : TermTokens) : LinearResult n :=
  (rec code).bind (fun p => (rec p.2).map (fun q => linearAddition n (p, q)))

theorem parseLinearAddition_parameterized_primrec (n : ℕ) {α : Type} [Primcodable α]
    (rec : α → TermTokens → LinearResult n) (hr : Primrec₂ rec) :
    Primrec₂ (fun a code => parseLinearAddition n (rec a) code) := by
  have hsecond : Primrec (fun p : α × LinearPair n =>
      (rec p.1 p.2.2).map (fun q => linearAddition n (p.2, q))) := by
    exact Primrec.option_map (hr.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      ((linearAddition_primrec n).comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have hg : Primrec₂ (fun (p : α × TermTokens) (r : LinearPair n) =>
      (rec p.1 r.2).map (fun q => linearAddition n (r, q))) :=
    hsecond.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.option_bind hr hg

def linearHeadStep (n : ℕ) (rec : TermTokens → LinearResult n)
    (p : Encoding.Token × TermTokens) : LinearResult n :=
  if p.1 = Encoding.Token.zero then some (⟨0, .zero⟩, p.2)
  else if p.1 = Encoding.Token.var then (readScopedIndex (n + 1) p.2).bind (linearVariable n)
  else if p.1 = Encoding.Token.succ then (rec p.2).map (linearSuccessor n)
  else if p.1 = Encoding.Token.add then parseLinearAddition n rec p.2
  else none

def linearParseStep (n : ℕ) (rec : TermTokens → LinearResult n)
    (code : TermTokens) : LinearResult n :=
  List.casesOn code none (fun t tail => linearHeadStep n rec (t, tail))

def parseLinear (n : ℕ) : ℕ → TermTokens → LinearResult n
  | 0, _ => none
  | fuel + 1, code => linearParseStep n (parseLinear n fuel) code

theorem linearHeadStep_parameterized_primrec (n : ℕ) {α : Type} [Primcodable α]
    (rec : α → TermTokens → LinearResult n) (hr : Primrec₂ rec) :
    Primrec₂ (fun a p => linearHeadStep n (rec a) p) := by
  have ht : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hz : Primrec (fun p : α × (Encoding.Token × TermTokens) =>
      some ((⟨0, .zero⟩ : Paper.Linear n), p.2.2)) :=
    Primrec.option_some.comp ((Primrec.const (⟨0, .zero⟩ : Paper.Linear n)).pair hc)
  have hv : Primrec (fun p : α × (Encoding.Token × TermTokens) =>
      (readScopedIndex (n + 1) p.2.2).bind (linearVariable n)) :=
    (Primrec.option_bind₁ (linearVariable_primrec n)).comp
      (readScopedIndex_primrec.comp (Primrec.const (n + 1)) hc)
  have hs : Primrec (fun p : α × (Encoding.Token × TermTokens) =>
      (rec p.1 p.2.2).map (linearSuccessor n)) :=
    (Primrec.option_map₁ (linearSuccessor_primrec n)).comp (hr.comp Primrec.fst hc)
  have ha : Primrec (fun p : α × (Encoding.Token × TermTokens) => parseLinearAddition n (rec p.1) p.2.2) :=
    (parseLinearAddition_parameterized_primrec n rec hr).comp Primrec.fst hc
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.zero)) hz
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.var)) hv
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.succ)) hs
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.add)) ha (Primrec.const none))))

theorem linearParseStep_parameterized_primrec (n : ℕ) {α : Type} [Primcodable α]
    (rec : α → TermTokens → LinearResult n) (hr : Primrec₂ rec) :
    Primrec₂ (fun a code => linearParseStep n (rec a) code) := by
  have hs : Primrec₂ (fun (a : α × TermTokens) (p : Encoding.Token × TermTokens) =>
      linearHeadStep n (rec a.1) p) :=
    (linearHeadStep_parameterized_primrec n rec hr).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.list_casesOn Primrec.snd (Primrec.const (none : LinearResult n)) hs

def linearizeParsed (n : ℕ) (p : Term (n + 1) × TermTokens) : LinearPair n :=
  (Paper.linearize p.1, p.2)

/-- Every input, including malformed input, agrees with the existing parser
followed by the existing linearizer. This theorem makes no computability assumption. -/
theorem parseLinear_correct (n fuel : ℕ) (code : TermTokens) :
    parseLinear n fuel code = (Encoding.parseTerm fuel (n + 1) code).map (linearizeParsed n) := by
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
          simp [parseLinear, linearParseStep, linearHeadStep, readScopedIndex, Encoding.parseTerm, hd]
        | some p =>
          rcases p with ⟨i, rest⟩
          by_cases hi : i ≤ n
          · have hv := linearVariable_correct n (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (n + 1)) rest
            simpa [parseLinear, linearParseStep, linearHeadStep, readScopedIndex,
              Encoding.parseTerm, hd, hi, linearizeParsed] using hv
          · simp [parseLinear, linearParseStep, linearHeadStep, readScopedIndex, Encoding.parseTerm, hd, hi]
      | succ =>
        cases hd : Encoding.parseTerm fuel (n + 1) tail with
        | none => simp [parseLinear, linearParseStep, linearHeadStep, ih, Encoding.parseTerm, hd]
        | some p =>
          rcases p with ⟨t, rest⟩
          simp [parseLinear, linearParseStep, linearHeadStep, ih, Encoding.parseTerm,
            hd, linearSuccessor, linearizeParsed, Paper.linearize]
      | add =>
        cases hs : Encoding.parseTerm fuel (n + 1) tail with
        | none => simp [parseLinear, linearParseStep, linearHeadStep, parseLinearAddition, ih, Encoding.parseTerm, hs]
        | some p =>
          rcases p with ⟨s, middle⟩
          cases ht : Encoding.parseTerm fuel (n + 1) middle with
          | none => simp [parseLinear, linearParseStep, linearHeadStep, parseLinearAddition,
              ih, Encoding.parseTerm, hs, ht, linearizeParsed]
          | some q =>
            rcases q with ⟨t, rest⟩
            simp [parseLinear, linearParseStep, linearHeadStep, parseLinearAddition,
              ih, Encoding.parseTerm, hs, ht, linearizeParsed, linearAddition, Paper.linearize]
      | indexStep | indexEnd | eq | neg | conj | disj | imp | iff | ex | all => rfl

theorem parseLinear_suffix (n fuel : ℕ) (code : TermTokens) (a : Paper.Linear n) (rest : TermTokens)
    (h : parseLinear n fuel code = some (a, rest)) : TokenSuffix rest code := by
  rw [parseLinear_correct] at h
  cases hd : Encoding.parseTerm fuel (n + 1) code with
  | none => simp [hd] at h
  | some p =>
    rcases p with ⟨t, tail⟩
    have hp : (Paper.linearize t, tail) = (a, rest) := by simpa [hd, linearizeParsed] using h
    have hr : tail = rest := congrArg Prod.snd hp
    subst rest
    have he : parseTermTokens fuel (n + 1) code = some (Encoding.encodeTerm t, tail) := by
      rw [parseTermTokens_correct, hd]
      rfl
    exact parseTermTokens_suffix fuel (n + 1) code (Encoding.encodeTerm t) tail he

abbrev LinearTable (n : ℕ) := List (TermTokens × LinearResult n)

def linearTableLookup (n : ℕ) (table : LinearTable n) (code : TermTokens) : LinearResult n :=
  table.foldr (fun p answer => if p.1 = code then p.2 else answer) none

theorem linearTableLookup_primrec (n : ℕ) : Primrec₂ (linearTableLookup n) := by
  have hs : Primrec₂ (fun (a : LinearTable n × TermTokens)
      (p : (TermTokens × LinearResult n) × LinearResult n) =>
        if p.1.1 = a.2 then p.1.2 else p.2) := by
    exact Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const (none : LinearResult n)) hs

theorem linearTableLookup_map (n : ℕ) (codes : List TermTokens) (f : TermTokens → LinearResult n)
    (code : TermTokens) (h : code ∈ codes) :
    linearTableLookup n (codes.map (fun s => (s, f s))) code = f code := by
  induction codes generalizing code with
  | nil => simp at h
  | cons s codes ih =>
    by_cases hs : s = code
    · subst s
      simp [linearTableLookup]
    · have hc : code ∈ codes := by
        rcases List.mem_cons.mp h with he | hm
        · exact False.elim (hs he.symm)
        · exact hm
      simpa [linearTableLookup, hs] using ih code hc

def linearTableUpdate (n : ℕ) (root : TermTokens) (table : LinearTable n) : LinearTable n :=
  (tokenSuffixes root).map (fun code => (code, linearParseStep n (linearTableLookup n table) code))

theorem linearTableUpdate_primrec (n : ℕ) : Primrec₂ (linearTableUpdate n) := by
  have hl : Primrec₂ (fun (a : TermTokens × LinearTable n) code => linearTableLookup n a.2 code) :=
    (linearTableLookup_primrec n).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hs := linearParseStep_parameterized_primrec n
    (fun (a : TermTokens × LinearTable n) code => linearTableLookup n a.2 code) hl
  exact Primrec.list_map (tokenSuffixes_primrec.comp Primrec.fst) (Primrec.snd.pair hs)

def linearTable (n fuel : ℕ) (root : TermTokens) : LinearTable n :=
  Nat.rec (motive := fun _ => LinearTable n) []
    (fun _ table => linearTableUpdate n root table) fuel

theorem linearTable_primrec (n : ℕ) :
    Primrec₂ (fun root fuel => linearTable n fuel root) := by
  have hs : Primrec₂ (fun (root : TermTokens) (r : ℕ × LinearTable n) => linearTableUpdate n root r.2) :=
    (linearTableUpdate_primrec n).comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec (Primrec.const ([] : LinearTable n)) hs

theorem linearParseStep_table_correct (n fuel : ℕ) (root : TermTokens) (table : LinearTable n)
    (hlookup : ∀ code, TokenSuffix code root → linearTableLookup n table code = parseLinear n fuel code)
    (code : TermTokens) (hcode : TokenSuffix code root) :
    linearParseStep n (linearTableLookup n table) code = parseLinear n (fuel + 1) code := by
  change linearParseStep n (linearTableLookup n table) code = linearParseStep n (parseLinear n fuel) code
  cases code with
  | nil => rfl
  | cons tag tail =>
    have htail : TokenSuffix tail root := tokenSuffix_trans (tokenSuffix_tail tag tail) hcode
    cases tag with
    | succ =>
      change (linearTableLookup n table tail).map (linearSuccessor n) =
        (parseLinear n fuel tail).map (linearSuccessor n)
      rw [hlookup tail htail]
    | add =>
      change parseLinearAddition n (linearTableLookup n table) tail = parseLinearAddition n (parseLinear n fuel) tail
      unfold parseLinearAddition
      rw [hlookup tail htail]
      cases hd : parseLinear n fuel tail with
      | none => rfl
      | some p =>
        have hrest : TokenSuffix p.2 root :=
          tokenSuffix_trans (parseLinear_suffix n fuel tail p.1 p.2 hd) htail
        change (linearTableLookup n table p.2).map (fun q => linearAddition n (p, q)) =
          (parseLinear n fuel p.2).map (fun q => linearAddition n (p, q))
        rw [hlookup p.2 hrest]
    | zero | var | indexStep | indexEnd | eq | neg | conj | disj | imp | iff | ex | all => rfl

theorem linearTable_correct (n fuel : ℕ) (root code : TermTokens) (hcode : TokenSuffix code root) :
    linearTableLookup n (linearTable n fuel root) code = parseLinear n fuel code := by
  induction fuel generalizing code with
  | zero => rfl
  | succ fuel ih =>
    change linearTableLookup n (linearTableUpdate n root (linearTable n fuel root)) code = _
    unfold linearTableUpdate
    rw [linearTableLookup_map n _ _ code (tokenSuffixes_complete hcode)]
    apply linearParseStep_table_correct n fuel root (linearTable n fuel root)
    · intro suffix hs
      exact ih suffix hs
    · exact hcode

def uniformLinearParser (n : ℕ) (p : ℕ × TermTokens) : LinearResult n :=
  linearTableLookup n (linearTable n p.1 p.2) p.2

theorem uniformLinearParser_primrec (n : ℕ) : Primrec (uniformLinearParser n) :=
  (linearTableLookup_primrec n).comp ((linearTable_primrec n).comp Primrec.snd Primrec.fst) Primrec.snd

theorem uniformLinearParser_correct (n : ℕ) (p : ℕ × TermTokens) :
    uniformLinearParser n p = parseLinear n p.1 p.2 :=
  linearTable_correct n p.1 p.2 p.2 (tokenSuffix_refl p.2)

theorem parseLinear_uniform_primrec (n : ℕ) : Primrec₂ (parseLinear n) :=
  (uniformLinearParser_primrec n).of_eq (uniformLinearParser_correct n)

/-- Enough fuel is computed from the encoding; it is not an external assumption. -/
def linearizeFromTerm {n : ℕ} (t : Term (n + 1)) : LinearResult n :=
  parseLinear n ((Encoding.encodeTerm t).length + 1) (Encoding.encodeTerm t)

theorem linearizeFromTerm_primrec (n : ℕ) : Primrec (@linearizeFromTerm n) :=
  (parseLinear_uniform_primrec n).comp
    (Primrec.succ.comp (Primrec.list_length.comp (term_token_encode_primrec (n + 1))))
    (term_token_encode_primrec (n + 1))

theorem linearizeFromTerm_correct {n : ℕ} (t : Term (n + 1)) :
    linearizeFromTerm t = some (Paper.linearize t, []) := by
  unfold linearizeFromTerm
  rw [parseLinear_correct]
  have hf : Encoding.termSize t ≤ (Encoding.encodeTerm t).length + 1 :=
    Nat.le_trans (Encoding.termSize_le_length t) (Nat.le_succ _)
  have hp := Encoding.parseTerm_encode t ((Encoding.encodeTerm t).length + 1) [] hf
  simp only [List.append_nil] at hp
  rw [hp]
  rfl

/-- Exact computability theorem for the unchanged function from Presburger.lean. -/
theorem linearize_primrec (n : ℕ) : Primrec (@Paper.linearize n) := by
  have h : Primrec (fun t : Term (n + 1) => some (Paper.linearize t)) := by
    have hm : Primrec (fun t : Term (n + 1) => (linearizeFromTerm t).map Prod.fst) :=
      (Primrec.option_map₁ (Primrec.fst : Primrec (fun p : LinearPair n => p.1))).comp
        (linearizeFromTerm_primrec n)
    exact hm.of_eq (fun t => by rw [linearizeFromTerm_correct]; rfl)
  exact Primrec.option_some_iff.mp h

theorem linearize_computable (n : ℕ) : Computable (@Paper.linearize n) :=
  (linearize_primrec n).to_comp

/-- The existing semantic correctness theorem remains the specification. -/
theorem linearize_semantics {n : ℕ} (t : Term (n + 1)) (x : ℕ) (ρ : Env n) :
    (Paper.linearize t).value x ρ = t.eval (push x ρ) :=
  Paper.linearize_correct t x ρ

end YuTong.Presburger.ComputabilityFoundation
