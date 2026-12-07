module

public import TermParserComputability

/-!
Stage 3b: uniform primitive recursiveness of the encoded term parser.
One finite table contains the results for every suffix of the original input.
Fuel iterates a primitive-recursive table update. Table correctness transfers
the result to the existing parser, with fuel, scope, and input all varying.
This draft awaits Lean compilation. No running-time bound is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace YuTong.Presburger.ComputabilityFoundation

def TokenSuffix (rest code : TermTokens) : Prop :=
  ∃ pre : TermTokens, code = pre ++ rest

theorem tokenSuffix_refl (code : TermTokens) : TokenSuffix code code :=
  ⟨[], rfl⟩

theorem tokenSuffix_tail (t : Encoding.Token) (tail : TermTokens) :
    TokenSuffix tail (t :: tail) := ⟨[t], rfl⟩

theorem tokenSuffix_trans {a b c : TermTokens}
    (hab : TokenSuffix a b) (hbc : TokenSuffix b c) : TokenSuffix a c := by
  rcases hab with ⟨p, hp⟩
  rcases hbc with ⟨q, hq⟩
  exact ⟨q ++ p, by rw [hq, hp, List.append_assoc]⟩

theorem tokenSuffix_cons {rest code : TermTokens}
    (h : TokenSuffix rest code) (t : Encoding.Token) : TokenSuffix rest (t :: code) :=
  tokenSuffix_trans h (tokenSuffix_tail t code)

def tokenSuffixes (code : TermTokens) : List TermTokens :=
  List.rec (motive := fun _ => List TermTokens) [[]]
    (fun t tail acc => (t :: tail) :: acc) code

theorem tokenSuffixes_self (code : TermTokens) : code ∈ tokenSuffixes code := by
  cases code <;> simp [tokenSuffixes]

theorem tokenSuffixes_complete {rest code : TermTokens} (h : TokenSuffix rest code) :
    rest ∈ tokenSuffixes code := by
  rcases h with ⟨pre, rfl⟩
  induction pre with
  | nil => exact tokenSuffixes_self rest
  | cons t pre ih =>
    change rest ∈ (t :: (pre ++ rest)) :: tokenSuffixes (pre ++ rest)
    exact List.mem_cons.mpr (Or.inr ih)

theorem tokenSuffixes_primrec : Primrec tokenSuffixes := by
  have hs : Primrec₂ (fun (_ : TermTokens)
      (p : Encoding.Token × TermTokens × List TermTokens) =>
        (p.1 :: p.2.1) :: p.2.2) := by
    exact Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_rec Primrec.id (Primrec.const ([[]] : List TermTokens)) hs

/-- A successful recursive call never invents a new input suffix. -/
theorem parseTermTokens_suffix (fuel n : ℕ) (code encoded rest : TermTokens)
    (h : parseTermTokens fuel n code = some (encoded, rest)) : TokenSuffix rest code := by
  induction fuel generalizing code encoded rest with
  | zero => simp [parseTermTokens] at h
  | succ fuel ih =>
    cases code with
    | nil => simp [parseTermTokens, termParseStep] at h
    | cons t tail =>
      cases t with
      | zero =>
        have hp : ([Encoding.Token.zero], tail) = (encoded, rest) := Option.some.inj h
        have hr : tail = rest := congrArg Prod.snd hp
        subst rest
        exact tokenSuffix_tail _ _
      | var =>
        cases hd : readScopedIndex n tail with
        | none => simp [parseTermTokens, termParseStep, termHeadStep, hd] at h
        | some p =>
          rcases p with ⟨i, suffix⟩
          have hp : (Encoding.Token.var :: Encoding.encodeIndex i, suffix) =
              (encoded, rest) := by
            simpa [parseTermTokens, termParseStep, termHeadStep, hd, variableTokens] using h
          have hr : suffix = rest := congrArg Prod.snd hp
          subst rest
          have ht := (readScopedIndex_eq_some_iff n tail i suffix).mp hd
          exact tokenSuffix_cons ⟨Encoding.encodeIndex i, ht.1⟩ Encoding.Token.var
      | succ =>
        cases hd : parseTermTokens fuel n tail with
        | none => simp [parseTermTokens, termParseStep, termHeadStep, hd] at h
        | some p =>
          rcases p with ⟨v, suffix⟩
          have hp : (Encoding.Token.succ :: v, suffix) = (encoded, rest) := by
            simpa [parseTermTokens, termParseStep, termHeadStep, hd, successorTokens] using h
          have hr : suffix = rest := congrArg Prod.snd hp
          subst rest
          exact tokenSuffix_cons (ih tail v suffix hd) Encoding.Token.succ
      | add =>
        cases ha : parseTermTokens fuel n tail with
        | none =>
          simp [parseTermTokens, termParseStep, termHeadStep, parseAdditionTokens, ha] at h
        | some p =>
          rcases p with ⟨v, middle⟩
          cases hb : parseTermTokens fuel n middle with
          | none =>
            simp [parseTermTokens, termParseStep, termHeadStep, parseAdditionTokens, ha, hb] at h
          | some q =>
            rcases q with ⟨w, suffix⟩
            have hp : (Encoding.Token.add :: (v ++ w), suffix) = (encoded, rest) := by
              simpa [parseTermTokens, termParseStep, termHeadStep, parseAdditionTokens,
                ha, hb, additionTokens] using h
            have hr : suffix = rest := congrArg Prod.snd hp
            subst rest
            exact tokenSuffix_cons
              (tokenSuffix_trans (ih middle w suffix hb) (ih tail v middle ha)) Encoding.Token.add
      | indexStep | indexEnd | eq | neg | conj | disj | imp | iff | ex | all =>
        simp [parseTermTokens, termParseStep, termHeadStep] at h

abbrev TermTable := List (TermTokens × TermTokenResult)

def termTableLookup (table : TermTable) (code : TermTokens) : TermTokenResult :=
  table.foldr (fun p answer => if p.1 = code then p.2 else answer) none

theorem termTableLookup_primrec : Primrec₂ termTableLookup := by
  have hs : Primrec₂ (fun (a : TermTable × TermTokens)
      (p : (TermTokens × TermTokenResult) × TermTokenResult) =>
        if p.1.1 = a.2 then p.1.2 else p.2) := by
    exact Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const (none : TermTokenResult)) hs

theorem termTableLookup_map (codes : List TermTokens) (f : TermTokens → TermTokenResult)
    (code : TermTokens) (h : code ∈ codes) :
    termTableLookup (codes.map (fun s => (s, f s))) code = f code := by
  induction codes generalizing code with
  | nil => simp at h
  | cons s codes ih =>
    by_cases hs : s = code
    · subst s
      simp [termTableLookup]
    · have hc : code ∈ codes := by
        rcases List.mem_cons.mp h with he | hm
        · exact False.elim (hs he.symm)
        · exact hm
      simpa [termTableLookup, hs] using ih code hc

/-- A parameterized version of the previous addition combinator proof. -/
theorem parseAdditionTokens_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → TermTokens → TermTokenResult) (hr : Primrec₂ rec) :
    Primrec₂ (fun a code => parseAdditionTokens (rec a) code) := by
  have hsecond : Primrec (fun p : α × TermTokenPair =>
      (rec p.1 p.2.2).map (fun q => additionTokens (p.2, q))) := by
    exact Primrec.option_map (hr.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (additionTokens_primrec.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have hg : Primrec₂ (fun (p : α × TermTokens) (r : TermTokenPair) =>
      (rec p.1 r.2).map (fun q => additionTokens (r, q))) :=
    hsecond.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.option_bind hr hg

theorem termHeadStep_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → TermTokens → TermTokenResult) (scope : α → ℕ)
    (hr : Primrec₂ rec) (hn : Primrec scope) :
    Primrec₂ (fun a p => termHeadStep (rec a) (scope a) p) := by
  have ht : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have htail : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hz : Primrec (fun p : α × (Encoding.Token × TermTokens) =>
      some ([Encoding.Token.zero], p.2.2)) :=
    Primrec.option_some.comp ((Primrec.const [Encoding.Token.zero]).pair htail)
  have hv : Primrec (fun p : α × (Encoding.Token × TermTokens) =>
      (readScopedIndex (scope p.1) p.2.2).map variableTokens) :=
    (Primrec.option_map₁ variableTokens_primrec).comp
      (readScopedIndex_primrec.comp (hn.comp Primrec.fst) htail)
  have hs : Primrec (fun p : α × (Encoding.Token × TermTokens) =>
      (rec p.1 p.2.2).map successorTokens) :=
    (Primrec.option_map₁ successorTokens_primrec).comp (hr.comp Primrec.fst htail)
  have ha : Primrec (fun p : α × (Encoding.Token × TermTokens) =>
      parseAdditionTokens (rec p.1) p.2.2) :=
    (parseAdditionTokens_parameterized_primrec rec hr).comp Primrec.fst htail
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.zero)) hz
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.var)) hv
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.succ)) hs
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.add)) ha
          (Primrec.const none))))

theorem termParseStep_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → TermTokens → TermTokenResult) (scope : α → ℕ)
    (hr : Primrec₂ rec) (hn : Primrec scope) :
    Primrec₂ (fun a code => termParseStep (rec a) (scope a) code) := by
  have hs : Primrec₂ (fun (a : α × TermTokens) (p : Encoding.Token × TermTokens) =>
      termHeadStep (rec a.1) (scope a.1) p) :=
    (termHeadStep_parameterized_primrec rec scope hr hn).comp
      (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.list_casesOn Primrec.snd (Primrec.const (none : TermTokenResult)) hs

def termTableUpdate (p : ℕ × TermTokens) (table : TermTable) : TermTable :=
  (tokenSuffixes p.2).map (fun code =>
    (code, termParseStep (termTableLookup table) p.1 code))

theorem termTableUpdate_primrec : Primrec₂ termTableUpdate := by
  have hl : Primrec₂ (fun (a : (ℕ × TermTokens) × TermTable) (code : TermTokens) =>
      termTableLookup a.2 code) :=
    termTableLookup_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hn : Primrec (fun a : (ℕ × TermTokens) × TermTable => a.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hs := termParseStep_parameterized_primrec
    (fun (a : (ℕ × TermTokens) × TermTable) code => termTableLookup a.2 code)
    (fun a => a.1.1) hl hn
  exact Primrec.list_map
    (tokenSuffixes_primrec.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.snd.pair hs)

def termTable (fuel n : ℕ) (root : TermTokens) : TermTable :=
  Nat.rec (motive := fun _ => TermTable) []
    (fun _ table => termTableUpdate (n, root) table) fuel

theorem termTable_primrec :
    Primrec₂ (fun (p : ℕ × TermTokens) fuel => termTable fuel p.1 p.2) := by
  have hs : Primrec₂ (fun (p : ℕ × TermTokens) (r : ℕ × TermTable) =>
      termTableUpdate p r.2) :=
    termTableUpdate_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec (Primrec.const ([] : TermTable)) hs

/-- Only suffixes are queried, so a finite table suffices for one full step. -/
theorem termParseStep_table_correct (fuel n : ℕ) (root : TermTokens) (table : TermTable)
    (hlookup : ∀ code, TokenSuffix code root →
      termTableLookup table code = parseTermTokens fuel n code)
    (code : TermTokens) (hcode : TokenSuffix code root) :
    termParseStep (termTableLookup table) n code = parseTermTokens (fuel + 1) n code := by
  change termParseStep (termTableLookup table) n code =
    termParseStep (parseTermTokens fuel n) n code
  cases code with
  | nil => rfl
  | cons t tail =>
    have htail : TokenSuffix tail root :=
      tokenSuffix_trans (tokenSuffix_tail t tail) hcode
    cases t with
    | succ =>
      change (termTableLookup table tail).map successorTokens =
        (parseTermTokens fuel n tail).map successorTokens
      rw [hlookup tail htail]
    | add =>
      change parseAdditionTokens (termTableLookup table) tail =
        parseAdditionTokens (parseTermTokens fuel n) tail
      unfold parseAdditionTokens
      rw [hlookup tail htail]
      cases hd : parseTermTokens fuel n tail with
      | none => rfl
      | some p =>
        have hrest : TokenSuffix p.2 root :=
          tokenSuffix_trans (parseTermTokens_suffix fuel n tail p.1 p.2 hd) htail
        change (termTableLookup table p.2).map (fun q => additionTokens (p, q)) =
          (parseTermTokens fuel n p.2).map (fun q => additionTokens (p, q))
        rw [hlookup p.2 hrest]
    | zero | var | indexStep | indexEnd | eq | neg | conj | disj | imp | iff | ex | all => rfl

theorem termTable_correct (fuel n : ℕ) (root code : TermTokens)
    (hcode : TokenSuffix code root) :
    termTableLookup (termTable fuel n root) code = parseTermTokens fuel n code := by
  induction fuel generalizing code with
  | zero => rfl
  | succ fuel ih =>
    change termTableLookup (termTableUpdate (n, root) (termTable fuel n root)) code = _
    unfold termTableUpdate
    rw [termTableLookup_map _ _ code (tokenSuffixes_complete hcode)]
    apply termParseStep_table_correct fuel n root (termTable fuel n root)
    · intro suffix hs
      exact ih suffix hs
    · exact hcode

def uniformTermParser (p : ℕ × ℕ × TermTokens) : TermTokenResult :=
  termTableLookup (termTable p.1 p.2.1 p.2.2) p.2.2

theorem uniformTermParser_primrec : Primrec uniformTermParser := by
  exact termTableLookup_primrec.comp
    (termTable_primrec.comp Primrec.snd Primrec.fst) (Primrec.snd.comp Primrec.snd)

theorem uniformTermParser_correct (p : ℕ × ℕ × TermTokens) :
    uniformTermParser p = parseTermTokens p.1 p.2.1 p.2.2 := by
  exact termTable_correct p.1 p.2.1 p.2.2 p.2.2 (tokenSuffix_refl p.2.2)

theorem parseTermTokens_uniform_primrec :
    Primrec (fun p : ℕ × ℕ × TermTokens => parseTermTokens p.1 p.2.1 p.2.2) :=
  uniformTermParser_primrec.of_eq uniformTermParser_correct

theorem parseTermTokens_uniform_computable : RemainingUniformTermParserComputability :=
  parseTermTokens_uniform_primrec.to_comp

/-- Uniform result for the encoded output of the existing scoped parser. -/
theorem encodedParseTerm_uniform_primrec :
    Primrec (fun p : ℕ × ℕ × TermTokens =>
      (Encoding.parseTerm p.1 p.2.1 p.2.2).map encodeTermPair) := by
  exact parseTermTokens_uniform_primrec.of_eq
    (fun p => parseTermTokens_correct p.1 p.2.1 p.2.2)

def parseTermFromInput (n : ℕ) (code : TermTokens) : TermTokenResult :=
  parseTermTokens (code.length + 1) n code

theorem parseTermFromInput_primrec : Primrec₂ parseTermFromInput := by
  exact parseTermTokens_uniform_primrec.comp
    ((Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)).pair Primrec.id)

theorem parseTermFromInput_computable : Computable₂ parseTermFromInput :=
  parseTermFromInput_primrec.to_comp

theorem parseTermFromInput_correct (n : ℕ) (code : TermTokens) :
    parseTermFromInput n code =
      (Encoding.parseTerm (code.length + 1) n code).map encodeTermPair :=
  parseTermTokens_correct (code.length + 1) n code

theorem parseTermFromInput_encode {n : ℕ} (t : Term n) (rest : TermTokens) :
    parseTermFromInput n (Encoding.encodeTerm t ++ rest) =
      some (Encoding.encodeTerm t, rest) := by
  apply parseTermTokens_encode
  have ht := Encoding.termSize_le_length t
  simp only [List.length_append]
  omega

end YuTong.Presburger.ComputabilityFoundation
