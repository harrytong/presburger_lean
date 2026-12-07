module

public import UniformTermParser

/-!
Uniform primitive recursiveness of encoded formula parsing.
The table is indexed by scope and suffix. Its invariant has the explicit
budget n + fuel ≤ bound, allowing quantifier bodies to use scope n + 1.
No formula/truth computability result is assumed. Draft awaiting compilation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace YuTong.Presburger.ComputabilityFoundation

abbrev FormulaKey := ℕ × TermTokens

def encodeFormulaPair {n : ℕ} (p : Original.Syntax n × TermTokens) : TermTokenPair :=
  (Encoding.encodeFormula p.1, p.2)

def formulaUnaryTokens (tag : Encoding.Token) (p : TermTokenPair) : TermTokenPair :=
  (tag :: p.1, p.2)

def formulaBinaryTokens (tag : Encoding.Token)
    (p : TermTokenPair × TermTokenPair) : TermTokenPair :=
  (tag :: (p.1.1 ++ p.2.1), p.2.2)

theorem formulaUnaryTokens_primrec (tag : Encoding.Token) :
    Primrec (formulaUnaryTokens tag) :=
  (Primrec.list_cons.comp (Primrec.const tag) Primrec.fst).pair Primrec.snd

theorem formulaBinaryTokens_primrec (tag : Encoding.Token) :
    Primrec (formulaBinaryTokens tag) :=
  (Primrec.list_cons.comp (Primrec.const tag)
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.snd)

def formulaUnary (rec : FormulaKey → TermTokenResult) (tag : Encoding.Token)
    (key : FormulaKey) : TermTokenResult :=
  (rec key).map (formulaUnaryTokens tag)

def formulaBinary (rec : FormulaKey → TermTokenResult) (tag : Encoding.Token)
    (key : FormulaKey) : TermTokenResult :=
  (rec key).bind (fun p =>
    (rec (key.1, p.2)).map (fun q => formulaBinaryTokens tag (p, q)))

theorem formulaUnary_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → FormulaKey → TermTokenResult) (tag : Encoding.Token)
    (hr : Primrec₂ rec) : Primrec₂ (fun a key => formulaUnary (rec a) tag key) :=
  (Primrec.option_map₁ (formulaUnaryTokens_primrec tag)).comp hr

theorem formulaBinary_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → FormulaKey → TermTokenResult) (tag : Encoding.Token)
    (hr : Primrec₂ rec) : Primrec₂ (fun a key => formulaBinary (rec a) tag key) := by
  have hg : Primrec₂ (fun (a : α × FormulaKey) (p : TermTokenPair) =>
      (rec a.1 (a.2.1, p.2)).map (fun q => formulaBinaryTokens tag (p, q))) := by
    exact Primrec.option_map
      (hr.comp (Primrec.fst.comp Primrec.fst)
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          (Primrec.snd.comp Primrec.snd)))
      ((formulaBinaryTokens_primrec tag).comp
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  exact Primrec.option_bind hr hg

def formulaHeadStep (fuel : ℕ) (rec : FormulaKey → TermTokenResult)
    (n : ℕ) (p : Encoding.Token × TermTokens) : TermTokenResult :=
  if p.1 = Encoding.Token.eq then
    formulaBinary (fun key => parseTermTokens fuel key.1 key.2) .eq (n, p.2)
  else if p.1 = Encoding.Token.neg then formulaUnary rec .neg (n, p.2)
  else if p.1 = Encoding.Token.conj then formulaBinary rec .conj (n, p.2)
  else if p.1 = Encoding.Token.disj then formulaBinary rec .disj (n, p.2)
  else if p.1 = Encoding.Token.imp then formulaBinary rec .imp (n, p.2)
  else if p.1 = Encoding.Token.iff then formulaBinary rec .iff (n, p.2)
  else if p.1 = Encoding.Token.ex then formulaUnary rec .ex (n + 1, p.2)
  else if p.1 = Encoding.Token.all then formulaUnary rec .all (n + 1, p.2)
  else none

def formulaParseStep (fuel : ℕ) (rec : FormulaKey → TermTokenResult)
    (key : FormulaKey) : TermTokenResult :=
  List.casesOn key.2 none (fun t tail => formulaHeadStep fuel rec key.1 (t, tail))

def parseFormulaTokens : ℕ → ℕ → TermTokens → TermTokenResult
  | 0, _, _ => none
  | fuel + 1, n, code =>
    formulaParseStep fuel (fun key => parseFormulaTokens fuel key.1 key.2) (n, code)

theorem formulaHeadStep_parameterized_primrec {α : Type} [Primcodable α]
    (fuel scope : α → ℕ) (rec : α → FormulaKey → TermTokenResult)
    (hf : Primrec fuel) (hn : Primrec scope) (hr : Primrec₂ rec) :
    Primrec₂ (fun a p => formulaHeadStep (fuel a) (rec a) (scope a) p) := by
  have ht : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun p : α × (Encoding.Token × TermTokens) =>
      (scope p.1, p.2.2)) := (hn.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd)
  have hkq : Primrec (fun p : α × (Encoding.Token × TermTokens) =>
      (scope p.1 + 1, p.2.2)) :=
    (Primrec.succ.comp (hn.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.snd)
  have hterm : Primrec₂ (fun a (key : FormulaKey) =>
      parseTermTokens (fuel a) key.1 key.2) :=
    parseTermTokens_uniform_primrec.comp ((hf.comp Primrec.fst).pair Primrec.snd)
  have heq := (formulaBinary_parameterized_primrec
    (fun a key => parseTermTokens (fuel a) key.1 key.2) Encoding.Token.eq hterm).comp Primrec.fst hk
  have hneg := (formulaUnary_parameterized_primrec rec Encoding.Token.neg hr).comp Primrec.fst hk
  have hconj := (formulaBinary_parameterized_primrec rec Encoding.Token.conj hr).comp Primrec.fst hk
  have hdisj := (formulaBinary_parameterized_primrec rec Encoding.Token.disj hr).comp Primrec.fst hk
  have himp := (formulaBinary_parameterized_primrec rec Encoding.Token.imp hr).comp Primrec.fst hk
  have hiff := (formulaBinary_parameterized_primrec rec Encoding.Token.iff hr).comp Primrec.fst hk
  have hex := (formulaUnary_parameterized_primrec rec Encoding.Token.ex hr).comp Primrec.fst hkq
  have hall := (formulaUnary_parameterized_primrec rec Encoding.Token.all hr).comp Primrec.fst hkq
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.eq)) heq
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.neg)) hneg
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.conj)) hconj
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.disj)) hdisj
          (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.imp)) himp
            (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.iff)) hiff
              (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.ex)) hex
                (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.all)) hall
                  (Primrec.const none))))))))

theorem formulaParseStep_parameterized_primrec {α : Type} [Primcodable α]
    (fuel : α → ℕ) (rec : α → FormulaKey → TermTokenResult)
    (hf : Primrec fuel) (hr : Primrec₂ rec) :
    Primrec₂ (fun a key => formulaParseStep (fuel a) (rec a) key) := by
  have hf' : Primrec (fun a : α × FormulaKey => fuel a.1) := hf.comp Primrec.fst
  have hn : Primrec (fun a : α × FormulaKey => a.2.1) := Primrec.fst.comp Primrec.snd
  have hr' : Primrec₂ (fun (a : α × FormulaKey) key => rec a.1 key) :=
    hr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hs := formulaHeadStep_parameterized_primrec
    (fun a : α × FormulaKey => fuel a.1) (fun a => a.2.1)
    (fun a key => rec a.1 key) hf' hn hr'
  exact Primrec.list_casesOn (Primrec.snd.comp Primrec.snd)
    (Primrec.const (none : TermTokenResult)) hs

/-- Exact equality to the encoded output of the original scoped formula parser. -/
theorem parseFormulaTokens_correct (fuel n : ℕ) (code : TermTokens) :
    parseFormulaTokens fuel n code =
      (Encoding.parseFormula fuel n code).map encodeFormulaPair := by
  induction fuel generalizing n code with
  | zero => rfl
  | succ fuel ih =>
    cases code with
    | nil => rfl
    | cons tag tail =>
      cases tag with
      | eq =>
        cases hs : Encoding.parseTerm fuel n tail with
        | none => simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaBinary, parseTermTokens_correct, Encoding.parseFormula, hs]
        | some p =>
          rcases p with ⟨v, middle⟩
          cases ht : Encoding.parseTerm fuel n middle with
          | none => simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaBinary, parseTermTokens_correct, Encoding.parseFormula, hs, ht, encodeTermPair]
          | some q =>
            rcases q with ⟨w, rest⟩
            simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaBinary, parseTermTokens_correct, Encoding.parseFormula, hs, ht, encodeTermPair,
              formulaBinaryTokens, encodeFormulaPair, Encoding.encodeFormula]
      | conj =>
        cases hs : Encoding.parseFormula fuel n tail with
        | none => simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaBinary, ih, Encoding.parseFormula, hs]
        | some p =>
          rcases p with ⟨v, middle⟩
          cases ht : Encoding.parseFormula fuel n middle with
          | none => simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaBinary, ih, Encoding.parseFormula, hs, ht, encodeFormulaPair]
          | some q =>
            rcases q with ⟨w, rest⟩
            simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaBinary, ih, Encoding.parseFormula, hs, ht, encodeFormulaPair,
              formulaBinaryTokens, encodeFormulaPair, Encoding.encodeFormula]
      | disj =>
        cases hs : Encoding.parseFormula fuel n tail with
        | none => simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaBinary, ih, Encoding.parseFormula, hs]
        | some p =>
          rcases p with ⟨v, middle⟩
          cases ht : Encoding.parseFormula fuel n middle with
          | none => simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaBinary, ih, Encoding.parseFormula, hs, ht, encodeFormulaPair]
          | some q =>
            rcases q with ⟨w, rest⟩
            simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaBinary, ih, Encoding.parseFormula, hs, ht, encodeFormulaPair,
              formulaBinaryTokens, encodeFormulaPair, Encoding.encodeFormula]
      | imp =>
        cases hs : Encoding.parseFormula fuel n tail with
        | none => simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaBinary, ih, Encoding.parseFormula, hs]
        | some p =>
          rcases p with ⟨v, middle⟩
          cases ht : Encoding.parseFormula fuel n middle with
          | none => simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaBinary, ih, Encoding.parseFormula, hs, ht, encodeFormulaPair]
          | some q =>
            rcases q with ⟨w, rest⟩
            simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaBinary, ih, Encoding.parseFormula, hs, ht, encodeFormulaPair,
              formulaBinaryTokens, encodeFormulaPair, Encoding.encodeFormula]
      | iff =>
        cases hs : Encoding.parseFormula fuel n tail with
        | none => simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaBinary, ih, Encoding.parseFormula, hs]
        | some p =>
          rcases p with ⟨v, middle⟩
          cases ht : Encoding.parseFormula fuel n middle with
          | none => simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaBinary, ih, Encoding.parseFormula, hs, ht, encodeFormulaPair]
          | some q =>
            rcases q with ⟨w, rest⟩
            simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaBinary, ih, Encoding.parseFormula, hs, ht, encodeFormulaPair,
              formulaBinaryTokens, encodeFormulaPair, Encoding.encodeFormula]
      | neg =>
        cases hd : Encoding.parseFormula fuel n tail with
        | none =>
          simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaUnary,
            ih, Encoding.parseFormula, hd]
        | some p =>
          rcases p with ⟨v, rest⟩
          simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaUnary,
            ih, Encoding.parseFormula, hd, formulaUnaryTokens, encodeFormulaPair, Encoding.encodeFormula]
      | ex =>
        cases hd : Encoding.parseFormula fuel (n + 1) tail with
        | none =>
          simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaUnary,
            ih, Encoding.parseFormula, hd]
        | some p =>
          rcases p with ⟨v, rest⟩
          simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaUnary,
            ih, Encoding.parseFormula, hd, formulaUnaryTokens, encodeFormulaPair, Encoding.encodeFormula]
      | all =>
        cases hd : Encoding.parseFormula fuel (n + 1) tail with
        | none =>
          simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaUnary,
            ih, Encoding.parseFormula, hd]
        | some p =>
          rcases p with ⟨v, rest⟩
          simp [parseFormulaTokens, formulaParseStep, formulaHeadStep, formulaUnary,
            ih, Encoding.parseFormula, hd, formulaUnaryTokens, encodeFormulaPair, Encoding.encodeFormula]
      | zero | var | indexStep | indexEnd | succ | add => rfl

theorem formulaUnary_suffix (rec : FormulaKey → TermTokenResult) (tag : Encoding.Token)
    (key : FormulaKey) (encoded rest : TermTokens)
    (hr : ∀ key u tail, rec key = some (u, tail) → TokenSuffix tail key.2)
    (h : formulaUnary rec tag key = some (encoded, rest)) : TokenSuffix rest key.2 := by
  cases hd : rec key with
  | none => simp [formulaUnary, hd] at h
  | some p =>
    rcases p with ⟨u, tail⟩
    have hp : (tag :: u, tail) = (encoded, rest) := by
      simpa [formulaUnary, formulaUnaryTokens, hd] using h
    have ht : tail = rest := congrArg Prod.snd hp
    subst rest
    exact hr key u tail hd

theorem formulaBinary_suffix (rec : FormulaKey → TermTokenResult) (tag : Encoding.Token)
    (key : FormulaKey) (encoded rest : TermTokens)
    (hr : ∀ key u tail, rec key = some (u, tail) → TokenSuffix tail key.2)
    (h : formulaBinary rec tag key = some (encoded, rest)) : TokenSuffix rest key.2 := by
  cases hs : rec key with
  | none => simp [formulaBinary, hs] at h
  | some p =>
    rcases p with ⟨u, middle⟩
    cases ht : rec (key.1, middle) with
    | none => simp [formulaBinary, hs, ht] at h
    | some q =>
      rcases q with ⟨v, tail⟩
      have hp : (tag :: (u ++ v), tail) = (encoded, rest) := by
        simpa [formulaBinary, formulaBinaryTokens, hs, ht] using h
      have he : tail = rest := congrArg Prod.snd hp
      subst rest
      exact tokenSuffix_trans (hr (key.1, middle) v tail ht) (hr key u middle hs)

theorem formulaParseStep_suffix (fuel : ℕ) (rec : FormulaKey → TermTokenResult)
    (key : FormulaKey) (encoded rest : TermTokens)
    (hr : ∀ key u tail, rec key = some (u, tail) → TokenSuffix tail key.2)
    (h : formulaParseStep fuel rec key = some (encoded, rest)) : TokenSuffix rest key.2 := by
  rcases key with ⟨n, code⟩
  cases code with
  | nil => simp [formulaParseStep] at h
  | cons tag tail =>
    cases tag with
    | eq =>
      apply tokenSuffix_cons ?_ Encoding.Token.eq
      exact formulaBinary_suffix (fun k => parseTermTokens fuel k.1 k.2) .eq (n, tail)
        encoded rest (fun k u r h => parseTermTokens_suffix fuel k.1 k.2 u r h) h
    | neg =>
      exact tokenSuffix_cons (formulaUnary_suffix rec .neg (n, tail) encoded rest hr h) .neg
    | conj =>
      exact tokenSuffix_cons (formulaBinary_suffix rec .conj (n, tail) encoded rest hr h) .conj
    | disj =>
      exact tokenSuffix_cons (formulaBinary_suffix rec .disj (n, tail) encoded rest hr h) .disj
    | imp =>
      exact tokenSuffix_cons (formulaBinary_suffix rec .imp (n, tail) encoded rest hr h) .imp
    | iff =>
      exact tokenSuffix_cons (formulaBinary_suffix rec .iff (n, tail) encoded rest hr h) .iff
    | ex =>
      exact tokenSuffix_cons (formulaUnary_suffix rec .ex (n + 1, tail) encoded rest hr h) .ex
    | all =>
      exact tokenSuffix_cons (formulaUnary_suffix rec .all (n + 1, tail) encoded rest hr h) .all
    | zero | var | indexStep | indexEnd | succ | add =>
      simp [formulaParseStep, formulaHeadStep] at h

theorem parseFormulaTokens_suffix (fuel n : ℕ) (code encoded rest : TermTokens)
    (h : parseFormulaTokens fuel n code = some (encoded, rest)) : TokenSuffix rest code := by
  induction fuel generalizing n code encoded rest with
  | zero => simp [parseFormulaTokens] at h
  | succ fuel ih =>
    exact formulaParseStep_suffix fuel
      (fun key => parseFormulaTokens fuel key.1 key.2) (n, code) encoded rest
      (fun key u tail hd => ih key.1 key.2 u tail hd) h

abbrev FormulaTable := List (ℕ × TermTable)

def formulaScopeLookup (table : FormulaTable) (n : ℕ) : TermTable :=
  table.foldr (fun p answer => if p.1 = n then p.2 else answer) []

def formulaTableLookup (table : FormulaTable) (key : FormulaKey) : TermTokenResult :=
  termTableLookup (formulaScopeLookup table key.1) key.2

theorem formulaScopeLookup_primrec : Primrec₂ formulaScopeLookup := by
  have hs : Primrec₂ (fun (a : FormulaTable × ℕ)
      (p : (ℕ × TermTable) × TermTable) => if p.1.1 = a.2 then p.1.2 else p.2) := by
    exact Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const ([] : TermTable)) hs

theorem formulaTableLookup_primrec : Primrec₂ formulaTableLookup := by
  exact termTableLookup_primrec.comp
    (formulaScopeLookup_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

theorem formulaScopeLookup_map (scopes : List ℕ) (f : ℕ → TermTable)
    (n : ℕ) (h : n ∈ scopes) :
    formulaScopeLookup (scopes.map (fun k => (k, f k))) n = f n := by
  induction scopes generalizing n with
  | nil => simp at h
  | cons k scopes ih =>
    by_cases hk : k = n
    · subst k
      simp [formulaScopeLookup]
    · have hn : n ∈ scopes := by
        rcases List.mem_cons.mp h with he | hm
        · exact False.elim (hk he.symm)
        · exact hm
      simpa [formulaScopeLookup, hk] using ih n hn

/-- Every stage stores all scopes up to the fixed budget, and every input suffix. -/
def formulaTableUpdate (p : ℕ × TermTokens) (r : ℕ × FormulaTable) : FormulaTable :=
  (List.range (p.1 + 1)).map (fun n =>
    (n, (tokenSuffixes p.2).map (fun code =>
      (code, formulaParseStep r.1 (formulaTableLookup r.2) (n, code)))))

theorem formulaTableUpdate_primrec : Primrec₂ formulaTableUpdate := by
  have hf : Primrec (fun a : (ℕ × TermTokens) × (ℕ × FormulaTable) => a.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hr : Primrec₂ (fun (a : (ℕ × TermTokens) × (ℕ × FormulaTable)) key =>
      formulaTableLookup a.2.2 key) :=
    formulaTableLookup_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hs := formulaParseStep_parameterized_primrec
    (fun a : (ℕ × TermTokens) × (ℕ × FormulaTable) => a.2.1)
    (fun a key => formulaTableLookup a.2.2 key) hf hr
  have hrow : Primrec₂ (fun (a : (ℕ × TermTokens) × (ℕ × FormulaTable)) (n : ℕ) =>
      (tokenSuffixes a.1.2).map (fun code =>
        (code, formulaParseStep a.2.1 (formulaTableLookup a.2.2) (n, code)))) := by
    exact Primrec.list_map
      (tokenSuffixes_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.pair (hs.comp (Primrec.fst.comp Primrec.fst)
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
  exact Primrec.list_map
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.snd.pair hrow)

def formulaTable (fuel bound : ℕ) (root : TermTokens) : FormulaTable :=
  Nat.rec (motive := fun _ => FormulaTable) []
    (fun k table => formulaTableUpdate (bound, root) (k, table)) fuel

theorem formulaTable_primrec :
    Primrec₂ (fun (p : ℕ × TermTokens) fuel => formulaTable fuel p.1 p.2) := by
  exact Primrec.nat_rec (Primrec.const ([] : FormulaTable)) formulaTableUpdate_primrec

/-- Agreement is needed only at the scopes/suffixes actually queried. -/
theorem formulaBinary_agrees (f g : FormulaKey → TermTokenResult) (tag : Encoding.Token)
    (n : ℕ) (root code : TermTokens)
    (hlookup : ∀ c, TokenSuffix c root → f (n, c) = g (n, c))
    (hresult : ∀ c u r, g (n, c) = some (u, r) → TokenSuffix r c)
    (hcode : TokenSuffix code root) :
    formulaBinary f tag (n, code) = formulaBinary g tag (n, code) := by
  unfold formulaBinary
  rw [hlookup code hcode]
  cases hd : g (n, code) with
  | none => rfl
  | some p =>
    have hrest : TokenSuffix p.2 root :=
      tokenSuffix_trans (hresult code p.1 p.2 hd) hcode
    change (f (n, p.2)).map (fun q => formulaBinaryTokens tag (p, q)) =
      (g (n, p.2)).map (fun q => formulaBinaryTokens tag (p, q))
    rw [hlookup p.2 hrest]

theorem formulaParseStep_table_correct (fuel bound n : ℕ) (root code : TermTokens)
    (table : FormulaTable)
    (hlookup : ∀ m c, m + fuel ≤ bound → TokenSuffix c root →
      formulaTableLookup table (m, c) = parseFormulaTokens fuel m c)
    (hn : n + (fuel + 1) ≤ bound) (hcode : TokenSuffix code root) :
    formulaParseStep fuel (formulaTableLookup table) (n, code) =
      parseFormulaTokens (fuel + 1) n code := by
  change formulaParseStep fuel (formulaTableLookup table) (n, code) =
    formulaParseStep fuel (fun key => parseFormulaTokens fuel key.1 key.2) (n, code)
  cases code with
  | nil => rfl
  | cons tag tail =>
    have htail : TokenSuffix tail root :=
      tokenSuffix_trans (tokenSuffix_tail tag tail) hcode
    have hsame : n + fuel ≤ bound := by omega
    have hnext : (n + 1) + fuel ≤ bound := by omega
    cases tag with

    | conj =>
      change formulaBinary (formulaTableLookup table) .conj (n, tail) =
        formulaBinary (fun key => parseFormulaTokens fuel key.1 key.2) .conj (n, tail)
      exact formulaBinary_agrees _ _ .conj n root tail
        (fun c hc => hlookup n c hsame hc)
        (fun c u r hd => parseFormulaTokens_suffix fuel n c u r hd) htail
    | disj =>
      change formulaBinary (formulaTableLookup table) .disj (n, tail) =
        formulaBinary (fun key => parseFormulaTokens fuel key.1 key.2) .disj (n, tail)
      exact formulaBinary_agrees _ _ .disj n root tail
        (fun c hc => hlookup n c hsame hc)
        (fun c u r hd => parseFormulaTokens_suffix fuel n c u r hd) htail
    | imp =>
      change formulaBinary (formulaTableLookup table) .imp (n, tail) =
        formulaBinary (fun key => parseFormulaTokens fuel key.1 key.2) .imp (n, tail)
      exact formulaBinary_agrees _ _ .imp n root tail
        (fun c hc => hlookup n c hsame hc)
        (fun c u r hd => parseFormulaTokens_suffix fuel n c u r hd) htail
    | iff =>
      change formulaBinary (formulaTableLookup table) .iff (n, tail) =
        formulaBinary (fun key => parseFormulaTokens fuel key.1 key.2) .iff (n, tail)
      exact formulaBinary_agrees _ _ .iff n root tail
        (fun c hc => hlookup n c hsame hc)
        (fun c u r hd => parseFormulaTokens_suffix fuel n c u r hd) htail
    | neg =>
      change (formulaTableLookup table (n, tail)).map (formulaUnaryTokens .neg) =
        (parseFormulaTokens fuel n tail).map (formulaUnaryTokens .neg)
      rw [hlookup n tail hsame htail]
    | ex =>
      change (formulaTableLookup table ((n + 1), tail)).map (formulaUnaryTokens .ex) =
        (parseFormulaTokens fuel (n + 1) tail).map (formulaUnaryTokens .ex)
      rw [hlookup (n + 1) tail hnext htail]
    | all =>
      change (formulaTableLookup table ((n + 1), tail)).map (formulaUnaryTokens .all) =
        (parseFormulaTokens fuel (n + 1) tail).map (formulaUnaryTokens .all)
      rw [hlookup (n + 1) tail hnext htail]
    | eq | zero | var | indexStep | indexEnd | succ | add => rfl

theorem formulaTable_correct (fuel bound : ℕ) (root : TermTokens)
    (n : ℕ) (code : TermTokens) (hn : n + fuel ≤ bound) (hcode : TokenSuffix code root) :
    formulaTableLookup (formulaTable fuel bound root) (n, code) =
      parseFormulaTokens fuel n code := by
  induction fuel generalizing n code with
  | zero => rfl
  | succ fuel ih =>
    change formulaTableLookup
      (formulaTableUpdate (bound, root) (fuel, formulaTable fuel bound root)) (n, code) = _
    have hmem : n ∈ List.range (bound + 1) := List.mem_range.mpr (by omega)
    simp only [formulaTableLookup, formulaTableUpdate]
    rw [formulaScopeLookup_map _ _ n hmem]
    rw [termTableLookup_map _ _ code (tokenSuffixes_complete hcode)]
    apply formulaParseStep_table_correct fuel bound n root code (formulaTable fuel bound root)
    · intro m c hm hc
      exact ih m c hm hc
    · exact hn
    · exact hcode

def uniformFormulaParser (p : ℕ × ℕ × TermTokens) : TermTokenResult :=
  formulaTableLookup (formulaTable p.1 (p.2.1 + p.1) p.2.2) p.2

theorem uniformFormulaParser_primrec : Primrec uniformFormulaParser := by
  have hp : Primrec (fun p : ℕ × ℕ × TermTokens => (p.2.1 + p.1, p.2.2)) :=
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).pair
      (Primrec.snd.comp Primrec.snd)
  exact formulaTableLookup_primrec.comp
    (formulaTable_primrec.comp hp Primrec.fst) Primrec.snd

theorem uniformFormulaParser_correct (p : ℕ × ℕ × TermTokens) :
    uniformFormulaParser p = parseFormulaTokens p.1 p.2.1 p.2.2 := by
  exact formulaTable_correct p.1 (p.2.1 + p.1) p.2.2 p.2.1 p.2.2
    (Nat.le_refl _) (tokenSuffix_refl p.2.2)

theorem parseFormulaTokens_uniform_primrec :
    Primrec (fun p : ℕ × ℕ × TermTokens => parseFormulaTokens p.1 p.2.1 p.2.2) :=
  uniformFormulaParser_primrec.of_eq uniformFormulaParser_correct

theorem parseFormulaTokens_uniform_computable :
    Computable (fun p : ℕ × ℕ × TermTokens => parseFormulaTokens p.1 p.2.1 p.2.2) :=
  parseFormulaTokens_uniform_primrec.to_comp

theorem encodedParseFormula_uniform_primrec :
    Primrec (fun p : ℕ × ℕ × TermTokens =>
      (Encoding.parseFormula p.1 p.2.1 p.2.2).map encodeFormulaPair) := by
  exact parseFormulaTokens_uniform_primrec.of_eq
    (fun p => parseFormulaTokens_correct p.1 p.2.1 p.2.2)

theorem parseFormulaTokens_none_iff (fuel n : ℕ) (code : TermTokens) :
    parseFormulaTokens fuel n code = none ↔ Encoding.parseFormula fuel n code = none := by
  rw [parseFormulaTokens_correct]
  cases Encoding.parseFormula fuel n code <;> simp

def parseFormulaFromInput (n : ℕ) (code : TermTokens) : TermTokenResult :=
  parseFormulaTokens (code.length + 1) n code

theorem parseFormulaFromInput_primrec : Primrec₂ parseFormulaFromInput := by
  exact parseFormulaTokens_uniform_primrec.comp
    ((Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)).pair Primrec.id)

theorem parseFormulaFromInput_computable : Computable₂ parseFormulaFromInput :=
  parseFormulaFromInput_primrec.to_comp

theorem parseFormulaFromInput_correct (n : ℕ) (code : TermTokens) :
    parseFormulaFromInput n code =
      (Encoding.parseFormula (code.length + 1) n code).map encodeFormulaPair :=
  parseFormulaTokens_correct (code.length + 1) n code

theorem parseFormulaFromInput_encode {n : ℕ} (f : Original.Syntax n) (rest : TermTokens) :
    parseFormulaFromInput n (Encoding.encodeFormula f ++ rest) =
      some (Encoding.encodeFormula f, rest) := by
  unfold parseFormulaFromInput
  rw [parseFormulaTokens_correct]
  have hf : Encoding.formulaSize f ≤ (Encoding.encodeFormula f ++ rest).length + 1 := by
    have h := Encoding.formulaSize_le_length f
    simp only [List.length_append]
    omega
  rw [Encoding.parseFormula_encode f _ rest hf]
  rfl

end YuTong.Presburger.ComputabilityFoundation

