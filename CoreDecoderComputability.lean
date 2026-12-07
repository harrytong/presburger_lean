module

public import CoreTranslationComputability

/-!
Full core parser and decoder computability, including order, congruence,
truth, and falsity. The finite table tracks both suffixes and scope budgets.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation

/-- Replace the equality tag from the term-pair parser by the core atom header. -/
def coreWrap (header : TermTokens) (p : TermTokenPair) : TermTokenPair :=
  (header ++ p.1.tail, p.2)

theorem coreWrap_primrec : Primrec₂ coreWrap :=
  (Primrec.list_append.comp Primrec.fst
    (Primrec.list_tail.comp (Primrec.fst.comp Primrec.snd))).pair
      (Primrec.snd.comp Primrec.snd)

def coreWrappedTerms (fuel n : ℕ) (header code : TermTokens) : TermTokenResult :=
  (formulaBinary (fun key => parseTermTokens fuel key.1 key.2) .eq (n, code)).map
    (coreWrap header)

theorem coreWrappedTerms_primrec :
    Primrec (fun p : ℕ × ℕ × TermTokens × TermTokens =>
      coreWrappedTerms p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hb := formulaBinary_parameterized_primrec
    (fun fuel key => parseTermTokens fuel key.1 key.2) Encoding.Token.eq
    parseTermTokens_uniform_primrec
  have hp : Primrec (fun p : ℕ × ℕ × TermTokens × TermTokens =>
      formulaBinary (fun key => parseTermTokens p.1 key.1 key.2) .eq (p.2.1, p.2.2.2)) :=
    hb.comp Primrec.fst ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hw : Primrec₂ (fun (p : ℕ × ℕ × TermTokens × TermTokens) r => coreWrap p.2.2.1 r) :=
    coreWrap_primrec.comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd
  exact Primrec.option_map hp hw

def coreCongruenceTokens (fuel n : ℕ) (code : TermTokens) : TermTokenResult :=
  (Encoding.readIndex code).bind (fun p =>
    if 0 < p.1 then
      coreWrappedTerms fuel n ([.indexStep, .var] ++ Encoding.encodeIndex p.1) p.2
    else none)

theorem coreCongruenceTokens_primrec :
    Primrec (fun p : ℕ × ℕ × TermTokens => coreCongruenceTokens p.1 p.2.1 p.2.2) := by
  have ho : Primrec (fun p : ℕ × ℕ × TermTokens => Encoding.readIndex p.2.2) :=
    readIndex_primrec.comp (Primrec.snd.comp Primrec.snd)
  have hg : Primrec₂ (fun (a : ℕ × ℕ × TermTokens) (p : IndexPair) =>
      if 0 < p.1 then
        coreWrappedTerms a.1 a.2.1 ([.indexStep, .var] ++ Encoding.encodeIndex p.1) p.2
      else none) := by
    have hf : Primrec (fun a : (ℕ × ℕ × TermTokens) × IndexPair => a.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hn : Primrec (fun a : (ℕ × ℕ × TermTokens) × IndexPair => a.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hk : Primrec (fun a : (ℕ × ℕ × TermTokens) × IndexPair => a.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hc : Primrec (fun a : (ℕ × ℕ × TermTokens) × IndexPair => a.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hh := Primrec.list_append.comp (Primrec.const ([.indexStep, .var] : TermTokens))
      (encodeIndex_primrec.comp hk)
    exact Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) hk)
      (coreWrappedTerms_primrec.comp (hf.pair (hn.pair (hh.pair hc)))) (Primrec.const none)
  exact Primrec.option_bind ho hg

def coreEscapeHead (fuel n : ℕ) (p : Encoding.Token × TermTokens) : TermTokenResult :=
  if p.1 = Encoding.Token.zero then some ([.indexStep, .zero], p.2)
  else if p.1 = Encoding.Token.succ then some ([.indexStep, .succ], p.2)
  else if p.1 = Encoding.Token.eq then coreWrappedTerms fuel n [.indexStep, .eq] p.2
  else if p.1 = Encoding.Token.var then coreCongruenceTokens fuel n p.2
  else none

def coreEscape (fuel n : ℕ) (code : TermTokens) : TermTokenResult :=
  List.casesOn code none (fun tag tail => coreEscapeHead fuel n (tag, tail))

theorem coreEscapeHead_parameterized_primrec {α : Type} [Primcodable α]
    (fuel scope : α → ℕ) (hf : Primrec fuel) (hn : Primrec scope) :
    Primrec₂ (fun a p => coreEscapeHead (fuel a) (scope a) p) := by
  have ht : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hz := Primrec.option_some.comp ((Primrec.const ([.indexStep, .zero] : TermTokens)).pair hc)
  have hs := Primrec.option_some.comp ((Primrec.const ([.indexStep, .succ] : TermTokens)).pair hc)
  have hl := coreWrappedTerms_primrec.comp ((hf.comp Primrec.fst).pair
    ((hn.comp Primrec.fst).pair ((Primrec.const ([.indexStep, .eq] : TermTokens)).pair hc)))
  have hm := coreCongruenceTokens_primrec.comp ((hf.comp Primrec.fst).pair
    ((hn.comp Primrec.fst).pair hc))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.zero)) hz
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.succ)) hs
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.eq)) hl
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.var)) hm (Primrec.const none))))

theorem coreEscape_primrec :
    Primrec (fun p : ℕ × ℕ × TermTokens => coreEscape p.1 p.2.1 p.2.2) := by
  exact Primrec.list_casesOn (Primrec.snd.comp Primrec.snd) (Primrec.const none)
    (coreEscapeHead_parameterized_primrec (fun p : ℕ × ℕ × TermTokens => p.1)
      (fun p => p.2.1) Primrec.fst (Primrec.fst.comp Primrec.snd))

def coreHeadStep (fuel : ℕ) (rec : FormulaKey → TermTokenResult)
    (n : ℕ) (p : Encoding.Token × TermTokens) : TermTokenResult :=
  if p.1 = Encoding.Token.indexStep then coreEscape fuel n p.2
  else formulaHeadStep fuel rec n p

def coreParseStep (fuel : ℕ) (rec : FormulaKey → TermTokenResult)
    (key : FormulaKey) : TermTokenResult :=
  List.casesOn key.2 none (fun t tail => coreHeadStep fuel rec key.1 (t, tail))

def parseCoreTokens : ℕ → ℕ → TermTokens → TermTokenResult
  | 0, _, _ => none
  | fuel + 1, n, code =>
    coreParseStep fuel (fun key => parseCoreTokens fuel key.1 key.2) (n, code)

def encodeCorePair {n : ℕ} (p : Formula n × TermTokens) : TermTokenPair :=
  (CoreTranslation.encodeCore p.1, p.2)

theorem coreHeadStep_parameterized_primrec {α : Type} [Primcodable α]
    (fuel scope : α → ℕ) (rec : α → FormulaKey → TermTokenResult)
    (hf : Primrec fuel) (hn : Primrec scope) (hr : Primrec₂ rec) :
    Primrec₂ (fun a p => coreHeadStep (fuel a) (rec a) (scope a) p) := by
  have ht : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have he : Primrec (fun p : α × (Encoding.Token × TermTokens) =>
      coreEscape (fuel p.1) (scope p.1) p.2.2) :=
    coreEscape_primrec.comp ((hf.comp Primrec.fst).pair
      ((hn.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd)))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.indexStep)) he
    (formulaHeadStep_parameterized_primrec fuel scope rec hf hn hr)

theorem coreParseStep_parameterized_primrec {α : Type} [Primcodable α]
    (fuel : α → ℕ) (rec : α → FormulaKey → TermTokenResult)
    (hf : Primrec fuel) (hr : Primrec₂ rec) :
    Primrec₂ (fun a key => coreParseStep (fuel a) (rec a) key) := by
  have hf' : Primrec (fun a : α × FormulaKey => fuel a.1) := hf.comp Primrec.fst
  have hn : Primrec (fun a : α × FormulaKey => a.2.1) := Primrec.fst.comp Primrec.snd
  have hr' : Primrec₂ (fun (a : α × FormulaKey) key => rec a.1 key) :=
    hr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hs := coreHeadStep_parameterized_primrec
    (fun a : α × FormulaKey => fuel a.1) (fun a => a.2.1)
    (fun a key => rec a.1 key) hf' hn hr'
  exact Primrec.list_casesOn (Primrec.snd.comp Primrec.snd)
    (Primrec.const (none : TermTokenResult)) hs

theorem parseCoreTokens_correct (fuel n : ℕ) (code : TermTokens) :
    parseCoreTokens fuel n code =
      (CoreTranslation.parseCore fuel n code).map encodeCorePair := by
  induction fuel generalizing n code with
  | zero => rfl
  | succ fuel ih =>
    cases code with
    | nil => rfl
    | cons tag tail =>
      cases tag with
      | eq =>
        cases hs : Encoding.parseTerm fuel n tail with
        | none => simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaBinary, parseTermTokens_correct, CoreTranslation.parseCore, hs]
        | some p =>
          rcases p with ⟨v, middle⟩
          cases ht : Encoding.parseTerm fuel n middle with
          | none => simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaBinary, parseTermTokens_correct, CoreTranslation.parseCore, hs, ht, encodeTermPair]
          | some q =>
            rcases q with ⟨w, rest⟩
            simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaBinary, parseTermTokens_correct, CoreTranslation.parseCore, hs, ht, encodeTermPair,
              formulaBinaryTokens, encodeCorePair, CoreTranslation.encodeCore, CoreTranslation.encodeAtom]
      | conj =>
        cases hs : CoreTranslation.parseCore fuel n tail with
        | none => simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaBinary, ih, CoreTranslation.parseCore, hs]
        | some p =>
          rcases p with ⟨v, middle⟩
          cases ht : CoreTranslation.parseCore fuel n middle with
          | none => simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaBinary, ih, CoreTranslation.parseCore, hs, ht, encodeCorePair]
          | some q =>
            rcases q with ⟨w, rest⟩
            simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaBinary, ih, CoreTranslation.parseCore, hs, ht, encodeCorePair,
              formulaBinaryTokens, encodeCorePair, CoreTranslation.encodeCore]
      | disj =>
        cases hs : CoreTranslation.parseCore fuel n tail with
        | none => simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaBinary, ih, CoreTranslation.parseCore, hs]
        | some p =>
          rcases p with ⟨v, middle⟩
          cases ht : CoreTranslation.parseCore fuel n middle with
          | none => simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaBinary, ih, CoreTranslation.parseCore, hs, ht, encodeCorePair]
          | some q =>
            rcases q with ⟨w, rest⟩
            simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaBinary, ih, CoreTranslation.parseCore, hs, ht, encodeCorePair,
              formulaBinaryTokens, encodeCorePair, CoreTranslation.encodeCore]
      | imp =>
        cases hs : CoreTranslation.parseCore fuel n tail with
        | none => simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaBinary, ih, CoreTranslation.parseCore, hs]
        | some p =>
          rcases p with ⟨v, middle⟩
          cases ht : CoreTranslation.parseCore fuel n middle with
          | none => simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaBinary, ih, CoreTranslation.parseCore, hs, ht, encodeCorePair]
          | some q =>
            rcases q with ⟨w, rest⟩
            simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaBinary, ih, CoreTranslation.parseCore, hs, ht, encodeCorePair,
              formulaBinaryTokens, encodeCorePair, CoreTranslation.encodeCore]
      | iff =>
        cases hs : CoreTranslation.parseCore fuel n tail with
        | none => simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaBinary, ih, CoreTranslation.parseCore, hs]
        | some p =>
          rcases p with ⟨v, middle⟩
          cases ht : CoreTranslation.parseCore fuel n middle with
          | none => simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaBinary, ih, CoreTranslation.parseCore, hs, ht, encodeCorePair]
          | some q =>
            rcases q with ⟨w, rest⟩
            simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaBinary, ih, CoreTranslation.parseCore, hs, ht, encodeCorePair,
              formulaBinaryTokens, encodeCorePair, CoreTranslation.encodeCore]
      | neg =>
        cases hd : CoreTranslation.parseCore fuel n tail with
        | none =>
          simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaUnary,
            ih, CoreTranslation.parseCore, hd]
        | some p =>
          rcases p with ⟨v, rest⟩
          simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaUnary,
            ih, CoreTranslation.parseCore, hd, formulaUnaryTokens, encodeCorePair, CoreTranslation.encodeCore]
      | ex =>
        cases hd : CoreTranslation.parseCore fuel (n + 1) tail with
        | none =>
          simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaUnary,
            ih, CoreTranslation.parseCore, hd]
        | some p =>
          rcases p with ⟨v, rest⟩
          simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaUnary,
            ih, CoreTranslation.parseCore, hd, formulaUnaryTokens, encodeCorePair, CoreTranslation.encodeCore]
      | all =>
        cases hd : CoreTranslation.parseCore fuel (n + 1) tail with
        | none =>
          simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaUnary,
            ih, CoreTranslation.parseCore, hd]
        | some p =>
          rcases p with ⟨v, rest⟩
          simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaHeadStep, formulaUnary,
            ih, CoreTranslation.parseCore, hd, formulaUnaryTokens, encodeCorePair, CoreTranslation.encodeCore]
      | indexStep =>
        cases tail with
        | nil => rfl
        | cons sub tail' =>
          cases sub with
          | zero => rfl
          | succ => rfl
          | eq =>
            cases hs : Encoding.parseTerm fuel n tail' with
            | none => simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaBinary, coreEscape, coreEscapeHead, coreWrappedTerms, parseTermTokens_correct, CoreTranslation.parseCore, hs]
            | some p =>
              rcases p with ⟨v, middle⟩
              cases ht : Encoding.parseTerm fuel n middle with
              | none => simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaBinary, coreEscape, coreEscapeHead, coreWrappedTerms, parseTermTokens_correct, CoreTranslation.parseCore, hs, ht, encodeTermPair]
              | some q =>
                rcases q with ⟨w, rest⟩
                simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaBinary, coreEscape, coreEscapeHead, coreWrappedTerms, coreWrap, parseTermTokens_correct, CoreTranslation.parseCore, hs, ht, encodeTermPair,
                  formulaBinaryTokens, encodeCorePair, CoreTranslation.encodeCore, CoreTranslation.encodeAtom, coreEscape, coreEscapeHead, coreWrappedTerms, coreWrap]
          | var =>
            cases hread : Encoding.readIndex tail' with
            | none =>
              simp [parseCoreTokens, coreParseStep, coreHeadStep, coreEscape,
                coreEscapeHead, coreCongruenceTokens, CoreTranslation.parseCore, hread]
            | some p =>
              rcases p with ⟨k, rest⟩
              by_cases hk : 0 < k
              ·
                cases hs : Encoding.parseTerm fuel n rest with
                | none => simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaBinary, coreEscape, coreEscapeHead, coreWrappedTerms, coreCongruenceTokens, parseTermTokens_correct, CoreTranslation.parseCore, hread, hk, hs]
                | some p =>
                  rcases p with ⟨v, middle⟩
                  cases ht : Encoding.parseTerm fuel n middle with
                  | none => simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaBinary, coreEscape, coreEscapeHead, coreWrappedTerms, coreCongruenceTokens, parseTermTokens_correct, CoreTranslation.parseCore, hread, hk, hs, ht, encodeTermPair]
                  | some q =>
                    rcases q with ⟨w, rest⟩
                    simp [parseCoreTokens, coreParseStep, coreHeadStep, formulaBinary, coreEscape, coreEscapeHead, coreWrappedTerms, coreWrap, coreCongruenceTokens, parseTermTokens_correct, CoreTranslation.parseCore, hs, ht, encodeTermPair,
                      formulaBinaryTokens, encodeCorePair, CoreTranslation.encodeCore, CoreTranslation.encodeAtom, List.append_assoc, coreEscape, coreEscapeHead, coreWrappedTerms, coreWrap, coreCongruenceTokens, hread, hk]
              · simp [parseCoreTokens, coreParseStep, coreHeadStep, coreEscape,
                  coreEscapeHead, coreCongruenceTokens, CoreTranslation.parseCore, hread, hk]
          | indexStep | indexEnd | add | neg | conj | disj | imp | iff | ex | all => rfl
      | zero | var | indexEnd | succ | add => rfl

theorem coreWrappedTerms_suffix (fuel n : ℕ) (header code encoded rest : TermTokens)
    (h : coreWrappedTerms fuel n header code = some (encoded, rest)) : TokenSuffix rest code := by
  cases hd : formulaBinary (fun key => parseTermTokens fuel key.1 key.2) .eq (n, code) with
  | none => simp [coreWrappedTerms, hd] at h
  | some p =>
    have hp : coreWrap header p = (encoded, rest) := by
      simpa [coreWrappedTerms, hd] using h
    have ht : p.2 = rest := congrArg Prod.snd hp
    subst rest
    exact formulaBinary_suffix (fun key => parseTermTokens fuel key.1 key.2) .eq
      (n, code) p.1 p.2 (fun key u r hh => parseTermTokens_suffix fuel key.1 key.2 u r hh) hd

theorem coreCongruenceTokens_suffix (fuel n : ℕ) (code encoded rest : TermTokens)
    (h : coreCongruenceTokens fuel n code = some (encoded, rest)) : TokenSuffix rest code := by
  cases hd : Encoding.readIndex code with
  | none => simp [coreCongruenceTokens, hd] at h
  | some p =>
    rcases p with ⟨k, tail⟩
    by_cases hk : 0 < k
    · have hp : coreWrappedTerms fuel n ([.indexStep, .var] ++ Encoding.encodeIndex k) tail =
          some (encoded, rest) := by simpa [coreCongruenceTokens, hd, hk] using h
      exact tokenSuffix_trans (coreWrappedTerms_suffix fuel n _ tail encoded rest hp)
        ⟨Encoding.encodeIndex k, readIndex_sound code k tail hd⟩
    · simp [coreCongruenceTokens, hd, hk] at h

theorem coreEscape_suffix (fuel n : ℕ) (code encoded rest : TermTokens)
    (h : coreEscape fuel n code = some (encoded, rest)) : TokenSuffix rest code := by
  cases code with
  | nil => simp [coreEscape] at h
  | cons tag tail =>
    cases tag with
    | zero =>
      have hp : ([Encoding.Token.indexStep, .zero], tail) = (encoded, rest) := Option.some.inj h
      have ht : tail = rest := congrArg Prod.snd hp
      subst rest
      exact tokenSuffix_tail _ _
    | succ =>
      have hp : ([Encoding.Token.indexStep, .succ], tail) = (encoded, rest) := Option.some.inj h
      have ht : tail = rest := congrArg Prod.snd hp
      subst rest
      exact tokenSuffix_tail _ _
    | eq =>
      exact tokenSuffix_cons (coreWrappedTerms_suffix fuel n [.indexStep, .eq] tail encoded rest h) .eq
    | var =>
      exact tokenSuffix_cons (coreCongruenceTokens_suffix fuel n tail encoded rest h) .var
    | indexStep | indexEnd | add | neg | conj | disj | imp | iff | ex | all =>
      simp [coreEscape, coreEscapeHead] at h

theorem coreParseStep_suffix (fuel : ℕ) (rec : FormulaKey → TermTokenResult)
    (key : FormulaKey) (encoded rest : TermTokens)
    (hr : ∀ key u tail, rec key = some (u, tail) → TokenSuffix tail key.2)
    (h : coreParseStep fuel rec key = some (encoded, rest)) : TokenSuffix rest key.2 := by
  rcases key with ⟨n, code⟩
  cases code with
  | nil => simp [coreParseStep] at h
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
    | indexStep =>
      exact tokenSuffix_cons (coreEscape_suffix fuel n tail encoded rest h) .indexStep
    | zero | var | indexEnd | succ | add =>
      simp [coreParseStep, coreHeadStep, formulaHeadStep] at h

theorem parseCoreTokens_suffix (fuel n : ℕ) (code encoded rest : TermTokens)
    (h : parseCoreTokens fuel n code = some (encoded, rest)) : TokenSuffix rest code := by
  induction fuel generalizing n code encoded rest with
  | zero => simp [parseCoreTokens] at h
  | succ fuel ih =>
    exact coreParseStep_suffix fuel
      (fun key => parseCoreTokens fuel key.1 key.2) (n, code) encoded rest
      (fun key u tail hd => ih key.1 key.2 u tail hd) h

/-- Every stage stores all scopes up to the fixed budget, and every input suffix. -/
def coreTableUpdate (p : ℕ × TermTokens) (r : ℕ × FormulaTable) : FormulaTable :=
  (List.range (p.1 + 1)).map (fun n =>
    (n, (tokenSuffixes p.2).map (fun code =>
      (code, coreParseStep r.1 (formulaTableLookup r.2) (n, code)))))

theorem coreTableUpdate_primrec : Primrec₂ coreTableUpdate := by
  have hf : Primrec (fun a : (ℕ × TermTokens) × (ℕ × FormulaTable) => a.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hr : Primrec₂ (fun (a : (ℕ × TermTokens) × (ℕ × FormulaTable)) key =>
      formulaTableLookup a.2.2 key) :=
    formulaTableLookup_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hs := coreParseStep_parameterized_primrec
    (fun a : (ℕ × TermTokens) × (ℕ × FormulaTable) => a.2.1)
    (fun a key => formulaTableLookup a.2.2 key) hf hr
  have hrow : Primrec₂ (fun (a : (ℕ × TermTokens) × (ℕ × FormulaTable)) (n : ℕ) =>
      (tokenSuffixes a.1.2).map (fun code =>
        (code, coreParseStep a.2.1 (formulaTableLookup a.2.2) (n, code)))) := by
    exact Primrec.list_map
      (tokenSuffixes_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.pair (hs.comp (Primrec.fst.comp Primrec.fst)
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
  exact Primrec.list_map
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.snd.pair hrow)

def coreTable (fuel bound : ℕ) (root : TermTokens) : FormulaTable :=
  Nat.rec (motive := fun _ => FormulaTable) []
    (fun k table => coreTableUpdate (bound, root) (k, table)) fuel

theorem coreTable_primrec :
    Primrec₂ (fun (p : ℕ × TermTokens) fuel => coreTable fuel p.1 p.2) := by
  exact Primrec.nat_rec (Primrec.const ([] : FormulaTable)) coreTableUpdate_primrec

theorem coreParseStep_table_correct (fuel bound n : ℕ) (root code : TermTokens)
    (table : FormulaTable)
    (hlookup : ∀ m c, m + fuel ≤ bound → TokenSuffix c root →
      formulaTableLookup table (m, c) = parseCoreTokens fuel m c)
    (hn : n + (fuel + 1) ≤ bound) (hcode : TokenSuffix code root) :
    coreParseStep fuel (formulaTableLookup table) (n, code) =
      parseCoreTokens (fuel + 1) n code := by
  change coreParseStep fuel (formulaTableLookup table) (n, code) =
    coreParseStep fuel (fun key => parseCoreTokens fuel key.1 key.2) (n, code)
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
        formulaBinary (fun key => parseCoreTokens fuel key.1 key.2) .conj (n, tail)
      exact formulaBinary_agrees _ _ .conj n root tail
        (fun c hc => hlookup n c hsame hc)
        (fun c u r hd => parseCoreTokens_suffix fuel n c u r hd) htail
    | disj =>
      change formulaBinary (formulaTableLookup table) .disj (n, tail) =
        formulaBinary (fun key => parseCoreTokens fuel key.1 key.2) .disj (n, tail)
      exact formulaBinary_agrees _ _ .disj n root tail
        (fun c hc => hlookup n c hsame hc)
        (fun c u r hd => parseCoreTokens_suffix fuel n c u r hd) htail
    | imp =>
      change formulaBinary (formulaTableLookup table) .imp (n, tail) =
        formulaBinary (fun key => parseCoreTokens fuel key.1 key.2) .imp (n, tail)
      exact formulaBinary_agrees _ _ .imp n root tail
        (fun c hc => hlookup n c hsame hc)
        (fun c u r hd => parseCoreTokens_suffix fuel n c u r hd) htail
    | iff =>
      change formulaBinary (formulaTableLookup table) .iff (n, tail) =
        formulaBinary (fun key => parseCoreTokens fuel key.1 key.2) .iff (n, tail)
      exact formulaBinary_agrees _ _ .iff n root tail
        (fun c hc => hlookup n c hsame hc)
        (fun c u r hd => parseCoreTokens_suffix fuel n c u r hd) htail
    | neg =>
      change (formulaTableLookup table (n, tail)).map (formulaUnaryTokens .neg) =
        (parseCoreTokens fuel n tail).map (formulaUnaryTokens .neg)
      rw [hlookup n tail hsame htail]
    | ex =>
      change (formulaTableLookup table ((n + 1), tail)).map (formulaUnaryTokens .ex) =
        (parseCoreTokens fuel (n + 1) tail).map (formulaUnaryTokens .ex)
      rw [hlookup (n + 1) tail hnext htail]
    | all =>
      change (formulaTableLookup table ((n + 1), tail)).map (formulaUnaryTokens .all) =
        (parseCoreTokens fuel (n + 1) tail).map (formulaUnaryTokens .all)
      rw [hlookup (n + 1) tail hnext htail]
    | eq | zero | var | indexStep | indexEnd | succ | add => rfl

theorem coreTable_correct (fuel bound : ℕ) (root : TermTokens)
    (n : ℕ) (code : TermTokens) (hn : n + fuel ≤ bound) (hcode : TokenSuffix code root) :
    formulaTableLookup (coreTable fuel bound root) (n, code) =
      parseCoreTokens fuel n code := by
  induction fuel generalizing n code with
  | zero => rfl
  | succ fuel ih =>
    change formulaTableLookup
      (coreTableUpdate (bound, root) (fuel, coreTable fuel bound root)) (n, code) = _
    have hmem : n ∈ List.range (bound + 1) := List.mem_range.mpr (by omega)
    simp only [formulaTableLookup, coreTableUpdate]
    rw [formulaScopeLookup_map _ _ n hmem]
    rw [termTableLookup_map _ _ code (tokenSuffixes_complete hcode)]
    apply coreParseStep_table_correct fuel bound n root code (coreTable fuel bound root)
    · intro m c hm hc
      exact ih m c hm hc
    · exact hn
    · exact hcode

def uniformCoreParser (p : ℕ × ℕ × TermTokens) : TermTokenResult :=
  formulaTableLookup (coreTable p.1 (p.2.1 + p.1) p.2.2) p.2

theorem uniformCoreParser_primrec : Primrec uniformCoreParser := by
  have hp : Primrec (fun p : ℕ × ℕ × TermTokens => (p.2.1 + p.1, p.2.2)) :=
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).pair
      (Primrec.snd.comp Primrec.snd)
  exact formulaTableLookup_primrec.comp
    (coreTable_primrec.comp hp Primrec.fst) Primrec.snd

theorem uniformCoreParser_correct (p : ℕ × ℕ × TermTokens) :
    uniformCoreParser p = parseCoreTokens p.1 p.2.1 p.2.2 := by
  exact coreTable_correct p.1 (p.2.1 + p.1) p.2.2 p.2.1 p.2.2
    (Nat.le_refl _) (tokenSuffix_refl p.2.2)

theorem parseCoreTokens_uniform_primrec :
    Primrec (fun p : ℕ × ℕ × TermTokens => parseCoreTokens p.1 p.2.1 p.2.2) :=
  uniformCoreParser_primrec.of_eq uniformCoreParser_correct

theorem parseCoreTokens_uniform_computable :
    Computable (fun p : ℕ × ℕ × TermTokens => parseCoreTokens p.1 p.2.1 p.2.2) :=
  parseCoreTokens_uniform_primrec.to_comp

theorem encodedParseCore_uniform_primrec :
    Primrec (fun p : ℕ × ℕ × TermTokens =>
      (CoreTranslation.parseCore p.1 p.2.1 p.2.2).map encodeCorePair) := by
  exact parseCoreTokens_uniform_primrec.of_eq
    (fun p => parseCoreTokens_correct p.1 p.2.1 p.2.2)

theorem parseCoreTokens_none_iff (fuel n : ℕ) (code : TermTokens) :
    parseCoreTokens fuel n code = none ↔ CoreTranslation.parseCore fuel n code = none := by
  rw [parseCoreTokens_correct]
  cases CoreTranslation.parseCore fuel n code <;> simp

def parseCoreFromInput (n : ℕ) (code : TermTokens) : TermTokenResult :=
  parseCoreTokens (code.length + 1) n code

theorem parseCoreFromInput_primrec : Primrec₂ parseCoreFromInput := by
  exact parseCoreTokens_uniform_primrec.comp
    ((Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)).pair Primrec.id)

theorem parseCoreFromInput_computable : Computable₂ parseCoreFromInput :=
  parseCoreFromInput_primrec.to_comp

theorem parseCoreFromInput_correct (n : ℕ) (code : TermTokens) :
    parseCoreFromInput n code =
      (CoreTranslation.parseCore (code.length + 1) n code).map encodeCorePair :=
  parseCoreTokens_correct (code.length + 1) n code

theorem parseCoreFromInput_encode {n : ℕ} (f : Formula n) (rest : TermTokens) :
    parseCoreFromInput n (CoreTranslation.encodeCore f ++ rest) =
      some (CoreTranslation.encodeCore f, rest) := by
  unfold parseCoreFromInput
  rw [parseCoreTokens_correct]
  have hf : CoreTranslation.coreSize f ≤ (CoreTranslation.encodeCore f ++ rest).length + 1 := by
    have h := CoreTranslation.coreSize_le_length f
    simp only [List.length_append]
    omega
  rw [CoreTranslation.parseCore_encode f _ rest hf]
  rfl

/-- Canonical validation of a complete core formula. -/
def coreCanonicalValid (n : ℕ) (code : TermTokens) : Bool :=
  if parseCoreFromInput n code = some (code, []) then true else false

def coreValid (n : ℕ) (code : TermTokens) : Bool :=
  match CoreTranslation.decodeCore n code with
  | none => false
  | some _ => true

theorem coreCanonicalValid_primrec : Primrec₂ coreCanonicalValid := by
  have htarget : Primrec (fun p : ℕ × TermTokens => some (p.2, ([] : TermTokens))) :=
    Primrec.option_some.comp (Primrec.snd.pair (Primrec.const ([] : TermTokens)))
  exact Primrec.ite (Primrec.eq.comp parseCoreFromInput_primrec htarget)
    (Primrec.const true) (Primrec.const false)

theorem coreCanonicalValid_eq_valid (n : ℕ) (code : TermTokens) :
    coreCanonicalValid n code = coreValid n code := by
  cases hp : CoreTranslation.parseCore (code.length + 1) n code with
  | none =>
    simp [coreCanonicalValid, parseCoreFromInput_correct, hp, coreValid, CoreTranslation.decodeCore]
  | some p =>
    rcases p with ⟨f, rest⟩
    cases rest with
    | nil =>
      by_cases he : CoreTranslation.encodeCore f = code <;>
        simp [coreCanonicalValid, parseCoreFromInput_correct, hp, encodeCorePair,
          coreValid, CoreTranslation.decodeCore, he]
    | cons t rest =>
      simp [coreCanonicalValid, parseCoreFromInput_correct, hp, encodeCorePair,
        coreValid, CoreTranslation.decodeCore]

def coreCanonicalDecodeTokens (n : ℕ) (code : TermTokens) : Option TermTokens :=
  if coreCanonicalValid n code = true then some code else none

theorem coreCanonicalDecodeTokens_primrec : Primrec₂ coreCanonicalDecodeTokens := by
  exact Primrec.ite (Primrec.eq.comp coreCanonicalValid_primrec (Primrec.const true))
    (Primrec.option_some.comp Primrec.snd) (Primrec.const none)

theorem coreCanonicalDecodeTokens_eq_decode (n : ℕ) (code : TermTokens) :
    coreCanonicalDecodeTokens n code =
      (CoreTranslation.decodeCore n code).map CoreTranslation.encodeCore := by
  cases hd : CoreTranslation.decodeCore n code with
  | none =>
    simp [coreCanonicalDecodeTokens, coreCanonicalValid_eq_valid, coreValid, hd]
  | some f =>
    have he := CoreTranslation.decodeCore_sound n code f hd
    simp [coreCanonicalDecodeTokens, coreCanonicalValid_eq_valid, coreValid, hd, he]

theorem encodedDecodeCore_primrec :
    Primrec (fun p : ℕ × TermTokens =>
      (CoreTranslation.decodeCore p.1 p.2).map CoreTranslation.encodeCore) :=
  Primrec.of_eq coreCanonicalDecodeTokens_primrec
    (fun p => coreCanonicalDecodeTokens_eq_decode p.1 p.2)

/-- The same numeric decoding operation, with token-valued output. -/
def coreDecodeTokenNumber (n number : ℕ) : Option TermTokens :=
  (unpack number).bind (coreCanonicalDecodeTokens n)

theorem coreDecodeTokenNumber_primrec : Primrec₂ coreDecodeTokenNumber := by
  have ho : Primrec (fun p : ℕ × ℕ => unpack p.2) := unpack_primrec.comp Primrec.snd
  have hg : Primrec₂ (fun (p : ℕ × ℕ) code => coreCanonicalDecodeTokens p.1 code) :=
    coreCanonicalDecodeTokens_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind ho hg

/-- Compare both round-trip computations before introducing Primcodable core. -/
theorem core_roundtrip_encoding (n number : ℕ) :
    Encodable.encode (Encodable.decode number : Option (Formula n)) =
      Encodable.encode (coreDecodeTokenNumber n number) := by
  change Encodable.encode ((unpack number).bind (CoreTranslation.decodeCore n)) =
    Encodable.encode ((unpack number).bind (coreCanonicalDecodeTokens n))
  cases hu : unpack number with
  | none => rfl
  | some code =>
    change Encodable.encode (CoreTranslation.decodeCore n code) =
      Encodable.encode (coreCanonicalDecodeTokens n code)
    rw [coreCanonicalDecodeTokens_eq_decode]
    cases CoreTranslation.decodeCore n code <;> rfl

/-- The required numeric round-trip is primitive recursive without using a
Primcodable instance for core. Its output is encoded optional token data. -/
theorem core_roundtrip_nat_primrec (n : ℕ) :
    Nat.Primrec (fun number =>
      Encodable.encode (Encodable.decode number : Option (Formula n))) := by
  have ht : Primrec (fun number : ℕ => Encodable.encode (coreDecodeTokenNumber n number)) :=
    Primrec.encode.comp (coreDecodeTokenNumber_primrec.comp (Primrec.const n) Primrec.id)
  apply Primrec.nat_iff.mp
  exact ht.of_eq (fun number => (core_roundtrip_encoding n number).symm)

/-- This extends the exact same encoding; its substantive obligation is proved above. -/
instance corePrimcodable (n : ℕ) : Primcodable (Formula n) where
  toEncodable := CoreTranslation.coreEncodable n
  prim := core_roundtrip_nat_primrec n

theorem core_encode_eq_existing {n : ℕ} (f : Formula n) :
    Encodable.encode f = pack (CoreTranslation.encodeCore f) := rfl

theorem core_decode_eq_existing (n number : ℕ) :
    (Encodable.decode number : Option (Formula n)) =
      (unpack number).bind (CoreTranslation.decodeCore n) := rfl

theorem core_numeric_encode_primrec (n : ℕ) :
    Primrec (fun f : Formula n => pack (CoreTranslation.encodeCore f)) :=
  Primrec.encode

theorem core_numeric_decode_primrec (n : ℕ) :
    Primrec (fun number : ℕ => (unpack number).bind (CoreTranslation.decodeCore n)) :=
  Primrec.decode

theorem core_token_encode_primrec (n : ℕ) :
    Primrec (CoreTranslation.encodeCore (n := n)) := by
  exact Primrec.encode_iff.mp (core_numeric_encode_primrec n)

/-- The original decoder now has a computability theorem with actual core output. -/
theorem core_token_decode_primrec (n : ℕ) : Primrec (CoreTranslation.decodeCore n) := by
  have h := (core_numeric_decode_primrec n).comp pack_primrec
  exact Primrec.of_eq h (fun code : TermTokens => by
    rw [unpack_pack]
    rfl)

theorem core_token_encode_computable (n : ℕ) :
    Computable (CoreTranslation.encodeCore (n := n)) := (core_token_encode_primrec n).to_comp

theorem core_token_decode_computable (n : ℕ) : Computable (CoreTranslation.decodeCore n) :=
  (core_token_decode_primrec n).to_comp

theorem core_numeric_roundtrip {n : ℕ} (f : Formula n) :
    (Encodable.decode (pack (CoreTranslation.encodeCore f)) : Option (Formula n)) =
      some f := by
  exact Encodable.encodek f

/-- The exact original-to-core translation, now with typed Formula output. -/
theorem toCore_primrec (n : ℕ) : Primrec (Original.toCore (n := n)) := by
  exact Primrec.encode_iff.mp (CoreTranslation.numeric_toCore_primrec n)

theorem toCore_computable (n : ℕ) : Computable (Original.toCore (n := n)) :=
  (toCore_primrec n).to_comp

/-- A concrete edge-case proof: zero modulus is not a core congruence atom. -/
theorem core_zero_modulus_rejected :
    CoreTranslation.decodeCore 0 [.indexStep, .var, .indexEnd, .zero, .zero] = none := rfl

theorem core_truth_accepted :
    CoreTranslation.decodeCore 0 [.indexStep, .zero] = some Formula.top := rfl

end YuTong.Presburger.ComputabilityFoundation
