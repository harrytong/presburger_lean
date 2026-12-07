module

public import UniformElimination

/-!
Uniform recursion over the full core formula language. The transducer produces
the exact encoding of paperQuantifierFree, including scope-changing binders.
A finite table over scopes and input suffixes proves uniform primitive
recursiveness; it does not bound the sizes of intermediate QF outputs.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

namespace YuTong.Presburger.ComputabilityFoundation
namespace FormulaRecursion

/-- These aliases name already justified representations and keep instance
search from repeatedly expanding their nested list/product structure. -/
instance keyPrimcodable : Primcodable FormulaKey := inferInstance
instance pairPrimcodable : Primcodable TermTokenPair := inferInstance
instance resultPrimcodable : Primcodable TermTokenResult := inferInstance
instance rowPrimcodable : Primcodable TermTable := inferInstance
instance tablePrimcodable : Primcodable FormulaTable := inferInstance

def combine (tag : Encoding.Token) (p q : TermTokens) : TermTokens :=
  if tag = .conj then UniformElimination.qConj p q
  else if tag = .disj then UniformElimination.qDisj p q
  else if tag = .imp then UniformElimination.qDisj (UniformElimination.qNeg p) q
  else UniformElimination.qDisj (UniformElimination.qConj p q) (UniformElimination.qConj (UniformElimination.qNeg p) (UniformElimination.qNeg q))

theorem combine_primrec (tag : Encoding.Token) : Primrec₂ (combine tag) := by
  have hi : Primrec₂ (fun p q : TermTokens => UniformElimination.qDisj (UniformElimination.qNeg p) q) :=
    UniformElimination.qDisj_primrec.comp (UniformElimination.qNeg_primrec.comp Primrec.fst) Primrec.snd
  have he : Primrec₂ (fun p q : TermTokens =>
      UniformElimination.qDisj (UniformElimination.qConj p q) (UniformElimination.qConj (UniformElimination.qNeg p) (UniformElimination.qNeg q))) :=
    UniformElimination.qDisj_primrec.comp UniformElimination.qConj_primrec
      (UniformElimination.qConj_primrec.comp (UniformElimination.qNeg_primrec.comp Primrec.fst) (UniformElimination.qNeg_primrec.comp Primrec.snd))
  cases tag with
  | conj => exact UniformElimination.qConj_primrec
  | disj => exact UniformElimination.qDisj_primrec
  | imp => exact hi
  | zero | succ | var | add | eq | neg | iff | ex | all | indexStep | indexEnd => exact he

def binaryPair (tag : Encoding.Token) (p : TermTokenPair × TermTokenPair) : TermTokenPair :=
  (combine tag p.1.1 p.2.1, p.2.2)

theorem binaryPair_primrec (tag : Encoding.Token) : Primrec (binaryPair tag) :=
  ((combine_primrec tag).comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.snd.comp Primrec.snd)

def binary (rec : FormulaKey → TermTokenResult) (tag : Encoding.Token)
    (key : FormulaKey) : TermTokenResult :=
  (rec key).bind (fun p =>
    (rec (key.1, p.2)).map (fun q => binaryPair tag (p, q)))

theorem binary_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → FormulaKey → TermTokenResult) (tag : Encoding.Token)
    (hr : Primrec₂ rec) : Primrec₂ (fun a key => binary (rec a) tag key) := by
  have hg : Primrec₂ (fun (a : α × FormulaKey) (p : TermTokenPair) =>
      (rec a.1 (a.2.1, p.2)).map (fun q => binaryPair tag (p, q))) := by
    exact Primrec.option_map
      (hr.comp (Primrec.fst.comp Primrec.fst)
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          (Primrec.snd.comp Primrec.snd)))
      ((binaryPair_primrec tag).comp
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  exact Primrec.option_bind hr hg

/-- Universal quantification is exactly not-exists-not, as in toQF. -/
def quantify (universal : Bool) (n : ℕ) (p : TermTokenPair) : TermTokenResult :=
  (UniformElimination.eliminateCode n (if universal then UniformElimination.qNeg p.1 else p.1)).map
    (fun code => (if universal then UniformElimination.qNeg code else code, p.2))

theorem quantify_primrec (universal : Bool) : Primrec₂ (quantify universal) := by
  cases universal with
  | false =>
    exact Primrec.option_map
      (UniformElimination.eliminateCode_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  | true =>
    exact Primrec.option_map
      (UniformElimination.eliminateCode_primrec.comp Primrec.fst
        (UniformElimination.qNeg_primrec.comp (Primrec.fst.comp Primrec.snd)))
      ((UniformElimination.qNeg_primrec.comp Primrec.snd).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))

theorem quantify_exists_encode {n : ℕ} (q : QF (n + 1)) (rest : TermTokens) :
    quantify false n (UniformElimination.encodeQF q, rest) = some (UniformElimination.encodeQF (Paper.eliminate q), rest) := by
  change (UniformElimination.eliminateCode n (UniformElimination.encodeQF q)).map (fun code => (code, rest)) = _
  exact congrArg (fun result : Option TermTokens => result.map (fun code => (code, rest)))
    (UniformElimination.eliminateCode_encode q)

theorem quantify_all_encode {n : ℕ} (q : QF (n + 1)) (rest : TermTokens) :
    quantify true n (UniformElimination.encodeQF q, rest) = some (UniformElimination.encodeQF (.neg (Paper.eliminate (.neg q))), rest) := by
  change (UniformElimination.eliminateCode n (UniformElimination.encodeQF (.neg q))).map (fun code => (UniformElimination.qNeg code, rest)) = _
  exact congrArg (fun result : Option TermTokens => result.map (fun code => (UniformElimination.qNeg code, rest)))
    (UniformElimination.eliminateCode_encode (.neg q))

def quantified (rec : FormulaKey → TermTokenResult) (universal : Bool)
    (key : FormulaKey) : TermTokenResult :=
  (rec (key.1 + 1, key.2)).bind (quantify universal key.1)

theorem quantified_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → FormulaKey → TermTokenResult) (universal : Bool)
    (hr : Primrec₂ rec) : Primrec₂ (fun a key => quantified (rec a) universal key) := by
  have hk : Primrec (fun p : α × FormulaKey => (p.2.1 + 1, p.2.2)) :=
    (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)
  exact Primrec.option_bind (hr.comp Primrec.fst hk)
    ((quantify_primrec universal).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)

def headStep (rec : FormulaKey → TermTokenResult) (n : ℕ)
    (p : Encoding.Token × TermTokens) : TermTokenResult :=
  if p.1 = .eq then parseCoreFromInput n (p.1 :: p.2)
  else if p.1 = .indexStep then parseCoreFromInput n (p.1 :: p.2)
  else if p.1 = .neg then formulaUnary rec .neg (n, p.2)
  else if p.1 = .conj then binary rec .conj (n, p.2)
  else if p.1 = .disj then binary rec .disj (n, p.2)
  else if p.1 = .imp then binary rec .imp (n, p.2)
  else if p.1 = .iff then binary rec .iff (n, p.2)
  else if p.1 = .ex then quantified rec false (n, p.2)
  else if p.1 = .all then quantified rec true (n, p.2)
  else none

def step (rec : FormulaKey → TermTokenResult) (key : FormulaKey) : TermTokenResult :=
  List.casesOn key.2 none (fun tag tail => headStep rec key.1 (tag, tail))

def approx : ℕ → ℕ → TermTokens → TermTokenResult
  | 0, _, _ => none
  | fuel + 1, n, code => step (fun key => approx fuel key.1 key.2) (n, code)

theorem headStep_parameterized_primrec {α : Type} [Primcodable α]
    (scope : α → ℕ) (rec : α → FormulaKey → TermTokenResult)
    (hn : Primrec scope) (hr : Primrec₂ rec) :
    Primrec₂ (fun a p => headStep (rec a) (scope a) p) := by
  have ht : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hk : Primrec (fun p : α × (Encoding.Token × TermTokens) => (scope p.1, p.2.2)) :=
    (hn.comp Primrec.fst).pair hc
  have hleaf := parseCoreFromInput_primrec.comp (hn.comp Primrec.fst) (Primrec.list_cons.comp ht hc)
  have hneg := (formulaUnary_parameterized_primrec rec Encoding.Token.neg hr).comp Primrec.fst hk
  have hconj := (binary_parameterized_primrec rec Encoding.Token.conj hr).comp Primrec.fst hk
  have hdisj := (binary_parameterized_primrec rec Encoding.Token.disj hr).comp Primrec.fst hk
  have himp := (binary_parameterized_primrec rec Encoding.Token.imp hr).comp Primrec.fst hk
  have hiff := (binary_parameterized_primrec rec Encoding.Token.iff hr).comp Primrec.fst hk
  have hex := (quantified_parameterized_primrec rec false hr).comp Primrec.fst hk
  have hall := (quantified_parameterized_primrec rec true hr).comp Primrec.fst hk
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.eq)) hleaf
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.indexStep)) hleaf
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.neg)) hneg
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.conj)) hconj
          (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.disj)) hdisj
            (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.imp)) himp
              (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.iff)) hiff
                (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.ex)) hex
                  (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.all)) hall
                    (Primrec.const none)))))))))

theorem step_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → FormulaKey → TermTokenResult) (hr : Primrec₂ rec) :
    Primrec₂ (fun a key => step (rec a) key) := by
  have hn : Primrec (fun a : α × FormulaKey => a.2.1) := Primrec.fst.comp Primrec.snd
  have hr' : Primrec₂ (fun (a : α × FormulaKey) key => rec a.1 key) :=
    hr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hs := headStep_parameterized_primrec
    (fun a : α × FormulaKey => a.2.1) (fun a key => rec a.1 key) hn hr'
  exact Primrec.list_casesOn (Primrec.snd.comp Primrec.snd)
    (Primrec.const (none : TermTokenResult)) hs

def expected {n : ℕ} (f : Formula n) : TermTokens := UniformElimination.encodeQF (paperQuantifierFree f)

theorem coreSize_positive {n : ℕ} (f : Formula n) : 0 < CoreTranslation.coreSize f := by
  cases f with
  | atom a => cases a <;> simp only [CoreTranslation.coreSize, CoreTranslation.atomSize] <;> omega
  | top | bot => exact Nat.zero_lt_one
  | neg p | ex p | all p => simp only [CoreTranslation.coreSize]; omega
  | conj p q | disj p q | imp p q | iff p q => simp only [CoreTranslation.coreSize]; omega

theorem step_atom {n : ℕ} (rec : FormulaKey → TermTokenResult) (a : Atom n) (rest : TermTokens) :
    step rec (n, CoreTranslation.encodeCore (.atom a) ++ rest) = some (expected (.atom a), rest) := by
  cases a with
  | eq s t =>
    change parseCoreFromInput n (CoreTranslation.encodeCore (.atom (.eq s t)) ++ rest) = _
    exact parseCoreFromInput_encode (.atom (.eq s t)) rest
  | lt s t =>
    change parseCoreFromInput n (CoreTranslation.encodeCore (.atom (.lt s t)) ++ rest) = _
    exact parseCoreFromInput_encode (.atom (.lt s t)) rest
  | cong k hk s t =>
    change parseCoreFromInput n (CoreTranslation.encodeCore (.atom (.cong k hk s t)) ++ rest) = _
    exact parseCoreFromInput_encode (.atom (.cong k hk s t)) rest

/-- This theorem covers every formula constructor, not just QF input. -/
theorem approx_encode (fuel n : ℕ) (f : Formula n) (rest : TermTokens)
    (hf : CoreTranslation.coreSize f ≤ fuel) :
    approx fuel n (CoreTranslation.encodeCore f ++ rest) = some (expected f, rest) := by
  induction fuel generalizing n f rest with
  | zero => have hp := coreSize_positive f; omega
  | succ fuel ih =>
    cases f with
    | atom a => exact step_atom _ a rest
    | top =>
      change parseCoreFromInput n (CoreTranslation.encodeCore (Formula.top : Formula n) ++ rest) = _
      exact parseCoreFromInput_encode (.top : Formula n) rest
    | bot =>
      change parseCoreFromInput n (CoreTranslation.encodeCore (Formula.bot : Formula n) ++ rest) = _
      exact parseCoreFromInput_encode (.bot : Formula n) rest
    | neg p =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by
        simp only [CoreTranslation.coreSize] at hf
        omega
      change (approx fuel n (CoreTranslation.encodeCore p ++ rest)).map (formulaUnaryTokens .neg) = _
      exact congrArg (fun result : TermTokenResult => result.map (formulaUnaryTokens .neg))
        (ih n p rest hp)
    | conj p q =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by
        simp only [CoreTranslation.coreSize] at hf
        omega
      have hq : CoreTranslation.coreSize q ≤ fuel := by
        simp only [CoreTranslation.coreSize] at hf
        omega
      change binary (fun key => approx fuel key.1 key.2) .conj
        (n, (CoreTranslation.encodeCore p ++ CoreTranslation.encodeCore q) ++ rest) = _
      rw [List.append_assoc]
      change (approx fuel n (CoreTranslation.encodeCore p ++ (CoreTranslation.encodeCore q ++ rest))).bind
        (fun v => (approx fuel n v.2).map (fun w => binaryPair .conj (v, w))) = _
      rw [ih n p (CoreTranslation.encodeCore q ++ rest) hp]
      change (approx fuel n (CoreTranslation.encodeCore q ++ rest)).map
        (fun v => binaryPair .conj ((expected p, CoreTranslation.encodeCore q ++ rest), v)) = _
      exact congrArg (fun result : TermTokenResult => result.map
        (fun v => binaryPair .conj ((expected p, CoreTranslation.encodeCore q ++ rest), v)))
        (ih n q rest hq)
    | disj p q =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by
        simp only [CoreTranslation.coreSize] at hf
        omega
      have hq : CoreTranslation.coreSize q ≤ fuel := by
        simp only [CoreTranslation.coreSize] at hf
        omega
      change binary (fun key => approx fuel key.1 key.2) .disj
        (n, (CoreTranslation.encodeCore p ++ CoreTranslation.encodeCore q) ++ rest) = _
      rw [List.append_assoc]
      change (approx fuel n (CoreTranslation.encodeCore p ++ (CoreTranslation.encodeCore q ++ rest))).bind
        (fun v => (approx fuel n v.2).map (fun w => binaryPair .disj (v, w))) = _
      rw [ih n p (CoreTranslation.encodeCore q ++ rest) hp]
      change (approx fuel n (CoreTranslation.encodeCore q ++ rest)).map
        (fun v => binaryPair .disj ((expected p, CoreTranslation.encodeCore q ++ rest), v)) = _
      exact congrArg (fun result : TermTokenResult => result.map
        (fun v => binaryPair .disj ((expected p, CoreTranslation.encodeCore q ++ rest), v)))
        (ih n q rest hq)
    | imp p q =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by
        simp only [CoreTranslation.coreSize] at hf
        omega
      have hq : CoreTranslation.coreSize q ≤ fuel := by
        simp only [CoreTranslation.coreSize] at hf
        omega
      change binary (fun key => approx fuel key.1 key.2) .imp
        (n, (CoreTranslation.encodeCore p ++ CoreTranslation.encodeCore q) ++ rest) = _
      rw [List.append_assoc]
      change (approx fuel n (CoreTranslation.encodeCore p ++ (CoreTranslation.encodeCore q ++ rest))).bind
        (fun v => (approx fuel n v.2).map (fun w => binaryPair .imp (v, w))) = _
      rw [ih n p (CoreTranslation.encodeCore q ++ rest) hp]
      change (approx fuel n (CoreTranslation.encodeCore q ++ rest)).map
        (fun v => binaryPair .imp ((expected p, CoreTranslation.encodeCore q ++ rest), v)) = _
      exact congrArg (fun result : TermTokenResult => result.map
        (fun v => binaryPair .imp ((expected p, CoreTranslation.encodeCore q ++ rest), v)))
        (ih n q rest hq)
    | iff p q =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by
        simp only [CoreTranslation.coreSize] at hf
        omega
      have hq : CoreTranslation.coreSize q ≤ fuel := by
        simp only [CoreTranslation.coreSize] at hf
        omega
      change binary (fun key => approx fuel key.1 key.2) .iff
        (n, (CoreTranslation.encodeCore p ++ CoreTranslation.encodeCore q) ++ rest) = _
      rw [List.append_assoc]
      change (approx fuel n (CoreTranslation.encodeCore p ++ (CoreTranslation.encodeCore q ++ rest))).bind
        (fun v => (approx fuel n v.2).map (fun w => binaryPair .iff (v, w))) = _
      rw [ih n p (CoreTranslation.encodeCore q ++ rest) hp]
      change (approx fuel n (CoreTranslation.encodeCore q ++ rest)).map
        (fun v => binaryPair .iff ((expected p, CoreTranslation.encodeCore q ++ rest), v)) = _
      exact congrArg (fun result : TermTokenResult => result.map
        (fun v => binaryPair .iff ((expected p, CoreTranslation.encodeCore q ++ rest), v)))
        (ih n q rest hq)
    | ex p =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by
        simp only [CoreTranslation.coreSize] at hf
        omega
      change (approx fuel (n + 1) (CoreTranslation.encodeCore p ++ rest)).bind (quantify false n) = _
      rw [ih (n + 1) p rest hp]
      exact quantify_exists_encode (paperQuantifierFree p) rest
    | all p =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by
        simp only [CoreTranslation.coreSize] at hf
        omega
      change (approx fuel (n + 1) (CoreTranslation.encodeCore p ++ rest)).bind (quantify true n) = _
      rw [ih (n + 1) p rest hp]
      exact quantify_all_encode (paperQuantifierFree p) rest

theorem quantify_suffix (universal : Bool) (n : ℕ) (p : TermTokenPair) (encoded rest : TermTokens)
    (h : quantify universal n p = some (encoded, rest)) : rest = p.2 := by
  unfold quantify at h
  cases hd : UniformElimination.eliminateCode n (if universal then UniformElimination.qNeg p.1 else p.1) with
  | none => simp [hd] at h
  | some code =>
    have hp : (if universal then UniformElimination.qNeg code else code, p.2) = (encoded, rest) := by
      have hm : (some (if universal then UniformElimination.qNeg code else code, p.2) : TermTokenResult) =
          some (encoded, rest) := by
        simpa only [hd, Option.map_some] using h
      exact Option.some.inj hm
    exact (congrArg Prod.snd hp).symm

theorem quantified_suffix (rec : FormulaKey → TermTokenResult) (universal : Bool)
    (key : FormulaKey) (encoded rest : TermTokens)
    (hr : ∀ key u tail, rec key = some (u, tail) → TokenSuffix tail key.2)
    (h : quantified rec universal key = some (encoded, rest)) : TokenSuffix rest key.2 := by
  cases hd : rec (key.1 + 1, key.2) with
  | none => simp [quantified, hd] at h
  | some p =>
    have hq : quantify universal key.1 p = some (encoded, rest) := by
      simpa only [quantified, hd, Option.bind_some] using h
    rw [quantify_suffix universal key.1 p encoded rest hq]
    exact hr (key.1 + 1, key.2) p.1 p.2 hd

theorem binary_suffix (rec : FormulaKey → TermTokenResult) (tag : Encoding.Token)
    (key : FormulaKey) (encoded rest : TermTokens)
    (hr : ∀ key u tail, rec key = some (u, tail) → TokenSuffix tail key.2)
    (h : binary rec tag key = some (encoded, rest)) : TokenSuffix rest key.2 := by
  cases hs : rec key with
  | none => simp [binary, hs] at h
  | some p =>
    rcases p with ⟨u, middle⟩
    cases ht : rec (key.1, middle) with
    | none => simp [binary, hs, ht] at h
    | some q =>
      rcases q with ⟨v, tail⟩
      have hp : (combine tag u v, tail) = (encoded, rest) := by
        simpa [binary, binaryPair, hs, ht] using h
      have he : tail = rest := congrArg Prod.snd hp
      subst rest
      exact tokenSuffix_trans (hr (key.1, middle) v tail ht) (hr key u middle hs)

theorem step_suffix (rec : FormulaKey → TermTokenResult)
    (key : FormulaKey) (encoded rest : TermTokens)
    (hr : ∀ key u tail, rec key = some (u, tail) → TokenSuffix tail key.2)
    (h : step rec key = some (encoded, rest)) : TokenSuffix rest key.2 := by
  rcases key with ⟨n, code⟩
  cases code with
  | nil => simp [step] at h
  | cons tag tail =>
    cases tag with
    | eq =>
      exact parseCoreTokens_suffix ((Encoding.Token.eq :: tail).length + 1) n
        (.eq :: tail) encoded rest h
    | indexStep =>
      exact parseCoreTokens_suffix ((Encoding.Token.indexStep :: tail).length + 1) n
        (.indexStep :: tail) encoded rest h
    | neg =>
      exact tokenSuffix_cons (formulaUnary_suffix rec .neg (n, tail) encoded rest hr h) .neg
    | conj =>
      exact tokenSuffix_cons (binary_suffix rec .conj (n, tail) encoded rest hr h) .conj
    | disj =>
      exact tokenSuffix_cons (binary_suffix rec .disj (n, tail) encoded rest hr h) .disj
    | imp =>
      exact tokenSuffix_cons (binary_suffix rec .imp (n, tail) encoded rest hr h) .imp
    | iff =>
      exact tokenSuffix_cons (binary_suffix rec .iff (n, tail) encoded rest hr h) .iff
    | ex =>
      exact tokenSuffix_cons (quantified_suffix rec false (n, tail) encoded rest hr h) .ex
    | all =>
      exact tokenSuffix_cons (quantified_suffix rec true (n, tail) encoded rest hr h) .all
    | zero | var | indexEnd | succ | add => simp [step, headStep] at h

theorem approx_suffix (fuel n : ℕ) (code encoded rest : TermTokens)
    (h : approx fuel n code = some (encoded, rest)) : TokenSuffix rest code := by
  induction fuel generalizing n code encoded rest with
  | zero => simp [approx] at h
  | succ fuel ih =>
    exact step_suffix (fun key => approx fuel key.1 key.2) (n, code) encoded rest
      (fun key u tail hd => ih key.1 key.2 u tail hd) h

theorem binary_agrees (f g : FormulaKey → TermTokenResult) (tag : Encoding.Token)
    (n : ℕ) (root code : TermTokens)
    (hlookup : ∀ c, TokenSuffix c root → f (n, c) = g (n, c))
    (hresult : ∀ c u r, g (n, c) = some (u, r) → TokenSuffix r c)
    (hcode : TokenSuffix code root) : binary f tag (n, code) = binary g tag (n, code) := by
  unfold binary
  rw [hlookup code hcode]
  cases hd : g (n, code) with
  | none => rfl
  | some p =>
    have hrest : TokenSuffix p.2 root := tokenSuffix_trans (hresult code p.1 p.2 hd) hcode
    change (f (n, p.2)).map (fun q => binaryPair tag (p, q)) =
      (g (n, p.2)).map (fun q => binaryPair tag (p, q))
    rw [hlookup p.2 hrest]

/-- The finite domain of recursive requests is scope × original-input suffix.
Eliminated outputs are stored as values, never truncated to this domain. -/
def tableUpdate (p : ℕ × TermTokens) (table : FormulaTable) : FormulaTable :=
  (List.range (p.1 + 1)).map (fun n =>
    (n, (tokenSuffixes p.2).map (fun code => (code, step (formulaTableLookup table) (n, code)))))

theorem tableUpdate_primrec : Primrec₂ tableUpdate := by
  have hr : Primrec₂ (fun (a : (ℕ × TermTokens) × FormulaTable) key => formulaTableLookup a.2 key) :=
    formulaTableLookup_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hs := step_parameterized_primrec
    (fun (a : (ℕ × TermTokens) × FormulaTable) key => formulaTableLookup a.2 key) hr
  have hrow : Primrec₂ (fun (a : (ℕ × TermTokens) × FormulaTable) (n : ℕ) =>
      (tokenSuffixes a.1.2).map (fun code => (code, step (formulaTableLookup a.2) (n, code)))) := by
    exact Primrec.list_map
      (tokenSuffixes_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.pair (hs.comp (Primrec.fst.comp Primrec.fst)
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
  exact Primrec.list_map
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.snd.pair hrow)

def table (fuel bound : ℕ) (root : TermTokens) : FormulaTable :=
  Nat.rec (motive := fun _ => FormulaTable) []
    (fun _ acc => tableUpdate (bound, root) acc) fuel

theorem table_primrec : Primrec₂ (fun (p : ℕ × TermTokens) fuel => table fuel p.1 p.2) := by
  have hs : Primrec₂ (fun (p : ℕ × TermTokens) (r : ℕ × FormulaTable) => tableUpdate p r.2) :=
    tableUpdate_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec (Primrec.const ([] : FormulaTable)) hs

theorem step_table_correct (fuel bound n : ℕ) (root code : TermTokens) (table : FormulaTable)
    (hlookup : ∀ m c, m + fuel ≤ bound → TokenSuffix c root →
      formulaTableLookup table (m, c) = approx fuel m c)
    (hn : n + (fuel + 1) ≤ bound) (hcode : TokenSuffix code root) :
    step (formulaTableLookup table) (n, code) = approx (fuel + 1) n code := by
  change step (formulaTableLookup table) (n, code) = step (fun key => approx fuel key.1 key.2) (n, code)
  cases code with
  | nil => rfl
  | cons tag tail =>
    have htail : TokenSuffix tail root := tokenSuffix_trans (tokenSuffix_tail tag tail) hcode
    have hsame : n + fuel ≤ bound := by omega
    have hnext : (n + 1) + fuel ≤ bound := by omega
    cases tag with
    | neg =>
      change (formulaTableLookup table (n, tail)).map (formulaUnaryTokens .neg) =
        (approx fuel n tail).map (formulaUnaryTokens .neg)
      rw [hlookup n tail hsame htail]
    | conj =>
      change binary (formulaTableLookup table) .conj (n, tail) =
        binary (fun key => approx fuel key.1 key.2) .conj (n, tail)
      exact binary_agrees _ _ .conj n root tail
        (fun c hc => hlookup n c hsame hc)
        (fun c u r hd => approx_suffix fuel n c u r hd) htail
    | disj =>
      change binary (formulaTableLookup table) .disj (n, tail) =
        binary (fun key => approx fuel key.1 key.2) .disj (n, tail)
      exact binary_agrees _ _ .disj n root tail
        (fun c hc => hlookup n c hsame hc)
        (fun c u r hd => approx_suffix fuel n c u r hd) htail
    | imp =>
      change binary (formulaTableLookup table) .imp (n, tail) =
        binary (fun key => approx fuel key.1 key.2) .imp (n, tail)
      exact binary_agrees _ _ .imp n root tail
        (fun c hc => hlookup n c hsame hc)
        (fun c u r hd => approx_suffix fuel n c u r hd) htail
    | iff =>
      change binary (formulaTableLookup table) .iff (n, tail) =
        binary (fun key => approx fuel key.1 key.2) .iff (n, tail)
      exact binary_agrees _ _ .iff n root tail
        (fun c hc => hlookup n c hsame hc)
        (fun c u r hd => approx_suffix fuel n c u r hd) htail
    | ex =>
      change (formulaTableLookup table (n + 1, tail)).bind (quantify false n) =
        (approx fuel (n + 1) tail).bind (quantify false n)
      rw [hlookup (n + 1) tail hnext htail]
    | all =>
      change (formulaTableLookup table (n + 1, tail)).bind (quantify true n) =
        (approx fuel (n + 1) tail).bind (quantify true n)
      rw [hlookup (n + 1) tail hnext htail]
    | eq | indexStep | zero | var | indexEnd | succ | add => rfl

theorem table_correct (fuel bound : ℕ) (root : TermTokens)
    (n : ℕ) (code : TermTokens) (hn : n + fuel ≤ bound) (hcode : TokenSuffix code root) :
    formulaTableLookup (table fuel bound root) (n, code) = approx fuel n code := by
  induction fuel generalizing n code with
  | zero => rfl
  | succ fuel ih =>
    change formulaTableLookup (tableUpdate (bound, root) (table fuel bound root)) (n, code) = _
    have hmem : n ∈ List.range (bound + 1) := List.mem_range.mpr (by omega)
    simp only [formulaTableLookup, tableUpdate]
    rw [formulaScopeLookup_map _ _ n hmem]
    rw [termTableLookup_map _ _ code (tokenSuffixes_complete hcode)]
    apply step_table_correct fuel bound n root code (table fuel bound root)
    · intro m c hm hc
      exact ih m c hm hc
    · exact hn
    · exact hcode

def uniformApprox (p : ℕ × ℕ × TermTokens) : TermTokenResult :=
  formulaTableLookup (table p.1 (p.2.1 + p.1) p.2.2) p.2

theorem uniformApprox_primrec : Primrec uniformApprox := by
  have hp : Primrec (fun p : ℕ × ℕ × TermTokens => (p.2.1 + p.1, p.2.2)) :=
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).pair (Primrec.snd.comp Primrec.snd)
  exact formulaTableLookup_primrec.comp (table_primrec.comp hp Primrec.fst) Primrec.snd

theorem uniformApprox_correct (p : ℕ × ℕ × TermTokens) :
    uniformApprox p = approx p.1 p.2.1 p.2.2 :=
  table_correct p.1 (p.2.1 + p.1) p.2.2 p.2.1 p.2.2 (Nat.le_refl _) (tokenSuffix_refl p.2.2)

theorem approx_uniform_primrec :
    Primrec (fun p : ℕ × ℕ × TermTokens => approx p.1 p.2.1 p.2.2) :=
  Primrec.of_eq uniformApprox_primrec uniformApprox_correct

/-- Complete inputs are first canonically checked. Fuel bounds source-tree
recursion only; it is not a time, space, or output-size bound. -/
def toQFCode (n : ℕ) (code : TermTokens) : Option TermTokens :=
  if coreCanonicalValid n code = true then
    (approx (code.length + 1) n code).map Prod.fst
  else none

theorem toQFCode_primrec : Primrec₂ toQFCode := by
  have ha : Primrec (fun p : ℕ × TermTokens => approx (p.2.length + 1) p.1 p.2) :=
    approx_uniform_primrec.comp ((Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)).pair Primrec.id)
  have hm : Primrec (fun p : ℕ × TermTokens => (approx (p.2.length + 1) p.1 p.2).map Prod.fst) :=
    (Primrec.option_map₁ (Primrec.fst : Primrec (fun p : TermTokenPair => p.1))).comp ha
  exact Primrec.ite (Primrec.eq.comp coreCanonicalValid_primrec (Primrec.const true)) hm (Primrec.const none)

theorem toQFCode_encode {n : ℕ} (f : Formula n) :
    toQFCode n (CoreTranslation.encodeCore f) = some (expected f) := by
  have hf : CoreTranslation.coreSize f ≤ (CoreTranslation.encodeCore f).length + 1 :=
    Nat.le_trans (CoreTranslation.coreSize_le_length f) (Nat.le_succ _)
  have he := approx_encode ((CoreTranslation.encodeCore f).length + 1) n f [] hf
  simp only [List.append_nil] at he
  simp [toQFCode, coreCanonicalValid_encode, he]

theorem toQFCode_correct (n : ℕ) (code : TermTokens) :
    toQFCode n code = (CoreTranslation.decodeCore n code).map expected := by
  cases hd : CoreTranslation.decodeCore n code with
  | none => simp [toQFCode, coreCanonicalValid_isSome, hd]
  | some f =>
    have he := CoreTranslation.decodeCore_sound n code f hd
    rw [← he]
    simpa only [CoreTranslation.decodeCore_encode, Option.map_some] using toQFCode_encode f

/-- Uniformity includes the varying scope; no family of fixed-scope
computability hypotheses is substituted for this theorem. -/
theorem encodedToQF_uniform_primrec :
    Primrec (fun p : ℕ × TermTokens =>
      (CoreTranslation.decodeCore p.1 p.2).map (fun f => UniformElimination.encodeQF (paperQuantifierFree f))) :=
  Primrec.of_eq toQFCode_primrec (fun p => toQFCode_correct p.1 p.2)

theorem toQFCode_computable : Computable₂ toQFCode := toQFCode_primrec.to_comp

theorem toQFCode_sound (n : ℕ) (code out : TermTokens) (h : toQFCode n code = some out) :
    ∃ f : Formula n, CoreTranslation.decodeCore n code = some f ∧ out = expected f := by
  rw [toQFCode_correct] at h
  cases hd : CoreTranslation.decodeCore n code with
  | none => simp [hd] at h
  | some f =>
    have he : expected f = out := by simpa [hd] using h
    exact ⟨f, rfl, he.symm⟩

theorem toQFCode_valid (n : ℕ) (code out : TermTokens) (h : toQFCode n code = some out) :
    scopeQFValid n out = true := by
  obtain ⟨f, _, ho⟩ := toQFCode_sound n code out h
  rw [ho]
  exact scopeQFValid_encode (paperQuantifierFree f)

theorem toQFCode_decodes {n : ℕ} (f : Formula n) :
    (toQFCode n (CoreTranslation.encodeCore f)).bind (scopeQFDecode n) = some (paperQuantifierFree f) := by
  rw [toQFCode_encode]
  change scopeQFDecode n (expected f) = _
  exact scopeQFDecode_encode (paperQuantifierFree f)

theorem toQFCode_semantics (n : ℕ) (code out : TermTokens) (h : toQFCode n code = some out) :
    ∃ f : Formula n, ∃ q : QF n,
      CoreTranslation.decodeCore n code = some f ∧ scopeQFDecode n out = some q ∧
      ∀ ρ : Env n, f.eval ρ ↔ q.eval ρ := by
  obtain ⟨f, hf, ho⟩ := toQFCode_sound n code out h
  refine ⟨f, paperQuantifierFree f, hf, ?_, ?_⟩
  · rw [ho]
    exact scopeQFDecode_encode (paperQuantifierFree f)
  · exact paperQuantifierFree_correct f

def scopedToQF (f : ScopedCoreFormula) : ScopedQFFormula := ⟨f.scope, paperQuantifierFree f.body⟩

theorem scopedToQF_primrec : Primrec scopedToQF := by
  have hs : Primrec (fun f : ScopedCoreFormula => some (expected f.body)) :=
    Primrec.of_eq (toQFCode_primrec.comp scopedCore_scope_primrec scopedCore_tokens_primrec)
      (fun f => toQFCode_encode f.body)
  have he : Primrec (fun f : ScopedCoreFormula => expected f.body) := Primrec.option_some_iff.mp hs
  exact scopedQF_primrec_of_fields scopedToQF (scopedCore_scope_primrec.pair he)

theorem scopedToQF_computable : Computable scopedToQF := scopedToQF_primrec.to_comp

theorem paperQuantifierFree_primrec (n : ℕ) : Primrec (@paperQuantifierFree n) := by
  have hs : Primrec (fun f : Formula n => some (expected f)) :=
    Primrec.of_eq (toQFCode_primrec.comp (Primrec.const n) (core_token_encode_primrec n))
      (fun f => toQFCode_encode f)
  exact qf_primrec_of_tokens _ (Primrec.option_some_iff.mp hs)

theorem paperQuantifierFree_computable (n : ℕ) : Computable (@paperQuantifierFree n) :=
  (paperQuantifierFree_primrec n).to_comp

end FormulaRecursion
end YuTong.Presburger.ComputabilityFoundation
