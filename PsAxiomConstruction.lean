module

public import PsFormulaOperations

/-!
Primitive-recursive construction of every existing logical and arithmetic
certificate axiom. Numeric inputs use the original formula and term codes.
The original axiom predicates, certificate checker, and numeric encodings
are unchanged. Packed-witness dispatch and whole-certificate traversal are
separate obligations. 
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

namespace YuTong.Presburger
namespace PsCertificates
namespace AxiomConstruction

abbrev Tokens := List Encoding.Token
abbrev Triple := ℕ × (ℕ × ℕ)
abbrev LogicalArgs := ℕ × Triple

/-- Expand the constructed formula and use the existing numeric encoding. -/
def finish (code : Tokens) : ℕ := ComputabilityFoundation.pack (AxiomProcessing.analyze code).2

theorem finish_primrec : Primrec finish :=
  ComputabilityFoundation.pack_primrec.comp (Primrec.snd.comp AxiomProcessing.analyze_primrec)

theorem finish_encode {n : ℕ} (A : Original.Syntax n) :
    finish (Encoding.encodeFormula A) = Numeric.formulaCode (PsCalculus.expand A) := by
  rw [finish, AxiomProcessing.analyze_formula]
  rfl

def kTokens (p : Tokens × Tokens) : Tokens :=
  AxiomProcessing.binaryTokens .imp (p.1) (AxiomProcessing.binaryTokens .imp (p.2) (p.1))

theorem kTokens_primrec : Primrec kTokens :=
  (AxiomProcessing.binaryTokens_primrec .imp).comp (Primrec.fst) ((AxiomProcessing.binaryTokens_primrec .imp).comp (Primrec.snd) (Primrec.fst))

def sTokens (p : Tokens × (Tokens × Tokens)) : Tokens :=
  AxiomProcessing.binaryTokens .imp (AxiomProcessing.binaryTokens .imp (p.1) (AxiomProcessing.binaryTokens .imp (p.2.1) (p.2.2))) (AxiomProcessing.binaryTokens .imp (AxiomProcessing.binaryTokens .imp (p.1) (p.2.1)) (AxiomProcessing.binaryTokens .imp (p.1) (p.2.2)))

theorem sTokens_primrec : Primrec sTokens :=
  (AxiomProcessing.binaryTokens_primrec .imp).comp ((AxiomProcessing.binaryTokens_primrec .imp).comp (Primrec.fst) ((AxiomProcessing.binaryTokens_primrec .imp).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))) ((AxiomProcessing.binaryTokens_primrec .imp).comp ((AxiomProcessing.binaryTokens_primrec .imp).comp (Primrec.fst) (Primrec.fst.comp Primrec.snd)) ((AxiomProcessing.binaryTokens_primrec .imp).comp (Primrec.fst) (Primrec.snd.comp Primrec.snd)))

def classicalTokens (p : Tokens × Tokens) : Tokens :=
  AxiomProcessing.binaryTokens .imp (AxiomProcessing.binaryTokens .imp (AxiomProcessing.unaryTokens .neg (p.1)) (AxiomProcessing.unaryTokens .neg (p.2))) (AxiomProcessing.binaryTokens .imp (p.2) (p.1))

theorem classicalTokens_primrec : Primrec classicalTokens :=
  (AxiomProcessing.binaryTokens_primrec .imp).comp ((AxiomProcessing.binaryTokens_primrec .imp).comp ((AxiomProcessing.unaryTokens_primrec .neg).comp (Primrec.fst)) ((AxiomProcessing.unaryTokens_primrec .neg).comp (Primrec.snd))) ((AxiomProcessing.binaryTokens_primrec .imp).comp (Primrec.snd) (Primrec.fst))

def instantiationTokens (n : ℕ) (p : Tokens × Tokens) : Tokens :=
  AxiomProcessing.binaryTokens .imp (AxiomProcessing.unaryTokens .all (p.1)) (FormulaOperations.instantiateTokens (n) ((p.2, p.1)))

theorem instantiationTokens_primrec : Primrec₂ instantiationTokens :=
  (AxiomProcessing.binaryTokens_primrec .imp).comp ((AxiomProcessing.unaryTokens_primrec .all).comp (Primrec.fst.comp Primrec.snd)) (FormulaOperations.instantiateTokens_primrec.comp (Primrec.fst) ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd)))

def freshTokens (n : ℕ) (p : Tokens × Tokens) : Tokens :=
  AxiomProcessing.binaryTokens .imp (AxiomProcessing.unaryTokens .all (AxiomProcessing.binaryTokens .imp (FormulaOperations.weakenTokens (n) (p.1)) (p.2))) (AxiomProcessing.binaryTokens .imp (p.1) (AxiomProcessing.unaryTokens .all (p.2)))

theorem freshTokens_primrec : Primrec₂ freshTokens :=
  (AxiomProcessing.binaryTokens_primrec .imp).comp ((AxiomProcessing.unaryTokens_primrec .all).comp ((AxiomProcessing.binaryTokens_primrec .imp).comp (FormulaOperations.weakenTokens_primrec.comp (Primrec.fst) (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))) ((AxiomProcessing.binaryTokens_primrec .imp).comp (Primrec.fst.comp Primrec.snd) ((AxiomProcessing.unaryTokens_primrec .all).comp (Primrec.snd.comp Primrec.snd)))

def replacementTokens (n : ℕ) (p : Tokens × (ℕ × ℕ)) : Tokens :=
  AxiomProcessing.binaryTokens .imp (AxiomProcessing.binaryTokens .eq (TermOperations.varTokens (p.2.1)) (TermOperations.varTokens (p.2.2))) (AxiomProcessing.binaryTokens .iff (FormulaOperations.instantiateTokens (n) ((TermOperations.varTokens (p.2.1), p.1))) (FormulaOperations.instantiateTokens (n) ((TermOperations.varTokens (p.2.2), p.1))))

theorem replacementTokens_primrec : Primrec₂ replacementTokens :=
  (AxiomProcessing.binaryTokens_primrec .imp).comp ((AxiomProcessing.binaryTokens_primrec .eq).comp (TermOperations.varTokens_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) (TermOperations.varTokens_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) ((AxiomProcessing.binaryTokens_primrec .iff).comp (FormulaOperations.instantiateTokens_primrec.comp (Primrec.fst) ((TermOperations.varTokens_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair (Primrec.fst.comp Primrec.snd))) (FormulaOperations.instantiateTokens_primrec.comp (Primrec.fst) ((TermOperations.varTokens_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair (Primrec.fst.comp Primrec.snd))))

def p8Tokens (n : ℕ) (code : Tokens) : Tokens :=
  AxiomProcessing.binaryTokens .imp (FormulaOperations.instantiateTokens (n) (([Encoding.Token.zero], code))) (AxiomProcessing.binaryTokens .imp (AxiomProcessing.unaryTokens .all (AxiomProcessing.binaryTokens .imp (code) (FormulaOperations.successorTokens (n) (code)))) (AxiomProcessing.unaryTokens .all (code)))

theorem p8Tokens_primrec : Primrec₂ p8Tokens :=
  (AxiomProcessing.binaryTokens_primrec .imp).comp (FormulaOperations.instantiateTokens_primrec.comp (Primrec.fst) ((Primrec.const [Encoding.Token.zero]).pair (Primrec.snd))) ((AxiomProcessing.binaryTokens_primrec .imp).comp ((AxiomProcessing.unaryTokens_primrec .all).comp ((AxiomProcessing.binaryTokens_primrec .imp).comp (Primrec.snd) (FormulaOperations.successorTokens_primrec.comp (Primrec.fst) (Primrec.snd)))) ((AxiomProcessing.unaryTokens_primrec .all).comp (Primrec.snd)))

theorem kTokens_encode {n : ℕ} (A B : Original.Syntax n) :
    kTokens (Encoding.encodeFormula A, Encoding.encodeFormula B) = Encoding.encodeFormula (.imp A (.imp B A)) := by
  simp [kTokens, AxiomProcessing.binaryTokens, Encoding.encodeFormula]

theorem sTokens_encode {n : ℕ} (A B C : Original.Syntax n) :
    sTokens (Encoding.encodeFormula A, (Encoding.encodeFormula B, Encoding.encodeFormula C)) = Encoding.encodeFormula (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))) := by
  simp [sTokens, AxiomProcessing.binaryTokens, Encoding.encodeFormula]

theorem classicalTokens_encode {n : ℕ} (A B : Original.Syntax n) :
    classicalTokens (Encoding.encodeFormula A, Encoding.encodeFormula B) = Encoding.encodeFormula (.imp (.imp (.neg A) (.neg B)) (.imp B A)) := by
  simp [classicalTokens, AxiomProcessing.unaryTokens, AxiomProcessing.binaryTokens,
    Encoding.encodeFormula]

theorem instantiationTokens_encode {n : ℕ} (A : Original.Syntax (n + 1)) (t : Term n) :
    instantiationTokens n (Encoding.encodeFormula A, Encoding.encodeTerm t) = Encoding.encodeFormula (.imp (.all A) (PsArithmetic.instantiate A t)) := by
  simp [instantiationTokens, AxiomProcessing.unaryTokens, AxiomProcessing.binaryTokens,
    Encoding.encodeFormula, FormulaOperations.instantiateTokens_encode]

theorem freshTokens_encode {n : ℕ} (A : Original.Syntax n) (B : Original.Syntax (n + 1)) :
    freshTokens n (Encoding.encodeFormula A, Encoding.encodeFormula B) = Encoding.encodeFormula (.imp (.all (.imp (PsLogic.liftFormula A) B)) (.imp A (.all B))) := by
  simp [freshTokens, AxiomProcessing.unaryTokens, AxiomProcessing.binaryTokens, Encoding.encodeFormula,
    FormulaOperations.weakenTokens_encode]

theorem replacementTokens_encode {n : ℕ} (A : Original.Syntax (n + 1)) (i j : Fin n) :
    replacementTokens n (Encoding.encodeFormula A, (i.val, j.val)) = Encoding.encodeFormula (.imp (.eq (.var i) (.var j)) (.iff (PsArithmetic.instantiate A (.var i)) (PsArithmetic.instantiate A (.var j)))) := by
  have hi := FormulaOperations.instantiateTokens_encode (Term.var i) A
  have hj := FormulaOperations.instantiateTokens_encode (Term.var j) A
  simp only [Encoding.encodeTerm] at hi hj
  simp [replacementTokens, AxiomProcessing.binaryTokens, Encoding.encodeFormula, Encoding.encodeTerm,
    TermOperations.varTokens, hi, hj]

theorem p8Tokens_encode {n : ℕ} (A : Original.Syntax (n + 1)) :
    p8Tokens n (Encoding.encodeFormula A) = Encoding.encodeFormula (PsArithmetic.p8 A) := by
  have h0 := FormulaOperations.instantiateTokens_encode (Term.zero : Term n) A
  simp only [Encoding.encodeTerm] at h0
  simp [p8Tokens, AxiomProcessing.unaryTokens, AxiomProcessing.binaryTokens,
    Encoding.encodeFormula, PsArithmetic.p8, h0, FormulaOperations.successorTokens_encode]

/-- Reproduce embedClosed by iterating the already classified weakening pass. -/
def embedTokens (code : Tokens) (scope : ℕ) : Tokens :=
  Nat.rec (motive := fun _ => Tokens) code (fun k r => FormulaOperations.weakenTokens k r) scope

theorem embedTokens_primrec : Primrec₂ embedTokens := by
  have hs : Primrec₂ (fun (_ : Tokens) (p : ℕ × Tokens) => FormulaOperations.weakenTokens p.1 p.2) :=
    FormulaOperations.weakenTokens_primrec.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec Primrec.id hs

theorem embedTokens_encode (A : Original.Syntax 0) (scope : ℕ) :
    embedTokens (Encoding.encodeFormula A) scope =
      Encoding.encodeFormula (PsCalculus.embedClosed (n := scope) A) := by
  induction scope with
  | zero => rfl
  | succ scope ih =>
      change FormulaOperations.weakenTokens scope (embedTokens (Encoding.encodeFormula A) scope) = _
      rw [ih, FormulaOperations.weakenTokens_encode]
      rfl

def arithmeticOutput (scope : ℕ) (code : Tokens) : ℕ := finish (embedTokens code scope)

theorem arithmeticOutput_primrec : Primrec₂ arithmeticOutput :=
  finish_primrec.comp (embedTokens_primrec.comp Primrec.snd Primrec.fst)

theorem arithmeticOutput_encode (scope : ℕ) (A : Original.Syntax 0) :
    arithmeticOutput scope (Encoding.encodeFormula A) =
      Numeric.formulaCode (PsCalculus.expand (PsCalculus.embedClosed (n := scope) A)) := by
  rw [arithmeticOutput, embedTokens_encode, finish_encode]

/-- Formula decoding at two independently specified scopes. -/
def formulaPair (scopes : ℕ × ℕ) (codes : ℕ × ℕ) : Option (Tokens × Tokens) :=
  Computation.pairResults
    (ComputabilityFoundation.syntaxDecodeTokenNumber scopes.1 codes.1,
      ComputabilityFoundation.syntaxDecodeTokenNumber scopes.2 codes.2)

theorem formulaPair_primrec : Primrec₂ formulaPair :=
  (Computation.pairResults_primrec _ _).comp
    ((ComputabilityFoundation.syntaxDecodeTokenNumber_primrec.comp
        (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
      (ComputabilityFoundation.syntaxDecodeTokenNumber_primrec.comp
        (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))

theorem formulaPair_eq (n m a b : ℕ) :
    formulaPair (n, m) (a, b) = (Numeric.formulaDecode n a).bind (fun A =>
      (Numeric.formulaDecode m b).map (fun B => (Encoding.encodeFormula A, Encoding.encodeFormula B))) := by
  simp only [formulaPair, Computation.tokens_decode_eq]
  cases Numeric.formulaDecode n a <;> cases Numeric.formulaDecode m b <;>
    simp [Computation.pairResults]

def kNumber (n : ℕ) (p : ℕ × ℕ) : Option ℕ :=
  (formulaPair (n, n) p).map (fun q => finish (kTokens q))

theorem kNumber_primrec : Primrec₂ kNumber :=
  (Primrec.option_map₁ (finish_primrec.comp kTokens_primrec)).comp
    (formulaPair_primrec.comp (Primrec.fst.pair Primrec.fst) Primrec.snd)

theorem kNumber_eq (n a b : ℕ) :
    kNumber n (a, b) = (Numeric.formulaDecode n a).bind (fun A =>
      (Numeric.formulaDecode n b).map (fun B => Numeric.formulaCode (logicalFormula (.k A B)))) := by
  rw [kNumber, formulaPair_eq]
  cases Numeric.formulaDecode n a <;> cases Numeric.formulaDecode n b <;>
    simp [kTokens_encode, finish_encode, logicalFormula]

def classicalNumber (n : ℕ) (p : ℕ × ℕ) : Option ℕ :=
  (formulaPair (n, n) p).map (fun q => finish (classicalTokens q))

theorem classicalNumber_primrec : Primrec₂ classicalNumber :=
  (Primrec.option_map₁ (finish_primrec.comp classicalTokens_primrec)).comp
    (formulaPair_primrec.comp (Primrec.fst.pair Primrec.fst) Primrec.snd)

theorem classicalNumber_eq (n a b : ℕ) :
    classicalNumber n (a, b) = (Numeric.formulaDecode n a).bind (fun A =>
      (Numeric.formulaDecode n b).map (fun B => Numeric.formulaCode (logicalFormula (.classicalRule A B)))) := by
  rw [classicalNumber, formulaPair_eq]
  cases Numeric.formulaDecode n a <;> cases Numeric.formulaDecode n b <;>
    simp [classicalTokens_encode, finish_encode, logicalFormula]

def sNumber (n : ℕ) (p : Triple) : Option ℕ :=
  (Computation.pairResults (ComputabilityFoundation.syntaxDecodeTokenNumber n p.1,
    formulaPair (n, n) p.2)).map (fun q => finish (sTokens q))

theorem sNumber_primrec : Primrec₂ sNumber :=
  (Primrec.option_map₁ (finish_primrec.comp sTokens_primrec)).comp
    ((Computation.pairResults_primrec _ _).comp
      ((ComputabilityFoundation.syntaxDecodeTokenNumber_primrec.comp Primrec.fst
          (Primrec.fst.comp Primrec.snd)).pair
        (formulaPair_primrec.comp (Primrec.fst.pair Primrec.fst) (Primrec.snd.comp Primrec.snd))))

theorem sNumber_eq (n a b c : ℕ) :
    sNumber n (a, (b, c)) = (Numeric.formulaDecode n a).bind (fun A =>
      (Numeric.formulaDecode n b).bind (fun B =>
        (Numeric.formulaDecode n c).map (fun C => Numeric.formulaCode (logicalFormula (.s A B C))))) := by
  simp only [sNumber, Computation.tokens_decode_eq, formulaPair_eq]
  cases Numeric.formulaDecode n a <;> cases Numeric.formulaDecode n b <;>
    cases Numeric.formulaDecode n c <;>
    simp [Computation.pairResults, sTokens_encode, finish_encode, logicalFormula]

def instantiationNumber (n : ℕ) (p : ℕ × ℕ) : Option ℕ :=
  (Computation.pairResults (ComputabilityFoundation.syntaxDecodeTokenNumber (n + 1) p.1,
    TermOperations.termTokensNumber n p.2)).map (fun q => finish (instantiationTokens n q))

theorem instantiationNumber_primrec : Primrec₂ instantiationNumber := by
  have hp : Primrec (fun p : ℕ × (ℕ × ℕ) => Computation.pairResults
      (ComputabilityFoundation.syntaxDecodeTokenNumber (p.1 + 1) p.2.1,
        TermOperations.termTokensNumber p.1 p.2.2)) :=
    (Computation.pairResults_primrec _ _).comp
      ((ComputabilityFoundation.syntaxDecodeTokenNumber_primrec.comp
          (Primrec.succ.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
        (TermOperations.termTokensNumber_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
  have hs : Primrec₂ (fun (p : ℕ × (ℕ × ℕ)) (q : Tokens × Tokens) =>
      finish (instantiationTokens p.1 q)) :=
    finish_primrec.comp (instantiationTokens_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_map hp hs

theorem instantiationNumber_eq (n a t : ℕ) :
    instantiationNumber n (a, t) = (Numeric.formulaDecode (n + 1) a).bind (fun A =>
      (Numeric.termDecode n t).map (fun u => Numeric.formulaCode (logicalFormula (.instantiate A u)))) := by
  simp only [instantiationNumber, Computation.tokens_decode_eq, TermOperations.termTokensNumber_eq]
  cases Numeric.formulaDecode (n + 1) a <;> cases Numeric.termDecode n t <;>
    simp [Computation.pairResults, instantiationTokens_encode, finish_encode, logicalFormula]

def freshNumber (n : ℕ) (p : ℕ × ℕ) : Option ℕ :=
  (formulaPair (n, n + 1) p).map (fun q => finish (freshTokens n q))

theorem freshNumber_primrec : Primrec₂ freshNumber := by
  have hs : Primrec₂ (fun (p : ℕ × (ℕ × ℕ)) (q : Tokens × Tokens) => finish (freshTokens p.1 q)) :=
    finish_primrec.comp (freshTokens_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_map
    (formulaPair_primrec.comp (Primrec.fst.pair (Primrec.succ.comp Primrec.fst)) Primrec.snd) hs

theorem freshNumber_eq (n a b : ℕ) :
    freshNumber n (a, b) = (Numeric.formulaDecode n a).bind (fun A =>
      (Numeric.formulaDecode (n + 1) b).map (fun B => Numeric.formulaCode (logicalFormula (.freshImplication A B)))) := by
  rw [freshNumber, formulaPair_eq]
  cases Numeric.formulaDecode n a <;> cases Numeric.formulaDecode (n + 1) b <;>
    simp [freshTokens_encode, finish_encode, logicalFormula]

/-- This token sequence is well scoped even when the outer scope is zero. -/
def reflexivityNumber : ℕ := finish
  (.all :: .eq :: (TermOperations.varTokens 0 ++ TermOperations.varTokens 0))

theorem reflexivityNumber_code (n : ℕ) :
    reflexivityNumber = Numeric.formulaCode (logicalFormula (LogicalWitness.equalityReflexivity (n := n))) := by
  change finish (Encoding.encodeFormula (Original.Syntax.all (n := n) (.eq (.var 0) (.var 0)))) = _
  exact finish_encode _

/-- Both free-variable indices are checked against the outer scope. -/
def replacementNumber (n : ℕ) (p : Triple) : Option ℕ :=
  if p.2.1 < n then
    if p.2.2 < n then
      (ComputabilityFoundation.syntaxDecodeTokenNumber (n + 1) p.1).map
        (fun code => finish (replacementTokens n (code, p.2)))
    else none
  else none

theorem replacementNumber_primrec : Primrec₂ replacementNumber := by
  have hs : Primrec₂ (fun (p : ℕ × Triple) (code : Tokens) =>
      finish (replacementTokens p.1 (code, p.2.2))) :=
    finish_primrec.comp (replacementTokens_primrec.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  exact Primrec.ite
    (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)
    (Primrec.ite
      (Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)
      (Primrec.option_map
        (ComputabilityFoundation.syntaxDecodeTokenNumber_primrec.comp
          (Primrec.succ.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)) hs)
      (Primrec.const none)) (Primrec.const none)

theorem replacementNumber_eq (n a i j : ℕ) :
    replacementNumber n (a, (i, j)) = (Numeric.formulaDecode (n + 1) a).bind (fun A =>
      (Numeric.finDecode n i).bind (fun x => (Numeric.finDecode n j).map
        (fun y => Numeric.formulaCode (logicalFormula (.equalityReplacement A x y))))) := by
  by_cases hi : i < n
  · by_cases hj : j < n
    · cases hd : Numeric.formulaDecode (n + 1) a with
      | none => simp [replacementNumber, Computation.tokens_decode_eq, hd, hi, hj]
      | some A =>
          have he := replacementTokens_encode A (⟨i, hi⟩ : Fin n) (⟨j, hj⟩ : Fin n)
          dsimp only at he
          simp [replacementNumber, Computation.tokens_decode_eq, Numeric.finDecode,
            hd, hi, hj, he, finish_encode, logicalFormula]
    · cases hd : Numeric.formulaDecode (n + 1) a <;>
        simp [replacementNumber, Numeric.finDecode, hi, hj]
  · cases hd : Numeric.formulaDecode (n + 1) a <;>
      simp [replacementNumber, Numeric.finDecode, hi]

def logicalNumber (n : ℕ) (p : LogicalArgs) : Option ℕ :=
  if p.1 = 0 then kNumber (n) ((p.2.1, p.2.2.1)) else
  if p.1 = 1 then sNumber (n) ((p.2.1, (p.2.2.1, p.2.2.2))) else
  if p.1 = 2 then classicalNumber (n) ((p.2.1, p.2.2.1)) else
  if p.1 = 3 then instantiationNumber (n) ((p.2.1, p.2.2.1)) else
  if p.1 = 4 then freshNumber (n) ((p.2.1, p.2.2.1)) else
  if p.1 = 5 then some reflexivityNumber else
  if p.1 = 6 then replacementNumber (n) ((p.2.1, (p.2.2.1, p.2.2.2))) else
  none

theorem logicalNumber_primrec : Primrec₂ logicalNumber :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
    (kNumber_primrec.comp (Primrec.fst) ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
    (sNumber_primrec.comp (Primrec.fst) ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2))
    (classicalNumber_primrec.comp (Primrec.fst) ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 3))
    (instantiationNumber_primrec.comp (Primrec.fst) ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 4))
    (freshNumber_primrec.comp (Primrec.fst) ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 5))
    (Primrec.const (some reflexivityNumber))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 6))
    (replacementNumber_primrec.comp (Primrec.fst) ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
    (Primrec.const none)))))))

/-- Argument tuples are adapters, not a replacement for the stored witness encoding. -/
def logicalArgs {n : ℕ} : LogicalWitness n → LogicalArgs
  | .k A B => (0, (Numeric.formulaCode A, (Numeric.formulaCode B, 0)))
  | .s A B C => (1, (Numeric.formulaCode A, (Numeric.formulaCode B, Numeric.formulaCode C)))
  | .classicalRule A B => (2, (Numeric.formulaCode A, (Numeric.formulaCode B, 0)))
  | .instantiate A t => (3, (Numeric.formulaCode A, (Numeric.termCode t, 0)))
  | .freshImplication A B => (4, (Numeric.formulaCode A, (Numeric.formulaCode B, 0)))
  | .equalityReflexivity => (5, (0, (0, 0)))
  | .equalityReplacement A i j => (6, (Numeric.formulaCode A, (i.val, j.val)))

theorem logicalNumber_args {n : ℕ} (w : LogicalWitness n) :
    logicalNumber n (logicalArgs w) = some (Numeric.formulaCode (logicalFormula w)) := by
  cases w <;>
    simp [logicalArgs, logicalNumber, kNumber_eq, sNumber_eq, classicalNumber_eq,
      instantiationNumber_eq, freshNumber_eq, replacementNumber_eq,
      Numeric.formulaDecode_code, Numeric.termDecode_code, Numeric.finDecode_val, reflexivityNumber_code n]

theorem logicalNumber_check {n : ℕ} (w : LogicalWitness n) :
    logicalNumber n (logicalArgs w) = (check (Certificate.logical w)).map Numeric.formulaCode := by
  rw [logicalNumber_args]
  rfl

theorem logicalNumber_unknown (n tag a b c : ℕ) (h : 7 ≤ tag) :
    logicalNumber n (tag, (a, (b, c))) = none := by
  have h0 : tag ≠ 0 := by omega
  have h1 : tag ≠ 1 := by omega
  have h2 : tag ≠ 2 := by omega
  have h3 : tag ≠ 3 := by omega
  have h4 : tag ≠ 4 := by omega
  have h5 : tag ≠ 5 := by omega
  have h6 : tag ≠ 6 := by omega
  simp [logicalNumber, h0, h1, h2, h3, h4, h5, h6]

theorem replacementNumber_invalid_left (n a i j : ℕ) (h : n ≤ i) :
    replacementNumber n (a, (i, j)) = none := by simp [replacementNumber, Nat.not_lt.mpr h]

theorem replacementNumber_invalid_right (n a i j : ℕ) (h : n ≤ j) :
    replacementNumber n (a, (i, j)) = none := by simp [replacementNumber, Nat.not_lt.mpr h]

theorem replacementNumber_zero_scope (a i j : ℕ) : replacementNumber 0 (a, (i, j)) = none := by
  simp [replacementNumber]

/-- Construct, close, embed, and expand P8 before applying its original guard. -/
def p8Number (scope : ℕ) (p : ℕ × ℕ) : Option ℕ :=
  (ComputabilityFoundation.syntaxDecodeTokenNumber (p.1 + 1) p.2).bind (fun code =>
    AxiomProcessing.gateP8 p.1 (p.2,
      arithmeticOutput scope (TermOperations.closeTokens (p8Tokens p.1 code) p.1)))

theorem p8Number_primrec : Primrec₂ p8Number := by
  have hs : Primrec₂ (fun (p : ℕ × (ℕ × ℕ)) (code : Tokens) =>
      AxiomProcessing.gateP8 p.2.1 (p.2.2,
        arithmeticOutput p.1 (TermOperations.closeTokens (p8Tokens p.2.1 code) p.2.1))) :=
    AxiomProcessing.gateP8_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair
        (arithmeticOutput_primrec.comp (Primrec.fst.comp Primrec.fst)
          (TermOperations.closeTokens_primrec.comp
            (p8Tokens_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))
  exact Primrec.option_bind
    (ComputabilityFoundation.syntaxDecodeTokenNumber_primrec.comp
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)) hs

theorem p8Number_eq (scope n k : ℕ) :
    p8Number scope (n, k) = (Numeric.formulaDecode (n + 1) k).bind (fun A =>
      if arithmeticValid (.p8 n A) then
        some (Numeric.formulaCode (PsCalculus.expand
          (PsCalculus.embedClosed (n := scope) (arithmeticFormula (.p8 n A))))) else none) := by
  rw [p8Number, Computation.tokens_decode_eq]
  cases hd : Numeric.formulaDecode (n + 1) k with
  | none => rfl
  | some A =>
      change AxiomProcessing.gateP8 n
        (k, arithmeticOutput scope
          (TermOperations.closeTokens (p8Tokens n (Encoding.encodeFormula A)) n)) =
        (if arithmeticValid (.p8 n A) then
          some (Numeric.formulaCode (PsCalculus.expand
            (PsCalculus.embedClosed (n := scope) (arithmeticFormula (.p8 n A)))))
        else none)
      rw [p8Tokens_encode, TermOperations.closeTokens_encode, arithmeticOutput_encode]
      have hg : AxiomProcessing.p8GuardNumber n k = some (arithmeticValid (.p8 n A)) := by
        simp only [AxiomProcessing.p8GuardNumber, AxiomProcessing.occurrenceNumber,
          AxiomProcessing.analyzeNumber_eq, hd, Option.map_some]
        exact congrArg some (AxiomProcessing.containsIndex_freeOccurs (0 : Fin (n + 1)) A)
      rw [AxiomProcessing.gateP8, hg]
      rfl

def p1Number (scope : ℕ) : ℕ :=
  arithmeticOutput scope (Encoding.encodeFormula (arithmeticFormula .p1))

theorem p1Number_primrec : Primrec p1Number :=
  arithmeticOutput_primrec.comp Primrec.id (Primrec.const (Encoding.encodeFormula (arithmeticFormula .p1)))

theorem p1Number_code (scope : ℕ) :
    p1Number scope = Numeric.formulaCode
      (PsCalculus.expand (PsCalculus.embedClosed (n := scope) (arithmeticFormula .p1))) :=
  arithmeticOutput_encode scope _

def p2Number (scope : ℕ) : ℕ :=
  arithmeticOutput scope (Encoding.encodeFormula (arithmeticFormula .p2))

theorem p2Number_primrec : Primrec p2Number :=
  arithmeticOutput_primrec.comp Primrec.id (Primrec.const (Encoding.encodeFormula (arithmeticFormula .p2)))

theorem p2Number_code (scope : ℕ) :
    p2Number scope = Numeric.formulaCode
      (PsCalculus.expand (PsCalculus.embedClosed (n := scope) (arithmeticFormula .p2))) :=
  arithmeticOutput_encode scope _

def p3Number (scope : ℕ) : ℕ :=
  arithmeticOutput scope (Encoding.encodeFormula (arithmeticFormula .p3))

theorem p3Number_primrec : Primrec p3Number :=
  arithmeticOutput_primrec.comp Primrec.id (Primrec.const (Encoding.encodeFormula (arithmeticFormula .p3)))

theorem p3Number_code (scope : ℕ) :
    p3Number scope = Numeric.formulaCode
      (PsCalculus.expand (PsCalculus.embedClosed (n := scope) (arithmeticFormula .p3))) :=
  arithmeticOutput_encode scope _

def p4Number (scope : ℕ) : ℕ :=
  arithmeticOutput scope (Encoding.encodeFormula (arithmeticFormula .p4))

theorem p4Number_primrec : Primrec p4Number :=
  arithmeticOutput_primrec.comp Primrec.id (Primrec.const (Encoding.encodeFormula (arithmeticFormula .p4)))

theorem p4Number_code (scope : ℕ) :
    p4Number scope = Numeric.formulaCode
      (PsCalculus.expand (PsCalculus.embedClosed (n := scope) (arithmeticFormula .p4))) :=
  arithmeticOutput_encode scope _

def p5Number (scope : ℕ) : ℕ :=
  arithmeticOutput scope (Encoding.encodeFormula (arithmeticFormula .p5))

theorem p5Number_primrec : Primrec p5Number :=
  arithmeticOutput_primrec.comp Primrec.id (Primrec.const (Encoding.encodeFormula (arithmeticFormula .p5)))

theorem p5Number_code (scope : ℕ) :
    p5Number scope = Numeric.formulaCode
      (PsCalculus.expand (PsCalculus.embedClosed (n := scope) (arithmeticFormula .p5))) :=
  arithmeticOutput_encode scope _

def arithmeticNumber (scope : ℕ) (p : ℕ × (ℕ × ℕ)) : Option ℕ :=
  if p.1 = 0 then some (p1Number scope) else
  if p.1 = 1 then some (p2Number scope) else
  if p.1 = 2 then some (p3Number scope) else
  if p.1 = 3 then some (p4Number scope) else
  if p.1 = 4 then some (p5Number scope) else
  if p.1 = 5 then p8Number scope p.2 else
  none

theorem arithmeticNumber_primrec : Primrec₂ arithmeticNumber :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
    (Primrec.option_some.comp (p1Number_primrec.comp Primrec.fst))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
    (Primrec.option_some.comp (p2Number_primrec.comp Primrec.fst))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2))
    (Primrec.option_some.comp (p3Number_primrec.comp Primrec.fst))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 3))
    (Primrec.option_some.comp (p4Number_primrec.comp Primrec.fst))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 4))
    (Primrec.option_some.comp (p5Number_primrec.comp Primrec.fst))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 5))
    (p8Number_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
    (Primrec.const none))))))

def arithmeticArgs : ArithmeticWitness → ℕ × (ℕ × ℕ)
  | .p1 => (0, (0, 0))
  | .p2 => (1, (0, 0))
  | .p3 => (2, (0, 0))
  | .p4 => (3, (0, 0))
  | .p5 => (4, (0, 0))
  | .p8 n A => (5, (n, Numeric.formulaCode A))

theorem arithmeticNumber_args (scope : ℕ) (w : ArithmeticWitness) :
    arithmeticNumber scope (arithmeticArgs w) =
      if arithmeticValid w then some (Numeric.formulaCode
        (PsCalculus.expand (PsCalculus.embedClosed (n := scope) (arithmeticFormula w)))) else none := by
  cases w <;> simp [arithmeticArgs, arithmeticNumber, arithmeticValid,
    p1Number_code, p2Number_code, p3Number_code, p4Number_code, p5Number_code,
    p8Number_eq, Numeric.formulaDecode_code]

theorem arithmeticNumber_check (scope : ℕ) (w : ArithmeticWitness) :
    arithmeticNumber scope (arithmeticArgs w) =
      (check (Certificate.arithmetic (n := scope) w)).map Numeric.formulaCode := by
  rw [arithmeticNumber_args]
  simp only [check]
  cases arithmeticValid w <;> rfl

theorem p8Number_code (scope n : ℕ) (A : Original.Syntax (n + 1)) :
    p8Number scope (n, Numeric.formulaCode A) =
      (check (Certificate.arithmetic (n := scope) (.p8 n A))).map Numeric.formulaCode := by
  simpa [arithmeticNumber, arithmeticArgs] using
    arithmeticNumber_check scope (.p8 n A)

theorem p8Number_invalid (scope n k : ℕ) (h : Numeric.formulaDecode (n + 1) k = none) :
    p8Number scope (n, k) = none := by rw [p8Number_eq, h]; rfl

theorem p8Number_rejects_vacuous (scope n : ℕ) (A : Original.Syntax (n + 1))
    (h : ¬ PsArithmetic.freeOccurs 0 A) :
    p8Number scope (n, Numeric.formulaCode A) = none := by
  have hb : arithmeticValid (.p8 n A) = false := by
    cases he : freeOccursB (0 : Fin (n + 1)) A with
    | false => exact he
    | true => exact False.elim (h ((freeOccursB_correct 0 A).mp he))
  simp [p8Number_eq, Numeric.formulaDecode_code, hb]

theorem logicalNumber_computable : Computable₂ logicalNumber := logicalNumber_primrec.to_comp
theorem arithmeticNumber_computable : Computable₂ arithmeticNumber := arithmeticNumber_primrec.to_comp

theorem logicalNumber_decodes {n : ℕ} (w : LogicalWitness n) :
    (logicalNumber n (logicalArgs w)).bind (Numeric.formulaDecode n) = some (logicalFormula w) := by
  rw [logicalNumber_args]
  exact Numeric.formulaDecode_code _

theorem logicalNumber_is_axiom {n : ℕ} (w : LogicalWitness n) (A : Original.Syntax n)
    (h : logicalNumber n (logicalArgs w) = some (Numeric.formulaCode A)) :
    PsCalculus.LogicalAxiom A := by
  rw [logicalNumber_args] at h
  have he := Computation.formulaCode_injective n (Option.some.inj h)
  rw [← he]
  exact logicalFormula_axiom w

/-- Specification for the fixed-arity constructor interface. Unused slots are ignored. -/
def logicalWitnessAt (n : ℕ) (p : LogicalArgs) : Option (LogicalWitness n) :=
  if p.1 = 0 then do
    let A ← Numeric.formulaDecode n p.2.1
    let B ← Numeric.formulaDecode n p.2.2.1
    pure (.k A B)
  else if p.1 = 1 then do
    let A ← Numeric.formulaDecode n p.2.1
    let B ← Numeric.formulaDecode n p.2.2.1
    let C ← Numeric.formulaDecode n p.2.2.2
    pure (.s A B C)
  else if p.1 = 2 then do
    let A ← Numeric.formulaDecode n p.2.1
    let B ← Numeric.formulaDecode n p.2.2.1
    pure (.classicalRule A B)
  else if p.1 = 3 then do
    let A ← Numeric.formulaDecode (n + 1) p.2.1
    let t ← Numeric.termDecode n p.2.2.1
    pure (.instantiate A t)
  else if p.1 = 4 then do
    let A ← Numeric.formulaDecode n p.2.1
    let B ← Numeric.formulaDecode (n + 1) p.2.2.1
    pure (.freshImplication A B)
  else if p.1 = 5 then some .equalityReflexivity
  else if p.1 = 6 then do
    let A ← Numeric.formulaDecode (n + 1) p.2.1
    let i ← Numeric.finDecode n p.2.2.1
    let j ← Numeric.finDecode n p.2.2.2
    pure (.equalityReplacement A i j)
  else none

theorem logicalNumber_eq (n : ℕ) (p : LogicalArgs) :
    logicalNumber n p = (logicalWitnessAt n p).map (fun w => Numeric.formulaCode (logicalFormula w)) := by
  rcases p with ⟨tag, a, b, c⟩
  by_cases h0 : tag = 0
  · subst tag
    cases hd0 : Numeric.formulaDecode n a <;> cases hd1 : Numeric.formulaDecode n b <;>
    simp [hd0, hd1, logicalNumber, logicalWitnessAt, kNumber_eq]
  by_cases h1 : tag = 1
  · subst tag
    cases hd0 : Numeric.formulaDecode n a <;> cases hd1 : Numeric.formulaDecode n b <;> cases hd2 : Numeric.formulaDecode n c <;>
    simp [hd0, hd1, hd2, logicalNumber, logicalWitnessAt, sNumber_eq]
  by_cases h2 : tag = 2
  · subst tag
    cases hd0 : Numeric.formulaDecode n a <;> cases hd1 : Numeric.formulaDecode n b <;>
    simp [hd0, hd1, logicalNumber, logicalWitnessAt, classicalNumber_eq]
  by_cases h3 : tag = 3
  · subst tag
    cases hd0 : Numeric.formulaDecode (n + 1) a <;> cases hd1 : Numeric.termDecode n b <;>
    simp [hd0, hd1, logicalNumber, logicalWitnessAt, instantiationNumber_eq]
  by_cases h4 : tag = 4
  · subst tag
    cases hd0 : Numeric.formulaDecode n a <;> cases hd1 : Numeric.formulaDecode (n + 1) b <;>
    simp [hd0, hd1, logicalNumber, logicalWitnessAt, freshNumber_eq]
  by_cases h5 : tag = 5
  · subst tag
    simp [logicalNumber, logicalWitnessAt, reflexivityNumber_code n]
  by_cases h6 : tag = 6
  · subst tag
    cases hd0 : Numeric.formulaDecode (n + 1) a <;> cases hd1 : Numeric.finDecode n b <;> cases hd2 : Numeric.finDecode n c <;>
    simp [hd0, hd1, hd2, logicalNumber, logicalWitnessAt, replacementNumber_eq]
  simp [logicalNumber, logicalWitnessAt, h0, h1, h2, h3, h4, h5, h6]

/-- Soundness applies to every input tuple, not only to the witness adapters. -/
theorem logicalNumber_sound (n : ℕ) (p : LogicalArgs) (k : ℕ)
    (h : logicalNumber n p = some k) :
    ∃ A : Original.Syntax n, Numeric.formulaCode A = k ∧ PsCalculus.LogicalAxiom A := by
  rw [logicalNumber_eq] at h
  cases hw : logicalWitnessAt n p with
  | none => simp [hw] at h
  | some w =>
      have he : Numeric.formulaCode (logicalFormula w) = k := by simpa [hw] using h
      exact ⟨logicalFormula w, he, logicalFormula_axiom w⟩

def arithmeticWitnessAt (p : ℕ × (ℕ × ℕ)) : Option ArithmeticWitness :=
  if p.1 = 0 then some .p1
  else if p.1 = 1 then some .p2
  else if p.1 = 2 then some .p3
  else if p.1 = 3 then some .p4
  else if p.1 = 4 then some .p5
  else if p.1 = 5 then (Numeric.formulaDecode (p.2.1 + 1) p.2.2).map (fun A => .p8 p.2.1 A)
  else none

theorem arithmeticNumber_eq (scope : ℕ) (p : ℕ × (ℕ × ℕ)) :
    arithmeticNumber scope p = (arithmeticWitnessAt p).bind (fun w =>
      (check (Certificate.arithmetic (n := scope) w)).map Numeric.formulaCode) := by
  rcases p with ⟨tag, n, a⟩
  by_cases h0 : tag = 0
  · subst tag
    simp [arithmeticNumber, arithmeticWitnessAt, p1Number_code, check, arithmeticValid]
  by_cases h1 : tag = 1
  · subst tag
    simp [arithmeticNumber, arithmeticWitnessAt, p2Number_code, check, arithmeticValid]
  by_cases h2 : tag = 2
  · subst tag
    simp [arithmeticNumber, arithmeticWitnessAt, p3Number_code, check, arithmeticValid]
  by_cases h3 : tag = 3
  · subst tag
    simp [arithmeticNumber, arithmeticWitnessAt, p4Number_code, check, arithmeticValid]
  by_cases h4 : tag = 4
  · subst tag
    simp [arithmeticNumber, arithmeticWitnessAt, p5Number_code, check, arithmeticValid]
  by_cases h5 : tag = 5
  · subst tag
    cases hd : Numeric.formulaDecode (n + 1) a with
    | none => simp [arithmeticNumber, arithmeticWitnessAt, p8Number_eq, hd]
    | some A =>
        cases hv : arithmeticValid (.p8 n A) <;>
          simp [arithmeticNumber, arithmeticWitnessAt, p8Number_eq, hd, check, hv]
  simp [arithmeticNumber, arithmeticWitnessAt, h0, h1, h2, h3, h4, h5]

theorem arithmeticNumber_sound (scope : ℕ) (p : ℕ × (ℕ × ℕ)) (k : ℕ)
    (h : arithmeticNumber scope p = some k) :
    ∃ A : Original.Syntax scope, Numeric.formulaCode A = k ∧ PsCalculus.Derives PsCalculus.PsTheory A := by
  rw [arithmeticNumber_eq] at h
  cases hw : arithmeticWitnessAt p with
  | none => simp [hw] at h
  | some w =>
      cases hc : check (Certificate.arithmetic (n := scope) w) with
      | none => simp [hw, hc] at h
      | some A =>
          have he : Numeric.formulaCode A = k := by simpa [hw, hc] using h
          exact ⟨A, he, check_sound _ hc⟩

theorem arithmeticNumber_unknown (scope tag n a : ℕ) (h : 6 ≤ tag) :
    arithmeticNumber scope (tag, (n, a)) = none := by
  have h0 : tag ≠ 0 := by omega
  have h1 : tag ≠ 1 := by omega
  have h2 : tag ≠ 2 := by omega
  have h3 : tag ≠ 3 := by omega
  have h4 : tag ≠ 4 := by omega
  have h5 : tag ≠ 5 := by omega
  simp [arithmeticNumber, h0, h1, h2, h3, h4, h5]

/-- A closed body with no distinguished free variable is rejected at every scope. -/
theorem p8_vacuous_example (scope : ℕ) :
    p8Number scope (0, Numeric.formulaCode (Original.Syntax.eq Term.zero Term.zero : Original.Syntax 1)) = none := by
  apply p8Number_rejects_vacuous
  simp [PsArithmetic.freeOccurs, PsArithmetic.termOccurs]

/-- Reflexivity is available at scope zero, while free-index replacement is not. -/
theorem reflexivity_zero_scope :
    logicalNumber 0 (logicalArgs (LogicalWitness.equalityReflexivity (n := 0))) =
      some (Numeric.formulaCode (logicalFormula (LogicalWitness.equalityReflexivity (n := 0)))) :=
  logicalNumber_args _

/-- P8 with a genuine distinguished free variable is accepted at every target scope. -/
theorem p8_identity_example (scope : ℕ) :
    p8Number scope (0, Numeric.formulaCode
      (Original.Syntax.eq (.var 0) (.var 0) : Original.Syntax 1)) =
      some (Numeric.formulaCode (PsCalculus.expand (PsCalculus.embedClosed (n := scope)
        (arithmeticFormula (.p8 0 (.eq (.var 0) (.var 0))))))) := by
  rw [p8Number_code]
  rfl

end AxiomConstruction
end PsCertificates
end YuTong.Presburger
