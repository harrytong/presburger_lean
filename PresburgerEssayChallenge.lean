module

public import Mathlib

/-!
# Presburger arithmetic by Yasuhara's method

Four statements from Yu Tong's essay. The elementary syntax and Boolean checker,
original sentence coding, and deterministic tape machine are defined here so
the reader can inspect every project-specific symbol used in the statements.
The corresponding solution imports the historical decision procedure and the
machine constructions. The four theorem bodies below are Comparator reference holes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger

/-- A valuation assigns natural numbers to the free variables. -/
abbrev Env (n : ℕ) := Fin n → ℕ

/-- The valuation for a closed expression. -/
def emptyEnv : Env 0 := Fin.elim0

/-- Index zero denotes the most recently bound variable. -/
def push {n : ℕ} (x : ℕ) (ρ : Env n) : Env (n + 1) := Fin.cases x ρ

/-- Scoped terms over zero, successor, and addition. -/
inductive Term (n : ℕ) where
  | zero : Term n
  | var : Fin n → Term n
  | succ : Term n → Term n
  | add : Term n → Term n → Term n

namespace Encoding

/-- The 14-symbol prefix alphabet for encoding original formulas. -/
inductive Token where
  | zero | var | indexStep | indexEnd | succ | add
  | eq | neg | conj | disj | imp | iff | ex | all
  deriving DecidableEq, Repr

/-- Unary de Bruijn index with an end token. -/
def encodeIndex : ℕ → List Token
  | 0 => [.indexEnd]
  | i + 1 => .indexStep :: encodeIndex i

/-- Prefix encoding of a term. -/
def encodeTerm {n : ℕ} : Term n → List Token
  | .zero => [.zero]
  | .var i => .var :: encodeIndex i.val
  | .succ t => .succ :: encodeTerm t
  | .add s t => .add :: (encodeTerm s ++ encodeTerm t)

end Encoding

namespace Term

/-- Evaluate a term at a valuation. -/
def eval {n : ℕ} : Term n → Env n → ℕ
  | .zero, _ => 0
  | .var i, ρ => ρ i
  | .succ t, ρ => eval t ρ + 1
  | .add s t, ρ => eval s ρ + eval t ρ

/-- Expanded term size: numerals and fixed multiplication use their syntax. -/
def symbolLength {n : ℕ} : Term n → ℕ
  | .zero => 1
  | .var _ => 1
  | .succ t => 1 + symbolLength t
  | .add s t => 1 + symbolLength s + symbolLength t

def numeral {n : ℕ} : ℕ → Term n
  | 0 => .zero
  | k + 1 => .succ (numeral k)

/-- Multiplication by a FIXED numeral is repeated addition, not a new symbol. -/
def scale {n : ℕ} : ℕ → Term n → Term n
  | 0, _ => .zero
  | k + 1, t => .add (scale k t) t

/-- Rename the free variables. -/
def rename {n m : ℕ} (f : Fin n → Fin m) : Term n → Term m
  | .zero => .zero
  | .var i => .var (f i)
  | .succ t => .succ (rename f t)
  | .add s t => .add (rename f s) (rename f t)

end Term

/-- Remainder equality; for positive modulus this is ordinary congruence.
At modulus zero this total definition reduces to equality. -/
def Cong (n a b : ℕ) : Prop := a % n = b % n

/-- Decide congruence by comparing the two remainders. -/
instance congruenceDecidable (n a b : ℕ) : Decidable (Cong n a b) :=
  inferInstanceAs (Decidable (a % n = b % n))

/-- Atomic tests on terms, including congruence at a positive modulus. -/
inductive Atom (n : ℕ) where
  | eq : Term n → Term n → Atom n
  | lt : Term n → Term n → Atom n
  | cong : (modulus : ℕ) → (positive : 0 < modulus) → Term n → Term n → Atom n

namespace Atom

/-- Truth of an atomic test at a valuation. -/
def eval {n : ℕ} : Atom n → Env n → Prop
  | .eq s t, ρ => s.eval ρ = t.eval ρ
  | .lt s t, ρ => s.eval ρ < t.eval ρ
  | .cong k _ s t, ρ => Cong k (s.eval ρ) (t.eval ρ)

/-- Decide each atomic arithmetic comparison. -/
def evalDecidable {n : ℕ} (a : Atom n) (ρ : Env n) : Decidable (a.eval ρ) :=
  Atom.casesOn (motive := fun b => Decidable (b.eval ρ)) a
    (fun s t => inferInstanceAs (Decidable (s.eval ρ = t.eval ρ)))
    (fun s t => inferInstanceAs (Decidable (s.eval ρ < t.eval ρ)))
    (fun k _ s t => congruenceDecidable k (s.eval ρ) (t.eval ρ))

end Atom

/-- Positive Boolean combinations of atomic tests. -/
inductive Elementary (n : ℕ) where
  | atom : Atom n → Elementary n
  | conj : Elementary n → Elementary n → Elementary n
  | disj : Elementary n → Elementary n → Elementary n

namespace Elementary

/-- Interpret the Boolean connectives as propositions. -/
def eval {n : ℕ} : Elementary n → Env n → Prop
  | .atom a, ρ => a.eval ρ
  | .conj p q, ρ => p.eval ρ ∧ q.eval ρ
  | .disj p q, ρ => p.eval ρ ∨ q.eval ρ

/-- Decide the proposition by recursion on elementary syntax. -/
def evalDecidable {n : ℕ} : (e : Elementary n) → (ρ : Env n) → Decidable (e.eval ρ)
  | .atom a, ρ => a.evalDecidable ρ
  | .conj p q, ρ => by
    letI := evalDecidable p ρ
    letI := evalDecidable q ρ
    exact inferInstanceAs (Decidable (p.eval ρ ∧ q.eval ρ))
  | .disj p q, ρ => by
    letI := evalDecidable p ρ
    letI := evalDecidable q ρ
    exact inferInstanceAs (Decidable (p.eval ρ ∨ q.eval ρ))

/-- Boolean decision function used in the first theorem. -/
def check {n : ℕ} (e : Elementary n) (ρ : Env n) : Bool :=
  @decide (e.eval ρ) (evalDecidable e ρ)

end Elementary

/-- Working language with equality, order, congruence, and quantifiers. -/
inductive Formula : ℕ → Type where
  | atom {n : ℕ} : Atom n → Formula n
  | top {n : ℕ} : Formula n
  | bot {n : ℕ} : Formula n
  | neg {n : ℕ} : Formula n → Formula n
  | conj {n : ℕ} : Formula n → Formula n → Formula n
  | disj {n : ℕ} : Formula n → Formula n → Formula n
  | imp {n : ℕ} : Formula n → Formula n → Formula n
  | iff {n : ℕ} : Formula n → Formula n → Formula n
  | ex {n : ℕ} : Formula (n + 1) → Formula n
  | all {n : ℕ} : Formula (n + 1) → Formula n

namespace Formula

/-- Standard-model truth of a scoped working formula. -/
def eval : {n : ℕ} → Formula n → Env n → Prop
  | _, .atom a, ρ => a.eval ρ
  | _, .top, _ => True
  | _, .bot, _ => False
  | _, .neg p, ρ => ¬ p.eval ρ
  | _, .conj p q, ρ => p.eval ρ ∧ q.eval ρ
  | _, .disj p q, ρ => p.eval ρ ∨ q.eval ρ
  | _, .imp p q, ρ => p.eval ρ → q.eval ρ
  | _, .iff p q, ρ => p.eval ρ ↔ q.eval ρ
  | _, .ex p, ρ => ∃ x : ℕ, p.eval (push x ρ)
  | _, .all p, ρ => ∀ x : ℕ, p.eval (push x ρ)

end Formula

/-- A working formula with no free variables. -/
abbrev Sentence := Formula 0

/-- Truth of a closed formula over the naturals. -/
def TrueInN (f : Sentence) : Prop := f.eval emptyEnv

namespace Original

/-- Equality-only first-order syntax of the original language. -/
inductive Syntax : ℕ → Type where
  | eq {n : ℕ} : Term n → Term n → Syntax n
  | neg {n : ℕ} : Syntax n → Syntax n
  | conj {n : ℕ} : Syntax n → Syntax n → Syntax n
  | disj {n : ℕ} : Syntax n → Syntax n → Syntax n
  | imp {n : ℕ} : Syntax n → Syntax n → Syntax n
  | iff {n : ℕ} : Syntax n → Syntax n → Syntax n
  | ex {n : ℕ} : Syntax (n + 1) → Syntax n
  | all {n : ℕ} : Syntax (n + 1) → Syntax n

/-- Truth for the original language, defined independently of either checker. -/
def eval : {n : ℕ} → Syntax n → Env n → Prop
  | _, .eq s t, ρ => s.eval ρ = t.eval ρ
  | _, .neg p, ρ => ¬ eval p ρ
  | _, .conj p q, ρ => eval p ρ ∧ eval q ρ
  | _, .disj p q, ρ => eval p ρ ∨ eval q ρ
  | _, .imp p q, ρ => eval p ρ → eval q ρ
  | _, .iff p q, ρ => eval p ρ ↔ eval q ρ
  | _, .ex p, ρ => ∃ x : ℕ, eval p (push x ρ)
  | _, .all p, ρ => ∀ x : ℕ, eval p (push x ρ)

/-- Shift free variables past a new binder. -/
def liftTerm {n : ℕ} (t : Term n) : Term (n + 1) :=
  t.rename Fin.succ

/-- Corrected strict-order abbreviation over naturals including zero. -/
def less {n : ℕ} (s t : Term n) : Syntax n :=
  .ex (.eq (.add (liftTerm s) (.succ (.var 0))) (liftTerm t))

/-- The paper's congruence abbreviation, using one shared existential witness. -/
def congruent {n : ℕ} (k : ℕ) (s t : Term n) : Syntax n :=
  .ex (.disj
    (.eq (liftTerm s) (.add (liftTerm t) (Term.scale k (.var 0))))
    (.eq (liftTerm t) (.add (liftTerm s) (Term.scale k (.var 0)))))

/-- Expand a working-language atom into equality-only syntax. -/
def expandAtom {n : ℕ} (a : Atom n) : Syntax n :=
  Atom.casesOn (motive := fun _ => Syntax n) a
    Syntax.eq less (fun k _ s t => congruent k s t)

/-- Expansion can introduce quantifiers: QF is relative to the working syntax. -/
def expand : {n : ℕ} → Formula n → Syntax n
  | _, .atom a => expandAtom a
  | _, .top => .eq .zero .zero
  | _, .bot => .neg (.eq .zero .zero)
  | _, .neg p => .neg (expand p)
  | _, .conj p q => .conj (expand p) (expand q)
  | _, .disj p q => .disj (expand p) (expand q)
  | _, .imp p q => .imp (expand p) (expand q)
  | _, .iff p q => .iff (expand p) (expand q)
  | _, .ex p => .ex (expand p)
  | _, .all p => .all (expand p)

end Original

namespace Encoding

/-- Prefix encoding of an original formula; each token contributes one unit of input length. -/
def encodeFormula : {n : ℕ} → Original.Syntax n → List Token
  | _, .eq s t => .eq :: (encodeTerm s ++ encodeTerm t)
  | _, .neg p => .neg :: encodeFormula p
  | _, .conj p q => .conj :: (encodeFormula p ++ encodeFormula q)
  | _, .disj p q => .disj :: (encodeFormula p ++ encodeFormula q)
  | _, .imp p q => .imp :: (encodeFormula p ++ encodeFormula q)
  | _, .iff p q => .iff :: (encodeFormula p ++ encodeFormula q)
  | _, .ex p => .ex :: encodeFormula p
  | _, .all p => .all :: encodeFormula p

end Encoding

namespace ComputabilityFoundation

/-- Ordinal of a token in the fixed fourteen-symbol alphabet. -/
def tokenToFin : Encoding.Token → Fin 14
  | .zero => 0
  | .var => 1
  | .indexStep => 2
  | .indexEnd => 3
  | .succ => 4
  | .add => 5
  | .eq => 6
  | .neg => 7
  | .conj => 8
  | .disj => 9
  | .imp => 10
  | .iff => 11
  | .ex => 12
  | .all => 13

/-- Invert the token numbering. -/
def tokenFromFin (i : Fin 14) : Encoding.Token :=
  match i.val with
  | 0 => .zero
  | 1 => .var
  | 2 => .indexStep
  | 3 => .indexEnd
  | 4 => .succ
  | 5 => .add
  | 6 => .eq
  | 7 => .neg
  | 8 => .conj
  | 9 => .disj
  | 10 => .imp
  | 11 => .iff
  | 12 => .ex
  | _ => .all

theorem tokenFromFin_toFin (t : Encoding.Token) :
    tokenFromFin (tokenToFin t) = t := by
  cases t <;> rfl

theorem tokenToFin_fromFin (i : Fin 14) :
    tokenToFin (tokenFromFin i) = i := by
  fin_cases i <;> rfl

/-- Bijection used to number tokens. -/
def tokenEquiv : Encoding.Token ≃ Fin 14 where
  toFun := tokenToFin
  invFun := tokenFromFin
  left_inv := tokenFromFin_toFin
  right_inv := tokenToFin_fromFin

/-- A fixed, finite coding; no truth predicate is built into this instance. -/
instance tokenPrimcodable : Primcodable Encoding.Token :=
  Primcodable.ofEquiv (Fin 14) tokenEquiv

/-- Natural-number coding of a list of tokens by the fixed encodable instance. -/
def pack (code : List Encoding.Token) : ℕ := Encodable.encode code

namespace YasuharaTruth

/-- Code of an original sentence. -/
def sentenceCode (f : Original.Syntax 0) : ℕ := pack (Encoding.encodeFormula f)

/-- Independent semantic specification; no checker occurs in this definition. -/
def TrueSentenceCode (code : ℕ) : Prop :=
  ∃ f : Original.Syntax 0, sentenceCode f = code ∧ Original.eval f emptyEnv

end YasuharaTruth
end ComputabilityFoundation

namespace Complexity

/-- Machine programs equipped with an input length and an exact time/space halting relation. -/
structure Model where
  Program : Type
  length : Sentence → ℕ
  /-- A terminating run: program, input, answer, exact time, peak space. -/
  halts : Program → Sentence → Bool → ℕ → ℕ → Prop

/-- A correct decider halts on every sentence and returns precisely its truth value. -/
def Correct (M : Model) (p : M.Program) : Prop :=
  (∀ f : Sentence, ∃ b time space, M.halts p f b time space) ∧
    (∀ (f : Sentence) (b : Bool) (time space : ℕ),
      M.halts p f b time space → (b = true ↔ TrueInN f))

/-- The paper's 2^(2^(c*n)), with real c>0 interpreted literally. -/
noncomputable def doubleExp (c : ℝ) (n : ℕ) : ℝ :=
  Real.rpow 2 (Real.rpow 2 (c * (n : ℝ)))

/-- A uniform positive exponent constant and exact-length worst cases beyond each correct decider's threshold. -/
def Theorem3Claim (M : Model) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ p : M.Program, Correct M p →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      ∃ f : Sentence, M.length f = n ∧
        ∀ (b : Bool) (time space : ℕ), M.halts p f b time space →
          doubleExp c n < (time : ℝ)

/-- Some correct decider has a halting run within the double exponential space bound on every sentence. -/
def Theorem4Claim (M : Model) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ p : M.Program, Correct M p ∧
    ∀ f : Sentence, ∃ (b : Bool) (time space : ℕ),
      M.halts p f b time space ∧ (space : ℝ) ≤ doubleExp c (M.length f)

namespace TapeMachine

/-- A word on the read-only input tape. -/
abbrev Word := List Encoding.Token

/-- Input tokens and the two endmarkers. -/
inductive InputSymbol where
  | leftEnd
  | token (v : Encoding.Token)
  | rightEnd
  deriving DecidableEq

/-- A single head displacement. -/
inductive Motion where
  | left | stay | right
  deriving DecidableEq

/-- One finite-control instruction on a binary-or-blank work tape. -/
inductive Action (q : Nat) where
  | halt (answer : Bool)
  | move (next : Fin q) (write : Option Bool) (inputMove workMove : Motion)

/-- A finite-state machine whose transition sees only the current state and scanned symbols. -/
structure Program where
  states : Nat
  start : Fin states
  transition : Fin states → InputSymbol → Option Bool → Action states

/-- Read a token or endmarker. -/
def scanInput (w : Word) (pos : Nat) : InputSymbol :=
  Nat.casesOn (motive := fun _ => InputSymbol) pos InputSymbol.leftEnd
    (fun i => Option.casesOn (motive := fun _ => InputSymbol) (w[i]?)
      InputSymbol.rightEnd InputSymbol.token)

/-- Move a head with saturation at the left boundary. -/
def shift (i : Nat) : Motion → Nat
  | .left => i-1
  | .stay => i
  | .right => i+1

/-- Machine state including a clock and the largest visited work position plus one. -/
structure Config (q : Nat) where
  control : Sum (Fin q) Bool
  inputPos : Nat
  workPos : Nat
  tape : Nat → Option Bool
  clock : Nat
  peak : Nat

/-- Start at both left boundaries with an empty work tape. -/
def initial (p : Program) : Config p.states :=
  ⟨.inl p.start,0,0,fun _ => none,0,1⟩

/-- Execute one instruction, counting the halt transition and the peak workspace. -/
def perform {q : Nat} (w : Word) (c : Config q) : Action q → Config q
  | .halt b => { c with control := .inr b, clock := c.clock+1 }
  | .move next symbol di dw =>
    let j := shift c.workPos dw
    { control := .inl next, inputPos := min (shift c.inputPos di) (w.length+1),
      workPos := j, tape := fun k => if k = c.workPos then symbol else c.tape k,
      clock := c.clock+1, peak := max c.peak (j+1) }

/-- Advance a running machine once; a halted state is absorbing. -/
def tick (p : Program) (w : Word) (c : Config p.states) : Config p.states :=
  match c.control with
  | .inr _ => c
  | .inl q => perform w c (p.transition q (scanInput w c.inputPos) (c.tape c.workPos))

/-- Configuration after a natural number of ticks. -/
def after (p : Program) (w : Word) (k : Nat) : Config p.states :=
  Nat.rec (motive := fun _ => Config p.states) (initial p)
    (fun _ previous => tick p w previous) k

/-- The clock requirement singles out the first halt even though terminal states are absorbing. -/
def Halts (p : Program) (w : Word) (b : Bool) (time space : Nat) : Prop :=
  let c := after p w time
  c.control = .inr b ∧ c.clock = time ∧ c.peak = space

/-- The tape input expands a working sentence to its original-language token sequence. -/
def inputWord (f : Sentence) : Word := Encoding.encodeFormula (Original.expand f)

/-- Concrete machine, input length and halting predicate for both bounds. -/
def model : Model where
  Program := Program
  length := fun f => (inputWord f).length
  halts := fun p f => Halts p (inputWord f)

end TapeMachine
end Complexity

namespace Essay

/-- Correctness of the Boolean checker on closed elementary formulas. -/
theorem theorem1 (e : Elementary 0) :
    e.check emptyEnv = true ↔ e.eval emptyEnv := by
  sorry

/-- A primitive recursive Boolean function recognizes exactly the codes of true original sentences. -/
theorem theorem2 :
    ∃ check : ℕ → Bool, Primrec check ∧
      ∀ k, check k = true ↔ ComputabilityFoundation.YasuharaTruth.TrueSentenceCode k := by
  sorry

/-- Every correct tape decider has exact-length inputs requiring doubly exponential time. -/
theorem theorem3 : Complexity.Theorem3Claim Complexity.TapeMachine.model := by
  sorry

/-- There exists a correct tape decider with a doubly exponential peak-workspace bound. -/
theorem theorem4 : Complexity.Theorem4Claim Complexity.TapeMachine.model := by
  sorry

end Essay
end YuTong.Presburger
