module

public import Mathlib

/-!
# Presburger's Theorem -- a Lean 4 translation of Yu Tong's paper

Source: `presburgers_theorem.tex`, transcribed from the scanned original.
Target: Lean 4 / Mathlib. See README.md for the exact scope and build status.

STATUS: SOURCE DRAFT; NOT RUN THROUGH LEAN IN THIS ENVIRONMENT.
There are no admitted proofs or added axioms in this file. However, this is
NOT a completed formal proof of the whole paper. In particular:

* Section 6 gives a generic conditional quantifier-elimination recursion.
* Section 6A now supplies `paperEliminator`, with algorithm and correctness
  proof scripts based on the paper's normalization and residue method.
* This construction has NOT been elaborated, compiled, or kernel checked.
* The remaining number-theory obligations and the complexity bounds are
  proposition definitions, not established theorems.
* The earlier finite-interval solver remains a separate special case.
* The new general decision function has no externally supplied eliminator,
  but remains unverified Lean source until its entire proof chain compiles.

The original paper contains statements that are false as printed. These are
retained as `Printed` definitions and accompanied by counterexamples. Their
corrected counterparts are identified explicitly. No inconsistency is assumed
in order to reproduce an incorrect statement.

The functions below use actual structural/finite evaluation. Classical
propositional reasoning is used only in proof scripts. In particular, no
classical decidability instance is substituted for an arithmetic algorithm.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

namespace YuTong.Presburger

/-! ## 1. Language, valuations, and the standard model (paper pp. 1--2) -/

abbrev Env (n : ℕ) := Fin n → ℕ

def emptyEnv : Env 0 := Fin.elim0

/-- Index zero denotes the most recently bound variable. -/
def push {n : ℕ} (x : ℕ) (ρ : Env n) : Env (n + 1) := Fin.cases x ρ

@[simp] theorem push_zero {n : ℕ} (x : ℕ) (ρ : Env n) : push x ρ 0 = x := rfl

@[simp] theorem push_succ {n : ℕ} (x : ℕ) (ρ : Env n) (i : Fin n) :
    push x ρ i.succ = ρ i := rfl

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

@[simp] theorem eval_numeral {n : ℕ} (k : ℕ) (ρ : Env n) :
    (numeral k).eval ρ = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [numeral, eval, ih]

@[simp] theorem eval_scale {n : ℕ} (k : ℕ) (t : Term n) (ρ : Env n) :
    (scale k t).eval ρ = k * t.eval ρ := by
  induction k with
  | zero => simp [scale, eval]
  | succ k ih => simp [scale, eval, ih, Nat.succ_mul]

def rename {n m : ℕ} (f : Fin n → Fin m) : Term n → Term m
  | .zero => .zero
  | .var i => .var (f i)
  | .succ t => .succ (rename f t)
  | .add s t => .add (rename f s) (rename f t)

theorem eval_rename {n m : ℕ} (f : Fin n → Fin m) (t : Term n) (ρ : Env m) :
    (rename f t).eval ρ = t.eval (fun i => ρ (f i)) := by
  induction t with
  | zero => rfl
  | var i => rfl
  | succ t ih => simp [rename, eval, ih]
  | add s t ihs iht => simp [rename, eval, ihs, iht]

end Term

/-- Remainder equality; for positive modulus this is ordinary congruence.
At modulus zero this total definition reduces to equality. -/
def Cong (n a b : ℕ) : Prop := a % n = b % n

instance congruenceDecidable (n a b : ℕ) : Decidable (Cong n a b) :=
  inferInstanceAs (Decidable (a % n = b % n))

inductive Atom (n : ℕ) where
  | eq : Term n → Term n → Atom n
  | lt : Term n → Term n → Atom n
  | cong : (modulus : ℕ) → (positive : 0 < modulus) → Term n → Term n → Atom n

namespace Atom

def eval {n : ℕ} : Atom n → Env n → Prop
  | .eq s t, ρ => s.eval ρ = t.eval ρ
  | .lt s t, ρ => s.eval ρ < t.eval ρ
  | .cong k _ s t, ρ => Cong k (s.eval ρ) (t.eval ρ)

/-- An auxiliary size in the expanded atomic language, not a claimed
byte-for-byte encoding of the paper's original first-order language. -/
def symbolLength {n : ℕ} : Atom n → ℕ
  | .eq s t => 1 + s.symbolLength + t.symbolLength
  | .lt s t => 1 + s.symbolLength + t.symbolLength
  | .cong k _ s t => k + 2 + s.symbolLength + t.symbolLength

def evalDecidable {n : ℕ} (a : Atom n) (ρ : Env n) : Decidable (a.eval ρ) :=
  Atom.casesOn (motive := fun b => Decidable (b.eval ρ)) a
    (fun s t => inferInstanceAs (Decidable (s.eval ρ = t.eval ρ)))
    (fun s t => inferInstanceAs (Decidable (s.eval ρ < t.eval ρ)))
    (fun k _ s t => congruenceDecidable k (s.eval ρ) (t.eval ρ))

end Atom

/-- Positive elementary syntax, extended with equality atoms.
The paper's elementary atoms use less-than and congruence. The later
`Paper.atomElementary` translates equality into inequalities. The datatype
itself still permits equality; `paperElementary_shape` states the narrower
output-shape invariant explicitly. All proof scripts remain uncompiled. -/
inductive Elementary (n : ℕ) where
  | atom : Atom n → Elementary n
  | conj : Elementary n → Elementary n → Elementary n
  | disj : Elementary n → Elementary n → Elementary n

namespace Elementary

/-- The historical elementary grammar excludes equality atoms. -/
def PaperSyntax {n : ℕ} : Elementary n → Prop
  | .atom (.eq _ _) => False
  | .atom (.lt _ _) => True
  | .atom (.cong _ _ _ _) => True
  | .conj p q => PaperSyntax p ∧ PaperSyntax q
  | .disj p q => PaperSyntax p ∧ PaperSyntax q

def eval {n : ℕ} : Elementary n → Env n → Prop
  | .atom a, ρ => a.eval ρ
  | .conj p q, ρ => p.eval ρ ∧ q.eval ρ
  | .disj p q, ρ => p.eval ρ ∨ q.eval ρ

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

def check {n : ℕ} (e : Elementary n) (ρ : Env n) : Bool :=
  @decide (e.eval ρ) (evalDecidable e ρ)

theorem check_correct {n : ℕ} (e : Elementary n) (ρ : Env n) :
    check e ρ = true ↔ e.eval ρ := by
  let _ := evalDecidable e ρ
  simp [check]

end Elementary

/-- Theorem 1: a constructive decision procedure on closed elementary syntax. -/
def theorem1_decide (e : Elementary 0) : Decidable (e.eval emptyEnv) :=
  e.evalDecidable emptyEnv

theorem theorem1_correct (e : Elementary 0) :
    e.check emptyEnv = true ↔ e.eval emptyEnv := e.check_correct emptyEnv

/-! ## 2. General syntax and equivalence (paper pp. 2--4) -/

/-- Boolean combinations of atoms, used as the elimination target.
This is slightly larger than `Elementary`: it also has negation and constants.
Returning a QF does not yet certify conversion to the paper's positive normal form. -/
inductive QF (n : ℕ) where
  | atom : Atom n → QF n
  | top : QF n
  | bot : QF n
  | neg : QF n → QF n
  | conj : QF n → QF n → QF n
  | disj : QF n → QF n → QF n

namespace QF

def eval {n : ℕ} : QF n → Env n → Prop
  | .atom a, ρ => a.eval ρ
  | .top, _ => True
  | .bot, _ => False
  | .neg p, ρ => ¬ p.eval ρ
  | .conj p q, ρ => p.eval ρ ∧ q.eval ρ
  | .disj p q, ρ => p.eval ρ ∨ q.eval ρ

def evalDecidable {n : ℕ} : (q : QF n) → (ρ : Env n) → Decidable (q.eval ρ)
  | .atom a, ρ => a.evalDecidable ρ
  | .top, _ => isTrue True.intro
  | .bot, _ => isFalse (fun h => h)
  | .neg p, ρ => by
    letI := evalDecidable p ρ
    exact inferInstanceAs (Decidable (¬ p.eval ρ))
  | .conj p q, ρ => by
    letI := evalDecidable p ρ
    letI := evalDecidable q ρ
    exact inferInstanceAs (Decidable (p.eval ρ ∧ q.eval ρ))
  | .disj p q, ρ => by
    letI := evalDecidable p ρ
    letI := evalDecidable q ρ
    exact inferInstanceAs (Decidable (p.eval ρ ∨ q.eval ρ))

def check {n : ℕ} (q : QF n) (ρ : Env n) : Bool :=
  @decide (q.eval ρ) (q.evalDecidable ρ)

theorem check_correct {n : ℕ} (q : QF n) (ρ : Env n) :
    q.check ρ = true ↔ q.eval ρ := by
  let _ := q.evalDecidable ρ
  simp [check]

end QF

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

def quantifierCount : {n : ℕ} → Formula n → ℕ
  | _, .atom _ => 0
  | _, .top => 0
  | _, .bot => 0
  | _, .neg p => p.quantifierCount
  | _, .conj p q => p.quantifierCount + q.quantifierCount
  | _, .disj p q => p.quantifierCount + q.quantifierCount
  | _, .imp p q => p.quantifierCount + q.quantifierCount
  | _, .iff p q => p.quantifierCount + q.quantifierCount
  | _, .ex p => 1 + p.quantifierCount
  | _, .all p => 1 + p.quantifierCount

def symbolLength : {n : ℕ} → Formula n → ℕ
  | _, .atom a => a.symbolLength
  | _, .top => 1
  | _, .bot => 1
  | _, .neg p => 1 + p.symbolLength
  | _, .conj p q => 1 + p.symbolLength + q.symbolLength
  | _, .disj p q => 1 + p.symbolLength + q.symbolLength
  | _, .imp p q => 1 + p.symbolLength + q.symbolLength
  | _, .iff p q => 1 + p.symbolLength + q.symbolLength
  | _, .ex p => 1 + p.symbolLength
  | _, .all p => 1 + p.symbolLength

def Equiv {n : ℕ} (p q : Formula n) : Prop := ∀ ρ, p.eval ρ ↔ q.eval ρ

theorem equiv_refl {n : ℕ} (p : Formula n) : Equiv p p := fun _ => Iff.rfl

theorem equiv_symm {n : ℕ} {p q : Formula n} (h : Equiv p q) : Equiv q p :=
  fun ρ => (h ρ).symm

theorem equiv_trans {n : ℕ} {p q r : Formula n}
    (h : Equiv p q) (k : Equiv q r) : Equiv p r := fun ρ => (h ρ).trans (k ρ)

theorem neg_congr {n : ℕ} {p q : Formula n} (h : Equiv p q) :
    Equiv (.neg p) (.neg q) := fun ρ => not_congr (h ρ)

theorem conj_congr {n : ℕ} {p p' q q' : Formula n}
    (h : Equiv p p') (k : Equiv q q') : Equiv (.conj p q) (.conj p' q') :=
  fun ρ => and_congr (h ρ) (k ρ)

theorem disj_congr {n : ℕ} {p p' q q' : Formula n}
    (h : Equiv p p') (k : Equiv q q') : Equiv (.disj p q) (.disj p' q') :=
  fun ρ => or_congr (h ρ) (k ρ)

theorem imp_congr {n : ℕ} {p p' q q' : Formula n}
    (h : Equiv p p') (k : Equiv q q') : Equiv (.imp p q) (.imp p' q') := by
  intro ρ
  have hp := h ρ
  have hq := k ρ
  change (p.eval ρ → q.eval ρ) ↔ (p'.eval ρ → q'.eval ρ)
  tauto

theorem iff_congr {n : ℕ} {p p' q q' : Formula n}
    (h : Equiv p p') (k : Equiv q q') : Equiv (.iff p q) (.iff p' q') := by
  intro ρ
  have hp := h ρ
  have hq := k ρ
  change (p.eval ρ ↔ q.eval ρ) ↔ (p'.eval ρ ↔ q'.eval ρ)
  tauto

theorem ex_congr {n : ℕ} {p q : Formula (n + 1)} (h : Equiv p q) :
    Equiv (.ex p) (.ex q) := fun ρ => exists_congr (fun x => h (push x ρ))

theorem all_congr {n : ℕ} {p q : Formula (n + 1)} (h : Equiv p q) :
    Equiv (.all p) (.all q) := fun ρ => forall_congr' (fun x => h (push x ρ))

end Formula

abbrev Sentence := Formula 0
def TrueInN (f : Sentence) : Prop := f.eval emptyEnv

/-- A formula context with one hole; the indices prevent capture/scope errors. -/
inductive Context : ℕ → ℕ → Type where
  | hole {n : ℕ} : Context n n
  | neg {n m : ℕ} : Context n m → Context n m
  | conjLeft {n m : ℕ} : Context n m → Formula n → Context n m
  | conjRight {n m : ℕ} : Formula n → Context n m → Context n m
  | disjLeft {n m : ℕ} : Context n m → Formula n → Context n m
  | disjRight {n m : ℕ} : Formula n → Context n m → Context n m
  | impLeft {n m : ℕ} : Context n m → Formula n → Context n m
  | impRight {n m : ℕ} : Formula n → Context n m → Context n m
  | iffLeft {n m : ℕ} : Context n m → Formula n → Context n m
  | iffRight {n m : ℕ} : Formula n → Context n m → Context n m
  | ex {n m : ℕ} : Context (n + 1) m → Context n m
  | all {n m : ℕ} : Context (n + 1) m → Context n m

namespace Context

def plug : {n m : ℕ} → Context n m → Formula m → Formula n
  | _, _, .hole, p => p
  | _, _, .neg c, p => .neg (c.plug p)
  | _, _, .conjLeft c q, p => .conj (c.plug p) q
  | _, _, .conjRight q c, p => .conj q (c.plug p)
  | _, _, .disjLeft c q, p => .disj (c.plug p) q
  | _, _, .disjRight q c, p => .disj q (c.plug p)
  | _, _, .impLeft c q, p => .imp (c.plug p) q
  | _, _, .impRight q c, p => .imp q (c.plug p)
  | _, _, .iffLeft c q, p => .iff (c.plug p) q
  | _, _, .iffRight q c, p => .iff q (c.plug p)
  | _, _, .ex c, p => .ex (c.plug p)
  | _, _, .all c, p => .all (c.plug p)

/-- Fact 1, with its occurrence mismatch corrected. This includes arbitrary
prefixes of existential/universal quantifiers, as required by Lemma 1. -/
theorem preserves_equiv : {n m : ℕ} → (c : Context n m) →
    {p q : Formula m} → Formula.Equiv p q → Formula.Equiv (c.plug p) (c.plug q)
  | _, _, .hole, _, _, h => h
  | _, _, .neg c, _, _, h => Formula.neg_congr (preserves_equiv c h)
  | _, _, .conjLeft c r, _, _, h =>
    Formula.conj_congr (preserves_equiv c h) (Formula.equiv_refl r)
  | _, _, .conjRight r c, _, _, h =>
    Formula.conj_congr (Formula.equiv_refl r) (preserves_equiv c h)
  | _, _, .disjLeft c r, _, _, h =>
    Formula.disj_congr (preserves_equiv c h) (Formula.equiv_refl r)
  | _, _, .disjRight r c, _, _, h =>
    Formula.disj_congr (Formula.equiv_refl r) (preserves_equiv c h)
  | _, _, .impLeft c r, _, _, h =>
    Formula.imp_congr (preserves_equiv c h) (Formula.equiv_refl r)
  | _, _, .impRight r c, _, _, h =>
    Formula.imp_congr (Formula.equiv_refl r) (preserves_equiv c h)
  | _, _, .iffLeft c r, _, _, h =>
    Formula.iff_congr (preserves_equiv c h) (Formula.equiv_refl r)
  | _, _, .iffRight r c, _, _, h =>
    Formula.iff_congr (Formula.equiv_refl r) (preserves_equiv c h)
  | _, _, .ex c, _, _, h => Formula.ex_congr (preserves_equiv c h)
  | _, _, .all c, _, _, h => Formula.all_congr (preserves_equiv c h)

end Context

/-! ## 3. Arithmetic facts and outstanding number-theory obligations -/

theorem fact2 {k m n : ℕ} (hcop : Nat.Coprime k m) (h : k ∣ m * n) : k ∣ n :=
  hcop.dvd_of_dvd_mul_left h

theorem fact3 (m n : ℕ) : Nat.lcm m n = m * n / Nat.gcd m n :=
  by rfl

/-- Integer differences avoid truncated natural subtraction in number theory. -/
def IntCong (n a b : ℤ) : Prop := n ∣ a - b

/-- Fact 4, with natural quantities embedded in the integers.
For n > 0 the printed n-1 has exactly this integer value. -/
theorem fact4 (n k x m m' : ℤ) :
    IntCong n (k * x + m) m' ↔ IntCong n (k * x) (m' + (n - 1) * m) := by
  have hmul : n ∣ n * m := ⟨m, rfl⟩
  constructor
  · intro h
    unfold IntCong at h ⊢
    have heq : k * x - (m' + (n - 1) * m) = (k * x + m - m') - n * m := by ring
    rw [heq]
    exact dvd_sub h hmul
  · intro h
    unfold IntCong at h ⊢
    have heq : k * x + m - m' = (k * x - (m' + (n - 1) * m)) + n * m := by ring
    rw [heq]
    exact dvd_add h hmul

/-- Lemma 3. Integer subtraction removes the need for k₂ > k₁ in this version. -/
theorem lemma3 (n k₁ k₂ x m₁ m₂ m₁' m₂' : ℤ) :
    (IntCong n (k₁ * x + m₁) m₁' ∧ IntCong n (k₂ * x + m₂) m₂') ↔
    (IntCong n (k₁ * x + m₁) m₁' ∧
      IntCong n ((k₂ - k₁) * x + m₂ + m₁') (m₂' + m₁)) := by
  have heq : (k₂ - k₁) * x + m₂ + m₁' - (m₂' + m₁) =
      (k₂ * x + m₂ - m₂') - (k₁ * x + m₁ - m₁') := by ring
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, ?_⟩
    unfold IntCong at h₁ h₂ ⊢
    rw [heq]
    exact dvd_sub h₂ h₁
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, ?_⟩
    unfold IntCong at h₁ h₂ ⊢
    rw [heq] at h₂
    have heq' : k₂ * x + m₂ - m₂' =
        ((k₂ * x + m₂ - m₂') - (k₁ * x + m₁ - m₁')) +
          (k₁ * x + m₁ - m₁') := by ring
    rw [heq']
    exact dvd_add h₂ h₁

/-- Fact 6 with consistent primes, by setting the two coefficients equal. -/
theorem fact6 (n k x m₁ m₂ m₁' m₂' : ℤ) :
    (IntCong n (k * x + m₁) m₁' ∧ IntCong n (k * x + m₂) m₂') ↔
    (IntCong n (k * x + m₁) m₁' ∧ IntCong n (m₂ + m₁') (m₂' + m₁)) := by
  simpa using lemma3 n k k x m₁ m₂ m₁' m₂'

/-- Unproved specification of the lcm-based congruence lifting (Lemma 2). -/
def Lemma2Obligation : Prop :=
  ∀ n₁ n₂ k₁ k₂ m₁ m₂ h : ℕ, 0 < n₁ → 0 < n₂ →
    let g := Nat.gcd n₁ n₂
    let n := Nat.lcm n₁ n₂
    (Cong n₁ (k₁ * h) m₁ ∧ Cong n₂ (k₂ * h) m₂) ↔
    (Cong n ((n₂ / g) * k₁ * h) ((n₂ / g) * m₁) ∧
      Cong n ((n₁ / g) * k₂ * h) ((n₁ / g) * m₂))

/-- Fact 5 needs coefficient reduction as well as moving constants.
The paper's reference to Fact 4 alone does not supply that reduction. -/
def Fact5Obligation : Prop :=
  ∀ n k₁ k₂ m₁ m₂ : ℕ, 0 < n →
    ∃ k u₁ u₂ v₁ v₂ : ℕ, ∀ x : ℕ,
      (Cong n (k₁ * x) m₁ ∧ Cong n (k₂ * x) m₂) ↔
      (Cong n (k * x + u₁) v₁ ∧ Cong n (k * x + u₂) v₂)

/-- Integer, not natural, witnesses are required in Fact 7. -/
def Fact7Obligation : Prop :=
  ∀ k n m : ℕ,
    (∃ x y : ℤ, (k : ℤ) * x + (n : ℤ) * y = (m : ℤ)) ↔ Nat.gcd k n ∣ m

def Fact8Obligation : Prop :=
  ∀ k n m : ℕ, 0 < n →
    (∃ x : ℕ, Cong n (k * x) m) ↔ Nat.gcd k n ∣ m

/-! ## 4. Elementary replacements and mistakes in the printed proof -/

namespace Printed

def strictLess (s t : ℕ) : Prop := ∃ x : ℕ, s + x = t

theorem strictLess_is_le (s t : ℕ) : strictLess s t ↔ s ≤ t := by
  unfold strictLess
  constructor
  · rintro ⟨x, h⟩
    omega
  · intro h
    exact ⟨t - s, by omega⟩

theorem strictLess_counterexample : strictLess 0 0 ∧ ¬ (0 < (0 : ℕ)) := by
  exact ⟨⟨0, rfl⟩, by decide⟩

/-- Step 2(b), literally as printed, drops r in the m>n branch. -/
theorem step2b_counterexample :
    ¬ (2 * 1 + 5 < 1 * 1 + 2 ↔ (2 - 1) * 1 < (2 : ℕ)) := by decide

/-- Formula (3), with both its printed q and its printed s+j<t. -/
def step8 (n m r s t q : ℕ) : Prop :=
  (r < s ∧ s + m < t) ∨
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧ s < r + 1 ∧ s + j < t ∧ Cong n (r + j) (s + m)

/-- The error persists even if the undefined q is set equal to n. -/
theorem step8_counterexample :
    step8 2 0 5 0 6 2 ∧
      ¬ (∃ x : ℕ, Cong 2 x 0 ∧ 5 < x + 0 ∧ x + 0 < 6) := by
  constructor
  · exact Or.inr ⟨1, by decide, by decide, by decide, by decide, by decide⟩
  · rintro ⟨x, _, hlow, hupp⟩
    omega

/-- Conjoining x≤b under a universal quantifier is not bounded universal
quantification. The complexity paragraph uses this invalid form as printed. -/
theorem universal_bound_counterexample (b : ℕ) :
    (∀ _x : ℕ, True) ∧ ¬ (∀ x : ℕ, True ∧ x ≤ b) := by
  constructor
  · intro _x
    trivial
  · intro h
    have hbad := (h (b + 1)).2
    omega

end Printed

/-- Correct strict inequality abbreviation: a successor is necessary. -/
theorem strictLess_correct (s t : ℕ) : (∃ x : ℕ, s + (x + 1) = t) ↔ s < t := by
  constructor
  · rintro ⟨x, h⟩
    omega
  · intro h
    exact ⟨t - s - 1, by omega⟩

theorem step1_eq (r s : ℕ) : r = s ↔ r < s + 1 ∧ s < r + 1 := by omega
theorem step1_ne (r s : ℕ) : r ≠ s ↔ r < s ∨ s < r := by omega
theorem step1_not_lt (r s : ℕ) : ¬ r < s ↔ s < r + 1 := by omega

/-- A common coefficient cancels even when it is supplied as an opaque term. -/
theorem step2_cancel (k x r s : ℕ) : k * x + r < k * x + s ↔ r < s := by omega

/-- Correct version of Step 2(b), retaining r. -/
theorem step2_greater (m n x r s : ℕ) (h : n ≤ m) :
    m * x + r < n * x + s ↔ (m - n) * x + r < s := by
  have heq : m * x = (m - n) * x + n * x := by
    calc
      m * x = ((m - n) + n) * x := by rw [Nat.sub_add_cancel h]
      _ = (m - n) * x + n * x := by ring
  rw [heq]
  omega

/-- The other branch of Step 2(b) must retain s and use m≤n. -/
theorem step2_less (m n x r s : ℕ) (h : m ≤ n) :
    m * x + r < n * x + s ↔ r < (n - m) * x + s := by
  have heq : n * x = (n - m) * x + m * x := by
    calc
      n * x = ((n - m) + m) * x := by rw [Nat.sub_add_cancel h]
      _ = (n - m) * x + m * x := by ring
  rw [heq]
  omega

/-- Step 5: independent conditions are retained outside each existential. -/
theorem step5_independent_guard (G : Prop) (B : ℕ → Prop) :
    (∃ x : ℕ, G ∧ B x) ↔ G ∧ ∃ x : ℕ, B x := by
  constructor
  · rintro ⟨x, hG, hB⟩
    exact ⟨hG, x, hB⟩
  · rintro ⟨hG, x, hB⟩
    exact ⟨x, hG, hB⟩

/-- Step 7: replacing L*x by y retains the image condition L∣y.
This logical identity is valid even for L=0; cancellation needs positivity. -/
theorem step7_change_variable (L : ℕ) (B : ℕ → Prop) :
    (∃ x : ℕ, B (L * x)) ↔ ∃ y : ℕ, L ∣ y ∧ B y := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨L * x, ⟨x, rfl⟩, hx⟩
  · rintro ⟨y, ⟨x, hx⟩, hy⟩
    exact ⟨x, by simpa only [hx] using hy⟩

/-- A literal unguarded renaming can create a witness in the wrong image. -/
theorem step7_image_counterexample :
    (∃ y : ℕ, Cong 3 y 1 ∧ 0 < y ∧ y < 2) ∧
      ¬ (∃ x : ℕ, Cong 3 (2 * x) 1 ∧ 0 < 2 * x ∧ 2 * x < 2) := by
  constructor
  · exact ⟨1, by decide, by decide, by decide⟩
  · rintro ⟨x, _, hlo, hhi⟩
    omega

theorem step6_upper (k s t : ℕ) : (∃ x : ℕ, k * x + s < t) ↔ s < t := by
  constructor
  · rintro ⟨x, h⟩
    omega
  · intro h
    exact ⟨0, by simpa using h⟩

/-- The unbounded lower-only branch needs k>0. -/
theorem step6_lower (k r s : ℕ) (hk : 0 < k) : ∃ x : ℕ, r < k * x + s := by
  refine ⟨r + 1, ?_⟩
  have hmul : r + 1 ≤ k * (r + 1) := by
    calc
      r + 1 = 1 * (r + 1) := by simp
      _ ≤ k * (r + 1) := Nat.mul_le_mul_right (r + 1) hk
  omega

theorem step6_unit_interval (r s t : ℕ) :
    (∃ x : ℕ, r < x + s ∧ x + s < t) ↔ r + 1 < t ∧ s < t := by
  constructor
  · rintro ⟨x, hlow, hupp⟩
    omega
  · rintro ⟨hr, hs⟩
    by_cases h : r < s
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨r + 1 - s, by omega, by omega⟩

/-! ## 5. A corrected Step 8 and an executable finite-interval solver -/

def Normal (n m r s t : ℕ) : Prop :=
  ∃ x : ℕ, Nat.ModEq n x m ∧ r < x + s ∧ x + s < t

/-- A finite disjunction: j : Fin n stands for offsets 1,...,n.
Corrections to the scan: q becomes n, and s+j<t becomes r+j<t.
The hypotheses n>0 and m<n are explicit in the correctness theorem. -/
def correctedStep8 (n m r s t : ℕ) : Prop :=
  (r < s ∧ s + m < t) ∨
    (s ≤ r ∧ ∃ j : Fin n,
      r + (j.val + 1) < t ∧ Nat.ModEq n (r + (j.val + 1)) (s + m))

theorem step8_correct (n m r s t : ℕ) (hn : 0 < n) (hm : m < n) :
    Normal n m r s t ↔ correctedStep8 n m r s t := by
  constructor
  · rintro ⟨x, hcong, hlow, hupp⟩
    by_cases hrs : r < s
    · apply Or.inl
      have hmx : m ≤ x := by
        have hxmod : x % n ≤ x := Nat.mod_le x n
        have hmzero : m % n = m := Nat.mod_eq_of_lt hm
        change x % n = m % n at hcong
        omega
      exact ⟨hrs, by omega⟩
    · apply Or.inr
      have hsr : s ≤ r := by omega
      let d := x + s - r - 1
      have hd : d + r + 1 = x + s := by dsimp [d]; omega
      have hmodlt : d % n < n := Nat.mod_lt d hn
      have hdiv : d % n + n * (d / n) = d := Nat.mod_add_div d n
      let j : Fin n := ⟨d % n, hmodlt⟩
      have hj : j.val = d % n := rfl
      have hdecomp : x + s = (r + (j.val + 1)) + n * (d / n) := by omega
      have hupper : r + (j.val + 1) < t := by omega
      have hmod : Nat.ModEq n (r + (j.val + 1)) (x + s) := by
        change (r + (j.val + 1)) % n = (x + s) % n
        rw [hdecomp]
        simp [Nat.add_mod]
      have hxs : Nat.ModEq n (x + s) (s + m) := by
        simpa only [Nat.add_comm m s] using hcong.add_right s
      exact ⟨hsr, j, hupper, hmod.trans hxs⟩
  · intro h
    rcases h with hfirst | hsecond
    · rcases hfirst with ⟨hrs, hupper⟩
      exact ⟨m, Nat.ModEq.refl m, by omega, by omega⟩
    · rcases hsecond with ⟨hsr, j, hupper, hmod⟩
      let x := r + (j.val + 1) - s
      have hxadd : x + s = r + (j.val + 1) := by dsimp [x]; omega
      have hadd : Nat.ModEq n (x + s) (m + s) := by
        simpa only [hxadd, Nat.add_comm m s] using hmod
      have hcong : Nat.ModEq n x m :=
        Nat.ModEq.add_right_cancel (Nat.ModEq.refl s) hadd
      exact ⟨x, hcong, by omega, by omega⟩

/-- Decides the corrected normal shape by checking at most n residue offsets.
This is not a solver for arbitrary quantified first-order formulas. -/
def normalDecidable (n m r s t : ℕ) (hn : 0 < n) (hm : m < n) :
    Decidable (Normal n m r s t) :=
  match (show Decidable (correctedStep8 n m r s t) from by
      unfold correctedStep8
      infer_instance) with
  | isTrue h => isTrue ((step8_correct n m r s t hn hm).mpr h)
  | isFalse h => isFalse (fun hx => h ((step8_correct n m r s t hn hm).mp hx))

def checkNormal (n m r s t : ℕ) (hn : 0 < n) (hm : m < n) : Bool :=
  @decide (Normal n m r s t) (normalDecidable n m r s t hn hm)

theorem checkNormal_correct (n m r s t : ℕ) (hn : 0 < n) (hm : m < n) :
    checkNormal n m r s t hn hm = true ↔ Normal n m r s t := by
  let _ := normalDecidable n m r s t hn hm
  simp [checkNormal]

/-- A second finite reduction, valid even without the residue-normalization
hypothesis m<n: the upper bound forces every possible witness below t. -/
theorem normal_iff_finite (n m r s t : ℕ) :
    Normal n m r s t ↔
      ∃ x : Fin t, Nat.ModEq n x.val m ∧ r < x.val + s ∧ x.val + s < t := by
  constructor
  · rintro ⟨x, hc, hl, hu⟩
    have hx : x < t := by omega
    exact ⟨⟨x, hx⟩, hc, hl, hu⟩
  · rintro ⟨x, hc, hl, hu⟩
    exact ⟨x.val, hc, hl, hu⟩

/-! ## 6. Generic recursive reduction

This interface packages one-variable elimination and semantic preservation.
The special-case solver in section 5 alone does not implement it. Section 6A
now gives a concrete candidate construction, `paperEliminator`, with explicit
normalization, residue handling, image constraints and correctness scripts.
No instance or value of this structure is postulated as an axiom.
-/

structure ExistentialEliminator where
  eliminate : {n : ℕ} → QF (n + 1) → QF n
  correct : ∀ {n : ℕ} (q : QF (n + 1)) (ρ : Env n),
    (eliminate q).eval ρ ↔ ∃ x : ℕ, q.eval (push x ρ)

namespace ExistentialEliminator

/-- All quantifiers are eliminated recursively IF a one-variable eliminator
with its correctness proof is supplied. Universal quantifiers use not-exists-not. -/
def toQF (E : ExistentialEliminator) : {n : ℕ} → Formula n → QF n
  | _, .atom a => .atom a
  | _, .top => .top
  | _, .bot => .bot
  | _, .neg p => .neg (toQF E p)
  | _, .conj p q => .conj (toQF E p) (toQF E q)
  | _, .disj p q => .disj (toQF E p) (toQF E q)
  | _, .imp p q => .disj (.neg (toQF E p)) (toQF E q)
  | _, .iff p q =>
    .disj (.conj (toQF E p) (toQF E q))
      (.conj (.neg (toQF E p)) (.neg (toQF E q)))
  | _, .ex p => E.eliminate (toQF E p)
  | _, .all p => .neg (E.eliminate (.neg (toQF E p)))

theorem toQF_correct (E : ExistentialEliminator) :
    {n : ℕ} → (f : Formula n) → (ρ : Env n) →
      f.eval ρ ↔ (toQF E f).eval ρ
  | _, .atom _, _ => Iff.rfl
  | _, .top, _ => Iff.rfl
  | _, .bot, _ => Iff.rfl
  | _, .neg p, ρ => not_congr (toQF_correct E p ρ)
  | _, .conj p q, ρ => and_congr (toQF_correct E p ρ) (toQF_correct E q ρ)
  | _, .disj p q, ρ => or_congr (toQF_correct E p ρ) (toQF_correct E q ρ)
  | _, .imp p q, ρ => by
    classical
    have hp := toQF_correct E p ρ
    have hq := toQF_correct E q ρ
    change (p.eval ρ → q.eval ρ) ↔ (¬ (toQF E p).eval ρ ∨ (toQF E q).eval ρ)
    tauto
  | _, .iff p q, ρ => by
    classical
    have hp := toQF_correct E p ρ
    have hq := toQF_correct E q ρ
    change (p.eval ρ ↔ q.eval ρ) ↔
      (((toQF E p).eval ρ ∧ (toQF E q).eval ρ) ∨
        (¬ (toQF E p).eval ρ ∧ ¬ (toQF E q).eval ρ))
    tauto
  | _, .ex p, ρ => by
    change (∃ x, p.eval (push x ρ)) ↔ (E.eliminate (toQF E p)).eval ρ
    rw [E.correct]
    exact exists_congr (fun x => toQF_correct E p (push x ρ))
  | _, .all p, ρ => by
    classical
    change (∀ x, p.eval (push x ρ)) ↔ ¬ (E.eliminate (.neg (toQF E p))).eval ρ
    rw [E.correct]
    change (∀ x, p.eval (push x ρ)) ↔ ¬ ∃ x, ¬ (toQF E p).eval (push x ρ)
    constructor
    · intro h hx
      rcases hx with ⟨x, hx⟩
      exact hx ((toQF_correct E p (push x ρ)).mp (h x))
    · intro h x
      by_contra hx
      apply h
      refine ⟨x, ?_⟩
      intro hq
      exact hx ((toQF_correct E p (push x ρ)).mpr hq)

/-- Generic conditional construction for Theorem 2. Section 6A supplies E in
`paperDecideSentence`; that source-level implementation is still uncompiled. -/
def decideSentence (E : ExistentialEliminator) (f : Sentence) : Decidable (TrueInN f) :=
  match (E.toQF f).evalDecidable emptyEnv with
  | isTrue h => isTrue ((E.toQF_correct f emptyEnv).mpr h)
  | isFalse h => isFalse (fun hf => h ((E.toQF_correct f emptyEnv).mp hf))

def checkSentence (E : ExistentialEliminator) (f : Sentence) : Bool :=
  @decide (TrueInN f) (E.decideSentence f)

theorem checkSentence_correct (E : ExistentialEliminator) (f : Sentence) :
    E.checkSentence f = true ↔ TrueInN f := by
  let _ := E.decideSentence f
  simp [checkSentence]

end ExistentialEliminator

/-! ## 6A. A construction from the paper's normalization and residue steps

This is proof SOURCE, not a compiled or kernel-checked result.
`Paper` makes the algorithm behind `ExistentialEliminator` explicit.
The paper's common-modulus/solvability shortcut is implemented by finite residue
enumeration, already used in step 2(c). Products are used as common multiples;
they need not be least common multiples. See PAPER_CONSTRUCTION.md.
-/

namespace Paper

/-! Finite Boolean combinations, including the empty cases. -/

def allQF {n : ℕ} : List (QF n) → QF n
  | [] => .top
  | q :: qs => .conj q (allQF qs)

def anyQF {n : ℕ} : List (QF n) → QF n
  | [] => .bot
  | q :: qs => .disj q (anyQF qs)

@[simp] theorem allQF_correct {n : ℕ} (qs : List (QF n)) (ρ : Env n) :
    (allQF qs).eval ρ ↔ ∀ q ∈ qs, q.eval ρ := by
  induction qs with
  | nil => simp [allQF, QF.eval]
  | cons q qs ih => simp [allQF, QF.eval, ih]

@[simp] theorem anyQF_correct {n : ℕ} (qs : List (QF n)) (ρ : Env n) :
    (anyQF qs).eval ρ ↔ ∃ q ∈ qs, q.eval ρ := by
  induction qs with
  | nil => simp [anyQF, QF.eval]
  | cons q qs ih => simp [anyQF, QF.eval, ih]

/-! Step 2(a): separate the eliminated variable from a term. -/

structure Linear (n : ℕ) where
  coefficient : ℕ
  rest : Term n

namespace Linear

def value {n : ℕ} (a : Linear n) (x : ℕ) (ρ : Env n) : ℕ :=
  a.coefficient * x + a.rest.eval ρ

def specializeTerm {n : ℕ} (a : Linear n) (r : ℕ) : Term n :=
  .add (Term.scale a.coefficient (Term.numeral r)) a.rest

def plusOne {n : ℕ} (a : Linear n) : Linear n :=
  ⟨a.coefficient, .succ a.rest⟩

@[simp] theorem at_correct {n : ℕ} (a : Linear n) (r : ℕ) (ρ : Env n) :
    (a.specializeTerm r).eval ρ = a.value r ρ := by
  simp [specializeTerm, value, Term.eval]

@[simp] theorem plusOne_correct {n : ℕ} (a : Linear n) (x : ℕ) (ρ : Env n) :
    a.plusOne.value x ρ = a.value x ρ + 1 := by
  simp [plusOne, value, Term.eval]
  omega

end Linear

def linearize {n : ℕ} : Term (n + 1) → Linear n
  | .zero => ⟨0, .zero⟩
  | .var i => Fin.cases ⟨1, .zero⟩ (fun j => ⟨0, .var j⟩) i
  | .succ t => (linearize t).plusOne
  | .add s t =>
    ⟨(linearize s).coefficient + (linearize t).coefficient,
      .add (linearize s).rest (linearize t).rest⟩

@[simp] theorem linearize_correct {n : ℕ} (t : Term (n + 1)) (x : ℕ) (ρ : Env n) :
    (linearize t).value x ρ = t.eval (push x ρ) := by
  induction t with
  | zero => simp [linearize, Linear.value, Term.eval]
  | var i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [linearize, Linear.value, Term.eval]
    · simp [linearize, Linear.value, Term.eval]
  | succ t ih =>
    change (linearize t).plusOne.value x ρ = t.eval (push x ρ) + 1
    exact (Linear.plusOne_correct (linearize t) x ρ).trans
      (congrArg (fun v : ℕ => v + 1) ih)
  | add s t ihs iht =>
    simp only [linearize, Linear.value, Term.eval]
    simp only [Linear.value] at ihs iht
    nlinarith

/-! Bounds carry positivity. A zero coefficient becomes a free-variable guard. -/

structure WeightedBound (n : ℕ) where
  lower : Bool
  coefficient : ℕ
  positive : 0 < coefficient
  left : Term n
  right : Term n

namespace WeightedBound

def eval {n : ℕ} (b : WeightedBound n) (x : ℕ) (ρ : Env n) : Prop :=
  if b.lower then b.left.eval ρ < b.coefficient * x + b.right.eval ρ
  else b.coefficient * x + b.left.eval ρ < b.right.eval ρ

end WeightedBound

inductive Guard (n : ℕ) where
  | test : QF n → Guard n
  | residue : (modulus : ℕ) → (positive : 0 < modulus) →
      Linear n → Linear n → (negated : Bool) → Guard n

namespace Guard

def eval {n : ℕ} : Guard n → ℕ → Env n → Prop
  | .test q, _, ρ => q.eval ρ
  | .residue k _ a b neg, x, ρ =>
    if neg then ¬ Cong k (a.value x ρ) (b.value x ρ)
    else Cong k (a.value x ρ) (b.value x ρ)

def period {n : ℕ} : Guard n → ℕ
  | .test _ => 1
  | .residue k _ _ _ _ => k

theorem period_pos {n : ℕ} (g : Guard n) : 0 < g.period := by
  cases g with
  | test q => exact Nat.zero_lt_one
  | residue k hk a b neg => exact hk

def specialize {n : ℕ} : Guard n → ℕ → QF n
  | .test q, _ => q
  | .residue k hk a b neg, r =>
    let q := QF.atom (.cong k hk (a.specializeTerm r) (b.specializeTerm r))
    if neg then .neg q else q

theorem specialize_correct {n : ℕ} (g : Guard n) (x r : ℕ) (ρ : Env n)
    (h : Cong g.period x r) :
    (g.specialize r).eval ρ ↔ g.eval x ρ := by
  cases g with
  | test q => rfl
  | residue k hk a b neg =>
    change x % k = r % k at h
    have ha : (a.value x ρ) % k = (a.value r ρ) % k := by
      simp [Linear.value, Nat.add_mod, Nat.mul_mod, h]
    have hb : (b.value x ρ) % k = (b.value r ρ) % k := by
      simp [Linear.value, Nat.add_mod, Nat.mul_mod, h]
    cases neg <;> simp [specialize, eval, QF.eval, Atom.eval, Cong, ha, hb]

end Guard

structure Clause (n : ℕ) where
  guards : List (Guard n) := []
  bounds : List (WeightedBound n) := []

namespace Clause

def eval {n : ℕ} (c : Clause n) (x : ℕ) (ρ : Env n) : Prop :=
  (∀ g ∈ c.guards, g.eval x ρ) ∧ ∀ b ∈ c.bounds, b.eval x ρ

def merge {n : ℕ} (c d : Clause n) : Clause n :=
  ⟨c.guards ++ d.guards, c.bounds ++ d.bounds⟩

theorem merge_correct {n : ℕ} (c d : Clause n) (x : ℕ) (ρ : Env n) :
    (c.merge d).eval x ρ ↔ c.eval x ρ ∧ d.eval x ρ := by
  constructor
  · rintro ⟨hg, hb⟩
    exact ⟨⟨fun g h => hg g (List.mem_append.mpr (Or.inl h)),
      fun b h => hb b (List.mem_append.mpr (Or.inl h))⟩,
      ⟨fun g h => hg g (List.mem_append.mpr (Or.inr h)),
      fun b h => hb b (List.mem_append.mpr (Or.inr h))⟩⟩
  · rintro ⟨⟨hcg, hcb⟩, ⟨hdg, hdb⟩⟩
    constructor
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact hcg g h
      · exact hdg g h
    · intro b hb
      rcases List.mem_append.mp hb with h | h
      · exact hcb b h
      · exact hdb b h

end Clause

/-! Steps 1–2(b): normalize comparisons, retaining both remainder terms. -/

def less {n : ℕ} (a b : Linear n) : Clause n :=
  if heq : a.coefficient = b.coefficient then
    ⟨[.test (.atom (.lt a.rest b.rest))], []⟩
  else if hlt : a.coefficient < b.coefficient then
    ⟨[], [⟨true, b.coefficient - a.coefficient, by omega, a.rest, b.rest⟩]⟩
  else
    ⟨[], [⟨false, a.coefficient - b.coefficient, by omega, a.rest, b.rest⟩]⟩

theorem less_correct {n : ℕ} (a b : Linear n) (x : ℕ) (ρ : Env n) :
    (less a b).eval x ρ ↔ a.value x ρ < b.value x ρ := by
  unfold less
  split_ifs with heq hlt
  · simp [Clause.eval, Guard.eval, QF.eval, Atom.eval, Linear.value, heq]
  · have hsub : a.coefficient + (b.coefficient - a.coefficient) = b.coefficient := by omega
    have hmul : a.coefficient * x + (b.coefficient - a.coefficient) * x =
        b.coefficient * x := by rw [← Nat.add_mul, hsub]
    have hh : a.rest.eval ρ < (b.coefficient - a.coefficient) * x + b.rest.eval ρ ↔
        a.value x ρ < b.value x ρ := by dsimp [Linear.value]; omega
    simpa [Clause.eval, WeightedBound.eval] using hh
  · have hsub : b.coefficient + (a.coefficient - b.coefficient) = a.coefficient := by omega
    have hmul : b.coefficient * x + (a.coefficient - b.coefficient) * x =
        a.coefficient * x := by rw [← Nat.add_mul, hsub]
    have hh : (a.coefficient - b.coefficient) * x + a.rest.eval ρ < b.rest.eval ρ ↔
        a.value x ρ < b.value x ρ := by dsimp [Linear.value]; omega
    simpa [Clause.eval, WeightedBound.eval] using hh

def evalDNF {n : ℕ} (cs : List (Clause n)) (x : ℕ) (ρ : Env n) : Prop :=
  ∃ c ∈ cs, c.eval x ρ

def andDNF {n : ℕ} (cs ds : List (Clause n)) : List (Clause n) :=
  cs.flatMap (fun c => ds.map (fun d => c.merge d))

theorem andDNF_correct {n : ℕ} (cs ds : List (Clause n)) (x : ℕ) (ρ : Env n) :
    evalDNF (andDNF cs ds) x ρ ↔ evalDNF cs x ρ ∧ evalDNF ds x ρ := by
  constructor
  · rintro ⟨e, he, hev⟩
    obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    exact ⟨⟨c, hc, ((c.merge_correct d x ρ).mp hev).1⟩,
      ⟨d, hd, ((c.merge_correct d x ρ).mp hev).2⟩⟩
  · rintro ⟨⟨c, hc, hcv⟩, ⟨d, hd, hdv⟩⟩
    exact ⟨c.merge d,
      List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨d, hd, rfl⟩⟩,
      (c.merge_correct d x ρ).mpr ⟨hcv, hdv⟩⟩

theorem orDNF_correct {n : ℕ} (cs ds : List (Clause n)) (x : ℕ) (ρ : Env n) :
    evalDNF (cs ++ ds) x ρ ↔ evalDNF cs x ρ ∨ evalDNF ds x ρ := by
  simp [evalDNF, List.mem_append, or_and_right, exists_or]

def atomDNF {n : ℕ} (a : Atom (n + 1)) (neg : Bool) : List (Clause n) :=
  match a with
  | .eq s t =>
    let a := linearize s
    let b := linearize t
    if neg then [less a b, less b a]
    else andDNF [less a b.plusOne] [less b a.plusOne]
  | .lt s t =>
    if neg then [less (linearize t) (linearize s).plusOne]
    else [less (linearize s) (linearize t)]
  | .cong k hk s t => [⟨[.residue k hk (linearize s) (linearize t) neg], []⟩]

theorem atomDNF_correct {n : ℕ} (a : Atom (n + 1)) (neg : Bool) (x : ℕ) (ρ : Env n) :
    evalDNF (atomDNF a neg) x ρ ↔
      if neg then ¬ a.eval (push x ρ) else a.eval (push x ρ) := by
  have hsingle (c : Clause n) :
      evalDNF [c] x ρ ↔ c.eval x ρ := by
    simp [evalDNF]
  have hpair (c d : Clause n) :
      evalDNF [c, d] x ρ ↔ c.eval x ρ ∨ d.eval x ρ := by
    simp [evalDNF]
  -- Apply semantic normalization lemmas before unfolding residual guards.
  cases a <;> cases neg <;>
    simp [atomDNF, andDNF_correct, hsingle, hpair, less_correct,
      Atom.eval, Linear.plusOne_correct, linearize_correct] <;>
    (try simp [Clause.eval, Guard.eval, linearize_correct])
  omega

/-! Negation is pushed inward. Congruence complements are retained as literals
until a finite residue is selected, then converted to positive syntax below. -/

def toDNF {n : ℕ} : QF (n + 1) → Bool → List (Clause n)
  | .atom a, neg => atomDNF a neg
  | .top, neg => if neg then [] else [⟨[], []⟩]
  | .bot, neg => if neg then [⟨[], []⟩] else []
  | .neg q, neg => toDNF q (!neg)
  | .conj p q, neg =>
    if neg then toDNF p true ++ toDNF q true
    else andDNF (toDNF p false) (toDNF q false)
  | .disj p q, neg =>
    if neg then andDNF (toDNF p true) (toDNF q true)
    else toDNF p false ++ toDNF q false

theorem toDNF_correct {n : ℕ} (q : QF (n + 1)) (neg : Bool) (x : ℕ) (ρ : Env n) :
    evalDNF (toDNF q neg) x ρ ↔
      if neg then ¬ q.eval (push x ρ) else q.eval (push x ρ) := by
  classical
  induction q generalizing neg with
  | atom a => exact atomDNF_correct a neg x ρ
  | top => cases neg <;> simp [toDNF, evalDNF, Clause.eval, QF.eval]
  | bot => cases neg <;> simp [toDNF, evalDNF, Clause.eval, QF.eval]
  | neg q ih =>
    cases neg with
    | false => simpa [toDNF, QF.eval] using ih true
    | true => simpa [toDNF, QF.eval] using ih false
  | conj p q ihp ihq =>
    cases neg <;> simp [toDNF, andDNF_correct, orDNF_correct, ihp, ihq, QF.eval]
    tauto
  | disj p q ihp ihq =>
    cases neg <;> simp [toDNF, andDNF_correct, orDNF_correct, ihp, ihq, QF.eval]

/-! Step 3: a positive common coefficient; a positive common residue period. -/

def coefficientProduct {n : ℕ} : List (WeightedBound n) → ℕ
  | [] => 1
  | b :: bs => b.coefficient * coefficientProduct bs

theorem coefficientProduct_pos {n : ℕ} (bs : List (WeightedBound n)) :
    0 < coefficientProduct bs := by
  induction bs with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih => exact Nat.mul_pos b.positive ih

theorem coefficient_dvd_product {n : ℕ} (bs : List (WeightedBound n))
    (b : WeightedBound n) (hb : b ∈ bs) : b.coefficient ∣ coefficientProduct bs := by
  induction bs with
  | nil => simp at hb
  | cons c cs ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hb) c.coefficient

def periodProduct {n : ℕ} : List (Guard n) → ℕ
  | [] => 1
  | g :: gs => g.period * periodProduct gs

theorem periodProduct_pos {n : ℕ} (gs : List (Guard n)) : 0 < periodProduct gs := by
  induction gs with
  | nil => exact Nat.zero_lt_one
  | cons g gs ih => exact Nat.mul_pos g.period_pos ih

theorem period_dvd_product {n : ℕ} (gs : List (Guard n)) (g : Guard n)
    (hg : g ∈ gs) : g.period ∣ periodProduct gs := by
  induction gs with
  | nil => simp at hg
  | cons h hs ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hg) h.period

theorem congruence_of_dvd {k N x r : ℕ} (hd : k ∣ N) (h : Cong N x r) :
    Cong k x r := by
  unfold Cong at h ⊢
  calc
    x % k = (x % N) % k := (Nat.mod_mod_of_dvd x hd).symm
    _ = (r % N) % k := congrArg (fun z => z % k) h
    _ = r % k := Nat.mod_mod_of_dvd r hd

structure UnitBound (n : ℕ) where
  lower : Bool
  left : Term n
  right : Term n

namespace UnitBound

def eval {n : ℕ} (b : UnitBound n) (y : ℕ) (ρ : Env n) : Prop :=
  if b.lower then b.left.eval ρ < y + b.right.eval ρ
  else y + b.left.eval ρ < b.right.eval ρ

def zeroTest {n : ℕ} (b : UnitBound n) : QF n :=
  .atom (.lt b.left b.right)

@[simp] theorem zeroTest_correct {n : ℕ} (b : UnitBound n) (ρ : Env n) :
    b.zeroTest.eval ρ ↔ b.eval 0 ρ := by
  cases b.lower <;> simp [zeroTest, eval, QF.eval, Atom.eval]

end UnitBound

def scaleBound {n : ℕ} (L : ℕ) (b : WeightedBound n) : UnitBound n :=
  ⟨b.lower, Term.scale (L / b.coefficient) b.left,
    Term.scale (L / b.coefficient) b.right⟩

theorem scaleBound_correct {n : ℕ} (L : ℕ) (hL : 0 < L) (b : WeightedBound n)
    (hd : b.coefficient ∣ L) (x : ℕ) (ρ : Env n) :
    (scaleBound L b).eval (L * x) ρ ↔ b.eval x ρ := by
  have hmul : L / b.coefficient * b.coefficient = L := Nat.div_mul_cancel hd
  have hf : 0 < L / b.coefficient := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at hmul
    exact (ne_of_gt hL) hmul.symm
  have hmulx : L / b.coefficient * (b.coefficient * x) = L * x := by
    rw [← Nat.mul_assoc, hmul]
  cases hb : b.lower
  · have hh := (mul_lt_mul_iff_of_pos_left hf :
        L / b.coefficient * (b.coefficient * x + b.left.eval ρ) <
          L / b.coefficient * b.right.eval ρ ↔
        b.coefficient * x + b.left.eval ρ < b.right.eval ρ)
    simpa [scaleBound, UnitBound.eval, WeightedBound.eval, hb, Nat.mul_add, hmulx] using hh
  · have hh := (mul_lt_mul_iff_of_pos_left hf :
        L / b.coefficient * b.left.eval ρ <
          L / b.coefficient * (b.coefficient * x + b.right.eval ρ) ↔
        b.left.eval ρ < b.coefficient * x + b.right.eval ρ)
    simpa [scaleBound, UnitBound.eval, WeightedBound.eval, hb, Nat.mul_add, hmulx] using hh

def scaledBounds {n : ℕ} (c : Clause n) : List (UnitBound n) :=
  c.bounds.map (scaleBound (coefficientProduct c.bounds))

theorem scaledBounds_correct {n : ℕ} (c : Clause n) (x : ℕ) (ρ : Env n) :
    (∀ b ∈ scaledBounds c, b.eval (coefficientProduct c.bounds * x) ρ) ↔
      ∀ b ∈ c.bounds, b.eval x ρ := by
  constructor
  · intro h b hb
    exact (scaleBound_correct _ (coefficientProduct_pos _) b
      (coefficient_dvd_product _ b hb) x ρ).mp
        (h _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
  · intro h b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact (scaleBound_correct _ (coefficientProduct_pos _) a
      (coefficient_dvd_product _ a ha) x ρ).mpr (h a ha)

/-! Steps 4–5: retain every bound and every independent conjunct.
Selecting each possible active lower bound subsumes the paper's max case split.
Upper bounds need no separate min split: every one is tested in the output. -/

structure Anchor (n : ℕ) where
  left : Term n
  right : Term n

def lowerAnchors {n : ℕ} : List (UnitBound n) → List (Anchor n)
  | [] => []
  | b :: bs =>
    if b.lower then ⟨b.left, b.right⟩ :: lowerAnchors bs else lowerAnchors bs

def anchors {n : ℕ} (bs : List (UnitBound n)) : List (Anchor n) :=
  ⟨.zero, .zero⟩ :: lowerAnchors bs

theorem lowerAnchors_member {n : ℕ} (bs : List (UnitBound n))
    (b : UnitBound n) (hb : b ∈ bs) (hl : b.lower = true) :
    (⟨b.left, b.right⟩ : Anchor n) ∈ lowerAnchors bs := by
  induction bs with
  | nil => simp at hb
  | cons c cs ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · simp [lowerAnchors, hl]
    · cases hc : c.lower <;> simp [lowerAnchors, hc, ih hb]

theorem lowerAnchors_valid {n : ℕ} (bs : List (UnitBound n)) (y : ℕ) (ρ : Env n)
    (h : ∀ b ∈ bs, b.eval y ρ) :
    ∀ a ∈ lowerAnchors bs, a.left.eval ρ < y + a.right.eval ρ := by
  induction bs with
  | nil => simp [lowerAnchors]
  | cons b bs ih =>
    have ht : ∀ a ∈ bs, a.eval y ρ := fun a ha => h a (List.mem_cons_of_mem b ha)
    have hh := h b List.mem_cons_self
    cases hb : b.lower
    · simpa [lowerAnchors, hb] using ih ht
    · have hhead : b.left.eval ρ < y + b.right.eval ρ := by
        simpa [UnitBound.eval, hb] using hh
      simpa [lowerAnchors, hb] using And.intro hhead (ih ht)

theorem minimum_member {α : Type} (f : α → ℕ) (a : α) (as : List α) :
    ∃ m ∈ a :: as, ∀ z ∈ a :: as, f m ≤ f z := by
  induction as generalizing a with
  | nil => exact ⟨a, by simp, by simp⟩
  | cons b bs ih =>
    obtain ⟨m, hm, hmin⟩ := ih b
    by_cases h : f a ≤ f m
    · refine ⟨a, by simp, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_refl _
      · exact le_trans h (hmin z hz)
    · refine ⟨m, List.mem_cons_of_mem a hm, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · exact hmin z hz

/-! Steps 6–8: finite tests, including zero and unbounded cases.
The common coefficient is L, the original-variable period is N, and the new
variable y=L*x therefore has period L*N. This image restriction is essential. -/

theorem congruence_scale (L N x r : ℕ) (hL : 0 < L) :
    Cong (L * N) (L * x) (L * r) ↔ Cong N x r := by
  unfold Cong
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left hL h
  · intro h
    rw [h]

theorem scaled_residue_witness (L N r A v : ℕ) (hL : 0 < L) (hv : v < A) :
    Cong (L * N) A (v + L * r) ↔
      ∃ x : ℕ, 0 < x ∧ L * x + v = A ∧ Cong N x r := by
  constructor
  · intro h
    let z := A - v
    have hz : z + v = A := by dsimp [z]; omega
    have hcancel : Cong (L * N) z (L * r) := by
      have hh : Nat.ModEq (L * N) (z + v) (L * r + v) := by
        simpa only [Cong, Nat.ModEq, hz, Nat.add_comm (L * r) v] using h
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl v) hh
    have hdiv : L ∣ z := by
      have hh := congruence_of_dvd (dvd_mul_right L N) hcancel
      have hzero : z % L = 0 := by simpa [Cong] using hh
      exact Nat.dvd_of_mod_eq_zero hzero
    obtain ⟨x, hx⟩ := hdiv
    refine ⟨x, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · apply (congruence_scale L N x r hL).mp
      simpa only [hx] using hcancel
  · rintro ⟨x, hx, hA, hr⟩
    have hh0 : Nat.ModEq (L * N) (L * x) (L * r) :=
      (congruence_scale L N x r hL).mpr hr
    have hh : Nat.ModEq (L * N) (L * x + v) (L * r + v) :=
      hh0.add_right v
    simpa only [Cong, Nat.ModEq, hA, Nat.add_comm (L * r) v] using hh

def candidateTerm {n : ℕ} (a : Anchor n) (j : ℕ) : Term n :=
  .add a.left (Term.numeral (j + 1))

def candidateBound {n : ℕ} (a : Anchor n) (j : ℕ) (b : UnitBound n) : QF n :=
  if b.lower then
    .atom (.lt (.add b.left a.right) (.add (candidateTerm a j) b.right))
  else .atom (.lt (.add (candidateTerm a j) b.left) (.add b.right a.right))

theorem candidateBound_correct {n : ℕ} (a : Anchor n) (j y : ℕ)
    (b : UnitBound n) (ρ : Env n)
    (hy : y + a.right.eval ρ = a.left.eval ρ + (j + 1)) :
    (candidateBound a j b).eval ρ ↔ b.eval y ρ := by
  cases hb : b.lower <;>
    simp [candidateBound, candidateTerm, UnitBound.eval, QF.eval, Atom.eval,
      Term.eval, hb] <;> omega

def candidate {n : ℕ} (bs : List (UnitBound n)) (L N r : ℕ)
    (hP : 0 < L * N) (a : Anchor n) (j : ℕ) : QF n :=
  allQF
    ([.atom (.lt a.right (candidateTerm a j)),
      .atom (.cong (L * N) hP (candidateTerm a j)
        (.add a.right (Term.numeral (L * r))))] ++
      bs.map (candidateBound a j))

theorem candidate_correct {n : ℕ} (bs : List (UnitBound n)) (L N r : ℕ)
    (hL : 0 < L) (hP : 0 < L * N) (a : Anchor n) (j : ℕ) (ρ : Env n) :
    (candidate bs L N r hP a j).eval ρ ↔
      ∃ x : ℕ, 0 < x ∧ Cong N x r ∧
        (∀ b ∈ bs, b.eval (L * x) ρ) ∧
        L * x + a.right.eval ρ = a.left.eval ρ + (j + 1) := by
  have heval : (candidate bs L N r hP a j).eval ρ ↔
      (a.right.eval ρ < a.left.eval ρ + (j + 1)) ∧
      Cong (L * N) (a.left.eval ρ + (j + 1)) (a.right.eval ρ + L * r) ∧
      ∀ b ∈ bs, (candidateBound a j b).eval ρ := by
    simp [candidate, allQF_correct, QF.eval, Atom.eval, candidateTerm, Term.eval]
  rw [heval]
  constructor
  · rintro ⟨hv, hc, hb⟩
    obtain ⟨x, hx, heq, hr⟩ :=
      (scaled_residue_witness L N r _ _ hL hv).mp hc
    exact ⟨x, hx, hr, fun b hmem => (candidateBound_correct a j (L * x) b ρ heq).mp
      (hb b hmem), heq⟩
  · rintro ⟨x, hx, hr, hb, heq⟩
    have hv : a.right.eval ρ < a.left.eval ρ + (j + 1) := by
      have hp := Nat.mul_pos hL hx
      omega
    exact ⟨hv, (scaled_residue_witness L N r _ _ hL hv).mpr ⟨x, hx, heq, hr⟩,
      fun b hmem => (candidateBound_correct a j (L * x) b ρ heq).mpr (hb b hmem)⟩

/-! Key finite-witness lemma: move any positive witness backwards by a multiple
of L*N until it lies within L*N of an active lower boundary. No upper bound is
needed for termination of this finite test. The synthetic boundary 0<y supplies
the natural-number endpoint when the original conjunction has no lower bound. -/

theorem finite_boundary_witness {n : ℕ} (bs : List (UnitBound n)) (L N : ℕ)
    (hL : 0 < L) (hN : 0 < N) (x : ℕ) (hx : 0 < x) (ρ : Env n)
    (hb : ∀ b ∈ bs, b.eval (L * x) ρ) :
    ∃ a ∈ anchors bs, ∃ j : Fin (L * N), ∃ z : ℕ,
      0 < z ∧ Cong N z x ∧ (∀ b ∈ bs, b.eval (L * z) ρ) ∧
        L * z + a.right.eval ρ = a.left.eval ρ + (j.val + 1) := by
  let y := L * x
  let P := L * N
  have hypos : 0 < y := Nat.mul_pos hL hx
  have hP : 0 < P := Nat.mul_pos hL hN
  have ha : ∀ a ∈ anchors bs, a.left.eval ρ < y + a.right.eval ρ := by
    intro a hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simpa [Term.eval] using hypos
    · exact lowerAnchors_valid bs y ρ hb a hmem
  let slack := fun a : Anchor n => y + a.right.eval ρ - a.left.eval ρ
  obtain ⟨a, hamem, hmin⟩ := minimum_member slack ⟨.zero, .zero⟩ (lowerAnchors bs)
  let d := slack a
  have hdpos : 0 < d := by
    have hh := ha a hamem
    dsimp [d, slack]
    omega
  have hdy : d ≤ y := by
    have hh := hmin ⟨.zero, .zero⟩ List.mem_cons_self
    simpa [d, slack, Term.eval] using hh
  let j : Fin P := ⟨(d - 1) % P, Nat.mod_lt _ hP⟩
  let q := (d - 1) / P
  have hdecomp : d = (j.val + 1) + P * q := by
    have hh := Nat.mod_add_div (d - 1) P
    dsimp [j, q]
    omega
  have hPq : P * q < y := by omega
  have hNq : N * q < x := by
    exact (mul_lt_mul_iff_of_pos_left hL).mp (by simpa [P, y, Nat.mul_assoc] using hPq)
  let z := x - N * q
  have hxsplit : x = z + N * q := by dsimp [z]; omega
  have hzpos : 0 < z := by dsimp [z]; omega
  have hysplit : y = L * z + P * q := by
    have hh := congrArg (fun t => L * t) hxsplit
    simpa [y, P, Nat.mul_add, Nat.mul_assoc] using hh
  have haeq : L * z + a.right.eval ρ = a.left.eval ρ + (j.val + 1) := by
    have hh := ha a hamem
    dsimp [d, slack] at hdecomp
    omega
  have hzcong : Cong N z x := by
    unfold Cong
    rw [hxsplit]
    simp [Nat.add_mod]
  refine ⟨a, hamem, j, z, hzpos, hzcong, ?_, haeq⟩
  intro b hbmem
  have hbold := hb b hbmem
  cases hbl : b.lower
  · simp [UnitBound.eval, hbl] at hbold ⊢
    change y + b.left.eval ρ < b.right.eval ρ at hbold
    omega
  · have hanchor := lowerAnchors_member bs b hbmem hbl
    have hleast := hmin ⟨b.left, b.right⟩ (List.mem_cons_of_mem _ hanchor)
    have hvalid := ha ⟨b.left, b.right⟩ (List.mem_cons_of_mem _ hanchor)
    simp [UnitBound.eval, hbl]
    dsimp [d, slack] at hdecomp
    dsimp [slack] at hleast
    omega

def solveBounds {n : ℕ} (bs : List (UnitBound n)) (L N r : ℕ)
    (hL : 0 < L) (hN : 0 < N) : QF n :=
  .disj
    (.conj (.atom (.cong N hN (Term.numeral 0) (Term.numeral r)))
      (allQF (bs.map UnitBound.zeroTest)))
    (anyQF ((anchors bs).flatMap (fun a =>
      (List.finRange (L * N)).map (fun j =>
        candidate bs L N r (Nat.mul_pos hL hN) a j.val))))

theorem solveBounds_correct {n : ℕ} (bs : List (UnitBound n)) (L N r : ℕ)
    (hL : 0 < L) (hN : 0 < N) (ρ : Env n) :
    (solveBounds bs L N r hL hN).eval ρ ↔
      ∃ x : ℕ, Cong N x r ∧ ∀ b ∈ bs, b.eval (L * x) ρ := by
  constructor
  · intro h
    change _ ∨ _ at h
    rcases h with hzero | hpositive
    · refine ⟨0, ?_, ?_⟩
      · simpa [QF.eval, Atom.eval, Term.eval] using hzero.1
      · have hh := (allQF_correct _ ρ).mp hzero.2
        intro b hb
        have htest := hh b.zeroTest (List.mem_map.mpr ⟨b, hb, rfl⟩)
        simpa using (b.zeroTest_correct ρ).mp htest
    · obtain ⟨q, hq, hv⟩ := (anyQF_correct _ ρ).mp hpositive
      obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      obtain ⟨x, hx, hr, hb, heq⟩ := (candidate_correct bs L N r hL _ a j.val ρ).mp hv
      exact ⟨x, hr, hb⟩
  · rintro ⟨x, hr, hb⟩
    by_cases hx : x = 0
    · subst x
      apply Or.inl
      constructor
      · simpa [QF.eval, Atom.eval, Term.eval] using hr
      · apply (allQF_correct _ ρ).mpr
        intro q hq
        obtain ⟨b, hbmem, rfl⟩ := List.mem_map.mp hq
        exact (b.zeroTest_correct ρ).mpr (by simpa using hb b hbmem)
    · have hxpos : 0 < x := by omega
      obtain ⟨a, ha, j, z, hz, hzx, hbz, heq⟩ :=
        finite_boundary_witness bs L N hL hN x hxpos ρ hb
      apply Or.inr
      apply (anyQF_correct _ ρ).mpr
      refine ⟨candidate bs L N r (Nat.mul_pos hL hN) a j.val, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr
          ⟨j, by simp, rfl⟩⟩
      · apply (candidate_correct bs L N r hL _ a j.val ρ).mpr
        exact ⟨z, hz, Eq.trans hzx hr, hbz, heq⟩

/-! Step 2(c) and the congruence part of step 3: enumerate a common period.
This simultaneously handles inconsistent systems, gcd obstructions, and
congruences with free-variable remainders, without assuming any solvability. -/

def guardsAt {n : ℕ} (gs : List (Guard n)) (r : ℕ) : QF n :=
  allQF (gs.map (fun g => g.specialize r))

theorem guardsAt_correct {n : ℕ} (gs : List (Guard n)) (x r : ℕ) (ρ : Env n)
    (hr : Cong (periodProduct gs) x r) :
    (guardsAt gs r).eval ρ ↔ ∀ g ∈ gs, g.eval x ρ := by
  constructor
  · intro h g hg
    have hh := (allQF_correct _ ρ).mp h _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
    exact (g.specialize_correct x r ρ
      (congruence_of_dvd (period_dvd_product gs g hg) hr)).mp hh
  · intro h
    apply (allQF_correct _ ρ).mpr
    intro q hq
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
    exact (g.specialize_correct x r ρ
      (congruence_of_dvd (period_dvd_product gs g hg) hr)).mpr (h g hg)

def eliminateClause {n : ℕ} (c : Clause n) : QF n :=
  anyQF ((List.finRange (periodProduct c.guards)).map (fun r =>
    .conj (guardsAt c.guards r.val)
      (solveBounds (scaledBounds c) (coefficientProduct c.bounds)
        (periodProduct c.guards) r.val (coefficientProduct_pos _) (periodProduct_pos _))))

theorem eliminateClause_correct {n : ℕ} (c : Clause n) (ρ : Env n) :
    (eliminateClause c).eval ρ ↔ ∃ x : ℕ, c.eval x ρ := by
  constructor
  · intro h
    obtain ⟨q, hq, hv⟩ := (anyQF_correct _ ρ).mp h
    obtain ⟨r, hrmem, rfl⟩ := List.mem_map.mp hq
    obtain ⟨x, hr, hb⟩ := (solveBounds_correct _ _ _ _
      (coefficientProduct_pos _) (periodProduct_pos _) ρ).mp hv.2
    exact ⟨x, (guardsAt_correct c.guards x r.val ρ hr).mp hv.1,
      (scaledBounds_correct c x ρ).mp hb⟩
  · rintro ⟨x, hg, hb⟩
    let N := periodProduct c.guards
    let r : Fin N := ⟨x % N, Nat.mod_lt _ (periodProduct_pos _)⟩
    have hr : Cong N x r.val := by
      dsimp [r]
      simp [Cong]
    apply (anyQF_correct _ ρ).mpr
    refine ⟨.conj (guardsAt c.guards r.val)
      (solveBounds (scaledBounds c) (coefficientProduct c.bounds) N r.val
        (coefficientProduct_pos _) (periodProduct_pos _)), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨r, by simp, rfl⟩
    · constructor
      · exact (guardsAt_correct c.guards x r.val ρ hr).mpr hg
      · apply (solveBounds_correct _ _ _ _
          (coefficientProduct_pos _) (periodProduct_pos _) ρ).mpr
        exact ⟨x, hr, (scaledBounds_correct c x ρ).mpr hb⟩

/-! Step 9: distribute over disjuncts and compose with the existing recursion. -/

def eliminate {n : ℕ} (q : QF (n + 1)) : QF n :=
  anyQF ((toDNF q false).map eliminateClause)

theorem eliminate_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (eliminate q).eval ρ ↔ ∃ x : ℕ, q.eval (push x ρ) := by
  constructor
  · intro h
    obtain ⟨r, hr, hv⟩ := (anyQF_correct _ ρ).mp h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨x, hx⟩ := (eliminateClause_correct c ρ).mp hv
    exact ⟨x, (toDNF_correct q false x ρ).mp ⟨c, hc, hx⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨c, hc, hv⟩ := (toDNF_correct q false x ρ).mpr hx
    apply (anyQF_correct _ ρ).mpr
    exact ⟨eliminateClause c, List.mem_map.mpr ⟨c, hc, rfl⟩,
      (eliminateClause_correct c ρ).mpr ⟨x, hv⟩⟩

/-! Complete step 1's deferred congruence complements and produce the paper's
positive elementary syntax. Unequal residue pairs are equivalent to the
paper's shifted-residue disjunction, but avoid introducing natural subtraction. -/

def elementaryTrue {n : ℕ} : Elementary n :=
  .atom (.lt .zero (.succ .zero))

def elementaryFalse {n : ℕ} : Elementary n :=
  .atom (.lt (.succ .zero) .zero)

def anyElementary {n : ℕ} : List (Elementary n) → Elementary n
  | [] => elementaryFalse
  | p :: ps => .disj p (anyElementary ps)

@[simp] theorem anyElementary_correct {n : ℕ} (ps : List (Elementary n)) (ρ : Env n) :
    (anyElementary ps).eval ρ ↔ ∃ p ∈ ps, p.eval ρ := by
  induction ps with
  | nil => simp [anyElementary, elementaryFalse, Elementary.eval, Atom.eval, Term.eval]
  | cons p ps ih => simp [anyElementary, Elementary.eval, ih]

theorem not_cong_residues (k a b : ℕ) (hk : 0 < k) :
    ¬ Cong k a b ↔ ∃ r s : Fin k,
      r.val ≠ s.val ∧ Cong k a r.val ∧ Cong k b s.val := by
  constructor
  · intro h
    refine ⟨⟨a % k, Nat.mod_lt a hk⟩, ⟨b % k, Nat.mod_lt b hk⟩, h, ?_, ?_⟩
    · simp [Cong]
    · simp [Cong]
  · rintro ⟨r, s, hrs, ha, hb⟩ h
    have hr := Nat.mod_eq_of_lt r.isLt
    have hs := Nat.mod_eq_of_lt s.isLt
    unfold Cong at h ha hb
    omega

def notCongElementary {n : ℕ} (k : ℕ) (hk : 0 < k) (s t : Term n) : Elementary n :=
  anyElementary ((List.finRange k).flatMap (fun r =>
    (List.finRange k).map (fun u =>
      if r.val = u.val then elementaryFalse
      else .conj (.atom (.cong k hk s (Term.numeral r.val)))
        (.atom (.cong k hk t (Term.numeral u.val))))))

theorem notCongElementary_correct {n : ℕ} (k : ℕ) (hk : 0 < k)
    (s t : Term n) (ρ : Env n) :
    (notCongElementary k hk s t).eval ρ ↔ ¬ Cong k (s.eval ρ) (t.eval ρ) := by
  have heval : (notCongElementary k hk s t).eval ρ ↔
      ∃ r u : Fin k, r.val ≠ u.val ∧
        Cong k (s.eval ρ) r.val ∧ Cong k (t.eval ρ) u.val := by
    simp [notCongElementary, anyElementary_correct, List.mem_flatMap, List.mem_map,
      elementaryFalse]
    apply exists_congr
    intro r
    apply exists_congr
    intro u
    by_cases h : r.val = u.val <;>
      simp [h, Elementary.eval, Atom.eval, Term.eval]
  exact heval.trans (not_cong_residues k (s.eval ρ) (t.eval ρ) hk).symm

def atomElementary {n : ℕ} (a : Atom n) (neg : Bool) : Elementary n :=
  match a with
  | .eq s t =>
    if neg then .disj (.atom (.lt s t)) (.atom (.lt t s))
    else .conj (.atom (.lt s (.succ t))) (.atom (.lt t (.succ s)))
  | .lt s t => if neg then .atom (.lt t (.succ s)) else .atom (.lt s t)
  | .cong k hk s t =>
    if neg then notCongElementary k hk s t else .atom (.cong k hk s t)

theorem atomElementary_correct {n : ℕ} (a : Atom n) (neg : Bool) (ρ : Env n) :
    (atomElementary a neg).eval ρ ↔ if neg then ¬ a.eval ρ else a.eval ρ := by
  cases a <;> cases neg <;>
    simp [atomElementary, notCongElementary_correct, Elementary.eval, Atom.eval, Term.eval]
  omega

def toElementary {n : ℕ} : QF n → Bool → Elementary n
  | .atom a, neg => atomElementary a neg
  | .top, neg => if neg then elementaryFalse else elementaryTrue
  | .bot, neg => if neg then elementaryTrue else elementaryFalse
  | .neg q, neg => toElementary q (!neg)
  | .conj p q, neg =>
    if neg then .disj (toElementary p true) (toElementary q true)
    else .conj (toElementary p false) (toElementary q false)
  | .disj p q, neg =>
    if neg then .conj (toElementary p true) (toElementary q true)
    else .disj (toElementary p false) (toElementary q false)

theorem toElementary_correct {n : ℕ} (q : QF n) (neg : Bool) (ρ : Env n) :
    (toElementary q neg).eval ρ ↔ if neg then ¬ q.eval ρ else q.eval ρ := by
  classical
  induction q generalizing neg with
  | atom a => exact atomElementary_correct a neg ρ
  | top =>
    cases neg <;> simp [toElementary, elementaryTrue, elementaryFalse,
      Elementary.eval, Atom.eval, Term.eval, QF.eval]
  | bot =>
    cases neg <;> simp [toElementary, elementaryTrue, elementaryFalse,
      Elementary.eval, Atom.eval, Term.eval, QF.eval]
  | neg q ih =>
    cases neg with
    | false => simpa [toElementary, QF.eval] using ih true
    | true => simpa [toElementary, QF.eval] using ih false
  | conj p q ihp ihq =>
    cases neg <;> simp [toElementary, Elementary.eval, QF.eval, ihp, ihq]
    tauto
  | disj p q ihp ihq =>
    cases neg <;> simp [toElementary, Elementary.eval, QF.eval, ihp, ihq]

theorem anyElementary_shape {n : ℕ} (ps : List (Elementary n)) :
    (∀ p ∈ ps, p.PaperSyntax) → (anyElementary ps).PaperSyntax := by
  induction ps with
  | nil => intro _; trivial
  | cons p ps ih =>
    intro h
    exact ⟨h p List.mem_cons_self,
      ih (fun q hq => h q (List.mem_cons_of_mem p hq))⟩

theorem notCongElementary_shape {n : ℕ} (k : ℕ) (hk : 0 < k)
    (s t : Term n) : (notCongElementary k hk s t).PaperSyntax := by
  apply anyElementary_shape
  intro p hp
  obtain ⟨r, _, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
  split_ifs <;> simp [elementaryFalse, Elementary.PaperSyntax]

theorem atomElementary_shape {n : ℕ} (a : Atom n) (neg : Bool) :
    (atomElementary a neg).PaperSyntax := by
  cases a <;> cases neg <;>
    simp [atomElementary, Elementary.PaperSyntax, notCongElementary_shape]

theorem toElementary_shape {n : ℕ} (q : QF n) (neg : Bool) :
    (toElementary q neg).PaperSyntax := by
  induction q generalizing neg with
  | atom a => exact atomElementary_shape a neg
  | top => cases neg <;> trivial
  | bot => cases neg <;> trivial
  | neg q ih => exact ih (!neg)
  | conj p q ihp ihq =>
    cases neg <;> simp [toElementary, Elementary.PaperSyntax, ihp, ihq]
  | disj p q ihp ihq =>
    cases neg <;> simp [toElementary, Elementary.PaperSyntax, ihp, ihq]

end Paper

/-- A concrete source-level implementation. Its definition and proof scripts
must still be accepted by the pinned Lean compiler before being called verified. -/
def paperEliminator : ExistentialEliminator where
  eliminate := Paper.eliminate
  correct := Paper.eliminate_correct

/-- Theorem 2's algorithm now supplies its eliminator internally. -/
def paperDecideSentence (f : Sentence) : Decidable (TrueInN f) :=
  paperEliminator.decideSentence f

def paperCheckSentence (f : Sentence) : Bool :=
  paperEliminator.checkSentence f

theorem paperCheckSentence_correct (f : Sentence) :
    paperCheckSentence f = true ↔ TrueInN f :=
  paperEliminator.checkSentence_correct f

def paperQuantifierFree {n : ℕ} (f : Formula n) : QF n := paperEliminator.toQF f

theorem paperQuantifierFree_correct {n : ℕ} (f : Formula n) (ρ : Env n) :
    f.eval ρ ↔ (paperQuantifierFree f).eval ρ :=
  paperEliminator.toQF_correct f ρ

/-- The paper's map A ↦ A*: positive elementary output with the same free variables. -/
def paperElementary {n : ℕ} (f : Formula n) : Elementary n :=
  Paper.toElementary (paperQuantifierFree f) false

theorem paperElementary_correct {n : ℕ} (f : Formula n) (ρ : Env n) :
    f.eval ρ ↔ (paperElementary f).eval ρ :=
  (paperQuantifierFree_correct f ρ).trans
    (Paper.toElementary_correct (paperQuantifierFree f) false ρ).symm

/-- Output grammar, separately from semantic correctness. Uncompiled script. -/
theorem paperElementary_shape {n : ℕ} (f : Formula n) :
    (paperElementary f).PaperSyntax :=
  Paper.toElementary_shape (paperQuantifierFree f) false


/-! ## 7. Complexity discussion (paper pp. 11--12): specifications ONLY

Complexity is not a property of an arbitrary Boolean function in Lean. It needs
an encoding and a concrete cost model. The paper does not construct those here.
We therefore expose the model as an explicit parameter and state the desired
claims as propositions. No evidence for these propositions is provided.

The abstract model is deliberately not advertised as a formal Turing machine.
Its `halts` relation must ultimately be instantiated by a concrete semantics;
`length` must be related to the original language's symbol encoding.
-/

namespace Complexity

structure Model where
  Program : Type
  length : Sentence → ℕ
  /-- A terminating run: program, input, answer, exact time, peak space. -/
  halts : Program → Sentence → Bool → ℕ → ℕ → Prop

def Correct (M : Model) (p : M.Program) : Prop :=
  (∀ f : Sentence, ∃ b time space, M.halts p f b time space) ∧
    (∀ (f : Sentence) (b : Bool) (time space : ℕ),
      M.halts p f b time space → (b = true ↔ TrueInN f))

/-- The paper's 2^(2^(c*n)), with real c>0 interpreted literally. -/
noncomputable def doubleExp (c : ℝ) (n : ℕ) : ℝ :=
  Real.rpow 2 (Real.rpow 2 (c * (n : ℝ)))

/-- Theorem 3, translated as an UNPROVED proposition relative to a model. -/
def Theorem3Claim (M : Model) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ p : M.Program, Correct M p →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      ∃ f : Sentence, M.length f = n ∧
        ∀ (b : Bool) (time space : ℕ), M.halts p f b time space →
          doubleExp c n < (time : ℝ)

/-- Theorem 4, translated as an UNPROVED proposition relative to a model. -/
def Theorem4Claim (M : Model) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ p : M.Program, Correct M p ∧
    ∀ f : Sentence, ∃ (b : Bool) (time space : ℕ),
      M.halts p f b time space ∧ (space : ℝ) ≤ doubleExp c (M.length f)

/-- Numerical relation described in the lower-bound discussion, NOT a
construction of a short first-order formula defining this relation. -/
def Rn (n x y z : ℕ) : Prop := y < 2 ^ (2 ^ n) ∧ z < y ∧ x % y = z

def Pn (n x : ℕ) : Prop := x < 2 ^ (2 ^ n) ∧ Nat.Prime x

/-- Positivity is added: without it the smallest divisible natural would be 0. -/
def Gn (n x : ℕ) : Prop :=
  0 < x ∧ (∀ p : ℕ, Nat.Prime p → p < 2 ^ (2 ^ n) → p ∣ x) ∧
    ∀ y : ℕ, 0 < y → (∀ p : ℕ, Nat.Prime p → p < 2 ^ (2 ^ n) → p ∣ y) → x ≤ y

def Mn (n x y z : ℕ) : Prop :=
  x < 2 ^ (2 ^ n) ∧ y < 2 ^ (2 ^ n) ∧ z < 2 ^ (2 ^ n) ∧ x * y = z

/-- Literal residue-product condition from the draft; not a correct
characterization of bounded multiplication. It lacks reduction of the product
modulo u, and permits u=0. See `Prodn_counterexample` and REVIEW_2026-11-14.md. -/
def Prodn (n bound x y z : ℕ) : Prop :=
  x < bound ∧ y < bound ∧ z < bound ∧
    ∀ u : ℕ, u < 2 ^ (2 ^ n) → (x % u) * (y % u) = z % u

/-- Even the true product 2*2=4 fails the displayed condition at modulus 3. -/
theorem Prodn_counterexample : (2 : ℕ) * 2 = 4 ∧ ¬ Prodn 1 5 2 2 4 := by
  constructor
  · decide
  · intro h
    have hh := h.2.2.2 3 (by decide)
    norm_num at hh

/-- Transcription of the displayed triple-exponential numerical expression;
this definition does not assert the paper's bounded-witness claim. -/
def H (c n k m : ℕ) : ℕ := (m + 1) * 2 ^ (2 ^ (2 ^ (c * (n + k))))

/-- A precise reading of the paper's displayed claim, including its missing
syntactic-size hypothesis. It is merely a proposition, NOT an assertion. -/
def PrintedBoundedWitnessClaim (bound : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ c : ℕ, ∀ (n k m : ℕ) (f : Formula (k + 1)) (ρ : Env k),
    f.quantifierCount ≤ n →
    (∀ i : Fin k, ρ i ≤ m) →
    (∃ x, f.eval (push x ρ)) →
      ∃ x, x ≤ bound c n k m ∧ f.eval (push x ρ)

/-- A candidate repaired specification with size control. This is still
UNPROVED, including the suitability of H for the auxiliary size measure. -/
def SizeBoundedWitnessClaim (bound : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ c : ℕ, ∀ (n k m : ℕ) (f : Formula (k + 1)) (ρ : Env k),
    f.quantifierCount ≤ n → f.symbolLength ≤ n →
    (∀ i : Fin k, ρ i ≤ m) →
    (∃ x, f.eval (push x ρ)) →
      ∃ x, x ≤ bound c n k m ∧ f.eval (push x ρ)

end Complexity

/-! ## 8. Small executable examples and proof-dependency inspection

These commands have NOT been executed in the current environment. Expected
outputs are comments for the person running the project, not a test report.
-/

def elementaryExample : Elementary 0 :=
  .conj
    (.atom (.lt (Term.numeral 2) (Term.numeral 5)))
    (.atom (.cong 3 (by decide) (Term.numeral 8) (Term.numeral 2)))

#eval Elementary.check elementaryExample emptyEnv  -- expected: true
#eval checkNormal 2 0 5 0 6 (by decide) (by decide) -- expected: false
#eval checkNormal 2 0 5 0 7 (by decide) (by decide) -- expected: true

example : elementaryExample.eval emptyEnv := by
  let _ := Elementary.evalDecidable elementaryExample emptyEnv
  decide

/-- A quantified sentence that has the explicit witness 1. It is proved
directly, without claiming a general first-order decision procedure. -/
def quantifiedExample : Sentence :=
  .ex (.atom (.eq (.add (.var 0) (.var 0)) (Term.numeral 2)))

example : TrueInN quantifiedExample := by
  change ∃ x : ℕ, x + x = 2
  exact ⟨1, rfl⟩

/-- Small end-to-end inputs. Their comments are expectations, not run results. -/
def oddDoubleExample : Sentence :=
  .ex (.atom (.eq (.add (.var 0) (.var 0)) (Term.numeral 3)))

def unboundedExample : Sentence :=
  .all (.ex (.atom (.lt (.var 1) (.var 0))))

#eval paperCheckSentence quantifiedExample -- expected: true
#eval paperCheckSentence oddDoubleExample  -- expected: false
#eval paperCheckSentence unboundedExample  -- expected: true

-- `python verify.py --prepare` generates Audit.lean with type and axiom
-- inspection for EVERY named declaration, plus individual theorem checkpoints.
-- The concrete construction and all correctness scripts still need compilation.

end YuTong.Presburger

