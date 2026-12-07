module

public import Presburger

/-!
The original equality-only language of Yu Tong's essay, pp. 1–2.

This additive module imports the previously checked development. Terms and
scoped variable environments are reused: they already have exactly zero,
successor, addition and variables. The formula syntax below has equality as
its only atomic predicate. Its semantics is defined independently of the
translation. This is syntax-tree correspondence, not a string parser or a
Turing-machine computability theorem.


-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

namespace YuTong.Presburger.Original

inductive Syntax : ℕ → Type where
  | eq {n : ℕ} : Term n → Term n → Syntax n
  | neg {n : ℕ} : Syntax n → Syntax n
  | conj {n : ℕ} : Syntax n → Syntax n → Syntax n
  | disj {n : ℕ} : Syntax n → Syntax n → Syntax n
  | imp {n : ℕ} : Syntax n → Syntax n → Syntax n
  | iff {n : ℕ} : Syntax n → Syntax n → Syntax n
  | ex {n : ℕ} : Syntax (n + 1) → Syntax n
  | all {n : ℕ} : Syntax (n + 1) → Syntax n

def eval : {n : ℕ} → Syntax n → Env n → Prop
  | _, .eq s t, ρ => s.eval ρ = t.eval ρ
  | _, .neg p, ρ => ¬ eval p ρ
  | _, .conj p q, ρ => eval p ρ ∧ eval q ρ
  | _, .disj p q, ρ => eval p ρ ∨ eval q ρ
  | _, .imp p q, ρ => eval p ρ → eval q ρ
  | _, .iff p q, ρ => eval p ρ ↔ eval q ρ
  | _, .ex p, ρ => ∃ x : ℕ, eval p (push x ρ)
  | _, .all p, ρ => ∀ x : ℕ, eval p (push x ρ)

def toCore : {n : ℕ} → Syntax n → Formula n
  | _, .eq s t => .atom (.eq s t)
  | _, .neg p => .neg (toCore p)
  | _, .conj p q => .conj (toCore p) (toCore q)
  | _, .disj p q => .disj (toCore p) (toCore q)
  | _, .imp p q => .imp (toCore p) (toCore q)
  | _, .iff p q => .iff (toCore p) (toCore q)
  | _, .ex p => .ex (toCore p)
  | _, .all p => .all (toCore p)

theorem toCore_correct : {n : ℕ} → (f : Syntax n) → (ρ : Env n) →
    (toCore f).eval ρ ↔ eval f ρ
  | _, .eq _ _, _ => Iff.rfl
  | _, .neg p, ρ => not_congr (toCore_correct p ρ)
  | _, .conj p q, ρ => and_congr (toCore_correct p ρ) (toCore_correct q ρ)
  | _, .disj p q, ρ => or_congr (toCore_correct p ρ) (toCore_correct q ρ)
  | _, .imp p q, ρ => by
    change ((toCore p).eval ρ → (toCore q).eval ρ) ↔ (eval p ρ → eval q ρ)
    constructor
    · intro h hp
      exact (toCore_correct q ρ).mp (h ((toCore_correct p ρ).mpr hp))
    · intro h hp
      exact (toCore_correct q ρ).mpr (h ((toCore_correct p ρ).mp hp))
  | _, .iff p q, ρ => by
    change ((toCore p).eval ρ ↔ (toCore q).eval ρ) ↔ (eval p ρ ↔ eval q ρ)
    constructor
    · intro h
      exact (toCore_correct p ρ).symm.trans (h.trans (toCore_correct q ρ))
    · intro h
      exact (toCore_correct p ρ).trans (h.trans (toCore_correct q ρ).symm)
  | _, .ex p, ρ => exists_congr (fun x => toCore_correct p (push x ρ))
  | _, .all p, ρ => forall_congr' (fun x => toCore_correct p (push x ρ))

/-- Shift every old variable to make room for a fresh bound variable at zero. -/
def liftTerm {n : ℕ} (t : Term n) : Term (n + 1) :=
  t.rename Fin.succ

@[simp] theorem liftTerm_correct {n : ℕ} (t : Term n) (x : ℕ) (ρ : Env n) :
    (liftTerm t).eval (push x ρ) = t.eval ρ := by
  change (t.rename Fin.succ).eval (push x ρ) = t.eval ρ
  rw [Term.eval_rename]
  rfl

/-- Corrected strict-order abbreviation over naturals including zero. -/
def less {n : ℕ} (s t : Term n) : Syntax n :=
  .ex (.eq (.add (liftTerm s) (.succ (.var 0))) (liftTerm t))

theorem less_correct {n : ℕ} (s t : Term n) (ρ : Env n) :
    eval (less s t) ρ ↔ s.eval ρ < t.eval ρ := by
  simp only [less, eval, Term.eval, liftTerm_correct, push_zero]
  exact strictLess_correct (s.eval ρ) (t.eval ρ)

/-- The paper's congruence abbreviation, using one shared existential witness. -/
def congruent {n : ℕ} (k : ℕ) (s t : Term n) : Syntax n :=
  .ex (.disj
    (.eq (liftTerm s) (.add (liftTerm t) (Term.scale k (.var 0))))
    (.eq (liftTerm t) (.add (liftTerm s) (Term.scale k (.var 0)))))

/-- Arithmetic bridge; it also holds for k=0, when Cong reduces to equality. -/
theorem congruent_witness (k a b : ℕ) :
    (∃ x : ℕ, a = b + k * x ∨ b = a + k * x) ↔ Cong k a b := by
  constructor
  · rintro ⟨x, h | h⟩
    · rw [h]
      simp [Cong, Nat.add_mod]
    · rw [h]
      simp [Cong, Nat.add_mod]
  · intro h
    change a % k = b % k at h
    have recover (v w : ℕ) (hm : v % k = w % k) (hq : w / k ≤ v / k) :
        v = w + k * (v / k - w / k) := by
      have hsum : w / k + (v / k - w / k) = v / k := by
        rw [Nat.add_comm, Nat.sub_add_cancel hq]
      calc
        v = v % k + k * (v / k) := (Nat.mod_add_div v k).symm
        _ = w % k + k * (w / k + (v / k - w / k)) := by rw [hsum, hm]
        _ = w + k * (v / k - w / k) := by
          rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]
    rcases le_total (b / k) (a / k) with hq | hq
    · exact ⟨a / k - b / k, Or.inl (recover a b h hq)⟩
    · exact ⟨b / k - a / k, Or.inr (recover b a h.symm hq)⟩

theorem congruent_correct {n : ℕ} (k : ℕ) (s t : Term n) (ρ : Env n) :
    eval (congruent k s t) ρ ↔ Cong k (s.eval ρ) (t.eval ρ) := by
  simp only [congruent, eval, Term.eval, liftTerm_correct, Term.eval_scale, push_zero]
  exact congruent_witness k (s.eval ρ) (t.eval ρ)

/-- Expand a working-language atom into equality-only syntax. -/
def expandAtom {n : ℕ} (a : Atom n) : Syntax n :=
  Atom.casesOn (motive := fun _ => Syntax n) a
    Syntax.eq less (fun k _ s t => congruent k s t)

theorem expandAtom_eq {n : ℕ} (s t : Term n) :
    expandAtom (.eq s t) = .eq s t := rfl

theorem expandAtom_lt {n : ℕ} (s t : Term n) :
    expandAtom (.lt s t) = less s t := rfl

theorem expandAtom_cong {n : ℕ} (k : ℕ) (hk : 0 < k) (s t : Term n) :
    expandAtom (.cong k hk s t) = congruent k s t := rfl

attribute [eqns expandAtom_eq expandAtom_lt expandAtom_cong] expandAtom

theorem expandAtom_correct {n : ℕ} (a : Atom n) (ρ : Env n) :
    eval (expandAtom a) ρ ↔ a.eval ρ := by
  cases a with
  | eq s t => exact Iff.rfl
  | lt s t => exact less_correct s t ρ
  | cong k hk s t => exact congruent_correct k s t ρ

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

theorem expand_correct : {n : ℕ} → (f : Formula n) → (ρ : Env n) →
    eval (expand f) ρ ↔ f.eval ρ
  | _, .atom a, ρ => expandAtom_correct a ρ
  | _, .top, ρ => by simp [expand, eval, Formula.eval, Term.eval]
  | _, .bot, ρ => by simp [expand, eval, Formula.eval, Term.eval]
  | _, .neg p, ρ => not_congr (expand_correct p ρ)
  | _, .conj p q, ρ => and_congr (expand_correct p ρ) (expand_correct q ρ)
  | _, .disj p q, ρ => or_congr (expand_correct p ρ) (expand_correct q ρ)
  | _, .imp p q, ρ => by
    change (eval (expand p) ρ → eval (expand q) ρ) ↔ (p.eval ρ → q.eval ρ)
    constructor
    · intro h hp
      exact (expand_correct q ρ).mp (h ((expand_correct p ρ).mpr hp))
    · intro h hp
      exact (expand_correct q ρ).mpr (h ((expand_correct p ρ).mp hp))
  | _, .iff p q, ρ => by
    change (eval (expand p) ρ ↔ eval (expand q) ρ) ↔ (p.eval ρ ↔ q.eval ρ)
    constructor
    · intro h
      exact (expand_correct p ρ).symm.trans (h.trans (expand_correct q ρ))
    · intro h
      exact (expand_correct p ρ).trans (h.trans (expand_correct q ρ).symm)
  | _, .ex p, ρ => exists_congr (fun x => expand_correct p (push x ρ))
  | _, .all p, ρ => forall_congr' (fun x => expand_correct p (push x ρ))

theorem roundTrip_correct {n : ℕ} (f : Syntax n) (ρ : Env n) :
    eval (expand (toCore f)) ρ ↔ eval f ρ :=
  (expand_correct (toCore f) ρ).trans (toCore_correct f ρ)

def checkSentence (f : Syntax 0) : Bool := paperCheckSentence (toCore f)

theorem checkSentence_correct (f : Syntax 0) :
    checkSentence f = true ↔ eval f emptyEnv :=
  (paperCheckSentence_correct (toCore f)).trans (toCore_correct f emptyEnv)

def decideSentence (f : Syntax 0) : Decidable (eval f emptyEnv) :=
  match paperDecideSentence (toCore f) with
  | isTrue h => isTrue ((toCore_correct f emptyEnv).mp h)
  | isFalse h => isFalse (fun hf => h ((toCore_correct f emptyEnv).mpr hf))

theorem checkExpanded_correct (f : Sentence) :
    checkSentence (expand f) = true ↔ TrueInN f :=
  (checkSentence_correct (expand f)).trans (expand_correct f emptyEnv)

def elementary {n : ℕ} (f : Syntax n) : Elementary n :=
  paperElementary (toCore f)

theorem elementary_correct {n : ℕ} (f : Syntax n) (ρ : Env n) :
    eval f ρ ↔ (elementary f).eval ρ :=
  (toCore_correct f ρ).symm.trans (paperElementary_correct (toCore f) ρ)

theorem elementary_shape {n : ℕ} (f : Syntax n) :
    (elementary f).PaperSyntax := paperElementary_shape (toCore f)

/-! Regression examples for capture avoidance and strictness. These inspect
semantics directly; they do not run the general solver on large inputs. -/

/-- ∀y, ∃x, y < x, where less introduces one more fresh bound variable. -/
def captureExample : Syntax 0 :=
  .all (.ex (less (.var 1) (.var 0)))

theorem captureExample_true : eval captureExample emptyEnv := by
  change ∀ y : ℕ, ∃ x : ℕ, eval (less (.var 1) (.var 0)) (push x (push y emptyEnv))
  intro y
  refine ⟨y + 1, ?_⟩
  apply (less_correct _ _ _).mpr
  change y < y + 1
  exact Nat.lt_succ_self y

theorem zero_not_less_zero : ¬ eval (less (.zero : Term 0) .zero) emptyEnv := by
  rw [less_correct]
  exact Nat.lt_irrefl 0

/-- Congruence includes equality: the existential witness is allowed to be zero. -/
theorem congruence_reflexive {n : ℕ} (k : ℕ) (s : Term n) (ρ : Env n) :
    eval (congruent k s s) ρ := by
  apply (congruent_correct k s s ρ).mpr
  rfl

end YuTong.Presburger.Original
