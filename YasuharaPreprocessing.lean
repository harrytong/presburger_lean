module

public import OriginalLanguage
public import YasuharaIteration

/-!
# Historical preprocessing for Yasuhara's nine steps

Capture-avoiding prenex conversion, followed by replacement of universal
binders using negation and existence. The terminal matrix is normalized to
positive DNF by Step 1. Negations may occur in the existential prefix, as in
the book's not-exists-not convention. Equivalence is in the standard Nat
model; internal Ps derivations and computability classification are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Yasuhara.Preprocessing

def liftMap {n m : ℕ} (f : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun i => (f i).succ)

theorem push_liftMap {n m : ℕ} (f : Fin n → Fin m) (x : ℕ) (ρ : Env m) :
    (fun i => push x ρ (liftMap f i)) = push x (fun i => ρ (f i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

def renameAtom {n m : ℕ} (f : Fin n → Fin m) : Atom n → Atom m
  | .eq s t => .eq (s.rename f) (t.rename f)
  | .lt s t => .lt (s.rename f) (t.rename f)
  | .cong k hk s t => .cong k hk (s.rename f) (t.rename f)

theorem renameAtom_correct {n m : ℕ} (f : Fin n → Fin m) (a : Atom n) (ρ : Env m) :
    (renameAtom f a).eval ρ ↔ a.eval (fun i => ρ (f i)) := by
  cases a <;> simp only [renameAtom, Atom.eval, Term.eval_rename]

def renameQF {n m : ℕ} (f : Fin n → Fin m) : QF n → QF m
  | .atom a => .atom (renameAtom f a)
  | .top => .top
  | .bot => .bot
  | .neg p => .neg (renameQF f p)
  | .conj p q => .conj (renameQF f p) (renameQF f q)
  | .disj p q => .disj (renameQF f p) (renameQF f q)

theorem renameQF_correct {n m : ℕ} (f : Fin n → Fin m) (q : QF n) (ρ : Env m) :
    (renameQF f q).eval ρ ↔ q.eval (fun i => ρ (f i)) := by
  induction q <;> simp_all [renameQF, QF.eval, renameAtom_correct]

theorem renameQF_lift {n : ℕ} (q : QF n) (x : ℕ) (ρ : Env n) :
    (renameQF Fin.succ q).eval (push x ρ) ↔ q.eval ρ :=
  renameQF_correct Fin.succ q (push x ρ)

/-- All binders precede a single quantifier-free matrix. -/
inductive Prenex : ℕ → Type where
  | matrix {n : ℕ} : QF n → Prenex n
  | ex {n : ℕ} : Prenex (n + 1) → Prenex n
  | all {n : ℕ} : Prenex (n + 1) → Prenex n

def Prenex.eval : {n : ℕ} → Prenex n → Env n → Prop
  | _, .matrix q, ρ => q.eval ρ
  | _, .ex p, ρ => ∃ x, p.eval (push x ρ)
  | _, .all p, ρ => ∀ x, p.eval (push x ρ)

def Prenex.rename : {n m : ℕ} → (Fin n → Fin m) → Prenex n → Prenex m
  | _, _, f, .matrix q => .matrix (renameQF f q)
  | _, _, f, .ex p => .ex (p.rename (liftMap f))
  | _, _, f, .all p => .all (p.rename (liftMap f))

theorem Prenex.rename_correct : {n m : ℕ} → (f : Fin n → Fin m) →
    (p : Prenex n) → (ρ : Env m) → (p.rename f).eval ρ ↔ p.eval (fun i => ρ (f i))
  | _, _, f, .matrix q, ρ => renameQF_correct f q ρ
  | _, _, f, .ex p, ρ => by
    apply exists_congr
    intro x
    simpa only [push_liftMap] using Prenex.rename_correct (liftMap f) p (push x ρ)
  | _, _, f, .all p, ρ => by
    apply forall_congr'
    intro x
    simpa only [push_liftMap] using Prenex.rename_correct (liftMap f) p (push x ρ)

theorem Prenex.rename_lift {n : ℕ} (p : Prenex n) (x : ℕ) (ρ : Env n) :
    (p.rename Fin.succ).eval (push x ρ) ↔ p.eval ρ :=
  Prenex.rename_correct Fin.succ p (push x ρ)

def Prenex.negate : {n : ℕ} → Prenex n → Prenex n
  | _, .matrix q => .matrix (.neg q)
  | _, .ex p => .all p.negate
  | _, .all p => .ex p.negate

theorem Prenex.negate_correct : {n : ℕ} → (p : Prenex n) → (ρ : Env n) →
    p.negate.eval ρ ↔ ¬ p.eval ρ
  | _, .matrix q, ρ => Iff.rfl
  | _, .ex p, ρ => by
    change (∀ x, p.negate.eval (push x ρ)) ↔ ¬ ∃ x, p.eval (push x ρ)
    exact (forall_congr' (fun x => Prenex.negate_correct p (push x ρ))).trans not_exists.symm
  | _, .all p, ρ => by
    classical
    change (∃ x, p.negate.eval (push x ρ)) ↔ ¬ ∀ x, p.eval (push x ρ)
    exact (exists_congr (fun x => Prenex.negate_correct p (push x ρ))).trans not_forall.symm

inductive Join where
  | conj | disj

def Join.prop : Join → Prop → Prop → Prop
  | .conj, p, q => p ∧ q
  | .disj, p, q => p ∨ q

def Join.qf {n : ℕ} : Join → QF n → QF n → QF n
  | .conj, p, q => .conj p q
  | .disj, p, q => .disj p q

theorem Join.qf_correct {n : ℕ} (op : Join) (p q : QF n) (ρ : Env n) :
    (op.qf p q).eval ρ ↔ op.prop (p.eval ρ) (q.eval ρ) := by
  cases op <;> rfl

theorem Join.comm (op : Join) (p q : Prop) : op.prop p q ↔ op.prop q p := by
  cases op
  · exact and_comm
  · exact or_comm

theorem Join.exists_left (op : Join) (p : ℕ → Prop) (q : Prop) :
    (∃ x, op.prop (p x) q) ↔ op.prop (∃ x, p x) q := by
  cases op with
  | conj =>
    constructor
    · rintro ⟨x, hp, hq⟩
      exact ⟨⟨x, hp⟩, hq⟩
    · rintro ⟨⟨x, hp⟩, hq⟩
      exact ⟨x, hp, hq⟩
  | disj =>
    constructor
    · rintro ⟨x, hp | hq⟩
      · exact Or.inl ⟨x, hp⟩
      · exact Or.inr hq
    · rintro (⟨x, hp⟩ | hq)
      · exact ⟨x, Or.inl hp⟩
      · exact ⟨0, Or.inr hq⟩

theorem Join.all_left (op : Join) (p : ℕ → Prop) (q : Prop) :
    (∀ x, op.prop (p x) q) ↔ op.prop (∀ x, p x) q := by
  classical
  cases op with
  | conj =>
    constructor
    · intro h
      exact ⟨fun x => (h x).1, (h 0).2⟩
    · rintro ⟨hp, hq⟩ x
      exact ⟨hp x, hq⟩
  | disj =>
    by_cases hq : q
    · simp [Join.prop, hq]
    · simp [Join.prop, hq]

theorem Join.exists_right (op : Join) (p : Prop) (q : ℕ → Prop) :
    (∃ x, op.prop p (q x)) ↔ op.prop p (∃ x, q x) :=
  (exists_congr (fun x => op.comm p (q x))).trans
    ((op.exists_left q p).trans (op.comm (∃ x, q x) p))

theorem Join.all_right (op : Join) (p : Prop) (q : ℕ → Prop) :
    (∀ x, op.prop p (q x)) ↔ op.prop p (∀ x, q x) :=
  (forall_congr' (fun x => op.comm p (q x))).trans
    ((op.all_left q p).trans (op.comm (∀ x, q x) p))

/-- Pull the right prefix over a QF left operand, shifting its free indices. -/
def combineMatrix (op : Join) : {n : ℕ} → QF n → Prenex n → Prenex n
  | _, p, .matrix q => .matrix (op.qf p q)
  | _, p, .ex q => .ex (combineMatrix op (renameQF Fin.succ p) q)
  | _, p, .all q => .all (combineMatrix op (renameQF Fin.succ p) q)

theorem combineMatrix_correct (op : Join) : {n : ℕ} → (p : QF n) →
    (q : Prenex n) → (ρ : Env n) →
    (combineMatrix op p q).eval ρ ↔ op.prop (p.eval ρ) (q.eval ρ)
  | _, p, .matrix q, ρ => op.qf_correct p q ρ
  | _, p, .ex q, ρ => by
    change (∃ x, (combineMatrix op (renameQF Fin.succ p) q).eval (push x ρ)) ↔ _
    have h (x : ℕ) : (combineMatrix op (renameQF Fin.succ p) q).eval (push x ρ) ↔
        op.prop (p.eval ρ) (q.eval (push x ρ)) := by
      simpa only [renameQF_lift] using combineMatrix_correct op (renameQF Fin.succ p) q (push x ρ)
    exact (exists_congr h).trans (op.exists_right (p.eval ρ) (fun x => q.eval (push x ρ)))
  | _, p, .all q, ρ => by
    change (∀ x, (combineMatrix op (renameQF Fin.succ p) q).eval (push x ρ)) ↔ _
    have h (x : ℕ) : (combineMatrix op (renameQF Fin.succ p) q).eval (push x ρ) ↔
        op.prop (p.eval ρ) (q.eval (push x ρ)) := by
      simpa only [renameQF_lift] using combineMatrix_correct op (renameQF Fin.succ p) q (push x ρ)
    exact (forall_congr' h).trans (op.all_right (p.eval ρ) (fun x => q.eval (push x ρ)))

/-- The left prefix is pulled first; its binders cannot capture the right input. -/
def combine (op : Join) : {n : ℕ} → Prenex n → Prenex n → Prenex n
  | _, .matrix p, q => combineMatrix op p q
  | _, .ex p, q => .ex (combine op p (q.rename Fin.succ))
  | _, .all p, q => .all (combine op p (q.rename Fin.succ))

theorem combine_correct (op : Join) : {n : ℕ} → (p q : Prenex n) → (ρ : Env n) →
    (combine op p q).eval ρ ↔ op.prop (p.eval ρ) (q.eval ρ)
  | _, .matrix p, q, ρ => combineMatrix_correct op p q ρ
  | _, .ex p, q, ρ => by
    change (∃ x, (combine op p (q.rename Fin.succ)).eval (push x ρ)) ↔ _
    have h (x : ℕ) : (combine op p (q.rename Fin.succ)).eval (push x ρ) ↔
        op.prop (p.eval (push x ρ)) (q.eval ρ) := by
      simpa only [Prenex.rename_lift] using combine_correct op p (q.rename Fin.succ) (push x ρ)
    exact (exists_congr h).trans (op.exists_left (fun x => p.eval (push x ρ)) (q.eval ρ))
  | _, .all p, q, ρ => by
    change (∀ x, (combine op p (q.rename Fin.succ)).eval (push x ρ)) ↔ _
    have h (x : ℕ) : (combine op p (q.rename Fin.succ)).eval (push x ρ) ↔
        op.prop (p.eval (push x ρ)) (q.eval ρ) := by
      simpa only [Prenex.rename_lift] using combine_correct op p (q.rename Fin.succ) (push x ρ)
    exact (forall_congr' h).trans (op.all_left (fun x => p.eval (push x ρ)) (q.eval ρ))

def prenex : {n : ℕ} → Formula n → Prenex n
  | _, .atom a => .matrix (.atom a)
  | _, .top => .matrix .top
  | _, .bot => .matrix .bot
  | _, .neg p => (prenex p).negate
  | _, .conj p q => combine .conj (prenex p) (prenex q)
  | _, .disj p q => combine .disj (prenex p) (prenex q)
  | _, .imp p q => combine .disj (prenex p).negate (prenex q)
  | _, .iff p q => combine .conj
      (combine .disj (prenex p).negate (prenex q))
      (combine .disj (prenex q).negate (prenex p))
  | _, .ex p => .ex (prenex p)
  | _, .all p => .all (prenex p)

theorem prenex_correct : {n : ℕ} → (f : Formula n) → (ρ : Env n) →
    (prenex f).eval ρ ↔ f.eval ρ
  | _, .atom a, ρ => Iff.rfl
  | _, .top, ρ => Iff.rfl
  | _, .bot, ρ => Iff.rfl
  | _, .neg p, ρ => (Prenex.negate_correct _ ρ).trans (not_congr (prenex_correct p ρ))
  | _, .conj p q, ρ =>
    (combine_correct .conj _ _ ρ).trans (and_congr (prenex_correct p ρ) (prenex_correct q ρ))
  | _, .disj p q, ρ =>
    (combine_correct .disj _ _ ρ).trans (or_congr (prenex_correct p ρ) (prenex_correct q ρ))
  | _, .imp p q, ρ => by
    classical
    change (combine .disj (prenex p).negate (prenex q)).eval ρ ↔ _
    rw [combine_correct, Join.prop, Prenex.negate_correct, prenex_correct p, prenex_correct q]
    change (¬ p.eval ρ ∨ q.eval ρ) ↔ (p.eval ρ → q.eval ρ)
    tauto
  | _, .iff p q, ρ => by
    classical
    change (combine .conj _ _).eval ρ ↔ _
    simp only [combine_correct, Join.prop, Prenex.negate_correct, prenex_correct p, prenex_correct q]
    change ((¬ p.eval ρ ∨ q.eval ρ) ∧ (¬ q.eval ρ ∨ p.eval ρ)) ↔ (p.eval ρ ↔ q.eval ρ)
    tauto
  | _, .ex p, ρ => exists_congr (fun x => prenex_correct p (push x ρ))
  | _, .all p, ρ => forall_congr' (fun x => prenex_correct p (push x ρ))

def Prenex.render : {n : ℕ} → Prenex n → Formula n
  | _, .matrix q => Step9.embedQF q
  | _, .ex p => .ex p.render
  | _, .all p => .all p.render

theorem Prenex.render_correct : {n : ℕ} → (p : Prenex n) → (ρ : Env n) →
    p.render.eval ρ ↔ p.eval ρ
  | _, .matrix q, ρ => Step9.embedQF_correct q ρ
  | _, .ex p, ρ => exists_congr (fun x => Prenex.render_correct p (push x ρ))
  | _, .all p, ρ => forall_congr' (fun x => Prenex.render_correct p (push x ρ))

/-- Negations may separate existential binders; the terminal matrix is DNF. -/
inductive ExistentialForm : ℕ → Type where
  | matrix {n : ℕ} : Yasuhara.DNF n → ExistentialForm n
  | ex {n : ℕ} : ExistentialForm (n + 1) → ExistentialForm n
  | neg {n : ℕ} : ExistentialForm n → ExistentialForm n

def ExistentialForm.eval : {n : ℕ} → ExistentialForm n → Env n → Prop
  | _, .matrix d, ρ => dnfEval d ρ
  | _, .ex p, ρ => ∃ x, p.eval (push x ρ)
  | _, .neg p, ρ => ¬ p.eval ρ

def toExistential : {n : ℕ} → Prenex n → Bool → ExistentialForm n
  | _, .matrix q, b => .matrix (normalize q b)
  | _, .ex p, b => if b then .neg (.ex (toExistential p false)) else .ex (toExistential p false)
  | _, .all p, b => if b then .ex (toExistential p true) else .neg (.ex (toExistential p true))

theorem toExistential_correct : {n : ℕ} → (p : Prenex n) → (b : Bool) → (ρ : Env n) →
    (toExistential p b).eval ρ ↔ if b then ¬ p.eval ρ else p.eval ρ
  | _, .matrix q, b, ρ => normalize_correct q b ρ
  | _, .ex p, b, ρ => by
    cases b with
    | false => exact exists_congr (fun x => toExistential_correct p false (push x ρ))
    | true => exact not_congr (exists_congr (fun x => toExistential_correct p false (push x ρ)))
  | _, .all p, b, ρ => by
    classical
    have h := exists_congr (fun x => toExistential_correct p true (push x ρ))
    cases b with
    | false =>
      change (¬ ∃ x, (toExistential p true).eval (push x ρ)) ↔ ∀ x, p.eval (push x ρ)
      simpa only [ite_true, not_exists, not_not] using not_congr h
    | true =>
      change (∃ x, (toExistential p true).eval (push x ρ)) ↔ ¬ ∀ x, p.eval (push x ρ)
      exact h.trans not_forall.symm

def ExistentialForm.render : {n : ℕ} → ExistentialForm n → Formula n
  | _, .matrix d => Step9.render d
  | _, .ex p => .ex p.render
  | _, .neg p => .neg p.render

theorem ExistentialForm.render_correct : {n : ℕ} → (p : ExistentialForm n) → (ρ : Env n) →
    p.render.eval ρ ↔ p.eval ρ
  | _, .matrix d, ρ => Step9.render_correct d ρ
  | _, .ex p, ρ => exists_congr (fun x => ExistentialForm.render_correct p (push x ρ))
  | _, .neg p, ρ => not_congr (ExistentialForm.render_correct p ρ)

def Prenex.binders : {n : ℕ} → Prenex n → ℕ
  | _, .matrix _ => 0
  | _, .ex p => 1 + p.binders
  | _, .all p => 1 + p.binders

def ExistentialForm.binders : {n : ℕ} → ExistentialForm n → ℕ
  | _, .matrix _ => 0
  | _, .ex p => 1 + p.binders
  | _, .neg p => p.binders

theorem toExistential_binders : {n : ℕ} → (p : Prenex n) → (b : Bool) →
    (toExistential p b).binders = p.binders
  | _, .matrix q, b => rfl
  | _, .ex p, b => by
    cases b <;> simp [toExistential, ExistentialForm.binders, Prenex.binders, toExistential_binders p false]
  | _, .all p, b => by
    cases b <;> simp [toExistential, ExistentialForm.binders, Prenex.binders, toExistential_binders p true]

theorem ExistentialForm.render_binders : {n : ℕ} → (p : ExistentialForm n) →
    p.render.quantifierCount = p.binders
  | _, .matrix d => Step9.render_quantifiers d
  | _, .ex p => by
    change 1 + p.render.quantifierCount = 1 + p.binders
    rw [ExistentialForm.render_binders p]
  | _, .neg p => ExistentialForm.render_binders p

def existentialNormalForm {n : ℕ} (f : Formula n) : ExistentialForm n :=
  toExistential (prenex f) false

theorem existentialNormalForm_correct {n : ℕ} (f : Formula n) (ρ : Env n) :
    (existentialNormalForm f).eval ρ ↔ f.eval ρ :=
  (toExistential_correct (prenex f) false ρ).trans (prenex_correct f ρ)

def preprocess {n : ℕ} (f : Formula n) : Formula n := (existentialNormalForm f).render

theorem preprocess_correct {n : ℕ} (f : Formula n) : Formula.Equiv (preprocess f) f :=
  fun ρ => (ExistentialForm.render_correct _ ρ).trans (existentialNormalForm_correct f ρ)

theorem preprocess_binders {n : ℕ} (f : Formula n) :
    (preprocess f).quantifierCount = (prenex f).binders := by
  change (existentialNormalForm f).render.quantifierCount = _
  rw [ExistentialForm.render_binders]
  exact toExistential_binders (prenex f) false

/-- Historical preprocessing followed by the actual explicit nine-step driver. -/
def eliminate {n : ℕ} (f : Formula n) : QF n := Iteration.eliminate (preprocess f)

theorem eliminate_correct {n : ℕ} (f : Formula n) (ρ : Env n) :
    (eliminate f).eval ρ ↔ f.eval ρ :=
  (Iteration.eliminate_correct _ ρ).trans (preprocess_correct f ρ)

theorem elimination_passes {n : ℕ} (f : Formula n) :
    Iteration.passCount (preprocess f) = (prenex f).binders := by
  rw [Iteration.passCount_eq, preprocess_binders]

def checkOriginal (f : Original.Syntax 0) : Bool := (eliminate (Original.toCore f)).check emptyEnv

theorem checkOriginal_correct (f : Original.Syntax 0) :
    checkOriginal f = true ↔ Original.eval f emptyEnv :=
  (QF.check_correct _ _).trans ((eliminate_correct _ _).trans (Original.toCore_correct f emptyEnv))

theorem preprocess_context_correct {n m : ℕ} (c : Context n m) (f : Formula m) :
    Formula.Equiv (c.plug (preprocess f)) (c.plug f) :=
  c.preserves_equiv (preprocess_correct f)

/-! Small structural regressions: pulling a binder must shift an unrelated free
variable. The test is syntactic, so accidental capture cannot pass by coincidence. -/

theorem pull_left_shifts_right :
    combine .conj
      (Prenex.ex (.matrix (.atom (.eq (.var 0) (.var 1)))))
      (.matrix (.atom (.eq (.var 0) .zero)) : Prenex 1) =
    .ex (.matrix (.conj (.atom (.eq (.var 0) (.var 1))) (.atom (.eq (.var 1) .zero)))) := rfl

theorem pull_right_shifts_left :
    (combine .disj (.matrix (.atom (.eq (.var 0) .zero)))
      (Prenex.all (.matrix (.atom (.eq (.var 0) (.var 1))))) : Prenex 1) =
    .all (.matrix (.disj (.atom (.eq (.var 1) .zero)) (.atom (.eq (.var 0) (.var 1))))) := rfl

theorem closed_alternation_regression :
    checkOriginal (.all (.ex (.eq (.var 0) (.var 1)))) = true := by
  apply (checkOriginal_correct _).mpr
  change ∀ x : ℕ, ∃ y : ℕ, y = x
  intro x
  exact ⟨x, rfl⟩

theorem empty_domain_is_not_assumed :
    (∃ _ : ℕ, Join.disj.prop False True) ↔ Join.disj.prop (∃ _ : ℕ, False) True :=
  Join.exists_left .disj (fun _ => False) True

end YuTong.Presburger.Yasuhara.Preprocessing
