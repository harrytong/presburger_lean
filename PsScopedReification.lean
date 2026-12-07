module

public import PsSelectiveEquality

/-!
Fresh-name reification and reverse logical-axiom witnesses.
Reification works at every scope, including zero. The existing toScoped API
uses a total map Nat -> Fin n, so its syntactic round-trip theorem requires
such a map; a canonical corollary is provided at positive scopes.
These are syntax and logical-axiom results, not reverse proof translation.
Whole-proof translation still needs bound-name renaming compatibility.
Lean compilation and kernel axiom inspection are pending.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger
namespace PsNamed

def extendNames {n : ℕ} (names : Fin n → ℕ) (x : ℕ) : Fin (n + 1) → ℕ :=
  Fin.cases x names

def NamesBelow {n : ℕ} (names : Fin n → ℕ) (k : ℕ) : Prop := ∀ i, names i < k

theorem extendNames_below {n : ℕ} (names : Fin n → ℕ) (k : ℕ)
    (h : NamesBelow names k) : NamesBelow (extendNames names k) (k + 1) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Nat.lt_succ_self k
  · exact Nat.lt_trans (h j) (Nat.lt_succ_self k)

def reifyTerm {n : ℕ} (names : Fin n → ℕ) : Term n → NTerm
  | .zero => .zero
  | .var i => .var (names i)
  | .succ t => .succ (reifyTerm names t)
  | .add s t => .add (reifyTerm names s) (reifyTerm names t)

/-- k is the next binder name. Each nested quantifier advances it by one. -/
def reifyFormula : {n : ℕ} → (k : ℕ) → (Fin n → ℕ) → Original.Syntax n → NFormula
  | _, _, names, .eq s t => .eq (reifyTerm names s) (reifyTerm names t)
  | _, k, names, .neg A => .neg (reifyFormula k names A)
  | _, k, names, .conj A B => .conj (reifyFormula k names A) (reifyFormula k names B)
  | _, k, names, .disj A B => .disj (reifyFormula k names A) (reifyFormula k names B)
  | _, k, names, .imp A B => .imp (reifyFormula k names A) (reifyFormula k names B)
  | _, k, names, .iff A B => .iff (reifyFormula k names A) (reifyFormula k names B)
  | _, k, names, .ex A => .ex k (reifyFormula (k + 1) (extendNames names k) A)
  | _, k, names, .all A => .all k (reifyFormula (k + 1) (extendNames names k) A)

theorem reifyTerm_occurs {n : ℕ} (names : Fin n → ℕ) (t : Term n) (x : ℕ) :
    occurs x (reifyTerm names t) → ∃ i, names i = x := by
  induction t with
  | zero => intro h; exact h.elim
  | var i => intro h; exact ⟨i, h.symm⟩
  | succ t ih => exact ih
  | add s t ihs iht =>
      intro h
      rcases h with h | h
      · exact ihs h
      · exact iht h

theorem reifyTerm_occurs_below {n : ℕ} (names : Fin n → ℕ) (t : Term n) (k : ℕ)
    (h : NamesBelow names k) : ∀ x, occurs x (reifyTerm names t) → x < k := by
  intro x hx
  obtain ⟨i, rfl⟩ := reifyTerm_occurs names t x hx
  exact h i

theorem reifyFormula_free : {n : ℕ} → (A : Original.Syntax n) → (k : ℕ) →
    (names : Fin n → ℕ) → (x : ℕ) →
    free x (reifyFormula k names A) → ∃ i, names i = x
  | _, .eq s t, k, names, x, h => by
      rcases h with h | h
      · exact reifyTerm_occurs names s x h
      · exact reifyTerm_occurs names t x h
  | _, .neg A, k, names, x, h => reifyFormula_free A k names x h
  | _, .conj A B, k, names, x, h => by
      rcases h with h | h
      · exact reifyFormula_free A k names x h
      · exact reifyFormula_free B k names x h
  | _, .disj A B, k, names, x, h => by
      rcases h with h | h
      · exact reifyFormula_free A k names x h
      · exact reifyFormula_free B k names x h
  | _, .imp A B, k, names, x, h => by
      rcases h with h | h
      · exact reifyFormula_free A k names x h
      · exact reifyFormula_free B k names x h
  | _, .iff A B, k, names, x, h => by
      rcases h with h | h
      · exact reifyFormula_free A k names x h
      · exact reifyFormula_free B k names x h
  | _, .ex A, k, names, x, h => by
      obtain ⟨i, hi⟩ := reifyFormula_free A (k + 1) (extendNames names k) x h.2
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro he
        exact (h.1 he.symm).elim
      · intro he
        exact ⟨j, he⟩
  | _, .all A, k, names, x, h => by
      obtain ⟨i, hi⟩ := reifyFormula_free A (k + 1) (extendNames names k) x h.2
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro he
        exact (h.1 he.symm).elim
      · intro he
        exact ⟨j, he⟩

theorem reifyFormula_free_below {n : ℕ} (A : Original.Syntax n) (k : ℕ)
    (names : Fin n → ℕ) (h : NamesBelow names k) :
    ∀ x, free x (reifyFormula k names A) → x < k := by
  intro x hx
  obtain ⟨i, rfl⟩ := reifyFormula_free A k names x hx
  exact h i

theorem reifyFormula_binder_fresh {n : ℕ} (A : Original.Syntax n) (k : ℕ)
    (names : Fin n → ℕ) (h : NamesBelow names k) :
    ¬ free k (reifyFormula k names A) := by
  intro hf
  exact (Nat.lt_irrefl k) (reifyFormula_free_below A k names h k hf)

/-- A closed scoped formula reifies to a named sentence, even at scope zero. -/
theorem reifyFormula_closed (A : Original.Syntax 0) (k : ℕ) (names : Fin 0 → ℕ) :
    ∀ x, ¬ free x (reifyFormula k names A) := by
  intro x hx
  obtain ⟨i, _⟩ := reifyFormula_free A k names x hx
  exact Fin.elim0 i

theorem reifyFormula_freeFor : {n : ℕ} → (A : Original.Syntax n) → (k : ℕ) →
    (names : Fin n → ℕ) → (x : ℕ) → (t : NTerm) → x < k →
    (∀ z, occurs z t → z < k) → FreeFor x t (reifyFormula k names A)
  | _, .eq _ _, _, _, _, _, _, _ => True.intro
  | _, .neg A, k, names, x, t, hx, ht => reifyFormula_freeFor A k names x t hx ht
  | _, .conj A B, k, names, x, t, hx, ht =>
      ⟨reifyFormula_freeFor A k names x t hx ht, reifyFormula_freeFor B k names x t hx ht⟩
  | _, .disj A B, k, names, x, t, hx, ht =>
      ⟨reifyFormula_freeFor A k names x t hx ht, reifyFormula_freeFor B k names x t hx ht⟩
  | _, .imp A B, k, names, x, t, hx, ht =>
      ⟨reifyFormula_freeFor A k names x t hx ht, reifyFormula_freeFor B k names x t hx ht⟩
  | _, .iff A B, k, names, x, t, hx, ht =>
      ⟨reifyFormula_freeFor A k names x t hx ht, reifyFormula_freeFor B k names x t hx ht⟩
  | _, .ex A, k, names, x, t, hx, ht => by
      have hkx : k ≠ x := by omega
      rw [reifyFormula, FreeFor, ite_eq_right hkx]
      refine ⟨reifyFormula_freeFor A (k + 1) (extendNames names k) x t
        (Nat.lt_trans hx (Nat.lt_succ_self k))
        (fun z hz => Nat.lt_trans (ht z hz) (Nat.lt_succ_self k)), ?_⟩
      intro _ hk
      exact (Nat.lt_irrefl k) (ht k hk)
  | _, .all A, k, names, x, t, hx, ht => by
      have hkx : k ≠ x := by omega
      rw [reifyFormula, FreeFor, ite_eq_right hkx]
      refine ⟨reifyFormula_freeFor A (k + 1) (extendNames names k) x t
        (Nat.lt_trans hx (Nat.lt_succ_self k))
        (fun z hz => Nat.lt_trans (ht z hz) (Nat.lt_succ_self k)), ?_⟩
      intro _ hk
      exact (Nat.lt_irrefl k) (ht k hk)

theorem bindIndex_extendNames {n : ℕ} (names : Fin n → ℕ) (f : ℕ → Fin n)
    (k : ℕ) (hb : NamesBelow names k) (hinv : ∀ i, f (names i) = i) :
    ∀ i, bindIndex f k (extendNames names k i) = i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [extendNames, bindIndex]
  · have hj : names j ≠ k := Nat.ne_of_lt (hb j)
    simp [extendNames, bindIndex, hj, hinv j]

theorem reifyTerm_roundtrip {n : ℕ} (t : Term n) (names : Fin n → ℕ)
    (f : ℕ → Fin n) (hinv : ∀ i, f (names i) = i) :
    toScopedTerm f (reifyTerm names t) = t := by
  induction t with
  | zero => rfl
  | var i => exact congrArg Term.var (hinv i)
  | succ t ih => exact congrArg Term.succ ih
  | add s t ihs iht => exact congrArg₂ Term.add ihs iht

theorem reifyFormula_roundtrip : {n : ℕ} → (A : Original.Syntax n) → (k : ℕ) →
    (names : Fin n → ℕ) → (f : ℕ → Fin n) → NamesBelow names k →
    (∀ i, f (names i) = i) → toScoped f (reifyFormula k names A) = A
  | _, .eq s t, _k, names, f, _hb, hi => congrArg₂ Original.Syntax.eq
      (reifyTerm_roundtrip s names f hi) (reifyTerm_roundtrip t names f hi)
  | _, .neg A, k, names, f, hb, hi =>
      congrArg Original.Syntax.neg (reifyFormula_roundtrip A k names f hb hi)
  | _, .conj A B, k, names, f, hb, hi => congrArg₂ Original.Syntax.conj
      (reifyFormula_roundtrip A k names f hb hi) (reifyFormula_roundtrip B k names f hb hi)
  | _, .disj A B, k, names, f, hb, hi => congrArg₂ Original.Syntax.disj
      (reifyFormula_roundtrip A k names f hb hi) (reifyFormula_roundtrip B k names f hb hi)
  | _, .imp A B, k, names, f, hb, hi => congrArg₂ Original.Syntax.imp
      (reifyFormula_roundtrip A k names f hb hi) (reifyFormula_roundtrip B k names f hb hi)
  | _, .iff A B, k, names, f, hb, hi => congrArg₂ Original.Syntax.iff
      (reifyFormula_roundtrip A k names f hb hi) (reifyFormula_roundtrip B k names f hb hi)
  | _, .ex A, k, names, f, hb, hi => congrArg Original.Syntax.ex
      (reifyFormula_roundtrip A (k + 1) (extendNames names k) (bindIndex f k)
        (extendNames_below names k hb) (bindIndex_extendNames names f k hb hi))
  | _, .all A, k, names, f, hb, hi => congrArg Original.Syntax.all
      (reifyFormula_roundtrip A (k + 1) (extendNames names k) (bindIndex f k)
        (extendNames_below names k hb) (bindIndex_extendNames names f k hb hi))

theorem reifyFormula_expand : {n : ℕ} → (A : Original.Syntax n) → (k : ℕ) →
    (names : Fin n → ℕ) →
    reifyFormula k names (PsCalculus.expand A) = expand (reifyFormula k names A)
  | _, .eq _ _, _, _ => rfl
  | _, .neg A, k, names => congrArg NFormula.neg (reifyFormula_expand A k names)
  | _, .imp A B, k, names => congrArg₂ NFormula.imp
      (reifyFormula_expand A k names) (reifyFormula_expand B k names)
  | _, .conj A B, k, names => by
      simp only [PsCalculus.expand, reifyFormula, expand,
        reifyFormula_expand A k names, reifyFormula_expand B k names]
  | _, .disj A B, k, names => by
      simp only [PsCalculus.expand, reifyFormula, expand,
        reifyFormula_expand A k names, reifyFormula_expand B k names]
  | _, .iff A B, k, names => by
      simp only [PsCalculus.expand, reifyFormula, expand,
        reifyFormula_expand A k names, reifyFormula_expand B k names]
  | _, .ex A, k, names => by
      simp only [PsCalculus.expand, reifyFormula, expand,
        reifyFormula_expand A (k + 1) (extendNames names k)]
  | _, .all A, k, names => by
      simp only [PsCalculus.expand, reifyFormula, expand,
        reifyFormula_expand A (k + 1) (extendNames names k)]

theorem reifyTerm_eval {n : ℕ} (t : Term n) (names : Fin n → ℕ) (ρ : Assignment) :
    termEval (reifyTerm names t) ρ = t.eval (fun i => ρ (names i)) := by
  induction t with
  | zero => rfl
  | var i => rfl
  | succ t ih => exact congrArg (fun v : ℕ => v + 1) ih
  | add s t ihs iht => exact congrArg₂ Nat.add ihs iht

theorem update_extendNames {n : ℕ} (names : Fin n → ℕ) (k v : ℕ) (ρ : Assignment)
    (hb : NamesBelow names k) :
    (fun i => update ρ k v (extendNames names k i)) = push v (fun i => ρ (names i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [extendNames, update, push_zero]
  · simp [extendNames, update, Nat.ne_of_lt (hb j), push_succ]

/-- Semantic compatibility includes closed formulas: no map to Fin 0 is used. -/
theorem reifyFormula_eval : {n : ℕ} → (A : Original.Syntax n) → (k : ℕ) →
    (names : Fin n → ℕ) → NamesBelow names k → (ρ : Assignment) →
    (eval (reifyFormula k names A) ρ ↔ Original.eval A (fun i => ρ (names i)))
  | _, .eq s t, k, names, hb, ρ => by
      simp only [reifyFormula, eval, Original.eval, reifyTerm_eval]
  | _, .neg A, k, names, hb, ρ => not_congr (reifyFormula_eval A k names hb ρ)
  | _, .conj A B, k, names, hb, ρ => and_congr
      (reifyFormula_eval A k names hb ρ) (reifyFormula_eval B k names hb ρ)
  | _, .disj A B, k, names, hb, ρ => or_congr
      (reifyFormula_eval A k names hb ρ) (reifyFormula_eval B k names hb ρ)
  | _, .imp A B, k, names, hb, ρ => by
      simp only [reifyFormula, eval, Original.eval,
        reifyFormula_eval A k names hb ρ, reifyFormula_eval B k names hb ρ]
  | _, .iff A B, k, names, hb, ρ => by
      simp only [reifyFormula, eval, Original.eval,
        reifyFormula_eval A k names hb ρ, reifyFormula_eval B k names hb ρ]
  | _, .ex A, k, names, hb, ρ => by
      change (∃ v, eval (reifyFormula (k + 1) (extendNames names k) A) (update ρ k v)) ↔ _
      apply exists_congr
      intro v
      rw [reifyFormula_eval A (k + 1) (extendNames names k)
        (extendNames_below names k hb), update_extendNames names k v ρ hb]
  | _, .all A, k, names, hb, ρ => by
      change (∀ v, eval (reifyFormula (k + 1) (extendNames names k) A) (update ρ k v)) ↔ _
      apply forall_congr'
      intro v
      rw [reifyFormula_eval A (k + 1) (extendNames names k)
        (extendNames_below names k hb), update_extendNames names k v ρ hb]

/-- Canonical finite naming: index i has name i; binders start at n. -/
def canonicalReify {n : ℕ} (A : Original.Syntax n) : NFormula :=
  reifyFormula n (fun i => i.val) A

def indexOfName (n : ℕ) (x : ℕ) : Fin (n + 1) :=
  ⟨x % (n + 1), Nat.mod_lt x (Nat.zero_lt_succ n)⟩

theorem indexOfName_val (n : ℕ) (i : Fin (n + 1)) : indexOfName n i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem canonicalReify_roundtrip {n : ℕ} (A : Original.Syntax (n + 1)) :
    toScoped (indexOfName n) (canonicalReify A) = A :=
  reifyFormula_roundtrip A (n + 1) (fun i => i.val) (indexOfName n)
    (fun i => i.isLt) (indexOfName_val n)

theorem canonicalReify_eval {n : ℕ} (A : Original.Syntax n) (ρ : Assignment) :
    eval (canonicalReify A) ρ ↔ Original.eval A (fun i => ρ i.val) :=
  reifyFormula_eval A n (fun i => i.val) (fun i => i.isLt) ρ

theorem canonicalReify_sentence (A : Original.Syntax 0) :
    ∀ x, ¬ free x (canonicalReify A) := reifyFormula_closed A 0 (fun i => i.val)

/-- Explicit named witnesses for each scoped logical scheme. Their translations
are literal syntax equalities, not merely equalities of truth values. -/
theorem logicalAxiom_named_witness {n : ℕ} {A : Original.Syntax n}
    (h : PsCalculus.LogicalAxiom A) (k : ℕ) (names : Fin n → ℕ)
    (f : ℕ → Fin n) (hb : NamesBelow names k) (hi : ∀ i, f (names i) = i) :
    ∃ B, NamedLogicalAxiom B ∧ toScoped f B = A := by
  cases h with
  | k A B =>
      refine ⟨expand (.imp (reifyFormula k names A)
        (.imp (reifyFormula k names B) (reifyFormula k names A))), NamedLogicalAxiom.k _ _, ?_⟩
      simp only [toScoped_expand, toScoped, reifyFormula_roundtrip A k names f hb hi,
        reifyFormula_roundtrip B k names f hb hi]
  | s A B C =>
      refine ⟨expand (.imp (.imp (reifyFormula k names A)
        (.imp (reifyFormula k names B) (reifyFormula k names C)))
        (.imp (.imp (reifyFormula k names A) (reifyFormula k names B))
          (.imp (reifyFormula k names A) (reifyFormula k names C)))),
        NamedLogicalAxiom.s _ _ _, ?_⟩
      simp only [toScoped_expand, toScoped, reifyFormula_roundtrip A k names f hb hi,
        reifyFormula_roundtrip B k names f hb hi, reifyFormula_roundtrip C k names f hb hi]
  | classicalRule A B =>
      refine ⟨expand (.imp (.imp (.neg (reifyFormula k names A)) (.neg (reifyFormula k names B)))
        (.imp (reifyFormula k names B) (reifyFormula k names A))),
        NamedLogicalAxiom.classicalRule _ _, ?_⟩
      simp only [toScoped_expand, toScoped, reifyFormula_roundtrip A k names f hb hi,
        reifyFormula_roundtrip B k names f hb hi]
  | instantiate A t =>
      let C := reifyFormula (k + 1) (extendNames names k) A
      let u := reifyTerm names t
      have hf : FreeFor k u C := reifyFormula_freeFor A (k + 1) (extendNames names k)
        k u (Nat.lt_succ_self k)
        (fun z hz => Nat.lt_trans (reifyTerm_occurs_below names t k hb z hz) (Nat.lt_succ_self k))
      have hC : toScoped (bindIndex f k) C = A :=
        reifyFormula_roundtrip A (k + 1) (extendNames names k) (bindIndex f k)
          (extendNames_below names k hb) (bindIndex_extendNames names f k hb hi)
      refine ⟨expand (.imp (.all k C) (subst k u C)), NamedLogicalAxiom.instantiate k C u hf, ?_⟩
      rw [toScoped_expand]
      change PsCalculus.expand (.imp (.all (toScoped (bindIndex f k) C))
        (toScoped f (subst k u C))) = _
      rw [substitution_translation_eq f C k u hf, hC, reifyTerm_roundtrip t names f hi]
  | freshImplication A B =>
      let C := reifyFormula k names A
      let D := reifyFormula (k + 1) (extendNames names k) B
      have hf : ¬ free k C := reifyFormula_binder_fresh A k names hb
      have hC : toScoped f C = A := reifyFormula_roundtrip A k names f hb hi
      have hD : toScoped (bindIndex f k) D = B :=
        reifyFormula_roundtrip B (k + 1) (extendNames names k) (bindIndex f k)
          (extendNames_below names k hb) (bindIndex_extendNames names f k hb hi)
      refine ⟨expand (.imp (.all k (.imp C D)) (.imp C (.all k D))),
        NamedLogicalAxiom.freshImplication k C D hf, ?_⟩
      rw [toScoped_expand]
      change PsCalculus.expand (.imp (.all (.imp (toScoped (bindIndex f k) C)
        (toScoped (bindIndex f k) D))) (.imp (toScoped f C) (.all (toScoped (bindIndex f k) D)))) = _
      rw [toScoped_bind_fresh f k C hf, hC, hD]
  | equalityReflexivity =>
      refine ⟨expand (.all k (.eq (.var k) (.var k))), NamedLogicalAxiom.equalityReflexivity k, ?_⟩
      simp [toScoped_expand, toScoped, toScopedTerm, bindIndex]
  | equalityReplacement A i j =>
      let C := reifyFormula (k + 1) (extendNames names k) A
      have hC : toScoped (bindIndex f k) C = A :=
        reifyFormula_roundtrip A (k + 1) (extendNames names k) (bindIndex f k)
          (extendNames_below names k hb) (bindIndex_extendNames names f k hb hi)
      have hf : ∀ q : Fin n, FreeFor k (.var (names q)) C := by
        intro q
        apply reifyFormula_freeFor A (k + 1) (extendNames names k) k (.var (names q))
          (Nat.lt_succ_self k)
        intro z hz
        change z = names q at hz
        subst z
        exact Nat.lt_trans (hb q) (Nat.lt_succ_self k)
      refine ⟨expand (.imp (.eq (.var (names i)) (.var (names j)))
        (.iff (subst k (.var (names i)) C) (subst k (.var (names j)) C))),
        NamedLogicalAxiom.equalityReplacement C k (names i) (names j) (hf i) (hf j), ?_⟩
      rw [toScoped_expand]
      change PsCalculus.expand (.imp (.eq (.var (f (names i))) (.var (f (names j))))
        (.iff (toScoped f (subst k (.var (names i)) C))
          (toScoped f (subst k (.var (names j)) C)))) = _
      rw [substitution_translation_eq f C k (.var (names i)) (hf i),
        substitution_translation_eq f C k (.var (names j)) (hf j), hC]
      simp only [toScopedTerm, hi]

theorem logicalAxiom_named_witness_positive {n : ℕ} {A : Original.Syntax (n + 1)}
    (h : PsCalculus.LogicalAxiom A) :
    ∃ B, NamedLogicalAxiom B ∧ toScoped (indexOfName n) B = A :=
  logicalAxiom_named_witness h (n + 1) (fun i => i.val) (indexOfName n)
    (fun i => i.isLt) (indexOfName_val n)

/-- Exact two-way correspondence of logical-axiom instances at positive scopes.
This does not assert a correspondence of arbitrary derivation trees. -/
theorem logicalAxiom_named_iff {n : ℕ} (A : Original.Syntax (n + 1)) :
    PsCalculus.LogicalAxiom A ↔
      ∃ B, NamedLogicalAxiom B ∧ toScoped (indexOfName n) B = A := by
  constructor
  · exact logicalAxiom_named_witness_positive
  · rintro ⟨B, hB, rfl⟩
    exact namedLogicalAxiom_translate (indexOfName n) hB

/-- Reverse axiom witnesses already have one-step named derivations. -/
theorem logicalAxiom_named_derivation {n : ℕ} {A : Original.Syntax (n + 1)}
    (h : PsCalculus.LogicalAxiom A) (Γ : NamedTheory) :
    ∃ B, NamedDerives Γ B ∧ toScoped (indexOfName n) B = A := by
  obtain ⟨B, hB, he⟩ := logicalAxiom_named_witness_positive h
  exact ⟨B, NamedDerives.logical hB, he⟩

end PsNamed
end YuTong.Presburger
