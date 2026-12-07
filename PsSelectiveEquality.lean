module

public import PsNamedCalculus

/-!
Structural selective replacement of free variable occurrences, following the
equality scheme and footnote on Yasuhara p. 236 (with p. 202's free-occurrence
convention). The relation is defined without placeholder contexts. The main
theorem constructs such a context and thereby proves coverage by the checked
named equality scheme. Zero selected occurrences are also permitted.
Local Lean compilation and kernel inspection are pending.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger
namespace PsNamed

/-- A structural choice of occurrences inside a term. -/
inductive TermReplace (x y : ℕ) : NTerm → NTerm → Prop where
  | keep (t : NTerm) : TermReplace x y t t
  | hit : TermReplace x y (.var x) (.var y)
  | succ {s t : NTerm} : TermReplace x y s t → TermReplace x y (.succ s) (.succ t)
  | add {s s' t t' : NTerm} : TermReplace x y s s' → TermReplace x y t t' →
      TermReplace x y (.add s t) (.add s' t')

/-- Select free occurrences of x. Capture by y is ruled out separately by
FreeFor, exactly where the coverage theorem uses the source side condition. -/
inductive FreeReplace (x y : ℕ) : NFormula → NFormula → Prop where
  | keep (A : NFormula) : FreeReplace x y A A
  | eq {s s' t t' : NTerm} : TermReplace x y s s' → TermReplace x y t t' →
      FreeReplace x y (.eq s t) (.eq s' t')
  | neg {A B : NFormula} : FreeReplace x y A B → FreeReplace x y (.neg A) (.neg B)
  | conj {A A' B B' : NFormula} : FreeReplace x y A A' → FreeReplace x y B B' →
      FreeReplace x y (.conj A B) (.conj A' B')
  | disj {A A' B B' : NFormula} : FreeReplace x y A A' → FreeReplace x y B B' →
      FreeReplace x y (.disj A B) (.disj A' B')
  | imp {A A' B B' : NFormula} : FreeReplace x y A A' → FreeReplace x y B B' →
      FreeReplace x y (.imp A B) (.imp A' B')
  | iff {A A' B B' : NFormula} : FreeReplace x y A A' → FreeReplace x y B B' →
      FreeReplace x y (.iff A B) (.iff A' B')
  | ex {A B : NFormula} (w : ℕ) : w ≠ x → FreeReplace x y A B →
      FreeReplace x y (.ex w A) (.ex w B)
  | all {A B : NFormula} (w : ℕ) : w ≠ x → FreeReplace x y A B →
      FreeReplace x y (.all w A) (.all w B)

theorem termSubst_of_not_occurs (s : NTerm) (z : ℕ) (t : NTerm)
    (h : ¬ occurs z s) : termSubst z t s = s := by
  revert h
  induction s with
  | zero => intro _; rfl
  | var w =>
      intro h
      have hw : w ≠ z := Ne.symm h
      simp [termSubst, hw]
  | succ s ih => intro h; exact congrArg NTerm.succ (ih h)
  | add s u ihs ihu =>
      intro h
      exact congrArg₂ NTerm.add (ihs (fun hs => h (Or.inl hs)))
        (ihu (fun hu => h (Or.inr hu)))

theorem subst_of_not_free (A : NFormula) (z : ℕ) (t : NTerm)
    (h : ¬ free z A) : subst z t A = A := by
  revert h
  induction A with
  | eq s u =>
      intro h
      exact congrArg₂ NFormula.eq
        (termSubst_of_not_occurs s z t (fun hs => h (Or.inl hs)))
        (termSubst_of_not_occurs u z t (fun hu => h (Or.inr hu)))
  | neg A ih => intro h; exact congrArg NFormula.neg (ih h)
  | conj A B ihA ihB =>
      intro h
      exact congrArg₂ NFormula.conj (ihA (fun ha => h (Or.inl ha)))
        (ihB (fun hb => h (Or.inr hb)))
  | disj A B ihA ihB =>
      intro h
      exact congrArg₂ NFormula.disj (ihA (fun ha => h (Or.inl ha)))
        (ihB (fun hb => h (Or.inr hb)))
  | imp A B ihA ihB =>
      intro h
      exact congrArg₂ NFormula.imp (ihA (fun ha => h (Or.inl ha)))
        (ihB (fun hb => h (Or.inr hb)))
  | iff A B ihA ihB =>
      intro h
      exact congrArg₂ NFormula.iff (ihA (fun ha => h (Or.inl ha)))
        (ihB (fun hb => h (Or.inr hb)))
  | ex w A ih =>
      intro h
      by_cases hw : w = z
      · simp [subst, hw]
      · rw [subst, ite_eq_right hw]
        exact congrArg (NFormula.ex w) (ih (fun ha => h ⟨Ne.symm hw, ha⟩))
  | all w A ih =>
      intro h
      by_cases hw : w = z
      · simp [subst, hw]
      · rw [subst, ite_eq_right hw]
        exact congrArg (NFormula.all w) (ih (fun ha => h ⟨Ne.symm hw, ha⟩))

theorem freeFor_of_not_free (A : NFormula) (z : ℕ) (t : NTerm)
    (h : ¬ free z A) : FreeFor z t A := by
  revert h
  induction A with
  | eq s u => intro _; trivial
  | neg A ih => intro h; exact ih h
  | conj A B ihA ihB =>
      intro h
      exact ⟨ihA (fun ha => h (Or.inl ha)), ihB (fun hb => h (Or.inr hb))⟩
  | disj A B ihA ihB =>
      intro h
      exact ⟨ihA (fun ha => h (Or.inl ha)), ihB (fun hb => h (Or.inr hb))⟩
  | imp A B ihA ihB =>
      intro h
      exact ⟨ihA (fun ha => h (Or.inl ha)), ihB (fun hb => h (Or.inr hb))⟩
  | iff A B ihA ihB =>
      intro h
      exact ⟨ihA (fun ha => h (Or.inl ha)), ihB (fun hb => h (Or.inr hb))⟩
  | ex w A ih =>
      intro h
      by_cases hw : w = z
      · simp [FreeFor, hw]
      · rw [FreeFor, ite_eq_right hw]
        have ha : ¬ free z A := fun ha => h ⟨Ne.symm hw, ha⟩
        exact ⟨ih ha, fun hf => (ha hf).elim⟩
  | all w A ih =>
      intro h
      by_cases hw : w = z
      · simp [FreeFor, hw]
      · rw [FreeFor, ite_eq_right hw]
        have ha : ¬ free z A := fun ha => h ⟨Ne.symm hw, ha⟩
        exact ⟨ih ha, fun hf => (ha hf).elim⟩

theorem termReplace_of_not_occurs {x y : ℕ} {s t : NTerm}
    (h : TermReplace x y s t) : ¬ occurs x s → t = s := by
  induction h with
  | keep t => intro _; rfl
  | hit => intro h; exact (h rfl).elim
  | succ h ih => intro hn; exact congrArg NTerm.succ (ih hn)
  | add hs ht ihs iht =>
      intro hn
      exact congrArg₂ NTerm.add (ihs (fun h => hn (Or.inl h)))
        (iht (fun h => hn (Or.inr h)))

theorem freeReplace_of_not_free {x y : ℕ} {A B : NFormula}
    (h : FreeReplace x y A B) : ¬ free x A → B = A := by
  induction h with
  | keep A => intro _; rfl
  | eq hs ht =>
      intro hn
      exact congrArg₂ NFormula.eq
        (termReplace_of_not_occurs hs (fun h => hn (Or.inl h)))
        (termReplace_of_not_occurs ht (fun h => hn (Or.inr h)))
  | neg h ih => intro hn; exact congrArg NFormula.neg (ih hn)
  | conj hA hB ihA ihB =>
      intro hn
      exact congrArg₂ NFormula.conj (ihA (fun h => hn (Or.inl h)))
        (ihB (fun h => hn (Or.inr h)))
  | disj hA hB ihA ihB =>
      intro hn
      exact congrArg₂ NFormula.disj (ihA (fun h => hn (Or.inl h)))
        (ihB (fun h => hn (Or.inr h)))
  | imp hA hB ihA ihB =>
      intro hn
      exact congrArg₂ NFormula.imp (ihA (fun h => hn (Or.inl h)))
        (ihB (fun h => hn (Or.inr h)))
  | iff hA hB ihA ihB =>
      intro hn
      exact congrArg₂ NFormula.iff (ihA (fun h => hn (Or.inl h)))
        (ihB (fun h => hn (Or.inr h)))
  | ex w hw h ih =>
      intro hn
      exact congrArg (NFormula.ex w) (ih (fun ha => hn ⟨Ne.symm hw, ha⟩))
  | all w hw h ih =>
      intro hn
      exact congrArg (NFormula.all w) (ih (fun ha => hn ⟨Ne.symm hw, ha⟩))


/-- Selecting every occurrence in a term gives ordinary substitution. -/
theorem termReplace_all (t : NTerm) (x y : ℕ) :
    TermReplace x y t (termSubst x (.var y) t) := by
  induction t with
  | zero => exact TermReplace.keep _
  | var w =>
      by_cases hw : w = x
      · subst w
        rw [termSubst, ite_eq_left rfl]
        exact TermReplace.hit
      · rw [termSubst, ite_eq_right hw]
        exact TermReplace.keep _
  | succ t ih => exact TermReplace.succ ih
  | add s t ihs iht => exact TermReplace.add ihs iht

/-- Selecting every free occurrence gives the existing named substitution. -/
theorem freeReplace_all (A : NFormula) (x y : ℕ) :
    FreeReplace x y A (subst x (.var y) A) := by
  induction A with
  | eq s t => exact FreeReplace.eq (termReplace_all s x y) (termReplace_all t x y)
  | neg A ih => exact FreeReplace.neg ih
  | conj A B ihA ihB => exact FreeReplace.conj ihA ihB
  | disj A B ihA ihB => exact FreeReplace.disj ihA ihB
  | imp A B ihA ihB => exact FreeReplace.imp ihA ihB
  | iff A B ihA ihB => exact FreeReplace.iff ihA ihB
  | ex w A ih =>
      by_cases hw : w = x
      · rw [subst, ite_eq_left hw]
        exact FreeReplace.keep _
      · rw [subst, ite_eq_right hw]
        exact FreeReplace.ex w hw ih
  | all w A ih =>
      by_cases hw : w = x
      · rw [subst, ite_eq_left hw]
        exact FreeReplace.keep _
      · rw [subst, ite_eq_right hw]
        exact FreeReplace.all w hw ih

/-- A context marks precisely the selected free occurrences using z. -/
def PresentsReplacement (z x y : ℕ) (A B C : NFormula) : Prop :=
  subst z (.var x) C = A ∧ subst z (.var y) C = B ∧
    FreeFor z (.var x) C ∧ FreeFor z (.var y) C

theorem presentsReplacement_keep (A : NFormula) (z x y : ℕ)
    (hz : nameBound A ≤ z) : PresentsReplacement z x y A A A := by
  have hn : ¬ free z A := by
    intro h
    have hl := free_lt_nameBound A z h
    omega
  exact ⟨subst_of_not_free A z (.var x) hn, subst_of_not_free A z (.var y) hn,
    freeFor_of_not_free A z (.var x) hn, freeFor_of_not_free A z (.var y) hn⟩

theorem termReplace_context {x y : ℕ} {s t : NTerm} (h : TermReplace x y s t) :
    ∀ z, termBound s ≤ z → ∃ c : NTerm,
      termSubst z (.var x) c = s ∧ termSubst z (.var y) c = t := by
  induction h with
  | keep t =>
      intro z hz
      have hn : ¬ occurs z t := by
        intro h
        have hl := occurs_lt_termBound t z h
        omega
      exact ⟨t, termSubst_of_not_occurs t z (.var x) hn,
        termSubst_of_not_occurs t z (.var y) hn⟩
  | hit =>
      intro z _
      exact ⟨.var z, by simp [termSubst], by simp [termSubst]⟩
  | succ h ih =>
      intro z hz
      obtain ⟨c, hx, hy⟩ := ih z hz
      exact ⟨.succ c, congrArg NTerm.succ hx, congrArg NTerm.succ hy⟩
  | @add s s' t t' hs ht ihs iht =>
      intro z hz
      obtain ⟨c, cx, cy⟩ := ihs z (Nat.le_trans (Nat.le_max_left _ _) hz)
      obtain ⟨d, dx, dy⟩ := iht z (Nat.le_trans (Nat.le_max_right _ _) hz)
      exact ⟨.add c d, congrArg₂ NTerm.add cx dx, congrArg₂ NTerm.add cy dy⟩

theorem presentsReplacement_ex {z x y w : ℕ} {A B C : NFormula}
    (hz : w ≠ z) (hx : w ≠ x) (hy : w ≠ y)
    (h : PresentsReplacement z x y A B C) :
    PresentsReplacement z x y (.ex w A) (.ex w B) (.ex w C) := by
  rcases h with ⟨hA, hB, hX, hY⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [subst, ite_eq_right hz, hA]
  · rw [subst, ite_eq_right hz, hB]
  · rw [FreeFor, ite_eq_right hz]
    exact ⟨hX, fun _ => hx⟩
  · rw [FreeFor, ite_eq_right hz]
    exact ⟨hY, fun _ => hy⟩

theorem presentsReplacement_all {z x y w : ℕ} {A B C : NFormula}
    (hz : w ≠ z) (hx : w ≠ x) (hy : w ≠ y)
    (h : PresentsReplacement z x y A B C) :
    PresentsReplacement z x y (.all w A) (.all w B) (.all w C) := by
  rcases h with ⟨hA, hB, hX, hY⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [subst, ite_eq_right hz, hA]
  · rw [subst, ite_eq_right hz, hB]
  · rw [FreeFor, ite_eq_right hz]
    exact ⟨hX, fun _ => hx⟩
  · rw [FreeFor, ite_eq_right hz]
    exact ⟨hY, fun _ => hy⟩

/-- Construct a fresh placeholder context from an independent structural
selection. Only the forward free-for condition is needed for this theorem. -/
theorem freeReplace_context {x y : ℕ} {A B : NFormula} (h : FreeReplace x y A B) :
    ∀ z, nameBound A ≤ z → FreeFor x (.var y) A →
      ∃ C, PresentsReplacement z x y A B C := by
  induction h with
  | keep A =>
      intro z hz _
      exact ⟨A, presentsReplacement_keep A z x y hz⟩
  | @eq s s' t t' hs ht =>
      intro z hz _
      obtain ⟨c, cx, cy⟩ := termReplace_context hs z
        (Nat.le_trans (Nat.le_max_left _ _) hz)
      obtain ⟨d, dx, dy⟩ := termReplace_context ht z
        (Nat.le_trans (Nat.le_max_right _ _) hz)
      exact ⟨.eq c d, congrArg₂ NFormula.eq cx dx,
        congrArg₂ NFormula.eq cy dy, True.intro, True.intro⟩
  | neg h ih =>
      intro z hz hf
      obtain ⟨C, hA, hB, hX, hY⟩ := ih z hz hf
      exact ⟨.neg C, congrArg NFormula.neg hA, congrArg NFormula.neg hB, hX, hY⟩
  | conj hA hB ihA ihB =>
      intro z hz hf
      obtain ⟨C, cx, cy, cX, cY⟩ := ihA z
        (Nat.le_trans (Nat.le_max_left _ _) hz) hf.1
      obtain ⟨D, dx, dy, dX, dY⟩ := ihB z
        (Nat.le_trans (Nat.le_max_right _ _) hz) hf.2
      exact ⟨.conj C D, congrArg₂ NFormula.conj cx dx,
        congrArg₂ NFormula.conj cy dy, ⟨cX, dX⟩, ⟨cY, dY⟩⟩
  | disj hA hB ihA ihB =>
      intro z hz hf
      obtain ⟨C, cx, cy, cX, cY⟩ := ihA z
        (Nat.le_trans (Nat.le_max_left _ _) hz) hf.1
      obtain ⟨D, dx, dy, dX, dY⟩ := ihB z
        (Nat.le_trans (Nat.le_max_right _ _) hz) hf.2
      exact ⟨.disj C D, congrArg₂ NFormula.disj cx dx,
        congrArg₂ NFormula.disj cy dy, ⟨cX, dX⟩, ⟨cY, dY⟩⟩
  | imp hA hB ihA ihB =>
      intro z hz hf
      obtain ⟨C, cx, cy, cX, cY⟩ := ihA z
        (Nat.le_trans (Nat.le_max_left _ _) hz) hf.1
      obtain ⟨D, dx, dy, dX, dY⟩ := ihB z
        (Nat.le_trans (Nat.le_max_right _ _) hz) hf.2
      exact ⟨.imp C D, congrArg₂ NFormula.imp cx dx,
        congrArg₂ NFormula.imp cy dy, ⟨cX, dX⟩, ⟨cY, dY⟩⟩
  | iff hA hB ihA ihB =>
      intro z hz hf
      obtain ⟨C, cx, cy, cX, cY⟩ := ihA z
        (Nat.le_trans (Nat.le_max_left _ _) hz) hf.1
      obtain ⟨D, dx, dy, dX, dY⟩ := ihB z
        (Nat.le_trans (Nat.le_max_right _ _) hz) hf.2
      exact ⟨.iff C D, congrArg₂ NFormula.iff cx dx,
        congrArg₂ NFormula.iff cy dy, ⟨cX, dX⟩, ⟨cY, dY⟩⟩
  | @ex A B w hw h ih =>
      intro z hz hf
      have hf' : FreeFor x (.var y) A ∧ (free x A → ¬ occurs w (.var y)) := by
        simpa only [FreeFor, ite_eq_right hw] using hf
      by_cases hwy : w = y
      · have hn : ¬ free x A := fun ha => hf'.2 ha hwy
        have he : B = A := freeReplace_of_not_free h hn
        subst B
        exact ⟨.ex w A, presentsReplacement_keep (.ex w A) z x y hz⟩
      · have hb : nameBound A ≤ z := Nat.le_trans (Nat.le_max_right _ _) hz
        have hwz : w ≠ z := by
          have hl : w + 1 ≤ z := Nat.le_trans (Nat.le_max_left _ _) hz
          omega
        obtain ⟨C, hc⟩ := ih z hb hf'.1
        exact ⟨.ex w C, presentsReplacement_ex hwz hw hwy hc⟩
  | @all A B w hw h ih =>
      intro z hz hf
      have hf' : FreeFor x (.var y) A ∧ (free x A → ¬ occurs w (.var y)) := by
        simpa only [FreeFor, ite_eq_right hw] using hf
      by_cases hwy : w = y
      · have hn : ¬ free x A := fun ha => hf'.2 ha hwy
        have he : B = A := freeReplace_of_not_free h hn
        subst B
        exact ⟨.all w A, presentsReplacement_keep (.all w A) z x y hz⟩
      · have hb : nameBound A ≤ z := Nat.le_trans (Nat.le_max_right _ _) hz
        have hwz : w ≠ z := by
          have hl : w + 1 ≤ z := Nat.le_trans (Nat.le_max_left _ _) hz
          omega
        obtain ⟨C, hc⟩ := ih z hb hf'.1
        exact ⟨.all w C, presentsReplacement_all hwz hw hwy hc⟩

/-- The book additionally requires x and y to be free for each other in A. -/
def BookReplacement (x y : ℕ) (A B : NFormula) : Prop :=
  FreeReplace x y A B ∧ FreeFor x (.var y) A ∧ FreeFor y (.var x) A

theorem selective_equality_axiom {x y : ℕ} {A B : NFormula}
    (h : FreeReplace x y A B) (hf : FreeFor x (.var y) A) :
    NamedLogicalAxiom (expand (.imp (.eq (.var x) (.var y)) (.iff A B))) := by
  obtain ⟨C, hA, hB, hX, hY⟩ := freeReplace_context h (nameBound A) (Nat.le_refl _) hf
  simpa only [hA, hB] using
    (NamedLogicalAxiom.equalityReplacement C (nameBound A) x y hX hY)

theorem book_equality_axiom {x y : ℕ} {A B : NFormula}
    (h : BookReplacement x y A B) :
    NamedLogicalAxiom (expand (.imp (.eq (.var x) (.var y)) (.iff A B))) :=
  selective_equality_axiom h.1 h.2.1

theorem named_selective_equality (Γ : NamedTheory) {x y : ℕ} {A B : NFormula}
    (h : FreeReplace x y A B) (hf : FreeFor x (.var y) A) :
    NamedProvable Γ (.imp (.eq (.var x) (.var y)) (.iff A B)) :=
  NamedDerives.logical (selective_equality_axiom h hf)

theorem translated_selective_equality_axiom {n : ℕ} (f : ℕ → Fin n)
    {x y : ℕ} {A B : NFormula} (h : FreeReplace x y A B)
    (hf : FreeFor x (.var y) A) :
    PsCalculus.LogicalAxiom
      (toScoped f (expand (.imp (.eq (.var x) (.var y)) (.iff A B)))) :=
  namedLogicalAxiom_translate f (selective_equality_axiom h hf)

theorem scoped_selective_equality (Δ : PsCalculus.Theory) {n : ℕ} (f : ℕ → Fin n)
    {x y : ℕ} {A B : NFormula} (h : FreeReplace x y A B)
    (hf : FreeFor x (.var y) A) :
    PsCalculus.Provable Δ
      (toScoped f (.imp (.eq (.var x) (.var y)) (.iff A B))) := by
  unfold PsCalculus.Provable
  rw [← toScoped_expand]
  exact PsCalculus.Derives.logical (translated_selective_equality_axiom f h hf)

/-- Change the first of two free occurrences; keep the second. -/
theorem selected_first_occurrence (x y : ℕ) :
    BookReplacement x y (.eq (.var x) (.var x)) (.eq (.var y) (.var x)) :=
  ⟨FreeReplace.eq TermReplace.hit (TermReplace.keep _), True.intro, True.intro⟩

/-- Bound occurrences beneath a binder for x are kept intact. -/
theorem selected_with_shadowing (x y : ℕ) :
    FreeReplace x y
      (.conj (.eq (.var x) .zero) (.all x (.eq (.var x) .zero)))
      (.conj (.eq (.var y) .zero) (.all x (.eq (.var x) .zero))) :=
  FreeReplace.conj (FreeReplace.eq TermReplace.hit (TermReplace.keep _))
    (FreeReplace.keep _)

/-- The source side condition rejects a free x that would be captured by y. -/
theorem capture_is_rejected (x y : ℕ) (hxy : x ≠ y) :
    ¬ FreeFor x (.var y) (.all y (.eq (.var x) .zero)) := by
  simp [FreeFor, Ne.symm hxy, free, occurs]

/-- A binder named y is permitted when the substitution there is vacuous. -/
theorem vacuous_target_binder (x y : ℕ) :
    BookReplacement x y (.all y (.eq .zero .zero)) (.all y (.eq .zero .zero)) := by
  refine ⟨FreeReplace.keep _, ?_, ?_⟩
  · apply freeFor_of_not_free
    simp [free, occurs]
  · apply freeFor_of_not_free
    simp [free]

end PsNamed
end YuTong.Presburger
