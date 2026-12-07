module

public import PsAlphaConversion

/-!
Syntactic coherence of fresh-name reification.
Different fresh starting names are related by FreshAlpha, including at scope
zero. The proof uses a common fresh binder and an interval-avoidance invariant.
The final rules transport named mp and ug across reification choices.
Whole-proof reverse translation and arithmetic-axiom correspondence remain open.
Lean compilation and kernel axiom inspection are pending.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger
namespace PsNamed

/-- Upper bound on the number of simultaneously nested quantifiers. -/
def binderDepth : {n : ℕ} → Original.Syntax n → ℕ
  | _, .eq _ _ => 0
  | _, .neg A => binderDepth A
  | _, .conj A B => max (binderDepth A) (binderDepth B)
  | _, .disj A B => max (binderDepth A) (binderDepth B)
  | _, .imp A B => max (binderDepth A) (binderDepth B)
  | _, .iff A B => max (binderDepth A) (binderDepth B)
  | _, .ex A => binderDepth A + 1
  | _, .all A => binderDepth A + 1

/-- Free names avoid the half-open interval of names used for binders. -/
def NamesOutside {n : ℕ} (names : Fin n → ℕ) (k d : ℕ) : Prop :=
  ∀ i, names i < k ∨ k + d ≤ names i

theorem namesOutside_of_below {n : ℕ} (names : Fin n → ℕ) (k d : ℕ)
    (h : NamesBelow names k) : NamesOutside names k d := fun i => Or.inl (h i)

theorem namesOutside_mono {n : ℕ} (names : Fin n → ℕ) (k d e : ℕ)
    (h : NamesOutside names k d) (he : e ≤ d) : NamesOutside names k e := by
  intro i
  rcases h i with hi | hi
  · exact Or.inl hi
  · exact Or.inr (by omega)

theorem namesOutside_ne {n : ℕ} (names : Fin n → ℕ) (k d : ℕ)
    (h : NamesOutside names k d) (hd : 0 < d) : ∀ i, names i ≠ k := by
  intro i he
  rcases h i with hi | hi <;> omega

/-- A common fresh name above the binder interval can be added to the environment. -/
theorem namesOutside_extend_high {n : ℕ} (names : Fin n → ℕ) (k d z : ℕ)
    (h : NamesOutside names k (d + 1)) (hz : k + 1 + d ≤ z) :
    NamesOutside (extendNames names z) (k + 1) d := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Or.inr hz
  · change names j < k + 1 ∨ k + 1 + d ≤ names j
    rcases h j with hj | hj
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

def renameNames {n : ℕ} (names : Fin n → ℕ) (x y : ℕ) : Fin n → ℕ :=
  fun i => if names i = x then y else names i

theorem renameNames_extend {n : ℕ} (names : Fin n → ℕ) (k x y : ℕ)
    (hk : k ≠ x) :
    renameNames (extendNames names k) x y = extendNames (renameNames names x y) k := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [renameNames, extendNames, hk]
  · by_cases hj : names j = x <;> simp [renameNames, extendNames, hj]

theorem renameNames_head {n : ℕ} (names : Fin n → ℕ) (x y : ℕ)
    (hx : ∀ i, names i ≠ x) :
    renameNames (extendNames names x) x y = extendNames names y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [renameNames, extendNames]
  · simp [renameNames, extendNames, hx j]

theorem reifyTerm_rename {n : ℕ} (t : Term n) (names : Fin n → ℕ) (x y : ℕ) :
    termSubst x (.var y) (reifyTerm names t) = reifyTerm (renameNames names x y) t := by
  induction t with
  | zero => rfl
  | var i =>
      by_cases hi : names i = x <;> simp [reifyTerm, termSubst, renameNames, hi]
  | succ t ih => exact congrArg NTerm.succ ih
  | add s t ihs iht => exact congrArg₂ NTerm.add ihs iht

/-- A raw syntactic substitution equation. Free-for conditions are not asserted
here; the source name lies below every binder introduced by reification. -/
theorem reifyFormula_subst_below : {n : ℕ} → (A : Original.Syntax n) → (k : ℕ) →
    (names : Fin n → ℕ) → (x y : ℕ) → x < k →
    subst x (.var y) (reifyFormula k names A) =
      reifyFormula k (renameNames names x y) A
  | _, .eq s t, k, names, x, y, hx => congrArg₂ NFormula.eq
      (reifyTerm_rename s names x y) (reifyTerm_rename t names x y)
  | _, .neg A, k, names, x, y, hx =>
      congrArg NFormula.neg (reifyFormula_subst_below A k names x y hx)
  | _, .conj A B, k, names, x, y, hx => congrArg₂ NFormula.conj
      (reifyFormula_subst_below A k names x y hx)
      (reifyFormula_subst_below B k names x y hx)
  | _, .disj A B, k, names, x, y, hx => congrArg₂ NFormula.disj
      (reifyFormula_subst_below A k names x y hx)
      (reifyFormula_subst_below B k names x y hx)
  | _, .imp A B, k, names, x, y, hx => congrArg₂ NFormula.imp
      (reifyFormula_subst_below A k names x y hx)
      (reifyFormula_subst_below B k names x y hx)
  | _, .iff A B, k, names, x, y, hx => congrArg₂ NFormula.iff
      (reifyFormula_subst_below A k names x y hx)
      (reifyFormula_subst_below B k names x y hx)
  | _, .ex A, k, names, x, y, hx => by
      have hkx : k ≠ x := by omega
      change subst x (.var y) (.ex k (reifyFormula (k + 1) (extendNames names k) A)) =
        .ex k (reifyFormula (k + 1) (extendNames (renameNames names x y) k) A)
      rw [subst, ite_eq_right hkx]
      apply congrArg (NFormula.ex k)
      rw [reifyFormula_subst_below A (k + 1) (extendNames names k) x y (by omega),
        renameNames_extend names k x y hkx]
  | _, .all A, k, names, x, y, hx => by
      have hkx : k ≠ x := by omega
      change subst x (.var y) (.all k (reifyFormula (k + 1) (extendNames names k) A)) =
        .all k (reifyFormula (k + 1) (extendNames (renameNames names x y) k) A)
      rw [subst, ite_eq_right hkx]
      apply congrArg (NFormula.all k)
      rw [reifyFormula_subst_below A (k + 1) (extendNames names k) x y (by omega),
        renameNames_extend names k x y hkx]

theorem reifyFormula_rename_head {n : ℕ} (A : Original.Syntax (n + 1))
    (names : Fin n → ℕ) (x y : ℕ) (hx : ∀ i, names i ≠ x) :
    subst x (.var y) (reifyFormula (x + 1) (extendNames names x) A) =
      reifyFormula (x + 1) (extendNames names y) A := by
  rw [reifyFormula_subst_below A (x + 1) (extendNames names x) x y
    (Nat.lt_succ_self x), renameNames_head names x y hx]

/-- General coherence: free names may lie below or above each binder interval.
This stronger invariant is needed when recursing with a common fresh binder. -/
theorem reifyFormula_freshAlpha_outside : {n : ℕ} → (A : Original.Syntax n) →
    (k l : ℕ) → (names : Fin n → ℕ) →
    NamesOutside names k (binderDepth A) → NamesOutside names l (binderDepth A) →
    FreshAlpha (reifyFormula k names A) (reifyFormula l names A)
  | _, .eq s t, k, l, names, hk, hl => FreshAlpha.refl _
  | _, .neg A, k, l, names, hk, hl =>
      FreshAlpha.neg (reifyFormula_freshAlpha_outside A k l names hk hl)
  | _, .conj A B, k, l, names, hk, hl => FreshAlpha.conj
      (reifyFormula_freshAlpha_outside A k l names
        (namesOutside_mono names k _ _ hk (Nat.le_max_left _ _))
        (namesOutside_mono names l _ _ hl (Nat.le_max_left _ _)))
      (reifyFormula_freshAlpha_outside B k l names
        (namesOutside_mono names k _ _ hk (Nat.le_max_right _ _))
        (namesOutside_mono names l _ _ hl (Nat.le_max_right _ _)))
  | _, .disj A B, k, l, names, hk, hl => FreshAlpha.disj
      (reifyFormula_freshAlpha_outside A k l names
        (namesOutside_mono names k _ _ hk (Nat.le_max_left _ _))
        (namesOutside_mono names l _ _ hl (Nat.le_max_left _ _)))
      (reifyFormula_freshAlpha_outside B k l names
        (namesOutside_mono names k _ _ hk (Nat.le_max_right _ _))
        (namesOutside_mono names l _ _ hl (Nat.le_max_right _ _)))
  | _, .imp A B, k, l, names, hk, hl => FreshAlpha.imp
      (reifyFormula_freshAlpha_outside A k l names
        (namesOutside_mono names k _ _ hk (Nat.le_max_left _ _))
        (namesOutside_mono names l _ _ hl (Nat.le_max_left _ _)))
      (reifyFormula_freshAlpha_outside B k l names
        (namesOutside_mono names k _ _ hk (Nat.le_max_right _ _))
        (namesOutside_mono names l _ _ hl (Nat.le_max_right _ _)))
  | _, .iff A B, k, l, names, hk, hl => FreshAlpha.iff
      (reifyFormula_freshAlpha_outside A k l names
        (namesOutside_mono names k _ _ hk (Nat.le_max_left _ _))
        (namesOutside_mono names l _ _ hl (Nat.le_max_left _ _)))
      (reifyFormula_freshAlpha_outside B k l names
        (namesOutside_mono names k _ _ hk (Nat.le_max_right _ _))
        (namesOutside_mono names l _ _ hl (Nat.le_max_right _ _)))
  | _, .ex A, k, l, names, hk, hl => by
      let C := reifyFormula (k + 1) (extendNames names k) A
      let D := reifyFormula (l + 1) (extendNames names l) A
      let z := max (max (nameBound C) (nameBound D))
        (max (k + 1 + binderDepth A) (l + 1 + binderDepth A))
      have hC : nameBound C ≤ z :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hD : nameBound D ≤ z :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      have hkz : k + 1 + binderDepth A ≤ z :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hlz : l + 1 + binderDepth A ≤ z :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      have hnk : ∀ i, names i ≠ k := namesOutside_ne names k (binderDepth A + 1) hk (by omega)
      have hnl : ∀ i, names i ≠ l := namesOutside_ne names l (binderDepth A + 1) hl (by omega)
      have hc : FreshAlpha (.ex k C)
          (.ex z (reifyFormula (k + 1) (extendNames names z) A)) := by
        have hr := FreshAlpha.rename_ex C k z (by omega) hC
        have hs : subst k (.var z) C = reifyFormula (k + 1) (extendNames names z) A :=
          reifyFormula_rename_head A names k z hnk
        rw [hs] at hr
        exact hr
      have hd : FreshAlpha (.ex l D)
          (.ex z (reifyFormula (l + 1) (extendNames names z) A)) := by
        have hr := FreshAlpha.rename_ex D l z (by omega) hD
        have hs : subst l (.var z) D = reifyFormula (l + 1) (extendNames names z) A :=
          reifyFormula_rename_head A names l z hnl
        rw [hs] at hr
        exact hr
      have hm := reifyFormula_freshAlpha_outside A (k + 1) (l + 1) (extendNames names z)
        (namesOutside_extend_high names k (binderDepth A) z hk hkz)
        (namesOutside_extend_high names l (binderDepth A) z hl hlz)
      exact FreshAlpha.trans hc (FreshAlpha.trans (FreshAlpha.ex z hm) (FreshAlpha.symm hd))
  | _, .all A, k, l, names, hk, hl => by
      let C := reifyFormula (k + 1) (extendNames names k) A
      let D := reifyFormula (l + 1) (extendNames names l) A
      let z := max (max (nameBound C) (nameBound D))
        (max (k + 1 + binderDepth A) (l + 1 + binderDepth A))
      have hC : nameBound C ≤ z :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hD : nameBound D ≤ z :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      have hkz : k + 1 + binderDepth A ≤ z :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hlz : l + 1 + binderDepth A ≤ z :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      have hnk : ∀ i, names i ≠ k := namesOutside_ne names k (binderDepth A + 1) hk (by omega)
      have hnl : ∀ i, names i ≠ l := namesOutside_ne names l (binderDepth A + 1) hl (by omega)
      have hc : FreshAlpha (.all k C)
          (.all z (reifyFormula (k + 1) (extendNames names z) A)) := by
        have hr := FreshAlpha.rename_all C k z (by omega) hC
        have hs : subst k (.var z) C = reifyFormula (k + 1) (extendNames names z) A :=
          reifyFormula_rename_head A names k z hnk
        rw [hs] at hr
        exact hr
      have hd : FreshAlpha (.all l D)
          (.all z (reifyFormula (l + 1) (extendNames names z) A)) := by
        have hr := FreshAlpha.rename_all D l z (by omega) hD
        have hs : subst l (.var z) D = reifyFormula (l + 1) (extendNames names z) A :=
          reifyFormula_rename_head A names l z hnl
        rw [hs] at hr
        exact hr
      have hm := reifyFormula_freshAlpha_outside A (k + 1) (l + 1) (extendNames names z)
        (namesOutside_extend_high names k (binderDepth A) z hk hkz)
        (namesOutside_extend_high names l (binderDepth A) z hl hlz)
      exact FreshAlpha.trans hc (FreshAlpha.trans (FreshAlpha.all z hm) (FreshAlpha.symm hd))

/-- Standard reification coherence for the existing NamesBelow API. -/
theorem reifyFormula_freshAlpha {n : ℕ} (A : Original.Syntax n) (k l : ℕ)
    (names : Fin n → ℕ) (hk : NamesBelow names k) (hl : NamesBelow names l) :
    FreshAlpha (reifyFormula k names A) (reifyFormula l names A) :=
  reifyFormula_freshAlpha_outside A k l names
    (namesOutside_of_below names k (binderDepth A) hk)
    (namesOutside_of_below names l (binderDepth A) hl)

theorem reifyFormula_namedEquivalent {n : ℕ} (Γ : NamedTheory) (A : Original.Syntax n)
    (k l : ℕ) (names : Fin n → ℕ) (hk : NamesBelow names k) (hl : NamesBelow names l) :
    NamedEquivalent Γ (reifyFormula k names A) (reifyFormula l names A) :=
  freshAlpha_equivalent (reifyFormula_freshAlpha A k l names hk hl) Γ

theorem reifyFormula_provable_iff {n : ℕ} (Γ : NamedTheory) (A : Original.Syntax n)
    (k l : ℕ) (names : Fin n → ℕ) (hk : NamesBelow names k) (hl : NamesBelow names l) :
    NamedProvable Γ (reifyFormula k names A) ↔ NamedProvable Γ (reifyFormula l names A) :=
  freshAlpha_provable_iff (reifyFormula_freshAlpha A k l names hk hl) Γ

/-- Closed-scope coherence needs neither a positive scope nor a Nat-to-Fin map. -/
theorem closed_reify_freshAlpha (A : Original.Syntax 0) (k l : ℕ) (names : Fin 0 → ℕ) :
    FreshAlpha (reifyFormula k names A) (reifyFormula l names A) :=
  reifyFormula_freshAlpha A k l names (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

theorem closed_reify_provable_iff (Γ : NamedTheory) (A : Original.Syntax 0)
    (k l : ℕ) (names : Fin 0 → ℕ) :
    NamedProvable Γ (reifyFormula k names A) ↔ NamedProvable Γ (reifyFormula l names A) :=
  freshAlpha_provable_iff (closed_reify_freshAlpha A k l names) Γ

theorem canonicalReify_freshAlpha {n : ℕ} (A : Original.Syntax n) (k : ℕ) (hk : n ≤ k) :
    FreshAlpha (canonicalReify A) (reifyFormula k (fun i => i.val) A) :=
  reifyFormula_freshAlpha A n k (fun i => i.val) (fun i => i.isLt)
    (fun i => Nat.lt_of_lt_of_le i.isLt hk)

theorem canonicalReify_provable_iff {n : ℕ} (Γ : NamedTheory) (A : Original.Syntax n)
    (k : ℕ) (hk : n ≤ k) :
    NamedProvable Γ (canonicalReify A) ↔ NamedProvable Γ (reifyFormula k (fun i => i.val) A) :=
  freshAlpha_provable_iff (canonicalReify_freshAlpha A k hk) Γ

/-- Reverse mp transport permits the two premises to use different fresh seeds. -/
theorem reify_provable_mp {n : ℕ} {Γ : NamedTheory} (A B : Original.Syntax n)
    (k l : ℕ) (names : Fin n → ℕ) (hk : NamesBelow names k) (hl : NamesBelow names l)
    (hAB : NamedProvable Γ (reifyFormula k names (.imp A B)))
    (hA : NamedProvable Γ (reifyFormula l names A)) :
    NamedProvable Γ (reifyFormula k names B) :=
  named_provable_mp hAB ((reifyFormula_provable_iff Γ A l k names hl hk).mp hA)

/-- Reverse ug transport: the premise may use any fresh starting binder name.
It must use the same free-name environment, extended by the new outer binder. -/
theorem reify_provable_ug {n : ℕ} {Γ : NamedTheory} (A : Original.Syntax (n + 1))
    (k j : ℕ) (names : Fin n → ℕ) (hk : NamesBelow names k) (hkj : k < j)
    (hA : NamedProvable Γ (reifyFormula j (extendNames names k) A)) :
    NamedProvable Γ (reifyFormula k names (.all A)) := by
  have hj : NamesBelow (extendNames names k) j := by
    intro i
    refine Fin.cases ?_ (fun q => ?_) i
    · exact hkj
    · exact Nat.lt_trans (hk q) hkj
  have hbody := (reifyFormula_provable_iff Γ A j (k + 1) (extendNames names k)
    hj (extendNames_below names k hk)).mp hA
  exact named_provable_ug k hbody

end PsNamed
end YuTong.Presburger
