module

public import PsCanonicalChecker

/-!
Certificate search and recursive enumerability of Ps provability.
The search is unbounded minimization of the original Boolean numeric checker.
Its Part-valued specification is partial recursive and returns the least
accepted certificate number. REPred classifies its domain, not arithmetic
truth and not a total decision procedure. No previous definitions change.
Awaiting local Lean compilation and kernel axiom audit.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger
namespace PsCertificates
namespace ProofSearch

/-- A query consists of a scope and a target formula number. -/
def accept (q : ℕ × ℕ) (k : ℕ) : Bool := Numeric.verifyCode q.1 q.2 k

theorem accept_primrec : Primrec₂ accept := by
  have h : Primrec (fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.1.2, p.2)) :=
    (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact CanonicalChecker.verifyCode_primrec.comp h

theorem accept_computable : Computable₂ accept := accept_primrec.to_comp

/-- Existence of a certificate accepted by the original checker. -/
def HasProof (q : ℕ × ℕ) : Prop := ∃ k, accept q k = true

/-- Mathematical partial search; Partrec below supplies its computability claim. -/
noncomputable def search (q : ℕ × ℕ) : Part ℕ :=
  Nat.rfind (fun k => Part.some (accept q k))

theorem search_partrec : Partrec search := by
  have h : Partrec₂ (fun (q : ℕ × ℕ) (k : ℕ) => Part.some (accept q k)) :=
    accept_computable.partrec₂
  exact Partrec.rfind h

theorem search_mem_iff (q : ℕ × ℕ) (k : ℕ) :
    k ∈ search q ↔ accept q k = true ∧ ∀ j < k, accept q j = false := by
  change k ∈ Nat.rfind (fun j => Part.some (accept q j)) ↔ _
  erw [Nat.mem_rfind]
  constructor
  · rintro ⟨hk, hm⟩
    exact ⟨(Part.mem_some_iff.mp hk).symm,
      fun j hj => (Part.mem_some_iff.mp (hm hj)).symm⟩
  · rintro ⟨hk, hm⟩
    exact ⟨Part.mem_some_iff.mpr hk.symm,
      fun {j} hj => Part.mem_some_iff.mpr (hm j hj).symm⟩

theorem search_spec {q : ℕ × ℕ} {k : ℕ} (h : k ∈ search q) :
    accept q k = true := ((search_mem_iff q k).mp h).1

theorem search_min {q : ℕ × ℕ} {k j : ℕ} (h : k ∈ search q) (hj : j < k) :
    accept q j = false := ((search_mem_iff q k).mp h).2 j hj

theorem search_le_accepted {q : ℕ × ℕ} {k j : ℕ}
    (h : k ∈ search q) (hj : accept q j = true) : k ≤ j := by
  by_contra hn
  have hlt : j < k := by omega
  have hf := search_min h hlt
  rw [hj] at hf
  cases hf

theorem search_dom (q : ℕ × ℕ) : (search q).Dom ↔ HasProof q := by
  change (Nat.rfind (fun k => Part.some (accept q k))).Dom ↔ ∃ k, accept q k = true
  erw [Nat.rfind_dom]
  constructor
  · rintro ⟨k, hk, _⟩
    exact ⟨k, (Part.mem_some_iff.mp hk).symm⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, Part.mem_some_iff.mpr hk.symm, ?_⟩
    intro j hj
    trivial

theorem search_none_iff (q : ℕ × ℕ) : search q = Part.none ↔ ¬ HasProof q := by
  rw [Part.eq_none_iff', search_dom]

theorem hasProof_re : REPred HasProof :=
  search_partrec.dom_re.of_eq search_dom

theorem hasProof_at_scope_re (n : ℕ) : REPred (fun f : ℕ => HasProof (n, f)) := by
  have h : Partrec (fun f : ℕ => search (n, f)) :=
    search_partrec.comp ((Computable.const n).pair Computable.id)
  exact h.dom_re.of_eq (fun f => search_dom (n, f))

theorem accept_decode {n f k : ℕ} {A : Original.Syntax n}
    (hd : Numeric.formulaDecode n f = some A) :
    accept (n, f) k = true ↔ Numeric.checkCode n k = some (PsCalculus.expand A) := by
  simp only [accept, Numeric.verifyCode, hd, resultMatches_correct]

/-- Arbitrary numeric targets are interpreted through the existing decoder. -/
theorem hasProof_iff_decode (n f : ℕ) :
    HasProof (n, f) ↔ ∃ A : Original.Syntax n,
      Numeric.formulaDecode n f = some A ∧ PsCalculus.Provable PsCalculus.PsTheory A := by
  cases hd : Numeric.formulaDecode n f with
  | none =>
    constructor
    · rintro ⟨k, hk⟩
      have hf := Numeric.malformed_formula_rejected n f k hd
      change Numeric.verifyCode n f k = true at hk
      rw [hf] at hk
      cases hk
    · rintro ⟨A, hA, _⟩
      cases hA
  | some A =>
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨A, rfl, Numeric.checkCode_sound ((accept_decode hd).mp hk)⟩
    · rintro ⟨B, hB, hp⟩
      have he : A = B := Option.some.inj hB
      subst B
      rcases Numeric.checkCode_complete hp with ⟨k, hk⟩
      exact ⟨k, (accept_decode hd).mpr hk⟩

theorem decoded_theorem_set_re (n : ℕ) :
    REPred (fun f : ℕ => ∃ A : Original.Syntax n,
      Numeric.formulaDecode n f = some A ∧ PsCalculus.Provable PsCalculus.PsTheory A) :=
  (hasProof_at_scope_re n).of_eq (hasProof_iff_decode n)

theorem search_invalid_target (n f : ℕ) (hd : Numeric.formulaDecode n f = none) :
    search (n, f) = Part.none := by
  apply (search_none_iff (n, f)).mpr
  intro h
  rcases (hasProof_iff_decode n f).mp h with ⟨A, hA, _⟩
  rw [hd] at hA
  cases hA

/-- Fixed-scope syntax is encoded using the original formulaCode. -/
noncomputable def formulaSearch {n : ℕ} (A : Original.Syntax n) : Part ℕ :=
  search (n, Numeric.formulaCode A)

theorem formulaSearch_partrec (n : ℕ) : Partrec (@formulaSearch n) :=
  search_partrec.comp ((Computable.const n).pair (Computation.formulaCode_primrec n).to_comp)

theorem formulaSearch_mem_iff {n : ℕ} (A : Original.Syntax n) (k : ℕ) :
    k ∈ formulaSearch A ↔
      Numeric.verifyCode n (Numeric.formulaCode A) k = true ∧
        ∀ j < k, Numeric.verifyCode n (Numeric.formulaCode A) j = false :=
  search_mem_iff (n, Numeric.formulaCode A) k

theorem formulaSearch_dom {n : ℕ} (A : Original.Syntax n) :
    (formulaSearch A).Dom ↔ PsCalculus.Provable PsCalculus.PsTheory A :=
  (search_dom (n, Numeric.formulaCode A)).trans (Numeric.numeric_iff_provable A)

theorem provable_re (n : ℕ) :
    REPred (fun A : Original.Syntax n => PsCalculus.Provable PsCalculus.PsTheory A) :=
  (formulaSearch_partrec n).dom_re.of_eq formulaSearch_dom

theorem closed_provable_re :
    REPred (fun A : Original.Syntax 0 => PsCalculus.Provable PsCalculus.PsTheory A) :=
  provable_re 0

theorem formulaSearch_none_iff {n : ℕ} (A : Original.Syntax n) :
    formulaSearch A = Part.none ↔ ¬ PsCalculus.Provable PsCalculus.PsTheory A := by
  rw [Part.eq_none_iff', formulaSearch_dom]

theorem formulaSearch_check {n k : ℕ} {A : Original.Syntax n}
    (h : k ∈ formulaSearch A) :
    Numeric.checkCode n k = some (PsCalculus.expand A) :=
  (Numeric.verifyCode_on_formula A k).mp (search_spec h)

theorem formulaSearch_provable {n k : ℕ} {A : Original.Syntax n}
    (h : k ∈ formulaSearch A) : PsCalculus.Provable PsCalculus.PsTheory A :=
  Numeric.checkCode_sound (formulaSearch_check h)

theorem formulaSearch_valid {n k : ℕ} {A : Original.Syntax n}
    (h : k ∈ formulaSearch A) : PsLogic.Valid A :=
  PsCalculus.ps_sound (formulaSearch_provable h)

theorem formulaSearch_complete {n : ℕ} {A : Original.Syntax n}
    (h : PsCalculus.Provable PsCalculus.PsTheory A) : ∃ k, k ∈ formulaSearch A :=
  Part.dom_iff_mem.mp ((formulaSearch_dom A).mpr h)

theorem formulaSearch_minimum {n k j : ℕ} {A : Original.Syntax n}
    (h : k ∈ formulaSearch A)
    (hj : Numeric.verifyCode n (Numeric.formulaCode A) j = true) : k ≤ j :=
  search_le_accepted h hj

/-- The returned number decodes to an actual existing data-only certificate. -/
theorem formulaSearch_certificate {n k : ℕ} {A : Original.Syntax n}
    (h : k ∈ formulaSearch A) : ∃ c : Certificate n,
      Numeric.decode n k = some c ∧ check c = some (PsCalculus.expand A) := by
  have hc := formulaSearch_check h
  cases hd : Numeric.decode n k with
  | none => simp [Numeric.checkCode, hd] at hc
  | some c => exact ⟨c, rfl, by simpa [Numeric.checkCode, hd] using hc⟩

theorem formulaSearch_not_valid {n : ℕ} (A : Original.Syntax n) (h : ¬ PsLogic.Valid A) :
    formulaSearch A = Part.none := by
  apply (formulaSearch_none_iff A).mpr
  intro hp
  exact h (PsCalculus.ps_sound hp)

theorem formulaSearch_named_dom {n : ℕ} (A : Original.Syntax n) :
    (formulaSearch A).Dom ↔
      PsNamed.NamedProvable PsNamed.NamedPsTheory (PsNamed.canonicalReify A) :=
  (search_dom (n, Numeric.formulaCode A)).trans (Numeric.numeric_iff_named A)

/-- A predicate on scoped syntax through canonicalReify, not an encoding of all named syntax. -/
theorem canonical_named_provable_re (n : ℕ) :
    REPred (fun A : Original.Syntax n =>
      PsNamed.NamedProvable PsNamed.NamedPsTheory (PsNamed.canonicalReify A)) :=
  (formulaSearch_partrec n).dom_re.of_eq formulaSearch_named_dom

theorem formulaSearch_open_dom {n : ℕ} (A : Original.Syntax n) :
    (formulaSearch A).Dom ↔ PsCalculus.Provable PsNamed.OpenPsTheory A :=
  (search_dom (n, Numeric.formulaCode A)).trans (Numeric.numeric_iff_openPs A)

theorem open_provable_re (n : ℕ) :
    REPred (fun A : Original.Syntax n => PsCalculus.Provable PsNamed.OpenPsTheory A) :=
  (formulaSearch_partrec n).dom_re.of_eq formulaSearch_open_dom

theorem reflexivity_search_terminates (n : ℕ) :
    (formulaSearch (reflexivityFormula n)).Dom := by
  apply (search_dom (n, Numeric.formulaCode (reflexivityFormula n))).mpr
  exact ⟨Numeric.encode (reflexivityCertificate n), Numeric.numeric_reflexivity_accepted n⟩

theorem reflexivity_search_bound (n : ℕ) :
    ∃ k, k ∈ formulaSearch (reflexivityFormula n) ∧
      k ≤ Numeric.encode (reflexivityCertificate n) := by
  rcases Part.dom_iff_mem.mp (reflexivity_search_terminates n) with ⟨k, hk⟩
  exact ⟨k, hk, formulaSearch_minimum hk (Numeric.numeric_reflexivity_accepted n)⟩

theorem false_closed_sentence_search :
    formulaSearch (n := 0) (.eq (.succ .zero) .zero) = Part.none :=
  (formulaSearch_none_iff _).mpr PsCalculus.successor_zero_not_provable

end ProofSearch
end PsCertificates
end YuTong.Presburger
