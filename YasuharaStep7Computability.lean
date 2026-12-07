module

public import YasuharaStep6Computability
public import YasuharaStep7

/-!
Primitive recursiveness of the existing Step 7 at each fixed finite scope.
An ordered natural-number residue enumeration agrees exactly with finRange.
Scaling retains the multiplication image; no alternative eliminator is used.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaStep7Computability

abbrev CoreRaw (n : ℕ) := PositiveCoefficient × ℕ × Term n × Term n × Term n

def CoreValid {n : ℕ} (p : CoreRaw n) : Prop := p.2.1 < p.1.val

instance coreValidDecidable (n : ℕ) (p : CoreRaw n) : Decidable (CoreValid p) :=
  inferInstanceAs (Decidable (p.2.1 < p.1.val))

theorem coreValid_primrec (n : ℕ) : PrimrecPred (@CoreValid n) :=
  Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
    (positiveCoefficient_value_primrec.comp Primrec.fst)

abbrev CoreFields (n : ℕ) := {p : CoreRaw n // CoreValid p}

instance coreFieldsPrimcodable (n : ℕ) : Primcodable (CoreFields n) :=
  Primcodable.subtype (coreValid_primrec n)

def coreEquiv (n : ℕ) : Yasuhara.Step7.Core n ≃ CoreFields n where
  toFun c := ⟨(⟨c.modulus, c.modulus_pos⟩, c.residue, c.residual, c.upper, c.lower), c.residue_lt⟩
  invFun p := ⟨p.val.1.val, p.val.1.property, p.val.2.1, p.property,
    p.val.2.2.1, p.val.2.2.2.1, p.val.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨⟨⟨N, hN⟩, m, r, u, l⟩, hm⟩; rfl

instance corePrimcodable (n : ℕ) : Primcodable (Yasuhara.Step7.Core n) :=
  Primcodable.ofEquiv (CoreFields n) (coreEquiv n)

theorem core_fields_primrec (n : ℕ) : Primrec (coreEquiv n) := Primrec.of_equiv

theorem core_fromFields_primrec (n : ℕ) : Primrec (coreEquiv n).symm := Primrec.of_equiv_symm

theorem core_raw_primrec (n : ℕ) : Primrec (fun c : Yasuhara.Step7.Core n => (coreEquiv n c).val) :=
  Primrec.subtype_val.comp (core_fields_primrec n)

theorem input_coefficient_primrec (n : ℕ) : Primrec (@Yasuhara.Step6.Core.coefficient n) :=
  positiveCoefficient_value_primrec.comp (Primrec.fst.comp (YasuharaStep6Computability.core_fields_primrec n))

theorem input_residual_primrec (n : ℕ) : Primrec (@Yasuhara.Step6.Core.residual n) :=
  Primrec.fst.comp (Primrec.snd.comp (YasuharaStep6Computability.core_fields_primrec n))

theorem input_upper_primrec (n : ℕ) : Primrec (@Yasuhara.Step6.Core.upper n) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (YasuharaStep6Computability.core_fields_primrec n)))

theorem input_lower_primrec (n : ℕ) : Primrec (@Yasuhara.Step6.Core.lower n) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (YasuharaStep6Computability.core_fields_primrec n))))

theorem input_congruence_primrec (n : ℕ) : Primrec (@Yasuhara.Step6.Core.congruence n) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (YasuharaStep6Computability.core_fields_primrec n))))

theorem input_k_primrec (n : ℕ) : Primrec (fun c : Yasuhara.Step6.Core n => c.congruence.coefficient) :=
  YasuharaCongruence.coefficient_primrec.comp (input_congruence_primrec n)

theorem input_modulus_primrec (n : ℕ) : Primrec (fun c : Yasuhara.Step6.Core n => c.congruence.modulus) :=
  YasuharaCongruence.modulus_primrec.comp (input_congruence_primrec n)

theorem input_residue_primrec (n : ℕ) : Primrec (fun c : Yasuhara.Step6.Core n => c.congruence.residue) :=
  YasuharaCongruence.residue_primrec.comp (input_congruence_primrec n)

theorem factor_primrec (n : ℕ) : Primrec (@Yasuhara.Step7.factor n) :=
  Primrec.nat_mul.comp (input_k_primrec n) (input_coefficient_primrec n)

theorem period_primrec (n : ℕ) : Primrec (@Yasuhara.Step7.period n) :=
  Primrec.nat_mul.comp (factor_primrec n) (input_modulus_primrec n)

theorem positive_period_primrec (n : ℕ) :
    Primrec (fun c : Yasuhara.Step6.Core n => (⟨Yasuhara.Step7.period c, Yasuhara.Step7.period_pos c⟩ : PositiveCoefficient)) := by
  apply Primrec.subtype_val_iff.mp
  exact period_primrec n

/-- Total candidate constructor; the modulus is positive, even outside the enumeration. -/
def candidateData (n : ℕ) (c : Yasuhara.Step6.Core n) (i : ℕ) : Yasuhara.Step7.Core n :=
  Yasuhara.Step7.candidate c ⟨i % c.congruence.modulus, Nat.mod_lt i c.congruence.modulus_pos⟩

theorem candidateData_fin (n : ℕ) (c : Yasuhara.Step6.Core n) (i : Fin c.congruence.modulus) :
    candidateData n c i.val = Yasuhara.Step7.candidate c i := by
  unfold candidateData
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem candidateData_primrec (n : ℕ) : Primrec₂ (candidateData n) := by
  have hp : Primrec (fun p : Yasuhara.Step6.Core n × ℕ =>
      (coreEquiv n (candidateData n p.1 p.2)).val) :=
    ((positive_period_primrec n).comp Primrec.fst).pair
      ((Primrec.nat_mul.comp ((factor_primrec n).comp Primrec.fst)
        (Primrec.nat_mod.comp Primrec.snd ((input_modulus_primrec n).comp Primrec.fst))).pair
        (((scale_primrec n).comp ((input_k_primrec n).comp Primrec.fst) ((input_residual_primrec n).comp Primrec.fst)).pair
          (((scale_primrec n).comp ((input_k_primrec n).comp Primrec.fst) ((input_upper_primrec n).comp Primrec.fst)).pair
            ((scale_primrec n).comp ((input_k_primrec n).comp Primrec.fst) ((input_lower_primrec n).comp Primrec.fst)))))
  have hs : Primrec (fun p : Yasuhara.Step6.Core n × ℕ => coreEquiv n (candidateData n p.1 p.2)) :=
    Primrec.subtype_val_iff.mp hp
  exact (core_fromFields_primrec n).comp hs

/-- Re-express filtering as a first-order right fold, retaining exact order. -/
def residueFold (n : ℕ) (c : Yasuhara.Step6.Core n) (xs : List ℕ) : List ℕ :=
  xs.foldr (fun i tail => if Cong c.congruence.modulus (c.congruence.coefficient * i) c.congruence.residue
    then i :: tail else tail) []

theorem residueFold_eq (n : ℕ) (c : Yasuhara.Step6.Core n) (xs : List ℕ) :
    residueFold n c xs = xs.filter (fun i => decide (Cong c.congruence.modulus (c.congruence.coefficient * i) c.congruence.residue)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : Cong c.congruence.modulus (c.congruence.coefficient * i) c.congruence.residue <;>
      simp [residueFold, h] at ih ⊢ <;> exact ih

theorem residueFold_primrec (n : ℕ) : Primrec₂ (residueFold n) := by
  have hc : PrimrecPred (fun p : (Yasuhara.Step6.Core n × List ℕ) × (ℕ × List ℕ) =>
      Cong p.1.1.congruence.modulus (p.1.1.congruence.coefficient * p.2.1) p.1.1.congruence.residue) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_mul.comp ((input_k_primrec n).comp (Primrec.fst.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd))
        ((input_modulus_primrec n).comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.nat_mod.comp ((input_residue_primrec n).comp (Primrec.fst.comp Primrec.fst))
        ((input_modulus_primrec n).comp (Primrec.fst.comp Primrec.fst)))
  have hs : Primrec₂ (fun (p : Yasuhara.Step6.Core n × List ℕ) (r : ℕ × List ℕ) =>
      if Cong p.1.congruence.modulus (p.1.congruence.coefficient * r.1) p.1.congruence.residue
      then r.1 :: r.2 else r.2) :=
    Primrec.ite hc (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const ([] : List ℕ)) hs

def residueValues (n : ℕ) (c : Yasuhara.Step6.Core n) : List ℕ :=
  residueFold n c (List.range c.congruence.modulus)

theorem residueValues_primrec (n : ℕ) : Primrec (residueValues n) :=
  (residueFold_primrec n).comp Primrec.id (Primrec.list_range.comp (input_modulus_primrec n))

theorem map_filter_pullback {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :
    (xs.filter (fun x => p (f x))).map f = (xs.map f).filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p (f x) <;> simp [h, ih]

theorem finRange_values (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

theorem residueValues_eq (n : ℕ) (c : Yasuhara.Step6.Core n) :
    residueValues n c = (Yasuhara.Step7.residues c).map Fin.val := by
  unfold residueValues Yasuhara.Step7.residues
  rw [residueFold_eq]
  simpa only [finRange_values] using
    (map_filter_pullback (fun i : Fin c.congruence.modulus => i.val)
      (fun i : ℕ => decide (Cong c.congruence.modulus
        (c.congruence.coefficient * i) c.congruence.residue))
      (List.finRange c.congruence.modulus)).symm

theorem residueValues_bounded (n : ℕ) (c : Yasuhara.Step6.Core n) (i : ℕ)
    (h : i ∈ residueValues n c) : i < c.congruence.modulus := by
  rw [residueValues_eq] at h
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
  exact j.isLt

def normalizeData (n : ℕ) (c : Yasuhara.Step6.Core n) : List (Yasuhara.Step7.Core n) :=
  (residueValues n c).map (candidateData n c)

theorem normalizeData_eq (n : ℕ) (c : Yasuhara.Step6.Core n) : normalizeData n c = Yasuhara.Step7.normalizeCore c := by
  unfold normalizeData Yasuhara.Step7.normalizeCore
  rw [residueValues_eq, List.map_map]
  have hm : ∀ xs : List (Fin c.congruence.modulus),
      xs.map (fun i => candidateData n c i.val) = xs.map (Yasuhara.Step7.candidate c) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs _ => simp only [List.map_cons, candidateData_fin]
  exact hm _

theorem normalizeData_primrec (n : ℕ) : Primrec (normalizeData n) :=
  Primrec.list_map (residueValues_primrec n) (candidateData_primrec n)

theorem normalizeCore_primrec (n : ℕ) : Primrec (@Yasuhara.Step7.normalizeCore n) :=
  Primrec.of_eq (normalizeData_primrec n) (normalizeData_eq n)

abbrev BranchFields (n : ℕ) := Yasuhara.Clause n × Yasuhara.Step7.Core n

def branchEquiv (n : ℕ) : Yasuhara.Step7.Branch n ≃ BranchFields n where
  toFun b := (b.guards, b.core)
  invFun p := ⟨p.1, p.2⟩
  left_inv b := by cases b; rfl
  right_inv p := by cases p; rfl

instance branchPrimcodable (n : ℕ) : Primcodable (Yasuhara.Step7.Branch n) :=
  Primcodable.ofEquiv (BranchFields n) (branchEquiv n)

theorem branch_fields_primrec (n : ℕ) : Primrec (branchEquiv n) := Primrec.of_equiv

theorem branch_fromFields_primrec (n : ℕ) : Primrec (branchEquiv n).symm := Primrec.of_equiv_symm

abbrev OutputFields (n : ℕ) := List (Yasuhara.Step7.Branch n) × Yasuhara.DNF n

def outputEquiv (n : ℕ) : Yasuhara.Step7.Output n ≃ OutputFields n where
  toFun o := (o.pending, o.independent)
  invFun p := ⟨p.1, p.2⟩
  left_inv o := by cases o; rfl
  right_inv p := by cases p; rfl

instance outputPrimcodable (n : ℕ) : Primcodable (Yasuhara.Step7.Output n) :=
  Primcodable.ofEquiv (OutputFields n) (outputEquiv n)

theorem output_fields_primrec (n : ℕ) : Primrec (outputEquiv n) := Primrec.of_equiv

theorem output_fromFields_primrec (n : ℕ) : Primrec (outputEquiv n).symm := Primrec.of_equiv_symm

theorem processBranch_primrec (n : ℕ) : Primrec (@Yasuhara.Step7.processBranch n) := by
  have hc : Primrec (fun b : Yasuhara.Step6.Branch n => b.core) := Primrec.snd.comp (YasuharaStep6Computability.branch_fields_primrec n)
  have hg : Primrec (fun b : Yasuhara.Step6.Branch n => b.guards) := Primrec.fst.comp (YasuharaStep6Computability.branch_fields_primrec n)
  have hs : Primrec₂ (fun (b : Yasuhara.Step6.Branch n) (c : Yasuhara.Step7.Core n) => (⟨b.guards, c⟩ : Yasuhara.Step7.Branch n)) :=
    (branch_fromFields_primrec n).comp ((hg.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.list_map ((normalizeCore_primrec n).comp hc) hs

theorem step7_primrec (n : ℕ) : Primrec (@Yasuhara.Step7.step7 n) := by
  have hb : Primrec₂ (fun (_ : Yasuhara.Step6.Output n) (b : Yasuhara.Step6.Branch n) => Yasuhara.Step7.processBranch b) :=
    (processBranch_primrec n).comp Primrec.snd
  have hp := (YasuharaStep4Computability.flatMap_primrec _ hb).comp Primrec.id (YasuharaStep6Computability.output_pending_primrec n)
  exact (output_fromFields_primrec n).comp (hp.pair (YasuharaStep6Computability.output_independent_primrec n))

theorem step7_computable (n : ℕ) : Computable (@Yasuhara.Step7.step7 n) := (step7_primrec n).to_comp

theorem firstSeven_primrec (n : ℕ) : Primrec (@Yasuhara.Step7.firstSeven n) := (step7_primrec n).comp (YasuharaStep6Computability.firstSix_primrec n)

theorem firstSeven_computable (n : ℕ) : Computable (@Yasuhara.Step7.firstSeven n) := (firstSeven_primrec n).to_comp

theorem firstSeven_semantics {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (Yasuhara.Step7.firstSeven q).eval ρ ↔ ∃ x, q.eval (push x ρ) := Yasuhara.Step7.firstSeven_correct q ρ

def packOutput {n : ℕ} (o : Yasuhara.Step7.Output n) : ℕ := Encodable.encode o

def unpackOutput (n code : ℕ) : Option (Yasuhara.Step7.Output n) := Encodable.decode code

theorem unpack_packOutput {n : ℕ} (o : Yasuhara.Step7.Output n) : unpackOutput n (packOutput o) = some o := Encodable.encodek o

theorem packOutput_injective (n : ℕ) : Function.Injective (@packOutput n) := by
  intro d e h
  have he := congrArg (unpackOutput n) h
  simpa only [unpack_packOutput, Option.some.injEq] using he

theorem packOutput_primrec (n : ℕ) : Primrec (@packOutput n) := Primrec.encode

theorem unpackOutput_primrec (n : ℕ) : Primrec (unpackOutput n) := Primrec.decode

def step7Number (n code : ℕ) : Option ℕ :=
  (YasuharaStep6Computability.unpackOutput n code).map (fun d => packOutput (Yasuhara.Step7.step7 d))

theorem step7Number_primrec (n : ℕ) : Primrec (step7Number n) :=
  Primrec.option_map (YasuharaStep6Computability.unpackOutput_primrec n) ((packOutput_primrec n).comp ((step7_primrec n).comp Primrec.snd))

theorem step7Number_encode {n : ℕ} (d : Yasuhara.Step6.Output n) :
    step7Number n (YasuharaStep6Computability.packOutput d) = some (packOutput (Yasuhara.Step7.step7 d)) := by
  unfold step7Number
  rw [YasuharaStep6Computability.unpack_packOutput]
  rfl

theorem step7Number_decode {n : ℕ} (d : Yasuhara.Step6.Output n) :
    (step7Number n (YasuharaStep6Computability.packOutput d)).bind (unpackOutput n) = some (Yasuhara.Step7.step7 d) := by
  rw [step7Number_encode]
  exact unpack_packOutput _

theorem step7Number_reject (n code : ℕ) (h : YasuharaStep6Computability.unpackOutput n code = none) :
    step7Number n code = none := by simp [step7Number, h]

theorem step7Number_sound (n code out : ℕ) (h : step7Number n code = some out) :
    ∃ d : Yasuhara.Step6.Output n, YasuharaStep6Computability.unpackOutput n code = some d ∧ out = packOutput (Yasuhara.Step7.step7 d) ∧
      unpackOutput n out = some (Yasuhara.Step7.step7 d) := by
  cases hd : YasuharaStep6Computability.unpackOutput n code with
  | none => simp [step7Number, hd] at h
  | some d =>
    have he : packOutput (Yasuhara.Step7.step7 d) = out := by simpa [step7Number, hd] using h
    refine ⟨d, ?_, he.symm, ?_⟩
    · rfl
    · rw [← he, unpack_packOutput]

theorem step7Number_semantics (n code out : ℕ) (h : step7Number n code = some out) (ρ : Env n) :
    ∃ d : Yasuhara.Step6.Output n, ∃ o : Yasuhara.Step7.Output n, YasuharaStep6Computability.unpackOutput n code = some d ∧ unpackOutput n out = some o ∧
      o.toStep6.toStep5.WellFormed ∧ (o.eval ρ ↔ d.eval ρ) := by
  obtain ⟨d, hd, _, ho⟩ := step7Number_sound n code out h
  exact ⟨d, Yasuhara.Step7.step7 d, hd, ho, Yasuhara.Step6.Output.full_shape (Yasuhara.Step7.step7 d).toStep6, Yasuhara.Step7.step7_correct d ρ⟩

def firstSevenNumber (n code : ℕ) : Option ℕ :=
  (Encodable.decode (α := QF (n + 1)) code).map (fun q => packOutput (Yasuhara.Step7.firstSeven q))

theorem firstSevenNumber_primrec (n : ℕ) : Primrec (firstSevenNumber n) :=
  Primrec.option_map Primrec.decode ((packOutput_primrec n).comp ((firstSeven_primrec n).comp Primrec.snd))

theorem firstSevenNumber_computable (n : ℕ) : Computable (firstSevenNumber n) := (firstSevenNumber_primrec n).to_comp

theorem firstSevenNumber_encode {n : ℕ} (q : QF (n + 1)) :
    firstSevenNumber n (Encodable.encode q) = some (packOutput (Yasuhara.Step7.firstSeven q)) := by
  exact congrArg (fun r : Option (QF (n + 1)) => r.map (fun p => packOutput (Yasuhara.Step7.firstSeven p))) (Encodable.encodek q)

theorem firstSevenNumber_decode {n : ℕ} (q : QF (n + 1)) :
    (firstSevenNumber n (Encodable.encode q)).bind (unpackOutput n) = some (Yasuhara.Step7.firstSeven q) := by
  rw [firstSevenNumber_encode]
  exact unpack_packOutput _

theorem firstSevenNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n + 1)) code = none) :
    firstSevenNumber n code = none := by simp [firstSevenNumber, h]

theorem firstSevenNumber_pipeline (n code : ℕ) :
    (YasuharaStep6Computability.firstSixNumber n code).bind (step7Number n) = firstSevenNumber n code := by
  unfold YasuharaStep6Computability.firstSixNumber firstSevenNumber
  cases h : Encodable.decode (α := QF (n + 1)) code with
  | none => rfl
  | some q =>
    change step7Number n (YasuharaStep6Computability.packOutput (Yasuhara.Step6.firstSix q)) = some (packOutput (Yasuhara.Step7.firstSeven q))
    exact step7Number_encode _

theorem firstSevenNumber_sound (n code out : ℕ) (h : firstSevenNumber n code = some out) :
    ∃ q : QF (n + 1), Encodable.decode code = some q ∧ out = packOutput (Yasuhara.Step7.firstSeven q) ∧
      unpackOutput n out = some (Yasuhara.Step7.firstSeven q) := by
  cases hd : Encodable.decode (α := QF (n + 1)) code with
  | none => simp [firstSevenNumber, hd] at h
  | some q =>
    have he : packOutput (Yasuhara.Step7.firstSeven q) = out := by simpa [firstSevenNumber, hd] using h
    refine ⟨q, ?_, he.symm, ?_⟩
    · rfl
    · rw [← he, unpack_packOutput]

theorem firstSevenNumber_semantics (n code out : ℕ) (h : firstSevenNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n + 1), ∃ o : Yasuhara.Step7.Output n, Encodable.decode code = some q ∧ unpackOutput n out = some o ∧
      o.toStep6.toStep5.WellFormed ∧ o.toStep6.Bounded ∧ (o.eval ρ ↔ ∃ x, q.eval (push x ρ)) := by
  obtain ⟨q, hq, _, ho⟩ := firstSevenNumber_sound n code out h
  exact ⟨q, Yasuhara.Step7.firstSeven q, hq, ho, Yasuhara.Step7.firstSeven_full_shape q, Yasuhara.Step7.firstSeven_bounded q, Yasuhara.Step7.firstSeven_correct q ρ⟩

theorem firstSevenNumber_render_semantics (n code out : ℕ) (h : firstSevenNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n + 1), ∃ o : Yasuhara.Step7.Output n, Encodable.decode code = some q ∧ unpackOutput n out = some o ∧
      ((Yasuhara.Step7.render o).eval ρ ↔ ∃ x, q.eval (push x ρ)) ∧ (Yasuhara.Step7.render o).quantifierCount = o.pending.length := by
  obtain ⟨q, hq, _, ho⟩ := firstSevenNumber_sound n code out h
  exact ⟨q, Yasuhara.Step7.firstSeven q, hq, ho, Yasuhara.Step7.firstSeven_render_correct q ρ, Yasuhara.Step7.render_quantifiers _⟩

theorem independent_preserved {n : ℕ} (d : Yasuhara.Step6.Output n) :
    (Yasuhara.Step7.step7 d).independent = d.independent := Yasuhara.Step7.independent_unchanged d

theorem guard_provenance {n : ℕ} (d : Yasuhara.Step6.Output n) (b : Yasuhara.Step7.Branch n)
    (h : b ∈ (Yasuhara.Step7.step7 d).pending) :
    ∃ a ∈ d.pending, b.guards = a.guards ∧ b.core ∈ Yasuhara.Step7.normalizeCore a.core :=
  Yasuhara.Step7.pending_provenance d b h

theorem candidate_bounded (n : ℕ) (c : Yasuhara.Step6.Core n) (i : ℕ) :
    (candidateData n c i).residue < (candidateData n c i).modulus :=
  (candidateData n c i).residue_lt

theorem candidate_periodic (n : ℕ) (c : Yasuhara.Step6.Core n) (i : ℕ) :
    candidateData n c (i + c.congruence.modulus) = candidateData n c i := by
  unfold candidateData
  congr 1
  apply Fin.ext
  simp

theorem normalize_pointwise (n : ℕ) (c : Yasuhara.Step6.Core n) (y : ℕ) (ρ : Env n) :
    (∃ d ∈ normalizeData n c, d.eval y ρ) ↔ Yasuhara.Step7.imageBody c y ρ := by
  rw [normalizeData_eq]
  exact Yasuhara.Step7.normalizeCore_pointwise c y ρ

theorem two_residues_regression (n : ℕ) :
    (normalizeData n (⟨1, by decide, Term.zero, Term.succ Term.zero, Term.zero,
      ⟨2, by decide, 4, by decide, 0⟩⟩ : Yasuhara.Step6.Core n)).length = 2 := by
  rw [normalizeData_eq]
  exact Yasuhara.Step7.two_residue_branches

theorem inconsistent_regression (n : ℕ) :
    normalizeData n (⟨1, by decide, Term.zero, Term.succ Term.zero, Term.zero,
      ⟨2, by decide, 4, by decide, 1⟩⟩ : Yasuhara.Step6.Core n) = [] := by
  rw [normalizeData_eq]
  exact Yasuhara.Step7.rejected_congruence_example

theorem modulus_one_regression (n : ℕ) :
    (normalizeData n (⟨1, by decide, Term.zero, Term.succ Term.zero, Term.zero,
      ⟨1, by decide, 1, by decide, 0⟩⟩ : Yasuhara.Step6.Core n)).length = 1 := by
  rw [normalizeData_eq]
  exact Yasuhara.Step7.modulus_one_example

theorem duplicate_pending_regression {n : ℕ} (b : Yasuhara.Step6.Branch n) (d : Yasuhara.DNF n) :
    (Yasuhara.Step7.step7 (⟨[b, b], d⟩ : Yasuhara.Step6.Output n)).pending = Yasuhara.Step7.processBranch b ++ Yasuhara.Step7.processBranch b := by
  simp [Yasuhara.Step7.step7]

theorem empty_output_regression (n : ℕ) :
    (step7Number n (YasuharaStep6Computability.packOutput (⟨[], []⟩ : Yasuhara.Step6.Output n))).bind (unpackOutput n) = some ⟨[], []⟩ := by
  rw [step7Number_decode]
  rfl

theorem true_scope_zero_regression :
    (firstSevenNumber 0 (Encodable.encode (QF.top : QF 1))).bind (unpackOutput 0) = some ⟨[], [[]]⟩ := by
  rw [firstSevenNumber_decode]
  rfl

theorem false_scope_zero_regression :
    (firstSevenNumber 0 (Encodable.encode (QF.bot : QF 1))).bind (unpackOutput 0) = some ⟨[], []⟩ := by
  rw [firstSevenNumber_decode]
  rfl

end YuTong.Presburger.ComputabilityFoundation.YasuharaStep7Computability
