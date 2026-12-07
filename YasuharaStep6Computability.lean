module

public import YasuharaStep5Computability
public import YasuharaStep6

/-!
Primitive recursiveness of the original Step 6 at each fixed finite scope.
The finite congruence test is reused. All eight presence cases, including
arbitrary empty bodies, retain the original data and branch ordering.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaStep6Computability

abbrev CoreFields (n : ℕ) := PositiveCoefficient × Term n × Term n × Term n × Yasuhara.Step3.Constraint

def coreEquiv (n : ℕ) : Yasuhara.Step6.Core n ≃ CoreFields n where
  toFun c := (⟨c.coefficient, c.positive⟩, c.residual, c.upper, c.lower, c.congruence)
  invFun p := ⟨p.1.val, p.1.property, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨⟨k, hk⟩, r, u, l, c⟩; rfl

instance corePrimcodable (n : ℕ) : Primcodable (Yasuhara.Step6.Core n) :=
  Primcodable.ofEquiv (CoreFields n) (coreEquiv n)

theorem core_fields_primrec (n : ℕ) : Primrec (coreEquiv n) := Primrec.of_equiv

theorem core_fromFields_primrec (n : ℕ) : Primrec (coreEquiv n).symm := Primrec.of_equiv_symm

abbrev ResultFields (n : ℕ) := Yasuhara.DNF n ⊕ Yasuhara.Step6.Core n

def resultEquiv (n : ℕ) : Yasuhara.Step6.Result n ≃ ResultFields n where
  toFun r := match r with
    | .discharged d => .inl d
    | .pending c => .inr c
  invFun r := match r with
    | .inl d => .discharged d
    | .inr c => .pending c
  left_inv r := by cases r <;> rfl
  right_inv r := by cases r <;> rfl

instance resultPrimcodable (n : ℕ) : Primcodable (Yasuhara.Step6.Result n) :=
  Primcodable.ofEquiv (ResultFields n) (resultEquiv n)

theorem result_fields_primrec (n : ℕ) : Primrec (resultEquiv n) := Primrec.of_equiv

theorem result_fromFields_primrec (n : ℕ) : Primrec (resultEquiv n).symm := Primrec.of_equiv_symm

theorem discharged_primrec (n : ℕ) : Primrec (@Yasuhara.Step6.Result.discharged n) :=
  (result_fromFields_primrec n).comp sumLeft_primrec

theorem pending_primrec (n : ℕ) : Primrec (@Yasuhara.Step6.Result.pending n) :=
  (result_fromFields_primrec n).comp sumRight_primrec

theorem body_positive_primrec (n : ℕ) :
    Primrec (fun b : Yasuhara.Step5.Body n => (⟨b.coefficient, b.positive⟩ : PositiveCoefficient)) :=
  Primrec.fst.comp (YasuharaStep5Computability.body_fields_primrec n)

theorem body_coefficient_primrec (n : ℕ) : Primrec (@Yasuhara.Step5.Body.coefficient n) :=
  positiveCoefficient_value_primrec.comp (body_positive_primrec n)

theorem body_residual_primrec (n : ℕ) : Primrec (@Yasuhara.Step5.Body.residual n) :=
  Primrec.fst.comp (Primrec.snd.comp (YasuharaStep5Computability.body_fields_primrec n))

theorem testCongruence_primrec (n : ℕ) : Primrec (@Yasuhara.Step6.testCongruence n) := by
  have ht : Primrec (fun c : Yasuhara.Step3.Constraint => Yasuhara.Step3.solvable c.modulus c.coefficient c.residue) :=
    YasuharaCongruence.solvable_primrec.comp (YasuharaCongruence.modulus_primrec.pair (YasuharaCongruence.coefficient_primrec.pair YasuharaCongruence.residue_primrec))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const true))
    (Primrec.const ([[]] : Yasuhara.DNF n)) (Primrec.const ([] : Yasuhara.DNF n))

theorem keepCore_primrec (n : ℕ) : Primrec (fun p : Yasuhara.Step5.Body n × Term n × Term n × Yasuhara.Step3.Constraint =>
    Yasuhara.Step6.keepCore p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  (core_fromFields_primrec n).comp (((body_positive_primrec n).comp Primrec.fst).pair
    (((body_residual_primrec n).comp Primrec.fst).pair Primrec.snd))

theorem shiftCore_primrec (n : ℕ) : Primrec (fun p : Yasuhara.Step5.Body n × Term n × Yasuhara.Step3.Constraint =>
    Yasuhara.Step6.shiftCore p.1 p.2.1 p.2.2) :=
  (core_fromFields_primrec n).comp (((body_positive_primrec n).comp Primrec.fst).pair
    (((term_succ_primrec n).comp ((body_residual_primrec n).comp Primrec.fst)).pair
      (((term_succ_primrec n).comp (Primrec.fst.comp Primrec.snd)).pair
        ((Primrec.const (Term.zero : Term n)).pair (Primrec.snd.comp Primrec.snd)))))

theorem imageConstraint_primrec (n : ℕ) :
    Primrec (fun b : Yasuhara.Step5.Body n =>
      (⟨1, by decide, b.coefficient, b.positive, 0⟩ : Yasuhara.Step3.Constraint)) :=
  YasuharaCongruence.constraint_fromFields_primrec.comp ((Primrec.const (⟨1, by decide⟩ : PositiveCoefficient)).pair
    ((body_positive_primrec n).pair (Primrec.const 0)))

theorem imageCore_primrec (n : ℕ) : Primrec (fun p : Yasuhara.Step5.Body n × Term n × Term n => Yasuhara.Step6.imageCore p.1 p.2.1 p.2.2) :=
  (core_fromFields_primrec n).comp ((Primrec.const (⟨1, by decide⟩ : PositiveCoefficient)).pair
    (((body_residual_primrec n).comp Primrec.fst).pair
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.snd.comp Primrec.snd).pair
        ((imageConstraint_primrec n).comp Primrec.fst)))))

/-- Parameterized Option elimination with an explicit constant result motive. -/
theorem optionElim_primrec {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    (f : α → Option β) (g : α → γ) (h : α → β → γ)
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec₂ h) :
    Primrec (fun a : α => (f a).elim (g a) (h a)) := by
  have hp : Primrec (fun a : α => Option.casesOn (motive := fun _ => γ) (f a) (g a) (h a)) :=
    Primrec.option_casesOn hf hg hh
  exact Primrec.of_eq hp (fun a => by cases f a <;> rfl)

def noUpper (n : ℕ) (b : Yasuhara.Step5.Body n) : Yasuhara.Step6.Result n :=
  b.congruence.elim (.discharged [[]]) (fun c => .discharged (Yasuhara.Step6.testCongruence c))

theorem noUpper_primrec (n : ℕ) : Primrec (noUpper n) := by
  have hs : Primrec₂ (fun (_ : Yasuhara.Step5.Body n) (c : Yasuhara.Step3.Constraint) =>
      Yasuhara.Step6.Result.discharged (Yasuhara.Step6.testCongruence (n := n) c)) :=
    (discharged_primrec n).comp ((testCongruence_primrec n).comp Primrec.snd)
  exact optionElim_primrec _ _ _ (YasuharaStep5Computability.body_congruence_primrec n)
    (Primrec.const (Yasuhara.Step6.Result.discharged ([[]] : Yasuhara.DNF n))) hs

abbrev UpperInput (n : ℕ) := Yasuhara.Step5.Body n × Term n
abbrev IntervalInput (n : ℕ) := UpperInput n × Term n

def interval (n : ℕ) (p : IntervalInput n) : Yasuhara.Step6.Result n :=
  if p.1.1.coefficient = 1 then .discharged [[.lt (.succ p.2) p.1.2, .lt p.1.1.residual p.1.2]]
  else .pending (Yasuhara.Step6.imageCore p.1.1 p.1.2 p.2)

theorem interval_primrec (n : ℕ) : Primrec (interval n) := by
  have hl : Primrec (fun p : IntervalInput n => Yasuhara.PositiveAtom.lt (Term.succ p.2) p.1.2) :=
    (YasuharaLiterals.positive_lt_primrec n).comp ((term_succ_primrec n).comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
  have hr : Primrec (fun p : IntervalInput n => Yasuhara.PositiveAtom.lt p.1.1.residual p.1.2) :=
    (YasuharaLiterals.positive_lt_primrec n).comp ((body_residual_primrec n).comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
  have hd : Primrec (fun p : IntervalInput n => Yasuhara.Step6.Result.discharged [[Yasuhara.PositiveAtom.lt (Term.succ p.2) p.1.2,
      Yasuhara.PositiveAtom.lt p.1.1.residual p.1.2]]) :=
    (discharged_primrec n).comp (YasuharaLiterals.singleton_primrec.comp
      (Primrec.list_cons.comp hl (YasuharaLiterals.singleton_primrec.comp hr)))
  have hp : Primrec (fun p : IntervalInput n => Yasuhara.Step6.Result.pending (Yasuhara.Step6.imageCore p.1.1 p.1.2 p.2)) :=
    (pending_primrec n).comp ((imageCore_primrec n).comp
      ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
  exact Primrec.ite (Primrec.eq.comp ((body_coefficient_primrec n).comp (Primrec.fst.comp Primrec.fst))
    (Primrec.const 1)) hd hp

def upperNoCong (n : ℕ) (p : UpperInput n) : Yasuhara.Step6.Result n :=
  p.1.lower.elim (.discharged [[.lt p.1.residual p.2]]) (fun l => interval n (p, l))

theorem upperNoCong_primrec (n : ℕ) : Primrec (upperNoCong n) := by
  have hz : Primrec (fun p : UpperInput n => Yasuhara.Step6.Result.discharged [[Yasuhara.PositiveAtom.lt p.1.residual p.2]]) :=
    (discharged_primrec n).comp ((YasuharaLiterals.singleClause_primrec n).comp
      ((YasuharaLiterals.positive_lt_primrec n).comp ((body_residual_primrec n).comp Primrec.fst) Primrec.snd))
  have hs : Primrec₂ (fun (p : UpperInput n) (l : Term n) => interval n (p, l)) := interval_primrec n
  exact optionElim_primrec _ _ _ ((YasuharaStep5Computability.body_lower_primrec n).comp Primrec.fst) hz hs

abbrev CongInput (n : ℕ) := UpperInput n × Yasuhara.Step3.Constraint

def upperWithCong (n : ℕ) (p : CongInput n) : Yasuhara.Step6.Result n :=
  p.1.1.lower.elim (.pending (Yasuhara.Step6.shiftCore p.1.1 p.1.2 p.2))
    (fun l => .pending (Yasuhara.Step6.keepCore p.1.1 p.1.2 l p.2))

theorem upperWithCong_primrec (n : ℕ) : Primrec (upperWithCong n) := by
  have hz : Primrec (fun p : CongInput n => Yasuhara.Step6.Result.pending (Yasuhara.Step6.shiftCore p.1.1 p.1.2 p.2)) :=
    (pending_primrec n).comp ((shiftCore_primrec n).comp
      ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
  have hs : Primrec₂ (fun (p : CongInput n) (l : Term n) => Yasuhara.Step6.Result.pending (Yasuhara.Step6.keepCore p.1.1 p.1.2 l p.2)) :=
    (pending_primrec n).comp ((keepCore_primrec n).comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
          (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))))
  exact optionElim_primrec _ _ _ ((YasuharaStep5Computability.body_lower_primrec n).comp (Primrec.fst.comp Primrec.fst)) hz hs

def withUpper (n : ℕ) (p : UpperInput n) : Yasuhara.Step6.Result n :=
  p.1.congruence.elim (upperNoCong n p) (fun c => upperWithCong n (p, c))

theorem withUpper_primrec (n : ℕ) : Primrec (withUpper n) := by
  have hs : Primrec₂ (fun (p : UpperInput n) (c : Yasuhara.Step3.Constraint) => upperWithCong n (p, c)) := upperWithCong_primrec n
  exact optionElim_primrec _ _ _ ((YasuharaStep5Computability.body_congruence_primrec n).comp Primrec.fst) (upperNoCong_primrec n) hs

def normalizeData (n : ℕ) (b : Yasuhara.Step5.Body n) : Yasuhara.Step6.Result n :=
  b.upper.elim (noUpper n b) (fun u => withUpper n (b, u))

theorem normalizeData_eq (n : ℕ) (b : Yasuhara.Step5.Body n) : normalizeData n b = Yasuhara.Step6.normalize b := by
  rcases b with ⟨k, hk, r, u, l, c⟩
  cases u <;> cases l <;> cases c <;> rfl

theorem normalizeData_primrec (n : ℕ) : Primrec (normalizeData n) := by
  have hs : Primrec₂ (fun (b : Yasuhara.Step5.Body n) (u : Term n) => withUpper n (b, u)) := withUpper_primrec n
  exact optionElim_primrec _ _ _ (YasuharaStep5Computability.body_upper_primrec n) (noUpper_primrec n) hs

theorem normalize_primrec (n : ℕ) : Primrec (@Yasuhara.Step6.normalize n) :=
  Primrec.of_eq (normalizeData_primrec n) (normalizeData_eq n)

abbrev BranchFields (n : ℕ) := Yasuhara.Clause n × Yasuhara.Step6.Core n

def branchEquiv (n : ℕ) : Yasuhara.Step6.Branch n ≃ BranchFields n where
  toFun b := (b.guards, b.core)
  invFun p := ⟨p.1, p.2⟩
  left_inv b := by cases b; rfl
  right_inv p := by cases p; rfl

instance branchPrimcodable (n : ℕ) : Primcodable (Yasuhara.Step6.Branch n) :=
  Primcodable.ofEquiv (BranchFields n) (branchEquiv n)

theorem branch_fields_primrec (n : ℕ) : Primrec (branchEquiv n) := Primrec.of_equiv

theorem branch_fromFields_primrec (n : ℕ) : Primrec (branchEquiv n).symm := Primrec.of_equiv_symm

abbrev OutputFields (n : ℕ) := List (Yasuhara.Step6.Branch n) × Yasuhara.DNF n

def outputEquiv (n : ℕ) : Yasuhara.Step6.Output n ≃ OutputFields n where
  toFun o := (o.pending, o.independent)
  invFun p := ⟨p.1, p.2⟩
  left_inv o := by cases o; rfl
  right_inv p := by cases p; rfl

instance outputPrimcodable (n : ℕ) : Primcodable (Yasuhara.Step6.Output n) :=
  Primcodable.ofEquiv (OutputFields n) (outputEquiv n)

theorem output_fields_primrec (n : ℕ) : Primrec (outputEquiv n) := Primrec.of_equiv

theorem output_fromFields_primrec (n : ℕ) : Primrec (outputEquiv n).symm := Primrec.of_equiv_symm

theorem output_pending_primrec (n : ℕ) : Primrec (@Yasuhara.Step6.Output.pending n) := Primrec.fst.comp (output_fields_primrec n)

theorem output_independent_primrec (n : ℕ) : Primrec (@Yasuhara.Step6.Output.independent n) := Primrec.snd.comp (output_fields_primrec n)

theorem merge_primrec (n : ℕ) : Primrec₂ (@Yasuhara.Step6.Output.merge n) :=
  (output_fromFields_primrec n).comp
    ((Primrec.list_append.comp ((output_pending_primrec n).comp Primrec.fst) ((output_pending_primrec n).comp Primrec.snd)).pair
      (Primrec.list_append.comp ((output_independent_primrec n).comp Primrec.fst) ((output_independent_primrec n).comp Primrec.snd)))

def attachFields (n : ℕ) (p : Yasuhara.Clause n × ResultFields n) : Yasuhara.Step6.Output n :=
  p.2.elim (fun d => ⟨[], d.map (fun g => p.1 ++ g)⟩) (fun c => ⟨[⟨p.1, c⟩], []⟩)

theorem attachFields_primrec (n : ℕ) : Primrec (attachFields n) := by
  have hg : Primrec₂ (fun (p : (Yasuhara.Clause n × ResultFields n) × Yasuhara.DNF n) (g : Yasuhara.Clause n) => p.1.1 ++ g) :=
    Primrec.list_append.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hl : Primrec₂ (fun (p : Yasuhara.Clause n × ResultFields n) (d : Yasuhara.DNF n) =>
      (⟨[], d.map (fun g => p.1 ++ g)⟩ : Yasuhara.Step6.Output n)) :=
    (output_fromFields_primrec n).comp ((Primrec.const ([] : List (Yasuhara.Step6.Branch n))).pair (Primrec.list_map Primrec.snd hg))
  have hr : Primrec₂ (fun (p : Yasuhara.Clause n × ResultFields n) (c : Yasuhara.Step6.Core n) =>
      (⟨[⟨p.1, c⟩], []⟩ : Yasuhara.Step6.Output n)) :=
    (output_fromFields_primrec n).comp
      ((YasuharaLiterals.singleton_primrec.comp ((branch_fromFields_primrec n).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))).pair
        (Primrec.const ([] : Yasuhara.DNF n)))
  have h := sumCase_primrec _ _ _ Primrec.snd hl hr
  exact Primrec.of_eq h (fun p => by rcases p with ⟨g, r⟩; cases r <;> rfl)

theorem attach_primrec (n : ℕ) : Primrec₂ (@Yasuhara.Step6.attach n) := by
  have h := (attachFields_primrec n).comp (Primrec.fst.pair ((result_fields_primrec n).comp Primrec.snd))
  exact Primrec.of_eq h (fun p => by rcases p with ⟨g, r⟩; cases r <;> rfl)

theorem processBranch_primrec (n : ℕ) : Primrec (@Yasuhara.Step6.processBranch n) :=
  (attach_primrec n).comp (Primrec.fst.comp (YasuharaStep5Computability.branch_fields_primrec n))
    ((normalize_primrec n).comp (Primrec.snd.comp (YasuharaStep5Computability.branch_fields_primrec n)))

def processFold (n : ℕ) (bs : List (Yasuhara.Step5.Branch n)) : Yasuhara.Step6.Output n :=
  bs.foldr (fun b tail => Yasuhara.Step6.Output.merge (Yasuhara.Step6.processBranch b) tail) ⟨[], []⟩

theorem processFold_eq (n : ℕ) (bs : List (Yasuhara.Step5.Branch n)) : processFold n bs = Yasuhara.Step6.processBranches bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change Yasuhara.Step6.Output.merge (Yasuhara.Step6.processBranch b) (processFold n bs) = Yasuhara.Step6.Output.merge (Yasuhara.Step6.processBranch b) (Yasuhara.Step6.processBranches bs)
    rw [ih]

theorem processBranches_primrec (n : ℕ) : Primrec (@Yasuhara.Step6.processBranches n) := by
  have hs : Primrec₂ (fun (_ : List (Yasuhara.Step5.Branch n)) (p : Yasuhara.Step5.Branch n × Yasuhara.Step6.Output n) =>
      Yasuhara.Step6.Output.merge (Yasuhara.Step6.processBranch p.1) p.2) :=
    (merge_primrec n).comp ((processBranch_primrec n).comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have h : Primrec (processFold n) := Primrec.list_foldr Primrec.id (Primrec.const (⟨[], []⟩ : Yasuhara.Step6.Output n)) hs
  exact Primrec.of_eq h (processFold_eq n)

theorem step6_primrec (n : ℕ) : Primrec (@Yasuhara.Step6.step6 n) :=
  (merge_primrec n).comp ((processBranches_primrec n).comp (YasuharaStep5Computability.output_pending_primrec n))
    ((output_fromFields_primrec n).comp ((Primrec.const ([] : List (Yasuhara.Step6.Branch n))).pair (YasuharaStep5Computability.output_independent_primrec n)))

theorem step6_computable (n : ℕ) : Computable (@Yasuhara.Step6.step6 n) := (step6_primrec n).to_comp

theorem firstSix_primrec (n : ℕ) : Primrec (@Yasuhara.Step6.firstSix n) := (step6_primrec n).comp (YasuharaStep5Computability.firstFive_primrec n)

theorem firstSix_computable (n : ℕ) : Computable (@Yasuhara.Step6.firstSix n) := (firstSix_primrec n).to_comp

theorem firstSix_semantics {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (Yasuhara.Step6.firstSix q).eval ρ ↔ ∃ x, q.eval (push x ρ) := Yasuhara.Step6.firstSix_correct q ρ

def packOutput {n : ℕ} (o : Yasuhara.Step6.Output n) : ℕ := Encodable.encode o

def unpackOutput (n code : ℕ) : Option (Yasuhara.Step6.Output n) := Encodable.decode code

theorem unpack_packOutput {n : ℕ} (o : Yasuhara.Step6.Output n) : unpackOutput n (packOutput o) = some o := Encodable.encodek o

theorem packOutput_injective (n : ℕ) : Function.Injective (@packOutput n) := by
  intro d e h
  have he := congrArg (unpackOutput n) h
  simpa only [unpack_packOutput, Option.some.injEq] using he

theorem packOutput_primrec (n : ℕ) : Primrec (@packOutput n) := Primrec.encode

theorem unpackOutput_primrec (n : ℕ) : Primrec (unpackOutput n) := Primrec.decode

def step6Number (n code : ℕ) : Option ℕ :=
  (YasuharaStep5Computability.unpackOutput n code).map (fun d => packOutput (Yasuhara.Step6.step6 d))

theorem step6Number_primrec (n : ℕ) : Primrec (step6Number n) :=
  Primrec.option_map (YasuharaStep5Computability.unpackOutput_primrec n) ((packOutput_primrec n).comp ((step6_primrec n).comp Primrec.snd))

theorem step6Number_encode {n : ℕ} (d : Yasuhara.Step5.Output n) :
    step6Number n (YasuharaStep5Computability.packOutput d) = some (packOutput (Yasuhara.Step6.step6 d)) := by
  unfold step6Number
  rw [YasuharaStep5Computability.unpack_packOutput]
  rfl

theorem step6Number_decode {n : ℕ} (d : Yasuhara.Step5.Output n) :
    (step6Number n (YasuharaStep5Computability.packOutput d)).bind (unpackOutput n) = some (Yasuhara.Step6.step6 d) := by
  rw [step6Number_encode]
  exact unpack_packOutput _

theorem step6Number_reject (n code : ℕ) (h : YasuharaStep5Computability.unpackOutput n code = none) :
    step6Number n code = none := by simp [step6Number, h]

theorem step6Number_sound (n code out : ℕ) (h : step6Number n code = some out) :
    ∃ d : Yasuhara.Step5.Output n, YasuharaStep5Computability.unpackOutput n code = some d ∧ out = packOutput (Yasuhara.Step6.step6 d) ∧
      unpackOutput n out = some (Yasuhara.Step6.step6 d) := by
  cases hd : YasuharaStep5Computability.unpackOutput n code with
  | none => simp [step6Number, hd] at h
  | some d =>
    have he : packOutput (Yasuhara.Step6.step6 d) = out := by simpa [step6Number, hd] using h
    refine ⟨d, ?_, he.symm, ?_⟩
    · rfl
    · rw [← he, unpack_packOutput]

theorem step6Number_semantics (n code out : ℕ) (h : step6Number n code = some out) (ρ : Env n) :
    ∃ d : Yasuhara.Step5.Output n, ∃ o : Yasuhara.Step6.Output n, YasuharaStep5Computability.unpackOutput n code = some d ∧ unpackOutput n out = some o ∧
      o.toStep5.WellFormed ∧ (o.eval ρ ↔ d.eval ρ) := by
  obtain ⟨d, hd, _, ho⟩ := step6Number_sound n code out h
  exact ⟨d, Yasuhara.Step6.step6 d, hd, ho, Yasuhara.Step6.Output.full_shape (Yasuhara.Step6.step6 d), Yasuhara.Step6.step6_correct d ρ⟩

def firstSixNumber (n code : ℕ) : Option ℕ :=
  (Encodable.decode (α := QF (n + 1)) code).map (fun q => packOutput (Yasuhara.Step6.firstSix q))

theorem firstSixNumber_primrec (n : ℕ) : Primrec (firstSixNumber n) :=
  Primrec.option_map Primrec.decode ((packOutput_primrec n).comp ((firstSix_primrec n).comp Primrec.snd))

theorem firstSixNumber_computable (n : ℕ) : Computable (firstSixNumber n) := (firstSixNumber_primrec n).to_comp

theorem firstSixNumber_encode {n : ℕ} (q : QF (n + 1)) :
    firstSixNumber n (Encodable.encode q) = some (packOutput (Yasuhara.Step6.firstSix q)) := by
  exact congrArg (fun r : Option (QF (n + 1)) => r.map (fun p => packOutput (Yasuhara.Step6.firstSix p))) (Encodable.encodek q)

theorem firstSixNumber_decode {n : ℕ} (q : QF (n + 1)) :
    (firstSixNumber n (Encodable.encode q)).bind (unpackOutput n) = some (Yasuhara.Step6.firstSix q) := by
  rw [firstSixNumber_encode]
  exact unpack_packOutput _

theorem firstSixNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n + 1)) code = none) :
    firstSixNumber n code = none := by simp [firstSixNumber, h]

theorem firstSixNumber_pipeline (n code : ℕ) :
    (YasuharaStep5Computability.firstFiveNumber n code).bind (step6Number n) = firstSixNumber n code := by
  unfold YasuharaStep5Computability.firstFiveNumber firstSixNumber
  cases h : Encodable.decode (α := QF (n + 1)) code with
  | none => rfl
  | some q =>
    change step6Number n (YasuharaStep5Computability.packOutput (Yasuhara.Step5.firstFive q)) = some (packOutput (Yasuhara.Step6.firstSix q))
    exact step6Number_encode _

theorem firstSixNumber_sound (n code out : ℕ) (h : firstSixNumber n code = some out) :
    ∃ q : QF (n + 1), Encodable.decode code = some q ∧ out = packOutput (Yasuhara.Step6.firstSix q) ∧
      unpackOutput n out = some (Yasuhara.Step6.firstSix q) := by
  cases hd : Encodable.decode (α := QF (n + 1)) code with
  | none => simp [firstSixNumber, hd] at h
  | some q =>
    have he : packOutput (Yasuhara.Step6.firstSix q) = out := by simpa [firstSixNumber, hd] using h
    refine ⟨q, ?_, he.symm, ?_⟩
    · rfl
    · rw [← he, unpack_packOutput]

theorem firstSixNumber_semantics (n code out : ℕ) (h : firstSixNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n + 1), ∃ o : Yasuhara.Step6.Output n, Encodable.decode code = some q ∧ unpackOutput n out = some o ∧
      o.toStep5.WellFormed ∧ o.Bounded ∧ (o.eval ρ ↔ ∃ x, q.eval (push x ρ)) := by
  obtain ⟨q, hq, _, ho⟩ := firstSixNumber_sound n code out h
  exact ⟨q, Yasuhara.Step6.firstSix q, hq, ho, Yasuhara.Step6.firstSix_full_shape q, Yasuhara.Step6.firstSix_bounded q, Yasuhara.Step6.firstSix_correct q ρ⟩

theorem firstSixNumber_render_semantics (n code out : ℕ) (h : firstSixNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n + 1), ∃ o : Yasuhara.Step6.Output n, Encodable.decode code = some q ∧ unpackOutput n out = some o ∧
      ((Yasuhara.Step6.render o).eval ρ ↔ ∃ x, q.eval (push x ρ)) ∧ (Yasuhara.Step6.render o).quantifierCount = o.pending.length := by
  obtain ⟨q, hq, _, ho⟩ := firstSixNumber_sound n code out h
  exact ⟨q, Yasuhara.Step6.firstSix q, hq, ho, Yasuhara.Step6.firstSix_render_correct q ρ, Yasuhara.Step6.render_quantifiers _⟩

theorem empty_body_regression (n : ℕ) :
    normalizeData n (⟨1, by decide, Term.zero, none, none, none⟩ : Yasuhara.Step5.Body n) = .discharged [[]] := rfl

theorem impossible_congruence_regression (n : ℕ) :
    Yasuhara.Step6.testCongruence (n := n) ⟨2, by decide, 4, by decide, 1⟩ = [] := Yasuhara.Step6.impossible_congruence

theorem modulus_one_regression (n : ℕ) :
    Yasuhara.Step6.testCongruence (n := n) ⟨1, by decide, 1, by decide, 0⟩ = [[]] := Yasuhara.Step6.modulus_one

theorem shifted_upper_regression {n : ℕ} (r u : Term n) (c : Yasuhara.Step3.Constraint) :
    Yasuhara.Step6.normalize (⟨2, by decide, r, some u, none, some c⟩ : Yasuhara.Step5.Body n) =
      .pending ⟨2, by decide, Term.succ r, Term.succ u, Term.zero, c⟩ := rfl

theorem image_core_regression {n : ℕ} (r u l : Term n) :
    Yasuhara.Step6.normalize (⟨2, by decide, r, some u, some l, none⟩ : Yasuhara.Step5.Body n) =
      .pending ⟨1, by decide, r, u, l, ⟨1, by decide, 2, by decide, 0⟩⟩ := rfl

theorem unit_interval_regression {n : ℕ} (r u l : Term n) :
    Yasuhara.Step6.normalize (⟨1, by decide, r, some u, some l, none⟩ : Yasuhara.Step5.Body n) =
      .discharged [[.lt (Term.succ l) u, .lt r u]] := rfl

theorem independent_order_regression {n : ℕ} (gs hs : Yasuhara.Clause n) :
    Yasuhara.Step6.step6 (⟨[⟨gs, ⟨1, by decide, Term.zero, none, none, none⟩⟩], [hs]⟩ : Yasuhara.Step5.Output n) =
      ⟨[], [gs, hs]⟩ := by simp [Yasuhara.Step6.step6, Yasuhara.Step6.processBranches, Yasuhara.Step6.processBranch, Yasuhara.Step6.normalize, Yasuhara.Step6.attach, Yasuhara.Step6.Output.merge]

theorem empty_output_regression (n : ℕ) :
    (step6Number n (YasuharaStep5Computability.packOutput (⟨[], []⟩ : Yasuhara.Step5.Output n))).bind (unpackOutput n) = some ⟨[], []⟩ := by
  rw [step6Number_decode]
  rfl

theorem true_scope_zero_regression :
    (firstSixNumber 0 (Encodable.encode (QF.top : QF 1))).bind (unpackOutput 0) = some ⟨[], [[]]⟩ := by
  rw [firstSixNumber_decode]
  rfl

theorem false_scope_zero_regression :
    (firstSixNumber 0 (Encodable.encode (QF.bot : QF 1))).bind (unpackOutput 0) = some ⟨[], []⟩ := by
  rw [firstSixNumber_decode]
  rfl

end YuTong.Presburger.ComputabilityFoundation.YasuharaStep6Computability

