module

public import YasuharaStep4Computability
public import YasuharaStep5

/-!
Fixed-scope primitive recursiveness of the original Step 5 stable partition.
The presence test is structural. Guards remain attached to their own branch.
No satisfiability test or missing-constraint elimination is substituted.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaStep5Computability

abbrev BodyFields (n : ℕ) := PositiveCoefficient × Term n × Option (Term n) ×
  Option (Term n) × Option Yasuhara.Step3.Constraint

def bodyEquiv (n : ℕ) : Yasuhara.Step5.Body n ≃ BodyFields n where
  toFun b := (⟨b.coefficient, b.positive⟩, b.residual, b.upper, b.lower, b.congruence)
  invFun p := ⟨p.1.val, p.1.property, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv b := by cases b; rfl
  right_inv p := by rcases p with ⟨⟨k, hk⟩, r, u, l, c⟩; rfl

instance bodyPrimcodable (n : ℕ) : Primcodable (Yasuhara.Step5.Body n) :=
  Primcodable.ofEquiv (BodyFields n) (bodyEquiv n)

theorem body_fields_primrec (n : ℕ) : Primrec (bodyEquiv n) := Primrec.of_equiv

theorem body_fromFields_primrec (n : ℕ) : Primrec (bodyEquiv n).symm := Primrec.of_equiv_symm

theorem body_upper_primrec (n : ℕ) : Primrec (@Yasuhara.Step5.Body.upper n) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (body_fields_primrec n)))

theorem body_lower_primrec (n : ℕ) : Primrec (@Yasuhara.Step5.Body.lower n) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (body_fields_primrec n))))

theorem body_congruence_primrec (n : ℕ) : Primrec (@Yasuhara.Step5.Body.congruence n) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (body_fields_primrec n))))

theorem body_ofClause_primrec (n : ℕ) : Primrec (@Yasuhara.Step5.Body.ofClause n) :=
  (body_fromFields_primrec n).comp (Primrec.snd.comp (YasuharaStep4Computability.clause_fields_primrec n))

theorem body_toStep4_primrec (n : ℕ) : Primrec (@Yasuhara.Step5.Body.toStep4 n) :=
  (YasuharaStep4Computability.clause_fromFields_primrec n).comp ((Primrec.const ([] : List (Yasuhara.PositiveAtom n))).pair
    (body_fields_primrec n))

def optionPresent {α : Type} : Option α → Bool
  | none => false
  | some _ => true

theorem optionPresent_primrec {α : Type} [Primcodable α] : Primrec (@optionPresent α) := by
  have hs : Primrec₂ (fun (_ : Option α) (_ : α) => true) := Primrec.const true
  have h : Primrec (fun r : Option α => Option.casesOn (motive := fun _ => Bool) r false (fun _ => true)) :=
    Primrec.option_casesOn Primrec.id (Primrec.const false) hs
  exact Primrec.of_eq h (fun r => by cases r <;> rfl)

def presenceData (n : ℕ) (b : Yasuhara.Step5.Body n) : Bool :=
  if optionPresent b.upper then true else
    if optionPresent b.lower then true else optionPresent b.congruence

theorem presenceData_eq (n : ℕ) (b : Yasuhara.Step5.Body n) : presenceData n b = b.hasConstraints := by
  rcases b with ⟨k, hk, r, u, l, c⟩
  cases u <;> cases l <;> cases c <;> rfl

theorem presenceData_primrec (n : ℕ) : Primrec (presenceData n) :=
  Primrec.ite (Primrec.eq.comp (optionPresent_primrec.comp (body_upper_primrec n)) (Primrec.const true))
    (Primrec.const true)
    (Primrec.ite (Primrec.eq.comp (optionPresent_primrec.comp (body_lower_primrec n)) (Primrec.const true))
      (Primrec.const true) (optionPresent_primrec.comp (body_congruence_primrec n)))

theorem hasConstraints_primrec (n : ℕ) : Primrec (@Yasuhara.Step5.Body.hasConstraints n) :=
  Primrec.of_eq (presenceData_primrec n) (presenceData_eq n)

abbrev BranchFields (n : ℕ) := List (Yasuhara.PositiveAtom n) × Yasuhara.Step5.Body n

def branchEquiv (n : ℕ) : Yasuhara.Step5.Branch n ≃ BranchFields n where
  toFun b := (b.guards, b.body)
  invFun p := ⟨p.1, p.2⟩
  left_inv b := by cases b; rfl
  right_inv p := by cases p; rfl

instance branchPrimcodable (n : ℕ) : Primcodable (Yasuhara.Step5.Branch n) :=
  Primcodable.ofEquiv (BranchFields n) (branchEquiv n)

theorem branch_fields_primrec (n : ℕ) : Primrec (branchEquiv n) := Primrec.of_equiv

theorem branch_fromFields_primrec (n : ℕ) : Primrec (branchEquiv n).symm := Primrec.of_equiv_symm

theorem branch_ofClause_primrec (n : ℕ) : Primrec (@Yasuhara.Step5.Branch.ofClause n) :=
  (branch_fromFields_primrec n).comp ((Primrec.fst.comp (YasuharaStep4Computability.clause_fields_primrec n)).pair
    (body_ofClause_primrec n))

abbrev OutputFields (n : ℕ) := List (Yasuhara.Step5.Branch n) × Yasuhara.DNF n

def outputEquiv (n : ℕ) : Yasuhara.Step5.Output n ≃ OutputFields n where
  toFun o := (o.pending, o.independent)
  invFun p := ⟨p.1, p.2⟩
  left_inv o := by cases o; rfl
  right_inv p := by cases p; rfl

instance outputPrimcodable (n : ℕ) : Primcodable (Yasuhara.Step5.Output n) :=
  Primcodable.ofEquiv (OutputFields n) (outputEquiv n)

theorem output_fields_primrec (n : ℕ) : Primrec (outputEquiv n) := Primrec.of_equiv

theorem output_fromFields_primrec (n : ℕ) : Primrec (outputEquiv n).symm := Primrec.of_equiv_symm

theorem output_pending_primrec (n : ℕ) : Primrec (@Yasuhara.Step5.Output.pending n) :=
  Primrec.fst.comp (output_fields_primrec n)

theorem output_independent_primrec (n : ℕ) : Primrec (@Yasuhara.Step5.Output.independent n) :=
  Primrec.snd.comp (output_fields_primrec n)

theorem pendingOf_primrec (n : ℕ) : Primrec (@Yasuhara.Step5.pendingOf n) :=
  Primrec.ite (Primrec.eq.comp ((hasConstraints_primrec n).comp (body_ofClause_primrec n))
    (Primrec.const true)) (Primrec.option_some.comp (branch_ofClause_primrec n))
    (Primrec.const (none : Option (Yasuhara.Step5.Branch n)))

theorem independentOf_primrec (n : ℕ) : Primrec (@Yasuhara.Step5.independentOf n) :=
  Primrec.ite (Primrec.eq.comp ((hasConstraints_primrec n).comp (body_ofClause_primrec n))
    (Primrec.const true)) (Primrec.const (none : Option (Yasuhara.Clause n)))
    (Primrec.option_some.comp (Primrec.fst.comp (YasuharaStep4Computability.clause_fields_primrec n)))

def prependOption {α : Type} (r : Option α) (tail : List α) : List α :=
  r.elim tail (fun a => a :: tail)

theorem prependOption_primrec {α : Type} [Primcodable α] : Primrec₂ (@prependOption α) := by
  have hs : Primrec₂ (fun (p : Option α × List α) (a : α) => a :: p.2) :=
    Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have h : Primrec (fun p : Option α × List α => Option.casesOn (motive := fun _ => List α) p.1 p.2 (fun a => a :: p.2)) :=
    Primrec.option_casesOn Primrec.fst Primrec.snd hs
  exact Primrec.of_eq h (fun p => by rcases p with ⟨r, tail⟩; cases r <;> rfl)

def filterMapFold {α β : Type} (f : α → Option β) (xs : List α) : List β :=
  xs.foldr (fun a tail => prependOption (f a) tail) []

theorem filterMapFold_eq {α β : Type} (f : α → Option β) (xs : List α) :
    filterMapFold f xs = xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : f a <;> simp [filterMapFold, prependOption, h] at ih ⊢ <;> exact ih

theorem filterMap_primrec {α β : Type} [Primcodable α] [Primcodable β]
    (f : α → Option β) (hf : Primrec f) : Primrec (fun xs : List α => xs.filterMap f) := by
  have hs : Primrec₂ (fun (_ : List α) (p : α × List β) => prependOption (f p.1) p.2) :=
    prependOption_primrec.comp (hf.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have h : Primrec (filterMapFold f) := Primrec.list_foldr Primrec.id (Primrec.const ([] : List β)) hs
  exact Primrec.of_eq h (filterMapFold_eq f)

theorem step5_primrec (n : ℕ) : Primrec (@Yasuhara.Step5.step5 n) :=
  (output_fromFields_primrec n).comp
    ((filterMap_primrec _ (pendingOf_primrec n)).pair (filterMap_primrec _ (independentOf_primrec n)))

theorem step5_computable (n : ℕ) : Computable (@Yasuhara.Step5.step5 n) := (step5_primrec n).to_comp

theorem firstFive_primrec (n : ℕ) : Primrec (@Yasuhara.Step5.firstFive n) :=
  (step5_primrec n).comp (YasuharaStep4Computability.firstFour_primrec n)

theorem firstFive_computable (n : ℕ) : Computable (@Yasuhara.Step5.firstFive n) := (firstFive_primrec n).to_comp

theorem firstFive_semantics {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (Yasuhara.Step5.firstFive q).eval ρ ↔ ∃ x, q.eval (push x ρ) := Yasuhara.Step5.firstFive_correct q ρ

def packOutput {n : ℕ} (o : Yasuhara.Step5.Output n) : ℕ := Encodable.encode o

def unpackOutput (n code : ℕ) : Option (Yasuhara.Step5.Output n) := Encodable.decode code

theorem unpack_packOutput {n : ℕ} (o : Yasuhara.Step5.Output n) : unpackOutput n (packOutput o) = some o := Encodable.encodek o

theorem packOutput_injective (n : ℕ) : Function.Injective (@packOutput n) := by
  intro d e h
  have he := congrArg (unpackOutput n) h
  simpa only [unpack_packOutput, Option.some.injEq] using he

theorem packOutput_primrec (n : ℕ) : Primrec (@packOutput n) := Primrec.encode

theorem unpackOutput_primrec (n : ℕ) : Primrec (unpackOutput n) := Primrec.decode

def step5Number (n code : ℕ) : Option ℕ :=
  (YasuharaStep4Computability.unpackDNF n code).map (fun d => packOutput (Yasuhara.Step5.step5 d))

theorem step5Number_primrec (n : ℕ) : Primrec (step5Number n) :=
  Primrec.option_map (YasuharaStep4Computability.unpackDNF_primrec n) ((packOutput_primrec n).comp ((step5_primrec n).comp Primrec.snd))

theorem step5Number_encode {n : ℕ} (d : Yasuhara.Step4.DNF n) :
    step5Number n (YasuharaStep4Computability.packDNF d) = some (packOutput (Yasuhara.Step5.step5 d)) := by
  unfold step5Number
  rw [YasuharaStep4Computability.unpack_packDNF]
  rfl

theorem step5Number_decode {n : ℕ} (d : Yasuhara.Step4.DNF n) :
    (step5Number n (YasuharaStep4Computability.packDNF d)).bind (unpackOutput n) = some (Yasuhara.Step5.step5 d) := by
  rw [step5Number_encode]
  exact unpack_packOutput _

theorem step5Number_reject (n code : ℕ) (h : YasuharaStep4Computability.unpackDNF n code = none) :
    step5Number n code = none := by simp [step5Number, h]

theorem step5Number_sound (n code out : ℕ) (h : step5Number n code = some out) :
    ∃ d : Yasuhara.Step4.DNF n, YasuharaStep4Computability.unpackDNF n code = some d ∧ out = packOutput (Yasuhara.Step5.step5 d) ∧
      unpackOutput n out = some (Yasuhara.Step5.step5 d) := by
  cases hd : YasuharaStep4Computability.unpackDNF n code with
  | none => simp [step5Number, hd] at h
  | some d =>
    have he : packOutput (Yasuhara.Step5.step5 d) = out := by simpa [step5Number, hd] using h
    refine ⟨d, ?_, he.symm, ?_⟩
    · rfl
    · rw [← he, unpack_packOutput]

theorem step5Number_semantics (n code out : ℕ) (h : step5Number n code = some out) (ρ : Env n) :
    ∃ d : Yasuhara.Step4.DNF n, ∃ o : Yasuhara.Step5.Output n, YasuharaStep4Computability.unpackDNF n code = some d ∧ unpackOutput n out = some o ∧
      o.WellFormed ∧ (o.eval ρ ↔ ∃ x, Yasuhara.Step4.dnfEval d x ρ) := by
  obtain ⟨d, hd, _, ho⟩ := step5Number_sound n code out h
  exact ⟨d, Yasuhara.Step5.step5 d, hd, ho, Yasuhara.Step5.step5_wellFormed d, Yasuhara.Step5.step5_correct d ρ⟩

theorem step5Number_partition (n code out : ℕ) (h : step5Number n code = some out) :
    ∃ d : Yasuhara.Step4.DNF n, ∃ o : Yasuhara.Step5.Output n, YasuharaStep4Computability.unpackDNF n code = some d ∧ unpackOutput n out = some o ∧
      o.pending.length + o.independent.length = d.length := by
  obtain ⟨d, hd, _, ho⟩ := step5Number_sound n code out h
  exact ⟨d, Yasuhara.Step5.step5 d, hd, ho, Yasuhara.Step5.partition_length d⟩

def firstFiveNumber (n code : ℕ) : Option ℕ :=
  (Encodable.decode (α := QF (n + 1)) code).map (fun q => packOutput (Yasuhara.Step5.firstFive q))

theorem firstFiveNumber_primrec (n : ℕ) : Primrec (firstFiveNumber n) :=
  Primrec.option_map Primrec.decode ((packOutput_primrec n).comp ((firstFive_primrec n).comp Primrec.snd))

theorem firstFiveNumber_computable (n : ℕ) : Computable (firstFiveNumber n) := (firstFiveNumber_primrec n).to_comp

theorem firstFiveNumber_encode {n : ℕ} (q : QF (n + 1)) :
    firstFiveNumber n (Encodable.encode q) = some (packOutput (Yasuhara.Step5.firstFive q)) := by
  exact congrArg (fun r : Option (QF (n + 1)) => r.map (fun p => packOutput (Yasuhara.Step5.firstFive p))) (Encodable.encodek q)

theorem firstFiveNumber_decode {n : ℕ} (q : QF (n + 1)) :
    (firstFiveNumber n (Encodable.encode q)).bind (unpackOutput n) = some (Yasuhara.Step5.firstFive q) := by
  rw [firstFiveNumber_encode]
  exact unpack_packOutput _

theorem firstFiveNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n + 1)) code = none) :
    firstFiveNumber n code = none := by simp [firstFiveNumber, h]

theorem firstFiveNumber_pipeline (n code : ℕ) :
    (YasuharaStep4Computability.firstFourNumber n code).bind (step5Number n) = firstFiveNumber n code := by
  unfold YasuharaStep4Computability.firstFourNumber firstFiveNumber
  cases h : Encodable.decode (α := QF (n + 1)) code with
  | none => rfl
  | some q =>
    change step5Number n (YasuharaStep4Computability.packDNF (Yasuhara.Step4.firstFour q)) = some (packOutput (Yasuhara.Step5.firstFive q))
    exact step5Number_encode _

theorem firstFiveNumber_sound (n code out : ℕ) (h : firstFiveNumber n code = some out) :
    ∃ q : QF (n + 1), Encodable.decode code = some q ∧ out = packOutput (Yasuhara.Step5.firstFive q) ∧
      unpackOutput n out = some (Yasuhara.Step5.firstFive q) := by
  cases hd : Encodable.decode (α := QF (n + 1)) code with
  | none => simp [firstFiveNumber, hd] at h
  | some q =>
    have he : packOutput (Yasuhara.Step5.firstFive q) = out := by simpa [firstFiveNumber, hd] using h
    refine ⟨q, ?_, he.symm, ?_⟩
    · rfl
    · rw [← he, unpack_packOutput]

theorem firstFiveNumber_semantics (n code out : ℕ) (h : firstFiveNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n + 1), ∃ o : Yasuhara.Step5.Output n, Encodable.decode code = some q ∧ unpackOutput n out = some o ∧
      o.WellFormed ∧ o.Bounded ∧ (o.eval ρ ↔ ∃ x, q.eval (push x ρ)) := by
  obtain ⟨q, hq, _, ho⟩ := firstFiveNumber_sound n code out h
  exact ⟨q, Yasuhara.Step5.firstFive q, hq, ho, Yasuhara.Step5.firstFive_wellFormed q, Yasuhara.Step5.firstFive_bounded q, Yasuhara.Step5.firstFive_correct q ρ⟩

theorem firstFiveNumber_render_semantics (n code out : ℕ) (h : firstFiveNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n + 1), ∃ o : Yasuhara.Step5.Output n, Encodable.decode code = some q ∧ unpackOutput n out = some o ∧
      (o.render.eval ρ ↔ ∃ x, q.eval (push x ρ)) ∧ o.render.quantifierCount = o.pending.length := by
  obtain ⟨q, hq, _, ho⟩ := firstFiveNumber_sound n code out h
  exact ⟨q, Yasuhara.Step5.firstFive q, hq, ho, Yasuhara.Step5.firstFive_render_correct q ρ, Yasuhara.Step5.Output.render_quantifiers _⟩

theorem empty_dnf_regression (n : ℕ) :
    (step5Number n (YasuharaStep4Computability.packDNF ([] : Yasuhara.Step4.DNF n))).bind (unpackOutput n) = some ⟨[], []⟩ := by
  rw [step5Number_decode]
  rfl

theorem guard_only_regression {n : ℕ} (gs : Yasuhara.Clause n) :
    (step5Number n (YasuharaStep4Computability.packDNF ([⟨gs, 1, by decide, Term.zero, none, none, none⟩] : Yasuhara.Step4.DNF n))).bind
      (unpackOutput n) = some ⟨[], [gs]⟩ := by
  rw [step5Number_decode]
  rfl

theorem duplicate_guards_regression {n : ℕ} (gs : Yasuhara.Clause n) :
    Yasuhara.Step5.step5 ([⟨gs, 1, by decide, Term.zero, none, none, none⟩,
      ⟨gs, 1, by decide, Term.zero, none, none, none⟩] : Yasuhara.Step4.DNF n) = ⟨[], [gs, gs]⟩ := rfl

theorem upper_only_regression {n : ℕ} (t : Term n) :
    (Yasuhara.Step5.step5 ([⟨[], 1, by decide, Term.zero, some t, none, none⟩] : Yasuhara.Step4.DNF n)).pending.length = 1 := rfl

theorem lower_only_regression {n : ℕ} (t : Term n) :
    (Yasuhara.Step5.step5 ([⟨[], 1, by decide, Term.zero, none, some t, none⟩] : Yasuhara.Step4.DNF n)).pending.length = 1 := rfl

theorem congruence_only_regression {n : ℕ} (c : Yasuhara.Step3.Constraint) :
    (Yasuhara.Step5.step5 ([⟨[], 1, by decide, Term.zero, none, none, some c⟩] : Yasuhara.Step4.DNF n)).pending.length = 1 := rfl

theorem true_scope_zero_regression :
    (firstFiveNumber 0 (Encodable.encode (QF.top : QF 1))).bind (unpackOutput 0) = some ⟨[], [[]]⟩ := by
  rw [firstFiveNumber_decode]
  rfl

theorem false_scope_zero_regression :
    (firstFiveNumber 0 (Encodable.encode (QF.bot : QF 1))).bind (unpackOutput 0) = some ⟨[], []⟩ := by
  rw [firstFiveNumber_decode]
  rfl

end YuTong.Presburger.ComputabilityFoundation.YasuharaStep5Computability
