module

public import YasuharaCongruenceComputability

/-!
Fixed-scope primitive recursiveness of the full existing Yasuhara Step 3.
The original common-bound preparation is combined with the previously
classified congruence solver. Exact equality retains list order, guards,
absent congruences and the rejection of inconsistent clauses.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaStep3Computability

abbrev BoundsFields (n : ℕ) := PositiveCoefficient × Term n × List (Term n) × List (Term n)

def boundsEquiv (n : ℕ) : Yasuhara.Step3.Bounds n ≃ BoundsFields n where
  toFun b := (⟨b.coefficient, b.positive⟩, b.residual, b.uppers, b.lowers)
  invFun p := ⟨p.1.val, p.1.property, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv b := by cases b; rfl
  right_inv p := by rcases p with ⟨⟨k, hk⟩, r, u, l⟩; rfl

instance boundsPrimcodable (n : ℕ) : Primcodable (Yasuhara.Step3.Bounds n) :=
  Primcodable.ofEquiv (BoundsFields n) (boundsEquiv n)

theorem bounds_fields_primrec (n : ℕ) : Primrec (boundsEquiv n) := Primrec.of_equiv

theorem bounds_fromFields_primrec (n : ℕ) : Primrec (boundsEquiv n).symm := Primrec.of_equiv_symm

theorem bounds_positive_primrec (n : ℕ) :
    Primrec (fun b : Yasuhara.Step3.Bounds n => (⟨b.coefficient, b.positive⟩ : PositiveCoefficient)) :=
  Primrec.fst.comp (bounds_fields_primrec n)

theorem bounds_coefficient_primrec (n : ℕ) : Primrec (@Yasuhara.Step3.Bounds.coefficient n) :=
  positiveCoefficient_value_primrec.comp (bounds_positive_primrec n)

theorem bounds_residual_primrec (n : ℕ) : Primrec (@Yasuhara.Step3.Bounds.residual n) :=
  Primrec.fst.comp (Primrec.snd.comp (bounds_fields_primrec n))

theorem bounds_uppers_primrec (n : ℕ) : Primrec (@Yasuhara.Step3.Bounds.uppers n) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (bounds_fields_primrec n)))

theorem bounds_lowers_primrec (n : ℕ) : Primrec (@Yasuhara.Step3.Bounds.lowers n) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (bounds_fields_primrec n)))

abbrev TargetFields (n : ℕ) := Yasuhara.Step3.Bounds n × ℕ × Term n × Term n

theorem raiseTarget_primrec (n : ℕ) :
    Primrec (fun p : TargetFields n => Yasuhara.Step3.raiseTarget p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  (term_add_primrec n).comp
    ((scale_primrec n).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    ((scale_primrec n).comp ((bounds_coefficient_primrec n).comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))

theorem freshTarget_primrec (n : ℕ) :
    Primrec (fun p : TargetFields n => Yasuhara.Step3.freshTarget p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  (term_add_primrec n).comp
    ((scale_primrec n).comp ((bounds_coefficient_primrec n).comp Primrec.fst)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    ((scale_primrec n).comp (Primrec.fst.comp Primrec.snd) ((bounds_residual_primrec n).comp Primrec.fst))

abbrev EnlargeFields (n : ℕ) := Yasuhara.Step3.Bounds n × PositiveCoefficient × Term n

def enlargeFields (n : ℕ) (p : EnlargeFields n) : Yasuhara.Step3.Bounds n :=
  Yasuhara.Step3.enlarge p.1 p.2.1.val p.2.1.property p.2.2

theorem enlargeFields_primrec (n : ℕ) : Primrec (enlargeFields n) := by
  have hk : Primrec (fun p : EnlargeFields n => p.2.1.val) :=
    positiveCoefficient_value_primrec.comp (Primrec.fst.comp Primrec.snd)
  have hc : Primrec (fun p : EnlargeFields n => p.1.coefficient) :=
    (bounds_coefficient_primrec n).comp Primrec.fst
  have hr : Primrec (fun p : EnlargeFields n => p.1.residual) :=
    (bounds_residual_primrec n).comp Primrec.fst
  have hterm : Primrec (fun p : EnlargeFields n =>
      Term.add (Term.scale p.2.1.val p.1.residual) (Term.scale p.1.coefficient p.2.2)) :=
    (term_add_primrec n).comp ((scale_primrec n).comp hk hr)
      ((scale_primrec n).comp hc (Primrec.snd.comp Primrec.snd))
  have ht : Primrec₂ (fun (p : EnlargeFields n) (t : Term n) => Yasuhara.Step3.raiseTarget p.1 p.2.1.val p.2.2 t) :=
    (raiseTarget_primrec n).comp ((Primrec.fst.comp Primrec.fst).pair
      ((hk.comp Primrec.fst).pair ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))
  have hu : Primrec (fun p : EnlargeFields n => p.1.uppers.map (Yasuhara.Step3.raiseTarget p.1 p.2.1.val p.2.2)) :=
    Primrec.list_map ((bounds_uppers_primrec n).comp Primrec.fst) ht
  have hl : Primrec (fun p : EnlargeFields n => p.1.lowers.map (Yasuhara.Step3.raiseTarget p.1 p.2.1.val p.2.2)) :=
    Primrec.list_map ((bounds_lowers_primrec n).comp Primrec.fst) ht
  exact (bounds_fromFields_primrec n).comp
    ((YasuharaCongruence.positiveMul_primrec.comp (Primrec.fst.comp Primrec.snd)
      ((bounds_positive_primrec n).comp Primrec.fst)).pair (hterm.pair (hu.pair hl)))

def pushBound (n : ℕ) (lower : Bool) (p : Yasuhara.Step3.Bounds n × Term n) : Yasuhara.Step3.Bounds n :=
  if lower then { p.1 with lowers := p.2 :: p.1.lowers }
  else { p.1 with uppers := p.2 :: p.1.uppers }

theorem pushBound_primrec (n : ℕ) (lower : Bool) : Primrec (pushBound n lower) := by
  have hk := (bounds_positive_primrec n).comp (Primrec.fst : Primrec (fun p : Yasuhara.Step3.Bounds n × Term n => p.1))
  have hr := (bounds_residual_primrec n).comp (Primrec.fst : Primrec (fun p : Yasuhara.Step3.Bounds n × Term n => p.1))
  have hu := (bounds_uppers_primrec n).comp (Primrec.fst : Primrec (fun p : Yasuhara.Step3.Bounds n × Term n => p.1))
  have hl := (bounds_lowers_primrec n).comp (Primrec.fst : Primrec (fun p : Yasuhara.Step3.Bounds n × Term n => p.1))
  cases lower with
  | false => exact (bounds_fromFields_primrec n).comp (hk.pair (hr.pair ((Primrec.list_cons.comp Primrec.snd hu).pair hl)))
  | true => exact (bounds_fromFields_primrec n).comp (hk.pair (hr.pair (hu.pair (Primrec.list_cons.comp Primrec.snd hl))))

abbrev InsertBoundFields (n : ℕ) := Yasuhara.Step3.Bounds n × PositiveCoefficient × Term n × Term n

def insertBoundFields (n : ℕ) (lower : Bool) (p : InsertBoundFields n) : Yasuhara.Step3.Bounds n :=
  Yasuhara.Step3.insertBound p.1 lower p.2.1.val p.2.1.property p.2.2.1 p.2.2.2

theorem insertBoundFields_primrec (n : ℕ) (lower : Bool) : Primrec (insertBoundFields n lower) := by
  have he : Primrec (fun p : InsertBoundFields n => Yasuhara.Step3.enlarge p.1 p.2.1.val p.2.1.property p.2.2.1) :=
    (enlargeFields_primrec n).comp (Primrec.fst.pair
      ((Primrec.fst.comp Primrec.snd).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
  have hf : Primrec (fun p : InsertBoundFields n => Yasuhara.Step3.freshTarget p.1 p.2.1.val p.2.2.1 p.2.2.2) :=
    (freshTarget_primrec n).comp (Primrec.fst.pair
      ((positiveCoefficient_value_primrec.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)))
  exact (pushBound_primrec n lower).comp (he.pair hf)

abbrev PreparedFields (n : ℕ) := List (Yasuhara.PositiveAtom n) × Yasuhara.Step3.Bounds n × List Yasuhara.Step3.Constraint

def preparedEquiv (n : ℕ) : Yasuhara.Step3.Prepared n ≃ PreparedFields n where
  toFun p := (p.guards, p.bounds, p.congruences)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by rcases p with ⟨g, b, c⟩; rfl

instance preparedPrimcodable (n : ℕ) : Primcodable (Yasuhara.Step3.Prepared n) :=
  Primcodable.ofEquiv (PreparedFields n) (preparedEquiv n)

theorem prepared_fields_primrec (n : ℕ) : Primrec (preparedEquiv n) := Primrec.of_equiv

theorem prepared_fromFields_primrec (n : ℕ) : Primrec (preparedEquiv n).symm := Primrec.of_equiv_symm

theorem prepared_guards_primrec (n : ℕ) : Primrec (@Yasuhara.Step3.Prepared.guards n) :=
  Primrec.fst.comp (prepared_fields_primrec n)

theorem prepared_bounds_primrec (n : ℕ) : Primrec (@Yasuhara.Step3.Prepared.bounds n) :=
  Primrec.fst.comp (Primrec.snd.comp (prepared_fields_primrec n))

theorem prepared_congruences_primrec (n : ℕ) : Primrec (@Yasuhara.Step3.Prepared.congruences n) :=
  Primrec.snd.comp (Primrec.snd.comp (prepared_fields_primrec n))

def insertGuard (n : ℕ) (p : Yasuhara.Step3.Prepared n) (g : Yasuhara.PositiveAtom n) : Yasuhara.Step3.Prepared n :=
  ⟨g :: p.guards, p.bounds, p.congruences⟩

def insertUpper (n : ℕ) (p : Yasuhara.Step3.Prepared n) (b : YasuharaStep2Computability.BoundFields n) : Yasuhara.Step3.Prepared n :=
  ⟨p.guards, insertBoundFields n false (p.bounds, b.1, b.2.1, b.2.2), p.congruences⟩

/-- A lower atom stores threshold first and residual second. Keep the swap. -/
def insertLower (n : ℕ) (p : Yasuhara.Step3.Prepared n) (b : YasuharaStep2Computability.BoundFields n) : Yasuhara.Step3.Prepared n :=
  ⟨p.guards, insertBoundFields n true (p.bounds, b.1, b.2.2, b.2.1), p.congruences⟩

def insertResidue (n : ℕ) (p : Yasuhara.Step3.Prepared n) (b : YasuharaStep2Computability.ResidueFields) : Yasuhara.Step3.Prepared n :=
  ⟨p.guards, p.bounds, YasuharaCongruence.constraintEquiv.symm b :: p.congruences⟩

theorem insertGuard_primrec (n : ℕ) : Primrec₂ (insertGuard n) :=
  (prepared_fromFields_primrec n).comp
    ((Primrec.list_cons.comp Primrec.snd ((prepared_guards_primrec n).comp Primrec.fst)).pair
      (((prepared_bounds_primrec n).comp Primrec.fst).pair ((prepared_congruences_primrec n).comp Primrec.fst)))

theorem insertUpper_primrec (n : ℕ) : Primrec₂ (insertUpper n) :=
  (prepared_fromFields_primrec n).comp (((prepared_guards_primrec n).comp Primrec.fst).pair
    (((insertBoundFields_primrec n false).comp (((prepared_bounds_primrec n).comp Primrec.fst).pair Primrec.snd)).pair
      ((prepared_congruences_primrec n).comp Primrec.fst)))

theorem insertLower_primrec (n : ℕ) : Primrec₂ (insertLower n) :=
  (prepared_fromFields_primrec n).comp (((prepared_guards_primrec n).comp Primrec.fst).pair
    (((insertBoundFields_primrec n true).comp (((prepared_bounds_primrec n).comp Primrec.fst).pair
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))).pair
      ((prepared_congruences_primrec n).comp Primrec.fst)))

theorem insertResidue_primrec (n : ℕ) : Primrec₂ (insertResidue n) :=
  (prepared_fromFields_primrec n).comp (((prepared_guards_primrec n).comp Primrec.fst).pair
    (((prepared_bounds_primrec n).comp Primrec.fst).pair
      (Primrec.list_cons.comp (YasuharaCongruence.constraint_fromFields_primrec.comp Primrec.snd)
        ((prepared_congruences_primrec n).comp Primrec.fst))))

/-- A parameterized sum dispatcher keeps its branch functions binary. -/
theorem sumDispatch_primrec {α β γ δ : Type} [Primcodable α] [Primcodable β]
    [Primcodable γ] [Primcodable δ] (f : α → β → δ) (g : α → γ → δ)
    (hf : Primrec₂ f) (hg : Primrec₂ g) :
    Primrec₂ (fun a s => Sum.elim (f a) (g a) s) := by
  have hl : Primrec₂ (fun (p : α × (β ⊕ γ)) (b : β) => f p.1 b) :=
    hf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hr : Primrec₂ (fun (p : α × (β ⊕ γ)) (c : γ) => g p.1 c) :=
    hg.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have h := sumCase_primrec _ _ _ Primrec.snd hl hr
  exact Primrec.of_eq h (fun p => by rcases p with ⟨a, s⟩; cases s <;> rfl)

def insertFields (n : ℕ) (p : Yasuhara.Step3.Prepared n) (a : YasuharaStep2Computability.NormalFields n) : Yasuhara.Step3.Prepared n :=
  Sum.elim (insertGuard n p)
    (Sum.elim (insertUpper n p) (Sum.elim (insertLower n p) (insertResidue n p))) a

theorem insertFields_primrec (n : ℕ) : Primrec₂ (insertFields n) :=
  sumDispatch_primrec _ _ (insertGuard_primrec n)
    (sumDispatch_primrec _ _ (insertUpper_primrec n)
      (sumDispatch_primrec _ _ (insertLower_primrec n) (insertResidue_primrec n)))

theorem insertFields_eq {n : ℕ} (a : Yasuhara.Step2.NormalAtom n) (p : Yasuhara.Step3.Prepared n) :
    insertFields n p (YasuharaStep2Computability.normalEquiv n a) = Yasuhara.Step3.insert a p := by cases a <;> rfl

theorem insert_primrec (n : ℕ) : Primrec₂ (@Yasuhara.Step3.insert n) :=
  Primrec.of_eq ((insertFields_primrec n).comp Primrec.snd ((YasuharaStep2Computability.normal_fields_primrec n).comp Primrec.fst))
    (fun p => insertFields_eq p.1 p.2)

def prepareFold (n : ℕ) (cs : Yasuhara.Step2.Clause n) : Yasuhara.Step3.Prepared n :=
  cs.foldr Yasuhara.Step3.insert Yasuhara.Step3.Prepared.empty

theorem prepareFold_eq (n : ℕ) (cs : Yasuhara.Step2.Clause n) : prepareFold n cs = Yasuhara.Step3.prepare cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    simpa only [prepareFold, List.foldr_cons, Yasuhara.Step3.prepare] using congrArg (Yasuhara.Step3.insert a) ih

theorem prepare_primrec (n : ℕ) : Primrec (@Yasuhara.Step3.prepare n) := by
  have hs : Primrec₂ (fun (_ : Yasuhara.Step2.Clause n) (p : Yasuhara.Step2.NormalAtom n × Yasuhara.Step3.Prepared n) => Yasuhara.Step3.insert p.1 p.2) :=
    (insert_primrec n).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have h : Primrec (prepareFold n) := Primrec.list_foldr Primrec.id (Primrec.const Yasuhara.Step3.Prepared.empty) hs
  exact Primrec.of_eq h (prepareFold_eq n)

abbrev ClauseFields (n : ℕ) := List (Yasuhara.PositiveAtom n) × Yasuhara.Step3.Bounds n × Option Yasuhara.Step3.Constraint

def clauseEquiv (n : ℕ) : Yasuhara.Step3.Clause n ≃ ClauseFields n where
  toFun c := (c.guards, c.bounds, c.congruence)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨g, b, c⟩; rfl

instance clausePrimcodable (n : ℕ) : Primcodable (Yasuhara.Step3.Clause n) :=
  Primcodable.ofEquiv (ClauseFields n) (clauseEquiv n)

theorem clause_fields_primrec (n : ℕ) : Primrec (clauseEquiv n) := Primrec.of_equiv

theorem clause_fromFields_primrec (n : ℕ) : Primrec (clauseEquiv n).symm := Primrec.of_equiv_symm

/-- An absent system remains absent; a nonempty inconsistent system rejects. -/
def finishData (n : ℕ) (p : Yasuhara.Step3.Prepared n) : Option (Yasuhara.Step3.Clause n) :=
  if p.congruences.length = 0 then some ⟨p.guards, p.bounds, none⟩
  else (Yasuhara.Step3.solve p.congruences).map (fun e => ⟨p.guards, p.bounds, some e⟩)

theorem finishData_eq (n : ℕ) (p : Yasuhara.Step3.Prepared n) : finishData n p = Yasuhara.Step3.finishClause p := by
  cases h : p.congruences <;> simp [finishData, Yasuhara.Step3.finishClause, h]

theorem finishData_primrec (n : ℕ) : Primrec (finishData n) := by
  have hz : Primrec (fun p : Yasuhara.Step3.Prepared n => (some ⟨p.guards, p.bounds, none⟩ : Option (Yasuhara.Step3.Clause n))) :=
    Primrec.option_some.comp ((clause_fromFields_primrec n).comp
      ((prepared_guards_primrec n).pair ((prepared_bounds_primrec n).pair (Primrec.const none))))
  have hf : Primrec₂ (fun (p : Yasuhara.Step3.Prepared n) (e : Yasuhara.Step3.Constraint) =>
      (⟨p.guards, p.bounds, some e⟩ : Yasuhara.Step3.Clause n)) :=
    (clause_fromFields_primrec n).comp (((prepared_guards_primrec n).comp Primrec.fst).pair
      (((prepared_bounds_primrec n).comp Primrec.fst).pair (Primrec.option_some.comp Primrec.snd)))
  have hs := Primrec.option_map (YasuharaCongruence.solve_primrec.comp (prepared_congruences_primrec n)) hf
  exact Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp (prepared_congruences_primrec n))
    (Primrec.const 0)) hz hs

theorem finishClause_primrec (n : ℕ) : Primrec (@Yasuhara.Step3.finishClause n) :=
  Primrec.of_eq (finishData_primrec n) (finishData_eq n)

theorem clause_primrec (n : ℕ) : Primrec (@Yasuhara.Step3.clause n) :=
  (finishClause_primrec n).comp (prepare_primrec n)

def prependResult (n : ℕ) (r : Option (Yasuhara.Step3.Clause n)) (tail : Yasuhara.Step3.DNF n) : Yasuhara.Step3.DNF n :=
  r.elim tail (fun c => c :: tail)

theorem prependResult_primrec (n : ℕ) : Primrec₂ (prependResult n) := by
  have hs : Primrec₂ (fun (p : Option (Yasuhara.Step3.Clause n) × Yasuhara.Step3.DNF n) (c : Yasuhara.Step3.Clause n) => c :: p.2) :=
    Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have h := Primrec.option_casesOn Primrec.fst Primrec.snd hs
  exact Primrec.of_eq h (fun p => by rcases p with ⟨r, tail⟩; cases r <;> rfl)

def step3Fold (n : ℕ) (d : Yasuhara.Step2.DNF n) : Yasuhara.Step3.DNF n :=
  d.foldr (fun c tail => prependResult n (Yasuhara.Step3.clause c) tail) []

theorem step3Fold_eq (n : ℕ) (d : Yasuhara.Step2.DNF n) : step3Fold n d = Yasuhara.Step3.step3 d := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    cases h : Yasuhara.Step3.clause c <;> simp [step3Fold, Yasuhara.Step3.step3, prependResult, h] at ih ⊢ <;> exact ih

theorem step3_primrec (n : ℕ) : Primrec (@Yasuhara.Step3.step3 n) := by
  have hs : Primrec₂ (fun (_ : Yasuhara.Step2.DNF n) (p : Yasuhara.Step2.Clause n × Yasuhara.Step3.DNF n) =>
      prependResult n (Yasuhara.Step3.clause p.1) p.2) :=
    (prependResult_primrec n).comp ((clause_primrec n).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have h : Primrec (step3Fold n) := Primrec.list_foldr Primrec.id (Primrec.const []) hs
  exact Primrec.of_eq h (step3Fold_eq n)

theorem step3_computable (n : ℕ) : Computable (@Yasuhara.Step3.step3 n) := (step3_primrec n).to_comp

theorem firstThree_primrec (n : ℕ) : Primrec (@Yasuhara.Step3.firstThree n) :=
  (step3_primrec n).comp (YasuharaStep2Computability.firstTwo_primrec n)

theorem firstThree_computable (n : ℕ) : Computable (@Yasuhara.Step3.firstThree n) := (firstThree_primrec n).to_comp

theorem firstThree_semantics {n : ℕ} (q : QF (n + 1)) (x : ℕ) (ρ : Env n) :
    Yasuhara.Step3.dnfEval (Yasuhara.Step3.firstThree q) x ρ ↔ q.eval (push x ρ) := Yasuhara.Step3.firstThree_correct q x ρ

theorem firstThree_exists_semantics {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (∃ x, Yasuhara.Step3.dnfEval (Yasuhara.Step3.firstThree q) x ρ) ↔ ∃ x, q.eval (push x ρ) := Yasuhara.Step3.firstThree_exists_correct q ρ

def packDNF {n : ℕ} (d : Yasuhara.Step3.DNF n) : ℕ := Encodable.encode d

def unpackDNF (n code : ℕ) : Option (Yasuhara.Step3.DNF n) := Encodable.decode code

theorem unpack_packDNF {n : ℕ} (d : Yasuhara.Step3.DNF n) : unpackDNF n (packDNF d) = some d := Encodable.encodek d

theorem packDNF_injective (n : ℕ) : Function.Injective (@packDNF n) := by
  intro d e h
  have he := congrArg (unpackDNF n) h
  simpa only [unpack_packDNF, Option.some.injEq] using he

theorem packDNF_primrec (n : ℕ) : Primrec (@packDNF n) := Primrec.encode

theorem unpackDNF_primrec (n : ℕ) : Primrec (unpackDNF n) := Primrec.decode

def step3Number (n code : ℕ) : Option ℕ :=
  (YasuharaStep2Computability.unpackNormalDNF n code).map (fun d => packDNF (Yasuhara.Step3.step3 d))

theorem step3Number_primrec (n : ℕ) : Primrec (step3Number n) :=
  Primrec.option_map (YasuharaStep2Computability.unpackNormalDNF_primrec n)
    ((packDNF_primrec n).comp ((step3_primrec n).comp Primrec.snd))

theorem step3Number_encode {n : ℕ} (d : Yasuhara.Step2.DNF n) :
    step3Number n (YasuharaStep2Computability.packNormalDNF d) = some (packDNF (Yasuhara.Step3.step3 d)) := by
  unfold step3Number
  rw [YasuharaStep2Computability.unpack_packNormalDNF]
  rfl

theorem step3Number_decode {n : ℕ} (d : Yasuhara.Step2.DNF n) :
    (step3Number n (YasuharaStep2Computability.packNormalDNF d)).bind (unpackDNF n) = some (Yasuhara.Step3.step3 d) := by
  rw [step3Number_encode]
  exact unpack_packDNF _

theorem step3Number_reject (n code : ℕ) (h : YasuharaStep2Computability.unpackNormalDNF n code = none) :
    step3Number n code = none := by simp [step3Number, h]

theorem step3Number_sound (n code out : ℕ) (h : step3Number n code = some out) :
    ∃ d : Yasuhara.Step2.DNF n, YasuharaStep2Computability.unpackNormalDNF n code = some d ∧
      out = packDNF (Yasuhara.Step3.step3 d) ∧ unpackDNF n out = some (Yasuhara.Step3.step3 d) := by
  cases hd : YasuharaStep2Computability.unpackNormalDNF n code with
  | none => simp [step3Number, hd] at h
  | some d =>
    have he : packDNF (Yasuhara.Step3.step3 d) = out := by simpa [step3Number, hd] using h
    refine ⟨d, ?_, he.symm, ?_⟩
    · rfl
    · rw [← he, unpack_packDNF]

theorem step3Number_semantics (n code out : ℕ) (h : step3Number n code = some out)
    (x : ℕ) (ρ : Env n) :
    ∃ d : Yasuhara.Step2.DNF n, ∃ e : Yasuhara.Step3.DNF n, YasuharaStep2Computability.unpackNormalDNF n code = some d ∧
      unpackDNF n out = some e ∧ (Yasuhara.Step3.dnfEval e x ρ ↔ Yasuhara.Step2.dnfEval d x ρ) := by
  obtain ⟨d, hd, _, he⟩ := step3Number_sound n code out h
  exact ⟨d, Yasuhara.Step3.step3 d, hd, he, Yasuhara.Step3.step3_correct d x ρ⟩

def firstThreeNumber (n code : ℕ) : Option ℕ :=
  (Encodable.decode (α := QF (n + 1)) code).map (fun q => packDNF (Yasuhara.Step3.firstThree q))

theorem firstThreeNumber_primrec (n : ℕ) : Primrec (firstThreeNumber n) :=
  Primrec.option_map Primrec.decode
    ((packDNF_primrec n).comp ((firstThree_primrec n).comp Primrec.snd))

theorem firstThreeNumber_computable (n : ℕ) : Computable (firstThreeNumber n) := (firstThreeNumber_primrec n).to_comp

theorem firstThreeNumber_encode {n : ℕ} (q : QF (n + 1)) :
    firstThreeNumber n (Encodable.encode q) = some (packDNF (Yasuhara.Step3.firstThree q)) := by
  exact congrArg (fun r : Option (QF (n + 1)) => r.map (fun p => packDNF (Yasuhara.Step3.firstThree p))) (Encodable.encodek q)

theorem firstThreeNumber_decode {n : ℕ} (q : QF (n + 1)) :
    (firstThreeNumber n (Encodable.encode q)).bind (unpackDNF n) = some (Yasuhara.Step3.firstThree q) := by
  rw [firstThreeNumber_encode]
  exact unpack_packDNF _

theorem firstThreeNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n + 1)) code = none) :
    firstThreeNumber n code = none := by simp [firstThreeNumber, h]

theorem firstThreeNumber_pipeline (n code : ℕ) :
    (YasuharaStep2Computability.firstTwoNumber n code).bind (step3Number n) = firstThreeNumber n code := by
  unfold YasuharaStep2Computability.firstTwoNumber firstThreeNumber
  cases h : Encodable.decode (α := QF (n + 1)) code with
  | none => rfl
  | some q =>
    change step3Number n (YasuharaStep2Computability.packNormalDNF (Yasuhara.Step2.firstTwo q)) = some (packDNF (Yasuhara.Step3.firstThree q))
    exact step3Number_encode _

theorem firstThreeNumber_sound (n code out : ℕ) (h : firstThreeNumber n code = some out) :
    ∃ q : QF (n + 1), Encodable.decode code = some q ∧
      out = packDNF (Yasuhara.Step3.firstThree q) ∧ unpackDNF n out = some (Yasuhara.Step3.firstThree q) := by
  cases hd : Encodable.decode (α := QF (n + 1)) code with
  | none => simp [firstThreeNumber, hd] at h
  | some q =>
    have he : packDNF (Yasuhara.Step3.firstThree q) = out := by simpa [firstThreeNumber, hd] using h
    refine ⟨q, ?_, he.symm, ?_⟩
    · rfl
    · rw [← he, unpack_packDNF]

theorem firstThreeNumber_semantics (n code out : ℕ) (h : firstThreeNumber n code = some out)
    (x : ℕ) (ρ : Env n) :
    ∃ q : QF (n + 1), ∃ d : Yasuhara.Step3.DNF n, Encodable.decode code = some q ∧ unpackDNF n out = some d ∧
      (∀ c ∈ d, Yasuhara.Step3.optionalBounded c.congruence) ∧ (Yasuhara.Step3.dnfEval d x ρ ↔ q.eval (push x ρ)) := by
  obtain ⟨q, hq, _, hd⟩ := firstThreeNumber_sound n code out h
  exact ⟨q, Yasuhara.Step3.firstThree q, hq, hd,
    fun c hc => Yasuhara.Step3.step3_bounded (Yasuhara.Step2.firstTwo q) c hc, Yasuhara.Step3.firstThree_correct q x ρ⟩

theorem empty_dnf_regression (n : ℕ) :
    (step3Number n (YasuharaStep2Computability.packNormalDNF ([] : Yasuhara.Step2.DNF n))).bind (unpackDNF n) = some [] := by
  rw [step3Number_decode]
  rfl

theorem empty_clause_absence_regression (n : ℕ) :
    ((step3Number n (YasuharaStep2Computability.packNormalDNF ([[]] : Yasuhara.Step2.DNF n))).bind (unpackDNF n)).map
      (fun d => d.map Yasuhara.Step3.Clause.congruence) = some [none] := by
  rw [step3Number_decode]
  rfl

theorem inconsistent_clause_regression :
    (step3Number 0 (YasuharaStep2Computability.packNormalDNF
      ([[Yasuhara.Step2.NormalAtom.residue 1 (by decide) 2 (by decide) 0,
        Yasuhara.Step2.NormalAtom.residue 1 (by decide) 2 (by decide) 1]] : Yasuhara.Step2.DNF 0))).bind
        (unpackDNF 0) = some [] := by
  rw [step3Number_decode]
  rfl

theorem true_scope_zero_regression :
    (firstThreeNumber 0 (Encodable.encode (QF.top : QF 1))).bind (unpackDNF 0) =
      some [⟨[], Yasuhara.Step3.Bounds.empty, none⟩] := by
  rw [firstThreeNumber_decode]
  rfl

end YuTong.Presburger.ComputabilityFoundation.YasuharaStep3Computability
