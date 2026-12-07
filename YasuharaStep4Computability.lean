module

public import YasuharaStep3Computability
public import YasuharaStep4

/-!
Fixed-scope primitive recursiveness of the existing explicit Step 4.
Enumerate every syntactic candidate with the existing comparison guards;
retain ties, duplicate branches, absence, and exact Cartesian ordering.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaStep4Computability

abbrev SelectionFields (n : ℕ) := List (Yasuhara.PositiveAtom n) × Option (Term n)

def selectionEquiv (n : ℕ) : Yasuhara.Step4.Selection n ≃ SelectionFields n where
  toFun s := (s.guards, s.target)
  invFun p := ⟨p.1, p.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by cases p; rfl

instance selectionPrimcodable (n : ℕ) : Primcodable (Yasuhara.Step4.Selection n) :=
  Primcodable.ofEquiv (SelectionFields n) (selectionEquiv n)

theorem selection_fields_primrec (n : ℕ) : Primrec (selectionEquiv n) := Primrec.of_equiv

theorem selection_fromFields_primrec (n : ℕ) : Primrec (selectionEquiv n).symm := Primrec.of_equiv_symm

theorem selection_guards_primrec (n : ℕ) : Primrec (@Yasuhara.Step4.Selection.guards n) :=
  Primrec.fst.comp (selection_fields_primrec n)

theorem selection_target_primrec (n : ℕ) : Primrec (@Yasuhara.Step4.Selection.target n) :=
  Primrec.snd.comp (selection_fields_primrec n)

theorem comparison_primrec (n : ℕ) (lower : Bool) : Primrec₂ (@Yasuhara.Step4.comparison n lower) := by
  cases lower with
  | false => exact (YasuharaLiterals.positive_lt_primrec n).comp Primrec.fst ((term_succ_primrec n).comp Primrec.snd)
  | true => exact (YasuharaLiterals.positive_lt_primrec n).comp Primrec.snd ((term_succ_primrec n).comp Primrec.fst)

theorem comparisonGuards_primrec (n : ℕ) (lower : Bool) : Primrec₂ (@Yasuhara.Step4.comparisonGuards n lower) := by
  have hs : Primrec₂ (fun (p : List (Term n) × Term n) (s : Term n) => Yasuhara.Step4.comparison lower p.2 s) :=
    (comparison_primrec n lower).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact Primrec.list_map Primrec.fst hs

theorem candidate_primrec (n : ℕ) (lower : Bool) : Primrec₂ (@Yasuhara.Step4.candidate n lower) :=
  (selection_fromFields_primrec n).comp (Primrec.pair (comparisonGuards_primrec n lower)
    (Primrec.option_some.comp Primrec.snd))

/-- The empty direction has one absent selection, not zero alternatives. -/
def selectData (n : ℕ) (lower : Bool) (ts : List (Term n)) : List (Yasuhara.Step4.Selection n) :=
  if ts.length = 0 then [⟨[], none⟩] else ts.map (Yasuhara.Step4.candidate lower ts)

theorem selectData_eq (n : ℕ) (lower : Bool) (ts : List (Term n)) :
    selectData n lower ts = Yasuhara.Step4.select lower ts := by
  cases ts <;> simp [selectData, Yasuhara.Step4.select]

theorem selectData_primrec (n : ℕ) (lower : Bool) : Primrec (selectData n lower) :=
  Primrec.ite (Primrec.eq.comp Primrec.list_length (Primrec.const 0))
    (Primrec.const ([⟨[], none⟩] : List (Yasuhara.Step4.Selection n)))
    (Primrec.list_map Primrec.id (candidate_primrec n lower))

theorem select_primrec (n : ℕ) (lower : Bool) : Primrec (@Yasuhara.Step4.select n lower) :=
  Primrec.of_eq (selectData_primrec n lower) (selectData_eq n lower)

abbrev ClauseFields (n : ℕ) := List (Yasuhara.PositiveAtom n) × PositiveCoefficient × Term n ×
  Option (Term n) × Option (Term n) × Option Yasuhara.Step3.Constraint

def clauseEquiv (n : ℕ) : Yasuhara.Step4.Clause n ≃ ClauseFields n where
  toFun c := (c.guards, ⟨c.coefficient, c.positive⟩, c.residual, c.upper, c.lower, c.congruence)
  invFun p := ⟨p.1, p.2.1.val, p.2.1.property, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨g, ⟨k, hk⟩, r, u, l, c⟩; rfl

instance clausePrimcodable (n : ℕ) : Primcodable (Yasuhara.Step4.Clause n) :=
  Primcodable.ofEquiv (ClauseFields n) (clauseEquiv n)

theorem clause_fields_primrec (n : ℕ) : Primrec (clauseEquiv n) := Primrec.of_equiv

theorem clause_fromFields_primrec (n : ℕ) : Primrec (clauseEquiv n).symm := Primrec.of_equiv_symm

theorem input_guards_primrec (n : ℕ) : Primrec (@Yasuhara.Step3.Clause.guards n) :=
  Primrec.fst.comp (YasuharaStep3Computability.clause_fields_primrec n)

theorem input_bounds_primrec (n : ℕ) : Primrec (@Yasuhara.Step3.Clause.bounds n) :=
  Primrec.fst.comp (Primrec.snd.comp (YasuharaStep3Computability.clause_fields_primrec n))

theorem input_congruence_primrec (n : ℕ) : Primrec (@Yasuhara.Step3.Clause.congruence n) :=
  Primrec.snd.comp (Primrec.snd.comp (YasuharaStep3Computability.clause_fields_primrec n))

abbrev MakeFields (n : ℕ) := Yasuhara.Step3.Clause n × Yasuhara.Step4.Selection n × Yasuhara.Step4.Selection n

theorem makeClause_primrec (n : ℕ) :
    Primrec (fun p : MakeFields n => Yasuhara.Step4.makeClause p.1 p.2.1 p.2.2) := by
  have hb : Primrec (fun p : MakeFields n => p.1.bounds) := (input_bounds_primrec n).comp Primrec.fst
  have hg : Primrec (fun p : MakeFields n => p.1.guards ++ p.2.1.guards ++ p.2.2.guards) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp ((input_guards_primrec n).comp Primrec.fst)
        ((selection_guards_primrec n).comp (Primrec.fst.comp Primrec.snd)))
      ((selection_guards_primrec n).comp (Primrec.snd.comp Primrec.snd))
  have hk := (YasuharaStep3Computability.bounds_positive_primrec n).comp hb
  have hr := (YasuharaStep3Computability.bounds_residual_primrec n).comp hb
  have hu : Primrec (fun p : MakeFields n => p.2.1.target) :=
    (selection_target_primrec n).comp (Primrec.fst.comp Primrec.snd)
  have hl : Primrec (fun p : MakeFields n => p.2.2.target) :=
    (selection_target_primrec n).comp (Primrec.snd.comp Primrec.snd)
  have hc : Primrec (fun p : MakeFields n => p.1.congruence) :=
    (input_congruence_primrec n).comp Primrec.fst
  exact (clause_fromFields_primrec n).comp (hg.pair (hk.pair (hr.pair (hu.pair (hl.pair hc)))))

/-- A parameterized right fold implementing flatMap in its original order. -/
def flatMapFold {α β γ : Type} (f : α → β → List γ) (a : α) (xs : List β) : List γ :=
  xs.foldr (fun b tail => f a b ++ tail) []

theorem flatMapFold_eq {α β γ : Type} (f : α → β → List γ) (a : α) (xs : List β) :
    flatMapFold f a xs = xs.flatMap (f a) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simpa only [flatMapFold, List.foldr_cons, List.flatMap_cons] using congrArg (fun tail => f a b ++ tail) ih

theorem flatMap_primrec {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    (f : α → β → List γ) (hf : Primrec₂ f) :
    Primrec₂ (fun (a : α) (xs : List β) => xs.flatMap (f a)) := by
  have hs : Primrec₂ (fun (p : α × List β) (r : β × List γ) => f p.1 r.1 ++ r.2) :=
    Primrec.list_append.comp (hf.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have h : Primrec (fun p : α × List β => flatMapFold f p.1 p.2) :=
    Primrec.list_foldr Primrec.snd (Primrec.const ([] : List γ)) hs
  exact Primrec.of_eq h (fun (p : α × List β) => flatMapFold_eq f p.1 p.2)

theorem clause_primrec (n : ℕ) : Primrec (@Yasuhara.Step4.clause n) := by
  have hl : Primrec (fun p : Yasuhara.Step3.Clause n × Yasuhara.Step4.Selection n => Yasuhara.Step4.select true p.1.bounds.lowers) :=
    (select_primrec n true).comp ((YasuharaStep3Computability.bounds_lowers_primrec n).comp ((input_bounds_primrec n).comp Primrec.fst))
  have hm : Primrec₂ (fun (p : Yasuhara.Step3.Clause n × Yasuhara.Step4.Selection n) (l : Yasuhara.Step4.Selection n) =>
      Yasuhara.Step4.makeClause p.1 p.2 l) :=
    (makeClause_primrec n).comp ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have hrow : Primrec₂ (fun (c : Yasuhara.Step3.Clause n) (u : Yasuhara.Step4.Selection n) =>
      (Yasuhara.Step4.select true c.bounds.lowers).map (Yasuhara.Step4.makeClause c u)) := Primrec.list_map hl hm
  have hu : Primrec (fun c : Yasuhara.Step3.Clause n => Yasuhara.Step4.select false c.bounds.uppers) :=
    (select_primrec n false).comp ((YasuharaStep3Computability.bounds_uppers_primrec n).comp (input_bounds_primrec n))
  exact (flatMap_primrec _ hrow).comp Primrec.id hu

theorem step4_primrec (n : ℕ) : Primrec (@Yasuhara.Step4.step4 n) := by
  have hf : Primrec₂ (fun (_ : Yasuhara.Step3.DNF n) (c : Yasuhara.Step3.Clause n) => Yasuhara.Step4.clause c) :=
    (clause_primrec n).comp Primrec.snd
  exact (flatMap_primrec _ hf).comp Primrec.id Primrec.id

theorem step4_computable (n : ℕ) : Computable (@Yasuhara.Step4.step4 n) := (step4_primrec n).to_comp

theorem firstFour_primrec (n : ℕ) : Primrec (@Yasuhara.Step4.firstFour n) :=
  (step4_primrec n).comp (YasuharaStep3Computability.firstThree_primrec n)

theorem firstFour_computable (n : ℕ) : Computable (@Yasuhara.Step4.firstFour n) := (firstFour_primrec n).to_comp

theorem firstFour_semantics {n : ℕ} (q : QF (n + 1)) (x : ℕ) (ρ : Env n) :
    Yasuhara.Step4.dnfEval (Yasuhara.Step4.firstFour q) x ρ ↔ q.eval (push x ρ) := Yasuhara.Step4.firstFour_correct q x ρ

theorem firstFour_exists_semantics {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (∃ x, Yasuhara.Step4.dnfEval (Yasuhara.Step4.firstFour q) x ρ) ↔ ∃ x, q.eval (push x ρ) := Yasuhara.Step4.firstFour_exists_correct q ρ

def packDNF {n : ℕ} (d : Yasuhara.Step4.DNF n) : ℕ := Encodable.encode d

def unpackDNF (n code : ℕ) : Option (Yasuhara.Step4.DNF n) := Encodable.decode code

theorem unpack_packDNF {n : ℕ} (d : Yasuhara.Step4.DNF n) : unpackDNF n (packDNF d) = some d := Encodable.encodek d

theorem packDNF_injective (n : ℕ) : Function.Injective (@packDNF n) := by
  intro d e h
  have he := congrArg (unpackDNF n) h
  simpa only [unpack_packDNF, Option.some.injEq] using he

theorem packDNF_primrec (n : ℕ) : Primrec (@packDNF n) := Primrec.encode

theorem unpackDNF_primrec (n : ℕ) : Primrec (unpackDNF n) := Primrec.decode

def step4Number (n code : ℕ) : Option ℕ :=
  (YasuharaStep3Computability.unpackDNF n code).map (fun d => packDNF (Yasuhara.Step4.step4 d))

theorem step4Number_primrec (n : ℕ) : Primrec (step4Number n) :=
  Primrec.option_map (YasuharaStep3Computability.unpackDNF_primrec n) ((packDNF_primrec n).comp ((step4_primrec n).comp Primrec.snd))

theorem step4Number_encode {n : ℕ} (d : Yasuhara.Step3.DNF n) :
    step4Number n (YasuharaStep3Computability.packDNF d) = some (packDNF (Yasuhara.Step4.step4 d)) := by
  unfold step4Number
  rw [YasuharaStep3Computability.unpack_packDNF]
  rfl

theorem step4Number_decode {n : ℕ} (d : Yasuhara.Step3.DNF n) :
    (step4Number n (YasuharaStep3Computability.packDNF d)).bind (unpackDNF n) = some (Yasuhara.Step4.step4 d) := by
  rw [step4Number_encode]
  exact unpack_packDNF _

theorem step4Number_reject (n code : ℕ) (h : YasuharaStep3Computability.unpackDNF n code = none) :
    step4Number n code = none := by simp [step4Number, h]

theorem step4Number_sound (n code out : ℕ) (h : step4Number n code = some out) :
    ∃ d : Yasuhara.Step3.DNF n, YasuharaStep3Computability.unpackDNF n code = some d ∧
      out = packDNF (Yasuhara.Step4.step4 d) ∧ unpackDNF n out = some (Yasuhara.Step4.step4 d) := by
  cases hd : YasuharaStep3Computability.unpackDNF n code with
  | none => simp [step4Number, hd] at h
  | some d =>
    have he : packDNF (Yasuhara.Step4.step4 d) = out := by simpa [step4Number, hd] using h
    refine ⟨d, ?_, he.symm, ?_⟩
    · rfl
    · rw [← he, unpack_packDNF]

theorem step4Number_semantics (n code out : ℕ) (h : step4Number n code = some out) (x : ℕ) (ρ : Env n) :
    ∃ d : Yasuhara.Step3.DNF n, ∃ e : Yasuhara.Step4.DNF n, YasuharaStep3Computability.unpackDNF n code = some d ∧ unpackDNF n out = some e ∧
      (Yasuhara.Step4.dnfEval e x ρ ↔ Yasuhara.Step3.dnfEval d x ρ) := by
  obtain ⟨d, hd, _, he⟩ := step4Number_sound n code out h
  exact ⟨d, Yasuhara.Step4.step4 d, hd, he, Yasuhara.Step4.step4_correct d x ρ⟩

def firstFourNumber (n code : ℕ) : Option ℕ :=
  (Encodable.decode (α := QF (n + 1)) code).map (fun q => packDNF (Yasuhara.Step4.firstFour q))

theorem firstFourNumber_primrec (n : ℕ) : Primrec (firstFourNumber n) :=
  Primrec.option_map Primrec.decode ((packDNF_primrec n).comp ((firstFour_primrec n).comp Primrec.snd))

theorem firstFourNumber_computable (n : ℕ) : Computable (firstFourNumber n) := (firstFourNumber_primrec n).to_comp

theorem firstFourNumber_encode {n : ℕ} (q : QF (n + 1)) :
    firstFourNumber n (Encodable.encode q) = some (packDNF (Yasuhara.Step4.firstFour q)) := by
  exact congrArg (fun r : Option (QF (n + 1)) => r.map (fun p => packDNF (Yasuhara.Step4.firstFour p))) (Encodable.encodek q)

theorem firstFourNumber_decode {n : ℕ} (q : QF (n + 1)) :
    (firstFourNumber n (Encodable.encode q)).bind (unpackDNF n) = some (Yasuhara.Step4.firstFour q) := by
  rw [firstFourNumber_encode]
  exact unpack_packDNF _

theorem firstFourNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n + 1)) code = none) :
    firstFourNumber n code = none := by simp [firstFourNumber, h]

theorem firstFourNumber_pipeline (n code : ℕ) :
    (YasuharaStep3Computability.firstThreeNumber n code).bind (step4Number n) = firstFourNumber n code := by
  unfold YasuharaStep3Computability.firstThreeNumber firstFourNumber
  cases h : Encodable.decode (α := QF (n + 1)) code with
  | none => rfl
  | some q =>
    change step4Number n (YasuharaStep3Computability.packDNF (Yasuhara.Step3.firstThree q)) = some (packDNF (Yasuhara.Step4.firstFour q))
    exact step4Number_encode _

theorem firstFourNumber_sound (n code out : ℕ) (h : firstFourNumber n code = some out) :
    ∃ q : QF (n + 1), Encodable.decode code = some q ∧ out = packDNF (Yasuhara.Step4.firstFour q) ∧
      unpackDNF n out = some (Yasuhara.Step4.firstFour q) := by
  cases hd : Encodable.decode (α := QF (n + 1)) code with
  | none => simp [firstFourNumber, hd] at h
  | some q =>
    have he : packDNF (Yasuhara.Step4.firstFour q) = out := by simpa [firstFourNumber, hd] using h
    refine ⟨q, ?_, he.symm, ?_⟩
    · rfl
    · rw [← he, unpack_packDNF]

theorem firstFourNumber_semantics (n code out : ℕ) (h : firstFourNumber n code = some out) (x : ℕ) (ρ : Env n) :
    ∃ q : QF (n + 1), ∃ d : Yasuhara.Step4.DNF n, Encodable.decode code = some q ∧ unpackDNF n out = some d ∧
      (∀ c ∈ d, Yasuhara.Step3.optionalBounded c.congruence) ∧ (Yasuhara.Step4.dnfEval d x ρ ↔ q.eval (push x ρ)) := by
  obtain ⟨q, hq, _, hd⟩ := firstFourNumber_sound n code out h
  exact ⟨q, Yasuhara.Step4.firstFour q, hq, hd, Yasuhara.Step4.firstFour_bounded q, Yasuhara.Step4.firstFour_correct q x ρ⟩

theorem selectData_empty_regression (n : ℕ) (lower : Bool) :
    selectData n lower [] = [⟨[], none⟩] := rfl

theorem selectData_ties_regression (n : ℕ) (lower : Bool) (t : Term n) :
    selectData n lower [t, t] = [Yasuhara.Step4.candidate lower [t, t] t, Yasuhara.Step4.candidate lower [t, t] t] := by
  rw [selectData_eq]
  exact Yasuhara.Step4.tied_candidates_kept lower t

theorem upper_guard_orientation_regression {n : ℕ} (t s : Term n) :
    Yasuhara.Step4.comparison false t s = Yasuhara.PositiveAtom.lt t (Term.succ s) := rfl

theorem lower_guard_orientation_regression {n : ℕ} (t s : Term n) :
    Yasuhara.Step4.comparison true t s = Yasuhara.PositiveAtom.lt s (Term.succ t) := rfl

theorem empty_dnf_regression (n : ℕ) :
    (step4Number n (YasuharaStep3Computability.packDNF ([] : Yasuhara.Step3.DNF n))).bind (unpackDNF n) = some [] := by
  rw [step4Number_decode]
  rfl

theorem absent_bounds_regression (n : ℕ) :
    ((step4Number n (YasuharaStep3Computability.packDNF ([⟨[], Yasuhara.Step3.Bounds.empty, none⟩] : Yasuhara.Step3.DNF n))).bind
      (unpackDNF n)).map (fun d => d.map (fun c => (c.upper, c.lower, c.congruence))) = some [(none, none, none)] := by
  rw [step4Number_decode]
  rfl

theorem true_scope_zero_regression :
    (firstFourNumber 0 (Encodable.encode (QF.top : QF 1))).bind (unpackDNF 0) =
      some [⟨[], 1, by decide, Term.zero, none, none, none⟩] := by
  rw [firstFourNumber_decode]
  rfl

end YuTong.Presburger.ComputabilityFoundation.YasuharaStep4Computability
