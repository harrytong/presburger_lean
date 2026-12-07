module

public import YasuharaStep8Computability
public import YasuharaStep9

/-!
Primitive recursiveness of the unchanged Step 9 and full nine-stage pass,
at each fixed finite scope. Exact structural equality reuses the verified
Yasuhara Step 1 normalizer on positive expressions; no alternative eliminator.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaStep9Computability

/-- Step 1 performs no literal expansion on an already-positive atom. -/
theorem literal_positive {n : ℕ} (a : Yasuhara.PositiveAtom n) :
    Yasuhara.literal a.toAtom false = [[a]] := by
  cases a <;> rfl

/-- Exact list equality, including conjunction order and duplicate clauses. -/
theorem step9_eq_normalize {n : ℕ} (e : Yasuhara.Step8.Expr n) :
    Yasuhara.Step9.step9 e = Yasuhara.normalize e.toQF false := by
  induction e with
  | atom a => exact (literal_positive a).symm
  | top => rfl
  | bot => rfl
  | conj p q hp hq =>
    change Yasuhara.distribute (Yasuhara.Step9.step9 p) (Yasuhara.Step9.step9 q) =
      Yasuhara.distribute (Yasuhara.normalize p.toQF false) (Yasuhara.normalize q.toQF false)
    rw [hp, hq]
  | disj p q hp hq =>
    change Yasuhara.Step9.step9 p ++ Yasuhara.Step9.step9 q =
      Yasuhara.normalize p.toQF false ++ Yasuhara.normalize q.toQF false
    rw [hp, hq]

theorem step9_primrec (n : ℕ) : Primrec (@Yasuhara.Step9.step9 n) := by
  have h : Primrec (fun e : Yasuhara.Step8.Expr n => Yasuhara.normalize e.toQF false) :=
    (YasuharaNormalization.normalize_primrec n).comp (YasuharaStep8Computability.toQF_primrec n) (Primrec.const false)
  exact Primrec.of_eq h (fun e => (step9_eq_normalize e).symm)

theorem step9_computable (n : ℕ) : Computable (@Yasuhara.Step9.step9 n) := (step9_primrec n).to_comp

theorem clause_toQF {n : ℕ} (c : Yasuhara.Clause n) :
    (Yasuhara.Step8.Expr.ofClause c).toQF = Yasuhara.clauseQF c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    change QF.conj (QF.atom a.toAtom) (Yasuhara.Step8.Expr.ofClause c).toQF =
      QF.conj (QF.atom a.toAtom) (Yasuhara.clauseQF c)
    rw [ih]

theorem dnf_toQF {n : ℕ} (d : Yasuhara.DNF n) :
    (Yasuhara.Step8.Expr.ofDNF d).toQF = Yasuhara.dnfQF d := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    change QF.disj (Yasuhara.Step8.Expr.ofClause c).toQF (Yasuhara.Step8.Expr.ofDNF d).toQF =
      QF.disj (Yasuhara.clauseQF c) (Yasuhara.dnfQF d)
    rw [clause_toQF, ih]

theorem clause_toFormula {n : ℕ} (c : Yasuhara.Clause n) :
    (Yasuhara.Step8.Expr.ofClause c).toFormula = Yasuhara.Step5.guardsFormula c := by
  induction c with
  | nil => rfl
  | cons a c ih => exact congrArg (Formula.conj (.atom a.toAtom)) ih

theorem dnf_toFormula {n : ℕ} (d : Yasuhara.DNF n) :
    (Yasuhara.Step8.Expr.ofDNF d).toFormula = Yasuhara.Step9.render d := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    change Formula.disj (Yasuhara.Step8.Expr.ofClause c).toFormula (Yasuhara.Step8.Expr.ofDNF d).toFormula =
      Formula.disj (Yasuhara.Step5.guardsFormula c) (Yasuhara.Step9.render d)
    rw [clause_toFormula, ih]

theorem dnfQF_primrec (n : ℕ) : Primrec (@Yasuhara.dnfQF n) :=
  Primrec.of_eq ((YasuharaStep8Computability.toQF_primrec n).comp (YasuharaStep8Computability.ofDNF_primrec n)) dnf_toQF

theorem render_primrec (n : ℕ) : Primrec (@Yasuhara.Step9.render n) :=
  Primrec.of_eq ((YasuharaStep8Computability.toFormula_primrec n).comp (YasuharaStep8Computability.ofDNF_primrec n)) dnf_toFormula

theorem firstNine_primrec (n : ℕ) : Primrec (@Yasuhara.Step9.firstNine n) :=
  (step9_primrec n).comp (YasuharaStep8Computability.firstEight_primrec n)

theorem firstNine_computable (n : ℕ) : Computable (@Yasuhara.Step9.firstNine n) := (firstNine_primrec n).to_comp

theorem eliminateQF_primrec (n : ℕ) : Primrec (@Yasuhara.Step9.eliminateQF n) :=
  (dnfQF_primrec n).comp (firstNine_primrec n)

theorem eliminateQF_computable (n : ℕ) : Computable (@Yasuhara.Step9.eliminateQF n) := (eliminateQF_primrec n).to_comp

theorem firstNine_render_primrec (n : ℕ) : Primrec (fun q : QF (n+1) => Yasuhara.Step9.render (Yasuhara.Step9.firstNine q)) :=
  (render_primrec n).comp (firstNine_primrec n)

theorem nineStepEliminator_primrec (n : ℕ) : Primrec (fun q : QF (n+1) => Yasuhara.Step9.nineStepEliminator.eliminate q) := eliminateQF_primrec n

/-- Numeric positive-expression input and the existing positive-DNF output codec. -/
def step9Number (n code : ℕ) : Option ℕ :=
  (YasuharaStep8Computability.unpackExpr n code).map (fun e => YasuharaLiterals.packDNF (Yasuhara.Step9.step9 e))

theorem step9Number_primrec (n : ℕ) : Primrec (step9Number n) :=
  Primrec.option_map (YasuharaStep8Computability.unpackExpr_primrec n)
    ((YasuharaLiterals.packDNF_primrec n).comp ((step9_primrec n).comp Primrec.snd))

theorem step9Number_encode {n : ℕ} (e : Yasuhara.Step8.Expr n) :
    step9Number n (YasuharaStep8Computability.packExpr e) = some (YasuharaLiterals.packDNF (Yasuhara.Step9.step9 e)) := by
  unfold step9Number
  rw [YasuharaStep8Computability.unpack_packExpr]
  rfl

theorem step9Number_decode {n : ℕ} (e : Yasuhara.Step8.Expr n) :
    (step9Number n (YasuharaStep8Computability.packExpr e)).bind (YasuharaLiterals.unpackDNF n) = some (Yasuhara.Step9.step9 e) := by
  rw [step9Number_encode]
  exact YasuharaLiterals.unpack_packDNF _

theorem step9Number_reject (n code : ℕ) (h : YasuharaStep8Computability.unpackExpr n code = none) :
    step9Number n code = none := by simp [step9Number, h]

theorem step9Number_sound (n code out : ℕ) (h : step9Number n code = some out) :
    ∃ e : Yasuhara.Step8.Expr n, YasuharaStep8Computability.unpackExpr n code = some e ∧ out = YasuharaLiterals.packDNF (Yasuhara.Step9.step9 e) ∧
      YasuharaLiterals.unpackDNF n out = some (Yasuhara.Step9.step9 e) := by
  cases hd : YasuharaStep8Computability.unpackExpr n code with
  | none => simp [step9Number, hd] at h
  | some e =>
    have he : YasuharaLiterals.packDNF (Yasuhara.Step9.step9 e) = out := by simpa [step9Number, hd] using h
    refine ⟨e, ?_, he.symm, ?_⟩
    · simp
    · rw [← he, YasuharaLiterals.unpack_packDNF]

theorem step9Number_semantics (n code out : ℕ) (h : step9Number n code = some out) (ρ : Env n) :
    ∃ e : Yasuhara.Step8.Expr n, ∃ d : Yasuhara.DNF n, YasuharaStep8Computability.unpackExpr n code = some e ∧ YasuharaLiterals.unpackDNF n out = some d ∧
      (Yasuhara.dnfEval d ρ ↔ e.eval ρ) ∧ (Yasuhara.Step9.render d).quantifierCount = 0 := by
  obtain ⟨e, he, _, hd⟩ := step9Number_sound n code out h
  exact ⟨e, Yasuhara.Step9.step9 e, he, hd, Yasuhara.Step9.step9_correct e ρ, Yasuhara.Step9.render_quantifiers _⟩

def firstNineNumber (n code : ℕ) : Option ℕ :=
  (Encodable.decode (α := QF (n + 1)) code).map (fun q => YasuharaLiterals.packDNF (Yasuhara.Step9.firstNine q))

theorem firstNineNumber_primrec (n : ℕ) : Primrec (firstNineNumber n) :=
  Primrec.option_map Primrec.decode ((YasuharaLiterals.packDNF_primrec n).comp ((firstNine_primrec n).comp Primrec.snd))

theorem firstNineNumber_computable (n : ℕ) : Computable (firstNineNumber n) := (firstNineNumber_primrec n).to_comp

theorem firstNineNumber_encode {n : ℕ} (q : QF (n + 1)) :
    firstNineNumber n (Encodable.encode q) = some (YasuharaLiterals.packDNF (Yasuhara.Step9.firstNine q)) := by
  exact congrArg (fun r : Option (QF (n + 1)) => r.map (fun p => YasuharaLiterals.packDNF (Yasuhara.Step9.firstNine p))) (Encodable.encodek q)

theorem firstNineNumber_decode {n : ℕ} (q : QF (n + 1)) :
    (firstNineNumber n (Encodable.encode q)).bind (YasuharaLiterals.unpackDNF n) = some (Yasuhara.Step9.firstNine q) := by
  rw [firstNineNumber_encode]
  exact YasuharaLiterals.unpack_packDNF _

theorem firstNineNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n + 1)) code = none) :
    firstNineNumber n code = none := by simp [firstNineNumber, h]

theorem firstNineNumber_pipeline (n code : ℕ) :
    (YasuharaStep8Computability.firstEightNumber n code).bind (step9Number n) = firstNineNumber n code := by
  unfold YasuharaStep8Computability.firstEightNumber firstNineNumber
  cases h : Encodable.decode (α := QF (n + 1)) code with
  | none => rfl
  | some q =>
    change step9Number n (YasuharaStep8Computability.packExpr (Yasuhara.Step8.firstEight q)) = some (YasuharaLiterals.packDNF (Yasuhara.Step9.firstNine q))
    exact step9Number_encode _

theorem firstNineNumber_sound (n code out : ℕ) (h : firstNineNumber n code = some out) :
    ∃ q : QF (n + 1), Encodable.decode code = some q ∧ out = YasuharaLiterals.packDNF (Yasuhara.Step9.firstNine q) ∧
      YasuharaLiterals.unpackDNF n out = some (Yasuhara.Step9.firstNine q) := by
  cases hd : Encodable.decode (α := QF (n + 1)) code with
  | none => simp [firstNineNumber, hd] at h
  | some q =>
    have he : YasuharaLiterals.packDNF (Yasuhara.Step9.firstNine q) = out := by simpa [firstNineNumber, hd] using h
    refine ⟨q, ?_, he.symm, ?_⟩
    · simp
    · rw [← he, YasuharaLiterals.unpack_packDNF]

theorem firstNineNumber_semantics (n code out : ℕ) (h : firstNineNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n + 1), ∃ d : Yasuhara.DNF n, Encodable.decode code = some q ∧ YasuharaLiterals.unpackDNF n out = some d ∧
      (Yasuhara.dnfEval d ρ ↔ ∃ x, q.eval (push x ρ)) ∧ (Yasuhara.Step9.render d).quantifierCount = 0 := by
  obtain ⟨q, hq, _, hd⟩ := firstNineNumber_sound n code out h
  exact ⟨q, Yasuhara.Step9.firstNine q, hq, hd, Yasuhara.Step9.firstNine_correct q ρ, Yasuhara.Step9.firstNine_quantifiers q⟩

theorem firstNineNumber_positive (n code out : ℕ) (h : firstNineNumber n code = some out) :
    ∃ d : Yasuhara.DNF n, YasuharaLiterals.unpackDNF n out = some d ∧ Yasuhara.PositiveQF (Yasuhara.dnfQF d) := by
  obtain ⟨q, _, _, hd⟩ := firstNineNumber_sound n code out h
  exact ⟨Yasuhara.Step9.firstNine q, hd, Yasuhara.Step9.firstNine_positive q⟩

def eliminateNumber (n code : ℕ) : Option ℕ :=
  (Encodable.decode (α := QF (n + 1)) code).map (fun q => Encodable.encode (Yasuhara.Step9.eliminateQF q))

theorem eliminateNumber_primrec (n : ℕ) : Primrec (eliminateNumber n) :=
  Primrec.option_map Primrec.decode (Primrec.encode.comp ((eliminateQF_primrec n).comp Primrec.snd))

theorem eliminateNumber_encode {n : ℕ} (q : QF (n + 1)) :
    eliminateNumber n (Encodable.encode q) = some (Encodable.encode (Yasuhara.Step9.eliminateQF q)) := by
  exact congrArg (fun r : Option (QF (n + 1)) => r.map (fun p => Encodable.encode (Yasuhara.Step9.eliminateQF p))) (Encodable.encodek q)

theorem eliminateNumber_decode {n : ℕ} (q : QF (n + 1)) :
    (eliminateNumber n (Encodable.encode q)).bind (Encodable.decode (α := QF n)) = some (Yasuhara.Step9.eliminateQF q) := by
  rw [eliminateNumber_encode]
  exact Encodable.encodek _

theorem eliminateNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n+1)) code = none) :
    eliminateNumber n code = none := by simp [eliminateNumber, h]

theorem eliminateNumber_pipeline (n code : ℕ) :
    (firstNineNumber n code).bind (fun k => (YasuharaLiterals.unpackDNF n k).map (fun d => Encodable.encode (Yasuhara.dnfQF d))) =
      eliminateNumber n code := by
  unfold firstNineNumber eliminateNumber
  cases h : Encodable.decode (α := QF (n+1)) code with
  | none => rfl
  | some q =>
    change (YasuharaLiterals.unpackDNF n (YasuharaLiterals.packDNF (Yasuhara.Step9.firstNine q))).map
      (fun d => Encodable.encode (Yasuhara.dnfQF d)) = some (Encodable.encode (Yasuhara.Step9.eliminateQF q))
    rw [YasuharaLiterals.unpack_packDNF]
    rfl

theorem eliminateNumber_sound (n code out : ℕ) (h : eliminateNumber n code = some out) :
    ∃ q : QF (n+1), Encodable.decode code = some q ∧
      Encodable.decode (α := QF n) out = some (Yasuhara.Step9.eliminateQF q) := by
  cases hd : Encodable.decode (α := QF (n+1)) code with
  | none => simp [eliminateNumber, hd] at h
  | some q =>
    have he : Encodable.encode (Yasuhara.Step9.eliminateQF q) = out := by simpa [eliminateNumber, hd] using h
    refine ⟨q, ?_, ?_⟩
    · simp
    · rw [← he]
      exact Encodable.encodek _

theorem eliminateNumber_check_semantics (n code out : ℕ) (h : eliminateNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n+1), ∃ r : QF n, Encodable.decode code = some q ∧ Encodable.decode out = some r ∧
      (r.check ρ = true ↔ ∃ x, q.eval (push x ρ)) := by
  obtain ⟨q, hq, hr⟩ := eliminateNumber_sound n code out h
  exact ⟨q, Yasuhara.Step9.eliminateQF q, hq, hr, Yasuhara.Step9.eliminateQF_check_correct q ρ⟩

theorem dnf_retraction {n : ℕ} (d : Yasuhara.DNF n) :
    Yasuhara.Step9.step9 (Yasuhara.Step8.Expr.ofDNF d) = d := Yasuhara.Step9.step9_ofDNF d

theorem guard_prefix {n : ℕ} (b : Yasuhara.Step7.Branch n) :
    Yasuhara.Step9.step9 (Yasuhara.Step8.processBranch b) = (Yasuhara.Step9.step9 (Yasuhara.Step8.eliminateCore b.core)).map (fun c => b.guards ++ c) :=
  Yasuhara.Step9.branch_distribution b

theorem context_semantics {n m : ℕ} (c : Context n m) (q : QF (m+1)) :
    Formula.Equiv (Yasuhara.Step9.replace c q) (c.plug (.ex (Yasuhara.Step9.embedQF q))) := Yasuhara.Step9.replace_correct c q

theorem context_quantifiers {n m : ℕ} (c : Context n m) (q : QF (m+1)) :
    (Yasuhara.Step9.replace c q).quantifierCount + 1 = (c.plug (.ex (Yasuhara.Step9.embedQF q))).quantifierCount := Yasuhara.Step9.replace_quantifiers c q

theorem numeric_duplicate {n : ℕ} (a : Yasuhara.PositiveAtom n) :
    (step9Number n (YasuharaStep8Computability.packExpr (Yasuhara.Step8.Expr.disj (.atom a) (.atom a)))).bind (YasuharaLiterals.unpackDNF n) = some [[a], [a]] := by
  rw [step9Number_decode]
  rfl

theorem numeric_cartesian_order {n : ℕ} (a b c d : Yasuhara.PositiveAtom n) :
    (step9Number n (YasuharaStep8Computability.packExpr (Yasuhara.Step8.Expr.conj (.disj (.atom a) (.atom b)) (.disj (.atom c) (.atom d))))).bind (YasuharaLiterals.unpackDNF n) =
      some [[a,c], [a,d], [b,c], [b,d]] := by
  rw [step9Number_decode]
  rfl

theorem numeric_dnf_retraction {n : ℕ} (d : Yasuhara.DNF n) :
    step9Number n (YasuharaStep8Computability.packExpr (Yasuhara.Step8.Expr.ofDNF d)) = some (YasuharaLiterals.packDNF d) := by
  rw [step9Number_encode, Yasuhara.Step9.step9_ofDNF]

theorem numeric_bot (n : ℕ) :
    (step9Number n (YasuharaStep8Computability.packExpr (Yasuhara.Step8.Expr.bot : Yasuhara.Step8.Expr n))).bind (YasuharaLiterals.unpackDNF n) = some [] := by
  rw [step9Number_decode]
  rfl

theorem numeric_top (n : ℕ) :
    (step9Number n (YasuharaStep8Computability.packExpr (Yasuhara.Step8.Expr.top : Yasuhara.Step8.Expr n))).bind (YasuharaLiterals.unpackDNF n) = some [[]] := by
  rw [step9Number_decode]
  rfl

theorem true_scope_zero :
    (firstNineNumber 0 (Encodable.encode (QF.top : QF 1))).bind (YasuharaLiterals.unpackDNF 0) = some [[]] := by
  rw [firstNineNumber_decode]
  rfl

theorem false_scope_zero :
    (firstNineNumber 0 (Encodable.encode (QF.bot : QF 1))).bind (YasuharaLiterals.unpackDNF 0) = some [] := by
  rw [firstNineNumber_decode]
  rfl

end YuTong.Presburger.ComputabilityFoundation.YasuharaStep9Computability
