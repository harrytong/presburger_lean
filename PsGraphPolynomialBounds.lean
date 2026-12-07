module

public import PsGraphInputBounds

/-! Global bounds for structural comparison work. Each reached table consumes
the sizes of its two operands. Charging each operand once also accounts for a
derived root as it passes from a premise to its parent comparison. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial

def dimensions (i j : ℕ) : ℕ := i+j

abbrev Measure := {n : ℕ} → Original.Syntax n → ℕ

/-- Leaf measurements use the axiom instance supplied to expansion. At MP the
two annotation formulas each occur twice across the two checks and the result.
UG adds one binder cell. -/
def bodyMass (size : Measure) : {n : ℕ} → Certificate n → ℕ
  | n, .arithmetic a => size (PsCalculus.embedClosed (n := n) (arithmeticFormula a))
  | _, .logical a => size (schemeInput a)
  | _, .ug p => bodyMass size p + 1
  | _, .mp A B p q => bodyMass size p + bodyMass size q + 2*(size A + size B) + 1

def inputMass {n : ℕ} (size : Measure) (c : Certificate n) (A : Original.Syntax n) : ℕ :=
  bodyMass size c + size A

def tokens {n : ℕ} (A : Original.Syntax n) : ℕ := (Encoding.encodeFormula A).length

theorem carried_dimensions {n : ℕ} (c : Certificate n) :
    (estimate dimensions c).work + (estimate dimensions c).rootCells = bodyMass (@width) c := by
  induction c with
  | arithmetic a => simp [estimate, bodyMass]
  | logical a => simp [estimate, bodyMass]
  | ug p ih =>
    change (estimate dimensions p).work + ((estimate dimensions p).rootCells + 1) =
      bodyMass (@width) p + 1
    omega
  | mp A B p q hp hq =>
    change (estimate dimensions p).work +
      ((estimate dimensions p).rootCells + (width A + width B + 1)) +
      (estimate dimensions q).work + ((estimate dimensions q).rootCells + width A) + width B =
      bodyMass (@width) p + bodyMass (@width) q + 2*(width A + width B) + 1
    omega

theorem dimension_budget {n : ℕ} (c : Certificate n) (A : Original.Syntax n) :
    budget dimensions c A = inputMass (@width) c A := by
  have h := carried_dimensions c
  change (estimate dimensions c).work + ((estimate dimensions c).rootCells + width A) =
    bodyMass (@width) c + width A
  omega

theorem width_le_tokens {n : ℕ} (A : Original.Syntax n) : width A ≤ 5*tokens A := by
  rw [← graph_width]
  exact (graph_linear A).2

theorem body_token_bound {n : ℕ} (c : Certificate n) :
    bodyMass (@width) c ≤ 5*bodyMass (@tokens) c := by
  induction c with
  | arithmetic a => exact width_le_tokens _
  | logical a => exact width_le_tokens _
  | ug p ih =>
    change bodyMass (@width) p + 1 ≤ 5*(bodyMass (@tokens) p + 1)
    omega
  | mp A B p q hp hq =>
    have ha := width_le_tokens A
    have hb := width_le_tokens B
    change bodyMass (@width) p + bodyMass (@width) q + 2*(width A + width B) + 1 ≤
      5*(bodyMass (@tokens) p + bodyMass (@tokens) q + 2*(tokens A + tokens B) + 1)
    omega

theorem input_token_bound {n : ℕ} (c : Certificate n) (A : Original.Syntax n) :
    inputMass (@width) c A ≤ 5*inputMass (@tokens) c A := by
  have hb := body_token_bound c
  have ha := width_le_tokens A
  change bodyMass (@width) c + width A ≤ 5*(bodyMass (@tokens) c + tokens A)
  omega

def spent (es : Events) : ℕ := total (eventWeight dimensions) es

theorem pair_square (i j : ℕ) : 4*(i*j) ≤ (i+j)^2 := by
  have h : (4:ℤ)*((i:ℤ)*j) ≤ ((i:ℤ)+j)^2 := by
    nlinarith [sq_nonneg ((i:ℤ)-j)]
  exact_mod_cast h

theorem trace_entries (es : Events) : 4*total entries es ≤ (spent es)^2 := by
  induction es with
  | nil => simp [total, spent]
  | cons e es ih =>
    let x := eventWeight dimensions e
    have hp : 4*entries e ≤ x^2 := by
      rw [entries_exact]
      exact pair_square _ _
    change 4*(entries e + total entries es) ≤ (x + spent es)^2
    nlinarith only [hp, ih, Nat.zero_le (x * spent es)]

theorem one_key_bound (e : Event) :
    keys e ≤ 2 * entries e * eventWeight dimensions e + eventWeight dimensions e := by
  rw [entries_exact]
  simp only [eventWeight, dimensions]
  calc
    _ ≤ _ := keys_bound e
    _ = _ := by ring

theorem trace_keys (es : Events) :
    total keys es ≤ 2*total entries es*spent es + spent es := by
  induction es with
  | nil => simp [total, spent]
  | cons e es ih =>
    let x := eventWeight dimensions e
    change keys e + total keys es ≤ 2*(entries e + total entries es)*(x + spent es) + (x + spent es)
    have h : keys e ≤ 2*entries e*x + x := one_key_bound e
    nlinarith only [h, ih, Nat.zero_le (entries e * spent es), Nat.zero_le (total entries es * x)]

/-- Integer forms avoid truncating the sharp factor of one quarter. -/
theorem polynomial_bound (es : Events) (S : ℕ) (hs : spent es ≤ S) :
    4*total entries es ≤ S^2 ∧ 2*total keys es ≤ S^3 + 2*S := by
  have he : 4*total entries es ≤ S^2 := calc
    _ ≤ (spent es)^2 := trace_entries es
    _ ≤ _ := by simpa only [pow_two] using Nat.mul_le_mul hs hs
  refine ⟨he, ?_⟩
  calc
    2*total keys es ≤ 2*(2*total entries es*spent es + spent es) := Nat.mul_le_mul_left 2 (trace_keys es)
    _ = (4*total entries es)*spent es + 2*spent es := by ring
    _ ≤ S^2*S + 2*S := Nat.add_le_add (Nat.mul_le_mul he hs) (Nat.mul_le_mul_left 2 hs)
    _ = _ := by ring

theorem typed_mass {n : ℕ} (c : Certificate n) (A : Original.Syntax n) :
    spent (finish (walk c) (graph A)).2 ≤ inputMass (@width) c A ∧
    ((walk c).1.isSome = true → spent (finish (walk c) (graph A)).2 = inputMass (@width) c A) := by
  simpa only [spent, dimension_budget] using typed_budget dimensions c A

theorem typed_polynomial {n : ℕ} (c : Certificate n) (A : Original.Syntax n) :
    let es := (finish (walk c) (graph A)).2
    let S := inputMass (@width) c A
    4*total entries es ≤ S^2 ∧ 2*total keys es ≤ S^3 + 2*S :=
  polynomial_bound _ _ (typed_mass c A).1

theorem token_polynomial {n : ℕ} (c : Certificate n) (A : Original.Syntax n) :
    let es := (finish (walk c) (graph A)).2
    let T := inputMass (@tokens) c A
    4*total entries es ≤ (5*T)^2 ∧ 2*total keys es ≤ (5*T)^3 + 10*T := by
  dsimp only
  have h := polynomial_bound _ _ ((typed_mass c A).1.trans (input_token_bound c A))
  refine ⟨h.1, ?_⟩
  calc
    _ ≤ _ := h.2
    _ = _ := by ring

theorem packed_polynomial (n f k : ℕ) :
    let es := (observe n (prepare n f) k).2
    let S := packedBudget dimensions n f k
    4*total entries es ≤ S^2 ∧ 2*total keys es ≤ S^3 + 2*S :=
  polynomial_bound _ _ (packed_bound dimensions n f k)

theorem search_polynomial (n f b : ℕ) :
    let es := (scan n (prepare n f) (2^b) (SearchCosts.start b)).2
    let S := intervalBudget dimensions n f (2^b) 0
    4*total entries es ≤ S^2 ∧ 2*total keys es ≤ S^3 + 2*S := by
  have h := scan_bound dimensions n f (2^b) (SearchCosts.start b)
  rw [SearchCosts.start_value] at h
  exact polynomial_bound _ _ h

theorem k_input_mass (n k : ℕ) :
    inputMass (@width) (ComparisonCosts.witness n k) (ComparisonCosts.target n k) = 2*(6*k+5) := by
  let A := ComparisonCosts.target n k
  change width A + width A = _
  have hw : width A = 6*k+5 := (graph_width A).symm.trans (target_profile n k).1
  rw [hw]; ring

theorem k_attains (n k : ℕ) :
    let A := ComparisonCosts.target n k
    let c := ComparisonCosts.witness n k
    4*total entries (observe n (prepare n (Numeric.formulaCode A)) (Numeric.encode c)).2 =
      (inputMass (@width) c A)^2 := by
  dsimp only
  rw [k_entries, k_input_mass]
  ring

/-- The second field of a two-word certificate can itself carry an unbounded
logical witness. Fixing the external target exposes that distinction. -/
theorem fixed_target_profile (n k : ℕ) :
    let A := ComparisonCosts.base n
    let c := ComparisonCosts.witness n k
    let v := observe n (prepare n (Numeric.formulaCode A)) (Numeric.encode c)
    (Numeric.encodeList c).length = 2 ∧ v.1 = false ∧ total entries v.2 = 6*k+5 := by
  dsimp only
  refine ⟨rfl, ?_, ?_⟩
  · rw [observe_answer]
    change Numeric.verifyCode n _ _ = false
    rw [Numeric.verifyCode_on_encodings]
    rfl
  · have ht : (observe n (prepare n (Numeric.formulaCode (ComparisonCosts.base n)))
        (Numeric.encode (ComparisonCosts.witness n k))).2 =
        [(graph (ComparisonCosts.target n k), graph (ComparisonCosts.base n))] := by
      simp only [observe, prepare, Numeric.formulaDecode_code, Numeric.decode_encode, Option.map]; rfl
    rw [ht]
    have hb : (graph (ComparisonCosts.base n)).1.length = 1 := graph_width _
    simp only [total, entries_exact, (target_profile n k).1, hb, Nat.mul_one, Nat.add_zero]

theorem unbounded_at_two_words (n limit : ℕ) :
    ∃ c : Certificate n, (Numeric.encodeList c).length = 2 ∧
      limit < total entries (observe n (prepare n (Numeric.formulaCode (ComparisonCosts.base n)))
        (Numeric.encode c)).2 := by
  have hp := fixed_target_profile n limit
  refine ⟨ComparisonCosts.witness n limit, hp.1, ?_⟩
  rw [hp.2.2]
  omega

end YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial
