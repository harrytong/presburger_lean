module

public import PsReferenceCosts

/-! Ordered expansion calls of the previously metered Ps checker. Each call
starts a fresh graph. The list retains the scope at an arithmetic or logical
leaf beneath generalization. Charges apply to this structural model. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.CheckerExpansion

structure Site where
  scope : ℕ
  formula : Original.Syntax scope

def site {n : ℕ} (A : Original.Syntax n) : Site := ⟨n,A⟩

def traced : {n : ℕ} → Certificate n → Option (Original.Syntax n) × List Site
  | n, .arithmetic w =>
    if arithmeticValid w then
      let A := PsCalculus.embedClosed (n := n) (arithmeticFormula w)
      (some (PsCalculus.expand A), [site A])
    else (none, [])
  | _, .logical w =>
    let A := schemeInput w
    (some (PsCalculus.expand A), [site A])
  | _, .ug p =>
    let v := traced p
    (v.1.map Original.Syntax.all, v.2)
  | _, .mp A B p q =>
    let u := traced p
    if resultMatches u.1 (.imp A B) then
      let v := traced q
      (if resultMatches v.1 A then some B else none, u.2 ++ v.2)
    else (none, u.2)

def total (f : Site → ℕ) : List Site → ℕ
  | [] => 0
  | s :: ss => f s + total f ss

theorem total_append (f : Site → ℕ) (xs ys : List Site) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons s ss ih => simp only [List.cons_append,total,ih,Nat.add_assoc]

def tree (s : Site) : ℕ := (charge s.formula).tree
def cells (s : Site) : ℕ := (charge s.formula).cells
def reads (s : Site) : ℕ := (ReferenceCosts.profile s.formula).reads
def pushes (s : Site) : ℕ := (ReferenceCosts.profile s.formula).pushes
def links (s : Site) : ℕ := (ReferenceCosts.profile s.formula).links
def tokens (s : Site) : ℕ := (Encoding.encodeFormula s.formula).length
def bitReads (s : Site) : ℕ := HeapCosts.AddressBits.Readout.reads s.formula
def bitIncrements (s : Site) : ℕ := (HeapCosts.AddressBits.fresh s.formula).visits

theorem site_tree {n : ℕ} (A : Original.Syntax n) : tree (site A) = (charge A).tree := rfl

theorem site_cells {n : ℕ} (A : Original.Syntax n) : cells (site A) = (charge A).cells := rfl

theorem traced_answer {n : ℕ} (c : Certificate n) : (traced c).1 = check c := by
  induction c with
  | arithmetic w => cases h : arithmeticValid w <;> simp [traced,check,h]
  | logical w => simp only [traced,check,scheme_correct]
  | ug p ih => simp only [traced,check,ih]
  | mp A B p q ia ib =>
    cases h : resultMatches (check p) (.imp A B) <;> simp [traced,check,ia,ib,h]

theorem traced_cost {n : ℕ} (c : Certificate n) :
    total tree (traced c).2 = (leafCost c).tree ∧
    total cells (traced c).2 = (leafCost c).cells := by
  induction c with
  | arithmetic w =>
    cases h : arithmeticValid w <;>
      simp [traced,leafCost,h,total,tree,cells,site,emptyCost]
  | logical w => simp [traced,leafCost,total,tree,cells,site]
  | ug p ih => exact ih
  | mp A B p q ia ib =>
    cases h : resultMatches (check p) (.imp A B) <;>
      simp [traced,traced_answer,leafCost,h,total_append,ia.1,ia.2,ib.1,ib.2,plus]

def observe (n f k : ℕ) : Bool × List Site :=
  match Numeric.formulaDecode n f with
  | none => (false, [])
  | some A =>
    match Numeric.decode n k with
    | none => (false, [])
    | some c =>
      let v := traced c
      (resultMatches v.1 (PsCalculus.expand A), v.2 ++ [site A])

theorem observed_answer (n f k : ℕ) : (observe n f k).1 = ProofSearch.accept (n,f) k := by
  rw [← audited_answer]
  cases hf : Numeric.formulaDecode n f with
  | none => simp only [observe,audited,hf]
  | some A =>
    cases hd : Numeric.decode n k <;>
      simp only [observe,audited,hf,hd,traced_answer,checked_correct]

theorem observed_cost (n f k : ℕ) :
    total tree (observe n f k).2 = (audited n f k).2.tree ∧
    total cells (observe n f k).2 = (audited n f k).2.cells := by
  cases hf : Numeric.formulaDecode n f with
  | none => simp [observe,audited,hf,total,emptyCost]
  | some A =>
    cases hd : Numeric.decode n k with
    | none => simp [observe,audited,hf,hd,total,emptyCost]
    | some c =>
      simp [observe,audited,hf,hd,checked_correct,total_append,total,
        (traced_cost c).1,(traced_cost c).2,plus,site_tree,site_cells]

theorem encoded_trace {n : ℕ} (A : Original.Syntax n) (c : Certificate n) :
    (observe n (Numeric.formulaCode A) (Numeric.encode c)).2 = (traced c).2 ++ [site A] := by
  simp only [observe,Numeric.formulaDecode_code,Numeric.decode_encode]

theorem stack_accounting (xs : List Site) :
    total pushes xs = total reads xs + xs.length := by
  induction xs with
  | nil => rfl
  | cons s ss ih =>
    have h : pushes s = reads s + 1 := ReferenceCosts.fresh_balance s.formula
    simp only [total,List.length_cons]
    omega

theorem aggregate_limits (xs : List Site) :
    total reads xs ≤ 24 * total tokens xs ∧ total links xs ≤ 2 * total cells xs ∧
    total bitIncrements xs ≤ 10 * total tokens xs := by
  induction xs with
  | nil => simp [total]
  | cons s ss ih =>
    have hr : reads s ≤ 24*tokens s := (ReferenceCosts.token_limits s.formula).1
    have hl : links s ≤ 2*cells s := (ReferenceCosts.program_bounds (compile s.formula [])).2
    have hb : bitIncrements s ≤ 10*tokens s := HeapCosts.AddressBits.token_visit_bound s.formula
    obtain ⟨ir, il, ib⟩ := ih
    simp only [total]
    exact ⟨by omega, by omega, by omega⟩

/-- Sum the exact readout and carry identities independently at each call.
Scope changes and differently sized registers need no common width. -/
theorem address_accounting (xs : List Site) :
    total bitReads xs + total bitIncrements xs +
      total (fun s => 2^(HeapCosts.AddressBits.Readout.width s.formula)) xs +
      total (fun s => SearchCosts.ones (HeapCosts.AddressBits.fresh s.formula).bits) xs =
    total (fun s => cells s * HeapCosts.AddressBits.Readout.width s.formula) xs +
      2 * total cells xs + xs.length := by
  induction xs with
  | nil => rfl
  | cons s ss ih =>
    have h := HeapCosts.AddressBits.Readout.fresh_reads_and_writes s.formula
    rw [(graph_spec s.formula).2] at h
    change bitReads s + bitIncrements s + 2^(HeapCosts.AddressBits.Readout.width s.formula) +
      SearchCosts.ones (HeapCosts.AddressBits.fresh s.formula).bits =
      cells s * HeapCosts.AddressBits.Readout.width s.formula + 2*cells s + 1 at h
    simp only [total,List.length_cons]
    omega

/-- Every accepted code pays for the target once in the observed model,
irrespective of its internal derivation. The weight can be any Nat charge. -/
theorem accepted_target_floor {n : ℕ} (A : Original.Syntax n) (k : ℕ) (w : Site → ℕ)
    (h : ProofSearch.accept (n, Numeric.formulaCode A) k = true) :
    w (site A) ≤ total w (observe n (Numeric.formulaCode A) k).2 := by
  rw [← observed_answer] at h
  cases hd : Numeric.decode n k with
  | none => simp [observe,Numeric.formulaDecode_code,hd] at h
  | some c =>
    simp only [observe,Numeric.formulaDecode_code,hd,total_append,total,Nat.add_zero]
    omega

theorem witness_trace (n k : ℕ) :
    let A := ComparisonCosts.target n k
    (observe n (Numeric.formulaCode A) (Numeric.encode (ComparisonCosts.witness n k))).2 =
      [site A, site A] := by
  exact encoded_trace (ComparisonCosts.target n k) (ComparisonCosts.witness n k)

theorem witness_references (n k : ℕ) :
    let xs := (observe n (Numeric.formulaCode (ComparisonCosts.target n k))
      (Numeric.encode (ComparisonCosts.witness n k))).2
    total reads xs = 30*k+8 ∧ total pushes xs = 30*k+10 ∧ total links xs = 16*k+8 := by
  dsimp only
  rw [witness_trace]
  simp only [total,reads,pushes,links,site,ReferenceCosts.target_counts]
  exact ⟨by omega, by omega, by omega⟩

/-- Sum of five unit-weight charges across both fresh builds. The power
and population terms retain the exact boundary and ripple corrections. -/
theorem witness_combined (n k : ℕ) :
    let A := ComparisonCosts.target n k
    let xs := (observe n (Numeric.formulaCode A) (Numeric.encode (ComparisonCosts.witness n k))).2
    let width := HeapCosts.AddressBits.Readout.width A
    let ones := SearchCosts.ones (HeapCosts.AddressBits.fresh A).bits
    total bitReads xs + total bitIncrements xs + total reads xs + total pushes xs +
      total links xs + 2*(2^width) + 2*ones = 2*((6*k+5)*width) + 100*k+48 := by
  dsimp only
  rw [witness_trace]
  have h := ReferenceCosts.target_combined n k
  dsimp only at h
  rw [ReferenceCosts.fresh_links] at h
  simp only [total,bitReads,bitIncrements,reads,pushes,links,site,Nat.add_zero]
  omega

end YuTong.Presburger.PsCertificates.ExpansionCosts.CheckerExpansion
