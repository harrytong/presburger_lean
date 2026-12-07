module

public import PsDeferredTarget

/-! Unit-weight expansion events across a certificate search. The five
charges count address bit reads, increment visits, reference-stack reads and
pushes, and stored child links. Terms are existing payloads. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.CheckerExpansion.GraphWork

def width (s : Site) : ℕ := HeapCosts.AddressBits.Readout.width s.formula

def mass (s : Site) : ℕ := cells s * width s

def work (s : Site) : ℕ := bitReads s + bitIncrements s + reads s + pushes s + links s

theorem compiled_reads {n : ℕ} (A : Original.Syntax n) : ∀ g,
    2*(ReferenceCosts.count (compile A g)).reads + 5 ≤ 5 * emitted (compile A g) := by
  induction A with
  | eq s t => intro g; change 2*0+5 ≤ 5*1; decide
  | neg a ih | all a ih | ex a ih =>
    intro g
    have h := ih g
    simp only [compile,underEx,ReferenceCosts.count,ReferenceCosts.operation,
      ReferenceCosts.appendCounts,emitted,opNodes]
    omega
  | @conj n a b ia ib | @disj n a b ia ib | @imp n a b ia ib | @iff n a b ia ib =>
    intro g
    have ha := ia g
    have hb := ib (n::g)
    simp only [compile,joinBlock,ReferenceCosts.count,ReferenceCosts.operation,
      ReferenceCosts.appendCounts,emitted,opNodes]
    omega

theorem nested_attains (n k : ℕ) (g : List ℕ) :
    2*(ReferenceCosts.count (compile (ComparisonCosts.nested n k) g)).reads + 5 =
      5*emitted (compile (ComparisonCosts.nested n k) g) := by
  rw [ReferenceCosts.nested_counts,(nested_profile n k g).1]
  dsimp only
  omega

theorem pushes_cover_cells {g j : List ℕ} (p : Program g j) :
    emitted p ≤ (ReferenceCosts.count p).pushes := by
  induction p with
  | one op => cases op <;> simp only [emitted,opNodes,ReferenceCosts.count,ReferenceCosts.operation] <;> decide
  | seq a b ia ib =>
    simp only [emitted,ReferenceCosts.count,ReferenceCosts.appendCounts]
    omega

theorem ones_le_value (t : SearchCosts.Tape) : SearchCosts.ones t ≤ SearchCosts.value t := by
  induction t with
  | nil => exact le_rfl
  | cons b t ih => cases b <;> simp only [SearchCosts.ones,SearchCosts.value] <;> omega

theorem increment_bounds (s : Site) : cells s ≤ bitIncrements s ∧ bitIncrements s ≤ 2*cells s := by
  have hv := (HeapCosts.AddressBits.fresh_exact s.formula).2.1
  have hi := (HeapCosts.AddressBits.fresh_exact s.formula).2.2
  have ho := ones_le_value (HeapCosts.AddressBits.fresh s.formula).bits
  rw [(graph_spec s.formula).2] at hv hi
  change SearchCosts.value _ = cells s at hv
  change bitIncrements s + _ = 2*cells s at hi
  exact ⟨by omega, by omega⟩

theorem width_range (s : Site) : cells s < 2^width s ∧ 2^width s ≤ 2*cells s := by
  simpa only [width,cells,charge,(graph_spec s.formula).2] using
    HeapCosts.AddressBits.Readout.fresh_width s.formula

/-- Both bounds have the same cell-count times address-width leading term. -/
theorem site_bounds (s : Site) :
    mass s + 1 ≤ work s ∧ work s + 4 ≤ mass s + 8*cells s := by
  have hr := HeapCosts.AddressBits.Readout.fresh_reads s.formula
  rw [(graph_spec s.formula).2] at hr
  change bitReads s + 2^width s = mass s + 1 at hr
  obtain ⟨wl,wu⟩ := width_range s
  obtain ⟨il,iu⟩ := increment_bounds s
  have pr : cells s ≤ pushes s := pushes_cover_cells (compile s.formula [])
  have sr : 2*reads s+5 ≤ 5*cells s := compiled_reads s.formula []
  have sp : pushes s = reads s+1 := ReferenceCosts.fresh_balance s.formula
  have lk : links s ≤ 2*cells s := (ReferenceCosts.program_bounds (compile s.formula [])).2
  unfold work
  exact ⟨by omega, by omega⟩

theorem trace_bounds (xs : List Site) :
    total mass xs + xs.length ≤ total work xs ∧
    total work xs + 4*xs.length ≤ total mass xs + 8*total cells xs := by
  induction xs with
  | nil => simp [total]
  | cons s ss ih =>
    obtain ⟨sl,su⟩ := site_bounds s
    obtain ⟨tl,tu⟩ := ih
    simp only [total,List.length_cons]
    exact ⟨by omega, by omega⟩

theorem two_pow_mono {a b : ℕ} (h : a ≤ b) : (2:ℕ)^a ≤ 2^b := by
  have hm : Monotone (fun k : ℕ => (2:ℕ)^k) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [pow_succ]
    omega
  exact hm h

theorem width_cap (s : Site) (b : ℕ) (h : cells s < 2^b) : width s ≤ b := by
  by_contra hn
  have hp := two_pow_mono (show b+1 ≤ width s by omega)
  rw [pow_succ] at hp
  have hw := (width_range s).2
  omega

theorem token_envelope (xs : List Site) (j : ℕ) (h : ∀ s ∈ xs, tokens s ≤ 2^j) :
    total work xs ≤ (5 * total tokens xs) * (j+11) := by
  induction xs with
  | nil => simp [total]
  | cons s ss ih =>
    have hs := h s (List.mem_cons_self)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hc : cells s ≤ 5*tokens s := (token_bounds s.formula []).1
    have hp : 0 < (2:ℕ)^j := by positivity
    have hw := width_cap s (j+3) (by rw [pow_add]; change cells s < 2^j * 8; omega)
    have bound := (site_bounds s).2
    unfold mass at bound
    have hm := Nat.mul_le_mul_left (cells s) hw
    have hsite : work s ≤ cells s * (j+11) := by
      simp only [Nat.mul_add] at hm ⊢
      omega
    have hprod := Nat.mul_le_mul_right (j+11) hc
    change work s + total work ss ≤ (5*(tokens s + total tokens ss))*(j+11)
    calc
      _ ≤ (5*tokens s)*(j+11) + (5*total tokens ss)*(j+11) := Nat.add_le_add (hsite.trans hprod) ht
      _ = _ := by ring

/-- Adds checker traversals, comparison visits, query calls and candidate
increment visits to the five expansion charges for deferred search. -/
theorem search_envelope (n f b j : ℕ) {c v p : ℕ} {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept (n,f)) (SearchCosts.start b) out c v p)
    (h : ∀ s ∈ (SearchExpansion.Deferred.search n f b).2, tokens s ≤ 2^j) :
    let xs := (SearchExpansion.Deferred.search n f b).2
    (VerifierCosts.totals (n,f) c).parser + (VerifierCosts.totals (n,f) c).checker +
      ComparisonCosts.sumComparisons (n,f) c + c + v + total work xs ≤
      ComparisonCosts.combinedBound b (ComparisonCosts.tokenCount f) + 3*2^b +
      (5*total tokens xs)*(j+11) := by
  dsimp only
  have hv := SearchCosts.start_cost tr
  have hc : (VerifierCosts.totals (n,f) c).parser + (VerifierCosts.totals (n,f) c).checker +
      ComparisonCosts.sumComparisons (n,f) c ≤
      ComparisonCosts.combinedBound b (ComparisonCosts.tokenCount f) :=
    ComparisonCosts.combined_search (n,f) tr
  have hx := token_envelope _ j h
  obtain ⟨hcalls,hvisits,_⟩ := hv
  have hregister : c + v ≤ 3*2^b := by omega
  simpa only [Nat.add_assoc] using Nat.add_le_add (Nat.add_le_add hc hregister) hx

/-- Token mass for all candidate codes below the supplied bit budget. This
finite sum is an input-defined majorant even when the search stops early. -/
def fullTokens (n f b : ℕ) : ℕ :=
  total tokens (SearchExpansion.sitesIn (observe n f) 0 (2^b))

theorem interval_mono (probe : SearchExpansion.Probe) (w : Site → ℕ) (cap : ℕ) :
    ∀ len k, len ≤ cap →
      total w (SearchExpansion.sitesIn probe k len) ≤ total w (SearchExpansion.sitesIn probe k cap) := by
  induction cap with
  | zero =>
    intro len k h
    cases len with
    | zero => exact le_rfl
    | succ len => omega
  | succ cap ih =>
    intro len k h
    cases len with
    | zero => exact Nat.zero_le _
    | succ len =>
      simp only [SearchExpansion.sitesIn,total_append]
      exact Nat.add_le_add_left (ih len (k+1) (by omega)) _

theorem search_token_limit (n f b : ℕ) :
    total tokens (SearchExpansion.Deferred.search n f b).2 ≤ fullTokens n f b := by
  obtain ⟨out,c,v,p,tr⟩ := SearchCosts.trace_exists (ProofSearch.accept (n,f)) (SearchCosts.start b)
  have hd := (SearchExpansion.Deferred.dominates n f b tokens).1
  rw [SearchExpansion.separate_exact tr] at hd
  exact hd.trans (interval_mono (observe n f) tokens (2^b) c 0 (SearchCosts.start_cost tr).1)

theorem token_member (xs : List Site) (s : Site) (h : s ∈ xs) : tokens s ≤ total tokens xs := by
  induction xs with
  | nil => cases h
  | cons t ts ih =>
    rcases List.mem_cons.mp h with he | hm
    · subst t; simp only [total]; omega
    · have hh := ih hm
      simp only [total]
      omega

theorem exponent_exists (t : ℕ) : ∃ j : ℕ, t ≤ 2^j := by
  refine ⟨t, ?_⟩
  induction t with
  | zero => decide
  | succ t ih =>
    have hp : 0 < (2:ℕ)^t := by positivity
    rw [pow_succ]
    omega

def exponent (t : ℕ) : ℕ := Nat.find (exponent_exists t)

theorem exponent_spec (t : ℕ) : t ≤ 2^exponent t := Nat.find_spec (exponent_exists t)

theorem exponent_le (t j : ℕ) (h : t ≤ 2^j) : exponent t ≤ j :=
  Nat.find_min' (exponent_exists t) h

theorem input_envelope (n f b : ℕ) {c v p : ℕ} {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept (n,f)) (SearchCosts.start b) out c v p) :
    let T := fullTokens n f b
    (VerifierCosts.totals (n,f) c).parser + (VerifierCosts.totals (n,f) c).checker +
      ComparisonCosts.sumComparisons (n,f) c + c + v +
      total work (SearchExpansion.Deferred.search n f b).2 ≤
      ComparisonCosts.combinedBound b (ComparisonCosts.tokenCount f) + 3*2^b +
      (5*T)*(exponent T+11) := by
  dsimp only
  have ht := search_token_limit n f b
  have hm := search_envelope n f b (exponent (fullTokens n f b)) tr
    (fun s hs => ((token_member _ s hs).trans ht).trans (exponent_spec _))
  exact hm.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 ht)) _)

/-- Once k = 2^j with j at least two, 6k+5 cells use exactly j+3 bits. -/
theorem k_width (n j : ℕ) (hj : 2 ≤ j) :
    width (site (ComparisonCosts.target n (2^j))) = j+3 := by
  let s := site (ComparisonCosts.target n (2^j))
  have hc : cells s = 6*2^j+5 :=
    ((graph_spec _).2.symm).trans (target_profile n (2^j)).1
  have hp := two_pow_mono hj
  change 4 ≤ (2:ℕ)^j at hp
  have hu := width_cap s (j+3) (by rw [pow_add,hc]; change 6*2^j+5 < 2^j*8; omega)
  have hl : j+3 ≤ width s := by
    by_contra hn
    have hh := two_pow_mono (show width s ≤ j+2 by omega)
    rw [pow_add] at hh
    change 2^width s ≤ 2^j*4 at hh
    have hlt := (width_range s).1
    omega
  exact Nat.le_antisymm hu hl

theorem k_work (n j : ℕ) (hj : 2 ≤ j) :
    let k := (2:ℕ)^j
    let s := site (ComparisonCosts.target n k)
    (6*k+5)*(j+3)+1 ≤ work s ∧ work s + 4 ≤ (6*k+5)*(j+11) := by
  dsimp only
  let s := site (ComparisonCosts.target n (2^j))
  have hc : cells s = 6*2^j+5 :=
    ((graph_spec _).2.symm).trans (target_profile n (2^j)).1
  have hw : width s = j+3 := k_width n j hj
  obtain ⟨hl,hu⟩ := site_bounds s
  unfold mass at hl hu
  rw [hc,hw] at hl hu
  refine ⟨hl, ?_⟩
  calc
    work s + 4 ≤ (6*2^j+5)*(j+3) + 8*(6*2^j+5) := hu
    _ = (6*2^j+5)*(j+11) := by ring

end YuTong.Presburger.PsCertificates.ExpansionCosts.CheckerExpansion.GraphWork
