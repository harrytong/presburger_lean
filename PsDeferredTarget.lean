module

public import PsSearchExpansion

/-! Delay the first target expansion until a certificate code decodes. After
that point the existing shared probe carries the expanded syntax. The first
decoded certificate is passed directly to the checker. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.CheckerExpansion.SearchExpansion.Deferred

abbrev Answer := Option ℕ × List Site

def record {n : ℕ} (A : Original.Syntax n) (v : Answer) : Answer :=
  (v.1, site A :: v.2)

/-- Finish the first decoded probe, then continue at the following register
if the comparison failed and the register can advance. -/
def resumeWith {n : ℕ} (expanded : Original.Syntax n) (c : Certificate n)
    (fuel : ℕ) (t : SearchCosts.Tape) : Answer :=
  let v := traced c
  if resultMatches v.1 expanded = true then (some (SearchCosts.value t), v.2)
  else if SearchCosts.full t = true then (none, v.2)
  else
    let u := scan (reusedProbe expanded) fuel (SearchCosts.bump t)
    (u.1, v.2 ++ u.2)

theorem resume_eq {n : ℕ} (E : Original.Syntax n) (fuel : ℕ) (t : SearchCosts.Tape)
    {c : Certificate n} (hd : Numeric.decode n (SearchCosts.value t) = some c) :
    resumeWith E c fuel t = scan (reusedProbe E) (fuel+1) t := by
  simp only [scan,reusedProbe,hd,resumeWith]

def cold {n : ℕ} (A : Original.Syntax n) : ℕ → SearchCosts.Tape → Answer
  | 0, _ => (none, [])
  | fuel+1, t =>
    match Numeric.decode n (SearchCosts.value t) with
    | none => if SearchCosts.full t = true then (none, []) else cold A fuel (SearchCosts.bump t)
    | some c =>
      let expanded := PsCalculus.expand A
      record A (resumeWith expanded c fuel t)

theorem first_decode {n : ℕ} (A : Original.Syntax n) (fuel : ℕ) (t : SearchCosts.Tape)
    {c : Certificate n} (hd : Numeric.decode n (SearchCosts.value t) = some c) :
    cold A (fuel+1) t = record A (scan (reusedProbe (PsCalculus.expand A)) (fuel+1) t) := by
  simp only [cold,hd,resume_eq _ fuel t hd]

def mark {n : ℕ} (A : Original.Syntax n) (d : ℕ) (v : Answer) : Answer :=
  if d = 0 then v else record A v

theorem mark_first {n : ℕ} (A : Original.Syntax n) (d : ℕ) (v : Answer) :
    (mark A d v).1 = v.1 := by
  by_cases hd : d = 0 <;> simp [mark,hd,record]

theorem cold_exact {n f : ℕ} {A : Original.Syntax n}
    (hf : Numeric.formulaDecode n f = some A) {t : SearchCosts.Tape}
    {out : Option SearchCosts.Tape} {c v p : ℕ}
    (tr : SearchCosts.Trace (ProofSearch.accept (n,f)) t out c v p) :
    ∀ fuel, c ≤ fuel → cold A fuel t =
      mark A (decodedIn n (SearchCosts.value t) c)
        (out.map SearchCosts.value, sitesIn (reusedProbe (PsCalculus.expand A)) (SearchCosts.value t) c) := by
  induction tr with
  | hit t ok =>
    intro fuel h
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases hd : Numeric.decode n (SearchCosts.value t) with
      | none =>
        have bad := reused_answer hf (SearchCosts.value t)
        simp [reusedProbe,hd,ok] at bad
      | some cert =>
        rw [first_decode A fuel t hd,
          scan_exact (reused_answer hf) (SearchCosts.Trace.hit t ok) (fuel+1) h]
        simp [decodedIn,decoded,hd,mark]
  | exhaust t no last =>
    intro fuel h
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases hd : Numeric.decode n (SearchCosts.value t) with
      | none =>
        simp [cold,hd,last,decodedIn,decoded,mark,sitesIn,reusedProbe]
      | some cert =>
        rw [first_decode A fuel t hd,
          scan_exact (reused_answer hf) (SearchCosts.Trace.exhaust t no last) (fuel+1) h]
        simp [decodedIn,decoded,hd,mark]
  | @step t out calls visits peak no more tail ih =>
    intro fuel h
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases hd : Numeric.decode n (SearchCosts.value t) with
      | none =>
        simp only [cold,hd,more,Bool.false_eq_true,ite_false,ih fuel (by omega),
          sitesIn,decodedIn,decoded,reusedProbe,List.nil_append,Nat.zero_add,SearchCosts.bump_value t more]
      | some cert =>
        rw [first_decode A fuel t hd,
          scan_exact (reused_answer hf) (SearchCosts.Trace.step t no more tail) (fuel+1) h]
        have pos : 1 + decodedIn n (SearchCosts.value t+1) calls ≠ 0 := by omega
        simp only [decodedIn,decoded,hd,mark,pos,ite_false]

def search (n f b : ℕ) : Answer :=
  match Numeric.formulaDecode n f with
  | none => (none, [])
  | some A => cold A (2^b) (SearchCosts.start b)

theorem search_exact {n f b c v p : ℕ} {A : Original.Syntax n}
    (hf : Numeric.formulaDecode n f = some A) {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept (n,f)) (SearchCosts.start b) out c v p) :
    search n f b = mark A (decodedIn n 0 c)
      (out.map SearchCosts.value, sitesIn (reusedProbe (PsCalculus.expand A)) 0 c) := by
  simpa only [search,hf,SearchCosts.start_value] using
    cold_exact hf tr (2^b) (SearchCosts.start_cost tr).1

theorem answer_eq (n f b : ℕ) : (search n f b).1 = (shared n f b).1 := by
  cases hf : Numeric.formulaDecode n f with
  | none => simp only [search,shared,hf]
  | some A =>
    obtain ⟨out,c,v,p,tr⟩ := SearchCosts.trace_exists (ProofSearch.accept (n,f)) (SearchCosts.start b)
    rw [search_exact hf tr,shared_exact hf tr,mark_first]

theorem least_code (n f b k : ℕ) :
    (search n f b).1 = some k ↔ k < 2^b ∧ k ∈ ProofSearch.search (n,f) := by
  rw [answer_eq]
  exact least_agreement n f b k

theorem budget_valid {n : ℕ} (A : Original.Syntax n) (L : ℕ)
    (hl : (Encoding.encodeFormula A).length ≤ L) :
    (∃ k, (search n (Numeric.formulaCode A) (Bounds.bits (n,L))).1 = some k) ↔
      ∀ ρ : Env n, Original.eval A ρ := by
  simpa only [least_code,SearchCosts.simulator_agreement] using SearchCosts.budget_decides A L hl

theorem positive_trace {n f b c v p : ℕ} {A : Original.Syntax n}
    (hf : Numeric.formulaDecode n f = some A) {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept (n,f)) (SearchCosts.start b) out c v p)
    (hd : 0 < decodedIn n 0 c) : search n f b = shared n f b := by
  rw [search_exact hf tr,shared_exact hf tr]
  simp [mark,ne_of_gt hd,record]

theorem empty_leaf_trace {n : ℕ} (E : Original.Syntax n) (len : ℕ) :
    ∀ k, decodedIn n k len = 0 → sitesIn (reusedProbe E) k len = [] := by
  induction len with
  | zero => intro k h; rfl
  | succ len ih =>
    intro k h
    cases hd : Numeric.decode n k with
    | none =>
      have ht : decodedIn n (k+1) len = 0 := by
        simpa only [decodedIn,decoded,hd,Nat.zero_add] using h
      simp only [sitesIn,reusedProbe,hd,ih (k+1) ht,List.nil_append]
    | some cert =>
      simp only [decodedIn,decoded,hd] at h
      omega

theorem no_build {n f b c v p : ℕ} {A : Original.Syntax n}
    (hf : Numeric.formulaDecode n f = some A) {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept (n,f)) (SearchCosts.start b) out c v p)
    (hd : decodedIn n 0 c = 0) : search n f b = (none, []) := by
  cases out with
  | none =>
    rw [search_exact hf tr]
    simp only [hd,mark,empty_leaf_trace _ c 0 hd]; rfl
  | some t => have hp := hit_decoded tr; omega

/-- Natural subtraction gives the same saving formula at D=0 and D=1. -/
theorem exact_saving {n f b c v p : ℕ} {A : Original.Syntax n}
    (hf : Numeric.formulaDecode n f = some A) (w : Site → ℕ) {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept (n,f)) (SearchCosts.start b) out c v p) :
    total w (separate n f b).2 = total w (search n f b).2 +
      (decodedIn n 0 c - 1) * w (site A) := by
  by_cases hd : decodedIn n 0 c = 0
  · rw [separate_exact tr,no_build hf tr hd]
    simp only [interval_cost hf w c 0,hd,empty_leaf_trace _ c 0 hd,total,
      Nat.zero_sub,Nat.zero_mul,Nat.add_zero]
  · have hp : 0 < decodedIn n 0 c := Nat.pos_of_ne_zero hd
    rw [positive_trace hf tr hp]
    exact saved_after_decode hf w tr hp

theorem dominates (n f b : ℕ) (w : Site → ℕ) :
    total w (search n f b).2 ≤ total w (separate n f b).2 ∧
    total w (search n f b).2 ≤ total w (shared n f b).2 := by
  obtain ⟨out,c,v,p,tr⟩ := SearchCosts.trace_exists (ProofSearch.accept (n,f)) (SearchCosts.start b)
  cases hf : Numeric.formulaDecode n f with
  | none => simp [search,shared,hf,separate_exact tr,invalid_sites hf,total]
  | some A =>
    have hs := exact_saving hf w tr
    refine ⟨by omega, ?_⟩
    by_cases hd : decodedIn n 0 c = 0
    · rw [no_build hf tr hd]
      exact Nat.zero_le _
    · exact (congrArg (fun x : Answer => total w x.2) (positive_trace hf tr (Nat.pos_of_ne_zero hd))).le

theorem k_stack_reads (n k b c v p : ℕ) {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept (n,Numeric.formulaCode (ComparisonCosts.target n k)))
      (SearchCosts.start b) out c v p) :
    let f := Numeric.formulaCode (ComparisonCosts.target n k)
    total reads (separate n f b).2 = total reads (search n f b).2 +
      (decodedIn n 0 c - 1) * (15*k+4) := by
  simpa only [reads,site,ReferenceCosts.target_counts] using
    exact_saving (Numeric.formulaDecode_code (ComparisonCosts.target n k)) reads tr

end YuTong.Presburger.PsCertificates.ExpansionCosts.CheckerExpansion.SearchExpansion.Deferred
