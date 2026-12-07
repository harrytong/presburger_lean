module

public import PsCheckerExpansion

/-! Expansion-site costs across bounded ascending proof search. The separate
builder uses CheckerExpansion.observe on each query. The second interpreter
charges one up-front expansion for a decoded target and supplies its expanded
syntax to every comparison. Certificate-leaf builds are still separate. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.CheckerExpansion.SearchExpansion

abbrev Probe := ℕ → Bool × List Site

/-- Use the existing fixed-width candidate register and stopping rules. -/
def scan (probe : Probe) : ℕ → SearchCosts.Tape → Option ℕ × List Site
  | 0, _ => (none, [])
  | fuel+1, t =>
    let k := SearchCosts.value t
    let h := probe k
    if h.1 = true then (some k, h.2)
    else if SearchCosts.full t = true then (none, h.2)
    else
      let tail := scan probe fuel (SearchCosts.bump t)
      (tail.1, h.2 ++ tail.2)

def sitesIn (probe : Probe) (k : ℕ) : ℕ → List Site
  | 0 => []
  | len+1 => (probe k).2 ++ sitesIn probe (k+1) len

theorem scan_exact {probe : Probe} {test : ℕ → Bool}
    (agrees : ∀ k, (probe k).1 = test k)
    {t : SearchCosts.Tape} {out : Option SearchCosts.Tape} {c v p : ℕ}
    (tr : SearchCosts.Trace test t out c v p) :
    ∀ fuel, c ≤ fuel → scan probe fuel t =
      (out.map SearchCosts.value, sitesIn probe (SearchCosts.value t) c) := by
  induction tr with
  | hit t ok =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel => simp [scan,agrees,ok,sitesIn]
  | exhaust t no last =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel => simp [scan,agrees,no,last,sitesIn]
  | step t no more tail ih =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [scan,agrees,no,more,Bool.false_eq_true,ite_false,ih fuel (by omega),
        sitesIn,SearchCosts.bump_value t more]

def reusedProbe {n : ℕ} (expanded : Original.Syntax n) (k : ℕ) : Bool × List Site :=
  match Numeric.decode n k with
  | none => (false, [])
  | some c =>
    let v := traced c
    (resultMatches v.1 expanded, v.2)

theorem reused_answer {n f : ℕ} {A : Original.Syntax n}
    (hf : Numeric.formulaDecode n f = some A) (k : ℕ) :
    (reusedProbe (PsCalculus.expand A) k).1 = ProofSearch.accept (n,f) k := by
  rw [← observed_answer]
  cases hd : Numeric.decode n k <;> simp only [observe,reusedProbe,hf,hd]

def decoded (n k : ℕ) : ℕ :=
  match Numeric.decode n k with
  | none => 0
  | some _ => 1

def decodedIn (n k : ℕ) : ℕ → ℕ
  | 0 => 0
  | len+1 => decoded n k + decodedIn n (k+1) len

theorem decoded_bound (n len : ℕ) : ∀ k, decodedIn n k len ≤ len := by
  induction len with
  | zero => intro k; exact le_rfl
  | succ len ih =>
    intro k
    have ht := ih (k+1)
    cases hd : Numeric.decode n k <;> simp only [decodedIn,decoded,hd] <;> omega

theorem query_cost {n f : ℕ} {A : Original.Syntax n}
    (hf : Numeric.formulaDecode n f = some A) (w : Site → ℕ) (k : ℕ) :
    total w (observe n f k).2 = total w (reusedProbe (PsCalculus.expand A) k).2 +
      decoded n k * w (site A) := by
  cases hd : Numeric.decode n k <;>
    simp [observe,reusedProbe,decoded,hf,hd,total_append,total]

theorem interval_cost {n f : ℕ} {A : Original.Syntax n}
    (hf : Numeric.formulaDecode n f = some A) (w : Site → ℕ) (len : ℕ) :
    ∀ k, total w (sitesIn (observe n f) k len) =
      total w (sitesIn (reusedProbe (PsCalculus.expand A)) k len) +
      decodedIn n k len * w (site A) := by
  induction len with
  | zero => intro k; simp [sitesIn,decodedIn,total]
  | succ len ih =>
    intro k
    simp only [sitesIn,total_append,query_cost hf w k,ih (k+1),decodedIn,Nat.add_mul]
    omega

def separate (n f b : ℕ) : Option ℕ × List Site :=
  scan (observe n f) (2^b) (SearchCosts.start b)

def shared (n f b : ℕ) : Option ℕ × List Site :=
  match Numeric.formulaDecode n f with
  | none => (none, [])
  | some A =>
    let expanded := PsCalculus.expand A
    let v := scan (reusedProbe expanded) (2^b) (SearchCosts.start b)
    (v.1, site A :: v.2)

theorem separate_exact {n f b c v p : ℕ} {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept (n,f)) (SearchCosts.start b) out c v p) :
    separate n f b = (out.map SearchCosts.value, sitesIn (observe n f) 0 c) := by
  simpa only [separate,SearchCosts.start_value] using
    scan_exact (observed_answer n f) tr (2^b) (SearchCosts.start_cost tr).1

theorem shared_exact {n f b c v p : ℕ} {A : Original.Syntax n}
    (hf : Numeric.formulaDecode n f = some A) {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept (n,f)) (SearchCosts.start b) out c v p) :
    shared n f b = (out.map SearchCosts.value,
      site A :: sitesIn (reusedProbe (PsCalculus.expand A)) 0 c) := by
  simp only [shared,hf,scan_exact (reused_answer hf) tr (2^b) (SearchCosts.start_cost tr).1,
    SearchCosts.start_value]

theorem invalid_sites {n f : ℕ} (hf : Numeric.formulaDecode n f = none) (len : ℕ) :
    ∀ k, sitesIn (observe n f) k len = [] := by
  induction len with
  | zero => intro k; rfl
  | succ len ih => intro k; simp only [sitesIn,observe,hf,ih,List.nil_append]

theorem all_answers (n f b : ℕ) :
    (shared n f b).1 = (separate n f b).1 := by
  obtain ⟨out,c,v,p,tr⟩ := SearchCosts.trace_exists (ProofSearch.accept (n,f)) (SearchCosts.start b)
  rw [separate_exact tr]
  cases hf : Numeric.formulaDecode n f with
  | some A => rw [shared_exact hf tr]
  | none =>
    cases out with
    | none => simp only [shared,hf]; rfl
    | some t =>
      have ok : ProofSearch.accept (n,f) (SearchCosts.value t) = true :=
        (SearchCosts.interval tr).2.2.2.1
      simp [ProofSearch.accept,Numeric.verifyCode,hf] at ok

theorem least_agreement (n f b k : ℕ) :
    (shared n f b).1 = some k ↔ k < 2^b ∧ k ∈ ProofSearch.search (n,f) := by
  obtain ⟨out,c,v,p,tr⟩ := SearchCosts.trace_exists (ProofSearch.accept (n,f)) (SearchCosts.start b)
  rw [all_answers,separate_exact tr]
  exact SearchCosts.bounded_agreement (n,f) tr k

/-- D decoded candidates cause D target builds in separate search. The
up-front shared policy pays once, including when the whole range is malformed. -/
theorem search_cost {n f b c v p : ℕ} {A : Original.Syntax n}
    (hf : Numeric.formulaDecode n f = some A) (w : Site → ℕ) {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept (n,f)) (SearchCosts.start b) out c v p) :
    total w (separate n f b).2 + w (site A) =
      total w (shared n f b).2 + decodedIn n 0 c * w (site A) := by
  rw [separate_exact tr,shared_exact hf tr]
  change total w (sitesIn (observe n f) 0 c) + w (site A) =
    (w (site A) + total w (sitesIn (reusedProbe (PsCalculus.expand A)) 0 c)) +
      decodedIn n 0 c * w (site A)
  rw [interval_cost hf w c 0]
  omega

theorem saved_after_decode {n f b c v p : ℕ} {A : Original.Syntax n}
    (hf : Numeric.formulaDecode n f = some A) (w : Site → ℕ) {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept (n,f)) (SearchCosts.start b) out c v p)
    (hd : 0 < decodedIn n 0 c) :
    total w (separate n f b).2 =
      total w (shared n f b).2 + (decodedIn n 0 c - 1) * w (site A) := by
  have h := search_cost hf w tr
  have he : (decodedIn n 0 c - 1) + 1 = decodedIn n 0 c := by omega
  have hm := congrArg (fun d : ℕ => d * w (site A)) he
  change ((decodedIn n 0 c - 1) + 1) * w (site A) = decodedIn n 0 c * w (site A) at hm
  rw [Nat.add_mul,Nat.one_mul] at hm
  omega

theorem no_decodes {n f b c v p : ℕ} {A : Original.Syntax n}
    (hf : Numeric.formulaDecode n f = some A) (w : Site → ℕ) {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept (n,f)) (SearchCosts.start b) out c v p)
    (hd : decodedIn n 0 c = 0) :
    total w (shared n f b).2 = total w (separate n f b).2 + w (site A) := by
  simpa only [hd,Nat.zero_mul,Nat.add_zero] using (search_cost hf w tr).symm

theorem decoded_member {n j : ℕ} (hj : decoded n j = 1) (len : ℕ) :
    ∀ k, k ≤ j → j < k + len → 0 < decodedIn n k len := by
  induction len with
  | zero => intro k hlo hhi; omega
  | succ len ih =>
    intro k hlo hhi
    by_cases he : k = j
    · subst k
      simp only [decodedIn,hj]
      omega
    · have ht := ih (k+1) (by omega) (by omega)
      simp only [decodedIn]
      omega

theorem hit_decoded {n f b c v p : ℕ} {t : SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept (n,f)) (SearchCosts.start b) (some t) c v p) :
    0 < decodedIn n 0 c := by
  have ht := SearchCosts.interval tr
  have ok : ProofSearch.accept (n,f) (SearchCosts.value t) = true := ht.2.2.2.1
  have he : SearchCosts.value (SearchCosts.start b) + c = SearchCosts.value t + 1 := ht.2.2.1
  rw [SearchCosts.start_value,Nat.zero_add] at he
  have hd : decoded n (SearchCosts.value t) = 1 := by
    cases hf : Numeric.formulaDecode n f with
    | none => simp [ProofSearch.accept,Numeric.verifyCode,hf] at ok
    | some A =>
      cases hh : Numeric.decode n (SearchCosts.value t) with
      | none => simp [ProofSearch.accept,Numeric.verifyCode,Numeric.checkCode,resultMatches,hf,hh] at ok
      | some q => simp only [decoded,hh]
  exact decoded_member hd c 0 (Nat.zero_le _) (by omega)

theorem target_stack_saving (n k b c v p : ℕ) {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept (n,Numeric.formulaCode (ComparisonCosts.target n k)))
      (SearchCosts.start b) out c v p) (hd : 0 < decodedIn n 0 c) :
    let f := Numeric.formulaCode (ComparisonCosts.target n k)
    total reads (separate n f b).2 =
      total reads (shared n f b).2 + (decodedIn n 0 c - 1) * (15*k+4) := by
  simpa only [reads,site,ReferenceCosts.target_counts] using
    saved_after_decode (Numeric.formulaDecode_code (ComparisonCosts.target n k)) reads tr hd

end YuTong.Presburger.PsCertificates.ExpansionCosts.CheckerExpansion.SearchExpansion
