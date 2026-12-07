module

public import PsCertificateBounds

/-!
Ascending search with a fixed-width little-endian candidate register.
Each query calls the original checker on the value presented on that register.
An increment visits one bit for each flipped cell. The query, checker internals,
fuel used to define the simulator, and its metalevel accounting are outside the
register model. The resource theorems count calls, visited cells and peak
candidate width separately. The exact budget from Bounds is supplied externally.
-/

@[expose] public section

set_option autoImplicit false
namespace YuTong.Presburger.PsCertificates.SearchCosts

abbrev Tape := List Bool

def value : Tape → ℕ
  | [] => 0
  | false :: t => 2 * value t
  | true :: t => 2 * value t + 1

def ones : Tape → ℕ
  | [] => 0
  | false :: t => ones t
  | true :: t => ones t + 1

def bump : Tape → Tape
  | [] => []
  | false :: t => true :: t
  | true :: t => false :: bump t

def visits : Tape → ℕ
  | [] => 0
  | false :: _ => 1
  | true :: t => visits t + 1

def full : Tape → Bool
  | [] => true
  | false :: _ => false
  | true :: t => full t

theorem bump_width (t : Tape) : (bump t).length = t.length := by
  induction t with
  | nil => rfl
  | cons a t ih => cases a <;> simp [bump,ih]

theorem value_bound (t : Tape) : value t < 2^t.length := by
  induction t with
  | nil => decide
  | cons a t ih => cases a <;> simp only [value,List.length_cons,pow_succ] <;> omega

theorem full_value (t : Tape) (h : full t = true) : value t + 1 = 2^t.length := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | false => cases h
    | true =>
      have ht := ih (show full t = true from h)
      simp only [value,List.length_cons,pow_succ]
      omega

theorem bump_value (t : Tape) (h : full t = false) : value (bump t) = value t + 1 := by
  induction t with
  | nil => cases h
  | cons a t ih =>
    cases a with
    | false => rfl
    | true =>
      have ht := ih (show full t = false from h)
      simp only [bump,value]
      omega

theorem bump_balance (t : Tape) (h : full t = false) :
    visits t + ones (bump t) = ones t + 2 := by
  induction t with
  | nil => cases h
  | cons a t ih =>
    cases a with
    | false => simp only [visits,bump,ones]; omega
    | true =>
      have ht := ih (show full t = false from h)
      simp only [visits,bump,ones]
      omega

theorem full_visits (t : Tape) (h : full t = true) : visits t = ones t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | false => cases h
    | true => exact congrArg Nat.succ (ih (show full t = true from h))

def start : ℕ → Tape
  | 0 => []
  | b+1 => false :: start b

theorem start_width (b : ℕ) : (start b).length = b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg Nat.succ ih

theorem start_value (b : ℕ) : value (start b) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => change 2 * value (start b) = 0; rw [ih]

theorem start_ones (b : ℕ) : ones (start b) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => exact ih

/-- The output, checker calls, counter bit visits and maximum register width
along an execution. A failed query at an all-ones register propagates a carry
through the full width, then stops. -/
inductive Trace (test : ℕ → Bool) : Tape → Option Tape → ℕ → ℕ → ℕ → Prop
  | hit (t : Tape) (ok : test (value t) = true) :
      Trace test t (some t) 1 0 t.length
  | exhaust (t : Tape) (no : test (value t) = false) (last : full t = true) :
      Trace test t none 1 (visits t) t.length
  | step (t : Tape) {out : Option Tape} {calls cells peak : ℕ}
      (no : test (value t) = false) (more : full t = false)
      (tail : Trace test (bump t) out calls cells peak) :
      Trace test t out (calls+1) (visits t+cells) (max t.length peak)

theorem trace_exists (test : ℕ → Bool) (t : Tape) :
    ∃ out calls cells peak, Trace test t out calls cells peak := by
  suffices aux : ∀ fuel (s : Tape), 2^s.length ≤ value s + fuel →
      ∃ out calls cells peak, Trace test s out calls cells peak by
    exact aux (2^t.length) t (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro s hs
    have := value_bound s
    omega
  | succ fuel ih =>
    intro s hs
    cases ok : test (value s) with
    | true => exact ⟨_,_,_,_,Trace.hit s ok⟩
    | false =>
      cases last : full s with
      | true => exact ⟨_,_,_,_,Trace.exhaust s ok last⟩
      | false =>
        obtain ⟨out,c,v,p,tr⟩ := ih (bump s) (by
          rw [bump_width, bump_value s last]; omega)
        exact ⟨_,_,_,_,Trace.step s ok last tr⟩

/-- The fuelled interpreter returns only the resulting code. Fuel bounds the
simulation and a trace establishes how many real query operations it represents. -/
def run (test : ℕ → Bool) : ℕ → Tape → Option ℕ
  | 0, _ => none
  | fuel+1, t =>
    if test (value t) = true then some (value t)
    else if full t = true then none else run test fuel (bump t)

theorem run_agrees {test : ℕ → Bool} {t : Tape} {out : Option Tape} {c v p : ℕ}
    (tr : Trace test t out c v p) :
    ∀ fuel, c ≤ fuel → run test fuel t = out.map value := by
  induction tr with
  | hit t ok =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel => simp [run,ok]
  | exhaust t no last =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel => simp [run,no,last]
  | step t no more tail ih =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel => simpa only [run,no,more,Bool.false_eq_true,ite_false] using ih fuel (by omega)

def IntervalSpec (test : ℕ → Bool) (t : Tape) (c : ℕ) : Option Tape → Prop
  | none => value t + c = 2^t.length ∧
      ∀ j, value t ≤ j → j < 2^t.length → test j = false
  | some s => s.length = t.length ∧ value t ≤ value s ∧
      value t + c = value s + 1 ∧ test (value s) = true ∧
      ∀ j, value t ≤ j → j < value s → test j = false

theorem extend_false {test : ℕ → Bool} {a hi : ℕ} (h : test a = false)
    (ht : ∀ j, a+1 ≤ j → j < hi → test j = false) :
    ∀ j, a ≤ j → j < hi → test j = false := by
  intro j hlo hhi
  by_cases he : j = a
  · simpa only [he] using h
  · exact ht j (by omega) hhi

theorem interval {test : ℕ → Bool} {t : Tape} {out : Option Tape} {c v p : ℕ}
    (tr : Trace test t out c v p) : IntervalSpec test t c out := by
  induction tr with
  | hit t ok => exact ⟨rfl,le_rfl,rfl,ok,fun j h₁ h₂ => by omega⟩
  | exhaust t no last =>
    have he := full_value t last
    exact ⟨he,fun j hlo hhi => by
      have hj : j = value t := by omega
      simpa only [hj] using no⟩
  | @step t out c v p no more tail ih =>
    have hn := bump_value t more
    cases out with
    | none =>
      simp only [IntervalSpec,bump_width,hn] at ih ⊢
      obtain ⟨he,hh⟩ := ih
      exact ⟨by omega, extend_false no hh⟩
    | some s =>
      simp only [IntervalSpec,bump_width,hn] at ih ⊢
      obtain ⟨hw,hlo,he,ok,hh⟩ := ih
      exact ⟨hw,by omega,by omega,ok,extend_false no hh⟩

theorem peak_width {test : ℕ → Bool} {t : Tape} {out : Option Tape} {c v p : ℕ}
    (tr : Trace test t out c v p) : p = t.length := by
  induction tr with
  | hit => rfl
  | exhaust => rfl
  | step t no more tail ih => rw [ih,bump_width,max_self]

/-- Exact amortization, including the overflow on an unsuccessful full scan. -/
def Balance (t : Tape) (c v : ℕ) : Option Tape → Prop
  | none => v + 2 = 2*c + ones t
  | some s => v + ones s + 2 = 2*c + ones t

theorem balance {test : ℕ → Bool} {t : Tape} {out : Option Tape} {c v p : ℕ}
    (tr : Trace test t out c v p) : Balance t c v out := by
  induction tr with
  | hit t ok => change 0 + ones t + 2 = 2*1 + ones t; omega
  | exhaust t no last => change visits t + 2 = 2*1 + ones t; rw [full_visits t last]; omega
  | @step t out c v p no more tail ih =>
    have hh := bump_balance t more
    cases out <;> simp only [Balance] at ih ⊢ <;> omega

theorem query_bound {test : ℕ → Bool} {t : Tape} {out : Option Tape} {c v p : ℕ}
    (tr : Trace test t out c v p) : value t + c ≤ 2^t.length := by
  have hs := interval tr
  cases out with
  | none => exact hs.1.le
  | some s =>
    obtain ⟨hw,_,he,_,_⟩ := hs
    have ht := value_bound s
    rw [hw] at ht
    omega

theorem start_cost {test : ℕ → Bool} {b : ℕ} {out : Option Tape} {c v p : ℕ}
    (tr : Trace test (start b) out c v p) :
    c ≤ 2^b ∧ v+2 ≤ 2*c ∧ p = b := by
  have hc := query_bound tr
  rw [start_value,start_width, Nat.zero_add] at hc
  have hv := balance tr
  have hp := (peak_width tr).trans (start_width b)
  refine ⟨hc,?_,hp⟩
  cases out <;> simp only [Balance,start_ones,Nat.add_zero] at hv <;> omega

theorem exhaustion_exact {test : ℕ → Bool} {b c v p : ℕ}
    (tr : Trace test (start b) none c v p) :
    c = 2^b ∧ v + 2 = 2*(2^b) ∧ p = b := by
  have hc := (interval tr).1
  simp only [start_value,Nat.zero_add,start_width] at hc
  have hv := balance tr
  change v + 2 = 2*c + ones (start b) at hv
  rw [start_ones,Nat.add_zero,hc] at hv
  exact ⟨hc,hv,(start_cost tr).2.2⟩

theorem bounded_agreement (q : Bounds.Query) {b : ℕ} {out : Option Tape} {c v p : ℕ}
    (tr : Trace (ProofSearch.accept q) (start b) out c v p) :
    ∀ k, out.map value = some k ↔ k < 2^b ∧ k ∈ ProofSearch.search q := by
  have hs := interval tr
  cases out with
  | none =>
    simp only [IntervalSpec,start_value,start_width,Nat.zero_add] at hs
    intro k
    constructor
    · intro h; cases h
    · rintro ⟨hk,hm⟩
      have hf := hs.2 k (Nat.zero_le _) hk
      have ht := ProofSearch.search_spec hm
      rw [ht] at hf
      cases hf
  | some s =>
    obtain ⟨hw,_,he,ok,hh⟩ := hs
    rw [start_value] at hh
    have hb := value_bound s
    rw [hw,start_width] at hb
    intro k
    constructor
    · intro h
      have hk : value s = k := Option.some.inj h
      subst k
      exact ⟨hb,(ProofSearch.search_mem_iff _ _).mpr
        ⟨ok,fun j hj => hh j (Nat.zero_le _) hj⟩⟩
    · rintro ⟨_,hm⟩
      have hm' : value s ∈ ProofSearch.search q := (ProofSearch.search_mem_iff q (value s)).mpr
        ⟨ok,fun j hj => hh j (Nat.zero_le _) hj⟩
      have hk : value s = k := le_antisymm
        (ProofSearch.search_le_accepted (q := q) hm' (ProofSearch.search_spec hm))
        (ProofSearch.search_le_accepted hm ok)
      exact congrArg some hk

theorem zero_width (test : ℕ → Bool) :
    run test 1 (start 0) = if test 0 = true then some 0 else none := by
  cases h : test 0 <;> simp [run,start,full,value,h]

theorem full_rejection (b : ℕ) :
    ∃ c v p, Trace (fun _ => false) (start b) none c v p ∧
      c = 2^b ∧ v + 2 = 2*(2^b) ∧ p = b := by
  obtain ⟨out,c,v,p,tr⟩ := trace_exists (fun _ => false) (start b)
  cases out with
  | none => exact ⟨c,v,p,tr,exhaustion_exact tr⟩
  | some s =>
    have h := interval tr
    have impossible : false = true := h.2.2.2.1
    cases impossible

theorem simulator_agreement (q : Bounds.Query) (b k : ℕ) :
    run (ProofSearch.accept q) (2^b) (start b) = some k ↔
      k < 2^b ∧ k ∈ ProofSearch.search q := by
  obtain ⟨out,c,v,p,tr⟩ := trace_exists (ProofSearch.accept q) (start b)
  rw [run_agrees tr _ (start_cost tr).1]
  exact bounded_agreement q tr k

theorem budget_decides {n : ℕ} (A : Original.Syntax n) (L : ℕ)
    (hL : (Encoding.encodeFormula A).length ≤ L) :
    (∃ k, run (ProofSearch.accept (n,Numeric.formulaCode A))
      (2^Bounds.bits (n,L)) (start (Bounds.bits (n,L))) = some k) ↔
      ∀ ρ : Env n, Original.eval A ρ := by
  constructor
  · rintro ⟨k,hk⟩
    exact ProofSearch.formulaSearch_valid (A := A) ((simulator_agreement _ _ _).mp hk).2
  · intro hv
    obtain ⟨k,hm,hb⟩ := Bounds.least_search_fits A L hL hv
    exact ⟨k,(simulator_agreement _ _ _).mpr ⟨hb,hm⟩⟩

/-- An arbitrary initial segment of codes covers at most that many distinct
reflexive targets. The size parameter need not be a power of two. -/
theorem family_calls_capacity (n k m : ℕ)
    (h : ∀ i : Fin (Bounds.slots k), ∃ j < m,
      ProofSearch.accept (n,Numeric.formulaCode (Bounds.reflexiveTarget n k i.val)) j = true) :
    Bounds.slots k ≤ m := by
  classical
  let pick (i : Fin (Bounds.slots k)) : Fin m :=
    ⟨Classical.choose (h i),(Classical.choose_spec (h i)).1⟩
  have ok (i : Fin (Bounds.slots k)) :
      ProofSearch.accept (n,Numeric.formulaCode (Bounds.reflexiveTarget n k i.val)) (pick i).val = true :=
    (Classical.choose_spec (h i)).2
  have inj : Function.Injective pick := by
    intro i j he
    apply Fin.ext
    apply Bounds.conclusion_unique i.isLt j.isLt (ok i)
    rw [he]
    exact ok j
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective pick inj

theorem exponential_search_instance (n k : ℕ) :
    ∃ i : Fin (Bounds.slots k), ∃ cert,
      cert ∈ ProofSearch.formulaSearch (Bounds.reflexiveTarget n k i.val) ∧
      2^k ≤ cert+1 := by
  classical
  by_contra h
  have allSmall (i : Fin (Bounds.slots k)) :
      ∃ j < 2^k-1, ProofSearch.accept
        (n,Numeric.formulaCode (Bounds.reflexiveTarget n k i.val)) j = true := by
    obtain ⟨j,hm⟩ := ProofSearch.formulaSearch_complete (Bounds.reflexive_proof n k i.val)
    have hn : ¬ 2^k ≤ j+1 := fun hh => h ⟨i,j,hm,hh⟩
    exact ⟨j,by omega,ProofSearch.search_spec hm⟩
  have hc := family_calls_capacity n k (2^k-1) allSmall
  rw [Bounds.slots_pow] at hc
  have hp : 0 < 2^k := by positivity
  omega

theorem exponential_calls (n k : ℕ) :
    ∃ i : Fin (Bounds.slots k),
      let A := Bounds.reflexiveTarget n k i.val
      let b := Bounds.bits (n,6*k+3)
      (Encoding.encodeFormula A).length = 6*k+3 ∧
      ∃ s c v p, Trace (ProofSearch.accept (n,Numeric.formulaCode A)) (start b) (some s) c v p ∧
        2^k ≤ c ∧ p = b := by
  obtain ⟨i,j,hm,hj⟩ := exponential_search_instance n k
  refine ⟨i,Bounds.reflexive_length n k i.val,?_⟩
  let A := Bounds.reflexiveTarget n k i.val
  let b := Bounds.bits (n,6*k+3)
  let q : Bounds.Query := (n,Numeric.formulaCode A)
  obtain ⟨d,hd,ha⟩ := Bounds.bits_spec n (6*k+3) A (Bounds.reflexive_length n k i.val).le
    (Bounds.reflexive_proof n k i.val)
  have hjb : j < 2^b := by
    rw [← Bounds.slots_pow]
    exact lt_of_le_of_lt (ProofSearch.formulaSearch_minimum hm ha) hd
  obtain ⟨out,c,v,p,tr⟩ := trace_exists (ProofSearch.accept q) (start b)
  have ho := (bounded_agreement q tr j).mpr ⟨hjb,hm⟩
  cases out with
  | none => cases ho
  | some s =>
    have hs := interval tr
    have he : value (start b) + c = value s + 1 := hs.2.2.1
    have hsj : value s = j := Option.some.inj ho
    rw [start_value,Nat.zero_add,hsj] at he
    exact ⟨s,c,v,p,tr,by omega,(start_cost tr).2.2⟩

end YuTong.Presburger.PsCertificates.SearchCosts
