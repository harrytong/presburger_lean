module

public import YasuharaCompletion

/-!
Structural costs of the explicit Yasuhara procedure. Measures are token
length, DNF list length, binder reductions and table entries. The finite
alphabet envelope bounds intermediate states of the uniform finish loop.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.Yasuhara.Complexity

/-- A Cartesian product in the actual DNF representation. -/
theorem cartesian_length {n : ℕ} (a b : DNF n) :
    (distribute a b).length = a.length * b.length := by
  induction a with
  | nil => simp [distribute]
  | cons c a ih =>
    change ((b.map (fun e => c ++ e)) ++ distribute a b).length = _
    simp only [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]
    omega

/-- The token alphabet represents indices and moduli in unary. -/
theorem index_length (k : ℕ) : (Encoding.encodeIndex k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem nat_le_two_pow (a : ℕ) : a ≤ 2^a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ]
    have hp : 0 < (2 : ℕ)^a := by positivity
    omega

theorem literal_token_bound {n : ℕ} (a : Atom n) (b : Bool) :
    (literal a b).length ≤ 2^(CoreTranslation.encodeAtom a).length := by
  refine le_trans ?_ (nat_le_two_pow _)
  cases a with
  | eq s t =>
    have ht (u : Term n) : 0 < (Encoding.encodeTerm u).length := by
      cases u <;> simp [Encoding.encodeTerm]
    have hs := ht s
    cases b <;> simp [literal, CoreTranslation.encodeAtom]
    omega
  | lt s t => cases b <;> simp [literal, CoreTranslation.encodeAtom]
  | cong k hk s t =>
    cases b <;> simp [literal, negativeCongruence, CoreTranslation.encodeAtom, index_length]
    omega

theorem binary_budget {a b u v : ℕ} (hu : u ≤ 2^a) (hv : v ≤ 2^b) :
    u+v ≤ 2^(a+b+1) ∧ u*v ≤ 2^(a+b+1) := by
  have ha : 1 ≤ (2 : ℕ)^a := by change 0 < (2 : ℕ)^a; positivity
  have hb : 1 ≤ (2 : ℕ)^b := by change 0 < (2 : ℕ)^b; positivity
  have h1 : 2^a ≤ (2 : ℕ)^a*2^b := by simpa using Nat.mul_le_mul_left (2^a) hb
  have h2 : 2^b ≤ (2 : ℕ)^a*2^b := by simpa using Nat.mul_le_mul_right (2^b) ha
  have hp := Nat.mul_le_mul hu hv
  constructor <;> rw [pow_succ, pow_add] <;> omega

theorem normalization_token_bound {n : ℕ} (q : QF n) (b : Bool) :
    (normalize q b).length ≤ 2^(CoreTranslation.encodeCore (ComputabilityFoundation.qfToCore q)).length := by
  induction q generalizing b with
  | atom a => exact literal_token_bound a b
  | top => cases b with
    | false => exact (by decide : (1 : ℕ) ≤ 4)
    | true => exact Nat.zero_le _
  | bot => cases b with
    | false => exact Nat.zero_le _
    | true => exact (by decide : (1 : ℕ) ≤ 4)
  | neg p ih =>
    have h := ih (!b)
    change (normalize p (!b)).length ≤ 2^((CoreTranslation.encodeCore (ComputabilityFoundation.qfToCore p)).length+1)
    rw [pow_succ]
    omega
  | conj p q hp hq =>
    cases b with
    | false =>
      rw [show normalize (.conj p q) false = distribute (normalize p false) (normalize q false) from rfl, cartesian_length]
      simpa only [ComputabilityFoundation.qfToCore, CoreTranslation.encodeCore, List.length_cons, List.length_append] using
        (binary_budget (hp false) (hq false)).2
    | true =>
      change ((normalize p true) ++ (normalize q true)).length ≤ _
      rw [List.length_append]
      simpa only [ComputabilityFoundation.qfToCore, CoreTranslation.encodeCore, List.length_cons, List.length_append] using
        (binary_budget (hp true) (hq true)).1
  | disj p q hp hq =>
    cases b with
    | false =>
      change ((normalize p false) ++ (normalize q false)).length ≤ _
      rw [List.length_append]
      simpa only [ComputabilityFoundation.qfToCore, CoreTranslation.encodeCore, List.length_cons, List.length_append] using
        (binary_budget (hp false) (hq false)).1
    | true =>
      rw [show normalize (.disj p q) true = distribute (normalize p true) (normalize q true) from rfl, cartesian_length]
      simpa only [ComputabilityFoundation.qfToCore, CoreTranslation.encodeCore, List.length_cons, List.length_append] using
        (binary_budget (hp true) (hq true)).2

/-- Count an arbitrary flatMap whose rows have a common length. -/
theorem constant_rows {α β : Type} (xs : List α) (f : α → List β) (r : ℕ)
    (h : ∀ x, (f x).length = r) : (xs.flatMap f).length = xs.length * r := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, h, ih, List.length_cons, Nat.succ_mul]
    omega

theorem selection_length {n : ℕ} (b : Bool) (ts : List (Term n)) :
    (Step4.select b ts).length = max 1 ts.length := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    simp only [Step4.select, List.length_map, List.length_cons]
    omega

theorem extremum_product {n : ℕ} (c : Step3.Clause n) :
    (Step4.clause c).length = max 1 c.bounds.uppers.length * max 1 c.bounds.lowers.length := by
  unfold Step4.clause
  rw [constant_rows (Step4.select false c.bounds.uppers)
    (fun u => (Step4.select true c.bounds.lowers).map (Step4.makeClause c u))
    (max 1 c.bounds.lowers.length) (fun _ => by rw [List.length_map, selection_length]),
    selection_length]

/-- Count the sum of modulus-plus-one over the ordered pending branches. -/
def windowRows {n : ℕ} : List (Step7.Branch n) → ℕ
  | [] => 0
  | b :: bs => (1 + b.core.modulus) + windowRows bs

theorem window_core_length {n : ℕ} (c : Step7.Core n) :
    (Step9.step9 (Step8.eliminateCore c)).length = 1 + c.modulus := by
  have hw (i : Fin c.modulus) : (Step9.step9 (Step8.windowCase c i)).length = 1 := rfl
  have mapped (xs : List (Fin c.modulus)) :
      ((xs.map (Step8.windowCase c)).flatMap Step9.step9).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, hw, ih, List.length_cons]
      omega
  change ((Step9.step9 (Step8.smallCase c)) ++
    Step9.step9 (Step8.Expr.any ((List.finRange c.modulus).map (Step8.windowCase c)))).length = _
  rw [List.length_append, Step9.step9_any, mapped]
  have hs : (Step9.step9 (Step8.smallCase c)).length = 1 := rfl
  rw [hs, List.length_finRange]

theorem guarded_window_length {n : ℕ} (b : Step7.Branch n) :
    (Step9.step9 (Step8.processBranch b)).length = 1 + b.core.modulus := by
  rw [Step9.branch_distribution, List.length_map, window_core_length]

theorem final_clause_count {n : ℕ} (o : Step7.Output n) :
    (Step9.step9 (Step8.step8 o)).length = windowRows o.pending + o.independent.length := by
  have hp (bs : List (Step7.Branch n)) :
      ((bs.map Step8.processBranch).flatMap Step9.step9).length = windowRows bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp only [List.map_cons, List.flatMap_cons, List.length_append,
        guarded_window_length, ih, windowRows]
  rw [Step9.output_distribution, List.length_append, hp]

theorem one_pass_clause_count {n : ℕ} (q : QF (n+1)) :
    (Step9.firstNine q).length =
      windowRows (Step7.firstSeven q).pending + (Step7.firstSeven q).independent.length :=
  final_clause_count _

/-- Linear token input using the duplication retained by the actual pass. -/
def doublingBody {n : ℕ} : ℕ → QF n
  | 0 => .top
  | k+1 => .conj (.disj .top .top) (doublingBody k)

theorem doubling_tokens {n : ℕ} (k : ℕ) :
    (CoreTranslation.encodeCore (ComputabilityFoundation.qfToCore (doublingBody (n := n) k))).length = 6*k+2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change  (List.length (Encoding.Token.conj :: (CoreTranslation.encodeCore
      (Formula.disj (.top : Formula n) .top) ++ CoreTranslation.encodeCore
      (ComputabilityFoundation.qfToCore (doublingBody (n := n) k))))) = _
    rw [List.length_cons, List.length_append, ih]
    have h : (CoreTranslation.encodeCore (Formula.disj (.top : Formula n) .top)).length = 5 := rfl
    rw [h]
    omega

theorem doubling_normalize {n : ℕ} (k : ℕ) :
    normalize (doublingBody (n := n) k) false = List.replicate (2^k) [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change distribute [[], []] (normalize (doublingBody (n := n) k) false) = _
    rw [ih, pow_succ, Nat.mul_two, List.replicate_add]
    simp [distribute]

/-- Once all clauses are empty the subsequent stages preserve their multiplicity. -/
def emptyThird (n : ℕ) : Step3.Clause n := ⟨[], Step3.Bounds.empty, none⟩
def emptyFourth (n : ℕ) : Step4.Clause n := ⟨[], 1, by decide, .zero, none, none, none⟩

theorem empty_second (n m : ℕ) :
    Step2.step2 (n := n) (List.replicate m []) = List.replicate m [] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change [] :: Step2.step2 (n := n) (List.replicate m []) = [] :: _
    rw [ih]

theorem empty_third (n m : ℕ) :
    Step3.step3 (List.replicate m []) = List.replicate m (emptyThird n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change emptyThird n :: Step3.step3 (List.replicate m []) = emptyThird n :: _
    rw [ih]

theorem empty_fourth (n m : ℕ) :
    Step4.step4 (List.replicate m (emptyThird n)) = List.replicate m (emptyFourth n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change emptyFourth n :: Step4.step4 (List.replicate m (emptyThird n)) = emptyFourth n :: _
    rw [ih]

theorem empty_fifth (n m : ℕ) :
    Step5.step5 (List.replicate m (emptyFourth n)) = ⟨[], List.replicate m []⟩ := by
  have hp : (List.replicate m (emptyFourth n)).filterMap Step5.pendingOf = [] := by
    induction m with
    | zero => rfl
    | succ m ih => exact ih
  have hi : (List.replicate m (emptyFourth n)).filterMap Step5.independentOf =
      List.replicate m ([] : Clause n) := by
    clear hp
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (List.cons []) ih
  unfold Step5.step5
  rw [hp, hi]

theorem doubling_full_pass (n k : ℕ) :
    Step9.firstNine (doublingBody (n := n+1) k) = List.replicate (2^k) [] := by
  unfold Step9.firstNine Step8.firstEight Step7.firstSeven Step6.firstSix Step5.firstFive
    Step4.firstFour Step3.firstThree Step2.firstTwo step1
  rw [doubling_normalize, empty_second, empty_third, empty_fourth, empty_fifth]
  rw [Step9.output_distribution]
  rfl

theorem exponential_family (n k : ℕ) :
    ∃ q : QF (n+1), (CoreTranslation.encodeCore (.ex (ComputabilityFoundation.qfToCore q))).length = 6*k+3 ∧
      (Step9.firstNine q).length = 2^k := by
  refine ⟨doublingBody k, ?_, ?_⟩
  · change (CoreTranslation.encodeCore (ComputabilityFoundation.qfToCore (doublingBody (n := n+1) k))).length + 1 = _
    rw [doubling_tokens]
  · rw [doubling_full_pass, List.length_replicate]

theorem empty_render_tokens (n m : ℕ) :
    (ComputabilityFoundation.YasuharaUniformBranches.qfCode
      (dnfQF (n := n) (List.replicate m []))).length = 3*m+2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (ComputabilityFoundation.YasuharaUniformBranches.qfCode
      (dnfQF (n := n) (List.replicate m []))).length + 3 = _
    rw [ih]
    omega

theorem exponential_encoded_output (n k : ℕ) :
    (CoreTranslation.encodeCore (Formula.ex (ComputabilityFoundation.qfToCore
      (doublingBody (n := n+1) k)))).length = 6*k+3 ∧
    (ComputabilityFoundation.YasuharaUniformBranches.qfCode
      (Step9.eliminateQF (doublingBody (n := n+1) k))).length = 3*2^k+2 := by
  constructor
  · change (CoreTranslation.encodeCore (ComputabilityFoundation.qfToCore
      (doublingBody (n := n+1) k))).length + 1 = _
    rw [doubling_tokens]
  · unfold Step9.eliminateQF
    rw [doubling_full_pass, empty_render_tokens]

/-- Count stored entries, without charging for their payloads or evaluation. -/
def entries : ComputabilityFoundation.YasuharaUniformTraversal.Table → ℕ
  | [] => 0
  | r :: rs => r.2.length + entries rs

theorem suffix_count (xs : ComputabilityFoundation.TermTokens) : (ComputabilityFoundation.tokenSuffixes xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

theorem table_update_entries (bound : ℕ) (root : ComputabilityFoundation.TermTokens) (old : ComputabilityFoundation.YasuharaUniformTraversal.Table) :
    entries (ComputabilityFoundation.YasuharaUniformTraversal.tableUpdate (bound,root) old) =
      (bound+1) * (root.length+1) := by
  let row : ℕ → ℕ × ComputabilityFoundation.YasuharaUniformTraversal.Row := fun (n : ℕ) => (n, (ComputabilityFoundation.tokenSuffixes root).map (fun xs =>
    (xs, ComputabilityFoundation.YasuharaUniformTraversal.step n (ComputabilityFoundation.YasuharaUniformTraversal.tableLookup old) xs)))
  have h (ks : List ℕ) : entries (ks.map row) = ks.length * (root.length+1) := by
    induction ks with
    | nil => simp [entries]
    | cons k ks ih =>
      change ((ComputabilityFoundation.tokenSuffixes root).map (fun xs =>
        (xs, ComputabilityFoundation.YasuharaUniformTraversal.step k
          (ComputabilityFoundation.YasuharaUniformTraversal.tableLookup old) xs))).length + entries (ks.map row) = _
      rw [List.length_map, suffix_count, ih, List.length_cons, Nat.succ_mul]
      omega
  exact (h (List.range (bound+1))).trans (by rw [List.length_range])

def tableWork (bound : ℕ) (root : ComputabilityFoundation.TermTokens) : ℕ → ℕ
  | 0 => 0
  | fuel+1 => tableWork bound root fuel +
      entries (ComputabilityFoundation.YasuharaUniformTraversal.table (fuel+1) bound root)

theorem tableWork_exact (bound : ℕ) (root : ComputabilityFoundation.TermTokens) (fuel : ℕ) :
    tableWork bound root fuel = fuel*((bound+1)*(root.length+1)) := by
  induction fuel with
  | zero => simp [tableWork]
  | succ fuel ih =>
    change tableWork bound root fuel +
      entries (ComputabilityFoundation.YasuharaUniformTraversal.tableUpdate (bound,root)
        (ComputabilityFoundation.YasuharaUniformTraversal.table fuel bound root)) = _
    rw [ih, table_update_entries, Nat.succ_mul fuel ((bound+1)*(root.length+1))]

def scanCells (n L : ℕ) := L*((n+L+1)*(L+1))

theorem scan_table_exact (n : ℕ) (xs : ComputabilityFoundation.TermTokens) :
    tableWork (n+xs.length) xs xs.length = scanCells n xs.length :=
  tableWork_exact _ _ _

theorem scanCells_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) : scanCells n a ≤ scanCells n b := by
  unfold scanCells
  exact Nat.mul_le_mul h (Nat.mul_le_mul (by omega) (by omega))


/-- Enumerate every raw word of length at most L over the project's token alphabet. -/
def extensions (xs : ComputabilityFoundation.TermTokens) : List ComputabilityFoundation.TermTokens :=
  Encoding.alphabet.map (fun t => t :: xs)

def words (L : ℕ) : List ComputabilityFoundation.TermTokens :=
  Nat.rec ([[]] : List ComputabilityFoundation.TermTokens) (fun _ prev => [] :: prev.flatMap extensions) L

theorem words_cover (L : ℕ) (xs : ComputabilityFoundation.TermTokens) (h : xs.length ≤ L) : xs ∈ words L := by
  induction L generalizing xs with
  | zero =>
    cases xs with
    | nil => exact List.mem_cons_self
    | cons t xs => simp at h
  | succ L ih =>
    change xs ∈ [] :: (words L).flatMap extensions
    cases xs with
    | nil => exact List.mem_cons_self
    | cons t xs =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      exact ⟨xs, ih xs (by simpa using h),
        List.mem_map.mpr ⟨t, Encoding.alphabet_complete t, rfl⟩⟩

theorem words_primrec : Primrec words := by
  have hc : Primrec₂ (fun (xs : ComputabilityFoundation.TermTokens) (t : Encoding.Token) => t :: xs) :=
    Primrec.list_cons.comp Primrec.snd Primrec.fst
  have he : Primrec extensions := Primrec.list_map (Primrec.const Encoding.alphabet) hc
  have hr : Primrec₂ (fun (_ : ℕ) (xs : ComputabilityFoundation.TermTokens) => extensions xs) := he.comp Primrec.snd
  have hf := ComputabilityFoundation.YasuharaStep4Computability.flatMap_primrec _ hr
  have hs : Primrec₂ (fun (a : ℕ) (prev : List ComputabilityFoundation.TermTokens) =>
      ([] : ComputabilityFoundation.TermTokens) :: prev.flatMap extensions) :=
    Primrec.list_cons.comp (Primrec.const ([] : ComputabilityFoundation.TermTokens)) (hf.comp Primrec.fst Primrec.snd)
  exact Primrec.nat_rec₁ ([[]] : List ComputabilityFoundation.TermTokens) hs

def ceilingOf (score : ℕ → ComputabilityFoundation.TermTokens → ℕ) (n : ℕ) (xs : List ComputabilityFoundation.TermTokens) : ℕ :=
  xs.foldr (fun w v => max (score n w) v) 0

theorem ceiling_member (score : ℕ → ComputabilityFoundation.TermTokens → ℕ) (n : ℕ) (xs : List ComputabilityFoundation.TermTokens)
    (w : ComputabilityFoundation.TermTokens) (h : w ∈ xs) : score n w ≤ ceilingOf score n xs := by
  induction xs with
  | nil => cases h
  | cons t ts ih =>
    change score n w ≤ max (score n t) (ceilingOf score n ts)
    rcases List.mem_cons.mp h with hw | hw
    · subst w
      exact le_max_left _ _
    · exact (ih hw).trans (le_max_right _ _)

theorem maximum_primrec : Primrec₂ (max : ℕ → ℕ → ℕ) := by
  have h : Primrec₂ (fun (a b : ℕ) => a + (b-a)) :=
    Primrec.nat_add.comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
  change Primrec (fun p : ℕ × ℕ => max p.1 p.2)
  change Primrec (fun p : ℕ × ℕ => p.1 + (p.2-p.1)) at h
  exact Primrec.of_eq h (fun (p : ℕ × ℕ) => by omega)

theorem ceiling_primrec (score : ℕ → ComputabilityFoundation.TermTokens → ℕ) (hs : Primrec₂ score) :
    Primrec₂ (ceilingOf score) := by
  have hf : Primrec₂ (fun (p : ℕ × List ComputabilityFoundation.TermTokens) (r : ComputabilityFoundation.TermTokens × ℕ) =>
      max (score p.1 r.1) r.2) :=
    maximum_primrec.comp (hs.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const 0) hf

def stateLength : ComputabilityFoundation.YasuharaUniformFinish.State → ℕ
  | none => 0
  | some (.inl q) => q.length
  | some (.inr f) => f.length

theorem stateLength_primrec : Primrec stateLength := by
  have he : Primrec (Sum.elim (List.length : ComputabilityFoundation.TermTokens → ℕ) (List.length : ComputabilityFoundation.TermTokens → ℕ)) :=
    ComputabilityFoundation.YasuharaIterationBranches.sumElim_primrec _ _ Primrec.list_length Primrec.list_length
  have hb : Primrec₂ (fun (_ : ComputabilityFoundation.YasuharaUniformFinish.State) (v : ComputabilityFoundation.YasuharaUniformBranches.ResultCode) =>
      Sum.elim List.length List.length v) := he.comp Primrec.snd
  have h := Primrec.option_casesOn Primrec.id (Primrec.const 0) hb
  exact Primrec.of_eq h (fun s => by cases s with
    | none => rfl
    | some v => cases v <;> rfl)

def nextLength (n : ℕ) (xs : ComputabilityFoundation.TermTokens) : ℕ :=
  stateLength (ComputabilityFoundation.YasuharaUniformTraversal.advanceTokens n xs)

def nextBound (n L : ℕ) := max L (ceilingOf nextLength n (words L))

theorem nextBound_primrec : Primrec₂ nextBound := by
  have hs : Primrec₂ nextLength := stateLength_primrec.comp ComputabilityFoundation.YasuharaUniformTraversal.advanceTokens_primrec
  exact maximum_primrec.comp Primrec.snd
    ((ceiling_primrec nextLength hs).comp Primrec.fst (words_primrec.comp Primrec.snd))

theorem tick_bound (n L : ℕ) (s : ComputabilityFoundation.YasuharaUniformFinish.State) (h : stateLength s ≤ L) :
    stateLength (ComputabilityFoundation.YasuharaUniformFinish.tick n s) ≤ nextBound n L := by
  cases s with
  | none => exact h.trans (le_max_left _ _)
  | some v =>
    cases v with
    | inl q => exact h.trans (le_max_left _ _)
    | inr f =>
      exact (ceiling_member nextLength n (words L) f (words_cover L f h)).trans (le_max_right _ _)

/-- Iterate the uniform one-tick majorant. The parameters are scope, initial
token budget and tick budget. Intermediate formulas can grow between ticks. -/
def growth (n L fuel : ℕ) : ℕ :=
  Nat.rec L (fun _ b => nextBound n b) fuel

theorem growth_primrec : Primrec₂ (fun (p : ℕ × ℕ) (fuel : ℕ) => growth p.1 p.2 fuel) := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (r : ℕ × ℕ) => nextBound p.1 r.2) :=
    nextBound_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec Primrec.snd hs

theorem growth_step (n L fuel : ℕ) : growth n L fuel ≤ growth n L (fuel+1) :=
  le_max_left _ _

theorem loop_bound (n L : ℕ) (s : ComputabilityFoundation.YasuharaUniformFinish.State) (h : stateLength s ≤ L) (fuel : ℕ) :
    stateLength (ComputabilityFoundation.YasuharaUniformFinish.loop fuel n s) ≤ growth n L fuel := by
  induction fuel with
  | zero => exact h
  | succ fuel ih => exact tick_bound n _ _ ih

theorem growth_mono_fuel (n L : ℕ) : Monotone (growth n L) :=
  monotone_nat_of_le_succ (growth_step n L)

theorem envelope_output {n : ℕ} (f : Formula n) (L : ℕ) (h : (CoreTranslation.encodeCore f).length ≤ L) :
    (ComputabilityFoundation.YasuharaUniformBranches.qfCode (Iteration.eliminate f)).length ≤ growth n L (L+1) := by
  have hp : f.quantifierCount < L+1 := by
    have hq := ComputabilityFoundation.YasuharaUniformFinish.quantifiers_le_tokens f
    omega
  have he := loop_bound n L (some (.inr (CoreTranslation.encodeCore f))) h (L+1)
  rw [ComputabilityFoundation.YasuharaUniformFinish.loop_sufficient _ f hp] at he
  exact he

/-- Each reduced tick removes exactly one binder. A done tick requires a
quantifier-free current formula. Both facts are carried by Progress. -/
theorem done_needs_fuel (fuel : ℕ) {n : ℕ} (f : Formula n) (out : ComputabilityFoundation.TermTokens)
    (h : ComputabilityFoundation.YasuharaUniformFinish.loop fuel n
      (some (.inr (CoreTranslation.encodeCore f))) = some (.inl out)) :
    f.quantifierCount < fuel := by
  induction fuel generalizing n f with
  | zero => cases h
  | succ fuel ih =>
    rw [ComputabilityFoundation.YasuharaUniformFinish.loop_succ_start,
      ComputabilityFoundation.YasuharaUniformFinish.tick_encode] at h
    cases ha : Iteration.advance f with
    | done q hc hz => omega
    | reduced g hc hd =>
      simp only [ha, ComputabilityFoundation.YasuharaIterationBranches.erase,
        ComputabilityFoundation.YasuharaUniformBranches.resultCode] at h
      change ComputabilityFoundation.YasuharaUniformFinish.loop fuel n
        (some (.inr (CoreTranslation.encodeCore g))) = some (.inl out) at h
      have hg := ih g h
      omega

theorem finish_fuel_iff {n : ℕ} (f : Formula n) (fuel : ℕ) :
    (∃ out, ComputabilityFoundation.YasuharaUniformFinish.run fuel n
      (CoreTranslation.encodeCore f) = some out) ↔ f.quantifierCount < fuel := by
  constructor
  · rintro ⟨out,h⟩
    rw [ComputabilityFoundation.YasuharaUniformFinish.run_encode] at h
    exact done_needs_fuel fuel f out (ComputabilityFoundation.YasuharaUniformFinish.final_some _ _ h)
  · intro h
    exact ⟨_, ComputabilityFoundation.YasuharaUniformFinish.run_sufficient fuel f h⟩

/-- Sum the table-entry counts charged to pending ticks. Done and failure
are absorbing and carry no further traversal-table charge. -/
def stateCharge (n : ℕ) : ComputabilityFoundation.YasuharaUniformFinish.State → ℕ
  | some (.inr xs) => scanCells n xs.length
  | _ => 0

def totalCharge (n : ℕ) (s : ComputabilityFoundation.YasuharaUniformFinish.State) : ℕ → ℕ
  | 0 => 0
  | fuel+1 => totalCharge n s fuel + stateCharge n (ComputabilityFoundation.YasuharaUniformFinish.loop fuel n s)

theorem charge_bound (n : ℕ) (s : ComputabilityFoundation.YasuharaUniformFinish.State) :
    stateCharge n s ≤ scanCells n (stateLength s) := by
  cases s with
  | none => exact Nat.zero_le _
  | some v => cases v with
    | inl q => exact Nat.zero_le _
    | inr xs => exact le_rfl

theorem total_table_bound (n L : ℕ) (s : ComputabilityFoundation.YasuharaUniformFinish.State)
    (h : stateLength s ≤ L) (fuel : ℕ) :
    totalCharge n s fuel ≤ fuel * scanCells n (growth n L fuel) := by
  induction fuel with
  | zero => simp [totalCharge]
  | succ fuel ih =>
    have hmono := scanCells_mono n (growth_step n L fuel)
    have hlast := (charge_bound n (ComputabilityFoundation.YasuharaUniformFinish.loop fuel n s)).trans
      ((scanCells_mono n (loop_bound n L s h fuel)).trans hmono)
    rw [totalCharge, Nat.succ_mul]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left fuel hmono)) hlast

/-- Preprocessing may increase both length and binder count. Bound the
rendered preprocessing output before applying the finish bound. -/
def preLength (n : ℕ) (xs : ComputabilityFoundation.TermTokens) : ℕ :=
  ((ComputabilityFoundation.YasuharaCompletion.convertTokens n xs).map (fun c =>
    (ComputabilityFoundation.YasuharaCompletion.enRender (ComputabilityFoundation.YasuharaCompletion.existentialCode n c false)).length)).getD 0

theorem preLength_primrec : Primrec₂ preLength := by
  have hb : Primrec₂ (fun (p : ℕ × ComputabilityFoundation.TermTokens) (c : ComputabilityFoundation.YasuharaCompletion.Code) =>
      (ComputabilityFoundation.YasuharaCompletion.enRender (ComputabilityFoundation.YasuharaCompletion.existentialCode p.1 c false)).length) :=
    Primrec.list_length.comp (ComputabilityFoundation.YasuharaCompletion.enRender_primrec.comp
      (ComputabilityFoundation.YasuharaCompletion.existentialCode_primrec.comp
        ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.pair (Primrec.const false)))))
  have h := Primrec.option_casesOn ComputabilityFoundation.YasuharaCompletion.convertTokens_primrec (Primrec.const 0) hb
  change Primrec (fun p : ℕ × ComputabilityFoundation.TermTokens => preLength p.1 p.2)
  exact Primrec.of_eq h (fun p => by
    unfold preLength
    cases ComputabilityFoundation.YasuharaCompletion.convertTokens p.1 p.2 <;> rfl)

theorem preLength_encoded {n : ℕ} (f : Formula n) :
    preLength n (CoreTranslation.encodeCore f) = (CoreTranslation.encodeCore (Preprocessing.preprocess f)).length := by
  unfold preLength
  rw [ComputabilityFoundation.YasuharaCompletion.convertTokens_encode]
  change (ComputabilityFoundation.YasuharaCompletion.enRender (ComputabilityFoundation.YasuharaCompletion.existentialCode n _ false)).length = _
  rw [ComputabilityFoundation.YasuharaCompletion.existentialCode_exact, ComputabilityFoundation.YasuharaCompletion.enRender_exact]
  rfl

def preBound (n L : ℕ) := ceilingOf preLength n (words L)

theorem preBound_primrec : Primrec₂ preBound :=
  (ceiling_primrec preLength preLength_primrec).comp Primrec.fst (words_primrec.comp Primrec.snd)

def historicalBound (n L : ℕ) := growth n (preBound n L) (preBound n L + 1)

theorem historicalBound_primrec : Primrec₂ historicalBound :=
  growth_primrec.comp (Primrec.fst.pair preBound_primrec) (Primrec.succ.comp preBound_primrec)

theorem historical_output_bound {n : ℕ} (f : Formula n) (L : ℕ) (h : (CoreTranslation.encodeCore f).length ≤ L) :
    (ComputabilityFoundation.YasuharaUniformBranches.qfCode (Preprocessing.eliminate f)).length ≤ historicalBound n L := by
  have hp := ceiling_member preLength n (words L) _ (words_cover L _ h)
  rw [preLength_encoded] at hp
  exact envelope_output (Preprocessing.preprocess f) (preBound n L) hp

end YuTong.Presburger.Yasuhara.Complexity
