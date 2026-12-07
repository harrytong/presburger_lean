module

public import PsHeapCosts

/-! Ripple-carry heap addresses with an extensible little-endian register.
Each flipped bit costs one visit, including the write of a new high bit.
Decoding the presented address for a Nat reference is outside this meter. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.HeapCosts.AddressBits

abbrev Tape := SearchCosts.Tape

/-- The result and charge of one increment, computed in the same recursion. -/
def increment : Tape → Tape × ℕ
  | [] => ([true], 1)
  | false :: t => (true :: t, 1)
  | true :: t =>
    let v := increment t
    (false :: v.1, v.2 + 1)

theorem increment_value (t : Tape) :
    SearchCosts.value (increment t).1 = SearchCosts.value t + 1 := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    cases b <;> simp only [increment, SearchCosts.value]; omega

theorem increment_balance (t : Tape) :
    (increment t).2 + SearchCosts.ones (increment t).1 = SearchCosts.ones t + 2 := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    cases b <;> simp only [increment, SearchCosts.ones] <;> omega

theorem fixed_agreement (t : Tape) (hf : SearchCosts.full t = false) :
    increment t = (SearchCosts.bump t, SearchCosts.visits t) := by
  induction t with
  | nil => cases hf
  | cons b t ih =>
    cases b with
    | false => rfl
    | true =>
      have h := ih (show SearchCosts.full t = false from hf)
      simp only [increment, h, SearchCosts.bump, SearchCosts.visits]

/-- A full register takes one write beyond the carry through its existing bits. -/
theorem overflow_cost (t : Tape) (hf : SearchCosts.full t = true) :
    (increment t).2 = t.length + 1 ∧ (increment t).1.length = t.length + 1 := by
  induction t with
  | nil => exact ⟨rfl, rfl⟩
  | cons b t ih =>
    cases b with
    | false => cases hf
    | true =>
      obtain ⟨hv, hw⟩ := ih (show SearchCosts.full t = true from hf)
      simp only [increment, List.length_cons, hv, hw, and_self]

def tick (m : ℕ) (t : Tape) : Tape × ℕ :=
  if m = 0 then (t, 0) else increment t

theorem op_binary {g j : List ℕ} (op : Op g j) : opNodes op = 0 ∨ opNodes op = 1 := by
  cases op <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem tick_spec {g j : List ℕ} (op : Op g j) (t : Tape) :
    SearchCosts.value (tick (opNodes op) t).1 = SearchCosts.value t + opNodes op ∧
    (tick (opNodes op) t).2 + SearchCosts.ones (tick (opNodes op) t).1 =
      SearchCosts.ones t + 2 * opNodes op := by
  rcases op_binary op with hz | ho
  · simp [hz, tick]
  · simpa [ho, tick] using And.intro (increment_value t) (increment_balance t)

structure Result (j : List ℕ) where
  bits : Tape
  visits : ℕ
  output : Heap × Refs j

def run : {g j : List ℕ} → Program g j → Tape → Heap → Refs g → Result j
  | _, _, .one op, t, h, r =>
    let v := tick (opNodes op) t
    ⟨v.1, v.2, stepAt (SearchCosts.value t) op h r⟩
  | _, _, .seq a b, t, h, r =>
    let u := run a t h r
    let v := run b u.bits u.output.1 u.output.2
    ⟨v.bits, u.visits + v.visits, v.output⟩

theorem run_spec {g j : List ℕ} (p : Program g j) :
    ∀ (t : Tape) (h : Heap) (r : Refs g), SearchCosts.value t = h.length →
    let v := run p t h r
    v.output = build p h r ∧
    SearchCosts.value v.bits = h.length + emitted p ∧
    v.visits + SearchCosts.ones v.bits = SearchCosts.ones t + 2 * emitted p := by
  induction p with
  | one op =>
    intro t h r ht
    obtain ⟨ha, hc⟩ := tick_spec op t
    refine ⟨?_, ha.trans (congrArg (fun x => x + opNodes op) ht), hc⟩
    change stepAt (SearchCosts.value t) op h r = buildOp op h r
    simpa only [ht] using (op_spec op h r).1
  | seq a b ia ib =>
    intro t h r ht
    let u := run a t h r
    let v := run b u.bits u.output.1 u.output.2
    obtain ⟨hu, ha, hc⟩ := ia t h r ht
    change u.output = build a h r at hu
    change SearchCosts.value u.bits = h.length + emitted a at ha
    change u.visits + SearchCosts.ones u.bits = SearchCosts.ones t + 2 * emitted a at hc
    have hm : u.output.1.length = h.length + emitted a := by rw [hu, build_length]
    obtain ⟨hv, hb, hd⟩ := ib u.bits u.output.1 u.output.2 (ha.trans hm.symm)
    change v.output = build b u.output.1 u.output.2 at hv
    change SearchCosts.value v.bits = u.output.1.length + emitted b at hb
    change v.visits + SearchCosts.ones v.bits = SearchCosts.ones u.bits + 2 * emitted b at hd
    change v.output = build b (build a h r).1 (build a h r).2 ∧
      SearchCosts.value v.bits = h.length + (emitted a + emitted b) ∧
      u.visits + v.visits + SearchCosts.ones v.bits = SearchCosts.ones t + 2 * (emitted a + emitted b)
    exact ⟨hv.trans (congrArg (fun out : Heap × _ => build b out.1 out.2) hu), by omega, by omega⟩

def fresh {n : ℕ} (A : Original.Syntax n) : Result [n] :=
  run (compile A []) [] [] .nil

theorem fresh_exact {n : ℕ} (A : Original.Syntax n) :
    ((fresh A).output.1, rootIndex (fresh A).output.2) = graph A ∧
    SearchCosts.value (fresh A).bits = (graph A).1.length ∧
    (fresh A).visits + SearchCosts.ones (fresh A).bits = 2 * (graph A).1.length := by
  obtain ⟨ho, hv, hc⟩ := run_spec (compile A []) [] [] .nil rfl
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun out : Heap × Refs [n] => (out.1, rootIndex out.2)) ho
  · simpa only [fresh, (graph_spec A).2, List.length_nil, Nat.zero_add] using hv
  · simpa only [fresh, (graph_spec A).2, SearchCosts.ones, Nat.zero_add] using hc

theorem token_visit_bound {n : ℕ} (A : Original.Syntax n) :
    (fresh A).visits ≤ 10 * (Encoding.encodeFormula A).length := by
  have h := (fresh_exact A).2.2
  have hb := (graph_linear A).2
  omega

theorem target_cost (n k : ℕ) :
    let A := ComparisonCosts.target n k
    addressVisits A = 18*k*k + 27*k + 10 ∧
    (fresh A).visits + SearchCosts.ones (fresh A).bits = 12*k+10 := by
  dsimp only
  refine ⟨target_visits n k, ?_⟩
  rw [(fresh_exact _).2.2, (target_profile n k).1]
  ring

end YuTong.Presburger.PsCertificates.ExpansionCosts.HeapCosts.AddressBits
