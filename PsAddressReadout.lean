module

public import PsAddressBits

/-! Structural bit reads for presenting heap addresses. An emitting instruction
decodes the little-endian register once; a stack shuffle bypasses the decoder.
Read visits and ripple-carry writes have separate counters. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.HeapCosts.AddressBits.Readout

def decode : Tape → ℕ × ℕ
  | [] => (0, 0)
  | false :: t => let p := decode t; (2*p.1, p.2+1)
  | true :: t => let p := decode t; (2*p.1+1, p.2+1)

theorem decode_exact (t : Tape) : decode t = (SearchCosts.value t, t.length) := by
  induction t with
  | nil => rfl
  | cons b t ih => cases b <;> simp only [decode, ih, SearchCosts.value, List.length_cons]

/-- A stack-only instruction is independent of the supplied address. -/
theorem idle_address : ∀ {g j : List ℕ} (op : Op g j) (h : Heap) (r : Refs g) (v : ℕ),
    opNodes op = 0 → stepAt 0 op h r = stepAt v op h r
  | _, _, .atom _ _, _, _, _, hz => by cases hz
  | _, _, .neg, _, _, _, hz => by cases hz
  | _, _, .all, _, _, _, hz => by cases hz
  | _, _, .imp, _, _, _, hz => by cases hz
  | _, _, .swap, _, .push _ (.push _ _), _, _ => rfl
  | _, _, .copyPair, _, .push _ (.push _ _), _, _ => rfl
  | _, _, .rotate, _, .push _ (.push _ (.push _ _)), _, _ => rfl

def one {g j : List ℕ} (op : Op g j) (t : Tape) (h : Heap) (r : Refs g) :
    Result j × ℕ :=
  if opNodes op = 0 then (⟨t, 0, stepAt 0 op h r⟩, 0)
  else
    let a := decode t
    let b := increment t
    (⟨b.1, b.2, stepAt a.1 op h r⟩, a.2)

theorem one_exact {g j : List ℕ} (op : Op g j) (t : Tape) (h : Heap) (r : Refs g) :
    one op t h r = (run (.one op) t h r, opNodes op * t.length) := by
  rcases op_binary op with hz | ho
  · simp only [one, hz, ite_true, run, tick, zero_mul, idle_address op h r (SearchCosts.value t) hz]
  · simp [one, ho, decode_exact, run, tick]

def observed : {g j : List ℕ} → Program g j → Tape → Heap → Refs g → Result j × ℕ
  | _, _, .one op, t, h, r => one op t h r
  | _, _, .seq a b, t, h, r =>
    let u := observed a t h r
    let v := observed b u.1.bits u.1.output.1 u.1.output.2
    (⟨v.1.bits, u.1.visits + v.1.visits, v.1.output⟩, u.2 + v.2)

theorem observed_agrees {g j : List ℕ} (p : Program g j) :
    ∀ t h r, (observed p t h r).1 = run p t h r := by
  induction p with
  | one op => intro t h r; exact congrArg Prod.fst (one_exact op t h r)
  | seq a b ia ib => intro t h r; simp only [observed, run, ia, ib]

/-- Width increases on the increment from 2^w-1 to 2^w. At that boundary
the extra term from multiplying by the new width cancels the jump in 2^w. -/
theorem increment_read_balance (t : Tape) :
    t.length + 2^(increment t).1.length + SearchCosts.value t * t.length =
    SearchCosts.value (increment t).1 * (increment t).1.length + 2^t.length := by
  rw [increment_value]
  cases hf : SearchCosts.full t with
  | false =>
    have hw : (increment t).1.length = t.length := by
      rw [fixed_agreement t hf]
      exact SearchCosts.bump_width t
    rw [hw]
    ring
  | true =>
    have hv := SearchCosts.full_value t hf
    rw [(overflow_cost t hf).2, pow_succ]
    nlinarith only [hv]

theorem tick_read_balance {g j : List ℕ} (op : Op g j) (t : Tape) :
    let u := (tick (opNodes op) t).1
    opNodes op * t.length + 2^u.length + SearchCosts.value t * t.length =
      SearchCosts.value u * u.length + 2^t.length := by
  rcases op_binary op with hz | ho
  · simp [hz, tick, Nat.add_comm]
  · simpa [ho, tick] using increment_read_balance t

theorem total_reads {g j : List ℕ} (p : Program g j) :
    ∀ t h r,
    let v := observed p t h r
    v.2 + 2^v.1.bits.length + SearchCosts.value t * t.length =
        SearchCosts.value v.1.bits * v.1.bits.length + 2^t.length := by
  induction p with
  | one op =>
    intro t h r
    simpa only [observed, one_exact, run] using tick_read_balance op t
  | seq a b ia ib =>
    intro t h r
    let u := observed a t h r
    let v := observed b u.1.bits u.1.output.1 u.1.output.2
    have ha := ia t h r
    have hb := ib u.1.bits u.1.output.1 u.1.output.2
    change u.2 + 2^u.1.bits.length + SearchCosts.value t * t.length =
      SearchCosts.value u.1.bits * u.1.bits.length + 2^t.length at ha
    change v.2 + 2^v.1.bits.length + SearchCosts.value u.1.bits * u.1.bits.length =
      SearchCosts.value v.1.bits * v.1.bits.length + 2^u.1.bits.length at hb
    change (u.2 + v.2) + 2^v.1.bits.length + SearchCosts.value t * t.length =
      SearchCosts.value v.1.bits * v.1.bits.length + 2^t.length
    omega

def reads {n : ℕ} (A : Original.Syntax n) : ℕ := (observed (compile A []) [] [] .nil).2

def width {n : ℕ} (A : Original.Syntax n) : ℕ := (fresh A).bits.length

theorem fresh_reads {n : ℕ} (A : Original.Syntax n) :
    reads A + 2^(width A) = (graph A).1.length * width A + 1 := by
  have ht := total_reads (compile A []) [] [] .nil
  change reads A + 2^((observed (compile A []) [] [] .nil).1.bits.length) + 0 =
    SearchCosts.value (observed (compile A []) [] [] .nil).1.bits *
      (observed (compile A []) [] [] .nil).1.bits.length + 1 at ht
  rw [observed_agrees] at ht
  change reads A + 2^(width A) + 0 = SearchCosts.value (fresh A).bits * width A + 1 at ht
  simpa only [Nat.add_zero, (fresh_exact A).2.1] using ht

theorem fresh_reads_and_writes {n : ℕ} (A : Original.Syntax n) :
    reads A + (fresh A).visits + 2^(width A) + SearchCosts.ones (fresh A).bits =
      (graph A).1.length * width A + 2 * (graph A).1.length + 1 := by
  have hr := fresh_reads A
  have hw := (fresh_exact A).2.2
  omega

/-- Enough high bits to represent the value, with no redundant high zero. -/
def Compact (t : Tape) : Prop :=
  t.length = 0 ∨ 2^t.length ≤ 2 * SearchCosts.value t

theorem compact_increment (t : Tape) (hc : Compact t) : Compact (increment t).1 := by
  right
  rw [increment_value]
  cases hf : SearchCosts.full t with
  | true =>
    rw [(overflow_cost t hf).2, pow_succ, ← SearchCosts.full_value t hf]
    exact Nat.le_of_eq (Nat.mul_comm _ _)
  | false =>
    have hw : (increment t).1.length = t.length := by
      simpa only [fixed_agreement t hf] using SearchCosts.bump_width t
    rw [hw]
    rcases hc with hz | hh
    · rw [hz]
      simp only [pow_zero]
      omega
    · omega

theorem compact_run {g j : List ℕ} (p : Program g j) :
    ∀ t h r, Compact t → Compact (run p t h r).bits := by
  induction p with
  | one op =>
    intro t h r hc
    rcases op_binary op with hz | ho
    · simpa [run, tick, hz] using hc
    · simpa [run, tick, ho] using compact_increment t hc
  | seq a b ia ib =>
    intro t h r hc
    exact ib _ _ _ (ia t h r hc)

theorem fresh_width {n : ℕ} (A : Original.Syntax n) :
    (graph A).1.length < 2^(width A) ∧ 2^(width A) ≤ 2*(graph A).1.length := by
  have hv := (fresh_exact A).2.1
  have hp := (graph_linear A).1
  have hb := SearchCosts.value_bound (fresh A).bits
  have hc := compact_run (compile A []) [] [] .nil (Or.inl rfl)
  change Compact (fresh A).bits at hc
  change (graph A).1.length < 2^(fresh A).bits.length ∧
    2^(fresh A).bits.length ≤ 2*(graph A).1.length
  refine ⟨by omega, ?_⟩
  rcases hc with hz | hh
  · rw [hz, pow_zero]
    omega
  · omega

theorem target_reads (n k : ℕ) :
    let A := ComparisonCosts.target n k
    reads A + 2^(width A) = (6*k+5) * width A + 1 := by
  simpa only [(target_profile n k).1] using fresh_reads (ComparisonCosts.target n k)

end YuTong.Presburger.PsCertificates.ExpansionCosts.HeapCosts.AddressBits.Readout
