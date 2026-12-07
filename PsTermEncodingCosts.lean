module

public import PsGraphPayloadCosts

/-! Source-level token-list construction for equality payloads. One write is
one constructed token cons, including a cons copied from the left of append.
The list carrying prepared graph cells and arithmetic on counters are uncharged. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction

def indexOnto : Nat → Word → Word × Nat
  | 0, tail => (.indexEnd :: tail, 1)
  | i+1, tail =>
    let v := indexOnto i tail
    (.indexStep :: v.1, v.2+1)

theorem index_spec (i : Nat) (tail : Word) :
    indexOnto i tail = (Encoding.encodeIndex i ++ tail, (Encoding.encodeIndex i).length) := by
  induction i <;> simp_all [indexOnto, Encoding.encodeIndex]

def onto {n : Nat} : Term n → Word → Word × Nat
  | .zero, tail => (.zero :: tail, 1)
  | .var i, tail =>
    let r := indexOnto i.val tail
    (.var :: r.1, r.2+1)
  | .succ a, tail =>
    let r := onto a tail
    (.succ :: r.1, r.2+1)
  | .add a b, tail =>
    let r := onto b tail
    let l := onto a r.1
    (.add :: l.1, l.2+r.2+1)

theorem onto_spec {n : Nat} (t : Term n) (tail : Word) :
    onto t tail = (Encoding.encodeTerm t ++ tail, (Encoding.encodeTerm t).length) := by
  induction t generalizing tail <;> simp_all [onto, Encoding.encodeTerm, index_spec, List.append_assoc]

def copyAppend : Word → Word → Word × Nat
  | [], ys => (ys, 0)
  | x :: xs, ys =>
    let rest := copyAppend xs ys
    (x :: rest.1, rest.2+1)

theorem copyAppend_spec (xs ys : Word) : copyAppend xs ys = (xs ++ ys, xs.length) := by
  induction xs <;> simp_all [copyAppend]

def appendCopies {n : Nat} : Term n → Nat
  | .zero | .var _ => 0
  | .succ a => appendCopies a
  | .add a b => appendCopies a + appendCopies b + (Encoding.encodeTerm a).length

def direct {n : Nat} : Term n → Word × Nat
  | .zero => ([.zero], 1)
  | .var i =>
    let r := indexOnto i.val []
    (.var :: r.1, r.2+1)
  | .succ a =>
    let r := direct a
    (.succ :: r.1, r.2+1)
  | .add a b =>
    let l := direct a
    let r := direct b
    let j := copyAppend l.1 r.1
    (.add :: j.1, l.2+r.2+j.2+1)

theorem direct_spec {n : Nat} (t : Term n) :
    direct t = (Encoding.encodeTerm t, (Encoding.encodeTerm t).length + appendCopies t) := by
  induction t <;> simp_all [direct, Encoding.encodeTerm, appendCopies, index_spec, copyAppend_spec,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- k counts additions. u counts tokens beyond the binary tree's 2k+1 tags. -/
def adds {n : Nat} : Term n → Nat
  | .zero | .var _ => 0
  | .succ t => adds t
  | .add a b => adds a + adds b + 1

def extra {n : Nat} : Term n → Nat
  | .zero => 0
  | .var i => (Encoding.encodeIndex i.val).length
  | .succ a => extra a + 1
  | .add a b => extra a + extra b

theorem token_length {n : Nat} (t : Term n) :
    (Encoding.encodeTerm t).length = 2*adds t + extra t + 1 := by
  induction t <;> simp_all [Encoding.encodeTerm, adds, extra] <;> omega

theorem copies_budget {n : Nat} (t : Term n) :
    appendCopies t ≤ adds t * (adds t + extra t) := by
  induction t with
  | zero => simp [appendCopies, adds]
  | var i => simp [appendCopies, adds]
  | succ a ih =>
    simpa only [appendCopies, adds, extra, ← Nat.add_assoc] using
      ih.trans (Nat.mul_le_mul_left (adds a) (Nat.le_succ (adds a + extra a)))
  | add a b ha hb =>
    simp only [appendCopies, adds, extra, token_length]
    nlinarith only [ha, hb, Nat.zero_le (adds a * adds b), Nat.zero_le (adds a * extra b),
      Nat.zero_le (adds b * extra a), Nat.zero_le (extra b), Nat.zero_le (adds b)]

theorem length_only_budget {n : Nat} (t : Term n) :
    appendCopies t ≤ ((Encoding.encodeTerm t).length - 1)^2 / 4 := by
  have h := copies_budget t
  have h4 : 4 * appendCopies t ≤ (2*adds t + extra t)^2 := by
    nlinarith only [h, Nat.zero_le ((extra t)^2)]
  have hl : (Encoding.encodeTerm t).length - 1 = 2*adds t + extra t := by
    have hlen := token_length t
    omega
  rw [hl]
  omega

def paddedZero {n : Nat} : Nat → Term n
  | 0 => .zero
  | u+1 => .succ (paddedZero u)

def leftChain {n : Nat} (u : Nat) : Nat → Term n
  | 0 => paddedZero u
  | k+1 => .add (leftChain u k) .zero

theorem pad_profile (n u : Nat) :
    (Encoding.encodeTerm (paddedZero (n := n) u)).length = u+1 ∧
    appendCopies (paddedZero (n := n) u) = 0 := by
  induction u <;> simp_all [paddedZero, Encoding.encodeTerm, appendCopies]

theorem chain_profile (n u k : Nat) :
    (Encoding.encodeTerm (leftChain (n := n) u k)).length = 2*k+u+1 ∧
    appendCopies (leftChain (n := n) u k) = k*(k+u) := by
  induction k with
  | zero => simpa [leftChain] using pad_profile n u
  | succ k ih =>
    obtain ⟨hl, hc⟩ := ih
    constructor
    · simp [leftChain, Encoding.encodeTerm, hl]; omega
    · simp only [leftChain, appendCopies, hl, hc, Nat.add_zero]
      ring

theorem sharp_each_length (n L : Nat) (hL : 0 < L) :
    ∃ t : Term n, (Encoding.encodeTerm t).length = L ∧ appendCopies t = (L-1)^2 / 4 := by
  let k := (L-1)/2
  let u := (L-1)%2
  have hu : u = 0 ∨ u = 1 := by dsimp [u]; omega
  have hl : L = 2*k + u + 1 := by dsimp [k,u]; omega
  refine ⟨leftChain u k, (chain_profile n u k).1.trans hl.symm, ?_⟩
  rw [(chain_profile n u k).2]
  have hw : L-1 = 2*k+u := by omega
  rw [hw]
  rcases hu with h | h
  · rw [h]
    have he : (2*k+0)^2 = 4*(k*(k+0)) := by ring
    omega
  · rw [h]
    have he : (2*k+1)^2 = 4*(k*(k+1))+1 := by ring
    omega

inductive Method where
  | append | suffix

def encodeWith {n : Nat} (m : Method) (t : Term n) : Word × Nat :=
  match m with
  | .append => direct t
  | .suffix => onto t []

def surcharge (m : Method) (copies : Nat) : Nat :=
  match m with
  | .append => copies
  | .suffix => 0

theorem encoding_charge {n : Nat} (m : Method) (t : Term n) :
    encodeWith m t = (Encoding.encodeTerm t, (Encoding.encodeTerm t).length + surcharge m (appendCopies t)) := by
  cases m <;> simp [encodeWith, direct_spec, onto_spec, surcharge]

def cellCopies : Cell → Nat
  | .atom s t => appendCopies s + appendCopies t
  | _ => 0

def buildCell (m : Method) : Cell → Stored × Nat
  | .atom s t =>
    let l := encodeWith m s
    let r := encodeWith m t
    (.atom l.1 r.1, l.2+r.2)
  | .neg i => (.neg i, 0)
  | .imp i j => (.imp i j, 0)
  | .all i => (.all i, 0)

theorem cell_spec (m : Method) (c : Cell) :
    buildCell m c = (store c, emittedByCell c + surcharge m (cellCopies c)) := by
  cases m <;> cases c <;>
    simp [buildCell, encoding_charge, store, emittedByCell, surcharge, cellCopies,
      Nat.add_left_comm, Nat.add_assoc]

def buildHeap (m : Method) : Heap → List Stored × Nat
  | [] => ([], 0)
  | c :: cs =>
    let x := buildCell m c
    let xs := buildHeap m cs
    (x.1 :: xs.1, x.2 + xs.2)

theorem heap_spec (m : Method) (h : Heap) :
    buildHeap m h = (h.map store, tokens h + surcharge m (h.map cellCopies).sum) := by
  simp only [heap_emissions]
  induction h with
  | nil => cases m <;> rfl
  | cons c cs ih =>
    cases m <;> simp_all [buildHeap, cell_spec, surcharge, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def extraWrites (e : Event) : Nat := (e.1.1.map cellCopies).sum + (e.2.1.map cellCopies).sum

def compareWith (m : Method) (a b : Root) : Bool × Nat :=
  let left := buildHeap m a.1
  let right := buildHeap m b.1
  let tab := table right.1 left.1
  (lookup tab.1 a.2 b.2, left.2 + right.2 + tab.2)

def charge (m : Method) (e : Event) : Nat := emitted e + tests e + surcharge m (extraWrites e)

theorem compare_spec (m : Method) (a b : Root) :
    compareWith m a b = ((Payload.compare a b).1, charge m (a,b)) := by
  cases m <;> simp [compareWith, heap_spec, Payload.compare, charge, emitted, tests,
    extraWrites, surcharge, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def stageWith (m : Method) : Option Root → Option Root → Bool × Nat
  | some a, some b => compareWith m a b
  | _, _ => (false, 0)

def summarize {α : Type} (m : Method) (v : α × Events) : α × Nat := (v.1, total (charge m) v.2)

theorem stage_spec (m : Method) (r t : Option Root) : stageWith m r t = summarize m (stage r t) := by
  cases r with
  | none => cases t <;> rfl
  | some a =>
    cases t with
    | none => rfl
    | some b =>
      simp [stageWith, compare_spec, Payload.compare_answer, summarize, stage, total]

def checkWith (m : Method) : {n : Nat} → Certificate n → Option Root × Nat
  | n, .arithmetic w => (checkGraph (n := n) (.arithmetic w), 0)
  | _, .logical w => (checkGraph (.logical w), 0)
  | _, .ug p =>
    let v := checkWith m p
    (v.1.map generalizeRoot, v.2)
  | _, .mp A B p q =>
    let v := checkWith m p
    let firstMatch := stageWith m v.1 (annotation (.imp A B))
    if firstMatch.1 then
      let u := checkWith m q
      let secondMatch := stageWith m u.1 (annotation A)
      (if secondMatch.1 then some (graph B) else none, v.2 + firstMatch.2 + u.2 + secondMatch.2)
    else (none, v.2 + firstMatch.2)

theorem checked_spec {n : Nat} (m : Method) (c : Certificate n) :
    checkWith m c = summarize m (walk c) := by
  induction c with
  | arithmetic w => rfl
  | logical w => rfl
  | ug p ih => simp only [checkWith, walk, ih, summarize]
  | mp A B p q hp hq =>
    cases h : (stage (walk p).1 (annotation (.imp A B))).1 <;>
      simp [checkWith, walk, combine, hp, hq, stage_spec, summarize, h, total_append_events, Nat.add_assoc]

def probe (m : Method) (n : Nat) (t : Option Root) (k : Nat) : Bool × Nat :=
  match t with
  | none => (false, 0)
  | some g =>
    match Numeric.decode n k with
    | none => (false, 0)
    | some c =>
      let v := checkWith m c
      let last := stageWith m v.1 (some g)
      (last.1, v.2 + last.2)

theorem probe_spec (m : Method) (n : Nat) (t : Option Root) (k : Nat) :
    probe m n t k = summarize m (observe n t k) := by
  cases t with
  | none => rfl
  | some g =>
    cases hd : Numeric.decode n k <;>
      simp [probe, observe, hd, checked_spec, stage_spec, summarize, finish, total_append_events, total]

theorem probe_answer (m : Method) (n f k : Nat) :
    (probe m n (prepare n f) k).1 = ProofSearch.accept (n,f) k := by
  rw [probe_spec]
  exact observe_answer n f k

theorem bounded_result (m : Method) (n f b k : Nat) :
    SearchCosts.run (fun j => (probe m n (prepare n f) j).1) (2^b) (SearchCosts.start b) = some k ↔
      k < 2^b ∧ k ∈ ProofSearch.search (n,f) := by
  simp only [probe_answer]
  exact SearchCosts.simulator_agreement (n,f) b k

theorem trace_saving (es : Events) :
    total (charge .append) es = total (charge .suffix) es + total extraWrites es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [total, charge, surcharge] at *; omega

theorem packed_saving (n f k : Nat) :
    (probe .append n (prepare n f) k).2 = (probe .suffix n (prepare n f) k).2 +
      total extraWrites (observe n (prepare n f) k).2 := by
  simp only [probe_spec, summarize]
  exact trace_saving _

end YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction
