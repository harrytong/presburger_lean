module

public import PsFormulaEncodingCosts

/-! Numeric proof-prefix cons writes, including copies of the major premise
at MP nodes. Token writes in encoded formula fields are tracked independently.
Neither counter charges the cost of packing a list into a natural number. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction.Formulas.Prefix

def ugCount : {n : Nat} → Certificate n → Nat
  | _, .logical _ | _, .arithmetic _ => 0
  | _, .ug p => ugCount p + 1
  | _, .mp _ _ p q => ugCount p + ugCount q

def copyCount : {n : Nat} → Certificate n → Nat
  | _, .logical _ | _, .arithmetic _ => 0
  | _, .ug p => copyCount p
  | _, .mp _ _ p q => copyCount p + copyCount q + (Numeric.encodeList p).length

theorem length_shape {n : Nat} (c : Certificate n) :
    (Numeric.encodeList c).length = 5*Bounds.mpCount c + ugCount c + 2 := by
  induction c <;> simp_all [Numeric.encodeList, Bounds.mpCount, ugCount] <;> omega

def copyWords : List Nat → List Nat → List Nat × Nat
  | [], ys => (ys, 0)
  | x :: xs, ys =>
    let r := copyWords xs ys
    (x :: r.1, r.2+1)

theorem copy_spec (xs ys : List Nat) : copyWords xs ys = (xs ++ ys, xs.length) := by
  induction xs <;> simp_all [copyWords]

structure Output where
  words : List Nat
  tokenWrites : Nat
  wordWrites : Nat

def leaf (tag : Nat) (fields : List Nat × Nat) (tail : List Nat) : Output :=
  ⟨tag :: Numeric.packFields fields.1 :: tail, fields.2, 2⟩

def prependUg (v : Output) : Output := ⟨3 :: v.words, v.tokenWrites, v.wordWrites+1⟩

def directPrefix (m : Method) : {n : Nat} → Certificate n → Output
  | _, .arithmetic w => leaf 0 (encodeFields m (arithmeticSlots w)) []
  | _, .logical w => leaf 1 (encodeFields m (logicalSlots w)) []
  | _, .ug p => prependUg (directPrefix m p)
  | _, .mp a b p q =>
    let x := packFormula m a
    let y := packFormula m b
    let l := directPrefix m p
    let r := directPrefix m q
    let joined := copyWords l.words r.words
    ⟨2 :: x.1 :: y.1 :: joined.1, x.2+y.2+l.tokenWrites+r.tokenWrites,
      l.wordWrites+r.wordWrites+joined.2+3⟩

def suffixPrefix (m : Method) : {n : Nat} → Certificate n → List Nat → Output
  | _, .arithmetic w, tail => leaf 0 (encodeFields m (arithmeticSlots w)) tail
  | _, .logical w, tail => leaf 1 (encodeFields m (logicalSlots w)) tail
  | _, .ug p, tail => prependUg (suffixPrefix m p tail)
  | _, .mp a b p q, tail =>
    let x := packFormula m a
    let y := packFormula m b
    let r := suffixPrefix m q tail
    let l := suffixPrefix m p r.words
    ⟨2 :: x.1 :: y.1 :: l.words, x.2+y.2+l.tokenWrites+r.tokenWrites,
      l.wordWrites+r.wordWrites+3⟩

theorem direct_specification {n : Nat} (m : Method) (c : Certificate n) :
    directPrefix m c = ⟨(proofWords m c).1, (proofWords m c).2,
      (Numeric.encodeList c).length + copyCount c⟩ := by
  induction c with
  | arithmetic w => rfl
  | logical w => rfl
  | ug p ih => simp [directPrefix, prependUg, ih, proofWords, Numeric.encodeList, copyCount, Nat.add_assoc, Nat.add_comm]
  | mp a b p q hp hq =>
    have lp := congrArg Prod.fst (proof_words_spec m p)
    change (proofWords m p).1 = Numeric.encodeList p at lp
    simp [directPrefix, proofWords, hp, hq, copy_spec, Numeric.encodeList, copyCount,
      lp, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    omega

theorem suffix_specification {n : Nat} (m : Method) (c : Certificate n) (tail : List Nat) :
    suffixPrefix m c tail = ⟨(proofWords m c).1 ++ tail, (proofWords m c).2, (Numeric.encodeList c).length⟩ := by
  induction c generalizing tail with
  | arithmetic w => rfl
  | logical w => rfl
  | ug p ih => simp [suffixPrefix, proofWords, Numeric.encodeList, prependUg, ih]
  | mp a b p q hp hq =>
    simp [suffixPrefix, proofWords, hp, hq, Numeric.encodeList, List.append_assoc,
      Nat.add_assoc, Nat.add_comm]
    omega

theorem suffix_parse {n : Nat} (m : Method) (c : Certificate n) (fuel : Nat) (tail : List Nat)
    (enough : nodes c ≤ fuel) :
    Numeric.parse fuel n (suffixPrefix m c tail).words = some (c,tail) := by
  rw [suffix_specification, proof_words_spec]
  exact Numeric.parse_encode c fuel tail enough

def serialized {n : Nat} (fieldMethod wordMethod : Method) (c : Certificate n) : Output :=
  match wordMethod with
  | .append => directPrefix fieldMethod c
  | .suffix => suffixPrefix fieldMethod c []

theorem serialized_spec {n : Nat} (f w : Method) (c : Certificate n) :
    serialized f w c = ⟨Numeric.encodeList c,
      fieldTotal (@wordSize) c + surcharge f (fieldTotal (@formulaCopies) c),
      (Numeric.encodeList c).length + surcharge w (copyCount c)⟩ := by
  cases w <;> simp [serialized, direct_specification, suffix_specification, proof_words_spec, surcharge]

theorem packed_identity {n : Nat} (f w : Method) (c : Certificate n) :
    Numeric.packFields (serialized f w c).words = Numeric.encode c := by
  simp only [serialized_spec, Numeric.encode]

theorem packed_roundtrip {n : Nat} (f w : Method) (c : Certificate n) :
    Numeric.decode n (Numeric.packFields (serialized f w c).words) = some c := by
  rw [packed_identity, Numeric.decode_encode]

theorem combined_saving {n : Nat} (c : Certificate n) :
    let oldBuild := serialized .append .append c
    let newBuild := serialized .suffix .suffix c
    oldBuild.tokenWrites + oldBuild.wordWrites =
      newBuild.tokenWrites + newBuild.wordWrites + fieldTotal (@formulaCopies) c + copyCount c := by
  simp [serialized_spec, surcharge, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Cost of a left-associated chain with all generalizations in the oldest major premise. -/
def cap : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, u => cap m u + (5*m+u+2)

theorem cap_identity (m u : Nat) : 2*cap m u + m = 5*m^2 + 2*m*u := by
  induction m with
  | zero => simp [cap]
  | succ m ih =>
    change 2*(cap m u + (5*m+u+2))+(m+1) = 5*(m+1)^2+2*(m+1)*u
    nlinarith only [ih]

theorem cap_unary (m u : Nat) : cap m u ≤ cap m (u+1) := by
  have a := cap_identity m u
  have b := cap_identity m (u+1)
  nlinarith only [a,b,Nat.zero_le m]

theorem cap_binary (x y u v : Nat) :
    cap x u + cap y v + (5*x+u+2) ≤ cap (x+y+1) (u+v) := by
  have a := cap_identity x u
  have b := cap_identity y v
  have d := cap_identity (x+y+1) (u+v)
  nlinarith only [a,b,d,Nat.zero_le (x*y),Nat.zero_le (x*v),Nat.zero_le (y*u),
    Nat.zero_le y,Nat.zero_le v]

theorem shape_bound {n : Nat} (c : Certificate n) :
    copyCount c ≤ cap (Bounds.mpCount c) (ugCount c) := by
  induction c with
  | arithmetic w => exact Nat.le_refl _
  | logical w => exact Nat.le_refl _
  | ug p ih => exact ih.trans (cap_unary _ _)
  | mp a b p q hp hq =>
    simp only [copyCount, Bounds.mpCount, ugCount, length_shape]
    exact (Nat.add_le_add_right (Nat.add_le_add hp hq) _).trans (cap_binary _ _ _ _)

def paddedLeaf : Nat → (n : Nat) → Certificate n
  | 0, n => reflexivityCertificate n
  | u+1, n => .ug (paddedLeaf u (n+1))

def spine (n u : Nat) : Nat → Certificate n
  | 0 => paddedLeaf u n
  | m+1 => .mp (reflexivityFormula n) (reflexivityFormula n) (spine n u m) (reflexivityCertificate n)

theorem padded_profile (n u : Nat) : Bounds.mpCount (paddedLeaf u n) = 0 ∧
    ugCount (paddedLeaf u n) = u ∧ copyCount (paddedLeaf u n) = 0 := by
  induction u generalizing n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ u ih =>
    obtain ⟨hm, hu, hc⟩ := ih (n+1)
    simp [paddedLeaf, Bounds.mpCount, ugCount, copyCount, hm, hu, hc]

theorem spine_profile (n u m : Nat) : Bounds.mpCount (spine n u m) = m ∧
    ugCount (spine n u m) = u ∧ copyCount (spine n u m) = cap m u := by
  induction m with
  | zero => simpa [spine,cap] using padded_profile n u
  | succ m ih =>
    obtain ⟨hm, hu, hc⟩ := ih
    simp [spine, Bounds.mpCount, ugCount, copyCount, length_shape, reflexivityCertificate,
      hm, hu, hc, cap]

theorem five_steps (m u : Nat) : cap m (u+5) ≤ cap (m+1) u := by
  have a := cap_identity m (u+5)
  have b := cap_identity (m+1) u
  nlinarith only [a,b,Nat.zero_le u]

theorem group_steps (m d r : Nat) : cap m (5*d+r) ≤ cap (m+d) r := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    have he : 5*(d+1)+r = (5*d+r)+5 := by omega
    have hs : m+(d+1) = (m+1)+d := by omega
    rw [he, hs]
    exact (five_steps m (5*d+r)).trans (ih (m+1))

def widthCap (W : Nat) : Nat := cap ((W-2)/5) ((W-2)%5)

theorem at_width (m u : Nat) : cap m u ≤ widthCap (5*m+u+2) := by
  let d := u/5
  let r := u%5
  have h : u = 5*d+r := by dsimp [d,r]; omega
  have hq : (5*m+u+2-2)/5 = m+d := by dsimp [d]; omega
  have hr : (5*m+u+2-2)%5 = r := by dsimp [r]; omega
  unfold widthCap
  rw [hq, hr]
  calc
    cap m u = cap m (5*d+r) := congrArg (cap m) h
    _ ≤ cap (m+d) r := group_steps m d r

theorem width_bound {n : Nat} (c : Certificate n) :
    copyCount c ≤ widthCap (Numeric.encodeList c).length := by
  rw [length_shape]
  exact (shape_bound c).trans (at_width _ _)

theorem sharp_width (n W : Nat) (hw : 2 ≤ W) :
    ∃ c : Certificate n, (Numeric.encodeList c).length = W ∧ copyCount c = widthCap W := by
  let m := (W-2)/5
  let u := (W-2)%5
  obtain ⟨hm,hu,hc⟩ := spine_profile n u m
  refine ⟨spine n u m, ?_, hc⟩
  rw [length_shape, hm, hu]
  dsimp [m,u]
  omega

/-- A family that attains the copy maximum on certificates accepted for
the same reflexivity target. Each pair of MP steps consumes one K instance. -/
def tower (n : Nat) : Nat → Original.Syntax n
  | 0 => reflexivityFormula n
  | k+1 => .imp (tower n k) (.imp (reflexivityFormula n) (tower n k))

def towerWitness (n : Nat) : Nat → LogicalWitness n
  | 0 => .equalityReflexivity
  | k+1 => .k (tower n k) (reflexivityFormula n)

theorem expand_tower (n k : Nat) : PsCalculus.expand (tower n k) = tower n k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tower, PsCalculus.expand, reflexivityFormula, ih]

theorem tower_checked (n k : Nat) : check (.logical (towerWitness n k)) = some (tower n k) := by
  cases k with
  | zero => rfl
  | succ k =>
    change some (PsCalculus.expand (tower n (k+1))) = _
    rw [expand_tower]

theorem mp_checked {n : Nat} (A B : Original.Syntax n) (p q : Certificate n)
    (hp : check p = some (.imp A B)) (hq : check q = some A) :
    check (.mp A B p q) = some B := by
  have a := (resultMatches_correct (check p) (.imp A B)).mpr hp
  have b := (resultMatches_correct (check q) A).mpr hq
  simp [check, a, b]

def applyTwice (n k : Nat) (c : Certificate n) : Certificate n :=
  let a := tower n k
  let b := reflexivityFormula n
  .mp b a (.mp a (.imp b a) c (.logical (towerWitness n k))) (.logical .equalityReflexivity)

theorem twice_checked (n k : Nat) (c : Certificate n) (h : check c = some (tower n (k+1))) :
    check (applyTwice n k c) = some (tower n k) :=
  mp_checked _ _ _ _ (mp_checked _ _ _ _ h (tower_checked n k)) rfl

def maximal {n : Nat} (c : Certificate n) : Prop :=
  ugCount c = 0 ∧ copyCount c = cap (Bounds.mpCount c) 0

theorem maximal_step {n : Nat} (a b : Original.Syntax n) (c : Certificate n)
    (w : LogicalWitness n) (h : maximal c) : maximal (.mp a b c (.logical w)) := by
  obtain ⟨hu,hc⟩ := h
  simp [maximal, Bounds.mpCount, copyCount, ugCount, length_shape, hu, hc, cap]

def discharge (n : Nat) : Nat → Certificate n → Certificate n
  | 0, c => c
  | k+1, c => discharge n k (applyTwice n k c)

theorem discharge_checked (n k : Nat) (c : Certificate n) (h : check c = some (tower n k)) :
    check (discharge n k c) = some (reflexivityFormula n) := by
  induction k generalizing c with
  | zero => exact h
  | succ k ih => exact ih _ (twice_checked n k c h)

theorem discharge_profile (n k : Nat) (c : Certificate n) (h : maximal c) :
    maximal (discharge n k c) ∧ Bounds.mpCount (discharge n k c) = Bounds.mpCount c + 2*k := by
  induction k generalizing c with
  | zero => exact ⟨h, by simp [discharge]⟩
  | succ k ih =>
    have hs : maximal (applyTwice n k c) :=
      maximal_step _ _ _ _ (maximal_step _ _ _ _ h)
    obtain ⟨hmax,hm⟩ := ih (applyTwice n k c) hs
    refine ⟨hmax, ?_⟩
    change Bounds.mpCount (discharge n k (applyTwice n k c)) = _
    rw [hm]
    simp only [applyTwice, Bounds.mpCount, Nat.add_zero]
    omega

def acceptedChain (n k : Nat) := discharge n k (.logical (towerWitness n k))

theorem accepted_sharp (n k : Nat) :
    let c := acceptedChain n k
    ProofSearch.accept (n, Numeric.formulaCode (reflexivityFormula n)) (Numeric.encode c) = true ∧
      (Numeric.encodeList c).length = 10*k+2 ∧ copyCount c = widthCap (10*k+2) := by
  dsimp only
  have hc := discharge_checked n k _ (tower_checked n k)
  have base : maximal (.logical (towerWitness n k)) := ⟨rfl,rfl⟩
  obtain ⟨⟨hu,hm⟩,hn⟩ := discharge_profile n k _ base
  change Bounds.mpCount (acceptedChain n k) = 0+2*k at hn
  change ugCount (acceptedChain n k) = 0 at hu
  change copyCount (acceptedChain n k) = cap (Bounds.mpCount (acceptedChain n k)) 0 at hm
  constructor
  · change Numeric.verifyCode n _ _ = true
    rw [Numeric.verifyCode_on_encodings, verify_correct]
    exact hc
  · constructor
    · rw [length_shape, hn, hu]; omega
    · have hq : (10*k+2-2)/5 = 2*k := by omega
      have hr : (10*k+2-2)%5 = 0 := by omega
      simpa only [widthCap, hq, hr, hn, Nat.zero_add] using hm

end YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction.Formulas.Prefix
