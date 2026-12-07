module

public import PresburgerWitnessPeriod

/-! Finite evaluation on the original syntax with progressively larger
quantifier ranges. A single multiplier can be supplied to the evaluator. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.WitnessSearch

def binderFactor {n : Nat} (p : Original.Syntax (n+1)) : Nat :=
  let q := Yasuhara.OriginalRoute.eliminate p
  WitnessPeriod.width q + WitnessPeriod.period q + 1

/-- One multiplier that suffices at every quantifier of this formula. -/
def factor : {n : Nat} → Original.Syntax n → Nat
  | _, .eq _ _ => 1
  | _, .neg p => factor p
  | _, .conj p q | _, .disj p q | _, .imp p q | _, .iff p q => max (factor p) (factor q)
  | _, .ex p | _, .all p => max (binderFactor p) (factor p)

def depth : {n : Nat} → Original.Syntax n → Nat
  | _, .eq _ _ => 0
  | _, .neg p => depth p
  | _, .conj p q | _, .disj p q | _, .imp p q | _, .iff p q => max (depth p) (depth q)
  | _, .ex p | _, .all p => depth p + 1

theorem factor_pos {n : Nat} (p : Original.Syntax n) : 0 < factor p := by
  induction p with
  | eq _ _ => exact Nat.zero_lt_one
  | neg _ ih => exact ih
  | conj _ _ ih _ | disj _ _ ih _ | imp _ _ ih _ | iff _ _ ih _ =>
    exact lt_of_lt_of_le ih (Nat.le_max_left _ _)
  | ex _ ih | all _ ih => exact lt_of_lt_of_le ih (Nat.le_max_right _ _)

def nextBound (K m : Nat) : Nat := K*(m+1)-1

theorem next_succ (K m : Nat) (hk : 0 < K) : nextBound K m + 1 = K*(m+1) := by
  have positive : 1 ≤ K*(m+1) := Nat.mul_pos hk (Nat.zero_lt_succ m)
  exact Nat.sub_add_cancel positive

theorem old_le_next (K m : Nat) (hk : 0 < K) : m ≤ nextBound K m := by
  have h := Nat.mul_le_mul_right (m+1) (show 1 ≤ K from hk)
  rw [Nat.one_mul, ← next_succ K m hk] at h
  omega

theorem period_bound_fits {n : Nat} (p : Original.Syntax (n+1)) (K m : Nat)
    (room : binderFactor p ≤ K) : WitnessPeriod.bound p m ≤ nextBound K m := by
  let q := Yasuhara.OriginalRoute.eliminate p
  let W := WitnessPeriod.width q
  let P := WitnessPeriod.period q
  change W + P + 1 ≤ K at room
  change W*(m+1)+P ≤ K*(m+1)-1
  have h := Nat.mul_le_mul_right (m+1) room
  have extra := Nat.mul_le_mul_left P (show 1 ≤ m+1 by omega)
  simp only [Nat.mul_one] at extra
  simp only [Nat.add_mul, Nat.one_mul] at h
  omega

/-- Downward inclusive scan, expressed as a universal test. -/
def every (test : Nat → Bool) (B : Nat) : Bool :=
  !(WitnessBase.scan (fun x => !(test x)) B)

theorem every_correct (test : Nat → Bool) (B : Nat) :
    every test B = true ↔ ∀ x ≤ B, test x = true := by
  have counter := WitnessBase.scan_correct (fun x => !(test x)) B
  constructor
  · intro yes x hx
    cases val : test x with
    | true => rfl
    | false =>
      have bad := counter.mpr ⟨x,hx,by simp [val]⟩
      simp [every,bad] at yes
  · intro h
    unfold every
    cases found : WitnessBase.scan (fun x => !(test x)) B with
    | false => rfl
    | true =>
      obtain ⟨x,hx,hbad⟩ := counter.mp found
      simp [h x hx] at hbad

/-- The parameter m bounds all variables currently in scope. -/
def evaluate (K : Nat) : {n : Nat} → Original.Syntax n → Env n → Nat → Bool
  | _, .eq s t, ρ, _ => decide (s.eval ρ = t.eval ρ)
  | _, .neg p, ρ, m => !(evaluate K p ρ m)
  | _, .conj p q, ρ, m => evaluate K p ρ m && evaluate K q ρ m
  | _, .disj p q, ρ, m => evaluate K p ρ m || evaluate K q ρ m
  | _, .imp p q, ρ, m => !(evaluate K p ρ m) || evaluate K q ρ m
  | _, .iff p q, ρ, m => decide (evaluate K p ρ m = evaluate K q ρ m)
  | _, .ex p, ρ, m =>
    let B := nextBound K m
    WitnessBase.scan (fun x => evaluate K p (push x ρ) B) B
  | _, .all p, ρ, m =>
    let B := nextBound K m
    every (fun x => evaluate K p (push x ρ) B) B

theorem push_bounded {n : Nat} (ρ : Env n) (x m B : Nat)
    (old : ∀ i : Fin n, ρ i ≤ m) (hm : m ≤ B) (hx : x ≤ B) :
    ∀ i : Fin (n+1), push x ρ i ≤ B :=
  Fin.cases hx (fun j => (old j).trans hm)

theorem evaluate_correct {n : Nat} (A : Original.Syntax n) (K : Nat) :
    ∀ (ρ : Env n) (m : Nat), factor A ≤ K → (∀ i : Fin n, ρ i ≤ m) →
      (evaluate K A ρ m = true ↔ Original.eval A ρ) := by
  induction A with
  | eq s t => intro ρ m _ _; simp [evaluate,Original.eval]
  | neg p ih =>
    intro ρ m room old
    have hp := ih ρ m room old
    change (!(evaluate K p ρ m)) = true ↔ ¬ Original.eval p ρ
    cases h : evaluate K p ρ m <;> simp [h] at hp ⊢ <;> tauto
  | conj p q ip iq | disj p q ip iq | imp p q ip iq | iff p q ip iq =>
    intro ρ m room old
    change max (factor p) (factor q) ≤ K at room
    have hp := ip ρ m ((Nat.le_max_left _ _).trans room) old
    have hq := iq ρ m ((Nat.le_max_right _ _).trans room) old
    simp only [evaluate,Original.eval]
    cases h : evaluate K p ρ m <;> cases g : evaluate K q ρ m <;>
      simp [h,g] at hp hq ⊢ <;> tauto
  | ex p ih =>
    intro ρ m room old
    change max (binderFactor p) (factor p) ≤ K at room
    have body := (Nat.le_max_right _ _).trans room
    have cover := period_bound_fits p K m ((Nat.le_max_left _ _).trans room)
    have grow := old_le_next K m (lt_of_lt_of_le (factor_pos p) body)
    change WitnessBase.scan _ (nextBound K m) = true ↔ _
    rw [WitnessBase.scan_correct]
    constructor
    · rintro ⟨x,hx,yes⟩
      exact ⟨x,(ih _ _ body (push_bounded ρ x _ _ old grow hx)).mp yes⟩
    · intro yes
      obtain ⟨x,hx,hit⟩ := (WitnessPeriod.exists_bounded p ρ m old).mp yes
      have fits := hx.trans cover
      exact ⟨x,fits,(ih _ _ body (push_bounded ρ x _ _ old grow fits)).mpr hit⟩
  | all p ih =>
    intro ρ m room old
    change max (binderFactor p) (factor p) ≤ K at room
    have body := (Nat.le_max_right _ _).trans room
    have cover := period_bound_fits p K m ((Nat.le_max_left _ _).trans room)
    have grow := old_le_next K m (lt_of_lt_of_le (factor_pos p) body)
    change every _ (nextBound K m) = true ↔ _
    rw [every_correct]
    constructor
    · intro yes
      apply (WitnessPeriod.forall_bounded p ρ m old).mpr
      intro x hx
      have fits := hx.trans cover
      exact (ih _ _ body (push_bounded ρ x _ _ old grow fits)).mp (yes x fits)
    · intro yes x hx
      exact (ih _ _ body (push_bounded ρ x _ _ old grow hx)).mpr (yes x)

theorem sentence_correct (A : Original.Syntax 0) :
    evaluate (factor A) A emptyEnv 0 = true ↔ Original.eval A emptyEnv :=
  evaluate_correct A _ _ _ (Nat.le_refl _) (fun i => Fin.elim0 i)

/-- Maximum of the parameter bounds passed to subcalls, counting both Boolean branches. -/
def largest (K : Nat) : {n : Nat} → Original.Syntax n → Nat → Nat
  | _, .eq _ _, m => m
  | _, .neg p, m => largest K p m
  | _, .conj p q, m | _, .disj p q, m | _, .imp p q, m | _, .iff p q, m =>
    max (largest K p m) (largest K q m)
  | _, .ex p, m | _, .all p, m => largest K p (nextBound K m)

theorem largest_bound {n : Nat} (A : Original.Syntax n) (K : Nat) (hk : 0 < K) :
    ∀ m, largest K A m + 1 ≤ (m+1)*K^(depth A) := by
  induction A with
  | eq s t => intro m; simp [largest,depth]
  | neg p ih => exact ih
  | conj p q ip iq | disj p q ip iq | imp p q ip iq | iff p q ip iq =>
    intro m
    let d := max (depth p) (depth q)
    have liftP := Nat.mul_le_mul_left (m+1) (Nat.pow_le_pow_right hk (Nat.le_max_left (depth p) (depth q)))
    have liftQ := Nat.mul_le_mul_left (m+1) (Nat.pow_le_pow_right hk (Nat.le_max_right (depth p) (depth q)))
    have hp : largest K p m + 1 ≤ (m+1)*K^d := (ip m).trans liftP
    have hq : largest K q m + 1 ≤ (m+1)*K^d := (iq m).trans liftQ
    change max (largest K p m) (largest K q m) + 1 ≤ (m+1)*K^d
    omega
  | ex p ih | all p ih =>
    intro m
    change largest K p (nextBound K m) + 1 ≤ (m+1)*K^(depth p + 1)
    calc
      _ ≤ (nextBound K m + 1)*K^(depth p) := ih _
      _ = (m+1)*K^(depth p + 1) := by rw [next_succ K m hk,pow_succ]; ac_rfl

theorem depth_le_size {n : Nat} (A : Original.Syntax n) : depth A ≤ Encoding.formulaSize A := by
  induction A <;> simp only [depth,Encoding.formulaSize] <;> omega

/-- A bit bound on the multiplier gives a bit bound on every candidate.
The length counts tokens in the original encoding. -/
theorem candidate_bits {n : Nat} (A : Original.Syntax n) (K m b k : Nat)
    (hk : 0 < K) (initial : m+1 ≤ 2^b) (scale : K ≤ 2^k) :
    largest K A m < 2^(b+k*(Encoding.encodeFormula A).length) := by
  let d := depth A
  have power (e : Nat) : K^e ≤ ((2 : Nat)^k)^e := by
    induction e with
    | zero => simp
    | succ e ih => simpa only [pow_succ] using Nat.mul_le_mul ih scale
  have bound : largest K A m + 1 ≤ 2^b * ((2 : Nat)^k)^d :=
    (largest_bound A K hk m).trans (Nat.mul_le_mul initial (power d))
  have fit := (depth_le_size A).trans (Encoding.formulaSize_le_length A)
  calc
    largest K A m < 2^b * ((2 : Nat)^k)^d := by omega
    _ = 2^(b+k*d) := by rw [pow_add,pow_mul]
    _ ≤ 2^(b+k*(Encoding.encodeFormula A).length) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
        (Nat.add_le_add_left (Nat.mul_le_mul_left k fit) b)

/-- A fixed finite interval at both quantifiers gives the wrong answer
to "every natural has a successor", for every choice of the interval. -/
def successorSentence : Original.Syntax 0 :=
  .all (.ex (.eq (.var 0) (.succ (.var 1))))

theorem successor_true : Original.eval successorSentence emptyEnv := by
  intro x
  exact ⟨x+1,rfl⟩

theorem successor_flat_false (B : Nat) :
    WitnessBase.evalWithin B successorSentence emptyEnv = false := by
  let test := fun x => WitnessBase.evalWithin B
    (Original.Syntax.ex (.eq (.var 0) (.succ (.var 1)))) (push x emptyEnv)
  have noLast : test B = false := by
    let predicate := fun y =>
      WitnessBase.evalWithin B (Original.Syntax.eq (.var 0) (.succ (.var 1)))
        (push y (push B emptyEnv))
    change WitnessBase.scan predicate B = false
    cases found : WitnessBase.scan predicate B with
    | false => rfl
    | true =>
      obtain ⟨y,hy,h⟩ := (WitnessBase.scan_correct _ B).mp found
      change decide (y = B+1) = true at h
      have eqn : y = B+1 := of_decide_eq_true h
      omega
  have hit := (WitnessBase.scan_correct (fun x => !(test x)) B).mpr
    ⟨B,Nat.le_refl _,by simp [noLast]⟩
  change (!(WitnessBase.scan (fun x => !(test x)) B)) = false
  simp only [hit,Bool.not_true]

end YuTong.Presburger.Complexity.WitnessSearch
