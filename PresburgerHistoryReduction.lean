module

public import PresburgerTableauHistory

/-! Exact-length reductions for the bounded acceptance language of a fixed program.
The time of the machine which writes the reduction is a separate question. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction

def AcceptsBefore (p : TapeMachine.Program) (w : TapeMachine.Word) (bound : Nat) : Prop :=
  ∃ t < bound, ∃ s, TapeMachine.Halts p w true t s

theorem history_time (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat)
    (fit : p.states+2 ≤ radix k) :
    Original.eval (historySentence p w k true) emptyEnv ↔ AcceptsBefore p w (radix k) := by
  rw [history_correct p w k true fit]
  constructor
  · rintro ⟨t,ht,s,_,h⟩
    exact ⟨t,ht,s,h⟩
  · rintro ⟨t,ht,s,h⟩
    have hs := (TapeMachine.space_time h).2
    exact ⟨t,ht,s,by omega,h⟩

/-- A prefix of unused universal quantifiers. The closed body is embedded once. -/
def quantify (A : Original.Syntax 0) : (d n : Nat) → Original.Syntax n
  | 0, n => pad (Nat.zero_le n) A
  | d+1, n => .all (quantify A d (n+1))

theorem quantify_eval (A : Original.Syntax 0) (d n : Nat) (ρ : Env n) :
    Original.eval (quantify A d n) ρ ↔ Original.eval A emptyEnv := by
  induction d generalizing n with
  | zero =>
    apply (pad_eval (Nat.zero_le n) A ρ).trans
    have sameTruth (e : Env 0) : Original.eval A e ↔ Original.eval A emptyEnv := by
      have he : e = emptyEnv := by
        funext i
        exact Fin.elim0 i
      rw [he]
    exact sameTruth _
  | succ d ih =>
    change (∀ x : Nat, Original.eval (quantify A d (n+1)) (push x ρ)) ↔ _
    exact ⟨fun h => (ih (n+1) (push 0 ρ)).mp (h 0),
      fun h x => (ih (n+1) (push x ρ)).mpr h⟩

theorem quantify_length (A : Original.Syntax 0) (d n : Nat) :
    (Encoding.encodeFormula (quantify A d n)).length = (Encoding.encodeFormula A).length+d := by
  induction d generalizing n with
  | zero => simp only [quantify,pad_word,Nat.add_zero]
  | succ d ih =>
    simp only [quantify,Encoding.encodeFormula,List.length_cons,ih]
    omega

def atLength (A : Original.Syntax 0) (N : Nat) : Original.Syntax 0 :=
  quantify A (N - (Encoding.encodeFormula A).length) 0

theorem atLength_eval (A : Original.Syntax 0) (N : Nat) :
    Original.eval (atLength A N) emptyEnv ↔ Original.eval A emptyEnv :=
  quantify_eval A _ _ _

theorem atLength_length (A : Original.Syntax 0) (N : Nat)
    (h : (Encoding.encodeFormula A).length ≤ N) :
    (Encoding.encodeFormula (atLength A N)).length = N := by
  rw [atLength,quantify_length]
  omega

/-- The level grows by one per source token and accommodates the program even on empty input. -/
def level (p : TapeMachine.Program) (L : Nat) := L + (p.states+2)

theorem le_power (n : Nat) : n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < (2:Nat)^n := pow_pos (by decide) _
    rw [pow_succ]
    omega

theorem level_fits (p : TapeMachine.Program) (L : Nat) : p.states+2 ≤ radix (level p L) := by
  have h : p.states+2 ≤ level p L := by unfold level; omega
  exact h.trans ((le_power _).trans (le_power (2^(level p L))))

/-- When complement is true this includes rejection, divergence, and late acceptance. -/
def query (p : TapeMachine.Program) (w : TapeMachine.Word) (complement : Bool) : Original.Syntax 0 :=
  let A := historySentence p w (level p w.length) true
  if complement then .neg A else A

def sourceAnswer (p : TapeMachine.Program) (w : TapeMachine.Word) (complement : Bool) : Prop :=
  let acc := AcceptsBefore p w (radix (level p w.length))
  if complement then ¬ acc else acc

theorem query_correct (p : TapeMachine.Program) (w : TapeMachine.Word) (complement : Bool) :
    Original.eval (query p w complement) emptyEnv ↔ sourceAnswer p w complement := by
  have h := history_time p w (level p w.length) (level_fits p w.length)
  cases complement with
  | false => exact h
  | true => exact not_congr h

/-- Budget for the level, the input-dependent scan, and one optional negation. -/
def budget (p : TapeMachine.Program) (k L : Nat) : Nat :=
  3*p.states+128+(p.states*48)*(1+(2*p.states+15*L+19740*(k+1)+49415))+
    3*(44387*(k+1)+106482)+1233+p.start.val+(p.states+1)+(3095*k+7034)+1

def slope (p : TapeMachine.Program) : Nat := (p.states*48)*(15+19740)+3*44387+3095

def intercept (p : TapeMachine.Program) : Nat := budget p (level p 0) 0

def outputLength (p : TapeMachine.Program) (L : Nat) : Nat := slope p * L + intercept p

theorem budget_affine (p : TapeMachine.Program) (L : Nat) :
    budget p (level p L) L = outputLength p L := by
  unfold outputLength intercept slope budget level
  ring

theorem query_bound (p : TapeMachine.Program) (w : TapeMachine.Word) (complement : Bool) :
    (Encoding.encodeFormula (query p w complement)).length ≤ outputLength p w.length := by
  let k := level p w.length
  have h := input_bound p w k true
  rw [TapeMachine.original_length] at h
  change (Encoding.encodeFormula (historySentence p w k true)).length ≤
    3*p.states+128+(p.states*48)*(1+(2*p.states+15*w.length+19740*(k+1)+49415))+
      3*(44387*(k+1)+106482)+1233+p.start.val+(p.states+1)+(3095*k+7034) at h
  rw [← budget_affine]
  cases complement with
  | false =>
    change (Encoding.encodeFormula (historySentence p w k true)).length ≤ budget p k w.length
    exact h.trans (Nat.le_succ _)
  | true =>
    change (Encoding.encodeFormula (historySentence p w k true)).length+1 ≤ budget p k w.length
    exact Nat.succ_le_succ h

def reduction (p : TapeMachine.Program) (w : TapeMachine.Word) (complement : Bool) (N : Nat) :=
  atLength (query p w complement) N

theorem reduction_correct (p : TapeMachine.Program) (w : TapeMachine.Word) (complement : Bool) (N : Nat) :
    Original.eval (reduction p w complement N) emptyEnv ↔ sourceAnswer p w complement :=
  (atLength_eval _ _).trans (query_correct p w complement)

theorem reduction_length (p : TapeMachine.Program) (w : TapeMachine.Word) (complement : Bool) (N : Nat)
    (h : outputLength p w.length ≤ N) :
    (Encoding.encodeFormula (reduction p w complement N)).length = N :=
  atLength_length _ _ ((query_bound p w complement).trans h)

theorem exact_affine (p : TapeMachine.Program) (w : TapeMachine.Word) (complement : Bool) :
    let A := reduction p w complement (outputLength p w.length)
    (Encoding.encodeFormula A).length = slope p*w.length+intercept p ∧
      (Original.eval A emptyEnv ↔ sourceAnswer p w complement) :=
  ⟨reduction_length p w complement (outputLength p w.length) (Nat.le_refl _),
    reduction_correct p w complement (outputLength p w.length)⟩

/-- Transfer a decider's time guarantee at one exact length to its verdict on the reduction word.
The hypothesis and conclusion both count steps of the same decider. -/
theorem verdict_at_length (p decider : TapeMachine.Program) (w : TapeMachine.Word)
    (complement : Bool) (N T : Nat) (hN : outputLength p w.length ≤ N)
    (correct : TapeMachine.CorrectOnSentences decider)
    (fast : ∀ A : Original.Syntax 0, (Encoding.encodeFormula A).length = N →
      ∃ b t s, TapeMachine.Halts decider (Encoding.encodeFormula A) b t s ∧ t ≤ T) :
    let A := reduction p w complement N
    ∃ b t s, TapeMachine.Halts decider (Encoding.encodeFormula A) b t s ∧ t ≤ T ∧
      (b = true ↔ sourceAnswer p w complement) := by
  let A := reduction p w complement N
  obtain ⟨b,t,s,hr,ht⟩ := fast A (reduction_length p w complement N hN)
  exact ⟨b,t,s,hr,ht,(correct.2 A b t s hr).trans (reduction_correct p w complement N)⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction
