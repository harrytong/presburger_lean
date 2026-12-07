module

public import FormulaEncoding
public import PsStep8Derivations

/-! Deterministic read-only input and one semi-infinite work tape. A transition sees
only the control state and the two scanned symbols. Halt consumes one transition.
Space counts distinct work cells visited, including the initially scanned cell.
Input length is the number of original-language prefix tokens between endmarkers. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace YuTong.Presburger.Complexity.TapeMachine

abbrev Word := List Encoding.Token

inductive InputSymbol where
  | leftEnd
  | token (v : Encoding.Token)
  | rightEnd
  deriving DecidableEq

inductive Motion where
  | left | stay | right
  deriving DecidableEq

inductive Action (q : Nat) where
  | halt (answer : Bool)
  | move (next : Fin q) (write : Option Bool) (inputMove workMove : Motion)

structure Program where
  states : Nat
  start : Fin states
  transition : Fin states → InputSymbol → Option Bool → Action states

def scanInput (w : Word) (pos : Nat) : InputSymbol :=
  Nat.casesOn (motive := fun _ => InputSymbol) pos InputSymbol.leftEnd
    (fun i => Option.casesOn (motive := fun _ => InputSymbol) (w[i]?)
      InputSymbol.rightEnd InputSymbol.token)

/-- Input position zero reads the left endmarker. -/
theorem scanInput_zero (w : Word) : scanInput w 0 = .leftEnd := rfl

/-- A positive input position reads its token, or the right endmarker past the word. -/
theorem scanInput_succ (w : Word) (i : Nat) :
    scanInput w (i + 1) =
      (match w[i]? with
       | some t => InputSymbol.token t
       | none => InputSymbol.rightEnd) := by
  cases h : w[i]? <;> simp [scanInput, h]

attribute [eqns scanInput_zero scanInput_succ] scanInput

def shift (i : Nat) : Motion → Nat
  | .left => i-1
  | .stay => i
  | .right => i+1

theorem shift_le (i : Nat) (d : Motion) : shift i d ≤ i+1 := by
  cases d with
  | left => change i - 1 ≤ i + 1; omega
  | stay => exact Nat.le_succ i
  | right => exact Nat.le_refl _

structure Config (q : Nat) where
  control : Sum (Fin q) Bool
  inputPos : Nat
  workPos : Nat
  tape : Nat → Option Bool
  clock : Nat
  peak : Nat

def initial (p : Program) : Config p.states :=
  ⟨.inl p.start,0,0,fun _ => none,0,1⟩

def perform {q : Nat} (w : Word) (c : Config q) : Action q → Config q
  | .halt b => { c with control := .inr b, clock := c.clock+1 }
  | .move next symbol di dw =>
    let j := shift c.workPos dw
    { control := .inl next, inputPos := min (shift c.inputPos di) (w.length+1),
      workPos := j, tape := fun k => if k = c.workPos then symbol else c.tape k,
      clock := c.clock+1, peak := max c.peak (j+1) }

def tick (p : Program) (w : Word) (c : Config p.states) : Config p.states :=
  match c.control with
  | .inr _ => c
  | .inl q => perform w c (p.transition q (scanInput w c.inputPos) (c.tape c.workPos))

def after (p : Program) (w : Word) (k : Nat) : Config p.states :=
  Nat.rec (motive := fun _ => Config p.states) (initial p)
    (fun _ previous => tick p w previous) k

/-- The initial configuration is the configuration at time zero. -/
theorem after_zero (p : Program) (w : Word) :
    after p w 0 = initial p := rfl

/-- Advancing the clock by one executes one machine tick. -/
theorem after_succ (p : Program) (w : Word) (k : Nat) :
    after p w (k + 1) = tick p w (after p w k) := rfl

attribute [eqns after_zero after_succ] after

/-- The clock requirement singles out the first halt even though terminal states are absorbing. -/
def Halts (p : Program) (w : Word) (b : Bool) (time space : Nat) : Prop :=
  let c := after p w time
  c.control = .inr b ∧ c.clock = time ∧ c.peak = space

theorem terminal_fixed (p : Program) (w : Word) (k d : Nat) (b : Bool)
    (h : (after p w k).control = .inr b) : after p w (k+d) = after p w k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tick p w (after p w (k+d)) = after p w k
    rw [ih]
    simp only [tick,h]

theorem same_terminal (p : Program) (w : Word) {t u : Nat} {b e : Bool}
    (h : (after p w t).control = .inr b) (g : (after p w u).control = .inr e) :
    after p w t = after p w u := by
  rcases le_total t u with ht | hu
  · have sum : t+(u-t) = u := by omega
    simpa only [sum] using (terminal_fixed p w t (u-t) b h).symm
  · have sum : u+(t-u) = t := by omega
    simpa only [sum] using terminal_fixed p w u (t-u) e g

theorem deterministic {p : Program} {w : Word} {b e : Bool} {t u s r : Nat}
    (h : Halts p w b t s) (g : Halts p w e u r) : b = e ∧ t = u ∧ s = r := by
  obtain ⟨hb,ht,hs⟩ := h
  obtain ⟨he,hu,hr⟩ := g
  have same := same_terminal p w hb he
  rw [same] at hb ht hs
  exact ⟨Sum.inr.inj (hb.symm.trans he),ht.symm.trans hu,hs.symm.trans hr⟩

def Within {q : Nat} (w : Word) (c : Config q) : Prop :=
  c.inputPos ≤ w.length+1 ∧ c.workPos+1 ≤ c.peak ∧ c.peak ≤ c.clock+1

theorem perform_within {q : Nat} (w : Word) (c : Config q) (act : Action q)
    (h : Within w c) : Within w (perform w c act) := by
  obtain ⟨hi,hj,hp⟩ := h
  cases act with
  | halt b => exact ⟨hi,hj,by change c.peak ≤ c.clock+1+1; omega⟩
  | move next sym di dw =>
    have hd := shift_le c.workPos dw
    refine ⟨min_le_right _ _,le_max_right _ _,max_le ?_ ?_⟩
    · change c.peak ≤ c.clock+1+1
      omega
    · change shift c.workPos dw+1 ≤ c.clock+1+1
      omega

theorem after_within (p : Program) (w : Word) (t : Nat) : Within w (after p w t) := by
  induction t with
  | zero => exact ⟨Nat.zero_le _,Nat.le_refl _,Nat.le_refl _⟩
  | succ t ih =>
    change Within w (tick p w (after p w t))
    cases h : (after p w t).control with
    | inl j =>
      simpa only [tick,h] using perform_within w (after p w t)
        (p.transition j (scanInput w (after p w t).inputPos) ((after p w t).tape (after p w t).workPos)) ih
    | inr b => simpa only [tick,h] using ih

theorem peak_succ (p : Program) (w : Word) (t : Nat) :
    (after p w (t+1)).peak = max (after p w t).peak ((after p w (t+1)).workPos+1) := by
  let c := after p w t
  have hj : c.workPos+1 ≤ c.peak := (after_within p w t).2.1
  change (tick p w c).peak = max c.peak ((tick p w c).workPos+1)
  cases hc : c.control with
  | inr b => simp [tick,hc,max_eq_left hj]
  | inl j =>
    cases ha : p.transition j (scanInput w c.inputPos) (c.tape c.workPos) <;>
      simp [tick,hc,ha,perform,max_eq_left hj]

theorem peak_witness (p : Program) (w : Word) (t : Nat) :
    ∃ i ≤ t, (after p w i).workPos+1 = (after p w t).peak := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ t ih =>
    rw [peak_succ]
    by_cases h : (after p w (t+1)).workPos+1 ≤ (after p w t).peak
    · obtain ⟨i,hi,he⟩ := ih
      exact ⟨i,by omega,he.trans (max_eq_left h).symm⟩
    · exact ⟨t+1,Nat.le_refl _,(max_eq_right (by omega)).symm⟩

theorem head_below_peak (p : Program) (w : Word) (t i : Nat) (h : i ≤ t) :
    (after p w i).workPos+1 ≤ (after p w t).peak := by
  induction t with
  | zero =>
    have hz : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ t ih =>
    by_cases he : i = t+1
    · subst i
      exact (after_within p w _).2.1
    · rw [peak_succ]
      exact (ih (by omega)).trans (le_max_left _ _)

theorem next_head_le (p : Program) (w : Word) (t : Nat) :
    (after p w (t+1)).workPos ≤ (after p w t).workPos+1 := by
  let c := after p w t
  change (tick p w c).workPos ≤ c.workPos+1
  cases hc : c.control with
  | inr b => simp [tick,hc]
  | inl j =>
    cases ha : p.transition j (scanInput w c.inputPos) (c.tape c.workPos) with
    | halt b => simp [tick,hc,ha,perform]
    | move q sym di dw => simpa only [tick,hc,ha,perform] using shift_le c.workPos dw

theorem visited_iff (p : Program) (w : Word) (t j : Nat) :
    (∃ i ≤ t, (after p w i).workPos = j) ↔ j < (after p w t).peak := by
  constructor
  · rintro ⟨i,hi,hj⟩
    have h := head_below_peak p w t i hi
    omega
  · intro hj
    induction t with
    | zero =>
      change j < 1 at hj
      exact ⟨0,Nat.le_refl _,by change 0 = j; omega⟩
    | succ t ih =>
      by_cases old : j < (after p w t).peak
      · obtain ⟨i,hi,hit⟩ := ih old
        exact ⟨i,by omega,hit⟩
      · have stepBound := next_head_le p w t
        have previous := (after_within p w t).2.1
        rw [peak_succ] at hj
        by_cases held : (after p w (t+1)).workPos+1 ≤ (after p w t).peak
        · rw [max_eq_left held] at hj
          exact False.elim (old hj)
        · rw [max_eq_right (by omega : (after p w t).peak ≤ (after p w (t+1)).workPos+1)] at hj
          exact ⟨t+1,Nat.le_refl _,by omega⟩

theorem clock_advance (p : Program) (w : Word) (t : Nat) (q : Fin p.states)
    (h : (after p w t).control = .inl q) :
    (after p w (t+1)).clock = (after p w t).clock+1 := by
  let c := after p w t
  change c.control = .inl q at h
  change (tick p w c).clock = c.clock+1
  cases ha : p.transition q (scanInput w c.inputPos) (c.tape c.workPos) <;>
    simp only [tick,h,ha,perform]

theorem live_clock (p : Program) (w : Word) (t : Nat) (q : Fin p.states)
    (h : (after p w t).control = .inl q) : (after p w t).clock = t := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    cases hc : (after p w t).control with
    | inl j => rw [clock_advance p w t j hc,ih j hc]
    | inr e =>
      have hf : after p w (Nat.succ t) = after p w t := terminal_fixed p w t 1 e hc
      rw [hf,hc] at h
      cases h

theorem observed_halt (p : Program) (w : Word) (fuel : Nat) (b : Bool)
    (h : (after p w fuel).control = .inr b) :
    ∃ t ≤ fuel, Halts p w b t (after p w fuel).peak := by
  induction fuel with
  | zero =>
    change (Sum.inl p.start : Sum (Fin p.states) Bool) = .inr b at h
    cases h
  | succ fuel ih =>
    cases hc : (after p w fuel).control with
    | inl q =>
      refine ⟨fuel+1,Nat.le_refl _,h,?_,rfl⟩
      rw [clock_advance p w fuel q hc,live_clock p w fuel q hc]
    | inr e =>
      have hf : after p w (Nat.succ fuel) = after p w fuel := terminal_fixed p w fuel 1 e hc
      rw [hf] at h
      obtain ⟨t,ht,stop⟩ := ih h
      exact ⟨t,by omega,by simpa only [hf] using stop⟩

theorem positive_time {p : Program} {w : Word} {b : Bool} {t s : Nat}
    (h : Halts p w b t s) : 0 < t := by
  cases t with
  | zero => have bad := h.1; cases bad
  | succ t => omega

theorem space_time {p : Program} {w : Word} {b : Bool} {t s : Nat}
    (h : Halts p w b t s) : 1 ≤ s ∧ s ≤ t+1 := by
  obtain ⟨_,ht,hs⟩ := h
  obtain ⟨_,hj,hp⟩ := after_within p w t
  constructor <;> omega

def inputWord (f : Sentence) : Word := Encoding.encodeFormula (Original.expand f)

def model : Model where
  Program := Program
  length := fun f => (inputWord f).length
  halts := fun p f => Halts p (inputWord f)

theorem original_word (A : Original.Syntax 0) :
    inputWord (Original.toCore A) = Encoding.encodeFormula A := by
  rw [inputWord,PsDerivations.Historical.originalRoundTrip]

theorem original_length (A : Original.Syntax 0) :
    model.length (Original.toCore A) = (Encoding.encodeFormula A).length :=
  congrArg List.length (original_word A)

theorem original_decode (A : Original.Syntax 0) :
    Encoding.decode 0 (inputWord (Original.toCore A)) = some A := by
  rw [original_word,Encoding.decode_encode]

def termOverhead {n : Nat} : Term n → Nat
  | .zero => 0
  | .var i => i.val+1
  | .succ t => termOverhead t
  | .add s t => termOverhead s + termOverhead t

def indexOverhead : {n : Nat} → Original.Syntax n → Nat
  | _, .eq s t => termOverhead s + termOverhead t
  | _, .neg a => indexOverhead a
  | _, .conj a b | _, .disj a b | _, .imp a b | _, .iff a b => indexOverhead a + indexOverhead b
  | _, .ex a | _, .all a => indexOverhead a

theorem index_length (i : Nat) : (Encoding.encodeIndex i).length = i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Encoding.encodeIndex,ih]

theorem term_length {n : Nat} (t : Term n) :
    (Encoding.encodeTerm t).length = t.symbolLength + termOverhead t := by
  induction t <;> simp_all [Encoding.encodeTerm, Term.symbolLength, termOverhead,index_length] <;> omega

theorem formula_length {n : Nat} (A : Original.Syntax n) :
    (Encoding.encodeFormula A).length = (Original.toCore A).symbolLength + indexOverhead A := by
  induction A <;> simp_all only [Encoding.encodeFormula, Original.toCore, Formula.symbolLength,
    Atom.symbolLength,indexOverhead,List.length_cons,List.length_append,term_length] <;> omega

theorem length_bridge (A : Original.Syntax 0) :
    model.length (Original.toCore A) = (Original.toCore A).symbolLength + indexOverhead A :=
  (original_length A).trans (formula_length A)

def TermFits {n : Nat} (B : Nat) : Term n → Prop
  | .zero => True
  | .var i => i.val+1 ≤ B
  | .succ t => TermFits B t
  | .add s t => TermFits B s ∧ TermFits B t

def Fits (B : Nat) : {n : Nat} → Original.Syntax n → Prop
  | _, .eq s t => TermFits B s ∧ TermFits B t
  | _, .neg a => Fits B a
  | _, .conj a b | _, .disj a b | _, .imp a b | _, .iff a b => Fits B a ∧ Fits B b
  | _, .ex a | _, .all a => Fits B a

theorem term_index_bound {n : Nat} (B : Nat) (t : Term n) (h : TermFits B t) :
    termOverhead t ≤ t.symbolLength*B := by
  induction t with
  | zero => simp [termOverhead]
  | var i => simpa only [TermFits,termOverhead,Term.symbolLength,one_mul] using h
  | succ t ih =>
    have ht := ih h
    simp only [termOverhead,Term.symbolLength,Nat.add_mul,one_mul]
    omega
  | add s t hs ht =>
    have hl := hs h.1
    have hr := ht h.2
    simp only [termOverhead,Term.symbolLength,Nat.add_mul,one_mul]
    omega

theorem formula_index_bound {n : Nat} (B : Nat) (A : Original.Syntax n) (h : Fits B A) :
    indexOverhead A ≤ (Original.toCore A).symbolLength*B := by
  induction A with
  | eq s t =>
    have hs := term_index_bound B s h.1
    have ht := term_index_bound B t h.2
    simp only [indexOverhead,Original.toCore,Formula.symbolLength,Atom.symbolLength,Nat.add_mul,one_mul]
    omega
  | neg a ih | ex a ih | all a ih =>
    have ha := ih h
    simp only [indexOverhead,Original.toCore,Formula.symbolLength,Nat.add_mul,one_mul]
    omega
  | conj a b ia ib | disj a b ia ib | imp a b ia ib | iff a b ia ib =>
    have ha := ia h.1
    have hb := ib h.2
    simp only [indexOverhead,Original.toCore,Formula.symbolLength,Nat.add_mul,one_mul]
    omega

theorem fixed_index_length (B : Nat) (A : Original.Syntax 0) (h : Fits B A) :
    (Original.toCore A).symbolLength ≤ model.length (Original.toCore A) ∧
      model.length (Original.toCore A) ≤ (Original.toCore A).symbolLength*(B+1) := by
  rw [length_bridge,Nat.mul_add,Nat.mul_one]
  have bound := formula_index_bound B A h
  constructor <;> omega

def CorrectOnSentences (p : Program) : Prop :=
  (∀ A : Original.Syntax 0, ∃ b t s, Halts p (Encoding.encodeFormula A) b t s) ∧
    ∀ (A : Original.Syntax 0) (b : Bool) (t s : Nat),
      Halts p (Encoding.encodeFormula A) b t s → (b = true ↔ Original.eval A emptyEnv)

theorem correct_iff (p : Program) : Correct model p ↔ CorrectOnSentences p := by
  constructor
  · rintro ⟨total,sound⟩
    constructor
    · intro A
      simpa only [model,original_word] using total (Original.toCore A)
    · intro A b t s h
      have hr : model.halts p (Original.toCore A) b t s := by
        simpa only [model,original_word] using h
      exact (sound _ _ _ _ hr).trans (Original.toCore_correct A emptyEnv)
  · rintro ⟨total,sound⟩
    constructor
    · intro f
      exact total (Original.expand f)
    · intro f b t s h
      exact (sound (Original.expand f) b t s h).trans (Original.expand_correct f emptyEnv)

/-- The essay's exact-length quantifiers, specialized to canonical sentence words. -/
def TimeLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ p : Program, CorrectOnSentences p →
    ∃ n₀ : Nat, ∀ n : Nat, n₀ < n →
      ∃ A : Original.Syntax 0, (Encoding.encodeFormula A).length = n ∧
        ∀ (b : Bool) (t s : Nat), Halts p (Encoding.encodeFormula A) b t s →
          doubleExp c n < (t : ℝ)

def SpaceUpper : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ p : Program, CorrectOnSentences p ∧
    ∀ A : Original.Syntax 0, ∃ (b : Bool) (t s : Nat),
      Halts p (Encoding.encodeFormula A) b t s ∧
        (s : ℝ) ≤ doubleExp c (Encoding.encodeFormula A).length

theorem lower_statement_iff : Theorem3Claim model ↔ TimeLower := by
  constructor
  · rintro ⟨c,hc,H⟩
    refine ⟨c,hc,?_⟩
    intro p hp
    obtain ⟨n₀,hh⟩ := H p ((correct_iff p).mpr hp)
    refine ⟨n₀,?_⟩
    intro n hn
    obtain ⟨f,hf,hr⟩ := hh n hn
    exact ⟨Original.expand f,hf,hr⟩
  · rintro ⟨c,hc,H⟩
    refine ⟨c,hc,?_⟩
    intro p hp
    obtain ⟨n₀,hh⟩ := H p ((correct_iff p).mp hp)
    refine ⟨n₀,?_⟩
    intro n hn
    obtain ⟨A,hA,hr⟩ := hh n hn
    refine ⟨Original.toCore A,(original_length A).trans hA,?_⟩
    intro b t s run
    apply hr b t s
    simpa only [model,original_word] using run

theorem upper_statement_iff : Theorem4Claim model ↔ SpaceUpper := by
  constructor
  · rintro ⟨c,hc,p,hp,H⟩
    refine ⟨c,hc,p,(correct_iff p).mp hp,?_⟩
    intro A
    simpa only [model,original_word] using H (Original.toCore A)
  · rintro ⟨c,hc,p,hp,H⟩
    exact ⟨c,hc,p,(correct_iff p).mpr hp,fun f => H (Original.expand f)⟩

def paddedTrue : (n k : Nat) → Original.Syntax n
  | _, 0 => .eq .zero .zero
  | n, k+1 => .all (paddedTrue (n+1) k)

theorem padding_length (n k : Nat) : (Encoding.encodeFormula (paddedTrue n k)).length = k+3 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [paddedTrue,Encoding.encodeFormula,List.length_cons,ih]

theorem padding_true (n k : Nat) (ρ : Env n) : Original.eval (paddedTrue n k) ρ := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => intro x; exact ih _ (push x ρ)

theorem attainable_lengths (L : Nat) (h : 3 ≤ L) :
    ∃ f : Sentence, model.length f = L ∧ TrueInN f := by
  let A := paddedTrue 0 (L-3)
  refine ⟨Original.toCore A,?_,(Original.toCore_correct A emptyEnv).mpr (padding_true _ _ _)⟩
  rw [original_length]
  change (Encoding.encodeFormula (paddedTrue 0 (L-3))).length = L
  rw [padding_length]
  omega

/-- Read a token per move, mark the work tape and advance both heads. Accept on the right marker. -/
def scanProgram : Program where
  states := 1
  start := 0
  transition := fun _ sym _ => match sym with
    | .rightEnd => .halt true
    | _ => .move 0 (some true) .right .right

theorem scanner_example :
    Halts scanProgram (Encoding.encodeFormula (paddedTrue 0 0)) true 5 5 := by
  exact ⟨rfl,rfl,rfl⟩

/-- Visit a blank neighbor, return to the marked cell and branch on its contents. -/
def revisitProgram : Program where
  states := 3
  start := 0
  transition := fun q _ sym =>
    if q.val = 0 then .move 1 (some true) .left .right
    else if q.val = 1 then .move 2 none .stay .left
    else .halt (sym == some true)

theorem revisit_example : Halts revisitProgram [] true 3 2 := by
  exact ⟨rfl,rfl,rfl⟩

end YuTong.Presburger.Complexity.TapeMachine
