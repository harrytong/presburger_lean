module

public import PresburgerPackedTick

/-! Exact power-of-two iteration inside a fixed work segment. Each level
chooses a midpoint and tests two selected pairs with one recursive occurrence.
The mask limit is passed unchanged to both halves. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick.PowerRun

def midEnv {n : Nat} (ρ : Env n) (z : Snapshot) : Env (n+5) :=
  push z.mask (push z.dataWord (push z.presence (push z.pos (push z.ctrl ρ))))

def exMid {n : Nat} (body : Original.Syntax (n+5)) : Original.Syntax n :=
  .ex (.ex (.ex (.ex (.ex body))))

theorem exMid_eval {n : Nat} (body : Original.Syntax (n+5)) (ρ : Env n) :
    Original.eval (exMid body) ρ ↔ ∃ z : Snapshot, Original.eval body (midEnv ρ z) := by
  constructor
  · rintro ⟨a,b,c,d,e,h⟩
    exact ⟨⟨a,b,c,d,e⟩,h⟩
  · rintro ⟨z,h⟩
    exact ⟨z.ctrl,z.pos,z.presence,z.dataWord,z.mask,h⟩

/-- Ten quantified fields above the inherited exclusive work-mask limit. -/
def allPairs {n : Nat} (body : Original.Syntax (n+11)) : Original.Syntax (n+1) :=
  .all (.all (.all (.all (.all (.all (.all (.all (.all (.all body)))))))))

theorem allPairs_eval {n : Nat} (body : Original.Syntax (n+11)) (ρ : Env n) (lim : Nat) :
    Original.eval (allPairs body) (push lim ρ) ↔
      ∀ u v : Snapshot, Original.eval body (args ρ lim u v) := by
  constructor
  · intro h u v
    exact h v.mask v.dataWord v.presence v.pos v.ctrl u.ctrl u.pos u.presence u.dataWord u.mask
  · intro h vm vd vp vi vc uc ui up ud um
    exact h ⟨uc,ui,up,ud,um⟩ ⟨vc,vi,vp,vd,vm⟩

/-- In the selector environment the queried pair occupies slots 0 through 9,
the midpoint occupies 11 through 15, and the original endpoints occupy 16 through 25. -/
def oldLeft (n : Nat) : Original.Syntax (n+27) :=
  .conj (.eq (slot 4) (slot 20)) (.conj (.eq (slot 3) (slot 19))
    (.conj (.conj (.eq (slot 2) (slot 18)) (.eq (slot 1) (slot 17))) (.eq (slot 0) (slot 16))))

def newLeft (n : Nat) : Original.Syntax (n+27) :=
  .conj (.eq (slot 5) (slot 15)) (.conj (.eq (slot 6) (slot 14))
    (.conj (.conj (.eq (slot 7) (slot 13)) (.eq (slot 8) (slot 12))) (.eq (slot 9) (slot 11))))

def oldRight (n : Nat) : Original.Syntax (n+27) :=
  .conj (.eq (slot 4) (slot 15)) (.conj (.eq (slot 3) (slot 14))
    (.conj (.conj (.eq (slot 2) (slot 13)) (.eq (slot 1) (slot 12))) (.eq (slot 0) (slot 11))))

def newRight (n : Nat) : Original.Syntax (n+27) :=
  .conj (.eq (slot 5) (slot 21)) (.conj (.eq (slot 6) (slot 22))
    (.conj (.conj (.eq (slot 7) (slot 23)) (.eq (slot 8) (slot 24))) (.eq (slot 9) (slot 25))))

def selector (n : Nat) : Original.Syntax (n+27) :=
  .disj (.conj (oldLeft n) (newLeft n)) (.conj (oldRight n) (newRight n))

theorem selector_eval {n : Nat} (ρ : Env n) (lim : Nat) (x y z u v : Snapshot) :
    Original.eval (selector n) (args (midEnv (args ρ lim x y) z) lim u v) ↔
      (u=x ∧ v=z) ∨ (u=z ∧ v=y) :=
  or_congr (and_congr (snapshot_eq x u) (snapshot_eq z v))
    (and_congr (snapshot_eq z u) (snapshot_eq y v))

def twoHalves (n : Nat) (body : Original.Syntax (n+27)) : Original.Syntax (n+11) :=
  exMid (bindAt (indexAt 15) (allPairs (.imp (selector n) body)))

theorem twoHalves_eval {n : Nat} (body : Original.Syntax (n+27)) (ρ : Env n)
    (lim : Nat) (x y : Snapshot) :
    Original.eval (twoHalves n body) (args ρ lim x y) ↔
      ∃ z : Snapshot,
        Original.eval body (args (midEnv (args ρ lim x y) z) lim x z) ∧
        Original.eval body (args (midEnv (args ρ lim x y) z) lim z y) := by
  simp only [twoHalves,exMid_eval,bindAt_eval,allPairs_eval]
  change (∃ z : Snapshot, ∀ u v : Snapshot,
    Original.eval (selector n) (args (midEnv (args ρ lim x y) z) lim u v) →
    Original.eval body (args (midEnv (args ρ lim x y) z) lim u v)) ↔ _
  constructor
  · rintro ⟨z,h⟩
    exact ⟨z,h x z ((selector_eval ρ lim x y z x z).mpr (Or.inl ⟨rfl,rfl⟩)),
      h z y ((selector_eval ρ lim x y z z y).mpr (Or.inr ⟨rfl,rfl⟩))⟩
  · rintro ⟨z,h₁,h₂⟩
    refine ⟨z,?_⟩
    intro u v hu
    rcases (selector_eval ρ lim x y z u v).mp hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h₁
    · exact h₂

def runFormula (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) :
    (d n : Nat) → Original.Syntax (n+11)
  | 0, n => formula p w k n
  | d+1, n => twoHalves n (runFormula p w k d (n+16))

theorem peak_mono (p : TapeMachine.Program) (w : TapeMachine.Word) {a b : Nat} (hab : a ≤ b) :
    (TapeMachine.after p w a).peak ≤ (TapeMachine.after p w b).peak := by
  obtain ⟨i,hi,he⟩ := TapeMachine.peak_witness p w a
  rw [← he]
  exact TapeMachine.head_below_peak p w b i (hi.trans hab)

theorem run_correct (p : TapeMachine.Program) (w : TapeMachine.Word) (k len : Nat) (hl : len ≤ radix k)
    (d : Nat) : ∀ (n t : Nat) (ρ : Env n) (y : Snapshot), (TapeMachine.after p w t).peak ≤ len →
    (Original.eval (runFormula p w k d n) (args ρ (2^len) (snapshot len (TapeMachine.after p w t)) y) ↔
      y=snapshot len (TapeMachine.after p w (t+2^d)) ∧ (TapeMachine.after p w (t+2^d)).peak ≤ len) := by
  induction d with
  | zero =>
    intro n t ρ y hstart
    have hpos := (TapeMachine.after_within p w t).2.1
    have hi : (TapeMachine.after p w t).workPos < len := by omega
    refine (formula_correct p w k len ρ (TapeMachine.after p w t) y hl hi).trans (and_congr Iff.rfl ?_)
    change (TapeMachine.after p w (t+1)).workPos < len ↔ (TapeMachine.after p w (t+1)).peak ≤ len
    rw [TapeMachine.peak_succ,max_le_iff]
    omega
  | succ d ih =>
    intro n t ρ y hstart
    have ht : t+2^(d+1) = (t+2^d)+2^d := by rw [pow_succ]; omega
    rw [runFormula,twoHalves_eval,ht]
    constructor
    · rintro ⟨z,hleft,hright⟩
      obtain ⟨hz,hmid⟩ := (ih (n+16) t _ z hstart).mp hleft
      subst z
      exact (ih (n+16) (t+2^d) _ y hmid).mp hright
    · rintro ⟨hy,hend⟩
      have hmid := (peak_mono p w (Nat.le_add_right (t+2^d) (2^d))).trans hend
      refine ⟨snapshot len (TapeMachine.after p w (t+2^d)),?_,?_⟩
      · exact (ih (n+16) t _ _ hstart).mpr ⟨rfl,hmid⟩
      · exact (ih (n+16) (t+2^d) _ y hmid).mpr ⟨hy,hend⟩

theorem selector_length (n : Nat) : (Encoding.encodeFormula (selector n)).length = 544 := by rfl

theorem twoHalves_length (n : Nat) (body : Original.Syntax (n+27)) :
    (Encoding.encodeFormula (twoHalves n body)).length = (Encoding.encodeFormula body).length+583 := by
  simp only [twoHalves,exMid,bindAt_length,indexAt,allPairs,Encoding.encodeFormula,
    List.length_cons,List.length_append,selector_length]
  omega

def tickBudget (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) : Nat :=
  3*p.states+128 + (p.states*48) * (1 + (2*p.states+15*w.length+19740*k+49415))

/-- Prove the iteration estimate on natural numbers before instantiating the formula length. -/
theorem iteration_length_bound (L : Nat → Nat → Nat) (B C : Nat)
    (base : ∀ n, L 0 n ≤ B)
    (step : ∀ d n, L (d+1) n = L d (n+16) + C) :
    ∀ d n, L d n ≤ B + C*d := by
  intro d
  induction d with
  | zero =>
    intro n
    simpa only [Nat.mul_zero,Nat.add_zero] using base n
  | succ d ih =>
    intro n
    calc
      L (d+1) n = L d (n+16) + C := step d n
      _ ≤ (B + C*d) + C := Nat.add_le_add_right (ih (n+16)) C
      _ = B + C*(d+1) := by rw [Nat.mul_succ,Nat.add_assoc]

theorem run_bound (p : TapeMachine.Program) (w : TapeMachine.Word) (k d : Nat) : ∀ n : Nat,
    (Encoding.encodeFormula (runFormula p w k d n)).length ≤ tickBudget p w k + 583*d := by
  refine iteration_length_bound
    (fun depth scope => (Encoding.encodeFormula (runFormula p w k depth scope)).length)
    (tickBudget p w k) 583 ?_ ?_ d
  · intro n
    rw [runFormula]
    exact formula_bound p w k n
  · intro depth n
    rw [runFormula]
    exact twoHalves_length n (runFormula p w k depth (n+16))

/-- Turn the endpoint test into a formula whose only required input is the mask limit. -/
def exPairs {n : Nat} (body : Original.Syntax (n+11)) : Original.Syntax (n+1) :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex body)))))))))

theorem exPairs_eval {n : Nat} (body : Original.Syntax (n+11)) (ρ : Env n) (lim : Nat) :
    Original.eval (exPairs body) (push lim ρ) ↔ ∃ u v : Snapshot, Original.eval body (args ρ lim u v) := by
  constructor
  · rintro ⟨vm,vd,vp,vi,vc,uc,ui,up,ud,um,h⟩
    exact ⟨⟨uc,ui,up,ud,um⟩,⟨vc,vi,vp,vd,vm⟩,h⟩
  · rintro ⟨u,v,h⟩
    exact ⟨v.mask,v.dataWord,v.presence,v.pos,v.ctrl,u.ctrl,u.pos,u.presence,u.dataWord,u.mask,h⟩

def blankStart (p : TapeMachine.Program) : Snapshot := ⟨p.start.val,0,0,0,1⟩

theorem pack_blank (len : Nat) : pack len (fun _ => false) = 0 := by
  induction len with
  | zero => rfl
  | succ len ih => simp [pack,ih]

theorem initial_view (p : TapeMachine.Program) (w : TapeMachine.Word) (len : Nat) :
    snapshot len (TapeMachine.after p w 0) = blankStart p := by
  change (Snapshot.mk p.start.val 0 (pack len (fun _ => false)) (pack len (fun _ => false)) 1) = _
  rw [pack_blank]; rfl

def endpoints (p : TapeMachine.Program) (b : Bool) (n : Nat) : Original.Syntax (n+11) :=
  .conj (.conj (.eq (slot 4) (Term.numeral p.start.val))
    (.conj (.eq (slot 3) .zero) (.conj (.conj (.eq (slot 2) .zero) (.eq (slot 1) .zero))
      (.eq (slot 0) (.succ .zero)))))
    (.eq (slot 5) (Term.numeral (controlCode (q:=p.states) (.inr b))))

theorem endpoints_eval {n : Nat} (p : TapeMachine.Program) (b : Bool) (ρ : Env n) (lim : Nat)
    (x y : Snapshot) : Original.eval (endpoints p b n) (args ρ lim x y) ↔
      x=blankStart p ∧ y.ctrl=controlCode (q:=p.states) (.inr b) := by
  simp only [endpoints,Original.eval,Term.eval_numeral]
  exact and_congr (snapshot_eq (blankStart p) x) Iff.rfl

def haltQuery (p : TapeMachine.Program) (w : TapeMachine.Word) (k d n : Nat) (b : Bool) :
    Original.Syntax (n+1) := exPairs (.conj (endpoints p b n) (runFormula p w k d n))

theorem terminal_code {q : Nat} (s : Sum (Fin q) Bool) (b : Bool) :
    controlCode s = controlCode (q:=q) (.inr b) ↔ s=.inr b := by
  cases s with
  | inl s =>
    have hs := s.isLt
    cases b <;> simp [controlCode] <;> omega
  | inr e => cases e <;> cases b <;> simp [controlCode]

theorem haltQuery_correct {n : Nat} (p : TapeMachine.Program) (w : TapeMachine.Word) (k len d : Nat)
    (b : Bool) (ρ : Env n) (hpos : 0 < len) (hl : len ≤ radix k) :
    Original.eval (haltQuery p w k d n b) (push (2^len) ρ) ↔
      ∃ t ≤ 2^d, ∃ space ≤ len, TapeMachine.Halts p w b t space := by
  have hs : (TapeMachine.after p w 0).peak ≤ len := hpos
  have hr (y : Snapshot) := run_correct p w k len hl d n 0 ρ y hs
  simp only [initial_view,Nat.zero_add] at hr
  simp only [haltQuery,exPairs_eval,Original.eval,endpoints_eval]
  constructor
  · rintro ⟨x,y,⟨hx,hc⟩,hy⟩
    subst x
    obtain ⟨he,hfit⟩ := (hr y).mp hy
    subst y
    have hh := (terminal_code (TapeMachine.after p w (2^d)).control b).mp hc
    obtain ⟨t,ht,hstop⟩ := TapeMachine.observed_halt p w (2^d) b hh
    exact ⟨t,ht,_,hfit,hstop⟩
  · rintro ⟨t,ht,s,hfit,hstop⟩
    have hc := hstop.1
    have he : t+(2^d-t) = 2^d := by omega
    have hfixed := TapeMachine.terminal_fixed p w t (2^d-t) b hc
    rw [he] at hfixed
    have hcode := (terminal_code (TapeMachine.after p w (2^d)).control b).mpr (by simpa only [hfixed] using hc)
    have hspace : (TapeMachine.after p w (2^d)).peak ≤ len := by
      rw [hfixed,hstop.2.2]
      exact hfit
    exact ⟨blankStart p,snapshot len (TapeMachine.after p w (2^d)),⟨rfl,hcode⟩,
      (hr _).mpr ⟨rfl,hspace⟩⟩

theorem endpoints_length (p : TapeMachine.Program) (b : Bool) (n : Nat) :
    (Encoding.encodeFormula (endpoints p b n)).length =
      45 + p.start.val + controlCode (q:=p.states) (.inr b) := by
  simp [endpoints,Encoding.encodeFormula,numeral_tokens,slot,Encoding.encodeTerm,
    TapeMachine.index_length,List.length_append]; omega

theorem haltQuery_bound (p : TapeMachine.Program) (w : TapeMachine.Word) (k d n : Nat) (b : Bool) :
    (Encoding.encodeFormula (haltQuery p w k d n b)).length ≤
      tickBudget p w k + 583*d + 2*p.states + 56 := by
  have hr := run_bound p w k d n
  have hs := p.start.isLt
  cases b <;> simp only [haltQuery,exPairs,Encoding.encodeFormula,List.length_cons,List.length_append,
    endpoints_length,controlCode] <;> omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick.PowerRun
