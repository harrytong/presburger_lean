module

public import PresburgerTapeBits

/-! Packed writes on the finite work-tape segment. The free variables encode
an old pair, a proposed new pair and the mask of the scanned cell. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write

def overwrite {α : Type} (f : Nat → α) (i : Nat) (v : α) (j : Nat) : α :=
  if j = i then v else f j

def weight (b : Bool) (mask : Nat) : Nat := if b then mask else 0

def Balance (before afterBit : Bool) (oldWord newWord mask : Nat) : Prop :=
  newWord + weight before mask = oldWord + weight afterBit mask

theorem weight_double (b : Bool) (m : Nat) : weight b (m*2) = 2*weight b m := by
  cases b <;> simp [weight,Nat.mul_comm]

theorem pack_overwrite (len : Nat) (f : Nat → Bool) (i : Nat) (v : Bool) (hi : i < len) :
    Balance (f i) v (pack len f) (pack len (overwrite f i v)) (2^i) := by
  induction len generalizing f i with
  | zero => omega
  | succ len ih =>
    cases i with
    | zero =>
      have tail : (fun j => overwrite f 0 v (j+1)) = (fun j => f (j+1)) := by
        funext j
        simp [overwrite]
      have head : overwrite f 0 v 0 = v := by simp [overwrite]
      simp only [Balance,pack,tail,head,pow_zero]
      cases v <;> cases h : f 0 <;> simp [weight] <;> omega
    | succ i =>
      let rest := fun j => f (j+1)
      have head : overwrite f (i+1) v 0 = f 0 := by simp [overwrite]
      have tail : (fun j => overwrite f (i+1) v (j+1)) = overwrite rest i v := by
        funext j
        simp [rest,overwrite]
      have h := ih rest i (by omega)
      change pack len (overwrite rest i v) + weight (f (i+1)) (2^i) =
        pack len rest + weight v (2^i) at h
      simp only [Balance,pack,tail,head,pow_succ,weight_double]
      dsimp only [rest] at h ⊢
      omega

def track (len : Nat) (observe : Option Bool → Bool) (t : Nat → Option Bool) : Nat :=
  pack len (fun j => observe (t j))

theorem track_balance (len : Nat) (observe : Option Bool → Bool) (t : Nat → Option Bool)
    (i : Nat) (a : Option Bool) (hi : i < len) :
    Balance (observe (t i)) (observe a) (track len observe t)
      (track len observe (overwrite t i a)) (2^i) := by
  have h : (fun j => observe (overwrite t i a j)) =
      overwrite (fun j => observe (t j)) i (observe a) := by
    funext j
    by_cases hj : j = i <;> simp [overwrite,hj]
  unfold track
  rw [h]
  exact pack_overwrite len _ i _ hi

theorem track_output (len : Nat) (observe : Option Bool → Bool) (t : Nat → Option Bool)
    (i : Nat) (a : Option Bool) (y : Nat) (hi : i < len) :
    Balance (observe (t i)) (observe a) (track len observe t) y (2^i) ↔
      y = track len observe (overwrite t i a) := by
  have h := track_balance len observe t i a hi
  constructor
  · intro hy
    unfold Balance at h hy
    omega
  · rintro rfl
    exact h

/-- Equal bits preserve a track. A change adds or removes one mask. -/
def trackDelta {s : Nat} (before afterBit : Bool) (oldWord newWord mask : Term s) : Original.Syntax s :=
  match before, afterBit with
  | false, true => .eq newWord (.add oldWord mask)
  | true, false => .eq (.add newWord mask) oldWord
  | _, _ => .eq newWord oldWord

theorem delta_correct {s : Nat} (b v : Bool) (x y m : Term s) (ρ : Env s) :
    Original.eval (trackDelta b v x y m) ρ ↔ Balance b v (x.eval ρ) (y.eval ρ) (m.eval ρ) := by
  cases b <;> cases v <;> simp [trackDelta,Original.eval,Term.eval,Balance,weight]

theorem delta_length {s : Nat} (b v : Bool) (i j m : Fin s) :
    (Encoding.encodeFormula (trackDelta b v (.var i) (.var j) (.var m))).length =
      i.val+j.val+5+(if b = v then 0 else m.val+3) := by
  cases b <;> cases v <;> simp [trackDelta,Encoding.encodeFormula,Encoding.encodeTerm,
    TapeMachine.index_length,List.length_append] <;> omega

/-- Inner slots 0..4 are mask, old data, old occupancy, new data, new occupancy. -/
def guarded (k n : Nat) (before afterSymbol : Option Bool) : Original.Syntax (n+5) :=
  .conj (symbolFormula k (n+2) before)
    (.conj (trackDelta (occupied before) (occupied afterSymbol) (slot 2) (slot 4) (slot 0))
      (trackDelta (payload before) (payload afterSymbol) (slot 1) (slot 3) (slot 0)))

def writeEnv {n : Nat} (ρ : Env n) (p d m p' d' : Nat) : Env (n+5) :=
  push m (push d (push p (push d' (push p' ρ))))

theorem guarded_eval (k n : Nat) (ρ : Env n) (p d m p' d' : Nat) (b v : Option Bool) :
    Original.eval (guarded k n b v) (writeEnv ρ p d m p' d') ↔
      Original.eval (symbolFormula k (n+2) b) (writeEnv ρ p d m p' d') ∧
      Balance (occupied b) (occupied v) p p' m ∧ Balance (payload b) (payload v) d d' m := by
  let e : Env (n+5) := writeEnv ρ p d m p' d'
  have hMask : (slot (s:=n+5) 0 (by omega)).eval e = m := rfl
  have hOldData : (slot (s:=n+5) 1 (by omega)).eval e = d := rfl
  have hOldPresent : (slot (s:=n+5) 2 (by omega)).eval e = p := rfl
  have hNewData : (slot (s:=n+5) 3 (by omega)).eval e = d' := rfl
  have hNewPresent : (slot (s:=n+5) 4 (by omega)).eval e = p' := rfl
  change Original.eval (guarded k n b v) e ↔
    Original.eval (symbolFormula k (n+2) b) e ∧
    Balance (occupied b) (occupied v) p p' m ∧ Balance (payload b) (payload v) d d' m
  simp only [guarded, Original.eval, delta_correct,
    hMask, hOldData, hOldPresent, hNewData, hNewPresent]

theorem guarded_length (k n : Nat) (b v : Option Bool) :
    (Encoding.encodeFormula (guarded k n b v)).length =
      (Encoding.encodeFormula (symbolFormula k (n+2) b)).length + 22 +
      (if occupied b = occupied v then 0 else 3) + (if payload b = payload v then 0 else 3) := by
  simp [guarded,slot,Encoding.encodeFormula,delta_length,List.length_append]; omega

/-- Fixing the old symbol models a transition branch that has already scanned it. -/
theorem guarded_correct (k n len : Nat) (ρ : Env n) (t : Nat → Option Bool) (i : Nat)
    (hlen : len ≤ radix k) (hi : i < len) (b v : Option Bool) (p' d' : Nat) :
    Original.eval (guarded k n b v)
      (writeEnv ρ (track len occupied t) (track len payload t) (2^i) p' d') ↔
      t i = b ∧ p' = track len occupied (overwrite t i v) ∧ d' = track len payload (overwrite t i v) := by
  have hr := symbol_correct k (n+2) len (push d' (push p' ρ)) t i hlen hi b
  refine (guarded_eval k n ρ (track len occupied t) (track len payload t)
    (2^i) p' d' b v).trans ?_
  refine (and_congr hr Iff.rfl).trans ?_
  constructor
  · rintro ⟨hb,hp,hd⟩
    subst b
    exact ⟨rfl,(track_output len occupied t i v p' hi).mp hp,
      (track_output len payload t i v d' hi).mp hd⟩
  · rintro ⟨hb,hp,hd⟩
    subst b
    exact ⟨rfl,(track_output len occupied t i v p' hi).mpr hp,
      (track_output len payload t i v d' hi).mpr hd⟩

/-- The machine supplies a new symbol. The formula determines the old one itself. -/
def writeFormula (k n : Nat) (v : Option Bool) : Original.Syntax (n+5) :=
  .disj (guarded k n none v)
    (.disj (guarded k n (some false) v) (guarded k n (some true) v))

theorem write_correct (k n len : Nat) (ρ : Env n) (t : Nat → Option Bool) (i : Nat)
    (hlen : len ≤ radix k) (hi : i < len) (v : Option Bool) (p' d' : Nat) :
    Original.eval (writeFormula k n v)
      (writeEnv ρ (track len occupied t) (track len payload t) (2^i) p' d') ↔
      p' = track len occupied (overwrite t i v) ∧ d' = track len payload (overwrite t i v) := by
  have h := fun b => guarded_correct k n len ρ t i hlen hi b v p' d'
  refine (or_congr (h none) (or_congr (h (some false)) (h (some true)))).trans ?_
  constructor
  · rintro (⟨_,h'⟩ | ⟨_,h'⟩ | ⟨_,h'⟩) <;> exact h'
  · intro hout
    have casesAt : t i = none ∨ t i = some false ∨ t i = some true := by
      cases t i with
      | none => simp
      | some b => cases b <;> simp
    rcases casesAt with hb | hb | hb
    · exact Or.inl ⟨hb,hout⟩
    · exact Or.inr (Or.inl ⟨hb,hout⟩)
    · exact Or.inr (Or.inr ⟨hb,hout⟩)

theorem write_length (k n : Nat) (v : Option Bool) :
    (Encoding.encodeFormula (writeFormula k n v)).length =
      14100*k + (if v = some false then 35021 else 35024) := by
  cases v with
  | none =>
    simp [writeFormula,Encoding.encodeFormula,guarded_length,symbol_length,
      occupied,payload,List.length_append]; omega
  | some b =>
    cases b <;> simp [writeFormula,Encoding.encodeFormula,guarded_length,symbol_length,
      occupied,payload,List.length_append] <;> omega

theorem perform_write_correct (k n len q : Nat) (ρ : Env n) (w : TapeMachine.Word)
    (c : TapeMachine.Config q) (next : Fin q) (v : Option Bool) (di dw : TapeMachine.Motion)
    (hlen : len ≤ radix k) (hi : c.workPos < len) (p' d' : Nat) :
    let out := TapeMachine.perform w c (.move next v di dw)
    Original.eval (writeFormula k n v)
      (writeEnv ρ (track len occupied c.tape) (track len payload c.tape) (2^c.workPos) p' d') ↔
      p' = track len occupied out.tape ∧ d' = track len payload out.tape :=
  write_correct k n len ρ c.tape c.workPos hlen hi v p' d'

theorem read_after_write (k n len : Nat) (ρ : Env n) (t : Nat → Option Bool) (i j : Nat)
    (hlen : len ≤ radix k) (hi : i < len) (hj : j < len) (v a : Option Bool) (p' d' : Nat)
    (h : Original.eval (writeFormula k n v)
      (writeEnv ρ (track len occupied t) (track len payload t) (2^i) p' d')) :
    Original.eval (symbolFormula k n a) (push (2^j) (push d' (push p' ρ))) ↔
      (if j = i then v else t j) = a := by
  obtain ⟨hp,hd⟩ := (write_correct k n len ρ t i hlen hi v p' d').mp h
  subst p'
  subst d'
  exact symbol_correct k n len ρ (overwrite t i v) j hlen hj a

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write
