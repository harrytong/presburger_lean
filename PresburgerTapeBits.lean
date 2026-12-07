module

public import PresburgerProductCapacity

/-! Bit and work-symbol queries for bounded tape segments. The address argument
is a binary place value. Both tracks are quantified natural numbers in the
original language. The tape length and the position in the correctness theorem
are metatheoretic parameters. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits

def productAt {s : Nat} (k : Nat) (i j l : Fin s) : Original.Syntax s :=
  plug (formula (k+2) s) i j l

theorem productAt_correct {s : Nat} (k : Nat) (i j l : Fin s) (ρ : Env s) :
    Original.eval (productAt k i j l) ρ ↔
      ρ i < primeLCM (radix (k+2)) ∧ ρ j < primeLCM (radix (k+2)) ∧
      ρ l < primeLCM (radix (k+2)) ∧ ρ i * ρ j = ρ l :=
  plug_correct _ i j l ρ _ (formula_correct (k+2) s ρ)

/-- In the inner scope the slots are r, t, q, h, mask, word.
A set bit has an odd quotient q=2h+1 and word=r+mask*q, r < mask. -/
def bitFormula (k n : Nat) : Original.Syntax (n+2) :=
  let body : Original.Syntax (n+6) :=
    .conj (.eq (slot 2) (.succ (.add (slot 3) (slot 3))))
      (.conj (Original.less (slot 0) (slot 4))
        (.conj (productAt k (indexAt 4) (indexAt 2) (indexAt 1))
          (.eq (slot 5) (.add (slot 0) (slot 1)))))
  .ex (.ex (.ex (.ex body)))

theorem odd_quotient (g w m : Nat) (hw : w < g) (hm : m < g) (hpos : 0 < m) :
    (∃ h q t r : Nat, q=(h+h)+1 ∧ r < m ∧
      (m < g ∧ q < g ∧ t < g ∧ m*q=t) ∧ w=r+t) ↔ (w / m) % 2 = 1 := by
  constructor
  · rintro ⟨h,q,t,r,hq,hr,⟨_,_,_,ht⟩,he⟩
    have hd : w / m = q := by
      rw [he,← ht,Nat.add_mul_div_left r q hpos,Nat.div_eq_of_lt hr,Nat.zero_add]
    omega
  · intro hbit
    have hq : w/m < g := lt_of_le_of_lt (Nat.div_le_self w m) hw
    have he := Nat.mod_add_div w m
    refine ⟨w/m/2,w/m,m*(w/m),w%m,?_,Nat.mod_lt w hpos,⟨hm,hq,?_,rfl⟩,he.symm⟩
    · omega
    · omega

theorem bit_correct (k n : Nat) (ρ : Env n) (w m : Nat)
    (hw : w < primeLCM (radix (k+2))) (hm : m < primeLCM (radix (k+2))) (hpos : 0 < m) :
    Original.eval (bitFormula k n) (push m (push w ρ)) ↔ (w / m) % 2 = 1 := by
  simp only [bitFormula,Original.eval,Original.less_correct,productAt_correct]
  exact odd_quotient _ w m hw hm hpos

theorem bit_length (k n : Nat) :
    (Encoding.encodeFormula (bitFormula k n)).length = 2820*k+6976 := by
  simp [bitFormula,productAt,plug_length,Capacity.capacity_length,Original.less,
    Original.liftTerm,Term.rename,slot,indexAt,Encoding.encodeFormula,Encoding.encodeTerm,
    TapeMachine.index_length,List.length_append]; omega

/-- The low m bits of an arbitrary Boolean track, with position zero least significant. -/
def pack : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | m+1, f => (if f 0 then 1 else 0) + 2 * pack m (fun j => f (j+1))

theorem pack_lt (m : Nat) (f : Nat → Bool) : pack m f < 2^m := by
  induction m generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    have h := ih (fun j => f (j+1))
    cases hbit : f 0 <;> simp [pack,hbit,pow_succ] <;> omega

theorem pack_digit (m : Nat) (f : Nat → Bool) (i : Nat) (hi : i < m) :
    pack m f / 2^i % 2 = 1 ↔ f i = true := by
  induction m generalizing f i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero =>
      cases h : f 0 <;> simp [pack,h]
    | succ i =>
      have half : pack (m+1) f / 2 = pack m (fun j => f (j+1)) := by
        cases h : f 0 <;> simp [pack,h]; omega
      rw [show (2:Nat)^(i+1)=2*2^i by rw [pow_succ,Nat.mul_comm],
        ← Nat.div_div_eq_div_mul,half]
      exact ih (fun j => f (j+1)) i (by omega)

theorem limit_le_modulus (k : Nat) : 2^(radix k) ≤ primeLCM (radix (k+2)) := by
  have he : radix k ≤ 2*radix k := by omega
  exact (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) he).trans (Capacity.modulus_lower k)

theorem track_correct (k n len : Nat) (ρ : Env n) (f : Nat → Bool) (i : Nat)
    (hlen : len ≤ radix k) (hi : i < len) :
    Original.eval (bitFormula k n) (push (2^i) (push (pack len f) ρ)) ↔ f i = true := by
  have hwidth : (2:Nat)^len ≤ 2^(radix k) := Nat.pow_le_pow_right (by decide) hlen
  have hlim := hwidth.trans (limit_le_modulus k)
  have ha : (2:Nat)^i < 2^len := Nat.pow_lt_pow_right (by decide) hi
  exact (bit_correct k n ρ _ _ (lt_of_lt_of_le (pack_lt len f) hlim)
    (lt_of_lt_of_le ha hlim) (by positivity)).trans (pack_digit len f i hi)

/-- Use a common query formula on any two slots of the ambient scope. -/
def bitAtSlots {s : Nat} (k : Nat) (u m : Fin s) : Original.Syntax s :=
  .ex (.ex (.conj (.eq (slot 1) (.var u.succ.succ))
    (.conj (.eq (slot 0) (.var m.succ.succ)) (bitFormula k s))))

theorem bitAtSlots_correct {s : Nat} (k : Nat) (u m : Fin s) (ρ : Env s) :
    Original.eval (bitAtSlots k u m) ρ ↔
      Original.eval (bitFormula k s) (push (ρ m) (push (ρ u) ρ)) := by
  change (∃ a b : Nat, a=ρ u ∧ b=ρ m ∧
    Original.eval (bitFormula k s) (push b (push a ρ))) ↔ _
  constructor
  · rintro ⟨a,b,rfl,rfl,h⟩
    exact h
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem bitAtSlots_length {s : Nat} (k : Nat) (u m : Fin s) :
    (Encoding.encodeFormula (bitAtSlots k u m)).length = 2820*k+6976+19+u.val+m.val := by
  simp [bitAtSlots,bit_length,Encoding.encodeFormula,Encoding.encodeTerm,slot,
    TapeMachine.index_length,Fin.val_succ,List.length_append]; omega

def occupied (a : Option Bool) : Bool := a.isSome

def payload (a : Option Bool) : Bool := a.getD false

/-- Free slots, from outermost to innermost, are occupied track, data track, mask. -/
def symbolFormula (k n : Nat) (a : Option Bool) : Original.Syntax (n+3) :=
  let present := bitAtSlots (s:=n+3) k (indexAt 2) (indexAt 0)
  let data := bitFormula k (n+1)
  match a with
  | none => .neg present
  | some false => .conj present (.neg data)
  | some true => .conj present data

theorem symbol_length (k n : Nat) (a : Option Bool) :
    (Encoding.encodeFormula (symbolFormula k n a)).length =
      match a with
      | none => 2820*k+6998
      | some false => 5640*k+13975
      | some true => 5640*k+13974 := by
  cases a with
  | none => simp [symbolFormula,Encoding.encodeFormula,bitAtSlots_length,indexAt]
  | some a =>
    cases a <;> simp [symbolFormula,Encoding.encodeFormula,bitAtSlots_length,
      indexAt,bit_length,List.length_append] <;> omega

/-- The truth conditions of the three symbol queries, parameterized by
the results of the two bit queries. -/
def symbolTest (present data : Prop) : Option Bool → Prop
  | none => ¬ present
  | some false => present ∧ ¬ data
  | some true => present ∧ data

theorem symbol_eval (k n : Nat) (env : Env (n+3)) (a : Option Bool) :
    Original.eval (symbolFormula k n a) env ↔
      symbolTest (Original.eval (bitAtSlots (s:=n+3) k (indexAt 2) (indexAt 0)) env)
        (Original.eval (bitFormula k (n+1)) env) a := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

theorem symbolTest_correct (present data : Prop) (actual query : Option Bool)
    (hp : present ↔ occupied actual = true) (hd : data ↔ payload actual = true) :
    symbolTest present data query ↔ actual = query := by
  rw [propext hp, propext hd]
  cases actual with
  | none =>
    cases query with
    | none => simp [symbolTest, occupied]
    | some v => cases v <;> simp [symbolTest, occupied, payload]
  | some b =>
    cases query with
    | none => cases b <;> simp [symbolTest, occupied]
    | some v => cases b <;> cases v <;> simp [symbolTest, occupied, payload]

theorem symbol_correct (k n len : Nat) (ρ : Env n) (tape : Nat → Option Bool)
    (i : Nat) (hlen : len ≤ radix k) (hi : i < len) (a : Option Bool) :
    let p := pack len (fun j => occupied (tape j))
    let d := pack len (fun j => payload (tape j))
    Original.eval (symbolFormula k n a) (push (2^i) (push d (push p ρ))) ↔ tape i=a := by
  let p := pack len (fun j => occupied (tape j))
  let d := pack len (fun j => payload (tape j))
  let env : Env (n+3) := push (2^i) (push d (push p ρ))
  have hp : Original.eval (bitAtSlots (s:=n+3) k (indexAt 2) (indexAt 0)) env ↔
      occupied (tape i) = true := by
    refine (bitAtSlots_correct (s:=n+3) k (indexAt 2) (indexAt 0) env).trans ?_
    have hmask : env (indexAt 0) = 2^i := rfl
    have hword : env (indexAt 2) = p := rfl
    rw [hmask, hword]
    exact track_correct k (n+3) len env (fun j => occupied (tape j)) i hlen hi
  have hd : Original.eval (bitFormula k (n+1)) env ↔ payload (tape i) = true :=
    track_correct k (n+1) len (push p ρ) (fun j => payload (tape j)) i hlen hi
  exact (symbol_eval k n env a).trans
    (symbolTest_correct _ _ (tape i) a hp hd)

/-- One pair of packed integers answers every valid work-symbol query for a
configuration, including queries for a blank or for an explicitly stored zero. -/
theorem config_tape_queries (k n q : Nat) (c : TapeMachine.Config q) (ρ : Env n) :
    ∃ p d : Nat, p < 2^(radix k) ∧ d < 2^(radix k) ∧
      ∀ i : Nat, i < radix k → ∀ a : Option Bool,
        (Original.eval (symbolFormula k n a) (push (2^i) (push d (push p ρ))) ↔ c.tape i=a) := by
  refine ⟨pack (radix k) (fun j => occupied (c.tape j)),
    pack (radix k) (fun j => payload (c.tape j)),pack_lt _ _,pack_lt _ _,?_⟩
  intro i hi a
  exact symbol_correct k n (radix k) ρ c.tape i (le_refl _) hi a

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits
