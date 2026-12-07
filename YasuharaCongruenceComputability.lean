module

public import YasuharaStep2Computability
public import YasuharaStep3

/-!
Primitive recursiveness of the existing Step 3 congruence solver.
A finite-state loop simulates reducePair exactly for every fuel, including
insufficient fuel and zero coefficients/modulus. Solving uses the original
product modulus, supplied coefficient-sum fuel, and bounded residue test.
This module does not classify the Step 3 bound-normalization pipeline.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaCongruence

abbrev ConstraintFields := PositiveCoefficient × PositiveCoefficient × ℕ

def constraintEquiv : Yasuhara.Step3.Constraint ≃ ConstraintFields where
  toFun c := (⟨c.coefficient, c.coefficient_pos⟩, ⟨c.modulus, c.modulus_pos⟩, c.residue)
  invFun p := ⟨p.1.val, p.1.property, p.2.1.val, p.2.1.property, p.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨⟨k, hk⟩, ⟨N, hN⟩, m⟩; rfl

instance constraintPrimcodable : Primcodable Yasuhara.Step3.Constraint :=
  Primcodable.ofEquiv ConstraintFields constraintEquiv

theorem constraint_fields_primrec : Primrec constraintEquiv := Primrec.of_equiv

theorem constraint_fromFields_primrec : Primrec constraintEquiv.symm := Primrec.of_equiv_symm

theorem coefficient_primrec : Primrec Yasuhara.Step3.Constraint.coefficient :=
  positiveCoefficient_value_primrec.comp (Primrec.fst.comp constraint_fields_primrec)

theorem modulus_primrec : Primrec Yasuhara.Step3.Constraint.modulus :=
  positiveCoefficient_value_primrec.comp (Primrec.fst.comp (Primrec.snd.comp constraint_fields_primrec))

theorem residue_primrec : Primrec Yasuhara.Step3.Constraint.residue :=
  Primrec.snd.comp (Primrec.snd.comp constraint_fields_primrec)

/-- Four unvalidated natural fields: the two coefficient/residue pairs. -/
abbrev Raw := ℕ × ℕ × ℕ × ℕ
abbrev Parameters := ℕ × Raw
abbrev State := Raw ⊕ Option (ℕ × ℕ)

/-- Terminal states retain the exact raw result, including failure. -/
def tickRaw (N : ℕ) (p : Raw) : State :=
  if p.1 = 0 then
    .inr (if Cong N 0 p.2.1 then some (p.2.2.1, p.2.2.2) else none)
  else if p.2.2.1 = 0 then
    .inr (if Cong N 0 p.2.2.2 then some (p.1, p.2.1) else none)
  else if p.2.2.1 ≤ p.1 then
    .inl (p.1 - p.2.2.1, p.2.1 + (N - 1) * p.2.2.2, p.2.2.1, p.2.2.2)
  else .inl (p.1, p.2.1, p.2.2.1 - p.1, p.2.2.2 + (N - 1) * p.2.1)

def tick (N : ℕ) : State → State
  | .inl p => tickRaw N p
  | .inr r => .inr r

def result : State → Option (ℕ × ℕ)
  | .inl _ => none
  | .inr r => r

def run (p : ℕ × State) (fuel : ℕ) : State :=
  Nat.rec p.2 (fun _ st => tick p.1 st) fuel

theorem run_zero (N : ℕ) (st : State) : run (N, st) 0 = st := rfl

theorem run_succ (N : ℕ) (st : State) (fuel : ℕ) :
    run (N, st) (fuel + 1) = tick N (run (N, st) fuel) := rfl

theorem run_shift (N : ℕ) (st : State) (fuel : ℕ) :
    run (N, st) (fuel + 1) = run (N, tick N st) fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => rw [run_succ, ih, run_succ]

theorem run_terminal (N fuel : ℕ) (r : Option (ℕ × ℕ)) :
    run (N, .inr r) fuel = .inr r := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => rw [run_succ, ih]; rfl

/-- Exact equality does not require a positive modulus or sufficient fuel. -/
theorem run_reducePair (fuel N a r b s : ℕ) :
    result (run (N, .inl (a, r, b, s)) fuel) = Yasuhara.Step3.reducePair fuel N a r b s := by
  induction fuel generalizing a r b s with
  | zero => rfl
  | succ fuel ih =>
    rw [run_shift]
    by_cases ha : a = 0
    · subst a
      by_cases hr : Cong N 0 r <;>
        simp [tick, tickRaw, hr, run_terminal, result, Yasuhara.Step3.reducePair]
    · by_cases hb : b = 0
      · subst b
        by_cases hs : Cong N 0 s <;>
          simp [tick, tickRaw, ha, hs, run_terminal, result, Yasuhara.Step3.reducePair]
      · by_cases hab : b ≤ a
        · simpa only [tick, tickRaw, ha, hb, hab, ite_false, ite_true, Yasuhara.Step3.reducePair] using
            ih (a - b) (r + (N - 1) * s) b s
        · simpa only [tick, tickRaw, ha, hb, hab, ite_false, ite_true, Yasuhara.Step3.reducePair] using
            ih a r (b - a) (s + (N - 1) * r)

theorem tickRaw_primrec : Primrec₂ tickRaw := by
  have hN : Primrec (fun p : Parameters => p.1) := Primrec.fst
  have ha : Primrec (fun p : Parameters => p.2.1) := Primrec.fst.comp Primrec.snd
  have hr : Primrec (fun p : Parameters => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec (fun p : Parameters => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hs : Primrec (fun p : Parameters => p.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hcr : PrimrecPred (fun p : Parameters => Cong p.1 0 p.2.2.1) :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.const 0) hN) (Primrec.nat_mod.comp hr hN)
  have hcs : PrimrecPred (fun p : Parameters => Cong p.1 0 p.2.2.2.2) :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.const 0) hN) (Primrec.nat_mod.comp hs hN)
  have hleft : Primrec (fun p : Parameters =>
      (Sum.inr (if Cong p.1 0 p.2.2.1 then some (p.2.2.2.1, p.2.2.2.2) else none) : State)) :=
    sumRight_primrec.comp (Primrec.ite hcr (Primrec.option_some.comp (hb.pair hs)) (Primrec.const none))
  have hright : Primrec (fun p : Parameters =>
      (Sum.inr (if Cong p.1 0 p.2.2.2.2 then some (p.2.1, p.2.2.1) else none) : State)) :=
    sumRight_primrec.comp (Primrec.ite hcs (Primrec.option_some.comp (ha.pair hr)) (Primrec.const none))
  have hNm : Primrec (fun p : Parameters => p.1 - 1) := Primrec.nat_sub.comp hN (Primrec.const 1)
  have hu : Primrec (fun p : Parameters => (Sum.inl
      (p.2.1 - p.2.2.2.1, p.2.2.1 + (p.1 - 1) * p.2.2.2.2, p.2.2.2.1, p.2.2.2.2) : State)) :=
    sumLeft_primrec.comp ((Primrec.nat_sub.comp ha hb).pair
      ((Primrec.nat_add.comp hr (Primrec.nat_mul.comp hNm hs)).pair (hb.pair hs)))
  have hl : Primrec (fun p : Parameters => (Sum.inl
      (p.2.1, p.2.2.1, p.2.2.2.1 - p.2.1, p.2.2.2.2 + (p.1 - 1) * p.2.2.1) : State)) :=
    sumLeft_primrec.comp (ha.pair (hr.pair
      ((Primrec.nat_sub.comp hb ha).pair (Primrec.nat_add.comp hs (Primrec.nat_mul.comp hNm hr)))))
  exact Primrec.ite (Primrec.eq.comp ha (Primrec.const 0)) hleft
    (Primrec.ite (Primrec.eq.comp hb (Primrec.const 0)) hright
      (Primrec.ite (Primrec.nat_le.comp hb ha) hu hl))

theorem tick_primrec : Primrec₂ tick := by
  have hl : Primrec₂ (fun (p : ℕ × State) (r : Raw) => tickRaw p.1 r) :=
    tickRaw_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hr : Primrec₂ (fun (_ : ℕ × State) (r : Option (ℕ × ℕ)) => (Sum.inr r : State)) :=
    sumRight_primrec.comp Primrec.snd
  have h := sumCase_primrec _ _ _ Primrec.snd hl hr
  exact Primrec.of_eq h (fun p => by rcases p with ⟨N, st⟩; cases st <;> rfl)

theorem result_primrec : Primrec result := by
  have hl : Primrec₂ (fun (_ : State) (_ : Raw) => (none : Option (ℕ × ℕ))) := Primrec.const none
  have hr : Primrec₂ (fun (_ : State) (r : Option (ℕ × ℕ)) => r) := Primrec.snd
  have h := sumCase_primrec _ _ _ Primrec.id hl hr
  exact Primrec.of_eq h (fun st => by cases st <;> rfl)

theorem run_primrec : Primrec₂ run := by
  have hs : Primrec₂ (fun (p : ℕ × State) (r : ℕ × State) => tick p.1 r.2) :=
    tick_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec Primrec.snd hs

/-- Joint classification: modulus, coefficients, residues, and fuel are inputs. -/
theorem reducePair_primrec : Primrec₂ (fun (p : Parameters) fuel =>
    Yasuhara.Step3.reducePair fuel p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hi : Primrec (fun p : Parameters × ℕ => (p.1.1, (Sum.inl p.1.2 : State))) :=
    (Primrec.fst.comp Primrec.fst).pair (sumLeft_primrec.comp (Primrec.snd.comp Primrec.fst))
  have h := result_primrec.comp (run_primrec.comp hi Primrec.snd)
  exact Primrec.of_eq h (fun p => run_reducePair p.2 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)

abbrev SolvabilityFields := ℕ × ℕ × ℕ

def solvableFold (p : SolvabilityFields) (xs : List ℕ) : Bool :=
  xs.foldr (fun x acc => if Cong p.1 (p.2.1 * x) p.2.2 then true else acc) false

theorem solvableFold_eq (p : SolvabilityFields) (xs : List ℕ) :
    solvableFold p xs = xs.any (fun x => decide (Cong p.1 (p.2.1 * x) p.2.2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : Cong p.1 (p.2.1 * x) p.2.2
    · simp [solvableFold, h]
    · simpa [solvableFold, h] using ih

theorem solvableFold_primrec : Primrec₂ solvableFold := by
  have hN : Primrec (fun p : (SolvabilityFields × List ℕ) × (ℕ × Bool) => p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hk : Primrec (fun p : (SolvabilityFields × List ℕ) × (ℕ × Bool) => p.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hm : Primrec (fun p : (SolvabilityFields × List ℕ) × (ℕ × Bool) => p.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hc : PrimrecPred (fun p : (SolvabilityFields × List ℕ) × (ℕ × Bool) =>
      Cong p.1.1.1 (p.1.1.2.1 * p.2.1) p.1.1.2.2) :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_mul.comp hk (Primrec.fst.comp Primrec.snd)) hN)
      (Primrec.nat_mod.comp hm hN)
  have hs : Primrec₂ (fun (p : SolvabilityFields × List ℕ) (r : ℕ × Bool) =>
      if Cong p.1.1 (p.1.2.1 * r.1) p.1.2.2 then true else r.2) :=
    Primrec.ite hc (Primrec.const true) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const false) hs

theorem solvable_primrec : Primrec (fun p : SolvabilityFields => Yasuhara.Step3.solvable p.1 p.2.1 p.2.2) := by
  have h := solvableFold_primrec.comp Primrec.id (Primrec.list_range.comp Primrec.fst)
  exact Primrec.of_eq h (fun p => solvableFold_eq p (List.range p.1))

/-- Total constructor on the nonzero branch; zero is dispatched separately. -/
def finishValue (N : PositiveCoefficient) (p : ℕ × ℕ) : Option Yasuhara.Step3.Constraint :=
  if p.1 = 0 then if Cong N.val 0 p.2 then some Yasuhara.Step3.Constraint.unitConstraint else none
  else if Yasuhara.Step3.solvable N.val p.1 p.2 then
    some (constraintEquiv.symm (positiveGap 0 p.1, N, p.2 % N.val))
  else none

theorem finishValue_eq (N : PositiveCoefficient) (p : ℕ × ℕ) :
    finishValue N p = Yasuhara.Step3.finish N.val N.property (some p) := by
  rcases p with ⟨k, m⟩
  cases k with
  | zero => simp [finishValue, Yasuhara.Step3.finish]
  | succ k =>
    have hg := positiveGap_value 0 (k + 1) (Nat.zero_lt_succ k)
    simp [finishValue, Yasuhara.Step3.finish, constraintEquiv, hg]

theorem finishValue_primrec : Primrec₂ finishValue := by
  have hN : Primrec (fun p : PositiveCoefficient × (ℕ × ℕ) => p.1.val) :=
    positiveCoefficient_value_primrec.comp Primrec.fst
  have hk : Primrec (fun p : PositiveCoefficient × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hm : Primrec (fun p : PositiveCoefficient × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hz : PrimrecPred (fun p : PositiveCoefficient × (ℕ × ℕ) => Cong p.1.val 0 p.2.2) :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.const 0) hN) (Primrec.nat_mod.comp hm hN)
  have hc : Primrec (fun p : PositiveCoefficient × (ℕ × ℕ) =>
      constraintEquiv.symm (positiveGap 0 p.2.1, p.1, p.2.2 % p.1.val)) :=
    constraint_fromFields_primrec.comp ((positiveGap_primrec.comp (Primrec.const 0) hk).pair
      (Primrec.fst.pair (Primrec.nat_mod.comp hm hN)))
  have hs : Primrec (fun p : PositiveCoefficient × (ℕ × ℕ) => Yasuhara.Step3.solvable p.1.val p.2.1 p.2.2) :=
    solvable_primrec.comp (hN.pair (hk.pair hm))
  exact Primrec.ite (Primrec.eq.comp hk (Primrec.const 0))
    (Primrec.ite hz (Primrec.const (some Yasuhara.Step3.Constraint.unitConstraint)) (Primrec.const none))
    (Primrec.ite (Primrec.eq.comp hs (Primrec.const true)) (Primrec.option_some.comp hc) (Primrec.const none))

def finishFields (p : PositiveCoefficient × Option (ℕ × ℕ)) : Option Yasuhara.Step3.Constraint :=
  p.2.bind (finishValue p.1)

theorem finishFields_eq (p : PositiveCoefficient × Option (ℕ × ℕ)) :
    finishFields p = Yasuhara.Step3.finish p.1.val p.1.property p.2 := by
  rcases p with ⟨N, p⟩
  cases p with
  | none => rfl
  | some p => exact finishValue_eq N p

theorem finishFields_primrec : Primrec finishFields := by
  have hs : Primrec₂ (fun (p : PositiveCoefficient × Option (ℕ × ℕ)) (r : ℕ × ℕ) => finishValue p.1 r) :=
    finishValue_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind Primrec.snd hs

theorem finish_primrec : Primrec (fun p : PositiveCoefficient × Option (ℕ × ℕ) =>
    Yasuhara.Step3.finish p.1.val p.1.property p.2) := Primrec.of_eq finishFields_primrec finishFields_eq

theorem pairRaw_primrec : Primrec₂ Yasuhara.Step3.pairRaw := by
  have hc : Primrec (fun p : Yasuhara.Step3.Constraint × Yasuhara.Step3.Constraint => p.1.coefficient) := coefficient_primrec.comp Primrec.fst
  have hd : Primrec (fun p : Yasuhara.Step3.Constraint × Yasuhara.Step3.Constraint => p.2.coefficient) := coefficient_primrec.comp Primrec.snd
  have hN : Primrec (fun p : Yasuhara.Step3.Constraint × Yasuhara.Step3.Constraint => p.1.modulus) := modulus_primrec.comp Primrec.fst
  have hM : Primrec (fun p : Yasuhara.Step3.Constraint × Yasuhara.Step3.Constraint => p.2.modulus) := modulus_primrec.comp Primrec.snd
  have hr : Primrec (fun p : Yasuhara.Step3.Constraint × Yasuhara.Step3.Constraint => p.1.residue) := residue_primrec.comp Primrec.fst
  have hs : Primrec (fun p : Yasuhara.Step3.Constraint × Yasuhara.Step3.Constraint => p.2.residue) := residue_primrec.comp Primrec.snd
  have ha := Primrec.nat_mul.comp hM hc
  have hb := Primrec.nat_mul.comp hN hd
  exact reducePair_primrec.comp
    ((Primrec.nat_mul.comp hN hM).pair
      (ha.pair ((Primrec.nat_mul.comp hM hr).pair (hb.pair (Primrec.nat_mul.comp hN hs)))))
    (Primrec.nat_add.comp (Primrec.nat_add.comp ha hb) (Primrec.const 1))

def positiveMul (a b : PositiveCoefficient) : PositiveCoefficient :=
  ⟨a.val * b.val, Nat.mul_pos a.property b.property⟩

theorem positiveMul_primrec : Primrec₂ positiveMul := by
  apply Primrec.subtype_val_iff.mp
  exact Primrec.nat_mul.comp (positiveCoefficient_value_primrec.comp Primrec.fst)
    (positiveCoefficient_value_primrec.comp Primrec.snd)

theorem combine_primrec : Primrec₂ Yasuhara.Step3.combine := by
  have hN : Primrec (fun p : Yasuhara.Step3.Constraint × Yasuhara.Step3.Constraint =>
      (⟨p.1.modulus, p.1.modulus_pos⟩ : PositiveCoefficient)) :=
    Primrec.fst.comp (Primrec.snd.comp (constraint_fields_primrec.comp Primrec.fst))
  have hM : Primrec (fun p : Yasuhara.Step3.Constraint × Yasuhara.Step3.Constraint =>
      (⟨p.2.modulus, p.2.modulus_pos⟩ : PositiveCoefficient)) :=
    Primrec.fst.comp (Primrec.snd.comp (constraint_fields_primrec.comp Primrec.snd))
  exact finish_primrec.comp ((positiveMul_primrec.comp hN hM).pair pairRaw_primrec)

def solveFold (cs : List Yasuhara.Step3.Constraint) : Option Yasuhara.Step3.Constraint :=
  cs.foldr (fun c acc => acc.bind (fun d => Yasuhara.Step3.combine c d)) (some Yasuhara.Step3.Constraint.unitConstraint)

theorem solveFold_eq (cs : List Yasuhara.Step3.Constraint) : solveFold cs = Yasuhara.Step3.solve cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simpa only [solveFold, List.foldr_cons, Yasuhara.Step3.solve] using
      congrArg (fun acc : Option Yasuhara.Step3.Constraint => acc.bind (fun d => Yasuhara.Step3.combine c d)) ih

theorem solve_primrec : Primrec Yasuhara.Step3.solve := by
  have hg : Primrec₂ (fun (p : List Yasuhara.Step3.Constraint × (Yasuhara.Step3.Constraint × Option Yasuhara.Step3.Constraint)) (d : Yasuhara.Step3.Constraint) =>
      Yasuhara.Step3.combine p.2.1 d) :=
    combine_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hs : Primrec₂ (fun (_ : List Yasuhara.Step3.Constraint) (p : Yasuhara.Step3.Constraint × Option Yasuhara.Step3.Constraint) =>
      p.2.bind (fun d => Yasuhara.Step3.combine p.1 d)) :=
    Primrec.option_bind (Primrec.snd.comp Primrec.snd) hg
  have h : Primrec solveFold := Primrec.list_foldr Primrec.id (Primrec.const (some Yasuhara.Step3.Constraint.unitConstraint)) hs
  exact Primrec.of_eq h solveFold_eq

theorem solve_computable : Computable Yasuhara.Step3.solve := solve_primrec.to_comp

def packConstraints (cs : List Yasuhara.Step3.Constraint) : ℕ := Encodable.encode cs

def unpackConstraints (code : ℕ) : Option (List Yasuhara.Step3.Constraint) := Encodable.decode code

theorem unpack_packConstraints (cs : List Yasuhara.Step3.Constraint) :
    unpackConstraints (packConstraints cs) = some cs := Encodable.encodek cs

theorem packConstraints_injective : Function.Injective packConstraints := by
  intro a b h
  have hh := congrArg unpackConstraints h
  simpa only [unpack_packConstraints, Option.some.injEq] using hh

theorem packConstraints_primrec : Primrec packConstraints := Primrec.encode

theorem unpackConstraints_primrec : Primrec unpackConstraints := Primrec.decode

/-- Outer none is decoding failure. Some none is a decoded unsolvable system. -/
def solveNumber (code : ℕ) : Option (Option ℕ) :=
  (unpackConstraints code).map (fun cs => (Yasuhara.Step3.solve cs).map Encodable.encode)

theorem solveNumber_primrec : Primrec solveNumber := by
  have hi : Primrec (fun cs : List Yasuhara.Step3.Constraint => (Yasuhara.Step3.solve cs).map Encodable.encode) :=
    Primrec.option_map solve_primrec (Primrec.encode.comp Primrec.snd)
  exact Primrec.option_map unpackConstraints_primrec (hi.comp Primrec.snd)

theorem solveNumber_computable : Computable solveNumber := solveNumber_primrec.to_comp

theorem solveNumber_encode (cs : List Yasuhara.Step3.Constraint) :
    solveNumber (packConstraints cs) = some ((Yasuhara.Step3.solve cs).map Encodable.encode) := by
  unfold solveNumber
  rw [unpack_packConstraints]
  rfl

theorem solveNumber_reject (code : ℕ) (h : unpackConstraints code = none) : solveNumber code = none := by
  simp [solveNumber, h]

theorem solveNumber_unsolvable (cs : List Yasuhara.Step3.Constraint) :
    solveNumber (packConstraints cs) = some none ↔ ¬ ∃ x, ∀ c ∈ cs, c.eval x := by
  rw [solveNumber_encode]
  simpa using (Yasuhara.Step3.solve_none_iff cs)

theorem solveNumber_success (cs : List Yasuhara.Step3.Constraint) (c : Yasuhara.Step3.Constraint) (h : Yasuhara.Step3.solve cs = some c) :
    solveNumber (packConstraints cs) = some (some (Encodable.encode c)) := by
  rw [solveNumber_encode, h]
  rfl

theorem solveNumber_decode (cs : List Yasuhara.Step3.Constraint) :
    (solveNumber (packConstraints cs)).map
      (fun r => r.bind (Encodable.decode (α := Yasuhara.Step3.Constraint))) = some (Yasuhara.Step3.solve cs) := by
  rw [solveNumber_encode]
  cases h : Yasuhara.Step3.solve cs with
  | none => rfl
  | some c => simp [Encodable.encodek]

theorem solveNumber_sound (code out : ℕ) (h : solveNumber code = some (some out)) :
    ∃ cs : List Yasuhara.Step3.Constraint, ∃ c : Yasuhara.Step3.Constraint,
      unpackConstraints code = some cs ∧ Yasuhara.Step3.solve cs = some c ∧
      out = Encodable.encode c ∧ Encodable.decode out = some c ∧
      c.Bounded ∧ (∃ x, c.eval x) ∧ (∀ x, c.eval x ↔ ∀ d ∈ cs, d.eval x) := by
  cases hd : unpackConstraints code with
  | none => simp [solveNumber, hd] at h
  | some cs =>
    cases hs : Yasuhara.Step3.solve cs with
    | none => simp [solveNumber, hd, hs] at h
    | some c =>
      have he : Encodable.encode c = out := by simpa [solveNumber, hd, hs] using h
      refine ⟨cs, c, ?_, hs, he.symm, ?_, Yasuhara.Step3.solve_bounded cs c hs,
        Yasuhara.Step3.solve_has_solution cs c hs, ?_⟩
      · rfl
      · rw [← he]; exact Encodable.encodek c
      · intro x
        simpa only [hs, Yasuhara.Step3.resultEval] using Yasuhara.Step3.solve_correct cs x

theorem solveNumber_inconsistent_sound (code : ℕ) (h : solveNumber code = some none) :
    ∃ cs : List Yasuhara.Step3.Constraint, unpackConstraints code = some cs ∧ ¬ ∃ x, ∀ c ∈ cs, c.eval x := by
  cases hd : unpackConstraints code with
  | none => simp [solveNumber, hd] at h
  | some cs =>
    have hs : Yasuhara.Step3.solve cs = none := by simpa [solveNumber, hd] using h
    exact ⟨cs, rfl, (Yasuhara.Step3.solve_none_iff cs).mp hs⟩

theorem empty_system_regression :
    solveNumber (packConstraints []) = some (some (Encodable.encode Yasuhara.Step3.Constraint.unitConstraint)) := by
  exact solveNumber_success [] Yasuhara.Step3.Constraint.unitConstraint rfl

theorem incompatible_parities_regression :
    solveNumber (packConstraints [⟨1, by decide, 2, by decide, 0⟩, ⟨1, by decide, 2, by decide, 1⟩]) = some none := by
  rw [solveNumber_encode, Yasuhara.Step3.incompatible_parities]
  rfl

theorem noncoprime_failure_regression :
    solveNumber (packConstraints [⟨2, by decide, 4, by decide, 1⟩]) = some none := by
  rw [solveNumber_encode, Yasuhara.Step3.noncoprime_unsolvable]
  rfl

theorem zero_fuel_regression (N a r b s : ℕ) :
    result (run (N, .inl (a, r, b, s)) 0) = none := rfl

theorem zero_modulus_regression :
    result (run (0, .inl (0, 0, 3, 7)) 1) = some (3, 7) := rfl

end YuTong.Presburger.ComputabilityFoundation.YasuharaCongruence
