module

public import AtomicDNFComputability
public import YasuharaStep1

/-!
Computable representations and literal operations for the explicit Yasuhara
route. All Primrec theorems in this module fix the finite scope n. No complete
alternative eliminator, alternative atom normalization, or QF recursion is used.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaLiterals


abbrev PositiveFields (n : ℕ) :=
  (Term n × Term n) ⊕ (PositiveCoefficient × Term n × Term n)

def positiveEquiv (n : ℕ) : Yasuhara.PositiveAtom n ≃ PositiveFields n where
  toFun a := match a with
    | .lt s t => .inl (s, t)
    | .cong k hk s t => .inr (⟨k, hk⟩, s, t)
  invFun a := match a with
    | .inl (s, t) => .lt s t
    | .inr (k, s, t) => .cong k.val k.property s t
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with ⟨s, t⟩ | ⟨⟨k, hk⟩, s, t⟩ <;> rfl

instance positivePrimcodable (n : ℕ) : Primcodable (Yasuhara.PositiveAtom n) :=
  Primcodable.ofEquiv (PositiveFields n) (positiveEquiv n)

theorem positive_fields_primrec (n : ℕ) : Primrec (positiveEquiv n) := Primrec.of_equiv

theorem positive_fromFields_primrec (n : ℕ) : Primrec (positiveEquiv n).symm :=
  Primrec.of_equiv_symm

theorem positive_lt_primrec (n : ℕ) : Primrec₂ (@Yasuhara.PositiveAtom.lt n) :=
  (positive_fromFields_primrec n).comp sumLeft_primrec

theorem positive_cong_primrec (n : ℕ) :
    Primrec (fun p : PositiveCoefficient × Term n × Term n =>
      Yasuhara.PositiveAtom.cong p.1.val p.1.property p.2.1 p.2.2) :=
  (positive_fromFields_primrec n).comp sumRight_primrec

def fieldsAtom (n : ℕ) : PositiveFields n → Atom n
  | .inl (s, t) => .lt s t
  | .inr (k, s, t) => .cong k.val k.property s t

theorem fieldsAtom_primrec (n : ℕ) : Primrec (fieldsAtom n) := by
  have hl : Primrec₂ (fun (_ : PositiveFields n) (p : Term n × Term n) =>
      Atom.lt p.1 p.2) :=
    (atom_lt_primrec n).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hr : Primrec₂ (fun (_ : PositiveFields n) (p : PositiveCoefficient × Term n × Term n) =>
      Atom.cong p.1.val p.1.property p.2.1 p.2.2) :=
    (atom_cong_primrec n).comp Primrec.snd
  have h := sumCase_primrec _ _ _ Primrec.id hl hr
  exact Primrec.of_eq h (fun a => by
    cases a with
    | inl p =>
      rcases p with ⟨s, t⟩
      rfl
    | inr p =>
      rcases p with ⟨k, s, t⟩
      rfl)

theorem positive_toAtom_primrec (n : ℕ) : Primrec (@Yasuhara.PositiveAtom.toAtom n) := by
  have h := (fieldsAtom_primrec n).comp (positive_fields_primrec n)
  exact Primrec.of_eq h (fun a => by cases a <;> rfl)

/-- A generic singleton constructor avoids repeating nested list coding. -/
theorem singleton_primrec {α : Type} [Primcodable α] : Primrec (fun a : α => [a]) :=
  Primrec.list_cons.comp Primrec.id (Primrec.const [])

theorem singleClause_primrec (n : ℕ) : Primrec (fun a : Yasuhara.PositiveAtom n => [[a]]) :=
  singleton_primrec.comp singleton_primrec

/-- Reuse the existing product distribution, preserving order and duplicates. -/
def distributeFold (n : ℕ) (d e : Yasuhara.DNF n) : Yasuhara.DNF n :=
  d.foldr (fun c acc => e.map (fun b => c ++ b) ++ acc) []

theorem distributeFold_eq (n : ℕ) (d e : Yasuhara.DNF n) :
    distributeFold n d e = Yasuhara.distribute d e := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    simpa [distributeFold, Yasuhara.distribute] using congrArg (fun acc => e.map (fun b => c ++ b) ++ acc) ih

theorem distribute_primrec (n : ℕ) : Primrec₂ (@Yasuhara.distribute n) := by
  have hm : Primrec (fun p : (Yasuhara.DNF n × Yasuhara.DNF n) × (Yasuhara.Clause n × Yasuhara.DNF n) =>
      p.1.2.map (fun b => p.2.1 ++ b)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hs : Primrec₂ (fun (p : Yasuhara.DNF n × Yasuhara.DNF n) (v : Yasuhara.Clause n × Yasuhara.DNF n) =>
      p.2.map (fun b => v.1 ++ b) ++ v.2) :=
    Primrec.list_append.comp hm (Primrec.snd.comp Primrec.snd)
  have h : Primrec₂ (distributeFold n) := Primrec.list_foldr Primrec.fst (Primrec.const []) hs
  exact Primrec.of_eq h (fun p => distributeFold_eq n p.1 p.2)

theorem distribute_computable (n : ℕ) : Computable₂ (@Yasuhara.distribute n) :=
  (distribute_primrec n).to_comp

/-- The modulus is a validated positive input, not an unchecked natural number. -/
def negativeFields (n : ℕ) (p : PositiveCoefficient × Term n × Term n) : Yasuhara.DNF n :=
  Yasuhara.negativeCongruence p.1.val p.1.property p.2.1 p.2.2

theorem negativeFields_primrec (n : ℕ) : Primrec (negativeFields n) := by
  have hk : Primrec (fun p : PositiveCoefficient × Term n × Term n => p.1.val) :=
    positiveCoefficient_value_primrec.comp Primrec.fst
  have hr : Primrec (fun p : PositiveCoefficient × Term n × Term n => List.range (p.1.val - 1)) :=
    Primrec.list_range.comp (Primrec.nat_sub.comp hk (Primrec.const 1))
  have ht : Primrec₂ (fun (p : PositiveCoefficient × Term n × Term n) (j : ℕ) =>
      Term.add p.2.2 (Term.numeral (j + 1))) :=
    (term_add_primrec n).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      ((numeral_primrec n).comp (Primrec.succ.comp Primrec.snd))
  have ha : Primrec₂ (fun (p : PositiveCoefficient × Term n × Term n) (j : ℕ) =>
      Yasuhara.PositiveAtom.cong p.1.val p.1.property p.2.1 (.add p.2.2 (Term.numeral (j + 1)))) :=
    (positive_cong_primrec n).comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair ht))
  exact Primrec.list_map hr (singleton_primrec.comp ha)

/-- Equality's positive and negative branches agree with Step 1 literally. -/
theorem literal_eq_primrec (n : ℕ) :
    Primrec (fun p : (Term n × Term n) × Bool => Yasuhara.literal (Atom.eq p.1.1 p.1.2) p.2) := by
  have hs : Primrec (fun p : (Term n × Term n) × Bool => p.1.1) := Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun p : (Term n × Term n) × Bool => p.1.2) := Primrec.snd.comp Primrec.fst
  have hn : Primrec (fun p : (Term n × Term n) × Bool =>
      [[Yasuhara.PositiveAtom.lt p.1.1 p.1.2], [Yasuhara.PositiveAtom.lt p.1.2 p.1.1]]) :=
    Primrec.list_cons.comp (singleton_primrec.comp ((positive_lt_primrec n).comp hs ht))
      ((singleClause_primrec n).comp ((positive_lt_primrec n).comp ht hs))
  have hp : Primrec (fun p : (Term n × Term n) × Bool =>
      [[Yasuhara.PositiveAtom.lt p.1.1 (.succ p.1.2), Yasuhara.PositiveAtom.lt p.1.2 (.succ p.1.1)]]) :=
    singleton_primrec.comp (Primrec.list_cons.comp
      ((positive_lt_primrec n).comp hs ((term_succ_primrec n).comp ht))
      (singleton_primrec.comp ((positive_lt_primrec n).comp ht ((term_succ_primrec n).comp hs))))
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true)) hn hp

theorem literal_lt_primrec (n : ℕ) :
    Primrec (fun p : (Term n × Term n) × Bool => Yasuhara.literal (Atom.lt p.1.1 p.1.2) p.2) := by
  have hs : Primrec (fun p : (Term n × Term n) × Bool => p.1.1) := Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun p : (Term n × Term n) × Bool => p.1.2) := Primrec.snd.comp Primrec.fst
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
    ((singleClause_primrec n).comp ((positive_lt_primrec n).comp ht ((term_succ_primrec n).comp hs)))
    ((singleClause_primrec n).comp ((positive_lt_primrec n).comp hs ht))

theorem literal_cong_primrec (n : ℕ) :
    Primrec (fun p : (PositiveCoefficient × Term n × Term n) × Bool =>
      Yasuhara.literal (Atom.cong p.1.1.val p.1.1.property p.1.2.1 p.1.2.2) p.2) :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
    ((negativeFields_primrec n).comp Primrec.fst)
    ((singleClause_primrec n).comp ((positive_cong_primrec n).comp Primrec.fst))

def literalFields (n : ℕ) (a : AtomFields n) (b : Bool) : Yasuhara.DNF n :=
  match a with
  | .inl (s, t) => Yasuhara.literal (.eq s t) b
  | .inr (.inl (s, t)) => Yasuhara.literal (.lt s t) b
  | .inr (.inr (k, s, t)) => Yasuhara.literal (.cong k.val k.property s t) b

theorem literalFields_primrec (n : ℕ) : Primrec₂ (literalFields n) := by
  have hr : Primrec (fun p : ((Term n × Term n) ⊕
      (PositiveCoefficient × Term n × Term n)) × Bool =>
      Sum.casesOn (motive := fun _ => Yasuhara.DNF n) p.1
        (fun t => Yasuhara.literal (.lt t.1 t.2) p.2)
        (fun t => Yasuhara.literal (.cong t.1.val t.1.property t.2.1 t.2.2) p.2)) :=
    sumCase_primrec _ _ _ Primrec.fst
      ((literal_lt_primrec n).comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))
      ((literal_cong_primrec n).comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))
  have h : Primrec (fun p : AtomFields n × Bool =>
      Sum.casesOn (motive := fun _ => Yasuhara.DNF n) p.1
        (fun t => Yasuhara.literal (.eq t.1 t.2) p.2)
        (fun v => Sum.casesOn (motive := fun _ => Yasuhara.DNF n) v
          (fun t => Yasuhara.literal (.lt t.1 t.2) p.2)
          (fun t => Yasuhara.literal (.cong t.1.val t.1.property t.2.1 t.2.2) p.2))) :=
    sumCase_primrec _ _ _ Primrec.fst
      ((literal_eq_primrec n).comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))
      (hr.comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))
  exact Primrec.of_eq h (fun p => by
    rcases p with ⟨a, b⟩
    rcases a with ⟨s, t⟩ | (⟨s, t⟩ | ⟨k, s, t⟩) <;> rfl)

theorem literalFields_eq (n : ℕ) (a : Atom n) (b : Bool) :
    literalFields n (atomEquiv n a) b = Yasuhara.literal a b := by cases a <;> rfl

theorem literal_primrec (n : ℕ) : Primrec₂ (@Yasuhara.literal n) := by
  have h : Primrec (fun p : Atom n × Bool => literalFields n (atomEquiv n p.1) p.2) :=
    (literalFields_primrec n).comp ((atom_fields_primrec n).comp Primrec.fst) Primrec.snd
  exact Primrec.of_eq h (fun p => literalFields_eq n p.1 p.2)

theorem literal_computable (n : ℕ) : Computable₂ (@Yasuhara.literal n) := (literal_primrec n).to_comp

/-- Codes here are for the new positive Yasuhara.DNF representation; old encodings stay unchanged. -/
def packDNF {n : ℕ} (d : Yasuhara.DNF n) : ℕ := Encodable.encode d

def unpackDNF (n : ℕ) (k : ℕ) : Option (Yasuhara.DNF n) := Encodable.decode k

theorem unpack_packDNF {n : ℕ} (d : Yasuhara.DNF n) : unpackDNF n (packDNF d) = some d :=
  Encodable.encodek d

theorem packDNF_injective (n : ℕ) : Function.Injective (@packDNF n) := by
  intro a b h
  have hd := congrArg (unpackDNF n) h
  simpa only [unpack_packDNF, Option.some.injEq] using hd

theorem packDNF_primrec (n : ℕ) : Primrec (@packDNF n) := Primrec.encode

theorem unpackDNF_primrec (n : ℕ) : Primrec (unpackDNF n) := Primrec.decode

/-- Input is an Encodable atom code, not a whole-formula token code. -/
def literalNumber (n : ℕ) (k : ℕ) (b : Bool) : Option ℕ :=
  (Encodable.decode (α := Atom n) k).map (fun a => packDNF (Yasuhara.literal a b))

theorem literalNumber_primrec (n : ℕ) : Primrec₂ (literalNumber n) := by
  have hd : Primrec (fun p : ℕ × Bool => Encodable.decode (α := Atom n) p.1) :=
    Primrec.decode.comp Primrec.fst
  have hb : Primrec₂ (fun (p : ℕ × Bool) (a : Atom n) => packDNF (Yasuhara.literal a p.2)) :=
    (packDNF_primrec n).comp ((literal_primrec n).comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  exact Primrec.option_map hd hb

theorem literalNumber_computable (n : ℕ) : Computable₂ (literalNumber n) :=
  (literalNumber_primrec n).to_comp

theorem literalNumber_encode {n : ℕ} (a : Atom n) (b : Bool) :
    literalNumber n (Encodable.encode a) b = some (packDNF (Yasuhara.literal a b)) := by
  exact congrArg (fun v : Option (Atom n) => v.map (fun x => packDNF (Yasuhara.literal x b)))
    (Encodable.encodek a)

theorem literalNumber_decode {n : ℕ} (a : Atom n) (b : Bool) :
    (literalNumber n (Encodable.encode a) b).bind (unpackDNF n) = some (Yasuhara.literal a b) := by
  rw [literalNumber_encode]
  exact unpack_packDNF (Yasuhara.literal a b)

theorem literalNumber_reject (n k : ℕ) (b : Bool)
    (h : Encodable.decode (α := Atom n) k = none) : literalNumber n k b = none := by
  simp [literalNumber, h]

theorem literalNumber_sound (n k out : ℕ) (b : Bool) (h : literalNumber n k b = some out) :
    ∃ a : Atom n, Encodable.decode k = some a ∧
      out = packDNF (Yasuhara.literal a b) ∧ unpackDNF n out = some (Yasuhara.literal a b) := by
  cases hd : Encodable.decode (α := Atom n) k with
  | none => simp [literalNumber, hd] at h
  | some a =>
    have he : packDNF (Yasuhara.literal a b) = out := by simpa [literalNumber, hd] using h
    refine ⟨a, ?_, he.symm, ?_⟩
    · rfl
    · rw [← he, unpack_packDNF]

theorem literalNumber_semantics (n k out : ℕ) (b : Bool)
    (h : literalNumber n k b = some out) (ρ : Env n) :
    ∃ a : Atom n, ∃ d : Yasuhara.DNF n, Encodable.decode k = some a ∧ unpackDNF n out = some d ∧
      (Yasuhara.dnfEval d ρ ↔ if b then ¬ a.eval ρ else a.eval ρ) := by
  obtain ⟨a, ha, _, hd⟩ := literalNumber_sound n k out b h
  exact ⟨a, Yasuhara.literal a b, ha, hd, Yasuhara.literal_correct a b ρ⟩

theorem modulus_one_regression {n : ℕ} (s t : Term n) :
    literalNumber n (Encodable.encode (Atom.cong 1 (by decide) s t)) true =
      some (packDNF ([] : Yasuhara.DNF n)) := by
  rw [literalNumber_encode]
  rfl

theorem scope_zero_regression :
    (literalNumber 0 (Encodable.encode (Atom.eq (Term.zero : Term 0) Term.zero)) false).bind
      (unpackDNF 0) = some [[.lt .zero (.succ .zero), .lt .zero (.succ .zero)]] := by
  rw [literalNumber_decode]
  rfl

theorem empty_dnf_roundtrip (n : ℕ) : unpackDNF n (packDNF ([] : Yasuhara.DNF n)) = some [] :=
  unpack_packDNF []

theorem true_dnf_roundtrip (n : ℕ) : unpackDNF n (packDNF ([[]] : Yasuhara.DNF n)) = some [[]] :=
  unpack_packDNF [[]]

end YuTong.Presburger.ComputabilityFoundation.YasuharaLiterals
