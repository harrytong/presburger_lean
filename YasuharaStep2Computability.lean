module

public import YasuharaNormalizationComputability
public import YasuharaStep2

/-!
Fixed-scope primitive recursiveness of the existing explicit Yasuhara Step 2.
New codes represent NormalAtom by sums and products of already justified types.
Dependent constructors use positive coefficient fields. Total positive-gap
helpers are proved equal to the original dependent branches before transfer.
No alternative atom normalization or quantifier eliminator is used.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaStep2Computability

abbrev BoundFields (n : ℕ) := PositiveCoefficient × Term n × Term n
abbrev ResidueFields := PositiveCoefficient × PositiveCoefficient × ℕ
abbrev NormalFields (n : ℕ) :=
  Yasuhara.PositiveAtom n ⊕ (BoundFields n ⊕ (BoundFields n ⊕ ResidueFields))

def normalEquiv (n : ℕ) : Yasuhara.Step2.NormalAtom n ≃ NormalFields n where
  toFun a := match a with
    | .guard a => .inl a
    | .upper k hk r s => .inr (.inl (⟨k, hk⟩, r, s))
    | .lower k hk r s => .inr (.inr (.inl (⟨k, hk⟩, r, s)))
    | .residue k hk N hN m => .inr (.inr (.inr (⟨k, hk⟩, ⟨N, hN⟩, m)))
  invFun a := match a with
    | .inl a => .guard a
    | .inr (.inl (k, r, s)) => .upper k.val k.property r s
    | .inr (.inr (.inl (k, r, s))) => .lower k.val k.property r s
    | .inr (.inr (.inr (k, N, m))) => .residue k.val k.property N.val N.property m
  left_inv a := by cases a <;> rfl
  right_inv a := by
    rcases a with a | (⟨⟨k, hk⟩, r, s⟩ | (⟨⟨k, hk⟩, r, s⟩ | ⟨⟨k, hk⟩, ⟨N, hN⟩, m⟩)) <;> rfl

instance normalPrimcodable (n : ℕ) : Primcodable (Yasuhara.Step2.NormalAtom n) :=
  Primcodable.ofEquiv (NormalFields n) (normalEquiv n)

theorem normal_fields_primrec (n : ℕ) : Primrec (normalEquiv n) := Primrec.of_equiv

theorem normal_fromFields_primrec (n : ℕ) : Primrec (normalEquiv n).symm := Primrec.of_equiv_symm

theorem normal_guard_primrec (n : ℕ) : Primrec (@Yasuhara.Step2.NormalAtom.guard n) :=
  (normal_fromFields_primrec n).comp sumLeft_primrec

theorem normal_upper_primrec (n : ℕ) :
    Primrec (fun p : BoundFields n => Yasuhara.Step2.NormalAtom.upper p.1.val p.1.property p.2.1 p.2.2) :=
  (normal_fromFields_primrec n).comp (sumRight_primrec.comp sumLeft_primrec)

theorem normal_lower_primrec (n : ℕ) :
    Primrec (fun p : BoundFields n => Yasuhara.Step2.NormalAtom.lower p.1.val p.1.property p.2.1 p.2.2) :=
  (normal_fromFields_primrec n).comp (sumRight_primrec.comp (sumRight_primrec.comp sumLeft_primrec))

theorem normal_residue_primrec (n : ℕ) :
    Primrec (fun p : ResidueFields =>
      (Yasuhara.Step2.NormalAtom.residue p.1.val p.1.property p.2.1.val p.2.1.property p.2.2 : Yasuhara.Step2.NormalAtom n)) :=
  (normal_fromFields_primrec n).comp (sumRight_primrec.comp (sumRight_primrec.comp sumRight_primrec))

theorem collect_primrec (n : ℕ) : Primrec (@Yasuhara.Step2.collect n) := linearize_primrec n

theorem collect_computable (n : ℕ) : Computable (@Yasuhara.Step2.collect n) := (collect_primrec n).to_comp

/-- Positive gaps are total; only their appropriate strict branches are selected. -/
def lessData (n : ℕ) (a b : Paper.Linear n) : Yasuhara.Step2.NormalAtom n :=
  if a.coefficient = b.coefficient then .guard (.lt a.rest b.rest)
  else if b.coefficient < a.coefficient then
    (normalEquiv n).symm (.inr (.inl (positiveGap b.coefficient a.coefficient, a.rest, b.rest)))
  else
    (normalEquiv n).symm (.inr (.inr (.inl (positiveGap a.coefficient b.coefficient, a.rest, b.rest))))

theorem lessData_eq (n : ℕ) (a b : Paper.Linear n) : lessData n a b = Yasuhara.Step2.less a b := by
  by_cases he : a.coefficient = b.coefficient
  · simp [lessData, Yasuhara.Step2.less, he]
  · by_cases hg : b.coefficient < a.coefficient
    · have hgap := positiveGap_value b.coefficient a.coefficient hg
      simp [lessData, Yasuhara.Step2.less, he, hg, normalEquiv, hgap]
    · have hl : a.coefficient < b.coefficient := by omega
      have hgap := positiveGap_value a.coefficient b.coefficient hl
      simp [lessData, Yasuhara.Step2.less, he, hg, normalEquiv, hgap]

theorem less_primrec (n : ℕ) : Primrec₂ (@Yasuhara.Step2.less n) := by
  have ha : Primrec (fun p : Paper.Linear n × Paper.Linear n => p.1.coefficient) :=
    (linear_coefficient_primrec n).comp Primrec.fst
  have hb : Primrec (fun p : Paper.Linear n × Paper.Linear n => p.2.coefficient) :=
    (linear_coefficient_primrec n).comp Primrec.snd
  have hr : Primrec (fun p : Paper.Linear n × Paper.Linear n => (p.1.rest, p.2.rest)) :=
    ((linear_rest_primrec n).comp Primrec.fst).pair ((linear_rest_primrec n).comp Primrec.snd)
  have hguard : Primrec (fun p : Paper.Linear n × Paper.Linear n =>
      Yasuhara.Step2.NormalAtom.guard (.lt p.1.rest p.2.rest)) :=
    (normal_guard_primrec n).comp (Primrec.comp (YasuharaLiterals.positive_lt_primrec n) hr)
  have hu : Primrec (fun p : Paper.Linear n × Paper.Linear n =>
      (normalEquiv n).symm (.inr (.inl (positiveGap p.2.coefficient p.1.coefficient, p.1.rest, p.2.rest)))) :=
    (normal_upper_primrec n).comp ((positiveGap_primrec.comp hb ha).pair hr)
  have hl : Primrec (fun p : Paper.Linear n × Paper.Linear n =>
      (normalEquiv n).symm (.inr (.inr (.inl (positiveGap p.1.coefficient p.2.coefficient, p.1.rest, p.2.rest))))) :=
    (normal_lower_primrec n).comp ((positiveGap_primrec.comp ha hb).pair hr)
  have h : Primrec₂ (lessData n) :=
    Primrec.ite (Primrec.eq.comp ha hb) hguard (Primrec.ite (Primrec.nat_lt.comp hb ha) hu hl)
  exact Primrec.of_eq h (fun p => lessData_eq n p.1 p.2)

abbrev SplitFields (n : ℕ) := PositiveCoefficient × PositiveCoefficient × Term n

def splitFields (n : ℕ) (p : SplitFields n) : Yasuhara.Step2.DNF n :=
  Yasuhara.Step2.splitCongruence p.1.val p.1.property p.2.1.val p.2.1.property p.2.2

theorem splitFields_primrec (n : ℕ) : Primrec (splitFields n) := by
  have hN : Primrec (fun p : SplitFields n => p.2.1.val) :=
    positiveCoefficient_value_primrec.comp (Primrec.fst.comp Primrec.snd)
  have hg : Primrec₂ (fun (p : SplitFields n) (m : ℕ) =>
      Yasuhara.Step2.NormalAtom.guard (.cong p.2.1.val p.2.1.property p.2.2 (Term.numeral m))) :=
    (normal_guard_primrec n).comp ((YasuharaLiterals.positive_cong_primrec n).comp
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair ((numeral_primrec n).comp Primrec.snd))))
  have hr : Primrec₂ (fun (p : SplitFields n) (m : ℕ) =>
      (Yasuhara.Step2.NormalAtom.residue p.1.val p.1.property p.2.1.val p.2.1.property m : Yasuhara.Step2.NormalAtom n)) :=
    (normal_residue_primrec n).comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
  have hc : Primrec₂ (fun (p : SplitFields n) (m : ℕ) =>
      [Yasuhara.Step2.NormalAtom.guard (.cong p.2.1.val p.2.1.property p.2.2 (Term.numeral m)),
       Yasuhara.Step2.NormalAtom.residue p.1.val p.1.property p.2.1.val p.2.1.property m]) :=
    Primrec.list_cons.comp hg (YasuharaLiterals.singleton_primrec.comp hr)
  exact Primrec.list_map (Primrec.list_range.comp hN) hc

abbrev DependentFields (n : ℕ) := PositiveCoefficient × PositiveCoefficient × Term n × Term n

def dependentFields (n : ℕ) (p : DependentFields n) : Yasuhara.Step2.DNF n :=
  Yasuhara.Step2.dependentCongruence p.1.val p.1.property p.2.1.val p.2.1.property p.2.2.1 p.2.2.2

theorem dependentFields_primrec (n : ℕ) : Primrec (dependentFields n) := by
  have hN : Primrec (fun p : DependentFields n => p.2.1.val) :=
    positiveCoefficient_value_primrec.comp (Primrec.fst.comp Primrec.snd)
  have hr : Primrec (fun p : DependentFields n => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec (fun p : DependentFields n => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have ht : Primrec (fun p : DependentFields n => Term.add p.2.2.2 (Term.scale (p.2.1.val - 1) p.2.2.1)) :=
    (term_add_primrec n).comp hs ((scale_primrec n).comp (Primrec.nat_sub.comp hN (Primrec.const 1)) hr)
  exact (splitFields_primrec n).comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair ht))

abbrev CongruenceFields (n : ℕ) := PositiveCoefficient × Paper.Linear n × Paper.Linear n

def congruenceData (n : ℕ) (p : CongruenceFields n) : Yasuhara.Step2.DNF n :=
  let N := p.1
  let a := p.2.1
  let b := p.2.2
  if a.coefficient = b.coefficient then [[.guard (.cong N.val N.property a.rest b.rest)]]
  else if b.coefficient < a.coefficient then
    dependentFields n (positiveGap b.coefficient a.coefficient, N, a.rest, b.rest)
  else dependentFields n (positiveGap a.coefficient b.coefficient, N, b.rest, a.rest)

theorem congruenceData_eq (n : ℕ) (p : CongruenceFields n) :
    congruenceData n p = Yasuhara.Step2.congruence p.1.val p.1.property p.2.1 p.2.2 := by
  rcases p with ⟨N, a, b⟩
  by_cases he : a.coefficient = b.coefficient
  · simp [congruenceData, Yasuhara.Step2.congruence, he]
  · by_cases hg : b.coefficient < a.coefficient
    · have hgap := positiveGap_value b.coefficient a.coefficient hg
      simp [congruenceData, Yasuhara.Step2.congruence, dependentFields, he, hg, hgap]
    · have hl : a.coefficient < b.coefficient := by omega
      have hgap := positiveGap_value a.coefficient b.coefficient hl
      simp [congruenceData, Yasuhara.Step2.congruence, dependentFields, he, hg, hgap]

theorem congruenceData_primrec (n : ℕ) : Primrec (congruenceData n) := by
  have ha : Primrec (fun p : CongruenceFields n => p.2.1.coefficient) :=
    (linear_coefficient_primrec n).comp (Primrec.fst.comp Primrec.snd)
  have hb : Primrec (fun p : CongruenceFields n => p.2.2.coefficient) :=
    (linear_coefficient_primrec n).comp (Primrec.snd.comp Primrec.snd)
  have hr : Primrec (fun p : CongruenceFields n => p.2.1.rest) :=
    (linear_rest_primrec n).comp (Primrec.fst.comp Primrec.snd)
  have hs : Primrec (fun p : CongruenceFields n => p.2.2.rest) :=
    (linear_rest_primrec n).comp (Primrec.snd.comp Primrec.snd)
  have hg : Primrec (fun p : CongruenceFields n =>
      [[Yasuhara.Step2.NormalAtom.guard (.cong p.1.val p.1.property p.2.1.rest p.2.2.rest)]]) :=
    YasuharaLiterals.singleton_primrec.comp (YasuharaLiterals.singleton_primrec.comp
      ((normal_guard_primrec n).comp ((YasuharaLiterals.positive_cong_primrec n).comp (Primrec.fst.pair (hr.pair hs)))))
  have hu : Primrec (fun p : CongruenceFields n =>
      dependentFields n (positiveGap p.2.2.coefficient p.2.1.coefficient, p.1, p.2.1.rest, p.2.2.rest)) :=
    (dependentFields_primrec n).comp ((positiveGap_primrec.comp hb ha).pair (Primrec.fst.pair (hr.pair hs)))
  have hl : Primrec (fun p : CongruenceFields n =>
      dependentFields n (positiveGap p.2.1.coefficient p.2.2.coefficient, p.1, p.2.2.rest, p.2.1.rest)) :=
    (dependentFields_primrec n).comp ((positiveGap_primrec.comp ha hb).pair (Primrec.fst.pair (hs.pair hr)))
  exact Primrec.ite (Primrec.eq.comp ha hb) hg (Primrec.ite (Primrec.nat_lt.comp hb ha) hu hl)

theorem congruence_primrec (n : ℕ) :
    Primrec (fun p : CongruenceFields n => Yasuhara.Step2.congruence p.1.val p.1.property p.2.1 p.2.2) :=
  Primrec.of_eq (congruenceData_primrec n) (congruenceData_eq n)

/-- Positive input atoms have two constructors; no equality branch is added. -/
def atomFields (n : ℕ) : YasuharaLiterals.PositiveFields (n + 1) → Yasuhara.Step2.DNF n
  | .inl (s, t) => [[Yasuhara.Step2.less (Yasuhara.Step2.collect s) (Yasuhara.Step2.collect t)]]
  | .inr (N, s, t) => Yasuhara.Step2.congruence N.val N.property (Yasuhara.Step2.collect s) (Yasuhara.Step2.collect t)

theorem atomFields_primrec (n : ℕ) : Primrec (atomFields n) := by
  have hl : Primrec₂ (fun (_ : YasuharaLiterals.PositiveFields (n + 1)) (p : Term (n + 1) × Term (n + 1)) =>
      [[Yasuhara.Step2.less (Yasuhara.Step2.collect p.1) (Yasuhara.Step2.collect p.2)]]) :=
    YasuharaLiterals.singleton_primrec.comp (YasuharaLiterals.singleton_primrec.comp ((less_primrec n).comp
      ((collect_primrec n).comp (Primrec.fst.comp Primrec.snd))
      ((collect_primrec n).comp (Primrec.snd.comp Primrec.snd))))
  have hr : Primrec₂ (fun (_ : YasuharaLiterals.PositiveFields (n + 1))
      (p : PositiveCoefficient × Term (n + 1) × Term (n + 1)) =>
      Yasuhara.Step2.congruence p.1.val p.1.property (Yasuhara.Step2.collect p.2.1) (Yasuhara.Step2.collect p.2.2)) :=
    (congruence_primrec n).comp ((Primrec.fst.comp Primrec.snd).pair
      (((collect_primrec n).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
        ((collect_primrec n).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have h := sumCase_primrec _ _ _ Primrec.id hl hr
  exact Primrec.of_eq h (fun p => by
    rcases p with ⟨s, t⟩ | ⟨N, s, t⟩ <;> rfl)

theorem atomFields_eq {n : ℕ} (a : Yasuhara.PositiveAtom (n + 1)) :
    atomFields n (YasuharaLiterals.positiveEquiv (n + 1) a) = Yasuhara.Step2.atom a := by cases a <;> rfl

theorem atom_primrec (n : ℕ) : Primrec (@Yasuhara.Step2.atom n) :=
  Primrec.of_eq ((atomFields_primrec n).comp (YasuharaLiterals.positive_fields_primrec (n + 1))) atomFields_eq

def distributeFold (n : ℕ) (d e : Yasuhara.Step2.DNF n) : Yasuhara.Step2.DNF n :=
  d.foldr (fun c acc => e.map (fun b => c ++ b) ++ acc) []

theorem distributeFold_eq (n : ℕ) (d e : Yasuhara.Step2.DNF n) : distributeFold n d e = Yasuhara.Step2.distribute d e := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    simpa [distributeFold, Yasuhara.Step2.distribute] using congrArg (fun acc => e.map (fun b => c ++ b) ++ acc) ih

theorem distribute_primrec (n : ℕ) : Primrec₂ (@Yasuhara.Step2.distribute n) := by
  have hm : Primrec (fun p : (Yasuhara.Step2.DNF n × Yasuhara.Step2.DNF n) × (Yasuhara.Step2.Clause n × Yasuhara.Step2.DNF n) =>
      p.1.2.map (fun b => p.2.1 ++ b)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hs : Primrec₂ (fun (p : Yasuhara.Step2.DNF n × Yasuhara.Step2.DNF n) (v : Yasuhara.Step2.Clause n × Yasuhara.Step2.DNF n) =>
      p.2.map (fun b => v.1 ++ b) ++ v.2) :=
    Primrec.list_append.comp hm (Primrec.snd.comp Primrec.snd)
  have h : Primrec₂ (distributeFold n) := Primrec.list_foldr Primrec.fst (Primrec.const []) hs
  exact Primrec.of_eq h (fun p => distributeFold_eq n p.1 p.2)

def clauseFold (n : ℕ) (c : Yasuhara.Clause (n + 1)) : Yasuhara.Step2.DNF n :=
  c.foldr (fun a acc => Yasuhara.Step2.distribute (Yasuhara.Step2.atom a) acc) [[]]

theorem clauseFold_eq (n : ℕ) (c : Yasuhara.Clause (n + 1)) : clauseFold n c = Yasuhara.Step2.clause c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    simpa [clauseFold, Yasuhara.Step2.clause] using congrArg (fun d => Yasuhara.Step2.distribute (Yasuhara.Step2.atom a) d) ih

theorem clause_primrec (n : ℕ) : Primrec (@Yasuhara.Step2.clause n) := by
  have hs : Primrec₂ (fun (_ : Yasuhara.Clause (n + 1))
      (p : Yasuhara.PositiveAtom (n + 1) × Yasuhara.Step2.DNF n) => Yasuhara.Step2.distribute (Yasuhara.Step2.atom p.1) p.2) :=
    (distribute_primrec n).comp ((atom_primrec n).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have h : Primrec (clauseFold n) := Primrec.list_foldr Primrec.id (Primrec.const [[]]) hs
  exact Primrec.of_eq h (clauseFold_eq n)

def step2Fold (n : ℕ) (d : Yasuhara.DNF (n + 1)) : Yasuhara.Step2.DNF n :=
  d.foldr (fun c acc => Yasuhara.Step2.clause c ++ acc) []

theorem step2Fold_eq (n : ℕ) (d : Yasuhara.DNF (n + 1)) : step2Fold n d = Yasuhara.Step2.step2 d := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    simpa [step2Fold, Yasuhara.Step2.step2] using congrArg (fun acc => Yasuhara.Step2.clause c ++ acc) ih

theorem step2_primrec (n : ℕ) : Primrec (@Yasuhara.Step2.step2 n) := by
  have hs : Primrec₂ (fun (_ : Yasuhara.DNF (n + 1)) (p : Yasuhara.Clause (n + 1) × Yasuhara.Step2.DNF n) =>
      Yasuhara.Step2.clause p.1 ++ p.2) :=
    Primrec.list_append.comp ((clause_primrec n).comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have h : Primrec (step2Fold n) := Primrec.list_foldr Primrec.id (Primrec.const []) hs
  exact Primrec.of_eq h (step2Fold_eq n)

theorem step2_computable (n : ℕ) : Computable (@Yasuhara.Step2.step2 n) := (step2_primrec n).to_comp

theorem firstTwo_primrec (n : ℕ) : Primrec (@Yasuhara.Step2.firstTwo n) :=
  (step2_primrec n).comp (YasuharaNormalization.step1_primrec (n + 1))

theorem firstTwo_computable (n : ℕ) : Computable (@Yasuhara.Step2.firstTwo n) := (firstTwo_primrec n).to_comp

theorem firstTwo_semantics {n : ℕ} (q : QF (n + 1)) (x : ℕ) (ρ : Env n) :
    Yasuhara.Step2.dnfEval (Yasuhara.Step2.firstTwo q) x ρ ↔ q.eval (push x ρ) := Yasuhara.Step2.firstTwo_correct q x ρ

theorem firstTwo_bounded {n : ℕ} (q : QF (n + 1)) : Yasuhara.Step2.Bounded (Yasuhara.Step2.firstTwo q) := Yasuhara.Step2.firstTwo_bounded q

theorem firstTwo_exists_semantics {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (∃ x, Yasuhara.Step2.dnfEval (Yasuhara.Step2.firstTwo q) x ρ) ↔ ∃ x, q.eval (push x ρ) := Yasuhara.Step2.firstTwo_exists_correct q ρ

def packNormalDNF {n : ℕ} (d : Yasuhara.Step2.DNF n) : ℕ := Encodable.encode d

def unpackNormalDNF (n code : ℕ) : Option (Yasuhara.Step2.DNF n) := Encodable.decode code

theorem unpack_packNormalDNF {n : ℕ} (d : Yasuhara.Step2.DNF n) :
    unpackNormalDNF n (packNormalDNF d) = some d := Encodable.encodek d

theorem packNormalDNF_injective (n : ℕ) : Function.Injective (@packNormalDNF n) := by
  intro d e h
  have he := congrArg (unpackNormalDNF n) h
  simpa only [unpack_packNormalDNF, Option.some.injEq] using he

theorem packNormalDNF_primrec (n : ℕ) : Primrec (@packNormalDNF n) := Primrec.encode

theorem unpackNormalDNF_primrec (n : ℕ) : Primrec (unpackNormalDNF n) := Primrec.decode

/-- Input is the positive Step 1 DNF code at scope n+1. -/
def step2Number (n code : ℕ) : Option ℕ :=
  (YasuharaLiterals.unpackDNF (n + 1) code).map (fun d => packNormalDNF (Yasuhara.Step2.step2 d))

theorem step2Number_primrec (n : ℕ) : Primrec (step2Number n) := by
  have hb : Primrec₂ (fun (_ : ℕ) (d : Yasuhara.DNF (n + 1)) => packNormalDNF (Yasuhara.Step2.step2 d)) :=
    (packNormalDNF_primrec n).comp ((step2_primrec n).comp Primrec.snd)
  exact Primrec.option_map (YasuharaLiterals.unpackDNF_primrec (n + 1)) hb

theorem step2Number_encode {n : ℕ} (d : Yasuhara.DNF (n + 1)) :
    step2Number n (YasuharaLiterals.packDNF d) = some (packNormalDNF (Yasuhara.Step2.step2 d)) := by
  exact congrArg (fun v : Option (Yasuhara.DNF (n + 1)) => v.map
    (fun e => packNormalDNF (Yasuhara.Step2.step2 e))) (YasuharaLiterals.unpack_packDNF d)

theorem step2Number_decode {n : ℕ} (d : Yasuhara.DNF (n + 1)) :
    (step2Number n (YasuharaLiterals.packDNF d)).bind (unpackNormalDNF n) = some (Yasuhara.Step2.step2 d) := by
  rw [step2Number_encode]
  exact unpack_packNormalDNF _

theorem step2Number_reject (n code : ℕ) (h : YasuharaLiterals.unpackDNF (n + 1) code = none) :
    step2Number n code = none := by simp [step2Number, h]

theorem step2Number_sound (n code out : ℕ) (h : step2Number n code = some out) :
    ∃ d : Yasuhara.DNF (n + 1), YasuharaLiterals.unpackDNF (n + 1) code = some d ∧
      out = packNormalDNF (Yasuhara.Step2.step2 d) ∧ unpackNormalDNF n out = some (Yasuhara.Step2.step2 d) := by
  cases hd : YasuharaLiterals.unpackDNF (n + 1) code with
  | none => simp [step2Number, hd] at h
  | some d =>
    have he : packNormalDNF (Yasuhara.Step2.step2 d) = out := by simpa [step2Number, hd] using h
    refine ⟨d, ?_, he.symm, ?_⟩
    · simp
    · rw [← he, unpack_packNormalDNF]

/-- Input is the existing QF code at scope n+1, output is the Step 2 DNF code. -/
def firstTwoNumber (n code : ℕ) : Option ℕ :=
  (Encodable.decode (α := QF (n + 1)) code).map (fun q => packNormalDNF (Yasuhara.Step2.firstTwo q))

theorem firstTwoNumber_primrec (n : ℕ) : Primrec (firstTwoNumber n) := by
  have hb : Primrec₂ (fun (_ : ℕ) (q : QF (n + 1)) => packNormalDNF (Yasuhara.Step2.firstTwo q)) :=
    (packNormalDNF_primrec n).comp ((firstTwo_primrec n).comp Primrec.snd)
  exact Primrec.option_map Primrec.decode hb

theorem firstTwoNumber_computable (n : ℕ) : Computable (firstTwoNumber n) :=
  (firstTwoNumber_primrec n).to_comp

theorem firstTwoNumber_encode {n : ℕ} (q : QF (n + 1)) :
    firstTwoNumber n (Encodable.encode q) = some (packNormalDNF (Yasuhara.Step2.firstTwo q)) := by
  exact congrArg (fun v : Option (QF (n + 1)) => v.map
    (fun p => packNormalDNF (Yasuhara.Step2.firstTwo p))) (Encodable.encodek q)

theorem firstTwoNumber_decode {n : ℕ} (q : QF (n + 1)) :
    (firstTwoNumber n (Encodable.encode q)).bind (unpackNormalDNF n) = some (Yasuhara.Step2.firstTwo q) := by
  rw [firstTwoNumber_encode]
  exact unpack_packNormalDNF _

theorem firstTwoNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n + 1)) code = none) :
    firstTwoNumber n code = none := by simp [firstTwoNumber, h]

theorem firstTwoNumber_sound (n code out : ℕ) (h : firstTwoNumber n code = some out) :
    ∃ q : QF (n + 1), Encodable.decode code = some q ∧
      out = packNormalDNF (Yasuhara.Step2.firstTwo q) ∧ unpackNormalDNF n out = some (Yasuhara.Step2.firstTwo q) := by
  cases hd : Encodable.decode (α := QF (n + 1)) code with
  | none => simp [firstTwoNumber, hd] at h
  | some q =>
    have he : packNormalDNF (Yasuhara.Step2.firstTwo q) = out := by simpa [firstTwoNumber, hd] using h
    refine ⟨q, ?_, he.symm, ?_⟩
    · simp
    · rw [← he, unpack_packNormalDNF]

theorem firstTwoNumber_semantics (n code out : ℕ) (h : firstTwoNumber n code = some out)
    (x : ℕ) (ρ : Env n) :
    ∃ q : QF (n + 1), ∃ d : Yasuhara.Step2.DNF n, Encodable.decode code = some q ∧
      unpackNormalDNF n out = some d ∧ Yasuhara.Step2.Bounded d ∧
      (Yasuhara.Step2.dnfEval d x ρ ↔ q.eval (push x ρ)) := by
  obtain ⟨q, hq, _, hd⟩ := firstTwoNumber_sound n code out h
  exact ⟨q, Yasuhara.Step2.firstTwo q, hq, hd, Yasuhara.Step2.firstTwo_bounded q, Yasuhara.Step2.firstTwo_correct q x ρ⟩

/-- Exact compatibility with the preceding numeric stage, on every input. -/
theorem firstTwoNumber_pipeline (n code : ℕ) :
    (YasuharaNormalization.step1Number (n + 1) code).bind (step2Number n) =
      firstTwoNumber n code := by
  unfold YasuharaNormalization.step1Number YasuharaNormalization.normalizeNumber firstTwoNumber
  cases hd : Encodable.decode (α := QF (n + 1)) code with
  | none => rfl
  | some q =>
    change step2Number n (YasuharaLiterals.packDNF (Yasuhara.step1 q)) = some (packNormalDNF (Yasuhara.Step2.firstTwo q))
    exact step2Number_encode (Yasuhara.step1 q)

theorem firstTwoNumber_empty_regression (n : ℕ) :
    (firstTwoNumber n (Encodable.encode (QF.bot : QF (n + 1)))).bind (unpackNormalDNF n) = some [] := by
  rw [firstTwoNumber_decode]
  rfl

theorem firstTwoNumber_true_regression (n : ℕ) :
    (firstTwoNumber n (Encodable.encode (QF.top : QF (n + 1)))).bind (unpackNormalDNF n) = some [[]] := by
  rw [firstTwoNumber_decode]
  rfl

theorem step2Number_scope_zero_regression :
    (step2Number 0 (YasuharaLiterals.packDNF ([[Yasuhara.PositiveAtom.lt (Term.var 0) (Term.var 0)]] : Yasuhara.DNF 1))).bind
      (unpackNormalDNF 0) = some [[Yasuhara.Step2.NormalAtom.guard (.lt .zero .zero)]] := by
  rw [step2Number_decode]
  rfl

theorem splitFields_one_regression (n : ℕ) (k : PositiveCoefficient) (t : Term n) :
    splitFields n (k, ⟨1, by decide⟩, t) =
      [[Yasuhara.Step2.NormalAtom.guard (.cong 1 (by decide) t (Term.numeral 0)),
        Yasuhara.Step2.NormalAtom.residue k.val k.property 1 (by decide) 0]] := rfl

end YuTong.Presburger.ComputabilityFoundation.YasuharaStep2Computability
