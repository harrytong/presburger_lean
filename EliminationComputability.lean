module

public import DNFComputability

/-!
Primitive recursiveness of the existing Paper.eliminate function.
All finite-range and fold helpers are related by exact equality to the
existing implementation. 
Full formula recursion and truth-checker computability remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

namespace YuTong.Presburger.ComputabilityFoundation

theorem finRange_map_value {α : Type} (k : ℕ) (f : ℕ → α) :
    (List.finRange k).map (fun i => f i.val) = (List.range k).map f := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

theorem flatMap_as_fold {α β : Type} (xs : List α) (f : α → List β) :
    xs.foldr (fun x acc => f x ++ acc) [] = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa using congrArg (fun acc => f x ++ acc) ih

theorem flatMap_parameterized_primrec {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    (f : α → List β) (g : α → β → List γ) (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).flatMap (g a)) := by
  have hs : Primrec₂ (fun a (p : β × List γ) => g a p.1 ++ p.2) :=
    Primrec.list_append.comp (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have h : Primrec (fun a => (f a).foldr (fun x acc => g a x ++ acc) []) :=
    Primrec.list_foldr hf (Primrec.const []) hs
  exact Primrec.of_eq h (fun a => flatMap_as_fold (f a) (g a))

def allQFFold (n : ℕ) (qs : List (QF n)) : QF n := qs.foldr QF.conj .top

def anyQFFold (n : ℕ) (qs : List (QF n)) : QF n := qs.foldr QF.disj .bot

theorem allQFFold_eq (n : ℕ) (qs : List (QF n)) : allQFFold n qs = Paper.allQF qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simpa [allQFFold, Paper.allQF] using congrArg (QF.conj q) ih

theorem anyQFFold_eq (n : ℕ) (qs : List (QF n)) : anyQFFold n qs = Paper.anyQF qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simpa [anyQFFold, Paper.anyQF] using congrArg (QF.disj q) ih

theorem allQF_primrec (n : ℕ) : Primrec (@Paper.allQF n) := by
  have hs : Primrec₂ (fun (_ : List (QF n)) (p : QF n × QF n) => QF.conj p.1 p.2) :=
    Primrec.comp (qf_conj_primrec n) Primrec.snd
  have h : Primrec (allQFFold n) := Primrec.list_foldr Primrec.id (Primrec.const QF.top) hs
  exact Primrec.of_eq h (allQFFold_eq n)

theorem anyQF_primrec (n : ℕ) : Primrec (@Paper.anyQF n) := by
  have hs : Primrec₂ (fun (_ : List (QF n)) (p : QF n × QF n) => QF.disj p.1 p.2) :=
    Primrec.comp (qf_disj_primrec n) Primrec.snd
  have h : Primrec (anyQFFold n) := Primrec.list_foldr Primrec.id (Primrec.const QF.bot) hs
  exact Primrec.of_eq h (anyQFFold_eq n)

theorem guard_period_primrec (n : ℕ) : Primrec (@Paper.Guard.period n) := by
  have h : Primrec (fun p : GuardFields n =>
      Sum.casesOn (motive := fun _ => ℕ) p (fun _ => 1) (fun v => v.1.val)) :=
    sumCase_primrec _ _ _ Primrec.id (Primrec.const 1)
      (positiveCoefficient_value_primrec.comp (Primrec.fst.comp Primrec.snd))
  exact Primrec.of_eq (h.comp (guard_fields_primrec n)) (fun g => by cases g <;> rfl)

def specializeResidue (n : ℕ)
    (p : (PositiveCoefficient × Paper.Linear n × Paper.Linear n × Bool) × ℕ) : QF n :=
  let q := QF.atom (Atom.cong p.1.1.val p.1.1.property
    (p.1.2.1.specializeTerm p.2) (p.1.2.2.1.specializeTerm p.2))
  if p.1.2.2.2 then QF.neg q else q

theorem specializeResidue_primrec (n : ℕ) : Primrec (specializeResidue n) := by
  have hk : Primrec (fun p : (PositiveCoefficient × Paper.Linear n × Paper.Linear n × Bool) × ℕ => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have ha : Primrec (fun p : (PositiveCoefficient × Paper.Linear n × Paper.Linear n × Bool) × ℕ => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec (fun p : (PositiveCoefficient × Paper.Linear n × Paper.Linear n × Bool) × ℕ => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hn : Primrec (fun p : (PositiveCoefficient × Paper.Linear n × Paper.Linear n × Bool) × ℕ => p.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hq : Primrec (fun p : (PositiveCoefficient × Paper.Linear n × Paper.Linear n × Bool) × ℕ =>
      QF.atom (Atom.cong p.1.1.val p.1.1.property
        (p.1.2.1.specializeTerm p.2) (p.1.2.2.1.specializeTerm p.2))) :=
    (qf_atom_primrec n).comp ((atom_cong_primrec n).comp
      (hk.pair (((linear_specializeTerm_primrec n).comp ha Primrec.snd).pair
        ((linear_specializeTerm_primrec n).comp hb Primrec.snd))))
  exact Primrec.ite (Primrec.eq.comp hn (Primrec.const true)) ((qf_neg_primrec n).comp hq) hq

theorem guard_specialize_primrec (n : ℕ) : Primrec₂ (@Paper.Guard.specialize n) := by
  have h : Primrec (fun p : GuardFields n × ℕ =>
      Sum.casesOn (motive := fun _ => QF n) p.1 (fun q => q)
        (fun v => specializeResidue n (v, p.2))) :=
    sumCase_primrec _ _ _ Primrec.fst Primrec.snd
      ((specializeResidue_primrec n).comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))
  have hc : Primrec (fun p : Paper.Guard n × ℕ =>
      Sum.casesOn (motive := fun _ => QF n) (guardEquiv n p.1) (fun q => q)
        (fun v => specializeResidue n (v, p.2))) :=
    h.comp (((guard_fields_primrec n).comp Primrec.fst).pair Primrec.snd)
  exact Primrec.of_eq hc (fun p => by rcases p with ⟨g, r⟩; cases g <;> rfl)

def periodProductFold (n : ℕ) (gs : List (Paper.Guard n)) : ℕ :=
  gs.foldr (fun g acc => g.period * acc) 1

theorem periodProductFold_eq (n : ℕ) (gs : List (Paper.Guard n)) :
    periodProductFold n gs = Paper.periodProduct gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simpa [periodProductFold, Paper.periodProduct] using congrArg (fun k => g.period * k) ih

theorem periodProduct_primrec (n : ℕ) : Primrec (@Paper.periodProduct n) := by
  have hs : Primrec₂ (fun (_ : List (Paper.Guard n)) (p : Paper.Guard n × ℕ) => p.1.period * p.2) :=
    Primrec.nat_mul.comp ((guard_period_primrec n).comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have h : Primrec (periodProductFold n) := Primrec.list_foldr Primrec.id (Primrec.const 1) hs
  exact Primrec.of_eq h (periodProductFold_eq n)

theorem guardsAt_primrec (n : ℕ) : Primrec₂ (@Paper.guardsAt n) := by
  have hm : Primrec (fun p : List (Paper.Guard n) × ℕ => p.1.map (fun g => g.specialize p.2)) :=
    Primrec.list_map Primrec.fst ((guard_specialize_primrec n).comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  exact (allQF_primrec n).comp hm

theorem scaledBounds_primrec (n : ℕ) : Primrec (@Paper.scaledBounds n) := by
  have hs : Primrec₂ (fun (c : Paper.Clause n) b => Paper.scaleBound (Paper.coefficientProduct c.bounds) b) :=
    (scaleBound_primrec n).comp
      ((coefficientProduct_primrec n).comp ((clause_bounds_primrec n).comp Primrec.fst)) Primrec.snd
  exact Primrec.list_map (clause_bounds_primrec n) hs

theorem zeroTest_primrec (n : ℕ) : Primrec (@Paper.UnitBound.zeroTest n) :=
  (qf_atom_primrec n).comp ((atom_lt_primrec n).comp (unitBound_left_primrec n) (unitBound_right_primrec n))

def lowerAnchorsFold (n : ℕ) (bs : List (Paper.UnitBound n)) : List (Paper.Anchor n) :=
  bs.foldr (fun b acc => if b.lower then ⟨b.left, b.right⟩ :: acc else acc) []

theorem lowerAnchorsFold_eq (n : ℕ) (bs : List (Paper.UnitBound n)) :
    lowerAnchorsFold n bs = Paper.lowerAnchors bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (if b.lower then (⟨b.left, b.right⟩ : Paper.Anchor n) :: lowerAnchorsFold n bs else lowerAnchorsFold n bs) =
      (if b.lower then (⟨b.left, b.right⟩ : Paper.Anchor n) :: Paper.lowerAnchors bs else Paper.lowerAnchors bs)
    rw [ih]

theorem lowerAnchors_primrec (n : ℕ) : Primrec (@Paper.lowerAnchors n) := by
  have hb : Primrec (fun p : List (Paper.UnitBound n) × (Paper.UnitBound n × List (Paper.Anchor n)) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have ha : Primrec (fun p : List (Paper.UnitBound n) × (Paper.UnitBound n × List (Paper.Anchor n)) =>
      (⟨p.2.1.left, p.2.1.right⟩ : Paper.Anchor n)) :=
    (anchor_mk_primrec n).comp ((unitBound_left_primrec n).comp hb) ((unitBound_right_primrec n).comp hb)
  have hs : Primrec₂ (fun (_ : List (Paper.UnitBound n)) (p : Paper.UnitBound n × List (Paper.Anchor n)) =>
      if p.1.lower then (⟨p.1.left, p.1.right⟩ : Paper.Anchor n) :: p.2 else p.2) :=
    Primrec.ite (Primrec.eq.comp ((unitBound_lower_primrec n).comp hb) (Primrec.const true))
      (Primrec.list_cons.comp ha (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have h : Primrec (lowerAnchorsFold n) := Primrec.list_foldr Primrec.id (Primrec.const []) hs
  exact Primrec.of_eq h (lowerAnchorsFold_eq n)

theorem anchors_primrec (n : ℕ) : Primrec (@Paper.anchors n) :=
  Primrec.list_cons.comp (Primrec.const (⟨Term.zero, Term.zero⟩ : Paper.Anchor n)) (lowerAnchors_primrec n)

theorem candidateBound_primrec (n : ℕ) :
    Primrec₂ (fun (p : Paper.Anchor n × ℕ) b => Paper.candidateBound p.1 p.2 b) := by
  have ht : Primrec (fun p : (Paper.Anchor n × ℕ) × Paper.UnitBound n => Paper.candidateTerm p.1.1 p.1.2) :=
    Primrec.comp (candidateTerm_primrec n) Primrec.fst
  have ha : Primrec (fun p : (Paper.Anchor n × ℕ) × Paper.UnitBound n => p.1.1.right) :=
    (anchor_right_primrec n).comp (Primrec.fst.comp Primrec.fst)
  have hl : Primrec (fun p : (Paper.Anchor n × ℕ) × Paper.UnitBound n => p.2.left) :=
    (unitBound_left_primrec n).comp Primrec.snd
  have hr : Primrec (fun p : (Paper.Anchor n × ℕ) × Paper.UnitBound n => p.2.right) :=
    (unitBound_right_primrec n).comp Primrec.snd
  exact Primrec.ite (Primrec.eq.comp ((unitBound_lower_primrec n).comp Primrec.snd) (Primrec.const true))
    ((qf_atom_primrec n).comp ((atom_lt_primrec n).comp
      ((term_add_primrec n).comp hl ha) ((term_add_primrec n).comp ht hr)))
    ((qf_atom_primrec n).comp ((atom_lt_primrec n).comp
      ((term_add_primrec n).comp ht hl) ((term_add_primrec n).comp hr ha)))

/-- Positive inputs carry the same hypotheses as the existing bound solver. -/
abbrev BoundInput (n : ℕ) := List (Paper.UnitBound n) × (PositiveCoefficient × PositiveCoefficient) × ℕ

def boundList {n : ℕ} (p : BoundInput n) := p.1
def boundL {n : ℕ} (p : BoundInput n) := p.2.1.1
def boundN {n : ℕ} (p : BoundInput n) := p.2.1.2
def boundResidue {n : ℕ} (p : BoundInput n) := p.2.2

theorem boundList_primrec (n : ℕ) : Primrec (@boundList n) := Primrec.fst

theorem boundL_primrec (n : ℕ) : Primrec (@boundL n) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)

theorem boundN_primrec (n : ℕ) : Primrec (@boundN n) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)

theorem boundResidue_primrec (n : ℕ) : Primrec (@boundResidue n) := Primrec.snd.comp Primrec.snd

def positiveMul (a b : PositiveCoefficient) : PositiveCoefficient := ⟨a.val * b.val, Nat.mul_pos a.property b.property⟩

theorem positiveMul_primrec : Primrec₂ positiveMul := by
  apply Primrec.subtype_val_iff.mp
  exact Primrec.nat_mul.comp (positiveCoefficient_value_primrec.comp Primrec.fst)
    (positiveCoefficient_value_primrec.comp Primrec.snd)

def boundProduct {n : ℕ} (p : BoundInput n) : PositiveCoefficient := positiveMul (boundL p) (boundN p)

theorem boundProduct_primrec (n : ℕ) : Primrec (@boundProduct n) :=
  positiveMul_primrec.comp (boundL_primrec n) (boundN_primrec n)

def candidateData {n : ℕ} (p : BoundInput n) (v : Paper.Anchor n × ℕ) : QF n :=
  Paper.candidate (boundList p) (boundL p).val (boundN p).val (boundResidue p)
    (boundProduct p).property v.1 v.2

theorem candidateData_primrec (n : ℕ) : Primrec₂ (@candidateData n) := by
  have hp : Primrec (fun p : BoundInput n × (Paper.Anchor n × ℕ) => p.1) := Primrec.fst
  have hv : Primrec (fun p : BoundInput n × (Paper.Anchor n × ℕ) => p.2) := Primrec.snd
  have ht : Primrec (fun p : BoundInput n × (Paper.Anchor n × ℕ) => Paper.candidateTerm p.2.1 p.2.2) :=
    Primrec.comp (candidateTerm_primrec n) hv
  have ha : Primrec (fun p : BoundInput n × (Paper.Anchor n × ℕ) => p.2.1.right) :=
    (anchor_right_primrec n).comp (Primrec.fst.comp hv)
  have hk : Primrec (fun p : BoundInput n × (Paper.Anchor n × ℕ) => boundProduct p.1) :=
    (boundProduct_primrec n).comp hp
  have htarget : Primrec (fun p : BoundInput n × (Paper.Anchor n × ℕ) =>
      Term.add p.2.1.right (Term.numeral ((boundL p.1).val * boundResidue p.1))) :=
    (term_add_primrec n).comp ha ((numeral_primrec n).comp
      (Primrec.nat_mul.comp (positiveCoefficient_value_primrec.comp ((boundL_primrec n).comp hp))
        ((boundResidue_primrec n).comp hp)))
  have hpositive : Primrec (fun p : BoundInput n × (Paper.Anchor n × ℕ) =>
      QF.atom (Atom.lt p.2.1.right (Paper.candidateTerm p.2.1 p.2.2))) :=
    (qf_atom_primrec n).comp ((atom_lt_primrec n).comp ha ht)
  have hcong : Primrec (fun p : BoundInput n × (Paper.Anchor n × ℕ) =>
      QF.atom (Atom.cong (boundProduct p.1).val (boundProduct p.1).property
        (Paper.candidateTerm p.2.1 p.2.2)
        (Term.add p.2.1.right (Term.numeral ((boundL p.1).val * boundResidue p.1))))) :=
    (qf_atom_primrec n).comp ((atom_cong_primrec n).comp (hk.pair (ht.pair htarget)))
  have hbounds : Primrec (fun p : BoundInput n × (Paper.Anchor n × ℕ) =>
      (boundList p.1).map (Paper.candidateBound p.2.1 p.2.2)) :=
    Primrec.list_map ((boundList_primrec n).comp hp)
      ((candidateBound_primrec n).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact (allQF_primrec n).comp
    (Primrec.list_append.comp
      (Primrec.list_cons.comp hpositive (Primrec.list_cons.comp hcong (Primrec.const []))) hbounds)

/-- Natural-number enumeration is used only in the computability witness;
the exact ordered-list equivalence with finRange is proved below. -/
def candidateRow {n : ℕ} (p : BoundInput n) (a : Paper.Anchor n) : List (QF n) :=
  (List.range (boundProduct p).val).map (fun j => candidateData p (a, j))

theorem candidateRow_primrec (n : ℕ) : Primrec₂ (@candidateRow n) := by
  have hl : Primrec (fun p : BoundInput n × Paper.Anchor n => List.range (boundProduct p.1).val) :=
    Primrec.list_range.comp (positiveCoefficient_value_primrec.comp ((boundProduct_primrec n).comp Primrec.fst))
  have hg : Primrec₂ (fun (p : BoundInput n × Paper.Anchor n) j => candidateData p.1 (p.2, j)) :=
    (candidateData_primrec n).comp (Primrec.fst.comp Primrec.fst)
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.list_map hl hg

def candidateRows {n : ℕ} (p : BoundInput n) : List (QF n) :=
  (Paper.anchors (boundList p)).flatMap (candidateRow p)

theorem candidateRows_primrec (n : ℕ) : Primrec (@candidateRows n) :=
  flatMap_parameterized_primrec _ _ ((anchors_primrec n).comp (boundList_primrec n)) (candidateRow_primrec n)

def solveBoundsData {n : ℕ} (p : BoundInput n) : QF n :=
  .disj
    (.conj (.atom (.cong (boundN p).val (boundN p).property (Term.numeral 0) (Term.numeral (boundResidue p))))
      (Paper.allQF ((boundList p).map Paper.UnitBound.zeroTest)))
    (Paper.anyQF (candidateRows p))

theorem solveBoundsData_eq {n : ℕ} (p : BoundInput n) :
    solveBoundsData p = Paper.solveBounds (boundList p) (boundL p).val (boundN p).val (boundResidue p)
      (boundL p).property (boundN p).property := by
  simp only [solveBoundsData, candidateRows, Paper.solveBounds, finRange_map_value]
  rfl

theorem solveBoundsData_primrec (n : ℕ) : Primrec (@solveBoundsData n) := by
  have hz : Primrec (fun p : BoundInput n =>
      QF.atom (Atom.cong (boundN p).val (boundN p).property (Term.numeral 0) (Term.numeral (boundResidue p)))) :=
    (qf_atom_primrec n).comp ((atom_cong_primrec n).comp
      ((boundN_primrec n).pair ((Primrec.const (Term.numeral 0 : Term n)).pair
        ((numeral_primrec n).comp (boundResidue_primrec n)))))
  have hb : Primrec (fun p : BoundInput n => Paper.allQF ((boundList p).map Paper.UnitBound.zeroTest)) :=
    (allQF_primrec n).comp (Primrec.list_map (boundList_primrec n) ((zeroTest_primrec n).comp Primrec.snd))
  exact (qf_disj_primrec n).comp ((qf_conj_primrec n).comp hz hb)
    ((anyQF_primrec n).comp (candidateRows_primrec n))

/-- All numeric inputs vary; the positivity conditions are represented by
subtypes, not assumed as new unproved arithmetic obligations. -/
theorem solveBounds_primrec (n : ℕ) :
    Primrec (fun p : BoundInput n => Paper.solveBounds (boundList p) (boundL p).val (boundN p).val
      (boundResidue p) (boundL p).property (boundN p).property) :=
  Primrec.of_eq (solveBoundsData_primrec n) solveBoundsData_eq

def coefficientPositive {n : ℕ} (bs : List (Paper.WeightedBound n)) : PositiveCoefficient :=
  ⟨Paper.coefficientProduct bs, Paper.coefficientProduct_pos bs⟩

def periodPositive {n : ℕ} (gs : List (Paper.Guard n)) : PositiveCoefficient :=
  ⟨Paper.periodProduct gs, Paper.periodProduct_pos gs⟩

theorem coefficientPositive_primrec (n : ℕ) : Primrec (@coefficientPositive n) := by
  apply Primrec.subtype_val_iff.mp
  exact coefficientProduct_primrec n

theorem periodPositive_primrec (n : ℕ) : Primrec (@periodPositive n) := by
  apply Primrec.subtype_val_iff.mp
  exact periodProduct_primrec n

def clauseBoundInput {n : ℕ} (c : Paper.Clause n) (r : ℕ) : BoundInput n :=
  (Paper.scaledBounds c, (coefficientPositive c.bounds, periodPositive c.guards), r)

theorem clauseBoundInput_primrec (n : ℕ) : Primrec₂ (@clauseBoundInput n) :=
  ((scaledBounds_primrec n).comp Primrec.fst).pair
    ((((coefficientPositive_primrec n).comp ((clause_bounds_primrec n).comp Primrec.fst)).pair
      ((periodPositive_primrec n).comp ((clause_guards_primrec n).comp Primrec.fst))).pair Primrec.snd)

def clauseResidue {n : ℕ} (c : Paper.Clause n) (r : ℕ) : QF n :=
  .conj (Paper.guardsAt c.guards r) (solveBoundsData (clauseBoundInput c r))

theorem clauseResidue_primrec (n : ℕ) : Primrec₂ (@clauseResidue n) :=
  (qf_conj_primrec n).comp
    ((guardsAt_primrec n).comp ((clause_guards_primrec n).comp Primrec.fst) Primrec.snd)
    (Primrec.comp (solveBoundsData_primrec n) (clauseBoundInput_primrec n))

def eliminateClauseData {n : ℕ} (c : Paper.Clause n) : QF n :=
  Paper.anyQF ((List.range (Paper.periodProduct c.guards)).map (clauseResidue c))

theorem eliminateClauseData_eq {n : ℕ} (c : Paper.Clause n) :
    eliminateClauseData c = Paper.eliminateClause c := by
  calc
    eliminateClauseData c = Paper.anyQF
        ((List.finRange (Paper.periodProduct c.guards)).map (fun r => clauseResidue c r.val)) :=
      congrArg (@Paper.anyQF n) (finRange_map_value (Paper.periodProduct c.guards) (clauseResidue c)).symm
    _ = Paper.eliminateClause c := by
      apply congrArg (@Paper.anyQF n)
      apply congrArg (fun f : Fin (Paper.periodProduct c.guards) → QF n =>
        (List.finRange (Paper.periodProduct c.guards)).map f)
      funext r
      exact congrArg (QF.conj (Paper.guardsAt c.guards r.val))
        (solveBoundsData_eq (clauseBoundInput c r.val))

theorem eliminateClauseData_primrec (n : ℕ) : Primrec (@eliminateClauseData n) :=
  (anyQF_primrec n).comp
    (Primrec.list_map (Primrec.list_range.comp ((periodProduct_primrec n).comp (clause_guards_primrec n)))
      (clauseResidue_primrec n))

theorem eliminateClause_primrec (n : ℕ) : Primrec (@Paper.eliminateClause n) :=
  Primrec.of_eq (eliminateClauseData_primrec n) eliminateClauseData_eq

/-- Full one-variable existential elimination, using the unchanged algorithm. -/
theorem eliminate_primrec (n : ℕ) : Primrec (@Paper.eliminate n) :=
  (anyQF_primrec n).comp
    (Primrec.list_map ((toDNF_primrec n).comp Primrec.id (Primrec.const false))
      ((eliminateClause_primrec n).comp Primrec.snd))

theorem eliminateClause_computable (n : ℕ) : Computable (@Paper.eliminateClause n) :=
  (eliminateClause_primrec n).to_comp

theorem eliminate_computable (n : ℕ) : Computable (@Paper.eliminate n) :=
  (eliminate_primrec n).to_comp

theorem eliminateClause_computable_correct {n : ℕ} (c : Paper.Clause n) (ρ : Env n) :
    (Paper.eliminateClause c).eval ρ ↔ ∃ x : ℕ, c.eval x ρ :=
  Paper.eliminateClause_correct c ρ

theorem eliminate_computable_correct {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (Paper.eliminate q).eval ρ ↔ ∃ x : ℕ, q.eval (push x ρ) :=
  Paper.eliminate_correct q ρ

end YuTong.Presburger.ComputabilityFoundation
