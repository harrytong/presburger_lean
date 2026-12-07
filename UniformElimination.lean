module

public import UniformDNF

/-!
Uniform existential elimination on token codes, with scope as input.
Exact encoded agreement transfers the existing semantic correctness theorem.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

namespace YuTong.Presburger.ComputabilityFoundation
namespace UniformElimination

abbrev UnitCode := Bool × TermTokens × TermTokens
abbrev AnchorCode := TermTokens × TermTokens
abbrev Input := List UnitCode × (ℕ × ℕ) × ℕ

instance unitCodePrimcodable : Primcodable UnitCode := inferInstance
instance anchorCodePrimcodable : Primcodable AnchorCode := inferInstance
instance inputPrimcodable : Primcodable Input := inferInstance

def encodeQF {n : ℕ} (q : QF n) : TermTokens := CoreTranslation.encodeCore (qfToCore q)
def encodeUnit {n : ℕ} (b : Paper.UnitBound n) : UnitCode :=
  (b.lower, Encoding.encodeTerm b.left, Encoding.encodeTerm b.right)
def encodeAnchor {n : ℕ} (a : Paper.Anchor n) : AnchorCode :=
  (Encoding.encodeTerm a.left, Encoding.encodeTerm a.right)
def encodeInput {n : ℕ} (p : BoundInput n) : Input :=
  (p.1.map encodeUnit, (p.2.1.1.val, p.2.1.2.val), p.2.2)

def termAdd (s t : TermTokens) : TermTokens := .add :: (s ++ t)
def qConj (p q : TermTokens) : TermTokens := .conj :: (p ++ q)
def qDisj (p q : TermTokens) : TermTokens := .disj :: (p ++ q)
def qNeg (q : TermTokens) : TermTokens := .neg :: q

def qCong (k : ℕ) (s t : TermTokens) : TermTokens :=
  .indexStep :: .var :: (Encoding.encodeIndex k ++ s ++ t)

theorem termAdd_primrec : Primrec₂ termAdd :=
  Primrec.list_cons.comp (Primrec.const Encoding.Token.add) Primrec.list_append

theorem qConj_primrec : Primrec₂ qConj :=
  Primrec.list_cons.comp (Primrec.const Encoding.Token.conj) Primrec.list_append

theorem qDisj_primrec : Primrec₂ qDisj :=
  Primrec.list_cons.comp (Primrec.const Encoding.Token.disj) Primrec.list_append

theorem qNeg_primrec : Primrec qNeg :=
  Primrec.list_cons.comp (Primrec.const Encoding.Token.neg) Primrec.id

theorem qCong_primrec : Primrec (fun p : ℕ × TermTokens × TermTokens => qCong p.1 p.2.1 p.2.2) :=
  Primrec.list_cons.comp (Primrec.const Encoding.Token.indexStep)
    (Primrec.list_cons.comp (Primrec.const Encoding.Token.var)
      (Primrec.list_append.comp
        (Primrec.list_append.comp (encodeIndex_primrec.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)))

theorem termAdd_encode {n : ℕ} (s t : Term n) :
    termAdd (Encoding.encodeTerm s) (Encoding.encodeTerm t) = Encoding.encodeTerm (.add s t) := rfl

theorem qConj_encode {n : ℕ} (p q : QF n) : qConj (encodeQF p) (encodeQF q) = encodeQF (.conj p q) := rfl

theorem qDisj_encode {n : ℕ} (p q : QF n) : qDisj (encodeQF p) (encodeQF q) = encodeQF (.disj p q) := rfl

theorem qNeg_encode {n : ℕ} (q : QF n) : qNeg (encodeQF q) = encodeQF (.neg q) := rfl

theorem qCong_encode {n : ℕ} (k : ℕ) (hk : 0 < k) (s t : Term n) :
    qCong k (Encoding.encodeTerm s) (Encoding.encodeTerm t) = encodeQF (.atom (.cong k hk s t)) := rfl

theorem qLess_encode {n : ℕ} (s t : Term n) :
    UniformDNF.lessTokens (Encoding.encodeTerm s) (Encoding.encodeTerm t) = encodeQF (.atom (.lt s t)) := rfl

def numeral (k : ℕ) : TermTokens :=
  Nat.rec (motive := fun _ => TermTokens) [.zero] (fun _ code => .succ :: code) k

theorem numeral_primrec : Primrec numeral := by
  have hs : Primrec₂ (fun (_ : ℕ) (code : TermTokens) => Encoding.Token.succ :: code) :=
    Primrec.list_cons.comp (Primrec.const Encoding.Token.succ) Primrec.snd
  exact Primrec.nat_rec₁ ([Encoding.Token.zero] : TermTokens) hs

theorem numeral_encode (n k : ℕ) : numeral k = Encoding.encodeTerm (Term.numeral (n := n) k) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [numeral, Term.numeral, Encoding.encodeTerm] using congrArg (List.cons Encoding.Token.succ) ih

def scale (code : TermTokens) (k : ℕ) : TermTokens :=
  Nat.rec (motive := fun _ => TermTokens) [.zero] (fun _ acc => termAdd acc code) k

theorem scale_primrec : Primrec₂ scale := by
  have hs : Primrec₂ (fun (code : TermTokens) (p : ℕ × TermTokens) => termAdd p.2 code) :=
    termAdd_primrec.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  exact Primrec.nat_rec (Primrec.const [Encoding.Token.zero]) hs

theorem scale_encode {n : ℕ} (t : Term n) (k : ℕ) :
    scale (Encoding.encodeTerm t) k = Encoding.encodeTerm (Term.scale k t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change termAdd (scale (Encoding.encodeTerm t) k) (Encoding.encodeTerm t) =
      termAdd (Encoding.encodeTerm (Term.scale k t)) (Encoding.encodeTerm t)
    exact congrArg (fun code => termAdd code (Encoding.encodeTerm t)) ih

def all (qs : List TermTokens) : TermTokens := qs.foldr qConj [.indexStep, .zero]
def any (qs : List TermTokens) : TermTokens := qs.foldr qDisj [.indexStep, .succ]

theorem all_primrec : Primrec all := by
  have hs : Primrec₂ (fun (_ : List TermTokens) (p : TermTokens × TermTokens) => qConj p.1 p.2) :=
    qConj_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const [Encoding.Token.indexStep, Encoding.Token.zero]) hs

theorem any_primrec : Primrec any := by
  have hs : Primrec₂ (fun (_ : List TermTokens) (p : TermTokens × TermTokens) => qDisj p.1 p.2) :=
    qDisj_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const [Encoding.Token.indexStep, Encoding.Token.succ]) hs

theorem all_encode {n : ℕ} (qs : List (QF n)) : all (qs.map encodeQF) = encodeQF (Paper.allQF qs) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change qConj (encodeQF q) (all (qs.map encodeQF)) = qConj (encodeQF q) (encodeQF (Paper.allQF qs))
    exact congrArg (qConj (encodeQF q)) ih

theorem any_encode {n : ℕ} (qs : List (QF n)) : any (qs.map encodeQF) = encodeQF (Paper.anyQF qs) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change qDisj (encodeQF q) (any (qs.map encodeQF)) = qDisj (encodeQF q) (encodeQF (Paper.anyQF qs))
    exact congrArg (qDisj (encodeQF q)) ih

def specializeLinear (a : LinearCodeValue) (r : ℕ) : TermTokens := termAdd (scale (numeral r) a.1) a.2

theorem specializeLinear_primrec : Primrec₂ specializeLinear :=
  termAdd_primrec.comp
    (scale_primrec.comp (numeral_primrec.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst)

theorem specializeLinear_encode {n : ℕ} (a : Paper.Linear n) (r : ℕ) :
    specializeLinear (encodeLinearValue a) r = Encoding.encodeTerm (a.specializeTerm r) := by
  simp [specializeLinear, encodeLinearValue, numeral_encode n, scale_encode,
    Paper.Linear.specializeTerm, termAdd_encode]

def period (g : UniformDNF.GuardCode) : ℕ :=
  Sum.casesOn (motive := fun _ => ℕ) g (fun _ => 1) (fun v => v.1)

theorem period_primrec : Primrec period :=
  sumCase_primrec _ _ _ Primrec.id (Primrec.const 1) (Primrec.fst.comp Primrec.snd)

theorem period_encode {n : ℕ} (g : Paper.Guard n) : period (UniformDNF.encodeGuard g) = g.period := by
  cases g <;> rfl

def residueSpecialize (p : (ℕ × LinearCodeValue × LinearCodeValue × Bool) × ℕ) : TermTokens :=
  let q := qCong p.1.1 (specializeLinear p.1.2.1 p.2) (specializeLinear p.1.2.2.1 p.2)
  if p.1.2.2.2 then qNeg q else q

theorem residueSpecialize_primrec : Primrec residueSpecialize := by
  have hk : Primrec (fun p : (ℕ × LinearCodeValue × LinearCodeValue × Bool) × ℕ => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have ha : Primrec (fun p : (ℕ × LinearCodeValue × LinearCodeValue × Bool) × ℕ => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec (fun p : (ℕ × LinearCodeValue × LinearCodeValue × Bool) × ℕ => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hn : Primrec (fun p : (ℕ × LinearCodeValue × LinearCodeValue × Bool) × ℕ => p.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hq : Primrec (fun p : (ℕ × LinearCodeValue × LinearCodeValue × Bool) × ℕ =>
      qCong p.1.1 (specializeLinear p.1.2.1 p.2) (specializeLinear p.1.2.2.1 p.2)) :=
    qCong_primrec.comp (hk.pair ((specializeLinear_primrec.comp ha Primrec.snd).pair
      (specializeLinear_primrec.comp hb Primrec.snd)))
  exact Primrec.ite (Primrec.eq.comp hn (Primrec.const true)) (qNeg_primrec.comp hq) hq

def specialize (g : UniformDNF.GuardCode) (r : ℕ) : TermTokens :=
  Sum.casesOn (motive := fun _ => TermTokens) g (fun q => q) (fun v => residueSpecialize (v, r))

theorem specialize_primrec : Primrec₂ specialize :=
  sumCase_primrec _ _ _ Primrec.fst Primrec.snd
    (residueSpecialize_primrec.comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))

theorem specialize_encode {n : ℕ} (g : Paper.Guard n) (r : ℕ) :
    specialize (UniformDNF.encodeGuard g) r = encodeQF (g.specialize r) := by
  cases g with
  | test q => rfl
  | residue k hk a b neg =>
    cases neg <;>
      simp [specialize, UniformDNF.encodeGuard, residueSpecialize, specializeLinear_encode,
        qCong_encode k hk, qNeg_encode, Paper.Guard.specialize]

def periodProduct (gs : List UniformDNF.GuardCode) : ℕ := gs.foldr (fun g acc => period g * acc) 1

theorem periodProduct_primrec : Primrec periodProduct := by
  have hs : Primrec₂ (fun (_ : List UniformDNF.GuardCode) (p : UniformDNF.GuardCode × ℕ) => period p.1 * p.2) :=
    Primrec.nat_mul.comp (period_primrec.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const 1) hs

theorem periodProduct_encode {n : ℕ} (gs : List (Paper.Guard n)) :
    periodProduct (gs.map UniformDNF.encodeGuard) = Paper.periodProduct gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simpa [periodProduct, Paper.periodProduct, period_encode] using congrArg (fun k => g.period * k) ih

def coefficientProduct (bs : List UniformDNF.BoundCode) : ℕ := bs.foldr (fun b acc => b.2.1 * acc) 1

theorem coefficientProduct_primrec : Primrec coefficientProduct := by
  have hs : Primrec₂ (fun (_ : List UniformDNF.BoundCode) (p : UniformDNF.BoundCode × ℕ) => p.1.2.1 * p.2) :=
    Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const 1) hs

theorem coefficientProduct_encode {n : ℕ} (bs : List (Paper.WeightedBound n)) :
    coefficientProduct (bs.map UniformDNF.encodeBound) = Paper.coefficientProduct bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simpa [coefficientProduct, Paper.coefficientProduct, UniformDNF.encodeBound] using
      congrArg (fun k => b.coefficient * k) ih

def scaleBound (L : ℕ) (b : UniformDNF.BoundCode) : UnitCode :=
  (b.1, scale b.2.2.1 (L / b.2.1), scale b.2.2.2 (L / b.2.1))

theorem scaleBound_primrec : Primrec₂ scaleBound := by
  have hf : Primrec (fun p : ℕ × UniformDNF.BoundCode => p.1 / p.2.2.1) :=
    Primrec.nat_div.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.fst.comp Primrec.snd).pair
    ((scale_primrec.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hf).pair
      (scale_primrec.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hf))

theorem scaleBound_encode {n : ℕ} (L : ℕ) (b : Paper.WeightedBound n) :
    scaleBound L (UniformDNF.encodeBound b) = encodeUnit (Paper.scaleBound L b) := by
  simp [scaleBound, UniformDNF.encodeBound, encodeUnit, Paper.scaleBound, scale_encode]

def scaledBounds (c : UniformDNF.ClauseCode) : List UnitCode := c.2.map (scaleBound (coefficientProduct c.2))

theorem scaledBounds_primrec : Primrec scaledBounds :=
  Primrec.list_map Primrec.snd
    (scaleBound_primrec.comp (coefficientProduct_primrec.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)

theorem scaledBounds_encode {n : ℕ} (c : Paper.Clause n) :
    scaledBounds (UniformDNF.encodeClause c) = (Paper.scaledBounds c).map encodeUnit := by
  unfold scaledBounds
  change (c.bounds.map UniformDNF.encodeBound).map
    (scaleBound (coefficientProduct (c.bounds.map UniformDNF.encodeBound))) = _
  rw [coefficientProduct_encode]
  simp only [Paper.scaledBounds, List.map_map, Function.comp_def, scaleBound_encode]

def zeroTest (b : UnitCode) : TermTokens := UniformDNF.lessTokens b.2.1 b.2.2

theorem zeroTest_primrec : Primrec zeroTest :=
  UniformDNF.lessTokens_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

theorem zeroTest_encode {n : ℕ} (b : Paper.UnitBound n) : zeroTest (encodeUnit b) = encodeQF b.zeroTest := rfl

def lowerAnchors (bs : List UnitCode) : List AnchorCode :=
  bs.foldr (fun b acc => if b.1 then (b.2.1, b.2.2) :: acc else acc) []

theorem lowerAnchors_primrec : Primrec lowerAnchors := by
  have hb : Primrec (fun p : List UnitCode × (UnitCode × List AnchorCode) => p.2.1) := Primrec.fst.comp Primrec.snd
  have ha : Primrec (fun p : List UnitCode × (UnitCode × List AnchorCode) => (p.2.1.2.1, p.2.1.2.2)) :=
    (Primrec.fst.comp (Primrec.snd.comp hb)).pair (Primrec.snd.comp (Primrec.snd.comp hb))
  have hs : Primrec₂ (fun (_ : List UnitCode) (p : UnitCode × List AnchorCode) =>
      if p.1.1 then (p.1.2.1, p.1.2.2) :: p.2 else p.2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hb) (Primrec.const true))
      (Primrec.list_cons.comp ha (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const []) hs

theorem lowerAnchors_encode {n : ℕ} (bs : List (Paper.UnitBound n)) :
    lowerAnchors (bs.map encodeUnit) = (Paper.lowerAnchors bs).map encodeAnchor := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases hb : b.lower <;>
      simpa [lowerAnchors, Paper.lowerAnchors, encodeUnit, encodeAnchor, hb] using ih

def anchors (bs : List UnitCode) : List AnchorCode := ([Encoding.Token.zero], [Encoding.Token.zero]) :: lowerAnchors bs

theorem anchors_primrec : Primrec anchors :=
  Primrec.list_cons.comp (Primrec.const ([Encoding.Token.zero], [Encoding.Token.zero])) lowerAnchors_primrec

theorem anchors_encode {n : ℕ} (bs : List (Paper.UnitBound n)) :
    anchors (bs.map encodeUnit) = (Paper.anchors bs).map encodeAnchor := by
  simp [anchors, Paper.anchors, lowerAnchors_encode, encodeAnchor, Encoding.encodeTerm]

def candidateTerm (a : AnchorCode) (j : ℕ) : TermTokens := termAdd a.1 (numeral (j + 1))

theorem candidateTerm_primrec : Primrec₂ candidateTerm :=
  termAdd_primrec.comp (Primrec.fst.comp Primrec.fst) (numeral_primrec.comp (Primrec.succ.comp Primrec.snd))

theorem candidateTerm_encode {n : ℕ} (a : Paper.Anchor n) (j : ℕ) :
    candidateTerm (encodeAnchor a) j = Encoding.encodeTerm (Paper.candidateTerm a j) := by
  simp [candidateTerm, encodeAnchor, numeral_encode n, Paper.candidateTerm, termAdd_encode]

def candidateBound (p : AnchorCode × ℕ) (b : UnitCode) : TermTokens :=
  if b.1 then UniformDNF.lessTokens (termAdd b.2.1 p.1.2) (termAdd (candidateTerm p.1 p.2) b.2.2)
  else UniformDNF.lessTokens (termAdd (candidateTerm p.1 p.2) b.2.1) (termAdd b.2.2 p.1.2)

theorem candidateBound_primrec : Primrec₂ candidateBound := by
  have ht : Primrec (fun p : (AnchorCode × ℕ) × UnitCode => candidateTerm p.1.1 p.1.2) :=
    candidateTerm_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  have ha : Primrec (fun p : (AnchorCode × ℕ) × UnitCode => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hl : Primrec (fun p : (AnchorCode × ℕ) × UnitCode => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr : Primrec (fun p : (AnchorCode × ℕ) × UnitCode => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
    (UniformDNF.lessTokens_primrec.comp (termAdd_primrec.comp hl ha) (termAdd_primrec.comp ht hr))
    (UniformDNF.lessTokens_primrec.comp (termAdd_primrec.comp ht hl) (termAdd_primrec.comp hr ha))

theorem candidateBound_encode {n : ℕ} (a : Paper.Anchor n) (j : ℕ) (b : Paper.UnitBound n) :
    candidateBound (encodeAnchor a, j) (encodeUnit b) = encodeQF (Paper.candidateBound a j b) := by
  cases hb : b.lower <;>
    simp [candidateBound, encodeUnit, encodeAnchor, Paper.candidateBound, hb, candidateTerm,
      Paper.candidateTerm, numeral_encode n, termAdd_encode, qLess_encode]

def inputProduct (p : Input) : ℕ := p.2.1.1 * p.2.1.2

theorem inputProduct_primrec : Primrec inputProduct :=
  Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))

def candidate (p : Input) (v : AnchorCode × ℕ) : TermTokens :=
  all ([UniformDNF.lessTokens v.1.2 (candidateTerm v.1 v.2),
    qCong (inputProduct p) (candidateTerm v.1 v.2) (termAdd v.1.2 (numeral (p.2.1.1 * p.2.2)))] ++
      p.1.map (candidateBound v))

theorem candidate_primrec : Primrec₂ candidate := by
  have hp : Primrec (fun p : Input × (AnchorCode × ℕ) => p.1) := Primrec.fst
  have hv : Primrec (fun p : Input × (AnchorCode × ℕ) => p.2) := Primrec.snd
  have ht : Primrec (fun p : Input × (AnchorCode × ℕ) => candidateTerm p.2.1 p.2.2) :=
    candidateTerm_primrec.comp (Primrec.fst.comp hv) (Primrec.snd.comp hv)
  have ha : Primrec (fun p : Input × (AnchorCode × ℕ) => p.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp hv)
  have hL : Primrec (fun p : Input × (AnchorCode × ℕ) => p.1.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp hp))
  have hr : Primrec (fun p : Input × (AnchorCode × ℕ) => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp hp)
  have htarget : Primrec (fun p : Input × (AnchorCode × ℕ) => termAdd p.2.1.2 (numeral (p.1.2.1.1 * p.1.2.2))) :=
    termAdd_primrec.comp ha (numeral_primrec.comp (Primrec.nat_mul.comp hL hr))
  have hpositive : Primrec (fun p : Input × (AnchorCode × ℕ) => UniformDNF.lessTokens p.2.1.2 (candidateTerm p.2.1 p.2.2)) :=
    UniformDNF.lessTokens_primrec.comp ha ht
  have hcong : Primrec (fun p : Input × (AnchorCode × ℕ) =>
      qCong (inputProduct p.1) (candidateTerm p.2.1 p.2.2) (termAdd p.2.1.2 (numeral (p.1.2.1.1 * p.1.2.2)))) :=
    qCong_primrec.comp ((inputProduct_primrec.comp hp).pair (ht.pair htarget))
  have hbounds : Primrec (fun p : Input × (AnchorCode × ℕ) => p.1.1.map (candidateBound p.2)) :=
    Primrec.list_map (Primrec.fst.comp hp)
      (candidateBound_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact all_primrec.comp (Primrec.list_append.comp
    (Primrec.list_cons.comp hpositive (Primrec.list_cons.comp hcong (Primrec.const []))) hbounds)

theorem candidate_encode {n : ℕ} (p : BoundInput n) (a : Paper.Anchor n) (j : ℕ) :
    candidate (encodeInput p) (encodeAnchor a, j) = encodeQF (candidateData p (a, j)) := by
  unfold candidate candidateData Paper.candidate
  rw [← all_encode]
  apply congrArg all
  simp only [encodeInput, inputProduct, boundList, boundL, boundN, boundResidue,
    List.map_append, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def, candidateBound_encode, candidateTerm_encode]
  simp [← qLess_encode, ← qCong_encode, ← termAdd_encode, numeral_encode n, encodeAnchor]

def candidateRow (p : Input) (a : AnchorCode) : List TermTokens :=
  (List.range (inputProduct p)).map (fun j => candidate p (a, j))

theorem candidateRow_primrec : Primrec₂ candidateRow := by
  have hl : Primrec (fun p : Input × AnchorCode => List.range (inputProduct p.1)) :=
    Primrec.list_range.comp (inputProduct_primrec.comp Primrec.fst)
  have hg : Primrec₂ (fun (p : Input × AnchorCode) j => candidate p.1 (p.2, j)) :=
    candidate_primrec.comp (Primrec.fst.comp Primrec.fst) ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.list_map hl hg

theorem candidateRow_encode {n : ℕ} (p : BoundInput n) (a : Paper.Anchor n) :
    candidateRow (encodeInput p) (encodeAnchor a) =
      (ComputabilityFoundation.candidateRow p a).map encodeQF := by
  unfold candidateRow ComputabilityFoundation.candidateRow
  change (List.range (boundProduct p).val).map (fun j => candidate (encodeInput p) (encodeAnchor a, j)) =
    ((List.range (boundProduct p).val).map (fun j => candidateData p (a, j))).map encodeQF
  simp only [List.map_map, Function.comp_def, candidate_encode]

def candidateRows (p : Input) : List TermTokens := (anchors p.1).flatMap (candidateRow p)

theorem candidateRows_primrec : Primrec candidateRows :=
  flatMap_parameterized_primrec _ _ (anchors_primrec.comp Primrec.fst) candidateRow_primrec

theorem candidateRows_encode {n : ℕ} (p : BoundInput n) :
    candidateRows (encodeInput p) = (ComputabilityFoundation.candidateRows p).map encodeQF := by
  unfold candidateRows ComputabilityFoundation.candidateRows
  change (anchors ((boundList p).map encodeUnit)).flatMap (candidateRow (encodeInput p)) =
    ((Paper.anchors (boundList p)).flatMap (ComputabilityFoundation.candidateRow p)).map encodeQF
  rw [anchors_encode]
  simp only [List.flatMap_map, List.map_flatMap, candidateRow_encode]

def solve (p : Input) : TermTokens :=
  qDisj (qConj (qCong p.2.1.2 (numeral 0) (numeral p.2.2)) (all (p.1.map zeroTest)))
    (any (candidateRows p))

theorem solve_primrec : Primrec solve := by
  have hn : Primrec (fun p : Input => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hr : Primrec (fun p : Input => p.2.2) := Primrec.snd.comp Primrec.snd
  have hz : Primrec (fun p : Input => qCong p.2.1.2 (numeral 0) (numeral p.2.2)) :=
    qCong_primrec.comp (hn.pair ((Primrec.const (numeral 0)).pair (numeral_primrec.comp hr)))
  have hb : Primrec (fun p : Input => all (p.1.map zeroTest)) :=
    all_primrec.comp (Primrec.list_map Primrec.fst (zeroTest_primrec.comp Primrec.snd))
  exact qDisj_primrec.comp (qConj_primrec.comp hz hb) (any_primrec.comp candidateRows_primrec)

theorem solve_encode {n : ℕ} (p : BoundInput n) : solve (encodeInput p) = encodeQF (solveBoundsData p) := by
  unfold solve solveBoundsData
  rw [candidateRows_encode, any_encode]
  simp [encodeInput, boundList, boundN, boundResidue,
    List.map_map, Function.comp_def, zeroTest_encode,
    ← all_encode, numeral_encode n, ← qCong_encode, ← qConj_encode, ← qDisj_encode]

def guardsAt (gs : List UniformDNF.GuardCode) (r : ℕ) : TermTokens := all (gs.map (fun g => specialize g r))

theorem guardsAt_primrec : Primrec₂ guardsAt := by
  have hm : Primrec (fun p : List UniformDNF.GuardCode × ℕ => p.1.map (fun g => specialize g p.2)) :=
    Primrec.list_map Primrec.fst (specialize_primrec.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  exact all_primrec.comp hm

theorem guardsAt_encode {n : ℕ} (gs : List (Paper.Guard n)) (r : ℕ) :
    guardsAt (gs.map UniformDNF.encodeGuard) r = encodeQF (Paper.guardsAt gs r) := by
  simp [guardsAt, Paper.guardsAt, List.map_map, Function.comp_def, specialize_encode, ← all_encode]

def clauseInput (c : UniformDNF.ClauseCode) (r : ℕ) : Input :=
  (scaledBounds c, (coefficientProduct c.2, periodProduct c.1), r)

theorem clauseInput_primrec : Primrec₂ clauseInput :=
  (scaledBounds_primrec.comp Primrec.fst).pair
    (((coefficientProduct_primrec.comp (Primrec.snd.comp Primrec.fst)).pair
      (periodProduct_primrec.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd)

theorem clauseInput_encode {n : ℕ} (c : Paper.Clause n) (r : ℕ) :
    clauseInput (UniformDNF.encodeClause c) r = encodeInput (clauseBoundInput c r) := by
  unfold clauseInput
  rw [scaledBounds_encode]
  simp [encodeInput, clauseBoundInput, coefficientPositive, periodPositive,
    UniformDNF.encodeClause, coefficientProduct_encode, periodProduct_encode]

def clauseResidue (c : UniformDNF.ClauseCode) (r : ℕ) : TermTokens :=
  qConj (guardsAt c.1 r) (solve (clauseInput c r))

theorem clauseResidue_primrec : Primrec₂ clauseResidue :=
  qConj_primrec.comp (guardsAt_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.comp solve_primrec clauseInput_primrec)

theorem clauseResidue_encode {n : ℕ} (c : Paper.Clause n) (r : ℕ) :
    clauseResidue (UniformDNF.encodeClause c) r = encodeQF (ComputabilityFoundation.clauseResidue c r) := by
  unfold clauseResidue ComputabilityFoundation.clauseResidue
  rw [clauseInput_encode, solve_encode]
  change qConj (guardsAt (c.guards.map UniformDNF.encodeGuard) r) (encodeQF (solveBoundsData (clauseBoundInput c r))) = _
  rw [guardsAt_encode]
  rfl

def eliminateClause (c : UniformDNF.ClauseCode) : TermTokens :=
  any ((List.range (periodProduct c.1)).map (clauseResidue c))

theorem eliminateClause_primrec : Primrec eliminateClause :=
  any_primrec.comp (Primrec.list_map (Primrec.list_range.comp (periodProduct_primrec.comp Primrec.fst))
    clauseResidue_primrec)

theorem eliminateClause_encode {n : ℕ} (c : Paper.Clause n) :
    eliminateClause (UniformDNF.encodeClause c) = encodeQF (Paper.eliminateClause c) := by
  rw [← eliminateClauseData_eq c]
  unfold eliminateClause eliminateClauseData
  change any ((List.range (periodProduct (c.guards.map UniformDNF.encodeGuard))).map
    (clauseResidue (UniformDNF.encodeClause c))) = _
  rw [periodProduct_encode, ← any_encode]
  simp only [List.map_map, Function.comp_def]
  apply congrArg any
  apply congrArg (fun f : ℕ → TermTokens =>
    (List.range (Paper.periodProduct c.guards)).map f)
  funext r
  exact clauseResidue_encode c r

def eliminateClauses (cs : UniformDNF.Clauses) : TermTokens := any (cs.map eliminateClause)

theorem eliminateClauses_primrec : Primrec eliminateClauses :=
  any_primrec.comp (Primrec.list_map Primrec.id (eliminateClause_primrec.comp Primrec.snd))

theorem eliminateClauses_encode {n : ℕ} (cs : List (Paper.Clause n)) :
    eliminateClauses (UniformDNF.encodeClauses cs) = encodeQF (Paper.anyQF (cs.map Paper.eliminateClause)) := by
  simp [eliminateClauses, UniformDNF.encodeClauses, List.map_map, Function.comp_def,
    eliminateClause_encode, ← any_encode]

/-- Uniform elimination rejects malformed input using the canonical QF decoder. -/
def eliminateCode (n : ℕ) (code : TermTokens) : Option TermTokens :=
  (UniformDNF.toDNFCode n code false).map eliminateClauses

theorem eliminateCode_primrec : Primrec₂ eliminateCode := by
  have hd : Primrec (fun p : ℕ × TermTokens => UniformDNF.toDNFCode p.1 p.2 false) :=
    UniformDNF.toDNFCode_primrec.comp (Primrec.fst.pair (Primrec.snd.pair (Primrec.const false)))
  exact (Primrec.option_map₁ eliminateClauses_primrec).comp hd

theorem eliminateCode_encode {n : ℕ} (q : QF (n + 1)) :
    eliminateCode n (encodeQF q) = some (encodeQF (Paper.eliminate q)) := by
  unfold eliminateCode encodeQF
  rw [UniformDNF.toDNFCode_encode]
  exact congrArg some (eliminateClauses_encode (Paper.toDNF q false))

theorem eliminateCode_correct (n : ℕ) (code : TermTokens) :
    eliminateCode n code = (scopeQFDecode (n + 1) code).map (fun q => encodeQF (Paper.eliminate q)) := by
  unfold eliminateCode
  rw [UniformDNF.toDNFCode_correct]
  cases scopeQFDecode (n + 1) code with
  | none => rfl
  | some q => exact congrArg some (eliminateClauses_encode (Paper.toDNF q false))

/-- The original eliminator appears directly in the uniform theorem. -/
theorem encodedEliminate_uniform_primrec :
    Primrec (fun p : ℕ × TermTokens =>
      (scopeQFDecode (p.1 + 1) p.2).map (fun q => encodeQF (Paper.eliminate q))) :=
  Primrec.of_eq eliminateCode_primrec (fun p => eliminateCode_correct p.1 p.2)

theorem eliminateCode_computable : Computable₂ eliminateCode := eliminateCode_primrec.to_comp

theorem eliminateCode_sound (n : ℕ) (code out : TermTokens)
    (h : eliminateCode n code = some out) :
    ∃ q : QF (n + 1), scopeQFDecode (n + 1) code = some q ∧ out = encodeQF (Paper.eliminate q) := by
  rw [eliminateCode_correct] at h
  cases hd : scopeQFDecode (n + 1) code with
  | none => simp [hd] at h
  | some q =>
    have he : encodeQF (Paper.eliminate q) = out := by simpa [hd] using h
    exact ⟨q, rfl, he.symm⟩

theorem eliminateCode_decodes {n : ℕ} (q : QF (n + 1)) :
    (eliminateCode n (encodeQF q)).bind (scopeQFDecode n) = some (Paper.eliminate q) := by
  rw [eliminateCode_encode]
  change scopeQFDecode n (encodeQF (Paper.eliminate q)) = _
  exact scopeQFDecode_encode (Paper.eliminate q)

theorem eliminateCode_valid (n : ℕ) (code out : TermTokens)
    (h : eliminateCode n code = some out) : scopeQFValid n out = true := by
  obtain ⟨q, _, ho⟩ := eliminateCode_sound n code out h
  rw [ho]
  exact scopeQFValid_encode (Paper.eliminate q)

/-- Accepted output has the existential semantics of its actual decoded input. -/
theorem eliminateCode_semantics (n : ℕ) (code out : TermTokens)
    (h : eliminateCode n code = some out) :
    ∃ q : QF (n + 1), ∃ r : QF n,
      scopeQFDecode (n + 1) code = some q ∧ scopeQFDecode n out = some r ∧
      ∀ ρ : Env n, r.eval ρ ↔ ∃ x : ℕ, q.eval (push x ρ) := by
  obtain ⟨q, hq, ho⟩ := eliminateCode_sound n code out h
  refine ⟨q, Paper.eliminate q, hq, ?_, ?_⟩
  · rw [ho]
    exact scopeQFDecode_encode (Paper.eliminate q)
  · intro ρ
    exact Paper.eliminate_correct q ρ

end UniformElimination
end YuTong.Presburger.ComputabilityFoundation
