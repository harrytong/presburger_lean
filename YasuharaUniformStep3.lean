module

public import YasuharaUniformStep2
public import YasuharaStep3Computability

/-!
Scope-uniform Step 3. Raw term fields retain the existing numeric encoding.
The scope-independent congruence solver is reused without alteration.
Validation runs before clause processing, including on rejected clauses.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaUniformStep3

structure Bounds where
  coefficient : ℕ
  positive : 0 < coefficient
  residual : TermTokens
  uppers : List TermTokens
  lowers : List TermTokens

structure Prepared where
  guards : List YasuharaUniformLiterals.PositiveCode
  bounds : Bounds
  congruences : List Yasuhara.Step3.Constraint

structure Clause where
  guards : List YasuharaUniformLiterals.PositiveCode
  bounds : Bounds
  congruence : Option Yasuhara.Step3.Constraint

abbrev DNF := List Clause

def emptyBounds : Bounds := ⟨1, by decide, [.zero], [], []⟩
def emptyPrepared : Prepared := ⟨[], emptyBounds, []⟩

def raiseTarget (b : Bounds) (k : ℕ) (r t : TermTokens) : TermTokens :=
  YasuharaUniformLiterals.addCode (YasuharaUniformStep2.scaleCode k t)
    (YasuharaUniformStep2.scaleCode b.coefficient r)

def freshTarget (b : Bounds) (k : ℕ) (_r s : TermTokens) : TermTokens :=
  YasuharaUniformLiterals.addCode (YasuharaUniformStep2.scaleCode b.coefficient s)
    (YasuharaUniformStep2.scaleCode k b.residual)

def enlarge (b : Bounds) (k : ℕ) (hk : 0 < k) (r : TermTokens) : Bounds :=
  ⟨k * b.coefficient, Nat.mul_pos hk b.positive,
    YasuharaUniformLiterals.addCode (YasuharaUniformStep2.scaleCode k b.residual)
      (YasuharaUniformStep2.scaleCode b.coefficient r),
    b.uppers.map (raiseTarget b k r), b.lowers.map (raiseTarget b k r)⟩

def insertBound (b : Bounds) (lower : Bool) (k : ℕ) (hk : 0 < k)
    (r s : TermTokens) : Bounds :=
  let e := enlarge b k hk r
  if lower then { e with lowers := freshTarget b k r s :: e.lowers }
  else { e with uppers := freshTarget b k r s :: e.uppers }

abbrev BoundsFields := PositiveCoefficient × TermTokens × List (TermTokens) × List (TermTokens)

def boundsEquiv : Bounds ≃ BoundsFields  where
  toFun b := (⟨b.coefficient, b.positive⟩, b.residual, b.uppers, b.lowers)
  invFun p := ⟨p.1.val, p.1.property, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv b := by cases b; rfl
  right_inv p := by rcases p with ⟨⟨k, hk⟩, r, u, l⟩; rfl

instance boundsPrimcodable : Primcodable (Bounds) :=
  Primcodable.ofEquiv (BoundsFields ) (boundsEquiv )

theorem bounds_fields_primrec : Primrec (boundsEquiv ) := Primrec.of_equiv

theorem bounds_fromFields_primrec : Primrec (boundsEquiv ).symm := Primrec.of_equiv_symm

theorem bounds_positive_primrec :
    Primrec (fun b : Bounds => (⟨b.coefficient, b.positive⟩ : PositiveCoefficient)) :=
  Primrec.fst.comp (bounds_fields_primrec )

theorem bounds_coefficient_primrec : Primrec (Bounds.coefficient ) :=
  positiveCoefficient_value_primrec.comp (bounds_positive_primrec )

theorem bounds_residual_primrec : Primrec (Bounds.residual ) :=
  Primrec.fst.comp (Primrec.snd.comp (bounds_fields_primrec ))

theorem bounds_uppers_primrec : Primrec (Bounds.uppers ) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (bounds_fields_primrec )))

theorem bounds_lowers_primrec : Primrec (Bounds.lowers ) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (bounds_fields_primrec )))

abbrev TargetFields := Bounds × ℕ × TermTokens × TermTokens

theorem raiseTarget_primrec :
    Primrec (fun p : TargetFields  => raiseTarget p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  YasuharaUniformLiterals.addCode_primrec.comp
    (YasuharaUniformStep2.scaleCode_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (YasuharaUniformStep2.scaleCode_primrec.comp ((bounds_coefficient_primrec ).comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))

theorem freshTarget_primrec :
    Primrec (fun p : TargetFields  => freshTarget p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  YasuharaUniformLiterals.addCode_primrec.comp
    (YasuharaUniformStep2.scaleCode_primrec.comp ((bounds_coefficient_primrec ).comp Primrec.fst)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (YasuharaUniformStep2.scaleCode_primrec.comp (Primrec.fst.comp Primrec.snd) ((bounds_residual_primrec ).comp Primrec.fst))

abbrev EnlargeFields := Bounds × PositiveCoefficient × TermTokens

def enlargeFields (p : EnlargeFields ) : Bounds :=
  enlarge p.1 p.2.1.val p.2.1.property p.2.2

theorem enlargeFields_primrec : Primrec (enlargeFields ) := by
  have hk : Primrec (fun p : EnlargeFields  => p.2.1.val) :=
    positiveCoefficient_value_primrec.comp (Primrec.fst.comp Primrec.snd)
  have hc : Primrec (fun p : EnlargeFields  => p.1.coefficient) :=
    (bounds_coefficient_primrec ).comp Primrec.fst
  have hr : Primrec (fun p : EnlargeFields  => p.1.residual) :=
    (bounds_residual_primrec ).comp Primrec.fst
  have hterm : Primrec (fun p : EnlargeFields  =>
      YasuharaUniformLiterals.addCode (YasuharaUniformStep2.scaleCode p.2.1.val p.1.residual) (YasuharaUniformStep2.scaleCode p.1.coefficient p.2.2)) :=
    YasuharaUniformLiterals.addCode_primrec.comp (YasuharaUniformStep2.scaleCode_primrec.comp hk hr)
      (YasuharaUniformStep2.scaleCode_primrec.comp hc (Primrec.snd.comp Primrec.snd))
  have ht : Primrec₂ (fun (p : EnlargeFields ) (t : TermTokens) => raiseTarget p.1 p.2.1.val p.2.2 t) :=
    (raiseTarget_primrec ).comp ((Primrec.fst.comp Primrec.fst).pair
      ((hk.comp Primrec.fst).pair ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))
  have hu : Primrec (fun p : EnlargeFields  => p.1.uppers.map (raiseTarget p.1 p.2.1.val p.2.2)) :=
    Primrec.list_map ((bounds_uppers_primrec ).comp Primrec.fst) ht
  have hl : Primrec (fun p : EnlargeFields  => p.1.lowers.map (raiseTarget p.1 p.2.1.val p.2.2)) :=
    Primrec.list_map ((bounds_lowers_primrec ).comp Primrec.fst) ht
  exact (bounds_fromFields_primrec ).comp
    ((YasuharaCongruence.positiveMul_primrec.comp (Primrec.fst.comp Primrec.snd)
      ((bounds_positive_primrec ).comp Primrec.fst)).pair (hterm.pair (hu.pair hl)))

def pushBound (lower : Bool) (p : Bounds × TermTokens) : Bounds :=
  if lower then { p.1 with lowers := p.2 :: p.1.lowers }
  else { p.1 with uppers := p.2 :: p.1.uppers }

theorem pushBound_primrec (lower : Bool) : Primrec (pushBound  lower) := by
  have hk := (bounds_positive_primrec ).comp (Primrec.fst : Primrec (fun p : Bounds × TermTokens => p.1))
  have hr := (bounds_residual_primrec ).comp (Primrec.fst : Primrec (fun p : Bounds × TermTokens => p.1))
  have hu := (bounds_uppers_primrec ).comp (Primrec.fst : Primrec (fun p : Bounds × TermTokens => p.1))
  have hl := (bounds_lowers_primrec ).comp (Primrec.fst : Primrec (fun p : Bounds × TermTokens => p.1))
  cases lower with
  | false => exact (bounds_fromFields_primrec ).comp (hk.pair (hr.pair ((Primrec.list_cons.comp Primrec.snd hu).pair hl)))
  | true => exact (bounds_fromFields_primrec ).comp (hk.pair (hr.pair (hu.pair (Primrec.list_cons.comp Primrec.snd hl))))

abbrev InsertBoundFields := Bounds × PositiveCoefficient × TermTokens × TermTokens

def insertBoundFields (lower : Bool) (p : InsertBoundFields ) : Bounds :=
  insertBound p.1 lower p.2.1.val p.2.1.property p.2.2.1 p.2.2.2

theorem insertBoundFields_primrec (lower : Bool) : Primrec (insertBoundFields  lower) := by
  have he : Primrec (fun p : InsertBoundFields  => enlarge p.1 p.2.1.val p.2.1.property p.2.2.1) :=
    (enlargeFields_primrec ).comp (Primrec.fst.pair
      ((Primrec.fst.comp Primrec.snd).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
  have hf : Primrec (fun p : InsertBoundFields  => freshTarget p.1 p.2.1.val p.2.2.1 p.2.2.2) :=
    (freshTarget_primrec ).comp (Primrec.fst.pair
      ((positiveCoefficient_value_primrec.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)))
  exact (pushBound_primrec  lower).comp (he.pair hf)

abbrev PreparedFields := List (YasuharaUniformLiterals.PositiveCode) × Bounds × List Yasuhara.Step3.Constraint

def preparedEquiv : Prepared ≃ PreparedFields  where
  toFun p := (p.guards, p.bounds, p.congruences)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by rcases p with ⟨g, b, c⟩; rfl

instance preparedPrimcodable : Primcodable (Prepared) :=
  Primcodable.ofEquiv (PreparedFields ) (preparedEquiv )

theorem prepared_fields_primrec : Primrec (preparedEquiv ) := Primrec.of_equiv

theorem prepared_fromFields_primrec : Primrec (preparedEquiv ).symm := Primrec.of_equiv_symm

theorem prepared_guards_primrec : Primrec (Prepared.guards ) :=
  Primrec.fst.comp (prepared_fields_primrec )

theorem prepared_bounds_primrec : Primrec (Prepared.bounds ) :=
  Primrec.fst.comp (Primrec.snd.comp (prepared_fields_primrec ))

theorem prepared_congruences_primrec : Primrec (Prepared.congruences ) :=
  Primrec.snd.comp (Primrec.snd.comp (prepared_fields_primrec ))

def insertGuard (p : Prepared) (g : YasuharaUniformLiterals.PositiveCode) : Prepared :=
  ⟨g :: p.guards, p.bounds, p.congruences⟩

def insertUpper (p : Prepared) (b : YasuharaUniformStep2.BoundCode) : Prepared :=
  ⟨p.guards, insertBoundFields  false (p.bounds, b.1, b.2.1, b.2.2), p.congruences⟩

/-- A lower atom stores threshold first and residual second. Keep the swap. -/
def insertLower (p : Prepared) (b : YasuharaUniformStep2.BoundCode) : Prepared :=
  ⟨p.guards, insertBoundFields  true (p.bounds, b.1, b.2.2, b.2.1), p.congruences⟩

def insertResidue (p : Prepared) (b : YasuharaUniformStep2.ResidueCode) : Prepared :=
  ⟨p.guards, p.bounds, YasuharaCongruence.constraintEquiv.symm b :: p.congruences⟩

theorem insertGuard_primrec : Primrec₂ (insertGuard ) :=
  (prepared_fromFields_primrec ).comp
    ((Primrec.list_cons.comp Primrec.snd ((prepared_guards_primrec ).comp Primrec.fst)).pair
      (((prepared_bounds_primrec ).comp Primrec.fst).pair ((prepared_congruences_primrec ).comp Primrec.fst)))

theorem insertUpper_primrec : Primrec₂ (insertUpper ) :=
  (prepared_fromFields_primrec ).comp (((prepared_guards_primrec ).comp Primrec.fst).pair
    (((insertBoundFields_primrec  false).comp (((prepared_bounds_primrec ).comp Primrec.fst).pair Primrec.snd)).pair
      ((prepared_congruences_primrec ).comp Primrec.fst)))

theorem insertLower_primrec : Primrec₂ (insertLower ) :=
  (prepared_fromFields_primrec ).comp (((prepared_guards_primrec ).comp Primrec.fst).pair
    (((insertBoundFields_primrec  true).comp (((prepared_bounds_primrec ).comp Primrec.fst).pair
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))).pair
      ((prepared_congruences_primrec ).comp Primrec.fst)))

theorem insertResidue_primrec : Primrec₂ (insertResidue ) :=
  (prepared_fromFields_primrec ).comp (((prepared_guards_primrec ).comp Primrec.fst).pair
    (((prepared_bounds_primrec ).comp Primrec.fst).pair
      (Primrec.list_cons.comp (YasuharaCongruence.constraint_fromFields_primrec.comp Primrec.snd)
        ((prepared_congruences_primrec ).comp Primrec.fst))))

def insertFields (p : Prepared) (a : YasuharaUniformStep2.NormalCode) : Prepared :=
  Sum.elim (insertGuard  p)
    (Sum.elim (insertUpper  p) (Sum.elim (insertLower  p) (insertResidue  p))) a

theorem insertFields_primrec : Primrec₂ (insertFields ) :=
  YasuharaStep3Computability.sumDispatch_primrec _ _ (insertGuard_primrec )
    (YasuharaStep3Computability.sumDispatch_primrec _ _ (insertUpper_primrec )
      (YasuharaStep3Computability.sumDispatch_primrec _ _ (insertLower_primrec ) (insertResidue_primrec )))

abbrev ClauseFields := List (YasuharaUniformLiterals.PositiveCode) × Bounds × Option Yasuhara.Step3.Constraint

def clauseEquiv : Clause ≃ ClauseFields  where
  toFun c := (c.guards, c.bounds, c.congruence)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨g, b, c⟩; rfl

instance clausePrimcodable : Primcodable (Clause) :=
  Primcodable.ofEquiv (ClauseFields ) (clauseEquiv )

theorem clause_fields_primrec : Primrec (clauseEquiv ) := Primrec.of_equiv

theorem clause_fromFields_primrec : Primrec (clauseEquiv ).symm := Primrec.of_equiv_symm

/-- An absent system remains absent; a nonempty inconsistent system rejects. -/
def finishData (p : Prepared) : Option (Clause) :=
  if p.congruences.length = 0 then some ⟨p.guards, p.bounds, none⟩
  else (Yasuhara.Step3.solve p.congruences).map (fun e => ⟨p.guards, p.bounds, some e⟩)

theorem finishData_primrec : Primrec (finishData ) := by
  have hz : Primrec (fun p : Prepared => (some ⟨p.guards, p.bounds, none⟩ : Option (Clause))) :=
    Primrec.option_some.comp ((clause_fromFields_primrec ).comp
      ((prepared_guards_primrec ).pair ((prepared_bounds_primrec ).pair (Primrec.const none))))
  have hf : Primrec₂ (fun (p : Prepared) (e : Yasuhara.Step3.Constraint) =>
      (⟨p.guards, p.bounds, some e⟩ : Clause)) :=
    (clause_fromFields_primrec ).comp (((prepared_guards_primrec ).comp Primrec.fst).pair
      (((prepared_bounds_primrec ).comp Primrec.fst).pair (Primrec.option_some.comp Primrec.snd)))
  have hs := Primrec.option_map (YasuharaCongruence.solve_primrec.comp (prepared_congruences_primrec )) hf
  exact Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp (prepared_congruences_primrec ))
    (Primrec.const 0)) hz hs

instance dnfPrimcodable : Primcodable DNF := inferInstance

def prepare (cs : List YasuharaUniformStep2.NormalCode) : Prepared :=
  cs.foldr (fun a p => insertFields p a) emptyPrepared

theorem prepare_primrec : Primrec prepare := by
  have hs : Primrec₂ (fun (_ : List YasuharaUniformStep2.NormalCode)
      (p : YasuharaUniformStep2.NormalCode × Prepared) => insertFields p.2 p.1) :=
    insertFields_primrec.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const emptyPrepared) hs

def clause (c : List YasuharaUniformStep2.NormalCode) : Option Clause := finishData (prepare c)

theorem clause_primrec : Primrec clause := finishData_primrec.comp prepare_primrec

def prepend (r : Option Clause) (tail : DNF) : DNF := r.elim tail (fun c => c :: tail)

theorem prepend_primrec : Primrec₂ prepend := by
  have hs : Primrec₂ (fun (p : Option Clause × DNF) (c : Clause) => c :: p.2) :=
    Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have h := Primrec.option_casesOn Primrec.fst Primrec.snd hs
  exact Primrec.of_eq h (fun p => by rcases p with ⟨r, tail⟩; cases r <;> rfl)

def step3 (d : YasuharaUniformStep2.NormalDNF) : DNF :=
  d.foldr (fun c tail => prepend (clause c) tail) []

theorem step3_primrec : Primrec step3 := by
  have hs : Primrec₂ (fun (_ : YasuharaUniformStep2.NormalDNF)
      (p : List YasuharaUniformStep2.NormalCode × DNF) => prepend (clause p.1) p.2) :=
    prepend_primrec.comp (clause_primrec.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const []) hs

/-- Coding maps erase scope, without changing the already installed encodings. -/
def boundsCode {n : ℕ} (b : Yasuhara.Step3.Bounds n) : Bounds :=
  ⟨b.coefficient, b.positive, Encoding.encodeTerm b.residual,
    b.uppers.map Encoding.encodeTerm, b.lowers.map Encoding.encodeTerm⟩

def preparedCode {n : ℕ} (p : Yasuhara.Step3.Prepared n) : Prepared :=
  ⟨p.guards.map YasuharaUniformLiterals.positiveCode, boundsCode p.bounds, p.congruences⟩

def clauseCode {n : ℕ} (c : Yasuhara.Step3.Clause n) : Clause :=
  ⟨c.guards.map YasuharaUniformLiterals.positiveCode, boundsCode c.bounds, c.congruence⟩

def outputCode {n : ℕ} (d : Yasuhara.Step3.DNF n) : DNF := d.map clauseCode

theorem boundsCode_encode {n : ℕ} (b : Yasuhara.Step3.Bounds n) :
    Encodable.encode (boundsCode b) = Encodable.encode b := by
  change Nat.pair (Encodable.encode (⟨b.coefficient,b.positive⟩ : PositiveCoefficient))
    (Nat.pair (Encodable.encode (Encoding.encodeTerm b.residual))
      (Nat.pair (Encodable.encode (b.uppers.map Encoding.encodeTerm))
        (Encodable.encode (b.lowers.map Encoding.encodeTerm)))) = _
  rw [YasuharaUniformLiterals.listCode_encode Encoding.encodeTerm (fun _ => rfl),
    YasuharaUniformLiterals.listCode_encode Encoding.encodeTerm (fun _ => rfl)]
  rfl

theorem preparedCode_encode {n : ℕ} (p : Yasuhara.Step3.Prepared n) :
    Encodable.encode (preparedCode p) = Encodable.encode p := by
  change Nat.pair (Encodable.encode (p.guards.map YasuharaUniformLiterals.positiveCode))
    (Nat.pair (Encodable.encode (boundsCode p.bounds)) (Encodable.encode p.congruences)) = _
  rw [YasuharaUniformLiterals.listCode_encode _ YasuharaUniformLiterals.positiveCode_encode,
    boundsCode_encode]
  rfl

theorem clauseCode_encode {n : ℕ} (c : Yasuhara.Step3.Clause n) :
    Encodable.encode (clauseCode c) = Encodable.encode c := by
  change Nat.pair (Encodable.encode (c.guards.map YasuharaUniformLiterals.positiveCode))
    (Nat.pair (Encodable.encode (boundsCode c.bounds)) (Encodable.encode c.congruence)) = _
  rw [YasuharaUniformLiterals.listCode_encode _ YasuharaUniformLiterals.positiveCode_encode,
    boundsCode_encode]
  rfl

theorem outputCode_encode {n : ℕ} (d : Yasuhara.Step3.DNF n) :
    Encodable.encode (outputCode d) = YasuharaStep3Computability.packDNF d :=
  YasuharaUniformLiterals.listCode_encode clauseCode clauseCode_encode d

theorem raiseTarget_exact {n : ℕ} (b : Yasuhara.Step3.Bounds n) (k : ℕ) (r t : Term n) :
    raiseTarget (boundsCode b) k (Encoding.encodeTerm r) (Encoding.encodeTerm t) =
      Encoding.encodeTerm (Yasuhara.Step3.raiseTarget b k r t) := by
  simp only [raiseTarget, boundsCode, YasuharaUniformStep2.scaleCode_encode,
    Yasuhara.Step3.raiseTarget, Encoding.encodeTerm, YasuharaUniformLiterals.addCode]

theorem freshTarget_exact {n : ℕ} (b : Yasuhara.Step3.Bounds n) (k : ℕ) (r t : Term n) :
    freshTarget (boundsCode b) k (Encoding.encodeTerm r) (Encoding.encodeTerm t) =
      Encoding.encodeTerm (Yasuhara.Step3.freshTarget b k r t) := by
  simp only [freshTarget, boundsCode, YasuharaUniformStep2.scaleCode_encode,
    Yasuhara.Step3.freshTarget, Encoding.encodeTerm, YasuharaUniformLiterals.addCode]

theorem enlarge_exact {n : ℕ} (b : Yasuhara.Step3.Bounds n) (k : ℕ) (hk : 0 < k) (r : Term n) :
    enlarge (boundsCode b) k hk (Encoding.encodeTerm r) = boundsCode (Yasuhara.Step3.enlarge b k hk r) := by
  have hu : (b.uppers.map Encoding.encodeTerm).map (raiseTarget (boundsCode b) k (Encoding.encodeTerm r)) =
      (b.uppers.map (Yasuhara.Step3.raiseTarget b k r)).map Encoding.encodeTerm := by
    simp only [List.map_map, Function.comp_def, raiseTarget_exact]
  have hl : (b.lowers.map Encoding.encodeTerm).map (raiseTarget (boundsCode b) k (Encoding.encodeTerm r)) =
      (b.lowers.map (Yasuhara.Step3.raiseTarget b k r)).map Encoding.encodeTerm := by
    simp only [List.map_map, Function.comp_def, raiseTarget_exact]
  simp only [enlarge, Yasuhara.Step3.enlarge, boundsCode, YasuharaUniformStep2.scaleCode_encode,
    Encoding.encodeTerm, YasuharaUniformLiterals.addCode] at hu hl ⊢
  rw [hu, hl]

theorem insertBound_exact {n : ℕ} (b : Yasuhara.Step3.Bounds n) (lower : Bool)
    (k : ℕ) (hk : 0 < k) (r s : Term n) :
    insertBound (boundsCode b) lower k hk (Encoding.encodeTerm r) (Encoding.encodeTerm s) =
      boundsCode (Yasuhara.Step3.insertBound b lower k hk r s) := by
  unfold insertBound
  rw [enlarge_exact, freshTarget_exact]
  cases lower <;> rfl

theorem insertFields_exact {n : ℕ} (p : Yasuhara.Step3.Prepared n) (a : Yasuhara.Step2.NormalAtom n) :
    insertFields (preparedCode p) (YasuharaUniformStep2.normalCode a) = preparedCode (Yasuhara.Step3.insert a p) := by
  cases a with
  | guard a => rfl
  | upper k hk r s =>
    change Prepared.mk _ (insertBound (boundsCode p.bounds) false k hk (Encoding.encodeTerm r) (Encoding.encodeTerm s)) _ = _
    rw [insertBound_exact]; rfl
  | lower k hk r s =>
    change Prepared.mk _ (insertBound (boundsCode p.bounds) true k hk (Encoding.encodeTerm s) (Encoding.encodeTerm r)) _ = _
    rw [insertBound_exact]; rfl
  | residue k hk N hN m => rfl

theorem prepare_exact {n : ℕ} (c : Yasuhara.Step2.Clause n) :
    prepare (c.map YasuharaUniformStep2.normalCode) = preparedCode (Yasuhara.Step3.prepare c) := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    change insertFields (prepare (c.map YasuharaUniformStep2.normalCode)) (YasuharaUniformStep2.normalCode a) = _
    rw [ih, insertFields_exact]; rfl

theorem finishData_exact {n : ℕ} (p : Yasuhara.Step3.Prepared n) :
    finishData (preparedCode p) = (Yasuhara.Step3.finishClause p).map clauseCode := by
  cases h : p.congruences <;>
    simp [finishData, preparedCode, Yasuhara.Step3.finishClause, h, Option.map_map, Function.comp_def, clauseCode]

theorem clause_exact {n : ℕ} (c : Yasuhara.Step2.Clause n) :
    clause (c.map YasuharaUniformStep2.normalCode) = (Yasuhara.Step3.clause c).map clauseCode := by
  unfold clause
  rw [prepare_exact, finishData_exact]
  rfl

theorem step3_exact {n : ℕ} (d : Yasuhara.Step2.DNF n) :
    step3 (YasuharaUniformStep2.outputCode d) = outputCode (Yasuhara.Step3.step3 d) := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    change prepend (clause (c.map YasuharaUniformStep2.normalCode))
      (step3 (YasuharaUniformStep2.outputCode d)) = _
    rw [clause_exact, ih]
    cases hc : Yasuhara.Step3.clause c <;>
      simp [prepend, outputCode, Yasuhara.Step3.step3, hc]

/-- Lift a scope-uniform partial processor to an ordered list. -/
theorem restoreList_primrec {α β : Type} [Primcodable α] [Primcodable β]
    (f : ℕ → α → Option β) (hf : Primrec₂ f) :
    Primrec₂ (fun n xs => YasuharaUniformStep2.restoreList (f n) xs) := by
  have htail : Primrec₂ (fun (p : (ℕ × List α) × (α × Option (List β))) (b : β) =>
      p.2.2.map (fun bs => b :: bs)) :=
    Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hs : Primrec₂ (fun (p : ℕ × List α) (r : α × Option (List β)) =>
      (f p.1 r.1).bind (fun b => r.2.map (fun bs => b :: bs))) :=
    Primrec.option_bind (hf.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)) htail
  have h : Primrec (fun p : ℕ × List α =>
      p.2.foldr (fun a tail => (f p.1 a).bind (fun b => tail.map (fun bs => b :: bs))) (some [])) :=
    Primrec.list_foldr Primrec.snd (Primrec.const (some [])) hs
  exact Primrec.of_eq h (fun p => by
    rcases p with ⟨n,xs⟩
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.foldr_cons, YasuharaUniformStep2.restoreList, ih])

theorem restoreList_map {α β γ : Type} (f : α → Option β) (g : β → γ) (xs : List α) :
    YasuharaUniformStep2.restoreList (fun a => (f a).map g) xs =
      (YasuharaUniformStep2.restoreList f xs).map (List.map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [YasuharaUniformStep2.restoreList, ih]
    cases f a <;> cases YasuharaUniformStep2.restoreList f xs <;> rfl

def validateBound (n : ℕ) (b : YasuharaUniformStep2.BoundCode) : Option YasuharaUniformStep2.BoundCode :=
  (YasuharaUniformLiterals.validatePair n b.2).map (fun st => (b.1, st))

theorem validateBound_primrec : Primrec₂ validateBound :=
  Primrec.option_map (YasuharaUniformLiterals.validatePair_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)

def validateNormal (n : ℕ) : YasuharaUniformStep2.NormalCode → Option YasuharaUniformStep2.NormalCode :=
  Sum.elim (fun g => (YasuharaUniformLiterals.validatePositive n g).map Sum.inl)
    (Sum.elim (fun b => (validateBound n b).map (fun c => Sum.inr (Sum.inl c)))
      (Sum.elim (fun b => (validateBound n b).map (fun c => Sum.inr (Sum.inr (Sum.inl c))))
        (fun r => some (Sum.inr (Sum.inr (Sum.inr r))))))

theorem validateNormal_primrec : Primrec₂ validateNormal := by
  have hg : Primrec₂ (fun n g => (YasuharaUniformLiterals.validatePositive n g).map
      (Sum.inl : YasuharaUniformLiterals.PositiveCode → YasuharaUniformStep2.NormalCode)) :=
    (Primrec.option_map₁ sumLeft_primrec).comp YasuharaUniformLiterals.validatePositive_primrec
  have hu : Primrec₂ (fun n b => (validateBound n b).map
      (fun c => (Sum.inr (Sum.inl c) : YasuharaUniformStep2.NormalCode))) :=
    (Primrec.option_map₁ (sumRight_primrec.comp sumLeft_primrec)).comp validateBound_primrec
  have hl : Primrec₂ (fun n b => (validateBound n b).map
      (fun c => (Sum.inr (Sum.inr (Sum.inl c)) : YasuharaUniformStep2.NormalCode))) :=
    (Primrec.option_map₁ (sumRight_primrec.comp (sumRight_primrec.comp sumLeft_primrec))).comp validateBound_primrec
  have hr : Primrec₂ (fun (_ : ℕ) (r : YasuharaUniformStep2.ResidueCode) =>
      some (Sum.inr (Sum.inr (Sum.inr r)) : YasuharaUniformStep2.NormalCode)) :=
    Primrec.option_some.comp (sumRight_primrec.comp (sumRight_primrec.comp (sumRight_primrec.comp Primrec.snd)))
  exact YasuharaUniformLiterals.scopeSum_primrec _ _ hg
    (YasuharaUniformLiterals.scopeSum_primrec _ _ hu (YasuharaUniformLiterals.scopeSum_primrec _ _ hl hr))

/-- Specifications use typed restoration; the processor uses raw validation. -/
def restoreNormal (n : ℕ) : YasuharaUniformStep2.NormalCode → Option (Yasuhara.Step2.NormalAtom n) :=
  Sum.elim (fun g => (YasuharaUniformStep2.restorePositive n g).map Yasuhara.Step2.NormalAtom.guard)
    (Sum.elim (fun b => (YasuharaUniformLiterals.restorePair n b.2).map
        (fun st => Yasuhara.Step2.NormalAtom.upper b.1.val b.1.property st.1 st.2))
      (Sum.elim (fun b => (YasuharaUniformLiterals.restorePair n b.2).map
        (fun st => Yasuhara.Step2.NormalAtom.lower b.1.val b.1.property st.1 st.2))
        (fun r => some (Yasuhara.Step2.NormalAtom.residue r.1.val r.1.property r.2.1.val r.2.1.property r.2.2))))

theorem validatePositive_restore (n : ℕ) (p : YasuharaUniformLiterals.PositiveCode) :
    YasuharaUniformLiterals.validatePositive n p =
      (YasuharaUniformStep2.restorePositive n p).map YasuharaUniformLiterals.positiveCode := by
  rcases p with st | c <;>
    simp only [YasuharaUniformLiterals.validatePositive, YasuharaUniformStep2.restorePositive,
      Sum.elim, YasuharaUniformLiterals.validatePair_restore, Option.map_map, Function.comp_def,
      YasuharaUniformLiterals.positiveCode, YasuharaUniformLiterals.pairCode]

theorem validateNormal_restore (n : ℕ) (r : YasuharaUniformStep2.NormalCode) :
    validateNormal n r = (restoreNormal n r).map YasuharaUniformStep2.normalCode := by
  rcases r with g | (b | (b | r))
  · simp [validateNormal, restoreNormal, validatePositive_restore, Option.map_map,
      Function.comp_def, YasuharaUniformStep2.normalCode]
  · simp [validateNormal, validateBound, restoreNormal, YasuharaUniformLiterals.validatePair_restore,
      Option.map_map, Function.comp_def, YasuharaUniformStep2.normalCode, YasuharaUniformLiterals.pairCode]
  · simp [validateNormal, validateBound, restoreNormal, YasuharaUniformLiterals.validatePair_restore,
      Option.map_map, Function.comp_def, YasuharaUniformStep2.normalCode, YasuharaUniformLiterals.pairCode]
  · rfl

theorem restoreNormal_encode {n : ℕ} (a : Yasuhara.Step2.NormalAtom n) :
    restoreNormal n (YasuharaUniformStep2.normalCode a) = some a := by
  cases a <;> simp [restoreNormal, YasuharaUniformStep2.normalCode,
    YasuharaUniformStep2.restorePositive_encode, YasuharaUniformLiterals.restorePair_encode]

theorem restoreNormal_sound (n : ℕ) (r : YasuharaUniformStep2.NormalCode)
    (a : Yasuhara.Step2.NormalAtom n) (h : restoreNormal n r = some a) :
    YasuharaUniformStep2.normalCode a = r := by
  rcases r with g | (b | (b | r))
  · change (YasuharaUniformStep2.restorePositive n g).map Yasuhara.Step2.NormalAtom.guard = some a at h
    cases hd : YasuharaUniformStep2.restorePositive n g with
    | none => simp [hd] at h
    | some v =>
      have he : Yasuhara.Step2.NormalAtom.guard v = a := by simpa [hd] using h
      rw [← he]
      exact congrArg Sum.inl (YasuharaUniformStep2.restorePositive_sound n g v hd)
  · change (YasuharaUniformLiterals.restorePair n b.2).map
      (fun st => Yasuhara.Step2.NormalAtom.upper b.1.val b.1.property st.1 st.2) = some a at h
    cases hd : YasuharaUniformLiterals.restorePair n b.2 with
    | none => simp [hd] at h
    | some st =>
      have he : Yasuhara.Step2.NormalAtom.upper b.1.val b.1.property st.1 st.2 = a := by simpa [hd] using h
      rw [← he]
      exact congrArg (fun p => Sum.inr (Sum.inl (b.1,p)))
        (YasuharaUniformLiterals.restorePair_sound n b.2 st hd)
  · change (YasuharaUniformLiterals.restorePair n b.2).map
      (fun st => Yasuhara.Step2.NormalAtom.lower b.1.val b.1.property st.1 st.2) = some a at h
    cases hd : YasuharaUniformLiterals.restorePair n b.2 with
    | none => simp [hd] at h
    | some st =>
      have he : Yasuhara.Step2.NormalAtom.lower b.1.val b.1.property st.1 st.2 = a := by simpa [hd] using h
      rw [← he]
      exact congrArg (fun p => Sum.inr (Sum.inr (Sum.inl (b.1,p))))
        (YasuharaUniformLiterals.restorePair_sound n b.2 st hd)
  · have he : Yasuhara.Step2.NormalAtom.residue r.1.val r.1.property r.2.1.val r.2.1.property r.2.2 = a :=
      Option.some.inj h
    rw [← he]; rfl

def validateClause (n : ℕ) := YasuharaUniformStep2.restoreList (validateNormal n)
def validateDNF (n : ℕ) := YasuharaUniformStep2.restoreList (validateClause n)
def restoreClause (n : ℕ) := YasuharaUniformStep2.restoreList (restoreNormal n)
def restoreDNF (n : ℕ) := YasuharaUniformStep2.restoreList (restoreClause n)

theorem validateClause_primrec : Primrec₂ validateClause := restoreList_primrec _ validateNormal_primrec

theorem validateDNF_primrec : Primrec₂ validateDNF := restoreList_primrec _ validateClause_primrec

theorem validateClause_restore (n : ℕ) (c : List YasuharaUniformStep2.NormalCode) :
    validateClause n c = (restoreClause n c).map (List.map YasuharaUniformStep2.normalCode) := by
  unfold validateClause
  rw [show validateNormal n = (fun a => (restoreNormal n a).map YasuharaUniformStep2.normalCode)
    from funext (validateNormal_restore n)]
  exact restoreList_map _ _ c

theorem validateDNF_restore (n : ℕ) (d : YasuharaUniformStep2.NormalDNF) :
    validateDNF n d = (restoreDNF n d).map YasuharaUniformStep2.outputCode := by
  unfold validateDNF
  rw [show validateClause n = (fun c => (restoreClause n c).map (List.map YasuharaUniformStep2.normalCode))
    from funext (validateClause_restore n)]
  exact restoreList_map _ _ d

theorem restoreDNF_encode {n : ℕ} (d : Yasuhara.Step2.DNF n) :
    restoreDNF n (YasuharaUniformStep2.outputCode d) = some d :=
  YasuharaUniformStep2.restoreList_encode _ _
    (fun c => YasuharaUniformStep2.restoreList_encode _ _ restoreNormal_encode c) d

theorem restoreDNF_sound (n : ℕ) (r : YasuharaUniformStep2.NormalDNF) (d : Yasuhara.Step2.DNF n)
    (h : restoreDNF n r = some d) : YasuharaUniformStep2.outputCode d = r :=
  YasuharaUniformStep2.restoreList_sound _ _
    (fun c cs hc => YasuharaUniformStep2.restoreList_sound _ _ (restoreNormal_sound n) c cs hc) r d h

/-- Full validation precedes filtering: inconsistency cannot hide malformed fields. -/
def dnfRun (n : ℕ) (d : YasuharaUniformStep2.NormalDNF) : Option DNF :=
  (validateDNF n d).map step3

theorem dnfRun_primrec : Primrec₂ dnfRun :=
  (Primrec.option_map₁ step3_primrec).comp validateDNF_primrec

theorem dnfRun_correct (n : ℕ) (d : YasuharaUniformStep2.NormalDNF) :
    dnfRun n d = (restoreDNF n d).map (fun e => outputCode (Yasuhara.Step3.step3 e)) := by
  unfold dnfRun
  rw [validateDNF_restore]
  simp only [Option.map_map, Function.comp_def, step3_exact]

theorem dnfRun_encode {n : ℕ} (d : Yasuhara.Step2.DNF n) :
    dnfRun n (YasuharaUniformStep2.outputCode d) = some (outputCode (Yasuhara.Step3.step3 d)) := by
  rw [dnfRun_correct, restoreDNF_encode]; rfl
/-- Canonical raw fields use exactly the existing normal-DNF code. -/
def canonicalDNF (code : ℕ) : Option YasuharaUniformStep2.NormalDNF :=
  (Encodable.decode code).bind (fun d => if Encodable.encode d = code then some d else none)

theorem canonicalDNF_primrec : Primrec canonicalDNF := by
  have hs : Primrec₂ (fun (code : ℕ) (d : YasuharaUniformStep2.NormalDNF) =>
      if Encodable.encode d = code then some d else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.option_bind Primrec.decode hs

theorem canonicalDNF_encode {n : ℕ} (d : Yasuhara.Step2.DNF n) :
    canonicalDNF (YasuharaStep2Computability.packNormalDNF d) = some (YasuharaUniformStep2.outputCode d) := by
  rw [← YasuharaUniformStep2.outputCode_encode]
  simp [canonicalDNF,Encodable.encodek]

theorem canonicalDNF_sound (code : ℕ) (d : YasuharaUniformStep2.NormalDNF)
    (h : canonicalDNF code = some d) : Encodable.encode d = code := by
  cases hd : Encodable.decode (α := YasuharaUniformStep2.NormalDNF) code with
  | none => simp [canonicalDNF,hd] at h
  | some e =>
    by_cases he : Encodable.encode e = code
    · have hx : e = d := by simpa [canonicalDNF,hd,he] using h
      simpa only [hx] using he
    · simp [canonicalDNF,hd,he] at h

def step3Number (n code : ℕ) : Option ℕ :=
  (canonicalDNF code).bind (fun d => (dnfRun n d).map Encodable.encode)

theorem step3Number_primrec : Primrec₂ step3Number := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : YasuharaUniformStep2.NormalDNF) =>
      (dnfRun p.1 d).map Encodable.encode) :=
    (Primrec.option_map₁ Primrec.encode).comp
      (dnfRun_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_bind (canonicalDNF_primrec.comp Primrec.snd) hs

theorem step3Number_computable : Computable₂ step3Number := step3Number_primrec.to_comp

theorem step3Number_encode {n : ℕ} (d : Yasuhara.Step2.DNF n) :
    step3Number n (YasuharaStep2Computability.packNormalDNF d) =
      some (YasuharaStep3Computability.packDNF (Yasuhara.Step3.step3 d)) := by
  simp [step3Number,canonicalDNF_encode,dnfRun_encode,outputCode_encode]

theorem step3Number_decode {n : ℕ} (d : Yasuhara.Step2.DNF n) :
    (step3Number n (YasuharaStep2Computability.packNormalDNF d)).bind (YasuharaStep3Computability.unpackDNF n) =
      some (Yasuhara.Step3.step3 d) := by
  rw [step3Number_encode]
  exact YasuharaStep3Computability.unpack_packDNF _

theorem step3Number_legacy_on_encode {n : ℕ} (d : Yasuhara.Step2.DNF n) :
    step3Number n (YasuharaStep2Computability.packNormalDNF d) =
      YasuharaStep3Computability.step3Number n (YasuharaStep2Computability.packNormalDNF d) := by
  rw [step3Number_encode,YasuharaStep3Computability.step3Number_encode]

theorem step3Number_sound (n code out : ℕ) (h : step3Number n code = some out) :
    ∃ d : Yasuhara.Step2.DNF n, YasuharaStep2Computability.packNormalDNF d = code ∧
      out = YasuharaStep3Computability.packDNF (Yasuhara.Step3.step3 d) := by
  cases hc : canonicalDNF code with
  | none => simp [step3Number,hc] at h
  | some raw =>
    have hr : (dnfRun n raw).map Encodable.encode = some out := by simpa [step3Number,hc] using h
    rw [dnfRun_correct] at hr
    cases hd : restoreDNF n raw with
    | none => simp [hd] at hr
    | some d =>
      have ho : Encodable.encode (outputCode (Yasuhara.Step3.step3 d)) = out := by simpa [hd] using hr
      refine ⟨d,?_,?_⟩
      · rw [← YasuharaUniformStep2.outputCode_encode,restoreDNF_sound n raw d hd]
        exact canonicalDNF_sound code raw hc
      · rw [outputCode_encode] at ho
        exact ho.symm

theorem step3Number_accepts_iff (n code : ℕ) :
    (∃ out, step3Number n code = some out) ↔ ∃ d : Yasuhara.Step2.DNF n, YasuharaStep2Computability.packNormalDNF d = code := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨d,hd,_⟩ := step3Number_sound n code out h
    exact ⟨d,hd⟩
  · rintro ⟨d,rfl⟩
    exact ⟨_,step3Number_encode d⟩

theorem step3Number_reject (n code : ℕ) (h : YasuharaStep2Computability.unpackNormalDNF n code = none) :
    step3Number n code = none := by
  cases hs : step3Number n code with
  | none => rfl
  | some out =>
    obtain ⟨d,hd,_⟩ := step3Number_sound n code out hs
    rw [← hd,YasuharaStep2Computability.unpack_packNormalDNF] at h
    cases h

theorem step3Number_semantics (n code out : ℕ) (h : step3Number n code = some out)
    (x : ℕ) (ρ : Env n) :
    ∃ d : Yasuhara.Step2.DNF n, ∃ e : Yasuhara.Step3.DNF n,
      YasuharaStep2Computability.unpackNormalDNF n code = some d ∧
      YasuharaStep3Computability.unpackDNF n out = some e ∧
      (∀ c ∈ e, Yasuhara.Step3.optionalBounded c.congruence) ∧
      (Yasuhara.Step3.dnfEval e x ρ ↔ Yasuhara.Step2.dnfEval d x ρ) := by
  obtain ⟨d,hd,ho⟩ := step3Number_sound n code out h
  refine ⟨d,Yasuhara.Step3.step3 d,?_,?_,
    fun c hc => Yasuhara.Step3.step3_bounded d c hc,Yasuhara.Step3.step3_correct d x ρ⟩
  · rw [← hd]; exact YasuharaStep2Computability.unpack_packNormalDNF _
  · rw [ho]; exact YasuharaStep3Computability.unpack_packDNF _

/-- Uniform pipeline composition, including all rejection paths. -/
def firstThreeNumber (n code : ℕ) : Option ℕ :=
  (YasuharaUniformStep2.firstTwoNumber n code).bind (step3Number n)

theorem firstThreeNumber_primrec : Primrec₂ firstThreeNumber := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : ℕ) => step3Number p.1 d) :=
    step3Number_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind YasuharaUniformStep2.firstTwoNumber_primrec hs

theorem firstThreeNumber_computable : Computable₂ firstThreeNumber := firstThreeNumber_primrec.to_comp

theorem firstThreeNumber_pipeline (n code : ℕ) :
    (YasuharaUniformStep2.firstTwoNumber n code).bind (step3Number n) = firstThreeNumber n code := rfl

theorem firstThreeNumber_encode {n : ℕ} (q : QF (n+1)) :
    firstThreeNumber n (Encodable.encode q) =
      some (YasuharaStep3Computability.packDNF (Yasuhara.Step3.firstThree q)) := by
  unfold firstThreeNumber
  rw [YasuharaUniformStep2.firstTwoNumber_encode]
  exact step3Number_encode (Yasuhara.Step2.firstTwo q)

theorem firstThreeNumber_decode {n : ℕ} (q : QF (n+1)) :
    (firstThreeNumber n (Encodable.encode q)).bind (YasuharaStep3Computability.unpackDNF n) =
      some (Yasuhara.Step3.firstThree q) := by
  rw [firstThreeNumber_encode]
  exact YasuharaStep3Computability.unpack_packDNF _

theorem firstThreeNumber_legacy_on_encode {n : ℕ} (q : QF (n+1)) :
    firstThreeNumber n (Encodable.encode q) = YasuharaStep3Computability.firstThreeNumber n (Encodable.encode q) := by
  rw [firstThreeNumber_encode,YasuharaStep3Computability.firstThreeNumber_encode]

theorem firstThreeNumber_sound (n code out : ℕ) (h : firstThreeNumber n code = some out) :
    ∃ q : QF (n+1), Encodable.encode q = code ∧
      out = YasuharaStep3Computability.packDNF (Yasuhara.Step3.firstThree q) := by
  cases hs : YasuharaUniformStep2.firstTwoNumber n code with
  | none => simp [firstThreeNumber,hs] at h
  | some d =>
    obtain ⟨q,hq,_⟩ := YasuharaUniformStep2.firstTwoNumber_sound n code d hs
    refine ⟨q,hq,?_⟩
    rw [← hq,firstThreeNumber_encode] at h
    exact (Option.some.inj h).symm

theorem firstThreeNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n+1)) code = none) :
    firstThreeNumber n code = none := by
  unfold firstThreeNumber
  rw [YasuharaUniformStep2.firstTwoNumber_reject n code h]; rfl

theorem firstThreeNumber_semantics (n code out : ℕ) (h : firstThreeNumber n code = some out)
    (x : ℕ) (ρ : Env n) :
    ∃ q : QF (n+1), ∃ d : Yasuhara.Step3.DNF n,
      Encodable.decode code = some q ∧ YasuharaStep3Computability.unpackDNF n out = some d ∧
      (∀ c ∈ d, Yasuhara.Step3.optionalBounded c.congruence) ∧
      (Yasuhara.Step3.dnfEval d x ρ ↔ q.eval (push x ρ)) := by
  obtain ⟨q,hq,ho⟩ := firstThreeNumber_sound n code out h
  refine ⟨q,Yasuhara.Step3.firstThree q,?_,?_,
    fun c hc => Yasuhara.Step3.step3_bounded (Yasuhara.Step2.firstTwo q) c hc,
    Yasuhara.Step3.firstThree_correct q x ρ⟩
  · rw [← hq]; exact Encodable.encodek q
  · rw [ho]; exact YasuharaStep3Computability.unpack_packDNF _

theorem firstThreeNumber_exists {n : ℕ} (q : QF (n+1)) (ρ : Env n) :
    (∃ x, Yasuhara.Step3.dnfEval (Yasuhara.Step3.firstThree q) x ρ) ↔ ∃ x, q.eval (push x ρ) :=
  Yasuhara.Step3.firstThree_exists_correct q ρ

theorem empty_dnf_regression (n : ℕ) :
    (step3Number n (YasuharaStep2Computability.packNormalDNF ([] : Yasuhara.Step2.DNF n))).bind (YasuharaStep3Computability.unpackDNF n) = some [] := by
  rw [step3Number_decode]
  rfl

theorem empty_clause_absence_regression (n : ℕ) :
    ((step3Number n (YasuharaStep2Computability.packNormalDNF ([[]] : Yasuhara.Step2.DNF n))).bind (YasuharaStep3Computability.unpackDNF n)).map
      (fun d => d.map Yasuhara.Step3.Clause.congruence) = some [none] := by
  rw [step3Number_decode]
  rfl

theorem inconsistent_clause_regression :
    (step3Number 0 (YasuharaStep2Computability.packNormalDNF
      ([[Yasuhara.Step2.NormalAtom.residue 1 (by decide) 2 (by decide) 0,
        Yasuhara.Step2.NormalAtom.residue 1 (by decide) 2 (by decide) 1]] : Yasuhara.Step2.DNF 0))).bind
        (YasuharaStep3Computability.unpackDNF 0) = some [] := by
  rw [step3Number_decode]
  rfl

theorem true_scope_zero_regression :
    (firstThreeNumber 0 (Encodable.encode (QF.top : QF 1))).bind (YasuharaStep3Computability.unpackDNF 0) =
      some [⟨[], Yasuhara.Step3.Bounds.empty, none⟩] := by
  rw [firstThreeNumber_decode]
  rfl


theorem duplicate_branches_regression {n : ℕ} (d : Yasuhara.Step2.DNF n) :
    step3 (YasuharaUniformStep2.outputCode (d ++ d)) =
      outputCode (Yasuhara.Step3.step3 d) ++ outputCode (Yasuhara.Step3.step3 d) := by
  rw [step3_exact]
  simp only [Yasuhara.Step3.step3, List.filterMap_append, outputCode, List.map_append]

theorem malformed_head_rejected (n : ℕ) (a : YasuharaUniformStep2.NormalCode)
    (c : List YasuharaUniformStep2.NormalCode) (d : YasuharaUniformStep2.NormalDNF)
    (h : restoreNormal n a = none) : dnfRun n ((a :: c) :: d) = none := by
  rw [dnfRun_correct]
  simp [restoreDNF, restoreClause, YasuharaUniformStep2.restoreList, h]

theorem bound_scope_zero_rejected :
    validateBound 0 ((⟨1,by decide⟩ : PositiveCoefficient),
      [Encoding.Token.var, Encoding.Token.indexEnd], [Encoding.Token.zero]) = none := by
  unfold validateBound
  rw [YasuharaUniformLiterals.validatePair_out_of_scope]; rfl

theorem bound_scope_one_accepted :
    validateBound 1 ((⟨1,by decide⟩ : PositiveCoefficient),
      [Encoding.Token.var, Encoding.Token.indexEnd], [Encoding.Token.zero]) =
      some (⟨1,by decide⟩,[Encoding.Token.var,Encoding.Token.indexEnd],[Encoding.Token.zero]) := by
  unfold validateBound
  rw [YasuharaUniformLiterals.validatePair_in_scope]; rfl

theorem canonicalDNF_reject (code : ℕ) (r : YasuharaUniformStep2.NormalDNF)
    (hd : Encodable.decode code = some r) (he : Encodable.encode r ≠ code) : canonicalDNF code = none := by
  simp [canonicalDNF,hd,he]

end YuTong.Presburger.ComputabilityFoundation.YasuharaUniformStep3
