module

public import YasuharaUniformStep3
public import YasuharaStep4Computability

/-!
Scope-uniform Step 4 preserves the exact candidate guards and Cartesian order.
Raw representations have the same numeric encodings as their scoped originals.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaUniformStep4

structure Selection where
  guards : List YasuharaUniformLiterals.PositiveCode
  target : Option TermTokens

structure Clause where
  guards : List YasuharaUniformLiterals.PositiveCode
  coefficient : ℕ
  positive : 0 < coefficient
  residual : TermTokens
  upper : Option TermTokens
  lower : Option TermTokens
  congruence : Option Yasuhara.Step3.Constraint

abbrev DNF := List Clause

def positiveLt (s t : TermTokens) : YasuharaUniformLiterals.PositiveCode := .inl (s,t)

theorem positiveLt_primrec : Primrec₂ positiveLt := sumLeft_primrec.comp Primrec.id

def comparison (lower : Bool) (candidate other : TermTokens) : YasuharaUniformLiterals.PositiveCode :=
  if lower then positiveLt other (YasuharaUniformLiterals.succCode candidate)
  else positiveLt candidate (YasuharaUniformLiterals.succCode other)

def comparisonGuards (lower : Bool) (ts : List TermTokens) (t : TermTokens) :=
  ts.map (comparison lower t)

def candidate (lower : Bool) (ts : List TermTokens) (t : TermTokens) : Selection :=
  ⟨comparisonGuards lower ts t, some t⟩

def makeClause (c : YasuharaUniformStep3.Clause) (u l : Selection) : Clause :=
  ⟨c.guards ++ u.guards ++ l.guards,c.bounds.coefficient,c.bounds.positive,
    c.bounds.residual,u.target,l.target,c.congruence⟩

abbrev SelectionFields := List (YasuharaUniformLiterals.PositiveCode) × Option (TermTokens)

def selectionEquiv : Selection ≃ SelectionFields  where
  toFun s := (s.guards, s.target)
  invFun p := ⟨p.1, p.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by cases p; rfl

instance selectionPrimcodable : Primcodable (Selection) :=
  Primcodable.ofEquiv (SelectionFields ) (selectionEquiv )

theorem selection_fields_primrec : Primrec (selectionEquiv ) := Primrec.of_equiv

theorem selection_fromFields_primrec : Primrec (selectionEquiv ).symm := Primrec.of_equiv_symm

theorem selection_guards_primrec : Primrec (Selection.guards ) :=
  Primrec.fst.comp (selection_fields_primrec )

theorem selection_target_primrec : Primrec (Selection.target ) :=
  Primrec.snd.comp (selection_fields_primrec )

theorem comparison_primrec (lower : Bool) : Primrec₂ (@comparison  lower) := by
  cases lower with
  | false => exact positiveLt_primrec.comp Primrec.fst (YasuharaUniformLiterals.succCode_primrec.comp Primrec.snd)
  | true => exact positiveLt_primrec.comp Primrec.snd (YasuharaUniformLiterals.succCode_primrec.comp Primrec.fst)

theorem comparisonGuards_primrec (lower : Bool) : Primrec₂ (@comparisonGuards  lower) := by
  have hs : Primrec₂ (fun (p : List (TermTokens) × TermTokens) (s : TermTokens) => comparison lower p.2 s) :=
    (comparison_primrec  lower).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact Primrec.list_map Primrec.fst hs

theorem candidate_primrec (lower : Bool) : Primrec₂ (@candidate  lower) :=
  (selection_fromFields_primrec ).comp (Primrec.pair (comparisonGuards_primrec  lower)
    (Primrec.option_some.comp Primrec.snd))

/-- The empty direction has one absent selection, not zero alternatives. -/
def selectData (lower : Bool) (ts : List (TermTokens)) : List (Selection) :=
  if ts.length = 0 then [⟨[], none⟩] else ts.map (candidate lower ts)

theorem selectData_primrec (lower : Bool) : Primrec (selectData  lower) :=
  Primrec.ite (Primrec.eq.comp Primrec.list_length (Primrec.const 0))
    (Primrec.const ([⟨[], none⟩] : List (Selection)))
    (Primrec.list_map Primrec.id (candidate_primrec  lower))

abbrev ClauseFields := List (YasuharaUniformLiterals.PositiveCode) × PositiveCoefficient × TermTokens ×
  Option (TermTokens) × Option (TermTokens) × Option Yasuhara.Step3.Constraint

def clauseEquiv : Clause ≃ ClauseFields  where
  toFun c := (c.guards, ⟨c.coefficient, c.positive⟩, c.residual, c.upper, c.lower, c.congruence)
  invFun p := ⟨p.1, p.2.1.val, p.2.1.property, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨g, ⟨k, hk⟩, r, u, l, c⟩; rfl

instance clausePrimcodable : Primcodable (Clause) :=
  Primcodable.ofEquiv (ClauseFields ) (clauseEquiv )

theorem clause_fields_primrec : Primrec (clauseEquiv ) := Primrec.of_equiv

theorem clause_fromFields_primrec : Primrec (clauseEquiv ).symm := Primrec.of_equiv_symm

theorem input_guards_primrec : Primrec (YasuharaUniformStep3.Clause.guards ) :=
  Primrec.fst.comp (YasuharaUniformStep3.clause_fields_primrec )

theorem input_bounds_primrec : Primrec (YasuharaUniformStep3.Clause.bounds ) :=
  Primrec.fst.comp (Primrec.snd.comp (YasuharaUniformStep3.clause_fields_primrec ))

theorem input_congruence_primrec : Primrec (YasuharaUniformStep3.Clause.congruence ) :=
  Primrec.snd.comp (Primrec.snd.comp (YasuharaUniformStep3.clause_fields_primrec ))

abbrev MakeFields := YasuharaUniformStep3.Clause × Selection × Selection

theorem makeClause_primrec :
    Primrec (fun p : MakeFields  => makeClause p.1 p.2.1 p.2.2) := by
  have hb : Primrec (fun p : MakeFields  => p.1.bounds) := (input_bounds_primrec ).comp Primrec.fst
  have hg : Primrec (fun p : MakeFields  => p.1.guards ++ p.2.1.guards ++ p.2.2.guards) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp ((input_guards_primrec ).comp Primrec.fst)
        ((selection_guards_primrec ).comp (Primrec.fst.comp Primrec.snd)))
      ((selection_guards_primrec ).comp (Primrec.snd.comp Primrec.snd))
  have hk := (YasuharaUniformStep3.bounds_positive_primrec ).comp hb
  have hr := (YasuharaUniformStep3.bounds_residual_primrec ).comp hb
  have hu : Primrec (fun p : MakeFields  => p.2.1.target) :=
    (selection_target_primrec ).comp (Primrec.fst.comp Primrec.snd)
  have hl : Primrec (fun p : MakeFields  => p.2.2.target) :=
    (selection_target_primrec ).comp (Primrec.snd.comp Primrec.snd)
  have hc : Primrec (fun p : MakeFields  => p.1.congruence) :=
    (input_congruence_primrec ).comp Primrec.fst
  exact (clause_fromFields_primrec ).comp (hg.pair (hk.pair (hr.pair (hu.pair (hl.pair hc)))))

def clause (c : YasuharaUniformStep3.Clause) : DNF :=
  (selectData false c.bounds.uppers).flatMap (fun u =>
    (selectData true c.bounds.lowers).map (makeClause c u))

def step4 (d : YasuharaUniformStep3.DNF) : DNF := d.flatMap clause

instance dnfPrimcodable : Primcodable DNF := inferInstance

theorem clause_primrec : Primrec (@clause ) := by
  have hl : Primrec (fun p : YasuharaUniformStep3.Clause × Selection => selectData true p.1.bounds.lowers) :=
    (selectData_primrec  true).comp ((YasuharaUniformStep3.bounds_lowers_primrec ).comp ((input_bounds_primrec ).comp Primrec.fst))
  have hm : Primrec₂ (fun (p : YasuharaUniformStep3.Clause × Selection) (l : Selection) =>
      makeClause p.1 p.2 l) :=
    (makeClause_primrec ).comp ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have hrow : Primrec₂ (fun (c : YasuharaUniformStep3.Clause) (u : Selection) =>
      (selectData true c.bounds.lowers).map (makeClause c u)) := Primrec.list_map hl hm
  have hu : Primrec (fun c : YasuharaUniformStep3.Clause => selectData false c.bounds.uppers) :=
    (selectData_primrec  false).comp ((YasuharaUniformStep3.bounds_uppers_primrec ).comp (input_bounds_primrec ))
  exact (YasuharaStep4Computability.flatMap_primrec _ hrow).comp Primrec.id hu

theorem step4_primrec : Primrec (@step4 ) := by
  have hf : Primrec₂ (fun (_ : YasuharaUniformStep3.DNF) (c : YasuharaUniformStep3.Clause) => clause c) :=
    (clause_primrec ).comp Primrec.snd
  exact (YasuharaStep4Computability.flatMap_primrec _ hf).comp Primrec.id Primrec.id

def selectionCode {n : ℕ} (s : Yasuhara.Step4.Selection n) : Selection :=
  ⟨s.guards.map YasuharaUniformLiterals.positiveCode, s.target.map Encoding.encodeTerm⟩

def clauseCode {n : ℕ} (c : Yasuhara.Step4.Clause n) : Clause :=
  ⟨c.guards.map YasuharaUniformLiterals.positiveCode,c.coefficient,c.positive,
    Encoding.encodeTerm c.residual,c.upper.map Encoding.encodeTerm,c.lower.map Encoding.encodeTerm,c.congruence⟩

def outputCode {n : ℕ} (d : Yasuhara.Step4.DNF n) : DNF := d.map clauseCode

theorem optionTerm_encode {n : ℕ} (t : Option (Term n)) :
    Encodable.encode (t.map Encoding.encodeTerm) = Encodable.encode t := by
  cases t <;> rfl

theorem selectionCode_encode {n : ℕ} (s : Yasuhara.Step4.Selection n) :
    Encodable.encode (selectionCode s) = Encodable.encode s := by
  change Nat.pair (Encodable.encode (s.guards.map YasuharaUniformLiterals.positiveCode))
    (Encodable.encode (s.target.map Encoding.encodeTerm)) = _
  rw [YasuharaUniformLiterals.listCode_encode _ YasuharaUniformLiterals.positiveCode_encode,optionTerm_encode]
  rfl

theorem clauseCode_encode {n : ℕ} (c : Yasuhara.Step4.Clause n) :
    Encodable.encode (clauseCode c) = Encodable.encode c := by
  change Nat.pair (Encodable.encode (c.guards.map YasuharaUniformLiterals.positiveCode))
    (Nat.pair (Encodable.encode (⟨c.coefficient,c.positive⟩ : PositiveCoefficient))
      (Nat.pair (Encodable.encode (Encoding.encodeTerm c.residual))
        (Nat.pair (Encodable.encode (c.upper.map Encoding.encodeTerm))
          (Nat.pair (Encodable.encode (c.lower.map Encoding.encodeTerm)) (Encodable.encode c.congruence))))) = _
  rw [YasuharaUniformLiterals.listCode_encode _ YasuharaUniformLiterals.positiveCode_encode,
    optionTerm_encode,optionTerm_encode]
  rfl

theorem outputCode_encode {n : ℕ} (d : Yasuhara.Step4.DNF n) :
    Encodable.encode (outputCode d) = YasuharaStep4Computability.packDNF d :=
  YasuharaUniformLiterals.listCode_encode clauseCode clauseCode_encode d

theorem comparison_exact {n : ℕ} (lower : Bool) (t s : Term n) :
    comparison lower (Encoding.encodeTerm t) (Encoding.encodeTerm s) =
      YasuharaUniformLiterals.positiveCode (Yasuhara.Step4.comparison lower t s) := by
  cases lower <;> rfl

theorem comparisonGuards_exact {n : ℕ} (lower : Bool) (ts : List (Term n)) (t : Term n) :
    comparisonGuards lower (ts.map Encoding.encodeTerm) (Encoding.encodeTerm t) =
      (Yasuhara.Step4.comparisonGuards lower ts t).map YasuharaUniformLiterals.positiveCode := by
  simp only [comparisonGuards,Yasuhara.Step4.comparisonGuards,List.map_map,Function.comp_def,comparison_exact]

theorem candidate_exact {n : ℕ} (lower : Bool) (ts : List (Term n)) (t : Term n) :
    candidate lower (ts.map Encoding.encodeTerm) (Encoding.encodeTerm t) =
      selectionCode (Yasuhara.Step4.candidate lower ts t) := by
  unfold candidate
  rw [comparisonGuards_exact]; rfl

theorem selectData_exact {n : ℕ} (lower : Bool) (ts : List (Term n)) :
    selectData lower (ts.map Encoding.encodeTerm) = (Yasuhara.Step4.select lower ts).map selectionCode := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    simp only [selectData,List.length_map,List.length_cons,Nat.succ_ne_zero,ite_false,
      Yasuhara.Step4.select,List.map_map,Function.comp_def,candidate_exact]

theorem makeClause_exact {n : ℕ} (c : Yasuhara.Step3.Clause n) (u l : Yasuhara.Step4.Selection n) :
    makeClause (YasuharaUniformStep3.clauseCode c) (selectionCode u) (selectionCode l) =
      clauseCode (Yasuhara.Step4.makeClause c u l) := by
  simp only [makeClause,selectionCode,YasuharaUniformStep3.clauseCode,YasuharaUniformStep3.boundsCode,
    clauseCode,Yasuhara.Step4.makeClause,List.map_append]

theorem clause_exact {n : ℕ} (c : Yasuhara.Step3.Clause n) :
    clause (YasuharaUniformStep3.clauseCode c) = outputCode (Yasuhara.Step4.clause c) := by
  change (selectData false (c.bounds.uppers.map Encoding.encodeTerm)).flatMap (fun u =>
    (selectData true (c.bounds.lowers.map Encoding.encodeTerm)).map
      (makeClause (YasuharaUniformStep3.clauseCode c) u)) = _
  rw [selectData_exact,selectData_exact]
  simp only [List.flatMap_map,List.map_map,Function.comp_def,makeClause_exact,
    outputCode,Yasuhara.Step4.clause,List.map_flatMap]

theorem step4_exact {n : ℕ} (d : Yasuhara.Step3.DNF n) :
    step4 (YasuharaUniformStep3.outputCode d) = outputCode (Yasuhara.Step4.step4 d) := by
  simp only [step4,YasuharaUniformStep3.outputCode,List.flatMap_map,
    clause_exact,outputCode,Yasuhara.Step4.step4,List.map_flatMap]

/-- A binary option product; failure is never confused with an empty list. -/
def both {α β : Type} (a : Option α) (b : Option β) : Option (α × β) :=
  a.bind (fun x => b.map (fun y => (x,y)))

theorem both_primrec {α β : Type} [Primcodable α] [Primcodable β] :
    Primrec₂ (@both α β) := by
  have hs : Primrec₂ (fun (p : Option α × Option β) (x : α) => p.2.map (fun y => (x,y))) :=
    Primrec.option_map (Primrec.snd.comp Primrec.fst)
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.option_bind Primrec.fst hs

def validateTerms (n : ℕ) := YasuharaUniformStep2.restoreList (termCanonicalDecodeTokens n)
def restoreTerms (n : ℕ) := YasuharaUniformStep2.restoreList (decodeTerm n)

theorem validateTerms_primrec : Primrec₂ validateTerms :=
  YasuharaUniformStep3.restoreList_primrec _ termCanonicalDecodeTokens_primrec

theorem validateTerms_restore (n : ℕ) (ts : List TermTokens) :
    validateTerms n ts = (restoreTerms n ts).map (List.map Encoding.encodeTerm) := by
  unfold validateTerms
  rw [show termCanonicalDecodeTokens n = (fun t => (decodeTerm n t).map Encoding.encodeTerm)
    from funext (termCanonicalDecodeTokens_eq_decode n)]
  exact YasuharaUniformStep3.restoreList_map _ _ ts

theorem restoreTerms_encode {n : ℕ} (ts : List (Term n)) :
    restoreTerms n (ts.map Encoding.encodeTerm) = some ts :=
  YasuharaUniformStep2.restoreList_encode _ _ decodeTerm_encode ts

theorem restoreTerms_sound (n : ℕ) (ts : List TermTokens) (us : List (Term n))
    (h : restoreTerms n ts = some us) : us.map Encoding.encodeTerm = ts :=
  YasuharaUniformStep2.restoreList_sound _ _ (decodeTerm_sound n) ts us h

def validateGuards (n : ℕ) := YasuharaUniformStep2.restoreList (YasuharaUniformLiterals.validatePositive n)

theorem validateGuards_primrec : Primrec₂ validateGuards :=
  YasuharaUniformStep3.restoreList_primrec _ YasuharaUniformLiterals.validatePositive_primrec

theorem validateGuards_restore (n : ℕ) (gs : List YasuharaUniformLiterals.PositiveCode) :
    validateGuards n gs = (YasuharaUniformStep2.restoreClause n gs).map
      (List.map YasuharaUniformLiterals.positiveCode) := by
  unfold validateGuards
  rw [show YasuharaUniformLiterals.validatePositive n =
    (fun g => (YasuharaUniformStep2.restorePositive n g).map YasuharaUniformLiterals.positiveCode)
    from funext (YasuharaUniformStep3.validatePositive_restore n)]
  exact YasuharaUniformStep3.restoreList_map _ _ gs

def validateBounds (n : ℕ) (b : YasuharaUniformStep3.Bounds) : Option YasuharaUniformStep3.Bounds :=
  (both (termCanonicalDecodeTokens n b.residual)
    (both (validateTerms n b.uppers) (validateTerms n b.lowers))).map
      (fun p => ⟨b.coefficient,b.positive,p.1,p.2.1,p.2.2⟩)

def restoreBounds (n : ℕ) (b : YasuharaUniformStep3.Bounds) : Option (Yasuhara.Step3.Bounds n) :=
  (both (decodeTerm n b.residual) (both (restoreTerms n b.uppers) (restoreTerms n b.lowers))).map
    (fun p => ⟨b.coefficient,b.positive,p.1,p.2.1,p.2.2⟩)

theorem validateBounds_primrec : Primrec₂ validateBounds := by
  have hn : Primrec (fun p : ℕ × YasuharaUniformStep3.Bounds => p.1) := Primrec.fst
  have hb : Primrec (fun p : ℕ × YasuharaUniformStep3.Bounds => p.2) := Primrec.snd
  have hr := termCanonicalDecodeTokens_primrec.comp hn (YasuharaUniformStep3.bounds_residual_primrec.comp hb)
  have hu := validateTerms_primrec.comp hn (YasuharaUniformStep3.bounds_uppers_primrec.comp hb)
  have hl := validateTerms_primrec.comp hn (YasuharaUniformStep3.bounds_lowers_primrec.comp hb)
  have hs : Primrec₂ (fun (p : ℕ × YasuharaUniformStep3.Bounds)
      (r : TermTokens × List TermTokens × List TermTokens) =>
      (⟨p.2.coefficient,p.2.positive,r.1,r.2.1,r.2.2⟩ : YasuharaUniformStep3.Bounds)) :=
    YasuharaUniformStep3.bounds_fromFields_primrec.comp
      ((YasuharaUniformStep3.bounds_positive_primrec.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
  exact Primrec.option_map (both_primrec.comp hr (both_primrec.comp hu hl)) hs

theorem validateBounds_restore (n : ℕ) (b : YasuharaUniformStep3.Bounds) :
    validateBounds n b = (restoreBounds n b).map YasuharaUniformStep3.boundsCode := by
  unfold validateBounds restoreBounds
  rw [termCanonicalDecodeTokens_eq_decode,validateTerms_restore,validateTerms_restore]
  cases decodeTerm n b.residual <;> cases restoreTerms n b.uppers <;> cases restoreTerms n b.lowers <;> rfl

theorem restoreBounds_encode {n : ℕ} (b : Yasuhara.Step3.Bounds n) :
    restoreBounds n (YasuharaUniformStep3.boundsCode b) = some b := by
  simp only [restoreBounds,YasuharaUniformStep3.boundsCode,decodeTerm_encode,restoreTerms_encode,
    both,Option.bind_some,Option.map_some]

theorem restoreBounds_sound (n : ℕ) (r : YasuharaUniformStep3.Bounds) (b : Yasuhara.Step3.Bounds n)
    (h : restoreBounds n r = some b) : YasuharaUniformStep3.boundsCode b = r := by
  cases ht : decodeTerm n r.residual with
  | none => simp [restoreBounds,ht,both] at h
  | some t =>
    cases hu : restoreTerms n r.uppers with
    | none => simp [restoreBounds,ht,hu,both] at h
    | some us =>
      cases hl : restoreTerms n r.lowers with
      | none => simp [restoreBounds,ht,hu,hl,both] at h
      | some ls =>
        have he : (⟨r.coefficient,r.positive,t,us,ls⟩ : Yasuhara.Step3.Bounds n) = b := by
          simpa [restoreBounds,ht,hu,hl,both] using h
        rw [← he]
        simp only [YasuharaUniformStep3.boundsCode,decodeTerm_sound n r.residual t ht,
          restoreTerms_sound n r.uppers us hu,restoreTerms_sound n r.lowers ls hl]

def validateClause (n : ℕ) (c : YasuharaUniformStep3.Clause) : Option YasuharaUniformStep3.Clause :=
  (both (validateGuards n c.guards) (validateBounds n c.bounds)).map (fun p => ⟨p.1,p.2,c.congruence⟩)

def restoreClause (n : ℕ) (c : YasuharaUniformStep3.Clause) : Option (Yasuhara.Step3.Clause n) :=
  (both (YasuharaUniformStep2.restoreClause n c.guards) (restoreBounds n c.bounds)).map
    (fun p => ⟨p.1,p.2,c.congruence⟩)

theorem validateClause_primrec : Primrec₂ validateClause := by
  have hg := validateGuards_primrec.comp Primrec.fst (input_guards_primrec.comp Primrec.snd)
  have hb := validateBounds_primrec.comp Primrec.fst (input_bounds_primrec.comp Primrec.snd)
  have hs : Primrec₂ (fun (p : ℕ × YasuharaUniformStep3.Clause)
      (r : List YasuharaUniformLiterals.PositiveCode × YasuharaUniformStep3.Bounds) =>
      (⟨r.1,r.2,p.2.congruence⟩ : YasuharaUniformStep3.Clause)) :=
    YasuharaUniformStep3.clause_fromFields_primrec.comp ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp Primrec.snd).pair (input_congruence_primrec.comp (Primrec.snd.comp Primrec.fst))))
  exact Primrec.option_map (both_primrec.comp hg hb) hs

theorem validateClause_restore (n : ℕ) (c : YasuharaUniformStep3.Clause) :
    validateClause n c = (restoreClause n c).map YasuharaUniformStep3.clauseCode := by
  unfold validateClause restoreClause
  rw [validateGuards_restore,validateBounds_restore]
  cases YasuharaUniformStep2.restoreClause n c.guards <;> cases restoreBounds n c.bounds <;> rfl

theorem restoreClause_encode {n : ℕ} (c : Yasuhara.Step3.Clause n) :
    restoreClause n (YasuharaUniformStep3.clauseCode c) = some c := by
  simp only [restoreClause,YasuharaUniformStep3.clauseCode,YasuharaUniformStep2.restoreClause_encode,
    restoreBounds_encode,both,Option.bind_some,Option.map_some]

theorem restoreClause_sound (n : ℕ) (r : YasuharaUniformStep3.Clause) (c : Yasuhara.Step3.Clause n)
    (h : restoreClause n r = some c) : YasuharaUniformStep3.clauseCode c = r := by
  cases hg : YasuharaUniformStep2.restoreClause n r.guards with
  | none => simp [restoreClause,hg,both] at h
  | some gs =>
    cases hb : restoreBounds n r.bounds with
    | none => simp [restoreClause,hg,hb,both] at h
    | some b =>
      have he : (⟨gs,b,r.congruence⟩ : Yasuhara.Step3.Clause n) = c := by
        simpa [restoreClause,hg,hb,both] using h
      have hgs : gs.map YasuharaUniformLiterals.positiveCode = r.guards :=
        YasuharaUniformStep2.restoreList_sound _ _ (YasuharaUniformStep2.restorePositive_sound n) _ _ hg
      rw [← he]
      simp only [YasuharaUniformStep3.clauseCode,hgs,restoreBounds_sound n r.bounds b hb]

def validateDNF (n : ℕ) := YasuharaUniformStep2.restoreList (validateClause n)
def restoreDNF (n : ℕ) := YasuharaUniformStep2.restoreList (restoreClause n)

theorem validateDNF_primrec : Primrec₂ validateDNF :=
  YasuharaUniformStep3.restoreList_primrec _ validateClause_primrec

theorem validateDNF_restore (n : ℕ) (d : YasuharaUniformStep3.DNF) :
    validateDNF n d = (restoreDNF n d).map YasuharaUniformStep3.outputCode := by
  unfold validateDNF
  rw [show validateClause n = (fun c => (restoreClause n c).map YasuharaUniformStep3.clauseCode)
    from funext (validateClause_restore n)]
  exact YasuharaUniformStep3.restoreList_map _ _ d

theorem restoreDNF_encode {n : ℕ} (d : Yasuhara.Step3.DNF n) :
    restoreDNF n (YasuharaUniformStep3.outputCode d) = some d :=
  YasuharaUniformStep2.restoreList_encode _ _ restoreClause_encode d

theorem restoreDNF_sound (n : ℕ) (r : YasuharaUniformStep3.DNF) (d : Yasuhara.Step3.DNF n)
    (h : restoreDNF n r = some d) : YasuharaUniformStep3.outputCode d = r :=
  YasuharaUniformStep2.restoreList_sound _ _ (restoreClause_sound n) r d h

def dnfRun (n : ℕ) (d : YasuharaUniformStep3.DNF) : Option DNF := (validateDNF n d).map step4

theorem dnfRun_primrec : Primrec₂ dnfRun :=
  (Primrec.option_map₁ step4_primrec).comp validateDNF_primrec

theorem dnfRun_correct (n : ℕ) (d : YasuharaUniformStep3.DNF) :
    dnfRun n d = (restoreDNF n d).map (fun e => outputCode (Yasuhara.Step4.step4 e)) := by
  unfold dnfRun
  rw [validateDNF_restore]
  simp only [Option.map_map,Function.comp_def,step4_exact]

theorem dnfRun_encode {n : ℕ} (d : Yasuhara.Step3.DNF n) :
    dnfRun n (YasuharaUniformStep3.outputCode d) = some (outputCode (Yasuhara.Step4.step4 d)) := by
  rw [dnfRun_correct,restoreDNF_encode]; rfl
/-- Canonical raw fields use exactly the existing Step 3 DNF code. -/
def canonicalDNF (code : ℕ) : Option YasuharaUniformStep3.DNF :=
  (Encodable.decode code).bind (fun d => if Encodable.encode d = code then some d else none)

theorem canonicalDNF_primrec : Primrec canonicalDNF := by
  have hs : Primrec₂ (fun (code : ℕ) (d : YasuharaUniformStep3.DNF) =>
      if Encodable.encode d = code then some d else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.option_bind Primrec.decode hs

theorem canonicalDNF_encode {n : ℕ} (d : Yasuhara.Step3.DNF n) :
    canonicalDNF (YasuharaStep3Computability.packDNF d) = some (YasuharaUniformStep3.outputCode d) := by
  rw [← YasuharaUniformStep3.outputCode_encode]
  simp [canonicalDNF,Encodable.encodek]

theorem canonicalDNF_sound (code : ℕ) (d : YasuharaUniformStep3.DNF)
    (h : canonicalDNF code = some d) : Encodable.encode d = code := by
  cases hd : Encodable.decode (α := YasuharaUniformStep3.DNF) code with
  | none => simp [canonicalDNF,hd] at h
  | some e =>
    by_cases he : Encodable.encode e = code
    · have hx : e = d := by simpa [canonicalDNF,hd,he] using h
      simpa only [hx] using he
    · simp [canonicalDNF,hd,he] at h

def step4Number (n code : ℕ) : Option ℕ :=
  (canonicalDNF code).bind (fun d => (dnfRun n d).map Encodable.encode)

theorem step4Number_primrec : Primrec₂ step4Number := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : YasuharaUniformStep3.DNF) =>
      (dnfRun p.1 d).map Encodable.encode) :=
    (Primrec.option_map₁ Primrec.encode).comp
      (dnfRun_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_bind (canonicalDNF_primrec.comp Primrec.snd) hs

theorem step4Number_computable : Computable₂ step4Number := step4Number_primrec.to_comp

theorem step4Number_encode {n : ℕ} (d : Yasuhara.Step3.DNF n) :
    step4Number n (YasuharaStep3Computability.packDNF d) =
      some (YasuharaStep4Computability.packDNF (Yasuhara.Step4.step4 d)) := by
  simp [step4Number,canonicalDNF_encode,dnfRun_encode,outputCode_encode]

theorem step4Number_decode {n : ℕ} (d : Yasuhara.Step3.DNF n) :
    (step4Number n (YasuharaStep3Computability.packDNF d)).bind (YasuharaStep4Computability.unpackDNF n) =
      some (Yasuhara.Step4.step4 d) := by
  rw [step4Number_encode]
  exact YasuharaStep4Computability.unpack_packDNF _

theorem step4Number_legacy_on_encode {n : ℕ} (d : Yasuhara.Step3.DNF n) :
    step4Number n (YasuharaStep3Computability.packDNF d) =
      YasuharaStep4Computability.step4Number n (YasuharaStep3Computability.packDNF d) := by
  rw [step4Number_encode,YasuharaStep4Computability.step4Number_encode]

theorem step4Number_sound (n code out : ℕ) (h : step4Number n code = some out) :
    ∃ d : Yasuhara.Step3.DNF n, YasuharaStep3Computability.packDNF d = code ∧
      out = YasuharaStep4Computability.packDNF (Yasuhara.Step4.step4 d) := by
  cases hc : canonicalDNF code with
  | none => simp [step4Number,hc] at h
  | some raw =>
    have hr : (dnfRun n raw).map Encodable.encode = some out := by simpa [step4Number,hc] using h
    rw [dnfRun_correct] at hr
    cases hd : restoreDNF n raw with
    | none => simp [hd] at hr
    | some d =>
      have ho : Encodable.encode (outputCode (Yasuhara.Step4.step4 d)) = out := by simpa [hd] using hr
      refine ⟨d,?_,?_⟩
      · rw [← YasuharaUniformStep3.outputCode_encode,restoreDNF_sound n raw d hd]
        exact canonicalDNF_sound code raw hc
      · rw [outputCode_encode] at ho
        exact ho.symm

theorem step4Number_accepts_iff (n code : ℕ) :
    (∃ out, step4Number n code = some out) ↔ ∃ d : Yasuhara.Step3.DNF n, YasuharaStep3Computability.packDNF d = code := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨d,hd,_⟩ := step4Number_sound n code out h
    exact ⟨d,hd⟩
  · rintro ⟨d,rfl⟩
    exact ⟨_,step4Number_encode d⟩

theorem step4Number_reject (n code : ℕ) (h : YasuharaStep3Computability.unpackDNF n code = none) :
    step4Number n code = none := by
  cases hs : step4Number n code with
  | none => rfl
  | some out =>
    obtain ⟨d,hd,_⟩ := step4Number_sound n code out hs
    rw [← hd,YasuharaStep3Computability.unpack_packDNF] at h
    cases h

theorem step4Number_semantics (n code out : ℕ) (h : step4Number n code = some out)
    (x : ℕ) (ρ : Env n) :
    ∃ d : Yasuhara.Step3.DNF n, ∃ e : Yasuhara.Step4.DNF n,
      YasuharaStep3Computability.unpackDNF n code = some d ∧
      YasuharaStep4Computability.unpackDNF n out = some e ∧
      (Yasuhara.Step4.dnfEval e x ρ ↔ Yasuhara.Step3.dnfEval d x ρ) := by
  obtain ⟨d,hd,ho⟩ := step4Number_sound n code out h
  refine ⟨d,Yasuhara.Step4.step4 d,?_,?_,Yasuhara.Step4.step4_correct d x ρ⟩
  · rw [← hd]; exact YasuharaStep3Computability.unpack_packDNF _
  · rw [ho]; exact YasuharaStep4Computability.unpack_packDNF _

/-- Uniform pipeline composition, including all rejection paths. -/
def firstFourNumber (n code : ℕ) : Option ℕ :=
  (YasuharaUniformStep3.firstThreeNumber n code).bind (step4Number n)

theorem firstFourNumber_primrec : Primrec₂ firstFourNumber := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : ℕ) => step4Number p.1 d) :=
    step4Number_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind YasuharaUniformStep3.firstThreeNumber_primrec hs

theorem firstFourNumber_computable : Computable₂ firstFourNumber := firstFourNumber_primrec.to_comp

theorem firstFourNumber_pipeline (n code : ℕ) :
    (YasuharaUniformStep3.firstThreeNumber n code).bind (step4Number n) = firstFourNumber n code := rfl

theorem firstFourNumber_encode {n : ℕ} (q : QF (n+1)) :
    firstFourNumber n (Encodable.encode q) =
      some (YasuharaStep4Computability.packDNF (Yasuhara.Step4.firstFour q)) := by
  unfold firstFourNumber
  rw [YasuharaUniformStep3.firstThreeNumber_encode]
  exact step4Number_encode (Yasuhara.Step3.firstThree q)

theorem firstFourNumber_decode {n : ℕ} (q : QF (n+1)) :
    (firstFourNumber n (Encodable.encode q)).bind (YasuharaStep4Computability.unpackDNF n) =
      some (Yasuhara.Step4.firstFour q) := by
  rw [firstFourNumber_encode]
  exact YasuharaStep4Computability.unpack_packDNF _

theorem firstFourNumber_legacy_on_encode {n : ℕ} (q : QF (n+1)) :
    firstFourNumber n (Encodable.encode q) = YasuharaStep4Computability.firstFourNumber n (Encodable.encode q) := by
  rw [firstFourNumber_encode,YasuharaStep4Computability.firstFourNumber_encode]

theorem firstFourNumber_sound (n code out : ℕ) (h : firstFourNumber n code = some out) :
    ∃ q : QF (n+1), Encodable.encode q = code ∧
      out = YasuharaStep4Computability.packDNF (Yasuhara.Step4.firstFour q) := by
  cases hs : YasuharaUniformStep3.firstThreeNumber n code with
  | none => simp [firstFourNumber,hs] at h
  | some d =>
    obtain ⟨q,hq,_⟩ := YasuharaUniformStep3.firstThreeNumber_sound n code d hs
    refine ⟨q,hq,?_⟩
    rw [← hq,firstFourNumber_encode] at h
    exact (Option.some.inj h).symm

theorem firstFourNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n+1)) code = none) :
    firstFourNumber n code = none := by
  unfold firstFourNumber
  rw [YasuharaUniformStep3.firstThreeNumber_reject n code h]; rfl

theorem firstFourNumber_semantics (n code out : ℕ) (h : firstFourNumber n code = some out)
    (x : ℕ) (ρ : Env n) :
    ∃ q : QF (n+1), ∃ d : Yasuhara.Step4.DNF n,
      Encodable.decode code = some q ∧ YasuharaStep4Computability.unpackDNF n out = some d ∧
      (∀ c ∈ d, Yasuhara.Step3.optionalBounded c.congruence) ∧
      (Yasuhara.Step4.dnfEval d x ρ ↔ q.eval (push x ρ)) := by
  obtain ⟨q,hq,ho⟩ := firstFourNumber_sound n code out h
  refine ⟨q,Yasuhara.Step4.firstFour q,?_,?_,
    Yasuhara.Step4.firstFour_bounded q,
    Yasuhara.Step4.firstFour_correct q x ρ⟩
  · rw [← hq]; exact Encodable.encodek q
  · rw [ho]; exact YasuharaStep4Computability.unpack_packDNF _

theorem firstFourNumber_exists {n : ℕ} (q : QF (n+1)) (ρ : Env n) :
    (∃ x, Yasuhara.Step4.dnfEval (Yasuhara.Step4.firstFour q) x ρ) ↔ ∃ x, q.eval (push x ρ) :=
  Yasuhara.Step4.firstFour_exists_correct q ρ

theorem empty_dnf_regression (n : ℕ) :
    (step4Number n (YasuharaStep3Computability.packDNF ([] : Yasuhara.Step3.DNF n))).bind (YasuharaStep4Computability.unpackDNF n) = some [] := by
  rw [step4Number_decode]
  rfl

theorem absent_bounds_regression (n : ℕ) :
    ((step4Number n (YasuharaStep3Computability.packDNF ([⟨[], Yasuhara.Step3.Bounds.empty, none⟩] : Yasuhara.Step3.DNF n))).bind
      (YasuharaStep4Computability.unpackDNF n)).map (fun d => d.map (fun c => (c.upper, c.lower, c.congruence))) = some [(none, none, none)] := by
  rw [step4Number_decode]
  rfl

theorem true_scope_zero_regression :
    (firstFourNumber 0 (Encodable.encode (QF.top : QF 1))).bind (YasuharaStep4Computability.unpackDNF 0) =
      some [⟨[], 1, by decide, Term.zero, none, none, none⟩] := by
  rw [firstFourNumber_decode]
  rfl


theorem select_empty_regression (lower : Bool) : selectData lower [] = [⟨[],none⟩] := rfl

theorem select_ties_regression (lower : Bool) (t : TermTokens) :
    selectData lower [t,t] = [candidate lower [t,t] t,candidate lower [t,t] t] := rfl

theorem upper_orientation_regression (t s : TermTokens) :
    comparison false t s = positiveLt t (YasuharaUniformLiterals.succCode s) := rfl

theorem lower_orientation_regression (t s : TermTokens) :
    comparison true t s = positiveLt s (YasuharaUniformLiterals.succCode t) := rfl

theorem makeClause_guards (c : YasuharaUniformStep3.Clause) (u l : Selection) :
    (makeClause c u l).guards = c.guards ++ u.guards ++ l.guards := rfl

theorem makeClause_congruence (c : YasuharaUniformStep3.Clause) (u l : Selection) :
    (makeClause c u l).congruence = c.congruence := rfl

theorem duplicate_branches_regression {n : ℕ} (d : Yasuhara.Step3.DNF n) :
    step4 (YasuharaUniformStep3.outputCode (d ++ d)) =
      outputCode (Yasuhara.Step4.step4 d) ++ outputCode (Yasuhara.Step4.step4 d) := by
  rw [step4_exact]
  simp only [Yasuhara.Step4.step4,List.flatMap_append,outputCode,List.map_append]

theorem malformed_residual_rejected (n : ℕ) (b : YasuharaUniformStep3.Bounds)
    (h : decodeTerm n b.residual = none) : validateBounds n b = none := by
  rw [validateBounds_restore]
  simp [restoreBounds,both,h]

theorem terms_scope_zero_rejected :
    validateTerms 0 [[Encoding.Token.var,Encoding.Token.indexEnd]] = none := by
  rw [validateTerms_restore]; rfl

theorem terms_scope_one_accepted :
    validateTerms 1 [[Encoding.Token.var,Encoding.Token.indexEnd]] =
      some [[Encoding.Token.var,Encoding.Token.indexEnd]] := by
  rw [validateTerms_restore]; rfl

theorem canonicalDNF_reject (code : ℕ) (r : YasuharaUniformStep3.DNF)
    (hd : Encodable.decode code = some r) (he : Encodable.encode r ≠ code) : canonicalDNF code = none := by
  simp [canonicalDNF,hd,he]

end YuTong.Presburger.ComputabilityFoundation.YasuharaUniformStep4
