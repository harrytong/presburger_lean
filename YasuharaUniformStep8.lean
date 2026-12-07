module

public import YasuharaUniformStep7
public import YasuharaStep8Computability

/-!
Uniform Step 8 constructs the exact positive-expression token stream.
The existing expression, QF and Formula codes coincide on these outputs.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaUniformStep8

/-- Tokens of the existing typed expression; no new output encoding. -/
def exprCode {n : ℕ} (e : Yasuhara.Step8.Expr n) : TermTokens :=
  CoreTranslation.encodeCore e.toFormula

def lessTokens (s t : TermTokens) : TermTokens := .indexStep :: .eq :: (s ++ t)

def congTokens (p : YasuharaUniformLiterals.CongCode) : TermTokens :=
  .indexStep :: .var :: (Encoding.encodeIndex p.1.val ++ p.2.1 ++ p.2.2)

def atomTokens : YasuharaUniformLiterals.PositiveCode → TermTokens :=
  Sum.elim (fun p => lessTokens p.1 p.2) congTokens

def conjTokens (p q : TermTokens) : TermTokens := .conj :: (p ++ q)
def disjTokens (p q : TermTokens) : TermTokens := .disj :: (p ++ q)
def topTokens : TermTokens := [.indexStep,.zero]
def botTokens : TermTokens := [.indexStep,.succ]

theorem lessTokens_primrec : Primrec₂ lessTokens :=
  Primrec.list_cons.comp (Primrec.const Encoding.Token.indexStep)
    (Primrec.list_cons.comp (Primrec.const Encoding.Token.eq) Primrec.list_append)

theorem congTokens_primrec : Primrec congTokens :=
  Primrec.list_cons.comp (Primrec.const Encoding.Token.indexStep)
    (Primrec.list_cons.comp (Primrec.const Encoding.Token.var)
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (encodeIndex_primrec.comp (positiveCoefficient_value_primrec.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)))

theorem atomTokens_primrec : Primrec atomTokens :=
  YasuharaUniformLiterals.sumElim_primrec _ _ lessTokens_primrec congTokens_primrec

theorem conjTokens_primrec : Primrec₂ conjTokens :=
  Primrec.list_cons.comp (Primrec.const Encoding.Token.conj) Primrec.list_append

theorem disjTokens_primrec : Primrec₂ disjTokens :=
  Primrec.list_cons.comp (Primrec.const Encoding.Token.disj) Primrec.list_append

def anyTokens (es : List TermTokens) : TermTokens := es.foldr disjTokens botTokens

def clauseTokens (gs : List YasuharaUniformLiterals.PositiveCode) : TermTokens :=
  gs.foldr (fun a e => conjTokens (atomTokens a) e) topTokens

def dnfTokens (d : YasuharaUniformLiterals.DNFCode) : TermTokens := anyTokens (d.map clauseTokens)

theorem anyTokens_primrec : Primrec anyTokens := by
  have hs : Primrec₂ (fun (_ : List TermTokens) (p : TermTokens × TermTokens) => disjTokens p.1 p.2) :=
    disjTokens_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const botTokens) hs

theorem clauseTokens_primrec : Primrec clauseTokens := by
  have hs : Primrec₂ (fun (_ : List YasuharaUniformLiterals.PositiveCode)
      (p : YasuharaUniformLiterals.PositiveCode × TermTokens) => conjTokens (atomTokens p.1) p.2) :=
    conjTokens_primrec.comp (atomTokens_primrec.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const topTokens) hs

theorem dnfTokens_primrec : Primrec dnfTokens :=
  anyTokens_primrec.comp (Primrec.list_map Primrec.id (clauseTokens_primrec.comp Primrec.snd))

theorem input_positive_primrec :
    Primrec (fun c : YasuharaUniformStep7.Core => (⟨c.modulus, c.modulus_pos⟩ : PositiveCoefficient)) :=
  Primrec.fst.comp (YasuharaUniformStep7.core_raw_primrec)

theorem input_modulus_primrec : Primrec (@YasuharaUniformStep7.Core.modulus) :=
  positiveCoefficient_value_primrec.comp (input_positive_primrec)

theorem input_residue_primrec : Primrec (@YasuharaUniformStep7.Core.residue) :=
  Primrec.fst.comp (Primrec.snd.comp (YasuharaUniformStep7.core_raw_primrec))

theorem input_residual_primrec : Primrec (@YasuharaUniformStep7.Core.residual) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (YasuharaUniformStep7.core_raw_primrec)))

theorem input_upper_primrec : Primrec (@YasuharaUniformStep7.Core.upper) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (YasuharaUniformStep7.core_raw_primrec))))

theorem input_lower_primrec : Primrec (@YasuharaUniformStep7.Core.lower) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (YasuharaUniformStep7.core_raw_primrec))))

def smallCase (c : YasuharaUniformStep7.Core) : TermTokens :=
  conjTokens (lessTokens c.lower c.residual)
    (lessTokens (YasuharaUniformLiterals.addCode c.residual (YasuharaUniformLiterals.numeralCode c.residue)) c.upper)

/-- Offset i+1 is retained, including the endpoint N in the finite window. -/
def windowData (c : YasuharaUniformStep7.Core) (i : ℕ) : TermTokens :=
  conjTokens (lessTokens c.residual (YasuharaUniformLiterals.succCode c.lower))
    (conjTokens
      (lessTokens (YasuharaUniformLiterals.addCode c.lower (YasuharaUniformLiterals.numeralCode (i+1))) c.upper)
      (congTokens (⟨c.modulus,c.modulus_pos⟩,
        YasuharaUniformLiterals.addCode c.lower (YasuharaUniformLiterals.numeralCode (i+1)),
        YasuharaUniformLiterals.addCode c.residual (YasuharaUniformLiterals.numeralCode c.residue))))

def windowList (c : YasuharaUniformStep7.Core) : List TermTokens :=
  (List.range c.modulus).map (windowData c)

def eliminateCore (c : YasuharaUniformStep7.Core) : TermTokens :=
  disjTokens (smallCase c) (anyTokens (windowList c))

def processBranch (b : YasuharaUniformStep7.Branch) : TermTokens :=
  conjTokens (clauseTokens b.guards) (eliminateCore b.core)

def step8 (o : YasuharaUniformStep7.Output) : TermTokens :=
  disjTokens (anyTokens (o.pending.map processBranch)) (dnfTokens o.independent)

theorem smallCase_primrec : Primrec smallCase := by
  have hl := lessTokens_primrec.comp input_lower_primrec input_residual_primrec
  have hr := lessTokens_primrec.comp
    (YasuharaUniformLiterals.addCode_primrec.comp input_residual_primrec
      (YasuharaUniformLiterals.numeralCode_primrec.comp input_residue_primrec)) input_upper_primrec
  exact conjTokens_primrec.comp hl hr

theorem windowData_primrec : Primrec₂ windowData := by
  have hl : Primrec (fun p : YasuharaUniformStep7.Core × ℕ =>
      YasuharaUniformLiterals.addCode p.1.lower (YasuharaUniformLiterals.numeralCode (p.2+1))) :=
    YasuharaUniformLiterals.addCode_primrec.comp (input_lower_primrec.comp Primrec.fst)
      (YasuharaUniformLiterals.numeralCode_primrec.comp (Primrec.succ.comp Primrec.snd))
  have hr : Primrec (fun p : YasuharaUniformStep7.Core × ℕ =>
      YasuharaUniformLiterals.addCode p.1.residual (YasuharaUniformLiterals.numeralCode p.1.residue)) :=
    YasuharaUniformLiterals.addCode_primrec.comp (input_residual_primrec.comp Primrec.fst)
      (YasuharaUniformLiterals.numeralCode_primrec.comp (input_residue_primrec.comp Primrec.fst))
  have ha : Primrec (fun p : YasuharaUniformStep7.Core × ℕ =>
      lessTokens p.1.residual (YasuharaUniformLiterals.succCode p.1.lower)) :=
    lessTokens_primrec.comp (input_residual_primrec.comp Primrec.fst)
      (YasuharaUniformLiterals.succCode_primrec.comp (input_lower_primrec.comp Primrec.fst))
  have hb := lessTokens_primrec.comp hl (input_upper_primrec.comp Primrec.fst)
  have hc := congTokens_primrec.comp ((input_positive_primrec.comp Primrec.fst).pair (hl.pair hr))
  exact conjTokens_primrec.comp ha (conjTokens_primrec.comp hb hc)

theorem windowList_primrec : Primrec windowList :=
  Primrec.list_map (Primrec.list_range.comp input_modulus_primrec) windowData_primrec

theorem eliminateCore_primrec : Primrec eliminateCore :=
  disjTokens_primrec.comp smallCase_primrec (anyTokens_primrec.comp windowList_primrec)

theorem processBranch_primrec : Primrec processBranch :=
  conjTokens_primrec.comp
    (clauseTokens_primrec.comp (Primrec.fst.comp YasuharaUniformStep7.branch_fields_primrec))
    (eliminateCore_primrec.comp (Primrec.snd.comp YasuharaUniformStep7.branch_fields_primrec))

theorem step8_primrec : Primrec step8 :=
  disjTokens_primrec.comp
    (anyTokens_primrec.comp (Primrec.list_map (Primrec.fst.comp YasuharaUniformStep7.output_fields_primrec)
      (processBranch_primrec.comp Primrec.snd)))
    (dnfTokens_primrec.comp (Primrec.snd.comp YasuharaUniformStep7.output_fields_primrec))

theorem exprCode_encode {n : ℕ} (e : Yasuhara.Step8.Expr n) :
    Encodable.encode (exprCode e) = YasuharaStep8Computability.packExpr e := rfl

theorem exprCode_formula {n : ℕ} (e : Yasuhara.Step8.Expr n) :
    Encodable.encode (exprCode e) = Encodable.encode e.toFormula := rfl

theorem exprCode_qf {n : ℕ} (e : Yasuhara.Step8.Expr n) :
    Encodable.encode (exprCode e) = Encodable.encode e.toQF := by
  rw [exprCode_encode,YasuharaStep8Computability.packExpr_toQF]

theorem atomTokens_exact {n : ℕ} (a : Yasuhara.PositiveAtom n) :
    atomTokens (YasuharaUniformLiterals.positiveCode a) = exprCode (.atom a) := by
  cases a <;> rfl

theorem conjTokens_exact {n : ℕ} (p q : Yasuhara.Step8.Expr n) :
    conjTokens (exprCode p) (exprCode q) = exprCode (.conj p q) := rfl

theorem disjTokens_exact {n : ℕ} (p q : Yasuhara.Step8.Expr n) :
    disjTokens (exprCode p) (exprCode q) = exprCode (.disj p q) := rfl

theorem anyTokens_exact {n : ℕ} (es : List (Yasuhara.Step8.Expr n)) :
    anyTokens (es.map exprCode) = exprCode (Yasuhara.Step8.Expr.any es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change disjTokens (exprCode e) (anyTokens (es.map exprCode)) = _
    rw [ih]; rfl

theorem clauseTokens_exact {n : ℕ} (gs : Yasuhara.Clause n) :
    clauseTokens (gs.map YasuharaUniformLiterals.positiveCode) = exprCode (Yasuhara.Step8.Expr.ofClause gs) := by
  induction gs with
  | nil => rfl
  | cons a gs ih =>
    change conjTokens (atomTokens (YasuharaUniformLiterals.positiveCode a))
      (clauseTokens (gs.map YasuharaUniformLiterals.positiveCode)) = _
    rw [atomTokens_exact,ih]; rfl

theorem dnfTokens_exact {n : ℕ} (d : Yasuhara.DNF n) :
    dnfTokens (YasuharaUniformLiterals.dnfCode d) = exprCode (Yasuhara.Step8.Expr.ofDNF d) := by
  unfold dnfTokens YasuharaUniformLiterals.dnfCode Yasuhara.Step8.Expr.ofDNF
  simp only [List.map_map,Function.comp_def,clauseTokens_exact]
  simpa only [List.map_map,Function.comp_def] using anyTokens_exact (d.map Yasuhara.Step8.Expr.ofClause)

theorem smallCase_exact {n : ℕ} (c : Yasuhara.Step7.Core n) :
    smallCase (YasuharaUniformStep7.coreCode c) = exprCode (Yasuhara.Step8.smallCase c) := by
  simp only [smallCase,YasuharaUniformStep7.coreCode,YasuharaUniformLiterals.numeralCode_encode n]
  rfl

theorem windowData_exact {n : ℕ} (c : Yasuhara.Step7.Core n) (i : ℕ) :
    windowData (YasuharaUniformStep7.coreCode c) i =
      exprCode (YasuharaStep8Computability.windowData n c i) := by
  simp only [windowData,YasuharaUniformStep7.coreCode,YasuharaUniformLiterals.numeralCode_encode n]
  rfl

theorem windowData_fin {n : ℕ} (c : Yasuhara.Step7.Core n) (i : Fin c.modulus) :
    windowData (YasuharaUniformStep7.coreCode c) i.val = exprCode (Yasuhara.Step8.windowCase c i) := by
  rw [windowData_exact,YasuharaStep8Computability.windowData_fin]

theorem windowList_exact {n : ℕ} (c : Yasuhara.Step7.Core n) :
    windowList (YasuharaUniformStep7.coreCode c) =
      (YasuharaStep8Computability.windowList n c).map exprCode := by
  simp only [windowList,YasuharaUniformStep7.coreCode,YasuharaStep8Computability.windowList,
    List.map_map,Function.comp_def]
  exact congrArg (fun f : ℕ → TermTokens => (List.range c.modulus).map f) (funext (windowData_exact c))

theorem eliminateCore_exact {n : ℕ} (c : Yasuhara.Step7.Core n) :
    eliminateCore (YasuharaUniformStep7.coreCode c) = exprCode (Yasuhara.Step8.eliminateCore c) := by
  unfold eliminateCore
  rw [smallCase_exact,windowList_exact,anyTokens_exact,YasuharaStep8Computability.windowList_eq]
  rfl

theorem processBranch_exact {n : ℕ} (b : Yasuhara.Step7.Branch n) :
    processBranch (YasuharaUniformStep7.branchCode b) = exprCode (Yasuhara.Step8.processBranch b) := by
  unfold processBranch YasuharaUniformStep7.branchCode
  rw [clauseTokens_exact,eliminateCore_exact]
  rfl

theorem step8_exact {n : ℕ} (o : Yasuhara.Step7.Output n) :
    step8 (YasuharaUniformStep7.outputCode o) = exprCode (Yasuhara.Step8.step8 o) := by
  have hp : (o.pending.map YasuharaUniformStep7.branchCode).map processBranch =
      (o.pending.map Yasuhara.Step8.processBranch).map exprCode := by
    simp only [List.map_map,Function.comp_def,processBranch_exact]
  unfold step8 YasuharaUniformStep7.outputCode
  rw [hp,anyTokens_exact,dnfTokens_exact]
  rfl

/-- Validate all three term fields; positive modulus and bounded residue remain in the type. -/
def validateCore (n : ℕ) (c : YasuharaUniformStep7.Core) : Option YasuharaUniformStep7.Core :=
  (YasuharaUniformStep4.both (termCanonicalDecodeTokens n c.residual)
    (YasuharaUniformStep4.both (termCanonicalDecodeTokens n c.upper)
      (termCanonicalDecodeTokens n c.lower))).map
    (fun p => ⟨c.modulus,c.modulus_pos,c.residue,c.residue_lt,p.1,p.2.1,p.2.2⟩)

def restoreCore (n : ℕ) (c : YasuharaUniformStep7.Core) : Option (Yasuhara.Step7.Core n) :=
  (YasuharaUniformStep4.both (decodeTerm n c.residual)
    (YasuharaUniformStep4.both (decodeTerm n c.upper) (decodeTerm n c.lower))).map
    (fun p => ⟨c.modulus,c.modulus_pos,c.residue,c.residue_lt,p.1,p.2.1,p.2.2⟩)

theorem validateCore_primrec : Primrec₂ validateCore := by
  have hr := termCanonicalDecodeTokens_primrec.comp Primrec.fst (input_residual_primrec.comp Primrec.snd)
  have hu := termCanonicalDecodeTokens_primrec.comp Primrec.fst (input_upper_primrec.comp Primrec.snd)
  have hl := termCanonicalDecodeTokens_primrec.comp Primrec.fst (input_lower_primrec.comp Primrec.snd)
  have hs : Primrec₂ (fun (p : ℕ × YasuharaUniformStep7.Core)
      (r : TermTokens × TermTokens × TermTokens) =>
      (⟨p.2.modulus,p.2.modulus_pos,p.2.residue,p.2.residue_lt,r.1,r.2.1,r.2.2⟩ : YasuharaUniformStep7.Core)) := by
    have hf : Primrec (fun p : (ℕ × YasuharaUniformStep7.Core) × (TermTokens × TermTokens × TermTokens) =>
        (YasuharaUniformStep7.coreEquiv
          ⟨p.1.2.modulus,p.1.2.modulus_pos,p.1.2.residue,p.1.2.residue_lt,p.2.1,p.2.2.1,p.2.2.2⟩).val) :=
      (input_positive_primrec.comp (Primrec.snd.comp Primrec.fst)).pair
        ((input_residue_primrec.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
    have hg : Primrec (fun p : (ℕ × YasuharaUniformStep7.Core) × (TermTokens × TermTokens × TermTokens) =>
        YasuharaUniformStep7.coreEquiv
          ⟨p.1.2.modulus,p.1.2.modulus_pos,p.1.2.residue,p.1.2.residue_lt,p.2.1,p.2.2.1,p.2.2.2⟩) :=
      Primrec.subtype_val_iff.mp hf
    exact YasuharaUniformStep7.core_fromFields_primrec.comp hg
  exact Primrec.option_map
    (YasuharaUniformStep4.both_primrec.comp hr (YasuharaUniformStep4.both_primrec.comp hu hl)) hs

theorem validateCore_restore (n : ℕ) (c : YasuharaUniformStep7.Core) :
    validateCore n c = (restoreCore n c).map YasuharaUniformStep7.coreCode := by
  unfold validateCore restoreCore
  rw [termCanonicalDecodeTokens_eq_decode,termCanonicalDecodeTokens_eq_decode,termCanonicalDecodeTokens_eq_decode]
  cases decodeTerm n c.residual <;> cases decodeTerm n c.upper <;> cases decodeTerm n c.lower <;> rfl

theorem restoreCore_encode {n : ℕ} (c : Yasuhara.Step7.Core n) :
    restoreCore n (YasuharaUniformStep7.coreCode c) = some c := by
  simp only [restoreCore,YasuharaUniformStep7.coreCode,decodeTerm_encode,
    YasuharaUniformStep4.both,Option.bind_some,Option.map_some]

theorem restoreCore_sound (n : ℕ) (r : YasuharaUniformStep7.Core) (c : Yasuhara.Step7.Core n)
    (h : restoreCore n r = some c) : YasuharaUniformStep7.coreCode c = r := by
  cases ht : decodeTerm n r.residual with
  | none => simp [restoreCore,ht,YasuharaUniformStep4.both] at h
  | some t =>
    cases hu : decodeTerm n r.upper with
    | none => simp [restoreCore,ht,hu,YasuharaUniformStep4.both] at h
    | some u =>
      cases hl : decodeTerm n r.lower with
      | none => simp [restoreCore,ht,hu,hl,YasuharaUniformStep4.both] at h
      | some l =>
        have he : (⟨r.modulus,r.modulus_pos,r.residue,r.residue_lt,t,u,l⟩ : Yasuhara.Step7.Core n) = c := by
          simpa [restoreCore,ht,hu,hl,YasuharaUniformStep4.both] using h
        rw [← he]
        simp only [YasuharaUniformStep7.coreCode,decodeTerm_sound n r.residual t ht,
          decodeTerm_sound n r.upper u hu,decodeTerm_sound n r.lower l hl]

theorem input_pending_primrec : Primrec YasuharaUniformStep7.Output.pending :=
  Primrec.fst.comp YasuharaUniformStep7.output_fields_primrec

theorem input_independent_primrec : Primrec YasuharaUniformStep7.Output.independent :=
  Primrec.snd.comp YasuharaUniformStep7.output_fields_primrec

def validateBranch (n : ℕ) (b : YasuharaUniformStep7.Branch) : Option YasuharaUniformStep7.Branch :=
  (YasuharaUniformStep4.both (YasuharaUniformStep4.validateGuards n b.guards)
    (validateCore n b.core)).map (fun p => ⟨p.1,p.2⟩)

def restoreBranch (n : ℕ) (b : YasuharaUniformStep7.Branch) : Option (Yasuhara.Step7.Branch n) :=
  (YasuharaUniformStep4.both (YasuharaUniformStep2.restoreClause n b.guards)
    (restoreCore n b.core)).map (fun p => ⟨p.1,p.2⟩)

theorem validateBranch_primrec : Primrec₂ validateBranch :=
  (Primrec.option_map₁ YasuharaUniformStep7.branch_fromFields_primrec).comp
    (YasuharaUniformStep4.both_primrec.comp
      (YasuharaUniformStep4.validateGuards_primrec.comp Primrec.fst
        (Primrec.fst.comp (YasuharaUniformStep7.branch_fields_primrec.comp Primrec.snd)))
      (validateCore_primrec.comp Primrec.fst
        (Primrec.snd.comp (YasuharaUniformStep7.branch_fields_primrec.comp Primrec.snd))))

theorem validateBranch_restore (n : ℕ) (b : YasuharaUniformStep7.Branch) :
    validateBranch n b = (restoreBranch n b).map YasuharaUniformStep7.branchCode := by
  unfold validateBranch restoreBranch
  rw [YasuharaUniformStep4.validateGuards_restore,validateCore_restore]
  cases YasuharaUniformStep2.restoreClause n b.guards <;>
    cases restoreCore n b.core <;> rfl

theorem restoreBranch_encode {n : ℕ} (b : Yasuhara.Step7.Branch n) :
    restoreBranch n (YasuharaUniformStep7.branchCode b) = some b := by
  simp only [restoreBranch,YasuharaUniformStep7.branchCode,YasuharaUniformStep2.restoreClause_encode,
    restoreCore_encode,YasuharaUniformStep4.both,Option.bind_some,Option.map_some]

theorem restoreBranch_sound (n : ℕ) (r : YasuharaUniformStep7.Branch) (b : Yasuhara.Step7.Branch n)
    (h : restoreBranch n r = some b) : YasuharaUniformStep7.branchCode b = r := by
  cases hg : YasuharaUniformStep2.restoreClause n r.guards with
  | none => simp [restoreBranch,hg,YasuharaUniformStep4.both] at h
  | some gs =>
    cases hb : restoreCore n r.core with
    | none => simp [restoreBranch,hg,hb,YasuharaUniformStep4.both] at h
    | some body =>
      have he : (⟨gs,body⟩ : Yasuhara.Step7.Branch n) = b := by
        simpa [restoreBranch,hg,hb,YasuharaUniformStep4.both] using h
      have hgs : gs.map YasuharaUniformLiterals.positiveCode = r.guards :=
        YasuharaUniformStep2.restoreList_sound _ _ (YasuharaUniformStep2.restorePositive_sound n) _ _ hg
      rw [← he]
      simp only [YasuharaUniformStep7.branchCode,hgs,restoreCore_sound n r.core body hb]

def validatePending (n : ℕ) := YasuharaUniformStep2.restoreList (validateBranch n)
def restorePending (n : ℕ) := YasuharaUniformStep2.restoreList (restoreBranch n)

theorem validatePending_primrec : Primrec₂ validatePending :=
  YasuharaUniformStep3.restoreList_primrec _ validateBranch_primrec

theorem validatePending_restore (n : ℕ) (bs : List YasuharaUniformStep7.Branch) :
    validatePending n bs = (restorePending n bs).map (List.map YasuharaUniformStep7.branchCode) := by
  unfold validatePending
  rw [show validateBranch n = (fun b => (restoreBranch n b).map YasuharaUniformStep7.branchCode)
    from funext (validateBranch_restore n)]
  exact YasuharaUniformStep3.restoreList_map _ _ bs

theorem restorePending_encode {n : ℕ} (bs : List (Yasuhara.Step7.Branch n)) :
    restorePending n (bs.map YasuharaUniformStep7.branchCode) = some bs :=
  YasuharaUniformStep2.restoreList_encode _ _ restoreBranch_encode bs

theorem restorePending_sound (n : ℕ) (r : List YasuharaUniformStep7.Branch) (bs : List (Yasuhara.Step7.Branch n))
    (h : restorePending n r = some bs) : bs.map YasuharaUniformStep7.branchCode = r :=
  YasuharaUniformStep2.restoreList_sound _ _ (restoreBranch_sound n) r bs h

def validateOutput (n : ℕ) (o : YasuharaUniformStep7.Output) : Option YasuharaUniformStep7.Output :=
  (YasuharaUniformStep4.both (validatePending n o.pending) (YasuharaUniformStep6.validateIndependent n o.independent)).map
    (fun p => ⟨p.1,p.2⟩)

def restoreOutput (n : ℕ) (o : YasuharaUniformStep7.Output) : Option (Yasuhara.Step7.Output n) :=
  (YasuharaUniformStep4.both (restorePending n o.pending) (YasuharaUniformStep6.restoreIndependent n o.independent)).map
    (fun p => ⟨p.1,p.2⟩)

theorem validateOutput_primrec : Primrec₂ validateOutput :=
  (Primrec.option_map₁ YasuharaUniformStep7.output_fromFields_primrec).comp
    (YasuharaUniformStep4.both_primrec.comp
      (validatePending_primrec.comp Primrec.fst (input_pending_primrec.comp Primrec.snd))
      (YasuharaUniformStep6.validateIndependent_primrec.comp Primrec.fst (input_independent_primrec.comp Primrec.snd)))

theorem validateOutput_restore (n : ℕ) (o : YasuharaUniformStep7.Output) :
    validateOutput n o = (restoreOutput n o).map YasuharaUniformStep7.outputCode := by
  unfold validateOutput restoreOutput
  rw [validatePending_restore,YasuharaUniformStep6.validateIndependent_restore]
  cases restorePending n o.pending <;> cases YasuharaUniformStep6.restoreIndependent n o.independent <;> rfl

theorem restoreOutput_encode {n : ℕ} (o : Yasuhara.Step7.Output n) :
    restoreOutput n (YasuharaUniformStep7.outputCode o) = some o := by
  simp only [restoreOutput,YasuharaUniformStep7.outputCode,restorePending_encode,YasuharaUniformStep6.restoreIndependent_encode,
    YasuharaUniformStep4.both,Option.bind_some,Option.map_some]

theorem restoreOutput_sound (n : ℕ) (r : YasuharaUniformStep7.Output) (o : Yasuhara.Step7.Output n)
    (h : restoreOutput n r = some o) : YasuharaUniformStep7.outputCode o = r := by
  cases hp : restorePending n r.pending with
  | none => simp [restoreOutput,hp,YasuharaUniformStep4.both] at h
  | some bs =>
    cases hi : YasuharaUniformStep6.restoreIndependent n r.independent with
    | none => simp [restoreOutput,hp,hi,YasuharaUniformStep4.both] at h
    | some d =>
      have he : (⟨bs,d⟩ : Yasuhara.Step7.Output n) = o := by
        simpa [restoreOutput,hp,hi,YasuharaUniformStep4.both] using h
      rw [← he]
      simp only [YasuharaUniformStep7.outputCode,restorePending_sound n r.pending bs hp,
        YasuharaUniformStep6.restoreIndependent_sound n r.independent d hi]

def outputRun (n : ℕ) (d : YasuharaUniformStep7.Output) : Option TermTokens := (validateOutput n d).map step8

theorem outputRun_primrec : Primrec₂ outputRun :=
  (Primrec.option_map₁ step8_primrec).comp validateOutput_primrec

theorem outputRun_correct (n : ℕ) (d : YasuharaUniformStep7.Output) :
    outputRun n d = (restoreOutput n d).map (fun e => exprCode (Yasuhara.Step8.step8 e)) := by
  unfold outputRun
  rw [validateOutput_restore]
  simp only [Option.map_map,Function.comp_def,step8_exact]

theorem outputRun_encode {n : ℕ} (d : Yasuhara.Step7.Output n) :
    outputRun n (YasuharaUniformStep7.outputCode d) = some (exprCode (Yasuhara.Step8.step8 d)) := by
  rw [outputRun_correct,restoreOutput_encode]; rfl
/-- Canonical raw fields use exactly the existing Step 7 Output code. -/
def canonicalOutput (code : ℕ) : Option YasuharaUniformStep7.Output :=
  (Encodable.decode code).bind (fun d => if Encodable.encode d = code then some d else none)

theorem canonicalOutput_primrec : Primrec canonicalOutput := by
  have hs : Primrec₂ (fun (code : ℕ) (d : YasuharaUniformStep7.Output) =>
      if Encodable.encode d = code then some d else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.option_bind Primrec.decode hs

theorem canonicalOutput_encode {n : ℕ} (d : Yasuhara.Step7.Output n) :
    canonicalOutput (YasuharaStep7Computability.packOutput d) = some (YasuharaUniformStep7.outputCode d) := by
  rw [← YasuharaUniformStep7.outputCode_encode]
  simp [canonicalOutput,Encodable.encodek]

theorem canonicalOutput_sound (code : ℕ) (d : YasuharaUniformStep7.Output)
    (h : canonicalOutput code = some d) : Encodable.encode d = code := by
  cases hd : Encodable.decode (α := YasuharaUniformStep7.Output) code with
  | none => simp [canonicalOutput,hd] at h
  | some e =>
    by_cases he : Encodable.encode e = code
    · have hx : e = d := by simpa [canonicalOutput,hd,he] using h
      simpa only [hx] using he
    · simp [canonicalOutput,hd,he] at h

def step8Number (n code : ℕ) : Option ℕ :=
  (canonicalOutput code).bind (fun d => (outputRun n d).map Encodable.encode)

theorem step8Number_primrec : Primrec₂ step8Number := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : YasuharaUniformStep7.Output) =>
      (outputRun p.1 d).map Encodable.encode) :=
    (Primrec.option_map₁ Primrec.encode).comp
      (outputRun_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_bind (canonicalOutput_primrec.comp Primrec.snd) hs

theorem step8Number_computable : Computable₂ step8Number := step8Number_primrec.to_comp

theorem step8Number_encode {n : ℕ} (d : Yasuhara.Step7.Output n) :
    step8Number n (YasuharaStep7Computability.packOutput d) =
      some (YasuharaStep8Computability.packExpr (Yasuhara.Step8.step8 d)) := by
  simp [step8Number,canonicalOutput_encode,outputRun_encode,exprCode_encode]

theorem step8Number_decode {n : ℕ} (d : Yasuhara.Step7.Output n) :
    (step8Number n (YasuharaStep7Computability.packOutput d)).bind (YasuharaStep8Computability.unpackExpr n) =
      some (Yasuhara.Step8.step8 d) := by
  rw [step8Number_encode]
  exact YasuharaStep8Computability.unpack_packExpr _

theorem step8Number_legacy_on_encode {n : ℕ} (d : Yasuhara.Step7.Output n) :
    step8Number n (YasuharaStep7Computability.packOutput d) =
      YasuharaStep8Computability.step8Number n (YasuharaStep7Computability.packOutput d) := by
  rw [step8Number_encode,YasuharaStep8Computability.step8Number_encode]

theorem step8Number_sound (n code out : ℕ) (h : step8Number n code = some out) :
    ∃ d : Yasuhara.Step7.Output n, YasuharaStep7Computability.packOutput d = code ∧
      out = YasuharaStep8Computability.packExpr (Yasuhara.Step8.step8 d) := by
  cases hc : canonicalOutput code with
  | none => simp [step8Number,hc] at h
  | some raw =>
    have hr : (outputRun n raw).map Encodable.encode = some out := by simpa [step8Number,hc] using h
    rw [outputRun_correct] at hr
    cases hd : restoreOutput n raw with
    | none => simp [hd] at hr
    | some d =>
      have ho : Encodable.encode (exprCode (Yasuhara.Step8.step8 d)) = out := by simpa [hd] using hr
      refine ⟨d,?_,?_⟩
      · rw [← YasuharaUniformStep7.outputCode_encode,restoreOutput_sound n raw d hd]
        exact canonicalOutput_sound code raw hc
      · rw [exprCode_encode] at ho
        exact ho.symm

theorem step8Number_accepts_iff (n code : ℕ) :
    (∃ out, step8Number n code = some out) ↔ ∃ d : Yasuhara.Step7.Output n, YasuharaStep7Computability.packOutput d = code := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨d,hd,_⟩ := step8Number_sound n code out h
    exact ⟨d,hd⟩
  · rintro ⟨d,rfl⟩
    exact ⟨_,step8Number_encode d⟩

theorem step8Number_reject (n code : ℕ) (h : YasuharaStep7Computability.unpackOutput n code = none) :
    step8Number n code = none := by
  cases hs : step8Number n code with
  | none => rfl
  | some out =>
    obtain ⟨d,hd,_⟩ := step8Number_sound n code out hs
    rw [← hd,YasuharaStep7Computability.unpack_packOutput] at h
    cases h

/-- Uniform pipeline composition, including all rejection paths. -/
def firstEightNumber (n code : ℕ) : Option ℕ :=
  (YasuharaUniformStep7.firstSevenNumber n code).bind (step8Number n)

theorem firstEightNumber_primrec : Primrec₂ firstEightNumber := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : ℕ) => step8Number p.1 d) :=
    step8Number_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind YasuharaUniformStep7.firstSevenNumber_primrec hs

theorem firstEightNumber_computable : Computable₂ firstEightNumber := firstEightNumber_primrec.to_comp

theorem firstEightNumber_pipeline (n code : ℕ) :
    (YasuharaUniformStep7.firstSevenNumber n code).bind (step8Number n) = firstEightNumber n code := rfl

theorem firstEightNumber_encode {n : ℕ} (q : QF (n+1)) :
    firstEightNumber n (Encodable.encode q) =
      some (YasuharaStep8Computability.packExpr (Yasuhara.Step8.firstEight q)) := by
  unfold firstEightNumber
  rw [YasuharaUniformStep7.firstSevenNumber_encode]
  exact step8Number_encode (Yasuhara.Step7.firstSeven q)

theorem firstEightNumber_decode {n : ℕ} (q : QF (n+1)) :
    (firstEightNumber n (Encodable.encode q)).bind (YasuharaStep8Computability.unpackExpr n) =
      some (Yasuhara.Step8.firstEight q) := by
  rw [firstEightNumber_encode]
  exact YasuharaStep8Computability.unpack_packExpr _

theorem firstEightNumber_legacy_on_encode {n : ℕ} (q : QF (n+1)) :
    firstEightNumber n (Encodable.encode q) = YasuharaStep8Computability.firstEightNumber n (Encodable.encode q) := by
  rw [firstEightNumber_encode,YasuharaStep8Computability.firstEightNumber_encode]

theorem firstEightNumber_sound (n code out : ℕ) (h : firstEightNumber n code = some out) :
    ∃ q : QF (n+1), Encodable.encode q = code ∧
      out = YasuharaStep8Computability.packExpr (Yasuhara.Step8.firstEight q) := by
  cases hs : YasuharaUniformStep7.firstSevenNumber n code with
  | none => simp [firstEightNumber,hs] at h
  | some d =>
    obtain ⟨q,hq,_⟩ := YasuharaUniformStep7.firstSevenNumber_sound n code d hs
    refine ⟨q,hq,?_⟩
    rw [← hq,firstEightNumber_encode] at h
    exact (Option.some.inj h).symm

theorem firstEightNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n+1)) code = none) :
    firstEightNumber n code = none := by
  unfold firstEightNumber
  rw [YasuharaUniformStep7.firstSevenNumber_reject n code h]; rfl

theorem step8Number_semantics (n code out : ℕ) (h : step8Number n code = some out) (ρ : Env n) :
    ∃ d : Yasuhara.Step7.Output n, ∃ e : Yasuhara.Step8.Expr n,
      YasuharaStep7Computability.unpackOutput n code = some d ∧
      YasuharaStep8Computability.unpackExpr n out = some e ∧
      (e.eval ρ ↔ d.eval ρ) ∧ (Yasuhara.Step8.render e).quantifierCount = 0 := by
  obtain ⟨d,hd,ho⟩ := step8Number_sound n code out h
  refine ⟨d,Yasuhara.Step8.step8 d,?_,?_,Yasuhara.Step8.step8_correct d ρ,Yasuhara.Step8.render_quantifiers _⟩
  · rw [← hd]; exact YasuharaStep7Computability.unpack_packOutput _
  · rw [ho]; exact YasuharaStep8Computability.unpack_packExpr _

theorem firstEightNumber_semantics (n code out : ℕ) (h : firstEightNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n+1), ∃ e : Yasuhara.Step8.Expr n,
      Encodable.decode code = some q ∧ YasuharaStep8Computability.unpackExpr n out = some e ∧
      (e.eval ρ ↔ ∃ x, q.eval (push x ρ)) ∧ (Yasuhara.Step8.render e).quantifierCount = 0 := by
  obtain ⟨q,hq,ho⟩ := firstEightNumber_sound n code out h
  refine ⟨q,Yasuhara.Step8.firstEight q,?_,?_,Yasuhara.Step8.firstEight_correct q ρ,
    Yasuhara.Step8.firstEight_quantifiers q⟩
  · rw [← hq]; exact Encodable.encodek q
  · rw [ho]; exact YasuharaStep8Computability.unpack_packExpr _

theorem firstEightNumber_render_semantics (n code out : ℕ) (h : firstEightNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n+1), ∃ e : Yasuhara.Step8.Expr n,
      Encodable.decode code = some q ∧ YasuharaStep8Computability.unpackExpr n out = some e ∧
      ((Yasuhara.Step8.render e).eval ρ ↔ ∃ x, q.eval (push x ρ)) := by
  obtain ⟨q,hq,ho⟩ := firstEightNumber_sound n code out h
  refine ⟨q,Yasuhara.Step8.firstEight q,?_,?_,Yasuhara.Step8.firstEight_render_correct q ρ⟩
  · rw [← hq]; exact Encodable.encodek q
  · rw [ho]; exact YasuharaStep8Computability.unpack_packExpr _

theorem firstEightNumber_check_semantics (n code out : ℕ) (h : firstEightNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n+1), ∃ e : Yasuhara.Step8.Expr n,
      Encodable.decode code = some q ∧ YasuharaStep8Computability.unpackExpr n out = some e ∧
      (e.check ρ = true ↔ ∃ x, q.eval (push x ρ)) := by
  obtain ⟨q,hq,ho⟩ := firstEightNumber_sound n code out h
  refine ⟨q,Yasuhara.Step8.firstEight q,?_,?_,Yasuhara.Step8.firstEight_check_correct q ρ⟩
  · rw [← hq]; exact Encodable.encodek q
  · rw [ho]; exact YasuharaStep8Computability.unpack_packExpr _

/-- Rendering requires no numeric conversion: the prior three encodings agree. -/
theorem packExpr_formula {n : ℕ} (e : Yasuhara.Step8.Expr n) :
    YasuharaStep8Computability.packExpr e = Encodable.encode e.toFormula := rfl

theorem step8Number_formula_decode {n : ℕ} (d : Yasuhara.Step7.Output n) :
    (step8Number n (YasuharaStep7Computability.packOutput d)).bind
      (fun k => Encodable.decode (α := Formula n) k) = some (Yasuhara.Step8.step8 d).toFormula := by
  rw [step8Number_encode,packExpr_formula]
  exact Encodable.encodek _

theorem step8Number_qf_decode {n : ℕ} (d : Yasuhara.Step7.Output n) :
    (step8Number n (YasuharaStep7Computability.packOutput d)).bind
      (fun k => Encodable.decode (α := QF n) k) = some (Yasuhara.Step8.step8 d).toQF := by
  rw [step8Number_encode,YasuharaStep8Computability.packExpr_toQF]
  exact Encodable.encodek _

theorem firstEightNumber_formula_decode {n : ℕ} (q : QF (n+1)) :
    (firstEightNumber n (Encodable.encode q)).bind
      (fun k => Encodable.decode (α := Formula n) k) = some (Yasuhara.Step8.firstEight q).toFormula := by
  rw [firstEightNumber_encode,packExpr_formula]
  exact Encodable.encodek _

theorem firstEightNumber_qf_decode {n : ℕ} (q : QF (n+1)) :
    (firstEightNumber n (Encodable.encode q)).bind
      (fun k => Encodable.decode (α := QF n) k) = some (Yasuhara.Step8.firstEight q).toQF := by
  rw [firstEightNumber_encode,YasuharaStep8Computability.packExpr_toQF]
  exact Encodable.encodek _

theorem firstEightNumber_positive (n code out : ℕ) (h : firstEightNumber n code = some out) :
    ∃ e : Yasuhara.Step8.Expr n, YasuharaStep8Computability.unpackExpr n out = some e ∧
      YasuharaStep8Computability.positiveShape e.toFormula = true := by
  obtain ⟨q,_,ho⟩ := firstEightNumber_sound n code out h
  refine ⟨Yasuhara.Step8.firstEight q,?_,YasuharaStep8Computability.toFormula_valid _⟩
  rw [ho]; exact YasuharaStep8Computability.unpack_packExpr _

theorem windowList_length (c : YasuharaUniformStep7.Core) : (windowList c).length = c.modulus := by
  simp [windowList]

theorem window_offset_coverage (c : YasuharaUniformStep7.Core) (j : ℕ)
    (hj : 1 ≤ j) (hN : j ≤ c.modulus) :
    ∃ i ∈ List.range c.modulus, i+1=j := by
  refine ⟨j-1,List.mem_range.mpr (by omega),by omega⟩

theorem duplicate_branch_structure (b : YasuharaUniformStep7.Branch) (d : YasuharaUniformLiterals.DNFCode) :
    step8 ⟨[b,b],d⟩ =
      disjTokens (disjTokens (processBranch b) (disjTokens (processBranch b) botTokens)) (dnfTokens d) := rfl

theorem guard_structure (b : YasuharaUniformStep7.Branch) :
    processBranch b = conjTokens (clauseTokens b.guards) (eliminateCore b.core) := rfl

theorem zero_witness_regression {n : ℕ} (ρ : Env n) :
    (Yasuhara.Step8.eliminateCore (⟨2, by decide, 0, by decide, Term.succ Term.zero,
      Term.succ (Term.succ Term.zero), Term.zero⟩ : Yasuhara.Step7.Core n)).check ρ = true := Yasuhara.Step8.zero_core_check ρ

theorem endpoint_regression {n : ℕ} (ρ : Env n) :
    (Yasuhara.Step8.eliminateCore (⟨3, by decide, 0, by decide, Term.zero,
      Term.numeral 4, Term.zero⟩ : Yasuhara.Step7.Core n)).check ρ = true := Yasuhara.Step8.endpoint_core_check ρ

theorem empty_interval_regression {n : ℕ} (ρ : Env n) :
    ¬ (Yasuhara.Step8.eliminateCore (⟨2, by decide, 0, by decide, Term.zero,
      Term.numeral 6, Term.numeral 5⟩ : Yasuhara.Step7.Core n)).eval ρ := Yasuhara.Step8.empty_core_rejected ρ

theorem empty_output_regression (n : ℕ) :
    (step8Number n (YasuharaStep7Computability.packOutput (⟨[], []⟩ : Yasuhara.Step7.Output n))).bind (YasuharaStep8Computability.unpackExpr n) =
      some (.disj .bot .bot) := by
  rw [step8Number_decode]
  rfl

theorem true_scope_zero_regression :
    (firstEightNumber 0 (Encodable.encode (QF.top : QF 1))).bind (YasuharaStep8Computability.unpackExpr 0) =
      some (.disj .bot (.disj .top .bot)) := by
  rw [firstEightNumber_decode]
  rfl

theorem false_scope_zero_regression :
    (firstEightNumber 0 (Encodable.encode (QF.bot : QF 1))).bind (YasuharaStep8Computability.unpackExpr 0) =
      some (.disj .bot .bot) := by
  rw [firstEightNumber_decode]
  rfl

theorem malformed_residual_rejected (n : ℕ) (c : YasuharaUniformStep7.Core)
    (h : decodeTerm n c.residual = none) : validateCore n c = none := by
  unfold validateCore
  rw [termCanonicalDecodeTokens_eq_decode,h]
  simp [YasuharaUniformStep4.both]

theorem malformed_upper_rejected (n : ℕ) (c : YasuharaUniformStep7.Core)
    (h : decodeTerm n c.upper = none) : validateCore n c = none := by
  unfold validateCore
  rw [termCanonicalDecodeTokens_eq_decode n c.upper,h]
  simp [YasuharaUniformStep4.both]

theorem malformed_lower_rejected (n : ℕ) (c : YasuharaUniformStep7.Core)
    (h : decodeTerm n c.lower = none) : validateCore n c = none := by
  unfold validateCore
  rw [termCanonicalDecodeTokens_eq_decode n c.lower,h]
  simp [YasuharaUniformStep4.both]

theorem malformed_scope_zero_rejected :
    validateCore 0 ⟨1,by decide,0,by decide,[Encoding.Token.var,Encoding.Token.indexEnd],
      [Encoding.Token.zero],[Encoding.Token.zero]⟩ = none := by
  apply malformed_residual_rejected
  rfl

theorem modulus_one_window (r u l : TermTokens) :
    windowList ⟨1,by decide,0,by decide,r,u,l⟩ = [windowData ⟨1,by decide,0,by decide,r,u,l⟩ 0] := rfl

theorem canonicalOutput_reject (code : ℕ) (r : YasuharaUniformStep7.Output)
    (hd : Encodable.decode code = some r) (he : Encodable.encode r ≠ code) : canonicalOutput code = none := by
  simp [canonicalOutput,hd,he]

end YuTong.Presburger.ComputabilityFoundation.YasuharaUniformStep8
