module

public import YasuharaStep7Computability
public import YasuharaStep8

/-!
Primitive recursiveness of the unchanged Step 8 at each fixed finite scope.
A positive-expression representation uses the existing Formula token encoding.
The corrected window is constructed exactly, including offsets 1 through N.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaStep8Computability

/-- Validity, validity after dropping one token, and whether the head is eq. -/
abbrev ScanState := Bool × Bool × Bool

def scanStep (t : Encoding.Token) (s : ScanState) : ScanState :=
  (if t = .indexStep then (if s.2.2 then s.2.1 else s.1)
   else if t = .eq then false else if t = .neg then false
   else qfTagAllowed t && s.1, s.1, decide (t = .eq))

def scan (xs : TermTokens) : Bool := (xs.foldr scanStep (true, true, false)).1

theorem scanStep_primrec : Primrec₂ scanStep := by
  have hv : Primrec (fun p : Encoding.Token × ScanState =>
      if p.1 = .indexStep then (if p.2.2.2 then p.2.2.1 else p.2.1)
      else if p.1 = .eq then false else if p.1 = .neg then false
      else qfTagAllowed p.1 && p.2.1) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.indexStep))
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const true))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.snd))
      (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.eq)) (Primrec.const false)
        (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.neg)) (Primrec.const false)
          (boolAnd_primrec.comp (qfTagAllowed_primrec.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))))
  have flag : Primrec (fun p : Encoding.Token × ScanState =>
      if p.1 = Encoding.Token.eq then true else false) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.eq))
      (Primrec.const true) (Primrec.const false)
  have decideFlag : Primrec (fun p : Encoding.Token × ScanState => decide (p.1 = Encoding.Token.eq)) :=
    flag.of_eq (fun p => by by_cases h : p.1 = Encoding.Token.eq <;> simp [h])
  exact hv.pair ((Primrec.fst.comp Primrec.snd).pair decideFlag)

theorem scan_primrec : Primrec scan := by
  have hs : Primrec₂ (fun (_ : TermTokens) (p : Encoding.Token × ScanState) => scanStep p.1 p.2) :=
    scanStep_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.fst.comp (Primrec.list_foldr Primrec.id (Primrec.const ((true, true, false) : ScanState)) hs)

theorem scan_index (k : ℕ) (rest : TermTokens) : scan (Encoding.encodeIndex k ++ rest) = scan rest := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k <;> exact ih

theorem scan_term {n : ℕ} (t : Term n) (rest : TermTokens) :
    scan (Encoding.encodeTerm t ++ rest) = scan rest := by
  induction t generalizing rest with
  | zero => rfl
  | var i =>
    change scan (Encoding.encodeIndex i.val ++ rest) = scan rest
    exact scan_index _ _
  | succ t ih => exact ih rest
  | add s t hs ht =>
    change scan ((Encoding.encodeTerm s ++ Encoding.encodeTerm t) ++ rest) = scan rest
    rw [List.append_assoc, hs, ht]

theorem scan_positiveAtom {n : ℕ} (a : Yasuhara.PositiveAtom n) (rest : TermTokens) :
    scan (CoreTranslation.encodeAtom a.toAtom ++ rest) = scan rest := by
  cases a with
  | lt s t =>
    change scan ((Encoding.encodeTerm s ++ Encoding.encodeTerm t) ++ rest) = scan rest
    rw [List.append_assoc, scan_term, scan_term]
  | cong k hk s t =>
    change scan (((Encoding.encodeIndex k ++ Encoding.encodeTerm s) ++ Encoding.encodeTerm t) ++ rest) = scan rest
    rw [List.append_assoc, List.append_assoc, scan_index, scan_term, scan_term]

/-- Semantic shape test on Formula; no arithmetic evaluation is involved. -/
def positiveShape : {n : ℕ} → Formula n → Bool
  | _, .atom (.eq _ _) => false
  | _, .atom (.lt _ _) => true
  | _, .atom (.cong _ _ _ _) => true
  | _, .top => true
  | _, .bot => true
  | _, .conj p q => positiveShape p && positiveShape q
  | _, .disj p q => positiveShape p && positiveShape q
  | _, _ => false

theorem scan_formula {n : ℕ} (f : Formula n) (rest : TermTokens) :
    scan (CoreTranslation.encodeCore f ++ rest) = (positiveShape f && scan rest) := by
  induction f generalizing rest with
  | atom a =>
    cases a with
    | eq s t => rfl
    | lt s t => exact scan_positiveAtom (Yasuhara.PositiveAtom.lt s t) rest
    | cong k hk s t => exact scan_positiveAtom (Yasuhara.PositiveAtom.cong k hk s t) rest
  | top => rfl
  | bot => rfl
  | neg p ih => rfl
  | conj p q hp hq =>
    change scan ((CoreTranslation.encodeCore p ++ CoreTranslation.encodeCore q) ++ rest) = _
    rw [List.append_assoc, hp, hq]
    exact (Bool.and_assoc _ _ _).symm
  | disj p q hp hq =>
    change scan ((CoreTranslation.encodeCore p ++ CoreTranslation.encodeCore q) ++ rest) = _
    rw [List.append_assoc, hp, hq]
    exact (Bool.and_assoc _ _ _).symm
  | imp p q hp hq => rfl
  | iff p q hp hq => rfl
  | ex p hp => rfl
  | all p hp => rfl

theorem positiveShape_primrec (n : ℕ) : Primrec (@positiveShape n) := by
  have h := scan_primrec.comp (core_token_encode_primrec n)
  exact Primrec.of_eq h (fun f => by simpa [scan] using scan_formula f [])

def PositiveFormula {n : ℕ} (f : Formula n) : Prop := positiveShape f = true

instance positiveFormulaDecidable (n : ℕ) (f : Formula n) : Decidable (PositiveFormula f) :=
  inferInstanceAs (Decidable (positiveShape f = true))

theorem positiveFormula_primrec (n : ℕ) : PrimrecPred (@PositiveFormula n) :=
  Primrec.eq.comp (positiveShape_primrec n) (Primrec.const true)

instance positiveFormulaPrimcodable (n : ℕ) : Primcodable {f : Formula n // PositiveFormula f} :=
  Primcodable.subtype (positiveFormula_primrec n)

def fromFormula : {n : ℕ} → Formula n → Yasuhara.Step8.Expr n
  | _, .atom (.lt s t) => .atom (.lt s t)
  | _, .atom (.cong k hk s t) => .atom (.cong k hk s t)
  | _, .top => .top
  | _, .conj p q => .conj (fromFormula p) (fromFormula q)
  | _, .disj p q => .disj (fromFormula p) (fromFormula q)
  | _, _ => .bot

theorem toFormula_valid {n : ℕ} (e : Yasuhara.Step8.Expr n) : PositiveFormula e.toFormula := by
  induction e with
  | atom a => cases a <;> rfl
  | top => rfl
  | bot => rfl
  | conj p q hp hq =>
    change (positiveShape p.toFormula && positiveShape q.toFormula) = true
    change positiveShape p.toFormula = true at hp
    change positiveShape q.toFormula = true at hq
    rw [hp, hq]
    rfl
  | disj p q hp hq =>
    change (positiveShape p.toFormula && positiveShape q.toFormula) = true
    change positiveShape p.toFormula = true at hp
    change positiveShape q.toFormula = true at hq
    rw [hp, hq]
    rfl

theorem fromFormula_toFormula {n : ℕ} (e : Yasuhara.Step8.Expr n) : fromFormula e.toFormula = e := by
  induction e with
  | atom a => cases a <;> rfl
  | top => rfl
  | bot => rfl
  | conj p q hp hq => exact congrArg₂ Yasuhara.Step8.Expr.conj hp hq
  | disj p q hp hq => exact congrArg₂ Yasuhara.Step8.Expr.disj hp hq

theorem toFormula_fromFormula {n : ℕ} (f : Formula n) (h : PositiveFormula f) :
    (fromFormula f).toFormula = f := by
  induction f with
  | atom a => cases a <;> simp_all [PositiveFormula, positiveShape, fromFormula, Yasuhara.Step8.Expr.toFormula, Yasuhara.PositiveAtom.toAtom]
  | top => rfl
  | bot => rfl
  | neg p ih => simp [PositiveFormula, positiveShape] at h
  | conj p q hp hq =>
    have hh : PositiveFormula p ∧ PositiveFormula q := by simpa only [PositiveFormula, positiveShape, Bool.and_eq_true] using h
    exact congrArg₂ Formula.conj (hp hh.1) (hq hh.2)
  | disj p q hp hq =>
    have hh : PositiveFormula p ∧ PositiveFormula q := by simpa only [PositiveFormula, positiveShape, Bool.and_eq_true] using h
    exact congrArg₂ Formula.disj (hp hh.1) (hq hh.2)
  | imp p q hp hq => simp [PositiveFormula, positiveShape] at h
  | iff p q hp hq => simp [PositiveFormula, positiveShape] at h
  | ex p hp => simp [PositiveFormula, positiveShape] at h
  | all p hp => simp [PositiveFormula, positiveShape] at h

def exprEquiv (n : ℕ) : Yasuhara.Step8.Expr n ≃ {f : Formula n // PositiveFormula f} where
  toFun e := ⟨e.toFormula, toFormula_valid e⟩
  invFun f := fromFormula f.val
  left_inv := fromFormula_toFormula
  right_inv f := Subtype.ext (toFormula_fromFormula f.val f.property)

instance exprPrimcodable (n : ℕ) : Primcodable (Yasuhara.Step8.Expr n) :=
  Primcodable.ofEquiv {f : Formula n // PositiveFormula f} (exprEquiv n)

theorem toFormula_primrec (n : ℕ) : Primrec (@Yasuhara.Step8.Expr.toFormula n) := by
  have he : Primrec (exprEquiv n) := Primrec.of_equiv
  exact Primrec.subtype_val.comp he

theorem expr_encode_eq {n : ℕ} (e : Yasuhara.Step8.Expr n) :
    Encodable.encode e = pack (CoreTranslation.encodeCore e.toFormula) := rfl

theorem expr_primrec_of_tokens {α : Type} [Primcodable α] {n : ℕ}
    (f : α → Yasuhara.Step8.Expr n) (h : Primrec (fun a => CoreTranslation.encodeCore (f a).toFormula)) : Primrec f := by
  apply Primrec.encode_iff.mp
  exact pack_primrec.comp h

theorem atom_primrec (n : ℕ) : Primrec (@Yasuhara.Step8.Expr.atom n) :=
  expr_primrec_of_tokens _ ((atom_token_encode_primrec n).comp (YasuharaLiterals.positive_toAtom_primrec n))

theorem conj_primrec (n : ℕ) : Primrec₂ (@Yasuhara.Step8.Expr.conj n) := by
  apply expr_primrec_of_tokens
  have he := (core_token_encode_primrec n).comp (toFormula_primrec n)
  exact Primrec.list_cons.comp (Primrec.const Encoding.Token.conj)
    (Primrec.list_append.comp (he.comp Primrec.fst) (he.comp Primrec.snd))

theorem disj_primrec (n : ℕ) : Primrec₂ (@Yasuhara.Step8.Expr.disj n) := by
  apply expr_primrec_of_tokens
  have he := (core_token_encode_primrec n).comp (toFormula_primrec n)
  exact Primrec.list_cons.comp (Primrec.const Encoding.Token.disj)
    (Primrec.list_append.comp (he.comp Primrec.fst) (he.comp Primrec.snd))

theorem toQF_formula {n : ℕ} (e : Yasuhara.Step8.Expr n) : qfToCore e.toQF = e.toFormula := by
  induction e <;> simp_all [qfToCore, Yasuhara.Step8.Expr.toQF, Yasuhara.Step8.Expr.toFormula]

theorem toQF_primrec (n : ℕ) : Primrec (@Yasuhara.Step8.Expr.toQF n) := by
  apply qf_primrec_of_tokens
  have h := (core_token_encode_primrec n).comp (toFormula_primrec n)
  exact Primrec.of_eq h (fun e => congrArg CoreTranslation.encodeCore (toQF_formula e).symm)

def anyFold (n : ℕ) (es : List (Yasuhara.Step8.Expr n)) : Yasuhara.Step8.Expr n := es.foldr Yasuhara.Step8.Expr.disj .bot

theorem anyFold_eq (n : ℕ) (es : List (Yasuhara.Step8.Expr n)) : anyFold n es = Yasuhara.Step8.Expr.any es := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (Yasuhara.Step8.Expr.disj e) ih

theorem any_primrec (n : ℕ) : Primrec (@Yasuhara.Step8.Expr.any n) := by
  have hs : Primrec₂ (fun (_ : List (Yasuhara.Step8.Expr n)) (p : Yasuhara.Step8.Expr n × Yasuhara.Step8.Expr n) => Yasuhara.Step8.Expr.disj p.1 p.2) :=
    (disj_primrec n).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have h : Primrec (anyFold n) := Primrec.list_foldr Primrec.id (Primrec.const (Yasuhara.Step8.Expr.bot : Yasuhara.Step8.Expr n)) hs
  exact Primrec.of_eq h (anyFold_eq n)

def clauseFold (n : ℕ) (gs : Yasuhara.Clause n) : Yasuhara.Step8.Expr n := gs.foldr (fun a e => .conj (.atom a) e) .top

theorem clauseFold_eq (n : ℕ) (gs : Yasuhara.Clause n) : clauseFold n gs = Yasuhara.Step8.Expr.ofClause gs := by
  induction gs with
  | nil => rfl
  | cons a gs ih => exact congrArg (Yasuhara.Step8.Expr.conj (.atom a)) ih

theorem ofClause_primrec (n : ℕ) : Primrec (@Yasuhara.Step8.Expr.ofClause n) := by
  have hs : Primrec₂ (fun (_ : Yasuhara.Clause n) (p : Yasuhara.PositiveAtom n × Yasuhara.Step8.Expr n) => Yasuhara.Step8.Expr.conj (.atom p.1) p.2) :=
    (conj_primrec n).comp ((atom_primrec n).comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have h : Primrec (clauseFold n) := Primrec.list_foldr Primrec.id (Primrec.const (Yasuhara.Step8.Expr.top : Yasuhara.Step8.Expr n)) hs
  exact Primrec.of_eq h (clauseFold_eq n)

theorem ofDNF_primrec (n : ℕ) : Primrec (@Yasuhara.Step8.Expr.ofDNF n) :=
  (any_primrec n).comp (Primrec.list_map Primrec.id ((ofClause_primrec n).comp Primrec.snd))

theorem input_positive_primrec (n : ℕ) :
    Primrec (fun c : Yasuhara.Step7.Core n => (⟨c.modulus, c.modulus_pos⟩ : PositiveCoefficient)) :=
  Primrec.fst.comp (YasuharaStep7Computability.core_raw_primrec n)

theorem input_modulus_primrec (n : ℕ) : Primrec (@Yasuhara.Step7.Core.modulus n) :=
  positiveCoefficient_value_primrec.comp (input_positive_primrec n)

theorem input_residue_primrec (n : ℕ) : Primrec (@Yasuhara.Step7.Core.residue n) :=
  Primrec.fst.comp (Primrec.snd.comp (YasuharaStep7Computability.core_raw_primrec n))

theorem input_residual_primrec (n : ℕ) : Primrec (@Yasuhara.Step7.Core.residual n) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (YasuharaStep7Computability.core_raw_primrec n)))

theorem input_upper_primrec (n : ℕ) : Primrec (@Yasuhara.Step7.Core.upper n) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (YasuharaStep7Computability.core_raw_primrec n))))

theorem input_lower_primrec (n : ℕ) : Primrec (@Yasuhara.Step7.Core.lower n) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (YasuharaStep7Computability.core_raw_primrec n))))

theorem smallCase_primrec (n : ℕ) : Primrec (@Yasuhara.Step8.smallCase n) := by
  have hl := (atom_primrec n).comp ((YasuharaLiterals.positive_lt_primrec n).comp (input_lower_primrec n) (input_residual_primrec n))
  have hr := (atom_primrec n).comp ((YasuharaLiterals.positive_lt_primrec n).comp
    ((term_add_primrec n).comp (input_residual_primrec n) ((numeral_primrec n).comp (input_residue_primrec n)))
    (input_upper_primrec n))
  exact (conj_primrec n).comp hl hr

/-- Natural-number index version, with the original offset i+1. -/
def windowData (n : ℕ) (c : Yasuhara.Step7.Core n) (i : ℕ) : Yasuhara.Step8.Expr n :=
  .conj (.atom (.lt c.residual (.succ c.lower)))
    (.conj (.atom (.lt (.add c.lower (Term.numeral (i + 1))) c.upper))
      (.atom (.cong c.modulus c.modulus_pos (.add c.lower (Term.numeral (i + 1)))
        (.add c.residual (Term.numeral c.residue)))))

theorem windowData_fin (n : ℕ) (c : Yasuhara.Step7.Core n) (i : Fin c.modulus) :
    windowData n c i.val = Yasuhara.Step8.windowCase c i := rfl

theorem windowData_primrec (n : ℕ) : Primrec₂ (windowData n) := by
  have hl : Primrec (fun p : Yasuhara.Step7.Core n × ℕ => Term.add p.1.lower (Term.numeral (p.2 + 1))) :=
    (term_add_primrec n).comp ((input_lower_primrec n).comp Primrec.fst)
      ((numeral_primrec n).comp (Primrec.succ.comp Primrec.snd))
  have hr : Primrec (fun p : Yasuhara.Step7.Core n × ℕ => Term.add p.1.residual (Term.numeral p.1.residue)) :=
    (term_add_primrec n).comp ((input_residual_primrec n).comp Primrec.fst)
      ((numeral_primrec n).comp ((input_residue_primrec n).comp Primrec.fst))
  have ha : Primrec (fun p : Yasuhara.Step7.Core n × ℕ =>
      Yasuhara.Step8.Expr.atom (Yasuhara.PositiveAtom.lt p.1.residual (Term.succ p.1.lower))) :=
    (atom_primrec n).comp ((YasuharaLiterals.positive_lt_primrec n).comp
    ((input_residual_primrec n).comp Primrec.fst)
    ((term_succ_primrec n).comp ((input_lower_primrec n).comp Primrec.fst)))
  have hb := (atom_primrec n).comp ((YasuharaLiterals.positive_lt_primrec n).comp hl ((input_upper_primrec n).comp Primrec.fst))
  have hc := (atom_primrec n).comp ((YasuharaLiterals.positive_cong_primrec n).comp
    (((input_positive_primrec n).comp Primrec.fst).pair (hl.pair hr)))
  exact (conj_primrec n).comp ha ((conj_primrec n).comp hb hc)

def windowList (n : ℕ) (c : Yasuhara.Step7.Core n) : List (Yasuhara.Step8.Expr n) :=
  (List.range c.modulus).map (windowData n c)

theorem windowList_eq (n : ℕ) (c : Yasuhara.Step7.Core n) :
    windowList n c = (List.finRange c.modulus).map (Yasuhara.Step8.windowCase c) := by
  unfold windowList
  have h := congrArg (fun xs : List ℕ => xs.map (windowData n c)) (YasuharaStep7Computability.finRange_values c.modulus)
  simpa only [List.map_map, Function.comp_def, windowData_fin] using h.symm

theorem windowList_primrec (n : ℕ) : Primrec (windowList n) :=
  Primrec.list_map (Primrec.list_range.comp (input_modulus_primrec n)) (windowData_primrec n)

theorem eliminateCore_primrec (n : ℕ) : Primrec (@Yasuhara.Step8.eliminateCore n) := by
  have h := (disj_primrec n).comp (smallCase_primrec n) ((any_primrec n).comp (windowList_primrec n))
  exact Primrec.of_eq h (fun c => by rw [windowList_eq]; rfl)

theorem processBranch_primrec (n : ℕ) : Primrec (@Yasuhara.Step8.processBranch n) :=
  (conj_primrec n).comp ((ofClause_primrec n).comp (Primrec.fst.comp (YasuharaStep7Computability.branch_fields_primrec n)))
    ((eliminateCore_primrec n).comp (Primrec.snd.comp (YasuharaStep7Computability.branch_fields_primrec n)))

theorem step8_primrec (n : ℕ) : Primrec (@Yasuhara.Step8.step8 n) :=
  (disj_primrec n).comp
    ((any_primrec n).comp (Primrec.list_map (Primrec.fst.comp (YasuharaStep7Computability.output_fields_primrec n))
      ((processBranch_primrec n).comp Primrec.snd)))
    ((ofDNF_primrec n).comp (Primrec.snd.comp (YasuharaStep7Computability.output_fields_primrec n)))

theorem step8_computable (n : ℕ) : Computable (@Yasuhara.Step8.step8 n) := (step8_primrec n).to_comp

theorem firstEight_primrec (n : ℕ) : Primrec (@Yasuhara.Step8.firstEight n) := (step8_primrec n).comp (YasuharaStep7Computability.firstSeven_primrec n)

theorem firstEight_computable (n : ℕ) : Computable (@Yasuhara.Step8.firstEight n) := (firstEight_primrec n).to_comp

theorem firstEight_toQF_primrec (n : ℕ) : Primrec (fun q : QF (n + 1) => (Yasuhara.Step8.firstEight q).toQF) :=
  (toQF_primrec n).comp (firstEight_primrec n)

theorem firstEight_render_primrec (n : ℕ) : Primrec (fun q : QF (n + 1) => Yasuhara.Step8.render (Yasuhara.Step8.firstEight q)) :=
  (toFormula_primrec n).comp (firstEight_primrec n)

theorem firstEight_semantics {n : ℕ} (q : QF (n + 1)) (ρ : Env n) :
    (Yasuhara.Step8.firstEight q).eval ρ ↔ ∃ x, q.eval (push x ρ) := Yasuhara.Step8.firstEight_correct q ρ

def packExpr {n : ℕ} (o : Yasuhara.Step8.Expr n) : ℕ := Encodable.encode o

def unpackExpr (n code : ℕ) : Option (Yasuhara.Step8.Expr n) := Encodable.decode code

theorem unpack_packExpr {n : ℕ} (o : Yasuhara.Step8.Expr n) : unpackExpr n (packExpr o) = some o := Encodable.encodek o

theorem packExpr_injective (n : ℕ) : Function.Injective (@packExpr n) := by
  intro d e h
  have he := congrArg (unpackExpr n) h
  simpa only [unpack_packExpr, Option.some.injEq] using he

theorem packExpr_primrec (n : ℕ) : Primrec (@packExpr n) := Primrec.encode

theorem unpackExpr_primrec (n : ℕ) : Primrec (unpackExpr n) := Primrec.decode

def step8Number (n code : ℕ) : Option ℕ :=
  (YasuharaStep7Computability.unpackOutput n code).map (fun d => packExpr (Yasuhara.Step8.step8 d))

theorem step8Number_primrec (n : ℕ) : Primrec (step8Number n) :=
  Primrec.option_map (YasuharaStep7Computability.unpackOutput_primrec n) ((packExpr_primrec n).comp ((step8_primrec n).comp Primrec.snd))

theorem step8Number_encode {n : ℕ} (d : Yasuhara.Step7.Output n) :
    step8Number n (YasuharaStep7Computability.packOutput d) = some (packExpr (Yasuhara.Step8.step8 d)) := by
  unfold step8Number
  rw [YasuharaStep7Computability.unpack_packOutput]
  rfl

theorem step8Number_decode {n : ℕ} (d : Yasuhara.Step7.Output n) :
    (step8Number n (YasuharaStep7Computability.packOutput d)).bind (unpackExpr n) = some (Yasuhara.Step8.step8 d) := by
  rw [step8Number_encode]
  exact unpack_packExpr _

theorem step8Number_reject (n code : ℕ) (h : YasuharaStep7Computability.unpackOutput n code = none) :
    step8Number n code = none := by simp [step8Number, h]

theorem step8Number_sound (n code out : ℕ) (h : step8Number n code = some out) :
    ∃ d : Yasuhara.Step7.Output n, YasuharaStep7Computability.unpackOutput n code = some d ∧ out = packExpr (Yasuhara.Step8.step8 d) ∧
      unpackExpr n out = some (Yasuhara.Step8.step8 d) := by
  cases hd : YasuharaStep7Computability.unpackOutput n code with
  | none => simp [step8Number, hd] at h
  | some d =>
    have he : packExpr (Yasuhara.Step8.step8 d) = out := by simpa [step8Number, hd] using h
    refine ⟨d, ?_, he.symm, ?_⟩
    · rfl
    · rw [← he, unpack_packExpr]

theorem step8Number_semantics (n code out : ℕ) (h : step8Number n code = some out) (ρ : Env n) :
    ∃ d : Yasuhara.Step7.Output n, ∃ e : Yasuhara.Step8.Expr n, YasuharaStep7Computability.unpackOutput n code = some d ∧ unpackExpr n out = some e ∧
      (e.eval ρ ↔ d.eval ρ) ∧ (Yasuhara.Step8.render e).quantifierCount = 0 := by
  obtain ⟨d, hd, _, ho⟩ := step8Number_sound n code out h
  exact ⟨d, Yasuhara.Step8.step8 d, hd, ho, Yasuhara.Step8.step8_correct d ρ, Yasuhara.Step8.render_quantifiers _⟩

def firstEightNumber (n code : ℕ) : Option ℕ :=
  (Encodable.decode (α := QF (n + 1)) code).map (fun q => packExpr (Yasuhara.Step8.firstEight q))

theorem firstEightNumber_primrec (n : ℕ) : Primrec (firstEightNumber n) :=
  Primrec.option_map Primrec.decode ((packExpr_primrec n).comp ((firstEight_primrec n).comp Primrec.snd))

theorem firstEightNumber_computable (n : ℕ) : Computable (firstEightNumber n) := (firstEightNumber_primrec n).to_comp

theorem firstEightNumber_encode {n : ℕ} (q : QF (n + 1)) :
    firstEightNumber n (Encodable.encode q) = some (packExpr (Yasuhara.Step8.firstEight q)) := by
  exact congrArg (fun r : Option (QF (n + 1)) => r.map (fun p => packExpr (Yasuhara.Step8.firstEight p))) (Encodable.encodek q)

theorem firstEightNumber_decode {n : ℕ} (q : QF (n + 1)) :
    (firstEightNumber n (Encodable.encode q)).bind (unpackExpr n) = some (Yasuhara.Step8.firstEight q) := by
  rw [firstEightNumber_encode]
  exact unpack_packExpr _

theorem firstEightNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n + 1)) code = none) :
    firstEightNumber n code = none := by simp [firstEightNumber, h]

theorem firstEightNumber_pipeline (n code : ℕ) :
    (YasuharaStep7Computability.firstSevenNumber n code).bind (step8Number n) = firstEightNumber n code := by
  unfold YasuharaStep7Computability.firstSevenNumber firstEightNumber
  cases h : Encodable.decode (α := QF (n + 1)) code with
  | none => rfl
  | some q =>
    change step8Number n (YasuharaStep7Computability.packOutput (Yasuhara.Step7.firstSeven q)) = some (packExpr (Yasuhara.Step8.firstEight q))
    exact step8Number_encode _

theorem firstEightNumber_sound (n code out : ℕ) (h : firstEightNumber n code = some out) :
    ∃ q : QF (n + 1), Encodable.decode code = some q ∧ out = packExpr (Yasuhara.Step8.firstEight q) ∧
      unpackExpr n out = some (Yasuhara.Step8.firstEight q) := by
  cases hd : Encodable.decode (α := QF (n + 1)) code with
  | none => simp [firstEightNumber, hd] at h
  | some q =>
    have he : packExpr (Yasuhara.Step8.firstEight q) = out := by simpa [firstEightNumber, hd] using h
    refine ⟨q, ?_, he.symm, ?_⟩
    · rfl
    · rw [← he, unpack_packExpr]

theorem firstEightNumber_semantics (n code out : ℕ) (h : firstEightNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n + 1), ∃ e : Yasuhara.Step8.Expr n, Encodable.decode code = some q ∧ unpackExpr n out = some e ∧
      (e.eval ρ ↔ ∃ x, q.eval (push x ρ)) ∧ (Yasuhara.Step8.render e).quantifierCount = 0 := by
  obtain ⟨q, hq, _, ho⟩ := firstEightNumber_sound n code out h
  exact ⟨q, Yasuhara.Step8.firstEight q, hq, ho, Yasuhara.Step8.firstEight_correct q ρ, Yasuhara.Step8.firstEight_quantifiers q⟩

theorem firstEightNumber_render_semantics (n code out : ℕ) (h : firstEightNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n + 1), ∃ e : Yasuhara.Step8.Expr n, Encodable.decode code = some q ∧ unpackExpr n out = some e ∧
      ((Yasuhara.Step8.render e).eval ρ ↔ ∃ x, q.eval (push x ρ)) := by
  obtain ⟨q, hq, _, ho⟩ := firstEightNumber_sound n code out h
  exact ⟨q, Yasuhara.Step8.firstEight q, hq, ho, Yasuhara.Step8.firstEight_render_correct q ρ⟩

theorem firstEightNumber_check_semantics (n code out : ℕ) (h : firstEightNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n + 1), ∃ e : Yasuhara.Step8.Expr n, Encodable.decode code = some q ∧ unpackExpr n out = some e ∧
      (e.check ρ = true ↔ ∃ x, q.eval (push x ρ)) := by
  obtain ⟨q, hq, _, ho⟩ := firstEightNumber_sound n code out h
  exact ⟨q, Yasuhara.Step8.firstEight q, hq, ho, Yasuhara.Step8.firstEight_check_correct q ρ⟩

theorem packExpr_toQF {n : ℕ} (e : Yasuhara.Step8.Expr n) : packExpr e = Encodable.encode e.toQF := by
  change Encodable.encode e = Encodable.encode e.toQF
  rw [expr_encode_eq, qf_encode_eq, toQF_formula]

theorem windowList_length (n : ℕ) (c : Yasuhara.Step7.Core n) : (windowList n c).length = c.modulus := by
  simp [windowList]

theorem equality_shape_rejected {n : ℕ} (s t : Term n) :
    positiveShape (Formula.atom (Atom.eq s t)) = false := rfl

theorem order_shape_accepted {n : ℕ} (s t : Term n) :
    positiveShape (Formula.atom (Atom.lt s t)) = true := rfl

theorem negation_shape_rejected {n : ℕ} (f : Formula n) : positiveShape (Formula.neg f) = false := rfl

theorem guard_structure {n : ℕ} (b : Yasuhara.Step7.Branch n) :
    Yasuhara.Step8.processBranch b = .conj (Yasuhara.Step8.Expr.ofClause b.guards) (Yasuhara.Step8.eliminateCore b.core) := rfl

theorem duplicate_branch_structure {n : ℕ} (b : Yasuhara.Step7.Branch n) (d : Yasuhara.DNF n) :
    Yasuhara.Step8.step8 (⟨[b, b], d⟩ : Yasuhara.Step7.Output n) =
      .disj (.disj (Yasuhara.Step8.processBranch b) (.disj (Yasuhara.Step8.processBranch b) .bot)) (Yasuhara.Step8.Expr.ofDNF d) := rfl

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
    (step8Number n (YasuharaStep7Computability.packOutput (⟨[], []⟩ : Yasuhara.Step7.Output n))).bind (unpackExpr n) =
      some (.disj .bot .bot) := by
  rw [step8Number_decode]
  rfl

theorem true_scope_zero_regression :
    (firstEightNumber 0 (Encodable.encode (QF.top : QF 1))).bind (unpackExpr 0) =
      some (.disj .bot (.disj .top .bot)) := by
  rw [firstEightNumber_decode]
  rfl

theorem false_scope_zero_regression :
    (firstEightNumber 0 (Encodable.encode (QF.bot : QF 1))).bind (unpackExpr 0) =
      some (.disj .bot .bot) := by
  rw [firstEightNumber_decode]
  rfl

end YuTong.Presburger.ComputabilityFoundation.YasuharaStep8Computability
