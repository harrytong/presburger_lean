module

public import YasuharaUniformStep8
public import YasuharaStep9Computability

/-!
Uniform Step 9 uses the proved exact equality with Step 1 on positive expressions.
Canonical input guards and all existing encodings are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaUniformStep9

/-- Typed specification; the executable validator uses uniform token tests. -/
def restoreExpr (n : ℕ) (tokens : TermTokens) : Option (Yasuhara.Step8.Expr n) :=
  (CoreTranslation.decodeCore n tokens).bind (fun f =>
    if YasuharaStep8Computability.PositiveFormula f then some (YasuharaStep8Computability.fromFormula f) else none)

def exprValid (n : ℕ) (tokens : TermTokens) : Bool :=
  coreCanonicalValid n tokens && YasuharaStep8Computability.scan tokens

theorem exprValid_primrec : Primrec₂ exprValid :=
  boolAnd_primrec.comp coreCanonicalValid_primrec (YasuharaStep8Computability.scan_primrec.comp Primrec.snd)

theorem scan_encode {n : ℕ} (f : Formula n) :
    YasuharaStep8Computability.scan (CoreTranslation.encodeCore f) = YasuharaStep8Computability.positiveShape f := by
  simpa [YasuharaStep8Computability.scan] using YasuharaStep8Computability.scan_formula f []

theorem exprValid_formula {n : ℕ} (f : Formula n) :
    exprValid n (CoreTranslation.encodeCore f) = YasuharaStep8Computability.positiveShape f := by
  simp only [exprValid,coreCanonicalValid_eq_valid,coreValid,CoreTranslation.decodeCore_encode,
    scan_encode,Bool.true_and]

theorem exprValid_encode {n : ℕ} (e : Yasuhara.Step8.Expr n) :
    exprValid n (YasuharaUniformStep8.exprCode e) = true := by
  rw [YasuharaUniformStep8.exprCode,exprValid_formula]
  exact YasuharaStep8Computability.toFormula_valid e

theorem exprValid_restore (n : ℕ) (tokens : TermTokens) :
    exprValid n tokens = (restoreExpr n tokens).isSome := by
  cases hd : CoreTranslation.decodeCore n tokens with
  | none => simp [exprValid,coreCanonicalValid_eq_valid,coreValid,restoreExpr,hd]
  | some f =>
    have he := CoreTranslation.decodeCore_sound n tokens f hd
    have hs : YasuharaStep8Computability.scan tokens = YasuharaStep8Computability.positiveShape f := by
      rw [← he]; exact scan_encode f
    cases hp : YasuharaStep8Computability.positiveShape f <;>
      simp [exprValid,coreCanonicalValid_eq_valid,coreValid,restoreExpr,hd,hs,
        YasuharaStep8Computability.PositiveFormula,hp]

theorem restoreExpr_encode {n : ℕ} (e : Yasuhara.Step8.Expr n) :
    restoreExpr n (YasuharaUniformStep8.exprCode e) = some e := by
  simp [restoreExpr,YasuharaUniformStep8.exprCode,CoreTranslation.decodeCore_encode,
    YasuharaStep8Computability.toFormula_valid,YasuharaStep8Computability.fromFormula_toFormula]

theorem restoreExpr_sound (n : ℕ) (tokens : TermTokens) (e : Yasuhara.Step8.Expr n)
    (h : restoreExpr n tokens = some e) : YasuharaUniformStep8.exprCode e = tokens := by
  cases hd : CoreTranslation.decodeCore n tokens with
  | none => simp [restoreExpr,hd] at h
  | some f =>
    by_cases hf : YasuharaStep8Computability.PositiveFormula f
    · have he : YasuharaStep8Computability.fromFormula f = e := by simpa [restoreExpr,hd,hf] using h
      rw [← he,YasuharaUniformStep8.exprCode,YasuharaStep8Computability.toFormula_fromFormula f hf]
      exact CoreTranslation.decodeCore_sound n tokens f hd
    · simp [restoreExpr,hd,hf] at h

/-- Step 1 is used only after checking the entire positive-expression input. -/
def step9Tokens (n : ℕ) (tokens : TermTokens) : Option ℕ :=
  if exprValid n tokens = true then YasuharaUniformNormalization.normalizeTokens n (tokens,false) else none

theorem step9Tokens_primrec : Primrec₂ step9Tokens :=
  Primrec.ite (Primrec.eq.comp exprValid_primrec (Primrec.const true))
    (YasuharaUniformNormalization.normalizeTokens_primrec.comp Primrec.fst (Primrec.snd.pair (Primrec.const false)))
    (Primrec.const none)

theorem step9Tokens_encode {n : ℕ} (e : Yasuhara.Step8.Expr n) :
    step9Tokens n (YasuharaUniformStep8.exprCode e) =
      some (YasuharaLiterals.packDNF (Yasuhara.Step9.step9 e)) := by
  unfold step9Tokens
  rw [exprValid_encode,ite_eq_left rfl]
  unfold YasuharaUniformStep8.exprCode
  rw [← YasuharaStep8Computability.toQF_formula e,YasuharaUniformNormalization.normalizeTokens_encode,
    ← YasuharaStep9Computability.step9_eq_normalize]

theorem step9Tokens_correct (n : ℕ) (tokens : TermTokens) :
    step9Tokens n tokens = (restoreExpr n tokens).map
      (fun e => YasuharaLiterals.packDNF (Yasuhara.Step9.step9 e)) := by
  cases hd : restoreExpr n tokens with
  | none => simp [step9Tokens,exprValid_restore,hd]
  | some e =>
    have he := restoreExpr_sound n tokens e hd
    simpa only [he,Option.map_some] using step9Tokens_encode e

def step9Number (n code : ℕ) : Option ℕ :=
  (YasuharaUniformNormalization.canonicalTokens code).bind (step9Tokens n)

theorem step9Number_primrec : Primrec₂ step9Number := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (tokens : TermTokens) => step9Tokens p.1 tokens) :=
    step9Tokens_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind (YasuharaUniformNormalization.canonicalTokens_primrec.comp Primrec.snd) hs

theorem step9Number_computable : Computable₂ step9Number := step9Number_primrec.to_comp

theorem step9Number_encode {n : ℕ} (e : Yasuhara.Step8.Expr n) :
    step9Number n (YasuharaStep8Computability.packExpr e) =
      some (YasuharaLiterals.packDNF (Yasuhara.Step9.step9 e)) := by
  change step9Number n (pack (YasuharaUniformStep8.exprCode e)) = _
  unfold step9Number
  rw [YasuharaUniformNormalization.canonicalTokens_pack]
  exact step9Tokens_encode e

theorem step9Number_decode {n : ℕ} (e : Yasuhara.Step8.Expr n) :
    (step9Number n (YasuharaStep8Computability.packExpr e)).bind (YasuharaLiterals.unpackDNF n) =
      some (Yasuhara.Step9.step9 e) := by
  rw [step9Number_encode]
  exact YasuharaLiterals.unpack_packDNF _

theorem step9Number_legacy_on_encode {n : ℕ} (e : Yasuhara.Step8.Expr n) :
    step9Number n (YasuharaStep8Computability.packExpr e) =
      YasuharaStep9Computability.step9Number n (YasuharaStep8Computability.packExpr e) := by
  rw [step9Number_encode,YasuharaStep9Computability.step9Number_encode]

theorem step9Number_sound (n code out : ℕ) (h : step9Number n code = some out) :
    ∃ e : Yasuhara.Step8.Expr n, YasuharaStep8Computability.packExpr e = code ∧
      out = YasuharaLiterals.packDNF (Yasuhara.Step9.step9 e) := by
  cases ht : YasuharaUniformNormalization.canonicalTokens code with
  | none => simp [step9Number,ht] at h
  | some tokens =>
    have hr : step9Tokens n tokens = some out := by simpa [step9Number,ht] using h
    rw [step9Tokens_correct] at hr
    cases hd : restoreExpr n tokens with
    | none => simp [hd] at hr
    | some e =>
      have ho : YasuharaLiterals.packDNF (Yasuhara.Step9.step9 e) = out := by simpa [hd] using hr
      refine ⟨e,?_,ho.symm⟩
      change pack (YasuharaUniformStep8.exprCode e) = code
      rw [restoreExpr_sound n tokens e hd]
      exact YasuharaUniformNormalization.canonicalTokens_sound code tokens ht

theorem step9Number_accepts_iff (n code : ℕ) :
    (∃ out, step9Number n code = some out) ↔
      ∃ e : Yasuhara.Step8.Expr n, YasuharaStep8Computability.packExpr e = code := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨e,he,_⟩ := step9Number_sound n code out h
    exact ⟨e,he⟩
  · rintro ⟨e,rfl⟩
    exact ⟨_,step9Number_encode e⟩

theorem step9Number_reject (n code : ℕ) (h : YasuharaStep8Computability.unpackExpr n code = none) :
    step9Number n code = none := by
  cases hs : step9Number n code with
  | none => rfl
  | some out =>
    obtain ⟨e,he,_⟩ := step9Number_sound n code out hs
    rw [← he,YasuharaStep8Computability.unpack_packExpr] at h
    cases h

theorem step9Number_semantics (n code out : ℕ) (h : step9Number n code = some out) (ρ : Env n) :
    ∃ e : Yasuhara.Step8.Expr n, ∃ d : Yasuhara.DNF n,
      YasuharaStep8Computability.unpackExpr n code = some e ∧ YasuharaLiterals.unpackDNF n out = some d ∧
      (Yasuhara.dnfEval d ρ ↔ e.eval ρ) ∧ (Yasuhara.Step9.render d).quantifierCount = 0 := by
  obtain ⟨e,he,hd⟩ := step9Number_sound n code out h
  refine ⟨e,Yasuhara.Step9.step9 e,?_,?_,Yasuhara.Step9.step9_correct e ρ,Yasuhara.Step9.render_quantifiers _⟩
  · rw [← he]; exact YasuharaStep8Computability.unpack_packExpr _
  · rw [hd]; exact YasuharaLiterals.unpack_packDNF _

/-- One uniform numeric nine-stage pass. -/
def firstNineNumber (n code : ℕ) : Option ℕ :=
  (YasuharaUniformStep8.firstEightNumber n code).bind (step9Number n)

theorem firstNineNumber_primrec : Primrec₂ firstNineNumber := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : ℕ) => step9Number p.1 d) :=
    step9Number_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind YasuharaUniformStep8.firstEightNumber_primrec hs

theorem firstNineNumber_computable : Computable₂ firstNineNumber := firstNineNumber_primrec.to_comp

theorem firstNineNumber_pipeline (n code : ℕ) :
    (YasuharaUniformStep8.firstEightNumber n code).bind (step9Number n) = firstNineNumber n code := rfl

theorem firstNineNumber_encode {n : ℕ} (q : QF (n+1)) :
    firstNineNumber n (Encodable.encode q) =
      some (YasuharaLiterals.packDNF (Yasuhara.Step9.firstNine q)) := by
  unfold firstNineNumber
  rw [YasuharaUniformStep8.firstEightNumber_encode]
  exact step9Number_encode (Yasuhara.Step8.firstEight q)

theorem firstNineNumber_decode {n : ℕ} (q : QF (n+1)) :
    (firstNineNumber n (Encodable.encode q)).bind (YasuharaLiterals.unpackDNF n) =
      some (Yasuhara.Step9.firstNine q) := by
  rw [firstNineNumber_encode]; exact YasuharaLiterals.unpack_packDNF _

theorem firstNineNumber_legacy_on_encode {n : ℕ} (q : QF (n+1)) :
    firstNineNumber n (Encodable.encode q) = YasuharaStep9Computability.firstNineNumber n (Encodable.encode q) := by
  rw [firstNineNumber_encode,YasuharaStep9Computability.firstNineNumber_encode]

theorem firstNineNumber_sound (n code out : ℕ) (h : firstNineNumber n code = some out) :
    ∃ q : QF (n+1), Encodable.encode q = code ∧
      out = YasuharaLiterals.packDNF (Yasuhara.Step9.firstNine q) := by
  cases hs : YasuharaUniformStep8.firstEightNumber n code with
  | none => simp [firstNineNumber,hs] at h
  | some d =>
    obtain ⟨q,hq,_⟩ := YasuharaUniformStep8.firstEightNumber_sound n code d hs
    refine ⟨q,hq,?_⟩
    rw [← hq,firstNineNumber_encode] at h
    exact (Option.some.inj h).symm

theorem firstNineNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n+1)) code = none) :
    firstNineNumber n code = none := by
  unfold firstNineNumber
  rw [YasuharaUniformStep8.firstEightNumber_reject n code h]; rfl

theorem firstNineNumber_semantics (n code out : ℕ) (h : firstNineNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n+1), ∃ d : Yasuhara.DNF n,
      Encodable.decode code = some q ∧ YasuharaLiterals.unpackDNF n out = some d ∧
      (Yasuhara.dnfEval d ρ ↔ ∃ x, q.eval (push x ρ)) ∧ (Yasuhara.Step9.render d).quantifierCount = 0 := by
  obtain ⟨q,hq,ho⟩ := firstNineNumber_sound n code out h
  refine ⟨q,Yasuhara.Step9.firstNine q,?_,?_,Yasuhara.Step9.firstNine_correct q ρ,
    Yasuhara.Step9.firstNine_quantifiers q⟩
  · rw [← hq]; exact Encodable.encodek q
  · rw [ho]; exact YasuharaLiterals.unpack_packDNF _

theorem firstNineNumber_positive (n code out : ℕ) (h : firstNineNumber n code = some out) :
    ∃ d : Yasuhara.DNF n, YasuharaLiterals.unpackDNF n out = some d ∧ Yasuhara.PositiveQF (Yasuhara.dnfQF d) := by
  obtain ⟨q,_,ho⟩ := firstNineNumber_sound n code out h
  refine ⟨Yasuhara.Step9.firstNine q,?_,Yasuhara.Step9.firstNine_positive q⟩
  rw [ho]; exact YasuharaLiterals.unpack_packDNF _

/-- The existing positive-DNF rendering is computed directly on raw fields. -/
theorem dnfTokens_qf_encode {n : ℕ} (d : Yasuhara.DNF n) :
    pack (YasuharaUniformStep8.dnfTokens (YasuharaUniformLiterals.dnfCode d)) =
      Encodable.encode (Yasuhara.dnfQF d) := by
  rw [YasuharaUniformStep8.dnfTokens_exact]
  change Encodable.encode (YasuharaUniformStep8.exprCode (Yasuhara.Step8.Expr.ofDNF d)) = _
  rw [YasuharaUniformStep8.exprCode_qf,YasuharaStep9Computability.dnf_toQF]

theorem dnfTokens_formula_encode {n : ℕ} (d : Yasuhara.DNF n) :
    pack (YasuharaUniformStep8.dnfTokens (YasuharaUniformLiterals.dnfCode d)) =
      Encodable.encode (Yasuhara.Step9.render d) := by
  rw [YasuharaUniformStep8.dnfTokens_exact]
  change Encodable.encode (YasuharaUniformStep8.exprCode (Yasuhara.Step8.Expr.ofDNF d)) = _
  rw [YasuharaUniformStep8.exprCode_formula,YasuharaStep9Computability.dnf_toFormula]

theorem dnfQF_render_encode {n : ℕ} (d : Yasuhara.DNF n) :
    Encodable.encode (Yasuhara.dnfQF d) = Encodable.encode (Yasuhara.Step9.render d) :=
  (dnfTokens_qf_encode d).symm.trans (dnfTokens_formula_encode d)

def renderRun (n : ℕ) (d : YasuharaUniformLiterals.DNFCode) : Option ℕ :=
  (YasuharaUniformStep6.validateIndependent n d).map (fun r => pack (YasuharaUniformStep8.dnfTokens r))

theorem renderRun_primrec : Primrec₂ renderRun :=
  (Primrec.option_map₁ (pack_primrec.comp YasuharaUniformStep8.dnfTokens_primrec)).comp
    YasuharaUniformStep6.validateIndependent_primrec

theorem renderRun_correct (n : ℕ) (d : YasuharaUniformLiterals.DNFCode) :
    renderRun n d = (YasuharaUniformStep6.restoreIndependent n d).map
      (fun e => Encodable.encode (Yasuhara.dnfQF e)) := by
  unfold renderRun
  rw [YasuharaUniformStep6.validateIndependent_restore]
  simp only [Option.map_map,Function.comp_def,dnfTokens_qf_encode]

theorem renderRun_encode {n : ℕ} (d : Yasuhara.DNF n) :
    renderRun n (YasuharaUniformLiterals.dnfCode d) = some (Encodable.encode (Yasuhara.dnfQF d)) := by
  rw [renderRun_correct,YasuharaUniformStep6.restoreIndependent_encode]; rfl

def renderNumber (n code : ℕ) : Option ℕ :=
  (YasuharaUniformStep2.canonicalDNF code).bind (renderRun n)

theorem renderNumber_primrec : Primrec₂ renderNumber := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : YasuharaUniformLiterals.DNFCode) => renderRun p.1 d) :=
    renderRun_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind (YasuharaUniformStep2.canonicalDNF_primrec.comp Primrec.snd) hs

theorem renderNumber_computable : Computable₂ renderNumber := renderNumber_primrec.to_comp

theorem renderNumber_encode {n : ℕ} (d : Yasuhara.DNF n) :
    renderNumber n (YasuharaLiterals.packDNF d) = some (Encodable.encode (Yasuhara.dnfQF d)) := by
  unfold renderNumber
  rw [YasuharaUniformStep2.canonicalDNF_encode]
  exact renderRun_encode d

theorem renderNumber_formula_encode {n : ℕ} (d : Yasuhara.DNF n) :
    renderNumber n (YasuharaLiterals.packDNF d) = some (Encodable.encode (Yasuhara.Step9.render d)) := by
  rw [renderNumber_encode,dnfQF_render_encode]

theorem renderNumber_decode {n : ℕ} (d : Yasuhara.DNF n) :
    (renderNumber n (YasuharaLiterals.packDNF d)).bind (Encodable.decode (α := QF n)) =
      some (Yasuhara.dnfQF d) := by
  rw [renderNumber_encode]; exact Encodable.encodek _

theorem renderNumber_formula_decode {n : ℕ} (d : Yasuhara.DNF n) :
    (renderNumber n (YasuharaLiterals.packDNF d)).bind (Encodable.decode (α := Formula n)) =
      some (Yasuhara.Step9.render d) := by
  rw [renderNumber_formula_encode]; exact Encodable.encodek _

theorem renderNumber_sound (n code out : ℕ) (h : renderNumber n code = some out) :
    ∃ d : Yasuhara.DNF n, YasuharaLiterals.packDNF d = code ∧
      out = Encodable.encode (Yasuhara.dnfQF d) := by
  cases hc : YasuharaUniformStep2.canonicalDNF code with
  | none => simp [renderNumber,hc] at h
  | some raw =>
    have hr : renderRun n raw = some out := by simpa [renderNumber,hc] using h
    rw [renderRun_correct] at hr
    cases hd : YasuharaUniformStep6.restoreIndependent n raw with
    | none => simp [hd] at hr
    | some d =>
      have ho : Encodable.encode (Yasuhara.dnfQF d) = out := by simpa [hd] using hr
      refine ⟨d,?_,ho.symm⟩
      rw [← YasuharaUniformLiterals.dnfCode_encode,YasuharaUniformStep6.restoreIndependent_sound n raw d hd]
      exact YasuharaUniformStep2.canonicalDNF_sound code raw hc

theorem renderNumber_reject (n code : ℕ) (h : YasuharaLiterals.unpackDNF n code = none) :
    renderNumber n code = none := by
  cases hs : renderNumber n code with
  | none => rfl
  | some out =>
    obtain ⟨d,hd,_⟩ := renderNumber_sound n code out hs
    rw [← hd,YasuharaLiterals.unpack_packDNF] at h
    cases h

/-- Full explicit nine-stage pass followed by the original QF rendering. -/
def eliminateNumber (n code : ℕ) : Option ℕ :=
  (firstNineNumber n code).bind (renderNumber n)

theorem eliminateNumber_primrec : Primrec₂ eliminateNumber := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : ℕ) => renderNumber p.1 d) :=
    renderNumber_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind firstNineNumber_primrec hs

theorem eliminateNumber_computable : Computable₂ eliminateNumber := eliminateNumber_primrec.to_comp

theorem eliminateNumber_pipeline (n code : ℕ) :
    (firstNineNumber n code).bind (renderNumber n) = eliminateNumber n code := rfl

theorem eliminateNumber_encode {n : ℕ} (q : QF (n+1)) :
    eliminateNumber n (Encodable.encode q) = some (Encodable.encode (Yasuhara.Step9.eliminateQF q)) := by
  unfold eliminateNumber
  rw [firstNineNumber_encode]
  exact renderNumber_encode (Yasuhara.Step9.firstNine q)

theorem eliminateNumber_formula_encode {n : ℕ} (q : QF (n+1)) :
    eliminateNumber n (Encodable.encode q) = some (Encodable.encode (Yasuhara.Step9.render (Yasuhara.Step9.firstNine q))) := by
  unfold eliminateNumber
  rw [firstNineNumber_encode]
  exact renderNumber_formula_encode (Yasuhara.Step9.firstNine q)

theorem eliminateNumber_decode {n : ℕ} (q : QF (n+1)) :
    (eliminateNumber n (Encodable.encode q)).bind (Encodable.decode (α := QF n)) =
      some (Yasuhara.Step9.eliminateQF q) := by
  rw [eliminateNumber_encode]; exact Encodable.encodek _

theorem eliminateNumber_formula_decode {n : ℕ} (q : QF (n+1)) :
    (eliminateNumber n (Encodable.encode q)).bind (Encodable.decode (α := Formula n)) =
      some (Yasuhara.Step9.render (Yasuhara.Step9.firstNine q)) := by
  rw [eliminateNumber_formula_encode]; exact Encodable.encodek _

theorem eliminateNumber_legacy_on_encode {n : ℕ} (q : QF (n+1)) :
    eliminateNumber n (Encodable.encode q) = YasuharaStep9Computability.eliminateNumber n (Encodable.encode q) := by
  rw [eliminateNumber_encode,YasuharaStep9Computability.eliminateNumber_encode]

theorem nineStepEliminator_encode {n : ℕ} (q : QF (n+1)) :
    eliminateNumber n (Encodable.encode q) =
      some (Encodable.encode (Yasuhara.Step9.nineStepEliminator.eliminate q)) := eliminateNumber_encode q

theorem eliminateNumber_sound (n code out : ℕ) (h : eliminateNumber n code = some out) :
    ∃ q : QF (n+1), Encodable.encode q = code ∧ out = Encodable.encode (Yasuhara.Step9.eliminateQF q) := by
  cases hs : firstNineNumber n code with
  | none => simp [eliminateNumber,hs] at h
  | some d =>
    obtain ⟨q,hq,_⟩ := firstNineNumber_sound n code d hs
    refine ⟨q,hq,?_⟩
    rw [← hq,eliminateNumber_encode] at h
    exact (Option.some.inj h).symm

theorem eliminateNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n+1)) code = none) :
    eliminateNumber n code = none := by
  unfold eliminateNumber
  rw [firstNineNumber_reject n code h]; rfl

theorem eliminateNumber_accepts_iff (n code : ℕ) :
    (∃ out, eliminateNumber n code = some out) ↔ ∃ q : QF (n+1), Encodable.encode q = code := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨q,hq,_⟩ := eliminateNumber_sound n code out h
    exact ⟨q,hq⟩
  · rintro ⟨q,rfl⟩
    exact ⟨_,eliminateNumber_encode q⟩

theorem eliminateNumber_semantics (n code out : ℕ) (h : eliminateNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n+1), ∃ r : QF n, Encodable.decode code = some q ∧ Encodable.decode out = some r ∧
      Yasuhara.PositiveQF r ∧ (r.eval ρ ↔ ∃ x, q.eval (push x ρ)) ∧
      (r.check ρ = true ↔ ∃ x, q.eval (push x ρ)) := by
  obtain ⟨q,hq,ho⟩ := eliminateNumber_sound n code out h
  refine ⟨q,Yasuhara.Step9.eliminateQF q,?_,?_,Yasuhara.Step9.eliminateQF_positive q,
    Yasuhara.Step9.eliminateQF_correct q ρ,Yasuhara.Step9.eliminateQF_check_correct q ρ⟩
  · rw [← hq]; exact Encodable.encodek q
  · rw [ho]; exact Encodable.encodek _

theorem eliminateNumber_formula_semantics (n code out : ℕ) (h : eliminateNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n+1), ∃ f : Formula n, Encodable.decode code = some q ∧ Encodable.decode out = some f ∧
      f.quantifierCount = 0 ∧ (f.eval ρ ↔ ∃ x, q.eval (push x ρ)) := by
  obtain ⟨q,hq,ho⟩ := eliminateNumber_sound n code out h
  refine ⟨q,Yasuhara.Step9.render (Yasuhara.Step9.firstNine q),?_,?_,
    Yasuhara.Step9.render_quantifiers _,Yasuhara.Step9.firstNine_render_correct q ρ⟩
  · rw [← hq]; exact Encodable.encodek q
  · rw [ho]
    change Encodable.decode (Encodable.encode (Yasuhara.dnfQF (Yasuhara.Step9.firstNine q))) = _
    rw [dnfQF_render_encode]; exact Encodable.encodek _

/-- Existing context replacement semantics; context computability is separate. -/
theorem context_semantics {n m : ℕ} (c : Context n m) (q : QF (m+1)) :
    Formula.Equiv (Yasuhara.Step9.replace c q) (c.plug (.ex (Yasuhara.Step9.embedQF q))) :=
  Yasuhara.Step9.replace_correct c q

theorem context_quantifiers {n m : ℕ} (c : Context n m) (q : QF (m+1)) :
    (Yasuhara.Step9.replace c q).quantifierCount + 1 =
      (c.plug (.ex (Yasuhara.Step9.embedQF q))).quantifierCount := Yasuhara.Step9.replace_quantifiers c q

theorem numeric_duplicate {n : ℕ} (a : Yasuhara.PositiveAtom n) :
    (step9Number n (YasuharaStep8Computability.packExpr (Yasuhara.Step8.Expr.disj (.atom a) (.atom a)))).bind (YasuharaLiterals.unpackDNF n) = some [[a], [a]] := by
  rw [step9Number_decode]
  rfl

theorem numeric_cartesian_order {n : ℕ} (a b c d : Yasuhara.PositiveAtom n) :
    (step9Number n (YasuharaStep8Computability.packExpr (Yasuhara.Step8.Expr.conj (.disj (.atom a) (.atom b)) (.disj (.atom c) (.atom d))))).bind (YasuharaLiterals.unpackDNF n) =
      some [[a,c], [a,d], [b,c], [b,d]] := by
  rw [step9Number_decode]
  rfl

theorem numeric_dnf_retraction {n : ℕ} (d : Yasuhara.DNF n) :
    step9Number n (YasuharaStep8Computability.packExpr (Yasuhara.Step8.Expr.ofDNF d)) = some (YasuharaLiterals.packDNF d) := by
  rw [step9Number_encode, Yasuhara.Step9.step9_ofDNF]

theorem numeric_bot (n : ℕ) :
    (step9Number n (YasuharaStep8Computability.packExpr (Yasuhara.Step8.Expr.bot : Yasuhara.Step8.Expr n))).bind (YasuharaLiterals.unpackDNF n) = some [] := by
  rw [step9Number_decode]
  rfl

theorem numeric_top (n : ℕ) :
    (step9Number n (YasuharaStep8Computability.packExpr (Yasuhara.Step8.Expr.top : Yasuhara.Step8.Expr n))).bind (YasuharaLiterals.unpackDNF n) = some [[]] := by
  rw [step9Number_decode]
  rfl

theorem true_scope_zero :
    (firstNineNumber 0 (Encodable.encode (QF.top : QF 1))).bind (YasuharaLiterals.unpackDNF 0) = some [[]] := by
  rw [firstNineNumber_decode]
  rfl

theorem false_scope_zero :
    (firstNineNumber 0 (Encodable.encode (QF.bot : QF 1))).bind (YasuharaLiterals.unpackDNF 0) = some [] := by
  rw [firstNineNumber_decode]
  rfl

theorem step9Tokens_nonpositive {n : ℕ} (f : Formula n)
    (h : YasuharaStep8Computability.positiveShape f = false) :
    step9Tokens n (CoreTranslation.encodeCore f) = none := by
  simp only [step9Tokens,exprValid_formula,h,Bool.false_eq_true,ite_false]

theorem step9Number_nonpositive {n : ℕ} (f : Formula n)
    (h : YasuharaStep8Computability.positiveShape f = false) :
    step9Number n (Encodable.encode f) = none := by
  change step9Number n (pack (CoreTranslation.encodeCore f)) = none
  unfold step9Number
  rw [YasuharaUniformNormalization.canonicalTokens_pack]
  exact step9Tokens_nonpositive f h

theorem equality_rejected {n : ℕ} (s t : Term n) :
    step9Number n (Encodable.encode (Formula.atom (Atom.eq s t))) = none :=
  step9Number_nonpositive _ rfl

theorem negation_rejected {n : ℕ} (f : Formula n) :
    step9Number n (Encodable.encode (Formula.neg f)) = none := step9Number_nonpositive _ rfl

theorem existential_rejected {n : ℕ} (f : Formula (n+1)) :
    step9Number n (Encodable.encode (Formula.ex f)) = none := step9Number_nonpositive _ rfl

theorem universal_rejected {n : ℕ} (f : Formula (n+1)) :
    step9Number n (Encodable.encode (Formula.all f)) = none := step9Number_nonpositive _ rfl

theorem malformed_tokens_rejected (n : ℕ) (tokens : TermTokens)
    (h : CoreTranslation.decodeCore n tokens = none) : step9Tokens n tokens = none := by
  simp [step9Tokens,exprValid,coreCanonicalValid_eq_valid,coreValid,h]

theorem malformed_scope_zero_rejected :
    step9Tokens 0 [Encoding.Token.indexStep,Encoding.Token.eq,Encoding.Token.var,
      Encoding.Token.indexEnd,Encoding.Token.zero] = none := by
  apply malformed_tokens_rejected
  rfl

theorem noncanonical_tokens_rejected (n code : ℕ)
    (h : YasuharaUniformNormalization.canonicalTokens code = none) : step9Number n code = none := by
  simp [step9Number,h]

theorem render_retraction {n : ℕ} (d : Yasuhara.DNF n) :
    (renderNumber n (YasuharaLiterals.packDNF d)).bind (step9Number n) = some (YasuharaLiterals.packDNF d) := by
  rw [renderNumber_formula_encode]
  change step9Number n (Encodable.encode (Yasuhara.Step9.render d)) = _
  rw [← YasuharaStep9Computability.dnf_toFormula]
  change step9Number n (YasuharaStep8Computability.packExpr (Yasuhara.Step8.Expr.ofDNF d)) = _
  exact numeric_dnf_retraction d

end YuTong.Presburger.ComputabilityFoundation.YasuharaUniformStep9
