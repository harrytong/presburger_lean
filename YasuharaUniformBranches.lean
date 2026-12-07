module

public import YasuharaUniformStep9
public import YasuharaIterationBranches

/-!
Scope-uniform local branches of the existing iteration driver. Raw token sums
retain the old numeric representation and exact done/reduced distinction.
Recursive traversal and iteration are separate checkpoints.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaUniformBranches

abbrev ResultCode := TermTokens ⊕ TermTokens
abbrev BinaryCode := TermTokens × TermTokens × ResultCode × ResultCode

def qfCode {n : ℕ} (q : QF n) : TermTokens := CoreTranslation.encodeCore (qfToCore q)

def resultCode {n : ℕ} : YasuharaIterationBranches.ScanResult n → ResultCode
  | .inl q => .inl (qfCode q)
  | .inr f => .inr (CoreTranslation.encodeCore f)

def binaryCode {n : ℕ} (p : YasuharaIterationBranches.BinaryInput n) : BinaryCode :=
  (CoreTranslation.encodeCore p.1,CoreTranslation.encodeCore p.2.1,resultCode p.2.2.1,resultCode p.2.2.2)

theorem resultCode_encode {n : ℕ} (r : YasuharaIterationBranches.ScanResult n) :
    Encodable.encode (resultCode r) = Encodable.encode r := by cases r <;> rfl

theorem binaryCode_encode {n : ℕ} (p : YasuharaIterationBranches.BinaryInput n) :
    Encodable.encode (binaryCode p) = Encodable.encode p := by
  rcases p with ⟨p,q,a,b⟩
  cases a <;> cases b <;> rfl

/-- Full-stream formula validation; restoration is only a typed specification. -/
def validateFormula (n : ℕ) (tokens : TermTokens) : Option TermTokens :=
  if coreCanonicalValid n tokens = true then some tokens else none

def validateQF (n : ℕ) (tokens : TermTokens) : Option TermTokens :=
  if YasuharaUniformNormalization.scopeQFValid n tokens = true then some tokens else none

theorem validateFormula_primrec : Primrec₂ validateFormula :=
  Primrec.ite (Primrec.eq.comp coreCanonicalValid_primrec (Primrec.const true))
    (Primrec.option_some.comp Primrec.snd) (Primrec.const none)

theorem validateQF_primrec : Primrec₂ validateQF :=
  Primrec.ite (Primrec.eq.comp YasuharaUniformNormalization.scopeQFValid_primrec (Primrec.const true))
    (Primrec.option_some.comp Primrec.snd) (Primrec.const none)

theorem validateFormula_restore (n : ℕ) (tokens : TermTokens) :
    validateFormula n tokens = (CoreTranslation.decodeCore n tokens).map CoreTranslation.encodeCore := by
  cases hd : CoreTranslation.decodeCore n tokens with
  | none => simp [validateFormula,coreCanonicalValid_eq_valid,coreValid,hd]
  | some f =>
    have he := CoreTranslation.decodeCore_sound n tokens f hd
    simp [validateFormula,coreCanonicalValid_eq_valid,coreValid,hd,he]

theorem validateQF_restore (n : ℕ) (tokens : TermTokens) :
    validateQF n tokens = (YasuharaUniformNormalization.scopeQFDecode n tokens).map qfCode := by
  cases hd : YasuharaUniformNormalization.scopeQFDecode n tokens with
  | none => simp [validateQF,YasuharaUniformNormalization.scopeQFValid_isSome,hd]
  | some q =>
    have he := YasuharaUniformNormalization.scopeQFDecode_sound n tokens q hd
    simp [validateQF,YasuharaUniformNormalization.scopeQFValid_isSome,hd,qfCode,he]

def validateResult (n : ℕ) : ResultCode → Option ResultCode :=
  Sum.elim (fun ts => (validateQF n ts).map Sum.inl) (fun ts => (validateFormula n ts).map Sum.inr)

def restoreResult (n : ℕ) : ResultCode → Option (YasuharaIterationBranches.ScanResult n) :=
  Sum.elim (fun ts => (YasuharaUniformNormalization.scopeQFDecode n ts).map Sum.inl)
    (fun ts => (CoreTranslation.decodeCore n ts).map Sum.inr)

theorem validateResult_primrec : Primrec₂ validateResult :=
  YasuharaStep3Computability.sumDispatch_primrec _ _
    ((Primrec.option_map₁ sumLeft_primrec).comp validateQF_primrec)
    ((Primrec.option_map₁ sumRight_primrec).comp validateFormula_primrec)

theorem validateResult_restore (n : ℕ) (r : ResultCode) :
    validateResult n r = (restoreResult n r).map resultCode := by
  cases r <;> simp only [validateResult,restoreResult,Sum.elim,
    validateQF_restore,validateFormula_restore,Option.map_map,Function.comp_def,resultCode,qfCode]

theorem restoreResult_encode {n : ℕ} (r : YasuharaIterationBranches.ScanResult n) :
    restoreResult n (resultCode r) = some r := by
  cases r <;> simp [restoreResult,resultCode,qfCode,YasuharaUniformNormalization.scopeQFDecode_encode,
    CoreTranslation.decodeCore_encode]

theorem validateResult_encode {n : ℕ} (r : YasuharaIterationBranches.ScanResult n) :
    validateResult n (resultCode r) = some (resultCode r) := by
  rw [validateResult_restore,restoreResult_encode]; rfl

theorem restoreResult_sound (n : ℕ) (raw : ResultCode) (r : YasuharaIterationBranches.ScanResult n)
    (h : restoreResult n raw = some r) : resultCode r = raw := by
  cases raw with
  | inl tokens =>
    cases hd : YasuharaUniformNormalization.scopeQFDecode n tokens with
    | none => simp [restoreResult,hd] at h
    | some q =>
      have he : (Sum.inl q : YasuharaIterationBranches.ScanResult n) = r := by simpa [restoreResult,hd] using h
      rw [← he]
      exact congrArg Sum.inl (YasuharaUniformNormalization.scopeQFDecode_sound n tokens q hd)
  | inr tokens =>
    cases hd : CoreTranslation.decodeCore n tokens with
    | none => simp [restoreResult,hd] at h
    | some f =>
      have he : (Sum.inr f : YasuharaIterationBranches.ScanResult n) = r := by simpa [restoreResult,hd] using h
      rw [← he]
      exact congrArg Sum.inr (CoreTranslation.decodeCore_sound n tokens f hd)

/-- Total token constructors; validation is performed by the public wrappers. -/
def prefixTokens (tag : Encoding.Token) (tokens : TermTokens) : TermTokens := tag :: tokens

def binaryTokens (tag : Encoding.Token) (p q : TermTokens) : TermTokens := tag :: (p ++ q)

theorem prefixTokens_primrec (tag : Encoding.Token) : Primrec (prefixTokens tag) :=
  Primrec.list_cons.comp (Primrec.const tag) Primrec.id

theorem binaryTokens_primrec (tag : Encoding.Token) : Primrec₂ (binaryTokens tag) :=
  Primrec.list_cons.comp (Primrec.const tag) Primrec.list_append

def formulaTokens (op : Yasuhara.Iteration.Binary) : TermTokens → TermTokens → TermTokens :=
  match op with
  | .conj => binaryTokens .conj
  | .disj => binaryTokens .disj
  | .imp => binaryTokens .imp
  | .iff => binaryTokens .iff

def qfTokens (op : Yasuhara.Iteration.Binary) (p q : TermTokens) : TermTokens :=
  match op with
  | .conj => binaryTokens .conj p q
  | .disj => binaryTokens .disj p q
  | .imp => binaryTokens .disj (prefixTokens .neg p) q
  | .iff => binaryTokens .disj (binaryTokens .conj p q)
      (binaryTokens .conj (prefixTokens .neg p) (prefixTokens .neg q))

theorem formulaTokens_primrec (op : Yasuhara.Iteration.Binary) : Primrec₂ (formulaTokens op) := by
  cases op <;> exact binaryTokens_primrec _

theorem qfTokens_primrec (op : Yasuhara.Iteration.Binary) : Primrec₂ (qfTokens op) := by
  cases op with
  | conj => exact binaryTokens_primrec _
  | disj => exact binaryTokens_primrec _
  | imp => exact (binaryTokens_primrec .disj).comp ((prefixTokens_primrec .neg).comp Primrec.fst) Primrec.snd
  | iff =>
    exact (binaryTokens_primrec .disj).comp (binaryTokens_primrec .conj)
      ((binaryTokens_primrec .conj).comp ((prefixTokens_primrec .neg).comp Primrec.fst)
        ((prefixTokens_primrec .neg).comp Primrec.snd))

theorem formulaTokens_exact {n : ℕ} (op : Yasuhara.Iteration.Binary) (p q : Formula n) :
    formulaTokens op (CoreTranslation.encodeCore p) (CoreTranslation.encodeCore q) =
      CoreTranslation.encodeCore (op.formula p q) := by cases op <;> rfl

theorem qfTokens_exact {n : ℕ} (op : Yasuhara.Iteration.Binary) (p q : QF n) :
    qfTokens op (qfCode p) (qfCode q) = qfCode (op.qf p q) := by cases op <;> rfl

def eliminateTokens (n : ℕ) (tokens : TermTokens) : Option TermTokens :=
  (YasuharaUniformStep9.eliminateNumber n (pack tokens)).bind YasuharaUniformNormalization.canonicalTokens

theorem eliminateTokens_primrec : Primrec₂ eliminateTokens :=
  Primrec.option_bind (YasuharaUniformStep9.eliminateNumber_primrec.comp Primrec.fst (pack_primrec.comp Primrec.snd))
    (YasuharaUniformNormalization.canonicalTokens_primrec.comp Primrec.snd)

theorem eliminateTokens_encode {n : ℕ} (q : QF (n+1)) :
    eliminateTokens n (qfCode q) = some (qfCode (Yasuhara.Step9.eliminateQF q)) := by
  change (YasuharaUniformStep9.eliminateNumber n (Encodable.encode q)).bind
    YasuharaUniformNormalization.canonicalTokens = _
  rw [YasuharaUniformStep9.eliminateNumber_encode,qf_encode_eq]
  exact YasuharaUniformNormalization.canonicalTokens_pack (qfCode (Yasuhara.Step9.eliminateQF q))

def negData : ResultCode → ResultCode :=
  Sum.elim (fun ts => .inl (prefixTokens .neg ts)) (fun ts => .inr (prefixTokens .neg ts))

def exData (n : ℕ) : ResultCode → Option ResultCode :=
  Sum.elim (fun ts => (eliminateTokens n ts).map Sum.inr) (fun ts => some (.inr (prefixTokens .ex ts)))

def allData (n : ℕ) : ResultCode → Option ResultCode :=
  Sum.elim (fun ts => (eliminateTokens n (prefixTokens .neg ts)).map (fun u => .inr (prefixTokens .neg u)))
    (fun ts => some (.inr (prefixTokens .all ts)))

theorem negData_primrec : Primrec negData :=
  YasuharaIterationBranches.sumElim_primrec _ _
    (sumLeft_primrec.comp (prefixTokens_primrec .neg)) (sumRight_primrec.comp (prefixTokens_primrec .neg))

theorem exData_primrec : Primrec₂ exData :=
  YasuharaStep3Computability.sumDispatch_primrec _ _
    ((Primrec.option_map₁ sumRight_primrec).comp eliminateTokens_primrec)
    (Primrec.option_some.comp (sumRight_primrec.comp ((prefixTokens_primrec .ex).comp Primrec.snd)))

theorem allData_primrec : Primrec₂ allData :=
  YasuharaStep3Computability.sumDispatch_primrec _ _
    ((Primrec.option_map₁ (sumRight_primrec.comp (prefixTokens_primrec .neg))).comp
      (eliminateTokens_primrec.comp Primrec.fst ((prefixTokens_primrec .neg).comp Primrec.snd)))
    (Primrec.option_some.comp (sumRight_primrec.comp ((prefixTokens_primrec .all).comp Primrec.snd)))

theorem negData_exact {n : ℕ} (r : YasuharaIterationBranches.ScanResult n) :
    negData (resultCode r) = resultCode (YasuharaIterationBranches.underNegData n r) := by cases r <;> rfl

theorem exData_exact {n : ℕ} (r : YasuharaIterationBranches.ScanResult (n+1)) :
    exData n (resultCode r) = some (resultCode (YasuharaIterationBranches.underExData n r)) := by
  cases r with
  | inl q =>
    change (eliminateTokens n (qfCode q)).map Sum.inr =
      some (.inr (CoreTranslation.encodeCore (Yasuhara.Step9.embedQF (Yasuhara.Step9.eliminateQF q))))
    rw [eliminateTokens_encode,YasuharaIterationBranches.embedQF_eq]; rfl
  | inr f => rfl

theorem allData_exact {n : ℕ} (r : YasuharaIterationBranches.ScanResult (n+1)) :
    allData n (resultCode r) = some (resultCode (YasuharaIterationBranches.underAllData n r)) := by
  cases r with
  | inl q =>
    change (eliminateTokens n (qfCode (.neg q))).map (fun ts => Sum.inr (prefixTokens .neg ts)) =
      some (.inr (CoreTranslation.encodeCore (Yasuhara.Step9.embedQF (.neg (Yasuhara.Step9.eliminateQF (.neg q))))))
    rw [eliminateTokens_encode,YasuharaIterationBranches.embedQF_eq]; rfl
  | inr f => rfl

def rightData (op : Yasuhara.Iteration.Binary) (p a : TermTokens) : ResultCode → ResultCode :=
  Sum.elim (fun b => .inl (qfTokens op a b)) (fun g => .inr (formulaTokens op p g))

def combineData (op : Yasuhara.Iteration.Binary) (p : BinaryCode) : ResultCode :=
  Sum.elim (fun a => rightData op p.1 a p.2.2.2)
    (fun g => .inr (formulaTokens op g p.2.1)) p.2.2.1

theorem rightData_primrec (op : Yasuhara.Iteration.Binary) :
    Primrec₂ (fun p : TermTokens × TermTokens => rightData op p.1 p.2) := by
  have hl : Primrec₂ (fun (p : TermTokens × TermTokens) (b : TermTokens) =>
      (Sum.inl (qfTokens op p.2 b) : ResultCode)) :=
    sumLeft_primrec.comp ((qfTokens_primrec op).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hr : Primrec₂ (fun (p : TermTokens × TermTokens) (g : TermTokens) =>
      (Sum.inr (formulaTokens op p.1 g) : ResultCode)) :=
    sumRight_primrec.comp ((formulaTokens_primrec op).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact YasuharaStep3Computability.sumDispatch_primrec _ _ hl hr

theorem combineData_primrec (op : Yasuhara.Iteration.Binary) : Primrec (combineData op) := by
  have hl : Primrec₂ (fun (p : BinaryCode) (a : TermTokens) => rightData op p.1 a p.2.2.2) :=
    (rightData_primrec op).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hr : Primrec₂ (fun (p : BinaryCode) (g : TermTokens) => (Sum.inr (formulaTokens op g p.2.1) : ResultCode)) :=
    sumRight_primrec.comp ((formulaTokens_primrec op).comp Primrec.snd
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
  have h := sumCase_primrec (fun p : BinaryCode => p.2.2.1) _ _
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hl hr
  exact Primrec.of_eq h (fun p => by rcases p with ⟨p,q,left,right⟩; cases left <;> rfl)

theorem combineData_exact {n : ℕ} (op : Yasuhara.Iteration.Binary) (p : YasuharaIterationBranches.BinaryInput n) :
    combineData op (binaryCode p) = resultCode (YasuharaIterationBranches.combineData n op p) := by
  rcases p with ⟨p,q,a,b⟩
  cases a <;> cases b <;> cases op <;> rfl

/-- Binary wrapper validation checks all supplied data, even unused siblings. -/
def validateBinary (n : ℕ) (p : BinaryCode) : Option BinaryCode :=
  YasuharaUniformStep4.both (validateFormula n p.1)
    (YasuharaUniformStep4.both (validateFormula n p.2.1)
      (YasuharaUniformStep4.both (validateResult n p.2.2.1) (validateResult n p.2.2.2)))

def restoreBinary (n : ℕ) (p : BinaryCode) : Option (YasuharaIterationBranches.BinaryInput n) :=
  YasuharaUniformStep4.both (CoreTranslation.decodeCore n p.1)
    (YasuharaUniformStep4.both (CoreTranslation.decodeCore n p.2.1)
      (YasuharaUniformStep4.both (restoreResult n p.2.2.1) (restoreResult n p.2.2.2)))

theorem validateBinary_primrec : Primrec₂ validateBinary := by
  have hp : Primrec (fun p : ℕ × BinaryCode => validateFormula p.1 p.2.1) := validateFormula_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hq : Primrec (fun p : ℕ × BinaryCode => validateFormula p.1 p.2.2.1) := validateFormula_primrec.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have ha : Primrec (fun p : ℕ × BinaryCode => validateResult p.1 p.2.2.2.1) := validateResult_primrec.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hb : Primrec (fun p : ℕ × BinaryCode => validateResult p.1 p.2.2.2.2) := validateResult_primrec.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact YasuharaUniformStep4.both_primrec.comp hp
    (YasuharaUniformStep4.both_primrec.comp hq (YasuharaUniformStep4.both_primrec.comp ha hb))

theorem validateBinary_restore (n : ℕ) (p : BinaryCode) :
    validateBinary n p = (restoreBinary n p).map binaryCode := by
  unfold validateBinary restoreBinary
  rw [validateFormula_restore,validateFormula_restore,validateResult_restore,validateResult_restore]
  cases CoreTranslation.decodeCore n p.1 <;> cases CoreTranslation.decodeCore n p.2.1 <;>
    cases restoreResult n p.2.2.1 <;> cases restoreResult n p.2.2.2 <;> rfl

theorem restoreBinary_encode {n : ℕ} (p : YasuharaIterationBranches.BinaryInput n) :
    restoreBinary n (binaryCode p) = some p := by
  rcases p with ⟨p,q,a,b⟩
  simp [restoreBinary,binaryCode,CoreTranslation.decodeCore_encode,restoreResult_encode,YasuharaUniformStep4.both]

theorem restoreBinary_sound (n : ℕ) (raw : BinaryCode) (p : YasuharaIterationBranches.BinaryInput n)
    (h : restoreBinary n raw = some p) : binaryCode p = raw := by
  cases hp : CoreTranslation.decodeCore n raw.1 with
  | none => simp [restoreBinary,YasuharaUniformStep4.both,hp] at h
  | some f =>
    cases hq : CoreTranslation.decodeCore n raw.2.1 with
    | none => simp [restoreBinary,YasuharaUniformStep4.both,hp,hq] at h
    | some g =>
      cases ha : restoreResult n raw.2.2.1 with
      | none => simp [restoreBinary,YasuharaUniformStep4.both,hp,hq,ha] at h
      | some a =>
        cases hb : restoreResult n raw.2.2.2 with
        | none => simp [restoreBinary,YasuharaUniformStep4.both,hp,hq,ha,hb] at h
        | some b =>
          have he : (f,g,a,b) = p := by simpa [restoreBinary,YasuharaUniformStep4.both,hp,hq,ha,hb] using h
          rw [← he]
          simp only [binaryCode,CoreTranslation.decodeCore_sound n raw.1 f hp,
            CoreTranslation.decodeCore_sound n raw.2.1 g hq,restoreResult_sound n raw.2.2.1 a ha,
            restoreResult_sound n raw.2.2.2 b hb]

/-- Canonical raw packing; no uniformly dependent typed decoder is assumed. -/
def canonical {α : Type} [Encodable α] (code : ℕ) : Option α :=
  (Encodable.decode code).bind (fun a => if Encodable.encode a = code then some a else none)

theorem canonical_primrec {α : Type} [Primcodable α] : Primrec (@canonical α _) := by
  have hs : Primrec₂ (fun (code : ℕ) (a : α) => if Encodable.encode a = code then some a else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.option_bind Primrec.decode hs

theorem canonical_encode {α : Type} [Encodable α] (a : α) : canonical (Encodable.encode a) = some a := by
  simp [canonical,Encodable.encodek]

theorem canonical_sound {α : Type} [Encodable α] (code : ℕ) (a : α)
    (h : canonical code = some a) : Encodable.encode a = code := by
  cases hd : Encodable.decode (α := α) code with
  | none => simp [canonical,hd] at h
  | some b =>
    by_cases he : Encodable.encode b = code
    · have hx : b = a := by simpa [canonical,hd,he] using h
      simpa only [hx] using he
    · simp [canonical,hd,he] at h

def numberRun {α β : Type} [Encodable α] [Encodable β]
    (f : ℕ → α → Option β) (n code : ℕ) : Option ℕ :=
  (canonical code).bind (fun a => (f n a).map Encodable.encode)

theorem numberRun_primrec {α β : Type} [Primcodable α] [Primcodable β]
    (f : ℕ → α → Option β) (hf : Primrec₂ f) : Primrec₂ (numberRun f) := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (a : α) => (f p.1 a).map Encodable.encode) :=
    (Primrec.option_map₁ Primrec.encode).comp (hf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_bind (canonical_primrec.comp Primrec.snd) hs

theorem numberRun_encode {α β : Type} [Encodable α] [Encodable β]
    (f : ℕ → α → Option β) (n : ℕ) (a : α) :
    numberRun f n (Encodable.encode a) = (f n a).map Encodable.encode := by
  unfold numberRun
  rw [canonical_encode]; rfl

theorem numberRun_sound {α β : Type} [Encodable α] [Encodable β]
    (f : ℕ → α → Option β) (n code out : ℕ) (h : numberRun f n code = some out) :
    ∃ a : α, Encodable.encode a = code ∧ (f n a).map Encodable.encode = some out := by
  cases hc : canonical (α := α) code with
  | none => simp [numberRun,hc] at h
  | some a => exact ⟨a,canonical_sound code a hc,by simpa [numberRun,hc] using h⟩

def unaryRun (offset : ℕ) (f : ℕ → ResultCode → Option ResultCode) (n : ℕ) (r : ResultCode) : Option ResultCode :=
  (validateResult (n+offset) r).bind (f n)

theorem unaryRun_primrec (offset : ℕ) (f : ℕ → ResultCode → Option ResultCode) (hf : Primrec₂ f) :
    Primrec₂ (unaryRun offset f) := by
  have hs : Primrec₂ (fun (p : ℕ × ResultCode) (r : ResultCode) => f p.1 r) :=
    hf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind
    (validateResult_primrec.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const offset)) Primrec.snd) hs

theorem unaryRun_encode (offset : ℕ) (f : ℕ → ResultCode → Option ResultCode) (n : ℕ)
    (r : YasuharaIterationBranches.ScanResult (n+offset)) :
    unaryRun offset f n (resultCode r) = f n (resultCode r) := by
  unfold unaryRun
  rw [validateResult_encode]; rfl

theorem unaryNumber_sound (offset : ℕ) (f : ℕ → ResultCode → Option ResultCode) (n code out : ℕ)
    (h : numberRun (unaryRun offset f) n code = some out) :
    ∃ r : YasuharaIterationBranches.ScanResult (n+offset), Encodable.encode r = code ∧
      (f n (resultCode r)).map Encodable.encode = some out := by
  obtain ⟨raw,hraw,hr⟩ := numberRun_sound _ n code out h
  unfold unaryRun at hr
  rw [validateResult_restore] at hr
  cases hd : restoreResult (n+offset) raw with
  | none => simp [hd] at hr
  | some r =>
    refine ⟨r,?_,?_⟩
    · rw [← resultCode_encode,restoreResult_sound (n+offset) raw r hd]; exact hraw
    · simpa only [hd,Option.map_some,Option.bind_some] using hr

def negNumber (n code : ℕ) : Option ℕ :=
  numberRun (unaryRun 0 (fun _ r => some (negData r))) n code

def exNumber (n code : ℕ) : Option ℕ := numberRun (unaryRun 1 exData) n code

def allNumber (n code : ℕ) : Option ℕ := numberRun (unaryRun 1 allData) n code

theorem negNumber_primrec : Primrec₂ negNumber :=
  numberRun_primrec _ (unaryRun_primrec 0 _ (Primrec.option_some.comp (negData_primrec.comp Primrec.snd)))

theorem exNumber_primrec : Primrec₂ exNumber := numberRun_primrec _ (unaryRun_primrec 1 _ exData_primrec)

theorem allNumber_primrec : Primrec₂ allNumber := numberRun_primrec _ (unaryRun_primrec 1 _ allData_primrec)

theorem negNumber_computable : Computable₂ negNumber := negNumber_primrec.to_comp

theorem negNumber_encode {n : ℕ} (r : YasuharaIterationBranches.ScanResult n) :
    negNumber n (Encodable.encode r) = some (Encodable.encode (YasuharaIterationBranches.underNegData n r)) := by
  unfold negNumber
  rw [← resultCode_encode,numberRun_encode,unaryRun_encode]
  change some (Encodable.encode (negData (resultCode r))) =
    some (Encodable.encode (YasuharaIterationBranches.underNegData n r))
  rw [negData_exact,resultCode_encode]

theorem negNumber_decode {n : ℕ} (r : YasuharaIterationBranches.ScanResult n) :
    (negNumber n (Encodable.encode r)).bind (Encodable.decode (α := YasuharaIterationBranches.ScanResult n)) =
      some (YasuharaIterationBranches.underNegData n r) := by
  rw [negNumber_encode]; exact Encodable.encodek _

theorem negNumber_sound (n code out : ℕ) (h : negNumber n code = some out) :
    ∃ r : YasuharaIterationBranches.ScanResult n, Encodable.encode r = code ∧
      out = Encodable.encode (YasuharaIterationBranches.underNegData n r) := by
  obtain ⟨r,hr,_⟩ := unaryNumber_sound 0 (fun _ r => some (negData r)) n code out h
  refine ⟨r,hr,?_⟩
  rw [← hr,negNumber_encode] at h
  exact (Option.some.inj h).symm

theorem negNumber_reject (n code : ℕ)
    (h : Encodable.decode (α := YasuharaIterationBranches.ScanResult n) code = none) :
    negNumber n code = none := by
  cases hs : negNumber n code with
  | none => rfl
  | some out =>
    obtain ⟨r,hr,_⟩ := negNumber_sound n code out hs
    rw [← hr,Encodable.encodek] at h
    cases h

theorem negNumber_legacy_on_encode {n : ℕ} (r : YasuharaIterationBranches.ScanResult n) :
    negNumber n (Encodable.encode r) = YasuharaIterationBranches.negNumber n (Encodable.encode r) := by
  rw [negNumber_encode]
  exact (YasuharaIterationBranches.liftNumber_encode _ r).symm

theorem negNumber_progress {n : ℕ} (p : Formula n) (r : Yasuhara.Iteration.Progress p) :
    (negNumber n (Encodable.encode (YasuharaIterationBranches.erase r))).bind
      (Encodable.decode (α := YasuharaIterationBranches.ScanResult n)) =
      some (YasuharaIterationBranches.erase (Yasuhara.Iteration.underNeg p r)) := by
  rw [negNumber_decode,YasuharaIterationBranches.underNeg_erase]

theorem negNumber_valid {n : ℕ} (p : Formula n) (r : YasuharaIterationBranches.ScanResult n)
    (hv : YasuharaIterationBranches.Valid p r) :
    ∃ s : YasuharaIterationBranches.ScanResult n,
      negNumber n (Encodable.encode r) = some (Encodable.encode s) ∧
      YasuharaIterationBranches.Valid (.neg p) s :=
  ⟨YasuharaIterationBranches.underNegData n r,negNumber_encode r,YasuharaIterationBranches.underNeg_valid p r hv⟩

theorem exNumber_computable : Computable₂ exNumber := exNumber_primrec.to_comp

theorem exNumber_encode {n : ℕ} (r : YasuharaIterationBranches.ScanResult (n+1)) :
    exNumber n (Encodable.encode r) = some (Encodable.encode (YasuharaIterationBranches.underExData n r)) := by
  unfold exNumber
  rw [← resultCode_encode,numberRun_encode,unaryRun_encode]
  rw [exData_exact]
  change some (Encodable.encode (resultCode (YasuharaIterationBranches.underExData n r))) =
    some (Encodable.encode (YasuharaIterationBranches.underExData n r))
  exact congrArg some (resultCode_encode _)

theorem exNumber_decode {n : ℕ} (r : YasuharaIterationBranches.ScanResult (n+1)) :
    (exNumber n (Encodable.encode r)).bind (Encodable.decode (α := YasuharaIterationBranches.ScanResult n)) =
      some (YasuharaIterationBranches.underExData n r) := by
  rw [exNumber_encode]; exact Encodable.encodek _

theorem exNumber_sound (n code out : ℕ) (h : exNumber n code = some out) :
    ∃ r : YasuharaIterationBranches.ScanResult (n+1), Encodable.encode r = code ∧
      out = Encodable.encode (YasuharaIterationBranches.underExData n r) := by
  obtain ⟨r,hr,_⟩ := unaryNumber_sound 1 exData n code out h
  refine ⟨r,hr,?_⟩
  rw [← hr,exNumber_encode] at h
  exact (Option.some.inj h).symm

theorem exNumber_reject (n code : ℕ)
    (h : Encodable.decode (α := YasuharaIterationBranches.ScanResult (n+1)) code = none) :
    exNumber n code = none := by
  cases hs : exNumber n code with
  | none => rfl
  | some out =>
    obtain ⟨r,hr,_⟩ := exNumber_sound n code out hs
    rw [← hr,Encodable.encodek] at h
    cases h

theorem exNumber_legacy_on_encode {n : ℕ} (r : YasuharaIterationBranches.ScanResult (n+1)) :
    exNumber n (Encodable.encode r) = YasuharaIterationBranches.exNumber n (Encodable.encode r) := by
  rw [exNumber_encode]
  exact (YasuharaIterationBranches.liftNumber_encode _ r).symm

theorem exNumber_progress {n : ℕ} (p : Formula (n+1)) (r : Yasuhara.Iteration.Progress p) :
    (exNumber n (Encodable.encode (YasuharaIterationBranches.erase r))).bind
      (Encodable.decode (α := YasuharaIterationBranches.ScanResult n)) =
      some (YasuharaIterationBranches.erase (Yasuhara.Iteration.underEx p r)) := by
  rw [exNumber_decode,YasuharaIterationBranches.underEx_erase]

theorem exNumber_valid {n : ℕ} (p : Formula (n+1)) (r : YasuharaIterationBranches.ScanResult (n+1))
    (hv : YasuharaIterationBranches.Valid p r) :
    ∃ s : YasuharaIterationBranches.ScanResult n,
      exNumber n (Encodable.encode r) = some (Encodable.encode s) ∧
      YasuharaIterationBranches.Valid (.ex p) s :=
  ⟨YasuharaIterationBranches.underExData n r,exNumber_encode r,YasuharaIterationBranches.underEx_valid p r hv⟩

theorem allNumber_computable : Computable₂ allNumber := allNumber_primrec.to_comp

theorem allNumber_encode {n : ℕ} (r : YasuharaIterationBranches.ScanResult (n+1)) :
    allNumber n (Encodable.encode r) = some (Encodable.encode (YasuharaIterationBranches.underAllData n r)) := by
  unfold allNumber
  rw [← resultCode_encode,numberRun_encode,unaryRun_encode]
  rw [allData_exact]
  change some (Encodable.encode (resultCode (YasuharaIterationBranches.underAllData n r))) =
    some (Encodable.encode (YasuharaIterationBranches.underAllData n r))
  exact congrArg some (resultCode_encode _)

theorem allNumber_decode {n : ℕ} (r : YasuharaIterationBranches.ScanResult (n+1)) :
    (allNumber n (Encodable.encode r)).bind (Encodable.decode (α := YasuharaIterationBranches.ScanResult n)) =
      some (YasuharaIterationBranches.underAllData n r) := by
  rw [allNumber_encode]; exact Encodable.encodek _

theorem allNumber_sound (n code out : ℕ) (h : allNumber n code = some out) :
    ∃ r : YasuharaIterationBranches.ScanResult (n+1), Encodable.encode r = code ∧
      out = Encodable.encode (YasuharaIterationBranches.underAllData n r) := by
  obtain ⟨r,hr,_⟩ := unaryNumber_sound 1 allData n code out h
  refine ⟨r,hr,?_⟩
  rw [← hr,allNumber_encode] at h
  exact (Option.some.inj h).symm

theorem allNumber_reject (n code : ℕ)
    (h : Encodable.decode (α := YasuharaIterationBranches.ScanResult (n+1)) code = none) :
    allNumber n code = none := by
  cases hs : allNumber n code with
  | none => rfl
  | some out =>
    obtain ⟨r,hr,_⟩ := allNumber_sound n code out hs
    rw [← hr,Encodable.encodek] at h
    cases h

theorem allNumber_legacy_on_encode {n : ℕ} (r : YasuharaIterationBranches.ScanResult (n+1)) :
    allNumber n (Encodable.encode r) = YasuharaIterationBranches.allNumber n (Encodable.encode r) := by
  rw [allNumber_encode]
  exact (YasuharaIterationBranches.liftNumber_encode _ r).symm

theorem allNumber_progress {n : ℕ} (p : Formula (n+1)) (r : Yasuhara.Iteration.Progress p) :
    (allNumber n (Encodable.encode (YasuharaIterationBranches.erase r))).bind
      (Encodable.decode (α := YasuharaIterationBranches.ScanResult n)) =
      some (YasuharaIterationBranches.erase (Yasuhara.Iteration.underAll p r)) := by
  rw [allNumber_decode,YasuharaIterationBranches.underAll_erase]

theorem allNumber_valid {n : ℕ} (p : Formula (n+1)) (r : YasuharaIterationBranches.ScanResult (n+1))
    (hv : YasuharaIterationBranches.Valid p r) :
    ∃ s : YasuharaIterationBranches.ScanResult n,
      allNumber n (Encodable.encode r) = some (Encodable.encode s) ∧
      YasuharaIterationBranches.Valid (.all p) s :=
  ⟨YasuharaIterationBranches.underAllData n r,allNumber_encode r,YasuharaIterationBranches.underAll_valid p r hv⟩

def binaryRun (op : Yasuhara.Iteration.Binary) (n : ℕ) (p : BinaryCode) : Option ResultCode :=
  (validateBinary n p).map (combineData op)

def binaryNumber (n : ℕ) (op : Yasuhara.Iteration.Binary) (code : ℕ) : Option ℕ :=
  numberRun (binaryRun op) n code

theorem binaryRun_primrec (op : Yasuhara.Iteration.Binary) : Primrec₂ (binaryRun op) :=
  (Primrec.option_map₁ (combineData_primrec op)).comp validateBinary_primrec

theorem binaryNumber_primrec (op : Yasuhara.Iteration.Binary) :
    Primrec₂ (fun n code => binaryNumber n op code) := numberRun_primrec _ (binaryRun_primrec op)

theorem binaryNumber_computable (op : Yasuhara.Iteration.Binary) :
    Computable₂ (fun n code => binaryNumber n op code) := (binaryNumber_primrec op).to_comp

theorem binaryRun_encode {n : ℕ} (op : Yasuhara.Iteration.Binary) (p : YasuharaIterationBranches.BinaryInput n) :
    binaryRun op n (binaryCode p) = some (resultCode (YasuharaIterationBranches.combineData n op p)) := by
  unfold binaryRun
  rw [validateBinary_restore,restoreBinary_encode]
  change some (combineData op (binaryCode p)) =
    some (resultCode (YasuharaIterationBranches.combineData n op p))
  exact congrArg some (combineData_exact op p)

theorem binaryNumber_encode {n : ℕ} (op : Yasuhara.Iteration.Binary) (p : YasuharaIterationBranches.BinaryInput n) :
    binaryNumber n op (Encodable.encode p) = some (Encodable.encode (YasuharaIterationBranches.combineData n op p)) := by
  unfold binaryNumber
  rw [← binaryCode_encode,numberRun_encode,binaryRun_encode]
  change some (Encodable.encode (resultCode (YasuharaIterationBranches.combineData n op p))) =
    some (Encodable.encode (YasuharaIterationBranches.combineData n op p))
  exact congrArg some (resultCode_encode _)

theorem binaryNumber_decode {n : ℕ} (op : Yasuhara.Iteration.Binary) (p : YasuharaIterationBranches.BinaryInput n) :
    (binaryNumber n op (Encodable.encode p)).bind (Encodable.decode (α := YasuharaIterationBranches.ScanResult n)) =
      some (YasuharaIterationBranches.combineData n op p) := by
  rw [binaryNumber_encode]; exact Encodable.encodek _

theorem binaryNumber_sound (n code out : ℕ) (op : Yasuhara.Iteration.Binary)
    (h : binaryNumber n op code = some out) :
    ∃ p : YasuharaIterationBranches.BinaryInput n, Encodable.encode p = code ∧
      out = Encodable.encode (YasuharaIterationBranches.combineData n op p) := by
  obtain ⟨raw,hraw,hr⟩ := numberRun_sound (binaryRun op) n code out h
  unfold binaryRun at hr
  rw [validateBinary_restore] at hr
  cases hd : restoreBinary n raw with
  | none => simp [hd] at hr
  | some p =>
    have hp : Encodable.encode p = code := by
      rw [← binaryCode_encode,restoreBinary_sound n raw p hd]
      exact hraw
    refine ⟨p,hp,?_⟩
    rw [← hp,binaryNumber_encode] at h
    exact (Option.some.inj h).symm

theorem binaryNumber_reject (n code : ℕ) (op : Yasuhara.Iteration.Binary)
    (h : Encodable.decode (α := YasuharaIterationBranches.BinaryInput n) code = none) :
    binaryNumber n op code = none := by
  cases hs : binaryNumber n op code with
  | none => rfl
  | some out =>
    obtain ⟨p,hp,_⟩ := binaryNumber_sound n code out op hs
    rw [← hp,Encodable.encodek] at h
    cases h

theorem binaryNumber_legacy_on_encode {n : ℕ} (op : Yasuhara.Iteration.Binary)
    (p : YasuharaIterationBranches.BinaryInput n) :
    binaryNumber n op (Encodable.encode p) = YasuharaIterationBranches.binaryNumber n op (Encodable.encode p) := by
  rw [binaryNumber_encode]
  exact (YasuharaIterationBranches.liftNumber_encode _ p).symm

theorem binaryNumber_progress {n : ℕ} (op : Yasuhara.Iteration.Binary) (p q : Formula n)
    (a : Yasuhara.Iteration.Progress p) (b : Unit → Yasuhara.Iteration.Progress q) :
    (binaryNumber n op (Encodable.encode (p,q,YasuharaIterationBranches.erase a,YasuharaIterationBranches.erase (b ())))).bind
      (Encodable.decode (α := YasuharaIterationBranches.ScanResult n)) =
      some (YasuharaIterationBranches.erase (Yasuhara.Iteration.combine op p q a b)) := by
  rw [binaryNumber_decode,YasuharaIterationBranches.combine_erase]

theorem binaryNumber_valid {n : ℕ} (op : Yasuhara.Iteration.Binary) (p q : Formula n)
    (a b : YasuharaIterationBranches.ScanResult n) (ha : YasuharaIterationBranches.Valid p a)
    (hb : YasuharaIterationBranches.Valid q b) :
    ∃ s : YasuharaIterationBranches.ScanResult n,
      binaryNumber n op (Encodable.encode (p,q,a,b)) = some (Encodable.encode s) ∧
      YasuharaIterationBranches.Valid (op.formula p q) s :=
  ⟨YasuharaIterationBranches.combineData n op (p,q,a,b),binaryNumber_encode op (p,q,a,b),
    YasuharaIterationBranches.combine_valid op p q a b ha hb⟩

/-- Raw left reduction ignores the supplied right result. The validating wrapper
still checks every field; a future lazy traversal uses the raw kernel. -/
theorem left_priority (op : Yasuhara.Iteration.Binary) (p q g : TermTokens) (a b : ResultCode) :
    combineData op (p,q,.inr g,a) = combineData op (p,q,.inr g,b) := rfl

theorem right_preserves_original_left (op : Yasuhara.Iteration.Binary) (p q g a : TermTokens) :
    combineData op (p,q,.inl a,.inr g) = .inr (formulaTokens op p g) := rfl

theorem done_binary (op : Yasuhara.Iteration.Binary) (p q a b : TermTokens) :
    combineData op (p,q,.inl a,.inl b) = .inl (qfTokens op a b) := rfl

theorem existential_descendant (n : ℕ) (tokens : TermTokens) :
    exData n (.inr tokens) = some (.inr (prefixTokens .ex tokens)) := rfl

theorem universal_descendant (n : ℕ) (tokens : TermTokens) :
    allData n (.inr tokens) = some (.inr (prefixTokens .all tokens)) := rfl

theorem existential_done {n : ℕ} (q : QF (n+1)) :
    exData n (.inl (qfCode q)) = some (.inr (qfCode (Yasuhara.Step9.eliminateQF q))) := by
  change (eliminateTokens n (qfCode q)).map Sum.inr = _
  rw [eliminateTokens_encode]; rfl

theorem universal_done {n : ℕ} (q : QF (n+1)) :
    allData n (.inl (qfCode q)) = some (.inr (qfCode (.neg (Yasuhara.Step9.eliminateQF (.neg q))))) := by
  change (eliminateTokens n (qfCode (.neg q))).map (fun u => Sum.inr (prefixTokens .neg u)) = _
  rw [eliminateTokens_encode]; rfl

theorem implication_done (p q a b : TermTokens) :
    combineData .imp (p,q,.inl a,.inl b) = .inl (binaryTokens .disj (prefixTokens .neg a) b) := rfl

theorem iff_done (p q a b : TermTokens) :
    combineData .iff (p,q,.inl a,.inl b) = .inl
      (binaryTokens .disj (binaryTokens .conj a b) (binaryTokens .conj (prefixTokens .neg a) (prefixTokens .neg b))) := rfl

theorem scope_zero_ex (q : QF 1) :
    (exNumber 0 (Encodable.encode (Sum.inl q : YasuharaIterationBranches.ScanResult 1))).bind
      (Encodable.decode (α := YasuharaIterationBranches.ScanResult 0)) =
      some (.inr (Yasuhara.Step9.embedQF (Yasuhara.Step9.eliminateQF q))) := exNumber_decode _

theorem scope_zero_all (q : QF 1) :
    (allNumber 0 (Encodable.encode (Sum.inl q : YasuharaIterationBranches.ScanResult 1))).bind
      (Encodable.decode (α := YasuharaIterationBranches.ScanResult 0)) =
      some (.inr (Yasuhara.Step9.embedQF (.neg (Yasuhara.Step9.eliminateQF (.neg q))))) := allNumber_decode _

theorem validateResult_reject_done_quantifier {n : ℕ} (f : Formula (n+1)) :
    validateResult n (.inl (CoreTranslation.encodeCore (.ex f))) = none := by
  change (validateQF n (CoreTranslation.encodeCore (.ex f))).map Sum.inl = none
  simp [validateQF,YasuharaUniformNormalization.scopeQFValid,qfTags,qfTagAllowed,CoreTranslation.encodeCore]

theorem validateResult_scope_zero :
    validateResult 0 (.inl [Encoding.Token.eq,Encoding.Token.var,Encoding.Token.indexEnd,Encoding.Token.zero]) = none := by
  rw [validateResult_restore]
  rfl

end YuTong.Presburger.ComputabilityFoundation.YasuharaUniformBranches
