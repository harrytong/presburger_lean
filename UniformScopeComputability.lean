module

public import EliminationComputability

/-!
Uniform representations for a varying scope paired with a core or QF formula.
The subtype predicates are uniformly primitive recursive in scope and tokens.
No uniform computability theorem for elimination or the truth checker is
assumed or asserted here. 
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation

theorem coreCanonicalValid_encode {n : ℕ} (f : Formula n) :
    coreCanonicalValid n (CoreTranslation.encodeCore f) = true := by
  rw [coreCanonicalValid_eq_valid]
  simp [coreValid, CoreTranslation.decodeCore_encode]

theorem coreCanonicalValid_isSome (n : ℕ) (code : TermTokens) :
    coreCanonicalValid n code = (CoreTranslation.decodeCore n code).isSome := by
  rw [coreCanonicalValid_eq_valid]
  cases hd : CoreTranslation.decodeCore n code <;> simp [coreValid, hd]

theorem coreDefault_sound (n : ℕ) (code : TermTokens) (h : coreCanonicalValid n code = true) :
    CoreTranslation.encodeCore ((CoreTranslation.decodeCore n code).getD .bot) = code := by
  cases hd : CoreTranslation.decodeCore n code with
  | none => simp [coreCanonicalValid_isSome, hd] at h
  | some f => exact CoreTranslation.decodeCore_sound n code f hd

structure ScopedCoreFormula where
  scope : ℕ
  body : Formula scope

abbrev CoreScopeFields := {p : ℕ × TermTokens // coreCanonicalValid p.1 p.2 = true}

instance coreScopeFieldsPrimcodable : Primcodable CoreScopeFields :=
  Primcodable.subtype (Primrec.eq.comp coreCanonicalValid_primrec (Primrec.const true))

def scopedCoreToFields (f : ScopedCoreFormula) : CoreScopeFields :=
  ⟨(f.scope, CoreTranslation.encodeCore f.body), coreCanonicalValid_encode f.body⟩

def scopedCoreFromFields (p : CoreScopeFields) : ScopedCoreFormula :=
  ⟨p.val.1, (CoreTranslation.decodeCore p.val.1 p.val.2).getD .bot⟩

theorem scopedCoreFromFields_toFields (f : ScopedCoreFormula) :
    scopedCoreFromFields (scopedCoreToFields f) = f := by
  cases f with
  | mk n f => simp [scopedCoreToFields, scopedCoreFromFields, CoreTranslation.decodeCore_encode]

theorem scopedCoreToFields_fromFields (p : CoreScopeFields) :
    scopedCoreToFields (scopedCoreFromFields p) = p := by
  apply Subtype.ext
  exact Prod.ext rfl (coreDefault_sound p.val.1 p.val.2 p.property)

def scopedCoreEquiv : ScopedCoreFormula ≃ CoreScopeFields where
  toFun := scopedCoreToFields
  invFun := scopedCoreFromFields
  left_inv := scopedCoreFromFields_toFields
  right_inv := scopedCoreToFields_fromFields

instance scopedCorePrimcodable : Primcodable ScopedCoreFormula :=
  Primcodable.ofEquiv CoreScopeFields scopedCoreEquiv

def scopedCoreFields (f : ScopedCoreFormula) : ℕ × TermTokens :=
  (f.scope, CoreTranslation.encodeCore f.body)

theorem scopedCoreFields_primrec : Primrec scopedCoreFields := by
  have he : Primrec scopedCoreEquiv := Primrec.of_equiv
  exact Primrec.subtype_val.comp he

theorem scopedCore_encode_eq (f : ScopedCoreFormula) :
    Encodable.encode f = Encodable.encode (scopedCoreFields f) := rfl

theorem scopedCore_scope_primrec : Primrec ScopedCoreFormula.scope :=
  Primrec.fst.comp scopedCoreFields_primrec

theorem scopedCore_tokens_primrec : Primrec (fun f : ScopedCoreFormula => CoreTranslation.encodeCore f.body) :=
  Primrec.snd.comp scopedCoreFields_primrec

def scopeQFDecode (n : ℕ) (code : TermTokens) : Option (QF n) :=
  (CoreTranslation.decodeCore n code).bind (fun f => if QFCore f then some (coreToQF f) else none)

def scopeQFValid (n : ℕ) (code : TermTokens) : Bool := coreCanonicalValid n code && qfTags code

theorem scopeQFValid_primrec : Primrec₂ scopeQFValid :=
  boolAnd_primrec.comp coreCanonicalValid_primrec (qfTags_primrec.comp Primrec.snd)

theorem scopeQFDecode_encode {n : ℕ} (q : QF n) :
    scopeQFDecode n (CoreTranslation.encodeCore (qfToCore q)) = some q := by
  simp [scopeQFDecode, CoreTranslation.decodeCore_encode, qfToCore_valid, coreToQF_qfToCore]

theorem scopeQFDecode_sound (n : ℕ) (code : TermTokens) (q : QF n)
    (h : scopeQFDecode n code = some q) : CoreTranslation.encodeCore (qfToCore q) = code := by
  cases hd : CoreTranslation.decodeCore n code with
  | none => simp [scopeQFDecode, hd] at h
  | some f =>
    by_cases hf : QFCore f
    · have he : coreToQF f = q := by simpa [scopeQFDecode, hd, hf] using h
      rw [← he, qfToCore_coreToQF f hf]
      exact CoreTranslation.decodeCore_sound n code f hd
    · simp [scopeQFDecode, hd, hf] at h

theorem scopeQFValid_isSome (n : ℕ) (code : TermTokens) :
    scopeQFValid n code = (scopeQFDecode n code).isSome := by
  cases hd : CoreTranslation.decodeCore n code with
  | none => simp [scopeQFValid, coreCanonicalValid_eq_valid, coreValid, scopeQFDecode, hd]
  | some f =>
    have he := CoreTranslation.decodeCore_sound n code f hd
    cases ht : qfTags code <;>
      simp [scopeQFValid, coreCanonicalValid_eq_valid, coreValid, scopeQFDecode, hd, QFCore, he, ht]

theorem scopeQFValid_encode {n : ℕ} (q : QF n) :
    scopeQFValid n (CoreTranslation.encodeCore (qfToCore q)) = true := by
  rw [scopeQFValid_isSome, scopeQFDecode_encode]
  rfl

theorem scopeQFDefault_sound (n : ℕ) (code : TermTokens) (h : scopeQFValid n code = true) :
    CoreTranslation.encodeCore (qfToCore ((scopeQFDecode n code).getD .bot)) = code := by
  cases hd : scopeQFDecode n code with
  | none => simp [scopeQFValid_isSome, hd] at h
  | some q => exact scopeQFDecode_sound n code q hd

structure ScopedQFFormula where
  scope : ℕ
  body : QF scope

abbrev QFScopeFields := {p : ℕ × TermTokens // scopeQFValid p.1 p.2 = true}

instance qfScopeFieldsPrimcodable : Primcodable QFScopeFields :=
  Primcodable.subtype (Primrec.eq.comp scopeQFValid_primrec (Primrec.const true))

def scopedQFToFields (q : ScopedQFFormula) : QFScopeFields :=
  ⟨(q.scope, CoreTranslation.encodeCore (qfToCore q.body)), scopeQFValid_encode q.body⟩

def scopedQFFromFields (p : QFScopeFields) : ScopedQFFormula :=
  ⟨p.val.1, (scopeQFDecode p.val.1 p.val.2).getD .bot⟩

theorem scopedQFFromFields_toFields (q : ScopedQFFormula) :
    scopedQFFromFields (scopedQFToFields q) = q := by
  cases q with
  | mk n q => simp [scopedQFToFields, scopedQFFromFields, scopeQFDecode_encode]

theorem scopedQFToFields_fromFields (p : QFScopeFields) :
    scopedQFToFields (scopedQFFromFields p) = p := by
  apply Subtype.ext
  exact Prod.ext rfl (scopeQFDefault_sound p.val.1 p.val.2 p.property)

def scopedQFEquiv : ScopedQFFormula ≃ QFScopeFields where
  toFun := scopedQFToFields
  invFun := scopedQFFromFields
  left_inv := scopedQFFromFields_toFields
  right_inv := scopedQFToFields_fromFields

instance scopedQFPrimcodable : Primcodable ScopedQFFormula :=
  Primcodable.ofEquiv QFScopeFields scopedQFEquiv

def scopedQFFields (q : ScopedQFFormula) : ℕ × TermTokens :=
  (q.scope, CoreTranslation.encodeCore (qfToCore q.body))

theorem scopedQFFields_primrec : Primrec scopedQFFields := by
  have he : Primrec scopedQFEquiv := Primrec.of_equiv
  exact Primrec.subtype_val.comp he

theorem scopedQF_encode_eq (q : ScopedQFFormula) :
    Encodable.encode q = Encodable.encode (scopedQFFields q) := rfl

theorem scopedQF_scope_primrec : Primrec ScopedQFFormula.scope :=
  Primrec.fst.comp scopedQFFields_primrec

theorem scopedQF_tokens_primrec : Primrec (fun q : ScopedQFFormula => CoreTranslation.encodeCore (qfToCore q.body)) :=
  Primrec.snd.comp scopedQFFields_primrec

/-- Canonical numeric decoding: reject any number whose decoded value does
not re-encode to that very number. This works for each justified representation. -/
def scopeCanonicalDecode {α : Type} [Primcodable α] (number : ℕ) : Option α :=
  (Encodable.decode number).bind (fun a : α => if Encodable.encode a = number then some a else none)

theorem scopeCanonicalDecode_primrec (α : Type) [Primcodable α] : Primrec (@scopeCanonicalDecode α _) := by
  have hg : Primrec₂ (fun (number : ℕ) (a : α) => if Encodable.encode a = number then some a else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.option_bind Primrec.decode hg

theorem scopeCanonicalDecode_encode {α : Type} [Primcodable α] (a : α) :
    scopeCanonicalDecode (Encodable.encode a) = some a := by
  simp [scopeCanonicalDecode, Encodable.encodek]

theorem scopeCanonicalDecode_sound {α : Type} [Primcodable α] (number : ℕ) (a : α)
    (h : scopeCanonicalDecode number = some a) : Encodable.encode a = number := by
  cases hd : (Encodable.decode number : Option α) with
  | none => simp [scopeCanonicalDecode, hd] at h
  | some b =>
    by_cases he : Encodable.encode b = number
    · have hb : b = a := by simpa [scopeCanonicalDecode, hd, he] using h
      exact hb ▸ he
    · simp [scopeCanonicalDecode, hd, he] at h

def scopedCoreDecode (p : ℕ × TermTokens) : Option ScopedCoreFormula :=
  scopeCanonicalDecode (Encodable.encode p)

def scopedQFDecode (p : ℕ × TermTokens) : Option ScopedQFFormula :=
  scopeCanonicalDecode (Encodable.encode p)

theorem scopedCoreDecode_primrec : Primrec scopedCoreDecode :=
  (scopeCanonicalDecode_primrec ScopedCoreFormula).comp Primrec.encode

theorem scopedQFDecode_primrec : Primrec scopedQFDecode :=
  (scopeCanonicalDecode_primrec ScopedQFFormula).comp Primrec.encode

theorem scopedCoreDecode_encode (f : ScopedCoreFormula) : scopedCoreDecode (scopedCoreFields f) = some f :=
  scopeCanonicalDecode_encode f

theorem scopedQFDecode_encode (q : ScopedQFFormula) : scopedQFDecode (scopedQFFields q) = some q :=
  scopeCanonicalDecode_encode q

theorem scopedCoreDecode_sound (p : ℕ × TermTokens) (f : ScopedCoreFormula)
    (h : scopedCoreDecode p = some f) : scopedCoreFields f = p := by
  have he := scopeCanonicalDecode_sound (Encodable.encode p) f h
  rw [scopedCore_encode_eq] at he
  exact Encodable.encode_injective he

theorem scopedQFDecode_sound (p : ℕ × TermTokens) (q : ScopedQFFormula)
    (h : scopedQFDecode p = some q) : scopedQFFields q = p := by
  have he := scopeCanonicalDecode_sound (Encodable.encode p) q h
  rw [scopedQF_encode_eq] at he
  exact Encodable.encode_injective he

theorem scopedCoreDecode_accepted (p : ℕ × TermTokens) :
    (∃ f, scopedCoreDecode p = some f) ↔ coreCanonicalValid p.1 p.2 = true := by
  constructor
  · rintro ⟨f, hf⟩
    have he := scopedCoreDecode_sound p f hf
    rw [← he]
    exact coreCanonicalValid_encode f.body
  · intro hp
    let v : CoreScopeFields := ⟨p, hp⟩
    let f : ScopedCoreFormula := scopedCoreEquiv.symm v
    have he : scopedCoreFields f = p := congrArg Subtype.val (scopedCoreEquiv.apply_symm_apply v)
    refine ⟨f, ?_⟩
    rw [← he]
    exact scopedCoreDecode_encode f

theorem scopedQFDecode_accepted (p : ℕ × TermTokens) :
    (∃ q, scopedQFDecode p = some q) ↔ scopeQFValid p.1 p.2 = true := by
  constructor
  · rintro ⟨q, hq⟩
    have he := scopedQFDecode_sound p q hq
    rw [← he]
    exact scopeQFValid_encode q.body
  · intro hp
    let v : QFScopeFields := ⟨p, hp⟩
    let q : ScopedQFFormula := scopedQFEquiv.symm v
    have he : scopedQFFields q = p := congrArg Subtype.val (scopedQFEquiv.apply_symm_apply v)
    refine ⟨q, ?_⟩
    rw [← he]
    exact scopedQFDecode_encode q

theorem scopedCore_primrec_of_fields {α : Type} [Primcodable α]
    (f : α → ScopedCoreFormula) (h : Primrec (fun a => scopedCoreFields (f a))) : Primrec f := by
  apply Primrec.encode_iff.mp
  have he : Primrec (fun p : ℕ × TermTokens => Encodable.encode p) := Primrec.encode
  have hc : Primrec (fun a => Encodable.encode (scopedCoreFields (f a))) := he.comp h
  simpa only [scopedCore_encode_eq] using hc

theorem scopedQF_primrec_of_fields {α : Type} [Primcodable α]
    (f : α → ScopedQFFormula) (h : Primrec (fun a => scopedQFFields (f a))) : Primrec f := by
  apply Primrec.encode_iff.mp
  have he : Primrec (fun p : ℕ × TermTokens => Encodable.encode p) := Primrec.encode
  have hc : Primrec (fun a => Encodable.encode (scopedQFFields (f a))) := he.comp h
  simpa only [scopedQF_encode_eq] using hc

def scopedCoreNeg (f : ScopedCoreFormula) : ScopedCoreFormula := ⟨f.scope, .neg f.body⟩

def scopedQFNeg (q : ScopedQFFormula) : ScopedQFFormula := ⟨q.scope, .neg q.body⟩

def scopedQFToCore (q : ScopedQFFormula) : ScopedCoreFormula := ⟨q.scope, qfToCore q.body⟩

theorem scopedCoreNeg_primrec : Primrec scopedCoreNeg :=
  scopedCore_primrec_of_fields _ (scopedCore_scope_primrec.pair
    (Primrec.list_cons.comp (Primrec.const Encoding.Token.neg) scopedCore_tokens_primrec))

theorem scopedQFNeg_primrec : Primrec scopedQFNeg :=
  scopedQF_primrec_of_fields _ (scopedQF_scope_primrec.pair
    (Primrec.list_cons.comp (Primrec.const Encoding.Token.neg) scopedQF_tokens_primrec))

theorem scopedQFToCore_primrec : Primrec scopedQFToCore :=
  scopedCore_primrec_of_fields _ scopedQFFields_primrec

/-- Adding a quantifier consumes one free-variable slot in the body. -/
abbrev PositiveCoreScope := {f : ScopedCoreFormula // 0 < f.scope}

instance positiveCoreScopePrimcodable : Primcodable PositiveCoreScope :=
  Primcodable.subtype (Primrec.nat_lt.comp (Primrec.const 0) scopedCore_scope_primrec)

def scopedQuantifier (universal : Bool) (v : PositiveCoreScope) : ScopedCoreFormula :=
  let n := v.val.scope - 1
  let h : n + 1 = v.val.scope := Nat.sub_add_cancel (Nat.succ_le_of_lt v.property)
  let body : Formula (n + 1) := cast (congrArg Formula h.symm) v.val.body
  ⟨n, if universal then .all body else .ex body⟩

theorem encodeCore_cast {n m : ℕ} (h : n = m) (f : Formula n) :
    CoreTranslation.encodeCore (cast (congrArg Formula h) f) = CoreTranslation.encodeCore f := by
  cases h
  rfl

theorem scopedQuantifier_fields (universal : Bool) (v : PositiveCoreScope) :
    scopedCoreFields (scopedQuantifier universal v) =
      (v.val.scope - 1, (if universal then Encoding.Token.all else .ex) :: CoreTranslation.encodeCore v.val.body) := by
  cases universal <;>
    simp [scopedQuantifier, scopedCoreFields, CoreTranslation.encodeCore] <;>
    exact encodeCore_cast (Nat.sub_add_cancel (Nat.succ_le_of_lt v.property)).symm v.val.body

theorem scopedQuantifier_primrec : Primrec₂ scopedQuantifier := by
  have hv : Primrec (fun p : Bool × PositiveCoreScope => p.2.val) := Primrec.subtype_val.comp Primrec.snd
  have hn : Primrec (fun p : Bool × PositiveCoreScope => p.2.val.scope - 1) :=
    Primrec.nat_sub.comp (scopedCore_scope_primrec.comp hv) (Primrec.const 1)
  have ht : Primrec (fun p : Bool × PositiveCoreScope => if p.1 = true then Encoding.Token.all else .ex) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
      (Primrec.const Encoding.Token.all) (Primrec.const Encoding.Token.ex)
  have h : Primrec (fun p : Bool × PositiveCoreScope =>
      (p.2.val.scope - 1, (if p.1 then Encoding.Token.all else .ex) :: CoreTranslation.encodeCore p.2.val.body)) :=
    hn.pair (Primrec.list_cons.comp ht (scopedCore_tokens_primrec.comp hv))
  apply scopedCore_primrec_of_fields
  exact Primrec.of_eq h (fun p => (scopedQuantifier_fields p.1 p.2).symm)

theorem scopedQuantifier_scope (universal : Bool) (v : PositiveCoreScope) :
    (scopedQuantifier universal v).scope + 1 = v.val.scope :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt v.property)

end YuTong.Presburger.ComputabilityFoundation
