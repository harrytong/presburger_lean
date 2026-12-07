module

public import CoreDecoderComputability

/-!
Computability foundations for term arithmetic and bound operations used by
the existing alternative eliminator. No computation of truth is assumed.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace YuTong.Presburger.ComputabilityFoundation

/-- Scope-aware canonical decoding; leftover tokens and failed checks reject. -/
def decodeTerm (n : ℕ) (code : TermTokens) : Option (Term n) :=
  match Encoding.parseTerm (code.length + 1) n code with
  | some (f, []) => if Encoding.encodeTerm f = code then some f else none
  | _ => none

theorem decodeTerm_encode {n : ℕ} (f : Term n) :
    decodeTerm n (Encoding.encodeTerm f) = some f := by
  have hf : Encoding.termSize f ≤ (Encoding.encodeTerm f).length + 1 :=
    Nat.le_trans (Encoding.termSize_le_length f) (Nat.le_succ _)
  have hp := Encoding.parseTerm_encode f ((Encoding.encodeTerm f).length + 1) [] hf
  simp only [List.append_nil] at hp
  simp [decodeTerm, hp]

theorem decodeTerm_sound (n : ℕ) (code : TermTokens) (f : Term n)
    (h : decodeTerm n code = some f) : Encoding.encodeTerm f = code := by
  cases hp : Encoding.parseTerm (code.length + 1) n code with
  | none => simp [decodeTerm, hp] at h
  | some result =>
    rcases result with ⟨g, rest⟩
    cases rest with
    | nil =>
      by_cases hg : Encoding.encodeTerm g = code
      · have heq : g = f := by simpa [decodeTerm, hp, hg] using h
        subst f
        exact hg
      · simp [decodeTerm, hp, hg] at h
    | cons t rest => simp [decodeTerm, hp] at h

instance termEncodable (n : ℕ) : Encodable (Term n) where
  encode t := pack (Encoding.encodeTerm t)
  decode number := (unpack number).bind (decodeTerm n)
  encodek t := by simp [unpack_pack, decodeTerm_encode]

/-- Canonical validation of a complete arithmetic term. -/
def termCanonicalValid (n : ℕ) (code : TermTokens) : Bool :=
  if parseTermFromInput n code = some (code, []) then true else false

def termValid (n : ℕ) (code : TermTokens) : Bool :=
  match decodeTerm n code with
  | none => false
  | some _ => true

theorem termCanonicalValid_primrec : Primrec₂ termCanonicalValid := by
  have htarget : Primrec (fun p : ℕ × TermTokens => some (p.2, ([] : TermTokens))) :=
    Primrec.option_some.comp (Primrec.snd.pair (Primrec.const ([] : TermTokens)))
  exact Primrec.ite (Primrec.eq.comp parseTermFromInput_primrec htarget)
    (Primrec.const true) (Primrec.const false)

theorem termCanonicalValid_eq_valid (n : ℕ) (code : TermTokens) :
    termCanonicalValid n code = termValid n code := by
  cases hp : Encoding.parseTerm (code.length + 1) n code with
  | none =>
    simp [termCanonicalValid, parseTermFromInput_correct, hp, termValid, decodeTerm]
  | some p =>
    rcases p with ⟨f, rest⟩
    cases rest with
    | nil =>
      by_cases he : Encoding.encodeTerm f = code <;>
        simp [termCanonicalValid, parseTermFromInput_correct, hp, encodeTermPair,
          termValid, decodeTerm, he]
    | cons t rest =>
      simp [termCanonicalValid, parseTermFromInput_correct, hp, encodeTermPair,
        termValid, decodeTerm]

def termCanonicalDecodeTokens (n : ℕ) (code : TermTokens) : Option TermTokens :=
  if termCanonicalValid n code = true then some code else none

theorem termCanonicalDecodeTokens_primrec : Primrec₂ termCanonicalDecodeTokens := by
  exact Primrec.ite (Primrec.eq.comp termCanonicalValid_primrec (Primrec.const true))
    (Primrec.option_some.comp Primrec.snd) (Primrec.const none)

theorem termCanonicalDecodeTokens_eq_decode (n : ℕ) (code : TermTokens) :
    termCanonicalDecodeTokens n code =
      (decodeTerm n code).map Encoding.encodeTerm := by
  cases hd : decodeTerm n code with
  | none =>
    simp [termCanonicalDecodeTokens, termCanonicalValid_eq_valid, termValid, hd]
  | some f =>
    have he := decodeTerm_sound n code f hd
    simp [termCanonicalDecodeTokens, termCanonicalValid_eq_valid, termValid, hd, he]

theorem encodedDecodeTerm_primrec :
    Primrec (fun p : ℕ × TermTokens =>
      (decodeTerm p.1 p.2).map Encoding.encodeTerm) :=
  Primrec.of_eq termCanonicalDecodeTokens_primrec
    (fun p => termCanonicalDecodeTokens_eq_decode p.1 p.2)

/-- The same numeric decoding operation, with token-valued output. -/
def termDecodeTokenNumber (n number : ℕ) : Option TermTokens :=
  (unpack number).bind (termCanonicalDecodeTokens n)

theorem termDecodeTokenNumber_primrec : Primrec₂ termDecodeTokenNumber := by
  have ho : Primrec (fun p : ℕ × ℕ => unpack p.2) := unpack_primrec.comp Primrec.snd
  have hg : Primrec₂ (fun (p : ℕ × ℕ) code => termCanonicalDecodeTokens p.1 code) :=
    termCanonicalDecodeTokens_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind ho hg

/-- Compare both round-trip computations before introducing Primcodable terms. -/
theorem term_roundtrip_encoding (n number : ℕ) :
    Encodable.encode (Encodable.decode number : Option (Term n)) =
      Encodable.encode (termDecodeTokenNumber n number) := by
  change Encodable.encode ((unpack number).bind (decodeTerm n)) =
    Encodable.encode ((unpack number).bind (termCanonicalDecodeTokens n))
  cases hu : unpack number with
  | none => rfl
  | some code =>
    change Encodable.encode (decodeTerm n code) =
      Encodable.encode (termCanonicalDecodeTokens n code)
    rw [termCanonicalDecodeTokens_eq_decode]
    cases decodeTerm n code <;> rfl

/-- The required numeric round-trip is primitive recursive without using a
Primcodable instance for terms. Its output is encoded optional token data. -/
theorem term_roundtrip_nat_primrec (n : ℕ) :
    Nat.Primrec (fun number =>
      Encodable.encode (Encodable.decode number : Option (Term n))) := by
  have ht : Primrec (fun number : ℕ => Encodable.encode (termDecodeTokenNumber n number)) :=
    Primrec.encode.comp (termDecodeTokenNumber_primrec.comp (Primrec.const n) Primrec.id)
  apply Primrec.nat_iff.mp
  exact ht.of_eq (fun number => (term_roundtrip_encoding n number).symm)

/-- This extends the exact same encoding; its substantive obligation is proved above. -/
instance termPrimcodable (n : ℕ) : Primcodable (Term n) where
  toEncodable := termEncodable n
  prim := term_roundtrip_nat_primrec n

theorem term_encode_eq_existing {n : ℕ} (f : Term n) :
    Encodable.encode f = pack (Encoding.encodeTerm f) := rfl

theorem term_decode_eq_existing (n number : ℕ) :
    (Encodable.decode number : Option (Term n)) =
      (unpack number).bind (decodeTerm n) := rfl

theorem term_numeric_encode_primrec (n : ℕ) :
    Primrec (fun f : Term n => pack (Encoding.encodeTerm f)) :=
  Primrec.encode

theorem term_numeric_decode_primrec (n : ℕ) :
    Primrec (fun number : ℕ => (unpack number).bind (decodeTerm n)) :=
  Primrec.decode

theorem term_token_encode_primrec (n : ℕ) :
    Primrec (Encoding.encodeTerm (n := n)) := by
  exact Primrec.encode_iff.mp (term_numeric_encode_primrec n)

/-- The original decoder now has a computability theorem with actual term output. -/
theorem term_token_decode_primrec (n : ℕ) : Primrec (decodeTerm n) := by
  have h := (term_numeric_decode_primrec n).comp pack_primrec
  exact Primrec.of_eq h (fun code : TermTokens => by
    rw [unpack_pack]
    rfl)

theorem term_token_encode_computable (n : ℕ) :
    Computable (Encoding.encodeTerm (n := n)) := (term_token_encode_primrec n).to_comp

theorem term_token_decode_computable (n : ℕ) : Computable (decodeTerm n) :=
  (term_token_decode_primrec n).to_comp

theorem term_numeric_roundtrip {n : ℕ} (f : Term n) :
    (Encodable.decode (pack (Encoding.encodeTerm f)) : Option (Term n)) =
      some f := by
  exact Encodable.encodek f

/-- Transfer an operation to the existing token representation of terms. -/
theorem term_primrec_of_encoded {α : Type} [Primcodable α] {n : ℕ}
    (f : α → Term n) (hf : Primrec (fun a => Encoding.encodeTerm (f a))) : Primrec f := by
  apply Primrec.encode_iff.mp
  exact pack_primrec.comp hf

theorem term_var_primrec (n : ℕ) : Primrec (@Term.var n) := by
  apply term_primrec_of_encoded
  exact Primrec.list_cons.comp (Primrec.const Encoding.Token.var)
    (encodeIndex_primrec.comp Primrec.fin_val)

theorem term_succ_primrec (n : ℕ) : Primrec (@Term.succ n) := by
  apply term_primrec_of_encoded
  exact Primrec.list_cons.comp (Primrec.const Encoding.Token.succ) (term_token_encode_primrec n)

theorem term_add_primrec (n : ℕ) : Primrec₂ (@Term.add n) := by
  apply term_primrec_of_encoded (fun p : Term n × Term n => .add p.1 p.2)
  exact Primrec.list_cons.comp (Primrec.const Encoding.Token.add)
    (Primrec.list_append.comp ((term_token_encode_primrec n).comp Primrec.fst)
      ((term_token_encode_primrec n).comp Primrec.snd))

def numeralRec (n : ℕ) (k : ℕ) : Term n :=
  Nat.rec (motive := fun _ => Term n) .zero (fun _ t => .succ t) k

theorem numeralRec_eq (n k : ℕ) : numeralRec n k = Term.numeral k := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [numeralRec, Term.numeral] using congrArg Term.succ ih

theorem numeral_primrec (n : ℕ) : Primrec (Term.numeral (n := n)) := by
  have hs : Primrec₂ (fun (_ : ℕ) (t : Term n) => Term.succ t) :=
    (term_succ_primrec n).comp Primrec.snd
  have h : Primrec (numeralRec n) := Primrec.nat_rec₁ (Term.zero : Term n) hs
  exact h.of_eq (numeralRec_eq n)

/-- Recursion is in the numeric coefficient, with the term as a parameter. -/
def scaleRec (n : ℕ) (t : Term n) (k : ℕ) : Term n :=
  Nat.rec (motive := fun _ => Term n) .zero (fun _ r => .add r t) k

theorem scaleRec_eq (n : ℕ) (t : Term n) (k : ℕ) : scaleRec n t k = Term.scale k t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Term.add (scaleRec n t k) t = Term.add (Term.scale k t) t
    exact congrArg (fun r : Term n => Term.add r t) ih

theorem scaleRec_primrec (n : ℕ) : Primrec₂ (scaleRec n) := by
  have hs : Primrec₂ (fun (t : Term n) (p : ℕ × Term n) => Term.add p.2 t) :=
    (term_add_primrec n).comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  exact Primrec.nat_rec (Primrec.const (Term.zero : Term n)) hs

theorem scale_primrec (n : ℕ) : Primrec₂ (Term.scale (n := n)) := by
  have h : Primrec (fun p : ℕ × Term n => scaleRec n p.2 p.1) :=
    (scaleRec_primrec n).comp Primrec.snd Primrec.fst
  exact h.of_eq (fun p => scaleRec_eq n p.2 p.1)

theorem numeral_computable (n : ℕ) : Computable (Term.numeral (n := n)) :=
  (numeral_primrec n).to_comp

theorem scale_computable (n : ℕ) : Computable₂ (Term.scale (n := n)) :=
  (scale_primrec n).to_comp

/-- Coefficient arithmetic is meta-level arithmetic, not a new object-language symbol. -/
def residueCheck (p : ℕ × ℕ × ℕ) : Bool :=
  if p.2.1 % p.1 = p.2.2 % p.1 then true else false

theorem residueCheck_primrec : Primrec residueCheck := by
  have hl : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1 % p.1) :=
    Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) Primrec.fst
  have hr : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2 % p.1) :=
    Primrec.nat_mod.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  exact Primrec.ite (Primrec.eq.comp hl hr) (Primrec.const true) (Primrec.const false)

theorem residueCheck_correct (k a b : ℕ) : residueCheck (k, a, b) = true ↔ Cong k a b := by
  simp [residueCheck, Cong]

/-- Data-only representations of the existing eliminator records. -/
def linearEquiv (n : ℕ) : Paper.Linear n ≃ (ℕ × Term n) where
  toFun a := (a.coefficient, a.rest)
  invFun p := ⟨p.1, p.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by cases p; rfl

instance linearPrimcodable (n : ℕ) : Primcodable (Paper.Linear n) :=
  Primcodable.ofEquiv (ℕ × Term n) (linearEquiv n)

theorem linear_fields_primrec (n : ℕ) : Primrec (linearEquiv n) := Primrec.of_equiv

theorem linear_mk_primrec (n : ℕ) :
    Primrec₂ (fun k t => (⟨k, t⟩ : Paper.Linear n)) :=
  Primrec.of_equiv_symm (e := linearEquiv n)

theorem linear_coefficient_primrec (n : ℕ) : Primrec (@Paper.Linear.coefficient n) :=
  Primrec.fst.comp (linear_fields_primrec n)

theorem linear_rest_primrec (n : ℕ) : Primrec (@Paper.Linear.rest n) :=
  Primrec.snd.comp (linear_fields_primrec n)

theorem linear_plusOne_primrec (n : ℕ) : Primrec (@Paper.Linear.plusOne n) :=
  (linear_mk_primrec n).comp (linear_coefficient_primrec n)
    ((term_succ_primrec n).comp (linear_rest_primrec n))

theorem linear_specializeTerm_primrec (n : ℕ) : Primrec₂ (@Paper.Linear.specializeTerm n) :=
  (term_add_primrec n).comp
    ((scale_primrec n).comp ((linear_coefficient_primrec n).comp Primrec.fst)
      ((numeral_primrec n).comp Primrec.snd))
    ((linear_rest_primrec n).comp Primrec.fst)

abbrev PositiveCoefficient := {k : ℕ // 0 < k}

instance positiveCoefficientPrimcodable : Primcodable PositiveCoefficient :=
  Primcodable.subtype (Primrec.nat_lt.comp (Primrec.const 0) Primrec.id)

theorem positiveCoefficient_value_primrec : Primrec (fun k : PositiveCoefficient => k.val) :=
  Primrec.subtype_val

def weightedBoundEquiv (n : ℕ) :
    Paper.WeightedBound n ≃ (Bool × PositiveCoefficient × Term n × Term n) where
  toFun b := (b.lower, ⟨b.coefficient, b.positive⟩, b.left, b.right)
  invFun p := ⟨p.1, p.2.1.val, p.2.1.property, p.2.2.1, p.2.2.2⟩
  left_inv b := by cases b; rfl
  right_inv p := by rcases p with ⟨lo, ⟨k, hk⟩, l, r⟩; rfl

instance weightedBoundPrimcodable (n : ℕ) : Primcodable (Paper.WeightedBound n) :=
  Primcodable.ofEquiv (Bool × PositiveCoefficient × Term n × Term n) (weightedBoundEquiv n)

theorem weightedBound_fields_primrec (n : ℕ) : Primrec (weightedBoundEquiv n) := Primrec.of_equiv

theorem weightedBound_lower_primrec (n : ℕ) : Primrec (@Paper.WeightedBound.lower n) :=
  Primrec.fst.comp (weightedBound_fields_primrec n)

theorem weightedBound_coefficient_primrec (n : ℕ) : Primrec (@Paper.WeightedBound.coefficient n) :=
  positiveCoefficient_value_primrec.comp
    ((Primrec.fst.comp Primrec.snd).comp (weightedBound_fields_primrec n))

theorem weightedBound_left_primrec (n : ℕ) : Primrec (@Paper.WeightedBound.left n) :=
  (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp (weightedBound_fields_primrec n)

theorem weightedBound_right_primrec (n : ℕ) : Primrec (@Paper.WeightedBound.right n) :=
  (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp (weightedBound_fields_primrec n)

def unitBoundEquiv (n : ℕ) : Paper.UnitBound n ≃ (Bool × Term n × Term n) where
  toFun b := (b.lower, b.left, b.right)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv b := by cases b; rfl
  right_inv p := by rcases p with ⟨lo, l, r⟩; rfl

instance unitBoundPrimcodable (n : ℕ) : Primcodable (Paper.UnitBound n) :=
  Primcodable.ofEquiv (Bool × Term n × Term n) (unitBoundEquiv n)

theorem unitBound_fields_primrec (n : ℕ) : Primrec (unitBoundEquiv n) := Primrec.of_equiv

theorem unitBound_mk_primrec (n : ℕ) :
    Primrec (fun p : Bool × Term n × Term n => (⟨p.1, p.2.1, p.2.2⟩ : Paper.UnitBound n)) :=
  Primrec.of_equiv_symm (e := unitBoundEquiv n)

theorem unitBound_lower_primrec (n : ℕ) : Primrec (@Paper.UnitBound.lower n) :=
  Primrec.fst.comp (unitBound_fields_primrec n)

theorem unitBound_left_primrec (n : ℕ) : Primrec (@Paper.UnitBound.left n) :=
  (Primrec.fst.comp Primrec.snd).comp (unitBound_fields_primrec n)

theorem unitBound_right_primrec (n : ℕ) : Primrec (@Paper.UnitBound.right n) :=
  (Primrec.snd.comp Primrec.snd).comp (unitBound_fields_primrec n)

/-- The actual scaling function, including its natural-number division. -/
theorem scaleBound_primrec (n : ℕ) : Primrec₂ (@Paper.scaleBound n) := by
  have hq : Primrec (fun p : ℕ × Paper.WeightedBound n => p.1 / p.2.coefficient) :=
    Primrec.nat_div.comp Primrec.fst ((weightedBound_coefficient_primrec n).comp Primrec.snd)
  have hl : Primrec (fun p : ℕ × Paper.WeightedBound n => Term.scale (p.1 / p.2.coefficient) p.2.left) :=
    (scale_primrec n).comp hq ((weightedBound_left_primrec n).comp Primrec.snd)
  have hr : Primrec (fun p : ℕ × Paper.WeightedBound n => Term.scale (p.1 / p.2.coefficient) p.2.right) :=
    (scale_primrec n).comp hq ((weightedBound_right_primrec n).comp Primrec.snd)
  exact (unitBound_mk_primrec n).comp
    (((weightedBound_lower_primrec n).comp Primrec.snd).pair (hl.pair hr))

def coefficientProductFold (n : ℕ) (bs : List (Paper.WeightedBound n)) : ℕ :=
  bs.foldr (fun b acc => b.coefficient * acc) 1

theorem coefficientProductFold_eq (n : ℕ) (bs : List (Paper.WeightedBound n)) :
    coefficientProductFold n bs = Paper.coefficientProduct bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simpa [coefficientProductFold, Paper.coefficientProduct] using congrArg (fun k => b.coefficient * k) ih

theorem coefficientProduct_primrec (n : ℕ) : Primrec (@Paper.coefficientProduct n) := by
  have hs : Primrec₂ (fun (_ : List (Paper.WeightedBound n)) (p : Paper.WeightedBound n × ℕ) =>
      p.1.coefficient * p.2) :=
    Primrec.nat_mul.comp
      ((weightedBound_coefficient_primrec n).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have h : Primrec (coefficientProductFold n) :=
    Primrec.list_foldr Primrec.id (Primrec.const 1) hs
  exact h.of_eq (coefficientProductFold_eq n)

def anchorEquiv (n : ℕ) : Paper.Anchor n ≃ (Term n × Term n) where
  toFun a := (a.left, a.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by cases p; rfl

instance anchorPrimcodable (n : ℕ) : Primcodable (Paper.Anchor n) :=
  Primcodable.ofEquiv (Term n × Term n) (anchorEquiv n)

theorem anchor_fields_primrec (n : ℕ) : Primrec (anchorEquiv n) := Primrec.of_equiv

theorem anchor_mk_primrec (n : ℕ) : Primrec₂ (fun l r => (⟨l, r⟩ : Paper.Anchor n)) :=
  Primrec.of_equiv_symm (e := anchorEquiv n)

theorem anchor_left_primrec (n : ℕ) : Primrec (@Paper.Anchor.left n) :=
  Primrec.fst.comp (anchor_fields_primrec n)

theorem anchor_right_primrec (n : ℕ) : Primrec (@Paper.Anchor.right n) :=
  Primrec.snd.comp (anchor_fields_primrec n)

theorem candidateTerm_primrec (n : ℕ) : Primrec₂ (@Paper.candidateTerm n) :=
  (term_add_primrec n).comp ((anchor_left_primrec n).comp Primrec.fst)
    ((numeral_primrec n).comp (Primrec.succ.comp Primrec.snd))

theorem scaleBound_computable (n : ℕ) : Computable₂ (@Paper.scaleBound n) :=
  (scaleBound_primrec n).to_comp

theorem coefficientProduct_computable (n : ℕ) : Computable (@Paper.coefficientProduct n) :=
  (coefficientProduct_primrec n).to_comp

theorem candidateTerm_computable (n : ℕ) : Computable₂ (@Paper.candidateTerm n) :=
  (candidateTerm_primrec n).to_comp

end YuTong.Presburger.ComputabilityFoundation
