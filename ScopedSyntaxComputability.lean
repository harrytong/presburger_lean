module

public import CanonicalSyntaxComputability

/-!
Representation bridge for Original.Syntax n.
The numeric encoding is exactly pack (Encoding.encodeFormula f).
The Primcodable obligation is proved using the already verified canonical
token decoder; it does not assume computability of syntax or truth checking.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace YuTong.Presburger.ComputabilityFoundation

/-- First supply a round-tripping encoding, with no computability assumption. -/
instance syntaxEncodable (n : ℕ) : Encodable (Original.Syntax n) where
  encode f := pack (Encoding.encodeFormula f)
  decode number := (unpack number).bind (Encoding.decode n)
  encodek f := by simp [unpack_pack, Encoding.decode_encode]

/-- The same numeric decoding operation, with token-valued output. -/
def syntaxDecodeTokenNumber (n number : ℕ) : Option TermTokens :=
  (unpack number).bind (canonicalDecodeTokens n)

theorem syntaxDecodeTokenNumber_primrec : Primrec₂ syntaxDecodeTokenNumber := by
  have ho : Primrec (fun p : ℕ × ℕ => unpack p.2) := unpack_primrec.comp Primrec.snd
  have hg : Primrec₂ (fun (p : ℕ × ℕ) code => canonicalDecodeTokens p.1 code) :=
    canonicalDecodeTokens_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind ho hg

/-- Compare both round-trip computations before introducing Primcodable syntax. -/
theorem syntax_roundtrip_encoding (n number : ℕ) :
    Encodable.encode (Encodable.decode number : Option (Original.Syntax n)) =
      Encodable.encode (syntaxDecodeTokenNumber n number) := by
  change Encodable.encode ((unpack number).bind (Encoding.decode n)) =
    Encodable.encode ((unpack number).bind (canonicalDecodeTokens n))
  cases hu : unpack number with
  | none => rfl
  | some code =>
    change Encodable.encode (Encoding.decode n code) =
      Encodable.encode (canonicalDecodeTokens n code)
    rw [canonicalDecodeTokens_eq_decode]
    cases Encoding.decode n code <;> rfl

/-- The required numeric round-trip is primitive recursive without using a
Primcodable instance for syntax. Its output is encoded optional token data. -/
theorem syntax_roundtrip_nat_primrec (n : ℕ) :
    Nat.Primrec (fun number =>
      Encodable.encode (Encodable.decode number : Option (Original.Syntax n))) := by
  have ht : Primrec (fun number : ℕ => Encodable.encode (syntaxDecodeTokenNumber n number)) :=
    Primrec.encode.comp (syntaxDecodeTokenNumber_primrec.comp (Primrec.const n) Primrec.id)
  apply Primrec.nat_iff.mp
  exact ht.of_eq (fun number => (syntax_roundtrip_encoding n number).symm)

/-- This extends the exact same encoding; its substantive obligation is proved above. -/
instance syntaxPrimcodable (n : ℕ) : Primcodable (Original.Syntax n) where
  toEncodable := syntaxEncodable n
  prim := syntax_roundtrip_nat_primrec n

theorem syntax_encode_eq_existing {n : ℕ} (f : Original.Syntax n) :
    Encodable.encode f = pack (Encoding.encodeFormula f) := rfl

theorem syntax_decode_eq_existing (n number : ℕ) :
    (Encodable.decode number : Option (Original.Syntax n)) =
      (unpack number).bind (Encoding.decode n) := rfl

theorem syntax_numeric_encode_primrec (n : ℕ) :
    Primrec (fun f : Original.Syntax n => pack (Encoding.encodeFormula f)) :=
  Primrec.encode

theorem syntax_numeric_decode_primrec (n : ℕ) :
    Primrec (fun number : ℕ => (unpack number).bind (Encoding.decode n)) :=
  Primrec.decode

theorem syntax_token_encode_primrec (n : ℕ) :
    Primrec (Encoding.encodeFormula (n := n)) := by
  exact Primrec.encode_iff.mp (syntax_numeric_encode_primrec n)

/-- The original decoder now has a computability theorem with actual syntax output. -/
theorem syntax_token_decode_primrec (n : ℕ) : Primrec (Encoding.decode n) := by
  have h := (syntax_numeric_decode_primrec n).comp pack_primrec
  exact Primrec.of_eq h (fun code : TermTokens => by
    rw [unpack_pack]
    rfl)

theorem syntax_token_encode_computable (n : ℕ) :
    Computable (Encoding.encodeFormula (n := n)) := (syntax_token_encode_primrec n).to_comp

theorem syntax_token_decode_computable (n : ℕ) : Computable (Encoding.decode n) :=
  (syntax_token_decode_primrec n).to_comp

theorem syntax_numeric_roundtrip {n : ℕ} (f : Original.Syntax n) :
    (Encodable.decode (pack (Encoding.encodeFormula f)) : Option (Original.Syntax n)) =
      some f := by
  exact Encodable.encodek f

/-- Representation compatibility for proving operations on the syntax datatype. -/
theorem syntax_primrec_of_encoded {α : Type} [Primcodable α] {n : ℕ}
    (f : α → Original.Syntax n)
    (hf : Primrec (fun a => Encoding.encodeFormula (f a))) : Primrec f := by
  apply Primrec.encode_iff.mp
  exact pack_primrec.comp hf

theorem syntax_primrec_iff_encoded {α : Type} [Primcodable α] {n : ℕ}
    (f : α → Original.Syntax n) :
    Primrec f ↔ Primrec (fun a => Encoding.encodeFormula (f a)) := by
  constructor
  · intro hf
    exact (syntax_token_encode_primrec n).comp hf
  · exact syntax_primrec_of_encoded f

theorem syntax_neg_primrec (n : ℕ) : Primrec (@Original.Syntax.neg n) := by
  apply syntax_primrec_of_encoded
  exact Primrec.list_cons.comp (Primrec.const Encoding.Token.neg) (syntax_token_encode_primrec n)

theorem syntax_conj_primrec (n : ℕ) : Primrec₂ (@Original.Syntax.conj n) := by
  apply syntax_primrec_of_encoded (fun p : Original.Syntax n × Original.Syntax n => .conj p.1 p.2)
  exact Primrec.list_cons.comp (Primrec.const Encoding.Token.conj)
    (Primrec.list_append.comp ((syntax_token_encode_primrec n).comp Primrec.fst)
      ((syntax_token_encode_primrec n).comp Primrec.snd))

theorem syntax_disj_primrec (n : ℕ) : Primrec₂ (@Original.Syntax.disj n) := by
  apply syntax_primrec_of_encoded (fun p : Original.Syntax n × Original.Syntax n => .disj p.1 p.2)
  exact Primrec.list_cons.comp (Primrec.const Encoding.Token.disj)
    (Primrec.list_append.comp ((syntax_token_encode_primrec n).comp Primrec.fst)
      ((syntax_token_encode_primrec n).comp Primrec.snd))

theorem syntax_imp_primrec (n : ℕ) : Primrec₂ (@Original.Syntax.imp n) := by
  apply syntax_primrec_of_encoded (fun p : Original.Syntax n × Original.Syntax n => .imp p.1 p.2)
  exact Primrec.list_cons.comp (Primrec.const Encoding.Token.imp)
    (Primrec.list_append.comp ((syntax_token_encode_primrec n).comp Primrec.fst)
      ((syntax_token_encode_primrec n).comp Primrec.snd))

theorem syntax_iff_primrec (n : ℕ) : Primrec₂ (@Original.Syntax.iff n) := by
  apply syntax_primrec_of_encoded (fun p : Original.Syntax n × Original.Syntax n => .iff p.1 p.2)
  exact Primrec.list_cons.comp (Primrec.const Encoding.Token.iff)
    (Primrec.list_append.comp ((syntax_token_encode_primrec n).comp Primrec.fst)
      ((syntax_token_encode_primrec n).comp Primrec.snd))

theorem syntax_ex_primrec (n : ℕ) : Primrec (@Original.Syntax.ex n) := by
  apply syntax_primrec_of_encoded
  exact Primrec.list_cons.comp (Primrec.const Encoding.Token.ex) (syntax_token_encode_primrec (n + 1))

theorem syntax_all_primrec (n : ℕ) : Primrec (@Original.Syntax.all n) := by
  apply syntax_primrec_of_encoded
  exact Primrec.list_cons.comp (Primrec.const Encoding.Token.all) (syntax_token_encode_primrec (n + 1))

/-- Equality construction from encoded terms, with full syntax checking. -/
def syntaxEqualityFromTokens (n : ℕ) (p : TermTokens × TermTokens) : Option (Original.Syntax n) :=
  Encoding.decode n (Encoding.Token.eq :: (p.1 ++ p.2))

theorem syntaxEqualityFromTokens_primrec (n : ℕ) : Primrec (syntaxEqualityFromTokens n) := by
  exact (syntax_token_decode_primrec n).comp
    (Primrec.list_cons.comp (Primrec.const Encoding.Token.eq)
      (Primrec.list_append.comp Primrec.fst Primrec.snd))

theorem syntaxEqualityFromTokens_correct {n : ℕ} (s t : Term n) :
    syntaxEqualityFromTokens n (Encoding.encodeTerm s, Encoding.encodeTerm t) =
      some (Original.Syntax.eq s t) := by
  exact Encoding.decode_encode (Original.Syntax.eq s t)

end YuTong.Presburger.ComputabilityFoundation
