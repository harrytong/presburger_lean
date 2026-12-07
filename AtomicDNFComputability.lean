module

public import LinearizationComputability

/-!
Computable representations of atoms, QF formulas, guards, and clauses;
computability of comparison normalization, clause conjunction, and atomDNF.
 Full toDNF recursion remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation

def qfTagAllowed (t : Encoding.Token) : Bool :=
  if t = .imp then false else if t = .iff then false
  else if t = .ex then false else if t = .all then false else true

def qfTags (code : TermTokens) : Bool :=
  code.foldr (fun t b => qfTagAllowed t && b) true

theorem qfTagAllowed_primrec : Primrec qfTagAllowed := by
  exact Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const Encoding.Token.imp)) (Primrec.const false)
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const Encoding.Token.iff)) (Primrec.const false)
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const Encoding.Token.ex)) (Primrec.const false)
        (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const Encoding.Token.all))
          (Primrec.const false) (Primrec.const true))))

theorem boolAnd_primrec : Primrec₂ Bool.and := by
  have h : Primrec (fun p : Bool × Bool => if p.1 = true then p.2 else false) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) Primrec.snd (Primrec.const false)
  exact Primrec.of_eq h (fun p => by cases p with | mk a b => cases a <;> rfl)

theorem qfTags_primrec : Primrec qfTags := by
  have hs : Primrec₂ (fun (_ : TermTokens) (p : Encoding.Token × Bool) => qfTagAllowed p.1 && p.2) :=
    boolAnd_primrec.comp (qfTagAllowed_primrec.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const true) hs

theorem qfTags_append (a b : TermTokens) : qfTags (a ++ b) = (qfTags a && qfTags b) := by
  induction a with
  | nil => rfl
  | cons t a ih => simpa [qfTags, Bool.and_assoc] using congrArg (fun v => qfTagAllowed t && v) ih

theorem qfTags_index (k : ℕ) : qfTags (Encoding.encodeIndex k) = true := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [qfTags, qfTagAllowed, Encoding.encodeIndex] using ih

theorem qfTags_term {n : ℕ} (t : Term n) : qfTags (Encoding.encodeTerm t) = true := by
  induction t with
  | zero => rfl
  | var i =>
    change qfTags (Encoding.encodeIndex i.val) = true
    exact qfTags_index i.val
  | succ t ih => simpa [Encoding.encodeTerm, qfTags, qfTagAllowed] using ih
  | add s t hs ht =>
    change qfTags (Encoding.encodeTerm s ++ Encoding.encodeTerm t) = true
    rw [qfTags_append, hs, ht]
    rfl

theorem qfTags_atom {n : ℕ} (a : Atom n) : qfTags (CoreTranslation.encodeAtom a) = true := by
  cases a with
  | eq s t =>
    change qfTags (Encoding.encodeTerm s ++ Encoding.encodeTerm t) = true
    rw [qfTags_append, qfTags_term, qfTags_term]
    rfl
  | lt s t =>
    change qfTags (Encoding.encodeTerm s ++ Encoding.encodeTerm t) = true
    rw [qfTags_append, qfTags_term, qfTags_term]
    rfl
  | cong k hk s t =>
    change qfTags ((Encoding.encodeIndex k ++ Encoding.encodeTerm s) ++ Encoding.encodeTerm t) = true
    rw [qfTags_append, qfTags_append, qfTags_index, qfTags_term, qfTags_term]
    rfl

def qfToCore {n : ℕ} : QF n → Formula n
  | .atom a => .atom a
  | .top => .top
  | .bot => .bot
  | .neg p => .neg (qfToCore p)
  | .conj p q => .conj (qfToCore p) (qfToCore q)
  | .disj p q => .disj (qfToCore p) (qfToCore q)

def coreToQF : {n : ℕ} → Formula n → QF n
  | _, .atom a => .atom a
  | _, .top => .top
  | _, .bot => .bot
  | _, .neg p => .neg (coreToQF p)
  | _, .conj p q => .conj (coreToQF p) (coreToQF q)
  | _, .disj p q => .disj (coreToQF p) (coreToQF q)
  | _, .imp _ _ => .bot
  | _, .iff _ _ => .bot
  | _, .ex _ => .bot
  | _, .all _ => .bot

def QFCore {n : ℕ} (f : Formula n) : Prop := qfTags (CoreTranslation.encodeCore f) = true

instance qfCoreDecidable (n : ℕ) (f : Formula n) : Decidable (QFCore f) :=
  inferInstanceAs (Decidable (qfTags (CoreTranslation.encodeCore f) = true))

theorem QFCore_primrec (n : ℕ) : PrimrecPred (@QFCore n) :=
  Primrec.eq.comp (qfTags_primrec.comp (core_token_encode_primrec n)) (Primrec.const true)

instance qfCorePrimcodable (n : ℕ) : Primcodable {f : Formula n // QFCore f} :=
  Primcodable.subtype (QFCore_primrec n)

theorem qfToCore_valid {n : ℕ} (q : QF n) : QFCore (qfToCore q) := by
  induction q with
  | atom a => exact qfTags_atom a
  | top => rfl
  | bot => rfl
  | neg p ih => exact ih
  | conj p q hp hq =>
    change qfTags (CoreTranslation.encodeCore (qfToCore p) ++ CoreTranslation.encodeCore (qfToCore q)) = true
    rw [qfTags_append, hp, hq]
    rfl
  | disj p q hp hq =>
    change qfTags (CoreTranslation.encodeCore (qfToCore p) ++ CoreTranslation.encodeCore (qfToCore q)) = true
    rw [qfTags_append, hp, hq]
    rfl

theorem coreToQF_qfToCore {n : ℕ} (q : QF n) : coreToQF (qfToCore q) = q := by
  induction q <;> simp_all [qfToCore, coreToQF]

theorem qfToCore_coreToQF {n : ℕ} (f : Formula n) (h : QFCore f) : qfToCore (coreToQF f) = f := by
  induction f with
  | atom a => rfl
  | top => rfl
  | bot => rfl
  | neg p ih => exact congrArg Formula.neg (ih h)
  | conj p q hp hq =>
    change qfTags (CoreTranslation.encodeCore p ++ CoreTranslation.encodeCore q) = true at h
    rw [qfTags_append] at h
    have hh : QFCore p ∧ QFCore q := by
      simpa only [QFCore, Bool.and_eq_true] using h
    exact congrArg₂ Formula.conj (hp hh.1) (hq hh.2)
  | disj p q hp hq =>
    change qfTags (CoreTranslation.encodeCore p ++ CoreTranslation.encodeCore q) = true at h
    rw [qfTags_append] at h
    have hh : QFCore p ∧ QFCore q := by
      simpa only [QFCore, Bool.and_eq_true] using h
    exact congrArg₂ Formula.disj (hp hh.1) (hq hh.2)
  | imp p q hp hq => simp [QFCore, CoreTranslation.encodeCore, qfTags, qfTagAllowed] at h
  | iff p q hp hq => simp [QFCore, CoreTranslation.encodeCore, qfTags, qfTagAllowed] at h
  | ex p hp => simp [QFCore, CoreTranslation.encodeCore, qfTags, qfTagAllowed] at h
  | all p hp => simp [QFCore, CoreTranslation.encodeCore, qfTags, qfTagAllowed] at h

def qfEquiv (n : ℕ) : QF n ≃ {f : Formula n // QFCore f} where
  toFun q := ⟨qfToCore q, qfToCore_valid q⟩
  invFun f := coreToQF f.val
  left_inv := coreToQF_qfToCore
  right_inv f := Subtype.ext (qfToCore_coreToQF f.val f.property)

instance qfPrimcodable (n : ℕ) : Primcodable (QF n) :=
  Primcodable.ofEquiv {f : Formula n // QFCore f} (qfEquiv n)

theorem qf_encode_eq {n : ℕ} (q : QF n) :
    Encodable.encode q = pack (CoreTranslation.encodeCore (qfToCore q)) := rfl

theorem qfToCore_primrec (n : ℕ) : Primrec (@qfToCore n) := by
  have he : Primrec (qfEquiv n) := Primrec.of_equiv
  exact Primrec.subtype_val.comp he

theorem qf_primrec_of_tokens {α : Type} [Primcodable α] {n : ℕ}
    (f : α → QF n) (h : Primrec (fun a => CoreTranslation.encodeCore (qfToCore (f a)))) : Primrec f := by
  apply Primrec.encode_iff.mp
  exact pack_primrec.comp h

abbrev AtomFields (n : ℕ) := (Term n × Term n) ⊕ ((Term n × Term n) ⊕ (PositiveCoefficient × Term n × Term n))

def atomEquiv (n : ℕ) : Atom n ≃ AtomFields n where
  toFun a := match a with
    | .eq s t => .inl (s, t)
    | .lt s t => .inr (.inl (s, t))
    | .cong k hk s t => .inr (.inr (⟨k, hk⟩, s, t))
  invFun a := match a with
    | .inl (s, t) => .eq s t
    | .inr (.inl (s, t)) => .lt s t
    | .inr (.inr (k, s, t)) => .cong k.val k.property s t
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with ⟨s,t⟩ | (⟨s,t⟩ | ⟨⟨k,hk⟩,s,t⟩) <;> rfl

instance atomPrimcodable (n : ℕ) : Primcodable (Atom n) := Primcodable.ofEquiv (AtomFields n) (atomEquiv n)

theorem atom_fields_primrec (n : ℕ) : Primrec (atomEquiv n) := Primrec.of_equiv

theorem atom_fromFields_primrec (n : ℕ) : Primrec (atomEquiv n).symm := Primrec.of_equiv_symm

/-- Small API wrappers keep sum composition explicit. -/
theorem sumLeft_primrec {α β : Type} [Primcodable α] [Primcodable β] : Primrec (@Sum.inl α β) := by
  exact Primrec.sumInl

theorem sumRight_primrec {α β : Type} [Primcodable α] [Primcodable β] : Primrec (@Sum.inr α β) := by
  exact Primrec.sumInr

theorem sumCase_primrec {α β γ δ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]
    (f : α → β ⊕ γ) (g : α → β → δ) (h : α → γ → δ)
    (hf : Primrec f) (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec (fun a : α => Sum.casesOn (motive := fun _ => δ) (f a) (g a) (h a)) := by
  exact Primrec.sumCasesOn hf hg hh

theorem atom_eq_primrec (n : ℕ) : Primrec₂ (@Atom.eq n) :=
  (atom_fromFields_primrec n).comp sumLeft_primrec

theorem atom_lt_primrec (n : ℕ) : Primrec₂ (@Atom.lt n) :=
  (atom_fromFields_primrec n).comp (sumRight_primrec.comp sumLeft_primrec)

theorem atom_cong_primrec (n : ℕ) :
    Primrec (fun p : PositiveCoefficient × Term n × Term n => Atom.cong p.1.val p.1.property p.2.1 p.2.2) :=
  (atom_fromFields_primrec n).comp (sumRight_primrec.comp sumRight_primrec)

def atomFieldsTokens (n : ℕ) : AtomFields n → TermTokens
  | .inl (s, t) => .eq :: (Encoding.encodeTerm s ++ Encoding.encodeTerm t)
  | .inr (.inl (s, t)) => .indexStep :: .eq :: (Encoding.encodeTerm s ++ Encoding.encodeTerm t)
  | .inr (.inr (k, s, t)) => .indexStep :: .var ::
      (Encoding.encodeIndex k.val ++ Encoding.encodeTerm s ++ Encoding.encodeTerm t)

theorem atomFieldsTokens_primrec (n : ℕ) : Primrec (atomFieldsTokens n) := by
  have he : Primrec (fun p : Term n × Term n =>
      Encoding.Token.eq :: (Encoding.encodeTerm p.1 ++ Encoding.encodeTerm p.2)) :=
    Primrec.list_cons.comp (Primrec.const Encoding.Token.eq)
      (Primrec.list_append.comp ((term_token_encode_primrec n).comp Primrec.fst)
        ((term_token_encode_primrec n).comp Primrec.snd))
  have hl : Primrec (fun p : Term n × Term n =>
      Encoding.Token.indexStep :: .eq :: (Encoding.encodeTerm p.1 ++ Encoding.encodeTerm p.2)) :=
    Primrec.list_cons.comp (Primrec.const Encoding.Token.indexStep) he
  have hc : Primrec (fun p : PositiveCoefficient × Term n × Term n =>
      Encoding.Token.indexStep :: .var ::
        (Encoding.encodeIndex p.1.val ++ Encoding.encodeTerm p.2.1 ++ Encoding.encodeTerm p.2.2)) :=
    Primrec.list_cons.comp (Primrec.const Encoding.Token.indexStep)
      (Primrec.list_cons.comp (Primrec.const Encoding.Token.var)
        (Primrec.list_append.comp
          (Primrec.list_append.comp (encodeIndex_primrec.comp (positiveCoefficient_value_primrec.comp Primrec.fst))
            ((term_token_encode_primrec n).comp (Primrec.fst.comp Primrec.snd)))
          ((term_token_encode_primrec n).comp (Primrec.snd.comp Primrec.snd))))
  have hr : Primrec (fun p : (Term n × Term n) ⊕ (PositiveCoefficient × Term n × Term n) =>
      Sum.casesOn (motive := fun _ => TermTokens) p
        (fun v => Encoding.Token.indexStep :: .eq :: (Encoding.encodeTerm v.1 ++ Encoding.encodeTerm v.2))
        (fun v => Encoding.Token.indexStep :: .var ::
          (Encoding.encodeIndex v.1.val ++ Encoding.encodeTerm v.2.1 ++ Encoding.encodeTerm v.2.2))) :=
    sumCase_primrec _ _ _ Primrec.id (hl.comp Primrec.snd) (hc.comp Primrec.snd)
  have h : Primrec (fun p : AtomFields n =>
      Sum.casesOn (motive := fun _ => TermTokens) p
        (fun v => Encoding.Token.eq :: (Encoding.encodeTerm v.1 ++ Encoding.encodeTerm v.2))
        (fun v => Sum.casesOn (motive := fun _ => TermTokens) v
          (fun w => Encoding.Token.indexStep :: .eq :: (Encoding.encodeTerm w.1 ++ Encoding.encodeTerm w.2))
          (fun w => Encoding.Token.indexStep :: .var ::
            (Encoding.encodeIndex w.1.val ++ Encoding.encodeTerm w.2.1 ++ Encoding.encodeTerm w.2.2)))) :=
    sumCase_primrec _ _ _ Primrec.id (he.comp Primrec.snd) (hr.comp Primrec.snd)
  exact Primrec.of_eq h (fun p => by
    rcases p with ⟨s, t⟩ | (⟨s, t⟩ | ⟨k, s, t⟩) <;> rfl)

theorem atom_token_encode_primrec (n : ℕ) : Primrec (@CoreTranslation.encodeAtom n) := by
  have h := (atomFieldsTokens_primrec n).comp (atom_fields_primrec n)
  exact Primrec.of_eq h (fun a => by cases a <;> rfl)

theorem qf_atom_primrec (n : ℕ) : Primrec (@QF.atom n) :=
  qf_primrec_of_tokens _ (atom_token_encode_primrec n)

theorem qf_neg_primrec (n : ℕ) : Primrec (@QF.neg n) := by
  apply qf_primrec_of_tokens
  exact Primrec.list_cons.comp (Primrec.const Encoding.Token.neg)
    ((core_token_encode_primrec n).comp (qfToCore_primrec n))

theorem qf_conj_primrec (n : ℕ) : Primrec₂ (@QF.conj n) := by
  apply qf_primrec_of_tokens
  have he := (core_token_encode_primrec n).comp (qfToCore_primrec n)
  exact Primrec.list_cons.comp (Primrec.const Encoding.Token.conj)
    (Primrec.list_append.comp (he.comp Primrec.fst) (he.comp Primrec.snd))

theorem qf_disj_primrec (n : ℕ) : Primrec₂ (@QF.disj n) := by
  apply qf_primrec_of_tokens
  have he := (core_token_encode_primrec n).comp (qfToCore_primrec n)
  exact Primrec.list_cons.comp (Primrec.const Encoding.Token.disj)
    (Primrec.list_append.comp (he.comp Primrec.fst) (he.comp Primrec.snd))

abbrev GuardFields (n : ℕ) := QF n ⊕ (PositiveCoefficient × Paper.Linear n × Paper.Linear n × Bool)

def guardEquiv (n : ℕ) : Paper.Guard n ≃ GuardFields n where
  toFun g := match g with
    | .test q => .inl q
    | .residue k hk a b neg => .inr (⟨k, hk⟩, a, b, neg)
  invFun g := match g with
    | .inl q => .test q
    | .inr (k, a, b, neg) => .residue k.val k.property a b neg
  left_inv g := by cases g <;> rfl
  right_inv g := by rcases g with q | ⟨⟨k,hk⟩,a,b,neg⟩ <;> rfl

instance guardPrimcodable (n : ℕ) : Primcodable (Paper.Guard n) :=
  Primcodable.ofEquiv (GuardFields n) (guardEquiv n)

theorem guard_fields_primrec (n : ℕ) : Primrec (guardEquiv n) := Primrec.of_equiv

theorem guard_fromFields_primrec (n : ℕ) : Primrec (guardEquiv n).symm := Primrec.of_equiv_symm

theorem guard_test_primrec (n : ℕ) : Primrec (@Paper.Guard.test n) :=
  (guard_fromFields_primrec n).comp sumLeft_primrec

theorem guard_residue_primrec (n : ℕ) :
    Primrec (fun p : PositiveCoefficient × Paper.Linear n × Paper.Linear n × Bool =>
      Paper.Guard.residue p.1.val p.1.property p.2.1 p.2.2.1 p.2.2.2) :=
  (guard_fromFields_primrec n).comp sumRight_primrec

def clauseEquiv (n : ℕ) : Paper.Clause n ≃ (List (Paper.Guard n) × List (Paper.WeightedBound n)) where
  toFun c := (c.guards, c.bounds)
  invFun p := ⟨p.1, p.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by cases p; rfl

instance clausePrimcodable (n : ℕ) : Primcodable (Paper.Clause n) :=
  Primcodable.ofEquiv (List (Paper.Guard n) × List (Paper.WeightedBound n)) (clauseEquiv n)

theorem clause_fields_primrec (n : ℕ) : Primrec (clauseEquiv n) := Primrec.of_equiv

theorem clause_mk_primrec (n : ℕ) : Primrec₂ (@Paper.Clause.mk n) :=
  Primrec.of_equiv_symm (e := clauseEquiv n)

theorem clause_guards_primrec (n : ℕ) : Primrec (@Paper.Clause.guards n) :=
  Primrec.fst.comp (clause_fields_primrec n)

theorem clause_bounds_primrec (n : ℕ) : Primrec (@Paper.Clause.bounds n) :=
  Primrec.snd.comp (clause_fields_primrec n)

theorem clause_merge_primrec (n : ℕ) : Primrec₂ (@Paper.Clause.merge n) :=
  (clause_mk_primrec n).comp
    (Primrec.list_append.comp ((clause_guards_primrec n).comp Primrec.fst)
      ((clause_guards_primrec n).comp Primrec.snd))
    (Primrec.list_append.comp ((clause_bounds_primrec n).comp Primrec.fst)
      ((clause_bounds_primrec n).comp Primrec.snd))

def andDNFFold (n : ℕ) (cs ds : List (Paper.Clause n)) : List (Paper.Clause n) :=
  cs.foldr (fun c acc => ds.map (fun d => c.merge d) ++ acc) []

theorem andDNFFold_eq (n : ℕ) (cs ds : List (Paper.Clause n)) :
    andDNFFold n cs ds = Paper.andDNF cs ds := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simpa [andDNFFold, Paper.andDNF] using
      congrArg (fun acc => ds.map (fun d => c.merge d) ++ acc) ih

theorem andDNF_primrec (n : ℕ) : Primrec₂ (@Paper.andDNF n) := by
  have hm : Primrec (fun p : (List (Paper.Clause n) × List (Paper.Clause n)) ×
      (Paper.Clause n × List (Paper.Clause n)) => p.1.2.map (fun d => p.2.1.merge d)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      ((clause_merge_primrec n).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hs : Primrec₂ (fun (p : List (Paper.Clause n) × List (Paper.Clause n))
      (v : Paper.Clause n × List (Paper.Clause n)) => p.2.map (fun d => v.1.merge d) ++ v.2) :=
    Primrec.list_append.comp hm (Primrec.snd.comp Primrec.snd)
  have h : Primrec₂ (andDNFFold n) := Primrec.list_foldr Primrec.fst (Primrec.const []) hs
  exact Primrec.of_eq h (fun p => andDNFFold_eq n p.1 p.2)

/-- A total positive coefficient. On a strict-increase branch this is b - a. -/
def positiveGap (a b : ℕ) : PositiveCoefficient := ⟨(b - a - 1) + 1, by omega⟩

theorem positiveGap_value (a b : ℕ) (h : a < b) : (positiveGap a b).val = b - a := by
  dsimp [positiveGap]
  omega

theorem positiveGap_primrec : Primrec₂ positiveGap := by
  apply Primrec.subtype_val_iff.mp
  exact Primrec.nat_add.comp
    (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1))
    (Primrec.const 1)

theorem weightedBound_fromFields_primrec (n : ℕ) : Primrec (weightedBoundEquiv n).symm :=
  Primrec.of_equiv_symm

def lessData (n : ℕ) (a b : Paper.Linear n) : Paper.Clause n :=
  if a.coefficient = b.coefficient then
    ⟨[.test (.atom (.lt a.rest b.rest))], []⟩
  else if a.coefficient < b.coefficient then
    ⟨[], [(weightedBoundEquiv n).symm (true, positiveGap a.coefficient b.coefficient, a.rest, b.rest)]⟩
  else
    ⟨[], [(weightedBoundEquiv n).symm (false, positiveGap b.coefficient a.coefficient, a.rest, b.rest)]⟩

theorem lessData_eq (n : ℕ) (a b : Paper.Linear n) : lessData n a b = Paper.less a b := by
  by_cases heq : a.coefficient = b.coefficient
  · simp [lessData, Paper.less, heq]
  · by_cases hlt : a.coefficient < b.coefficient
    · have hg := positiveGap_value a.coefficient b.coefficient hlt
      simp [lessData, Paper.less, heq, hlt, weightedBoundEquiv, hg]
    · have hgt : b.coefficient < a.coefficient := by omega
      have hg := positiveGap_value b.coefficient a.coefficient hgt
      simp [lessData, Paper.less, heq, hlt, weightedBoundEquiv, hg]

theorem less_primrec (n : ℕ) : Primrec₂ (@Paper.less n) := by
  have ha : Primrec (fun p : Paper.Linear n × Paper.Linear n => p.1.coefficient) :=
    (linear_coefficient_primrec n).comp Primrec.fst
  have hb : Primrec (fun p : Paper.Linear n × Paper.Linear n => p.2.coefficient) :=
    (linear_coefficient_primrec n).comp Primrec.snd
  have hr : Primrec (fun p : Paper.Linear n × Paper.Linear n => (p.1.rest, p.2.rest)) :=
    ((linear_rest_primrec n).comp Primrec.fst).pair ((linear_rest_primrec n).comp Primrec.snd)
  have ht : Primrec (fun p : Paper.Linear n × Paper.Linear n =>
      (⟨[Paper.Guard.test (.atom (.lt p.1.rest p.2.rest))], []⟩ : Paper.Clause n)) :=
    (clause_mk_primrec n).comp
      (Primrec.list_cons.comp ((guard_test_primrec n).comp ((qf_atom_primrec n).comp
        (Primrec.comp (atom_lt_primrec n) hr))) (Primrec.const [])) (Primrec.const [])
  have hl : Primrec (fun p : Paper.Linear n × Paper.Linear n =>
      (⟨[], [(weightedBoundEquiv n).symm
        (true, positiveGap p.1.coefficient p.2.coefficient, p.1.rest, p.2.rest)]⟩ : Paper.Clause n)) :=
    (clause_mk_primrec n).comp (Primrec.const [])
      (Primrec.list_cons.comp ((weightedBound_fromFields_primrec n).comp
        ((Primrec.const true).pair ((positiveGap_primrec.comp ha hb).pair hr))) (Primrec.const []))
  have hu : Primrec (fun p : Paper.Linear n × Paper.Linear n =>
      (⟨[], [(weightedBoundEquiv n).symm
        (false, positiveGap p.2.coefficient p.1.coefficient, p.1.rest, p.2.rest)]⟩ : Paper.Clause n)) :=
    (clause_mk_primrec n).comp (Primrec.const [])
      (Primrec.list_cons.comp ((weightedBound_fromFields_primrec n).comp
        ((Primrec.const false).pair ((positiveGap_primrec.comp hb ha).pair hr))) (Primrec.const []))
  have h : Primrec₂ (lessData n) :=
    Primrec.ite (Primrec.eq.comp ha hb) ht (Primrec.ite (Primrec.nat_lt.comp ha hb) hl hu)
  exact Primrec.of_eq h (fun p => lessData_eq n p.1 p.2)

/-- Equality atoms, including their negations, use the existing ordered list
of clauses; the equality case retains both upper comparisons. -/
theorem atomDNF_eq_primrec (n : ℕ) :
    Primrec (fun p : (Term (n + 1) × Term (n + 1)) × Bool =>
      Paper.atomDNF (Atom.eq p.1.1 p.1.2) p.2) := by
  have ha : Primrec (fun p : (Term (n + 1) × Term (n + 1)) × Bool => Paper.linearize p.1.1) :=
    (linearize_primrec n).comp (Primrec.fst.comp Primrec.fst)
  have hb : Primrec (fun p : (Term (n + 1) × Term (n + 1)) × Bool => Paper.linearize p.1.2) :=
    (linearize_primrec n).comp (Primrec.snd.comp Primrec.fst)
  have hn : Primrec (fun p : (Term (n + 1) × Term (n + 1)) × Bool =>
      [Paper.less (Paper.linearize p.1.1) (Paper.linearize p.1.2),
       Paper.less (Paper.linearize p.1.2) (Paper.linearize p.1.1)]) :=
    Primrec.list_cons.comp ((less_primrec n).comp ha hb)
      (Primrec.list_cons.comp ((less_primrec n).comp hb ha) (Primrec.const []))
  have hp : Primrec (fun p : (Term (n + 1) × Term (n + 1)) × Bool =>
      Paper.andDNF [Paper.less (Paper.linearize p.1.1) (Paper.linearize p.1.2).plusOne]
        [Paper.less (Paper.linearize p.1.2) (Paper.linearize p.1.1).plusOne]) :=
    (andDNF_primrec n).comp
      (Primrec.list_cons.comp ((less_primrec n).comp ha ((linear_plusOne_primrec n).comp hb)) (Primrec.const []))
      (Primrec.list_cons.comp ((less_primrec n).comp hb ((linear_plusOne_primrec n).comp ha)) (Primrec.const []))
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true)) hn hp

theorem atomDNF_lt_primrec (n : ℕ) :
    Primrec (fun p : (Term (n + 1) × Term (n + 1)) × Bool =>
      Paper.atomDNF (Atom.lt p.1.1 p.1.2) p.2) := by
  have ha : Primrec (fun p : (Term (n + 1) × Term (n + 1)) × Bool => Paper.linearize p.1.1) :=
    (linearize_primrec n).comp (Primrec.fst.comp Primrec.fst)
  have hb : Primrec (fun p : (Term (n + 1) × Term (n + 1)) × Bool => Paper.linearize p.1.2) :=
    (linearize_primrec n).comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
    (Primrec.list_cons.comp ((less_primrec n).comp hb ((linear_plusOne_primrec n).comp ha)) (Primrec.const []))
    (Primrec.list_cons.comp ((less_primrec n).comp ha hb) (Primrec.const []))

theorem atomDNF_cong_primrec (n : ℕ) :
    Primrec (fun p : (PositiveCoefficient × Term (n + 1) × Term (n + 1)) × Bool =>
      Paper.atomDNF (Atom.cong p.1.1.val p.1.1.property p.1.2.1 p.1.2.2) p.2) := by
  have hg : Primrec (fun p : (PositiveCoefficient × Term (n + 1) × Term (n + 1)) × Bool =>
      Paper.Guard.residue p.1.1.val p.1.1.property
        (Paper.linearize p.1.2.1) (Paper.linearize p.1.2.2) p.2) :=
    (guard_residue_primrec n).comp
      ((Primrec.fst.comp Primrec.fst).pair
        (((linearize_primrec n).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
          (((linearize_primrec n).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)))
  exact Primrec.list_cons.comp
    ((clause_mk_primrec n).comp (Primrec.list_cons.comp hg (Primrec.const [])) (Primrec.const []))
    (Primrec.const [])

def atomDNFFields (n : ℕ) (a : AtomFields (n + 1)) (neg : Bool) : List (Paper.Clause n) :=
  match a with
  | .inl (s, t) => Paper.atomDNF (.eq s t) neg
  | .inr (.inl (s, t)) => Paper.atomDNF (.lt s t) neg
  | .inr (.inr (k, s, t)) => Paper.atomDNF (.cong k.val k.property s t) neg

theorem atomDNFFields_primrec (n : ℕ) : Primrec₂ (atomDNFFields n) := by
  have hr : Primrec (fun p : ((Term (n + 1) × Term (n + 1)) ⊕
      (PositiveCoefficient × Term (n + 1) × Term (n + 1))) × Bool =>
      Sum.casesOn (motive := fun _ => List (Paper.Clause n)) p.1 (fun t => Paper.atomDNF (.lt t.1 t.2) p.2)
        (fun t => Paper.atomDNF (.cong t.1.val t.1.property t.2.1 t.2.2) p.2)) :=
    sumCase_primrec _ _ _ Primrec.fst
      ((atomDNF_lt_primrec n).comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))
      ((atomDNF_cong_primrec n).comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))
  have h : Primrec (fun p : AtomFields (n + 1) × Bool =>
      Sum.casesOn (motive := fun _ => List (Paper.Clause n)) p.1
        (fun t => Paper.atomDNF (.eq t.1 t.2) p.2)
        (fun v => Sum.casesOn (motive := fun _ => List (Paper.Clause n)) v
          (fun t => Paper.atomDNF (.lt t.1 t.2) p.2)
          (fun t => Paper.atomDNF (.cong t.1.val t.1.property t.2.1 t.2.2) p.2))) :=
    sumCase_primrec _ _ _ Primrec.fst
      ((atomDNF_eq_primrec n).comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))
      (hr.comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))
  exact Primrec.of_eq h (fun p => by
    rcases p with ⟨a, neg⟩
    rcases a with ⟨s, t⟩ | (⟨s, t⟩ | ⟨k, s, t⟩) <;> rfl)

theorem atomDNFFields_eq (n : ℕ) (a : Atom (n + 1)) (neg : Bool) :
    atomDNFFields n (atomEquiv (n + 1) a) neg = Paper.atomDNF a neg := by
  cases a <;> rfl

/-- This is a theorem about Paper.atomDNF itself, with the negation flag
as an input. The field-based dispatcher agrees exactly, including list order. -/
theorem atomDNF_primrec (n : ℕ) : Primrec₂ (@Paper.atomDNF n) := by
  have h : Primrec (fun p : Atom (n + 1) × Bool =>
      atomDNFFields n (atomEquiv (n + 1) p.1) p.2) :=
    (atomDNFFields_primrec n).comp ((atom_fields_primrec (n + 1)).comp Primrec.fst) Primrec.snd
  exact Primrec.of_eq h (fun p => atomDNFFields_eq n p.1 p.2)

theorem atomDNF_computable (n : ℕ) :
    Computable (fun p : Atom (n + 1) × Bool => Paper.atomDNF p.1 p.2) :=
  (atomDNF_primrec n).to_comp

/-- Semantic correctness is inherited from the existing checked algorithm. -/
theorem atomDNF_computable_correct {n : ℕ} (a : Atom (n + 1)) (neg : Bool)
    (x : ℕ) (ρ : Env n) :
    Paper.evalDNF (Paper.atomDNF a neg) x ρ ↔
      if neg then ¬ a.eval (push x ρ) else a.eval (push x ρ) :=
  Paper.atomDNF_correct a neg x ρ

end YuTong.Presburger.ComputabilityFoundation
