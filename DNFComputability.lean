module

public import AtomicDNFComputability

/-!
Primitive recursiveness of the unchanged Paper.toDNF function.
A finite suffix table evaluates both polarities of an encoded QF formula.
Exact agreement with Paper.toDNF transfers computability to the existing code.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

namespace YuTong.Presburger.ComputabilityFoundation

abbrev DNFValue (n : ℕ) := List (Paper.Clause n) × List (Paper.Clause n)

/-- Parse one term using sufficient, input-derived fuel, then recover its
already justified typed representation. -/
def dnfReadTerm (n : ℕ) (code : TermTokens) : Option (Term n × TermTokens) :=
  (parseTermTokens (code.length + 1) n code).bind
    (fun p => (decodeTerm n p.1).map (fun t => (t, p.2)))

theorem dnfReadTerm_primrec (n : ℕ) : Primrec (dnfReadTerm n) := by
  have hp : Primrec (fun code : TermTokens => parseTermTokens (code.length + 1) n code) :=
    parseTermTokens_uniform_primrec.comp ((Primrec.succ.comp Primrec.list_length).pair
      ((Primrec.const n).pair Primrec.id))
  have hg : Primrec (fun p : TermTokenPair => (decodeTerm n p.1).map (fun t => (t, p.2))) :=
    Primrec.option_map ((term_token_decode_primrec n).comp Primrec.fst)
      (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))
  exact Primrec.option_bind hp (hg.comp Primrec.snd)

theorem dnfReadTerm_encode {n : ℕ} (t : Term n) (rest : TermTokens) :
    dnfReadTerm n (Encoding.encodeTerm t ++ rest) = some (t, rest) := by
  have hf : Encoding.termSize t ≤ (Encoding.encodeTerm t ++ rest).length + 1 := by
    have ht := Encoding.termSize_le_length t
    simp only [List.length_append]
    omega
  unfold dnfReadTerm
  rw [parseTermTokens_encode t _ rest hf]
  change (decodeTerm n (Encoding.encodeTerm t)).map (fun u => (u, rest)) = some (t, rest)
  rw [decodeTerm_encode]
  rfl

def dnfReadTerms (n : ℕ) (code : TermTokens) : Option (Term n × Term n) :=
  (dnfReadTerm n code).bind (fun p => (dnfReadTerm n p.2).map (fun q => (p.1, q.1)))

theorem dnfReadTerms_primrec (n : ℕ) : Primrec (dnfReadTerms n) := by
  have hg : Primrec (fun p : Term n × TermTokens =>
      (dnfReadTerm n p.2).map (fun q => (p.1, q.1))) :=
    Primrec.option_map ((dnfReadTerm_primrec n).comp Primrec.snd)
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd))
  exact Primrec.option_bind (dnfReadTerm_primrec n) (hg.comp Primrec.snd)

theorem dnfReadTerms_encode {n : ℕ} (s t : Term n) (rest : TermTokens) :
    dnfReadTerms n (Encoding.encodeTerm s ++ Encoding.encodeTerm t ++ rest) = some (s, t) := by
  unfold dnfReadTerms
  rw [List.append_assoc, dnfReadTerm_encode]
  change (dnfReadTerm n (Encoding.encodeTerm t ++ rest)).map (fun q => (s, q.1)) = some (s, t)
  rw [dnfReadTerm_encode]
  rfl

/-- Skip a single core formula, retaining its input suffix. -/
def dnfSkipCore (n : ℕ) (code : TermTokens) : Option TermTokens :=
  (parseCoreTokens (code.length + 1) n code).map Prod.snd

theorem dnfSkipCore_primrec (n : ℕ) : Primrec (dnfSkipCore n) := by
  have hp : Primrec (fun code : TermTokens => parseCoreTokens (code.length + 1) n code) :=
    parseCoreTokens_uniform_primrec.comp ((Primrec.succ.comp Primrec.list_length).pair
      ((Primrec.const n).pair Primrec.id))
  exact (Primrec.option_map₁ (Primrec.snd : Primrec (fun p : TermTokenPair => p.2))).comp hp

theorem dnfSkipCore_encode {n : ℕ} (f : Formula n) (rest : TermTokens) :
    dnfSkipCore n (CoreTranslation.encodeCore f ++ rest) = some rest := by
  have hf : CoreTranslation.coreSize f ≤ (CoreTranslation.encodeCore f ++ rest).length + 1 := by
    have ht := CoreTranslation.coreSize_le_length f
    simp only [List.length_append]
    omega
  unfold dnfSkipCore
  rw [parseCoreTokens_correct, CoreTranslation.parseCore_encode f _ rest hf]
  rfl

theorem dnfSkipCore_suffix (n : ℕ) (code rest : TermTokens)
    (h : dnfSkipCore n code = some rest) : TokenSuffix rest code := by
  unfold dnfSkipCore at h
  cases hp : parseCoreTokens (code.length + 1) n code with
  | none => simp [hp] at h
  | some p =>
    have hr : p.2 = rest := by simpa [hp] using h
    rw [← hr]
    exact parseCoreTokens_suffix _ n code p.1 p.2 hp

def dnfAtom {n : ℕ} (a : Atom (n + 1)) : DNFValue n :=
  (Paper.atomDNF a false, Paper.atomDNF a true)

theorem dnfAtom_primrec (n : ℕ) : Primrec (@dnfAtom n) :=
  ((atomDNF_primrec n).comp Primrec.id (Primrec.const false)).pair
    ((atomDNF_primrec n).comp Primrec.id (Primrec.const true))

def dnfEq (n : ℕ) (code : TermTokens) : DNFValue n :=
  Option.casesOn (motive := fun _ => DNFValue n) (dnfReadTerms (n + 1) code) ([], [])
    (fun p => dnfAtom (.eq p.1 p.2))

def dnfLt (n : ℕ) (code : TermTokens) : DNFValue n :=
  Option.casesOn (motive := fun _ => DNFValue n) (dnfReadTerms (n + 1) code) ([], [])
    (fun p => dnfAtom (.lt p.1 p.2))

theorem dnfEq_primrec (n : ℕ) : Primrec (dnfEq n) := by
  have hg : Primrec (fun p : Term (n + 1) × Term (n + 1) => dnfAtom (Atom.eq p.1 p.2)) :=
    (dnfAtom_primrec n).comp (atom_eq_primrec (n + 1))
  exact Primrec.option_casesOn (dnfReadTerms_primrec (n + 1)) (Primrec.const ([], [])) (hg.comp Primrec.snd)

theorem dnfLt_primrec (n : ℕ) : Primrec (dnfLt n) := by
  have hg : Primrec (fun p : Term (n + 1) × Term (n + 1) => dnfAtom (Atom.lt p.1 p.2)) :=
    (dnfAtom_primrec n).comp (atom_lt_primrec (n + 1))
  exact Primrec.option_casesOn (dnfReadTerms_primrec (n + 1)) (Primrec.const ([], [])) (hg.comp Primrec.snd)

def dnfCongTerms (n : ℕ) (k : PositiveCoefficient) (code : TermTokens) : DNFValue n :=
  Option.casesOn (motive := fun _ => DNFValue n) (dnfReadTerms (n + 1) code) ([], [])
    (fun p => dnfAtom (.cong k.val k.property p.1 p.2))

theorem dnfCongTerms_primrec (n : ℕ) : Primrec₂ (dnfCongTerms n) := by
  have hg : Primrec₂ (fun (a : PositiveCoefficient × TermTokens)
      (p : Term (n + 1) × Term (n + 1)) => dnfAtom (Atom.cong a.1.val a.1.property p.1 p.2)) :=
    (dnfAtom_primrec n).comp ((atom_cong_primrec (n + 1)).comp
      ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  exact Primrec.option_casesOn ((dnfReadTerms_primrec (n + 1)).comp Primrec.snd)
    (Primrec.const ([], [])) hg

def dnfCongIndex (n : ℕ) (p : IndexPair) : DNFValue n :=
  if 0 < p.1 then dnfCongTerms n (positiveGap 0 p.1) p.2 else ([], [])

def dnfCong (n : ℕ) (code : TermTokens) : DNFValue n :=
  Option.casesOn (motive := fun _ => DNFValue n) (Encoding.readIndex code) ([], []) (dnfCongIndex n)

theorem dnfCongIndex_primrec (n : ℕ) : Primrec (dnfCongIndex n) :=
  Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst)
    ((dnfCongTerms_primrec n).comp (positiveGap_primrec.comp (Primrec.const 0) Primrec.fst) Primrec.snd)
    (Primrec.const ([], []))

theorem dnfCong_primrec (n : ℕ) : Primrec (dnfCong n) :=
  Primrec.option_casesOn readIndex_primrec (Primrec.const ([], [])) ((dnfCongIndex_primrec n).comp Primrec.snd)

theorem dnfEq_encode {n : ℕ} (s t : Term (n + 1)) (rest : TermTokens) :
    dnfEq n (Encoding.encodeTerm s ++ Encoding.encodeTerm t ++ rest) = dnfAtom (.eq s t) := by
  unfold dnfEq
  rw [dnfReadTerms_encode]

theorem dnfLt_encode {n : ℕ} (s t : Term (n + 1)) (rest : TermTokens) :
    dnfLt n (Encoding.encodeTerm s ++ Encoding.encodeTerm t ++ rest) = dnfAtom (.lt s t) := by
  unfold dnfLt
  rw [dnfReadTerms_encode]

theorem dnfCong_encode {n : ℕ} (k : ℕ) (hk : 0 < k) (s t : Term (n + 1)) (rest : TermTokens) :
    dnfCong n (Encoding.encodeIndex k ++ Encoding.encodeTerm s ++ Encoding.encodeTerm t ++ rest) =
      dnfAtom (.cong k hk s t) := by
  have hg : positiveGap 0 k = (⟨k, hk⟩ : PositiveCoefficient) := by
    apply Subtype.ext
    simpa using positiveGap_value 0 k hk
  simp only [List.append_assoc]
  unfold dnfCong
  rw [Encoding.readIndex_encode]
  change dnfCongIndex n (k, Encoding.encodeTerm s ++ (Encoding.encodeTerm t ++ rest)) = _
  simp only [dnfCongIndex, hk, ite_true, hg]
  unfold dnfCongTerms
  rw [← List.append_assoc, dnfReadTerms_encode]

def dnfTrue (n : ℕ) : DNFValue n := ([⟨[], []⟩], [])
def dnfFalse (n : ℕ) : DNFValue n := ([], [⟨[], []⟩])

def dnfConj {n : ℕ} (p q : DNFValue n) : DNFValue n :=
  (Paper.andDNF p.1 q.1, p.2 ++ q.2)

def dnfDisj {n : ℕ} (p q : DNFValue n) : DNFValue n :=
  (p.1 ++ q.1, Paper.andDNF p.2 q.2)

theorem dnfConj_primrec (n : ℕ) : Primrec₂ (@dnfConj n) :=
  ((andDNF_primrec n).comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem dnfDisj_primrec (n : ℕ) : Primrec₂ (@dnfDisj n) :=
  (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    ((andDNF_primrec n).comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

def dnfCombine {n : ℕ} (isConj : Bool) (p q : DNFValue n) : DNFValue n :=
  if isConj then dnfConj p q else dnfDisj p q

theorem dnfCombine_primrec (n : ℕ) (isConj : Bool) : Primrec₂ (@dnfCombine n isConj) := by
  cases isConj
  · exact dnfDisj_primrec n
  · exact dnfConj_primrec n

def dnfBinary (n : ℕ) (rec : TermTokens → DNFValue n) (isConj : Bool) (code : TermTokens) : DNFValue n :=
  Option.casesOn (motive := fun _ => DNFValue n) (dnfSkipCore (n + 1) code) ([], [])
    (fun rest => dnfCombine isConj (rec code) (rec rest))

theorem dnfBinary_parameterized_primrec (n : ℕ) (isConj : Bool) {α : Type} [Primcodable α]
    (rec : α → TermTokens → DNFValue n) (hr : Primrec₂ rec) :
    Primrec₂ (fun a code => dnfBinary n (rec a) isConj code) := by
  have hg : Primrec₂ (fun (a : α × TermTokens) rest => dnfCombine isConj (rec a.1 a.2) (rec a.1 rest)) :=
    (dnfCombine_primrec n isConj).comp (Primrec.comp hr Primrec.fst)
      (hr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_casesOn ((dnfSkipCore_primrec (n + 1)).comp Primrec.snd) (Primrec.const ([], [])) hg

def dnfEscapeHead (n : ℕ) (p : Encoding.Token × TermTokens) : DNFValue n :=
  if p.1 = .zero then dnfTrue n else if p.1 = .succ then dnfFalse n
  else if p.1 = .eq then dnfLt n p.2 else if p.1 = .var then dnfCong n p.2 else ([], [])

def dnfEscape (n : ℕ) (code : TermTokens) : DNFValue n :=
  List.casesOn code ([], []) (fun t tail => dnfEscapeHead n (t, tail))

theorem dnfEscapeHead_primrec (n : ℕ) : Primrec (dnfEscapeHead n) :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.zero)) (Primrec.const (dnfTrue n))
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.succ)) (Primrec.const (dnfFalse n))
      (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.eq)) ((dnfLt_primrec n).comp Primrec.snd)
        (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.var))
          ((dnfCong_primrec n).comp Primrec.snd) (Primrec.const ([], [])))))

theorem dnfEscape_primrec (n : ℕ) : Primrec (dnfEscape n) :=
  Primrec.list_casesOn Primrec.id (Primrec.const ([], [])) ((dnfEscapeHead_primrec n).comp Primrec.snd)

def dnfHeadStep (n : ℕ) (rec : TermTokens → DNFValue n) (p : Encoding.Token × TermTokens) : DNFValue n :=
  if p.1 = .eq then dnfEq n p.2
  else if p.1 = .indexStep then dnfEscape n p.2
  else if p.1 = .neg then ((rec p.2).2, (rec p.2).1)
  else if p.1 = .conj then dnfBinary n rec true p.2
  else if p.1 = .disj then dnfBinary n rec false p.2
  else ([], [])

def dnfStep (n : ℕ) (rec : TermTokens → DNFValue n) (code : TermTokens) : DNFValue n :=
  List.casesOn code ([], []) (fun t tail => dnfHeadStep n rec (t, tail))

def dnfApprox (n : ℕ) : ℕ → TermTokens → DNFValue n
  | 0, _ => ([], [])
  | fuel + 1, code => dnfStep n (dnfApprox n fuel) code

theorem dnfHeadStep_parameterized_primrec (n : ℕ) {α : Type} [Primcodable α]
    (rec : α → TermTokens → DNFValue n) (hr : Primrec₂ rec) :
    Primrec₂ (fun a p => dnfHeadStep n (rec a) p) := by
  have ht : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hn : Primrec (fun p : α × (Encoding.Token × TermTokens) =>
      ((rec p.1 p.2.2).2, (rec p.1 p.2.2).1)) :=
    (Primrec.snd.comp (hr.comp Primrec.fst hc)).pair (Primrec.fst.comp (hr.comp Primrec.fst hc))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.eq)) ((dnfEq_primrec n).comp hc)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.indexStep)) ((dnfEscape_primrec n).comp hc)
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.neg)) hn
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.conj))
          ((dnfBinary_parameterized_primrec n true rec hr).comp Primrec.fst hc)
          (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.disj))
            ((dnfBinary_parameterized_primrec n false rec hr).comp Primrec.fst hc) (Primrec.const ([], []))))))

theorem dnfStep_parameterized_primrec (n : ℕ) {α : Type} [Primcodable α]
    (rec : α → TermTokens → DNFValue n) (hr : Primrec₂ rec) :
    Primrec₂ (fun a code => dnfStep n (rec a) code) :=
  Primrec.list_casesOn Primrec.snd (Primrec.const ([], []))
    ((dnfHeadStep_parameterized_primrec n rec hr).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

/-- The two entries are the existing algorithm at false and true polarity. -/
def dnfExpected {n : ℕ} (q : QF (n + 1)) : DNFValue n :=
  (Paper.toDNF q false, Paper.toDNF q true)

theorem dnfStep_atom (n : ℕ) (rec : TermTokens → DNFValue n) (a : Atom (n + 1)) (rest : TermTokens) :
    dnfStep n rec (CoreTranslation.encodeAtom a ++ rest) = dnfAtom a := by
  cases a with
  | eq s t =>
    change dnfEq n ((Encoding.encodeTerm s ++ Encoding.encodeTerm t) ++ rest) = _
    exact dnfEq_encode s t rest
  | lt s t =>
    change dnfLt n ((Encoding.encodeTerm s ++ Encoding.encodeTerm t) ++ rest) = _
    exact dnfLt_encode s t rest
  | cong k hk s t =>
    change dnfCong n (((Encoding.encodeIndex k ++ Encoding.encodeTerm s) ++ Encoding.encodeTerm t) ++ rest) = _
    exact dnfCong_encode k hk s t rest

theorem dnfStep_conj (n : ℕ) (rec : TermTokens → DNFValue n)
    (p q : QF (n + 1)) (rest : TermTokens) :
    dnfStep n rec (CoreTranslation.encodeCore (qfToCore (.conj p q)) ++ rest) =
      dnfConj (rec (CoreTranslation.encodeCore (qfToCore p) ++ (CoreTranslation.encodeCore (qfToCore q) ++ rest)))
        (rec (CoreTranslation.encodeCore (qfToCore q) ++ rest)) := by
  change dnfBinary n rec true ((CoreTranslation.encodeCore (qfToCore p) ++ CoreTranslation.encodeCore (qfToCore q)) ++ rest) = _
  rw [List.append_assoc]
  unfold dnfBinary
  rw [dnfSkipCore_encode]
  rfl

theorem dnfStep_disj (n : ℕ) (rec : TermTokens → DNFValue n)
    (p q : QF (n + 1)) (rest : TermTokens) :
    dnfStep n rec (CoreTranslation.encodeCore (qfToCore (.disj p q)) ++ rest) =
      dnfDisj (rec (CoreTranslation.encodeCore (qfToCore p) ++ (CoreTranslation.encodeCore (qfToCore q) ++ rest)))
        (rec (CoreTranslation.encodeCore (qfToCore q) ++ rest)) := by
  change dnfBinary n rec false ((CoreTranslation.encodeCore (qfToCore p) ++ CoreTranslation.encodeCore (qfToCore q)) ++ rest) = _
  rw [List.append_assoc]
  unfold dnfBinary
  rw [dnfSkipCore_encode]
  rfl

theorem qfCoreSize_pos {n : ℕ} (q : QF n) : 0 < CoreTranslation.coreSize (qfToCore q) := by
  cases q with
  | atom a => cases a <;> simp only [qfToCore, CoreTranslation.coreSize, CoreTranslation.atomSize] <;> omega
  | top => exact Nat.zero_lt_one
  | bot => exact Nat.zero_lt_one
  | neg p => simp only [qfToCore, CoreTranslation.coreSize]; omega
  | conj p q => simp only [qfToCore, CoreTranslation.coreSize]; omega
  | disj p q => simp only [qfToCore, CoreTranslation.coreSize]; omega

/-- No well-formedness assumption is imposed on trailing tokens. The result
for the first encoded formula does not depend on its trailing suffix. -/
theorem dnfApprox_encode (n fuel : ℕ) (q : QF (n + 1)) (rest : TermTokens)
    (hf : CoreTranslation.coreSize (qfToCore q) ≤ fuel) :
    dnfApprox n fuel (CoreTranslation.encodeCore (qfToCore q) ++ rest) = dnfExpected q := by
  induction fuel generalizing q rest with
  | zero => have hp := qfCoreSize_pos q; omega
  | succ fuel ih =>
    cases q with
    | atom a =>
      change dnfStep n (dnfApprox n fuel) (CoreTranslation.encodeAtom a ++ rest) = dnfAtom a
      exact dnfStep_atom n _ a rest
    | top => rfl
    | bot => rfl
    | neg p =>
      have hp : CoreTranslation.coreSize (qfToCore p) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      change ((dnfApprox n fuel (CoreTranslation.encodeCore (qfToCore p) ++ rest)).2,
        (dnfApprox n fuel (CoreTranslation.encodeCore (qfToCore p) ++ rest)).1) = dnfExpected (.neg p)
      rw [ih p rest hp]
      rfl
    | conj p q =>
      have hp : CoreTranslation.coreSize (qfToCore p) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      have hq : CoreTranslation.coreSize (qfToCore q) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      change dnfStep n (dnfApprox n fuel) (CoreTranslation.encodeCore (qfToCore (.conj p q)) ++ rest) = _
      rw [dnfStep_conj, ih p _ hp, ih q rest hq]
      rfl
    | disj p q =>
      have hp : CoreTranslation.coreSize (qfToCore p) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      have hq : CoreTranslation.coreSize (qfToCore q) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      change dnfStep n (dnfApprox n fuel) (CoreTranslation.encodeCore (qfToCore (.disj p q)) ++ rest) = _
      rw [dnfStep_disj, ih p _ hp, ih q rest hq]
      rfl

abbrev DNFTable (n : ℕ) := List (TermTokens × DNFValue n)

def dnfLookup (n : ℕ) (table : DNFTable n) (code : TermTokens) : DNFValue n :=
  table.foldr (fun p answer => if p.1 = code then p.2 else answer) ([], [])

theorem dnfLookup_primrec (n : ℕ) : Primrec₂ (dnfLookup n) := by
  have hs : Primrec₂ (fun (a : DNFTable n × TermTokens)
      (p : (TermTokens × DNFValue n) × DNFValue n) => if p.1.1 = a.2 then p.1.2 else p.2) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const ([], [])) hs

theorem dnfLookup_map (n : ℕ) (codes : List TermTokens) (f : TermTokens → DNFValue n)
    (code : TermTokens) (h : code ∈ codes) :
    dnfLookup n (codes.map (fun s => (s, f s))) code = f code := by
  induction codes generalizing code with
  | nil => simp at h
  | cons s codes ih =>
    by_cases hs : s = code
    · subst s
      simp [dnfLookup]
    · have hc : code ∈ codes := by
        rcases List.mem_cons.mp h with he | hm
        · exact False.elim (hs he.symm)
        · exact hm
      simpa [dnfLookup, hs] using ih code hc

def dnfTableUpdate (n : ℕ) (root : TermTokens) (table : DNFTable n) : DNFTable n :=
  (tokenSuffixes root).map (fun code => (code, dnfStep n (dnfLookup n table) code))

theorem dnfTableUpdate_primrec (n : ℕ) : Primrec₂ (dnfTableUpdate n) := by
  have hl : Primrec₂ (fun (a : TermTokens × DNFTable n) code => dnfLookup n a.2 code) :=
    (dnfLookup_primrec n).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hs := dnfStep_parameterized_primrec n (fun (a : TermTokens × DNFTable n) code => dnfLookup n a.2 code) hl
  exact Primrec.list_map (tokenSuffixes_primrec.comp Primrec.fst) (Primrec.snd.pair hs)

def dnfTable (n fuel : ℕ) (root : TermTokens) : DNFTable n :=
  Nat.rec (motive := fun _ => DNFTable n) [] (fun _ table => dnfTableUpdate n root table) fuel

theorem dnfTable_primrec (n : ℕ) : Primrec₂ (fun root fuel => dnfTable n fuel root) := by
  have hs : Primrec₂ (fun (root : TermTokens) (r : ℕ × DNFTable n) => dnfTableUpdate n root r.2) :=
    (dnfTableUpdate_primrec n).comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec (Primrec.const ([] : DNFTable n)) hs

theorem dnfBinary_ext (n : ℕ) (isConj : Bool) (f g : TermTokens → DNFValue n)
    (root code : TermTokens) (hcode : TokenSuffix code root)
    (h : ∀ s, TokenSuffix s root → f s = g s) :
    dnfBinary n f isConj code = dnfBinary n g isConj code := by
  unfold dnfBinary
  cases hp : dnfSkipCore (n + 1) code with
  | none => rfl
  | some rest =>
    have hr : TokenSuffix rest root := tokenSuffix_trans (dnfSkipCore_suffix (n + 1) code rest hp) hcode
    change dnfCombine isConj (f code) (f rest) = dnfCombine isConj (g code) (g rest)
    rw [h code hcode, h rest hr]

theorem dnfStep_ext (n : ℕ) (f g : TermTokens → DNFValue n)
    (root code : TermTokens) (hcode : TokenSuffix code root)
    (h : ∀ s, TokenSuffix s root → f s = g s) :
    dnfStep n f code = dnfStep n g code := by
  cases code with
  | nil => rfl
  | cons tag tail =>
    have ht : TokenSuffix tail root := tokenSuffix_trans (tokenSuffix_tail tag tail) hcode
    cases tag with
    | neg =>
      change ((f tail).2, (f tail).1) = ((g tail).2, (g tail).1)
      rw [h tail ht]
    | conj => exact dnfBinary_ext n true f g root tail ht h
    | disj => exact dnfBinary_ext n false f g root tail ht h
    | zero | var | indexStep | indexEnd | succ | add | eq | imp | iff | ex | all => rfl

theorem dnfTable_correct (n fuel : ℕ) (root code : TermTokens) (hcode : TokenSuffix code root) :
    dnfLookup n (dnfTable n fuel root) code = dnfApprox n fuel code := by
  induction fuel generalizing code with
  | zero => rfl
  | succ fuel ih =>
    change dnfLookup n (dnfTableUpdate n root (dnfTable n fuel root)) code = _
    unfold dnfTableUpdate
    rw [dnfLookup_map n _ _ code (tokenSuffixes_complete hcode)]
    exact dnfStep_ext n (dnfLookup n (dnfTable n fuel root)) (dnfApprox n fuel)
      root code hcode (fun s hs => ih s hs)

def dnfUniform (n : ℕ) (p : ℕ × TermTokens) : DNFValue n :=
  dnfLookup n (dnfTable n p.1 p.2) p.2

theorem dnfUniform_primrec (n : ℕ) : Primrec (dnfUniform n) :=
  (dnfLookup_primrec n).comp ((dnfTable_primrec n).comp Primrec.snd Primrec.fst) Primrec.snd

theorem dnfUniform_correct (n : ℕ) (p : ℕ × TermTokens) : dnfUniform n p = dnfApprox n p.1 p.2 :=
  dnfTable_correct n p.1 p.2 p.2 (tokenSuffix_refl p.2)

theorem dnfApprox_primrec (n : ℕ) : Primrec₂ (dnfApprox n) :=
  Primrec.of_eq (dnfUniform_primrec n) (dnfUniform_correct n)

/-- The fuel is computed from the formula's encoding. No externally supplied
bound or computability hypothesis is used in the final theorem. -/
def dnfFromQF {n : ℕ} (q : QF (n + 1)) : DNFValue n :=
  let code := CoreTranslation.encodeCore (qfToCore q)
  dnfApprox n (code.length + 1) code

theorem dnfFromQF_primrec (n : ℕ) : Primrec (@dnfFromQF n) := by
  have he : Primrec (fun q : QF (n + 1) => CoreTranslation.encodeCore (qfToCore q)) :=
    (core_token_encode_primrec (n + 1)).comp (qfToCore_primrec (n + 1))
  exact (dnfApprox_primrec n).comp (Primrec.succ.comp (Primrec.list_length.comp he)) he

theorem dnfFromQF_correct {n : ℕ} (q : QF (n + 1)) : dnfFromQF q = dnfExpected q := by
  have hf : CoreTranslation.coreSize (qfToCore q) ≤ (CoreTranslation.encodeCore (qfToCore q)).length + 1 :=
    Nat.le_trans (CoreTranslation.coreSize_le_length (qfToCore q)) (Nat.le_succ _)
  have h := dnfApprox_encode n _ q [] hf
  simpa only [dnfFromQF, List.append_nil] using h

theorem toDNF_pair_primrec (n : ℕ) : Primrec (@dnfExpected n) :=
  Primrec.of_eq (dnfFromQF_primrec n) dnfFromQF_correct

/-- Primitive recursive in the formula and negation flag, for each fixed scope. -/
theorem toDNF_primrec (n : ℕ) : Primrec₂ (@Paper.toDNF n) := by
  have h : Primrec (fun p : QF (n + 1) × Bool =>
      if p.2 = true then (dnfExpected p.1).2 else (dnfExpected p.1).1) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
      (Primrec.snd.comp ((toDNF_pair_primrec n).comp Primrec.fst))
      (Primrec.fst.comp ((toDNF_pair_primrec n).comp Primrec.fst))
  exact Primrec.of_eq h (fun p => by rcases p with ⟨q, neg⟩; cases neg <;> rfl)

theorem toDNF_computable (n : ℕ) :
    Computable (fun p : QF (n + 1) × Bool => Paper.toDNF p.1 p.2) :=
  (toDNF_primrec n).to_comp

theorem toDNF_computable_correct {n : ℕ} (q : QF (n + 1)) (neg : Bool) (x : ℕ) (ρ : Env n) :
    Paper.evalDNF (Paper.toDNF q neg) x ρ ↔
      if neg then ¬ q.eval (push x ρ) else q.eval (push x ρ) :=
  Paper.toDNF_correct q neg x ρ

end YuTong.Presburger.ComputabilityFoundation
