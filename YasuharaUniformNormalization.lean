module

public import YasuharaUniformLiterals
public import YasuharaNormalizationComputability

/-!
Scope-uniform full Yasuhara Step 1 on token fields. A suffix table computes
both polarities jointly in fuel, scope, and input. Original literal ordering,
Cartesian distribution and duplicate branches are preserved exactly.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaUniformNormalization

abbrev DNFValue := YasuharaUniformLiterals.DNFCode × YasuharaUniformLiterals.DNFCode

/-- Parse one term using input-derived fuel and retain its validated token fields. -/
def dnfReadTerm (n : ℕ) (code : TermTokens) : TermTokenResult := parseTermFromInput n code

theorem dnfReadTerm_primrec : Primrec₂ dnfReadTerm := parseTermFromInput_primrec

theorem dnfReadTerm_encode {n : ℕ} (t : Term n) (rest : TermTokens) :
    dnfReadTerm n (Encoding.encodeTerm t ++ rest) = some (Encoding.encodeTerm t, rest) :=
  parseTermFromInput_encode t rest

def dnfReadTerms (n : ℕ) (code : TermTokens) : Option YasuharaUniformLiterals.PairCode :=
  (dnfReadTerm n code).bind (fun p => (dnfReadTerm n p.2).map (fun q => (p.1, q.1)))

theorem dnfReadTerms_primrec : Primrec₂ dnfReadTerms := by
  have hg : Primrec₂ (fun (p : ℕ × TermTokens) (st : TermTokenPair) =>
      (dnfReadTerm p.1 st.2).map (fun q => (st.1,q.1))) :=
    Primrec.option_map (dnfReadTerm_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd))
  exact Primrec.option_bind dnfReadTerm_primrec hg

theorem dnfReadTerms_encode {n : ℕ} (s t : Term n) (rest : TermTokens) :
    dnfReadTerms n (Encoding.encodeTerm s ++ Encoding.encodeTerm t ++ rest) = some (Encoding.encodeTerm s, Encoding.encodeTerm t) := by
  unfold dnfReadTerms
  rw [List.append_assoc, dnfReadTerm_encode]
  change (dnfReadTerm n (Encoding.encodeTerm t ++ rest)).map (fun q => (Encoding.encodeTerm s, q.1)) = some (Encoding.encodeTerm s, Encoding.encodeTerm t)
  rw [dnfReadTerm_encode]
  rfl

/-- Skip a single core formula, retaining its input suffix. -/
def dnfSkipCore (n : ℕ) (code : TermTokens) : Option TermTokens :=
  (parseCoreTokens (code.length + 1) n code).map Prod.snd

theorem dnfSkipCore_primrec : Primrec₂ dnfSkipCore := by
  have hp : Primrec (fun p : ℕ × TermTokens => parseCoreTokens (p.2.length+1) p.1 p.2) :=
    parseCoreTokens_uniform_primrec.comp ((Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)).pair Primrec.id)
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

def dnfAtom (a : YasuharaUniformLiterals.AtomCode) : DNFValue :=
  (YasuharaUniformLiterals.literalCode a false, YasuharaUniformLiterals.literalCode a true)

theorem dnfAtom_primrec : Primrec dnfAtom :=
  (YasuharaUniformLiterals.literalCode_primrec.comp Primrec.id (Primrec.const false)).pair
    (YasuharaUniformLiterals.literalCode_primrec.comp Primrec.id (Primrec.const true))

def dnfEq (n : ℕ) (code : TermTokens) : DNFValue :=
  Option.casesOn (motive := fun _ => DNFValue) (dnfReadTerms n code) ([], [])
    (fun p => dnfAtom (.inl p))

def dnfLt (n : ℕ) (code : TermTokens) : DNFValue :=
  Option.casesOn (motive := fun _ => DNFValue) (dnfReadTerms n code) ([], [])
    (fun p => dnfAtom (.inr (.inl p)))

theorem dnfEq_primrec : Primrec₂ dnfEq := by
  have hg : Primrec (fun p : YasuharaUniformLiterals.PairCode => dnfAtom (Sum.inl p)) := dnfAtom_primrec.comp sumLeft_primrec
  exact Primrec.option_casesOn dnfReadTerms_primrec (Primrec.const ([],[])) (hg.comp Primrec.snd)

theorem dnfLt_primrec : Primrec₂ dnfLt := by
  have hg : Primrec (fun p : YasuharaUniformLiterals.PairCode => dnfAtom (Sum.inr (Sum.inl p))) := dnfAtom_primrec.comp (sumRight_primrec.comp sumLeft_primrec)
  exact Primrec.option_casesOn dnfReadTerms_primrec (Primrec.const ([],[])) (hg.comp Primrec.snd)

def dnfCongTerms (n : ℕ) (k : PositiveCoefficient) (code : TermTokens) : DNFValue :=
  Option.casesOn (motive := fun _ => DNFValue) (dnfReadTerms n code) ([], [])
    (fun p => dnfAtom (.inr (.inr (k,p))))

theorem dnfCongTerms_primrec : Primrec (fun p : ℕ × PositiveCoefficient × TermTokens => dnfCongTerms p.1 p.2.1 p.2.2) := by
  have hg : Primrec₂ (fun (a : ℕ × PositiveCoefficient × TermTokens) (p : YasuharaUniformLiterals.PairCode) =>
      dnfAtom (Sum.inr (Sum.inr (a.2.1,p)))) :=
    dnfAtom_primrec.comp (sumRight_primrec.comp (sumRight_primrec.comp
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))
  exact Primrec.option_casesOn (dnfReadTerms_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)) (Primrec.const ([],[])) hg

def dnfCongIndex (n : ℕ) (p : IndexPair) : DNFValue :=
  if 0 < p.1 then dnfCongTerms n (positiveGap 0 p.1) p.2 else ([], [])

def dnfCong (n : ℕ) (code : TermTokens) : DNFValue :=
  Option.casesOn (motive := fun _ => DNFValue) (Encoding.readIndex code) ([], []) (dnfCongIndex n)

theorem dnfCongIndex_primrec : Primrec₂ dnfCongIndex :=
  Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp Primrec.snd))
    (dnfCongTerms_primrec.comp (Primrec.fst.pair
      ((positiveGap_primrec.comp (Primrec.const 0) (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))))
    (Primrec.const ([],[]))

theorem dnfCong_primrec : Primrec₂ dnfCong :=
  Primrec.option_casesOn (readIndex_primrec.comp Primrec.snd) (Primrec.const ([],[]))
    (dnfCongIndex_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem dnfEq_encode {n : ℕ} (s t : Term n) (rest : TermTokens) :
    dnfEq n (Encoding.encodeTerm s ++ Encoding.encodeTerm t ++ rest) = dnfAtom (YasuharaUniformLiterals.atomCode (.eq s t)) := by
  unfold dnfEq
  rw [dnfReadTerms_encode]
  rfl

theorem dnfLt_encode {n : ℕ} (s t : Term n) (rest : TermTokens) :
    dnfLt n (Encoding.encodeTerm s ++ Encoding.encodeTerm t ++ rest) = dnfAtom (YasuharaUniformLiterals.atomCode (.lt s t)) := by
  unfold dnfLt
  rw [dnfReadTerms_encode]
  rfl

theorem dnfCong_encode {n : ℕ} (k : ℕ) (hk : 0 < k) (s t : Term n) (rest : TermTokens) :
    dnfCong n (Encoding.encodeIndex k ++ Encoding.encodeTerm s ++ Encoding.encodeTerm t ++ rest) =
      dnfAtom (YasuharaUniformLiterals.atomCode (.cong k hk s t)) := by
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
  rfl

def dnfTrue (_n : ℕ) : DNFValue := ([[]], [])
def dnfFalse (_n : ℕ) : DNFValue := ([], [[]])

def dnfConj (p q : DNFValue) : DNFValue :=
  (YasuharaUniformLiterals.distributeCode p.1 q.1, p.2 ++ q.2)

def dnfDisj (p q : DNFValue) : DNFValue :=
  (p.1 ++ q.1, YasuharaUniformLiterals.distributeCode p.2 q.2)

theorem dnfConj_primrec : Primrec₂ dnfConj :=
  (YasuharaUniformLiterals.distributeCode_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem dnfDisj_primrec : Primrec₂ dnfDisj :=
  (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (YasuharaUniformLiterals.distributeCode_primrec.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

def dnfCombine (isConj : Bool) (p q : DNFValue) : DNFValue :=
  if isConj then dnfConj p q else dnfDisj p q

theorem dnfCombine_primrec (isConj : Bool) : Primrec₂ (dnfCombine isConj) := by
  cases isConj
  · exact dnfDisj_primrec
  · exact dnfConj_primrec

def dnfBinary (n : ℕ) (rec : TermTokens → DNFValue) (isConj : Bool) (code : TermTokens) : DNFValue :=
  Option.casesOn (motive := fun _ => DNFValue) (dnfSkipCore n code) ([], [])
    (fun rest => dnfCombine isConj (rec code) (rec rest))

theorem dnfBinary_parameterized_primrec (isConj : Bool) {α : Type} [Primcodable α]
    (scope : α → ℕ) (rec : α → TermTokens → DNFValue) (hn : Primrec scope) (hr : Primrec₂ rec) :
    Primrec₂ (fun a code => dnfBinary (scope a) (rec a) isConj code) := by
  have hg : Primrec₂ (fun (a : α × TermTokens) rest => dnfCombine isConj (rec a.1 a.2) (rec a.1 rest)) :=
    (dnfCombine_primrec isConj).comp (Primrec.comp hr Primrec.fst)
      (hr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_casesOn (dnfSkipCore_primrec.comp (hn.comp Primrec.fst) Primrec.snd) (Primrec.const ([],[])) hg

def dnfEscapeHead (n : ℕ) (p : Encoding.Token × TermTokens) : DNFValue :=
  if p.1 = .zero then dnfTrue n else if p.1 = .succ then dnfFalse n
  else if p.1 = .eq then dnfLt n p.2 else if p.1 = .var then dnfCong n p.2 else ([], [])

def dnfEscape (n : ℕ) (code : TermTokens) : DNFValue :=
  List.casesOn code ([], []) (fun t tail => dnfEscapeHead n (t, tail))

theorem dnfEscapeHead_primrec : Primrec₂ dnfEscapeHead :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const Encoding.Token.zero)) (Primrec.const ([[]],[]))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const Encoding.Token.succ)) (Primrec.const ([],[[]]))
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const Encoding.Token.eq)) (dnfLt_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
        (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const Encoding.Token.var))
          (dnfCong_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)) (Primrec.const ([],[])))))

theorem dnfEscape_primrec : Primrec₂ dnfEscape :=
  Primrec.list_casesOn Primrec.snd (Primrec.const ([],[]))
    (dnfEscapeHead_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

def dnfHeadStep (n : ℕ) (rec : TermTokens → DNFValue) (p : Encoding.Token × TermTokens) : DNFValue :=
  if p.1 = .eq then dnfEq n p.2
  else if p.1 = .indexStep then dnfEscape n p.2
  else if p.1 = .neg then ((rec p.2).2, (rec p.2).1)
  else if p.1 = .conj then dnfBinary n rec true p.2
  else if p.1 = .disj then dnfBinary n rec false p.2
  else ([], [])

def dnfStep (n : ℕ) (rec : TermTokens → DNFValue) (code : TermTokens) : DNFValue :=
  List.casesOn code ([], []) (fun t tail => dnfHeadStep n rec (t, tail))

def dnfApprox (n : ℕ) : ℕ → TermTokens → DNFValue
  | 0, _ => ([], [])
  | fuel + 1, code => dnfStep n (dnfApprox n fuel) code

theorem dnfHeadStep_parameterized_primrec {α : Type} [Primcodable α]
    (scope : α → ℕ) (rec : α → TermTokens → DNFValue) (hs : Primrec scope) (hr : Primrec₂ rec) :
    Primrec₂ (fun a p => dnfHeadStep (scope a) (rec a) p) := by
  have ht : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hn : Primrec (fun p : α × (Encoding.Token × TermTokens) => ((rec p.1 p.2.2).2,(rec p.1 p.2.2).1)) :=
    (Primrec.snd.comp (hr.comp Primrec.fst hc)).pair (Primrec.fst.comp (hr.comp Primrec.fst hc))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.eq)) (dnfEq_primrec.comp (hs.comp Primrec.fst) hc)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.indexStep)) (dnfEscape_primrec.comp (hs.comp Primrec.fst) hc)
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.neg)) hn
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.conj))
          ((dnfBinary_parameterized_primrec true scope rec hs hr).comp Primrec.fst hc)
          (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.disj))
            ((dnfBinary_parameterized_primrec false scope rec hs hr).comp Primrec.fst hc) (Primrec.const ([],[]))))))

theorem dnfStep_parameterized_primrec {α : Type} [Primcodable α]
    (scope : α → ℕ) (rec : α → TermTokens → DNFValue) (hs : Primrec scope) (hr : Primrec₂ rec) :
    Primrec₂ (fun a code => dnfStep (scope a) (rec a) code) :=
  Primrec.list_casesOn Primrec.snd (Primrec.const ([],[]))
    ((dnfHeadStep_parameterized_primrec scope rec hs hr).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

def dnfExpected {n : ℕ} (q : QF n) : DNFValue :=
  (YasuharaUniformLiterals.dnfCode (Yasuhara.normalize q false), YasuharaUniformLiterals.dnfCode (Yasuhara.normalize q true))

theorem dnfCode_append {n : ℕ} (d e : Yasuhara.DNF n) : YasuharaUniformLiterals.dnfCode (d ++ e) = YasuharaUniformLiterals.dnfCode d ++ YasuharaUniformLiterals.dnfCode e := by
  simp only [YasuharaUniformLiterals.dnfCode, List.map_append]

theorem dnfExpected_conj {n : ℕ} (p q : QF n) : dnfConj (dnfExpected p) (dnfExpected q) = dnfExpected (.conj p q) := by
  apply Prod.ext
  · exact YasuharaUniformLiterals.distributeCode_exact _ _
  · exact (dnfCode_append _ _).symm

theorem dnfExpected_disj {n : ℕ} (p q : QF n) : dnfDisj (dnfExpected p) (dnfExpected q) = dnfExpected (.disj p q) := by
  apply Prod.ext
  · exact (dnfCode_append _ _).symm
  · exact YasuharaUniformLiterals.distributeCode_exact _ _

theorem dnfStep_atom (n : ℕ) (rec : TermTokens → DNFValue) (a : Atom n) (rest : TermTokens) :
    dnfStep n rec (CoreTranslation.encodeAtom a ++ rest) = dnfAtom (YasuharaUniformLiterals.atomCode a) := by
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

theorem dnfStep_conj (n : ℕ) (rec : TermTokens → DNFValue)
    (p q : QF n) (rest : TermTokens) :
    dnfStep n rec (CoreTranslation.encodeCore (qfToCore (.conj p q)) ++ rest) =
      dnfConj (rec (CoreTranslation.encodeCore (qfToCore p) ++ (CoreTranslation.encodeCore (qfToCore q) ++ rest)))
        (rec (CoreTranslation.encodeCore (qfToCore q) ++ rest)) := by
  change dnfBinary n rec true ((CoreTranslation.encodeCore (qfToCore p) ++ CoreTranslation.encodeCore (qfToCore q)) ++ rest) = _
  rw [List.append_assoc]
  unfold dnfBinary
  rw [dnfSkipCore_encode]
  rfl

theorem dnfStep_disj (n : ℕ) (rec : TermTokens → DNFValue)
    (p q : QF n) (rest : TermTokens) :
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
theorem dnfApprox_encode (n fuel : ℕ) (q : QF n) (rest : TermTokens)
    (hf : CoreTranslation.coreSize (qfToCore q) ≤ fuel) :
    dnfApprox n fuel (CoreTranslation.encodeCore (qfToCore q) ++ rest) = dnfExpected q := by
  induction fuel generalizing q rest with
  | zero => have hp := qfCoreSize_pos q; omega
  | succ fuel ih =>
    cases q with
    | atom a =>
      change dnfStep n (dnfApprox n fuel) (CoreTranslation.encodeAtom a ++ rest) = dnfExpected (.atom a)
      rw [dnfStep_atom]
      exact Prod.ext (YasuharaUniformLiterals.literalCode_exact a false) (YasuharaUniformLiterals.literalCode_exact a true)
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
      exact dnfExpected_conj p q
    | disj p q =>
      have hp : CoreTranslation.coreSize (qfToCore p) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      have hq : CoreTranslation.coreSize (qfToCore q) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      change dnfStep n (dnfApprox n fuel) (CoreTranslation.encodeCore (qfToCore (.disj p q)) ++ rest) = _
      rw [dnfStep_disj, ih p _ hp, ih q rest hq]
      exact dnfExpected_disj p q

abbrev DNFTable := List (TermTokens × DNFValue)

def dnfLookup (_n : ℕ) (table : DNFTable) (code : TermTokens) : DNFValue :=
  table.foldr (fun p answer => if p.1 = code then p.2 else answer) ([], [])

theorem dnfLookup_primrec : Primrec₂ (dnfLookup 0) := by
  have hs : Primrec₂ (fun (a : DNFTable × TermTokens)
      (p : (TermTokens × DNFValue) × DNFValue) => if p.1.1 = a.2 then p.1.2 else p.2) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const ([],[])) hs

theorem dnfLookup_map (n : ℕ) (codes : List TermTokens) (f : TermTokens → DNFValue)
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

def dnfTableUpdate (n : ℕ) (root : TermTokens) (table : DNFTable) : DNFTable :=
  (tokenSuffixes root).map (fun code => (code, dnfStep n (dnfLookup n table) code))

theorem dnfTableUpdate_primrec : Primrec₂ (fun (p : ℕ × TermTokens) t => dnfTableUpdate p.1 p.2 t) := by
  have hl : Primrec₂ (fun (a : (ℕ × TermTokens) × DNFTable) code => dnfLookup a.1.1 a.2 code) :=
    dnfLookup_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hn : Primrec (fun a : (ℕ × TermTokens) × DNFTable => a.1.1) := Primrec.fst.comp Primrec.fst
  have hs := dnfStep_parameterized_primrec (fun a : (ℕ × TermTokens) × DNFTable => a.1.1)
    (fun a code => dnfLookup a.1.1 a.2 code) hn hl
  exact Primrec.list_map (tokenSuffixes_primrec.comp (Primrec.snd.comp Primrec.fst)) (Primrec.snd.pair hs)

def dnfTable (n fuel : ℕ) (root : TermTokens) : DNFTable :=
  Nat.rec (motive := fun _ => DNFTable) [] (fun _ table => dnfTableUpdate n root table) fuel

theorem dnfTable_primrec : Primrec₂ (fun (p : ℕ × TermTokens) fuel => dnfTable p.1 fuel p.2) := by
  have hs : Primrec₂ (fun (p : ℕ × TermTokens) (r : ℕ × DNFTable) => dnfTableUpdate p.1 p.2 r.2) :=
    dnfTableUpdate_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec (Primrec.const ([] : DNFTable)) hs

theorem dnfBinary_ext (n : ℕ) (isConj : Bool) (f g : TermTokens → DNFValue)
    (root code : TermTokens) (hcode : TokenSuffix code root)
    (h : ∀ s, TokenSuffix s root → f s = g s) :
    dnfBinary n f isConj code = dnfBinary n g isConj code := by
  unfold dnfBinary
  cases hp : dnfSkipCore n code with
  | none => rfl
  | some rest =>
    have hr : TokenSuffix rest root := tokenSuffix_trans (dnfSkipCore_suffix n code rest hp) hcode
    change dnfCombine isConj (f code) (f rest) = dnfCombine isConj (g code) (g rest)
    rw [h code hcode, h rest hr]

theorem dnfStep_ext (n : ℕ) (f g : TermTokens → DNFValue)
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

def dnfUniform (p : ℕ × ℕ × TermTokens) : DNFValue := dnfLookup p.2.1 (dnfTable p.2.1 p.1 p.2.2) p.2.2

theorem dnfUniform_primrec : Primrec dnfUniform :=
  dnfLookup_primrec.comp (dnfTable_primrec.comp Primrec.snd Primrec.fst) (Primrec.snd.comp Primrec.snd)

theorem dnfUniform_correct (p : ℕ × ℕ × TermTokens) : dnfUniform p = dnfApprox p.2.1 p.1 p.2.2 :=
  dnfTable_correct p.2.1 p.1 p.2.2 p.2.2 (tokenSuffix_refl p.2.2)

theorem dnfApprox_primrec : Primrec (fun p : ℕ × ℕ × TermTokens => dnfApprox p.2.1 p.1 p.2.2) :=
  Primrec.of_eq dnfUniform_primrec dnfUniform_correct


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

/-- The validator rejects malformed, trailing, non-QF and out-of-scope tokens. -/
def normalizeTokens (n : ℕ) (input : TermTokens × Bool) : Option ℕ :=
  if scopeQFValid n input.1 = true then
    let pair := dnfApprox n (input.1.length + 1) input.1
    some (Encodable.encode (if input.2 then pair.2 else pair.1))
  else none

theorem normalizeTokens_primrec : Primrec₂ normalizeTokens := by
  have hp : Primrec (fun p : ℕ × (TermTokens × Bool) =>
      dnfApprox p.1 (p.2.1.length + 1) p.2.1) :=
    dnfApprox_primrec.comp ((Primrec.succ.comp (Primrec.list_length.comp
      (Primrec.fst.comp Primrec.snd))).pair (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
  have hv : Primrec (fun p : ℕ × (TermTokens × Bool) =>
      if p.2.2 then (dnfApprox p.1 (p.2.1.length + 1) p.2.1).2
      else (dnfApprox p.1 (p.2.1.length + 1) p.2.1).1) :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true))
      (Primrec.snd.comp hp) (Primrec.fst.comp hp)
  exact Primrec.ite (Primrec.eq.comp
    (scopeQFValid_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
    (Primrec.option_some.comp (Primrec.encode.comp hv)) (Primrec.const none)

theorem normalizeTokens_encode {n : ℕ} (q : QF n) (b : Bool) :
    normalizeTokens n (CoreTranslation.encodeCore (qfToCore q), b) =
      some (YasuharaLiterals.packDNF (Yasuhara.normalize q b)) := by
  have hf : CoreTranslation.coreSize (qfToCore q) ≤
      (CoreTranslation.encodeCore (qfToCore q)).length + 1 :=
    Nat.le_trans (CoreTranslation.coreSize_le_length _) (Nat.le_succ _)
  have he := dnfApprox_encode n _ q [] hf
  simp only [List.append_nil] at he
  unfold normalizeTokens
  rw [scopeQFValid_encode, ite_eq_left rfl, he]
  cases b <;> exact congrArg some (YasuharaUniformLiterals.dnfCode_encode _)

theorem normalizeTokens_correct (n : ℕ) (code : TermTokens) (b : Bool) :
    normalizeTokens n (code, b) = (scopeQFDecode n code).map
      (fun q => YasuharaLiterals.packDNF (Yasuhara.normalize q b)) := by
  cases hd : scopeQFDecode n code with
  | none => simp [normalizeTokens, scopeQFValid_isSome, hd]
  | some q =>
    have he := scopeQFDecode_sound n code q hd
    simpa only [he, Option.map_some] using normalizeTokens_encode q b

/-- Outer packing must be canonical. No all-input equality with the old
fixed-scope wrapper's potentially permissive decoder is assumed. -/
def canonicalTokens (code : ℕ) : Option TermTokens :=
  (unpack code).bind (fun tokens => if pack tokens = code then some tokens else none)

theorem canonicalTokens_primrec : Primrec canonicalTokens := by
  have hs : Primrec₂ (fun (code : ℕ) (tokens : TermTokens) =>
      if pack tokens = code then some tokens else none) :=
    Primrec.ite (Primrec.eq.comp (pack_primrec.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.option_bind unpack_primrec hs

theorem canonicalTokens_pack (tokens : TermTokens) : canonicalTokens (pack tokens) = some tokens := by
  simp [canonicalTokens, unpack_pack]

theorem canonicalTokens_sound (code : ℕ) (tokens : TermTokens)
    (h : canonicalTokens code = some tokens) : pack tokens = code := by
  cases hd : unpack code with
  | none => simp [canonicalTokens, hd] at h
  | some xs =>
    by_cases he : pack xs = code
    · have hx : xs = tokens := by simpa [canonicalTokens, hd, he] using h
      simpa only [hx] using he
    · simp [canonicalTokens, hd, he] at h

/-- All three arguments, including the scope, are inputs to one numeric function. -/
def normalizeNumber (n : ℕ) (input : ℕ × Bool) : Option ℕ :=
  (canonicalTokens input.1).bind (fun tokens => normalizeTokens n (tokens, input.2))

theorem normalizeNumber_primrec : Primrec₂ normalizeNumber := by
  have hs : Primrec₂ (fun (p : ℕ × (ℕ × Bool)) (tokens : TermTokens) =>
      normalizeTokens p.1 (tokens, p.2.2)) :=
    normalizeTokens_primrec.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  exact Primrec.option_bind (canonicalTokens_primrec.comp (Primrec.fst.comp Primrec.snd)) hs

theorem normalizeNumber_computable : Computable₂ normalizeNumber := normalizeNumber_primrec.to_comp

theorem normalizeNumber_encode {n : ℕ} (q : QF n) (b : Bool) :
    normalizeNumber n (Encodable.encode q, b) =
      some (YasuharaLiterals.packDNF (Yasuhara.normalize q b)) := by
  unfold normalizeNumber
  rw [qf_encode_eq, canonicalTokens_pack]
  exact normalizeTokens_encode q b

theorem normalizeNumber_decode {n : ℕ} (q : QF n) (b : Bool) :
    (normalizeNumber n (Encodable.encode q, b)).bind (YasuharaLiterals.unpackDNF n) =
      some (Yasuhara.normalize q b) := by
  rw [normalizeNumber_encode]
  exact YasuharaLiterals.unpack_packDNF _

theorem normalizeNumber_legacy_on_encode {n : ℕ} (q : QF n) (b : Bool) :
    normalizeNumber n (Encodable.encode q, b) =
      YasuharaNormalization.normalizeNumber n (Encodable.encode q) b := by
  rw [normalizeNumber_encode, YasuharaNormalization.normalizeNumber_encode]

theorem normalizeNumber_sound (n code out : ℕ) (b : Bool)
    (h : normalizeNumber n (code,b) = some out) :
    ∃ q : QF n, Encodable.encode q = code ∧
      out = YasuharaLiterals.packDNF (Yasuhara.normalize q b) := by
  cases ht : canonicalTokens code with
  | none => simp [normalizeNumber, ht] at h
  | some tokens =>
    have hn : normalizeTokens n (tokens,b) = some out := by
      simpa only [normalizeNumber, ht, Option.bind_some] using h
    rw [normalizeTokens_correct] at hn
    cases hq : scopeQFDecode n tokens with
    | none => simp [hq] at hn
    | some q =>
      have ho : YasuharaLiterals.packDNF (Yasuhara.normalize q b) = out := by simpa [hq] using hn
      refine ⟨q, ?_, ho.symm⟩
      rw [qf_encode_eq, scopeQFDecode_sound n tokens q hq]
      exact canonicalTokens_sound code tokens ht

theorem normalizeNumber_reject (n code : ℕ) (b : Bool)
    (h : Encodable.decode (α := QF n) code = none) : normalizeNumber n (code,b) = none := by
  cases hn : normalizeNumber n (code,b) with
  | none => rfl
  | some out =>
    obtain ⟨q,hq,_⟩ := normalizeNumber_sound n code out b hn
    rw [← hq, Encodable.encodek] at h
    cases h

theorem normalizeNumber_accepts_iff (n code : ℕ) (b : Bool) :
    (∃ out, normalizeNumber n (code,b) = some out) ↔ ∃ q : QF n, Encodable.encode q = code := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨q,hq,_⟩ := normalizeNumber_sound n code out b h
    exact ⟨q,hq⟩
  · rintro ⟨q,rfl⟩
    exact ⟨_, normalizeNumber_encode q b⟩

theorem normalizeNumber_semantics (n code out : ℕ) (b : Bool)
    (h : normalizeNumber n (code,b) = some out) (ρ : Env n) :
    ∃ q : QF n, ∃ d : Yasuhara.DNF n,
      Encodable.decode code = some q ∧ YasuharaLiterals.unpackDNF n out = some d ∧
      (Yasuhara.dnfEval d ρ ↔ if b then ¬q.eval ρ else q.eval ρ) := by
  obtain ⟨q,hq,ho⟩ := normalizeNumber_sound n code out b h
  refine ⟨q,Yasuhara.normalize q b,?_,?_,Yasuhara.normalize_correct q b ρ⟩
  · rw [← hq]; exact Encodable.encodek q
  · rw [ho]; exact YasuharaLiterals.unpack_packDNF _

def step1Number (n code : ℕ) : Option ℕ := normalizeNumber n (code,false)

theorem step1Number_primrec : Primrec₂ step1Number :=
  normalizeNumber_primrec.comp Primrec.fst (Primrec.snd.pair (Primrec.const false))

theorem step1Number_computable : Computable₂ step1Number := step1Number_primrec.to_comp

theorem step1Number_encode {n : ℕ} (q : QF n) : step1Number n (Encodable.encode q) =
    some (YasuharaLiterals.packDNF (Yasuhara.step1 q)) := normalizeNumber_encode q false

theorem step1Number_decode {n : ℕ} (q : QF n) :
    (step1Number n (Encodable.encode q)).bind (YasuharaLiterals.unpackDNF n) =
      some (Yasuhara.step1 q) := normalizeNumber_decode q false

theorem step1Number_positive {n : ℕ} (q : QF n) :
    Yasuhara.PositiveQF (Yasuhara.dnfQF (Yasuhara.step1 q)) := Yasuhara.step1_shape q

theorem step1Number_exists {n : ℕ} (q : QF (n+1)) (ρ : Env n) :
    (∃ x, Yasuhara.dnfEval (Yasuhara.step1 q) (push x ρ)) ↔ ∃ x, q.eval (push x ρ) :=
  Yasuhara.step1_exists_correct q ρ

/-- Exact syntactic regressions retain duplicates and both De Morgan branches. -/
theorem duplicate_disjuncts {n : ℕ} (q : QF n) :
    (step1Number n (Encodable.encode (QF.disj q q))).bind (YasuharaLiterals.unpackDNF n) =
      some (Yasuhara.step1 q ++ Yasuhara.step1 q) := by
  rw [step1Number_decode]; rfl

theorem nested_negation {n : ℕ} (q : QF n) (b : Bool) :
    normalizeNumber n (Encodable.encode (QF.neg (QF.neg q)),b) =
      some (YasuharaLiterals.packDNF (Yasuhara.normalize q b)) := by
  rw [normalizeNumber_encode]; cases b <;> rfl

theorem negated_conjunction {n : ℕ} (p q : QF n) :
    (step1Number n (Encodable.encode (QF.neg (QF.conj p q)))).bind (YasuharaLiterals.unpackDNF n) =
      some (Yasuhara.normalize p true ++ Yasuhara.normalize q true) := by
  rw [step1Number_decode]; rfl

theorem negated_disjunction {n : ℕ} (p q : QF n) :
    (step1Number n (Encodable.encode (QF.neg (QF.disj p q)))).bind (YasuharaLiterals.unpackDNF n) =
      some (Yasuhara.distribute (Yasuhara.normalize p true) (Yasuhara.normalize q true)) := by
  rw [step1Number_decode]; rfl

theorem scope_zero_top : step1Number 0 (Encodable.encode (QF.top : QF 0)) =
    some (YasuharaLiterals.packDNF ([[]] : Yasuhara.DNF 0)) := step1Number_encode _

theorem scope_zero_bot : step1Number 0 (Encodable.encode (QF.bot : QF 0)) =
    some (YasuharaLiterals.packDNF ([] : Yasuhara.DNF 0)) := step1Number_encode _

theorem modulus_one_complement {n : ℕ} (s t : Term n) :
    (step1Number n (Encodable.encode (QF.neg (QF.atom (Atom.cong 1 (by decide) s t))))).bind
      (YasuharaLiterals.unpackDNF n) = some [] := by
  rw [step1Number_decode]; rfl

end YuTong.Presburger.ComputabilityFoundation.YasuharaUniformNormalization
