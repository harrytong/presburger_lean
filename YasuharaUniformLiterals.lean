module

public import YasuharaLiteralComputability

/-!
Scope-uniform processing of the exact Yasuhara literal replacement on token
fields. Numeric output codes retain the existing positive-DNF encoding.
The new numeric input wrapper explicitly requires canonical raw field codes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaUniformLiterals

abbrev PairCode := TermTokens × TermTokens
abbrev CongCode := PositiveCoefficient × PairCode
abbrev PositiveCode := PairCode ⊕ CongCode
abbrev AtomCode := PairCode ⊕ PositiveCode
abbrev DNFCode := List (List PositiveCode)

def atomCode {n : ℕ} : Atom n → AtomCode
  | .eq s t => .inl (Encoding.encodeTerm s, Encoding.encodeTerm t)
  | .lt s t => .inr (.inl (Encoding.encodeTerm s, Encoding.encodeTerm t))
  | .cong k hk s t => .inr (.inr (⟨k,hk⟩, Encoding.encodeTerm s, Encoding.encodeTerm t))

def positiveCode {n : ℕ} : Yasuhara.PositiveAtom n → PositiveCode
  | .lt s t => .inl (Encoding.encodeTerm s, Encoding.encodeTerm t)
  | .cong k hk s t => .inr (⟨k,hk⟩, Encoding.encodeTerm s, Encoding.encodeTerm t)

def dnfCode {n : ℕ} (d : Yasuhara.DNF n) : DNFCode := d.map (List.map positiveCode)

theorem atomCode_encode {n : ℕ} (a : Atom n) : Encodable.encode (atomCode a) = Encodable.encode a := by
  cases a <;> rfl

theorem positiveCode_encode {n : ℕ} (a : Yasuhara.PositiveAtom n) : Encodable.encode (positiveCode a) = Encodable.encode a := by
  cases a <;> rfl

/-- Pointwise code preservation extends to lists, including order and duplicates. -/
theorem listCode_encode {α β : Type} [Encodable α] [Encodable β] (f : α → β)
    (hf : ∀ a, Encodable.encode (f a) = Encodable.encode a) (xs : List α) :
    Encodable.encode (xs.map f) = Encodable.encode xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change Nat.succ (Nat.pair (Encodable.encode (f a)) (Encodable.encode (xs.map f))) =
      Nat.succ (Nat.pair (Encodable.encode a) (Encodable.encode xs))
    rw [hf, ih]

theorem dnfCode_encode {n : ℕ} (d : Yasuhara.DNF n) : Encodable.encode (dnfCode d) = YasuharaLiterals.packDNF d :=
  listCode_encode (List.map positiveCode) (fun c => listCode_encode positiveCode positiveCode_encode c) d

theorem dnfCode_roundtrip {n : ℕ} (d : Yasuhara.DNF n) :
    YasuharaLiterals.unpackDNF n (Encodable.encode (dnfCode d)) = some d := by
  rw [dnfCode_encode, YasuharaLiterals.unpack_packDNF]

theorem sumElim_primrec {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    (f : α → γ) (g : β → γ) (hf : Primrec f) (hg : Primrec g) : Primrec (Sum.elim f g) := by
  have hl : Primrec₂ (fun (_ : α ⊕ β) (a : α) => f a) := hf.comp Primrec.snd
  have hr : Primrec₂ (fun (_ : α ⊕ β) (b : β) => g b) := hg.comp Primrec.snd
  have h := sumCase_primrec id (fun _ a => f a) (fun _ b => g b) Primrec.id hl hr
  exact Primrec.of_eq h (fun s => by cases s <;> rfl)

def succCode (t : TermTokens) : TermTokens := .succ :: t
def addCode (s t : TermTokens) : TermTokens := .add :: (s ++ t)
def numeralCode (k : ℕ) : TermTokens := Nat.rec [.zero] (fun _ t => succCode t) k

theorem succCode_primrec : Primrec succCode := Primrec.list_cons.comp (Primrec.const Encoding.Token.succ) Primrec.id

theorem addCode_primrec : Primrec₂ addCode :=
  Primrec.list_cons.comp (Primrec.const Encoding.Token.add) Primrec.list_append

theorem numeralCode_primrec : Primrec numeralCode := by
  have hs : Primrec₂ (fun (_ : ℕ) (t : TermTokens) => succCode t) := succCode_primrec.comp Primrec.snd
  exact Primrec.nat_rec₁ ([Encoding.Token.zero] : TermTokens) hs

theorem numeralCode_encode (n k : ℕ) : numeralCode k = Encoding.encodeTerm (Term.numeral (n := n) k) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [numeralCode, succCode, Term.numeral, Encoding.encodeTerm] using congrArg succCode ih

def negativeCode (c : CongCode) : DNFCode :=
  (List.range (c.1.val - 1)).map (fun j =>
    [Sum.inr (c.1, c.2.1, addCode c.2.2 (numeralCode (j+1)))])

theorem negativeCode_primrec : Primrec negativeCode := by
  have hk : Primrec (fun c : CongCode => c.1.val) := positiveCoefficient_value_primrec.comp Primrec.fst
  have hr : Primrec (fun c : CongCode => List.range (c.1.val - 1)) :=
    Primrec.list_range.comp (Primrec.nat_sub.comp hk (Primrec.const 1))
  have ht : Primrec₂ (fun (c : CongCode) (j : ℕ) => addCode c.2.2 (numeralCode (j+1))) :=
    addCode_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (numeralCode_primrec.comp (Primrec.succ.comp Primrec.snd))
  have ha : Primrec₂ (fun (c : CongCode) (j : ℕ) =>
      (Sum.inr (c.1, c.2.1, addCode c.2.2 (numeralCode (j+1))) : PositiveCode)) :=
    sumRight_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair ht))
  exact Primrec.list_map hr (YasuharaLiterals.singleton_primrec.comp ha)

theorem negativeCode_exact {n : ℕ} (k : ℕ) (hk : 0 < k) (s t : Term n) :
    negativeCode (⟨k,hk⟩, Encoding.encodeTerm s, Encoding.encodeTerm t) =
      dnfCode (Yasuhara.negativeCongruence k hk s t) := by
  simp [negativeCode, dnfCode, Yasuhara.negativeCongruence, List.map_map, Function.comp_def,
    positiveCode, numeralCode_encode n, addCode, Encoding.encodeTerm]

def equalityCode (p : PairCode) (b : Bool) : DNFCode :=
  if b then [[.inl p], [.inl (p.2,p.1)]]
  else [[.inl (p.1,succCode p.2), .inl (p.2,succCode p.1)]]

def lessCode (p : PairCode) (b : Bool) : DNFCode :=
  if b then [[.inl (p.2,succCode p.1)]] else [[.inl p]]

def congruenceCode (c : CongCode) (b : Bool) : DNFCode :=
  if b then negativeCode c else [[.inr c]]

def positiveLiteral : PositiveCode → Bool → DNFCode :=
  Sum.elim lessCode congruenceCode

def literalCode : AtomCode → Bool → DNFCode := Sum.elim equalityCode positiveLiteral

theorem equalityCode_primrec : Primrec₂ equalityCode := by
  have hs : Primrec (fun p : PairCode × Bool => p.1.1) := Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun p : PairCode × Bool => p.1.2) := Primrec.snd.comp Primrec.fst
  have hn : Primrec (fun p : PairCode × Bool =>
      ([[Sum.inl p.1], [Sum.inl (p.1.2,p.1.1)]] : DNFCode)) :=
    Primrec.list_cons.comp (YasuharaLiterals.singleton_primrec.comp (sumLeft_primrec.comp Primrec.fst))
      (YasuharaLiterals.singleton_primrec.comp (YasuharaLiterals.singleton_primrec.comp (sumLeft_primrec.comp (ht.pair hs))))
  have hp : Primrec (fun p : PairCode × Bool =>
      ([[Sum.inl (p.1.1,succCode p.1.2), Sum.inl (p.1.2,succCode p.1.1)]] : DNFCode)) :=
    YasuharaLiterals.singleton_primrec.comp (Primrec.list_cons.comp
      (sumLeft_primrec.comp (hs.pair (succCode_primrec.comp ht)))
      (YasuharaLiterals.singleton_primrec.comp (sumLeft_primrec.comp (ht.pair (succCode_primrec.comp hs)))))
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true)) hn hp

theorem lessCode_primrec : Primrec₂ lessCode := by
  have hs : Primrec (fun p : PairCode × Bool => p.1.1) := Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun p : PairCode × Bool => p.1.2) := Primrec.snd.comp Primrec.fst
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
    (YasuharaLiterals.singleton_primrec.comp (YasuharaLiterals.singleton_primrec.comp (sumLeft_primrec.comp (ht.pair (succCode_primrec.comp hs)))))
    (YasuharaLiterals.singleton_primrec.comp (YasuharaLiterals.singleton_primrec.comp (sumLeft_primrec.comp Primrec.fst)))

theorem congruenceCode_primrec : Primrec₂ congruenceCode :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
    (negativeCode_primrec.comp Primrec.fst)
    (YasuharaLiterals.singleton_primrec.comp (YasuharaLiterals.singleton_primrec.comp (sumRight_primrec.comp Primrec.fst)))

/-- Sum dispatch with a separate polarity parameter. -/
theorem sumPolarity_primrec {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    (f : α → Bool → γ) (g : β → Bool → γ) (hf : Primrec₂ f) (hg : Primrec₂ g) :
    Primrec₂ (fun (s : α ⊕ β) (b : Bool) => Sum.elim (fun a => f a b) (fun a => g a b) s) := by
  have hl : Primrec₂ (fun (p : (α ⊕ β) × Bool) (a : α) => f a p.2) := hf.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have hr : Primrec₂ (fun (p : (α ⊕ β) × Bool) (a : β) => g a p.2) := hg.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have h := sumCase_primrec Prod.fst _ _ Primrec.fst hl hr
  exact Primrec.of_eq h (fun p => by rcases p with ⟨s,b⟩; cases s <;> rfl)

theorem positiveLiteral_primrec : Primrec₂ positiveLiteral := by
  have h := sumPolarity_primrec lessCode congruenceCode lessCode_primrec congruenceCode_primrec
  exact Primrec.of_eq h (fun p => by rcases p with ⟨s,b⟩; cases s <;> rfl)

theorem literalCode_primrec : Primrec₂ literalCode := by
  have h := sumPolarity_primrec equalityCode positiveLiteral equalityCode_primrec positiveLiteral_primrec
  exact Primrec.of_eq h (fun p => by rcases p with ⟨s,b⟩; cases s <;> rfl)

theorem literalCode_exact {n : ℕ} (a : Atom n) (b : Bool) :
    literalCode (atomCode a) b = dnfCode (Yasuhara.literal a b) := by
  cases a with
  | eq s t => cases b <;> rfl
  | lt s t => cases b <;> rfl
  | cong k hk s t =>
    cases b with
    | false => rfl
    | true => exact negativeCode_exact k hk s t

/-- Validate both term fields uniformly in the finite scope. -/
def validatePair (n : ℕ) (p : PairCode) : Option PairCode :=
  (termCanonicalDecodeTokens n p.1).bind (fun s =>
    (termCanonicalDecodeTokens n p.2).map (fun t => (s,t)))

def restorePair (n : ℕ) (p : PairCode) : Option (Term n × Term n) :=
  (decodeTerm n p.1).bind (fun s => (decodeTerm n p.2).map (fun t => (s,t)))

def pairCode {n : ℕ} (p : Term n × Term n) : PairCode := (Encoding.encodeTerm p.1, Encoding.encodeTerm p.2)

theorem validatePair_primrec : Primrec₂ validatePair := by
  have hs : Primrec (fun p : ℕ × PairCode => termCanonicalDecodeTokens p.1 p.2.1) :=
    termCanonicalDecodeTokens_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have ht : Primrec₂ (fun (p : ℕ × PairCode) (s : TermTokens) =>
      (termCanonicalDecodeTokens p.1 p.2.2).map (fun t => (s,t))) :=
    Primrec.option_map (termCanonicalDecodeTokens_primrec.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.option_bind hs ht

theorem validatePair_restore (n : ℕ) (p : PairCode) :
    validatePair n p = (restorePair n p).map pairCode := by
  unfold validatePair restorePair
  rw [termCanonicalDecodeTokens_eq_decode, termCanonicalDecodeTokens_eq_decode]
  cases decodeTerm n p.1 <;> cases decodeTerm n p.2 <;> rfl

theorem restorePair_encode {n : ℕ} (s t : Term n) :
    restorePair n (Encoding.encodeTerm s, Encoding.encodeTerm t) = some (s,t) := by
  unfold restorePair
  rw [decodeTerm_encode, decodeTerm_encode]
  rfl

theorem restorePair_sound (n : ℕ) (p : PairCode) (st : Term n × Term n)
    (h : restorePair n p = some st) : pairCode st = p := by
  unfold restorePair at h
  cases hs : decodeTerm n p.1 with
  | none => simp [hs] at h
  | some s =>
    cases ht : decodeTerm n p.2 with
    | none => simp [hs,ht] at h
    | some t =>
      have he : (s,t) = st := by simpa [hs,ht] using h
      rw [← he]
      exact Prod.ext (decodeTerm_sound n p.1 s hs) (decodeTerm_sound n p.2 t ht)

def restorePositive (n : ℕ) : PositiveCode → Option (Atom n) :=
  Sum.elim (fun p => (restorePair n p).map (fun st => Atom.lt st.1 st.2))
    (fun c => (restorePair n c.2).map (fun st => Atom.cong c.1.val c.1.property st.1 st.2))

def restoreAtom (n : ℕ) : AtomCode → Option (Atom n) :=
  Sum.elim (fun p => (restorePair n p).map (fun st => Atom.eq st.1 st.2)) (restorePositive n)

def validatePositive (n : ℕ) : PositiveCode → Option PositiveCode :=
  Sum.elim (fun p => (validatePair n p).map Sum.inl)
    (fun c => (validatePair n c.2).map (fun st => Sum.inr (c.1,st)))

def validateAtom (n : ℕ) : AtomCode → Option AtomCode :=
  Sum.elim (fun p => (validatePair n p).map Sum.inl)
    (fun p => (validatePositive n p).map Sum.inr)

theorem scopeSum_primrec {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    (f : ℕ → α → γ) (g : ℕ → β → γ) (hf : Primrec₂ f) (hg : Primrec₂ g) :
    Primrec₂ (fun n s => Sum.elim (f n) (g n) s) := by
  have hl : Primrec₂ (fun (p : ℕ × (α ⊕ β)) (a : α) => f p.1 a) := hf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hr : Primrec₂ (fun (p : ℕ × (α ⊕ β)) (a : β) => g p.1 a) := hg.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have h := sumCase_primrec Prod.snd _ _ Primrec.snd hl hr
  exact Primrec.of_eq h (fun p => by rcases p with ⟨n,s⟩; cases s <;> rfl)

theorem validatePositive_primrec : Primrec₂ validatePositive := by
  have hl : Primrec₂ (fun n p => (validatePair n p).map (Sum.inl : PairCode → PositiveCode)) :=
    (Primrec.option_map₁ sumLeft_primrec).comp validatePair_primrec
  have hr : Primrec₂ (fun (n : ℕ) (c : CongCode) =>
      (validatePair n c.2).map (fun st => (Sum.inr (c.1,st) : PositiveCode))) :=
    Primrec.option_map (validatePair_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (sumRight_primrec.comp ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
  exact scopeSum_primrec _ _ hl hr

theorem validateAtom_primrec : Primrec₂ validateAtom :=
  scopeSum_primrec _ _ ((Primrec.option_map₁ sumLeft_primrec).comp validatePair_primrec)
    ((Primrec.option_map₁ sumRight_primrec).comp validatePositive_primrec)

theorem validateAtom_restore (n : ℕ) (r : AtomCode) :
    validateAtom n r = (restoreAtom n r).map atomCode := by
  rcases r with p | (p | c)
  · change (validatePair n p).map Sum.inl = ((restorePair n p).map (fun st => Atom.eq st.1 st.2)).map atomCode
    rw [validatePair_restore]
    cases restorePair n p <;> rfl
  · change ((validatePair n p).map Sum.inl).map Sum.inr = ((restorePair n p).map (fun st => Atom.lt st.1 st.2)).map atomCode
    rw [validatePair_restore]
    cases restorePair n p <;> rfl
  · change ((validatePair n c.2).map (fun st => Sum.inr (c.1,st))).map Sum.inr =
      ((restorePair n c.2).map (fun st => Atom.cong c.1.val c.1.property st.1 st.2)).map atomCode
    rw [validatePair_restore]
    cases restorePair n c.2 <;> rfl

theorem restoreAtom_encode {n : ℕ} (a : Atom n) : restoreAtom n (atomCode a) = some a := by
  cases a <;> simp [restoreAtom, restorePositive, atomCode, Sum.elim, restorePair_encode]

theorem restoreAtom_sound (n : ℕ) (r : AtomCode) (a : Atom n)
    (h : restoreAtom n r = some a) : atomCode a = r := by
  rcases r with p | (p | c)
  · change (restorePair n p).map (fun st => Atom.eq st.1 st.2) = some a at h
    cases hd : restorePair n p with
    | none => simp [hd] at h
    | some st =>
      have he : Atom.eq st.1 st.2 = a := by simpa [hd] using h
      rw [← he]
      exact congrArg Sum.inl (restorePair_sound n p st hd)
  · change (restorePair n p).map (fun st => Atom.lt st.1 st.2) = some a at h
    cases hd : restorePair n p with
    | none => simp [hd] at h
    | some st =>
      have he : Atom.lt st.1 st.2 = a := by simpa [hd] using h
      rw [← he]
      exact congrArg (fun x : PairCode => (Sum.inr (Sum.inl x) : AtomCode)) (restorePair_sound n p st hd)
  · change (restorePair n c.2).map (fun st => Atom.cong c.1.val c.1.property st.1 st.2) = some a at h
    cases hd : restorePair n c.2 with
    | none => simp [hd] at h
    | some st =>
      have he : Atom.cong c.1.val c.1.property st.1 st.2 = a := by simpa [hd] using h
      rw [← he]
      exact congrArg (fun x : PairCode => (Sum.inr (Sum.inr (c.1,x)) : AtomCode)) (restorePair_sound n c.2 st hd)

theorem validateAtom_encode {n : ℕ} (a : Atom n) : validateAtom n (atomCode a) = some (atomCode a) := by
  rw [validateAtom_restore, restoreAtom_encode]
  rfl

/-- An explicit canonical-field guard avoids assumptions about arbitrary Encodable decoders. -/
def canonicalAtom (code : ℕ) : Option AtomCode :=
  (Encodable.decode code).bind (fun a => if Encodable.encode a = code then some a else none)

theorem canonicalAtom_primrec : Primrec canonicalAtom := by
  have hb : Primrec₂ (fun (code : ℕ) (a : AtomCode) => if Encodable.encode a = code then some a else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.option_bind Primrec.decode hb

theorem canonicalAtom_encode {n : ℕ} (a : Atom n) : canonicalAtom (Encodable.encode a) = some (atomCode a) := by
  rw [← atomCode_encode a]
  simp [canonicalAtom, Encodable.encodek]

theorem canonicalAtom_sound (code : ℕ) (r : AtomCode) (h : canonicalAtom code = some r) :
    Encodable.encode r = code := by
  unfold canonicalAtom at h
  cases hd : Encodable.decode (α := AtomCode) code with
  | none => simp [hd] at h
  | some a =>
    by_cases he : Encodable.encode a = code
    · have ha : a = r := by simpa [hd,he] using h
      simpa [ha] using he
    · simp [hd,he] at h

/-- Scope, atom number, and polarity are all inputs to one numeric program. -/
def literalNumber (n : ℕ) (p : ℕ × Bool) : Option ℕ :=
  (canonicalAtom p.1).bind (fun r =>
    (validateAtom n r).map (fun a => Encodable.encode (literalCode a p.2)))

theorem literalNumber_primrec : Primrec₂ literalNumber := by
  have hc : Primrec (fun p : ℕ × (ℕ × Bool) => canonicalAtom p.2.1) :=
    canonicalAtom_primrec.comp (Primrec.fst.comp Primrec.snd)
  have hb : Primrec₂ (fun (p : ℕ × (ℕ × Bool)) (r : AtomCode) =>
      (validateAtom p.1 r).map (fun a => Encodable.encode (literalCode a p.2.2))) :=
    Primrec.option_map (validateAtom_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.encode.comp (literalCode_primrec.comp Primrec.snd
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
  exact Primrec.option_bind hc hb

theorem literalNumber_computable : Computable₂ literalNumber := literalNumber_primrec.to_comp

theorem literalNumber_encode {n : ℕ} (a : Atom n) (b : Bool) :
    literalNumber n (Encodable.encode a,b) = some (YasuharaLiterals.packDNF (Yasuhara.literal a b)) := by
  unfold literalNumber
  rw [canonicalAtom_encode]
  change (validateAtom n (atomCode a)).map (fun r => Encodable.encode (literalCode r b)) = _
  rw [validateAtom_encode]
  change some (Encodable.encode (literalCode (atomCode a) b)) = _
  rw [literalCode_exact, dnfCode_encode]

theorem literalNumber_decode {n : ℕ} (a : Atom n) (b : Bool) :
    (literalNumber n (Encodable.encode a,b)).bind (YasuharaLiterals.unpackDNF n) = some (Yasuhara.literal a b) := by
  rw [literalNumber_encode]
  exact YasuharaLiterals.unpack_packDNF _

theorem literalNumber_existing {n : ℕ} (a : Atom n) (b : Bool) :
    literalNumber n (Encodable.encode a,b) = YasuharaLiterals.literalNumber n (Encodable.encode a) b := by
  rw [literalNumber_encode, YasuharaLiterals.literalNumber_encode]

theorem literalNumber_sound (n code out : ℕ) (b : Bool) (h : literalNumber n (code,b) = some out) :
    ∃ a : Atom n, code = Encodable.encode a ∧ Encodable.decode code = some a ∧
      out = YasuharaLiterals.packDNF (Yasuhara.literal a b) ∧ YasuharaLiterals.unpackDNF n out = some (Yasuhara.literal a b) := by
  unfold literalNumber at h
  cases hc : canonicalAtom code with
  | none => simp [hc] at h
  | some r =>
    have he := canonicalAtom_sound code r hc
    rw [hc] at h
    change (validateAtom n r).map (fun a => Encodable.encode (literalCode a b)) = some out at h
    rw [validateAtom_restore] at h
    cases hr : restoreAtom n r with
    | none => simp [hr] at h
    | some a =>
      have hs := restoreAtom_sound n r a hr
      have hcode : code = Encodable.encode a := by rw [← he, ← hs, atomCode_encode]
      have hout : out = YasuharaLiterals.packDNF (Yasuhara.literal a b) := by
        have ho : Encodable.encode (literalCode (atomCode a) b) = out := by simpa [hr] using h
        rw [literalCode_exact, dnfCode_encode] at ho
        exact ho.symm
      refine ⟨a, hcode, ?_, hout, ?_⟩
      · rw [hcode]; exact Encodable.encodek a
      · rw [hout, YasuharaLiterals.unpack_packDNF]

theorem literalNumber_semantics (n code out : ℕ) (b : Bool) (h : literalNumber n (code,b) = some out) (ρ : Env n) :
    ∃ (a : Atom n) (d : Yasuhara.DNF n), Encodable.decode code = some a ∧ YasuharaLiterals.unpackDNF n out = some d ∧
      (Yasuhara.dnfEval d ρ ↔ if b then ¬ a.eval ρ else a.eval ρ) := by
  obtain ⟨a, _, ha, _, hd⟩ := literalNumber_sound n code out b h
  exact ⟨a, Yasuhara.literal a b, ha, hd, Yasuhara.literal_correct a b ρ⟩

theorem literalNumber_reject (n code : ℕ) (b : Bool) (hd : Encodable.decode (α := Atom n) code = none) :
    literalNumber n (code,b) = none := by
  cases h : literalNumber n (code,b) with
  | none => rfl
  | some out =>
    obtain ⟨a, _, ha, _, _⟩ := literalNumber_sound n code out b h
    rw [hd] at ha
    cases ha

theorem modulus_one {n : ℕ} (s t : Term n) :
    literalNumber n (Encodable.encode (Atom.cong 1 (by decide) s t),true) = some (YasuharaLiterals.packDNF ([] : Yasuhara.DNF n)) := by
  rw [literalNumber_encode]
  rfl

theorem scope_zero :
    (literalNumber 0 (Encodable.encode (Atom.eq (Term.zero : Term 0) Term.zero),false)).bind (YasuharaLiterals.unpackDNF 0) =
      some [[.lt .zero (.succ .zero), .lt .zero (.succ .zero)]] := by
  rw [literalNumber_decode]
  rfl

/-- Cartesian DNF distribution on scope-erased fields. -/
def distributeCode (d e : DNFCode) : DNFCode :=
  d.foldr (fun c acc => e.map (fun b => c ++ b) ++ acc) []

theorem distributeCode_primrec : Primrec₂ distributeCode := by
  have hm : Primrec (fun p : (DNFCode × DNFCode) × (List PositiveCode × DNFCode) =>
      p.1.2.map (fun b => p.2.1 ++ b)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hs : Primrec₂ (fun (p : DNFCode × DNFCode) (v : List PositiveCode × DNFCode) =>
      p.2.map (fun b => v.1 ++ b) ++ v.2) :=
    Primrec.list_append.comp hm (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const []) hs

theorem distributeCode_flatMap (d e : DNFCode) :
    distributeCode d e = d.flatMap (fun c => e.map (fun b => c ++ b)) := by
  induction d with
  | nil => rfl
  | cons c d ih => simpa [distributeCode] using congrArg (fun acc => e.map (fun b => c ++ b) ++ acc) ih

theorem distributeCode_exact {n : ℕ} (d e : Yasuhara.DNF n) :
    distributeCode (dnfCode d) (dnfCode e) = dnfCode (Yasuhara.distribute d e) := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    change (e.map (List.map positiveCode)).map (fun b => c.map positiveCode ++ b) ++
      distributeCode (dnfCode d) (dnfCode e) =
      (e.map (fun b => c ++ b) ++ Yasuhara.distribute d e).map (List.map positiveCode)
    rw [ih]
    simp only [dnfCode, List.map_append, List.map_map, Function.comp_def]


theorem distributeCode_encode {n : ℕ} (d e : Yasuhara.DNF n) :
    Encodable.encode (distributeCode (dnfCode d) (dnfCode e)) = YasuharaLiterals.packDNF (Yasuhara.distribute d e) := by
  rw [distributeCode_exact, dnfCode_encode]

theorem literalNumber_accepts_iff (n code : ℕ) (b : Bool) :
    (∃ out, literalNumber n (code,b) = some out) ↔ ∃ a : Atom n, Encodable.encode a = code := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨a, ha, _, _, _⟩ := literalNumber_sound n code out b h
    exact ⟨a,ha.symm⟩
  · rintro ⟨a,ha⟩
    rw [← ha]
    exact ⟨YasuharaLiterals.packDNF (Yasuhara.literal a b), literalNumber_encode a b⟩

/-- A numeric code that decodes but is not canonical is explicitly rejected. -/
theorem canonicalAtom_reject (code : ℕ) (r : AtomCode)
    (hd : Encodable.decode code = some r) (he : Encodable.encode r ≠ code) : canonicalAtom code = none := by
  simp [canonicalAtom,hd,he]

theorem validatePair_out_of_scope :
    validatePair 0 ([Encoding.Token.var, Encoding.Token.indexEnd], [Encoding.Token.zero]) = none := by
  rw [validatePair_restore]
  rfl

theorem validatePair_in_scope :
    validatePair 1 ([Encoding.Token.var, Encoding.Token.indexEnd], [Encoding.Token.zero]) =
      some ([Encoding.Token.var, Encoding.Token.indexEnd], [Encoding.Token.zero]) := by
  rw [validatePair_restore]
  rfl

theorem negativeCode_modulus_one (s t : TermTokens) : negativeCode (⟨1,by decide⟩,s,t) = [] := rfl

theorem empty_distribute (d : DNFCode) : distributeCode [] d = [] := rfl

theorem duplicate_equality (p : PairCode) : equalityCode p true = [[.inl p],[.inl (p.2,p.1)]] := rfl

end YuTong.Presburger.ComputabilityFoundation.YasuharaUniformLiterals
