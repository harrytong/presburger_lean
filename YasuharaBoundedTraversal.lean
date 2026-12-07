module

public import YasuharaIterationBranches

/-!
Fuel-bounded, left-first traversal of the existing Yasuhara iteration driver.
At each fixed fuel and scope the traversal is primitive recursive. Sufficient
fuel gives exact erasure of advance. No uniform-in-fuel claim is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaBoundedTraversal

abbrev Result (n : ℕ) := YasuharaIterationBranches.ScanResult n
abbrev Recursor (n : ℕ) := Formula n → Option (Result n)

def continueRight (n : ℕ) (op : Yasuhara.Iteration.Binary) (rec : Recursor n)
    (pq : Formula n × Formula n) : Result n → Option (Result n) :=
  Sum.elim (fun a => (rec pq.2).map (YasuharaIterationBranches.rightData n op pq.1 a))
    (fun g => some (.inr (op.formula g pq.2)))

def binaryScan (n : ℕ) (op : Yasuhara.Iteration.Binary) (rec : Recursor n)
    (pq : Formula n × Formula n) : Option (Result n) :=
  (rec pq.1).bind (continueRight n op rec pq)

theorem continueRight_primrec (n : ℕ) (op : Yasuhara.Iteration.Binary) (rec : Recursor n) (hr : Primrec rec) :
    Primrec₂ (continueRight n op rec) := by
  have hl : Primrec₂ (fun (pq : Formula n × Formula n) (a : QF n) =>
      (rec pq.2).map (YasuharaIterationBranches.rightData n op pq.1 a)) :=
    Primrec.option_map (hr.comp (Primrec.snd.comp Primrec.fst))
      ((YasuharaIterationBranches.rightData_primrec n op).comp
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hh : Primrec₂ (fun (pq : Formula n × Formula n) (g : Formula n) =>
      some (Sum.inr (op.formula g pq.2) : Result n)) :=
    Primrec.option_some.comp (sumRight_primrec.comp
      ((YasuharaIterationBranches.binary_formula_primrec n op).comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
  exact YasuharaStep3Computability.sumDispatch_primrec _ _ hl hh

theorem binaryScan_primrec (n : ℕ) (op : Yasuhara.Iteration.Binary) (rec : Recursor n) (hr : Primrec rec) :
    Primrec (binaryScan n op rec) :=
  Primrec.option_bind (hr.comp Primrec.fst) (continueRight_primrec n op rec hr)

/-- A reduced left child does not require any successful right scan. -/
theorem binaryScan_left {n : ℕ} (op : Yasuhara.Iteration.Binary) (rec : Recursor n) (p q g : Formula n)
    (h : rec p = some (.inr g)) : binaryScan n op rec (p,q) = some (.inr (op.formula g q)) := by
  unfold binaryScan
  rw [h]
  rfl

theorem binaryScan_agrees {n : ℕ} (op : Yasuhara.Iteration.Binary) (rec : Recursor n) (p q : Formula n)
    (a : Yasuhara.Iteration.Progress p) (b : Yasuhara.Iteration.Progress q)
    (ha : rec p = some (YasuharaIterationBranches.erase a)) (hb : rec q = some (YasuharaIterationBranches.erase b)) :
    binaryScan n op rec (p,q) = some (YasuharaIterationBranches.erase (Yasuhara.Iteration.combine op p q a (fun _ => b))) := by
  cases a with
  | reduced g hc hd => exact binaryScan_left op rec p q g ha
  | done u hc hz =>
    unfold binaryScan
    rw [ha]
    change (rec q).map (YasuharaIterationBranches.rightData n op p u) = _
    rw [hb]
    cases b <;> rfl

/-- Fuel bounds recursive descent only; the nine-step pass is the verified original. -/
def scanFuel : (fuel n : ℕ) → Formula n → Option (Result n)
  | 0, _, _ => none
  | _fuel+1, _, .atom a => some (.inl (.atom a))
  | _fuel+1, _, .top => some (.inl .top)
  | _fuel+1, _, .bot => some (.inl .bot)
  | fuel+1, n, .neg p => (scanFuel fuel n p).map (YasuharaIterationBranches.underNegData n)
  | fuel+1, n, .conj p q => binaryScan n .conj (scanFuel fuel n) (p,q)
  | fuel+1, n, .disj p q => binaryScan n .disj (scanFuel fuel n) (p,q)
  | fuel+1, n, .imp p q => binaryScan n .imp (scanFuel fuel n) (p,q)
  | fuel+1, n, .iff p q => binaryScan n .iff (scanFuel fuel n) (p,q)
  | fuel+1, n, .ex p => (scanFuel fuel (n+1) p).map (YasuharaIterationBranches.underExData n)
  | fuel+1, n, .all p => (scanFuel fuel (n+1) p).map (YasuharaIterationBranches.underAllData n)

/-- Decode one complete QF code using its existing representation. -/
def readQF (n : ℕ) (code : TermTokens) : Option (QF n) := Encodable.decode (pack code)

theorem readQF_primrec (n : ℕ) : Primrec (readQF n) := Primrec.decode.comp pack_primrec

theorem readQF_encode {n : ℕ} (q : QF n) : readQF n (CoreTranslation.encodeCore (qfToCore q)) = some q :=
  Encodable.encodek q

/-- Recover two full children; a trailing third formula is rejected by decodeCore. -/
def readPair (n : ℕ) (code : TermTokens) : Option (Formula n × Formula n) :=
  (parseCoreFromInput n code).bind (fun p =>
    (CoreTranslation.decodeCore n p.1).bind (fun a =>
      (CoreTranslation.decodeCore n p.2).map (fun b => (a,b))))

theorem readPair_primrec (n : ℕ) : Primrec (readPair n) := by
  have hg : Primrec (fun p : TermTokenPair =>
      (CoreTranslation.decodeCore n p.1).bind (fun a =>
        (CoreTranslation.decodeCore n p.2).map (fun b => (a,b)))) := by
    have hh : Primrec₂ (fun (p : TermTokenPair) (a : Formula n) =>
        (CoreTranslation.decodeCore n p.2).map (fun b => (a,b))) :=
      Primrec.option_map ((core_token_decode_primrec n).comp (Primrec.snd.comp Primrec.fst))
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
    exact Primrec.option_bind ((core_token_decode_primrec n).comp Primrec.fst) hh
  exact Primrec.option_bind (parseCoreFromInput_primrec.comp (Primrec.const n) Primrec.id) (hg.comp Primrec.snd)

theorem readPair_encode {n : ℕ} (p q : Formula n) :
    readPair n (CoreTranslation.encodeCore p ++ CoreTranslation.encodeCore q) = some (p,q) := by
  unfold readPair
  rw [parseCoreFromInput_encode]
  change (CoreTranslation.decodeCore n (CoreTranslation.encodeCore p)).bind (fun a =>
    (CoreTranslation.decodeCore n (CoreTranslation.encodeCore q)).map (fun b => (a,b))) = _
  rw [CoreTranslation.decodeCore_encode, CoreTranslation.decodeCore_encode]
  rfl

def unaryTokens {n m : ℕ} (rec : Recursor n) (f : Result n → Result m)
    (code : TermTokens) : Option (Result m) :=
  (CoreTranslation.decodeCore n code).bind (fun p => (rec p).map f)

theorem unaryTokens_primrec {n m : ℕ} (rec : Recursor n) (f : Result n → Result m)
    (hr : Primrec rec) (hf : Primrec f) : Primrec (unaryTokens rec f) :=
  Primrec.option_bind (core_token_decode_primrec n)
    ((Primrec.option_map₁ hf).comp (hr.comp Primrec.snd))

theorem unaryTokens_encode {n m : ℕ} (rec : Recursor n) (f : Result n → Result m) (p : Formula n) :
    unaryTokens rec f (CoreTranslation.encodeCore p) = (rec p).map f := by
  unfold unaryTokens
  rw [CoreTranslation.decodeCore_encode]
  rfl

def binaryTokens (n : ℕ) (op : Yasuhara.Iteration.Binary) (rec : Recursor n) (code : TermTokens) : Option (Result n) :=
  (readPair n code).bind (binaryScan n op rec)

theorem binaryTokens_primrec (n : ℕ) (op : Yasuhara.Iteration.Binary) (rec : Recursor n) (hr : Primrec rec) :
    Primrec (binaryTokens n op rec) :=
  Primrec.option_bind (readPair_primrec n) ((binaryScan_primrec n op rec hr).comp Primrec.snd)

theorem binaryTokens_encode {n : ℕ} (op : Yasuhara.Iteration.Binary) (rec : Recursor n) (p q : Formula n) :
    binaryTokens n op rec (CoreTranslation.encodeCore p ++ CoreTranslation.encodeCore q) = binaryScan n op rec (p,q) := by
  unfold binaryTokens
  rw [readPair_encode]
  rfl

/-- Only the seven explicit connective/binder tags dispatch recursively. -/
def tokenHead (n : ℕ) (same : Recursor n) (under : Recursor (n+1))
    (p : Encoding.Token × TermTokens) : Option (Result n) :=
  if p.1 = .neg then unaryTokens same (YasuharaIterationBranches.underNegData n) p.2
  else if p.1 = .conj then binaryTokens n .conj same p.2
  else if p.1 = .disj then binaryTokens n .disj same p.2
  else if p.1 = .imp then binaryTokens n .imp same p.2
  else if p.1 = .iff then binaryTokens n .iff same p.2
  else if p.1 = .ex then unaryTokens under (YasuharaIterationBranches.underExData n) p.2
  else if p.1 = .all then unaryTokens under (YasuharaIterationBranches.underAllData n) p.2
  else (readQF n (p.1 :: p.2)).map Sum.inl

def tokenStep (n : ℕ) (same : Recursor n) (under : Recursor (n+1)) (code : TermTokens) : Option (Result n) :=
  List.casesOn code none (fun tag tail => tokenHead n same under (tag,tail))

theorem tokenHead_primrec (n : ℕ) (same : Recursor n) (under : Recursor (n+1))
    (hs : Primrec same) (hu : Primrec under) : Primrec (tokenHead n same under) := by
  have hn : Primrec (fun p : Encoding.Token × TermTokens => unaryTokens same (YasuharaIterationBranches.underNegData n) p.2) := (unaryTokens_primrec same (YasuharaIterationBranches.underNegData n) hs (YasuharaIterationBranches.underNegData_primrec n)).comp Primrec.snd
  have hc : Primrec (fun p : Encoding.Token × TermTokens => binaryTokens n .conj same p.2) := (binaryTokens_primrec n .conj same hs).comp Primrec.snd
  have hd : Primrec (fun p : Encoding.Token × TermTokens => binaryTokens n .disj same p.2) := (binaryTokens_primrec n .disj same hs).comp Primrec.snd
  have hi : Primrec (fun p : Encoding.Token × TermTokens => binaryTokens n .imp same p.2) := (binaryTokens_primrec n .imp same hs).comp Primrec.snd
  have he : Primrec (fun p : Encoding.Token × TermTokens => binaryTokens n .iff same p.2) := (binaryTokens_primrec n .iff same hs).comp Primrec.snd
  have hx : Primrec (fun p : Encoding.Token × TermTokens => unaryTokens under (YasuharaIterationBranches.underExData n) p.2) := (unaryTokens_primrec under (YasuharaIterationBranches.underExData n) hu (YasuharaIterationBranches.underExData_primrec n)).comp Primrec.snd
  have ha : Primrec (fun p : Encoding.Token × TermTokens => unaryTokens under (YasuharaIterationBranches.underAllData n) p.2) := (unaryTokens_primrec under (YasuharaIterationBranches.underAllData n) hu (YasuharaIterationBranches.underAllData_primrec n)).comp Primrec.snd
  have hl : Primrec (fun p : Encoding.Token × TermTokens => (readQF n (p.1 :: p.2)).map (Sum.inl : QF n → Result n)) :=
    (Primrec.option_map₁ sumLeft_primrec).comp ((readQF_primrec n).comp (Primrec.list_cons.comp Primrec.fst Primrec.snd))
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.neg)) hn
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.conj)) hc
      (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.disj)) hd
        (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.imp)) hi
          (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.iff)) he
            (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.ex)) hx
              (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.all)) ha hl))))))

theorem tokenStep_primrec (n : ℕ) (same : Recursor n) (under : Recursor (n+1))
    (hs : Primrec same) (hu : Primrec under) : Primrec (tokenStep n same under) := by
  have hh : Primrec₂ (fun (_ : TermTokens) (p : Encoding.Token × TermTokens) => tokenHead n same under p) :=
    (tokenHead_primrec n same under hs hu).comp Primrec.snd
  have h := Primrec.list_casesOn Primrec.id (Primrec.const (none : Option (Result n))) hh
  exact Primrec.of_eq h (fun code => by cases code <;> rfl)

/-- Token dispatch implements the structural successor equation exactly. -/
theorem scanFuel_step (fuel n : ℕ) (f : Formula n) :
    tokenStep n (scanFuel fuel n) (scanFuel fuel (n+1)) (CoreTranslation.encodeCore f) = scanFuel (fuel+1) n f := by
  cases f with
  | atom a =>
    cases a with
    | eq s t =>
      change (readQF n (CoreTranslation.encodeCore (qfToCore (QF.atom (Atom.eq s t))))).map Sum.inl = _
      rw [readQF_encode]
      rfl
    | lt s t =>
      change (readQF n (CoreTranslation.encodeCore (qfToCore (QF.atom (Atom.lt s t))))).map Sum.inl = _
      rw [readQF_encode]
      rfl
    | cong k hk s t =>
      change (readQF n (CoreTranslation.encodeCore (qfToCore (QF.atom (Atom.cong k hk s t))))).map Sum.inl = _
      rw [readQF_encode]
      rfl
  | top =>
    change (readQF n (CoreTranslation.encodeCore (qfToCore (QF.top : QF n)))).map Sum.inl = _
    rw [readQF_encode]
    rfl
  | bot =>
    change (readQF n (CoreTranslation.encodeCore (qfToCore (QF.bot : QF n)))).map Sum.inl = _
    rw [readQF_encode]
    rfl
  | neg p => exact unaryTokens_encode _ _ p
  | conj p q => exact binaryTokens_encode .conj _ p q
  | disj p q => exact binaryTokens_encode .disj _ p q
  | imp p q => exact binaryTokens_encode .imp _ p q
  | iff p q => exact binaryTokens_encode .iff _ p q
  | ex p => exact unaryTokens_encode _ _ p
  | all p => exact unaryTokens_encode _ _ p

/-- Fuel is fixed in this family; the induction supplies both n and n+1. -/
theorem scanFuel_primrec (fuel n : ℕ) : Primrec (scanFuel fuel n) := by
  induction fuel generalizing n with
  | zero => exact Primrec.const none
  | succ fuel ih =>
    have h := (tokenStep_primrec n (scanFuel fuel n) (scanFuel fuel (n+1)) (ih n) (ih (n+1))).comp (core_token_encode_primrec n)
    exact Primrec.of_eq h (scanFuel_step fuel n)

theorem coreSize_positive {n : ℕ} (f : Formula n) : 0 < CoreTranslation.coreSize f := by
  cases f with
  | atom a => cases a <;> simp only [CoreTranslation.coreSize, CoreTranslation.atomSize] <;> omega
  | top | bot => exact Nat.zero_lt_one
  | neg p | ex p | all p => simp only [CoreTranslation.coreSize]; omega
  | conj p q | disj p q | imp p q | iff p q => simp only [CoreTranslation.coreSize]; omega

/-- A conservative sufficient bound; includes term sizes as well as formula nodes. -/
theorem scanFuel_sufficient (fuel n : ℕ) (f : Formula n) (hf : CoreTranslation.coreSize f ≤ fuel) :
    scanFuel fuel n f = some (YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f)) := by
  induction fuel generalizing n with
  | zero =>
    have hp := coreSize_positive f
    omega
  | succ fuel ih =>
    cases f with
    | atom a => rfl
    | top => rfl
    | bot => rfl
    | neg p =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      change (scanFuel fuel n p).map (YasuharaIterationBranches.underNegData n) = _
      rw [ih n p hp]
      exact congrArg some (YasuharaIterationBranches.underNeg_erase p (Yasuhara.Iteration.advance p))
    | conj p q =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      have hq : CoreTranslation.coreSize q ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      exact binaryScan_agrees .conj _ p q (Yasuhara.Iteration.advance p) (Yasuhara.Iteration.advance q) (ih n p hp) (ih n q hq)
    | disj p q =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      have hq : CoreTranslation.coreSize q ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      exact binaryScan_agrees .disj _ p q (Yasuhara.Iteration.advance p) (Yasuhara.Iteration.advance q) (ih n p hp) (ih n q hq)
    | imp p q =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      have hq : CoreTranslation.coreSize q ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      exact binaryScan_agrees .imp _ p q (Yasuhara.Iteration.advance p) (Yasuhara.Iteration.advance q) (ih n p hp) (ih n q hq)
    | iff p q =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      have hq : CoreTranslation.coreSize q ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      exact binaryScan_agrees .iff _ p q (Yasuhara.Iteration.advance p) (Yasuhara.Iteration.advance q) (ih n p hp) (ih n q hq)
    | ex p =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      change (scanFuel fuel (n+1) p).map (YasuharaIterationBranches.underExData n) = _
      rw [ih (n+1) p hp]
      exact congrArg some (YasuharaIterationBranches.underEx_erase p (Yasuhara.Iteration.advance p))
    | all p =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      change (scanFuel fuel (n+1) p).map (YasuharaIterationBranches.underAllData n) = _
      rw [ih (n+1) p hp]
      exact congrArg some (YasuharaIterationBranches.underAll_erase p (Yasuhara.Iteration.advance p))


/-- Successful mapping cannot change which input result was obtained. -/
theorem map_sound {α β : Type} (o : Option α) (f : α → β) (a : α)
    (ha : ∀ r, o = some r → r = a) (b : β) (h : o.map f = some b) : b = f a := by
  cases o with
  | none => simp at h
  | some r =>
    have he := ha r rfl
    subst r
    exact (Option.some.inj h).symm


theorem binaryScan_sound {n : ℕ} (op : Yasuhara.Iteration.Binary) (rec : Recursor n) (p q : Formula n)
    (a : Yasuhara.Iteration.Progress p) (b : Yasuhara.Iteration.Progress q)
    (ha : ∀ r, rec p = some r → r = YasuharaIterationBranches.erase a)
    (hb : ∀ r, rec q = some r → r = YasuharaIterationBranches.erase b)
    (r : Result n) (h : binaryScan n op rec (p,q) = some r) :
    r = YasuharaIterationBranches.erase (Yasuhara.Iteration.combine op p q a (fun _ => b)) := by
  unfold binaryScan at h
  cases hp : rec p with
  | none => simp [hp] at h
  | some u =>
    have he := ha u hp
    subst u
    rw [hp] at h
    change continueRight n op rec (p,q) (YasuharaIterationBranches.erase a) = some r at h
    cases a with
    | reduced g hc hd =>
      change some (Sum.inr (op.formula g q) : Result n) = some r at h
      exact (Option.some.inj h).symm
    | done v hc hz =>
      change (rec q).map (YasuharaIterationBranches.rightData n op p v) = some r at h
      have he := map_sound (rec q) (YasuharaIterationBranches.rightData n op p v) (YasuharaIterationBranches.erase b) hb r h
      cases b <;> exact he

/-- Every successful bounded scan is exact, even when the conservative bound is unmet. -/
theorem scanFuel_sound (fuel n : ℕ) (f : Formula n) (r : Result n)
    (h : scanFuel fuel n f = some r) : r = YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f) := by
  induction fuel generalizing n with
  | zero => simp [scanFuel] at h
  | succ fuel ih =>
    cases f with
    | atom a => exact (Option.some.inj h).symm
    | top => exact (Option.some.inj h).symm
    | bot => exact (Option.some.inj h).symm
    | neg p =>
      exact (map_sound _ (YasuharaIterationBranches.underNegData n) _ (ih n p) r h).trans
        (YasuharaIterationBranches.underNeg_erase p (Yasuhara.Iteration.advance p))
    | conj p q => exact binaryScan_sound .conj _ p q (Yasuhara.Iteration.advance p) (Yasuhara.Iteration.advance q) (ih n p) (ih n q) r h
    | disj p q => exact binaryScan_sound .disj _ p q (Yasuhara.Iteration.advance p) (Yasuhara.Iteration.advance q) (ih n p) (ih n q) r h
    | imp p q => exact binaryScan_sound .imp _ p q (Yasuhara.Iteration.advance p) (Yasuhara.Iteration.advance q) (ih n p) (ih n q) r h
    | iff p q => exact binaryScan_sound .iff _ p q (Yasuhara.Iteration.advance p) (Yasuhara.Iteration.advance q) (ih n p) (ih n q) r h
    | ex p =>
      exact (map_sound _ (YasuharaIterationBranches.underExData n) _ (ih (n+1) p) r h).trans
        (YasuharaIterationBranches.underEx_erase p (Yasuhara.Iteration.advance p))
    | all p =>
      exact (map_sound _ (YasuharaIterationBranches.underAllData n) _ (ih (n+1) p) r h).trans
        (YasuharaIterationBranches.underAll_erase p (Yasuhara.Iteration.advance p))

theorem scanFuel_valid (fuel n : ℕ) (f : Formula n) (r : Result n)
    (h : scanFuel fuel n f = some r) : YasuharaIterationBranches.Valid f r := by
  rw [scanFuel_sound fuel n f r h]
  exact YasuharaIterationBranches.erase_valid _

theorem scanFuel_done (fuel n : ℕ) (f : Formula n) (q : QF n)
    (h : scanFuel fuel n f = some (.inl q)) :
    (∀ ρ, q.eval ρ ↔ f.eval ρ) ∧ f.quantifierCount = 0 := scanFuel_valid fuel n f (.inl q) h

theorem scanFuel_reduced (fuel n : ℕ) (f g : Formula n)
    (h : scanFuel fuel n f = some (.inr g)) :
    Formula.Equiv g f ∧ g.quantifierCount + 1 = f.quantifierCount := scanFuel_valid fuel n f (.inr g) h

theorem successful_fuels_agree (fuel more n : ℕ) (f : Formula n) (r s : Result n)
    (hr : scanFuel fuel n f = some r) (hs : scanFuel more n f = some s) : r = s :=
  (scanFuel_sound fuel n f r hr).trans (scanFuel_sound more n f s hs).symm

/-- Derived fuel makes a total scan; no computability theorem for this wrapper is claimed. -/
def completeScan (n : ℕ) (f : Formula n) : Option (Result n) :=
  scanFuel (CoreTranslation.coreSize f) n f

theorem completeScan_eq (n : ℕ) (f : Formula n) :
    completeScan n f = some (YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f)) := scanFuel_sufficient _ n f (Nat.le_refl _)

theorem scanFuel_token_length (n : ℕ) (f : Formula n) :
    scanFuel (CoreTranslation.encodeCore f).length n f = some (YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f)) :=
  scanFuel_sufficient _ n f (CoreTranslation.coreSize_le_length f)

def scanNumber (fuel n : ℕ) (code : ℕ) : Option ℕ :=
  (Encodable.decode (α := Formula n) code).bind (fun f => (scanFuel fuel n f).map Encodable.encode)

theorem scanNumber_primrec (fuel n : ℕ) : Primrec (scanNumber fuel n) :=
  Primrec.option_bind Primrec.decode
    ((Primrec.option_map₁ Primrec.encode).comp ((scanFuel_primrec fuel n).comp Primrec.snd))

theorem scanNumber_encode (fuel n : ℕ) (f : Formula n) :
    scanNumber fuel n (Encodable.encode f) = (scanFuel fuel n f).map Encodable.encode := by
  unfold scanNumber
  rw [Encodable.encodek]
  rfl

theorem scanNumber_reject (fuel n code : ℕ) (h : Encodable.decode (α := Formula n) code = none) :
    scanNumber fuel n code = none := by unfold scanNumber; rw [h]; rfl

theorem scanNumber_decode (fuel n : ℕ) (f : Formula n) :
    (scanNumber fuel n (Encodable.encode f)).bind (Encodable.decode (α := Result n)) = scanFuel fuel n f := by
  rw [scanNumber_encode]
  cases h : scanFuel fuel n f with
  | none => rfl
  | some r => exact Encodable.encodek r

theorem scanNumber_sufficient (fuel n : ℕ) (f : Formula n) (hf : CoreTranslation.coreSize f ≤ fuel) :
    scanNumber fuel n (Encodable.encode f) = some (Encodable.encode (YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f))) := by
  rw [scanNumber_encode, scanFuel_sufficient fuel n f hf]
  rfl

theorem scanNumber_sound (fuel n code out : ℕ) (h : scanNumber fuel n code = some out) :
    ∃ f : Formula n, Encodable.decode code = some f ∧
      out = Encodable.encode (YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f)) ∧
      Encodable.decode out = some (YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f)) := by
  unfold scanNumber at h
  cases hd : Encodable.decode (α := Formula n) code with
  | none => simp [hd] at h
  | some f =>
    rw [hd] at h
    change (scanFuel fuel n f).map Encodable.encode = some out at h
    have ho := map_sound _ Encodable.encode _ (scanFuel_sound fuel n f) out h
    refine ⟨f, rfl, ho, ?_⟩
    rw [ho]
    exact Encodable.encodek _

theorem scanNumber_valid (fuel n code out : ℕ) (h : scanNumber fuel n code = some out) :
    ∃ (f : Formula n) (r : Result n), Encodable.decode code = some f ∧
      Encodable.decode out = some r ∧ YasuharaIterationBranches.Valid f r := by
  obtain ⟨f, hf, _, hr⟩ := scanNumber_sound fuel n code out h
  exact ⟨f, YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f), hf, hr, YasuharaIterationBranches.erase_valid _⟩

/-! Boundary regressions keep fuel and selection behavior explicit. -/
theorem zero_fuel (n : ℕ) (f : Formula n) : scanFuel 0 n f = none := rfl

theorem atom_one_fuel (n : ℕ) (a : Atom n) : scanFuel 1 n (.atom a) = some (.inl (.atom a)) := rfl

theorem top_one_fuel (n : ℕ) : scanFuel 1 n .top = some (.inl .top) := rfl

theorem bot_one_fuel (n : ℕ) : scanFuel 1 n .bot = some (.inl .bot) := rfl

theorem neg_one_fuel (n : ℕ) (p : Formula n) : scanFuel 1 n (.neg p) = none := rfl

theorem ex_one_fuel (n : ℕ) (p : Formula (n+1)) : scanFuel 1 n (.ex p) = none := rfl

theorem all_one_fuel (n : ℕ) (p : Formula (n+1)) : scanFuel 1 n (.all p) = none := rfl

theorem scope_zero_existential : scanFuel 2 0 (.ex .top) =
    some (.inr (Yasuhara.Step9.embedQF (Yasuhara.Step9.eliminateQF (QF.top : QF 1)))) := rfl

theorem scope_zero_universal : scanFuel 2 0 (.all .bot) =
    some (.inr (Yasuhara.Step9.embedQF (.neg (Yasuhara.Step9.eliminateQF (.neg (QF.bot : QF 1)))))) := rfl

theorem left_priority (fuel n : ℕ) (p q g : Formula n) (h : scanFuel fuel n p = some (.inr g)) :
    scanFuel (fuel+1) n (.conj p q) = some (.inr (.conj g q)) :=
  binaryScan_left .conj _ p q g h

/-- A left existential succeeds without inspecting an arbitrarily deep right sibling. -/
theorem left_skips_right (n : ℕ) (q : Formula n) :
    scanFuel 3 n (.conj (.ex .top) q) =
      some (.inr (.conj (Yasuhara.Step9.embedQF (Yasuhara.Step9.eliminateQF (QF.top : QF (n+1)))) q)) := rfl

theorem right_keeps_left (fuel n : ℕ) (p q g : Formula n) (a : QF n)
    (hp : scanFuel fuel n p = some (.inl a)) (hq : scanFuel fuel n q = some (.inr g)) :
    scanFuel (fuel+1) n (.conj p q) = some (.inr (.conj p g)) := by
  change binaryScan n .conj (scanFuel fuel n) (p,q) = _
  unfold binaryScan
  rw [hp]
  change (scanFuel fuel n q).map (YasuharaIterationBranches.rightData n .conj p a) = _
  rw [hq]
  rfl

theorem alternating_binders (n : ℕ) :
    scanFuel 3 n (.all (.ex .top)) =
      some (.inr (.all (Yasuhara.Step9.embedQF (Yasuhara.Step9.eliminateQF (QF.top : QF (n+2)))))) := rfl

end YuTong.Presburger.ComputabilityFoundation.YasuharaBoundedTraversal
