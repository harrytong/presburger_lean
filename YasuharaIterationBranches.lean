module

public import YasuharaStep9Computability
public import YasuharaIteration

/-!
Computable local branches for the existing proof-carrying iteration driver.
A data-only sum retains exact output syntax and progress status. Fixed-scope
classification here does not yet classify advance or the recursive finish.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaIterationBranches

abbrev ScanResult (n : ℕ) := QF n ⊕ Formula n

def erase {n : ℕ} {f : Formula n} : Yasuhara.Iteration.Progress f → ScanResult n
  | .done q _ _ => .inl q
  | .reduced g _ _ => .inr g

/-- Validity is separate from the data encoding; arbitrary sums carry no proof. -/
def Valid {n : ℕ} (f : Formula n) : ScanResult n → Prop
  | .inl q => (∀ ρ, q.eval ρ ↔ f.eval ρ) ∧ f.quantifierCount = 0
  | .inr g => Formula.Equiv g f ∧ g.quantifierCount + 1 = f.quantifierCount

theorem erase_valid {n : ℕ} {f : Formula n} (r : Yasuhara.Iteration.Progress f) : Valid f (erase r) := by
  cases r with
  | done q hc hz => exact ⟨hc, hz⟩
  | reduced g hc hd => exact ⟨hc, hd⟩

def recover {n : ℕ} {f : Formula n} (r : ScanResult n) (h : Valid f r) : Yasuhara.Iteration.Progress f :=
  match r with
  | .inl q => .done q h.1 h.2
  | .inr g => .reduced g h.1 h.2

theorem erase_recover {n : ℕ} {f : Formula n} (r : ScanResult n) (h : Valid f r) :
    erase (recover r h) = r := by cases r <;> rfl

theorem embedQF_eq {n : ℕ} (q : QF n) : Yasuhara.Step9.embedQF q = qfToCore q := by
  induction q <;> simp_all [Yasuhara.Step9.embedQF, qfToCore]

theorem embedQF_primrec (n : ℕ) : Primrec (@Yasuhara.Step9.embedQF n) :=
  Primrec.of_eq (qfToCore_primrec n) (fun q => (embedQF_eq q).symm)

theorem core_of_tokens {α : Type} [Primcodable α] {n : ℕ}
    (f : α → Formula n) (h : Primrec (fun a => CoreTranslation.encodeCore (f a))) : Primrec f := by
  apply Primrec.encode_iff.mp
  exact pack_primrec.comp h

theorem formula_neg_primrec (n : ℕ) : Primrec (@Formula.neg n) :=
  core_of_tokens _ (Primrec.list_cons.comp (Primrec.const Encoding.Token.neg) (core_token_encode_primrec n))

theorem formula_ex_primrec (n : ℕ) : Primrec (@Formula.ex n) :=
  core_of_tokens _ (Primrec.list_cons.comp (Primrec.const Encoding.Token.ex) (core_token_encode_primrec (n+1)))

theorem formula_all_primrec (n : ℕ) : Primrec (@Formula.all n) :=
  core_of_tokens _ (Primrec.list_cons.comp (Primrec.const Encoding.Token.all) (core_token_encode_primrec (n+1)))

theorem binary_formula_primrec (n : ℕ) (op : Yasuhara.Iteration.Binary) : Primrec₂ (@Yasuhara.Iteration.Binary.formula n op) := by
  cases op <;> apply core_of_tokens
  · exact Primrec.list_cons.comp (Primrec.const Encoding.Token.conj)
      (Primrec.list_append.comp ((core_token_encode_primrec n).comp Primrec.fst) ((core_token_encode_primrec n).comp Primrec.snd))
  · exact Primrec.list_cons.comp (Primrec.const Encoding.Token.disj)
      (Primrec.list_append.comp ((core_token_encode_primrec n).comp Primrec.fst) ((core_token_encode_primrec n).comp Primrec.snd))
  · exact Primrec.list_cons.comp (Primrec.const Encoding.Token.imp)
      (Primrec.list_append.comp ((core_token_encode_primrec n).comp Primrec.fst) ((core_token_encode_primrec n).comp Primrec.snd))
  · exact Primrec.list_cons.comp (Primrec.const Encoding.Token.iff)
      (Primrec.list_append.comp ((core_token_encode_primrec n).comp Primrec.fst) ((core_token_encode_primrec n).comp Primrec.snd))

theorem binary_qf_primrec (n : ℕ) (op : Yasuhara.Iteration.Binary) : Primrec₂ (@Yasuhara.Iteration.Binary.qf n op) := by
  cases op with
  | conj => exact qf_conj_primrec n
  | disj => exact qf_disj_primrec n
  | imp => exact (qf_disj_primrec n).comp ((qf_neg_primrec n).comp Primrec.fst) Primrec.snd
  | iff =>
    exact (qf_disj_primrec n).comp (qf_conj_primrec n)
      ((qf_conj_primrec n).comp ((qf_neg_primrec n).comp Primrec.fst) ((qf_neg_primrec n).comp Primrec.snd))

/-- Generic sum dispatch with explicit branch domains. -/
theorem sumElim_primrec {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    (f : α → γ) (g : β → γ) (hf : Primrec f) (hg : Primrec g) :
    Primrec (Sum.elim f g) := by
  have hl : Primrec₂ (fun (_ : α ⊕ β) (a : α) => f a) := hf.comp Primrec.snd
  have hr : Primrec₂ (fun (_ : α ⊕ β) (b : β) => g b) := hg.comp Primrec.snd
  have h := sumCase_primrec id (fun _ a => f a) (fun _ b => g b) Primrec.id hl hr
  exact Primrec.of_eq h (fun s => by cases s <;> rfl)

def underNegData (n : ℕ) : ScanResult n → ScanResult n :=
  Sum.elim (fun q => .inl (.neg q)) (fun g => .inr (.neg g))

theorem underNegData_primrec (n : ℕ) : Primrec (underNegData n) :=
  sumElim_primrec _ _ (sumLeft_primrec.comp (qf_neg_primrec n))
    (sumRight_primrec.comp (formula_neg_primrec n))

def underExData (n : ℕ) : ScanResult (n+1) → ScanResult n :=
  Sum.elim (fun q => .inr (Yasuhara.Step9.embedQF (Yasuhara.Step9.eliminateQF q))) (fun g => .inr (.ex g))

theorem underExData_primrec (n : ℕ) : Primrec (underExData n) :=
  sumElim_primrec _ _
    (sumRight_primrec.comp ((embedQF_primrec n).comp (YasuharaStep9Computability.eliminateQF_primrec n)))
    (sumRight_primrec.comp (formula_ex_primrec n))

def underAllData (n : ℕ) : ScanResult (n+1) → ScanResult n :=
  Sum.elim (fun q => .inr (Yasuhara.Step9.embedQF (.neg (Yasuhara.Step9.eliminateQF (.neg q))))) (fun g => .inr (.all g))

theorem underAllData_primrec (n : ℕ) : Primrec (underAllData n) :=
  sumElim_primrec _ _
    (sumRight_primrec.comp ((embedQF_primrec n).comp ((qf_neg_primrec n).comp
      ((YasuharaStep9Computability.eliminateQF_primrec n).comp (qf_neg_primrec (n+1))))))
    (sumRight_primrec.comp (formula_all_primrec n))

/-- p and q retain the original siblings; completed QF siblings are not substituted. -/
abbrev BinaryInput (n : ℕ) := Formula n × Formula n × ScanResult n × ScanResult n

def rightData (n : ℕ) (op : Yasuhara.Iteration.Binary) (p : Formula n) (a : QF n) : ScanResult n → ScanResult n :=
  Sum.elim (fun b => .inl (op.qf a b)) (fun g => .inr (op.formula p g))

def combineData (n : ℕ) (op : Yasuhara.Iteration.Binary) (p : BinaryInput n) : ScanResult n :=
  Sum.elim (fun a => rightData n op p.1 a p.2.2.2)
    (fun g => .inr (op.formula g p.2.1)) p.2.2.1

theorem rightData_primrec (n : ℕ) (op : Yasuhara.Iteration.Binary) :
    Primrec₂ (fun p : Formula n × QF n => rightData n op p.1 p.2) := by
  have hl : Primrec₂ (fun (p : Formula n × QF n) (b : QF n) => (Sum.inl (op.qf p.2 b) : ScanResult n)) :=
    sumLeft_primrec.comp ((binary_qf_primrec n op).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hr : Primrec₂ (fun (p : Formula n × QF n) (g : Formula n) => (Sum.inr (op.formula p.1 g) : ScanResult n)) :=
    sumRight_primrec.comp ((binary_formula_primrec n op).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact YasuharaStep3Computability.sumDispatch_primrec _ _ hl hr

theorem combineData_primrec (n : ℕ) (op : Yasuhara.Iteration.Binary) : Primrec (combineData n op) := by
  have hl : Primrec₂ (fun (p : BinaryInput n) (a : QF n) => rightData n op p.1 a p.2.2.2) :=
    (rightData_primrec n op).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hr : Primrec₂ (fun (p : BinaryInput n) (g : Formula n) => (Sum.inr (op.formula g p.2.1) : ScanResult n)) :=
    sumRight_primrec.comp ((binary_formula_primrec n op).comp Primrec.snd
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
  have h := sumCase_primrec (fun p : BinaryInput n => p.2.2.1) _ _
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hl hr
  exact Primrec.of_eq h (fun p => by rcases p with ⟨p,q,left,right⟩; cases left <;> rfl)

theorem underNeg_erase {n : ℕ} (p : Formula n) (r : Yasuhara.Iteration.Progress p) :
    underNegData n (erase r) = erase (Yasuhara.Iteration.underNeg p r) := by cases r <;> rfl

theorem underEx_erase {n : ℕ} (p : Formula (n+1)) (r : Yasuhara.Iteration.Progress p) :
    underExData n (erase r) = erase (Yasuhara.Iteration.underEx p r) := by cases r <;> rfl

theorem underAll_erase {n : ℕ} (p : Formula (n+1)) (r : Yasuhara.Iteration.Progress p) :
    underAllData n (erase r) = erase (Yasuhara.Iteration.underAll p r) := by cases r <;> rfl

theorem combine_erase {n : ℕ} (op : Yasuhara.Iteration.Binary) (p q : Formula n)
    (left : Yasuhara.Iteration.Progress p) (right : Unit → Yasuhara.Iteration.Progress q) :
    combineData n op (p,q,erase left,erase (right ())) = erase (Yasuhara.Iteration.combine op p q left right) := by
  cases left with
  | done a hc hz =>
    cases hr : right () <;>
      simp only [combineData, rightData, erase, Yasuhara.Iteration.combine, hr] <;> rfl
  | reduced g hc hd => rfl

theorem underNeg_valid {n : ℕ} (p : Formula n) (r : ScanResult n) (h : Valid p r) :
    Valid (.neg p) (underNegData n r) := by
  rw [← erase_recover r h, underNeg_erase]
  exact erase_valid _

theorem underEx_valid {n : ℕ} (p : Formula (n+1)) (r : ScanResult (n+1)) (h : Valid p r) :
    Valid (.ex p) (underExData n r) := by
  rw [← erase_recover r h, underEx_erase]
  exact erase_valid _

theorem underAll_valid {n : ℕ} (p : Formula (n+1)) (r : ScanResult (n+1)) (h : Valid p r) :
    Valid (.all p) (underAllData n r) := by
  rw [← erase_recover r h, underAll_erase]
  exact erase_valid _

theorem combine_valid {n : ℕ} (op : Yasuhara.Iteration.Binary) (p q : Formula n) (a b : ScanResult n)
    (ha : Valid p a) (hb : Valid q b) : Valid (op.formula p q) (combineData n op (p,q,a,b)) := by
  have he := combine_erase op p q (recover a ha) (fun _ => recover b hb)
  rw [erase_recover, erase_recover] at he
  rw [he]
  exact erase_valid _

/-- A reduced left child makes the right result irrelevant. -/
theorem left_priority {n : ℕ} (op : Yasuhara.Iteration.Binary) (p q g : Formula n) (a b : ScanResult n) :
    combineData n op (p,q,.inr g,a) = combineData n op (p,q,.inr g,b) := rfl

theorem right_preserves_original_left {n : ℕ} (op : Yasuhara.Iteration.Binary) (p q g : Formula n) (a : QF n) :
    combineData n op (p,q,.inl a,.inr g) = .inr (op.formula p g) := rfl

theorem done_binary {n : ℕ} (op : Yasuhara.Iteration.Binary) (p q : Formula n) (a b : QF n) :
    combineData n op (p,q,.inl a,.inl b) = .inl (op.qf a b) := rfl

/-- A reusable numeric wrapper; it validates data encoding, not semantic validity. -/
def liftNumber {α β : Type} [Encodable α] [Encodable β] (f : α → β) (code : ℕ) : Option ℕ :=
  (Encodable.decode (α := α) code).map (fun a => Encodable.encode (f a))

theorem liftNumber_primrec {α β : Type} [Primcodable α] [Primcodable β]
    (f : α → β) (hf : Primrec f) : Primrec (liftNumber f) :=
  Primrec.option_map Primrec.decode (Primrec.encode.comp (hf.comp Primrec.snd))

theorem liftNumber_encode {α β : Type} [Encodable α] [Encodable β] (f : α → β) (a : α) :
    liftNumber f (Encodable.encode a) = some (Encodable.encode (f a)) := by
  exact congrArg (fun r : Option α => r.map (fun x => Encodable.encode (f x))) (Encodable.encodek a)

theorem liftNumber_decode {α β : Type} [Encodable α] [Encodable β] (f : α → β) (a : α) :
    (liftNumber f (Encodable.encode a)).bind (Encodable.decode (α := β)) = some (f a) := by
  rw [liftNumber_encode]
  exact Encodable.encodek _

theorem liftNumber_reject {α β : Type} [Encodable α] [Encodable β] (f : α → β) (code : ℕ)
    (h : Encodable.decode (α := α) code = none) : liftNumber f code = none := by simp [liftNumber, h]

theorem liftNumber_sound {α β : Type} [Encodable α] [Encodable β] (f : α → β) (code out : ℕ)
    (h : liftNumber f code = some out) :
    ∃ a : α, Encodable.decode code = some a ∧ out = Encodable.encode (f a) ∧
      Encodable.decode (α := β) out = some (f a) := by
  cases hd : Encodable.decode (α := α) code with
  | none => simp [liftNumber, hd] at h
  | some a =>
    have he : Encodable.encode (f a) = out := by simpa [liftNumber, hd] using h
    refine ⟨a, ?_, he.symm, ?_⟩
    · simp
    · rw [← he]
      exact Encodable.encodek _

def negNumber (n : ℕ) : ℕ → Option ℕ := liftNumber (underNegData n)
def exNumber (n : ℕ) : ℕ → Option ℕ := liftNumber (underExData n)
def allNumber (n : ℕ) : ℕ → Option ℕ := liftNumber (underAllData n)
def binaryNumber (n : ℕ) (op : Yasuhara.Iteration.Binary) : ℕ → Option ℕ := liftNumber (combineData n op)

theorem negNumber_primrec (n : ℕ) : Primrec (negNumber n) := liftNumber_primrec _ (underNegData_primrec n)
theorem exNumber_primrec (n : ℕ) : Primrec (exNumber n) := liftNumber_primrec _ (underExData_primrec n)
theorem allNumber_primrec (n : ℕ) : Primrec (allNumber n) := liftNumber_primrec _ (underAllData_primrec n)
theorem binaryNumber_primrec (n : ℕ) (op : Yasuhara.Iteration.Binary) : Primrec (binaryNumber n op) := liftNumber_primrec _ (combineData_primrec n op)

theorem negNumber_progress {n : ℕ} (p : Formula n) (r : Yasuhara.Iteration.Progress p) :
    (negNumber n (Encodable.encode (erase r))).bind (Encodable.decode (α := ScanResult n)) = some (erase (Yasuhara.Iteration.underNeg p r)) := by
  change (liftNumber (underNegData n) (Encodable.encode (erase r))).bind _ = _
  rw [liftNumber_decode, underNeg_erase]

theorem exNumber_progress {n : ℕ} (p : Formula (n+1)) (r : Yasuhara.Iteration.Progress p) :
    (exNumber n (Encodable.encode (erase r))).bind (Encodable.decode (α := ScanResult n)) = some (erase (Yasuhara.Iteration.underEx p r)) := by
  change (liftNumber (underExData n) (Encodable.encode (erase r))).bind _ = _
  rw [liftNumber_decode, underEx_erase]

theorem allNumber_progress {n : ℕ} (p : Formula (n+1)) (r : Yasuhara.Iteration.Progress p) :
    (allNumber n (Encodable.encode (erase r))).bind (Encodable.decode (α := ScanResult n)) = some (erase (Yasuhara.Iteration.underAll p r)) := by
  change (liftNumber (underAllData n) (Encodable.encode (erase r))).bind _ = _
  rw [liftNumber_decode, underAll_erase]

theorem binaryNumber_progress {n : ℕ} (op : Yasuhara.Iteration.Binary) (p q : Formula n)
    (a : Yasuhara.Iteration.Progress p) (b : Unit → Yasuhara.Iteration.Progress q) :
    (binaryNumber n op (Encodable.encode (p,q,erase a,erase (b ())))).bind (Encodable.decode (α := ScanResult n)) =
      some (erase (Yasuhara.Iteration.combine op p q a b)) := by
  change (liftNumber (combineData n op) (Encodable.encode (p,q,erase a,erase (b ())))).bind _ = _
  rw [liftNumber_decode, combine_erase]

theorem exNumber_valid {n : ℕ} (code out : ℕ) (p : Formula (n+1)) (r : ScanResult (n+1))
    (hd : Encodable.decode code = some r) (hv : Valid p r) (h : exNumber n code = some out) :
    ∃ s : ScanResult n, Encodable.decode out = some s ∧ Valid (.ex p) s := by
  obtain ⟨a, ha, _, ho⟩ := liftNumber_sound (underExData n) code out h
  have he : a = r := Option.some.inj (ha.symm.trans hd)
  subst a
  exact ⟨underExData n r, ho, underEx_valid p r hv⟩

theorem allNumber_valid {n : ℕ} (code out : ℕ) (p : Formula (n+1)) (r : ScanResult (n+1))
    (hd : Encodable.decode code = some r) (hv : Valid p r) (h : allNumber n code = some out) :
    ∃ s : ScanResult n, Encodable.decode out = some s ∧ Valid (.all p) s := by
  obtain ⟨a, ha, _, ho⟩ := liftNumber_sound (underAllData n) code out h
  have he : a = r := Option.some.inj (ha.symm.trans hd)
  subst a
  exact ⟨underAllData n r, ho, underAll_valid p r hv⟩

/-! Exact boundary regressions: output status and original sibling retention. -/
theorem existential_done (n : ℕ) (q : QF (n+1)) :
    underExData n (.inl q) = .inr (Yasuhara.Step9.embedQF (Yasuhara.Step9.eliminateQF q)) := rfl

theorem universal_done (n : ℕ) (q : QF (n+1)) :
    underAllData n (.inl q) = .inr (Yasuhara.Step9.embedQF (.neg (Yasuhara.Step9.eliminateQF (.neg q)))) := rfl

theorem existential_descendant (n : ℕ) (g : Formula (n+1)) : underExData n (.inr g) = .inr (.ex g) := rfl

theorem universal_descendant (n : ℕ) (g : Formula (n+1)) : underAllData n (.inr g) = .inr (.all g) := rfl

theorem implication_done (n : ℕ) (p q : Formula n) (a b : QF n) :
    combineData n .imp (p,q,.inl a,.inl b) = .inl (.disj (.neg a) b) := rfl

theorem iff_done (n : ℕ) (p q : Formula n) (a b : QF n) :
    combineData n .iff (p,q,.inl a,.inl b) = .inl (.disj (.conj a b) (.conj (.neg a) (.neg b))) := rfl

theorem scope_zero_ex (q : QF 1) :
    (exNumber 0 (Encodable.encode (Sum.inl q : ScanResult 1))).bind (Encodable.decode (α := ScanResult 0)) =
      some (.inr (Yasuhara.Step9.embedQF (Yasuhara.Step9.eliminateQF q))) := liftNumber_decode _ _

theorem scope_zero_all (q : QF 1) :
    (allNumber 0 (Encodable.encode (Sum.inl q : ScanResult 1))).bind (Encodable.decode (α := ScanResult 0)) =
      some (.inr (Yasuhara.Step9.embedQF (.neg (Yasuhara.Step9.eliminateQF (.neg q))))) := liftNumber_decode _ _

end YuTong.Presburger.ComputabilityFoundation.YasuharaIterationBranches
