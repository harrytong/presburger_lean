module

public import FormulaRecursionComputability

/-!
Computability of the existing truth checkers, through closed QF evaluation.
No truth predicate is used to define an encoding or assumed to be computable.
The final theorems concern the existing Encoding.checkEncoded and checkNumber.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

namespace YuTong.Presburger.ComputabilityFoundation
namespace TruthChecker

def weight (tag : Encoding.Token) : ℕ := if tag = .succ then 1 else 0

theorem weight_primrec : Primrec weight :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const Encoding.Token.succ))
    (Primrec.const 1) (Primrec.const 0)

def succCount (code : TermTokens) : ℕ := code.foldr (fun tag count => weight tag + count) 0

theorem succCount_primrec : Primrec succCount := by
  have hs : Primrec₂ (fun (_ : TermTokens) (p : Encoding.Token × ℕ) => weight p.1 + p.2) :=
    Primrec.nat_add.comp (weight_primrec.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const 0) hs

theorem succCount_append (s t : TermTokens) : succCount (s ++ t) = succCount s + succCount t := by
  induction s with
  | nil => simp [succCount]
  | cons tag s ih =>
    change weight tag + succCount (s ++ t) = (weight tag + succCount s) + succCount t
    rw [ih, Nat.add_assoc]

/-- No variables exist in Term 0. Fixed scalar multiplication is already
expanded as addition in this syntax. -/
theorem succCount_encode (t : Term 0) : succCount (Encoding.encodeTerm t) = t.eval emptyEnv := by
  induction t with
  | zero => rfl
  | var i => exact Fin.elim0 i
  | succ t ih =>
    change 1 + succCount (Encoding.encodeTerm t) = t.eval emptyEnv + 1
    rw [ih, Nat.add_comm]
  | add s t hs ht =>
    change 0 + succCount (Encoding.encodeTerm s ++ Encoding.encodeTerm t) = s.eval emptyEnv + t.eval emptyEnv
    rw [Nat.zero_add, succCount_append, hs, ht]

theorem closedTerm_eval_primrec : Primrec (fun t : Term 0 => t.eval emptyEnv) :=
  Primrec.of_eq (succCount_primrec.comp (term_token_encode_primrec 0)) succCount_encode

def eqBool (a b : ℕ) : Bool := if a = b then true else false
def ltBool (a b : ℕ) : Bool := if a < b then true else false
def congBool (k : ℕ) (v : ℕ × ℕ) : Bool := eqBool (v.1 % k) (v.2 % k)

theorem eqBool_primrec : Primrec₂ eqBool :=
  Primrec.ite Primrec.eq (Primrec.const true) (Primrec.const false)

theorem ltBool_primrec : Primrec₂ ltBool :=
  Primrec.ite Primrec.nat_lt (Primrec.const true) (Primrec.const false)

theorem congBool_primrec : Primrec₂ congBool :=
  eqBool_primrec.comp
    (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
    (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)

def atomCheck : Atom 0 → Bool
  | .eq s t => eqBool (s.eval emptyEnv) (t.eval emptyEnv)
  | .lt s t => ltBool (s.eval emptyEnv) (t.eval emptyEnv)
  | .cong k _ s t => congBool k (s.eval emptyEnv, t.eval emptyEnv)

theorem atomCheck_correct (a : Atom 0) : atomCheck a = true ↔ a.eval emptyEnv := by
  cases a <;> simp [atomCheck, eqBool, ltBool, congBool, Atom.eval, Cong]

def qfCheck : QF 0 → Bool
  | .atom a => atomCheck a
  | .top => true
  | .bot => false
  | .neg p => !(qfCheck p)
  | .conj p q => qfCheck p && qfCheck q
  | .disj p q => qfCheck p || qfCheck q

theorem qfCheck_correct (q : QF 0) : qfCheck q = true ↔ q.eval emptyEnv := by
  induction q with
  | atom a => exact atomCheck_correct a
  | top => simp [qfCheck, QF.eval]
  | bot => simp [qfCheck, QF.eval]
  | neg p ih =>
    change (!(qfCheck p)) = true ↔ ¬ p.eval emptyEnv
    cases hp : qfCheck p <;> simp_all
  | conj p q hp hq => simp [qfCheck, QF.eval, hp, hq]
  | disj p q hp hq => simp [qfCheck, QF.eval, hp, hq]

theorem bool_eq_of_true_iff (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem qfCheck_eq_existing (q : QF 0) : qfCheck q = q.check emptyEnv :=
  bool_eq_of_true_iff _ _ ((qfCheck_correct q).trans (QF.check_correct q emptyEnv).symm)

/-- Parse just the two terms of an atom, allowing subsequent formula tokens. -/
def readValues (code : TermTokens) : Option (ℕ × ℕ) :=
  (parseTermFromInput 0 code).bind (fun p =>
    (parseTermFromInput 0 p.2).map (fun q => (succCount p.1, succCount q.1)))

theorem readValues_primrec : Primrec readValues := by
  have hg : Primrec₂ (fun (_ : TermTokens) (p : TermTokenPair) =>
      (parseTermFromInput 0 p.2).map (fun q => (succCount p.1, succCount q.1))) :=
    Primrec.option_map
      (parseTermFromInput_primrec.comp (Primrec.const 0) (Primrec.snd.comp Primrec.snd))
      ((succCount_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
        (succCount_primrec.comp (Primrec.fst.comp Primrec.snd)))
  exact Primrec.option_bind (parseTermFromInput_primrec.comp (Primrec.const 0) Primrec.id) hg

theorem readValues_encode (s t : Term 0) (rest : TermTokens) :
    readValues (Encoding.encodeTerm s ++ (Encoding.encodeTerm t ++ rest)) =
      some (s.eval emptyEnv, t.eval emptyEnv) := by
  unfold readValues
  rw [parseTermFromInput_encode s (Encoding.encodeTerm t ++ rest)]
  change (parseTermFromInput 0 (Encoding.encodeTerm t ++ rest)).map
    (fun q => (succCount (Encoding.encodeTerm s), succCount q.1)) = _
  rw [parseTermFromInput_encode t rest]
  change some (succCount (Encoding.encodeTerm s), succCount (Encoding.encodeTerm t)) = _
  rw [succCount_encode, succCount_encode]

def compareValue (less : Bool) (code : TermTokens) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (readValues code) false
    (fun v => if less then ltBool v.1 v.2 else eqBool v.1 v.2)

theorem compareValue_primrec (less : Bool) : Primrec (compareValue less) := by
  have hg : Primrec₂ (fun (_ : TermTokens) (v : ℕ × ℕ) =>
      if less then ltBool v.1 v.2 else eqBool v.1 v.2) := by
    cases less with
    | false => exact eqBool_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
    | true => exact ltBool_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.option_casesOn readValues_primrec (Primrec.const false) hg

def congruenceValue (k : ℕ) (code : TermTokens) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (readValues code) false (congBool k)

theorem congruenceValue_primrec : Primrec₂ congruenceValue :=
  Primrec.option_casesOn (readValues_primrec.comp Primrec.snd) (Primrec.const false)
    (congBool_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

def congruence (code : TermTokens) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (Encoding.readIndex code) false
    (fun p => congruenceValue p.1 p.2)

theorem congruence_primrec : Primrec congruence :=
  Primrec.option_casesOn readIndex_primrec (Primrec.const false)
    (congruenceValue_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem compareValue_encode (less : Bool) (s t : Term 0) (rest : TermTokens) :
    compareValue less (Encoding.encodeTerm s ++ (Encoding.encodeTerm t ++ rest)) =
      if less then ltBool (s.eval emptyEnv) (t.eval emptyEnv) else eqBool (s.eval emptyEnv) (t.eval emptyEnv) := by
  unfold compareValue
  exact congrArg (fun result : Option (ℕ × ℕ) =>
    Option.casesOn (motive := fun _ => Bool) result false
      (fun v => if less then ltBool v.1 v.2 else eqBool v.1 v.2)) (readValues_encode s t rest)

theorem congruence_encode (k : ℕ) (s t : Term 0) (rest : TermTokens) :
    congruence (Encoding.encodeIndex k ++ (Encoding.encodeTerm s ++ (Encoding.encodeTerm t ++ rest))) =
      congBool k (s.eval emptyEnv, t.eval emptyEnv) := by
  unfold congruence
  rw [Encoding.readIndex_encode]
  change congruenceValue k (Encoding.encodeTerm s ++ (Encoding.encodeTerm t ++ rest)) = _
  unfold congruenceValue
  exact congrArg (fun result : Option (ℕ × ℕ) =>
    Option.casesOn (motive := fun _ => Bool) result false (congBool k)) (readValues_encode s t rest)

theorem not_primrec : Primrec Bool.not := by
  have h : Primrec (fun b : Bool => if b = true then false else true) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true)) (Primrec.const false) (Primrec.const true)
  exact Primrec.of_eq h (fun b => by cases b <;> rfl)

theorem or_primrec : Primrec₂ Bool.or := by
  have h : Primrec (fun p : Bool × Bool => if p.1 = true then true else p.2) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) (Primrec.const true) Primrec.snd
  exact Primrec.of_eq h (fun p => by cases p with | mk a b => cases a <;> rfl)

def combine (isConj : Bool) (a b : Bool) : Bool := if isConj then a && b else a || b

theorem combine_primrec (isConj : Bool) : Primrec₂ (combine isConj) := by
  cases isConj with
  | false => exact or_primrec
  | true => exact boolAnd_primrec

def binary (rec : TermTokens → Bool) (isConj : Bool) (code : TermTokens) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (dnfSkipCore 0 code) false
    (fun rest => combine isConj (rec code) (rec rest))

theorem binary_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → TermTokens → Bool) (hr : Primrec₂ rec) (isConj : Bool) :
    Primrec₂ (fun a code => binary (rec a) isConj code) := by
  have hg : Primrec₂ (fun (a : α × TermTokens) rest => combine isConj (rec a.1 a.2) (rec a.1 rest)) :=
    (combine_primrec isConj).comp
      (hr.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      (hr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_casesOn ((dnfSkipCore_primrec 0).comp Primrec.snd) (Primrec.const false) hg

def escapeHead (p : Encoding.Token × TermTokens) : Bool :=
  if p.1 = .zero then true
  else if p.1 = .eq then compareValue true p.2
  else if p.1 = .var then congruence p.2
  else false

def escape (code : TermTokens) : Bool := List.casesOn code false (fun tag tail => escapeHead (tag, tail))

theorem escapeHead_primrec : Primrec escapeHead :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.zero)) (Primrec.const true)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.eq))
      ((compareValue_primrec true).comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.var))
        (congruence_primrec.comp Primrec.snd) (Primrec.const false)))

theorem escape_primrec : Primrec escape :=
  Primrec.list_casesOn Primrec.id (Primrec.const false) (escapeHead_primrec.comp Primrec.snd)

def headStep (rec : TermTokens → Bool) (p : Encoding.Token × TermTokens) : Bool :=
  if p.1 = .eq then compareValue false p.2
  else if p.1 = .indexStep then escape p.2
  else if p.1 = .neg then !(rec p.2)
  else if p.1 = .conj then binary rec true p.2
  else if p.1 = .disj then binary rec false p.2
  else false

def step (rec : TermTokens → Bool) (code : TermTokens) : Bool :=
  List.casesOn code false (fun tag tail => headStep rec (tag, tail))

def approx : ℕ → TermTokens → Bool
  | 0, _ => false
  | fuel + 1, code => step (approx fuel) code

theorem headStep_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → TermTokens → Bool) (hr : Primrec₂ rec) :
    Primrec₂ (fun a p => headStep (rec a) p) := by
  have ht : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.eq)) ((compareValue_primrec false).comp hc)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.indexStep)) (escape_primrec.comp hc)
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.neg)) (not_primrec.comp (hr.comp Primrec.fst hc))
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.conj))
          ((binary_parameterized_primrec rec hr true).comp Primrec.fst hc)
          (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.disj))
            ((binary_parameterized_primrec rec hr false).comp Primrec.fst hc) (Primrec.const false)))))

theorem step_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → TermTokens → Bool) (hr : Primrec₂ rec) :
    Primrec₂ (fun a code => step (rec a) code) :=
  Primrec.list_casesOn Primrec.snd (Primrec.const false)
    ((headStep_parameterized_primrec rec hr).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem step_atom (rec : TermTokens → Bool) (a : Atom 0) (rest : TermTokens) :
    step rec (CoreTranslation.encodeAtom a ++ rest) = atomCheck a := by
  cases a with
  | eq s t =>
    change compareValue false ((Encoding.encodeTerm s ++ Encoding.encodeTerm t) ++ rest) = _
    rw [List.append_assoc]
    exact compareValue_encode false s t rest
  | lt s t =>
    change compareValue true ((Encoding.encodeTerm s ++ Encoding.encodeTerm t) ++ rest) = _
    rw [List.append_assoc]
    exact compareValue_encode true s t rest
  | cong k hk s t =>
    change congruence (((Encoding.encodeIndex k ++ Encoding.encodeTerm s) ++ Encoding.encodeTerm t) ++ rest) = _
    simp only [List.append_assoc]
    exact congruence_encode k s t rest

theorem step_conj (rec : TermTokens → Bool) (p q : QF 0) (rest : TermTokens) :
    step rec (UniformElimination.encodeQF (.conj p q) ++ rest) =
      (rec (UniformElimination.encodeQF p ++ (UniformElimination.encodeQF q ++ rest)) &&
        rec (UniformElimination.encodeQF q ++ rest)) := by
  change binary rec true ((UniformElimination.encodeQF p ++ UniformElimination.encodeQF q) ++ rest) = _
  rw [List.append_assoc]
  unfold binary
  exact congrArg (fun result : Option TermTokens =>
    Option.casesOn (motive := fun _ => Bool) result false
      (fun tail => combine true (rec (UniformElimination.encodeQF p ++ (UniformElimination.encodeQF q ++ rest)))
        (rec tail))) (dnfSkipCore_encode (qfToCore p) (UniformElimination.encodeQF q ++ rest))

theorem step_disj (rec : TermTokens → Bool) (p q : QF 0) (rest : TermTokens) :
    step rec (UniformElimination.encodeQF (.disj p q) ++ rest) =
      (rec (UniformElimination.encodeQF p ++ (UniformElimination.encodeQF q ++ rest)) ||
        rec (UniformElimination.encodeQF q ++ rest)) := by
  change binary rec false ((UniformElimination.encodeQF p ++ UniformElimination.encodeQF q) ++ rest) = _
  rw [List.append_assoc]
  unfold binary
  exact congrArg (fun result : Option TermTokens =>
    Option.casesOn (motive := fun _ => Bool) result false
      (fun tail => combine false (rec (UniformElimination.encodeQF p ++ (UniformElimination.encodeQF q ++ rest)))
        (rec tail))) (dnfSkipCore_encode (qfToCore p) (UniformElimination.encodeQF q ++ rest))

theorem approx_encode (fuel : ℕ) (q : QF 0) (rest : TermTokens)
    (hf : CoreTranslation.coreSize (qfToCore q) ≤ fuel) :
    approx fuel (UniformElimination.encodeQF q ++ rest) = qfCheck q := by
  induction fuel generalizing q rest with
  | zero => have hp := qfCoreSize_pos q; omega
  | succ fuel ih =>
    cases q with
    | atom a => exact step_atom _ a rest
    | top => rfl
    | bot => rfl
    | neg p =>
      have hp : CoreTranslation.coreSize (qfToCore p) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      change Bool.not (approx fuel (UniformElimination.encodeQF p ++ rest)) = Bool.not (qfCheck p)
      exact congrArg Bool.not (ih p rest hp)
    | conj p q =>
      have hp : CoreTranslation.coreSize (qfToCore p) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      have hq : CoreTranslation.coreSize (qfToCore q) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      change step (approx fuel) (UniformElimination.encodeQF (.conj p q) ++ rest) = _
      rw [step_conj]
      exact congrArg₂ Bool.and (ih p _ hp) (ih q rest hq)
    | disj p q =>
      have hp : CoreTranslation.coreSize (qfToCore p) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      have hq : CoreTranslation.coreSize (qfToCore q) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      change step (approx fuel) (UniformElimination.encodeQF (.disj p q) ++ rest) = _
      rw [step_disj]
      exact congrArg₂ Bool.or (ih p _ hp) (ih q rest hq)

abbrev Table := List (TermTokens × Bool)
instance tablePrimcodable : Primcodable Table := inferInstance

def lookup (table : Table) (code : TermTokens) : Bool :=
  table.foldr (fun p answer => if p.1 = code then p.2 else answer) false

theorem lookup_primrec : Primrec₂ lookup := by
  have hs : Primrec₂ (fun (a : Table × TermTokens) (p : (TermTokens × Bool) × Bool) =>
      if p.1.1 = a.2 then p.1.2 else p.2) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const false) hs

theorem lookup_map (codes : List TermTokens) (f : TermTokens → Bool) (code : TermTokens) (h : code ∈ codes) :
    lookup (codes.map (fun s => (s, f s))) code = f code := by
  induction codes generalizing code with
  | nil => simp at h
  | cons s codes ih =>
    by_cases hs : s = code
    · subst s
      simp [lookup]
    · have hc : code ∈ codes := by
        rcases List.mem_cons.mp h with he | hm
        · exact False.elim (hs he.symm)
        · exact hm
      simpa [lookup, hs] using ih code hc

def tableUpdate (root : TermTokens) (table : Table) : Table :=
  (tokenSuffixes root).map (fun code => (code, step (lookup table) code))

theorem tableUpdate_primrec : Primrec₂ tableUpdate := by
  have hr : Primrec₂ (fun (a : TermTokens × Table) code => lookup a.2 code) :=
    lookup_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hs := step_parameterized_primrec (fun (a : TermTokens × Table) code => lookup a.2 code) hr
  exact Primrec.list_map (tokenSuffixes_primrec.comp Primrec.fst) (Primrec.snd.pair hs)

def table (fuel : ℕ) (root : TermTokens) : Table :=
  Nat.rec (motive := fun _ => Table) [] (fun _ acc => tableUpdate root acc) fuel

theorem table_primrec : Primrec₂ (fun (root : TermTokens) fuel => table fuel root) := by
  have hs : Primrec₂ (fun (root : TermTokens) (r : ℕ × Table) => tableUpdate root r.2) :=
    tableUpdate_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec (Primrec.const ([] : Table)) hs

theorem binary_ext (isConj : Bool) (f g : TermTokens → Bool) (root code : TermTokens)
    (hcode : TokenSuffix code root) (h : ∀ s, TokenSuffix s root → f s = g s) :
    binary f isConj code = binary g isConj code := by
  unfold binary
  cases hp : dnfSkipCore 0 code with
  | none => rfl
  | some rest =>
    have hr : TokenSuffix rest root := tokenSuffix_trans (dnfSkipCore_suffix 0 code rest hp) hcode
    change combine isConj (f code) (f rest) = combine isConj (g code) (g rest)
    rw [h code hcode, h rest hr]

theorem step_ext (f g : TermTokens → Bool) (root code : TermTokens)
    (hcode : TokenSuffix code root) (h : ∀ s, TokenSuffix s root → f s = g s) :
    step f code = step g code := by
  cases code with
  | nil => rfl
  | cons tag tail =>
    have ht : TokenSuffix tail root := tokenSuffix_trans (tokenSuffix_tail tag tail) hcode
    cases tag with
    | neg =>
      change Bool.not (f tail) = Bool.not (g tail)
      exact congrArg Bool.not (h tail ht)
    | conj => exact binary_ext true f g root tail ht h
    | disj => exact binary_ext false f g root tail ht h
    | zero | var | indexStep | indexEnd | succ | add | eq | imp | iff | ex | all => rfl

theorem table_correct (fuel : ℕ) (root code : TermTokens) (hcode : TokenSuffix code root) :
    lookup (table fuel root) code = approx fuel code := by
  induction fuel generalizing code with
  | zero => rfl
  | succ fuel ih =>
    change lookup (tableUpdate root (table fuel root)) code = _
    unfold tableUpdate
    rw [lookup_map _ _ code (tokenSuffixes_complete hcode)]
    exact step_ext (lookup (table fuel root)) (approx fuel) root code hcode (fun s hs => ih s hs)

def uniformApprox (p : ℕ × TermTokens) : Bool := lookup (table p.1 p.2) p.2

theorem uniformApprox_primrec : Primrec uniformApprox :=
  lookup_primrec.comp (table_primrec.comp Primrec.snd Primrec.fst) Primrec.snd

theorem uniformApprox_correct (p : ℕ × TermTokens) : uniformApprox p = approx p.1 p.2 :=
  table_correct p.1 p.2 p.2 (tokenSuffix_refl p.2)

theorem approx_uniform_primrec : Primrec₂ approx :=
  Primrec.of_eq uniformApprox_primrec uniformApprox_correct

def evaluateCode (code : TermTokens) : Bool := approx (code.length + 1) code

theorem evaluateCode_primrec : Primrec evaluateCode :=
  approx_uniform_primrec.comp (Primrec.succ.comp Primrec.list_length) Primrec.id

theorem evaluateCode_encode (q : QF 0) : evaluateCode (UniformElimination.encodeQF q) = qfCheck q := by
  have hf : CoreTranslation.coreSize (qfToCore q) ≤ (UniformElimination.encodeQF q).length + 1 :=
    Nat.le_trans (CoreTranslation.coreSize_le_length (qfToCore q)) (Nat.le_succ _)
  have he := approx_encode ((UniformElimination.encodeQF q).length + 1) q [] hf
  simpa only [evaluateCode, List.append_nil] using he

theorem qfCheck_primrec : Primrec qfCheck := by
  have he : Primrec (fun q : QF 0 => UniformElimination.encodeQF q) :=
    (core_token_encode_primrec 0).comp (qfToCore_primrec 0)
  exact Primrec.of_eq (evaluateCode_primrec.comp he) evaluateCode_encode

theorem closedQFCheck_primrec : Primrec (fun q : QF 0 => q.check emptyEnv) :=
  Primrec.of_eq qfCheck_primrec qfCheck_eq_existing

/-- Evaluation is composed with the very transformation already verified. -/
def sentenceCheck (f : Sentence) : Bool := qfCheck (paperQuantifierFree f)

theorem sentenceCheck_primrec : Primrec sentenceCheck :=
  qfCheck_primrec.comp (FormulaRecursion.paperQuantifierFree_primrec 0)

theorem sentenceCheck_correct (f : Sentence) : sentenceCheck f = true ↔ TrueInN f :=
  (qfCheck_correct (paperQuantifierFree f)).trans (paperQuantifierFree_correct f emptyEnv).symm

theorem sentenceCheck_eq_existing (f : Sentence) : sentenceCheck f = paperCheckSentence f :=
  bool_eq_of_true_iff _ _ ((sentenceCheck_correct f).trans (paperCheckSentence_correct f).symm)

theorem paperCheckSentence_primrec : Primrec paperCheckSentence :=
  Primrec.of_eq sentenceCheck_primrec sentenceCheck_eq_existing

theorem paperCheckSentence_computable : Computable paperCheckSentence := paperCheckSentence_primrec.to_comp

theorem originalCheckSentence_primrec : Primrec Original.checkSentence :=
  paperCheckSentence_primrec.comp (toCore_primrec 0)

theorem originalCheckSentence_computable : Computable Original.checkSentence := originalCheckSentence_primrec.to_comp

/-- This is the original token checker from FormulaEncoding, not a new
replacement specification. It rejects malformed input as false. -/
theorem checkEncoded_primrec : Primrec Encoding.checkEncoded := by
  have h : Primrec (fun code : TermTokens =>
      Option.casesOn (motive := fun _ => Bool) (Encoding.decode 0 code) false Original.checkSentence) :=
    Primrec.option_casesOn (syntax_token_decode_primrec 0) (Primrec.const false)
      (originalCheckSentence_primrec.comp Primrec.snd)
  exact Primrec.of_eq h (fun code => by
    unfold Encoding.checkEncoded
    cases Encoding.decode 0 code <;> rfl)

theorem checkEncoded_computable : Computable Encoding.checkEncoded := checkEncoded_primrec.to_comp

theorem checkEncoded_semantics (code : TermTokens) :
    Encoding.checkEncoded code = true ↔ Encoding.EncodedTrue code := Encoding.checkEncoded_correct code

/-- Canonicality is retained: a numeric code is accepted only when unpacking
and re-packing yields that same number. -/
theorem checkNumber_primrec : Primrec checkNumber := by
  have hg : Primrec₂ (fun (number : ℕ) (code : TermTokens) =>
      if pack code = number then Encoding.checkEncoded code else false) :=
    Primrec.ite (Primrec.eq.comp (pack_primrec.comp Primrec.snd) Primrec.fst)
      (checkEncoded_primrec.comp Primrec.snd) (Primrec.const false)
  have h : Primrec (fun number : ℕ => Option.casesOn (motive := fun _ => Bool) (unpack number) false
      (fun code => if pack code = number then Encoding.checkEncoded code else false)) :=
    Primrec.option_casesOn unpack_primrec (Primrec.const false) hg
  exact Primrec.of_eq h (fun number => by
    unfold checkNumber
    cases unpack number <;> rfl)

theorem checkNumber_computable : Computable checkNumber := checkNumber_primrec.to_comp

theorem numeric_truth_has_primitive_recursive_decider :
    ∃ d : ℕ → Bool, Primrec d ∧ ∀ number, d number = true ↔ NumberTrue number :=
  ⟨checkNumber, checkNumber_primrec, checkNumber_correct⟩

theorem original_sentence_numeric_correct (f : Original.Syntax 0) :
    checkNumber (pack (Encoding.encodeFormula f)) = true ↔ Original.eval f emptyEnv :=
  checkNumber_sentence_correct f

/-- Discharges the named computability goal retained in the foundation file. -/
theorem remainingCheckerComputability : RemainingCheckerComputability := checkEncoded_computable

end TruthChecker
end YuTong.Presburger.ComputabilityFoundation
