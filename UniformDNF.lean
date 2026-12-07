module

public import UniformLinearization

/-!
Uniform primitive recursiveness of encoded Paper.toDNF.
Scope, input tokens, and polarity are data. Encoded clauses retain all guards,
bounds, coefficients, remainders, and ordering of the existing algorithm.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

namespace YuTong.Presburger.ComputabilityFoundation
namespace UniformDNF

abbrev GuardCode := TermTokens ⊕ (ℕ × LinearCodeValue × LinearCodeValue × Bool)
abbrev BoundCode := Bool × ℕ × TermTokens × TermTokens
abbrev ClauseCode := List GuardCode × List BoundCode
abbrev Clauses := List ClauseCode
abbrev Value := Clauses × Clauses

/-- Reuse the ordinary structural instances instead of reconstructing their
full sum/product/list trees inside every larger intermediate type. -/
instance guardCodePrimcodable : Primcodable GuardCode := inferInstance
instance boundCodePrimcodable : Primcodable BoundCode := inferInstance
instance clauseCodePrimcodable : Primcodable ClauseCode := inferInstance
instance clausesPrimcodable : Primcodable Clauses := inferInstance
instance valuePrimcodable : Primcodable Value := inferInstance

def encodeGuard {n : ℕ} : Paper.Guard n → GuardCode
  | .test q => .inl (CoreTranslation.encodeCore (qfToCore q))
  | .residue k _ a b neg => .inr (k, encodeLinearValue a, encodeLinearValue b, neg)

def encodeBound {n : ℕ} (b : Paper.WeightedBound n) : BoundCode :=
  (b.lower, b.coefficient, Encoding.encodeTerm b.left, Encoding.encodeTerm b.right)

def encodeClause {n : ℕ} (c : Paper.Clause n) : ClauseCode :=
  (c.guards.map encodeGuard, c.bounds.map encodeBound)

def encodeClauses {n : ℕ} (cs : List (Paper.Clause n)) : Clauses := cs.map encodeClause

theorem encodeClauses_nil (n : ℕ) : encodeClauses ([] : List (Paper.Clause n)) = [] := rfl

theorem encodeClauses_cons {n : ℕ} (c : Paper.Clause n) (cs : List (Paper.Clause n)) :
    encodeClauses (c :: cs) = encodeClause c :: encodeClauses cs := rfl

theorem encodeClauses_append {n : ℕ} (cs ds : List (Paper.Clause n)) :
    encodeClauses (cs ++ ds) = encodeClauses cs ++ encodeClauses ds := by
  simp only [encodeClauses, List.map_append]

def merge (c d : ClauseCode) : ClauseCode := (c.1 ++ d.1, c.2 ++ d.2)

theorem merge_primrec : Primrec₂ merge :=
  (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem merge_encode {n : ℕ} (c d : Paper.Clause n) :
    merge (encodeClause c) (encodeClause d) = encodeClause (c.merge d) := by
  simp [merge, encodeClause, Paper.Clause.merge, List.map_append]

def andClauses (cs ds : Clauses) : Clauses := cs.flatMap (fun c => ds.map (merge c))

theorem andClauses_primrec : Primrec₂ andClauses := by
  have hg : Primrec₂ (fun (p : Clauses × Clauses) c => p.2.map (merge c)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (merge_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact flatMap_parameterized_primrec _ _ Primrec.fst hg

theorem mergeMap_encode {n : ℕ} (c : Paper.Clause n) (ds : List (Paper.Clause n)) :
    (encodeClauses ds).map (merge (encodeClause c)) = encodeClauses (ds.map (Paper.Clause.merge c)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [encodeClauses_cons, List.map_cons, merge_encode, ih]

theorem andClauses_encode {n : ℕ} (cs ds : List (Paper.Clause n)) :
    andClauses (encodeClauses cs) (encodeClauses ds) = encodeClauses (Paper.andDNF cs ds) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (encodeClauses ds).map (merge (encodeClause c)) ++
      andClauses (encodeClauses cs) (encodeClauses ds) =
      encodeClauses (ds.map (Paper.Clause.merge c) ++ Paper.andDNF cs ds)
    rw [encodeClauses_append, mergeMap_encode, ih]

def lessTokens (s t : TermTokens) : TermTokens := .indexStep :: .eq :: (s ++ t)

theorem lessTokens_primrec : Primrec₂ lessTokens :=
  Primrec.list_cons.comp (Primrec.const Encoding.Token.indexStep)
    (Primrec.list_cons.comp (Primrec.const Encoding.Token.eq) Primrec.list_append)

def plusOne (a : LinearCodeValue) : LinearCodeValue := (a.1, .succ :: a.2)

theorem plusOne_primrec : Primrec plusOne :=
  Primrec.fst.pair (Primrec.list_cons.comp (Primrec.const Encoding.Token.succ) Primrec.snd)

theorem plusOne_encode {n : ℕ} (a : Paper.Linear n) :
    plusOne (encodeLinearValue a) = encodeLinearValue a.plusOne := rfl

def less (a b : LinearCodeValue) : ClauseCode :=
  if a.1 = b.1 then ([.inl (lessTokens a.2 b.2)], [])
  else if a.1 < b.1 then ([], [(true, b.1 - a.1, a.2, b.2)])
  else ([], [(false, a.1 - b.1, a.2, b.2)])

theorem less_primrec : Primrec₂ less := by
  have ha : Primrec (fun p : LinearCodeValue × LinearCodeValue => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : LinearCodeValue × LinearCodeValue => p.2.1) := Primrec.fst.comp Primrec.snd
  have hs : Primrec (fun p : LinearCodeValue × LinearCodeValue => p.1.2) := Primrec.snd.comp Primrec.fst
  have ht : Primrec (fun p : LinearCodeValue × LinearCodeValue => p.2.2) := Primrec.snd.comp Primrec.snd
  have he : Primrec (fun p : LinearCodeValue × LinearCodeValue =>
      (([Sum.inl (lessTokens p.1.2 p.2.2)] : List GuardCode), ([] : List BoundCode))) :=
    (Primrec.list_cons.comp (Primrec.sumInl.comp (lessTokens_primrec.comp hs ht)) (Primrec.const [])).pair
      (Primrec.const [])
  have hl : Primrec (fun p : LinearCodeValue × LinearCodeValue =>
      (([] : List GuardCode), [(true, p.2.1 - p.1.1, p.1.2, p.2.2)])) :=
    (Primrec.const []).pair (Primrec.list_cons.comp
      ((Primrec.const true).pair ((Primrec.nat_sub.comp hb ha).pair (hs.pair ht))) (Primrec.const []))
  have hu : Primrec (fun p : LinearCodeValue × LinearCodeValue =>
      (([] : List GuardCode), [(false, p.1.1 - p.2.1, p.1.2, p.2.2)])) :=
    (Primrec.const []).pair (Primrec.list_cons.comp
      ((Primrec.const false).pair ((Primrec.nat_sub.comp ha hb).pair (hs.pair ht))) (Primrec.const []))
  exact Primrec.ite (Primrec.eq.comp ha hb) he (Primrec.ite (Primrec.nat_lt.comp ha hb) hl hu)

theorem less_encode {n : ℕ} (a b : Paper.Linear n) :
    less (encodeLinearValue a) (encodeLinearValue b) = encodeClause (Paper.less a b) := by
  by_cases he : a.coefficient = b.coefficient
  · simp [less, encodeLinearValue, Paper.less, he, encodeClause, encodeGuard, lessTokens,
      qfToCore, CoreTranslation.encodeCore, CoreTranslation.encodeAtom]
  · by_cases hl : a.coefficient < b.coefficient <;>
      simp [less, encodeLinearValue, Paper.less, he, hl, encodeClause, encodeBound]

def eqClauses (p : LinearCodeValue × LinearCodeValue) (neg : Bool) : Clauses :=
  if neg then [less p.1 p.2, less p.2 p.1]
  else andClauses [less p.1 (plusOne p.2)] [less p.2 (plusOne p.1)]

def ltClauses (p : LinearCodeValue × LinearCodeValue) (neg : Bool) : Clauses :=
  if neg then [less p.2 (plusOne p.1)] else [less p.1 p.2]

def congClauses (k : ℕ) (p : LinearCodeValue × LinearCodeValue) (neg : Bool) : Clauses :=
  [([.inr (k, p.1, p.2, neg)], [])]

theorem eqClauses_primrec : Primrec₂ eqClauses := by
  have ha : Primrec (fun p : (LinearCodeValue × LinearCodeValue) × Bool => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : (LinearCodeValue × LinearCodeValue) × Bool => p.1.2) := Primrec.snd.comp Primrec.fst
  have hn : Primrec (fun p : (LinearCodeValue × LinearCodeValue) × Bool => [less p.1.1 p.1.2, less p.1.2 p.1.1]) :=
    Primrec.list_cons.comp (less_primrec.comp ha hb)
      (Primrec.list_cons.comp (less_primrec.comp hb ha) (Primrec.const []))
  have hp : Primrec (fun p : (LinearCodeValue × LinearCodeValue) × Bool =>
      andClauses [less p.1.1 (plusOne p.1.2)] [less p.1.2 (plusOne p.1.1)]) :=
    andClauses_primrec.comp
      (Primrec.list_cons.comp (less_primrec.comp ha (plusOne_primrec.comp hb)) (Primrec.const []))
      (Primrec.list_cons.comp (less_primrec.comp hb (plusOne_primrec.comp ha)) (Primrec.const []))
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true)) hn hp

theorem ltClauses_primrec : Primrec₂ ltClauses := by
  have ha : Primrec (fun p : (LinearCodeValue × LinearCodeValue) × Bool => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : (LinearCodeValue × LinearCodeValue) × Bool => p.1.2) := Primrec.snd.comp Primrec.fst
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
    (Primrec.list_cons.comp (less_primrec.comp hb (plusOne_primrec.comp ha)) (Primrec.const []))
    (Primrec.list_cons.comp (less_primrec.comp ha hb) (Primrec.const []))

theorem congClauses_primrec :
    Primrec (fun p : ℕ × (LinearCodeValue × LinearCodeValue) × Bool => congClauses p.1 p.2.1 p.2.2) := by
  have hg : Primrec (fun p : ℕ × (LinearCodeValue × LinearCodeValue) × Bool =>
      (Sum.inr (p.1, p.2.1.1, p.2.1.2, p.2.2) : GuardCode)) :=
    Primrec.sumInr.comp (Primrec.fst.pair
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))))
  exact Primrec.list_cons.comp
    ((Primrec.list_cons.comp hg (Primrec.const [])).pair (Primrec.const [])) (Primrec.const [])

theorem eqClauses_encode {n : ℕ} (s t : Term (n + 1)) (neg : Bool) :
    eqClauses (encodeLinearValue (Paper.linearize s), encodeLinearValue (Paper.linearize t)) neg =
      encodeClauses (Paper.atomDNF (.eq s t) neg) := by
  cases neg <;>
    simp [eqClauses,
      plusOne_encode, less_encode, Paper.atomDNF, encodeClauses_cons, encodeClauses_nil,
      ← andClauses_encode]

theorem ltClauses_encode {n : ℕ} (s t : Term (n + 1)) (neg : Bool) :
    ltClauses (encodeLinearValue (Paper.linearize s), encodeLinearValue (Paper.linearize t)) neg =
      encodeClauses (Paper.atomDNF (.lt s t) neg) := by
  cases neg <;>
    simp [ltClauses, Paper.atomDNF, plusOne_encode, less_encode, encodeClauses_cons, encodeClauses_nil]

theorem congClauses_encode {n : ℕ} (k : ℕ) (hk : 0 < k) (s t : Term (n + 1)) (neg : Bool) :
    congClauses k (encodeLinearValue (Paper.linearize s), encodeLinearValue (Paper.linearize t)) neg =
      encodeClauses (Paper.atomDNF (.cong k hk s t) neg) := rfl

/-- Read the linearized value of one term, retaining trailing input. -/
def readLinear (n : ℕ) (code : TermTokens) : LinearCodeResult :=
  parseLinearCode (code.length + 1) n code

theorem readLinear_primrec : Primrec₂ readLinear :=
  parseLinearCode_uniform_primrec.comp
    ((Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)).pair Primrec.id)

theorem readLinear_encode {n : ℕ} (t : Term (n + 1)) (rest : TermTokens) :
    readLinear n (Encoding.encodeTerm t ++ rest) = some (encodeLinearValue (Paper.linearize t), rest) := by
  apply parseLinearCode_encode
  have ht := Encoding.termSize_le_length t
  simp only [List.length_append]
  omega

def readLinears (n : ℕ) (code : TermTokens) : Option (LinearCodeValue × LinearCodeValue) :=
  (readLinear n code).bind (fun p => (readLinear n p.2).map (fun q => (p.1, q.1)))

theorem readLinears_primrec : Primrec₂ readLinears := by
  have hg : Primrec (fun p : ℕ × LinearCodePair =>
      (readLinear p.1 p.2.2).map (fun q => (p.2.1, q.1))) :=
    Primrec.option_map (readLinear_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd))
  exact Primrec.option_bind readLinear_primrec
    (hg.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))

theorem readLinears_encode {n : ℕ} (s t : Term (n + 1)) (rest : TermTokens) :
    readLinears n (Encoding.encodeTerm s ++ Encoding.encodeTerm t ++ rest) =
      some (encodeLinearValue (Paper.linearize s), encodeLinearValue (Paper.linearize t)) := by
  unfold readLinears
  rw [List.append_assoc, readLinear_encode]
  change (readLinear n (Encoding.encodeTerm t ++ rest)).map
    (fun q => (encodeLinearValue (Paper.linearize s), q.1)) = _
  rw [readLinear_encode]
  rfl

def eqValue (n : ℕ) (code : TermTokens) : Value :=
  Option.casesOn (motive := fun _ => Value) (readLinears n code) ([], [])
    (fun p => (eqClauses p false, eqClauses p true))

def ltValue (n : ℕ) (code : TermTokens) : Value :=
  Option.casesOn (motive := fun _ => Value) (readLinears n code) ([], [])
    (fun p => (ltClauses p false, ltClauses p true))

def congValue (n k : ℕ) (code : TermTokens) : Value :=
  Option.casesOn (motive := fun _ => Value) (readLinears n code) ([], [])
    (fun p => (congClauses k p false, congClauses k p true))

theorem eqValue_primrec : Primrec₂ eqValue := by
  have hg : Primrec (fun p : LinearCodeValue × LinearCodeValue => (eqClauses p false, eqClauses p true)) :=
    (eqClauses_primrec.comp Primrec.id (Primrec.const false)).pair
      (eqClauses_primrec.comp Primrec.id (Primrec.const true))
  exact Primrec.option_casesOn readLinears_primrec (Primrec.const ([], [])) (hg.comp Primrec.snd)

theorem ltValue_primrec : Primrec₂ ltValue := by
  have hg : Primrec (fun p : LinearCodeValue × LinearCodeValue => (ltClauses p false, ltClauses p true)) :=
    (ltClauses_primrec.comp Primrec.id (Primrec.const false)).pair
      (ltClauses_primrec.comp Primrec.id (Primrec.const true))
  exact Primrec.option_casesOn readLinears_primrec (Primrec.const ([], [])) (hg.comp Primrec.snd)

theorem congValue_primrec :
    Primrec (fun p : ℕ × ℕ × TermTokens => congValue p.1 p.2.1 p.2.2) := by
  have hk : Primrec (fun p : (ℕ × ℕ × TermTokens) × (LinearCodeValue × LinearCodeValue) => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hg : Primrec₂ (fun (p : ℕ × ℕ × TermTokens) v =>
      (congClauses p.2.1 v false, congClauses p.2.1 v true)) :=
    (congClauses_primrec.comp (hk.pair (Primrec.snd.pair (Primrec.const false)))).pair
      (congClauses_primrec.comp (hk.pair (Primrec.snd.pair (Primrec.const true))))
  exact Primrec.option_casesOn (readLinears_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
    (Primrec.const ([], [])) hg

def congruenceIndex (n : ℕ) (p : IndexPair) : Value :=
  if 0 < p.1 then congValue n p.1 p.2 else ([], [])

def congruence (n : ℕ) (code : TermTokens) : Value :=
  Option.casesOn (motive := fun _ => Value) (Encoding.readIndex code) ([], []) (congruenceIndex n)

theorem congruenceIndex_primrec : Primrec₂ congruenceIndex :=
  Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp Primrec.snd))
    (congValue_primrec.comp Primrec.id) (Primrec.const ([], []))

theorem congruence_primrec : Primrec₂ congruence :=
  Primrec.option_casesOn (readIndex_primrec.comp Primrec.snd) (Primrec.const ([], []))
    (congruenceIndex_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

def atomExpected {n : ℕ} (a : Atom (n + 1)) : Value :=
  (encodeClauses (Paper.atomDNF a false), encodeClauses (Paper.atomDNF a true))

theorem eqValue_encode {n : ℕ} (s t : Term (n + 1)) (rest : TermTokens) :
    eqValue n (Encoding.encodeTerm s ++ Encoding.encodeTerm t ++ rest) = atomExpected (.eq s t) := by
  unfold eqValue
  rw [readLinears_encode]
  change (eqClauses _ false, eqClauses _ true) = _
  exact Prod.ext (eqClauses_encode s t false) (eqClauses_encode s t true)

theorem ltValue_encode {n : ℕ} (s t : Term (n + 1)) (rest : TermTokens) :
    ltValue n (Encoding.encodeTerm s ++ Encoding.encodeTerm t ++ rest) = atomExpected (.lt s t) := by
  unfold ltValue
  rw [readLinears_encode]
  change (ltClauses _ false, ltClauses _ true) = _
  exact Prod.ext (ltClauses_encode s t false) (ltClauses_encode s t true)

theorem congruence_encode {n : ℕ} (k : ℕ) (hk : 0 < k) (s t : Term (n + 1)) (rest : TermTokens) :
    congruence n (Encoding.encodeIndex k ++ Encoding.encodeTerm s ++ Encoding.encodeTerm t ++ rest) =
      atomExpected (.cong k hk s t) := by
  simp only [List.append_assoc]
  unfold congruence
  rw [Encoding.readIndex_encode]
  change congruenceIndex n (k, Encoding.encodeTerm s ++ (Encoding.encodeTerm t ++ rest)) = _
  simp only [congruenceIndex, hk, ite_true]
  unfold congValue
  rw [← List.append_assoc, readLinears_encode]
  change (congClauses k _ false, congClauses k _ true) = _
  exact Prod.ext (congClauses_encode k hk s t false) (congClauses_encode k hk s t true)

/-- The existing core-skip operation is uniform in scope and input. -/
theorem skip_uniform_primrec : Primrec₂ dnfSkipCore := by
  have hp : Primrec (fun p : ℕ × TermTokens => parseCoreTokens (p.2.length + 1) p.1 p.2) :=
    parseCoreTokens_uniform_primrec.comp
      ((Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)).pair Primrec.id)
  exact (Primrec.option_map₁ (Primrec.snd : Primrec (fun p : TermTokenPair => p.2))).comp hp

def trueValue : Value := ([( [], [] )], [])
def falseValue : Value := ([], [( [], [] )])

def conjunction (p q : Value) : Value := (andClauses p.1 q.1, p.2 ++ q.2)
def disjunction (p q : Value) : Value := (p.1 ++ q.1, andClauses p.2 q.2)

theorem conjunction_primrec : Primrec₂ conjunction :=
  (andClauses_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem disjunction_primrec : Primrec₂ disjunction :=
  (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (andClauses_primrec.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

def combine (isConj : Bool) (p q : Value) : Value := if isConj then conjunction p q else disjunction p q

theorem combine_primrec (isConj : Bool) : Primrec₂ (combine isConj) := by
  cases isConj
  · exact disjunction_primrec
  · exact conjunction_primrec

def binary (rec : TermTokens → Value) (n : ℕ) (isConj : Bool) (code : TermTokens) : Value :=
  Option.casesOn (motive := fun _ => Value) (dnfSkipCore (n + 1) code) ([], [])
    (fun rest => combine isConj (rec code) (rec rest))

theorem binary_parameterized_primrec (isConj : Bool) {α : Type} [Primcodable α]
    (rec : α → TermTokens → Value) (scope : α → ℕ) (hr : Primrec₂ rec) (hn : Primrec scope) :
    Primrec₂ (fun a code => binary (rec a) (scope a) isConj code) := by
  have hg : Primrec₂ (fun (a : α × TermTokens) rest => combine isConj (rec a.1 a.2) (rec a.1 rest)) :=
    (combine_primrec isConj).comp (Primrec.comp hr Primrec.fst)
      (hr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_casesOn
    (skip_uniform_primrec.comp (Primrec.succ.comp (hn.comp Primrec.fst)) Primrec.snd)
    (Primrec.const ([], [])) hg

def escapeHead (n : ℕ) (p : Encoding.Token × TermTokens) : Value :=
  if p.1 = .zero then trueValue else if p.1 = .succ then falseValue
  else if p.1 = .eq then ltValue n p.2 else if p.1 = .var then congruence n p.2 else ([], [])

def escape (n : ℕ) (code : TermTokens) : Value :=
  List.casesOn code ([], []) (fun tag tail => escapeHead n (tag, tail))

theorem escapeHead_primrec : Primrec₂ escapeHead := by
  have ht : Primrec (fun p : ℕ × (Encoding.Token × TermTokens) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun p : ℕ × (Encoding.Token × TermTokens) => p.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.zero)) (Primrec.const trueValue)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.succ)) (Primrec.const falseValue)
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.eq)) (ltValue_primrec.comp Primrec.fst hc)
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.var))
          (congruence_primrec.comp Primrec.fst hc) (Primrec.const ([], [])))))

theorem escape_primrec : Primrec₂ escape :=
  Primrec.list_casesOn Primrec.snd (Primrec.const ([], []))
    (escapeHead_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

def headStep (rec : TermTokens → Value) (n : ℕ) (p : Encoding.Token × TermTokens) : Value :=
  if p.1 = .eq then eqValue n p.2
  else if p.1 = .indexStep then escape n p.2
  else if p.1 = .neg then ((rec p.2).2, (rec p.2).1)
  else if p.1 = .conj then binary rec n true p.2
  else if p.1 = .disj then binary rec n false p.2
  else ([], [])

def step (rec : TermTokens → Value) (n : ℕ) (code : TermTokens) : Value :=
  List.casesOn code ([], []) (fun tag tail => headStep rec n (tag, tail))

def approx : ℕ → ℕ → TermTokens → Value
  | 0, _, _ => ([], [])
  | fuel + 1, n, code => step (approx fuel n) n code

theorem headStep_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → TermTokens → Value) (scope : α → ℕ) (hr : Primrec₂ rec) (hn : Primrec scope) :
    Primrec₂ (fun a p => headStep (rec a) (scope a) p) := by
  have ht : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun p : α × (Encoding.Token × TermTokens) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hneg : Primrec (fun p : α × (Encoding.Token × TermTokens) =>
      ((rec p.1 p.2.2).2, (rec p.1 p.2.2).1)) :=
    (Primrec.snd.comp (hr.comp Primrec.fst hc)).pair (Primrec.fst.comp (hr.comp Primrec.fst hc))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.eq))
    (eqValue_primrec.comp (hn.comp Primrec.fst) hc)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.indexStep))
      (escape_primrec.comp (hn.comp Primrec.fst) hc)
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.neg)) hneg
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.conj))
          ((binary_parameterized_primrec true rec scope hr hn).comp Primrec.fst hc)
          (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.disj))
            ((binary_parameterized_primrec false rec scope hr hn).comp Primrec.fst hc) (Primrec.const ([], []))))))

theorem step_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → TermTokens → Value) (scope : α → ℕ) (hr : Primrec₂ rec) (hn : Primrec scope) :
    Primrec₂ (fun a code => step (rec a) (scope a) code) :=
  Primrec.list_casesOn Primrec.snd (Primrec.const ([], []))
    ((headStep_parameterized_primrec rec scope hr hn).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

def expected {n : ℕ} (q : QF (n + 1)) : Value :=
  (encodeClauses (Paper.toDNF q false), encodeClauses (Paper.toDNF q true))

theorem step_atom (n : ℕ) (rec : TermTokens → Value) (a : Atom (n + 1)) (rest : TermTokens) :
    step rec n (CoreTranslation.encodeAtom a ++ rest) = atomExpected a := by
  cases a with
  | eq s t =>
    change eqValue n ((Encoding.encodeTerm s ++ Encoding.encodeTerm t) ++ rest) = _
    exact eqValue_encode s t rest
  | lt s t =>
    change ltValue n ((Encoding.encodeTerm s ++ Encoding.encodeTerm t) ++ rest) = _
    exact ltValue_encode s t rest
  | cong k hk s t =>
    change congruence n (((Encoding.encodeIndex k ++ Encoding.encodeTerm s) ++ Encoding.encodeTerm t) ++ rest) = _
    exact congruence_encode k hk s t rest

theorem step_conj (n : ℕ) (rec : TermTokens → Value) (p q : QF (n + 1)) (rest : TermTokens) :
    step rec n (CoreTranslation.encodeCore (qfToCore (.conj p q)) ++ rest) =
      conjunction (rec (CoreTranslation.encodeCore (qfToCore p) ++ (CoreTranslation.encodeCore (qfToCore q) ++ rest)))
        (rec (CoreTranslation.encodeCore (qfToCore q) ++ rest)) := by
  change binary rec n true ((CoreTranslation.encodeCore (qfToCore p) ++ CoreTranslation.encodeCore (qfToCore q)) ++ rest) = _
  rw [List.append_assoc]
  unfold binary
  rw [dnfSkipCore_encode]
  rfl

theorem step_disj (n : ℕ) (rec : TermTokens → Value) (p q : QF (n + 1)) (rest : TermTokens) :
    step rec n (CoreTranslation.encodeCore (qfToCore (.disj p q)) ++ rest) =
      disjunction (rec (CoreTranslation.encodeCore (qfToCore p) ++ (CoreTranslation.encodeCore (qfToCore q) ++ rest)))
        (rec (CoreTranslation.encodeCore (qfToCore q) ++ rest)) := by
  change binary rec n false ((CoreTranslation.encodeCore (qfToCore p) ++ CoreTranslation.encodeCore (qfToCore q)) ++ rest) = _
  rw [List.append_assoc]
  unfold binary
  rw [dnfSkipCore_encode]
  rfl

/-- The encoded ordered clause lists agree for both polarities. -/
theorem approx_encode (fuel n : ℕ) (q : QF (n + 1)) (rest : TermTokens)
    (hf : CoreTranslation.coreSize (qfToCore q) ≤ fuel) :
    approx fuel n (CoreTranslation.encodeCore (qfToCore q) ++ rest) = expected q := by
  induction fuel generalizing q rest with
  | zero => have hp := qfCoreSize_pos q; omega
  | succ fuel ih =>
    cases q with
    | atom a =>
      change step (approx fuel n) n (CoreTranslation.encodeAtom a ++ rest) = atomExpected a
      exact step_atom n _ a rest
    | top => rfl
    | bot => rfl
    | neg p =>
      have hp : CoreTranslation.coreSize (qfToCore p) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      change ((approx fuel n (CoreTranslation.encodeCore (qfToCore p) ++ rest)).2,
        (approx fuel n (CoreTranslation.encodeCore (qfToCore p) ++ rest)).1) = expected (.neg p)
      rw [ih p rest hp]
      rfl
    | conj p q =>
      have hp : CoreTranslation.coreSize (qfToCore p) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      have hq : CoreTranslation.coreSize (qfToCore q) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      change step (approx fuel n) n (CoreTranslation.encodeCore (qfToCore (.conj p q)) ++ rest) = _
      rw [step_conj, ih p _ hp, ih q rest hq]
      simp [conjunction, expected, Paper.toDNF, andClauses_encode, encodeClauses_append]
    | disj p q =>
      have hp : CoreTranslation.coreSize (qfToCore p) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      have hq : CoreTranslation.coreSize (qfToCore q) ≤ fuel := by
        simp only [qfToCore, CoreTranslation.coreSize] at hf
        omega
      change step (approx fuel n) n (CoreTranslation.encodeCore (qfToCore (.disj p q)) ++ rest) = _
      rw [step_disj, ih p _ hp, ih q rest hq]
      simp [disjunction, expected, Paper.toDNF, andClauses_encode, encodeClauses_append]

abbrev Table := List (TermTokens × Value)

instance tablePrimcodable : Primcodable Table := inferInstance

def lookup (table : Table) (code : TermTokens) : Value :=
  table.foldr (fun p answer => if p.1 = code then p.2 else answer) ([], [])

theorem lookup_primrec : Primrec₂ lookup := by
  have hs : Primrec₂ (fun (a : Table × TermTokens) (p : (TermTokens × Value) × Value) =>
      if p.1.1 = a.2 then p.1.2 else p.2) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const ([], [])) hs

theorem lookup_map (codes : List TermTokens) (f : TermTokens → Value) (code : TermTokens) (h : code ∈ codes) :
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

def tableUpdate (p : ℕ × TermTokens) (table : Table) : Table :=
  (tokenSuffixes p.2).map (fun code => (code, step (lookup table) p.1 code))

theorem tableUpdate_primrec : Primrec₂ tableUpdate := by
  have hl : Primrec₂ (fun (a : (ℕ × TermTokens) × Table) code => lookup a.2 code) :=
    lookup_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hn : Primrec (fun a : (ℕ × TermTokens) × Table => a.1.1) := Primrec.fst.comp Primrec.fst
  have hs := step_parameterized_primrec
    (fun (a : (ℕ × TermTokens) × Table) code => lookup a.2 code) (fun a => a.1.1) hl hn
  exact Primrec.list_map (tokenSuffixes_primrec.comp (Primrec.snd.comp Primrec.fst)) (Primrec.snd.pair hs)

def table (fuel n : ℕ) (root : TermTokens) : Table :=
  Nat.rec (motive := fun _ => Table) [] (fun _ acc => tableUpdate (n, root) acc) fuel

theorem table_primrec : Primrec₂ (fun (p : ℕ × TermTokens) fuel => table fuel p.1 p.2) := by
  have hs : Primrec₂ (fun (p : ℕ × TermTokens) (r : ℕ × Table) => tableUpdate p r.2) :=
    tableUpdate_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec (Primrec.const ([] : Table)) hs

theorem binary_ext (n : ℕ) (isConj : Bool) (f g : TermTokens → Value)
    (root code : TermTokens) (hcode : TokenSuffix code root)
    (h : ∀ s, TokenSuffix s root → f s = g s) :
    binary f n isConj code = binary g n isConj code := by
  unfold binary
  cases hp : dnfSkipCore (n + 1) code with
  | none => rfl
  | some rest =>
    have hr : TokenSuffix rest root := tokenSuffix_trans (dnfSkipCore_suffix (n + 1) code rest hp) hcode
    change combine isConj (f code) (f rest) = combine isConj (g code) (g rest)
    rw [h code hcode, h rest hr]

theorem step_ext (n : ℕ) (f g : TermTokens → Value) (root code : TermTokens)
    (hcode : TokenSuffix code root) (h : ∀ s, TokenSuffix s root → f s = g s) :
    step f n code = step g n code := by
  cases code with
  | nil => rfl
  | cons tag tail =>
    have ht : TokenSuffix tail root := tokenSuffix_trans (tokenSuffix_tail tag tail) hcode
    cases tag with
    | neg =>
      change ((f tail).2, (f tail).1) = ((g tail).2, (g tail).1)
      rw [h tail ht]
    | conj => exact binary_ext n true f g root tail ht h
    | disj => exact binary_ext n false f g root tail ht h
    | zero | var | indexStep | indexEnd | succ | add | eq | imp | iff | ex | all => rfl

theorem table_correct (fuel n : ℕ) (root code : TermTokens) (hcode : TokenSuffix code root) :
    lookup (table fuel n root) code = approx fuel n code := by
  induction fuel generalizing code with
  | zero => rfl
  | succ fuel ih =>
    change lookup (tableUpdate (n, root) (table fuel n root)) code = _
    unfold tableUpdate
    rw [lookup_map _ _ code (tokenSuffixes_complete hcode)]
    exact step_ext n (lookup (table fuel n root)) (approx fuel n) root code hcode (fun s hs => ih s hs)

def uniformApprox (p : ℕ × ℕ × TermTokens) : Value := lookup (table p.1 p.2.1 p.2.2) p.2.2

theorem uniformApprox_primrec : Primrec uniformApprox :=
  lookup_primrec.comp (table_primrec.comp Primrec.snd Primrec.fst) (Primrec.snd.comp Primrec.snd)

theorem uniformApprox_correct (p : ℕ × ℕ × TermTokens) :
    uniformApprox p = approx p.1 p.2.1 p.2.2 :=
  table_correct p.1 p.2.1 p.2.2 p.2.2 (tokenSuffix_refl p.2.2)

theorem approx_uniform_primrec : Primrec (fun p : ℕ × ℕ × TermTokens => approx p.1 p.2.1 p.2.2) :=
  Primrec.of_eq uniformApprox_primrec uniformApprox_correct

def fromInput (n : ℕ) (code : TermTokens) : Option Value :=
  if scopeQFValid (n + 1) code = true then some (approx (code.length + 1) n code) else none

theorem fromInput_primrec : Primrec₂ fromInput := by
  have hv : Primrec (fun p : ℕ × TermTokens => scopeQFValid (p.1 + 1) p.2) :=
    scopeQFValid_primrec.comp (Primrec.succ.comp Primrec.fst) Primrec.snd
  have ha : Primrec (fun p : ℕ × TermTokens => approx (p.2.length + 1) p.1 p.2) :=
    approx_uniform_primrec.comp ((Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)).pair Primrec.id)
  exact Primrec.ite (Primrec.eq.comp hv (Primrec.const true)) (Primrec.option_some.comp ha) (Primrec.const none)

theorem fromInput_encode {n : ℕ} (q : QF (n + 1)) :
    fromInput n (CoreTranslation.encodeCore (qfToCore q)) = some (expected q) := by
  have hf : CoreTranslation.coreSize (qfToCore q) ≤ (CoreTranslation.encodeCore (qfToCore q)).length + 1 :=
    Nat.le_trans (CoreTranslation.coreSize_le_length (qfToCore q)) (Nat.le_succ _)
  have he := approx_encode ((CoreTranslation.encodeCore (qfToCore q)).length + 1) n q [] hf
  simp only [List.append_nil] at he
  simp [fromInput, scopeQFValid_encode, he]

theorem fromInput_correct (n : ℕ) (code : TermTokens) :
    fromInput n code = (scopeQFDecode (n + 1) code).map expected := by
  cases hd : scopeQFDecode (n + 1) code with
  | none => simp [fromInput, scopeQFValid_isSome, hd]
  | some q =>
    have he := scopeQFDecode_sound (n + 1) code q hd
    rw [← he]
    exact fromInput_encode q

def select (neg : Bool) (v : Value) : Clauses := if neg then v.2 else v.1

theorem select_primrec : Primrec₂ select :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)

theorem select_expected {n : ℕ} (q : QF (n + 1)) (neg : Bool) :
    select neg (expected q) = encodeClauses (Paper.toDNF q neg) := by
  cases neg <;> rfl

def toDNFCode (n : ℕ) (code : TermTokens) (neg : Bool) : Option Clauses :=
  (fromInput n code).map (select neg)

theorem toDNFCode_primrec :
    Primrec (fun p : ℕ × TermTokens × Bool => toDNFCode p.1 p.2.1 p.2.2) := by
  have ho : Primrec (fun p : ℕ × TermTokens × Bool => fromInput p.1 p.2.1) :=
    fromInput_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hg : Primrec₂ (fun (p : ℕ × TermTokens × Bool) v => select p.2.2 v) :=
    select_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  exact Primrec.option_map ho hg

theorem toDNFCode_correct (n : ℕ) (code : TermTokens) (neg : Bool) :
    toDNFCode n code neg = (scopeQFDecode (n + 1) code).map
      (fun q => encodeClauses (Paper.toDNF q neg)) := by
  unfold toDNFCode
  rw [fromInput_correct]
  cases scopeQFDecode (n + 1) code with
  | none => rfl
  | some q => exact congrArg some (select_expected q neg)

/-- The existing toDNF appears directly in a uniform computability theorem. -/
theorem encodedToDNF_uniform_primrec :
    Primrec (fun p : ℕ × TermTokens × Bool =>
      (scopeQFDecode (p.1 + 1) p.2.1).map (fun q => encodeClauses (Paper.toDNF q p.2.2))) :=
  Primrec.of_eq toDNFCode_primrec (fun p => toDNFCode_correct p.1 p.2.1 p.2.2)

theorem toDNFCode_encode {n : ℕ} (q : QF (n + 1)) (neg : Bool) :
    toDNFCode n (CoreTranslation.encodeCore (qfToCore q)) neg = some (encodeClauses (Paper.toDNF q neg)) := by
  unfold toDNFCode
  rw [fromInput_encode]
  exact congrArg some (select_expected q neg)

theorem toDNFCode_computable : Computable (fun p : ℕ × TermTokens × Bool => toDNFCode p.1 p.2.1 p.2.2) :=
  toDNFCode_primrec.to_comp

/-- Accepted output has an actual typed source and exactly its original DNF. -/
theorem toDNFCode_sound (n : ℕ) (code : TermTokens) (neg : Bool) (cs : Clauses)
    (h : toDNFCode n code neg = some cs) :
    ∃ q : QF (n + 1), scopeQFDecode (n + 1) code = some q ∧
      cs = encodeClauses (Paper.toDNF q neg) := by
  rw [toDNFCode_correct] at h
  cases hd : scopeQFDecode (n + 1) code with
  | none => simp [hd] at h
  | some q =>
    have he : encodeClauses (Paper.toDNF q neg) = cs := by simpa [hd] using h
    exact ⟨q, rfl, he.symm⟩

/-- The encoded result corresponds to the existing semantics for either polarity. -/
theorem toDNFCode_semantics {n : ℕ} (q : QF (n + 1)) (neg : Bool) (x : ℕ) (ρ : Env n) :
    toDNFCode n (CoreTranslation.encodeCore (qfToCore q)) neg = some (encodeClauses (Paper.toDNF q neg)) ∧
      (Paper.evalDNF (Paper.toDNF q neg) x ρ ↔
        if neg then ¬ q.eval (push x ρ) else q.eval (push x ρ)) :=
  ⟨toDNFCode_encode q neg, Paper.toDNF_correct q neg x ρ⟩

end UniformDNF
end YuTong.Presburger.ComputabilityFoundation
