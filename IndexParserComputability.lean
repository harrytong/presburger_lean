module

public import ComputabilityFoundation

/-!
Computability stage 2: the existing unary variable-index parser.
The auxiliary list recursion is proved equal to Encoding.readIndex on ALL
inputs, not only on encoded indices. Scope checking and a natural-number input
wrapper are included. Term/formula parsing and full truth-checker computability
remain separate work. 
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.ComputabilityFoundation

abbrev IndexPair := ℕ × List Encoding.Token

abbrev IndexResult := Option IndexPair

abbrev IndexStepInput := Encoding.Token × List Encoding.Token × IndexResult

def bumpIndexPair (p : IndexPair) : IndexPair := (p.1 + 1, p.2)

theorem bumpIndexPair_primrec : Primrec bumpIndexPair := by
  exact (Primrec.succ.comp Primrec.fst).pair Primrec.snd

def bumpIndexResult (result : IndexResult) : IndexResult :=
  result.map bumpIndexPair

theorem bumpIndexResult_primrec : Primrec bumpIndexResult := by
  exact Primrec.option_map₁ bumpIndexPair_primrec

def indexReadStep (p : IndexStepInput) : IndexResult :=
  if p.1 = Encoding.Token.indexEnd then some (0, p.2.1)
  else if p.1 = Encoding.Token.indexStep then bumpIndexResult p.2.2
  else none

theorem indexReadStep_primrec : Primrec indexReadStep := by
  have ht : Primrec (fun p : IndexStepInput => p.1) := Primrec.fst
  have hr : Primrec (fun p : IndexStepInput => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : IndexStepInput => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hend : Primrec (fun p : IndexStepInput => some (0, p.2.1)) :=
    Primrec.option_some.comp ((Primrec.const 0).pair hr)
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.indexEnd)) hend
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.indexStep))
      (bumpIndexResult_primrec.comp hv) (Primrec.const none))

def readIndexRec (code : List Encoding.Token) : IndexResult :=
  List.rec (motive := fun _ => IndexResult) none
    (fun t rest result => indexReadStep (t, rest, result)) code

theorem readIndexRec_cons (t : Encoding.Token) (rest : List Encoding.Token) :
    readIndexRec (t :: rest) = indexReadStep (t, rest, readIndexRec rest) := by
  rfl

/-- Equality includes failure and the exact returned suffix. -/
theorem readIndexRec_eq (code : List Encoding.Token) :
    readIndexRec code = Encoding.readIndex code := by
  induction code with
  | nil => rfl
  | cons t rest ih =>
    rw [readIndexRec_cons, ih]
    cases hr : Encoding.readIndex rest with
    | none =>
      cases t <;>
        simp [indexReadStep, Encoding.readIndex, bumpIndexResult, hr]
    | some p =>
      rcases p with ⟨i, suffix⟩
      cases t <;>
        simp [indexReadStep, Encoding.readIndex, bumpIndexResult, bumpIndexPair, hr]

theorem readIndexRec_primrec : Primrec readIndexRec := by
  have hs : Primrec₂ (fun (_ : List Encoding.Token) (p : IndexStepInput) =>
      indexReadStep p) := indexReadStep_primrec.comp Primrec.snd
  exact Primrec.list_rec Primrec.id (Primrec.const (none : IndexResult)) hs

/-- Formal primitive recursiveness of the original parser, not a replacement. -/
theorem readIndex_primrec : Primrec Encoding.readIndex := by
  exact readIndexRec_primrec.of_eq readIndexRec_eq

theorem readIndex_computable : Computable Encoding.readIndex :=
  readIndex_primrec.to_comp

theorem encodeIndex_length (i : ℕ) :
    (Encoding.encodeIndex i).length = i + 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Encoding.encodeIndex, ih]

/-- Successful parsing recognizes exactly a unary index followed by its suffix. -/
theorem readIndex_sound (code : List Encoding.Token) (i : ℕ)
    (rest : List Encoding.Token) (h : Encoding.readIndex code = some (i, rest)) :
    code = Encoding.encodeIndex i ++ rest := by
  induction code generalizing i rest with
  | nil => simp [Encoding.readIndex] at h
  | cons t tail ih =>
    cases t with
    | indexEnd =>
      have hp : (0, tail) = (i, rest) := Option.some.inj h
      have hi : 0 = i := congrArg Prod.fst hp
      have hr : tail = rest := congrArg Prod.snd hp
      subst i
      subst rest
      rfl
    | indexStep =>
      cases hd : Encoding.readIndex tail with
      | none => simp [Encoding.readIndex, hd] at h
      | some p =>
        rcases p with ⟨j, suffix⟩
        have hp : (j + 1, suffix) = (i, rest) := by
          simpa [Encoding.readIndex, hd] using h
        have hi : j + 1 = i := congrArg Prod.fst hp
        have hr : suffix = rest := congrArg Prod.snd hp
        subst i
        subst rest
        have ht : tail = Encoding.encodeIndex j ++ suffix := ih j suffix hd
        rw [ht]
        rfl
    | zero | var | succ | add | eq | neg | conj | disj | imp | iff | ex | all =>
      simp [Encoding.readIndex] at h

theorem readIndex_eq_some_iff (code : List Encoding.Token) (i : ℕ)
    (rest : List Encoding.Token) :
    Encoding.readIndex code = some (i, rest) ↔
      code = Encoding.encodeIndex i ++ rest := by
  constructor
  · exact readIndex_sound code i rest
  · intro h
    rw [h]
    exact Encoding.readIndex_encode i rest

theorem readIndex_consumed_length (code : List Encoding.Token) (i : ℕ)
    (rest : List Encoding.Token) (h : Encoding.readIndex code = some (i, rest)) :
    code.length = (i + 1) + rest.length := by
  rw [readIndex_sound code i rest h, List.length_append, encodeIndex_length]

/-- The numerical scope check used by the variable branch of parseTerm.
It deliberately returns a natural index; constructing a scoped Term is later work. -/
def readScopedIndex (n : ℕ) (code : List Encoding.Token) : IndexResult :=
  (Encoding.readIndex code).bind (fun p => if p.1 < n then some p else none)

theorem readScopedIndex_primrec : Primrec₂ readScopedIndex := by
  have hp : Primrec (fun p : ℕ × List Encoding.Token => Encoding.readIndex p.2) :=
    readIndex_primrec.comp Primrec.snd
  have hg : Primrec₂ (fun (p : ℕ × List Encoding.Token) (r : IndexPair) =>
      if r.1 < p.1 then some r else none) := by
    exact Primrec.ite
      (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp Primrec.fst))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.option_bind hp hg

theorem readScopedIndex_computable : Computable₂ readScopedIndex :=
  readScopedIndex_primrec.to_comp

theorem readScopedIndex_eq_some_iff (n : ℕ) (code : List Encoding.Token)
    (i : ℕ) (rest : List Encoding.Token) :
    readScopedIndex n code = some (i, rest) ↔
      code = Encoding.encodeIndex i ++ rest ∧ i < n := by
  constructor
  · intro h
    cases hd : Encoding.readIndex code with
    | none => simp [readScopedIndex, hd] at h
    | some p =>
      rcases p with ⟨j, suffix⟩
      by_cases hj : j < n
      · have heq : (j, suffix) = (i, rest) := by
          simpa [readScopedIndex, hd, hj] using h
        have hi : j = i := congrArg Prod.fst heq
        have hr : suffix = rest := congrArg Prod.snd heq
        subst i
        subst rest
        exact ⟨readIndex_sound code j suffix hd, hj⟩
      · simp [readScopedIndex, hd, hj] at h
  · rintro ⟨hc, hi⟩
    have hd := (readIndex_eq_some_iff code i rest).mpr hc
    simp [readScopedIndex, hd, hi]

/-- Numeric-input interface using the already verified token-list decoder. -/
def readPackedIndex (number : ℕ) : IndexResult :=
  (unpack number).bind Encoding.readIndex

theorem readPackedIndex_primrec : Primrec readPackedIndex := by
  exact (Primrec.option_bind₁ readIndex_primrec).comp unpack_primrec

theorem readPackedIndex_computable : Computable readPackedIndex :=
  readPackedIndex_primrec.to_comp

theorem readPackedIndex_pack (code : List Encoding.Token) :
    readPackedIndex (pack code) = Encoding.readIndex code := by
  simp [readPackedIndex, unpack_pack]

theorem readPackedIndex_on_encoding (i : ℕ) (rest : List Encoding.Token) :
    readPackedIndex (pack (Encoding.encodeIndex i ++ rest)) = some (i, rest) := by
  rw [readPackedIndex_pack]
  exact Encoding.readIndex_encode i rest

end YuTong.Presburger.ComputabilityFoundation
