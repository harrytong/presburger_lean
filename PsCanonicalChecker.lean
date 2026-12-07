module

public import PsUniformTraversal

/-!
Canonical guards for the original Ps numeric checker. A scope-independent
scan checks the numeric field representations; the existing traversal checks
syntax, scope, rules, and proof validity. No encodings or axiom predicates change.
The final statements classify the original verifyCode on all numeric inputs,
and checkCode at each fixed scope. Arithmetic-truth completeness is separate.
Awaiting local Lean compilation and kernel axiom audit.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger
namespace PsCertificates
namespace CanonicalChecker

/-- Boolean conjunction with an explicit primitive-recursion proof. -/
def both (a b : Bool) : Bool := if a = true then b else false

theorem both_primrec : Primrec₂ both :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) Primrec.snd (Primrec.const false)

theorem both_true (a b : Bool) : both a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp [both]

/-- Only numerical canonicality; syntax is checked by the existing parser. -/
def syntaxCanonical (k : ℕ) : Bool :=
  Option.casesOn (ComputabilityFoundation.unpack k) false
    (fun xs => if ComputabilityFoundation.pack xs = k then true else false)

theorem syntaxCanonical_primrec : Primrec syntaxCanonical := by
  have h : Primrec₂ (fun (k : ℕ) (xs : List Encoding.Token) =>
      if ComputabilityFoundation.pack xs = k then true else false) :=
    Primrec.ite (Primrec.eq.comp (ComputabilityFoundation.pack_primrec.comp Primrec.snd) Primrec.fst)
      (Primrec.const true) (Primrec.const false)
  exact Primrec.option_casesOn ComputabilityFoundation.unpack_primrec (Primrec.const false) h

theorem syntaxCanonical_formula {n : ℕ} (A : Original.Syntax n) :
    syntaxCanonical (Numeric.formulaCode A) = true := by
  simp [syntaxCanonical, Numeric.formulaCode, ComputabilityFoundation.unpack_pack]

theorem syntaxCanonical_term {n : ℕ} (t : Term n) : syntaxCanonical (Numeric.termCode t) = true :=
  syntaxCanonical_formula (.eq t .zero)

theorem formula_reencode {n k : ℕ} (A : Original.Syntax n)
    (hd : Numeric.formulaDecode n k = some A) (hc : syntaxCanonical k = true) :
    Numeric.formulaCode A = k := by
  cases hu : ComputabilityFoundation.unpack k with
  | none => simp [Numeric.formulaDecode, hu] at hd
  | some xs =>
    have hx : Encoding.decode n xs = some A := by simpa [Numeric.formulaDecode, hu] using hd
    have hp : ComputabilityFoundation.pack xs = k := by simpa [syntaxCanonical, hu] using hc
    exact (congrArg ComputabilityFoundation.pack (Encoding.decode_sound n xs A hx)).trans hp

theorem term_reencode {n k : ℕ} (t : Term n)
    (hd : Numeric.termDecode n k = some t) (hc : syntaxCanonical k = true) : Numeric.termCode t = k := by
  cases ha : Numeric.formulaDecode n k with
  | none => simp [Numeric.termDecode, ha] at hd
  | some A =>
    cases A with
    | eq u v =>
      cases v with
      | zero =>
        have he : u = t := by simpa [Numeric.termDecode, ha] using hd
        subst u
        exact formula_reencode (.eq t .zero) ha hc
      | var i => simp [Numeric.termDecode, ha] at hd
      | succ v => simp [Numeric.termDecode, ha] at hd
      | add v w => simp [Numeric.termDecode, ha] at hd
    | neg A => simp [Numeric.termDecode, ha] at hd
    | conj A B => simp [Numeric.termDecode, ha] at hd
    | disj A B => simp [Numeric.termDecode, ha] at hd
    | imp A B => simp [Numeric.termDecode, ha] at hd
    | iff A B => simp [Numeric.termDecode, ha] at hd
    | ex A => simp [Numeric.termDecode, ha] at hd
    | all A => simp [Numeric.termDecode, ha] at hd

theorem fin_reencode {n k : ℕ} (i : Fin n) (h : Numeric.finDecode n k = some i) : i.val = k := by
  unfold Numeric.finDecode at h
  split at h
  · have he := Option.some.inj h
    exact (congrArg Fin.val he).symm
  · simp at h

/-- These gates are used together with successful decoding, which checks layout. -/
def logicalFieldsCanonical (xs : List ℕ) : Bool :=
  if WitnessDispatch.headField xs = 5 then true else
  if WitnessDispatch.headField xs = 6 then syntaxCanonical (WitnessDispatch.field1 xs) else
  if WitnessDispatch.headField xs = 1 then both (syntaxCanonical (WitnessDispatch.field1 xs))
    (both (syntaxCanonical (WitnessDispatch.field2 xs)) (syntaxCanonical (WitnessDispatch.field3 xs))) else
  both (syntaxCanonical (WitnessDispatch.field1 xs)) (syntaxCanonical (WitnessDispatch.field2 xs))

def arithmeticFieldsCanonical (xs : List ℕ) : Bool :=
  if WitnessDispatch.headField xs = 5 then syntaxCanonical (WitnessDispatch.field2 xs) else true

theorem logicalFieldsCanonical_primrec : Primrec logicalFieldsCanonical := by
  have h1 := syntaxCanonical_primrec.comp WitnessDispatch.field1_primrec
  have h2 := syntaxCanonical_primrec.comp WitnessDispatch.field2_primrec
  have h3 := syntaxCanonical_primrec.comp WitnessDispatch.field3_primrec
  exact Primrec.ite (Primrec.eq.comp WitnessDispatch.headField_primrec (Primrec.const 5)) (Primrec.const true)
    (Primrec.ite (Primrec.eq.comp WitnessDispatch.headField_primrec (Primrec.const 6)) h1
      (Primrec.ite (Primrec.eq.comp WitnessDispatch.headField_primrec (Primrec.const 1))
        (both_primrec.comp h1 (both_primrec.comp h2 h3)) (both_primrec.comp h1 h2)))

theorem arithmeticFieldsCanonical_primrec : Primrec arithmeticFieldsCanonical :=
  Primrec.ite (Primrec.eq.comp WitnessDispatch.headField_primrec (Primrec.const 5))
    (syntaxCanonical_primrec.comp WitnessDispatch.field2_primrec) (Primrec.const true)

theorem logicalFieldsCanonical_fields {n : ℕ} (w : LogicalWitness n) :
    logicalFieldsCanonical (Numeric.logicalFields w) = true := by
  cases w <;> simp [logicalFieldsCanonical, Numeric.logicalFields, WitnessDispatch.headField, WitnessDispatch.field1, WitnessDispatch.field2,
    WitnessDispatch.field3, syntaxCanonical_formula, syntaxCanonical_term, both]

theorem arithmeticFieldsCanonical_fields (w : ArithmeticWitness) :
    arithmeticFieldsCanonical (Numeric.arithmeticFields w) = true := by
  cases w <;> simp [arithmeticFieldsCanonical, Numeric.arithmeticFields, WitnessDispatch.headField, WitnessDispatch.field2,
    syntaxCanonical_formula]

/-- A small option-elimination lemma keeps the field proofs independent of simp defaults. -/
theorem bind_some {α β : Type} (o : Option α) (f : α → Option β) (b : β) :
    o.bind f = some b ↔ ∃ a, o = some a ∧ f a = some b := by
  cases o <;> simp

theorem logicalFields_reencode {n : ℕ} (xs : List ℕ) (w : LogicalWitness n)
    (hd : Numeric.logicalFromFields n xs = some w)
    (hc : logicalFieldsCanonical xs = true) : Numeric.logicalFields w = xs := by
  rcases xs with _ | ⟨tag, xs⟩
  · simp [Numeric.logicalFromFields] at hd
  rcases tag with _ | (_ | (_ | (_ | (_ | (_ | (_ | tag))))))
  ·
    cases xs with
    | nil => simp [Numeric.logicalFromFields] at hd
    | cons a xs =>
      cases xs with
      | nil => simp [Numeric.logicalFromFields] at hd
      | cons b xs =>
        cases xs with
        | nil =>
          cases ha : Numeric.formulaDecode n a with
          | none => simp [Numeric.logicalFromFields, ha] at hd
          | some A =>
            cases hb : Numeric.formulaDecode n b with
            | none => simp [Numeric.logicalFromFields, ha, hb] at hd
            | some B =>
              have hw : LogicalWitness.k A B = w := by
                simpa [Numeric.logicalFromFields, ha, hb] using hd
              subst w
              have hg : syntaxCanonical a = true ∧ syntaxCanonical b = true := by
                simpa [logicalFieldsCanonical, WitnessDispatch.headField, WitnessDispatch.field1, WitnessDispatch.field2, WitnessDispatch.field3, both_true] using hc
              simp only [Numeric.logicalFields, formula_reencode A ha hg.1, formula_reencode B hb hg.2]
        | cons extra rest => simp [Numeric.logicalFromFields] at hd
  ·
    cases xs with
    | nil => simp [Numeric.logicalFromFields] at hd
    | cons a xs =>
      cases xs with
      | nil => simp [Numeric.logicalFromFields] at hd
      | cons b xs =>
        cases xs with
        | nil => simp [Numeric.logicalFromFields] at hd
        | cons c xs =>
          cases xs with
          | nil =>
            cases ha : Numeric.formulaDecode n a with
            | none => simp [Numeric.logicalFromFields, ha] at hd
            | some A =>
              cases hb : Numeric.formulaDecode n b with
              | none => simp [Numeric.logicalFromFields, ha, hb] at hd
              | some B =>
                cases hcdec : Numeric.formulaDecode n c with
                | none => simp [Numeric.logicalFromFields, ha, hb, hcdec] at hd
                | some C =>
                  have hw : LogicalWitness.s A B C = w := by
                    simpa [Numeric.logicalFromFields, ha, hb, hcdec] using hd
                  subst w
                  have hg : syntaxCanonical a = true ∧ syntaxCanonical b = true ∧ syntaxCanonical c = true := by
                    simpa [logicalFieldsCanonical, WitnessDispatch.headField, WitnessDispatch.field1, WitnessDispatch.field2, WitnessDispatch.field3, both_true] using hc
                  simp only [Numeric.logicalFields, formula_reencode A ha hg.1, formula_reencode B hb hg.2.1, formula_reencode C hcdec hg.2.2]
          | cons extra rest => simp [Numeric.logicalFromFields] at hd
  ·
    cases xs with
    | nil => simp [Numeric.logicalFromFields] at hd
    | cons a xs =>
      cases xs with
      | nil => simp [Numeric.logicalFromFields] at hd
      | cons b xs =>
        cases xs with
        | nil =>
          cases ha : Numeric.formulaDecode n a with
          | none => simp [Numeric.logicalFromFields, ha] at hd
          | some A =>
            cases hb : Numeric.formulaDecode n b with
            | none => simp [Numeric.logicalFromFields, ha, hb] at hd
            | some B =>
              have hw : LogicalWitness.classicalRule A B = w := by
                simpa [Numeric.logicalFromFields, ha, hb] using hd
              subst w
              have hg : syntaxCanonical a = true ∧ syntaxCanonical b = true := by
                simpa [logicalFieldsCanonical, WitnessDispatch.headField, WitnessDispatch.field1, WitnessDispatch.field2, WitnessDispatch.field3, both_true] using hc
              simp only [Numeric.logicalFields, formula_reencode A ha hg.1, formula_reencode B hb hg.2]
        | cons extra rest => simp [Numeric.logicalFromFields] at hd
  ·
    cases xs with
    | nil => simp [Numeric.logicalFromFields] at hd
    | cons a xs =>
      cases xs with
      | nil => simp [Numeric.logicalFromFields] at hd
      | cons t xs =>
        cases xs with
        | nil =>
          cases ha : Numeric.formulaDecode (n + 1) a with
          | none => simp [Numeric.logicalFromFields, ha] at hd
          | some A =>
            cases hu : Numeric.termDecode n t with
            | none => simp [Numeric.logicalFromFields, ha, hu] at hd
            | some u =>
              have hw : LogicalWitness.instantiate A u = w := by
                simpa [Numeric.logicalFromFields, ha, hu] using hd
              subst w
              have hg : syntaxCanonical a = true ∧ syntaxCanonical t = true := by
                simpa [logicalFieldsCanonical, WitnessDispatch.headField, WitnessDispatch.field1, WitnessDispatch.field2, WitnessDispatch.field3, both_true] using hc
              simp only [Numeric.logicalFields, formula_reencode A ha hg.1, term_reencode u hu hg.2]
        | cons extra rest => simp [Numeric.logicalFromFields] at hd
  ·
    cases xs with
    | nil => simp [Numeric.logicalFromFields] at hd
    | cons a xs =>
      cases xs with
      | nil => simp [Numeric.logicalFromFields] at hd
      | cons b xs =>
        cases xs with
        | nil =>
          cases ha : Numeric.formulaDecode n a with
          | none => simp [Numeric.logicalFromFields, ha] at hd
          | some A =>
            cases hb : Numeric.formulaDecode (n + 1) b with
            | none => simp [Numeric.logicalFromFields, ha, hb] at hd
            | some B =>
              have hw : LogicalWitness.freshImplication A B = w := by
                simpa [Numeric.logicalFromFields, ha, hb] using hd
              subst w
              have hg : syntaxCanonical a = true ∧ syntaxCanonical b = true := by
                simpa [logicalFieldsCanonical, WitnessDispatch.headField, WitnessDispatch.field1, WitnessDispatch.field2, WitnessDispatch.field3, both_true] using hc
              simp only [Numeric.logicalFields, formula_reencode A ha hg.1, formula_reencode B hb hg.2]
        | cons extra rest => simp [Numeric.logicalFromFields] at hd
  ·
    cases xs with
    | nil =>
      simp only [Numeric.logicalFromFields, Option.some.injEq] at hd
      subst w
      rfl
    | cons extra rest => simp [Numeric.logicalFromFields] at hd
  ·
    cases xs with
    | nil => simp [Numeric.logicalFromFields] at hd
    | cons a xs =>
      cases xs with
      | nil => simp [Numeric.logicalFromFields] at hd
      | cons i xs =>
        cases xs with
        | nil => simp [Numeric.logicalFromFields] at hd
        | cons j xs =>
          cases xs with
          | nil =>
            cases ha : Numeric.formulaDecode (n + 1) a with
            | none => simp [Numeric.logicalFromFields, ha] at hd
            | some A =>
              cases hx : Numeric.finDecode n i with
              | none => simp [Numeric.logicalFromFields, ha, hx] at hd
              | some x =>
                cases hy : Numeric.finDecode n j with
                | none => simp [Numeric.logicalFromFields, ha, hx, hy] at hd
                | some y =>
                  have hw : LogicalWitness.equalityReplacement A x y = w := by
                    simpa [Numeric.logicalFromFields, ha, hx, hy] using hd
                  subst w
                  have hca : syntaxCanonical a = true := by
                    simpa [logicalFieldsCanonical, WitnessDispatch.headField, WitnessDispatch.field1] using hc
                  simp only [Numeric.logicalFields, formula_reencode A ha hca, fin_reencode x hx, fin_reencode y hy]
          | cons extra rest => simp [Numeric.logicalFromFields] at hd
  · simp [Numeric.logicalFromFields] at hd

theorem arithmeticFields_reencode (xs : List ℕ) (w : ArithmeticWitness)
    (hd : Numeric.arithmeticFromFields xs = some w)
    (hc : arithmeticFieldsCanonical xs = true) : Numeric.arithmeticFields w = xs := by
  rcases xs with _ | ⟨tag, xs⟩
  · simp [Numeric.arithmeticFromFields] at hd
  rcases tag with _ | (_ | (_ | (_ | (_ | (_ | tag)))))
  ·
    cases xs with
    | nil =>
      simp only [Numeric.arithmeticFromFields, Option.some.injEq] at hd
      subst w
      rfl
    | cons extra rest => simp [Numeric.arithmeticFromFields] at hd
  ·
    cases xs with
    | nil =>
      simp only [Numeric.arithmeticFromFields, Option.some.injEq] at hd
      subst w
      rfl
    | cons extra rest => simp [Numeric.arithmeticFromFields] at hd
  ·
    cases xs with
    | nil =>
      simp only [Numeric.arithmeticFromFields, Option.some.injEq] at hd
      subst w
      rfl
    | cons extra rest => simp [Numeric.arithmeticFromFields] at hd
  ·
    cases xs with
    | nil =>
      simp only [Numeric.arithmeticFromFields, Option.some.injEq] at hd
      subst w
      rfl
    | cons extra rest => simp [Numeric.arithmeticFromFields] at hd
  ·
    cases xs with
    | nil =>
      simp only [Numeric.arithmeticFromFields, Option.some.injEq] at hd
      subst w
      rfl
    | cons extra rest => simp [Numeric.arithmeticFromFields] at hd
  ·
    cases xs with
    | nil => simp [Numeric.arithmeticFromFields] at hd
    | cons n xs =>
      cases xs with
      | nil => simp [Numeric.arithmeticFromFields] at hd
      | cons a xs =>
        cases xs with
        | nil =>
          cases ha : Numeric.formulaDecode (n + 1) a with
          | none => simp [Numeric.arithmeticFromFields, ha] at hd
          | some A =>
            have hw : ArithmeticWitness.p8 n A = w := by
              simpa [Numeric.arithmeticFromFields, ha] using hd
            subst w
            have hca : syntaxCanonical a = true := by
              simpa [arithmeticFieldsCanonical, WitnessDispatch.headField, WitnessDispatch.field2] using hc
            simp only [Numeric.arithmeticFields, formula_reencode A ha hca]
        | cons extra rest => simp [Numeric.arithmeticFromFields] at hd
  · simp [Numeric.arithmeticFromFields] at hd

/-- The outer packed-list equality is retained explicitly. -/
def packedCanonical (fields : List ℕ → Bool) (k : ℕ) : Bool :=
  Option.casesOn (Numeric.unpackFields k) false
    (fun xs => if Numeric.packFields xs = k then fields xs else false)

theorem packedCanonical_primrec (fields : List ℕ → Bool) (hf : Primrec fields) :
    Primrec (packedCanonical fields) := by
  have h : Primrec₂ (fun (k : ℕ) (xs : List ℕ) =>
      if Numeric.packFields xs = k then fields xs else false) :=
    Primrec.ite (Primrec.eq.comp (Numeric.packFields_primrec.comp Primrec.snd) Primrec.fst)
      (hf.comp Primrec.snd) (Primrec.const false)
  exact Primrec.option_casesOn Numeric.unpackFields_primrec (Primrec.const false) h

def logicalCanonical : ℕ → Bool := packedCanonical logicalFieldsCanonical
def arithmeticCanonical : ℕ → Bool := packedCanonical arithmeticFieldsCanonical

theorem logicalCanonical_primrec : Primrec logicalCanonical :=
  packedCanonical_primrec _ logicalFieldsCanonical_primrec

theorem arithmeticCanonical_primrec : Primrec arithmeticCanonical :=
  packedCanonical_primrec _ arithmeticFieldsCanonical_primrec

theorem logicalCanonical_code {n : ℕ} (w : LogicalWitness n) :
    logicalCanonical (Numeric.logicalCode w) = true := by
  simp [logicalCanonical, packedCanonical, Numeric.logicalCode, Numeric.unpackFields_pack,
    logicalFieldsCanonical_fields]

theorem arithmeticCanonical_code (w : ArithmeticWitness) :
    arithmeticCanonical (Numeric.arithmeticCode w) = true := by
  simp [arithmeticCanonical, packedCanonical, Numeric.arithmeticCode, Numeric.unpackFields_pack,
    arithmeticFieldsCanonical_fields]

theorem logical_reencode {n k : ℕ} (w : LogicalWitness n)
    (hd : Numeric.logicalDecode n k = some w) (hc : logicalCanonical k = true) :
    Numeric.logicalCode w = k := by
  cases hu : Numeric.unpackFields k with
  | none => simp [Numeric.logicalDecode, hu] at hd
  | some xs =>
    have hx : Numeric.logicalFromFields n xs = some w := by simpa [Numeric.logicalDecode, hu] using hd
    by_cases hp : Numeric.packFields xs = k
    · have hg : logicalFieldsCanonical xs = true := by
        simpa [logicalCanonical, packedCanonical, hu, hp] using hc
      exact (congrArg Numeric.packFields (logicalFields_reencode xs w hx hg)).trans hp
    · simp [logicalCanonical, packedCanonical, hu, hp] at hc

theorem arithmetic_reencode {k : ℕ} (w : ArithmeticWitness)
    (hd : Numeric.arithmeticDecode k = some w) (hc : arithmeticCanonical k = true) :
    Numeric.arithmeticCode w = k := by
  cases hu : Numeric.unpackFields k with
  | none => simp [Numeric.arithmeticDecode, hu] at hd
  | some xs =>
    have hx : Numeric.arithmeticFromFields xs = some w := by simpa [Numeric.arithmeticDecode, hu] using hd
    by_cases hp : Numeric.packFields xs = k
    · have hg : arithmeticFieldsCanonical xs = true := by
        simpa [arithmeticCanonical, packedCanonical, hu, hp] using hc
      exact (congrArg Numeric.packFields (arithmeticFields_reencode xs w hx hg)).trans hp
    · simp [arithmeticCanonical, packedCanonical, hu, hp] at hc

/-- Cache the scan result of the current suffix and its next two tails. -/
abbrev ScanState := Bool × Bool × Bool

def scanHead (tag : ℕ) (p : List ℕ × ScanState) : Bool :=
  if tag = 0 then
    if p.1 = [] then false else both (arithmeticCanonical (WitnessDispatch.headField p.1)) p.2.2.1
  else if tag = 1 then
    if p.1 = [] then false else both (logicalCanonical (WitnessDispatch.headField p.1)) p.2.2.1
  else if tag = 2 then
    if p.1 = [] then false else if p.1.tail = [] then false else
      both (syntaxCanonical (WitnessDispatch.headField p.1)) (both (syntaxCanonical (WitnessDispatch.field1 p.1)) p.2.2.2)
  else if tag = 3 then p.2.1
  else false

theorem scanHead_primrec : Primrec₂ scanHead := by
  have ht : Primrec (fun p : ℕ × (List ℕ × ScanState) => p.1) := Primrec.fst
  have hx : Primrec (fun p : ℕ × (List ℕ × ScanState) => p.2.1) := Primrec.fst.comp Primrec.snd
  have h0 : Primrec (fun p : ℕ × (List ℕ × ScanState) => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h1 : Primrec (fun p : ℕ × (List ℕ × ScanState) => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h2 : Primrec (fun p : ℕ × (List ℕ × ScanState) => p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have ha := Primrec.ite (Primrec.eq.comp hx (Primrec.const ([] : List ℕ)))
    (Primrec.const false) (both_primrec.comp (arithmeticCanonical_primrec.comp (WitnessDispatch.headField_primrec.comp hx)) h1)
  have hl := Primrec.ite (Primrec.eq.comp hx (Primrec.const ([] : List ℕ)))
    (Primrec.const false) (both_primrec.comp (logicalCanonical_primrec.comp (WitnessDispatch.headField_primrec.comp hx)) h1)
  have hm := Primrec.ite (Primrec.eq.comp hx (Primrec.const ([] : List ℕ))) (Primrec.const false)
    (Primrec.ite (Primrec.eq.comp (Primrec.list_tail.comp hx) (Primrec.const ([] : List ℕ)))
      (Primrec.const false) (both_primrec.comp (syntaxCanonical_primrec.comp (WitnessDispatch.headField_primrec.comp hx))
        (both_primrec.comp (syntaxCanonical_primrec.comp (WitnessDispatch.field1_primrec.comp hx)) h2)))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) ha
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) hl
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) hm
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) h0 (Primrec.const false))))

def scanState (xs : List ℕ) : ScanState :=
  List.rec (motive := fun _ => ScanState) (true, true, true)
    (fun tag tail state => (scanHead tag (tail, state), state.1, state.2.1)) xs

theorem scanState_primrec : Primrec scanState := by
  have hs : Primrec₂ (fun (_ : List ℕ) (p : ℕ × List ℕ × ScanState) =>
      (scanHead p.1 (p.2.1, p.2.2), p.2.2.1, p.2.2.2.1)) :=
    (scanHead_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  exact Primrec.list_rec Primrec.id (Primrec.const (true, true, true)) hs

def scan (xs : List ℕ) : Bool := (scanState xs).1

theorem scan_primrec : Primrec scan := Primrec.fst.comp scanState_primrec

theorem scan_nil : scan [] = true := rfl

theorem scan_arithmetic (w : ℕ) (rest : List ℕ) :
    scan (0 :: w :: rest) = both (arithmeticCanonical w) (scan rest) := rfl

theorem scan_logical (w : ℕ) (rest : List ℕ) :
    scan (1 :: w :: rest) = both (logicalCanonical w) (scan rest) := rfl

theorem scan_mp (a b : ℕ) (rest : List ℕ) :
    scan (2 :: a :: b :: rest) = both (syntaxCanonical a) (both (syntaxCanonical b) (scan rest)) := rfl

theorem scan_ug (rest : List ℕ) : scan (3 :: rest) = scan rest := rfl

theorem scan_unknown (tag : ℕ) (rest : List ℕ) : scan ((tag + 4) :: rest) = false := by
  simp [scan, scanState, scanHead]

theorem scan_encode {n : ℕ} (c : Certificate n) (rest : List ℕ) :
    scan (Numeric.encodeList c ++ rest) = scan rest := by
  induction c generalizing rest with
  | arithmetic w => simp [Numeric.encodeList, scan_arithmetic, arithmeticCanonical_code, both]
  | logical w => simp [Numeric.encodeList, scan_logical, logicalCanonical_code, both]
  | mp A B p q ihp ihq =>
    simp [Numeric.encodeList, List.append_assoc, scan_mp, syntaxCanonical_formula, both, ihp, ihq]
  | ug c ih => simp [Numeric.encodeList, scan_ug, ih]

/-- Canonical fields reconstruct exactly the consumed prefix, even if the proof is invalid. -/
theorem parse_reencode : ∀ (fuel n : ℕ) (xs : List ℕ) (c : Certificate n) (tail : List ℕ),
    Numeric.parse fuel n xs = some (c, tail) → scan xs = true →
      Numeric.encodeList c ++ tail = xs ∧ scan tail = true := by
  intro fuel
  induction fuel with
  | zero => intro n xs c tail hd hc; simp [Numeric.parse] at hd
  | succ fuel ih =>
    intro n xs c tail hd hc
    rcases xs with _ | ⟨tag, xs⟩
    · simp [Numeric.parse] at hd
    rcases tag with _ | (_ | (_ | (_ | tag)))
    · rcases xs with _ | ⟨w, rest⟩
      · simp [Numeric.parse] at hd
      cases hw : Numeric.arithmeticDecode w with
      | none => simp [Numeric.parse, hw] at hd
      | some d =>
        have he : (Certificate.arithmetic (n := n) d, rest) = (c, tail) := by
          simpa [Numeric.parse, hw] using hd
        have hec := congrArg Prod.fst he
        have het := congrArg Prod.snd he
        dsimp only at hec het
        subst c; subst tail
        obtain ⟨hcan, hr⟩ := (both_true _ _).mp (scan_arithmetic w rest ▸ hc)
        exact ⟨by simp [Numeric.encodeList, arithmetic_reencode d hw hcan], hr⟩
    · rcases xs with _ | ⟨w, rest⟩
      · simp [Numeric.parse] at hd
      cases hw : Numeric.logicalDecode n w with
      | none => simp [Numeric.parse, hw] at hd
      | some d =>
        have he : (Certificate.logical d, rest) = (c, tail) := by
          simpa [Numeric.parse, hw] using hd
        have hec := congrArg Prod.fst he
        have het := congrArg Prod.snd he
        dsimp only at hec het
        subst c; subst tail
        obtain ⟨hcan, hr⟩ := (both_true _ _).mp (scan_logical w rest ▸ hc)
        exact ⟨by simp [Numeric.encodeList, logical_reencode d hw hcan], hr⟩
    · rcases xs with _ | ⟨a, xs⟩
      · simp [Numeric.parse] at hd
      rcases xs with _ | ⟨b, rest⟩
      · simp [Numeric.parse] at hd
      cases ha : Numeric.formulaDecode n a with
      | none => simp [Numeric.parse, ha] at hd
      | some A =>
        cases hb : Numeric.formulaDecode n b with
        | none => simp [Numeric.parse, ha, hb] at hd
        | some B =>
          cases hp : Numeric.parse fuel n rest with
          | none => simp [Numeric.parse, ha, hb, hp] at hd
          | some p =>
            rcases p with ⟨p, mid⟩
            cases hq : Numeric.parse fuel n mid with
            | none => simp [Numeric.parse, ha, hb, hp, hq] at hd
            | some q =>
              rcases q with ⟨q, last⟩
              have he : (Certificate.mp A B p q, last) = (c, tail) := by
                simpa [Numeric.parse, ha, hb, hp, hq] using hd
              have hec := congrArg Prod.fst he
              have het := congrArg Prod.snd he
              dsimp only at hec het
              subst c; subst tail
              change both (syntaxCanonical a) (both (syntaxCanonical b) (scan rest)) = true at hc
              have hg : syntaxCanonical a = true ∧ syntaxCanonical b = true ∧ scan rest = true := by
                simpa only [both_true] using hc
              obtain ⟨ep, hmid⟩ := ih n rest p mid hp hg.2.2
              obtain ⟨eq, hlast⟩ := ih n mid q last hq hmid
              refine ⟨?_, hlast⟩
              simp only [Numeric.encodeList, List.cons_append, List.append_assoc,
                formula_reencode A ha hg.1, formula_reencode B hb hg.2.1]
              rw [eq, ep]
    · cases hp : Numeric.parse fuel (n + 1) xs with
      | none => simp [Numeric.parse, hp] at hd
      | some p =>
        rcases p with ⟨p, last⟩
        have he : (Certificate.ug p, last) = (c, tail) := by simpa [Numeric.parse, hp] using hd
        have hec := congrArg Prod.fst he
        have het := congrArg Prod.snd he
        dsimp only at hec het
        subst c; subst tail
        obtain ⟨ep, hlast⟩ := ih (n + 1) xs p last hp (scan_ug xs ▸ hc)
        exact ⟨by simp [Numeric.encodeList, ep], hlast⟩
    · simp [Numeric.parse] at hd

theorem scan_iff_reencode {fuel n : ℕ} (xs : List ℕ) (c : Certificate n)
    (h : Numeric.parse fuel n xs = some (c, [])) : scan xs = true ↔ Numeric.encodeList c = xs := by
  constructor
  · intro hc
    simpa using (parse_reencode fuel n xs c [] h hc).1
  · intro he
    rw [← he]
    simpa only [List.append_nil, scan_nil] using scan_encode c []

/-- Retain exactly the original list-level re-encoding guard. -/
def canonicalRun (n : ℕ) (xs : List ℕ) : Option ℕ :=
  if scan xs = true then Traversal.run n xs else none

theorem canonicalRun_primrec : Primrec₂ canonicalRun :=
  Primrec.ite (Primrec.eq.comp (scan_primrec.comp Primrec.snd) (Primrec.const true))
    UniformTraversal.run_primrec (Primrec.const none)

theorem canonicalRun_eq (n : ℕ) (xs : List ℕ) :
    canonicalRun n xs = ((Numeric.decodeList n xs).bind check).map Numeric.formulaCode := by
  cases hp : Numeric.parse xs.length n xs with
  | none =>
    simp [canonicalRun, Traversal.run, Traversal.traverse_spec, Traversal.checkedParse,
      Traversal.finish, Numeric.decodeList, hp]
  | some p =>
    rcases p with ⟨c, tail⟩
    cases tail with
    | nil =>
      have he := scan_iff_reencode xs c hp
      by_cases hc : scan xs = true
      · have hg := he.mp hc
        cases hcheck : check c <;>
          simp [canonicalRun, hc, Traversal.run, Traversal.traverse_spec, Traversal.checkedParse,
            Traversal.finish, Numeric.decodeList, hp, hg, hcheck]
      · have hg : Numeric.encodeList c ≠ xs := fun h => hc (he.mpr h)
        simp [canonicalRun, hc, Numeric.decodeList, hp, hg]
    | cons x tail =>
      cases hcheck : check c <;> simp [canonicalRun, Traversal.run, Traversal.traverse_spec,
        Traversal.checkedParse, Traversal.finish, Numeric.decodeList, hp, hcheck]

/-- Rearrange the existing packed guard without assuming decode is injective. -/
theorem decode_guard (n k : ℕ) :
    Numeric.decode n k = (Numeric.unpackFields k).bind
      (fun xs => if Numeric.packFields xs = k then Numeric.decodeList n xs else none) := by
  cases hx : Numeric.unpackFields k with
  | none => simp [Numeric.decode, hx]
  | some xs =>
    cases hd : Numeric.decodeList n xs with
    | none => simp [Numeric.decode, hx, hd]
    | some c =>
      have he : Numeric.encode c = Numeric.packFields xs :=
        congrArg Numeric.packFields (Numeric.decodeList_sound n xs c hd)
      simp [Numeric.decode, hx, hd, he]

def canonicalPacked (n k : ℕ) : Option ℕ :=
  (Numeric.unpackFields k).bind
    (fun xs => if Numeric.packFields xs = k then canonicalRun n xs else none)

theorem canonicalPacked_primrec : Primrec₂ canonicalPacked := by
  have h : Primrec₂ (fun (p : ℕ × ℕ) (xs : List ℕ) =>
      if Numeric.packFields xs = p.2 then canonicalRun p.1 xs else none) :=
    Primrec.ite (Primrec.eq.comp (Numeric.packFields_primrec.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (canonicalRun_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const none)
  exact Primrec.option_bind (Numeric.unpackFields_primrec.comp Primrec.snd) h

theorem canonicalPacked_eq (n k : ℕ) :
    canonicalPacked n k = (Numeric.checkCode n k).map Numeric.formulaCode := by
  unfold canonicalPacked Numeric.checkCode
  rw [decode_guard]
  cases hx : Numeric.unpackFields k with
  | none => rfl
  | some xs =>
    change (if Numeric.packFields xs = k then canonicalRun n xs else none) =
      ((if Numeric.packFields xs = k then Numeric.decodeList n xs else none).bind check).map Numeric.formulaCode
    by_cases hk : Numeric.packFields xs = k
    · simp only [ite_eq_left hk]
      exact canonicalRun_eq n xs
    · simp [hk]

theorem checkCode_numeric_primrec :
    Primrec₂ (fun n k => (Numeric.checkCode n k).map Numeric.formulaCode) :=
  canonicalPacked_primrec.of_eq (fun n k => canonicalPacked_eq n k)

theorem checkCode_numeric_computable :
    Computable₂ (fun n k => (Numeric.checkCode n k).map Numeric.formulaCode) :=
  checkCode_numeric_primrec.to_comp

theorem checkCode_recover (n k : ℕ) :
    (canonicalPacked n k).bind (Numeric.formulaDecode n) = Numeric.checkCode n k := by
  rw [canonicalPacked_eq]
  cases Numeric.checkCode n k <;> simp [Numeric.formulaDecode_code]

theorem checkCode_primrec (n : ℕ) : Primrec (Numeric.checkCode n) := by
  have h : Primrec (fun k => (canonicalPacked n k).bind (Numeric.formulaDecode n)) :=
    Primrec.option_bind (canonicalPacked_primrec.comp (Primrec.const n) Primrec.id)
      ((Computation.formulaDecode_primrec n).comp Primrec.snd)
  exact h.of_eq (checkCode_recover n)

theorem checkCode_computable (n : ℕ) : Computable (Numeric.checkCode n) :=
  (checkCode_primrec n).to_comp

/-- The target is decoded and expanded by the original checked interface. -/
def verifier (n : ℕ) (p : ℕ × ℕ) : Bool :=
  AxiomProcessing.compareExpanded n (p.1, canonicalPacked n p.2)

theorem verifier_primrec : Primrec₂ verifier :=
  AxiomProcessing.compareExpanded_primrec.comp Primrec.fst
    ((Primrec.fst.comp Primrec.snd).pair
      (canonicalPacked_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))

theorem verifier_eq (n f k : ℕ) : verifier n (f, k) = Numeric.verifyCode n f k := by
  rw [verifier, canonicalPacked_eq, AxiomProcessing.verifyCode_eq_compareExpanded]

theorem verifyCode_primrec :
    Primrec (fun p : ℕ × ℕ × ℕ => Numeric.verifyCode p.1 p.2.1 p.2.2) :=
  Primrec.of_eq verifier_primrec (fun p : ℕ × ℕ × ℕ => verifier_eq p.1 p.2.1 p.2.2)

theorem verifyCode_computable :
    Computable (fun p : ℕ × ℕ × ℕ => Numeric.verifyCode p.1 p.2.1 p.2.2) :=
  verifyCode_primrec.to_comp

theorem canonicalPacked_encode {n : ℕ} (c : Certificate n) :
    canonicalPacked n (Numeric.encode c) = (check c).map Numeric.formulaCode := by
  rw [canonicalPacked_eq, Numeric.checkCode_encode]

theorem canonicalRun_encode {n : ℕ} (c : Certificate n) :
    canonicalRun n (Numeric.encodeList c) = (check c).map Numeric.formulaCode := by
  rw [canonicalRun_eq, Numeric.decodeList_encode]
  rfl

theorem canonicalPacked_derives {n : ℕ} (k : ℕ) (A : Original.Syntax n)
    (h : canonicalPacked n k = some (Numeric.formulaCode A)) :
    PsCalculus.Derives PsCalculus.PsTheory A := by
  rw [canonicalPacked_eq] at h
  cases hc : Numeric.checkCode n k with
  | none => simp [hc] at h
  | some B =>
    have he : Numeric.formulaCode B = Numeric.formulaCode A := by simpa [hc] using h
    have hBA := Computation.formulaCode_injective n he
    subst B
    exact Numeric.checkCode_sound hc

theorem canonicalPacked_valid {n : ℕ} (k : ℕ) (A : Original.Syntax n)
    (h : canonicalPacked n k = some (Numeric.formulaCode A)) : PsLogic.Valid A :=
  PsCalculus.derives_sound PsCalculus.psTheory_valid (canonicalPacked_derives k A h)

theorem verifier_iff_provable {n : ℕ} (A : Original.Syntax n) :
    (∃ k, verifier n (Numeric.formulaCode A, k) = true) ↔ PsCalculus.Provable PsCalculus.PsTheory A := by
  simp only [verifier_eq]
  exact Numeric.numeric_iff_provable A

theorem verifier_iff_named {n : ℕ} (A : Original.Syntax n) :
    (∃ k, verifier n (Numeric.formulaCode A, k) = true) ↔
      PsNamed.NamedProvable PsNamed.NamedPsTheory (PsNamed.canonicalReify A) := by
  simp only [verifier_eq]
  exact Numeric.numeric_iff_named A

theorem verifier_iff_open {n : ℕ} (A : Original.Syntax n) :
    (∃ k, verifier n (Numeric.formulaCode A, k) = true) ↔
      PsCalculus.Provable PsNamed.OpenPsTheory A := by
  simp only [verifier_eq]
  exact Numeric.numeric_iff_openPs A

theorem verifier_valid {n : ℕ} (A : Original.Syntax n) (k : ℕ)
    (h : verifier n (Numeric.formulaCode A, k) = true) : PsLogic.Valid A :=
  Numeric.numeric_standard_sound (by simpa only [verifier_eq] using h)

theorem canonicalPacked_malformed (n k : ℕ) (h : Numeric.decode n k = none) :
    canonicalPacked n k = none := by simp [canonicalPacked_eq, Numeric.checkCode, h]

theorem verifier_malformed_formula (n f k : ℕ) (h : Numeric.formulaDecode n f = none) :
    verifier n (f, k) = false := by rw [verifier_eq]; exact Numeric.malformed_formula_rejected n f k h

theorem verifier_malformed_certificate (n f k : ℕ) (h : Numeric.decode n k = none) :
    verifier n (f, k) = false := by rw [verifier_eq]; exact Numeric.malformed_certificate_rejected n f k h

theorem canonicalRun_noncanonical (n : ℕ) (xs : List ℕ) (h : scan xs = false) :
    canonicalRun n xs = none := by simp [canonicalRun, h]

theorem canonicalPacked_outer_guard (n k : ℕ) (xs : List ℕ)
    (hu : Numeric.unpackFields k = some xs) (hp : Numeric.packFields xs ≠ k) :
    canonicalPacked n k = none := by simp [canonicalPacked, hu, hp]

theorem canonicalPacked_reflexivity (n : ℕ) :
    canonicalPacked n (Numeric.encode (reflexivityCertificate n)) =
      some (Numeric.formulaCode (PsCalculus.expand (reflexivityFormula n))) := by
  rw [canonicalPacked_encode]
  rfl

theorem canonicalPacked_closed_reflexivity :
    canonicalPacked 0 (Numeric.encode (reflexivityCertificate 0)) =
      some (Numeric.formulaCode (PsCalculus.expand (reflexivityFormula 0))) := canonicalPacked_reflexivity 0

theorem canonicalPacked_mp_example (n : ℕ) :
    canonicalPacked n (Numeric.encode (mpExample n)) =
      some (Numeric.formulaCode (PsCalculus.expand (.imp (reflexivityFormula n) (reflexivityFormula n)))) := by
  rw [canonicalPacked_encode]
  rfl

theorem canonicalPacked_nested_generalization (n : ℕ) :
    canonicalPacked n (Numeric.encode (Certificate.ug (Certificate.ug (reflexivityCertificate (n + 1 + 1))))) =
      some (Numeric.formulaCode (.all (.all (PsCalculus.expand (reflexivityFormula (n + 1 + 1)))))) := by
  rw [canonicalPacked_encode]
  rfl

theorem canonicalPacked_rejects_vacuous_p8 (n : ℕ) :
    canonicalPacked n (Numeric.encode (Certificate.arithmetic (n := n) (.p8 0 (.eq .zero .zero)))) = none := by
  rw [canonicalPacked_encode]
  rfl

end CanonicalChecker
end PsCertificates
end YuTong.Presburger
