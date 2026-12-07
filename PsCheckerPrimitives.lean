module

public import PsCertificateEncoding
public import ScopedSyntaxComputability

/-!
Primitive-recursive operations used by the existing Ps certificate checker.
The uniform numeric interfaces have scope as an input. Correspondence lemmas
identify their outputs with the original checker's mp and ug branches.
Axiom construction, side-condition checking, and whole-tree traversal are
not classified here. No full-checker computability hypothesis is assumed.
Awaiting local Lean compilation and kernel axiom audit.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace YuTong.Presburger
namespace PsCertificates
namespace Computation

theorem bool_eq_of_true_iff (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Constructive equality from the previously verified Boolean comparison. -/
instance formulaDecidableEq (n : ℕ) : DecidableEq (Original.Syntax n) := fun A B =>
  if h : formulaEq A B = true then
    isTrue ((formulaEq_correct A B).mp h)
  else
    isFalse (fun he => h ((formulaEq_correct A B).mpr he))

/-- The previous numeric syntax representation is exactly the justified one. -/
theorem formulaCode_eq_encode {n : ℕ} (A : Original.Syntax n) :
    Numeric.formulaCode A = Encodable.encode A := rfl

theorem formulaDecode_eq_decode (n k : ℕ) :
    Numeric.formulaDecode n k = (Encodable.decode k : Option (Original.Syntax n)) := rfl

theorem formulaCode_primrec (n : ℕ) : Primrec (@Numeric.formulaCode n) :=
  Primrec.encode

theorem formulaDecode_primrec (n : ℕ) : Primrec (Numeric.formulaDecode n) :=
  Primrec.decode

theorem formulaCode_injective (n : ℕ) : Function.Injective (@Numeric.formulaCode n) := by
  intro A B h
  have hd := congrArg (Numeric.formulaDecode n) h
  simpa only [Numeric.formulaDecode_code, Option.some.injEq] using hd

theorem formulaCode_eq_iff {n : ℕ} (A B : Original.Syntax n) :
    Numeric.formulaCode A = Numeric.formulaCode B ↔ A = B :=
  ⟨fun h => formulaCode_injective n h, fun h => congrArg Numeric.formulaCode h⟩

theorem formulaEq_eq_if {n : ℕ} (A B : Original.Syntax n) :
    formulaEq A B = (if A = B then true else false) := by
  apply bool_eq_of_true_iff
  simp [formulaEq_correct]

theorem formulaEq_primrec (n : ℕ) : Primrec₂ (@formulaEq n) := by
  have h : Primrec (fun p : Original.Syntax n × Original.Syntax n =>
      if p.1 = p.2 then true else false) :=
    Primrec.ite Primrec.eq (Primrec.const true) (Primrec.const false)
  exact h.of_eq (fun p => (formulaEq_eq_if p.1 p.2).symm)

theorem resultMatches_eq_if {n : ℕ} (r : Option (Original.Syntax n)) (A : Original.Syntax n) :
    resultMatches r A = (if r = some A then true else false) := by
  apply bool_eq_of_true_iff
  simp [resultMatches_correct]

theorem resultMatches_primrec (n : ℕ) : Primrec₂ (@resultMatches n) := by
  have h : Primrec (fun p : Option (Original.Syntax n) × Original.Syntax n =>
      if p.1 = some p.2 then true else false) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.option_some.comp Primrec.snd))
      (Primrec.const true) (Primrec.const false)
  exact h.of_eq (fun p => (resultMatches_eq_if p.1 p.2).symm)

/-- A generic operation on already computed optional results. -/
def pairResults {α β : Type} (p : Option α × Option β) : Option (α × β) :=
  p.1.bind (fun a => p.2.map (fun b => (a, b)))

theorem pairResults_primrec (α β : Type) [Primcodable α] [Primcodable β] :
    Primrec (@pairResults α β) := by
  have hg : Primrec₂ (fun (p : Option α × Option β) (a : α) =>
      p.2.map (fun b => (a, b))) :=
    Primrec.option_map (Primrec.snd.comp Primrec.fst)
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.option_bind Primrec.fst hg

/-- Reuse the uniform parser, whose output has a fixed token-list type. -/
theorem tokens_decode_eq (n k : ℕ) :
    ComputabilityFoundation.syntaxDecodeTokenNumber n k =
      (Numeric.formulaDecode n k).map Encoding.encodeFormula := by
  cases hu : ComputabilityFoundation.unpack k with
  | none => simp [ComputabilityFoundation.syntaxDecodeTokenNumber, Numeric.formulaDecode, hu]
  | some code =>
      simpa [ComputabilityFoundation.syntaxDecodeTokenNumber, Numeric.formulaDecode, hu] using
        ComputabilityFoundation.canonicalDecodeTokens_eq_decode n code

/-- Normalize a successful formula decode to its canonical numeric encoding. -/
def normalizeFormula (n k : ℕ) : Option ℕ :=
  (ComputabilityFoundation.syntaxDecodeTokenNumber n k).map ComputabilityFoundation.pack

theorem normalizeFormula_primrec : Primrec₂ normalizeFormula :=
  (Primrec.option_map₁ ComputabilityFoundation.pack_primrec).comp
    ComputabilityFoundation.syntaxDecodeTokenNumber_primrec

theorem normalizeFormula_eq (n k : ℕ) :
    normalizeFormula n k = (Numeric.formulaDecode n k).map Numeric.formulaCode := by
  rw [normalizeFormula, tokens_decode_eq]
  cases Numeric.formulaDecode n k <;> rfl

theorem normalizeFormula_code {n : ℕ} (A : Original.Syntax n) :
    normalizeFormula n (Numeric.formulaCode A) = some (Numeric.formulaCode A) := by
  rw [normalizeFormula_eq, Numeric.formulaDecode_code]
  rfl

theorem normalizeFormula_invalid (n k : ℕ) (h : Numeric.formulaDecode n k = none) :
    normalizeFormula n k = none := by rw [normalizeFormula_eq, h]; rfl

theorem normalizeFormula_idempotent (n k : ℕ) :
    (normalizeFormula n k).bind (normalizeFormula n) = normalizeFormula n k := by
  rw [normalizeFormula_eq n k]
  cases Numeric.formulaDecode n k with
  | none => rfl
  | some A => exact normalizeFormula_code A

/-- The syntactic implication constructor on token pairs. -/
def implicationCode (p : ComputabilityFoundation.TermTokens × ComputabilityFoundation.TermTokens) : ℕ :=
  ComputabilityFoundation.pack (.imp :: (p.1 ++ p.2))

theorem implicationCode_primrec : Primrec implicationCode :=
  ComputabilityFoundation.pack_primrec.comp
    (Primrec.list_cons.comp (Primrec.const Encoding.Token.imp)
      (Primrec.list_append.comp Primrec.fst Primrec.snd))

def numberImp (n : ℕ) (p : ℕ × ℕ) : Option ℕ :=
  (pairResults (ComputabilityFoundation.syntaxDecodeTokenNumber n p.1,
    ComputabilityFoundation.syntaxDecodeTokenNumber n p.2)).map implicationCode

theorem numberImp_primrec : Primrec₂ numberImp := by
  have ha : Primrec (fun p : ℕ × (ℕ × ℕ) =>
      ComputabilityFoundation.syntaxDecodeTokenNumber p.1 p.2.1) :=
    ComputabilityFoundation.syntaxDecodeTokenNumber_primrec.comp Primrec.fst
      (Primrec.fst.comp Primrec.snd)
  have hb : Primrec (fun p : ℕ × (ℕ × ℕ) =>
      ComputabilityFoundation.syntaxDecodeTokenNumber p.1 p.2.2) :=
    ComputabilityFoundation.syntaxDecodeTokenNumber_primrec.comp Primrec.fst
      (Primrec.snd.comp Primrec.snd)
  exact (Primrec.option_map₁ implicationCode_primrec).comp
    ((pairResults_primrec _ _).comp (ha.pair hb))

theorem numberImp_eq (n a b : ℕ) :
    numberImp n (a, b) = (Numeric.formulaDecode n a).bind (fun A =>
      (Numeric.formulaDecode n b).map (fun B => Numeric.formulaCode (.imp A B))) := by
  simp only [numberImp, tokens_decode_eq]
  cases Numeric.formulaDecode n a <;> cases Numeric.formulaDecode n b <;> rfl

theorem numberImp_code {n : ℕ} (A B : Original.Syntax n) :
    numberImp n (Numeric.formulaCode A, Numeric.formulaCode B) =
      some (Numeric.formulaCode (.imp A B)) := by
  simp [numberImp_eq, Numeric.formulaDecode_code]

/-- Quantify a decoded body at scope n+1 to produce a formula at scope n. -/
def universalCode (code : ComputabilityFoundation.TermTokens) : ℕ :=
  ComputabilityFoundation.pack (.all :: code)

theorem universalCode_primrec : Primrec universalCode :=
  ComputabilityFoundation.pack_primrec.comp
    (Primrec.list_cons.comp (Primrec.const Encoding.Token.all) Primrec.id)

def numberAll (n k : ℕ) : Option ℕ :=
  (ComputabilityFoundation.syntaxDecodeTokenNumber (n + 1) k).map universalCode

theorem numberAll_primrec : Primrec₂ numberAll :=
  (Primrec.option_map₁ universalCode_primrec).comp
    (ComputabilityFoundation.syntaxDecodeTokenNumber_primrec.comp
      (Primrec.succ.comp Primrec.fst) Primrec.snd)

theorem numberAll_eq (n k : ℕ) :
    numberAll n k = (Numeric.formulaDecode (n + 1) k).map
      (fun A => Numeric.formulaCode (Original.Syntax.all A)) := by
  simp only [numberAll, tokens_decode_eq]
  cases Numeric.formulaDecode (n + 1) k <;> rfl

theorem numberAll_code {n : ℕ} (A : Original.Syntax (n + 1)) :
    numberAll n (Numeric.formulaCode A) = some (Numeric.formulaCode (Original.Syntax.all A)) := by
  simp [numberAll_eq, Numeric.formulaDecode_code]

/-- Targets are (implication, antecedent, consequent), in canonical codes. -/
abbrev MPTargets := ℕ × ℕ × ℕ
abbrev MPResults := Option ℕ × Option ℕ
abbrev MPInput := (ℕ × ℕ) × MPResults

def ruleGate (targets : MPTargets) (results : MPResults) : Option ℕ :=
  if results.1 = some targets.1 then
    if results.2 = some targets.2.1 then some targets.2.2 else none
  else none

theorem ruleGate_primrec : Primrec₂ ruleGate := by
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.ite
      (Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.option_some.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.const none))
    (Primrec.const none)

def mpTargets (n : ℕ) (p : ℕ × ℕ) : Option MPTargets :=
  pairResults (numberImp n p, pairResults (normalizeFormula n p.1, normalizeFormula n p.2))

theorem mpTargets_primrec : Primrec₂ mpTargets := by
  have ha : Primrec (fun p : ℕ × (ℕ × ℕ) => normalizeFormula p.1 p.2.1) :=
    normalizeFormula_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hb : Primrec (fun p : ℕ × (ℕ × ℕ) => normalizeFormula p.1 p.2.2) :=
    normalizeFormula_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  exact (pairResults_primrec _ _).comp
    (Primrec.pair numberImp_primrec ((pairResults_primrec _ _).comp (ha.pair hb)))

theorem mpTargets_code {n : ℕ} (A B : Original.Syntax n) :
    mpTargets n (Numeric.formulaCode A, Numeric.formulaCode B) =
      some (Numeric.formulaCode (.imp A B), Numeric.formulaCode A, Numeric.formulaCode B) := by
  simp [mpTargets, numberImp_code, normalizeFormula_code, pairResults]

/-- Operate on already computed child results; do not traverse a certificate. -/
def mpNumber (n : ℕ) (p : MPInput) : Option ℕ :=
  (mpTargets n p.1).bind (fun targets => ruleGate targets p.2)

theorem mpNumber_primrec : Primrec₂ mpNumber := by
  have hr : Primrec (fun p : ℕ × MPInput => mpTargets p.1 p.2.1) :=
    mpTargets_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hg : Primrec₂ (fun (p : ℕ × MPInput) (targets : MPTargets) => ruleGate targets p.2.2) :=
    ruleGate_primrec.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  exact Primrec.option_bind hr hg

/-- The typed operation is the checker's existing mp branch, factored out. -/
def mpStep {n : ℕ} (A B : Original.Syntax n)
    (major minor : Option (Original.Syntax n)) : Option (Original.Syntax n) :=
  if resultMatches major (.imp A B) && resultMatches minor A then some B else none

theorem map_formulaCode_eq_some_iff {n : ℕ} (r : Option (Original.Syntax n)) (A : Original.Syntax n) :
    r.map Numeric.formulaCode = some (Numeric.formulaCode A) ↔ r = some A := by
  cases r <;> simp [formulaCode_eq_iff]

theorem mpNumber_on_codes {n : ℕ} (A B : Original.Syntax n)
    (major minor : Option (Original.Syntax n)) :
    mpNumber n ((Numeric.formulaCode A, Numeric.formulaCode B),
      (major.map Numeric.formulaCode, minor.map Numeric.formulaCode)) =
      (mpStep A B major minor).map Numeric.formulaCode := by
  by_cases hm : major = some (.imp A B) <;> by_cases hn : minor = some A <;>
    simp [mpNumber, mpTargets_code, ruleGate,
      formulaCode_eq_iff, mpStep, resultMatches_eq_if, hm, hn]

theorem mpNumber_check {n : ℕ} (A B : Original.Syntax n) (major minor : Certificate n) :
    mpNumber n ((Numeric.formulaCode A, Numeric.formulaCode B),
      ((check major).map Numeric.formulaCode, (check minor).map Numeric.formulaCode)) =
      (check (.mp A B major minor)).map Numeric.formulaCode := by
  rw [mpNumber_on_codes]
  rfl

def ugNumber (n : ℕ) (body : Option ℕ) : Option ℕ := body.bind (numberAll n)

theorem ugNumber_primrec : Primrec₂ ugNumber := by
  have hg : Primrec₂ (fun (p : ℕ × Option ℕ) (k : ℕ) => numberAll p.1 k) :=
    numberAll_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind Primrec.snd hg

theorem ugNumber_on_codes {n : ℕ} (body : Option (Original.Syntax (n + 1))) :
    ugNumber n (body.map Numeric.formulaCode) =
      (body.map Original.Syntax.all).map Numeric.formulaCode := by
  cases body with
  | none => rfl
  | some A => simpa [ugNumber] using numberAll_code A

theorem ugNumber_check {n : ℕ} (body : Certificate (n + 1)) :
    ugNumber n ((check body).map Numeric.formulaCode) =
      (check (.ug body)).map Numeric.formulaCode := by
  rw [ugNumber_on_codes]
  rfl

/-- Formula comparison on already canonical numeric outputs. -/
def matchNumber (r : Option ℕ) (expected : ℕ) : Bool :=
  if r = some expected then true else false

theorem matchNumber_primrec : Primrec₂ matchNumber :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.option_some.comp Primrec.snd))
    (Primrec.const true) (Primrec.const false)

theorem matchNumber_on_codes {n : ℕ} (r : Option (Original.Syntax n)) (A : Original.Syntax n) :
    matchNumber (r.map Numeric.formulaCode) (Numeric.formulaCode A) = resultMatches r A := by
  simp only [matchNumber, map_formulaCode_eq_some_iff, resultMatches_eq_if]

/-- This equality locates the remaining work precisely: computing the proof
result and expanding the target formula are not classified in this module. -/
theorem verifyCode_eq_matchNumber {n : ℕ} (A : Original.Syntax n) (k : ℕ) :
    Numeric.verifyCode n (Numeric.formulaCode A) k =
      matchNumber ((Numeric.checkCode n k).map Numeric.formulaCode)
        (Numeric.formulaCode (PsCalculus.expand A)) := by
  rw [matchNumber_on_codes]
  simp [Numeric.verifyCode, Numeric.formulaDecode_code]

theorem mpNumber_computable : Computable₂ mpNumber := mpNumber_primrec.to_comp

theorem ugNumber_computable : Computable₂ ugNumber := ugNumber_primrec.to_comp

theorem normalizeFormula_computable : Computable₂ normalizeFormula := normalizeFormula_primrec.to_comp

theorem mpNumber_failed_major {n : ℕ} (A B : Original.Syntax n) (minor : Option ℕ) :
    mpNumber n ((Numeric.formulaCode A, Numeric.formulaCode B), (none, minor)) = none := by
  simp [mpNumber, mpTargets_code, ruleGate]

theorem mpNumber_failed_minor {n : ℕ} (A B : Original.Syntax n) (major : Option ℕ) :
    mpNumber n ((Numeric.formulaCode A, Numeric.formulaCode B), (major, none)) = none := by
  simp [mpNumber, mpTargets_code, ruleGate]

theorem ugNumber_failed (n : ℕ) : ugNumber n none = none := rfl

theorem mpNumber_wrong_major (n : ℕ) :
    mpNumber n ((Numeric.formulaCode (reflexivityFormula n), Numeric.formulaCode (reflexivityFormula n)),
      (some (Numeric.formulaCode (reflexivityFormula n)), some (Numeric.formulaCode (reflexivityFormula n)))) = none := by
  have h := mpNumber_check (reflexivityFormula n) (reflexivityFormula n)
    (reflexivityCertificate n) (reflexivityCertificate n)
  rw [wrong_major_rejected] at h
  exact h

end Computation
end PsCertificates
end YuTong.Presburger
