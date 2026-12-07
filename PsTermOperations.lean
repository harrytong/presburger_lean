module

public import PsAxiomProcessing

/-!
Primitive-recursive term substitution/renaming on the existing token syntax,
and uniform universal closure. The stack transformer is proved syntactically
correct for every term and every replacement function satisfying the stated
encoding equations. No semantic oracle or full-checker computability is assumed.
Formula substitution beneath binders remains a separate obligation.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger
namespace PsCertificates
namespace TermOperations

abbrev Tokens := List Encoding.Token
abbrev Frame := ℕ × Tokens
abbrev Stack := List Frame

/-- Index frames and term frames share a representation. Valid syntax controls
which component is read; the public numeric wrappers validate separately. -/
def unary (f : Frame → Frame) (s : Stack) : Stack :=
  List.casesOn s [] (fun p rest => f p :: rest)

def addStack (s : Stack) : Stack :=
  List.casesOn s [] (fun p tail =>
    List.casesOn tail [] (fun q rest => (0, .add :: (p.2 ++ q.2)) :: rest))

theorem unary_parameterized_primrec {α : Type} [Primcodable α]
    (f : α → Frame → Frame) (hf : Primrec₂ f) :
    Primrec₂ (fun a s => unary (f a) s) := by
  have hs : Primrec₂ (fun (p : α × Stack) (q : Frame × Stack) => f p.1 q.1 :: q.2) :=
    Primrec.list_cons.comp
      (hf.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_casesOn Primrec.snd (Primrec.const []) hs

theorem addStack_primrec : Primrec addStack := by
  have hs : Primrec₂ (fun (p : Frame × Stack) (q : Frame × Stack) =>
      (0, Encoding.Token.add :: (p.1.2 ++ q.1.2)) :: q.2) :=
    Primrec.list_cons.comp
      ((Primrec.const 0).pair
        (Primrec.list_cons.comp (Primrec.const Encoding.Token.add)
          (Primrec.list_append.comp
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))))
      (Primrec.snd.comp Primrec.snd)
  have ht : Primrec (fun p : Frame × Stack =>
      List.casesOn (motive := fun _ => Stack) p.2 []
        (fun q rest => (0, Encoding.Token.add :: (p.1.2 ++ q.2)) :: rest)) :=
    Primrec.list_casesOn Primrec.snd (Primrec.const []) hs
  have ho : Primrec₂ (fun (_ : Stack) (p : Frame × Stack) =>
      List.casesOn (motive := fun _ => Stack) p.2 []
        (fun q rest => (0, Encoding.Token.add :: (p.1.2 ++ q.2)) :: rest)) :=
    ht.comp Primrec.snd
  exact Primrec.list_casesOn Primrec.id (Primrec.const []) ho

def step (rep : ℕ → Tokens) (tag : Encoding.Token) (s : Stack) : Stack :=
  if tag = .zero then (0, [.zero]) :: s
  else if tag = .indexEnd then (0, []) :: s
  else if tag = .indexStep then unary (fun p => (p.1 + 1, [])) s
  else if tag = .var then unary (fun p => (0, rep p.1)) s
  else if tag = .succ then unary (fun p => (0, .succ :: p.2)) s
  else if tag = .add then addStack s
  else []

theorem step_parameterized_primrec {α : Type} [Primcodable α]
    (rep : α → ℕ → Tokens) (hr : Primrec₂ rep) :
    Primrec₂ (fun a (p : Encoding.Token × Stack) => step (rep a) p.1 p.2) := by
  have ht : Primrec (fun p : α × (Encoding.Token × Stack) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hs : Primrec (fun p : α × (Encoding.Token × Stack) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hi : Primrec₂ (fun (_ : α) (p : Frame) => (p.1 + 1, ([] : Tokens))) :=
    (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.const [])
  have hv : Primrec₂ (fun a (p : Frame) => (0, rep a p.1)) :=
    (Primrec.const 0).pair (hr.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  have hu : Primrec₂ (fun (_ : α) (p : Frame) => (0, Encoding.Token.succ :: p.2)) :=
    (Primrec.const 0).pair
      (Primrec.list_cons.comp (Primrec.const Encoding.Token.succ) (Primrec.snd.comp Primrec.snd))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.zero))
    (Primrec.list_cons.comp (Primrec.const (0, [Encoding.Token.zero])) hs)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.indexEnd))
      (Primrec.list_cons.comp (Primrec.const (0, ([] : Tokens))) hs)
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.indexStep))
        ((unary_parameterized_primrec _ hi).comp Primrec.fst hs)
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.var))
          ((unary_parameterized_primrec _ hv).comp Primrec.fst hs)
          (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.succ))
            ((unary_parameterized_primrec _ hu).comp Primrec.fst hs)
            (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.add))
              (addStack_primrec.comp hs) (Primrec.const []))))))

def run (rep : ℕ → Tokens) (code : Tokens) (s : Stack) : Stack :=
  code.foldr (step rep) s

theorem run_parameterized_primrec {α : Type} [Primcodable α]
    (rep : α → ℕ → Tokens) (hr : Primrec₂ rep) :
    Primrec₂ (fun a (p : Tokens × Stack) => run (rep a) p.1 p.2) := by
  have hs : Primrec₂ (fun (p : α × (Tokens × Stack)) (q : Encoding.Token × Stack) =>
      step (rep p.1) q.1 q.2) :=
    (step_parameterized_primrec rep hr).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.list_foldr (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd) hs

theorem run_nil (rep : ℕ → Tokens) (s : Stack) : run rep [] s = s := rfl

theorem run_cons (rep : ℕ → Tokens) (tag : Encoding.Token) (code : Tokens) (s : Stack) :
    run rep (tag :: code) s = step rep tag (run rep code s) := rfl

theorem run_append (rep : ℕ → Tokens) (a b : Tokens) (s : Stack) :
    run rep (a ++ b) s = run rep a (run rep b s) := by
  induction a with
  | nil => rfl
  | cons tag a ih => simp only [List.cons_append, run_cons, ih]

theorem run_index (rep : ℕ → Tokens) (i : ℕ) (s : Stack) :
    run rep (Encoding.encodeIndex i) s = (i, []) :: s := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Encoding.encodeIndex, run_cons, ih, step, unary]

/-- The replacement function need only agree on the indices of the source scope. -/
theorem run_substTerm {n m : ℕ} (σ : Fin n → Term m) (rep : ℕ → Tokens)
    (hrep : ∀ i : Fin n, rep i.val = Encoding.encodeTerm (σ i))
    (t : Term n) (s : Stack) :
    run rep (Encoding.encodeTerm t) s =
      (0, Encoding.encodeTerm (PsArithmetic.substTerm σ t)) :: s := by
  induction t generalizing s with
  | zero => rfl
  | var i => simp [Encoding.encodeTerm, run_cons, run_index, step, unary, hrep, PsArithmetic.substTerm]
  | succ t ih => simp [Encoding.encodeTerm, run_cons, ih, step, unary, PsArithmetic.substTerm]
  | add t u iht ihu =>
      simp [Encoding.encodeTerm, run_cons, run_append, iht, ihu, step, addStack, PsArithmetic.substTerm]

def first (s : Stack) : Tokens := List.casesOn s [] (fun p _ => p.2)

theorem first_primrec : Primrec first := by
  have hs : Primrec₂ (fun (_ : Stack) (p : Frame × Stack) => p.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  exact Primrec.list_casesOn Primrec.id (Primrec.const []) hs

def transform (rep : ℕ → Tokens) (code : Tokens) : Tokens := first (run rep code [])

theorem transform_parameterized_primrec {α : Type} [Primcodable α]
    (rep : α → ℕ → Tokens) (hr : Primrec₂ rep) :
    Primrec₂ (fun a code => transform (rep a) code) :=
  first_primrec.comp ((run_parameterized_primrec rep hr).comp Primrec.fst
    (Primrec.snd.pair (Primrec.const [])))

theorem transform_substTerm {n m : ℕ} (σ : Fin n → Term m) (rep : ℕ → Tokens)
    (hrep : ∀ i : Fin n, rep i.val = Encoding.encodeTerm (σ i)) (t : Term n) :
    transform rep (Encoding.encodeTerm t) = Encoding.encodeTerm (PsArithmetic.substTerm σ t) := by
  rw [transform, run_substTerm σ rep hrep]
  rfl

/-- Transfer the generic computation to the exact original substitution output.
The hypotheses concern only the input term encoding and variable replacements. -/
theorem substTerm_encoded_primrec {α : Type} [Primcodable α] {n m : ℕ}
    (t : α → Term n) (σ : α → Fin n → Term m) (rep : α → ℕ → Tokens)
    (ht : Primrec (fun a => Encoding.encodeTerm (t a))) (hr : Primrec₂ rep)
    (hrep : ∀ a (i : Fin n), rep a i.val = Encoding.encodeTerm (σ a i)) :
    Primrec (fun a => Encoding.encodeTerm (PsArithmetic.substTerm (σ a) (t a))) :=
  ((transform_parameterized_primrec rep hr).comp Primrec.id ht).of_eq
    (fun a => transform_substTerm (σ a) (rep a) (hrep a) (t a))

theorem substTerm_vars {n m : ℕ} (f : Fin n → Fin m) (t : Term n) :
    PsArithmetic.substTerm (fun i => Term.var (f i)) t = t.rename f := by
  induction t <;> simp_all [PsArithmetic.substTerm, Term.rename]

theorem transform_rename {n m : ℕ} (f : Fin n → Fin m) (rep : ℕ → Tokens)
    (hrep : ∀ i : Fin n, rep i.val = .var :: Encoding.encodeIndex (f i).val) (t : Term n) :
    transform rep (Encoding.encodeTerm t) = Encoding.encodeTerm (t.rename f) := by
  rw [← substTerm_vars f t]
  exact transform_substTerm (fun i => Term.var (f i)) rep hrep t

def varTokens (i : ℕ) : Tokens := .var :: Encoding.encodeIndex i

theorem varTokens_primrec : Primrec varTokens :=
  Primrec.list_cons.comp (Primrec.const Encoding.Token.var) ComputabilityFoundation.encodeIndex_primrec

/-- Numeric index shifting; this applies to terms, which contain no binders. -/
def shift (d : ℕ) (code : Tokens) : Tokens := transform (fun i => varTokens (i + d)) code

theorem shift_primrec : Primrec₂ shift := by
  have hr : Primrec₂ (fun d i : ℕ => varTokens (i + d)) :=
    varTokens_primrec.comp (Primrec.nat_add.comp Primrec.snd Primrec.fst)
  exact transform_parameterized_primrec _ hr

def shiftIndex {n : ℕ} (d : ℕ) (i : Fin n) : Fin (n + d) :=
  ⟨i.val + d, by omega⟩

theorem shift_encode {n : ℕ} (d : ℕ) (t : Term n) :
    shift d (Encoding.encodeTerm t) = Encoding.encodeTerm (t.rename (shiftIndex d)) :=
  transform_rename (shiftIndex d) _ (fun _ => rfl) t

theorem shift_one_encode {n : ℕ} (t : Term n) :
    shift 1 (Encoding.encodeTerm t) = Encoding.encodeTerm (t.rename Fin.succ) :=
  transform_rename Fin.succ _ (fun _ => rfl) t

def replaceZero (replacement : Tokens) (i : ℕ) : Tokens :=
  if i = 0 then replacement else varTokens (i - 1)

theorem replaceZero_primrec : Primrec₂ replaceZero :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) Primrec.fst
    (varTokens_primrec.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))

/-- Drop the distinguished source variable after replacing it by a term. -/
def instantiateTerm (replacement code : Tokens) : Tokens := transform (replaceZero replacement) code

theorem instantiateTerm_primrec : Primrec₂ instantiateTerm :=
  transform_parameterized_primrec replaceZero replaceZero_primrec

theorem instantiateTerm_encode {n : ℕ} (t : Term n) (u : Term (n + 1)) :
    instantiateTerm (Encoding.encodeTerm t) (Encoding.encodeTerm u) =
      Encoding.encodeTerm (PsArithmetic.substTerm (Fin.cases t (fun i => Term.var i)) u) := by
  apply transform_substTerm
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [replaceZero]
  · simp [replaceZero, varTokens, Encoding.encodeTerm, Fin.val_succ]

def successorVariable (i : ℕ) : Tokens :=
  if i = 0 then .succ :: varTokens 0 else varTokens i

theorem successorVariable_primrec : Primrec successorVariable :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
    (Primrec.const (.succ :: varTokens 0)) varTokens_primrec

def successorTerm (code : Tokens) : Tokens := transform successorVariable code

theorem successorTerm_primrec : Primrec successorTerm := by
  have hr : Primrec₂ (fun (_ : ℕ) i => successorVariable i) :=
    successorVariable_primrec.comp Primrec.snd
  exact (transform_parameterized_primrec _ hr).comp (Primrec.const 0) Primrec.id

theorem successorTerm_encode {n : ℕ} (u : Term (n + 1)) :
    successorTerm (Encoding.encodeTerm u) = Encoding.encodeTerm
      (PsArithmetic.substTerm (Fin.cases (.succ (.var 0)) (fun i => Term.var i.succ)) u) := by
  apply transform_substTerm
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [successorVariable, varTokens, Encoding.encodeTerm, Fin.val_succ]

/-- The successor branch of liftSubst must rename every variable in the replacement. -/
theorem liftSubst_succ_encode {n m : ℕ} (σ : Fin n → Term m) (i : Fin n) :
    shift 1 (Encoding.encodeTerm (σ i)) = Encoding.encodeTerm (PsArithmetic.liftSubst σ i.succ) :=
  shift_one_encode (σ i)

theorem liftSubst_zero_encode {n m : ℕ} (σ : Fin n → Term m) :
    Encoding.encodeTerm (PsArithmetic.liftSubst σ 0) = varTokens 0 := rfl

/-- Extract the term only from a complete formula of the exact shape t = 0.
This preserves the certificate module's existing term-number convention. -/
def extractTerm (n : ℕ) (code : Tokens) : Option Tokens :=
  List.casesOn code none (fun tag rest =>
    if tag = .eq then
      (ComputabilityFoundation.parseTermFromInput n rest).bind (fun p =>
        if p.2 = [.zero] then some p.1 else none)
    else none)

theorem extractTerm_primrec : Primrec₂ extractTerm := by
  have hg : Primrec₂ (fun (_ : (ℕ × Tokens) × (Encoding.Token × Tokens))
      (p : Tokens × Tokens) =>
      if p.2 = [Encoding.Token.zero] then some p.1 else none) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [Encoding.Token.zero]))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const none)
  have hs : Primrec₂ (fun (p : ℕ × Tokens) (q : Encoding.Token × Tokens) =>
      if q.1 = .eq then
        (ComputabilityFoundation.parseTermFromInput p.1 q.2).bind
          (fun r => if r.2 = [Encoding.Token.zero] then some r.1 else none)
      else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const Encoding.Token.eq))
      (Primrec.option_bind
        (ComputabilityFoundation.parseTermFromInput_primrec.comp
          (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)) hg)
      (Primrec.const none)
  exact Primrec.list_casesOn Primrec.snd (Primrec.const none) hs

theorem extractTerm_encode {n : ℕ} (A : Original.Syntax n) :
    extractTerm n (Encoding.encodeFormula A) =
      match A with
      | .eq t .zero => some (Encoding.encodeTerm t)
      | _ => none := by
  cases A with
  | eq s t =>
      change (ComputabilityFoundation.parseTermFromInput n
        (Encoding.encodeTerm s ++ Encoding.encodeTerm t)).bind
          (fun p => if p.2 = [Encoding.Token.zero] then some p.1 else none) = _
      rw [ComputabilityFoundation.parseTermFromInput_encode]
      cases t <;> simp [Encoding.encodeTerm]
  | neg A | ex A | all A => simp [extractTerm, Encoding.encodeFormula]
  | conj A B | disj A B | imp A B | iff A B => simp [extractTerm, Encoding.encodeFormula]

def termTokensNumber (n k : ℕ) : Option Tokens :=
  (ComputabilityFoundation.syntaxDecodeTokenNumber n k).bind (extractTerm n)

theorem termTokensNumber_primrec : Primrec₂ termTokensNumber := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) code => extractTerm p.1 code) :=
    extractTerm_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind ComputabilityFoundation.syntaxDecodeTokenNumber_primrec hs

theorem termTokensNumber_eq (n k : ℕ) :
    termTokensNumber n k = (Numeric.termDecode n k).map Encoding.encodeTerm := by
  rw [termTokensNumber, Computation.tokens_decode_eq]
  cases hd : Numeric.formulaDecode n k with
  | none => simp [Numeric.termDecode, hd]
  | some A =>
      cases A with
      | eq s t => cases t <;> simp [Numeric.termDecode, hd, extractTerm_encode]
      | neg A | ex A | all A => simp [Numeric.termDecode, hd, extractTerm_encode]
      | conj A B | disj A B | imp A B | iff A B => simp [Numeric.termDecode, hd, extractTerm_encode]

theorem termTokensNumber_code {n : ℕ} (t : Term n) :
    termTokensNumber n (Numeric.termCode t) = some (Encoding.encodeTerm t) := by
  rw [termTokensNumber_eq, Numeric.termDecode_code]; rfl

theorem termTokensNumber_invalid (n k : ℕ) (h : Numeric.termDecode n k = none) :
    termTokensNumber n k = none := by rw [termTokensNumber_eq, h]; rfl

/-- Rewrap a term using t = 0, exactly as Numeric.termCode does. -/
def wrapTerm (code : Tokens) : ℕ :=
  ComputabilityFoundation.pack (.eq :: (code ++ [.zero]))

theorem wrapTerm_primrec : Primrec wrapTerm :=
  ComputabilityFoundation.pack_primrec.comp
    (Primrec.list_cons.comp (Primrec.const Encoding.Token.eq)
      (Primrec.list_append.comp Primrec.id (Primrec.const [Encoding.Token.zero])))

theorem wrapTerm_encode {n : ℕ} (t : Term n) :
    wrapTerm (Encoding.encodeTerm t) = Numeric.termCode t := rfl

/-- Input scope, shift amount, and term number are all ordinary data. -/
def shiftNumber (n : ℕ) (p : ℕ × ℕ) : Option ℕ :=
  (termTokensNumber n p.2).map (fun code => wrapTerm (shift p.1 code))

theorem shiftNumber_primrec : Primrec₂ shiftNumber := by
  have hs : Primrec₂ (fun (p : ℕ × (ℕ × ℕ)) code => wrapTerm (shift p.2.1 code)) :=
    wrapTerm_primrec.comp
      (shift_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  exact Primrec.option_map
    (termTokensNumber_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)) hs

theorem shiftNumber_eq (n d k : ℕ) :
    shiftNumber n (d, k) = (Numeric.termDecode n k).map
      (fun t => Numeric.termCode (t.rename (shiftIndex d))) := by
  rw [shiftNumber, termTokensNumber_eq]
  cases Numeric.termDecode n k with
  | none => rfl
  | some t => simp [shift_encode, wrapTerm_encode]

theorem shiftNumber_code {n : ℕ} (d : ℕ) (t : Term n) :
    shiftNumber n (d, Numeric.termCode t) =
      some (Numeric.termCode (t.rename (shiftIndex d))) := by
  simp [shiftNumber_eq, Numeric.termDecode_code]

theorem shiftNumber_one_code {n : ℕ} (t : Term n) :
    shiftNumber n (1, Numeric.termCode t) = some (Numeric.termCode (t.rename Fin.succ)) := by
  simp [shiftNumber, termTokensNumber_code, shift_one_encode, wrapTerm_encode]

theorem shiftNumber_invalid (n d k : ℕ) (h : Numeric.termDecode n k = none) :
    shiftNumber n (d, k) = none := by rw [shiftNumber_eq, h]; rfl

def instantiateNumber (n : ℕ) (p : ℕ × ℕ) : Option ℕ :=
  (Computation.pairResults (termTokensNumber n p.1, termTokensNumber (n + 1) p.2)).map
    (fun q => wrapTerm (instantiateTerm q.1 q.2))

theorem instantiateNumber_primrec : Primrec₂ instantiateNumber := by
  have hp : Primrec (fun p : ℕ × (ℕ × ℕ) =>
      Computation.pairResults (termTokensNumber p.1 p.2.1, termTokensNumber (p.1 + 1) p.2.2)) :=
    (Computation.pairResults_primrec _ _).comp
      ((termTokensNumber_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).pair
        (termTokensNumber_primrec.comp (Primrec.succ.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
  exact (Primrec.option_map₁ (wrapTerm_primrec.comp instantiateTerm_primrec)).comp hp

theorem instantiateNumber_eq (n a b : ℕ) :
    instantiateNumber n (a, b) = (Numeric.termDecode n a).bind (fun t =>
      (Numeric.termDecode (n + 1) b).map (fun u =>
        Numeric.termCode (PsArithmetic.substTerm (Fin.cases t (fun i => Term.var i)) u))) := by
  simp only [instantiateNumber, termTokensNumber_eq]
  cases Numeric.termDecode n a <;> cases Numeric.termDecode (n + 1) b <;>
    simp [Computation.pairResults, instantiateTerm_encode, wrapTerm_encode]

theorem instantiateNumber_code {n : ℕ} (t : Term n) (u : Term (n + 1)) :
    instantiateNumber n (Numeric.termCode t, Numeric.termCode u) = some
      (Numeric.termCode (PsArithmetic.substTerm (Fin.cases t (fun i => Term.var i)) u)) := by
  simp [instantiateNumber_eq, Numeric.termDecode_code]

theorem instantiateNumber_invalid_left (n a b : ℕ) (h : Numeric.termDecode n a = none) :
    instantiateNumber n (a, b) = none := by rw [instantiateNumber_eq, h]; rfl

theorem instantiateNumber_invalid_right (n a b : ℕ) (h : Numeric.termDecode (n + 1) b = none) :
    instantiateNumber n (a, b) = none := by
  rw [instantiateNumber_eq, h]
  cases Numeric.termDecode n a <;> rfl

def successorNumber (n k : ℕ) : Option ℕ :=
  (termTokensNumber (n + 1) k).map (fun code => wrapTerm (successorTerm code))

theorem successorNumber_primrec : Primrec₂ successorNumber :=
  (Primrec.option_map₁ (wrapTerm_primrec.comp successorTerm_primrec)).comp
    (termTokensNumber_primrec.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)

theorem successorNumber_eq (n k : ℕ) :
    successorNumber n k = (Numeric.termDecode (n + 1) k).map (fun u => Numeric.termCode
      (PsArithmetic.substTerm (Fin.cases (.succ (.var 0)) (fun i => Term.var i.succ)) u)) := by
  rw [successorNumber, termTokensNumber_eq]
  cases Numeric.termDecode (n + 1) k with
  | none => rfl
  | some u => simp [successorTerm_encode, wrapTerm_encode]

theorem successorNumber_code {n : ℕ} (u : Term (n + 1)) :
    successorNumber n (Numeric.termCode u) = some (Numeric.termCode
      (PsArithmetic.substTerm (Fin.cases (.succ (.var 0)) (fun i => Term.var i.succ)) u)) := by
  simp [successorNumber_eq, Numeric.termDecode_code]

theorem successorNumber_invalid (n k : ℕ) (h : Numeric.termDecode (n + 1) k = none) :
    successorNumber n k = none := by rw [successorNumber_eq, h]; rfl

theorem shiftNumber_computable : Computable₂ shiftNumber := shiftNumber_primrec.to_comp

theorem instantiateNumber_computable : Computable₂ instantiateNumber := instantiateNumber_primrec.to_comp

theorem successorNumber_computable : Computable₂ successorNumber := successorNumber_primrec.to_comp

/-- Prefix n universal quantifiers. The parameter order matches Nat.rec. -/
def closeTokens (code : Tokens) (n : ℕ) : Tokens :=
  Nat.rec (motive := fun _ => Tokens) code (fun _ rest => .all :: rest) n

theorem closeTokens_primrec : Primrec₂ closeTokens := by
  have hs : Primrec₂ (fun (_ : Tokens) (p : ℕ × Tokens) => Encoding.Token.all :: p.2) :=
    Primrec.list_cons.comp (Primrec.const Encoding.Token.all) (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec Primrec.id hs

theorem closeTokens_all (code : Tokens) (n : ℕ) :
    closeTokens (.all :: code) n = .all :: closeTokens code n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons Encoding.Token.all) ih

theorem closeTokens_encode : {n : ℕ} → (A : Original.Syntax n) →
    closeTokens (Encoding.encodeFormula A) n = Encoding.encodeFormula (PsArithmetic.close A)
  | 0, A => rfl
  | n + 1, A => by
      change Encoding.Token.all :: closeTokens (Encoding.encodeFormula A) n = _
      rw [← closeTokens_all]
      exact closeTokens_encode (Original.Syntax.all A)

theorem close_primrec (n : ℕ) : Primrec (@PsArithmetic.close n) := by
  apply ComputabilityFoundation.syntax_primrec_of_encoded
  exact (closeTokens_primrec.comp (ComputabilityFoundation.syntax_token_encode_primrec n)
    (Primrec.const n)).of_eq (fun A => closeTokens_encode A)

def closeNumber (n k : ℕ) : Option ℕ :=
  (ComputabilityFoundation.syntaxDecodeTokenNumber n k).map
    (fun code => ComputabilityFoundation.pack (closeTokens code n))

theorem closeNumber_primrec : Primrec₂ closeNumber := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (code : Tokens) =>
      ComputabilityFoundation.pack (closeTokens code p.1)) :=
    ComputabilityFoundation.pack_primrec.comp
      (closeTokens_primrec.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
  exact Primrec.option_map ComputabilityFoundation.syntaxDecodeTokenNumber_primrec hs

theorem closeNumber_eq (n k : ℕ) :
    closeNumber n k = (Numeric.formulaDecode n k).map
      (fun A => Numeric.formulaCode (PsArithmetic.close A)) := by
  rw [closeNumber, Computation.tokens_decode_eq]
  cases Numeric.formulaDecode n k with
  | none => rfl
  | some A => simp [closeTokens_encode, Numeric.formulaCode]

theorem closeNumber_code {n : ℕ} (A : Original.Syntax n) :
    closeNumber n (Numeric.formulaCode A) = some (Numeric.formulaCode (PsArithmetic.close A)) := by
  simp [closeNumber_eq, Numeric.formulaDecode_code]

theorem closeNumber_invalid (n k : ℕ) (h : Numeric.formulaDecode n k = none) :
    closeNumber n k = none := by rw [closeNumber_eq, h]; rfl

theorem closeNumber_computable : Computable₂ closeNumber := closeNumber_primrec.to_comp

/-- The closed, expanded target used when building arithmetic axiom formulas. -/
def closeExpandedNumber (n k : ℕ) : Option ℕ :=
  (closeNumber n k).bind (AxiomProcessing.expandNumber 0)

theorem closeExpandedNumber_primrec : Primrec₂ closeExpandedNumber := by
  have hs : Primrec₂ (fun (_ : ℕ × ℕ) k => AxiomProcessing.expandNumber 0 k) :=
    AxiomProcessing.expandNumber_primrec.comp (Primrec.const 0) Primrec.snd
  exact Primrec.option_bind closeNumber_primrec hs

theorem closeExpandedNumber_code {n : ℕ} (A : Original.Syntax n) :
    closeExpandedNumber n (Numeric.formulaCode A) =
      some (Numeric.formulaCode (PsCalculus.expand (PsArithmetic.close A))) := by
  rw [closeExpandedNumber, closeNumber_code]
  exact AxiomProcessing.expandNumber_code (PsArithmetic.close A)

theorem closeExpandedNumber_invalid (n k : ℕ) (h : Numeric.formulaDecode n k = none) :
    closeExpandedNumber n k = none := by
  rw [closeExpandedNumber, closeNumber_invalid n k h]; rfl

theorem closeExpandedNumber_computable : Computable₂ closeExpandedNumber :=
  closeExpandedNumber_primrec.to_comp

/-- Inserted syntax is returned intact, rather than substituted a second time. -/
theorem instantiateTerm_zero (replacement : Tokens) :
    instantiateTerm replacement (varTokens 0) = replacement := rfl

theorem instantiateTerm_parameter (replacement : Tokens) :
    instantiateTerm replacement (varTokens 1) = varTokens 0 := rfl

theorem shift_zero_variable : shift 1 (varTokens 0) = varTokens 1 := rfl

theorem successor_zero_variable : successorTerm (varTokens 0) = .succ :: varTokens 0 := rfl

theorem successor_parameter : successorTerm (varTokens 1) = varTokens 1 := rfl

theorem closeNumber_scope_zero (A : Original.Syntax 0) :
    closeNumber 0 (Numeric.formulaCode A) = some (Numeric.formulaCode A) :=
  closeNumber_code A

theorem extractTerm_reject_negation (n : ℕ) (code : Tokens) :
    extractTerm n (.neg :: code) = none := rfl

end TermOperations
end PsCertificates
end YuTong.Presburger
