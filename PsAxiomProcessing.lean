module

public import PsCheckerPrimitives

/-!
Primitive-recursive abbreviation expansion and P8 occurrence checking.
The stack pass is guarded by the previously verified scoped syntax decoder.
It computes the exact original functions, not semantic substitutes.
Full axiom construction and certificate traversal remain separate obligations.
Awaiting local Lean compilation and kernel axiom audit.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger
namespace PsCertificates
namespace AxiomProcessing

abbrev Tokens := List Encoding.Token
abbrev Frame := List ℕ × Tokens
abbrev Stack := List Frame

/-- Remove the newly bound index and lower the remaining free indices. -/
def lower (xs : List ℕ) : List ℕ :=
  xs.foldr (fun x tail => if x = 0 then tail else (x - 1) :: tail) []

theorem lower_primrec : Primrec lower := by
  have hs : Primrec₂ (fun (_ : List ℕ) (p : ℕ × List ℕ) =>
      if p.1 = 0 then p.2 else (p.1 - 1) :: p.2) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp
        (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
        (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldr Primrec.id (Primrec.const []) hs

theorem mem_lower (i : ℕ) (xs : List ℕ) : i ∈ lower xs ↔ i + 1 ∈ xs := by
  induction xs with
  | nil => simp [lower]
  | cons x xs ih =>
      change i ∈ (if x = 0 then lower xs else (x - 1) :: lower xs) ↔ _
      by_cases hx : x = 0
      · subst x; simp [ih]
      · have he : i = x - 1 ↔ i + 1 = x := by omega
        simp [hx, ih, he]

def termVars {n : ℕ} : Term n → List ℕ
  | .zero => []
  | .var i => [i.val]
  | .succ t => termVars t
  | .add s t => termVars s ++ termVars t

def formulaVars : {n : ℕ} → Original.Syntax n → List ℕ
  | _, .eq s t => termVars s ++ termVars t
  | _, .neg A => formulaVars A
  | _, .conj A B | _, .disj A B | _, .imp A B | _, .iff A B => formulaVars A ++ formulaVars B
  | _, .ex A | _, .all A => lower (formulaVars A)

theorem termVars_mem {n : ℕ} (i : Fin n) (t : Term n) :
    i.val ∈ termVars t ↔ PsArithmetic.termOccurs i t := by
  induction t <;> simp_all [termVars, PsArithmetic.termOccurs, Fin.ext_iff]

theorem formulaVars_mem {n : ℕ} (i : Fin n) (A : Original.Syntax n) :
    i.val ∈ formulaVars A ↔ PsArithmetic.freeOccurs i A := by
  induction A <;> simp_all [formulaVars, PsArithmetic.freeOccurs, termVars_mem, mem_lower]
  all_goals
    rename_i body ih
    exact ih i.succ

/-- Primitive token constructors for the expansion specified by PsCalculus. -/
def unaryTokens (tag : Encoding.Token) (a : Tokens) : Tokens := tag :: a

def binaryTokens (tag : Encoding.Token) (a b : Tokens) : Tokens := tag :: (a ++ b)

theorem unaryTokens_primrec (tag : Encoding.Token) : Primrec (unaryTokens tag) :=
  Primrec.list_cons.comp (Primrec.const tag) Primrec.id

theorem binaryTokens_primrec (tag : Encoding.Token) : Primrec₂ (binaryTokens tag) :=
  Primrec.list_cons.comp (Primrec.const tag) Primrec.list_append

def conjTokens (a b : Tokens) : Tokens := (unaryTokens .neg (binaryTokens .imp a (unaryTokens .neg b)))

theorem conjTokens_primrec : Primrec₂ conjTokens :=
  ((unaryTokens_primrec .neg).comp ((binaryTokens_primrec .imp).comp Primrec.fst ((unaryTokens_primrec .neg).comp Primrec.snd)))

def disjTokens (a b : Tokens) : Tokens := (binaryTokens .imp (unaryTokens .neg a) b)

theorem disjTokens_primrec : Primrec₂ disjTokens :=
  ((binaryTokens_primrec .imp).comp ((unaryTokens_primrec .neg).comp Primrec.fst) Primrec.snd)

def iffTokens (a b : Tokens) : Tokens := (unaryTokens .neg (binaryTokens .imp (binaryTokens .imp a b) (unaryTokens .neg (binaryTokens .imp b a))))

theorem iffTokens_primrec : Primrec₂ iffTokens :=
  ((unaryTokens_primrec .neg).comp ((binaryTokens_primrec .imp).comp ((binaryTokens_primrec .imp).comp Primrec.fst Primrec.snd) ((unaryTokens_primrec .neg).comp ((binaryTokens_primrec .imp).comp Primrec.snd Primrec.fst))))

def exTokens (a : Tokens) : Tokens := (unaryTokens .neg (unaryTokens .all (unaryTokens .neg a)))

theorem exTokens_primrec : Primrec exTokens :=
  ((unaryTokens_primrec .neg).comp ((unaryTokens_primrec .all).comp ((unaryTokens_primrec .neg).comp Primrec.id)))

/-- The variable payload is processed before its surrounding var token. -/
def indexFrame (p : Frame) : Frame :=
  (p.1.map Nat.succ, unaryTokens .indexStep p.2)

def unaryFrame (f : Tokens → Tokens) (p : Frame) : Frame := (p.1, f p.2)

def binaryFrame (f : Tokens → Tokens → Tokens) (p q : Frame) : Frame :=
  (p.1 ++ q.1, f p.2 q.2)

def binderFrame (f : Tokens → Tokens) (p : Frame) : Frame := (lower p.1, f p.2)

theorem indexFrame_primrec : Primrec indexFrame := by
  have hs : Primrec₂ (fun (_ : Frame) (i : ℕ) => Nat.succ i) :=
    Primrec.succ.comp Primrec.snd
  exact (Primrec.list_map Primrec.fst hs).pair
    ((unaryTokens_primrec .indexStep).comp Primrec.snd)

theorem unaryFrame_primrec (f : Tokens → Tokens) (hf : Primrec f) :
    Primrec (unaryFrame f) := Primrec.fst.pair (hf.comp Primrec.snd)

theorem binaryFrame_primrec (f : Tokens → Tokens → Tokens) (hf : Primrec₂ f) :
    Primrec₂ (binaryFrame f) :=
  (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (hf.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem binderFrame_primrec (f : Tokens → Tokens) (hf : Primrec f) :
    Primrec (binderFrame f) :=
  (lower_primrec.comp Primrec.fst).pair (hf.comp Primrec.snd)

/-- These total stack operations return an empty stack on underflow.
The numeric interfaces below validate syntax before invoking the pass. -/
def unaryStack (f : Frame → Frame) (stack : Stack) : Stack :=
  List.casesOn stack [] (fun p tail => f p :: tail)

def binaryStack (f : Frame → Frame → Frame) (stack : Stack) : Stack :=
  List.casesOn stack [] (fun p tail =>
    List.casesOn tail [] (fun q rest => f p q :: rest))

theorem unaryStack_primrec (f : Frame → Frame) (hf : Primrec f) :
    Primrec (unaryStack f) := by
  have hs : Primrec₂ (fun (_ : Stack) (p : Frame × Stack) => f p.1 :: p.2) :=
    Primrec.list_cons.comp (hf.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_casesOn Primrec.id (Primrec.const []) hs

theorem binaryStack_primrec (f : Frame → Frame → Frame) (hf : Primrec₂ f) :
    Primrec (binaryStack f) := by
  have hs : Primrec₂ (fun (p : Frame × Stack) (q : Frame × Stack) =>
      f p.1 q.1 :: q.2) :=
    Primrec.list_cons.comp
      (hf.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have htail : Primrec (fun p : Frame × Stack =>
      List.casesOn (motive := fun _ => Stack) p.2 [] (fun q rest => f p.1 q :: rest)) :=
    Primrec.list_casesOn Primrec.snd (Primrec.const []) hs
  have hout : Primrec₂ (fun (_ : Stack) (p : Frame × Stack) =>
      List.casesOn (motive := fun _ => Stack) p.2 [] (fun q rest => f p.1 q :: rest)) :=
    htail.comp Primrec.snd
  exact Primrec.list_casesOn Primrec.id (Primrec.const []) hout

def step (tag : Encoding.Token) (stack : Stack) : Stack :=
  if tag = .zero then ([], [.zero]) :: stack
  else if tag = .indexEnd then ([0], [.indexEnd]) :: stack
  else if tag = .indexStep then unaryStack indexFrame stack
  else if tag = .var then unaryStack (unaryFrame (unaryTokens .var)) stack
  else if tag = .succ then unaryStack (unaryFrame (unaryTokens .succ)) stack
  else if tag = .neg then unaryStack (unaryFrame (unaryTokens .neg)) stack
  else if tag = .add then binaryStack (binaryFrame (binaryTokens .add)) stack
  else if tag = .eq then binaryStack (binaryFrame (binaryTokens .eq)) stack
  else if tag = .imp then binaryStack (binaryFrame (binaryTokens .imp)) stack
  else if tag = .conj then binaryStack (binaryFrame conjTokens) stack
  else if tag = .disj then binaryStack (binaryFrame disjTokens) stack
  else if tag = .iff then binaryStack (binaryFrame iffTokens) stack
  else if tag = .ex then unaryStack (binderFrame exTokens) stack
  else if tag = .all then unaryStack (binderFrame (unaryTokens .all)) stack
  else []

theorem step_primrec : Primrec₂ step := by
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.zero))
    (Primrec.list_cons.comp (Primrec.const ([], [Encoding.Token.zero])) Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.indexEnd))
    (Primrec.list_cons.comp (Primrec.const ([0], [Encoding.Token.indexEnd])) Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.indexStep))
    ((unaryStack_primrec indexFrame indexFrame_primrec).comp Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.var))
    ((unaryStack_primrec _ (unaryFrame_primrec _ (unaryTokens_primrec .var))).comp Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.succ))
    ((unaryStack_primrec _ (unaryFrame_primrec _ (unaryTokens_primrec .succ))).comp Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.neg))
    ((unaryStack_primrec _ (unaryFrame_primrec _ (unaryTokens_primrec .neg))).comp Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.add))
    ((binaryStack_primrec _ (binaryFrame_primrec _ (binaryTokens_primrec .add))).comp Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.eq))
    ((binaryStack_primrec _ (binaryFrame_primrec _ (binaryTokens_primrec .eq))).comp Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.imp))
    ((binaryStack_primrec _ (binaryFrame_primrec _ (binaryTokens_primrec .imp))).comp Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.conj))
    ((binaryStack_primrec _ (binaryFrame_primrec _ conjTokens_primrec)).comp Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.disj))
    ((binaryStack_primrec _ (binaryFrame_primrec _ disjTokens_primrec)).comp Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.iff))
    ((binaryStack_primrec _ (binaryFrame_primrec _ iffTokens_primrec)).comp Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.ex))
    ((unaryStack_primrec _ (binderFrame_primrec _ exTokens_primrec)).comp Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Encoding.Token.all))
    ((unaryStack_primrec _ (binderFrame_primrec _ (unaryTokens_primrec .all))).comp Primrec.snd)
    (Primrec.const []))))))))))))))

/-- Prefix syntax is evaluated from right to left, once per input token. -/
def run (code : Tokens) (stack : Stack) : Stack := code.foldr step stack

theorem run_primrec : Primrec₂ run := by
  have hs : Primrec₂ (fun (_ : Tokens × Stack) (p : Encoding.Token × Stack) =>
      step p.1 p.2) :=
    step_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst Primrec.snd hs

theorem run_nil (stack : Stack) : run [] stack = stack := rfl

theorem run_cons (tag : Encoding.Token) (code : Tokens) (stack : Stack) :
    run (tag :: code) stack = step tag (run code stack) := rfl

theorem run_append (a b : Tokens) (stack : Stack) :
    run (a ++ b) stack = run a (run b stack) := by
  induction a with
  | nil => rfl
  | cons tag a ih => simp only [List.cons_append, run_cons, ih]

theorem run_index (i : ℕ) (stack : Stack) :
    run (Encoding.encodeIndex i) stack = ([i], Encoding.encodeIndex i) :: stack := by
  induction i with
  | zero => rfl
  | succ i ih =>
      simp [Encoding.encodeIndex, run_cons, ih, step, unaryStack, indexFrame, unaryTokens]

theorem run_term {n : ℕ} (t : Term n) (stack : Stack) :
    run (Encoding.encodeTerm t) stack = (termVars t, Encoding.encodeTerm t) :: stack := by
  induction t generalizing stack <;>
    simp_all [Encoding.encodeTerm, run_cons, run_append, run_index, termVars,
      step, unaryStack, binaryStack, unaryFrame, binaryFrame, unaryTokens, binaryTokens, run_nil]

theorem run_formula {n : ℕ} (A : Original.Syntax n) (stack : Stack) :
    run (Encoding.encodeFormula A) stack =
      (formulaVars A, Encoding.encodeFormula (PsCalculus.expand A)) :: stack := by
  induction A generalizing stack <;>
    simp_all [Encoding.encodeFormula, run_cons, run_append, run_term, formulaVars,
      PsCalculus.expand, step, unaryStack, binaryStack, unaryFrame, binaryFrame,
      binderFrame, unaryTokens, binaryTokens, conjTokens, disjTokens, iffTokens, exTokens,
      List.append_assoc]

/-- Extract the first frame; the exact-encoding theorem gives a singleton. -/
def firstFrame (stack : Stack) : Frame := List.casesOn stack ([], []) (fun p _ => p)

theorem firstFrame_primrec : Primrec firstFrame := by
  have hs : Primrec₂ (fun (_ : Stack) (p : Frame × Stack) => p.1) :=
    Primrec.fst.comp Primrec.snd
  exact Primrec.list_casesOn Primrec.id (Primrec.const ([], [])) hs

def analyze (code : Tokens) : Frame := firstFrame (run code [])

theorem analyze_primrec : Primrec analyze :=
  firstFrame_primrec.comp (run_primrec.comp Primrec.id (Primrec.const []))

theorem analyze_formula {n : ℕ} (A : Original.Syntax n) :
    analyze (Encoding.encodeFormula A) =
      (formulaVars A, Encoding.encodeFormula (PsCalculus.expand A)) := by
  rw [analyze, run_formula]
  rfl

theorem formulaVars_primrec (n : ℕ) : Primrec (@formulaVars n) := by
  exact (Primrec.fst.comp (analyze_primrec.comp (ComputabilityFoundation.syntax_token_encode_primrec n))).of_eq
    (fun A => congrArg Prod.fst (analyze_formula A))

theorem expand_primrec (n : ℕ) : Primrec (@PsCalculus.expand n) := by
  apply ComputabilityFoundation.syntax_primrec_of_encoded
  exact (Primrec.snd.comp (analyze_primrec.comp (ComputabilityFoundation.syntax_token_encode_primrec n))).of_eq
    (fun A => congrArg Prod.snd (analyze_formula A))

/-- Boolean membership is a primitive-recursive fold, including an arbitrary index. -/
def containsIndex (i : ℕ) (xs : List ℕ) : Bool :=
  xs.foldr (fun x answer => if i = x then true else answer) false

theorem containsIndex_primrec : Primrec₂ containsIndex := by
  have hs : Primrec₂ (fun (p : ℕ × List ℕ) (q : ℕ × Bool) =>
      if p.1 = q.1 then true else q.2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.const true) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const false) hs

theorem containsIndex_correct (i : ℕ) (xs : List ℕ) :
    containsIndex i xs = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [containsIndex]
  | cons x xs ih =>
      change (if i = x then true else containsIndex i xs) = true ↔ _
      by_cases h : i = x <;> simp [h, ih]

theorem containsIndex_freeOccurs {n : ℕ} (i : Fin n) (A : Original.Syntax n) :
    containsIndex i.val (formulaVars A) = freeOccursB i A := by
  apply Computation.bool_eq_of_true_iff
  rw [containsIndex_correct, formulaVars_mem, freeOccursB_correct]

theorem freeOccursB_primrec (n : ℕ) : Primrec₂ (@freeOccursB n) := by
  have hi : Primrec (fun i : Fin n => i.val) := Primrec.fin_val
  exact (containsIndex_primrec.comp (hi.comp Primrec.fst)
    ((formulaVars_primrec n).comp Primrec.snd)).of_eq
      (fun p => containsIndex_freeOccurs p.1 p.2)

/-- The validated uniform numeric interface retains the parameter count. -/
def analyzeNumber (n k : ℕ) : Option Frame :=
  (ComputabilityFoundation.syntaxDecodeTokenNumber n k).map analyze

theorem analyzeNumber_primrec : Primrec₂ analyzeNumber :=
  (Primrec.option_map₁ analyze_primrec).comp ComputabilityFoundation.syntaxDecodeTokenNumber_primrec

theorem analyzeNumber_eq (n k : ℕ) :
    analyzeNumber n k = (Numeric.formulaDecode n k).map
      (fun A => (formulaVars A, Encoding.encodeFormula (PsCalculus.expand A))) := by
  rw [analyzeNumber, Computation.tokens_decode_eq]
  cases Numeric.formulaDecode n k <;> simp [analyze_formula]

def expandNumber (n k : ℕ) : Option ℕ :=
  (analyzeNumber n k).map (fun p => ComputabilityFoundation.pack p.2)

theorem expandNumber_primrec : Primrec₂ expandNumber :=
  (Primrec.option_map₁ (ComputabilityFoundation.pack_primrec.comp Primrec.snd)).comp analyzeNumber_primrec

theorem expandNumber_eq (n k : ℕ) :
    expandNumber n k = (Numeric.formulaDecode n k).map
      (fun A => Numeric.formulaCode (PsCalculus.expand A)) := by
  rw [expandNumber, analyzeNumber_eq]
  cases Numeric.formulaDecode n k <;> rfl

theorem expandNumber_code {n : ℕ} (A : Original.Syntax n) :
    expandNumber n (Numeric.formulaCode A) = some (Numeric.formulaCode (PsCalculus.expand A)) := by
  rw [expandNumber_eq, Numeric.formulaDecode_code]
  rfl

/-- Arguments are scope and (free index, numeric formula). -/
def occurrenceNumber (n : ℕ) (p : ℕ × ℕ) : Option Bool :=
  (analyzeNumber n p.2).map (fun f => containsIndex p.1 f.1)

theorem occurrenceNumber_primrec : Primrec₂ occurrenceNumber :=
  Primrec.option_map
    (analyzeNumber_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
    (containsIndex_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd))

theorem occurrenceNumber_code {n : ℕ} (i : Fin n) (A : Original.Syntax n) :
    occurrenceNumber n (i.val, Numeric.formulaCode A) = some (freeOccursB i A) := by
  simp [occurrenceNumber, analyzeNumber_eq, Numeric.formulaDecode_code, containsIndex_freeOccurs]

/-- P8 uses free occurrence of index zero, with all parameters retained. -/
def p8GuardNumber (n k : ℕ) : Option Bool := occurrenceNumber (n + 1) (0, k)

theorem p8GuardNumber_primrec : Primrec₂ p8GuardNumber :=
  occurrenceNumber_primrec.comp (Primrec.succ.comp Primrec.fst)
    ((Primrec.const 0).pair Primrec.snd)

theorem p8GuardNumber_code {n : ℕ} (A : Original.Syntax (n + 1)) :
    p8GuardNumber n (Numeric.formulaCode A) = some (arithmeticValid (.p8 n A)) := by
  exact occurrenceNumber_code (0 : Fin (n + 1)) A

theorem p8GuardNumber_correct {n : ℕ} (A : Original.Syntax (n + 1)) :
    p8GuardNumber n (Numeric.formulaCode A) = some true ↔ PsArithmetic.freeOccurs 0 A := by
  rw [p8GuardNumber_code]
  simp only [Option.some.injEq, arithmeticValid, freeOccursB_correct]

theorem p8GuardNumber_invalid (n k : ℕ) (h : Numeric.formulaDecode (n + 1) k = none) :
    p8GuardNumber n k = none := by
  simp [p8GuardNumber, occurrenceNumber, analyzeNumber_eq, h]

/-- Gate an already constructed axiom code using exactly P8's side condition.
Computability of constructing that axiom code is not assumed or claimed. -/
def gateP8 (n : ℕ) (p : ℕ × ℕ) : Option ℕ :=
  (p8GuardNumber n p.1).bind (fun b => if b then some p.2 else none)

theorem gateP8_primrec : Primrec₂ gateP8 := by
  have hg : Primrec₂ (fun (p : ℕ × (ℕ × ℕ)) (b : Bool) =>
      if b then some p.2.2 else none) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.const none)
  exact Primrec.option_bind
    (p8GuardNumber_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) hg

theorem gateP8_code {n : ℕ} (A : Original.Syntax (n + 1)) (value : ℕ) :
    gateP8 n (Numeric.formulaCode A, value) =
      if arithmeticValid (.p8 n A) then some value else none := by
  rw [gateP8, p8GuardNumber_code]
  rfl

theorem gateP8_check {n scope : ℕ} (A : Original.Syntax (n + 1)) :
    gateP8 n (Numeric.formulaCode A,
      Numeric.formulaCode (PsCalculus.expand
        (PsCalculus.embedClosed (n := scope) (arithmeticFormula (.p8 n A))))) =
      (check (Certificate.arithmetic (n := scope) (.p8 n A))).map Numeric.formulaCode := by
  rw [gateP8_code]
  simp only [check]
  cases arithmeticValid (.p8 n A) <;> rfl

theorem expandNumber_invalid (n k : ℕ) (h : Numeric.formulaDecode n k = none) :
    expandNumber n k = none := by rw [expandNumber_eq, h]; rfl

/-- The remaining unclassified component here is computing the certificate result. -/
def compareExpanded (n : ℕ) (p : ℕ × Option ℕ) : Bool :=
  match expandNumber n p.1 with
  | none => false
  | some target => Computation.matchNumber p.2 target

theorem compareExpanded_primrec : Primrec₂ compareExpanded := by
  have hs : Primrec₂ (fun (p : ℕ × (ℕ × Option ℕ)) (target : ℕ) =>
      Computation.matchNumber p.2.2 target) :=
    Computation.matchNumber_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have h : Primrec (fun p : ℕ × (ℕ × Option ℕ) =>
      Option.casesOn (motive := fun _ => Bool) (expandNumber p.1 p.2.1)
        false (fun target => Computation.matchNumber p.2.2 target)) :=
    Primrec.option_casesOn
      (expandNumber_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.const false) hs
  exact h.of_eq (fun p => by
    cases he : expandNumber p.1 p.2.1 <;> simp [compareExpanded, he])

theorem compareExpanded_code {n : ℕ} (A : Original.Syntax n) (r : Option (Original.Syntax n)) :
    compareExpanded n (Numeric.formulaCode A, r.map Numeric.formulaCode) =
      resultMatches r (PsCalculus.expand A) := by
  simp only [compareExpanded, expandNumber_code]
  exact Computation.matchNumber_on_codes r (PsCalculus.expand A)

theorem verifyCode_eq_compareExpanded (n f k : ℕ) :
    Numeric.verifyCode n f k =
      compareExpanded n (f, (Numeric.checkCode n k).map Numeric.formulaCode) := by
  unfold Numeric.verifyCode compareExpanded
  rw [expandNumber_eq]
  cases Numeric.formulaDecode n f with
  | none => rfl
  | some A => exact (Computation.matchNumber_on_codes _ (PsCalculus.expand A)).symm

theorem expandNumber_computable : Computable₂ expandNumber := expandNumber_primrec.to_comp

theorem p8GuardNumber_computable : Computable₂ p8GuardNumber := p8GuardNumber_primrec.to_comp

theorem expand_computable (n : ℕ) : Computable (@PsCalculus.expand n) := (expand_primrec n).to_comp

theorem p8_bound_only_rejected (n : ℕ) :
    p8GuardNumber n (Numeric.formulaCode (n := n + 1) (.all (.eq (.var 0) .zero))) = some false := by
  rw [p8GuardNumber_code]
  rfl

theorem p8_free_under_binder_accepted (n : ℕ) :
    p8GuardNumber n (Numeric.formulaCode (n := n + 1) (.all (.eq (.var (Fin.succ (0 : Fin (n + 1)))) .zero))) = some true := by
  rw [p8GuardNumber_code]
  rfl

theorem p8_vacuous_rejected (n : ℕ) :
    p8GuardNumber n (Numeric.formulaCode (n := n + 1) (.eq .zero .zero)) = some false := by
  rw [p8GuardNumber_code]
  rfl

end AxiomProcessing
end PsCertificates
end YuTong.Presburger
