module

public import PsTermOperations

/-!
Capture-avoiding formula substitution by a primitive-recursive token machine.
Pending syntax nodes carry finite substitution environments. A binder extends
its environment with variable zero and shifts every existing replacement.
The correctness statement is syntactic agreement with PsArithmetic.subst.
No full-checker computability or arithmetic completeness is assumed.

-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

namespace YuTong.Presburger
namespace PsCertificates
namespace FormulaOperations

abbrev Tokens := List Encoding.Token
abbrev SubEnv := List Tokens
abbrev Tasks := List SubEnv
abbrev State := Tasks × (Option (SubEnv × ℕ) × Tokens)

def envHead (e : SubEnv) : Tokens := List.casesOn e [] (fun t _ => t)
def envTail (e : SubEnv) : SubEnv := List.casesOn e [] (fun _ ts => ts)

theorem envHead_primrec : Primrec envHead := by
  have hs : Primrec₂ (fun (_ : SubEnv) (p : Tokens × SubEnv) => p.1) :=
    Primrec.fst.comp Primrec.snd
  exact Primrec.list_casesOn Primrec.id (Primrec.const []) hs

theorem envTail_primrec : Primrec envTail := by
  have hs : Primrec₂ (fun (_ : SubEnv) (p : Tokens × SubEnv) => p.2) :=
    Primrec.snd.comp Primrec.snd
  exact Primrec.list_casesOn Primrec.id (Primrec.const []) hs

def dropEnv (e : SubEnv) (i : ℕ) : SubEnv :=
  Nat.rec (motive := fun _ => SubEnv) e (fun _ r => envTail r) i

theorem dropEnv_primrec : Primrec₂ dropEnv := by
  have hs : Primrec₂ (fun (_ : SubEnv) (p : ℕ × SubEnv) => envTail p.2) :=
    envTail_primrec.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec Primrec.id hs

theorem dropEnv_nil (i : ℕ) : dropEnv [] i = [] := by
  induction i with
  | zero => rfl
  | succ i ih => change envTail (dropEnv [] i) = []; rw [ih]; rfl

theorem dropEnv_cons_succ (t : Tokens) (e : SubEnv) (i : ℕ) :
    dropEnv (t :: e) (i + 1) = dropEnv e i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg envTail ih

def fetch (e : SubEnv) (i : ℕ) : Tokens := envHead (dropEnv e i)

theorem fetch_primrec : Primrec₂ fetch := envHead_primrec.comp dropEnv_primrec

theorem fetch_nil (i : ℕ) : fetch [] i = [] := by rw [fetch, dropEnv_nil]; rfl
theorem fetch_zero (t : Tokens) (e : SubEnv) : fetch (t :: e) 0 = t := rfl
theorem fetch_succ (t : Tokens) (e : SubEnv) (i : ℕ) :
    fetch (t :: e) (i + 1) = fetch e i := by
  unfold fetch; rw [dropEnv_cons_succ]

theorem fetch_map (f : Tokens → Tokens) (hf : f [] = []) (e : SubEnv) (i : ℕ) :
    fetch (e.map f) i = f (fetch e i) := by
  induction i generalizing e with
  | zero => cases e <;> simp [List.map, fetch_zero, fetch_nil, hf]
  | succ i ih => cases e <;> simp [List.map, fetch_succ, fetch_nil, hf, ih]

def liftEnv (e : SubEnv) : SubEnv :=
  TermOperations.varTokens 0 :: e.map (TermOperations.shift 1)

theorem liftEnv_primrec : Primrec liftEnv := by
  have hs : Primrec₂ (fun (_ : SubEnv) t => TermOperations.shift 1 t) :=
    TermOperations.shift_primrec.comp (Primrec.const 1) Primrec.snd
  exact Primrec.list_cons.comp (Primrec.const (TermOperations.varTokens 0))
    (Primrec.list_map Primrec.id hs)

theorem fetch_lift_zero (e : SubEnv) :
    fetch (liftEnv e) 0 = TermOperations.varTokens 0 := rfl

theorem fetch_lift_succ (e : SubEnv) (i : ℕ) :
    fetch (liftEnv e) (i + 1) = TermOperations.shift 1 (fetch e i) := by
  rw [liftEnv, fetch_succ]
  exact fetch_map (TermOperations.shift 1) rfl e i

/-- Only entries in the source scope constrain an environment. -/
def Represents {n m : ℕ} (e : SubEnv) (σ : Fin n → Term m) : Prop :=
  ∀ i : Fin n, fetch e i.val = Encoding.encodeTerm (σ i)

theorem represents_lift {n m : ℕ} (e : SubEnv) (σ : Fin n → Term m)
    (h : Represents e σ) : Represents (liftEnv e) (PsArithmetic.liftSubst σ) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rw [Fin.val_succ, fetch_lift_succ, h j]
    exact TermOperations.liftSubst_succ_encode σ j

/-- Emit a normal token and install the tasks for its children. -/
def emit (tag : Encoding.Token) (tasks : Tasks) (out : Tokens) : State :=
  (tasks, none, out ++ [tag])

/-- Process a syntax constructor after popping its environment task. -/
def node (tag : Encoding.Token) (e : SubEnv) (rest : Tasks) (out : Tokens) : State :=
  if tag = .var then (rest, some (e, 0), out)
  else if tag = .zero then emit tag rest out
  else if tag = .succ then emit tag (e :: rest) out
  else if tag = .neg then emit tag (e :: rest) out
  else if tag = .add then emit tag (e :: e :: rest) out
  else if tag = .eq then emit tag (e :: e :: rest) out
  else if tag = .conj then emit tag (e :: e :: rest) out
  else if tag = .disj then emit tag (e :: e :: rest) out
  else if tag = .imp then emit tag (e :: e :: rest) out
  else if tag = .iff then emit tag (e :: e :: rest) out
  else if tag = .ex then emit tag (liftEnv e :: rest) out
  else if tag = .all then emit tag (liftEnv e :: rest) out
  else ([], none, [])

def indexNode (tag : Encoding.Token) (p : SubEnv × ℕ) (tasks : Tasks) (out : Tokens) : State :=
  if tag = .indexStep then (tasks, some (p.1, p.2 + 1), out)
  else if tag = .indexEnd then (tasks, none, out ++ fetch p.1 p.2)
  else ([], none, [])

def step (tag : Encoding.Token) (s : State) : State :=
  Option.casesOn s.2.1
    (List.casesOn s.1 ([], none, []) (fun e rest => node tag e rest s.2.2))
    (fun p => indexNode tag p s.1 s.2.2)

/-- Right-fold helper; run reverses the input to obtain prefix-order execution. -/
def backward (code : Tokens) (s : State) : State := code.foldr step s
def reverseTokens (code : Tokens) : Tokens := code.foldr (fun t r => r ++ [t]) []
def run (code : Tokens) (s : State) : State := backward (reverseTokens code) s

theorem backward_nil (s : State) : backward [] s = s := rfl
theorem backward_cons (tag : Encoding.Token) (code : Tokens) (s : State) :
    backward (tag :: code) s = step tag (backward code s) := rfl
theorem backward_append (a b : Tokens) (s : State) :
    backward (a ++ b) s = backward a (backward b s) := by
  induction a with
  | nil => rfl
  | cons t a ih => simp only [List.cons_append, backward_cons, ih]

theorem reverseTokens_nil : reverseTokens [] = [] := rfl
theorem reverseTokens_cons (t : Encoding.Token) (a : Tokens) :
    reverseTokens (t :: a) = reverseTokens a ++ [t] := rfl
theorem reverseTokens_append (a b : Tokens) :
    reverseTokens (a ++ b) = reverseTokens b ++ reverseTokens a := by
  induction a with
  | nil => simp [reverseTokens]
  | cons t a ih => simp only [List.cons_append, reverseTokens_cons, ih, List.append_assoc]

theorem run_nil (s : State) : run [] s = s := rfl
theorem run_cons (tag : Encoding.Token) (code : Tokens) (s : State) :
    run (tag :: code) s = run code (step tag s) := by
  simp only [run, reverseTokens_cons, backward_append, backward_cons, backward_nil]
theorem run_append (a b : Tokens) (s : State) :
    run (a ++ b) s = run b (run a s) := by
  simp only [run, reverseTokens_append, backward_append]

theorem run_index (i j : ℕ) (e : SubEnv) (tasks : Tasks) (out : Tokens) :
    run (Encoding.encodeIndex i) (tasks, some (e, j), out) =
      (tasks, none, out ++ fetch e (j + i)) := by
  induction i generalizing j with
  | zero => simp [Encoding.encodeIndex, run_cons, run_nil, step, indexNode]
  | succ i ih =>
      simp [Encoding.encodeIndex, run_cons, step, indexNode, ih, Nat.add_comm, Nat.add_left_comm]

theorem run_term {n m : ℕ} (σ : Fin n → Term m) (e : SubEnv)
    (he : Represents e σ) (t : Term n) (tasks : Tasks) (out : Tokens) :
    run (Encoding.encodeTerm t) (e :: tasks, none, out) =
      (tasks, none, out ++ Encoding.encodeTerm (PsArithmetic.substTerm σ t)) := by
  induction t generalizing tasks out with
  | zero => simp [Encoding.encodeTerm, run_cons, run_nil, step, node, emit, PsArithmetic.substTerm]
  | var i =>
      simp [Encoding.encodeTerm, run_cons, step, node, run_index, he i, PsArithmetic.substTerm]
  | succ t ih =>
      simp [Encoding.encodeTerm, run_cons, step, node, emit, ih, PsArithmetic.substTerm, List.append_assoc]
  | add t u iht ihu =>
      simp [Encoding.encodeTerm, run_cons, run_append, step, node, emit, iht, ihu,
        PsArithmetic.substTerm, List.append_assoc]

/-- Both binders use exactly the original liftSubst operation. -/
theorem run_formula {n : ℕ} (A : Original.Syntax n) :
    ∀ {m : ℕ} (σ : Fin n → Term m) (e : SubEnv), Represents e σ →
      ∀ (tasks : Tasks) (out : Tokens),
        run (Encoding.encodeFormula A) (e :: tasks, none, out) =
          (tasks, none, out ++ Encoding.encodeFormula (PsArithmetic.subst σ A)) := by
  induction A with
  | eq s t =>
      intro m σ e he tasks out
      simp [Encoding.encodeFormula, run_cons, run_append, step, node, emit,
        run_term σ e he, PsArithmetic.subst, List.append_assoc]
  | neg A ih =>
      intro m σ e he tasks out
      simp [Encoding.encodeFormula, run_cons, step, node, emit, ih σ e he,
        PsArithmetic.subst, List.append_assoc]
  | conj A B ihA ihB | disj A B ihA ihB | imp A B ihA ihB | iff A B ihA ihB =>
      intro m σ e he tasks out
      simp [Encoding.encodeFormula, run_cons, run_append, step, node, emit,
        ihA σ e he, ihB σ e he, PsArithmetic.subst, List.append_assoc]
  | ex A ih | all A ih =>
      intro m σ e he tasks out
      simp [Encoding.encodeFormula, run_cons, step, node, emit,
        ih (PsArithmetic.liftSubst σ) (liftEnv e) (represents_lift e σ he),
        PsArithmetic.subst, List.append_assoc]

def transform (e : SubEnv) (code : Tokens) : Tokens := (run code ([e], none, [])).2.2

theorem transform_subst {n m : ℕ} (σ : Fin n → Term m) (e : SubEnv)
    (he : Represents e σ) (A : Original.Syntax n) :
    transform e (Encoding.encodeFormula A) = Encoding.encodeFormula (PsArithmetic.subst σ A) := by
  rw [transform, run_formula A σ e he]
  rfl

theorem node_primrec : Primrec (fun p : (Encoding.Token × SubEnv) × (Tasks × Tokens) =>
    node p.1.1 p.1.2 p.2.1 p.2.2) := by
  exact (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const Encoding.Token.var))
    ((Primrec.fst.comp (Primrec.snd)).pair ((Primrec.option_some.comp ((Primrec.snd.comp (Primrec.fst)).pair (Primrec.const 0))).pair (Primrec.snd.comp (Primrec.snd))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const Encoding.Token.zero))
    ((Primrec.fst.comp (Primrec.snd)).pair ((Primrec.const (none : Option (SubEnv × ℕ))).pair (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd)) (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const ([] : Tokens))))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const Encoding.Token.succ))
    ((Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst)) (Primrec.fst.comp (Primrec.snd))).pair ((Primrec.const (none : Option (SubEnv × ℕ))).pair (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd)) (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const ([] : Tokens))))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const Encoding.Token.neg))
    ((Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst)) (Primrec.fst.comp (Primrec.snd))).pair ((Primrec.const (none : Option (SubEnv × ℕ))).pair (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd)) (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const ([] : Tokens))))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const Encoding.Token.add))
    ((Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst)) (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst)) (Primrec.fst.comp (Primrec.snd)))).pair ((Primrec.const (none : Option (SubEnv × ℕ))).pair (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd)) (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const ([] : Tokens))))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const Encoding.Token.eq))
    ((Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst)) (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst)) (Primrec.fst.comp (Primrec.snd)))).pair ((Primrec.const (none : Option (SubEnv × ℕ))).pair (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd)) (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const ([] : Tokens))))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const Encoding.Token.conj))
    ((Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst)) (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst)) (Primrec.fst.comp (Primrec.snd)))).pair ((Primrec.const (none : Option (SubEnv × ℕ))).pair (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd)) (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const ([] : Tokens))))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const Encoding.Token.disj))
    ((Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst)) (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst)) (Primrec.fst.comp (Primrec.snd)))).pair ((Primrec.const (none : Option (SubEnv × ℕ))).pair (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd)) (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const ([] : Tokens))))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const Encoding.Token.imp))
    ((Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst)) (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst)) (Primrec.fst.comp (Primrec.snd)))).pair ((Primrec.const (none : Option (SubEnv × ℕ))).pair (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd)) (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const ([] : Tokens))))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const Encoding.Token.iff))
    ((Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst)) (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst)) (Primrec.fst.comp (Primrec.snd)))).pair ((Primrec.const (none : Option (SubEnv × ℕ))).pair (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd)) (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const ([] : Tokens))))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const Encoding.Token.ex))
    ((Primrec.list_cons.comp (liftEnv_primrec.comp (Primrec.snd.comp (Primrec.fst))) (Primrec.fst.comp (Primrec.snd))).pair ((Primrec.const (none : Option (SubEnv × ℕ))).pair (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd)) (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const ([] : Tokens))))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const Encoding.Token.all))
    ((Primrec.list_cons.comp (liftEnv_primrec.comp (Primrec.snd.comp (Primrec.fst))) (Primrec.fst.comp (Primrec.snd))).pair ((Primrec.const (none : Option (SubEnv × ℕ))).pair (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd)) (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const ([] : Tokens))))))
    (Primrec.const (([], none, []) : State))))))))))))))

theorem indexNode_primrec : Primrec (fun p : (Encoding.Token × (SubEnv × ℕ)) × (Tasks × Tokens) =>
    indexNode p.1.1 p.1.2 p.2.1 p.2.2) := by
  exact (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const Encoding.Token.indexStep))
    ((Primrec.fst.comp (Primrec.snd)).pair ((Primrec.option_some.comp ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst))).pair (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst)))))).pair (Primrec.snd.comp (Primrec.snd))))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst)) (Primrec.const Encoding.Token.indexEnd))
    ((Primrec.fst.comp (Primrec.snd)).pair ((Primrec.const (none : Option (SubEnv × ℕ))).pair (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd)) (fetch_primrec.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst))) (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst)))))))
    (Primrec.const (([], none, []) : State))))

theorem step_primrec : Primrec₂ step := by
  have hn : Primrec₂ (fun (p : Encoding.Token × State) (q : SubEnv × Tasks) =>
      node p.1 q.1 q.2 p.2.2.2) :=
    (node_primrec.comp (((Primrec.fst.comp (Primrec.fst)).pair (Primrec.fst.comp (Primrec.snd))).pair ((Primrec.snd.comp (Primrec.snd)).pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst)))))))
  have hnone : Primrec (fun p : Encoding.Token × State =>
      List.casesOn (motive := fun _ => State) p.2.1 ([], none, [])
        (fun e rest => node p.1 e rest p.2.2.2)) :=
    Primrec.list_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const ([], none, [])) hn
  have hs : Primrec₂ (fun (p : Encoding.Token × State) (q : SubEnv × ℕ) =>
      indexNode p.1 q p.2.1 p.2.2.2) :=
    (indexNode_primrec.comp (((Primrec.fst.comp (Primrec.fst)).pair (Primrec.snd)).pair ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst))).pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst)))))))
  exact Primrec.option_casesOn
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hnone hs

theorem backward_primrec : Primrec₂ backward := by
  have hs : Primrec₂ (fun (_ : Tokens × State) (q : Encoding.Token × State) => step q.1 q.2) :=
    step_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst Primrec.snd hs

theorem reverseTokens_primrec : Primrec reverseTokens := by
  have hs : Primrec₂ (fun (_ : Tokens) (q : Encoding.Token × Tokens) => q.2 ++ [q.1]) :=
    Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
  exact Primrec.list_foldr Primrec.id (Primrec.const []) hs

theorem run_primrec : Primrec₂ run :=
  backward_primrec.comp (reverseTokens_primrec.comp Primrec.fst) Primrec.snd

theorem transform_primrec : Primrec₂ transform :=
  (Primrec.snd.comp Primrec.snd).comp
    (run_primrec.comp Primrec.snd
      ((Primrec.list_cons.comp Primrec.fst (Primrec.const [])).pair
        ((Primrec.const (none : Option (SubEnv × ℕ))).pair (Primrec.const ([] : Tokens)))))

/-- Input environments and formulas are the only computational hypotheses. -/
theorem subst_encoded_primrec {α : Type} [Primcodable α] {n m : ℕ}
    (A : α → Original.Syntax n) (σ : α → Fin n → Term m) (e : α → SubEnv)
    (hA : Primrec (fun a => Encoding.encodeFormula (A a))) (he : Primrec e)
    (hrep : ∀ a, Represents (e a) (σ a)) :
    Primrec (fun a => Encoding.encodeFormula (PsArithmetic.subst (σ a) (A a))) :=
  (transform_primrec.comp he hA).of_eq (fun a => transform_subst (σ a) (e a) (hrep a) (A a))

/-- Build a finite sequence f(0),...,f(n-1) without a dependent input type. -/
def tabulate (f : ℕ → Tokens) (n : ℕ) : SubEnv :=
  Nat.rec (motive := fun _ => SubEnv) [] (fun i r => r ++ [f i]) n

theorem tabulate_parameterized_primrec {α : Type} [Primcodable α]
    (f : α → ℕ → Tokens) (hf : Primrec₂ f) : Primrec₂ (fun a n => tabulate (f a) n) := by
  have hs : Primrec₂ (fun (a : α) (p : ℕ × SubEnv) => p.2 ++ [f a p.1]) :=
    Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const []))
  exact Primrec.nat_rec (Primrec.const []) hs

theorem tabulate_zero (f : ℕ → Tokens) : tabulate f 0 = [] := rfl
theorem tabulate_succ (f : ℕ → Tokens) (n : ℕ) :
    tabulate f (n + 1) = tabulate f n ++ [f n] := rfl

theorem tabulate_length (f : ℕ → Tokens) (n : ℕ) : (tabulate f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tabulate_succ, ih]

theorem fetch_append_left (a b : SubEnv) (i : ℕ) (h : i < a.length) :
    fetch (a ++ b) i = fetch a i := by
  induction i generalizing a with
  | zero => cases a <;> simp_all [fetch_zero]
  | succ i ih =>
      cases a with
      | nil => simp at h
      | cons t a =>
          have hi : i < a.length := by simpa using h
          simpa only [List.cons_append, fetch_succ] using ih a hi

theorem fetch_append_length (a : SubEnv) (t : Tokens) :
    fetch (a ++ [t]) a.length = t := by
  induction a with
  | nil => rfl
  | cons s a ih => simpa only [List.cons_append, List.length_cons, fetch_succ] using ih

theorem fetch_tabulate (f : ℕ → Tokens) (n i : ℕ) (hi : i < n) :
    fetch (tabulate f n) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [tabulate_succ]
      by_cases h : i < n
      · rw [fetch_append_left _ _ i (by simpa [tabulate_length] using h)]
        exact ih h
      · have he : i = n := by omega
        subst i
        simpa only [tabulate_length] using fetch_append_length (tabulate f n) (f n)

def instEnv (n : ℕ) (replacement : Tokens) : SubEnv :=
  replacement :: tabulate TermOperations.varTokens n

def succEnv (n : ℕ) : SubEnv :=
  (.succ :: TermOperations.varTokens 0) :: tabulate (fun i => TermOperations.varTokens (i + 1)) n

def weakeningEnv (n : ℕ) : SubEnv := tabulate (fun i => TermOperations.varTokens (i + 1)) n

theorem instEnv_primrec : Primrec₂ instEnv := by
  have hv : Primrec₂ (fun (_ : ℕ) i => TermOperations.varTokens i) :=
    TermOperations.varTokens_primrec.comp Primrec.snd
  exact Primrec.list_cons.comp Primrec.snd
    ((tabulate_parameterized_primrec _ hv).comp (Primrec.const 0) Primrec.fst)

theorem weakeningEnv_primrec : Primrec weakeningEnv := by
  have hv : Primrec₂ (fun (_ : ℕ) i => TermOperations.varTokens (i + 1)) :=
    TermOperations.varTokens_primrec.comp (Primrec.succ.comp Primrec.snd)
  exact (tabulate_parameterized_primrec _ hv).comp (Primrec.const 0) Primrec.id

theorem succEnv_primrec : Primrec succEnv :=
  Primrec.list_cons.comp (Primrec.const (Encoding.Token.succ :: TermOperations.varTokens 0))
    weakeningEnv_primrec

theorem instEnv_represents {n : ℕ} (t : Term n) :
    Represents (instEnv n (Encoding.encodeTerm t)) (Fin.cases t (fun i => Term.var i)) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change fetch (Encoding.encodeTerm t :: tabulate TermOperations.varTokens n) (j.val + 1) = _
    rw [fetch_succ]
    exact fetch_tabulate TermOperations.varTokens n j.val j.isLt

theorem succEnv_represents (n : ℕ) :
    Represents (succEnv n) (Fin.cases (.succ (.var 0)) (fun i : Fin n => Term.var i.succ)) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change fetch ((.succ :: TermOperations.varTokens 0) :: weakeningEnv n) (j.val + 1) = _
    rw [fetch_succ]
    exact fetch_tabulate (fun i => TermOperations.varTokens (i + 1)) n j.val j.isLt

theorem weakeningEnv_represents (n : ℕ) :
    Represents (weakeningEnv n) (fun i : Fin n => Term.var i.succ) := by
  intro i
  exact fetch_tabulate (fun i => TermOperations.varTokens (i + 1)) n i.val i.isLt

def instantiateTokens (n : ℕ) (p : Tokens × Tokens) : Tokens := transform (instEnv n p.1) p.2
def successorTokens (n : ℕ) (code : Tokens) : Tokens := transform (succEnv n) code
def weakenTokens (n : ℕ) (code : Tokens) : Tokens := transform (weakeningEnv n) code

theorem instantiateTokens_primrec : Primrec₂ instantiateTokens :=
  transform_primrec.comp (instEnv_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)
theorem successorTokens_primrec : Primrec₂ successorTokens :=
  transform_primrec.comp (succEnv_primrec.comp Primrec.fst) Primrec.snd
theorem weakenTokens_primrec : Primrec₂ weakenTokens :=
  transform_primrec.comp (weakeningEnv_primrec.comp Primrec.fst) Primrec.snd

theorem instantiateTokens_encode {n : ℕ} (t : Term n) (A : Original.Syntax (n + 1)) :
    instantiateTokens n (Encoding.encodeTerm t, Encoding.encodeFormula A) =
      Encoding.encodeFormula (PsArithmetic.instantiate A t) :=
  transform_subst _ _ (instEnv_represents t) A
theorem successorTokens_encode {n : ℕ} (A : Original.Syntax (n + 1)) :
    successorTokens n (Encoding.encodeFormula A) = Encoding.encodeFormula (PsArithmetic.successorInstance A) :=
  transform_subst _ _ (succEnv_represents n) A
theorem weakenTokens_encode {n : ℕ} (A : Original.Syntax n) :
    weakenTokens n (Encoding.encodeFormula A) = Encoding.encodeFormula (PsLogic.liftFormula A) :=
  transform_subst _ _ (weakeningEnv_represents n) A

/-- Scope is an input. The term number retains the existing t = 0 convention. -/
def instantiateNumber (n : ℕ) (p : ℕ × ℕ) : Option ℕ :=
  (Computation.pairResults
    (TermOperations.termTokensNumber n p.1,
      ComputabilityFoundation.syntaxDecodeTokenNumber (n + 1) p.2)).map
    (fun q => ComputabilityFoundation.pack (instantiateTokens n q))

theorem instantiateNumber_primrec : Primrec₂ instantiateNumber := by
  have hp : Primrec (fun p : ℕ × (ℕ × ℕ) => Computation.pairResults
      (TermOperations.termTokensNumber p.1 p.2.1,
        ComputabilityFoundation.syntaxDecodeTokenNumber (p.1 + 1) p.2.2)) :=
    (Computation.pairResults_primrec _ _).comp
      ((TermOperations.termTokensNumber_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).pair
        (ComputabilityFoundation.syntaxDecodeTokenNumber_primrec.comp
          (Primrec.succ.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
  have hs : Primrec₂ (fun (p : ℕ × (ℕ × ℕ)) (q : Tokens × Tokens) =>
      ComputabilityFoundation.pack (instantiateTokens p.1 q)) :=
    ComputabilityFoundation.pack_primrec.comp
      (instantiateTokens_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_map hp hs

theorem instantiateNumber_eq (n a b : ℕ) :
    instantiateNumber n (a, b) = (Numeric.termDecode n a).bind (fun t =>
      (Numeric.formulaDecode (n + 1) b).map
        (fun A => Numeric.formulaCode (PsArithmetic.instantiate A t))) := by
  simp only [instantiateNumber, TermOperations.termTokensNumber_eq, Computation.tokens_decode_eq]
  cases Numeric.termDecode n a <;> cases Numeric.formulaDecode (n + 1) b <;>
    simp [Computation.pairResults, instantiateTokens_encode, Numeric.formulaCode]

theorem instantiateNumber_code {n : ℕ} (t : Term n) (A : Original.Syntax (n + 1)) :
    instantiateNumber n (Numeric.termCode t, Numeric.formulaCode A) =
      some (Numeric.formulaCode (PsArithmetic.instantiate A t)) := by
  simp [instantiateNumber_eq, Numeric.termDecode_code, Numeric.formulaDecode_code]

theorem instantiateNumber_invalid_term (n a b : ℕ) (h : Numeric.termDecode n a = none) :
    instantiateNumber n (a, b) = none := by rw [instantiateNumber_eq, h]; rfl

theorem instantiateNumber_invalid_formula (n a b : ℕ) (h : Numeric.formulaDecode (n + 1) b = none) :
    instantiateNumber n (a, b) = none := by
  rw [instantiateNumber_eq, h]
  cases Numeric.termDecode n a <;> rfl

def successorNumber (n k : ℕ) : Option ℕ :=
  (ComputabilityFoundation.syntaxDecodeTokenNumber (n + 1) k).map
    (fun code => ComputabilityFoundation.pack (successorTokens n code))

theorem successorNumber_primrec : Primrec₂ successorNumber := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) code =>
      ComputabilityFoundation.pack (successorTokens p.1 code)) :=
    ComputabilityFoundation.pack_primrec.comp
      (successorTokens_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_map
    (ComputabilityFoundation.syntaxDecodeTokenNumber_primrec.comp
      (Primrec.succ.comp Primrec.fst) Primrec.snd) hs

theorem successorNumber_eq (n k : ℕ) :
    successorNumber n k = (Numeric.formulaDecode (n + 1) k).map
      (fun A => Numeric.formulaCode (PsArithmetic.successorInstance A)) := by
  rw [successorNumber, Computation.tokens_decode_eq]
  cases Numeric.formulaDecode (n + 1) k with
  | none => rfl
  | some A => simp [successorTokens_encode, Numeric.formulaCode]

theorem successorNumber_code {n : ℕ} (A : Original.Syntax (n + 1)) :
    successorNumber n (Numeric.formulaCode A) =
      some (Numeric.formulaCode (PsArithmetic.successorInstance A)) := by
  simp [successorNumber_eq, Numeric.formulaDecode_code]

theorem successorNumber_invalid (n k : ℕ) (h : Numeric.formulaDecode (n + 1) k = none) :
    successorNumber n k = none := by rw [successorNumber_eq, h]; rfl

def weakenNumber (n k : ℕ) : Option ℕ :=
  (ComputabilityFoundation.syntaxDecodeTokenNumber n k).map
    (fun code => ComputabilityFoundation.pack (weakenTokens n code))

theorem weakenNumber_primrec : Primrec₂ weakenNumber := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) code =>
      ComputabilityFoundation.pack (weakenTokens p.1 code)) :=
    ComputabilityFoundation.pack_primrec.comp
      (weakenTokens_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_map ComputabilityFoundation.syntaxDecodeTokenNumber_primrec hs

theorem weakenNumber_eq (n k : ℕ) :
    weakenNumber n k = (Numeric.formulaDecode n k).map
      (fun A => Numeric.formulaCode (PsLogic.liftFormula A)) := by
  rw [weakenNumber, Computation.tokens_decode_eq]
  cases Numeric.formulaDecode n k with
  | none => rfl
  | some A => simp [weakenTokens_encode, Numeric.formulaCode]

theorem weakenNumber_code {n : ℕ} (A : Original.Syntax n) :
    weakenNumber n (Numeric.formulaCode A) = some (Numeric.formulaCode (PsLogic.liftFormula A)) := by
  simp [weakenNumber_eq, Numeric.formulaDecode_code]

theorem weakenNumber_invalid (n k : ℕ) (h : Numeric.formulaDecode n k = none) :
    weakenNumber n k = none := by rw [weakenNumber_eq, h]; rfl

theorem instantiateNumber_computable : Computable₂ instantiateNumber := instantiateNumber_primrec.to_comp
theorem successorNumber_computable : Computable₂ successorNumber := successorNumber_primrec.to_comp
theorem weakenNumber_computable : Computable₂ weakenNumber := weakenNumber_primrec.to_comp

theorem successorInstance_primrec (n : ℕ) : Primrec (@PsArithmetic.successorInstance n) := by
  apply ComputabilityFoundation.syntax_primrec_of_encoded
  exact (successorTokens_primrec.comp (Primrec.const n)
    (ComputabilityFoundation.syntax_token_encode_primrec (n + 1))).of_eq successorTokens_encode

theorem liftFormula_primrec (n : ℕ) : Primrec (@PsLogic.liftFormula n) := by
  apply ComputabilityFoundation.syntax_primrec_of_encoded
  exact (weakenTokens_primrec.comp (Primrec.const n)
    (ComputabilityFoundation.syntax_token_encode_primrec n)).of_eq weakenTokens_encode

/-- An accepted output decodes to the exact capture-avoiding instance. -/
theorem instantiateNumber_decodes {n : ℕ} (t : Term n) (A : Original.Syntax (n + 1)) :
    (instantiateNumber n (Numeric.termCode t, Numeric.formulaCode A)).bind
      (Numeric.formulaDecode n) = some (PsArithmetic.instantiate A t) := by
  rw [instantiateNumber_code]
  exact Numeric.formulaDecode_code _

theorem instantiateNumber_semantics {n : ℕ} (t : Term n) (A : Original.Syntax (n + 1))
    (B : Original.Syntax n) (h : instantiateNumber n (Numeric.termCode t, Numeric.formulaCode A) =
      some (Numeric.formulaCode B)) (ρ : Env n) :
    Original.eval B ρ ↔ Original.eval A (push (t.eval ρ) ρ) := by
  rw [instantiateNumber_code] at h
  have he : PsArithmetic.instantiate A t = B := Computation.formulaCode_injective n (Option.some.inj h)
  rw [← he]
  exact PsArithmetic.instantiate_eval A t ρ

/-- The inserted free variable remains free beneath a universal quantifier. -/
theorem capture_avoidance_example :
    instantiateTokens 1
      (Encoding.encodeTerm (Term.succ (.var 0) : Term 1),
        Encoding.encodeFormula (.all (.eq (.var 1) (.var 0)) : Original.Syntax 2)) =
      Encoding.encodeFormula (.all (.eq (.succ (.var 1)) (.var 0)) : Original.Syntax 1) := rfl

theorem nested_binders_example :
    instantiateTokens 2
      (Encoding.encodeTerm (Term.add (.var 0) (.var 1) : Term 2),
        Encoding.encodeFormula (.ex (.all (.eq (.var 2) (.var 0))) : Original.Syntax 3)) =
      Encoding.encodeFormula (.ex (.all (.eq (.add (.var 2) (.var 3)) (.var 0))) : Original.Syntax 2) := rfl

theorem vacuous_scope_zero_example :
    instantiateTokens 0
      (Encoding.encodeTerm (Term.zero : Term 0),
        Encoding.encodeFormula (.all (.eq (.var 0) (.var 0)) : Original.Syntax 1)) =
      Encoding.encodeFormula (.all (.eq (.var 0) (.var 0)) : Original.Syntax 0) := rfl

theorem weakening_binder_example :
    weakenTokens 1 (Encoding.encodeFormula (.all (.eq (.var 0) (.var 1)) : Original.Syntax 1)) =
      Encoding.encodeFormula (.all (.eq (.var 0) (.var 2)) : Original.Syntax 2) := rfl

theorem successor_binder_example :
    successorTokens 1 (Encoding.encodeFormula (.all (.eq (.var 1) (.var 2)) : Original.Syntax 2)) =
      Encoding.encodeFormula (.all (.eq (.succ (.var 1)) (.var 2)) : Original.Syntax 2) := rfl

theorem weakening_closed_example :
    weakenTokens 0 (Encoding.encodeFormula (.all (.eq (.var 0) (.var 0)) : Original.Syntax 0)) =
      Encoding.encodeFormula (.all (.eq (.var 0) (.var 0)) : Original.Syntax 1) := rfl

end FormulaOperations
end PsCertificates
end YuTong.Presburger
