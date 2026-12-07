module

public import PresburgerInputMove

/-! Compile the finite control of a fixed program to a disjunction of
original-language formulas. Each row first checks its three input fields,
then evaluates the formula supplied for that row's action. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch

abbrev Key (q : Nat) := Fin q × TapeMachine.InputSymbol × Option Bool

def controls : (q : Nat) → List (Fin q)
  | 0 => []
  | q+1 => 0 :: (controls q).map Fin.succ

theorem controls_complete (q : Nat) : ∀ s : Fin q, s ∈ controls q := by
  induction q with
  | zero => exact fun s => Fin.elim0 s
  | succ q ih =>
    intro s
    refine Fin.cases ?_ (fun i => ?_) s
    · exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨i, ih i, rfl⟩))

theorem controls_length (q : Nat) : (controls q).length = q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [controls, ih]

def inputAlphabet : List TapeMachine.InputSymbol :=
  .leftEnd :: .rightEnd :: Encoding.alphabet.map TapeMachine.InputSymbol.token

theorem input_complete (a : TapeMachine.InputSymbol) : a ∈ inputAlphabet := by
  cases a with
  | leftEnd => simp [inputAlphabet]
  | rightEnd => simp [inputAlphabet]
  | token t =>
    exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
      (List.mem_map.mpr ⟨t, Encoding.alphabet_complete t, rfl⟩))))

def workAlphabet : List (Option Bool) := [none, some false, some true]

theorem work_complete (b : Option Bool) : b ∈ workAlphabet := by
  cases b with
  | none => decide
  | some v => cases v <;> decide

def keys (q : Nat) : List (Key q) :=
  (controls q).flatMap fun s =>
    inputAlphabet.flatMap fun a => workAlphabet.map fun b => (s,a,b)

theorem keys_complete {q : Nat} (r : Key q) : r ∈ keys q := by
  rcases r with ⟨s,a,b⟩
  exact List.mem_flatMap.mpr ⟨s, controls_complete q s,
    List.mem_flatMap.mpr ⟨a, input_complete a, List.mem_map.mpr ⟨b, work_complete b, rfl⟩⟩⟩

theorem block_length {α β : Type} (xs : List α) (f : α → List β) (N : Nat)
    (h : ∀ x, (f x).length = N) : (xs.flatMap f).length = xs.length * N := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.flatMap_cons, h, ih, Nat.succ_mul, Nat.add_comm]

theorem keys_length (q : Nat) : (keys q).length = q * 48 := by
  unfold keys
  calc
    _ = (controls q).length * 48 := by
      apply block_length
      intro s
      rfl
    _ = q * 48 := by rw [controls_length]

def alternatives {α : Type} {n : Nat} (f : α → Original.Syntax n) : List α → Original.Syntax n
  | [] => .neg (.eq .zero .zero)
  | x::xs => .disj (f x) (alternatives f xs)

theorem alternatives_correct {α : Type} {n : Nat} (f : α → Original.Syntax n)
    (xs : List α) (ρ : Env n) : Original.eval (alternatives f xs) ρ ↔
      ∃ x ∈ xs, Original.eval (f x) ρ := by
  induction xs with
  | nil => simp [alternatives, Original.eval, Term.eval]
  | cons x xs ih =>
    change (Original.eval (f x) ρ ∨ Original.eval (alternatives f xs) ρ) ↔ _
    rw [ih]
    constructor
    · rintro (hx | ⟨y,hy,ht⟩)
      · exact ⟨x,List.mem_cons.mpr (Or.inl rfl),hx⟩
      · exact ⟨y,List.mem_cons.mpr (Or.inr hy),ht⟩
    · rintro ⟨y,hy,ht⟩
      rcases List.mem_cons.mp hy with he | hs
      · exact Or.inl (he ▸ ht)
      · exact Or.inr ⟨y,hs,ht⟩

def configArgs {n q : Nat} (ρ : Env n) (len : Nat) (s : Fin q) (c : TapeMachine.Config q) : Env (n+5) :=
  push (2^c.workPos) (push (track len payload c.tape) (push (track len occupied c.tape)
    (push c.inputPos (push s.val ρ))))

def scanGuard (w : TapeMachine.Word) (a : TapeMachine.InputSymbol) (n : Nat) : Original.Syntax (n+5) :=
  .ex (.conj (.eq (slot 0) (slot 4)) (scanFormula w a (n+5)))

theorem scanGuard_correct {n q : Nat} (w : TapeMachine.Word) (a : TapeMachine.InputSymbol)
    (ρ : Env n) (len : Nat) (s : Fin q) (c : TapeMachine.Config q) :
    Original.eval (scanGuard w a n) (configArgs ρ len s c) ↔ TapeMachine.scanInput w c.inputPos = a := by
  let e := configArgs ρ len s c
  change (∃ j : Nat, j = c.inputPos ∧ Original.eval (scanFormula w a (n+5)) (push j e)) ↔ _
  constructor
  · rintro ⟨j,rfl,h⟩
    exact (scan_correct w a (n+5) _ e).mp h
  · exact fun h => ⟨_,rfl,(scan_correct w a (n+5) _ e).mpr h⟩

def rowGuard {q : Nat} (w : TapeMachine.Word) (k n : Nat) (r : Key q) : Original.Syntax (n+5) :=
  .conj (.eq (slot 4) (Term.numeral r.1.val))
    (.conj (scanGuard w r.2.1 n) (symbolFormula k (n+2) r.2.2))

def observed {q : Nat} (w : TapeMachine.Word) (s : Fin q) (c : TapeMachine.Config q) : Key q :=
  (s,TapeMachine.scanInput w c.inputPos,c.tape c.workPos)

theorem rowGuard_correct {n q : Nat} (w : TapeMachine.Word) (k len : Nat)
    (ρ : Env n) (s : Fin q) (c : TapeMachine.Config q) (hl : len ≤ radix k)
    (hi : c.workPos < len) (r : Key q) :
    Original.eval (rowGuard w k n r) (configArgs ρ len s c) ↔ observed w s c = r := by
  let e := configArgs ρ len s c
  have hs : Original.eval (.eq (slot (s:=n+5) 4) (Term.numeral r.1.val)) e ↔ s.val = r.1.val := by
    change (s.val = (Term.numeral r.1.val).eval e) ↔ _
    rw [Term.eval_numeral]
  have hb : Original.eval (symbolFormula k (n+2) r.2.2) e ↔ c.tape c.workPos = r.2.2 :=
    symbol_correct k (n+2) len (push c.inputPos (push s.val ρ)) c.tape c.workPos hl hi r.2.2
  refine (and_congr hs (and_congr (scanGuard_correct w r.2.1 ρ len s c) hb)).trans ?_
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact Prod.ext (Fin.ext h₁) (Prod.ext h₂ h₃)
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩

def actionAt (p : TapeMachine.Program) (r : Key p.states) : TapeMachine.Action p.states :=
  p.transition r.1 r.2.1 r.2.2

def dispatch (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat)
    (branch : TapeMachine.Action p.states → Original.Syntax (n+5)) : Original.Syntax (n+5) :=
  alternatives (fun r => .conj (rowGuard w k n r) (branch (actionAt p r))) (keys p.states)

theorem dispatch_correct {n : Nat} (p : TapeMachine.Program) (w : TapeMachine.Word) (k len : Nat)
    (ρ : Env n) (s : Fin p.states) (c : TapeMachine.Config p.states)
    (hl : len ≤ radix k) (hi : c.workPos < len)
    (branch : TapeMachine.Action p.states → Original.Syntax (n+5)) :
    Original.eval (dispatch p w k n branch) (configArgs ρ len s c) ↔
      Original.eval (branch (actionAt p (observed w s c))) (configArgs ρ len s c) := by
  unfold dispatch
  rw [alternatives_correct]
  constructor
  · rintro ⟨r,_,hg,ha⟩
    have he := (rowGuard_correct w k len ρ s c hl hi r).mp hg
    subst r
    exact ha
  · intro ha
    exact ⟨_,keys_complete (observed w s c),
      (rowGuard_correct w k len ρ s c hl hi _).mpr rfl,ha⟩

def sameAction {q : Nat} : TapeMachine.Action q → TapeMachine.Action q → Bool
  | .halt b, .halt c => decide (b = c)
  | .move s b i j, .move t c u v => decide (s = t ∧ b = c ∧ i = u ∧ j = v)
  | _, _ => false

theorem sameAction_correct {q : Nat} (a b : TapeMachine.Action q) : sameAction a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [sameAction]

def actionTest {q n : Nat} (a b : TapeMachine.Action q) : Original.Syntax n :=
  if sameAction a b then .eq .zero .zero else .neg (.eq .zero .zero)

theorem actionTest_correct {q n : Nat} (a b : TapeMachine.Action q) (ρ : Env n) :
    Original.eval (actionTest a b) ρ ↔ a = b := by
  refine Iff.trans ?_ (sameAction_correct a b)
  cases h : sameAction a b <;> simp [actionTest,h,Original.eval,Term.eval]

def actionQuery (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat)
    (want : TapeMachine.Action p.states) : Original.Syntax (n+5) :=
  dispatch p w k n (fun a => actionTest a want)

theorem actionQuery_correct {n : Nat} (p : TapeMachine.Program) (w : TapeMachine.Word) (k len : Nat)
    (ρ : Env n) (s : Fin p.states) (c : TapeMachine.Config p.states)
    (hl : len ≤ radix k) (hi : c.workPos < len) (want : TapeMachine.Action p.states) :
    Original.eval (actionQuery p w k n want) (configArgs ρ len s c) ↔
      p.transition s (TapeMachine.scanInput w c.inputPos) (c.tape c.workPos) = want :=
  (dispatch_correct p w k len ρ s c hl hi (fun a => actionTest a want)).trans
    (actionTest_correct _ _ _)

theorem tick_of_query {n : Nat} (p : TapeMachine.Program) (w : TapeMachine.Word) (k len : Nat)
    (ρ : Env n) (s : Fin p.states) (c : TapeMachine.Config p.states) (hc : c.control = .inl s)
    (hl : len ≤ radix k) (hi : c.workPos < len) (want : TapeMachine.Action p.states)
    (h : Original.eval (actionQuery p w k n want) (configArgs ρ len s c)) :
    TapeMachine.tick p w c = TapeMachine.perform w c want := by
  rw [TapeMachine.tick,hc]
  exact congrArg (TapeMachine.perform w c) ((actionQuery_correct p w k len ρ s c hl hi want).mp h)

theorem alternatives_bound {α : Type} {n : Nat} (f : α → Original.Syntax n)
    (xs : List α) (N : Nat) (h : ∀ x, (Encoding.encodeFormula (f x)).length ≤ N) :
    (Encoding.encodeFormula (alternatives f xs)).length ≤ 4 + xs.length * (1+N) := by
  induction xs with
  | nil => simp [alternatives,Encoding.encodeFormula,Encoding.encodeTerm]
  | cons x xs ih =>
    have hx := h x
    simp only [alternatives,Encoding.encodeFormula,List.length_cons,List.length_append,Nat.succ_mul]
    omega

theorem scanGuard_bound (w : TapeMachine.Word) (a : TapeMachine.InputSymbol) (n : Nat) :
    (Encoding.encodeFormula (scanGuard w a n)).length ≤ 14*w.length+29 := by
  have hs := scan_bound w a (n+5)
  simp only [scanGuard,Encoding.encodeFormula,Encoding.encodeTerm,slot,
    List.length_cons,List.length_append,TapeMachine.index_length]
  omega

theorem symbol_bound (k n : Nat) (b : Option Bool) :
    (Encoding.encodeFormula (symbolFormula k n b)).length ≤ 5640*k+13975 := by
  rw [symbol_length]
  cases b with
  | none =>
    change 2820*k+6998 ≤ 5640*k+13975
    omega
  | some v =>
    cases v with
    | false =>
      change 5640*k+13975 ≤ 5640*k+13975
      exact Nat.le_refl _
    | true =>
      change 5640*k+13974 ≤ 5640*k+13975
      omega

theorem rowGuard_bound {q : Nat} (w : TapeMachine.Word) (k n : Nat) (r : Key q) :
    (Encoding.encodeFormula (rowGuard w k n r)).length ≤ q+14*w.length+5640*k+14014 := by
  have hs := scanGuard_bound w r.2.1 n
  have hb := symbol_bound k (n+2) r.2.2
  have hq := r.1.isLt
  simp only [rowGuard,Encoding.encodeFormula,numeral_tokens,slot,Encoding.encodeTerm,
    List.length_cons,List.length_append,TapeMachine.index_length]
  omega

theorem actionTest_bound {q : Nat} (n : Nat) (a b : TapeMachine.Action q) :
    (Encoding.encodeFormula (actionTest (n:=n) a b)).length ≤ 4 := by
  unfold actionTest
  split
  · change (3 : Nat) ≤ 4
    decide
  · change (4 : Nat) ≤ 4
    exact Nat.le_refl 4

theorem actionQuery_bound (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat)
    (want : TapeMachine.Action p.states) :
    (Encoding.encodeFormula (actionQuery p w k n want)).length ≤
      4 + (p.states * 48) * (1 + (p.states + 14*w.length + 5640*k + 14019)) := by
  rw [← keys_length p.states]
  unfold actionQuery dispatch
  apply alternatives_bound
  intro r
  have hg := rowGuard_bound w k n r
  have ht := actionTest_bound (n+5) (actionAt p r) want
  simp only [Encoding.encodeFormula,List.length_cons,List.length_append]
  omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch
