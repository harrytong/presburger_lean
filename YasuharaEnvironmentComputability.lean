module

public import YasuharaValidityComputability

/-!
Evaluation at represented open environments through the explicit Yasuhara route.
Assignments are lists in de Bruijn index order. Public interfaces require exactly
one entry per free index. Raw additive-term evaluation is a right-to-left token
fold; it is used only on validated, encoded output terms. No alternative
eliminator or truth checker is invoked.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaEnvironment

abbrev Values := List ℕ
abbrev Input := ℕ × ℕ × Values
abbrev Acc := ℕ × ℕ

/-- Iterated tail avoids an assumption about a library lookup API. -/
def tails (xs : Values) (i : ℕ) : Values := Nat.rec xs (fun _ ys => ys.tail) i

def head (xs : Values) : ℕ := List.casesOn xs 0 (fun x _ => x)

def lookup (xs : Values) (i : ℕ) : ℕ := head (tails xs i)

theorem tails_primrec : Primrec₂ tails := by
  have hs : Primrec₂ (fun (_ : Values) (p : ℕ × Values) => p.2.tail) :=
    Primrec.list_tail.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec Primrec.id hs

theorem head_primrec : Primrec head := by
  have hs : Primrec₂ (fun (_ : Values) (p : ℕ × Values) => p.1) := Primrec.fst.comp Primrec.snd
  exact Primrec.list_casesOn Primrec.id (Primrec.const 0) hs

theorem lookup_primrec : Primrec₂ lookup := head_primrec.comp tails_primrec

theorem tails_succ (xs : Values) (i : ℕ) : tails xs (i+1) = tails xs.tail i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg List.tail ih

theorem lookup_cons_zero (x : ℕ) (xs : Values) : lookup (x :: xs) 0 = x := rfl

theorem lookup_cons_succ (x : ℕ) (xs : Values) (i : ℕ) :
    lookup (x :: xs) (i+1) = lookup xs i := by
  unfold lookup
  rw [tails_succ]
  rfl

/-- Entry i is the value of free index i. Internal missing entries default to 0;
the public interfaces reject either too few or too many entries. -/
def assignment {n : ℕ} (xs : Values) : Env n := fun i => lookup xs i.val

def valuesOf : {n : ℕ} → Env n → Values
  | 0, _ => []
  | n+1, ρ => ρ 0 :: valuesOf (fun i : Fin n => ρ i.succ)

theorem valuesOf_length : {n : ℕ} → (ρ : Env n) → (valuesOf ρ).length = n
  | 0, _ => rfl
  | n+1, ρ => by simp only [valuesOf, List.length_cons, valuesOf_length]

theorem assignment_valuesOf : {n : ℕ} → (ρ : Env n) → assignment (valuesOf ρ) = ρ
  | 0, ρ => by funext i; exact Fin.elim0 i
  | n+1, ρ => by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change lookup (ρ 0 :: valuesOf (fun j : Fin n => ρ j.succ)) (j.val+1) = ρ j.succ
      rw [lookup_cons_succ]
      exact congrFun (assignment_valuesOf (fun j : Fin n => ρ j.succ)) j

theorem assignment_empty : (assignment [] : Env 0) = emptyEnv := by
  funext i
  exact Fin.elim0 i

/-- First component counts unary index tokens; second accumulates term value. -/
def tokenStep (xs : Values) (p : Encoding.Token × Acc) : Acc :=
  if p.1 = .indexStep then (p.2.1+1,p.2.2)
  else if p.1 = .var then (0,lookup xs p.2.1+p.2.2)
  else if p.1 = .succ then (0,p.2.2+1)
  else (0,p.2.2)

theorem tokenStep_primrec : Primrec₂ tokenStep := by
  have ht : Primrec (fun p : Values × (Encoding.Token × Acc) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun p : Values × (Encoding.Token × Acc) => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hv : Primrec (fun p : Values × (Encoding.Token × Acc) => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.indexStep))
    ((Primrec.succ.comp hi).pair hv)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.var))
      ((Primrec.const 0).pair (Primrec.nat_add.comp (lookup_primrec.comp Primrec.fst hi) hv))
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.succ))
        ((Primrec.const 0).pair (Primrec.succ.comp hv)) ((Primrec.const 0).pair hv)))

def scan (xs : Values) (tokens : TermTokens) (a : Acc) : Acc :=
  tokens.foldr (fun tag rest => tokenStep xs (tag,rest)) a

theorem scan_primrec : Primrec₂ (fun (p : Values × Acc) tokens => scan p.1 tokens p.2) := by
  have hs : Primrec₂ (fun (a : (Values × Acc) × TermTokens) (p : Encoding.Token × Acc) => tokenStep a.1.1 p) :=
    tokenStep_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  exact Primrec.list_foldr Primrec.snd (Primrec.snd.comp Primrec.fst) hs

theorem scan_append (xs : Values) (s t : TermTokens) (a : Acc) :
    scan xs (s ++ t) a = scan xs s (scan xs t a) := by
  induction s with
  | nil => rfl
  | cons tag s ih => exact congrArg (fun b => tokenStep xs (tag,b)) ih

theorem scan_index (xs : Values) (i : ℕ) (a : Acc) :
    scan xs (Encoding.encodeIndex i) a = (i,a.2) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change tokenStep xs (.indexStep,scan xs (Encoding.encodeIndex i) a) = _
    rw [ih]
    rfl

theorem scan_term {n : ℕ} (xs : Values) (t : Term n) (a : Acc) :
    scan xs (Encoding.encodeTerm t) a = (0,t.eval (assignment xs)+a.2) := by
  induction t generalizing a with
  | zero => simp [scan,Encoding.encodeTerm,tokenStep,Term.eval]
  | var i =>
    change tokenStep xs (.var,scan xs (Encoding.encodeIndex i.val) a) = _
    rw [scan_index]
    rfl
  | succ t ih =>
    change tokenStep xs (.succ,scan xs (Encoding.encodeTerm t) a) = _
    rw [ih]
    simp [tokenStep,Term.eval,Nat.add_comm,Nat.add_left_comm]
  | add s t hs ht =>
    change tokenStep xs (.add,scan xs (Encoding.encodeTerm s ++ Encoding.encodeTerm t) a) = _
    rw [scan_append,ht,hs]
    simp [tokenStep,Term.eval,Nat.add_assoc]

def termValue (xs : Values) (tokens : TermTokens) : ℕ := (scan xs tokens (0,0)).2

theorem termValue_primrec : Primrec₂ termValue :=
  Primrec.snd.comp (scan_primrec.comp (Primrec.fst.pair (Primrec.const ((0,0) : Acc))) Primrec.snd)

theorem termValue_encode {n : ℕ} (xs : Values) (t : Term n) :
    termValue xs (Encoding.encodeTerm t) = t.eval (assignment xs) := by
  unfold termValue
  rw [scan_term]
  exact Nat.add_zero _

theorem term_eval_primrec (n : ℕ) : Primrec₂ (fun (t : Term n) xs => t.eval (assignment xs)) :=
  Primrec.of_eq (termValue_primrec.comp Primrec.snd ((term_token_encode_primrec n).comp Primrec.fst))
    (fun p => termValue_encode p.2 p.1)

def lessValue (xs : Values) (p : YasuharaUniformLiterals.PairCode) : Bool :=
  YasuharaTruth.ltBool (termValue xs p.1) (termValue xs p.2)

def congruenceValue (xs : Values) (p : YasuharaUniformLiterals.CongCode) : Bool :=
  YasuharaTruth.eqBool (termValue xs p.2.1 % p.1.val) (termValue xs p.2.2 % p.1.val)

theorem lessValue_primrec : Primrec₂ lessValue :=
  YasuharaTruth.ltBool_primrec.comp
    (termValue_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (termValue_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))

theorem congruenceValue_primrec : Primrec₂ congruenceValue := by
  have hk : Primrec (fun p : Values × YasuharaUniformLiterals.CongCode => p.2.1.val) :=
    positiveCoefficient_value_primrec.comp (Primrec.fst.comp Primrec.snd)
  exact YasuharaTruth.eqBool_primrec.comp
    (Primrec.nat_mod.comp (termValue_primrec.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) hk)
    (Primrec.nat_mod.comp (termValue_primrec.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hk)

def atomValue (xs : Values) : YasuharaUniformLiterals.PositiveCode → Bool :=
  Sum.elim (lessValue xs) (congruenceValue xs)

theorem atomValue_primrec : Primrec₂ atomValue :=
  YasuharaStep3Computability.sumDispatch_primrec _ _ lessValue_primrec congruenceValue_primrec

theorem atomValue_correct {n : ℕ} (xs : Values) (a : Yasuhara.PositiveAtom n) :
    atomValue xs (YasuharaUniformLiterals.positiveCode a) = true ↔ a.eval (assignment xs) := by
  cases a <;> simp [atomValue,lessValue,congruenceValue,YasuharaUniformLiterals.positiveCode,
    termValue_encode,YasuharaTruth.ltBool,YasuharaTruth.eqBool,Yasuhara.PositiveAtom.eval,
    Yasuhara.PositiveAtom.toAtom,Atom.eval,Cong]

def clauseValue (xs : Values) (c : List YasuharaUniformLiterals.PositiveCode) : Bool :=
  c.foldr (fun a rest => atomValue xs a && rest) true

def dnfValue (xs : Values) (d : YasuharaUniformLiterals.DNFCode) : Bool :=
  d.foldr (fun c rest => clauseValue xs c || rest) false

theorem clauseValue_primrec : Primrec₂ clauseValue := by
  have hs : Primrec₂ (fun (a : Values × List YasuharaUniformLiterals.PositiveCode)
      (p : YasuharaUniformLiterals.PositiveCode × Bool) => atomValue a.1 p.1 && p.2) :=
    boolAnd_primrec.comp (atomValue_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const true) hs

theorem dnfValue_primrec : Primrec₂ dnfValue := by
  have hs : Primrec₂ (fun (a : Values × YasuharaUniformLiterals.DNFCode)
      (p : List YasuharaUniformLiterals.PositiveCode × Bool) => clauseValue a.1 p.1 || p.2) :=
    YasuharaTruth.or_primrec.comp (clauseValue_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const false) hs

theorem clauseValue_correct {n : ℕ} (xs : Values) (c : Yasuhara.Clause n) :
    clauseValue xs (c.map YasuharaUniformLiterals.positiveCode) = true ↔ Yasuhara.clauseEval c (assignment xs) := by
  induction c with
  | nil => simp [clauseValue,Yasuhara.clauseEval]
  | cons a c ih =>
    change (atomValue xs (YasuharaUniformLiterals.positiveCode a) && clauseValue xs (c.map _)) = true ↔ _
    simp [Yasuhara.clauseEval_cons,atomValue_correct,ih]

theorem dnfValue_correct {n : ℕ} (xs : Values) (d : Yasuhara.DNF n) :
    dnfValue xs (YasuharaUniformLiterals.dnfCode d) = true ↔ Yasuhara.dnfEval d (assignment xs) := by
  induction d with
  | nil => simp [dnfValue,YasuharaUniformLiterals.dnfCode,Yasuhara.dnfEval]
  | cons c d ih =>
    change (clauseValue xs (c.map _) || dnfValue xs (YasuharaUniformLiterals.dnfCode d)) = true ↔ _
    simp [Yasuhara.dnfEval,clauseValue_correct,ih]

def evaluateDNFNumber (xs : Values) (code : ℕ) : Option Bool :=
  (Encodable.decode (α := YasuharaUniformLiterals.DNFCode) code).map (dnfValue xs)

theorem evaluateDNFNumber_primrec : Primrec₂ evaluateDNFNumber :=
  Primrec.option_map (Primrec.decode.comp Primrec.snd)
    (dnfValue_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem evaluateDNFNumber_encode {n : ℕ} (xs : Values) (d : Yasuhara.DNF n) :
    evaluateDNFNumber xs (YasuharaLiterals.packDNF d) = some (dnfValue xs (YasuharaUniformLiterals.dnfCode d)) := by
  rw [← YasuharaUniformLiterals.dnfCode_encode d]
  unfold evaluateDNFNumber
  rw [Encodable.encodek]
  rfl

theorem dnf_finish_eq_check {n : ℕ} (xs : Values) (f : Formula n) :
    dnfValue xs (YasuharaUniformLiterals.dnfCode (Yasuhara.Iteration.positiveDNF f)) =
      Yasuhara.Iteration.check f (assignment xs) :=
  YasuharaTruth.bool_eq_of_true_iff _ _
    (((dnfValue_correct xs _).trans (Yasuhara.Iteration.positiveDNF_correct f (assignment xs))).trans
      (Yasuhara.Iteration.check_correct f (assignment xs)).symm)

/-- Exact classification of the old typed checker at list-represented assignments.
This theorem permits any list internally; the public numeric function checks length. -/
theorem check_primrec (n : ℕ) :
    Primrec₂ (fun (f : Formula n) xs => Yasuhara.Iteration.check f (assignment xs)) := by
  have h : Primrec (fun p : Formula n × Values => YasuharaTruth.accept
      (evaluateDNFNumber p.2 (YasuharaLiterals.packDNF (Yasuhara.Iteration.positiveDNF p.1)))) :=
    YasuharaTruth.accept_primrec.comp (evaluateDNFNumber_primrec.comp Primrec.snd
      (Primrec.encode.comp ((YasuharaUniformFinish.positiveDNF_primrec n).comp Primrec.fst)))
  exact Primrec.of_eq h (fun p => by rw [evaluateDNFNumber_encode]; exact dnf_finish_eq_check p.2 p.1)

theorem originalCheck_primrec (n : ℕ) :
    Primrec₂ (fun (f : Original.Syntax n) xs => Yasuhara.OriginalRoute.check f (assignment xs)) :=
  (check_primrec n).comp ((toCore_primrec n).comp Primrec.fst) Primrec.snd

/-- Scope, formula code, and assignment list are all inputs. -/
def number (p : Input) : Option Bool :=
  if p.2.2.length = p.1 then
    (YasuharaUniformFinish.positiveNumber p.1 p.2.1).bind (evaluateDNFNumber p.2.2)
  else none

theorem number_primrec : Primrec number := by
  have hx : Primrec (fun p : Input => p.2.2) := Primrec.snd.comp Primrec.snd
  have hd : Primrec (fun p : Input => YasuharaUniformFinish.positiveNumber p.1 p.2.1) :=
    YasuharaUniformFinish.positiveNumber_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hs : Primrec₂ (fun (p : Input) code => evaluateDNFNumber p.2.2 code) :=
    evaluateDNFNumber_primrec.comp (hx.comp Primrec.fst) Primrec.snd
  exact Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hx) Primrec.fst)
    (Primrec.option_bind hd hs) (Primrec.const none)

theorem number_encode {n : ℕ} (f : Formula n) (xs : Values) (hlen : xs.length = n) :
    number (n,Encodable.encode f,xs) = some (Yasuhara.Iteration.check f (assignment xs)) := by
  unfold number
  simp only [hlen,ite_true]
  rw [YasuharaUniformFinish.positiveNumber_encode]
  change evaluateDNFNumber xs (YasuharaLiterals.packDNF (Yasuhara.Iteration.positiveDNF f)) = _
  rw [evaluateDNFNumber_encode,dnf_finish_eq_check]

theorem number_length_reject (p : Input) (h : p.2.2.length ≠ p.1) : number p = none := by
  simp [number,h]

theorem number_sound (p : Input) (b : Bool) (h : number p = some b) :
    p.2.2.length = p.1 ∧ ∃ f : Formula p.1, Encodable.encode f = p.2.1 ∧
      b = Yasuhara.Iteration.check f (assignment p.2.2) := by
  by_cases hl : p.2.2.length = p.1
  · refine ⟨hl,?_⟩
    cases hd : YasuharaUniformFinish.positiveNumber p.1 p.2.1 with
    | none => simp [number,hl,hd] at h
    | some out =>
      obtain ⟨f,hf,_⟩ := YasuharaUniformFinish.positiveNumber_sound _ _ _ hd
      refine ⟨f,hf,?_⟩
      have he := number_encode f p.2.2 hl
      rw [hf] at he
      exact (Option.some.inj (he.symm.trans h)).symm
  · rw [number_length_reject p hl] at h
    cases h

/-- Original-language validation is retained before using the shared core encoding. -/
def originalNumber (p : Input) : Option Bool :=
  if validNumber p.1 p.2.1 = true then number p else none

theorem originalNumber_primrec : Primrec originalNumber :=
  Primrec.ite (Primrec.eq.comp
    (validNumber_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
    number_primrec (Primrec.const none)

theorem originalNumber_computable : Computable originalNumber := originalNumber_primrec.to_comp

theorem original_core_code {n : ℕ} (f : Original.Syntax n) :
    Encodable.encode (Original.toCore f) = Encodable.encode f := by
  change pack (CoreTranslation.encodeCore (Original.toCore f)) = pack (Encoding.encodeFormula f)
  rw [CoreTranslation.encodeCore_toCore]

theorem originalNumber_encode {n : ℕ} (f : Original.Syntax n) (xs : Values) (hlen : xs.length = n) :
    originalNumber (n,Encodable.encode f,xs) = some (Yasuhara.OriginalRoute.check f (assignment xs)) := by
  have hv := (YasuharaValidity.validNumber_iff_encoding n (Encodable.encode f)).mpr ⟨f,rfl⟩
  unfold originalNumber
  simp only [hv,ite_true]
  rw [← original_core_code f,number_encode (Original.toCore f) xs hlen]
  rfl

theorem originalNumber_sound (p : Input) (b : Bool) (h : originalNumber p = some b) :
    p.2.2.length = p.1 ∧ ∃ f : Original.Syntax p.1, Encodable.encode f = p.2.1 ∧
      b = Yasuhara.OriginalRoute.check f (assignment p.2.2) := by
  by_cases hv : validNumber p.1 p.2.1 = true
  · have hn : number p = some b := by simpa only [originalNumber,hv,ite_true] using h
    obtain ⟨hl,_⟩ := number_sound p b hn
    obtain ⟨f,hf⟩ := (YasuharaValidity.validNumber_iff_encoding p.1 p.2.1).mp hv
    refine ⟨hl,f,hf,?_⟩
    have he := originalNumber_encode f p.2.2 hl
    rw [hf] at he
    exact (Option.some.inj (he.symm.trans h)).symm
  · simp [originalNumber,hv] at h

theorem originalNumber_exists_iff (p : Input) :
    (∃ b,originalNumber p = some b) ↔
      p.2.2.length = p.1 ∧ ∃ f : Original.Syntax p.1,Encodable.encode f = p.2.1 := by
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨hl,f,hf,_⟩ := originalNumber_sound p b h
    exact ⟨hl,f,hf⟩
  · rintro ⟨hl,f,hf⟩
    refine ⟨Yasuhara.OriginalRoute.check f (assignment p.2.2), ?_⟩
    have he := originalNumber_encode f p.2.2 hl
    simpa only [hf] using he

theorem originalNumber_none_iff (p : Input) :
    originalNumber p = none ↔
      ¬ (p.2.2.length = p.1 ∧ ∃ f : Original.Syntax p.1,Encodable.encode f = p.2.1) := by
  constructor
  · intro h hv
    obtain ⟨b,hb⟩ := (originalNumber_exists_iff p).mpr hv
    rw [h] at hb
    cases hb
  · intro h
    cases he : originalNumber p with
    | none => rfl
    | some b => exact False.elim (h ((originalNumber_exists_iff p).mp ⟨b,he⟩))

theorem originalNumber_true_iff (p : Input) :
    originalNumber p = some true ↔ p.2.2.length = p.1 ∧
      ∃ f : Original.Syntax p.1,Encodable.encode f = p.2.1 ∧ Original.eval f (assignment p.2.2) := by
  constructor
  · intro h
    obtain ⟨hl,f,hf,hb⟩ := originalNumber_sound p true h
    exact ⟨hl,f,hf,(Yasuhara.OriginalRoute.check_correct f _).mp hb.symm⟩
  · rintro ⟨hl,f,hf,hv⟩
    have he := originalNumber_encode f p.2.2 hl
    rw [(Yasuhara.OriginalRoute.check_correct f _).mpr hv,hf] at he
    exact he

theorem originalNumber_false_iff (p : Input) :
    originalNumber p = some false ↔ p.2.2.length = p.1 ∧
      ∃ f : Original.Syntax p.1,Encodable.encode f = p.2.1 ∧ ¬ Original.eval f (assignment p.2.2) := by
  constructor
  · intro h
    obtain ⟨hl,f,hf,hb⟩ := originalNumber_sound p false h
    exact ⟨hl,f,hf,(Yasuhara.OriginalRoute.check_false_iff f _).mp hb.symm⟩
  · rintro ⟨hl,f,hf,hv⟩
    have he := originalNumber_encode f p.2.2 hl
    rw [(Yasuhara.OriginalRoute.check_false_iff f _).mpr hv,hf] at he
    exact he

/-- Independent semantic set of well-formed formula/assignment inputs. -/
def SatisfiesCode (p : Input) : Prop := p.2.2.length = p.1 ∧
  ∃ f : Original.Syntax p.1,Encodable.encode f = p.2.1 ∧ Original.eval f (assignment p.2.2)

def accepts (p : Input) : Bool := YasuharaTruth.accept (originalNumber p)

theorem accepts_primrec : Primrec accepts := YasuharaTruth.accept_primrec.comp originalNumber_primrec

theorem accepts_correct (p : Input) : accepts p = true ↔ SatisfiesCode p :=
  (YasuharaTruth.accept_true_iff _).trans (originalNumber_true_iff p)

theorem satisfaction_recursive : ComputablePred SatisfiesCode := by
  classical
  have h : Primrec (fun p => decide (SatisfiesCode p)) := by
    apply Primrec.of_eq accepts_primrec
    intro p
    apply YasuharaTruth.bool_eq_of_true_iff
    simpa only [decide_eq_true_eq] using accepts_correct p
  exact ⟨inferInstance,h.to_comp⟩

/-- Completeness of the environment representation, not completeness of Ps. -/
theorem arbitrary_assignment {n : ℕ} (f : Original.Syntax n) (ρ : Env n) :
    originalNumber (n,Encodable.encode f,valuesOf ρ) = some (Yasuhara.OriginalRoute.check f ρ) := by
  rw [originalNumber_encode f _ (valuesOf_length ρ),assignment_valuesOf]

theorem scope_zero (f : Original.Syntax 0) :
    originalNumber (0,Encodable.encode f,[]) = some (Yasuhara.OriginalRoute.checkSentence f) := by
  rw [originalNumber_encode f [] rfl,assignment_empty]
  rfl

theorem scope_zero_previous (f : Original.Syntax 0) :
    originalNumber (0,Encodable.encode f,[]) = YasuharaTruth.originalNumber (Encodable.encode f) := by
  rw [scope_zero,YasuharaTruth.originalNumber_encode]

theorem wrong_length_rejected (p : Input) (h : p.2.2.length ≠ p.1) : originalNumber p = none := by
  unfold originalNumber
  rw [number_length_reject p h]
  split <;> rfl

theorem invalid_formula_rejected (p : Input)
    (h : ¬ ∃ f : Original.Syntax p.1,Encodable.encode f = p.2.1) : originalNumber p = none :=
  (originalNumber_none_iff p).mpr (fun hv => h hv.2)

theorem repeated_variable (a : ℕ) :
    termValue [a] (Encoding.encodeTerm (Term.add (Term.var (0 : Fin 1)) (.var 0))) = a+a := by
  rw [termValue_encode]
  rfl

theorem index_order (a b : ℕ) :
    termValue [a,b] (Encoding.encodeTerm (Term.var (1 : Fin 2))) = b := rfl

theorem empty_disjunction (xs : Values) : dnfValue xs [] = false := rfl

theorem empty_conjunction (xs : Values) : dnfValue xs [[]] = true := rfl

theorem modulus_one {n : ℕ} (xs : Values) (s t : Term n) :
    atomValue xs (YasuharaUniformLiterals.positiveCode (.cong 1 (by omega) s t)) = true := by
  apply (atomValue_correct xs _).mpr
  simp [Yasuhara.PositiveAtom.eval,Yasuhara.PositiveAtom.toAtom,Atom.eval,Cong,Nat.mod_one]

theorem value_zero_true :
    originalNumber (1,Encodable.encode (Original.Syntax.eq (.var 0) .zero : Original.Syntax 1),[0]) = some true := by
  rw [originalNumber_encode (Original.Syntax.eq (.var 0) .zero : Original.Syntax 1) [0] rfl]
  congr 1
  apply (Yasuhara.OriginalRoute.check_correct _ _).mpr
  rfl

theorem value_one_false :
    originalNumber (1,Encodable.encode (Original.Syntax.eq (.var 0) .zero : Original.Syntax 1),[1]) = some false := by
  rw [originalNumber_encode (Original.Syntax.eq (.var 0) .zero : Original.Syntax 1) [1] rfl]
  congr 1
  apply (Yasuhara.OriginalRoute.check_false_iff _ _).mpr
  change ¬ (1 : ℕ) = 0
  omega

/-- The inner witness uses the parameter at index 1; the assignment is not captured. -/
theorem parameter_successor (a : ℕ) :
    originalNumber (1,Encodable.encode (Original.Syntax.ex (.eq (.var 0) (.succ (.var 1))) : Original.Syntax 1),[a]) = some true := by
  rw [originalNumber_encode (Original.Syntax.ex (.eq (.var 0) (.succ (.var 1))) : Original.Syntax 1) [a] rfl]
  congr 1
  apply (Yasuhara.OriginalRoute.check_correct _ _).mpr
  change ∃ x : ℕ, x = a+1
  exact ⟨a+1,rfl⟩

end YuTong.Presburger.ComputabilityFoundation.YasuharaEnvironment
