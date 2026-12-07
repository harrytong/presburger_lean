module

public import PresburgerSearchPrenexReduction

/-! Compile local truth requirements before moving quantifiers. Each recursive
operand occurs once. Natural zero represents true and one can represent false. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact

def twice {m : Nat} (i : Fin m) : Fin (m+1+1) := i.succ.succ

def underChoice {n m : Nat} (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1+1) :=
  Fin.cases 0 (fun i => twice (f i))

theorem choice_env {n m : Nat} (f : Fin n → Fin m) (env : Env m) (u x : Nat) :
    (fun i => push x (push u env) (underChoice f i)) = push x (fun i => env (f i)) := by
  funext i
  exact Fin.cases rfl (fun j => rfl) i

def flag {m : Nat} (t : Term m) : Original.Syntax m := .eq t .zero

def unaryFrame {m : Nat} (t : Term m) (a : Original.Syntax (m+1)) : Original.Syntax m :=
  .ex (.conj (.iff (flag (t.rename Fin.succ)) (.neg (flag (.var 0)))) a)

def binaryFrame {m : Nat} (op : Op) (t : Term m) (a b : Original.Syntax (m+1+1)) : Original.Syntax m :=
  .ex (.ex (.conj (.iff (flag (t.rename twice)) (op.apply (flag (.var (0 : Fin (m+1)).succ)) (flag (.var 0)))) (.conj a b)))

def choiceFrame {m : Nat} (want : Bool) (t : Term m) (a : Original.Syntax (m+1+1)) : Original.Syntax m :=
  let bit := flag (t.rename twice)
  let same : Original.Syntax (m+1+1) := .eq (.var 0) (.var (0 : Fin (m+1)).succ)
  .ex (.all (.imp (.disj (if want then .neg bit else bit) same) a))

def certify : {n m : Nat} → Original.Syntax n → (Fin n → Fin m) → Term m → Original.Syntax m
  | _, _, .eq a b, f, t => .iff (flag t) (.eq (a.rename f) (b.rename f))
  | _, _, .neg a, f, t => unaryFrame t (certify a (fun i => (f i).succ) (.var 0))
  | _, m, .conj a b, f, t => binaryFrame .conj t
      (certify a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ))
      (certify b (fun i => twice (f i)) (.var 0))
  | _, m, .disj a b, f, t => binaryFrame .disj t
      (certify a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ))
      (certify b (fun i => twice (f i)) (.var 0))
  | _, m, .imp a b, f, t => binaryFrame .imp t
      (certify a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ))
      (certify b (fun i => twice (f i)) (.var 0))
  | _, m, .iff a b, f, t => binaryFrame .iff t
      (certify a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ))
      (certify b (fun i => twice (f i)) (.var 0))
  | _, _, .ex a, f, t => choiceFrame true t (certify a (underChoice f) (t.rename twice))
  | _, _, .all a, f, t => choiceFrame false t (certify a (underChoice f) (t.rename twice))

def relation : Op → Prop → Prop → Prop
  | .conj, p, q => p ∧ q
  | .disj, p, q => p ∨ q
  | .imp, p, q => p → q
  | .iff, p, q => p ↔ q

theorem relation_congr (op : Op) {p q a b : Prop} (ha : p ↔ a) (hb : q ↔ b) :
    relation op p q ↔ relation op a b := by
  cases op <;> simp only [relation] <;> tauto

theorem apply_eval {m : Nat} (op : Op) (a b : Original.Syntax m) (env : Env m) :
    Original.eval (op.apply a b) env ↔ relation op (Original.eval a env) (Original.eval b env) := by
  cases op <;> exact Iff.rfl

theorem flag_witness (p : Prop) : ∃ x : Nat, x=0 ↔ p := by
  classical
  by_cases h : p
  · exact ⟨0,by simp [h]⟩
  · exact ⟨1,by simp [h]⟩

theorem unary_correct {m : Nat} (t : Term m) (a : Original.Syntax (m+1)) (env : Env m) (p : Prop)
    (child : ∀ x, Original.eval a (push x env) ↔ (x=0 ↔ p)) :
    Original.eval (unaryFrame t a) env ↔ (t.eval env=0 ↔ ¬p) := by
  change (∃ x, (((t.rename Fin.succ).eval (push x env))=0 ↔ ¬x=0) ∧ Original.eval a (push x env)) ↔ _
  simp only [Term.eval_rename,push_succ,child]
  constructor
  · rintro ⟨x,h,e⟩
    exact h.trans (not_congr e)
  · intro h
    obtain ⟨x,e⟩ := flag_witness p
    exact ⟨x,h.trans (not_congr e.symm),e⟩

theorem binary_correct {m : Nat} (op : Op) (t : Term m) (a b : Original.Syntax (m+1+1))
    (env : Env m) (p q : Prop)
    (left : ∀ x y, Original.eval a (push y (push x env)) ↔ (x=0 ↔ p))
    (right : ∀ x y, Original.eval b (push y (push x env)) ↔ (y=0 ↔ q)) :
    Original.eval (binaryFrame op t a b) env ↔ (t.eval env=0 ↔ relation op p q) := by
  simp only [binaryFrame,Original.eval,apply_eval,flag,Term.eval,Term.eval_rename,twice,
    push_succ,push_zero,left,right]
  change (∃ x y : Nat, (t.eval env=0 ↔ relation op (x=0) (y=0)) ∧ (x=0 ↔ p) ∧ (y=0 ↔ q)) ↔ _
  constructor
  · rintro ⟨x,y,h,l,r⟩
    exact h.trans (relation_congr op l r)
  · intro h
    obtain ⟨x,l⟩ := flag_witness p
    obtain ⟨y,r⟩ := flag_witness q
    exact ⟨x,y,h.trans (relation_congr op l.symm r.symm),l,r⟩

theorem choice_correct {m : Nat} (want : Bool) (t : Term m) (a : Original.Syntax (m+1+1))
    (env : Env m) (p : Nat → Prop)
    (child : ∀ u x, Original.eval a (push x (push u env)) ↔ (t.eval env=0 ↔ p x)) :
    Original.eval (choiceFrame want t a) env ↔
      (t.eval env=0 ↔ (if want then (∃ x, p x) else (∀ x, p x))) := by
  classical
  -- Read both de Bruijn slots before numeral simplification rewrites Fin.succ 0.
  cases want <;> by_cases tag : t.eval env=0 <;>
    simp only [choiceFrame, Bool.false_eq_true, ite_false, flag,
      Original.eval, Term.eval, Term.eval_rename, twice, push_succ, push_zero, child] <;>
    simp [tag]
  -- Once the guard is exposed, evaluate its negated equality under both pushes.
  all_goals
    simp only [Original.eval, Term.eval, Term.eval_rename, twice, push_succ]
    simp [tag]

theorem certify_correct : {n m : Nat} → (a : Original.Syntax n) → (f : Fin n → Fin m) →
    (t : Term m) → (env : Env m) →
    (Original.eval (certify a f t) env ↔ (t.eval env=0 ↔ Original.eval a (fun i => env (f i))))
  | _, _, .eq a b, f, t, env => by
    simp only [certify,flag,Original.eval,Term.eval,Term.eval_rename]
  | _, _, .neg a, f, t, env => by
    apply unary_correct t _ env (Original.eval a (fun i => env (f i)))
    intro x
    exact certify_correct a (fun i => (f i).succ) (.var 0) (push x env)
  | _, m, .conj a b, f, t, env => by
    apply binary_correct .conj t _ _ env (Original.eval a (fun i => env (f i))) (Original.eval b (fun i => env (f i)))
    · intro x y
      exact certify_correct a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ) (push y (push x env))
    · intro x y
      exact certify_correct b (fun i => twice (f i)) (.var 0) (push y (push x env))
  | _, m, .disj a b, f, t, env => by
    apply binary_correct .disj t _ _ env (Original.eval a (fun i => env (f i))) (Original.eval b (fun i => env (f i)))
    · intro x y
      exact certify_correct a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ) (push y (push x env))
    · intro x y
      exact certify_correct b (fun i => twice (f i)) (.var 0) (push y (push x env))
  | _, m, .imp a b, f, t, env => by
    apply binary_correct .imp t _ _ env (Original.eval a (fun i => env (f i))) (Original.eval b (fun i => env (f i)))
    · intro x y
      exact certify_correct a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ) (push y (push x env))
    · intro x y
      exact certify_correct b (fun i => twice (f i)) (.var 0) (push y (push x env))
  | _, m, .iff a b, f, t, env => by
    apply binary_correct .iff t _ _ env (Original.eval a (fun i => env (f i))) (Original.eval b (fun i => env (f i)))
    · intro x y
      exact certify_correct a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ) (push y (push x env))
    · intro x y
      exact certify_correct b (fun i => twice (f i)) (.var 0) (push y (push x env))
  | _, _, .ex a, f, t, env => by
    apply choice_correct true t _ env (fun x => Original.eval a (push x (fun i => env (f i))))
    intro u x
    simpa only [choice_env,Term.eval_rename,twice,push_succ] using
      certify_correct a (underChoice f) (t.rename twice) (push x (push u env))
  | _, _, .all a, f, t, env => by
    apply choice_correct false t _ env (fun x => Original.eval a (push x (fun i => env (f i))))
    intro u x
    simpa only [choice_env,Term.eval_rename,twice,push_succ] using
      certify_correct a (underChoice f) (t.rename twice) (push x (push u env))

def sentence (a : Original.Syntax 0) := certify a id .zero

theorem sentence_correct (a : Original.Syntax 0) :
    Original.eval (sentence a) emptyEnv ↔ Original.eval a emptyEnv := by
  have h := certify_correct a id (.zero : Term 0) emptyEnv
  constructor
  · exact fun ha => (h.mp ha).mp rfl
  · exact fun ha => h.mpr ⟨fun _ => ha,fun _ => rfl⟩

def compactWord (w : TapeMachine.Word) : TapeMachine.Word :=
  match Encoding.decode 0 w with
  | some a => stream (normalized (sentence a))
  | none => tokens rejectMatrix

theorem compact_correct (w : TapeMachine.Word) :
    (PrefixTrue (compactWord w) ∨ MatrixTrue (compactWord w)) ↔ SourceTrue w := by
  cases hd : Encoding.decode 0 w with
  | none =>
    simpa only [compactWord,reduceWord,hd] using reduction_correct w
  | some a =>
    have word := Encoding.decode_sound 0 w a hd
    simp only [compactWord,hd,closed_suffix_truth,normalized_correct,sentence_correct]
    constructor
    · exact fun h => ⟨a,word,h⟩
    · rintro ⟨b,hb,h⟩
      have e := Encoding.encodeFormula_injective (hb.trans word.symm)
      simpa only [e] using h

/-- Number of syntax nodes after the historical prenex converter emits its matrix. -/
def weight : {n : Nat} → Original.Syntax n → Nat
  | _, .eq a b => 1+Encoding.termSize a+Encoding.termSize b
  | _, .neg a | _, .ex a | _, .all a => 1+weight a
  | _, .conj a b | _, .disj a b => 1+weight a+weight b
  | _, .imp a b => 2+weight a+weight b
  | _, .iff a b => 5+2*(weight a+weight b)

def qnodes {n : Nat} : QF n → Nat
  | .atom (.eq a b) => 1+Encoding.termSize a+Encoding.termSize b
  | .atom (.lt _ _) | .atom (.cong _ _ _ _) => 1
  | .top => 3
  | .bot => 4
  | .neg a => 1+qnodes a
  | .conj a b | .disj a b => 1+qnodes a+qnodes b

def pnodes : {n : Nat} → Yasuhara.Preprocessing.Prenex n → Nat
  | _, .matrix a => qnodes a
  | _, .ex a | _, .all a => 1+pnodes a

theorem rename_size {n m : Nat} (f : Fin n → Fin m) (a : Term n) :
    Encoding.termSize (a.rename f) = Encoding.termSize a := by
  induction a <;> simp_all [Term.rename,Encoding.termSize]

theorem qrename_size {n m : Nat} (f : Fin n → Fin m) (a : QF n) :
    qnodes (Yasuhara.Preprocessing.renameQF f a) = qnodes a := by
  induction a with
  | atom a => cases a <;> simp [Yasuhara.Preprocessing.renameQF,Yasuhara.Preprocessing.renameAtom,qnodes,rename_size]
  | top => rfl
  | bot => rfl
  | neg a ih => simp only [Yasuhara.Preprocessing.renameQF,qnodes,ih]
  | conj a b ih jh | disj a b ih jh => simp only [Yasuhara.Preprocessing.renameQF,qnodes,ih,jh]

theorem prename_size : {n m : Nat} → (f : Fin n → Fin m) → (a : Yasuhara.Preprocessing.Prenex n) →
    pnodes (a.rename f) = pnodes a
  | _, _, f, .matrix a => qrename_size f a
  | _, _, f, .ex a => congrArg (1+·) (prename_size (Yasuhara.Preprocessing.liftMap f) a)
  | _, _, f, .all a => congrArg (1+·) (prename_size (Yasuhara.Preprocessing.liftMap f) a)

theorem pneg_size {n : Nat} (a : Yasuhara.Preprocessing.Prenex n) : pnodes a.negate = 1+pnodes a := by
  induction a with
  | matrix a => rfl
  | ex a h | all a h => exact congrArg (1+·) h

theorem combine_matrix_size (op : Yasuhara.Preprocessing.Join) : {n : Nat} → (a : QF n) → (b : Yasuhara.Preprocessing.Prenex n) →
    pnodes (Yasuhara.Preprocessing.combineMatrix op a b) = 1+qnodes a+pnodes b
  | _, a, .matrix b => by cases op <;> rfl
  | _, a, .ex b => by
    simp only [Yasuhara.Preprocessing.combineMatrix,pnodes,combine_matrix_size op (Yasuhara.Preprocessing.renameQF Fin.succ a) b,qrename_size]; omega
  | _, a, .all b => by
    simp only [Yasuhara.Preprocessing.combineMatrix,pnodes,combine_matrix_size op (Yasuhara.Preprocessing.renameQF Fin.succ a) b,qrename_size]; omega

theorem combine_size (op : Yasuhara.Preprocessing.Join) : {n : Nat} → (a b : Yasuhara.Preprocessing.Prenex n) →
    pnodes (Yasuhara.Preprocessing.combine op a b) = 1+pnodes a+pnodes b
  | _, .matrix a, b => combine_matrix_size op a b
  | _, .ex a, b => by
    simp only [Yasuhara.Preprocessing.combine,pnodes,combine_size op a (b.rename Fin.succ),prename_size]; omega
  | _, .all a, b => by
    simp only [Yasuhara.Preprocessing.combine,pnodes,combine_size op a (b.rename Fin.succ),prename_size]; omega

theorem prenex_weight {n : Nat} (a : Original.Syntax n) :
    pnodes (Yasuhara.Preprocessing.prenex (Original.toCore a)) = weight a := by
  induction a <;> simp_all only [Original.toCore,Yasuhara.Preprocessing.prenex,weight,pnodes,qnodes,
    combine_size,pneg_size] <;> omega

theorem pack_matrix_size {n : Nat} (a : QF n) (h : allowedMatrix a) :
    Encoding.formulaSize (original (packMatrix a h)) = qnodes a := by
  induction a with
  | atom a =>
    cases a with
    | eq x y => rfl
    | lt x y => exact False.elim h
    | cong k hk x y => exact False.elim h
  | top => rfl
  | bot => rfl
  | neg a ih => exact congrArg (1+·) (ih h)
  | conj a b ih jh | disj a b ih jh =>
    exact congrArg₂ (fun x y : Nat => 1+x+y) (ih h.1) (jh h.2)

theorem pack_size : {n : Nat} → (a : Yasuhara.Preprocessing.Prenex n) → (h : allowedPrefix a) →
    Encoding.formulaSize (syntaxOf (packPrefix a h)) = pnodes a
  | _, .matrix a, h => pack_matrix_size a h
  | _, .ex a, h => congrArg (1+·) (pack_size a h)
  | _, .all a, h => congrArg (1+·) (pack_size a h)

theorem normalized_size {n : Nat} (a : Original.Syntax n) :
    Encoding.formulaSize (syntaxOf (normalized a)) = weight a :=
  (pack_size _ _).trans (prenex_weight a)

theorem binary_weight {m : Nat} (op : Op) (t : Term m) (h : Encoding.termSize t=1)
    (a b : Original.Syntax (m+1+1)) :
    weight (binaryFrame op t a b) ≤ 60+weight a+weight b := by
  cases op <;> simp [binaryFrame,Op.apply,flag,weight,rename_size,Encoding.termSize,h] <;> omega

theorem linear_weight : {n m : Nat} → (a : Original.Syntax n) → (f : Fin n → Fin m) →
    (t : Term m) → Encoding.termSize t=1 → weight (certify a f t) ≤ 60*Encoding.formulaSize a
  | _, _, .eq a b, f, t, ht => by
    simp only [certify,weight,Encoding.formulaSize,flag,rename_size,ht,Encoding.termSize]; omega
  | _, _, .neg a, f, t, ht => by
    have h := linear_weight a (fun i => (f i).succ) (.var 0) rfl
    simp only [certify,unaryFrame,flag,weight,rename_size,Encoding.termSize,ht,Encoding.formulaSize]
    omega
  | _, m, .conj a b, f, t, ht => by
    have ha := linear_weight a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ) rfl
    have hb := linear_weight b (fun i => twice (f i)) (.var 0) rfl
    exact (binary_weight .conj t ht
      (certify a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ))
      (certify b (fun i => twice (f i)) (.var 0))).trans (by
        simp only [Encoding.formulaSize]
        omega)
  | _, m, .disj a b, f, t, ht => by
    have ha := linear_weight a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ) rfl
    have hb := linear_weight b (fun i => twice (f i)) (.var 0) rfl
    exact (binary_weight .disj t ht
      (certify a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ))
      (certify b (fun i => twice (f i)) (.var 0))).trans (by
        simp only [Encoding.formulaSize]
        omega)
  | _, m, .imp a b, f, t, ht => by
    have ha := linear_weight a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ) rfl
    have hb := linear_weight b (fun i => twice (f i)) (.var 0) rfl
    exact (binary_weight .imp t ht
      (certify a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ))
      (certify b (fun i => twice (f i)) (.var 0))).trans (by
        simp only [Encoding.formulaSize]
        omega)
  | _, m, .iff a b, f, t, ht => by
    have ha := linear_weight a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ) rfl
    have hb := linear_weight b (fun i => twice (f i)) (.var 0) rfl
    exact (binary_weight .iff t ht
      (certify a (fun i => twice (f i)) (.var (0 : Fin (m+1)).succ))
      (certify b (fun i => twice (f i)) (.var 0))).trans (by
        simp only [Encoding.formulaSize]
        omega)
  | _, _, .ex a, f, t, ht => by
    have h := linear_weight a (underChoice f) (t.rename twice) ((rename_size twice t).trans ht)
    simp [certify,choiceFrame,flag,weight,rename_size,ht,Encoding.termSize,Encoding.formulaSize]; omega
  | _, _, .all a, f, t, ht => by
    have h := linear_weight a (underChoice f) (t.rename twice) ((rename_size twice t).trans ht)
    simp [certify,choiceFrame,flag,weight,rename_size,ht,Encoding.termSize,Encoding.formulaSize]; omega

theorem linear_nodes (a : Original.Syntax 0) :
    Encoding.formulaSize (syntaxOf (normalized (sentence a))) ≤ 60*Encoding.formulaSize a := by
  rw [normalized_size]
  exact linear_weight a id .zero rfl

theorem term_tokens {n : Nat} (t : Term n) (B : Nat) (room : n ≤ B) :
    (Encoding.encodeTerm t).length ≤ Encoding.termSize t*(B+1) := by
  induction t with
  | zero => simp [Encoding.encodeTerm,Encoding.termSize]
  | var i =>
    have lim := i.isLt
    simp [Encoding.encodeTerm,Encoding.termSize,TapeMachine.index_length]; omega
  | succ a ih =>
    simp only [Encoding.encodeTerm,List.length_cons,Encoding.termSize,Nat.add_mul,one_mul]; omega
  | add a b ha hb =>
    simp only [Encoding.encodeTerm,List.length_cons,List.length_append,Encoding.termSize,Nat.add_mul,one_mul]; omega

theorem formula_tokens {n : Nat} (a : Original.Syntax n) (B : Nat) :
    n+Encoding.formulaSize a ≤ B → (Encoding.encodeFormula a).length ≤ Encoding.formulaSize a*(B+1) := by
  induction a with
  | eq a b =>
    intro room
    have hn := term_tokens a B (by simp only [Encoding.formulaSize] at room; omega)
    have hm := term_tokens b B (by simp only [Encoding.formulaSize] at room; omega)
    simp only [Encoding.encodeFormula,List.length_cons,List.length_append,Encoding.formulaSize,Nat.add_mul,one_mul]; omega
  | neg a ih | ex a ih | all a ih =>
    intro room
    have h := ih (by simp only [Encoding.formulaSize] at room; omega)
    simp only [Encoding.encodeFormula,List.length_cons,Encoding.formulaSize,Nat.add_mul,one_mul]; omega
  | conj a b ha hb | disj a b ha hb | imp a b ha hb | iff a b ha hb =>
    intro room
    have h := ha (by simp only [Encoding.formulaSize] at room; omega)
    have j := hb (by simp only [Encoding.formulaSize] at room; omega)
    simp only [Encoding.encodeFormula,List.length_cons,List.length_append,Encoding.formulaSize,Nat.add_mul,one_mul]; omega

def tokenBound (L : Nat) := max 4 (60*L*(60*L+1))

theorem quadratic_tokens (w : TapeMachine.Word) : (compactWord w).length ≤ tokenBound w.length := by
  cases hd : Encoding.decode 0 w with
  | none =>
    change (compactWord w).length ≤ max 4 _
    rw [compactWord,hd]
    exact Nat.le_max_left 4 _
  | some a =>
    let out := syntaxOf (normalized (sentence a))
    have src := Encoding.formulaSize_le_length a
    rw [Encoding.decode_sound 0 w a hd] at src
    have h : Encoding.formulaSize out ≤ 60*w.length :=
      (linear_nodes a).trans (Nat.mul_le_mul_left 60 src)
    have tok := formula_tokens out (60*w.length) (by omega)
    have lim := tok.trans (Nat.mul_le_mul_right (60*w.length+1) h)
    simp only [compactWord,hd]
    rw [← encoded_stream]
    exact lim.trans (Nat.le_max_right _ _)

theorem decide_compact (w : TapeMachine.Word) :
    ∃ time peak ans, TapeMachine.Halts machine (compactWord w) ans time peak ∧
      peak ≤ budget (paddedLength (compactWord w)) ∧ (ans=true ↔ SourceTrue w) := by
  obtain ⟨t,h,b,run,space,ok⟩ := decide_prenex (compactWord w)
  exact ⟨t,h,b,run,space,ok.trans (compact_correct w)⟩

theorem budget_mono {a b : Nat} (h : a ≤ b) : budget a ≤ budget b := by
  have h₁ : 2*a+8 ≤ 2*b+8 := by omega
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) h₁
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) h₂
  unfold budget
  omega

theorem search_peak (w : TapeMachine.Word) :
    ∃ time peak ans, TapeMachine.Halts machine (compactWord w) ans time peak ∧
      peak ≤ budget (tokenBound w.length+1) ∧ (ans=true ↔ SourceTrue w) := by
  obtain ⟨t,h,b,run,lim,ok⟩ := decide_compact w
  refine ⟨t,h,b,run,lim.trans (budget_mono ?_),ok⟩
  have hw := quadratic_tokens w
  rw [length_cases]
  split <;> omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact
