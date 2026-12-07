module

public import PresburgerSearchPrenexTotal
public import YasuharaPreprocessing

/-! Convert arbitrary input words to closed prenex search instances. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction

/-- The original signature has equality as its only atomic relation. -/
def allowedMatrix {n : Nat} : QF n → Prop
  | .atom (.eq _ _) | .top | .bot => True
  | .atom (.lt _ _) | .atom (.cong _ _ _ _) => False
  | .neg a => allowedMatrix a
  | .conj a b | .disj a b => allowedMatrix a ∧ allowedMatrix b

def allowedPrefix : {n : Nat} → Yasuhara.Preprocessing.Prenex n → Prop
  | _, .matrix a => allowedMatrix a
  | _, .ex a | _, .all a => allowedPrefix a

theorem rename_matrix_ok {n m : Nat} (f : Fin n → Fin m) (q : QF n) :
    allowedMatrix q → allowedMatrix (Yasuhara.Preprocessing.renameQF f q) := by
  induction q with
  | atom a => cases a <;> exact id
  | top => exact id
  | bot => exact id
  | neg a ih => exact ih
  | conj a b ha hb => exact fun h => ⟨ha h.1,hb h.2⟩
  | disj a b ha hb => exact fun h => ⟨ha h.1,hb h.2⟩

theorem rename_prefix_ok : {n m : Nat} → (f : Fin n → Fin m) → (p : Yasuhara.Preprocessing.Prenex n) →
    allowedPrefix p → allowedPrefix (p.rename f)
  | _, _, f, .matrix a, h => rename_matrix_ok f a h
  | _, _, f, .ex p, h => rename_prefix_ok (Yasuhara.Preprocessing.liftMap f) p h
  | _, _, f, .all p, h => rename_prefix_ok (Yasuhara.Preprocessing.liftMap f) p h

theorem negate_ok {n : Nat} (p : Yasuhara.Preprocessing.Prenex n) :
    allowedPrefix p → allowedPrefix p.negate := by
  induction p with
  | matrix a => exact id
  | ex p ih => exact ih
  | all p ih => exact ih

theorem join_matrix_ok (op : Yasuhara.Preprocessing.Join) : {n : Nat} → (a : QF n) → (p : Yasuhara.Preprocessing.Prenex n) →
    allowedMatrix a → allowedPrefix p → allowedPrefix (Yasuhara.Preprocessing.combineMatrix op a p)
  | _, a, .matrix b, ha, hb => by cases op <;> exact ⟨ha,hb⟩
  | _, a, .ex p, ha, hp => join_matrix_ok op _ p (rename_matrix_ok Fin.succ a ha) hp
  | _, a, .all p, ha, hp => join_matrix_ok op _ p (rename_matrix_ok Fin.succ a ha) hp

theorem join_prefix_ok (op : Yasuhara.Preprocessing.Join) : {n : Nat} → (p q : Yasuhara.Preprocessing.Prenex n) →
    allowedPrefix p → allowedPrefix q → allowedPrefix (Yasuhara.Preprocessing.combine op p q)
  | _, .matrix a, q, ha, hq => join_matrix_ok op a q ha hq
  | _, .ex p, q, hp, hq => join_prefix_ok op p _ hp (rename_prefix_ok Fin.succ q hq)
  | _, .all p, q, hp, hq => join_prefix_ok op p _ hp (rename_prefix_ok Fin.succ q hq)

theorem original_signature {n : Nat} (a : Original.Syntax n) :
    allowedPrefix (Yasuhara.Preprocessing.prenex (Original.toCore a)) := by
  induction a with
  | eq a b => exact True.intro
  | neg a ha => exact negate_ok _ ha
  | conj a b ha hb => exact join_prefix_ok .conj _ _ ha hb
  | disj a b ha hb => exact join_prefix_ok .disj _ _ ha hb
  | imp a b ha hb => exact join_prefix_ok .disj _ _ (negate_ok _ ha) hb
  | iff a b ha hb =>
    exact join_prefix_ok .conj _ _ (join_prefix_ok .disj _ _ (negate_ok _ ha) hb)
      (join_prefix_ok .disj _ _ (negate_ok _ hb) ha)
  | ex a ha => exact ha
  | all a ha => exact ha

/-- The proof argument excludes the extended arithmetic predicates. -/
def packMatrix {n : Nat} : (a : QF n) → allowedMatrix a → Tree n
  | .atom (.eq s t), _ => .atom s t
  | .atom (.lt _ _), h => False.elim h
  | .atom (.cong _ _ _ _), h => False.elim h
  | .top, _ => .atom .zero .zero
  | .bot, _ => .neg (.atom .zero .zero)
  | .neg a, h => .neg (packMatrix a h)
  | .conj a b, h => .binary .conj (packMatrix a h.1) (packMatrix b h.2)
  | .disj a b, h => .binary .disj (packMatrix a h.1) (packMatrix b h.2)

theorem pack_matrix_correct {n : Nat} (a : QF n) (h : allowedMatrix a) (env : Env n) :
    Original.eval (original (packMatrix a h)) env ↔ a.eval env := by
  induction a with
  | atom a =>
    cases a with
    | eq s t => exact Iff.rfl
    | lt s t => exact False.elim h
    | cong k hk s t => exact False.elim h
  | top => exact ⟨fun _ => True.intro,fun _ => rfl⟩
  | bot => exact ⟨fun no => no rfl,False.elim⟩
  | neg a ih => exact not_congr (ih h)
  | conj a b ha hb => exact and_congr (ha h.1) (hb h.2)
  | disj a b ha hb => exact or_congr (ha h.1) (hb h.2)

def binderCount : {n : Nat} → Yasuhara.Preprocessing.Prenex n → Nat
  | _, .matrix _ => 0
  | _, .ex p | _, .all p => binderCount p + 1

def packPrefix : {n : Nat} → (p : Yasuhara.Preprocessing.Prenex n) → allowedPrefix p → Suffix (binderCount p) n
  | _, .matrix a, h => .matrix (packMatrix a h)
  | _, .ex p, h => .more true (packPrefix p h)
  | _, .all p, h => .more false (packPrefix p h)

theorem pack_prefix_correct : {n : Nat} → (p : Yasuhara.Preprocessing.Prenex n) →
    (h : allowedPrefix p) → (env : Env n) →
    (Original.eval (syntaxOf (packPrefix p h)) env ↔ p.eval env)
  | _, .matrix a, h, env => pack_matrix_correct a h env
  | _, .ex p, h, env => exists_congr (fun x => pack_prefix_correct p h (push x env))
  | _, .all p, h, env => forall_congr' (fun x => pack_prefix_correct p h (push x env))

def normalized {n : Nat} (a : Original.Syntax n) :=
  packPrefix (Yasuhara.Preprocessing.prenex (Original.toCore a)) (original_signature a)

theorem normalized_correct {n : Nat} (a : Original.Syntax n) (env : Env n) :
    Original.eval (syntaxOf (normalized a)) env ↔ Original.eval a env :=
  (pack_prefix_correct _ _ env).trans
    ((Yasuhara.Preprocessing.prenex_correct (Original.toCore a) env).trans (Original.toCore_correct a env))

theorem closed_suffix_truth {r : Nat} (s : Suffix r 0) :
    (PrefixTrue (stream s) ∨ MatrixTrue (stream s)) ↔ Original.eval (syntaxOf s) emptyEnv := by
  constructor
  · rintro (⟨b,j,t,word,truth⟩ | ⟨a,word,truth⟩)
    · have eqn := Encoding.encodeFormula_injective ((encoded_stream s).trans word)
      rw [eqn]
      exact truth
    · have eqn := Encoding.encodeFormula_injective
        (((encoded_stream s).trans word).trans (original_tokens a).symm)
      rw [eqn]
      exact truth
  · intro truth
    cases s with
    | matrix a => exact Or.inr ⟨a,rfl,truth⟩
    | more b t => exact Or.inl ⟨b,_,t,(encoded_stream (.more b t)).symm,truth⟩

/-- A fixed, closed false output for undecodable words. -/
def rejectMatrix : Tree 0 := .neg (.atom .zero .zero)

def reduceWord (w : TapeMachine.Word) : TapeMachine.Word :=
  match Encoding.decode 0 w with
  | some a => stream (normalized a)
  | none => tokens rejectMatrix

def SourceTrue (w : TapeMachine.Word) : Prop :=
  ∃ a : Original.Syntax 0, Encoding.encodeFormula a = w ∧ Original.eval a emptyEnv

theorem reduce_encoded (a : Original.Syntax 0) :
    reduceWord (Encoding.encodeFormula a) = stream (normalized a) := by
  simp only [reduceWord,Encoding.decode_encode]

theorem output_closed (w : TapeMachine.Word) :
    ∃ (r : Nat) (s : Suffix r 0), reduceWord w = stream s := by
  cases hd : Encoding.decode 0 w with
  | none => exact ⟨0,.matrix rejectMatrix,by simp [reduceWord,hd,stream]⟩
  | some a => exact ⟨_,normalized a,by simp [reduceWord,hd]⟩

theorem reduction_correct (w : TapeMachine.Word) :
    (PrefixTrue (reduceWord w) ∨ MatrixTrue (reduceWord w)) ↔ SourceTrue w := by
  cases hd : Encoding.decode 0 w with
  | none =>
    rw [reduceWord,hd]
    change (PrefixTrue (stream (.matrix rejectMatrix)) ∨ MatrixTrue (stream (.matrix rejectMatrix))) ↔ _
    rw [closed_suffix_truth]
    constructor
    · intro no
      exact False.elim (no rfl)
    · rintro ⟨a,word,_⟩
      rw [← word,Encoding.decode_encode] at hd
      contradiction
  | some a =>
    have word := Encoding.decode_sound 0 w a hd
    rw [reduceWord,hd]
    change (PrefixTrue (stream (normalized a)) ∨ MatrixTrue (stream (normalized a))) ↔ _
    rw [closed_suffix_truth,normalized_correct]
    constructor
    · exact fun h => ⟨a,word,h⟩
    · rintro ⟨b,hb,h⟩
      have same : b = a := Encoding.encodeFormula_injective (hb.trans word.symm)
      simpa only [same] using h

/-- The space measurement here starts with the converted word on the input tape. -/
theorem decide_reduced (w : TapeMachine.Word) :
    ∃ time peak ans, TapeMachine.Halts machine (reduceWord w) ans time peak ∧
      peak ≤ budget (paddedLength (reduceWord w)) ∧ (ans=true ↔ SourceTrue w) := by
  obtain ⟨t,h,b,run,lim,ok⟩ := decide_prenex (reduceWord w)
  exact ⟨t,h,b,run,lim,ok.trans (reduction_correct w)⟩

/-- This family records the cost of distributing equivalence during preprocessing. -/
def iffChain : Nat → Original.Syntax 0
  | 0 => .eq .zero .zero
  | n+1 => .iff (iffChain n) (.eq .zero .zero)

def chainMatrix : Nat → QF 0
  | 0 => .atom (.eq .zero .zero)
  | n+1 => .conj (.disj (.neg (chainMatrix n)) (.atom (.eq .zero .zero)))
      (.disj (.neg (.atom (.eq .zero .zero))) (chainMatrix n))

theorem chain_prenex (n : Nat) :
    Yasuhara.Preprocessing.prenex (Original.toCore (iffChain n)) = .matrix (chainMatrix n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iffChain,Original.toCore,Yasuhara.Preprocessing.prenex,ih]; rfl

theorem chain_allowed (n : Nat) : allowedMatrix (chainMatrix n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ⟨⟨ih,True.intro⟩,⟨True.intro,ih⟩⟩

theorem same_output {n : Nat} {p q : Yasuhara.Preprocessing.Prenex n} (hp : allowedPrefix p)
    (hq : allowedPrefix q) (e : p=q) :
    stream (packPrefix p hp) = stream (packPrefix q hq) := by
  subst q
  rfl

theorem chain_word (n : Nat) :
    reduceWord (Encoding.encodeFormula (iffChain n)) = tokens (packMatrix (chainMatrix n) (chain_allowed n)) := by
  rw [reduce_encoded]
  exact same_output (original_signature (iffChain n)) (q := .matrix (chainMatrix n))
    (chain_allowed n) (chain_prenex n)

theorem chain_input_length (n : Nat) : (Encoding.encodeFormula (iffChain n)).length = 4*n+3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iffChain,Encoding.encodeFormula,Encoding.encodeTerm,List.length_cons,
      List.length_append,List.length_nil] at *; omega

theorem chain_output_step (n : Nat) :
    (reduceWord (Encoding.encodeFormula (iffChain (n+1)))).length =
      2*(reduceWord (Encoding.encodeFormula (iffChain n))).length+11 := by
  rw [chain_word (n+1),chain_word n]
  simp only [chainMatrix,packMatrix,tokens,Encoding.encodeFormula,Encoding.encodeTerm,
    List.length_cons,List.length_append,List.length_nil]; omega

theorem chain_output_length (n : Nat) :
    (reduceWord (Encoding.encodeFormula (iffChain n))).length + 11 = 14*2^n := by
  induction n with
  | zero => rw [chain_word]; rfl
  | succ n ih =>
    rw [chain_output_step,pow_succ,← Nat.mul_assoc]
    omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction
