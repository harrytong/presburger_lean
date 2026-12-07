module

public import PresburgerSearchIndexWriter

/-! Binder rows from a source-token offset. Scanning a prefix backwards counts
complete subexpressions. A unary binder encloses the cut exactly when its body
has not supplied a complete expression. Unary index tokens participate in the
grammar and contribute no slots to the compact prefix. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow

abbrev Word := TapeMachine.Word
abbrev Tok := Encoding.Token

def degree : Tok → Nat
  | .zero | .indexEnd => 0
  | .add | .eq | .conj | .disj | .imp | .iff => 2
  | _ => 1

def advance (tok : Tok) (k : Nat) :=
  match degree tok with
  | 0 => k+1
  | 1 => k
  | _ => k-1

def balance : Word → Nat → Nat
  | [], k => k
  | t::ts, k => advance t (balance ts k)

theorem balance_append (a b : Word) (k : Nat) :
    balance (a++b) k=balance a (balance b k) := by
  induction a with
  | nil => rfl
  | cons t a ih => simp only [List.cons_append,balance,ih]

def Span (w : Word) : Prop :=
  (∀ k, balance w k=k+1) ∧
    ∀ (j : Nat), j < w.length → balance (w.take j) 0=0

theorem take_within (a b : Word) (j : Nat) (h : j≤a.length) :
    (a++b).take j=a.take j := by
  induction a generalizing j with
  | nil =>
    have e : j=0 := by simpa using h
    subst j; rfl
  | cons t a ih =>
    cases j with
    | zero => rfl
    | succ j => exact congrArg (List.cons t) (ih j (by simpa using h))

theorem take_across (a b : Word) (j : Nat) :
    (a++b).take (a.length+j)=a++b.take j := by
  induction a with
  | nil => simp
  | cons t a ih =>
    rw [List.length_cons,show a.length+1+j=(a.length+j)+1 by omega]
    exact congrArg (List.cons t) ih

theorem drop_across (a b : Word) (j : Nat) :
    (a++b).drop (a.length+j)=b.drop j := by
  induction a with
  | nil => simp
  | cons t a ih =>
    rw [List.length_cons,show a.length+1+j=(a.length+j)+1 by omega]
    exact ih

theorem leaf_span (tok : Tok) (h : degree tok=0) : Span [tok] := by
  constructor
  · intro k; simp only [balance,advance,h]
  · intro j hj
    have e : j=0 := by change j<1 at hj; omega
    subst j; rfl

theorem unary_span (tok : Tok) (a : Word) (h : degree tok=1) (sa : Span a) : Span (tok::a) := by
  constructor
  · intro k; change advance tok (balance a k)=_
    rw [sa.1]; simp only [advance,h]
  · intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      change advance tok (balance (a.take j) 0)=0
      simp only [advance,h]
      exact sa.2 j (by simpa using hj)

theorem binary_span (tok : Tok) (a b : Word) (h : degree tok=2) (sa : Span a) (sb : Span b) :
    Span (tok::(a++b)) := by
  constructor
  · intro k
    change advance tok (balance (a++b) k)=_
    rw [balance_append,sb.1,sa.1]; simp [advance,h]
  · intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      have inside : j < a.length+b.length := by simpa using hj
      change advance tok (balance ((a++b).take j) 0)=0
      by_cases left : j<a.length
      · rw [take_within a b j left.le,sa.2 j left]; simp [advance,h]
      · let d := j-a.length
        have splitAt : j=a.length+d := by dsimp [d]; omega
        have bound : d<b.length := by omega
        rw [splitAt,take_across,balance_append,sb.2 d bound,sa.1]
        simp [advance,h]

theorem index_span (i : Nat) : Span (Encoding.encodeIndex i) := by
  induction i with
  | zero => exact leaf_span .indexEnd rfl
  | succ i ih => exact unary_span .indexStep _ rfl ih

theorem term_span {n : Nat} (a : Term n) : Span (Encoding.encodeTerm a) := by
  induction a with
  | zero => exact leaf_span .zero rfl
  | var i => exact unary_span .var _ rfl (index_span i.val)
  | succ a ih => exact unary_span .succ _ rfl ih
  | add a b ha hb => exact binary_span .add _ _ rfl ha hb

theorem formula_span {n : Nat} (a : Original.Syntax n) : Span (Encoding.encodeFormula a) := by
  induction a with
  | eq a b => exact binary_span .eq _ _ rfl (term_span a) (term_span b)
  | neg a ih => exact unary_span .neg _ rfl ih
  | ex a ih => exact unary_span .ex _ rfl ih
  | all a ih => exact unary_span .all _ rfl ih
  | conj a b ha hb => exact binary_span .conj _ _ rfl ha hb
  | disj a b ha hb => exact binary_span .disj _ _ rfl ha hb
  | imp a b ha hb => exact binary_span .imp _ _ rfl ha hb
  | iff a b ha hb => exact binary_span .iff _ _ rfl ha hb

/-- Forward order within one token. The second generated binder of a
quantifier is the source value, and the first is the auxiliary choice. -/
def stamp (tok : Tok) (k : Nat) : List Bool :=
  match tok with
  | .ex | .all => [false,decide (k=0)]
  | _ => List.replicate (emitToken tok).length false

def sweep : Word → Nat → Nat × List Bool
  | [], k => (k,[])
  | tok::ts, k =>
    let (u,rest) := sweep ts k
    (advance tok u,stamp tok u ++ rest)

theorem sweep_count (w : Word) (k : Nat) : (sweep w k).1=balance w k := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    change advance t (sweep ts k).1=advance t (balance ts k)
    rw [ih]

def earlier (w : Word) (k : Nat) := (sweep w k).2.reverse
def later (w : Word) := List.replicate (PrefixWriter.scan w).length false

theorem earlier_cons (t : Tok) (ts : Word) (k : Nat) :
    earlier (t::ts) k=earlier ts k ++ (stamp t (balance ts k)).reverse := by
  unfold earlier
  change (stamp t (sweep ts k).1 ++ (sweep ts k).2).reverse=_
  rw [List.reverse_append,sweep_count]

theorem earlier_append (a b : Word) (k : Nat) :
    earlier (a++b) k=earlier b k ++ earlier a (balance b k) := by
  induction a with
  | nil => simp [earlier,sweep]
  | cons t a ih =>
    simp only [List.cons_append,earlier_cons,balance_append,ih,List.append_assoc]

theorem stamp_length (t : Tok) (k : Nat) : (stamp t k).length=(emitToken t).length := by
  cases t <;> simp [stamp,emitToken]

theorem earlier_length (w : Word) (k : Nat) : (earlier w k).length=(PrefixWriter.scan w).length := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    simp only [earlier_cons,List.length_append,List.length_reverse,stamp_length,PrefixWriter.scan,ih]
    omega

def cutRow (pre post : Word) := later post ++ earlier pre 0 ++ [false]

/-- Offset zero denotes the first source token. -/
def rowAt (w : Word) (off : Nat) := cutRow (w.take off) (w.drop off)

theorem row_at_cut (pre post : Word) :
    rowAt (pre++post) pre.length=cutRow pre post := by
  unfold rowAt
  have take : (pre++post).take pre.length=pre := by simp
  have drop : (pre++post).drop pre.length=post := by simp
  rw [take,drop]

theorem cut_length (pre post : Word) : (cutRow pre post).length=(prefixWord (pre++post)).length := by
  simp only [cutRow,later,List.length_append,List.length_replicate,earlier_length,
    PrefixWriter.prefixWord,List.length_cons,List.length_nil,PrefixWriter.scan_append]
  omega

theorem binder_cut (pre mid post : Word) (want : Bool) :
    cutRow (pre++(binderToken want::mid)) post =
      (later post ++ earlier mid 0) ++
      (decide (balance mid 0=0) :: false :: (earlier pre (balance mid 0) ++ [false])) := by
  cases want <;>
    simp [cutRow,earlier_append,earlier_cons,binderToken,balance,advance,degree,stamp,List.append_assoc]

theorem enclosing (pre mid post : Word) (want : Bool) {n : Nat} (body : Original.Syntax n)
    (j : Nat) (inside : j < (Encoding.encodeFormula body).length)
    (cut : mid=(Encoding.encodeFormula body).take j) :
    cutRow (pre++(binderToken want::mid)) post =
      (later post ++ earlier mid 0) ++ (true::false::(earlier pre 0 ++ [false])) := by
  have zero : balance mid 0=0 := by
    rw [cut]; exact (formula_span body).2 j inside
  simp [binder_cut,zero]

theorem completed_sibling (pre extra post : Word) (want : Bool) {n : Nat} (body : Original.Syntax n) :
    let mid := Encoding.encodeFormula body ++ extra
    cutRow (pre++(binderToken want::mid)) post =
      (later post ++ earlier mid 0) ++ (false::false::(earlier pre (balance mid 0) ++ [false])) := by
  have pos : balance (Encoding.encodeFormula body ++ extra) 0 ≠ 0 := by
    rw [balance_append, (formula_span body).1]; omega
  simpa only [pos, decide_false] using
    (binder_cut pre (Encoding.encodeFormula body ++ extra) post want)

theorem count_append (a b : List Bool) : liveCount (a++b)=liveCount a+liveCount b := by
  induction a with
  | nil => simp [liveCount]
  | cons t a ih => simp only [List.cons_append,liveCount,ih,Nat.add_assoc]

theorem later_inactive (w : Word) : liveCount (later w)=0 := by
  have h (k : Nat) : liveCount (List.replicate k false)=0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change 0+liveCount (List.replicate k false)=0
      simpa only [Nat.zero_add] using ih
  exact h _

theorem prefix_layout (pre rest : Word) (want : Bool) :
    prefixWord (pre++(binderToken want::rest)) =
      Encoding.Token.ex :: (PrefixWriter.scan pre ++ ([.ex,.all] ++ PrefixWriter.scan rest)) := by
  cases want <;> simp [PrefixWriter.prefixWord,PrefixWriter.scan_append,binderToken,
    PrefixWriter.scan,emitToken]

theorem enclosing_rank (pre mid post : Word) (want : Bool) (openBody : balance mid 0=0) :
    AtRank (cutRow (pre++(binderToken want::mid)) post) (liveCount (earlier mid 0))
      (PrefixWriter.scan (mid++post)).length := by
  refine ⟨later post ++ earlier mid 0,false::(earlier pre 0 ++ [false]),?_,?_,?_⟩
  · simp [binder_cut,openBody]
  · rw [count_append,later_inactive,Nat.zero_add]
  · simp only [List.length_append,later,List.length_replicate,earlier_length,PrefixWriter.scan_append]
    omega

def gain : Tok → Nat
  | .ex | .all => 1
  | _ => 0

def activeSlots (w : Word) (k : Nat) := liveCount (earlier w k)

theorem stamp_count (t : Tok) (k : Nat) :
    liveCount (stamp t k).reverse=(if k=0 then gain t else 0) := by
  cases t <;> cases k <;> rfl

theorem active_cons (t : Tok) (w : Word) (k : Nat) :
    activeSlots (t::w) k=activeSlots w k+(if balance w k=0 then gain t else 0) := by
  unfold activeSlots; rw [earlier_cons,count_append,stamp_count]

theorem active_append (a b : Word) (k : Nat) :
    activeSlots (a++b) k=activeSlots b k+activeSlots a (balance b k) := by
  unfold activeSlots; rw [earlier_append,count_append]

def readVar : Word → Option Nat
  | .var::ts => (Encoding.readIndex ts).map Prod.fst
  | _ => none

def SoundSlots (w : Word) (n : Nat) : Prop :=
  (∀ k, activeSlots w k=0) ∧
  ∀ (j i : Nat) (pad : Word), j < w.length →
    readVar ((w++pad).drop j)=some i → i<n+activeSlots (w.take j) 0

theorem sound_leaf (t : Tok) (off : gain t=0) (no : ∀ xs, readVar (t::xs)=none) (n : Nat) :
    SoundSlots [t] n := by
  constructor
  · intro k
    rw [active_cons,off]; simp [activeSlots,earlier,sweep,liveCount]
  · intro j i pad hj hit
    have e : j=0 := by change j<1 at hj; omega
    subst j
    change readVar (t::pad)=some i at hit
    rw [no] at hit
    cases hit

theorem sound_unary (t : Tok) (w : Word) (n : Nat) (span : Span w)
    (child : SoundSlots w (n+gain t))
    (head : ∀ (i : Nat) (pad : Word), readVar (t::(w++pad))=some i → i<n) :
    SoundSlots (t::w) n := by
  constructor
  · intro k
    rw [active_cons,child.1,span.1]; simp
  · intro j i pad hj hit
    cases j with
    | zero =>
      have hi := head i pad hit
      change i<n+activeSlots [] 0
      omega
    | succ j =>
      have inside : j<w.length := by simpa using hj
      have bound := child.2 j i pad inside hit
      change i<n+activeSlots (t::w.take j) 0
      rw [active_cons,span.2 j inside,ite_eq_left rfl]
      omega

theorem sound_binary (t : Tok) (a b : Word) (n : Nat) (sa : SoundSlots a n) (sb : SoundSlots b n)
    (off : gain t=0) (no : ∀ xs, readVar (t::xs)=none) :
    SoundSlots (t::(a++b)) n := by
  have addHead (z : Word) (k : Nat) : activeSlots (t::z) k=activeSlots z k := by
    simp only [active_cons,off,ite_self,Nat.add_zero]
  constructor
  · intro k; rw [addHead,active_append,sa.1,sb.1,Nat.zero_add]
  · intro j i pad hj hit
    cases j with
    | zero =>
      change readVar (t::_)=some i at hit
      rw [no] at hit
      cases hit
    | succ j =>
      change i < n+activeSlots (t::(a++b).take j) 0
      rw [addHead]
      change readVar (((a++b)++pad).drop j)=some i at hit
      have within : j<a.length+b.length := by simpa using hj
      by_cases left : j<a.length
      · rw [take_within a b j left.le]
        exact sa.2 j i (b++pad) left (by simpa only [List.append_assoc] using hit)
      · let d := j-a.length
        have loc : j=a.length+d := by dsimp [d]; omega
        have inside : d<b.length := by omega
        rw [List.append_assoc,loc,drop_across] at hit
        rw [loc,take_across,active_append,sa.1,Nat.add_zero]
        exact sb.2 d i pad inside hit

theorem sound_index (n i : Nat) : SoundSlots (Encoding.encodeIndex i) n := by
  induction i with
  | zero => exact sound_leaf .indexEnd rfl (fun _ => rfl) n
  | succ i ih =>
    exact sound_unary .indexStep _ n (index_span i) ih (by intro _ _ hit; cases hit)

theorem sound_term {n : Nat} (a : Term n) : SoundSlots (Encoding.encodeTerm a) n := by
  induction a with
  | zero => exact sound_leaf .zero rfl (fun _ => rfl) n
  | var i =>
    apply sound_unary .var _ n (index_span i.val) (sound_index n i.val)
    intro j pad hit
    change (Encoding.readIndex (Encoding.encodeIndex i.val ++ pad)).map Prod.fst=some j at hit
    rw [Encoding.readIndex_encode] at hit
    have eqn : i.val=j := Option.some.inj hit
    exact eqn ▸ i.isLt
  | succ a ih => exact sound_unary .succ _ n (term_span a) ih (by intro _ _ hit; cases hit)
  | add a b ha hb => exact sound_binary .add _ _ n ha hb rfl (fun _ => rfl)

theorem sound_formula {n : Nat} (a : Original.Syntax n) : SoundSlots (Encoding.encodeFormula a) n := by
  induction a with
  | eq a b => exact sound_binary .eq _ _ _ (sound_term a) (sound_term b) rfl (fun _ => rfl)
  | neg a ih => exact sound_unary .neg _ _ (formula_span a) ih (by intro _ _ hit; cases hit)
  | ex a ih => exact sound_unary .ex _ _ (formula_span a) ih (by intro _ _ hit; cases hit)
  | all a ih => exact sound_unary .all _ _ (formula_span a) ih (by intro _ _ hit; cases hit)
  | conj a b ha hb => exact sound_binary .conj _ _ _ ha hb rfl (fun _ => rfl)
  | disj a b ha hb => exact sound_binary .disj _ _ _ ha hb rfl (fun _ => rfl)
  | imp a b ha hb => exact sound_binary .imp _ _ _ ha hb rfl (fun _ => rfl)
  | iff a b ha hb => exact sound_binary .iff _ _ _ ha hb rfl (fun _ => rfl)

theorem rank_exists (row : List Bool) (i : Nat) (inside : i<liveCount row) :
    ∃ j, AtRank row i j := by
  induction row generalizing i with
  | nil => change i<0 at inside; omega
  | cons b bs ih =>
    cases b with
    | false =>
      change i<0+liveCount bs at inside
      obtain ⟨j,pre,post,word,idx,len⟩ := ih i (by omega)
      exact ⟨j+1,false::pre,post,congrArg (List.cons false) word,
        by change 0+liveCount pre=i; omega,by change pre.length+1=j+1; omega⟩
    | true =>
      cases i with
      | zero => exact ⟨0,[],bs,rfl,rfl,rfl⟩
      | succ i =>
        change i+1<1+liveCount bs at inside
        obtain ⟨j,pre,post,word,idx,len⟩ := ih i (by omega)
        exact ⟨j+1,true::pre,post,congrArg (List.cons true) word,
          by change 1+liveCount pre=i+1; omega,by change pre.length+1=j+1; omega⟩

theorem closed_row (a : Original.Syntax 0) (off i : Nat)
    (inside : off < (Encoding.encodeFormula a).length)
    (hit : readVar ((Encoding.encodeFormula a).drop off)=some i) :
    ∃ j, AtRank (rowAt (Encoding.encodeFormula a) off) i j := by
  have bound := (sound_formula a).2 off i [] inside (by simpa only [List.append_nil] using hit)
  have count (pre post : Word) : liveCount (cutRow pre post) = activeSlots pre 0 := by
    unfold cutRow activeSlots
    simp only [count_append,later_inactive,show liveCount [false] = 0 by rfl,Nat.zero_add,Nat.add_zero]
  apply rank_exists
  unfold rowAt
  rw [count]
  simpa only [Nat.zero_add] using bound

/-- Every variable of a closed source can use the verified writer with the
row computed from that same source. The tape hypothesis describes the
physical placement still needed by a general preprocessor. -/
theorem closed_variable_write (a : Original.Syntax 0) (pre suffix : Word) (i x t h : Nat) (m : Memory)
    (source : Encoding.encodeFormula a=pre++((Encoding.Token.var::Encoding.encodeIndex i)++suffix))
    (tags : Tags m (x+4) (rowAt (Encoding.encodeFormula a) pre.length)) :
    let w := Encoding.encodeFormula a
    ∃ j, AtRank (rowAt w pre.length) i j ∧ used j+4 ≤ 8*w.length+8 ∧
      travelRun rankWriter w (used j+4+1) (stateAt (.inl 0) (pre.length+1) x t h m) =
        stateAt (.inr true) (pre.length+1+1+i+1) (x+(used j+4)) (t+(used j+4)+1) h
          (fillWord m x (ScanWriter.bits (.var :: Encoding.encodeIndex j))) := by
  let post := (Encoding.Token.var::Encoding.encodeIndex i)++suffix
  have word : Encoding.encodeFormula a=pre++post := source
  have inside : pre.length<(Encoding.encodeFormula a).length := by
    rw [source]; simp only [List.length_append,List.length_cons]; omega
  have hit : readVar ((Encoding.encodeFormula a).drop pre.length)=some i := by
    rw [word]
    have drop : (pre++post).drop pre.length=post := by simp
    rw [drop]
    change (Encoding.readIndex (Encoding.encodeIndex i++suffix)).map Prod.fst=some i
    rw [Encoding.readIndex_encode]; rfl
  obtain ⟨j,rank⟩ := closed_row a pre.length i inside hit
  have size : (rowAt (Encoding.encodeFormula a) pre.length).length=(prefixWord (Encoding.encodeFormula a)).length := by
    rw [word,row_at_cut,cut_length]
  have rr : Reads (Encoding.encodeFormula a) (pre.length+1) (.var::Encoding.encodeIndex i) := by
    rw [source]; exact reads_segment _ suffix pre
  exact ⟨j,rank,rank_budget _ _ _ _ rank size.le,found_variable _ _ _ _ _ _ _ _ m rank tags rr⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow
