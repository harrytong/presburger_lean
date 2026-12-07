module

public import PresburgerSearchFlagReturn

/-! Constructor headers of the compact matrix, in source preorder. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader

inductive HeadKind where
  | negation
  | binary (op : Op)
  | quant (want : Bool)

def localForm : HeadKind → LocalForm
  | .negation => .negChild
  | .binary op => .binary op
  | .quant _ => .sameChoice

def polarity : HeadKind → Bool
  | .quant b => b
  | _ => false

def headToken (k : HeadKind) : Tok := ownerToken (localForm k) (polarity k)

inductive Item where
  | tok (t : Tok)
  | inherited
  | localExpr

/-- Boolean headers contain both directions of the normalized equivalence.
A binary node also opens the conjunction of its two child matrices. -/
def schedule : HeadKind → List Item
  | .negation => [.tok .conj,.tok .conj,.tok .disj,.tok .neg,.inherited,.localExpr,
      .tok .disj,.tok .neg,.localExpr,.inherited]
  | .binary _ => [.tok .conj,.tok .conj,.tok .disj,.tok .neg,.inherited,.localExpr,
      .tok .disj,.tok .neg,.localExpr,.inherited,.tok .conj]
  | .quant true => [.tok .disj,.tok .neg,.tok .disj,.tok .neg,.inherited,.localExpr]
  | .quant false => [.tok .disj,.tok .neg,.tok .disj,.inherited,.localExpr]

def localWord (k : HeadKind) (n : Nat) := matrixWord (normalized (localSyntax n (localForm k)))

def itemWord (k : HeadKind) (tag : Word) (n : Nat) : Item → Word
  | .tok t => [t]
  | .inherited => tag
  | .localExpr => localWord k n

def streamItems (k : HeadKind) (tag : Word) (n : Nat) : List Item → Word
  | [] => []
  | i::restItems => itemWord k tag n i ++ streamItems k tag n restItems

def equivalenceWord (a b : Word) : Word :=
  [.conj,.disj,.neg] ++ a ++ b ++ [.disj,.neg] ++ b ++ a

def headerWord (k : HeadKind) (tag : Word) (n : Nat) : Word :=
  let innerWord := localWord k n
  match k with
  | .negation => .conj :: equivalenceWord tag innerWord
  | .binary _ => .conj :: (equivalenceWord tag innerWord ++ [.conj])
  | .quant want => [.disj,.neg,.disj] ++ (if want then [.neg] else []) ++ tag ++ innerWord

theorem schedule_word (k : HeadKind) (tag : Word) (n : Nat) :
    streamItems k tag n (schedule k) = headerWord k tag n := by
  cases k with
  | negation => simp [schedule,streamItems,itemWord,headerWord,equivalenceWord,List.append_assoc]
  | binary op => simp [schedule,streamItems,itemWord,headerWord,equivalenceWord,List.append_assoc]
  | quant b => cases b <;> simp [schedule,streamItems,itemWord,headerWord]

def advance : TapeMachine.Program where
  states := 2
  start := 0
  transition q _ v := if q.val = 0 then .move 1 v .right .stay else .halt true

theorem advance_run (w : Word) (p x cap : Nat) (m : Memory) (fit : p+1 ≤ w.length+1) :
    Service advance w cap p x m (p+1) x m := by
  intro t pk low old
  have step : TapeMachine.tick advance w (atCell (.inl advance.start) p x t pk m) =
      atCell (.inl (1 : Fin 2)) (p+1) x (t+1) pk m := by
    let movedConfig (pos peak : Nat) (u : Memory) : TapeMachine.Config advance.states :=
      atCell (.inl (1 : Fin 2)) pos x (t+1) peak u
    change movedConfig (min (p+1) (w.length+1)) (max pk (x+1)) (SearchCounter.put m x (m x)) =
      movedConfig (p+1) pk m
    rw [min_eq_left fit, max_eq_left low, SearchCounter.put_read m x]
  refine ⟨2,pk,low,old,?_⟩
  rw [travel_two,step]; rfl

def unitProgram (k : HeadKind) : Item → TapeMachine.Program
  | .tok t => assemble [.token t]
  | .inherited => ChildReturn.writer
  | .localExpr => assemble (pattern (localForm k))

def emit (k : HeadKind) : List Item → TapeMachine.Program
  | [] => advance
  | i::restItems => sequence (unitProgram k i) (emit k restItems)

private theorem one_item (k : HeadKind) (i : Item) (ss : List Side) (post : Word)
    (x cap : Nat) (m : Memory) :
    let ts := headToken k :: post
    let w := before ss ++ ts
    let p := (before ss).length+1
    let bs := ScanWriter.bits (itemWord k (flagWord (resolve ss ts)) (suffixCount post) i)
    globalBound (x+bs.length) w.length ≤ cap →
    (∀ z, x ≤ z → z < globalBound (x+bs.length) w.length → m z=none) →
    Service (unitProgram k i) w cap p x m p (x+bs.length) (deposit m x bs) := by
  intro ts w p bs room clear
  have outRoom : x+bs.length+1 ≤ cap := by unfold globalBound at room; omega
  have vacancy (z : Nat) (lo : x ≤ z) (hi : z < x+bs.length) : m z=none :=
    clear z lo (by unfold globalBound; omega)
  cases i with
  | tok t =>
    exact template_run [.token t] (before ss) post (headToken k) x cap m
      (owner_active (localForm k) (polarity k)) outRoom vacancy
  | localExpr =>
    exact local_matrix_run (localForm k) (polarity k) (before ss) post x cap m outRoom vacancy
  | inherited =>
    have present : 0 < ts.length := Nat.zero_lt_succ _
    have small : localBound x (before ss).length w.length bs.length ≤ globalBound x w.length :=
      local_bound ss ts x present
    have bigger : globalBound x w.length ≤ globalBound (x+bs.length) w.length := by unfold globalBound; omega
    exact restored_at_cut ss ts x cap m present (small.trans (bigger.trans room))
      (fun z lo hi => clear z lo (lt_of_lt_of_le hi (small.trans bigger)))

theorem items_run (k : HeadKind) (items : List Item) (ss : List Side) (post : Word)
    (x cap : Nat) (m : Memory) :
    let ts := headToken k :: post
    let w := before ss ++ ts
    let p := (before ss).length+1
    let word := streamItems k (flagWord (resolve ss ts)) (suffixCount post) items
    let bs := ScanWriter.bits word
    globalBound (x+bs.length) w.length ≤ cap →
    (∀ z, x ≤ z → z < globalBound (x+bs.length) w.length → m z=none) →
    Service (emit k items) w cap p x m (p+1) (x+bs.length) (deposit m x bs) := by
  let ts := headToken k :: post
  let w := before ss ++ ts
  let p := (before ss).length+1
  let tag := flagWord (resolve ss ts)
  let n := suffixCount post
  have stepFit : p+1 ≤ w.length+1 := by
    change (before ss).length+1+1 ≤ (before ss ++ (headToken k :: post)).length+1
    simp only [List.length_append,List.length_cons]; omega
  induction items generalizing x m with
  | nil => intro _ _ _ _ _ _ _; exact advance_run w p x cap m stepFit
  | cons i restItems ih =>
    intro _ _ _ _ _ room clear
    let u := ScanWriter.bits (itemWord k tag n i)
    let v := ScanWriter.bits (streamItems k tag n restItems)
    have split : ScanWriter.bits (streamItems k tag n (i::restItems)) = u++v := ScanWriter.bits_append _ _
    change globalBound (x+(ScanWriter.bits (streamItems k tag n (i::restItems))).length) w.length ≤ cap at room
    change ∀ z, x ≤ z → z < globalBound (x+(ScanWriter.bits (streamItems k tag n (i::restItems))).length) w.length → m z=none at clear
    change Service (emit k (i::restItems)) w cap p x m (p+1) (x+(ScanWriter.bits (streamItems k tag n (i::restItems))).length)
      (deposit m x (ScanWriter.bits (streamItems k tag n (i::restItems))))
    rw [split,List.length_append,← Nat.add_assoc x u.length v.length] at room clear ⊢
    have small : globalBound (x+u.length) w.length ≤ globalBound (x+u.length+v.length) w.length := by
      unfold globalBound; omega
    have one := one_item k i ss post x cap m (small.trans room)
      (fun z lo hi => clear z lo (lt_of_lt_of_le hi small))
    have more := ih (x+u.length) (deposit m x u) room (by
      intro z lo hi
      exact (deposit_out m x z u (Or.inr lo)).trans (clear z (by omega) hi))
    rw [deposit_append]
    exact join_service (by omega : p ≤ w.length+1) one more

def observe (t : Tok) : TapeMachine.Program where
  states := 1
  start := 0
  transition _ sym _ := .halt (decide (sym = .token t))

private theorem observe_run (t : Tok) (w : Word) (p x cap : Nat) (m : Memory) :
    FrameStack.Route (observe t) w cap (.inl (observe t).start) p x m
      (.inr (decide (TapeMachine.scanInput w p = .token t))) p x m := by
  intro tm pk lo hi
  exact ⟨1,pk,lo,hi,by rw [travel_one]; rfl⟩

def refuse : TapeMachine.Program where
  states := 1
  start := 0
  transition _ _ _ := .halt false

def programFor (k : HeadKind) := emit k (schedule k)

def dispatch : List HeadKind → TapeMachine.Program
  | [] => refuse
  | k::ks => choose (observe (headToken k)) (programFor k) (dispatch ks)

def lookupHead (sym : TapeMachine.InputSymbol) : List HeadKind → Option HeadKind
  | [] => none
  | k::ks => if sym = .token (headToken k) then some k else lookupHead sym ks

def heads : List HeadKind := [.negation,.binary .conj,.binary .disj,.binary .imp,.binary .iff,.quant true,.quant false]
def writer := dispatch heads

theorem writer_states : writer.states = 3358 := rfl

theorem lookup_token (k : HeadKind) : lookupHead (.token (headToken k)) heads = some k := by
  cases k with
  | negation => rfl
  | binary op => cases op <;> rfl
  | quant want => cases want <;> rfl

theorem dispatch_run (ks : List HeadKind) (k : HeadKind) (w : Word) (p x cap dst y : Nat) (m u : Memory)
    (fit : p ≤ w.length+1) (hit : lookupHead (TapeMachine.scanInput w p) ks = some k)
    (body : Service (programFor k) w cap p x m dst y u) :
    Service (dispatch ks) w cap p x m dst y u := by
  induction ks with
  | nil => cases hit
  | cons first rest ih =>
    apply choose_run (observe (headToken first)) (programFor first) (dispatch rest) fit fit
      (observe_run (headToken first) w p x cap m)
    by_cases eqn : TapeMachine.scanInput w p = .token (headToken first)
    · have same : first = k := Option.some.inj (by simpa only [lookupHead,ite_eq_left eqn] using hit)
      subst k
      simpa [eqn] using body
    · have tailHit : lookupHead (TapeMachine.scanInput w p) rest = some k := by
        simpa only [lookupHead,ite_eq_right eqn] using hit
      simpa [eqn] using ih tailHit

def outputWord (k : HeadKind) (ss : List Side) (post : Word) : Word :=
  headerWord k (flagWord (resolve ss (headToken k::post))) (suffixCount post)

/-- Every supported token selects its own template in the same finite
control. The input head advances exactly once after the complete header. -/
theorem header_run (k : HeadKind) (ss : List Side) (post : Word) (x cap : Nat) (m : Memory) :
    let w := before ss ++ (headToken k :: post)
    let p := (before ss).length+1
    let bs := ScanWriter.bits (outputWord k ss post)
    globalBound (x+bs.length) w.length ≤ cap →
    (∀ z, x ≤ z → z < globalBound (x+bs.length) w.length → m z=none) →
    Service writer w cap p x m (p+1) (x+bs.length) (deposit m x bs) := by
  intro w p bs room clear
  have seen : TapeMachine.scanInput w p = .token (headToken k) :=
    (reads_segment [headToken k] post (before ss)).1
  have fit : p ≤ w.length+1 := by
    change (before ss).length+1 ≤ (before ss ++ (headToken k :: post)).length+1
    simp only [List.length_append,List.length_cons]; omega
  apply dispatch_run heads k w p x cap _ _ m _ fit (by rw [seen]; exact lookup_token k)
  have body : Service (programFor k) w cap p x m (p+1) (x+bs.length) (deposit m x bs) := by
    have spec := items_run k (schedule k) ss post x cap m
    dsimp only at spec
    rw [schedule_word] at spec
    exact spec room clear
  exact body

theorem write_at_occurrence {w : Word} {n : Nat} {f : Original.Syntax n} {ss : List Side} {tail : Word}
    (v : Visit w f ss tail) (k : HeadKind) (post : Word) (start cap : Nat) (m : Memory)
    (owner : Encoding.encodeFormula f ++ tail = headToken k :: post) :
    let p := (before ss).length+1
    let bs := ScanWriter.bits (outputWord k ss post)
    globalBound (start+bs.length) w.length ≤ cap →
    (∀ z, start ≤ z → z < globalBound (start+bs.length) w.length → m z=none) →
    Service writer w cap p start m (p+1) (start+bs.length) (deposit m start bs) := by
  rw [visit_split v,owner]
  exact header_run k ss post start cap m

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag.ChildReturn.ConstructorHeader
