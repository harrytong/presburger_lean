module

public import PresburgerSearchVariableAppend

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom

/-! Emit an arithmetic equality at its original position inside a closed
formula. All operands of the equality see the same rank row. Four writer
phases reread the current token while emitting its four bits. A variable
call returns to the operand loop on the tick which halts its callee. -/

def slotIndex : List Bool → Nat → Nat
  | [], _ => 0
  | false::xs, i => slotIndex xs i + 1
  | true::_, 0 => 0
  | true::xs, i+1 => slotIndex xs i + 1

theorem index_before (xs ys : List Bool) :
    slotIndex (xs++true::ys) (liveCount xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false =>
      change slotIndex (xs++true::ys) (0+liveCount xs)+1 = xs.length+1
      rw [Nat.zero_add,ih]
    | true =>
      change slotIndex (true::(xs++true::ys)) (1+liveCount xs) = xs.length+1
      rw [Nat.one_add]
      exact congrArg Nat.succ ih

theorem index_of_rank {xs : List Bool} {i j : Nat} (rank : AtRank xs i j) : slotIndex xs i = j := by
  obtain ⟨a,b,rfl,rfl,rfl⟩ := rank
  exact index_before a b

def termWord {n : Nat} (row : List Bool) : Term n → Word
  | .zero => [.zero]
  | .var i => .var :: Encoding.encodeIndex (slotIndex row i.val)
  | .succ a => .succ :: termWord row a
  | .add a b => .add :: (termWord row a ++ termWord row b)

theorem term_rename {n m : Nat} (row : List Bool) (f : Fin n → Fin m)
    (rep : Represents row f) (a : Term n) : termWord row a = Encoding.encodeTerm (Term.rename f a) := by
  induction a with
  | zero => rfl
  | var i =>
    change Encoding.Token.var :: Encoding.encodeIndex (slotIndex row i.val) = .var :: Encoding.encodeIndex (f i).val
    rw [index_of_rank (rep i)]
  | succ a ih => exact congrArg (List.cons Encoding.Token.succ) ih
  | add a b ha hb => simp only [termWord,Term.rename,Encoding.encodeTerm,ha,hb]

private theorem nil_of_zero {α : Type} (xs : List α) (h : xs.length = 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons v vs => simp at h

def Stable (w : Word) (row : List Bool) (start size : Nat) : Prop :=
  ∀ j, j < size → rowAt w (start+j) = row

/-- Moving the cut within an equality adds no binder or flag slots and
does not close an enclosing binder. -/
theorem atom_stable {n : Nat} (a b : Term n) (pre tail : Word) :
    let atom := Encoding.encodeFormula (.eq a b)
    let w := pre++(atom++tail)
    Stable w (rowAt w pre.length) pre.length atom.length := by
  let atom := Encoding.encodeFormula (.eq a b)
  change Stable (pre++(atom++tail)) (rowAt (pre++(atom++tail)) pre.length) pre.length atom.length
  intro j hj
  let mid := atom.take j
  let rest := atom.drop j
  have cut : mid++rest = atom := List.take_append_drop _ _
  have len : mid.length = j := by simp [mid,List.length_take,min_eq_left hj.le]
  have quiet : PrefixWriter.scan atom = [] := by
    change PrefixWriter.scan (.eq :: (Encoding.encodeTerm a ++ Encoding.encodeTerm b)) = []
    simp [PrefixWriter.scan,emitToken,PrefixWriter.scan_append,term_empty]
  have parts : PrefixWriter.scan mid ++ PrefixWriter.scan rest = [] := by
    rw [← PrefixWriter.scan_append,cut,quiet]
  have length0 := congrArg List.length parts
  simp only [List.length_append,List.length_nil] at length0
  have sm : PrefixWriter.scan mid = [] := nil_of_zero _ (by omega)
  have sr : PrefixWriter.scan rest = [] := nil_of_zero _ (by omega)
  have empty : earlier mid 0 = [] := nil_of_zero _ (by rw [earlier_length,sm]; rfl)
  have openCut : balance mid 0 = 0 := (formula_span (Original.Syntax.eq a b)).2 j hj
  have whole : pre++(atom++tail) = (pre++mid)++(rest++tail) := by
    calc
      _ = pre++((mid++rest)++tail) := congrArg (fun part => pre++(part++tail)) cut.symm
      _ = _ := by simp only [List.append_assoc]
  calc
    rowAt (pre++(atom++tail)) (pre.length+j) = cutRow (pre++mid) (rest++tail) := by
      rw [whole,← len,← List.length_append,row_at_cut]
    _ = cutRow pre (atom++tail) := by
      simp only [cutRow,later,PrefixWriter.scan_append,sr,quiet,List.nil_append,earlier_append,empty,openCut]
    _ = _ := (row_at_cut pre (atom++tail)).symm

def localState (q : Fin 5) : Fin (5+VariableAppend.writer.states) := writerState _ q
def callee (q : Fin VariableAppend.writer.states) : Fin (5+VariableAppend.writer.states) := simState 5 q
def resume : Bool → Sum (Fin (5+VariableAppend.writer.states)) Bool
  | true => .inl (localState 1)
  | false => .inr false

def digit (sym : TapeMachine.InputSymbol) (n : Nat) : Bool :=
  match sym with
  | .token u => (ComputabilityFoundation.tokenToFin u).val.testBit n
  | _ => false

def simple : TapeMachine.InputSymbol → Bool
  | .token .zero | .token .succ | .token .add => true
  | _ => false

def emit (r : Fin 5) (sym : TapeMachine.InputSymbol) (n : Nat) (motion : TapeMachine.Motion) :
    TapeMachine.Action (5+VariableAppend.writer.states) := .move (localState r) (some (digit sym n)) motion .right

def dispatch (q : Fin 5) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    TapeMachine.Action (5+VariableAppend.writer.states) :=
  match q.val with
  | 0 => if sym = .token .eq then emit 2 sym 0 .stay else .halt false
  | 1 => if sym = .token .var then .move (callee VariableAppend.writer.start) v .stay .stay
         else if simple sym then emit 2 sym 0 .stay else .halt true
  | 2 => emit 3 sym 1 .stay
  | 3 => emit 4 sym 2 .stay
  | _ => emit 1 sym 3 .right

def writer : TapeMachine.Program where
  states := 5+VariableAppend.writer.states
  start := localState 0
  transition q sym v :=
    if h : q.val < 5 then dispatch ⟨q.val,h⟩ sym v
    else
      let r : Fin VariableAppend.writer.states := ⟨q.val-5,by have bound := q.isLt; omega⟩
      branchAction callee resume v (VariableAppend.writer.transition r sym v)

theorem writer_states : writer.states = 94 := rfl

theorem local_rule (q : Fin 5) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    writer.transition (localState q) sym v = dispatch q sym v := by
  rcases q with ⟨j,h⟩
  simp only [writer,localState,writerState,dite_eq_left h]

theorem call_rule (q : Fin VariableAppend.writer.states) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    writer.transition (callee q) sym v = branchAction callee resume v (VariableAppend.writer.transition q sym v) := by
  have miss : ¬ (callee q).val < 5 := by change ¬ 5+q.val < 5; omega
  let r : Fin VariableAppend.writer.states := ⟨5+q.val-5,by have lim := q.isLt; omega⟩
  have same : r = q := Fin.ext (by change 5+q.val-5=q.val; omega)
  unfold writer
  dsimp only
  rw [dite_eq_right miss]
  change branchAction _ _ v (VariableAppend.writer.transition r sym v) = _
  rw [same]

abbrev Moving (w : Word) (cap : Nat) (q : Fin 5) (p x : Nat) (m : Memory) (r : Fin 5)
    (dst y : Nat) (u : Memory) :=
  FrameStack.Route writer w cap (.inl (localState q)) p x m (.inl (localState r)) dst y u

theorem local_move {w : Word} {cap : Nat} (q : Fin 5) (r : Fin writer.states) (p x dst y : Nat)
    (m : Memory) (v : Option Bool) (di dw : TapeMachine.Motion)
    (rule : dispatch q (TapeMachine.scanInput w p) (m x) = .move r v di dw)
    (ip : TapeMachine.shift p di = dst) (wp : TapeMachine.shift x dw = y)
    (fit : dst ≤ w.length+1) (space : y+1 ≤ cap) :
    FrameStack.Route writer w cap (.inl (localState q)) p x m (.inl r) dst y (SearchCounter.put m x v) := by
  intro t h room old
  refine ⟨1,max h (y+1),le_max_right _ _,max_le old space,?_⟩
  rw [travel_one]
  change TapeMachine.perform w _ (writer.transition (localState q) (TapeMachine.scanInput w p) (m x)) = _
  rw [local_rule,rule]
  change atCell _ (min (TapeMachine.shift p di) (w.length+1)) (TapeMachine.shift x dw)
    (t+1) (max h (TapeMachine.shift x dw+1)) (SearchCounter.put m x v) = _
  rw [ip,wp,min_eq_left fit]

theorem nibble_run {w : Word} {cap : Nat} (q : Fin 5) (tok : Tok) (p x : Nat) (m : Memory)
    (seen : TapeMachine.scanInput w p = .token tok)
    (front : ∀ v, dispatch q (.token tok) v = emit 2 (.token tok) 0 .stay)
    (fit : p+1 ≤ w.length+1) (space : x+5 ≤ cap) :
    Moving w cap q p x m 1 (p+1) (x+4) (deposit m x (ScanWriter.nibble tok)) := by
  let bit := fun n => some (digit (.token tok) n)
  let a := SearchCounter.put m x (bit 0)
  let b := SearchCounter.put a (x+1) (bit 1)
  let c := SearchCounter.put b (x+2) (bit 2)
  have s₀ := local_move (w:=w) (cap:=cap) q (localState 2) p x p (x+1) m (bit 0) .stay .right
    (by rw [seen]; exact front _) rfl rfl (by omega) (by omega)
  have s₁ := local_move (w:=w) (cap:=cap) 2 (localState 3) p (x+1) p (x+2) a (bit 1) .stay .right
    (by rw [seen]; rfl) rfl rfl (by omega) (by omega)
  have s₂ := local_move (w:=w) (cap:=cap) 3 (localState 4) p (x+2) p (x+3) b (bit 2) .stay .right
    (by rw [seen]; rfl) rfl rfl (by omega) (by omega)
  have s₃ := local_move (w:=w) (cap:=cap) 4 (localState 1) p (x+3) (p+1) (x+4) c (bit 3) .right .right
    (by rw [seen]; rfl) rfl rfl fit space
  exact FrameStack.follow s₀ (FrameStack.follow s₁ (FrameStack.follow s₂ s₃))

/-- A subcall may inherit a peak already reached while writing an earlier
piece. Offset the verified run to preserve that peak. -/
theorem larger_cap {p : TapeMachine.Program} {w : Word} {small cap ip x dst y : Nat} {m u : Memory}
    (room : x+1 ≤ small) (limit : small ≤ cap) (run : Service p w small ip x m dst y u) :
    Service p w cap ip x m dst y u := by
  intro tm pk old within
  obtain ⟨t,h,low,hi,body⟩ := run tm (x+1) le_rfl room
  let start := beginAt p ip x tm (x+1) m
  have raised : travelRun p w t (PrenexShape.offset 0 pk start) =
      PrenexShape.offset 0 pk (atCell (.inr true) dst y (tm+t) h u) := by
    rw [PrenexShape.offset_run]; exact congrArg (PrenexShape.offset 0 pk) body
  refine ⟨t,max pk h,low.trans (le_max_right _ _),max_le within (hi.trans limit),?_⟩
  simpa only [start,PrenexShape.offset,beginAt,atCell,Nat.zero_add,max_eq_left old] using raised

theorem variable_call {w : Word} {cap p x dst y : Nat} {m u : Memory}
    (seen : TapeMachine.scanInput w p = .token .var) (fit : p ≤ w.length+1) (room : x+1 ≤ cap)
    (service : Service VariableAppend.writer w cap p x m dst y u) :
    Moving w cap 1 p x m 1 dst y u := by
  have enter := local_move (w:=w) (cap:=cap) 1 (callee VariableAppend.writer.start) p x p x m (m x) .stay .stay
    (by rw [seen]; rfl) rfl rfl fit room
  rw [SearchCounter.put_read] at enter
  apply FrameStack.follow enter
  intro tm pk low old
  obtain ⟨t,h,lo,hi,run⟩ := service tm pk low old
  have lift := mapped_run VariableAppend.writer writer callee resume call_rule w t
    (beginAt VariableAppend.writer p x tm pk m) fit low (congrArg TapeMachine.Config.clock run)
  exact ⟨t,h,lo,hi,lift.trans (congrArg (mapped callee resume) run)⟩

/-- Contract for a contiguous source fragment. It leaves the dispatcher
live at the next original token and changes exactly the emitted bit range. -/
def Writes (formula : Original.Syntax 0) (row : List Bool) (q : Fin 5) (ins outs : Word) : Prop :=
  ∀ (pre tail : Word) (x cap : Nat) (m : Memory),
    Encoding.encodeFormula formula = pre++(ins++tail) → Stable (Encoding.encodeFormula formula) row pre.length ins.length →
    x+(ScanWriter.bits outs).length+10*(Encoding.encodeFormula formula).length+10 ≤ cap →
    (∀ z, x ≤ z → z ≤ cap → m z = none) →
    Moving (Encoding.encodeFormula formula) cap q (pre.length+1) x m 1 (pre.length+1+ins.length)
      (x+(ScanWriter.bits outs).length) (deposit m x (ScanWriter.bits outs))

theorem write_token (f : Original.Syntax 0) (row : List Bool) (q : Fin 5) (tok : Tok)
    (rule : ∀ v, dispatch q (.token tok) v = emit 2 (.token tok) 0 .stay) :
    Writes f row q [tok] [tok] := by
  intro pre tail x cap m src _ space _
  let w := Encoding.encodeFormula f
  have read : Reads (Encoding.encodeFormula f) (pre.length+1) [tok] := by
    rw [src]; exact reads_segment _ tail pre
  have wordBits : ScanWriter.bits [tok] = ScanWriter.nibble tok := by simp [ScanWriter.bits]
  have four : (ScanWriter.bits [tok]).length = 4 := ScanWriter.bits_length _
  rw [four, wordBits]
  exact nibble_run (w:=w) (cap:=cap) q tok (pre.length+1) x m read.1 rule read.2.1 (by omega)

theorem write_var (f : Original.Syntax 0) (row : List Bool) (i : Nat) :
    Writes f row 1 (.var::Encoding.encodeIndex i) (.var::Encoding.encodeIndex (slotIndex row i)) := by
  intro pre tail x cap m src stable space clear
  let w := Encoding.encodeFormula f
  let p := pre.length+1
  let lim := budget x p w.length
  have read : Reads w p (.var::Encoding.encodeIndex i) := by
    change Reads (Encoding.encodeFormula f) _ _
    rw [src]; exact reads_segment _ tail pre
  have fit : p ≤ w.length+1 := by have h := read.2.1; omega
  have bound : lim ≤ x+10*w.length+10 := budget_length w x p fit
  have ceiling : x+10*w.length+10 ≤ cap := by
    change x+_+10*w.length+10 ≤ cap at space
    omega
  have enough : x+1 ≤ lim := by dsimp [lim,budget,guardPos]; omega
  obtain ⟨j,rank,body⟩ := append_variable f pre tail i x m src (fun z a b => clear z a (b.trans (bound.trans ceiling)))
  have eqRow : rowAt w pre.length = row := by
    have h := stable 0 (by simp)
    simpa only [Nat.add_zero] using h
  change AtRank (rowAt w pre.length) i j at rank
  rw [eqRow] at rank
  have eqj := index_of_rank rank
  subst j
  have run := variable_call read.1 fit (enough.trans (bound.trans ceiling))
    (larger_cap enough (bound.trans ceiling) body)
  have stop : pre.length+1+(.var::Encoding.encodeIndex i).length = pre.length+1+1+i+1 := by
    rw [List.length_cons,index_size]; omega
  simpa only [stop,variableBits] using run

theorem write_join (f : Original.Syntax 0) (row : List Bool) (q : Fin 5) (a b u v : Word)
    (left : Writes f row q a u) (right : Writes f row 1 b v) : Writes f row q (a++b) (u++v) := by
  intro pre tail x cap m src stable space clear
  let w := Encoding.encodeFormula f
  let k := (ScanWriter.bits u).length
  let n := (ScanWriter.bits v).length
  let mem := deposit m x (ScanWriter.bits u)
  have output : (ScanWriter.bits (u++v)).length = k+n := by rw [ScanWriter.bits_append,List.length_append]
  have full : x+(k+n)+10*w.length+10 ≤ cap := by simpa only [output] using space
  have leftStable : Stable w row pre.length a.length := by
    intro j hj
    exact stable j (by rw [List.length_append]; omega)
  have rightStable : Stable w row (pre++a).length b.length := by
    intro j hj
    have h := stable (a.length+j) (by rw [List.length_append]; omega)
    simpa only [List.length_append,Nat.add_assoc] using h
  have l := left pre (b++tail) x cap m (by simpa only [List.append_assoc] using src)
    leftStable (by change x+k+10*w.length+10 ≤ cap; omega) clear
  have r := right (pre++a) tail (x+k) cap mem (by simpa only [List.append_assoc] using src)
    rightStable (by change x+k+n+10*w.length+10 ≤ cap; omega) (by
      intro z lo hi
      exact (deposit_out m x z _ (Or.inr lo)).trans (clear z (by omega) hi))
  have mid : (pre++a).length+1 = pre.length+1+a.length := by rw [List.length_append]; omega
  rw [mid] at r
  have joined := FrameStack.follow l r
  have ip : pre.length+1+a.length+b.length = pre.length+1+(a++b).length := by rw [List.length_append]; omega
  have xp : x+k+n = x+(k+n) := by omega
  change Moving w cap q _ x m 1 (pre.length+1+a.length+b.length) (x+k+n)
    (deposit (deposit m x (ScanWriter.bits u)) (x+k) (ScanWriter.bits v)) at joined
  rw [ip,xp] at joined
  simpa only [output,ScanWriter.bits_append,deposit_append,List.length_append,k,n] using joined

theorem term_run (f : Original.Syntax 0) (row : List Bool) {n : Nat} (a : Term n) :
    Writes f row 1 (Encoding.encodeTerm a) (termWord row a) := by
  induction a with
  | zero => exact write_token f row 1 .zero (by intro v; rfl)
  | var i => exact write_var f row i.val
  | succ a ih =>
    exact write_join f row 1 [.succ] _ [.succ] _ (write_token f row 1 .succ (by intro v; rfl)) ih
  | add a b ha hb =>
    exact write_join f row 1 [.add] _ [.add] _ (write_token f row 1 .add (by intro v; rfl))
      (write_join f row 1 _ _ _ _ ha hb)

def atomWord {n : Nat} (row : List Bool) (a b : Term n) : Word :=
  .eq :: (termWord row a ++ termWord row b)

theorem equality_run (f : Original.Syntax 0) {n : Nat} (a b : Term n) (pre tail : Word)
    (x cap : Nat) (m : Memory) (src : Encoding.encodeFormula f = pre++(Encoding.encodeFormula (.eq a b)++tail)) :
    let w := Encoding.encodeFormula f
    let ins := Encoding.encodeFormula (.eq a b)
    let outs := atomWord (rowAt w pre.length) a b
    x+(ScanWriter.bits outs).length+10*w.length+10 ≤ cap →
    (∀ z, x ≤ z → z ≤ cap → m z = none) →
    Moving w cap 0 (pre.length+1) x m 1 (pre.length+1+ins.length) (x+(ScanWriter.bits outs).length)
      (deposit m x (ScanWriter.bits outs)) := by
  let w := Encoding.encodeFormula f
  let row := rowAt w pre.length
  have h : Writes f row 0 (Encoding.encodeFormula (.eq a b)) (atomWord row a b) :=
    write_join f row 0 [.eq] _ [.eq] _ (write_token f row 0 .eq (by intro v; rfl))
      (write_join f row 1 _ _ _ _ (term_run f row a) (term_run f row b))
  have stable : Stable w row pre.length (Encoding.encodeFormula (.eq a b)).length := by
    change Stable (Encoding.encodeFormula f) (rowAt (Encoding.encodeFormula f) pre.length) _ _
    rw [src]; exact atom_stable a b pre tail
  exact h pre tail x cap m src stable

def boundary (sym : TapeMachine.InputSymbol) : Bool :=
  !(decide (sym = .token .var) || simple sym)

theorem finish_atom {w : Word} {cap pos x : Nat} (m : Memory)
    (stop : boundary (TapeMachine.scanInput w pos) = true) :
    FrameStack.Route writer w cap (.inl (localState 1)) pos x m (.inr true) pos x m := by
  intro tm pk room old
  refine ⟨1,pk,room,old,?_⟩
  rw [travel_one]
  change TapeMachine.perform w _ (writer.transition (localState 1) (TapeMachine.scanInput w pos) (m x)) = _
  have halt : ∀ (sym : TapeMachine.InputSymbol) (v : Option Bool), boundary sym = true →
      dispatch 1 sym v = .halt true := by
    intro sym v ok
    cases sym with
    | leftEnd => rfl
    | rightEnd => rfl
    | token tok => cases tok <;> first | rfl | cases ok
  rw [local_rule,halt _ _ stop]; rfl

theorem append_atom (f : Original.Syntax 0) {n : Nat} (a b : Term n) (pre tail : Word)
    (x cap : Nat) (m : Memory) (src : Encoding.encodeFormula f = pre++(Encoding.encodeFormula (.eq a b)++tail)) :
    let w := Encoding.encodeFormula f
    let ins := Encoding.encodeFormula (.eq a b)
    let out := atomWord (rowAt w pre.length) a b
    let dst := pre.length+1+ins.length
    boundary (TapeMachine.scanInput w dst) = true →
    x+(ScanWriter.bits out).length+10*w.length+10 ≤ cap →
    (∀ z, x ≤ z → z ≤ cap → m z = none) →
    Service writer w cap (pre.length+1) x m dst (x+(ScanWriter.bits out).length) (deposit m x (ScanWriter.bits out)) := by
  dsimp only
  intro stop space clear
  exact FrameStack.follow (equality_run f a b pre tail x cap m src space clear) (finish_atom _ stop)

theorem slot_bound (row : List Bool) (i : Nat) : slotIndex row i ≤ row.length := by
  induction row generalizing i with
  | nil => exact le_rfl
  | cons b xs ih =>
    cases b with
    | false => exact Nat.succ_le_succ (ih i)
    | true =>
      cases i with
      | zero => exact Nat.zero_le _
      | succ j => exact Nat.succ_le_succ (ih j)

theorem term_size {n : Nat} (row : List Bool) (a : Term n) :
    (termWord row a).length ≤ (row.length+2)*(Encoding.encodeTerm a).length := by
  induction a with
  | zero => change 1 ≤ (row.length+2)*1; rw [Nat.mul_one]; omega
  | var i =>
    have h := slot_bound row i.val
    have positive : 1 ≤ (Encoding.encodeTerm (Term.var i)).length := by
      change 1 ≤ (Encoding.encodeIndex i.val).length+1; omega
    have m := Nat.mul_le_mul_left (row.length+2) positive
    change (Encoding.encodeIndex (slotIndex row i.val)).length+1 ≤ _
    rw [index_size]; simp only [Nat.mul_one] at m; omega
  | succ a ih =>
    simp only [termWord,Encoding.encodeTerm,List.length_cons,Nat.mul_succ]
    omega
  | add a b ha hb =>
    simp only [termWord,Encoding.encodeTerm,List.length_cons,List.length_append,Nat.mul_succ,Nat.mul_add]
    omega

theorem atom_size {n : Nat} (row : List Bool) (a b : Term n) :
    (atomWord row a b).length ≤ (row.length+2)*(Encoding.encodeFormula (.eq a b)).length := by
  have ha := term_size row a
  have hb := term_size row b
  simp only [atomWord,Encoding.encodeFormula,List.length_cons,List.length_append,Nat.mul_succ,Nat.mul_add]
  omega

theorem atom_rename {n k : Nat} (row : List Bool) (f : Fin n → Fin k) (rep : Represents row f)
    (a b : Term n) :
    atomWord row a b = Encoding.encodeFormula (.eq (Term.rename f a) (Term.rename f b)) := by
  simp only [atomWord,Encoding.encodeFormula,term_rename row f rep]

/-- A single bound using only the entry address and original source length. -/
def atomBudget (x L : Nat) := x+4*((2*L+3)*L)+10*L+10

theorem bounded_atom (f : Original.Syntax 0) {n : Nat} (a b : Term n) (pre tail : Word)
    (x : Nat) (m : Memory) (src : Encoding.encodeFormula f = pre++(Encoding.encodeFormula (.eq a b)++tail)) :
    let w := Encoding.encodeFormula f
    let ins := Encoding.encodeFormula (.eq a b)
    let out := atomWord (rowAt w pre.length) a b
    let dst := pre.length+1+ins.length
    let cap := atomBudget x w.length
    boundary (TapeMachine.scanInput w dst) = true →
    (∀ z, x ≤ z → z ≤ cap → m z = none) →
    Service writer w cap (pre.length+1) x m dst (x+(ScanWriter.bits out).length) (deposit m x (ScanWriter.bits out)) := by
  dsimp only
  intro stop clear
  refine append_atom f a b pre tail x _ m src stop ?_ clear
  let w := Encoding.encodeFormula f
  let row := rowAt w pre.length
  let ins := Encoding.encodeFormula (.eq a b)
  have count : row.length = (PrefixWriter.scan w).length+1 := by
    change (rowAt (Encoding.encodeFormula f) pre.length).length = (PrefixWriter.scan (Encoding.encodeFormula f)).length+1
    rw [src,row_at_cut,cut_length]; rfl
  have rows : row.length+2 ≤ 2*w.length+3 := by have h := PrefixWriter.scan_length w; omega
  have sub : ins.length ≤ w.length := by
    change (Encoding.encodeFormula (.eq a b)).length ≤ (Encoding.encodeFormula f).length
    rw [src]; simp only [List.length_append]; omega
  have sz := (atom_size row a b).trans (Nat.mul_le_mul rows sub)
  have bound := Nat.mul_le_mul_left 4 sz
  change x+(ScanWriter.bits (atomWord row a b)).length+10*w.length+10 ≤ atomBudget x w.length
  rw [ScanWriter.bits_length]
  unfold atomBudget
  omega
def nextFormula : Word → Bool
  | [] => true
  | tok::_ => boundary (.token tok)

theorem next_encoded {n : Nat} (f : Original.Syntax n) (tail : Word) :
    nextFormula (Encoding.encodeFormula f++tail) = true := by cases f <;> rfl

theorem boundary_at_cut (pre tail : Word) (ok : nextFormula tail = true) :
    boundary (TapeMachine.scanInput (pre++tail) (pre.length+1)) = true := by
  cases tail with
  | nil => simp [TapeMachine.scanInput,boundary,simple]
  | cons t ts =>
    have read := reads_segment [t] ts pre
    have atHead : TapeMachine.scanInput (pre++(t::ts)) (pre.length+1) = .token t := read.1
    rw [atHead]; exact ok

/-- Visit each syntactic equality with its actual input prefix and suffix. -/
def AtAtoms (P : ∀ n : Nat, Term n → Term n → Word → Word → Prop) :
    {n : Nat} → Original.Syntax n → Word → Word → Prop
  | n, .eq a b, pre, tail => P n a b pre tail
  | _, .neg f, pre, tail => AtAtoms P f (pre++[.neg]) tail
  | _, .ex f, pre, tail => AtAtoms P f (pre++[.ex]) tail
  | _, .all f, pre, tail => AtAtoms P f (pre++[.all]) tail
  | _, .conj a b, pre, tail =>
    AtAtoms P a (pre++[.conj]) (Encoding.encodeFormula b++tail) ∧
    AtAtoms P b (pre++(.conj::Encoding.encodeFormula a)) tail
  | _, .disj a b, pre, tail =>
    AtAtoms P a (pre++[.disj]) (Encoding.encodeFormula b++tail) ∧
    AtAtoms P b (pre++(.disj::Encoding.encodeFormula a)) tail
  | _, .imp a b, pre, tail =>
    AtAtoms P a (pre++[.imp]) (Encoding.encodeFormula b++tail) ∧
    AtAtoms P b (pre++(.imp::Encoding.encodeFormula a)) tail
  | _, .iff a b, pre, tail =>
    AtAtoms P a (pre++[.iff]) (Encoding.encodeFormula b++tail) ∧
    AtAtoms P b (pre++(.iff::Encoding.encodeFormula a)) tail

theorem visit_atoms (P : ∀ n : Nat, Term n → Term n → Word → Word → Prop) (w : Word)
    (visit : ∀ n (a b : Term n) pre tail, w = pre++(Encoding.encodeFormula (.eq a b)++tail) →
      nextFormula tail = true → P n a b pre tail)
    {n : Nat} (f : Original.Syntax n) (pre tail : Word)
    (src : w = pre++(Encoding.encodeFormula f++tail)) (next : nextFormula tail = true) :
    AtAtoms P f pre tail := by
  induction f generalizing pre tail with
  | eq a b => exact visit _ a b pre tail src next
  | neg a ih =>
    refine ih _ _ ?_ next
    simpa only [Encoding.encodeFormula,List.append_assoc,List.cons_append,List.nil_append] using src
  | ex a ih =>
    refine ih _ _ ?_ next
    simpa only [Encoding.encodeFormula,List.append_assoc,List.cons_append,List.nil_append] using src
  | all a ih =>
    refine ih _ _ ?_ next
    simpa only [Encoding.encodeFormula,List.append_assoc,List.cons_append,List.nil_append] using src
  | conj a b ha hb =>
    constructor
    · refine ha _ _ ?_ (next_encoded b tail)
      simpa only [Encoding.encodeFormula,List.append_assoc,List.cons_append,List.nil_append] using src
    · refine hb _ _ ?_ next
      simpa only [Encoding.encodeFormula,List.append_assoc,List.cons_append,List.nil_append] using src
  | disj a b ha hb =>
    constructor
    · refine ha _ _ ?_ (next_encoded b tail)
      simpa only [Encoding.encodeFormula,List.append_assoc,List.cons_append,List.nil_append] using src
    · refine hb _ _ ?_ next
      simpa only [Encoding.encodeFormula,List.append_assoc,List.cons_append,List.nil_append] using src
  | imp a b ha hb =>
    constructor
    · refine ha _ _ ?_ (next_encoded b tail)
      simpa only [Encoding.encodeFormula,List.append_assoc,List.cons_append,List.nil_append] using src
    · refine hb _ _ ?_ next
      simpa only [Encoding.encodeFormula,List.append_assoc,List.cons_append,List.nil_append] using src
  | iff a b ha hb =>
    constructor
    · refine ha _ _ ?_ (next_encoded b tail)
      simpa only [Encoding.encodeFormula,List.append_assoc,List.cons_append,List.nil_append] using src
    · refine hb _ _ ?_ next
      simpa only [Encoding.encodeFormula,List.append_assoc,List.cons_append,List.nil_append] using src

/-- Every equality occurrence of a closed formula has the physical service
contract, including occurrences immediately followed by a sibling formula. -/
def AtomService (w : Word) (n : Nat) (a b : Term n) (pre _tail : Word) : Prop :=
  let out := ScanWriter.bits (atomWord (rowAt w pre.length) a b)
  let dst := pre.length+1+(Encoding.encodeFormula (.eq a b)).length
  ∀ x (m : Memory), (∀ z, x ≤ z → z ≤ atomBudget x w.length → m z = none) →
    Service writer w (atomBudget x w.length) (pre.length+1) x m dst (x+out.length) (deposit m x out)

theorem all_atoms (f : Original.Syntax 0) :
    AtAtoms (AtomService (Encoding.encodeFormula f)) f [] [] := by
  refine visit_atoms _ (Encoding.encodeFormula f) ?_ f [] [] (by simp) rfl
  intro n a b pre tail src next
  dsimp only [AtomService]
  intro x m clear
  refine bounded_atom f a b pre tail x m src ?_ clear
  let code := Encoding.encodeFormula (.eq a b)
  have word : Encoding.encodeFormula f = (pre++code)++tail := by simpa only [List.append_assoc] using src
  have pos : pre.length+1+code.length = (pre++code).length+1 := by rw [List.length_append]; omega
  change boundary (TapeMachine.scanInput (Encoding.encodeFormula f) (pre.length+1+code.length)) = true
  rw [word,pos]; exact boundary_at_cut _ _ next

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom
