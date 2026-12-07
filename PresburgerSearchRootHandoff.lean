module

public import PresburgerSearchGeometricLayout

/-! Physically link geometric initialization to the truth search for closed prenex inputs. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff

/-- Scan to the matrix, then move left by one input binder and one work
field in each iteration. The left endmarker identifies the root. -/
def handoff : TapeMachine.Program where
  states := 5
  start := 0
  transition q sym v :=
    match q.val with
    | 0 => .move 1 v .right .stay
    | 1 => if isBinder sym then .move 1 v .right .stay else .move 2 v .left .stay
    | 2 => if sym = .leftEnd then .move 4 v .right .stay else .move 3 v .left .left
    | 3 => if v.isSome then .move 3 v .stay .left else .move 2 v .stay .stay
    | _ => .halt true

def searchPhase := sequence handoff UniformPrefix.machine
def prenexMachine := sequence initializer searchPhase

/-- A successful setup can be followed by a computation returning either verdict. -/
theorem link_verdict (a b : TapeMachine.Program) (w : TapeMachine.Word)
    {p x tm pk mid y h dst z high ta tb : Nat} {m u v : Memory} {answer : Bool}
    (fit : p ≤ w.length+1) (room : x+1 ≤ pk)
    (setup : travelRun a w ta (beginAt a p x tm pk m) =
      atCell (.inr true) mid y (tm+ta) h u)
    (result : travelRun b w tb (beginAt b mid y (tm+ta) h u) =
      atCell (.inr answer) dst z ((tm+ta)+tb) high v) :
    travelRun (sequence a b) w (ta+tb) (beginAt (sequence a b) p x tm pk m) =
      atCell (.inr answer) dst z (tm+(ta+tb)) high v := by
  have run := timed_handoff a b w p x tm pk mid y h ta tb m u true fit room setup
  rw [result] at run
  rw [← Nat.add_assoc tm ta tb]
  exact run

theorem move_step (w : TapeMachine.Word) (m : Memory) (q r : Fin 5)
    (pos x dst y cap : Nat) (di dw : TapeMachine.Motion)
    (rule : handoff.transition q (TapeMachine.scanInput w pos) (m x) = .move r (m x) di dw)
    (ip : TapeMachine.shift pos di=dst) (wp : TapeMachine.shift x dw=y)
    (fit : dst ≤ w.length+1) (space : y+1 ≤ cap) :
    Route handoff w cap (.inl q) pos x m (.inl r) dst y m := by
  intro tm pk home old
  refine ⟨1,max pk (y+1),le_max_right _ _,max_le old space,?_⟩
  let start : TapeMachine.Config handoff.states := atCell (.inl q) pos x tm pk m
  have move : travelRun handoff w 1 start =
      TapeMachine.perform w start (.move r (m x) di dw) :=
    congrArg (TapeMachine.perform w start) rule
  have posEq : min (TapeMachine.shift pos di) (w.length+1) = dst :=
    (congrArg (fun i : Nat => min i (w.length+1)) ip).trans (min_eq_left fit)
  refine move.trans ?_
  change atCell (n:=handoff.states) (.inl r) (min (TapeMachine.shift pos di) (w.length+1))
      (TapeMachine.shift x dw) (tm+1) (max pk (TapeMachine.shift x dw+1)) (SearchCounter.put m x (m x)) =
    atCell (n:=handoff.states) (.inl r) dst y (tm+1) (max pk (y+1)) m
  rw [posEq,wp,SearchCounter.put_read m x]

theorem pass_binder (w : TapeMachine.Word) (pos x cap : Nat) (m : Memory) (want : Bool)
    (seen : TapeMachine.scanInput w pos=.token (binderToken want)) (fit : pos+1 ≤ w.length+1)
    (space : x+1 ≤ cap) : Route handoff w cap (.inl (1 : Fin 5)) pos x m (.inl (1 : Fin 5)) (pos+1) x m := by
  refine move_step w m 1 1 pos x (pos+1) x cap .right .stay ?_ rfl rfl fit space
  rw [seen]
  cases want <;> rfl

theorem turn_at_matrix {r n : Nat} (t : Suffix r n) (w : TapeMachine.Word) (x cap : Nat) (m : Memory)
    (space : x+1 ≤ cap) : ∀ p, p+1 ≤ w.length+1 → Reads w (p+1) (stream t) →
    Route handoff w cap (.inl (1 : Fin 5)) (p+1) x m (.inl (2 : Fin 5)) (p+r) x m := by
  induction t with
  | matrix tree =>
    intro p fit rr
    have endScan := matrix_head w (p+1) tree rr
    refine move_step w m 1 2 (p+1) x p x cap .left .stay ?_ rfl rfl (by omega) space
    change (if isBinder (TapeMachine.scanInput w (p+1)) then
      TapeMachine.Action.move (1 : Fin 5) (m x) .right .stay else .move 2 (m x) .left .stay)=_
    rw [endScan]; rfl
  | @more r n want rest ih =>
    intro p _ rr
    have first := pass_binder w (p+1) x cap m want rr.1 rr.2.1 space
    have more := ih (p+1) rr.2.1 rr.2.2
    simpa only [show p+1+r=p+(r+1) by omega] using follow first more

theorem cross_field (w : TapeMachine.Word) (p g k cap : Nat) (m : Memory)
    (fit : p ≤ w.length+1) (space : g+k+1 ≤ cap) (gate : m g=none)
    (field : SearchCounter.Field m (g+1) (List.replicate k false)) :
    Route handoff w cap (.inl (2 : Fin 5)) (p+1) (g+k+1) m (.inl (2 : Fin 5)) p g m := by
  have away : TapeMachine.scanInput w (p+1) ≠ .leftEnd := by
    change (match w[p]? with
      | some t => TapeMachine.InputSymbol.token t | none => .rightEnd) ≠ _
    cases h : w[p]? <;> intro he <;> cases he
  have enter := move_step w m 2 3 (p+1) (g+k+1) p (g+k) cap .left .left
    (by
      change (if TapeMachine.scanInput w (p+1) = .leftEnd then
          TapeMachine.Action.move (4 : Fin 5) (m (g+k+1)) .right .stay else
          .move 3 (m (g+k+1)) .left .left)=_
      exact ite_eq_right away) rfl rfl fit space
  have digits := sweepBack (p:=handoff) (w:=w) (pos:=p) (cap:=cap) fit (3 : Fin 5) g (g+k) m
    (by omega) space (by
      intro i lo hi
      obtain ⟨b,hb⟩ := inside field i (by omega) (by simp only [List.length_replicate]; omega)
      rw [hb]; rfl)
  have resume := move_step w m 3 2 p g p g cap .stay .stay (by rw [gate]; rfl)
    rfl rfl fit (by omega)
  exact follow enter (follow (show Route handoff w cap (.inl (3 : Fin 5)) p (g+k) m (.inl (3 : Fin 5)) p g m from digits) resume)

theorem retrace_fields (d : Nat) (w : TapeMachine.Word) (m : Memory) (cap : Nat) :
    ∀ a g k, a+d ≤ w.length → SearchStack.Stack m d g k → stackPeak d g k ≤ cap →
    Route handoff w cap (.inl (2 : Fin 5)) (a+d) (lastGuard d g k) m (.inl (2 : Fin 5)) a g m := by
  induction d with
  | zero => intro a g k _ _ _ tm pk home old; exact ⟨0,pk,home,old,rfl⟩
  | succ d ih =>
    intro a g k fit st space
    have inner := ih (a+1) (g+k+1) (2*k) (by omega) st.2 space
    have outer := cross_field w a g k cap m (by omega) ((peak_room (d+1) g k).trans space) st.1.1 st.1.2
    simpa only [lastGuard,show a+1+d=a+(d+1) by omega] using follow inner outer

theorem suffix_length {r n : Nat} (t : Suffix r n) : r ≤ (stream t).length := by
  induction t with
  | matrix tree => exact Nat.zero_le _
  | more want rest ih => exact Nat.succ_le_succ ih

theorem transport {r : Nat} (t : Suffix r 1) (want : Bool) (w : TapeMachine.Word)
    (g W cap : Nat) (m : Memory) (read : Reads w 1 (binderToken want :: stream t))
    (fit : r+1 ≤ w.length) (st : SearchStack.Stack m (r+1) g W) (space : stackPeak (r+1) g W ≤ cap) :
    Segment handoff w cap 0 (lastGuard (r+1) g W) m 1 g m := by
  let c := lastGuard (r+1) g W
  have edge := last_edge (r+1) g W
  have croom : c+1 ≤ cap := by dsimp only [c]; omega
  have groom := (peak_room (r+1) g W).trans space
  have start := move_step w m 0 1 0 c 1 c cap .right .stay rfl rfl rfl (by omega) croom
  have pass := pass_binder w 1 c cap m want read.1 read.2.1 croom
  have turn := turn_at_matrix t w c cap m croom 1 read.2.1 read.2.2
  rw [show 1+r=r+1 by omega] at turn
  have back := retrace_fields (r+1) w m cap 0 g W (by simpa using fit) st space
  rw [Nat.zero_add] at back
  have root := move_step w m 2 4 0 g 1 g cap .right .stay rfl rfl rfl (by omega) (by omega)
  have stop : Route handoff w cap (.inl (4 : Fin 5)) 1 g m (.inr true) 1 g m :=
    haltStep (p:=handoff) (w:=w) (pos:=1) (cap:=cap) (4 : Fin 5) g m rfl
  exact follow start (follow pass (follow turn (follow back (follow root stop))))

/-- Relate the suffix-indexed search interface to the initializer's list of
polarities and its scoped matrix. The alignment equality only transports the
number of variables in scope. -/
theorem split_prefix {r n : Nat} (t : Suffix r n) :
    ∀ (pre : List Bool) (last : Bool), n=pre.length+1 →
    ∃ (before : List Bool) (finalBinder : Bool) (matrix : Tree (before.length+1)),
      before.length=pre.length+r ∧
      pre.map binderToken ++ (binderToken last :: stream t) =
        before.map binderToken ++ (binderToken finalBinder :: tokens matrix) ∧
      depth matrix=matrixDepth t := by
  induction t with
  | @matrix n tree =>
    intro pre last arity
    subst n
    exact ⟨pre,last,tree,rfl,rfl,rfl⟩
  | @more r n want rest ih =>
    intro pre last arity
    obtain ⟨bs,b,tree,hlen,eqn,height⟩ := ih (pre++[last]) want (by simp [arity])
    refine ⟨bs,b,tree,?_,?_,height⟩
    · simp only [List.length_append,List.length_cons,List.length_nil] at hlen
      omega
    · simpa only [stream,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.cons_append,List.nil_append] using eqn

theorem matrix_depth_length {n : Nat} (tree : Tree n) : depth tree ≤ (tokens tree).length := by
  induction tree with
  | atom a b => exact Nat.zero_le _
  | neg a ih => exact Nat.succ_le_succ ih
  | binary op a b ia ib =>
    simp only [depth,tokens,List.length_cons,List.length_append]
    omega

def inputWord {r : Nat} (want : Bool) (t : Suffix r 1) := binderToken want :: stream t

theorem encoded_input {r : Nat} (want : Bool) (t : Suffix r 1) :
    Encoding.encodeFormula (bindSyntax want (syntaxOf t))=inputWord want t := by
  cases want <;> exact congrArg (List.cons _) (encoded_stream t)

/-- Full machine execution on a complete valid closed input with a nonempty
prenex prefix. Its finite control is independent of both syntax depths. -/
theorem from_blank_truth {r : Nat} (want : Bool) (t : Suffix r 1) :
    let w := inputWord want t
    let L := w.length
    ∃ time peak ans, peak ≤ 5*2^(2^(2*L+8))+3*L+4 ∧
      TapeMachine.Halts prenexMachine w ans time peak ∧
      (ans=true ↔ Original.eval (bindSyntax want (syntaxOf t)) emptyEnv) := by
  let w := inputWord want t
  let L := w.length
  let g := rootGuard L
  let W := fieldWidth L
  let B := r+1
  let c := lastGuard B g W
  let k := W*2^B
  let s := marker 4 c k
  let cap := s+2+3*matrixDepth t
  have size : (stream t).length+1=L := rfl
  have read : Reads w 1 (binderToken want :: stream t) := by
    have segment : Reads (w ++ []) 1 w := reads_segment w [] []
    rw [List.append_nil] at segment
    exact segment
  have count := suffix_length t
  have fit : B ≤ L := by dsimp only [B]; omega
  obtain ⟨pre,b,tree,hlen,word,height⟩ := split_prefix t [] want rfl
  have wordEq : pre.map binderToken ++ (binderToken b :: tokens tree)=w := word.symm
  have prefixLen : pre.length+1=B := by simp only [List.length_nil,Nat.zero_add] at hlen; dsimp only [B]; omega
  have treeFits : matrixDepth t ≤ L := by
    have len := congrArg List.length wordEq
    simp only [List.length_append,List.length_map,List.length_cons] at len
    have small := matrix_depth_length tree
    change matrixDepth t ≤ w.length
    omega
  have prep := from_blank pre b tree
  dsimp only at prep
  rw [wordEq,height,prefixLen] at prep
  obtain ⟨a,h,m,small,st,area,initialized⟩ := prep
  have init : travelRun initializer w a (beginAt initializer 0 0 0 1 (fun _ => none)) =
      atCell (.inr true) 0 c (0+a) h m := by
    change travelRun initializer w a (TapeMachine.initial initializer)=_
    rw [initial_run,Nat.zero_add]
    exact initialized
  have home := run_room initializer w a (beginAt initializer 0 0 0 1 (fun _ => none)) (le_refl 1)
  rw [init] at home
  have lo : c+1 ≤ h := home
  have up : h ≤ s+1 := small
  have old : h ≤ cap := by dsimp only [cap]; omega
  have bottom := marker_lower 4 c k
  have edge : stackPeak B g W=c+k+1 := last_edge _ _ _
  have budget : stackPeak B g W ≤ cap := by
    change c+1+k+2 ≤ s at bottom
    dsimp only [cap]
    omega
  obtain ⟨btime,hb,rootRoom,rootBound,route⟩ :=
    transport t want w g W cap m read fit st budget (0+a) h lo old
  obtain ⟨d,z,u,ans,bound,_,search,truth⟩ :=
    search_at_root t want w m g s cap ((0+a)+btime) hb read size.le rootRoom rootBound st area
  have more := link_verdict (answer:=ans) handoff UniformPrefix.machine w (Nat.zero_le _) lo route search
  have linked := link_verdict (answer:=ans) initializer searchPhase w (Nat.zero_le _) (le_refl 1) init more
  change travelRun prenexMachine w (a+(btime+d)) (TapeMachine.initial prenexMachine)=_ at linked
  rw [initial_run,Nat.zero_add] at linked
  have tower : s+1 ≤ 5*2^(2^(2*L+8))+3 := preparation_space L B fit
  refine ⟨a+(btime+d),z,ans,?_,?_,truth⟩
  · change z ≤ 5*2^(2^(2*L+8))+3*L+4
    dsimp only [cap] at bound
    omega
  · change TapeMachine.Halts prenexMachine w ans (a+(btime+d)) z
    unfold TapeMachine.Halts
    rw [linked]
    exact ⟨rfl,rfl,rfl⟩

theorem encoded_prenex {r : Nat} (want : Bool) (t : Suffix r 1) :
    let A := bindSyntax want (syntaxOf t)
    let w := Encoding.encodeFormula A
    ∃ time peak ans, TapeMachine.Halts prenexMachine w ans time peak ∧
      (ans=true ↔ Original.eval A emptyEnv) ∧
      peak ≤ 5*2^(2^(2*w.length+8))+3*w.length+4 := by
  dsimp only
  rw [encoded_input]
  obtain ⟨time,peak,ans,space,run,truth⟩ := from_blank_truth want t
  exact ⟨time,peak,ans,run,truth,space⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff
