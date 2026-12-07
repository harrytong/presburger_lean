module

public import PresburgerSearchCompactPrenex

/-! Size candidate fields by syntax nodes while scanning the full unary-indexed word. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace YuTong.Presburger.Complexity.WitnessProjection

theorem equalityRow_nodes {n : Nat} (s t : Term n) :
    Fits (Encoding.formulaSize (.eq s t) : Int) (equalityRow s t) := by
  intro i
  have h := mix_fits 1 (-1) _ _ _ _ (termRow_fits s) (termRow_fits t) i
  norm_num only [abs_neg,abs_one,one_mul] at h
  change |mix 1 (-1) (termRow s) (termRow t) i| ≤ ((1+Encoding.termSize s+Encoding.termSize t : Nat) : Int)
  omega

end YuTong.Presburger.Complexity.WitnessProjection

namespace YuTong.Presburger.Complexity.WitnessProjection.Boundary.Growth

theorem matrixOf_nodes {n : Nat} (A : Original.Syntax n) (L : Nat) :
    ∀ d, Encoding.formulaSize A ≤ L → WitnessSearch.depth A ≤ d →
      Within (after (seed L) d) (matrixOf A) := by
  induction A with
  | eq s t =>
    intro d len _
    have row := equalityRow_nodes s t
    obtain ⟨h,c⟩ := seed_room L d
    have coeff : (Encoding.formulaSize (.eq s t) : Int) ≤
        ((after (seed L) d).coeff : Int) := by exact_mod_cast len.trans h
    have offset : (Encoding.formulaSize (.eq s t) : Int) ≤
        ((after (seed L) d).offset : Int) := by exact_mod_cast len.trans c
    exact ⟨⟨fun i => (row (some i)).trans coeff,(row none).trans offset⟩,one_dvd _⟩
  | neg p ih =>
    intro d len dep
    simp only [Encoding.formulaSize] at len
    exact ih d (by omega) dep
  | conj p q ip iq | disj p q ip iq | imp p q ip iq | iff p q ip iq =>
    intro d len dep
    simp only [Encoding.formulaSize] at len
    change max (WitnessSearch.depth p) (WitnessSearch.depth q) ≤ d at dep
    have hp := ip d (by omega) ((Nat.le_max_left _ _).trans dep)
    have hq := iq d (by omega) ((Nat.le_max_right _ _).trans dep)
    simp only [matrixOf,impliesM,Within]; tauto
  | ex p ih | all p ih =>
    intro d len dep
    change WitnessSearch.depth p + 1 ≤ d at dep
    simp only [Encoding.formulaSize] at len
    cases d with
    | zero => omega
    | succ d =>
      have hp := ih d (by omega) (by omega)
      have valid := after_valid (seed L) (seed_valid L) d
      first
      | exact eliminate_fits _ (matrixOf p) valid hp
      | exact eliminate_fits _ (.neg (matrixOf p)) valid hp

end YuTong.Presburger.Complexity.WitnessProjection.Boundary.Growth

namespace YuTong.Presburger.Complexity.WitnessProjection.Boundary.Growth.WitnessBits

theorem node_ranges {n : Nat} (p : Original.Syntax (n+1)) (ρ : Env n) (m L : Nat)
    (lengthFit : Encoding.formulaSize p ≤ L) (arity : n ≤ L)
    (params : ∀ i, ρ i ≤ m) :
    ((∃ x, Original.eval p (push x ρ)) ↔
      ∃ x ≤ WitnessSearch.nextBound (key L) m, Original.eval p (push x ρ)) ∧
    ((∀ x, Original.eval p (push x ρ)) ↔
      ∀ x ≤ WitnessSearch.nextBound (key L) m, Original.eval p (push x ρ)) := by
  classical
  let b := after (seed L) L
  let q := matrixOf p
  have depth := WitnessSearch.depth_le_size p
  have fit : Within b q := matrixOf_nodes p L L lengthFit (depth.trans lengthFit)
  have valid := after_valid (seed L) (seed_valid L) L
  have room := cutoff_room L n m arity
  constructor
  · constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,hy,yes⟩ := small_witness b q ρ m valid fit params
        ⟨x,(matrixOf_correct p _).mpr hx⟩
      exact ⟨y,hy.trans room,(matrixOf_correct p _).mp yes⟩
    · rintro ⟨x,_,hx⟩; exact ⟨x,hx⟩
  · constructor
    · intro allValues x _; exact allValues x
    · intro bounded x
      by_contra bad
      have no : (Matrix.neg q).holds (push x ρ) := fun yes => bad ((matrixOf_correct p _).mp yes)
      obtain ⟨y,hy,miss⟩ := small_witness b (.neg q) ρ m valid fit params ⟨x,no⟩
      exact miss ((matrixOf_correct p _).mpr (bounded y (hy.trans room)))

end YuTong.Presburger.Complexity.WitnessProjection.Boundary.Growth.WitnessBits

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch

def counts : Encoding.Token → Bool
  | .indexStep | .indexEnd => false
  | _ => true

def nodes : TapeMachine.Word → Nat
  | [] => 0
  | tok::rest => (if counts tok then 1 else 0)+nodes rest

theorem nodes_append (a b : TapeMachine.Word) : nodes (a++b)=nodes a+nodes b := by
  induction a with
  | nil => simp [nodes]
  | cons x a ih => simp [nodes,ih,Nat.add_assoc]

theorem nodes_index (i : Nat) : nodes (Encoding.encodeIndex i)=0 := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [Encoding.encodeIndex,nodes,counts] using ih

theorem nodes_term {n : Nat} (t : Term n) : nodes (Encoding.encodeTerm t)=Encoding.termSize t := by
  induction t <;> simp_all [nodes,counts,Encoding.encodeTerm,Encoding.termSize,nodes_index,nodes_append,Nat.add_assoc]

theorem nodes_formula {n : Nat} (a : Original.Syntax n) :
    nodes (Encoding.encodeFormula a)=Encoding.formulaSize a := by
  induction a <;> simp_all [nodes,counts,Encoding.encodeFormula,Encoding.formulaSize,
    nodes_append,nodes_term,Nat.add_assoc]

/-- Write six clock digits, then two for each syntax node. Both unary index
tokens move the input head while leaving the work head stationary. -/
def seedCode (q : Fin 9) (s : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 9 :=
  if q=0 then .move 1 v .right .right
  else if h : q.val < 7 then .move ⟨q.val+1,by omega⟩ (some false) .stay .right
  else if q=7 then
    match s with
    | .token t => if counts t then .move 8 (some false) .stay .right else .move 7 v .right .stay
    | _ => .halt true
  else .move 7 (some false) .right .right

def seeder : TapeMachine.Program := ⟨9,0,seedCode⟩

def frame (q : Fin 9) (pos h tm : Nat) : TapeMachine.Config 9 :=
  atCell (.inl q) pos (h+1) tm (h+2) (SearchCounter.FieldInit.stripe h)

theorem put_digit (w : TapeMachine.Word) (q r : Fin 9) (pos dst h tm : Nat) (dir : TapeMachine.Motion)
    (rule : seedCode q (TapeMachine.scanInput w pos) ((SearchCounter.FieldInit.stripe h) (h+1)) =
      .move r (some false) dir .right) (step : TapeMachine.shift pos dir=dst) (fit : dst≤w.length+1) :
    TapeMachine.tick seeder w (frame q pos h tm)=frame r dst (h+1) (tm+1) := by
  change TapeMachine.perform w (frame q pos h tm)
    (seedCode q (TapeMachine.scanInput w pos) ((SearchCounter.FieldInit.stripe h) (h+1)))=_
  rw [rule]
  change atCell (.inl r) (min (TapeMachine.shift pos dir) (w.length+1)) (h+1+1) (tm+1)
    (max (h+2) (h+1+1+1)) (SearchCounter.put (SearchCounter.FieldInit.stripe h) (h+1) (some false))=_
  rw [step,min_eq_left fit,SearchCounter.FieldInit.stripe_extend,max_eq_right (by omega : h+2 ≤ h+1+1+1)]; rfl

theorem seed_start (w : TapeMachine.Word) :
    travelRun seeder w 7 (TapeMachine.initial seeder)=frame 7 1 6 7 := by
  have fit : 1≤w.length+1 := by omega
  have empty : SearchCounter.FieldInit.stripe 0 = fun _ => none := by
    funext i
    have outside : ¬ (0 < i ∧ i ≤ 0) := fun h => (Nat.not_le_of_lt h.1) h.2
    exact ite_eq_right outside
  have first : TapeMachine.tick seeder w (TapeMachine.initial seeder)=frame 1 1 0 1 := by
    change atCell (.inl (1 : Fin 9)) (min 1 (w.length+1)) 1 1 2 (SearchCounter.put (fun _ => none) 0 none)=_
    have unchanged : SearchCounter.put (fun _ => none) 0 none = ((fun _ => none) : Memory) :=
      SearchCounter.put_read (fun _ => none) 0
    simp only [frame,min_eq_left fit,unchanged,empty]
  have digit (q r : Fin 9) (h tm : Nat)
      (rule : seedCode q (TapeMachine.scanInput w 1) ((SearchCounter.FieldInit.stripe h) (h+1)) =
        .move r (some false) .stay .right) := put_digit w q r 1 1 h tm .stay rule rfl fit
  have advance (n : Nat) {a b : TapeMachine.Config 9} (step : TapeMachine.tick seeder w a = b) :
      travelRun seeder w (n+1) a = travelRun seeder w n b :=
    congrArg (travelRun seeder w n) step
  apply (advance 6 first).trans
  apply (advance 5 (digit 1 2 0 1 rfl)).trans
  apply (advance 4 (digit 2 3 1 2 rfl)).trans
  apply (advance 3 (digit 3 4 2 3 rfl)).trans
  apply (advance 2 (digit 4 5 3 4 rfl)).trans
  apply (advance 1 (digit 5 6 4 5 rfl)).trans
  exact digit 6 7 5 6 rfl

theorem scan_rest (w xs : TapeMachine.Word) (pos h tm : Nat) (read : Reads w pos xs)
    (ending : pos+xs.length=w.length+1) :
    let K := h+2*nodes xs
    let t := xs.length+nodes xs+1
    travelRun seeder w t (frame 7 pos h tm) =
      atCell (.inr true) (w.length+1) (K+1) (tm+t) (K+2) (SearchCounter.FieldInit.stripe K) := by
  induction xs generalizing pos h tm with
  | nil =>
    have e : pos=w.length+1 := by simpa using ending
    subst pos
    have endSym : TapeMachine.scanInput w (w.length+1)=.rightEnd := by simp [TapeMachine.scanInput]
    simp only [List.length_nil,nodes,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
    change TapeMachine.perform w (frame 7 (w.length+1) h tm)
      (seedCode 7 (TapeMachine.scanInput w (w.length+1)) ((SearchCounter.FieldInit.stripe h) (h+1)))=_
    rw [endSym]; rfl
  | cons tok xs ih =>
    obtain ⟨sym,fit,tail⟩ := read
    have end' : pos+1+xs.length=w.length+1 := by simp only [List.length_cons] at ending; omega
    cases keep : counts tok with
    | false =>
      have one : TapeMachine.tick seeder w (frame 7 pos h tm)=frame 7 (pos+1) h (tm+1) := by
        change TapeMachine.perform w (frame 7 pos h tm)
          (seedCode 7 (TapeMachine.scanInput w pos) ((SearchCounter.FieldInit.stripe h) (h+1)))=_
        have rule (v : Option Bool) : seedCode 7 (.token tok) v = .move 7 v .right .stay := by
          cases tok <;> first | rfl | cases keep
        rw [sym,rule]
        change atCell (.inl (7:Fin 9)) (min (pos+1) (w.length+1)) (h+1) (tm+1)
          (max (h+2) (h+1+1)) (SearchCounter.put (SearchCounter.FieldInit.stripe h) (h+1)
            ((SearchCounter.FieldInit.stripe h) (h+1)))=_
        rw [min_eq_left fit,SearchCounter.put_read,max_self]; rfl
      have run := ih (pos+1) h (tm+1) tail end'
      simp only [nodes,keep,Bool.false_eq_true,ite_false,Nat.zero_add,List.length_cons]
      rw [show xs.length+1+nodes xs+1=(xs.length+nodes xs+1)+1 by omega]
      change travelRun seeder w _ (TapeMachine.tick seeder w (frame 7 pos h tm))=_
      rw [one,run]; congr 1; omega
    | true =>
      have first := put_digit w 7 8 pos pos h tm .stay (by rw [sym]; cases tok <;> first | rfl | cases keep) rfl (by omega)
      have second := put_digit w 8 7 pos (pos+1) (h+1) (tm+1) .right rfl rfl fit
      have run := ih (pos+1) (h+1+1) (tm+1+1) tail end'
      have more : nodes (tok :: xs) = 1 + nodes xs := by
        change (if counts tok = true then 1 else 0) + nodes xs = _
        rw [keep]; rfl
      simp only [more,List.length_cons]
      let ticks := xs.length+nodes xs+1
      have time : xs.length+1+(1+nodes xs)+1=ticks+2 := by dsimp [ticks]; omega
      rw [time]
      change travelRun seeder w ticks (TapeMachine.tick seeder w (TapeMachine.tick seeder w (frame 7 pos h tm)))=_
      rw [first,second,run]
      rw [show h+1+1+2*nodes xs=h+2*(1+nodes xs) by omega]; congr 1; dsimp only [ticks]; omega

theorem seed_run (w : TapeMachine.Word) :
    let K := 2*nodes w+6
    let t := 8+w.length+nodes w
    travelRun seeder w t (TapeMachine.initial seeder) =
      atCell (.inr true) (w.length+1) (K+1) t (K+2) (SearchCounter.FieldInit.stripe K) := by
  have read : Reads w 1 w := by simpa using reads_segment w [] []
  have run := scan_rest w w 1 6 7 read (by omega)
  dsimp only at run ⊢
  rw [show 8+w.length+nodes w=7+(w.length+nodes w+1) by omega,travel_add,seed_start,run]
  rw [Nat.add_comm 6 (2*nodes w)]

def firstAlloc := sequence seeder expander
def nodeBuilder := sequence firstAlloc secondPass
def nodeInit := sequence nodeBuilder prepareTail
def nodeMachine := sequence nodeInit searchPhase

theorem first_field (w : TapeMachine.Word) :
    let K := 2*nodes w+6
    let s := K+1
    ∃ ticks peak u, peak ≤ s+2^K+1 ∧
      TapeMachine.after firstAlloc w ticks = atCell (.inr true) (w.length+1) s ticks peak u ∧
      SearchCounter.FieldInit.Clock u 0 (List.replicate K false) ∧ u s=none ∧
      SearchCounter.Field u (s+1) (List.replicate (2^K) false) ∧
      (∀ i, s + 2^K < i → u i = none) := by
  let K := 2*nodes w+6
  let s := K+1
  let t := 8+w.length+nodes w
  let m := SearchCounter.FieldInit.stripe K
  have pre : travelRun seeder w t (beginAt seeder 0 0 0 1 (fun _ => none)) =
      atCell (.inr true) (w.length+1) s (0+t) (K+2) m := by
    rw [Nat.zero_add t]
    exact seed_run w
  have leftCell : m s=none := by simp [m,s,SearchCounter.FieldInit.stripe]
  have free : ∀ i ≤ 2^K, m (s+i+1)=none := by
    intro i _; simp [m,s,SearchCounter.FieldInit.stripe,show ¬(K+1+i+1≤K) by omega]
  obtain ⟨j,pk,u,bound,exec,clk,sep,field,ext⟩ :=
    SearchCounter.FieldInit.allocate w K 0 (w.length+1) (0+t) (K+2) m (le_refl _)
      (SearchCounter.FieldInit.stripe_clock K K (le_refl _)) (by simpa using leftCell) (by simpa using free)
  simp only [Nat.zero_add] at bound exec sep field ext
  have doneRun : travelRun expander w j (beginAt expander (w.length+1) s (0+t) (K+2) m) =
      atCell (.inr true) (w.length+1) s ((0+t)+j) pk u := by
    rw [Nat.zero_add t]
    exact (expander_agrees w j (beginAt expander (w.length+1) s t (K+2) m)).trans exec
  have joined := link_runs seeder expander w (Nat.zero_le _) (le_refl 1) pre doneRun
  change travelRun firstAlloc w (t+j) (TapeMachine.initial firstAlloc)=_ at joined
  rw [initial_run,Nat.zero_add] at joined
  change pk ≤ max (K+2) (s+2^K+1) at bound
  have enough : K+2 ≤ s+2^K+1 := Nat.succ_le_succ (Nat.le_add_right s (2^K))
  refine ⟨t+j,pk,u,by simpa only [max_eq_right enough] using bound,joined,clk,sep,field,?_⟩
  intro i hi
  change (K + 1) + 2^K < i at hi
  have lo : K < i := by omega
  exact (ext i (Or.inr hi)).trans (ite_eq_right (by omega : ¬ (0 < i ∧ i ≤ K)))

theorem node_width (w : TapeMachine.Word) :
    let K := 2*nodes w+6
    let n := 2^K
    let g := K+1
    let r := g+n+1
    ∃ ticks peak u, peak ≤ r+fieldWidth (nodes w)+1 ∧
      TapeMachine.after nodeBuilder w ticks =
        atCell (.inr true) (w.length+1) r ticks peak u ∧
      SearchCounter.FieldInit.Clock u 0 (List.replicate K false) ∧
      SearchCounter.FieldInit.Clock u g (List.replicate n false) ∧ u r = none ∧
      SearchCounter.Field u (r+1) (List.replicate (fieldWidth (nodes w)) false) ∧
      ∀ i, r+fieldWidth (nodes w) < i → u i = none := by
  let K := 2*nodes w+6
  let n := (2 : Nat)^K
  let g := K+1
  let r := g+n+1
  obtain ⟨t,pk,m,pkBound,boot,seed,guard,field,free⟩ := first_field w
  have room := (TapeMachine.after_within firstAlloc w t).2.1
  rw [boot] at room
  change g+1 ≤ pk at room
  obtain ⟨v,high,u,bound,finish,reset,sep,out,ext⟩ :=
    expand_again w m n g (w.length+1) t pk (Nat.le_refl _) room guard field free
  have first : travelRun firstAlloc w t
      (beginAt firstAlloc 0 0 0 1 (fun _ => none)) =
      atCell (.inr true) (w.length+1) g (0+t) pk m := by
    rw [Nat.zero_add]
    change travelRun firstAlloc w t (TapeMachine.initial _) = _
    rw [initial_run]
    exact boot
  have joined := timed_handoff firstAlloc secondPass w 0 0 0 1
    (w.length+1) g pk t v (fun _ => none) m true (Nat.zero_le _) (Nat.le_refl _) first
  simp only [Nat.zero_add] at joined
  rw [finish] at joined
  change travelRun nodeBuilder w (t+v) (TapeMachine.initial nodeBuilder) =
    atCell (.inr true) (w.length+1) r (t+v) high u at joined
  rw [initial_run] at joined
  change pk ≤ r at pkBound
  change high ≤ max pk (r+2^n+1) at bound
  rw [max_eq_right (pkBound.trans ((Nat.le_add_right r (2^n)).trans (Nat.le_succ _)))] at bound
  have seed' := SearchCounter.FieldInit.clock_agree m u 0 (List.replicate K false) seed
    (fun i _ hi => ext i (Or.inl (by simp only [List.length_replicate,Nat.zero_add] at hi; exact hi.trans (Nat.le_succ K))))
  refine ⟨t+v,high,u,bound,joined,seed',reset,sep,out,?_⟩
  intro i hi
  change r+2^n < i at hi
  exact (ext i (Or.inr hi)).trans (free i (lt_trans (Nat.lt_succ_self (g+n))
    (lt_of_le_of_lt (Nat.le_add_right r _) hi)))

theorem width_covers_word (N : Nat) : N*(N+1)+1 ≤ fieldWidth N := by
  change N*(N+1)+1 ≤ (2:Nat)^(2^(2*N+6))
  have mul := Nat.mul_le_mul (WitnessProjection.Boundary.Growth.WitnessBits.self_le_pow N)
    (WitnessProjection.Boundary.Growth.WitnessBits.self_le_pow (N+1))
  rw [← pow_add] at mul
  have step : 2^(N+(N+1))+1 ≤ (2:Nat)^(N+(N+1)+1) := by
    rw [pow_succ 2 (N+(N+1))]; have hp : 0 < (2:Nat)^(N+(N+1)) := by positivity
    omega
  have h := WitnessProjection.Boundary.Growth.WitnessBits.self_le_pow (2*N+6)
  exact (Nat.succ_le_succ mul).trans (step.trans
    (WitnessProjection.Boundary.Growth.WitnessBits.pow_mono _ _ (by omega)))

theorem encoded_room (a : Original.Syntax 0) :
    (Encoding.encodeFormula a).length+1 ≤ fieldWidth (nodes (Encoding.encodeFormula a)) := by
  rw [nodes_formula]
  have h := formula_tokens a (Encoding.formulaSize a) (by omega)
  exact (Nat.succ_le_succ h).trans (width_covers_word _)

theorem node_layout (before : List Bool) (last : Bool) (matrix : Tree (before.length+1))
    (wideWord : (before.map binderToken ++ (binderToken last :: tokens matrix)).length+1 ≤
      fieldWidth (nodes (before.map binderToken ++ (binderToken last :: tokens matrix)))) :
    let pre := before.map binderToken
    let w := pre ++ (binderToken last :: tokens matrix)
    let B := before.length+1
    let g := rootGuard (nodes w)
    let W := fieldWidth (nodes w)
    let c := lastGuard B g W
    let k := W*2^B
    let s := marker 4 c k
    ∃ t h u, h ≤ s+1 ∧ SearchStack.Stack u B g W ∧
      MatrixArea w u c (k-(w.length+1)) s (s+2+3*depth matrix) (depth matrix) ∧
      TapeMachine.after nodeInit w t=atCell (.inr true) 0 c t h u := by
  let pre := before.map binderToken
  let xs := tokens matrix
  let w := pre ++ (binderToken last :: xs)
  let B := before.length+1
  let g := rootGuard (nodes w)
  let W := fieldWidth (nodes w)
  have hpre : pre.length=before.length := by simp [pre]
  have endPos : B+xs.length=w.length := by
    simp only [w,List.length_append,List.length_cons,hpre,B]; omega
  have fit : B ≤ w.length := by omega
  have read := reads_segment (binderToken last :: xs) [] pre
  simp only [List.append_nil,hpre] at read
  have seen : TapeMachine.scanInput w B=.token (binderToken last) := read.1
  have code : Reads w (B+1) xs := read.2.2
  obtain ⟨a,h,m,small,first,_,_,gate,field,empty⟩ := node_width w
  have boot : travelRun nodeBuilder w a (beginAt nodeBuilder 0 0 0 1 (fun _ => none)) =
      atCell (.inr true) (w.length+1) g (0+a) h m := by
    change travelRun nodeBuilder w a (TapeMachine.initial nodeBuilder)=_
    rw [initial_run,Nat.zero_add]
    exact first
  have home := run_room nodeBuilder w a (beginAt nodeBuilder 0 0 0 1 (fun _ => none)) (le_refl 1)
  rw [boot] at home
  have old : h ≤ stackPeak B g W := small.trans (peak_room B g W)
  have factor : 1 ≤ (2:Nat)^B := Nat.succ_le_of_lt (by positivity)
  have width : w.length+1 ≤ W*2^B :=
    wideWord.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left W factor)
  obtain ⟨b,z,u,hz,st,area,run⟩ := tail_run w xs B g W (0+a) h (depth matrix) m last seen fit code
    (matrix_plain matrix) endPos gate field empty home old width
  have linked := link_runs nodeBuilder prepareTail w (by omega : 0 ≤ w.length+1) (le_refl 1) boot run
  change travelRun nodeInit w (a+b) (TapeMachine.initial nodeInit)=_ at linked
  rw [initial_run,Nat.zero_add] at linked
  exact ⟨a+b,z,u,hz,st,area,linked⟩

theorem quantifier_nodes {n : Nat} (A : Original.Syntax (n+1)) (env : Env n)
    (want : Bool) (test : Nat → Bool) (L a b : Nat)
    (len : Encoding.formulaSize A ≤ L) (arity : n ≤ L)
    (params : ∀ i, env i < 2^a)
    (width : WitnessProjection.Boundary.Growth.WitnessBits.keyBits L+a ≤ b)
    (bodyTruth : ∀ x < 2^b, test x=true ↔ Original.eval A (push x env)) :
    quantify want b test=true ↔ Original.eval (bindSyntax want A) env := by
  have pa : 0 < (2:Nat)^a := by positivity
  have pb : 0 < (2:Nat)^b := by positivity
  let m := (2:Nat)^a-1
  have small : ∀ i, env i ≤ m := fun i => by have hi := params i; dsimp only [m]; omega
  have cover := range_enough L a b m (by dsimp only [m]; omega) width
  have ranges := WitnessProjection.Boundary.Growth.WitnessBits.node_ranges A env m L len arity small
  cases want with
  | true =>
    change WitnessBase.scan test (2^b-1)=true ↔ ∃ x, Original.eval A (push x env)
    rw [WitnessBase.scan_correct]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,(bodyTruth x (by omega)).mp h⟩
    · intro yes
      obtain ⟨x,hx,h⟩ := ranges.1.mp yes
      have fit := hx.trans_lt cover
      exact ⟨x,by omega,(bodyTruth x fit).mpr h⟩
  | false =>
    change WitnessSearch.every test (2^b-1)=true ↔ ∀ x, Original.eval A (push x env)
    rw [WitnessSearch.every_correct]
    constructor
    · intro ok
      apply ranges.2.mpr
      intro x hx
      have fit := hx.trans_lt cover
      exact (bodyTruth x fit).mp (ok x (by omega))
    · intro ok x hx
      exact (bodyTruth x (by omega)).mpr (ok x)

theorem node_body {r n : Nat} (t : Suffix r n) (W L : Nat)
    (size : n+Encoding.formulaSize (syntaxOf t) ≤ L) :
    ∀ (env : Env n) (d : Nat),
    WitnessProjection.Boundary.Growth.WitnessBits.keyBits L ≤ geometric W d →
    (∀ i, env i < 2^(geometric W d)) →
    (interpret (geometric W) t env d=true ↔ Original.eval (syntaxOf t) env) := by
  induction t with
  | matrix tree => intro env d _ _; exact value_correct env tree
  | @more r n want rest ih =>
    intro env d wide params
    have len : n+(Encoding.formulaSize (syntaxOf rest)+1) ≤ L  := by
      cases want <;> change n + (1 + Encoding.formulaSize (syntaxOf rest)) ≤ L at size <;> omega
    have nextSize : (n+1)+Encoding.formulaSize (syntaxOf rest) ≤ L := by omega
    have next := geometric_succ W d
    have width := child_width L (geometric W d) wide
    have monotone := WitnessProjection.Boundary.Growth.WitnessBits.pow_mono
      (geometric W d) (geometric W (d+1)) (by omega)
    apply quantifier_nodes (syntaxOf rest) env want _ L (geometric W d) (geometric W (d+1))
      (by omega) (by omega) params (by omega)
    intro x hx
    apply ih nextSize (push x env) (d+1) (by omega)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hx
    · exact (params j).trans_le monotone

theorem node_truth {r : Nat} (t : Suffix r 1) (want : Bool) (L : Nat)
    (size : Encoding.formulaSize (syntaxOf t)+1 ≤ L) :
    quantify want (fieldWidth L) (fun x => interpret (geometric (fieldWidth L)) t
      (push x emptyEnv) 0)=true ↔ Original.eval (bindSyntax want (syntaxOf t)) emptyEnv := by
  have wide := first_width L (by omega)
  apply quantifier_nodes (syntaxOf t) emptyEnv want _ L 0 (fieldWidth L)
    (by omega) (Nat.zero_le _) (fun i => Fin.elim0 i) (by omega)
  intro x hx
  apply node_body t _ L (by omega) _ 0 (by simpa only [geometric,pow_zero,Nat.mul_one] using wide)
  intro i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  simpa only [push_zero,geometric,pow_zero,Nat.mul_one] using hx

theorem node_at_root {r : Nat} (t : Suffix r 1) (want : Bool) (w : TapeMachine.Word)
    (m : Memory) (g s cap tm pk : Nat)
    (read : Reads w 1 (binderToken want :: stream t))
    (N : Nat) (size : Encoding.formulaSize (syntaxOf t)+1 ≤ N)
    (baseRoom : w.length+1 ≤ fieldWidth N) (room : g+1 ≤ pk) (old : pk ≤ cap) :
    let W := fieldWidth N
    let B := r+1
    let k := W*2^B
    let c := lastGuard B g W
    let bits := k-(w.length+1)
    SearchStack.Stack m B g W → MatrixArea w m c bits s cap (matrixDepth t) →
    ∃ ticks high u ans, high ≤ cap ∧ Outside u m g W ∧
      travelRun UniformPrefix.machine w ticks (beginAt UniformPrefix.machine 1 g tm pk m) =
        atCell (.inr ans) 1 g (tm+ticks) high u ∧
      (ans=true ↔ Original.eval (bindSyntax want (syntaxOf t)) emptyEnv) := by
  dsimp only
  intro st area
  let W := fieldWidth N
  let k := W*2^(r+1)
  let bits := k-(w.length+1)
  let c := lastGuard (r+1) g W
  have baseWidth := baseRoom
  have posPow : 1 ≤ (2:Nat)^(r+1) := Nat.succ_le_of_lt (by positivity)
  have enough : W ≤ k := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left W posPow
  have exactWidth : bits+w.length+1=k := by
    change w.length+1 ≤ W at baseWidth
    dsimp only [bits]; omega
  have sep : marker 3 c (bits+w.length+1)+w.length+1 < s := area.apart
  rw [exactWidth] at sep
  have low := marker_lower 3 c k
  have budget := area.space
  have edge : stackPeak (r+1) g W=c+k+1 := last_edge _ _ _
  have stackBound : stackPeak (r+1) g W ≤ cap := by omega
  have first : geometric W (0+1)=2*W := by simp [geometric,Nat.mul_comm]
  have ready : Ready w m bits s cap (geometric W) t (g+W+1) 0 := by
    apply stack_ready
    · rw [first]; exact st.2
    · rw [first]; exact stackBound
    · intro j hj
      exact binder_width_fits W w.length _ (r+1) baseWidth (by omega)
    · rw [first]; exact area
  have rootSize : W ≤ bits := by
    simpa only [geometric,pow_zero,Nat.mul_one] using
      binder_width_fits W w.length 0 (r+1) baseWidth (Nat.zero_lt_succ _)
  rw [show g+W+1=g+1+W by omega] at ready
  obtain ⟨ticks,high,u,bound,ext,run⟩ := run_uniform w [] t want m (geometric W) g 0 bits s cap W 0 tm pk
    trivial (fun i => Fin.elim0 i) rfl read rootSize st.1.1 st.1.2 ready room old
  have env : envOf []=emptyEnv := by funext i; exact Fin.elim0 i
  rw [env] at run
  exact ⟨ticks,high,u,_,bound,ext,run,node_truth t want N size⟩


theorem matrix_nodes {n : Nat} (t : Tree n) : depth t ≤ Encoding.formulaSize (original t) := by
  induction t with
  | atom a b => exact Nat.zero_le _
  | neg a ih => simp only [depth,original,Encoding.formulaSize]; omega
  | binary op a b ha hb =>
    cases op <;> simp only [depth,original,Op.apply,Encoding.formulaSize] <;> omega

theorem suffix_nodes {r n : Nat} (t : Suffix r n) :
    r ≤ Encoding.formulaSize (syntaxOf t) ∧ matrixDepth t ≤ Encoding.formulaSize (syntaxOf t) := by
  induction t with
  | matrix a => exact ⟨Nat.zero_le _,matrix_nodes a⟩
  | @more r n b t ih =>
    obtain ⟨count,tree⟩ := ih
    cases b <;> change r + 1 ≤ 1 + Encoding.formulaSize (syntaxOf t) ∧
      matrixDepth t ≤ 1 + Encoding.formulaSize (syntaxOf t) <;> constructor <;> omega

theorem blank_node_truth {r : Nat} (want : Bool) (t : Suffix r 1) :
    let w := inputWord want t
    let L := nodes w
    ∃ time peak ans, peak ≤ 5*2^(2^(2*L+8))+3*L+4 ∧
      TapeMachine.Halts nodeMachine w ans time peak ∧
      (ans=true ↔ Original.eval (bindSyntax want (syntaxOf t)) emptyEnv) := by
  let w := inputWord want t
  let L := nodes w
  let g := rootGuard L
  let W := fieldWidth L
  let B := r+1
  let c := lastGuard B g W
  let k := W*2^B
  let s := marker 4 c k
  let cap := s+2+3*matrixDepth t
  have hword := encoded_input want t
  have ns := nodes_formula (bindSyntax want (syntaxOf t))
  rw [hword] at ns
  have size : Encoding.formulaSize (syntaxOf t)+1=L := by
    change _=nodes (inputWord want t)
    rw [ns]
    cases want <;> simp [bindSyntax,Encoding.formulaSize,Nat.add_comm]
  have wideWord : w.length+1 ≤ W := by
    have room := encoded_room (bindSyntax want (syntaxOf t))
    rw [hword] at room
    exact room
  have read : Reads w 1 (binderToken want :: stream t) := by
    have segment : Reads (w ++ []) 1 w := reads_segment w [] []
    rw [List.append_nil] at segment
    exact segment
  have count := (suffix_nodes t).1
  have tokenFit : r+1 ≤ w.length := by
    have k := suffix_length t
    change r+1 ≤ (stream t).length+1
    omega
  have fit : B ≤ L := by dsimp only [B]; omega
  obtain ⟨pre,b,tree,hlen,word,height⟩ := split_prefix t [] want rfl
  have wordEq : pre.map binderToken ++ (binderToken b :: tokens tree)=w := word.symm
  have prefixLen : pre.length+1=B := by simp only [List.length_nil,Nat.zero_add] at hlen; dsimp only [B]; omega
  have treeFits : matrixDepth t ≤ L := (suffix_nodes t).2.trans (by omega)
  have prep := node_layout pre b tree (by rw [wordEq]; exact wideWord)
  dsimp only at prep
  rw [wordEq,height,prefixLen] at prep
  obtain ⟨a,h,m,small,st,area,initialized⟩ := prep
  have init : travelRun nodeInit w a (beginAt nodeInit 0 0 0 1 (fun _ => none)) =
      atCell (.inr true) 0 c (0+a) h m := by
    change travelRun nodeInit w a (TapeMachine.initial nodeInit)=_
    rw [initial_run,Nat.zero_add]
    exact initialized
  have home := run_room nodeInit w a (beginAt nodeInit 0 0 0 1 (fun _ => none)) (le_refl 1)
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
    transport t want w g W cap m read tokenFit st budget (0+a) h lo old
  obtain ⟨d,z,u,ans,bound,_,search,truth⟩ :=
    node_at_root t want w m g s cap ((0+a)+btime) hb read L size.le wideWord rootRoom rootBound st area
  have more := link_verdict (answer:=ans) handoff UniformPrefix.machine w (Nat.zero_le _) lo route search
  have linked := link_verdict (answer:=ans) nodeInit searchPhase w (Nat.zero_le _) (le_refl 1) init more
  change travelRun nodeMachine w (a+(btime+d)) (TapeMachine.initial nodeMachine)=_ at linked
  rw [initial_run,Nat.zero_add] at linked
  have tower : s+1 ≤ 5*2^(2^(2*L+8))+3 := preparation_space L B fit
  refine ⟨a+(btime+d),z,ans,?_,?_,truth⟩
  · change z ≤ 5*2^(2^(2*L+8))+3*L+4
    dsimp only [cap] at bound
    omega
  · change TapeMachine.Halts nodeMachine w ans (a+(btime+d)) z
    unfold TapeMachine.Halts
    rw [linked]
    exact ⟨rfl,rfl,rfl⟩


/-- The extra root binder is unused by the source. It gives all outputs a
uniform physical entry, including equalities and the malformed-input case. -/
def underRoot (a : Original.Syntax 0) : Original.Syntax 1 := certify a Fin.elim0 .zero

def rejected : Tree 1 := .neg (.atom .zero .zero)

def searchWord (w : TapeMachine.Word) : TapeMachine.Word :=
  match Encoding.decode 0 w with
  | none => inputWord true (.matrix rejected)
  | some a => inputWord true (normalized (underRoot a))

theorem root_semantics (a : Original.Syntax 0) :
    Original.eval (bindSyntax true (syntaxOf (normalized (underRoot a)))) emptyEnv ↔
      Original.eval a emptyEnv := by
  change (∃ x, Original.eval (syntaxOf (normalized (underRoot a))) (push x emptyEnv)) ↔ _
  have body (x : Nat) : Original.eval (syntaxOf (normalized (underRoot a))) (push x emptyEnv) ↔
      Original.eval a emptyEnv := by
    rw [normalized_correct]
    have h := certify_correct a (Fin.elim0 : Fin 0 → Fin 1) (.zero : Term 1) (push x emptyEnv)
    have e : (fun i : Fin 0 => push x emptyEnv (Fin.elim0 i))=emptyEnv := by funext i; exact Fin.elim0 i
    rw [e] at h
    exact h.trans ⟨fun h' => h'.mp rfl,fun ha => ⟨fun _ => ha,fun _ => rfl⟩⟩
  constructor
  · rintro ⟨x,h⟩; exact (body x).mp h
  · intro h; exact ⟨0,(body 0).mpr h⟩

def nodeBound (L : Nat) := max 5 (60*L+1)

theorem source_nodes (w : TapeMachine.Word) : nodes (searchWord w) ≤ nodeBound w.length := by
  cases hd : Encoding.decode 0 w with
  | none =>
    simp only [searchWord,hd]
    exact Nat.le_max_left 5 _
  | some a =>
    have h := linear_weight a (Fin.elim0 : Fin 0 → Fin 1) (.zero : Term 1) rfl
    have len := Encoding.formulaSize_le_length a
    rw [Encoding.decode_sound 0 w a hd] at len
    simp only [searchWord,hd]
    rw [← encoded_input,nodes_formula]
    change 1+Encoding.formulaSize (syntaxOf (normalized (underRoot a))) ≤ _
    rw [normalized_size]
    change weight (underRoot a) ≤ 60*Encoding.formulaSize a at h
    exact (show 1+weight (underRoot a) ≤ 60*w.length+1 by omega).trans (Nat.le_max_right _ _)

/-- The work tape starts blank. The input tape already holds the output of
searchWord. The bound is indexed by the original token length. -/
theorem converted_run (w : TapeMachine.Word) :
    ∃ ticks peak ans, TapeMachine.Halts nodeMachine (searchWord w) ans ticks peak ∧
      peak ≤ budget (nodeBound w.length) ∧ (ans=true ↔ SourceTrue w) := by
  have output : ∃ (r : Nat) (t : Suffix r 1), inputWord true t = searchWord w ∧
      (Original.eval (bindSyntax true (syntaxOf t)) emptyEnv ↔ SourceTrue w) := by
    cases hd : Encoding.decode 0 w with
    | none =>
      refine ⟨0,.matrix rejected,by simp only [searchWord,hd],?_⟩
      constructor
      · rintro ⟨x,h⟩
        exact False.elim (h rfl)
      · rintro ⟨a,word,_⟩
        have impossible : some a = none := by
          simpa only [← word,Encoding.decode_encode] using hd
        cases impossible
    | some a =>
      refine ⟨_,normalized (underRoot a),by simp only [searchWord,hd],(root_semantics a).trans ?_⟩
      have word := Encoding.decode_sound 0 w a hd
      constructor
      · exact fun ha => ⟨a,word,ha⟩
      · rintro ⟨a',hw,ha⟩
        have e := Encoding.encodeFormula_injective (hw.trans word.symm)
        simpa only [e] using ha
  obtain ⟨r,t,word,truth⟩ := output
  obtain ⟨ticks,peak,ans,lim,run,ok⟩ := blank_node_truth true t
  change peak ≤ budget (nodes (inputWord true t)) at lim
  rw [word] at lim run
  exact ⟨ticks,peak,ans,run,lim.trans (budget_mono (source_nodes w)),ok.trans truth⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch
