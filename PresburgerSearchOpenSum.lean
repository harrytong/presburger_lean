module

public import PresburgerSearchGroundSum

/-! Evaluate a successor chain plus a ground term using the allocated result field once. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum

/-- Advance through and including the first token selected by stop. -/
def scanner (stop : Encoding.Token → Bool) : TapeMachine.Program :=
  ⟨2,0,fun q sym bit =>
    if q.val=0 then
      match sym with
      | .token tok => .move (if stop tok then 1 else 0) bit .right .stay
      | _ => .halt false
    else .halt true⟩

inductive Through (stop : Encoding.Token → Bool) : TapeMachine.Word → Prop
  | last (tok : Encoding.Token) (yes : stop tok=true) : Through stop [tok]
  | more (tok : Encoding.Token) {xs : TapeMachine.Word} (no : stop tok=false)
      (rest : Through stop xs) : Through stop (tok::xs)

theorem scanner_step (stop : Encoding.Token → Bool) (w : TapeMachine.Word)
    (p x tm pk : Nat) (m : Memory) (tok : Encoding.Token)
    (read : TapeMachine.scanInput w p = .token tok) (fit : p+1 ≤ w.length+1) (room : x+1 ≤ pk) :
    TapeMachine.tick (scanner stop) w (beginAt (scanner stop) p x tm pk m) =
      atCell (.inl (if stop tok then (1 : Fin 2) else 0)) (p+1) x (tm+1) pk m := by
  change TapeMachine.perform w (atCell (.inl (0 : Fin 2)) p x tm pk m)
    ((scanner stop).transition (0 : Fin 2) (TapeMachine.scanInput w p) (m x)) = _
  rw [read]
  change atCell (.inl (if stop tok then (1 : Fin 2) else 0)) (min (p+1) (w.length+1)) x
    (tm+1) (max pk (x+1)) (SearchCounter.put m x (m x)) = _
  rw [min_eq_left fit,max_eq_left room,SearchCounter.put_read]

theorem scanner_run {stop : Encoding.Token → Bool} {xs : TapeMachine.Word}
    (stream : Through stop xs) (w : TapeMachine.Word) (p x tm pk : Nat) (m : Memory)
    (read : Reads w p xs) (room : x+1 ≤ pk) :
    travelRun (scanner stop) w (xs.length+1) (beginAt (scanner stop) p x tm pk m) =
      atCell (.inr true) (p+xs.length) x (tm+(xs.length+1)) pk m := by
  induction stream generalizing p tm with
  | last tok yes =>
    have step := scanner_step stop w p x tm pk m tok read.1 read.2.1 room
    simp [yes] at step
    rw [show ([tok] : TapeMachine.Word).length+1=2 by rfl,travel_two,step]; rfl
  | @more tok tail no rest ih =>
    have step := scanner_step stop w p x tm pk m tok read.1 read.2.1 room
    simp [no] at step
    have onward := ih (p+1) (tm+1) read.2.2
    rw [show (tok::tail).length+1=1+(tail.length+1) by simp only [List.length_cons]; omega,
        travel_add (scanner stop) w 1 (tail.length+1),travel_one,step]
    change travelRun (scanner stop) w (tail.length+1) (beginAt (scanner stop) (p+1) x (tm+1) pk m) = _
    rw [onward]
    simp only [List.length_cons]
    rw [show p+1+tail.length=p+(tail.length+1) by omega,
        show tm+1+(tail.length+1)=tm+(1+(tail.length+1)) by omega]

def atomEnd : Encoding.Token → Bool
  | .zero | .indexEnd => true
  | _ => false

theorem index_through (i : Nat) : Through atomEnd (Encoding.encodeIndex i) := by
  induction i with
  | zero => exact .last .indexEnd rfl
  | succ i ih => exact .more .indexStep rfl ih

theorem chain_through {n : Nat} (leaf : Option (Fin n)) (depth : Nat) :
    Through atomEnd (Encoding.encodeTerm (chainTerm (atomTerm leaf) depth)) := by
  induction depth with
  | zero =>
    cases leaf with
    | none => exact .last .zero rfl
    | some i => exact .more .var rfl (index_through i.val)
  | succ d ih => exact .more .succ rfl ih

def openTerm {n : Nat} (leaf : Option (Fin n)) (depth : Nat) (right : Term 0) : Term n :=
  .add (chainTerm (atomTerm leaf) depth) (right.rename Fin.elim0)

theorem ground_tokens {n : Nat} (t : Term 0) :
    Encoding.encodeTerm (t.rename (Fin.elim0 : Fin 0 → Fin n)) = Encoding.encodeTerm t := by
  induction t with
  | var i => exact Fin.elim0 i
  | zero => rfl
  | succ a ih => exact congrArg (List.cons Encoding.Token.succ) ih
  | add a b ia ib => simp only [Term.rename,Encoding.encodeTerm,ia,ib]

theorem open_value {n : Nat} (leaf : Option (Fin n)) (depth : Nat) (right : Term 0) (env : Env n) :
    (openTerm leaf depth right).eval env = (chainTerm (atomTerm leaf) depth).eval env + value right := by
  change (chainTerm (atomTerm leaf) depth).eval env + (right.rename Fin.elim0).eval env = _
  rw [Term.eval_rename]
  have envEq : (fun i : Fin 0 => env (Fin.elim0 i)) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  simp only [envEq,value]

def sumMachine : TapeMachine.Program :=
  sequence (scanner (fun _ => true)) (sequence evaluator (sequence (scanner atomEnd) GroundSum.machine))

theorem state_count : sumMachine.states = 63 := rfl

theorem run_room (prog : TapeMachine.Program) (w : TapeMachine.Word) (t : Nat)
    (cfg : TapeMachine.Config prog.states) (room : cfg.workPos+1 ≤ cfg.peak) :
    (travelRun prog w t cfg).workPos+1 ≤ (travelRun prog w t cfg).peak := by
  induction t generalizing cfg with
  | zero => exact room
  | succ t ih =>
    apply ih (TapeMachine.tick prog w cfg)
    cases live : cfg.control with
    | inr b => simpa only [TapeMachine.tick,live] using room
    | inl q =>
      simp only [TapeMachine.tick,live]
      cases prog.transition q (TapeMachine.scanInput w cfg.inputPos) (cfg.tape cfg.workPos) with
      | halt b => exact room
      | move r v di dw => exact le_max_right _ _

/-- Link two successful runs, reusing the first machine's halt tick for entry. -/
theorem link_runs (a b : TapeMachine.Program) (w : TapeMachine.Word)
    {p x tm pk mid y h dst z high ta tb : Nat} {m u v : Memory}
    (fit : p ≤ w.length+1) (room : x+1 ≤ pk)
    (one : travelRun a w ta (beginAt a p x tm pk m) =
      atCell (.inr true) mid y (tm+ta) h u)
    (two : travelRun b w tb (beginAt b mid y (tm+ta) h u) =
      atCell (.inr true) dst z ((tm+ta)+tb) high v) :
    travelRun (sequence a b) w (ta+tb) (beginAt (sequence a b) p x tm pk m) =
      atCell (.inr true) dst z (tm+(ta+tb)) high v := by
  have run := timed_handoff a b w p x tm pk mid y h ta tb m u true fit room one
  rw [two] at run
  rw [← Nat.add_assoc tm ta tb]
  exact run

/-- The variable index and both summands are read from the source word.
The right summand may have any ground syntax tree. -/
theorem evaluate_sum {m : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs)
    (w : TapeMachine.Word) (leaf : Option (Fin vs.length)) (depth : Nat) (right : Term 0)
    (pos k tm pk : Nat) (room : g+1 ≤ pk)
    (width : ∀ i, leaf=some i → (bitsAt vs i.val).length < k)
    (read : Reads w pos (Encoding.encodeTerm (openTerm leaf depth right))) :
    let c := g+1+(bitsAt vs 0).length
    let env : Env vs.length := fun i => SearchCounter.number (bitsAt vs i.val)
    let rise := WordAdder.OperandStage.EqualityReader.SyntaxSkip.termRise right
    SearchCounter.Field m (c+1) (List.replicate k false) →
    (openTerm leaf depth right).eval env < 2^k →
    (∀ i, c+1+k < i → i ≤ c+1+k+rise+1 → m i=none) →
    ∃ ticks high u, ∃ out : List Bool, high ≤ max pk (c+1+k+rise+2) ∧ Outside u m c k ∧
      out.length=k ∧ SearchCounter.number out=(openTerm leaf depth right).eval env ∧
      SearchCounter.Field u (c+1) out ∧ travelRun sumMachine w ticks (beginAt sumMachine pos g tm pk m) =
        atCell (.inr true) (pos+(Encoding.encodeTerm (openTerm leaf depth right)).length) c (tm+ticks) high u := by
  let c := g+1+(bitsAt vs 0).length
  let env : Env vs.length := fun i => SearchCounter.number (bitsAt vs i.val)
  let left := chainTerm (atomTerm leaf) depth
  let xs := Encoding.encodeTerm left
  let ys := Encoding.encodeTerm right
  let rise := WordAdder.OperandStage.EqualityReader.SyntaxSkip.termRise right
  dsimp only
  intro zeros safe free
  have spelling : Encoding.encodeTerm (openTerm leaf depth right) = .add :: (xs++ys) := by
    change Encoding.Token.add :: (xs ++ Encoding.encodeTerm (right.rename (Fin.elim0 : Fin 0 → Fin vs.length))) = _
    rw [ground_tokens]
  rw [spelling] at read
  obtain ⟨seen,nextFit,tailRead⟩ := read
  obtain ⟨leftRead,rightRead⟩ := WordAdder.OperandStage.EqualityReader.SyntaxSkip.split_reads w xs ys (pos+1) tailRead
  have rightFit := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w xs (pos+1) nextFit leftRead
  have firstRead : Reads w pos [.add] := ⟨seen,nextFit, trivial⟩
  have enter := scanner_run (Through.last (stop:=fun _ => true) .add rfl) w pos g tm pk m firstRead room
  change travelRun (scanner (fun _ => true)) w 2 (beginAt (scanner (fun _ => true)) pos g tm pk m) =
    atCell (.inr true) (pos+1) g (tm+2) pk m at enter
  have sem : (openTerm leaf depth right).eval env = left.eval env + value right :=
    open_value leaf depth right env
  have fitsSum : left.eval env + value right < 2^k := by rw [← sem]; exact safe
  obtain ⟨a,h,u,bs,ha,outer,len,num,f,evalRun⟩ := encoded_chain layout w leaf depth pos k (tm+2) pk leftRead
    (by rw [seen]; decide) room width zeros (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fitsSum)
  change SearchCounter.number bs = left.eval env at num
  change h ≤ max pk (c+k+2) at ha
  change Outside u m c k at outer
  change travelRun evaluator w a (beginAt evaluator (pos+1) g (tm+2) pk m) =
    atCell (.inr true) (pos+1) c ((tm+2)+a) h u at evalRun
  have rr := run_room evaluator w a (beginAt evaluator (pos+1) g (tm+2) pk m) room
  rw [evalRun] at rr
  change c+1 ≤ h at rr
  have skip := scanner_run (chain_through leaf depth) w (pos+1) c ((tm+2)+a) h u leftRead rr
  change travelRun (scanner atomEnd) w (xs.length+1) (beginAt (scanner atomEnd) (pos+1) c ((tm+2)+a) h u) =
    atCell (.inr true) (pos+1+xs.length) c (((tm+2)+a)+(xs.length+1)) h u at skip
  have gate : u c=none := (outer c (Or.inl (by omega))).trans (youngest_end layout)
  have addFit : SearchCounter.number bs + value right < 2^bs.length := by rw [len,num]; exact fitsSum
  obtain ⟨b,z,v,out,hb,ex,size,result,fo,accRun⟩ := accumulate w (pos+1+xs.length) c
    (((tm+2)+a)+(xs.length+1)) h right bs u rightRead rightFit rr f gate addFit
    (by
      intro i lo hi
      rw [len] at lo hi
      exact (outer i (Or.inr (by omega))).trans (free i lo hi))
  rw [len] at hb ex size
  have headBound : c+k+2 ≤ c+1+k+rise+2 := by omega
  have cap : z ≤ max pk (c+1+k+rise+2) :=
    hb.trans (max_le (ha.trans (max_le_max_left pk headBound)) (le_max_right _ _))
  have after := link_runs (scanner atomEnd) GroundSum.machine w nextFit rr skip accRun
  have rest := link_runs evaluator (sequence (scanner atomEnd) GroundSum.machine) w nextFit room evalRun after
  have allRun := link_runs (scanner (fun _ => true)) _ w (by omega : pos ≤ w.length+1) room enter rest
  have endPos : pos+(Encoding.encodeTerm (openTerm leaf depth right)).length =
      pos+1+xs.length+ys.length := by rw [spelling]; simp only [List.length_cons,List.length_append]; omega
  refine ⟨2+(a+((xs.length+1)+b)),z,v,out,cap,fun i hcond => (ex i hcond).trans (outer i hcond),size,?_,fo,?_⟩
  · rw [result,num]
    exact sem.symm
  · rw [endPos]
    exact allRun

/-- Hand the updated result field to an arbitrary continuation at the following token. -/
theorem sum_into (service : TapeMachine.Program) {m : Memory} {g : Nat} {vs : List (List Bool)}
    (layout : Bindings m g vs) (w : TapeMachine.Word) (leaf : Option (Fin vs.length))
    (depth : Nat) (right : Term 0) (pos k tm pk : Nat) (room : g+1 ≤ pk)
    (width : ∀ i, leaf=some i → (bitsAt vs i.val).length < k)
    (read : Reads w pos (Encoding.encodeTerm (openTerm leaf depth right))) :
    let c := g+1+(bitsAt vs 0).length
    let env : Env vs.length := fun i => SearchCounter.number (bitsAt vs i.val)
    let rise := WordAdder.OperandStage.EqualityReader.SyntaxSkip.termRise right
    SearchCounter.Field m (c+1) (List.replicate k false) →
    (openTerm leaf depth right).eval env < 2^k →
    (∀ i, c+1+k < i → i ≤ c+1+k+rise+1 → m i=none) →
    ∃ ticks high u, ∃ out : List Bool, high ≤ max pk (c+1+k+rise+2) ∧ Outside u m c k ∧
      out.length=k ∧ SearchCounter.number out=(openTerm leaf depth right).eval env ∧
      SearchCounter.Field u (c+1) out ∧ ∀ extra,
        travelRun (sequence sumMachine service) w (ticks+extra)
          (beginAt (sequence sumMachine service) pos g tm pk m) =
        liftConfig (simState sumMachine.states) (travelRun service w extra
          (beginAt service (pos+(Encoding.encodeTerm (openTerm leaf depth right)).length) c (tm+ticks) high u)) := by
  dsimp only
  intro zeros fits free
  obtain ⟨t,high,u,out,bound,ex,len,num,field,run⟩ :=
    evaluate_sum layout w leaf depth right pos k tm pk room width read zeros fits free
  have nextFit := read.2.1
  exact ⟨t,high,u,out,bound,ex,len,num,field,fun extra =>
    timed_handoff sumMachine service w pos g tm pk _ _ high t extra m u true (by omega) room run⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum
