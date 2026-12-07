module

public import PresburgerUniversalLoop

/-! Finite run prefixes of the blank-tape universal interpreter, with uniform resource bounds. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.UniversalDispatch.Sense.Frontier.Loop.FullRun

def cycleBudget (L horizon : Nat) := 40*L+12*horizon+100

def spaceBudget (L horizon : Nat) := 2*(workBase L+horizon+1)+L+3

def startup (p : TapeMachine.Program) (w : TapeMachine.Word) := Boot.setupTime w.length p.states

def elapsed (p : TapeMachine.Program) (w : TapeMachine.Word) (u : Nat) :=
  let b := workBase w.length
  travelRun interpreter w u (coreFrame 0 true (p.states+2) (2*b) (startup p w)
    (2*(b+1)+1) (Boot.initialized w))

theorem elapsed_add (p : TapeMachine.Program) (w : TapeMachine.Word) (u v : Nat) :
    elapsed p w (u+v)=travelRun interpreter w v (elapsed p w u) :=
  travel_add interpreter w u v _

theorem blank_elapsed (p : TapeMachine.Program) (pad : TapeMachine.Word) (u : Nat) :
    let w := description p ++ pad
    TapeMachine.after fromBlank w (startup p w+u)=Boot.inside (elapsed p w u) :=
  initialized_loop p pad u

theorem rank_bound (p : TapeMachine.Program) (pad : TapeMachine.Word) (s : Fin p.states)
    (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    RankWriter.rowRank s sym v ≤ (description p ++ pad).length := by
  obtain ⟨pre,post,keys,len⟩ := RankWriter.rank_split s sym v
  have count := row_count_le_tokens (tableOf p) pre
  rw [← len,layout_word p pre post (s,sym,v) keys pad]
  simp only [skipped,List.length_append]
  omega

theorem sense_bound (a b : Nat) (sym : TapeMachine.InputSymbol) :
    HaltCycle.haltCost a b sym ≤ 4*b+6 := by
  cases sym <;> simp only [HaltCycle.haltCost] <;> omega

theorem fetch_bound (L K a j d r e off : Nat) (sym : TapeMachine.InputSymbol)
    (distance : j+d≤K) (rankFit : r≤L) (endFit : e≤L+1) (offFit : off≤L) :
    fetchTicks a (workBase L+j) (d+1) r e off sym + (4*(workBase L+j)+50) ≤ cycleBudget L K := by
  have hs := sense_bound a (workBase L+j) sym
  unfold fetchTicks seekTime RankWriter.buildTime refillTime returnCost cycleBudget
  unfold workBase at *
  omega

def imageAt {n : Nat} (w : TapeMachine.Word) (c : TapeMachine.Config n) :=
  marked (MarkerMove.anchor c.inputPos) (workBase w.length+c.workPos) (splitMemory w c.tape)

/-- At a live checkpoint the source head points to the current unary state field.
The frontier advances once per simulated move, including a stationary move. -/
def View (p : TapeMachine.Program) (w : TapeMachine.Word) (k u pk : Nat)
    (c : TapeMachine.Config p.states) : Sum (Fin p.states) Bool → Prop
  | .inl s =>
    let f := workBase w.length+k+1
    c.inputPos≤w.length+1 ∧ c.workPos≤k ∧ (∀ z, k<z → c.tape z=none) ∧
    2*f+1≤pk ∧ ∃ pos, Reads w pos (Encoding.encodeIndex s.val) ∧
    elapsed p w u = coreFrame 0 (decide (c.inputPos=0)) pos (2*(workBase w.length+c.workPos))
      (startup p w+u) pk (tagged (imageAt w c) f)
  | .inr ans =>
    ∃ pos x m, elapsed p w u=atCell (.inr ans) pos x (startup p w+u) pk m

def Checkpoint (p : TapeMachine.Program) (w : TapeMachine.Word) (K k : Nat)
    (c : TapeMachine.Config p.states) :=
  ∃ u pk, u≤k*cycleBudget w.length K ∧ pk ≤ spaceBudget w.length K ∧ View p w k u pk c c.control

theorem initial_checkpoint (p : TapeMachine.Program) (pad : TapeMachine.Word) (K : Nat) :
    let w := description p ++ pad
    Checkpoint p w K 0 (TapeMachine.initial p) := by
  let w := description p ++ pad
  let b := workBase w.length
  have spaceFit : 2*(b+1)+1 ≤ spaceBudget w.length K := by
    change 2*(b+1)+1 ≤ 2*(b+K+1)+w.length+3
    omega
  exact ⟨0,2*(b+1)+1,Nat.zero_le _,spaceFit,Nat.zero_le _,Nat.le_refl 0,
    fun _ _ => rfl,Nat.le_refl _,p.states+2,(Boot.header_fields p pad).2,rfl⟩

/-- Advance a live checkpoint through one ordinary instruction. The bound K
is fixed for this induction so that per-step costs add with a common factor. -/
theorem live_step (p : TapeMachine.Program) (pad : TapeMachine.Word) (K k u pk : Nat)
    (c : TapeMachine.Config p.states) (s : Fin p.states)
    (within : k<K) (spent : u≤k*cycleBudget (description p ++ pad).length K)
    (space : pk ≤ spaceBudget (description p ++ pad).length K)
    (view : View p (description p ++ pad) k u pk c (.inl s)) :
    let w := description p ++ pad
    Checkpoint p w K (k+1) (TapeMachine.perform w c
      (p.transition s (TapeMachine.scanInput w c.inputPos) (c.tape c.workPos))) := by
  let w := description p ++ pad
  let i := c.inputPos
  let j := c.workPos
  let a := MarkerMove.anchor i
  let b := workBase w.length+j
  let d := k-j
  let f := workBase w.length+k+1
  let sym := TapeMachine.scanInput w i
  let v := c.tape j
  let r := RankWriter.rowRank s sym v
  let tm := startup p w+u
  let hi := max (max pk (2*f+1+r+1)) (2*f+3)
  change Checkpoint p w K (k+1) (TapeMachine.perform w c (p.transition s sym v))
  obtain ⟨fit,near,unused,reserve,pos,field,path⟩ := view
  change j≤k at near
  change i≤w.length+1 at fit
  change 2*f+1≤pk at reserve
  change Reads w pos (Encoding.encodeIndex s.val) at field
  change elapsed p w u = coreFrame 0 (decide (i=0)) pos (2*b) tm pk (tagged (imageAt w c) f) at path
  have frontierEq : b+d+1=f := by dsimp only [b,d,f]; omega
  have rawFit : a<workBase w.length := by dsimp only [a,MarkerMove.anchor,workBase]; omega
  have clean : ∀ x, 2*f≤x → imageAt w c x=none := by
    intro x hx
    apply blank_suffix w c.tape a j (k+1) rawFit (by omega) (fun z hz => unused z (by omega)) x
    simpa only [f,Nat.add_assoc] using hx
  have blank : ∀ x, 2*(b+d+1)≤x → imageAt w c x=none := by rw [frontierEq]; exact clean
  obtain ⟨key,off,flag,offFit,row,get⟩ :=
    sensed_opcode p s pad w c.tape i j d pos tm pk fit field
      (show 2*(b+d+1)+1≤pk by rw [frontierEq]; exact reserve) blank
  let ft := fetchTicks a b (d+1) r (pos+s.val) off sym
  let mem := tagged (imageAt w c) (f+1)
  change travelRun interpreter w ft
    (coreFrame 0 (decide (i=0)) pos (2*b) tm pk (tagged (imageAt w c) (b+d+1))) =
    atCell (.inl (bankState key (readSlot 0))) (off+1) (2*b) (tm+ft)
      (max (max pk (2*(b+d+1)+1+r+1)) (2*(b+d+1)+3)) (tagged (imageAt w c) ((b+d+1)+1)) at get
  rw [frontierEq] at get
  have fetched : elapsed p w (u+ft)=
      atCell (.inl (bankState key (readSlot 0))) (off+1) (2*b) (tm+ft) hi mem := by
    rw [elapsed_add,path]
    exact get
  change Reads w (off+1) (actionWord (p.transition s sym v)) at row
  have rankFit : r≤w.length := rank_bound p pad s sym v
  have endFit := (RankWriter.field_end w s.val pos field).2
  have timeFit : ft+(4*b+50)≤cycleBudget w.length K :=
    fetch_bound w.length K a j d r (pos+s.val) off sym (by dsimp only [d]; omega) rankFit endFit offFit
  change u≤k*cycleBudget w.length K at spent
  change pk ≤ spaceBudget w.length K at space
  have spaceFit : hi ≤ spaceBudget w.length K := by
    apply max_le (max_le space ?_) ?_
    · dsimp only [spaceBudget,f]; omega
    · dsimp only [spaceBudget,f]; omega
  have budgetStep : (k+1)*cycleBudget w.length K=k*cycleBudget w.length K+cycleBudget w.length K :=
    Nat.succ_mul _ _
  cases act : p.transition s sym v with
  | halt ans =>
    rw [act] at row
    have stop := halting_opcode key ans w (off+1) (2*b) (tm+ft) hi mem row
    refine ⟨(u+ft)+1,hi,by rw [budgetStep]; omega,spaceFit,off+1,2*b,mem,?_⟩
    have reached := (elapsed_add p w (u+ft) 1).trans
      ((congrArg (travelRun interpreter w 1) fetched).trans stop)
    have clockEq : (tm+ft)+1 = startup p w+((u+ft)+1) := by dsimp only [tm]; omega
    exact reached.trans (congrArg
      (fun clock => atCell (n:=interpreter.states) (.inr ans) (off+1) (2*b) clock hi mem) clockEq)
  | move next write di dw =>
    rw [act] at row
    have far : b<f := by dsimp only [b,f]; omega
    have enough : 2*(f+1)+1≤hi := by dsimp only [hi]; omega
    obtain ⟨move,field'⟩ := moving_opcode next key write di dw w w c.tape i j (off+1) f
      (tm+ft) hi row flag fit far (by omega)
    let mt := 5+MoveCycle.moveTicks w i j di dw
    have cost := MoveCycle.moveTicks_le w i j di dw
    change MoveCycle.moveTicks w i j di dw≤4*b+45 at cost
    have total : u+ft+mt≤(k+1)*cycleBudget w.length K := by
      rw [budgetStep]
      dsimp only [mt]
      omega
    have near' := TapeMachine.shift_le j dw
    refine ⟨u+ft+mt,hi,total,spaceFit,min_le_right _ _,by change TapeMachine.shift j dw≤k+1; omega,
      ?_,?_,(off+1)+4,field',?_⟩
    · intro z hz
      change (if z=j then write else c.tape z)=none
      rw [ite_eq_right (show z≠j by omega)]
      exact unused z (by omega)
    · simpa only [f,Nat.add_assoc] using enough
    · let nextConfig := TapeMachine.perform w c (.move next write di dw)
      let finish (clock : Nat) := coreFrame 0 (decide (nextConfig.inputPos=0)) ((off+1)+4)
        (2*(workBase w.length+nextConfig.workPos)) clock hi (tagged (imageAt w nextConfig) (f+1))
      have step : travelRun interpreter w mt
          (atCell (.inl (bankState key (readSlot 0))) (off+1) (2*b) (tm+ft) hi mem) =
          finish ((tm+ft)+mt) := move
      have reached := (elapsed_add p w (u+ft) mt).trans
        ((congrArg (travelRun interpreter w mt) fetched).trans step)
      have clockEq : (tm+ft)+mt = startup p w+((u+ft)+mt) := by dsimp only [tm]; omega
      exact reached.trans (congrArg finish clockEq)

theorem run_prefix (p : TapeMachine.Program) (pad : TapeMachine.Word) (K k : Nat) (limit : k≤K) :
    let w := description p ++ pad
    Checkpoint p w K k (TapeMachine.after p w k) := by
  let w := description p ++ pad
  induction k with
  | zero => exact initial_checkpoint p pad K
  | succ k ih =>
    let c := TapeMachine.after p w k
    obtain ⟨u,pk,spent,space,view⟩ := ih (Nat.le_trans (Nat.le_succ _) limit)
    change View p w k u pk c c.control at view
    change Checkpoint p w K (k+1) (TapeMachine.tick p w c)
    cases ctl : c.control with
    | inl s =>
      rw [ctl] at view
      rw [TapeMachine.tick,ctl]
      exact live_step p pad K k u pk c s (by omega) spent space view
    | inr ans =>
      rw [ctl] at view
      have fixed : TapeMachine.tick p w c=c := by simp only [TapeMachine.tick,ctl]
      rw [fixed]
      refine ⟨u,pk,?_,space,?_⟩
      · change u≤k*cycleBudget w.length K at spent
        rw [Nat.succ_mul]
        omega
      · rw [ctl]
        exact view

/-- Every ordinary halt on the padded self-description has the same physical
verdict from blank tape, with a polynomial time bound and linear space bound. -/
theorem halts_from_blank (p : TapeMachine.Program) (pad : TapeMachine.Word)
    (ans : Bool) (t s : Nat) (halt : TapeMachine.Halts p (description p ++ pad) ans t s) :
    let w := description p ++ pad
    ∃ time space, TapeMachine.Halts fromBlank w ans time space ∧
      time ≤ startup p w+t*cycleBudget w.length t ∧ space ≤ spaceBudget w.length t := by
  let w := description p ++ pad
  obtain ⟨u,pk,spent,space,view⟩ := run_prefix p pad t t (Nat.le_refl t)
  obtain ⟨verdict,_,_⟩ := halt
  rw [verdict] at view
  obtain ⟨pos,x,mem,path⟩ := view
  have atStop := blank_elapsed p pad u
  change TapeMachine.after fromBlank w (startup p w+u)=Boot.inside (elapsed p w u) at atStop
  rw [path] at atStop
  refine ⟨startup p w+u,pk,?_,Nat.add_le_add_left spent _,space⟩
  change (TapeMachine.after fromBlank w (startup p w+u)).control=.inr ans ∧
    (TapeMachine.after fromBlank w (startup p w+u)).clock=startup p w+u ∧
    (TapeMachine.after fromBlank w (startup p w+u)).peak=pk
  rw [atStop]
  exact ⟨rfl,rfl,rfl⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.UniversalDispatch.Sense.Frontier.Loop.FullRun
