module

public import PresburgerUniversalSense

/-! Start the universal sensing and dispatch machine on its own physical input.
The input format is the original unary header, row table and arbitrary padding.
The copy pass writes every source token, including the padding, as four bits. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.UniversalDispatch.Sense.Boot

def copyWord : TapeMachine.InputSymbol → TapeMachine.Word
  | .token t => [t]
  | _ => []

def copyTable : Table where
  word := copyWord
  cap := 4
  bound sym := by
    rw [bits_length]
    cases sym with
    | token t => exact Nat.le_refl 4
    | leftEnd => exact Nat.zero_le _
    | rightEnd => exact Nat.zero_le _

def copySchedule : Schedule := ⟨[],copyTable⟩

theorem suffix_copy (w : TapeMachine.Word) : BlockWriter.suffixWord copyTable w=w := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    change t :: BlockWriter.suffixWord copyTable ts = t :: ts
    rw [ih]

theorem copy_tokens (w : TapeMachine.Word) : words copyTable w []=w := by
  exact suffix_copy w

def rawCopy := DispatchWriter.program copySchedule
def copier := MarkedWriter.machine rawCopy
def copyTime (L : Nat) := 9*L+5
def emptyWork : Memory := fun _ => none
def initialTape (w : TapeMachine.Word) :=
  marked 0 (workBase w.length) (splitMemory w emptyWork)

theorem raw_copy (w : TapeMachine.Word) :
    TapeMachine.after rawCopy w (5*w.length+2) =
      view (.inr true) (w.length+1) (bits w) (5*w.length+2) := by
  have d := duration_exact copyTable w []
  have cost : DispatchWriter.duration copyTable w []=5*w.length+2 := by
    simpa only [copy_tokens,List.length_nil,Nat.zero_mul,Nat.add_zero,
      show 4*w.length+w.length=5*w.length by omega] using d
  have h := schedule_run copySchedule w
  change TapeMachine.after rawCopy w (DispatchWriter.duration copyTable w []) =
    view (.inr true) (w.length+1) (bits (words copyTable w [])) (DispatchWriter.duration copyTable w []) at h
  simpa only [cost,copy_tokens] using h

theorem copy_run (w : TapeMachine.Word) :
    let b := workBase w.length
    TapeMachine.after copier w (copyTime w.length) =
      atCell (.inr true) (w.length+1) (2*b) (copyTime w.length) (2*b+1) (initialTape w) := by
  have h := MarkedWriter.completed rawCopy (MarkedWriter.schedule_forward copySchedule) w
    (5*w.length+2) (w.length+1) (bits w) (raw_copy w)
  have imageEq : splitMemory w emptyWork=image (bits w) := initial_image w
  have clock : (5*w.length+2)+4*w.length+3=copyTime w.length := by unfold copyTime; omega
  have addr : 2*(4*w.length)+2=2*workBase w.length := by unfold workBase; omega
  change TapeMachine.after copier w (copyTime w.length) =
    MarkedWriter.snap (.inr true) (w.length+1) (2*workBase w.length) (copyTime w.length)
      (marked 0 (workBase w.length) (splitMemory w emptyWork))
  rw [imageEq]
  simpa only [bits_length,clock,addr,workBase,copier] using h

theorem run_after (p : TapeMachine.Program) (w : TapeMachine.Word) (t u : Nat) :
    travelRun p w t (TapeMachine.after p w u)=TapeMachine.after p w (u+t) := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    change travelRun p w t (TapeMachine.after p w (u+1))=_
    rw [ih,show u+1+t=u+(t+1) by omega]

def rewinder := withEntry RankWriter.writer (RankWriter.pc 49)

theorem rewind_run (w : TapeMachine.Word) (m : Memory) (x tm pk pos : Nat)
    (valid : x+1≤pk) (fit : pos≤w.length+1) :
    travelRun rewinder w (pos+1) (beginAt rewinder pos x tm pk m) =
      atCell (.inr true) 0 x (tm+(pos+1)) pk m := by
  let start := atCell (.inl (RankWriter.pc 49)) pos x tm pk m
  exact (entry_run RankWriter.writer (RankWriter.pc 49) w (pos+1) start).trans
    ((writer_agrees w (pos+1) start).trans (RankWriter.rewind_input w m x tm pk pos valid fit))

/-- From the left endmarker, advance onto the header and visit the even
frontier slot two physical cells beyond the work marker. Then skip the first
unary field, leaving the source pointer on the initial-state field. -/
def headerCode (q : Fin 6) (sym : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 6 :=
  match q.val with
  | 0 => .move 1 v .right .right
  | 1 => .move 2 v .stay .right
  | 2 => .move 3 (some true) .stay .left
  | 3 => .move 4 v .stay .left
  | 4 => match sym with
    | .token .indexStep => .move 4 v .right .stay
    | .token .indexEnd => .move 5 v .right .stay
    | _ => .halt false
  | _ => .halt true

def header : TapeMachine.Program := ⟨6,(0 : Fin 6),headerCode⟩

theorem header_step (w : TapeMachine.Word) (q r : Fin 6) (pos x tm pk : Nat) (m m' : Memory)
    (v : Option Bool) (di dw : TapeMachine.Motion) (pos' x' pk' : Nat)
    (act : headerCode q (TapeMachine.scanInput w pos) (m x)=.move r v di dw)
    (input : min (TapeMachine.shift pos di) (w.length+1)=pos')
    (head : TapeMachine.shift x dw=x') (peak : max pk (x'+1)=pk') (mem : store m x v=m') :
    TapeMachine.tick header w (atCell (.inl q) pos x tm pk m) =
      atCell (.inl r) pos' x' (tm+1) pk' m' := by
  change TapeMachine.perform w (atCell (.inl q) pos x tm pk m)
    (headerCode q (TapeMachine.scanInput w pos) (m x)) = _
  rw [act]
  change atCell (.inl r) (min (TapeMachine.shift pos di) (w.length+1)) (TapeMachine.shift x dw)
    (tm+1) (max pk (TapeMachine.shift x dw+1)) (store m x v) = _
  rw [input,head,peak,mem]

theorem install_tag (w : TapeMachine.Word) (b tm : Nat) (m : Memory) :
    travelRun header w 4 (beginAt header 0 (2*b) tm (2*b+1) m) =
      atCell (.inl (4 : Fin 6)) 1 (2*b) (tm+4) (2*(b+1)+1) (tagged m (b+1)) := by
  let x := 2*b
  let f := 2*(b+1)
  let m' := tagged m (b+1)
  have geometry : f=x+2 := by dsimp only [f,x]; omega
  have one : min 1 (w.length+1)=1 := min_eq_left (by omega)
  have a := header_step w 0 1 0 x tm (x+1) m m (m x) .right .right 1 (x+1) (x+2)
    rfl one rfl (max_eq_right (by omega)) (keep_cell _ _)
  have bstep := header_step w 1 2 1 (x+1) (tm+1) (x+2) m m (m (x+1)) .stay .right 1 f (f+1)
    rfl one geometry.symm (max_eq_right (by omega)) (keep_cell _ _)
  have c := header_step w 2 3 1 f (tm+2) (f+1) m m' (some true) .stay .left 1 (x+1) (f+1)
    rfl one (by change f-1=x+1; omega) (max_eq_left (by omega)) rfl
  have d := header_step w 3 4 1 (x+1) (tm+3) (f+1) m' m' (m' (x+1)) .stay .left 1 x (f+1)
    rfl one (by change x+1-1=x; omega) (max_eq_left (by omega)) (keep_cell _ _)
  change TapeMachine.tick header w (TapeMachine.tick header w (TapeMachine.tick header w
    (TapeMachine.tick header w (atCell (.inl (0 : Fin 6)) 0 x tm (x+1) m)))) = _
  let tick := TapeMachine.tick header w
  have two := (congrArg tick a).trans bstep
  have three := (congrArg tick two).trans c
  exact (congrArg tick three).trans d

theorem skip_field (w : TapeMachine.Word) (n pos x tm pk : Nat) (m : Memory)
    (field : Reads w pos (Encoding.encodeIndex n)) (room : x+1≤pk) :
    travelRun header w (n+2) (atCell (.inl (4 : Fin 6)) pos x tm pk m) =
      atCell (.inr true) (pos+n+1) x (tm+(n+2)) pk m := by
  induction n generalizing pos tm with
  | zero =>
    obtain ⟨seen,fit,_⟩ := field
    have act : headerCode 4 (TapeMachine.scanInput w pos) (m x)=
        .move 5 (m x) .right .stay := by rw [seen]; rfl
    have step := header_step w 4 5 pos x tm pk m m (m x) .right .stay (pos+1) x pk
      act (min_eq_left fit) rfl (max_eq_left room) (keep_cell _ _)
    rw [travel_two,step]; rfl
  | succ n ih =>
    obtain ⟨seen,fit,rest⟩ := field
    have act : headerCode 4 (TapeMachine.scanInput w pos) (m x)=
        .move 4 (m x) .right .stay := by rw [seen]; rfl
    have step := header_step w 4 4 pos x tm pk m m (m x) .right .stay (pos+1) x pk
      act (min_eq_left fit) rfl (max_eq_left room) (keep_cell _ _)
    change travelRun header w (n+2) (TapeMachine.tick header w
      (atCell (.inl (4 : Fin 6)) pos x tm pk m))=_
    have path := (congrArg (travelRun header w (n+2)) step).trans (ih (pos+1) (tm+1) rest)
    have inputEq : (pos+1)+n+1 = pos+(n+1)+1 := by omega
    have clockEq : (tm+1)+(n+2) = tm+((n+1)+2) := by omega
    rw [inputEq,clockEq] at path
    exact path

theorem header_run (w : TapeMachine.Word) (n b tm : Nat) (m : Memory)
    (field : Reads w 1 (Encoding.encodeIndex n)) :
    travelRun header w (n+6) (beginAt header 0 (2*b) tm (2*b+1) m) =
      atCell (.inr true) (n+2) (2*b) (tm+(n+6)) (2*(b+1)+1) (tagged m (b+1)) := by
  let pk := 2*(b+1)+1
  have skip := skip_field w n 1 (2*b) (tm+4) pk (tagged m (b+1)) field (by dsimp only [pk]; omega)
  let start := beginAt header 0 (2*b) tm (2*b+1) m
  have path := (travel_add header w 4 (n+2) start).trans
    ((congrArg (travelRun header w (n+2)) (install_tag w b tm m)).trans skip)
  have duration : n+6 = 4+(n+2) := by omega
  have inputEq : 1+n+1 = n+2 := by omega
  have clockEq : (tm+4)+(n+2) = tm+(n+6) := by omega
  rw [inputEq,clockEq] at path
  exact (congrArg (fun fuel => travelRun header w fuel start) duration).trans path

theorem index_len (n : Nat) : (Encoding.encodeIndex n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Encoding.encodeIndex,List.length_cons,ih]

theorem header_fields (p : TapeMachine.Program) (pad : TapeMachine.Word) :
    let w := description p ++ pad
    Reads w 1 (Encoding.encodeIndex p.states) ∧ Reads w (p.states+2) (Encoding.encodeIndex p.start.val) := by
  let body := rowsWord (tableOf p) (Dispatch.keys p.states)
  let first := Encoding.encodeIndex p.states
  let second := Encoding.encodeIndex p.start.val
  have a := reads_segment first (second++(body++pad)) []
  have b := reads_segment second (body++pad) first
  simpa only [description,List.append_assoc,List.nil_append,List.length_nil,Nat.zero_add,
    first,second,body,index_len] using And.intro a b

def initialized (w : TapeMachine.Word) := tagged (initialTape w) (workBase w.length+1)
def setupTime (L n : Nat) := 10*L+n+13

/-- Link the handoff directly to a caller-supplied continuation. -/
def attach (k : TapeMachine.Program) := sequence copier (sequence rewinder (sequence header k))

def inside {n : Nat} (c : TapeMachine.Config n) :=
  liftConfig (simState copier.states) (liftConfig (simState rewinder.states)
    (liftConfig (simState header.states) c))

theorem from_blank (p : TapeMachine.Program) (w : TapeMachine.Word) (t : Nat) :
    travelRun p w t (beginAt p 0 0 0 1 emptyWork)=TapeMachine.after p w t := by
  exact (run_after p w t 0).trans (congrArg (TapeMachine.after p w) (Nat.zero_add t))

theorem start_run (k : TapeMachine.Program) (w : TapeMachine.Word) (n extra : Nat)
    (field : Reads w 1 (Encoding.encodeIndex n)) :
    let b := workBase w.length
    let tm := setupTime w.length n
    TapeMachine.after (attach k) w (tm+extra) =
      inside (travelRun k w extra (beginAt k (n+2) (2*b) tm (2*(b+1)+1) (initialized w))) := by
  let b := workBase w.length
  let t := copyTime w.length
  let u := (w.length+1)+1
  let v := n+6
  let m := initialTape w
  let pk := 2*b+1
  let tailProg := sequence header k
  let midProg := sequence rewinder tailProg
  have copy : travelRun copier w t (beginAt copier 0 0 0 1 emptyWork) =
      atCell (.inr true) (w.length+1) (2*b) (0+t) pk m := by
    simpa only [Nat.zero_add] using (from_blank copier w t).trans (copy_run w)
  have rewind := rewind_run w m (2*b) t pk (w.length+1) (Nat.le_refl _) (Nat.le_refl _)
  have prep := header_run w n b (t+u) m field
  have h₁ := timed_handoff copier midProg w 0 0 0 1 (w.length+1) (2*b) pk t (u+(v+extra))
    emptyWork m true (Nat.zero_le _) (Nat.le_refl _) copy
  simp only [Nat.zero_add] at h₁
  have h₂ := timed_handoff rewinder tailProg w (w.length+1) (2*b) t pk 0 (2*b) pk u (v+extra)
    m m true (Nat.le_refl _) (Nat.le_refl _) rewind
  have h₃ := timed_handoff header k w 0 (2*b) (t+u) pk (n+2) (2*b) (2*(b+1)+1) v extra
    m (initialized w) true (Nat.zero_le _) (Nat.le_refl _) prep
  have clock : (t+u)+v=setupTime w.length n := by dsimp only [t,u,v,copyTime,setupTime]; omega
  have total : setupTime w.length n+extra=t+(u+(v+extra)) := by rw [←clock]; omega
  change TapeMachine.after (attach k) w (setupTime w.length n+extra)=_
  rw [total,←from_blank]
  change travelRun (sequence copier midProg) w (t+(u+(v+extra)))
    (beginAt (sequence copier midProg) 0 0 0 1 emptyWork)=_
  rw [h₁,h₂,h₃,clock]; rfl

def universalStart := attach sensingMachine

theorem self_start (p : TapeMachine.Program) (pad : TapeMachine.Word) (extra : Nat) :
    let w := description p ++ pad
    let b := workBase w.length
    let t := setupTime w.length p.states
    TapeMachine.after universalStart w (t+extra) =
      inside (travelRun sensingMachine w extra (atCell (.inl (initialControl true))
        (p.states+2) (2*b) t (2*(b+1)+1) (initialized w))) :=
  start_run sensingMachine (description p ++ pad) p.states extra (header_fields p pad).1

theorem initial_blank_suffix (w : TapeMachine.Word) :
    ∀ x, 2*(workBase w.length+1)≤x → initialTape w x=none := by
  intro x bound
  exact blank_suffix w emptyWork 0 0 1 (by unfold workBase; omega) (by decide)
    (fun _ _ => rfl) x bound

/-- The first row uses p.start, the left endmarker and a blank work cell.
The original source, including its padding, is the simulated input. -/
theorem first_row (p : TapeMachine.Program) (pad : TapeMachine.Word) :
    let w := description p ++ pad
    let b := workBase w.length
    let init := setupTime w.length p.states
    let sense := HaltCycle.haltCost 0 b .leftEnd
    let r := RankWriter.rowRank p.start .leftEnd none
    let build := RankWriter.buildTime r (p.states+2+p.start.val)
    let high := max (2*(b+1)+1) (2*(b+1)+1+r+1)
    ∃ key : Fin sensor.states, ∃ pre post,
      Dispatch.keys p.states=pre++(p.start,TapeMachine.InputSymbol.leftEnd,(none : Option Bool))::post ∧
      pre.length=r ∧ ∀ extra : Nat,
        let off := (skipped p pre).length
        let back := off+2+returnCost r 1
        let ticks := sense+(seekTime 1+(build+(back+extra)))
        TapeMachine.after universalStart w (init+ticks) =
          inside (liftConfig (bankState key) (embed (steps w extra (entryFrame true (off+1) (2*b)
            ((((init+sense)+seekTime 1)+build)+back) high (initialTape w))))) := by
  let w := description p ++ pad
  let init := setupTime w.length p.states
  let b := workBase w.length
  let pos := p.states+2
  let r := RankWriter.rowRank p.start .leftEnd none
  obtain ⟨key,pre,post,keys,len,path⟩ := sensed_row p p.start pad w emptyWork 0 0 0 pos init
    (2*(b+1)+1) (Nat.zero_le _) (header_fields p pad).2 (Nat.le_refl _) (initial_blank_suffix w)
  refine ⟨key,pre,post,keys,len,?_⟩
  intro extra
  let back := (skipped p pre).length+2+returnCost r 1
  let t := HaltCycle.haltCost 0 b .leftEnd +
    (seekTime 1+(RankWriter.buildTime r (pos+p.start.val)+(back+extra)))
  exact (self_start p pad t).trans (congrArg inside (path extra))
end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.UniversalDispatch.Sense.Boot
