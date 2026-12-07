module

public import PresburgerUniversalRowSeek

/-! Build the unary row counter from the original code's unary state field.
The two previously sensed symbols select a finite entry state. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.RankWriter

def inputNumber : TapeMachine.InputSymbol → Nat
  | .leftEnd => 0
  | .rightEnd => 1
  | .token t => 2+(ComputabilityFoundation.tokenToFin t).val

def workNumber : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

def digit (a : TapeMachine.InputSymbol) (v : Option Bool) := 3*inputNumber a + workNumber v

def rowRank {n : Nat} (s : Fin n) (a : TapeMachine.InputSymbol) (v : Option Bool) :=
  48*s.val + digit a v

def blockRows {n : Nat} (s : Fin n) : List (Dispatch.Key n) :=
  Dispatch.inputAlphabet.flatMap fun a => Dispatch.workAlphabet.map fun v => (s,a,v)

theorem digit_lt (a : TapeMachine.InputSymbol) (v : Option Bool) : digit a v < 48 := by
  have hv : workNumber v ≤ 2 := by cases v with | none => decide | some b => cases b <;> decide
  have ha : inputNumber a < 16 := by
    cases a with
    | leftEnd => decide
    | rightEnd => decide
    | token t =>
      have ht := (ComputabilityFoundation.tokenToFin t).isLt
      change 2 + (ComputabilityFoundation.tokenToFin t).val < 16
      omega
  unfold digit
  omega

theorem controls_split (n : Nat) (s : Fin n) :
    ∃ pre post, Dispatch.controls n = pre ++ s::post ∧ pre.length=s.val := by
  induction n with
  | zero => exact Fin.elim0 s
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) s
    · exact ⟨[],(Dispatch.controls n).map Fin.succ,rfl,rfl⟩
    · obtain ⟨pre,post,eqn,sz⟩ := ih i
      refine ⟨0::pre.map Fin.succ,post.map Fin.succ,?_,?_⟩
      · simp only [Dispatch.controls,eqn,List.map_append,List.map_cons,List.cons_append]
      · simpa only [List.length_cons,List.length_map,Fin.val_succ] using congrArg Nat.succ sz

theorem block_split {n : Nat} (s : Fin n) (a : TapeMachine.InputSymbol) (v : Option Bool) :
    let xs := blockRows s
    let d := digit a v
    xs = xs.take d ++ (s,a,v)::xs.drop (d+1) ∧ (xs.take d).length=d := by
  cases a with
  | leftEnd | rightEnd =>
    cases v with
    | none => exact ⟨rfl,rfl⟩
    | some b => cases b <;> exact ⟨rfl,rfl⟩
  | token t =>
    cases t <;> cases v <;> first | exact ⟨rfl,rfl⟩ | (rename_i b; cases b <;> exact ⟨rfl,rfl⟩)

theorem rank_split {n : Nat} (s : Fin n) (a : TapeMachine.InputSymbol) (v : Option Bool) :
    ∃ pre post, Dispatch.keys n = pre ++ (s,a,v)::post ∧ pre.length=rowRank s a v := by
  obtain ⟨ps,ss,hc,sz⟩ := controls_split n s
  obtain ⟨hb,hd⟩ := block_split s a v
  let low := (blockRows s).take (digit a v)
  let high := (blockRows s).drop (digit a v+1)
  refine ⟨ps.flatMap blockRows ++ low,high ++ ss.flatMap blockRows,?_,?_⟩
  · change (Dispatch.controls n).flatMap blockRows = _
    rw [hc,List.flatMap_append,List.flatMap_cons]
    change blockRows s = low ++ (s,a,v)::high at hb
    exact (congrArg (fun xs => ps.flatMap blockRows ++ (xs ++ ss.flatMap blockRows)) hb).trans
      (by simp only [List.append_assoc,List.cons_append])
  · have h := Dispatch.block_length ps blockRows 48 (fun _ => rfl)
    change low.length=digit a v at hd
    rw [List.length_append,h,sz,hd]
    unfold rowRank
    rw [Nat.mul_comm s.val 48]

abbrev WriterState := Fin 98

def pc (i : Nat) : WriterState := ⟨i%98,Nat.mod_lt _ (by decide)⟩

def rankCode (q : WriterState) (sym : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 98 :=
  if q.val=0 then
    match sym with
    | .token .indexStep => .move (pc 47) (some true) .right .right
    | .token .indexEnd => .move (pc 48) none .stay .left
    | _ => .halt false
  else if q.val<48 then .move (pc (q.val-1)) (some true) .stay .right
  else if q.val=48 then
    match v with
    | some true => .move (pc 48) v .stay .left
    | some false => .move (pc 49) v .stay .right
    | none => .halt false
  else if q.val=49 then
    match sym with
    | .leftEnd => .halt true
    | _ => .move (pc 49) v .left .stay
  else .move (pc (q.val-50)) (some false) .stay .right

def entry (a : TapeMachine.InputSymbol) (v : Option Bool) := pc (50+digit a v)

def writer : TapeMachine.Program := ⟨98,pc 50,rankCode⟩

def runWriter (w : TapeMachine.Word) : Nat → TapeMachine.Config 98 → TapeMachine.Config 98
  | 0,c => c
  | k+1,c => runWriter w k (TapeMachine.tick writer w c)

theorem run_join (w : TapeMachine.Word) (k l : Nat) (c : TapeMachine.Config 98) :
    runWriter w (k+l) c = runWriter w l (runWriter w k c) := by
  induction k generalizing c with
  | zero => simp only [Nat.zero_add,runWriter]
  | succ k ih => simpa only [Nat.succ_add,runWriter] using ih (TapeMachine.tick writer w c)

private theorem join_writer (w : TapeMachine.Word) (k l : Nat) {a b c : TapeMachine.Config 98}
    (first : runWriter w k a = b) (second : runWriter w l b = c) :
    runWriter w (k+l) a = c :=
  (run_join w k l a).trans ((congrArg (runWriter w l) first).trans second)

def marks (m : Memory) (x h : Nat) : Memory := fun j =>
  if x≤j ∧ j<x+h then some true else m j

theorem marks_zero (m : Memory) (x : Nat) : marks m x 0=m := by
  funext j
  simp only [marks,Nat.add_zero,ite_eq_right (show ¬(x≤j ∧ j<x) by omega)]

theorem marks_succ (m : Memory) (x h : Nat) :
    store (marks m x h) (x+h) (some true) = marks m x (h+1) := by
  funext j
  by_cases eqn : j=x+h
  · subst j
    simp [store,marks]
  · have same : (x≤j ∧ j<x+(h+1)) ↔ (x≤j ∧ j<x+h) := by omega
    simp only [store,ite_eq_right eqn,marks,same]

def front (m : Memory) (x tm pk : Nat) (q : WriterState) (pos h : Nat) :=
  atCell (.inl q) pos (x+h) (tm+h) (max pk (x+h+1)) (marks m x h)

theorem write_one (w : TapeMachine.Word) (m : Memory) (x tm pk : Nat) (q u : WriterState)
    (pos next h : Nat) (dir : TapeMachine.Motion)
    (action : ∀ v, rankCode q (TapeMachine.scanInput w pos) v = .move u (some true) dir .right)
    (shift : TapeMachine.shift pos dir = next) (fit : next ≤ w.length+1) :
    TapeMachine.tick writer w (front m x tm pk q pos h) = front m x tm pk u next (h+1) := by
  change TapeMachine.perform w (front m x tm pk q pos h)
    (rankCode q (TapeMachine.scanInput w pos) (marks m x h (x+h))) = _
  rw [action]
  change atCell (.inl u) (min (TapeMachine.shift pos dir) (w.length+1)) ((x+h)+1)
    ((tm+h)+1) (max (max pk (x+h+1)) ((x+h)+1+1)) (store (marks m x h) (x+h) (some true)) = _
  rw [shift,min_eq_left fit,marks_succ,max_assoc,max_eq_right (Nat.le_succ _)]
  simp only [front,Nat.add_assoc]
  rw [show (x+(h+1)).succ = x+(h+(1+1)) by omega]

theorem countdown (w : TapeMachine.Word) (m : Memory) (x tm pk pos : Nat) (fit : pos≤w.length+1)
    (d h : Nat) (bound : d<48) :
    runWriter w d (front m x tm pk (pc d) pos h) = front m x tm pk (pc 0) pos (h+d) := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    have act (v : Option Bool) : rankCode (pc (d+1)) (TapeMachine.scanInput w pos) v =
        .move (pc d) (some true) .stay .right := by
      have val : (pc (d+1)).val=d+1 := Nat.mod_eq_of_lt (show d+1<98 by omega)
      simp only [rankCode,val,ite_eq_right (show d+1≠0 by omega),ite_eq_left bound,Nat.add_sub_cancel]
    have step := write_one w m x tm pk (pc (d+1)) (pc d) pos pos h .stay act rfl fit
    change runWriter w d (TapeMachine.tick writer w _) = _
    rw [step,ih (h+1) (by omega)]
    exact congrArg (front m x tm pk (pc 0) pos) (by omega)

theorem field_run (w : TapeMachine.Word) (m : Memory) (x tm pk : Nat) (s pos h : Nat)
    (field : Reads w pos (Encoding.encodeIndex s)) :
    runWriter w (48*s) (front m x tm pk (pc 0) pos h) =
      front m x tm pk (pc 0) (pos+s) (h+48*s) := by
  induction s generalizing pos h with
  | zero => rfl
  | succ s ih =>
    obtain ⟨sym,fit,rest⟩ := field
    have step := write_one w m x tm pk (pc 0) (pc 47) pos (pos+1) h .right
      (by intro v; rw [sym]; rfl) rfl fit
    have span := countdown w m x tm pk (pos+1) fit 47 (h+1) (by decide)
    rw [show 48*(s+1)=48+48*s by omega,run_join]
    change runWriter w (48*s) (runWriter w 47 (TapeMachine.tick writer w _)) = _
    rw [step,span,ih (pos+1) (h+1+47) rest]
    have he : pos+1+s=pos+(s+1) := by omega
    have hf : h+1+47+48*s=h+(48+48*s) := by omega
    rw [he,hf]

theorem field_end (w : TapeMachine.Word) (s pos : Nat) (field : Reads w pos (Encoding.encodeIndex s)) :
    TapeMachine.scanInput w (pos+s)=.token .indexEnd ∧ pos+s ≤ w.length+1 := by
  induction s generalizing pos with
  | zero => exact ⟨field.1,by have := field.2.1; omega⟩
  | succ s ih =>
    have h := ih (pos+1) field.2.2
    simpa only [show pos+1+s=pos+(s+1) by omega] using h

def resultTape (m : Memory) (g r : Nat) : Memory :=
  store (marks (store m g (some false)) (g+1) r) (g+1+r) none

theorem result_guard (m : Memory) (g r : Nat) : resultTape m g r g = some false := by
  simp only [resultTape,store,ite_eq_right (show g≠g+1+r by omega),marks,
    ite_eq_right (show ¬(g+1≤g ∧ g<g+1+r) by omega),ite_true]

theorem result_mark (m : Memory) (g r i : Nat) (h : i<r) : resultTape m g r (g+1+i)=some true := by
  simp only [resultTape,store,ite_eq_right (show g+1+i≠g+1+r by omega),marks,
    ite_eq_left (show g+1≤g+1+i ∧ g+1+i<g+1+r by omega)]

theorem result_end (m : Memory) (g r : Nat) : resultTape m g r (g+1+r)=none := by
  simp only [resultTape,store,ite_true]

theorem result_counter (m : Memory) (g r : Nat) : Counter (resultTape m g r) (g+1) r := by
  have aux (d i : Nat) (eqn : i+d=r) : Counter (resultTape m g r) (g+1+i) d := by
    induction d generalizing i with
    | zero =>
      have hi : i=r := by omega
      subst i
      exact result_end m g r
    | succ d ih =>
      refine ⟨result_mark m g r i (by omega),?_⟩
      have h := ih (i+1) (by omega)
      exact (show g+1+(i+1)=g+1+i+1 by omega) ▸ h
  exact aux r 0 (Nat.zero_add r)

theorem outside (m : Memory) (g r j : Nat) (h : j<g ∨ g+1+r<j) : resultTape m g r j=m j := by
  simp only [resultTape,store,ite_eq_right (show j≠g+1+r by omega),marks,
    ite_eq_right (show ¬(g+1≤j ∧ j<g+1+r) by omega),ite_eq_right (show j≠g by omega)]

theorem quiet (w : TapeMachine.Word) (m : Memory) (q u : WriterState) (pos next x y tm pk : Nat)
    (di dw : TapeMachine.Motion)
    (action : rankCode q (TapeMachine.scanInput w pos) (m x) = .move u (m x) di dw)
    (hi : TapeMachine.shift pos di=next) (hw : TapeMachine.shift x dw=y)
    (fit : next≤w.length+1) (room : y+1≤pk) :
    TapeMachine.tick writer w (atCell (.inl q) pos x tm pk m) =
      atCell (.inl u) next y (tm+1) pk m := by
  change TapeMachine.perform w (atCell (.inl q) pos x tm pk m)
    (rankCode q (TapeMachine.scanInput w pos) (m x)) = _
  rw [action]
  change atCell (.inl u) (min (TapeMachine.shift pos di) (w.length+1)) (TapeMachine.shift x dw)
    (tm+1) (max pk (TapeMachine.shift x dw+1)) (fun j => if j=x then m x else m j) = _
  rw [hi,hw,min_eq_left fit,max_eq_left room,keep_cell]

theorem rewind_input (w : TapeMachine.Word) (m : Memory) (x tm pk pos : Nat)
    (room : x+1≤pk) (fit : pos≤w.length+1) :
    runWriter w (pos+1) (atCell (.inl (pc 49)) pos x tm pk m) =
      atCell (.inr true) 0 x (tm+(pos+1)) pk m := by
  induction pos generalizing tm with
  | zero => rfl
  | succ i ih =>
    have act : rankCode (pc 49) (TapeMachine.scanInput w (i+1)) (m x) =
        .move (pc 49) (m x) .left .stay := by
      change rankCode (pc 49) (match w[i]? with
        | some t => TapeMachine.InputSymbol.token t
        | none => TapeMachine.InputSymbol.rightEnd) (m x) = _
      cases w[i]? <;> rfl
    have step := quiet w m (pc 49) (pc 49) (i+1) i x x tm pk .left .stay act rfl rfl (by omega) room
    have rest := ih (tm+1) (by omega)
    have path := (congrArg (runWriter w (i+1)) step).trans rest
    exact path.trans (congrArg (fun t => atCell (n := 98) (.inr true) 0 x t pk m)
      (show tm+1+(i+1) = tm+((i+1)+1) by omega))

theorem rewind_work (w : TapeMachine.Word) (m : Memory) (g r pos tm pk i : Nat)
    (fit : pos≤w.length+1) (room : g+1+r+1≤pk) (hi : i≤r) :
    let mem := resultTape m g r
    runWriter w (i+1) (atCell (.inl (pc 48)) pos (g+i) tm pk mem) =
      atCell (.inl (pc 49)) pos (g+1) (tm+(i+1)) pk mem := by
  let mem := resultTape m g r
  induction i generalizing tm with
  | zero =>
    have step := quiet w mem (pc 48) (pc 49) pos pos g (g+1) tm pk .stay .right
      (by rw [show mem g=some false from result_guard m g r]; rfl) rfl rfl fit (by omega)
    exact step
  | succ i ih =>
    have cell : mem (g+(i+1))=some true := by
      rw [show g+(i+1)=g+1+i by omega]
      exact result_mark m g r i (by omega)
    have step := quiet w mem (pc 48) (pc 48) pos pos (g+(i+1)) (g+i) tm pk .stay .left
      (by rw [cell]; rfl) rfl (by change g+(i+1)-1=g+i; omega) fit (by omega)
    have rest := ih (tm+1) (by omega)
    have path := (congrArg (runWriter w (i+1)) step).trans rest
    exact path.trans (congrArg (fun t => atCell (n := 98) (.inl (pc 49)) pos (g+1) t pk mem)
      (show tm+1+(i+1) = tm+((i+1)+1) by omega))

def buildTime (rank endPos : Nat) := 2*rank + endPos + 4

/-- Input starts on the encoded state field. The entry control contains the two observed symbols.
The writer installs its own left guard, clears the terminator, and restores both head positions
required by the row scanner. The scratch interval may initially contain arbitrary data. -/
theorem build_rank {n : Nat} (s : Fin n) (a : TapeMachine.InputSymbol) (v : Option Bool)
    (w : TapeMachine.Word) (m : Memory) (pos g tm pk : Nat) (room : g+1≤pk)
    (field : Reads w pos (Encoding.encodeIndex s.val)) :
    let r := rowRank s a v
    let cost := buildTime r (pos+s.val)
    runWriter w cost (atCell (.inl (entry a v)) pos g tm pk m) =
      atCell (.inr true) 0 (g+1) (tm+cost) (max pk (g+1+r+1)) (resultTape m g r) := by
  let d := digit a v
  let r := rowRank s a v
  let e := pos+s.val
  let mem := store m g (some false)
  let lastTime := tm+1+r
  let high := max pk (g+1+r+1)
  have hd : d<48 := digit_lt a v
  have val : (entry a v).val=50+d := Nat.mod_eq_of_lt (by change 50+d<98; omega)
  have first : rankCode (entry a v) (TapeMachine.scanInput w pos) (m g) =
      .move (pc d) (some false) .stay .right := by
    simp only [rankCode,val,ite_eq_right (show 50+d≠0 by omega),ite_eq_right (show ¬50+d<48 by omega),
      ite_eq_right (show 50+d≠48 by omega),ite_eq_right (show 50+d≠49 by omega),
      show 50+d-50=d by omega]
  obtain ⟨hend,hfit⟩ := field_end w s.val pos field
  have fit : pos≤w.length+1 := by omega
  have beginStep : TapeMachine.tick writer w (atCell (.inl (entry a v)) pos g tm pk m) =
      front mem (g+1) (tm+1) pk (pc d) pos 0 := by
    change TapeMachine.perform w _ (rankCode (entry a v) (TapeMachine.scanInput w pos) (m g)) = _
    rw [first]
    change atCell (.inl (pc d)) (min pos (w.length+1)) (g+1) (tm+1) (max pk (g+1+1)) mem = _
    simp only [front,Nat.add_zero,marks_zero,min_eq_left fit]
  have write := countdown w mem (g+1) (tm+1) pk pos fit d 0 hd
  simp only [Nat.zero_add] at write
  have body := field_run w mem (g+1) (tm+1) pk s.val pos d field
  have rankEq : d+48*s.val=r := Nat.add_comm _ _
  rw [rankEq] at body
  have clearStep : TapeMachine.tick writer w (front mem (g+1) (tm+1) pk (pc 0) e r) =
      atCell (.inl (pc 48)) e (g+r) (lastTime+1) high (resultTape m g r) := by
    have select (z : Option Bool) : rankCode (pc 0) (TapeMachine.scanInput w e) z =
        .move (pc 48) none .stay .left := by rw [show TapeMachine.scanInput w e=.token .indexEnd from hend]; rfl
    change TapeMachine.perform w (front mem (g+1) (tm+1) pk (pc 0) e r)
      (rankCode (pc 0) (TapeMachine.scanInput w e) (marks mem (g+1) r (g+1+r))) = _
    rw [select]
    change atCell (.inl (pc 48)) (min e (w.length+1)) (g+1+r-1) (lastTime+1)
      (max high (g+1+r-1+1)) (resultTape m g r) = _
    have hh : g+1+r+1≤high := Nat.le_max_right _ _
    rw [min_eq_left hfit,show g+1+r-1=g+r by omega,max_eq_left (by omega : g+r+1≤high)]
  have back := rewind_work w m g r e (lastTime+1) high r hfit (Nat.le_max_right _ _) (Nat.le_refl _)
  have backInput := rewind_input w (resultTape m g r) (g+1) (lastTime+1+(r+1)) high e
    ((Nat.le_max_right (g+1) (g+1+1)).trans
      (max_le_max room (by omega : g+1+1 ≤ g+1+r+1))) hfit
  let remaining := (r+1)+(e+1)
  have total : buildTime r e = (d+(48*s.val+(remaining+1)))+1 := by
    unfold buildTime remaining
    omega
  change runWriter w (buildTime r e) _ = _
  conv_lhs => rw [total]
  have rewound := join_writer w (r+1) (e+1) back backInput
  have cleared := (congrArg (runWriter w remaining) clearStep).trans rewound
  have scanned := join_writer w (48*s.val) (remaining+1) body cleared
  have written := join_writer w d (48*s.val+(remaining+1)) write scanned
  have path := (congrArg (runWriter w (d+(48*s.val+(remaining+1)))) beginStep).trans written
  have ht : lastTime+1+(r+1)+(e+1) = tm+buildTime r e := by unfold lastTime buildTime; omega
  exact path.trans (congrArg (fun t => atCell (n := 98) (.inr true) 0 (g+1) t high (resultTape m g r)) ht)

/-- Feed the tape produced by build_rank directly to the audited scanner. -/
theorem search_rank (p : TapeMachine.Program) (s : Fin p.states) (a : TapeMachine.InputSymbol)
    (v : Option Bool) (pad : TapeMachine.Word) (m : Memory) (g tm pk : Nat) :
    let r := rowRank s a v
    let built := resultTape m g r
    ∃ pre post, Dispatch.keys p.states=pre++(s,a,v)::post ∧ pre.length=r ∧
      let off := (skipped p pre).length
      walkRun (description p ++ pad) (off+2) (atCell (.inl scanner.start) 0 (g+1) tm
        (max pk (g+1+r+1)) built) =
        atCell (.inr true) (off+1) (g+1+r) (tm+(off+2)) (max pk (g+1+r+1)) built := by
  obtain ⟨pre,post,split,hr⟩ := rank_split s a v
  let r := rowRank s a v
  let high := max pk (g+1+r+1)
  have hh : g+1+r+1≤high := Nat.le_max_right _ _
  have counter : Counter (resultTape m g r) (g+1) pre.length := by
    rw [hr]; exact result_counter m g r
  have reached := seek_row p pre post (s,a,v) split pad (resultTape m g r) (g+1) tm high (by omega) counter
  dsimp only at reached
  rw [hr,max_eq_left hh] at reached
  exact ⟨pre,post,split,hr,reached⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.RankWriter
