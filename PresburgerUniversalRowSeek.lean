module

public import PresburgerDiagonalLanguage

/-! Stream through the unary header and skip a supplied unary number of
variable-length transition rows. On success the input head points to the
selected opcode and the work head points to the counter terminator. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek

abbrev State := Fin 8

def indexCode (loop exitState : State) (s : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 8 :=
  match s with
  | .token .indexStep => .move loop v .right .stay
  | .token .indexEnd => .move exitState v .right .stay
  | _ => .halt false

def tagCode (next : State) (s : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 8 :=
  match s with
  | .token .zero | .token .var | .token .succ => .move next v .right .stay
  | _ => .halt false

def code (q : State) (s : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 8 :=
  match q.val with
  | 0 =>
    match v with
    | none => .halt true
    | some false => .halt false
    | some true =>
      match s with
      | .token .zero | .token .var => .move 0 v .right .right
      | .token .add => .move 1 v .right .right
      | _ => .halt false
  | 1 => tagCode 2 s v
  | 2 => tagCode 3 s v
  | 3 => tagCode 4 s v
  | 4 => indexCode 4 0 s v
  | 5 => match s with
    | .leftEnd => .move 6 v .right .stay
    | _ => .halt false
  | 6 => indexCode 6 7 s v
  | _ => indexCode 7 0 s v

def scanner : TapeMachine.Program := ⟨8,5,code⟩

def walkRun (w : TapeMachine.Word) : Nat → TapeMachine.Config 8 → TapeMachine.Config 8
  | 0, c => c
  | t+1, c => walkRun w t (TapeMachine.tick scanner w c)

def stepDir (b : Bool) : TapeMachine.Motion := if b then .right else .stay

def stepPos (x : Nat) (b : Bool) : Nat := if b then x+1 else x

inductive Walk (m : Memory) : State → Nat → TapeMachine.Word → State → Nat → Prop where
  | nil (q : State) (x : Nat) : Walk m q x [] q x
  | cons {q u v : State} {x y : Nat} {tok : Encoding.Token} {tail : TapeMachine.Word}
      (b : Bool) (action : code q (.token tok) (m x) = .move u (m x) .right (stepDir b))
      (rest : Walk m u (stepPos x b) tail v y) : Walk m q x (tok::tail) v y

theorem walk_append {m : Memory} {q u v : State} {x y z : Nat} {a b : TapeMachine.Word}
    (h : Walk m q x a u y) (g : Walk m u y b v z) : Walk m q x (a++b) v z := by
  revert g
  induction h with
  | nil => exact fun g => g
  | cons flag action rest ih => exact fun g => Walk.cons flag action (ih g)

theorem walk_mono {m : Memory} {q u : State} {x y : Nat} {a : TapeMachine.Word}
    (h : Walk m q x a u y) : x ≤ y := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons q u v x y tok tail b action rest ih =>
    have hx : x ≤ stepPos x b := by cases b <;> simp [stepPos]
    exact hx.trans ih

def Reads (w : TapeMachine.Word) (i : Nat) : TapeMachine.Word → Prop
  | [] => True
  | t::ts => TapeMachine.scanInput w i = .token t ∧ i+1 ≤ w.length+1 ∧ Reads w (i+1) ts

theorem reads_segment (xs pad : TapeMachine.Word) (pre : TapeMachine.Word) :
    Reads (pre++(xs++pad)) (pre.length+1) xs := by
  induction xs generalizing pre with
  | nil => trivial
  | cons tok xs ih =>
    refine ⟨scan_suffix pre (tok::(xs++pad)),?_,?_⟩
    · simp only [List.length_append,List.length_cons]; omega
    · simpa only [List.append_assoc,List.cons_append,List.nil_append,List.length_append,
        List.length_cons,List.length_nil] using ih (pre++[tok])

theorem physical_step (w : TapeMachine.Word) (m : Memory) (q u : State) (pos x tm pk : Nat)
    (b : Bool) (h : code q (TapeMachine.scanInput w pos) (m x) = .move u (m x) .right (stepDir b))
    (fit : pos+1 ≤ w.length+1) :
    TapeMachine.tick scanner w (atCell (.inl q) pos x tm pk m) =
      atCell (.inl u) (pos+1) (stepPos x b) (tm+1) (max pk (stepPos x b+1)) m := by
  change TapeMachine.perform w (atCell (.inl q) pos x tm pk m)
    (code q (TapeMachine.scanInput w pos) (m x)) = _
  rw [h]
  have workShift : TapeMachine.shift x (stepDir b) = stepPos x b := by cases b <;> rfl
  change atCell (.inl u) (min (pos+1) (w.length+1)) (TapeMachine.shift x (stepDir b))
    (tm+1) (max pk (TapeMachine.shift x (stepDir b)+1)) (fun j => if j=x then m x else m j) = _
  rw [min_eq_left fit,workShift,keep_cell]

theorem walk_sound {m : Memory} {q v : State} {x y : Nat} {xs : TapeMachine.Word}
    (path : Walk m q x xs v y) (w : TapeMachine.Word) (pos tm pk : Nat)
    (read : Reads w pos xs) (room : x+1 ≤ pk) :
    walkRun w xs.length (atCell (.inl q) pos x tm pk m) =
      atCell (.inl v) (pos+xs.length) y (tm+xs.length) (max pk (y+1)) m := by
  induction path generalizing pos tm pk with
  | nil => simp only [List.length_nil,walkRun,Nat.add_zero,max_eq_left room]
  | @cons q u v x y tok tail b action rest ih =>
    obtain ⟨sym,fit,later⟩ := read
    have h := physical_step w m q u pos x tm pk b (by rw [sym]; exact action) fit
    change walkRun w tail.length (TapeMachine.tick scanner w (atCell (.inl q) pos x tm pk m)) = _
    rw [h,ih (pos+1) (tm+1) _ later (Nat.le_max_right _ _)]
    have bound := Nat.succ_le_succ (walk_mono rest)
    rw [max_assoc,max_eq_right bound]
    have hp : pos+1+tail.length = pos+(tok::tail).length := by simp only [List.length_cons]; omega
    have ht : tm+1+tail.length = tm+(tok::tail).length := by simp only [List.length_cons]; omega
    rw [hp,ht]

theorem index_walk (m : Memory) (x : Nat) (q u : State)
    (onStep : code q (.token .indexStep) (m x) = .move q (m x) .right .stay)
    (onEnd : code q (.token .indexEnd) (m x) = .move u (m x) .right .stay)
    (n : Nat) : Walk m q x (Encoding.encodeIndex n) u x := by
  induction n with
  | zero => exact Walk.cons false onEnd (Walk.nil _ _)
  | succ n ih => exact Walk.cons false onStep ih

theorem action_walk {n : Nat} (m : Memory) (x : Nat) (mark : m x = some true) (a : TapeMachine.Action n) :
    Walk m 0 x (actionWord a) 0 (x+1) := by
  cases a with
  | halt b =>
    cases b <;> exact Walk.cons true (by rw [mark]; rfl) (Walk.nil _ _)
  | move q data di dw =>
    apply Walk.cons true (u:=1)
    · rw [mark]; rfl
    apply Walk.cons false (u:=2)
    · cases data with | none => rfl | some v => cases v <;> rfl
    apply Walk.cons false (u:=3)
    · cases di <;> rfl
    apply Walk.cons false (u:=4)
    · cases dw <;> rfl
    exact index_walk m (x+1) 4 0 rfl rfl q.val

def Counter (m : Memory) (x : Nat) : Nat → Prop
  | 0 => m x = none
  | k+1 => m x = some true ∧ Counter m (x+1) k

theorem prefix_walk {n : Nat} (m : Memory) (x : Nat) (f : Rows n) (ks : List (Dispatch.Key n))
    (counter : Counter m x ks.length) : Walk m 0 x (rowsWord f ks) 0 (x+ks.length) := by
  induction ks generalizing x with
  | nil => simpa only [List.length_nil,Nat.add_zero,rowsWord] using Walk.nil (m:=m) (0:State) x
  | cons k ks ih =>
    have a := action_walk m x counter.1 (f k)
    have b := ih (x+1) counter.2
    have toEnd : x+1+ks.length=x+(k::ks).length := by simp only [List.length_cons]; omega
    simpa only [rowsWord,toEnd] using walk_append a b

theorem counter_end (m : Memory) (x k : Nat) (h : Counter m x k) : m (x+k)=none := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih =>
    have posEq : x+1+k = x+(k+1) := by omega
    exact posEq ▸ ih (x+1) h.2

def skipped (p : TapeMachine.Program) (ks : List (Dispatch.Key p.states)) : TapeMachine.Word :=
  Encoding.encodeIndex p.states ++ (Encoding.encodeIndex p.start.val ++ rowsWord (tableOf p) ks)

theorem header_rows (p : TapeMachine.Program) (ks : List (Dispatch.Key p.states)) (m : Memory)
    (x : Nat) (h : Counter m x ks.length) :
    Walk m 6 x (skipped p ks) 0 (x+ks.length) :=
  walk_append (index_walk m x 6 7 rfl rfl p.states)
    (walk_append (index_walk m x 7 0 rfl rfl p.start.val) (prefix_walk m x (tableOf p) ks h))

theorem rows_append {n : Nat} (f : Rows n) (xs ys : List (Dispatch.Key n)) :
    rowsWord f (xs++ys) = rowsWord f xs ++ rowsWord f ys := by
  induction xs with
  | nil => rfl
  | cons k xs ih => simp only [List.cons_append,rowsWord,ih,List.append_assoc]

theorem layout_word (p : TapeMachine.Program) (pre post : List (Dispatch.Key p.states))
    (k : Dispatch.Key p.states) (keys : Dispatch.keys p.states = pre++(k::post)) (pad : TapeMachine.Word) :
    description p ++ pad = skipped p pre ++ (actionWord (tableOf p k) ++ (rowsWord (tableOf p) post ++ pad)) := by
  simp only [description,skipped,keys,rows_append,rowsWord,List.append_assoc]

/-- The argument pre is the list of rows strictly before k. Its length is supplied in unary on the work tape. -/
theorem seek_row (p : TapeMachine.Program) (pre post : List (Dispatch.Key p.states)) (k : Dispatch.Key p.states)
    (keys : Dispatch.keys p.states = pre++(k::post)) (pad : TapeMachine.Word) (m : Memory)
    (x tm pk : Nat) (room : x+1≤pk) (counter : Counter m x pre.length) :
    let w := description p ++ pad
    let off := (skipped p pre).length
    walkRun w (off+2) (atCell (.inl scanner.start) 0 x tm pk m) =
      atCell (.inr true) (off+1) (x+pre.length) (tm+(off+2)) (max pk (x+pre.length+1)) m := by
  let w := description p ++ pad
  let part := skipped p pre
  let off := part.length
  change walkRun w (off+2) (atCell (.inl scanner.start) 0 x tm pk m) = _
  have launch := physical_step w m 5 6 0 x tm pk false rfl (by omega)
  change TapeMachine.tick scanner w (atCell (.inl scanner.start) 0 x tm pk m) =
    atCell (.inl (6 : State)) 1 x (tm+1) (max pk (x+1)) m at launch
  rw [max_eq_left room] at launch
  have reads : Reads w 1 part := by
    rw [show w = part ++ (actionWord (tableOf p k) ++ (rowsWord (tableOf p) post ++ pad)) from
      layout_word p pre post k keys pad]
    exact reads_segment part _ []
  have travel := walk_sound (header_rows p pre m x counter) w 1 (tm+1) pk reads room
  change walkRun w off (atCell (.inl (6:State)) 1 x (tm+1) pk m) =
    atCell (.inl (0:State)) (1+off) (x+pre.length) (tm+1+off) (max pk (x+pre.length+1)) m at travel
  have stop : code 0 (TapeMachine.scanInput w (1+off)) (m (x+pre.length)) = .halt true := by
    rw [counter_end m x pre.length counter]; rfl
  have finish : TapeMachine.tick scanner w (atCell (.inl (0:State)) (1+off) (x+pre.length)
      (tm+1+off) (max pk (x+pre.length+1)) m) =
    atCell (.inr true) (1+off) (x+pre.length) (tm+1+off+1) (max pk (x+pre.length+1)) m := by
    change TapeMachine.perform w
      (atCell (.inl (0 : State)) (1+off) (x+pre.length) (tm+1+off) (max pk (x+pre.length+1)) m)
      (code 0 (TapeMachine.scanInput w (1+off)) (m (x+pre.length))) = _
    rw [stop]; rfl
  have last (c : TapeMachine.Config 8) (t : Nat) :
      walkRun w (t+1) c = TapeMachine.tick scanner w (walkRun w t c) := by
    induction t generalizing c with
    | zero => rfl
    | succ t ih => exact ih _
  have launched := congrArg (walkRun w (off+1)) launch
  have traveled := congrArg (TapeMachine.tick scanner w) travel
  have completed := launched.trans
    ((last (atCell (.inl (6 : State)) 1 x (tm+1) pk m) off).trans (traveled.trans finish))
  have posEq : 1+off = off+1 := by omega
  have timeEq : tm+1+off+1 = tm+(off+2) := by omega
  rw [posEq,timeEq] at completed
  exact completed


/-- The table order used by the diagonal codec supplies a valid row index for every key. -/
theorem split_before {α : Type} (k : α) (ks : List α) (mem : k ∈ ks) :
    ∃ pre post, ks = pre++(k::post) := by
  induction ks with
  | nil => cases mem
  | cons a ks ih =>
    rcases List.mem_cons.mp mem with eq | later
    · subst a
      exact ⟨[],ks,rfl⟩
    · obtain ⟨pre,post,h⟩ := ih later
      exact ⟨a::pre,post,congrArg (List.cons a) h⟩

theorem seek_selected (p : TapeMachine.Program) (k : Dispatch.Key p.states) (pad : TapeMachine.Word) :
    ∃ (rank off : Nat) (tail : TapeMachine.Word),
      off ≤ (description p).length ∧
      (∃ beforeRow : TapeMachine.Word, beforeRow.length=off ∧ description p ++ pad = beforeRow ++ tail) ∧
      readAction p.states tail = some (tableOf p k,rowsWord (tableOf p) ((Dispatch.keys p.states).drop (rank+1)) ++ pad) ∧
      ∀ (m : Memory) (x tm pk : Nat), x+1≤pk → Counter m x rank →
        walkRun (description p ++ pad) (off+2) (atCell (.inl scanner.start) 0 x tm pk m) =
          atCell (.inr true) (off+1) (x+rank) (tm+(off+2)) (max pk (x+rank+1)) m := by
  obtain ⟨pre,post,h⟩ := split_before k (Dispatch.keys p.states) (Dispatch.keys_complete k)
  let prefixWord := skipped p pre
  let rest := rowsWord (tableOf p) post ++ pad
  have len := congrArg List.length (layout_word p pre post k h [])
  simp only [List.length_append,List.length_nil,Nat.add_zero] at len
  refine ⟨pre.length,prefixWord.length,actionWord (tableOf p k) ++ rest,?_,
    ⟨prefixWord,rfl,layout_word p pre post k h pad⟩,?_,?_⟩
  · change (skipped p pre).length ≤ (description p).length
    omega
  · have drop_pre (xs : List (Dispatch.Key p.states)) :
        (xs++(k::post)).drop (xs.length+1) = post := by
      induction xs with
      | nil => rfl
      | cons a xs ih => exact ih
    rw [h,drop_pre]
    exact action_roundtrip _ rest
  · intro m x tm pk room counter
    exact seek_row p pre post k h pad m x tm pk room counter

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek
