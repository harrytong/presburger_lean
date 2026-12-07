module

public import PresburgerSearchOpenSum

/-! Two independent source indices share one reusable operand slot. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair

/-- A four-position read-only input for copying the current field. -/
def copyWord : TapeMachine.Word := [.var,.indexEnd]

def pack {n : Nat} (q : Fin n) (j : Nat) : Fin (n*4) :=
  ⟨q.val*4+j%4,by have h := q.isLt; omega⟩

def unpack {n : Nat} (q : Fin (n*4)) : Fin n := ⟨q.val/4,by have h := q.isLt; omega⟩

theorem unpack_pack {n : Nat} (q : Fin n) (j : Nat) : unpack (pack q j)=q := by
  apply Fin.ext
  change (q.val*4+j%4)/4=q.val
  omega

theorem offset_pack {n : Nat} (q : Fin n) (j : Nat) (fit : j ≤ 3) :
    (pack q j).val%4=j := by change (q.val*4+j%4)%4=j; omega

def pinAction {n : Nat} (j : Nat) : TapeMachine.Action n → TapeMachine.Action (n*4)
  | .halt b => .halt b
  | .move q v di dw => .move (pack q (min (TapeMachine.shift j di) 3)) v .stay dw

def pinned (p : TapeMachine.Program) : TapeMachine.Program where
  states := p.states*4
  start := pack p.start 1
  transition q _ v := pinAction (q.val%4)
    (p.transition (unpack q) (TapeMachine.scanInput copyWord (q.val%4)) v)

def pinControl {n : Nat} (j : Nat) : Sum (Fin n) Bool → Sum (Fin (n*4)) Bool
  | .inl q => .inl (pack q j)
  | .inr b => .inr b

def pinConfig (p : TapeMachine.Program) (pos : Nat) (c : TapeMachine.Config p.states) :
    TapeMachine.Config (pinned p).states :=
  atCell (pinControl c.inputPos c.control) pos c.workPos c.clock c.peak c.tape

theorem pinned_tick (p : TapeMachine.Program) (w : TapeMachine.Word) (pos : Nat)
    (fit : pos ≤ w.length+1) (c : TapeMachine.Config p.states) (valid : c.inputPos ≤ 3) :
    TapeMachine.tick (pinned p) w (pinConfig p pos c) =
      pinConfig p pos (TapeMachine.tick p copyWord c) := by
  rcases c with ⟨ctl,j,x,m,tm,pk⟩
  change j ≤ 3 at valid
  cases ctl with
  | inr b => rfl
  | inl q =>
    change TapeMachine.perform w _ (pinAction ((pack q j).val%4)
      (p.transition (unpack (pack q j)) (TapeMachine.scanInput copyWord ((pack q j).val%4)) (m x))) =
      pinConfig p pos (TapeMachine.perform copyWord (atCell (.inl q) j x tm pk m)
        (p.transition q (TapeMachine.scanInput copyWord j) (m x)))
    rw [unpack_pack,offset_pack q j valid]
    cases p.transition q (TapeMachine.scanInput copyWord j) (m x) with
    | halt b => rfl
    | move r bit di dw =>
      simp only [pinAction,TapeMachine.perform,pinConfig,pinControl,atCell,TapeMachine.shift,min_eq_left fit]
      rfl

theorem pinned_run (p : TapeMachine.Program) (w : TapeMachine.Word) (pos : Nat)
    (fit : pos ≤ w.length+1) (t : Nat) (c : TapeMachine.Config p.states) (valid : c.inputPos ≤ 3) :
    travelRun (pinned p) w t (pinConfig p pos c) = pinConfig p pos (travelRun p copyWord t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simp only [travelRun,pinned_tick p w pos fit c valid]
    apply ih
    cases h : c.control with
    | inr b => simpa only [TapeMachine.tick,h] using valid
    | inl q =>
      simp only [TapeMachine.tick,h]
      cases p.transition q (TapeMachine.scanInput copyWord c.inputPos) (c.tape c.workPos) with
      | halt b => exact valid
      | move r v di dw => exact min_le_right _ _

/-- A successful service with a fixed exit and a shared workspace budget. -/
def Segment (p : TapeMachine.Program) (w : TapeMachine.Word) (cap pos x : Nat) (m : Memory)
    (dst y : Nat) (u : Memory) : Prop :=
  ∀ tm pk, x+1 ≤ pk → pk ≤ cap → ∃ t high, y+1 ≤ high ∧ high ≤ cap ∧
    travelRun p w t (beginAt p pos x tm pk m)=atCell (.inr true) dst y (tm+t) high u

theorem compose_segments {p q : TapeMachine.Program} {w : TapeMachine.Word}
    {cap pos x mid y dst z : Nat} {m u v : Memory} (fit : pos ≤ w.length+1)
    (first : Segment p w cap pos x m mid y u) (next : Segment q w cap mid y u dst z v) :
    Segment (sequence p q) w cap pos x m dst z v := by
  intro tm pk room old
  obtain ⟨a,h,lo,hi,one⟩ := first tm pk room old
  obtain ⟨b,h',lo',hi',two⟩ := next (tm+a) h lo hi
  exact ⟨a+b,h',lo',hi',link_runs p q w fit room one two⟩

theorem scan_segment {stop : Encoding.Token → Bool} {xs : TapeMachine.Word} (s : Through stop xs)
    (w : TapeMachine.Word) (cap pos x : Nat) (m : Memory) (read : Reads w pos xs) :
    Segment (scanner stop) w cap pos x m (pos+xs.length) x m := by
  intro tm pk lo hi
  exact ⟨xs.length+1,pk,lo,hi,scanner_run s w pos x tm pk m read lo⟩

theorem store_segment (w : TapeMachine.Word) (pos c cap : Nat) (m : Memory)
    (xs : List Bool) (fit : pos ≤ w.length+1) (gate : m c=none)
    (field : SearchCounter.Field m (c+1) xs) :
    let s := c+1+xs.length
    (∀ i, s < i → i ≤ s+xs.length+1 → m i=none) → s+xs.length+1 ≤ cap →
    Segment (pinned fetcher) w cap pos c m pos s (fillWord m (s+1) xs) := by
  dsimp only
  intro fresh space tm pk room old
  have read : Reads copyWord 1 (.var :: Encoding.encodeIndex 0)  := ⟨rfl,by decide,rfl,by decide,trivial⟩
  obtain ⟨t,h,lo,hi,run,_,_⟩ := fetch_variable (Bindings.first c xs gate field)
    copyWord 0 1 tm pk (by change 0 < 1; decide) read room fresh
  have replay := pinned_run fetcher w pos fit t (beginAt fetcher 1 c tm pk m) (by decide : 1 ≤ 3)
  rw [run] at replay
  exact ⟨t,h,lo,hi.trans (max_le old space),replay⟩

def backCode (q : Fin 2) (v : Option Bool) : TapeMachine.Action 2 :=
  if q=0 then .move 1 v .stay .left
  else if v.isSome then .move 1 v .stay .left else .halt true

def backField := device (0 : Fin 2) backCode

theorem back_segment (w : TapeMachine.Word) (pos c cap : Nat) (m : Memory) (xs : List Bool)
    (fit : pos ≤ w.length+1) (gate : m c=none) (field : SearchCounter.Field m (c+1) xs)
    (space : c+1+xs.length+1 ≤ cap) :
    Segment backField w cap pos (c+1+xs.length) m pos c m := by
  let s := c+1+xs.length
  have one := readStep (p:=backField) (cap:=cap) fit (0 : Fin 2) (1 : Fin 2) s (c+xs.length) m .left
    rfl (by change s-1=c+xs.length; dsimp [s]; omega) (by omega)
  have rest := sweepBack (p:=backField) (cap:=cap) fit (1 : Fin 2) c (c+xs.length) m
    (by omega) (by omega) (by
      intro i lo hi
      obtain ⟨b,hb⟩ := inside field i (by omega) (by omega)
      rw [hb]; rfl)
  have stop := haltStep (p:=backField) (w:=w) (pos:=pos) (cap:=cap) (1 : Fin 2) c m
    (by rw [gate]; rfl)
  exact join one (join rest stop)

def clearSlot := withEntry cleanerProgram (slotFor true 0)

theorem clear_segment (w : TapeMachine.Word) (pos g cap : Nat) (m u : Memory)
    (parent xs : List Bool) (fit : pos ≤ w.length+1) (gate : m g=none)
    (field : SearchCounter.Field m (g+1) parent) :
    let c := g+1+parent.length
    Outside u m c xs.length → SearchCounter.Field m (c+1) (List.replicate xs.length false) →
    SearchCounter.Field u (c+1) xs → c+xs.length+2 ≤ cap →
    Segment clearSlot w cap pos c u pos g m := by
  dsimp only
  intro ext zero ready space tm pk room old
  have eqn : g+parent.length+1=g+1+parent.length := by omega
  have clean := cleanup true w m u g pos tm pk parent xs fit gate field
  dsimp only at clean
  rw [eqn] at clean
  have run := clean ext zero ready room
  refine ⟨2*xs.length+parent.length+5, max pk (g+1+parent.length+xs.length+2),
    ?_, max_le old space, ?_⟩
  · exact (show g+1 ≤ pk by omega).trans (le_max_left _ _)
  · exact (entry_run cleanerProgram (slotFor true 0) w (2*xs.length+parent.length+5)
      (atCell (.inl (slotFor true 0)) pos (g+1+parent.length) tm pk u)).trans run

def valueWord (vs : List (List Bool)) (index width : Nat) :=
  WordAdder.extendWord width (bitsAt vs index)

theorem load_segment {m : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs)
    (w : TapeMachine.Word) (i pos k cap : Nat) (valid : i < vs.length)
    (read : Reads w pos (.var :: Encoding.encodeIndex i)) (size : (bitsAt vs i).length < k) :
    let c := g+1+(bitsAt vs 0).length
    SearchCounter.Field m (c+1) (List.replicate k false) → c+k+2 ≤ cap →
    Segment load w cap pos g m pos c (fillWord m (c+1) (bitsAt vs i)) := by
  dsimp only
  intro zeros space tm pk lo hi
  obtain ⟨t,h,home,bound,run,_,_⟩ := load_operand layout w i pos k tm pk valid read lo size zeros
  exact ⟨t,h,home,bound.trans (max_le hi (by omega)),run⟩

def varTokens (i : Nat) : TapeMachine.Word := .var :: Encoding.encodeIndex i

def pairTerm {n : Nat} (i j : Fin n) : Term n := .add (.var i) (.var j)

def preparePair :=
  sequence (scanner (fun _ => true)) (sequence load (sequence (pinned fetcher)
    (sequence backField (sequence clearSlot (sequence (scanner atomEnd)
      (sequence load (scanner atomEnd)))))))

def pairAdder := sequence preparePair WordAdder.OperandStage.stageAdder

theorem machine_sizes : preparePair.states=174 ∧ pairAdder.states=220 := ⟨rfl,rfl⟩

def nearGuard (g : Nat) (vs : List (List Bool)) := g+1+(bitsAt vs 0).length

/-- The first value is saved in the farther slot. The second lookup uses the original
binding environment. Both fields are ready at the token following the sum. -/
theorem prepare_pair {m : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs)
    (w : TapeMachine.Word) (i j : Fin vs.length) (pos k cap : Nat)
    (read : Reads w pos (Encoding.encodeTerm (pairTerm i j)))
    (wi : (bitsAt vs i.val).length < k) (wj : (bitsAt vs j.val).length < k) :
    let c := nearGuard g vs
    let s := c+1+k
    let a := valueWord vs i.val k
    let parked := fillWord m (s+1) a
    let both := fillWord parked (c+1) (bitsAt vs j.val)
    SearchCounter.Field m (c+1) (List.replicate k false) →
    (∀ n, s < n → n ≤ s+k+1 → m n=none) → s+k+1 ≤ cap →
    Segment preparePair w cap pos g m (pos+(Encoding.encodeTerm (pairTerm i j)).length) c both ∧
    SearchCounter.Field both (c+1) (valueWord vs j.val k) ∧ SearchCounter.Field both (s+1) a ∧
    (∀ n, n ≤ c ∨ s+k < n → both n=m n) := by
  let c := nearGuard g vs
  let s := c+1+k
  let a := valueWord vs i.val k
  let m1 := fillWord m (c+1) (bitsAt vs i.val)
  let dirty := fillWord m1 (s+1) a
  let parked := fillWord m (s+1) a
  let both := fillWord parked (c+1) (bitsAt vs j.val)
  have len : a.length=k := (WordAdder.extend_word _ k wi.le).1
  dsimp only
  intro zeros free space
  change s+k+1 ≤ cap at space
  change ∀ n, s < n → n ≤ s+k+1 → m n=none at free
  change SearchCounter.Field m (c+1) (List.replicate k false) at zeros
  have cs : c+1+k=s := rfl
  have cg : g+1+(bitsAt vs 0).length=c := rfl
  have gate : m c=none := youngest_end layout
  have field1 : SearchCounter.Field m1 (c+1) a := padded_field m _ _ k wi.le zeros
  have m1eq (n : Nat) (hn : n ≤ c ∨ c+k < n) : m1 n=m n :=
    fill_outside _ m (c+1) n (by omega)
  have parkedEq (n : Nat) (hn : n ≤ s ∨ s+k < n) : parked n=m n :=
    fill_outside a m (s+1) n (by rw [len]; omega)
  have dirtyEq (n : Nat) (hn : n ≤ s) : dirty n=m1 n :=
    fill_outside a m1 (s+1) n (Or.inl (by omega))
  have dirtyOutside : Outside dirty parked c a.length := by
    intro n hn
    exact fill_agree_at a m1 m (s+1) n (Or.inl (m1eq n (by rw [len] at hn; omega)))
  have zeroP := field_prefix m parked (List.replicate k false) (c+1)
    (fun n hn => parkedEq n (Or.inl (by simp only [List.length_replicate] at hn; omega))) zeros
  have activeP := bindings_agree (u:=parked) layout (fun n hn => parkedEq n (Or.inl (by omega)))
  have dirtyField := field_prefix m1 dirty a (c+1) (fun n hn => dirtyEq n (by rw [len] at hn; omega)) field1
  have headRead : Reads w pos [.add] := ⟨read.1,read.2.1,trivial⟩
  have pFit := read.2.1
  have posFit : pos ≤ w.length+1 := by omega
  let l := varTokens i.val
  let r := varTokens j.val
  let mid := pos+1+l.length
  let dst := mid+r.length
  obtain ⟨rl,rr⟩ := WordAdder.OperandStage.EqualityReader.SyntaxSkip.split_reads w l r (pos+1) read.2.2
  have midFit : mid ≤ w.length+1 := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w l _ pFit rl
  have enter := scan_segment (Through.last (stop:=fun _ => true) .add rfl) w cap pos g m headRead
  have left := load_segment layout w i.val (pos+1) k cap i.isLt rl wi zeros (by omega)
  have park := store_segment w (pos+1) c cap m1 a pFit ((m1eq c (Or.inl le_rfl)).trans gate) field1
  rw [len] at park
  have saved := park (fun n lo hi => (m1eq n (Or.inr (by omega))).trans (free n lo hi)) space
  change Segment (pinned fetcher) w cap (pos+1) c m1 (pos+1) s dirty at saved
  have undo := back_segment w (pos+1) c cap dirty a pFit
    ((dirtyEq c (by omega)).trans ((m1eq c (Or.inl le_rfl)).trans gate)) dirtyField (by rw [len]; omega)
  rw [len] at undo
  have wipe := clear_segment w (pos+1) g cap parked dirty (bitsAt vs 0) a pFit
    (active_shape activeP).1 (active_shape activeP).2 dirtyOutside (by rw [len]; exact zeroP) dirtyField (by rw [len]; omega)
  have scanned (n : Nat) : Through atomEnd (varTokens n) := .more .var rfl (index_through n)
  have pass := scan_segment (scanned i.val) w cap (pos+1) g parked rl
  have right := load_segment activeP w j.val mid k cap j.isLt rr wj zeroP (by change c+k+2 ≤ cap; omega)
  have finish := scan_segment (scanned j.val) w cap mid c both rr
  have path := compose_segments posFit enter (compose_segments pFit left (compose_segments pFit saved
    (compose_segments pFit undo (compose_segments pFit wipe (compose_segments pFit pass
      (compose_segments midFit right finish))))))
  have endPos : pos+(Encoding.encodeTerm (pairTerm i j)).length=dst := by
    change pos+(Encoding.Token.add :: (l++r)).length=(pos+1+l.length)+r.length
    simp only [List.length_cons,List.length_append]; omega
  have farField : SearchCounter.Field parked (s+1) a :=
    fill_field a m (s+1) (free _ (by omega) (by rw [len]; omega))
  have farEq (n : Nat) (hn : s ≤ n) : both n=parked n :=
    fill_outside _ parked (c+1) n (Or.inr (by omega))
  refine ⟨?_,padded_field parked _ _ k wj.le zeroP,
    SearchCounter.field_agree parked both a (s+1) (fun n hn => farEq n (by omega)) farField,?_⟩
  · rw [endPos]; exact path
  · intro n hn
    change n ≤ c ∨ s+k < n at hn
    exact (fill_outside _ parked (c+1) n (by omega)).trans (parkedEq n (by omega))

theorem two_fit (a b : List Bool) (k : Nat) (ha : a.length < k) (hb : b.length < k) :
    SearchCounter.number a + SearchCounter.number b < 2^k := by
  cases k with
  | zero => omega
  | succ k =>
    have aa := (SearchCounter.number_lt a).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a.length ≤ k))
    have bb := (SearchCounter.number_lt b).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b.length ≤ k))
    rw [pow_succ]
    omega

/-- Evaluate the original binary addition directly from its two variable tokens.
The low sum occupies the second lane and the carry is zero. -/
theorem add_variables {m : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs)
    (w : TapeMachine.Word) (i j : Fin vs.length) (pos k tm pk : Nat)
    (read : Reads w pos (Encoding.encodeTerm (pairTerm i j))) (room : g+1 ≤ pk)
    (wi : (bitsAt vs i.val).length < k) (wj : (bitsAt vs j.val).length < k) :
    let c := nearGuard g vs
    let s := c+1+k
    let r := s+1+k
    let row := r+2
    let a := valueWord vs i.val k
    let b := valueWord vs j.val k
    let cols := WordAdder.resultRow false (b.zip a)
    let env : Env vs.length := fun v => SearchCounter.number (bitsAt vs v.val)
    SearchCounter.Field m (c+1) (List.replicate k false) →
    (∀ n, s < n → n ≤ row+2*k → m n=none) →
    ∃ ticks high u, high ≤ max pk (row+2*k+1) ∧
      travelRun pairAdder w ticks (beginAt pairAdder pos g tm pk m) =
        atCell (.inr false) (pos+(Encoding.encodeTerm (pairTerm i j)).length) (row+2*k) (tm+ticks) high u ∧
      SearchCounter.Field u row (WordAdder.weave cols) ∧ SearchCounter.number (cols.map Prod.snd)=(pairTerm i j).eval env ∧
      ∀ n, n ≤ c ∨ row+2*k ≤ n → u n=m n := by
  let c := nearGuard g vs
  let s := c+1+k
  let r := s+1+k
  let row := r+2
  let cap := max pk (row+2*k+1)
  let a := valueWord vs i.val k
  let b := valueWord vs j.val k
  let parked := fillWord m (s+1) a
  let both := fillWord parked (c+1) (bitsAt vs j.val)
  let dst := pos+(Encoding.encodeTerm (pairTerm i j)).length
  have cs : c+1+k=s := rfl
  have sr : s+1+k=r := rfl
  have baseEq : r+2=row := rfl
  have ar := WordAdder.extend_word (bitsAt vs i.val) k wi.le
  have br := WordAdder.extend_word (bitsAt vs j.val) k wj.le
  change a.length=k ∧ SearchCounter.number a=SearchCounter.number (bitsAt vs i.val) at ar
  change b.length=k ∧ SearchCounter.number b=SearchCounter.number (bitsAt vs j.val) at br
  dsimp only
  intro zero free
  change ∀ n, s < n → n ≤ row+2*k → m n=none at free
  have bound : row+2*k+1 ≤ cap := le_max_right _ _
  obtain ⟨ready,near,far,ext⟩ := prepare_pair layout w i j pos k cap read wi wj zero
    (fun n lo hi => free n lo (by omega)) (by change s+k+1 ≤ cap; omega)
  obtain ⟨t,h,home,small,run⟩ := ready tm pk room (le_max_left _ _)
  change travelRun preparePair w t (beginAt preparePair pos g tm pk m)=atCell (.inr true) dst c (tm+t) h both at run
  have fit : dst ≤ w.length+1 := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ pos (by have := read.2.1; omega) read
  have shape := WordAdder.OperandStage.stage_add w both b a c dst (tm+t) h fit home (br.1.trans ar.1.symm)
  dsimp only at shape
  rw [br.1,ar.1,show c+k+1=s by omega,show s+k+1=r by omega] at shape
  obtain ⟨v,z,out,hi,finish,field,keep⟩ := shape near far
    (fun n lo hn => (ext n (Or.inr (by omega))).trans (free n (by omega) hn))
  have safe := two_fit (bitsAt vs j.val) (bitsAt vs i.val) k wj wi
  have fits : SearchCounter.number b + SearchCounter.number a < 2^b.length := by
    rw [br.2,ar.2,br.1]
    exact safe
  have good := WordAdder.fits_add false b a (br.1.trans ar.1.symm) fits
  have linked := timed_handoff preparePair WordAdder.OperandStage.stageAdder w pos g tm pk dst c h t v m both true
    (by have := read.2.1; omega) room run
  rw [finish] at linked
  change travelRun pairAdder w (t+v) (beginAt pairAdder pos g tm pk m) =
    atCell (.inr (WordAdder.carryOut false (b.zip a))) dst (row+2*k) ((tm+t)+v) z out at linked
  rw [good.1,Nat.add_assoc tm t v] at linked
  refine ⟨t+v,z,out,hi.trans (max_le small bound),linked,field,?_,?_⟩
  · change SearchCounter.number (WordAdder.addWords false b a)=SearchCounter.number (bitsAt vs i.val)+SearchCounter.number (bitsAt vs j.val)
    rw [good.2.2,ar.2,br.2]
    exact Nat.add_comm (SearchCounter.number (bitsAt vs j.val)) (SearchCounter.number (bitsAt vs i.val))
  · intro n hn
    change n ≤ c ∨ row+2*k ≤ n at hn
    exact (keep n (by omega)).trans (ext n (by omega))

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair
