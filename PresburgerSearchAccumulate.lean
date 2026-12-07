module

public import PresburgerSearchSumReturn

/-! Add an indexed variable to an occupied accumulator and reuse the same field at the next token. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator

def prepare := sequence (pinned fetcher) (sequence backField
  (sequence clearSlot (sequence load (scanner atomEnd))))

def finish := sequence WordAdder.OperandStage.stageAdder gather

def accumulate := sequence prepare finish

def addPair := sequence (scanner (fun _ => true)) (sequence accumulate accumulate)

def rowStart (c k : Nat) := ((c+1+k)+1+k)+2

def word (xs acc : List Bool) :=
  WordAdder.addWords false (WordAdder.extendWord acc.length xs) acc

theorem word_length (xs acc : List Bool) (fits : xs.length ≤ acc.length) :
    (word xs acc).length=acc.length := by
  let b := WordAdder.extendWord acc.length xs
  have hb : b.length=acc.length := (WordAdder.extend_word xs acc.length fits).1
  change ((WordAdder.resultRow false (b.zip acc)).map Prod.snd).length=acc.length
  rw [List.length_map,WordAdder.result_length,(WordAdder.zip_words b acc hb).2.2,hb]

theorem word_balance (xs acc : List Bool) (width : xs.length ≤ acc.length) :
    let b := WordAdder.extendWord acc.length xs
    SearchCounter.number (word xs acc) +
      WordAdder.unitValue (WordAdder.carryOut false (b.zip acc))*2^acc.length =
      SearchCounter.number acc+SearchCounter.number xs := by
  let b := WordAdder.extendWord acc.length xs
  have hb : b.length=acc.length ∧ SearchCounter.number b=SearchCounter.number xs :=
    WordAdder.extend_word xs acc.length width
  obtain ⟨left,right,len⟩ := WordAdder.zip_words b acc hb.1
  have val := WordAdder.row_value (b.zip acc) false
  rw [left,right,len,hb.1,hb.2] at val
  dsimp only
  change SearchCounter.number ((WordAdder.resultRow false (b.zip acc)).map Prod.snd) +
    WordAdder.unitValue (WordAdder.carryOut false (b.zip acc))*2^acc.length = _
  exact val.trans (by change SearchCounter.number xs+SearchCounter.number acc+0=_; omega)

theorem word_value (xs acc : List Bool) (width : xs.length ≤ acc.length)
    (fits : SearchCounter.number acc+SearchCounter.number xs < 2^acc.length) :
    SearchCounter.number (word xs acc)=SearchCounter.number acc+SearchCounter.number xs := by
  let b := WordAdder.extendWord acc.length xs
  have hb : b.length=acc.length ∧ SearchCounter.number b=SearchCounter.number xs :=
    WordAdder.extend_word xs acc.length width
  have ok := WordAdder.fits_add false b acc hb.1 (by
    rw [hb.1,hb.2]
    change SearchCounter.number xs+SearchCounter.number acc+0 < _
    omega)
  change SearchCounter.number (WordAdder.addWords false b acc)=_
  rw [ok.2.2,hb.2]
  change _+0=_
  omega

/-- 'base' describes the stack and the reserved zero slot. The physical entry tape
already contains acc. The upper slot holds a saved copy while the lookup runs. -/
theorem prepare_variable {base : Memory} {g : Nat} {vs : List (List Bool)}
    (layout : Bindings base g vs) (w : TapeMachine.Word) (idx : Fin vs.length)
    (acc : List Bool) (pos cap : Nat) (read : Reads w pos (varTokens idx.val))
    (width : (bitsAt vs idx.val).length < acc.length) :
    let k := acc.length
    let c := nearGuard g vs
    let s := c+1+k
    let parked := fillWord base (s+1) acc
    let both := fillWord parked (c+1) (bitsAt vs idx.val)
    SearchCounter.Field base (c+1) (List.replicate k false) →
    (∀ n, s < n → n ≤ s+k+1 → base n=none) → s+k+1 ≤ cap →
    Segment prepare w cap pos c (fillWord base (c+1) acc)
      (pos+(varTokens idx.val).length) c both ∧
    SearchCounter.Field both (c+1) (valueWord vs idx.val k) ∧
    SearchCounter.Field both (s+1) acc ∧
    (∀ n, n ≤ c ∨ s+k < n → both n=base n) := by
  dsimp only
  intro zeros free space
  let k := acc.length
  let c := nearGuard g vs
  let s := c+1+k
  let live := fillWord base (c+1) acc
  let parked := fillWord base (s+1) acc
  let saved := fillWord live (s+1) acc
  let both := fillWord parked (c+1) (bitsAt vs idx.val)
  have cs : c+1+k=s := rfl
  have len : acc.length=k := rfl
  change ∀ n, s < n → n ≤ s+k+1 → base n=none at free
  change s+k+1 ≤ cap at space
  change SearchCounter.Field base (c+1) (List.replicate k false) at zeros
  have fit : pos ≤ w.length+1 := by have h := read.2.1; omega
  have sep : base (c+1+acc.length)=none := by
    simpa only [List.length_replicate] using field_end base (c+1) _ zeros
  have liveField := fill_field acc base (c+1) sep
  have liveEq (n : Nat) (hn : n ≤ c ∨ s ≤ n) : live n=base n :=
    fill_outside acc base (c+1) n (by omega)
  have parkedEq (n : Nat) (hn : n ≤ s ∨ s+k < n) : parked n=base n :=
    fill_outside acc base (s+1) n (by omega)
  have savedEq (n : Nat) (hn : n ≤ s) : saved n=live n :=
    fill_outside acc live (s+1) n (Or.inl (by omega))
  have liveGate : live c=none := (liveEq c (Or.inl le_rfl)).trans (youngest_end layout)
  have save := store_segment w pos c cap live acc fit liveGate liveField
    (fun n lo hi => (liveEq n (Or.inr (by omega))).trans (free n lo hi)) space
  have back := back_segment w pos c cap saved acc fit
    ((savedEq c (by omega)).trans liveGate)
    (field_prefix live saved acc (c+1) (fun n hn => savedEq n (by omega)) liveField) (by omega)
  have ext : Outside saved parked c acc.length := by
    intro n hn
    exact fill_agree_at acc live base (s+1) n (Or.inl (liveEq n (by omega)))
  have zeroP := field_prefix base parked (List.replicate k false) (c+1)
    (fun n hn => parkedEq n (Or.inl (by simp only [List.length_replicate] at hn; omega))) zeros
  have activeP := bindings_agree (u:=parked) layout (fun n hn => parkedEq n (Or.inl (by change n ≤ c at hn; omega)))
  have clear := clear_segment w pos g cap parked saved (bitsAt vs 0) acc fit
    (active_shape activeP).1 (active_shape activeP).2 ext zeroP
    (field_prefix live saved acc (c+1) (fun n hn => savedEq n (by omega)) liveField) (by change c+k+2 ≤ cap; omega)
  have fetch := load_segment activeP w idx.val pos k cap idx.isLt read width zeroP (by change c+k+2 ≤ cap; omega)
  have pass := scan_segment (Through.more (stop:=atomEnd) .var rfl (index_through idx.val))
    w cap pos c both read
  have far := fill_field acc base (s+1) (free _ (by omega) (by omega))
  refine ⟨compose_segments fit save (compose_segments fit back (compose_segments fit clear
    (compose_segments fit fetch pass))),padded_field parked _ _ k width.le zeroP,?_,?_⟩
  · exact SearchCounter.field_agree parked both acc (s+1)
      (fun n hn => fill_outside _ parked (c+1) n (Or.inr (by omega))) far
  · intro n hn
    change n ≤ c ∨ s+k < n at hn
    exact (fill_outside _ parked (c+1) n (by omega)).trans (parkedEq n (by omega))

/-- Run the adder on prepared operands, consume its row, and return the low bits.
The timing of the handoff is valid for either carry. -/
theorem finish_operands (w : TapeMachine.Word) (pos cap c k : Nat) (base both : Memory)
    (b a : List Bool) (hb : b.length=k) (ha : a.length=k) (fit : pos ≤ w.length+1) :
    let s := c+1+k
    let r := s+1+k
    let R := r+2
    base c=none → base s=none → (∀ n, s < n → n ≤ R+2*k+1 → base n=none) →
    SearchCounter.Field both (c+1) b → SearchCounter.Field both (s+1) a →
    (∀ n, n ≤ c ∨ s+k < n → both n=base n) → R+2*k+2 ≤ cap →
    Segment finish w cap pos c both pos c (fillWord base (c+1) (WordAdder.addWords false b a)) := by
  let s := c+1+k
  let r := s+1+k
  let R := r+2
  have cs : c+1+k=s := rfl
  have sr : s+1+k=r := rfl
  have startEq : r+2=R := rfl
  dsimp only
  intro gate sep free near far ext bound tm pk room old
  change ∀ n, s < n → n ≤ R+2*k+1 → base n=none at free
  change ∀ n, n ≤ c ∨ s+k < n → both n=base n at ext
  change R+2*k+2 ≤ cap at bound
  have shape := WordAdder.OperandStage.stage_add w both b a c pos tm pk fit room (hb.trans ha.symm)
  dsimp only at shape
  rw [hb,ha,show c+k+1=s by omega,show s+k+1=r by omega] at shape
  obtain ⟨t,h,out,hi,run,field,keep⟩ := shape near far
    (fun n lo hn => (ext n (Or.inr (by omega))).trans (free n (by omega) (by omega)))
  let cols := WordAdder.resultRow false (b.zip a)
  let digits := cols.map Prod.snd
  let target := fillWord base (c+1) digits
  have hp : cols.length=k :=
    (WordAdder.result_length (b.zip a) false).trans ((WordAdder.zip_words b a (hb.trans ha.symm)).2.2.trans hb)
  have hd : digits.length=k := by simpa only [digits,List.length_map] using hp
  have outside (n : Nat) (hn : n ≤ c ∨ R+2*k ≤ n) : out n=base n :=
    (keep n (by omega)).trans (ext n (by omega))
  have spare : out (r+1)=none :=
    (keep _ (Or.inl (by omega))).trans ((ext _ (Or.inr (by omega))).trans (free _ (by omega) (by omega)))
  have cleanup := return_row w pos cap c k s r R (R+2*k) b a cols out target fit bound
    cs sr startEq rfl hb ha hp ((outside c (Or.inl le_rfl)).trans gate)
    (field_prefix both out b (c+1) (fun n hn => keep n (Or.inl (by rw [hb] at hn; omega))) near)
    (field_prefix both out a (s+1) (fun n hn => keep n (Or.inl (by rw [ha] at hn; omega))) far)
    spare field ((outside _ (Or.inr (by omega))).trans (free _ (by omega) (by omega)))
    (fill_field digits base (c+1) (by rw [hd,cs]; exact sep))
    (by intro n lo hn
        apply (fill_outside digits base (c+1) n (Or.inr (by rw [hd]; omega))).trans
        by_cases eqn : n=s
        · simpa only [eqn] using sep
        · exact free n (by omega) (by omega))
    (by intro n hn
        exact (outside n (by omega)).trans (fill_outside digits base (c+1) n (by rw [hd]; omega)).symm)
  have enough := run_room WordAdder.OperandStage.stageAdder w t
    (beginAt WordAdder.OperandStage.stageAdder pos c tm pk both) room
  rw [run] at enough
  obtain ⟨v,z,lo,small,back⟩ := cleanup (tm+t) h enough (hi.trans (max_le old (by omega)))
  have linked := timed_handoff WordAdder.OperandStage.stageAdder gather w pos c tm pk pos (R+2*k)
    h t v both out (WordAdder.carryOut false (b.zip a)) fit room run
  rw [back] at linked
  refine ⟨t+v,z,lo,small,?_⟩
  rw [← Nat.add_assoc tm t v]
  exact linked

theorem variable_run {base : Memory} {g : Nat} {vs : List (List Bool)}
    (layout : Bindings base g vs) (w : TapeMachine.Word) (idx : Fin vs.length)
    (acc : List Bool) (pos cap : Nat) (read : Reads w pos (varTokens idx.val))
    (width : (bitsAt vs idx.val).length < acc.length) :
    let k := acc.length
    let c := nearGuard g vs
    let s := c+1+k
    let R := rowStart c k
    SearchCounter.Field base (c+1) (List.replicate k false) →
    (∀ n, s < n → n ≤ R+2*k+1 → base n=none) → R+2*k+2 ≤ cap →
    Segment accumulate w cap pos c (fillWord base (c+1) acc)
      (pos+(varTokens idx.val).length) c (fillWord base (c+1) (word (bitsAt vs idx.val) acc)) := by
  let k := acc.length
  let c := nearGuard g vs
  let s := c+1+k
  let R := rowStart c k
  dsimp only
  intro zero free bound
  change ∀ n, s < n → n ≤ R+2*k+1 → base n=none at free
  change R+2*k+2 ≤ cap at bound
  have startEq : R=((s+1+k)+2) := rfl
  obtain ⟨loadRun,near,far,ext⟩ := prepare_variable layout w idx acc pos cap read width zero
    (fun n lo hn => free n lo (by omega)) (by change s+k+1 ≤ cap; omega)
  have fit : pos ≤ w.length+1 := by have := read.2.1; omega
  have after := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ pos fit read
  have sep : base s=none := by
    simpa only [s,k,List.length_replicate] using field_end base (c+1) _ zero
  have len : (valueWord vs idx.val k).length=k := (WordAdder.extend_word _ k width.le).1
  exact compose_segments fit loadRun (finish_operands w _ cap c k _ _ _ acc len rfl after
    (youngest_end layout) sep free near far ext bound)

/-- Consume an actual prefix addition and accumulate both references in turn. -/
theorem pair_run {base : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings base g vs)
    (w : TapeMachine.Word) (i j : Fin vs.length) (acc : List Bool) (pos cap : Nat)
    (read : Reads w pos (Encoding.encodeTerm (pairTerm i j)))
    (wi : (bitsAt vs i.val).length < acc.length) (wj : (bitsAt vs j.val).length < acc.length)
    (fits : SearchCounter.number acc + SearchCounter.number (bitsAt vs i.val) +
      SearchCounter.number (bitsAt vs j.val) < 2^acc.length) :
    let c := nearGuard g vs
    let k := acc.length
    let R := rowStart c k
    let env : Env vs.length := fun v => SearchCounter.number (bitsAt vs v.val)
    SearchCounter.Field base (c+1) (List.replicate k false) →
    (∀ n, c+1+k < n → n ≤ R+2*k+1 → base n=none) → R+2*k+2 ≤ cap →
    ∃ digits : List Bool, digits.length=k ∧ SearchCounter.number digits=SearchCounter.number acc+(pairTerm i j).eval env ∧
      Segment addPair w cap pos c (fillWord base (c+1) acc)
        (pos+(Encoding.encodeTerm (pairTerm i j)).length) c (fillWord base (c+1) digits) := by
  let c := nearGuard g vs
  let l := varTokens i.val
  let r := varTokens j.val
  let mid := pos+1+l.length
  let first := word (bitsAt vs i.val) acc
  let result := word (bitsAt vs j.val) first
  have len : first.length=acc.length := word_length _ acc wi.le
  have value : SearchCounter.number first=SearchCounter.number acc+SearchCounter.number (bitsAt vs i.val) :=
    word_value _ acc wi.le (by omega)
  have width2 : (bitsAt vs j.val).length < first.length := by omega
  have fit : pos+1 ≤ w.length+1 := read.2.1
  obtain ⟨left,right⟩ := WordAdder.OperandStage.EqualityReader.SyntaxSkip.split_reads w l r (pos+1) read.2.2
  have dest : pos+(Encoding.encodeTerm (pairTerm i j)).length=mid+r.length := by
    change pos+(Encoding.Token.add :: (l++r)).length=(pos+1+l.length)+r.length
    simp only [List.length_cons,List.length_append]; omega
  dsimp only
  intro zero free bound
  have enter := scan_segment (Through.last (stop:=fun _ => true) .add rfl) w cap pos c
    (fillWord base (c+1) acc) (show Reads w pos [.add] from ⟨read.1,fit,trivial⟩)
  have one := variable_run layout w i acc (pos+1) cap left wi zero free bound
  have two := variable_run layout w j first mid cap right width2
    (by rw [len]; exact zero) (by rw [len]; exact free) (by rw [len]; exact bound)
  have path := compose_segments (by omega : pos ≤ w.length+1) enter (compose_segments fit one two)
  refine ⟨result,(word_length _ first width2.le).trans len,?_,?_⟩
  · have val := word_value (bitsAt vs j.val) first width2.le (by rw [len,value]; exact fits)
    change SearchCounter.number result=SearchCounter.number acc+
      (SearchCounter.number (bitsAt vs i.val)+SearchCounter.number (bitsAt vs j.val))
    rw [← Nat.add_assoc,← value]
    exact val
  · rw [dest]
    exact path

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator
