module

public import PresburgerSearchOpenTerm

/-! Locate the term separator from the live accumulator width, then reclaim it. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker

def stampCode (v : Option Bool) (q : Fin 5) (cell : Option Bool) : TapeMachine.Action 5 :=
  match q.val with
  | 0 => .move 1 cell .stay .right
  | 1 => .move 2 cell .stay .right
  | 2 => .move 3 v .stay .left
  | 3 => .move 4 cell .stay .left
  | _ => .halt true

def stamp (v : Option Bool) := device (0 : Fin 5) (stampCode v)

theorem stamp_segment (w : TapeMachine.Word) (pos d cap : Nat) (m : Memory) (v : Option Bool)
    (fit : pos ≤ w.length+1) (space : d+3 ≤ cap) :
    Segment (stamp v) w cap pos d m pos d (SearchCounter.put m (d+2) v) := by
  let u := SearchCounter.put m (d+2) v
  have a := readStep (p:=stamp v) (cap:=cap) fit (0 : Fin 5) (1 : Fin 5) d (d+1) m .right rfl rfl (by omega)
  have b := readStep (p:=stamp v) (cap:=cap) fit (1 : Fin 5) (2 : Fin 5) (d+1) (d+2) m .right rfl rfl (by omega)
  have e := putStep (p:=stamp v) (cap:=cap) fit (2 : Fin 5) (3 : Fin 5) (d+2) (d+1) m u v .left rfl rfl rfl (by omega)
  have f := readStep (p:=stamp v) (cap:=cap) fit (3 : Fin 5) (4 : Fin 5) (d+1) d u .left rfl rfl (by omega)
  exact join a (join b (join e (join f (haltStep (p:=stamp v) (4 : Fin 5) d u rfl))))

def eraseCode (q : Fin 2) (cell : Option Bool) : TapeMachine.Action 2 :=
  if q=0 then .move 1 cell .stay .left
  else if cell.isSome then .move 1 none .stay .left else .halt true

def erase := device (0 : Fin 2) eraseCode

theorem overwrite_restore (m : Memory) (i : Nat) (v : Option Bool) :
    SearchCounter.put (SearchCounter.put m i v) i (m i)=m := by
  funext j
  by_cases e : j=i <;> simp [SearchCounter.put,e]

theorem erase_digits (w : TapeMachine.Word) (pos cap : Nat) (fit : pos ≤ w.length+1)
    (xs : List Bool) (c : Nat) (m : Memory)
    (free : ∀ i, c < i → i ≤ c+xs.length → m i=none) (space : c+xs.length+1 ≤ cap) :
    Walk erase w pos cap (.inl (1 : Fin 2)) (c+xs.length) (fillWord m (c+1) xs)
      (.inl (1 : Fin 2)) c m := by
  induction xs generalizing c m with
  | nil => exact still _ _ _ _ _ _ _
  | cons b bs ih =>
    simp only [List.length_cons] at free space ⊢
    let u := SearchCounter.put m (c+1) (some b)
    have rest := ih (c+1) u (by
      intro i lo hi
      exact (ite_eq_right (by omega) : u i=m i).trans (free i (by omega) (by omega))) (by omega)
    have cell : u (c+1)=some b := ite_eq_left rfl
    have blank := free (c+1) (by omega) (by omega)
    have undo : SearchCounter.put u (c+1) none=m := by
      simpa only [blank] using overwrite_restore m (c+1) (some b)
    have last := putStep (p:=erase) (cap:=cap) fit (1 : Fin 2) (1 : Fin 2) (c+1) c u m none .left
      (by rw [cell]; rfl) rfl undo (by omega)
    rw [show c+(bs.length+1)=c+1+bs.length by omega]
    exact join rest last

theorem erase_segment (w : TapeMachine.Word) (pos c cap : Nat) (m : Memory) (xs : List Bool)
    (fit : pos ≤ w.length+1) (gate : m c=none)
    (free : ∀ i, c < i → i ≤ c+xs.length → m i=none) (space : c+1+xs.length+1 ≤ cap) :
    Segment erase w cap pos (c+1+xs.length) (fillWord m (c+1) xs) pos c m := by
  have enter := readStep (p:=erase) (cap:=cap) fit (0 : Fin 2) (1 : Fin 2)
    (c+1+xs.length) (c+xs.length) (fillWord m (c+1) xs) .left rfl
    (by change c+1+xs.length-1=c+xs.length; omega) (by omega)
  exact join enter (join (erase_digits w pos cap fit xs c m free (by omega))
    (haltStep (p:=erase) (1 : Fin 2) c m (by rw [gate]; rfl)))

theorem forward_segment (w : TapeMachine.Word) (pos c cap : Nat) (m : Memory) (xs : List Bool)
    (fit : pos ≤ w.length+1) (field : SearchCounter.Field m (c+1) xs)
    (space : c+1+xs.length+1 ≤ cap) :
    Segment walker w cap pos c m pos (c+1+xs.length) m := by
  intro tm pk _ old
  refine ⟨xs.length+2,max pk (c+xs.length+2),?_,max_le old (by omega),?_⟩
  · exact (show c+1+xs.length+1 ≤ c+xs.length+2 by omega).trans (le_max_right _ _)
  · simpa only [show c+1+xs.length=c+xs.length+1 by omega] using cross_field w m pos c tm pk xs fit field

theorem write_after_word (m : Memory) (x P : Nat) (xs : List Bool) (v : Option Bool)
    (afterWord : x+xs.length ≤ P) :
    SearchCounter.put (fillWord m x xs) P v=fillWord (SearchCounter.put m P v) x xs := by
  funext i
  by_cases e : i=P
  · subst i
    rw [fill_outside xs (SearchCounter.put m P v) x P (Or.inr afterWord)]
    simp [SearchCounter.put]
  · exact (ite_eq_right e : SearchCounter.put (fillWord m x xs) P v i=fillWord m x xs i).trans
      (fill_agree_at xs m (SearchCounter.put m P v) x i (Or.inl (by simp [SearchCounter.put,e])))

def marker : Nat → Nat → Nat → Nat
  | 0, c, k => c+1+k+2
  | n+1, c, k => marker n (c+1+k) k

def place : Nat → Option Bool → TapeMachine.Program
  | 0, v => sequence walker (sequence (stamp v) backField)
  | n+1, v => sequence (pinned fetcher)
      (sequence (place n v) (sequence walker (sequence erase backField)))

theorem marker_lower (n c k : Nat) : c+1+k+2 ≤ marker n c k := by
  induction n generalizing c with
  | zero => exact le_rfl
  | succ n ih =>
    change _ ≤ marker n (c+1+k) k
    exact (by omega : c+1+k+2 ≤ c+1+k+1+k+2).trans (ih _)

theorem place_run (w : TapeMachine.Word) (pos cap : Nat) (fit : pos ≤ w.length+1)
    (v : Option Bool) (n c : Nat) (m : Memory) (xs : List Bool) (gate : m c=none)
    (field : SearchCounter.Field m (c+1) xs)
    (free : ∀ i, c+1+xs.length < i → i < marker n c xs.length → m i=none)
    (space : marker n c xs.length+1 ≤ cap) :
    Segment (place n v) w cap pos c m pos c (SearchCounter.put m (marker n c xs.length) v) := by
  induction n generalizing c m with
  | zero =>
    let s := c+1+xs.length
    let u := SearchCounter.put m (s+2) v
    change s+2+1 ≤ cap at space
    have same (i : Nat) (hi : i ≤ s) : u i=m i := ite_eq_right (by omega)
    have parent := field_prefix m u xs (c+1) same field
    exact compose_segments fit (forward_segment w pos c cap m xs fit field (by dsimp [s] at space; omega))
      (compose_segments fit (stamp_segment w pos s cap m v fit (by omega))
        (back_segment w pos c cap u xs fit ((same c (by dsimp [s]; omega)).trans gate)
          parent (by dsimp [s] at space; omega)))
  | succ n ih =>
    let s := c+1+xs.length
    let d := s+1+xs.length
    let P := marker n s xs.length
    change ∀ i, s < i → i < P → m i=none at free
    change P+1 ≤ cap at space
    have low : d+2 ≤ P := marker_lower n s xs.length
    have cs : c ≤ s := by dsimp [s]; omega
    have sd : s < d := by dsimp [d]; omega
    let child := fillWord m (s+1) xs
    let marked := SearchCounter.put m P v
    let image := fillWord marked (s+1) xs
    have same (i : Nat) (hi : i ≤ d) : marked i=m i := ite_eq_right (by omega)
    have edge : m s=none := field_end _ _ _ field
    have ready : SearchCounter.Field child (s+1) xs := fill_field xs m (s+1) (free d sd (by omega))
    have got := store_segment w pos c cap m xs fit gate field
      (fun i lo hi => free i lo (by change i ≤ s+xs.length+1 at hi; dsimp [d] at low; omega))
      (by change s+xs.length+1 ≤ cap; dsimp [d] at low; omega)
    have childGate : child s=none := (fill_outside xs m (s+1) s (Or.inl (by omega))).trans edge
    have more := ih s child childGate ready (by
      intro i lo hi
      change d < i at lo
      exact (fill_outside xs m (s+1) i (Or.inr (by change d ≤ i; omega))).trans (free i (by omega) hi)) space
    change Segment (place n v) w cap pos s child pos s (SearchCounter.put child P v) at more
    have comm : SearchCounter.put child P v=image :=
      write_after_word m (s+1) P xs v (by change d ≤ P; omega)
    rw [comm] at more
    have childField : SearchCounter.Field image (s+1) xs :=
      fill_field xs marked (s+1) ((same d le_rfl).trans (free d sd (by omega)))
    have near : s+1+xs.length+1 ≤ cap := by change d+1 ≤ cap; omega
    have clear := erase_segment w pos s cap marked xs fit ((same s (by omega)).trans edge) (by
      intro i lo hi
      have h : i ≤ d := by dsimp [d]; omega
      exact (same i h).trans (free i lo (by omega))) near
    have back := back_segment w pos c cap marked xs fit ((same c (by omega)).trans gate)
      (field_prefix m marked xs (c+1) (fun i hi => same i (hi.trans (by change s ≤ d; omega))) field)
      (by change s+1 ≤ cap; omega)
    exact compose_segments fit got (compose_segments fit more
      (compose_segments fit (forward_segment w pos s cap image xs fit childField near) (compose_segments fit clear back)))

theorem marker_address (c k : Nat) : marker 3 c k=rowStart c k+2*k+2 := by
  simp only [marker,rowStart]
  omega

def service := sequence (sequence (place 3 (some false)) interpreter) (place 3 none)

/-- A live accumulator and a blank scratch interval suffice for the entire term call. -/
theorem evaluate_from_blank {base : Memory} {g : Nat} {vs : List (List Bool)}
    (lay : Bindings base g vs) (w : TapeMachine.Word) (term : Term vs.length)
    (pos k tm pk : Nat) (bs : List Bool) (len : bs.length=k) (positive : 0 < k)
    (width : ∀ i : Fin vs.length, (bitsAt vs i.val).length < k)
    (read : Reads w pos (Encoding.encodeTerm term)) (fit : pos ≤ w.length+1)
    (safe : SearchCounter.number bs+term.eval (envOf vs) < 2^k) :
    let c := nearGuard g vs
    let P := marker 3 c k
    SearchCounter.Field base (c+1) (List.replicate k false) →
    (∀ i, c+1+k < i → i ≤ P+rise term+1 → base i=none) → c+1 ≤ pk →
    ∃ ticks high, ∃ out : List Bool, out.length=k ∧
      SearchCounter.number out=SearchCounter.number bs+term.eval (envOf vs) ∧
      high ≤ max pk (P+rise term+2) ∧
      travelRun service w ticks (beginAt service pos c tm pk (fillWord base (c+1) bs))=
        atCell (.inr true) (pos+(Encoding.encodeTerm term).length) c (tm+ticks) high
          (fillWord base (c+1) out) := by
  dsimp only
  intro zero free room
  let c := nearGuard g vs
  let P := marker 3 c k
  let cap := max pk (P+rise term+2)
  let tagged := SearchCounter.put base P (some false)
  change ∀ i, c+1+k < i → i ≤ P+rise term+1 → base i=none at free
  have sep : c+1+k+2 ≤ P := marker_lower 3 c k
  have budget : P+rise term+2 ≤ cap := le_max_right _ _
  have gate : base c=none := youngest_end lay
  have endBlank : base (c+1+k)=none := by
    simpa only [List.length_replicate] using field_end base (c+1) _ zero
  have unchanged (i : Nat) (hi : i ≤ c+1+k) : tagged i=base i := ite_eq_right (by omega)
  have binding : Bindings tagged g vs := bindings_agree lay (fun i hi =>
    unchanged i (hi.trans (show c ≤ c+1+k by omega)))
  have taggedZero := field_prefix base tagged (List.replicate k false) (c+1)
    (by simpa only [List.length_replicate] using unchanged) zero
  have prepared : Layout tagged c k P (rise term) := by
    refine ⟨positive,?_,taggedZero,(unchanged c (by omega)).trans gate,?_,ite_eq_left rfl,?_⟩
    · change rowStart c k+2*k+1 < marker 3 c k
      rw [marker_address]
      omega
    · intro i lo hi
      exact (ite_eq_right (by omega) : tagged i=base i).trans (free i lo (by omega))
    · intro i lo hi
      exact (ite_eq_right (by omega) : tagged i=base i).trans (free i (by omega) hi)
  let live := fillWord base (c+1) bs
  have head : live c=none := (fill_outside bs base (c+1) c (Or.inl (by omega))).trans gate
  have field : SearchCounter.Field live (c+1) bs := fill_field bs base (c+1) (by simpa only [len] using endBlank)
  have start := place_run w pos cap fit (some false) 3 c live bs head field
  rw [len] at start
  obtain ⟨a,h,home,small,one⟩ := start (fun i lo hi =>
    (fill_outside bs base (c+1) i (Or.inr (by omega))).trans (free i lo (by change i < P at hi; omega)))
    (by change P+1 ≤ cap; omega) tm pk room (le_max_left _ _)
  have tagLive : SearchCounter.put live P (some false)=fillWord tagged (c+1) bs :=
    write_after_word base (c+1) P bs _ (by omega)
  change travelRun (place 3 (some false)) w a (beginAt (place 3 (some false)) pos c tm pk live)=atCell (.inr true) pos c (tm+a) h
    (SearchCounter.put live P (some false)) at one
  rw [tagLive] at one
  obtain ⟨b,z,out,sz,val,peak,two⟩ := evaluate binding w term pos k P (tm+a) h bs
    prepared len width read fit home safe
  have pair := link_runs _ _ w fit room one two
  let dst := pos+(Encoding.encodeTerm term).length
  have endFit : dst ≤ w.length+1 := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ pos fit read
  let result := fillWord tagged (c+1) out
  have resultGate : result c=none := (fill_outside out tagged (c+1) c (Or.inl (by omega))).trans prepared.gate
  have ready := fill_field out tagged (c+1) (by rw [sz]; exact (unchanged _ le_rfl).trans endBlank)
  have stop := place_run w dst cap endFit none 3 c result out resultGate ready
  rw [sz] at stop
  have enough : z ≤ cap := peak.trans (max_le small budget)
  have hit := run_room interpreter w b (beginAt interpreter pos c (tm+a) h (fillWord tagged (c+1) bs)) home
  rw [two] at hit
  obtain ⟨f,high,_,upper,three⟩ := stop (by
    intro i lo hi
    change i < P at hi
    exact (fill_outside out tagged (c+1) i (Or.inr (by omega))).trans
      ((ite_eq_right (by omega) : tagged i=base i).trans (free i lo (by omega)))) (by change P+1 ≤ cap; omega)
    (tm+(a+b)) z hit enough
  have blank : base P=none := free P (by omega) (by omega)
  have undo : SearchCounter.put tagged P none=base := by
    simpa only [blank] using overwrite_restore base P (some false)
  have restore : SearchCounter.put result P none=fillWord base (c+1) out := by
    change SearchCounter.put (fillWord tagged (c+1) out) P none=_
    rw [write_after_word tagged (c+1) P out none (by omega),undo]
  change travelRun (place 3 none) w f (beginAt (place 3 none) dst c (tm+(a+b)) z result)=
    atCell (.inr true) dst c ((tm+(a+b))+f) high (SearchCounter.put result P none) at three
  rw [restore] at three
  exact ⟨a+b+f,high,out,sz,val,upper,link_runs _ _ w fit room pair three⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker
