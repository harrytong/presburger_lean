module

public import PresburgerSearchFetch

/-! Borrow the immediately following inactive stack field for a zero-extended variable operand. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand

def openCode (q : Fin 5) (v : Option Bool) : TapeMachine.Action 5 :=
  match q.val with
  | 0 => .move 1 v .stay .right
  | 1 => if v.isSome then .move 1 v .stay .right else .move 2 (some true) .stay .right
  | 2 => if v.isSome then .move 2 none .stay .right else .move 3 (some true) .stay .left
  | 3 => if v.isSome then .move 4 none .stay .left else .move 3 none .stay .left
  | _ => if v.isSome then .move 4 v .stay .left else .halt true

def closeCode (q : Fin 4) (v : Option Bool) : TapeMachine.Action 4 :=
  match q.val with
  | 0 => .move 1 v .stay .right
  | 1 => if v.isSome then .move 1 v .stay .right else .move 2 none .stay .stay
  | 2 => if v.isSome then .move 3 none .stay .left else .move 2 (some false) .stay .right
  | _ => if v.isSome then .move 3 v .stay .left else .halt true

def opener := device (0 : Fin 5) openCode
def closer := device (0 : Fin 4) closeCode
def load := sequence opener (sequence fetcher closer)

def Walk (p : TapeMachine.Program) (w : TapeMachine.Word) (pos cap : Nat)
    (q : Sum (Fin p.states) Bool) (x : Nat) (m : Memory)
    (r : Sum (Fin p.states) Bool) (y : Nat) (u : Memory) : Prop :=
  ∀ tm pk, x+1 ≤ pk → pk ≤ cap → ∃ t high, y+1 ≤ high ∧ high ≤ cap ∧
    travelRun p w t (atCell q pos x tm pk m) = atCell r pos y (tm+t) high u

theorem join {p : TapeMachine.Program} {w : TapeMachine.Word} {pos cap x y z : Nat}
    {q r s : Sum (Fin p.states) Bool} {m u v : Memory}
    (h : Walk p w pos cap q x m r y u) (l : Walk p w pos cap r y u s z v) :
    Walk p w pos cap q x m s z v := by
  intro tm pk room old
  obtain ⟨t,h1,lo,hi,first⟩ := h tm pk room old
  obtain ⟨n,h2,lo2,hi2,last⟩ := l (tm+t) h1 lo hi
  exact ⟨t+n,h2,lo2,hi2,by rw [travel_add,first,last,Nat.add_assoc]⟩

theorem still (p : TapeMachine.Program) (w : TapeMachine.Word) (pos cap : Nat)
    (q : Fin p.states) (x : Nat) (m : Memory) : Walk p w pos cap (.inl q) x m (.inl q) x m := by
  intro tm pk room old
  exact ⟨0,pk,room,old,rfl⟩

theorem putStep {p : TapeMachine.Program} {w : TapeMachine.Word} {pos cap : Nat}
    (fit : pos ≤ w.length+1) (q r : Fin p.states) (x y : Nat) (m u : Memory)
    (v : Option Bool) (d : TapeMachine.Motion)
    (act : p.transition q (TapeMachine.scanInput w pos) (m x)=.move r v .stay d)
    (dest : TapeMachine.shift x d=y) (mem : SearchCounter.put m x v=u) (lim : y+1 ≤ cap) :
    Walk p w pos cap (.inl q) x m (.inl r) y u := by
  intro tm pk _ old
  refine ⟨1,max pk (y+1),le_max_right _ _,max_le old lim,?_⟩
  rw [travel_one]
  change TapeMachine.perform w (atCell (.inl q) pos x tm pk m)
    (p.transition q (TapeMachine.scanInput w pos) (m x))=_
  rw [act]
  change atCell (.inl r) (min pos (w.length+1)) (TapeMachine.shift x d) (tm+1)
    (max pk (TapeMachine.shift x d+1)) (SearchCounter.put m x v)=_
  rw [min_eq_left fit,dest,mem]

theorem readStep {p : TapeMachine.Program} {w : TapeMachine.Word} {pos cap : Nat}
    (fit : pos ≤ w.length+1) (q r : Fin p.states) (x y : Nat) (m : Memory) (d : TapeMachine.Motion)
    (act : p.transition q (TapeMachine.scanInput w pos) (m x)=.move r (m x) .stay d)
    (dest : TapeMachine.shift x d=y) (lim : y+1 ≤ cap) :
    Walk p w pos cap (.inl q) x m (.inl r) y m :=
  putStep fit q r x y m m _ d act dest (SearchCounter.put_read _ _) lim

theorem haltStep {p : TapeMachine.Program} {w : TapeMachine.Word} {pos cap : Nat}
    (q : Fin p.states) (x : Nat) (m : Memory)
    (act : p.transition q (TapeMachine.scanInput w pos) (m x)=.halt true) :
    Walk p w pos cap (.inl q) x m (.inr true) x m := by
  intro tm pk room old
  refine ⟨1,pk,room,old,?_⟩
  rw [travel_one]
  change TapeMachine.perform w (atCell (.inl q) pos x tm pk m)
    (p.transition q (TapeMachine.scanInput w pos) (m x))=_
  rw [act]; rfl

theorem iterateWalk {p : TapeMachine.Program} {w : TapeMachine.Word} {pos cap : Nat}
    (q : Fin p.states) (a : Nat → Nat) (m : Nat → Memory) (n : Nat)
    (step : ∀ j < n, Walk p w pos cap (.inl q) (a j) (m j) (.inl q) (a (j+1)) (m (j+1))) :
    Walk p w pos cap (.inl q) (a 0) (m 0) (.inl q) (a n) (m n) := by
  induction n with
  | zero => exact still _ _ _ _ _ _ _
  | succ n ih => exact join (ih (fun j hj => step j (by omega))) (step n (by omega))

def blend (new old : Memory) (cut : Nat) : Memory := fun i => if i < cut then new i else old i

theorem advance_blend (u m : Memory) (cut : Nat) :
    SearchCounter.put (blend u m cut) cut (u cut)=blend u m (cut+1) := by
  funext i
  by_cases eqn : i=cut
  · subst i; simp [SearchCounter.put,blend]
  · simp [SearchCounter.put,blend,eqn,show (i < cut+1) ↔ i < cut by omega]

theorem sweepWrite {p : TapeMachine.Program} {w : TapeMachine.Word} {pos cap : Nat}
    (fit : pos ≤ w.length+1) (q : Fin p.states) (a b : Nat) (m u : Memory)
    (ab : a ≤ b) (lim : b+1 ≤ cap) (ext : ∀ i, i < a ∨ b ≤ i → u i=m i)
    (act : ∀ i, a ≤ i → i < b → p.transition q (TapeMachine.scanInput w pos) (m i)=.move q (u i) .stay .right) :
    Walk p w pos cap (.inl q) a m (.inl q) b u := by
  have loop := iterateWalk (p:=p) (w:=w) (pos:=pos) (cap:=cap) q
    (fun j => a+j) (fun j => blend u m (a+j)) (b-a) (by
      intro j hj
      let x := a+j
      have current : blend u m x x=m x := ite_eq_right (Nat.lt_irrefl _)
      apply putStep fit q q x (a+(j+1)) (blend u m x) _ (u x) .right
      · rw [current]; exact act _ (by dsimp [x]; omega) (by dsimp [x]; omega)
      · change a+j+1=a+(j+1); omega
      · exact advance_blend u m x
      · omega)
  have start : blend u m a=m := by
    funext i; by_cases h : i < a
    · exact (ite_eq_left h).trans (ext i (Or.inl h))
    · exact ite_eq_right h
  have stop : blend u m b=u := by
    funext i; by_cases h : i < b
    · exact ite_eq_left h
    · exact (ite_eq_right h : blend u m b i=m i).trans (ext i (Or.inr (by omega))).symm
  simpa only [Nat.add_zero,show a+(b-a)=b by omega,start,stop] using loop

theorem sweepBack {p : TapeMachine.Program} {w : TapeMachine.Word} {pos cap : Nat}
    (fit : pos ≤ w.length+1) (q : Fin p.states) (a b : Nat) (m : Memory)
    (ab : a ≤ b) (lim : b+1 ≤ cap)
    (act : ∀ i, a < i → i ≤ b → p.transition q (TapeMachine.scanInput w pos) (m i)=.move q (m i) .stay .left) :
    Walk p w pos cap (.inl q) b m (.inl q) a m := by
  have loop := iterateWalk (p:=p) (w:=w) (pos:=pos) (cap:=cap) q
    (fun j => b-j) (fun _ => m) (b-a) (by
      intro j hj
      exact readStep fit q q (b-j) (b-(j+1)) m .left (act _ (by omega) (by omega))
        (by change b-j-1=b-(j+1); omega) (by omega))
  simpa only [Nat.sub_zero,show b-(b-a)=a by omega] using loop

def clearBetween (m : Memory) (c d : Nat) : Memory :=
  fun i => if c < i ∧ i < d then none else m i

def reserved (m : Memory) (c d : Nat) := SearchCounter.put (clearBetween m c d) d (some true)

theorem reserve_blank (m : Memory) (c d i : Nat) (lo : c < i) (hi : i < d) :
    reserved m c d i=none := by simp [reserved,SearchCounter.put,clearBetween,show i ≠ d by omega,lo,hi]

theorem reserve_ext (m : Memory) (c d i : Nat) (h : i ≤ c ∨ d < i) (cd : c < d) :
    reserved m c d i=m i := by
  simp [reserved,SearchCounter.put,clearBetween,show i ≠ d by omega,show ¬ (c < i ∧ i < d) by omega]

theorem inside {m : Memory} {a : Nat} {bs : List Bool} (f : SearchCounter.Field m a bs) (j : Nat)
    (lo : a ≤ j) (hi : j < a+bs.length) : ∃ bit, m j=some bit := by
  have h := SearchCounter.field_inside m bs a (j-a) f (by omega)
  rw [show a+(j-a)=j by omega] at h
  exact WordAdder.OperandStage.has_bit h

theorem unmark (m : Memory) (x : Nat) (h : m x=none) :
    SearchCounter.put (SearchCounter.put m x (some true)) x none=m := by
  funext i
  by_cases e : i=x
  · subst i; simp [SearchCounter.put,h]
  · simp [SearchCounter.put,e]

theorem marked (m : Memory) (x : Nat) : SearchCounter.put m x (some true) x=some true := ite_eq_left rfl

theorem open_field (w : TapeMachine.Word) (pos g c d cap : Nat) (m : Memory) (parent : List Bool)
    (fit : pos ≤ w.length+1) (room : d+1 ≤ cap) (guardCell : m g=none)
    (shape : SearchCounter.Field m (g+1) parent) (addr : g+1+parent.length=c)
    (cd : c < d) (zeros : ∀ i, c < i → i < d → m i=some false) (endCell : m d=none) :
    Walk opener w pos cap (.inl opener.start) g m (.inr true) g (reserved m c d) := by
  let tag := fun (u : Memory) => SearchCounter.put u c (some true)
  let raw := clearBetween m c d
  let ready := reserved m c d
  have atC := field_end m (g+1) parent shape
  rw [addr] at atC
  have beginMove := readStep (p:=opener) (cap:=cap) fit (0 : Fin 5) (1 : Fin 5) g (g+1) m .right rfl rfl (by omega)
  have walk := sweepWrite (p:=opener) (cap:=cap) fit (1 : Fin 5) (g+1) c m m (by omega) (by omega)
    (fun _ _ => rfl) (by
      intro i lo hi
      obtain ⟨v,h⟩ := inside shape i lo (by omega)
      rw [h]; rfl)
  have tagMove := putStep (p:=opener) (cap:=cap) fit (1 : Fin 5) (2 : Fin 5) c (c+1) m (tag m) (some true) .right
    (by rw [atC]; rfl) rfl rfl (by omega)
  have erase := sweepWrite (p:=opener) (cap:=cap) fit (2 : Fin 5) (c+1) d (tag m) (tag raw) (by omega) room
    (by intro i hi
        simp [tag,raw,SearchCounter.put,clearBetween,show ¬ (c < i ∧ i < d) by omega])
    (by intro i lo hi
        have z := zeros i (by omega) hi
        have x : tag m i=some false := (ite_eq_right (show i ≠ c by omega)).trans z
        have y : tag raw i=none := by
          simp [tag,raw,SearchCounter.put,clearBetween,show i ≠ c by omega,show c < i by omega,hi]
        rw [x,y]; rfl)
  have edge : tag raw d=none := by simp [tag,raw,SearchCounter.put,clearBetween,show d ≠ c by omega,endCell]
  have turn := putStep (p:=opener) (cap:=cap) fit (2 : Fin 5) (3 : Fin 5) d (d-1) (tag raw) (tag ready) (some true) .left
    (by rw [edge]; rfl) rfl (commute_put raw c d _ _ (by omega)) (by omega)
  have backScan := sweepBack (p:=opener) (cap:=cap) fit (3 : Fin 5) c (d-1) (tag ready) (by omega) (by omega) (by
    intro i lo hi
    have cell : tag ready i=none := (ite_eq_right (show i ≠ c by omega)).trans (reserve_blank m c d i lo (by omega))
    rw [cell]; rfl)
  have cBlank : ready c=none := (reserve_ext m c d c (Or.inl le_rfl) cd).trans atC
  have clearTag := putStep (p:=opener) (cap:=cap) fit (3 : Fin 5) (4 : Fin 5) c (c-1) (tag ready) ready none .left
    (by rw [show tag ready c=some true from marked ready c]; rfl) rfl (unmark ready c cBlank) (by omega)
  have backParent := sweepBack (p:=opener) (cap:=cap) fit (4 : Fin 5) g (c-1) ready (by omega) (by omega) (by
    intro i lo hi
    obtain ⟨v,h⟩ := inside shape i (by omega) (by omega)
    have bit : ready i=some v := (reserve_ext m c d i (Or.inl (by omega)) cd).trans h
    rw [bit]; rfl)
  have gBlank : ready g=none := (reserve_ext m c d g (Or.inl (by omega)) cd).trans guardCell
  have stop := haltStep (p:=opener) (w:=w) (pos:=pos) (cap:=cap) (4 : Fin 5) g ready (by rw [gBlank]; rfl)
  exact join beginMove (join walk (join tagMove (join erase (join turn (join backScan (join clearTag (join backParent stop)))))))

theorem fill_agree_at (bs : List Bool) (m u : Memory) (x i : Nat)
    (allow : m i=u i ∨ (x ≤ i ∧ i < x+bs.length)) : fillWord m x bs i=fillWord u x bs i := by
  induction bs generalizing m u x with
  | nil =>
    cases allow with
    | inl eqn => exact eqn
    | inr h => simp only [List.length_nil,Nat.add_zero] at h; omega
  | cons b bs ih =>
    apply ih
    by_cases same : i=x
    · subst i; exact Or.inl (by simp [SearchCounter.put])
    · rcases allow with h | h
      · exact Or.inl (by simp [SearchCounter.put,same,h])
      · simp only [List.length_cons] at h
        exact Or.inr ⟨by omega,by omega⟩

theorem zeros_field (m : Memory) (n x : Nat) (bits : ∀ j < n, m (x+j)=some false)
    (stop : m (x+n)=none) : SearchCounter.Field m x (List.replicate n false) := by
  induction n generalizing x with
  | zero => exact stop
  | succ n ih =>
    rw [List.replicate_succ]
    refine ⟨bits 0 (by omega),ih (x+1) ?_ ?_⟩
    · intro j hj
      simpa only [show x+(j+1)=x+1+j by omega] using bits (j+1) (by omega)
    · simpa only [show x+(n+1)=x+1+n by omega] using stop

theorem fill_with_tail (bs tail : List Bool) (m : Memory) (x : Nat)
    (f : SearchCounter.Field m (x+bs.length) tail) :
    SearchCounter.Field (fillWord m x bs) x (bs++tail) := by
  induction bs generalizing x m with
  | nil => exact f
  | cons b bs ih =>
    let u := SearchCounter.put m x (some b)
    change fillWord u (x+1) bs x=some b ∧ SearchCounter.Field (fillWord u (x+1) bs) (x+1) (bs++tail)
    have tailShape : SearchCounter.Field m (x+1+bs.length) tail := by
      simpa only [List.length_cons,show x+(bs.length+1)=x+1+bs.length by omega] using f
    exact ⟨(fill_outside bs u (x+1) x (Or.inl (by omega))).trans (ite_eq_left rfl),
      ih u (x+1) (SearchCounter.field_agree m u tail (x+1+bs.length)
        (fun i hi => ite_eq_right (show i ≠ x by omega)) tailShape)⟩

theorem padded_field (m : Memory) (bs : List Bool) (x h : Nat) (size : bs.length ≤ h)
    (zeros : SearchCounter.Field m x (List.replicate h false)) :
    SearchCounter.Field (fillWord m x bs) x (WordAdder.extendWord h bs) := by
  apply fill_with_tail
  apply zeros_field
  · intro j hj
    have z := zero_digit m h x (bs.length+j) zeros (by omega)
    simpa only [Nat.add_assoc] using z
  · have edge := field_end m x _ zeros
    simpa only [List.length_replicate,show x+bs.length+(h-bs.length)=x+h by omega] using edge

/-- After the copy, the first blank follows the fetched low digits. The tagged right
delimiter fixes the destination width while the closer supplies high zero digits. -/
theorem close_field (w : TapeMachine.Word) (pos c h cap : Nat) (m : Memory) (bs : List Bool)
    (fit : pos ≤ w.length+1) (size : bs.length < h) (guardCell : m c=none)
    (zeros : SearchCounter.Field m (c+1) (List.replicate h false)) (room : c+1+h+1 ≤ cap) :
    let d := c+1+h
    Walk closer w pos cap (.inl closer.start) c (fillWord (reserved m c d) (c+1) bs)
      (.inr true) c (fillWord m (c+1) bs) := by
  let d := c+1+h
  let e := c+1+bs.length
  let dirty := fillWord (reserved m c d) (c+1) bs
  let finalMem := fillWord m (c+1) bs
  let tagged := SearchCounter.put finalMem d (some true)
  have ed : e < d := by dsimp [e,d]; omega
  have ce : c < e := by dsimp [e]; omega
  have lim : d+1 ≤ cap := room
  have late (i : Nat) (ei : e ≤ i) : dirty i=reserved m c d i :=
    fill_outside bs _ (c+1) i (Or.inr ei)
  have finalLate (i : Nat) (ei : e ≤ i) : finalMem i=m i := fill_outside bs _ (c+1) i (Or.inr ei)
  have copied := fill_field bs (reserved m c d) (c+1) (reserve_blank m c d e ce ed)
  have start := readStep (p:=closer) (cap:=cap) fit (0 : Fin 4) (1 : Fin 4) c (c+1) dirty .right rfl rfl (by omega)
  have skip := sweepWrite (p:=closer) (cap:=cap) fit (1 : Fin 4) (c+1) e dirty dirty (by dsimp [e]; omega) (by omega)
    (fun _ _ => rfl) (by
      intro i lo hi
      obtain ⟨v,b⟩ := inside copied i lo hi
      rw [show dirty i=some v from b]; rfl)
  have blank : dirty e=none := (late e le_rfl).trans (reserve_blank m c d e ce ed)
  have turn := readStep (p:=closer) (cap:=cap) fit (1 : Fin 4) (2 : Fin 4) e e dirty .stay (by rw [blank]; rfl) rfl (by omega)
  have pad := sweepWrite (p:=closer) (cap:=cap) fit (2 : Fin 4) e d dirty tagged (by omega) lim (by
    intro i hi
    rcases hi with lo | far
    · have same : dirty i=finalMem i := by
        apply fill_agree_at
        by_cases h0 : i ≤ c
        · exact Or.inl (reserve_ext m c d i (Or.inl h0) (by omega))
        · exact Or.inr ⟨by omega,lo⟩
      exact (ite_eq_right (show i ≠ d by omega) : tagged i=finalMem i).trans same.symm
    · by_cases atEnd : i=d
      · subst i
        rw [late d (by omega)]
        exact (marked finalMem d).trans (marked (clearBetween m c d) d).symm
      · have beyond : d < i := by omega
        exact (ite_eq_right atEnd : tagged i=finalMem i).trans ((finalLate i (by omega)).trans
          ((late i (by omega)).trans (reserve_ext m c d i (Or.inr beyond) (by omega))).symm))
    (by
      intro i lo hi
      have erased := (late i lo).trans (reserve_blank m c d i (by omega) hi)
      have z := zero_digit m h (c+1) (i-(c+1)) zeros (by dsimp [d] at hi; omega)
      rw [show c+1+(i-(c+1))=i by omega] at z
      have written : tagged i=some false :=
        (ite_eq_right (show i ≠ d by omega) : tagged i=finalMem i).trans ((finalLate i lo).trans z)
      rw [erased,written]; rfl)
  have edge := field_end m (c+1) _ zeros
  simp only [List.length_replicate] at edge
  have endBlank : finalMem d=none := (finalLate d (by omega)).trans edge
  have restore := putStep (p:=closer) (cap:=cap) fit (2 : Fin 4) (3 : Fin 4) d (d-1) tagged finalMem none .left
    (by rw [show tagged d=some true from marked finalMem d]; rfl) rfl (unmark finalMem d endBlank) (by omega)
  have padded := padded_field m bs (c+1) h (by omega) zeros
  have width := (WordAdder.extend_word bs h (by omega)).1
  have walk := sweepBack (p:=closer) (cap:=cap) fit (3 : Fin 4) c (d-1) finalMem (by omega) (by omega) (by
    intro i lo hi
    obtain ⟨v,cell⟩ := inside padded i (by omega) (by rw [width]; dsimp [d] at hi; omega)
    rw [show finalMem i=some v from cell]; rfl)
  have cBlank : finalMem c=none := (fill_outside bs m (c+1) c (Or.inl (by omega))).trans guardCell
  have stop := haltStep (p:=closer) (w:=w) (pos:=pos) (cap:=cap) (3 : Fin 4) c finalMem (by rw [cBlank]; rfl)
  exact join start (join skip (join turn (join pad (join restore (join walk stop)))))

theorem active_shape {m : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs) :
    m g=none ∧ SearchCounter.Field m (g+1) (bitsAt vs 0) := by
  cases vs with
  | nil => cases layout
  | cons b rest => exact top_field layout b rest rfl

theorem bindings_agree {m u : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs)
    (same : ∀ i ≤ g+1+(bitsAt vs 0).length, u i=m i) : Bindings u g vs := by
  revert same
  induction layout with
  | first g bs blank field =>
    intro eqn
    exact .first g bs ((eqn g (by change g ≤ g+1+bs.length; omega)).trans blank)
      (field_prefix m u bs (g+1) eqn field)
  | @push g bs older parent child field ih =>
    intro eqn
    change ∀ i ≤ g+bs.length+1+1+child.length, u i=m i at eqn
    apply Bindings.push (ih (fun i hi => eqn i (by change i ≤ g+1+bs.length at hi; omega))) child
    exact field_prefix m u child _ eqn field

/-- Load one variable into the following inactive zero field. The result is a
regular delimited operand of the allocated width, ready at the original token. -/
theorem load_operand {m : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs)
    (w : TapeMachine.Word) (i pos h tm pk : Nat) (valid : i < vs.length)
    (reads : Reads w pos (.var :: Encoding.encodeIndex i)) (room : g+1 ≤ pk) :
    let c := g+1+(bitsAt vs 0).length
    let bs := bitsAt vs i
    let u := fillWord m (c+1) bs
    bs.length < h → SearchCounter.Field m (c+1) (List.replicate h false) →
    ∃ t high, c+1 ≤ high ∧ high ≤ max pk (c+1+h+1) ∧
      travelRun load w t (beginAt load pos g tm pk m)=atCell (.inr true) pos c (tm+t) high u ∧
      SearchCounter.Field u (c+1) (WordAdder.extendWord h bs) ∧ Outside u m c h := by
  let c := g+1+(bitsAt vs 0).length
  let bs := bitsAt vs i
  let d := c+1+h
  let cap := max pk (d+1)
  let temp := reserved m c d
  let copy := fillWord temp (c+1) bs
  let out := fillWord m (c+1) bs
  dsimp only
  intro size zeros
  change bs.length < h at size
  change SearchCounter.Field m (c+1) (List.replicate h false) at zeros
  have anchor : g ≤ c := by dsimp [c]; omega
  have cd : c < d := by dsimp [d]; omega
  have limit : d+1 ≤ cap := le_max_right _ _
  have fit : pos ≤ w.length+1 := by have t:=reads.2.1; omega
  have active := active_shape layout
  have z (j : Nat) (lo : c < j) (hi : j < d) : m j=some false := by
    have a := zero_digit m h (c+1) (j-(c+1)) zeros (by dsimp [d] at hi; omega)
    simpa only [show c+1+(j-(c+1))=j by omega] using a
  have edge := field_end m (c+1) _ zeros
  simp only [List.length_replicate] at edge
  have openPath := open_field w pos g c d cap m (bitsAt vs 0) fit limit active.1 active.2 rfl cd z edge
  obtain ⟨a,h1,lo1,hi1,start⟩ := openPath tm pk room (le_max_left _ _)
  change travelRun opener w a (beginAt opener pos g tm pk m)=atCell (.inr true) pos g (tm+a) h1 temp at start
  have same (j : Nat) (hj : j ≤ c) := reserve_ext m c d j (Or.inl hj) cd
  have activeTemp := bindings_agree (u:=temp) layout same
  have free (j : Nat) (lo : c < j) (hi : j ≤ c+bs.length+1) : temp j=none :=
    reserve_blank m c d j lo (by dsimp [d]; omega)
  obtain ⟨b,h2,lo2,hi2,fetched,_,_⟩ := fetch_variable activeTemp w i pos (tm+a) h1 valid reads lo1 free
  change travelRun fetcher w b (beginAt fetcher pos g (tm+a) h1 temp)=
    atCell (.inr true) pos c ((tm+a)+b) h2 copy at fetched
  change h2 ≤ max h1 (c+bs.length+1) at hi2
  have bounded : h2 ≤ cap := hi2.trans (max_le hi1 (by dsimp [d] at limit; omega))
  have closePath := close_field w pos c h cap m bs fit size (youngest_end layout) zeros limit
  obtain ⟨e,h3,lo3,hi3,doneRun⟩ := closePath ((tm+a)+b) h2 lo2 bounded
  have afterFetch := timed_handoff fetcher closer w pos g (tm+a) h1 pos c h2 b e temp copy true fit lo1 fetched
  change travelRun closer w e (beginAt closer pos c ((tm+a)+b) h2 copy)=
    atCell (.inr true) pos c (((tm+a)+b)+e) h3 out at doneRun
  rw [doneRun] at afterFetch
  change travelRun (sequence fetcher closer) w (b+e) (beginAt (sequence fetcher closer) pos g (tm+a) h1 temp)=
    atCell (.inr true) pos c (((tm+a)+b)+e) h3 out at afterFetch
  have linked := timed_handoff opener (sequence fetcher closer) w pos g tm pk pos g h1 a (b+e) m temp true fit room start
  rw [afterFetch] at linked
  refine ⟨a+(b+e),h3,lo3,hi3,?_,padded_field m bs (c+1) h (by omega) zeros,?_⟩
  · change travelRun load w (a+(b+e)) (beginAt load pos g tm pk m)=
      atCell (.inr true) pos c (((tm+a)+b)+e) h3 out at linked
    rw [show ((tm+a)+b)+e=tm+(a+(b+e)) by omega] at linked
    exact linked
  · intro j hj
    change j < c+1 ∨ c+1+h ≤ j at hj
    exact fill_outside bs m (c+1) j (by omega)

/-- The first inactive field in the geometric stack has twice the current width.
Its right delimiter is within one cell of the allocator's existing peak bound. -/
theorem next_guard (j a k : Nat) : lastGuard (j+1) a k = lastGuard j a k+1+k*2^j := by
  induction j generalizing a k with
  | zero => simp [lastGuard]; omega
  | succ j ih =>
    change lastGuard (j+1) (a+k+1) (2*k)=lastGuard j (a+k+1) (2*k)+1+k*2^(j+1)
    rw [ih,show 2*k*2^j=k*2^(j+1) by rw [pow_succ]; ring]

theorem slot_edge (j depth a k : Nat) (hj : j ≤ depth) :
    lastGuard j a k+1+k*2^j ≤ stackPeak depth a k := by
  induction j generalizing depth a k with
  | zero =>
    simpa only [lastGuard,pow_zero,Nat.mul_one,show a+1+k=a+k+1 by omega] using peak_room depth a k
  | succ j ih =>
    cases depth with
    | zero => omega
    | succ depth =>
      have sub := ih depth (a+k+1) (2*k) (by omega)
      have width : (2*k)*2^j=k*2^(j+1) := by rw [pow_succ]; ring
      change lastGuard j (a+k+1) (2*k)+1+k*2^(j+1) ≤ stackPeak depth (a+k+1) (2*k)
      simpa only [width] using sub

theorem allocated_slot (base : Memory) (depth a k j : Nat) (stack : Stack base depth a k)
    (spare : j < depth) :
    let c := lastGuard j a k+1+k*2^j
    let h := 2*(k*2^j)
    SearchCounter.Field base (c+1) (List.replicate h false) ∧ c+1+h ≤ stackPeak depth a k := by
  have step := stack_at base (j+1) depth a k (by omega) stack
  have bound := slot_edge (j+1) depth a k (by omega)
  have size : k*2^(j+1)=2*(k*2^j) := by rw [pow_succ]; ring
  simpa only [next_guard,size] using And.intro step.2 bound

/-- At any active level with an unused child, assignments may differ from startup.
Only the child interval, including its right delimiter, must still contain its startup data. -/
theorem load_allocated {m : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs)
    (base : Memory) (depth a k j : Nat) (stack : Stack base depth a k) (spare : j < depth)
    (home : g=lastGuard j a k) (width : (bitsAt vs 0).length=k*2^j)
    (w : TapeMachine.Word) (i pos tm pk : Nat) (valid : i < vs.length)
    (reads : Reads w pos (.var :: Encoding.encodeIndex i)) (room : g+1 ≤ pk)
    (positive : 0 < k*2^j) (fits : (bitsAt vs i).length ≤ k*2^j) :
    let c := g+1+(bitsAt vs 0).length
    let h := 2*(k*2^j)
    (∀ y, c < y → y ≤ c+1+h → m y=base y) →
    ∃ t high, high ≤ max pk (stackPeak depth a k+1) ∧
      travelRun load w t (beginAt load pos g tm pk m) =
        atCell (.inr true) pos c (tm+t) high (fillWord m (c+1) (bitsAt vs i)) ∧
      SearchCounter.Field (fillWord m (c+1) (bitsAt vs i)) (c+1) (WordAdder.extendWord h (bitsAt vs i)) := by
  let c := g+1+(bitsAt vs 0).length
  let h := 2*(k*2^j)
  dsimp only
  intro same
  have slot := allocated_slot base depth a k j stack spare
  have shape : SearchCounter.Field base (c+1) (List.replicate h false) := by
    simpa only [c,h,home,width] using slot.1
  have limit : c+1+h ≤ stackPeak depth a k := by simpa only [c,h,home,width] using slot.2
  have zeros : SearchCounter.Field m (c+1) (List.replicate h false) := by
    -- Only this field and its end delimiter are read by the shape predicate.
    have segment (xs : List Bool) (x : Nat) (f : SearchCounter.Field base x xs)
        (eqn : ∀ y, x ≤ y → y ≤ x+xs.length → m y=base y) : SearchCounter.Field m x xs := by
      induction xs generalizing x with
      | nil => exact (eqn x le_rfl (by simp)).trans f
      | cons bit xs ih =>
        refine ⟨(eqn x le_rfl (by simp)).trans f.1,ih (x+1) f.2 ?_⟩
        intro y lo hi
        exact eqn y (by omega) (by simp only [List.length_cons]; omega)
    apply segment _ _ shape
    intro y lo hi
    simp only [List.length_replicate] at hi
    exact same y (by change c < y; omega) hi
  obtain ⟨t,z,_,hi,run,field,_⟩ := load_operand layout w i pos h tm pk valid reads room
    (by dsimp [h]; omega) zeros
  exact ⟨t,z,hi.trans (max_le_max_left _ (by omega)),run,field⟩

/-- The existing binder cleanup can release this operand at its full allocated width. -/
theorem release_operand (answer : Bool) (w : TapeMachine.Word) (m : Memory)
    (g pos h tm pk : Nat) (parent bs : List Bool)
    (fit : pos ≤ w.length+1) (guardCell : m g=none) (active : SearchCounter.Field m (g+1) parent)
    (size : bs.length ≤ h) :
    let c := g+1+parent.length
    SearchCounter.Field m (c+1) (List.replicate h false) → c+1 ≤ pk →
      travelRun cleanerProgram w (2*h+parent.length+5)
        (atCell (.inl (slotFor answer 0)) pos c tm pk (fillWord m (c+1) bs)) =
      atCell (.inr answer) pos g (tm+(2*h+parent.length+5)) (max pk (c+h+2)) m := by
  let c := g+1+parent.length
  let out := fillWord m (c+1) bs
  let bits := WordAdder.extendWord h bs
  dsimp only
  intro zeros room
  have len : bits.length=h := (WordAdder.extend_word bs h size).1
  have shape := padded_field m bs (c+1) h size zeros
  have outside : Outside out m c h := fun j hj => fill_outside bs m (c+1) j (by omega)
  have run := cleanup answer w m out g pos tm pk parent bits fit guardCell active
  dsimp only at run
  rw [show g+parent.length+1=c by dsimp [c]; omega,len] at run
  exact run outside zeros shape room

theorem load_into {m : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs)
    (p : TapeMachine.Program) (w : TapeMachine.Word) (i pos h tm pk : Nat) (valid : i < vs.length)
    (reads : Reads w pos (.var :: Encoding.encodeIndex i)) (room : g+1 ≤ pk) :
    let c := g+1+(bitsAt vs 0).length
    let bs := bitsAt vs i
    bs.length < h → SearchCounter.Field m (c+1) (List.replicate h false) →
    ∃ t high, high ≤ max pk (c+1+h+1) ∧ ∀ extra,
      travelRun (sequence load p) w (t+extra) (beginAt (sequence load p) pos g tm pk m) =
        liftConfig (simState load.states) (travelRun p w extra
          (beginAt p pos c (tm+t) high (fillWord m (c+1) bs))) := by
  dsimp only
  intro size zeros
  obtain ⟨t,z,_,hi,run,_,_⟩ := load_operand layout w i pos h tm pk valid reads room size zeros
  exact ⟨t,z,hi,fun extra => timed_handoff load p w pos g tm pk pos _ z t extra m _ true
    (by have bound:=reads.2.1; omega) room run⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand
