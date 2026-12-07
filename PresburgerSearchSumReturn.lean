module

public import PresburgerSearchVariablePair

/-! Gather the second lane into the original accumulator, erasing the operand workspace. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn

abbrev Pc := Fin 13

def carrying (b : Bool) : Pc := if b then 12 else 11

def code (q : Pc) (v : Option Bool) : TapeMachine.Action 13 :=
  match q.val with
  | 0 => .move 1 (some true) .stay .left
  | 1 => .move (if v.isSome then 1 else 2) v .stay .left
  | 2 => .move 3 v .stay .left
  | 3 => .move (if v.isSome then 3 else 4) none .stay .left
  | 4 => if v.isSome then .move 4 none .stay .left else .move 6 v .stay .right
  | 6 => .move 7 (some false) .stay .right
  | 7 => .move (if v.isSome then 8 else 7) none .stay .right
  | 8 => match v with
    | some b => .move (carrying b) none .stay .left
    | none => .move 9 none .stay .left
  | 9 => .move (if v.isSome then 10 else 9) none .stay .left
  | 10 => if v.isSome then .move 10 v .stay .left else .halt true
  | _ => if v.isSome then .move 6 (some (decide (q.val=12))) .stay .right
         else .move q v .stay .left

def gather := device (0 : Pc) code

theorem digitStep {w : TapeMachine.Word} {pos cap : Nat} (fit : pos ≤ w.length+1)
    (q r : Pc) (x y : Nat) (m : Memory) (v : Option Bool) (dir : TapeMachine.Motion)
    (op : code q (m x)=.move r v .stay dir) (dest : TapeMachine.shift x dir=y) (room : y+1 ≤ cap) :
    Walk gather w pos cap (.inl q) x m (.inl r) y (SearchCounter.put m x v) :=
  putStep (p:=gather) fit q r x y m _ v dir op dest rfl room

theorem clear_out (m : Memory) (g n i : Nat) (outside : i ≤ g ∨ g+n < i) :
    clearBetween m g (g+n+1) i=m i := ite_eq_right (by omega)

theorem wipe_down (w : TapeMachine.Word) (pos cap g n : Nat) (m : Memory) (q : Pc)
    (fit : pos ≤ w.length+1) (space : g+n+1 ≤ cap)
    (rule : ∀ i, g < i → i ≤ g+n → code q (m i)=.move q none .stay .left) :
    Walk gather w pos cap (.inl q) (g+n) m (.inl q) g (clearBetween m g (g+n+1)) := by
  let u := clearBetween m g (g+n+1)
  let mem := fun j => splice u m (g+j)
  have path : ∀ j, j ≤ n → Walk gather w pos cap (.inl q) (g+j) (mem j) (.inl q) g (mem 0) := by
    intro j hj
    induction j with
    | zero => exact still gather w pos cap q g (mem 0)
    | succ j ih =>
      let x := g+(j+1)
      have seen : mem (j+1) x=m x := ite_eq_left (le_refl _)
      have erased : u x=none := ite_eq_left (by dsimp [x]; omega)
      have one := putStep (p:=gather) (cap:=cap) fit q q x (g+j) (mem (j+1)) (mem j)
        (u x) .left (by change code q (mem (j+1) x)=_; rw [seen,erased]; exact rule x (by dsimp [x]; omega) (by dsimp [x]; omega))
        (by change g+(j+1)-1=g+j; omega) (splice_step u m (g+j)) (by omega)
      exact join one (ih (by omega))
  have beg : mem n=m := by
    funext i
    by_cases h : i ≤ g+n
    · exact ite_eq_left h
    · exact (ite_eq_right h : mem n i=u i).trans (clear_out m g n i (Or.inr (by omega)))
  have doneMem : mem 0=u := by
    funext i
    by_cases h : i ≤ g
    · exact (ite_eq_left h : mem 0 i=m i).trans (clear_out m g n i (Or.inl h)).symm
    · exact ite_eq_right h
  simpa only [beg,doneMem] using path n (le_refl _)

theorem scan_gap (w : TapeMachine.Word) (pos cap d x : Nat) (m : Memory)
    (fit : pos ≤ w.length+1) (dx : d+1 ≤ x) (space : x+1 ≤ cap)
    (blank : ∀ i, d < i → i < x → m i=none) :
    Walk gather w pos cap (.inl (7 : Pc)) (d+1) m (.inl (7 : Pc)) x m := by
  apply sweepWrite (p:=gather) fit (7 : Pc) (d+1) x m m dx space (fun _ _ => rfl)
  intro i lo hi
  change code 7 (m i)=_
  rw [blank i (by omega) hi]; rfl

/-- d is the next output cell, x the next pair, and e the tagged end of the row.
The reference tape already contains the desired digits. -/
theorem consume (w : TapeMachine.Word) (pos cap e : Nat) (target : Memory)
    (fit : pos ≤ w.length+1) (space : e+2 ≤ cap) (ps : List WordAdder.Column)
    (d x : Nat) (m : Memory) (gap : d+1 < x) (edge : x+2*ps.length=e)
    (anchor : m d=some false) (blank : ∀ i, d < i → i < x → m i=none)
    (row : SearchCounter.Field m x (WordAdder.weave ps ++ [true]))
    (out : SearchCounter.Field target d (ps.map Prod.snd))
    (clear : ∀ i, d+ps.length ≤ i → i ≤ e → target i=none)
    (agrees : ∀ i, i < d ∨ e < i → m i=target i) :
    Walk gather w pos cap (.inl (7 : Pc)) (d+1) m (.inl (10 : Pc)) (d+ps.length-1) target := by
  induction ps generalizing d x m with
  | nil =>
    change x+2*0=e at edge
    have xe : x=e := by omega
    have first : m x=some true := row.1
    have last : m (x+1)=none := row.2
    let u := SearchCounter.put m x none
    have erased (i : Nat) (lo : d < i) (hi : i ≤ x) : u i=none := by
      by_cases eq : i=x
      · subst i; exact ite_eq_left rfl
      · exact (ite_eq_right eq : u i=m i).trans (blank i lo (by omega))
    have seek := scan_gap w pos cap d x m fit (by omega) (by omega) blank
    have hit := digitStep fit (7 : Pc) 8 x (x+1) m none .right (by rw [first]; rfl) rfl (by omega : x+1+1 ≤ cap)
    have endBlank : u (x+1)=none := (ite_eq_right (by omega : x+1 ≠ x) : u (x+1)=m (x+1)).trans last
    have turn := readStep (p:=gather) (cap:=cap) fit (8 : Pc) (9 : Pc) (x+1) x u .left
      (by change code 8 (u (x+1))=_; rw [endBlank]; rfl) rfl (by omega)
    have back := sweepBack (p:=gather) (cap:=cap) fit (9 : Pc) d x u (by omega) (by omega)
      (by intro i lo hi; change code 9 (u i)=_; rw [erased i lo hi]; rfl)
    have mark : u d=some false := (ite_eq_right (by omega : d ≠ x) : u d=m d).trans anchor
    have equal : SearchCounter.put u d none=target := by
      funext i
      by_cases hd : i=d
      · subst i; exact (ite_eq_left rfl : SearchCounter.put u d none d=none).trans (clear d (by simp) (by omega)).symm
      · rw [SearchCounter.put,ite_eq_right hd]
        by_cases insideGap : (d < i ∧ i ≤ x)
        · exact (erased i insideGap.1 insideGap.2).trans (clear i (by simpa using insideGap.1.le) (by omega)).symm
        · exact (ite_eq_right (by omega : i ≠ x) : u i=m i).trans (agrees i (by omega))
    have finish := putStep (p:=gather) (cap:=cap) fit (9 : Pc) (10 : Pc) d (d-1) u target none .left
      (by change code 9 (u d)=_; rw [mark]; rfl) rfl equal (by omega)
    exact join seek (join hit (join turn (join back finish)))
  | cons pair ps ih =>
    rcases pair with ⟨a,b⟩
    simp only [List.length_cons] at edge clear ⊢
    have seqA : m x=some a := row.1
    have seqB : m (x+1)=some b := row.2.1
    have tailRow : SearchCounter.Field m (x+2) (WordAdder.weave ps ++ [true]) := row.2.2
    let u := SearchCounter.put m x none
    let v := SearchCounter.put u (x+1) none
    let z := SearchCounter.put v d (some b)
    let next := SearchCounter.put z (d+1) (some false)
    have same (i : Nat) (away : i ≠ x ∧ i ≠ x+1 ∧ i ≠ d ∧ i ≠ d+1) : next i=m i := by
      simp only [next,z,v,u,SearchCounter.put,ite_eq_right away.1,ite_eq_right away.2.1,ite_eq_right away.2.2.1,ite_eq_right away.2.2.2]
    have empty (i : Nat) (lo : d < i) (hi : i ≤ x+1) : v i=none := by
      by_cases h : i=x+1
      · exact ite_eq_left h
      · rw [show v i=u i from ite_eq_right h]
        by_cases hx : i=x
        · exact ite_eq_left hx
        · exact (ite_eq_right hx : u i=m i).trans (blank i lo (by omega))
    have mark : v d=some false := by simpa only [v,u,SearchCounter.put,ite_eq_right (by omega : d ≠ x+1),ite_eq_right (by omega : d ≠ x)] using anchor
    have seek := scan_gap w pos cap d x m fit (by omega) (by omega) blank
    have first := digitStep fit (7 : Pc) 8 x (x+1) m none .right (by rw [seqA]; rfl) rfl (by omega : x+1+1 ≤ cap)
    have second := digitStep fit (8 : Pc) (carrying b) (x+1) x u none .left
      (by rw [show u (x+1)=some b from (ite_eq_right (by omega : x+1 ≠ x) : u (x+1)=m (x+1)).trans seqB]; rfl) rfl (by omega : x+1 ≤ cap)
    have back := sweepBack (p:=gather) (cap:=cap) fit (carrying b) d x v (by omega) (by omega)
      (by intro i lo hi; change code (carrying b) (v i)=_; rw [empty i lo (by omega)]; cases b <;> rfl)
    have save := digitStep fit (carrying b) 6 d (d+1) v (some b) .right
      (by rw [mark]; cases b <;> rfl) rfl (by omega : d+1+1 ≤ cap)
    have tag := digitStep fit (6 : Pc) 7 (d+1) (d+2) z (some false) .right rfl rfl (by omega : d+2+1 ≤ cap)
    have recRun := ih (d+1) (x+2) next (by omega) (by omega) (ite_eq_left rfl)
      (by intro i lo hi
          exact (ite_eq_right (by omega : i ≠ d+1) : next i=z i).trans
            ((ite_eq_right (by omega : i ≠ d) : z i=v i).trans (empty i (by omega) (by omega))))
      (SearchCounter.field_agree m next _ _ (fun i hi => same i (by omega)) tailRow)
      out.2 (by intro i lo hi; exact clear i (by omega) hi)
      (by intro i outside
          by_cases h : i=d
          · subst i
            exact (ite_eq_right (by omega : d ≠ d+1) : next d=z d).trans
              ((ite_eq_left rfl : z d=some b).trans out.1.symm)
          · exact (same i (by omega)).trans (agrees i (by omega)))
    rw [show d+(ps.length+1)-1=(d+1)+ps.length-1 by omega]
    exact join seek (join first (join second (join back (join save (join tag recRun)))))

theorem tag_field (old u : Memory) (bs : List Bool) (x : Nat)
    (field : SearchCounter.Field old x bs)
    (keep : ∀ i, x ≤ i → i < x+bs.length → u i=old i)
    (tag : u (x+bs.length)=some true) (last : u (x+bs.length+1)=none) :
    SearchCounter.Field u x (bs ++ [true]) := by
  induction bs generalizing x with
  | nil => exact ⟨tag,last⟩
  | cons b bs ih =>
    simp only [List.length_cons] at keep tag last
    have nextEnd : x + (bs.length + 1) = (x + 1) + bs.length := by omega
    rw [nextEnd] at tag last
    exact ⟨(keep x (by omega) (by omega)).trans field.1,
      ih (x+1) field.2 (fun i lo hi => keep i (by omega) (by omega)) tag last⟩

/-- Return the sum lane to the near field. All scratch through the tagged end is reclaimed. -/
theorem return_row (w : TapeMachine.Word) (pos cap c k s r R E : Nat)
    (near far : List Bool) (ps : List WordAdder.Column) (dirty target : Memory)
    (fit : pos ≤ w.length+1) (space : E+2 ≤ cap)
    (cs : c+1+k=s) (sr : s+1+k=r) (baseEq : r+2=R) (edge : R+2*k=E)
    (hn : near.length=k) (hf : far.length=k) (hp : ps.length=k)
    (gate : dirty c=none) (nf : SearchCounter.Field dirty (c+1) near)
    (ff : SearchCounter.Field dirty (s+1) far) (spare : dirty (r+1)=none)
    (row : SearchCounter.Field dirty R (WordAdder.weave ps)) (last : dirty (E+1)=none)
    (out : SearchCounter.Field target (c+1) (ps.map Prod.snd))
    (clear : ∀ i, s ≤ i → i ≤ E → target i=none)
    (same : ∀ i, i ≤ c ∨ E < i → dirty i=target i) :
    Segment gather w cap pos E dirty pos c target := by
  let tag := SearchCounter.put dirty E (some true)
  let mid := clearBetween tag s (s+k+1)
  let low := clearBetween mid c (c+k+1)
  let ready := SearchCounter.put low (c+1) (some false)
  have wn := WordAdder.OperandStage.EqualityReader.weave_size ps
  have ns : dirty s=none := by simpa only [hn,cs] using field_end dirty (c+1) near nf
  have fs : dirty r=none := by simpa only [hf,sr] using field_end dirty (s+1) far ff
  have tagged (i : Nat) (h : i ≠ E) : tag i=dirty i := ite_eq_right h
  have midOld (i : Nat) (h : i ≤ s) : mid i=dirty i :=
    (clear_out tag s k i (Or.inl h)).trans (tagged i (by omega))
  have one := digitStep fit (0 : Pc) 1 E (E-1) dirty (some true) .left rfl rfl (by omega : E-1+1 ≤ cap)
  have cross := sweepBack (p:=gather) (cap:=cap) fit (1 : Pc) (r+1) (E-1) tag
    (by omega) (by omega) (by
      intro i lo hi
      obtain ⟨b,hb⟩ := inside row i (by omega) (by omega)
      change code 1 (tag i)=_
      rw [tagged i (by omega),hb]; rfl)
  have turn := readStep (p:=gather) (cap:=cap) fit (1 : Pc) (2 : Pc) (r+1) r tag .left
    (by change code 1 (tag (r+1))=_; rw [tagged _ (by omega),spare]; rfl) rfl (by omega)
  have down := readStep (p:=gather) (cap:=cap) fit (2 : Pc) (3 : Pc) r (s+k) tag .left
    rfl (by change r-1=s+k; omega) (by omega)
  have farWipe := wipe_down w pos cap s k tag 3 fit (by omega) (by
    intro i lo hi
    obtain ⟨b,hb⟩ := inside ff i (by omega) (by omega)
    rw [tagged i (by omega),hb]; rfl)
  have turn2 := readStep (p:=gather) (cap:=cap) fit (3 : Pc) (4 : Pc) s (c+k) mid .left
    (by change code 3 (mid s)=_; rw [midOld s (le_refl _),ns]; rfl)
    (by change s-1=c+k; omega) (by omega)
  have nearWipe := wipe_down w pos cap c k mid 4 fit (by omega) (by
    intro i lo hi
    obtain ⟨b,hb⟩ := inside nf i (by omega) (by omega)
    rw [midOld i (by omega),hb]; rfl)
  have enter := readStep (p:=gather) (cap:=cap) fit (4 : Pc) (6 : Pc) c (c+1) low .right
    (by
      have h : low c=none := (clear_out mid c k c (Or.inl (le_refl _))).trans ((midOld c (by omega)).trans gate)
      change code 4 (low c)=_
      rw [h]; rfl) rfl (by omega)
  have seed := digitStep fit (6 : Pc) 7 (c+1) (c+2) low (some false) .right rfl rfl (by omega : c+2+1 ≤ cap)
  have outer (i : Nat) (h : i ≤ c ∨ r ≤ i) (ne : i ≠ c+1) : ready i=tag i :=
    (ite_eq_right ne : ready i=low i).trans ((clear_out mid c k i (by omega)).trans (clear_out tag s k i (by omega)))
  have gaps (i : Nat) (lo : c+1 < i) (hi : i < R) : ready i=none := by
    rw [show ready i=low i from ite_eq_right (by omega)]
    by_cases inn : (i < s)
    · exact ite_eq_left (by omega)
    · rw [show low i=mid i from clear_out mid c k i (by omega)]
      by_cases eq : i=s
      · subst i; exact (midOld s (le_refl _)).trans ns
      · by_cases inn2 : (i < r)
        · exact ite_eq_left (by omega)
        · rw [show mid i=tag i from clear_out tag s k i (by omega),tagged i (by omega)]
          rcases (show i=r ∨ i=r+1 by omega) with h | h
          · simpa only [h] using fs
          · simpa only [h] using spare
  have row' := tag_field dirty ready _ R row
    (fun i lo hi => (outer i (by omega) (by omega)).trans (tagged i (by omega)))
    (by rw [show R+(WordAdder.weave ps).length=E by omega,outer E (by omega) (by omega)]; exact ite_eq_left rfl)
    (by rw [show R+(WordAdder.weave ps).length=E by omega,outer (E+1) (by omega) (by omega),tagged _ (by omega)]; exact last)
  have move := consume w pos cap E target fit space ps (c+1) R ready (by omega) (by omega)
    (ite_eq_left rfl) gaps row' out (fun i lo hi => clear i (by omega) hi)
    (fun i h => (outer i (by omega) (by omega)).trans ((tagged i (by omega)).trans (same i (by omega))))
  rw [show c+1+ps.length-1=c+k by omega] at move
  have retreat := sweepBack (p:=gather) (cap:=cap) fit (10 : Pc) c (c+k) target (by omega) (by omega) (by
    intro i lo hi
    obtain ⟨b,hb⟩ := inside out i (by omega) (by rw [List.length_map]; omega)
    change code 10 (target i)=_
    rw [hb]; rfl)
  have finish := haltStep (p:=gather) (w:=w) (pos:=pos) (cap:=cap) (10 : Pc) c target (by
    change code 10 (target c)=_
    rw [← same c (Or.inl (le_refl _)),gate]; rfl)
  exact join one (join cross (join turn (join down (join farWipe (join turn2
    (join nearWipe (join enter (join seed (join move (join retreat finish))))))))))

def returningAdder := sequence pairAdder gather
theorem evaluate_pair {m : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs)
    (w : TapeMachine.Word) (i j : Fin vs.length) (pos k tm pk : Nat)
    (read : Reads w pos (Encoding.encodeTerm (pairTerm i j))) (room : g+1 ≤ pk)
    (wi : (bitsAt vs i.val).length < k) (wj : (bitsAt vs j.val).length < k) :
    let c := nearGuard g vs
    let s := c+1+k
    let r := s+1+k
    let row := r+2
    let env : Env vs.length := fun v => SearchCounter.number (bitsAt vs v.val)
    SearchCounter.Field m (c+1) (List.replicate k false) →
    (∀ n, (s < n) → n ≤ row+2*k+1 → m n=none) →
    ∃ (ticks high : Nat) (digits : List Bool), high ≤ max pk (row+2*k+2) ∧ digits.length=k ∧
      SearchCounter.number digits=(pairTerm i j).eval env ∧
      SearchCounter.Field (fillWord m (c+1) digits) (c+1) digits ∧
      travelRun returningAdder w ticks (beginAt returningAdder pos g tm pk m) =
        atCell (.inr true) (pos+(Encoding.encodeTerm (pairTerm i j)).length) c
          (tm+ticks) high (fillWord m (c+1) digits) := by
  let c := nearGuard g vs
  let s := c+1+k
  let r := s+1+k
  let row := r+2
  let cap := max pk (row+2*k+2)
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
  change ∀ n, (s < n) → n ≤ row+2*k+1 → m n=none at free
  have bound : row+2*k+2 ≤ cap := le_max_right _ _
  obtain ⟨ready,near,far,ext⟩ := prepare_pair layout w i j pos k cap read wi wj zero
    (fun n lo hi => free n lo (by omega)) (by change s+k+1 ≤ cap; omega)
  obtain ⟨t,h,home,small,run⟩ := ready tm pk room (le_max_left _ _)
  change travelRun preparePair w t (beginAt preparePair pos g tm pk m)=atCell (.inr true) dst c (tm+t) h both at run
  have fit : dst ≤ w.length+1 := WordAdder.OperandStage.EqualityReader.SyntaxSkip.end_fits w _ pos (by have := read.2.1; omega) read
  have shape := WordAdder.OperandStage.stage_add w both b a c dst (tm+t) h fit home (br.1.trans ar.1.symm)
  dsimp only at shape
  rw [br.1,ar.1,show c+k+1=s by omega,show s+k+1=r by omega] at shape
  obtain ⟨v,z,out,hi,finish,field,keep⟩ := shape near far
    (fun n lo hn => (ext n (Or.inr (by omega))).trans (free n (by omega) (by omega)))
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
  let cols := WordAdder.resultRow false (b.zip a)
  let digits := cols.map Prod.snd
  let target := fillWord m (c+1) digits
  have hp : cols.length=k :=
    (WordAdder.result_length (b.zip a) false).trans ((WordAdder.zip_words b a (br.1.trans ar.1.symm)).2.2.trans br.1)
  have hd : digits.length=k := by simpa only [digits,List.length_map] using hp
  have nz : m s=none := by simpa only [List.length_replicate,cs] using field_end m (c+1) _ zero
  have output := fill_field digits m (c+1) (by rw [hd,cs]; exact nz)
  have farAway (n : Nat) (hn : n ≤ c ∨ row+2*k ≤ n) : out n=m n :=
    (keep n (by omega)).trans (ext n (by omega))
  have nearField := field_prefix both out b (c+1)
    (fun n hn => keep n (Or.inl (by rw [br.1] at hn; omega))) near
  have farField := field_prefix both out a (s+1)
    (fun n hn => keep n (Or.inl (by rw [ar.1] at hn; omega))) far
  have blank : out (r+1)=none :=
    (keep _ (Or.inl (by omega))).trans ((ext _ (Or.inr (by omega))).trans (free _ (by omega) (by omega)))
  have clean := return_row w dst cap c k s r row (row+2*k) b a cols out target fit bound
    cs sr baseEq rfl br.1 ar.1 hp ((farAway c (Or.inl le_rfl)).trans (youngest_end layout))
    nearField farField blank field
    ((farAway _ (Or.inr (by omega))).trans (free _ (by omega) (by omega))) output
    (by intro n lo hn
        apply (fill_outside digits m (c+1) n (Or.inr (by rw [hd]; omega))).trans
        by_cases h : n=s
        · simpa only [h] using nz
        · exact free n (by omega) (by omega))
    (by intro n hn
        exact (farAway n (by omega)).trans (fill_outside digits m (c+1) n (by rw [hd]; omega)).symm)
  have enough := run_room pairAdder w (t+v) (beginAt pairAdder pos g tm pk m) room
  rw [linked] at enough
  obtain ⟨steps,high,_,limit,back⟩ := clean (tm+(t+v)) z enough (hi.trans (max_le small (by omega)))
  have complete := timed_handoff pairAdder gather w pos g tm pk dst (row+2*k) z (t+v) steps m out false
    (by have := read.2.1; omega) room linked
  rw [back] at complete
  refine ⟨(t+v)+steps,high,digits,limit,hd,?_,output,?_⟩
  · change SearchCounter.number (WordAdder.addWords false b a)=SearchCounter.number (bitsAt vs i.val)+SearchCounter.number (bitsAt vs j.val)
    rw [good.2.2,ar.2,br.2]
    exact Nat.add_comm (SearchCounter.number (bitsAt vs j.val)) (SearchCounter.number (bitsAt vs i.val))
  · change travelRun returningAdder w ((t+v)+steps) (beginAt returningAdder pos g tm pk m) =
      atCell (.inr true) dst c (tm+((t+v)+steps)) high target
    rw [← Nat.add_assoc tm (t+v) steps]
    exact complete

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn
