module

public import PresburgerSearchAccess

/-! Copy an indexed binary assignment to a contiguous fresh field beyond the youngest active binder. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch

abbrev Q := Fin 20

def send (b : Option Bool) : Q :=
  match b with | none => 2 | some false => 3 | some true => 4
def outward (b : Option Bool) : Q :=
  match b with | none => 5 | some false => 6 | some true => 7
def suffixScan (b : Bool) : Q := if b then 9 else 8
def appendBit (b : Bool) : Q := if b then 11 else 10
def trackBack (b : Bool) : Q := if b then 13 else 12
def back (b : Bool) : Q := if b then 15 else 14
def inward (b : Bool) : Q := if b then 17 else 16
def findHole (b : Bool) : Q := if b then 19 else 18

def carryOutward (b : Option Bool) (sym : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 20 :=
  match sym with
  | .token .indexStep => .move (outward b) v .left .right
  | .token .var => match b with
    | none => .halt true
    | some bit => .move (appendBit bit) v .stay .right
  | _ => .halt false

def copyCode (q : Q) (sym : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 20 :=
  match q.val with
  | 0 => .move 1 v .stay .right
  | 1 => match v with
    | none => .move (send none) v .left .stay
    | some b => .move (suffixScan b) none .stay .right
  | 2 => carryOutward none sym v
  | 3 => carryOutward (some false) sym v
  | 4 => carryOutward (some true) sym v
  | 5 | 6 | 7 => if v.isSome then .move q v .stay .right
                   else .move (send (if q.val=5 then none else some (decide (q.val=7)))) v .stay .stay
  | 8 | 9 => if v.isSome then .move q v .stay .right
              else .move (send (some (decide (q.val=9)))) v .left .stay
  | 10 | 11 => if v.isSome then .move q v .stay .right
                else .move (trackBack (decide (q.val=11))) (some (decide (q.val=11))) .stay .left
  | 12 | 13 => if v.isSome then .move q v .stay .left
                else .move (back (decide (q.val=13))) v .right .stay
  | 14 | 15 => match sym with
    | .token .indexStep => .move (inward (decide (q.val=15))) v .right .left
    | .token .indexEnd => .move (findHole (decide (q.val=15))) v .stay .left
    | _ => .halt false
  | 16 | 17 => if v.isSome then .move q v .stay .left
                else .move (back (decide (q.val=17))) v .stay .stay
  | _ => if v.isSome then .move q v .stay .left else .move 1 (some (decide (q.val=19))) .stay .right

def copier : TapeMachine.Program := ⟨20,0,copyCode⟩

def Trip (w : TapeMachine.Word) (cap : Nat) (q : Sum Q Bool) (p x : Nat) (m : Memory)
    (r : Sum Q Bool) (j y : Nat) (u : Memory) : Prop :=
  ∀ tm pk, x+1 ≤ pk → pk ≤ cap → ∃ t high, y+1 ≤ high ∧ high ≤ cap ∧
    travelRun copier w t (atCell q p x tm pk m) = atCell r j y (tm+t) high u

theorem chain {w : TapeMachine.Word} {cap p x j y k z : Nat} {a b c : Sum Q Bool} {m u v : Memory}
    (h : Trip w cap a p x m b j y u) (l : Trip w cap b j y u c k z v) :
    Trip w cap a p x m c k z v := by
  intro tm pk room old
  obtain ⟨t,h1,lo,hi,r1⟩ := h tm pk room old
  obtain ⟨n,h2,lo2,hi2,r2⟩ := l (tm+t) h1 lo hi
  refine ⟨t+n,h2,lo2,hi2,?_⟩
  have path := (travel_add copier w t n (atCell a p x tm pk m)).trans
    ((congrArg (travelRun copier w n) r1).trans r2)
  exact path.trans (congrArg (fun clock => atCell c k z clock h2 v) (Nat.add_assoc tm t n))

theorem idle (w : TapeMachine.Word) (cap : Nat) (q : Q) (p x : Nat) (m : Memory) :
    Trip w cap (.inl q) p x m (.inl q) p x m := by
  intro tm pk room old
  exact ⟨0,pk,room,old,rfl⟩

theorem writeStep {w : TapeMachine.Word} {cap : Nat} (q r : Q) (p x j y : Nat)
    (m u : Memory) (v : Option Bool) (di dw : TapeMachine.Motion)
    (act : copyCode q (TapeMachine.scanInput w p) (m x)=.move r v di dw)
    (ip : TapeMachine.shift p di=j) (wp : TapeMachine.shift x dw=y)
    (write : SearchCounter.put m x v=u) (fit : j ≤ w.length+1) (space : y+1 ≤ cap) :
    Trip w cap (.inl q) p x m (.inl r) j y u := by
  intro tm pk _ old
  refine ⟨1,max pk (y+1),le_max_right _ _,max_le old space,?_⟩
  rw [travel_one]
  change TapeMachine.perform w (atCell (.inl q) p x tm pk m) (copyCode q (TapeMachine.scanInput w p) (m x))=_
  rw [act]
  change atCell (.inl r) (min (TapeMachine.shift p di) (w.length+1)) (TapeMachine.shift x dw)
    (tm+1) (max pk (TapeMachine.shift x dw+1)) (SearchCounter.put m x v)=_
  rw [ip,wp,min_eq_left fit,write]

theorem move {w : TapeMachine.Word} {cap : Nat} (q r : Q) (p x j y : Nat)
    (m : Memory) (di dw : TapeMachine.Motion)
    (act : copyCode q (TapeMachine.scanInput w p) (m x)=.move r (m x) di dw)
    (ip : TapeMachine.shift p di=j) (wp : TapeMachine.shift x dw=y)
    (fit : j ≤ w.length+1) (space : y+1 ≤ cap) : Trip w cap (.inl q) p x m (.inl r) j y m :=
  writeStep q r p x j y m m _ di dw act ip wp (SearchCounter.put_read _ _) fit space

theorem across {w : TapeMachine.Word} {cap : Nat} (q : Q) (p : Nat) (m : Memory)
    (addr : Nat → Nat) (n : Nat)
    (one : ∀ j < n, Trip w cap (.inl q) p (addr j) m (.inl q) p (addr (j+1)) m) :
    Trip w cap (.inl q) p (addr 0) m (.inl q) p (addr n) m := by
  induction n with
  | zero => exact idle _ _ _ _ _ _
  | succ n ih => exact chain (ih (fun j hj => one j (by omega))) (one n (by omega))

theorem sweepR {w : TapeMachine.Word} {cap : Nat} (q : Q) (p a b : Nat) (m : Memory)
    (fit : p ≤ w.length+1) (order : a ≤ b) (space : b+1 ≤ cap)
    (act : ∀ x, a ≤ x → x < b → copyCode q (TapeMachine.scanInput w p) (m x)=.move q (m x) .stay .right) :
    Trip w cap (.inl q) p a m (.inl q) p b m := by
  have h := across (w:=w) (cap:=cap) q p m (fun j => a+j) (b-a) (fun j hj =>
    move q q p (a+j) p (a+(j+1)) m .stay .right (act _ (by omega) (by omega))
      rfl (by change a+j+1=a+(j+1); omega) fit (by omega))
  simpa only [Nat.add_zero,show a+(b-a)=b by omega] using h

theorem sweepL {w : TapeMachine.Word} {cap : Nat} (q : Q) (p a b : Nat) (m : Memory)
    (fit : p ≤ w.length+1) (order : a ≤ b) (space : b+1 ≤ cap)
    (act : ∀ x, a < x → x ≤ b → copyCode q (TapeMachine.scanInput w p) (m x)=.move q (m x) .stay .left) :
    Trip w cap (.inl q) p b m (.inl q) p a m := by
  have h := across (w:=w) (cap:=cap) q p m (fun j => b-j) (b-a) (fun j hj =>
    move q q p (b-j) p (b-(j+1)) m .stay .left (act _ (by omega) (by omega))
      rfl (by change b-j-1=b-(j+1); omega) fit (by omega))
  simpa only [Nat.sub_zero,show b-(b-a)=a by omega] using h

/-- Delimiters of the younger fields crossed on each round trip. -/
inductive Corridor (m : Memory) : Nat → Nat → Nat → Prop where
  | here (a : Nat) : Corridor m a a 0
  | cons {a b c n : Nat} (lt : a < b) (leftBlank : m a=none) (rightBlank : m b=none)
      (digits : ∀ x, a < x → x < b → m x ≠ none) (tail : Corridor m b c n) :
      Corridor m a c (n+1)

theorem ordered {m : Memory} {a b n : Nat} (r : Corridor m a b n) : a ≤ b := by
  induction r with
  | here => omega
  | cons lt _ _ _ _ ih => omega

theorem corridor_agree {m u : Memory} {a c n : Nat} (r : Corridor m a c n)
    (agree : ∀ x, a ≤ x → x ≤ c → u x=m x) : Corridor u a c n := by
  revert agree
  induction r with
  | here => intro _; exact .here _
  | @cons a b c n lt l h digits tail ih =>
    intro agree
    have le := ordered tail
    exact .cons lt ((agree a le_rfl (by omega)).trans l) ((agree b (by omega) le).trans h)
      (fun x lo hi => by rw [agree x (by omega) (by omega)]; exact digits x lo hi)
      (ih (fun x lo hi => agree x (by omega) hi))

theorem append_corridor {m : Memory} {a b n : Nat} (r : Corridor m a b n)
    (bs : List Bool) (blank : m b=none) (f : SearchCounter.Field m (b+1) bs) :
    Corridor m a (b+1+bs.length) (n+1) := by
  revert blank f
  induction r with
  | here b =>
    intro blank f
    refine .cons (by omega : b < b+1+bs.length) blank (field_end _ _ _ f) ?_ (.here _)
    intro x lo hi
    have hit := SearchCounter.field_inside m bs (b+1) (x-(b+1)) f (by omega)
    simpa only [show b+1+(x-(b+1))=x by omega] using hit
  | cons lt l h digits tail ih =>
    intro blank f
    exact .cons lt l h digits (ih blank f)

theorem binding_corridor {m : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs) :
    ∀ i, i < vs.length → ∃ a, a+hops vs i=g+i ∧
      Corridor m (a+1+(bitsAt vs i).length) (g+1+(bitsAt vs 0).length) i := by
  induction layout with
  | first g bs blank f =>
    intro i valid
    cases i with
    | zero => exact ⟨g,rfl,.here _⟩
    | succ i => simp only [List.length_cons,List.length_nil] at valid; omega
  | @push g bs older parent child f ih =>
    intro i valid
    cases i with
    | zero => exact ⟨_,rfl,.here _⟩
    | succ i =>
      obtain ⟨a,dist,cross⟩ := ih i (by simp only [List.length_cons] at valid ⊢; omega)
      have edge := field_end m (g+1) bs (top_field parent bs older rfl).2
      have addr : g+1+bs.length=g+bs.length+1 := by omega
      change Corridor m _ (g+1+bs.length) i at cross
      rw [addr] at edge cross
      refine ⟨a,by simp only [hops]; omega,append_corridor cross child edge f⟩

theorem index_symbols (w : TapeMachine.Word) (n p : Nat) (h : Reads w p (Encoding.encodeIndex n)) :
    TapeMachine.scanInput w (p+n)=.token .indexEnd ∧
    ∀ j < n, TapeMachine.scanInput w (p+j)=.token .indexStep := by
  induction n generalizing p with
  | zero => exact ⟨h.1,by intro j hj; omega⟩
  | succ n ih =>
    obtain ⟨e,fit,rest⟩ := h
    obtain ⟨last,earlier⟩ := ih (p+1) rest
    refine ⟨by simpa only [show p+1+n=p+(n+1) by omega] using last,?_⟩
    intro j hj
    cases j with
    | zero => exact e
    | succ j => simpa only [show p+1+j=p+(j+1) by omega] using earlier j (by omega)

theorem route {w : TapeMachine.Word} {cap p a c n : Nat} {m : Memory} (r : Corridor m a c n)
    (fit : p+1+n ≤ w.length+1) (space : c+1 ≤ cap)
    (steps : ∀ j < n, TapeMachine.scanInput w (p+1+j)=.token .indexStep) :
    (∀ flag, Trip w cap (.inl (send flag)) (p+n) a m (.inl (send flag)) p c m) ∧
    (∀ bit, Trip w cap (.inl (back bit)) (p+1) c m (.inl (back bit)) (p+1+n) a m) := by
  revert fit space steps
  induction r with
  | here a =>
    intro _ _ _
    exact ⟨fun flag => idle _ _ _ _ _ _,fun bit => idle _ _ _ _ _ _⟩
  | @cons a b c n lt lb rb digits tail ih =>
    intro fit space steps
    have le := ordered tail
    have sub := ih (by omega) space (fun j hj => steps j (by omega))
    have token := steps n (by omega)
    have eqPos : p+(n+1)=p+1+n := by omega
    refine ⟨?_,?_⟩
    · intro flag
      have start := move (w:=w) (cap:=cap) (send flag) (outward flag) (p+(n+1)) a (p+n) (a+1) m .left .right
        (by rw [eqPos,token]; cases flag with
            | none => rfl
            | some bit => cases bit <;> rfl)
        (by change p+(n+1)-1=p+n; omega) rfl (by omega) (by omega)
      have walk := sweepR (w:=w) (cap:=cap) (outward flag) (p+n) (a+1) b m (by omega) (by omega) (by omega) (by
        intro x lo hi
        obtain ⟨bit,h⟩ := WordAdder.OperandStage.has_bit (digits x (by omega) hi)
        rw [h]; cases flag with
        | none => rfl
        | some z => cases z <;> rfl)
      have stop := move (w:=w) (cap:=cap) (outward flag) (send flag) (p+n) b (p+n) b m .stay .stay
        (by rw [rb]; cases flag with
            | none => rfl
            | some z => cases z <;> rfl) rfl rfl (by omega) (by omega)
      exact chain start (chain walk (chain stop (sub.1 flag)))
    · intro bit
      have start := move (w:=w) (cap:=cap) (back bit) (inward bit) (p+1+n) b (p+1+(n+1)) (b-1) m .right .left
        (by rw [token]; cases bit <;> rfl) (by change p+1+n+1=p+1+(n+1); omega) rfl (by omega) (by omega)
      have walk := sweepL (w:=w) (cap:=cap) (inward bit) (p+1+(n+1)) a (b-1) m (by omega) (by omega) (by omega) (by
        intro x lo hi
        obtain ⟨v,h⟩ := WordAdder.OperandStage.has_bit (digits x lo (by omega))
        rw [h]; cases bit <;> rfl)
      have stop := move (w:=w) (cap:=cap) (inward bit) (back bit) (p+1+(n+1)) a (p+1+(n+1)) a m .stay .stay
        (by rw [lb]; cases bit <;> rfl) rfl rfl (by omega) (by omega)
      exact chain (sub.2 bit) (chain start (chain walk stop))

/-- Copy one digit using its temporarily blank source cell as the return address. -/
theorem fetch_one {w : TapeMachine.Word} {cap p x s c n used : Nat} (m : Memory) (bit : Bool)
    (source : m x=some bit) (before : x < s) (sep : m s=none)
    (suffix : ∀ j, x < j → j < s → m j ≠ none)
    (r : Corridor m s c n) (gate : m c=none)
    (prefixDigits : ∀ j, c < j → j ≤ c+used → m j ≠ none) (free : m (c+used+1)=none)
    (reads : Reads w p (.var :: Encoding.encodeIndex n)) (space : c+used+2 ≤ cap) :
    Trip w cap (.inl 1) (p+1+n) x m (.inl 1) (p+1+n) (x+1)
      (SearchCounter.put m (c+used+1) (some bit)) := by
  let e := p+1+n
  let dst := c+used+1
  let hole := SearchCounter.put m x none
  let out := SearchCounter.put m dst (some bit)
  let both := SearchCounter.put hole dst (some bit)
  have le := ordered r
  have fit := index_fits w n (p+1) reads.2.2
  have signs := index_symbols w n (p+1) reads.2.2
  have left : TapeMachine.shift e .left=p+n := by change p+1+n-1=p+n; omega
  have same (j : Nat) (ne : j ≠ x) : hole j=m j := ite_eq_right ne
  have saved (j : Nat) (nx : j ≠ x) (ny : j ≠ dst) : both j=m j :=
    (ite_eq_right ny : both j=hole j).trans (same j nx)
  have rightRoute := route (w:=w) (cap:=cap) (p:=p)
    (corridor_agree (u:=hole) r (fun j lo hi => same j (by omega))) fit (by omega) signs.2
  have leftRoute := route (w:=w) (cap:=cap) (p:=p)
    (corridor_agree (u:=both) r (fun j lo hi => saved j (by omega) (by dsimp [dst]; omega)))
    fit (by omega) signs.2
  have pick := writeStep (w:=w) (cap:=cap) 1 (suffixScan bit) e x e (x+1) m hole none .stay .right
    (by rw [source]; cases bit <;> rfl) rfl rfl rfl fit (by omega)
  have scan := sweepR (w:=w) (cap:=cap) (suffixScan bit) e (x+1) s hole fit (by omega) (by omega) (by
    intro j lo hi
    obtain ⟨v,h⟩ := WordAdder.OperandStage.has_bit (suffix j (by omega) hi)
    rw [same j (by omega),h]; cases bit <;> rfl)
  have enter := move (w:=w) (cap:=cap) (suffixScan bit) (send (some bit)) e s (p+n) s hole .left .stay
    (by rw [same s (by omega),sep]; cases bit <;> rfl) left rfl (by omega) (by omega)
  have beginCopy := move (w:=w) (cap:=cap) (send (some bit)) (appendBit bit) p c p (c+1)
    hole .stay .right (by rw [reads.1]; cases bit <;> rfl) rfl rfl (by omega) (by omega)
  have appendScan := sweepR (w:=w) (cap:=cap) (appendBit bit) p (c+1) dst hole
    (by omega) (by dsimp [dst]; omega) (by dsimp [dst]; omega) (by
      intro j lo hi
      obtain ⟨v,h⟩ := WordAdder.OperandStage.has_bit (prefixDigits j (by omega) (by dsimp [dst] at hi; omega))
      rw [same j (by omega),h]; cases bit <;> rfl)
  have deposit := writeStep (w:=w) (cap:=cap) (appendBit bit) (trackBack bit) p dst p (c+used)
    hole both (some bit) .stay .left
    (by rw [same dst (by dsimp [dst]; omega),free]; cases bit <;> rfl)
    rfl (by change c+used+1-1=c+used; omega) rfl (by omega) (by omega)
  have retreat := sweepL (w:=w) (cap:=cap) (trackBack bit) p c (c+used) both (by omega) (by omega) (by omega) (by
    intro j lo hi
    obtain ⟨v,h⟩ := WordAdder.OperandStage.has_bit (prefixDigits j lo hi)
    rw [saved j (by omega) (by dsimp [dst]; omega),h]; cases bit <;> rfl)
  have enterBack := move (w:=w) (cap:=cap) (trackBack bit) (back bit) p c (p+1) c both .right .stay
    (by rw [saved c (by omega) (by dsimp [dst]; omega),gate]; cases bit <;> rfl)
    rfl rfl (by omega) (by omega)
  have search := move (w:=w) (cap:=cap) (back bit) (findHole bit) e s e (s-1) both .stay .left
    (by change copyCode (back bit) (TapeMachine.scanInput w (p+1+n)) _=_
        rw [signs.1]; cases bit <;> rfl)
    rfl rfl fit (by omega)
  have seek := sweepL (w:=w) (cap:=cap) (findHole bit) e x (s-1) both fit (by omega) (by omega) (by
    intro j lo hi
    obtain ⟨v,h⟩ := WordAdder.OperandStage.has_bit (suffix j lo (by omega))
    rw [saved j (by omega) (by dsimp [dst]; omega),h]; cases bit <;> rfl)
  have distinct : x ≠ dst := by dsimp [dst]; omega
  have empty : both x=none := by simp [both,hole,SearchCounter.put,distinct]
  have restore : SearchCounter.put both x (some bit)=out := by
    change SearchCounter.put (SearchCounter.put (SearchCounter.put m x none) dst (some bit)) x (some bit)=_
    rw [commute_put m x dst none (some bit) distinct]
    have val : out x=some bit := (ite_eq_right distinct : out x=m x).trans source
    change SearchCounter.put (SearchCounter.put out x none) x (some bit)=out
    rw [← val]; exact restore_put out x
  have finish := writeStep (w:=w) (cap:=cap) (findHole bit) 1 e x e (x+1) both out (some bit) .stay .right
    (by rw [empty]; cases bit <;> rfl) rfl rfl restore fit (by omega)
  have outwardTrip := chain pick (chain scan (chain enter (rightRoute.1 (some bit))))
  have atDest := chain beginCopy (chain appendScan (chain deposit (chain retreat enterBack)))
  exact chain outwardTrip (chain atDest (chain (leftRoute.2 bit) (chain search (chain seek finish))))

/-- Write consecutive low-first bits at the destination. -/
def fillWord : Memory → Nat → List Bool → Memory
  | m, _, [] => m
  | m, x, b::bs => fillWord (SearchCounter.put m x (some b)) (x+1) bs

theorem fill_outside (bs : List Bool) (m : Memory) (x i : Nat)
    (h : i < x ∨ x+bs.length ≤ i) : fillWord m x bs i=m i := by
  induction bs generalizing x m with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at h
    exact (ih (SearchCounter.put m x (some b)) (x+1) (by omega)).trans (ite_eq_right (by omega))

theorem fill_field (bs : List Bool) (m : Memory) (x : Nat) (edge : m (x+bs.length)=none) :
    SearchCounter.Field (fillWord m x bs) x bs := by
  induction bs generalizing x m with
  | nil => exact edge
  | cons b bs ih =>
    let u := SearchCounter.put m x (some b)
    change fillWord u (x+1) bs x=some b ∧ SearchCounter.Field (fillWord u (x+1) bs) (x+1) bs
    refine ⟨(fill_outside bs u (x+1) x (Or.inl (by omega))).trans (ite_eq_left rfl),ih u (x+1) ?_⟩
    have ne : x+1+bs.length ≠ x := by omega
    exact (ite_eq_right ne : u (x+1+bs.length)=m (x+1+bs.length)).trans
      (by simpa only [List.length_cons,show x+(bs.length+1)=x+1+bs.length by omega] using edge)

theorem fetch_rest {w : TapeMachine.Word} {cap p s c n : Nat}
    (reads : Reads w p (.var :: Encoding.encodeIndex n)) (bs : List Bool) :
    ∀ (m : Memory) (x used : Nat), x+bs.length=s → SearchCounter.Field m x bs →
    Corridor m s c n → m c=none → (∀ j, c < j → j ≤ c+used → m j ≠ none) →
    (∀ j, c+used < j → j ≤ c+used+bs.length → m j=none) → c+used+bs.length+1 ≤ cap →
    Trip w cap (.inl 1) (p+1+n) x m (.inl 1) (p+1+n) s (fillWord m (c+used+1) bs) := by
  induction bs with
  | nil =>
    intro m x used eqn _ _ _ _ _ _
    change x=s at eqn
    subst x
    exact idle _ _ _ _ _ _
  | cons bit bs ih =>
    intro m x used edge field r gate usedBits fresh room
    have le := ordered r
    simp only [List.length_cons] at edge fresh room
    let dst := c+used+1
    let u := SearchCounter.put m dst (some bit)
    have early (i : Nat) (hi : i ≤ c) : u i=m i := ite_eq_right (by dsimp [dst]; omega)
    have sep := field_end m x (bit::bs) field
    simp only [List.length_cons,edge] at sep
    have work := fetch_one (w:=w) (cap:=cap) (p:=p) (used:=used) m bit field.1 (by omega : x < s) sep
      (by intro j lo hi
          have inside := SearchCounter.field_inside m bs (x+1) (j-(x+1)) field.2 (by omega)
          simpa only [show x+1+(j-(x+1))=j by omega] using inside)
      r gate usedBits (fresh _ (by omega) (by omega)) reads (by omega)
    have tailF := field_prefix m u bs (x+1) (fun j hj => early j (by omega)) field.2
    have tail := ih u (x+1) (used+1) (by omega) tailF (corridor_agree r (fun j lo hi => early j hi))
      ((early c le_rfl).trans gate)
      (by intro j lo hi
          by_cases e : j=dst
          · subst j; simp [u,SearchCounter.put]
          · rw [show u j=m j from ite_eq_right e]; exact usedBits j lo (by dsimp [dst] at e; omega))
      (by intro j lo hi
          rw [show u j=m j from ite_eq_right (by dsimp [dst]; omega)]
          exact fresh j (by omega) (by omega))
      (by omega)
    have joined := chain work tail
    change Trip w cap (.inl 1) (p+1+n) x m (.inl 1) (p+1+n) s (fillWord u (dst+1) bs)
    simpa only [show c+(used+1)+1=dst+1 by dsimp [dst]; omega] using joined

theorem copy_field {w : TapeMachine.Word} {n p a c : Nat} (m : Memory) (bs : List Bool)
    (field : SearchCounter.Field m (a+1) bs) (r : Corridor m (a+1+bs.length) c n)
    (gate : m c=none) (fresh : ∀ j, c < j → j ≤ c+bs.length+1 → m j=none)
    (reads : Reads w p (.var :: Encoding.encodeIndex n)) (tm pk cap : Nat)
    (room : a+1 ≤ pk) (old : pk ≤ cap) (space : c+bs.length+1 ≤ cap) :
    ∃ t high, c+1 ≤ high ∧ high ≤ cap ∧
      travelRun copier w t (beginAt copier (p+1+n) a tm pk m) =
        atCell (.inr true) p c (tm+t) high (fillWord m (c+1) bs) := by
  let s := a+1+bs.length
  let u := fillWord m (c+1) bs
  have le := ordered r
  have fit := index_fits w n (p+1) reads.2.2
  have signs := index_symbols w n (p+1) reads.2.2
  have first := move (w:=w) (cap:=cap) 0 1 (p+1+n) a (p+1+n) (a+1) m .stay .right rfl rfl rfl fit (by omega)
  have body := fetch_rest (cap:=cap) reads bs m (a+1) 0 rfl field r gate
    (by intro j lo hi; omega) (fun j lo hi => fresh j (by omega) (by omega)) (by omega)
  have keep (j : Nat) (hj : j ≤ c) : u j=m j := fill_outside bs m (c+1) j (Or.inl (by omega))
  have sep : u s=none := (keep s le).trans (field_end m _ bs field)
  have finalRoute := (route (w:=w) (cap:=cap) (p:=p)
    (corridor_agree (u:=u) r (fun j lo hi => keep j hi)) fit (by omega) signs.2).1 none
  have leave := move (w:=w) (cap:=cap) 1 (send none) (p+1+n) s (p+n) s u .left .stay
    (by rw [sep]; rfl) (by change p+1+n-1=p+n; omega) rfl (by omega) (by omega)
  have halt : Trip w cap (.inl (send none)) p c u (.inr true) p c u := by
    intro time peak ok lim
    refine ⟨1,peak,ok,lim,?_⟩
    rw [travel_one]
    change TapeMachine.perform w (atCell (.inl (send none)) p c time peak u)
      (copyCode (send none) (TapeMachine.scanInput w p) (u c))=_
    rw [reads.1]; rfl
  exact (chain first (chain body (chain leave (chain finalRoute halt)))) tm pk room old

def fetcher := sequence locator copier

theorem youngest_end {m : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs) :
    m (g+1+(bitsAt vs 0).length)=none := by
  cases layout with
  | first g bs blank field => exact field_end _ _ _ field
  | push parent child field => exact field_end _ _ _ field

/-- The target guard is located from the input. All active assignments survive the copy.
The output field can be consumed at its left delimiter on the original variable token. -/
theorem fetch_variable {m : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs)
    (w : TapeMachine.Word) (i p tm pk : Nat) (valid : i < vs.length)
    (reads : Reads w p (.var :: Encoding.encodeIndex i)) (room : g+1 ≤ pk) :
    let c := g+1+(bitsAt vs 0).length
    let bs := bitsAt vs i
    (∀ j, c < j → j ≤ c+bs.length+1 → m j=none) →
    ∃ t high, c+1 ≤ high ∧ high ≤ max pk (c+bs.length+1) ∧
      travelRun fetcher w t (beginAt fetcher p g tm pk m) =
        atCell (.inr true) p c (tm+t) high (fillWord m (c+1) bs) ∧
      SearchCounter.Field (fillWord m (c+1) bs) (c+1) bs ∧
      ∀ j, j ≤ c ∨ c+bs.length < j → fillWord m (c+1) bs j=m j := by
  let c := g+1+(bitsAt vs 0).length
  let bs := bitsAt vs i
  let cap := max pk (c+bs.length+1)
  dsimp only
  intro fresh
  change ∀ (j : Nat), c < j → j ≤ c+bs.length+1 → m j=none at fresh
  obtain ⟨a,lo,dist,blank,field,service⟩ := indexed_service layout copier w i p tm pk valid reads room
  obtain ⟨a',dist',cross⟩ := binding_corridor layout i valid
  have same : a'=a := by omega
  subst a'
  have gate : m c=none := youngest_end layout
  obtain ⟨t,high,home,bound,run⟩ := copy_field m bs field cross gate fresh reads (tm+(hops vs i+2))
    pk cap (by omega) (le_max_left _ _) (le_max_right _ _)
  have linked := service t
  rw [run] at linked
  refine ⟨hops vs i+2+t,high,home,bound,?_,fill_field bs m (c+1) ?_,?_⟩
  · change travelRun fetcher w _ (beginAt fetcher p g tm pk m) =
      atCell (.inr true) p c (tm+(hops vs i+2)+t) high (fillWord m (c+1) bs) at linked
    rw [Nat.add_assoc tm (hops vs i+2) t] at linked
    exact linked
  · exact fresh (c+1+bs.length) (by omega) (by omega)
  · intro j hj
    change j ≤ c ∨ c+bs.length < j at hj
    exact fill_outside bs m (c+1) j (by omega)

theorem fetch_into {m : Memory} {g : Nat} {vs : List (List Bool)} (layout : Bindings m g vs)
    (consumer : TapeMachine.Program) (w : TapeMachine.Word) (i p tm pk : Nat)
    (valid : i < vs.length) (reads : Reads w p (.var :: Encoding.encodeIndex i)) (room : g+1 ≤ pk) :
    let c := g+1+(bitsAt vs 0).length
    let bs := bitsAt vs i
    (∀ j, c < j → j ≤ c+bs.length+1 → m j=none) →
    ∃ t high, c+1 ≤ high ∧ high ≤ max pk (c+bs.length+1) ∧ ∀ extra,
      travelRun (sequence fetcher consumer) w (t+extra) (beginAt (sequence fetcher consumer) p g tm pk m) =
        liftConfig (simState fetcher.states) (travelRun consumer w extra
          (beginAt consumer p c (tm+t) high (fillWord m (c+1) bs))) := by
  dsimp only
  intro fresh
  obtain ⟨t,high,home,hi,run,_,_⟩ := fetch_variable layout w i p tm pk valid reads room fresh
  exact ⟨t,high,home,hi,fun extra => timed_handoff fetcher consumer w p g tm pk p _ high t extra m _
    true (by have h := reads.2.1; omega) room run⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch
