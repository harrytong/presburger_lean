module

public import PresburgerSearchReturn

/-! Read the zero test of an encoded de Bruijn variable from the active
binder stack. The source carries the unary index on the outward and return
journeys. All work-tape transitions write back the cell they read. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable

abbrev Control := Fin 11

def scanning (z : Bool) : Control := if z then 3 else 4
def rewinding (z : Bool) : Control := if z then 5 else 6
def returning (z : Bool) : Control := if z then 7 else 8
def crossing (z : Bool) : Control := if z then 9 else 10

def scanDigit (z : Bool) (v : Option Bool) : TapeMachine.Action 11 :=
  match v with
  | some b => .move (scanning (z && !b)) v .stay .right
  | none => .move (rewinding z) v .stay .left

def rewindDigit (z : Bool) (v : Option Bool) : TapeMachine.Action 11 :=
  if v.isSome then .move (rewinding z) v .stay .left
  else .move (returning z) v .left .stay

def backIndex (z : Bool) (sym : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 11 :=
  match sym with
  | .token .indexStep => .move (crossing z) v .left .right
  | .token .var => .halt z
  | _ => .halt false

def crossDigit (z : Bool) (v : Option Bool) : TapeMachine.Action 11 :=
  if v.isSome then .move (crossing z) v .stay .right
  else .move (returning z) v .stay .stay

def code (q : Control) (sym : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 11 :=
  match q.val with
  | 0 => match sym with
    | .token .var => .move 1 v .right .stay
    | _ => .halt false
  | 1 => match sym with
    | .token .indexStep => .move 2 v .right .left
    | .token .indexEnd => .move (scanning true) v .stay .right
    | _ => .halt false
  | 2 => if v.isSome then .move 2 v .stay .left else .move 1 v .stay .stay
  | 3 => scanDigit true v
  | 4 => scanDigit false v
  | 5 => rewindDigit true v
  | 6 => rewindDigit false v
  | 7 => backIndex true sym v
  | 8 => backIndex false sym v
  | 9 => crossDigit true v
  | _ => crossDigit false v

def reader : TapeMachine.Program where
  states := 11
  start := 0
  transition := code

def Path (w : TapeMachine.Word) (m : Memory) (cap ticks : Nat)
    (q : Sum Control Bool) (i x : Nat) (r : Sum Control Bool) (j y : Nat) : Prop :=
  ∀ tm pk, pk ≤ cap → ∃ high, pk ≤ high ∧ high ≤ cap ∧
    travelRun reader w ticks (atCell q i x tm pk m) = atCell r j y (tm+ticks) high m

theorem append_path {w : TapeMachine.Word} {m : Memory} {cap t u : Nat}
    {q r s : Sum Control Bool} {i x j y k z : Nat}
    (a : Path w m cap t q i x r j y) (b : Path w m cap u r j y s k z) :
    Path w m cap (t+u) q i x s k z := by
  intro tm pk hp
  obtain ⟨h,lo,hi,first⟩ := a tm pk hp
  obtain ⟨v,grow,small,last⟩ := b (tm+t) h hi
  refine ⟨v,lo.trans grow,small,?_⟩
  have path := (travel_add reader w t u (atCell q i x tm pk m)).trans
    ((congrArg (travelRun reader w u) first).trans last)
  exact path.trans (congrArg (fun clock => atCell s k z clock v m) (Nat.add_assoc tm t u))

theorem live_step {w : TapeMachine.Word} {m : Memory} {cap : Nat}
    (q r : Control) (i x j y : Nat) (di dw : TapeMachine.Motion)
    (action : code q (TapeMachine.scanInput w i) (m x) = .move r (m x) di dw)
    (input : TapeMachine.shift i di=j) (work : TapeMachine.shift x dw=y)
    (fit : j ≤ w.length+1) (room : y+1 ≤ cap) :
    Path w m cap 1 (.inl q) i x (.inl r) j y := by
  intro tm pk hp
  refine ⟨max pk (y+1),le_max_left _ _,max_le hp room,?_⟩
  rw [travel_one]
  change TapeMachine.perform w (atCell (.inl q) i x tm pk m) (code q (TapeMachine.scanInput w i) (m x)) = _
  rw [action]
  change atCell (.inl r) (min (TapeMachine.shift i di) (w.length+1)) (TapeMachine.shift x dw)
    (tm+1) (max pk (TapeMachine.shift x dw+1)) (SearchCounter.put m x (m x)) = _
  rw [input,work,min_eq_left fit,SearchCounter.put_read]

theorem identity_path (w : TapeMachine.Word) (m : Memory) (cap : Nat) (q : Control) (pos x : Nat) :
    Path w m cap 0 (.inl q) pos x (.inl q) pos x := by
  intro tm pk hp
  exact ⟨pk,le_rfl,hp,rfl⟩

/-- Traverse the occupied cells from high address to low, starting just
left of the right delimiter. The length argument may be zero. -/
theorem left_digits (w : TapeMachine.Word) (m : Memory) (cap pos g : Nat) (q : Control)
    (bs : List Bool) (field : SearchCounter.Field m (g+1) bs) (fit : pos ≤ w.length+1)
    (op : ∀ b : Bool, code q (TapeMachine.scanInput w pos) (some b) = .move q (some b) .stay .left)
    (n : Nat) (bound : n ≤ bs.length) (room : g+n+1 ≤ cap) :
    Path w m cap n (.inl q) pos (g+n) (.inl q) pos g := by
  induction n with
  | zero => exact identity_path w m cap q pos g
  | succ n ih =>
    have existsBit : ∃ b, m (g+(n+1))=some b := by
      cases e : m (g+(n+1)) with
      | some b => exact ⟨b,rfl⟩
      | none =>
        exact False.elim ((SearchCounter.field_inside m bs (g+1) n field (by omega))
          (by simpa only [show g+(n+1)=g+1+n by omega] using e))
    obtain ⟨b,bit⟩ := existsBit
    have one := live_step (w:=w) (m:=m) (cap:=cap) q q pos (g+(n+1)) pos (g+n) .stay .left
      (by rw [bit]; exact op b) rfl (by change g+(n+1)-1=g+n; omega) fit (by omega)
    simpa only [Nat.one_add] using append_path one (ih (by omega) (by omega))

def digitResult : Bool → List Bool → Bool
  | z, [] => z
  | z, b::bs => digitResult (z && !b) bs

theorem digitResult_spec (z : Bool) (bs : List Bool) :
    digitResult z bs=true ↔ z=true ∧ SearchCounter.number bs=0 := by
  induction bs generalizing z with
  | nil => simp [digitResult,SearchCounter.number]
  | cons b bs ih =>
    cases b <;> cases z <;> simp [digitResult,ih,SearchCounter.number]

theorem read_digits (w : TapeMachine.Word) (m : Memory) (cap pos : Nat) (fit : pos ≤ w.length+1)
    (bs : List Bool) (z : Bool) (x : Nat) (field : SearchCounter.Field m x bs)
    (room : x+bs.length+1 ≤ cap) :
    Path w m cap bs.length (.inl (scanning z)) pos x
      (.inl (scanning (digitResult z bs))) pos (x+bs.length) := by
  induction bs generalizing z x with
  | nil => exact identity_path w m cap (scanning z) pos x
  | cons b bs ih =>
    have lim : x+1+bs.length+1 ≤ cap := by simp only [List.length_cons] at room; omega
    have one := live_step (w:=w) (m:=m) (cap:=cap) (scanning z) (scanning (z && !b))
      pos x pos (x+1) .stay .right (by rw [field.1]; cases z <;> cases b <;> rfl)
      rfl rfl fit (by omega)
    have path := append_path one (ih (z && !b) (x+1) field.2 lim)
    simpa only [digitResult,List.length_cons,show 1+bs.length=bs.length+1 by omega,
      show x+1+bs.length=x+(bs.length+1) by omega] using path

theorem right_digits (w : TapeMachine.Word) (m : Memory) (cap pos : Nat) (fit : pos ≤ w.length+1)
    (bs : List Bool) (z : Bool) (x : Nat) (field : SearchCounter.Field m x bs)
    (room : x+bs.length+1 ≤ cap) :
    Path w m cap bs.length (.inl (crossing z)) pos x (.inl (crossing z)) pos (x+bs.length) := by
  induction bs generalizing x with
  | nil => exact identity_path w m cap (crossing z) pos x
  | cons b bs ih =>
    have lim : x+1+bs.length+1 ≤ cap := by simp only [List.length_cons] at room; omega
    have one := live_step (w:=w) (m:=m) (cap:=cap) (crossing z) (crossing z) pos x pos (x+1)
      .stay .right (by rw [field.1]; cases z <;> rfl) rfl rfl fit (by omega)
    have path := append_path one (ih (x+1) field.2 lim)
    simpa only [List.length_cons,show 1+bs.length=bs.length+1 by omega,
      show x+1+bs.length=x+(bs.length+1) by omega] using path

/-- At the index terminator, read one whole candidate and return to its
left delimiter with the answer in the control and the source one token left. -/
theorem at_target (w : TapeMachine.Word) (m : Memory) (cap pos g : Nat) (bs : List Bool)
    (ending : TapeMachine.scanInput w (pos+1)=.token .indexEnd) (fit : pos+1 ≤ w.length+1)
    (blank : m g=none) (field : SearchCounter.Field m (g+1) bs) (room : g+bs.length+2 ≤ cap) :
    Path w m cap (2*bs.length+3) (.inl 1) (pos+1) g
      (.inl (returning (digitResult true bs))) pos g := by
  let z := digitResult true bs
  have first := live_step (w:=w) (m:=m) (cap:=cap) 1 (scanning true) (pos+1) g (pos+1) (g+1)
    .stay .right (by rw [ending]; rfl) rfl rfl fit (by omega)
  have scan := read_digits w m cap (pos+1) fit bs true (g+1) field (by omega)
  have edge := field_end m (g+1) bs field
  have addr : g+1+bs.length=g+bs.length+1 := by omega
  rw [addr] at scan edge
  have turn := live_step (w:=w) (m:=m) (cap:=cap) (scanning z) (rewinding z)
    (pos+1) (g+bs.length+1) (pos+1) (g+bs.length) .stay .left
    (by rw [edge]; cases z <;> rfl) rfl (by change g+bs.length+1-1=g+bs.length; omega) fit (by omega)
  have back := left_digits w m cap (pos+1) g (rewinding z) bs field fit
    (by intro b; cases z <;> rfl) bs.length le_rfl (by omega)
  have endStep := live_step (w:=w) (m:=m) (cap:=cap) (rewinding z) (returning z)
    (pos+1) g pos g .left .stay (by rw [blank]; cases z <;> rfl)
    (by change pos+1-1=pos; omega) rfl (by omega) (by omega)
  have path := append_path (append_path (append_path (append_path first scan) turn) back) endStep
  simpa only [show 1+bs.length+1+bs.length+1=2*bs.length+3 by omega] using path

theorem skip_parent (w : TapeMachine.Word) (m : Memory) (cap pos g : Nat) (bs : List Bool)
    (step : TapeMachine.scanInput w pos=.token .indexStep) (fit : pos+1 ≤ w.length+1)
    (blank : m g=none) (field : SearchCounter.Field m (g+1) bs) (room : g+bs.length+2 ≤ cap) :
    Path w m cap (bs.length+2) (.inl 1) pos (g+bs.length+1) (.inl 1) (pos+1) g := by
  have a := live_step (w:=w) (m:=m) (cap:=cap) 1 2 pos (g+bs.length+1) (pos+1) (g+bs.length)
    .right .left (by rw [step]; rfl) rfl (by change g+bs.length+1-1=g+bs.length; omega) fit (by omega)
  have b := left_digits w m cap (pos+1) g 2 bs field fit (by intro v; rfl) bs.length le_rfl (by omega)
  have c := live_step (w:=w) (m:=m) (cap:=cap) 2 1 (pos+1) g (pos+1) g .stay .stay
    (by rw [blank]; rfl) rfl rfl fit (by omega)
  simpa only [show 1+bs.length+1=bs.length+2 by omega] using append_path (append_path a b) c

theorem rejoin_child (w : TapeMachine.Word) (m : Memory) (cap pos g : Nat) (bs : List Bool) (z : Bool)
    (step : TapeMachine.scanInput w (pos+1)=.token .indexStep) (fit : pos ≤ w.length+1)
    (field : SearchCounter.Field m (g+1) bs) (room : g+bs.length+2 ≤ cap) :
    Path w m cap (bs.length+2) (.inl (returning z)) (pos+1) g
      (.inl (returning z)) pos (g+bs.length+1) := by
  have a := live_step (w:=w) (m:=m) (cap:=cap) (returning z) (crossing z)
    (pos+1) g pos (g+1) .left .right (by rw [step]; cases z <;> rfl)
    (by change pos+1-1=pos; omega) rfl fit (by omega)
  have b := right_digits w m cap pos fit bs z (g+1) field (by omega)
  have edge := field_end m (g+1) bs field
  have addr : g+1+bs.length=g+bs.length+1 := by omega
  rw [addr] at b edge
  have c := live_step (w:=w) (m:=m) (cap:=cap) (crossing z) (returning z)
    pos (g+bs.length+1) pos (g+bs.length+1) .stay .stay (by rw [edge]; cases z <;> rfl)
    rfl rfl fit (by omega)
  simpa only [show 1+bs.length+1=bs.length+2 by omega] using append_path (append_path a b) c

/-- The youngest binder is the head of the list. A new field shares its
left delimiter with the right delimiter of the preceding field. -/
inductive Bindings (m : Memory) : Nat → List (List Bool) → Prop where
  | first (g : Nat) (bs : List Bool) (blank : m g=none) (field : SearchCounter.Field m (g+1) bs) :
      Bindings m g [bs]
  | push {g : Nat} {bs : List Bool} {older : List (List Bool)}
      (parent : Bindings m g (bs::older)) (child : List Bool)
      (field : SearchCounter.Field m (g+bs.length+1+1) child) :
      Bindings m (g+bs.length+1) (child::bs::older)

theorem top_field {m : Memory} {g : Nat} {values : List (List Bool)} (layout : Bindings m g values) :
    ∀ bs older, values=bs::older → m g=none ∧ SearchCounter.Field m (g+1) bs := by
  induction layout with
  | first g bs blank field =>
    intro xs older e
    cases e
    exact ⟨blank,field⟩
  | @push g bs older parent child field ih =>
    intro xs rest e
    cases e
    have edge := field_end m (g+1) bs (ih bs older rfl).2
    exact ⟨by simpa only [show g+1+bs.length=g+bs.length+1 by omega] using edge,field⟩

/-- Each outward hop crosses the parent's digits and two delimiter transitions. -/
def hops : List (List Bool) → Nat → Nat
  | _, 0 => 0
  | _::b::rest, n+1 => b.length+2+hops (b::rest) n
  | _, _+1 => 0

def bitsAt : List (List Bool) → Nat → List Bool
  | [], _ => []
  | b::_, 0 => b
  | _::rest, n+1 => bitsAt rest n

def indexTime (values : List (List Bool)) (i : Nat) :=
  2*hops values i+2*(bitsAt values i).length+3

theorem index_path {m : Memory} {g : Nat} {values : List (List Bool)}
    (layout : Bindings m g values) (w : TapeMachine.Word) (cap : Nat) :
    ∀ (i pos : Nat), i < values.length → Reads w (pos+1) (Encoding.encodeIndex i) →
    g+(bitsAt values 0).length+2 ≤ cap →
    Path w m cap (indexTime values i) (.inl 1) (pos+1) g
      (.inl (returning (digitResult true (bitsAt values i)))) pos g := by
  induction layout with
  | first g bs blank field =>
    intro i pos valid reads room
    cases i with
    | zero =>
      simpa only [indexTime,hops,bitsAt,Nat.mul_zero,Nat.zero_add] using
        at_target w m cap pos g bs reads.1 (by have h:=reads.2.1; omega) blank field room
    | succ i => simp only [List.length_cons,List.length_nil] at valid; omega
  | @push g bs older parent child field ih =>
    intro i pos valid reads room
    have top := top_field parent bs older rfl
    have edge := field_end m (g+1) bs top.2
    have addr : g+1+bs.length=g+bs.length+1 := by omega
    rw [addr] at edge
    change g+bs.length+1+child.length+2 ≤ cap at room
    cases i with
    | zero =>
      simpa only [indexTime,hops,bitsAt,Nat.mul_zero,Nat.zero_add] using
        at_target w m cap pos (g+bs.length+1) child reads.1 (by have h:=reads.2.1; omega) edge field room
    | succ i =>
      obtain ⟨sym,fit,rest⟩ := reads
      have first := skip_parent w m cap (pos+1) g bs sym fit top.1 top.2 (by omega)
      have middle := ih i (pos+1) (by simp only [List.length_cons] at valid ⊢; omega) rest (by
        change g+bs.length+2 ≤ cap; omega)
      have last := rejoin_child w m cap pos g bs (digitResult true (bitsAt (bs::older) i))
        sym (by omega) top.2 (by omega)
      have path := append_path (append_path first middle) last
      have timeEq : bs.length+2+indexTime (bs::older) i+(bs.length+2) =
          indexTime (child::bs::older) (i+1) := by
        simp only [indexTime,hops,bitsAt]; omega
      rw [timeEq] at path
      exact path

theorem variable_run {m : Memory} {g : Nat} {values : List (List Bool)}
    (layout : Bindings m g values) (w : TapeMachine.Word) (i pos tm pk cap : Nat)
    (valid : i < values.length) (reads : Reads w pos (.var :: Encoding.encodeIndex i))
    (space : g+(bitsAt values 0).length+2 ≤ cap) (old : pk ≤ cap) :
    ∃ high, pk ≤ high ∧ high ≤ cap ∧
      travelRun reader w (indexTime values i+2) (beginAt reader pos g tm pk m) =
        atCell (.inr (decide (SearchCounter.number (bitsAt values i)=0)))
          pos g (tm+(indexTime values i+2)) high m := by
  obtain ⟨sym,fit,rest⟩ := reads
  have a := live_step (w:=w) (m:=m) (cap:=cap) 0 1 pos g (pos+1) g
    .right .stay (by rw [sym]; rfl) rfl rfl fit (by omega)
  have b := index_path layout w cap i pos valid rest space
  let z := digitResult true (bitsAt values i)
  have stop : Path w m cap 1 (.inl (returning z)) pos g (.inr z) pos g := by
    intro time peak bound
    refine ⟨peak,le_rfl,bound,?_⟩
    rw [travel_one]
    change TapeMachine.perform w (atCell (.inl (returning z)) pos g time peak m)
      (code (returning z) (TapeMachine.scanInput w pos) (m g)) = _
    rw [sym]; cases z <;> rfl
  have result := (append_path (append_path a b) stop) tm pk old
  have eqn : z = decide (SearchCounter.number (bitsAt values i)=0) := by
    have h := digitResult_spec true (bitsAt values i)
    by_cases hn : SearchCounter.number (bitsAt values i)=0
    · have hz : z=true := h.mpr ⟨rfl,hn⟩
      simp [hz,hn]
    · cases hz : z with
      | false => simp [hn]
      | true => exact False.elim (hn (h.mp hz).2)
  obtain ⟨high,lo,hi,path⟩ := result
  refine ⟨high,lo,hi,?_⟩
  let ticks := indexTime values i
  change travelRun reader w (1+ticks+1) (beginAt reader pos g tm pk m) =
    atCell (.inr z) pos g (tm+(1+ticks+1)) high m at path
  have duration : 1+ticks+1=ticks+2 := by omega
  rw [duration] at path
  exact path.trans (congrArg (fun b => atCell (n:=reader.states) (.inr b) pos g
    (tm+(ticks+2)) high m) eqn)

/-- A physical leaf satisfying the previously verified binder interface. -/
theorem current_body (w : TapeMachine.Word) (base : Memory) (g k pos cap : Nat)
    (reads : Reads w pos (.var :: Encoding.encodeIndex 0)) (space : g+k+2 ≤ cap) :
    BodySpec reader w (fun x => decide (x=0)) base g k pos cap := by
  intro bs m tm pk len _outside blank field _room old
  have h := variable_run (Bindings.first g bs blank field) w 0 pos tm pk cap
    (by simp) reads (by simpa only [bitsAt,len] using space) old
  obtain ⟨high,lo,hi,run⟩ := h
  exact ⟨_,high,lo,hi,run⟩

theorem bitsAt_get (values : List (List Bool)) :
    ∀ i : Fin values.length, bitsAt values i.val=values.get i := by
  induction values with
  | nil => intro i; exact Fin.elim0 i
  | cons bs rest ih =>
    intro ⟨n,valid⟩
    cases n with
    | zero => rfl
    | succ n => exact ih ⟨n,by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using valid⟩

/-- Use the original encoder and de Bruijn environment. Entry is at the
variable token of the term. The Boolean result tests its denotation for zero. -/
theorem encoded_variable {m : Memory} {g : Nat} {values : List (List Bool)}
    (layout : Bindings m g values) (w : TapeMachine.Word) (i : Fin values.length)
    (pos tm pk cap : Nat) (reads : Reads w pos (Encoding.encodeTerm (.var i)))
    (space : g+(bitsAt values 0).length+2 ≤ cap) (old : pk ≤ cap) :
    let env : Env values.length := fun j => SearchCounter.number (values.get j)
    ∃ high, pk ≤ high ∧ high ≤ cap ∧
      travelRun reader w (indexTime values i.val+2) (beginAt reader pos g tm pk m) =
        atCell (.inr (decide ((Term.var i).eval env=0))) pos g (tm+(indexTime values i.val+2)) high m := by
  obtain ⟨high,lo,hi,path⟩ := variable_run layout w i.val pos tm pk cap i.isLt reads space old
  refine ⟨high,lo,hi,?_⟩
  exact path.trans (congrArg (fun bs : List Bool => atCell (n:=reader.states)
    (.inr (decide (SearchCounter.number bs=0))) pos g (tm+(indexTime values i.val+2)) high m)
    (bitsAt_get values i))

theorem preserve_bindings {m : Memory} {g : Nat} {values : List (List Bool)} (layout : Bindings m g values) :
    ∀ u : Memory, (∀ i ≤ g+(bitsAt values 0).length+1, u i=m i) → Bindings u g values := by
  induction layout with
  | first g bs blank field =>
    intro u same
    change ∀ i ≤ g+bs.length+1, u i=m i at same
    exact Bindings.first g bs ((same g (by omega)).trans blank)
      (field_prefix m u bs (g+1) (fun i hi => same i (by omega)) field)
  | @push g bs older parent child field ih =>
    intro u same
    change ∀ i ≤ g+bs.length+1+child.length+1, u i=m i at same
    have prior := ih u (by intro i hi; change i ≤ g+bs.length+1 at hi; exact same i (by omega))
    exact Bindings.push prior child
      (field_prefix m u child (g+bs.length+1+1) (fun i hi => same i (by omega)) field)

/-- A child counter may contain any value. Lookup of an outer variable
still returns that outer assignment and satisfies the child's body contract. -/
theorem outer_body {base : Memory} {g : Nat} {bs : List Bool} {older : List (List Bool)}
    (layout : Bindings base g (bs::older)) (w : TapeMachine.Word) (i k pos cap : Nat)
    (valid : i < (bs::older).length) (reads : Reads w pos (.var :: Encoding.encodeIndex (i+1)))
    (space : g+bs.length+1+k+2 ≤ cap) :
    BodySpec reader w (fun _ => decide (SearchCounter.number (bitsAt (bs::older) i)=0))
      base (g+bs.length+1) k pos cap := by
  intro child m tm pk len outside _blank field _room old
  have prior := preserve_bindings layout m (by
    intro j hj
    change j ≤ g+bs.length+1 at hj
    exact outside j (Or.inl (by omega)))
  have env := Bindings.push prior child field
  obtain ⟨high,lo,hi,run⟩ := variable_run env w (i+1) pos tm pk cap
    (by simp only [List.length_cons] at valid ⊢; omega) reads
    (by simpa only [bitsAt,len] using space) old
  exact ⟨_,high,lo,hi,run⟩

/-- Discharge the body-service premise of the two-binder search on a
variable zero test. Either quantifier can be universal or existential. -/
theorem quantified_pair (w : TapeMachine.Word) (base : Memory) (outer inner parentRef : Bool)
    (d g k pos tm pk cap : Nat) (stack : Stack base (d+1) g k)
    (fit : pos ≤ w.length+1)
    (reads : Reads w pos (.var :: Encoding.encodeIndex (if parentRef then 1 else 0)))
    (space : g+k+1+2*k+2 ≤ cap) (room : g+1 ≤ pk) (old : pk ≤ cap) :
    let test := fun (x y : Nat) => decide ((if parentRef then x else y)=0)
    ∃ t high u ans, high ≤ cap ∧ Outside u base g k ∧
      travelRun (binder (childService reader inner) outer) w t
        (beginAt (binder (childService reader inner) outer) pos g tm pk base) =
          atCell (.inr ans) pos g (tm+t) high u ∧
      ans=quantify outer k (fun x => quantify inner (2*k) (test x)) := by
  dsimp only
  apply stack_pair reader outer inner w _ base d g k pos tm pk cap stack fit space room old
  intro bs m len _outside blank field
  cases parentRef with
  | false =>
    exact current_body w m (g+k+1) (2*k) pos cap reads space
  | true =>
    have path := outer_body (Bindings.first g bs blank field) w 0 (2*k) pos cap
      (by simp) reads (by simpa only [len] using space)
    change BodySpec reader w (fun _ : Nat => decide (SearchCounter.number bs=0))
      m (g+bs.length+1) (2*k) pos cap at path
    rw [len] at path
    exact path

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable
