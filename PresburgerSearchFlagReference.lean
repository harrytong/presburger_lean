module

public import PresburgerSearchRenamedAtom

/-! Append a reference to a slot introduced by the current source constructor. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference


abbrev Reg := Fin 44

def weight (sym : TapeMachine.InputSymbol) : Nat :=
  match sym with
  | .token t => (emitToken t).length
  | _ => 0

def suffixCount (ts : Word) := (PrefixWriter.scan ts).length

theorem count_cons (t : Tok) (ts : Word) :
    suffixCount (t::ts) = weight (.token t)+suffixCount ts := List.length_append

theorem weight_cases (t : Tok) :
    weight (.token t)=0 ∨ weight (.token t)=1 ∨ weight (.token t)=2 := by cases t <;> decide

def lead (test : Bool) : Word := if test then [.eq,.var] else [.var]
def trail (test extra : Bool) : Word :=
  (if extra then [.indexStep] else []) ++ [.indexEnd] ++ (if test then [.zero] else [])
def emitted (test extra : Bool) (n : Nat) : Word :=
  lead test ++ List.replicate n .indexStep ++ trail test extra

def addressWord (test : Bool) (n : Nat) : Word :=
  (if test then [.eq] else []) ++ (.var :: Encoding.encodeIndex n) ++ (if test then [.zero] else [])

theorem index_repeat (n : Nat) : Encoding.encodeIndex n = List.replicate n .indexStep ++ [.indexEnd] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons Encoding.Token.indexStep) ih

theorem repeat_snoc (n : Nat) : List.replicate n Encoding.Token.indexStep ++ [.indexStep] =
    List.replicate (n+1) .indexStep := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons Encoding.Token.indexStep) ih

theorem emitted_address (test extra : Bool) (n : Nat) :
    emitted test extra n = addressWord test (n+(if extra then 1 else 0)) := by
  cases test <;> cases extra <;>
    simp [emitted,addressWord,lead,trail,index_repeat,← repeat_snoc,List.append_assoc]

def bit (t : Tok) (j : Nat) := some ((ComputabilityFoundation.tokenToFin t).val.testBit j)
def footer (extra : Bool) : Reg := if extra then 32 else 36
def afterEnd (test : Bool) : Reg := if test then 40 else 3
def start (test : Bool) : Reg := if test then 4 else 8

/-- States 0 and 1 sweep the suffix in opposite directions. At the start of
each nibble, a set low bit identifies the variable header. Zero-weight
source tokens can occur on either side of the last counted constructor. -/
def code (test extra : Bool) (q : Reg) (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    TapeMachine.Action 44 :=
  match q.val with
  | 0 =>
    if sym = .rightEnd then .move 20 v .stay .stay
    else if weight sym = 0 then .move 0 v .right .stay
    else .move (if weight sym = 1 then 16 else 12) v .stay .stay
  | 1 =>
    if weight sym = 0 then .move 1 v .left .stay
    else if v = some true then .move 2 v .stay .stay
    else .move (if weight sym = 1 then 28 else 24) v .stay .stay
  | 2 => if v.isSome then .move 2 v .stay .right else .move (footer extra) v .stay .stay
  | 3 => .halt true
  | 4 => .move 5 (bit .eq 0) .stay .right
  | 5 => .move 6 (bit .eq 1) .stay .right
  | 6 => .move 7 (bit .eq 2) .stay .right
  | 7 => .move 8 (bit .eq 3) .stay .right
  | 8 => .move 9 (bit .var 0) .stay .right
  | 9 => .move 10 (bit .var 1) .stay .right
  | 10 => .move 11 (bit .var 2) .stay .right
  | 11 => .move 0 (bit .var 3) .right .right
  | 12 => .move 13 (bit .indexStep 0) .stay .right
  | 13 => .move 14 (bit .indexStep 1) .stay .right
  | 14 => .move 15 (bit .indexStep 2) .stay .right
  | 15 => .move 16 (bit .indexStep 3) .stay .right
  | 16 => .move 17 (bit .indexStep 0) .stay .right
  | 17 => .move 18 (bit .indexStep 1) .stay .right
  | 18 => .move 19 (bit .indexStep 2) .stay .right
  | 19 => .move 0 (bit .indexStep 3) .right .right
  | 20 => .move 21 v .stay .left
  | 21 => .move 22 v .stay .left
  | 22 => .move 23 v .stay .left
  | 23 => .move 1 v .left .left
  | 24 => .move 25 v .stay .left
  | 25 => .move 26 v .stay .left
  | 26 => .move 27 v .stay .left
  | 27 => .move 28 v .stay .left
  | 28 => .move 29 v .stay .left
  | 29 => .move 30 v .stay .left
  | 30 => .move 31 v .stay .left
  | 31 => .move 1 v .left .left
  | 32 => .move 33 (bit .indexStep 0) .stay .right
  | 33 => .move 34 (bit .indexStep 1) .stay .right
  | 34 => .move 35 (bit .indexStep 2) .stay .right
  | 35 => .move 36 (bit .indexStep 3) .stay .right
  | 36 => .move 37 (bit .indexEnd 0) .stay .right
  | 37 => .move 38 (bit .indexEnd 1) .stay .right
  | 38 => .move 39 (bit .indexEnd 2) .stay .right
  | 39 => .move (afterEnd test) (bit .indexEnd 3) .stay .right
  | 40 => .move 41 (bit .zero 0) .stay .right
  | 41 => .move 42 (bit .zero 1) .stay .right
  | 42 => .move 43 (bit .zero 2) .stay .right
  | _ => .move 3 (bit .zero 3) .stay .right

def writer (test extra : Bool) : TapeMachine.Program where
  states := 44
  start := start test
  transition := code test extra

abbrev Leg (a e : Bool) (w : Word) (cap : Nat) (q : Reg) (p x : Nat) (m : Memory)
    (r : Reg) (dst y : Nat) (u : Memory) :=
  FrameStack.Route (writer a e) w cap (.inl q) p x m (.inl r) dst y u

variable {a e : Bool} {w : Word} {cap : Nat}

theorem go (q r : Reg) (p x dst y : Nat) (m : Memory) (v : Option Bool) (di dw : TapeMachine.Motion)
    (rule : code a e q (TapeMachine.scanInput w p) (m x) = .move r v di dw)
    (ip : TapeMachine.shift p di=dst) (wp : TapeMachine.shift x dw=y)
    (fit : dst ≤ w.length+1) (space : y+1 ≤ cap) :
    Leg a e w cap q p x m r dst y (SearchCounter.put m x v) := by
  intro t h room old
  refine ⟨1,max h (y+1),le_max_right _ _,max_le old space,?_⟩
  let initial : TapeMachine.Config (writer a e).states := atCell (.inl q) p x t h m
  have tick : travelRun (writer a e) w 1 initial = TapeMachine.perform w initial (.move r v di dw) :=
    congrArg (TapeMachine.perform w initial) rule
  have posEq : min (TapeMachine.shift p di) (w.length+1) = dst :=
    (congrArg (fun i : Nat => min i (w.length+1)) ip).trans (min_eq_left fit)
  refine tick.trans ?_
  change atCell (n:=(writer a e).states) (.inl r) (min (TapeMachine.shift p di) (w.length+1))
      (TapeMachine.shift x dw) (t+1) (max h (TapeMachine.shift x dw+1)) (SearchCounter.put m x v) =
    atCell (n:=(writer a e).states) (.inl r) dst y (t+1) (max h (y+1)) (SearchCounter.put m x v)
  rw [posEq, wp]

theorem keep (q r : Reg) (p x dst y : Nat) (m : Memory) (di dw : TapeMachine.Motion)
    (rule : code a e q (TapeMachine.scanInput w p) (m x) = .move r (m x) di dw)
    (ip : TapeMachine.shift p di=dst) (wp : TapeMachine.shift x dw=y)
    (fit : dst ≤ w.length+1) (space : y+1 ≤ cap) : Leg a e w cap q p x m r dst y m := by
  simpa only [SearchCounter.put_read] using go q r p x dst y m (m x) di dw rule ip wp fit space

theorem idle (q : Reg) (p x : Nat) (m : Memory) : Leg a e w cap q p x m q p x m := by
  intro t h lo hi; exact ⟨0,h,lo,hi,rfl⟩

def Paint (a e : Bool) (q u v z r : Reg) (tok : Tok) (d : TapeMachine.Motion) :=
  ∀ sym cell, code a e q sym cell = .move u (bit tok 0) .stay .right ∧
    code a e u sym cell = .move v (bit tok 1) .stay .right ∧
    code a e v sym cell = .move z (bit tok 2) .stay .right ∧
    code a e z sym cell = .move r (bit tok 3) d .right

theorem paint (q u v z r : Reg) (tok : Tok) (d : TapeMachine.Motion)
    (table : Paint a e q u v z r tok d) (p x dst : Nat) (m : Memory)
    (ip : TapeMachine.shift p d=dst) (fit : p ≤ w.length+1) (endFit : dst ≤ w.length+1)
    (space : x+5 ≤ cap) :
    Leg a e w cap q p x m r dst (x+4) (deposit m x (ScanWriter.nibble tok)) := by
  let m₁ := SearchCounter.put m x (bit tok 0)
  let m₂ := SearchCounter.put m₁ (x+1) (bit tok 1)
  let m₃ := SearchCounter.put m₂ (x+2) (bit tok 2)
  have h₀ := go (w:=w) (cap:=cap) q u p x p (x+1) m _ .stay .right (table _ _).1 rfl rfl fit (by omega)
  have h₁ := go (w:=w) (cap:=cap) u v p (x+1) p (x+2) m₁ _ .stay .right (table _ _).2.1 rfl rfl fit (by omega)
  have h₂ := go (w:=w) (cap:=cap) v z p (x+2) p (x+3) m₂ _ .stay .right (table _ _).2.2.1 rfl rfl fit (by omega)
  have h₃ := go (w:=w) (cap:=cap) z r p (x+3) dst (x+4) m₃ _ d .right (table _ _).2.2.2 ip rfl endFit space
  exact FrameStack.follow h₀ (FrameStack.follow h₁ (FrameStack.follow h₂ h₃))

def Back (a e : Bool) (q u v z r : Reg) (d : TapeMachine.Motion) :=
  ∀ sym cell, code a e q sym cell = .move u cell .stay .left ∧
    code a e u sym cell = .move v cell .stay .left ∧
    code a e v sym cell = .move z cell .stay .left ∧
    code a e z sym cell = .move r cell d .left

theorem back (q u v z r : Reg) (d : TapeMachine.Motion) (table : Back a e q u v z r d)
    (p x dst : Nat) (m : Memory) (ip : TapeMachine.shift p d=dst) (fit : p ≤ w.length+1)
    (endFit : dst ≤ w.length+1) (space : x+5 ≤ cap) :
    Leg a e w cap q p (x+4) m r dst x m := by
  have h₀ := keep (w:=w) (cap:=cap) q u p (x+4) p (x+3) m .stay .left (table _ _).1 rfl rfl fit (by omega)
  have h₁ := keep (w:=w) (cap:=cap) u v p (x+3) p (x+2) m .stay .left (table _ _).2.1 rfl rfl fit (by omega)
  have h₂ := keep (w:=w) (cap:=cap) v z p (x+2) p (x+1) m .stay .left (table _ _).2.2.1 rfl rfl fit (by omega)
  have h₃ := keep (w:=w) (cap:=cap) z r p (x+1) dst x m d .left (table _ _).2.2.2 ip rfl endFit (by omega)
  exact FrameStack.follow h₀ (FrameStack.follow h₁ (FrameStack.follow h₂ h₃))

private theorem bank4 (a e : Bool) : Paint a e 4 5 6 7 8 .eq .stay := by
  intro sym cell; exact ⟨rfl,rfl,rfl,rfl⟩
private theorem bank8 (a e : Bool) : Paint a e 8 9 10 11 0 .var .right := by
  intro sym cell; exact ⟨rfl,rfl,rfl,rfl⟩
private theorem bank12 (a e : Bool) : Paint a e 12 13 14 15 16 .indexStep .stay := by
  intro sym cell; exact ⟨rfl,rfl,rfl,rfl⟩
private theorem bank16 (a e : Bool) : Paint a e 16 17 18 19 0 .indexStep .right := by
  intro sym cell; exact ⟨rfl,rfl,rfl,rfl⟩
private theorem bank20 (a e : Bool) : Back a e 20 21 22 23 1 .left := by
  intro sym cell; exact ⟨rfl,rfl,rfl,rfl⟩
private theorem bank24 (a e : Bool) : Back a e 24 25 26 27 28 .stay := by
  intro sym cell; exact ⟨rfl,rfl,rfl,rfl⟩
private theorem bank28 (a e : Bool) : Back a e 28 29 30 31 1 .left := by
  intro sym cell; exact ⟨rfl,rfl,rfl,rfl⟩
private theorem bank32 (a e : Bool) : Paint a e 32 33 34 35 36 .indexStep .stay := by
  intro sym cell; exact ⟨rfl,rfl,rfl,rfl⟩
private theorem bank36 (a e : Bool) : Paint a e 36 37 38 39 (afterEnd a) .indexEnd .stay := by
  intro sym cell; exact ⟨rfl,rfl,rfl,rfl⟩
private theorem bank40 (a e : Bool) : Paint a e 40 41 42 43 3 .zero .stay := by
  intro sym cell; exact ⟨rfl,rfl,rfl,rfl⟩

theorem steps_add (k n : Nat) : stepBits (k+n) = stepBits k ++ stepBits n := by
  induction k with
  | zero => simp [stepBits]
  | succ k ih => simp only [Nat.succ_add,stepBits,ih,List.append_assoc]

theorem pay (t : Tok) (p x : Nat) (m : Memory) (seen : TapeMachine.scanInput w p = .token t)
    (fit : p+1 ≤ w.length+1) (space : x+4*weight (.token t)+1 ≤ cap) :
    Leg a e w cap 0 p x m 0 (p+1) (x+4*weight (.token t)) (deposit m x (stepBits (weight (.token t)))) := by
  rcases weight_cases t with h|h|h
  · rw [h] at space ⊢
    exact keep 0 0 p x (p+1) x m .right .stay (by simp [code,seen,h]) rfl rfl fit space
  · rw [h] at space ⊢
    have enter := keep (a:=a) (e:=e) (w:=w) (cap:=cap) 0 16 p x p x m .stay .stay
      (by simp [code,seen,h]) rfl rfl (by omega) (by omega)
    exact FrameStack.follow enter (paint _ _ _ _ _ _ _ (bank16 a e) p x (p+1) m rfl (by omega) fit space)
  · rw [h] at space ⊢
    have enter := keep (a:=a) (e:=e) (w:=w) (cap:=cap) 0 12 p x p x m .stay .stay
      (by simp [code,seen,h]) rfl rfl (by omega) (by omega)
    have first := paint (w:=w) (cap:=cap) _ _ _ _ _ _ _ (bank12 a e) p x p m rfl (show p ≤ w.length+1 by omega)
      (by omega) (by omega)
    have last := paint (w:=w) (cap:=cap) _ _ _ _ _ _ _ (bank16 a e) p (x+4) (p+1) (deposit m x (ScanWriter.nibble .indexStep)) rfl (by omega) fit (by omega)
    exact FrameStack.follow enter (FrameStack.follow first last)

theorem write_suffix (ts : Word) (p x : Nat) (m : Memory) (read : Reads w p ts)
    (space : x+4*suffixCount ts+1 ≤ cap) :
    Leg a e w cap 0 p x m 0 (p+ts.length) (x+4*suffixCount ts) (deposit m x (stepBits (suffixCount ts))) := by
  induction ts generalizing p x m with
  | nil => exact idle _ _ _ _
  | cons t ts ih =>
    have count := count_cons t ts
    let k := weight (.token t)
    have eqn : suffixCount (t::ts)=k+suffixCount ts := count
    have first := pay (a:=a) (e:=e) (w:=w) (cap:=cap) t p x m read.1 read.2.1 (by omega)
    have rest := ih (p+1) (x+4*k) (deposit m x (stepBits k)) read.2.2 (by omega)
    rw [eqn,steps_add,deposit_append,step_length]
    simpa only [List.length_cons,show p+1+ts.length=p+(ts.length+1) by omega,
      show x+4*k+4*suffixCount ts=x+4*(k+suffixCount ts) by omega] using FrameStack.follow first rest

theorem unpay (t : Tok) (p x : Nat) (m : Memory) (seen : TapeMachine.scanInput w (p+1) = .token t)
    (digitOK : weight (.token t) ≠ 0 → m (x+4*weight (.token t)) = some false)
    (fit : p+1 ≤ w.length+1) (space : x+4*weight (.token t)+1 ≤ cap) :
    Leg a e w cap 1 (p+1) (x+4*weight (.token t)) m 1 p x m := by
  rcases weight_cases t with h|h|h
  · rw [h] at space ⊢
    exact keep 1 1 (p+1) x p x m .left .stay (by simp [code,seen,h]) rfl rfl (by omega) space
  · have cell := digitOK (by omega)
    rw [h] at cell space ⊢
    change m (x+4) = some false at cell
    have enter := keep (a:=a) (e:=e) (w:=w) (cap:=cap) 1 28 (p+1) (x+4) (p+1) (x+4) m .stay .stay
      (by simp [code,seen,h,cell]) rfl rfl fit space
    exact FrameStack.follow enter (back _ _ _ _ _ _ (bank28 a e) (p+1) x p m rfl fit (by omega) space)
  · have cell := digitOK (by omega)
    rw [h] at cell space ⊢
    change m (x+8) = some false at cell
    have enter := keep (a:=a) (e:=e) (w:=w) (cap:=cap) 1 24 (p+1) (x+8) (p+1) (x+8) m .stay .stay
      (by simp [code,seen,h,cell]) rfl rfl fit space
    have first := back (w:=w) (cap:=cap) _ _ _ _ _ _ (bank24 a e) (p+1) (x+4) (p+1) m rfl fit fit (by omega)
    have last := back (w:=w) (cap:=cap) _ _ _ _ _ _ (bank28 a e) (p+1) x p m rfl fit (by omega) (by omega)
    exact FrameStack.follow enter (FrameStack.follow first last)

/-- The work head starts at the low bit of the last written nibble. The
original input head retraces the same suffix using the packed steps. -/
theorem rewind_suffix (ts : Word) (p base k : Nat) (m : Memory) (read : Reads w (p+1) ts)
    (fit : p+ts.length ≤ w.length+1) (space : base+4*(k+suffixCount ts)+1 ≤ cap)
    (tags : ∀ j, k < j → j ≤ k+suffixCount ts → m (base+4*j) = some false) :
    Leg a e w cap 1 (p+ts.length) (base+4*(k+suffixCount ts)) m 1 p (base+4*k) m := by
  induction ts generalizing p k with
  | nil => exact idle _ _ _ _
  | cons t ts ih =>
    let n := weight (.token t)
    have size : suffixCount (t::ts) = n+suffixCount ts := count_cons _ _
    have len : (t::ts).length = ts.length+1 := rfl
    have first := ih (p+1) (k+n) read.2.2 (by omega) (by omega) (by
      intro j lo hi; exact tags j (by omega) (by omega))
    have last := unpay (a:=a) (e:=e) (w:=w) (cap:=cap) t p (base+4*k) m read.1 (by
      intro pos
      change n ≠ 0 at pos
      have cell := tags (k+n) (by omega) (by omega)
      change m (base+4*k+4*n) = some false
      simpa only [show base+4*(k+n)=base+4*k+4*n by omega] using cell) (by omega) (by omega)
    change Leg a e w cap 1 (p+1) (base+4*k+4*n) m 1 p (base+4*k) m at last
    rw [show base+4*k+4*n=base+4*(k+n) by omega] at last
    simpa only [show p+1+ts.length=p+(t::ts).length by omega,
      show k+n+suffixCount ts=k+suffixCount (t::ts) by omega] using FrameStack.follow first last

theorem nibble_join (m : Memory) (x : Nat) (t : Tok) (ts : Word) :
    deposit m x (ScanWriter.bits (t::ts)) =
      deposit (deposit m x (ScanWriter.nibble t)) (x+4) (ScanWriter.bits ts) := by
  exact deposit_append m x (ScanWriter.nibble t) (ScanWriter.bits ts)

def baseOffset (test : Bool) := if test then 4 else 0

theorem head_run (p x : Nat) (m : Memory) (fit : p+1 ≤ w.length+1)
    (space : x+baseOffset a+5 ≤ cap) :
    Leg a e w cap (start a) p x m 0 (p+1) (x+baseOffset a+4) (deposit m x (ScanWriter.bits (lead a))) := by
  cases a with
  | false =>
    exact paint _ _ _ _ _ _ _ (bank8 false e) p x (p+1) m rfl (by omega) fit space
  | true =>
    change x+4+5 ≤ cap at space
    have first := paint (w:=w) (cap:=cap) _ _ _ _ _ _ _ (bank4 true e) p x p m rfl (show p ≤ w.length+1 by omega) (by omega) (by omega)
    exact FrameStack.follow first (paint _ _ _ _ _ _ _ (bank8 true e) p (x+4) (p+1) _ rfl (by omega) fit space)

theorem low_header (m : Memory) (x : Nat) :
    deposit m x (ScanWriter.bits (lead a)) (x+baseOffset a) = some true := by
  cases a with
  | false => exact first_bit _ _ _ _
  | true =>
    change deposit m x (ScanWriter.bits (Encoding.Token.eq :: [.var])) (x+4) = some true
    rw [nibble_join]; exact first_bit _ _ _ _

theorem step_low (m : Memory) (x n j : Nat) (hj : j < n) :
    deposit m x (stepBits n) (x+4*j) = some false := by
  induction n generalizing x j m with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      change deposit m x (false :: _) x = some false
      exact first_bit _ _ _ _
    | succ j =>
      change deposit m x (packed .step ++ stepBits n) (x+4*(j+1)) = _
      rw [deposit_append]
      change deposit _ (x+4) (stepBits n) (x+4*(j+1)) = _
      rw [show x+4*(j+1)=x+4+4*j by omega]
      exact ih _ _ _ (by omega)

def tailSize (a e : Bool) := (ScanWriter.bits (trail a e)).length

theorem tail_run (p x : Nat) (m : Memory) (fit : p ≤ w.length+1) (space : x+tailSize a e+1 ≤ cap) :
    Leg a e w cap (footer e) p x m 3 p (x+tailSize a e) (deposit m x (ScanWriter.bits (trail a e))) := by
  cases a <;> cases e
  · change x+4+1 ≤ cap at space
    have part0 := paint (w:=w) (cap:=cap) _ _ _ _ _ _ _ (bank36 false false) p x p m rfl fit fit (by omega)
    exact part0
  · change x+8+1 ≤ cap at space
    have part0 := paint (w:=w) (cap:=cap) _ _ _ _ _ _ _ (bank32 false true) p x p m rfl fit fit (by omega)
    have part1 := paint (w:=w) (cap:=cap) _ _ _ _ _ _ _ (bank36 false true) p (x+4) p (deposit m x (ScanWriter.nibble .indexStep)) rfl fit fit (by omega)
    exact FrameStack.follow part0 (part1)
  · change x+8+1 ≤ cap at space
    have part0 := paint (w:=w) (cap:=cap) _ _ _ _ _ _ _ (bank36 true false) p x p m rfl fit fit (by omega)
    have part1 := paint (w:=w) (cap:=cap) _ _ _ _ _ _ _ (bank40 true false) p (x+4) p (deposit m x (ScanWriter.nibble .indexEnd)) rfl fit fit (by omega)
    exact FrameStack.follow part0 (part1)
  · change x+12+1 ≤ cap at space
    have part0 := paint (w:=w) (cap:=cap) _ _ _ _ _ _ _ (bank32 true true) p x p m rfl fit fit (by omega)
    have part1 := paint (w:=w) (cap:=cap) _ _ _ _ _ _ _ (bank36 true true) p (x+4) p (deposit m x (ScanWriter.nibble .indexStep)) rfl fit fit (by omega)
    have part2 := paint (w:=w) (cap:=cap) _ _ _ _ _ _ _ (bank40 true true) p (x+8) p (deposit (deposit m x (ScanWriter.nibble .indexStep)) (x+4) (ScanWriter.nibble .indexEnd)) rfl fit fit (by omega)
    exact FrameStack.follow part0 (FrameStack.follow part1 (part2))

theorem seek_edge (p x n : Nat) (m : Memory) (fit : p ≤ w.length+1)
    (space : x+n+1 ≤ cap) (full : ∀ z, x ≤ z → z < x+n → (m z).isSome=true) :
    Leg a e w cap 2 p x m 2 p (x+n) m := by
  induction n with
  | zero => exact idle _ _ _ _
  | succ n ih =>
    have first := ih (by omega) (fun z lo hi => full z lo (by omega))
    exact FrameStack.follow first (keep 2 2 p (x+n) p (x+n+1) m .stay .right
      (by simp [code,full (x+n) (by omega) (by omega)]) rfl rfl fit space)

theorem lead_size (test : Bool) : (ScanWriter.bits (lead test)).length = baseOffset test+4 := by
  cases test <;> rfl

theorem step_encoding (n : Nat) :
    ScanWriter.bits (List.replicate n .indexStep) = stepBits n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ScanWriter.nibble .indexStep ++ ScanWriter.bits (List.replicate n .indexStep) =
      packed .step ++ stepBits n
    rw [ih]; rfl

def bodyBits (test : Bool) (n : Nat) := ScanWriter.bits (lead test) ++ stepBits n

theorem body_size (test : Bool) (n : Nat) :
    (bodyBits test n).length = baseOffset test+4+4*n := by
  rw [bodyBits,List.length_append,lead_size,step_length]

theorem emitted_bits (test extra : Bool) (n : Nat) :
    ScanWriter.bits (emitted test extra n) = bodyBits test n ++ ScanWriter.bits (trail test extra) := by
  simp only [emitted,ScanWriter.bits_append,step_encoding,bodyBits,List.append_assoc]

/-- Start and finish at the constructor which owns the slot. The only blank
cell needed as a delimiter is the first cell following the temporary index
steps. The final memory is specified on the entire tape. -/
theorem write_reference (test extra : Bool) (pre post : Word) (owner : Tok) (x cap : Nat) (base : Memory)
    (active : weight (.token owner) ≠ 0) :
    let w := pre++(owner::post)
    let p := pre.length+1
    let n := suffixCount post
    let out := ScanWriter.bits (emitted test extra n)
    x+out.length+1 ≤ cap →
    base (x+(bodyBits test n).length) = none →
    Service (writer test extra) w cap p x base p (x+out.length) (deposit base x out) := by
  dsimp only
  intro space clear
  let w := pre++(owner::post)
  let p := pre.length+1
  let n := suffixCount post
  let h := x+baseOffset test
  let endPos := h+4+4*n
  let m₀ := deposit base x (ScanWriter.bits (lead test))
  let m := deposit base x (bodyBits test n)
  have bodyLen : x+(bodyBits test n).length = endPos := by
    rw [body_size]; dsimp [endPos,h]; omega
  have image : m = deposit m₀ (h+4) (stepBits n) := by
    change deposit base x (ScanWriter.bits (lead test) ++ stepBits n) = _
    rw [deposit_append,lead_size]
    change deposit m₀ (x+(baseOffset test+4)) (stepBits n) = _
    rw [show x+(baseOffset test+4)=h+4 by dsimp [h]; omega]
  have total : x+(ScanWriter.bits (emitted test extra n)).length = endPos+tailSize test extra := by
    rw [emitted_bits,List.length_append]
    change x+((bodyBits test n).length+tailSize test extra) = _
    omega
  change x+(ScanWriter.bits (emitted test extra n)).length+1 ≤ cap at space
  have edgeRoom : endPos+1 ≤ cap := by omega
  have eqEnd : p+post.length=w.length := by
    simp only [w,p,List.length_append,List.length_cons]; omega
  have read : Reads w p (owner::post) := by
    simpa only [List.append_nil] using reads_segment (owner::post) [] pre
  have seen := read.1
  have fit := read.2.1
  have room : h+5 ≤ cap := by dsimp [endPos] at edgeRoom; omega
  have beginWrite := head_run (a:=test) (e:=extra) (w:=w) (cap:=cap) p x base fit room
  have count := write_suffix (a:=test) (e:=extra) (w:=w) (cap:=cap) post (p+1) (h+4) m₀ read.2.2 edgeRoom
  change Leg test extra w cap 0 (p+1) (h+4) m₀ 0 (p+1+post.length) endPos
    (deposit m₀ (h+4) (stepBits n)) at count
  rw [← image,show p+1+post.length=w.length+1 by omega] at count
  have endSym : TapeMachine.scanInput w (w.length+1)=.rightEnd := by simp [TapeMachine.scanInput]
  have turn := keep (a:=test) (e:=extra) (w:=w) (cap:=cap) 0 20 (w.length+1) endPos (w.length+1) endPos m .stay .stay
    (by simp [code,endSym]) rfl rfl le_rfl edgeRoom
  have ipEnd : w.length ≤ w.length+1 := by omega
  have align : h+4*n+4 = endPos := by dsimp [endPos]; omega
  have probe := back (w:=w) (cap:=cap) _ _ _ _ _ _ (bank20 test extra) (w.length+1) (h+4*n) w.length m
    rfl le_rfl ipEnd (by omega)
  rw [align] at probe
  have tags : ∀ j, 0 < j → j ≤ n → m (h+4*j)=some false := by
    intro j pos hi
    rw [image,show h+4*j=h+4+4*(j-1) by omega]
    exact step_low _ _ _ _ (by omega)
  have rewind := rewind_suffix (a:=test) (e:=extra) (w:=w) (cap:=cap) post p h 0 m read.2.2
    (by omega) (by dsimp [endPos] at edgeRoom; change h+4*(0+n)+1 ≤ cap; omega)
    (by simpa only [Nat.zero_add] using tags)
  change Leg test extra w cap 1 (p+post.length) (h+4*(0+n)) m 1 p (h+4*0) m at rewind
  simp only [Nat.zero_add,Nat.mul_zero,Nat.add_zero,eqEnd] at rewind
  have header : m h = some true := by
    rw [image,deposit_out m₀ (h+4) h (stepBits n) (Or.inl (by omega))]
    exact low_header (a:=test) base x
  have recover := keep (a:=test) (e:=extra) (w:=w) (cap:=cap) 1 2 p h p h m .stay .stay
    (by simp [code,seen,active,header]) rfl rfl (by omega) (by omega)
  have left : x ≤ h := by dsimp [h]; omega
  have right : h ≤ endPos := by dsimp [endPos]; omega
  have walk := seek_edge (a:=test) (e:=extra) (w:=w) (cap:=cap) p h (endPos-h) m (show p ≤ w.length+1 by omega)
    (by omega) (by
      intro z lo hi
      exact deposit_full base x z (bodyBits test n) (by omega) (by omega))
  rw [show h+(endPos-h)=endPos by omega] at walk
  have edge : m endPos=none := by
    change deposit base x (bodyBits test n) endPos=none
    rw [deposit_out base x endPos _ (Or.inr bodyLen.le),← bodyLen]
    exact clear
  have writeTail := keep (a:=test) (e:=extra) (w:=w) (cap:=cap) 2 (footer extra) p endPos p endPos m .stay .stay
    (by simp [code,edge]) rfl rfl (by omega) edgeRoom
  have tailPath := tail_run (a:=test) (e:=extra) (w:=w) (cap:=cap) p endPos m (show p ≤ w.length+1 by omega) (by omega)
  have halt : ∀ z (u : Memory), FrameStack.Route (writer test extra) w cap (.inl (3 : Reg)) p z u (.inr true) p z u := by
    intro z u tm pk lo hi
    exact ⟨1,pk,lo,hi,by rw [travel_one]; rfl⟩
  have route := FrameStack.follow beginWrite (FrameStack.follow count (FrameStack.follow turn
    (FrameStack.follow probe (FrameStack.follow rewind (FrameStack.follow recover
    (FrameStack.follow walk (FrameStack.follow writeTail (FrameStack.follow tailPath (halt _ _)))))))))
  change Service (writer test extra) w cap p x base p (x+(ScanWriter.bits (emitted test extra n)).length)
    (deposit base x (ScanWriter.bits (emitted test extra n)))
  rw [total,emitted_bits,deposit_append,bodyLen]
  exact route

/-- A right-indexed binder occurrence in the exact prefix emitted by the
compact converter. The final k binders follow the selected binder. -/
def BinderAt (pre : Word) (tok : Tok) (k : Nat) : Prop :=
  ∃ l r : Word, pre=l++(tok::r) ∧ r.length=k

theorem binder_rank (pre post : Word) (owner tok : Tok) (left right : Word)
    (slots : emitToken owner=left++(tok::right)) :
    BinderAt (prefixWord (pre++(owner::post))) tok (suffixCount post+right.length) := by
  refine ⟨Encoding.Token.ex::(PrefixWriter.scan pre++left),right++PrefixWriter.scan post,?_,?_⟩
  · simp only [prefixWord,PrefixWriter.scan_append,PrefixWriter.scan,slots,List.append_assoc,List.cons_append]
  · rw [List.length_append]; change right.length+suffixCount post=suffixCount post+right.length; omega

inductive Part where
  | token (t : Tok)
  | ref (test extra : Bool)

def literal (tok : Tok) : TapeMachine.Program where
  states := 5
  start := 0
  transition q _ _ :=
    if h : q.val < 4 then .move ⟨q.val+1,by omega⟩ (bit tok q.val) .stay .right else .halt true

theorem literal_run (tok : Tok) (w : Word) (p x cap : Nat) (m : Memory)
    (fit : p ≤ w.length+1) (space : x+5 ≤ cap) :
    Service (literal tok) w cap p x m p (x+4) (deposit m x (ScanWriter.nibble tok)) := by
  have tick (q r : Fin 5) (j : Nat) (u : Memory) (hq : q.val<4) (hr : r.val=q.val+1) (small : j+2 ≤ cap) :
      FrameStack.Route (literal tok) w cap (.inl q) p j u (.inl r) p (j+1) (SearchCounter.put u j (bit tok q.val)) := by
    intro tm pk lo hi
    refine ⟨1,max pk (j+2),le_max_right _ _,max_le hi small,?_⟩
    rw [travel_one]
    have state : (⟨q.val+1,by omega⟩ : Fin 5) = r := Fin.ext hr.symm
    change TapeMachine.perform w _ ((literal tok).transition q _ _) = _
    simp only [literal,dite_eq_left hq,state,TapeMachine.perform,atCell,TapeMachine.shift,min_eq_left fit]; rfl
  have halt (u : Memory) : FrameStack.Route (literal tok) w cap (.inl (4 : Fin 5)) p (x+4) u (.inr true) p (x+4) u := by
    intro tm pk lo hi
    exact ⟨1,pk,lo,hi,by rw [travel_one]; rfl⟩
  exact FrameStack.follow (tick 0 1 x m (by decide) rfl (by omega))
    (FrameStack.follow (tick 1 2 (x+1) _ (by decide) rfl (by omega))
    (FrameStack.follow (tick 2 3 (x+2) _ (by decide) rfl (by omega))
    (FrameStack.follow (tick 3 4 (x+3) _ (by decide) rfl space) (halt _))))

def pieceProgram : Part → TapeMachine.Program
  | .token t => literal t
  | .ref test extra => writer test extra

def pieceWord (n : Nat) : Part → Word
  | .token t => [t]
  | .ref test extra => addressWord test (n+(if extra then 1 else 0))

theorem piece_run (s : Part) (pre post : Word) (owner : Tok) (x cap : Nat) (m : Memory)
    (active : weight (.token owner) ≠ 0) :
    let w := pre++(owner::post)
    let p := pre.length+1
    let bits := ScanWriter.bits (pieceWord (suffixCount post) s)
    x+bits.length+1 ≤ cap → (∀ i, x ≤ i → i < x+bits.length → m i=none) →
    Service (pieceProgram s) w cap p x m p (x+bits.length) (deposit m x bits) := by
  cases s with
  | token t =>
    dsimp only
    intro space _
    have fit : pre.length+1 ≤ (pre++(owner::post)).length+1 := by simp only [List.length_append,List.length_cons]; omega
    have sz : (ScanWriter.bits (pieceWord (suffixCount post) (.token t))).length=4 := ScanWriter.bits_length _
    have bitsEq : ScanWriter.bits (pieceWord (suffixCount post) (.token t)) = ScanWriter.nibble t :=
      List.append_nil _
    rw [sz, bitsEq]
    exact literal_run t _ _ x cap m fit (by omega)
  | ref test extra =>
    dsimp only
    intro space clear
    let n := suffixCount post
    change x+(ScanWriter.bits (addressWord test (n+(if extra then 1 else 0)))).length+1 ≤ cap at space
    rw [← emitted_address] at space
    have nonempty : 0 < (ScanWriter.bits (trail test extra)).length := by cases test <;> cases extra <;> decide
    have size : (ScanWriter.bits (emitted test extra n)).length = (bodyBits test n).length+(ScanWriter.bits (trail test extra)).length := by
      rw [emitted_bits,List.length_append]
    have vac : m (x+(bodyBits test n).length) = none := by
      apply clear _ (by omega)
      change x+(bodyBits test n).length < x+(ScanWriter.bits (addressWord test (n+(if extra then 1 else 0)))).length
      rw [← emitted_address]; omega
    have path := write_reference test extra pre post owner x cap m active space vac
    simpa only [pieceProgram,pieceWord,emitted_address,n] using path

def finish : TapeMachine.Program where
  states := 1
  start := 0
  transition _ _ _ := .halt true

def assemble : List Part → TapeMachine.Program
  | [] => finish
  | s::ss => sequence (pieceProgram s) (assemble ss)

def words (n : Nat) : List Part → Word
  | [] => []
  | s::ss => pieceWord n s ++ words n ss

theorem template_run (ss : List Part) (pre post : Word) (owner : Tok) (x cap : Nat) (m : Memory)
    (active : weight (.token owner) ≠ 0) :
    let w := pre++(owner::post)
    let p := pre.length+1
    let bits := ScanWriter.bits (words (suffixCount post) ss)
    x+bits.length+1 ≤ cap → (∀ i, x ≤ i → i < x+bits.length → m i=none) →
    Service (assemble ss) w cap p x m p (x+bits.length) (deposit m x bits) := by
  induction ss generalizing x m with
  | nil =>
    dsimp only
    intro _ _ tm pk lo hi
    exact ⟨1,pk,lo,hi,by rw [travel_one]; rfl⟩
  | cons s ss ih =>
    dsimp only
    intro space clear
    let n := suffixCount post
    let u := ScanWriter.bits (pieceWord n s)
    let v := ScanWriter.bits (words n ss)
    have split : ScanWriter.bits (words n (s::ss))=u++v := ScanWriter.bits_append _ _
    have sz : (ScanWriter.bits (words n (s::ss))).length=u.length+v.length := by rw [split,List.length_append]
    change x+(ScanWriter.bits (words n (s::ss))).length+1 ≤ cap at space
    change ∀ i, x ≤ i → i < x+(ScanWriter.bits (words n (s::ss))).length → m i=none at clear
    have one := piece_run s pre post owner x cap m active (by change x+u.length+1 ≤ cap; omega)
      (fun i lo hi => clear i lo (by change i < x+u.length at hi; omega))
    have more := ih (x+u.length) (deposit m x u) (by change x+u.length+v.length+1 ≤ cap; omega) (by
      intro i lo hi
      change i < x+u.length+v.length at hi
      exact (deposit_out m x i u (Or.inr lo)).trans (clear i (by omega) (by omega)))
    have fit : pre.length+1 ≤ (pre++(owner::post)).length+1 := by simp only [List.length_append,List.length_cons]; omega
    have path := join_service (p:=pieceProgram s) (q:=assemble ss) fit one more
    change Service (assemble (s::ss)) _ _ _ x m _ (x+(ScanWriter.bits (words n (s::ss))).length)
      (deposit m x (ScanWriter.bits (words n (s::ss))))
    rw [sz,split,deposit_append,show x+(u.length+v.length)=x+u.length+v.length by omega]
    exact path

inductive LocalForm where
  | negChild
  | binary (op : Op)
  | sameChoice

/-- Binary implication and equivalence use the converter's conjunction,
disjunction and negation spelling. The two choice variables are raw terms. -/
def pattern : LocalForm → List Part
  | .negChild => [.token .neg,.ref true false]
  | .binary .conj => [.token .conj,.ref true true,.ref true false]
  | .binary .disj => [.token .disj,.ref true true,.ref true false]
  | .binary .imp => [.token .disj,.token .neg,.ref true true,.ref true false]
  | .binary .iff => [.token .conj,.token .disj,.token .neg,.ref true true,.ref true false,
      .token .disj,.token .neg,.ref true false,.ref true true]
  | .sameChoice => [.token .eq,.ref false false,.ref false true]

def inner (n : Nat) : Fin (n+2) := ⟨n,by omega⟩
def outer (n : Nat) : Fin (n+2) := ⟨n+1,by omega⟩
def localSyntax (n : Nat) : LocalForm → Original.Syntax (n+2)
  | .negChild => .neg (Compact.flag (.var (inner n)))
  | .binary op => op.apply (Compact.flag (.var (outer n))) (Compact.flag (.var (inner n)))
  | .sameChoice => .eq (.var (inner n)) (.var (outer n))

theorem pattern_normalized (form : LocalForm) (n : Nat) :
    words n (pattern form) = matrixWord (normalized (localSyntax n form)) := by
  cases form with
  | negChild => simp [pattern,words,pieceWord,addressWord,localSyntax,inner,matrixWord,normalized,packPrefix,packMatrix,
      Yasuhara.Preprocessing.prenex,Yasuhara.Preprocessing.Prenex.negate,Original.toCore,Compact.flag,tokens,Encoding.encodeFormula,Encoding.encodeTerm]
  | binary op =>
    cases op <;> simp [pattern,words,pieceWord,addressWord,localSyntax,inner,outer,matrixWord,normalized,packPrefix,packMatrix,
      Op.apply,Op.token,Yasuhara.Preprocessing.prenex,Yasuhara.Preprocessing.combine,Yasuhara.Preprocessing.combineMatrix,
      Yasuhara.Preprocessing.Join.qf,Yasuhara.Preprocessing.Prenex.negate,Original.toCore,Compact.flag,tokens,Encoding.encodeFormula,Encoding.encodeTerm,List.append_assoc]
  | sameChoice => simp [pattern,words,pieceWord,addressWord,localSyntax,inner,outer,matrixWord,normalized,packPrefix,packMatrix,
      Yasuhara.Preprocessing.prenex,Original.toCore,tokens,Encoding.encodeFormula,Encoding.encodeTerm]

def ownerToken : LocalForm → Bool → Tok
  | .negChild,_ => .neg
  | .binary .conj,_ => .conj
  | .binary .disj,_ => .disj
  | .binary .imp,_ => .imp
  | .binary .iff,_ => .iff
  | .sameChoice,want => binderToken want

theorem owner_active (form : LocalForm) (want : Bool) : weight (.token (ownerToken form want)) ≠ 0 := by
  cases form with
  | negChild => cases want <;> decide
  | binary op => cases op <;> cases want <;> decide
  | sameChoice => cases want <;> decide

def lastBinder : LocalForm → Tok
  | .sameChoice => .all
  | _ => .ex

theorem local_slots (form : LocalForm) (want : Bool) (pre post : Word) :
    let owner := ownerToken form want
    let binders := prefixWord (pre++(owner::post))
    BinderAt binders (lastBinder form) (suffixCount post) ∧
      (form ≠ .negChild → BinderAt binders .ex (suffixCount post+1)) := by
  have one (t : Tok) (h : emitToken t = [.ex]) :=
    binder_rank pre post t .ex [] [] h
  have two (t b : Tok) (h : emitToken t = [.ex,b]) :
      BinderAt (prefixWord (pre++(t::post))) b (suffixCount post) ∧
      BinderAt (prefixWord (pre++(t::post))) .ex (suffixCount post+1) :=
    ⟨binder_rank pre post t b [.ex] [] h,binder_rank pre post t .ex [] [b] h⟩
  cases form with
  | negChild => exact ⟨one .neg rfl,fun h => False.elim (h rfl)⟩
  | binary op =>
    cases op with
    | conj => exact ⟨(two .conj .ex rfl).1,fun _ => (two .conj .ex rfl).2⟩
    | disj => exact ⟨(two .disj .ex rfl).1,fun _ => (two .disj .ex rfl).2⟩
    | imp => exact ⟨(two .imp .ex rfl).1,fun _ => (two .imp .ex rfl).2⟩
    | iff => exact ⟨(two .iff .ex rfl).1,fun _ => (two .iff .ex rfl).2⟩
  | sameChoice =>
    exact ⟨(two (binderToken want) .all (by cases want <;> rfl)).1,
      fun _ => (two (binderToken want) .all (by cases want <;> rfl)).2⟩

theorem local_matrix_run (form : LocalForm) (want : Bool) (pre post : Word) (x cap : Nat) (m : Memory) :
    let w := pre++(ownerToken form want::post)
    let p := pre.length+1
    let bits := ScanWriter.bits (matrixWord (normalized (localSyntax (suffixCount post) form)))
    x+bits.length+1 ≤ cap → (∀ i, x ≤ i → i < x+bits.length → m i=none) →
    Service (assemble (pattern form)) w cap p x m p (x+bits.length) (deposit m x bits) := by
  simpa only [pattern_normalized] using
    template_run (pattern form) pre post (ownerToken form want) x cap m (owner_active form want)
end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference
