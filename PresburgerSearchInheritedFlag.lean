module

public import PresburgerSearchFlagReference

/-! Locate the inherited truth flag at a formula occurrence by scanning the original prefix backwards. -/

set_option backward.privateInPublic true
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag

inductive Kind where
  | leaf | plain | pair | negation | fork
  deriving DecidableEq

def kind : Tok → Kind
  | .zero | .indexEnd => .leaf
  | .eq | .add => .pair
  | .neg => .negation
  | .conj | .disj | .imp | .iff => .fork
  | _ => .plain

/-- Bit true requests the older of a binary owner's two slots. At the
left endmarker false selects the constant root flag. -/
def findCode (q : Fin 5) (sym : TapeMachine.InputSymbol) (v : Option Bool) : TapeMachine.Action 5 :=
  match q.val with
  | 0 => .move 1 v .left .stay
  | 1 => match sym with
    | .token t => match kind t with
      | .leaf => .move (if v.isSome then 3 else 2) v .stay .right
      | .plain => .move 1 v .left .stay
      | .pair => .move 1 none .left .left
      | .negation => if v.isSome then .move 1 v .left .stay else .halt false
      | .fork => match v with
        | none => .halt true
        | some true => .move 4 none .stay .left
        | some false => .move 1 none .left .left
    | _ => .halt false
  | 2 => .move 1 (some true) .left .stay
  | 3 => .move 1 (some false) .left .stay
  | _ => .halt false

def locator : TapeMachine.Program where
  states := 5
  start := 0
  transition := findCode

abbrev Reach (w : Word) (cap : Nat) := FrameStack.Route locator w cap
abbrev liveQ (q : Fin 5) : Sum (Fin 5) Bool := .inl q

private theorem move {w : Word} {cap : Nat} (q r : Fin 5) (p x dst y : Nat) (m u : Memory)
    (v : Option Bool) (di dw : TapeMachine.Motion)
    (rule : findCode q (TapeMachine.scanInput w p) (m x) = .move r v di dw)
    (ip : TapeMachine.shift p di = dst) (wp : TapeMachine.shift x dw = y)
    (fit : dst ≤ w.length+1) (space : y+1 ≤ cap) (write : SearchCounter.put m x v=u) :
    Reach w cap (liveQ q) p x m (liveQ r) dst y u := by
  intro tm pk lo hi
  refine ⟨1,max pk (y+1),le_max_right _ _,max_le hi space,?_⟩
  let initial : TapeMachine.Config locator.states := atCell (liveQ q) p x tm pk m
  have tick : travelRun locator w 1 initial = TapeMachine.perform w initial (.move r v di dw) :=
    congrArg (TapeMachine.perform w initial) rule
  have posEq : min (TapeMachine.shift p di) (w.length+1) = dst :=
    (congrArg (fun i : Nat => min i (w.length+1)) ip).trans (min_eq_left fit)
  refine tick.trans ?_
  change atCell (n:=locator.states) (liveQ r) (min (TapeMachine.shift p di) (w.length+1))
      (TapeMachine.shift x dw) (tm+1) (max pk (TapeMachine.shift x dw+1)) (SearchCounter.put m x v) =
    atCell (n:=locator.states) (liveQ r) dst y (tm+1) (max pk (y+1)) u
  rw [posEq, wp, write]

private theorem stop {w : Word} {cap : Nat} (q : Fin 5) (p x : Nat) (m : Memory) (b : Bool)
    (rule : findCode q (TapeMachine.scanInput w p) (m x) = .halt b) :
    Reach w cap (liveQ q) p x m (.inr b) p x m := by
  intro tm pk lo hi
  refine ⟨1,pk,lo,hi,?_⟩
  rw [travel_one]
  change TapeMachine.perform w _ (findCode q (TapeMachine.scanInput w p) (m x)) = _
  rw [rule]; rfl

def marks (base : Memory) (x : Nat) : Nat → Memory
  | 0 => base
  | k+1 => SearchCounter.put (marks base x k) (x+k+1) (some (decide (k=0)))

def Spare (base : Memory) (x lim : Nat) := ∀ j, j ≤ lim → base (x+j)=none

theorem marks_after (base : Memory) (x k i : Nat) (h : x + k < i) : marks base x k i = base i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have apart : i ≠ x + k + 1 := by omega
    change SearchCounter.put (marks base x k) (x+k+1) (some (decide (k=0))) i = base i
    simpa only [SearchCounter.put, ite_eq_right apart] using ih (by omega)

theorem marks_head (base : Memory) (x k : Nat) :
    marks base x (k+1) (x+(k+1)) = some (decide (k=0)) := by
  simp [marks,SearchCounter.put,Nat.add_assoc]

theorem marks_erase (base : Memory) (x k lim : Nat) (clear : Spare base x lim) (room : k+1≤lim) :
    SearchCounter.put (marks base x (k+1)) (x+(k+1)) none = marks base x k := by
  have blank : marks base x k (x+(k+1)) = none :=
    (marks_after base x k (x+(k+1)) (Nat.lt_succ_self (x+k))).trans (clear (k+1) room)
  change SearchCounter.put (SearchCounter.put (marks base x k) (x+(k+1)) _) (x+(k+1)) none = _
  rw [VariableHandoff.put_twice,← blank,SearchCounter.put_read]

/-- Crossing a token without finding an owner. A completed fork requires
two completed children. A fork with just one child is the desired right-child boundary. -/
inductive Cross (t : Tok) : Nat → Nat → Prop where
  | leaf (k : Nat) (h : kind t=.leaf) : Cross t k (k+1)
  | plain (k : Nat) (h : kind t=.plain) : Cross t k k
  | neg (k : Nat) (h : kind t=.negation) : Cross t (k+1) (k+1)
  | pair (k : Nat) (h : kind t=.pair) : Cross t (k+1) k
  | fork (k : Nat) (h : kind t=.fork) : Cross t (k+2) (k+1)

inductive Skips : Word → Nat → Nat → Prop where
  | nil (k : Nat) : Skips [] k k
  | cons {t : Tok} {ts : Word} {k j z : Nat} (rest : Skips ts k j) (step : Cross t j z) :
      Skips (t::ts) k z

theorem skip_le {ts : Word} {k j : Nat} (h : Skips ts k j) : j ≤ k+ts.length := by
  induction h with
  | nil => simp
  | cons rest step ih => simp only [List.length_cons]; cases step <;> omega

theorem skip_append {a b : Word} {k j z : Nat} (ha : Skips a j z) (hb : Skips b k j) :
    Skips (a++b) k z := by
  revert hb
  induction ha with
  | nil => exact fun h => h
  | cons rest step ih => exact fun h => .cons (ih h) step

def Whole (ts : Word) := ∀ k, Skips ts k (k+1)

private theorem unary_whole (t : Tok) (ts : Word) (a : Whole ts) (step : ∀ k, Cross t (k+1) (k+1)) :
    Whole (t::ts) := fun k => .cons (a k) (step k)

private theorem binary_whole (t : Tok) (a b : Word) (ha : Whole a) (hb : Whole b)
    (step : ∀ k, Cross t (k+2) (k+1)) : Whole (t::(a++b)) :=
  fun k => .cons (skip_append (ha (k+1)) (hb k)) (step k)

theorem index_whole (i : Nat) : Whole (Encoding.encodeIndex i) := by
  induction i with
  | zero => exact fun k => .cons (.nil k) (.leaf k rfl)
  | succ i ih => exact unary_whole .indexStep _ ih (fun k => .plain _ rfl)

theorem term_whole {n : Nat} (a : Term n) : Whole (Encoding.encodeTerm a) := by
  induction a with
  | zero => exact fun k => .cons (.nil k) (.leaf k rfl)
  | var i => exact unary_whole .var _ (index_whole i.val) (fun k => .plain _ rfl)
  | succ a ih => exact unary_whole .succ _ ih (fun k => .plain _ rfl)
  | add a b ha hb => exact binary_whole .add _ _ ha hb (fun k => .pair (k+1) rfl)

theorem formula_whole {n : Nat} (a : Original.Syntax n) : Whole (Encoding.encodeFormula a) := by
  induction a with
  | eq a b => exact binary_whole .eq _ _ (term_whole a) (term_whole b) (fun k => .pair (k+1) rfl)
  | neg a ih => exact unary_whole .neg _ ih (fun k => .neg k rfl)
  | ex a ih => exact unary_whole .ex _ ih (fun k => .plain _ rfl)
  | all a ih => exact unary_whole .all _ ih (fun k => .plain _ rfl)
  | conj a b ha hb => exact binary_whole .conj _ _ ha hb (fun k => .fork k rfl)
  | disj a b ha hb => exact binary_whole .disj _ _ ha hb (fun k => .fork k rfl)
  | imp a b ha hb => exact binary_whole .imp _ _ ha hb (fun k => .fork k rfl)
  | iff a b ha hb => exact binary_whole .iff _ _ ha hb (fun k => .fork k rfl)

theorem cross_run {w : Word} {cap : Nat} (p x lim : Nat) (base : Memory) (t : Tok) {k j : Nat}
    (step : Cross t k j) (seen : TapeMachine.scanInput w (p+1)=.token t) (fit : p+1 ≤ w.length+1)
    (clear : Spare base x lim) (space : x+lim+1 ≤ cap) (room : k+1≤lim) :
    Reach w cap (liveQ 1) (p+1) (x+k) (marks base x k) (liveQ 1) p (x+j) (marks base x j) := by
  have bottom := clear 0 (Nat.zero_le _)
  rw [Nat.add_zero] at bottom
  cases step with
  | leaf k tag =>
    let m := marks base x k
    let q : Fin 5 := if k=0 then 2 else 3
    have choose : (if (m (x+k)).isSome then (3 : Fin 5) else 2) = q := by
      cases k with
      | zero => simp [q,m,marks,bottom]
      | succ k => simp [q,m,marks_head]
    let cell := m (x+k)
    have leafRule : findCode 1 (.token t) cell =
        .move (if cell.isSome then (3 : Fin 5) else 2) cell .stay .right := by
      cases t <;> first | rfl | cases tag
    have action : findCode 1 (TapeMachine.scanInput w (p+1)) cell = .move q cell .stay .right :=
      ((congrArg (fun sym => findCode 1 sym cell) seen).trans leafRule).trans
        (congrArg (fun r : Fin 5 => TapeMachine.Action.move r cell .stay .right) choose)
    have up := move (w:=w) (cap:=cap) 1 q (p+1) (x+k) (p+1) (x+(k+1)) m m cell .stay .right
      action rfl rfl fit (by omega) (SearchCounter.put_read _ _)
    have mark : findCode q (TapeMachine.scanInput w (p+1)) (m (x+(k+1))) =
        .move 1 (some (decide (k=0))) .left .stay := by
      by_cases eqn : k=0 <;> simp [q,eqn,findCode]
    exact FrameStack.follow up (move q 1 (p+1) (x+(k+1)) p (x+(k+1)) m
      (marks base x (k+1)) (some (decide (k=0))) .left .stay mark rfl rfl (by omega) (by omega) rfl)
  | plain k tag =>
    exact move _ _ _ _ _ _ _ _ _ .left .stay (by simp [findCode,seen,tag]) rfl rfl (by omega) (by omega) (SearchCounter.put_read _ _)
  | neg k tag =>
    exact move _ _ _ _ _ _ _ _ _ .left .stay (by simp [findCode,seen,tag,marks_head]) rfl rfl (by omega) (by omega) (SearchCounter.put_read _ _)
  | pair _ tag =>
    exact move 1 1 (p+1) (x+(j+1)) p (x+j) (marks base x (j+1)) (marks base x j)
      none .left .left (by simp [findCode,seen,tag]) rfl rfl (by omega) (by omega)
      (marks_erase base x j lim clear (by omega))
  | fork k tag =>
    have head : marks base x (k+2) (x+(k+2))=some false := by simpa using marks_head base x (k+1)
    exact move _ _ _ _ _ _ _ _ _ .left .left (by simp [findCode,seen,tag,head]) rfl rfl (by omega) (by omega) (marks_erase base x (k+1) lim clear (by omega))

theorem skip_run {w : Word} {cap : Nat} (p x lim : Nat) (base : Memory) {ts : Word} {k j : Nat}
    (skip : Skips ts k j) (rr : Reads w (p+1) ts) (fit : p+ts.length ≤ w.length+1)
    (clear : Spare base x lim) (room : k+ts.length ≤ lim) (space : x+lim+1≤cap) :
    Reach w cap (liveQ 1) (p+ts.length) (x+k) (marks base x k) (liveQ 1) p (x+j) (marks base x j) := by
  induction skip generalizing p with
  | nil => intro tm pk lo hi; exact ⟨0,pk,lo,hi,rfl⟩
  | @cons t ts k j z rest step ih =>
    have len : (t::ts).length=ts.length+1 := rfl
    have sz := skip_le rest
    have run := ih (p+1) rr.2.2 (by omega) (by omega)
    have last := cross_run (w:=w) (cap:=cap) p x lim base t step rr.1 (by omega) clear space (by omega)
    simpa only [List.length_cons,show p+1+ts.length=p+(ts.length+1) by omega] using FrameStack.follow run last

/-- Nearest frame first. Only the right-child case has a completed source
subformula between the occurrence and its immediate parent. -/
inductive Side where
  | quant (want : Bool)
  | underNeg
  | onLeft (op : Op)
  | onRight {n : Nat} (op : Op) (sibling : Original.Syntax n)

def chunk : Side → Word
  | .quant b => [binderToken b]
  | .underNeg => [.neg]
  | .onLeft op => [op.token]
  | .onRight op a => op.token :: Encoding.encodeFormula a

def before : List Side → Word
  | [] => []
  | s::ss => before ss ++ chunk s

inductive SourceFlag where
  | root
  | slot (pre : Word) (owner : Tok) (post : Word) (older : Bool)

def resolve : List Side → Word → SourceFlag
  | [], _ => .root
  | .quant b :: ss, ts => resolve ss (binderToken b :: ts)
  | .underNeg :: ss, ts => .slot (before ss) .neg ts false
  | .onLeft op :: ss, ts => .slot (before ss) op.token ts true
  | .onRight op a :: ss, ts => .slot (before ss) op.token (Encoding.encodeFormula a ++ ts) false

def place : SourceFlag → Nat
  | .root => 0
  | .slot pre _ _ _ => pre.length+1

def olderBit : SourceFlag → Bool
  | .root => false
  | .slot _ _ _ b => b

def flagWord : SourceFlag → Word
  | .root => [.eq,.zero,.zero]
  | .slot _ _ ts older => addressWord true (suffixCount ts+(if older then 1 else 0))

def Spec (w : Word) : SourceFlag → Prop
  | .root => True
  | .slot pre t post older => w=pre++(t::post) ∧ weight (.token t)≠0 ∧
      BinderAt (prefixWord w) .ex (suffixCount post+(if older then 1 else 0))

theorem resolved_slot (ss : List Side) (ts : Word) : Spec (before ss++ts) (resolve ss ts) := by
  induction ss generalizing ts with
  | nil => trivial
  | cons s ss ih =>
    cases s with
    | quant b => simpa only [before,chunk,resolve,List.append_assoc,List.cons_append,List.nil_append] using ih (binderToken b::ts)
    | underNeg =>
      rw [show before (Side.underNeg::ss)++ts = before ss++(.neg::ts) by simp [before,chunk,List.append_assoc]]
      exact ⟨rfl,owner_active .negChild false,(local_slots .negChild false (before ss) ts).1⟩
    | onLeft op =>
      rw [show before (Side.onLeft op::ss)++ts = before ss++(op.token::ts) by simp [before,chunk,List.append_assoc]]
      have h := (local_slots (.binary op) false (before ss) ts).2 (by intro bad; cases bad)
      have ok := owner_active (.binary op) false
      cases op <;> exact ⟨rfl,ok,h⟩
    | onRight op a =>
      let post := Encoding.encodeFormula a++ts
      rw [show before (Side.onRight op a::ss)++ts = before ss++(op.token::post) by simp [before,chunk,post,List.append_assoc]]
      have h := (local_slots (.binary op) false (before ss) post).1
      have ok := owner_active (.binary op) false
      cases op <;> exact ⟨rfl,ok,h⟩

private theorem scan_token (pre post : Word) (t : Tok) :
    TapeMachine.scanInput (pre++(t::post)) (pre.length+1) = .token t :=
  (reads_segment [t] post pre).1

private theorem fork_kind (op : Op) : kind op.token=.fork := by cases op <;> rfl
private theorem quant_kind (b : Bool) : kind (binderToken b)=.plain := by cases b <;> rfl

/-- Starting one token to the left of the child, return at its owner.
All unary counter marks are removed, including the final single mark on
a right-child return. -/
theorem scan_owner (ss : List Side) (ts : Word) (w : Word) (x lim cap : Nat) (m : Memory)
    (input : w=before ss++ts) (clear : Spare m x lim) (room : (before ss).length≤lim)
    (space : x+lim+1≤cap) :
    Reach w cap (liveQ 1) (before ss).length x m (.inr (olderBit (resolve ss ts)))
      (place (resolve ss ts)) x m := by
  have bottom := clear 0 (Nat.zero_le _)
  rw [Nat.add_zero] at bottom
  induction ss generalizing ts with
  | nil => exact stop 1 0 x m false rfl
  | cons s ss ih =>
    let pre := before ss
    cases s with
    | quant b =>
      have split : w=pre++(binderToken b::ts) := by simpa only [before,chunk,List.append_assoc,List.cons_append,List.nil_append] using input
      have seen : TapeMachine.scanInput w (pre.length+1)=.token (binderToken b) := by rw [split]; exact scan_token pre ts _
      have fit : pre.length≤w.length+1 := by rw [split,List.length_append]; omega
      have path := move (w:=w) (cap:=cap) 1 1 (pre.length+1) x pre.length x m m _ .left .stay
        (by simp [findCode,seen,quant_kind]) rfl rfl fit (by omega) (SearchCounter.put_read _ _)
      have len : (before (Side.quant b::ss)).length = pre.length+1 := by simp [before,chunk,pre]
      rw [len]
      rw [len] at room
      have parentRoom : pre.length ≤ lim := Nat.le_trans (Nat.le_succ _) room
      exact FrameStack.follow path (ih (binderToken b::ts) split parentRoom)
    | underNeg =>
      have split : w=pre++(.neg::ts) := by simpa only [before,chunk,List.append_assoc,List.cons_append,List.nil_append] using input
      have seen : TapeMachine.scanInput w (pre.length+1)=.token .neg := by rw [split]; exact scan_token pre ts _
      have len : (before (Side.underNeg::ss)).length = pre.length+1 := by simp [before,chunk,pre]
      rw [len]; exact stop 1 (pre.length+1) x m false (by simp [findCode,seen,kind,bottom])
    | onLeft op =>
      have split : w=pre++(op.token::ts) := by simpa only [before,chunk,List.append_assoc,List.cons_append,List.nil_append] using input
      have seen : TapeMachine.scanInput w (pre.length+1)=.token op.token := by rw [split]; exact scan_token pre ts _
      have len : (before (Side.onLeft op::ss)).length = pre.length+1 := by simp [before,chunk,pre]
      rw [len]; exact stop 1 (pre.length+1) x m true (by simp [findCode,seen,fork_kind,bottom])
    | onRight op a =>
      let leftWord := Encoding.encodeFormula a
      let pos := pre.length+1
      have split : w=pre++(op.token::(leftWord++ts)) := by simpa only [before,chunk,List.append_assoc,List.cons_append] using input
      have seen : TapeMachine.scanInput w pos=.token op.token := by rw [split]; exact scan_token pre (leftWord++ts) _
      have len : (before (Side.onRight op a::ss)).length=pos+leftWord.length := by simp [before,chunk,pre,pos,leftWord]; omega
      have fit : pos+leftWord.length ≤ w.length+1 := by
        rw [split]; simp only [List.length_append,List.length_cons]; dsimp [pos]; omega
      have rd : Reads w (pos+1) leftWord := by
        have rr : Reads w pos (op.token::leftWord) := by rw [split]; exact reads_segment (op.token::leftWord) ts pre
        exact rr.2.2
      have siblingRoom : 0 + leftWord.length ≤ lim := by
        rw [len] at room
        omega
      have walk := skip_run (w:=w) (cap:=cap) pos x lim m (formula_whole a 0) rd fit clear siblingRoom space
      have one : 1≤lim := by dsimp [pos] at len; omega
      have low : marks m x 1 (x+1)=some true := marks_head m x 0
      have ret := move (w:=w) (cap:=cap) 1 4 pos (x+1) pos x (marks m x 1) m none .stay .left
        (by simp [findCode,seen,fork_kind,low]) rfl rfl (by omega) (by omega) (marks_erase m x 0 lim clear one)
      rw [len]
      exact FrameStack.follow walk (FrameStack.follow ret (stop 4 pos x m false rfl))

theorem locate (ss : List Side) (ts : Word) (x cap : Nat) (m : Memory)
    (clear : Spare m x (before ss).length) (space : x+(before ss).length+1≤cap) :
    let w := before ss++ts
    let owner := resolve ss ts
    Reach w cap (.inl locator.start) ((before ss).length+1) x m (.inr (olderBit owner)) (place owner) x m := by
  let w := before ss++ts
  have fit : (before ss).length≤w.length+1 := by dsimp [w]; rw [List.length_append]; omega
  have first := move (w:=w) (cap:=cap) 0 1 ((before ss).length+1) x (before ss).length x m m _ .left .stay
    rfl rfl rfl fit (by omega) (SearchCounter.put_read _ _)
  exact FrameStack.follow first (scan_owner ss ts w x (before ss).length cap m rfl clear le_rfl space)

private def banks {a b : Nat} {α : Type} (f : Fin a → α) (g : Fin b → α) (q : Fin (a+b)) : α :=
  if h : q.val<a then f ⟨q.val,h⟩ else g ⟨q.val-a,by have z := q.isLt; omega⟩

private theorem banks_left {a b : Nat} {α : Type} (f : Fin a → α) (g : Fin b → α) (q : Fin a) :
    banks f g (writerState b q)=f q := by
  unfold banks
  split
  · exact congrArg f (Fin.ext rfl)
  · rename_i outside
    exact False.elim (outside q.isLt)

private theorem banks_right {a b : Nat} {α : Type} (f : Fin a → α) (g : Fin b → α) (q : Fin b) :
    banks f g (simState a q)=g q := by
  have miss : ¬(simState a q).val<a := by change ¬a+q.val<a; omega
  unfold banks
  rw [dite_eq_right miss]
  apply congrArg g
  apply Fin.ext
  change a+q.val-a=q.val
  omega

section Branch
variable (p a b : TapeMachine.Program)

private abbrev States := p.states+(a.states+b.states)
private def entryBank (q : Fin p.states) : Fin (States p a b) := writerState _ q
private def yesBank (q : Fin a.states) : Fin (States p a b) := simState _ (writerState b.states q)
private def noBank (q : Fin b.states) : Fin (States p a b) := simState _ (simState a.states q)
private def onReturn : Bool → Sum (Fin (States p a b)) Bool
  | true => .inl (yesBank p a b a.start)
  | false => .inl (noBank p a b b.start)

/-- Redirect each of a predicate program's halt transitions straight to the
selected client's start. All three programs share the physical configuration. -/
def choose : TapeMachine.Program where
  states := States p a b
  start := entryBank p a b p.start
  transition q s v := banks
    (fun j => branchAction (entryBank p a b) (onReturn p a b) v (p.transition j s v))
    (banks (fun j => branchAction (yesBank p a b) Sum.inr v (a.transition j s v))
      (fun j => branchAction (noBank p a b) Sum.inr v (b.transition j s v))) q

private theorem entry_rule (q : Fin p.states) (s : TapeMachine.InputSymbol) (v : Option Bool) :
    (choose p a b).transition (entryBank p a b q) s v =
      branchAction (entryBank p a b) (onReturn p a b) v (p.transition q s v) := by
  simp only [choose,entryBank,banks_left]

private theorem yes_rule (q : Fin a.states) (s : TapeMachine.InputSymbol) (v : Option Bool) :
    (choose p a b).transition (yesBank p a b q) s v =
      branchAction (yesBank p a b) Sum.inr v (a.transition q s v) := by
  simp only [choose,yesBank,banks_right,banks_left]

private theorem no_rule (q : Fin b.states) (s : TapeMachine.InputSymbol) (v : Option Bool) :
    (choose p a b).transition (noBank p a b q) s v =
      branchAction (noBank p a b) Sum.inr v (b.transition q s v) := by
  simp only [choose,noBank,banks_right]
end Branch

private theorem embed_path (p q : TapeMachine.Program) (f : Fin p.states → Fin q.states)
    (ret : Bool → Sum (Fin q.states) Bool)
    (table : ∀ j s v, q.transition (f j) s v=branchAction f ret v (p.transition j s v))
    {w : Word} {cap ip x dst y : Nat} {m u : Memory} {ans : Bool} (fit : ip ≤ w.length+1)
    (run : FrameStack.Route p w cap (.inl p.start) ip x m (.inr ans) dst y u) :
    FrameStack.Route q w cap (.inl (f p.start)) ip x m (ret ans) dst y u := by
  intro tm pk lo hi
  obtain ⟨d,h,low,old,body⟩ := run tm pk lo hi
  have lift := mapped_run p q f ret table w d (beginAt p ip x tm pk m) fit lo
    (congrArg TapeMachine.Config.clock body)
  exact ⟨d,h,low,old,lift.trans (congrArg (mapped f ret) body)⟩

theorem choose_run (p a b : TapeMachine.Program) {w : Word} {cap ip x mid y dst z : Nat}
    {m u v : Memory} {test : Bool} (fit : ip ≤ w.length+1) (midFit : mid ≤ w.length+1)
    (predRun : FrameStack.Route p w cap (.inl p.start) ip x m (.inr test) mid y u)
    (client : Service (if test then a else b) w cap mid y u dst z v) :
    Service (choose p a b) w cap ip x m dst z v := by
  have first := embed_path p _ _ _ (entry_rule p a b) fit predRun
  cases test with
  | false => exact FrameStack.follow first (embed_path b _ _ Sum.inr (no_rule p a b) midFit client)
  | true => exact FrameStack.follow first (embed_path a _ _ Sum.inr (yes_rule p a b) midFit client)

def atRoot : TapeMachine.Program where
  states := 1
  start := 0
  transition _ s _ := .halt (decide (s=.leftEnd))

private theorem test_run (w : Word) (ip x cap : Nat) (m : Memory) :
    FrameStack.Route atRoot w cap (.inl atRoot.start) ip x m
      (.inr (decide (TapeMachine.scanInput w ip = .leftEnd))) ip x m := by
  intro tm pk lo hi
  exact ⟨1,pk,lo,hi,by rw [travel_one]; rfl⟩

def rootWriter := sequence (literal .eq) (sequence (literal .zero) (literal .zero))

private theorem write_root (w : Word) (x cap : Nat) (m : Memory) (room : x+13≤cap) :
    Service rootWriter w cap 0 x m 0 (x+12) (deposit m x (ScanWriter.bits [.eq,.zero,.zero])) := by
  let a := deposit m x (ScanWriter.nibble .eq)
  let b := deposit a (x+4) (ScanWriter.nibble .zero)
  have first := literal_run .eq w 0 x cap m (Nat.zero_le _) (by omega)
  have second := literal_run .zero w 0 (x+4) cap a (Nat.zero_le _) (by omega)
  have third := literal_run .zero w 0 (x+8) cap b (Nat.zero_le _) (by omega)
  exact join_service (Nat.zero_le _) first (join_service (Nat.zero_le _) second third)

def inheritedWriter :=
  choose locator (FlagReference.writer true true)
    (choose atRoot rootWriter (FlagReference.writer true false))

theorem writer_states : inheritedWriter.states=109 := rfl

private theorem appended_at_owner (w : Word) (f : SourceFlag) (x cap : Nat) (m : Memory)
    (spec : Spec w f) (fit : place f ≤ w.length+1)
    (room : x+(ScanWriter.bits (flagWord f)).length+1≤cap)
    (clear : ∀ j, x≤j → j<x+(ScanWriter.bits (flagWord f)).length → m j=none) :
    Service (if olderBit f then FlagReference.writer true true else choose atRoot rootWriter (FlagReference.writer true false))
      w cap (place f) x m (place f) (x+(ScanWriter.bits (flagWord f)).length)
      (deposit m x (ScanWriter.bits (flagWord f))) := by
  cases f with
  | root =>
    have probe := test_run w 0 x cap m
    change FrameStack.Route atRoot w cap (.inl atRoot.start) 0 x m (.inr true) 0 x m at probe
    exact choose_run _ _ _ fit fit probe (write_root w x cap m room)
  | slot pre owner post older =>
    obtain ⟨rfl,active,_⟩ := spec
    have service := piece_run (.ref true older) pre post owner x cap m active room clear
    cases older with
    | true => exact service
    | false =>
      have seen := scan_token pre post owner
      have probe := test_run (pre++(owner::post)) (pre.length+1) x cap m
      rw [seen] at probe
      exact choose_run _ _ _ fit fit probe service

private theorem flag_position (w : Word) (f : SourceFlag) (spec : Spec w f) : place f ≤ w.length+1 := by
  cases f with
  | root => exact Nat.zero_le _
  | slot pre owner post b =>
    obtain ⟨eqn,_,_⟩ := spec
    change pre.length+1 ≤ w.length+1
    rw [eqn,List.length_append]; omega

theorem append_inherited (ss : List Side) (ts : Word) (x cap : Nat) (m : Memory) :
    let w := before ss++ts
    let f := resolve ss ts
    let bs := ScanWriter.bits (flagWord f)
    x+max (before ss).length bs.length+1≤cap →
    Spare m x (before ss).length →
    (∀ j, x≤j → j<x+bs.length → m j=none) →
    Service inheritedWriter w cap ((before ss).length+1) x m (place f) (x+bs.length) (deposit m x bs) := by
  intro w f bs room clean free
  have scanRoom : x+(before ss).length+1 ≤ cap :=
    (Nat.add_le_add_right (Nat.add_le_add_left (le_max_left (before ss).length bs.length) x) 1).trans room
  have writeRoom : x+bs.length+1 ≤ cap :=
    (Nat.add_le_add_right (Nat.add_le_add_left (le_max_right (before ss).length bs.length) x) 1).trans room
  have loc := locate ss ts x cap m clean scanRoom
  have h := resolved_slot ss ts
  have spec : Spec w f := h
  have fit : (before ss).length+1≤w.length+1 := by dsimp [w]; rw [List.length_append]; omega
  have endFit := flag_position w f spec
  have wr := appended_at_owner w f x cap m spec endFit writeRoom free
  exact choose_run _ _ _ fit endFit loc wr
/-- The typed source descent covers every formula constructor and both
operands of every binary connective. The suffix is everything after the
selected formula in the original word. -/
inductive Visit (w : Word) : {n : Nat} → Original.Syntax n → List Side → Word → Prop where
  | top {n : Nat} (a : Original.Syntax n) (src : w=Encoding.encodeFormula a) : Visit w a [] []
  | neg {n : Nat} {a : Original.Syntax n} {ss ts} :
      Visit w (.neg a) ss ts → Visit w a (.underNeg::ss) ts
  | quant {n : Nat} (b : Bool) {a : Original.Syntax (n+1)} {ss ts} :
      Visit w (bindSyntax b a) ss ts → Visit w a (.quant b::ss) ts
  | left {n : Nat} (op : Op) {a b : Original.Syntax n} {ss ts} :
      Visit w (op.apply a b) ss ts → Visit w a (.onLeft op::ss) (Encoding.encodeFormula b++ts)
  | right {n : Nat} (op : Op) {a b : Original.Syntax n} {ss ts} :
      Visit w (op.apply a b) ss ts → Visit w b (.onRight op a::ss) ts

private theorem op_word {n : Nat} (op : Op) (a b : Original.Syntax n) :
    Encoding.encodeFormula (op.apply a b) = op.token :: (Encoding.encodeFormula a ++ Encoding.encodeFormula b) := by
  cases op <;> rfl

private theorem quant_word {n : Nat} (b : Bool) (a : Original.Syntax (n+1)) :
    Encoding.encodeFormula (bindSyntax b a)=binderToken b::Encoding.encodeFormula a := by cases b <;> rfl

theorem visit_split {w : Word} {n : Nat} {a : Original.Syntax n} {ss : List Side} {ts : Word}
    (v : Visit w a ss ts) : w=before ss++(Encoding.encodeFormula a++ts) := by
  induction v with
  | top a src => simpa [before] using src
  | neg v ih => simpa [before,chunk,Encoding.encodeFormula,List.append_assoc] using ih
  | quant b v ih => simpa [before,chunk,quant_word,List.append_assoc] using ih
  | left op v ih => simpa [before,chunk,op_word,List.append_assoc] using ih
  | right op v ih => simpa [before,chunk,op_word,List.append_assoc] using ih

theorem write_at_occurrence {w : Word} {n : Nat} {a : Original.Syntax n} {ss : List Side} {tail : Word}
    (v : Visit w a ss tail) (x cap : Nat) (m : Memory) :
    let ts := Encoding.encodeFormula a++tail
    let f := resolve ss ts
    let bs := ScanWriter.bits (flagWord f)
    x+max (before ss).length bs.length+1≤cap → Spare m x (before ss).length →
    (∀ j, x≤j → j<x+bs.length → m j=none) →
    Service inheritedWriter w cap ((before ss).length+1) x m (place f) (x+bs.length) (deposit m x bs) := by
  rw [visit_split v]
  exact append_inherited ss (Encoding.encodeFormula a++tail) x cap m

theorem emitted_size (w : Word) (f : SourceFlag) (valid : Spec w f) :
    (ScanWriter.bits (flagWord f)).length ≤ 8*w.length+16 := by
  cases f with
  | root => change 12 ≤ 8*w.length+16; omega
  | slot pre owner post older =>
    let j := suffixCount post+(if older then 1 else 0)
    obtain ⟨_,_,l,r,eqn,rank⟩ := valid
    have len := congrArg List.length eqn
    change r.length=j at rank
    simp only [prefixWord,List.length_cons,List.length_append] at len
    have bound := PrefixWriter.scan_length w
    have idx : j≤2*w.length := by omega
    change (ScanWriter.bits (addressWord true j)).length ≤ _
    rw [ScanWriter.bits_length]
    have size : (addressWord true j).length=j+4 := by
      simp [addressWord,index_repeat,List.length_append,List.length_replicate]
    rw [size]; omega

theorem peak_bound (ss : List Side) (ts : Word) (x : Nat) :
    let w := before ss++ts
    let d := (ScanWriter.bits (flagWord (resolve ss ts))).length
    x+max (before ss).length d+1 ≤ x+8*w.length+17 := by
  have out := emitted_size _ _ (resolved_slot ss ts)
  change x+max (before ss).length (ScanWriter.bits (flagWord (resolve ss ts))).length+1 ≤ x+8*(before ss++ts).length+17
  rw [List.length_append] at out ⊢
  omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix.PrenexReduction.Compact.NodeSearch.PrefixWriter.AtomWriter.GeneralShape.GeneralScope.ValidatedPipeline.IndexWriter.OccurrenceRow.SuffixRow.EarlierRow.Physical.VariableHandoff.VariableAppend.RenamedAtom.FlagReference.InheritedFlag
