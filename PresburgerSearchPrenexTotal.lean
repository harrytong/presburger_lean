module

public import PresburgerSearchPrenexScope

/-! Decide closed prenex sentences including those with no binders. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix

/-- The extra binder is inaccessible. Every forbidden token in a bare
matrix is presented as indexStep, while var can never be presented. -/
def mask : Encoding.Token → Encoding.Token
  | .var | .ex | .all => .indexStep
  | t => t

def needsPrefix (w : TapeMachine.Word) : Bool :=
  match w with
  | [] => true
  | t::_ => !(binderBit t)

def viewWord (pad : Bool) (w : TapeMachine.Word) : TapeMachine.Word :=
  if pad then .ex :: w.map mask else w

def paddedLength (w : TapeMachine.Word) := (viewWord (needsPrefix w) w).length

abbrev ModeTag := Fin 3

/-- State 0 advances to the first physical token. State 1 selects the
operand machine's input view and restores the physical left endmarker. -/
def bank (p : TapeMachine.Program) (q : Fin p.states) (mode : ModeTag) : Fin (2+3*p.states) :=
  ⟨2+3*q.val+mode.val,by have a := q.isLt; have b := mode.isLt; omega⟩

def address (pad : Bool) (i : Nat) := if pad then i-1 else i

def tagAt (pad : Bool) (i : Nat) : ModeTag :=
  if pad then (if i=0 then 1 else 2) else 0

def tailSymbol : TapeMachine.InputSymbol → TapeMachine.InputSymbol
  | .leftEnd => .token .ex
  | .token t => .token (mask t)
  | .rightEnd => .rightEnd

def symbol (mode : ModeTag) (sym : TapeMachine.InputSymbol) :=
  if mode=0 then sym else if mode=1 then .leftEnd else tailSymbol sym

def nextTag (mode : ModeTag) (sym : TapeMachine.InputSymbol) (di : TapeMachine.Motion) : ModeTag :=
  if mode=0 then 0 else if mode=1 then (if di=.right then 2 else 1)
  else if sym=.leftEnd ∧ di=.left then 1 else 2

def physicalMotion (mode : ModeTag) (di : TapeMachine.Motion) : TapeMachine.Motion :=
  if mode=1 then .stay else di

def act (p : TapeMachine.Program) (mode : ModeTag) (sym : TapeMachine.InputSymbol) :
    TapeMachine.Action p.states → TapeMachine.Action (2+3*p.states)
  | .halt b => .halt b
  | .move q v di dw => .move (bank p q (nextTag mode sym di)) v (physicalMotion mode di) dw

def adapter (p : TapeMachine.Program) : TapeMachine.Program where
  states := 2+3*p.states
  start := ⟨0,by omega⟩
  transition s sym v :=
    if h : s.val < 2 then
      if s.val=0 then .move ⟨1,by omega⟩ v .right .stay
      else .move (bank p p.start (if isBinder sym then 0 else 1)) v .left .stay
    else
      let q : Fin p.states := ⟨(s.val-2)/3,by have a := s.isLt; omega⟩
      let mode : ModeTag := ⟨(s.val-2)%3,Nat.mod_lt _ (by decide)⟩
      act p mode sym (p.transition q (symbol mode sym) v)

theorem bank_rule (p : TapeMachine.Program) (q : Fin p.states) (mode : ModeTag)
    (sym : TapeMachine.InputSymbol) (v : Option Bool) :
    (adapter p).transition (bank p q mode) sym v =
      act p mode sym (p.transition q (symbol mode sym) v) := by
  have far : ¬ (bank p q mode).val < 2 := by change ¬ 2+3*q.val+mode.val < 2; omega
  let k := (bank p q mode).val-2
  have val : k=3*q.val+mode.val := by dsimp [k,bank]; omega
  have back : k/3=q.val := by have b := mode.isLt; omega
  have phase : k%3=mode.val := by have b := mode.isLt; omega
  let u : Fin p.states := ⟨k/3,by rw [back]; exact q.isLt⟩
  let vmode : ModeTag := ⟨k%3,Nat.mod_lt _ (by decide)⟩
  have uq : u=q := Fin.ext back
  have vm : vmode=mode := Fin.ext phase
  unfold adapter
  dsimp only
  rw [dite_eq_right far]
  change act p vmode sym (p.transition u (symbol vmode sym) v)=_
  rw [uq,vm]

theorem mask_lookup (w : TapeMachine.Word) (j : Nat) :
    (w.map mask)[j]? = (w[j]?).map mask := by
  induction w generalizing j with
  | nil => cases j <;> rfl
  | cons t ts ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

theorem symbol_read (pad : Bool) (w : TapeMachine.Word) (i : Nat) :
    symbol (tagAt pad i) (TapeMachine.scanInput w (address pad i)) =
      TapeMachine.scanInput (viewWord pad w) i := by
  cases pad with
  | false => rfl
  | true =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ j =>
        change tailSymbol (TapeMachine.scanInput w (j+1)) = TapeMachine.scanInput (w.map mask) (j+1)
        rw [TapeMachine.scanInput_succ w j, TapeMachine.scanInput_succ (w.map mask) j, mask_lookup]
        cases w[j]? <;> rfl

theorem geometry (pad : Bool) (w : TapeMachine.Word) (i : Nat) (di : TapeMachine.Motion) :
    let j := min (TapeMachine.shift i di) ((viewWord pad w).length+1)
    let mode := tagAt pad i
    let sym := TapeMachine.scanInput w (address pad i)
    nextTag mode sym di=tagAt pad j ∧
      min (TapeMachine.shift (address pad i) (physicalMotion mode di)) (w.length+1)=address pad j := by
  have m10 : (1 : ModeTag) ≠ 0 := by decide
  have m20 : (2 : ModeTag) ≠ 0 := by decide
  have m21 : (2 : ModeTag) ≠ 1 := by decide
  cases pad with
  | false => exact ⟨rfl,rfl⟩
  | true =>
    cases i with
    | zero =>
      cases di <;> simp [viewWord,tagAt,address,nextTag,physicalMotion,TapeMachine.shift,m10]
    | succ i =>
      cases i with
      | zero =>
        cases di <;> simp [viewWord,tagAt,address,nextTag,physicalMotion,TapeMachine.shift,
          TapeMachine.scanInput,m20,m21]
      | succ i =>
        let j := min (TapeMachine.shift (i+2) di) ((viewWord true w).length+1)
        have nonzero : j ≠ 0 := by
          dsimp only [j]
          cases di <;> simp only [TapeMachine.shift] <;> omega
        have tag : tagAt true j=2 := ite_eq_right nonzero
        constructor
        · change nextTag 2 (TapeMachine.scanInput w (i+1)) di=tagAt true j
          rw [tag]
          have far := succ_symbol w i
          cases di <;> simp [nextTag,far,m20,m21]
        · change min (TapeMachine.shift (i+1) di) (w.length+1) =
            min (TapeMachine.shift (i+2) di) (((w.map mask).length+1)+1)-1
          rw [List.length_map]
          cases di <;> simp only [TapeMachine.shift] <;> omega

def project (p : TapeMachine.Program) (pad : Bool) (c : TapeMachine.Config p.states) :
    TapeMachine.Config (adapter p).states :=
  atCell (c.control.map (fun q => bank p q (tagAt pad c.inputPos)) id) (address pad c.inputPos)
    c.workPos (2+c.clock) c.peak c.tape

theorem tick_project (p : TapeMachine.Program) (pad : Bool) (w : TapeMachine.Word)
    (c : TapeMachine.Config p.states) :
    TapeMachine.tick (adapter p) w (project p pad c) =
      project p pad (TapeMachine.tick p (viewWord pad w) c) := by
  rcases c with ⟨ctl,i,x,m,t,h⟩
  cases ctl with
  | inr b => rfl
  | inl q =>
    let mode := tagAt pad i
    let sym := TapeMachine.scanInput w (address pad i)
    let c := atCell (.inl q) i x t h m
    change TapeMachine.perform w (project p pad c) ((adapter p).transition (bank p q mode) sym (m x)) =
      project p pad (TapeMachine.perform (viewWord pad w) c
        (p.transition q (TapeMachine.scanInput (viewWord pad w) i) (m x)))
    rw [bank_rule,show symbol mode sym = _ from symbol_read pad w i]
    cases p.transition q (TapeMachine.scanInput (viewWord pad w) i) (m x) with
    | halt b => rfl
    | move r v di dw =>
      obtain ⟨tag,head⟩ := geometry pad w i di
      change atCell (.inl (bank p r (nextTag mode sym di)))
          (min (TapeMachine.shift (address pad i) (physicalMotion mode di)) (w.length+1))
          _ _ _ _ = atCell (.inl (bank p r (tagAt pad (min (TapeMachine.shift i di) ((viewWord pad w).length+1)))))
            (address pad (min (TapeMachine.shift i di) ((viewWord pad w).length+1))) _ _ _ _
      dsimp only [mode,sym]
      rw [tag,head]
      simp only [project, c, atCell, TapeMachine.perform, Nat.add_assoc]

theorem select_view (p : TapeMachine.Program) (w : TapeMachine.Word) :
    TapeMachine.after (adapter p) w 2=project p (needsPrefix w) (TapeMachine.initial p) := by
  have first : isBinder (TapeMachine.scanInput w 1)= !(needsPrefix w) := by
    cases w with
    | nil => rfl
    | cons tok ts => cases tok <;> rfl
  have atOne : TapeMachine.after (adapter p) w 1 =
      atCell (.inl (⟨1,by omega⟩ : Fin (2+3*p.states))) 1 0 1 1 blank := by
    let q : Fin (2+3*p.states) := ⟨1,by omega⟩
    let cell (i : Nat) (m : Memory) := atCell (n:=(adapter p).states) (.inl q) i 0 1 1 m
    have head : min 1 (w.length+1) = 1 := min_eq_left (by omega)
    have tape := SearchCounter.put_read blank 0
    change cell (min 1 (w.length+1)) (SearchCounter.put blank 0 (blank 0)) = cell 1 blank
    exact (congrArg (fun i => cell i (SearchCounter.put blank 0 (blank 0))) head).trans
      (congrArg (cell 1) tape)
  change TapeMachine.tick (adapter p) w (TapeMachine.after (adapter p) w 1)=_
  rw [atOne]
  change TapeMachine.perform w _ (.move (bank p p.start (if isBinder (TapeMachine.scanInput w 1) then 0 else 1))
    (blank 0) .left .stay)=_
  rw [first]
  change atCell (.inl (bank p p.start (if !(needsPrefix w) then 0 else 1))) (min 0 (w.length+1)) 0 2 1
    (SearchCounter.put blank 0 (blank 0))=_
  rw [SearchCounter.put_read,min_eq_left (Nat.zero_le _)]
  cases needsPrefix w <;> rfl

theorem simulation (p : TapeMachine.Program) (w : TapeMachine.Word) (t : Nat) :
    TapeMachine.after (adapter p) w (2+t)=
      project p (needsPrefix w) (TapeMachine.after p (viewWord (needsPrefix w) w) t) := by
  induction t with
  | zero => exact select_view p w
  | succ t ih =>
    change TapeMachine.tick (adapter p) w (TapeMachine.after (adapter p) w (2+t))=_
    rw [ih,tick_project]; rfl

theorem simulate_halt (p : TapeMachine.Program) (w : TapeMachine.Word) (b : Bool) (t h : Nat)
    (run : TapeMachine.Halts p (viewWord (needsPrefix w) w) b t h) :
    TapeMachine.Halts (adapter p) w b (2+t) h := by
  obtain ⟨ctl,clock,peak⟩ := run
  let pad := needsPrefix w
  let last := TapeMachine.after p (viewWord pad w) t
  have finish := simulation p w t
  have terminal (c : TapeMachine.Config p.states) (hc : c.control = .inr b) :
      (project p pad c).control = .inr b := by
    rcases c with ⟨state,i,x,m,tm,pk⟩
    obtain rfl : state = Sum.inr b := hc
    rfl
  refine ⟨?_,?_,?_⟩
  · exact (congrArg TapeMachine.Config.control finish).trans (terminal last ctl)
  · exact (congrArg TapeMachine.Config.clock finish).trans (congrArg (fun n : Nat => 2+n) clock)
  · exact (congrArg TapeMachine.Config.peak finish).trans peak

def GoodWord (w : TapeMachine.Word) : Prop :=
  ∀ tok ∈ w, mask tok=tok ∧ tok ≠ .indexStep

theorem good_cons (tok : Encoding.Token) (w : TapeMachine.Word) :
    GoodWord (tok::w) ↔ (mask tok=tok ∧ tok ≠ .indexStep) ∧ GoodWord w := by
  simp [GoodWord]

theorem good_append (u v : TapeMachine.Word) :
    GoodWord (u++v) ↔ GoodWord u ∧ GoodWord v := by
  constructor
  · intro h
    exact ⟨fun t ht => h t (List.mem_append.mpr (Or.inl ht)), fun t ht => h t (List.mem_append.mpr (Or.inr ht))⟩
  · rintro ⟨hu,hv⟩ t ht
    rcases List.mem_append.mp ht with ha | hb
    · exact hu t ha
    · exact hv t hb

theorem good_term (a : Term 0) : GoodWord (Encoding.encodeTerm a) := by
  induction a with
  | zero => simp [Encoding.encodeTerm,GoodWord,mask]
  | var i => exact Fin.elim0 i
  | succ a ih => exact (good_cons .succ _).mpr ⟨by decide,ih⟩
  | add a b ha hb => exact (good_cons .add _).mpr ⟨by decide,(good_append _ _).mpr ⟨ha,hb⟩⟩

theorem good_matrix (a : Tree 0) : GoodWord (tokens a) := by
  induction a with
  | atom a b => exact (good_cons .eq _).mpr ⟨by decide,(good_append _ _).mpr ⟨good_term a,good_term b⟩⟩
  | neg a ih => exact (good_cons .neg _).mpr ⟨by decide,ih⟩
  | binary op a b ha hb =>
    exact (good_cons op.token _).mpr ⟨by cases op <;> decide,(good_append _ _).mpr ⟨ha,hb⟩⟩

theorem good_fixed (w : TapeMachine.Word) (clean : GoodWord w) : w.map mask=w := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨⟨head,_⟩,tail⟩ := (good_cons _ _).mp clean
    simp only [List.map_cons,head,ih tail]

theorem good_preimage (w : TapeMachine.Word) (clean : GoodWord (w.map mask)) : w.map mask=w := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨⟨_,ok⟩,tail⟩ := (good_cons _ _).mp clean
    have head : mask t=t := by cases t <;> first | rfl | exact False.elim (ok rfl)
    simp only [List.map_cons,head,ih tail]

theorem masked_no_var (w : TapeMachine.Word) : Encoding.Token.var ∉ w.map mask := by
  intro hit
  obtain ⟨tok,_,eqn⟩ := List.mem_map.mp hit
  cases tok <;> cases eqn

theorem masked_no_binder (w : TapeMachine.Word) (want : Bool) : binderToken want ∉ w.map mask := by
  intro hit
  obtain ⟨tok,_,eqn⟩ := List.mem_map.mp hit
  cases want <;> cases tok <;> cases eqn

/-- Change the ambient arity. The variable branch is unreachable under the
hypotheses of the transport lemmas below. -/
def reterm {n : Nat} (m : Nat) : Term n → Term m
  | .zero | .var _ => .zero
  | .succ a => .succ (reterm m a)
  | .add a b => .add (reterm m a) (reterm m b)

def retree {n : Nat} (m : Nat) : Tree n → Tree m
  | .atom a b => .atom (reterm m a) (reterm m b)
  | .neg a => .neg (retree m a)
  | .binary op a b => .binary op (retree m a) (retree m b)

theorem term_transport {n : Nat} (m : Nat) (a : Term n) (absent : Encoding.Token.var ∉ Encoding.encodeTerm a)
    (e : Env n) (f : Env m) :
    Encoding.encodeTerm (reterm m a)=Encoding.encodeTerm a ∧ (reterm m a).eval f=a.eval e := by
  induction a with
  | zero => exact ⟨rfl,rfl⟩
  | var i => exact False.elim (absent (by simp [Encoding.encodeTerm]))
  | succ a ih =>
    obtain ⟨word,value⟩ := ih (fun hit => absent (List.mem_cons_of_mem _ hit))
    simp [reterm,Encoding.encodeTerm,Term.eval,word,value]
  | add a b ha hb =>
    obtain ⟨wa,va⟩ := ha (fun hit => absent (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hit))))
    obtain ⟨wb,vb⟩ := hb (fun hit => absent (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hit))))
    simp [reterm,Encoding.encodeTerm,Term.eval,wa,wb,va,vb]

theorem tree_transport {n : Nat} (m : Nat) (a : Tree n) (absent : Encoding.Token.var ∉ tokens a)
    (e : Env n) (f : Env m) :
    tokens (retree m a)=tokens a ∧ value f (retree m a)=value e a := by
  induction a with
  | atom a b =>
    obtain ⟨wa,va⟩ := term_transport m a (fun hit => absent (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hit)))) e f
    obtain ⟨wb,vb⟩ := term_transport m b (fun hit => absent (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hit)))) e f
    simp [retree,tokens,Encoding.encodeFormula,value,wa,wb,va,vb]
  | neg a ih =>
    obtain ⟨word,eqn⟩ := ih (fun hit => absent (List.mem_cons_of_mem _ hit))
    simp [retree,tokens,value,word,eqn]
  | binary op a b ha hb =>
    obtain ⟨wa,va⟩ := ha (fun hit => absent (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hit))))
    obtain ⟨wb,vb⟩ := hb (fun hit => absent (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hit))))
    simp [retree,tokens,value,wa,wb,va,vb]

def PrefixTrue (w : TapeMachine.Word) : Prop :=
  ∃ (b : Bool) (r : Nat) (s : Suffix r 1),
    w=Encoding.encodeFormula (bindSyntax b (syntaxOf s)) ∧ Original.eval (bindSyntax b (syntaxOf s)) emptyEnv

def MatrixTrue (w : TapeMachine.Word) : Prop :=
  ∃ a : Tree 0, w=tokens a ∧ Original.eval (original a) emptyEnv

theorem virtual_truth (w : TapeMachine.Word) : PrefixTrue (viewWord true w) ↔ MatrixTrue w := by
  constructor
  · rintro ⟨b,r,s,word,truth⟩
    rw [encoded_input] at word
    change Encoding.Token.ex :: w.map mask = binderToken b :: stream s at word
    have head := (List.cons.inj word).1
    have tail := (List.cons.inj word).2
    have hb : b=true := by cases b <;> first | rfl | cases head
    subst b
    cases s with
    | more want rest =>
      exact False.elim (masked_no_binder w want (by rw [tail]; simp [stream]))
    | matrix a =>
      change w.map mask=tokens a at tail
      have absent : Encoding.Token.var ∉ tokens a := by rw [← tail]; exact masked_no_var w
      change ∃ x, Original.eval (original a) (push x emptyEnv) at truth
      obtain ⟨x,hx⟩ := truth
      obtain ⟨same,val⟩ := tree_transport 0 a absent (push x emptyEnv) emptyEnv
      have clean : GoodWord (w.map mask) := by rw [tail,← same]; exact good_matrix _
      have fixed := good_preimage w clean
      refine ⟨retree 0 a,fixed.symm.trans (tail.trans same.symm), (value_correct _ _).mp ?_⟩
      rw [val]
      exact (value_correct _ _).mpr hx
  · rintro ⟨a,rfl,truth⟩
    have clean := good_matrix a
    have absent : Encoding.Token.var ∉ tokens a := by
      intro hit
      have bad := (clean .var hit).1
      cases bad
    obtain ⟨same,val⟩ := tree_transport 1 a absent emptyEnv (push 0 emptyEnv)
    refine ⟨true,0,.matrix (retree 1 a),?_,?_⟩
    · rw [encoded_input]
      change Encoding.Token.ex :: (tokens a).map mask = Encoding.Token.ex :: tokens (retree 1 a)
      rw [good_fixed _ clean,same]
    · change ∃ x, Original.eval (original (retree 1 a)) (push x emptyEnv)
      refine ⟨0,(value_correct _ _).mp ?_⟩
      rw [val]
      exact (value_correct _ _).mpr truth

theorem prefix_mode {w : TapeMachine.Word} (h : PrefixTrue w) : needsPrefix w=false := by
  obtain ⟨b,r,s,word,_⟩ := h
  rw [word,encoded_input]
  cases b <;> rfl

theorem matrix_mode {w : TapeMachine.Word} (h : MatrixTrue w) : needsPrefix w=true := by
  obtain ⟨a,rfl,_⟩ := h
  cases a with
  | atom a b => rfl
  | neg a => rfl
  | binary op a b => cases op <;> rfl

theorem view_truth (w : TapeMachine.Word) :
    PrefixTrue (viewWord (needsPrefix w) w) ↔ PrefixTrue w ∨ MatrixTrue w := by
  cases h : needsPrefix w with
  | false =>
    change PrefixTrue w ↔ _
    constructor
    · exact Or.inl
    · rintro (hp | hm)
      · exact hp
      · exact False.elim (by have ht := matrix_mode hm; simp [h] at ht)
  | true =>
    rw [virtual_truth]
    constructor
    · exact Or.inr
    · rintro (hp | hm)
      · exact False.elim (by have hf := prefix_mode hp; simp [h] at hf)
      · exact hm

def machine := adapter (validated prenexMachine)

def budget (n : Nat) := 5*2^(2^(2*n+8))+3*n+4

theorem length_cases (w : TapeMachine.Word) :
    paddedLength w = if needsPrefix w then w.length+1 else w.length := by
  cases h : needsPrefix w <;> simp [paddedLength,viewWord,h]

/-- A single total program for all closed prenex sentences including matrices
with an empty prefix. The two selection ticks leave the work tape blank. -/
theorem decide_prenex (w : TapeMachine.Word) :
    ∃ time peak ans, TapeMachine.Halts machine w ans time peak ∧ peak ≤ budget (paddedLength w) ∧
      (ans=true ↔ PrefixTrue w ∨ MatrixTrue w) := by
  obtain ⟨t,h,b,run,lim,truth⟩ := decide_fragment (viewWord (needsPrefix w) w)
  exact ⟨2+t,h,b,simulate_halt _ w b t h run,lim,truth.trans (view_truth w)⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.FieldAccess.Fetch.Operand.Successor.GroundSum.OpenSum.VariablePair.SumReturn.LiveAccumulator.OpenTerm.TermMarker.AtomicEquality.BooleanControl.FrameStack.ArithmeticLeaf.MatrixSearch.NestedMatrix.QuantifierPrefix.UniformPrefix.GeometricLayout.RootHandoff.PrenexShape.PrenexScope.EmptyPrefix
