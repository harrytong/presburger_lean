module

public import PresburgerSearchVariable

/-! Binary addition for term evaluation. A scratch row holds alternating
operand digits, least significant first. Each column keeps its first digit
and replaces its second digit by the sum bit. The right blank ends the pass. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.WordAdder

abbrev Column := Bool × Bool

def unitValue (b : Bool) : Nat := if b then 1 else 0

def sumBit (c a b : Bool) : Bool := (c != a) != b

def nextCarry (c a b : Bool) : Bool := (a && b) || (c && (a || b))

theorem full_digit (c a b : Bool) :
    unitValue (sumBit c a b)+2*unitValue (nextCarry c a b) = unitValue a+unitValue b+unitValue c := by
  cases c <;> cases a <;> cases b <;> decide

def resultRow : Bool → List Column → List Column
  | _, [] => []
  | c, (a,b)::ps => (a,sumBit c a b)::resultRow (nextCarry c a b) ps

def carryOut : Bool → List Column → Bool
  | c, [] => c
  | c, (a,b)::ps => carryOut (nextCarry c a b) ps

def weave : List Column → List Bool
  | [] => []
  | (a,b)::ps => a::b::weave ps

theorem cons_value (b : Bool) (xs : List Bool) :
    SearchCounter.number (b::xs)=2*SearchCounter.number xs+unitValue b := by
  cases b <;> rfl

theorem result_length (ps : List Column) (c : Bool) : (resultRow c ps).length=ps.length := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨a,b⟩; simp only [resultRow,List.length_cons,ih]

theorem left_intact (ps : List Column) (c : Bool) :
    (resultRow c ps).map Prod.fst=ps.map Prod.fst := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨a,b⟩; simp only [resultRow,List.map_cons,ih]

theorem row_value (ps : List Column) (c : Bool) :
    SearchCounter.number ((resultRow c ps).map Prod.snd) + unitValue (carryOut c ps)*2^ps.length =
    SearchCounter.number (ps.map Prod.fst)+SearchCounter.number (ps.map Prod.snd)+unitValue c := by
  induction ps generalizing c with
  | nil => simp [resultRow,carryOut,SearchCounter.number]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    let d := nextCarry c a b
    have col := full_digit c a b
    change unitValue (sumBit c a b)+2*unitValue d=unitValue a+unitValue b+unitValue c at col
    simp only [resultRow,carryOut,List.map_cons,cons_value,List.length_cons,pow_succ]
    calc
      _ = 2*(SearchCounter.number ((resultRow d ps).map Prod.snd)+unitValue (carryOut d ps)*2^ps.length)
            +unitValue (sumBit c a b) := by dsimp only [d]; ring
      _ = _ := by rw [ih d]; omega

abbrev AddState := Fin 6

def readingA (c : Bool) : AddState := if c then 1 else 0
def readingB (c a : Bool) : AddState := if c then (if a then 5 else 4) else (if a then 3 else 2)

def firstDigit (c : Bool) (v : Option Bool) : TapeMachine.Action 6 :=
  match v with
  | none => .halt c
  | some a => .move (readingB c a) v .stay .right

def secondDigit (c a : Bool) (v : Option Bool) : TapeMachine.Action 6 :=
  match v with
  | none => .halt false
  | some b => .move (readingA (nextCarry c a b)) (some (sumBit c a b)) .stay .right

def addCode (q : AddState) (v : Option Bool) : TapeMachine.Action 6 :=
  match q.val with
  | 0 => firstDigit false v
  | 1 => firstDigit true v
  | 2 => secondDigit false false v
  | 3 => secondDigit false true v
  | 4 => secondDigit true false v
  | _ => secondDigit true true v

def adder := device (readingA false) addCode

def writeRow : Memory → Nat → Bool → List Column → Memory
  | m, _, _, [] => m
  | m, x, c, (a,b)::ps =>
    writeRow (SearchCounter.put m (x+1) (some (sumBit c a b))) (x+2) (nextCarry c a b) ps

theorem exterior (ps : List Column) (m : Memory) (x : Nat) (c : Bool) (i : Nat)
    (outside : i < x ∨ x+2*ps.length ≤ i) : writeRow m x c ps i=m i := by
  induction ps generalizing m x c with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [List.length_cons] at outside
    unfold writeRow
    rw [ih _ (x+2) _ (by omega)]
    exact ite_eq_right (show i ≠ x+1 by omega)

theorem next_field (m : Memory) (x : Nat) (v : Option Bool) (ps : List Column)
    (field : SearchCounter.Field m (x+2) (weave ps)) :
    SearchCounter.Field (SearchCounter.put m (x+1) v) (x+2) (weave ps) :=
  SearchCounter.field_agree m _ _ _ (fun i hi => ite_eq_right (show i ≠ x+1 by omega)) field

theorem written_field (ps : List Column) (m : Memory) (x : Nat) (c : Bool)
    (field : SearchCounter.Field m x (weave ps)) :
    SearchCounter.Field (writeRow m x c ps) x (weave (resultRow c ps)) := by
  induction ps generalizing m x c with
  | nil => exact field
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    let d := nextCarry c a b
    let u := SearchCounter.put m (x+1) (some (sumBit c a b))
    have f := next_field m x (some (sumBit c a b)) ps field.2.2
    have left := exterior ps u (x+2) d x (Or.inl (by omega))
    have right := exterior ps u (x+2) d (x+1) (Or.inl (by omega))
    have keep : u x=m x := ite_eq_right (show x ≠ x+1 by omega)
    have wrote : u (x+1)=some (sumBit c a b) := by simp [u,SearchCounter.put]
    exact ⟨left.trans (keep.trans field.1),right.trans wrote,ih u (x+2) d f⟩

/-- The exact peak assumes the current cell was already visited on entry. -/
theorem add_run (w : TapeMachine.Word) (pos : Nat) (fit : pos ≤ w.length+1)
    (ps : List Column) (m : Memory) (x tm pk : Nat) (c : Bool)
    (field : SearchCounter.Field m x (weave ps)) (room : x+1 ≤ pk) :
    travelRun adder w (2*ps.length+1) (atCell (.inl (readingA c)) pos x tm pk m) =
      atCell (.inr (carryOut c ps)) pos (x+2*ps.length) (tm+(2*ps.length+1))
        (max pk (x+2*ps.length+1)) (writeRow m x c ps) := by
  induction ps generalizing m x tm pk c with
  | nil =>
    change TapeMachine.perform w (atCell (.inl (readingA c)) pos x tm pk m) (addCode (readingA c) (m x)) =
      atCell (.inr c) pos x (tm+1) (max pk (x+1)) m
    change m x=none at field
    rw [field,max_eq_left room]; cases c <;> rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    let d := nextCarry c a b
    let u := SearchCounter.put m (x+1) (some (sumBit c a b))
    let high := max pk (x+3)
    have stepA : TapeMachine.tick adder w (atCell (.inl (readingA c)) pos x tm pk m) =
        atCell (.inl (readingB c a)) pos (x+1) (tm+1) (max pk (x+2)) m := by
      change TapeMachine.perform w (atCell (.inl (readingA c)) pos x tm pk m) (addCode (readingA c) (m x)) = _
      have op : addCode (readingA c) (m x)=.move (readingB c a) (m x) .stay .right := by
        rw [field.1]; cases c <;> rfl
      rw [op]
      change atCell (.inl (readingB c a)) (min pos (w.length+1)) (x+1) (tm+1)
        (max pk (x+2)) (SearchCounter.put m x (m x)) = _
      rw [min_eq_left fit,SearchCounter.put_read]
    have stepB : TapeMachine.tick adder w (atCell (.inl (readingB c a)) pos (x+1) (tm+1) (max pk (x+2)) m) =
        atCell (.inl (readingA d)) pos (x+2) (tm+2) high u := by
      have op : addCode (readingB c a) (m (x+1)) =
          .move (readingA d) (some (sumBit c a b)) .stay .right := by
        rw [field.2.1]; cases c <;> cases a <;> rfl
      change TapeMachine.perform w _ (addCode (readingB c a) (m (x+1))) = _
      rw [op]
      change atCell (.inl (readingA d)) (min pos (w.length+1)) (x+2) (tm+2)
        (max (max pk (x+2)) (x+3)) u = _
      rw [min_eq_left fit,max_assoc,max_eq_right (show x+2 ≤ x+3 by omega)]
    have later := ih u (x+2) (tm+2) high d
      (next_field m x (some (sumBit c a b)) ps field.2.2) (le_max_right _ _)
    have split : 2*(ps.length+1)+1=2+(2*ps.length+1) := by omega
    simp only [List.length_cons]
    conv_lhs => rw [split]
    let start := atCell (.inl (readingA c)) pos x tm pk m
    have pair := (travel_two adder w start).trans
      ((congrArg (TapeMachine.tick adder w) stepA).trans stepB)
    have path := (travel_add adder w 2 (2*ps.length+1) start).trans
      ((congrArg (travelRun adder w (2*ps.length+1)) pair).trans later)
    have addr : x+2+2*ps.length=x+2*(ps.length+1) := by omega
    have clock : tm+2+(2*ps.length+1)=tm+(2*(ps.length+1)+1) := by omega
    have peak : max high (x+2*(ps.length+1)+1) = max pk (x+2*(ps.length+1)+1) :=
      (max_assoc pk (x+3) _).trans
        (congrArg (max pk) (max_eq_right (show x+3 ≤ x+2*(ps.length+1)+1 by omega)))
    rw [addr,clock,peak] at path
    exact path

theorem zip_words (xs ys : List Bool) (same : xs.length=ys.length) :
    (xs.zip ys).map Prod.fst=xs ∧ (xs.zip ys).map Prod.snd=ys ∧ (xs.zip ys).length=xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at same
    | cons b ys =>
      obtain ⟨left,right,len⟩ := ih ys (by simpa using same)
      change a::(xs.zip ys).map Prod.fst=a::xs ∧ b::(xs.zip ys).map Prod.snd=b::ys ∧
        (xs.zip ys).length+1=xs.length+1
      rw [left,right,len]; simp

def addWords (c : Bool) (xs ys : List Bool) := (resultRow c (xs.zip ys)).map Prod.snd

theorem fits_add (c : Bool) (xs ys : List Bool) (same : xs.length=ys.length)
    (fits : SearchCounter.number xs+SearchCounter.number ys+unitValue c < 2^xs.length) :
    carryOut c (xs.zip ys)=false ∧ (addWords c xs ys).length=xs.length ∧
      SearchCounter.number (addWords c xs ys)=SearchCounter.number xs+SearchCounter.number ys+unitValue c := by
  obtain ⟨l,r,n⟩ := zip_words xs ys same
  have value := row_value (xs.zip ys) c
  rw [l,r,n] at value
  have noCarry : carryOut c (xs.zip ys)=false := by
    cases e : carryOut c (xs.zip ys) with
    | false => rfl
    | true =>
      have one : unitValue (carryOut c (xs.zip ys))=1 := by rw [e]; rfl
      rw [one,Nat.one_mul] at value
      omega
  have zero : unitValue (carryOut c (xs.zip ys))=0 := by rw [noCarry]; rfl
  rw [zero,Nat.zero_mul,Nat.add_zero] at value
  exact ⟨noCarry,by simp only [addWords,List.length_map,result_length,n],value⟩

/-- For prepared equal-width operands whose sum fits, the halted tape
contains the exact sum. The first operand and the exterior are preserved. -/
theorem prepared_add (w : TapeMachine.Word) (pos x tm pk : Nat) (m : Memory)
    (xs ys : List Bool) (c : Bool) (fit : pos ≤ w.length+1) (room : x+1 ≤ pk)
    (same : xs.length=ys.length) (field : SearchCounter.Field m x (weave (xs.zip ys)))
    (small : SearchCounter.number xs+SearchCounter.number ys+unitValue c < 2^xs.length) :
    ∃ u : Memory, travelRun adder w (2*xs.length+1) (atCell (.inl (readingA c)) pos x tm pk m) =
        atCell (.inr false) pos (x+2*xs.length) (tm+(2*xs.length+1)) (max pk (x+2*xs.length+1)) u ∧
      SearchCounter.Field u x (weave (resultRow c (xs.zip ys))) ∧
      (resultRow c (xs.zip ys)).map Prod.fst=xs ∧
      SearchCounter.number (addWords c xs ys)=SearchCounter.number xs+SearchCounter.number ys+unitValue c ∧
      ∀ i, i < x ∨ x+2*xs.length ≤ i → u i=m i := by
  obtain ⟨l,_,n⟩ := zip_words xs ys same
  obtain ⟨out,_,value⟩ := fits_add c xs ys same small
  have run := add_run w pos fit (xs.zip ys) m x tm pk c field room
  rw [n,out] at run
  exact ⟨_,run,written_field _ _ _ _ field,(left_intact _ _).trans l,value,
    fun i hi => exterior _ _ _ _ i (by simpa only [n] using hi)⟩

/-- Extend an environment word with high zero digits to the scratch width. -/
def extendWord (width : Nat) (xs : List Bool) := xs ++ List.replicate (width-xs.length) false

theorem extend_word (xs : List Bool) (width : Nat) (size : xs.length ≤ width) :
    (extendWord width xs).length=width ∧ SearchCounter.number (extendWord width xs)=SearchCounter.number xs := by
  have same (bs : List Bool) (k : Nat) :
      SearchCounter.number (bs++List.replicate k false)=SearchCounter.number bs := by
    induction bs with
    | nil => simpa only [List.nil_append,SearchCounter.number] using SearchCounter.FieldInit.zeros_value k
    | cons b bs ih => simp only [List.cons_append,cons_value,ih]
  exact ⟨by simp only [extendWord,List.length_append,List.length_replicate]; omega,same _ _⟩

/-- Word-level evaluator. Variable copying and recursive syntax control are
separate physical operations. Successor uses a zero second operand and carry one. -/
def evalWord {n : Nat} (width : Nat) (env : Fin n → List Bool) : Term n → List Bool
  | .zero => List.replicate width false
  | .var i => extendWord width (env i)
  | .succ t => addWords true (evalWord width env t) (List.replicate width false)
  | .add s t => addWords false (evalWord width env s) (evalWord width env t)

theorem eval_word {n : Nat} (width : Nat) (env : Fin n → List Bool) (t : Term n)
    (vars : ∀ i, (env i).length ≤ width)
    (fits : t.eval (fun i => SearchCounter.number (env i)) < 2^width) :
    (evalWord width env t).length=width ∧
    SearchCounter.number (evalWord width env t)=t.eval (fun i => SearchCounter.number (env i)) := by
  let ρ : Env n := fun i => SearchCounter.number (env i)
  induction t with
  | zero => exact ⟨by simp only [evalWord,List.length_replicate],SearchCounter.FieldInit.zeros_value width⟩
  | var i => exact extend_word (env i) width (vars i)
  | succ t ih =>
    change t.eval ρ+1 < 2^width at fits
    obtain ⟨len,value⟩ := ih (by change t.eval ρ < 2^width; omega)
    have sum := fits_add true (evalWord width env t) (List.replicate width false)
      (by simpa only [List.length_replicate] using len)
      (by rw [value,len,SearchCounter.FieldInit.zeros_value]; exact fits)
    exact ⟨sum.2.1.trans len,by
      simpa only [evalWord,Term.eval,value,SearchCounter.FieldInit.zeros_value,Nat.add_zero,unitValue,ite_true]
        using sum.2.2⟩
  | add s t hs ht =>
    change s.eval ρ+t.eval ρ < 2^width at fits
    obtain ⟨ls,vs⟩ := hs (by change s.eval ρ < 2^width; omega)
    obtain ⟨lt,vt⟩ := ht (by change t.eval ρ < 2^width; omega)
    have sum := fits_add false (evalWord width env s) (evalWord width env t) (ls.trans lt.symm)
      (by rw [vs,vt,ls]; exact fits)
    refine ⟨sum.2.1.trans ls,?_⟩
    have total := sum.2.2
    have noCarryIn : unitValue false = 0 := rfl
    rw [vs,vt,noCarryIn,Nat.add_zero] at total
    exact total

theorem length_lt_power (L : Nat) : L < (2:Nat)^L := by
  induction L with
  | zero => decide
  | succ L ih => rw [pow_succ]; omega

theorem term_fits {n : Nat} (t : Term n) (env : Fin n → List Bool) (b L : Nat)
    (vars : ∀ i, (env i).length ≤ b) (len : (Encoding.encodeTerm t).length ≤ L) :
    t.eval (fun i => SearchCounter.number (env i)) < 2^(b+L) := by
  let ρ : Env n := fun i => SearchCounter.number (env i)
  have positive : 0 < (2:Nat)^b := by positivity
  have small (i : Fin n) : ρ i ≤ 2^b-1 := by
    have bound := (SearchCounter.number_lt (env i)).trans_le
      (WitnessProjection.Boundary.Growth.WitnessBits.pow_mono _ _ (vars i))
    change SearchCounter.number (env i) ≤ 2^b-1
    omega
  have h := WitnessBase.term_bound t ρ (2^b-1) small
  rw [show (2:Nat)^b-1+1=2^b by omega] at h
  have terms := (Encoding.termSize_le_length t).trans len
  calc
    t.eval ρ ≤ Encoding.termSize t*2^b := h
    _ < 2^L*2^b := mul_lt_mul_of_pos_right (terms.trans_lt (length_lt_power L)) positive
    _ = 2^(b+L) := by rw [pow_add,Nat.mul_comm]

theorem number_injective (xs ys : List Bool) (len : xs.length=ys.length)
    (value : SearchCounter.number xs=SearchCounter.number ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      have head : a=b := by
        cases a <;> cases b <;> simp only [SearchCounter.number] at value <;> first | rfl | omega
      subst b
      have tail : SearchCounter.number xs=SearchCounter.number ys := by
        cases a <;> simp only [SearchCounter.number] at value <;> omega
      rw [ih ys (by simpa using len) tail]

/-- Original-language equality is decided by comparing words at one
width computed from the longest assignment and the input term lengths. -/
theorem word_equality {n : Nat} (s t : Term n) (env : Fin n → List Bool) (b L : Nat)
    (vars : ∀ i, (env i).length ≤ b) (ls : (Encoding.encodeTerm s).length ≤ L)
    (lt : (Encoding.encodeTerm t).length ≤ L) :
    (evalWord (b+L) env s == evalWord (b+L) env t)=true ↔
      Original.eval (.eq s t) (fun i => SearchCounter.number (env i)) := by
  have wide (i : Fin n) : (env i).length ≤ b+L := (vars i).trans (by omega)
  obtain ⟨hs,vs⟩ := eval_word _ env s wide (term_fits s env b L vars ls)
  obtain ⟨ht,vt⟩ := eval_word _ env t wide (term_fits t env b L vars lt)
  change (evalWord (b+L) env s == evalWord (b+L) env t)=true ↔
    s.eval (fun i => SearchCounter.number (env i))=t.eval (fun i => SearchCounter.number (env i))
  rw [beq_iff_eq]
  constructor
  · intro words
    exact vs.symm.trans ((congrArg SearchCounter.number words).trans vt)
  · intro equal
    exact number_injective _ _ (hs.trans ht.symm) (vs.trans (equal.trans vt.symm))

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.SearchWidth.Binder.SearchStack.BinderReturn.Variable.WordAdder
