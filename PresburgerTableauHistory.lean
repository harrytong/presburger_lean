module

public import PresburgerTableauTransition

/-! A closed history sentence with five existential packed words. Existence at every
checked time and universal testing of all adjacent readings enforce consistency
even when a supplied register word marks several columns in one row. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete

/-- Place a fixed-scope formula above an ambient environment. Its variable numbers
and hence its exact token word are preserved. -/
def keep {a b : Nat} (h : a ≤ b) (i : Fin a) : Term b :=
  .var ⟨i.val,lt_of_lt_of_le i.isLt h⟩

theorem lift_keep {a b : Nat} (h : a ≤ b) :
    PsArithmetic.liftSubst (keep h) = keep (Nat.succ_le_succ h) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem term_keep {a b : Nat} (h : a ≤ b) (t : Term a) :
    Encoding.encodeTerm (PsArithmetic.substTerm (keep h) t) = Encoding.encodeTerm t := by
  induction t with
  | zero => rfl
  | var i => rfl
  | succ t ih => simp only [PsArithmetic.substTerm, Encoding.encodeTerm, ih]
  | add t u iht ihu => simp only [PsArithmetic.substTerm, Encoding.encodeTerm, iht, ihu]

def pad {a b : Nat} (h : a ≤ b) (f : Original.Syntax a) : Original.Syntax b :=
  PsArithmetic.subst (keep h) f

theorem pad_word {a b : Nat} (h : a ≤ b) (f : Original.Syntax a) :
    Encoding.encodeFormula (pad h f) = Encoding.encodeFormula f := by
  unfold pad
  induction f generalizing b with
  | eq t u => simp only [PsArithmetic.subst, Encoding.encodeFormula, term_keep]
  | neg p ih => simp only [PsArithmetic.subst, Encoding.encodeFormula, ih h]
  | conj p q ihp ihq => simp only [PsArithmetic.subst, Encoding.encodeFormula, ihp h, ihq h]
  | disj p q ihp ihq => simp only [PsArithmetic.subst, Encoding.encodeFormula, ihp h, ihq h]
  | imp p q ihp ihq => simp only [PsArithmetic.subst, Encoding.encodeFormula, ihp h, ihq h]
  | iff p q ihp ihq => simp only [PsArithmetic.subst, Encoding.encodeFormula, ihp h, ihq h]
  | ex p ih => simp only [PsArithmetic.subst, Encoding.encodeFormula, lift_keep, ih (Nat.succ_le_succ h)]
  | all p ih => simp only [PsArithmetic.subst, Encoding.encodeFormula, lift_keep, ih (Nat.succ_le_succ h)]

theorem pad_eval {a b : Nat} (h : a ≤ b) (f : Original.Syntax a) (ρ : Env b) :
    Original.eval (pad h f) ρ ↔ Original.eval f (fun i => ρ ⟨i.val,lt_of_lt_of_le i.isLt h⟩) :=
  PsArithmetic.subst_eval _ _ _

def Reads (k : Nat) (h : History) (width lim t : Nat) (x : Snapshot) : Prop :=
  Original.eval (rowTest k 0) (rowEnv emptyEnv x h lim t width width)

def Moves (p : TapeMachine.Program) (w : TapeMachine.Word) (k lim : Nat) (x y : Snapshot) : Prop :=
  Original.eval (PackedTick.formula p w k 0) (args emptyEnv lim x y)

theorem row_pad (k n : Nat) (ρ : Env n) (x : Snapshot) (h : History) (width lim t : Nat) :
    Original.eval (pad (by omega : 14 ≤ n+14) (rowTest k 0)) (rowEnv ρ x h lim t width width) ↔
      Reads k h width lim t x := by
  refine Iff.trans (pad_eval (by omega : 14 ≤ n+14) (rowTest k 0) (rowEnv ρ x h lim t width width)) ?_
  unfold Reads
  have he : (fun i : Fin 14 => (rowEnv ρ x h lim t width width)
      ⟨i.val,by have := i.isLt; omega⟩) = rowEnv emptyEnv x h lim t width width := by
    funext i
    fin_cases i <;> rfl
  rw [he]

theorem tick_pad (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) (ρ : Env n)
    (lim : Nat) (x y : Snapshot) :
    Original.eval (pad (by omega : 11 ≤ n+11) (PackedTick.formula p w k 0)) (args ρ lim x y) ↔
      Moves p w k lim x y := by
  refine Iff.trans (pad_eval (by omega : 11 ≤ n+11) (PackedTick.formula p w k 0) (args ρ lim x y)) ?_
  unfold Moves
  have he : (fun i : Fin 11 => (args ρ lim x y) ⟨i.val,by have := i.isLt; omega⟩) =
      args emptyEnv lim x y := by
    funext i
    fin_cases i <;> rfl
  rw [he]

def Header (p : TapeMachine.Program) (b : Bool) (last t u : Nat) (x : Snapshot)
    (move : Prop) : Prop :=
  (t=0 → x=blankStart p) ∧
  (t=last → x.ctrl=controlCode (q:=p.states) (.inr b)) ∧ (u=t+1 → move)

def Valid (p : TapeMachine.Program) (w : TapeMachine.Word) (b : Bool) (k width lim last : Nat)
    (h : History) : Prop :=
  (∀ t ≤ last, ∃ x, Reads k h width lim t x) ∧
  ∀ t u, t ≤ last → u ≤ last → ∀ x y, Reads k h width lim t x ∧ Reads k h width lim u y →
    Header p b last t u x (Moves p w k lim x y)

def inputEnv {n : Nat} (ρ : Env n) (h : History) (width lim last : Nat) : Env (n+8) :=
  push last (push lim (push width (push h.presence (push h.dataWord
    (push h.regs.ctrl (push h.regs.inputPos (push h.regs.workPos ρ)))))))

def leAt {n : Nat} (i j : Fin n) : Original.Syntax n :=
  Original.less (.var i) (.succ (.var j))

theorem leAt_eval {n : Nat} (i j : Fin n) (ρ : Env n) :
    Original.eval (leAt i j) ρ ↔ ρ i ≤ ρ j := by
  unfold leAt
  rw [Original.less_correct]
  change ρ i < ρ j+1 ↔ _
  omega

def oneRow (k n : Nat) : Original.Syntax (n+14) :=
  bindAt (indexAt 13) <| bindAt (indexAt 13) <| bindAt (indexAt 13) <|
  bindAt (indexAt 13) <| bindAt (indexAt 13) <| bindAt (indexAt 13) <|
  bindAt (indexAt 14) <| bindAt (indexAt 12) <| bindAt (indexAt 15) <|
  bindAt (indexAt 13) <| bindAt (indexAt 13) <| bindAt (indexAt 13) <|
  bindAt (indexAt 13) <| bindAt (indexAt 13) <|
  pad (by omega : 14 ≤ (n+14)+14) (rowTest k 0)

def leftRow (k n : Nat) : Original.Syntax (n+21) :=
  bindAt (indexAt 20) <| bindAt (indexAt 20) <| bindAt (indexAt 20) <|
  bindAt (indexAt 20) <| bindAt (indexAt 20) <| bindAt (indexAt 20) <|
  bindAt (indexAt 21) <| bindAt (indexAt 19) <| bindAt (indexAt 18) <|
  bindAt (indexAt 13) <| bindAt (indexAt 13) <| bindAt (indexAt 13) <|
  bindAt (indexAt 13) <| bindAt (indexAt 13) <|
  pad (by omega : 14 ≤ (n+21)+14) (rowTest k 0)

def rightRow (k n : Nat) : Original.Syntax (n+21) :=
  bindAt (indexAt 20) <| bindAt (indexAt 20) <| bindAt (indexAt 20) <|
  bindAt (indexAt 20) <| bindAt (indexAt 20) <| bindAt (indexAt 20) <|
  bindAt (indexAt 21) <| bindAt (indexAt 18) <| bindAt (indexAt 18) <|
  bindAt (indexAt 14) <| bindAt (indexAt 16) <| bindAt (indexAt 18) <|
  bindAt (indexAt 20) <| bindAt (indexAt 22) <|
  pad (by omega : 14 ≤ (n+21)+14) (rowTest k 0)

def startTest (p : TapeMachine.Program) (n : Nat) : Original.Syntax (n+21) :=
  .conj (.eq (slot 4) (Term.numeral p.start.val))
    (.conj (.eq (slot 3) .zero) (.conj (.conj (.eq (slot 2) .zero) (.eq (slot 1) .zero))
      (.eq (slot 0) (.succ .zero))))

def pairTest (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) (b : Bool) :
    Original.Syntax (n+21) :=
  .imp (.conj (leftRow k n) (rightRow k n))
    (.conj (.imp (.eq (slot 12) .zero) (startTest p n))
      (.conj (.imp (.eq (slot 12) (slot 13)) (.eq (slot 4) (Term.numeral (controlCode (q:=p.states) (.inr b)))))
        (.imp (.eq (slot 11) (.succ (slot 12)))
          (pad (by omega : 11 ≤ (n+10)+11) (PackedTick.formula p w k 0)))))

theorem pair_eval (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) (b : Bool)
    (ρ : Env n) (h : History) (width lim last t u : Nat) (x y : Snapshot) :
    Original.eval (pairTest p w k n b) (args (push u (push t (inputEnv ρ h width lim last))) lim x y) ↔
      (Reads k h width lim t x ∧ Reads k h width lim u y →
        Header p b last t u x (Moves p w k lim x y)) := by
  let e := push u (push t (inputEnv ρ h width lim last))
  let a := args e lim x y
  have hl : Original.eval (leftRow k n) a ↔ Reads k h width lim t x := by
    simp only [leftRow,bindAt_eval]
    exact row_pad k (n+21) a x h width lim t
  have hr : Original.eval (rightRow k n) a ↔ Reads k h width lim u y := by
    simp only [rightRow,bindAt_eval]
    exact row_pad k (n+21) a y h width lim u
  have hs : Original.eval (startTest p n) a ↔ x=blankStart p := by
    simp only [startTest,Original.eval,Term.eval_numeral]
    exact snapshot_eq (blankStart p) x
  change Original.eval (pairTest p w k n b) a ↔ _
  simp only [pairTest,Original.eval,hl,hr,hs,Term.eval_numeral,Header]
  change ((Reads k h width lim t x ∧ Reads k h width lim u y →
    (t=0 → x=blankStart p) ∧ (t=last → x.ctrl=controlCode (q:=p.states) (.inr b)) ∧
    (u=t+1 → Original.eval (pad (by omega : 11 ≤ (n+10)+11) (PackedTick.formula p w k 0)) (args e lim x y))) ↔ _)
  rw [tick_pad p w k (n+10) e lim x y]

def body (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) (b : Bool) :
    Original.Syntax (n+8) :=
  .conj (.all (.imp (leAt (indexAt 0) (indexAt 1)) (exMid (oneRow k n))))
    (.all (.all (.imp (leAt (indexAt 1) (indexAt 2)) (.imp (leAt (indexAt 0) (indexAt 2))
      (bindAt (indexAt 3) (allPairs (pairTest p w k n b)))))))

theorem body_eval (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) (b : Bool)
    (ρ : Env n) (h : History) (width lim last : Nat) :
    Original.eval (body p w k n b) (inputEnv ρ h width lim last) ↔ Valid p w b k width lim last h := by
  let e := inputEnv ρ h width lim last
  have hr (t : Nat) (x : Snapshot) :
      Original.eval (oneRow k n) (midEnv (push t e) x) ↔ Reads k h width lim t x := by
    simp only [oneRow,bindAt_eval]
    exact row_pad k (n+14) _ x h width lim t
  simp only [body,Original.eval,leAt_eval,exMid_eval,bindAt_eval,allPairs_eval]
  change ((∀ t ≤ last, ∃ x, Original.eval (oneRow k n) (midEnv (push t e) x)) ∧
    ∀ t u, t ≤ last → u ≤ last → ∀ x y, Original.eval (pairTest p w k n b)
      (args (push u (push t e)) lim x y)) ↔ _
  have hp (t u : Nat) (x y : Snapshot) := pair_eval p w k n b ρ h width lim last t u x y
  unfold Valid
  constructor
  · rintro ⟨hex,hpair⟩
    refine ⟨?_,?_⟩
    · intro t ht
      obtain ⟨x,hx⟩ := hex t ht
      exact ⟨x,(hr t x).mp hx⟩
    · intro t u ht hu x y
      exact (hp t u x y).mp (hpair t u ht hu x y)
  · rintro ⟨hex,hpair⟩
    refine ⟨?_,?_⟩
    · intro t ht
      obtain ⟨x,hx⟩ := hex t ht
      exact ⟨x,(hr t x).mpr hx⟩
    · intro t u ht hu x y
      exact (hp t u x y).mpr (hpair t u ht hu x y)

/-- Soundness for an arbitrary five-word witness. Every reading of every used row
equals the actual snapshot, which excludes inconsistent multiple readings. -/
theorem forced_rows (p : TapeMachine.Program) (w : TapeMachine.Word) (b : Bool)
    (k width last : Nat) (h : History) (hl : last < width) (hc : width ≤ radix k)
    (ok : Valid p w b k width (2^width) last h) :
    ∀ t ≤ last, ∀ x, Reads k h width (2^width) t x → x=snapshot width (TapeMachine.after p w t) := by
  intro t
  induction t with
  | zero =>
    intro ht x hx
    have hh := ok.2 0 0 ht ht x x ⟨hx,hx⟩
    exact (hh.1 rfl).trans (initial_view p w width).symm
  | succ t ih =>
    intro ht y hy
    have hprev : t ≤ last := by omega
    obtain ⟨x,hx⟩ := ok.1 t hprev
    have hm := (ok.2 t (t+1) hprev ht x y ⟨hx,hy⟩).2.2 rfl
    have he := ih hprev x hx
    rw [he] at hm
    have hh := (heads_le_time p w t).2
    have hh' : (TapeMachine.after p w t).workPos < width := lt_of_le_of_lt hh (by omega)
    exact ((PackedTick.formula_correct p w k width emptyEnv (TapeMachine.after p w t) y hc hh').mp hm).1

theorem unique_reading (p : TapeMachine.Program) (w : TapeMachine.Word) (b : Bool)
    (k width last : Nat) (h : History) (hl : last < width) (hc : width ≤ radix k)
    (ok : Valid p w b k width (2^width) last h) (t : Nat) (ht : t ≤ last) :
    ∃! x, Reads k h width (2^width) t x := by
  obtain ⟨x,hx⟩ := ok.1 t ht
  have hf := forced_rows p w b k width last h hl hc ok t ht
  exact ⟨x,hx,fun y hy => (hf y hy).trans (hf x hx).symm⟩

theorem history_sound (p : TapeMachine.Program) (w : TapeMachine.Word) (b : Bool)
    (k width last : Nat) (h : History) (hl : last < width) (hc : width ≤ radix k)
    (ok : Valid p w b k width (2^width) last h) :
    ∃ time ≤ last, ∃ space ≤ width, TapeMachine.Halts p w b time space := by
  obtain ⟨x,hx⟩ := ok.1 last (Nat.le_refl _)
  have he := forced_rows p w b k width last h hl hc ok last (Nat.le_refl _) x hx
  have ha := (ok.2 last last (Nat.le_refl _) (Nat.le_refl _) x x ⟨hx,hx⟩).2.1 rfl
  rw [he] at ha
  have hterm := (terminal_code (TapeMachine.after p w last).control b).mp ha
  obtain ⟨t,ht,hstop⟩ := TapeMachine.observed_halt p w last b hterm
  have hsp := (TapeMachine.space_time hstop).2
  exact ⟨t,ht,(TapeMachine.after p w last).peak,by omega,hstop⟩

theorem actual_valid (p : TapeMachine.Program) (w : TapeMachine.Word) (b : Bool)
    (k width last : Nat) (hl : last < width) (hc : width ≤ radix k)
    (area : width*width ≤ radix k) (hq : p.states+2 ≤ width)
    (halt : (TapeMachine.after p w last).control=Sum.inr b) :
    Valid p w b k width (2^width) last (encode width width (TapeMachine.after p w)) := by
  let c := TapeMachine.after p w
  let h := encode width width c
  have hr (t : Nat) (ht : t ≤ last) (x : Snapshot) :
      Reads k h width (2^width) t x ↔ x=snapshot width (c t) := by
    have hw : t < width := by omega
    exact row_correct k 0 width width t emptyEnv c x area hc hw (registers_inside p w width t hq hw)
  constructor
  · intro t ht
    exact ⟨_,(hr t ht _).mpr rfl⟩
  · intro t u ht hu x y hh
    obtain rfl := (hr t ht x).mp hh.1
    obtain rfl := (hr u hu y).mp hh.2
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      exact initial_view p w width
    · intro he
      subst t
      exact (terminal_code _ b).mpr halt
    · rintro rfl
      have hw := heads_le_time p w t
      have hw' := heads_le_time p w (t+1)
      have h0 : (c t).workPos < width := lt_of_le_of_lt hw.2 (by omega)
      have h1 : (c (t+1)).workPos < width := lt_of_le_of_lt hw'.2 (by omega)
      exact (PackedTick.formula_correct p w k width emptyEnv (c t) _ hc h0).mpr ⟨rfl,h1⟩

/-- A width is B exactly when its strict initial segment is the short-product range. -/
def dimension (k n : Nat) : Original.Syntax (n+1) :=
  .all (.iff (Original.less (slot 0) (slot 1)) (inRange k (n+1)))

theorem dimension_eval (k n : Nat) (ρ : Env n) (width : Nat) :
    Original.eval (dimension k n) (push width ρ) ↔ width=radix k := by
  simp only [dimension,Original.eval,Original.less_correct,range_correct]
  change (∀ j : Nat, j < width ↔ j < radix k) ↔ width=radix k
  constructor
  · intro h
    have hl := h width
    have hr := h (radix k)
    omega
  · rintro rfl
    exact fun _ => Iff.rfl

def closeWords {n : Nat} (f : Original.Syntax (n+8)) : Original.Syntax n :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex f)))))))

theorem closeWords_eval {n : Nat} (f : Original.Syntax (n+8)) (ρ : Env n) :
    Original.eval (closeWords f) ρ ↔
      ∃ (h : History) (width lim last : Nat), Original.eval f (inputEnv ρ h width lim last) := by
  constructor
  · rintro ⟨hw,hi,hc,d,p,width,lim,last,ok⟩
    exact ⟨⟨⟨hc,hi,hw⟩,p,d⟩,width,lim,last,ok⟩
  · rintro ⟨h,width,lim,last,ok⟩
    exact ⟨h.regs.workPos,h.regs.inputPos,h.regs.ctrl,h.dataWord,h.presence,width,lim,last,ok⟩

def historySentence (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) (b : Bool) :
    Original.Syntax 0 :=
  closeWords (.conj (bindAt (indexAt 2) (dimension k 8))
    (.conj (bindAt (indexAt 1) (maskLimit k 8))
      (.conj (Original.less (slot 0) (slot 2)) (body p w (k+1) 0 b))))

theorem closed_eval (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) (b : Bool) :
    Original.eval (historySentence p w k b) emptyEnv ↔
      ∃ (h : History) (last : Nat), last < radix k ∧
        Valid p w b (k+1) (radix k) (2^(radix k)) last h := by
  simp only [historySentence,closeWords_eval,Original.eval,bindAt_eval,dimension_eval,maskLimit_correct,
    Original.less_correct,body_eval]
  change (∃ (h : History) (width lim last : Nat), width=radix k ∧ lim=2^(radix k) ∧
    last<width ∧ Valid p w b (k+1) width lim last h) ↔ _
  constructor
  · rintro ⟨h,width,lim,last,rfl,rfl,ht,hv⟩
    exact ⟨h,last,ht,hv⟩
  · rintro ⟨h,last,ht,hv⟩
    exact ⟨h,_,_,last,rfl,rfl,ht,hv⟩

theorem history_correct (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) (b : Bool)
    (hq : p.states+2 ≤ radix k) :
    Original.eval (historySentence p w k b) emptyEnv ↔
      ∃ t < radix k, ∃ s ≤ radix k, TapeMachine.Halts p w b t s := by
  have fit : radix k * radix k ≤ radix (k+1) := (radix_step k).symm.le
  have hc : radix k ≤ radix (k+1) := by
    calc radix k = radix k*1 := (Nat.mul_one _).symm
         _ ≤ radix k*radix k := Nat.mul_le_mul_left _ (radix_positive k)
         _ ≤ radix (k+1) := fit
  rw [closed_eval]
  constructor
  · rintro ⟨h,last,hl,hv⟩
    obtain ⟨t,ht,s,hs,hstop⟩ := history_sound p w b (k+1) (radix k) last h hl hc hv
    exact ⟨t,lt_of_le_of_lt ht hl,s,hs,hstop⟩
  · rintro ⟨t,ht,s,_,stop⟩
    exact ⟨_,t,ht,actual_valid p w b (k+1) (radix k) t ht hc fit hq stop.1⟩

theorem oneRow_length (k n : Nat) :
    (Encoding.encodeFormula (oneRow k n)).length = 44387*k+106482+296 := by
  simp only [oneRow,bindAt_length,indexAt,pad_word,row_length]

theorem leftRow_length (k n : Nat) :
    (Encoding.encodeFormula (leftRow k n)).length = 44387*k+106482+355 := by
  simp only [leftRow,bindAt_length,indexAt,pad_word,row_length]

theorem rightRow_length (k n : Nat) :
    (Encoding.encodeFormula (rightRow k n)).length = 44387*k+106482+379 := by
  simp only [rightRow,bindAt_length,indexAt,pad_word,row_length]

theorem pair_length (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) (b : Bool) :
    (Encoding.encodeFormula (pairTest p w k n b)).length =
      (Encoding.encodeFormula (PackedTick.formula p w k 0)).length +
      2*(44387*k+106482)+859+p.start.val+controlCode (q:=p.states) (.inr b) := by
  simp only [pairTest,startTest,Encoding.encodeFormula,pad_word,Encoding.encodeTerm,
    leftRow_length,rightRow_length,slot,TapeMachine.index_length,numeral_tokens,
    List.length_cons,List.length_append,List.length_nil]
  omega

theorem leAt_length {n : Nat} (i j : Fin n) :
    (Encoding.encodeFormula (leAt i j)).length = i.val+j.val+13 := by
  simp [leAt,Original.less,Original.liftTerm,Term.rename,Encoding.encodeFormula,Encoding.encodeTerm,
    TapeMachine.index_length,Fin.val_succ,List.length_append]
  omega

theorem body_length (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) (b : Bool) :
    (Encoding.encodeFormula (body p w k n b)).length =
      (Encoding.encodeFormula (PackedTick.formula p w k 0)).length +
      3*(44387*k+106482)+1233+p.start.val+controlCode (q:=p.states) (.inr b) := by
  simp only [body,exMid,allPairs,Encoding.encodeFormula,bindAt_length,indexAt,leAt_length,
    oneRow_length,pair_length,List.length_cons,List.length_append]
  omega

theorem dimension_length (k n : Nat) :
    (Encoding.encodeFormula (dimension k n)).length=235*k+66 := by
  have hmod : 2 % (n + 1 + 1 + 1) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [dimension,Original.less,Original.liftTerm,Term.rename,Encoding.encodeFormula,Encoding.encodeTerm,
    slot,TapeMachine.index_length,range_length,List.length_append]
  omega

theorem sentence_overhead (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) (b : Bool) :
    (Encoding.encodeFormula (historySentence p w k b)).length =
      (Encoding.encodeFormula (body p w (k+1) 0 b)).length + (3095*k+7034) := by
  simp [historySentence,closeWords,Encoding.encodeFormula,bindAt_length,dimension_length,
    maskLimit_length,indexAt,Original.less,Original.liftTerm,Term.rename,slot,Encoding.encodeTerm,
    TapeMachine.index_length,List.length_append]
  omega

theorem input_bound (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) (b : Bool) :
    TapeMachine.model.length (Original.toCore (historySentence p w k b)) ≤
      tickBudget p w (k+1) + 3*(44387*(k+1)+106482)+1233+
        p.start.val+controlCode (q:=p.states) (.inr b)+(3095*k+7034) := by
  rw [TapeMachine.original_length,sentence_overhead,body_length]
  have ht : (Encoding.encodeFormula (PackedTick.formula p w (k+1) 0)).length ≤ tickBudget p w (k+1) :=
    PackedTick.formula_bound p w (k+1) 0
  omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete
