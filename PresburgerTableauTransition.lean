module

public import PresburgerTableauConfiguration

/-! Check an adjacent pair in an encoded history. The row readers are applied
to arbitrary candidate configuration sequences. The transition test reuses the
finite-control tick, including its work-segment guard and terminal convention. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition

def plane (rows width : Nat) (g : Nat → Nat → Bool) : Nat :=
  pack (rows*width) (flatten width g)

theorem recover (len word : Nat) (f : Nat → Bool) (hw : word < 2^len)
    (h : ∀ i < len, word/2^i%2=1 ↔ f i=true) : word=pack len f := by
  induction len generalizing word f with
  | zero => change word < 1 at hw; change word=0; omega
  | succ n ih =>
    rw [pow_succ] at hw
    have hh : word/2 < 2^n := by omega
    have hs : word/2 = pack n (fun i => f (i+1)) := by
      apply ih _ _ hh
      intro i hi
      have he : 2 * (2:Nat)^i = 2^(i+1) := by rw [pow_succ,Nat.mul_comm]
      rw [Nat.div_div_eq_div_mul,he]
      exact h (i+1) (Nat.succ_lt_succ hi)
    have hz := h 0 (Nat.zero_lt_succ n)
    simp only [pow_zero,Nat.div_one] at hz
    have digit : word%2 = (if f 0 then 1 else 0 : Nat) := by
      cases hb : f 0 <;> simp [hb] at hz ⊢ <;> omega
    change word=(if f 0 then 1 else 0)+2*pack n (fun i => f (i+1))
    rw [← hs,← digit]
    omega

theorem indexed_value (k n width : Nat) (ρ : Env n) (i word : Nat)
    (fit : width ≤ radix k) (hi : i < width) (hw : word < 2^width) :
    Original.eval (indexedBit k n) (push i (push word ρ)) ↔ word/2^i%2=1 := by
  have hc := lt_of_lt_of_le hi fit
  have lim := (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) fit).trans (limit_le_modulus k)
  have hm := Nat.pow_lt_pow_right (by decide : 1 < (2:Nat)) hi
  rw [indexedBit_eval]
  simp only [hc,true_and]
  exact bit_correct k (n+3) _ _ _ (hw.trans_le lim) (hm.trans_le lim) (by positivity)

def sliceEnv {n : Nat} (ρ : Env n) (row flat lim t rows width : Nat) : Env (n+6) :=
  push row (push flat (push lim (push t (push rows (push width ρ)))))

/-- Under the column quantifier, read the proposed row word. -/
def localBit (k n : Nat) : Original.Syntax (n+7) :=
  bindAt (indexAt 1) <| bindAt (indexAt 1) <| indexedBit k (n+7)

/-- Read the matching column of the full history plane. -/
def historyBit (k n : Nat) : Original.Syntax (n+7) :=
  bindAt (indexAt 2) <| bindAt (indexAt 7) <| bindAt (indexAt 7) <|
  bindAt (indexAt 3) <| bindAt (indexAt 8) <| bitCell k (n+7)

def slice (k n : Nat) : Original.Syntax (n+6) :=
  .conj (Original.less (slot 0) (slot 2))
    (.all (.imp (Original.less (slot 0) (slot 6)) (.iff (localBit k n) (historyBit k n))))

theorem slice_eval (k n : Nat) (ρ : Env n) (row flat lim t rows width : Nat) :
    let e := sliceEnv ρ row flat lim t rows width
    Original.eval (slice k n) e ↔ row < lim ∧ ∀ i < width,
      (Original.eval (indexedBit k (n+7)) (push i (push row (push i e))) ↔
       Original.eval (bitCell k (n+7)) (coords (push flat (push i e)) rows width t i)) := by
  simp only [slice,Original.eval,Original.less_correct,localBit,historyBit,bindAt_eval]
  rfl

theorem slice_correct (k n rows width t row : Nat) (ρ : Env n) (g : Nat → Nat → Bool)
    (fit : rows*width ≤ radix k) (hc : width ≤ radix k) (ht : t < rows) :
    Original.eval (slice k n) (sliceEnv ρ row (plane rows width g) (2^width) t rows width) ↔
      row=pack width (g t) := by
  let e := sliceEnv ρ row (plane rows width g) (2^width) t rows width
  refine Iff.trans (slice_eval k n ρ row (plane rows width g) (2^width) t rows width) ?_
  constructor
  · rintro ⟨hw,h⟩
    apply recover width row (g t) hw
    intro i hi
    have hv := indexed_value k (n+7) width (push i e) i row hc hi hw
    have hg : Original.eval (bitCell k (n+7)) (coords (push (plane rows width g) (push i e)) rows width t i) ↔ g t i=true := by
      simpa only [plane,ht,hi,true_and] using bitCell_correct k (n+7) rows width (push i e) g t i fit
    exact hv.symm.trans ((h i hi).trans hg)
  · intro he
    have hw : row < 2^width := by rw [he]; exact pack_lt width (g t)
    refine ⟨hw,?_⟩
    intro i hi
    have hv := indexed_value k (n+7) width (push i e) i row hc hi hw
    have hg : Original.eval (bitCell k (n+7)) (coords (push (plane rows width g) (push i e)) rows width t i) ↔ g t i=true := by
      simpa only [plane,ht,hi,true_and] using bitCell_correct k (n+7) rows width (push i e) g t i fit
    have hd : row/2^i%2=1 ↔ g t i=true := by rw [he]; exact pack_digit width (g t) i hi
    exact (hv.trans hd).trans (hg.symm)

structure History where
  regs : Fields
  presence : Nat
  dataWord : Nat

def values {q : Nat} (c : TapeMachine.Config q) : Fields :=
  ⟨controlCode c.control,c.inputPos,c.workPos⟩

def encode {q : Nat} (rows width : Nat) (c : Nat → TapeMachine.Config q) : History :=
  ⟨words rows width (fun t => values (c t)),
   plane rows width (fun t i => occupied ((c t).tape i)),
   plane rows width (fun t i => payload ((c t).tape i))⟩

def rowEnv {n : Nat} (ρ : Env n) (x : Snapshot) (h : History) (lim t rows width : Nat) : Env (n+14) :=
  push x.mask (push x.dataWord (push x.presence (push x.pos (push x.ctrl (push lim (push t (push rows (push width (push h.presence (push h.dataWord (push h.regs.ctrl (push h.regs.inputPos (push h.regs.workPos ρ)))))))))))))

/-- The quantified work-head position and the two proposed registers belong to this row. -/
def readRegs (k n : Nat) : Original.Syntax (n+15) :=
  bindAt (indexAt 14) <| bindAt (indexAt 14) <| bindAt (indexAt 14) <|
  bindAt (indexAt 3) <| bindAt (indexAt 8) <| bindAt (indexAt 10) <|
  bindAt (indexAt 15) <| bindAt (indexAt 15) <| bindAt (indexAt 15) <| query k (n+15)

/-- Connect the numerical work-head position to the tick mask. -/
def readMask (k n : Nat) : Original.Syntax (n+15) :=
  bindAt (indexAt 1) <| bindAt (indexAt 1) <| address k (n+15)

/-- Extract the presence track. -/
def presenceRow (k n : Nat) : Original.Syntax (n+14) :=
  bindAt (indexAt 8) <| bindAt (indexAt 8) <| bindAt (indexAt 8) <|
  bindAt (indexAt 8) <| bindAt (indexAt 13) <| bindAt (indexAt 7) <| slice k (n+14)

/-- Extract the data track. -/
def dataRow (k n : Nat) : Original.Syntax (n+14) :=
  bindAt (indexAt 8) <| bindAt (indexAt 8) <| bindAt (indexAt 8) <|
  bindAt (indexAt 8) <| bindAt (indexAt 14) <| bindAt (indexAt 6) <| slice k (n+14)

def rowTest (k n : Nat) : Original.Syntax (n+14) :=
  .conj (.ex (.conj (readRegs k n) (readMask k n)))
    (.conj (presenceRow k n) (dataRow k n))

theorem registers_eval (k n : Nat) (ρ : Env n) (x : Snapshot) (h : History)
    (lim t rows width j : Nat) :
    let e := push j (rowEnv ρ x h lim t rows width)
    Original.eval (readRegs k n) e ↔ Original.eval (query k (n+15))
      (queryEnv e rows width t ⟨x.ctrl,x.pos,j⟩ h.regs) := by
  simp only [readRegs,bindAt_eval]
  rfl

theorem mask_eval (k n : Nat) (ρ : Env n) (x : Snapshot) (h : History)
    (lim t rows width j : Nat) :
    Original.eval (readMask k n) (push j (rowEnv ρ x h lim t rows width)) ↔
      j < radix k ∧ x.mask=2^j := by
  simp only [readMask,bindAt_eval]
  exact address_correct k (n+15) _ j x.mask

theorem row_correct {q : Nat} (k n rows width t : Nat) (ρ : Env n) (c : Nat → TapeMachine.Config q)
    (x : Snapshot) (fit : rows*width ≤ radix k) (hc : width ≤ radix k) (ht : t < rows)
    (hv : inside width (values (c t))) :
    Original.eval (rowTest k n) (rowEnv ρ x (encode rows width c) (2^width) t rows width) ↔
      x=snapshot width (c t) := by
  let h := encode rows width c
  let e := rowEnv ρ x h (2^width) t rows width
  have reg (j : Nat) : Original.eval (readRegs k n) (push j e) ↔
      t < rows ∧ inside width ⟨x.ctrl,x.pos,j⟩ ∧ (⟨x.ctrl,x.pos,j⟩ : Fields)=values (c t) :=
    (registers_eval k n ρ x h _ t rows width j).trans
      (query_correct k (n+15) rows width (push j e) (fun u => values (c u)) t _ fit)
  have pres : Original.eval (presenceRow k n) e ↔ x.presence=(snapshot width (c t)).presence := by
    simp only [presenceRow,bindAt_eval]
    exact slice_correct k (n+14) rows width t x.presence e (fun r i => occupied ((c r).tape i)) fit hc ht
  have dat : Original.eval (dataRow k n) e ↔ x.dataWord=(snapshot width (c t)).dataWord := by
    simp only [dataRow,bindAt_eval]
    exact slice_correct k (n+14) rows width t x.dataWord e (fun r i => payload ((c r).tape i)) fit hc ht
  change ((∃ j, Original.eval (readRegs k n) (push j e) ∧ Original.eval (readMask k n) (push j e)) ∧
    Original.eval (presenceRow k n) e ∧ Original.eval (dataRow k n) e) ↔ _
  constructor
  · rintro ⟨⟨j,hr,hm⟩,hp,hd⟩
    have eqs := (fields_eq _ _).mpr ((reg j).mp hr).2.2
    have mask := ((mask_eval k n ρ x h _ t rows width j).mp hm).2
    apply (snapshot_eq (snapshot width (c t)) x).mp
    refine ⟨eqs.1,eqs.2.1,⟨pres.mp hp,dat.mp hd⟩,?_⟩
    change x.mask=2^(c t).workPos
    exact mask.trans (congrArg (fun v : Nat => 2^v) eqs.2.2)
  · intro hx
    have eqs := (snapshot_eq (snapshot width (c t)) x).mpr hx
    have hf : (⟨x.ctrl,x.pos,(c t).workPos⟩ : Fields)=values (c t) :=
      (fields_eq _ _).mp ⟨eqs.1,eqs.2.1,rfl⟩
    refine ⟨⟨(c t).workPos,(reg _).mpr ⟨ht,by rw [hf]; exact hv,hf⟩,
      (mask_eval k n ρ x h _ t rows width _).mpr ⟨lt_of_lt_of_le hv.2.2 hc,eqs.2.2.2⟩⟩,
      pres.mpr eqs.2.2.1.1,dat.mpr eqs.2.2.1.2⟩

def baseEnv {n : Nat} (ρ : Env n) (h : History) (t u rows width : Nat) : Env (n+9) :=
  push t (push u (push rows (push width (push h.presence (push h.dataWord (push h.regs.ctrl (push h.regs.inputPos (push h.regs.workPos ρ))))))))

/-- Read the first snapshot of the pair. -/
def oldRow (k n : Nat) : Original.Syntax (n+20) :=
  bindAt (indexAt 19) <| bindAt (indexAt 19) <| bindAt (indexAt 19) <|
  bindAt (indexAt 19) <| bindAt (indexAt 19) <| bindAt (indexAt 19) <|
  bindAt (indexAt 19) <| bindAt (indexAt 18) <| bindAt (indexAt 18) <|
  bindAt (indexAt 13) <| bindAt (indexAt 13) <| bindAt (indexAt 13) <|
  bindAt (indexAt 13) <| bindAt (indexAt 13) <| rowTest k (n+20)

/-- Read the second snapshot of the pair. -/
def newRow (k n : Nat) : Original.Syntax (n+20) :=
  bindAt (indexAt 19) <| bindAt (indexAt 19) <| bindAt (indexAt 19) <|
  bindAt (indexAt 19) <| bindAt (indexAt 19) <| bindAt (indexAt 19) <|
  bindAt (indexAt 19) <| bindAt (indexAt 19) <| bindAt (indexAt 18) <|
  bindAt (indexAt 14) <| bindAt (indexAt 16) <| bindAt (indexAt 18) <|
  bindAt (indexAt 20) <| bindAt (indexAt 22) <| rowTest k (n+20)

def step (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) : Original.Syntax (n+10) :=
  .conj (.eq (slot 2) (.succ (slot 1))) (.conj (Original.less (slot 2) (slot 3))
    (exPairs (.conj (oldRow k n) (.conj (newRow k n) (PackedTick.formula p w k (n+9))))))

theorem step_eval (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) (ρ : Env n)
    (h : History) (t u rows width lim : Nat) :
    let e := baseEnv ρ h t u rows width
    Original.eval (step p w k n) (push lim e) ↔
      u=t+1 ∧ u<rows ∧ ∃ x y : Snapshot,
        let env := args e lim x y
        Original.eval (rowTest k (n+20)) (rowEnv env x h lim t rows width) ∧
        Original.eval (rowTest k (n+20)) (rowEnv env y h lim u rows width) ∧
        Original.eval (PackedTick.formula p w k (n+9)) env := by
  simp only [step,Original.eval,Original.less_correct,exPairs_eval,oldRow,newRow,bindAt_eval]
  rfl

theorem step_correct (p : TapeMachine.Program) (w : TapeMachine.Word) (k n rows width t u : Nat)
    (ρ : Env n) (c : Nat → TapeMachine.Config p.states) (fit : rows*width ≤ radix k)
    (hc : width ≤ radix k) (hv : ∀ r < rows, inside width (values (c r))) :
    Original.eval (step p w k n) (push (2^width) (baseEnv ρ (encode rows width c) t u rows width)) ↔
      u=t+1 ∧ u<rows ∧ snapshot width (c u)=snapshot width (TapeMachine.tick p w (c t)) ∧
      (TapeMachine.tick p w (c t)).workPos < width := by
  let h := encode rows width c
  let e := baseEnv ρ h t u rows width
  refine Iff.trans (step_eval p w k n ρ h t u rows width (2^width)) ?_
  constructor
  · rintro ⟨hu,hr,x,y,hx,hy,hs⟩
    have ht : t<rows := by omega
    let a := args e (2^width) x y
    have ex := (row_correct k (n+20) rows width t a c x fit hc ht (hv t ht)).mp hx
    have ey := (row_correct k (n+20) rows width u a c y fit hc hr (hv u hr)).mp hy
    subst x
    subst y
    exact ⟨hu,hr,(PackedTick.formula_correct p w k width e (c t) _ hc (hv t ht).2.2).mp hs⟩
  · rintro ⟨hu,hr,he,hw⟩
    have ht : t<rows := by omega
    let x := snapshot width (c t)
    let y := snapshot width (c u)
    let a := args e (2^width) x y
    exact ⟨hu,hr,x,y,(row_correct k (n+20) rows width t a c x fit hc ht (hv t ht)).mpr rfl,
      (row_correct k (n+20) rows width u a c y fit hc hr (hv u hr)).mpr rfl,
      (PackedTick.formula_correct p w k width e (c t) y hc (hv t ht).2.2).mpr ⟨he,hw⟩⟩

theorem actual_step (p : TapeMachine.Program) (w : TapeMachine.Word) (k n t u : Nat) (ρ : Env n)
    (hq : p.states+2 ≤ radix k) :
    let B := radix k
    let h := encode B B (TapeMachine.after p w)
    Original.eval (step p w (k+1) n) (push (2^B) (baseEnv ρ h t u B B)) ↔ u=t+1 ∧ u<B := by
  let B := radix k
  have fit : B*B ≤ radix (k+1) := (radix_step k).symm.le
  have hc : B ≤ radix (k+1) := by
    have hb : 1 ≤ B := radix_positive k
    calc B = B*1 := (Nat.mul_one _).symm
         _ ≤ B*B := Nat.mul_le_mul_left B hb
         _ ≤ radix (k+1) := fit
  have hv (r : Nat) (hr : r<B) : inside B (values (TapeMachine.after p w r)) :=
    registers_inside p w B r hq hr
  refine (step_correct p w (k+1) n B B t u ρ (TapeMachine.after p w) fit hc hv).trans ?_
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · rintro ⟨rfl,hr⟩
    exact ⟨rfl,hr,rfl,(hv (t+1) hr).2.2⟩

theorem same_symbol {q : Nat} (k width i : Nat) (c d : TapeMachine.Config q)
    (hc : width ≤ radix k) (hi : i<width) (he : snapshot width c=snapshot width d) :
    c.tape i=d.tape i := by
  let sees := fun y : Snapshot => Original.eval (symbolFormula k 0 (d.tape i))
    (push (2^i) (push y.dataWord (push y.presence emptyEnv)))
  have h : sees (snapshot width d) := (symbol_correct k 0 width emptyEnv d.tape i hc hi _).mpr rfl
  have h' : sees (snapshot width c) := by rw [he]; exact h
  exact (symbol_correct k 0 width emptyEnv c.tape i hc hi _).mp h'

theorem tick_away (p : TapeMachine.Program) (w : TapeMachine.Word) (c : TapeMachine.Config p.states)
    (i : Nat) (hi : i ≠ c.workPos) : (TapeMachine.tick p w c).tape i=c.tape i := by
  cases hh : c.control with
  | inr b => simp [TapeMachine.tick,hh]
  | inl q =>
    cases ha : p.transition q (TapeMachine.scanInput w c.inputPos) (c.tape c.workPos) <;>
      simp [TapeMachine.tick,hh,ha,TapeMachine.perform,hi]

theorem accepted_away (p : TapeMachine.Program) (w : TapeMachine.Word) (k n rows width t u i : Nat)
    (ρ : Env n) (c : Nat → TapeMachine.Config p.states) (fit : rows*width ≤ radix k)
    (hc : width ≤ radix k) (hv : ∀ r < rows, inside width (values (c r)))
    (hi : i<width) (away : i ≠ (c t).workPos)
    (ok : Original.eval (step p w k n) (push (2^width) (baseEnv ρ (encode rows width c) t u rows width))) :
    (c u).tape i=(c t).tape i := by
  have he := ((step_correct p w k n rows width t u ρ c fit hc hv).mp ok).2.2.1
  exact (same_symbol k width i (c u) _ hc hi he).trans (tick_away p w (c t) i away)

theorem slice_length (k n : Nat) :
    (Encoding.encodeFormula (slice k n)).length = 11743*k+28249 := by
  simp [slice,localBit,historyBit,bindAt_length,indexedBit_length,bitCell_length,
    Original.less,Original.liftTerm,Term.rename,slot,indexAt,Encoding.encodeFormula,Encoding.encodeTerm,
    TapeMachine.index_length,List.length_append]
  omega

theorem row_length (k n : Nat) :
    (Encoding.encodeFormula (rowTest k n)).length = 44387*k+106482 := by
  simp only [rowTest,readRegs,readMask,presenceRow,dataRow,bindAt_length,query_length,address_length,
    slice_length,indexAt,Encoding.encodeFormula,List.length_cons,List.length_append]
  omega

theorem step_length (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) :
    (Encoding.encodeFormula (step p w k n)).length =
      (Encoding.encodeFormula (PackedTick.formula p w k (n+9))).length+(88774*k+213722) := by
  simp [step,exPairs,oldRow,newRow,bindAt_length,row_length,Original.less,Original.liftTerm,
    Term.rename,slot,indexAt,Encoding.encodeFormula,Encoding.encodeTerm,TapeMachine.index_length,
    List.length_append]
  omega

theorem step_bound (p : TapeMachine.Program) (w : TapeMachine.Word) (k n : Nat) :
    (Encoding.encodeFormula (step p w k n)).length ≤ tickBudget p w k+(88774*k+213722) := by
  rw [step_length]
  exact Nat.add_le_add_right (PackedTick.formula_bound p w k (n+9)) _

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition
