module

public import PresburgerTableauCells

/-! Three marked columns per time row record the control and the two head positions.
Each component has its own packed Boolean rectangle. The free query arguments are
ordinary natural numbers, including the work-head position. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration

structure Fields where
  ctrl : Nat
  inputPos : Nat
  workPos : Nat

def inside (width : Nat) (x : Fields) : Prop :=
  x.ctrl < width ∧ x.inputPos < width ∧ x.workPos < width

theorem fields_eq (x y : Fields) :
    x.ctrl=y.ctrl ∧ x.inputPos=y.inputPos ∧ x.workPos=y.workPos ↔ x=y := by
  cases x
  cases y
  simp

def markedWord (rows width : Nat) (value : Nat → Nat) : Nat :=
  pack (rows*width) (flatten width (fun t i => decide (i=value t)))

theorem markedWord_lt (rows width : Nat) (value : Nat → Nat) :
    markedWord rows width value < 2^(rows*width) :=
  pack_lt _ _

theorem marked_read (k n rows width : Nat) (ρ : Env n) (value : Nat → Nat) (t i : Nat)
    (fit : rows*width ≤ radix k) :
    Original.eval (bitCell k n) (coords (push (markedWord rows width value) ρ) rows width t i) ↔
      t < rows ∧ i < width ∧ i=value t := by
  simpa only [markedWord,decide_eq_true_eq] using
    bitCell_correct k n rows width ρ (fun r j => decide (j=value r)) t i fit

def words (rows width : Nat) (series : Nat → Fields) : Fields :=
  ⟨markedWord rows width (fun t => (series t).ctrl),
   markedWord rows width (fun t => (series t).inputPos),
   markedWord rows width (fun t => (series t).workPos)⟩

theorem words_inside (rows width : Nat) (series : Nat → Fields) :
    inside (2^(rows*width)) (words rows width series) :=
  ⟨markedWord_lt _ _ _,markedWord_lt _ _ _,markedWord_lt _ _ _⟩

/-- Slots are time, row count, width, three proposed fields and three packed words. -/
def queryEnv {n : Nat} (ρ : Env n) (rows width t : Nat) (v codes : Fields) : Env (n+9) :=
  push t (push rows (push width (push v.ctrl (push v.inputPos (push v.workPos
    (push codes.ctrl (push codes.inputPos (push codes.workPos ρ))))))))

def fieldAt (k n : Nat) (word col : Fin (n+9)) : Original.Syntax (n+9) :=
  bindAt word <| bindAt (indexAt 3) <| bindAt (indexAt 3) <|
  bindAt col.succ.succ.succ <| bindAt (indexAt 4) (bitCell k (n+9))

theorem fieldAt_eval (k n : Nat) (word col : Fin (n+9)) (ρ : Env (n+9)) :
    Original.eval (fieldAt k n word col) ρ ↔ Original.eval (bitCell k (n+9))
      (coords (push (ρ word) ρ) (ρ (indexAt 1)) (ρ (indexAt 2)) (ρ (indexAt 0)) (ρ col)) := by
  simp only [fieldAt,bindAt_eval]; rfl

def query (k n : Nat) : Original.Syntax (n+9) :=
  .conj (fieldAt k n (indexAt 6) (indexAt 3))
    (.conj (fieldAt k n (indexAt 7) (indexAt 4)) (fieldAt k n (indexAt 8) (indexAt 5)))

theorem query_correct (k n rows width : Nat) (ρ : Env n) (series : Nat → Fields)
    (t : Nat) (v : Fields) (fit : rows*width ≤ radix k) :
    Original.eval (query k n) (queryEnv ρ rows width t v (words rows width series)) ↔
      t < rows ∧ inside width v ∧ v=series t := by
  let e := queryEnv ρ rows width t v (words rows width series)
  simp only [query,Original.eval,fieldAt_eval]
  have hc := marked_read k (n+9) rows width e (fun r => (series r).ctrl) t v.ctrl fit
  have hi := marked_read k (n+9) rows width e (fun r => (series r).inputPos) t v.inputPos fit
  have hw := marked_read k (n+9) rows width e (fun r => (series r).workPos) t v.workPos fit
  refine (and_congr hc (and_congr hi hw)).trans ?_
  constructor
  · rintro ⟨⟨ht,hc',ec⟩,⟨_,hi',ei⟩,_,hw',ew⟩
    exact ⟨ht,⟨hc',hi',hw'⟩,(fields_eq v (series t)).mp ⟨ec,ei,ew⟩⟩
  · rintro ⟨ht,⟨hc',hi',hw'⟩,rfl⟩
    exact ⟨⟨ht,hc',rfl⟩,⟨ht,hi',rfl⟩,ht,hw',rfl⟩

theorem unique_row (k n rows width : Nat) (ρ : Env n) (series : Nat → Fields)
    (t : Nat) (fit : rows*width ≤ radix k) (ht : t < rows) (hv : inside width (series t)) :
    ∃! v, Original.eval (query k n) (queryEnv ρ rows width t v (words rows width series)) := by
  refine ⟨series t,(query_correct k n rows width ρ series t _ fit).mpr ⟨ht,hv,rfl⟩,?_⟩
  intro y hy
  exact ((query_correct k n rows width ρ series t y fit).mp hy).2.2

def registers (p : TapeMachine.Program) (w : TapeMachine.Word) (t : Nat) : Fields :=
  let c := TapeMachine.after p w t
  ⟨controlCode c.control,c.inputPos,c.workPos⟩

theorem control_bound {q : Nat} (c : Sum (Fin q) Bool) : controlCode c < q+2 := by
  cases c with
  | inl s => have h := s.isLt; change s.val < q+2; omega
  | inr b => cases b <;> simp only [controlCode] <;> omega

theorem next_input_le (p : TapeMachine.Program) (w : TapeMachine.Word) (t : Nat) :
    (TapeMachine.after p w (t+1)).inputPos ≤ (TapeMachine.after p w t).inputPos+1 := by
  let c := TapeMachine.after p w t
  change (TapeMachine.tick p w c).inputPos ≤ c.inputPos+1
  cases hc : c.control with
  | inr b => simp [TapeMachine.tick,hc]
  | inl s =>
    cases ha : p.transition s (TapeMachine.scanInput w c.inputPos) (c.tape c.workPos) with
    | halt b => simp [TapeMachine.tick,hc,ha,TapeMachine.perform]
    | move q sym di dw =>
      simpa only [TapeMachine.tick,hc,ha,TapeMachine.perform] using
        (le_trans (min_le_left (TapeMachine.shift c.inputPos di) (w.length+1))
          (TapeMachine.shift_le c.inputPos di))

theorem heads_le_time (p : TapeMachine.Program) (w : TapeMachine.Word) (t : Nat) :
    (TapeMachine.after p w t).inputPos ≤ t ∧ (TapeMachine.after p w t).workPos ≤ t := by
  induction t with
  | zero => exact ⟨Nat.le_refl 0,Nat.le_refl 0⟩
  | succ t ih =>
    obtain ⟨hi,hw⟩ := ih
    exact ⟨(next_input_le p w t).trans (Nat.succ_le_succ hi),
      (TapeMachine.next_head_le p w t).trans (Nat.succ_le_succ hw)⟩

theorem registers_inside (p : TapeMachine.Program) (w : TapeMachine.Word) (width t : Nat)
    (hq : p.states+2 ≤ width) (ht : t < width) : inside width (registers p w t) := by
  have hh := heads_le_time p w t
  exact ⟨lt_of_lt_of_le (control_bound (TapeMachine.after p w t).control) hq,
    lt_of_le_of_lt hh.1 ht,lt_of_le_of_lt hh.2 ht⟩

/-- The witnesses serve every time, scope, environment and proposed register triple. -/
theorem machine_registers (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat)
    (hq : p.states+2 ≤ radix k) :
    ∃ codes : Fields, inside (2^(radix k * radix k)) codes ∧
      ∀ (n : Nat) (ρ : Env n) (t : Nat) (v : Fields),
        Original.eval (query (k+1) n) (queryEnv ρ (radix k) (radix k) t v codes) ↔
          t < radix k ∧ v=registers p w t := by
  let B := radix k
  let series := registers p w
  refine ⟨words B B series,words_inside B B series,?_⟩
  intro n ρ t v
  have fit : B*B ≤ radix (k+1) := (radix_step k).symm.le
  refine (query_correct (k+1) n B B ρ series t v fit).trans ?_
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · rintro ⟨ht,rfl⟩
    exact ⟨ht,registers_inside p w B t hq ht,rfl⟩

/-- All register and tape queries use the same five integers throughout the run prefix. -/
theorem machine_history (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat)
    (hq : p.states+2 ≤ radix k) :
    ∃ (codes : Fields) (presence dataWord : Nat),
      inside (2^(radix k * radix k)) codes ∧ presence < 2^(radix (k+1)) ∧
      dataWord < 2^(radix (k+1)) ∧
      (∀ (n : Nat) (ρ : Env n) (t : Nat) (v : Fields),
        Original.eval (query (k+1) n) (queryEnv ρ (radix k) (radix k) t v codes) ↔
          t < radix k ∧ v=registers p w t) ∧
      (∀ (n : Nat) (ρ : Env n) (t i : Nat) (a : Option Bool),
        Original.eval (symbolCell (k+1) n a)
          (symbolEnv ρ presence dataWord (radix k) (radix k) t i) ↔
          t < radix k ∧ i < radix k ∧ (TapeMachine.after p w t).tape i=a) := by
  obtain ⟨codes,hm,hr⟩ := machine_registers p w k hq
  obtain ⟨presence,dataWord,hp,hd,hs⟩ := machine_tableau p w k
  exact ⟨codes,presence,dataWord,hm,hp,hd,hr,hs⟩

theorem fieldAt_length (k n : Nat) (word col : Fin (n+9)) :
    (Encoding.encodeFormula (fieldAt k n word col)).length =
      5989*k+14134+word.val+col.val+53 := by
  simp only [fieldAt,bindAt_length,bitCell_length,indexAt,Fin.val_succ]
  omega

theorem query_length (k n : Nat) :
    (Encoding.encodeFormula (query k n)).length = 17967*k+42596 := by
  simp only [query,Encoding.encodeFormula,List.length_cons,List.length_append,fieldAt_length,indexAt]
  omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration
