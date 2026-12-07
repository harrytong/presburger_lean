module

public import PresburgerIndexedBit

/-! Row-major access to a finite rectangular tableau. Row and column counts
are arguments of the formula. The coordinate guards apply before reading
the packed bit or symbol, including on an empty rectangle. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau

def indexOf (cols t i : Nat) : Nat := t*cols+i

theorem index_order (cols t i : Nat) : indexOf cols t i = i+cols*t := by
  unfold indexOf
  ring

theorem index_div (cols t i : Nat) (hi : i < cols) : indexOf cols t i / cols = t := by
  have hp : 0 < cols := by omega
  rw [index_order,Nat.add_mul_div_left i t hp,Nat.div_eq_of_lt hi,Nat.zero_add]

theorem index_mod (cols t i : Nat) (hi : i < cols) : indexOf cols t i % cols = i := by
  have he := Nat.mod_add_div (indexOf cols t i) cols
  rw [index_div cols t i hi] at he
  have hs := index_order cols t i
  omega

theorem index_lt_area (rows cols t i : Nat) (ht : t < rows) (hi : i < cols) :
    indexOf cols t i < rows*cols := by
  calc
    indexOf cols t i < t*cols+cols := Nat.add_lt_add_left hi _
    _ = (t+1)*cols := (Nat.succ_mul t cols).symm
    _ ≤ rows*cols := Nat.mul_le_mul_right cols ht

theorem row_lt_capacity (k rows cols t i : Nat) (fit : rows*cols ≤ radix k)
    (ht : t < rows) (hi : i < cols) : t < radix k := by
  have hd := Nat.div_le_self (indexOf cols t i) cols
  rw [index_div cols t i hi] at hd
  exact lt_of_le_of_lt hd (lt_of_lt_of_le (index_lt_area rows cols t i ht hi) fit)

theorem distinct_cells (cols t i u j : Nat) (hi : i < cols) (hj : j < cols)
    (h : indexOf cols t i=indexOf cols u j) : t=u ∧ i=j := by
  constructor
  · simpa only [index_div cols t i hi,index_div cols u j hj] using congrArg (fun z : Nat => z/cols) h
  · simpa only [index_mod cols t i hi,index_mod cols u j hj] using congrArg (fun z : Nat => z%cols) h

def coords {n : Nat} (ρ : Env n) (rows cols t i : Nat) : Env (n+4) :=
  push t (push i (push rows (push cols ρ)))

/-- Slots from the head are address, row, column, height and width. -/
def location (k n : Nat) : Original.Syntax (n+5) :=
  .conj (Original.less (slot 1) (slot 3))
    (.conj (Original.less (slot 2) (slot 4))
      (.ex (.conj (mulRef k (indexAt 2) (indexAt 5) (indexAt 0))
        (.eq (slot 1) (.add (slot 0) (slot 3))))))

theorem location_eval (k n : Nat) (ρ : Env n) (rows cols t i j : Nat) :
    Original.eval (location k n) (push j (coords ρ rows cols t i)) ↔
      t < rows ∧ i < cols ∧ t < radix k ∧ j=indexOf cols t i := by
  simp only [location,Original.eval,Original.less_correct,mulRef_correct]
  change (t < rows ∧ i < cols ∧ ∃ m : Nat, (t < radix k ∧ t*cols=m) ∧ j=m+i) ↔ _
  constructor
  · rintro ⟨ht,hi,m,⟨hb,rfl⟩,hj⟩
    exact ⟨ht,hi,hb,hj⟩
  · rintro ⟨ht,hi,hb,hj⟩
    exact ⟨ht,hi,t*cols,⟨hb,rfl⟩,hj⟩

def atCell (k n : Nat) (body : Original.Syntax (n+5)) : Original.Syntax (n+4) :=
  .ex (.conj (location k n) body)

theorem atCell_eval (k n : Nat) (body : Original.Syntax (n+5)) (ρ : Env n) (rows cols t i : Nat) :
    Original.eval (atCell k n body) (coords ρ rows cols t i) ↔
      t < rows ∧ i < cols ∧ t < radix k ∧
      Original.eval body (push (indexOf cols t i) (coords ρ rows cols t i)) := by
  change (∃ j, Original.eval (location k n) (push j (coords ρ rows cols t i)) ∧
    Original.eval body (push j (coords ρ rows cols t i))) ↔ _
  constructor
  · rintro ⟨j,hl,h⟩
    obtain ⟨ht,hi,hb,rfl⟩ := (location_eval k n ρ rows cols t i j).mp hl
    exact ⟨ht,hi,hb,h⟩
  · rintro ⟨ht,hi,hb,h⟩
    exact ⟨_,(location_eval k n ρ rows cols t i _).mpr ⟨ht,hi,hb,rfl⟩,h⟩

def flatten {α : Type} (cols : Nat) (grid : Nat → Nat → α) (j : Nat) : α :=
  grid (j/cols) (j%cols)

theorem flatten_index {α : Type} (cols : Nat) (grid : Nat → Nat → α) (t i : Nat) (hi : i < cols) :
    flatten cols grid (indexOf cols t i) = grid t i := by
  rw [flatten,index_div cols t i hi,index_mod cols t i hi]

def bitCell (k n : Nat) : Original.Syntax (n+5) :=
  atCell k (n+1) (bindAt (indexAt 5) (bindAt (indexAt 1) (indexedBit k (n+6))))

theorem bitCell_correct (k n rows cols : Nat) (ρ : Env n) (grid : Nat → Nat → Bool) (t i : Nat)
    (fit : rows*cols ≤ radix k) :
    let word := pack (rows*cols) (flatten cols grid)
    Original.eval (bitCell k n) (coords (push word ρ) rows cols t i) ↔
      t < rows ∧ i < cols ∧ grid t i=true := by
  let word := pack (rows*cols) (flatten cols grid)
  let e := coords (push word ρ) rows cols t i
  let j := indexOf cols t i
  simp only [bitCell,atCell_eval,bindAt_eval]
  change (t < rows ∧ i < cols ∧ t < radix k ∧
    Original.eval (indexedBit k (n+6)) (push j (push word (push j e)))) ↔ _
  constructor
  · rintro ⟨ht,hi,_,h⟩
    have hj := index_lt_area rows cols t i ht hi
    have hv := (read_track k (n+6) (rows*cols) (push j e) (flatten cols grid) j fit hj).mp h
    change flatten cols grid (indexOf cols t i) = _ at hv
    rw [flatten_index cols grid t i hi] at hv
    exact ⟨ht,hi,hv⟩
  · rintro ⟨ht,hi,h⟩
    have hj := index_lt_area rows cols t i ht hi
    refine ⟨ht,hi,row_lt_capacity k rows cols t i fit ht hi,?_⟩
    apply (read_track k (n+6) (rows*cols) (push j e) (flatten cols grid) j fit hj).mpr
    change flatten cols grid (indexOf cols t i) = _
    rw [flatten_index cols grid t i hi]
    exact h

def symbolCell (k n : Nat) (a : Option Bool) : Original.Syntax (n+6) :=
  atCell k (n+2) (bindAt (indexAt 5) (bindAt (indexAt 7) (indexedSymbol k (n+6) a)))

def symbolEnv {n : Nat} (ρ : Env n) (p d rows cols t i : Nat) : Env (n+6) :=
  coords (push p (push d ρ)) rows cols t i

theorem symbolCell_correct (k n rows cols : Nat) (ρ : Env n) (grid : Nat → Nat → Option Bool)
    (t i : Nat) (a : Option Bool) (fit : rows*cols ≤ radix k) :
    let tape := flatten cols grid
    let p := track (rows*cols) occupied tape
    let d := track (rows*cols) payload tape
    Original.eval (symbolCell k n a) (symbolEnv ρ p d rows cols t i) ↔
      t < rows ∧ i < cols ∧ grid t i=a := by
  let tape := flatten cols grid
  let p := track (rows*cols) occupied tape
  let d := track (rows*cols) payload tape
  let e := symbolEnv ρ p d rows cols t i
  let j := indexOf cols t i
  simp only [symbolCell,symbolEnv,atCell_eval,bindAt_eval]
  change (t < rows ∧ i < cols ∧ t < radix k ∧
    Original.eval (indexedSymbol k (n+6) a) (push d (push p (push j e)))) ↔ _
  constructor
  · rintro ⟨ht,hi,_,h⟩
    have hj := index_lt_area rows cols t i ht hi
    have hv := (read_symbol k (n+6) (rows*cols) e tape j fit hj a).mp h
    change flatten cols grid (indexOf cols t i) = _ at hv
    rw [flatten_index cols grid t i hi] at hv
    exact ⟨ht,hi,hv⟩
  · rintro ⟨ht,hi,h⟩
    have hj := index_lt_area rows cols t i ht hi
    refine ⟨ht,hi,row_lt_capacity k rows cols t i fit ht hi,?_⟩
    apply (read_symbol k (n+6) (rows*cols) e tape j fit hj a).mpr
    change flatten cols grid (indexOf cols t i) = _
    rw [flatten_index cols grid t i hi]
    exact h

theorem outside_rectangle (k n : Nat) (ρ : Env n) (p d rows cols t i : Nat) (a : Option Bool)
    (outside : rows ≤ t ∨ cols ≤ i) :
    ¬ Original.eval (symbolCell k n a) (symbolEnv ρ p d rows cols t i) := by
  intro h
  unfold symbolCell symbolEnv at h
  rw [atCell_eval] at h
  obtain ⟨ht,hi,_⟩ := h
  omega

theorem machine_tableau (p : TapeMachine.Program) (w : TapeMachine.Word) (k : Nat) :
    ∃ presence dataWord : Nat, presence < 2^(radix (k+1)) ∧ dataWord < 2^(radix (k+1)) ∧
      ∀ (n : Nat) (ρ : Env n) (t i : Nat) (a : Option Bool),
        Original.eval (symbolCell (k+1) n a)
          (symbolEnv ρ presence dataWord (radix k) (radix k) t i) ↔
            t < radix k ∧ i < radix k ∧ (TapeMachine.after p w t).tape i=a := by
  let B := radix k
  let grid := fun t => (TapeMachine.after p w t).tape
  let tape := flatten B grid
  have he : B*B = radix (k+1) := (radix_step k).symm
  refine ⟨track (B*B) occupied tape,track (B*B) payload tape,?_,?_,?_⟩
  · rw [← he]
    exact pack_lt (B*B) _
  · rw [← he]
    exact pack_lt (B*B) _
  · intro n ρ t i a
    exact symbolCell_correct (k+1) n B B ρ grid t i a he.le

theorem location_length (k n : Nat) :
    (Encoding.encodeFormula (location k n)).length = 235*k+116 := by
  have hmod : 2 % (n + 5 + 1) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [location,Original.less,Original.liftTerm,Term.rename,slot,mulRef,plug_length,product_length,
    indexAt,Encoding.encodeFormula,Encoding.encodeTerm,TapeMachine.index_length,
    List.length_append]
  omega

theorem atCell_length (k n : Nat) (body : Original.Syntax (n+5)) :
    (Encoding.encodeFormula (atCell k n body)).length =
      (Encoding.encodeFormula body).length + (235*k+118) := by
  simp only [atCell,Encoding.encodeFormula,List.length_cons,List.length_append,location_length]
  omega

theorem bitCell_length (k n : Nat) :
    (Encoding.encodeFormula (bitCell k n)).length = 5989*k+14134 := by
  simp only [bitCell,atCell_length,bindAt_length,indexedBit_length,indexAt]
  omega

theorem symbolCell_length (k n : Nat) (a : Option Bool) :
    (Encoding.encodeFormula (symbolCell k n a)).length =
      (Encoding.encodeFormula (symbolFormula k (n+7) a)).length + (3169*k+7145) := by
  change _ = (Encoding.encodeFormula (symbolFormula k ((n+6)+1) a)).length + (3169*k+7145)
  simp only [symbolCell,atCell_length,bindAt_length,indexedSymbol_length,indexAt]
  omega

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau
