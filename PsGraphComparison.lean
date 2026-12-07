module

public import PsGraphWork

/-! Compare the denotations of two expansion graphs by filling a table of
node pairs. The row for a left cell reads only completed rows. Numbers are
allocation addresses, with the newest cell at the head of each heap. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.GraphComparison

abbrev Row := List (ℕ × Bool)
abbrev Table := List (ℕ × Row)

def fetch {α : Type} (fallback : α) (i : ℕ) : List (ℕ × α) → α
  | [] => fallback
  | (k,x) :: xs => if i = k then x else fetch fallback i xs

def entry (tab : Table) (i j : ℕ) : Bool := fetch false j (fetch [] i tab)

def cellTest (prev : ℕ → ℕ → Bool) : Cell → Cell → Bool
  | .atom s t, .atom a b =>
    decide (Encoding.encodeTerm s = Encoding.encodeTerm a ∧ Encoding.encodeTerm t = Encoding.encodeTerm b)
  | .neg i, .neg j => prev i j
  | .all i, .all j => prev i j
  | .imp a b, .imp c d => prev a c && prev b d
  | _, _ => false

/-- Descend to the oldest address, then number each new cell with the next
unused address. Threading the number avoids a length scan per insertion. -/
def makeRow (f : Cell → Bool) : Heap → ℕ × Row
  | [] => (0, [])
  | d :: ds =>
    let r := makeRow f ds
    (r.1+1, (r.1, f d) :: r.2)

theorem row_size (f : Cell → Bool) (ds : Heap) :
    (makeRow f ds).1 = ds.length ∧ (makeRow f ds).2.length = ds.length := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons d ds ih => simp only [makeRow,List.length_cons,ih.1,ih.2,and_self]

theorem row_address (f : Cell → Bool) (ds : Heap) : (makeRow f ds).1 = ds.length :=
  (row_size f ds).1

def buildTable (right : Heap) : Heap → ℕ × Table
  | [] => (0, [])
  | c :: cs =>
    let tab := buildTable right cs
    let row := (makeRow (cellTest (entry tab.2) c) right).2
    (tab.1+1, (tab.1,row) :: tab.2)

theorem table_size (left right : Heap) :
    (buildTable right left).1 = left.length ∧ (buildTable right left).2.length = left.length := by
  induction left with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih => simp only [buildTable,List.length_cons,ih.1,ih.2,and_self]

def pairs : Table → ℕ
  | [] => 0
  | (_,r) :: rs => r.length + pairs rs

theorem pairs_exact (left right : Heap) :
    pairs (buildTable right left).2 = left.length * right.length := by
  induction left with
  | nil => simp [buildTable,pairs]
  | cons c cs ih =>
    simp only [buildTable,pairs,(row_size _ right).2,ih,List.length_cons,Nat.succ_mul]; omega

/-- The node's children are interpreted in the indicated heap. -/
inductive Shape (h : Heap) : Cell → {n : ℕ} → Original.Syntax n → Prop where
  | atom {n : ℕ} (s t : Term n) : Shape h (.atom s t) (.eq s t)
  | neg {n i} {A : Original.Syntax n} (ha : Denotes h i A) : Shape h (.neg i) (.neg A)
  | imp {n i j} {A B : Original.Syntax n} (ha : Denotes h i A) (hb : Denotes h j B) :
      Shape h (.imp i j) (.imp A B)
  | all {n i} {A : Original.Syntax (n+1)} (ha : Denotes h i A) : Shape h (.all i) (.all A)

theorem shape_keep {h : Heap} {d : Cell} {n : ℕ} {A : Original.Syntax n}
    (s : Shape h d A) (c : Cell) : Shape (c::h) d A := by
  cases s with
  | atom a b => exact .atom a b
  | neg ha => exact .neg (.keep c ha)
  | imp ha hb => exact .imp (.keep c ha) (.keep c hb)
  | all ha => exact .all (.keep c ha)

theorem old_or_head {c : Cell} {h : Heap} {i n : ℕ} {A : Original.Syntax n}
    (ha : Denotes (c::h) i A) : Denotes h i A ∨ (i = h.length ∧ Shape h c A) := by
  cases ha <;> first
    | exact Or.inl (by assumption)
    | exact Or.inr ⟨rfl, by constructor <;> assumption⟩

theorem row_node {h : Heap} {i n : ℕ} {A : Original.Syntax n} (hx : Denotes h i A) :
    ∃ d, Shape h d A ∧ ∀ f, fetch false i (makeRow f h).2 = f d := by
  induction hx with
  | keep c hx ih =>
    obtain ⟨d,hs,hr⟩ := ih
    refine ⟨d,shape_keep hs c,?_⟩
    intro f
    simp only [makeRow,fetch,row_address,ite_eq_right (Nat.ne_of_lt (address_in_range hx)),hr f]
  | atom h s t =>
    refine ⟨_,.atom s t,?_⟩
    intro f
    simp [makeRow,fetch,(row_size f h).1]
  | neg hx ih =>
    refine ⟨_,.neg (.keep _ hx),?_⟩
    intro f
    simp only [makeRow,fetch,row_address,ite_true]
  | imp hx hy ix iy =>
    refine ⟨_,.imp (.keep _ hx) (.keep _ hy),?_⟩
    intro f
    simp only [makeRow,fetch,row_address,ite_true]
  | all hx ih =>
    refine ⟨_,.all (.keep _ hx),?_⟩
    intro f
    simp only [makeRow,fetch,row_address,ite_true]

def Correct (tab : Table) (left right : Heap) : Prop :=
  ∀ {n i j : ℕ} {A B : Original.Syntax n}, Denotes left i A → Denotes right j B →
    (entry tab i j = true ↔ A = B)

theorem token_eq {n : ℕ} (s t : Term n) :
    Encoding.encodeTerm s = Encoding.encodeTerm t ↔ s = t :=
  ⟨fun h => ComputabilityFoundation.encodeTerm_injective h,fun h => congrArg Encoding.encodeTerm h⟩

theorem cell_correct {tab : Table} {left right : Heap} (ok : Correct tab left right)
    {n : ℕ} {A B : Original.Syntax n} {c d : Cell}
    (a : Shape left c A) (b : Shape right d B) :
    cellTest (entry tab) c d = true ↔ A = B := by
  cases a with
  | atom s t => cases b <;> simp [cellTest,token_eq]
  | neg hx =>
    cases b with
    | neg hy => simpa [cellTest] using ok hx hy
    | atom _ _ | imp _ _ | all _ => simp [cellTest]
  | imp hx hy =>
    cases b with
    | imp hu hv => simp [cellTest,ok hx hu,ok hy hv]
    | atom _ _ | neg _ | all _ => simp [cellTest]
  | all hx =>
    cases b with
    | all hy => simpa [cellTest] using ok hx hy
    | atom _ _ | neg _ | imp _ _ => simp [cellTest]

theorem table_correct (left right : Heap) : Correct (buildTable right left).2 left right := by
  induction left with
  | nil => intro n i j A B hx hy; cases hx
  | cons c cs ih =>
    intro n i j A B hx hy
    rcases old_or_head hx with hold | ⟨hnew,hs⟩
    · have hn := Nat.ne_of_lt (address_in_range hold)
      simpa only [buildTable,entry,fetch,(table_size cs right).1,ite_eq_right hn] using ih hold hy
    · subst i
      obtain ⟨d,hd,hr⟩ := row_node hy
      change fetch false j (fetch [] cs.length (buildTable right (c::cs)).2) = true ↔ A = B
      simp only [buildTable,fetch,(table_size cs right).1,ite_true,hr]
      exact cell_correct ih hs hd

def compareRoots (left right : Heap × ℕ) : Bool :=
  entry (buildTable right.1 left.1).2 left.2 right.2

def compareExpansions {n : ℕ} (A B : Original.Syntax n) : Bool :=
  compareRoots (graph A) (graph B)

theorem expansion_correct {n : ℕ} (A B : Original.Syntax n) :
    compareExpansions A B = true ↔ PsCalculus.expand A = PsCalculus.expand B :=
  table_correct _ _ (graph_spec A).1 (graph_spec B).1

theorem expansion_answer {n : ℕ} (A B : Original.Syntax n) :
    compareExpansions A B = formulaEq (PsCalculus.expand A) (PsCalculus.expand B) := by
  have h := (expansion_correct A B).trans (formulaEq_correct _ _).symm
  cases ha : compareExpansions A B <;> cases hb : formulaEq (PsCalculus.expand A) (PsCalculus.expand B) <;>
    simp_all

theorem existential_abbreviation {n : ℕ} (A : Original.Syntax (n+1)) :
    compareExpansions (.ex A) (.neg (.all (.neg A))) = true :=
  (expansion_correct _ _).mpr rfl

theorem different_roots {n : ℕ} (A B C : Original.Syntax n) :
    compareExpansions (.neg A) (.imp B C) = false := by
  exact (expansion_answer _ _).trans (by rfl)

theorem logical_certificate {n : ℕ} (w : LogicalWitness n) (A : Original.Syntax n) :
    compareExpansions (schemeInput w) A = ProofSearch.accept (n,Numeric.formulaCode A)
      (Numeric.encode (Certificate.logical w)) := by
  rw [expansion_answer,scheme_correct]
  change _ = Numeric.verifyCode n (Numeric.formulaCode A) (Numeric.encode (Certificate.logical w))
  rw [Numeric.verifyCode_on_encodings]; rfl

theorem token_pair_bound {n : ℕ} (A B : Original.Syntax n) :
    pairs (buildTable (graph B).1 (graph A).1).2 ≤
      25 * (Encoding.encodeFormula A).length * (Encoding.encodeFormula B).length := by
  rw [pairs_exact]
  have h := Nat.mul_le_mul (graph_linear A).2 (graph_linear B).2
  calc
    _ ≤ (5*(Encoding.encodeFormula A).length)*(5*(Encoding.encodeFormula B).length) := h
    _ = _ := by ring

/-- Key comparisons made by the two association-list lookups of an entry. -/
def keyChecks {α : Type} (i : ℕ) : List (ℕ × α) → ℕ
  | [] => 0
  | (k,_) :: xs => if i = k then 1 else 1 + keyChecks i xs

theorem key_limit {α : Type} (i : ℕ) (xs : List (ℕ × α)) :
    keyChecks i xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    by_cases he : i = k <;> simp [keyChecks,he]; omega

def accessChecks (tab : Table) (i j : ℕ) : ℕ :=
  keyChecks i tab + keyChecks j (fetch [] i tab)

theorem fetched_width (right left : Heap) (i : ℕ) :
    (fetch [] i (buildTable right left).2).length ≤ right.length := by
  induction left with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    by_cases he : i = cs.length
    · simp only [buildTable,fetch,(table_size cs right).1,he,ite_true,(row_size _ right).2,le_refl]
    · simpa only [buildTable,fetch,(table_size cs right).1,ite_eq_right he] using ih

theorem access_limit (right left : Heap) (i j : ℕ) :
    accessChecks (buildTable right left).2 i j ≤ left.length + right.length := by
  exact Nat.add_le_add ((key_limit i _).trans (table_size left right).2.le)
    ((key_limit j _).trans (fetched_width right left i))

/-- Model short-circuiting at implication cells. Atom payload comparisons
and address-key bit operations have separate costs. -/
def tested (tab : Table) : Cell → Cell → Bool × ℕ
  | .neg i, .neg j | .all i, .all j => (entry tab i j, accessChecks tab i j)
  | .imp a b, .imp c d =>
    if entry tab a c = true then (entry tab b d, accessChecks tab a c + accessChecks tab b d)
    else (false, accessChecks tab a c)
  | x, y => (cellTest (entry tab) x y, 0)

theorem tested_answer (tab : Table) (x y : Cell) : (tested tab x y).1 = cellTest (entry tab) x y := by
  cases x <;> cases y <;> simp only [tested,cellTest]; split <;> simp_all

theorem tested_limit (left right : Heap) (x y : Cell) :
    (tested (buildTable right left).2 x y).2 ≤ 2*(left.length+right.length) := by
  let tab := (buildTable right left).2
  have h (i j : ℕ) : accessChecks tab i j ≤ left.length+right.length := access_limit right left i j
  change (tested tab x y).2 ≤ _
  cases x with
  | atom a b => cases y <;> exact Nat.zero_le _
  | neg i =>
    cases y with
    | neg j => have hh := h i j; change accessChecks tab i j ≤ _; omega
    | atom _ _ | imp _ _ | all _ => exact Nat.zero_le _
  | all i =>
    cases y with
    | all j => have hh := h i j; change accessChecks tab i j ≤ _; omega
    | atom _ _ | imp _ _ | neg _ => exact Nat.zero_le _
  | imp a b =>
    cases y with
    | imp c d =>
      have hl := h a c
      have hr := h b d
      simp only [tested]
      split <;> dsimp only <;> omega
    | atom _ _ | neg _ | all _ => exact Nat.zero_le _

def rowChecks (tab : Table) (c : Cell) : Heap → ℕ
  | [] => 0
  | d :: ds => (tested tab c d).2 + rowChecks tab c ds

theorem row_limit (left right : Heap) (c : Cell) (ds : Heap) :
    rowChecks (buildTable right left).2 c ds ≤ ds.length * (2*(left.length+right.length)) := by
  induction ds with
  | nil => simp [rowChecks]
  | cons d ds ih =>
    simpa only [rowChecks,List.length_cons,Nat.succ_mul,Nat.add_comm] using
      Nat.add_le_add (tested_limit left right c d) ih

def tableChecks (right : Heap) : Heap → ℕ
  | [] => 0
  | c :: cs => tableChecks right cs + rowChecks (buildTable right cs).2 c right

theorem table_limit (left right : Heap) (m : ℕ) (hm : left.length ≤ m) :
    tableChecks right left ≤ left.length * (right.length * (2*(m+right.length))) := by
  induction left with
  | nil => simp [tableChecks]
  | cons c cs ih =>
    have hl : cs.length ≤ m := by simp only [List.length_cons] at hm; omega
    have hrow := row_limit cs right c right
    have hb := Nat.mul_le_mul_left right.length (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hl right.length))
    simpa only [tableChecks,List.length_cons,Nat.succ_mul] using Nat.add_le_add (ih hl) (hrow.trans hb)

theorem comparison_key_bound (a b : Heap × ℕ) :
    tableChecks b.1 a.1 + accessChecks (buildTable b.1 a.1).2 a.2 b.2 ≤
      a.1.length * (b.1.length * (2*(a.1.length+b.1.length))) + (a.1.length+b.1.length) :=
  Nat.add_le_add (table_limit a.1 b.1 _ le_rfl) (access_limit b.1 a.1 a.2 b.2)

theorem k_profile (n k : ℕ) :
    let A := ComparisonCosts.target n k
    compareExpansions A A = true ∧
    pairs (buildTable (graph A).1 (graph A).1).2 = (6*k+5)^2 ∧
    (ComparisonCosts.formulaTest (PsCalculus.expand A) (PsCalculus.expand A)).2 + 3 = 14*2^k := by
  dsimp only
  let A := ComparisonCosts.target n k
  have he : formulaEq (PsCalculus.expand A) (PsCalculus.expand A) = true :=
    (formulaEq_correct _ _).mpr rfl
  refine ⟨(expansion_correct A A).mpr rfl,?_,?_⟩
  · rw [pairs_exact,(target_profile n k).1,pow_two]
  · rw [(ComparisonCosts.formula_good (PsCalculus.expand A) (PsCalculus.expand A)).2.2 he]
    exact ComparisonCosts.target_expanded n k

end YuTong.Presburger.PsCertificates.ExpansionCosts.GraphComparison
