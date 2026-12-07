module

public import PsComparisonCosts

/-! Two structural representations of abbreviation expansion. In the unfolded
tree each formula constructor occurrence is counted, with existing terms as
payloads. The straight-line program emits one primitive formula node per
construction instruction. Stack permutations and copies operate on references.
Its denotation interprets each reference by its original scoped formula. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.PsCertificates.ExpansionCosts

inductive Stack : List ℕ → Type where
  | nil : Stack []
  | push {n : ℕ} {g : List ℕ} (v : Original.Syntax n) (s : Stack g) : Stack (n::g)

inductive Op : List ℕ → List ℕ → Type where
  | atom {n : ℕ} {g : List ℕ} (a b : Term n) : Op g (n::g)
  | neg {n : ℕ} {g : List ℕ} : Op (n::g) (n::g)
  | imp {n : ℕ} {g : List ℕ} : Op (n::n::g) (n::g)
  | all {n : ℕ} {g : List ℕ} : Op ((n+1)::g) (n::g)
  | swap {n : ℕ} {g : List ℕ} : Op (n::n::g) (n::n::g)
  | copyPair {n : ℕ} {g : List ℕ} : Op (n::n::g) (n::n::n::n::g)
  | rotate {n : ℕ} {g : List ℕ} : Op (n::n::n::g) (n::n::n::g)

def executeOp : {g h : List ℕ} → Op g h → Stack g → Stack h
  | _,_,.atom a b,s => .push (.eq a b) s
  | _,_,.neg,.push a s => .push (.neg a) s
  | _,_,.imp,.push b (.push a s) => .push (.imp a b) s
  | _,_,.all,.push a s => .push (.all a) s
  | _,_,.swap,.push b (.push a s) => .push a (.push b s)
  | _,_,.copyPair,.push b (.push a s) => .push a (.push b (.push b (.push a s)))
  | _,_,.rotate,.push x (.push y (.push z s)) => .push y (.push z (.push x s))

def opNodes : {g h : List ℕ} → Op g h → ℕ
  | _,_,.swap | _,_,.copyPair | _,_,.rotate => 0
  | _,_,_ => 1

inductive Program : List ℕ → List ℕ → Type where
  | one {g h : List ℕ} (op : Op g h) : Program g h
  | seq {g h j : List ℕ} (a : Program g h) (b : Program h j) : Program g j

def execute : {g h : List ℕ} → Program g h → Stack g → Stack h
  | _,_,.one op,s => executeOp op s
  | _,_,.seq p q,s => execute q (execute p s)

def instructions : {g h : List ℕ} → Program g h → ℕ
  | _,_,.one _ => 1
  | _,_,.seq p q => instructions p + instructions q

def emitted : {g h : List ℕ} → Program g h → ℕ
  | _,_,.one op => opNodes op
  | _,_,.seq p q => emitted p + emitted q

/-- Peak number of live operand slots, counting entry and exit of each
instruction. Persistent graph nodes and compiler recursion are separate. -/
def peak : {g h : List ℕ} → Program g h → ℕ
  | g,h,.one _ => max g.length h.length
  | _,_,.seq p q => max (peak p) (peak q)

inductive Join where
  | conj | disj | imp | iff

def joinBlock (op : Join) (n : ℕ) (g : List ℕ) : Program (n::n::g) (n::g) :=
  match op with
  | .imp => .one .imp
  | .conj => .seq (.one .neg) (.seq (.one .imp) (.one .neg))
  | .disj => .seq (.one .swap) (.seq (.one .neg) (.seq (.one .swap) (.one .imp)))
  | .iff =>
    .seq (.one .copyPair) (.seq (.one .imp) (.seq (.one .neg) (.seq (.one .rotate)
      (.seq (.one .imp) (.seq (.one .swap) (.seq (.one .imp) (.one .neg)))))))

def joinValue {n : ℕ} (op : Join) (a b : Original.Syntax n) : Original.Syntax n :=
  match op with
  | .imp => .imp a b
  | .conj => .neg (.imp a (.neg b))
  | .disj => .imp (.neg a) b
  | .iff => .neg (.imp (.imp a b) (.neg (.imp b a)))

theorem join_correct {n : ℕ} {g : List ℕ} (op : Join) (a b : Original.Syntax n) (s : Stack g) :
    execute (joinBlock op n g) (.push b (.push a s)) = .push (joinValue op a b) s := by
  cases op <;> rfl

def underEx (n : ℕ) (g : List ℕ) : Program ((n+1)::g) (n::g) :=
  .seq (.one .neg) (.seq (.one .all) (.one .neg))

def compile : {n : ℕ} → Original.Syntax n → (g : List ℕ) → Program g (n::g)
  | _,.eq s t,_ => .one (.atom s t)
  | _,.neg a,g => .seq (compile a g) (.one .neg)
  | n,.conj a b,g => .seq (compile a g) (.seq (compile b (n::g)) (joinBlock .conj n g))
  | n,.disj a b,g => .seq (compile a g) (.seq (compile b (n::g)) (joinBlock .disj n g))
  | n,.imp a b,g => .seq (compile a g) (.seq (compile b (n::g)) (joinBlock .imp n g))
  | n,.iff a b,g => .seq (compile a g) (.seq (compile b (n::g)) (joinBlock .iff n g))
  | n,.ex a,g => .seq (compile a g) (underEx n g)
  | _,.all a,g => .seq (compile a g) (.one .all)

theorem compile_correct {n : ℕ} (A : Original.Syntax n) :
    ∀ {g : List ℕ} (s : Stack g), execute (compile A g) s = .push (PsCalculus.expand A) s := by
  induction A with
  | eq a b => intros; rfl
  | neg a ih | ex a ih | all a ih =>
    intro g s
    simp only [compile, execute, ih, underEx, executeOp, PsCalculus.expand]
  | conj a b ia ib | disj a b ia ib | imp a b ia ib | iff a b ia ib =>
    intro g s
    simp only [compile, execute, ia, ib, join_correct, joinValue, PsCalculus.expand]

/-- Formula constructors only. Terms are referenced at equality leaves. -/
def formulaNodes : {n : ℕ} → Original.Syntax n → ℕ
  | _,.eq _ _ => 1
  | _,.neg a | _,.ex a | _,.all a => 1 + formulaNodes a
  | _,.imp a b | _,.conj a b | _,.disj a b | _,.iff a b => 1 + formulaNodes a + formulaNodes b

theorem nodes_le_size {n : ℕ} (A : Original.Syntax n) : formulaNodes A ≤ Encoding.formulaSize A := by
  induction A <;> simp only [formulaNodes,Encoding.formulaSize] <;> omega

theorem construction_bounds {n : ℕ} (A : Original.Syntax n) :
    ∀ g, formulaNodes A ≤ emitted (compile A g) ∧
      emitted (compile A g) ≤ 5*formulaNodes A ∧
      emitted (compile A g) ≤ instructions (compile A g) ∧
      instructions (compile A g) ≤ 8*formulaNodes A := by
  induction A with
  | eq s t => intro g; change 1 ≤ 1 ∧ 1 ≤ 5*1 ∧ 1 ≤ 1 ∧ 1 ≤ 8*1; decide
  | neg a ih | ex a ih | all a ih =>
    intro g
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih g
    simp only [formulaNodes,compile,emitted,instructions,underEx,opNodes]
    exact ⟨by omega,by omega,by omega,by omega⟩
  | @conj n a b ia ib | @disj n a b ia ib | @imp n a b ia ib | @iff n a b ia ib =>
    intro g
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ia g
    obtain ⟨j₁,j₂,j₃,j₄⟩ := ib (n::g)
    simp only [formulaNodes,compile,emitted,instructions,joinBlock,opNodes]
    exact ⟨by omega,by omega,by omega,by omega⟩

theorem token_bounds {n : ℕ} (A : Original.Syntax n) (g : List ℕ) :
    emitted (compile A g) ≤ 5*(Encoding.encodeFormula A).length ∧
    instructions (compile A g) ≤ 8*(Encoding.encodeFormula A).length := by
  have h := (nodes_le_size A).trans (Encoding.formulaSize_le_length A)
  have hh := construction_bounds A g
  exact ⟨hh.2.1.trans (Nat.mul_le_mul_left 5 h),hh.2.2.2.trans (Nat.mul_le_mul_left 8 h)⟩

theorem tree_limit {n : ℕ} (A : Original.Syntax n) :
    formulaNodes (PsCalculus.expand A) ≤ ComparisonCosts.growth (Encoding.encodeFormula A).length :=
  (nodes_le_size _).trans ((ComparisonCosts.expanded_bound A).trans
    (ComparisonCosts.growth_mono (Encoding.formulaSize_le_length A)))

theorem emitted_le_unfolded {n : ℕ} (A : Original.Syntax n) :
    ∀ g, emitted (compile A g) ≤ formulaNodes (PsCalculus.expand A) := by
  induction A with
  | eq s t => intro g; exact Nat.le_refl 1
  | neg a ih | ex a ih | all a ih =>
    intro g
    have h := ih g
    simp only [compile,emitted,underEx,opNodes,PsCalculus.expand,formulaNodes]
    omega
  | @conj n a b ia ib | @disj n a b ia ib | @imp n a b ia ib | @iff n a b ia ib =>
    intro g
    have h := ia g
    have j := ib (n::g)
    simp only [compile,emitted,joinBlock,opNodes,PsCalculus.expand,formulaNodes]
    omega

/-- Concrete graph storage, in reverse allocation order. Allocation number
zero is the oldest cell. Terms are payloads of equality cells. -/
inductive Cell where
  | atom {n : ℕ} (a b : Term n)
  | neg (child : ℕ)
  | imp (left right : ℕ)
  | all (body : ℕ)

abbrev Heap := List Cell

inductive Refs : List ℕ → Type where
  | nil : Refs []
  | push {n : ℕ} {g : List ℕ} (i : ℕ) (rest : Refs g) : Refs (n::g)

def buildOp : {g j : List ℕ} → Op g j → Heap → Refs g → Heap × Refs j
  | _,_,.atom a b,h,r => (.atom a b :: h,.push h.length r)
  | _,_,.neg,h,.push i r => (.neg i :: h,.push h.length r)
  | _,_,.imp,h,.push j (.push i r) => (.imp i j :: h,.push h.length r)
  | _,_,.all,h,.push i r => (.all i :: h,.push h.length r)
  | _,_,.swap,h,.push j (.push i r) => (h,.push i (.push j r))
  | _,_,.copyPair,h,.push j (.push i r) => (h,.push i (.push j (.push j (.push i r))))
  | _,_,.rotate,h,.push i (.push j (.push k r)) => (h,.push j (.push k (.push i r)))

def build : {g j : List ℕ} → Program g j → Heap → Refs g → Heap × Refs j
  | _,_,.one op,h,r => buildOp op h r
  | _,_,.seq p q,h,r =>
    let mid := build p h r
    build q mid.1 mid.2

/-- Interpretation at an allocation number. Child references are interpreted
in the strictly older heap, including under a binder at the successor scope. -/
inductive Denotes : Heap → ℕ → {n : ℕ} → Original.Syntax n → Prop where
  | keep {h i n} {a : Original.Syntax n} (c : Cell) (hx : Denotes h i a) :
      Denotes (c::h) i a
  | atom (h : Heap) {n : ℕ} (s t : Term n) :
      Denotes (.atom s t::h) h.length (.eq s t)
  | neg {h i n} {a : Original.Syntax n} (hx : Denotes h i a) :
      Denotes (.neg i::h) h.length (.neg a)
  | imp {h i j n} {a b : Original.Syntax n} (ha : Denotes h i a) (hb : Denotes h j b) :
      Denotes (.imp i j::h) h.length (.imp a b)
  | all {h i n} {a : Original.Syntax (n+1)} (ha : Denotes h i a) :
      Denotes (.all i::h) h.length (.all a)

theorem address_in_range {h i n} {a : Original.Syntax n} (ha : Denotes h i a) : i < h.length := by
  induction ha <;> simp only [List.length_cons] <;> omega

def Corresponds (h : Heap) : {g : List ℕ} → Refs g → Stack g → Prop
  | _,.nil,.nil => True
  | _,.push i r,.push a s => Denotes h i a ∧ Corresponds h r s

theorem retain {h : Heap} (c : Cell) :
    ∀ {g : List ℕ} (r : Refs g) (s : Stack g), Corresponds h r s → Corresponds (c::h) r s
  | _,.nil,.nil,_ => True.intro
  | _,.push _ r,.push _ s,hs => ⟨Denotes.keep c hs.1,retain c r s hs.2⟩

theorem buildOp_spec : ∀ {g j : List ℕ} (op : Op g j) (h : Heap) (r : Refs g) (s : Stack g),
    Corresponds h r s →
    Corresponds (buildOp op h r).1 (buildOp op h r).2 (executeOp op s) ∧
      (buildOp op h r).1.length = h.length + opNodes op
  | _,_,.atom a b,h,r,s,hs => ⟨⟨Denotes.atom h a b,retain _ r s hs⟩,rfl⟩
  | _,_,.neg,_,.push _ r,.push _ s,hs => ⟨⟨Denotes.neg hs.1,retain _ r s hs.2⟩,rfl⟩
  | _,_,.all,_,.push _ r,.push _ s,hs => ⟨⟨Denotes.all hs.1,retain _ r s hs.2⟩,rfl⟩
  | _,_,.imp,_,.push _ (.push _ r),.push _ (.push _ s),hs =>
    ⟨⟨Denotes.imp hs.2.1 hs.1,retain _ r s hs.2.2⟩,rfl⟩
  | _,_,.swap,_,.push _ (.push _ _),.push _ (.push _ _),hs =>
    ⟨⟨hs.2.1,hs.1,hs.2.2⟩,rfl⟩
  | _,_,.copyPair,_,.push _ (.push _ _),.push _ (.push _ _),hs =>
    ⟨⟨hs.2.1,hs.1,hs.1,hs.2.1,hs.2.2⟩,rfl⟩
  | _,_,.rotate,_,.push _ (.push _ (.push _ _)),.push _ (.push _ (.push _ _)),hs =>
    ⟨⟨hs.2.1,hs.2.2.1,hs.1,hs.2.2.2⟩,rfl⟩

theorem build_spec {g j : List ℕ} (p : Program g j) :
    ∀ (h : Heap) (r : Refs g) (s : Stack g), Corresponds h r s →
    Corresponds (build p h r).1 (build p h r).2 (execute p s) ∧
      (build p h r).1.length = h.length + emitted p := by
  induction p with
  | one op => exact buildOp_spec op
  | seq a b ia ib =>
    intro h r s hs
    obtain ⟨hm,hl⟩ := ia h r s hs
    obtain ⟨hf,hb⟩ := ib (build a h r).1 (build a h r).2 (execute a s) hm
    refine ⟨hf,?_⟩
    change (build b (build a h r).1 (build a h r).2).1.length = h.length + (emitted a + emitted b)
    omega

def rootIndex {n : ℕ} : Refs [n] → ℕ
  | .push i .nil => i

def graph {n : ℕ} (A : Original.Syntax n) : Heap × ℕ :=
  let built := build (compile A []) [] .nil
  (built.1,rootIndex built.2)

theorem graph_spec {n : ℕ} (A : Original.Syntax n) :
    Denotes (graph A).1 (graph A).2 (PsCalculus.expand A) ∧
    (graph A).1.length = emitted (compile A []) := by
  obtain ⟨hs,hl⟩ := build_spec (compile A []) [] .nil .nil True.intro
  rw [compile_correct] at hs
  have root {h : Heap} (r : Refs [n]) (a : Original.Syntax n) (hh : Corresponds h r (.push a .nil)) :
      Denotes h (rootIndex r) a := by
    cases r with
    | push i tail => cases tail; exact hh.1
  exact ⟨root _ _ hs,by simpa [graph] using hl⟩

theorem graph_linear {n : ℕ} (A : Original.Syntax n) :
    (graph A).2 < (graph A).1.length ∧ (graph A).1.length ≤ 5*(Encoding.encodeFormula A).length :=
  ⟨address_in_range (graph_spec A).1,(graph_spec A).2.le.trans (token_bounds A []).1⟩

/-- Input of the expansion call for each of the seven logical schemes.
Substitution and lifting are carried out by the original helpers. -/
def schemeInput {n : ℕ} : LogicalWitness n → Original.Syntax n
  | .k A B => .imp A (.imp B A)
  | .s A B C => .imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))
  | .classicalRule A B => .imp (.imp (.neg A) (.neg B)) (.imp B A)
  | .instantiate A t => .imp (.all A) (PsArithmetic.instantiate A t)
  | .freshImplication A B => .imp (.all (.imp (PsLogic.liftFormula A) B)) (.imp A (.all B))
  | .equalityReflexivity => .all (.eq (.var 0) (.var 0))
  | .equalityReplacement A i j =>
    .imp (.eq (.var i) (.var j)) (.iff (PsArithmetic.instantiate A (.var i)) (PsArithmetic.instantiate A (.var j)))

theorem scheme_correct {n : ℕ} (w : LogicalWitness n) :
    PsCalculus.expand (schemeInput w) = logicalFormula w := by cases w <;> rfl

structure Cost where
  tree : ℕ
  cells : ℕ

def charge {n : ℕ} (A : Original.Syntax n) : Cost :=
  ⟨formulaNodes (PsCalculus.expand A),emitted (compile A [])⟩

def plus (x y : Cost) : Cost := ⟨x.tree+y.tree,x.cells+y.cells⟩

def emptyCost : Cost := ⟨0,0⟩

/-- These are alternative charges for expanding the reached roots. The
unfolded constructor charge excludes the pre-existing term payloads.
No sharing between distinct calls is assumed. -/
def leafCost : {n : ℕ} → Certificate n → Cost
  | n,.arithmetic w => if arithmeticValid w then
      charge (PsCalculus.embedClosed (n := n) (arithmeticFormula w)) else emptyCost
  | _,.logical w => charge (schemeInput w)
  | _,.ug p => leafCost p
  | _,.mp A B p q => if resultMatches (check p) (.imp A B) then
      plus (leafCost p) (leafCost q) else leafCost p

/-- Computing a tree answer while counting expansion sites in the checker.
The sharing charge is justified independently by graph_spec. -/
def checked : {n : ℕ} → Certificate n → Option (Original.Syntax n) × Cost
  | n,.arithmetic w =>
    if arithmeticValid w then
      let A := PsCalculus.embedClosed (n := n) (arithmeticFormula w)
      (some (PsCalculus.expand A),charge A)
    else (none,emptyCost)
  | _,.logical w =>
    let A := schemeInput w
    (some (PsCalculus.expand A),charge A)
  | _,.ug p =>
    let v := checked p
    (v.1.map Original.Syntax.all,v.2)
  | _,.mp A B p q =>
    let major := checked p
    if resultMatches major.1 (.imp A B) then
      let minor := checked q
      (if resultMatches minor.1 A then some B else none,plus major.2 minor.2)
    else (none,major.2)

theorem checked_correct {n : ℕ} (c : Certificate n) :
    checked c = (check c,leafCost c) := by
  induction c with
  | arithmetic w => cases h : arithmeticValid w <;> simp [checked,check,leafCost,h]
  | logical w => simp only [checked,check,leafCost,scheme_correct]
  | ug p ih => simp only [checked,check,leafCost,ih]
  | mp A B p q ia ib =>
    cases h : resultMatches (check p) (.imp A B) <;> simp [checked,check,leafCost,ia,ib,h]

def audited (n f k : ℕ) : Bool × Cost :=
  match Numeric.formulaDecode n f with
  | none => (false,emptyCost)
  | some A =>
    match Numeric.decode n k with
    | none => (false,emptyCost)
    | some c =>
      let v := checked c
      (resultMatches v.1 (PsCalculus.expand A),plus v.2 (charge A))

theorem audited_answer (n f k : ℕ) : (audited n f k).1 = ProofSearch.accept (n,f) k := by
  cases hf : Numeric.formulaDecode n f with
  | none => simp [audited,ProofSearch.accept,Numeric.verifyCode,hf]
  | some A =>
    cases hd : Numeric.decode n k <;>
      simp [audited,ProofSearch.accept,Numeric.verifyCode,Numeric.checkCode,resultMatches,hf,hd,checked_correct]

theorem encoded_cost {n : ℕ} (A : Original.Syntax n) (c : Certificate n) :
    (audited n (Numeric.formulaCode A) (Numeric.encode c)).2 = plus (leafCost c) (charge A) := by
  simp [audited,Numeric.formulaDecode_code,Numeric.decode_encode,checked_correct]

theorem leaf_cells_le_tree {n : ℕ} (c : Certificate n) : (leafCost c).cells ≤ (leafCost c).tree := by
  induction c with
  | @arithmetic n w =>
    cases h : arithmeticValid w with
    | false => simp [leafCost,h,emptyCost]
    | true => simpa only [leafCost,h,ite_true,charge] using
        emitted_le_unfolded (PsCalculus.embedClosed (n := n) (arithmeticFormula w)) []
  | logical w => exact emitted_le_unfolded (schemeInput w) []
  | ug p ih => exact ih
  | mp A B p q ia ib =>
    cases h : resultMatches (check p) (.imp A B) <;> simp [leafCost,h,plus] <;> omega

theorem packed_dominance (n f k : ℕ) :
    (audited n f k).2.cells ≤ (audited n f k).2.tree := by
  cases hf : Numeric.formulaDecode n f with
  | none => simp [audited,hf,emptyCost]
  | some A =>
    cases hd : Numeric.decode n k with
    | none => simp [audited,hf,hd,emptyCost]
    | some c => simpa only [audited,hf,hd,checked_correct,plus,charge] using
        Nat.add_le_add (leaf_cells_le_tree c) (emitted_le_unfolded A [])

/-- The exact family already used for verifier comparison costs. -/
theorem nested_profile (n k : ℕ) : ∀ g,
    emitted (compile (ComparisonCosts.nested n k) g) = 6*k+1 ∧
    instructions (compile (ComparisonCosts.nested n k) g) = 9*k+1 ∧
    formulaNodes (PsCalculus.expand (ComparisonCosts.nested n k))+7 = 8*2^k := by
  induction k with
  | zero => intro g; exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    intro g
    obtain ⟨he,hi,ht⟩ := ih g
    simp only [ComparisonCosts.nested,ComparisonCosts.base,compile,emitted,instructions,joinBlock,
      opNodes,PsCalculus.expand,formulaNodes,pow_succ]
    exact ⟨by omega,by omega,by omega⟩

theorem nested_peak (n k : ℕ) (g : List ℕ) :
    peak (compile (ComparisonCosts.nested n k) g) = g.length + (if k=0 then 1 else 4) := by
  induction k with
  | zero =>
    simp [ComparisonCosts.nested,ComparisonCosts.base,compile,peak]
  | succ k ih =>
    simp only [ComparisonCosts.nested,ComparisonCosts.base,compile,peak,joinBlock,List.length_cons,
      Nat.succ_ne_zero,ite_false]
    split at ih <;> omega

theorem target_profile (n k : ℕ) :
    (graph (ComparisonCosts.target n k)).1.length = 6*k+5 ∧
    instructions (compile (ComparisonCosts.target n k) []) = 9*k+5 ∧
    peak (compile (ComparisonCosts.target n k) []) = (if k=0 then 3 else 5) ∧
    formulaNodes (PsCalculus.expand (ComparisonCosts.target n k))+3 = 8*2^k := by
  have hx := nested_profile n k [n]
  obtain ⟨he,hi,ht⟩ := hx
  have hp := nested_peak n k [n]
  rw [(graph_spec _).2]
  simp only [ComparisonCosts.target,ComparisonCosts.base,compile,emitted,instructions,joinBlock,
    opNodes,peak,List.length_cons,List.length_nil,PsCalculus.expand,formulaNodes] at hp ⊢
  refine ⟨by omega,by omega,?_,by omega⟩
  by_cases hk : k=0 <;> simp only [hk,ite_true,ite_false] at hp ⊢ <;> omega

theorem witness_expands_twice (n k : ℕ) :
    let A := ComparisonCosts.target n k
    let c := ComparisonCosts.witness n k
    (audited n (Numeric.formulaCode A) (Numeric.encode c)).2 = plus (charge A) (charge A) := by
  exact encoded_cost (ComparisonCosts.target n k) (ComparisonCosts.witness n k)

theorem one_node_costs (n k : ℕ) :
    let A := ComparisonCosts.target n k
    let j := Numeric.encode (ComparisonCosts.witness n k)
    (Encoding.encodeFormula A).length = 4*k+11 ∧
    (audited n (Numeric.formulaCode A) j).1 = true ∧
    (audited n (Numeric.formulaCode A) j).2.cells = 12*k+10 ∧
    (audited n (Numeric.formulaCode A) j).2.tree + 6 = 16*2^k ∧
    (audited n (Numeric.formulaCode A) j).2.tree +
      (ComparisonCosts.publicTest n (Numeric.formulaCode A) j).2 + 9 = 30*2^k := by
  dsimp only
  obtain ⟨hlen,_,hok,hcomp⟩ := ComparisonCosts.one_node_family n k
  have ha := (ComparisonCosts.public_answer n (Numeric.formulaCode (ComparisonCosts.target n k))
    (Numeric.encode (ComparisonCosts.witness n k))).symm.trans hok
  obtain ⟨hc,_,_,ht⟩ := target_profile n k
  rw [(graph_spec _).2] at hc
  refine ⟨hlen,(audited_answer _ _ _).trans ha,?_⟩
  rw [witness_expands_twice n k]
  simp only [plus,charge]
  exact ⟨by omega,by omega,by omega⟩

end YuTong.Presburger.PsCertificates.ExpansionCosts
