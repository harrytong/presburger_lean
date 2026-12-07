module

public import PsGraphCheckerCosts

/-! Before checking a certificate, compute the cell dimensions of the comparisons
on its full proof tree. The calculation uses only syntax and counts. An arbitrary
natural-valued charge on dimensions gives a bound even on failing checks. -/

@[expose] public section

set_option autoImplicit false

namespace YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds

def width : {n : ℕ} → Original.Syntax n → ℕ
  | _, .eq _ _ => 1
  | _, .neg A | _, .all A => width A + 1
  | _, .ex A => width A + 3
  | _, .imp A B => width A + width B + 1
  | _, .conj A B => width A + width B + 3
  | _, .disj A B => width A + width B + 2
  | _, .iff A B => width A + width B + 5

theorem compiled_width {n : ℕ} (A : Original.Syntax n) :
    ∀ g, emitted (compile A g) = width A := by
  induction A with
  | eq s t => intro g; rfl
  | neg a ih | ex a ih | all a ih =>
    intro g
    simp only [compile, emitted, underEx, opNodes, width, ih]
  | conj a b ia ib | disj a b ia ib | imp a b ia ib | iff a b ia ib =>
    intro g
    simp only [compile, emitted, joinBlock, opNodes, width, ia, ib]; omega

theorem graph_width {n : ℕ} (A : Original.Syntax n) : (graph A).1.length = width A :=
  (graph_spec A).2.trans (compiled_width A [])

abbrev Weight := ℕ → ℕ → ℕ

structure Estimate where
  rootCells : ℕ
  work : ℕ

def joinEstimate {n : ℕ} (w : Weight) (A B : Original.Syntax n) (p q : Estimate) : Estimate :=
  ⟨width B, p.work + w p.rootCells (width (.imp A B)) + q.work + w q.rootCells (width A)⟩

def estimate (w : Weight) : {n : ℕ} → Certificate n → Estimate
  | n, .arithmetic a => ⟨width (PsCalculus.embedClosed (n := n) (arithmeticFormula a)), 0⟩
  | _, .logical a => ⟨width (schemeInput a), 0⟩
  | _, .ug p =>
    let e := estimate w p
    ⟨e.rootCells + 1, e.work⟩
  | _, .mp A B p q => joinEstimate w A B (estimate w p) (estimate w q)

def budget {n : ℕ} (w : Weight) (c : Certificate n) (A : Original.Syntax n) : ℕ :=
  let e := estimate w c
  e.work + w e.rootCells (width A)

def eventWeight (w : Weight) (e : Event) : ℕ := w e.1.1.length e.2.1.length

def Sized : Option Root → ℕ → Prop
  | none, _ => True
  | some g, s => g.1.length = s

theorem annotation_sized {n : ℕ} (A : Original.Syntax n) : Sized (annotation A) (width A) := by
  cases h : coreSyntax A <;> simp [annotation, h, Sized, graph_width]

theorem total_append_events (f : Event → ℕ) (es fs : Events) :
    total f (es ++ fs) = total f es + total f fs := by
  induction es with
  | nil => simp [total]
  | cons e es ih => simp [total, ih, Nat.add_assoc]

theorem stage_budget (w : Weight) (r t : Option Root) (i j : ℕ)
    (hr : Sized r i) (ht : Sized t j) :
    total (eventWeight w) (stage r t).2 ≤ w i j ∧
      ((stage r t).1 = true → r.isSome = true ∧
        total (eventWeight w) (stage r t).2 = w i j) := by
  cases r <;> cases t <;> simp_all [Sized, stage, total, eventWeight]

def Covered (w : Weight) (v : Outcome) (e : Estimate) : Prop :=
  Sized v.1 e.rootCells ∧ total (eventWeight w) v.2 ≤ e.work ∧
    (v.1.isSome = true → total (eventWeight w) v.2 = e.work)

theorem join_covered {n : ℕ} (w : Weight) (A B : Original.Syntax n)
    (p : Outcome) (q : Unit → Outcome) (ep eqn : Estimate)
    (hp : Covered w p ep) (hq : Covered w (q ()) eqn) :
    Covered w (combine A B p q) (joinEstimate w A B ep eqn) := by
  obtain ⟨pw, pu, pe⟩ := hp
  obtain ⟨qw, qu, qe⟩ := hq
  let m := stage p.1 (annotation (.imp A B))
  let s := stage (q ()).1 (annotation A)
  obtain ⟨mu, me⟩ := stage_budget w _ _ _ _ pw (annotation_sized (.imp A B))
  obtain ⟨su, se⟩ := stage_budget w _ _ _ _ qw (annotation_sized A)
  have whole : total (eventWeight w) (p.2 ++ m.2 ++ (q ()).2 ++ s.2) ≤
      (joinEstimate w A B ep eqn).work := by
    simp only [total_append_events, joinEstimate]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add pu mu) qu) su
  cases hm : m.1 with
  | false =>
    have hd : (stage p.1 (annotation (.imp A B))).1 = false := hm
    have hv : combine A B p q = (none, p.2 ++ m.2) := by simp [combine, hd, m]
    rw [hv]
    refine ⟨True.intro, ?_, ?_⟩
    · change total (eventWeight w) (p.2 ++ m.2) ≤ (joinEstimate w A B ep eqn).work
      rw [total_append_events]
      exact (Nat.add_le_add pu mu).trans (by dsimp only [joinEstimate]; omega)
    · intro h; cases h
  | true =>
    have hd : (stage p.1 (annotation (.imp A B))).1 = true := hm
    obtain ⟨pa, mx⟩ := me hd
    have px := pe pa
    cases hs : s.1 with
    | false =>
      have hd' : (stage (q ()).1 (annotation A)).1 = false := hs
      have hv : combine A B p q =
          (none, p.2 ++ m.2 ++ (q ()).2 ++ s.2) := by simp [combine, hd, hd', m, s]
      rw [hv]
      exact ⟨True.intro, whole, by intro h; cases h⟩
    | true =>
      have hd' : (stage (q ()).1 (annotation A)).1 = true := hs
      obtain ⟨qa, sx⟩ := se hd'
      have qx := qe qa
      have hv : combine A B p q =
          (some (graph B), p.2 ++ m.2 ++ (q ()).2 ++ s.2) := by
        simp [combine, hd, hd', m, s]
      rw [hv]
      refine ⟨graph_width B, whole, ?_⟩
      intro _
      simp only [total_append_events, joinEstimate, m, s, px, qx, mx, sx]

theorem walk_covered {n : ℕ} (w : Weight) (c : Certificate n) :
    Covered w (walk c) (estimate w c) := by
  induction c with
  | arithmetic a =>
    cases hv : arithmeticValid a <;> simp [Covered, walk, checkGraph, estimate, hv, Sized, total, graph_width]
  | logical a => simp [Covered, walk, checkGraph, estimate, Sized, total, graph_width]
  | mp A B p q hp hq =>
    exact join_covered w A B (walk p) (fun _ => walk q) _ _ hp hq
  | ug p ih =>
    obtain ⟨hw, hu, he⟩ := ih
    refine ⟨?_, hu, ?_⟩
    · change Sized ((walk p).1.map generalizeRoot) ((estimate w p).rootCells+1)
      cases hr : (walk p).1 <;> simp_all [Sized, generalizeRoot]
    · intro h
      apply he
      change ((walk p).1.map generalizeRoot).isSome = true at h
      cases hr : (walk p).1 <;> simp_all

theorem typed_budget {n : ℕ} (w : Weight) (c : Certificate n) (A : Original.Syntax n) :
    total (eventWeight w) (finish (walk c) (graph A)).2 ≤ budget w c A ∧
      ((walk c).1.isSome = true →
        total (eventWeight w) (finish (walk c) (graph A)).2 = budget w c A) := by
  obtain ⟨hw, hu, he⟩ := walk_covered w c
  have bound := (stage_budget w _ (some (graph A)) _ (width A) hw (graph_width A)).1
  simp only [finish, budget, total_append_events]
  constructor
  · exact Nat.add_le_add hu bound
  · intro h
    rw [he h]
    cases hr : (walk c).1 with
    | none => simp [hr] at h
    | some g =>
      have hg : g.1.length = (estimate w c).rootCells := by simpa only [hr, Sized] using hw
      simp [stage, total, eventWeight, hg, graph_width]

def entryWeight (i j : ℕ) : ℕ := i*j

def keyWeight (i j : ℕ) : ℕ := i*(j*(2*(i+j))) + (i+j)

theorem entry_total (es : Events) : total entries es = total (eventWeight entryWeight) es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [total, entries_exact, eventWeight, entryWeight, ih]

theorem key_total (es : Events) : total keys es ≤ total (eventWeight keyWeight) es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih => exact Nat.add_le_add (keys_bound e) ih

def packedBudget (w : Weight) (n f k : ℕ) : ℕ :=
  match Numeric.formulaDecode n f with
  | none => 0
  | some A =>
    match Numeric.decode n k with
    | none => 0
    | some c => budget w c A

theorem packed_bound (w : Weight) (n f k : ℕ) :
    total (eventWeight w) (observe n (prepare n f) k).2 ≤ packedBudget w n f k := by
  cases hf : Numeric.formulaDecode n f with
  | none => simp [observe, prepare, packedBudget, hf, total]
  | some A =>
    cases hd : Numeric.decode n k with
    | none => simp [observe, prepare, packedBudget, hf, hd, total]
    | some c => simpa only [observe, prepare, hf, hd, Option.map, packedBudget] using (typed_budget w c A).1

theorem packed_costs (n f k : ℕ) :
    total entries (observe n (prepare n f) k).2 ≤ packedBudget entryWeight n f k ∧
    total keys (observe n (prepare n f) k).2 ≤ packedBudget keyWeight n f k :=
  ⟨(entry_total _).le.trans (packed_bound _ _ _ _), (key_total _).trans (packed_bound _ _ _ _)⟩

theorem entries_on_success {n : ℕ} (c : Certificate n) (A : Original.Syntax n)
    (h : (walk c).1.isSome = true) :
    total entries (finish (walk c) (graph A)).2 = budget entryWeight c A :=
  (entry_total _).trans ((typed_budget entryWeight c A).2 h)

def intervalBudget (w : Weight) (n f : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | len+1, first => packedBudget w n f first + intervalBudget w n f len (first+1)

theorem scan_bound (w : Weight) (n f len : ℕ) (t : SearchCosts.Tape) :
    total (eventWeight w) (scan n (prepare n f) len t).2 ≤
      intervalBudget w n f len (SearchCosts.value t) := by
  induction len generalizing t with
  | zero => exact Nat.le_refl _
  | succ len ih =>
    have head := packed_bound w n f (SearchCosts.value t)
    have stop : packedBudget w n f (SearchCosts.value t) ≤
        packedBudget w n f (SearchCosts.value t) + intervalBudget w n f len (SearchCosts.value t+1) := by omega
    cases ha : (observe n (prepare n f) (SearchCosts.value t)).1 with
    | true => simpa [scan, ha, intervalBudget] using head.trans stop
    | false =>
      cases hf : SearchCosts.full t with
      | true => simpa [scan, ha, hf, intervalBudget] using head.trans stop
      | false =>
        have tail := ih (SearchCosts.bump t)
        rw [SearchCosts.bump_value t hf] at tail
        simpa [scan, ha, hf, intervalBudget, total_append_events] using Nat.add_le_add head tail

theorem bounded_search_costs (n f b : ℕ) :
    let es := (scan n (prepare n f) (2^b) (SearchCosts.start b)).2
    total entries es ≤ intervalBudget entryWeight n f (2^b) 0 ∧
    total keys es ≤ intervalBudget keyWeight n f (2^b) 0 := by
  dsimp only
  have e := scan_bound entryWeight n f (2^b) (SearchCosts.start b)
  have k := scan_bound keyWeight n f (2^b) (SearchCosts.start b)
  rw [SearchCosts.start_value] at e k
  exact ⟨(entry_total _).le.trans e, (key_total _).trans k⟩

end YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds
