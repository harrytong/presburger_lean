module

public import PsSolverDerivations

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace YuTong.Presburger.PsDerivations
namespace Third

abbrev Holds {n : ℕ} (Δ : List (S n)) (A : S n) := Local PsCalculus.PsTheory Δ A

theorem transport {n : ℕ} (Δ : List (S n)) {A B : S n} (h : Ps (.iff A B)) :
    Holds Δ A ↔ Holds Δ B :=
  ⟨fun a => Local.mp (.known (iff_forward h)) a, fun b => Local.mp (.known (iff_backward h)) b⟩

theorem closeEquiv {n : ℕ} {A B : S n} (h : ∀ Δ, Holds Δ A ↔ Holds Δ B) : Ps (.iff A B) :=
  iff_intro (((h [A]).mp (Local.here A)).deduct.close)
    (((h [B]).mpr (Local.here B)).deduct.close)

theorem holdsAnd {n : ℕ} (Δ : List (S n)) (A B : S n) :
    Holds Δ (.conj A B) ↔ Holds Δ A ∧ Holds Δ B :=
  ⟨fun h => ⟨h.andLeft,h.andRight⟩, fun h => h.1.andIntro h.2⟩

theorem scaleOrder {n : ℕ} (k : ℕ) (hk : 0 < k) (s t : Term n) :
    Ps (.iff (Original.less (Term.scale k s) (Term.scale k t)) (Original.less s t)) := by
  apply iff_intro
  · let H := Original.less (Term.scale k s) (Term.scale k t)
    have hu := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) H
    have hc : Holds [H] (orderCases s t) := .known (order_cases s t)
    apply Local.close
    apply Local.deduct
    apply hc.orElim
    · have he : Holds [.eq s t,H] (.eq (Term.scale k s) (Term.scale k t)) :=
        (Local.here (.eq s t)).scaleCongr k
      exact he.explode (.mp (.known (less_not_equal _ _)) (hu.push _)) _
    · let D := Original.Syntax.disj (Original.less s t) (Original.less t s)
      apply (Local.here (Γ := PsCalculus.PsTheory) (Δ := [H]) D).orElim
      · exact Local.here _
      · have ht : Holds [Original.less t s,D,H] (Original.less (Term.scale k t) (Term.scale k s)) :=
          .mp (.known (scale_positive_mono k hk t s)) (Local.here _)
        exact ht.explode (.mp (.known (less_asymmetric _ _)) ((hu.push D).push _)) _
  · exact scale_positive_mono k hk s t

/-- Common scale and common additive shift cancel in either order comparison. -/
theorem affineOrder {n : ℕ} (k : ℕ) (hk : 0 < k) (s t z : Term n) :
    Ps (.iff (Original.less (.add (Term.scale k s) z) (.add (Term.scale k t) z)) (Original.less s t)) :=
  iff_trans (less_add_right _ _ z) (scaleOrder k hk s t)

abbrev valTerm {n : ℕ} (b : Yasuhara.Step3.Bounds n) := Yasuhara.Step2.weighted b.coefficient b.residual
abbrev up {n : ℕ} (b : Yasuhara.Step3.Bounds n) (t : Term n) := Original.less (valTerm b) (Yasuhara.Step2.lift t)
abbrev lo {n : ℕ} (b : Yasuhara.Step3.Bounds n) (t : Term n) := Original.less (Yasuhara.Step2.lift t) (valTerm b)

theorem raiseTerm {n : ℕ} (b : Yasuhara.Step3.Bounds n) (k : ℕ) (hk : 0 < k) (r : Term n) :
    Ps (.eq (valTerm (Yasuhara.Step3.enlarge b k hk r))
      (.add (Term.scale k (valTerm b)) (Term.scale b.coefficient (Yasuhara.Step2.lift r)))) := by
  let x : Term (n+1) := .var 0
  let v := Yasuhara.Step2.lift b.residual
  let z := Term.scale b.coefficient (Yasuhara.Step2.lift r)
  simp only [valTerm,Yasuhara.Step3.enlarge,Yasuhara.Step2.weighted,Yasuhara.Step2.lift,Term.rename,rename_scale]
  exact eq_trans (add_right_congr (eq_symm (scale_product x k b.coefficient)) _)
    (eq_trans (eq_symm (add_assoc _ (Term.scale k v) z))
      (add_right_congr (eq_symm (scale_sum (Term.scale b.coefficient x) v k)) z))

theorem freshTerm {n : ℕ} (b : Yasuhara.Step3.Bounds n) (k : ℕ) (hk : 0 < k) (r : Term n) :
    Ps (.eq (valTerm (Yasuhara.Step3.enlarge b k hk r))
      (.add (Term.scale b.coefficient (Yasuhara.Step2.weighted k r)) (Term.scale k (Yasuhara.Step2.lift b.residual)))) := by
  let x : Term (n+1) := .var 0
  let v := Term.scale k (Yasuhara.Step2.lift b.residual)
  let z := Term.scale b.coefficient (Yasuhara.Step2.lift r)
  have mult := scale_product x b.coefficient k
  rw [Nat.mul_comm b.coefficient k] at mult
  simp only [valTerm,Yasuhara.Step3.enlarge,Yasuhara.Step2.weighted,Yasuhara.Step2.lift,Term.rename,rename_scale]
  exact eq_trans (add_congr (eq_symm mult) (add_comm v z))
    (eq_trans (eq_symm (add_assoc _ z v))
      (add_right_congr (eq_symm (scale_sum (Term.scale k x) (Yasuhara.Step2.lift r) b.coefficient)) v))

theorem raisedTarget {n : ℕ} (b : Yasuhara.Step3.Bounds n) (k : ℕ) (r t : Term n) :
    Yasuhara.Step2.lift (Yasuhara.Step3.raiseTarget b k r t) =
      .add (Term.scale k (Yasuhara.Step2.lift t)) (Term.scale b.coefficient (Yasuhara.Step2.lift r)) := by
  simp only [Yasuhara.Step3.raiseTarget,Yasuhara.Step2.lift,Term.rename,rename_scale]

theorem newTarget {n : ℕ} (b : Yasuhara.Step3.Bounds n) (k : ℕ) (r t : Term n) :
    Yasuhara.Step2.lift (Yasuhara.Step3.freshTarget b k r t) =
      .add (Term.scale b.coefficient (Yasuhara.Step2.lift t)) (Term.scale k (Yasuhara.Step2.lift b.residual)) := by
  simp only [Yasuhara.Step3.freshTarget,Yasuhara.Step2.lift,Term.rename,rename_scale]

theorem raiseTargetUp {n : ℕ} (b : Yasuhara.Step3.Bounds n) (k : ℕ) (hk : 0 < k) (r t : Term n) :
    Ps (.iff (up (Yasuhara.Step3.enlarge b k hk r) (Yasuhara.Step3.raiseTarget b k r t)) (up b t)) := by
  unfold up
  rw [raisedTarget]
  exact iff_trans (less_left_congr (raiseTerm b k hk r) _) (affineOrder k hk _ _ _)

theorem raiseTargetLo {n : ℕ} (b : Yasuhara.Step3.Bounds n) (k : ℕ) (hk : 0 < k) (r t : Term n) :
    Ps (.iff (lo (Yasuhara.Step3.enlarge b k hk r) (Yasuhara.Step3.raiseTarget b k r t)) (lo b t)) := by
  unfold lo
  rw [raisedTarget]
  exact iff_trans (less_right_congr (raiseTerm b k hk r) _) (affineOrder k hk _ _ _)

theorem freshTargetUp {n : ℕ} (b : Yasuhara.Step3.Bounds n) (k : ℕ) (hk : 0 < k) (r t : Term n) :
    Ps (.iff (up (Yasuhara.Step3.enlarge b k hk r) (Yasuhara.Step3.freshTarget b k r t)) (Original.less (Yasuhara.Step2.weighted k r) (Yasuhara.Step2.lift t))) := by
  unfold up
  rw [newTarget]
  exact iff_trans (less_left_congr (freshTerm b k hk r) _) (affineOrder b.coefficient b.positive _ _ _)

theorem freshTargetLo {n : ℕ} (b : Yasuhara.Step3.Bounds n) (k : ℕ) (hk : 0 < k) (r t : Term n) :
    Ps (.iff (lo (Yasuhara.Step3.enlarge b k hk r) (Yasuhara.Step3.freshTarget b k r t)) (Original.less (Yasuhara.Step2.lift t) (Yasuhara.Step2.weighted k r))) := by
  unfold lo
  rw [newTarget]
  exact iff_trans (less_right_congr (freshTerm b k hk r) _) (affineOrder b.coefficient b.positive _ _ _)

def bounds {n : ℕ} (Δ : List (S (n+1))) (b : Yasuhara.Step3.Bounds n) : Prop :=
  (∀ t ∈ b.uppers, Holds Δ (up b t)) ∧ (∀ t ∈ b.lowers, Holds Δ (lo b t))

theorem mapped {α β : Type} (ts : List α) (f : α → β) (P : β → Prop) (Q : α → Prop)
    (h : ∀ t, P (f t) ↔ Q t) : (∀ u ∈ ts.map f, P u) ↔ (∀ t ∈ ts, Q t) := by
  constructor
  · intro a t ht
    exact (h t).mp (a (f t) (List.mem_map.mpr ⟨t,ht,rfl⟩))
  · intro a u hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    exact (h t).mpr (a t ht)

theorem insertBounds {n : ℕ} (Δ : List (S (n+1))) (b : Yasuhara.Step3.Bounds n)
    (lower : Bool) (k : ℕ) (hk : 0<k) (r t : Term n) :
    bounds Δ (Yasuhara.Step3.insertBound b lower k hk r t) ↔
      Holds Δ (if lower then Original.less (Yasuhara.Step2.lift t) (Yasuhara.Step2.weighted k r)
        else Original.less (Yasuhara.Step2.weighted k r) (Yasuhara.Step2.lift t)) ∧ bounds Δ b := by
  let e := Yasuhara.Step3.enlarge b k hk r
  let f := Yasuhara.Step3.raiseTarget b k r
  have u := mapped b.uppers f (fun t => Holds Δ (up e t)) (fun t => Holds Δ (up b t))
    (fun t => transport Δ (raiseTargetUp b k hk r t))
  have l := mapped b.lowers f (fun t => Holds Δ (lo e t)) (fun t => Holds Δ (lo b t))
    (fun t => transport Δ (raiseTargetLo b k hk r t))
  have nu := transport Δ (freshTargetUp b k hk r t)
  have nl := transport Δ (freshTargetLo b k hk r t)
  cases lower with
  | false =>
    change ((∀ v ∈ Yasuhara.Step3.freshTarget b k r t :: b.uppers.map f, Holds Δ (up e v)) ∧
      (∀ v ∈ b.lowers.map f, Holds Δ (lo e v))) ↔ _
    simp only [List.forall_mem_cons,u,l,bounds,ite_false,Bool.false_eq_true]
    tauto
  | true =>
    change ((∀ v ∈ b.uppers.map f, Holds Δ (up e v)) ∧
      (∀ v ∈ Yasuhara.Step3.freshTarget b k r t :: b.lowers.map f, Holds Δ (lo e v))) ↔ _
    simp only [List.forall_mem_cons,u,l,bounds,ite_true]
    tauto

abbrev form {n : ℕ} (a : Yasuhara.Step2.NormalAtom n) := atomFormula a.render
abbrev guardF {n : ℕ} (g : Yasuhara.PositiveAtom n) := form (Yasuhara.Step2.NormalAtom.guard g)
abbrev inputF {n : ℕ} (c : Yasuhara.Step2.Clause n) := clauseFormula (c.map Yasuhara.Step2.NormalAtom.render)

theorem inputHolds {n : ℕ} (Δ : List (S (n+1))) (c : Yasuhara.Step2.Clause n) :
    Holds Δ (inputF c) ↔ ∀ a ∈ c, Holds Δ (form a) := by
  constructor
  · intro h a ha
    exact h.clauseElim (List.mem_map.mpr ⟨a,ha,rfl⟩)
  · intro h
    apply Local.clauseIntro
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact h v hv

def prepared {n : ℕ} (Δ : List (S (n+1))) (p : Yasuhara.Step3.Prepared n) : Prop :=
  (∀ g ∈ p.guards, Holds Δ (guardF g)) ∧ bounds Δ p.bounds ∧
    Holds Δ (Solver.system (.var 0 : Term (n+1)) p.congruences)

theorem insertProof {n : ℕ} (Δ : List (S (n+1))) (a : Yasuhara.Step2.NormalAtom n)
    (p : Yasuhara.Step3.Prepared n) :
    prepared Δ (Yasuhara.Step3.insert a p) ↔ Holds Δ (form a) ∧ prepared Δ p := by
  cases a <;> simp only [prepared,Yasuhara.Step3.insert,List.forall_mem_cons,insertBounds,
    Solver.system,holdsAnd,Bool.false_eq_true,ite_false,ite_true]
  all_goals (unfold form; tauto)

theorem prepareProof {n : ℕ} (Δ : List (S (n+1))) (c : Yasuhara.Step2.Clause n) :
    Holds Δ (inputF c) ↔ prepared Δ (Yasuhara.Step3.prepare c) := by
  induction c with
  | nil =>
    have ht : Holds Δ (.eq (.zero : Term (n+1)) .zero) := .known (PsCalculus.term_reflexivity _ _)
    simp [Yasuhara.Step3.prepare,prepared,Yasuhara.Step3.Prepared.empty,bounds,
      Yasuhara.Step3.Bounds.empty,Solver.system,inputF,clauseFormula,ht]
  | cons a c ih =>
    change Holds Δ (.conj (form a) (inputF c)) ↔ prepared Δ (Yasuhara.Step3.insert a (Yasuhara.Step3.prepare c))
    rw [holdsAnd,insertProof,ih]

theorem mappedAll {α β : Type} (xs : List α) (f : α → β) (P : β → Prop) :
    (∀ y ∈ xs.map f, P y) ↔ ∀ x ∈ xs, P (f x) :=
  mapped xs f P (fun x => P (f x)) (fun _ => Iff.rfl)

theorem appendedAll {α : Type} (xs ys : List α) (P : α → Prop) :
    (∀ a ∈ xs ++ ys, P a) ↔ (∀ a ∈ xs, P a) ∧ (∀ a ∈ ys, P a) := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (List.mem_append.mpr (Or.inl ha)),
      fun a ha => h a (List.mem_append.mpr (Or.inr ha))⟩
  · intro h a ha
    exact (List.mem_append.mp ha).elim (h.1 a) (h.2 a)

theorem outHolds {n : ℕ} (Δ : List (S (n+1))) (c : Yasuhara.Step3.Clause n) :
    Holds Δ (inputF (Yasuhara.Step3.renderClause c)) ↔
    (∀ g ∈ c.guards, Holds Δ (guardF g)) ∧ bounds Δ c.bounds ∧
    Holds Δ (inputF (Yasuhara.Step3.renderConstraint c.congruence)) := by
  simp only [inputHolds,Yasuhara.Step3.renderClause,appendedAll,mappedAll,bounds]
  tauto

theorem finishProof {n : ℕ} (Δ : List (S (n+1))) (p : Yasuhara.Step3.Prepared n) :
    prepared Δ p ↔ Holds Δ (match Yasuhara.Step3.finishClause p with
      | none => Solver.bot | some c => inputF (Yasuhara.Step3.renderClause c)) := by
  cases h : p.congruences with
  | nil =>
    simp only [Yasuhara.Step3.finishClause,h,outHolds,prepared,Solver.system,Yasuhara.Step3.renderConstraint]
    rfl
  | cons a cs =>
    let x : Term (n+1) := .var 0
    have hr := Solver.systemRender (n := n) (a :: cs)
    cases hs : Yasuhara.Step3.solve (a :: cs) with
    | some e =>
      have he := Solver.acceptedRender (n := n) (a :: cs) e hs
      rw [hr] at he
      simp only [prepared,h,Yasuhara.Step3.finishClause,hs,Option.map,outHolds]
      have hiff := transport Δ he
      exact ⟨fun h => ⟨h.1,h.2.1,hiff.mp h.2.2⟩, fun h => ⟨h.1,h.2.1,hiff.mpr h.2.2⟩⟩
    | none =>
      have he := Solver.rejectedRender (n := n) (a :: cs) hs
      rw [hr] at he
      simp only [prepared,h,Yasuhara.Step3.finishClause,hs,Option.map]
      constructor
      · intro hp
        exact (transport Δ he).mp hp.2.2
      · intro hb
        exact ⟨fun _ _ => Solver.botElim hb _, ⟨fun _ _ => Solver.botElim hb _,
          fun _ _ => Solver.botElim hb _⟩, Solver.botElim hb _⟩

theorem clauseProof {n : ℕ} (c : Yasuhara.Step2.Clause n) :
    Ps (.iff (inputF c) (match Yasuhara.Step3.clause c with
      | none => Solver.bot | some e => inputF (Yasuhara.Step3.renderClause e))) :=
  closeEquiv (fun Δ => (prepareProof Δ c).trans (finishProof Δ _))

theorem botOr {n : ℕ} (A : S n) : Ps (.iff (.disj Solver.bot A) A) := by
  apply iff_intro
  · have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) (.disj Solver.bot A)
    exact (h.orElim (Solver.botElim (Local.here _) _) (Local.here _)).deduct.close
  · exact (Local.here (Γ := PsCalculus.PsTheory) (Δ := []) A).orRight.deduct.close

theorem stage {n : ℕ} (d : Yasuhara.Step2.DNF n) :
    Ps (.iff (dnfFormula (Yasuhara.Step2.render d))
      (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step3.render (Yasuhara.Step3.step3 d))))) := by
  induction d with
  | nil => exact iff_refl _ _
  | cons c d ih =>
    have hc := clauseProof c
    cases h : Yasuhara.Step3.clause c with
    | none =>
      rw [h] at hc
      simpa only [Yasuhara.Step2.render,Yasuhara.Step3.render,Yasuhara.Step3.step3,
        List.filterMap_cons,h,List.map_cons,dnfFormula] using
        iff_trans (or_congr hc ih) (botOr _)
    | some e =>
      rw [h] at hc
      simpa only [Yasuhara.Step2.render,Yasuhara.Step3.render,Yasuhara.Step3.step3,
        List.filterMap_cons,h,List.map_cons,dnfFormula] using or_congr hc ih

theorem firstThree {n : ℕ} (q : QF (n+1)) :
    Ps (.iff (Original.expand (ComputabilityFoundation.qfToCore q))
      (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step3.render (Yasuhara.Step3.firstThree q))))) :=
  iff_trans (steps12_derivation q) (stage _)

theorem contextProof {m n : ℕ} (c : Context m (n+1)) (q : QF (n+1)) :
    Ps (.iff (Original.expand (c.plug (ComputabilityFoundation.qfToCore q)))
      (Original.expand (c.plug (Yasuhara.Step9.render
        (Yasuhara.Step2.render (Yasuhara.Step3.render (Yasuhara.Step3.firstThree q))))))) := by
  apply context_congr
  rw [← dnfFormula_render]
  exact firstThree q

theorem existentialCertificate {n : ℕ} (q : QF (n+1)) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify
      (.iff (.ex (Original.expand (ComputabilityFoundation.qfToCore q)))
        (.ex (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step3.render (Yasuhara.Step3.firstThree q)))))) c = true :=
  certificate_of_derivation (ex_congr (firstThree q))

end Third
end YuTong.Presburger.PsDerivations
